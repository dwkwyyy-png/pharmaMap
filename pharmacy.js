import path from "node:path";
import os from "node:os";
import { execFile } from "node:child_process";
import { isInternal, looksGtin, validGtin, EXTRA_FIELDS } from "./barcode-lib.js";
import fs from "node:fs";
import crypto from "node:crypto";

const PERMS = ["pos", "inventory_view", "inventory_edit", "sales_view", "price_edit", "dashboard", "staff", "finance", "reports", "customers", "driver"];
const PRESETS = {
  seller: ["pos"],
  driver: ["driver"],
  pharmacist: ["pos", "inventory_view", "sales_view", "price_edit"],
  stock: ["inventory_view", "inventory_edit"],
  accountant: ["finance", "reports", "customers", "sales_view", "inventory_view", "dashboard"]
};
const SUPPLIER_METHODS = ["cash", "card", "wallet", "instapay", "owner"];
const EXP_METHODS = ["cash", "card", "wallet", "instapay", "owner"];
const round2 = n => Math.round(n * 100) / 100;
const METHODS = ["cash", "card", "wallet", "instapay", "credit", "cod"];
const UNITS = ["box", "strip", "pill"];
const UNIT_AR = { box: "علبة", strip: "شريط", pill: "قرص" };
const intOr = (v, d = 0) => { const n = Math.floor(Number(v)); return n >= 0 ? n : d; };
const upbOf = p => Math.max(1, (intOr(p.stripsPerBox) || 1) * (intOr(p.pillsPerStrip) || 1));
const codesOf = p => [p.barcode, p.internalBarcode, p.legacyBarcode, ...(Array.isArray(p.extraBarcodes) ? p.extraBarcodes : [])].filter(Boolean);
// مقارنة GTIN: نفس الرقم بـ 8/12/13/14 خانة (الفرق أصفار في الأول فقط) يعتبر نفس الباركود
const gtinKey = c => { const s = String(c || ""); return /^(\d{8}|\d{12,14})$/.test(s) ? s.padStart(14, "0") : s; };
const hasCode = (p, c) => !!c && codesOf(p).some(x => gtinKey(x) === gtinKey(c));

function unitSize(p, unit) {
  const spb = intOr(p.stripsPerBox), pps = intOr(p.pillsPerStrip);
  if (unit === "box") return upbOf(p);
  if (unit === "strip") return spb > 0 ? (pps || 1) : 0;
  if (unit === "pill") return pps > 0 ? 1 : 0;
  return 0;
}

// صنف كان بيتباع بالعلبة بس واتقسم: كل الكميات المتخزنة بالعلبة بتتحول لأصغر وحدة
function splitBoxes(p, f, db) {
  const mul = (o, k) => { if (o && typeof o[k] === "number") o[k] *= f; };
  Object.keys(p.warehouseStocks || {}).forEach(w => mul(p.warehouseStocks, w));
  db.lots.filter(x => x.productId === p.id).forEach(x => mul(x, "qty"));
  db.movements.filter(x => x.productId === p.id).forEach(x => mul(x, "qty"));
  for (const s of db.sales) {
    for (const it of s.items || []) if (it.productId === p.id) it.unitSize = (it.unitSize || 1) * f;
    for (const a of s.lotAllocations?.[p.id] || []) {
      mul(a, "qty");
      mul(s.lotReturnedByLot, a.lotId);
    }
  }
  for (const d of db.purchases) for (const it of d.items || []) if (it.productId === p.id) mul(it, "units");
  for (const st of db.stocktakes) for (const r of st.rows || []) if (r.productId === p.id) ["systemQty", "countedQty", "difference"].forEach(k => mul(r, k));
}

// باركود داخلي ثابت لكل صنف ملوش واحد (كود 99 مطبوع من قبل يفضل هو نفسه)
// كود الصيدلية: 4 أرقام بالترتيب من 1001 (وبعد 9999 يبقى 5 أرقام)، لكل صيدلية لوحدها، ومابيتكررش بعد الحذف
const isShort = c => /^\d{4,5}$/.test(String(c || ""));
function assignInternalBarcodes(list, seq = {}) {
  const used = new Set(list.flatMap(p => codesOf(p).map(c => p.pharmacyId + ":" + c)));
  for (const p of list) if (isShort(p.internalBarcode)) seq[p.pharmacyId] = Math.max(seq[p.pharmacyId] || 1000, +p.internalBarcode);
  for (const p of list) {
    if (isShort(p.internalBarcode)) continue;
    let n = seq[p.pharmacyId] || 1000;
    do n++; while (used.has(p.pharmacyId + ":" + n));
    // الكود الطويل القديم يفضل شغال في السكانر للملصقات المطبوعة قبل كده
    if (p.internalBarcode) p.legacyBarcode = p.internalBarcode;
    p.internalBarcode = String(n);
    seq[p.pharmacyId] = n;
  }
}

const stockUnits = p => (p.qty || 0) * upbOf(p) + (intOr(p.loose));
function setStockUnits(p, u) {
  const b = upbOf(p);
  p.qty = Math.floor(u / b);
  p.loose = u % b;
}
const describeStock = p => `${p.qty || 0} علبة` + (intOr(p.loose) ? ` و${intOr(p.loose)} وحدة` : "");
const payOf = x => Array.isArray(x.payments) ? x.payments : [{ method: x.method || "cash", amount: x.total }];
const normIng = s => String(s || "").trim().toLowerCase().replace(/\s+/g, " ");

function urlSearch(url, key) {
  try {
    return new URL(url, "http://localhost").searchParams.get(key) || "";
  } catch {
    return "";
  }
}

function parseScan(raw) {
  // بعض السكانرات بتبعت بادئة نوع الرمز (]C1 / ]d2 / ]Q3 / ]E0)
  const g1 = String(raw || "").trim().replace(/^\][A-Za-z]\d/, "").replace(/[() ]/g, "").replace(/^\u001d+/, "");
  const t = g1.replace(/[\s\u001d]/g, "");
  const m = t.match(/^01(\d{14})/);
  if (!m || t.length < 16) return { barcode: t, expiry: "" };

  // تاريخ الصلاحية (17) ممكن ييجي بعد رقم التشغيلة (10) أو المسلسل (21)
  let rest = g1.slice(16), exp = "";
  while (rest) {
    if (rest[0] === "\u001d") { rest = rest.slice(1); continue; }
    const ai = rest.slice(0, 2);
    if (["11", "13", "15", "17"].includes(ai)) {
      if (ai === "17") exp = (/^\d{6}/.exec(rest.slice(2)) || [""])[0];
      rest = rest.slice(8);
    } else if (ai === "10" || ai === "21") {
      const i = rest.indexOf("\u001d");
      rest = i < 0 ? "" : rest.slice(i + 1);
    } else break;
  }

  const g = m[1];
  let expiry = "";
  if (exp) {
    const yy = +exp.slice(0, 2), mm = +exp.slice(2, 4);
    let dd = +exp.slice(4, 6);
    if (mm >= 1 && mm <= 12) {
      if (dd === 0) dd = new Date(2000 + yy, mm, 0).getDate();
      expiry = `${2000 + yy}-${String(mm).padStart(2, "0")}-${String(dd).padStart(2, "0")}`;
    }
  }

  return { barcode: g[0] === "0" ? g.slice(1) : g, expiry };
}

/* ---- الطباعة المباشرة: السيرفر على جهاز الكاشير (ويندوز) بيطبع من غير برامج إضافية ---- */
const PS_LIST = `[Console]::OutputEncoding=[Text.Encoding]::UTF8
ConvertTo-Json -Compress @(Get-CimInstance Win32_Printer | ForEach-Object { @{name=$_.Name; offline=[bool]$_.WorkOffline} })`;
const PS_PRINT = `$ErrorActionPreference='Stop'
Add-Type -AssemblyName System.Drawing
$img=[Drawing.Image]::FromFile($env:PM_FILE)
$d=New-Object Drawing.Printing.PrintDocument
$d.PrinterSettings.PrinterName=$env:PM_PRINTER
if(-not $d.PrinterSettings.IsValid){throw 'printer not found'}
$d.PrintController=New-Object Drawing.Printing.StandardPrintController
$w=[int]([double]$env:PM_W/0.254); $h=[int]([double]$env:PM_H/0.254)
$d.DefaultPageSettings.PaperSize=New-Object Drawing.Printing.PaperSize('PharmaMap',$w,$h)
$d.DefaultPageSettings.Margins=New-Object Drawing.Printing.Margins(0,0,0,0)
$d.PrinterSettings.Copies=[int16]$env:PM_COPIES
$d.add_PrintPage({param($s,$e) $e.Graphics.DrawImage($img,0,0,$w,$h)})
$d.Print(); $img.Dispose()`;
const powershell = (script, env = {}) => new Promise((ok, fail) => execFile("powershell.exe",
  ["-NoProfile", "-NonInteractive", "-EncodedCommand", Buffer.from(script, "utf16le").toString("base64")],
  { env: { ...process.env, ...env }, timeout: 30000, windowsHide: true },
  (e, out, err) => e ? fail(new Error(String(err || e.message).slice(0, 300))) : ok(out)));
const sameMachine = req => process.platform === "win32" && !req.headers["x-forwarded-for"] &&
  ["127.0.0.1", "::1", "::ffff:127.0.0.1"].includes(req.socket?.remoteAddress);

export function createPharmacy(ctx) {
  const {
    DATA_DIR, readJson, writeJson: diskWrite, getUsers, getActivity, userFromReq,
    hashPassword, verifyPassword, makeToken, sessionCookie, logEvent,
    json: sendJson, readBody, clientIp
  } = ctx;

  const F = n => path.join(DATA_DIR, n);

  /* ---- كتابة أكتر من ملف كعملية واحدة (journal) ----
     كتابات الطلب بتتجمع وتتنفذ قبل الرد. لو أكتر من ملف بنسجلها الأول في journal.json،
     ولو السيرفر وقع في النص بتتكمل عند التشغيل اللي بعده. */
  const JOURNAL = F("journal.json");
  const pending = new Map();
  const fsync = (file, flags = "r+") => { if (!fs.existsSync(file)) return; const fd = fs.openSync(file, flags); try { fs.fsyncSync(fd); } finally { fs.closeSync(fd); } };
  const apply = entries => { for (const [file, data] of entries) { diskWrite(file, data); fsync(file); } };
  const writeJson = (file, data) => { if (file === PRODUCTS) { const f = F("codeseq.json"), seq = readJson(f, {}); assignInternalBarcodes(data, seq); pending.set(f, seq); } pending.set(file, data); };
  const flush = () => {
    if (!pending.size) return;
    const entries = [...pending];
    if (entries.length === 1) diskWrite(...entries[0]);
    else {
      fs.writeFileSync(JOURNAL + ".tmp", JSON.stringify(entries.map(([f, d]) => [path.relative(DATA_DIR, f), d])));
      fsync(JOURNAL + ".tmp");
      fs.renameSync(JOURNAL + ".tmp", JOURNAL);
      apply(entries);
      fs.unlinkSync(JOURNAL);
    }
    pending.clear();
  };
  const json = (...args) => { flush(); return sendJson(...args); };

  if (fs.existsSync(JOURNAL)) {
    apply(JSON.parse(fs.readFileSync(JOURNAL, "utf8")).map(([f, d]) => [path.resolve(DATA_DIR, f), d]));
    fs.unlinkSync(JOURNAL);
    console.warn("recovered unfinished write from journal.json");
  }

  const PRODUCTS = F("products.json");
  const SALES = F("sales.json");
  const PHARM = F("pharmacies.json");

  let products = readJson(PRODUCTS, []);
  let sales = readJson(SALES, []);
  let pharmacies = readJson(PHARM, {});

  const CATALOG = F("catalog.json");
  let catalog = readJson(CATALOG, {});
  // الكتالوج يحفظ بيانات الصنف العامة فقط (بدون أسعار)
  const learn = (code, p) => {
    // لا نتعلم الكود الداخلي ولا GTIN برقم تحقق خاطئ
    if (!code || code === p.internalBarcode || isInternal(code) || (looksGtin(code) && !validGtin(code))) return;
    const c = catalog[code] || (catalog[code] = { name: p.name });
    if (p.name && c.name !== p.name) c.conflicts = [...new Set([...(c.conflicts || []), p.name])].slice(-5);
    else for (const k of ["activeIngredient", "stripsPerBox", "pillsPerStrip", ...EXTRA_FIELDS]) if (!c[k] && p[k]) c[k] = p[k];
  };
  const drugInfo = (code, name) => {
    const list = (ctx.getDrugs && ctx.getDrugs()) || [];
    const n = String(name || "").trim().toLowerCase();
    return list.find(d => [d.barcode, ...(d.barcodes || [])].filter(Boolean).some(x => gtinKey(x) === gtinKey(code))) ||
      (n && list.find(d => [d.name, d.arabic].some(v => String(v || "").trim().toLowerCase() === n))) || null;
  };

  const fails = new Map();

  const ATT = F("attendance.json");
  const SHIFTS = F("shifts.json");
  const ADJ = F("payroll-adjust.json");

  let attendance = readJson(ATT, []);
  let shifts = readJson(SHIFTS, []);
  let adjustments = readJson(ADJ, []);

  const RECV = F("receivings.json");
  let receivings = readJson(RECV, []);

  const CUST = F("customers.json");
  let customers = readJson(CUST, []);

  const HOLDS = F("holds.json");
  const RETURNS = F("returns.json");
  const COLLECT = F("collections.json");

  let holds = readJson(HOLDS, []);
  let returns = readJson(RETURNS, []);
  let collections = readJson(COLLECT, []);

  const WH = F("warehouses.json");
  const MOV = F("stock-movements.json");
  const LOTS = F("stock-lots.json");
  const COUNTS = F("stocktakes.json");
  const shipped = new Map();

  let warehouses = readJson(WH, []);
  let movements = readJson(MOV, []);
  let lots = readJson(LOTS, []);
  let stocktakes = readJson(COUNTS, []);

  const SUPP = F("suppliers.json");
  const PURCH = F("purchases.json");
  const SPAY = F("supplier-payments.json");

  let suppliers = readJson(SUPP, []);
  let purchases = readJson(PURCH, []);
  const QUOTES = F("quotes.json");
  let quotes = readJson(QUOTES, []);
  let supplierPayments = readJson(SPAY, []);

  const EXP = F("expenses.json");
  let expenses = readJson(EXP, []);

  const BRANCHES = F("branches.json");
  let branches = readJson(BRANCHES, []);
  const ownerOf = id => (branches.find(x => x.id === id) || {}).ownerId || id;

  function who(req) {
    const u = userFromReq(req);
    if (!u) return null;

    if (u.accountType === "pharmacy_owner") {
      if (u.ownerApproved === false) {
        return { u, pharmacyId: null, perms: [], isOwner: false, pending: true };
      }
      const br = String((req.headers || {})["x-branch"] || "") || u.id;
      if (br !== u.id && !branches.some(x => x.id === br && x.ownerId === u.id && !x.disabled))
        return { u, pharmacyId: null, perms: [], isOwner: false, badBranch: true };
      return { u, pharmacyId: br, perms: PERMS, isOwner: true };
    }

    if (u.role === "staff") {
      if (branches.some(x => x.id === u.pharmacyId && x.disabled)) return { u, pharmacyId: null, perms: [], isOwner: false, disabled: true };
      const owner = getUsers().find(x => x.id === ownerOf(u.pharmacyId));
      if (!owner || owner.banned) return null;

      if (u.active === false) {
        return { u, pharmacyId: null, perms: [], isOwner: false, disabled: true };
      }

      const perms = (u.permissions || []).filter(p => PERMS.includes(p) && p !== "staff");
      return { u, pharmacyId: u.pharmacyId, perms, isOwner: false };
    }

    return { u, pharmacyId: null, perms: [], isOwner: false };
  }

  return async function handle(req, res, url) {
    try { return await route(req, res, url); }
    finally { flush(); }
  };

  async function route(req, res, url) {
    /* ---- دخول الموظف ---- */
    if (req.method === "POST" && url === "/api/staff/login") {
      const b = await readBody(req);
      const username = String(b.username || "").trim().toLowerCase();
      const password = String(b.password || "");
      const key = clientIp(req) + "|" + username;

      const recent = (fails.get(key) || []).filter(t => Date.now() - t < 15 * 60e3);

      if (recent.length >= 8) {
        json(res, 429, { error: "محاولات كتير. جرّب بعد 15 دقيقة." });
        return true;
      }

      const u = getUsers().find(x => x.role === "staff" && x.username === username);

      if (!u || password.length > 100 || !verifyPassword(password, u)) {
        recent.push(Date.now());
        fails.set(key, recent);
        json(res, 401, { error: "بيانات الدخول غير صحيحة." });
        return true;
      }

      if (u.active === false) {
        json(res, 403, { error: "الحساب موقوف. كلّم مدير الصيدلية." });
        return true;
      }

      json(res, 200, { ok: true }, { "Set-Cookie": sessionCookie(makeToken(u.id)) });
      return true;
    }

    if (!url.startsWith("/api/pharmacy/")) return false;

    const c = who(req);

    if (!c) {
      json(res, 401, { error: "سجّل الدخول الأول." });
      return true;
    }

    if (!c.pharmacyId) {
      json(res, 403, {
        error: c.pending
          ? "الحساب محتاج كود تفعيل من الأدمن."
          : c.disabled
            ? "تم إيقاف حسابك. كلّم مدير الصيدلية."
            : "هذا الحساب ليس حساب صيدلية.",
        pending: !!c.pending,
        badBranch: !!c.badBranch
      });
      return true;
    }

    const pid = c.pharmacyId;
    /* وضع الموبايل: صاحب الصيدلية من الهاتف لا ينفّذ بيع أو تعديل مخزون */
    const hd = req.headers || {};
    const sticky = /(^|;\s*)pm_phone=1/.test(String(hd.cookie || ""));
    const looksPhone = sticky || hd["sec-ch-ua-mobile"] === "?1" || hd["x-pm-device"] === "phone" ||
      /iPhone|iPod|Android.+Mobile|Windows Phone/i.test(String(hd["user-agent"] || ""));
    /* الجهاز الذي ظهر كهاتف يظل هاتفاً حتى لو اختار «موقع سطح المكتب» */
    if (looksPhone && !sticky && res.setHeader) res.setHeader("Set-Cookie", "pm_phone=1; Path=/; HttpOnly; SameSite=Lax; Max-Age=31536000");
    /* الـ User-Agent والكوكي ممكن يتلاعب بيهم. مع DESKTOP_KEY أي جهاز لم يعتمده المالك يتعامل كهاتف */
    const deskKey = process.env.DESKTOP_KEY || "";
    const hmac = v => crypto.createHmac("sha256", deskKey).update(v).digest("hex");
    const same = (x, y) => crypto.timingSafeEqual(Buffer.from(hmac(x)), Buffer.from(hmac(y)));
    const deskToken = deskKey ? hmac("desk:" + ownerOf(pid)) : "";
    const trusted = !deskKey || same((/(?:^|;\s*)pm_desk=([a-f0-9]{64})/.exec(String(hd.cookie || "")) || [])[1] || "", deskToken);
    const phone = looksPhone || !trusted;
    const needDevice = !trusted && !looksPhone;
    if (deskKey && req.method === "POST" && url === "/api/pharmacy/device/trust") {
      const fk = "desk|" + clientIp(req);
      const recent = (fails.get(fk) || []).filter(t => Date.now() - t < 15 * 60e3);
      if (!c.isOwner || looksPhone) { json(res, 403, { error: "اعتماد الجهاز لصاحب الصيدلية من الكمبيوتر فقط." }); return true; }
      if (recent.length >= 5) { json(res, 429, { error: "محاولات كتير. جرّب بعد 15 دقيقة." }); return true; }
      const b = await readBody(req);
      if (!same(String(b.key || ""), deskKey)) { recent.push(Date.now()); fails.set(fk, recent); json(res, 403, { error: "مفتاح الجهاز غلط." }); return true; }
      json(res, 200, { ok: true }, { "Set-Cookie": `pm_desk=${deskToken}; Path=/; HttpOnly; SameSite=Strict; Max-Age=31536000` });
      return true;
    }
    const noCash = () => { json(res, 403, { error: "الدفع النقدي من خزنة الوردية متاح من الكمبيوتر فقط." }); return true; };
    /* المسموح فقط: أي عملية كتابة غير مذكورة هنا (بيع، دفع، مرتجع، شيفت، درج) مرفوضة من هاتف المالك */
    const MOBILE_WRITE = /^\/api\/pharmacy\/(products\/(save|delete)|receive|lookup|alternatives|orders|stock\/(lots|transfer|damage)|stocktake\/(create|start|count|commit)|warehouses\/(save|default)|purchases(\/edit)?|suppliers\/(save|pay|statement)|expenses\/(save|delete)|reports\/pnl|sales\/(search|find)|customers\/(lookup|statement)|attendance\/(in|out|pin|report|edit|delete|mark))$/;
    /* من الهاتف الموظف: استعلام وعدّ جرد وحضور فقط. تعديل المخزون والمشتريات والفلوس للمالك */
    const MOBILE_STAFF = /^\/api\/pharmacy\/(lookup|alternatives|stock\/lots|stocktake\/count|suppliers\/statement|reports\/pnl|sales\/(search|find)|customers\/(lookup|statement)|attendance\/(in|out|pin|report))$/;
    if (phone && req.method !== "GET" && !(c.isOwner ? MOBILE_WRITE : MOBILE_STAFF).test(url) && url !== "/api/pharmacy/driver/delivered") {
      json(res, 403, { error: needDevice ? "الجهاز ده مش معتمد. لازم المالك يعتمده." : "العملية دي متاحة من الكمبيوتر أو اللابتوب فقط.", needDevice });
      return true;
    }
    const can = (...p) => p.some(x => c.perms.includes(x));
    const driverList = () => getUsers().filter(u => u.role === "staff" && u.pharmacyId === pid && u.active !== false && (u.permissions || []).includes("driver"));

    /* ----- سجل العمليات المتسلسل (يكشف التلاعب) ----- */
    const auditFile = path.join(DATA_DIR, "audit", String(pid).replace(/[^\w-]/g, "") + (process.env.AUDIT_SECRET ? ".signed.jsonl" : ".jsonl"));
    const sha = t => (process.env.AUDIT_SECRET ? crypto.createHmac("sha256", process.env.AUDIT_SECRET) : crypto.createHash("sha256")).update(t).digest("hex");
    const auditRows = () => fs.existsSync(auditFile) ? fs.readFileSync(auditFile, "utf8").split("\n").filter(Boolean) : [];
    if (req.method === "POST") res.on?.("finish", () => {
      if (res.statusCode !== 200) return;
      try {
        const last = auditRows().at(-1);
        const row = { at: new Date().toISOString(), by: c.u.name, userId: c.u.id, action: url, prev: last ? JSON.parse(last).hash : "" };
        row.hash = sha(JSON.stringify(row));
        fs.mkdirSync(path.dirname(auditFile), { recursive: true });
        fs.appendFileSync(auditFile, JSON.stringify(row) + "\n");
        if (process.env.AUDIT_WEBHOOK) fetch(process.env.AUDIT_WEBHOOK, { method: "POST", headers: { "Content-Type": "application/json" },
          body: JSON.stringify({ pharmacyId: pid, at: row.at, hash: row.hash, prev: row.prev }) })
          .then(r => { if (!r.ok) console.error("audit webhook", r.status); }).catch(e => console.error("audit webhook", e.message));
      } catch (e) { console.error("audit failed", e.message); }
    });
    if (!c.isOwner && c.perms.length === 1 && c.perms[0] === "driver" &&
        url !== "/api/pharmacy/me" && !url.startsWith("/api/pharmacy/driver/")) { json(res, 403, { error: "غير مسموح لحساب المندوب." }); return true; }
    if (req.method === "GET" && url === "/api/pharmacy/audit") {
      if (!c.isOwner) { json(res, 403, { error: "غير مسموح." }); return true; }
      let prev = "", ok = true;
      const rows = auditRows().map(line => {
        try {
          const { hash, ...row } = JSON.parse(line);
          if (row.prev !== prev || sha(JSON.stringify(row)) !== hash) ok = false;
          prev = hash;
          return row;
        } catch { ok = false; return {}; }
      });
      json(res, 200, { ok, signed: !!process.env.AUDIT_SECRET, external: !!process.env.AUDIT_WEBHOOK, count: rows.length, lastHash: prev, rows: rows.slice(-300).reverse() });
      return true;
    }

    /* ----- نسخ احتياطي واستعادة ----- */
    const stores = () => ({
      products: [products, PRODUCTS], sales: [sales, SALES], attendance: [attendance, ATT], shifts: [shifts, SHIFTS],
      adjustments: [adjustments, ADJ], receivings: [receivings, RECV], customers: [customers, CUST], holds: [holds, HOLDS],
      returns: [returns, RETURNS], collections: [collections, COLLECT], warehouses: [warehouses, WH], movements: [movements, MOV],
      lots: [lots, LOTS], stocktakes: [stocktakes, COUNTS], suppliers: [suppliers, SUPP], purchases: [purchases, PURCH],
      quotes: [quotes, QUOTES], supplierPayments: [supplierPayments, SPAY], expenses: [expenses, EXP]
    });
    const bdir = pid ? path.join(DATA_DIR, "backups", String(pid).replace(/[^\w-]/g, "")) : "";
    const snapshot = (of = pid) => ({
      ...Object.fromEntries(Object.entries(stores()).map(([k, [a]]) => [k, a.filter(x => x.pharmacyId === of)])),
      pharmacy: pharmacies[of] || null,
      staff: getUsers().filter(u => u.role === "staff" && u.pharmacyId === of),
      branches: branches.filter(x => x.id === of || x.ownerId === of).map(x => ({ ...x, profile: pharmacies[x.id] || null }))
    });
    /* نسخة خارجية مشفرة: BACKUP_KEY مع BACKUP_DIR (فلاشة/فولدر سحابي) أو BACKUP_WEBHOOK */
    const shipBackup = async (text, of = pid) => {
      const { BACKUP_KEY: key, BACKUP_DIR: dir, BACKUP_WEBHOOK: hook } = process.env;
      if (!key || !(dir || hook)) return;
      const id = String(of).replace(/[^\w-]/g, "");
      shipped.set(id, Date.now());
      try {
        const iv = crypto.randomBytes(12);
        const ci = crypto.createCipheriv("aes-256-gcm", crypto.createHash("sha256").update(key).digest(), iv);
        const body = Buffer.concat([ci.update(text, "utf8"), ci.final()]);
        const blob = Buffer.concat([iv, ci.getAuthTag(), body]);
        const name = `${id}-${new Date().toISOString().slice(0, 13)}.bak`;
        if (dir) await fs.promises.writeFile(path.join(dir, name), blob);
        if (hook) {
          const r = await fetch(hook, { method: "POST", headers: { "Content-Type": "application/octet-stream", "X-Backup-Name": name }, body: blob });
          if (!r.ok) throw new Error("HTTP " + r.status);
        }
      } catch (e) {
        shipped.delete(id); /* هيعيد المحاولة مع أول طلب جاي */
        console.error("external backup failed", e.message);
      }
    };
    const saveBackup = name => {
      fs.mkdirSync(bdir, { recursive: true });
      const text = JSON.stringify(snapshot());
      fs.writeFileSync(path.join(bdir, name), text);
      shipBackup(text);
      fs.writeFileSync(path.join(bdir, name + ".sha256"), crypto.createHash("sha256").update(text).digest("hex"));
      fs.readdirSync(bdir).filter(n => n.startsWith("auto-") && n.endsWith(".json")).sort().slice(0, -14).forEach(n => { fs.unlinkSync(path.join(bdir, n)); fs.rmSync(path.join(bdir, n + ".sha256"), { force: true }); });
    };
    if (pid) try {
      const name = `auto-${new Date().toISOString().slice(0, 10)}.json`;
      if (!fs.existsSync(path.join(bdir, name))) saveBackup(name);
    } catch (e) { console.error("backup failed", e.message); }

    /* كل فروع المالك، حتى اللي محدش فتحها */
    if (pid) for (const of of [ownerOf(pid), ...branches.filter(x => x.ownerId === ownerOf(pid)).map(x => x.id)]) {
      const id = String(of).replace(/[^\w-]/g, "");
      try {
        const dir = path.join(DATA_DIR, "backups", id);
        const file = path.join(dir, `auto-${new Date().toISOString().slice(0, 10)}.json`);
        if (of !== pid && !fs.existsSync(file)) {
          const text = JSON.stringify(snapshot(of));
          fs.mkdirSync(dir, { recursive: true });
          fs.writeFileSync(file, text);
          fs.writeFileSync(file + ".sha256", crypto.createHash("sha256").update(text).digest("hex"));
          fs.readdirSync(dir).filter(x => x.startsWith("auto-") && x.endsWith(".json")).sort().slice(0, -14)
            .forEach(x => { fs.unlinkSync(path.join(dir, x)); fs.rmSync(path.join(dir, x + ".sha256"), { force: true }); });
        }
        if (Date.now() - (shipped.get(id) || 0) > 36e5) shipBackup(JSON.stringify(snapshot(of)), of);
      } catch (e) { console.error("backup failed", e.message); }
    }

    if (url.startsWith("/api/pharmacy/backup")) {
      if (!c.isOwner) { json(res, 403, { error: "غير مسموح." }); return true; }
      if (req.method === "GET") {
        json(res, 200, { files: fs.existsSync(bdir) ? fs.readdirSync(bdir).filter(n => n.endsWith(".json")).sort().reverse() : [] });
        return true;
      }
      const b = await readBody(req);
      const file = path.join(bdir, path.basename(String(b.name || "-")));
      const intact = () => !fs.existsSync(file + ".sha256") ||
        crypto.createHash("sha256").update(fs.readFileSync(file)).digest("hex") === fs.readFileSync(file + ".sha256", "utf8").trim();
      if (url === "/api/pharmacy/backup/verify") {
        if (!fs.existsSync(file)) { json(res, 400, { error: "النسخة غير موجودة." }); return true; }
        if (!intact()) { json(res, 400, { error: "النسخة تالفة أو متعدلة." }); return true; }
        let data; try { data = JSON.parse(fs.readFileSync(file, "utf8")); } catch { { json(res, 400, { error: "الملف تالف." }); return true; } }
        const missing = Object.keys(stores()).filter(k => !Array.isArray(data[k]));
        if (missing.length) { json(res, 400, { error: "أقسام ناقصة: " + missing.join(", ") }); return true; }
        const ids = new Set(data.products.map(x => x.id));
        json(res, 200, { products: data.products.length, sales: data.sales.length, purchases: data.purchases.length,
          checksum: fs.existsSync(file + ".sha256"), orphanLots: data.lots.filter(x => !ids.has(x.productId)).length });
        return true;
      }
      if (url === "/api/pharmacy/backup/get") {
        if (!fs.existsSync(file)) { json(res, 400, { error: "النسخة غير موجودة." }); return true; }
        const data = JSON.parse(fs.readFileSync(file, "utf8"));
        /* النسخة المنزّلة من غير كلمات السر */
        const secret = [...Object.keys(hashPassword("x")), "pin"];
        if (Array.isArray(data.staff)) data.staff = data.staff.map(u => Object.fromEntries(Object.entries(u).filter(([k]) => !secret.includes(k))));
        json(res, 200, { data });
        return true;
      }
      if (url === "/api/pharmacy/backup/restore") {
        if (!b.data && fs.existsSync(file) && !intact()) { json(res, 400, { error: "النسخة تالفة أو متعدلة." }); return true; }
        const data = b.data || (fs.existsSync(file) ? JSON.parse(fs.readFileSync(file, "utf8")) : null);
        const all = Object.entries(stores());
        if (!data || !all.every(([k]) => k === "quotes" || Array.isArray(data[k]))) { json(res, 400, { error: "ملف النسخة غير صالح." }); return true; }
        saveBackup(`before-restore-${Date.now()}.json`);
        for (const [k, [a, f]] of all) {
          for (let i = a.length - 1; i >= 0; i--) if (a[i].pharmacyId === pid) a.splice(i, 1);
          for (const row of data[k] || []) a.push({ ...row, pharmacyId: pid });
          writeJson(f, a);
        }
        /* إعدادات الصيدلية والفروع (النسخ القديمة مفيهاش، فبتتساب زي ما هي) */
        const owner = ownerOf(pid);
        if (data.pharmacy) pharmacies[pid] = data.pharmacy;
        for (const { profile, ...row } of Array.isArray(data.branches) ? data.branches : []) {
          if (!String(row.id).startsWith("br_")) continue;
          const i = branches.findIndex(x => x.id === row.id);
          if (i >= 0 && branches[i].ownerId !== owner) continue;
          const saved = { ...row, ownerId: owner };
          if (i >= 0) branches[i] = saved; else branches.push(saved);
          if (profile) pharmacies[row.id] = profile;
        }
        writeJson(BRANCHES, branches);
        writeJson(PHARM, pharmacies);
        /* الموظفين: نرجّع الحسابات الناقصة فقط، والموجودة لا تتغير */
        const secretKeys = Object.keys(hashPassword("x"));
        const needPassword = [];
        for (const r of Array.isArray(data.staff) ? data.staff : []) {
          const id = String(r?.id || ""), username = String(r?.username || "");
          if (!id || !/^[a-z0-9_.-]{3,30}$/.test(username) || getUsers().some(u => u.id === id || u.username === username)) continue;
          const full = secretKeys.every(k => typeof r[k] === "string");
          if (!full) needPassword.push(username);
          getUsers().push({
            id, username, name: String(r.name || username).slice(0, 60), role: "staff", pharmacyId: pid,
            staffRole: PRESETS[r.staffRole] ? r.staffRole : "seller",
            permissions: (Array.isArray(r.permissions) ? r.permissions : []).filter(p => PERMS.includes(p) && p !== "staff"),
            contact: "staff:" + username, contactType: "username", verified: true,
            active: full && r.active !== false, hourlyRate: Number(r.hourlyRate) || 0, createdAt: String(r.createdAt || new Date().toISOString()),
            ...(r.pin && typeof r.pin === "object" ? { pin: r.pin } : {}),
            ...(full ? Object.fromEntries(secretKeys.map(k => [k, r[k]])) : hashPassword(crypto.randomBytes(24).toString("hex")))
          });
          writeJson(ctx.USERS_FILE, getUsers());
        }
        logEvent("backup_restore", c.u.id, path.basename(file));
        json(res, 200, { ok: true, needPassword });
        return true;
      }
    }
    const deny = () => {
      json(res, 403, { error: "ليس لديك صلاحية." });
      return true;
    };
    const bad = (m, s = 400) => {
      json(res, s, { error: m });
      return true;
    };

    const mine = () => products.filter(p => p.pharmacyId === pid);
    const rid8 = () => crypto.randomBytes(8).toString("hex");
    const myWarehouses = () => warehouses.filter(w => w.pharmacyId === pid);

    const defaultWarehouse = () => {
      let w = myWarehouses().find(x => x.isDefault) || myWarehouses()[0];

      if (!w) {
        w = {
          id: rid8(),
          pharmacyId: pid,
          name: "المخزن الرئيسي",
          code: "MAIN",
          isDefault: true,
          createdAt: new Date().toISOString()
        };

        warehouses.push(w);
        writeJson(WH, warehouses);
      }

      if (!w.isDefault) {
        w.isDefault = true;
        writeJson(WH, warehouses);
      }

      return w;
    };

    const ensureProductWarehouse = p => {
      const main = defaultWarehouse();

      if (!p.warehouseStocks || typeof p.warehouseStocks !== "object") {
        p.warehouseStocks = { [main.id]: stockUnits(p) };

        const oldLots = lots.filter(x => x.pharmacyId === pid && x.productId === p.id);

        if (!oldLots.length && stockUnits(p) > 0) {
          lots.push({
            id: rid8(),
            pharmacyId: pid,
            productId: p.id,
            warehouseId: main.id,
            qty: stockUnits(p),
            expiry: p.expiry || "",
            cost: Number(p.cost) || 0,
            receivedAt: p.createdAt || new Date().toISOString(),
            source: "migration",
            batchNo: p.openingBatchNo || ""
          });
        }

        delete p.openingBatchNo;

        writeJson(LOTS, lots);
      }

      if (!Object.prototype.hasOwnProperty.call(p.warehouseStocks, main.id)) {
        p.warehouseStocks[main.id] = 0;
      }

      return p.warehouseStocks;
    };

    const warehouseUnits = (p, wid) => {
      ensureProductWarehouse(p);
      return Math.max(0, intOr(p.warehouseStocks[wid]));
    };

    const syncProductTotal = p => {
      const stocks = ensureProductWarehouse(p);
      setStockUnits(p, Object.values(stocks).reduce((a, n) => a + intOr(n), 0));
    };

    const movement = (p, type, qty, warehouseId, extra = {}) => {
      const row = {
        id: rid8(),
        pharmacyId: pid,
        productId: p.id,
        productName: p.name,
        type,
        qty: Math.abs(intOr(qty)),
        warehouseId,
        by: c.u.id,
        byName: c.u.name,
        at: new Date().toISOString(),
        ...extra
      };

      movements.push(row);
      writeJson(MOV, movements);
      return row;
    };

    const adjustLots = (p, wid, amount, type, expiry = "", cost = 0, ref = "", batchNo = "") => {
      let remaining = Math.abs(intOr(amount));

      if (amount > 0) {
        const bn = String(batchNo || "").trim().slice(0, 40);
        const same = bn
          ? lots.find(x =>
              x.pharmacyId === pid && x.productId === p.id && x.warehouseId === wid &&
              (x.batchNo || "") === bn && (x.expiry || "") === (expiry || ""))
          : null;

        if (same) {
          same.qty += remaining;
        } else lots.push({
          batchNo: bn,
          id: rid8(),
          pharmacyId: pid,
          productId: p.id,
          warehouseId: wid,
          qty: remaining,
          expiry: expiry || "",
          cost: Number(cost) || 0,
          receivedAt: new Date().toISOString(),
          source: type,
          ref
        });
      } else if (amount < 0) {
        const batches = lots
          .filter(x =>
            x.pharmacyId === pid &&
            x.productId === p.id &&
            x.warehouseId === wid &&
            x.qty > 0
          )
          .sort((a, b) =>
            (a.expiry || "9999").localeCompare(b.expiry || "9999") ||
            a.receivedAt.localeCompare(b.receivedAt)
          );

        if (batches.reduce((n, l) => n + intOr(l.qty), 0) < remaining) return false;

        for (const lot of batches) {
          if (!remaining) break;
          const take = Math.min(lot.qty, remaining);
          lot.qty -= take;
          remaining -= take;
        }

        if (remaining) return false;
      }

      writeJson(LOTS, lots);
      return true;
    };

    const syncProductExpiry = p => {
      const today = new Date().toISOString().slice(0, 10);
      const dates = lots
        .filter(x =>
          x.pharmacyId === pid &&
          x.productId === p.id &&
          x.qty > 0 &&
          x.expiry
        )
        .map(x => x.expiry)
        .sort();

      p.expiry = dates.find(d => d >= today) || dates[0] || "";
    };

    const consumeLots = (p, wid, amount) => {
      let remaining = intOr(amount);
      const allocations = [];
      const today = new Date().toISOString().slice(0, 10);

      const batches = lots
        .filter(x =>
          x.pharmacyId === pid &&
          x.productId === p.id &&
          x.warehouseId === wid &&
          x.qty > 0 &&
          (!x.expiry || x.expiry >= today)
        )
        .sort((a, b) =>
          (a.expiry || "9999").localeCompare(b.expiry || "9999") ||
          a.receivedAt.localeCompare(b.receivedAt)
        );

      if (batches.reduce((n, l) => n + intOr(l.qty), 0) < remaining) return null;

      for (const lot of batches) {
        if (!remaining) break;
        const take = Math.min(lot.qty, remaining);
        lot.qty -= take;
        remaining -= take;
        allocations.push({
          lotId: lot.id,
          batchNo: lot.batchNo || "",
          qty: take,
          expiry: lot.expiry || "",
          cost: Number(lot.cost) || 0
        });
      }

      if (remaining) return null;
      writeJson(LOTS, lots);
      return allocations;
    };

    const restoreSaleLots = (sale, p, wid, amount) => {
      let remaining = intOr(amount);
      sale.lotReturnedByLot = sale.lotReturnedByLot || {};

      const allocations = (sale.lotAllocations && sale.lotAllocations[p.id]) || [];

      for (const a of allocations) {
        if (!remaining) break;
        const already = intOr(sale.lotReturnedByLot[a.lotId]);
        const available = Math.max(0, intOr(a.qty) - already);
        const take = Math.min(available, remaining);

        if (!take) continue;

        lots.push({
          id: rid8(),
          pharmacyId: pid,
          productId: p.id,
          warehouseId: wid,
          qty: take,
          expiry: a.expiry || "",
          batchNo: a.batchNo || "",
          cost: Number(a.cost) || 0,
          receivedAt: new Date().toISOString(),
          source: "sale_return",
          ref: sale.id
        });

        sale.lotReturnedByLot[a.lotId] = already + take;
        remaining -= take;
      }

      if (remaining) {
        lots.push({
          id: rid8(),
          pharmacyId: pid,
          productId: p.id,
          warehouseId: wid,
          qty: remaining,
          expiry: p.expiry || "",
          cost: Number(p.cost) || 0,
          receivedAt: new Date().toISOString(),
          source: "sale_return_fallback",
          ref: sale.id
        });
      }

      writeJson(LOTS, lots);
    };

    const validWh = id => myWarehouses().find(w => w.id === String(id || "")) || defaultWarehouse();

    // إقفال اليوم تلقائياً بعد 24 ساعة من بدايته (عند أول عملية بعد المدة) وفتح يوم جديد، وكل سجلات اليوم القديم محفوظة
    const rollDay = () => {
      const s = shifts.find(x => x.pharmacyId === pid && !x.closedAt);
      if (!s || phone) return; /* الهاتف لا يقفل أو يرحّل وردية */
      const start = new Date(s.dayStart || s.openedAt);
      if (Date.now() - start < 24 * 36e5) return;

      const now = new Date().toISOString();
      const t = sumSales(s.openedAt, now);
      const expected = expectedOf(s, t);

      Object.assign(s, {
        closedAt: now, closedBy: "system", closedByName: "إقفال تلقائي",
        countedCash: expected, expectedCash: expected, diff: 0,
        cashSales: t.cash, cardSales: t.card, walletSales: t.wallet, instapaySales: t.instapay,
        creditSales: t.credit, codSales: t.cod,
        returnsTotal: t.returnsTotal, returnsCash: t.returnsCash, returnsCount: t.returnsCount,
        collectionsCash: t.collectionsCash, collectionsOther: t.collectionsOther,
        supplierCash: t.supplierCash, supplierRefundCash: t.supplierRefundCash,
        expensesCash: t.expensesCash, revenuesCash: t.revenuesCash,
        deliveryFees: t.fees, salesCount: t.count, totalSales: t.total, discounts: t.discount,
        ...detail(s.openedAt, now),
        hours: round2((Date.now() - new Date(s.openedAt)) / 36e5),
        notes: "إقفال تلقائي بعد 24 ساعة", endOfDay: true, autoClosed: true,
        handoverTo: "", handoverToName: ""
      });

      const d = sumSales(s.dayStart || s.openedAt, now);
      const chain = shifts.filter(x => x.pharmacyId === pid && x.dayStart === s.dayStart && x.closedAt);
      s.day = {
        ...d,
        hours: round2((Date.now() - start) / 36e5),
        from: s.dayStart || s.openedAt, to: now,
        shifts: chain.length,
        diff: round2(chain.reduce((a, x) => a + (x.diff || 0), 0))
      };

      shifts.push({
        id: rid8(), pharmacyId: pid, dayStart: now, openedAt: now,
        openedBy: c.u.id, openedByName: c.u.name,
        openingCash: round2(expected - t.card + t.returnsCard), closedAt: "", auto: true, rolledFrom: s.id
      });
      writeJson(SHIFTS, shifts);
      logEvent("day_auto_close", c.u.id, `${s.totalSales}`);
    };

    const ensureShift = () => {
      rollDay();
      if (shifts.some(x => x.pharmacyId === pid && !x.closedAt)) return;

      const t0 = new Date().toISOString();

      shifts.push({
        id: rid8(),
        pharmacyId: pid,
        dayStart: t0,
        openedAt: t0,
        openedBy: c.u.id,
        openedByName: c.u.name,
        openingCash: 0,
        closedAt: "",
        auto: true
      });

      writeJson(SHIFTS, shifts);
    };

    const custBalance = id => round2(
      sales.filter(x => x.pharmacyId === pid && x.customerId === id)
        .reduce((t, x) => t + (x.creditAmount || 0), 0)
      - collections.filter(x =>
        x.pharmacyId === pid && x.type === "customer" && x.customerId === id
      ).reduce((t, x) => t + x.amount, 0)
      - returns.filter(x =>
        x.pharmacyId === pid && x.method === "credit" && x.customerId === id
      ).reduce((t, x) => t + x.amount, 0)
    );

    if (req.method === "GET" && url === "/api/pharmacy/me") {
      json(res, 200, {
        user: { name: c.u.name, role: c.isOwner ? "owner" : "staff" },
        perms: c.perms,
        phone,
        mobileOwner: looksPhone && c.isOwner,
        branch: pid,
        branches: c.isOwner ? [{ id: c.u.id, name: (pharmacies[c.u.id] || {}).name || "الفرع الرئيسي" },
          ...branches.filter(x => x.ownerId === c.u.id).map(x => ({ id: x.id, name: (pharmacies[x.id] || {}).name || x.name, disabled: !!x.disabled }))] : [],
        pharmacy: pharmacies[pid] || { name: "صيدليتي", phone: "", address: "" }
      });
      return true;
    }

    /* تعديل اسم الفرع / إيقافه / حذفه لو فاضي (الفرع الرئيسي مستثنى) */
    if (req.method === "POST" && url === "/api/pharmacy/branches/update") {
      if (!c.isOwner) return deny();
      const b = await readBody(req);
      const br = branches.find(x => x.id === String(b.id) && x.ownerId === c.u.id);
      if (!br) return bad("الفرع غير موجود.", 404);
      if (b.action === "rename") {
        const name = String(b.name || "").trim().slice(0, 80);
        if (!name) return bad("اكتب اسم الفرع.");
        br.name = name;
        pharmacies[br.id] = { phone: "", address: "", ...pharmacies[br.id], name };
      } else if (b.action === "disable" || b.action === "enable") {
        br.disabled = b.action === "disable";
      } else if (b.action === "delete") {
        const used = Object.entries(stores()).some(([k, [a]]) => k !== "warehouses" && a.some(x => x.pharmacyId === br.id));
        if (used || getUsers().some(u => u.role === "staff" && u.pharmacyId === br.id))
          return bad("الفرع عليه بيانات أو موظفين. أوقفه بدل ما تحذفه.");
        for (let i = warehouses.length - 1; i >= 0; i--) if (warehouses[i].pharmacyId === br.id) warehouses.splice(i, 1);
        branches.splice(branches.indexOf(br), 1);
        delete pharmacies[br.id];
        writeJson(WH, warehouses);
      } else return bad("طلب غير معروف.");
      writeJson(BRANCHES, branches);
      writeJson(PHARM, pharmacies);
      json(res, 200, { ok: true });
      return true;
    }

    if (req.method === "POST" && url === "/api/pharmacy/branches/add") {
      if (!c.isOwner) return deny();
      const name = String((await readBody(req)).name || "").trim().slice(0, 80);
      if (!name) { json(res, 400, { error: "اكتب اسم الفرع." }); return true; }
      const id = "br_" + crypto.randomBytes(8).toString("hex");
      branches.push({ id, ownerId: c.u.id, name });
      pharmacies[id] = { name, phone: "", address: "" };
      writeJson(BRANCHES, branches);
      writeJson(PHARM, pharmacies);
      json(res, 200, { ok: true, id });
      return true;
    }

    if (req.method === "POST" && url === "/api/pharmacy/settings") {
      if (!c.isOwner) return deny();

      const b = await readBody(req);

      pharmacies[pid] = {
        name: String(b.name || "").trim().slice(0, 80) || "صيدليتي",
        phone: String(b.phone || "").trim().slice(0, 25),
        address: String(b.address || "").trim().slice(0, 200)
      };

      writeJson(PHARM, pharmacies);
      json(res, 200, { ok: true });
      return true;
    }

    /* ---- إدارة المخزون المتقدمة: مخازن، حركة، جرد، تحليلات ---- */
    if (req.method === "GET" && url === "/api/pharmacy/warehouses") {
      if (!can("inventory_view", "inventory_edit")) return deny();
      defaultWarehouse();
      json(res, 200, {
        warehouses: myWarehouses().map(w => ({ ...w, isDefault: !!w.isDefault }))
      });
      return true;
    }

    if (req.method === "POST" && url === "/api/pharmacy/warehouses/save") {
      if (!can("inventory_edit")) return deny();

      const b = await readBody(req);
      const name = String(b.name || "").trim().slice(0, 80);

      if (name.length < 2) return bad("اكتب اسم مخزن صحيح.");
      if (myWarehouses().some(w =>
        w.name.toLowerCase() === name.toLowerCase() && w.id !== b.id
      )) return bad("اسم المخزن مستخدم بالفعل.", 409);

      let w = b.id ? myWarehouses().find(x => x.id === String(b.id)) : null;
      if (b.id && !w) return bad("المخزن غير موجود.", 404);

      if (!w) {
        w = {
          id: rid8(),
          pharmacyId: pid,
          name,
          code: String(b.code || "").trim().slice(0, 20),
          isDefault: myWarehouses().length === 0,
          createdAt: new Date().toISOString()
        };
        warehouses.push(w);
      } else {
        w.name = name;
      }

      writeJson(WH, warehouses);
      json(res, 200, { ok: true, warehouse: w });
      return true;
    }

    if (req.method === "POST" && url === "/api/pharmacy/warehouses/default") {
      if (!can("inventory_edit")) return deny();

      const b = await readBody(req);
      const w = myWarehouses().find(x => x.id === String(b.id));

      if (!w) return bad("المخزن غير موجود.", 404);

      myWarehouses().forEach(x => x.isDefault = x.id === w.id);
      writeJson(WH, warehouses);
      json(res, 200, { ok: true });
      return true;
    }

    if (req.method === "GET" && url === "/api/pharmacy/stock/movements") {
      if (!can("inventory_view", "inventory_edit")) return deny();

      const q = String(urlSearch(url, "q") || "");
      const list = movements
        .filter(x =>
          x.pharmacyId === pid &&
          (!q ||
            x.productName.toLowerCase().includes(q.toLowerCase()) ||
            x.type.includes(q))
        )
        .slice(-500)
        .reverse();

      json(res, 200, { movements: list, warehouses: myWarehouses() });
      return true;
    }

    if (req.method === "POST" && url === "/api/pharmacy/stock/transfer") {
      if (!can("inventory_edit")) return deny();

      const b = await readBody(req);
      const p = mine().find(x => x.id === String(b.productId));
      const from = myWarehouses().find(w => w.id === String(b.from));
      const to = myWarehouses().find(w => w.id === String(b.to));
      const qty = Number(b.qty);

      if (!p || !from || !to || from.id === to.id) {
        return bad("اختار الصنف ومخزنين مختلفين.");
      }
      if (!Number.isInteger(qty) || qty < 1) {
        return bad("الكمية لازم تكون رقم صحيح أكبر من صفر.");
      }
      if (warehouseUnits(p, from.id) < qty) {
        return bad("الرصيد في مخزن المصدر غير كافٍ.");
      }

      if (!adjustLots(p, from.id, -qty, "transfer_out")) {
        return bad("تعذر خصم الكمية من التشغيلات.");
      }

      adjustLots(p, to.id, qty, "transfer_in", String(b.expiry || p.expiry || ""), Number(p.cost) || 0);

      p.warehouseStocks[from.id] -= qty;
      p.warehouseStocks[to.id] = intOr(p.warehouseStocks[to.id]) + qty;
      syncProductTotal(p);
      syncProductExpiry(p);

      movement(p, "transfer_out", qty, from.id, {
        toWarehouseId: to.id,
        reference: String(b.note || "").slice(0, 100)
      });

      movement(p, "transfer_in", qty, to.id, {
        fromWarehouseId: from.id,
        reference: String(b.note || "").slice(0, 100)
      });

      writeJson(PRODUCTS, products);
      json(res, 200, { ok: true });
      return true;
    }

    if (req.method === "POST" && url === "/api/pharmacy/stock/lots") {
      if (!can("inventory_view", "inventory_edit")) return deny();

      const b = await readBody(req);
      const pidr = String(b.productId || "");
      const wid = String(b.warehouseId || "");

      const rows = lots
        .filter(x =>
          x.pharmacyId === pid &&
          x.productId === pidr &&
          x.qty > 0 &&
          (!wid || x.warehouseId === wid))
        .sort((a, b2) => (a.expiry || "9999").localeCompare(b2.expiry || "9999"))
        .map(x => ({
          id: x.id,
          batchNo: x.batchNo || "",
          expiry: x.expiry || "",
          qty: x.qty,
          warehouseId: x.warehouseId
        }));

      json(res, 200, { lots: rows });
      return true;
    }

    if (req.method === "POST" && url === "/api/pharmacy/stock/damage") {
      if (!can("inventory_edit")) return deny();

      const b = await readBody(req);
      const p = mine().find(x => x.id === String(b.productId));
      const wh = myWarehouses().find(w => w.id === String(b.warehouseId)) || defaultWarehouse();
      const unit = UNITS.includes(b.unit) ? b.unit : "box";
      const n = Number(b.qty);
      const reason = ["damaged", "expired", "lost", "other"].includes(b.reason) ? b.reason : "damaged";
      const note = String(b.note || "").trim().slice(0, 100);

      if (!p) return bad("اختار الصنف.");
      if (!Number.isInteger(n) || n < 1) return bad("الكمية لازم تكون رقم صحيح أكبر من صفر.");

      const size = unitSize(p, unit);
      if (!size) return bad("الوحدة دي غير متاحة للصنف ده.");

      const units = n * size;

      if (warehouseUnits(p, wh.id) < units) return bad("الرصيد في المخزن غير كافٍ.");

      let batch = "", lotExpiry = "";
      const lotId = String(b.lotId || "");

      if (lotId) {
        const lot = lots.find(x =>
          x.id === lotId && x.pharmacyId === pid &&
          x.productId === p.id && x.warehouseId === wh.id);

        if (!lot || lot.qty < units) return bad("كمية التشغيلة المختارة غير كافية.");

        lot.qty -= units;
        batch = lot.batchNo || "";
        lotExpiry = lot.expiry || "";
        writeJson(LOTS, lots);
      } else if (!adjustLots(p, wh.id, -units, "damage")) {
        return bad("تعذر خصم الكمية من التشغيلات.");
      }

      p.warehouseStocks[wh.id] -= units;
      syncProductTotal(p);
      syncProductExpiry(p);

      movement(p, "damaged", units, wh.id, {
        reason,
        lotId,
        batchNo: batch,
        expiry: lotExpiry,
        reference: note
      });

      writeJson(PRODUCTS, products);
      logEvent("stock_damage", c.u.id, `${p.name} × ${units}`);
      json(res, 200, { ok: true });
      return true;
    }

    /* ================= الموردين وفواتير الشراء ================= */
    const mySuppliers = () => suppliers.filter(x => x.pharmacyId === pid);
    const myPurch = () => purchases.filter(x => x.pharmacyId === pid);
    const myPays = () => supplierPayments.filter(x => x.pharmacyId === pid);

    const supplierBalance = sid => round2(
      myPurch().filter(x => x.supplierId === sid && x.type === "invoice").reduce((t, x) => t + x.due, 0) -
      myPurch().filter(x => x.supplierId === sid && x.type === "return").reduce((t, x) => t + (x.settle === "credit" ? x.total : 0), 0) -
      myPays().filter(x => x.supplierId === sid).reduce((t, x) => t + x.amount, 0)
    );

    const nextPurchNo = type => {
      const pre = type === "return" ? "PR-" : "P-";
      const mx = myPurch().filter(x => x.type === type).reduce((m, x) => {
        const k = /-(\d+)$/.exec(x.no || "");
        return k ? Math.max(m, +k[1]) : m;
      }, 0);
      return pre + String(mx + 1).padStart(4, "0");
    };

    if (req.method === "GET" && url === "/api/pharmacy/suppliers") {
      if (!can("inventory_view", "inventory_edit")) return deny();

      json(res, 200, {
        suppliers: mySuppliers().map(s => ({
          ...s,
          balance: supplierBalance(s.id),
          invoices: myPurch().filter(x => x.supplierId === s.id && x.type === "invoice").length
        }))
      });
      return true;
    }

    if (req.method === "POST" && url === "/api/pharmacy/suppliers/save") {
      if (!can("inventory_edit")) return deny();

      const b = await readBody(req);
      const name = String(b.name || "").trim().slice(0, 100);
      const phone = String(b.phone || "").trim().slice(0, 30);
      const notes = String(b.notes || "").trim().slice(0, 200);

      if (!name) return bad("اسم المورد مطلوب.");

      const id = String(b.id || "");
      const dup = mySuppliers().find(x => x.name.toLowerCase() === name.toLowerCase() && x.id !== id);
      if (dup) return bad("المورد ده مسجل قبل كده.", 409);

      if (id) {
        const s = mySuppliers().find(x => x.id === id);
        if (!s) return bad("المورد غير موجود.", 404);
        Object.assign(s, { name, phone, notes });
      } else {
        suppliers.push({ id: rid8(), pharmacyId: pid, name, phone, notes, createdAt: new Date().toISOString() });
      }

      writeJson(SUPP, suppliers);
      logEvent("supplier_save", c.u.id, name);
      json(res, 200, { ok: true });
      return true;
    }

    if (req.method === "POST" && url === "/api/pharmacy/suppliers/pay") {
      if (!can("inventory_edit")) return deny();

      const b = await readBody(req);
      const s = mySuppliers().find(x => x.id === String(b.supplierId));
      const amount = round2(Number(b.amount));
      const method = SUPPLIER_METHODS.includes(b.method) ? b.method : "cash";

      if (!s) return bad("اختار المورد.");
      if (!(amount > 0)) return bad("المبلغ لازم يكون أكبر من صفر.");
      if (amount > supplierBalance(s.id) + 0.001) return bad("المبلغ أكبر من المستحق للمورد.");

      if (method === "cash" && phone) return noCash();
      if (method === "cash") ensureShift(); // الدفع النقدي بيتخصم من خزنة الوردية الحالية

      supplierPayments.push({
        id: rid8(), pharmacyId: pid, supplierId: s.id, supplierName: s.name, invoiceId: String(b.invoiceId || ""),
        amount, method, note: String(b.note || "").trim().slice(0, 100),
        at: new Date().toISOString(), by: c.u.name, byId: c.u.id
      });

      writeJson(SPAY, supplierPayments);
      logEvent("supplier_pay", c.u.id, `${s.name} ${amount}`);
      json(res, 200, { ok: true, balance: supplierBalance(s.id) });
      return true;
    }

    if (req.method === "POST" && url === "/api/pharmacy/suppliers/statement") {
      if (!can("inventory_view", "inventory_edit")) return deny();

      const sb = await readBody(req);
      const s = mySuppliers().find(x => x.id === String(sb.supplierId));
      if (!s) return bad("المورد غير موجود.", 404);

      const rows = [
        ...myPurch().filter(x => x.supplierId === s.id).map(x => ({
          at: x.at,
          kind: x.type === "invoice" ? "فاتورة شراء" : "مرتجع شراء",
          ref: x.no + (x.invoiceNo ? " / " + x.invoiceNo : ""),
          debit: x.type === "invoice" ? x.due : 0,
          credit: x.type === "return" && x.settle === "credit" ? x.total : 0
        })),
        ...myPays().filter(x => x.supplierId === s.id).map(x => ({
          at: x.at, kind: "دفعة (" + ({ cash: "نقدي من الخزنة", card: "فيزا", wallet: "محفظة", instapay: "إنستا باي", owner: "من خارج الخزنة" }[x.method] || x.method) + ")", ref: x.note || "", debit: 0, credit: x.amount
        }))
      ].sort((a, b2) => a.at.localeCompare(b2.at));

      let run = 0;
      for (const r of rows) { run = round2(run + r.debit - r.credit); r.balance = run; }

      json(res, 200, { supplier: s, balance: supplierBalance(s.id), rows });
      return true;
    }

    /* ----- تعديل فاتورة شراء ----- */
    if (req.method === "POST" && url === "/api/pharmacy/purchases/edit") {
      if (!can("inventory_edit")) return deny();
      const b = await readBody(req);
      const inv = myPurch().find(x => x.id === String(b.id) && x.type === "invoice");
      const reason = String(b.reason || "").trim().slice(0, 150);
      if (!inv || inv.cancelled) return bad("الفاتورة غير متاحة للتعديل.");
      if (!reason) return bad("اكتب سبب التعديل.");
      const costs = (inv.items || []).map((l, i) => Number((b.costs || [])[i] ?? l.cost));
      const discount = round2(Number(b.discount || 0));
      const qtys = (inv.items || []).map((l, i) => Number((b.qtys || [])[i] ?? l.qty));
      if (qtys.some(x => !Number.isInteger(x) || x < 1)) return bad("الكمية لازم تكون رقم صحيح أكبر من صفر.");
      if (costs.some(x => !(x >= 0)) || !(discount >= 0)) return bad("السعر أو الخصم غير صحيح.");
      const subtotal = round2(inv.items.reduce((t, l, i) => t + qtys[i] * costs[i], 0));
      const total = round2(subtotal - discount);
      const moneyChanged = qtys.some((x, i) => x !== inv.items[i].qty) || total !== inv.total || costs.some((x, i) => x !== inv.items[i].cost);
      if (moneyChanged && myPurch().some(x => x.type === "return" && x.sourceInvoiceId === inv.id))
        return bad("الفاتورة عليها مرتجع، مينفعش تعدل المبالغ.");
      if (total < 0 || total < inv.paid) return bad("الإجمالي الجديد أقل من المدفوع.");
      /* تخطيط حركة المخزون بالكامل قبل أي تعديل */
      const plan = [], lotLeft = new Map(), stockLeft = new Map();
      for (let i = 0; i < inv.items.length; i++) {
        const l = inv.items[i], diff = qtys[i] - l.qty;
        if (!diff) continue;
        const p = mine().find(x => x.id === l.productId);
        if (!p) return bad(`الصنف ${l.name} غير موجود.`);
        ensureProductWarehouse(p);
        const units = diff * upbOf(p), take = [];
        const have = (stockLeft.get(p) ?? intOr(p.warehouseStocks[inv.warehouseId])) + units;
        if (have < 0) return bad(`رصيد ${l.name} أقل من الكمية المطلوب خصمها.`);
        stockLeft.set(p, have);
        if (units < 0) {
          let need = -units;
          const match = lots.filter(x => x.pharmacyId === pid && x.productId === p.id && x.warehouseId === inv.warehouseId &&
            (x.batchNo || "") === (l.batchNo || "") && (x.expiry || "") === (l.expiry || "") && (x.ref === inv.no || l.batchNo))
            .sort((a, b) => (b.ref === inv.no) - (a.ref === inv.no));
          for (const lot of match) {
            const left = lotLeft.get(lot) ?? lot.qty, n = Math.min(left, need);
            if (n > 0) { take.push([lot, n]); lotLeft.set(lot, left - n); need -= n; }
          }
          if (need) return bad(`جزء من تشغيلة ${l.name} اتباع أو اتحول، مينفعش تقلل الكمية للرقم ده.`);
        }
        plan.push({ p, l, units, take });
      }
      const before = { qtys: inv.items.map(l => l.qty), invoiceNo: inv.invoiceNo, dueDate: inv.dueDate, note: inv.note, discount: inv.discount, total: inv.total, costs: inv.items.map(l => l.cost) };
      for (const { p, l, units, take } of plan) {
        p.warehouseStocks[inv.warehouseId] = intOr(p.warehouseStocks[inv.warehouseId]) + units;
        if (units > 0) adjustLots(p, inv.warehouseId, units, "purchase", l.expiry, l.cost, inv.no, l.batchNo);
        else for (const [lot, n] of take) lot.qty -= n;
        syncProductTotal(p);
        syncProductExpiry(p);
        movement(p, units > 0 ? "purchase_edit_add" : "purchase_edit_remove", Math.abs(units), inv.warehouseId, { reference: inv.no, reason });
      }
      inv.items.forEach((l, i) => {
        if (round2(costs[i]) !== l.cost) Object.assign(l, { listCost: round2(costs[i]), supplierDiscountPct: 0, supplierDiscountAmount: 0 });
        l.qty = qtys[i]; l.cost = round2(costs[i]); l.lineTotal = round2(l.qty * l.cost);
        if (l.supplierDiscountAmount !== undefined) l.supplierDiscountTotal = round2(l.qty * l.supplierDiscountAmount);
      });
      Object.assign(inv, { subtotal, discount, total, due: round2(total - inv.paid),
        invoiceNo: String(b.invoiceNo || "").trim().slice(0, 40), note: String(b.note || "").trim().slice(0, 150),
        dueDate: /^\d{4}-\d{2}-\d{2}$/.test(String(b.dueDate || "")) ? String(b.dueDate) : "" });
      (inv.edits ||= []).push({ at: new Date().toISOString(), by: c.u.name, reason, before });
      for (const l of inv.items) {
        for (const lot of lots)
          if (lot.pharmacyId === pid && lot.productId === l.productId && lot.ref === inv.no &&
              (lot.batchNo || "") === (l.batchNo || "") && (lot.expiry || "") === (l.expiry || "")) lot.cost = l.cost;
        const newer = myPurch().some(x => x !== inv && x.type === "invoice" && x.at > inv.at && (x.items || []).some(i => i.productId === l.productId));
        const p = mine().find(x => x.id === l.productId);
        if (p && !newer) {
          p.cost = l.cost;
          if (l.listCost !== undefined) Object.assign(p, { listCost: l.listCost, supplierDiscountPct: l.supplierDiscountPct, supplierDiscountAmount: l.supplierDiscountAmount });
        }
      }
      writeJson(LOTS, lots);
      writeJson(PRODUCTS, products);
      writeJson(PURCH, purchases);
      logEvent("purchase_edit", c.u.id, `${inv.no} ${reason}`);
      json(res, 200, { ok: true });
      return true;
    }
    /* ----- تعيين مندوب لأوردر ----- */
    if (req.method === "POST" && url === "/api/pharmacy/deliveries/assign") {
      if (!can("pos")) return deny();
      const b = await readBody(req);
      const sale = sales.find(x => x.pharmacyId === pid && x.id === String(b.saleId) && x.type === "delivery");
      if (!sale || !sale.delivery || sale.delivery.status === "delivered") return bad("الأوردر غير متاح.");
      const driver = driverList().find(u => u.id === String(b.driverId));
      if (b.driverId && !driver) return bad("المندوب غير موجود.");
      sale.delivery.driverId = driver ? driver.id : "";
      sale.delivery.driver = driver ? driver.name : "";
      writeJson(SALES, sales);
      json(res, 200, { ok: true });
      return true;
    }
    /* ----- تسوية عهدة السائق بدون تغيير حالة الطلبات ----- */
    if (req.method === "POST" && url === "/api/pharmacy/deliveries/settle") {
      if (!can("pos")) return deny();
      const b = await readBody(req);
      const ids = new Set(Array.isArray(b.saleIds) ? b.saleIds.map(String) : []);
      const list = sales.filter(x => x.pharmacyId === pid && ids.has(x.id) && x.type === "delivery" && x.delivery && x.delivery.status === "delivered" && !x.delivery.collected && x.codAmount > 0);
      if (!list.length) return bad("مفيش مبالغ للتسوية.");
      ensureShift();
      for (const x of list) {
        collections.push({ id: rid8(), pharmacyId: pid, type: "cod", saleId: x.id, invoiceNo: x.invoiceNo, amount: x.codAmount,
          method: "cash", createdAt: new Date().toISOString(), by: c.u.id, byName: c.u.name, driver: x.delivery.driver || "" });
        x.delivery.collected = true;
      }
      writeJson(COLLECT, collections);
      writeJson(SALES, sales);
      json(res, 200, { ok: true });
      return true;
    }
    /* ----- السجل المالي (للمالك) ----- */
    if (req.method === "GET" && url === "/api/pharmacy/finlog") {
      if (!c.isOwner) return deny();
      const rows = [], add = (at, type, ref, amount, by, note = "") => rows.push({ at, type, ref, amount, by, note });
      const own = a => a.filter(x => x.pharmacyId === pid);
      own(sales).forEach(x => add(x.at || x.createdAt, "بيع", x.invoiceNo, x.total, x.byName || x.by));
      own(returns).forEach(x => add(x.at || x.createdAt, "مرتجع بيع", x.invoiceNo, x.total ?? x.amount, x.byName || x.by));
      own(collections).forEach(x => add(x.createdAt || x.at, "تحصيل", x.invoiceNo, x.amount, x.byName || x.by));
      own(expenses).forEach(x => add(x.at, x.kind === "income" ? "إيراد" : "مصروف", x.category, x.amount, x.byName, x.note));
      own(supplierPayments).forEach(x => add(x.at, "دفعة مورد", x.supplierName, x.amount, x.by, x.note));
      myPurch().forEach(x => {
        add(x.at, x.type === "return" ? "مرتجع شراء" : "فاتورة شراء", x.no, x.cancelled ? x.cancelled.total : x.total, x.by);
        if (x.cancelled) add(x.cancelled.at, "إلغاء شراء", x.no, x.cancelled.total, x.cancelled.by, x.cancelled.reason);
        (x.edits || []).forEach(d => add(d.at, "تعديل شراء", x.no, x.total, d.by, `${d.reason} (الإجمالي قبل: ${d.before.total})`));
      });
      rows.sort((a, b) => String(b.at).localeCompare(String(a.at)));
      json(res, 200, { rows: rows.slice(0, 1000) });
      return true;
    }
    /* ----- المندوبين ----- */
        if (req.method === "GET" && url === "/api/pharmacy/drivers") {
      if (!can("pos")) return deny();
      json(res, 200, { drivers: driverList().map(u => ({ id: u.id, name: u.name })) });
      return true;
    }
    if (req.method === "GET" && url === "/api/pharmacy/deliveries/custody") {
      if (!can("pos")) return deny();
      json(res, 200, { deliveries: sales.filter(x => x.pharmacyId === pid && x.type === "delivery" && x.delivery &&
        (x.delivery.status !== "delivered" || (!x.delivery.collected && x.codAmount > 0))).reverse() });
      return true;
    }
    if (url.startsWith("/api/pharmacy/driver/")) {
      if (!can("driver")) return deny();
      const own = x => x.pharmacyId === pid && x.type === "delivery" && x.delivery && x.delivery.driverId === c.u.id;
      if (req.method === "GET" && url === "/api/pharmacy/driver/orders") {
        json(res, 200, { orders: sales.filter(x => own(x) && (x.delivery.status !== "delivered" || (!x.delivery.collected && x.codAmount > 0)))
          .map(x => ({ id: x.id, invoiceNo: x.invoiceNo, name: x.delivery.name, phone: x.delivery.phone, address: x.delivery.address,
            status: x.delivery.status, amount: x.delivery.collected ? 0 : x.codAmount || 0 })) });
        return true;
      }
      if (req.method === "POST" && url === "/api/pharmacy/driver/delivered") {
        const b = await readBody(req);
        const sale = sales.find(x => own(x) && x.id === String(b.saleId));
        if (!sale || sale.delivery.status === "delivered") return bad("الأوردر غير متاح.");
        sale.delivery.status = "delivered";
        sale.delivery.deliveredAt = new Date().toISOString();
        writeJson(SALES, sales);
        json(res, 200, { ok: true });
        return true;
      }
    }

    /* ----- عروض أسعار الموردين ----- */
    if (req.method === "GET" && url === "/api/pharmacy/quotes") {
      if (!can("inventory_view", "inventory_edit")) return deny();
      json(res, 200, { quotes: quotes.filter(q => q.pharmacyId === pid).slice(-500).reverse() });
      return true;
    }
    if (req.method === "POST" && url === "/api/pharmacy/quotes") {
      if (!can("inventory_edit")) return deny();
      const b = await readBody(req);
      const sup = mySuppliers().find(x => x.id === String(b.supplierId));
      const p = mine().find(x => x.id === String(b.productId));
      const price = round2(Number(b.price));
      if (!sup || !p) return bad("اختار المورد والصنف.");
      if (!(price > 0)) return bad("اكتب سعر صحيح.");
      quotes.push({ id: rid8(), pharmacyId: pid, supplierId: sup.id, supplierName: sup.name,
        productId: p.id, name: p.name, price,
        validUntil: /^\d{4}-\d{2}-\d{2}$/.test(String(b.validUntil || "")) ? String(b.validUntil) : "",
        at: new Date().toISOString(), by: c.u.name });
      writeJson(QUOTES, quotes);
      json(res, 200, { ok: true });
      return true;
    }
    /* ----- إلغاء فاتورة شراء ----- */
    if (req.method === "POST" && url === "/api/pharmacy/purchases/cancel") {
      if (!can("inventory_edit")) return deny();
      const b = await readBody(req);
      const inv = myPurch().find(x => x.id === String(b.id) && x.type === "invoice");
      const reason = String(b.reason || "").trim().slice(0, 150);
      if (!inv || inv.cancelled) return bad("الفاتورة غير موجودة أو ملغاة بالفعل.");
      if (!reason) return bad("اكتب سبب الإلغاء.");
      if (inv.paid > 0) return bad("الفاتورة عليها مبلغ مدفوع، استخدم مرتجع الشراء.");
      if (myPurch().some(x => x.type === "return" && x.sourceInvoiceId === inv.id))
        return bad("الفاتورة عليها مرتجع، مينفعش تتلغي.");
      const need = new Map();
      for (const l of inv.items) {
        const p = mine().find(x => x.id === l.productId);
        if (!p) return bad(`الصنف ${l.name} غير موجود.`);
        ensureProductWarehouse(p);
        need.set(p, (need.get(p) || 0) + l.qty * upbOf(p));
      }
      for (const [p, u] of need) {
        const inLots = lots.filter(x => x.pharmacyId === pid && x.productId === p.id && x.warehouseId === inv.warehouseId)
          .reduce((t, x) => t + x.qty, 0);
        if (intOr(p.warehouseStocks[inv.warehouseId]) < u || inLots < u)
          return bad(`رصيد ${p.name} في المخزن أقل من كمية الفاتورة.`);
      }
      for (const [p, u] of need) {
        p.warehouseStocks[inv.warehouseId] -= u;
        adjustLots(p, inv.warehouseId, -u, "purchase_cancel");
        syncProductTotal(p);
        syncProductExpiry(p);
        movement(p, "purchase_cancel", u, inv.warehouseId, { reference: inv.no, reason });
      }
      inv.cancelled = { at: new Date().toISOString(), by: c.u.name, reason, total: inv.total, items: inv.items };
      inv.items = [];
      inv.subtotal = inv.discount = inv.total = inv.due = 0;
      writeJson(PRODUCTS, products);
      writeJson(PURCH, purchases);
      logEvent("purchase_cancel", c.u.id, `${inv.no} ${reason}`);
      json(res, 200, { ok: true });
      return true;
    }
    /* ----- مبيعات آخر 30 يوم (لاقتراح الطلبية) ----- */
    if (req.method === "GET" && url === "/api/pharmacy/sold30") {
      if (!can("inventory_view", "inventory_edit")) return deny();
      const since = Date.now() - 30 * 864e5, sold = {};
      for (const m of movements)
        if (m.pharmacyId === pid && m.type === "sale" && new Date(m.at).getTime() >= since)
          sold[m.productId] = (sold[m.productId] || 0) + m.qty;
      const perBox = {};
      for (const p of mine()) perBox[p.id] = (sold[p.id] || 0) / upbOf(p);
      json(res, 200, { sold: perBox });
      return true;
    }

    if (req.method === "GET" && url === "/api/pharmacy/purchases") {
      if (!can("inventory_view", "inventory_edit")) return deny();
      const rest = new Map(), key = x => x.dueDate || x.at;
      for (const sup of mySuppliers()) {
        const invs = myPurch().filter(x => x.supplierId === sup.id && x.type === "invoice").sort((a, b) => key(a).localeCompare(key(b)));
        invs.forEach(x => rest.set(x.id, x.due));
        let pool = myPurch().filter(x => x.supplierId === sup.id && x.type === "return" && x.settle === "credit").reduce((t, x) => t + x.total, 0);
        const apply = (x, amount) => { const used = Math.min(rest.get(x.id), amount); rest.set(x.id, round2(rest.get(x.id) - used)); return round2(amount - used); };
        for (const pay of myPays().filter(x => x.supplierId === sup.id)) {
          const target = invs.find(x => x.id === pay.invoiceId);
          pool = round2(pool + (target ? apply(target, pay.amount) : pay.amount));
        }
        for (const x of invs) pool = apply(x, pool);
      }
      json(res, 200, { purchases: myPurch().slice(-200).reverse().map(x => ({ ...x, remaining: rest.get(x.id) ?? 0 })) });
      return true;
    }

    // سجل أسعار الشراء الفعلية لمقارنة الموردين حسب الصنف.
    if (req.method === "GET" && url === "/api/pharmacy/suppliers/prices") {
      if (!can("inventory_view", "inventory_edit")) return deny();
      const history = myPurch().filter(x => x.type === "invoice").flatMap(inv =>
        (inv.items || []).map(line => ({
          productId: line.productId, productName: line.name, supplierId: inv.supplierId,
          supplierName: inv.supplierName, cost: Number(line.cost) || 0,
          at: inv.at, invoiceNo: inv.no, supplierInvoiceNo: inv.invoiceNo || "",
          dueDate: inv.dueDate || ""
        }))
      ).sort((a, b) => String(b.at).localeCompare(String(a.at)));
      json(res, 200, { prices: history.slice(0, 1500) });
      return true;
    }

    if (req.method === "POST" && url === "/api/pharmacy/purchases") {
      if (!can("inventory_edit")) return deny();

      const b = await readBody(req);
      const sup = mySuppliers().find(x => x.id === String(b.supplierId));
      const wh = myWarehouses().find(w => w.id === String(b.warehouseId)) || defaultWarehouse();
      const raw = Array.isArray(b.items) ? b.items.slice(0, 200) : [];

      if (!sup) return bad("اختار المورد.");
      if (!raw.length) return bad("الفاتورة فاضية.");

      const lines = [];

      for (const it of raw) {
        const qty = Number(it.qty);
        const cost = Number(it.cost);
        const expiry = String(it.expiry || "").trim();
        const batchNo = String(it.batchNo || "").trim().slice(0, 40);
        const p = mine().find(x => x.id === String(it.productId));

        if (!p) return bad("في صنف غير موجود في الفاتورة.");
        if (!Number.isInteger(qty) || qty < 1) return bad(`كمية غير صحيحة: ${p.name}.`);
        if (!(cost >= 0)) return bad(`سعر الشراء غير صحيح: ${p.name}.`);
        if (expiry && !/^\d{4}-\d{2}-\d{2}$/.test(expiry)) return bad(`تاريخ الصلاحية غير صحيح: ${p.name}.`);

        lines.push({ p, qty, cost: round2(cost), expiry, batchNo });
      }

      const subtotal = round2(lines.reduce((t, l) => t + l.qty * l.cost, 0));
      const discount = round2(Number(b.discount || 0));
      const paid = round2(Number(b.paid || 0));

      if (!(discount >= 0) || discount > subtotal) return bad("الخصم غير صحيح.");

      const total = round2(subtotal - discount);

      if (!(paid >= 0) || paid > total) return bad("المدفوع لازم يكون بين صفر وإجمالي الفاتورة.");

      const paidMethod = SUPPLIER_METHODS.includes(b.paidMethod) ? b.paidMethod : "cash";
      if (phone && paid > 0 && paidMethod === "cash") return noCash();
      if (paid > 0 && paidMethod === "cash") ensureShift();

      const now = new Date().toISOString();
      const poNo = nextPurchNo("invoice");

      for (const l of lines) {
        const p = l.p;
        ensureProductWarehouse(p);

        const units = l.qty * upbOf(p);
        p.warehouseStocks[wh.id] = intOr(p.warehouseStocks[wh.id]) + units;

        adjustLots(p, wh.id, units, "purchase", l.expiry, l.cost, poNo, l.batchNo);
        p.cost = l.cost;
        p.updatedAt = now;
        syncProductTotal(p);
        syncProductExpiry(p);

        movement(p, "receiving", units, wh.id, {
          expiry: l.expiry, batchNo: l.batchNo, cost: l.cost,
          supplierId: sup.id, purchaseNo: poNo, reference: poNo
        });
      }

      purchases.push({
        id: rid8(), pharmacyId: pid, type: "invoice", no: poNo,
        invoiceNo: String(b.invoiceNo || "").trim().slice(0, 40),
        supplierId: sup.id, supplierName: sup.name, warehouseId: wh.id,
        at: now, by: c.u.name,
        items: lines.map(l => ({
          productId: l.p.id, name: l.p.name, qty: l.qty, cost: l.cost,
          expiry: l.expiry, batchNo: l.batchNo, lineTotal: round2(l.qty * l.cost)
        })),
        subtotal, discount, total, paid, paidMethod, due: round2(total - paid),
        dueDate: /^\d{4}-\d{2}-\d{2}$/.test(String(b.dueDate || "")) ? String(b.dueDate) : "",
        note: String(b.note || "").trim().slice(0, 150)
      });

      writeJson(PRODUCTS, products);
      writeJson(PURCH, purchases);
      logEvent("purchase", c.u.id, `${poNo} ${sup.name} ${total}`);
      json(res, 200, { ok: true, no: poNo, total, due: round2(total - paid) });
      return true;
    }


    /* ---- طلبية موحدة: إضافة/تحديث منتجات + استلام بضاعة + فاتورة مورد (اختياري) ---- */
    if (req.method === "POST" && url === "/api/pharmacy/orders") {
      if (!can("inventory_edit")) return deny();

      const b = await readBody(req);
      const raw = Array.isArray(b.items) ? b.items.slice(0, 200) : [];
      if (!raw.length) return bad("الطلبية فاضية.");

      const wh = myWarehouses().find(w => w.id === String(b.warehouseId)) || defaultWarehouse();
      const supId = String(b.supplierId || "");
      const sup = supId ? mySuppliers().find(x => x.id === supId) : null;
      if (supId && !sup) return bad("المورد غير موجود.");

      const has0 = v => v !== undefined && v !== null && String(v).trim() !== "";
      const findProduct = l => {
        if (l.productId) return mine().find(x => x.id === l.productId) || null;
        if (l.barcode) return mine().find(x => hasCode(x, l.barcode)) ||
        mine().find(x => !x.barcode && x.name.trim().toLowerCase() === l.name.toLowerCase()) || null;
        return mine().find(x => x.name.trim().toLowerCase() === l.name.toLowerCase()) || null;
      };

      const lines = [];
      for (const it of raw) {
        const l = {
          productId: String(it.productId || ""),
          name: String(it.name || "").trim().slice(0, 120),
          barcode: parseScan(it.barcode).barcode.slice(0, 50),
          qty: has0(it.qty) ? Number(it.qty) : 0,
          // it.cost = سعر الشراء للعلبة قبل خصم المورد. الخصم بيتحسب هنا مرة واحدة بس
          cost: has0(it.cost) ? Number(it.cost) : 0,
          discPct: has0(it.supplierDiscount) ? Number(it.supplierDiscount) : 0,
          costGiven: has0(it.cost),
          price: has0(it.price) ? Number(it.price) : null,
          minQty: has0(it.minQty) ? Number(it.minQty) : null,
          expiry: String(it.expiry || "").trim(),
          batchNo: String(it.batchNo || "").trim().slice(0, 40),
          unitsSet: !!it.unitsSet,
          spb: intOr(it.stripsPerBox),
          pps: intOr(it.pillsPerStrip),
          active: String(it.activeIngredient || "").trim().slice(0, 80),
          location: String(it.location || "").trim().slice(0, 80),
          details: Object.fromEntries(EXTRA_FIELDS.map(k => [k, String(it[k] || "").trim().slice(0, 150)]).filter(([, v]) => v))
        };

        const extraRaw = Array.isArray(it.extraBarcodes) ? it.extraBarcodes : String(it.extraBarcodes || "").split(/[\s,،;]+/);
        l.extra = [...new Set(extraRaw.map(x => parseScan(x).barcode.slice(0, 50)).filter(x => x && x !== l.barcode))].slice(0, 10);

        let p = findProduct(l);
        if (l.productId && !p) { l.productId = ""; p = findProduct(l); }
        if (!l.name) l.name = p ? p.name : "";
        if (!l.name) return bad("في صنف من غير اسم.");

        if (!Number.isInteger(l.qty) || l.qty < 0) return bad(`كمية غير صحيحة: ${l.name}.`);
        if (!(l.cost >= 0)) return bad(`سعر الشراء غير صحيح: ${l.name}.`);
        if (!(l.discPct >= 0 && l.discPct <= 100)) return bad(`خصم المورد لازم يكون من 0 إلى 100%: ${l.name}.`);
        if (l.discPct > 0 && !(l.cost > 0)) return bad(`اكتب سعر الشراء قبل الخصم: ${l.name}.`);
        l.listCost = round2(l.cost);
        l.discAmount = round2(l.listCost * l.discPct / 100);
        l.cost = round2(l.listCost - l.discAmount);
        if (l.price !== null && !(l.price >= 0)) return bad(`سعر البيع غير صحيح: ${l.name}.`);
        if (!p && l.price === null) return bad(`اكتب سعر البيع للصنف الجديد: ${l.name}.`);
        if (l.minQty !== null && (!Number.isInteger(l.minQty) || l.minQty < 0)) return bad(`حد الطلب غير صحيح: ${l.name}.`);
        if (l.expiry && !/^\d{4}-\d{2}-\d{2}$/.test(l.expiry)) return bad(`تاريخ الصلاحية غير صحيح: ${l.name}.`);
        if (l.spb > 1000 || l.pps > 1000) return bad(`عدد الشرائط/الأقراص غير صحيح: ${l.name}.`);

        for (const code of [l.barcode, ...l.extra].filter(Boolean)) {
          const other = mine().find(x => hasCode(x, code) && (!p || x.id !== p.id));
          if (other) return bad(`الباركود ${code} مستخدم لمنتج آخر (${other.name}).`, 409);
        }

        if (lines.some(o => o.name.toLowerCase() !== l.name.toLowerCase() && [o.barcode, ...o.extra].some(x => x && [l.barcode, ...l.extra].includes(x))))
        return bad(`نفس الباركود متسجل لصنفين في الطلبية: ${l.name}.`, 409);
      lines.push(l);
      }

      const stockLines = lines.filter(l => l.qty > 0);
      const subtotal = round2(stockLines.reduce((t, l) => t + l.qty * l.cost, 0));
      let discount = 0, paid = 0, paidMethod = "cash";

      if (sup && stockLines.length) {
        discount = round2(Number(b.discount || 0));
        paid = round2(Number(b.paid || 0));
        paidMethod = SUPPLIER_METHODS.includes(b.paidMethod) ? b.paidMethod : "cash";
        if (!(discount >= 0) || discount > subtotal) return bad("الخصم غير صحيح.");
        if (!(paid >= 0) || paid > round2(subtotal - discount)) return bad("المدفوع لازم يكون بين صفر وإجمالي الفاتورة.");
      }

      const total = round2(subtotal - discount);
      const now = new Date().toISOString();
      const invoice = !!(sup && stockLines.length);
      const poNo = invoice ? nextPurchNo("invoice") : "";
      if (phone && paid > 0 && paidMethod === "cash") return noCash();
      if (invoice && paid > 0 && paidMethod === "cash") ensureShift();

      const invItems = [];
      const warnings = [];
      let created = 0, updated = 0;

      for (const l of lines) {
        let p = findProduct(l);

        if (!p) {
          p = {
            id: crypto.randomBytes(8).toString("hex"), pharmacyId: pid,
            name: l.name, barcode: l.barcode, extraBarcodes: l.extra,
            price: round2(l.price), cost: round2(l.cost), qty: 0, loose: 0,
            minQty: l.minQty === null ? 5 : l.minQty, expiry: "",
            stripsPerBox: l.spb, pillsPerStrip: l.pps,
            activeIngredient: l.active, location: l.location, ...l.details, createdAt: now
          };
          products.unshift(p);
          created++;
        } else {
          p.name = l.name || p.name;
          if (l.price !== null) p.price = round2(l.price);
          if (l.minQty !== null) p.minQty = l.minQty;
          if (l.active) p.activeIngredient = l.active;
          if (l.location) p.location = l.location;
          Object.assign(p, l.details);
          if (l.costGiven && l.listCost > 0) p.cost = l.cost;
          if (l.barcode && !hasCode(p, l.barcode)) {
            if (!p.barcode) p.barcode = l.barcode;
            else p.extraBarcodes = [...(p.extraBarcodes || []), l.barcode].slice(0, 10);
          }
          if (l.extra.length) p.extraBarcodes = [...new Set([...(p.extraBarcodes || []), ...l.extra.filter(x => x !== p.barcode)])].slice(0, 10);

          if ((l.unitsSet || l.spb || l.pps) && (l.spb !== intOr(p.stripsPerBox) || l.pps !== intOr(p.pillsPerStrip))) {
            ensureProductWarehouse(p);
            const next = {
              stripsPerBox: l.unitsSet || l.spb ? l.spb : intOr(p.stripsPerBox),
              pillsPerStrip: l.unitsSet || l.pps ? l.pps : intOr(p.pillsPerStrip)
            };
            const oldUpb = upbOf(p), newUpb = upbOf(next);
            if (oldUpb === 1 && newUpb > 1) {
              splitBoxes(p, newUpb, { lots, movements, sales, purchases, stocktakes });
              Object.assign(p, next);
              [[LOTS, lots], [MOV, movements], [SALES, sales], [PURCH, purchases], [COUNTS, stocktakes]].forEach(([f, d]) => writeJson(f, d));
            } else if (stockUnits(p) === 0) Object.assign(p, next);
            else warnings.push(`تقسيم العلبة لـ ${p.name} لم يتغير: الصنف متقسم قبل كده وعليه رصيد.`);
          }
          p.updatedAt = now;
          updated++;
        }

        ensureProductWarehouse(p);

        if (l.qty > 0 || (l.costGiven && l.listCost > 0))
          Object.assign(p, { listCost: l.listCost, supplierDiscountPct: l.discPct, supplierDiscountAmount: l.discAmount });

        if (l.qty > 0) {
          const units = l.qty * upbOf(p);
          p.warehouseStocks[wh.id] = intOr(p.warehouseStocks[wh.id]) + units;
          p.cost = round2(l.cost);
          adjustLots(p, wh.id, units, invoice ? "purchase" : "receiving", l.expiry, l.cost, poNo, l.batchNo);
          movement(p, "receiving", units, wh.id, {
            expiry: l.expiry, batchNo: l.batchNo, cost: l.cost,
            ...(invoice ? { supplierId: sup.id, purchaseNo: poNo, reference: poNo } : {})
          });
          invItems.push({
            productId: p.id, name: p.name, qty: l.qty, cost: round2(l.cost),
            listCost: l.listCost, supplierDiscountPct: l.discPct, supplierDiscountAmount: l.discAmount,
            supplierDiscountTotal: round2(l.qty * l.discAmount),
            expiry: l.expiry, batchNo: l.batchNo, lineTotal: round2(l.qty * l.cost)
          });
        }

        syncProductTotal(p);
        syncProductExpiry(p);

        const trusted = l.barcode && ctx.barcodes?.find(l.barcode);
        if (trusted && trusted.name.trim().toLowerCase() !== p.name.trim().toLowerCase())
          warnings.push(`راجع: الباركود ${l.barcode} مسجل مركزياً باسم «${trusted.name}» وليس «${p.name}».`);
        learn(l.barcode || p.barcode, p);
      }

      if (invoice) {
        purchases.push({
          id: rid8(), pharmacyId: pid, type: "invoice", no: poNo,
          invoiceNo: String(b.invoiceNo || "").trim().slice(0, 40),
          supplierId: sup.id, supplierName: sup.name, warehouseId: wh.id,
          at: now, by: c.u.name, items: invItems,
          subtotal, discount, total, paid, paidMethod, due: round2(total - paid),
          dueDate: /^\d{4}-\d{2}-\d{2}$/.test(String(b.dueDate || "")) ? String(b.dueDate) : "",
          note: String(b.note || "").trim().slice(0, 150)
        });
        writeJson(PURCH, purchases);
      }

      if (stockLines.length) {
        receivings.push({
          pharmacyId: pid, at: now, by: c.u.name, warehouseId: wh.id,
          count: stockLines.length, qty: stockLines.reduce((t, l) => t + l.qty, 0)
        });
        writeJson(RECV, receivings);
      }

      writeJson(PRODUCTS, products);
      writeJson(CATALOG, catalog);
      logEvent("order", c.u.id, `${lines.length} صنف (${created} جديد)${invoice ? " " + poNo + " " + sup.name + " " + total : ""}`);

      json(res, 200, { ok: true, count: lines.length, created, updated, no: poNo, total: invoice ? total : 0, due: invoice ? round2(total - paid) : 0, warnings });
      return true;
    }

    if (req.method === "POST" && url === "/api/pharmacy/purchases/return") {
      if (!can("inventory_edit")) return deny();

      const b = await readBody(req);
      const sup = mySuppliers().find(x => x.id === String(b.supplierId));
      const wh = myWarehouses().find(w => w.id === String(b.warehouseId)) || defaultWarehouse();
      const settle = b.settle === "cash" ? "cash" : "credit";
      const raw = Array.isArray(b.items) ? b.items.slice(0, 100) : [];
      const sourceInvoiceNo = String(b.sourceInvoiceNo || "").trim().slice(0, 40);
      const sourceInvoice = sourceInvoiceNo ? myPurch().find(x => x.type === "invoice" && x.supplierId === sup?.id && (x.no === sourceInvoiceNo || x.invoiceNo === sourceInvoiceNo)) : null;

      if (!sup) return bad("اختار المورد.");
      if (sourceInvoiceNo && !sourceInvoice) return bad("فاتورة الشراء الأصلية غير موجودة لهذا المورد.", 404);
      if (!raw.length) return bad("اختار صنف للمرتجع.");

      const lines = [];
      const need = new Map();

      for (const it of raw) {
        const p = mine().find(x => x.id === String(it.productId));
        const unit = UNITS.includes(it.unit) ? it.unit : "box";
        const n = Number(it.qty);

        if (!p) return bad("في صنف غير موجود.");
        if (!Number.isInteger(n) || n < 1) return bad(`كمية غير صحيحة: ${p.name}.`);

        const size = unitSize(p, unit);
        if (!size) return bad(`الوحدة غير متاحة للصنف: ${p.name}.`);

        const units = n * size;
        const lotId = String(it.lotId || "");

        if (lotId) {
          const lot = lots.find(x => x.id === lotId && x.pharmacyId === pid && x.productId === p.id && x.warehouseId === wh.id);
          if (!lot || lot.qty < units) return bad(`كمية التشغيلة غير كافية: ${p.name}.`);
        }

        need.set(p.id, (need.get(p.id) || 0) + units);
        if (warehouseUnits(p, wh.id) < need.get(p.id)) return bad(`الرصيد غير كافٍ: ${p.name}.`);

        // عند ربط المرتجع بفاتورة أصلية نستخدم تكلفة الصنف المسجلة في تلك الفاتورة.
        const sourceLine = sourceInvoice?.items?.find(x => x.productId === p.id);
        if (sourceInvoice && !sourceLine) return bad(`الصنف ${p.name} غير موجود في فاتورة الشراء الأصلية.`);
        const perUnit = sourceLine
          ? (Number(sourceLine.cost) || 0) / upbOf(p)
          : (Number(it.cost) >= 0 && it.cost !== undefined && it.cost !== "" ? Number(it.cost) : Number(p.cost) || 0) / upbOf(p);
        lines.push({ p, units, lotId, perUnit, unit, n });
      }

      if (sourceInvoice) {
        for (const line of lines) {
          const original = sourceInvoice.items.find(x => x.productId === line.p.id);
          const alreadyReturned = myPurch().filter(x => x.type === "return" && x.sourceInvoiceId === sourceInvoice.id)
            .flatMap(x => x.items || []).filter(x => x.productId === line.p.id)
            .reduce((sum, x) => sum + Number(x.units || (Number(x.qty) || 0) * unitSize(line.p, x.unit || "box")), 0);
          const originalUnits = Number(original.qty || 0) * upbOf(line.p);
          const requestedUnits = lines.filter(x => x.p.id === line.p.id).reduce((sum, x) => sum + x.units, 0);
          if (alreadyReturned + requestedUnits > originalUnits) return bad(`كمية المرتجع أكبر من الكمية الموجودة في الفاتورة الأصلية: ${line.p.name}.`);
        }
      }

      const now = new Date().toISOString();
      const prNo = nextPurchNo("return");
      if (settle === "cash") ensureShift();

      for (const l of lines) {
        const p = l.p;
        let batchNo = "", expiry = "";

        if (l.lotId) {
          const lot = lots.find(x => x.id === l.lotId);
          lot.qty -= l.units;
          batchNo = lot.batchNo || "";
          expiry = lot.expiry || "";
          writeJson(LOTS, lots);
        } else if (!adjustLots(p, wh.id, -l.units, "purchase_return")) {
          return bad(`تعذر خصم الكمية من التشغيلات: ${p.name}.`);
        }

        p.warehouseStocks[wh.id] -= l.units;
        syncProductTotal(p);
        syncProductExpiry(p);

        movement(p, "purchase_return", l.units, wh.id, {
          supplierId: sup.id, batchNo, expiry, reference: prNo
        });
      }

      const total = round2(lines.reduce((t, l) => t + l.units * l.perUnit, 0));

      purchases.push({
        id: rid8(), pharmacyId: pid, type: "return", no: prNo, invoiceNo: "",
        supplierId: sup.id, supplierName: sup.name, warehouseId: wh.id,
        sourceInvoiceId: sourceInvoice?.id || "", sourceInvoiceNo: sourceInvoice?.no || sourceInvoiceNo,
        at: now, by: c.u.name, settle,
        items: lines.map(l => ({ productId: l.p.id, name: l.p.name, qty: l.n, unit: l.unit, units: l.units, lineTotal: round2(l.units * l.perUnit) })),
        subtotal: total, discount: 0, total, paid: 0, due: 0,
        note: String(b.note || "").trim().slice(0, 150)
      });

      writeJson(PRODUCTS, products);
      writeJson(PURCH, purchases);
      logEvent("purchase_return", c.u.id, `${prNo} ${sup.name} ${total}`);
      json(res, 200, { ok: true, no: prNo, total });
      return true;
    }

    if (req.method === "POST" && url === "/api/pharmacy/branches/transfer") {
      if (!c.isOwner) return deny();
      const b = await readBody(req);
      const to = String(b.to || ""), n = Number(b.qty);
      if (branches.some(x => x.id === to && x.disabled)) return bad("الفرع ده موقوف.");
      if (to === pid || !(to === c.u.id || branches.some(x => x.id === to && x.ownerId === c.u.id))) return bad("اختار فرع تاني.");
      const p = mine().find(x => x.id === String(b.productId));
      if (!p || !Number.isInteger(n) || n < 1) return bad("اختار الصنف وعدد علب صحيح.");
      const size = upbOf(p), units = n * size, src = b.fromWarehouse
        ? myWarehouses().find(x => x.id === String(b.fromWarehouse)) : defaultWarehouse(), today = new Date().toISOString().slice(0, 10);
      if (!src) return bad("المخزن المصدر غير موجود.");
      if (b.toWarehouse && !warehouses.some(x => x.id === String(b.toWarehouse) && x.pharmacyId === to)) return bad("المخزن المستلم غير موجود.");
      ensureProductWarehouse(p);
      const usable = lots.filter(l => l.pharmacyId === pid && l.productId === p.id && l.warehouseId === src.id && (!l.expiry || l.expiry >= today))
        .reduce((t, l) => t + intOr(l.qty), 0);
      if (Math.min(usable, warehouseUnits(p, src.id)) < units) return bad("الرصيد الصالح في المخزن المختار مش كفاية.");
      let q = products.find(x => x.pharmacyId === to && (codesOf(p).some(k => hasCode(x, k)) || x.name === p.name));
      if (q && upbOf(q) !== size) return bad("الصنف في الفرع التاني متسجل بعبوة مختلفة. وحّد العبوة الأول.");

      let w = warehouses.find(x => x.pharmacyId === to && x.isDefault) || warehouses.find(x => x.pharmacyId === to);
      if (!w) {
        w = { id: rid8(), pharmacyId: to, name: "المخزن الرئيسي", code: "MAIN", isDefault: true, createdAt: new Date().toISOString() };
        warehouses.push(w);
      }
      const main = w;
      if (b.toWarehouse) w = warehouses.find(x => x.id === String(b.toWarehouse) && x.pharmacyId === to);
      const lot = (productId, a) => lots.push({ id: rid8(), pharmacyId: to, productId, warehouseId: w.id, qty: a.qty, expiry: a.expiry || "",
        cost: Number(a.cost) || 0, batchNo: a.batchNo || "", receivedAt: new Date().toISOString(), source: "branch_transfer" });
      if (!q) {
        q = { ...p, id: rid8(), pharmacyId: to, qty: 0, loose: 0, warehouseStocks: { [w.id]: 0 }, expiry: "", createdAt: new Date().toISOString() };
        delete q.openingBatchNo;
        products.push(q);
      } else if (!q.warehouseStocks) {
        q.warehouseStocks = { [main.id]: stockUnits(q) };
        if (stockUnits(q) > 0 && !lots.some(l => l.pharmacyId === to && l.productId === q.id))
        {
          lot(q.id, { qty: stockUnits(q), expiry: q.expiry, cost: q.cost });
          lots[lots.length - 1].warehouseId = main.id;
        }
      }

      const parts = consumeLots(p, src.id, units);
      const moved = Array.isArray(parts) ? parts : parts.allocations;
      p.warehouseStocks[src.id] -= units;
      syncProductTotal(p);
      syncProductExpiry(p);
      moved.forEach(a => lot(q.id, a));
      q.warehouseStocks[w.id] = intOr(q.warehouseStocks[w.id]) + units;
      setStockUnits(q, Object.values(q.warehouseStocks).reduce((t, v) => t + intOr(v), 0));
      q.expiry = lots.filter(l => l.pharmacyId === to && l.productId === q.id && l.qty > 0 && l.expiry).map(l => l.expiry).sort()[0] || "";
      movements.push({ id: rid8(), pharmacyId: to, productId: q.id, productName: q.name, type: "branch_transfer_in", qty: units,
        warehouseId: w.id, fromBranch: pid, by: c.u.id, byName: c.u.name, at: new Date().toISOString() });
      writeJson(PRODUCTS, products);
      writeJson(LOTS, lots);
      writeJson(WH, warehouses);
      movement(p, "branch_transfer_out", units, src.id, { toBranch: to });
      json(res, 200, { ok: true });
      return true;
    }

    if (req.method === "GET" && url === "/api/pharmacy/stocktake") {
      if (!can("inventory_view", "inventory_edit")) return deny();

      json(res, 200, {
        stocktakes: stocktakes.filter(x => x.pharmacyId === pid).slice(-100).reverse(),
        products: mine().map(p => ({
          id: p.id,
          name: p.name,
          barcode: p.barcode,
          qty: stockUnits(p)
        })),
        warehouses: myWarehouses()
      });

      return true;
    }

    if (req.method === "POST" && url === "/api/pharmacy/stocktake/create") {
      if (!can("inventory_edit")) return deny();

      const b = await readBody(req);
      const w = myWarehouses().find(x => x.id === String(b.warehouseId)) || defaultWarehouse();

      if (stocktakes.some(x =>
        x.pharmacyId === pid && x.warehouseId === w.id && x.status === "open"
      )) {
        return bad("يوجد جرد مفتوح بالفعل لهذا المخزن.", 409);
      }

      const rows = mine().map(p => ({
        productId: p.id,
        name: p.name,
        systemQty: warehouseUnits(p, w.id),
        countedQty: null,
        difference: null
      }));

      const st = {
        id: rid8(),
        pharmacyId: pid,
        warehouseId: w.id,
        warehouseName: w.name,
        type: b.type === "surprise" ? "surprise" : "periodic",
        status: "open",
        rows,
        createdAt: new Date().toISOString(),
        createdBy: c.u.name
      };

      stocktakes.push(st);
      writeJson(COUNTS, stocktakes);
      json(res, 200, { ok: true, stocktake: st });
      return true;
    }

    /* وقت بدء العد بيتسجل على السيرفر، مش من ساعة المتصفح */
    if (req.method === "POST" && url === "/api/pharmacy/stocktake/start") {
      if (!can("inventory_edit")) return deny();
      const b = await readBody(req);
      const st = stocktakes.find(x => x.id === String(b.id) && x.pharmacyId === pid && x.status === "open");
      const row = st?.rows.find(x => x.productId === String(b.productId));
      if (!row) return bad("الصنف أو جلسة الجرد غير موجودة.", 404);
      if (!row.startedAt) { row.startedAt = new Date().toISOString(); writeJson(COUNTS, stocktakes); }
      json(res, 200, { ok: true });
      return true;
    }

    if (req.method === "POST" && url === "/api/pharmacy/stocktake/count") {
      if (!can("inventory_edit")) return deny();

      const b = await readBody(req);
      const st = stocktakes.find(x =>
        x.id === String(b.id) && x.pharmacyId === pid && x.status === "open"
      );

      if (!st) return bad("جلسة الجرد غير موجودة أو مغلقة.", 404);
            const row = st.rows.find(x => x.productId === String(b.productId));
      const qty = Number(b.countedQty);

      if (!row || !Number.isInteger(qty) || qty < 0) {
        return bad("الكمية المدخلة غير صحيحة.");
      }

      /* المقارنة برصيد النظام لحظة العد، مش لحظة فتح الجلسة */
      if (!row.startedAt) return bad("دوس على خانة الصنف وابدأ العد من جديد.", 409);
      const since = Date.parse(row.startedAt);
      if (movements.some(m => m.pharmacyId === pid && m.productId === row.productId &&
          m.warehouseId === st.warehouseId && Date.parse(m.at) >= since)) {
        delete row.startedAt;
        writeJson(COUNTS, stocktakes);
        return bad("حصل بيع أو تحويل للصنف وانت بتعده. عده تاني.", 409);
      }
      const counted = mine().find(x => x.id === row.productId);
      if (counted) row.systemQty = warehouseUnits(counted, st.warehouseId);
      row.countedQty = qty;
      delete row.startedAt;
      row.difference = qty - row.systemQty;
      st.updatedAt = new Date().toISOString();

      writeJson(COUNTS, stocktakes);
      json(res, 200, { ok: true, row });
      return true;
    }

    if (req.method === "POST" && url === "/api/pharmacy/stocktake/commit") {
      if (!can("inventory_edit")) return deny();

      const b = await readBody(req);
      const st = stocktakes.find(x =>
        x.id === String(b.id) &&
        x.pharmacyId === pid &&
        x.status === "open"
      );

      if (!st) return bad("جلسة الجرد غير موجودة أو مغلقة.", 404);

      if (st.rows.some(x => x.countedQty === null)) {
        return bad("لازم تدخل الكمية الفعلية لكل الأصناف قبل اعتماد الجرد.");
      }

      for (const row of st.rows) {
        const p = mine().find(x => x.id === row.productId);
        if (p && warehouseUnits(p, st.warehouseId) + row.difference < 0)
          return bad("رصيد " + p.name + " اتغير بعد العد، عد الصنف تاني.");
      }
      for (const row of st.rows) {
        if (row.difference >= 0) continue;

        const p = mine().find(x => x.id === row.productId);
        if (!p) continue;

        const batchQty = lots
          .filter(x =>
            x.pharmacyId === pid &&
            x.productId === p.id &&
            x.warehouseId === st.warehouseId &&
            x.qty > 0
          )
          .reduce((n, x) => n + intOr(x.qty), 0);

        if (batchQty < Math.abs(row.difference)) {
          return bad("دفعات المخزون لا تطابق الرصيد للصنف: " + p.name + ". لم يتم اعتماد الجرد.");
        }
      }

      for (const row of st.rows) {
        const p = mine().find(x => x.id === row.productId);
        if (!p || !row.difference) continue;

        const delta = row.difference;
        const cur = warehouseUnits(p, st.warehouseId);

        if (delta < 0 && !adjustLots(p, st.warehouseId, delta, "stocktake")) {
          return bad("تعذر تسوية تشغيلات صنف: " + p.name);
        }

        if (delta > 0) {
          adjustLots(p, st.warehouseId, delta, "stocktake", p.expiry || "", Number(p.cost) || 0);
        }

        p.warehouseStocks[st.warehouseId] = cur + delta;
        syncProductTotal(p);
        syncProductExpiry(p);

        movement(p, "stocktake_adjustment", Math.abs(delta), st.warehouseId, {
          difference: delta,
          stocktakeId: st.id
        });
      }

      st.status = "completed";
      st.completedAt = new Date().toISOString();
      st.completedBy = c.u.name;

      writeJson(COUNTS, stocktakes);
      writeJson(PRODUCTS, products);

      json(res, 200, { ok: true });
      return true;
    }

    if (req.method === "GET" && url === "/api/pharmacy/inventory/analytics") {
      if (!can("inventory_view", "inventory_edit", "sales_view")) return deny();

      const sold = new Map();
      const profit = new Map();
      const lastSold = new Map();

      const periodFrom = urlSearch(req.url, "from");
      const periodTo = urlSearch(req.url, "to");
      const pharmacySales = sales.filter(x => x.pharmacyId === pid);
      const periodSales = pharmacySales.filter(x =>
        (!periodFrom || String(x.createdAt || "") >= periodFrom) &&
        (!periodTo || String(x.createdAt || "") < periodTo)
      );
      for (const sale of periodSales) {
        for (const it of sale.items || []) {
          const k = it.productId || it.name;
          const q = Math.max(0, Number(it.qty) || 0) - (Number(it.returned) || 0);

          sold.set(k, (sold.get(k) || 0) + q * (Number(it.unitSize) || 1));

          if (!lastSold.has(k) || sale.createdAt > lastSold.get(k)) {
            lastSold.set(k, sale.createdAt);
          }

          if (it.costSnapshot !== undefined && it.costSnapshot !== null) {
            const factor = Number(sale.subtotal) > 0
              ? Math.max(0, (Number(sale.subtotal) - Number(sale.discount || 0)) / Number(sale.subtotal))
              : 1;

            const netUnit = (Number(it.total) || 0) / Math.max(1, Number(it.qty) || 1) * factor;
            const margin = netUnit - Number(it.costSnapshot || 0);

            profit.set(k, (profit.get(k) || 0) + margin * q);
          }
        }
      }

      // آخر بيع يعتمد على كل التاريخ، بينما الكميات والأرباح تعتمد على الفترة المطلوبة.
      for (const sale of pharmacySales) {
        for (const it of sale.items || []) {
          const k = it.productId || it.name;
          if (!lastSold.has(k) || sale.createdAt > lastSold.get(k)) lastSold.set(k, sale.createdAt);
        }
      }
      const rows = mine().map(p => ({
        id: p.id,
        name: p.name,
        barcode: p.barcode,
        qty: Number(p.qty) || 0,
        minQty: p.minQty || 0,
        cost: Number(p.cost) || 0,
        price: Number(p.price) || 0,
        sold: sold.get(p.id) || 0,
        lastSoldAt: lastSold.get(p.id) || "",
        profit: round2(profit.get(p.id) || 0),
        location: p.location || "",
        low: (Number(p.qty) || 0) <= (p.minQty || 0)
      }));

      const today = new Date().toISOString().slice(0, 10);
      const soon = new Date(Date.now() + 60 * 864e5).toISOString().slice(0, 10);

      const expiry = lots
        .filter(x => x.pharmacyId === pid && x.qty > 0 && x.expiry)
        .map(x => ({
          ...x,
          productName: (mine().find(p => p.id === x.productId) || {}).name || "غير معروف"
        }));

      json(res, 200, {
        topSold: [...rows].sort((a, b) => b.sold - a.sold).slice(0, 20),

        stagnant: rows.filter(x =>
          x.qty > 0 &&
          (!x.lastSoldAt || Date.now() - new Date(x.lastSoldAt).getTime() > 90 * 864e5)
        ),

        profitable: rows
          .filter(x => x.sold > 0 && profit.has(x.id))
          .sort((a, b) => b.profit - a.profit)
          .slice(0, 20),

        low: rows.filter(x => x.low),

        suggestedOrders: rows
          .filter(x => x.low)
          .map(x => ({
            ...x,
            suggestedQty: Math.max(x.minQty * 2 - x.qty, x.minQty)
          })),

        expired: expiry.filter(x => x.expiry < today),
        expiring: expiry.filter(x => x.expiry >= today && x.expiry <= soon),
        warehouses: myWarehouses()
      });

      return true;
    }

    /* ---- المخزون ---- */
    if (req.method === "GET" && url === "/api/pharmacy/products") {
      if (products.some(p => !isShort(p.internalBarcode))) writeJson(PRODUCTS, products);
      if (!can("pos", "inventory_view", "inventory_edit")) return deny();

      const list = mine();

      for (const p of list) {
        ensureProductWarehouse(p);
        syncProductTotal(p);
        syncProductExpiry(p);
      }

      writeJson(PRODUCTS, products);
      json(res, 200, { products: list });
      return true;
    }

    if (req.method === "POST" && url === "/api/pharmacy/products/save") {
      if (!can("inventory_edit")) return deny();

      const b = (await readBody(req)).product || {};

      const name = String(b.name || "").trim().slice(0, 120);
      const barcode = parseScan(b.barcode).barcode.slice(0, 50);
      const extraProvided = b.extraBarcodes !== undefined;
      const extraRaw = Array.isArray(b.extraBarcodes)
        ? b.extraBarcodes
        : String(b.extraBarcodes || "").split(/[\s,،;]+/);
      const extraBarcodes = [...new Set(
        extraRaw.map(x => parseScan(x).barcode.slice(0, 50)).filter(x => x && x !== barcode)
      )].slice(0, 10);
      const batchNo = String(b.batchNo || "").trim().slice(0, 40);
      const price = Number(b.price);
      const cost = Number(b.cost || 0);
      const qty = Number(b.qty);
      const minQty = Number(b.minQty || 0);
      const expiry = String(b.expiry || "").trim();
      const stripsPerBox = Number(b.stripsPerBox || 0);
      const pillsPerStrip = Number(b.pillsPerStrip || 0);
      const activeIngredient = String(b.activeIngredient || "").trim().slice(0, 80);
      const location = String(b.location || "").trim().slice(0, 80);

      if (!name) return bad("اسم المنتج مطلوب.");

      if (
        !Number.isInteger(stripsPerBox) ||
        stripsPerBox < 0 ||
        stripsPerBox > 1000 ||
        !Number.isInteger(pillsPerStrip) ||
        pillsPerStrip < 0 ||
        pillsPerStrip > 1000
      ) {
        return bad("عدد الشرائط/الأقراص لازم يكون رقم صحيح.");
      }

      if (!(price >= 0) || !(cost >= 0)) {
        return bad("السعر أو التكلفة غير صحيحة.");
      }

      if (!Number.isInteger(qty) || qty < 0 || !Number.isInteger(minQty) || minQty < 0) {
        return bad("الكمية وحد الطلب لازم يكونوا أرقام صحيحة.");
      }

      if (expiry && !/^\d{4}-\d{2}-\d{2}$/.test(expiry)) {
        return bad("تاريخ الصلاحية غير صحيح.");
      }

      const id = String(b.id || "");

      const clash = [barcode, ...extraBarcodes].filter(Boolean)
        .find(cd => mine().some(p => p.id !== id && hasCode(p, cd)));

      if (clash) {
        return bad("الباركود " + clash + " مستخدم لمنتج آخر.", 409);
      }

      const data = {
        name, barcode, price: round2(price), cost: round2(cost),
        qty, minQty, expiry, stripsPerBox, pillsPerStrip,
        activeIngredient, location
      };

      if (extraProvided) data.extraBarcodes = extraBarcodes;

      if (id) {
        const p = products.find(x => x.id === id && x.pharmacyId === pid);
        if (!p) return bad("المنتج غير موجود.", 404);

        ensureProductWarehouse(p);
        syncProductTotal(p);

        const previousUnits = stockUnits(p);
        const previousStocks = { ...p.warehouseStocks };

        Object.assign(p, data, { updatedAt: new Date().toISOString() });

        p.loose = Math.min(intOr(p.loose), upbOf(p) - 1);
        p.warehouseStocks = previousStocks;

        const main = defaultWarehouse();
        const desired = qty * upbOf(p) + intOr(p.loose);
        const delta = desired - previousUnits;
        const current = intOr(p.warehouseStocks[main.id]);

        if (current + delta < 0) {
          return bad("لا يمكن تقليل الرصيد بأقل من الكمية الموجودة في المخازن الأخرى.");
        }

        if (delta < 0 && !adjustLots(p, main.id, delta, "manual_decrease")) {
          return bad("دفعات المخزون لا تطابق الرصيد. نفّذ جرداً قبل التعديل.");
        }

        p.warehouseStocks[main.id] = current + delta;

        if (delta > 0) {
          adjustLots(p, main.id, delta, "manual_increase", expiry, cost, "", batchNo);
        }

        syncProductTotal(p);
        syncProductExpiry(p);

        if (delta) {
          movement(p, "manual_adjustment", Math.abs(delta), main.id, {
            difference: delta
          });
        }
      } else {
        products.unshift({
          id: crypto.randomBytes(8).toString("hex"),
          pharmacyId: pid,
          ...data,
          openingBatchNo: batchNo,
          createdAt: new Date().toISOString()
        });
      }

      const savedProduct = products.find(x =>
        x.id === (id || products[0]?.id) &&
        x.pharmacyId === pid
      );

      if (savedProduct) {
        ensureProductWarehouse(savedProduct);
        syncProductTotal(savedProduct);

        const main = defaultWarehouse();

        if (!id && qty > 0) {
          movement(savedProduct, "opening_balance", qty * upbOf(savedProduct), main.id);
        }
      }

      writeJson(PRODUCTS, products);

      if (barcode) {
        learn(barcode, savedProduct || { name });
        writeJson(CATALOG, catalog);
      }

      logEvent("product_save", c.u.id, name);
      json(res, 200, { ok: true });
      return true;
    }

    if (req.method === "POST" && url === "/api/pharmacy/products/delete") {
      if (!can("inventory_edit")) return deny();

      const b = await readBody(req);
      const i = products.findIndex(x => x.id === String(b.id) && x.pharmacyId === pid);

      if (i < 0) return bad("المنتج غير موجود.", 404);

      const [r] = products.splice(i, 1);
      writeJson(PRODUCTS, products);
      logEvent("product_delete", c.u.id, r.name);

      json(res, 200, { ok: true });
      return true;
    }

    if (req.method === "POST" && url === "/api/pharmacy/products/internal-barcode") {
      if (!can("inventory_edit")) return deny();
      const b = await readBody(req);
      const p = mine().find(x => x.id === String(b.id));
      if (!p) return bad("المنتج غير موجود.", 404);
      if (!isShort(p.internalBarcode)) writeJson(PRODUCTS, products); // بيدّي الكود القصير بالترتيب
      json(res, 200, { code: p.internalBarcode });
      return true;
    }

    if (req.method === "POST" && url === "/api/pharmacy/drugs/search") {
      if (!can("inventory_edit")) return deny();
      const norm = v => String(v || "").toLowerCase().replace(/[\u064B-\u0652\u0640]/g, "").replace(/[أإآ]/g, "ا").replace(/ة/g, "ه").replace(/ى/g, "ي");
      const words = norm((await readBody(req)).q).split(/\s+/).filter(Boolean);
      const results = [];
      if (words.join("").length >= 2) for (const d of (ctx.getDrugs && ctx.getDrugs()) || []) {
        const text = norm([d.name, d.arabic, d.brands, d.active, d.barcode, ...(d.barcodes || [])].join(" "));
        if (!words.every(w => text.includes(w))) continue;
        results.push({ name: d.name || "", arabic: d.arabic || "", active: d.active || "", barcode: d.barcode || (d.barcodes || [])[0] || "" });
        if (results.length === 15) break;
      }
      json(res, 200, { results });
      return true;
    }

    if (req.method === "POST" && url === "/api/pharmacy/lookup") {
      if (!can("inventory_edit")) return deny();

      const s = parseScan((await readBody(req)).code);

      if (!s.barcode) return bad("الكود فاضي.");

      // التطابق الحرفي أولاً، وبعده تطابق GTIN
      const own = mine().find(p => codesOf(p).includes(s.barcode)) || mine().find(p => hasCode(p, s.barcode)) || null;

      // الترتيب: أصناف الصيدلية ← القاعدة المركزية ← كتالوج التعلم ← drugs.js
      const central = ctx.barcodes?.find(s.barcode) || null;
      const learned = catalog[s.barcode] || catalog[Object.keys(catalog).find(k => gtinKey(k) === gtinKey(s.barcode))] || null;
      const top = central || learned;
      const d = own ? null : drugInfo(s.barcode, top?.name);
      const pick = k => central?.[k] || (!central || central.name === learned?.name ? learned?.[k] : "") || "";

      json(res, 200, {
        barcode: s.barcode,
        expiry: s.expiry,
        product: own,
        source: own ? "own" : central ? "central" : learned ? "catalog" : d ? "drugs" : null,
        verified: !own && !!central?.verified,
gtinWarning:
  !own &&
  !central &&
  !isInternal(s.barcode) &&
  !/^2\d{12}$/.test(String(s.barcode || "")) &&
  looksGtin(s.barcode) &&
  !validGtin(s.barcode),
        catalogName: top?.name || d?.name || "",
        info: {
          activeIngredient: pick("activeIngredient") || d?.active || "",
          stripsPerBox: pick("stripsPerBox") || 0, pillsPerStrip: pick("pillsPerStrip") || 0,
          ...Object.fromEntries(EXTRA_FIELDS.map(k => [k, pick(k)]))
        }
      });

      return true;
    }

    if (req.method === "POST" && url === "/api/pharmacy/receive") {
      if (!can("inventory_edit")) return deny();

      const b = await readBody(req);
      const items = Array.isArray(b.items) ? b.items.slice(0, 200) : [];

      if (!items.length) return bad("الطلبية فاضية.");

      const out = [];

      for (const it of items) {
        const name = String(it.name || "").trim().slice(0, 120);
        const barcode = parseScan(it.barcode).barcode.slice(0, 50);
        const qty = Number(it.qty);
        const cost = Number(it.cost || 0);
        const price = Number(it.price);
        const minQty = Number(it.minQty || 0);
        const expiry = String(it.expiry || "").trim();
        const batchNo = String(it.batchNo || "").trim().slice(0, 40);

        if (!name) return bad("في صنف من غير اسم.");
        if (!Number.isInteger(qty) || qty < 1) return bad(`كمية غير صحيحة: ${name}.`);
        if (!(price >= 0) || !(cost >= 0)) return bad(`السعر أو التكلفة غير صحيحة: ${name}.`);
        if (!Number.isInteger(minQty) || minQty < 0) return bad(`حد الطلب غير صحيح: ${name}.`);
        if (expiry && !/^\d{4}-\d{2}-\d{2}$/.test(expiry)) return bad(`تاريخ الصلاحية غير صحيح: ${name}.`);

        const spb = intOr(it.stripsPerBox);
        const pps = intOr(it.pillsPerStrip);

        out.push({
          name, barcode, qty, cost: round2(cost), price: round2(price),
          minQty, expiry, batchNo, stripsPerBox: spb, pillsPerStrip: pps,
          activeIngredient: String(it.activeIngredient || "").trim().slice(0, 80)
        });
      }

      const now = new Date().toISOString();

      for (const d of out) {
        const p = d.barcode ? mine().find(x => hasCode(x, d.barcode)) : null;

        if (p) {
          const keep = p.qty > 0 && p.expiry && (!d.expiry || p.expiry < d.expiry)
            ? p.expiry
            : d.expiry;

          Object.assign(p, {
            name: d.name,
            cost: d.cost,
            price: d.price,
            minQty: d.minQty,
            expiry: keep || p.expiry || "",
            updatedAt: now
          });

          if (d.stripsPerBox) p.stripsPerBox = d.stripsPerBox;
          if (d.pillsPerStrip) p.pillsPerStrip = d.pillsPerStrip;
          if (d.activeIngredient) p.activeIngredient = d.activeIngredient;
        } else {
          products.unshift({
            id: crypto.randomBytes(8).toString("hex"),
            pharmacyId: pid,
            ...d,
            batchNo: undefined,
            qty: 0,
            createdAt: now
          });
        }

        learn(d.barcode, d);
      }

      const wh = myWarehouses().find(w => w.id === String(b.warehouseId)) || defaultWarehouse();

      for (const d of out) {
        const p = mine().find(x => d.barcode ? hasCode(x, d.barcode) : x.name === d.name);
        if (!p) continue;

        ensureProductWarehouse(p);

        const units = d.qty * upbOf(p);
        p.warehouseStocks[wh.id] = intOr(p.warehouseStocks[wh.id]) + units;

        adjustLots(p, wh.id, units, "receiving", d.expiry, d.cost, "", d.batchNo);
        syncProductTotal(p);
        syncProductExpiry(p);

        movement(p, "receiving", units, wh.id, {
          expiry: d.expiry,
          batchNo: d.batchNo,
          cost: d.cost
        });
      }

      writeJson(PRODUCTS, products);
      writeJson(CATALOG, catalog);

      receivings.push({
        pharmacyId: pid,
        at: now,
        by: c.u.name,
        warehouseId: wh.id,
        count: out.length,
        qty: out.reduce((t, d) => t + d.qty, 0)
      });

      writeJson(RECV, receivings);
      logEvent("receive", c.u.id, `${out.length} صنف`);

      json(res, 200, { ok: true, count: out.length });
      return true;
    }
        if (req.method === "GET" && url === "/api/pharmacy/alerts") {
      if (!can("inventory_view", "inventory_edit", "dashboard")) return deny();
      const today = new Date().toISOString().slice(0, 10);
      const soon = new Date(Date.now() + 60 * 864e5).toISOString().slice(0, 10);
      const list = mine();
      const batches = lots.filter(x => x.pharmacyId === pid && x.qty > 0 && x.expiry)
        .map(x => {
          const p = list.find(p => p.id === x.productId);
          return p ? { id: x.id, productId: p.id, name: p.name, qty: x.qty, expiry: x.expiry, batchNo: x.batchNo || "", warehouseId: x.warehouseId } : null;
        }).filter(Boolean);

      json(res, 200, {
        low: list.filter(p => p.qty <= p.minQty),
        expired: batches.filter(x => x.expiry < today),
        expiring: batches.filter(x => x.expiry >= today && x.expiry <= soon)
      });
      return true;
    }

    /* ================= العملاء والبحث في المبيعات ================= */
    const myCust = () => customers.filter(x => x.pharmacyId === pid);
    const custStats = () => {
      const m = new Map();
      for (const x of sales) if (x.pharmacyId === pid && x.customerId) {
        const t = m.get(x.customerId) || { count: 0, total: 0, last: "" };
        t.count++;
        t.total = round2(t.total + x.total);
        if (x.createdAt > t.last) t.last = x.createdAt;
        m.set(x.customerId, t);
      }
      return m;
    };
    const nextCustCode = () => "C-" + String(myCust().reduce((m, x) => {
      const k = /^C-(\d+)$/.exec(x.code);
      return k ? Math.max(m, +k[1]) : m;
    }, 0) + 1).padStart(4, "0");

    if (req.method === "GET" && url === "/api/pharmacy/customers") {
      if (!can("pos", "sales_view", "customers")) return deny();
      const st = custStats();
      json(res, 200, {
        customers: myCust().map(x => ({
          ...x,
          ...(st.get(x.id) || { count: 0, total: 0, last: "" }),
          balance: custBalance(x.id)
        })).sort((a, b) => b.total - a.total)
      });
      return true;
    }

    if (req.method === "POST" && url === "/api/pharmacy/customers/lookup") {
      if (!can("pos", "sales_view", "customers")) return deny();
      const q = String((await readBody(req)).q || "").trim().slice(0, 60);
      if (!q) return bad("اكتب كود العميل.");
      const up = q.toUpperCase().replace(/\s/g, ""), ql = q.toLowerCase();
      let list = myCust().filter(x => x.code === up || x.phone === q);
      if (!list.length) {
        list = myCust().filter(x =>
          x.name.toLowerCase().includes(ql) ||
          x.code.includes(up) ||
          (x.phone || "").includes(q)
        ).slice(0, 8);
      }
      json(res, 200, { customers: list.map(x => ({ ...x, balance: custBalance(x.id) })) });
      return true;
    }

    // سداد عميل آجل
    if (req.method === "POST" && url === "/api/pharmacy/customers/collect") {
      if (!can("pos", "customers")) return deny();
      const b = await readBody(req);
      const cu = myCust().find(x => x.id === String(b.customerId));
      if (!cu) return bad("العميل غير موجود.", 404);

      const amount = round2(Number(b.amount));
      const method = ["cash", "card", "wallet", "instapay"].includes(b.method) ? b.method : "cash";
      const bal = custBalance(cu.id);

      if (!(amount > 0)) return bad("اكتب مبلغ صحيح.");
      if (amount > bal + 0.005) return bad(`المبلغ أكبر من المديونية (${bal}).`);

      ensureShift();
      collections.push({
        id: rid8(), pharmacyId: pid, type: "customer",
        customerId: cu.id, customerName: cu.name, amount, method,
        createdAt: new Date().toISOString(), by: c.u.id, byName: c.u.name
      });
      writeJson(COLLECT, collections);
      logEvent("customer_collect", c.u.id, `${cu.code} ${amount}`);
      json(res, 200, { ok: true, balance: custBalance(cu.id) });
      return true;
    }

    if (req.method === "POST" && url === "/api/pharmacy/customers/save") {
      if (!can("pos", "customers")) return deny();
      const b = await readBody(req);
      const name = String(b.name || "").trim().slice(0, 60);
      const phone = String(b.phone || "").trim().slice(0, 20);
      const address = String(b.address || "").trim().slice(0, 200);

      if (name.length < 2) return bad("اسم العميل مطلوب.");
      if (phone && !/^[0-9+\-\s]{5,20}$/.test(phone)) return bad("رقم التليفون غير صحيح.");

      if (b.id) {
        const x = myCust().find(v => v.id === String(b.id));
        if (!x) return bad("العميل غير موجود.", 404);
        Object.assign(x, { name, phone, address });
        writeJson(CUST, customers);
        json(res, 200, { ok: true, customer: x });
        return true;
      }

      let code = String(b.code || "").trim().toUpperCase().replace(/\s/g, "");
      if (code) {
        if (!/^[A-Z0-9_-]{2,20}$/.test(code)) return bad("الكود حروف إنجليزية وأرقام (2-20).");
        if (myCust().some(x => x.code === code)) return bad("الكود مستخدم لعميل آخر.", 409);
      } else {
        code = nextCustCode();
      }

      const x = {
        id: crypto.randomBytes(8).toString("hex"),
        pharmacyId: pid, code, name, phone, address,
        createdAt: new Date().toISOString()
      };
      customers.push(x);
      writeJson(CUST, customers);
      logEvent("customer_create", c.u.id, code);
      json(res, 200, { ok: true, customer: x });
      return true;
    }

    // بحث في المبيعات: رقم فاتورة / باركود أو QR / اسم صنف / كود أو اسم أو تليفون عميل
    if (req.method === "POST" && url === "/api/pharmacy/sales/search") {
      if (!can("sales_view")) return deny();
      const b = await readBody(req);
      const q = String(b.q || "").trim().slice(0, 100);
      const ql = q.toLowerCase(), up = q.toUpperCase().replace(/\s/g, "");
      const from = b.from ? new Date(b.from) : null;
      const to = b.to ? new Date(b.to) : null;

      if ((from && isNaN(from)) || (to && isNaN(to))) return bad("الفترة غير صحيحة.");

      const bc = q ? parseScan(q).barcode : "";
      const bcIds = new Set(bc ? mine().filter(p => hasCode(p, bc)).map(p => p.id) : []);
      const custs = q ? myCust().filter(x =>
        x.code === up || x.code.includes(up) ||
        x.name.toLowerCase().includes(ql) || (x.phone || "").includes(q)
      ) : [];
      const custIds = new Set(custs.map(x => x.id));

      const hit = x => !q ||
        x.invoiceNo.toLowerCase().includes(ql) ||
        (x.cashierName || "").toLowerCase().includes(ql) ||
        x.items.some(i => i.name.toLowerCase().includes(ql) || bcIds.has(i.productId)) ||
        (x.customerId && custIds.has(x.customerId));

      const list = sales.filter(x =>
        x.pharmacyId === pid && hit(x) &&
        (!from || x.createdAt >= from.toISOString()) &&
        (!to || x.createdAt < to.toISOString())
      ).reverse();

      const map = new Map();
      for (const x of list) for (const i of x.items) {
        const m = map.get(i.name) || { name: i.name, qty: 0, total: 0 };
        m.qty += i.qty;
        m.total = round2(m.total + i.total);
        map.set(i.name, m);
      }

      const exact = q ? myCust().find(x => x.code === up) : null;
      let customer = null;
      if (exact) {
        const t = custStats().get(exact.id) || { count: 0, total: 0, last: "" };
        customer = { ...exact, ...t };
      }

      json(res, 200, {
        sales: list.slice(0, 300),
        summary: {
          count: list.length,
          total: round2(list.reduce((t, x) => t + x.total, 0)),
          discount: round2(list.reduce((t, x) => t + x.discount, 0)),
          lastAt: list.length ? list[0].createdAt : ""
        },
        items: [...map.values()].sort((a, b2) => b2.qty - a.qty).slice(0, 60),
        customer
      });
      return true;
    }

    /* ---- البيع ---- */
    if (req.method === "POST" && url === "/api/pharmacy/sales") {
      if (!can("pos")) return deny();
      const b = await readBody(req);
      /* منع تكرار البيع: نفس رقم الطلب يرجّع نفس الفاتورة من غير ما يخصم تاني */
      const requestId = String(b.requestId || "").slice(0, 64);
      const requestHash = crypto.createHash("sha256").update(JSON.stringify({ ...b, requestId: undefined })).digest("hex");
      const done = requestId && sales.find(s => s.pharmacyId === pid && s.requestId === requestId);
      if (done) {
        if (done.requestHash !== requestHash) return bad(`الفاتورة دي اتسجلت قبل كده برقم ${done.invoiceNo}. راجع المبيعات.`, 409);
        json(res, 200, { ok: true, sale: done, duplicate: true });
        return true;
      }
      const lines = new Map();

      for (const it of Array.isArray(b.items) ? b.items.slice(0, 100) : []) {
        const q = Number(it.qty);
        if (!Number.isInteger(q) || q < 1) return bad("كمية غير صحيحة.");
        const unit = UNITS.includes(it.unit) ? it.unit : "box";
        const k = String(it.productId) + "|" + unit;
        const cur = lines.get(k);

        if (cur) cur.q += q;
        else lines.set(k, {
          id: String(it.productId), unit, q,
          price: it.price,
          dType: it.discountType === "percent" ? "percent" : "amount",
          dVal: Number(it.discountValue) || 0
        });
      }

      if (!lines.size) return bad("السلة فارغة.");

      const today = new Date().toISOString().slice(0, 10);
      const saleWarehouse = defaultWarehouse();
      const picked = [], used = new Map();
      let subtotal = 0;

      for (const ln of lines.values()) {
        const p = products.find(x => x.id === ln.id && x.pharmacyId === pid);
        if (!p) return bad("منتج غير موجود.");

        const size = unitSize(p, ln.unit);
        if (!size) {
          return bad(`${p.name} لا يُباع بوحدة ${UNIT_AR[ln.unit]}. اضبط عدد الشرائط/الأقراص في بيانات المنتج.`);
        }

        const need = (used.get(p.id) || 0) + ln.q * size;

        if (need > warehouseUnits(p, saleWarehouse.id)) {
          return bad(`الكمية غير كافية في ${saleWarehouse.name}: ${p.name}.`);
        }

        const lotBalance = lots.filter(x =>
          x.pharmacyId === pid &&
          x.productId === p.id &&
          x.warehouseId === saleWarehouse.id &&
          x.qty > 0 &&
          (!x.expiry || x.expiry >= today)
        ).reduce((n, x) => n + intOr(x.qty), 0);

        if (need > lotBalance) {
          return bad(`${p.name}: الرصيد الصالح للبيع غير كافٍ، أو أن الكمية المتاحة منتهية الصلاحية.`);
        }

        used.set(p.id, need);

        const listPrice = round2(p.price * size / upbOf(p));
        let price = listPrice;

        if (ln.price != null && ln.price !== "" && can("price_edit")) {
          const np = Number(ln.price);
          if (!(np >= 0)) return bad("سعر غير صحيح.");
          if (Math.abs(np - listPrice) > 0.005) price = round2(np);
        }

        const gross = round2(price * ln.q);

        if (!(ln.dVal >= 0) || (ln.dType === "percent" && ln.dVal > 100)) {
          return bad(`خصم غير صحيح على ${p.name}.`);
        }

        const ld = round2(ln.dType === "percent" ? gross * ln.dVal / 100 : ln.dVal);
        if (ld > gross) return bad(`خصم ${p.name} أكبر من سعره.`);

        picked.push({
          p, q: ln.q, unit: ln.unit, size, price,
          listPrice, ld, dType: ln.dType, dVal: ln.dVal,
          lt: round2(gross - ld)
        });

        subtotal += gross - ld;
      }
            subtotal = round2(subtotal);
      const dv = Number(b.discount) || 0;
      const dPct = b.discountType === "percent";

      if (dv < 0 || (dPct && dv > 100)) return bad("الخصم غير صحيح.");

      const discount = round2(dPct ? subtotal * dv / 100 : dv);
      if (discount > subtotal) return bad("الخصم غير صحيح.");

      let cust = null;
      if (b.customerId) {
        cust = customers.find(x => x.id === String(b.customerId) && x.pharmacyId === pid);
        if (!cust) return bad("العميل غير موجود.");
      }

      let delivery = null, fee = 0;
      if (b.type === "delivery") {
        const d = b.delivery || {};
        fee = round2(Number(d.fee) || 0);
        if (!(fee >= 0) || fee > 10000) return bad("رسوم التوصيل غير صحيحة.");

        const address = String(d.address || "").trim().slice(0, 200);
        const phone = String(d.phone || "").trim().slice(0, 20);
        const dname = String(d.name || "").trim().slice(0, 60);

        if (phone && !/^[0-9+\-\s]{5,20}$/.test(phone)) return bad("رقم تليفون التوصيل غير صحيح.");

        delivery = { name: dname, phone, address, fee, status: "pending" };
      }

      const total = round2(subtotal - discount + fee);

      let exRet = null, exCredit = 0;
      if (b.exchangeReturnId) {
        exRet = returns.find(r =>
          r.id === String(b.exchangeReturnId) &&
          r.pharmacyId === pid &&
          r.method === "exchange" &&
          r.creditLeft > 0.004
        );

        if (!exRet) return bad("رصيد الاستبدال غير متاح أو اتستخدم قبل كده.");
        exCredit = round2(Math.min(exRet.creditLeft, total));
      }

      const due = round2(total - exCredit);

      let pays = Array.isArray(b.payments)
        ? b.payments.slice(0, 8).map(x => ({
            method: String(x.method),
            amount: round2(Number(x.amount))
          }))
        : [];

      if (!pays.length && due > 0.004) {
        pays = [{ method: METHODS.includes(b.method) ? b.method : "cash", amount: due }];
      }

      for (const x of pays) {
        if (!METHODS.includes(x.method) || !(x.amount >= 0)) {
          return bad("طريقة دفع غير صحيحة.");
        }
      }

      const merged = {};
      for (const x of pays) {
        if (x.amount > 0) {
          merged[x.method] = round2((merged[x.method] || 0) + x.amount);
        }
      }

      pays = Object.entries(merged).map(([method, amount]) => ({ method, amount }));

      if (merged.credit && !cust) return bad("البيع الآجل محتاج تحديد العميل.");
      if (merged.cod && !delivery) return bad("الدفع عند الاستلام للدليفري بس.");

      const paid = round2(pays.reduce((t, x) => t + x.amount, 0));
      if (paid < due - 0.005) return bad(`المدفوع (${paid}) أقل من المطلوب (${due}).`);

      let change = round2(paid - due);
      if (change > 0.004) {
        const cash = pays.find(x => x.method === "cash");
        if (!cash || cash.amount + 0.004 < change) {
          return bad("الباقي للعميل لازم يطلع من النقد.");
        }

        cash.amount = round2(cash.amount - change);
        if (cash.amount <= 0.004) pays = pays.filter(x => x !== cash);
      }

      /* نتأكد إن تشغيلات كل الأصناف تكفي قبل ما نخصم أي حاجة */
      const day = new Date().toISOString().slice(0, 10);
      for (const [id, u] of used) {
        const p = products.find(x => x.id === id && x.pharmacyId === pid);
        ensureProductWarehouse(p);
        const usable = lots.filter(l => l.pharmacyId === pid && l.productId === id && l.warehouseId === saleWarehouse.id && (!l.expiry || l.expiry >= day))
          .reduce((n, l) => n + intOr(l.qty), 0);
        if (usable < u) return bad("الرصيد الصالح للبيع مش كفاية للصنف: " + p.name);
      }

      ensureShift();

      const lotAllocations = {};
      const averageCostBase = {};

      for (const [id, u] of used) {
        const p = products.find(x => x.id === id && x.pharmacyId === pid);
        ensureProductWarehouse(p);

        const allocation = consumeLots(p, saleWarehouse.id, u);
        if (!allocation) return bad("تعذر خصم تشغيلات المخزون للصنف: " + p.name);

        lotAllocations[id] = allocation;

        const allocated = allocation.reduce((n, a) => n + a.qty, 0);

        averageCostBase[id] = allocated
          ? allocation.reduce((n, a) => n + a.qty * (Number(a.cost) || 0) / upbOf(p), 0) / allocated
          : (Number(p.cost) || 0) / upbOf(p);

        p.warehouseStocks[saleWarehouse.id] -= u;
        syncProductTotal(p);
        movement(p, "sale", u, saleWarehouse.id);
      }

      const pharmacySales = sales.filter(s => s.pharmacyId === pid);
      let n = pharmacySales.reduce((max, sale) => {
        const match = /^INV-(\d+)$/.exec(String(sale.invoiceNo || ""));
        return match ? Math.max(max, Number(match[1])) : max;
      }, 0) + 1;
      while (pharmacySales.some(sale => sale.invoiceNo === "INV-" + String(n).padStart(6, "0"))) n++;
      const methodKey = pays.length > 1 ? "mixed" : pays.length ? pays[0].method : "exchange";

      const sale = {
        id: rid8(),
        pharmacyId: pid,
        invoiceNo: "INV-" + String(n).padStart(6, "0"),
        type: delivery ? "delivery" : "sale",
        delivery,
        warehouseId: saleWarehouse.id,
        lotAllocations,

        items: picked.map(({ p, q, unit, size, price, listPrice, ld, dType, dVal, lt }) => ({
          productId: p.id,
          name: p.name,
          unit,
          unitSize: size,
          price,
          listPrice,
          costSnapshot: round2((Number(averageCostBase[p.id]) || 0) * size),
          qty: q,
          discount: ld,
          discountType: dType,
          discountValue: dVal,
          total: lt,
          returned: 0
        })),

        subtotal,
        discount,
        discountType: dPct ? "percent" : "amount",
        discountValue: dv,
        fee,
        total,
        exchangeCredit: exCredit,
        exchangeReturnId: exRet ? exRet.id : "",
        payments: pays,
        change,
        method: methodKey,
        creditAmount: merged.credit || 0,
        codAmount: merged.cod || 0,
        customerId: cust ? cust.id : "",
        customerCode: cust ? cust.code : "",
        customerName: cust ? cust.name : "",
        cashierId: c.u.id,
        cashierName: c.u.name,
        createdAt: new Date().toISOString()
      };

      if (requestId) Object.assign(sale, { requestId, requestHash });
      sales.push(sale);

      if (exRet) {
        exRet.creditLeft = round2(exRet.creditLeft - exCredit);
        writeJson(RETURNS, returns);
      }

      if (b.holdId) {
        const hi = holds.findIndex(h => h.id === String(b.holdId) && h.pharmacyId === pid);
        if (hi >= 0) {
          holds.splice(hi, 1);
          writeJson(HOLDS, holds);
        }
      }

      writeJson(PRODUCTS, products);
      writeJson(SALES, sales);
      logEvent("sale", c.u.id, `${sale.invoiceNo} - ${sale.total}`);

      json(res, 200, {
        ok: true,
        sale,
        balance: cust ? custBalance(cust.id) : undefined
      });

      return true;
    }

    if (req.method === "GET" && url === "/api/pharmacy/sales") {
      if (!can("sales_view", "dashboard")) return deny();

      const list = sales.filter(s => s.pharmacyId === pid);
      const today = new Date().toISOString().slice(0, 10);
      const t = list.filter(s => s.createdAt.slice(0, 10) === today);

      json(res, 200, {
        sales: list.slice(-200).reverse(),
        today: {
          count: t.length,
          total: round2(t.reduce((a, s) => a + s.total, 0))
        }
      });

      return true;
    }

    /* ================= الفواتير المعلّقة ================= */
    if (req.method === "GET" && url === "/api/pharmacy/holds") {
      if (!can("pos")) return deny();
      json(res, 200, {
        holds: holds.filter(h => h.pharmacyId === pid)
          .sort((a, b) => b.updatedAt.localeCompare(a.updatedAt))
      });
      return true;
    }

    if (req.method === "POST" && url === "/api/pharmacy/holds/save") {
      if (!can("pos")) return deny();
      const b = await readBody(req);
      const data = b.data;

      if (!data || typeof data !== "object" || !Array.isArray(data.cart) || !data.cart.length) {
        return bad("مفيش أصناف تتعلّق.");
      }

      if (JSON.stringify(data).length > 100000) return bad("الفاتورة كبيرة جدًا.");

      const label = String(b.label || "").trim().slice(0, 60);
      const total = round2(Number(b.total) || 0);
      const count = intOr(b.count);
      const now = new Date().toISOString();

      if (b.id) {
        const h = holds.find(x => x.id === String(b.id) && x.pharmacyId === pid);
        if (!h) return bad("الفاتورة المعلّقة غير موجودة.", 404);

        Object.assign(h, { label, data, total, count, updatedAt: now });
        writeJson(HOLDS, holds);
        json(res, 200, { ok: true, id: h.id });
        return true;
      }

      if (holds.filter(h => h.pharmacyId === pid).length >= 100) {
        return bad("عدد الفواتير المعلّقة وصل للحد الأقصى (100).");
      }

      const h = {
        id: rid8(), pharmacyId: pid, label, data, total, count,
        createdBy: c.u.id, createdByName: c.u.name,
        createdAt: now, updatedAt: now
      };

      holds.unshift(h);
      writeJson(HOLDS, holds);
      json(res, 200, { ok: true, id: h.id });
      return true;
    }

    if (req.method === "POST" && url === "/api/pharmacy/holds/delete") {
      if (!can("pos")) return deny();

      const hid = String((await readBody(req)).id);
      const i = holds.findIndex(h => h.id === hid && h.pharmacyId === pid);
      if (i < 0) return bad("غير موجودة.", 404);

      holds.splice(i, 1);
      writeJson(HOLDS, holds);
      json(res, 200, { ok: true });
      return true;
    }

    /* ================= بدائل الصنف ================= */
    if (req.method === "POST" && url === "/api/pharmacy/alternatives") {
      if (!can("pos", "inventory_view", "inventory_edit")) return deny();

      const apid = String((await readBody(req)).productId);
      const p = mine().find(x => x.id === apid);
      if (!p) return bad("المنتج غير موجود.", 404);

      const ing = normIng(p.activeIngredient);
      if (!ing) {
        json(res, 200, { product: p, alternatives: [], noIngredient: true });
        return true;
      }

      const today = new Date().toISOString().slice(0, 10);
      const same = v => {
        const o = normIng(v);
        return o && (o === ing || (Math.min(o.length, ing.length) >= 4 && (o.includes(ing) || ing.includes(o))));
      };

      const alternatives = mine()
        .filter(x => x.id !== p.id && same(x.activeIngredient) && !(x.expiry && x.expiry < today))
        .sort((a, b) =>
          ((b.qty > 0 || intOr(b.loose) > 0) - (a.qty > 0 || intOr(a.loose) > 0)) ||
          a.price - b.price
        );

      json(res, 200, { product: p, alternatives });
      return true;
    }

    /* ================= البحث عن فاتورة (للمرتجع/الاستبدال) ================= */
    if (req.method === "POST" && url === "/api/pharmacy/sales/find") {
      if (!can("pos", "sales_view")) return deny();

      const body = await readBody(req);
      const q = String(body.q || "").trim().slice(0, 60);
      const from = String(body.from || ""), to = String(body.to || "");
      if (!q && !from && !to) return bad("اكتب التاريخ أو رقم الفاتورة أو تليفون/كود العميل، أو امسح الباركود.");
      const ql = q.toLowerCase();
      const full = /^\d+$/.test(q) ? "inv-" + q.padStart(6, "0") : ql;
      /* from شامل و to غير شامل (بداية اليوم التالي) */
      const inRange = sales.filter(x => x.pharmacyId === pid && (!from || x.createdAt >= from) && (!to || x.createdAt < to));
      let list = q ? inRange.filter(x => x.invoiceNo.toLowerCase() === full) : inRange.slice().reverse();
      if (q && !list.length) {
        const cu = myCust().filter(x => x.code.toLowerCase() === ql || x.phone === q).map(x => x.id);
        const pr = products.filter(p => p.pharmacyId === pid && (p.barcode === q || (p.extra || []).includes(q))).map(p => p.id);
        list = inRange.filter(x =>
          x.invoiceNo.toLowerCase().includes(ql) ||
          (x.customerId && cu.includes(x.customerId)) ||
          (x.items || []).some(it => pr.includes(it.productId))
        ).reverse();
      }
      json(res, 200, { sales: list.slice(0, 50), total: list.length });
      return true;
    }

    /* ================= مرتجعات واستبدال ================= */
    if (url === "/api/pharmacy/printers" || url === "/api/pharmacy/print") {
      if (!can("pos", "inventory_edit")) return deny();
      if (!sameMachine(req)) return bad("الطباعة المباشرة بتشتغل لما PharmaMap يكون شغال على نفس جهاز الويندوز المتوصل بالطابعات، ومفتوح من http://localhost:3000");
      let file = "";
      try {
        if (url.endsWith("printers")) { json(res, 200, { printers: JSON.parse(await powershell(PS_LIST) || "[]") }); return true; }
        const b = await readBody(req);
        const png = Buffer.from(String(b.image || "").replace(/^data:image\/png;base64,/, ""), "base64");
        const w = Number(b.width), h = Number(b.height), copies = Math.min(Math.max(parseInt(b.copies) || 1, 1), 500);
        if (!png.length || !(w > 10 && w < 220) || !(h > 5 && h < 3000)) return bad("بيانات الطباعة غير صحيحة.");
        file = path.join(os.tmpdir(), "pm-" + crypto.randomBytes(8).toString("hex") + ".png");
        fs.writeFileSync(file, png);
        await powershell(PS_PRINT, { PM_FILE: file, PM_PRINTER: String(b.printer || ""), PM_W: String(w), PM_H: String(h), PM_COPIES: String(copies) });
        json(res, 200, { ok: true });
      } catch (e) { return bad("فشلت الطباعة: " + e.message, 500); }
      finally { if (file) fs.rmSync(file, { force: true }); }
      return true;
    }

    if (req.method === "GET" && url === "/api/pharmacy/returns") {
      if (!can("pos", "sales_view")) return deny();

      json(res, 200, {
        returns: returns.filter(r => r.pharmacyId === pid).slice(-100).reverse()
      });

      return true;
    }

    if (req.method === "POST" && url === "/api/pharmacy/returns") {
      if (!can("pos")) return deny();

      const b = await readBody(req);
      const sale = sales.find(x => x.pharmacyId === pid && x.id === String(b.saleId));
      if (!sale) return bad("الفاتورة غير موجودة.", 404);

      const requestId = String(b.requestId || "").slice(0, 40);
      const done = requestId && returns.find(r => r.pharmacyId === pid && r.saleId === sale.id && r.requestId === requestId);
      if (done) { json(res, 200, { ok: true, ret: done, sale }); return true; }

      const method = ["cash", "card", "wallet", "instapay", "credit", "exchange"].includes(b.method)
        ? b.method
        : "cash";

      if (method === "credit" && !sale.customerId) {
        return bad("الفاتورة مش على عميل، اختار طريقة رد تانية.");
      }

      const reqItems = Array.isArray(b.items) ? b.items.slice(0, 100) : [];
      if (!reqItems.length) return bad("اختار الأصناف المرتجعة.");

      const ratio = sale.subtotal > 0 ? (sale.subtotal - sale.discount) / sale.subtotal : 1;
      const seen = new Set(), out = [], restore = new Map();
      let amount = 0;

      for (const it of reqItems) {
        const idx = Number(it.index), q = Number(it.qty);
        const li = Number.isInteger(idx) ? sale.items[idx] : null;

        if (!li || seen.has(idx)) return bad("صنف غير صحيح في المرتجع.");
        seen.add(idx);

        const left = li.qty - (li.returned || 0);
        if (!Number.isInteger(q) || q < 1 || q > left) {
          return bad(`كمية المرتجع غير صحيحة: ${li.name} (المتبقي ${left}).`);
        }

        const amt = round2(li.total * q / li.qty * ratio);
        amount += amt;

        out.push({
          index: idx,
          productId: li.productId,
          name: li.name,
          unit: li.unit || "box",
          qty: q,
          amount: amt
        });

        let p = products.find(x => x.id === li.productId && x.pharmacyId === pid);
        /* الصنف اتمسح واتضاف تاني: نرجّع الكمية على الصنف الجديد اللي بنفس الاسم */
        if (!p) {
          const same = mine().filter(x => x.name.trim().toLowerCase() === String(li.name).trim().toLowerCase());
          if (same.length === 1) p = same[0];
        }
        if (!p && b.restock !== false) {
          return bad(`${li.name} مش موجود في المنتجات. ضيفه بنفس الاسم (بكمية صفر) وبعدين اعمل المرتجع.`);
        }
        const key = p ? p.id : li.productId;
        restore.set(key, (restore.get(key) || 0) + q * (li.unitSize || (p ? upbOf(p) : 1)));
      }

      amount = round2(amount);
      const restock = b.restock !== false;
      ensureShift();

      for (const it of out) {
        sale.items[it.index].returned = (sale.items[it.index].returned || 0) + it.qty;
      }

      if (restock) {
        for (const [id, u] of restore) {
          const p = products.find(x => x.id === id && x.pharmacyId === pid);
          if (p) {
            /* المرتجع يدخل المخزن اللي البيع بيتم منه دلوقتي، عشان يتباع تاني */
            const wid = defaultWarehouse().id;
            ensureProductWarehouse(p);
            p.warehouseStocks[wid] = intOr(p.warehouseStocks[wid]) + u;
            syncProductTotal(p);
            restoreSaleLots(sale, p, wid, u);
            syncProductExpiry(p);
            movement(p, "return", u, wid, { saleId: sale.id });
          }
        }
      }

      const n = returns.filter(r => r.pharmacyId === pid).length + 1;

      const ret = {
        id: rid8(),
        pharmacyId: pid,
        returnNo: "RET-" + String(n).padStart(6, "0"),
        requestId,
        saleId: sale.id,
        invoiceNo: sale.invoiceNo,
        items: out,
        amount,
        method,
        creditLeft: method === "exchange" ? amount : 0,
        restock,
        reason: String(b.reason || "").trim().slice(0, 150),
        customerId: sale.customerId || "",
        customerName: sale.customerName || "",
        cashierId: c.u.id,
        cashierName: c.u.name,
        createdAt: new Date().toISOString()
      };

      returns.push(ret);
      writeJson(RETURNS, returns);
      writeJson(SALES, sales);
      writeJson(PRODUCTS, products);

      logEvent("sale_return", c.u.id, `${ret.returnNo} ${sale.invoiceNo} - ${amount}`);
      json(res, 200, { ok: true, ret, sale });
      return true;
    }
        /* ================= الدليفري ================= */
    if (req.method === "GET" && url === "/api/pharmacy/deliveries") {
      if (!can("pos", "sales_view")) return deny();

      json(res, 200, {
        deliveries: sales.filter(x =>
          x.pharmacyId === pid &&
          x.type === "delivery" &&
          x.delivery &&
          x.delivery.status !== "delivered"
        ).slice(-100).reverse()
      });

      return true;
    }

    if (req.method === "POST" && url === "/api/pharmacy/deliveries/status") {
      if (!can("pos")) return deny();

      const b = await readBody(req);
      const s = sales.find(x =>
        x.pharmacyId === pid &&
        x.id === String(b.saleId) &&
        x.type === "delivery"
      );

      if (!s) return bad("الأوردر غير موجود.", 404);

      const status = b.status === "delivered" ? "delivered" : "out";
      if (s.delivery.status === "delivered") return bad("الأوردر اتسلّم بالفعل.", 409);

      s.delivery.status = status;

      if (status === "delivered") {
        s.delivery.deliveredAt = new Date().toISOString();

        if (s.codAmount > 0 && !s.delivery.collected && !s.delivery.driver) {
          ensureShift();

          collections.push({
            id: rid8(),
            pharmacyId: pid,
            type: "cod",
            saleId: s.id,
            invoiceNo: s.invoiceNo,
            amount: s.codAmount,
            method: "cash",
            createdAt: new Date().toISOString(),
            by: c.u.id,
            byName: c.u.name
          });

          s.delivery.collected = true;
          writeJson(COLLECT, collections);
        }
      }

      writeJson(SALES, sales);
      json(res, 200, { ok: true, sale: s });
      return true;
    }

    /* ================= الحضور ================= */
    const staffList = () => getUsers().filter(u => u.role === "staff" && u.pharmacyId === pid);
    const hrs = a => a.outAt ? Math.max(0, (new Date(a.outAt) - new Date(a.inAt)) / 36e5) : 0;
    const openRec = uid => attendance.find(a => a.pharmacyId === pid && a.userId === uid && !a.outAt);

    const rid = () => crypto.randomBytes(8).toString("hex");
    const validDate = v => {
      const d = new Date(v);
      return v && !isNaN(d) ? d : null;
    };

    const punch = (u, action, source) => {
      let rec = openRec(u.id);

      if (rec && Date.now() - new Date(rec.inAt) > 16 * 36e5) {
        rec.outAt = rec.inAt;
        rec.review = true;
        rec = null;
        writeJson(ATT, attendance);
      }

      const now = new Date().toISOString();

      if (action === "in") {
        if (rec) return { error: "مسجّل حضور بالفعل. سجّل الانصراف الأول." };

        attendance.push({
          id: rid(),
          pharmacyId: pid,
          userId: u.id,
          name: u.name,
          inAt: now,
          outAt: "",
          source
        });

        logEvent("clock_in", u.id, u.name);
      } else {
        if (!rec) return { error: "مفيش حضور مفتوح لتسجيل انصرافه." };

        rec.outAt = now;
        logEvent("clock_out", u.id, u.name);
      }

      writeJson(ATT, attendance);
      return { ok: true, time: now };
    };

    if (req.method === "GET" && url === "/api/pharmacy/attendance/status") {
      json(res, 200, {
        canPunch: true,
        isOwner: c.isOwner,
        me: openRec(c.u.id) ? { in: true } : null,

        staff: staffList().filter(u => u.active !== false).map(u => ({
          id: u.id,
          name: u.name,
          hasPin: !!u.pin,
          in: !!openRec(u.id)
        })),

        present: c.isOwner
          ? attendance.filter(a => a.pharmacyId === pid && !a.outAt)
            .map(a => ({ name: a.name, inAt: a.inAt }))
          : undefined
      });

      return true;
    }

    // تسجيل حضور/انصراف لنفسه (موظف داخل بحسابه)
    if (
      req.method === "POST" &&
      (url === "/api/pharmacy/attendance/in" || url === "/api/pharmacy/attendance/out")
    ) {
      const r = punch(c.u, url.endsWith("/in") ? "in" : "out", "self");
      if (r.error) return bad(r.error, 409);

      json(res, 200, { ok: true, time: r.time });
      return true;
    }

    // تسجيل بالرقم السري من جوه الحساب من غير ما حد يخرج
    if (req.method === "POST" && url === "/api/pharmacy/attendance/pin") {
      const b = await readBody(req);
      const key = "pin|" + clientIp(req) + "|" + pid;
      const recent = (fails.get(key) || []).filter(t => Date.now() - t < 15 * 60e3);

      if (recent.length >= 8) return bad("محاولات كتير. جرّب بعد 15 دقيقة.", 429);

      const u = staffList().find(x => x.id === String(b.staffId));
      const pin = String(b.pin || "");

      if (!u || u.active === false || !u.pin || !/^\d{4,6}$/.test(pin) || !verifyPassword(pin, u.pin)) {
        recent.push(Date.now());
        fails.set(key, recent);
        return bad("الموظف أو الرقم السري غير صحيح.", 401);
      }

      const r = punch(u, b.action === "out" ? "out" : "in", "pin");
      if (r.error) return bad(r.error, 409);

      json(res, 200, { ok: true, name: u.name, time: r.time });
      return true;
    }

    // تقرير الحضور والحساب بالساعة (المدير يشوف الكل، الموظف يشوف نفسه)
    if (req.method === "POST" && url === "/api/pharmacy/attendance/report") {
      if (!c.isOwner) return deny();

      const b = await readBody(req);
      const from = validDate(b.from);
      const to = validDate(b.to);

      if (!from || !to || to <= from || to - from > 32 * 864e5) {
        return bad("الفترة غير صحيحة.");
      }

      const month = /^\d{4}-\d{2}$/.test(String(b.month || "")) ? b.month : "";

      let recs = attendance.filter(a =>
        a.pharmacyId === pid &&
        new Date(a.inAt) >= from &&
        new Date(a.inAt) < to
      );

      let adj = adjustments.filter(a => a.pharmacyId === pid && a.month === month);
      let people = staffList();

      if (!c.isOwner) {
        recs = recs.filter(a => a.userId === c.u.id);
        adj = adj.filter(a => a.userId === c.u.id);
        people = people.filter(u => u.id === c.u.id);
      }

      recs.sort((a, b2) => b2.inAt.localeCompare(a.inAt));

      const summary = people.map(u => {
        const hours = round2(recs.filter(a => a.userId === u.id).reduce((t, a) => t + hrs(a), 0));
        const rate = Number(u.hourlyRate) || 0;
        const adjust = round2(adj.filter(a => a.userId === u.id).reduce((t, a) => t + a.amount, 0));

        return {
          userId: u.id,
          name: u.name,
          active: u.active !== false,
          rate,
          hours,
          base: round2(hours * rate),
          adjust,
          due: round2(hours * rate + adjust)
        };
      });

      json(res, 200, {
        records: recs.map(a => ({ ...a, hours: round2(hrs(a)) })),
        summary,
        adjustments: adj
      });

      return true;
    }

    if (req.method === "POST" && url === "/api/pharmacy/attendance/edit") {
      if (!c.isOwner) return deny();

      const b = await readBody(req);
      const u = staffList().find(x => x.id === String(b.userId));
      if (!u) return bad("الموظف غير موجود.");

      const inD = validDate(b.inAt);
      const outD = b.outAt ? validDate(b.outAt) : null;

      if (!inD) return bad("وقت الحضور غير صحيح.");
      if (b.outAt && !outD) return bad("وقت الانصراف غير صحيح.");
      if (outD && (outD <= inD || outD - inD > 24 * 36e5)) {
        return bad("الانصراف لازم يكون بعد الحضور وبفارق أقل من 24 ساعة.");
      }

      const id = String(b.id || "");
      const other = attendance.find(a =>
        a.pharmacyId === pid && a.userId === u.id && !a.outAt && a.id !== id
      );

      if (!outD && other) return bad("الموظف ده عنده حضور مفتوح بالفعل.", 409);

      const data = {
        userId: u.id,
        name: u.name,
        inAt: inD.toISOString(),
        outAt: outD ? outD.toISOString() : ""
      };

      if (id) {
        const a = attendance.find(x => x.id === id && x.pharmacyId === pid);
        if (!a) return bad("السجل غير موجود.", 404);
        Object.assign(a, data, { review: false, editedBy: c.u.id });
      } else {
        attendance.push({
          id: rid(),
          pharmacyId: pid,
          ...data,
          source: "manual",
          editedBy: c.u.id
        });
      }

      writeJson(ATT, attendance);
      logEvent("attendance_edit", c.u.id, u.name);
      json(res, 200, { ok: true });
      return true;
    }

    if (req.method === "POST" && url === "/api/pharmacy/attendance/delete") {
      if (!c.isOwner) return deny();

      const b = await readBody(req);
      const i = attendance.findIndex(x => x.id === String(b.id) && x.pharmacyId === pid);

      if (i < 0) return bad("السجل غير موجود.", 404);

      attendance.splice(i, 1);
      writeJson(ATT, attendance);
      json(res, 200, { ok: true });
      return true;
    }

    // مكافآت وخصومات على الحساب الشهري
    if (req.method === "POST" && url === "/api/pharmacy/payroll/adjust") {
      if (!c.isOwner) return deny();

      const b = await readBody(req);
      const u = staffList().find(x => x.id === String(b.userId));
      const amount = Number(b.amount);

      if (!u) return bad("الموظف غير موجود.");
      if (!/^\d{4}-\d{2}$/.test(String(b.month || ""))) return bad("الشهر غير صحيح.");
      if (!Number.isFinite(amount) || amount === 0 || Math.abs(amount) > 1e6) {
        return bad("المبلغ غير صحيح (موجب مكافأة، سالب خصم).");
      }

      adjustments.push({
        id: rid(),
        pharmacyId: pid,
        userId: u.id,
        month: b.month,
        amount: round2(amount),
        note: String(b.note || "").trim().slice(0, 120),
        createdAt: new Date().toISOString()
      });

      writeJson(ADJ, adjustments);
      logEvent("payroll_adjust", c.u.id, `${u.name} ${amount}`);
      json(res, 200, { ok: true });
      return true;
    }

    if (req.method === "POST" && url === "/api/pharmacy/payroll/adjust/delete") {
      if (!c.isOwner) return deny();

      const b = await readBody(req);
      const i = adjustments.findIndex(x => x.id === String(b.id) && x.pharmacyId === pid);

      if (i < 0) return bad("غير موجود.", 404);

      adjustments.splice(i, 1);
      writeJson(ADJ, adjustments);
      json(res, 200, { ok: true });
      return true;
    }

    /* ================= الورديات ونهاية اليوم ================= */
    function curShift() { return shifts.find(s => s.pharmacyId === pid && !s.closedAt); }

    function sumSales(fromIso, toIso) {
      const inR = t => t >= fromIso && t < toIso;
      const list = sales.filter(x => x.pharmacyId === pid && inR(x.createdAt));
      const by = { cash: 0, card: 0, wallet: 0, instapay: 0, credit: 0, cod: 0 };

      for (const x of list) {
        for (const p of payOf(x)) {
          if (p.method in by) by[p.method] += p.amount;
        }
      }

      const rets = returns.filter(r => r.pharmacyId === pid && inR(r.createdAt));
      const rby = { cash: 0, card: 0, wallet: 0, instapay: 0, credit: 0, exchange: 0 };

      for (const r of rets) {
        if (r.method in rby) rby[r.method] += r.amount;
      }

      const cols = collections.filter(x => x.pharmacyId === pid && inR(x.createdAt));
      const cby = cols.reduce((m, x) => {
        m[x.method === "cash" ? "cash" : "other"] += x.amount;
        return m;
      }, { cash: 0, other: 0 });

      const sumOf = (arr, f) => round2(arr.reduce((t, x) => t + f(x), 0));

      // مدفوعات الموردين النقدية (دفعات + المدفوع وقت الفاتورة) بتخرج من خزنة الوردية
      const supplierCash = round2(
        sumOf(supplierPayments.filter(x => x.pharmacyId === pid && x.method === "cash" && inR(x.at)), x => x.amount) +
        sumOf(purchases.filter(x => x.pharmacyId === pid && x.type === "invoice" && (x.paidMethod || "cash") === "cash" && inR(x.at)), x => x.paid || 0)
      );
      // مرتجع للمورد بتسوية نقدية بيدخل الخزنة
      const supplierRefundCash = sumOf(
        purchases.filter(x => x.pharmacyId === pid && x.type === "return" && x.settle === "cash" && inR(x.at)), x => x.total
      );
      const expInR = expenses.filter(x => x.pharmacyId === pid && x.method === "cash" && inR(x.at));
      const expensesCash = sumOf(expInR.filter(x => x.kind === "expense"), x => x.amount);
      const revenuesCash = sumOf(expInR.filter(x => x.kind === "revenue"), x => x.amount);

      const disc = list.reduce((t, x) =>
        t + x.discount + x.items.reduce((a, i) => a + (i.discount || 0), 0), 0
      );

      const total = list.reduce((t, x) => t + x.total, 0);

      return {
        count: list.length,
        total: round2(total),
        cash: round2(by.cash),
        card: round2(by.card),
        wallet: round2(by.wallet),
        instapay: round2(by.instapay),
        credit: round2(by.credit),
        cod: round2(by.cod),
        discount: round2(disc),
        fees: round2(list.reduce((t, x) => t + (x.fee || 0), 0)),
        returnsCount: rets.length,
        returnsTotal: round2(rets.reduce((t, r) => t + r.amount, 0)),
        returnsCash: round2(rby.cash), returnsCard: round2(rby.card),
        collectionsCash: round2(cby.cash),
        collectionsOther: round2(cby.other),
        supplierCash, supplierRefundCash, expensesCash, revenuesCash,
        net: round2(total - rets.reduce((t, r) => t + r.amount, 0))
      };
    };

    // المتوقع في الدرج = البداية + نقد المبيعات + التحصيلات + إيرادات نقدية + مرتجع مورد نقدي
    //                    - مرتجعات نقدية - مدفوعات موردين نقدية - مصروفات نقدية
    function expectedOf(sh, t) { return round2(
      sh.openingCash + t.cash + t.card + t.collectionsCash + t.revenuesCash + t.supplierRefundCash
      - t.returnsCash - t.returnsCard - t.supplierCash - t.expensesCash
    ); }
        function detail(fromIso, toIso) {
      const list = sales.filter(x =>
        x.pharmacyId === pid &&
        x.createdAt >= fromIso &&
        x.createdAt < toIso
      );

      const map = new Map();

      for (const x of list) {
        for (const i of x.items) {
          const m = map.get(i.name) || { name: i.name, qty: 0, total: 0 };
          m.qty += i.qty;
          m.total = round2(m.total + i.total);
          map.set(i.name, m);
        }
      }

      const rec = receivings.filter(r =>
        r.pharmacyId === pid &&
        r.at >= fromIso &&
        r.at < toIso
      );

      return {
        items: [...map.values()].sort((a, b) => b.qty - a.qty).slice(0, 40),
        itemsCount: list.reduce((t, x) =>
          t + x.items.reduce((a, i) => a + i.qty, 0), 0
        ),
        invFrom: list.length ? list[0].invoiceNo : "",
        invTo: list.length ? list[list.length - 1].invoiceNo : "",
        received: {
          count: rec.reduce((t, r) => t + r.count, 0),
          qty: rec.reduce((t, r) => t + r.qty, 0)
        },
        staff: [...new Set(attendance.filter(a =>
          a.pharmacyId === pid &&
          a.inAt < toIso &&
          (!a.outAt || a.outAt > fromIso)
        ).map(a => a.name))]
      };
    };

    const people = () => {
      const owner = getUsers().find(x => x.id === ownerOf(pid));

      return [
        { id: pid, name: (owner && owner.name) || "المدير", owner: true },
        ...staffList()
          .filter(u => u.active !== false)
          .map(u => ({
            id: u.id,
            name: u.name,
            present: !!openRec(u.id)
          }))
      ];
    };

    if (req.method === "GET" && url === "/api/pharmacy/shifts/current") {
      if (!can("pos")) return deny();
      rollDay();

      const s = curShift();
      let live = null;

      if (s) {
        const to = new Date(Date.now() + 1).toISOString();
        const t = sumSales(s.openedAt, to);

        live = {
          ...t,
          ...detail(s.openedAt, to),
          expectedCash: expectedOf(s, t)
        };
      }

      json(res, 200, {
        shift: s || null,
        live,
        isOwner: c.isOwner,
        people: people().filter(p => p.id !== c.u.id)
      });

      return true;
    }

    if (req.method === "POST" && url === "/api/pharmacy/shifts/open") {
      if (!can("pos")) return deny();
      if (curShift()) return bad("في وردية مفتوحة بالفعل.", 409);

      const cash = Number((await readBody(req)).openingCash);
      if (!(cash >= 0)) return bad("النقدية في الدرج غير صحيحة.");

      const now = new Date().toISOString();

      shifts.push({
        id: rid(),
        pharmacyId: pid,
        dayStart: now,
        openedAt: now,
        openedBy: c.u.id,
        openedByName: c.u.name,
        openingCash: round2(cash),
        closedAt: ""
      });

      writeJson(SHIFTS, shifts);
      logEvent("shift_open", c.u.id, String(cash));
      json(res, 200, { ok: true });
      return true;
    }

    if (req.method === "POST" && url === "/api/pharmacy/shifts/close") {
      if (!can("pos")) return deny();

      const s = curShift();
      if (!s) return bad("مفيش وردية مفتوحة.");

      const b = await readBody(req);
      const counted = Number(b.countedCash);

      if (!(counted >= 0)) return bad("اكتب النقدية الفعلية في الدرج.");

      const handId = String(b.handoverToId || "");
      const endOfDay = !handId;

      if (endOfDay && handId) {
        return bad("اختار تسليم لموظف أو إقفال اليوم، مش الاتنين.");
      }

      if (handId && handId === c.u.id) {
        return bad("مينفعش تسلّم الشيفت لنفسك. اختار موظف تاني.");
      }

      const next = handId ? people().find(x => x.id === handId) : null;
      if (handId && !next) return bad("الموظف المستلم غير موجود.");

      const now = new Date().toISOString();
      const t = sumSales(s.openedAt, now);
      const expected = expectedOf(s, t);

      Object.assign(s, {
        closedAt: now,
        closedBy: c.u.id,
        closedByName: c.u.name,
        countedCash: round2(counted),
        expectedCash: expected,
        diff: round2(counted - expected),

        cashSales: t.cash,
        cardSales: t.card,
        walletSales: t.wallet,
        instapaySales: t.instapay,
        creditSales: t.credit,
        codSales: t.cod,

        returnsTotal: t.returnsTotal,
        returnsCash: t.returnsCash,
        returnsCount: t.returnsCount,
        collectionsCash: t.collectionsCash,
        collectionsOther: t.collectionsOther,

        supplierCash: t.supplierCash,
        supplierRefundCash: t.supplierRefundCash,
        expensesCash: t.expensesCash,
        revenuesCash: t.revenuesCash,

        deliveryFees: t.fees,
        salesCount: t.count,
        totalSales: t.total,
        discounts: t.discount,

        ...detail(s.openedAt, now),

        hours: round2((Date.now() - new Date(s.openedAt)) / 36e5),
        notes: String(b.notes || "").trim().slice(0, 300),
        endOfDay,

        handoverTo: next ? next.id : "",
        handoverToName: next ? next.name : ""
      });

      if (next) {
        shifts.push({
          id: rid(),
          pharmacyId: pid,
          dayStart: s.dayStart,
          openedAt: now,
          openedBy: next.id,
          openedByName: next.name,
          openingCash: round2(Math.max(0, s.countedCash - t.card + t.returnsCard)),
          closedAt: "",
          handoverFrom: s.id
        });
      }

      if (endOfDay) {
        const d = sumSales(s.dayStart, now);
        const chain = shifts.filter(x =>
          x.pharmacyId === pid &&
          x.dayStart === s.dayStart &&
          x.closedAt
        );

        s.day = {
          ...d,
          hours: round2((Date.now() - new Date(s.dayStart)) / 36e5),
          from: s.dayStart,
          to: now,
          shifts: chain.length,
          diff: round2(chain.reduce((a, x) => a + x.diff, 0))
        };
      }

      writeJson(SHIFTS, shifts);
      logEvent(endOfDay ? "day_close" : "shift_close", c.u.id, `${s.totalSales} / فرق ${s.diff}`);

      json(res, 200, { ok: true, shift: s });
      return true;
    }

    if (req.method === "GET" && url === "/api/pharmacy/day-reports") {
      if (!c.isOwner) return deny();
      rollDay();
      const reports = shifts
        .filter(s => s.pharmacyId === pid && s.closedAt && s.endOfDay && s.day)
        .map(s => ({ id: s.id, autoClosed: !!s.autoClosed, ...s.day }))
        .sort((a, b) => String(b.to).localeCompare(String(a.to)))
        .slice(0, 90);
      json(res, 200, { reports });
      return true;
    }

    if (req.method === "GET" && url === "/api/pharmacy/shifts/list") {
      if (!can("sales_view")) return deny();

      json(res, 200, {
        shifts: shifts.filter(s => s.pharmacyId === pid && s.closedAt).slice(-60).reverse()
      });

      return true;
    }


    /* ================= المصروفات والإيرادات ================= */
    if (req.method === "GET" && url === "/api/pharmacy/expenses") {
      if (!can("pos", "finance", "sales_view")) return deny();

      const all = expenses.filter(x => x.pharmacyId === pid);
      const seeAll = can("finance");
      const list = (seeAll ? all : all.filter(x => x.by === c.u.id && Date.now() - new Date(x.at) < 864e5))
        .slice(-600).reverse();

      json(res, 200, { entries: list, seeAll });
      return true;
    }

    if (req.method === "POST" && url === "/api/pharmacy/expenses/save") {
      if (!can("pos", "finance")) return deny();

      const b = await readBody(req);
      const kind = b.kind === "revenue" ? "revenue" : "expense";
      const amount = round2(Number(b.amount));
      const method = EXP_METHODS.includes(b.method) ? b.method : "cash";
      const category = String(b.category || "").trim().slice(0, 40) || "أخرى";
      const note = String(b.note || "").trim().slice(0, 150);

      if (!(amount > 0) || amount > 1e8) return bad("اكتب مبلغ صحيح.");

      let at = new Date().toISOString();
      // تاريخ سابق مسموح للمالية فقط وبدون النقدي (عشان ما يبوّظش حساب شيفت اتقفل)
      if (can("finance") && method !== "cash" && /^\d{4}-\d{2}-\d{2}$/.test(String(b.date || ""))) {
        const d = new Date(b.date + "T12:00:00");
        if (!isNaN(d) && d <= new Date()) at = d.toISOString();
      }

      if (method === "cash" && phone) return noCash();
      if (method === "cash") ensureShift();

      const row = {
        id: rid8(), pharmacyId: pid, kind, category, amount, method, note,
        at, by: c.u.id, byName: c.u.name
      };

      expenses.push(row);
      writeJson(EXP, expenses);
      logEvent(kind === "revenue" ? "revenue_add" : "expense_add", c.u.id, `${category} ${amount}`);
      json(res, 200, { ok: true, entry: row });
      return true;
    }

    if (req.method === "POST" && url === "/api/pharmacy/expenses/delete") {
      if (!can("finance")) return deny();

      const id = String((await readBody(req)).id || "");
      const i = expenses.findIndex(x => x.id === id && x.pharmacyId === pid);
      if (i < 0) return bad("القيد غير موجود.", 404);

      if (phone && expenses[i].method === "cash") return noCash();
      const [r] = expenses.splice(i, 1);
      writeJson(EXP, expenses);
      logEvent("expense_delete", c.u.id, `${r.category} ${r.amount}`);
      json(res, 200, { ok: true });
      return true;
    }

    /* ================= الأرباح والخسائر ================= */
    if (req.method === "POST" && url === "/api/pharmacy/reports/pnl") {
      if (!can("finance", "dashboard")) return deny();

      const b = await readBody(req);
      const from = validDate(b.from), to = validDate(b.to);
      if (!from || !to || to <= from || to - from > 400 * 864e5) return bad("الفترة غير صحيحة.");

      const fromIso = from.toISOString(), toIso = to.toISOString();
      const inR = t => t >= fromIso && t < toIso;
      const byId = new Map(mine().map(p => [p.id, p]));

      let grossSales = 0, fees = 0, discounts = 0, cogs = 0, estimatedLines = 0;

      for (const x of sales.filter(v => v.pharmacyId === pid && inR(v.createdAt))) {
        grossSales += Number(x.total) || 0;
        fees += Number(x.fee) || 0;
        discounts += (Number(x.discount) || 0) + (x.items || []).reduce((a, i) => a + (Number(i.discount) || 0), 0);

        for (const it of x.items || []) {
          const netQty = Math.max(0, (Number(it.qty) || 0) - (Number(it.returned) || 0));
          let unitCost;

          if (it.costSnapshot !== undefined && it.costSnapshot !== null) {
            unitCost = Number(it.costSnapshot) || 0;
          } else {
            const p = byId.get(it.productId);
            unitCost = p ? (Number(p.cost) || 0) / upbOf(p) * (Number(it.unitSize) || 1) : 0;
            estimatedLines++;
          }

          cogs += unitCost * netQty;
        }
      }

      const returnsTotal = returns.filter(r => r.pharmacyId === pid && inR(r.createdAt)).reduce((t, r) => t + (Number(r.amount) || 0), 0);
      const netSales = grossSales - fees - returnsTotal;
      const grossProfit = netSales - cogs;

      const inRange = expenses.filter(x => x.pharmacyId === pid && inR(x.at));
      const group = kind => {
        const m = new Map();
        for (const x of inRange.filter(v => v.kind === kind)) m.set(x.category, (m.get(x.category) || 0) + x.amount);
        return [...m.entries()].map(([category, amount]) => ({ category, amount: round2(amount) })).sort((a, z) => z.amount - a.amount);
      };

      const expenseRows = group("expense");
      const revenueRows = group("revenue");
      const expensesTotal = round2(expenseRows.reduce((t, x) => t + x.amount, 0));
      const otherRevenue = round2(revenueRows.reduce((t, x) => t + x.amount, 0));

      const includePayroll = b.includePayroll !== false;
      let payroll = 0;

      if (includePayroll) {
        for (const u of staffList()) {
          const hours = attendance
            .filter(a => a.pharmacyId === pid && a.userId === u.id && inR(a.inAt))
            .reduce((t, a) => t + hrs(a), 0);
          payroll += hours * (Number(u.hourlyRate) || 0);
        }
        const fm = fromIso.slice(0, 7), tm = new Date(to.getTime() - 1).toISOString().slice(0, 7);
        payroll += adjustments.filter(a => a.pharmacyId === pid && a.month >= fm && a.month <= tm)
          .reduce((t, a) => t + (Number(a.amount) || 0), 0);
      }

      const purchasesIn = purchases.filter(x => x.pharmacyId === pid && inR(x.at));
      const inventoryValue = mine().reduce((t, p) => t + (Number(p.cost) || 0) * (stockUnits(p) / upbOf(p)), 0);
      const receivables = myCust().reduce((t, x) => t + Math.max(0, custBalance(x.id)), 0);
      const payables = mySuppliers().reduce((t, x) => t + Math.max(0, supplierBalance(x.id)), 0);

      json(res, 200, {
        from: fromIso, to: toIso,
        grossSales: round2(grossSales), fees: round2(fees), returnsTotal: round2(returnsTotal),
        discounts: round2(discounts), netSales: round2(netSales),
        cogs: round2(cogs), estimatedLines, grossProfit: round2(grossProfit),
        otherRevenue, revenueRows, expensesTotal, expenseRows,
        payroll: round2(payroll), includePayroll,
        netProfit: round2(grossProfit + otherRevenue - expensesTotal - payroll),
        purchasesTotal: round2(purchasesIn.filter(x => x.type === "invoice").reduce((t, x) => t + x.total, 0)),
        purchaseReturns: round2(purchasesIn.filter(x => x.type === "return").reduce((t, x) => t + x.total, 0)),
        supplierPaid: round2(supplierPayments.filter(x => x.pharmacyId === pid && inR(x.at)).reduce((t, x) => t + x.amount, 0)),
        inventoryValue: round2(inventoryValue), receivables: round2(receivables), payables: round2(payables)
      });
      return true;
    }

    /* ================= كشف حساب عميل ================= */
    if (req.method === "POST" && url === "/api/pharmacy/customers/statement") {
      if (!can("pos", "sales_view", "customers")) return deny();

      const custId = String((await readBody(req)).customerId || "");
      const cu = myCust().find(x => x.id === custId);
      if (!cu) return bad("العميل غير موجود.", 404);

      const rows = [
        ...sales.filter(x => x.pharmacyId === pid && x.customerId === cu.id && (x.creditAmount || 0) > 0)
          .map(x => ({ at: x.createdAt, kind: "فاتورة آجل", ref: x.invoiceNo || "", debit: x.creditAmount, credit: 0 })),
        ...collections.filter(x => x.pharmacyId === pid && x.type === "customer" && x.customerId === cu.id)
          .map(x => ({ at: x.createdAt, kind: "سداد", ref: x.method, debit: 0, credit: x.amount })),
        ...returns.filter(x => x.pharmacyId === pid && x.method === "credit" && x.customerId === cu.id)
          .map(x => ({ at: x.createdAt, kind: "مرتجع على الحساب", ref: "", debit: 0, credit: x.amount }))
      ].sort((a, z) => a.at.localeCompare(z.at));

      let run = 0;
      for (const r of rows) { run = round2(run + r.debit - r.credit); r.balance = run; }

      json(res, 200, { customer: cu, balance: custBalance(cu.id), rows });
      return true;
    }

    /* ---- تسجيل حضور/انصراف موظف بواسطة المدير ---- */
    if (req.method === "POST" && url === "/api/pharmacy/attendance/mark") {
      if (!c.isOwner) return deny();

      const b = await readBody(req);
      const u = staffList().find(x => x.id === String(b.staffId));
      if (!u) return bad("الموظف غير موجود.", 404);

      const r = punch(u, b.action === "out" ? "out" : "in", "owner");
      if (r.error) return bad(r.error, 409);

      json(res, 200, { ok: true, name: u.name, time: r.time });
      return true;
    }

    /* ---- الموظفين (المدير فقط) ---- */
    if (url.startsWith("/api/pharmacy/staff")) {
      if (!c.isOwner) return deny();

      const staffOf = () => getUsers().filter(u =>
        u.role === "staff" && u.pharmacyId === pid
      );

      if (req.method === "GET" && url === "/api/pharmacy/staff") {
        json(res, 200, {
          staff: staffOf().map(u => ({
            id: u.id,
            name: u.name,
            username: u.username,
            staffRole: u.staffRole === "cashier" ? "seller" : u.staffRole,
            permissions: u.permissions || [],
            active: u.active !== false,
            hourlyRate: Number(u.hourlyRate) || 0,
            hasPin: !!u.pin
          }))
        });

        return true;
      }

      if (req.method === "GET" && url === "/api/pharmacy/staff/activity") {
        const ids = new Set(staffOf().map(u => u.id));

        json(res, 200, {
          logs: getActivity().filter(l => ids.has(l.userId)).slice(-100).reverse()
        });

        return true;
      }

      if (req.method === "POST" && url === "/api/pharmacy/staff/toggle") {
        const b = await readBody(req);
        const u = staffOf().find(x => x.id === String(b.id));

        if (!u) return bad("الموظف غير موجود.", 404);

        u.active = !!b.active;
        writeJson(ctx.USERS_FILE, getUsers());
        logEvent(u.active ? "staff_enable" : "staff_disable", c.u.id, u.username);

        json(res, 200, { ok: true });
        return true;
      }

      if (req.method === "POST" && url === "/api/pharmacy/staff/save") {
        const b = await readBody(req);
        const name = String(b.name || "").trim().slice(0, 60);
        const reqRole = b.staffRole === "cashier" ? "seller" : b.staffRole;
        const staffRole = PRESETS[reqRole] ? reqRole : "seller";

        const permissions = Array.isArray(b.permissions)
          ? b.permissions.filter(p => PERMS.includes(p) && p !== "staff")
          : PRESETS[staffRole];

        const password = String(b.password || "");

        if (name.length < 2) return bad("اسم الموظف مطلوب.");

        const rate = Number(b.hourlyRate || 0);
        if (!(rate >= 0) || rate > 100000) return bad("سعر الساعة غير صحيح.");

        const pin = String(b.pin || "");
        if (pin && !/^\d{4,6}$/.test(pin)) {
          return bad("الرقم السري للحضور من 4 إلى 6 أرقام.");
        }

        if (b.id) {
          const u = staffOf().find(x => x.id === b.id);
          if (!u) return bad("الموظف غير موجود.", 404);

          if (password) {
            if (password.length < 8 || password.length > 100) {
              return bad("كلمة السر من 8 إلى 100 حرف.");
            }

            Object.assign(u, hashPassword(password));
          }

          Object.assign(u, {
            name,
            staffRole,
            permissions,
            active: b.active !== false,
            hourlyRate: round2(rate)
          });

          if (pin) u.pin = hashPassword(pin);
          logEvent("staff_update", c.u.id, u.username);
        } else {
          const username = String(b.username || "").trim().toLowerCase();

          if (!/^[a-z0-9_.-]{3,30}$/.test(username)) {
            return bad("اسم المستخدم: حروف إنجليزية وأرقام (3-30).");
          }

          if (getUsers().some(x => x.username === username)) {
            return bad("اسم المستخدم مستخدم بالفعل.", 409);
          }

          if (password.length < 8 || password.length > 100) {
            return bad("كلمة السر من 8 إلى 100 حرف.");
          }

          getUsers().push({
            id: crypto.randomBytes(8).toString("hex"),
            name,
            role: "staff",
            staffRole,
            username,
            contact: "staff:" + username,
            contactType: "username",
            pharmacyId: pid,
            permissions,
            active: true,
            verified: true,
            hourlyRate: round2(rate),
            ...(pin ? { pin: hashPassword(pin) } : {}),
            createdAt: new Date().toISOString(),
            ...hashPassword(password)
          });

          logEvent("staff_create", c.u.id, username);
        }

        writeJson(ctx.USERS_FILE, getUsers());
        json(res, 200, { ok: true });
        return true;
      }
    }

    return bad("مسار غير معروف.", 404);
  }
}
