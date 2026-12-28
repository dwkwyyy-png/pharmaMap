// قاعدة الباركود المركزية: تحقق GTIN + بحث + استيراد. لا تحتوي أسعاراً.
export const isInternal = c => /^99\d{11}$/.test(String(c || ""));
export const looksGtin = c => /^(\d{8}|\d{12,14})$/.test(String(c || ""));
export const gtinKey = c => (looksGtin(c) ? String(c).padStart(14, "0") : String(c || ""));
export function validGtin(c) {
  if (!looksGtin(c) || /^0+$/.test(c)) return false;
  const d = [...String(c)].map(Number), check = d.pop();
  const sum = d.reverse().reduce((t, n, i) => t + n * (i % 2 ? 1 : 3), 0);
  return (10 - (sum % 10)) % 10 === check;
}
export const EXTRA_FIELDS = ["manufacturer", "strength", "form", "packSize"];
const TEXT = ["name", "activeIngredient", "source", ...EXTRA_FIELDS];
const codesOf = r => [r.gtin, ...(r.extraGtins || [])];
const norm = s => String(s || "").trim().toLowerCase().replace(/\s+/g, " ");

export function createBarcodeCatalog({ seedFile, storeFile, readJson, writeJson }) {
  const byGtin = new Map(), index = new Map();
  const put = r => byGtin.set(gtinKey(r.gtin), r);
  const reindex = () => { index.clear(); for (const r of byGtin.values()) for (const c of codesOf(r)) index.set(gtinKey(c), r); };

  function check(raw) {
    const r = { gtin: String(raw.gtin ?? raw.barcode ?? "").trim() };
    for (const k of TEXT) r[k] = String(raw[k] ?? "").trim().slice(0, 150);
    for (const k of ["stripsPerBox", "pillsPerStrip"]) {
      const s = String(raw[k] ?? "").trim(), n = s === "" ? 0 : Number(s);
      if (!Number.isInteger(n) || n < 0 || n > 1000) return { error: `قيمة ${k} غير صحيحة` };
      r[k] = n;
    }
    const extra = Array.isArray(raw.extraGtins) ? raw.extraGtins : String(raw.extraGtins || "").split(/[\s,;|،]+/);
    r.extraGtins = [...new Set(extra.map(x => String(x).trim()).filter(x => x && gtinKey(x) !== gtinKey(r.gtin)))];
    r.verified = ["true", "1", "yes", "verified", "موثق"].includes(String(raw.verified ?? "").trim().toLowerCase());
    for (const c of codesOf(r)) {
      if (!validGtin(c)) return { error: `GTIN غير صحيح (الطول أو رقم التحقق): ${c || "فارغ"}` };
      // 99 = كود الصيدلية الداخلي، والـ13 خانة التي تبدأ بـ2 أكواد محلية للمتاجر
      if (isInternal(c) || /^2\d{12}$/.test(c)) return { error: `كود داخلي وليس GTIN شركة: ${c}` };
    }
    if (!r.name) return { error: "الاسم التجاري مطلوب" };
    if (!r.source) return { error: "مصدر البيانات (source) مطلوب" };
    return { record: r };
  }

  // تحميل: ملف المشروع أولاً ثم تعديلات الأدمن المحفوظة (MongoDB أو data/)
  for (const data of [readJson(seedFile, {}), readJson(storeFile, {})])
    for (const raw of data?.products || []) {
      const { record, error } = check(raw);
      if (error) console.warn("barcode-catalog: سجل مرفوض:", error);
      else put(record);
    }
  reindex();

  return {
    size: () => byGtin.size,
    list: () => [...byGtin.values()],
    find: code => index.get(gtinKey(code)) || null,
    // replace = الأدمن راجع التعارض ووافق على تحديث نفس الـ GTIN
    async import(rows, { replace = false, dryRun = false, save = writeJson } = {}) {
      const report = { total: rows.length, accepted: 0, rejected: 0, duplicates: 0, conflicts: 0, errors: [] };
      const next = new Map(byGtin), taken = new Map(index);
      rows.forEach((raw, i) => {
        const reject = (reason, kind) => {
          report.rejected++; if (kind) report[kind]++;
          if (report.errors.length < 100) report.errors.push({ row: i + 1, reason });
        };
        const { record: r, error } = check(raw || {});
        if (error) return reject(error);
        const key = gtinKey(r.gtin), old = next.get(key);
        const other = codesOf(r).map(c => taken.get(gtinKey(c))).find(x => x && gtinKey(x.gtin) !== key);
        if (other) return reject(`تعارض: الباركود مسجل لمنتج آخر (${other.name})`, "conflicts");
        if (old) {
          if (JSON.stringify(old) === JSON.stringify(r)) return reject("مكرر", "duplicates");
          if (!replace) return reject(`تعارض مع سجل قائم (${old.name}${norm(old.name) === norm(r.name) ? "، بيانات مختلفة" : ""}) ويحتاج مراجعة`, "conflicts");
          for (const c of codesOf(old)) taken.delete(gtinKey(c));
        }
        next.set(key, r);
        for (const c of codesOf(r)) taken.set(gtinKey(c), r);
        report.accepted++;
      });
      if (!dryRun && report.accepted) {
        await save(storeFile, { version: 1, products: [...next.values()] });
        byGtin.clear(); for (const r of next.values()) put(r); reindex();
      }
      return report;
    }
  };
}
