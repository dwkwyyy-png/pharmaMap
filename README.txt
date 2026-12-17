PharmaMap - Drug Admin Update

Files in this package:
1) server.js       Replace the existing server.js
2) admin.html      Replace the existing admin.html
3) admin-drugs.html Add this new file beside server.js, index.html and drugs.js

Important:
- Keep the existing drugs.js file. Do not delete or edit it for this update.
- On the first server start, the server imports the existing RAW records from drugs.js into MongoDB (key: drugs.json) if no drug database has been saved yet.
- The import is one-time: later restarts use the saved MongoDB records and do not import duplicates.
- The server now responds to /drugs.js using the saved database, in the same RAW format that the current index.html already reads. Therefore index.html does not need to be changed for this feature.
- Admin login remains at /admin. After login, use the shiny gold button "تعديل الأدوية". The editor is at /admin/drugs.
- Add/edit/delete operations require the admin session and are saved to MongoDB. Without MongoDB, local development falls back to data/drugs.json.

Deploy all three files together. Keep your existing .env and secrets unchanged.
