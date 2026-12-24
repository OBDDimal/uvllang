// Exercises the standalone JS build (`zig build -Djs=true`) in plain Node.
// Usage: node js_standalone.mjs <js-dir> <model.uvl> <featureide.xml>
// Prints one JSON line with the results; exits non-zero on any failure.
import fs from "fs";
import path from "path";
import { pathToFileURL } from "url";

const [, , jsDir, uvlPath, xmlPath] = process.argv;
const { UvlParser, sniffFormat } = await import(pathToFileURL(path.join(jsDir, "uvlparser.mjs")));
const parser = (await UvlParser.load(path.join(jsDir, "uvlparser.wasm"))).value;
// The methods return results; this script wants the values and fails on errors.
const uvl = new Proxy({}, { get: (_, method) => (...args) => {
  const r = parser[method](...args);
  if (!r.ok) throw new Error(r.error.message);
  return r.value;
} });

const src = fs.readFileSync(uvlPath, "utf8");
const { dimacs, nonBoolean } = uvl.sourceToCnf(src);
const smt = uvl.sourceToSmt(src);
const fromDimacs = uvl.anyToUvl(dimacs);
const fromSmt = uvl.anyToUvl(smt);
const fromXml = uvl.anyToUvl(fs.readFileSync(xmlPath, "utf8"));
const toXml = uvl.uvlToFeatureide(src);
const toSxfm = uvl.uvlToSxfm(src);
const viaXml = uvl.anyToUvl(toXml);
const viaSxfm = uvl.anyToUvl(toSxfm);

let error = null;
error = parser.sourceToCnf("features\n  Root\n   !!!").error?.message;

// Heap growth: repeated large allocations must not detach the wrapper's views.
for (let i = 0; i < 20; i++) uvl.dimacsToUvl(dimacs);

console.log(JSON.stringify({
  cnfLines: dimacs.split("\n").length,
  smtLines: smt.split("\n").length,
  fromDimacs, fromSmt, fromXml,
  toXml: toXml.slice(0, 200), toSxfm: toSxfm.slice(0, 200),
  viaXmlFeatures: (viaXml.match(/\n/g) || []).length, viaSxfmFeatures: (viaSxfm.match(/\n/g) || []).length,
  nonBoolean,
  error,
  formats: [sniffFormat(dimacs), sniffFormat(smt), sniffFormat(fs.readFileSync(xmlPath, "utf8")), sniffFormat(src)],
}));
