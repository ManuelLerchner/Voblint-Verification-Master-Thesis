#!/usr/bin/env node
// Capture the images of pages/gallery.html. Run pages-dev first. Uses the same
// ignored Playwright install as capture_readme_figures.mjs.
//
//   node scripts/capture_gallery.mjs [name...]   capture all images, or the named ones
//   node scripts/capture_gallery.mjs --check     fail if a source or image changed
import { createHash } from "node:crypto";
import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const root = join(dirname(fileURLToPath(import.meta.url)), "..");
const base = process.env.GALLERY_BASE || "http://localhost:8000";
const metadata = join(root, "docs/images/gallery/gallery.json");

const film = ["pages/animation.html", "pages/animation.css", "pages/animation.js", "pages/animation-data.js"];
const galaxy = ["pages/proof-galaxy.html", "pages/proof-galaxy.css", "pages/proof-galaxy.js"];
// `scene` is a stop of the film, `figure` the nth match of a selector on the home
// page, `part` the piece of that figure to keep.
const images = {
  "animation-overview": { file: "docs/images/animation-overview.png", page: "animation.html", scene: 11, sources: film },
  "proof-galaxy-overview": { file: "docs/images/proof-galaxy-overview.png", page: "proof-galaxy.html", settle: 9000, sources: galaxy },
  "abstract-interpretation-vs-testing": { figure: [".scene-runs", 0], css: ["runs"] },
  "program-to-control-flow-graph": { figure: [".scene-source-morph", 0], part: ".sm-layout", css: ["source-morph"] },
  "activation-trace-nested-calls": { figure: [".scene-nest", 1], css: ["nest"] },
  "calling-contexts-interval-analysis": { figure: [".scene-context", 0], choose: "Call string k=2", css: ["context"] },
  "verified-static-analyzer-trust-boundary": { figure: [".scene-trust", 0], css: ["trust"] },
};
for (const [name, image] of Object.entries(images)) image.file ??= `docs/images/gallery/${name}.png`;

const hash = (bytes) => createHash("sha256").update(bytes).digest("hex");
const read = (name) => readFileSync(join(root, name));
// Hash only the figure's own markup, so edits elsewhere on the page keep its image.
const markup = ([selector, index]) => {
  const name = selector.slice(1);
  const found = [...read("pages/index.html").toString().matchAll(/<figure class="([^"]*)"[\s\S]*?<\/figure>/g)].filter((match) => match[1].split(" ").includes(name));
  if (!found[index]) throw new Error(`pages/index.html has no figure ${index} matching ${selector}`);
  return found[index][0].replace(/<figcaption>[\s\S]*?<\/figcaption>/, "");
};
const sourcesOf = ({ figure, css, sources }) => {
  const files = sources ?? css.map((name) => `pages/figures/${name}.css`);
  const hashes = Object.fromEntries(files.map((name) => [name, hash(read(name))]));
  return figure ? { markup: hash(markup(figure)), ...hashes } : hashes;
};

const record = existsSync(metadata) ? JSON.parse(readFileSync(metadata)) : {};
if (process.argv.includes("--check")) {
  const stale = Object.entries(images).filter(([name, image]) => JSON.stringify(record[name]?.sources) !== JSON.stringify(sourcesOf(image)) || record[name].image !== hash(read(image.file)));
  if (stale.length) {
    console.error(`Gallery images drifted. With pages-dev running: node scripts/capture_gallery.mjs ${stale.map(([name]) => name).join(" ")}`);
    process.exit(1);
  }
  console.log(`Gallery: ${Object.keys(images).length} images match their sources.`);
} else {
  const wanted = process.argv.slice(2);
  const unknown = wanted.filter((name) => !images[name]);
  if (unknown.length) throw new Error(`unknown image: ${unknown.join(", ")}`);
  const { chromium } = createRequire(join(root, "build/capture/package.json"))("playwright-core");
  const gpu = process.platform === "darwin" ? ["--use-angle=metal", "--enable-gpu"] : [];
  const browser = await chromium.launch({ args: gpu, ...(process.env.CHROME_PATH ? { executablePath: process.env.CHROME_PATH } : { channel: "chrome" }) });
  const capture = async ([name, image]) => {
    const { figure, part, choose, scene, settle = 2500 } = image;
    const page = await browser.newPage({
      viewport: figure ? { width: 1300, height: 1400 } : { width: 1200, height: 630 },
      deviceScaleFactor: figure ? 1.5 : 1,
      reducedMotion: figure ? "reduce" : "no-preference",
    });
    const errors = [];
    page.on("pageerror", (error) => errors.push(error.message));
    await page.goto(`${base}/${image.page ?? "index.html"}`);
    await page.evaluate(() => document.fonts.ready);
    if (scene !== undefined) {
      await page.waitForTimeout(1500);
      await page.evaluate((index) => {
        const sections = [...document.querySelectorAll("#film section")];
        const dwell = sections.slice(0, index).map((s) => Number(s.style.getPropertyValue("--dwell")) || 0);
        scrollTo(0, sections[0].offsetHeight * (index + dwell.reduce((a, b) => a + b, 0)));
      }, scene);
    }
    let target = page;
    if (figure) {
      target = page.locator(figure[0]).nth(figure[1]);
      await page.addStyleTag({ content: ".site-nav, figure.scene > figcaption { display: none !important } figure.scene { box-shadow: none !important; border-radius: 0 !important }" });
      await target.scrollIntoViewIfNeeded();
      if (choose) await target.getByText(choose, { exact: true }).first().click();
      await page.mouse.move(0, 0);
    }
    await page.waitForTimeout(settle);
    if (errors.length) throw new Error(`${name}: ${errors.join("\n")}`);
    const bytes = await (part ? target.locator(part) : target).screenshot();
    // A figure that never painted compresses to a few kilobytes.
    if (bytes.length < 20000) throw new Error(`${name}: the capture is blank`);
    mkdirSync(dirname(join(root, image.file)), { recursive: true });
    writeFileSync(join(root, image.file), bytes);
    record[name] = { width: bytes.readUInt32BE(16), height: bytes.readUInt32BE(20), sources: sourcesOf(image), image: hash(bytes) };
    console.log(`${name}: ${record[name].width} × ${record[name].height}`);
    await page.close();
  };
  try {
    // One page at a time: pages captured side by side sometimes come out blank.
    for (const entry of Object.entries(images)) if (!wanted.length || wanted.includes(entry[0])) await capture(entry);
    const ordered = Object.fromEntries(Object.keys(images).filter((name) => record[name]).map((name) => [name, record[name]]));
    writeFileSync(metadata, `${JSON.stringify(ordered, null, 2)}\n`);
  } finally {
    await browser.close();
  }
}
