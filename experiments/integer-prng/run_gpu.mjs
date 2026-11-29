// Opens out/gpu.html in a local Chrome with WebGPU enabled and prints the result block.
// Usage: node run_gpu.mjs file:///abs/path/out/gpu.html ["extra chrome flags"]
// Requires: npm install puppeteer-core, and Chrome at /usr/bin/google-chrome.
import puppeteer from "puppeteer-core";
(async () => {
  const [page_url, flags] = [process.argv[2], (process.argv[3] || "").split(" ").filter(Boolean)];
  const browser = await puppeteer.launch({executablePath: "/usr/bin/google-chrome", headless: "new",
    args: ["--no-sandbox", "--enable-unsafe-webgpu", ...flags]});
  const page = await browser.newPage();
  await page.goto(page_url);
  await page.waitForFunction(() => /DONE|ERROR/.test(document.getElementById("out").textContent), {timeout: 60000});
  process.stdout.write(await page.$eval("#out", e => e.textContent));
  await browser.close();
})().catch(e => { console.error("RUNNER ERROR", e.message); process.exit(1); });
