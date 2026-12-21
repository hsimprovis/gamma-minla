const { chromium } = require('playwright');
const fs = require('fs');
const path = require('path');
const { pathToFileURL } = require('url');
const { spawnSync } = require('node:child_process');
const os = require('node:os');
const publishedMedia = path.resolve(__dirname, '..');
const outputDir = path.resolve(process.env.GAMMA_MEDIA_OUTPUT || publishedMedia);
fs.mkdirSync(outputDir, { recursive: true });
const media = fs.mkdtempSync(path.join(os.tmpdir(), 'gamma-film-'));
const durations = JSON.parse(fs.readFileSync(path.join(__dirname, 'times.json'), 'utf8'));
const co = [4,6,6,7,8,8,8,9,6];
const doc = fs.readFileSync(path.join(publishedMedia, 'interactive/gamma-reduction.html'), 'utf8');
const html = doc.split('<!-- graphic-start -->')[1].split('<!-- graphic-end -->')[0];
const pagePath = path.join(media, 'tour-preview.html');
const css=`*{box-sizing:border-box} body{margin:0;background:#f5f7f4;color:#172e3e;font:18px "Segoe UI",sans-serif}
main{width:960px;height:540px;background:#fff;padding:30px 45px;position:relative}
header{display:flex;justify-content:space-between;align-items:center;flex-wrap:wrap;font-size:16px;line-height:20px;color:#405b64;border-bottom:1px solid #cbd8d4;padding-bottom:8px;margin-bottom:17px}
header strong{color:#874019;background:#fff0df;padding:2px 10px;border-left:3px solid #b05f29}
.viz-row{display:flex;align-items:center;gap:13px}.text-muted{color:#4c656b}
h3{margin:0;font-size:26px;font-weight:600;color:#172e3e}
[data-step]{font-size:15px;font-variant-numeric:tabular-nums}
[data-detail]{font-size:18px;line-height:1.5}.controls{display:none!important}
.progress{position:absolute;bottom:0;left:0;height:4px;background:#117c70}
:root{--foreground:#172e3e;--background:#fff;--muted-foreground:#667a7b;--viz-series-1:#117c70;--viz-series-2:#b05f29;--font-size-base:16px}
@media(max-width:500px){main{width:100%;padding:10px}header{font-size:10px}h3{font-size:16px}[data-detail]{font-size:14px}}
`;
fs.writeFileSync(pagePath,'<!doctype html><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><style>'+css+'</style><main><header><strong>Archived MinLA example · O(n⁵⁷) vertices</strong><span>Current proof · O((r + e)⁵) vertices · K = 16m</span></header>'+html+'<div class="progress"></div></main>');
(async()=>{
const browser=await chromium.launch({executablePath:process.env.CHROMIUM_PATH || undefined,headless:true,args:['--disable-background-networking','--disable-component-update']});
try {
const p=await browser.newPage({viewport:{width:960,height:540},deviceScaleFactor:1.5});
const errors=[];p.on('pageerror',e=>errors.push(e.message));
await p.route(/^https?:/, request => request.abort());
await p.goto(pathToFileURL(path.resolve(pagePath)).href);
await p.locator('[data-title]').waitFor();
await p.locator('[data-forward]').evaluate(b=>b.click());
if(await p.locator('[data-title]').innerText()!=='Replace each vertex with four locations')throw Error('Next failed');
await p.locator('[data-back]').evaluate(b=>b.click());
await p.locator('[data-play]').evaluate(b=>b.click()); await p.waitForTimeout(160);
await p.locator('[data-play]').evaluate(b=>b.click());
if(await p.locator('[data-play]').innerText()!=='Play')throw Error('Pause failed');
const snap=async(t,k,file)=>{await p.evaluate(([t,k])=>{window.dispatchEvent(new CustomEvent('gamma-film-frame',{detail:t}));document.querySelector('.progress').style.width=(100*k)+'%'},[t,k]);await p.screenshot({path:path.join(media,file),animations:'disabled'})};
let clips='ffconcat version 1.0\n',f=0,begin=0,tfilm=0;
const entire=durations.reduce((a,b)=>a+b,0);
for(let i=0;i<9;i++){
 const len=durations[i], count=i===0?1:(i===7?9:26);
 for(let j=0;j<count;j++) {
   let u=count===1?0:j/(count-1),v=i===7?u*.82:u*.95;
   let file='frame-'+String(f++).padStart(4,'0')+'.png';
   await snap(begin+co[i]*v,(tfilm+len*u)/entire,file);
   let step=count===1?len:(j===0?len*.12:j===count-1?len*.40:len*.48/(count-2));
   clips+="file '"+file+"'\nduration "+step.toFixed(8)+"\n";
 }
 await snap(begin+co[i]*.96,(tfilm+len)/entire,'stage-'+i+'.png');
 begin+=co[i];tfilm+=len;
}
clips+="file 'stage-8.png'\n";fs.writeFileSync(path.join(media,'movie.ffconcat'),clips);
await p.setViewportSize({width:320,height:590});
for(let i=0,off=0;i<9;off+=co[i++])await snap(off+co[i]*.96,.5,'phone-'+i+'.png');
if(errors.length)throw Error(errors.join('; '));
const output = path.join(outputDir, 'Gamma-reduction-walkthrough.mp4');
const encoded = spawnSync('ffmpeg', [
  '-hide_banner', '-loglevel', 'error', '-y', '-f', 'concat', '-safe', '0',
  '-i', 'movie.ffconcat', '-i', path.join(__dirname,'narration.m4a'),
  '-i', path.join(publishedMedia,'Gamma-reduction-walkthrough.srt'),
  '-map','0:v','-map','1:a','-map','2:s','-t',String((Math.ceil(entire * 12) + 1) / 12),'-vf','fps=24','-c:v','libx264',
  '-metadata','title=Archived MinLA example · O(n⁵⁷) construction',
  '-preset','medium','-crf','20','-pix_fmt','yuv420p','-c:a','copy','-c:s','mov_text',
  '-metadata:s:s:0','language=eng','-movflags','+faststart',output
], {cwd:media,stdio:'inherit'});
if (encoded.error) throw encoded.error;
if (encoded.status !== 0) throw Error('FFmpeg exited with ' + encoded.status);
console.log('Rendered ' + f + ' source frames to ' + output);
}finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1}).finally(()=>fs.rmSync(media,{recursive:true,force:true}));
