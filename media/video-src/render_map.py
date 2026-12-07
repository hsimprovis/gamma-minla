"""Render the graph-class inclusion film. All coordinates use a 1920×1080 canvas."""
from functools import lru_cache
from math import atan2, cos, pi, sin
from pathlib import Path
import os
import subprocess
import sys
from tempfile import TemporaryDirectory

from PIL import Image, ImageDraw, ImageFont


HERE = Path(__file__).resolve().parent
OUT = Path(os.environ.get("GAMMA_MEDIA_OUTPUT", HERE.parent)).resolve()
WIDTH, HEIGHT = 1920, 1080
FPS, SECONDS = 25, 27
PAPER = "#F8F6F0"
INK = "#1B3042"
QUIET = "#425967"
TEAL = "#126A66"
ORANGE = "#A74828"
GREEN = "#246346"
RULE = "#B6C0BC"



@lru_cache(maxsize=None)
def font(family, size):
    names = {
        "ui": ("segoeui.ttf", "DejaVuSans.ttf"),
        "bold": ("segoeuib.ttf", "DejaVuSans-Bold.ttf"),
        "serif": ("cambria.ttc", "DejaVuSerif.ttf"),
        "math": ("cambria.ttc", "DejaVuSerif.ttf"),
        "italic": ("cambriai.ttf", "DejaVuSerif-Italic.ttf"),
    }
    for name in names[family]:
        try:
            return ImageFont.truetype(name, size)
        except OSError:
            continue
    raise RuntimeError(f"Install Segoe UI and Cambria, or DejaVu fonts, for {family!r}")



def text(d, x, y, words, size, face="ui", color=INK, anchor="lt"):
    d.text((x,y), words, font=font(face,size), fill=color, anchor=anchor)


def box(d, xy, color, fill, radius=16, width=3):
    d.rounded_rectangle(xy, radius=radius, fill=fill, outline=color, width=width)


def pill(d, right, y, words, color):
    face = font("bold", 28)
    width = round(d.textlength(words, font=face))+42
    d.rounded_rectangle((right-width,y,right,y+46), radius=12, fill=color)
    d.text((right-width/2,y+22), words, font=face, fill="#FFFFFF", anchor="mm")


def progress(t, start, duration):
    x = min(1, max(0, (t-start)/duration))
    return round(x*x*(3-2*x), 3)


def state(t):
    # Each settled state is held long enough to read. The last frame holds for 7 s.
    return (progress(t,0.1,.85), progress(t,2.5,1), progress(t,5.7,1),
            progress(t,9.2,1), progress(t,14.0,1), progress(t,18.8,1),
            progress(t,.2,.70), progress(t,.55,.80), progress(t,2.75,1.1),
            progress(t,6.1,.9), progress(t,9.75,.65))


def compose(base, layer, opacity):
    if opacity >= 1:
        base.paste(layer,(0,0),layer)
    elif opacity > 0:
        alpha = layer.getchannel("A").point(lambda v: round(v*opacity))
        base.paste(layer,(0,0),alpha)


@lru_cache(maxsize=1)
def background():
    scene = Image.new("RGB", (WIDTH,HEIGHT), PAPER)
    d = ImageDraw.Draw(scene)
    text(d,78,56,"Minimum linear arrangement by graph class",65,"serif")
    text(d,81,143,"Can an order put every tail before its head and keep the sum of arc lengths at most C?",35,color=QUIET)
    d.line((80,211,1840,211),fill=RULE,width=2)
    d.line((1213,246,1213,939),fill=RULE,width=2)
    d.line((80,970,1840,970),fill=RULE,width=2)
    text(d,80,996,"Arc length is position(head) − position(tail).     Height counts vertices on a longest directed path.",28,color=QUIET)
    return scene


LAYERS = [
    (80,243,1164,941,"#8399A6","#E7EDF0", "Directed acyclic graphs"),
    (118,323,1136,918,"#5C7988","#DCE7EA", "Transitive orientations"),
    (156,407,1108,894,TEAL,"#DFEFEA", "Γ-oriented graphs"),
    (194,500,1080,870,ORANGE,"#F9E9DD", "Height ≤ 3"),
    (232,686,1051,840,GREEN,"#E0EFE2", "Height ≤ 2"),
]


def draw_band(scene, idx, p):
    if not p:
        return
    x,y,x2,y2,color,fill,title = LAYERS[idx]
    bottom = round(y+68+(y2-y-68)*p)
    layer = Image.new("RGBA", scene.size)
    d = ImageDraw.Draw(layer)
    box(d,(x,y,x2,bottom),color,fill,width=3 if idx<3 else 4)
    # Text rises six pixels as the enclosing boundary opens.
    dy = round(6*(1-p))
    title_color = color if idx >= 2 else INK
    text(d,x+29,y+18+dy,title,42,"bold",title_color)
    if idx == 2:
        text(d,x+433,y+26+dy,"=  interval orders",31,color=TEAL)
    if idx == 3 and p > .45:
        pill(d,x2-26,y+18,"NP-complete",ORANGE)
        text(d,x+30,y+80,"Three-partite Γ-oriented graphs",32,color=INK)
        text(d,x+31,y+127,"Hard already at height exactly 3  ·  Lean-checked reduction",26,color=ORANGE)
    if idx == 4 and p > .45:
        pill(d,x2-25,y+18,"Polynomial time",GREEN)
        text(d,x+29,y+76,"Bipartite Γ-oriented graphs",31,color=INK)
        text(d,x+30,y+117,"Rafayelyan (2009)  ·  Sargsyan (2014)",24,color=GREEN)
    compose(scene,layer,min(1,p*2.3))


def arrow(d, path, p, color, width=5):
    if p <= 0:
        return
    i = max(1, min(len(path)-1,round((len(path)-1)*p)))
    d.line(path[:i+1],fill=color,width=width,joint="curve")
    x,y=path[i]
    ox,oy = path[max(0,i-2)]
    theta=atan2(y-oy,x-ox)
    head=width*4
    d.polygon([(x,y),(x-head*cos(theta-.45),y-head*sin(theta-.45)),
               (x-head*cos(theta+.45),y-head*sin(theta+.45))],fill=color)


def segment(a,b):
    return [(a[0]+(b[0]-a[0])*i/100,a[1]+(b[1]-a[1])*i/100) for i in range(101)]


def cubic(a,b,c,z):
    out=[]
    for i in range(151):
        u=i/150
        out.append(tuple((1-u)**3*a[k]+3*(1-u)**2*u*b[k]+
                         3*(1-u)*u*u*c[k]+u**3*z[k] for k in (0,1)))
    return out


@lru_cache(maxsize=None)
def diagram(p, q):
    # Local supersampling smooths the curved transitive arc and circle outlines.
    scale=2
    image=Image.new("RGBA",(595*scale,200*scale))
    d=ImageDraw.Draw(image)
    def draw_arrow(points, fraction, color):
        arrow(d,[(x*scale,y*scale) for x,y in points],fraction,color,width=5*scale)
    xs=(69,292,515)
    y,r=140,33
    draw_arrow(segment((xs[0]+r+7,y),(xs[1]-r-8,y)),min(1,p*1.6),INK)
    draw_arrow(segment((xs[1]+r+7,y),(xs[2]-r-8,y)),max(0,min(1,p*1.6-.6)),INK)
    draw_arrow(cubic((82,101),(164,-4),(420,-4),(502,101)),q,TEAL)
    for x,name in zip(xs,"uvw"):
        d.ellipse(((x-r)*scale,(y-r)*scale,(x+r)*scale,(y+r)*scale),
                  fill="#FFFDF7",outline=INK,width=3*scale)
        d.text((x*scale,(y-1)*scale),name,font=font("italic",42*scale),fill=INK,anchor="mm")
    return image.resize((595,200),Image.Resampling.LANCZOS)


def right_column(scene, s):
    p, arrows, closure, sets, height = s[6:]
    layer=Image.new("RGBA",scene.size)
    d=ImageDraw.Draw(layer)
    title = "A three-vertex chain" if closure >= .95 else "A directed path"
    text(d,1262,256,title,42,"serif")
    diagram_image=diagram(arrows,closure)
    layer.alpha_composite(diagram_image,(1244,316))
    compose(scene,layer,p)
    # The explanatory caption changes only when its feature is visible.
    d=ImageDraw.Draw(scene)
    if sets==0:
        if closure>0:
            text(d,1261,543,"Transitivity adds the arc u → w.",32,color=TEAL)
        elif arrows>.6:
            text(d,1261,543,"The path runs from u to v to w.",31,color=QUIET)
    if sets>0:
        caption=Image.new("RGBA",scene.size); cd=ImageDraw.Draw(caption)
        text(cd,1261,531,"The successor sets are nested",31,color=QUIET)
        text(cd,1260,584,"∅   ⊂   {w}   ⊂   {v, w}",43,"math",TEAL)
        compose(scene,caption,sets)
    if height>0:
        h=Image.new("RGBA",scene.size); hd=ImageDraw.Draw(h)
        text(hd,1262,644,"Longest path  u → v → w",29,"bold",ORANGE)
        compose(scene,h,height)
    note=s[5]
    if note>0:
        layer=Image.new("RGBA",scene.size); d=ImageDraw.Draw(layer)
        d.line((1262,724,1840,724),fill=RULE,width=2)
        text(d,1260,752,"Transitive bipartite graphs",35,"bold")
        text(d,1262,809,"NP-complete in general.",31,color=INK)
        text(d,1262,856,"Their Γ-oriented members have height ≤ 2.",28,color=QUIET)
        text(d,1262,910,"Sargsyan & Markosyan (2012)",25,color=QUIET)
        compose(scene,layer,note)


def render(s):
    scene=background().copy()
    for i in range(5):
        draw_band(scene,i,s[i])
    right_column(scene,s)
    return scene


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    if "--poster" in sys.argv:
        render(state(26)).save(OUT/"family-map-poster.png")
        return
    with TemporaryDirectory() as tmp:
        write_movie(Path(tmp))


def write_movie(frames_dir):
    previous=None
    entries=[]
    for idx in range(FPS*SECONDS):
        key=state(idx/FPS)
        if key==previous:
            entries[-1][1]+=1
            continue
        filename=f"frame-{len(entries):03}.png"
        render(key).save(frames_dir/filename,compress_level=2)
        entries.append([filename,1])
        previous=key
    manifest=frames_dir/"clips.txt"
    content="ffconcat version 1.0\n"
    for fname,frames in entries:
        content+=f"file '{fname}'\nduration {frames/FPS:.2f}\n"
    content+=f"file '{entries[-1][0]}'\n"
    manifest.write_text(content,encoding="ascii")
    movie=OUT/"Gamma-MinLA-family-map.mp4"
    subprocess.run(["ffmpeg","-hide_banner","-loglevel","error","-y","-f","concat",
                    "-safe","0","-i",manifest.name,"-t",str(SECONDS),"-vf",f"fps={FPS}",
                    "-c:v","libx264","-preset","medium","-crf","17","-pix_fmt","yuv420p",
                    "-movflags","+faststart","-an",str(movie)], cwd=frames_dir, check=True)
    print(f"{len(entries)} rendered states, {FPS*SECONDS} frames; {movie}")


if __name__=="__main__":
    main()
