# Graph drawings and animations

## Explore the history of MinLA

The [animated timeline](MinLA-history.gif) updates the year as each result appears and keeps the status of the [three questions](../README.md#three-questions-answered-in-this-repository) in view. Download the [interactive timeline](interactive/minla-history.html) and open it offline to step through the diagrams at your own pace. The [graph-family index](MinLA-history.md) links each result to its source.

## Explore the reduction

Download the repository or an individual HTML file, then open the HTML in a browser. The three drawings work offline and contain their own data.

| Drawing | What to try |
| --- | --- |
| [Three-vertex path walkthrough](interactive/gamma-reduction.html) | Step through the reduction, choose a core pattern and read the recovered vertices. |
| [Four-cycle and its reduced graph](interactive/four-cycle-gamma.html) | Follow each input edge to its edge-middle, view all groups, then locate an undirected four-cycle among the output sources and sinks. All output arcs point forward. |
| [Middle vertices and recovered independent sets](interactive/middle-vertex-decoder.html) | Compare the path arrangement and the two cycle arrangements. Select a middle group to see its incoming and outgoing arcs, multiplicity and position. |

To recompute the three compressed arrangements and compare every value with the decoder, run `python media/interactive/check_witnesses.py`. Append `--check-lean` after building [the Lean project](../lean/three-partite/) to also compare the sizes, thresholds, neighborhoods, copy counts and middle assignments with Lean. The `--update` option writes the recomputed data into the HTML.

## Watch

| Film | Additional material |
| --- | --- |
| [From the path to the arrangement and back](Gamma-reduction-walkthrough.mp4) | Narrated walkthrough with English captions (3 min 19 s). [Captions](Gamma-reduction-walkthrough.srt) |
| [Graph families for directed MinLA](Gamma-MinLA-family-map.mp4) | Silent 27-second animation. [Final frame](family-map-poster.png) · [Family map with references](../papers/MinLA-graph-family-map.pdf) |

The [vector drawings](diagrams/) and [six illustrated sheets](figures/) accompany the [annotated PDF](../papers/MinLA-2012-annotated-excerpts.pdf). Pages 1–3 reproduce cropped excerpts from Sargsyan and Markosyan (2012) under [CC BY-NC 4.0](https://creativecommons.org/licenses/by-nc/4.0/). [Attribution and changes](../papers/README.md#attribution-for-the-2012-excerpts)

## Rebuild the media

To regenerate the history animation, run `python media/video-src/render_history.py` from the repository root with Python 3.10 or later and Pillow 10 or later. The renderer uses Cambria and Segoe UI on Windows or DejaVu fonts.

From the repository root, run `python media/diagrams/gamma_figures.py` for the eight SVG drawings. The script uses the Python standard library.

Run `python media/video-src/render_map.py` for the map film, or append `--poster` for its still frame. This renderer uses Pillow, FFmpeg, and either Segoe UI/Cambria or DejaVu fonts. Matching the published frames requires Segoe UI/Cambria.

Run `node media/video-src/render_walkthrough.cjs` for the path film. The renderer uses Node.js, Playwright with Chromium, FFmpeg, the interactive path drawing, the timed scene lengths and the supplied English narration and captions. To use another installed Chromium browser, set `CHROMIUM_PATH` to its executable. The script saves intermediate images in a temporary directory and writes the completed MP4 under `media/`.

Both film renderers accept an optional `GAMMA_MEDIA_OUTPUT` directory for the rendered files.
