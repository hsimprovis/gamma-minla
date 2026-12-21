# Worked examples

Start with **[One edge, two targets](quintic.md)** for the current quintic construction with K = 16m.

## Archived path and cycle examples

All counts, witnesses and scripts below reproduce the original [graph-only construction](../papers/README.md#historical-archive).

The three input graphs below all have the independent set `{0,2}`. With target size k = 2, their full reduced graphs each admit an orientation-respecting arrangement within the recorded length bound. [Exact compressed instances](Gamma-path-cycle-instances.json)

| Input on consecutively numbered vertices | Sources | Sinks | Middle-vertex types |
| --- | ---: | ---: | ---: |
| Three-vertex path (P₃) | 1,280,002 | 1,280,002 | 18 |
| Four-vertex path (P₄) | 3,750,002 | 3,750,002 | 24 |
| Four-cycle (C₄) | 3,750,002 | 3,750,002 | 25 |

Each middle block specifies a pair `(q,j)` and an exact multiplicity. Each of its copies receives arcs from sources 1 through `q` and sends arcs to sinks 1 through `j`. Every source points to every sink. These rules specify the full graph. Large multiplicities, total counts and thresholds are decimal strings. The [standalone four-cycle JSON](Four-cycle-reduced-graph.json) contains the same four-cycle blocks in the original export format.

## Reproduce the data

From the repository root, run the following command with Python 3.10 or newer. It recomputes both JSON files in memory and compares their contents to the checked-in data.

```sh
python examples/generate_instances.py --check
```

Running the script without `--check` writes both JSON files beside the script. After building the [three-partite Lean project](../lean/three-partite/), add `--lean` to compare each edge list, all 67 middle blocks, the vertex and arc counts, and the thresholds with the executable Lean definition. This check also proves the independent-set witness and applies the decision equivalence for all three inputs.

## Inspect the Lean examples

From `lean/three-partite`, after `lake build`, run

```sh
lake env lean ../../examples/lean/PathExamples.lean
lake env lean ../../examples/lean/CycleExample.lean
lake env lean ../../examples/lean/TableVerification.lean
lake env lean ../../examples/lean/FourCycleAdaptation.lean
```

- [PathExamples](lean/PathExamples.lean) checks both path reductions and the nested out-neighborhoods of the small alternating orientation of P₄.
- [CycleExample](lean/CycleExample.lean) verifies the YES instance at k = 2, the NO instance at k = 3, a directed path on three vertices, and the induced square in the source–sink part of the output.
- [TableVerification](lean/TableVerification.lean) checks all 25 four-cycle middle blocks and the exact output size, arc count and threshold against fixed values.
- [FourCycleAdaptation](lean/FourCycleAdaptation.lean) examines a direct four-vertex construction. It checks the square's undirected costs, its diamond completion, and the collision between two input graphs under a prefix encoding. These results concern the displayed finite instances.

## Independent finite checks

The [Python checker](finite_checks.py) enumerates small geometric labelings, arrangements and copy assignments. Run each mode from the repository root.

```sh
python examples/finite_checks.py points
python examples/finite_checks.py layouts
python examples/finite_checks.py copies
```
