"""After lake build, ask Lean for the axioms of every public named theorem."""
from pathlib import Path
import re
import subprocess
import tempfile

src = Path(__file__).resolve().parents[1]
if not __debug__:
    raise SystemExit("Run without -O so that every audit assertion is active.")
queries = []
for path in sorted(src.glob('*.lean')):
    ns = []
    source = path.read_text(encoding='utf-8-sig')
    forbidden = r"\b(?:sorry|admit|native_decide|sorryAx|unsafe|axiom)\b|debug\.skipKernelTC"
    assert not re.search(forbidden, source), f"Unexpected declaration or proof escape in {path.name}"
    for line in source.splitlines():
        if line.startswith('namespace '):
            ns.append(line.split()[1])
        elif line.startswith('end '):
            assert ns.pop() == line.split()[1]
        match = re.match(r"^(?:@\[.*?\]\s+)?theorem\s+(\S+)", line)
        if match:
            queries.append('.'.join(ns + [match[1]]))
    assert not ns
assert 'Gamma.gamma_iff_interval' in queries
assert 'Gamma.permutation_2143' in queries
assert 'Gamma.twoSourceConjecture_false' in queries
assert 'Gamma.Reduction.Size.polynomial_bound' in queries
assert 'Gamma.Reduction.correct' in queries
assert 'Gamma.Reduction.arrangement_bounds' in queries
assert 'Gamma.Reduction.point_equivalence' in queries
assert 'Gamma.MemberRAM.verifier_correct' in queries
assert 'Gamma.MemberRAM.polynomial_steps' in queries
assert 'Gamma.Reduction.Runtime.reduction_operations' in queries
assert 'Gamma.Reduction.Runtime.threshold_value' in queries
scheduled = ['Gamma.Margins.margins', 'Gamma.Transfer.cut_inequality', 'Gamma.Transfer.cut_sum',
             'Gamma.Transfer.exceptional_le_excess', 'Gamma.Transfer.every_cut', 'Gamma.Transfer.exists_good_cut',
             'Gamma.Dim.upper', 'Gamma.Dim.lower', 'Gamma.Dim.interval',
             'Gamma.Dim.completeEnds', 'Gamma.Dim.profile', 'Gamma.Dim.Profile.reverse',
             'Gamma.Schedule.weighted_correct', 'Gamma.Schedule.unweighted_correct',
             'Gamma.Schedule.load_bounds', 'Gamma.Schedule.bound_small',
             'Gamma.Schedule.objective_reverse', 'Gamma.Schedule.yes_iff_idle',
             'Gamma.Schedule.both', 'Gamma.Schedule.both_timed']
scheduled += ['Gamma.Reduction.Layout.physical_lower_cut'] + [
    'Gamma.Reduction.Small.' + name for name in (
        'belowBad', 'cheap', 'havePins', 'fiber_bound', 'capacity', 'Geo.edgeExact', 'gap', 'point_bounds', 'arrange',
        'transfer_bounds', 'midpoint_test', 'correct',
        'polynomial_bound', 'reduction_family', 'midpoint_formula',
        'restricted', 'both', 'both_timed')]
scheduled += [
    'Gamma.Dim.linearFamily_fold', 'Gamma.Dim.linearUpper',
    'Gamma.Schedule.compress_real', 'Gamma.Schedule.yes_iff_real',
    'Gamma.Reduction.Small.both_real',
    'Gamma.Schedule.same_order_identity', 'Gamma.Schedule.same_order_real',
    'Gamma.Reduction.Small.same_order',
    'Gamma.Reduction.Machine.steps_eval_iff',
    'Gamma.Reduction.Machine.wire_steps_eval_iff',
    'Gamma.Reduction.Machine.Model.run_eq',
    'Gamma.Reduction.Machine.input_unique',
    'Gamma.Reduction.Machine.output_unique',
    'Gamma.Reduction.Machine.halt_iff',
    'Gamma.Reduction.Machine.polynomial_time',
    'Gamma.Reduction.Spaced.correct', 'Gamma.Reduction.Spaced.sparse',
    'Gamma.Reduction.Spaced.separated', 'Gamma.Reduction.Spaced.sparse_bound',
    'Gamma.Reduction.Spaced.size_exact', 'Gamma.Reduction.Spaced.size_sensitive', 'Gamma.Reduction.Spaced.size_lower',
    'Gamma.Reduction.Spaced.dense_bound', 'Gamma.Reduction.Machine.Model.prepare_eq',
    'Gamma.Reduction.Machine.full_eq', 'Gamma.Reduction.Layout.pinned_lower',
    'Gamma.Reduction.Layout.pinned_upper', 'Gamma.Reduction.Binary.verified_reduction']
scheduled += ['Cap.verified', 'Cap.Machine.assemble', 'Cap.Layout.Source.certified',
              'Cap.Windows.yes_real_iff', 'Cap.Machine.Table.bounded', 'Cap.cap_choice']
assert set(scheduled) <= set(queries)
assert len(queries) == len(set(queries))

with tempfile.TemporaryDirectory(dir=src) as folder:
    path = Path(folder) / 'Audit.lean'
    path.write_text('import Research\n' + ''.join(
        f'#print axioms {q}\n' for q in queries), encoding='utf-8')
    p = subprocess.run(['lake', 'env', 'lean', str(path)], cwd=src,
                       capture_output=True, text=True, encoding='utf-8')
    if p.returncode:
        raise SystemExit(p.stdout + p.stderr)
results = re.findall(r"^'(.+?)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
                     p.stdout, flags=re.MULTILINE)
actual = sorted(x for x, _ in results)
assert actual == sorted(queries), ("Missing", set(queries) - set(actual),
                                   "Unexpected", set(actual) - set(queries))
axioms = {w.strip() for _,ws in results for w in ws.split(',') if w.strip()}
if axioms - {'propext', 'Classical.choice', 'Quot.sound'}:
    raise SystemExit(f'Unexpected axioms: {axioms}')
print(f'Checked dependencies of {len(results)} public named theorems.')
print('Axioms used across these theorems: ' + ', '.join(sorted(axioms)))
print("Gamma.Reduction.correct: " + dict(results)['Gamma.Reduction.correct'])
for theorem in scheduled:
    print(theorem + ": " + dict(results)[theorem])
