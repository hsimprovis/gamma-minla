import MembershipMachine
import CountingActual
import LayoutSum

namespace Gamma.MemberRAM
open Gamma.Transfer

def graph (g : Matrix n) : Graph n := fun i j => (g.get i).get j
def encode (g : Graph n) : Matrix n := Vector.ofFn fun i => Vector.ofFn (g i)

private theorem get_vec (f : Fin n → α) (i : Fin n) : (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = _
  simp

theorem decode_encode (g : Graph n) : graph (encode g) = g := by
  funext a b
  simp [graph,encode,get_vec]

private abbrev X (g : Matrix n) (c : Cert n) (b : Nat) (e : E k) (env : Fin k → Fin n) :=
  (e.run g b c env).1

private theorem all_true (g : Matrix n) (b : Nat) (c : Cert n) (e : E (k+1)) (env : Fin k → Fin n) :
    X g c b (.all e) env = 1 ↔ ∀ i, X g c b e (Fin.cases i env) = 1 := by
  simp [X,E.run,loopResult, List.all_map,List.all_eq_true,Function.comp_def]

private theorem as_sum (g : Matrix n) (b : Nat) (c : Cert n) (e : E (k+1)) (env : Fin k → Fin n) :
    X g c b (.sum e) env = total (fun i => X g c b e (Fin.cases i env)) (List.finRange n) := by
  simp only [X,E.run,loopResult, Bool.false_eq_true,if_false,List.map_map]
  induction (List.finRange n) <;> simp_all [total]

private theorem yesAnd (g : Matrix n) (b : Nat) (c : Cert n) (a d : E k) (env : Fin k → Fin n) :
    X g c b (.bin .and a d) env = 1 ↔ X g c b a env = 1 ∧ X g c b d env = 1 := by
  simp [X,E.run,Op.val]

private theorem yesOr (g : Matrix n) (b : Nat) (c : Cert n) (a d : E k) (env : Fin k → Fin n) :
    X g c b (.bin .or a d) env = 1 ↔ X g c b a env = 1 ∨ X g c b d env = 1 := by
  change (if _ then 1 else 0) = 1 ↔ _
  split <;> simp_all

private theorem yesImp (g : Matrix n) (b : Nat) (c : Cert n) (a d : E k) (env : Fin k → Fin n) :
    X g c b (.bin .imp a d) env = 1 ↔ (X g c b a env = 1 → X g c b d env = 1) := by
  simp [X,E.run,Op.val]

private theorem yesLe (g : Matrix n) (b : Nat) (c : Cert n) (a d : E k) (env : Fin k → Fin n) :
    X g c b (.bin .le a d) env = 1 ↔ X g c b a env ≤ X g c b d env := by
  simp [X,E.run,Op.val]

def inverseOk (c : Cert n) := ∀ i, c.rank.get (c.atPos.get i) = i ∧ c.atPos.get (c.rank.get i) = i
def forwardOk (g : Graph n) (c : Cert n) :=
  ∀ i j, Arc g i j → c.rank.get i < c.rank.get j
def measured (g : Graph n) (c : Cert n) := total (fun i => total (fun j =>
  if g i j then (c.rank.get j).val - (c.rank.get i).val else 0) (List.finRange n)) (List.finRange n)

private theorem semantic (g : Matrix n) (b : Nat) (c : Cert n) :
    (verifier.run g b c Fin.elim0).1 = 1 ↔
    (inverseOk c ∧ forwardOk (graph g) c ∧ measured (graph g) c ≤ b) ∧
    IsGamma (graph g) ∧ HeightLE3 (graph g) := by
  change X g c b verifier _ = 1 ↔ _
  simp only [verifier,limit,loopless,nesting,height,forward,inverse,length,yesAnd,yesOr,
    yesLe,yesImp,all_true,as_sum]
  simp only [X,E.run,Op.val,V.value,z,o,t,th,Fin.cases_zero,Fin.cases_succ]
  simp [graph,IsGamma,SubsetOut,HeightLE3,Arc,measured,
    inverseOk,forwardOk,Fin.ext_iff,and_assoc]
  intros
  rfl

private def readOrder (c : Cert n) : Order n := List.ofFn (c.atPos.get)

private theorem readFacts (c : Cert n) (hc : inverseOk c) :
    (readOrder c).Perm (List.finRange n) ∧ ∀ i, pos (readOrder c) i = (c.rank.get i).val := by
  have len : (readOrder c).length = n := by simp [readOrder]
  have nd : (readOrder c).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij eq
    simp only [readOrder,List.getElem_ofFn] at eq
    have hinj {a b : Fin n} (he : c.atPos.get a = c.atPos.get b) : a=b := by
      rw [← (hc a).1, ← (hc b).1, he]
    have hh := congrArg Fin.val (hinj eq)
    change i = j at hh
    omega
  constructor
  · apply List.perm_iff_count.mpr
    intro i
    have hi : i ∈ readOrder c := List.mem_ofFn.mpr ⟨c.rank.get i,(hc i).2⟩
    simp [nd.count,(nodup_vertices n).count,hi]
  · intro i
    have hi : (c.rank.get i).val < (readOrder c).length := by rw [len]; exact (c.rank.get i).isLt
    have eq := Reduction.Layout.idx_get (readOrder c) nd _ hi
    simpa [readOrder, (hc i).2] using eq

private theorem buildCert {g : Graph n} {p : Order n} (hp : Feasible g p) :
    ∃ c : Cert n, inverseOk c ∧ ∀ i, (c.rank.get i).val = pos p i := by
  have len := hp.1.length_eq
  simp only [List.length_finRange] at len
  have nd := hp.1.nodup_iff.mpr (nodup_vertices n)
  have hm (i : Fin n) : i ∈ p := hp.1.mem_iff.mpr (mem_vertices i)
  let a (i : Fin n) := p[i.val]'(by rw [len]; exact i.isLt)
  let r (i : Fin n) : Fin n := ⟨pos p i, by
    have := List.idxOf_lt_length_of_mem (hm i)
    unfold pos
    omega⟩
  refine ⟨⟨Vector.ofFn a,Vector.ofFn r⟩,?_,?_⟩
  · intro i
    simp only [get_vec]
    constructor
    · apply Fin.ext
      exact Reduction.Layout.idx_get p nd _ _
    · have ht := Reduction.Layout.idx_get p nd (r i).val (by rw [len]; exact (r i).isLt)
      exact Reduction.Layout.pos_injective (List.getElem_mem _) (hm i) ht
  · intro i
    simp [get_vec,r]

private theorem measure_eq {g : Graph n} {p : Order n} {c : Cert n}
    (h : ∀ i, (c.rank.get i).val = pos p i) : measured g c = cost g p := by
  rw [Reduction.Layout.cost_matrix]
  simp [measured,h]
  rfl

theorem verifier_correct (g : Graph n) (b : Nat) :
    (∃ c : Cert n, (verifier.run (encode g) b c Fin.elim0).1 = 1) ↔
    (IsGamma g ∧ HeightLE3 g) ∧ ∃ p, Feasible g p ∧ cost g p ≤ b := by
  constructor
  · rintro ⟨c,hc⟩
    have h := (semantic (encode g) b c).mp hc
    rw [decode_encode] at h
    obtain ⟨⟨inv,fw,lim⟩,cls⟩ := h
    obtain ⟨pp,eq⟩ := readFacts c inv
    refine ⟨cls,readOrder c, ⟨pp,?_⟩,?_⟩
    · intro u v huv
      rw [eq,eq]
      exact fw u v huv
    · rwa [← measure_eq (fun i => (eq i).symm)]
  · rintro ⟨cls,p,hp,hb⟩
    obtain ⟨c,inv,eq⟩ := buildCert hp
    refine ⟨c,(semantic (encode g) b c).mpr ?_⟩
    rw [decode_encode,measure_eq eq]
    refine ⟨⟨inv,?_,hb⟩,cls⟩
    intro i j hij
    change (c.rank.get i).val < (c.rank.get j).val
    rw [eq,eq]
    exact hp.2 i j hij

#print axioms verifier_correct
#print axioms polynomial_steps
end Gamma.MemberRAM
