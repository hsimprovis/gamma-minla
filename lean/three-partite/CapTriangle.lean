import CapLayoutBounds

/-! Append a disjoint triangle at the right end of an arbitrary simple
two-page input. Its three edges fit on one page. Its vertices increase
the maximum independent set size by exactly one, even on empty inputs. -/
namespace Cap.Layout

structure TwoPage (n e : Nat) where
  u : Fin e → Fin n
  v : Fin e → Fin n
  page : Fin e → Bool
  forward : ∀ f, u f < v f
  simple : ∀ f g, u f = u g → v f = v g → f = g
  pages : ∀ f g, u f < u g → u g < v f → v f < v g → page f ≠ page g

namespace TwoPage
variable {n e R : Nat} (P : TwoPage n e)

def HasIS (k : Nat) : Prop :=
  ∃ s : List (Fin n), s.Nodup ∧ (∀ f, ¬(P.u f ∈ s ∧ P.v f ∈ s)) ∧ k ≤ s.length

private def old (v : Fin n) : Fin (n+3) := ⟨v.val,by omega⟩
private def a (n : Nat) : Fin (n+3) := ⟨n,by omega⟩
private def b (n : Nat) : Fin (n+3) := ⟨n+1,by omega⟩
private def c (n : Nat) : Fin (n+3) := ⟨n+2,by omega⟩

private def src (f : Fin (e+3)) : Fin (n+3) :=
  if h : f.val < e then old (P.u ⟨_,h⟩) else if f.val = e+1 then b n else a n
private def dst (f : Fin (e+3)) : Fin (n+3) :=
  if h : f.val < e then old (P.v ⟨_,h⟩) else if f.val = e then b n else c n
private def side (f : Fin (e+3)) : Bool :=
  if h : f.val < e then P.page ⟨_,h⟩ else false

private theorem direction (f : Fin (e+3)) : P.src f < P.dst f := by
  by_cases h : f.val < e
  · simp only [src,dst,dif_pos h]; exact P.forward _
  simp only [src,dst,dif_neg h, a,b,c]
  split <;> split <;> simp only [Fin.lt_iff_val_lt_val] <;> omega

private theorem no_parallel (f g : Fin (e+3)) (x : P.src f = P.src g)
    (y : P.dst f = P.dst g) : f = g := by
  by_cases hf : f.val < e <;> by_cases hg : g.val < e <;>
    simp only [src,dst,hf,hg,↓reduceDIte,old,a,b,c] at x y
  · simp only [Fin.ext_iff] at x y
    have := P.simple ⟨f.val,hf⟩ ⟨g.val,hg⟩ (Fin.ext x) (Fin.ext y)
    have val : f.val = g.val := congrArg (fun i : Fin e => i.val) this
    exact Fin.ext val
  all_goals repeat' first | split at x | split at y
  all_goals simp only [Fin.ext_iff] at x y; omega

private theorem pages_ok (f g : Fin (e+3)) (x : P.src f < P.src g)
    (y : P.src g < P.dst f) (z : P.dst f < P.dst g) : P.side f ≠ P.side g := by
  by_cases hf : f.val < e <;> by_cases hg : g.val < e <;>
    simp only [src,dst,side,hf,hg,↓reduceDIte,old,a,b,c] at x y z ⊢
  · exact P.pages _ _ x y z
  all_goals repeat' first | split at x | split at y | split at z
  all_goals simp only [Fin.lt_iff_val_lt_val] at x y z; omega

def attach (hR : 3 ≤ R) : Source (n+3) (e+3) R where
  u := P.src
  v := P.dst
  page := P.side
  forward := P.direction
  simple := P.no_parallel
  pages := P.pages_ok
  wide := hR
  triangle := by
    refine ⟨a e,b e,c e,?_⟩
    simp [src,dst,a,b,c, show ¬ e+1 < e by omega, show ¬ e+2 < e by omega]

theorem attach_u (hR : 3 ≤ R) (i : Fin (e+3)) :
    ((P.attach hR).u i).val =
      if h : i.val < e then (P.u ⟨i.val,h⟩).val else if i.val = e+1 then n+1 else n := by
  simp only [attach,src]
  split <;> first | rfl | split <;> rfl

theorem attach_v (hR : 3 ≤ R) (i : Fin (e+3)) :
    ((P.attach hR).v i).val =
      if h : i.val < e then (P.v ⟨i.val,h⟩).val else if i.val = e then n+1 else n+2 := by
  simp only [attach,dst]
  split <;> first | rfl | split <;> rfl

private theorem old_inj {x y : Fin n} : old x = old y ↔ x = y := by
  simp only [old, Fin.ext_iff]

private theorem old_mem (s : List (Fin n)) (x : Fin n) :
    old x ∈ a n :: s.map old ↔ x ∈ s := by
  have h : old x ≠ a n := by simp only [old, a, ne_eq, Fin.ext_iff]; omega
  simp [h, old_inj]

private theorem no_new (s : List (Fin n)) (x : Fin (n+3)) (h : n ≤ x.val) :
    x ∉ s.map old := by
  intro hx
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
  change n ≤ y.val at h; omega

private theorem nodup_old {s : List (Fin n)} (hd : s.Nodup) : (s.map old).Nodup := by
  induction s with
  | nil => simp
  | cons x s ih =>
    obtain ⟨hx,hs⟩ := List.nodup_cons.mp hd
    simp [old_inj, hx, ih hs]

private def trim : List (Fin (n+3)) → List (Fin n)
  | [] => []
  | x :: xs => if h : x.val < n then ⟨x.val,h⟩ :: trim xs else trim xs

private theorem trim_mem (s : List (Fin (n+3))) (x : Fin n) :
    x ∈ trim s ↔ old x ∈ s := by
  induction s with
  | nil => simp [trim]
  | cons y s ih =>
    rw [trim]
    split
    · simp only [List.mem_cons,ih,old,Fin.ext_iff]
    · have ne : old x ≠ y := by simp only [old,ne_eq,Fin.ext_iff]; omega
      simp only [List.mem_cons,ih,ne,false_or]

private theorem trim_nodup {s : List (Fin (n+3))} (h : s.Nodup) : (trim s).Nodup := by
  induction s with
  | nil => simp [trim]
  | cons x s ih =>
    obtain ⟨hx,hs⟩ := List.nodup_cons.mp h
    rw [trim]
    split
    · rw [List.nodup_cons, trim_mem]
      exact ⟨hx,ih hs⟩
    · exact ih hs

private theorem trim_size {s : List (Fin (n+3))} (hd : s.Nodup)
    (one : ∀ x ∈ s, ∀ y ∈ s, n ≤ x.val → n ≤ y.val → x = y) :
    s.length ≤ (trim s).length + (if ∃ x ∈ s, n ≤ x.val then 1 else 0) := by
  induction s with
  | nil => simp
  | cons x s ih =>
    obtain ⟨hx,hs⟩ := List.nodup_cons.mp hd
    have h := ih hs fun y hy z hz =>
      one y (List.mem_cons_of_mem _ hy) z (List.mem_cons_of_mem _ hz)
    rw [trim, List.length_cons]
    split
    next hlt =>
      have eq : (∃ y ∈ x :: s, n ≤ y.val) ↔ ∃ y ∈ s, n ≤ y.val := by
        simp [show ¬ n ≤ x.val by omega]
      simp only [List.length_cons, eq]
      omega
    next hge =>
      have nh : ¬ ∃ y ∈ s, n ≤ y.val := by
        rintro ⟨y,hy,he⟩
        have := one x (by simp) y (List.mem_cons_of_mem _ hy) (by omega) he
        exact hx (this.symm ▸ hy)
      have yes : ∃ y ∈ x :: s, n ≤ y.val := ⟨x,by simp,by omega⟩
      rw [if_neg nh] at h
      rw [if_pos yes]; omega

private theorem triangle_unique (s : List (Fin (n+3)))
    (hi : ∀ f, ¬(P.src f ∈ s ∧ P.dst f ∈ s)) :
    ∀ x ∈ s, ∀ y ∈ s, n ≤ x.val → n ≤ y.val → x = y := by
  have ab := hi (a e)
  have bc := hi (b e)
  have ac := hi (c e)
  simp [src,dst,a,b,c,show ¬ e+1 < e by omega,show ¬ e+2 < e by omega] at ab bc ac
  have cases3 (x : Fin (n+3)) (h : n ≤ x.val) : x = a n ∨ x = b n ∨ x = c n := by
    simp only [a,b,c,Fin.ext_iff]; omega
  intro x hx y hy xbig ybig
  rcases cases3 x xbig with rfl | rfl | rfl <;>
    rcases cases3 y ybig with rfl | rfl | rfl <;> simp [a,b,c] at hx hy ⊢ <;> grind

theorem attach_iff (hR : 3 ≤ R) (k : Nat) :
    P.HasIS k ↔ (P.attach hR).HasIS (k+1) := by
  constructor
  · rintro ⟨s,hd,hi,hk⟩
    refine ⟨a n :: s.map old, List.nodup_cons.mpr ⟨no_new s _ (Nat.le_refl _),nodup_old hd⟩,
      ?_,by simp; omega⟩
    intro f
    change ¬(P.src f ∈ _ ∧ P.dst f ∈ _)
    by_cases hf : f.val < e
    · simp only [src,dst,dif_pos hf,old_mem]
      exact hi _
    · have h : n < (P.dst f).val := by
        simp only [dst,dif_neg hf,b,c]; split <;> exact Nat.lt_add_of_pos_right (by decide)
      have hne : P.dst f ≠ a n := by simp only [a,ne_eq,Fin.ext_iff]; omega
      exact fun hbad => no_new s _ (Nat.le_of_lt h) ((List.mem_cons.mp hbad.2).resolve_left hne)
  · rintro ⟨s,hd,hi,hk⟩
    refine ⟨trim s,trim_nodup hd,?_,?_⟩
    · intro f
      have h := hi (old f)
      simp only [attach,src,dst,old,f.isLt,↓reduceDIte] at h
      rw [trim_mem,trim_mem]
      exact h
    · have := trim_size hd (P.triangle_unique s hi)
      split at this <;> omega

end TwoPage
end Cap.Layout
