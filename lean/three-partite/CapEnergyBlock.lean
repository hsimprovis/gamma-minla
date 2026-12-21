import CapEnergy
import CapLayoutEnum
import CapCross

namespace Cap.Windows.Geo
open Gamma.CapEnergy Gamma.CapEnergy.Network
variable {m d n e R last : Nat} {W : Windows m d} {N : Network n e} {G : Geo W N R}

def block (last : Nat) (F : Fin n → Nat → Int) :=
  sum n fun v => tot (List.range (last+1)) (F v)

theorem bcongr {F K : Fin n → Nat → Int}
    (h : ∀ v t, t ≤ last → F v t = K v t) : block last F = block last K :=
  scongr fun v => tcongr fun t ht => h v t (Nat.le_of_lt_succ (List.mem_range.mp ht))

theorem bswap {p : Nat} (F : Fin n → Nat → Fin p → Int) :
    block last (fun v t => sum p (F v t)) =
    sum p (fun i => block last (fun v t => F v t i)) := by
  unfold block
  rw [sswap (fun i v => tot (List.range (last+1)) (fun t => F v t i))]
  exact scongr fun v => tswap _ _ (F v)

theorem badd (F K : Fin n → Nat → Int) :
    block last (fun v t => F v t + K v t) = block last F + block last K := by
  simp only [block, tadd, sadd]

theorem bzero : block last (fun (_ : Fin n) _ => 0) = 0 := by
  simp [block,tconst,sconst]

theorem tsingle {α : Type} [DecidableEq α] (l : List α) (hd : l.Nodup)
    (a : α) (ha : a ∈ l) (F : α → Int) (h : ∀ b ∈ l, b ≠ a → F b = 0) :
    tot l F = F a := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hd
    change F b + tot l F = _
    rcases List.mem_cons.mp ha with rfl | hm
    · have hh : tot l F = tot l (fun _ => 0) :=
        tcongr fun i hi => h i (by simp [hi]) (by rintro rfl; contradiction)
      rw [hh,tconst,Int.mul_zero,Int.add_zero]
    · rw [h b (by simp) (by rintro rfl; contradiction),Int.zero_add]
      exact ih hd hm fun i hi => h i (by simp [hi])

theorem ssingle (v : Fin n) (F : Fin n → Int) (h : ∀ w, w ≠ v → F w = 0) :
    sum n F = F v :=
  tsingle _ (Gamma.nodup_vertices n) v (Gamma.mem_vertices v) F fun w _ => h w

theorem bsingle (v : Fin n) (t : Nat) (ht : t ≤ last) (F : Fin n → Nat → Int)
    (h : ∀ w s, s ≤ last → ¬(w = v ∧ s = t) → F w s = 0) :
    block last F = F v t := by
  unfold block
  rw [ssingle v]
  · exact tsingle _ List.nodup_range t (List.mem_range.mpr (Nat.lt_succ_of_le ht)) _ fun s hs hn =>
      h v s (Nat.le_of_lt_succ (List.mem_range.mp hs)) (by simp [hn])
  · intro w hw
    rw [show tot (List.range (last+1)) (F w) = tot (List.range (last+1)) (fun _ => 0)
      from tcongr fun s hs => h w s (Nat.le_of_lt_succ (List.mem_range.mp hs)) (by simp [hw]), tconst,Int.mul_zero]

theorem range_to_fin (p : Nat) (f : Nat → Int) :
    tot (List.range p) f = sum p (fun t => f t.val) := by
  have hr : (List.finRange p).map Fin.val = List.range p := by
    apply List.ext_getElem <;> simp [Fin.cast]
  simp only [tot,sum,← hr,List.map_map,Function.comp_def]

abbrev Tagged (n e : Nat) := Label n e × Bool
def sf (p : N.Bits) (v : Fin n) (t : Nat) (i : Fin N.H) : Tagged n e := (.inl (v,t),p v t i)
def lf (z : Fin e → Bool) (f : Fin e) : Tagged n e := (.inr f,z f)
def tag (G : Geo W N R) (x : Fin m → Bool) (j : Fin m) : Tagged n e := (G.job j,x j)

namespace Enumeration
variable (E : G.Enumeration last)

def Reads (x : Fin m → Bool) (p : N.Bits) (z : Fin e → Bool) :=
  (∀ v t i, x (E.short v t i) = p v t.val i) ∧ (∀ f, x (E.long f) = z f)

theorem decode (x : Fin m → Bool) : ∃ p z, E.Reads x p z := by
  refine ⟨fun v t i => if h : t < last+1 then x (E.short v ⟨t,h⟩ i) else false,
    fun f => x (E.long f), ?_, fun _ => rfl⟩
  intro v t i
  simp [t.isLt]

theorem encode (p : N.Bits) (z : Fin e → Bool) : ∃ x, E.Reads x p z := by
  classical
  let Q := fun (j : Fin m) (b : Bool) =>
    (∃ v t i, E.short v t i = j ∧ p v t.val i = b) ∨ (∃ f, E.long f = j ∧ z f = b)
  refine ⟨fun j => decide (Q j true), ?_, ?_⟩
  · intro v t i
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    constructor
    · rintro (⟨w,s,k,h,hk⟩ | ⟨f,h,_⟩)
      · have he := congrArg G.job h
        simp [E.job_short] at he
        obtain ⟨rfl,hs⟩ := he
        obtain rfl := Fin.ext hs
        obtain rfl := E.short_inj _ _ _ _ h
        exact hk
      · have he := congrArg G.job h
        simp [E.job_short,E.job_long] at he
    · exact fun h => .inl ⟨v,t,i,rfl,h⟩
  · intro f
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    constructor
    · rintro (⟨w,s,k,h,_⟩ | ⟨g,h,hg⟩)
      · have he := congrArg G.job h
        simp [E.job_short,E.job_long] at he
      · obtain rfl := E.long_inj _ _ h
        exact hg
    · exact fun h => .inr ⟨f,rfl,h⟩

theorem aggregate {x : Fin m → Bool} {p : N.Bits} {z : Fin e → Bool}
    (hr : E.Reads x p z) (F : Tagged n e → Int) :
    sum m (fun j => F (G.tag x j)) =
      sum N.H (fun i => block last (fun v t => F (sf (N := N) p v t i))) +
      sum e (fun f => F (lf z f)) := by
  rw [E.sum_eq, ← bswap (fun v t i => F (sf (N := N) p v t i))]
  simp only [block,range_to_fin,tag,E.job_short,E.job_long,hr.1,hr.2,sf,lf]

end Enumeration
end Cap.Windows.Geo
