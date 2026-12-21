import CapLayoutSource

/-! Unscaled integer windows and geometry computed from a two-page input. -/
namespace Cap.Layout.Source
open Gamma.CapEnergy
variable {n e R : Nat} (P : Source n e R)

abbrev Item := Label n (P.last+1) P.N.H e

def label : P.Item → Windows.Label n e
  | .inl (v,t,_) => .inl (v,t.val)
  | .inr f => .inr f

def low : P.Item → Nat
  | .inl (v,t,_) => 4*(P.base v + t.val)+1
  | .inr f => 4*P.start f+4

def high : P.Item → Nat
  | .inl (v,t,_) => 4*(P.base v + t.val)+7
  | .inr f => 4*P.finish f+4

theorem width (a : P.Item) : P.low a < P.high a := by
  rcases a with ⟨v,t,i⟩ | f
  · simp [low,high]
  · have := P.gap f; simp only [low,high]; omega

theorem within (a : P.Item) : P.high a ≤ P.D := by
  rcases a with ⟨v,t,i⟩ | f
  · exact P.bound v (Nat.le_of_lt_succ t.isLt)
  · exact P.big f

theorem separate (a b : P.Item)
    (h : P.low a = P.low b ∨ P.high a = P.high b) :
    P.low a = P.low b ∧ P.high a = P.high b := by
  rcases a with ⟨v,t,i⟩ | f <;> rcases b with ⟨w,s,j⟩ | g <;>
    simp only [low, high] at h ⊢
  · omega
  · omega
  · omega
  · have eq : f = g := by
      rcases h with h|h
      · exact P.start_inj (by omega)
      · exact P.finish_inj (by omega)
    subst g; exact ⟨rfl,rfl⟩

theorem different (a b : P.Item) : P.low a ≠ P.high b := by
  rcases a with ⟨v,t,i⟩ | f <;> rcases b with ⟨w,s,j⟩ | g <;>
    simp only [low, high]
  · omega
  · omega
  · omega
  · have := P.apart f g; omega

def W : Windows P.m P.D where
  a i := P.low (read i)
  b i := P.high (read i)
  lt i := P.width (read i)
  bound i := P.within (read i)
  sep i j := P.separate (read i) (read j)
  apart i j := P.different (read i) (read j)

def G : Windows.Geo P.W P.N R where
  L := 1
  pos := by decide
  base := P.base
  page := P.page
  job i := P.label (read i)
  blocks := P.blocks
  short := by
    intro i v t h
    change P.label (read i) = .inl (v,t) at h
    simp only [W, N, Nat.mul_one]
    rcases hi : (read i : P.Item) with ⟨w,s,j⟩ | g
    · rw [hi] at h
      simp only [label, Sum.inl.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨Nat.le_of_lt_succ s.isLt,rfl,rfl⟩
    · rw [hi] at h; contradiction
  long := by
    intro i f h
    change P.label (read i) = .inr f at h
    simp only [W, N, Nat.mul_one]
    rcases hi : (read i : P.Item) with ⟨w,s,j⟩ | g
    · rw [hi] at h; contradiction
    · rw [hi] at h
      have : g = f := Sum.inr.inj h
      subst g; exact ⟨rfl,rfl⟩
  spaced := P.spaced
  forward := P.forward
  pages := P.pages
  starts f g _ := P.starts f g
  ends f g _ := P.ends f g
  sides f g _ := by
    have := P.mixed f g
    have := P.wide
    change P.inPort f < P.outPort g
    omega

def enum : P.G.Enumeration P.last where
  short := pack
  long := tail
  uniform _ := rfl
  job_short v t i := by
    change P.label (read (pack v t i)) = _
    rw [read_pack]; rfl
  job_long f := by
    change P.label (read (tail f)) = _
    rw [read_tail]; rfl
  short_inj v t i j h := by
    have eq := congrArg (read (n := n) (b := P.last+1) (h := P.N.H) (e := e)) h
    simpa using eq
  long_inj f g h := by
    have eq := congrArg (read (n := n) (b := P.last+1) (h := P.N.H) (e := e)) h
    simpa using eq
  covered := Layout.covered
  sum_eq := numberSum

theorem valid : P.G.network.Valid := by
  apply P.G.network_valid P.positive _ _ P.left P.right P.big
  · intro f
    change P.outPort f % 2 = 0
    unfold outPort
    rw [Nat.mul_comm, Nat.mul_assoc]
    omega
  · intro f
    change P.inPort f % 2 = 1
    unfold inPort
    rw [Nat.mul_comm, Nat.mul_assoc]
    omega

theorem tri : Windows.Triangle P.G.network := P.triangle

def correctedEnum : P.G.corrected.Enumeration P.last :=
  ⟨P.enum.short, P.enum.long, P.enum.uniform, P.enum.job_short, P.enum.job_long,
    P.enum.short_inj, P.enum.long_inj, P.enum.covered, P.enum.sum_eq⟩

theorem nonBipartite : P.W.NonBipartite := by
  apply P.G.corrected.nonBipartite_of_triangle P.valid _ _ P.tri
  · intro v t ht
    have pos : 0 < P.N.H := Nat.mul_pos (Nat.mul_pos (by decide) P.positive)
      (Nat.pow_pos (Nat.zero_lt_succ _))
    exact ⟨_, P.enum.job_short v ⟨t,Nat.lt_succ_of_le ht⟩ ⟨0,pos⟩⟩
  · intro f
    exact ⟨_, P.enum.job_long f⟩

end Cap.Layout.Source
