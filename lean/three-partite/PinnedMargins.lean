import SmallSize
import PinnedDefs

namespace Gamma.Reduction.Small
variable {n : Nat}

def rawErr (A : Nat) (bs : List Block) :=
  (bs.map (fun b => b.count * Layout.singleErr A indexOf (point b))).sum

private theorem raw_append (A : Nat) (bs cs : List Block) :
    rawErr A (bs ++ cs) = rawErr A bs + rawErr A cs := by
  simp [rawErr]

private theorem raw_site (A n : Nat) (E : Edges) (i : Nat) :
    rawErr A (core n E i) =
      (6*M n E)*(2048*A) + (h n E i + bonus n E i)*(5*A^2) := by
  have idx (x : Nat) (hx : x < 31) (y m : Nat) :
      indexOf (point (node n (i*L n+x) y m)) =
        (if x = 16 ∨ x = 25 then none else some (32*i)) := by
    simp only [indexOf,point,node,L]
    split <;> split <;> first | rfl | omega | congr 1; omega
  simp only [core,site,rawErr,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Layout.singleErr,idx 2 (by decide), idx 4 (by decide), idx 27 (by decide),
    idx 30 (by decide), idx 25 (by decide)]
  simp [node,Nat.add_mul, Nat.mul_assoc]
  omega

private theorem raw_sites (A n : Nat) (E : Edges) (xs : List Nat) :
    rawErr A (xs.flatMap (core n E)) =
      xs.length*((6*M n E)*(2048*A)) +
      ((xs.map (h n E)).sum + (xs.map (bonus n E)).sum)*(5*A^2) := by
  induction xs with
  | nil => simp [rawErr]
  | cons i xs ih =>
    rw [List.flatMap_cons,raw_append,raw_site,ih]
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.add_mul,Nat.one_mul]
    omega

private theorem raw_probes (A n : Nat) (E : Edges) :
    rawErr A (E.map (probe n)) = E.length*(5*A^2) := by
  induction E with
  | nil => simp [rawErr]
  | cons x xs ih =>
    obtain ⟨i,j⟩ := x
    have idx : indexOf (point (probe n (i,j))) = none := by
      simp only [indexOf,point,probe,node,L]
      rw [if_pos (by omega)]
    change 1 * Layout.singleErr A indexOf (point (probe n (i,j))) +
      rawErr A (xs.map (probe n)) = (xs.length+1)*(5*A^2)
    rw [ih,Layout.singleErr,idx,Nat.add_mul]
    simp [Nat.add_comm]

theorem raw_points (A n : Nat) (E : Edges) :
    rawErr A (points n E) = n*((6*M n E)*(2048*A)) + P n E*(5*A^2) := by
  rw [points,raw_append,raw_sites,raw_probes,List.length_range,P,H,G]
  simp only [Nat.add_mul]
  omega

private theorem q_points (g : Graph n) (b : Block) (hb : b ∈ points n (pairs g)) :
    (point b).q ≤ 2*(U n+2) := by
  rcases List.mem_append.mp hb with h | h
  · obtain ⟨i,hi,hb⟩ := List.mem_flatMap.mp h
    have hi' := List.mem_range.mp hi
    simp only [core,site,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [point,node,U,L] <;> omega
  · obtain ⟨⟨i,j⟩,he,rfl⟩ := List.mem_map.mp h
    have hj := (Geo.in_pairs g i j he).2
    simp only [probe,point,node,U,L]
    omega

private theorem reserve_le (A : Nat) (bs : List Block) (h : ∀ b ∈ bs, (point b).q ≤ A) :
    reserve A bs ≤ total bs * (4*A^2) := by
  induction bs with
  | nil => simp [reserve,total]
  | cons b bs ih =>
    specialize ih (fun x hx => h x (by simp [hx]))
    have hq := h b (by simp)
    change b.count * Layout.singleBase A indexOf (point b) + reserve A bs ≤
      (b.count + total bs) * (4*A^2)
    rw [Nat.add_mul]
    apply Nat.add_le_add _ ih
    apply Nat.mul_le_mul_left
    unfold Layout.singleBase indexOf
    dsimp only
    by_cases e : (point b).q - 32*((point b).q/32) = 17 ∨
        (point b).q - 32*((point b).q/32) = 26
    · simp [e]
    · rw [if_neg e]
      let t := 32*((point b).q/32)
      have ht : t ≤ A := by unfold t; omega
      have h₁ := Nat.mul_le_mul_left A ht
      have h₂ := Nat.mul_le_mul ht (show A-t ≤ A by omega)
      have h₃ := Nat.mul_le_mul ht ht
      change A*t + 2*t*(A-t) + t*t - 1024*A ≤ 4*A^2
      rw [Nat.pow_two,Nat.mul_assoc 2]
      omega

private theorem raw_margin (g : Graph n) (hs : (pairs g).length ≤ n) :
    2*rawErr (2*(U n+2)) (points n (pairs g)) ≤ T n * (M n (pairs g) * quarter n) := by
  let s := 1+n
  let m := M n (pairs g)
  let A := 2*(U n+2)
  have ha : A ≤ 132*s := by unfold A U L s; omega
  have hn : n ≤ s := by unfold s; omega
  have hq : s ≤ 2*quarter n := by unfold s quarter unit; omega
  have hp : s^2 ≤ m := by
    have h : s^2 ≤ s^3 := Nat.pow_le_pow_right (show 0 < s by unfold s; omega) (by decide)
    change _ ≤ 16777216*s^3
    omega
  have h₁ : n*((6*m)*(2048*A)) ≤ (6*2048*132)*(s*s*m) := by
    apply Nat.le_trans (Nat.mul_le_mul hn
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2048 ha)))
    exact Nat.le_of_eq (by ac_rfl)
  have h₂ : P n (pairs g)*(5*A^2) ≤ (128*5*132*132)*(s*s*m) := by
    rw [Nat.pow_two]
    apply Nat.le_trans (Nat.mul_le_mul (Nat.le_trans (P_small g hs)
      (Nat.mul_le_mul_left 128 hp)) (Nat.mul_le_mul_left 5 (Nat.mul_le_mul ha ha)))
    exact Nat.le_of_eq (by ac_rfl)
  have h₃ : s*s*m ≤ 2*(s*(m*quarter n)) := by
    apply Nat.le_trans (Nat.mul_le_mul_right m (Nat.mul_le_mul_left s hq))
    exact Nat.le_of_eq (by ac_rfl)
  rw [raw_points]
  change 2*(n*((6*m)*(2048*A)) + P n (pairs g)*(5*A^2)) ≤ 67108864*s*(m*quarter n)
  rw [Nat.mul_assoc 67108864]
  omega

theorem gap (g : Graph n) (hs : (pairs g).length ≤ n) :
    let bs := points n (pairs g)
    let t := T n
    let A := 2*(U n+2)
    t^2*epsilon n (pairs g) + t*rawErr A bs < t^2*(M n (pairs g)*quarter n) := by
  dsimp only
  have he := Nat.mul_lt_mul_of_pos_left (eps_small g hs) (positiveT n)
  have hr := raw_margin g hs
  rw [Nat.mul_left_comm (T n) 4] at he
  rw [Nat.pow_two,Nat.mul_assoc,Nat.mul_assoc (T n) (T n),← Nat.mul_add]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (positiveT n)

private theorem reserve_margin (g : Graph n) :
    128*reserve (2*(U n+2)) (points n (pairs g)) ≤ T n * (M n (pairs g))^2 := by
  let s := 1+n
  let m := M n (pairs g)
  let A := 2*(U n+2)
  have ha : A ≤ 132*s := by unfold A U L s; omega
  have hp : s*s ≤ m := by
    have h : s^2 ≤ s^3 := Nat.pow_le_pow_right (show 0 < s by unfold s; omega) (by decide)
    change _ ≤ 16777216*s^3
    rw [← Nat.pow_two]
    omega
  have h₂ : A^2 ≤ (132*132)*m := by
    rw [Nat.pow_two]
    apply Nat.le_trans (Nat.mul_le_mul ha ha)
    rw [Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul_left _ hp
  apply Nat.le_trans (Nat.mul_le_mul_left _
    (Nat.le_trans (reserve_le A _ (q_points g))
      (Nat.mul_le_mul (total_bound g) (Nat.mul_le_mul_left 4 h₂))))
  change 128*(7*s*m*(4*(132*132*m))) ≤ 67108864*s*m^2
  rw [Nat.pow_two,Nat.mul_assoc 67108864]
  apply Nat.le_trans (m := (128*7*4*132*132)*(s*(m*m))) (Nat.le_of_eq (by ac_rfl))
  exact Nat.mul_le_mul_right _ (by decide)

theorem cheap (g : Graph n) (k : Nat) (hs : (pairs g).length ≤ n) :
    let bs := points n (pairs g)
    let t := T n
    let A := 2*(U n+2)
    t^2*target n k (pairs g) + t*reserve A bs < (t*M n (pairs g))^2/8 := by
  dsimp only
  have ht := Nat.mul_lt_mul_of_pos_left (target_small g k hs) (Nat.pow_pos (positiveT n) (n:=2))
  have hr := Nat.mul_le_mul_left (T n) (reserve_margin g)
  rw [Nat.mul_left_comm (T n ^ 2) 128] at ht
  rw [Nat.mul_left_comm (T n) 128,← Nat.mul_assoc (T n) (T n),← Nat.pow_two] at hr
  have hb : 128 ≤ T n ^ 2 * M n (pairs g) ^ 2 := by
    have h₁ : 128 ≤ T n ^ 2 := Nat.le_trans (by unfold T; omega)
      (Nat.le_self_pow (by decide) _)
    have h₂ : 1 ≤ M n (pairs g) ^ 2 := Nat.pow_pos (positiveM _ _)
    simpa only [Nat.mul_one] using Nat.mul_le_mul h₁ h₂
  rw [Nat.mul_pow]
  omega

end Gamma.Reduction.Small
