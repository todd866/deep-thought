import Mathlib

namespace DeepThought.WeakLink
open Finset
noncomputable section
variable {n : ℕ}
abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Turns (n : ℕ) := Fin n → ℤ
structure Ring (n : ℕ) where
  p : Vec n
  pos : ∀ i, 0 < p i
  lt : ∀ i, p i < 1
  total : ∑ i, p i = 1

def energy (P : Ring n) (x : Vec n) (k : Turns n) :=
  ∑ i, (x i - (k i : ℝ))^2 / P.p i
def peak (a : ℝ) := 1/(4*a*(1-a))
def inside (x : Vec n) := (∑ i, x i) = 1 ∧ ∀ i, |x i| ≤ 1/2

variable (P : Ring n)

theorem rest (x : Vec n) (k : Turns n) (j : Fin n) (c : ℝ) :
    (x j - (k j:ℝ))^2 / P.p j +
      2*c*(∑ i ∈ univ.erase j, (x i - (k i:ℝ))) - c^2*(1-P.p j) ≤ energy P x k := by
  have sum : (∑ i ∈ univ.erase j, P.p i) = 1-P.p j := by
    have t := add_sum_erase univ P.p (mem_univ j)
    rw [P.total] at t
    linarith
  unfold energy
  rw [← add_sum_erase _ _ (mem_univ j), ← sum, add_sub_assoc, Finset.mul_sum, Finset.mul_sum,
    ← sum_sub_distrib]
  apply add_le_add_right
  apply sum_le_sum
  intro i _
  rw [le_div_iff₀ (P.pos i)]
  nlinarith [sq_nonneg (x i - (k i:ℝ) - c*P.p i)]

theorem half (a : ℤ) : (1:ℝ)/4 ≤ (1/2-(a:ℝ))^2 := by
  by_cases h : a ≤ 0
  · have b : (a:ℝ) ≤ 0 := by exact_mod_cast h
    nlinarith
  · have b : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    nlinarith

theorem boundary (x : Vec n) (k : Turns n) (j : Fin n) (h : ∑ i, x i = 1)
    (hit : x j = 1/2) : peak (P.p j) ≤ energy P x k := by
  let s := univ.erase j
  let u := ∑ i ∈ s, (x i - (k i:ℝ))
  have a : 0 < 1-P.p j := sub_pos.mpr (P.lt j)
  have b := P.pos j
  have e : 1/4 ≤ u^2 := by
    have z : (∑ i ∈ s, x i) = 1/2 := by
      have t := add_sum_erase univ x (mem_univ j)
      rw [hit,h] at t
      unfold s
      linarith
    unfold u
    rw [sum_sub_distrib,z]
    simpa using half (∑ i ∈ s, k i)
  apply le_trans _ (rest P x k j (u/(1-P.p j)))
  change peak _ ≤ _ + 2 * _ * u - _
  rw [hit]
  have id : peak (P.p j) = (1/4)/P.p j + (1/4)/(1-P.p j) := by
    unfold peak
    field_simp
    ring
  have q : 2*(u/(1-P.p j))*u - (u/(1-P.p j))^2*(1-P.p j) = u^2/(1-P.p j) := by
    field_simp
    ring
  rw [id,add_sub_assoc,q]
  exact add_le_add (div_le_div_of_nonneg_right (half (k j)) b.le)
    (div_le_div_of_nonneg_right e a.le)

theorem weakest (p : Fin n) (top : ∀ i, P.p i ≤ P.p p) (j : Fin n) :
    peak (P.p p) ≤ peak (P.p j) := by
  by_cases e : p = j
  · simp [e]
  have b := sum_le_sum_of_subset_of_nonneg (s := {p,j}) (t := univ)
    (f := P.p) (subset_univ _) (fun i _ _ => (P.pos i).le)
  rw [sum_insert (by simp [e] : p ∉ ({j} : Finset (Fin n))),sum_singleton,P.total] at b
  unfold peak
  have pos := P.pos j
  have lt := P.lt j
  have d : 0 < 1-P.p j := by linarith
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [mul_nonneg (sub_nonneg.mpr (top j)) (sub_nonneg.mpr b)]

theorem weakStart (x : Vec n) (h : inside x) (j : Fin n) (big : 1/2 ≤ P.p j) :
    peak (P.p j) ≤ energy P x 0 := by
  let a := P.p j
  have b : 0 < a := P.pos j
  have c : 0 < 1-a := sub_pos.mpr (P.lt j)
  have r : (∑ i ∈ univ.erase j, (x i - (((0 : Turns n) i):ℝ))) = 1 - x j := by
    have e := add_sum_erase univ x (mem_univ j)
    rw [h.1] at e
    simp only [Pi.zero_apply,Int.cast_zero,sub_zero]
    linarith
  apply le_trans _ (rest P x 0 j (1/(2*(1-a))))
  rw [r]
  simp only [Pi.zero_apply,Int.cast_zero,sub_zero]
  change peak a ≤ (x j)^2 / a + _ - _ * (1-a)
  have lo := (abs_le.mp (h.2 j)).2
  have m : 0 ≤ (1/2-x j)*(2*a-1) := mul_nonneg (by linarith) (by unfold a; linarith)
  unfold peak
  field_simp
  nlinarith [mul_nonneg c.le (sq_nonneg (x j-1/2))]

def gate (p : Fin n) (i : Fin n) : ℝ :=
  if i = p then 1/2 else P.p i / (2*(1-P.p p))
def aligned (p : Fin n) (i : Fin n) : ℝ := if i = p then 1 else 0
def label (p : Fin n) (i : Fin n) : ℤ := if i = p then 1 else 0

theorem gateSum (p : Fin n) : ∑ i, gate P p i = 1 := by
  have e : ∑ i ∈ univ.erase p, P.p i = 1-P.p p := by
    have t := add_sum_erase univ P.p (mem_univ p)
    rw [P.total] at t
    linarith
  have eq : (∑ i ∈ univ.erase p, gate P p i) = ∑ i ∈ univ.erase p, P.p i / (2*(1-P.p p)) :=
    sum_congr rfl (fun i hi => by simp [gate,(mem_erase.mp hi).1])
  rw [← add_sum_erase _ _ (mem_univ p),eq, ← sum_div,e]
  have pos := sub_pos.mpr (P.lt p)
  simp only [gate,ite_true]
  field_simp
  ring

theorem gateCost (p : Fin n) (k : Turns n) (hk : k = 0 ∨ k = label p) :
    energy P (gate P p) k = peak (P.p p) := by
  have b := P.pos p
  have c := sub_pos.mpr (P.lt p)
  have e : ∑ i ∈ univ.erase p, P.p i = 1-P.p p := by
    have t := add_sum_erase univ P.p (mem_univ p)
    rw [P.total] at t
    linarith
  have eq : (∑ i ∈ univ.erase p, (gate P p i - (k i:ℝ))^2/P.p i) =
      ∑ i ∈ univ.erase p, P.p i / (4*(1-P.p p)^2) := by
    apply sum_congr rfl
    intro i hi
    have ne := (mem_erase.mp hi).1
    have d := P.pos i
    have z : k i = 0 := by rcases hk with rfl|rfl <;> simp [label,ne]
    simp [gate,ne,z]
    field_simp
    ring
  unfold energy peak
  rw [← add_sum_erase _ _ (mem_univ p),eq, ← sum_div,e]
  rcases hk with rfl|rfl <;> simp [gate,label] <;> field_simp <;> ring

def mix (x y : Vec n) (t : ℝ) (i : Fin n) := (1-t)*x i + t*y i

theorem convex (x y : Vec n) (k : Turns n) (t B : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (a : energy P x k ≤ B) (b : energy P y k ≤ B) : energy P (mix x y t) k ≤ B := by
  apply le_trans (b := (1-t)*energy P x k + t*energy P y k)
  · unfold energy
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    unfold mix
    have e := P.pos i
    field_simp
    nlinarith [mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg (x i-y i))]
  · nlinarith [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr ht.2),mul_le_mul_of_nonneg_left b ht.1]

def route (x : Vec n) (p : Fin n) (t : ℝ) :=
  if t ≤ 1/2 then mix x (gate P p) (2*t) else mix (gate P p) (aligned p) (2*t-1)

def budgets (x : Vec n) : Set ℝ := {B | ∃ f : ℝ → Vec n,
  (∀ i, Continuous (fun t => f t i)) ∧ f 0 = x ∧ (∃ z : Turns n, ∀ i, f 1 i = z i) ∧
  ∀ t ∈ Set.Icc (0:ℝ) 1, (∑ i, f t i = 1) ∧ ∃ k, energy P (f t) k ≤ B}

theorem blend (x y : Vec n) (t : ℝ) (a : ∑ i, x i = 1) (b : ∑ i, y i = 1) :
    ∑ i, mix x y t i = 1 := by
  unfold mix
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, a,b]
  ring

theorem feasible (x : Vec n) (h : inside x) (p : Fin n) (B : ℝ)
    (hx : energy P x 0 ≤ B) (hp : peak (P.p p) ≤ B) : B ∈ budgets P x := by
  refine ⟨route P x p,?_,?_,⟨label p,?_⟩,?_⟩
  · intro i
    simp only [route,ite_apply]
    refine Continuous.if_le (by unfold mix; fun_prop) (by unfold mix; fun_prop)
      continuous_id continuous_const ?_
    intro t ht
    change t = 1/2 at ht
    rw [ht]
    norm_num [mix]
  · funext i; norm_num [route,mix]
  · intro i; norm_num [route,mix,label,aligned]
  · intro t ht
    unfold route
    split
    · rename_i e
      refine ⟨blend _ _ _ h.1 (gateSum P p),0,convex P _ _ _ _ _ ?_ hx ?_⟩
      · exact ⟨by linarith [ht.1],by linarith⟩
      · rw [gateCost P p _ (Or.inl rfl)]; exact hp
    · rename_i e
      refine ⟨blend _ _ _ (gateSum P p) (by simp [aligned]),label p,convex P _ _ _ _ _ ?_ ?_ ?_⟩
      · exact ⟨by linarith,by linarith [ht.2]⟩
      · rw [gateCost P p _ (Or.inr rfl)]; exact hp
      · have z : energy P (aligned p) (label p) = 0 := by
          apply sum_eq_zero
          intro i _
          by_cases g : i = p <;> simp [aligned,label,g]
        rw [z]
        exact le_trans (Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (P.pos i).le) hx

theorem noBarrier (x : Vec n) (h : inside x) (p : Fin n) (big : 1/2 ≤ P.p p) :
    energy P x 0 ∈ budgets P x :=
  feasible P x h p _ le_rfl (weakStart P x h p big)

theorem initial (x : Vec n) (h : inside x) (k : Turns n) : energy P x 0 ≤ energy P x k := by
  apply sum_le_sum
  intro i _
  apply div_le_div_of_nonneg_right _ (P.pos i).le
  simp only [Pi.zero_apply, Int.cast_zero, sub_zero]
  obtain ⟨a,b⟩ := abs_le.mp (h.2 i)
  rcases lt_trichotomy (k i) 0 with e|e|e
  · have q : (k i:ℝ) ≤ -1 := by exact_mod_cast (show k i ≤ -1 by omega)
    nlinarith
  · simp [e]
  · have q : (1:ℝ) ≤ k i := by exact_mod_cast (show 1 ≤ k i by omega)
    nlinarith

theorem minimax (x : Vec n) (h : inside x) (p : Fin n) (top : ∀ i, P.p i ≤ P.p p) :
    IsLeast (budgets P x) (max (energy P x 0) (peak (P.p p))) := by
  refine ⟨feasible P x h p _ (le_max_left _ _) (le_max_right _ _),?_⟩
  rintro B ⟨f,cont,start,⟨z,finish⟩,all⟩
  apply max_le
  · obtain ⟨k,hk⟩ := (all 0 (by simp)).2
    rw [start] at hk
    exact (initial P x h k).trans hk
  obtain ⟨i,hi⟩ : ∃ i, 1 ≤ z i := by
    by_contra! bad
    have b : ∑ i, f 1 i ≤ 0 := Finset.sum_nonpos fun i _ => by
      rw [finish]
      exact_mod_cast (show z i ≤ 0 by have := bad i; omega)
    rw [(all 1 (by simp)).1] at b
    norm_num at b
  have lo : f 0 i ≤ 1/2 := by rw [start]; exact (abs_le.mp (h.2 i)).2
  have up : 1/2 ≤ f 1 i := by rw [finish]; linarith [show (1:ℝ) ≤ z i by exact_mod_cast hi]
  obtain ⟨t,ht,hit⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) (cont i).continuousOn
    (show (1:ℝ)/2 ∈ Set.Icc (f 0 i) (f 1 i) from ⟨lo,up⟩)
  obtain ⟨s,k,hk⟩ := all t ht
  exact (weakest P p top i).trans ((boundary P _ k i s hit).trans hk)

theorem relaxedCost : energy P P.p 0 = 1 := by
  rw [← P.total]
  apply sum_congr rfl
  intro i _
  simp only [Pi.zero_apply,Int.cast_zero,sub_zero]
  have b := P.pos i
  field_simp

theorem threshold (p : Fin n) (top : ∀ i, P.p i ≤ P.p p) :
    (∃ x : Vec n, inside x ∧ energy P x 0 ∉ budgets P x) ↔ P.p p < 1/2 := by
  constructor
  · rintro ⟨x,h,b⟩
    by_contra! big
    exact b (noBarrier P x h p big)
  · intro low
    have h : inside P.p :=
      ⟨P.total, fun i => by rw [abs_of_pos (P.pos i)]; exact (top i).trans low.le⟩
    refine ⟨P.p,h,?_⟩
    intro reachable
    have le := (le_max_right _ _).trans ((minimax P P.p h p top).2 reachable)
    rw [relaxedCost] at le
    have pos := P.pos p
    have c := sub_pos.mpr (P.lt p)
    unfold peak at le
    rw [div_le_iff₀ (by positivity)] at le
    nlinarith [sq_pos_of_pos (sub_pos.mpr low)]

end
end DeepThought.WeakLink
