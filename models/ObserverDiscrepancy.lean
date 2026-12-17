import ObserverLacunary
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

noncomputable section
namespace DeepThought.ObserverDiscrepancy
open Real ObserverLacunary

def cost (l : ℝ) (xs : List ℝ) (ts : List ℝ) :=
  (ts.map fun t => cosh (l * wave xs t)).sum

theorem twoSigns (x y r : ℝ) (h : y^2 ≤ r^2) :
    cosh (x+y) + cosh (x-y) ≤ 2 * exp (r^2/2) * cosh x := by
  rw [cosh_add, cosh_sub]
  have q := (cosh_le_exp_half_sq y).trans (exp_le_exp.mpr (by linarith : y^2/2 ≤ r^2/2))
  linarith [mul_le_mul_of_nonneg_left q (cosh_pos x).le]

theorem step (l a : ℝ) (xs ts : List ℝ) :
    cost l (a::xs) ts + cost l ((-a)::xs) ts ≤
      2 * exp ((l*a)^2/2) * cost l xs (ts.map (fun t => 2*t)) := by
  induction ts with
  | nil => simp [cost]
  | cons t ts ih =>
    have z := twoSigns (l*wave xs (2*t)) (l*a*sin t) (l*a) (by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [sin_sq_add_cos_sq t, sq_nonneg (cos t)]))
    simp only [cost, List.map_cons, List.sum_cons, wave] at ih ⊢
    rw [show l*(a*sin t + wave xs (2*t)) = l*wave xs (2*t)+l*a*sin t by ring,
      show l*(-a*sin t + wave xs (2*t)) = l*wave xs (2*t)-l*a*sin t by ring]
    linarith

theorem chooseSigns (d : ℕ) (l a : ℝ) (ts : List ℝ) :
    ∃ xs : List ℝ, xs.length = d ∧ (∀ x ∈ xs, |x| = |a|) ∧
      cost l xs ts ≤ ts.length * exp ((l*a)^2/2)^d := by
  induction d generalizing ts with
  | zero =>
    refine ⟨[], rfl, by simp, ?_⟩
    induction ts with
    | nil => simp [cost]
    | cons t ts ih => simp [cost, wave] at ih ⊢; linarith
  | succ d ih =>
    obtain ⟨xs,len,signs,h⟩ := ih (ts.map (fun t => 2*t))
    rw [List.length_map] at h
    have j := step l a xs ts
    have b := mul_le_mul_of_nonneg_left h (exp_pos ((l*a)^2/2)).le
    rcases le_total (cost l (a::xs) ts) (cost l ((-a)::xs) ts) with q|q
    · refine ⟨a::xs, by simp [len], by simp; exact signs, ?_⟩
      rw [pow_succ]; linarith
    · refine ⟨(-a)::xs, by simp [len], by simp; exact signs, ?_⟩
      rw [pow_succ]; linarith

theorem pointwise (l : ℝ) (xs ts : List ℝ) (t : ℝ) (ht : t ∈ ts) :
    exp |l*wave xs t| ≤ 2 * cost l xs ts := by
  have z : cosh (l*wave xs t) ≤ cost l xs ts := by
    unfold cost
    apply List.single_le_sum
    · intro x hx
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
      exact (cosh_pos _).le
    · exact List.mem_map.mpr ⟨t,ht,rfl⟩
  rw [cosh_eq] at z
  rcases le_total 0 (l*wave xs t) with h|h
  · rw [abs_of_nonneg h]; linarith [exp_pos (-(l*wave xs t))]
  · rw [abs_of_nonpos h]; linarith [exp_pos (l*wave xs t)]

theorem conceal (d : ℕ) (l a δ ε : ℝ) (ts : List ℝ)
    (hl : 0 < l) (mass : 8*ε < d*|a|)
    (room : 2 * ts.length * exp ((l*a)^2/2)^d ≤ exp (l*δ)) :
    ∃ xs : List ℝ, xs.length = d ∧ (∀ x ∈ xs, |x| = |a|) ∧
      (∀ t ∈ ts, |sin t * wave xs (4*t)| ≤ δ) ∧
      ∃ t : ℝ, ε < |sin t * wave xs (4*t)| := by
  obtain ⟨xs,len,sg,h⟩ := chooseSigns d l a (ts.map (fun t => 4*t))
  rw [List.length_map] at h
  refine ⟨xs,len,sg,?_,?_⟩
  · intro t ht
    have z := pointwise l xs (ts.map (fun u => 4*u)) (4*t)
      (List.mem_map.mpr ⟨t,ht,rfl⟩)
    rw [abs_mul, abs_of_pos hl] at z
    have u : l*|wave xs (4*t)| ≤ l*δ := exp_le_exp.mp (by linarith)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one t)).trans
      (le_of_mul_le_mul_left u hl)
  · by_contra! small
    have hsum : (xs.map abs).sum = (xs.length:ℝ)*|a| := by
      clear h len small
      induction xs with
      | nil => simp
      | cons x xs ih =>
        have hx := sg x (by simp)
        have tail := ih (fun y hy => sg y (List.mem_cons_of_mem _ hy))
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        rw [hx, tail]; ring
    have u := lower xs ε small
    rw [hsum, len] at u
    linarith

end DeepThought.ObserverDiscrepancy
