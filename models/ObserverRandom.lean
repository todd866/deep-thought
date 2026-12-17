import ObserverDiscrepancy

noncomputable section
namespace DeepThought.ObserverRandom
open Real ObserverLacunary ObserverDiscrepancy

def exposed (xs : List ℝ) (δ : ℝ) (path : List ℝ) : Bool :=
  path.any fun t => decide (δ < |sin t * wave xs (4*t)|)

def angles (paths : List (List ℝ)) := paths.flatten.map fun t => 4*t

theorem count (xs : List ℝ) (δ l : ℝ) (hl : 0 < l) (paths : List (List ℝ)) :
    (paths.countP (exposed xs δ) : ℝ) * exp (l*δ) ≤ 2*cost l xs (angles paths) := by
  induction paths with
  | nil => simp [angles, cost]
  | cons p ps ih =>
    have z : cost l xs (angles (p::ps)) =
        cost l xs (p.map (fun t => 4*t)) + cost l xs (angles ps) := by
      simp [cost, angles]
    rw [z, List.countP_cons]
    by_cases h : exposed xs δ p = true
    · rw [ite_eq_left h]
      simp only [exposed, List.any_eq_true, decide_eq_true_eq] at h
      obtain ⟨t,ht,big⟩ := h
      have q := pointwise l xs (p.map (fun t => 4*t)) (4*t)
        (List.mem_map.mpr ⟨t,ht,rfl⟩)
      have b : δ ≤ |wave xs (4*t)| := by
        rw [abs_mul] at big
        exact big.le.trans (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one t))
      rw [abs_mul, abs_of_pos hl] at q
      push_cast
      linarith [exp_le_exp.mpr (mul_le_mul_of_nonneg_left b hl.le)]
    · rw [ite_eq_right h]
      have pos : 0 ≤ cost l xs (p.map fun t => 4*t) := by
        unfold cost
        apply List.sum_nonneg
        intro x hx
        obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
        exact (cosh_pos _).le
      push_cast
      linarith

theorem commonSigns (paths : List (List ℝ)) (d : ℕ) (δ l a : ℝ) (hl : 0 < l) :
    ∃ xs : List ℝ, xs.length = d ∧ (∀ x ∈ xs, |x| = |a|) ∧
      (paths.countP (exposed xs δ) : ℝ) * exp (l*δ) ≤
        2 * paths.flatten.length * exp ((l*a)^2/2)^d := by
  obtain ⟨xs,len,sg,b⟩ := chooseSigns d l a (angles paths)
  refine ⟨xs,len,sg,(count xs δ l hl paths).trans ?_⟩
  unfold angles at *
  rw [List.length_map] at b
  linarith

-- A tighter split at r²/32 reduces the number of random phases.
theorem improvedSplit (r v corr second fourthMoment p : ℝ)
    (hr : 0 < r) (vBound : v ≤ r^2/32) (s : 0 ≤ second)
    (bias : r/8 ≤ corr) (first : corr^2 ≤ v*second)
    (next : second^2 ≤ fourthMoment*p) :
    1/4 ≤ fourthMoment*p := by
  have t : r^2*(1/2) ≤ r^2*second := by
    nlinarith [mul_le_mul_of_nonneg_right vBound s]
  have u := le_of_mul_le_mul_left t (by positivity : 0 < r^2)
  nlinarith

end DeepThought.ObserverRandom
