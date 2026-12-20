import PhaseForecast
noncomputable section
namespace DeepThought.DriftCost
open PhaseRank PhaseForecast Real
variable {k n : ℕ} {d : ℝ}

theorem weightChange (a b : ℝ) :
    sin b ^ 2 - sin a ^ 2 = sin (b+a) * sin (b-a) := by
  rw [sin_add,sin_sub]
  linear_combination (sin b)^2 * (sin_sq_add_cos_sq a) * (-1) +
    (sin a)^2 * (sin_sq_add_cos_sq b)

theorem shift (a b : ℝ) (hd : d ≤ π/2) (e : |b-a| ≤ d) :
    sin b ^ 2 ≤ sin a ^ 2 + sin d := by
  have l := abs_le.mp e
  have s : |sin (b-a)| ≤ sin d := by
    apply abs_le.mpr
    constructor
    · rw [← sin_neg]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) l.1
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) hd l.2
  have q := abs_le.mp (show |sin b ^ 2 - sin a ^ 2| ≤ sin d by
    rw [weightChange,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans s)
  linarith

theorem stable (h : k ≤ n) (a b : Fin n → ℝ) (hd : d ≤ π/2)
    (e : ∀ i, |b i-a i| ≤ d) (r : ℝ) (ok : possible a k r) :
    possible b k (r + ((n-k : ℕ) : ℝ) * sin d) := by
  obtain ⟨s,l,q⟩ := lower h _ _ ok
  obtain ⟨t,sub,c⟩ := Finset.exists_subset_card_eq l
  apply upper _ _ t c.ge
  apply (Finset.sum_le_sum (fun i (_ : i ∈ t) => shift (a i) (b i) hd (e i))).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,c]
  exact add_le_add_left ((Finset.sum_le_sum_of_subset_of_nonneg sub
    (by intro i _ _; exact sq_nonneg _)).trans q) _

theorem sharp (h : k ≤ n) (d c : ℝ) :
    possible (fun _ : Fin n => π/4+d/2) k
      (((n-k : ℕ) : ℝ) * sin (π/4-d/2)^2 + c) ↔ ((n-k : ℕ) : ℝ) * sin d ≤ c := by
  rw [commonRotation h]
  have e := weightChange (π/4-d/2) (π/4+d/2)
  rw [show π/4+d/2 + (π/4-d/2) = π/2 by ring,
    show π/4+d/2 - (π/4-d/2) = d by ring,sin_pi_div_two,one_mul] at e
  rw [← e,mul_sub]
  constructor <;> intro l <;> linarith

def robust (n k : ℕ) (d r : ℝ) :=
  ∃ (F : Torus n → Fin k → ℝ) (P : Torus n → Fin n → ℝ),
    Continuous F ∧ respects F P ∧
      ∀ θ : Fin n → ℝ, (∀ i, |θ i| ≤ d) → ∀ u, loss θ P u ≤ r

theorem pointwise (p : 0 ≤ d) (hd : d ≤ π/2) (z : Circle) (a : ℝ) (e : |a| ≤ d) :
    ((z:ℂ).re * cos a - (z:ℂ).im * sin a - (z:ℂ).re * cos d)^2 ≤ sin d ^ 2 := by
  have q : cos d ≤ cos a := by
    simpa using cos_le_cos_of_nonneg_of_le_pi (abs_nonneg a) (by linarith) e
  have t := mul_nonneg (cos_nonneg_of_mem_Icc (show d ∈ Set.Icc (-(π/2)) (π/2) from
    ⟨by linarith,hd⟩)) (sub_nonneg.mpr q)
  have norm : (cos a - cos d)^2 + sin a ^ 2 ≤ sin d ^ 2 := by
    nlinarith [sin_sq_add_cos_sq a,sin_sq_add_cos_sq d]
  have u := unit z
  have r := sq_nonneg ((z:ℂ).re * sin a + (z:ℂ).im * (cos a - cos d))
  linear_combination norm + ((cos a - cos d)^2 + sin a ^ 2) * u + r

theorem twoWorlds (P : Torus n → Fin n → ℝ) (d r : ℝ)
    (plus : ∀ u, loss (fun _ => d) P u ≤ r)
    (minus : ∀ u, loss (fun _ => -d) P u ≤ r) : (n:ℝ) * sin d ^ 2 ≤ r := by
  let u : Torus n := fun _ => Circle.exp (π/2)
  have a := plus u
  have c := minus u
  have e : ∑ _ : Fin n, 2 * sin d ^ 2 ≤
      loss (fun _ => d) P u + loss (fun _ => -d) P u := by
    unfold loss
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    simp [future,u,Circle.coe_exp,Complex.exp_mul_I]
    nlinarith [sq_nonneg (P u i)]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  linarith

theorem hiddenDrift (n k : ℕ) (p : 0 ≤ d) (hd : d ≤ π/2) (r : ℝ) :
    robust n k d r ↔ (n:ℝ) * sin d ^ 2 ≤ r := by
  constructor
  · rintro ⟨F,P,_,_,b⟩
    exact twoWorlds P d r (b _ (by simp [abs_of_nonneg p])) (b _ (by simp [abs_of_nonneg p]))
  intro l
  let P (u : Torus n) (i : Fin n) := (u i : ℂ).re * cos d
  refine ⟨fun _ => 0,P,continuous_const,?_,?_⟩
  · intro u v a _
    funext i
    exact congrArg (fun x : ℝ => x * cos d) (congrFun a i)
  intro θ e u
  have b : loss θ P u ≤ ∑ _ : Fin n, sin d ^ 2 :=
    Finset.sum_le_sum fun i _ => pointwise p hd (u i) (θ i) (e i)
  simpa using b.trans (by simpa using l : (∑ _ : Fin n, sin d ^ 2) ≤ r)

def revealed (n k : ℕ) (d r : ℝ) :=
  ∃ F : Torus n → Fin k → ℝ, Continuous F ∧
    ∀ θ : Fin n → ℝ, (∀ i, |θ i| ≤ d) → ∃ P, respects F P ∧ ∀ u, loss θ P u ≤ r

theorem revealedDrift (h : k ≤ n) (p : 0 ≤ d) (hd : d ≤ π/2) (r : ℝ) :
    revealed n k d r ↔ ((n-k : ℕ) : ℝ) * sin d ^ 2 ≤ r := by
  constructor
  · rintro ⟨F,c,b⟩
    obtain ⟨P,e,l⟩ := b (fun _ => d) (by simp [abs_of_nonneg p])
    exact (commonRotation h d r).mp ⟨F,P,c,e,l⟩
  intro l
  obtain ⟨s,_,size⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (n := n-k) (by simp)
  obtain ⟨F,c,w⟩ := fixedSensor s size.ge
  refine ⟨F,c,fun θ e => ?_⟩
  obtain ⟨P,a,b⟩ := w θ
  refine ⟨P,a,fun u => (b u).trans ?_⟩
  have q : ∑ i ∈ s, sin (θ i)^2 ≤ ∑ _ ∈ s, sin d ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    have y := abs_le.mp (e i)
    have v : |sin (θ i)| ≤ sin d := by
      apply abs_le.mpr
      constructor
      · rw [← sin_neg]
        exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) y.1
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) hd y.2
    exact sq_le_sq.mpr (v.trans (le_abs_self _))
  apply q.trans
  simpa [size] using l

def withBit (n k : ℕ) (d r : ℝ) :=
  ∃ F : Torus n → Fin k → ℝ, Continuous F ∧ ∀ sign : Bool,
    ∃ P, respects F P ∧ ∀ u, loss (fun _ => if sign then d else -d) P u ≤ r

theorem oneBit (h : k ≤ n) (p : 0 ≤ d) (hd : d ≤ π/2) (r : ℝ) :
    withBit n k d r ↔ ((n-k : ℕ) : ℝ) * sin d ^ 2 ≤ r := by
  constructor
  · rintro ⟨F,c,b⟩
    obtain ⟨P,e,l⟩ := b true
    exact (commonRotation h d r).mp ⟨F,P,c,e,l⟩
  intro u
  obtain ⟨F,c,b⟩ := (revealedDrift h p hd r).mpr u
  exact ⟨F,c,fun sign => b _ (by cases sign <;> simp [abs_of_nonneg p])⟩

end DeepThought.DriftCost
