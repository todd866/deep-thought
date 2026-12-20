import PhaseForecast
noncomputable section
namespace DeepThought.SharedForecast
open PhaseRank PhaseFeedback PhaseForecast Real
variable {k n : ℕ} {T : Type*}

/-- A single observer is fixed before the requested forecast horizon is known. -/
def shared (θ : T → Fin n → ℝ) (k : ℕ) (r : T → ℝ) :=
  ∃ F : Torus n → Fin k → ℝ, Continuous F ∧
    ∀ t, ∃ P, respects F P ∧ ∀ u, loss (θ t) P u ≤ r t

theorem exact (h : k ≤ n) (θ : T → Fin n → ℝ) (r : T → ℝ) :
    shared θ k r ↔ ∃ s : Finset (Fin n), n-k ≤ s.card ∧
      ∀ t, ∑ i ∈ s, sin (θ t i)^2 ≤ r t := by
  constructor
  · rintro ⟨F,c,q⟩
    obtain ⟨u,v,a,e,s,l,o⟩ := (FullPhase.exactCount h (n-k)).mpr le_rfl F c
    refine ⟨s,l,fun t => ?_⟩
    obtain ⟨P,d,b⟩ := q t
    exact pairBound _ _ P u v s a (d u v a e) o b
  rintro ⟨s,l,b⟩
  obtain ⟨F,c,q⟩ := fixedSensor s l
  refine ⟨F,c,fun t => ?_⟩
  obtain ⟨P,d,w⟩ := q (θ t)
  exact ⟨P,d,fun u => (w u).trans (b t)⟩

theorem exposed (h : k < n) (θ : T → Fin n → ℝ)
    (hit : ∀ i, ∃ t, sin (θ t i)^2 = 1) (r : T → ℝ)
    (ok : shared θ k r) : ∃ t, 1 ≤ r t := by
  obtain ⟨s,l,b⟩ := (exact h.le θ r).mp ok
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  obtain ⟨t,e⟩ := hit i
  refine ⟨t,?_⟩
  rw [← e]
  exact le_trans (Finset.single_le_sum (f := fun j => sin (θ t j)^2)
    (fun j _ => sq_nonneg _) hi) (b t)

theorem allTimes (h : k ≤ n) (ω : Fin n → ℝ) (pos : ∀ i, 0 < ω i)
    (r : ℝ) (hr : 0 ≤ r) (small : r < 1) :
    shared (fun (t : Set.Ici (0:ℝ)) i => ω i * t.val) k (fun _ => r) ↔ k = n := by
  constructor
  · intro ok
    by_contra ne
    have hit (i : Fin n) : ∃ t : Set.Ici (0:ℝ), sin (ω i * t.val)^2 = 1 := by
      have p := pos i
      refine ⟨⟨(π/2) / ω i,show 0 ≤ (π/2) / ω i by positivity⟩,?_⟩
      change sin (ω i * ((π/2) / ω i))^2 = 1
      rw [mul_div_cancel₀ _ p.ne',sin_pi_div_two,one_pow]
    obtain ⟨_,bad⟩ := exposed (lt_of_le_of_ne h ne) _ hit _ ok
    exact small.not_ge bad
  intro e
  exact (exact h _ _).mpr ⟨∅,by simp [e],by simp [hr]⟩

/-- Two positive frequencies on one clock, observed at two different times. -/
def schedule (m : ℕ) (late : Bool) (i : Fin 2) : ℝ :=
  (if i = 0 then 1 else 1 / (2 * (m:ℝ))) * (if late then (m:ℝ) * π else π/2)

theorem gap (ε : ℝ) (p : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ (∀ t, possible (schedule m t) 1 ε) ∧
      ∀ r : ℝ, shared (schedule m) 1 (fun _ => r) ↔ 1 ≤ r := by
  have a := Real.sqrt_pos.mpr p
  obtain ⟨m,hm⟩ := exists_nat_gt (π / (4 * Real.sqrt ε))
  have q : 0 < (m:ℝ) := lt_trans (by positivity) hm
  have first : schedule m false 1 = π / (4 * m) := by
    norm_num [schedule]
    ring
  have second : schedule m true 1 = π/2 := by
    norm_num [schedule]
    field_simp
  refine ⟨m,by exact_mod_cast q,?_,?_⟩
  · intro t
    cases t
    · apply upper _ _ ({1} : Finset (Fin 2)) (by simp)
      rw [Finset.sum_singleton,first]
      have l := (div_lt_iff₀ (by positivity : 0 < 4 * Real.sqrt ε)).mp hm
      have y : π / (4 * (m:ℝ)) < Real.sqrt ε :=
        (div_lt_iff₀ (by positivity)).mpr (by linarith)
      have u : |sin (π / (4 * (m:ℝ)))| ≤ |π / (4 * (m:ℝ))| := Real.abs_sin_le_abs
      rw [abs_of_pos (by positivity : 0 < π / (4 * (m:ℝ)))] at u
      rw [← Real.sq_sqrt p.le]
      exact sq_le_sq.mpr (by rw [abs_of_pos a]; exact u.trans y.le)
    · apply upper _ _ ({0} : Finset (Fin 2)) (by simp)
      simpa [schedule,Real.sin_nat_mul_pi] using p.le
  intro r
  constructor
  · intro ok
    have hit (i : Fin 2) : ∃ t, sin (schedule m t i)^2 = 1 := by
      fin_cases i
      · exact ⟨false,by simp [schedule]⟩
      · exact ⟨true,by change sin (schedule m true 1)^2 = 1; rw [second,sin_pi_div_two,one_pow]⟩
    exact (exposed (by decide : 1 < 2) _ hit _ ok).choose_spec
  intro l
  apply (exact (by decide : 1 ≤ 2) _ _).mpr
  refine ⟨{0},by simp,fun t => ?_⟩
  rw [Finset.sum_singleton]
  apply le_trans _ l
  nlinarith [Real.sin_sq_add_cos_sq (schedule m t 0), sq_nonneg (cos (schedule m t 0))]

end DeepThought.SharedForecast
