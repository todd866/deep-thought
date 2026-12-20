import FullPhase
noncomputable section
namespace DeepThought.PhaseForecast
open PhaseRank PhaseFeedback Real
variable {k n : ℕ}

def future (θ : Fin n → ℝ) (u : Torus n) (i : Fin n) :=
  (u i : ℂ).re * cos (θ i) - (u i : ℂ).im * sin (θ i)

def loss (θ : Fin n → ℝ) (P : Torus n → Fin n → ℝ) (u : Torus n) :=
  ∑ i, (future θ u i - P u i)^2

def respects (F : Torus n → Fin k → ℝ) (P : Torus n → Fin n → ℝ) :=
  ∀ u v, first n (coords u) = first n (coords v) → F u = F v → P u = P v

def possible (θ : Fin n → ℝ) (k : ℕ) (r : ℝ) :=
  ∃ (F : Torus n → Fin k → ℝ) (P : Torus n → Fin n → ℝ),
    Continuous F ∧ respects F P ∧ ∀ u, loss θ P u ≤ r

theorem rotation (θ : Fin n → ℝ) (u : Torus n) (i : Fin n) :
    future θ u i = ((u i * Circle.exp (θ i) : Circle) : ℂ).re := by
  simp [future,Circle.coe_exp,Complex.mul_re,Complex.exp_re,Complex.exp_im]

theorem unit (z : Circle) : (z:ℂ).re^2 + (z:ℂ).im^2 = 1 := by
  simpa [Complex.normSq_apply,pow_two] using
    (show Complex.normSq (z:ℂ) = 1 by simp [Complex.normSq_eq_norm_sq])

theorem pairBound (θ : Fin n → ℝ) (r : ℝ) (P : Torus n → Fin n → ℝ)
    (u v : Torus n) (s : Finset (Fin n)) (a : first n (coords u) = first n (coords v))
    (eq : P u = P v) (o : ∀ i ∈ s, u i = -v i) (b : ∀ w, loss θ P w ≤ r) :
    ∑ i ∈ s, sin (θ i)^2 ≤ r := by
  let E (w : Torus n) (i : Fin n) := (future θ w i - P w i)^2
  have bound (w : Torus n) : ∑ i ∈ s, E w i ≤ r :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (by intro i _ _; exact sq_nonneg _)) (b w)
  have pair : ∑ i ∈ s, 2 * sin (θ i)^2 ≤ ∑ i ∈ s, (E u i + E v i) := by
    apply Finset.sum_le_sum
    intro i hi
    have same : (u i : ℂ).re = (v i : ℂ).re := congrFun a i
    rw [o i hi,Circle.coe_neg,Complex.neg_re] at same
    have z : (v i : ℂ).re = 0 := by linarith
    have y := unit (v i)
    rw [z] at y
    have q : (v i : ℂ).im^2 = 1 := by linarith
    unfold E future
    rw [o i hi,Circle.coe_neg,Complex.neg_re,Complex.neg_im,z,eq]
    nlinarith [congrArg (fun t : ℝ => t * sin (θ i)^2) q,sq_nonneg (P v i)]
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at pair
  linarith [bound u,bound v]

theorem lower (h : k ≤ n) (θ : Fin n → ℝ) (r : ℝ) (ok : possible θ k r) :
    ∃ s : Finset (Fin n), n-k ≤ s.card ∧ ∑ i ∈ s, sin (θ i)^2 ≤ r := by
  obtain ⟨F,P,c,d,b⟩ := ok
  obtain ⟨u,v,a,e,s,l,o⟩ := (FullPhase.exactCount h (n-k)).mpr le_rfl F c
  exact ⟨s,l,pairBound θ r P u v s a (d u v a e) o b⟩

theorem fixedSensor (s : Finset (Fin n)) (l : n-k ≤ s.card) :
    ∃ F : Torus n → Fin k → ℝ, Continuous F ∧ ∀ θ : Fin n → ℝ,
      ∃ P, respects F P ∧ ∀ u, loss θ P u ≤ ∑ i ∈ s, sin (θ i)^2 := by
  have size : Fintype.card (↥(sᶜ : Finset (Fin n))) ≤ Fintype.card (Fin k) := by
    rw [Fintype.card_coe,Finset.card_compl,Fintype.card_fin,Fintype.card_fin]
    omega
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le size
  let F (u : Torus n) (t : Fin k) :=
    ∑ i : ↥(sᶜ : Finset (Fin n)), if j i = t then (u i.val : ℂ).im else 0
  refine ⟨F,?_,?_⟩
  · apply continuous_pi
    intro t
    unfold F
    apply continuous_finsetSum
    intro i _
    by_cases a : j i = t <;> simp [a] <;> fun_prop
  intro θ
  let P (u : Torus n) (i : Fin n) :=
    if i ∈ s then (u i : ℂ).re * cos (θ i) else future θ u i
  refine ⟨P,?_,?_⟩
  · intro u v a e
    funext i
    have x : (u i : ℂ).re = (v i : ℂ).re := congrFun a i
    by_cases m : i ∈ s
    · simp [P,m,x]
    let t : ↥(sᶜ : Finset (Fin n)) := ⟨i,Finset.mem_compl.mpr m⟩
    have y : (u i : ℂ).im = (v i : ℂ).im := by
      simpa [F,j.injective.eq_iff,t] using congrFun e (j t)
    simp [P,m,future,x,y]
  intro u
  unfold loss
  rw [← Finset.sum_subset (Finset.subset_univ s) (by
    intro i _ m
    simp [P,m])]
  apply Finset.sum_le_sum
  intro i hi
  simp only [P,hi,ite_true,future]
  rw [sub_right_comm,sub_self,zero_sub,neg_sq,mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (by linarith [unit (u i),sq_nonneg (u i : ℂ).re])

theorem upper (θ : Fin n → ℝ) (r : ℝ) (s : Finset (Fin n))
    (l : n-k ≤ s.card) (b : ∑ i ∈ s, sin (θ i)^2 ≤ r) : possible θ k r := by
  obtain ⟨F,c,q⟩ := fixedSensor s l
  obtain ⟨P,d,w⟩ := q θ
  exact ⟨F,P,c,d,fun u => (w u).trans b⟩

theorem exactRisk (h : k ≤ n) (θ : Fin n → ℝ) (r : ℝ) :
    possible θ k r ↔ ∃ s : Finset (Fin n), n-k ≤ s.card ∧ ∑ i ∈ s, sin (θ i)^2 ≤ r :=
  ⟨lower h θ r,fun ⟨s,l,b⟩ => upper θ r s l b⟩

theorem commonRotation (h : k ≤ n) (t r : ℝ) :
    possible (fun _ : Fin n => t) k r ↔ ((n-k : ℕ) : ℝ) * sin t ^ 2 ≤ r := by
  rw [exactRisk h]
  constructor
  · rintro ⟨s,l,b⟩
    simp only [Finset.sum_const,nsmul_eq_mul] at b
    exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast l) (sq_nonneg _)) b
  intro b
  obtain ⟨s,_,e⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (n := n-k) (by simp)
  exact ⟨s,e.ge,by simpa only [Finset.sum_const,nsmul_eq_mul,e] using b⟩

theorem quarter (h : k ≤ n) (r : ℝ) :
    possible (fun _ : Fin n => π/2) k r ↔ ((n-k : ℕ) : ℝ) ≤ r := by
  simp [commonRotation h]

end DeepThought.PhaseForecast
