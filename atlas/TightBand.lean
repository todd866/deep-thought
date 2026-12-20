import HorizonHints
noncomputable section
namespace DeepThought.TightBand
open PhaseRank PhaseForecast SharedForecast HorizonHints Real
variable {n k m : ℕ}

def rate (L : ℕ) (i : Fin n) : ℝ := 2 * π * L + π / 2 / 8^i.val
def time (L : ℕ) (j : Fin n) : ℝ := 4 * (L:ℝ) * 8^n + 8^j.val
def turn (L : ℕ) (j i : Fin n) := rate L i * time L j

theorem rates (L : ℕ) (i : Fin n) :
    2 * π * L < rate L i ∧ rate L i ≤ 2 * π * L + π/2 := by
  unfold rate
  constructor
  · exact lt_add_of_pos_right _ (by positivity)
  exact add_le_add_right (div_le_self (by positivity) (one_le_pow₀ (by norm_num))) _

theorem times (L : ℕ) (j : Fin n) :
    4 * (L:ℝ) * 8^n < time L j ∧ time L j ≤ 4 * (L:ℝ) * 8^n + 8^n := by
  unfold time
  constructor
  · exact lt_add_of_pos_right _ (by positivity)
  exact add_le_add_right (pow_le_pow_right₀ (by norm_num) j.isLt.le) _

theorem cycles (L : ℕ) (j i : Fin n) :
    ∃ d : ℕ, turn L j i = angle j i + d * (2 * π) := by
  refine ⟨L * (4 * L * 8^n + 8^j.val) + L * 8^(n-i.val),?_⟩
  unfold turn rate time angle
  push_cast
  have p : (8:ℝ)^n = 8^i.val * 8^(n-i.val) := by
    rw [← pow_add,Nat.add_sub_of_le i.isLt.le]
  rw [p]
  field_simp
  ring

theorem same (L : ℕ) (j i : Fin n) : sin (turn L j i) = sin (angle j i) := by
  obtain ⟨d,e⟩ := cycles L j i
  rw [e,sin_add_nat_mul_two_pi]

theorem identical (L : ℕ) (j : Fin n) (u : Torus n) :
    future (turn L j) u = future (angle j) u := by
  funext i
  obtain ⟨d,e⟩ := cycles L j i
  unfold future
  rw [e,sin_add_nat_mul_two_pi,cos_add_nat_mul_two_pi]

def menu (L n k m : ℕ) (r : ℝ) :=
  ∃ groups : Fin m → Finset (Fin n), (∀ j, ∃ a, j ∈ groups a) ∧
    ∀ a, shared (fun j : groups a => turn L j.val) k (fun _ => r)

theorem trade (L : ℕ) (h : k ≤ n) (r : ℝ) (lo : 1/25 ≤ r) (hi : r < 1) :
    menu L n k m r ↔ n ≤ m*k := by
  rw [← tradeoff h r lo hi]
  have e (s : Finset (Fin n)) :
      shared (fun j : s => turn L j.val) k (fun _ => r) ↔ serves s k r := by
    unfold serves
    rw [SharedForecast.exact h,SharedForecast.exact h]
    simp only [same]
  unfold menu covered
  simp only [e]

def drift (L : ℕ) (j : Fin n) := π / 2 / time L j
def perturbed (L : ℕ) (j i : Fin n) :=
  (rate L i + if i < j then drift L j else 0) * time L j

theorem tiny (L : ℕ) (h : 0 < L) (j : Fin n) :
    0 < drift L j ∧ drift L j < π / (8 * (L:ℝ) * 8^n) := by
  have a := (times L j).1
  have b : 0 < time L j := lt_trans (by positivity) a
  unfold drift
  constructor
  · positivity
  apply lt_of_lt_of_eq (div_lt_div_of_pos_left (by positivity : 0 < π/2)
    (by positivity : 0 < 4 * (L:ℝ) * 8^n) a)
  field_simp
  ring

theorem aligned (L : ℕ) (j i : Fin n) (h : i ≤ j) :
    sin (perturbed L j i)^2 = 1 := by
  rcases h.eq_or_lt with h|h
  · subst i
    simpa [perturbed,turn] using ((congrArg (fun x : ℝ => x^2) (same L j j)).trans (hit j))
  have p : 0 < time L j := by unfold time; positivity
  have e : perturbed L j i = turn L j i + π/2 := by
    unfold perturbed turn drift
    rw [ite_eq_left h,add_mul,div_mul_cancel₀ _ p.ne']
  have a := sin_sq_add_cos_sq (turn L j i)
  rw [same,fast i j h] at a
  rw [e,sin_add_pi_div_two]
  linarith

theorem fragile (L : ℕ) (j : Fin n) (last : ∀ i, i ≤ j) (h : k ≤ n) (r : ℝ) :
    possible (turn L j) 1 (1/25) ∧
    (possible (perturbed L j) k r ↔ ((n-k : ℕ) : ℝ) ≤ r) := by
  constructor
  · apply upper _ _ (Finset.univ.erase j)
    · simp
    simp only [same]
    exact tail _ _ (Finset.notMem_erase _ _)
  rw [exactRisk h]
  have a (i : Fin n) := aligned L j i (last i)
  simp only [a,Finset.sum_const,nsmul_eq_mul,mul_one]
  constructor
  · rintro ⟨s,l,b⟩
    exact le_trans (Nat.cast_le.mpr l) b
  intro b
  obtain ⟨s,_,e⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (n := n-k) (by simp)
  exact ⟨s,e.ge,by rwa [e]⟩

end DeepThought.TightBand
