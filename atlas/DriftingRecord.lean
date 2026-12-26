import Mathlib
namespace DeepThought.DriftingRecord
open Real Finset
noncomputable section

@[ext] structure Carrier where
  x : ℝ
  y : ℝ
  z : ℝ
  w : ℝ

def sample (a : ℝ) (s : Carrier) := s.z * cos a + s.w * sin a
def record (a : ℝ) (s : Carrier) := (s.x, s.y, sample a s)

theorem quarter (s : Carrier) : sample (π/2) s = s.w := by simp [sample]
theorem half (s : Carrier) : sample π s = -s.z := by simp [sample]

theorem recover_w (a b : ℝ) (s : Carrier) :
    cos a * sample b s - cos b * sample a s = sin (b-a) * s.w := by
  rw [sin_sub]; unfold sample; ring

theorem recover_z (a b : ℝ) (s : Carrier) :
    sin b * sample a s - sin a * sample b s = sin (b-a) * s.z := by
  rw [sin_sub]; unfold sample; ring

theorem two_views (a b : ℝ) :
    Function.Injective (fun s => (record a s, record b s)) ↔ sin (b-a) ≠ 0 := by
  constructor
  · intro inj h
    let p : Carrier := ⟨0,0,-sin a,cos a⟩
    let q : Carrier := ⟨0,0,0,0⟩
    have e : p = q := by
      apply inj
      simp [record,sample,p,q]
      rw [sin_sub] at h
      constructor <;> linarith
    have u : -sin a = 0 := congrArg Carrier.z e
    have v : cos a = 0 := congrArg Carrier.w e
    nlinarith [sin_sq_add_cos_sq a]
  · intro h s t eq
    simp only [record,Prod.mk.injEq] at eq
    obtain ⟨⟨x,y,p⟩,_,_,q⟩ := eq
    apply Carrier.ext x y
    · apply mul_left_cancel₀ h
      rw [← recover_z,← recover_z,p,q]
    · apply mul_left_cancel₀ h
      rw [← recover_w,← recover_w,p,q]

theorem alias_forever (n : ℕ) (s : Carrier) :
    sample (n*π) s = s.z * cos (n*π) := by simp [sample,Real.sin_nat_mul_pi]

theorem independent_of_turns (a : ℝ) (n : ℕ) :
    sin (a+n*(2*π)) = sin a := Real.sin_add_nat_mul_two_pi a n

-- Entries of the averaged (z,w) block of the projection Gram matrix.
variable {I : Type} [Fintype I] (p a : I → ℝ)
def A := ∑ i, p i * cos (a i)^2
def B := ∑ i, p i * (cos (a i)*sin (a i))
def C := ∑ i, p i * sin (a i)^2
def U := ∑ i, p i * cos (2*a i)
def V := ∑ i, p i * sin (2*a i)
def coherence := U p a ^ 2 + V p a ^ 2
def participation := (2+A p a+C p a)^2 /
  (2 + A p a ^ 2 + 2 * B p a ^ 2 + C p a ^ 2)

theorem trace_one (norm : ∑ i, p i = 1) : A p a + C p a = 1 := by
  unfold A C
  rw [← sum_add_distrib,← norm]
  exact sum_congr rfl fun i _ => by rw [← mul_add,add_comm,sin_sq_add_cos_sq,mul_one]

theorem doubled : U p a = A p a - C p a ∧ V p a = 2 * B p a := by
  unfold A B C U V
  rw [← sum_sub_distrib,mul_sum]
  constructor
  · exact sum_congr rfl fun i _ => by rw [cos_two_mul']; ring
  · exact sum_congr rfl fun i _ => by rw [sin_two_mul]; ring

theorem gram (norm : ∑ i, p i = 1) :
    participation p a = 18 / (5 + coherence p a) := by
  have e := trace_one p a norm
  have v : 2 + A p a ^ 2 + 2 * B p a ^ 2 + C p a ^ 2 =
      (5 + coherence p a)/2 := by
    unfold coherence
    rw [(doubled p a).1,(doubled p a).2]
    nlinarith [congrArg (fun x : ℝ => x^2) e]
  unfold participation
  rw [v,add_assoc,e,div_div_eq_mul_div]
  ring

theorem spread (norm : ∑ i, p i = 1) :
    (∑ i, p i * ((cos (2*a i) - U p a)^2 + (sin (2*a i) - V p a)^2)) =
      1 - coherence p a := by
  have aux (i : I) :
      p i * ((cos (2*a i) - U p a)^2 + (sin (2*a i) - V p a)^2) =
      p i * (1 + coherence p a) - p i * cos (2*a i) * (2*U p a) -
      p i * sin (2*a i) * (2*V p a) := by
    unfold coherence
    linear_combination p i * sin_sq_add_cos_sq (2*a i)
  simp_rw [aux]
  rw [sum_sub_distrib,sum_sub_distrib,← sum_mul,← sum_mul,← sum_mul,norm]
  unfold coherence U V
  ring

theorem bounds (norm : ∑ i, p i = 1) (pos : ∀ i, 0 ≤ p i) :
    3 ≤ participation p a ∧ participation p a ≤ 18/5 := by
  have lo : 0 ≤ coherence p a := by unfold coherence; positivity
  have hi : 0 ≤ 1 - coherence p a := by
    rw [← spread p a norm]
    exact sum_nonneg fun i _ => mul_nonneg (pos i) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [gram p a norm]
  have d : 0 < 5 + coherence p a := by linarith
  rw [le_div_iff₀ d,div_le_iff₀ d]
  constructor <;> linarith

theorem two_readings (b : ℝ) :
    participation (fun _ : Bool => 1/2) (fun i => if i then b else 0) =
      18 / (5 + cos b ^ 2) := by
  rw [gram _ _ (by simp)]
  have h : coherence (fun _ : Bool => 1/2) (fun i => if i then b else 0) = cos b ^ 2 := by
    simp [coherence,U,V]
    nlinarith [sin_sq_add_cos_sq (2*b),cos_two_mul b]
  rw [h]

theorem drift_returns (δ : ℝ) (h : δ ≠ 0) :
    Function.Injective (fun s => (record 0 s, record (δ*(π/(2*δ))) s)) ∧
    ¬Function.Injective (fun s => (record 0 s, record (δ*(π/δ)) s)) := by
  rw [two_views,two_views,show δ*(π/(2*δ)) = π/2 by field_simp,
    show δ*(π/δ) = π by field_simp]
  simp

-- Composite 12 drifts against the particular product 2*3 despite
-- remaining in the original log-frequency span.
theorem composite_drift :
    log 12 - (log 2 + log 3) = log 2 ∧ log 2 > 0 ∧
    log 6 - (log 2 + log 3) = 0 ∧ log 14 - log 2 = log 7 := by
  have h (x y : ℝ) (a : x ≠ 0) (b : y ≠ 0) := log_mul a b
  rw [show (12:ℝ) = 2*6 by norm_num, h 2 6 (by norm_num) (by norm_num),
    show (6:ℝ) = 2*3 by norm_num,h 2 3 (by norm_num) (by norm_num),
    show (14:ℝ) = 2*7 by norm_num,h 2 7 (by norm_num) (by norm_num)]
  have pos := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  refine ⟨by ring,pos,by ring,by ring⟩

theorem fractional_iff (b : ℝ) :
    3 < participation (fun _ : Bool => 1/2) (fun i => if i then b else 0) ↔
    Function.Injective (fun s => (record 0 s, record b s)) := by
  rw [two_readings,two_views,sub_zero,lt_div_iff₀ (by positivity : 0 < 5 + cos b ^ 2)]
  constructor
  · intro lt h
    nlinarith [sin_sq_add_cos_sq b]
  · intro h
    nlinarith [sin_sq_add_cos_sq b,sq_pos_of_ne_zero h]

-- If the first view is exact, only the second reading carries error e.
theorem amplification (b e : ℝ) (s : Carrier) (h : sin b ≠ 0) :
    |((sample b s + e) - sample 0 s * cos b) / sin b - s.w| = |e| / |sin b| := by
  rw [← abs_div]
  congr 1
  simp only [sample,cos_zero,sin_zero,mul_zero,add_zero,mul_one]
  field_simp
  ring

-- Arbitrarily slow nonzero drift, with a fixed integer frequency relation.
theorem slow_dependent (n : ℕ) (hn : 0 < n) :
    let base := log 2 + log 3
    let extra := base + log 2 / n
    base < extra ∧ n * extra = ((n:ℝ)+1)*log 2 + n*log 3 := by
  dsimp
  have p := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have nz : (n:ℝ) ≠ 0 := by positivity
  constructor
  · exact lt_add_of_pos_right _ (by positivity)
  · field_simp
    ring

end
end DeepThought.DriftingRecord
