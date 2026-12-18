import QuarterSpeed
namespace DeepThought.QuarterNoise
open DeepThought.QuarterCircle DeepThought.QuarterSpeed Real
noncomputable section

def phase (A : M) (θ : ℝ) := ∃ r : ℝ, 0 ≤ r ∧ u A = r*cos θ ∧ v A = r*sin θ

theorem floorRadius {A : M} {c r θ : ℝ} (rows : Rows A) (cut : c ≤ A.det)
    (hu : u A = r*cos θ) (hv : v A = r*sin θ) : c ≤ r^2 := by
  have e := radius A rows
  rw [hu,hv] at e
  have h : 0 ≤ defect A := by unfold defect; positivity
  have eq : r^2 = A.det + defect A := by
    linear_combination e - r^2 * sin_sq_add_cos_sq θ
  linarith

theorem chord (A B : M) (c a b : ℝ)
    (ha : Rows A) (hb : Rows B) (ca : c ≤ A.det) (cb : c ≤ B.det)
    (pa : phase A a) (pb : phase B b) :
    4*c*(1-cos (a-b)) ≤ QuarterSpeed.sq (A-B) := by
  obtain ⟨r,hr,ra,sa⟩ := pa
  obtain ⟨s,hs,rb,sb⟩ := pb
  have cr := floorRadius ha ca ra sa
  have cs := floorRadius hb cb rb sb
  have p : c ≤ r*s := by
    rcases le_total r s with h|h
    · nlinarith [mul_le_mul_of_nonneg_left h hr]
    · nlinarith [mul_le_mul_of_nonneg_left h hs]
  have eu : u (A-B) = u A-u B := by simp [u,x,y,z]; ring
  have ev : v (A-B) = v A-v B := by simp [v,y,z]; ring
  apply le_trans _ (projection (A-B))
  rw [eu,ev,ra,sa,rb,sb]
  have eq : (r*cos a-s*cos b)^2+(r*sin a-s*sin b)^2 =
      (r-s)^2 + 2*r*s*(1-cos (a-b)) := by
    rw [cos_sub]
    linear_combination r^2 * sin_sq_add_cos_sq a + s^2 * sin_sq_add_cos_sq b
  rw [eq]
  linarith [sq_nonneg (r-s),mul_le_mul_of_nonneg_right p (sub_nonneg.mpr (cos_le_one (a-b)))]

theorem shared (A B Y : M) :
    QuarterSpeed.sq (A-B) ≤ 2*QuarterSpeed.sq (A-Y)+2*QuarterSpeed.sq (B-Y) := by
  unfold QuarterSpeed.sq
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  simp only [Matrix.sub_apply]
  nlinarith [sq_nonneg (A i j+B i j-2*Y i j)]

def fits (c δ : ℝ) (Y : M) (a : ℝ) := ∃ A : M,
  Rows A ∧ c ≤ A.det ∧ phase A a ∧ QuarterSpeed.sq (A-Y) ≤ 2*c*(sin δ)^2

theorem close {c δ a b : ℝ} {Y : M} (hc : 0 < c)
    (fa : fits c δ Y a) (fb : fits c δ Y b) : cos (2*δ) ≤ cos (a-b) := by
  obtain ⟨A,ha,ca,pa,ea⟩ := fa
  obtain ⟨B,hb,cb,pb,eb⟩ := fb
  have eq : cos (2*δ) = 1-2*sin δ^2 := by rw [cos_two_mul]; linarith [sin_sq_add_cos_sq δ]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*c)
  rw [eq]
  linarith [chord A B c a b ha hb ca cb pa pb,shared A B Y]

theorem noSkip {d t : ℝ} (hd : 0 ≤ d) (cap : d < π)
    (h : |t| < 2*π-d) (near : cos d ≤ cos t) : |t| ≤ d := by
  have e : cos |t| = cos t := by rcases le_total 0 t with p|p <;> simp [abs_of_nonneg,abs_of_nonpos,p]
  by_contra! bad
  by_cases m : |t| ≤ π
  · exact (strictAntiOn_cos ⟨hd,cap.le⟩ ⟨abs_nonneg _,m⟩ bad).not_ge (by rwa [e])
  · have k := strictAntiOn_cos ⟨hd,cap.le⟩
      (show 2*π-|t| ∈ Set.Icc (0:ℝ) π from ⟨by linarith,by linarith⟩) (by linarith)
    rw [cos_two_pi_sub,e] at k
    exact k.not_ge near

theorem sameWinding {c δ : ℝ} (hc : 0 < c) (hd : 0 ≤ δ) (cap : 2*δ < π)
    (a b : ℕ → ℝ) (Y : ℕ → M) (N : ℕ) (start : a 0 = b 0)
    (data : ∀ i ≤ N, fits c δ (Y i) (a i) ∧ fits c δ (Y i) (b i))
    (motion : ∀ i < N, |a (i+1)-a i| < π-2*δ ∧ |b (i+1)-b i| < π-2*δ)
    (ends : ∃ k : ℤ, a N - b N = k*(2*π)) : a N = b N := by
  have step (i : ℕ) (hi : i ≤ N) : |a i-b i| ≤ 2*δ := by
    induction i with
    | zero => simp [start,hd]
    | succ i ih =>
      obtain ⟨p,q⟩ := motion i hi
      have r := ih (Nat.le_of_succ_le hi)
      apply noSkip (by positivity) cap _ (close hc (data _ hi).1 (data _ hi).2)
      rw [abs_lt] at p q ⊢
      rw [abs_le] at r
      constructor <;> linarith
  have e := (step N le_rfl).trans_lt cap
  have l := abs_lt.mp e
  obtain ⟨k,h⟩ := ends
  rcases lt_trichotomy k 0 with neg|z|pos
  · have m : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_right m pi_pos.le,pi_pos]
  · rw [z] at h
    simpa [sub_eq_zero] using h
  · have m : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    linarith [mul_le_mul_of_nonneg_right m pi_pos.le,pi_pos]

def sensor (r t : ℝ) := wheel (r*cos t) 0

theorem sensorError (r t : ℝ) :
    QuarterSpeed.sq (wheel r t - sensor r t) = 2*r^2*(sin t)^2 := by
  simp [QuarterSpeed.sq,Fin.sum_univ_succ,sensor,wheel,circ]
  linear_combination (2*r^2*sin t^2/3) * (sq_sqrt (by norm_num : (0:ℝ) ≤ 3))

theorem mirror (r t : ℝ) (hr : 0 ≤ r) (cap : r ≤ 1/2) :
    fits (r^2) t (sensor r t) t ∧ fits (r^2) t (sensor r t) (-t) ∧
    (∀ i j, 0 ≤ wheel r t i j ∧ 0 ≤ wheel r (-t) i j) := by
  have h (s : ℝ) : fits (r^2) s (sensor r s) s := by
    obtain ⟨rows,p,q,d,_⟩ := wheelData r s
    exact ⟨wheel r s,rows,d.ge,⟨r,hr,p,q⟩,(sensorError r s).le⟩
  refine ⟨h t,?_,fun i j => ⟨wheelNonneg r t hr cap i j,wheelNonneg r (-t) hr cap i j⟩⟩
  simpa [fits,sensor,sin_neg,cos_neg] using h (-t)

theorem atLimit (r δ : ℝ) (hr : 0 ≤ r) (cap : r ≤ 1/2) :
    ∃ Y Z : M, fits (r^2) δ Y δ ∧ fits (r^2) δ Y (-δ) ∧
      fits (r^2) δ Z (π-δ) ∧ fits (r^2) δ Z (-(π-δ)) ∧
      (π-δ)-δ = π-2*δ ∧ -(π-δ)-(-δ) = -(π-2*δ) := by
  obtain ⟨a,b,_⟩ := mirror r δ hr cap
  obtain ⟨p,q,_⟩ := mirror r (π-δ) hr cap
  refine ⟨_,sensor r (π-δ),a,b,?_,?_,by ring,by ring⟩
  · simpa only [fits,sin_pi_sub] using p
  · simpa only [fits,sin_pi_sub] using q

end
end DeepThought.QuarterNoise
