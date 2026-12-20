import LagDepth

namespace DeepThought.LagBand
open DeepThought.LagContrast DeepThought.LagDepth
noncomputable section

def train (u : List ℝ) := u.flatMap (fun x => [-x,0,x])
def record (m : ℕ) (u : List ℝ) := train u ++ List.replicate (2*m) (0 : ℝ)

lemma zeros (r : ℝ) (m : ℕ) : response r (List.replicate m 0) = 0 := by
  induction m with
  | zero => simp [response]
  | succ m ih => simpa [List.replicate_succ,response] using ih

lemma pulse (r x : ℝ) : response r [-x,0,x] = (1-r^2)*x := by
  simp [response]
  ring

lemma bound (u : List ℝ) (hu : ∀ x ∈ u, |x| ≤ 1) {r : ℝ} (hr : |r| ≤ 1) :
    |response r (train u)| ≤ u.length * (1-r^2) := by
  have hp : 0 ≤ 1-r^2 := by nlinarith [sq_abs r, abs_nonneg r]
  induction u with
  | nil => simp [train,response]
  | cons x u ih =>
    have hb := ih (fun a ha => hu a (by simp [ha]))
    have hx := hu x (by simp)
    rw [show train (x::u) = [-x,0,x] ++ train u by simp [train], join, pulse]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_pow, abs_mul, abs_of_nonneg hp, List.length_cons, Nat.cast_succ]
    have he := mul_le_mul (pow_le_one₀ (abs_nonneg r) hr (n := (train u).length))
      (mul_le_of_le_one_right hp hx) (mul_nonneg hp (abs_nonneg x)) zero_le_one
    linarith

lemma envelope (m : ℕ) {t : ℝ} (ht : 0 ≤ t) (hs : t ≤ 1) :
    (m+1 : ℝ)*t^m*(1-t) ≤ 1-t^(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := mul_le_mul_of_nonneg_left ih ht
    have d := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr
      (pow_le_one₀ ht hs : t^(m+1) ≤ 1))
    rw [Nat.cast_succ, pow_succ t (m+1), pow_succ t m] at *
    linarith only [h,d]

theorem uniform (m : ℕ) (u : List ℝ) (hu : ∀ x ∈ u, |x| ≤ 1) {r : ℝ} (hr : |r| ≤ 1) :
    |response r (record m u)| ≤ (u.length : ℝ)/(m+1) := by
  have hs : r^2 ≤ 1 := by nlinarith [sq_abs r, abs_nonneg r]
  have h := envelope m (sq_nonneg r) hs
  have e : (m+1 : ℝ)*(r^2)^m*(1-r^2) ≤ 1 := by
    linarith [pow_nonneg (sq_nonneg r) (m+1)]
  rw [record, join, zeros, add_zero, List.length_replicate, pow_mul,
    abs_mul, abs_of_nonneg (pow_nonneg (sq_nonneg r) m)]
  apply (le_div_iff₀ (by positivity : (0:ℝ) < m+1)).mpr
  calc
    _ ≤ (r^2)^m * (u.length * (1-r^2)) * (m+1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (bound u hu hr)
        (by positivity)) (by positivity)
    _ = u.length * ((m+1 : ℝ)*(r^2)^m*(1-r^2)) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) e

lemma balanced (u : List ℝ) : response 1 (train u) = 0 := by
  induction u with
  | nil => simp [train,response]
  | cons x u ih =>
    rw [show train (x::u) = [-x,0,x] ++ train u by simp [train], join, pulse, ih]
    ring

def resetRead (i : ℕ) (w : List ℝ) := response 1 (w.drop i)

theorem address (p : List ℝ) : (train p).length = 3*p.length := by
  induction p with
  | nil => simp [train]
  | cons x p ih =>
    rw [show train (x::p) = [-x,0,x] ++ train p by simp [train], List.length_append, ih]
    simp
    omega

theorem recover (m : ℕ) (p s : List ℝ) (x : ℝ) :
    resetRead (3*p.length + 2) (record m (p ++ x::s)) = x := by
  have h : record m (p ++ x::s) = (train p ++ [-x,0]) ++
      ([x] ++ train s ++ List.replicate (2*m) 0) := by simp [record, train]
  rw [resetRead, h, ← address p, show (train p).length + 2 = (train p ++ [-x,0]).length by simp,
    List.drop_left, join, zeros, join, balanced]
  simp [response]

def compatible (m : ℕ) (u : List ℝ) (curve : ℝ → ℝ) (ε : ℝ) :=
  ∀ r : ℝ, |r| ≤ 1 → |response r (record m u) - curve r| ≤ ε

theorem obstruction (m : ℕ) (p s : List ℝ)
    (hp : ∀ x ∈ p, |x| ≤ 1) (hs : ∀ x ∈ s, |x| ≤ 1)
    (ε : ℝ) (he : ((p.length : ℝ)+s.length+1)/(m+1) ≤ ε)
    (decoder : (ℝ → ℝ) → ℝ) :
    ∃ x : ℝ, |x| = 1 ∧ compatible m (p ++ x::s) (fun _ => 0) ε ∧
      1 ≤ |decoder (fun _ => 0) - x| := by
  have bad : ∃ x : ℝ, |x| = 1 ∧ 1 ≤ |decoder (fun _ => 0) - x| := by
    by_cases h : 0 ≤ decoder (fun _ => 0)
    · exact ⟨-1, by norm_num, le_trans (by linarith) (le_abs_self _)⟩
    · exact ⟨1, abs_one, le_trans (by linarith) (neg_le_abs _)⟩
  obtain ⟨x,hx,hbad⟩ := bad
  refine ⟨x,hx,?_,hbad⟩
  intro r hr
  rw [sub_zero]
  have hb : ∀ a ∈ p ++ x::s, |a| ≤ 1 := by
    intro a ha
    simp only [List.mem_append, List.mem_cons] at ha
    rcases ha with h | rfl | h
    · exact hp a h
    · exact hx.le
    · exact hs a h
  refine (uniform m _ hb hr).trans ?_
  simpa [← add_assoc] using he

end
end DeepThought.LagBand
