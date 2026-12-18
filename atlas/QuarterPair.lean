import QuarterSchedule
namespace DeepThought.QuarterPair
open DeepThought.QuarterCircle DeepThought.QuarterSpeed DeepThought.QuarterNoise
open DeepThought.QuarterSchedule Real
noncomputable section

theorem offset (r m t : ℝ) :
    wheel r (m+t) - wheel (r*cos t) m = sin t • tangent r m := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [wheel,circ,tangent,sin_add,cos_add] <;> ring

theorem error (r m t : ℝ) :
    QuarterSpeed.sq (wheel r (m+t) - wheel (r*cos t) m) = 2*r^2*sin t^2 := by
  rw [offset,mul_comm,← (wheelData r m).2.2.2.2]
  simp only [QuarterSpeed.sq,Matrix.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

theorem tolerance {d h : ℝ} (cap : 2*d < 1) (ok : allowed d h) :
    sin (h*π)^2 ≤ sin (d*π)^2 := by
  obtain ⟨j,hj⟩ := ok
  let t := 2*(h*π)-j*(2*π)
  have e : |t| ≤ 2*(d*π) := by
    rw [show t = (h-j)*(2*π) by unfold t; ring,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
    linarith [mul_le_mul_of_nonneg_right hj pi_pos.le]
  have b := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by
    linarith [mul_lt_mul_of_pos_right cap pi_pos]) e
  have p : cos |t| = cos t := by rcases le_total 0 t with a|a <;> simp [abs_of_nonneg,abs_of_nonpos,a]
  rw [p,show cos t = cos (2*(h*π)) from cos_sub_int_mul_two_pi _ _] at b
  rw [sin_sq_eq_half_sub,sin_sq_eq_half_sub]
  linarith

def travelSum (L : ℕ → ℝ) (i : ℕ) := ∑ j ∈ Finset.range i, L j

theorem spare {L h : ℕ → ℝ} (step : ∀ i, h i ≤ h (i+1) ∧ h (i+1) ≤ h i + L i)
    (p : ℝ) (i : ℕ) :
    let m := fun n => min p (travelSum L n - h n)
    |(m (i+1) + h (i+1)) - (m i + h i)| ≤ L i ∧
    |(m (i+1) - h (i+1)) - (m i - h i)| ≤ L i := by
  have e : travelSum L (i+1) = travelSum L i + L i := Finset.sum_range_succ L i
  obtain ⟨a,b⟩ := step i
  dsimp only
  rw [e,abs_le,abs_le]
  grind

def wheelTrace (r d : ℝ) (L : ℕ → ℝ) (Y : ℕ → M) (N : ℕ) (w : ℤ) :=
  ∃ a : ℕ → ℝ, a 0 = 0 ∧ a N = w*(2*π) ∧
    (∀ i ≤ N, QuarterSpeed.sq (wheel r (a i) - Y i) ≤ 2*r^2*sin (d*π)^2) ∧
    ∀ i < N, |a (i+1) - a i| ≤ L i * π

theorem intermediate {r d : ℝ} {L : ℕ → ℝ} {Y : ℕ → M} {N : ℕ} {a b w : ℤ}
    (p : wheelTrace r d L Y N a) (q : wheelTrace r d L Y N b)
    (lo : a ≤ w) (hi : w ≤ b) : wheelTrace r d L Y N w := by
  obtain ⟨f,f0,fe,fp,fm⟩ := p
  obtain ⟨g,g0,ge,gp,gm⟩ := q
  let k := w-a
  have h : (0:ℝ) ≤ k := by exact_mod_cast (show 0 ≤ k by unfold k; omega)
  have e : (w:ℝ) ≤ b := by exact_mod_cast hi
  refine ⟨fun i => min (f i+k*(2*π)) (g i),?_,?_,?_,?_⟩
  · dsimp only
    rw [f0,g0,min_eq_right (by linarith [mul_nonneg h pi_pos.le])]
  · dsimp only
    unfold k
    rw [fe,ge,Int.cast_sub,min_eq_left (by linarith [mul_le_mul_of_nonneg_right e pi_pos.le])]
    ring
  · intro i he
    dsimp only
    rcases min_choice (f i+k*(2*π)) (g i) with eq|eq
    · rw [eq,show wheel r (f i+k*(2*π)) = wheel r (f i) by
        simp only [wheel,sin_add_int_mul_two_pi,cos_add_int_mul_two_pi]]
      exact fp i he
    · rw [eq]; exact gp i he
  · intro i he
    apply minimumStep _ (gm i he)
    simpa only [add_sub_add_right_eq_sub] using fm i he

def record (r d : ℝ) (L : ℕ → ℝ) (D i : ℕ) : M :=
  let h := min (reach d L i) (D:ℝ)
  let m := min ((D%2:ℕ):ℝ) (travelSum L i - h)
  wheel (r*cos (h*π)) (m*π)

theorem prescribed {d : ℝ} {L : ℕ → ℝ} (hd : 0 ≤ d) (cap : 2*d < 1)
    (hl : ∀ i, 0 ≤ L i) (r : ℝ) (N D : ℕ) (reachD : D ≤ reach d L N)
    (closure : (D:ℤ) ≤ 2*⌊travelSum L N / 2⌋) :
    ∃ (a b : ℤ), b-a = D ∧
      ∀ w : ℤ, a ≤ w → w ≤ b → wheelTrace r d L (record r d L D) N w := by
  let h := fun i => min (reach d L i) (D:ℝ)
  obtain ⟨h0,he,ok,step⟩ := clipped hd hl N D reachD
  change h 0 = 0 at h0
  change h N = D at he
  let p : ℝ := ↑(D%2)
  let m := fun i => min p (travelSum L i - h i)
  let Y := fun i => wheel (r*cos (h i*π)) (m i*π)
  let a : ℤ := -((D/2:ℕ):ℤ)
  let b : ℤ := a + D
  have m0 : m 0 = 0 := by simp [m,travelSum,h0,p]
  have me : m N = p := by
    have v : (D:ℤ) + ↑(D%2) ≤ 2*⌊travelSum L N / 2⌋ := by omega
    have u : (D:ℝ) + p ≤ 2*(⌊travelSum L N / 2⌋:ℝ) := by
      have w := Int.cast_le (R := ℝ) |>.mpr v
      push_cast at w
      exact w
    unfold m
    rw [he,min_eq_left (by linarith [Int.floor_le (travelSum L N / 2)])]
  have low : p - D = (a:ℝ)*2 := by
    unfold p a
    exact_mod_cast (show ((D%2:ℕ):ℤ) - D = -((D/2:ℕ):ℤ)*2 by omega)
  have high : p + D = (b:ℝ)*2 := by unfold b; push_cast; linarith
  refine ⟨a,b,by unfold b; omega,?_⟩
  have err (i : ℕ) := mul_le_mul_of_nonneg_left (tolerance cap (ok i))
    (by positivity : 0 ≤ 2*r^2)
  have neg : wheelTrace r d L Y N a := by
    refine ⟨fun i => (m i-h i)*π,by simp [m0,h0],?_,?_,?_⟩
    · dsimp only; rw [me,he,low]; ring
    · intro i _
      dsimp only [Y]
      rw [sub_mul,sub_eq_add_neg (m i*π),← cos_neg (h i*π),error,sin_neg,neg_sq]
      exact err i
    · intro i _
      dsimp only
      rw [← sub_mul,abs_mul,abs_of_pos pi_pos]
      exact mul_le_mul_of_nonneg_right (spare step p i).2 pi_pos.le
  have pos : wheelTrace r d L Y N b := by
    refine ⟨fun i => (m i+h i)*π,by simp [m0,h0],?_,?_,?_⟩
    · dsimp only; rw [me,he,high]; ring
    · intro i _
      dsimp only [Y]
      rw [add_mul,error]
      exact err i
    · intro i _
      dsimp only
      rw [← sub_mul,abs_mul,abs_of_pos pi_pos]
      exact mul_le_mul_of_nonneg_right (spare step p i).1 pi_pos.le
  exact fun _ => intermediate neg pos

theorem realize {d : ℝ} {L : ℕ → ℝ} (hd : 0 ≤ d) (cap : 2*d < 1)
    (hl : ∀ i, 0 ≤ L i) (r : ℝ) (N D : ℕ) (reachD : D ≤ reach d L N)
    (closure : (D:ℤ) ≤ 2*⌊travelSum L N / 2⌋) :
    ∃ (Y : ℕ → M) (a b : ℤ), b-a = D ∧
      ∀ w : ℤ, a ≤ w → w ≤ b → wheelTrace r d L Y N w := by
  exact ⟨record r d L D,prescribed hd cap hl r N D reachD closure⟩

theorem valid {r d : ℝ} {L : ℕ → ℝ} {N : ℕ} {Y : ℕ → M} {w : ℤ}
    (hr : 0 < r) (small : r ≤ 1/2) (h : wheelTrace r d L Y N w) :
    accepts (r^2) (d*π) 0 (fun i => L i * π) Y N w ∧
    ∀ t, (∀ i j, 0 ≤ wheel r t i j) ∧ Rows (wheel r t) ∧ (wheel r t).det = r^2 := by
  obtain ⟨a,h0,he,e,s⟩ := h
  constructor
  · refine ⟨a,h0,by simpa using he,?_,s⟩
    intro i hi
    obtain ⟨rows,p,q,b,_⟩ := wheelData r (a i)
    exact ⟨_,rows,b.ge,⟨r,hr.le,p,q⟩,e i hi⟩
  · intro t
    exact ⟨wheelNonneg r t hr.le small,(wheelData r t).1,(wheelData r t).2.2.2.1⟩

end
end DeepThought.QuarterPair
