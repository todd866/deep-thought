import QuarterNoise
namespace DeepThought.QuarterSchedule
open DeepThought.QuarterCircle DeepThought.QuarterNoise Real
noncomputable section

def accepts (c δ start : ℝ) (L : ℕ → ℝ) (Y : ℕ → M) (N : ℕ) (w : ℤ) :=
  ∃ a : ℕ → ℝ, a 0 = start ∧ a N = start + w*(2*π) ∧
    (∀ i ≤ N, fits c δ (Y i) (a i)) ∧
    ∀ i < N, |a (i+1)-a i| ≤ L i

theorem shiftFit {c δ a : ℝ} {Y : M} (fa : fits c δ Y a) (k : ℤ) :
    fits c δ Y (a + k*(2*π)) := by
  obtain ⟨A,rows,cut,⟨r,hr,p,q⟩,err⟩ := fa
  exact ⟨A,rows,cut,⟨r,hr,by rwa [cos_add_int_mul_two_pi],
    by rwa [sin_add_int_mul_two_pi]⟩,err⟩

theorem minimumStep {a b x y L : ℝ} (p : |a-b| ≤ L) (q : |x-y| ≤ L) :
    |min a x - min b y| ≤ L := by
  rw [abs_le] at p q ⊢
  grind

theorem interval {c δ start : ℝ} {L : ℕ → ℝ} {Y : ℕ → M} {N : ℕ} {u v w : ℤ}
    (p : accepts c δ start L Y N u) (q : accepts c δ start L Y N v)
    (lo : u ≤ w) (hi : w ≤ v) : accepts c δ start L Y N w := by
  obtain ⟨a,a0,ae,ha,ma⟩ := p
  obtain ⟨b,b0,be,hb,mb⟩ := q
  let k := w-u
  have h : (0:ℝ) ≤ k := by exact_mod_cast (show 0 ≤ k by unfold k; omega)
  have f : (w:ℝ) ≤ v := by exact_mod_cast hi
  refine ⟨fun i => min (a i + k*(2*π)) (b i),?_,?_,?_,?_⟩
  · dsimp only
    rw [a0,b0,min_eq_right (by linarith [mul_nonneg h pi_pos.le])]
  · dsimp only
    unfold k
    rw [ae,be,Int.cast_sub]
    rw [min_eq_left (by linarith [mul_le_mul_of_nonneg_right f pi_pos.le])]
    ring
  · intro i he
    dsimp only
    rcases min_choice (a i + k*(2*π)) (b i) with e|e
    · rw [e]; exact shiftFit (ha i he) k
    · rw [e]; exact hb i he
  · intro i he
    apply minimumStep _ (mb i he)
    simpa only [add_sub_add_right_eq_sub] using ma i he

def allowed (d x : ℝ) := ∃ j : ℤ, |x-j| ≤ d
def snap (d x : ℝ) := min x ((⌊x+d⌋:ℝ)+d)

theorem snapGreatest {d x y : ℝ} (h : allowed d y) (le : y ≤ x) :
    y ≤ snap d x := by
  obtain ⟨j,hj⟩ := h
  rw [abs_le] at hj
  have e : j ≤ ⌊x+d⌋ := Int.le_floor.mpr (by linarith)
  have f : (j:ℝ) ≤ ⌊x+d⌋ := by exact_mod_cast e
  exact le_min le (by linarith)

theorem snapAllowed (d x : ℝ) (hd : 0 ≤ d) : allowed d (snap d x) := by
  refine ⟨⌊x+d⌋,?_⟩
  have h := Int.floor_le (x+d)
  unfold snap
  rw [abs_le]
  grind

def reach (d : ℝ) (L : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => snap d (reach d L i + L i)

theorem envelope {d : ℝ} {L h : ℕ → ℝ} {N : ℕ} (start : h 0 = 0)
    (data : ∀ i ≤ N, allowed d (h i)) (step : ∀ i < N, h (i+1) ≤ h i + L i) :
    h N ≤ reach d L N := by
  induction N with
  | zero => simp [reach,start]
  | succ n ih =>
    rw [reach]
    apply snapGreatest (data _ le_rfl)
    exact (step n (Nat.lt_succ_self n)).trans (add_le_add_left
      (ih (fun i hi => data i (by omega)) (fun i hi => step i (by omega))) _)

theorem clipped {d : ℝ} {L : ℕ → ℝ} (hd : 0 ≤ d) (hl : ∀ i, 0 ≤ L i)
    (N : ℕ) (D : ℕ) (h : D ≤ reach d L N) :
    let a := fun i => min (reach d L i) (D:ℝ)
    a 0 = 0 ∧ a N = D ∧ (∀ i, allowed d (a i)) ∧
      (∀ i, a i ≤ a (i+1) ∧ a (i+1) ≤ a i + L i) := by
  have ok (i : ℕ) : allowed d (reach d L i) := by
    cases i with
    | zero => exact ⟨0,by simp [reach,hd]⟩
    | succ i => exact snapAllowed _ _ hd
  refine ⟨by simp [reach],min_eq_right h,?_,?_⟩
  · intro i
    dsimp only
    rcases min_choice (reach d L i) (D:ℝ) with e|e
    · rw [e]; exact ok i
    · rw [e]; exact ⟨D,by simp [hd]⟩
  · intro i
    have p : reach d L i ≤ reach d L (i+1) :=
      snapGreatest (ok i) (le_add_of_nonneg_right (hl i))
    have q : reach d L (i+1) ≤ reach d L i + L i := min_le_left _ _
    have r := hl i
    dsimp only
    grind

theorem attainable {d : ℝ} {L : ℕ → ℝ} (hd : 0 ≤ d) (hl : ∀ i, 0 ≤ L i)
    (N : ℕ) (D : ℕ) (h : D ≤ reach d L N) :
    ∃ a : ℕ → ℝ, a 0 = 0 ∧ a N = D ∧ (∀ i, allowed d (a i)) ∧
      (∀ i, a i ≤ a (i+1) ∧ a (i+1) ≤ a i + L i) := by
  exact ⟨fun i => min (reach d L i) (D:ℝ),clipped hd hl N D h⟩

theorem band {δ t : ℝ} (hd : 0 ≤ δ) (cap : 2*δ < π)
    (near : cos (2*δ) ≤ cos t) : allowed (δ/π) (t/(2*π)) := by
  let j := ⌊t/(2*π)+1/2⌋
  have h : (j:ℝ) ≤ t/(2*π)+1/2 := Int.floor_le _
  have g : t/(2*π)+1/2 < (j:ℝ)+1 := Int.lt_floor_add_one _
  have p : (j:ℝ)-1/2 ≤ t/(2*π) := by linarith
  have q : t/(2*π) < (j:ℝ)+1/2 := by linarith
  rw [le_div_iff₀ (by positivity)] at p
  rw [div_lt_iff₀ (by positivity)] at q
  have a : |t-j*(2*π)| < 2*π-2*δ := by rw [abs_lt]; constructor <;> linarith
  have b := noSkip (by positivity) cap a (by rwa [cos_sub_int_mul_two_pi])
  refine ⟨j,?_⟩
  rw [div_sub' (by positivity : 2*π ≠ 0),mul_comm (2*π) (j:ℝ),abs_div,abs_of_pos (by positivity : 0 < 2*π)]
  exact (div_le_div_iff₀ (by positivity) pi_pos).mpr (by linarith [mul_le_mul_of_nonneg_right b pi_pos.le])

theorem scheduleBound {c δ start : ℝ} {L : ℕ → ℝ} {Y : ℕ → M} {N : ℕ} {u v : ℤ}
    (hc : 0 < c) (hd : 0 ≤ δ) (cap : 2*δ < π)
    (p : accepts c δ start L Y N u) (q : accepts c δ start L Y N v) :
    (u:ℝ)-v ≤ reach (δ/π) (fun i => L i/π) N := by
  obtain ⟨a,a0,ae,ha,ma⟩ := p
  obtain ⟨b,b0,be,hb,mb⟩ := q
  let h := fun i => (a i-b i)/(2*π)
  have e : h N = (u:ℝ)-v := by
    unfold h
    rw [ae,be,div_eq_iff (by positivity)]
    ring
  rw [← e]
  apply envelope (by simp [a0,b0]) (fun i hi => band hd cap (close hc (ha i hi) (hb i hi)))
  intro i hi
  have m := (abs_le.mp (ma i hi)).2
  have n := (abs_le.mp (mb i hi)).1
  field_simp
  linarith

theorem turnLimit {c δ start : ℝ} {L : ℕ → ℝ} {Y : ℕ → M} {N : ℕ} {w : ℤ}
    (p : accepts c δ start L Y N w) :
    |w| ≤ ⌊(∑ i ∈ Finset.range N, L i)/(2*π)⌋ := by
  obtain ⟨a,a0,ae,_,ma⟩ := p
  have step (i : ℕ) (hi : i ≤ N) : |a i-start| ≤ ∑ j ∈ Finset.range i, L j := by
    induction i with
    | zero => simp [a0]
    | succ i ih =>
      rw [Finset.sum_range_succ]
      exact (abs_sub_le (a (i+1)) (a i) start).trans
        (by linarith [ih (by omega),ma i hi])
  have h := step N le_rfl
  rw [ae,add_sub_cancel_left,abs_mul,abs_of_pos (by positivity : 0 < 2*π)] at h
  apply Int.le_floor.mpr
  rw [Int.cast_abs,le_div_iff₀ (by positivity)]
  exact h

end
end DeepThought.QuarterSchedule
