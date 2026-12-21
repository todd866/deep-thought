import RunLength
namespace DeepThought.HalfTurn
open AnalogProgram RunLength
noncomputable section

/-- The two distinct starting states cannot reverse their order without meeting. -/
theorem line (a b : ℝ → ℝ) (ca : Continuous a) (cb : Continuous b)
    (start : a 0 < b 0) (stop : b 1 < a 1) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, a t = b t := by
  obtain ⟨t,h,e⟩ := intermediate_value_Icc (a := (0:ℝ)) (b := 1)
    zero_le_one (ca.sub cb).continuousOn
    (show (0:ℝ) ∈ Set.Icc (a 0 - b 0) (a 1 - b 1) from ⟨by linarith,by linarith⟩)
  exact ⟨t,h,sub_eq_zero.mp e⟩

def gain (e t x : ℝ) := (1-t)*x + t*(f x + e)
def phase (b : ZMod 2) (t : ℝ) : ℂ :=
  if b = 0 then 1 else Complex.exp (↑(t * Real.pi) * Complex.I)
def move (b : ZMod 2) (e t : ℝ) (z : ℂ) : ℂ :=
  phase b t * (↑(gain e t z.re) + ↑z.im * Complex.I)

theorem continuousPath (b : ZMod 2) (e : ℝ) (z : ℂ) :
    Continuous (fun t => move b e t z) ∧ move b e 0 z = z := by
  constructor
  · unfold move phase gain
    split <;> fun_prop
  · simp [move,phase,gain]

theorem strict (x y : ℝ) (hx : -3 ≤ x) (hy : y ≤ 3) (h : x < y) : f x < f y := by
  have a : x^2 ≤ 9 := by nlinarith
  have b : y^2 ≤ 9 := by nlinarith
  have c : x*y < 9 := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h.ne)]
  unfold f
  linarith [mul_pos (sub_pos.mpr h) (show 0 < 27-x^2-x*y-y^2 by linarith)]

theorem order (e t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    StrictMonoOn (gain e t) (Set.Icc (-3:ℝ) 3) := by
  intro x hx y hy h
  have a := strict x y hx.1 hy.2 h
  unfold gain
  rcases ht.1.eq_or_lt with u|u
  · rw [← u]; simpa
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr ht.2))
      (mul_lt_mul_of_pos_left (by linarith) u)

theorem noCollision (b : ZMod 2) (e t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Set.InjOn (move b e t) {z | z.re ∈ Set.Icc (-3:ℝ) 3} := by
  intro x hx y hy eq
  have nz : phase b t ≠ 0 := by unfold phase; split <;> simp [Complex.exp_ne_zero]
  have u := mul_left_cancel₀ nz eq
  apply Complex.ext
  · apply (order e t ht).injOn hx hy
    simpa using congrArg Complex.re u
  · simpa using congrArg Complex.im u

def codes (p : ZMod 2) (z : ℂ) := safe (decide (p = 0)) z.re

theorem unclipped (x e : ℝ) (hx : -3 ≤ x ∧ x ≤ 3) (he : |e| ≤ 1/12) :
    cell x e = f x + e := by
  have h := abs_le.mp he
  have a : -3 ≤ f x + e := by
    unfold f
    linarith [mul_nonneg (sq_nonneg (x+3)) (show 0 ≤ 6-x by linarith)]
  have b : f x + e ≤ 3 := by
    unfold f
    linarith [mul_nonneg (sq_nonneg (x-3)) (show 0 ≤ x+6 by linarith)]
  unfold cell clip
  rw [min_eq_right b,max_eq_right a]

theorem advance (p b : ZMod 2) (e : ℝ) (z : ℂ) (hz : codes p z) (he : |e| ≤ 1/12) :
    codes (p+b) (move b e 1 z) := by
  have hx : -3 ≤ z.re ∧ z.re ≤ 3 := by
    unfold codes safe at hz
    split at hz <;> constructor <;> linarith
  have a := keep _ _ _ hz he
  rw [unclipped _ _ hx he] at a
  have two : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  rcases two p with rfl|rfl <;> rcases two b with rfl|rfl <;>
    simp [codes,move,gain,phase,Complex.exp_pi_mul_I,safe,show (1:ZMod 2)+1=0 by decide] at a ⊢ <;>
    constructor <;> linarith

variable {n : ℕ}
def process (x : Word n) (e : Fin n → ℝ) (l : List (Fin n)) (z : ℂ) :=
  l.foldl (fun u i => move (x i) (e i) 1 u) z

theorem follows (x : Word n) (e : Fin n → ℝ) (he : ∀ i, |e i| ≤ 1/12)
    (l : List (Fin n)) (z : ℂ) (p : ZMod 2) (hz : codes p z) :
    codes (p + (l.map x).sum) (process x e l z) := by
  induction l generalizing z p with
  | nil => simpa [process]
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,← add_assoc]
    exact ih _ _ (advance p (x i) (e i) z hz (he i))

def seed : ℂ := ↑(Real.sqrt 3)

theorem ready : codes 0 seed := by
  simp [codes,seed,safe]

theorem onePass (x : Word n) (e : Fin n → ℝ) (he : ∀ i, |e i| ≤ 1/12) :
    codes (parity x) (process x e (List.ofFn (fun i : Fin n => i)) seed) := by
  have a := follows x e he (List.ofFn (fun i : Fin n => i)) seed 0 ready
  simpa [parity, List.map_ofFn, Function.comp_def, List.sum_ofFn] using a

theorem fixedGain (t : ℝ) (x : ℝ) (h : x^2 = 3) : gain 0 t x = x := by
  unfold gain f
  rw [show x^3 = 3*x by rw [pow_succ,h]]
  ring

def pole (z : ℂ) := z = seed ∨ z = -seed

theorem rotate (b : ZMod 2) (t : ℝ) (z : ℂ) (h : pole z) :
    move b 0 t z = phase b t * z := by
  have a : z.re^2 = 3 := by
    rcases h with rfl|rfl <;> simp [seed]
  unfold move
  rw [fixedGain _ _ a,Complex.re_add_im]

theorem endpoint (b : ZMod 2) (z : ℂ) (h : pole z) : pole (move b 0 1 z) := by
  rw [rotate _ _ _ h]
  by_cases a : b = 0
  · simpa [phase,a] using h
  · simp [phase,a,Complex.exp_pi_mul_I]
    rcases h with rfl|rfl <;> simp [pole]

theorem poles (x : Word n) (l : List (Fin n)) (z : ℂ) (h : pole z) :
    pole (process x (fun _ => 0) l z) := by
  induction l generalizing z with
  | nil => exact h
  | cons i l ih => exact ih _ (endpoint (x i) z h)

theorem invisible (x : Word n) (l : List (Fin n)) (i : Fin n) (t : ℝ) :
    ‖move (x i) 0 t (process x (fun _ => 0) l seed)‖ = Real.sqrt 3 := by
  have h := poles x l seed (Or.inl rfl)
  rw [rotate _ _ _ h,norm_mul]
  have a : ‖phase (x i) t‖ = 1 := by
    unfold phase
    split <;> simp [Complex.norm_exp]
  rw [a,one_mul]
  rcases h with h|h <;> rw [h] <;> simp [seed]

/-- The doubled phase returns to its starting point. -/
def control (b : ZMod 2) (t : ℝ) := (move b 0 t seed)^2

theorem closedControl (b : ZMod 2) : control b 0 = seed^2 ∧ control b 1 = seed^2 := by
  unfold control
  rw [(continuousPath b 0 seed).2]
  refine ⟨rfl,?_⟩
  rcases endpoint b seed (Or.inl rfl) with h|h <;> simp [h]

/-- Any continuous square root of the one-turn control starting at the
positive pole is forced to finish at the negative pole. -/
theorem forced (w : ℝ → ℂ) (hw : Continuous w) (start : w 0 = seed)
    (sq : ∀ t ∈ Set.Icc (0:ℝ) 1, (w t)^2 = control 1 t) : w 1 = -seed := by
  let z := move (1 : ZMod 2) 0
  let v := fun t => z t seed
  have c : Continuous v := (continuousPath 1 0 seed).1
  have a : v 0 = seed := (continuousPath 1 0 seed).2
  have b : v 1 = -seed := by
    change move 1 0 1 seed = -seed
    rw [rotate _ _ _ (Or.inl rfl)]
    simp [phase,Complex.exp_pi_mul_I]
  have alt (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) 1) : w t = v t ∨ w t = -v t :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (sq t h)
  have nz (t : ℝ) : v t ≠ 0 := by
    change move 1 0 t seed ≠ 0
    rw [rotate _ _ _ (Or.inl rfl)]
    simp [phase,seed,Complex.exp_ne_zero]
  rcases alt 1 ⟨by norm_num,le_rfl⟩ with u|u
  · exact u.trans b
  obtain ⟨t,ht,e⟩ := line (fun t => ‖w t - v t‖) (fun t => ‖w t + v t‖) (hw.sub c).norm (hw.add c).norm
    (by rw [start,← a]; simp [← two_mul,nz])
    (by rw [u]; simp [show -v 1 - v 1 = -(2*v 1) by ring,nz])
  rcases alt t ht with d|d
  · rw [d,sub_self,norm_zero,← two_mul] at e
    exact False.elim ((mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) (nz t)) (norm_eq_zero.mp e.symm))
  · rw [d,neg_add_cancel,norm_zero,show -v t - v t = -(2*v t) by ring] at e
    exact False.elim ((neg_ne_zero.mpr (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) (nz t))) (norm_eq_zero.mp e))

end
end DeepThought.HalfTurn
