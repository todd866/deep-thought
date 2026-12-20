import HiddenTravel

namespace DeepThought.PhaseAction
open Complex DeepThought.SparseEar DeepThought.ClockOrbit DeepThought.ClockWords
open DeepThought.ClockPaths DeepThought.PhaseSlips DeepThought.SlipSpeed DeepThought.EnergyTail
open DeepThought.HiddenTravel
noncomputable section

abbrev Angles := ℕ → C(unitInterval,ℝ)
def chart (p : Trip) (f : Angles) :=
  (∀ j, f j 0 = 0) ∧ ∀ j t, Circle.exp (f j t) = point j (p t) / point j originBank.val

theorem existsChart (p : Trip) : ∃ f, chart p f := by
  choose f a b using angles (x:=originBank) (y:=endBank) p
  exact ⟨f,a,b⟩

def turn (N j : ℕ) : ℝ := 4^(N-j) * (Real.pi*(2/3))

theorem turnStep (N j : ℕ) (h : j < N) : turn N j = 4*turn N (j+1) := by
  unfold turn
  rw [show N-j = N-(j+1)+1 by omega,pow_succ]; ring

theorem leastTurn (p : Trip) (N : ℕ) (h : hidden p N) (f : Angles) (hf : chart p f)
    (j : ℕ) : turn N j ≤ |f j 1| := by
  have base (i : ℕ) (hi : N ≤ i) : turn N i ≤ |f i 1| := by
    rw [turn,Nat.sub_eq_zero_of_le hi,pow_zero,one_mul]
    have b := hf.2 i 1
    rw [p.target,show point i originBank.val = 1 by apply Circle.ext; rfl,div_one] at b
    exact endpoint _ b
  rcases le_total N j with hj|hj
  · exact base j hj
  induction hj using Nat.decreasingInduction with
  | self => exact base N le_rfl
  | of_succ k hk ih =>
    rw [turnStep _ _ hk,angleStep (x:=originBank) (y:=endBank) p f hf.1 hf.2 k
      (avoid p N h k hk),abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    exact mul_le_mul_of_nonneg_left ih (by norm_num)

theorem arrives (N j : ℕ) : Circle.exp (turn N j) = point j endBank.val := by
  have base : Circle.exp (Real.pi*(2/3)) = point j endBank.val := by
    apply Circle.ext
    rw [Circle.coe_exp]
    change exp _ = tone (2/3) 0
    rw [tone,pow_zero,div_one]
  unfold turn
  induction N-j with
  | zero => simpa using base
  | succ k ih =>
    rw [pow_succ',mul_assoc,show (4:ℝ)*(4^k*(Real.pi*(2/3))) =
      (4:ℕ) • ((4:ℝ)^k*(Real.pi*(2/3))) by simp [nsmul_eq_mul],Circle.exp_nsmul,ih]
    exact (link endBank j).symm

def line (N : ℕ) : Angles := fun j =>
  ⟨fun t => (t:ℝ)*turn N j,continuous_subtype_val.mul continuous_const⟩

def straight (N : ℕ) : Trip where
  toFun t j := ⟨(Circle.exp (line N j t) : ℂ),Circle.norm_coe _⟩
  continuous_toFun := by
    apply continuous_pi
    intro j
    apply Continuous.subtype_mk
    exact (Circle.exp.continuous.comp (line N j).continuous).subtype_val
  source' := by
    funext j
    apply Subtype.ext
    change (Circle.exp ((0:ℝ)*turn N j) : ℂ) = 1
    simp
  target' := by
    funext j
    apply Subtype.ext
    change (Circle.exp ((1:ℝ)*turn N j) : ℂ) = _
    rw [one_mul,arrives]; rfl

theorem straightChart (N : ℕ) : chart (straight N) (line N) := by
  constructor
  · intro j; change (0:ℝ)*turn N j = 0; ring
  · intro j t
    rw [show point j originBank.val = 1 by apply Circle.ext; rfl,div_one]
    rfl

theorem feasible (N : ℕ) : hidden (straight N) N := by
  intro j t
  by_cases h : j < N
  · have rel : point j (straight N t) = point (j+1) (straight N t)^4 := by
      change Circle.exp ((t:ℝ)*turn N j) = Circle.exp ((t:ℝ)*turn N (j+1))^4
      rw [turnStep N j h,← Circle.exp_nsmul,nsmul_eq_mul]
      push_cast; congr 1; ring
    have a : mismatch (straight N t) j = 1 := by rw [mismatch,rel]; simp
    rw [linkValue,a,Circle.coe_one,sub_self,norm_zero,mul_zero]
    unfold amp; positivity
  · have m : amp j ≤ amp N := pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_not_gt h)
    have b := norm_sub_le (mismatch (straight N t) j : ℂ) 1
    rw [Circle.norm_coe,norm_one] at b
    exact (mul_le_mul_of_nonneg_left b (DeepThought.EnergyTail.pos j).le).trans (by linarith)

/-- Normalized quadratic action, bounded on every finite set of modes and time grid. -/
def bill (f : Angles) (t : ℕ → unitInterval) (n j : ℕ) :=
  ∑ i ∈ Finset.range n, (f j (t (i+1)) - f j (t i))^2 / ((t (i+1):ℝ) - t i)

def capped (w : ℕ → ℝ) (f : Angles) (A : ℝ) :=
  ∀ (t : ℕ → unitInterval) (n : ℕ), Monotone t → t 0 = 0 → t n = 1 →
    ∀ F : Finset ℕ, ∑ j ∈ F, w j * bill f t n j ≤ A

def price (w : ℕ → ℝ) (N j : ℕ) := w j * (turn N j)^2

theorem lineBill (N : ℕ) (t : ℕ → unitInterval) (n : ℕ) (h0 : t 0 = 0) (hn : t n = 1)
    (j : ℕ) : bill (line N) t n j = (turn N j)^2 := by
  have a (i : ℕ) : (line N j (t (i+1)) - line N j (t i))^2 / ((t (i+1):ℝ) - t i) =
      ((t (i+1):ℝ) - t i) * (turn N j)^2 := by
    change (((t (i+1):ℝ)*turn N j - (t i:ℝ)*turn N j)^2 / _) = _
    rw [← sub_mul,mul_pow]
    by_cases e : (t (i+1):ℝ) - t i = 0
    · rw [e]; simp
    · field_simp
  unfold bill
  simp only [a]
  rw [← Finset.sum_mul,Finset.sum_range_sub (fun i => (t i:ℝ)),h0,hn]
  simp

theorem floorCost (p : Trip) (f : Angles) (N : ℕ) (h : hidden p N) (hf : chart p f)
    (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (A : ℝ) (bound : capped w f A) (F : Finset ℕ) :
    ∑ j ∈ F, price w N j ≤ A := by
  let t : ℕ → unitInterval := fun i => if i = 0 then 0 else 1
  have mono : Monotone t := by
    intro i j hij
    unfold t
    split <;> split <;> first | exact le_rfl | exact zero_le_one | omega
  apply (Finset.sum_le_sum _).trans (bound t 1 mono (by simp [t]) (by simp [t]) F)
  intro j _
  unfold price
  apply mul_le_mul_of_nonneg_left _ (hw j)
  have q := pow_le_pow_left₀ (by unfold turn; positivity) (leastTurn p N h f hf j) 2
  simpa [bill,t,hf.1,sq_abs] using q

theorem finitePrice (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (sw : Summable w) (N : ℕ) :
    Summable (price w N) := by
  apply Summable.of_nonneg_of_le _ _ (sw.mul_right ((turn N 0)^2))
  · intro j; exact mul_nonneg (hw _) (sq_nonneg _)
  · intro j
    apply mul_le_mul_of_nonneg_left _ (hw j)
    apply pow_le_pow_left₀ (by unfold turn; positivity)
    unfold turn
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)

theorem optimum (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (sw : Summable w) (N : ℕ) :
    IsLeast {A : ℝ | ∃ (p : Trip) (f : Angles), hidden p N ∧ chart p f ∧ capped w f A}
      (∑' j, price w N j) := by
  have h := finitePrice w hw sw N
  constructor
  · refine ⟨straight N,line N,feasible N,straightChart N,?_⟩
    intro t n _ h0 hn F
    simp only [lineBill N t n h0 hn]
    exact Summable.sum_le_tsum F (fun j _ => mul_nonneg (hw _) (sq_nonneg _)) h
  · rintro A ⟨p,f,hp,hf,b⟩
    exact h.tsum_le_of_sum_le (floorCost p f N hp hf w hw A b)

def mid : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
def grid (i : ℕ) : unitInterval := if i = 0 then 0 else if i = 1 then mid else 1

theorem splitBill (p : Trip) (f : Angles) (hf : chart p f) (j : ℕ) :
    bill f grid 2 j = (f j 1)^2 + (2*f j mid - f j 1)^2 := by
  have a : grid 0 = 0 := rfl
  have b : grid 1 = mid := rfl
  have c : grid 2 = 1 := rfl
  unfold bill
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,a,b,c,hf.1]
  change 0 + (f j mid - 0)^2 / ((1/2:ℝ)-0) + (f j 1 - f j mid)^2 / (1-1/2) = _
  ring

theorem rigidMid (p : Trip) (N : ℕ) (h : hidden p N) (f : Angles) (hf : chart p f)
    (w : ℕ → ℝ) (hw : ∀ j, 0 < w j) (sw : Summable w)
    (best : capped w f (∑' j, price w N j)) (j : ℕ) (hj : N ≤ j) :
    f j mid = Real.pi/3 := by
  let g := fun i => w i * bill f grid 2 i
  have mono : Monotone grid := by
    apply monotone_nat_of_le_succ
    rintro (_|(_|i))
    · exact show (0:unitInterval) ≤ mid from mid.property.1
    · exact show mid ≤ (1:unitInterval) from mid.property.2
    · exact le_rfl
  have floorSq (i : ℕ) : (turn N i)^2 ≤ (f i 1)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (by unfold turn; positivity)
      (leastTurn p N h f hf i) 2
  have dom : price w N ≤ g := by
    intro i
    apply mul_le_mul_of_nonneg_left _ (hw i).le
    rw [splitBill p f hf i]
    exact (floorSq i).trans (le_add_of_nonneg_right (sq_nonneg _))
  have gn : 0 ≤ g := fun i => (mul_nonneg (hw i).le (sq_nonneg _)).trans (dom i)
  have bound : ∀ F : Finset ℕ, ∑ i ∈ F, g i ≤ ∑' i, price w N i :=
    best grid 2 mono rfl rfl
  have eq : price w N j = g j := by
    by_contra ne
    have lt := Summable.tsum_lt_tsum dom (lt_of_le_of_ne (dom j) ne)
      (finitePrice w (fun i => (hw i).le) sw N) (summable_of_sum_le gn bound)
    exact lt.not_ge (Real.tsum_le_of_sum_le gn bound)
  have e : (turn N j)^2 = bill f grid 2 j := mul_left_cancel₀ (hw j).ne' eq
  rw [splitBill p f hf j] at e
  have zero : 2*f j mid - f j 1 = 0 := by
    apply sq_eq_zero_iff.mp; nlinarith [floorSq j,sq_nonneg (2*f j mid - f j 1)]
  rw [turn,Nat.sub_eq_zero_of_le hj,pow_zero,one_mul,zero,show (0:ℝ)^2 = 0 by norm_num,add_zero] at e
  have b := hf.2 j 1
  rw [p.target,show point j originBank.val = 1 by apply Circle.ext; rfl,div_one] at b
  have c := congrArg (fun z : Circle => (z:ℂ)) b
  change (Circle.exp (f j 1) : ℂ) = tone (2/3) 0 at c
  rw [Circle.coe_exp] at c
  have l : -(Real.pi) < f j 1 := by nlinarith [Real.pi_pos]
  have u : f j 1 ≤ Real.pi := by nlinarith [Real.pi_pos]
  have v := congrArg Complex.arg c
  rw [principal,← log_im,log_exp] at v
  · simp at v; linarith
  · simpa using l
  · simpa using u

theorem simultaneous (p : Trip) (N : ℕ) (h : hidden p N) (f : Angles) (hf : chart p f)
    (w : ℕ → ℝ) (hw : ∀ j, 0 < w j) (sw : Summable w)
    (best : capped w f (∑' j, price w N j)) (j : ℕ) (hj : N ≤ j) :
    mismatch (p mid) j = -1 := by
  have a (k : ℕ) (hk : N ≤ k) : point k (p mid) = Circle.exp (Real.pi/3) := by
    have e := hf.2 k mid
    rw [rigidMid p N h f hf w hw sw best k hk,
      show point k originBank.val = 1 by apply Circle.ext; rfl,div_one] at e
    exact e.symm
  rw [mismatch,a j hj,a (j+1) (by omega),← Circle.exp_nsmul,← Circle.exp_sub,
    nsmul_eq_mul]
  push_cast
  rw [show Real.pi/3-4*(Real.pi/3) = -Real.pi by ring,Circle.exp_neg,
    show Circle.exp Real.pi = -1 by
      apply Circle.ext; rw [Circle.coe_exp,exp_pi_mul_I,Circle.coe_neg,Circle.coe_one]]
  simp

theorem finiteIff (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (N : ℕ) :
    (∃ (p : Trip) (f : Angles) (A : ℝ), hidden p N ∧ chart p f ∧ capped w f A) ↔
      Summable w := by
  constructor
  · rintro ⟨p,f,A,h,hf,b⟩
    have hprice : Summable (price w N) := summable_of_sum_le
      (fun j => mul_nonneg (hw j) (sq_nonneg _)) (floorCost p f N h hf w hw A b)
    apply Summable.of_nonneg_of_le hw _ hprice
    intro j
    have t : 1 ≤ turn N j := by
      unfold turn
      have a := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n:=N-j)
      nlinarith [Real.pi_gt_three]
    exact le_mul_of_one_le_right (hw j) (one_le_pow₀ t)
  · intro sw
    obtain ⟨p,f,h,hf,b⟩ := (optimum w hw sw N).1
    exact ⟨p,f,_,h,hf,b⟩

theorem serialExcluded (N : ℕ) (w : ℕ → ℝ) (hw : ∀ j, 0 < w j) (sw : Summable w)
    (f : Angles) (hf : chart (serialTrip N) f) :
    ¬ capped w f (∑' j, price w N j) := by
  intro h
  have a := simultaneous _ N (weighted originBank endBank N) f hf w hw sw h N le_rfl
  have b := simultaneous _ N (weighted originBank endBank N) f hf w hw sw h (N+1) (by omega)
  have ne : (-1:Circle) ≠ 1 := by
    intro e
    have l := congrArg (fun z : Circle => (z:ℂ)) e
    change ((↑(-1:Circle)):ℂ) = ↑(1:Circle) at l
    rw [Circle.coe_neg,Circle.coe_one] at l
    norm_num at l
  have eq : N = N+1 := serial originBank endBank N mid
    (show mismatch (route originBank endBank N mid) N ≠ 1 by rw [a]; exact ne)
    (show mismatch (route originBank endBank N mid) (N+1) ≠ 1 by rw [b]; exact ne)
  omega

end
end DeepThought.PhaseAction
