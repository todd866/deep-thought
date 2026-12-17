import PulseReturn

namespace DeepThought.PulseAlias
open ScalarResponse PulseReturn
noncomputable section
variable {ι : Type*} [Fintype ι]

def mask (s x : ι → ℝ) := fun i => s i * x i

theorem next_mask (W V : ι → ι → ℝ) (s : ι → ℝ)
    (coupled : ∀ i j, V i j * s j = -(s i * W i j))
    (p x : ι → ℝ) (a : ℝ) :
    advance V (mask (fun i => -a*s i) p) (mask (fun i => a*s i) x) =
      mask (fun i => -a*s i) (advance W p x) := by
  funext i
  have h : act V (mask (fun j => a*s j) x) i = -a*s i * act W x i := by
    simp only [act,mask,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    calc
      _ = a * (V i j*s j) * x j := by ring
      _ = _ := by rw [coupled]; ring
  unfold advance
  rw [h]
  simp only [mask]
  ring

theorem trajectory (W V : ι → ι → ℝ) (s : ι → ℝ)
    (coupled : ∀ i j, V i j * s j = -(s i * W i j))
    (x : ι → ℝ) (start : mask s x = x) (t : ℕ) :
    (evolve V)^[t] (0,x) =
    (mask (fun i => -((-1:ℝ)^t)*s i) ((evolve W)^[t] (0,x)).1,
     mask (fun i => (-1:ℝ)^t*s i) ((evolve W)^[t] (0,x)).2) := by
  induction t with
  | zero =>
    simp only [Function.iterate_zero_apply,pow_zero,one_mul,start]
    exact Prod.ext (by funext i; simp [mask]) rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    simp only [evolve,next_mask W V s coupled,pow_succ,mul_neg_one,neg_neg]

variable {n : ℕ}
def sign (i : Fin 3 × Fin n) : ℝ := if i.1 = 1 then -1 else 1

theorem flip (A B C : Link n) (i j : Fin 3 × Fin n) :
    edge A B (-C) i j * sign j = -(sign i * edge A B C i j) := by
  rcases i with ⟨a,x⟩
  rcases j with ⟨b,y⟩
  fin_cases a <;> fin_cases b <;> simp [sign,edge]

def position (A B C : Link n) (f : Fin n → ℝ) (t : ℕ) :=
  ((evolve (edge A B C))^[t] (0,launch f)).2

theorem all_times (A B C : Link n) (f : Fin n → ℝ) (t : ℕ) (i : Fin 3 × Fin n) :
    position A B (-C) f t i = (-1:ℝ)^t * sign i * position A B C f t i := by
  have hs : mask sign (launch f) = launch f := by
    funext j
    rcases j with ⟨a,y⟩
    fin_cases a <;> simp [mask,sign,launch]
  exact congrArg (fun z => z.2 i) (trajectory _ _ _ (flip A B C) _ hs t)

theorem even_outer (A B C : Link n) (f : Fin n → ℝ) (k : ℕ) (i : Fin 3 × Fin n)
    (outer : i.1 ≠ 1) :
    position A B (-C) f (2*k) i = position A B C f (2*k) i := by
  rw [all_times,pow_mul]
  simp [sign,outer]

theorem square_blind (A B C : Link n) (f : Fin n → ℝ) (t : ℕ) (i : Fin 3 × Fin n) :
    (position A B (-C) f t i)^2 = (position A B C f t i)^2 := by
  rw [all_times,mul_pow,mul_pow,← pow_mul, Nat.mul_comm t, pow_mul]
  have hs : (sign i)^2 = 1 := by unfold sign; split <;> norm_num
  simp [hs]

def mixed (g f : Fin n → ℝ) (i : Fin 3 × Fin n) : ℝ :=
  if i.1 = 1 then g i.2 else launch f i

theorem first (A B C : Link n) (g f : Fin n → ℝ) (i : Fin n) :
    advance (edge A B C) 0 (mixed g f) (0,i) = act A g i + act C f i := by
  simp only [advance,act,Fintype.sum_prod_type,Fin.sum_univ_succ]
  simp [edge,mixed,launch]

theorem interference (A B C : Link n) (g f : Fin n → ℝ) (i : Fin n) :
    (advance (edge A B C) 0 (mixed g f) (0,i))^2 -
    (advance (edge A B (-C)) 0 (mixed g f) (0,i))^2 =
      4 * act A g i * act C f i := by
  rw [first,first]
  have h : act (-C) f i = - act C f i := by simp [act,Finset.sum_neg_distrib]
  rw [h]
  ring

end
end DeepThought.PulseAlias

namespace DeepThought.PulseAlias
open ScalarResponse PulseReturn
noncomputable section
variable {n : ℕ}

def contrast (A B C : Link n) (g f : Fin n → ℝ) (i : Fin n) :=
  (advance (edge A B C) 0 (mixed g f) (0,i))^2 -
  (advance (edge A B C) 0 (mixed (-g) f) (0,i))^2

theorem calibrated (A B C : Link n) (g f : Fin n → ℝ) (i : Fin n) :
    contrast A B C g f i = 4 * act A g i * act C f i := by
  unfold contrast
  rw [first,first]
  have h : act A (-g) i = -act A g i := by simp [act,Finset.sum_neg_distrib]
  rw [h]
  ring

theorem recover (A B C : Link n) (g : Fin n → ℝ) (i j : Fin n)
    (known : act A g i ≠ 0) :
    contrast A B C g (delta j) i / (4 * act A g i) = C i j := by
  rw [calibrated]
  have h : act C (delta j) i = C i j := by simp [act,delta]
  rw [h,mul_comm (4 * _), mul_div_cancel_right₀ _ (mul_ne_zero (by norm_num) known)]

theorem noise_bound (A B C : Link n) (g : Fin n → ℝ) (i j : Fin n)
    (known : act A g i ≠ 0) (a b ε : ℝ) (ha : |a| ≤ ε) (hb : |b| ≤ ε) :
    |(contrast A B C g (delta j) i + a - b)/(4 * act A g i) - C i j| ≤
      ε / (2 * |act A g i|) := by
  rw [← recover A B C g i j known, ← sub_div]
  rw [show contrast A B C g (delta j) i + a - b - contrast A B C g (delta j) i =
    a + -b by ring,abs_div,abs_mul,abs_of_pos (show (0:ℝ) < 4 by norm_num)]
  have hp := abs_pos.mpr known
  have err := abs_add_le a (-b)
  rw [abs_neg] at err
  have h : |a + -b| ≤ 2*ε := by linarith
  calc
    _ ≤ 2*ε/(4*|act A g i|) := div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by apply (div_eq_div_iff (by positivity) (by positivity)).mpr; ring

end
end DeepThought.PulseAlias
