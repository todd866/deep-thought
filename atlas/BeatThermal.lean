import BeatBarrier
namespace DeepThought.BeatThermal
open DeepThought.BeatBarrier Finset
open scoped Classical
noncomputable section

variable {n : ℕ}
def invert (x : Grid n) : Grid n := fun i j => !(x i j)
def readsZero (x : Grid n) := safe x ∧ safe (tr x)

private theorem noLine (hn : 3 ≤ n) {x : Grid n} (a : safe x)
    (b : safe (invert x)) (i : Fin n) : ¬ full (x i) := by
  intro h
  obtain ⟨j,ji⟩ := other (by omega) i
  obtain ⟨k,ki,kj⟩ := third hn i j
  have z : full (invert x j) := fun t => by simp [invert,a i h j ji t]
  have e := b j z k kj i
  simp [invert,a i h k ki i] at e

private theorem mixed (hn : 3 ≤ n) {x : Grid n} (a : safe x)
    (b : safe (invert x)) : n ≤ across x := by
  apply many _ (noLine hn a b)
  intro i
  by_contra! h
  have e : invert (invert x) = x := by funext r c; simp [invert]
  exact noLine hn b (by rwa [e]) i (fun j => by simp [invert,h j])

theorem unambiguous (hn : 3 ≤ n) (x : Grid n) (low : energy x ≤ n)
    (zero : readsZero x) : ¬ readsZero (invert x) := by
  intro one
  have u := mixed hn zero.1 one.1
  have v := mixed hn zero.2 one.2
  unfold energy at low; omega

theorem stable (hn : 3 ≤ n) {x y : Grid n} (step : Step x y)
    (lo : energy x ≤ n) (hi : energy y ≤ n) (zero : readsZero x) : readsZero y := by
  refine ⟨stays hn step zero.1 zero.2 lo hi,stays hn (turn step) zero.2 zero.1 ?_ ?_⟩
  · unfold energy at lo ⊢; rw [Nat.add_comm]; exact lo
  · unfold energy at hi ⊢; rw [Nat.add_comm]; exact hi

variable {X : Type} [Fintype X]

structure Chain (X : Type) [Fintype X] where
  K : X → X → ℝ
  pos : ∀ x y, 0 ≤ K x y
  rows : ∀ x, ∑ y, K x y = 1
  w : X → ℝ
  nonneg : ∀ x, 0 ≤ w x
  stationary : ∀ y, ∑ x, w x * K x y = w y

variable (M : Chain X) (ok : X → Prop) (start : X)

def advance (p : X → ℝ) (y : X) := ∑ x, p x * M.K x y

def live : ℕ → X → ℝ
  | 0, y => if y = start then 1 else 0
  | t+1, y => if ok y then advance M (live t) y else 0

def flux := ∑ x, if ok x then M.w x * (∑ y, if ok y then 0 else M.K x y) else 0

theorem dominated (init : ok start) (w : M.w start = 1) (t : ℕ) (y : X) :
    live M ok start t y ≤ if ok y then M.w y else 0 := by
  induction t generalizing y with
  | zero =>
    by_cases e : y = start
    · simp [live,e,init,w]
    · simp only [live,ite_eq_right e]; split <;> simp [M.nonneg]
  | succ t ih =>
    rw [live]
    split
    · unfold advance
      apply le_trans _ (M.stationary y).le
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_right _ (M.pos x y)
      exact (ih x).trans (by split <;> simp [M.nonneg])
    · exact le_rfl

theorem survive (init : ok start) (w : M.w start = 1) (t : ℕ) :
    1 - t * flux M ok ≤ ∑ y, live M ok start t y := by
  induction t with
  | zero => simp [live]
  | succ t ih =>
    let p := live M ok start t
    have loss : ∑ x, p x ≤ (∑ y, live M ok start (t+1) y) + flux M ok := by
      have h : (∑ y, live M ok start (t+1) y) =
          ∑ x, p x * (∑ y, if ok y then M.K x y else 0) := by
        simp only [live,advance,p,Finset.mul_sum,mul_ite,mul_zero]
        rw [sum_comm (s:=univ) (t:=univ) (f:=fun x y => if ok y then live M ok start t x * M.K x y else 0)]
        apply sum_congr rfl
        intro y _
        by_cases e : ok y <;> simp [e]
      rw [h,flux,← sum_add_distrib]
      apply sum_le_sum
      intro x _
      let leak := ∑ y, if ok y then 0 else M.K x y
      have nonneg : 0 ≤ leak := sum_nonneg fun y _ => by split <;> simp [M.pos]
      have e : (∑ y, if ok y then M.K x y else 0) + leak = 1 := by
        unfold leak
        rw [← sum_add_distrib,← M.rows x]
        apply sum_congr rfl; intro y _; split <;> simp
      have g := mul_le_mul_of_nonneg_right (dominated M ok start init w t x) nonneg
      change p x * leak ≤ _ at g
      rw [ite_mul,zero_mul] at g
      exact le_trans (by rw [← mul_add,e,mul_one] : p x ≤
        p x * (∑ y, if ok y then M.K x y else 0) + p x * leak) (add_le_add_right g _)
    unfold p at loss
    push_cast; linarith
def region (x : Grid n) := energy x ≤ n ∧ readsZero x

theorem cold (hn : 3 ≤ n) : region (fun _ _ => false : Grid n) ∧
    energy (fun _ _ => false : Grid n) = 0 := by
  have h : energy (fun _ _ => false : Grid n) = 0 := by
    simp [energy,across,cuts,tr]
  refine ⟨⟨by omega,?_,?_⟩,h⟩ <;> intro i hi <;> have := hi i <;> contradiction

def boundary (n : ℕ) (z : ℝ) :=
  ∑ x : Grid n, ∑ y : Grid n,
    if region x ∧ Step x y ∧ n < energy y then z^(energy y) / (n*n:ℕ) else 0

theorem boundaryFlux (hn : 3 ≤ n) (z : ℝ) (A : Chain (Grid n))
    (weights : ∀ x, A.w x = z^energy x)
    (locality : ∀ x y, ¬ Step x y → A.K x y = 0)
    (uphill : ∀ x y, Step x y → energy x < energy y →
      z^energy x * A.K x y = z^energy y / (n*n:ℕ)) :
    flux A region = boundary n z := by
  unfold flux boundary
  apply sum_congr rfl
  intro x _
  by_cases hx : region x
  · rw [ite_eq_left hx,Finset.mul_sum,weights]
    apply sum_congr rfl
    intro y _
    by_cases s : Step x y
    · by_cases low : energy y ≤ n
      · have hy : region y := ⟨low,stable hn s hx.1 low hx.2⟩
        simp [hy,not_lt.mpr low]
      · have hy : ¬ region y := fun h => low h.1
        simpa [hx,hy,s,lt_of_not_ge low] using uphill x y s (lt_of_le_of_lt hx.1 (lt_of_not_ge low))
    · simp [s,locality x y s]
  · simp [hx]

theorem thermal (hn : 3 ≤ n) (z : ℝ) (A : Chain (Grid n))
    (weights : ∀ x, A.w x = z^energy x)
    (locality : ∀ x y, ¬ Step x y → A.K x y = 0)
    (uphill : ∀ x y, Step x y → energy x < energy y →
      z^energy x * A.K x y = z^energy y / (n*n:ℕ)) (t : ℕ) :
    1 - t * boundary n z ≤ ∑ y, live A region (fun _ _ => false) t y := by
  rw [← boundaryFlux hn z A weights locality uphill]
  exact survive A region _ (cold hn).1 (by rw [weights,(cold hn).2,pow_zero]) t
end
end DeepThought.BeatThermal
