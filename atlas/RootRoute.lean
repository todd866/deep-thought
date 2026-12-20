import RootCoin
noncomputable section
namespace DeepThought.RootRoute
open CurvatureTable TorusEncoding BalancedTorus PhaseGain RootProbes RootCoin

def path : (d : ℕ) → Circle → Config d
  | 0,s => place (d:=0) s 1
  | d+1,s => place (d:=d+1) 1 (path d s)

theorem slot (d : ℕ) :
    ∃ j, ∀ s : Circle, path d s j = s ∧ ∀ i, i ≠ j → path d s i = 1 := by
  induction d with
  | zero =>
    refine ⟨root 0,fun s => ⟨rfl,fun i h => ?_⟩⟩
    exact (h (show (i : Fin 1) = root 0 from @Subsingleton.elim (Fin 1) _ _ _)).elim
  | succ d ih =>
    obtain ⟨j,h⟩ := ih
    refine ⟨(Fin.castAdd (nodes (d+1)) j).succ,fun s => ⟨?_,?_⟩⟩
    · simp only [path,place,Fin.cons_succ,Fin.append_left]
      exact (h s).1
    · intro i
      change Fin (nodes (d+1) + nodes (d+1) + 1) at i
      cases i using Fin.cases with
      | zero => intro _; rfl
      | succ i =>
        intro ne
        cases i using Fin.addCases with
        | left i =>
          simp only [path,place,Fin.cons_succ,Fin.append_left]
          apply (h s).2
          intro e
          subst i
          exact ne rfl
        | right i => simp only [path,place,Fin.cons_succ,Fin.append_right]

theorem route (d : ℕ) :
    ∃ j, ∀ s : Circle, sign d s ∘ Equiv.swap j (root d) = path d s := by
  obtain ⟨j,h⟩ := slot d
  refine ⟨j,fun s => ?_⟩
  funext i
  rw [Function.comp_apply]
  by_cases e : i = j
  · subst i
    rw [Equiv.swap_apply_left,(h s).1]
    rfl
  rw [(h s).2 i e]
  have outside (k : Fin (nodes d + nodes d + 1)) (hk : k ≠ root d) : sign d s k = 1 := by
    cases k using Fin.cases with
    | zero => exact (hk rfl).elim
    | succ k => rfl
  apply outside
  intro eq
  exact e ((Equiv.swap j (root d)).injective (eq.trans (Equiv.swap_apply_left j (root d)).symm))

theorem gap (d : ℕ) (a : ℝ) :
    4^(d+1) * cost (d+1) a a (path d 1) (path d (-1)) = 4*(2^(d+1)-1+a)^2 := by
  induction d generalizing a with
  | zero => rw [path,path,bottom]; ring
  | succ d ih =>
    rw [path,path,placed,pow_succ (4:ℝ) (d+1),pow_succ (2:ℝ) (d+1)]
    have t := ih (branch a 1).re
    simp [branch] at t ⊢
    linarith

theorem optimal (d : ℕ) (z w : Config d) (h : input z w = 4) :
    output (read d z) (read d w) ≤ output (read d (path d 1)) (read d (path d (-1))) := by
  have t := PhaseGain.upper (d+1) 0 0 1 (by norm_num) (by norm_num) (by norm_num) z w
  rw [h] at t
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 4^(d+1))
  unfold RootProbes.read
  unfold cost at t
  have g := gap d 0
  unfold cost at g
  rw [g]
  linarith

def bias (d : ℕ) := 1 - 1 / scale d

theorem positive (d : ℕ) : 0 < bias d := by
  have h : 1 < scale d := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero d)
  unfold bias
  rw [sub_pos, div_lt_iff₀ (by linarith : 0 < scale d), one_mul]
  exact h

theorem separation (d : ℕ) :
    output (read d (path d 1)) (read d (path d (-1))) = 4 * bias d ^ 2 := by
  have h := gap d 0
  rw [show (4:ℝ)^(d+1) = (scale d)^2 by
    unfold scale; rw [← pow_mul,mul_comm,pow_mul]; norm_num,add_zero] at h
  change scale d ^ 2 * output (read d (path d 1)) (read d (path d (-1))) =
    4 * (scale d - 1)^2 at h
  have p : 0 < scale d := by unfold scale; positivity
  apply mul_left_cancel₀ (pow_ne_zero 2 p.ne')
  rw [h]
  unfold bias
  field_simp

def probe (d : ℕ) (x : Bool) : Record d := fun i =>
  let a := read d (path d 1) i
  let b := read d (path d (-1)) i
  (a+b)/2 + (if x then 1 else -1) * (1/bias d) * (a-b)/2

theorem mean (d : ℕ) (z : Bool) (i) :
    ticket (bias d) z true * probe d true i + ticket (bias d) z false * probe d false i =
      read d (path d (if z then 1 else -1)) i := by
  have h := (positive d).ne'
  cases z <;> simp only [ticket,probe,Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false]
    <;> field_simp <;> ring

theorem diameter (d : ℕ) : output (probe d true) (probe d false) = 4 := by
  calc
    _ = (1 / bias d)^2 * output (read d (path d 1)) (read d (path d (-1))) := by
      unfold output
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [probe,ite_true,Bool.false_eq_true,ite_false]
      ring
    _ = 4 := by
      rw [separation]
      have h := positive d
      field_simp

theorem accuracy (d : ℕ) (z : Bool) :
    ticket (bias d) z z = 1 - 1/(2 * scale d) := by
  simp only [ticket,ite_true,bias]
  have h : 0 < scale d := by unfold scale; positivity
  field_simp
  ring

end DeepThought.RootRoute
