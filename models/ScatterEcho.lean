import ScatterRing

/-! A ring of L+1 cells delays the first emission for L+1 steps.
With initially quiet cells, feedback first affects the assembly at L+2. -/
namespace DeepThought.ScatterEcho
open ScatterGate ScatterRing
noncomputable section

variable {ι : Type} [Fintype ι] {L : ℕ}

/-- Until the first emission comes round, the incoming cells are the
original ones in order. This identity allows arbitrary initial contents. -/
theorem incoming (x : State ι (L+1)) (t : ℕ) (ht : t ≤ L) :
    cell (step^[t] x) 0 = cell x ⟨t, by omega⟩ := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih (step x) (by omega)]
    exact step_shift x ⟨t, by omega⟩

theorem first_return (x : State ι (L+1)) :
    cell (step^[L+1] x) 0 = emitted (assembly x) (cell x 0) := by
  rw [Function.iterate_succ_apply, incoming (step x) L le_rfl]
  exact step_last x

variable [Nonempty ι]

theorem mean (x : State ι (L+1)) (t : ℕ) :
    avg (assembly (step^[t] x)) = avg (assembly x) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', step_assembly, avg_visible, ih]

/-- A quiet cell has zero deviation. Its common level may be arbitrary. -/
theorem before_echo (x : State ι (L+1)) (quiet : ∀ j i, err (cell x j) i = 0)
    (t : ℕ) (ht : t ≤ L+1) (i : ι) :
    err (assembly (step^[t] x)) i = (3/5 : ℝ)^t * err (assembly x) i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', step_assembly, err_visible, incoming x t (by omega),
      quiet, ih (by omega), pow_succ]
    ring

/-- The first emission passed through the coupling 4/5 on the way out
and again on the way back, giving an additional 16/25 of the initial deviation. -/
theorem first_echo (x : State ι (L+1)) (quiet : ∀ j i, err (cell x j) i = 0) (i : ι) :
    err (assembly (step^[L+2] x)) i =
      ((3/5 : ℝ)^(L+2) + 16/25) * err (assembly x) i := by
  rw [Function.iterate_succ_apply', step_assembly, err_visible, first_return, err_emitted,
    quiet, before_echo x quiet (L+1) le_rfl, pow_succ]
  ring

/-- The initial assembly is (+1,+1,−1). Every cell starts at zero. -/
def twoAgainstOne (m : ℕ) : State (Fin 3) m :=
  WithLp.toLp 2 fun p => match p.1 with
    | none => if p.2 = 2 then -1 else 1
    | some _ => 0

/-- With at least three cells, all three signs are positive from tick 3
through the ring length. At the very next tick the dissenting sign returns. -/
theorem three_signs (L : ℕ) :
    let x := twoAgainstOne (L+1)
    (∀ t, 3 ≤ t → t ≤ L+1 → ∀ i, 0 < assembly (step^[t] x) i) ∧
    (∀ i, i ≠ 2 → 0 < assembly (step^[L+2] x) i) ∧
    assembly (step^[L+2] x) 2 < 0 := by
  intro x
  have quiet : ∀ j i, err (cell x j) i = 0 := by
    intro j i
    simp [x, twoAgainstOne, err, cell, avg]
  have a : avg (assembly x) = 1/3 := by
    norm_num [avg, Fin.sum_univ_three, assembly, x, twoAgainstOne]
  have value (t : ℕ) (i : Fin 3) (s : ℝ)
      (h : err (assembly (step^[t] x)) i = s * err (assembly x) i) :
      assembly (step^[t] x) i = 1/3 + s * ((if i = 2 then -1 else 1) - 1/3) := by
    have init : assembly x i = if i = 2 then -1 else 1 := rfl
    rw [err, mean, err, a, init] at h
    linarith
  have echo := fun i => value _ i _ (first_echo x quiet i)
  have pos : 0 < (3/5 : ℝ)^(L+2) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro t lo hi i
    rw [value _ i _ (before_echo x quiet t hi i)]
    have bound := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 3/5) (by norm_num) lo
    have ht : 0 < (3/5 : ℝ)^t := by positivity
    split <;> linarith
  · intro i hi
    rw [echo, ite_eq_right hi]
    linarith
  · rw [echo, ite_eq_left rfl]
    linarith

end
end DeepThought.ScatterEcho
