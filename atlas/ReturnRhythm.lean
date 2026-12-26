import Mathlib
-- The checker prepends the exact sources ReturnPhase and UnknownStep.
namespace DeepThought.ReturnRhythm
open DeepThought.ReturnPhase DeepThought.UnknownStep
noncomputable section
variable {X C : Type} [AddCommGroup C] (P : Paths X (ℤ × C)) (o : X)

def quiet := ∀ b : C, P.rel o o (0,b) → b = 0

theorem repeats {a : C} (one : P.rel o o (1,a)) (k : ℤ) :
    P.rel o o (k,k • a) := by
  have h : ((1,a) : ℤ × C) ∈ loops P o := one
  have t := (loops P o).zsmul_mem h k
  rw [Prod.smul_mk, zsmul_eq_mul,mul_one] at t
  exact t

theorem same_count {k : ℤ} {a b : C} (h : quiet P o)
    (u : P.rel o o (k,a)) (v : P.rel o o (k,b)) : a = b := by
  have d := P.chain u (P.back v)
  apply sub_eq_zero.mp
  apply h
  simpa [Prod.mk_add_mk, Prod.neg_mk, sub_eq_add_neg] using d

theorem criterion {a : C} (one : P.rel o o (1,a)) :
    quiet P o ↔ ∀ k b, P.rel o o (k,b) → b = k • a := by
  constructor
  · exact fun h k b hb => same_count P o h hb (repeats P o one k)
  · intro h b hb
    simpa using h 0 b hb

theorem ambiguous {a : C} (one : P.rel o o (1,a)) (h : ¬ quiet P o) (k : ℤ) :
    ∃ b, P.rel o o (k,b) ∧ b ≠ k • a := by
  unfold quiet at h
  push Not at h
  obtain ⟨b,u,v⟩ := h
  refine ⟨k • a + b,?_,by simpa using v⟩
  simpa [Prod.mk_add_mk] using P.chain (repeats P o one k) u

-- Each endpoint can have a distinct phase offset.
theorem local_offset {a : C} (one : P.rel o o (1,a)) (h : quiet P o)
    {x : X} {i j : ℤ} {b c : C} (u : P.rel o x (i,b)) (v : P.rel o x (j,c)) :
    b - i • a = c - j • a := by
  have t : P.rel o o (i-j,b-c) := by
    simpa [Prod.mk_add_mk,Prod.neg_mk,sub_eq_add_neg] using P.chain u (P.back v)
  have e := (criterion P o one).mp h _ _ t
  rw [sub_smul] at e
  rw [sub_eq_iff_eq_add.mp e]
  abel

theorem from_two_three {a b : C} (two : P.rel o o (2,a)) (three : P.rel o o (3,b)) :
    P.rel o o (1,b-a) := by
  have t := P.chain three (P.back two)
  simpa [Prod.mk_add_mk,Prod.neg_mk,sub_eq_add_neg] using t

/-- A state-dependent phase correction is exactly what cancels local detours. -/
theorem potential {a : C} (one : P.rel o o (1,a))
    (connected : ∀ x, ∃ u, P.rel o x u) :
    quiet P o ↔ ∃ f : X → C, ∀ x y k b, P.rel x y (k,b) →
      b = k • a + f y - f x := by
  constructor
  · intro h
    choose u hu using connected
    refine ⟨fun x => (u x).2 - (u x).1 • a, ?_⟩
    intro x y k b edge
    have path : P.rel o y ((u x).1+k,(u x).2+b) := P.chain (hu x) edge
    have t := local_offset P o one h path (show P.rel o y ((u y).1,(u y).2) from hu y)
    rw [add_smul] at t
    dsimp only
    rw [← t]
    abel
  · rintro ⟨f,h⟩ b hb
    simpa using h o o 0 b hb

theorem residual {a : C} (one : P.rel o o (1,a)) (k : ℤ) (b : C) :
    P.rel o o (k,b) ↔ P.rel o o (0,b-k • a) := by
  constructor
  · intro t
    simpa [Prod.mk_add_mk,Prod.neg_mk,sub_eq_add_neg] using P.chain t (P.back (repeats P o one k))
  · intro t
    simpa [Prod.mk_add_mk] using P.chain t (repeats P o one k)

variable (Q : Paths X (ℤ × Real.Angle))

def output (z w : ℝ) (p : ℕ → Real.Angle) (n : ℕ) :=
  z * (p n).cos + w * (p n).sin

theorem shape (a z w : ℝ) (one : Q.rel o o (1,(a : Real.Angle))) (h : quiet Q o)
    (p : ℕ → Real.Angle) (hit : ∀ n : ℕ, Q.rel o o (n,p n)) :
    output z w p = wave a z w := by
  funext n
  have e := (criterion Q o one).mp h n _ (hit n)
  have r : p n = (↑((n:ℝ)*a) : Real.Angle) := by rw [e]; simp
  unfold output wave
  rw [r,Real.Angle.cos_coe,Real.Angle.sin_coe]

theorem replay_returns (a z w : ℝ) (one : Q.rel o o (1,(a : Real.Angle))) (h : quiet Q o)
    (p : ℕ → Real.Angle) (hit : ∀ n : ℕ, Q.rel o o (n,p n)) (n : ℕ) :
    let x := output z w p
    tick^[n] (fit x,x 0,x 1) = (fit x,x n,x (n+1)) := by
  dsimp only
  rw [shape o Q a z w one h p hit]
  exact replay (recurrence a z w) n

end
end DeepThought.ReturnRhythm
