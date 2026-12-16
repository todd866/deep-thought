import KickCount

/-! One bit asks whether the first row of a reversible ring is
invariant under a given power of the shift. On a ring of size 3w
a shift of w tests equality of three blocks. -/
namespace DeepThought.FormSignal
open Function KickFlow KickScale
variable {n : ℕ}

def rotate (d : Equiv.Perm (Fin n)) (w : ℕ) (x : Pair n) : Pair n :=
  (shift (d^w) x.1,shift (d^w) x.2)

def signal (d : Equiv.Perm (Fin n)) (w : ℕ) (x : Pair n) : Prop :=
  x.1 = shift (d^w) x.1

def project (d : Equiv.Perm (Fin n)) (w : ℕ) (x : Pair n) := x + rotate d w x

theorem commute (d : Equiv.Perm (Fin n)) (w t : ℕ) (x : Pair n) :
    run d t (rotate d w x) = rotate d w (run d t x) := by
  induction w with
  | zero => simp only [rotate,pow_zero]; rfl
  | succ w ih =>
    have step (y : Pair n) : rotate d (w+1) y = rotate d 1 (rotate d w y) := by
      unfold rotate
      rw [pow_succ',pow_one]
      rfl
    rw [step,step]
    unfold rotate
    rw [pow_one,equivariant]
    unfold rotate at ih
    rw [ih]

theorem quotient_run (d : Equiv.Perm (Fin n)) (w t : ℕ) (x : Pair n) :
    project d w (run d t x) = run d t (project d w x) := by
  rw [project,project,linear,commute]

theorem event (d : Equiv.Perm (Fin n)) (w : ℕ) (x : Pair n) :
    signal d w x ↔ (project d w x).1 = 0 := by
  change x.1 = shift (d^w) x.1 ↔ x.1 + shift (d^w) x.1 = 0
  rw [← twice x.1,add_right_inj,eq_comm]

theorem pair_test (d : Equiv.Perm (Fin n)) (w : ℕ) (x : Pair n) :
    signal d w x ∧ signal d w (tick d x) ↔ rotate d w x = x := by
  rw [Prod.ext_iff]
  exact and_congr eq_comm eq_comm

theorem persistent (d : Equiv.Perm (Fin n)) (w t : ℕ) (x : Pair n) :
    signal d w (run d t x) ∧ signal d w (run d (t+1) x) ↔
      ∀ s, signal d w (run d s x) := by
  refine ⟨fun h s => ?_, fun h => ⟨h t,h (t+1)⟩⟩
  have step : run d (t+1) x = tick d (run d t x) := iterate_succ_apply' _ _ _
  rw [step,pair_test,← commute] at h
  have fixed := (invertible d t).1 h
  apply ((pair_test _ _ _).mpr _).1
  rw [← commute,fixed]

theorem still (d : Equiv.Perm (Fin n)) (x : Pair n) (h : tick d x = x) : x = 0 := by
  have a : x.2 = x.1 := congrArg Prod.fst h
  have b : shift d (x.1+x.2) = x.2 := congrArg Prod.snd h
  rw [a,twice] at b
  have z : x.1 = 0 := b.symm
  exact Prod.ext z (a.trans z)

theorem changes (d : Equiv.Perm (Fin n)) (w : ℕ) (x : Pair n)
    (h : ¬ signal d w x) : tick d x ≠ x := by
  intro e
  apply h
  rw [still d x e]
  rfl

end DeepThought.FormSignal
