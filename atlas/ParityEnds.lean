import ParityBoundary
namespace DeepThought.ParityEnds
open DeepThought.TransitionErrors DeepThought.ParityBoundary
noncomputable section
variable {M : Type} (r : Reader M)

def V (i : ℕ) := (next r)^[i] (chain r 0)
def bit (i : ℕ) (s : M) := r.guess ((r.step false)^[i] s) false
def swap : Equiv.Perm M := (r.step false).symm.trans (r.step true)

theorem diff (i : ℕ) (s : M) : (V r (i+1) s ^^ V r i s) = bit r (i+1) s := by
  induction i generalizing s with
  | zero => simp [V,bit,chain,next,Bool.xor_comm]
  | succ i ih =>
    have stepEq (j : ℕ) (x : M) : V r (j+1) x = (r.guess x false ^^ V r j (r.step false x)) := by
      simp only [V,Function.iterate_succ_apply',next]
    rw [stepEq (i+1),stepEq i s]
    have q : bit r (i+1+1) s = bit r (i+1) (r.step false s) := rfl
    rw [q,← ih]
    simp [Bool.xor_left_comm,Bool.xor_comm]

theorem changes (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

variable [Fintype M]
theorem symmetry (k : ℕ) (L : M → Bool) (h : EndZero r (k+2) L) (s : M) :
    (∀ i : ℕ, 0 < i → i < k+1 → bit r i (swap r s) = bit r i s) ∧
    (bit r 0 (swap r s) ^^ bit r (k+1) (swap r s)) = !(bit r 0 s ^^ bit r (k+1) s) := by
  obtain ⟨step,fin⟩ := (criterion r (k+1) (chain r 0) L).mp ((initial r _ L).mp h)
  let t := (r.step false).symm s
  have e : r.step false t = s := Equiv.apply_symm_apply _ _
  have c (i : ℕ) (hi : i < k+1) :
      (V r i (swap r s) ^^ V r i s) = (r.guess t true ^^ r.guess t false) := by
    have a := (step i hi t true).trans (step i hi t false).symm
    rw [e] at a
    change (r.guess t true ^^ V r i (swap r s)) = (r.guess t false ^^ V r i s) at a
    revert a
    generalize r.guess t true = x; generalize r.guess t false = y
    generalize V r i (swap r s) = u; generalize V r i s = v
    cases x <;> cases y <;> cases u <;> cases v <;> decide
  have flip : (V r (k+1) (swap r s) ^^ V r (k+1) s) = true := by
    have a := (fin t true).trans (fin t false).symm
    rw [e] at a
    change (true ^^ V r (k+1) (swap r s)) = (false ^^ V r (k+1) s) at a
    revert a
    generalize V r (k+1) (swap r s) = u; generalize V r (k+1) s = v
    cases u <;> cases v <;> decide
  constructor
  · rintro (_|i) hi lt
    · omega
    have z : (bit r (i+1) (swap r s) ^^ bit r (i+1) s) = false := by
      rw [← diff,← diff,changes,c _ lt,c i (by omega)]
      simp
    simpa using z
  · have z : ((bit r 0 (swap r s) ^^ bit r (k+1) (swap r s)) ^^
        (bit r 0 s ^^ bit r (k+1) s)) = true := by
      rw [changes,← diff,← diff,changes (V r (k+1) (swap r s)),flip]
      change ((V r 0 (swap r s) ^^ V r 0 s) ^^ (true ^^ (V r k (swap r s) ^^ V r k s))) = true
      rw [c 0 (by omega),c k (by omega)]
      simp
    revert z
    generalize (bit r 0 (swap r s) ^^ bit r (k+1) (swap r s)) = u
    generalize (bit r 0 s ^^ bit r (k+1) s) = v
    cases u <;> cases v <;> decide
end
end DeepThought.ParityEnds
