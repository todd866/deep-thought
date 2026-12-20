import PhaseSyndrome

namespace DeepThought.PhaseLatch
open DeepThought.PhaseSyndrome DeepThought.PhaseWordFlow DeepThought.PhaseProbe
open DeepThought.PhaseDriver DeepThought.PhaseRetention
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def toggle (a : Bool) (d : Bit) := decide (digit a + d = 1)

theorem value (a : Bool) (d : Bit) : digit (toggle a d) = digit a + d := by
  revert a d
  decide

theorem undo (a : Bool) (d : Bit) : toggle (toggle a d) (-d) = a := by
  revert a d
  decide

def swapParity (j : ι) (x : ι → Word) : ι → Word := fun i n =>
  if i = j then toggle (x i n) (parity x (Equiv.swap 0 1 n) - parity x n) else x i n

theorem transfer (j : ι) (x : ι → Word) (n : ℤ) :
    parity (swapParity j x) n = parity x (Equiv.swap 0 1 n) := by
  have rest : ∑ i ∈ Finset.univ.erase j, digit (swapParity j x i n) =
      ∑ i ∈ Finset.univ.erase j, digit (x i n) := by
    apply Finset.sum_congr rfl
    intro i h
    simp [swapParity,(Finset.mem_erase.mp h).1]
  have split (y : ι → Word) : parity y n =
      digit (y j n) + ∑ i ∈ Finset.univ.erase j, digit (y i n) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
  rw [split,rest,swapParity,ite_eq_left rfl,value,split x]
  abel

theorem twice (j : ι) (x : ι → Word) : swapParity j (swapParity j x) = x := by
  funext i n
  by_cases e : i = j
  · rw [swapParity,ite_eq_left e]
    rw [transfer,transfer,Equiv.swap_apply_self]
    simp only [swapParity,ite_eq_left e]
    exact neg_sub (parity x (Equiv.swap 0 1 n)) (parity x n) ▸
      undo (x i n) (parity x (Equiv.swap 0 1 n) - parity x n)
  · simp [swapParity,e]

def latch (j : ι) : Equiv.Perm (ι → Word) where
  toFun x := move (swapParity j x) 1
  invFun y := swapParity j (move y (-1))
  left_inv x := by
    have e (a : ι → Word) : move (move a 1) (-1) = a := by funext i n; simp [move,offset]
    dsimp only
    rw [e,twice]
  right_inv y := by
    dsimp only
    rw [twice]
    funext i n
    simp [move,offset]

theorem route (j : ι) (x : ι → Word) (n : ℤ) :
    parity (latch j x) n = parity x (Equiv.swap 0 1 (n+1)) :=
  transfer j x (n+1)

theorem held (j : ι) (x : ι → Word) (k : ℕ) :
    parity ((latch j ^ k) x) 0 = parity x 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply,route,zero_add,Equiv.swap_apply_right,ih]

theorem readable (j : ι) (x : ι → Word) (k : ℕ) (p : ι → State)
    (e : ∀ i, |(p i).2 - (state ((latch j ^ k) x) i).2| < 1/25) :
    read p = parity x 0 := by
  exact (noisy ((latch j ^ k) x) 0 p (by simpa [PhaseSyndrome.state,sample] using e)).trans (held j x k)

def flipRow (i : ι) (x : ι → Word) : ι → Word := fun r n =>
  if r = i then !(x r n) else x r n

theorem opposite (i : ι) (x : ι → Word) (n : ℤ) :
    parity (flipRow i x) n = parity x n + 1 := by
  have rest : ∑ r ∈ Finset.univ.erase i, digit (flipRow i x r n) =
      ∑ r ∈ Finset.univ.erase i, digit (x r n) := by
    apply Finset.sum_congr rfl
    intro r h
    simp [flipRow,(Finset.mem_erase.mp h).1]
  have split (y : ι → Word) : parity y n =
      digit (y i n) + ∑ r ∈ Finset.univ.erase i, digit (y r n) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have t : ∀ a : Bool, digit (!a) = digit a + 1 := by decide
  rw [split,rest,split x,flipRow,ite_eq_left rfl,t]
  abel

theorem symmetry (j i : ι) (x : ι → Word) :
    latch j (flipRow i x) = flipRow i (latch j x) := by
  have t : ∀ a : Bool, ∀ d : Bit, toggle (!a) d = !(toggle a d) := by decide
  funext r n
  change swapParity j (flipRow i x) r (n+1) =
    (if r = i then !(swapParity j x r (n+1)) else swapParity j x r (n+1))
  simp only [swapParity,opposite,flipRow,add_sub_add_right_eq_sub]
  split_ifs <;> simp [t]

theorem privateBit (j i : ι) (x : ι → Word) :
    ∃ y, parity y 0 ≠ parity x 0 ∧
      ∀ k : ℕ, ∀ r, r ≠ i → (latch j ^ k) y r = (latch j ^ k) x r := by
  have e (k : ℕ) : (latch j ^ k) (flipRow i x) = flipRow i ((latch j ^ k) x) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply,ih,symmetry,Equiv.Perm.mul_apply]
  refine ⟨flipRow i x,by rw [opposite]; simp,fun k r hr => ?_⟩
  rw [e]
  funext n
  simp [flipRow,hr]

theorem displaced (j : ι) (x : ι → Word) :
    parity (latch j x) (-1) = parity x 1 := by
  rw [route,neg_add_cancel,Equiv.swap_apply_left]

theorem feedback (j : ι) (x : ι → Word) (p q : ι → State)
    (hp : ∀ i, |(p i).2 - (sample (seed (x i)) 0).2| < 1/25)
    (hq : ∀ i, |(q i).2 - (sample (seed (x i)) 1).2| < 1/25) :
    swapParity j x j 0 = toggle (x j 0) (read q - read p) ∧
    swapParity j x j 1 = toggle (x j 1) (read p - read q) := by
  rw [noisy x 0 p hp,noisy x 1 q hq]
  simp [swapParity]

end
end DeepThought.PhaseLatch
