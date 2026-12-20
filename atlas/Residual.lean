import SideBit
namespace DeepThought.Residual
open DeepThought.Selector DeepThought.Temporal DeepThought.HighOrder DeepThought.SideBit
noncomputable section
variable {n t : ℕ}

def sign (j : Tag) : ℤ := if j = 4 then -1 else 1
def parity (y : Output n) := ∏ i, sign (y i)
def reference (x : Input n) := parity (batch (fun _ => 0) x)
def matchAt (s : State n) (x : Input n) := reference x = parity (batch s x)
instance (s : State n) (x : Input n) : Decidable (matchAt s x) := by
  unfold matchAt; infer_instance

theorem binary (y : Output n) : parity y = 1 ∨ parity y = -1 := by
  have h : |parity y| = 1 := by
    rw [parity,Finset.abs_prod]
    exact Finset.prod_eq_one (fun i _ => by unfold sign; split <;> decide)
  rcases le_total 0 (parity y) with p|p
  · rw [abs_of_nonneg p] at h; exact Or.inl h
  · rw [abs_of_nonpos p] at h; exact Or.inr (by omega)

theorem single (s : Fin 3) :
    ∑ x : Cell, sign (emit 0 x) * sign (emit s x) = if s = 0 then 25 else 21 := by
  rw [Fintype.sum_prod_type]
  revert s
  decide

def matchCount (s : State n) : ℤ := ∑ x, if matchAt s x then (1:ℤ) else 0

theorem exactCount (s : State n) :
    2 * matchCount s = 25^n + ∏ i, (if s i = 0 then (25:ℤ) else 21) := by
  have localEq (x : Input n) :
      2*(if matchAt s x then (1:ℤ) else 0) =
      1 + ∏ i, sign (emit 0 (x i)) * sign (emit (s i) (x i)) := by
    rw [Finset.prod_mul_distrib]
    change 2*(if matchAt s x then (1:ℤ) else 0) = 1 + reference x * parity (batch s x)
    unfold matchAt reference
    rcases binary (batch (fun _ => 0) x) with a|a <;>
      rcases binary (batch s x) with b|b <;> simp [a,b]
  unfold matchCount
  rw [Finset.mul_sum]
  simp only [localEq,Finset.sum_add_distrib]
  rw [← Fintype.prod_sum (fun i (p : Cell) => sign (emit 0 p) * sign (emit (s i) p))]
  simp [single,Input,Cell]

theorem cap (s : State (n+1)) (active : ∃ i, s i ≠ 0) :
    matchCount s ≤ 23 * 25^n := by
  obtain ⟨i,hi⟩ := active
  let f := fun j => if s j = 0 then (25:ℤ) else 21
  have aux (S : Finset (Fin (n+1))) : ∏ j ∈ S, f j ≤ 25^S.card := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S h ih =>
      rw [Finset.prod_insert h,Finset.card_insert_of_notMem h,pow_succ']
      have a : 0 ≤ f j ∧ f j ≤ 25 := by unfold f; split <;> decide
      exact (mul_le_mul_of_nonneg_left ih a.1).trans
        (mul_le_mul_of_nonneg_right a.2 (by positivity))
  have eq := exactCount s
  change 2 * matchCount s = 25^(n+1) + ∏ j, f j at eq
  rw [← Finset.mul_prod_erase _ f (Finset.mem_univ i),show f i = 21 by simp [f,hi],pow_succ] at eq
  have le := aux (Finset.univ.erase i)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at le
  simp only [Nat.add_sub_cancel] at le
  linarith

def readPair (F : Law (n+1)) (s : State (n+1)) (p : Stim n) : Bool × Bool :=
  (decide (reference p.2 = 1),decide (parity (batch (F s (batch s p.1)) p.2) = 1))

def hitsBlind (s : State (n+1)) (p : Fin t → Stim n) :=
  correct (keep (readPair retain s ∘ p)) (keep (readPair erase s ∘ p))

theorem hitsEq (s : State (n+1)) (p : Fin t → Stim n) :
    hitsBlind s p = 2 - (if ∀ i, matchAt s (p i).2 then 1 else 0) := by
  have a : keep (readPair erase s ∘ p) = false := by
    apply decide_eq_false
    rintro ⟨i,h⟩
    exact h rfl
  have b : keep (readPair retain s ∘ p) = true ↔ ¬ ∀ i, matchAt s (p i).2 := by
    unfold keep
    rw [decide_eq_true_eq,not_forall]
    apply exists_congr
    intro i
    change (decide (reference (p i).2 = 1) ≠ decide (parity (batch s (p i).2) = 1)) ↔ _
    unfold matchAt reference
    rcases binary (batch (fun _ => 0) (p i).2) with u|u <;>
      rcases binary (batch s (p i).2) with v|v <;> simp [u,v]
  unfold hitsBlind correct
  rw [a]
  split_ifs <;> grind


def miss (s : State (n+1)) (c : ℕ) : ℤ :=
  ∑ p : Stim n, if matchAt s p.2 then wt c p else 0

theorem project (s : State (n+1)) (c : ℕ) :
    miss s c = 25^(n+1) * floorWeight (n+1) c * matchCount s := by
  have zero : ∑ x : Input (n+1), mark x = 0 := by
    unfold mark
    rw [← Fintype.prod_sum (fun (_ : Fin (n+1)) (p : Cell) => g p)]
    have z : ∑ p : Cell, g p = 0 := by rw [Fintype.sum_prod_type]; decide
    simp [z]
  unfold miss matchCount
  rw [Fintype.sum_prod_type,Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : matchAt s z
  · simp only [h,ite_true,mul_one,wt,W,Finset.sum_add_distrib,← Finset.sum_mul,
      zero,zero_mul,add_zero,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [show (Fintype.card (Input (n+1)) : ℤ) = 25^(n+1) from Coupling.count _]
  · simp [h]

theorem missed (s : State (n+1)) (c t : ℕ) :
    ∑ p : Fin t → Stim n, (if ∀ i, matchAt s (p i).2 then tapeWeight c p else 0) =
      (miss s c)^t := by
  have b := Fintype.prod_sum (fun (_ : Fin t) (p : Stim n) => if matchAt s p.2 then wt c p else 0)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.prod_ite_zero,
    Finset.mem_univ,forall_true_left] at b
  exact b.symm

theorem universal (s : State (n+1)) (active : ∃ i, s i ≠ 0)
    (c t : ℕ) (many : 9 ≤ t) :
    3 * (∑ p : Fin t → Stim n, tapeWeight c p) ≤
    2 * ∑ p : Fin t → Stim n, tapeWeight c p * hitsBlind s p := by
  have m : 0 ≤ miss s c := by
    unfold miss
    apply Finset.sum_nonneg
    intro p _
    split
    · exact (HighOrder.positive _ _ _).le
    · exact le_rfl
  have small : miss s c ≤ copies n c * 23 := by
    rw [project]
    unfold copies
    rw [mul_assoc _ (25^n) 23,mul_comm ((25:ℤ)^n)]
    exact mul_le_mul_of_nonneg_left (cap s active) (by unfold floorWeight; positivity)
  have power := pow_le_pow_left₀ m small t
  have aux (p : Fin t → Stim n) :
      tapeWeight c p * hitsBlind s p = tapeWeight c p * 2 -
        (if ∀ i, matchAt s (p i).2 then tapeWeight c p else 0) := by
    rw [hitsEq]
    split_ifs <;> ring
  apply ((threshold n c t).mpr many).trans
  apply mul_le_mul_of_nonneg_left _ (by decide)
  simp only [aux,Finset.sum_sub_distrib,← Finset.sum_mul,totalWeight,missed,exactHits]
  rw [mul_pow] at power
  rw [mul_pow]
  linarith

/-- Restrict the second input to the cube of cells swapped by trit one. -/
def cube (S : Finset (Fin n)) : Input n := fun i => if i ∈ S then probe else east
def singleton (i : Fin n) : State n := fun j => if j = i then 1 else 0

theorem across (S : Finset (Fin n)) (i : Fin n) (h : i ∉ S) :
    batch (singleton i) (cube S) = batch (fun _ => 0) (cube (insert i S)) := by
  funext j
  by_cases e : j = i
  · subst j
    simp only [batch,singleton,cube,ite_true,Finset.mem_insert_self,ite_eq_right h]
    decide
  · simp [batch,singleton,cube,e]

/-- A bit computed before the second response that lets a detector catch
all diagnostic one-site changes with no false alarm must alternate on edges. -/
theorem forcedParity (bit : Input n → Bool) (alarm : Bool → Output n → Bool)
    (safe : ∀ x, alarm (bit x) (batch (fun _ => 0) x) = false)
    (catchAll : ∀ S : Finset (Fin n), ∀ i ∉ S,
      alarm (bit (cube S)) (batch (singleton i) (cube S)) = true)
    (S : Finset (Fin n)) :
    (if bit (cube S) then (-1:ℤ) else 1) =
      (-1:ℤ)^S.card * (if bit (cube ∅) then -1 else 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S h ih =>
    have ne : bit (cube S) ≠ bit (cube (insert i S)) := by
      intro eq
      have a := catchAll S i h
      rw [across S i h,eq,safe] at a
      contradiction
    rw [Finset.card_insert_of_notMem h,pow_succ',mul_assoc,← ih]
    have alt : ∀ u v : Bool, u ≠ v →
        (if v then (-1:ℤ) else 1) = -1 * (if u then -1 else 1) := by decide
    exact alt _ _ ne

end
end DeepThought.Residual
