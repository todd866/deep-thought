import Trials
namespace DeepThought.SideBit
open DeepThought.Selector DeepThought.Temporal DeepThought.HighOrder DeepThought.Trials
noncomputable section
variable {n t : ℕ}

abbrev Stim (n : ℕ) := Input (n+1) × Input (n+1)
def cell (p : Stim n) : Cell := p.2 0
def tagBit (y : Tag) : Bool := decide (y = 4)
def flag (x : Cell) := tagBit (emit 0 x)
def quiet (x : Cell) := flag x = tagBit (emit 1 x)
instance (x : Cell) : Decidable (quiet x) := by unfold quiet; infer_instance

theorem localTest (x : Cell) : quiet x ↔ emit 1 x = emit 0 x := by
  revert x
  decide

theorem quietCount : (∑ x : Cell, if quiet x then (1:ℤ) else 0) = 23 := by
  rw [Fintype.sum_prod_type]
  decide

def response (F : Law (n+1)) (p : Stim n) : Record (n+1) :=
  let y := batch (start n) p.1
  (y, batch (F (start n) y) p.2)

theorem fullMatch (p : Stim n) : response retain p = response erase p ↔ quiet (cell p) := by
  rw [localTest]
  constructor
  · intro h
    exact congrFun (congrArg Prod.snd h) 0
  · intro h
    refine Prod.ext rfl ?_
    change batch (start n) p.2 = batch (fun _ => 0) p.2
    funext i
    by_cases e : i = 0
    · subst i; exact h
    · simp [batch,start,e]

def observed (F : Law (n+1)) (p : Stim n) := (flag (cell p),tagBit ((response F p).2 0))

/-- Guess retention on the first mismatch. Otherwise guess reset. -/
def keep (r : Fin t → Bool × Bool) : Bool := decide (∃ i, (r i).1 ≠ (r i).2)

def correct (a b : Bool) : ℤ := (if a then 1 else 0) + (if b then 0 else 1)

def hits (p : Fin t → Stim n) :=
  correct (keep (observed retain ∘ p)) (keep (observed erase ∘ p))

theorem hitCount (p : Fin t → Stim n) :
    hits p = 2 - (if ∀ i, quiet (cell (p i)) then 1 else 0) := by
  have a : keep (observed erase ∘ p) = false := by
    apply decide_eq_false
    rintro ⟨i,h⟩
    exact h rfl
  have b : keep (observed retain ∘ p) = true ↔ ¬ ∀ i, quiet (cell (p i)) := by
    unfold keep
    rw [decide_eq_true_eq,not_forall]
    rfl
  unfold hits correct
  rw [a]
  split_ifs <;> grind

theorem bestPossible (p : Fin t → Stim n)
    (guess : (Fin t → Stim n) → (Fin t → Record (n+1)) → Bool) :
    correct (guess p (response retain ∘ p)) (guess p (response erase ∘ p)) ≤ hits p := by
  rw [hitCount]
  by_cases h : ∀ i, quiet (cell (p i))
  · have e : response retain ∘ p = response erase ∘ p := funext (fun i => (fullMatch _).mpr (h i))
    rw [e,ite_eq_left h]
    unfold correct
    split <;> decide
  · rw [ite_eq_right h]
    unfold correct
    split_ifs <;> decide

def wt (c : ℕ) (p : Stim n) := W c p.1 p.2
def copies (n c : ℕ) : ℤ := 25^(n+1) * floorWeight (n+1) c * 25^n

theorem projection (n c : ℕ) (f : Cell → ℤ) :
    ∑ p : Stim n, wt c p * f (cell p) = copies n c * ∑ x, f x := by
  have zero : ∑ x : Input (n+1), mark x = 0 := by
    unfold mark
    rw [← Fintype.prod_sum (fun (_ : Fin (n+1)) (p : Cell) => g p)]
    have z : ∑ p : Cell, g p = 0 := by rw [Fintype.sum_prod_type]; decide
    simp [z]
  have inner (z : Input (n+1)) : ∑ x, W c x z = 25^(n+1) * floorWeight (n+1) c := by
    simp only [W,Finset.sum_add_distrib,← Finset.sum_mul,zero,zero_mul,add_zero,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [show (Fintype.card (Input (n+1)) : ℤ) = 25^(n+1) from Coupling.count _]
  have outer : ∑ z : Input (n+1), f (z 0) = 25^n * ∑ x, f x := by
    rw [← Equiv.sum_comp (Fin.consEquiv (n := n) (fun _ => Cell)),Fintype.sum_prod_type]
    simp [← Finset.mul_sum,Cell]
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [wt,cell,← Finset.sum_mul,inner,← Finset.mul_sum,outer,copies,mul_assoc]

def tapeWeight (c : ℕ) (p : Fin t → Stim n) := ∏ i, wt c (p i)
def silent (p : Fin t → Stim n) := ∀ i, quiet (cell (p i))
instance (p : Fin t → Stim n) : Decidable (silent p) := by unfold silent; infer_instance

theorem totalWeight (n c t : ℕ) :
    ∑ p : Fin t → Stim n, tapeWeight c p = (copies n c * 25)^t := by
  have a : ∑ p : Stim n, wt c p = copies n c * 25 := by
    simpa [Cell] using projection n c (fun _ => 1)
  unfold tapeWeight
  rw [← Fintype.prod_sum (fun (_ : Fin t) (p : Stim n) => wt c p)]
  simp [a]

theorem silentWeight (n c t : ℕ) :
    ∑ p : Fin t → Stim n, (if silent p then tapeWeight c p else 0) =
      (copies n c * 23)^t := by
  have a : (∑ p : Stim n, if quiet (cell p) then wt c p else 0) = copies n c * 23 := by
    have h := projection n c (fun x => if quiet x then 1 else 0)
    rw [quietCount] at h
    simpa [mul_ite] using h
  have b := Fintype.prod_sum (fun (_ : Fin t) (p : Stim n) => if quiet (cell p) then wt c p else 0)
  simp only [a,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.prod_ite_zero,
    Finset.mem_univ,forall_true_left] at b
  exact b.symm

def successes (n c t : ℕ) := ∑ p : Fin t → Stim n, tapeWeight c p * hits p

theorem exactHits (n c t : ℕ) :
    successes n c t = (copies n c)^t * (2*25^t-23^t) := by
  have aux (p : Fin t → Stim n) :
      tapeWeight c p * hits p = tapeWeight c p * 2 - (if silent p then tapeWeight c p else 0) := by
    rw [hitCount]
    unfold silent
    split_ifs <;> ring
  unfold successes
  simp only [aux,Finset.sum_sub_distrib,← Finset.sum_mul,totalWeight,silentWeight,mul_pow]
  ring

theorem threshold (n c t : ℕ) :
    3 * (∑ p : Fin t → Stim n, tapeWeight c p) ≤ 2 * successes n c t ↔ 9 ≤ t := by
  rw [totalWeight,exactHits,mul_pow]
  have h : 0 < copies n c ^ t := by unfold copies floorWeight; positivity
  have eq : 3 * (copies n c ^ t * 25^t) ≤ 2 * (copies n c ^ t * (2*25^t-23^t)) ↔
      2*(23:ℤ)^t ≤ 25^t := by
    rw [mul_left_comm, mul_left_comm (2:ℤ) (copies n c ^ t),mul_le_mul_iff_right₀ h]
    constructor <;> intro p <;> linarith
  rw [eq]
  clear eq h
  constructor
  · intro p
    by_contra! small
    interval_cases t <;> norm_num at p
  · intro big
    induction t,big using Nat.le_induction with
    | base => decide
    | succ t _ ih =>
      rw [pow_succ,pow_succ,← mul_assoc]
      exact mul_le_mul ih (by decide) (by decide) (by positivity)

theorem fullLower (n c t : ℕ)
    (guess : (Fin t → Stim n) → (Fin t → Record (n+1)) → Bool)
    (good : 3 * (∑ p : Fin t → Stim n, tapeWeight c p) ≤
      2 * ∑ p : Fin t → Stim n, tapeWeight c p *
        correct (guess p (response retain ∘ p)) (guess p (response erase ∘ p))) :
    9 ≤ t := by
  apply (threshold n c t).mp
  apply good.trans
  apply mul_le_mul_of_nonneg_left _ (by decide)
  apply Finset.sum_le_sum
  intro p _
  have h : 0 ≤ tapeWeight c p :=
    Finset.prod_nonneg (fun i _ => (HighOrder.positive c (p i).1 (p i).2).le)
  exact mul_le_mul_of_nonneg_left (bestPossible p guess) h

end
end DeepThought.SideBit
