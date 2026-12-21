import SlipTransit
namespace DeepThought.SlipReslice
open SlipTransit
noncomputable section
abbrev History := ℕ → ℤ → R

-- Site zero is an unrestricted source. Rotor i+1 reads site i.
def law (f : ℕ → ℕ) (d : ℕ) (x : History) :=
  ∀ (i : ℕ) (t : ℤ), x (i+1) (t+1) = x (i+1) t +
    if t%2 = ((i:ℤ)+f i)%2 then force d (x i (t+d)) else 0

def offsetAt (f : ℕ → ℕ) (d : ℕ) : ℕ → ℤ
  | 0 => 0
  | i+1 => if d=0 then (f i:ℤ) else -(f i:ℤ)

def shift (f : ℕ → ℕ) (d : ℕ) : Equiv.Perm History where
  toFun x i t := x i (t + offsetAt f d i)
  invFun y i t := y i (t - offsetAt f d i)
  left_inv x := by funext i t; simp
  right_inv y := by funext i t; simp

variable (f : ℕ → ℕ) (d : ℕ)
def heldAt (y : History) :=
  ∀ (i : ℕ) (t : ℤ), t%2 ≠ (i:ℤ)%2 → y (i+1) (t+1) = y (i+1) t

theorem parity (i : ℕ) (t : ℤ) :
    (t + offsetAt f d (i+1))%2 = ((i:ℤ)+f i)%2 ↔ t%2 = (i:ℤ)%2 := by
  simp only [offsetAt]
  split <;> omega

theorem translated (x : History) :
    law f d x ↔ ∀ (i : ℕ) (t : ℤ),
      shift f d x (i+1) (t+1) = shift f d x (i+1) t +
      if t%2 = (i:ℤ)%2 then force d (shift f d x i
        (t+d+offsetAt f d (i+1)-offsetAt f d i)) else 0 := by
  have aux (i : ℕ) (t : ℤ) :
      shift f d x i (t+d+offsetAt f d (i+1)-offsetAt f d i) =
        x i (t+offsetAt f d (i+1)+d) := by
    change x i (_ + offsetAt f d i) = _
    congr 1; omega
  simp only [aux]
  constructor
  · intro h i t
    change x (i+1) (t+1+offsetAt f d (i+1)) = x (i+1) (t+offsetAt f d (i+1)) + _
    rw [add_right_comm t 1,h]
    simp only [parity]
  · intro h i t
    specialize h i (t-offsetAt f d (i+1))
    simp only [shift,Equiv.coe_fn_mk] at h
    simp only [← parity f d i (t-offsetAt f d (i+1))] at h
    simpa only [add_right_comm (t-offsetAt f d (i+1)) 1,sub_add_cancel] using h

theorem sample (hf : valid f) (hd : d ≤ 1) (y : History) (hy : heldAt y)
    (i : ℕ) (t : ℤ) (on : t%2 = (i:ℤ)%2) :
    y i (t+d+offsetAt f d (i+1)-offsetAt f d i) = y i (t+d) := by
  cases i with
  | zero => simp [offsetAt,hf.1]
  | succ j =>
    have e := hf.2 j
    have a := hy j t (by omega)
    have b : (t+d+offsetAt f d (j+1+1)-offsetAt f d (j+1) = t ∨
        t+d+offsetAt f d (j+1+1)-offsetAt f d (j+1) = t+1) := by
      simp only [offsetAt]; split <;> omega
    have c : t+(d:ℤ)=t ∨ t+(d:ℤ)=t+1 := by omega
    rcases b with b|b <;> rcases c with c|c <;> rw [b,c] <;> simp [a]

theorem equivalence (hf : valid f) (hd : d ≤ 1) (x : History) :
    law f d x ↔ law (fun _ => 0) d (shift f d x) := by
  rw [translated]
  unfold law
  simp only [Nat.cast_zero,add_zero]
  constructor
  · intro h
    have hold : heldAt (shift f d x) := by
      intro i t e
      rw [h,ite_eq_right e,add_zero]
    intro i t
    rw [h]
    split
    · rename_i e; rw [sample f d hf hd _ hold i t e]
    · rfl
  · intro h
    have hold : heldAt (shift f d x) := by
      intro i t e
      rw [h,ite_eq_right e,add_zero]
    intro i t
    rw [h]
    split
    · rename_i e; rw [sample f d hf hd _ hold i t e]
    · rfl
def histories (hf : valid f) (hd : d ≤ 1) :
    {x // law f d x} ≃ {y // law (fun _ => 0) d y} :=
  (shift f d).subtypeEquiv (equivalence f d hf hd)

theorem deadline (hf : valid f) (hd : d ≤ 1) (i : ℕ) :
    (arrival f d i : ℤ) - offsetAt f d (i+1) = (i:ℤ)+1 := by
  have := bound f hf i
  simp only [arrival,offsetAt]
  split <;> omega

-- For a local edge, two adjacent samples straddle a held update.
-- Time zero in this test is a receiving update. The sender holds then.
def flag (p : R) := decide (SlipRotor.height p = 2 ∨ SlipRotor.height p = 5)

def compatible (delta : ℤ) :=
  ∀ y : ℤ → R, (∀ t : ℤ, t%2 = 0 → y (t+1) = y t) →
    flag (y (d+delta)) = flag (y d)

theorem local_iff (hd : d ≤ 1) (delta : ℤ) :
    compatible d delta ↔ (d:ℤ)+delta = 0 ∨ (d:ℤ)+delta = 1 := by
  constructor
  · intro h
    let y : ℤ → R := fun t => if t=0 ∨ t=1 then 2 else 0
    have hold : ∀ t : ℤ, t%2=0 → y (t+1) = y t := by
      intro t ht
      unfold y
      split_ifs <;> first | rfl | omega
    have e := h y hold
    by_contra q
    have a : (d:ℤ) = 0 ∨ (d:ℤ) = 1 := by omega
    simp only [y,q,a,ite_false,ite_true] at e
    exact (by decide : flag 0 ≠ flag 2) e
  · intro h y hold
    have a := hold 0 rfl
    have b : (d:ℤ) = 0 ∨ (d:ℤ) = 1 := by omega
    rcases h with h|h <;> rw [h] <;> rcases b with b|b <;> rw [b] <;> simp_all

def edge (a b : ℤ) (fault : ℕ) :=
  compatible d (b-a) ∧ (b-a)%2 = fault

theorem forced (hd : d ≤ 1) (a b : ℤ) (q : ℕ) (e : edge d a b q) :
    b-a = if d=0 then (q:ℤ) else -(q:ℤ) := by
  have h := (local_iff d hd _).mp e.1
  have := e.2
  split <;> omega

-- The two routes have the same endpoint phase parity but counts 0 and 2.
theorem diamond (hd : d ≤ 1) (s a b t : ℤ) :
    ¬ (edge d s a 0 ∧ edge d a t 0 ∧ edge d s b 1 ∧ edge d b t 1) := by
  rintro ⟨sa,at',sb,bt⟩
  have p := forced d hd _ _ _ sa
  have q := forced d hd _ _ _ at'
  have r := forced d hd _ _ _ sb
  have w := forced d hd _ _ _ bt
  by_cases e : d=0 <;> simp [e] at p q r w <;> omega
end
end DeepThought.SlipReslice
