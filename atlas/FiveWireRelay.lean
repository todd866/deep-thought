import Mathlib

namespace DeepThought.FiveWireRelay

-- A sender controls a receiver before updating itself. Undo the sender first.
def cascade {A B : Type} (send : Equiv.Perm A) (recv : A → Equiv.Perm B) :
    Equiv.Perm (A × B) where
  toFun z := (send z.1, recv z.1 z.2)
  invFun z := (send.symm z.1, (recv (send.symm z.1)).symm z.2)
  left_inv z := by simp
  right_inv z := by simp

abbrev Word := Fin 5 → Bool

def flip (i : Fin 5) (x : Word) : Word := fun j => if j = i then !x j else x j

theorem flipTwice (i : Fin 5) : Function.Involutive (flip i) := by
  intro x
  funext j
  by_cases h : j = i <;> simp [flip,h]

def sign (x : Word) : ℚ := ∏ j, if x j then (-1:ℚ) else 1

theorem flipSign (i : Fin 5) (x : Word) : sign (flip i x) = -sign x := by
  have h (j : Fin 5) :
      (if flip i x j then (-1:ℚ) else 1) =
      (if i = j then (-1:ℚ) else 1) * (if x j then (-1:ℚ) else 1) := by
    by_cases e : i = j
    · subst j
      cases a : x i <;> simp [flip,a]
    · simp [flip,e,Ne.symm e]
  unfold sign
  simp_rw [h]
  rw [Finset.prod_mul_distrib]
  simp

-- Equality of all readout sums over even and odd controls if a site is missed.
theorem oneMissing (i : Fin 5) (read : Word → ℚ)
    (h : ∀ x, read (flip i x) = read x) :
    ∑ x, sign x * read x = 0 := by
  let p := (flipTwice i).toPerm
  have e := Equiv.sum_comp p (fun x => sign x * read x)
  change (∑ x, sign (flip i x) * read (flip i x)) = ∑ x, sign x * read x at e
  simp_rw [flipSign,h,neg_mul,Finset.sum_neg_distrib] at e
  linarith

def oddMoment (r : ℕ) : ℚ := (5*(1/5:ℚ)^r + 10*(3/5:ℚ)^r + 1)/16
def evenMoment (r : ℕ) : ℚ := (1*(0:ℚ)^r + 10*(2/5:ℚ)^r + 5*(4/5:ℚ)^r)/16

theorem fiveDraws : (∀ r : Fin 5, oddMoment r = evenMoment r) ∧
    oddMoment 5 - evenMoment 5 = 3/1250 := by decide +kernel

-- λ is the solution of the one-step renewal equation for each Walsh mode.
def eig (a w : ℚ) (initial : ℚ) := 100*initial / (100+w+a*w*(4-w))

theorem stopped (a w init x : ℚ) (ha : 0 ≤ a) (hw : 0 ≤ w) (hu : w ≤ 4)
    (h : (104+6*a)*x = 100*init + (4+6*a-w-a*w*(4-w))*x) :
    x = eig a w init := by
  have h' : 0 < 100+w+a*w*(4-w) := by
    have := mul_nonneg (mul_nonneg ha hw) (by linarith : 0 ≤ 4-w)
    linarith
  rw [eig,eq_div_iff h'.ne']
  linarith

theorem endpoints :
    eig 125 1 (1/2) = 25/238 ∧ eig 2500 1 (1/2) = 50/7601 ∧
    (25/238+50/7601:ℚ)/2 < 25/416 ∧ ∀ a : ℚ, eig a 4 (1/16) = 25/416 := by
  norm_num [eig]

-- Gains for the best swap that changes an installed rule, from the
-- neighbour profiles checked by exhaustive enumeration in Python.
def leaveParity (a : ℚ) : ℚ :=
  (3*eig a 1 (1/2) + 3*eig a 2 (1/4) + eig a 3 (1/8) - 7*eig a 4 (1/16))/16

def leaveTap (a : ℚ) : ℚ :=
  (-5*eig a 1 (1/2) + 3*eig a 2 (1/4) + eig a 3 (1/8) + eig a 4 (1/16))/16

def interpolate (gain : ℚ → ℚ) (j : ℚ) := ((5-j)*gain 125 + j*gain 2500)/5

theorem endpointSwitches :
    1/500 < interpolate leaveParity 0 ∧ interpolate leaveParity 1 < -1/500 ∧
    interpolate leaveTap 4 < -1/500 ∧ 1/500 < interpolate leaveTap 5 := by
  decide +kernel

theorem interpolationBounds (gain : ℚ → ℚ) (x y : ℚ)
    (slope : gain 125 ≤ gain 2500) (order : x ≤ y) :
    interpolate gain x ≤ interpolate gain y := by
  unfold interpolate
  nlinarith [mul_nonneg (sub_nonneg.mpr order) (sub_nonneg.mpr slope)]

-- The robust finite recursion counts how many labels force or permit a move.
theorem lowerContribution (current next forced used possible : ℤ)
    (h : forced ≤ used) (h' : used ≤ possible) :
    (if current ≤ next then forced else possible) * (next-current) ≤
      used * (next-current) := by
  split
  · exact mul_le_mul_of_nonneg_right h (by omega)
  · exact mul_le_mul_of_nonpos_right h' (by omega)

theorem roundedStep (current worst actual next : ℤ) (h : worst ≤ actual)
    (step : next = current + worst / 1920) :
    1920*next ≤ 1920*current + actual := by omega

theorem blockFloor : (10^10:ℕ) ≤ 2*min 9999999067 (min 6371967820 6497518365) := by
  decide

-- A changed ballot involves one of two addresses in exactly one of the words.
-- Its support mass is at most 1/4. Orient the sign toward the better proposal.
theorem sparseVote (p q : ℚ) (support : p + q ≤ 1/4) (bias : 1/1000 ≤ p - q) :
    (1-p-q) + p*(249/250) + q*(250/249) ≤ 1-1/500000 := by linarith

theorem voteScale :
    (32000000:ℚ) * (1/500)^2 / 2 = 64 ∧ (8/3:ℚ)^64 > 2^90 := by decide +kernel

theorem errorBudget :
    let H : ℚ := 10^9
    (31/32:ℚ)^32 < 1/2 ∧ (4/3:ℚ)^30 < 2^32 ∧
    (15004/15104:ℚ)^128 < 1/2 ∧
    2/2^40 + 2*(160000+H)*(1/2^90+32000000/2^128) + 2*H/2^96 + 32*H*(113/120)^1024 <
      2/10^12 := by decide +kernel

abbrev Rule := Bool → Bool → Bool → Bool → Bool
abbrev Reg := Bool × Bool × Bool × Bool × Bool

def step (f : Rule) : Reg → Reg
  | (a,b,c,d,e) => (b,c,d,e, a ^^ f b c d e)

def back (f : Rule) : Reg → Reg
  | (b,c,d,e,a) => (a ^^ f b c d e,b,c,d,e)

theorem reverse (f : Rule) (x : Reg) :
    back f (step f x) = x ∧ step f (back f x) = x := by
  obtain ⟨a,b,c,d,e⟩ := x
  simp [step,back]

def run (f : Rule) : ℕ → Reg → Reg
  | 0, x => x
  | n+1, x => step f (run f n x)

def payload (f : Rule) : ℕ → Reg → Bool
  | 0, _ => false
  | n+1, x => (run f n x).1 ^^ payload f n x

def parity (s : Bool) : Rule := fun b c d e => b ^^ c ^^ d ^^ e ^^ s
def tap (i : Fin 4) (s : Bool) : Rule := fun b c d e =>
  (match i.val with | 0 => b | 1 => c | 2 => d | _ => e) ^^ s

def returns (f : Rule) (n : ℕ) : Prop :=
  ∀ a b c d e : Bool, run f n (a,b,c,d,e) = (a,b,c,d,e)

instance (f : Rule) (n : ℕ) : Decidable (returns f n) := by
  unfold returns
  infer_instance

def seed : Reg := (false,false,false,false,true)

set_option maxRecDepth 4000 in
theorem parityAction : ∀ s a b c d e : Bool,
    run (parity s) 6 (a,b,c,d,e) = (a,b,c,d,e) ∧
    payload (parity s) 6 (a,b,c,d,e) = s := by decide +kernel

theorem parityWitness : ∀ s : Bool, run (parity s) 2 seed ≠ seed ∧
    run (parity s) 3 seed ≠ seed := by decide +kernel

set_option maxRecDepth 4000 in
theorem tapsReturn : ∀ i : Fin 4, ∀ s : Bool,
    returns (tap i s) (if i.val = 0 ∨ i.val = 3 then 21 else 31) := by
  decide +kernel

theorem tapsWitness : ∀ i : Fin 4, ∀ s : Bool,
    run (tap i s) 3 seed ≠ seed ∧ run (tap i s) 7 seed ≠ seed ∧
    run (tap i s) 1 seed ≠ seed := by decide +kernel

end DeepThought.FiveWireRelay
