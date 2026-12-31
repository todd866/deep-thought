import Mathlib

namespace DeepThought.CubeCurrent

-- Table bits, incoming signals and the three unbiased pads use the XOR convention.
abbrev Vertex := Bool × Bool × Bool
abbrev Rail := Bool × Vertex

def colour (x : Vertex) : Bool := x.1 ^^ x.2.1 ^^ x.2.2
def read (r : Rail) := r.1 ^^ colour r.2
def pack (b : Bool) (p : Vertex) : Rail := (b ^^ colour p,p)
theorem unpack (b : Bool) (p : Vertex) : read (pack b p) = b := by
  simp [read,pack]
theorem pad (b : Bool) (p : Vertex) : (pack b p).2 = p := rfl
theorem repack (r : Rail) : pack (read r) r.2 = r := by
  simp [read,pack]

-- Swap the old label with the vote after translation by the donor, exchanging pads too.
def write (donor : Bool) (old vote : Rail) : Rail × Rail :=
  (pack ((!donor) ^^ read vote) vote.2, pack ((!donor) ^^ read old) old.2)

theorem invertWrite (d : Bool) (x v : Rail) :
    write d (write d x v).1 (write d x v).2 = (x,v) := by
  have cancel : ∀ a b : Bool, (a ^^ (a ^^ b)) = b := by decide
  simp only [write,unpack,cancel,pad,repack]

theorem paired (d v : Bool) : (!(!d) ^^ v) = !((!d) ^^ v) := by
  revert d v; decide

theorem propagate (d v c t : Bool) (edge : t = !c) :
    ((!d) ^^ v) ^^ t = (d ^^ c) ^^ v := by
  revert d v c t; decide

-- Each of the three labelled cube moves must reverse the stored sign.
def flips (f : Vertex → Bool) : Prop :=
  ∀ a b c : Bool, f (!a,b,c) = !(f (a,b,c)) ∧
    f (a,!b,c) = !(f (a,b,c)) ∧ f (a,b,!c) = !(f (a,b,c))

def rule (s : Bool) (x : Vertex) := s ^^ colour x

theorem twoPhases (f : Vertex → Bool) (h : flips f) : f = rule (f (false,false,false)) := by
  funext x
  rcases x with ⟨a,b,c⟩
  have h1 : f (a,false,false) = (f (false,false,false) ^^ a) := by
    cases a
    · simp
    · simpa using (h false false false).1
  have h2 : f (a,b,false) = (f (a,false,false) ^^ b) := by
    cases b
    · simp
    · simpa using (h a false false).2.1
  have h3 : f (a,b,c) = (f (a,b,false) ^^ c) := by
    cases c
    · simp
    · simpa using (h a b false).2.2
  rw [h3,h2,h1]
  simp [rule,colour]

theorem faces (s : Bool) : flips (rule s) := by
  unfold flips
  revert s; decide +kernel

abbrev State := (Bool × Vertex) × Bool

def move (f : Vertex → Bool) : Equiv.Perm State where
  toFun z := ((z.1.2.1,z.1.2.2.1,z.1.2.2.2,z.1.1 ^^ f z.1.2),z.2 ^^ z.1.1)
  invFun z :=
    let a := z.1.2.2.2 ^^ f (z.1.1,z.1.2.1,z.1.2.2.1)
    ((a,z.1.1,z.1.2.1,z.1.2.2.1),z.2 ^^ a)
  left_inv := by rintro ⟨⟨a,b,c,d⟩,y⟩; simp
  right_inv := by rintro ⟨⟨a,b,c,d⟩,y⟩; simp

def five (f : Vertex → Bool) (z : State) : State := (move f)^[5] z
theorem clock (s : Bool) (z : State) : five (rule s) z = (z.1,z.2 ^^ s) := by
  revert s z
  decide +kernel

def shear (x : Vertex) : Vertex := (x.1,x.2.1,x.2.2 ^^ x.1)

theorem shearTwice (x : Vertex) : shear (shear x) = x := by simp [shear]

theorem sheared (s a b c d y : Bool) :
    (five (rule s ∘ shear) ((a,b,c,d),y)).1.1 = (a ^^ b ^^ c) := by
  revert s a b c d y; decide +kernel

-- Any-width converse. A shift takes head XOR f(tail) as its new last bit.
-- With an interior list xs of length n, the table has n+1 input bits.
def parity : List Bool → Bool
  | [] => false
  | a :: l => a ^^ parity l

theorem parityEnd (l : List Bool) (a : Bool) : parity (l ++ [a]) = (parity l ^^ a) := by
  induction l with
  | nil => simp [parity]
  | cons b l ih => simp [parity,ih]

def Returns (f : List Bool → Bool) (n : ℕ) : Prop :=
  ∀ (a d : Bool) (l : List Bool), l.length = n →
    (a ^^ f (l ++ [d])) = (d ^^ f (a::l))

def remBit (f : List Bool → Bool) (x : List Bool) := f x ^^ parity x

theorem slide (f : List Bool → Bool) (n : ℕ) (h : Returns f n)
    (a d : Bool) (l : List Bool) (hn : l.length = n) :
    remBit f (a :: l) = remBit f (l ++ [d]) := by
  have e := h a d l hn
  simp only [remBit,parity,parityEnd]
  have aux : ∀ a d x y p : Bool, (a ^^ y) = (d ^^ x) →
      (x ^^ (a ^^ p)) = (y ^^ (p ^^ d)) := by decide
  exact aux _ _ _ _ _ e

theorem erasePrefix (f : List Bool → Bool) (n : ℕ) (h : Returns f n)
    (xs : List Bool) (m : ℕ) (hc : xs.length + m = n+1) :
    remBit f (xs ++ List.replicate m false) = remBit f (List.replicate (n+1) false) := by
  induction xs generalizing m with
  | nil =>
    simp at hc
    simp [hc]
  | cons a xs ih =>
    simp only [List.length_cons] at hc
    have hlen : (xs ++ List.replicate m false).length = n := by simp; omega
    rw [List.cons_append, slide f n h a false _ hlen,List.append_assoc]
    have hh : List.replicate m false ++ [false] = List.replicate (m+1) false := by
      exact (List.replicate_add m 1 false).symm
    rw [hh]
    exact ih (m+1) (by omega)

theorem classification (f : List Bool → Bool) (n : ℕ) :
    Returns f n ↔ ∃ s : Bool, ∀ l : List Bool, l.length = n+1 → f l = (s ^^ parity l) := by
  constructor
  · intro h
    refine ⟨remBit f (List.replicate (n+1) false), ?_⟩
    intro l hl
    have eq := erasePrefix f n h l 0 (by omega)
    simp only [List.replicate_zero,List.append_nil] at eq
    rw [← eq]
    simp [remBit]
  · rintro ⟨s,hs⟩ a d l hl
    rw [hs _ (by simp [hl]), hs _ (by simp [hl]), parityEnd, parity]
    have aux : ∀ a d s p : Bool, (a ^^ (s ^^ (p ^^ d))) = (d ^^ (s ^^ (a ^^ p))) := by decide
    exact aux _ _ _ _

-- The wrong first bit is precisely a cut edge in the residual colouring.
theorem testEdge (f : List Bool → Bool) (a d : Bool) (l : List Bool) :
    ((a ^^ f (l ++ [d])) = (d ^^ f (a::l))) ↔
    remBit f (a::l) = remBit f (l ++ [d]) := by
  simp only [remBit,parity,parityEnd]
  have e : ∀ a d x y p : Bool, ((a ^^ y) = (d ^^ x)) ↔
      (x ^^ (a ^^ p)) = (y ^^ (p ^^ d)) := by decide
  exact e _ _ _ _ _

-- Count changes along an arbitrary path. The sampling law is separate.
def miss (a b : Bool) : ℕ := if a = b then 0 else 1

theorem pathCut (r : ℕ → Bool) (k : ℕ) :
    miss (r 0) (r k) ≤ ∑ j ∈ Finset.range k, miss (r j) (r (j+1)) := by
  have tri : ∀ a b c : Bool, miss a c ≤ miss a b + miss b c := by decide
  induction k with
  | zero => simp [miss]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact le_trans (tri _ (r n) _) (Nat.add_le_add_right ih _)

-- The auxiliary path rotates a pair of independently enumerated words.
-- This is a counting experiment. Consecutive machine states need not be independent.
theorem pairChanges {W : Type} [Fintype W] (r : W → Bool) :
    (∑ z : W × W, miss (r z.1) (r z.2)) =
      2 * (∑ x, (r x).toNat) * (∑ y, (!r y).toNat) := by
  have e : ∀ a b : Bool, miss a b =
      a.toNat * (!b).toNat + (!a).toNat * b.toNat := by decide
  rw [Fintype.sum_prod_type]
  simp only [e,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
  ring

theorem rotationBound {W : Type} [Fintype W] (r : W → Bool) (k : ℕ)
    (rot : Equiv.Perm (W × W)) (swap : ∀ z, (rot^[k] z).1 = z.2) :
    2 * (∑ x, (r x).toNat) * (∑ y, (!r y).toNat) ≤
      k * ∑ z : W × W, miss (r z.1) (r (rot z).1) := by
  let cut (z : W × W) := miss (r z.1) (r (rot z).1)
  have invariant (j : ℕ) :
      (∑ z, cut (rot^[j] z)) = ∑ z, cut z := by
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [Function.iterate_succ_apply]
      exact (Equiv.sum_comp rot (fun z => cut (rot^[j] z))).trans ih
  rw [← pairChanges]
  calc
    _ ≤ ∑ z, ∑ j ∈ Finset.range k, cut (rot^[j] z) := by
      apply Finset.sum_le_sum
      intro z _
      have d := pathCut (fun i => r (rot^[i] z).1) k
      simpa only [Function.iterate_zero_apply,swap,Function.iterate_succ_apply',cut] using d
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [invariant,Finset.sum_const,Finset.card_range,smul_eq_mul]
      rfl

theorem robust (q eps : ℚ) (k : ℕ) (small : q ≤ 1/2) (pos : 0 ≤ q)
    (cut : 2*q*(1-q) ≤ k*eps) : q ≤ k*eps := by
  nlinarith [mul_nonneg pos (sub_nonneg.mpr small)]

-- For two backward paths at Hamming distance d, one moves with chance 1/4.
-- Values are the solution to the three expected hitting-time equations.
theorem pairTime :
    (28:ℚ) = 1 + 3/4*28 + 1/4*(2/3*36) ∧
    (36:ℚ) = 1 + 3/4*36 + 1/4*(2/3*28+1/3*40) ∧
    (40:ℚ) = 1 + 3/4*40 + 1/4*36 := by norm_num

theorem heatMoment (u d : ℚ) (h : u-d = 1/4) (k : u+d ≤ 1) :
    3/4*u + 4/3*d + (1-u-d) ≤ 31/32 := by linarith

theorem prepare :
    (13:ℚ)/88*(1/3)+75/88*(1/3+44/75*(1/3)) = 1/2 := by norm_num

theorem labelCount : Nat.factorial 8 = 35*(2 * Nat.factorial 4 ^ 2) := by decide

theorem errorBudget :
    (7:ℚ)/2^64 + (10^9+5120)*(3^200/2^401) + 32*(10^9+5120)*(15/16)^1280 +
      (10^9+5120)*(4/3)^4*(31/32)^3208 < 6/10^17 := by decide +kernel

-- Insert exact audit bounds for the two neighbouring binomial tails.
theorem thresholdMargins :
    let H : ℚ := 10^9
    let lo : ℚ := 1168/10^21
    let hi : ℚ := 873/10^21
    H*lo - H*(H-1)/2*lo^2 > 1/H ∧
    (H+5120)*hi + 7/2^64 + 32*(H+5120)*(15/16)^1280 +
      (H+5120)*(4/3)^4*(31/32)^2136 < 1/H := by decide +kernel

end DeepThought.CubeCurrent
