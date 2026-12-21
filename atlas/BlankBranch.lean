import HiddenTicks
import BranchStore
namespace DeepThought.BlankBranch
open DeepThought.BranchStore DeepThought.HiddenTicks
noncomputable section

/-- Level one holds the hidden pair. The public pointer is blank there and at zero. -/
def display (b : ℝ) (L : ℕ) : ℕ → ℕ → ℝ
  | 0 => fun i => if i < 2 then 0 else 1
  | n+1 => step b L (display b L n)

def polarity (s : Bool) : ℝ := if s then 1 else -1

/-- Full signed observable with both outward moves from the common centre. -/
def read (b : ℝ) (L : ℕ) : ℕ → Bool → ℕ → ℝ
  | 0, s, i => if i < 2 then 0 else polarity s
  | n+1, _, 0 => ((b-1)*read b L n true 0 + read b L n true 1 + read b L n false 1)/(b+1)
  | n+1, s, i+1 => (read b L n s i + b*read b L n s (if i+1 < L then i+2 else i+1))/(b+1)

theorem centre_blank (b : ℝ) (L n : ℕ) : display b L n 0 = 0 := by
  cases n <;> simp [display, step]

theorem signed (b : ℝ) (L n : ℕ) (s : Bool) (i : ℕ) :
    read b L n s i = polarity s * display b L n i := by
  induction n generalizing s i with
  | zero => simp [read, display, mul_ite]
  | succ n ih =>
    cases i with
    | zero => simp [read, ih, centre_blank, polarity]
    | succ i =>
      rw [read, display, step, ih, ih]
      ring

variable {b : ℝ} {L : ℕ}

theorem writes (hL : 2 ≤ L) (b : ℝ) :
    display b L 0 1 = 0 ∧ display b L 1 1 = b/(b+1) := by
  simp [display, step, show 1 < L by omega]

theorem shallow (b : ℝ) (n : ℕ) : display b 1 n 1 = 0 := by
  induction n with
  | zero => simp [display]
  | succ n ih => rw [display, step, centre_blank]; simp [ih]

theorem dominated (hb : 1 < b) (n : ℕ) :
    ∀ i ≤ L, display b L n i ≤ memory b L n i := by
  induction n with
  | zero =>
    intro i _
    simp only [display, memory]
    split_ifs <;> norm_num
    omega
  | succ n ih => exact compare_step hb ih

theorem written_lower (hb : 1 < b) (hL : 2 ≤ L) (n : ℕ) :
    ∀ i ≤ L, b/(b+1)*memory b L n i ≤ display b L (n+1) i := by
  induction n with
  | zero =>
    intro i hi
    cases i with
    | zero => simp [centre_blank, root]
    | succ i =>
      rw [display, step, display, memory]
      have a : 2 ≤ (if i+1 < L then i+2 else i+1) := by split <;> omega
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.not_lt.mpr a, mul_one]
      apply div_le_div_of_nonneg_right _ (by linarith)
      split <;> linarith
  | succ n ih =>
    intro i hi
    rw [display, memory]
    refine le_trans ?_ (compare_step hb ih i hi)
    cases i <;> simp only [step] <;> exact le_of_eq (by ring)

theorem sustained (hb : 2 ≤ b) (hL : 2 ≤ L) (n : ℕ)
    (time : 2*(n : ℝ) ≤ (b+1)*mass b L) :
    1/6 ≤ display b L (n+1) 1 := by
  have h : 1 < b := by linarith
  have a : 2/3 ≤ b/(b+1) := by rw [le_div_iff₀ (by linarith)]; linarith
  have u := quarter hb (by omega : 0 < L) n time
  exact (show (1:ℝ)/6 ≤ b/(b+1)*memory b L n 1 by nlinarith).trans
    (written_lower h hL n 1 (by omega))

theorem fades_out (hb : 1 < b) (hL : 0 < L) (n : ℕ) :
    ((n : ℝ)+1)*display b L n 1 ≤ (b+1)*mass b L :=
  (mul_le_mul_of_nonneg_left (dominated hb n 1 hL) (by positivity)).trans (upper hb hL n)

/-- Diagonal weights in the symmetric and antisymmetric pair basis. -/
def weight (s : Bool) (x y c d : ℂ) : ℝ :=
  ((x+y).re + polarity s * (c+d).re)/2

def output (b : ℝ) (L n : ℕ) (x y c d : ℂ) :=
  weight true x y c d * read b L n true 1 + weight false x y c d * read b L n false 1

theorem convert_pair (b : ℝ) (L n : ℕ) (x y c d : ℂ) :
    output b L n x y c d = (c+d).re * display b L n 1 := by
  simp only [output, weight, signed, polarity, ↓reduceIte, Bool.false_eq_true]
  ring

theorem hidden_input {S E : Type*} [Fintype E] [DecidableEq S]
    (Lop : E → S → ℝ) (H : S → ℝ) (i j : S) (t b : ℝ) (L n : ℕ) :
    let ρ := evolve Lop H (pair i j) t
    output b L n (ρ i i) (ρ j j) (ρ i j) (ρ j i) =
      (wave (rate Lop i j) (H i-H j) t).re * display b L n 1 := by
  dsimp only
  rw [convert_pair, Complex.add_re]
  have a := signal Lop H i j t
  have u := signal Lop H j i t
  have e : rate Lop j i = rate Lop i j :=
    Finset.sum_congr rfl fun _ _ => by ring
  have rev : (wave (rate Lop j i) (H j-H i) t).re =
      (wave (rate Lop i j) (H i-H j) t).re := by
    rw [e, ← neg_sub (H i) (H j)]
    simp only [wave, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, neg_mul, Real.cos_neg]
  rw [rev] at u
  unfold joint evolve at a u
  unfold evolve
  rw [show pair i j i j = 1/2 by simp [pair]] at a ⊢
  rw [show pair j i j i = 1/2 by simp [pair]] at u
  rw [show pair i j j i = 1/2 by simp [pair]]
  congr 1
  linarith only [a,u]

theorem accuracy (hb : 2 ≤ b) (hL : 2 ≤ L) (n : ℕ)
    (time : 2*(n : ℝ) ≤ (b+1)*mass b L) :
    (7:ℝ)/12 ≤ (1+read b L (n+1) true 1)/2 ∧
    (7:ℝ)/12 ≤ (1-read b L (n+1) false 1)/2 := by
  simp only [signed, polarity, ↓reduceIte, Bool.false_eq_true]
  constructor <;> linarith [sustained hb hL n time]

section Swaps
variable {S C : Type*} [Fintype S] [Fintype C]

/-- Push a full density matrix through randomly chosen permutations. -/
def push (P : C → Equiv.Perm S) (p : C → ℝ) (ρ : S → S → ℂ) (i j : S) :=
  ∑ c, (p c : ℂ) * ρ ((P c).symm i) ((P c).symm j)

def pull (P : C → Equiv.Perm S) (p : C → ℝ) (f : S → ℝ) (i : S) :=
  ∑ c, p c * f (P c i)

def expect (ρ : S → S → ℂ) (f : S → ℝ) := ∑ i, (ρ i i).re * f i

theorem dual (P : C → Equiv.Perm S) (p : C → ℝ) (ρ : S → S → ℂ) (f : S → ℝ) :
    expect (push P p ρ) f = expect ρ (pull P p f) := by
  simp only [expect, push, pull, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i c => (ρ i i).re * (p c * f (P c i)))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Equiv.sum_comp (P c) (fun i => p c * (ρ ((P c).symm i) ((P c).symm i)).re * f i)]
  simp only [Equiv.symm_apply_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem repeated (P : C → Equiv.Perm S) (p : C → ℝ) (ρ : S → S → ℂ) (f : S → ℝ) (n : ℕ) :
    expect ((push P p)^[n] ρ) f = expect ρ ((pull P p)^[n] f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply' (push P p), dual, ih, Function.iterate_succ_apply]

end Swaps

/-- The hidden signal and the retention guarantee on the same preparation. -/
theorem transfer {S E : Type*} [Fintype E] [Fintype S] [DecidableEq S] {B : Type*}
    (Lop : E → S → ℝ) (H : S → ℝ) (i j : S) (t : ℝ)
    (tag : S → B) (sep : tag i ≠ tag j) (hb : 2 ≤ b) (hL : 2 ≤ L) (n : ℕ)
    (time : 2*(n : ℝ) ≤ (b+1)*mass b L) :
    let ρ := evolve Lop H (pair i j) t
    (∀ A : S → S → ℂ, (∀ x y, tag x ≠ tag y → A y x = 0) →
      (∑ x, ∑ y, ρ x y * A y x) = ∑ x, ∑ y, pair i j x y * A y x) ∧
    output b L 0 (ρ i i) (ρ j j) (ρ i j) (ρ j i) = 0 ∧
    |joint i j ρ|/6 ≤ |output b L (n+1) (ρ i i) (ρ j j) (ρ i j) (ρ j i)| := by
  dsimp only
  refine ⟨local_expectation tag i j sep Lop H t, ?_, ?_⟩
  · rw [convert_pair, (writes hL b).1, mul_zero]
  · have h := sustained hb hL n time
    rw [hidden_input, signal, abs_mul, abs_of_nonneg (by linarith : 0 ≤ display b L (n+1) 1)]
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

end
end DeepThought.BlankBranch
