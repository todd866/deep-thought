import PhaseLift

/-! Finite phase records, measured in turns. A candidate lift is bounded
per sampling interval and closes after an integral number of turns.
Each measurement has its own unknown error and integer representative. -/
namespace DeepThought.PhaseSamples
open Real
noncomputable section

abbrev Trace := ℕ → ℝ

def Track (q : ℕ) (B : ℝ) (x : Trace) (k : ℤ) :=
  (∀ i < q, |x (i+1) - x i| ≤ B) ∧ x q - x 0 = k

def Fits (q : ℕ) (δ : ℝ) (x r : Trace) :=
  ∀ i ≤ q, ∃ m : ℤ, |x i - r i - m| ≤ δ

def Determines (q : ℕ) (B δ : ℝ) : Prop :=
  ∀ x y r k l, Track q B x k → Track q B y l → Fits q δ x r → Fits q δ y r → k = l

variable {q : ℕ} {B δ : ℝ} {x y r : Trace} {k l : ℤ}

theorem overlap (e : Fits q δ x r) (d : Fits q δ y r) (i : ℕ) (hi : i ≤ q) :
    ∃ m : ℤ, |x i - y i - m| ≤ 2*δ := by
  obtain ⟨a,ha⟩ := e i hi
  obtain ⟨b,hb⟩ := d i hi
  refine ⟨a-b,?_⟩
  rw [Int.cast_sub]
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith

theorem shared (h : ∀ i ≤ q, ∃ m : ℤ, |x i - y i - m| ≤ 2*δ) :
    ∃ r, Fits q δ x r ∧ Fits q δ y r := by
  choose m hm using h
  let r := fun i => if a : i ≤ q then (x i + y i - (m i a:ℝ))/2 else 0
  refine ⟨r,fun i a => ⟨m i a,?_⟩,fun i a => ⟨0,?_⟩⟩ <;>
    have b := abs_le.mp (hm i a) <;> simp only [r,a,↓reduceDIte,Int.cast_zero,abs_le] <;>
    constructor <;> linarith

theorem no_turn (h : Track q B x k) (short : q*B < 1) : k = 0 := by
  have total (i : ℕ) (hi : i ≤ q) : |x i - x 0| ≤ i*B := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h1 := h.1 i hi
      have h2 := ih (by omega)
      have a := abs_sub_le (x (i+1)) (x i) (x 0)
      push_cast
      linarith
  have last := (total q le_rfl).trans_lt short
  rw [h.2,abs_lt] at last
  have lo : (-1:ℤ) < k := by exact_mod_cast last.1
  have hi : k < 1 := by exact_mod_cast last.2
  omega

theorem consistent (a : Track q B x k) (b : Track q B y l)
    (e : Fits q δ x r) (d : Fits q δ y r) (margin : B + 2*δ < 1/2) :
    ∃ m : ℤ, ∀ i ≤ q, |x i - y i - m| ≤ 2*δ := by
  obtain ⟨m,hm⟩ := overlap e d 0 (Nat.zero_le _)
  refine ⟨m,fun i hi => ?_⟩
  induction i with
  | zero => exact hm
  | succ i ih =>
    have prev := abs_le.mp (ih (by omega))
    obtain ⟨n,hn⟩ := overlap e d (i+1) hi
    have u := abs_le.mp hn
    have v := abs_le.mp (a.1 i hi)
    have w := abs_le.mp (b.1 i hi)
    have low : (n:ℝ) - m > -1 := by linarith
    have high : (n:ℝ) - m < 1 := by linarith
    have low' : n-m > -1 := by exact_mod_cast low
    have high' : n-m < 1 := by exact_mod_cast high
    rwa [show m = n by omega]

theorem safe (hB : 0 ≤ B) (safe : q*B < 1 ∨ B + 2*δ < 1/2) :
    Determines q B δ := by
  intro x y r k l a b e d
  rcases safe with no|small
  · exact (no_turn a no).trans (no_turn b no).symm
  obtain ⟨m,h⟩ := consistent a b e d small
  have start := abs_le.mp (h 0 (Nat.zero_le _))
  have last := abs_le.mp (h q le_rfl)
  have lo : (-1:ℝ) < k - (l:ℝ) := by linarith [a.2,b.2]
  have hi : (k:ℝ) - l < 1 := by linarith [a.2,b.2]
  have lo' : (-1:ℤ) < k-l := by exact_mod_cast lo
  have hi' : k-l < 1 := by exact_mod_cast hi
  omega

end
end DeepThought.PhaseSamples
