import Mathlib

namespace DeepThought.BlindRigidity
noncomputable section

/-- Joint probability mass, signed by the deterministic decoded label. -/
def signed (b : Bool) (w : ℝ) := if b then w else -w

def kept (a b : Bool) (u v : ℝ) := if a = b then u + v else 0

theorem edge (a b : Bool) (u v : ℝ) :
    kept a b u v ≤ |signed a u + signed b v| := by
  cases a <;> cases b <;> simp [signed, kept] <;> grind [le_abs_self, neg_le_abs]

theorem leakage {Y : Type} [Fintype Y] (a b : Y → Bool) (u v : Y → ℝ) :
    (∑ y, kept (a y) (b y) (u y) (v y)) ≤
      ∑ y, |signed (a y) (u y) + signed (b y) (v y)| :=
  Finset.sum_le_sum fun _ _ => edge _ _ _ _

/-- Twice the joint mass for a label equals its conditional law under fair labels. -/
def conditional (c a b : Bool) (u v : ℝ) :=
  2 * ((if a = c then u else 0) + (if b = c then v else 0))

theorem blindIff (a b : Bool) (u v : ℝ) :
    conditional true a b u v = conditional false a b u v ↔
      signed a u + signed b v = 0 := by
  cases a <;> cases b <;> simp [conditional, signed] <;> constructor <;> intro h <;> linarith

theorem tvBound {Y : Type} [Fintype Y] (a b : Y → Bool) (u v : Y → ℝ) :
    (∑ y, kept (a y) (b y) (u y) (v y)) ≤
      (∑ y, |conditional true (a y) (b y) (u y) (v y) -
              conditional false (a y) (b y) (u y) (v y)|) / 2 := by
  apply (leakage a b u v).trans
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro y _
  have e : conditional true (a y) (b y) (u y) (v y) -
      conditional false (a y) (b y) (u y) (v y) =
      2 * (signed (a y) (u y) + signed (b y) (v y)) := by
    cases a y <;> cases b y <;> simp [signed, conditional] <;> ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

/-- Two remaining bits select the rule and carry a reference bit. -/
def halfMass (t : ℝ) (y : Bool × Bool) := if y.1 then t / 4 else (1-t) / 4
def decode (x : Bool) (y : Bool × Bool) := if y.1 then y.2 else xor x y.2

theorem sharp (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    (∀ y, 0 ≤ halfMass t y) ∧
    (∀ c, (∑ y, conditional c (decode false y) (decode true y) (halfMass t y) (halfMass t y)) = 1) ∧
    (∑ y, kept (decode false y) (decode true y) (halfMass t y) (halfMass t y)) = t ∧
    (∑ y, |conditional true (decode false y) (decode true y) (halfMass t y) (halfMass t y) -
            conditional false (decode false y) (decode true y) (halfMass t y) (halfMass t y)|) / 2 = t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y
    unfold halfMass
    split <;> linarith
  · intro c
    cases c <;> simp [Fintype.sum_prod_type, conditional, decode, halfMass] <;> ring
  · simp [Fintype.sum_prod_type, kept, decode, halfMass]; ring
  · simp [Fintype.sum_prod_type, conditional, decode, halfMass]
    ring_nf
    rw [abs_of_nonneg (by positivity : 0 ≤ t * (1 / 2))]
    ring

theorem balanced (a b : Bool) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : signed a u + signed b v = 0) :
    u = v ∧ (0 < u → a ≠ b) := by
  cases a <;> cases b <;> simp [signed] at * <;> (try constructor) <;> linarith

variable {V : Type} [Fintype V] [DecidableEq V]
def toggle (x : V → Bool) (i : V) := Function.update x i (!x i)

/-- Any invariant of single-coordinate toggles is constant. -/
theorem connected {A : Type} (f : (V → Bool) → A)
    (h : ∀ x i, f (toggle x i) = f x) (x : V → Bool) :
    f x = f (fun _ => false) := by
  have aux (s : Finset V) : f (fun i => if i ∈ s then x i else false) = f (fun _ => false) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      let y := fun j => if j ∈ s then x j else false
      have eq : (fun j => if j ∈ insert i s then x j else false) =
          if x i then toggle y i else y := by
        funext j
        by_cases e : j = i
        · subst j; cases hx : x i <;> simp [hx, toggle, y, hi]
        · cases hx : x i <;> simp [hx, toggle, y, e]
      rw [eq]
      split
      · exact (h y i).trans ih
      · exact ih
  simpa using aux Finset.univ

theorem rigid (d : (V → Bool) → ℝ) (h : ∀ x i, d x + d (toggle x i) = 0)
    (x : V → Bool) :
    d x = d (fun _ => false) * ∏ i, (if x i then (-1:ℝ) else 1) := by
  let P := fun y : V → Bool => ∏ i, (if y i then (-1:ℝ) else 1)
  have flip (y : V → Bool) (i : V) : P (toggle y i) = -P y := by
    unfold P
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun j => if y j then (-1:ℝ) else 1) (Finset.mem_univ i)]
    have r : (∏ j ∈ Finset.univ.erase i, if toggle y i j then (-1:ℝ) else 1) =
        ∏ j ∈ Finset.univ.erase i, if y j then (-1:ℝ) else 1 := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [toggle, (Finset.mem_erase.mp hj).1]
    rw [r]
    cases e : y i <;> simp [toggle,e]
  have c := connected (fun y => d y * P y) (by
    intro y i
    rw [flip, show d (toggle y i) = -d y by linarith [h y i], neg_mul_neg]) x
  have sq : P x * P x = 1 := by
    unfold P
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    split <;> norm_num
  have e : d x * P x = d (fun _ => false) := by simpa [P] using c
  rw [← e, mul_assoc, sq, mul_one]

theorem forcedFlip (label : (V → Bool) → Bool) (mass : (V → Bool) → ℝ)
    (hn : ∀ x, 0 ≤ mass x) (h : ∀ x i,
      signed (label x) (mass x) + signed (label (toggle x i)) (mass (toggle x i)) = 0)
    (x : V → Bool) (hx : 0 < mass x) (i : V) :
    mass x = mass (fun _ => false) ∧ label x ≠ label (toggle x i) := by
  have pair := fun y j => balanced _ _ (hn y) (hn (toggle y j)) (h y j)
  exact ⟨connected mass (fun y j => (pair y j).1.symm) x, (pair x i).2 hx⟩

end
end DeepThought.BlindRigidity
