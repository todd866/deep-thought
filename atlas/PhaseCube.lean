import PhaseNerve

namespace DeepThought.PhaseCube
noncomputable section
variable {α : Type} {q m : ℕ} {d : ℝ}

abbrev Corner (q : ℕ) := Fin q → Bool
abbrev Field (α : Type) (q : ℕ) := α → Fin q → ℝ

def fits (y : Field α q) (d : ℝ) (p : α → Bool) :=
  ∃ c : Fin q → ℝ, ∀ i, p i = true → ∀ j, -d ≤ y i j-c j ∧ y i j-c j < d

abbrev Mask (y : Field α q) (d : ℝ) := {p // fits y d p}
def stores (y : Field α q) (d : ℝ) (k : ℕ) :=
  Nonempty (Mask y d ↪ (Fin k → Bool))

theorem capacity [Fintype α] (y : Field α q) (d : ℝ) (k : ℕ) :
    stores y d k ↔ Nat.card (Mask y d) ≤ 2^k := by
  classical
  rw [Nat.card_eq_fintype_card]
  have h : Fintype.card (Fin k → Bool) = 2^k := by simp
  rw [← h]
  exact ⟨fun ⟨e⟩ => Fintype.card_le_of_injective e e.injective,
    Function.Embedding.nonempty_of_card_le⟩

theorem scalar (y : DeepThought.PhaseDrift.Reports m) (hd : 0 < d)
    (p : Fin m → Bool) :
    fits (q:=1) (fun i _ => y i) d p ↔ DeepThought.PhaseNerve.face y d p := by
  constructor
  · rintro ⟨c,h⟩ i j hi hj
    linarith [(h i hi 0).1,(h j hj 0).2]
  · intro f
    let r := ∑ i, |y i|
    have b (i : Fin m) : |y i| ≤ r :=
      Finset.single_le_sum (f:=fun j => |y j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    obtain ⟨e,_,w⟩ := DeepThought.PhaseNerve.witness b
      (by unfold r; positivity) hd (le_refl (r+d)) f
    exact ⟨fun _ => -e, fun i hi _ => by simpa using w i hi⟩

theorem lineBudget (y : DeepThought.PhaseDrift.Reports m) {r s : ℝ}
    (hy : ∀ i, |y i| ≤ r) (mono : Monotone y) (hr : 0 ≤ r)
    (hd : 0 < d) (hs : r+d ≤ s) (p : r < 1/2) (h : r+(s+d) < 1) (k : ℕ) :
    stores (q:=1) (fun i _ => y i) d k ↔
      ∃ E, DeepThought.PhaseSpacing.works r s d y (k:=k) E := by
  rw [capacity,DeepThought.PhaseNerve.bits hy mono hr hd hs p h]
  have eq := funext fun b => propext (scalar y hd b)
  unfold Mask
  rw [eq]

theorem partition (y z : Field α q) (_hd : 0 < d) (h : ∀ i j, |z i j-y i j| ≤ d)
    (p : Mask z d) :
    ∃ f : Corner q → Mask y d, ∀ i, p.val i = true ↔ ∃ b, (f b).val i = true := by
  classical
  obtain ⟨c,w⟩ := p.property
  let side (i : α) : Corner q := fun j => decide (c j ≤ y i j)
  let part (b : Corner q) := fun i => p.val i && decide (side i = b)
  have good (b : Corner q) : fits y d (part b) := by
    refine ⟨fun j => if b j then c j+d else c j-d,?_⟩
    intro i hi j
    simp only [part,Bool.and_eq_true,decide_eq_true_eq] at hi
    obtain ⟨u,v⟩ := w i hi.1 j
    obtain ⟨r,s⟩ := abs_le.mp (h i j)
    rw [← hi.2]
    simp only [side,decide_eq_true_eq]
    split <;> constructor <;> linarith
  refine ⟨fun b => ⟨part b,good b⟩,?_⟩
  intro i
  simp [part]

theorem ceiling (y z : Field α q) (hd : 0 < d) (h : ∀ i j, |z i j-y i j| ≤ d)
    (k : ℕ) (a : stores y d k) : stores z d (2^q*k) := by
  classical
  obtain ⟨enc⟩ := a
  choose f hf using partition y z hd h
  let g (p : Mask z d) := fun b => enc (f p b)
  have inj : Function.Injective g := by
    intro p r eq
    apply Subtype.ext
    funext i
    rw [Bool.eq_iff_iff,hf,hf]
    have e : f p = f r := funext fun b => enc.injective (congrFun eq b)
    rw [e]
  have bound : Fintype.card (Corner q → Fin k → Bool) ≤
      Fintype.card (Fin (2^q*k) → Bool) := by
    simp [Corner,← pow_mul,Nat.mul_comm]
  obtain ⟨pack⟩ := Function.Embedding.nonempty_of_card_le bound
  exact ⟨(⟨g,inj⟩ : Mask z d ↪ _).trans pack⟩

end
end DeepThought.PhaseCube
