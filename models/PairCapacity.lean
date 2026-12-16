import CoherentPairs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite

/-! Count the distinct complete sensor histories up to a dyadic deadline.
The orientation sequences need no probability law. We compare all sequences
with the two constant ones. These families have the same aggregate signal
and the same set of possible histories at any one chosen pair. -/
namespace DeepThought.PairCapacity
open DeepThought.CoherentPairs
noncomputable section

abbrev History (k : ℕ) := ℕ → Set.Icc (0 : ℝ) (2^k) → Option Bool

def history (ε : ℝ) (k : ℕ) (s : Bits) : History k :=
  fun j t => sensor ε s j t.val

abbrev Free (ε : ℝ) (k : ℕ) := ↥(Set.range (history ε k))
abbrev Tied (ε : ℝ) (k : ℕ) := ↥(Set.range (fun b : Bool => history ε k (fun _ => b)))

variable {ε : ℝ}

theorem history_eq_iff (hε : 0 < ε) (k : ℕ) (s u : Bits) :
    history ε k s = history ε k u ↔ ∀ i : Fin (k+1), s i = u i := by
  have cutoff (j : ℕ) : (2 : ℝ)^j ≤ 2^k ↔ j ≤ k :=
    pow_le_pow_iff_right₀ (by norm_num)
  constructor
  · intro eq i
    apply (same_history_iff hε s u (2^k)).mp _ i ((cutoff i).mpr (Nat.le_of_lt_succ i.isLt))
    intro j t ht
    exact congrFun (congrFun eq j) ⟨t, ht⟩
  · intro eq
    have same := (same_history_iff hε s u (2^k)).mpr fun j hj =>
      eq ⟨j, Nat.lt_succ_of_le ((cutoff j).mp hj)⟩
    funext j t
    exact same j t t.property

/-- The tail after k is irrelevant. Pick one representative with a false tail. -/
def extend {k : ℕ} (w : Fin (k+1) → Bool) : Bits :=
  fun j => if h : j < k+1 then w ⟨j,h⟩ else false

theorem extend_at {k : ℕ} (w : Fin (k+1) → Bool) (i : Fin (k+1)) : extend w i = w i := by
  simp [extend, i.isLt]

def freeEquiv (hε : 0 < ε) (k : ℕ) : (Fin (k+1) → Bool) ≃ Free ε k :=
  Equiv.ofBijective
    (fun w => ⟨history ε k (extend w), extend w, rfl⟩)
    (by
      constructor
      · intro w v h
        have eq := (history_eq_iff hε k (extend w) (extend v)).mp (congrArg Subtype.val h)
        funext i
        simpa only [extend_at] using eq i
      · rintro ⟨_, s, rfl⟩
        refine ⟨fun i => s i, Subtype.ext ((history_eq_iff hε k _ _).mpr ?_)⟩
        intro i
        exact extend_at _ i)

def tiedEquiv (hε : 0 < ε) (k : ℕ) : Bool ≃ Tied ε k :=
  Equiv.ofInjective (fun b : Bool => history ε k (fun _ => b)) (by
    intro b c h
    exact (history_eq_iff hε k (fun _ => b) (fun _ => c)).mp h ⟨0, Nat.succ_pos _⟩)

theorem free_count (hε : 0 < ε) (k : ℕ) : Nat.card (Free ε k) = 2^(k+1) := by
  rw [← Nat.card_congr (freeEquiv hε k), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

theorem tied_count (hε : 0 < ε) (k : ℕ) : Nat.card (Tied ε k) = 2 := by
  rw [← Nat.card_congr (tiedEquiv hε k), Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Even the complete temporal signal at one labelled pair has exactly the
same possibilities under the two families. Simultaneous constraints matter. -/
theorem same_single_pair (ε : ℝ) (j : ℕ) :
    Set.range (fun s : Bits => sensor ε s j) =
      Set.range (fun b : Bool => sensor ε (fun _ => b) j) := by
  ext f
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨s j, ?_⟩
    funext t
    rfl
  · rintro ⟨b, rfl⟩
    exact ⟨fun _ => b, rfl⟩

def aggregate (ε : ℝ) (s : Bits) (N : ℕ) (t : ℝ) := (along ε s N t, across ε s N t)

/-- All aggregate records, at all depths and times, give a single possibility. -/
theorem one_aggregate (ε : ℝ) :
    Set.range (aggregate ε) = {aggregate ε (fun _ => false)} ∧
    Set.range (fun b : Bool => aggregate ε (fun _ => b)) = {aggregate ε (fun _ => false)} := by
  have eq (s : Bits) : aggregate ε s = aggregate ε (fun _ => false) := by
    funext N t
    exact same_resultant ..
  exact ⟨Set.range_eq_singleton eq, Set.range_eq_singleton (fun _ => eq _)⟩

end
end DeepThought.PairCapacity
