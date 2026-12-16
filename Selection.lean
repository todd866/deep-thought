/- Finite counts over states that include the recorder and its initial conditions.
   A failed run returns none. A constant character has the all-false label. -/
namespace DeepThought.Selection

abbrev Label (D : Type) := D → Bool

def rephase {D : Type} (m l : Label D) : Label D := fun d => m d ^^ l d

theorem rephase_involutive {D : Type} (m l : Label D) :
    rephase m (rephase m l) = l := by
  funext d
  cases hm : m d <;> cases hl : l d <;> simp [rephase, hm, hl]

theorem relative_invariant {D : Type} (m a b : Label D) :
    rephase (rephase m a) (rephase m b) = rephase a b := by
  funext d
  simp [rephase, Bool.xor_left_comm]

section
variable {S D : Type} [DecidableEq (Label D)]
variable (select : S → Option (Label D))

def successful (select : S → Option (Label D)) (l : Label D) (s : S) : Bool :=
  decide (select s = some l)

/- A completed selector is equivariant when the same rephasing of every
   input state changes every successful label by the same Boolean mask. -/
def Equivariant (m : Label D) (tau : S → S) : Prop :=
  ∀ s l, select s = some l ↔
    select (tau s) = some (rephase m l)

theorem count_rephase
    (states : List S) (m : Label D) (tau : S → S)
    (hperm : (states.map tau).Perm states)
    (heq : Equivariant select m tau) (l : Label D) :
    List.countP (successful select l) states =
      List.countP (successful select (rephase m l)) states := by
  have hmap :
      List.countP (successful select (rephase m l)) (states.map tau) =
        List.countP (successful select (rephase m l)) states :=
    hperm.countP_eq _
  rw [List.countP_map] at hmap
  rw [← hmap]
  apply List.countP_congr
  intro s _
  simpa [successful] using heq s l

/- If every mask has a permutation-equivariant action, all labels occur with
   the same frequency, including labels that never occur. -/
theorem all_counts_equal
    (states : List S)
    (equivariant : ∀ m : Label D, ∃ tau : S → S,
      (states.map tau).Perm states ∧ Equivariant select m tau)
    (a b : Label D) :
    List.countP (successful select a) states =
      List.countP (successful select b) states := by
  let m : Label D := fun d => a d ^^ b d
  obtain ⟨tau, hp, heq⟩ := equivariant m
  have h := count_rephase select states m tau hp heq a
  rw [show rephase m a = b by
    funext d
    dsimp [m, rephase]
    cases a d <;> cases b d <;> simp] at h
  exact h

/-- Keep any event determined by an invariant observation, including a full
sequence of pairwise scores. Even inside that event, all labels tie. -/
theorem counts_given_trace {T : Type} (observe : S → T) (keep : T → Bool)
    (states : List S)
    (action : ∀ m : Label D, ∃ tau : S → S, (states.map tau).Perm states ∧
      Equivariant select m tau ∧ ∀ s, observe (tau s) = observe s)
    (a b : Label D) :
    let chosen := fun s => if keep (observe s) then select s else none
    List.countP (successful chosen a) states = List.countP (successful chosen b) states := by
  apply all_counts_equal
  intro m
  obtain ⟨tau, hp, he, ho⟩ := action m
  refine ⟨tau, hp, ?_⟩
  intro s l
  simp only [ho]
  cases keep (observe s)
  · simp
  · simpa using he s l

end

/-- A run and its relabelled twin have the same transcript but different
labels. No function of that transcript can name both correctly. -/
theorem indistinguishable {S T D : Type} (observe : S → T) (decode : T → Label D)
    (x y : S) (same : observe x = observe y) (a m : Label D) (i : D) (flips : m i = true) :
    ¬ (decode (observe x) = a ∧ decode (observe y) = rephase m a) := by
  rintro ⟨h, h'⟩
  rw [← same, h] at h'
  have bad := congrFun h' i
  simp [rephase, flips] at bad

end DeepThought.Selection
