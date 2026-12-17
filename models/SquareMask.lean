import Std

/-! A bit vector records the sign changes on the observed cells.
A list of vectors specifies the effect of flipping individual mask bits. -/
namespace DeepThought.SquareMask

variable {ι : Type}

def add (x y : ι → Bool) : ι → Bool := fun i => x i ^^ y i

def generated : List (ι → Bool) → (ι → Bool) → Prop
  | [], x => x = (fun _ => false)
  | v :: vs, x => generated vs x ∨ generated vs (add x v)

def linear (f : (ι → Bool) → Bool) : Prop :=
  ∀ x y, f (add x y) = (f x ^^ f y)

def separates (vs : List (ι → Bool)) (x : ι → Bool) : Prop :=
  ∃ f : (ι → Bool) → Bool, linear f ∧ (∀ v ∈ vs, f v = false) ∧ f x = true

private theorem exchange (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem obstruction (vs : List (ι → Bool)) (x : ι → Bool)
    (h : ¬ generated vs x) : separates vs x := by
  induction vs generalizing x with
  | nil =>
    have hit : ∃ i, x i = true := by
      apply Classical.byContradiction
      intro hn
      apply h
      change x = (fun _ => false)
      funext i
      cases hi : x i with
      | false => rfl
      | true => exact False.elim (hn ⟨i, hi⟩)
    obtain ⟨i, hi⟩ := hit
    exact ⟨fun y => y i, fun _ _ => rfl, by simp, hi⟩
  | cons v vs ih =>
    rw [generated] at h
    obtain ⟨f, hf, fzero, fx⟩ := ih x (fun a => h (Or.inl a))
    obtain ⟨g, hg, gzero, gxv⟩ := ih (add x v) (fun a => h (Or.inr a))
    rw [hg] at gxv
    cases fv : f v with
    | false => exact ⟨f, hf, by simp [fv]; exact fzero, fx⟩
    | true =>
      cases gv : g v with
      | false =>
        have gx : g x = true := by simpa [gv] using gxv
        exact ⟨g, hg, by simp [gv]; exact gzero, gx⟩
      | true =>
        have gx : g x = false := by
          cases eq : g x <;> simp_all
        refine ⟨fun y => f y ^^ g y, ?_, ?_, by simp [fx, gx]⟩
        · intro a b
          dsimp only
          rw [hf, hg]
          exact exchange _ _ _ _
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | ht
          · simp [fv, gv]
          · simp [fzero y ht, gzero y ht]

theorem invisible (vs : List (ι → Bool)) (x : ι → Bool)
    (h : generated vs x) (f : (ι → Bool) → Bool) (hf : linear f)
    (hz : ∀ v ∈ vs, f v = false) : f x = false := by
  induction vs generalizing x with
  | nil =>
    rw [generated] at h
    subst x
    have e := hf (fun _ => false) (fun _ => false)
    change f (fun _ => false) = (f (fun _ => false) ^^ f (fun _ => false)) at e
    simpa using e
  | cons v vs ih =>
    have ht : ∀ u ∈ vs, f u = false := fun u hu => hz u (List.mem_cons_of_mem _ hu)
    rw [generated] at h
    rcases h with a | a
    · exact ih x a ht
    · have e := ih (add x v) a ht
      rw [hf, hz v (by simp)] at e
      simpa using e

theorem criterion (vs : List (ι → Bool)) (x : ι → Bool) :
    separates vs x ↔ ¬ generated vs x := by
  constructor
  · rintro ⟨f, hf, hz, hx⟩ h
    rw [invisible vs x h f hf hz] at hx
    contradiction
  · exact obstruction vs x

end DeepThought.SquareMask
