import Mathlib
namespace DeepThought.FaultReturn
open Finset
open scoped Classical

variable {S C : Type} (step : C → S → S → Prop)
    (out : S → Prop) (cue : ℕ → C)

def hit (t : ℕ) : ℕ → S → Prop
  | 0, x => out x
  | n+1, x => out x ∨ ∃ y, step (cue t) x y ∧ hit (t+1) n y

def same (t u n : ℕ) : Prop := ∀ i < n, cue (t+i) = cue (u+i)

theorem replay (n t u : ℕ) (h : same cue t u n) (x : S) :
    hit step out cue t n x ↔ hit step out cue u n x := by
  induction n generalizing t u x with
  | zero => simp [hit]
  | succ n ih =>
    have e : cue t = cue u := by simpa using h 0 (by omega)
    have tail : same cue (t+1) (u+1) n := by
      intro i hi
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using h (i+1) (by omega)
    simp only [hit, e, ih _ _ tail]

theorem extend (n m t : ℕ) (x : S) (h : n ≤ m) :
    hit step out cue t n x → hit step out cue t m x := by
  induction n generalizing m t x with
  | zero => cases m <;> simp only [hit] <;> tauto
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [hit]
      rintro (hx | ⟨y,he,hy⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨y,he,ih m _ _ (by omega) hy⟩

variable [Fintype S]

noncomputable def waiting (t n : ℕ) : Finset S :=
  univ.filter fun x => ¬ hit step out cue t n x

-- A word after which every still-possible hit has already been possible.
theorem decisive (start : ℕ) :
    ∃ t ≥ start, ∃ n, ∀ u ≥ start, same cue t u n →
      ∀ x, (∃ m, hit step out cue u m x) → hit step out cue u n x := by
  let P := fun k => ∃ t ≥ start, ∃ n, (waiting step out cue t n).card = k
  have ex : ∃ k, P k := ⟨_, start, le_rfl, 0, rfl⟩
  obtain ⟨t,ht,n,hn⟩ := Nat.find_spec ex
  refine ⟨t,ht,n,fun u hu eq x ⟨m,hm⟩ => ?_⟩
  have he : waiting step out cue u n = waiting step out cue t n := by
    ext y
    simp only [waiting, mem_filter, replay step out cue n t u eq y]
  have sub : waiting step out cue u (max n m) ⊆ waiting step out cue u n := by
    intro y
    simp only [waiting, mem_filter, mem_univ, true_and]
    exact mt (extend step out cue n _ u y (le_max_left _ _))
  have low := Nat.find_min' ex (show P (waiting step out cue u (max n m)).card from
    ⟨u,hu,max n m,rfl⟩)
  have ident := eq_of_subset_of_card_le sub (by rw [he, hn]; exact low)
  by_contra no
  have hmem : x ∈ waiting step out cue u n := by simp [waiting, no]
  rw [← ident] at hmem
  exact (mem_filter.mp hmem).2 (extend step out cue m _ u x (le_max_right _ _) hm)

def escapes : Prop := ∀ n, ∃ T, ∀ u ≥ T, ∃ x, (∃ m, hit step out cue u m x) ∧
    ¬ hit step out cue u n x

theorem transient (h : escapes step out cue) (start : ℕ) :
    ∃ t ≥ start, ∃ n T, ∀ u ≥ T, ¬ same cue t u n := by
  obtain ⟨t,ht,n,he⟩ := decisive step out cue start
  obtain ⟨T,hT⟩ := h n
  refine ⟨t,ht,n,max T start,fun u hu eq => ?_⟩
  obtain ⟨x,hx,no⟩ := hT u (by omega)
  exact no (he u (by omega) eq x hx)

theorem distinct (h : escapes step out cue) (t u : ℕ) (lt : t < u) :
    ∃ i, cue (t+i) ≠ cue (u+i) := by
  by_contra! eq
  obtain ⟨v,hv,n,T,hT⟩ := transient step out cue h t
  have shift : ∀ k : ℕ, ∃ w ≥ v+k, same cue v w n := by
    intro k
    induction k with
    | zero => exact ⟨v, by omega, fun _ _ => rfl⟩
    | succ k ih =>
      obtain ⟨w,hw,e⟩ := ih
      refine ⟨w+(u-t), by omega, fun i hi => ?_⟩
      rw [e i hi]
      simpa only [show t+(w+i-t) = w+i by omega,
        show u+(w+i-t) = w+(u-t)+i by omega] using eq (w+i-t)
  obtain ⟨w,hw,e⟩ := shift T
  exact hT w (by omega) e

theorem timestamp (h : escapes step out cue) (t : ℕ) :
    ∃ L, ∀ u, same cue t u L → u = t := by
  obtain ⟨v,hv,n,T,hT⟩ := transient step out cue h t
  have separate : ∀ u, ∃ i, u ≠ t → cue (t+i) ≠ cue (u+i) := by
    intro u
    rcases lt_trichotomy t u with lt | e | gt
    · obtain ⟨i,hi⟩ := distinct step out cue h t u lt
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun ne => (ne e.symm).elim⟩
    · obtain ⟨i,hi⟩ := distinct step out cue h u t gt
      exact ⟨i, fun _ => Ne.symm hi⟩
  choose f hf using separate
  refine ⟨max (v-t+n) ((range T).sup f+1), fun u e => ?_⟩
  by_cases hu : u < T
  · by_contra ne
    have le : f u ≤ (range T).sup f := le_sup (mem_range.mpr hu)
    exact hf u ne (e (f u) (by omega))
  · exfalso
    apply hT (u+(v-t)) (by omega)
    intro i hi
    simpa only [show t+(v-t+i) = v+i by omega, Nat.add_assoc] using
      e (v-t+i) (by omega)

end DeepThought.FaultReturn
