import PhaseFullMemory

namespace DeepThought.PhaseStrobe
open DeepThought.PhasePairLatch DeepThought.PhaseSyndrome DeepThought.PhaseWordFlow
open DeepThought.PhaseFullMemory DeepThought.PhaseRewire DeepThought.PhaseRetention
noncomputable section
variable {ι α : Type} [DecidableEq ι] [Fintype ι] [MetricSpace α]

def run : List (Equiv.Perm ι) → Equiv.Perm (ι → Word)
  | [] => 1
  | σ :: l => (network σ).trans (run l)

theorem future (l : List (Equiv.Perm ι)) {x y : ι → Word} (k : ℕ)
    (h : ∀ n : ℤ, -(k:ℤ) ≤ n → agree x y n) :
    ∀ n : ℤ, -(k:ℤ)-l.length ≤ n → agree (run l x) (run l y) n := by
  induction l generalizing k x y with
  | nil => intro n hn; exact h n (by simp at hn; omega)
  | cons σ l ih =>
    have t (n : ℤ) (hn : -(↑(k+1:ℕ):ℤ) ≤ n) : agree (network σ x) (network σ y) n :=
      gate σ Finset.univ (n+1) (h _ (by omega)) (fun _ => ⟨h 0 (by omega),h 1 (by omega)⟩)
    intro n hn
    exact ih (k+1) t n (by simp only [List.length_cons] at hn; omega)

theorem past (l : List (Equiv.Perm ι)) {x y : ι → Word} (k : ℕ)
    (h : ∀ n : ℤ, n ≤ k → agree x y n) :
    ∀ n : ℤ, n ≤ (k:ℤ)+l.length → agree ((run l).symm x) ((run l).symm y) n := by
  induction l with
  | nil => intro n hn; exact h n (by simp at hn; omega)
  | cons σ l ih =>
    have t (m : ℤ) (hm : m ≤ (k:ℤ)+l.length+1) :
        agree (move ((run l).symm x) (-1)) (move ((run l).symm y) (-1)) m :=
      ih (m+ -1) (by omega)
    intro n hn
    simp only [List.length_cons] at hn
    exact gate σ Finset.univ n (t n (by omega)) (fun _ => ⟨t 0 (by omega),t 1 (by omega)⟩)

theorem tails (l : List (Equiv.Perm ι)) (hl : l ≠ []) (f : Population ι → α)
    (hc : ContinuousOn f (Set.range state)) (hf : ∀ x, f (state (run l x)) = f (state x))
    (x y : ι → Word) (h : (∀ n, 0 ≤ n → agree x y n) ∨ (∀ n, n ≤ 0 → agree x y n)) :
    f (state x) = f (state y) := by
  have len : 0 < l.length := List.length_pos_of_ne_nil hl
  rcases h with h|h
  · have a (k : ℕ) : ∀ n : ℤ, -(k:ℤ) ≤ n → agree ((run l ^ k) x) ((run l ^ k) y) n := by
      induction k with
      | zero => simpa using h
      | succ k ih =>
        intro n hn
        rw [pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
        exact future l k ih n (by omega)
    exact sameLimit f hc (run l) hf x y (fun k n hn _ => a k n hn)
  · have a (k : ℕ) : ∀ n : ℤ, n ≤ k → agree (((run l).symm ^ k) x) (((run l).symm ^ k) y) n := by
      induction k with
      | zero => simpa using h
      | succ k ih =>
        intro n hn
        rw [pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
        exact past l k ih n (by omega)
    exact sameLimit f hc (run l).symm (fun z => by simpa using (hf ((run l).symm z)).symm)
      x y (fun k n _ hn => a k n hn)

theorem append (a b : List (Equiv.Perm ι)) (x : ι → Word) :
    run (a ++ b) x = run b (run a x) := by
  induction a generalizing x with
  | nil => rfl
  | cons σ a ih => exact ih (network σ x)

def steady (x : ι → Word) : ι → Word := fun i _ => x i 0

theorem stationary (l : List (Equiv.Perm ι)) (x : ι → Word) :
    run l (steady x) = steady x := by
  induction l with
  | nil => rfl
  | cons σ l ih =>
    have e : network σ (steady x) = steady x := by
      funext i n
      change fire σ Finset.univ (steady x) i (n+1) = _
      have z (j : ι) : delta (steady x j) = 0 := by simp [delta,steady]
      simp only [fire,Finset.mem_univ,ite_true,z,neutral]
      rfl
    exact (congrArg (run l) e).trans ih

theorem suffix (a b : List (Equiv.Perm ι)) (hl : a ++ b ≠ []) (f : Population ι → α)
    (hc : ContinuousOn f (Set.range state))
    (hf : ∀ x, f (state (run (a ++ b) x)) = f (state x)) (x : ι → Word) :
    f (state (run b x)) = f (state x) := by
  let z : ι → Word := fun i n => if n ≤ 0 then x i n else x i 0
  have p (n : ℤ) (hn : n ≤ 0) : agree x z n := fun i => by simp [z,hn]
  have q (n : ℤ) (hn : 0 ≤ n) : agree z (steady x) n := by
    intro i
    rcases hn.eq_or_lt with h|h
    · subst n; simp [z,steady]
    · simp [z,steady,not_le.mpr h]
  have r (v : ι → Word) : f (state (run b v)) = f (state ((run a).symm v)) := by
    simpa only [append,Equiv.apply_symm_apply] using hf ((run a).symm v)
  have t := tails _ hl f hc hf
  have e := past a 0 (x := x) (y := z) (by simpa using p)
  have u := future b 0 (x := z) (y := steady x) (by simpa using q)
  calc
    _ = f (state ((run a).symm x)) := r x
    _ = f (state ((run a).symm z)) := t _ _ (.inr (fun n hn => e n (by omega)))
    _ = f (state (run b z)) := (r z).symm
    _ = f (state (run b (steady x))) := t _ _ (.inl (fun n hn => u n (by omega)))
    _ = f (state (steady x)) := by rw [stationary]
    _ = f (state z) := (t _ _ (.inl q)).symm
    _ = f (state x) := (t _ _ (.inr p)).symm

theorem rounds (l : List (Equiv.Perm ι)) (f : Population ι → α)
    (hc : ContinuousOn f (Set.range state)) :
    (∀ x, f (state (run l x)) = f (state x)) ↔
      ∀ σ ∈ l, ∀ x, f (state (network σ x)) = f (state x) := by
  induction l with
  | nil => simp [run]
  | cons σ l ih =>
    constructor
    · intro h
      have t := suffix [σ] l (by simp) f hc h
      intro τ hτ x
      rcases List.mem_cons.mp hτ with rfl|u
      · exact (t (network τ x)).symm.trans (h x)
      · exact ih.mp t τ u x
    · intro h x
      have t := ih.mpr (fun τ hτ => h τ (List.mem_cons_of_mem _ hτ))
      exact (t (network σ x)).trans (h σ (by simp) x)

theorem classification (l : List (Equiv.Perm ι)) (hl : l ≠ []) (f : Population ι → α)
    (hc : ContinuousOn f (Set.range state)) :
    (∀ x, f (state (run l x)) = f (state x)) ↔
    ∀ x y, totals {σ | σ ∈ l} (column x) = totals {σ | σ ∈ l} (column y) →
      f (state x) = f (state y) := by
  rw [rounds l f hc]
  exact fullClassification {σ | σ ∈ l} (by cases l with | nil => contradiction | cons a t => exact ⟨a,by simp⟩) f hc

end
end DeepThought.PhaseStrobe
