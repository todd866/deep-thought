import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! An intervention T is defined on all states. K restricts the
starting state. Only a forward orbit of T is needed. -/
namespace DeepThought.OrbitStay
open Function Set
noncomputable section

variable {X : Type*} [TopologicalSpace X] {T : X → X} {K : Set X}

def Holds (T : X → X) (K : Set X) := ∃ x, ∀ n : ℕ, T^[n] x ∈ K

def Compelled (T : X → X) (K : Set X) :=
  ∀ u : C(X,ℝ), ∃ x ∈ K, u (T x) = u x

/-- Every split into closed colours leaves an orbit in a single colour. -/
def Unsplit (T : X → X) (K : Set X) :=
  ∀ A B : Set X, IsClosed A → IsClosed B → Disjoint A B → A ∪ B = K →
    Holds T A ∨ Holds T B

omit [TopologicalSpace X] in
theorem mono {A : Set X} (h : Holds T A) (sub : A ⊆ K) : Holds T K := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x,fun n => sub (hx n)⟩

theorem escape [T2Space X] (c : Continuous T) (k : IsCompact K) (h : ¬ Holds T K) :
    ∃ N : ℕ, ∀ x, ∃ i ≤ N, T^[i] x ∉ K := by
  by_contra! fail
  let s := fun n : ℕ => ⋂ i ≤ n, T^[i] ⁻¹' K
  have mem (x : X) (n : ℕ) : x ∈ s n ↔ ∀ i ≤ n, T^[i] x ∈ K := by
    simp [s]
  have dec (n : ℕ) : s (n+1) ⊆ s n :=
    fun x hx => (mem x n).mpr (fun i hi => (mem x _).mp hx i (by omega))
  have live (n : ℕ) : (s n).Nonempty := by
    obtain ⟨x,hx⟩ := fail n
    exact ⟨x,(mem x n).mpr hx⟩
  have compact : IsCompact (s 0) := by simpa [s] using k
  have closed (n : ℕ) : IsClosed (s n) :=
    isClosed_iInter fun i => isClosed_iInter fun _ => k.isClosed.preimage (c.iterate i)
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    s dec live compact closed
  exact h ⟨x,fun i => (mem x i).mp (mem_iInter.mp hx i) i le_rfl⟩

/-- A strictly increasing real score excludes every orbit confined to K. -/
theorem no_ascent (c : Continuous T) (k : IsCompact K) (u : C(X, ℝ))
    (rise : ∀ x ∈ K, u x < u (T x)) : ¬ Holds T K := by
  rintro ⟨x,hx⟩
  have live : K.Nonempty := ⟨x,hx 0⟩
  let d := fun y => u (T y) - u y
  have cont : Continuous d := (u.continuous.comp c).sub u.continuous
  obtain ⟨y,hy,small⟩ := k.exists_isMinOn live cont.continuousOn
  obtain ⟨z,_,big⟩ := k.exists_isMaxOn live u.continuous.continuousOn
  have pos : 0 < d y := sub_pos.mpr (rise y hy)
  have sum (n : ℕ) : u x + n*d y ≤ u (T^[n] x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have inc : d y ≤ u (T (T^[n] x)) - u (T^[n] x) := small (hx n)
      rw [iterate_succ_apply',Nat.cast_succ]
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt ((u z - u x)/d y)
  have zz : u x + n*d y ≤ u z := (sum n).trans (big (hx n))
  linarith [(div_lt_iff₀ pos).mp hn]

theorem sufficient [T2Space X] (c : Continuous T) (k : IsCompact K) (h : Unsplit T K) :
    Compelled T K := by
  intro u
  by_contra! avoid
  let A := K ∩ {x | u x ≤ u (T x)}
  let B := K ∩ {x | u (T x) ≤ u x}
  have a := isClosed_le u.continuous (u.continuous.comp c)
  have b := isClosed_le (u.continuous.comp c) u.continuous
  have split : Disjoint A B :=
    disjoint_left.mpr fun x l r => avoid x l.1 (le_antisymm r.2 l.2)
  have cover : A ∪ B = K := by
    ext x
    exact ⟨fun e => e.elim And.left And.left,fun e =>
      (le_total (u x) (u (T x))).imp (fun p => ⟨e,p⟩) (fun p => ⟨e,p⟩)⟩
  rcases h A B (k.isClosed.inter a) (k.isClosed.inter b) split cover with l|r
  · exact no_ascent c (k.inter_right a) u
      (fun x hx => lt_of_le_of_ne hx.2 (avoid x hx.1).symm) l
  · exact no_ascent c (k.inter_right b) ⟨fun x => -u x,u.continuous.neg⟩
      (fun x hx => neg_lt_neg (lt_of_le_of_ne hx.2 (avoid x hx.1))) r

end
end DeepThought.OrbitStay
