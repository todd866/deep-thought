import ObserverClock
import Mathlib.Topology.Algebra.Indicator
import Mathlib.Topology.Connected.Clopen

namespace DeepThought.ObserverFactor
open Set
variable {X : Type*} [TopologicalSpace X]

def Alternates (a b : ℝ) : Prop :=
  (1 ≤ a ∧ b ≤ -1) ∨ (a ≤ -1 ∧ 1 ≤ b)

def Robust (F : X → X) (x : X) : Prop :=
  ∃ f : X → ℝ, Continuous f ∧ ∀ n : ℕ, Alternates (f (F^[n] x)) (f (F^[n+1] x))

def Split (F : X → X) : Prop :=
  ∃ U : Set X, IsClopen U ∧ ∀ y, F y ∈ U ↔ y ∉ U

theorem criterion (F : X → X) (hc : Continuous F) (x : X)
    (hd : DenseRange (fun n : ℕ => F^[n] x)) :
    Robust F x ↔ Split F := by
  constructor
  · rintro ⟨f,hf,step⟩
    have hg := hf.comp hc
    have closed : IsClosed {y | Alternates (f y) (f (F y))} :=
      ((isClosed_le continuous_const hf).inter (isClosed_le hg continuous_const)).union
      ((isClosed_le hf continuous_const).inter (isClosed_le continuous_const hg))
    have all (y : X) : Alternates (f y) (f (F y)) := by
      refine closure_minimal ?_ closed (hd y)
      rintro _ ⟨n,rfl⟩
      simpa only [Set.mem_ofPred_eq, Function.iterate_succ_apply'] using step n
    refine ⟨{y | 1 ≤ f y}, ⟨isClosed_le continuous_const hf, ?_⟩, ?_⟩
    · have eq : {y | 1 ≤ f y} = {y | 0 < f y} := by
        ext y
        simp only [Set.mem_ofPred_eq]
        rcases all y with h | h <;> constructor <;> intro <;> linarith
      rw [eq]
      exact isOpen_lt continuous_const hf
    · intro y
      simp only [Set.mem_ofPred_eq]
      rcases all y with h | h <;> constructor <;> intro <;> linarith
  · rintro ⟨U,hu,flip⟩
    classical
    refine ⟨fun y => 2 * U.indicator (fun _ => (1:ℝ)) y - 1,
      (continuous_const.mul (hu.continuous_indicator continuous_const)).sub continuous_const, ?_⟩
    intro n
    rw [Function.iterate_succ_apply']
    by_cases h : F^[n] x ∈ U <;> norm_num [Alternates, Set.indicator, flip, h]

theorem connected [PreconnectedSpace X] (F : X → X) (hc : Continuous F) (x : X)
    (hd : DenseRange (fun n : ℕ => F^[n] x)) : ¬ Robust F x := by
  intro h
  obtain ⟨U,hu,flip⟩ := (criterion F hc x hd).mp h
  rcases isClopen_iff.mp hu with h | h <;> simpa [h] using flip x

theorem unique (F : X → X) (x : X) (hd : DenseRange (fun n : ℕ => F^[n] x))
    (U V : Set X) (hu : IsClopen U) (hv : IsClopen V)
    (u : ∀ y, F y ∈ U ↔ y ∉ U) (v : ∀ y, F y ∈ V ↔ y ∉ V)
    (initial : x ∈ U ↔ x ∈ V) : U = V := by
  have same (n : ℕ) : F^[n] x ∈ U ↔ F^[n] x ∈ V := by
    induction n with
    | zero => exact initial
    | succ n ih => rw [Function.iterate_succ_apply',u,v,ih]
  have cl := (hu.1.inter hv.1).union (hu.compl.1.inter hv.compl.1)
  have sub : range (fun n : ℕ => F^[n] x) ⊆ (U ∩ V) ∪ (Uᶜ ∩ Vᶜ) := by
    rintro _ ⟨n,rfl⟩
    by_cases h : F^[n] x ∈ U
    · exact Or.inl ⟨h,(same n).mp h⟩
    · exact Or.inr ⟨h,mt (same n).mpr h⟩
  ext y
  rcases closure_minimal sub cl (hd y) with h | h
  · exact iff_of_true h.1 h.2
  · exact iff_of_false h.1 h.2

theorem phaseOnly (F : X → X) (x : X) (hd : DenseRange (fun n : ℕ => F^[n] x))
    (U V : Set X) (hu : IsClopen U) (hv : IsClopen V)
    (u : ∀ y, F y ∈ U ↔ y ∉ U) (v : ∀ y, F y ∈ V ↔ y ∉ V) :
    U = V ∨ U = Vᶜ := by
  by_cases h : x ∈ U ↔ x ∈ V
  · exact Or.inl (unique F x hd U V hu hv u v h)
  · right
    apply unique F x hd U Vᶜ hu hv.compl u
    · intro y
      exact not_congr (v y)
    · rw [mem_compl_iff]
      tauto

end DeepThought.ObserverFactor
