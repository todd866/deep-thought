import Mathlib
namespace DeepThought.EventBalance
open MeasureTheory
noncomputable section

/- Samples are directed changes. No iterate, clock, or deterministic microdynamics. -/
variable {X S I : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (A : Set X) (u v : X → S)

/-- Balance is required only for the visible register. -/
def Balanced (μ : Measure X) := ∀ B : Set S, μ.real (u ⁻¹' B) = μ.real (v ⁻¹' B)

def leak := {x | x ∉ A ∧ u x ≠ v x}
def wrong (g : S → S) := {x | x ∈ A ∧ v x ≠ g (u x)}

theorem split_mass (ma : MeasurableSet A) (B : Set S) :
    μ.real (A ∩ u ⁻¹' B) + μ.real (Aᶜ ∩ u ⁻¹' B) = μ.real (u ⁻¹' B) := by
  rw [Set.inter_comm A,Set.inter_comm Aᶜ]
  simp only [measureReal_def]
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ← Set.diff_eq, measure_inter_add_diff _ ma]

theorem one_side (ma : MeasurableSet A) (bal : Balanced u v μ) (B : Set S) :
    μ.real (A ∩ u ⁻¹' B) ≤ μ.real (A ∩ v ⁻¹' B) + μ.real (leak A u v) := by
  have sub : Aᶜ ∩ v ⁻¹' B ⊆ (Aᶜ ∩ u ⁻¹' B) ∪ leak A u v := by
    intro x hx
    by_cases b : u x = v x
    · exact Or.inl ⟨hx.1,show u x ∈ B from b.symm ▸ (show v x ∈ B from hx.2)⟩
    exact Or.inr ⟨hx.1,b⟩
  have p := (measureReal_mono sub (measure_ne_top μ _)).trans (measureReal_union_le _ _)
  linarith [split_mass (μ := μ) A u ma B,split_mass (μ := μ) A v ma B,bal B]

theorem cut (ma : MeasurableSet A) (bal : Balanced u v μ) (B : Set S) :
    |μ.real (A ∩ u ⁻¹' B) - μ.real (A ∩ v ⁻¹' B)| ≤ μ.real (leak A u v) := by
  have a := one_side A u v ma bal B
  have b := one_side (μ := μ) A v u ma (fun D => (bal D).symm) B
  have eq : leak A v u = leak A u v := by ext; simp [leak,ne_comm]
  rw [eq] at b
  rw [abs_le]; constructor <;> linarith

theorem omitted (ma : MeasurableSet A) (bal : Balanced u v μ) (g : S → S) :
    μ.real (A ∩ u ⁻¹' (Set.range g)ᶜ) ≤ μ.real (wrong A u v g) + μ.real (leak A u v) := by
  apply (one_side A u v ma bal _).trans
  apply add_le_add_left
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  exact ⟨hx.1,fun eq => hx.2 ⟨u x,eq.symm⟩⟩

theorem reversible [Finite S] (ma : MeasurableSet A) (bal : Balanced u v μ) (g : S → S)
    (margin : ∀ s : S, μ.real (wrong A u v g) + μ.real (leak A u v) <
      μ.real (A ∩ u ⁻¹' {s})) : Function.Bijective g := by
  apply Finite.surjective_iff_bijective.mp
  intro s
  by_contra miss
  have sub : A ∩ u ⁻¹' {s} ⊆ A ∩ u ⁻¹' (Set.range g)ᶜ := by
    intro x hx
    exact ⟨hx.1,fun ⟨t,eq⟩ => miss ⟨t,eq.trans (show u x = s from hx.2)⟩⟩
  exact (not_lt_of_ge ((measureReal_mono sub).trans (omitted A u v ma bal g))) (margin s)

omit [IsProbabilityMeasure μ] in
/-- Any stationary deterministic evolution supplies a balanced edge law. -/
theorem stationary (F : X → X) (pres : MeasurePreserving F μ μ)
    (obs : ∀ B : Set S, MeasurableSet (u ⁻¹' B)) : Balanced u (u ∘ F) μ := by
  intro B
  simp only [measureReal_def,Set.preimage_comp,pres.measure_preimage (obs B).nullMeasurableSet]

def step (gate : I → S → S) (s : S) : Option I → S
  | none => s
  | some i => gate i s

theorem record (gate : I → S → S) (l : List (Option I)) (s : S) :
    l.foldl (step gate) s = (l.filterMap id).foldl (fun a i => gate i a) s := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih => cases i <;> simp [step,ih]

theorem order (gate : I → S → S) :
    (∀ a b : List I, a.Perm b → ∀ s : S,
      a.foldl (fun r i => gate i r) s = b.foldl (fun r i => gate i r) s) ↔
    ∀ i j, Function.Commute (gate i) (gate j) := by
  constructor
  · intro h i j s
    exact h [j,i] [i,j] (List.Perm.swap i j []) s
  intro h a b p
  induction p with
  | nil => intro s; rfl
  | cons i p ih => intro s; exact ih (gate i s)
  | swap i j l =>
    intro s
    simp only [List.foldl_cons]
    rw [h i j s]
  | trans p q ih jh => intro s; exact (ih s).trans (jh s)

/-- The list supplies adjacency and orientation, without time stamps. -/
inductive Path (u v : X → S) : S → List X → S → Prop where
  | nil (s : S) : Path u v s [] s
  | cons (x : X) {xs : List X} {s : S} :
      Path u v (v x) xs s → Path u v (u x) (x :: xs) s

open scoped Classical in
def bit (p : Prop) : ℕ := if p then 1 else 0

def missing (g : S → S) (s : S) := bit (s ∉ Set.range g)
def used (g : S → S) (x : X) := bit (x ∈ A ∧ u x ∉ Set.range g)
def fault (g : S → S) (x : X) := bit (x ∈ wrong A u v g ∪ leak A u v)

omit [MeasurableSpace X] in
theorem edge (g : S → S) (x : X) :
    used A u g x + missing g (v x) ≤ missing g (u x) + fault A u v g x := by
  by_cases a : x ∈ A
  · have eq : used A u g x = missing g (u x) := by simp [used,missing,a]
    rw [eq,Nat.add_le_add_iff_left]
    by_cases b : v x ∈ Set.range g
    · simp [missing,bit,b]
    have bad : x ∈ wrong A u v g ∪ leak A u v :=
      Or.inl ⟨a,fun h => b ⟨u x,h.symm⟩⟩
    simp [missing,fault,bit,b,bad]
  have eq : used A u g x = 0 := by simp [used,bit,a]
  rw [eq,zero_add]
  by_cases e : u x = v x
  · rw [e]; omega
  have bad : x ∈ wrong A u v g ∪ leak A u v := Or.inr ⟨a,e⟩
  simp only [fault,bit,if_pos bad]
  have h : missing g (v x) ≤ 1 := by unfold missing bit; split <;> omega
  omega

omit [MeasurableSpace X] in
theorem finite_path (g : S → S) {s t : S} {xs : List X} (p : Path u v s xs t) :
    (xs.map (used A u g)).sum + missing g t ≤
      missing g s + (xs.map (fault A u v g)).sum := by
  induction p with
  | nil => simp
  | cons x p ih =>
    simp only [List.map_cons,List.sum_cons]
    have e := edge A u v g x
    omega

omit [MeasurableSpace X] in
theorem paid_returns (g : S → S) {s t : S} {xs : List X} (p : Path u v s xs t) :
    (xs.map (used A u g)).sum ≤ 1 + (xs.map (fault A u v g)).sum := by
  have h := finite_path A u v g p
  have b : missing g s ≤ 1 := by unfold missing bit; split <;> omega
  omega
end
end DeepThought.EventBalance
