import ClockPair
import MetaLoop
import ShearRecord
import Mathlib.Tactic.Abel

namespace DeepThought.Ontology
variable {X R A B : Type}

/-- An answer depends only on the available record. -/
def Determines (record : X → R) (answer : X → A) :=
  ∀ x y, record x = record y → answer x = answer y

theorem decode (r : X → R) (a : X → A) :
    Determines r a ↔ ∃ d : Set.range r → A, ∀ x, d ⟨r x,x,rfl⟩ = a x := by
  constructor
  · intro h
    exact ⟨fun z => a (Classical.choose z.property),fun x =>
      h _ x (Classical.choose_spec (show ∃ y, r y = r x from ⟨x,rfl⟩))⟩
  · rintro ⟨d,h⟩ x y e
    exact (h x).symm.trans ((congrArg d (Subtype.ext e)).trans (h y))

theorem compose {r : X → R} {a : X → A} {b : X → B}
    (p : Determines r a) (q : Determines a b) : Determines r b :=
  fun x y e => q x y (p x y e)

/-- Two paths share endpoints. A local phase convention shifts both
transports by the same amount. The difference is the whole quotient. -/
theorem gauge {G : Type} [AddCommGroup G] (a : G × G → A) :
    Determines (fun p : G × G => p.1-p.2) a ↔
    ∀ x y k, a (x+k,y+k) = a (x,y) := by
  constructor
  · intro h x y k
    apply h
    dsimp
    abel
  · rintro h ⟨x,y⟩ ⟨u,v⟩ e
    change x-y = u-v at e
    have eq : u+(y-v) = x := by
      calc
        _ = u-v+y := by abel
        _ = x := by rw [← e]; abel
    simpa only [eq,show v+(y-v) = y by abel] using h u v (y-v)

theorem clock : ¬ Determines (fun a : ℝ => ClockPair.mode a) id := by
  intro h
  have eq : ClockPair.mode (1/(2:ℝ)) = ClockPair.mode 2 :=
    funext fun q => funext fun u => propext (ClockPair.dual 2 q u)
  have bad := h _ _ eq
  norm_num at bad

open MetaLoop MetaLoop.Branch in
theorem memory : ¬ Determines (fun p : Unit × Branch => p.1)
    (fun p => (probe p.2 centre).2) := by
  intro h
  have bad := h ((),forward centre) ((),backward centre) rfl
  change (probe (forward centre) centre).2 = (probe (backward centre) centre).2 at bad
  rw [contrast.1,contrast.2.1] at bad
  contradiction

open ShearRecord in
theorem fluid (t : ℝ) (lo : 0 < t) (hi : t < 1) :
    ¬ Determines record (fun a => readout a t 0) := by
  intro h
  have same : record 1 = record (-1) := by
    funext s y
    exact (past 1 _ _ s.property y.property).trans (past (-1) _ _ s.property y.property).symm
  have bad := h _ _ same
  obtain ⟨l,r⟩ := split t lo hi
  linarith

end DeepThought.Ontology

namespace DeepThought.Ontology

/-- In a homogeneous independent-scatterer model, extinction per length
is number density times cross section. Even positive data admit ambiguity. -/
abbrev Medium := {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2}

theorem opacity : ¬ Determines (fun p : Medium => p.val.1*p.val.2)
    (fun p => p.val.2) := by
  intro h
  have bad := h ⟨(1,2),by norm_num⟩ ⟨(2,1),by norm_num⟩ (by norm_num)
  norm_num at bad

end DeepThought.Ontology
