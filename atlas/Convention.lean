import Turnover
namespace DeepThought.Convention
open DeepThought.Turnover
set_option maxRecDepth 8000
set_option maxHeartbeats 2500000

/-- Payoff uses only the four possible one-input changes. -/
abbrev Rule := Bool × Bool × Bool × Bool
def read (f : Rule) (a b : Bool) :=
  if a then (if b then f.2.2.2 else f.2.2.1) else (if b then f.2.1 else f.1)
def score (f : Rule) :=
  let (a,b,c,d) := f
  (a ^^ b).toNat + (a ^^ c).toNat + (b ^^ d).toNat + (c ^^ d).toNat
def edit (f : Rule) (i : Site) : Rule :=
  let (a,b,c,d) := f
  match i.val with
  | 0 => (!a,b,c,d)
  | 1 => (a,!b,c,d)
  | 2 => (a,b,!c,d)
  | _ => (a,b,c,!d)

theorem localOptimum : ∀ f : Rule, score f = 4 ↔
    ∀ a b, read f a b = (f.1 ^^ a ^^ b) := by decide

theorem neutralPath : ∀ f : Rule, score f = 4 ∨ ∃ i,
    score f ≤ score (edit f i) ∧
      (score (edit f i) = 4 ∨ ∃ j, score (edit (edit f i) j) = 4) := by decide

theorem plateau : ∀ i, score (edit (false,false,true,true) i) = 2 := by decide

def joinBy (i : Site) (f : Rule) (g : Graph) :=
  frame i (rebuild (read f) (face i g),face i g)

def convention (i : Site) (s : Bool) (g : Graph) :=
  frame i (tint s (rebuild (fun a b => a ^^ b) (face i g)),face i g)

theorem shared (f : Rule) (i : Site) :
    score f = 4 ↔ ∀ t, holds (parity t) (frame i (rebuild (read f) t,t)) := by
  constructor
  · rw [localOptimum]
    intro h t
    rw [uniqueCompletion]
    have k : ∀ s t, rebuild (fun a b => s ^^ a ^^ b) t = t ∨
        rebuild (fun a b => s ^^ a ^^ b) t = tint true t := by decide
    rw [show read f = (fun a b => f.1 ^^ a ^^ b) from funext fun a => funext (h a)]
    exact k _ _
  · intro h
    rw [localOptimum]
    exact forcedLocal i _ h

theorem uniformPhase : ∀ i s g j,
    parity (star j (convention i s g)) = s := by decide

theorem stored : ∀ i s g, holds (parity (face i g)) (convention i s g) := by decide

theorem frozen : ∀ i s g j, convention j s (convention i s g) = convention i s g := by decide

theorem rigid (i : Site) (f : Rule)
    (ok : ∀ t, holds (parity t) (frame i (rebuild (read f) t,t))) (g : Graph) (j : Site) :
    joinBy j f (joinBy i f g) = joinBy i f g := by
  have h := (localOptimum f).mp ((shared f i).mpr ok)
  have eq (p : Site) (x : Graph) : joinBy p f x = convention p f.1 x := by
    have k : ∀ s t, rebuild (fun a b => s ^^ a ^^ b) t =
        tint s (rebuild (fun a b => a ^^ b) t) := by decide
    unfold joinBy convention
    rw [show read f = (fun a b => f.1 ^^ a ^^ b) from funext fun a => funext (h a), k]
  rw [eq,eq,frozen]

/-- Each survivor cached its own star parity before erasure. The survivor
opposite edge a now sees b and c. It toggles its cached convention. -/
def cached (i : Site) (memory : Triple) (t : Triple) : Graph :=
  let (a,b,c) := t
  let (u,v,w) := memory
  frame i (((!u) ^^ b ^^ c, (!v) ^^ a ^^ c, (!w) ^^ a ^^ b),t)

def cache (i : Site) (g : Graph) : Triple :=
  let (a,b,c) := face i g
  let (p,q,r) := star i g
  (p ^^ b ^^ c,q ^^ a ^^ c,r ^^ a ^^ b)

def renewOne (i : Site) (g : Graph) := cached i (cache i g) (face i g)

theorem reverseStar : ∀ i g, renewOne i g = frame i (tint true (star i g), face i g) := by
  decide

theorem preserves : ∀ i g j, parity (face j (renewOne i g)) = parity (face j g) := by
  decide

theorem moves : ∀ i g, renewOne i g ≠ g := by decide

theorem reversible : ∀ i g, renewOne i (renewOne i g) = g := by decide

theorem phaseFlips : ∀ i g j, parity (star j (renewOne i g)) = !(parity (star j g)) := by
  decide

theorem disagreement : ∀ i m t, holds (parity t) (cached i m t) ↔
    (m.1 = m.2.1 ∧ m.2.1 = m.2.2) := by decide

def evolve (g : Graph) (l : List Site) := l.foldl (fun h i => renewOne i h) g

theorem enduring (g : Graph) (l : List Site) (j : Site) :
    parity (face j (evolve g l)) = parity (face j g) := by
  induction l generalizing g with
  | nil => rfl
  | cons i l ih => exact (ih (renewOne i g)).trans (preserves i g j)

theorem fullCycle : ∀ g, evolve g [0,1,2,3] = g := by decide

theorem preservesIff (g : Graph) (l : List Site) (c : Bool) :
    holds c (evolve g l) ↔ holds c g := by
  simp only [holds,enduring]

theorem formationThenMotion (i : Site) (s : Bool) (g : Graph) (l : List Site) :
    holds (parity (face i g)) (evolve (convention i s g) l) :=
  (preservesIff _ _ _).mpr (stored i s g)

/-- The required changes to the three edges incident to site zero can be
made independently by scheduling their other endpoints once each. -/
def chooseSteps (g : Graph) (t : Triple) : List Site :=
  (if g.1.1 = t.1 then [] else [1]) ++
  (if g.1.2.1 = t.2.1 then [] else [2]) ++
  (if g.1.2.2 = t.2.2 then [] else [3])

theorem chooseStar : ∀ g t, star 0 (evolve g (chooseSteps g t)) = t := by decide

theorem fullOrbit (c : Bool) (g : Graph) (hg : holds c g) (h : Graph) :
    (∃ l, evolve g l = h) ↔ holds c h := by
  constructor
  · rintro ⟨l,rfl⟩
    exact (preservesIff _ _ _).mpr hg
  · intro hh
    let w := chooseSteps g (star 0 h)
    have e := determined 0 c _ ((preservesIff g w c).mpr hg)
    unfold w at e
    rw [chooseStar,determined 0 c h hh] at e
    exact ⟨w,e.symm⟩

theorem alignedCache : ∀ i s g j,
    cache j (convention i s g) = (s,s,s) := by decide

theorem autonomousPhase (i : Site) (s : Bool) (g : Graph) (j : Site) :
    renewOne j (convention i s g) = convention j (!s) (convention i s g) := by
  unfold renewOne
  rw [alignedCache]
  have k : ∀ p a t, cached p (a,a,a) t = frame p (tint (!a) (rebuild (fun b d => b ^^ d) t),t) := by decide
  exact k j s _
end DeepThought.Convention
