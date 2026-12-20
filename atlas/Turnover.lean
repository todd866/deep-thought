import Mathlib
namespace DeepThought.Turnover

abbrev Site := Fin 4
abbrev Triple := Bool × Bool × Bool
/-- Opposite edge pairs occupy the same column: 01/23, 02/13, 03/12. -/
abbrev Graph := Triple × Triple
def frame (i : Site) (g : Graph) : Graph :=
  let ((a,b,c),(d,e,f)) := g
  match i.val with
  | 0 => g
  | 1 => ((a,e,f),(d,b,c))
  | 2 => ((d,b,f),(a,e,c))
  | _ => ((d,e,c),(a,b,f))

def star (i : Site) (g : Graph) := (frame i g).1
def face (i : Site) (g : Graph) := (frame i g).2
def parity (t : Triple) := t.1 ^^ t.2.1 ^^ t.2.2
def holds (c : Bool) (g : Graph) := ∀ i, parity (face i g) = c
instance (c : Bool) (g : Graph) : Decidable (holds c g) := by unfold holds; infer_instance

def tint (s : Bool) (t : Triple) : Triple := (s ^^ t.1,s ^^ t.2.1,s ^^ t.2.2)
/-- Only the three surviving edges and a fresh common bit enter. -/
def replace (i : Site) (s : Bool) (g : Graph) :=
  frame i (tint s (face i g),face i g)

set_option maxRecDepth 8000
set_option maxHeartbeats 2500000

theorem involution : ∀ i g, frame i (frame i g) = g := by decide

theorem erased (i : Site) (s : Bool) (g h : Graph) (e : face i g = face i h) :
    replace i s g = replace i s h := by simp only [replace,e]

theorem surviving (i : Site) (s : Bool) (g : Graph) :
    face i (replace i s g) = face i g := by
  unfold face replace
  rw [involution]
  rfl

theorem formation : ∀ i s g, holds (parity (face i g)) (replace i s g) := by decide

def run (g : Graph) (steps : List (Site × Bool)) := steps.foldl
  (fun h p => replace p.1 p.2 h) g

theorem persistence (c : Bool) (g : Graph) (h : holds c g) (steps : List (Site × Bool)) :
    holds c (run g steps) := by
  induction steps generalizing g with
  | nil => exact h
  | cons a rest ih =>
    apply ih (replace a.1 a.2 g)
    rw [← h a.1]
    exact formation _ _ _

theorem selected (i : Site) (s : Bool) (g : Graph) (steps : List (Site × Bool)) :
    holds (parity (face i g)) (run g ((i,s)::steps)) :=
  persistence _ _ (formation i s g) steps

theorem uniqueCompletion : ∀ i t u, holds (parity t) (frame i (u,t)) ↔
    u = t ∨ u = tint true t := by decide

def weight (t : Triple) := t.1.toNat + t.2.1.toNat + t.2.2.toNat

theorem forcedRouting (i : Site) (route : Triple → Triple)
    (budget : ∀ t, weight (route t) = weight t)
    (works : ∀ t, holds (parity t) (frame i (route t,t))) : route = id := by
  funext t
  rcases (uniqueCompletion i t _).mp (works t) with e|e
  · exact e
  · have bad : ∀ a, weight (tint true a) ≠ weight a := by decide
    exact (bad t (e ▸ budget t : weight (tint true t) = weight t)).elim

/-- Each local view occurs exactly once for each collective sign. -/
def realise (i : Site) (t : Triple) (c : Bool) :=
  frame i (t,tint (parity t ^^ c) t)

theorem localView : ∀ i t c, star i (realise i t c) = t ∧ holds c (realise i t c) := by
  decide

theorem noLocalReader (i : Site) (read : Triple → Bool) :
    ¬ ∀ c g, holds c g → read (star i g) = c := by
  intro h
  let t : Triple := (false,false,false)
  have a (c : Bool) : read t = c := by
    obtain ⟨e,k⟩ := localView i t c
    rw [← e]
    exact h c _ k
  exact Bool.false_ne_true ((a false).symm.trans (a true))

theorem noPairRepair (restore : Bool → Graph) :
    ¬ ∀ c g, holds c g → holds c (restore g.1.1) := by
  intro h
  let t : Triple := (false,false,false)
  have a (c : Bool) : parity (face 0 (restore false)) = c :=
    h c _ (localView 0 t c).2 0
  exact Bool.false_ne_true ((a false).symm.trans (a true))

def seed : Graph := ((true,false,false),(false,false,false))
theorem orderMatters (s : Bool) (steps : List (Site × Bool)) :
    holds false (run seed ((0,s)::steps)) ∧ holds true (run seed ((2,s)::steps)) :=
  ⟨selected 0 s seed steps,selected 2 s seed steps⟩

theorem determined : ∀ i c g, holds c g → realise i (star i g) c = g := by decide

/-- First recruit zero. Each subsequent recruit chooses the common bit
that gives it the requested edge to zero. This witnesses reachability. -/
def sweep (g : Graph) (t : Triple) : List (Site × Bool) :=
  let a := replace 0 false g
  let s := t.1 ^^ a.2.1
  let b := replace 1 s a
  let u := t.2.1 ^^ b.2.2.1
  let d := replace 2 u b
  let v := t.2.2 ^^ d.2.2.2
  [(0,false),(1,s),(2,u),(3,v)]

theorem allReplaced (g : Graph) (t : Triple) :
    (sweep g t).map Prod.fst = [0,1,2,3] := rfl

theorem freely (g : Graph) (t : Triple) :
    star 0 (run g (sweep g t)) = t := by
  revert g t
  decide

theorem reach (c : Bool) (g h : Graph) (hg : holds c g) (hh : holds c h) :
    run g (sweep g (star 0 h)) = h := by
  rw [← determined 0 c _ (persistence c g hg (sweep g (star 0 h))), freely]
  exact determined 0 c h hh

theorem onlyInvariant {α : Type} (read : Graph → α)
    (stable : ∀ g i s, (∃ c, holds c g) → read (replace i s g) = read g) (g h : Graph)
    (c : Bool) (hg : holds c g) (hh : holds c h) : read g = read h := by
  have eq (x : Graph) (hx : holds c x) (w : List (Site × Bool)) : read (run x w) = read x := by
    induction w generalizing x with
    | nil => rfl
    | cons a rest ih =>
      exact (ih (replace a.1 a.2 x) (persistence c x hx [a])).trans (stable _ _ _ ⟨c,hx⟩)
  have e := eq g hg (sweep g (star 0 h))
  rw [reach c g h hg hh] at e
  exact e.symm

/-- Each survivor sees precisely the two edges other than its opposite. -/
def rebuild (f : Bool → Bool → Bool) (t : Triple) : Triple :=
  (f t.2.1 t.2.2, f t.1 t.2.2, f t.1 t.2.1)
def recruit (i : Site) (g : Graph) :=
  frame i (rebuild (fun a b => a ^^ b) (face i g),face i g)

theorem localRule (i : Site) (g : Graph) :
    recruit i g = replace i (parity (face i g)) g := by
  have e : ∀ t, rebuild (fun a b => a ^^ b) t = tint (parity t) t := by decide
  unfold recruit replace
  rw [e]

def renew (g : Graph) (steps : List Site) :=
  steps.foldl (fun h i => recruit i h) g

theorem selfMaintenance (i : Site) (g : Graph) (steps : List Site) :
    holds (parity (face i g)) (renew g (i::steps)) := by
  have keep (c : Bool) (x : Graph) (hx : holds c x) (w : List Site) :
      holds c (renew x w) := by
    induction w generalizing x with
    | nil => exact hx
    | cons j rest ih =>
      apply ih (recruit j x)
      rw [localRule,← hx j]
      exact formation _ _ _
  apply keep _ (recruit i g) _ steps
  rw [localRule]
  exact formation _ _ _

/-- Even allowing ordered inputs, a common two-input rule has only two
universally successful truth tables. -/
theorem forcedLocal (i : Site) (f : Bool → Bool → Bool)
    (ok : ∀ t, holds (parity t) (frame i (rebuild f t,t))) :
    ∀ a b, f a b = (f false false ^^ a ^^ b) := by
  have p (t : Triple) := (uniqueCompletion i t _).mp (ok t)
  have k : ∀ a b c d : Bool,
      ((b,b,a) = (false,false,true) ∨ (b,b,a) = (true,true,false)) →
      ((a,c,c) = (true,false,false) ∨ (a,c,c) = (false,true,true)) →
      ((d,b,b) = (false,true,true) ∨ (d,b,b) = (true,false,false)) →
      b = (!a) ∧ c = (!a) ∧ d = a := by
        intro a b c d
        cases a <;> cases b <;> cases c <;> cases d <;> simp
  obtain ⟨hb,hc,hd⟩ := k (f false false) (f false true) (f true false) (f true true)
    (p (false,false,true)) (p (true,false,false)) (p (false,true,true))
  intro a b
  cases a <;> cases b <;> simp [hb,hc,hd]
end DeepThought.Turnover
