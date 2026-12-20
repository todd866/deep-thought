import Turnover
namespace DeepThought.FiveRepair
open DeepThought.Turnover
abbrev V := Fin 5
abbrev Links (α : Type) := α → α → Bool
/-- Only off-diagonal entries are links. -/
def code {α : Type} (c : Bool) (x : α → Bool) : Links α :=
  fun i j => c ^^ x i ^^ x j

def organised {α : Type} (c : Bool) (g : Links α) :=
  ∃ x, ∀ i j, i ≠ j → g i j = code c x i j

def hit (u v i j : V) : Bool := decide ((u = i ∧ v = j) ∨ (u = j ∧ v = i))
def damage (g : Links V) (u v : V) : Links V := fun i j => g i j ^^ hit u v i j
def maj (a b d : Bool) := (a && b) || (b && d) || (d && a)
def via (g : Links V) (i j a b : V) := g i a ^^ g a b ^^ g b j

def vote (g : Links V) := maj (via g 0 1 2 3) (via g 0 1 3 4) (via g 0 1 4 2)

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem path (c a b d e : Bool) :
    ((c ^^ a ^^ b) ^^ (c ^^ b ^^ d) ^^ (c ^^ d ^^ e)) = (c ^^ a ^^ e) := by
  revert c a b d e
  decide

theorem oneBad : ∀ u v : V, ∀ a : Bool,
    maj (a ^^ via (hit u v) 0 1 2 3) (a ^^ via (hit u v) 0 1 3 4)
      (a ^^ via (hit u v) 0 1 4 2) = a := by decide

theorem routed (g : Links V) (c : Bool) (x : V → Bool)
    (ok : ∀ i j, i ≠ j → g i j = code c x i j)
    (u v : V) (p : Equiv.Perm V) :
    vote (fun i j => damage g u v (p i) (p j)) = code c x (p 0) (p 1) := by
  have h (i j : V) (ne : i ≠ j) :
      damage g u v (p i) (p j) =
        (code c x (p i) (p j) ^^ hit (p.symm u) (p.symm v) i j) := by
    simp only [damage,ok _ _ (p.injective.ne ne),hit,Equiv.symm_apply_eq]
  have rearrange : ∀ a b d e f k : Bool,
      ((a ^^ e) ^^ (b ^^ f) ^^ (d ^^ k)) = ((a ^^ b ^^ d) ^^ (e ^^ f ^^ k)) := by decide
  have leg (i j : V) (a : 0 ≠ i) (b : i ≠ j) (d : j ≠ 1) :
      via (fun m n => damage g u v (p m) (p n)) 0 1 i j =
        (code c x (p 0) (p 1) ^^ via (hit (p.symm u) (p.symm v)) 0 1 i j) := by
    simp only [via]
    rw [h _ _ a,h _ _ b,h _ _ d,rearrange]
    simp only [code,path]
  unfold vote
  rw [leg 2 3 (by decide) (by decide) (by decide),
      leg 3 4 (by decide) (by decide) (by decide),
      leg 4 2 (by decide) (by decide) (by decide),oneBad]

def order (i j : V) : Equiv.Perm V :=
  let a := Equiv.swap (0:V) i
  (Equiv.swap (1:V) (a.symm j)).trans a

theorem ends : ∀ i j, i ≠ j → order i j 0 = i ∧ order i j 1 = j := by decide

def repair (g : Links V) : Links V := fun i j =>
  vote (fun a b => g (order i j a) (order i j b))

theorem corrected (g : Links V) (c : Bool) (x : V → Bool)
    (ok : ∀ i j, i ≠ j → g i j = code c x i j)
    (u v i j : V) (ne : i ≠ j) : repair (damage g u v) i j = code c x i j := by
  unfold repair
  rw [routed g c x ok u v (order i j),(ends i j ne).1,(ends i j ne).2]

def attach (g : Links V) (i : V) :=
  g i (i+1) ^^ g i (i+2) ^^ g i (i+3) ^^ g i (i+4)
def total (x : V → Bool) := x 0 ^^ x 1 ^^ x 2 ^^ x 3 ^^ x 4

theorem link (g : Links V) (c : Bool) (x : V → Bool)
    (ok : ∀ i j, i ≠ j → g i j = code c x i j) (i : V) :
    attach g i = (total x ^^ x i) := by
  have d : ∀ t : V, t ≠ t+1 ∧ t ≠ t+2 ∧ t ≠ t+3 ∧ t ≠ t+4 := by decide
  obtain ⟨a,b,e,f⟩ := d i
  unfold attach
  rw [ok _ _ a,ok _ _ b,ok _ _ e,ok _ _ f]
  have k : ∀ (j : V) (p q r s t z : Bool),
      let y : V → Bool := ![p,q,r,s,t]
      attach (code z y) j = (total y ^^ y j) := by decide
  have eq : x = ![x 0,x 1,x 2,x 3,x 4] := by funext j; fin_cases j <;> rfl
  rw [eq]
  exact k i _ _ _ _ _ c

def rebuildSix (g : Links V) : Links (Option V)
  | some i, some j => g i j
  | some i, none => attach g i
  | none, some i => attach g i
  | none, none => false

theorem restore (g : Links V) (c : Bool) (hg : organised c g) (u v : V) :
    organised c (rebuildSix (repair (damage g u v))) := by
  obtain ⟨x,hx⟩ := hg
  have ok := corrected g c x hx u v
  have k : ∀ a b d : Bool, (b ^^ d) = (a ^^ d ^^ (a ^^ b)) ∧
      (b ^^ d) = (a ^^ (a ^^ b) ^^ d) := by decide
  refine ⟨fun i => Option.elim i (c ^^ total x) x, ?_⟩
  intro i j ne
  cases i with
  | none =>
    cases j with
    | none => contradiction
    | some j => exact (link _ _ _ ok j).trans (k c (total x) (x j)).2
  | some i =>
    cases j with
    | none => exact (link _ _ _ ok i).trans (k c (total x) (x i)).1
    | some j => exact ok i j (fun e => ne (congrArg some e))

abbrev Six := Fin 6
abbrev Event := (Option V ≃ Six) × V × V
def renew (g : Links Six) (e : Event) : Links Six :=
  let s := fun i j => g (e.1 (some i)) (e.1 (some j))
  let h := rebuildSix (repair (damage s e.2.1 e.2.2))
  fun i j => h (e.1.symm i) (e.1.symm j)

theorem forever (c : Bool) (g : Links Six) (hg : organised c g) (l : List Event) :
    organised c (l.foldl renew g) := by
  induction l generalizing g with
  | nil => exact hg
  | cons e l ih =>
    apply ih
    obtain ⟨x,hx⟩ := hg
    let s := fun i j => g (e.1 (some i)) (e.1 (some j))
    have good : organised c s := by
      refine ⟨fun i => x (e.1 (some i)), ?_⟩
      intro i j ne
      exact hx _ _ (e.1.injective.ne (fun a => ne (Option.some.inj a)))
    obtain ⟨y,hy⟩ := restore s c good e.2.1 e.2.2
    exact ⟨fun i => y (e.1.symm i),fun i j ne => hy _ _ (e.1.symm.injective.ne ne)⟩

theorem triangle {α : Type} (c : Bool) (g : Links α) (hg : organised c g)
    (i j k : α) (a : i ≠ j) (b : j ≠ k) (d : k ≠ i) :
    (g i j ^^ g j k ^^ g k i) = c := by
  obtain ⟨x,hx⟩ := hg
  rw [hx i j a,hx j k b,hx k i d]
  have t : ∀ p q r s : Bool,
    ((p ^^ q ^^ r) ^^ (p ^^ r ^^ s) ^^ (p ^^ s ^^ q)) = p := by decide
  exact t c (x i) (x j) (x k)

/-- Four survivors after a loss in a five-member group. Diagonal entries
are blank in both cases and cannot leak the target. -/
def seen (c : Bool) (x : V → Bool) (u v : Site) : Links Site := fun i j =>
  if i = j then false else
    code c x i.castSucc j.castSucc ^^ decide ((u = i ∧ v = j) ∨ (u = j ∧ v = i))

theorem ambiguous : ∀ i j, seen false (fun _ => false) 0 1 i j =
    seen true ![false,false,true,true,false] 2 3 i j := by decide

theorem impossible (read : Links Site → Bool) :
    ¬ ∀ c x u v, u ≠ v → read (seen c x u v) = c := by
  intro h
  have e := h false (fun _ => false) 0 1 (by decide)
  rw [show seen false (fun _ => false) 0 1 =
      seen true ![false,false,true,true,false] 2 3 from
        funext fun i => funext (ambiguous i), h _ _ _ _ (by decide)] at e
  contradiction
end DeepThought.FiveRepair
