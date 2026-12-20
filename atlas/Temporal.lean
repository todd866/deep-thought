import Selector
namespace DeepThought.Temporal
open DeepThought.Selector
noncomputable section

abbrev State (n : ℕ) := Fin n → Fin 3
abbrev Input (n : ℕ) := Fin n → Cell
abbrev Output (n : ℕ) := Fin n → Tag
abbrev Law (n : ℕ) := State n → Output n → State n

def Tape (X : Type) : ℕ → Type
  | 0 => Unit
  | t+1 => X × Tape X t

instance tapeFinite (X : Type) [Fintype X] (t : ℕ) : Fintype (Tape X t) := by
  induction t with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ t ih => exact inferInstanceAs (Fintype (X × Tape X t))

variable {n : ℕ}
def observe (u : Input n) : Output n := fun i => base (u i)

def run (F : Law n) : (t : ℕ) → State n → Tape (Input n) t → Tape (Output n) t
  | 0, _, _ => ()
  | t+1, s, (x,xs) =>
    let y := batch s x
    (y,run F t (F s y) xs)

def liftPerm {X Y : Type} (p : Equiv.Perm X) (q : X → Equiv.Perm Y) :
    Equiv.Perm (X × Y) where
  toFun a := (p a.1, q (p a.1) a.2)
  invFun b := (p.symm b.1, (q b.1).symm b.2)
  left_inv := by intro a; simp
  right_inv := by intro b; simp

/-- Invert the reindexing of each next input using the already known prefix. -/
def reindex (F : Law n) : (t : ℕ) → State n → Equiv.Perm (Tape (Input n) t)
  | 0, _ => Equiv.refl _
  | t+1, s => liftPerm (shuffle s) (fun u => reindex F t (F s (observe u)))

def visible : (t : ℕ) → Tape (Input n) t → Tape (Output n) t
  | 0, _ => ()
  | t+1, (x,xs) => (observe x,visible t xs)

theorem factor (F : Law n) (t : ℕ) (s : State n) (xs : Tape (Input n) t) :
    run F t s xs = visible t (reindex F t s xs) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    change Input n × Tape (Input n) t at xs
    obtain ⟨x,xs⟩ := xs
    rw [run]
    exact congrArg (fun ys => (batch s x,ys)) (ih (F s (batch s x)) xs)

theorem statistics (F G : Law n) (t : ℕ) (s u : State n)
    (f : Tape (Output n) t → ℕ) :
    ∑ xs, f (run F t s xs) = ∑ xs, f (run G t u xs) := by
  simp only [factor]
  let g := fun xs => f (visible t xs)
  exact (Equiv.sum_comp (reindex F t s) g).trans (Equiv.sum_comp (reindex G t u) g).symm

theorem sameRecords (F G : Law n) (t : ℕ) (s u : State n)
    [DecidableEq (Tape (Output n) t)] (y : Tape (Output n) t) :
    (Finset.univ.filter (fun xs => run F t s xs = y)).card =
    (Finset.univ.filter (fun xs => run G t u xs = y)).card := by
  simpa [Finset.sum_boole] using statistics F G t s u (fun w => if w = y then 1 else 0)

def rep : Tag → Cell := ![(0,0),(1,1),(1,3),(2,0),(3,2),(3,4),(0,1),(0,3)]
theorem rightInverse (i : Tag) : base (rep i) = i := by revert i; decide

def force (s : State n) (y : Output n) : Input n := (shuffle s).symm (fun i => rep (y i))

theorem forced (s : State n) (y : Output n) : batch s (force s y) = y := by
  change observe (shuffle s ((shuffle s).symm _)) = y
  rw [Equiv.apply_symm_apply]
  exact funext (fun i => rightInverse (y i))

/-- Keep the transformed cell, which contains more than the public tag. -/
def full (F : Law n) (p : State n × Input n) : State n × Input n :=
  (F p.1 (batch p.1 p.2),shuffle p.1 p.2)

theorem reversible (F : Law n) :
    Function.Bijective (full F) ↔ ∀ y, Function.Injective (fun s => F s y) := by
  rw [Fintype.bijective_iff_injective_and_card]
  simp only [eq_self,and_true]
  constructor
  · intro h y s u eq
    have p : full F (s,force s y) = full F (u,force u y) := by
      simp only [full,forced]
      simp only [force,Equiv.apply_symm_apply]
      exact Prod.ext eq rfl
    exact congrArg Prod.fst (h p)
  · rintro h ⟨s,x⟩ ⟨u,z⟩ eq
    have same : shuffle s x = shuffle u z := congrArg Prod.snd eq
    have a : F s (observe (shuffle s x)) = F u (observe (shuffle u z)) := congrArg Prod.fst eq
    rw [same] at a
    have e := h _ a
    subst u
    exact Prod.ext rfl ((shuffle s).injective same)

def erase : Law n := fun _ _ _ => 0
def retain : Law n := fun s _ => s

theorem retained : Function.Bijective (full (retain (n := n))) :=
  (reversible _).mpr (fun _ => Function.injective_id)

theorem lost (u : Input n) :
    Fintype.card {p : State n × Input n // full erase p = (fun _ => 0,u)} = 3^n := by
  let e : State n ≃ {p : State n × Input n // full erase p = (fun _ => 0,u)} :=
    { toFun := fun s => ⟨(s,(shuffle s).symm u),by exact Prod.ext rfl ((shuffle s).apply_symm_apply u)⟩
      invFun := fun p => p.val.1
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨s,x⟩,h⟩
        have a : shuffle s x = u := congrArg Prod.snd h
        apply Subtype.ext
        exact Prod.ext rfl ((shuffle s).symm_apply_eq.mpr a.symm) }
  rw [Fintype.card_congr e.symm]
  simp [State]

def experiment (s : State n) (y : Output n) : Tape (Input n) 2 :=
  (force s y,fun _ => probe,())

theorem twoSteps (F : Law n) (s : State n) (y : Output n) :
    run F 2 s (experiment s y) =
      (y,batch (F s y) (fun _ => probe),()) := by
  simp only [experiment,run,forced]
  rfl

theorem distinguish (F G : Law n) (s : State n) (y : Output n) :
    run F 2 s (experiment s y) = run G 2 s (experiment s y) ↔ F s y = G s y := by
  rw [twoSteps,twoSteps]
  constructor
  · intro h
    exact identifiable n (congrArg (fun p : Output n × Output n × Unit => p.2.1) h)
  · intro h
    exact congrArg (fun u => (y,batch u (fun _ => probe),())) h

theorem oneStep (F G : Law n) (s : State n) (x : Tape (Input n) 1) :
    run F 1 s x = run G 1 s x := by
  change Input n × Tape (Input n) 0 at x
  obtain ⟨x,xs⟩ := x
  rfl

theorem lawTest (F G : Law n) :
    F = G ↔ ∀ s y, run F 2 s (experiment s y) = run G 2 s (experiment s y) := by
  constructor
  · rintro rfl s y; rfl
  · intro h
    exact funext (fun s => funext (fun y => (distinguish F G s y).mp (h s y)))

end
end DeepThought.Temporal
