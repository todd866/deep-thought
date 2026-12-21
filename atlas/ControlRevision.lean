import ControlLearning
namespace DeepThought.ControlRevision
open DeepThought.ControlReplay DeepThought.ControlLearning DeepThought.ControlRecurrence

abbrev Learner := Stream → Nat → Bool
def Same (N : Nat) (x y : Stream) := ∀ j, j < N → x j = y j
def Periodic (h : Stream) := ∃ p : Nat, 0 < p ∧ ∀ j, h j = h (j % p)
def world (p : Policy) (b : Bool) (h : Stream) := run (fun _ => b) p h

-- Any finite use of the record is allowed, even with data-dependent stopping.
def FiniteUse (L : Learner) := ∀ y n, ∃ N, ∀ z, Same N z y → L z n = L y n
def Learns (L : Learner) (p : Policy) := ∀ b h, Periodic h →
  ∃ N, ∀ n, N ≤ n → L (world p b h) n = b

def Shows (L : Learner) (y : Stream) (start : Nat) : List (Bool × Nat) → Prop
  | [] => True
  | (b,w)::rest => ∃ t, start ≤ t ∧ (∀ n, t ≤ n → n ≤ t+w → L y n = b) ∧
      Shows L y (t+w+1) rest

theorem extension (p : Policy) (b : Bool) (y : Stream) (N : Nat) :
    ∃ h, Periodic h ∧ Same N (world p b h) y := by
  let f := recover (fun _ => b) p y
  let h := fun j => f (j % (N+1))
  refine ⟨h,⟨N+1,by omega,fun j => by simp [h]⟩,?_⟩
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj
    have e : (fun i : Fin j => world p b h i.val) = (fun i => y i.val) :=
      funext fun i => ih i.val i.isLt (Nat.lt_trans i.isLt hj)
    have v : h j = f j := by unfold h; rw [Nat.mod_eq_of_lt (by omega)]
    unfold world at *
    rw [run,v,e]
    change ((y j ^^ (b && act p y j)) ^^ (b && act p y j)) = y j
    cases y j <;> cases b <;> cases act p y j <;> decide

private theorem preserve {L : Learner} (fin : FiniteUse L) (y : Stream) (n : Nat) :
    ∃ N, ∀ z, Same N z y → ∀ i, i ≤ n → L z i = L y i := by
  induction n with
  | zero =>
    obtain ⟨N,u⟩ := fin y 0
    exact ⟨N,fun z h i hi => by rw [show i = 0 by omega]; exact u z h⟩
  | succ n ih =>
    obtain ⟨N,u⟩ := ih
    obtain ⟨M,v⟩ := fin y (n+1)
    refine ⟨max N M,fun z h i hi => ?_⟩
    by_cases e : i = n+1
    · rw [e]; exact v z (fun j hj => h j (by omega))
    · exact u z (fun j hj => h j (by omega)) i (by omega)

theorem arbitraryPlateaus {L : Learner} {p : Policy} (fin : FiniteUse L)
    (ok : Learns L p) (truth : Bool) (script : List (Bool × Nat))
    (start N : Nat) (y : Stream) :
    ∃ h, Periodic h ∧ Same N (world p truth h) y ∧ Shows L (world p truth h) start script := by
  induction script generalizing start N y with
  | nil =>
    obtain ⟨h,u,v⟩ := extension p truth y N
    exact ⟨h,u,v,trivial⟩
  | cons item rest ih =>
    obtain ⟨b,w⟩ := item
    obtain ⟨h,ph,e⟩ := extension p b y N
    obtain ⟨T,g⟩ := ok b h ph
    let t := max start T
    obtain ⟨M,keep⟩ := preserve fin (world p b h) (t+w)
    obtain ⟨k,pk,a,c⟩ := ih (t+w+1) (max N M) (world p b h)
    refine ⟨k,pk,fun j hj => (a j (by omega)).trans (e j hj),?_⟩
    rw [Shows]
    refine ⟨t,by unfold t; omega,fun n lo hi => ?_,c⟩
    exact (keep _ (fun j hj => a j (by omega)) n hi).trans (g n (by unfold t at lo; omega))

def observer : Learner := fun y n => estimate n 0 (readBlock y n)

theorem usesFinite : FiniteUse observer := by
  intro y n
  refine ⟨(base n+2)*(base n+2),fun z hz => ?_⟩
  have e : readBlock z n = readBlock y n := by
    funext j
    exact hz (base n*base n+j.val) (by have := j.isLt; omega)
  unfold observer
  rw [e]

theorem converges : Learns observer (fixed squares) := by
  intro b h ph
  obtain ⟨p,hp,u⟩ := ph
  refine ⟨p,fun n hn => ?_⟩
  have rep : Repeats (fun _ => b) h 0 p := by
    intro j hj
    exact ⟨rfl,(u j).trans ((congrArg h hj).trans (u 0).symm)⟩
  apply finiteRecovery _ rep hp hn
  intro j _ _
  unfold world
  rw [run]
  rfl

theorem exampleWorld (script : List (Bool × Nat)) (truth : Bool) :
    ∃ h, Periodic h ∧ Shows observer (world (fixed squares) truth h) 0 script ∧
      ∃ N, ∀ n, N ≤ n → observer (world (fixed squares) truth h) n = truth := by
  obtain ⟨h,ph,_,s⟩ := arbitraryPlateaus usesFinite converges truth script 0 0 (fun _ => false)
  exact ⟨h,ph,s,converges truth h ph⟩
end DeepThought.ControlRevision
