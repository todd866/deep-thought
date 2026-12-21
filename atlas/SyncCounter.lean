import SyncBudget
namespace DeepThought.SyncCounter
open DeepThought.SyncBudget
open scoped Classical
noncomputable section

theorem extend {A B : Type} [Finite B] (f g : A → B)
    (law : ∀ x y, f x = f y ↔ g x = g y) :
    ∃ P : Equiv.Perm B, ∀ x, P (f x) = g x := by
  let src (v : Set.range f) := Classical.choose v.property
  let dst (v : Set.range g) := Classical.choose v.property
  have a (v : Set.range f) : f (src v) = v.val := Classical.choose_spec v.property
  have b (v : Set.range g) : g (dst v) = v.val := Classical.choose_spec v.property
  let e : Set.range f ≃ Set.range g :=
    { toFun := fun v => ⟨g (src v),src v,rfl⟩
      invFun := fun v => ⟨f (dst v),dst v,rfl⟩
      left_inv := by
        intro v
        exact Subtype.ext (((law _ _).mpr (b ⟨g (src v),src v,rfl⟩)).trans (a v))
      right_inv := by
        intro v
        exact Subtype.ext (((law _ _).mp (a ⟨f (dst v),dst v,rfl⟩)).trans (b v)) }
  refine ⟨e.extendSubtype,fun x => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e _ (show f x ∈ Set.range f from ⟨x,rfl⟩)]
  exact (law _ _).mp (a ⟨f x,x,rfl⟩)

variable (w N K : ℕ)
def signal (i : ℕ) := min (N+1-w) (i+1-w)
def raw (j i : ℕ) := if j < w then (if i < w then j-i else min j (i-N)) else i

abbrev Store := Cell w (N+w) K

def state (hw : 0 < w) (j i : ℕ) : Store w N K :=
  if a : j < w+K ∧ i < N+w then
    ⟨⟨j,a.1⟩,⟨raw w N j i,by
      change raw w N j i < span w (N+w) j
      unfold raw span
      split_ifs <;> omega⟩⟩
  else ⟨⟨0,by omega⟩,⟨0,by change 0 < span w (N+w) 0; unfold span; split <;> omega⟩⟩

variable (hw : 0 < w) (h : w < N)
include hw h in
theorem countStep (j i : ℕ) (t : j+1 < w) (hi : i < N+w) :
    raw w N (j+1) (succ (N+w) i) = raw w N j i + (if N ≤ i then 1 else 0) := by
  unfold raw succ
  split_ifs <;> omega

include hw h in
theorem localLaw (j i k : ℕ) (hi : i < N+w) (hk : k < N+w)
    (s : signal w N i = signal w N k) :
    raw w N j i = raw w N j k ↔
    raw w N (j+1) (succ (N+w) i) = raw w N (j+1) (succ (N+w) k) := by
  unfold signal at s
  by_cases t : j+1 < w
  · rw [countStep w N hw h j i t hi,countStep w N hw h j k t hk]
    split_ifs <;> omega
  have cls : (i < w ∧ k < w) ∨ (N ≤ i ∧ N ≤ k) ∨ i = k := by omega
  have inj : succ (N+w) i = succ (N+w) k ↔ i = k := by
    have recov (p : ℕ) (u : p < N+w) :
        (if succ (N+w) p = 0 then N+w-1 else succ (N+w) p-1) = p := by
      unfold succ
      by_cases a : p+1 < N+w
      · simp [a]
      · rw [ite_eq_right a,ite_eq_left rfl]
        omega
    constructor
    · intro eq
      have a := recov i hi
      rw [eq,recov k hk] at a
      exact a.symm
    · intro eq; rw [eq]
  unfold raw
  rw [ite_eq_right t,ite_eq_right t,inj]
  rcases cls with a|a|a
  · split_ifs <;> omega
  · split_ifs <;> omega
  · simp [a]

theorem equal (a b i k : ℕ) (ha : a < w+K) (hb : b < w+K) (hi : i < N+w) (hk' : k < N+w) :
    state w N K hw a i = state w N K hw b k ↔ a = b ∧ raw w N a i = raw w N b k := by
  simp only [state,dite_eq_left (And.intro ha hi),dite_eq_left (And.intro hb hk')]
  constructor
  · intro eq
    exact ⟨congrArg (fun x : Store w N K => x.1.val) eq,
      congrArg (fun x : Store w N K => x.2.val) eq⟩
  · rintro ⟨rfl,e⟩
    congr 1
    exact Fin.ext e

include hw h in
theorem steps (v : ℕ) : ∃ P : Equiv.Perm (Store w N K),
    ∀ j i, j+1 < w+K → i < N+w → signal w N i = v →
    P (state w N K hw j i) = state w N K hw (j+1) (succ (N+w) i) := by
  let A := {p : ℕ × ℕ // p.1+1 < w+K ∧ p.2 < N+w ∧ signal w N p.2 = v}
  let f (p : A) := state w N K hw p.val.1 p.val.2
  let g (p : A) := state w N K hw (p.val.1+1) (succ (N+w) p.val.2)
  have law (x y : A) : f x = f y ↔ g x = g y := by
    rcases x with ⟨⟨a,i⟩,ha,hi,u⟩
    rcases y with ⟨⟨b,k⟩,hb,hk',z⟩
    simp only [f,g] at *
    rw [equal w N K hw a b i k (by omega) (by omega) hi hk',
      equal w N K hw _ _ _ _ ha hb (by unfold succ;split <;> omega) (by unfold succ;split <;> omega)]
    by_cases e : a = b
    · subst b
      simp [localLaw w N hw h a i k hi hk' (u.trans z.symm)]
    · simp [e]
  obtain ⟨P,p⟩ := extend f g law
  exact ⟨P,fun j i a b c => p ⟨(j,i),a,b,c⟩⟩

include hw h in
theorem achieve (hk : 0 < K) :
    ∃ R : Reader (Store w N K) w (N+w) K (signal w N),
      ∀ i < N+w, R.mem 0 i = R.mem 0 0 := by
  choose P hp using steps w N K hw h
  let output (x : Store w N K) : Option ℕ :=
    if x.1.val < w then none else some x.2.val
  have report (j i : ℕ) (a : j < w+K) (b : i < N+w) :
      output (state w N K hw j i) = if j < w then none else some i := by
    simp only [output,state,dite_eq_left (And.intro a b),raw]
    split_ifs <;> rfl
  refine ⟨⟨state w N K hw,P,output,fun j i a b => hp _ j i a b rfl,report⟩,?_⟩
  intro i hi
  apply (equal w N K hw 0 0 i 0 (by omega) (by omega) hi (by omega)).mpr
  simp [raw,hw]

include hw h in
theorem minimum (hk : 0 < K) {M : Type} [Fintype M]
    (R : Reader M w (N+w) K (signal w N)) :
    Fintype.card (Store w N K) ≤ Fintype.card M := by
  rw [cardinal]
  apply lower R hw (by omega) hk
  intro i hi
  unfold signal
  omega
end
end DeepThought.SyncCounter
