import OrbitMachine
import OneClick

/-! A concrete one-use input on the autonomous permutation machine.
Its sole sensor is the currently displayed register value. -/
namespace DeepThought.OrbitClick
open DeepThought.OrbitMachine Function
open scoped Classical
noncomputable section

variable {K Q : Type} [Fintype K] {inc : K → K}

abbrev Tests (K : Type) [Fintype K] := Pointed K × (ℕ → Pointed K)

def describe (inc : K → K) (u : Equiv.Perm K × K) : Tests K :=
  (index u.1 u.2,fun n => index u.1 (inc (u.1^[n] u.2)))

def Profiles (inc : K → K) := Set.range (describe inc)

instance finiteProfiles (inc : K → K) : Fintype (Profiles inc) :=
  (Set.finite_range (describe inc)).fintype

def model (inc : K → K) (p : Equiv.Perm K) (x : K) : Profiles inc :=
  ⟨describe inc (p,x),⟨(p,x),rfl⟩⟩

theorem represented (s : Profiles inc) : ∃ p x, s = model inc p x := by
  obtain ⟨u,h⟩ := s.property
  exact ⟨u.1,u.2,Subtype.ext h.symm⟩

theorem index_next (p : Equiv.Perm K) (x : K) :
    shift (index p x) = index p (p x) := by
  apply unique
  funext n
  rw [shifts,index_spec,index_spec,iterate_succ_apply]

def next (s : Profiles inc) : Profiles inc :=
  ⟨(shift s.val.1,fun n => s.val.2 (n+1)),by
    obtain ⟨p,x,rfl⟩ := represented s
    refine ⟨(p,p x),?_⟩
    simp [model,describe,index_next,iterate_succ_apply]⟩

theorem next_model (inc : K → K) (p : Equiv.Perm K) (x : K) :
    next (model inc p x) = model inc p (p x) := by
  apply Subtype.ext
  simp [next,model,describe,index_next,iterate_succ_apply]

theorem cycles (inc : K → K) : Bijective (next (inc:=inc)) := by
  apply Finite.surjective_iff_bijective.mp
  intro s
  obtain ⟨p,x,rfl⟩ := represented s
  exact ⟨model inc p (p.symm x),by rw [next_model,p.apply_symm_apply]⟩

theorem pending (s : Profiles inc) (n j : ℕ) :
    (next^[n] s).val.2 j = s.val.2 (j+n) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply,ih]
    simp [next,Nat.add_assoc]

def task (inc : K → K) : OneClick.Task (Profiles inc) (Pointed K) where
  next := Equiv.ofBijective next (cycles inc)
  rotate := Equiv.ofBijective shift (Finite.injective_iff_bijective.mp shift_injective)
  base s := s.val.1
  hit s := s.val.2 0
  follows _ := rfl
  onto := by
    intro c
    refine ⟨model inc (extend c) (future c 0),?_⟩
    apply unique
    funext n
    change future (index (extend c) (future c 0)) n = _
    rw [index_spec,follows]
  distinct := by
    intro s t e hs
    apply Subtype.ext
    refine Prod.ext e ?_
    funext n
    have h : (next^[n] s).val.2 0 = (next^[n] t).val.2 0 := hs n
    simpa [pending] using h

theorem along (inc : K → K) (p : Equiv.Perm K) (x : K) (n : ℕ) :
    (task inc).next^[n] (model inc p x) = model inc p (p^[n] x) := by
  change next^[n] (model inc p x) = _
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',ih,next_model,iterate_succ_apply']

-- No requirement after two clicks, no requirement for a program readout.
structure Box (K Q : Type) where
  start : Equiv.Perm K → K → Q
  lap : Q → Q
  click : Q → Q
  read : Q → K

structure Correct (inc : K → K) (D : Box K Q) : Prop where
  raw : ∀ p x n, D.read (D.lap^[n] (D.start p x)) = p^[n] x
  probed : ∀ p x n j, D.read (D.lap^[j] (D.click (D.lap^[n] (D.start p x)))) =
    p^[j] (inc (p^[n] x))

variable {D : Box K Q}

def display (M : OneClick.Machine (Profiles inc) (Pointed K) Q) : Box K Q where
  start p x := M.load (model inc p x)
  lap := M.tick
  click := M.click
  read q := future (M.view q) 0

theorem displays {M : OneClick.Machine (Profiles inc) (Pointed K) Q}
    (h : OneClick.Works (task inc) M) : Correct inc (display M) := by
  constructor
  · intro p x n
    simp only [display,h.passive,along]
    exact index_spec p (p^[n] x) 0
  · intro p x n j
    simp only [display,h.active,along]
    change future (shift^[j] (index p (inc (p^[n] x)))) 0 = _
    rw [run_cycle,zero_add,index_spec]


-- Recover the abstract view by considering a state's future readings
-- with no further input. Illegal states may be labelled arbitrarily.
section Recognition
variable [Nonempty K]

theorem recognizes (h : Correct inc D) :
    ∃ M : OneClick.Machine (Profiles inc) (Pointed K) Q,
      OneClick.Works (task inc) M ∧ M.tick = D.lap ∧ M.click = D.click := by
  let : Nonempty (Pointed K) := ⟨index 1 (Classical.arbitrary K)⟩
  let read := fun q : Q => invFun (future (K:=K)) (fun j => D.read (D.lap^[j] q))
  have infer (q : Q) (c : Pointed K) (eq : ∀ j, D.read (D.lap^[j] q) = future c j) :
      read q = c := by
    unfold read
    rw [show (fun j => D.read (D.lap^[j] q)) = future c from funext eq]
    exact leftInverse_invFun unique c
  choose p x hx using fun s : Profiles inc => represented s
  refine ⟨⟨fun s => D.start (p s) (x s),D.lap,D.click,read⟩,⟨?_,?_⟩,rfl,rfl⟩
  · intro s n
    change read (D.lap^[n] (D.start (p s) (x s))) = _
    apply infer
    intro j
    conv_rhs => rw [hx s,along]
    change _ = future (index (p s) ((p s)^[n] (x s))) j
    rw [← iterate_add_apply,h.raw,index_spec,iterate_add_apply]
  · intro s n j
    change read (D.lap^[j] (D.click (D.lap^[n] (D.start (p s) (x s))))) = _
    apply infer
    intro r
    conv_rhs => rw [hx s,along]
    change _ = future (shift^[j] (index (p s) (inc ((p s)^[n] (x s))))) r
    rw [← iterate_add_apply,h.probed,run_cycle,index_spec]

theorem merging_min [Fintype Q] (h : Correct inc D) :
    Fintype.card (Profiles inc) ≤ Fintype.card Q := by
  obtain ⟨M,w,_,_⟩ := recognizes h
  exact OneClick.passive_bound w

theorem reversible_min [Fintype Q] (h : Correct inc D)
    (lap : Injective D.lap) (click : Injective D.click) :
    OneClick.cost (task inc) ≤ Fintype.card Q := by
  obtain ⟨M,w,u,v⟩ := recognizes h
  exact OneClick.lower w (u.symm ▸ lap) (v.symm ▸ click)

end Recognition

theorem merging_attained (inc : K → K) :
    ∃ D : Box K (Profiles inc), Correct inc D ∧ Bijective D.lap := by
  obtain ⟨M,w,b⟩ := OneClick.cheap (task inc)
  exact ⟨_,displays w,b⟩

theorem reversible_attained (inc : K → K) :
    ∃ D : Box K (OneClick.Store (task inc)), Correct inc D ∧
      Bijective D.lap ∧ Bijective D.click ∧
      Fintype.card (OneClick.Store (task inc)) = OneClick.cost (task inc) := by
  obtain ⟨M,w,a,b,c⟩ := OneClick.sharp (task inc)
  exact ⟨_,displays w,a,b,c⟩

end
end DeepThought.OrbitClick
