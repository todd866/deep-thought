import FoldMemory
namespace DeepThought.FoldOrder
open DeepThought.FoldMemory
noncomputable section
variable {N : ℕ} {b : ZMod N} {X : Type*}

def Full (f : X → X) := ∀ x y, ∃ i : ℕ, f^[i] x = y
def Fits (b : ZMod N) (f : ZMod N → ZMod N) :=
  ∀ x, snap b (f x) = snap b (x+1)

variable [NeZero N]

theorem trap {f : ZMod N → ZMod N} (ok : Fits b f) (x : ZMod N)
    (turn : f x ≠ x+1) : ∀ i : ℕ, f^[i] (f x) ≠ x+1 := by
  let y := f x
  let d := (x-y).val
  have endpt : y+d = x := by simp [d]
  have rev : y = b-(x+1) := (same_snap.mp (ok x)).resolve_left turn
  have inside (i : ℕ) : ∃ t : ℕ, t ≤ d ∧ f^[i] y = y+t := by
    induction i with
    | zero => exact ⟨0,Nat.zero_le _,by simp⟩
    | succ i ih =>
      obtain ⟨t,le,h⟩ := ih
      rw [Function.iterate_succ_apply',h]
      rcases le.eq_or_lt with e|lt
      · subst t
        exact ⟨0,Nat.zero_le _,by rw [endpt,Nat.cast_zero,add_zero]⟩
      rcases same_snap.mp (ok (y+t)) with a|a
      · exact ⟨t+1,lt,by rw [a,Nat.cast_succ,add_assoc]⟩
      · refine ⟨d-t,by omega,?_⟩
        rw [a,Nat.cast_sub le]
        linear_combination -rev - endpt
  intro i eq
  obtain ⟨t,le,h⟩ := inside i
  change f^[i] y = _ at eq
  have diff : (t : ZMod N) = ((d+1 : ℕ) : ZMod N) := by
    rw [Nat.cast_succ]
    linear_combination eq - h - endpt
  have bound : d < N := (x-y).val_lt
  by_cases last : d+1 = N
  · rw [last,ZMod.natCast_self] at diff
    apply turn
    change y = x+1
    rw [diff,add_zero] at h
    exact h.symm.trans eq
  · have v := congrArg ZMod.val diff
    rw [ZMod.val_natCast_of_lt (by omega : t < N),
      ZMod.val_natCast_of_lt (by omega : d+1 < N)] at v
    omega

theorem unique_step {f : ZMod N → ZMod N} (ok : Fits b f) (all : Full f) (x : ZMod N) :
    f x = x+1 := by
  by_contra turn
  obtain ⟨i,h⟩ := all (f x) (x+1)
  exact trap ok x turn i h

theorem traversal : Full (fun x : ZMod N => x+1) := by
  intro x y
  have go (i : ℕ) : (fun t : ZMod N => t+1)^[i] x = x+i := by
    induction i with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply',ih,Nat.cast_succ,add_assoc]
  exact ⟨(y-x).val,by rw [go,ZMod.natCast_zmod_val]; ring⟩

abbrev Pair (N : ℕ) := Set (ZMod N) × Set (ZMod N)
def edge (b x : ZMod N) : Pair N := (snap b x,snap b (x+1))
def Arc (b : ZMod N) := {p : Pair N // ∃ x, p = edge b x ∨ p = (edge b x).swap}
def arc (b x : ZMod N) : Arc b := ⟨edge b x,x,Or.inl rfl⟩
def Overlap (F : Arc b → Arc b) := ∀ p, (F p).val.1 = p.val.2

omit [NeZero N] in
theorem reverse_arc (b x : ZMod N) : edge b (b-(x+1)) = (edge b x).swap := by
  apply Prod.ext
  · exact same_snap.mpr (Or.inr rfl)
  · exact same_snap.mpr (Or.inr (by ring))

omit [NeZero N] in
theorem enumerates (nz : (2 : ZMod N) ≠ 0) : Function.Bijective (arc b) := by
  constructor
  · intro x y h
    exact two_frames (b := b) nz (congrArg Subtype.val h)
  · rintro ⟨p,x,h|h⟩
    · exact ⟨x,Subtype.ext h.symm⟩
    · exact ⟨b-(x+1),Subtype.ext ((reverse_arc b x).trans h.symm)⟩

variable (nz : (2 : ZMod N) ≠ 0)
omit [NeZero N] in
def index (b : ZMod N) (h : (2 : ZMod N) ≠ 0) : ZMod N ≃ Arc b :=
  Equiv.ofBijective (arc b) (enumerates h)

def route (b : ZMod N) (h : (2 : ZMod N) ≠ 0) (p : Arc b) :=
  arc b ((index b h).symm p + 1)

include nz
omit [NeZero N] in
theorem next_arc (x : ZMod N) : route b nz (arc b x) = arc b (x+1) := by
  change arc b ((index b nz).symm (index b nz x)+1) = _
  rw [Equiv.symm_apply_apply]

omit [NeZero N] in
theorem fit : Overlap (route b nz) := by
  intro p
  obtain ⟨x,rfl⟩ := (enumerates nz).2 p
  rw [next_arc]
  rfl

omit [NeZero N] in
omit nz in
theorem trace (f : ZMod N → ZMod N) (F : Arc b → Arc b)
    (e : ∀ x, F (arc b x) = arc b (f x)) (x : ZMod N) (i : ℕ) :
    F^[i] (arc b x) = arc b (f^[i] x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,e,Function.iterate_succ_apply' f]

theorem reaches : Full (route b nz) := by
  intro p q
  obtain ⟨x,rfl⟩ := (enumerates nz).2 p
  obtain ⟨y,rfl⟩ := (enumerates nz).2 q
  obtain ⟨i,e⟩ := traversal x y
  exact ⟨i,(trace _ _ (next_arc nz) x i).trans (congrArg (arc b) e)⟩

theorem forced (F : Arc b → Arc b) (ok : Overlap F) (all : Full F) :
    F = route b nz := by
  let f := fun x => (index b nz).symm (F (arc b x))
  have e (x) : F (arc b x) = arc b (f x) := ((index b nz).apply_symm_apply _).symm
  have good : Fits b f := by
    intro x
    have a := ok (arc b x)
    rw [e] at a
    exact a
  have cover : Full f := by
    intro x y
    obtain ⟨i,h⟩ := all (arc b x) (arc b y)
    rw [trace f F e] at h
    exact ⟨i,(enumerates nz).1 h⟩
  funext p
  obtain ⟨x,rfl⟩ := (enumerates nz).2 p
  rw [e,unique_step good cover,next_arc]

theorem unique_route (b : ZMod N) : ∃! F : Arc b → Arc b, Overlap F ∧ Full F :=
  ⟨route b nz,⟨fit nz,reaches nz⟩,fun F h => forced nz F h.1 h.2⟩

omit nz [NeZero N] in
def reverse (p : Arc b) : Arc b :=
  ⟨p.val.swap,by
    obtain ⟨x,e|e⟩ := p.property
    · exact ⟨x,Or.inr (congrArg Prod.swap e)⟩
    · exact ⟨x,Or.inl (by rw [e,Prod.swap_swap])⟩⟩

omit nz [NeZero N] in
theorem reflect (x : ZMod N) : reverse (arc b x) = arc b (b-(x+1)) :=
  Subtype.ext (reverse_arc b x).symm

omit [NeZero N] in
theorem reversible (p : Arc b) : route b nz (reverse (route b nz p)) = reverse p := by
  obtain ⟨x,rfl⟩ := (enumerates nz).2 p
  rw [next_arc,reflect,next_arc,reflect,show b-(x+1+1)+1 = b-(x+1) by ring]

omit [NeZero N] in
theorem inverse (p : Arc b) : reverse (route b nz (reverse (route b nz p))) = p := by
  rw [reversible]
  exact Subtype.ext (Prod.swap_swap _)

variable [Fintype X]

/-- Each hidden state labels an allowed pair of successive outputs. -/
theorem capacity (a : X → Arc b) (on : Function.Surjective a) :
    N ≤ Fintype.card X := by
  have h := Fintype.card_le_of_surjective ((index b nz).symm ∘ a)
    ((index b nz).symm.surjective.comp on)
  rwa [ZMod.card] at h

theorem minimal_order (a : X → Arc b) (on : Function.Surjective a)
    (size : Fintype.card X = N) (f : X → X) (all : Full f)
    (ok : ∀ x, (a (f x)).val.1 = (a x).val.2) :
    Function.Bijective a ∧ ∀ x, a (f x) = route b nz (a x) := by
  let _ : Fintype (Arc b) := Fintype.ofEquiv (ZMod N) (index b nz)
  have card : Fintype.card X = Fintype.card (Arc b) := by
    rw [size,← Fintype.card_congr (index b nz),ZMod.card]
  have bij := (Fintype.bijective_iff_surjective_and_card a).mpr ⟨on,card⟩
  let e := Equiv.ofBijective a bij
  let F := fun p => a (f (e.symm p))
  have step (x : X) : F (a x) = a (f x) := by
    change a (f (e.symm (e x))) = _
    rw [Equiv.symm_apply_apply]
  have links : Overlap F := by
    intro p
    obtain ⟨x,rfl⟩ := on p
    rw [step]
    exact ok x
  have full : Full F := by
    intro p q
    obtain ⟨x,rfl⟩ := on p
    obtain ⟨y,rfl⟩ := on q
    obtain ⟨i,rfl⟩ := all x y
    refine ⟨i,?_⟩
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',ih,step,Function.iterate_succ_apply' f]
  exact ⟨bij,fun x => (step x).symm.trans (congrFun (forced nz F links full) _)⟩

end
end DeepThought.FoldOrder
