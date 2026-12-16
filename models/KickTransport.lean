import KickParity

/-! Every zero-parity row can be obtained by cancelling pairs along the
wiring cycles. This proves necessity as well as sufficiency of the checks. -/
namespace DeepThought.KickTransport
open Function Equiv.Perm KickFlow KickScale KickParity Finset
variable {n : ℕ}

def mark (i : Fin n) (b : Bit) : Row n := Pi.single i b

theorem edge (d : Equiv.Perm (Fin n)) (i : Fin n) (b : Bit) :
    diff d (mark i b) = mark i b + mark (d i) b := by
  have e : shift d (mark i b) = mark (d i) b := by
    funext j
    simp [mark,shift,Pi.single_apply,Equiv.symm_apply_eq]
  rw [diff,e]

theorem combine (d : Equiv.Perm (Fin n)) (x y : Row n) :
    diff d (x+y) = diff d x + diff d y := by
  simp only [diff,shift_add]
  ac_rfl

theorem path (d : Equiv.Perm (Fin n)) (i j : Fin n) (h : d.SameCycle i j) (b : Bit) :
    mark i b + mark j b ∈ Set.range (diff d) := by
  obtain ⟨k,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero =>
    rw [pow_zero,Equiv.Perm.one_apply,twice]
    exact ⟨0,by simp [diff,show shift d 0 = 0 from rfl]⟩
  | succ k ih =>
    obtain ⟨x,hx⟩ := ih
    refine ⟨x + mark ((d^k) i) b,?_⟩
    rw [combine,hx,edge,pow_succ',mul_apply,← add_assoc,add_assoc (mark i b),twice,add_zero]

theorem sum_paths (d : Equiv.Perm (Fin n)) (f : Fin n → Row n)
    (h : ∀ i, f i ∈ Set.range (diff d)) (s : Finset (Fin n)) :
    ∑ i ∈ s, f i ∈ Set.range (diff d) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact ⟨0,by simp [diff,show shift d 0 = 0 from rfl]⟩
  | @insert i s hi ih =>
    obtain ⟨x,hx⟩ := h i
    obtain ⟨y,hy⟩ := ih
    exact ⟨x+y,by rw [combine,hx,hy,sum_insert hi]⟩

theorem gather (p : Fin n → Fin n) (x : Row n) :
    (∑ i, mark (p i) (x i)) = push p x := by
  funext j
  refine (Finset.sum_apply (M := fun _ : Fin n => Bit) j univ
    (fun i => mark (p i) (x i))).trans ?_
  rw [fibre]
  apply sum_congr rfl
  intro i _
  by_cases h : p i = j
  · simp [mark,h]
  · simp [mark,h,Ne.symm h]

theorem image (d : Equiv.Perm (Fin n)) (u : Row n) :
    u ∈ Set.range (diff d) ↔ parity d u = 0 := by
  classical
  constructor
  · rintro ⟨x,rfl⟩
    exact cancels _ _
  · intro zero
    let r := fun i => (orbit d i).out
    let : Fintype (Orbit d) := Fintype.ofFinite _
    have collapsed : push r u = 0 := by
      change push (Quotient.out ∘ orbit d) u = 0
      rw [← compose,show push (orbit d) u = 0 from zero,map_zero]
    have reach (i : Fin n) : d.SameCycle i (r i) :=
      Quotient.exact (Quotient.out_eq (orbit d i)).symm
    have h := sum_paths d (fun i => mark i (u i) + mark (r i) (u i))
      (fun i => path d i (r i) (reach i) (u i)) univ
    rw [sum_add_distrib] at h
    have base := gather id u
    simp only [id_eq] at base
    rwa [base,gather r u,identity,collapsed,add_zero] at h

theorem agreement (d : Equiv.Perm (Fin n)) (x y : Row n) :
    x + y ∈ Set.range (diff d) ↔ parity d x = parity d y := by
  rw [image,map_add]
  have h : parity d y + parity d y = 0 := by rw [← map_add,twice,map_zero]
  exact ⟨fun e => add_right_cancel (e.trans h.symm),fun e => by rwa [e]⟩

end DeepThought.KickTransport
