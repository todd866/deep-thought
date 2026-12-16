import FormSignal

/-! Exact weight of each projected state in the ring experiment. -/
namespace DeepThought.FormCount
open Function Equiv.Perm KickFlow KickScale KickParity FormSignal
variable {n : ℕ}

theorem constant (a : Equiv.Perm (Fin n)) (u : Row n) (h : shift a u = u)
    (i j : Fin n) (reach : a.SameCycle i j) : u i = u j := by
  obtain ⟨k,rfl⟩ := reach.exists_nat_pow_eq
  clear reach
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih]
    simpa [shift] using congrFun h (a ((a^k) i))

theorem add_diff (a : Equiv.Perm (Fin n)) (x y : Row n) :
    diff a (x+y) = diff a x + diff a y := by
  simp only [diff,shift_add]
  ac_rfl

theorem same_diff (a : Equiv.Perm (Fin n)) (x y : Row n) :
    diff a x = diff a y ↔ shift a (x+y) = x+y := by
  have eq : diff a (x+y) = 0 ↔ shift a (x+y) = x+y := by
    unfold diff
    rw [← twice (x+y),add_right_inj]
  rw [← eq,add_diff,← twice (diff a y),add_left_inj]

def extend (a : Equiv.Perm (Fin n)) (f : Orbit a → Bit) : Row n := f ∘ orbit a

theorem invariant (a : Equiv.Perm (Fin n)) (f : Orbit a → Bit) :
    shift a (extend a f) = extend a f := by
  funext i
  apply congrArg f
  exact (Quotient.sound (sameCycle_symm_apply_right.mpr SameCycle.rfl) :
    orbit a i = orbit a (a.symm i)).symm

def member (a : Equiv.Perm (Fin n)) (u : Row n) (f : Orbit a → Bit) :
    {v // diff a v = diff a u} :=
  ⟨extend a f + u, (same_diff _ _ _).mpr (by rw [add_assoc,twice,add_zero,invariant])⟩

theorem parametrizes (a : Equiv.Perm (Fin n)) (u : Row n) : Bijective (member a u) := by
  constructor
  · intro f g h
    have e : extend a f + u = extend a g + u := congrArg Subtype.val h
    funext c
    obtain ⟨i,rfl⟩ := Quotient.exists_rep c
    exact congrFun (add_right_cancel e) i
  · rintro ⟨v,h⟩
    have fixed := (same_diff _ _ _).mp h
    refine ⟨Quotient.lift (v+u) (fun i j r => constant a _ fixed i j r),Subtype.ext ?_⟩
    change v + u + u = v
    rw [add_assoc,twice,add_zero]

theorem weight (d : Equiv.Perm (Fin n)) (i : Fin n) (len : minimalPeriod d i = n)
    (w : ℕ) (pos : 0 < w) (size : n = 3*w) (u : Row n) :
    Nat.card {v // diff (d^w) v = diff (d^w) u} = 2^w := by
  classical
  let a := d^w
  let : Fintype (Orbit a) := Fintype.ofFinite _
  have h := KickCount.count d i len w pos
  rw [Nat.gcd_eq_right (show w ∣ n from ⟨3,size.trans (Nat.mul_comm 3 w)⟩)] at h
  rw [← Nat.card_congr (Equiv.ofBijective _ (parametrizes a u)),Nat.card_eq_fintype_card,
    Fintype.card_fun,← Nat.card_eq_fintype_card (α := Orbit a)]
  unfold a Bit
  rw [h,ZMod.card]

theorem multiplicity (d : Equiv.Perm (Fin n)) (i : Fin n) (len : minimalPeriod d i = n)
    (w : ℕ) (pos : 0 < w) (size : n = 3*w) (x : Pair n) :
    Nat.card {y // project d w y = project d w x} = 2^(2*w) := by
  let e : {y // project d w y = project d w x} ≃
      {u // diff (d^w) u = diff (d^w) x.1} × {v // diff (d^w) v = diff (d^w) x.2} :=
    { toFun := fun y => (⟨y.val.1,congrArg Prod.fst y.property⟩,
                          ⟨y.val.2,congrArg Prod.snd y.property⟩)
      invFun := fun p => ⟨(p.1.val,p.2.val),Prod.ext p.1.property p.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_prod,weight d i len w pos size,weight d i len w pos size,
    two_mul,pow_add]

end DeepThought.FormCount
