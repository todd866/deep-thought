import RecordBlank
namespace DeepThought.RecordBatch
open DeepThought.RecordHold DeepThought.RecordDivergence Real
noncomputable section
variable {G : Type} [AddCommGroup G] [DecidableEq G] {L : ℕ} [NeZero L]
abbrev Hidden (G : Type) [Zero G] (L : ℕ) := Option ({g : G // g ≠ 0} × ZMod L)
abbrev Cell (G : Type) [Zero G] (L : ℕ) := G × Hidden G L

def flip : Cell G L → Cell G L
  | (a,none) => if h : a = 0 then (0,none) else (0,some (⟨a,h⟩,0))
  | (a,some (b,j)) => if a = 0 ∧ j = 0 then (b.val,none) else (a,some (b,j))

omit [NeZero L] in
theorem twice : Function.Involutive (flip : Cell G L → Cell G L) := by
  rintro ⟨a,_|⟨b,j⟩⟩
  · by_cases h : a = 0 <;> simp [flip,h]
  by_cases e : a = 0 ∧ j = 0
  · obtain ⟨rfl,rfl⟩ := e
    simp [flip,b.property]
  simp [flip,e]

def rotate : Equiv.Perm (Cell G L) where
  toFun x := (x.1,x.2.map fun p => (p.1,p.2+1))
  invFun x := (x.1,x.2.map fun p => (p.1,p.2-1))
  left_inv := by rintro ⟨a,_|⟨b,j⟩⟩ <;> simp
  right_inv := by rintro ⟨a,_|⟨b,j⟩⟩ <;> simp

def tick : Equiv.Perm (Cell G L) :=
  rotate.trans ⟨flip,flip,twice,twice⟩

omit [NeZero L] in
theorem tickApply (x : Cell G L) :
    tick x = flip (x.1,x.2.map fun p => (p.1,p.2+1)) := rfl

omit [NeZero L] in
theorem quiet (n : ℕ) : (tick : Equiv.Perm (Cell G L))^[n] (0,none) = (0,none) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih]; simp [tickApply,flip]

omit [NeZero L] in
theorem active (a : G) (ha : a ≠ 0) (j : ℕ) (hj : j < L) :
    (tick : Equiv.Perm (Cell G L))^[j+1] (a,none) = (0,some ((⟨a,ha⟩ : {g : G // g ≠ 0}),(j : ZMod L))) := by
  induction j with
  | zero => simp [tickApply,flip,ha]
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih (by omega)]
    have ne : (j : ZMod L)+1 ≠ 0 := by
      rw [← Nat.cast_succ,Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) hj
    simp [tickApply,flip,ne]

theorem reset (a : G) :
    (tick : Equiv.Perm (Cell G L))^[L+1] (a,none) = (a,none) := by
  by_cases h : a = 0
  · subst a; exact quiet _
  have pos := Nat.pos_of_ne_zero (NeZero.ne L)
  have e := active a h (L-1) (by omega : L-1 < L)
  rw [Nat.sub_add_cancel pos] at e
  have z : ((L-1 : ℕ) : ZMod L)+1 = 0 := by
    rw [← Nat.cast_succ,show (L-1).succ = L by omega,ZMod.natCast_self]
  rw [Function.iterate_succ_apply',e]
  simp [tickApply,flip,z]

theorem repeatCycle (a : G) (k j : ℕ) :
    (tick : Equiv.Perm (Cell G L))^[j + k*(L+1)] (a,none) = tick^[j] (a,none) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul,← Nat.add_assoc,Function.iterate_add_apply,reset,ih]

def machine : Equiv.Perm (G × Cell G L) := Equiv.prodCongr (Equiv.refl _) tick

omit [NeZero L] in
theorem holds (r c : G) :
    Holds (machine : Equiv.Perm (G × Cell G L)) Prod.fst
      (fun x => x.1 + x.2.1) L (r,c-r,none) := by
  intro j hj
  have pair (n : ℕ) : (machine : Equiv.Perm (G × Cell G L))^[n] (r,c-r,none) =
      (r,tick^[n] (c-r,none)) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']; rfl
  rw [pair]
  by_cases h : c-r = 0
  · simp only [h,quiet,add_zero]
  simp only [active _ h _ hj,add_zero]

def width (m d : ℕ) := 1 + (m-1)*d

theorem memory [Fintype G] : Fintype.card (Hidden G L) = width (Fintype.card G) L := by
  simp [Hidden,width,Fintype.card_subtype_compl,ZMod.card,add_comm]

theorem saving (a b d : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 1 ≤ d) :
    width a d * width b d = width (a*b) d + (a-1)*(b-1)*d*(d-1) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [show (1+i)*(1+j) = 1+(i+j+i*j) by ring]
  simp only [width,Nat.add_sub_cancel_left]
  ring

theorem cheaper (a b d : ℕ) (ha : 1 < a) (hb : 1 < b) (hd : 1 < d) :
    width (a*b) d < width a d * width b d := by
  rw [saving a b d ha.le hb.le hd.le]
  exact Nat.lt_add_of_pos_right (by
    have : 0 < d := by omega
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) this) (by omega))

theorem lessPreparation (a b d : ℕ) (ha : 1 < a) (hb : 1 < b) (hd : 1 < d) :
    log (width (a*b) d) < log (width a d) + log (width b d) := by
  have pos (n : ℕ) : 0 < (width n d : ℝ) := by unfold width; positivity
  rw [← Real.log_mul (pos a).ne' (pos b).ne']
  exact Real.log_lt_log (pos _) (by exact_mod_cast cheaper a b d ha hb hd)

section Lower
variable {H : Type} (F : Equiv.Perm (G × H)) (blank : H)
variable (ok : ∀ a j, 0 < j → j ≤ L → (F^[j] (a,blank)).1 = 0)

omit [DecidableEq G] [NeZero L] in
include ok in
theorem collision (a b : G) (i j : ℕ) (hi : i ≤ L) (lt : j < i)
    (same : F^[i] (a,blank) = F^[j] (b,blank)) : b = 0 := by
  have h : F^[i-j] (a,blank) = (b,blank) := by
    apply F.injective.iterate j
    rw [← Function.iterate_add_apply,show j+(i-j) = i by omega,same]
  have e := ok a (i-j) (by omega) (by omega)
  rwa [h] at e

include ok in
theorem lower [Fintype G] [Fintype H] : width (Fintype.card G) L ≤ Fintype.card H := by
  let D := {p : G × Fin L // p.1 ≠ 0 ∨ p.2.val+1 = L}
  let f : D → H := fun p => (F^[p.val.2.val+1] (p.val.1,blank)).2
  have inj : Function.Injective f := by
    rintro ⟨⟨a,i⟩,ha⟩ ⟨⟨b,j⟩,hb⟩ e
    change a ≠ 0 ∨ i.val+1 = L at ha
    change b ≠ 0 ∨ j.val+1 = L at hb
    have same : F^[i.val+1] (a,blank) = F^[j.val+1] (b,blank) :=
      Prod.ext ((ok a _ (by omega) (by omega)).trans (ok b _ (by omega) (by omega)).symm) e
    rcases lt_trichotomy i.val j.val with l|l|l
    · have z := collision F blank ok b a (j.val+1) (i.val+1) (by omega) (by omega) same.symm
      exact absurd (ha.resolve_left (not_not.mpr z)) (by omega)
    · have ij := Fin.ext l
      subst j
      have ab := congrArg Prod.fst (F.injective.iterate (i.val+1) same)
      change a = b at ab
      subst b
      rfl
    have z := collision F blank ok a b (i.val+1) (j.val+1) (by omega) (by omega) same
    exact absurd (hb.resolve_left (not_not.mpr z)) (by omega)
  let g : Hidden G L → D
    | none => ⟨(0,⟨L-1,by have := Nat.pos_of_ne_zero (NeZero.ne L); omega⟩),
        Or.inr (Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne L)))⟩
    | some (a,j) => ⟨(a.val,⟨j.val,j.val_lt⟩),Or.inl a.property⟩
  have gi : Function.Injective g := by
    rintro (_|⟨a,i⟩) (_|⟨b,j⟩) e
    · rfl
    · exact False.elim (b.property (congrArg (fun p : D => p.val.1) e).symm)
    · exact False.elim (a.property (congrArg (fun p : D => p.val.1) e))
    have ab : a = b := Subtype.ext (congrArg (fun p : D => p.val.1) e)
    have ij : i = j := ZMod.val_injective L (congrArg (fun p : D => p.val.2.val) e)
    rw [ab,ij]
  rw [← memory (G := G) (L := L)]
  exact Fintype.card_le_of_injective (f ∘ g) (inj.comp gi)
end Lower

end
end DeepThought.RecordBatch
