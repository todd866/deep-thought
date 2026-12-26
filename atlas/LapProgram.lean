import LapRigidity
namespace DeepThought.LapProgram
open Function DeepThought.JitterWidth DeepThought.LapLoop DeepThought.NoCue
variable {L w M : ℕ}

abbrev State (L w M : ℕ) := Fin (L*w) × Fin M

noncomputable def U (L w M : ℕ) : Equiv.Perm (State L w M) :=
  Equiv.prodCongr (turn (L*w) 0 (L*w)) (Equiv.refl _)

def V (L w : ℕ) (g : ℕ → Equiv.Perm (Fin M)) : Equiv.Perm (State L w M) where
  toFun x := (x.1,g (x.1.val%w) x.2)
  invFun x := (x.1,(g (x.1.val%w)).symm x.2)
  left_inv x := by simp
  right_inv x := by simp

def Start (n : ℕ) (x : State L w M) := x.1.val = n%L*w

theorem silence (x : State L w M) (t : ℕ) :
    (U L w M)^[t] x = ((turn (L*w) 0 (L*w))^[t] x.1,x.2) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply',ih,iterate_succ_apply']; rfl

theorem signal (g : ℕ → Equiv.Perm (Fin M)) (x : State L w M) (t : ℕ) :
    (V L w g)^[t] x = (x.1,(g (x.1.val%w))^[t] x.2) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply',ih,iterate_succ_apply']; rfl

theorem project (g : ℕ → Equiv.Perm (Fin M)) (x : State L w M) (a t : ℕ) :
    (advance (U L w M) (V L w g) w a t x).1 =
    (turn (L*w) 0 (L*w))^[t-(a+w)+min a t] x.1 := by
  rw [advance,silence,signal,silence,iterate_add_apply]

theorem clock (hl : 2 ≤ L) (hw : 0 < w) (hm : 0 < M) (g : ℕ → Equiv.Perm (Fin M)) :
    Runs (U L w M) (V L w g) (w+w) w L (fun x => x.1.val/w) Start := by
  let h := fun a t : ℕ => t-(a+w)+min a t
  let u := turn (L*w) 0 (L*w)
  have eval (x : Fin (L*w)) (a t : ℕ) : advance u (Equiv.refl _) w a t x = u^[h a t] x := by
    have iden (n : ℕ) (s : Fin (L*w)) : (Equiv.refl _)^[n] s = s := by
      induction n with
      | zero => rfl
      | succ n ih => rw [iterate_succ_apply',ih]; rfl
    rw [advance,iden,← iterate_add_apply]
  have base := build (p:=w+w) (w:=w) hl hw (Equiv.refl _) h eval
    (by intros; unfold h; omega) (by intros; unfold h; omega)
  constructor
  · obtain ⟨x,hx⟩ := base.initial
    exact ⟨(x,⟨0,hm⟩),hx⟩
  · intro n x hx a ha
    have e := base.step n x.1 hx a ha
    rw [eval] at e
    unfold Start
    rw [project]
    exact e
  · intro n x hx a ha t ht
    have e := base.label n x.1 hx a ha t ht
    rw [eval] at e
    rw [project]
    exact e

theorem write (hl : 2 ≤ L) (g : ℕ → Equiv.Perm (Fin M))
    {n : ℕ} {x : State L w M} (hx : Start n x) {a : ℕ} (ha : a < w) :
    (advance (U L w M) (V L w g) w a (w+w) x).2 = (g a)^[w] x.2 := by
  unfold Start at hx
  have b := Nat.mul_le_mul_right w (show n%L+1 ≤ L from Nat.mod_lt n (by omega))
  rw [add_mul,one_mul] at b
  have index : ((turn (L*w) 0 (L*w))^[a] x.1).val % w = a := by
    rw [walk _ _ _ _ (by omega) (by omega) le_rfl,hx,mul_comm (n%L) w,Nat.mul_add_mod,Nat.mod_eq_of_lt ha]
  rw [advance,silence,signal,silence,min_eq_left (by omega : a ≤ w+w),
    min_eq_left (by omega : w ≤ w+w-a)]
  simp only [index]

theorem gate (hl : 2 ≤ L) (g : ℕ → Equiv.Perm (Fin M))
    (inv : ∀ a < w, Involutive (g a)) (odd : Odd w)
    {n : ℕ} {x : State L w M} (hx : Start n x) {a : ℕ} (ha : a < w) :
    (advance (U L w M) (V L w g) w a (w+w) x).2 = g a x.2 := by
  rw [write hl g hx ha]
  have aux (k : ℕ) : (g a)^[2*k+1] x.2 = g a x.2 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show 2*(k+1)+1 = (2*k+1)+1+1 by omega,iterate_succ_apply',iterate_succ_apply',ih]
      exact inv a ha _
  obtain ⟨k,hk⟩ := odd
  exact (congrArg (fun r => (g a)^[r] x.2) hk).trans (aux k)

theorem stores (hw : 0 < w) :
    DeepThought.LapRigidity.Stores (@Start L w M) L M := by
  intro i
  have b := Nat.mul_lt_mul_of_pos_right i.isLt hw
  exact ⟨fun j => (⟨i.val*w,b⟩,j),fun _ _ e => congrArg Prod.snd e,
    fun j => ⟨i.val,Nat.mod_eq_of_lt i.isLt,by simp [Start,Nat.mod_eq_of_lt i.isLt]⟩⟩


noncomputable def execute (g : ℕ → Equiv.Perm (Fin M)) :
    List (Fin w) → State L w M → State L w M
  | [],x => x
  | a::tail,x => execute g tail (advance (U L w M) (V L w g) w a.val (w+w) x)

theorem program (hl : 2 ≤ L) (hm : 0 < M) (hw : 0 < w) (g : ℕ → Equiv.Perm (Fin M))
    (inv : ∀ a < w, Involutive (g a)) (odd : Odd w) (code : List (Fin w))
    {n : ℕ} {x : State L w M} (hx : Start n x) :
    Start (n+code.length) (execute g code x) ∧
    (execute g code x).2 = code.foldl (fun b a => g a.val b) x.2 := by
  induction code generalizing n x with
  | nil => exact ⟨hx,rfl⟩
  | cons a tail ih =>
    have h := ih ((clock hl hw hm g).step _ _ hx a.val a.isLt)
    rw [gate hl g inv odd hx a.isLt] at h
    rw [execute,List.length_cons,List.foldl_cons,show n+(tail.length+1) = n+1+tail.length by omega]
    exact h

end DeepThought.LapProgram
