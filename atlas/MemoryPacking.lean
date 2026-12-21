import FiniteRigidity
namespace DeepThought.MemoryPacking
open DeepThought.AutoMirror DeepThought.FiniteRigidity
open scoped Classical
noncomputable section
variable {Y C I : Type*} (d : Controller Y C) (w : ℕ → C) {n k : ℕ}

theorem pack (s : I → Y) (distinct : Function.Injective s)
    (out : ∀ i, Copies d (s i) w n) :
    ∃ f : I × Windows w n → Y, Function.Injective f ∧
      ∀ i u, view d n (f (i,u)) = u.val := by
  choose g inj hg using transport d w (n := n)
  refine ⟨fun p => g p.2 (s p.1),?_,fun i u => (hg u _ (out i)).2⟩
  rintro ⟨i,u⟩ ⟨j,v⟩ e
  change g u (s i) = g v (s j) at e
  have eq : u = v := by
    apply Subtype.ext
    rw [← (hg u _ (out i)).2,e,(hg v _ (out j)).2]
  subst v
  exact Prod.ext (distinct (inj u e)) rfl

theorem budget [Fintype Y] [Fintype I] (s : I → Y) (distinct : Function.Injective s)
    (out : ∀ i, Copies d (s i) w n) :
    Fintype.card I * Fintype.card (Windows w n) ≤ Fintype.card Y := by
  obtain ⟨f,inj,_⟩ := pack d w s distinct out
  simpa only [Fintype.card_prod] using Fintype.card_le_of_injective f inj

variable (y : Y)
def Repeats (n k : ℕ) := ∀ t < (k+1)*(n+1), signal d y t = w (t%(n+1))

theorem samples (h : Repeats d w y n k) (i : Fin k) :
    Copies d ((tick d)^[i.val*(n+1)] y) w n := by
  intro j hj
  have bound : j+i.val*(n+1) < (k+1)*(n+1) := by
    have e := Nat.mul_le_mul_right (n+1) i.isLt
    rw [Nat.succ_mul] at e ⊢
    omega
  have a := h _ bound
  rw [Nat.add_mul_mod_self_right] at a
  rw [← a]
  unfold signal
  rw [Function.iterate_add_apply (tick d) j (i.val*(n+1))]

theorem distinct_starts (no : ∀ q, 0 < q → q < k → (tick d)^[q*(n+1)] y ≠ y) :
    Function.Injective (fun i : Fin k => (tick d)^[i.val*(n+1)] y) := by
  have inj : Function.Injective (tick d) := d.j.injective.comp d.k.injective
  have sep (i j : Fin k) (lt : i < j) :
      (tick d)^[i.val*(n+1)] y ≠ (tick d)^[j.val*(n+1)] y := by
    intro eq
    apply no (j.val-i.val) (by omega) (by omega)
    apply inj.iterate (i.val*(n+1))
    rw [← Function.iterate_add_apply,← Nat.add_mul,Nat.add_sub_of_le (by omega)]
    exact eq.symm
  intro i j eq
  rcases lt_trichotomy i j with l|e|l
  · exact (sep i j l eq).elim
  · exact e
  · exact (sep j i l eq.symm).elim

theorem reset [Fintype Y] (h : Repeats d w y n k)
    (capacity : Fintype.card Y < k * Fintype.card (Windows w n)) :
    ∃ q, 0 < q ∧ q < k ∧ (tick d)^[q*(n+1)] y = y := by
  by_contra! no
  have b := budget d w _ (distinct_starts d y no) (samples d w y h)
  rw [Fintype.card_fin] at b
  exact (Nat.not_le.mpr capacity) b
theorem three [Fintype Y] (h : Repeats d w y n 2)
    (capacity : Fintype.card Y < 2 * Fintype.card (Windows w n)) :
    (tick d)^[n+1] y = y := by
  obtain ⟨q,a,b,e⟩ := reset d w y h capacity
  rwa [show q = 1 by omega,one_mul] at e

/- An alternating visible bit, with a hidden counter incrementing once per pair. -/
open scoped Fin.CommRing
def counter (k : ℕ) : Controller (Bool × Fin (k+1)) Bool where
  emit := Prod.fst
  J z := (!z.1,-z.2)
  K z := (z.1, if z.1 then -z.2 else -z.2-1)
  j := by rintro ⟨b,i⟩; simp
  k := by rintro ⟨(_|_),i⟩ <;> simp
  same _ := rfl

theorem flip (k : ℕ) (z : Bool × Fin (k+1)) (j : ℕ) :
    signal (counter k) z (j+1) = !(signal (counter k) z j) := by
  unfold signal
  rw [Function.iterate_succ_apply']
  rfl

theorem count (k q : ℕ) :
    (tick (counter k))^[q*2] (false,0) = (false,(q : Fin (k+1))) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Nat.add_comm (q*2) 2,Function.iterate_add_apply _ 2,ih]
    simp [Function.iterate_succ_apply',tick,counter,add_comm]

theorem hidden (k q : ℕ) :
    (tick (counter k))^[q*2] (false,0) = (false,0) ↔ (k+1) ∣ q := by
  rw [count,Prod.mk.injEq,eq_self,true_and,Fin.ext_iff,Fin.val_natCast,Fin.val_zero]
  exact Nat.dvd_iff_mod_eq_zero.symm

theorem alternating (k j : ℕ) :
    signal (counter k) (false,0) j = decide (j%2 = 1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [flip,ih]
    by_cases h : j%2 = 1
    · simp [h,show (j+1)%2 = 0 by omega]
    · simp [h,show (j+1)%2 = 1 by omega]

theorem nat_lower [Fintype Y] (h : Copies d y w n) :
    Nat.card (Windows w n) ≤ Fintype.card Y := by
  rw [Nat.card_eq_fintype_card]
  exact lower d y w h


theorem binary_cost :
    Fintype.card (Windows (fun j => decide (j%2 = 1)) 1) = 2 := by
  let w := fun j : ℕ => decide (j%2 = 1)
  have c : Copies (counter 0) (false,0) w 1 := by
    intro i _
    simp [alternating,w]
  have b := nat_lower _ _ _ c
  have l : Function.Injective (fun i : Fin 2 =>
      (⟨variants w 1 (false,i),⟨(false,i),rfl⟩⟩ : Windows w 1)) := by
    intro i j eq
    have e := congrArg (fun z : Windows w 1 => z.val 0) eq
    fin_cases i <;> fin_cases j <;> first | rfl | contradiction
  have a := Fintype.card_le_of_injective _ l
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Nat.zero_add,mul_one] at b
  rw [Fintype.card_fin] at a
  rw [← Nat.card_eq_fintype_card] at a ⊢
  exact le_antisymm b a

/-- An arbitrary retained memory, invisible to the command channel. -/
def parallel (n : ℕ) (I : Type*) : Controller (I × Windows w n) C where
  J z := (z.1,(minimal w n).J z.2)
  K z := (z.1,(minimal w n).K z.2)
  emit z := (minimal w n).emit z.2
  j := by rintro ⟨i,z⟩; exact Prod.ext rfl ((minimal w n).j z)
  k := by rintro ⟨i,z⟩; exact Prod.ext rfl ((minimal w n).k z)
  same z := (minimal w n).same z.2

theorem retained (i : I) (n t : ℕ) :
    (tick (parallel w n I))^[t] (i,start w n) =
      (i,(tick (minimal w n))^[t] (start w n)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply' (tick (minimal w n))]
    rfl

theorem attain (I : Type*) (n : ℕ) :
    ∃ s : I → I × Windows w n, Function.Injective s ∧
      ∀ i t, signal (parallel w n I) (s i) t = w (t%(n+1)) := by
  refine ⟨fun i => (i,start w n),fun _ _ e => congrArg Prod.fst e,?_⟩
  intro i t
  unfold signal
  rw [retained]
  exact HiddenMotion.periodic_sample w (n := n) t

end
end DeepThought.MemoryPacking
