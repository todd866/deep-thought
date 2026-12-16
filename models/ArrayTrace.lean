import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.BigOperators

/-! A shift register of width b+1 at each site. A quiet update is reversible. Between ticks
one cell may be overwritten. Following an undisturbed reference trace
from that cell synchronises every site downstream. -/
namespace DeepThought.ArrayTrace
open Function
variable {α : Type*} {n b : ℕ}
abbrev Board (α : Type*) (n b : ℕ) := Fin n → Fin (b+1) → α

structure Law (d : Equiv.Perm (Fin n)) (g : Equiv.Perm (Board α n b)) : Prop where
  shift : ∀ x j (c : Fin b), g x j c.castSucc = x j c.succ
  local_read : ∀ x y j, x j = y j → g x (d j) (Fin.last b) = g y (d j) (Fin.last b)

def Covers (d : Equiv.Perm (Fin n)) (i : Fin n) :=
  ∀ j, ∃ k < n, d^[k] i = j

def patch (i : Fin n) (a : α) (x : Board α n b) : Board α n b :=
  fun j c => if j = i ∧ c = Fin.last b then a else x j c

def drive (g : Equiv.Perm (Board α n b)) (i : Fin n) (x : Board α n b) (h : ℕ → α) :
    ℕ → Board α n b
  | 0 => x
  | t+1 => patch i (h t) (g (drive g i x h t))

def listen (g : Equiv.Perm (Board α n b)) (i : Fin n) (y : Board α n b) (t : ℕ) :=
  g^[t+1] y i (Fin.last b)

variable {d : Equiv.Perm (Fin n)} {g : Equiv.Perm (Board α n b)} {i : Fin n}
  {x y : Board α n b} {h : ℕ → α} {t : ℕ}

theorem passive (g : Equiv.Perm (Board α n b)) (i : Fin n) (x : Board α n b) (t : ℕ) :
    drive g i x (listen g i x) t = g^[t] x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [drive,ih]
    funext j c
    simp only [patch,listen,iterate_succ_apply']
    split
    · rename_i eq
      rw [eq.1,eq.2]
    · rfl

theorem prefix_eq {h' : ℕ → α} (eq : ∀ r < t, h r = h' r) :
    drive g i x h t = drive g i x h' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [drive,drive,eq t (by omega),ih (fun r hr => eq r (by omega))]

/-- Once the incoming symbols agree from step m+1, the whole site
agrees from step m+b+1. -/
theorem fill (L : Law d g) (j : Fin n) {m : ℕ}
    (incoming : ∀ t > m, drive g i x h t j (Fin.last b) = g^[t] y j (Fin.last b))
    (c : Fin (b+1)) (t : ℕ) (enough : m + (b-c.val) < t) :
    drive g i x h t j c = g^[t] y j c := by
  induction c using Fin.reverseInduction generalizing t with
  | last => exact incoming t (by omega)
  | cast c ih =>
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    have no : ¬ (j = i ∧ c.castSucc = Fin.last b) := fun p => c.castSucc_ne_last p.2
    rw [drive,patch,ite_eq_right no,L.shift,iterate_succ_apply' g,L.shift]
    exact ih u (by simp only [Fin.val_castSucc,Fin.val_succ] at *; omega)

/-- Agreement propagates one site every b+1 ticks. The downstream
readout can be nonlinear and differ from one site to another. -/
theorem front (L : Law d g) (i : Fin n) (x y : Board α n b) (k t : ℕ)
    (enough : (b+1)*k < t) :
    drive g i x (listen g i y) t (d^[k] i) (Fin.last b) =
      g^[t] y (d^[k] i) (Fin.last b) := by
  induction k generalizing t with
  | zero =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    simp [drive,patch,listen]
  | succ k ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [drive,iterate_succ_apply' d]
    by_cases hit : d (d^[k] i) = i
    · simp [patch,hit,listen]
    have no : ¬ (d (d^[k] i) = i ∧ Fin.last b = Fin.last b) := fun a => hit a.1
    rw [patch,ite_eq_right no,iterate_succ_apply' g m]
    apply L.local_read
    funext c
    rw [Nat.mul_succ] at enough
    exact fill L _ ih c m (by omega)

theorem copy (L : Law d g) (cycle : Covers d i) (x y : Board α n b)
    (t : ℕ) (enough : (b+1)*n ≤ t) :
    drive g i x (listen g i y) t = g^[t] y := by
  funext j c
  obtain ⟨k,hk,rfl⟩ := cycle j
  have bound := Nat.mul_le_mul_left (b+1) (show k+1 ≤ n from hk)
  rw [Nat.mul_succ] at bound
  exact fill L _ (front L i x y k) c t (by omega)

end DeepThought.ArrayTrace
