import ArrayWindow
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! A trace at one site identifies precisely the contents of its wiring
cycle. A disturbance there can only merge states agreeing off that cycle. -/
namespace DeepThought.ArraySector
open Function Equiv.Perm ArrayTrace ArrayWindow

variable {α : Type*} {n b : ℕ} {d : Equiv.Perm (Fin n)}
  {g : Equiv.Perm (Board α n b)} {i j : Fin n} {x y : Board α n b}

def Agree (S : Fin n → Prop) (x y : Board α n b) := ∀ j, S j → x j = y j

theorem forward (L : Law d g) {S : Fin n → Prop} (closed : ∀ j, S (d.symm j) ↔ S j)
    (eq : Agree S x y) : Agree S (g x) (g y) := by
  intro j hj
  funext c
  induction c using Fin.reverseInduction with
  | last =>
    have e := L.local_read x y (d.symm j) (eq _ ((closed _).mpr hj))
    rwa [d.apply_symm_apply] at e
  | cast c _ => rw [L.shift,L.shift,eq j hj]

theorem backward (L : Law d g) {S : Fin n → Prop} (closed : ∀ j, S (d.symm j) ↔ S j)
    (eq : Agree S (g x) (g y)) : Agree S x y := by
  classical
  let z : Board α n b := fun j => if S j then x j else y j
  have hx : Agree S z x := fun j h => ite_eq_left h
  have hy : Agree (fun j => ¬ S j) z y := fun j h => ite_eq_right h
  have e : g z = g y := by
    funext j
    by_cases h : S j
    · exact (forward L closed hx j h).trans (eq j h)
    · exact forward L (fun j => not_congr (closed j)) hy j h
  exact fun j h => (hx j h).symm.trans (congrFun (g.injective e) j)

theorem fixed_time (L : Law d g) {S : Fin n → Prop} (closed : ∀ j, S (d.symm j) ↔ S j)
    (t : ℕ) : Agree S (g^[t] x) (g^[t] y) ↔ Agree S x y := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterate_succ_apply',iterate_succ_apply',← ih]
    exact ⟨backward L closed,forward L closed⟩

theorem copy_cycle (L : Law d g) (i : Fin n) (x y : Board α n b)
    (t : ℕ) (enough : (b+1) * minimalPeriod d i ≤ t) :
    Agree (d.SameCycle i) (drive g i x (listen g i y) t) (g^[t] y) := by
  intro j near
  obtain ⟨m,rfl⟩ := near.exists_nat_pow_eq
  let k := m % minimalPeriod d i
  have hk : k < minimalPeriod d i :=
    Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts (d.injective.mem_periodicPts i))
  have bound := Nat.mul_le_mul_left (b+1) (show k+1 ≤ minimalPeriod d i from hk)
  rw [Nat.mul_succ] at bound
  have e : (d ^ m) i = d^[k] i := (iterate_mod_minimalPeriod_eq).symm
  rw [e]
  funext c
  exact fill L _ (front L i x y k) c t (by omega)

theorem observation (L : Law d g) (i : Fin n) (x y : Board α n b)
    (t : ℕ) (enough : (b+1) * minimalPeriod d i ≤ t) :
    scan g i t x = scan g i t y ↔ Agree (d.SameCycle i) x y := by
  constructor
  · intro eq
    have merged := copy_cycle L i x y t enough
    have h : ∀ k < t, listen g i y k = listen g i x k :=
      fun k hk => congrFun eq.symm ⟨k,hk⟩
    rw [prefix_eq h,passive] at merged
    exact (fixed_time L (fun _ => sameCycle_symm_apply_right) t).mp merged
  · intro h
    funext k
    exact congrFun (((fixed_time L (fun _ => sameCycle_symm_apply_right) (k.val+1)).mpr h)
      i SameCycle.rfl) (Fin.last b)

theorem elsewhere (L : Law d g) (i : Fin n) (x : Board α n b) (h : ℕ → α) (t : ℕ) :
    Agree (fun j => ¬ d.SameCycle i j) (drive g i x h t) (g^[t] x) := by
  induction t with
  | zero => exact fun _ _ => rfl
  | succ t ih =>
    intro j hj
    have ne : j ≠ i := fun e => hj (e ▸ SameCycle.rfl)
    rw [drive,iterate_succ_apply']
    funext c
    rw [patch,ite_eq_right (fun h => ne h.1)]
    exact congrFun (forward L (fun _ => not_congr sameCycle_symm_apply_right) ih j hj) c

end DeepThought.ArraySector
