import SlipTransit
namespace DeepThought.SlipOdds
open SlipTransit SlipRotor SlipCascade Finset
noncomputable section

def mark (a : R) : Bool := decide (height a = 2 ∨ height a = 5)
def signal (a b : R) : ℕ := if mark a = mark b then 0 else 1
def changed (a b : R) : ℕ := if a = b then 0 else 1

theorem force_mark (d : ℕ) (a : R) :
    force d a = (if d=0 then (if mark a then 7 else 1) else -(if mark a then 7 else 1)) := by
  by_cases h : height a = 2 ∨ height a = 5 <;> simp [force,mark,neutral,h]

theorem local_counts (d : ℕ) (u v : R) :
    (∑ a : R, signal (a + force d u) (a + force d v)) = 8 * signal u v ∧
    (∑ a : R, changed (a + force d u) (a + force d v)) = 14 * signal u v := by
  simp only [force_mark,signal]
  cases mark u <;> cases mark v <;> by_cases h : d=0 <;>
    simp only [h,ite_true,ite_false] <;> decide +kernel

def pack (n : ℕ) : ((Fin n → R) × R) ≃ (Fin (n+1) → R) where
  toFun z := Fin.cons z.2 z.1
  invFun x := (fun i => x i.succ,x 0)
  left_inv z := by simp
  right_inv x := by funext i; cases i using Fin.cases <;> simp

theorem extension (d slot t : ℕ) (u v : PathR)
    (same : ∀ a, driven d slot u a t = driven d slot v a t)
    (hit : t%2 = slot%2) (g : R → R → ℕ) :
    (∑ a : R, g (driven d slot u a (t+1)) (driven d slot v a (t+1))) =
    ∑ a : R, g (a + force d (u (t+d))) (a + force d (v (t+d))) := by
  rw [← Equiv.sum_comp (Equiv.addRight (driven d slot v 0 t))
    (fun a => g (a + force d (u (t+d))) (a + force d (v (t+d))))]
  apply sum_congr rfl
  intro a _
  simp only [driven,jump,hit,ite_true,same]
  rw [offset d slot v a t]
  rfl

variable (f : ℕ → ℕ) (d : ℕ)
def path (u : PathR) : (n : ℕ) → (Fin n → R) → PathR
  | 0, _ => u
  | n+1, z => driven d (n+f n) (path u n (fun i => z i.succ)) (z 0)

theorem feasible (u v : PathR) (i : ℕ) (z : Fin (i+1) → R) :
    reachable f d u v i (path f d u (i+1) z) (path f d v (i+1) z) := by
  induction i with
  | zero => exact ⟨z 0,rfl,rfl⟩
  | succ i ih => exact ⟨_,_,z 0,ih (fun j => z j.succ),rfl,rfl⟩

def countAt (u v : PathR) (n t : ℕ) (g : R → R → ℕ) :=
  ∑ z : Fin n → R, g (path f d u n z t) (path f d v n z t)
def deadline (n : ℕ) := if n=0 then d else arrival f d (n-1)

theorem reduce_count (h : valid f) (hd : d ≤ 1) (u v : PathR)
    (g : R → R → ℕ) (c : ℕ)
    (gain : ∀ p q, (∑ a : R, g (a + force d p) (a + force d q)) = c * signal p q)
    (n : ℕ) :
    countAt f d u v (n+1) (arrival f d n) g =
    c * countAt f d u v n (deadline f d n) signal := by
  let t := arrival f d n - 1
  have ht : t+1 = arrival f d n := by unfold t arrival; split <;> omega
  have hit : t%2 = (n+f n)%2 := by
    cases n with
    | zero => simp [t,arrival,h.1]
    | succ i => exact (schedule f h d hd i).1
  unfold countAt
  rw [← Equiv.sum_comp (pack n),Fintype.sum_prod_type,Finset.mul_sum]
  apply sum_congr rfl
  intro z _
  let l := path f d u n z
  let r := path f d v n z
  have same (a : R) : driven d (n+f n) l a t = driven d (n+f n) r a t := by
    have e := earliest f h d hd u v n _ _ (feasible f d u v n (pack n (z,a))) t (by omega)
    simpa [path,pack,l,r] using e
  have hold : l (t+d) = l (deadline f d n) ∧ r (t+d) = r (deadline f d n) := by
    cases n with
    | zero => simp [t,arrival,h.1,deadline]
    | succ i =>
      have e := held f h d hd u v i _ _ (feasible f d u v i z)
      have lo : arrival f d i ≤ t+d := (schedule f h d hd i).2.1
      have hi : t+d ≤ arrival f d i+1 := (schedule f h d hd i).2.2.1
      have a : t+d = arrival f d i ∨ t+d = arrival f d i+1 := by omega
      rcases a with a|a
      · simp [a,deadline]
      · rw [a]; exact e
  rw [← ht]
  have e := extension d _ t l r same hit g
  rw [gain,hold.1,hold.2] at e
  simpa [path,pack,l,r] using e

theorem relay_count (h : valid f) (hd : d ≤ 1) (u v : PathR) (n : ℕ) :
    countAt f d u v n (deadline f d n) signal = 8^n * signal (u d) (v d) := by
  induction n with
  | zero => simp [countAt,path,deadline]
  | succ n ih =>
    rw [show deadline f d (n+1) = arrival f d n by simp [deadline],
        reduce_count f d h hd u v signal 8 (fun p q => (local_counts d p q).1),ih]
    ring

theorem endpoint_count (h : valid f) (hd : d ≤ 1) (u v : PathR)
    (src : mark (u d) ≠ mark (v d)) (n : ℕ) :
    countAt f d u v (n+1) (arrival f d n) changed = 14 * 8^n := by
  rw [reduce_count f d h hd u v changed 14 (fun p q => (local_counts d p q).2),
    relay_count f d h hd]
  simp [signal,src]
theorem uniform (h : valid f) (hd : d ≤ 1) (u v : PathR)
    (src : mark (u d) ≠ mark (v d)) (n : ℕ) :
    (countAt f d u v (n+1) (arrival f d n) changed : ℚ) /
      Fintype.card (Fin (n+1) → R) = (4/7 : ℚ)^n := by
  rw [endpoint_count f d h hd u v src]
  have size : Fintype.card (Fin (n+1) → R) = 14^(n+1) := by
    simp [R,Phase]
  rw [size]
  push_cast
  rw [pow_succ,mul_comm (14:ℚ),mul_div_mul_right _ _ (by norm_num : (14:ℚ) ≠ 0),← div_pow]
  norm_num
end
end DeepThought.SlipOdds
