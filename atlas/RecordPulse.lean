import Mathlib
namespace DeepThought.RecordPulse
variable {X A : Type} [Fintype X] [DecidableEq A]

def errors (f g : X → A) := ∑ x, if f x = g x then (0:ℕ) else 1

theorem symmetric (f g : X → A) : errors f g = errors g f := by
  unfold errors
  apply Finset.sum_congr rfl
  intro x _
  simp only [eq_comm (a := f x) (b := g x)]

theorem triangle (f g h : X → A) : errors f h ≤ errors f g + errors g h := by
  unfold errors
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  split_ifs <;> simp_all

theorem invariant (P : Equiv.Perm X) (f g : X → A) (k : ℕ) :
    errors (f ∘ P^[k]) (g ∘ P^[k]) = errors f g := by
  exact Equiv.sum_comp (P^k) (fun x => if f x = g x then (0:ℕ) else 1)

def miss (P : Equiv.Perm X) (R C : X → A) (t : ℕ) := errors R (C ∘ P^[t])

theorem mirror (P : Equiv.Perm X) (R C : X → A) (s k : ℕ) :
    miss P R C s ≤ miss P R C (s+k+k) + 2 * miss P R C (s+k) ∧
    miss P R C (s+k+k) ≤ miss P R C s + 2 * miss P R C (s+k) := by
  let L := C ∘ P^[s]
  let M := C ∘ P^[s+k]
  let U := C ∘ P^[s+k+k]
  have e : errors M U = errors L M := by
    have a : M = L ∘ P^[k] := by unfold M L; rw [Function.iterate_add,Function.comp_assoc]
    have b : U = M ∘ P^[k] := by unfold U M; rw [Function.iterate_add,Function.comp_assoc]
    rw [b,← invariant P L M k,← a]
  change errors R L ≤ errors R U + 2 * errors R M ∧ errors R U ≤ errors R L + 2 * errors R M
  have a := triangle R M L
  have b := triangle R M U
  have c := triangle M R U
  have d := triangle L R M
  rw [symmetric M L] at a
  rw [symmetric M R] at c
  rw [symmetric L R] at d
  omega

theorem exactMirror (P : Equiv.Perm X) (R C : X → A) (s k : ℕ)
    (hit : ∀ x, C (P^[s+k] x) = R x) :
    miss P R C (s+k+k) = miss P R C s := by
  have e : miss P R C (s+k) = 0 := by simp [miss,errors,hit]
  have h := mirror P R C s k
  omega

omit [DecidableEq A] in
theorem reflected (P : Equiv.Perm X) (R C : X → A) (s k : ℕ)
    (hit : ∀ x, C (P^[s+k] x) = R x) (w : A → A → ℕ) :
    ∑ x, w (R x) (C (P^[s+k+k] x)) = ∑ x, w (C (P^[s] x)) (R x) := by
  rw [← Equiv.sum_comp (P^k) (fun x => w (C (P^[s] x)) (R x))]
  apply Finset.sum_congr rfl
  intro x _
  change _ = w (C (P^[s] (P^[k] x))) (R (P^[k] x))
  rw [← Function.iterate_add_apply,hit,Function.iterate_add_apply (m := s+k),hit]

theorem twoReads (P : Equiv.Perm X) (R C : X → A) (s k : ℕ)
    (chance : 2 * miss P R C s = Fintype.card X) :
    Fintype.card X ≤ 6 * max (miss P R C (s+k)) (miss P R C (s+k+k)) := by
  have h := (mirror P R C s k).1
  omega

def clock12 : Equiv.Perm (Fin 12) := Equiv.addRight 1
def source12 (i : Fin 12) := decide (i.val ∈ [0,1,2,5,10,11])
def reader12 (i : Fin 12) := decide (i.val ∈ [0,1,2,3,4,6])

theorem attained :
    miss clock12 source12 reader12 0 = 6 ∧
    miss clock12 source12 reader12 1 = 2 ∧
    miss clock12 source12 reader12 2 = 2 := by
  decide +kernel

section Ring
variable {N : ℕ} {G : Type} [AddCommGroup G]
abbrev State (N : ℕ) (G : Type) := (ZMod N → G) × (ZMod N → G)

def tick : Equiv.Perm (State N G) where
  toFun x := (fun j => x.1 (j-1) - x.2 (j-1), x.2)
  invFun y := (fun j => y.1 (j+1) + y.2 j, y.2)
  left_inv := by intro x; simp
  right_inv := by intro y; simp

def read (d : ℕ) (x : State N G) := x.1 d + ∑ j ∈ Finset.range d, x.2 j

theorem move (d : ℕ) (x : State N G) : read (d+1) (tick x) = read d x := by
  simp [read,tick,Finset.sum_range_succ]

theorem arrival (d : ℕ) (x : State N G) : read d (tick^[d] x) = x.1 0 := by
  induction d with
  | zero => simp [read]
  | succ d ih => rw [Function.iterate_succ_apply',move,ih]

theorem before (s k : ℕ) (x : State N G) : read (s+k) (tick^[s] x) = read k x := by
  induction s with
  | zero => simp
  | succ s ih => rw [Nat.succ_add,Function.iterate_succ_apply',move,ih]

variable [NeZero N] [Fintype G] [DecidableEq G]

theorem early (s k : ℕ) (hk : (k : ZMod N) ≠ 0) (r b : G) :
    (∑ x : State N G, if x.1 0 = r ∧ read (s+k) (tick^[s] x) = b then 1 else 0) *
      Fintype.card G = ∑ x : State N G, if x.1 0 = r then 1 else 0 := by
  simp_rw [before]
  let count (a : G) := ∑ x : State N G, if x.1 0 = r ∧ read k x = a then 1 else 0
  have same (a : G) : count a = count b := by
    let p : State N G := (fun j => if j = (k : ZMod N) then a-b else 0, 0)
    unfold count
    rw [← Equiv.sum_comp (Equiv.addRight p)
      (fun x : State N G => if x.1 0 = r ∧ read k x = a then 1 else 0)]
    apply Finset.sum_congr rfl
    intro x _
    have h : read k (x+p) = read k x + (a-b) := by
      simp [read,p]
      abel
    have e : read k x + (a-b) = a ↔ read k x = b := by
      rw [← eq_sub_iff_add_eq]; simp
    change (if (x+p).1 0 = r ∧ read k (x+p) = a then 1 else 0) = _
    simp only [h,e]
    simp [p,Ne.symm hk]
  calc
    _ = ∑ a, count a := by simp_rw [same]; simp [count,mul_comm]
    _ = _ := by
      unfold count
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      by_cases e : x.1 0 = r <;> simp [e]

theorem late (s k : ℕ) (hk : (k : ZMod N) ≠ 0) (r b : G) :
    (∑ x : State N G, if x.1 0 = r ∧ read (s+k) (tick^[s+k+k] x) = b then 1 else 0) *
      Fintype.card G = ∑ x : State N G, if x.1 0 = r then 1 else 0 := by
  have e := reflected (tick : Equiv.Perm (State N G)) (fun x => x.1 0) (read (s+k))
    s k (arrival (s+k)) (fun u v => if u = r ∧ v = b then 1 else 0)
  have same : (∑ x : State N G, if x.1 0 = b then 1 else 0) =
      ∑ x : State N G, if x.1 0 = r then 1 else 0 := by
    let p : State N G := (fun _ => b-r,0)
    rw [← Equiv.sum_comp (Equiv.addRight p) (fun x => if x.1 0 = b then 1 else 0)]
    apply Finset.sum_congr rfl
    intro x _
    have z : x.1 0 + (b-r) = b ↔ x.1 0 = r := by rw [← eq_sub_iff_add_eq]; simp
    change (if x.1 0 + (b-r) = b then 1 else 0) = _
    simp only [z]
  simp only [e]
  convert (early s k hk b r).trans same using 1
  simp only [and_comm]

end Ring
end DeepThought.RecordPulse
