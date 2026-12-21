import SelectorClock
namespace DeepThought.SelectorSkip
open DeepThought.SelectorReuse DeepThought.SelectorAge DeepThought.SelectorClock
noncomputable section

def inc (e : ℕ) (s : Register) (a : W) :=
  if 2*e < ticks (write a s)/2 ∧ low (write a s) = low s then 1 else 0

def counter (e : ℕ) (x : List W) :=
  (x.foldl (fun z a => (write a z.1,z.2 + inc e z.1 a)) ((reg [],0) : Register × ℕ)).2

theorem pair (e : ℕ) (x : List W) :
    x.foldl (fun z a => (write a z.1,z.2 + inc e z.1 a)) ((reg [],0) : Register × ℕ)
      = (reg x,counter e x) := by
  apply Prod.ext
  · induction x using List.reverseRecOn with
    | nil => rfl
    | append_singleton x a ih => simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,update,ih]
  rfl

theorem add (e : ℕ) (x : List W) (a : W) :
    counter e (x ++ [a]) = counter e x + inc e (reg x) a := by
  conv => lhs; unfold counter
  rw [List.foldl_append,pair]
  rfl

theorem stepSize (x : List W) (a : W) :
    ticks (reg x) + 1 ≤ ticks (write a (reg x)) ∧
    ticks (write a (reg x)) ≤ ticks (reg x)+2 := by
  have pos (y : List W) : 0 < score liftB y := by
    induction y with
    | nil => decide
    | cons b y ih => exact Nat.mul_pos (show 0 < liftB b by unfold liftB; omega) ih
  have hx : (reg x).2.1 ≠ 0 := (pos x).ne'
  have ha : liftB a ≠ 0 := by unfold liftB; omega
  simp only [ticks,write,Nat.factorization_mul hx ha,Finsupp.add_apply]
  have u := tickSize a
  dsimp only at u
  omega

theorem invariant (e : ℕ) (x : List W) :
    counter e x ≤ ticks (reg x)/2 - 2*e ∧
    low (reg x) + counter e x ≤ x.length ∧
    x.length ≤ low (reg x) + counter e x + min (ticks (reg x)/2) (2*e) := by
  induction x using List.reverseRecOn with
  | nil => simp [counter,low,reg,ticks,score]
  | append_singleton x a ih =>
    rw [add,update,List.length_append,List.length_singleton]
    have := stepSize x a
    unfold inc
    unfold low at *
    split <;> omega

def modulus (N e : ℕ) := N/2-e+1
instance (N e : ℕ) : NeZero (modulus N e) := ⟨Nat.succ_ne_zero _⟩
theorem size (N e : ℕ) : Fintype.card (ZMod (modulus N e)) = N/2-e+1 := ZMod.card _

def tag (N e : ℕ) (x : List W) : ZMod (modulus N e) := counter e x

theorem transition (N e : ℕ) (x : List W) (a : W) :
    tag N e (x ++ [a]) = Equiv.addRight (inc e (reg x) a : ZMod (modulus N e)) (tag N e x) := by
  simp [tag,add]

theorem reversible (N e : ℕ) : Reversible (tag N e) := by
  intro n
  let s : Register := (3^n,4^n,0)
  refine ⟨Equiv.addRight (inc e s 3 : ZMod (modulus N e)),
    Equiv.addRight ((inc e s 1 : ZMod (modulus N e)) + inc e (write 1 s) 2),?_⟩
  intro x hx
  have a : reg x = s := (envelopeLayer n x hx).2.2
  rw [show x ++ [1,2] = (x ++ [1]) ++ [2] by simp]
  simp only [transition,update,a,Equiv.coe_addRight,add_assoc,and_self]

def estimateAge (N e : ℕ) (s : Register) (c : ZMod (modulus N e)) := low s + c.val + e

theorem accuracy (N e : ℕ) (x : List W) (h : x.length ≤ N) :
    Nat.dist (estimateAge N e (reg x) (tag N e x)) x.length ≤ e := by
  obtain ⟨a,b,c⟩ := invariant e x
  have small : counter e x < modulus N e := by unfold modulus low at *; omega
  unfold estimateAge tag
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt small,Nat.dist]
  omega
end
end DeepThought.SelectorSkip
