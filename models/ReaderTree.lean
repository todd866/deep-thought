import ArraySampling
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A decision tree sees a balanced Boolean question about a single
four-valued coordinate per step. The adversary may change one reply.
For the lower bound, even arbitrary changes of site and phase are free. -/
namespace DeepThought.ReaderTree
open Function Finset
abbrev Letter := Bool × Bool
abbrev Config (n : ℕ) := Fin n → Letter
variable {n t : ℕ}

def miss (a b : Bool) : ℕ := if a = b then 0 else 1

structure Query (n : ℕ) where
  site : Fin n
  read : Letter → Bool
  balanced : ∀ a, ∑ b, miss (read a) (read b) = 2

def ask (q : Query n) (x : Config n) := q.read (x q.site)

theorem local_sum (x : Config n) (q : Query n) (i : Fin n) :
    ∑ b, miss (ask q x) (ask q (update x i b)) = if i = q.site then 2 else 0 := by
  by_cases h : i = q.site
  · subst i
    simpa only [ask,update_self,ite_true] using q.balanced (x q.site)
  · simp [ask,update_of_ne (Ne.symm h),h,miss]

inductive Tree (n : ℕ) : ℕ → Type where
  | leaf (answer : Config n) : Tree n 0
  | branch {t : ℕ} (q : Query n) (next : Bool → Tree n t) : Tree n (t+1)

/-- A successful tree returns the correct configuration for every
transcript consistent with at most one lie, including earlier costs. -/
def Solves : {t : ℕ} → Tree n t → (Config n → ℕ) → Prop
  | _, .leaf answer, cost => ∀ y, cost y ≤ 1 → y = answer
  | _, .branch q next, cost =>
    ∀ b, Solves (next b) (fun y => cost y + miss b (ask q y))

/-- Berlekamp's weight for one possible lie and k questions left. -/
def weight (k r : ℕ) := if r = 0 then k+1 else if r = 1 then 1 else 0

theorem split (k r : ℕ) (b : Bool) :
    weight (k+1) r = weight k (r + miss false b) + weight k (r + miss true b) := by
  cases b <;> simp [weight,miss] <;> split_ifs <;> omega

theorem capacity (x : Config n) (i : Fin n) (tree : Tree n t)
    (cost : Config n → ℕ) (ok : Solves tree cost) :
    ∑ a, weight t (cost (update x i a)) ≤ 2^t := by
  induction tree generalizing cost with
  | leaf z =>
    change (∀ y, cost y ≤ 1 → y = z) at ok
    calc
      _ ≤ ∑ a : Letter, if a = z i then 1 else 0 := by
        apply sum_le_sum
        intro a _
        by_cases h : cost (update x i a) ≤ 1
        · have e : a = z i := by simpa using congrFun (ok _ h) i
          rw [ite_eq_left e]
          unfold weight
          split_ifs <;> omega
        · unfold weight
          split_ifs <;> omega
      _ = _ := by simp
  | @branch k q next ih =>
    have add (a : Letter) := split k (cost (update x i a)) (ask q (update x i a))
    simp_rw [add]
    rw [sum_add_distrib,pow_succ,mul_two]
    exact Nat.add_le_add (ih false _ (ok false)) (ih true _ (ok true))

theorem last_two (x : Config n) (i : Fin n) (tree : Tree n 2) (cost : Config n → ℕ)
    (ok : Solves tree cost) (clean : cost x = 0) :
    5 ≤ ∑ a, cost (update x i a) := by
  have h := capacity x i tree cost ok
  have total : (∑ a : Letter, (2 + if a = x i then 1 else 0)) ≤
      ∑ a, (weight 2 (cost (update x i a)) + cost (update x i a)) := by
    apply sum_le_sum
    intro a _
    by_cases e : a = x i
    · subst a
      simp [clean,weight]
    · rw [ite_eq_right e]
      unfold weight
      split_ifs <;> omega
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,
    show Fintype.card Letter = 4 by decide,smul_eq_mul] at total
  omega

theorem truthful (x : Config n) (tree : Tree n (t+2)) (cost : Config n → ℕ)
    (visits : Fin n → ℕ) (ok : Solves tree cost) (clean : cost x = 0)
    (counts : ∀ i, ∑ a, cost (update x i a) = 2 * visits i) :
    3*n ≤ (∑ i, visits i) + t := by
  induction t generalizing cost visits with
  | zero =>
    have h (i : Fin n) : 3 ≤ visits i := by
      have bound := last_two x i tree cost ok clean
      rw [counts] at bound
      omega
    simpa [Nat.mul_comm] using (sum_le_sum (s := univ) (fun i _ => h i))
  | succ t ih =>
    cases tree with
    | branch q next =>
      let b := ask q x
      let more (y : Config n) := cost y + miss b (ask q y)
      let load (i : Fin n) := visits i + if i = q.site then 1 else 0
      have inc (i : Fin n) : ∑ a, more (update x i a) = 2 * load i := by
        unfold more load b
        rw [sum_add_distrib,counts,local_sum]
        split <;> omega
      have h := ih (next b) more load (ok b) (by simp [more,b,clean,miss]) inc
      simp [load,sum_add_distrib] at h
      omega

theorem budget (i : Fin n) (tree : Tree n t) (ok : Solves tree (fun _ => 0)) :
    3*n+2 ≤ t := by
  let z : Config n := fun _ => (false,false)
  match t with
  | 0 =>
    have h := capacity z i tree _ ok
    simp [weight,Letter] at h
  | 1 =>
    have h := capacity z i tree _ ok
    simp [weight,Letter] at h
  | t+2 =>
    have h := truthful z tree (fun _ => 0) (fun _ => 0) ok rfl (by simp)
    simpa using h

end DeepThought.ReaderTree
