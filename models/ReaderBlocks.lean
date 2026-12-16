import ReaderDistance
import ReaderRetry

/-! A fixed path spends 3e+2 consecutive readings at each site.
Any cyclic phase offset is allowed, independently for every block. -/
namespace DeepThought.ReaderBlocks
open ReaderTree ReaderRetry ReaderDistance Finset
variable {n : ℕ}

def pulse (k : ℕ) (a : Letter) : Bool :=
  if k % 3 = 0 then a.1 else if k % 3 = 1 then a.2 else a.1 ^^ a.2

def probe (i : Fin n) (k : ℕ) : Query n :=
  if k % 3 = 0 then first i else if k % 3 = 1 then second i else parity i

theorem actual (i : Fin n) (k : ℕ) (x : Config n) :
    ask (probe i k) x = pulse k (x i) := by
  unfold probe pulse
  split <;> try split
  all_goals rfl

def gap (a b : Letter) (k : ℕ) := miss (pulse k a) (pulse k b)

theorem residue (a b : Letter) (k t : ℕ) : gap a b (k%3+t) = gap a b (k+t) := by
  simp only [gap,pulse,Nat.mod_add_mod]

theorem pair (a b : Letter) (ne : a ≠ b) (k : ℕ) : 1 ≤ gap a b k + gap a b (k+1) := by
  have small : ∀ r : Fin 3, ∀ x y : Letter, x ≠ y →
      1 ≤ gap x y r.val + gap x y (r.val+1) := by decide
  have h := small ⟨k%3,by omega⟩ a b ne
  simpa only [residue, show gap a b (k%3) = gap a b k from residue a b k 0] using h

theorem triple (a b : Letter) (ne : a ≠ b) (k : ℕ) :
    gap a b k + gap a b (k+1) + gap a b (k+2) = 2 := by
  have small : ∀ r : Fin 3, ∀ x y : Letter, x ≠ y →
      gap x y r.val + gap x y (r.val+1) + gap x y (r.val+2) = 2 := by decide
  have h := small ⟨k%3,by omega⟩ a b ne
  simpa only [residue, show gap a b (k%3) = gap a b k from residue a b k 0] using h

theorem block_gap (a b : Letter) (ne : a ≠ b) (k e : ℕ) :
    2*e+1 ≤ ∑ r ∈ range (3*e+2), gap a b (k+r) := by
  induction e with
  | zero => simpa [sum_range_succ] using pair a b ne k
  | succ e ih =>
    rw [show 3*(e+1)+2 = 3*e+2+1+1+1 by omega, sum_range_succ,sum_range_succ,sum_range_succ]
    have h := triple a b ne (k+(3*e+2))
    rw [show k + (3*e+2+1) = k+(3*e+2)+1 by omega,
        show k + (3*e+2+1+1) = k+(3*e+2)+2 by omega]
    omega

def path (e : ℕ) (off : Fin n → ℕ) (r : Fin n × Fin (3*e+2)) : Query n :=
  probe r.1 (off r.1 + r.2.val)

theorem attain (e : ℕ) (off : Fin n → ℕ) : Safe (record (path e off)) e := by
  rw [criterion]
  intro x y ne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  rw [total,Fintype.sum_prod_type]
  refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
  simp only [record,path,actual]
  have h := block_gap _ _ hi (off i) e
  rw [← Fin.sum_univ_eq_sum_range] at h
  exact h

theorem serial (e : ℕ) :
    Safe (record (path e (fun i : Fin n => i.val * (3*e+2)))) e :=
  attain e _

end DeepThought.ReaderBlocks
