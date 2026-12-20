import MomentFreedom
noncomputable section
namespace DeepThought.MomentAccess
open AlignedTail EchoMoments MomentWidth MomentCube MomentFreedom

def probe (k : ℕ) (c : ℕ → ℝ) (j : ℕ) := c (Equiv.swap 0 k j)

theorem restore (k : ℕ) (c : ℕ → ℝ) : probe k (probe k c) = c := by
  funext j
  simp [probe]

theorem safe (k : ℕ) {c : ℕ → ℝ} (hc : bounded c) : bounded (probe k c) :=
  fun _ => hc _

theorem noiseFloor {c : ℕ → ℝ} (hc : bounded c) : |moment c 0 - c 0| ≤ 1/24 := by
  have h : HasSum (fun j => x j * c j) (moment c 0) := by
    simpa [poly,elim] using MomentWidth.reduce hc 0 0
  have t := (summable_nat_add_iff (f:=fun j => x j*c j) 1).mpr h.summable
  have e := (h.summable.sum_add_tsum_nat_add 1).trans h.tsum_eq
  simp only [Finset.sum_range_one, show x 0 = 1 by simp [x], one_mul] at e
  rw [← e,add_comm,add_sub_cancel_right,← Real.norm_eq_abs]
  have g : HasSum (fun j => x (j+1)) (1/24) := by
    have a := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/25)
      (by norm_num)).mul_right (1/25)
    norm_num [x,pow_succ] at a ⊢
    exact a
  apply t.hasSum.norm_le_of_bounded g
  intro j
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (positive _)]
  exact mul_le_of_le_one_right (positive _).le (hc _)

theorem readBit (k : ℕ) {c : ℕ → ℝ} (hc : bounded c) (bit : |c k| = 1)
    {err : ℝ} (he : |err| < 23/24) :
    0 < moment (probe k c) 0 + err ↔ 0 < c k := by
  have h := noiseFloor (safe k hc)
  rw [show probe k c 0 = c k by simp [probe],abs_le] at h
  rw [abs_lt] at he
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp bit with p|p <;>
    constructor <;> intro <;> linarith

theorem memory {n L : ℕ} {f : ℕ → ℝ} (free : Free n L f) (bits : ℕ → Prop) :
    ∃ c, bounded c ∧ (∀ i ≤ n, moment c i = f i) ∧
      ∀ j, (∀ err : ℝ, |err| < 23/24 →
        (0 < moment (probe (L+j) c) 0 + err ↔ bits j)) ∧
        probe (L+j) (probe (L+j) c) = c := by
  classical
  let b : ℕ → ℝ := fun k => if bits (k-L) then 1 else -1
  have hb (k) : |b k| = 1 := by unfold b; split <;> norm_num
  obtain ⟨c,hc,r,t⟩ := free b (fun k => (hb k).le)
  refine ⟨c,hc,r,fun j => ⟨?_,restore _ _⟩⟩
  intro err he
  have eq := t (L+j) (by omega)
  rw [readBit _ hc (eq.symm ▸ hb (L+j)) he,eq]
  simp only [b,Nat.add_sub_cancel_left]
  by_cases h : bits j <;> simp [h]

theorem localLimit (k : ℕ) {c b : ℕ → ℝ} (hc : bounded c) (hb : bounded b)
    (same : ∀ j < k, c j = b j) :
    |moment c 0 - moment b 0| ≤ 2 * (25/24) * x k := by
  let head := ∑ j ∈ Finset.range k, x j * c j
  have bound {a : ℕ → ℝ} (ha : bounded a) (e : ∀ j < k, c j = a j) :
      |moment a 0 - head| ≤ (25/24)*x k := by
    have h : HasSum (fun j => x j * a j) (moment a 0) := by
      simpa [poly,elim] using MomentWidth.reduce ha 0 0
    have t := (summable_nat_add_iff (f:=fun j => x j*a j) k).mpr h.summable
    have r := (h.summable.sum_add_tsum_nat_add k).trans h.tsum_eq
    have q : head = ∑ j ∈ Finset.range k, x j*a j :=
      Finset.sum_congr rfl (fun j hj => by rw [e j (Finset.mem_range.mp hj)])
    rw [q,← r,add_comm,add_sub_cancel_right,← Real.norm_eq_abs]
    have g : HasSum (fun j => x (j+k)) ((25/24)*x k) := by
      have u := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/25)
        (by norm_num)).mul_right (x k)
      norm_num [x,pow_add] at u ⊢
      exact u
    apply t.hasSum.norm_le_of_bounded g
    intro j
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (positive _)]
    exact mul_le_of_le_one_right (positive _).le (ha _)
  have a := abs_le.mp (bound hc (fun _ _ => rfl))
  have d := abs_le.mp (bound hb same)
  rw [abs_le]
  constructor <;> linarith

end DeepThought.MomentAccess
