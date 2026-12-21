import FastPhase
namespace DeepThought.SpacedPhase
open DeepThought.PhaseDeadline DeepThought.FastPhase
noncomputable section

def depth (d : ℕ) := Nat.log 10 d + 3
def mesh (k : ℕ) : ℝ := 1 / 10^k
def freq (k i : ℕ) : ℝ :=
  speed 10 i + if i < k then 0 else 1/100 + i * mesh k
def array (k d : ℕ) (i : Fin d) : Circle1 := ↑(freq k i.val)

theorem grid {d : ℕ} (hd : 0 < d) :
    1 / (1000 * (d : ℝ)) ≤ mesh (depth d) ∧
    mesh (depth d) < 1 / (100 * (d : ℝ)) := by
  have l := Nat.pow_log_le_self 10 hd.ne'
  have u := Nat.lt_pow_succ_log_self (by decide : 1 < 10) d
  rw [Nat.succ_eq_add_one,pow_succ] at u
  unfold mesh depth
  rw [pow_add]
  constructor
  · apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (show 10 ^ Nat.log 10 d * 10^3 ≤ 1000*d by omega)
  · apply one_div_lt_one_div_of_lt (by positivity)
    exact_mod_cast (show 100*d < 10 ^ Nat.log 10 d * 10^3 by omega)

theorem cancelOffset {n k d : ℕ} (hk : 2 ≤ k) (dv : 10^k ∣ n) :
    n • array k d = n • spin 10 d := by
  funext i
  simp only [Pi.smul_apply,array,freq,spin,AddCircle.coe_add,smul_add]
  split
  · simp
  · have a := anchor (show 0 < 10^2 by decide)
      (dvd_trans (pow_dvd_pow 10 hk) dv)
    have b := anchor (show 0 < 10^k by positivity) dv
    push_cast at a b
    norm_num at a
    rw [AddCircle.coe_add,smul_add,a,zero_add,mesh,← nsmul_eq_mul,
      AddCircle.coe_nsmul,smul_comm n i.val,b,smul_zero,add_zero]

theorem jointSpaced {n k d : ℕ} (hk : 2 ≤ k) :
    ‖n • array k d‖ < 1 / 10 ↔ 10^d ∣ n := by
  have base := joint (q := 10) (n := n) (d := d) (by decide)
  push_cast at base
  by_cases h : d ≤ k
  · have eq : array k d = spin 10 d := by
      funext i
      simp [array,spin,freq,show i.val < k by omega]
    rwa [eq]
  have common : ‖n • array k d‖ < 1 / 10 → 10^k ∣ n := by
    intro t
    apply (joint (q := 10) (d := k) (n := n) (by decide)).mp
    rw [← dist_zero_right]
    apply (dist_pi_lt_iff (by positivity)).mpr
    intro i
    have r := lt_of_le_of_lt (norm_le_pi_norm (n • array k d) ⟨i.val,by omega⟩) t
    simpa [array,spin,freq,i.isLt] using r
  constructor
  · intro t
    rw [cancelOffset hk (common t)] at t
    exact base.mp t
  · intro dv
    rw [cancelOffset hk (dvd_trans (pow_dvd_pow 10 (by omega : k ≤ d)) dv)]
    exact base.mpr dv

theorem smaller {i j : ℕ} (h : i < j) : mesh j ≤ mesh i / 10 := by
  unfold mesh
  have t := one_div_le_one_div_of_le (by positivity : 0 < (10 : ℝ)^(i+1))
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) h)
  rw [pow_succ] at t
  simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using t

theorem bounds {k i : ℕ} (h : k ≤ i) (hk : 2 ≤ k) :
    1/10 ≤ speed 10 i ∧ speed 10 i ≤ 1/10 + mesh k / 10 := by
  have a := smaller (show k < i+1 by omega)
  simp only [speed,ite_eq_right (show i ≠ 0 by omega),Nat.cast_ofNat]
  exact ⟨le_add_of_nonneg_right (by positivity), add_le_add_right a _⟩

theorem speedBand {d : ℕ} (i : Fin d) :
    1/10 ≤ freq (depth d) i.val ∧ freq (depth d) i.val ≤ 12/100 := by
  have b := band (q := 10) (by decide) i.val
  push_cast at b
  unfold freq
  split
  · constructor <;> linarith
  · rename_i h
    have hd : 0 < d := by omega
    have u := (grid hd).2
    have w := (lt_div_iff₀ (by positivity : 0 < 100 * (d : ℝ))).mp u
    have t := bounds (le_of_not_gt h) (by unfold depth; omega)
    have e : (i.val : ℝ) + 1 ≤ d := by exact_mod_cast i.isLt
    have p : 0 < mesh (depth d) := by unfold mesh; positivity
    have l := mul_le_mul_of_nonneg_right e p.le
    have z : 0 ≤ (i.val : ℝ) * mesh (depth d) := by positivity
    constructor <;> linarith

theorem gaps {k i j : ℕ} (hk : 2 ≤ k) (h : i < j) :
    9/10 * mesh k ≤ |freq k i - freq k j| := by
  have p : 0 < mesh k := by unfold mesh; positivity
  have b := band (q := 10) (by decide) i
  push_cast at b
  unfold freq
  by_cases a : j < k
  · rw [ite_eq_left (show i < k by omega),ite_eq_left a,add_zero,add_zero]
    have z : mesh k ≤ mesh (j+1) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) a)
    have r := smaller (show i+1 < j+1 by omega)
    unfold mesh at z r p ⊢
    unfold speed
    rw [ite_eq_right (show j ≠ 0 by omega)]
    push_cast
    split
    · apply le_trans _ (neg_le_abs _); linarith
    · apply le_trans _ (le_abs_self _); linarith
  · rw [ite_eq_right a]
    have t := bounds (le_of_not_gt a) hk
    have w : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    have l := mul_le_mul_of_nonneg_right w p.le
    have e : 0 ≤ (i : ℝ) * mesh k := by positivity
    apply le_trans _ (neg_le_abs _)
    split
    · linarith
    · rename_i hi
      have v := bounds (le_of_not_gt hi) hk
      linarith

theorem separation {d : ℕ} (i j : Fin d) (h : i < j) :
    9 / (10000 * (d : ℝ)) ≤ |freq (depth d) i.val - freq (depth d) j.val| := by
  have hd : 0 < d := by omega
  apply le_trans _ (gaps (k := depth d) (by unfold depth; omega) (show i.val < j.val from h))
  have l := (grid hd).1
  calc
    _ = 9/10 * (1 / (1000 * (d : ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left l (by norm_num)

/-- Two adjacent gaps expose a small three-phase combination. -/
theorem secondDifference {k i : ℕ} (hk : 2 ≤ k) (hi : k ≤ i) :
    (freq k (i+2) - freq k (i+1)) - (freq k (i+1) - freq k i) =
      81 * mesh (i+3) := by
  simp only [freq,speed,mesh,ite_eq_right (show ¬ i < k by omega),
    ite_eq_right (show ¬ i+1 < k by omega),ite_eq_right (show ¬ i+2 < k by omega),
    ite_eq_right (show i ≠ 0 by omega),ite_eq_right (show i+1 ≠ 0 by omega),
    ite_eq_right (show i+2 ≠ 0 by omega)]
  push_cast
  simp only [pow_succ]
  ring
end
end DeepThought.SpacedPhase
