import Mathlib
import PhaseReturn

namespace DeepThought.ReferenceClock
open DeepThought.PhaseReturn
noncomputable section
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

def tick (a : ℝ) (k : ℕ) : Phase := k • (a : Phase)
def signal (z : ℝ) (k : ℕ) := z * (-1:ℝ)^k

theorem uniqueTime (a : ℝ) (ha : Irrational a) : Function.Injective (tick a) := by
  have nz (n : ℕ) (hn : n ≠ 0) : tick a n ≠ 0 := by
    unfold tick
    rw [← AddCircle.coe_nsmul, ne_eq, AddCircle.coe_eq_zero_iff]
    rintro ⟨m,hm⟩
    simp only [zsmul_eq_mul,mul_one,nsmul_eq_mul] at hm
    exact ha.natCast_mul hn ⟨(m : ℚ),by simpa using hm⟩
  intro i j h
  wlog hle : j ≤ i generalizing i j
  · exact (this h.symm (by omega)).symm
  by_contra e
  apply nz (i-j) (by omega)
  unfold tick at *
  suffices hh : (i-j) • (a : Phase) + j • (a : Phase) = 0 + j • (a : Phase) from add_right_cancel hh
  rw [← add_nsmul,Nat.sub_add_cancel hle,zero_add,h]

theorem exactClock (a : ℝ) (ha : Irrational a) :
    ∃ D : Phase → ℝ → ℝ, ∀ k z, D (tick a k) (signal z k) = z := by
  refine ⟨fun c x => x * (-1:ℝ)^(Function.invFun (tick a) c), fun k z => ?_⟩
  dsimp only
  rw [Function.leftInverse_invFun (uniqueTime a ha) k]
  simp [signal,mul_assoc,← mul_pow]

theorem nearOdd (a : ℝ) (ha : Irrational a) (U : Set Phase)
    (ho : IsOpen U) (h : 0 ∈ U) :
    ∃ k, tick a k ∈ U ∧ signal (-1) k = 1 := by
  obtain ⟨n,hn⟩ := reach ((2:ℕ) • a) (by simpa only [nsmul_eq_mul] using ha.natCast_mul (show (2:ℕ) ≠ 0 by decide)) (a : Phase) U ho ⟨0,h⟩
  refine ⟨n*2+1,?_,?_⟩
  · rw [AddCircle.coe_nsmul] at hn
    simpa [tick,add_nsmul,mul_smul,add_comm] using hn
  · rw [Nat.mul_comm n 2]
    norm_num [signal,pow_add,pow_mul]

theorem noisy (a : ℝ) (ha : Irrational a) (ε : ℝ) (he : 0 < ε)
    (D : Phase → ℝ → ℝ) :
    ∃ k z, (z = 1 ∨ z = -1) ∧ dist (tick a k) 0 < ε ∧
      1 ≤ |D 0 (signal z k) - z| := by
  obtain ⟨k,hk,hs⟩ := nearOdd a ha (Metric.ball 0 ε) Metric.isOpen_ball (Metric.mem_ball_self he)
  by_cases h : D 0 1 ≤ 0
  · refine ⟨0,1,Or.inl rfl,by simpa [tick] using he,?_⟩
    simp only [signal,pow_zero,mul_one]
    exact le_trans (by linarith) (neg_le_abs _)
  · refine ⟨k,-1,Or.inr rfl,hk,?_⟩
    rw [hs]
    exact le_trans (by linarith) (le_abs_self _)

theorem continuousLimit (a : ℝ) (ha : Irrational a)
    (D : Phase → ℝ → ℝ) (hd : Continuous fun c => D c 1) :
    ∃ k z, (z = 1 ∨ z = -1) ∧ 1 ≤ |D (tick a k) (signal z k) - z| := by
  by_cases h : D 0 1 ≤ 0
  · refine ⟨0,1,Or.inl rfl,?_⟩
    simp only [tick,zero_smul,signal,pow_zero,mul_one]
    exact le_trans (by linarith) (neg_le_abs _)
  · obtain ⟨k,hk,hs⟩ := nearOdd a ha {c | 0 < D c 1}
      (isOpen_lt continuous_const hd) (lt_of_not_ge h)
    change 0 < D (tick a k) 1 at hk
    refine ⟨k,-1,Or.inr rfl,?_⟩
    rw [hs]
    exact le_trans (by linarith) (le_abs_self _)

theorem matched (z : ℝ) (k : ℕ) :
    signal z k * signal 1 k = z := by simp [signal,mul_assoc,← mul_pow]

theorem wholeTrace (a : ℝ) (ha : Irrational a) (ε : ℝ) (he : 0 < ε) :
    ∃ d, ∀ k, signal (-1) (d+k) = signal 1 k ∧
      dist (tick a (d+k)) (tick a k) < ε := by
  obtain ⟨d,hd,hs⟩ := nearOdd a ha (Metric.ball 0 ε) Metric.isOpen_ball (Metric.mem_ball_self he)
  refine ⟨d,fun k => ⟨?_,?_⟩⟩
  · unfold signal at *
    rw [pow_add,← mul_assoc,hs]
  · change dist (tick a d) 0 < ε at hd
    unfold tick at *
    rw [add_nsmul,dist_comm,dist_add_self_right]
    simpa [dist_comm] using hd

theorem matchedError (z c : ℝ) (k : ℕ) (hz : |z| = 1) :
    |signal z k * c - z| = |c - signal 1 k| := by
  have e : signal z k * c - z = signal z k * (c - signal 1 k) := by
    rw [mul_sub,matched]
  rw [e,abs_mul]
  simp [signal,abs_mul,abs_pow,hz]

theorem baseline (z : ℝ) (hz : z = 1 ∨ z = -1) : |0 - z| = 1 := by
  rcases hz with rfl|rfl <;> norm_num

end
end DeepThought.ReferenceClock
