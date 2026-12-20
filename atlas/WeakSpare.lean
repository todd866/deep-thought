import PhaseErasure
import RepairBudget

namespace DeepThought.WeakSpare
open Complex Filter DeepThought.Erasure DeepThought.OneSpare DeepThought.RepairBudget
open DeepThought.PhaseErasure DeepThought.ClockPrecision DeepThought.CollectiveRead
open DeepThought.SparseEar DeepThought.RealRead DeepThought.RealRings
noncomputable section

theorem physical (m : ℕ) :
    ∃ z w : Phases ℕ, ∃ b c : ℝ, 0 < c ∧
      ∀ t, value (CollectiveRead.coeff z) b t - value (CollectiveRead.coeff w) 0 t =
        c * checkAt m t := by
  obtain ⟨c,h,z,w,e⟩ := realise (pulse m)
  refine ⟨z,w,c*(pulse m).2,c,h,?_⟩
  intro t
  have eq : CollectiveRead.coeff z - CollectiveRead.coeff w =
      (fun j => (c:ℂ)*pad (pulse m).1 j) := funext e
  rw [← scalar]
  unfold value
  rw [← eq,subtract _ _ (finiteSignal z) (finiteSignal w),sub_re]
  ring

theorem fragile (L : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ m in atTop, ∃ z w : Phases ℕ, z ≠ w ∧ ∃ b c : ℝ, 0 < c ∧
      (∀ k, reading (CollectiveRead.coeff z) b k - reading (CollectiveRead.coeff w) 0 k =
        if k = m then c else 0) ∧
      ∀ t : ℝ, |t| ≤ 4^L →
        |value (CollectiveRead.coeff z) b t - value (CollectiveRead.coeff w) 0 t| < ε*c := by
  filter_upwards [uniform L ε he] with m hm
  obtain ⟨z,w,b,c,p,h⟩ := physical m
  have eq (k : ℕ) : reading (CollectiveRead.coeff z) b k - reading (CollectiveRead.coeff w) 0 k =
      if k = m then c else 0 := by
    simpa [delta,mul_ite,reading,value] using h (2^k/2)
  refine ⟨z,w,?_,b,c,p,eq,?_⟩
  · intro e
    have a := eq m
    have g := eq (m+1)
    simp [e,reading] at a g
    linarith
  · intro t ht
    rw [h,abs_mul,abs_of_pos p,mul_comm]
    exact mul_lt_mul_of_pos_right (hm t ht) p

end
end DeepThought.WeakSpare
