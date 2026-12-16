import OrbitCode

/-! Test the bottleneck from a finite scan alone. The decoder, sensor
and step spacing need no continuity, training or distribution assumptions. -/
namespace DeepThought.OrbitScan
open OrbitCode
noncomputable section

/-- Closed error intervals first intersect at half the reading separation. -/
theorem threshold (a b η : ℝ) :
    (∃ r : ℝ, |r - a| ≤ η ∧ |r - b| ≤ η) ↔ |a-b|/2 ≤ η := by
  constructor
  · rintro ⟨r,ra,rb⟩
    obtain ⟨al,ah⟩ := abs_le.mp ra
    obtain ⟨bl,bh⟩ := abs_le.mp rb
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),abs_le]
    constructor <;> linarith
  · intro near
    obtain ⟨lo,up⟩ := abs_le.mp ((div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mp near)
    refine ⟨(a+b)/2,?_,?_⟩ <;> rw [abs_le] <;> constructor <;> linarith

theorem cross (n : ℕ) (d : ℕ → ℝ) {M : ℝ} (m : 0 ≤ M)
    (endpoints : d n = -d 0)
    (step : ∀ i < n, |d (i+1) - d i| ≤ 2*M) :
    ∃ i ≤ n, |d i| ≤ M := by
  by_contra! away
  have same (i : ℕ) (hi : i ≤ n) : (M < d i ↔ M < d 0) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← ih (by omega)]
      have b := abs_le.mp (step i hi)
      constructor
      · intro p
        by_contra! q
        exact (away i (by omega)).not_ge (abs_le.mpr ⟨by linarith [b.2],q⟩)
      · intro p
        by_contra! q
        exact (away (i+1) hi).not_ge (abs_le.mpr ⟨by linarith [b.1],q⟩)
  have eq := same n le_rfl
  rw [endpoints] at eq
  rcases lt_abs.mp (away 0 (Nat.zero_le n)) with h|h
  · linarith [eq.mpr h]
  · linarith [eq.mp (by linarith)]

/-- Two tracks sampled on the same schedule, with the end labels exchanged. -/
theorem exchange (n : ℕ) (a b : ℕ → ℝ) {M : ℝ} (m : 0 ≤ M)
    (ab : a n = b 0) (ba : b n = a 0)
    (da : ∀ i < n, |a (i+1) - a i| ≤ M)
    (db : ∀ i < n, |b (i+1) - b i| ≤ M) :
    ∃ i ≤ n, ∃ r : ℝ, |r - a i| ≤ M/2 ∧ |r - b i| ≤ M/2 := by
  let d := fun i => a i - b i
  have e : d n = -d 0 := by simp only [d,ab,ba]; ring
  have step (i : ℕ) (hi : i < n) : |d (i+1) - d i| ≤ 2*M := by
    obtain ⟨al,ah⟩ := abs_le.mp (da i hi)
    obtain ⟨bl,bh⟩ := abs_le.mp (db i hi)
    unfold d
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨i,hi,near⟩ := cross n d m e step
  obtain ⟨lo,up⟩ := abs_le.mp near
  unfold d at lo up
  refine ⟨i,hi,(a i+b i)/2,?_,?_⟩ <;> rw [abs_le] <;> constructor <;> linarith

/-- There is a single ambiguous input before any decoder is selected. -/
theorem finite_loss (n : ℕ) (z : ℕ → Circle) (u : Circle → ℝ) {M : ℝ}
    (m : 0 ≤ M) (half : z n = -z 0)
    (row : ∀ i < n, |u (z (i+1)) - u (z i)| ≤ M)
    (opp : ∀ i < n, |u (-z (i+1)) - u (-z i)| ≤ M) :
    ∃ i ≤ n, ∃ r : ℝ, |r - u (z i)| ≤ M/2 ∧ |r - u (-z i)| ≤ M/2 ∧
      ∀ read : ℝ → ℂ, 1 ≤ dist (z i:ℂ) (read r) ∨
        1 ≤ dist ((-z i : Circle):ℂ) (read r) := by
  obtain ⟨i,hi,r,l,h⟩ := exchange n (fun i => u (z i)) (fun i => u (-z i))
    m (by rw [half]) (by rw [half,neg_neg]) row opp
  refine ⟨i,hi,r,l,h,fun read => ?_⟩
  have tri := dist_triangle (z i:ℂ) (read r) ((-z i : Circle):ℂ)
  rw [opposite,dist_comm (read r)] at tri
  by_contra! small
  linarith [small.1,small.2]

end
end DeepThought.OrbitScan
