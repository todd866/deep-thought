import ScatterBandCount

/-! Interleave adjacent three-pair constructions. Their supports lie on
opposite parities. Only the junction compares the two parities. -/
namespace DeepThought.ScatterTwin
open ScatterCube ScatterScans ScatterTriple ScatterTripleBudget ScatterSplit
open ScatterTolerance (μ barrier)
open ScatterShell (Pair mass)
noncomputable section

def one (p : Cube) (k : ℕ) (z : Circle) := triple p k (turnLoad p k) z

def twin (p : Cube) (k : ℕ) (z : Circle × Circle) : Pair :=
  (fun i => if i%2 = k%2 then (one p k z.1).1 i else (one p (k+1) z.2).1 i,
   fun i => if i%2 = k%2 then (one p k z.1).2 i else (one p (k+1) z.2).2 i)

theorem continuous_twin (p : Cube) (k : ℕ) : Continuous (twin p k) := by
  have c (j : ℕ) : Continuous (one p j) :=
    (continuous_triple p j).comp (continuous_const.prodMk continuous_id)
  unfold twin
  apply Continuous.prodMk <;> apply continuous_pi <;> intro i <;>
    by_cases eq : i%2 = k%2 <;> simp only [eq, ↓reduceIte]
  · exact (continuous_apply i).comp ((c k).fst.comp continuous_fst)
  · exact (continuous_apply i).comp ((c (k+1)).fst.comp continuous_snd)
  · exact (continuous_apply i).comp ((c k).snd.comp continuous_fst)
  · exact (continuous_apply i).comp ((c (k+1)).snd.comp continuous_snd)

def energy (v : Pair) (i : ℕ) : ℝ := (v.1 i)^2 + (v.2 i)^2

theorem original (p : Cube) (z : Circle) {k i : ℕ} (ne : i%2 ≠ k%2) :
    energy (one p k z) i = (μ p i)^2 := by
  have a : i ≠ k := by omega
  have b : i ≠ k+2 := by omega
  have c : i ≠ k+4 := by omega
  simp [energy, one, triple, a, b, c]

theorem balance (p : Cube) (k : ℕ) (z : Circle × Circle) (i : ℕ) :
    energy (twin p k z) i =
      energy (one p k z.1) i + energy (one p (k+1) z.2) i - (μ p i)^2 := by
  by_cases h : i%2 = k%2
  · rw [original p z.2 (k := k+1) (i := i) (by omega), add_sub_cancel_right]
    simp [energy, twin, h]
  · rw [original p z.1 h, add_comm, add_sub_cancel_right]
    simp [energy, twin, h]

theorem budget (p : Cube) (k : ℕ) (z : Circle × Circle) :
    twin p k z ∈ ScatterShell.shell (mass (μ p)) := by
  have a (j : ℕ) (u : Circle) : HasSum (energy (one p j u)) (mass (μ p)) := by
    have h := conserved (p := p) (k := j) ⟨(turn_pos p j).le, le_rfl⟩ u
    rw [← h.2.2]
    exact (Summable.hasSum h.1).add (Summable.hasSum h.2.1)
  have b : HasSum (fun i => (μ p i)^2) (mass (μ p)) :=
    Summable.hasSum (means_finite (ScatterCube.budget p).1.1)
  have tot : HasSum (energy (twin p k z)) (mass (μ p)) := by
    have h := ((a k z.1).add (a (k+1) z.2)).sub b
    rw [add_sub_cancel_right] at h
    exact h.congr_fun (balance p k z)
  unfold energy at tot
  have l : ScatterShell.Finite (twin p k z).1 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun _ => le_add_of_nonneg_right (sq_nonneg _)) tot.summable
  have r : ScatterShell.Finite (twin p k z).2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun _ => le_add_of_nonneg_left (sq_nonneg _)) tot.summable
  exact ⟨l, r, (Summable.tsum_add l r).symm.trans tot.tsum_eq⟩

theorem near (p : Cube) (k : ℕ) (z : Circle) (i : ℕ) (hi : i ≤ 1) :
    2 * |changeIn p (one p k z) i| ≤ low p k := by
  by_cases eq : i = k
  · subst i
    unfold one
    rw [(left (le_refl (turnLoad p k)) z).1, abs_neg, abs_of_pos (positive p _)]
    unfold low
    linarith [decay p (k+2), positive p (k+4)]
  · unfold one
    rw [(elsewhere p _ z eq (by omega) (by omega)).1, abs_zero, mul_zero]
    exact (low_pos p k).le

theorem measured (p : Cube) (k : ℕ) (z : Circle) (i : ℕ) :
    |changeIn p (one p k z) i + out (one p k z) i| ≤ low p k := by
  unfold one
  rw [scan ⟨(turn_pos p k).le, le_rfl⟩ z i, diff]
  have h := low_pos p k
  apply abs_le.mpr
  split_ifs <;> constructor <;> linarith

theorem fits {p : Cube} {k : ℕ} {δ : ℝ}
    (a : low p k ≤ δ) (b : low p (k+1) ≤ δ) (z : Circle × Circle) :
    put (seed p) (twin p k z) ∈ both p δ δ := by
  refine admit (budget p k z) (fun i => ?_) ?_ (fun i => ?_)
  · by_cases h : i%2 = k%2
    · simpa only [changeIn, out, twin, h, ↓reduceIte] using (measured p k z.1 i).trans a
    · simpa only [changeIn, out, twin, h, ↓reduceIte] using (measured p (k+1) z.2 i).trans b
  · have c (i : ℕ) (hi : i ≤ 1) : 2 * |changeIn p (twin p k z) i| ≤ δ := by
      by_cases h : i%2 = k%2
      · simpa only [changeIn, twin, h, ↓reduceIte] using (near p k z.1 i hi).trans a
      · simpa only [changeIn, twin, h, ↓reduceIte] using (near p (k+1) z.2 i hi).trans b
    exact (abs_add_le _ _).trans (by linarith [c 0 (by omega), c 1 le_rfl])
  · by_cases h : i%2 = k%2
    · have e : (i+2)%2 = k%2 := by omega
      simpa only [changeIn, out, twin, one, h, e, ↓reduceIte] using
        (second ⟨(turn_pos p k).le, le_rfl⟩ z.1 i).trans a
    · have e : (i+2)%2 ≠ k%2 := by omega
      simpa only [changeIn, out, twin, one, h, e, ↓reduceIte] using
        (second ⟨(turn_pos p (k+1)).le, le_rfl⟩ z.2 i).trans b

end
end DeepThought.ScatterTwin
