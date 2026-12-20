import MomentRecord
noncomputable section
namespace DeepThought.MomentShift
open MomentRecord
abbrev H := lp (fun _ : ℤ => ℝ) 2
def pulse (j : ℤ) (a : ℝ) : H := lp.single 2 j a

private theorem pos : 0 < (2:ENNReal).toReal := by norm_num

def shift (k : ℤ) (x : H) : H :=
  ⟨fun i => x (i-k), (memℓp_gen_iff pos).mpr (by
    have h := ((Equiv.addRight (-k)).hasSum_iff.mpr (lp.hasSum_norm pos x)).summable
    simpa [Function.comp_def,sub_eq_add_neg] using h)⟩

theorem reverse (k : ℤ) (x : H) : shift (-k) (shift k x) = x := by
  apply lp.ext; funext i
  change x (i - -k - k) = x i
  simp

theorem stable (k : ℤ) : Isometry (shift k) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  have h := (Equiv.addRight (-k)).hasSum_iff.mpr (lp.hasSum_norm pos (x-y))
  have e : ‖shift k x - shift k y‖ ^ (2:ENNReal).toReal = ‖x-y‖ ^ (2:ENNReal).toReal := by
    apply (lp.hasSum_norm pos (shift k x - shift k y)).unique
    change HasSum (fun i => ‖(x-y) (i-k)‖ ^ (2:ENNReal).toReal) _
    simpa only [Function.comp_def,Equiv.coe_addRight,sub_eq_add_neg] using h
  norm_num at e
  nlinarith [norm_nonneg (shift k x - shift k y),norm_nonneg (x-y)]

theorem travel (k j : ℤ) (a : ℝ) : shift k (pulse j a) = pulse (j+k) a := by
  apply lp.ext; funext i
  change (pulse j a) (i-k) = (pulse (j+k) a) i
  simp [pulse,lp.single_apply,Pi.single_apply,sub_eq_iff_eq_add]

theorem energy (j : ℤ) (a : ℝ) : ‖pulse j a‖ = |a| := by
  rw [pulse,lp.norm_single (by norm_num),Real.norm_eq_abs]

theorem separation (i j : ℤ) (a b : ℝ) :
    dist (pulse i a) (pulse j b) ^ 2 = a^2 - 2*(if i = j then b*a else 0) + b^2 := by
  rw [dist_eq_norm,norm_sub_sq_real,energy,energy,sq_abs,sq_abs]
  simp [pulse,lp.inner_single_left,lp.single_apply,Pi.single_apply,ite_mul]

def orbit (n : ℕ) := pulse n 1

theorem quiet : Rewind orbit 1 ∧ ∀ N, Writes orbit N (Real.sqrt 2 / 2) := by
  have e : orbit = fun n => (shift 1)^[n] (pulse 0 1) := by
    funext n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',← ih]
      simp [orbit,travel]
  refine ⟨by rw [e]; exact isometric (stable 1) _,fun N => (criterion _ _ _).mpr ?_⟩
  intro k hk _
  have d := separation 0 k 1 1
  have ne : (0:ℤ) ≠ k := by omega
  simp [ne] at d
  unfold orbit
  push_cast
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),dist_nonneg (x := pulse 0 1) (y := pulse k 1)]


def Reads (f : H → ℝ) (r : ℝ) :=
  ∀ i : ℤ, f (pulse i (-1)) ≤ -r ∧ r ≤ f (pulse i 1)

theorem optimal (r : ℝ) :
    (∃ f : H → ℝ, (∀ x y, |f x-f y| ≤ dist x y) ∧ Reads f r) ↔ r ≤ Real.sqrt 2 / 2 := by
  constructor
  · rintro ⟨f,h,hf⟩
    have b := (le_abs_self _).trans (h (pulse 0 1) (pulse 1 (-1)))
    have d := separation 0 1 1 (-1)
    norm_num at d
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2,(hf 0).2,(hf 1).1]
  · intro hr
    let S := Set.range (fun i : ℤ => pulse i (-1))
    refine ⟨fun x => Metric.infDist x S - r,?_,?_⟩
    · intro x y
      rw [sub_sub_sub_cancel_right,← Real.dist_eq]
      exact (Metric.lipschitz_infDist_pt S).dist_le_mul x y |>.trans (by simp)
    · intro i
      constructor
      · dsimp only
        rw [Metric.infDist_zero_of_mem (show pulse i (-1) ∈ S from ⟨i,rfl⟩)]
        simp
      · have bound : Real.sqrt 2 ≤ Metric.infDist (pulse i 1) S := by
          apply (Metric.le_infDist (show S.Nonempty from ⟨_,0,rfl⟩)).mpr
          rintro _ ⟨j,rfl⟩
          have e := separation i j 1 (-1)
          apply Real.sqrt_le_iff.mpr
          exact ⟨dist_nonneg,by rw [e]; split <;> norm_num⟩
        linarith

theorem linearBudget (w : H) (S : Finset ℤ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ S, r ≤ |inner ℝ (pulse i 1) w|) :
    S.card * r^2 ≤ ‖w‖^2 := by
  have e : HasSum (fun i => (w i)^2) (‖w‖^2) := by
    simpa using lp.hasSum_norm pos w
  rw [← e.tsum_eq]
  apply le_trans _ (e.summable.sum_le_tsum S (fun i _ => sq_nonneg _))
  rw [← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i hi
  have b : r ≤ |w i| := by simpa [pulse,lp.inner_single_left] using h i hi
  simpa using pow_le_pow_left₀ hr b 2


-- Any fixed finite set of linear measurements eventually admits a common
-- all-zero transcript for opposite signs under bounded coordinate noise.
theorem blind {d : ℕ} (w : Fin d → H) {ε : ℝ} (he : 0 < ε) (start : ℕ) :
    ∃ n : ℕ, start ≤ n ∧ ∀ j, |inner ℝ (pulse n 1) (w j)| ≤ ε ∧
        |inner ℝ (pulse n (-1)) (w j)| ≤ ε := by
  have tends (j : Fin d) : Filter.Tendsto (fun n : ℕ => (w j n)^2)
      Filter.atTop (nhds 0) := by
    have e : HasSum (fun i => (w j i)^2) (‖w j‖^2) := by
      simpa using lp.hasSum_norm pos (w j)
    exact (e.summable.comp_injective Nat.cast_injective).tendsto_atTop_zero
  have small : ∀ᶠ n : ℕ in Filter.atTop, ∀ j, (w j n)^2 < ε^2 :=
    Filter.eventually_all.mpr (fun j => (tends j).eventually (gt_mem_nhds (by positivity)))
  obtain ⟨n,hn,h⟩ := ((Filter.eventually_ge_atTop start).and small).exists
  refine ⟨n,hn,fun j => ?_⟩
  have b : |w j n| ≤ ε := by rw [abs_le]; constructor <;> nlinarith [h j]
  simpa [pulse,lp.inner_single_left] using b

end DeepThought.MomentShift
