import PhaseRank

namespace DeepThought.PhaseFeedback
open Complex DeepThought.PhaseRank
noncomputable section
variable {n : ℕ}

def first (n : ℕ) : Space n →ₗ[ℝ] (Fin n → ℝ) where
  toFun z i := (z i).re
  map_add' := by intros; rfl
  map_smul' := by intros; funext i; simp [real_smul]

def radius (x : ℝ) := Real.sqrt (1-x^2)

theorem magnitude (z : Circle) : radius (z:ℂ).re = |(z:ℂ).im| := by
  have h : normSq (z:ℂ) = 1 := by simp [normSq_eq_norm_sq]
  rw [normSq_apply] at h
  rw [radius,show 1-(z:ℂ).re^2 = (z:ℂ).im^2 by nlinarith,Real.sqrt_sq_eq_abs]

def safe (x : ℝ) := if radius x = 0 then 1 else radius x

def scale (x : Fin n → ℝ) : ℝ :=
  (insert (1:ℝ) (Finset.univ.image (fun i => safe (x i)))).min' (by simp)

theorem positive (x : Fin n → ℝ) : 0 < scale x := by
  unfold scale
  apply (Finset.lt_min'_iff _ _).mpr
  intro y hy
  simp only [Finset.mem_insert,Finset.mem_image] at hy
  rcases hy with rfl|⟨i,_,rfl⟩
  · norm_num
  · unfold safe
    split
    · norm_num
    · exact lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm ‹_›)

def gain (x : Fin n → ℝ) (i : Fin n) := scale x / radius (x i)

theorem bounded (x : Fin n → ℝ) (i : Fin n) : 0 ≤ gain x i ∧ gain x i ≤ 1 := by
  have m : scale x ≤ safe (x i) :=
    Finset.min'_le _ _ (by simp)
  have p := positive x
  unfold gain
  by_cases h : radius (x i) = 0
  · simp [h]
  · have q : 0 < radius (x i) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h)
    exact ⟨div_nonneg p.le q.le,(div_le_one q).mpr (by simpa [safe,h] using m)⟩

def mix (x : Fin n → ℝ) : Space n →ₗ[ℝ] ℝ where
  toFun z := (∑ i, 2^i.val * (gain x i * (z i).im)) / 2^n
  map_add' := by intros; simp [mul_add,Finset.sum_add_distrib,add_div]
  map_smul' := by
    intro c z
    simp [real_smul,Finset.mul_sum,← mul_div_assoc,mul_comm,mul_left_comm,mul_assoc]

def total (d : Fin n → ℝ) := ∑ i, (2:ℝ)^i.val * d i

theorem separation (d : Fin n → ℝ) (hd : ∀ i, d i = 0 ∨ |d i| = 2) :
    |total d| ≤ 2*(2^n-1) ∧ ((∀ i, d i = 0) ∨ 2 ≤ |total d|) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    let b := fun i : Fin n => d i.castSucc
    obtain ⟨h,r⟩ := ih b (fun i => hd i.castSucc)
    have e : total d = total b + 2^n*d (Fin.last n) := by
      simp [total,Fin.sum_univ_castSucc,b]
    rw [e,pow_succ]
    have p : 0 < (2:ℝ)^n := by positivity
    rcases hd (Fin.last n) with z|z
    · rw [z,mul_zero,add_zero]
      refine ⟨by linarith,?_⟩
      rcases r with r|r
      · left
        intro i
        exact Fin.lastCases z (fun j => r j) i
      · exact Or.inr r
    · have q : |(2:ℝ)^n*d (Fin.last n)| = 2^n*2 := by rw [abs_mul,abs_of_pos p,z]
      have a := abs_add_le (total b) ((2:ℝ)^n*d (Fin.last n))
      have c := abs_sub_le (total b + (2:ℝ)^n*d (Fin.last n)) 0 (total b)
      simp only [sub_zero,zero_sub,abs_neg,add_sub_cancel_left] at c
      exact ⟨by linarith,Or.inr (by linarith)⟩

def level (x : Fin n → ℝ) := scale x / 2^n

theorem gap (u v : Torus n) (x : Fin n → ℝ)
    (hu : first n (coords u) = x) (hv : first n (coords v) = x) (hne : u ≠ v) :
    2 * level x ≤ |mix x (coords u) - mix x (coords v)| := by
  let d := fun i => ((u i:ℂ).im - (v i:ℂ).im) / radius (x i)
  have ux (i : Fin n) : (u i:ℂ).re = x i := congrFun hu i
  have vx (i : Fin n) : (v i:ℂ).re = x i := congrFun hv i
  have ru (i : Fin n) : radius (x i) = |(u i:ℂ).im| := by rw [← ux i,magnitude]
  have rv (i : Fin n) : radius (x i) = |(v i:ℂ).im| := by rw [← vx i,magnitude]
  have hd (i : Fin n) : d i = 0 ∨ |d i| = 2 := by
    rcases abs_eq_abs.mp ((ru i).symm.trans (rv i)) with e|e
    · left; simp [d,e]
    · by_cases h : (v i:ℂ).im = 0
      · left; simp [d,e,h]
      · right
        unfold d
        rw [rv,e,show -(v i:ℂ).im - (v i:ℂ).im = -2*(v i:ℂ).im by ring,
          abs_div,abs_mul,abs_abs]
        rw [mul_div_cancel_right₀ _ (abs_ne_zero.mpr h)]
        norm_num
  have a : 2 ≤ |total d| := by
    apply (separation d hd).2.resolve_left
    intro z
    apply hne
    funext i
    apply Circle.ext
    apply Complex.ext (by rw [ux,vx])
    rcases div_eq_zero_iff.mp (z i) with h|h
    · exact sub_eq_zero.mp h
    · have l := abs_eq_zero.mp ((ru i).symm.trans h)
      have r := abs_eq_zero.mp ((rv i).symm.trans h)
      exact l.trans r.symm
  have e : mix x (coords u) - mix x (coords v) = level x * total d := by
    change (∑ i, (2:ℝ)^i.val * (gain x i * (u i:ℂ).im)) / 2^n -
      (∑ i, (2:ℝ)^i.val * (gain x i * (v i:ℂ).im)) / 2^n = _
    rw [← sub_div,← Finset.sum_sub_distrib,Finset.sum_div,total,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold level gain d
    ring
  have p : 0 < level x := div_pos (positive x) (by positivity)
  rw [e,abs_mul,abs_of_pos p,mul_comm 2]
  exact mul_le_mul_of_nonneg_left a p.le

theorem recover (u v : Torus n) (x : Fin n → ℝ) (y : ℝ)
    (hu : first n (coords u) = x) (hv : first n (coords v) = x)
    (a : |mix x (coords u) - y| < level x)
    (b : |mix x (coords v) - y| < level x) : u = v := by
  by_contra h
  have e := gap u v x hu hv h
  rw [abs_lt] at a b
  rcases le_abs.mp e with l|l <;> linarith

def record (u : Torus n) :=
  let x := first n (coords u)
  (x,mix x (coords u))

theorem exactRead (n : ℕ) : Function.Injective (record (n:=n)) := by
  intro u v e
  have a : first n (coords u) = first n (coords v) := congrArg Prod.fst e
  have b := congrArg Prod.snd e
  simp only [record,a] at b
  have p : 0 < level (first n (coords v)) := div_pos (positive _) (by positivity)
  exact recover u v _ (mix (first n (coords v)) (coords v)) a rfl
    (by simpa [b] using p) (by simpa using p)

open scoped ComplexConjugate

def mirror (z : Circle) : Circle :=
  ⟨conj (z:ℂ),by
    change dist (conj (z:ℂ)) 0 = 1
    rw [dist_zero_right,norm_conj,Circle.norm_coe]⟩

theorem tie (u : Torus n) (i : Fin n) (hi : i.val = 0) (h : (u i:ℂ).im ≠ 0) :
    let x := first n (coords u)
    ∃ v : Torus n, u ≠ v ∧ first n (coords v) = x ∧
      ∃ y : ℝ, |mix x (coords u)-y| = level x ∧ |mix x (coords v)-y| = level x := by
  let x := first n (coords u)
  let v := Function.update u i (mirror (u i))
  have vi : v i = mirror (u i) := Function.update_self _ _ _
  have eq : (v i:ℂ).im = -(u i:ℂ).im := by rw [vi]; rfl
  have ne : u ≠ v := by
    intro e
    have a : (u i:ℂ).im = (v i:ℂ).im := by rw [e]
    exact h (by linarith)
  have b : first n (coords v) = x := by
    funext j
    change (v j:ℂ).re = (u j:ℂ).re
    by_cases k : j = i
    · subst j; rw [vi]; rfl
    · simp [v,k]
  let A := mix x (coords u)
  let B := mix x (coords v)
  have d : A-B = 2*(gain x i * (u i:ℂ).im)/2^n := by
    change (∑ j, (2:ℝ)^j.val * (gain x j * (u j:ℂ).im)) / 2^n -
      (∑ j, (2:ℝ)^j.val * (gain x j * (v j:ℂ).im)) / 2^n = _
    rw [← sub_div,← Finset.sum_sub_distrib,Finset.sum_eq_single i]
    · rw [hi,eq]; ring
    · intro j _ hj
      simp [v,hj]
    · simp
  have p := positive x
  have c : |A-B| = 2 * level x := by
    have r : radius (x i) = |(u i:ℂ).im| := magnitude _
    rw [d,abs_div,abs_mul,abs_mul,abs_of_nonneg (bounded x i).1,gain,r,
      div_mul_cancel₀ _ (abs_ne_zero.mpr h),abs_of_pos (by positivity : (0:ℝ) < 2^n)]
    unfold level
    norm_num
    ring
  refine ⟨v,ne,b,(A+B)/2,?_⟩
  change |A-(A+B)/2| = level x ∧ |B-(A+B)/2| = level x
  rw [show A-(A+B)/2 = (A-B)/2 by ring,show B-(A+B)/2 = -((A-B)/2) by ring,
    abs_neg,abs_div,c]
  norm_num

theorem gainBudget (x : Fin n → ℝ) :
    (∑ i, (2:ℝ)^i.val * gain x i / 2^n) < 1 := by
  rw [← Finset.sum_div,div_lt_iff₀ (by positivity : (0:ℝ) < 2^n),one_mul]
  have h : ∑ i : Fin n, (2:ℝ)^i.val = 2^n-1 := by
    rw [← Finset.sum_range (fun i => (2:ℝ)^i)]
    simpa [show (2:ℝ)-1 = 1 by norm_num] using geom_sum_mul (2:ℝ) n
  apply lt_of_le_of_lt _ (show (∑ i : Fin n, (2:ℝ)^i.val) < 2^n by linarith)
  exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (by positivity) (bounded x i).2

end
end DeepThought.PhaseFeedback
