import atlas.CutMachine

namespace DeepThought.CutSurvival
open DeepThought.CutMachine Filter Topology Finset
noncomputable section

-- Distance d from the forbidden vertex. A visit at either endpoint counts.
def safe (b : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 0
  | 0, _+1 => 1
  | n+1, d+1 => (safe b n d + b * safe b n (d+2)) / (b+1)

-- Uniform in the actual colours, before passing to distance coordinates.
def walk {C : Type} [DecidableEq C] [Fintype C] : ℕ → List C → ℝ
  | _, [] => 0
  | 0, _::_ => 1
  | n+1, a::l => (∑ c : C, walk n (move c (a::l))) / Fintype.card C

theorem radial {C : Type} [DecidableEq C] [Fintype C] (b : ℝ)
    (q : (Fintype.card C : ℝ) = b + 1) (n : ℕ) (l : List C) :
    walk n l = safe b n l.length := by
  induction n generalizing l with
  | zero => cases l <;> simp [walk,safe]
  | succ n ih =>
    cases l with
    | nil => simp [walk,safe]
    | cons a l =>
      rw [walk,List.length_cons,safe,q]
      have e (c : C) : walk n (move c (a::l)) =
          safe b n (l.length+2) + if c = a then
          safe b n l.length - safe b n (l.length+2) else 0 := by
        rw [ih]
        by_cases t : c = a <;> simp [move,t]
      simp_rw [e]
      rw [sum_add_distrib]
      simp only [sum_const,card_univ,nsmul_eq_mul,q,sum_ite_eq',mem_univ,ite_true]
      ring

def escape (b : ℝ) (d : ℕ) := 1 - (1 / b)^d

theorem harmonic {b : ℝ} (hb : 1 ≤ b) (d : ℕ) :
    (escape b d + b * escape b (d+2)) / (b+1) = escape b (d+1) := by
  have p : 0 < b := by linarith
  unfold escape
  rw [pow_add _ d 2,pow_succ _ d]
  generalize (1 / b) ^ d = x
  field_simp
  ring

theorem floor_bound {b : ℝ} (hb : 1 ≤ b) (n d : ℕ) :
    escape b d ≤ safe b n d := by
  have p : 0 < b := by linarith
  induction n generalizing d with
  | zero =>
    cases d with
    | zero => simp [safe,escape]
    | succ d => rw [safe]; exact sub_le_self _ (by positivity)
  | succ n ih =>
    cases d with
    | zero => simp [safe,escape]
    | succ d =>
      rw [safe,← harmonic hb d]
      exact div_le_div_of_nonneg_right
        (add_le_add (ih d) (mul_le_mul_of_nonneg_left (ih (d+2)) p.le)) (by positivity)

def base (b : ℝ) := 2 / (b+1)
def rate (b : ℝ) := (1 + b * (base b)^2) / ((b+1) * base b)

theorem rate_range {b : ℝ} (hb : 1 < b) : 0 < rate b ∧ rate b < 1 := by
  have p : 0 < b := by linarith
  unfold rate base
  constructor
  · positivity
  · rw [div_lt_iff₀ (by positivity)]
    field_simp
    nlinarith [sq_pos_of_pos (by linarith : 0 < b-1)]

theorem envelope {b : ℝ} (hb : 1 < b) (n d : ℕ) :
    safe b n d ≤ escape b d + (rate b)^n * (base b)^d := by
  have p : 0 < b := by linarith
  have u : 0 < base b := by unfold base; positivity
  have r := (rate_range hb).1
  induction n generalizing d with
  | zero =>
    cases d with
    | zero => norm_num [safe,escape]
    | succ d =>
      rw [safe,pow_zero,one_mul,escape]
      have h : 1 / b ≤ base b := by unfold base; field_simp; linarith
      linarith [pow_le_pow_left₀ (by positivity) h (d+1)]
  | succ n ih =>
    cases d with
    | zero => simp [safe,escape]; positivity
    | succ d =>
      rw [safe,← harmonic hb.le d]
      refine le_trans (div_le_div_of_nonneg_right
        (add_le_add (ih d) (mul_le_mul_of_nonneg_left (ih (d+2)) p.le))
        (by positivity : 0 ≤ b+1)) ?_
      apply le_of_eq
      rw [pow_succ (rate b),pow_add (base b) d 2,pow_succ (base b)]
      conv_rhs => arg 2; arg 1; arg 2; unfold rate
      field_simp
      ring

theorem survival {b : ℝ} (hb : 1 < b) (d : ℕ) :
    Tendsto (fun n => safe b n d) atTop (𝓝 (escape b d)) := by
  obtain ⟨p,lt⟩ := rate_range hb
  have e := (tendsto_pow_atTop_nhds_zero_of_lt_one p.le lt).mul_const (base b ^ d)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ (fun n =>
    floor_bound hb.le n d) (fun n => envelope hb n d)
  simpa using (tendsto_const_nhds (x := escape b d)).add e

-- On the line the only bounded harmonic solution with a zero at the
-- forbidden endpoint is zero. No asymptotic binomial estimate is needed.
theorem bounded_line (n d : ℕ) : 0 ≤ safe 1 n d ∧ safe 1 n d ≤ 1 := by
  induction n generalizing d with
  | zero => cases d <;> norm_num [safe]
  | succ n ih =>
    cases d with
    | zero => norm_num [safe]
    | succ d =>
      rw [safe]
      constructor <;> linarith [ih d,ih (d+2)]

theorem decreasing_line (n d : ℕ) : safe 1 (n+1) d ≤ safe 1 n d := by
  induction n generalizing d with
  | zero =>
    cases d with
    | zero => simp [safe]
    | succ d => simpa only [safe] using (bounded_line 1 (d+1)).2
  | succ n ih =>
    cases d with
    | zero => simp [safe]
    | succ d =>
      conv_lhs => rw [safe]
      conv_rhs => rw [safe]
      linarith [ih d,ih (d+2)]

theorem line (d : ℕ) : Tendsto (fun n => safe 1 n d) atTop (𝓝 0) := by
  let L (i : ℕ) := ⨅ n : ℕ, safe 1 n i
  have lim (i : ℕ) : Tendsto (fun n => safe 1 n i) atTop (𝓝 (L i)) := by
    exact tendsto_atTop_ciInf (antitone_nat_of_succ_le (fun n => decreasing_line n i))
      ⟨0,by rintro _ ⟨n,rfl⟩; exact (bounded_line n i).1⟩
  have recu (i : ℕ) : L (i+1) = (L i + L (i+2)) / (1+1) := by
    apply tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr (lim (i+1)))
    simpa only [Function.comp_def,safe,one_mul] using ((lim i).add (lim (i+2))).div_const (1+1)
  have lin (i : ℕ) : L i = i * L 1 := by
    induction i using Nat.twoStepInduction with
    | zero => simp [L,safe]
    | one => simp
    | more i a b => push_cast at b ⊢; linarith [recu i]
  have h : L 1 = 0 := by
    have a := ge_of_tendsto' (lim 1) (fun n => (bounded_line n 1).1)
    by_contra ne
    have t : 0 < L 1 := lt_of_le_of_ne a (Ne.symm ne)
    obtain ⟨k,hk⟩ := exists_nat_gt (1 / L 1)
    have high := (div_lt_iff₀ t).mp hk
    have low : L k ≤ 1 := le_of_tendsto' (lim k) (fun n => (bounded_line n k).2)
    rw [lin] at low
    exact high.not_ge low
  simpa only [lin d,h,mul_zero] using lim d

theorem all_degrees {b : ℝ} (hb : 1 ≤ b) (d : ℕ) :
    Tendsto (fun n => safe b n d) atTop (𝓝 (escape b d)) := by
  rcases eq_or_lt_of_le hb with h|h
  · subst b; simpa [escape] using line d
  exact survival h d

theorem one_pass {b : ℝ} (hb : 1 ≤ b) :
    Tendsto (fun n => safe b n 1 * safe b n 1) atTop (𝓝 ((1 - 1/b)^2)) := by
  simpa only [escape,pow_one,pow_two] using (all_degrees hb 1).mul (all_degrees hb 1)

theorem finite_risk {b : ℝ} (hb : 1 < b) (d : ℕ) :
    1 - escape b d = (1/b)^d ∧ 0 < 1 - escape b d := by
  have p : 0 < b := by linarith
  simp only [escape,sub_sub_cancel]
  exact ⟨trivial,by positivity⟩

-- Any rule that stops within k more moves has at best k+1 edges
-- of separation. The bound is attained on a straight outward path.
theorem best_within {b : ℝ} (hb : 1 < b) {d k : ℕ} (h : d ≤ k+1) :
    (1/b)^(k+1) ≤ 1 - escape b d := by
  rw [(finite_risk hb d).1]
  have p : 0 < b := by linarith
  exact pow_le_pow_of_le_one (by positivity) (by rw [div_le_iff₀ p]; linarith) h

-- First reach the upper depth K before going down to zero.
def reach (b : ℝ) (K : ℕ) : ℕ → ℕ → ℝ
  | 0, d => if d = K then 1 else 0
  | _+1, 0 => 0
  | n+1, d+1 => if d+1 = K then 1 else
      (reach b K n d + b * reach b K n (d+2)) / (b+1)

theorem reached {b : ℝ} {K : ℕ} (hk : 0 < K) (n : ℕ) :
    reach b K n K = 1 := by
  cases K with
  | zero => omega
  | succ K => cases n <;> simp [reach]

-- Until absorption the missing mass in the escape calculation bounds
-- the error of the two-boundary calculation, even for a very high K.
theorem bracket {b : ℝ} (hb : 1 < b) {K d : ℕ} (hk : 0 < K) (hd : d ≤ K) (n : ℕ) :
    0 ≤ escape b d - reach b K n d * escape b K ∧
    escape b d - reach b K n d * escape b K ≤ b^K * (safe b n d - escape b d) := by
  have pos : 0 < b := by linarith
  induction n generalizing d with
  | zero =>
    by_cases top : d = K
    · subst d
      rw [reached hk,one_mul,sub_self]
      exact ⟨le_rfl,mul_nonneg (by positivity) (sub_nonneg.mpr (floor_bound hb.le _ _))⟩
    cases d with
    | zero => simp [safe,escape,reach,top]
    | succ d =>
      rw [reach,ite_eq_right top,zero_mul,sub_zero,safe,escape,sub_sub_cancel]
      have small : (1/b)^(d+1) ≤ 1 :=
        pow_le_one₀ (by positivity) (by rw [div_le_iff₀ pos]; linarith)
      constructor
      · linarith
      · have e : 1 ≤ b^K * (1/b)^(d+1) := by
          rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
          exact pow_le_pow_right₀ hb.le hd
        linarith [show 0 < (1/b)^(d+1) by positivity]
  | succ n ih =>
    by_cases top : d = K
    · subst d
      rw [reached hk,one_mul,sub_self]
      exact ⟨le_rfl,mul_nonneg (by positivity) (sub_nonneg.mpr (floor_bound hb.le _ _))⟩
    cases d with
    | zero => simp [safe,escape,reach]
    | succ d =>
      obtain ⟨l,u⟩ := ih (d := d) (by omega)
      obtain ⟨m,v⟩ := ih (d := d+2) (by omega)
      rw [reach,ite_eq_right top,safe,← harmonic hb.le d]
      constructor
      · field_simp
        linarith [mul_nonneg pos.le m]
      · field_simp
        linarith [mul_le_mul_of_nonneg_left v pos.le]

theorem before_return {b : ℝ} (hb : 1 < b) {K d : ℕ} (hk : 0 < K) (hd : d ≤ K) :
    Tendsto (fun n => reach b K n d) atTop (𝓝 (escape b d / escape b K)) := by
  have p : 0 < b := by linarith
  have nz : escape b K ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ (by positivity : 0 ≤ 1/b)
      (by rw [div_lt_iff₀ p]; linarith) hk.ne')).ne'
  have z : Tendsto (fun n => b^K * (safe b n d - escape b d)) atTop (𝓝 0) := by
    simpa using ((survival hb d).sub_const (escape b d)).const_mul (b^K)
  have lim := squeeze_zero (fun n => (bracket hb hk hd n).1)
    (fun n => (bracket hb hk hd n).2) z
  have fin := ((tendsto_const_nhds (x := escape b d)).sub lim).div_const (escape b K)
  simpa [mul_div_cancel_right₀ _ nz] using fin

end
end DeepThought.CutSurvival
