import MomentDecision
noncomputable section
namespace DeepThought.MomentCommit
open MomentTopology MomentDecision Set Filter Topology

theorem obstruction {X : Type} [TopologicalSpace X] {A B : Set X} {u : X}
    (ha : u ∈ closure A) (hb : u ∈ closure B) {F : X → Cube} (hf : Continuous F)
    (L : ℕ) (T : ℝ) : ¬ Adaptive L T (F '' A) (F '' B) := by
  intro ok
  exact Set.disjoint_left.mp (necessary ok) (mem_closure_image hf.continuousAt ha)
    (mem_closure_image hf.continuousAt hb)

theorem boundary {F : ℝ → Cube} (hf : Continuous F) (L : ℕ) (T : ℝ) :
    ¬ Adaptive L T (F '' Ioc 0 1) (F '' Ico (-1) 0) := by
  apply obstruction (u:=0) _ _ hf
  · rw [closure_Ioc (by norm_num)]; simp
  · rw [closure_Ico (by norm_num)]; simp

def den (n : ℕ) (x : ℝ) := 1 + ((2:ℝ)^n-1)*|x|
def amp (n : ℕ) (x : ℝ) := (2:ℝ)^n*x / den n x

theorem pos (n : ℕ) (x : ℝ) : 0 < den n x := by
  have h : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  unfold den
  exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by linarith) (abs_nonneg _))

theorem continuousAmp (n : ℕ) : Continuous (amp n) := by
  unfold amp
  exact (continuous_const.mul continuous_id').div (show Continuous (den n) by unfold den; fun_prop) (fun x => (pos n x).ne')

theorem magnitude (n : ℕ) (x : ℝ) : |amp n x| = 2^n*|x| / den n x := by
  rw [amp,abs_div,abs_mul,abs_of_pos (pos n x),abs_of_pos (by positivity : (0:ℝ)<2^n)]

theorem step (n : ℕ) (x : ℝ) : amp (n+1) x = 2*amp n x/(1+|amp n x|) := by
  rw [eq_div_iff (by positivity),magnitude,amp,amp]
  field_simp [(pos n x).ne',(pos (n+1) x).ne']
  unfold den
  ring

theorem recover (n : ℕ) (x : ℝ) :
    amp n x / ((2:ℝ)^n - (2^n-1)*|amp n x|) = x := by
  rw [magnitude,amp]
  have e : (2:ℝ)^n - (2^n-1)*(2^n*|x|/den n x) = 2^n / den n x := by
    field_simp [(pos n x).ne']; unfold den; ring
  rw [e]; field_simp [(pos n x).ne']

theorem reaches (n : ℕ) (x : ℝ) :
    1/2 < |amp n x| ↔ 1 < (2^n+1)*|x| := by
  rw [magnitude,lt_div_iff₀ (pos n x)]
  unfold den; constructor <;> intro <;> linarith

theorem sign (n : ℕ) (x : ℝ) : 0 < amp n x ↔ 0 < x := by
  rw [amp,lt_div_iff₀ (pos n x),zero_mul]
  exact mul_pos_iff_of_pos_left (by positivity)

theorem eventuallyStrong {x η : ℝ} (hx : x ≠ 0) (he : 0 ≤ η) (small : η < 1/2) :
    ∀ᶠ n in atTop, 2*η < |amp n x| := by
  have h : 0 < (1-2*η)*|x| := mul_pos (by linarith) (abs_pos.mpr hx)
  have lim := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  filter_upwards [lim.eventually (eventually_gt_atTop (2*η / ((1-2*η)*|x|)))] with n hn
  have u := (div_lt_iff₀ h).mp hn
  rw [magnitude,lt_div_iff₀ (pos n x)]
  unfold den
  nlinarith [mul_nonneg he (abs_nonneg x)]

def FitsPath (η x : ℝ) (y : ℕ → ℝ) := ∀ n, |y n - amp n x| ≤ η

theorem waitForSignal {x η : ℝ} (hx : x ≠ 0) (he : 0 ≤ η) (small : η < 1/2)
    {y : ℕ → ℝ} (fit : FitsPath η x y) :
    (∃ n, η < |y n|) ∧ ∀ n, η < |y n| → (0 < y n ↔ 0 < x) := by
  constructor
  · obtain ⟨n,h⟩ := (eventuallyStrong hx he small).exists
    exact ⟨n,by linarith [abs_sub_abs_le_abs_sub (amp n x) (y n),
      abs_sub_comm (amp n x) (y n),fit n]⟩
  intro n h
  rw [← sign n x]
  have e := abs_le.mp (fit n)
  rcases lt_abs.mp h with a|a <;> constructor <;> intro <;> linarith

def DecidableAtNoise (η : ℝ) :=
  ∀ x : ℝ, |x| ≤ 1 → x ≠ 0 → ∀ y, FitsPath η x y →
    ∃ N : ℕ, ∀ z : ℝ, |z| ≤ 1 → z ≠ 0 →
      (∀ n ≤ N, |y n - amp n z| ≤ η) → (0 < z ↔ 0 < x)

theorem threshold {η : ℝ} (he : 0 ≤ η) : DecidableAtNoise η ↔ η < 1/2 := by
  constructor
  · intro ok
    by_contra! large
    let y := fun n => amp n (1/2) - 1/2
    have h : FitsPath η (1/2) y := by
      intro n
      unfold y
      rw [abs_le]; constructor <;> linarith
    obtain ⟨N,cert⟩ := ok (1/2) (by norm_num) (by norm_num) y h
    let U := ⋂ n ∈ Finset.range (N+1), {z : ℝ | |y n - amp n z| < 1/2}
    have op : IsOpen U := by
      apply isOpen_biInter_finset
      intro n _
      exact isOpen_lt (continuous_const.sub (continuousAmp n)).abs continuous_const
    have hz : (0:ℝ) ∈ U := by
      apply mem_iInter₂.mpr
      intro n _
      change |y n - amp n 0| < 1/2
      have u : 0 < amp n (1/2) := (sign n _).mpr (by norm_num)
      have v : amp n (1/2) < 1 := by
        rw [amp,div_lt_iff₀ (pos n _)]
        unfold den; rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]; linarith
      have zero : amp n 0 = 0 := by simp [amp]
      unfold y; rw [zero,abs_lt]; constructor <;> linarith
    have cl : (0:ℝ) ∈ closure (Ico (-1:ℝ) 0) := by rw [closure_Ico (by norm_num)]; simp
    obtain ⟨z,hz',lo,hi⟩ := mem_closure_iff.mp cl U op hz
    have e := cert z (abs_le.mpr ⟨lo,by linarith⟩) hi.ne (fun n hn =>
      le_trans (le_of_lt (show |y n - amp n z| < 1/2 from
        mem_iInter₂.mp hz' n (Finset.mem_range.mpr (by omega)))) large)
    exact (not_lt.mpr hi.le) (e.mpr (by norm_num))
  intro small x _ hx y fit
  obtain ⟨⟨n,hn⟩,u⟩ := waitForSignal hx he small fit
  refine ⟨n,?_⟩
  intro z _ _ g
  have r := abs_le.mp (g n le_rfl)
  rw [← u n hn,← sign n z]
  rcases lt_abs.mp hn with h|h <;> constructor <;> intro <;> linarith

theorem noDeadline {η : ℝ} (he : 0 < η) (N : ℕ) :
    ∃ x ∈ Ioc (0:ℝ) 1, ∀ n ≤ N, |amp n x| < η ∧ |amp n (-x)| < η := by
  let U := ⋂ n ∈ Finset.range (N+1), {z : ℝ | |amp n z| < η}
  have op : IsOpen U := by
    apply isOpen_biInter_finset
    intro n _
    exact isOpen_lt (continuousAmp n).abs continuous_const
  have cl : (0:ℝ) ∈ closure (Ioc (0:ℝ) 1) := by rw [closure_Ioc (by norm_num)]; simp
  obtain ⟨x,h,hx⟩ := mem_closure_iff.mp cl U op (by simp [U,amp,he])
  refine ⟨x,hx,?_⟩
  intro n hn
  have p : |amp n x| < η := mem_iInter₂.mp h n (Finset.mem_range.mpr (by omega))
  exact ⟨p,by simpa [magnitude,den] using p⟩

end DeepThought.MomentCommit
