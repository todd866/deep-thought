import ShortPeriods
namespace DeepThought.TickNoise
open DeepThought.PhaseDeadline DeepThought.FastPhase DeepThought.ShortPeriods
noncomputable section
variable {s : Finset ℕ}

def period (s : Finset ℕ) := 10 * ∏ p ∈ s, p
def channels (s : Finset ℕ) (P : Circle1 → Prop) :=
  P (unit 10) ∧ ∀ p ∈ s, ∀ j < width p, P (rate p j)

def fits (s : Finset ℕ) (n : ℕ) (read : Circle1 → Circle1) (e : ℝ) :=
  channels s (fun r => dist (n • r) (read r) ≤ e)

theorem unique (hs : ∀ p ∈ s, Nat.Prime p ∧ 10 < p)
    {n m : ℕ} (hn : n < period s) (hm : m < period s)
    {read : Circle1 → Circle1} {e : ℝ} (small : e < 1/20)
    (a : fits s n read e) (b : fits s m read e) : n = m := by
  have half {u v : ℕ} (l : v ≤ u) (hu : u < period s)
      (x : fits s u read e) (y : fits s v read e) : u = v := by
    have near (r : Circle1) (i : dist (u • r) (read r) ≤ e)
        (j : dist (v • r) (read r) ≤ e) : ‖(u-v) • r‖ < 1/10 := by
      have z : (u-v) • r = u • r - v • r := by
        rw [eq_sub_iff_add_eq,← add_smul,Nat.sub_add_cancel l]
      rw [z,← dist_eq_norm]
      linarith [dist_triangle_right (u • r) (v • r) (read r)]
    have h : hit s (u-v) := ⟨near _ x.1 y.1,fun p hp j hj =>
      near _ (x.2 p hp j hj) (y.2 p hp j hj)⟩
    have dv : period s ∣ u-v := (schedule hs).mp h
    by_contra ne
    have := Nat.le_of_dvd (by omega : 0 < u-v) dv
    omega
  rcases le_total m n with l|l
  · exact half l hn a b
  · exact (half l hm b a).symm

theorem commonShift (hs : ∀ p ∈ s, Nat.Prime p ∧ 10 < p) :
    ∃ n : ℕ, 0 < n ∧ n < period s ∧ period s ≤ 10*n ∧
      channels s (fun r => n • r = unit 10) := by
  let P := ∏ p ∈ s, p
  have pos : 0 < P := Finset.prod_pos fun p h => (hs p h).1.pos
  have co : Nat.Coprime 10 P := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    exact ((hs p hp).1.coprime_iff_not_dvd.mpr
      (fun h => (not_le_of_gt (hs p hp).2) (Nat.le_of_dvd (by decide) h))).symm
  let n := (Nat.chineseRemainder co 1 0).val
  have dv : P ∣ n := Nat.modEq_zero_iff_dvd.mp (Nat.chineseRemainder co 1 0).property.2
  have rem : n % 10 = 1 := (Nat.chineseRemainder co 1 0).property.1
  have np : 0 < n := by omega
  have t : n • unit 10 = unit 10 := by
    have z : 10 ∣ n-1 := by omega
    calc
      _ = (n-1+1) • unit 10 := by rw [Nat.sub_add_cancel np]
      _ = _ := by rw [add_smul,unit,anchor (by decide : 0 < 10) z,zero_add,one_smul]
  refine ⟨n,np,Nat.chineseRemainder_lt_mul co 1 0 (by decide) pos.ne',
    Nat.mul_le_mul_left 10 (Nat.le_of_dvd np dv),t,?_⟩
  intro p h j _
  have d : p ∣ n := dvd_trans (Finset.dvd_prod_of_mem id h) dv
  have z : n • unit p = 0 := anchor (hs p h).1.pos d
  rw [rate,smul_add,t,smul_comm n,z,smul_zero,add_zero]

theorem midpoint (hs : ∀ p ∈ s, Nat.Prime p ∧ 10 < p) :
    ∃ n : ℕ, 0 < n ∧ n < period s ∧
      fits s 0 (fun _ => unit 20) (1/20) ∧ fits s n (fun _ => unit 20) (1/20) := by
  obtain ⟨n,np,lt,_,h⟩ := commonShift hs
  have a : ‖unit 20‖ = 1/20 := by
    unfold unit
    rw [(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr (by norm_num)]
    norm_num
  have b : unit 10 - unit 20 = unit 20 := by
    unfold unit
    rw [← AddCircle.coe_sub]
    norm_num
  have r (x : Circle1) (hx : n • x = unit 10) : dist (n • x) (unit 20) ≤ 1/20 := by
    rw [hx,dist_eq_norm,b,a]
  refine ⟨n,np,lt,?_,r _ h.1,fun p hp j hj => r _ (h.2 p hp j hj)⟩
  simp [fits,channels,a]

theorem drift (hs : ∀ p ∈ s, Nat.Prime p ∧ 10 < p) :
    ∃ (n : ℕ) (δ : ℝ), 0 < n ∧ n < period s ∧ 0 < δ ∧
      δ * period s ≤ 1 ∧ channels s (fun r => n • (r - (↑δ : Circle1)) = 0) := by
  obtain ⟨n,np,lt,b,h⟩ := commonShift hs
  let δ := (1/10 : ℝ) / n
  have pos : (0 : ℝ) < n := by positivity
  have kill (x : Circle1) (hx : n • x = unit 10) :
      n • (x - (↑δ : Circle1)) = 0 := by
    rw [smul_sub,hx,← AddCircle.coe_nsmul,nsmul_eq_mul,sub_eq_zero,unit]
    norm_num [δ,mul_div_cancel₀ _ pos.ne']
  refine ⟨n,δ,np,lt,by unfold δ; positivity,?_,kill _ h.1,fun p hp j hj => kill _ (h.2 p hp j hj)⟩
  have v : (period s : ℝ) ≤ 10 * (n : ℝ) := by exact_mod_cast b
  unfold δ
  rw [div_mul_eq_mul_div,div_le_iff₀ pos]
  linarith

/-- Cancelling the reference preserves the prime product clock. -/
def relative (s : Finset ℕ) (n : ℕ) :=
  ∀ p ∈ s, ∀ j < width p, ‖n • rate p j - n • unit 10‖ < 1/10

theorem relativeSchedule (hs : ∀ p ∈ s, Nat.Prime p ∧ 10 < p) (n : ℕ) :
    relative s n ↔ (∏ p ∈ s, p) ∣ n := by
  constructor
  · intro h
    have primeDiv (p : ℕ) (hp : p ∈ s) : p ∣ n := by
      exact relativeBlock (by have := (hs p hp).2; omega) (h p hp)
    have t := combine hs (dvd_mul_right 10 n) (fun p h => dvd_mul_of_dvd_right (primeDiv p h) 10)
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 10) t
  · intro dv p hp j _
    have d := dvd_trans (Finset.dvd_prod_of_mem id hp) dv
    have z : n • unit p = 0 := anchor (hs p hp).1.pos d
    rw [rate,smul_add,smul_comm n (3^j : ℕ),z,smul_zero,add_zero,sub_self,norm_zero]
    norm_num

/-- A common displacement can change arbitrarily from tick to tick. -/
theorem offsetInvariant (hs : ∀ p ∈ s, Nat.Prime p ∧ 10 < p) (n : ℕ) (a : Circle1) :
    (∀ p ∈ s, ∀ j < width p, ‖(n • rate p j + a) - (n • unit 10 + a)‖ < 1/10) ↔
      (∏ p ∈ s, p) ∣ n := by
  simpa only [add_sub_add_right_eq_sub,relative] using relativeSchedule hs n

/-- Independent rate errors below 1/(20T) preserve the first hit
at threshold 1/20 for a full period T. -/
theorem safeDrift (hs : ∀ p ∈ s, Nat.Prime p ∧ 10 < p)
    (actual : Circle1 → Circle1)
    (err : channels s (fun r => (period s : ℝ) * ‖actual r - r‖ < 1/20))
    {n : ℕ} (np : 0 < n) (le : n ≤ period s) :
    channels s (fun r => ‖n • actual r‖ < 1/20) ↔ n = period s := by
  have close (r : Circle1) (h : (period s : ℝ) * ‖actual r - r‖ < 1/20) :
      ‖n • actual r - n • r‖ < 1/20 := by
    rw [← smul_sub]
    exact lt_of_le_of_lt norm_nsmul_le
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast le)
        (norm_nonneg _)) h)
  constructor
  · intro obs
    have back (r : Circle1) (h : (period s : ℝ) * ‖actual r - r‖ < 1/20)
        (a : ‖n • actual r‖ < 1/20) : ‖n • r‖ < 1/10 := by
      have b := norm_sub_le (n • actual r) (n • actual r - n • r)
      rw [sub_sub_cancel] at b
      linarith [close r h]
    have H : hit s n := ⟨back _ err.1 obs.1,fun p hp j l =>
      back _ (err.2 p hp j l) (obs.2 p hp j l)⟩
    exact le_antisymm le (Nat.le_of_dvd np ((schedule hs).mp H))
  · intro t
    have r : 10 ∣ n := t.symm ▸ (show 10 ∣ period s from dvd_mul_right _ _)
    have z : n • unit 10 = 0 := anchor (by decide : 0 < 10) r
    refine ⟨by simpa only [z,sub_zero] using close _ err.1,?_⟩
    intro p hp j l
    have d : p ∣ n := by rw [t]; exact dvd_trans (Finset.dvd_prod_of_mem id hp) (dvd_mul_left _ 10)
    simpa only [exactLocal (hs p hp).1.pos r d j,sub_zero] using close _ (err.2 p hp j l)
end
end DeepThought.TickNoise
