import ClockPrecision

namespace DeepThought.EnergyTail
open Complex Filter Topology DeepThought.MovingBlindSpot DeepThought.ReturnClock
open DeepThought.RelativeClock DeepThought.ClockPrecision
noncomputable section

def amp (i : ℕ) : ℝ := (1/2:ℝ)^i
def ringState (i : ℕ) (d : ℝ) (z : ℂ) (k : Fin 4) := amp i * state d z k
def power (i : ℕ) (d : ℝ) (z : ℂ) := rate (ringState i d z) - 1
def report (i : ℕ) (d : ℝ) (z : ℂ) (m : ℤ) (j : Fin 4) :=
  let x := ringState i d z
  view (evolve (tick x m) x) (phase 4 j.val)

theorem pos (i : ℕ) : 0 < amp i := by unfold amp; positivity

theorem active (i : ℕ) (d : ℝ) (hd : 0 < d) (cap : d < 1) (z : ℂ) (hz : ‖z‖ = 1) :
    Aligned (ringState i d z) 1 2 ∧ ringState i d z 1 ≠ ringState i d z 2 := by
  obtain ⟨⟨h,q,hq,e⟩,ne⟩ := aligned d hd cap z hz
  have a := ofReal_ne_zero.mpr (pos i).ne'
  refine ⟨⟨mul_ne_zero a h,q,hq,?_⟩,fun eq => ne (mul_left_cancel₀ a eq)⟩
  unfold ringState
  rw [e]
  ring

theorem energy (i : ℕ) (d : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    power i d z = (1/4:ℝ)^i * (6+2*d^2) := by
  have e := sameRate d z hz
  unfold rate at e
  have s : (∑ k, normSq (state d z k)) = 6+2*d^2 := by linarith
  simp only [power,rate,ringState,map_mul,normSq_ofReal,← Finset.mul_sum,s]
  rw [amp,← mul_pow,show (1/2:ℝ)*(1/2) = 1/4 by norm_num]
  ring

theorem finite (d : ℝ) (z : Phases ℕ) :
    HasSum (fun i => power i d (z i).val) ((4/3)*(6+2*d^2)) := by
  have h := (hasSum_geometric_of_lt_one (r:=(1/4:ℝ)) (by norm_num) (by norm_num)).mul_right (6+2*d^2)
  convert h using 1
  · funext k
    exact energy k d _ (z k).property
  · ring

theorem scale (i : ℕ) (d : ℝ) (z : ℂ) (m : ℤ) (j : Fin 4) :
    report i d z m j = amp i * sample d z m j := by
  simp only [report,sample,sampled,flow,view,ringState,mul_assoc,Finset.mul_sum]

theorem budget (d : ℝ) (N : ℕ) :
    HasSum (fun k : ℕ => (2*d*amp (N+k))^2) ((1/4:ℝ)^N * (16/3*d^2)) := by
  have h := (hasSum_geometric_of_lt_one (r:=(1/4:ℝ)) (by norm_num) (by norm_num)).mul_left
    ((2*d)^2*(1/4:ℝ)^N)
  convert h using 1
  · funext k
    rw [mul_pow,amp,← pow_mul,Nat.mul_comm, pow_mul,
      show (1/2:ℝ)^2 = 1/4 by norm_num,pow_add]
    ring
  · ring

theorem tail (d B : ℝ) (hd : 0 < d) (hB : 0 < B) :
    ∃ N : ℕ, ∃ E : ℝ, E < B ∧ HasSum (fun k : ℕ => (2*d*amp (N+k))^2) E ∧
      ∃ Y : ℕ → ℤ → Fin 4 → ℂ, ∀ z : Phases ℕ, ∀ k m j, seen m j ≠ 1 →
        ‖report (N+k) d (z k).val m j - Y k m j‖ ≤ 2*d*amp (N+k) := by
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one (y:=(1/4:ℝ))
    (div_pos hB (by positivity : 0 < 16/3*d^2)) (by norm_num)
  refine ⟨N,_,(lt_div_iff₀ (by positivity)).mp hN, budget d N,
    fun k m j => report (N+k) d 0 m j,?_⟩
  intro z k m j hj
  simp only [scale]
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (pos _),mul_comm (2*d)]
  apply mul_le_mul_of_nonneg_left _ (pos _).le
  simpa [(z k).property] using upper d hd.le (z k).val 0 m j hj

theorem recur (k : ℕ) : seen (4*(k:ℤ)) 2 = -1 := by
  have h : phase 4 (4*(k:ℝ)) = 1 := by
    rw [phase,exp_eq_one_iff]
    refine ⟨k,?_⟩
    push_cast
    ring
  unfold seen
  push_cast
  rw [DeepThought.MovingBlindSpot.add,h,one_mul]
  simpa [seen] using witness

theorem repeated (i : ℕ) (d : ℝ) (z : ℂ) (k : ℕ) :
    report i d z (4*(k:ℤ)) 2 = amp i * (-2+2*d*z) := by
  rw [scale,response _ _ _ _ (by rw [recur]; norm_num),recur,base]
  ring

def finiteError (i : ℕ) (d : ℝ) (z : ℂ) (Y : ℕ → ℂ) :=
  Summable fun k : ℕ => ‖report i d z (4*(k:ℤ)) 2 - Y k‖^2

theorem history (i : ℕ) (d : ℝ) (hd : 0 < d) (z w : ℂ) (Y : ℕ → ℂ)
    (a : finiteError i d z Y) (b : finiteError i d w Y) : z = w := by
  let u := (amp i : ℂ) * (-2 + 2*d*z)
  let v := (amp i : ℂ) * (-2 + 2*d*w)
  unfold finiteError at a b
  simp only [repeated] at a b
  have lim : Tendsto (fun k => 2*(‖u - Y k‖^2 + ‖v - Y k‖^2)) atTop (𝓝 0) := by
    simpa using (a.tendsto_atTop_zero.add b.tendsto_atTop_zero).const_mul (2:ℝ)
  have le : ‖u-v‖^2 ≤ 0 := by
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds lim
    intro k
    have t := norm_sub_le (u-Y k) (v-Y k)
    rw [sub_sub_sub_cancel_right] at t
    nlinarith [sq_le_sq' (by linarith [norm_nonneg (u-v)] :
      -(‖u-Y k‖ + ‖v-Y k‖) ≤ ‖u-v‖) t, sq_nonneg (‖u-Y k‖-‖v-Y k‖)]
  have e : u = v := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))
  have eq := mul_left_cancel₀ (ofReal_ne_zero.mpr (pos i).ne') e
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr hd.ne'))
    (add_left_cancel eq)

/-- Sum of squared complex errors on M visits to the highest-gain site. -/
def cost (i M : ℕ) (d : ℝ) (z : ℂ) (Y : Fin M → ℂ) : ℝ :=
  ∑ k, ‖report i d z (4*(k.val:ℤ)) 2 - Y k‖^2

theorem window (i M : ℕ) (d B : ℝ) (hd : 0 < d) :
    (∃ Y : Fin M → ℂ, ∀ z : ℂ, ‖z‖ = 1 → cost i M d z Y ≤ B) ↔
      M * (2*d*amp i)^2 ≤ B := by
  have unit : ‖(amp i:ℂ) * (2*d)‖ = 2*d*amp i := by
    simp [abs_of_pos hd,abs_of_pos (pos i),mul_comm]
  constructor
  · rintro ⟨Y,h⟩
    have a := h 1 (by simp)
    have b := h (-1) (by simp)
    have low : ∑ _k : Fin M, 2*(2*d*amp i)^2 ≤ cost i M d 1 Y + cost i M d (-1) Y := by
      unfold cost
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro k _
      let u : ℂ := amp i * (-2 + 2*(d:ℂ)*1) - Y k
      let v : ℂ := amp i * (-2 + 2*(d:ℂ)*(-1)) - Y k
      have e : u-v = 2*((amp i:ℂ)*(2*d)) := by unfold u v; ring
      have tri := norm_sub_le u v
      rw [e,norm_mul,norm_ofNat,unit] at tri
      rw [repeated,repeated]
      change 2*(2*d*amp i)^2 ≤ ‖u‖^2 + ‖v‖^2
      have p : 0 < 2*d*amp i := by have := pos i; positivity
      nlinarith [sq_le_sq' (by linarith : -(‖u‖ + ‖v‖) ≤ 2*(2*d*amp i)) tri,
        sq_nonneg (‖u‖ - ‖v‖)]
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at low
    linarith
  · intro h
    refine ⟨fun _ => (amp i:ℂ)*(-2),?_⟩
    intro z hz
    have e : (amp i:ℂ)*(-2+2*d*z) - amp i*(-2) = (amp i:ℂ)*(2*d)*z := by ring
    simpa only [cost,repeated,e,norm_mul _ z,unit,hz,mul_one,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using h

end
end DeepThought.EnergyTail
