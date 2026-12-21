import ShortPeriods
namespace DeepThought.LocalPhaseRepair
open DeepThought.PhaseDeadline DeepThought.FastPhase DeepThought.ShortPeriods
noncomputable section

abbrev State (p : ℕ) := Fin (width p) → Circle1
def step (p : ℕ) : State p := fun j => (3^j.val : ℕ) • unit p
def code (p n : ℕ) : State p := n • step p
variable {p : ℕ}

theorem repeats (hp : 3 ≤ p) (n : ℕ) : code p (n % p) = code p n := by
  have z : p • step p = 0 := by
    funext j
    have t : p • unit p = 0 := anchor (by omega : 0 < p) (dvd_refl _)
    simp only [Pi.smul_apply,step,Pi.zero_apply]
    rw [smul_comm,t,smul_zero]
  unfold code
  conv_rhs => rw [← Nat.mod_add_div n p]
  rw [add_smul,mul_smul,smul_comm p,z,smul_zero,add_zero]

theorem separated (hp : 3 ≤ p) {a b : ℕ} (ha : a < p) (hb : b < p)
    (h : dist (code p a) (code p b) < 1/10) : a = b := by
  have half {u v : ℕ} (l : v ≤ u) (hu : u < p)
      (g : dist (code p u) (code p v) < 1/10) : u = v := by
    have dv : p ∣ u-v := by
      apply relativeBlock hp
      intro j hj
      have t := (dist_pi_lt_iff (by norm_num : (0:ℝ) < 1/10)).mp g ⟨j,hj⟩
      rw [rate,smul_add,add_sub_cancel_left]
      have eq : (u-v) • ((3^j : ℕ) • unit p) =
          u • ((3^j : ℕ) • unit p) - v • ((3^j : ℕ) • unit p) := by
        rw [eq_sub_iff_add_eq,← add_smul,Nat.sub_add_cancel l]
      rw [eq,← dist_eq_norm]
      exact t
    by_contra ne
    have := Nat.le_of_dvd (by omega : 0 < u-v) dv
    omega
  rcases le_total b a with l|l
  · exact half l ha h
  · rw [dist_comm] at h
    exact (half l hb h).symm

/-- Finite search over the p local phases. An unmatched observation gives zero. -/
def decode (x : State p) : ℕ := by
  classical
  exact if h : ∃ a < p, dist x (code p a) < 1/20 then Nat.find h else 0

theorem recover (hp : 3 ≤ p) {n : ℕ} {x : State p}
    (h : dist x (code p n) < 1/20) : decode x = n % p := by
  have t := h
  rw [← repeats hp n] at t
  have l := Nat.mod_lt n (by omega : 0 < p)
  have e : ∃ a < p, dist x (code p a) < 1/20 := ⟨_,l,t⟩
  classical
  unfold decode
  rw [dite_eq_left e]
  obtain ⟨b,c⟩ := Nat.find_spec e
  apply separated hp b l
  rw [dist_comm] at c
  linarith [dist_triangle (code p (Nat.find e)) x (code p (n % p))]

def advance (x : State p) : State p := code p (decode x) + step p

theorem tracking (hp : 3 ≤ p) (x : ℕ → State p) (start : ℕ)
    (init : dist (x 0) (code p start) < 1/20)
    (noise : ∀ t, dist (x (t+1)) (advance (x t)) < 1/20) (t : ℕ) :
    decode (x t) = (start + t) % p := by
  induction t with
  | zero => exact recover hp init
  | succ t ih =>
    apply recover hp
    have z := noise t
    rw [advance,ih,repeats hp,code] at z
    rw [code,← Nat.add_assoc,succ_nsmul]
    exact z

/-- The simultaneous zero event is exact even though the observed
phases need never equal any codeword. -/
theorem joint {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p ∧ 10 < p)
    (x : (p : ℕ) → ℕ → State p)
    (init : ∀ p ∈ s, dist (x p 0) (code p 0) < 1/20)
    (noise : ∀ p ∈ s, ∀ t, dist (x p (t+1)) (advance (x p t)) < 1/20)
    (t : ℕ) :
    (∀ p ∈ s, decode (x p t) = 0) ↔ (∏ p ∈ s, p) ∣ t := by
  have ok (p : ℕ) (h : p ∈ s) : decode (x p t) = t % p := by
    simpa using tracking (by have := (hs p h).2; omega : 3 ≤ p)
      (x p) 0 (init p h) (noise p h) t
  constructor
  · intro h
    have dv (p : ℕ) (hp : p ∈ s) : p ∣ t :=
      Nat.dvd_of_mod_eq_zero ((ok p hp).symm.trans (h p hp))
    have z := combine hs (dvd_mul_right 10 t)
      (fun p hp => dvd_mul_of_dvd_right (dv p hp) 10)
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 10) z
  · intro h p hp
    rw [ok p hp]
    exact Nat.mod_eq_zero_of_dvd (dvd_trans (Finset.dvd_prod_of_mem id hp) h)

theorem growth (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ 10 < p) :
    3^(∑ p ∈ s, width p) ≤ ∏ p ∈ s, p := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun p h => Nat.pow_log_le_self 3 (hs p h).1.ne_zero

def residual (x : State p) := x - code p (decode x)

theorem restore (x : State p) : advance x - step p + residual x = x := by
  unfold advance residual
  abel

theorem lossless : Function.Injective (fun x : State p => (advance x,residual x)) := by
  intro x y h
  have z := congrArg (fun v : State p × State p => v.1 - step p + v.2) h
  simpa only [restore] using z

/-- A split budget for perturbation and measurement/quantisation. -/
theorem splitBudget (hp : 3 ≤ p) (raw read : ℕ → State p)
    (init : dist (raw 0) (code p 0) < 1/40)
    (noise : ∀ t, dist (raw (t+1)) (advance (read t)) < 1/40)
    (sensor : ∀ t, dist (read t) (raw t) ≤ 1/40) (t : ℕ) :
    decode (read t) = t % p := by
  conv_rhs => rw [← Nat.zero_add t]
  apply tracking hp read 0
  · linarith [dist_triangle (read 0) (raw 0) (code p 0),sensor 0]
  · intro j
    linarith [dist_triangle (read (j+1)) (raw (j+1)) (advance (read j)),
      sensor (j+1),noise j]

theorem collapses (hp : 3 ≤ p) :
    ¬ Function.Injective (advance (p := p)) := by
  let x : State p := fun _ => unit 40
  have v : ‖unit 40‖ = 1/40 := by
    unfold unit
    rw [(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr (by norm_num)]
    norm_num
  have a : dist x (code p 0) < 1/20 := by
    apply (dist_pi_lt_iff (by norm_num)).mpr
    intro j
    simp [x,code,v]
    norm_num
  have b : dist (code p 0) (code p 0) < 1/20 := by simp
  have eq : advance x = advance (code p 0) := by
    rw [advance,advance,recover hp a,recover hp b]
  intro inj
  have w : 0 < width p := Nat.log_pos (by decide) hp
  have e : unit 40 = 0 := by simpa [x,code] using congrFun (inj eq) ⟨0,w⟩
  rw [e,norm_zero] at v
  norm_num at v
end
end DeepThought.LocalPhaseRepair
