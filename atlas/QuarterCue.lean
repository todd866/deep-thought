import QuarterSpeed
import QuarterPrior

namespace DeepThought.QuarterCue
open DeepThought.QuarterCircle DeepThought.QuarterSpeed DeepThought.QuarterPrior Real
noncomputable section
variable {m k : ℕ} {r : ℝ}

def ramp (t : ℝ) := if t ≤ 0 then 0 else if 1 ≤ t then 1 else 3*t^2-2*t^3
def tag (j : Fin m) : ℝ := 2*π*j.val/m
def probe (i : Fin m) : ℝ := 2 + i.val + 1/2
def angle (j : Fin m) (b : Bool) (t : ℝ) :=
  tag j * (ramp t - ramp (t-1)) + if b then 2*π*ramp (t-2-j.val) else 0
def obs (r : ℝ) (j : Fin m) (b : Bool) (t : ℝ) := wheel r (angle j b t)
def inside (j : Fin m) (t : ℝ) := 0 < t-2-j.val ∧ t-2-j.val < 1

theorem separated (hr : 0 < r) {a b : ℝ} (h : a < b) (w : b-a < 2*π) :
    wheel r a ≠ wheel r b := by
  intro e
  have c := (wheelData r a).2.1
  have s := (wheelData r a).2.2.1
  rw [e, (wheelData r b).2.1] at c
  rw [e, (wheelData r b).2.2.1] at s
  have hc := mul_left_cancel₀ hr.ne' c
  have hs := mul_left_cancel₀ hr.ne' s
  have eq : cos (b-a) = 1 := by
    rw [cos_sub, hc, hs]
    nlinarith [sin_sq_add_cos_sq a]
  have p := sin_pos_of_pos_of_lt_pi (x := (b-a)/2) (by linarith) (by linarith)
  have d := cos_two_mul ((b-a)/2)
  rw [show 2*((b-a)/2) = b-a by ring, eq] at d
  nlinarith [sin_sq_add_cos_sq ((b-a)/2)]

theorem distinct (hr : 0 < r) : Function.Injective (fun j : Fin m => wheel r (tag j)) := by
  have ne (i j : Fin m) (lt : i.val < j.val) : wheel r (tag i) ≠ wheel r (tag j) := by
    have hm : (0:ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
    have hj : (j.val:ℝ) < m := by exact_mod_cast j.isLt
    apply separated hr
    · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by exact_mod_cast lt)
        (by positivity : 0 < 2*π)) hm
    · unfold tag
      rw [← sub_div, div_lt_iff₀ hm, ← mul_sub]
      exact mul_lt_mul_of_pos_left (by linarith [(Nat.cast_nonneg (α := ℝ) i.val)]) (by positivity)
  intro i j e
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact (ne i j h e).elim
  · exact Fin.ext h
  · exact (ne j i h e.symm).elim

theorem cue (r : ℝ) (j : Fin m) (b : Bool) : obs r j b 1 = wheel r (tag j) := by
  have h : (1:ℝ)-2-j.val ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) j.val]
  norm_num [obs, angle, ramp, h, show (-1:ℝ)-j.val ≤ 0 by linarith]

theorem quiet (r : ℝ) (j : Fin m) (t : ℝ) (h : ¬ inside j t) :
    obs r j false t = obs r j true t := by
  unfold inside at h
  by_cases a : t-2-j.val ≤ 0
  · simp [obs, angle, show ramp (t-2-j.val) = 0 by simp [ramp,a]]
  have g : 1 ≤ t-2-j.val := by grind
  have f (u : ℝ) (hu : 1 ≤ u) : ramp u = 1 := by simp [ramp,hu,show ¬ u ≤ 0 by linarith]
  have ht : 1 ≤ t-1 := by linarith [Nat.cast_nonneg (α := ℝ) j.val]
  simp [obs, angle, f _ g, f _ ht, f t (by linarith), (ends r).1]

theorem unique {i j : Fin m} {t : ℝ} (a : inside i t) (b : inside j t) : i = j := by
  unfold inside at *
  have h : i.val < j.val+1 := by exact_mod_cast (show (i.val:ℝ) < j.val+1 by linarith)
  have g : j.val < i.val+1 := by exact_mod_cast (show (j.val:ℝ) < i.val+1 by linarith)
  omega

theorem bound [NeZero m] (r : ℝ) (t : Fin k → ℝ) (d : (Fin k → M) → Bool) :
    hits (fun j : Fin m => fun b => d (fun i => obs r j b (t i))) ≤ m+k := by
  classical
  let slot (u : ℝ) : Fin m := if h : ∃ j : Fin m, inside j u then h.choose else 0
  apply fixed (obs r) slot _ t d
  intro j u ne
  apply quiet
  intro h
  have ex : ∃ i : Fin m, inside i u := ⟨j,h⟩
  apply ne
  simp only [slot, ex, ↓reduceDIte]
  exact unique ex.choose_spec h

def bit (r : ℝ) (A : M) : Bool := by
  classical
  exact decide (A = wheel r π)

theorem signal (hr : 0 < r) (j : Fin m) (b : Bool) (i : Fin m) :
    bit r (obs r j b (probe i)) = true ↔ b = true ∧ i = j := by
  have ht : 1 ≤ probe i - 1 := by unfold probe; linarith [Nat.cast_nonneg (α := ℝ) i.val]
  have f (u : ℝ) (hu : 1 ≤ u) : ramp u = 1 := by simp [ramp,hu,show ¬ u ≤ 0 by linarith]
  have base : obs r j false (probe i) = wheel r 0 := by
    simp [obs, angle, f _ ht, f (probe i) (by linarith)]
  have ne : wheel r 0 ≠ wheel r π := separated hr pi_pos (by linarith [pi_pos])
  have mid : probe i - 2 - i.val = 1/2 := by unfold probe; ring
  cases b
  · simp [bit, base, ne]
  by_cases e : i = j
  · subst j
    have h : ramp (probe i - 2 - i.val) = 1/2 := by rw [mid]; norm_num [ramp]
    simp [bit, obs, angle, f _ ht, f (probe i) (by linarith), h, show 2*π*2⁻¹ = π by ring]
  · have out : ¬ inside j (probe i) := fun a => e (unique (by unfold inside; rw [mid]; norm_num) a)
    rw [← quiet r j _ out]
    simp [bit, base, ne, e]

theorem sharp (hr : 0 < r) (s : Fin k ↪ Fin m) :
    hits (fun (j : Fin m) b => decide (∃ i, bit r (obs r j b (probe (s i))) = true)) = m+k :=
  attain (obs r) probe (bit r) (signal hr) s

theorem feedback [NeZero m] (hr : 0 < r) :
    ∃ which : M → Fin m, hits (fun (j : Fin m) b => bit r (obs r j b (probe (which (obs r j b 1))))) = 2*m := by
  refine ⟨Function.invFun (fun i : Fin m => wheel r (tag i)), ?_⟩
  apply adaptive (obs r) 1 probe _ (bit r)
  · intro j b
    rw [cue]
    exact Function.leftInverse_invFun (distinct hr) j
  · intro j b
    have h := signal hr j b j
    cases b <;> simp_all

/-- Even a perfect second observation cannot repair an ambiguous first cue. -/
theorem ambiguous (r : ℝ) {i j : Fin m} (ne : i ≠ j) (Y : M)
    (whenRead : M → ℝ) (decode : M → M → Bool) :
    ∃ q : Fin m, (q = i ∨ q = j) ∧
      ∃ b, decode Y (obs r q b (whenRead Y)) ≠ b := by
  have miss : ∃ q : Fin m, (q = i ∨ q = j) ∧ ¬ inside q (whenRead Y) := by
    by_cases h : inside i (whenRead Y)
    · exact ⟨j, Or.inr rfl, fun g => ne (unique h g)⟩
    · exact ⟨i, Or.inl rfl, h⟩
  obtain ⟨q, hq, h⟩ := miss
  refine ⟨q, hq, ?_⟩
  by_cases a : decode Y (obs r q false (whenRead Y)) = false
  · exact ⟨true, by rw [← quiet r q _ h, a]; decide⟩
  · exact ⟨false, a⟩

theorem continuousAngle (j : Fin m) (b : Bool) : Continuous (angle j b) := by
  have h : Continuous ramp := by
    unfold ramp
    refine Continuous.if_le (by fun_prop) ?_ (by fun_prop) (by fun_prop) ?_
    · refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_
      intro t e
      norm_num [← e]
    · intro t e
      norm_num [e]
  cases b <;> unfold angle <;> simp <;> fun_prop

theorem endpoints (j : Fin m) (b : Bool) :
    angle j b 0 = 0 ∧ angle j b (m+2) = if b then 2*π else 0 := by
  have hj : (j.val:ℝ)+1 ≤ m := by exact_mod_cast j.isLt
  have f (u : ℝ) (hu : 1 ≤ u) : ramp u = 1 := by simp [ramp,hu,show ¬ u ≤ 0 by linarith]
  have g (u : ℝ) (hu : u ≤ 0) : ramp u = 0 := by simp [ramp,hu]
  have hn := Nat.cast_nonneg (α := ℝ) j.val
  constructor
  · simp [angle, g 0 (by norm_num), g (-1) (by norm_num), g (-2-j.val) (by linarith)]
  · simp only [angle, f (m+2) (by linarith), f (m+2-1) (by linarith),
      f (m+2-2-j.val) (by linarith)]
    simp
end
end DeepThought.QuarterCue
