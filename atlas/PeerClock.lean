import PhaseCrossing
namespace DeepThought.PeerClock
open Real Finset DeepThought.SineClock DeepThought.PhaseCrossing Filter Topology
noncomputable section
variable {I : Type} [Fintype I] [Nonempty I]

def mean (v : I → ℝ) := (∑ i, v i) / Fintype.card I
def centered (v : I → ℝ) (i : I) := v i - mean v
def wrap (x : ℝ) := x - (round (x/(2*π)) : ℝ)*(2*π)
def feedback (x : I → ℝ) (i : I) := mean (fun j => wrap (x j - x i))
def signal (x : I → ℝ) (i : I) := x i + feedback x i
def offset (v w : I → ℝ) (t : ℝ) (i : I) :=
  centered w i + exp (-t) * (centered v i - centered w i)
def path (v w : I → ℝ) (b : I → ℕ) (t : ℝ) (i : I) :=
  offset v w t i + b i * (2*π) + t * mean w
def narrow (v : I → ℝ) := ∀ i j, |v i - v j| < π

theorem unroll {x : ℝ} (h : |x| < π) (k : ℤ) :
    wrap (x + k*(2*π)) = x := by
  have hp := pi_pos
  have r : round (x / (2*π)) = 0 := by
    rw [round_eq_zero_iff]
    rw [abs_lt] at h
    exact ⟨(le_div_iff₀ (by positivity)).mpr (by linarith),
      (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩
  unfold wrap
  rw [add_div,mul_div_cancel_right₀ _ (by positivity),round_add_intCast,r]
  simp

theorem zeroMean (v : I → ℝ) : ∑ i, centered v i = 0 := by
  have z : (Fintype.card I : ℝ) ≠ 0 := by positivity
  simp [centered,mean,Finset.sum_sub_distrib]
  field_simp
  ring

omit [Nonempty I] in
theorem stays {v w : I → ℝ} (a : narrow v) (d : narrow w)
    {t : ℝ} (ht : 0 ≤ t) : narrow (offset v w t) := by
  intro i j
  have l := abs_lt.mp (a i j)
  have u := abs_lt.mp (d i j)
  have pos := exp_pos (-t)
  have r : 0 ≤ 1 - exp (-t) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  unfold offset centered
  rw [abs_lt]
  constructor <;> nlinarith [mul_lt_mul_of_pos_left l.1 pos,mul_lt_mul_of_pos_left l.2 pos,
    mul_le_mul_of_nonneg_left u.1.le r,mul_le_mul_of_nonneg_left u.2.le r]

omit [Nonempty I] in
theorem message {v w : I → ℝ} (a : narrow v) (d : narrow w)
    (b : I → ℕ) {t : ℝ} (ht : 0 ≤ t) (i j : I) :
    wrap (path v w b t j - path v w b t i) =
      offset v w t j - offset v w t i := by
  convert unroll (stays a d ht j i) ((b j : ℤ) - b i) using 2
  unfold path
  push_cast
  ring

theorem offsetSum (v w : I → ℝ) (t : ℝ) : ∑ j, offset v w t j = 0 := by
  simp only [offset,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,zeroMean]
  ring

theorem cancels {v w : I → ℝ} (a : narrow v) (d : narrow w)
    (b : I → ℕ) {t : ℝ} (ht : 0 ≤ t) (i : I) :
    feedback (path v w b t) i = -offset v w t i := by
  have zero := offsetSum v w t
  have nz : (Fintype.card I : ℝ) ≠ 0 := by positivity
  simp only [feedback,mean,message a d b ht i,Finset.sum_sub_distrib,zero,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  field_simp
  ring

theorem autonomous {v w : I → ℝ} (a : narrow v) (d : narrow w)
    (b : I → ℕ) {t : ℝ} (ht : 0 ≤ t) (i : I) :
    HasDerivAt (fun u => path v w b u i)
      (w i + feedback (path v w b t) i) t := by
  rw [cancels a d b ht]
  have h := (((((hasDerivAt_id' t).neg.exp).mul_const (centered v i - centered w i)).const_add
    (centered w i)).add_const ((b i : ℝ)*(2*π))).add ((hasDerivAt_id' t).mul_const (mean w))
  unfold path offset
  convert h using 1
  simp only [Pi.neg_apply,centered]
  ring

theorem collective {v w : I → ℝ} (a : narrow v) (d : narrow w)
    (b : I → ℕ) {t : ℝ} (ht : 0 ≤ t) (i : I) :
    signal (path v w b t) i = t * mean w + b i * (2*π) := by
  rw [signal,cancels a d b ht,path]
  ring

theorem smallOffset {v w : I → ℝ} (a : narrow v) (d : narrow w)
    {t : ℝ} (ht : 0 ≤ t) (i : I) : |offset v w t i| < π := by
  have zero := offsetSum v w t
  have l := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun j _ => (abs_lt.mp (stays a d ht i j)).1)
  have u := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun j _ => (abs_lt.mp (stays a d ht i j)).2)
  simp only [Finset.sum_sub_distrib,zero,sub_zero,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at l u
  have p : 0 < (Fintype.card I : ℝ) := by positivity
  exact abs_lt.mpr ⟨lt_of_mul_lt_mul_left l p.le,lt_of_mul_lt_mul_left u p.le⟩

theorem atCrossing {v w : I → ℝ} (a : narrow v) (d : narrow w)
    (b : I → ℕ) {t : ℝ} (ht : 0 ≤ t) (i : I) (p n : ℕ)
    (hit : t * mean w = n*(2*π)) :
    home p (path v w b t i) ↔ p ∣ n + b i := by
  apply sector
  rw [path,hit]
  push_cast
  convert smallOffset a d ht i using 2
  ring

theorem peerProgram {s : Finset ℕ} [Nonempty ↥s] (hs : ∀ p ∈ s, Nat.Prime p)
    {v w : ↥s → ℝ} (a : narrow v) (d : narrow w) (pos : 0 < mean w)
    (slot n : ℕ) :
    let b := fun i : ↥s => i.val - slot % i.val
    let t := n*(2*π) / mean w
    (∀ i : ↥s, home i.val (path v w b t i)) ↔ n ≡ slot [MOD ∏ p ∈ s, p] := by
  intro b t
  have ht : 0 ≤ t := by unfold t; positivity
  have hit : t * mean w = n*(2*π) := div_mul_cancel₀ _ pos.ne'
  rw [← program hs slot n (fun _ => 0)]
  constructor
  · intro h p hp
    rw [event]
    exact (atCrossing a d b ht ⟨p,hp⟩ p n hit).mp (h ⟨p,hp⟩)
  · intro h i
    rw [atCrossing a d b ht i i.val n hit]
    exact (event _ _ _ _).mp (h i.val i.property)

omit [Nonempty I] in
theorem sameMessages {v w : I → ℝ} (a : narrow v) (d : narrow w)
    (b r : I → ℕ) {t : ℝ} (ht : 0 ≤ t) (i j : I) :
    wrap (path v w b t j - path v w b t i) =
      wrap (path v w r t j - path v w r t i) := by
  exact (message a d b ht i j).trans (message a d r ht i j).symm

theorem phaseTrace {v w : I → ℝ} (a : narrow v) (d : narrow w)
    (b : I → ℕ) {t : ℝ} (ht : 0 ≤ t) (i : I) :
    wrap (signal (path v w b t) i) = wrap (t * mean w) := by
  rw [collective a d b ht]
  have z : (t * mean w + b i * (2*π)) / (2*π) =
      t * mean w / (2*π) + ((b i : ℤ) : ℝ) := by
    push_cast
    rw [add_div,mul_div_cancel_right₀ _ (by positivity)]
  unfold wrap
  rw [z,round_add_intCast]
  push_cast
  ring

omit [Nonempty I] in
theorem offsetLimit (v w : I → ℝ) (i : I) :
    Tendsto (fun t => offset v w t i) atTop (𝓝 (centered w i)) := by
  have h := (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const (centered v i - centered w i)
  simpa [Function.comp_def,offset] using h.const_add (centered w i)

theorem splitRecord {s : Finset ℕ} [Nonempty ↥s] (hs : ∀ p ∈ s, Nat.Prime p)
    {v w : ↥s → ℝ} (a : narrow v) (d : narrow w) (pos : 0 < mean w)
    (k l : ℕ) (diff : ¬ k ≡ l [MOD ∏ p ∈ s, p]) :
    let b := fun i : ↥s => i.val - k % i.val
    let r := fun i : ↥s => i.val - l % i.val
    let u := k*(2*π) / mean w
    (∀ t ≥ 0, ∀ i j, wrap (path v w b t j - path v w b t i) =
      wrap (path v w r t j - path v w r t i)) ∧
    (∀ i, home i.val (path v w b u i)) ∧ ¬ (∀ i, home i.val (path v w r u i)) := by
  intro b r u
  exact ⟨fun _ ht => sameMessages a d b r ht,
    (peerProgram hs a d pos k k).mpr (Nat.ModEq.refl k),
    fun h => diff ((peerProgram hs a d pos l k).mp h)⟩
end
end DeepThought.PeerClock
