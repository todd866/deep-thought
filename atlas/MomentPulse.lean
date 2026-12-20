import MomentDuplex
noncomputable section
namespace DeepThought.MomentPulse
open AlignedTail EchoMoments MomentRoute MomentCone MomentDuplex Real

-- Second coordinates are unwrapped phases. Only their sines are measured.
def sense (s : State) : Bank := fun j => sin (s.2 j)
def rate (k t : ℕ) (s : State) (j : ℕ) : ℝ :=
  if j ∈ band k (t+1) then tap k t (s.1,sense s) j else 0
def flow (k t : ℕ) (u : ℝ) (s : State) : State :=
  (s.1, fun j => s.2 j + u * rate k t s j)

theorem localRate (k t : ℕ) (s b : State) (j : ℕ)
    (h : ∀ i ∈ band j 1, agrees s b i) : rate k t s j = rate k t b j := by
  have e := h (src k j) (by simp [band,src]; split_ifs <;> omega)
  simp [rate,tap,sense,e.1,e.2]

theorem limited (k t : ℕ) (s : State) (ha : bounded s.1) :
    bounded (rate k t s) ∧ bounded (sense s) := by
  refine ⟨fun j => ?_,fun _ => abs_sin_le_one _⟩
  unfold rate tap
  split_ifs <;> first | apply ha | apply abs_sin_le_one | norm_num

theorem fixedRate (k t : ℕ) (u : ℝ) (s : State) (j : ℕ) :
    rate k t (flow k t u s) j = rate k t s j := by
  by_cases h : j ∈ band k (t+1)
  · by_cases ht : t = 0
    · simp [rate,ht,tap,flow]
    simp [rate,tap,ht,sense,flow,inner h]
  · simp [rate,h]

theorem dynamics (k t : ℕ) (s : State) (j : ℕ) (u : ℝ) :
    HasDerivAt (fun v => (flow k t v s).2 j) (rate k t (flow k t u s) j) u := by
  rw [fixedRate]
  simpa [flow] using (((hasDerivAt_id' u).mul_const (rate k t s j)).const_add (s.2 j))

theorem compose (k t : ℕ) (u v : ℝ) (s : State) :
    flow k t v (flow k t u s) = flow k t (u+v) s := by
  apply Prod.ext
  · rfl
  funext j
  simp only [flow]
  change s.2 j + u * rate k t s j + v * rate k t (flow k t u s) j = _
  rw [fixedRate]; ring

theorem inverse (k t : ℕ) (u : ℝ) (s : State) :
    flow k t (-u) (flow k t u s) = s := by
  rw [compose]; simp [flow]

def send (k : ℕ) : ℕ → State → State
  | 0 => id
  | t+1 => flow k t (π/2) ∘ send k t

def rewind (k : ℕ) : ℕ → State → State
  | 0 => id
  | t+1 => rewind k t ∘ flow k t (-(π/2))

private theorem unsend {f g r q : State → State} (inv : ∀ a, g (f a) = a)
    (s : State) (h : q (r s) = s) : (q ∘ g) ((f ∘ r) s) = s := by
  simp only [Function.comp_apply,inv,h]

theorem restored (k t : ℕ) (s : State) : rewind k t (send k t s) = s := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [send,rewind]
    exact unsend (f:=flow k t (π/2)) (g:=flow k t (-(π/2))) (r:=send k t)
      (q:=rewind k t) (inverse k t (π/2)) s ih

theorem quarter {x : ℝ} (h : |x| = 1) : sin (π/2*x) = x := by
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h with e|e <;> simp [e]

theorem phases (k t : ℕ) (a : Bank) (bit : |a k| = 1) (j : ℕ) :
    (send k (t+1) (blank a)).2 j = if j ∈ band k (t+1) then π/2*a k else 0 := by
  induction t generalizing j with
  | zero =>
    by_cases h : j ∈ band k (0+1)
    · have e : src k j = k := by have u := inner h; simp [band] at u; omega
      simp [send,flow,rate,tap,blank,h,e]
    · simp [send,flow,rate,blank,h]
  | succ t ih =>
    by_cases h : j ∈ band k (t+1+1)
    · have v := inner h
      by_cases g : j ∈ band k (t+1)
      · rw [send,Function.comp_apply]
        simp [flow,rate,tap,h,g,ih]
      · rw [send,Function.comp_apply]
        simp [flow,rate,tap,h,g,sense,ih,v,quarter bit]
    · have g : j ∉ band k (t+1) := by simp [band] at h ⊢; omega
      rw [send,Function.comp_apply]
      simp [flow,rate,h,g,ih]

theorem readout (k t : ℕ) (a : Bank) (bit : |a k| = 1) :
    moment (sense (send k (t+1) (blank a))) 0 = gain k (t+1)*a k := by
  have e : sense (send k (t+1) (blank a)) = fan k (t+1) a := by
    funext j
    unfold sense
    rw [phases k t a bit]
    split
    · rename_i h; rw [quarter bit,copies _ _ _ _ h]
    · rename_i h; simp [fan,spread,h]
  rw [e,signal]

theorem robustRead (k t : ℕ) (a : Bank) (bit : |a k| = 1) {err : ℝ}
    (small : |err| < gain k (t+1)) :
    0 < moment (sense (send k (t+1) (blank a))) 0 + err ↔ 0 < a k := by
  rw [readout k t a bit]
  rw [abs_lt] at small
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp bit with h|h <;>
    rw [h] <;> constructor <;> intro <;> linarith

end DeepThought.MomentPulse
