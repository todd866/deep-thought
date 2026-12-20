import MomentRoute
noncomputable section
namespace DeepThought.MomentFeedback
open AlignedTail EchoMoments MomentWidth MomentFreedom MomentAccess MomentRoute

inductive Policy : ℕ → Type where
  | stop {t} (answer : Bool) : Policy t
  | read {t} (next : ℝ → Policy t) : Policy t
  | act {t} (F : Bank → Bank) (locality : Depth 1 F) (next : Policy t) : Policy (t+1)

def Run (ε : ℝ) : {t : ℕ} → Policy t → Bank → List ℝ → Bool → Prop
  | _, .stop a, _, ys, z => ys = [] ∧ z = a
  | _, .read next, c, ys, z =>
    ∃ y rest, ys = y :: rest ∧ |y - moment c 0| ≤ ε ∧ Run ε (next y) c rest z
  | _, .act F _ next, c, ys, z => Run ε next (F c) ys z

def Mask (r : ℕ) (ε : ℝ) :=
  ∀ a : Bank, bounded a → ∃ y : ℝ, ∀ b : Bank, bounded b →
    (∀ j < r, a j = b j) → |y - moment b 0| ≤ ε

theorem first : Mask 1 (1/24) := by
  intro a _
  refine ⟨a 0,fun b hb e => ?_⟩
  rw [e 0 (by omega),abs_sub_comm]
  exact noiseFloor hb

theorem deep (r : ℕ) : Mask r (2*(25/24)*x r) := by
  intro a ha
  exact ⟨moment a 0,fun _ hb e => localLimit r ha hb e⟩

theorem common {r t : ℕ} {ε : ℝ} (mask : Mask r ε) (p : Policy t)
    (a : Bank) (ha : bounded a) :
    ∃ ys z, ∀ b : Bank, bounded b → (∀ j < t+r, a j = b j) → Run ε p b ys z := by
  induction p generalizing a with
  | stop ans => exact ⟨[],ans,fun _ _ _ => by simp [Run]⟩
  | read next ih =>
    obtain ⟨y,hy⟩ := mask a ha
    obtain ⟨ys,z,h⟩ := ih y a ha
    refine ⟨y::ys,z,fun b hb e => ?_⟩
    rw [Run]
    exact ⟨y,ys,rfl,hy b hb (fun j hj => e j (by omega)),h b hb e⟩
  | act F hf next ih =>
    obtain ⟨ys,z,h⟩ := ih (F a) (hf.1 _ ha)
    refine ⟨ys,z,fun b hb e => ?_⟩
    rw [Run]
    exact h _ (hf.1 _ hb) (fun j hj => hf.2 _ _ j (fun i hi => e i (by omega)))

theorem entireTail {r t : ℕ} {ε : ℝ} (mask : Mask r ε) (p : Policy t) (n : ℕ) :
    ∃ ys z, ∀ u : Bank, bounded u → ∃ c : Bank, bounded c ∧
      (∀ i ≤ n, moment c i = 0) ∧ Run ε p c ys z ∧ ∀ j ≥ t+r+(n+1), c j = u j := by
  obtain ⟨ys,z,h⟩ := common mask p (fun _ => 0) (by intro; norm_num)
  refine ⟨ys,z,fun u hu => ?_⟩
  obtain ⟨a,ha,v,w⟩ := freeZero n (fun j => u (j+(t+r))) (fun j => hu _)
  have hb : bounded (pad (t+r) a) := by
    intro j; unfold pad; split
    · norm_num
    · exact ha _
  refine ⟨pad (t+r) a,hb,?_,h _ hb (by intro j hj; simp [pad,hj]),?_⟩
  · intro i hi; rw [shifted _ _ ha,v i hi,mul_zero]
  · intro j hj
    rw [pad,if_neg (by omega),w _ (by omega),Nat.sub_add_cancel (by omega)]

open Filter Topology

theorem everyNoise {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℕ, ∀ (t : ℕ) (p : Policy t) (n : ℕ),
      ∃ ys z, ∀ u : Bank, bounded u → ∃ c : Bank, bounded c ∧
        (∀ i ≤ n, moment c i = 0) ∧ Run ε p c ys z ∧
          ∀ j ≥ t+r+(n+1), c j = u j := by
  have hz : Tendsto x atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have lim : Tendsto (fun r => 2*(25/24)*x r) atTop (𝓝 0) := by
    simpa using hz.const_mul (2*(25/24))
  obtain ⟨r,hr⟩ := (lim.eventually (gt_mem_nhds he)).exists
  have mask : Mask r ε := by
    intro a ha
    obtain ⟨y,h⟩ := deep r a ha
    exact ⟨y,fun b hb e => (h b hb e).trans (le_of_lt hr)⟩
  exact ⟨r,fun _ p => entireTail mask p⟩

def Correct {t : ℕ} (p : Policy t) (k : ℕ) :=
  ∀ c, bounded c → |c k| = 1 → ∀ ys z, Run (1/24) p c ys z → (z = true ↔ 0 < c k)

theorem adaptiveLower {t k : ℕ} {p : Policy t} (ok : Correct p k) : k ≤ t := by
  by_contra! lt
  have ha : bounded (fun _ => 1) := by intro; norm_num
  let b : Bank := fun j => if j = k then -1 else 1
  have hb : bounded b := by intro j; unfold b; split <;> norm_num
  obtain ⟨ys,z,h⟩ := common first p _ ha
  have u := ok _ ha (by norm_num) ys z (h _ ha (by intros; rfl))
  have v := ok b hb (by simp [b]) ys z (h b hb (by intro j hj; simp [b,show j ≠ k by omega]))
  have bad := v.mp (u.mpr (by norm_num))
  norm_num [b] at bad

def travel : (k : ℕ) → Policy k
  | 0 => .read (fun y => .stop (decide (0 < y)))
  | k+1 => .act (step k) (adjacent k) (travel k)

theorem adaptiveUpper (k : ℕ) : Correct (travel k) k := by
  induction k with
  | zero =>
    intro c hc bit ys z h
    rw [travel,Run] at h
    obtain ⟨y,rest,_,e,g⟩ := h
    rw [Run] at g
    rw [g.2,decide_eq_true_eq]
    have a := success 0 c hc bit (y - moment c 0) (by linarith)
    simpa [route] using a
  | succ k ih =>
    intro c hc bit ys z h
    rw [travel,Run] at h
    simpa [step] using ih (step k c) ((adjacent k).1 c hc)
      (by simpa [step] using bit) ys z h

end DeepThought.MomentFeedback
