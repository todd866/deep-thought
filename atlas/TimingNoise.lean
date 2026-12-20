import TimingCode

namespace DeepThought.TimingNoise
open DeepThought.EnergyTail DeepThought.PhaseAction DeepThought.TimingCode
open DeepThought.StaggeredAction (tent)
open Filter Topology
noncomputable section

abbrev Word := ℕ → Bool
abbrev Trace := ℕ → unitInterval → ℝ
def peak (K k : ℕ) := amp (K+2*k+1)/16
def signal (K : ℕ) (u : Word) : Trace := fun k t =>
  if u k then peak K k * (2*tent t) else -(peak K k * (2*tent t))

theorem fromWave (N K : ℕ) (h : N ≤ K) (u : Word) (k : ℕ) (t : unitInterval) :
    signal K u k t = amp (K+2*k+1) *
      ((wave N K u (K+2*k+1) t - (t:ℝ)*turn N (K+2*k+1))/(2*Real.pi)) := by
  have a : offset K u (K+2*k+1) = if u k then 3/8 else -3/8 := by
    unfold offset
    rw [ite_eq_left (by omega),show (K+2*k+1-K)/2 = k by omega]
  simp only [wave,ContinuousMap.coe_mk,a,turn,Nat.sub_eq_zero_of_le
    (by omega : N ≤ K+2*k+1),pow_zero,signal,peak]
  split <;> field_simp [Real.pi_ne_zero] <;> ring

theorem atMid (K : ℕ) (u : Word) (k : ℕ) :
    signal K u k mid = if u k then peak K k else -peak K k := by
  unfold signal
  rw [show tent mid = 1/2 by norm_num [tent,mid]]
  split <;> ring

theorem envelope (K : ℕ) (u : Word) (k : ℕ) (t : unitInterval) :
    |signal K u k t| ≤ peak K k := by
  have hp : 0 ≤ peak K k := div_nonneg (pos _).le (by norm_num)
  have a : 0 ≤ (t:ℝ) := t.property.1
  have b : (t:ℝ) ≤ 1 := t.property.2
  have e : 0 ≤ tent t := le_min a (by linarith)
  have f : 2*tent t ≤ 1 := by unfold tent; rw [min_def]; split <;> linarith
  have r := mul_le_of_le_one_right hp f
  unfold signal
  split <;> simp only [abs_neg,abs_of_nonneg (mul_nonneg hp (by positivity : 0 ≤ 2*tent t))] <;> exact r

def fits (K : ℕ) (r : ℝ) (u : Word) (y : Trace) :=
  ∀ k t, |y k t - signal K u k t| ≤ r

theorem decode (K : ℕ) (r : ℝ) (u : Word) (y : Trace) (h : fits K r u y)
    (k : ℕ) (hk : r < peak K k) : (0 < y k mid) ↔ u k = true := by
  have a := h k mid
  rw [atMid,abs_le] at a
  cases e : u k <;> simp [e] at a ⊢ <;> linarith

theorem overlap (K : ℕ) (r : ℝ) (hr : 0 ≤ r) (u v : Word) :
    (∃ y, fits K r u y ∧ fits K r v y) ↔ ∀ k, r < peak K k → u k = v k := by
  constructor
  · rintro ⟨y,a,b⟩ k hk
    have e := (decode K r u y a k hk).symm.trans (decode K r v y b k hk)
    cases hu : u k <;> cases hv : v k <;> simp_all
  · intro h
    refine ⟨fun k t => if r < peak K k then signal K u k t else 0, ?_, ?_⟩
    · intro k t
      dsimp only
      split
      · simpa using hr
      · rw [zero_sub,abs_neg]; exact (envelope K u k t).trans (by linarith)
    · intro k t
      dsimp only
      split
      · next hk => simpa [signal,h k hk] using hr
      · rw [zero_sub,abs_neg]; exact (envelope K v k t).trans (by linarith)

theorem quarter (K k : ℕ) : peak K (k+1) = peak K k / 4 := by
  unfold peak amp
  rw [show K+2*(k+1)+1 = K+2*k+1+2 by omega,pow_add]
  ring

theorem cutoff (K : ℕ) (r : ℝ) (hr : 0 < r) :
    ∃ n : ℕ, ∀ k, r < peak K k ↔ k < n := by
  have ex : ∃ k, peak K k ≤ r := by
    obtain ⟨k,hk⟩ := (exists_pow_lt_of_lt_one (by linarith : 0 < 16*r)
      (by norm_num : (1/2:ℝ) < 1))
    have m : amp (K+2*k+1) ≤ (1/2:ℝ)^k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact ⟨k,by unfold peak; linarith⟩
  refine ⟨Nat.find ex,fun k => ?_⟩
  constructor
  · intro h
    by_contra! hn
    have m : peak K k ≤ peak K (Nat.find ex) := by
      unfold peak amp
      exact div_le_div_of_nonneg_right
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hn) K) 1)) (by norm_num)
    exact (not_lt.mpr (m.trans (Nat.find_spec ex))) h
  · intro hk
    exact lt_of_not_ge (Nat.find_min ex hk)

theorem oneMore (K n : ℕ) (r : ℝ) (h : r < 4 * peak K 0)
    (hn : ∀ k, r < peak K k ↔ k < n) :
    ∀ k, r / 4 < peak K k ↔ k < n + 1 := by
  rintro (_|k)
  · exact iff_of_true (by linarith) (Nat.zero_lt_succ _)
  · rw [quarter,div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ) < 4),hn,Nat.succ_lt_succ_iff]

theorem commonRecord (K : ℕ) (r : ℝ) (hr : 0 < r) :
    ∃ n : ℕ, ∀ u : Word, ∃ y : Trace, ∀ v : Word,
      fits K r v y ↔ ∀ k < n, u k = v k := by
  obtain ⟨n,hn⟩ := cutoff K r hr
  refine ⟨n,fun u => ⟨fun k t => if k < n then signal K u k t else 0, ?_⟩⟩
  have good (v : Word) (h : ∀ k < n, u k = v k) :
      fits K r v (fun k t => if k < n then signal K u k t else 0) := by
    intro k t
    dsimp only
    split
    · next hk => simpa [signal,h k hk] using hr.le
    · next hk =>
        rw [zero_sub,abs_neg]
        exact (envelope K v k t).trans (le_of_not_gt (mt (hn k).mp hk))
  intro v
  exact ⟨fun hv k hk => (overlap K r hr.le u v).mp
    ⟨_,good u (fun _ _ => rfl),hv⟩ k ((hn k).mpr hk), good v⟩

end
end DeepThought.TimingNoise
