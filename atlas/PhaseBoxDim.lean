import PhaseFractal

namespace DeepThought.PhaseBoxDim
open DeepThought.PhaseFractal DeepThought.PhaseProbe DeepThought.PhaseWordFlow
open Filter Topology Real
noncomputable section

def costs (t : ℝ) : Set ℕ := {m | ∃ f : Word → Fin m,
  ∀ w v, f w = f v → dist (seed w) (seed v) ≤ exp (-t)}
def labels (t : ℝ) := sInf (costs t)
def rate (t : ℝ) := log (labels t) / t

/-- Each label gives one covering set. Overlapping sets are allowed in the converse. -/
theorem cover (t : ℝ) (m : ℕ) : m ∈ costs t ↔
    ∃ sets : Fin m → Set PhaseDriver.State,
      (∀ x ∈ Set.range seed, ∃ i, x ∈ sets i) ∧
      (∀ i, ∀ x ∈ sets i, ∀ y ∈ sets i, dist x y ≤ exp (-t)) := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨fun i => seed '' {w | f w = i},?_,?_⟩
    · rintro _ ⟨w,rfl⟩
      exact ⟨f w,w,rfl,rfl⟩
    · rintro i _ ⟨w,hw,rfl⟩ _ ⟨v,hv,rfl⟩
      exact hf w v (Eq.trans (show f w = i from hw) (show f v = i from hv).symm)
  · rintro ⟨sets,hc,hd⟩
    choose f hf using fun w => hc (seed w) ⟨w,rfl⟩
    exact ⟨f,fun w v e => hd (f w) _ (hf w) _ (by rw [e]; exact hf v)⟩

theorem available (t : ℝ) (k : ℕ) (h : t ≤ k * log 63) : 4^k ∈ costs t := by
  rw [← count]
  refine ⟨fun w => Fintype.equivFin _ (window k w),fun w v e => ?_⟩
  apply (diameter k w v ((Fintype.equivFin _).injective e)).trans
  have a : (1/63:ℝ)^k ≤ exp (-t) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,one_div,log_inv,log_exp]
    linarith
  linarith [exp_pos (-t)]

theorem feasible (t : ℝ) : labels t ∈ costs t := by
  have p : 0 < log 63 := log_pos (by norm_num)
  have h := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one (t/log 63))
  apply Nat.sInf_mem
  exact ⟨_, available t (⌊t/log 63⌋₊+1) (by push_cast; exact h.le)⟩

theorem necessary (t : ℝ) (k : ℕ) (h : log 600 + k * log 129 ≤ t) :
    4^k ≤ labels t := by
  obtain ⟨f,hf⟩ := feasible t
  have a : exp (-t) < 1/300 * (1/129:ℝ)^k := by
    rw [← log_lt_log_iff (by positivity) (by positivity),log_exp,log_mul (by positivity)
      (by positivity),log_pow,one_div,one_div,log_inv,log_inv]
    linarith [log_lt_log (by norm_num : (0:ℝ) < 300) (by norm_num : (300:ℝ) < 600)]
  simpa using lower k f (fun w v e => lt_of_le_of_lt (hf w v e) a)

theorem upperRate (t : ℝ) (ht : 0 < t) : rate t ≤ log 4 / log 63 + log 4 / t := by
  have p : 0 < log 63 := log_pos (by norm_num)
  let k := ⌊t/log 63⌋₊
  have h := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one (t/log 63))
  have a : labels t ≤ 4^(k+1) := Nat.sInf_le (available t (k+1) (by push_cast; exact h.le))
  obtain ⟨f,_⟩ := feasible t
  have pos : 0 < labels t := Nat.zero_lt_of_lt (f (fun _ => false)).isLt
  have b := log_le_log (by exact_mod_cast pos : 0 < (labels t : ℝ))
    (by exact_mod_cast a : (labels t : ℝ) ≤ (4:ℝ)^(k+1))
  rw [log_pow] at b
  push_cast at b
  have c : (k:ℝ) ≤ t/log 63 := Nat.floor_le (by positivity)
  rw [rate,div_le_iff₀ ht]
  apply b.trans
  calc
    _ ≤ (t/log 63 + 1)*log 4 := mul_le_mul_of_nonneg_right (by linarith) (log_pos (by norm_num)).le
    _ = _ := by field_simp

def overhead := (log 600 / log 129 + 1)*log 4

theorem lowerRate (t : ℝ) (ht : log 600 ≤ t) :
    log 4 / log 129 - overhead / t ≤ rate t := by
  have pt : 0 < t := lt_of_lt_of_le (log_pos (by norm_num)) ht
  have p : 0 < log 129 := log_pos (by norm_num)
  let k := ⌊(t-log 600)/log 129⌋₊
  have c : (k:ℝ) ≤ (t-log 600)/log 129 :=
    Nat.floor_le (div_nonneg (sub_nonneg.mpr ht) p.le)
  have a := necessary t k (by linarith [(le_div_iff₀ p).mp c])
  have b := log_le_log (by positivity : 0 < (4:ℝ)^k)
    (by exact_mod_cast a : (4:ℝ)^k ≤ (labels t : ℝ))
  rw [log_pow] at b
  have d : (t-log 600)/log 129 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  rw [rate,le_div_iff₀ pt]
  apply le_trans _ b
  calc
    _ = ((t-log 600)/log 129 - 1)*log 4 := by unfold overhead; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (log_pos (by norm_num)).le

theorem dimensions :
    log 4 / log 129 ≤ liminf rate atTop ∧
    liminf rate atTop ≤ limsup rate atTop ∧
    limsup rate atTop ≤ log 4 / log 63 := by
  have idt : Tendsto (fun t : ℝ => t) atTop atTop := tendsto_id
  have lo : Tendsto (fun t : ℝ => log 4 / log 129 - overhead / t) atTop
      (𝓝 (log 4 / log 129)) := by
    simpa using (tendsto_const_nhds (x := log 4 / log 129)).sub
      (idt.const_div_atTop overhead)
  have hi : Tendsto (fun t : ℝ => log 4 / log 63 + log 4 / t) atTop
      (𝓝 (log 4 / log 63)) := by
    simpa using (tendsto_const_nhds (x := log 4 / log 63)).add
      (idt.const_div_atTop (log 4))
  have a : ∀ᶠ t in atTop, log 4 / log 129 - overhead / t ≤ rate t :=
    (eventually_ge_atTop _).mono (fun t ht => lowerRate t ht)
  have b : ∀ᶠ t in atTop, rate t ≤ log 4 / log 63 + log 4 / t :=
    (eventually_gt_atTop _).mono (fun t ht => upperRate t ht)
  have u := isBoundedUnder_of_eventually_le
    ((b.and (hi.eventually (gt_mem_nhds (lt_add_one _)))).mono
      (fun _ h => h.1.trans h.2.le))
  have l := isBoundedUnder_of_eventually_ge
    ((a.and (lo.eventually (lt_mem_nhds (sub_one_lt _)))).mono
      (fun _ h => h.2.le.trans h.1))
  exact ⟨lo.liminf_eq ▸ liminf_le_liminf a lo.isBoundedUnder_ge u.isCoboundedUnder_ge,
    liminf_le_limsup u l,
    hi.limsup_eq ▸ limsup_le_limsup b l.isCoboundedUnder_le hi.isBoundedUnder_le⟩

end
end DeepThought.PhaseBoxDim
