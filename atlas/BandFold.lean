import SmoothFold

namespace DeepThought.BandFold
open Set Metric
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def covers (F : ℝ → E →L[ℝ] ℝ) (S : Set (E × E)) :=
  ∃ T : Set ℝ, T.Finite ∧ ∃ c : ℝ, 0 < c ∧
    ∀ p ∈ S, ∃ t ∈ T, c ≤ |F t p.1| ∧ c ≤ |F t p.2|

theorem finiteCover (F : ℝ → E →L[ℝ] ℝ)
    (hit : ∀ u v : E, u ≠ 0 → v ≠ 0 → ∃ t, F t u ≠ 0 ∧ F t v ≠ 0) :
    covers F ((sphere (0:E) 1) ×ˢ (sphere (0:E) 1)) := by
  have hc := (isCompact_sphere (0:E) 1).prod (isCompact_sphere (0:E) 1)
  apply hc.induction_on (p := covers F)
  · exact ⟨∅,finite_empty,1,one_pos,by simp⟩
  · intro s t sub h
    obtain ⟨T,hT,c,hc,e⟩ := h
    exact ⟨T,hT,c,hc,fun p hp => e p (sub hp)⟩
  · intro s t h g
    obtain ⟨A,ha,c,hc,e⟩ := h
    obtain ⟨B,hb,d,hd,f⟩ := g
    refine ⟨A ∪ B,ha.union hb,min c d,lt_min hc hd,?_⟩
    rintro p (hp|hp)
    · obtain ⟨x,hx,l,r⟩ := e p hp
      exact ⟨x,Or.inl hx,(min_le_left _ _).trans l,(min_le_left _ _).trans r⟩
    · obtain ⟨x,hx,l,r⟩ := f p hp
      exact ⟨x,Or.inr hx,(min_le_right _ _).trans l,(min_le_right _ _).trans r⟩
  · rintro ⟨u,v⟩ ⟨hu,hv⟩
    simp only [mem_sphere,dist_zero_right] at hu hv
    obtain ⟨t,a,b⟩ := hit u v (by intro h; simp [h] at hu) (by intro h; simp [h] at hv)
    let c := min |F t u| |F t v| / 2
    have h : 0 < min |F t u| |F t v| := lt_min (abs_pos.mpr a) (abs_pos.mpr b)
    let U : Set (E × E) := {p | c < |F t p.1| ∧ c < |F t p.2|}
    have ho : IsOpen U := (isOpen_lt continuous_const
      (((F t).continuous.comp continuous_fst).abs)).inter
      (isOpen_lt continuous_const (((F t).continuous.comp continuous_snd).abs))
    have hm : (u,v) ∈ U := by
      change c < |F t u| ∧ c < |F t v|
      unfold c
      constructor <;> linarith [min_le_left |F t u| |F t v|,min_le_right |F t u| |F t v|]
    exact ⟨U,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hm),{t},finite_singleton t,
      c,half_pos h,fun p hp => ⟨t,rfl,hp.1.le,hp.2.le⟩⟩

lemma signChoice (a b δ : ℝ) (h : abs (|a| - |b|) ≤ δ) : |a-b| ≤ δ ∨ |a+b| ≤ δ := by
  rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb
  · left; rwa [abs_of_nonneg ha,abs_of_nonneg hb] at h
  · right; rwa [abs_of_nonneg ha,abs_of_nonpos hb,sub_neg_eq_add] at h
  · right; rw [abs_of_nonpos ha,abs_of_nonneg hb,show -a-b = -(a+b) by ring,abs_neg] at h; exact h
  · left; rw [abs_of_nonpos ha,abs_of_nonpos hb,neg_sub_neg,abs_sub_comm] at h; exact h

omit [FiniteDimensional ℝ E] in
lemma scale (f : E →L[ℝ] ℝ) (u : E) (hu : u ≠ 0) (c : ℝ)
    (h : c ≤ |f (‖u‖⁻¹ • u)|) : c*‖u‖ ≤ |f u| := by
  rw [map_smul,smul_eq_mul,abs_mul,abs_inv,abs_of_nonneg (norm_nonneg _),inv_mul_eq_div] at h
  exact (le_div_iff₀ (norm_pos_iff.mpr hu)).mp h

theorem stability (F : ℝ → E →L[ℝ] ℝ)
    (hit : ∀ u v : E, u ≠ 0 → v ≠ 0 → ∃ t, F t u ≠ 0 ∧ F t v ≠ 0) :
    ∃ T : Set ℝ, T.Finite ∧ ∃ c : ℝ, 0 < c ∧ ∀ u v : E, ∀ δ : ℝ, 0 ≤ δ →
      (∀ t ∈ T, abs (|F t u| - |F t v|) ≤ δ) →
      c*‖u-v‖ ≤ δ ∨ c*‖u+v‖ ≤ δ := by
  obtain ⟨T,hT,c,hc,e⟩ := finiteCover F hit
  refine ⟨T,hT,c,hc,?_⟩
  intro u v δ hd h
  by_cases a : u-v = 0
  · left; simpa [a] using hd
  by_cases b : u+v = 0
  · right; simpa [b] using hd
  have unit (x : E) (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ sphere (0:E) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,
      abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  obtain ⟨t,ht,l,r⟩ := e (_,_) ⟨unit _ a,unit _ b⟩
  have g := scale (F t) _ a c l
  have j := scale (F t) _ b c r
  rw [map_sub] at g
  rw [map_add] at j
  exact (signChoice _ _ δ (h t ht)).imp (fun z => g.trans z) (fun z => j.trans z)

theorem analyticSampling (F : ℝ → E →L[ℝ] ℝ)
    (analytic : ∀ x : E, AnalyticOnNhd ℝ (fun t => F t x) univ)
    (faithful : ∀ x : E, (∀ t, F t x = 0) → x = 0) :
    ∃ T : Set ℝ, T.Finite ∧ ∃ c : ℝ, 0 < c ∧ ∀ u v : E, ∀ δ : ℝ, 0 ≤ δ →
      (∀ t ∈ T, abs (|F t u| - |F t v|) ≤ δ) →
      c*‖u-v‖ ≤ δ ∨ c*‖u+v‖ ≤ δ := by
  apply stability
  intro u v hu hv
  by_contra! h
  have e (t : ℝ) : |F t (u+v)| = |F t (u-v)| := by
    rw [map_add,map_sub]
    by_cases a : F t u = 0
    · simp [a]
    · simp [h t a]
  rcases SmoothFold.analyticRigidity _ _ (analytic (u+v)) (analytic (u-v)) e with a|a
  · apply hv
    apply faithful
    intro t
    have b : F t (u+v) = F t (u-v) := congrFun a t
    rw [map_add,map_sub] at b
    linarith
  · apply hu
    apply faithful
    intro t
    have b : F t (u+v) = -F t (u-v) := congrFun a t
    rw [map_add,map_sub] at b
    linarith

def peak (n : ℕ) (x : ℝ) := ((1+x)/2)^n
def plus (n : ℕ) (x : ℝ) := peak n x + peak n (-x)
def minus (n : ℕ) (x : ℝ) := peak n x - peak n (-x)

theorem exponential (n : ℕ) (x : ℝ) (hx : |x| ≤ 1) :
    abs (|plus n x| - |minus n x|) ≤ 2*(1/2:ℝ)^n := by
  obtain ⟨l,r⟩ := abs_le.mp hx
  have a : 0 ≤ peak n x := pow_nonneg (by linarith) _
  have b : 0 ≤ peak n (-x) := pow_nonneg (by linarith) _
  unfold plus minus
  rw [abs_of_nonneg (add_nonneg a b),abs_le]
  have u := abs_sub_le (peak n x) 0 (peak n (-x))
  rw [sub_zero,zero_sub,abs_neg,abs_of_nonneg a,abs_of_nonneg b] at u
  constructor
  · linarith [show 0 ≤ (1/2:ℝ)^n by positivity]
  rcases le_total x 0 with h|h
  · have z : peak n x ≤ (1/2:ℝ)^n := pow_le_pow_left₀ (by linarith) (by linarith) _
    linarith [neg_le_abs (peak n x - peak n (-x))]
  · have z : peak n (-x) ≤ (1/2:ℝ)^n := pow_le_pow_left₀ (by linarith) (by linarith) _
    linarith [le_abs_self (peak n x - peak n (-x))]

theorem extremes (n : ℕ) (hn : n ≠ 0) :
    plus n 1 + minus n 1 = 2 ∧ plus n (-1) - minus n (-1) = 2 ∧
    abs (|plus n 0| - |minus n 0|) = 2*(1/2:ℝ)^n := by
  norm_num [plus,minus,peak,zero_pow hn,abs_of_nonneg (by positivity : 0 ≤ (1/2:ℝ)^n)]
  rw [abs_of_nonneg (by positivity)]
  ring

def error (a b c d : ℝ) := min (max |a-c| |b-d|) (max |a+c| |b+d|)

theorem threeReadings (K δ a b c d : ℝ) (hk : 1 ≤ K) (hd : 0 ≤ δ)
    (h1 : abs (|a| - |c|) ≤ δ) (h2 : abs (|b| - |d|) ≤ δ)
    (h3 : abs (|(a+b)/K| - |(c+d)/K|) ≤ δ) :
    error a b c d ≤ (K+1)*δ := by
  have hp : 0 < K := by linarith
  rw [abs_div,abs_div,abs_of_pos hp,← sub_div,abs_div,abs_of_pos hp,
    div_le_iff₀ hp] at h3
  have small : δ ≤ (K+1)*δ := by nlinarith
  unfold error
  rcases signChoice _ _ _ h1 with p|p <;> rcases signChoice _ _ _ h2 with q|q
  · exact min_le_of_left_le (max_le (p.trans small) (q.trans small))
  · rcases signChoice _ _ _ h3 with r|r
    · apply min_le_of_left_le
      refine max_le (p.trans small) ?_
      rw [abs_le] at p r ⊢
      constructor <;> linarith
    · apply min_le_of_right_le
      refine max_le ?_ (q.trans small)
      rw [abs_le] at q r ⊢
      constructor <;> linarith
  · rcases signChoice _ _ _ h3 with r|r
    · apply min_le_of_left_le
      refine max_le ?_ (q.trans small)
      rw [abs_le] at q r ⊢
      constructor <;> linarith
    · apply min_le_of_right_le
      refine max_le (p.trans small) ?_
      rw [abs_le] at p r ⊢
      constructor <;> linarith
  · exact min_le_of_right_le (max_le (p.trans small) (q.trans small))

theorem sharpThree (K : ℝ) (hk : 1 ≤ K) :
    ∃ a b c d : ℝ, abs (|a| - |c|) ≤ 1 ∧ abs (|b| - |d|) ≤ 1 ∧
      abs (|(a+b)/K| - |(c+d)/K|) ≤ 1 ∧ error a b c d = K+1 := by
  let A := (K+1)/2
  have ha : 1 ≤ A := by unfold A; linarith
  have hp : 0 < K := by linarith
  refine ⟨A,A,A+1,-A,?_,?_,?_,?_⟩
  · rw [abs_of_pos (by linarith : 0 < A),abs_of_pos (by linarith : 0 < A+1),abs_le]
    constructor <;> linarith
  · simp
  · rw [abs_div,abs_div,abs_of_pos hp,← sub_div,abs_div,abs_of_pos hp,
        div_le_iff₀ hp,abs_of_pos (by linarith : 0 < A+A),
        abs_of_pos (by linarith : 0 < A+1 + -A),abs_le]
    unfold A
    constructor <;> linarith
  · unfold error
    rw [abs_of_nonpos (by linarith : A-(A+1) ≤ 0), abs_of_pos (by linarith : 0 < A - -A),
      abs_of_pos (by linarith : 0 < A+(A+1)),add_neg_cancel,abs_zero,
      max_eq_right (by linarith), max_eq_left (by linarith), min_eq_left (by linarith)]
    unfold A
    ring

def signal (n : ℕ) (a b x : ℝ) := a*peak n x + b*peak n (-x)

theorem samples (n : ℕ) (hn : n ≠ 0) (a b : ℝ) :
    signal n a b 1 = a ∧ signal n a b (-1) = b ∧
    signal n a b 0 = (a+b)/2^n := by
  norm_num [signal,peak,zero_pow hn,div_pow]
  ring

theorem continuousLower (n : ℕ) (K : ℝ)
    (bound : ∀ a b c d δ : ℝ, 0 ≤ δ →
      (∀ x : ℝ, |x| ≤ 1 → abs (|signal n a b x| - |signal n c d x|) ≤ δ) →
        error a b c d ≤ K*δ) : 2^n ≤ K := by
  have h := bound 1 1 1 (-1) (2*(1/2:ℝ)^n) (by positivity) (by
    intro x hx
    simpa [signal,plus,minus,sub_eq_add_neg] using exponential n x hx)
  norm_num [error,div_pow] at h
  have hp : 0 < (2:ℝ)^n := by positivity
  field_simp at h
  linarith

end
end DeepThought.BandFold
