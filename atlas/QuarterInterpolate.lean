import QuarterSample
import QuarterPair

namespace DeepThought.QuarterInterpolate
open DeepThought.QuarterCircle DeepThought.QuarterLoop DeepThought.QuarterSpeed
open DeepThought.QuarterSample DeepThought.QuarterPair DeepThought.QuarterReadout
open DeepThought.QuarterLift DeepThought.QuarterTravel Real
noncomputable section

def rate (a t : ℕ → ℝ) (i : ℕ) := (a (i+1)-a i)/(t (i+1)-t i)

theorem interpolate (a t : ℕ → ℝ) (N : ℕ) (inc : ∀ i < N, t i < t (i+1)) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ i ≤ N, f (t i) = a i) ∧
      ∀ i < N, ∀ s ∈ Set.Ioo (t i) (t (i+1)), HasDerivAt f (rate a t i) s := by
  induction N with
  | zero => exact ⟨fun _ => a 0,continuous_const,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨f,cf,hf,df⟩ := ih (fun i hi => inc i (by omega))
    let g := fun s => f (min s (t n)) + rate a t n * (s - min s (t n))
    have left (s : ℝ) (h : s ≤ t n) : g s = f s := by simp [g,min_eq_left h]
    have prev (i : ℕ) (hi : i ≤ n) : t i ≤ t n := by
      suffices ∀ j, i ≤ j → j ≤ n → t i ≤ t j from this n hi le_rfl
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ m _ h =>
        intro he
        exact (h (by omega)).trans (inc m (by omega)).le
    refine ⟨g,by unfold g; fun_prop,?_,?_⟩
    · intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl|lt
      · have e := inc n (by omega)
        unfold g rate
        rw [min_eq_right e.le,hf n le_rfl,div_mul_cancel₀ _ (sub_pos.mpr e).ne']
        ring
      · exact (left _ (prev i (by omega))).trans (hf i (by omega))
    · intro i hi s hs
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with eq|lt
      · subst i
        have d : HasDerivAt (fun x => f (t n) + rate a t n * (x-t n)) (rate a t n) s := by
          simpa using ((((hasDerivAt_id' s).sub_const (t n)).const_mul
            (rate a t n)).const_add (f (t n)))
        apply d.congr_of_eventuallyEq
        filter_upwards [lt_mem_nhds hs.1] with x hx
        simp only [g,min_eq_right (le_of_lt hx)]
      · apply (df i lt s hs).congr_of_eventuallyEq
        filter_upwards [gt_mem_nhds hs.2] with x hx
        exact left x ((le_of_lt hx).trans (prev _ lt))

variable {r : ℝ}
def state (hr : 0 < r) (small : r ≤ 1/2) (s : ℝ) : X (r^2) :=
  ⟨wheel r s,wheelNonneg r s hr.le small,(wheelData r s).1,(wheelData r s).2.2.2.1.ge⟩

theorem stateContinuous (hr : 0 < r) (small : r ≤ 1/2) :
    Continuous (state hr small) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  exact continuous_iff_continuousAt.mpr fun s => (wheelDerivative r s i j).continuousAt

theorem reads (hr : 0 < r) (small : r ≤ 1/2) (s : ℝ) :
    Circle.exp s = read (pow_pos hr 2) 1 (state hr small s) := by
  obtain ⟨_,p,q,_⟩ := wheelData r s
  have e : signal 1 (wheel r s) = (r:ℂ) * (Circle.exp s : ℂ) := by
    rw [measured,p,q,Circle.coe_exp,Complex.exp_mul_I]
    push_cast
    ring
  apply Subtype.ext
  change (Circle.exp s : ℂ) = signal 1 (wheel r s) / (‖signal 1 (wheel r s)‖:ℂ)
  rw [e,norm_mul,Circle.norm_coe,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,mul_one]
  rw [eq_div_iff (by exact_mod_cast hr.ne'),mul_comm]

theorem rateBound {a b V : ℝ} (hr : 0 < r) (dt : 0 < b)
    (h : |a| ≤ V*b/√(2*r^2)) (s : ℝ) :
    QuarterSpeed.sq ((a/b) • tangent r s) ≤ V^2 := by
  have eq : QuarterSpeed.sq ((a/b) • tangent r s) = (a/b)^2*(2*r^2) := by
    rw [← (wheelData r s).2.2.2.2]
    simp only [QuarterSpeed.sq,Matrix.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]
  rw [eq,div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have k := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,div_pow,sq_sqrt (by positivity),mul_pow] at k
  exact (le_div_iff₀ (by positivity)).mp k

def baseLoop (hr : 0 < r) (small : r ≤ 1/2) (f : ℝ → ℝ) (cf : Continuous f)
    (w : ℤ) (h0 : f 0 = 0) (he : f 1 = w*(2*π)) :
    Path (state hr small 0) (state hr small 0) where
  toFun t := state hr small (f t)
  continuous_toFun := (stateContinuous hr small).comp (cf.comp continuous_subtype_val)
  source' := by simp [h0]
  target' := by
    apply Subtype.ext
    change wheel r (f 1) = wheel r 0
    rw [he]
    have e := cos_add_int_mul_two_pi 0 w
    have b := sin_add_int_mul_two_pi 0 w
    rw [zero_add] at e b
    simp only [wheel,e,b]

theorem continuousWitness (hr : 0 < r) (small : r ≤ 1/2) {N : ℕ} {Y : ℕ → M}
    {w : ℤ} {τ : ℕ → unitInterval} {L : ℕ → ℝ} {V d : ℝ}
    (first : τ 0 = 0) (last : τ N = 1) (order : ∀ i < N, τ i < τ (i+1))
    (size : ∀ i < N, L i*π ≤ gap V (r^2) τ i) (h : wheelTrace r d L Y N w) :
    ∃ (γ : Path (state hr small 0) (state hr small 0)) (B : ℝ → M),
      Trace γ N τ Y V (d*π) B ∧
      (turns (pow_pos hr 2) (by nlinarith) (state hr small 0) (.of (.mk γ))).toAdd = w := by
  obtain ⟨a,a0,ae,err,step⟩ := h
  let t := fun i => (τ i:ℝ)
  obtain ⟨f,cf,atNode,df⟩ := interpolate a t N order
  have h0 : f 0 = 0 := by simpa [t,first,a0] using atNode 0 (Nat.zero_le N)
  have he : f 1 = w*(2*π) := by simpa [t,last,ae] using atNode N le_rfl
  let γ := baseLoop hr small f cf w h0 he
  let B := fun s => deriv f s • tangent r (f s)
  refine ⟨γ,B,⟨first,last,order,?_,?_,?_⟩,?_⟩
  · intro i hi
    change QuarterSpeed.sq (wheel r (f (t i)) - Y i) ≤ _
    rw [atNode i hi]
    exact err i hi
  · intro i hi s hs j k
    have ds := df i hi s hs
    have p := (wheelDerivative r (f s) j k).comp s ds
    have e : B s j k = tangent r (f s) j k * rate a t i := by
      simp [B,ds.deriv,mul_comm]
    rw [e]
    apply p.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
    have hu' : u ∈ Set.Icc (0:ℝ) 1 := ⟨(τ i).property.1.trans hu.1.le,
      hu.2.le.trans (τ (i+1)).property.2⟩
    rw [clamp,Set.projIcc_of_mem _ hu']
    rfl
  · intro i hi s hs
    unfold B
    rw [(df i hi s hs).deriv]
    exact rateBound hr (sub_pos.mpr (show t i < t (i+1) from order i hi))
      ((step i hi).trans (size i hi)) (f s)
  · let lift : C(unitInterval,ℝ) := ⟨fun t => f t,cf.comp continuous_subtype_val⟩
    have p := signed (pow_pos hr 2) (by nlinarith : r^2 ≤ 1/4) γ lift
      (fun t => reads hr small (f t))
    apply Int.cast_injective (α := ℝ)
    rw [p]
    change (f 1-f 0)/(2*π) = (w:ℝ)
    rw [h0,he,sub_zero,mul_div_cancel_right₀ _ (by positivity)]

theorem commonRecord (hr : 0 < r) (small : r ≤ 1/2) {N D : ℕ}
    {τ : ℕ → unitInterval} {L : ℕ → ℝ} {V d : ℝ}
    (first : τ 0 = 0) (last : τ N = 1) (order : ∀ i < N, τ i < τ (i+1))
    (size : ∀ i < N, L i*π ≤ gap V (r^2) τ i)
    (hd : 0 ≤ d) (cap : 2*d < 1) (hl : ∀ i, 0 ≤ L i)
    (reachD : D ≤ QuarterSchedule.reach d L N)
    (closure : (D:ℤ) ≤ 2*⌊travelSum L N / 2⌋) :
    ∃ (Y : ℕ → M) (a b : ℤ), b-a = D ∧ ∀ w : ℤ, a ≤ w → w ≤ b →
      ∃ (γ : Path (state hr small 0) (state hr small 0)) (B : ℝ → M),
        Trace γ N τ Y V (d*π) B ∧
        (turns (pow_pos hr 2) (by nlinarith) (state hr small 0) (.of (.mk γ))).toAdd = w := by
  obtain ⟨Y,a,b,width,ok⟩ := QuarterPair.realize hd cap hl r N D reachD closure
  exact ⟨Y,a,b,width,fun w lo hi => continuousWitness hr small first last order size (ok w lo hi)⟩

end
end DeepThought.QuarterInterpolate
