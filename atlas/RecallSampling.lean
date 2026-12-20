import PulseRecall
noncomputable section
namespace DeepThought.RecallSampling
open Real Finset PulseRecall

def pos (w d c t : ℝ) := (terminal d c).1 * cos (w*t) + sin (w*t)/w
def vel (w d c t : ℝ) := cos (w*t) - w * (terminal d c).1 * sin (w*t)

theorem oscillator (w d c t : ℝ) (hw : w ≠ 0) :
    pos w d c 0 = (terminal d c).1 ∧ vel w d c 0 = (terminal d c).2 ∧
    HasDerivAt (pos w d c) (vel w d c t) t ∧
    HasDerivAt (vel w d c) (-w^2 * pos w d c t) t := by
  have h := (hasDerivAt_id' t).const_mul w
  refine ⟨by simp [pos], by norm_num [vel,terminal,v], ?_, ?_⟩
  · convert (h.cos.const_mul (terminal d c).1).add (h.sin.div_const w) using 1 <;>
      first | rfl | unfold vel; field_simp; ring
  · convert h.cos.sub (h.sin.const_mul (w * (terminal d c).1)) using 1 <;>
      first | rfl | unfold pos; field_simp; ring

variable {ι : Type} (w : ι → ℝ)
def traceSum (S : Finset ι) (b : ι → ℝ) (k : ℕ) :=
  ∑ i ∈ S, b i * sin (w i * k)

theorem eliminate (S : Finset ι) (b : ι → ℝ) (a : ι) (k : ℕ) :
    traceSum w S (fun i => b i * (2*cos (w i) - 2*cos (w a))) (k+1) =
      traceSum w S b (k+2) + traceSum w S b k - 2*cos (w a)*traceSum w S b (k+1) := by
  unfold traceSum
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [show w i * ((k+2:ℕ):ℝ) = w i * ((k+1:ℕ):ℝ) + w i by push_cast; ring,
      show w i * (k:ℝ) = w i * ((k+1:ℕ):ℝ) - w i by push_cast; ring, sin_add, sin_sub]
  ring

theorem unique (hc : Function.Injective (fun i => cos (w i)))
    (hs : ∀ i, sin (w i) ≠ 0) (S : Finset ι) (b : ι → ℝ)
    (h : ∀ k < S.card, traceSum w S b (k+1) = 0) : ∀ i ∈ S, b i = 0 := by
  classical
  induction S using Finset.induction_on generalizing b with
  | empty => simp
  | @insert a S ha ih =>
    rw [card_insert_of_notMem ha] at h
    have step : ∀ k < S.card, traceSum w S
        (fun i => b i * (2*cos (w i) - 2*cos (w a))) (k+1) = 0 := by
      intro k hk
      have e := eliminate w (insert a S) b a k
      have z : traceSum w (insert a S) b k = 0 := by
        cases k with
        | zero => simp [traceSum]
        | succ j => exact h j (by omega)
      rw [h (k+1) (by omega),z,h k (by omega)] at e
      simpa [traceSum,ha] using e
    have rest : ∀ i ∈ S, b i = 0 := by
      intro i hi
      apply (mul_eq_zero.mp (ih _ step i hi)).resolve_right
      intro he
      exact ha ((hc (show cos (w i) = cos (w a) by linarith)) ▸ hi)
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · have e := h 0 (by omega)
      have z : ∑ j ∈ S, b j * sin (w j) = 0 :=
        sum_eq_zero fun j hj => by rw [rest j hj, zero_mul]
      simpa [traceSum,ha,z,hs] using e
    exact rest i hi

variable [Fintype ι]
def read (d : ℝ) (c : ι → ℝ) (k : ℕ) := ∑ i, vel (w i) d (c i) k

theorem difference (d : ℝ) (c b : ι → ℝ) (k : ℕ) :
    read w d c k - read w d b k =
    traceSum w univ (fun i => w i * (b i - c i)/30) k := by
  unfold read traceSum
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp [vel,terminal,x,v]
  ring

theorem reconstruct (hc : Function.Injective (fun i => cos (w i)))
    (hs : ∀ i, sin (w i) ≠ 0) (d : ℝ) (c b : ι → ℝ)
    (h : ∀ k < Fintype.card ι, read w d c (k+1) = read w d b (k+1)) : c = b := by
  funext i
  have e := unique w hc hs univ (fun j => w j * (b j - c j)/30)
    (fun k hk => by rw [← difference w d c b, h k (by simpa using hk), sub_self]) i (mem_univ i)
  have hw : w i ≠ 0 := fun hz => hs i (by rw [hz,sin_zero])
  exact (sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : w i * (b i - c i) = 0)).resolve_left hw)).symm

def sample (d : ℝ) (c : ι → ℝ) (t : ℝ) := ∑ i, vel (w i) d (c i) t

def response {m : ℕ} (times : Fin m → ℝ) : (ι → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun z j := ∑ i, z i * (w i * sin (w i * times j) / 30)
  map_add' u v := by ext j; simp [add_mul,sum_add_distrib]
  map_smul' r u := by ext j; simp [mul_sum,mul_assoc]

/-- Even the zero-shape history has a distinct admissible twin at any
prescribed set of fewer than n real observation times. -/
theorem hidden {m : ℕ} (hm : m < Fintype.card ι) (times : Fin m → ℝ) (d : ℝ) :
    ∃ c : ι → ℝ, c ≠ 0 ∧ (∀ i, |c i| ≤ 3) ∧
      ∀ j, sample w d c (times j) = sample w d 0 (times j) := by
  classical
  have hn : ¬ Function.Injective (response w times) := by
    intro h
    have e := LinearMap.finrank_le_finrank_of_injective h
    simp only [Module.finrank_pi,Fintype.card_fin] at e
    omega
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨z,hz,ne⟩ := hn
  let B := 1 + ∑ i, |z i|
  have hb : 0 < B := by unfold B; positivity
  let c := B⁻¹ • z
  have hc : response w times c = 0 := by simp [c,hz]
  refine ⟨c,smul_ne_zero (inv_ne_zero hb.ne') ne,?_,?_⟩
  · intro i
    have hi : |z i| ≤ ∑ j, |z j| :=
      single_le_sum (f := fun j => |z j|) (fun _ _ => abs_nonneg _) (mem_univ i)
    change |B⁻¹ * z i| ≤ 3
    rw [abs_mul,abs_of_pos (inv_pos.mpr hb),inv_mul_le_iff₀ hb]
    unfold B at *
    linarith
  · intro j
    apply sub_eq_zero.mp
    calc
      _ = -(response w times c j) := by
        unfold sample
        rw [← sum_sub_distrib]
        change _ = -(∑ i, c i * (w i * sin (w i * times j) / 30))
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro i _
        simp [vel,terminal,x,v]
        ring
      _ = 0 := by rw [hc]; simp

/-- A deterministic observer may select each next time using all earlier
readings. Along the zero-history transcript a nonzero twin still exists. -/
theorem adaptive {m : ℕ} (hm : m < Fintype.card ι) (d : ℝ)
    (time : (ι → ℝ) → Fin m → ℝ)
    (causal : ∀ c b j, (∀ k < j, sample w d c (time c k) = sample w d b (time b k)) →
      time c j = time b j) :
    ∃ c : ι → ℝ, c ≠ 0 ∧ (∀ i, |c i| ≤ 3) ∧ time c = time 0 ∧
      ∀ j, sample w d c (time c j) = sample w d 0 (time 0 j) := by
  obtain ⟨c,hn,hb,he⟩ := hidden w hm (time 0) d
  have same : time c = time 0 := by
    funext j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      apply causal
      intro k hk
      rw [ih k hk]
      exact he k
  exact ⟨c,hn,hb,same,fun j => by rw [same]; exact he j⟩

/-- A concrete frequency grid for every finite dimension. -/
theorem grid (n : ℕ) :
    let f := fun i : Fin n => ((i.val:ℝ)+1)*π/((n:ℝ)+1)
    ∀ d c b, (∀ k < n, read f d c (k+1) = read f d b (k+1)) → c = b := by
  intro f d c b h
  have rangeF (i : Fin n) : f i ∈ Set.Ioo 0 π := by
    have hi : (i.val:ℝ) < n := by exact_mod_cast i.isLt
    unfold f
    refine ⟨by positivity, (div_lt_iff₀ (by positivity : (0:ℝ) < n+1)).mpr ?_⟩
    nlinarith [Real.pi_pos]
  apply reconstruct f _ _ d c b (by simpa using h)
  · intro i j e
    have eq := Real.strictAntiOn_cos.injOn (Set.Ioo_subset_Icc_self (rangeF i))
      (Set.Ioo_subset_Icc_self (rangeF j)) e
    unfold f at eq
    have en : (n:ℝ)+1 ≠ 0 := by positivity
    field_simp at eq
    apply Fin.ext
    exact_mod_cast (show (i.val:ℝ) = j.val by linarith)
  · exact fun i => (Real.sin_pos_of_pos_of_lt_pi (rangeF i).1 (rangeF i).2).ne'

end DeepThought.RecallSampling
