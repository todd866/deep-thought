import RealRings

namespace DeepThought.FiniteBits
open Complex DeepThought.ClockPrecision DeepThought.EnergyTail
open DeepThought.CollectiveRead DeepThought.SparseEar DeepThought.RealRead
noncomputable section

def value (z : Phases ℕ) (a s : ℝ) := (hear (coeff z) s).re + a

theorem size (z : Phases ℕ) (j : ℕ) : ‖coeff z j‖ = amp j := by
  rw [coeff,norm_mul,(z j).property,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (DeepThought.EnergyTail.pos _)]

theorem bounded (z : Phases ℕ) (a s : ℝ) (ha : |a| ≤ 1) : |value z a s| ≤ 3 := by
  have g := hasSum_geometric_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num)
  have h : ‖hear (coeff z) s‖ ≤ (1-1/2:ℝ)⁻¹ := by
    apply (audible _ (finiteSignal z) s).hasSum.norm_le_of_bounded g
    intro j
    simp only [norm_mul,size,tone,norm_exp_ofReal_mul_I,mul_one,amp,le_refl]
  unfold value
  exact (abs_add_le _ _).trans (by linarith [(abs_re_le_norm _).trans h])

theorem multipleDrift (z : Phases ℕ) (a s : ℝ) (n m : ℕ) :
    |value z a (m*4^n+s) - value z a s| ≤ 4*amp n := by
  let f := fun j => coeff z j * tone (m*4^n+s) j - coeff z j * tone s j
  have h : HasSum f (hear (coeff z) (m*4^n+s) - hear (coeff z) s) :=
    (audible _ (finiteSignal z) _).hasSum.sub (audible _ (finiteSignal z) _).hasSum
  have ht := (summable_nat_add_iff (f:=f) n).mpr h.summable
  have p : (∑ j ∈ Finset.range n, f j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have loop : tone (m*4^n+s) j = tone s j := by
      clear ht h f
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.cast_succ,add_mul,one_mul,add_comm (_ * _),add_assoc]
        rw [tone,mul_add,add_div,ofReal_add,add_mul,exp_add]
        change tone (4^n) j * tone (m*4^n+s) j = _
        rw [silent _ _ (Finset.mem_range.mp hj),one_mul,ih]
    simp [f,loop]
  have q := ht.hasSum.sum_range_add.unique h
  rw [p,zero_add] at q
  unfold value
  rw [add_sub_add_right_eq_sub,← sub_re,← q]
  apply (abs_re_le_norm _).trans
  have g := (hasSum_geometric_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num)).mul_left
    (2*amp n)
  rw [show 4*amp n = 2*amp n*(1-1/2)⁻¹ by ring]
  apply ht.hasSum.norm_le_of_bounded g
  intro j
  unfold f
  apply (norm_sub_le _ _).trans
  simp only [norm_mul,size,tone,norm_exp_ofReal_mul_I,mul_one,amp,pow_add]
  exact le_of_eq (by ring)

theorem drift (z : Phases ℕ) (a s : ℝ) (n : ℕ) :
    |value z a (4^n+s) - value z a s| ≤ 4*amp n := by
  simpa using multipleDrift z a s n 1

def center (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | r+1 =>
    let c := center u r
    if c < u r then c + 3*amp (r+1) else c - 3*amp (r+1)

theorem track (u : ℕ → ℝ) (v D : ℝ) (m : ℕ) (hv : |v| ≤ 3) (hd : 0 ≤ D)
    (err : ∀ r < m, |u r - v| ≤ D) : |center u m - v| ≤ D + 3*amp m := by
  induction m with
  | zero => simp [center,amp]; linarith
  | succ m ih =>
    have old := abs_le.mp (ih fun r hr => err r (by omega))
    have fresh := abs_le.mp (err m (by omega))
    rw [center]
    rw [show amp (m+1) = amp m / 2 by unfold amp; rw [pow_succ]; ring]
    split <;> apply abs_le.mpr <;> constructor <;> linarith

def fits (z : Phases ℕ) (a η : ℝ) (N m : ℕ) (s c : ℝ) :=
  |a| ≤ 1 ∧ ∃ u : ℕ → ℝ, center u m = c ∧
    ∀ r < m, ∃ n ≥ N, |u r - value z a (4^n+s)| ≤ η

theorem accuracy {z : Phases ℕ} {a η s c : ℝ} {N m : ℕ}
    (h : fits z a η N m s c) (hη : 0 ≤ η) :
    |c - value z a s| ≤ η + 4*amp N + 3*amp m := by
  obtain ⟨ha,u,rfl,h⟩ := h
  apply track _ _ _ _ (bounded z a s ha) (by unfold amp; positivity)
  intro r hr
  obtain ⟨n,hn,e⟩ := h r hr
  have mono : amp n ≤ amp N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have p := abs_le.mp (drift z a s n)
  have t := abs_le.mp e
  apply abs_le.mpr
  constructor <;> linarith

def target (N : ℕ) (s : ℝ) := s = 0 ∨ ∃ k : ℕ, k < N ∧ (s = 4^k ∨ s = 4^k/2)

theorem radius (z w : Phases ℕ) (a b D : ℝ) (N : ℕ) (small : amp N ≤ D)
    (gap : ∀ s, target N s → |value z a s - value w b s| ≤ 2*D) (j : ℕ) :
    ‖coeff z j - coeff w j‖ ≤ 30*D := by
  have hz := finiteSignal z
  have hw := finiteSignal w
  have data (k : ℕ) (hk : k < N) :
      |(changeAt (coeff z - coeff w) k).re| + |(bend (coeff z - coeff w) k).re| ≤ 12*D := by
    have p := abs_le.mp (gap 0 (Or.inl rfl))
    have q := abs_le.mp (gap (4^k) (Or.inr ⟨k,hk,Or.inl rfl⟩))
    have r := abs_le.mp (gap (4^k/2) (Or.inr ⟨k,hk,Or.inr rfl⟩))
    unfold value at p q r
    simp [changeAt,bend,subtract _ _ hz hw]
    refine (add_le_add (b := 4*D) (d := 8*D) ?_ ?_).trans ?_
    · apply abs_le.mpr; constructor <;> linarith
    · apply abs_le.mpr; constructor <;> linarith
    · linarith
  have tail (k : ℕ) (hk : ¬ k < N) : ‖(coeff z - coeff w) k‖ ≤ 2*amp N := by
    apply (norm_sub_le (coeff z k) (coeff w k)).trans
    rw [size,size]
    have mono : amp k ≤ amp N := pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (le_of_not_gt hk)
    linarith
  apply (stable _ (hz.sub hw) _ _ (fun k => k < N) data tail j).trans
  apply max_le
  · linarith [DeepThought.EnergyTail.pos N]
  · linarith

theorem window (z w : Phases ℕ) (a b η : ℝ) (N m : ℕ) (hη : 0 ≤ η)
    (same : ∀ s, target N s → ∃ c, fits z a η N m s c ∧ fits w b η N m s c)
    (j : ℕ) :
    ‖coeff z j - coeff w j‖ ≤ 30*(η + 4*amp N + 3*amp m) := by
  let D := η + 4*amp N + 3*amp m
  have gap (s : ℝ) (hs : target N s) :
      |value z a s - value w b s| ≤ 2*D := by
    obtain ⟨c,h,g⟩ := same s hs
    have p := abs_le.mp (accuracy h hη)
    have q := abs_le.mp (accuracy g hη)
    unfold D
    apply abs_le.mpr
    constructor <;> linarith
  exact radius z w a b D N (by unfold D; linarith [DeepThought.EnergyTail.pos N, DeepThought.EnergyTail.pos m]) gap j

theorem resolution (z w : Phases ℕ) (a b η : ℝ) (p : ℕ) (hη : 0 ≤ η)
    (quiet : η ≤ amp (2*p+8))
    (same : ∀ s, target (2*p+8) s → ∃ c, fits z a η (2*p+8) (2*p+8) s c ∧
      fits w b η (2*p+8) (2*p+8) s c) (j : ℕ) :
    ‖coeff z j - coeff w j‖ ≤ amp (2*p) := by
  apply (window z w a b η _ _ hη same j).trans
  have scale : amp (2*p+8) = amp (2*p)/256 := by unfold amp; rw [pow_add]; ring
  linarith [DeepThought.EnergyTail.pos (2*p)]

/-- A grid on the upper semicircle, indexed by its real coordinate. -/
def point (p : ℕ) (i : Fin (2^p)) : {z : ℂ // ‖z‖ = 1} :=
  let x := (i.val : ℝ) * amp p
  ⟨⟨x,Real.sqrt (1-x^2)⟩,by
    have hx : 0 ≤ x := by unfold x amp; positivity
    have hl : (i.val : ℝ) < 2^p := by exact_mod_cast i.isLt
    have hu : x ≤ 1 := by
      unfold x amp
      rw [div_pow,one_pow,← div_eq_mul_one_div]
      exact (div_le_one (by positivity)).mpr hl.le
    have hh : 0 ≤ 1-x^2 := by nlinarith
    rw [Complex.norm_def,Complex.normSq_apply]
    change Real.sqrt (x*x + Real.sqrt (1-x^2)*Real.sqrt (1-x^2)) = 1
    rw [Real.mul_self_sqrt hh,show x*x+(1-x^2) = 1 by ring,Real.sqrt_one]⟩

def grid (p : ℕ) (v : Fin p → Fin (2^p)) : Phases ℕ :=
  fun j => if h : j < p then point p (v ⟨j,h⟩) else ⟨1,norm_one⟩

theorem separated (p : ℕ) (v w : Fin p → Fin (2^p)) (j : Fin p)
    (h : v j < w j) :
    amp (2*p) < ‖coeff (grid p w) j - coeff (grid p v) j‖ := by
  apply lt_of_lt_of_le _ (abs_re_le_norm _)
  apply lt_of_lt_of_le _ (le_abs_self _)
  simp only [sub_re,coeff,grid,dite_eq_left j.isLt,point,mul_re,ofReal_re,ofReal_im,
    zero_mul,sub_zero]
  have d : ((v j).val : ℝ) + 1 ≤ (w j).val := by exact_mod_cast (show
    (v j).val + 1 ≤ (w j).val from h)
  have t : amp (2*p) < amp j * amp p := by
    unfold amp
    rw [← pow_add]
    rw [div_pow,div_pow,one_pow,one_pow]
    exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega))
  apply t.trans_le
  have u := mul_le_mul_of_nonneg_left d
    (mul_nonneg (DeepThought.EnergyTail.pos j).le (DeepThought.EnergyTail.pos p).le)
  linarith

theorem minimum (p B : ℕ) (record : Phases ℕ → Fin B → Bool)
    (precise : ∀ z w, record z = record w → ∀ j, ‖coeff z j - coeff w j‖ ≤ amp (2*p)) :
    p*p ≤ B := by
  have inj : Function.Injective (fun v => record (grid p v)) := by
    intro v w h
    funext j
    rcases lt_trichotomy (v j) (w j) with l|e|r
    · exact False.elim ((separated p v w j l).not_ge (precise _ _ h.symm j))
    · exact e
    · exact False.elim ((separated p w v j r).not_ge (precise _ _ h j))
  have t := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,← pow_mul] at t
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp t

def offset (i : ℕ) : ℝ :=
  if i = 0 then 0 else if i % 2 = 1 then 4^(i/2) else 4^((i-1)/2)/2

theorem listed {s : ℝ} {N : ℕ} (h : target N s) :
    ∃ i : Fin (2*N+1), offset i = s := by
  rcases h with rfl|⟨k,hk,rfl|rfl⟩
  · exact ⟨⟨0,by omega⟩,by simp [offset]⟩
  · refine ⟨⟨2*k+1,by omega⟩,?_⟩
    change offset (2*k+1) = _
    simp [offset,show (2*k+1)/2 = k by omega]
  · refine ⟨⟨2*k+2,by omega⟩,?_⟩
    change offset (2*k+2) = _
    simp [offset,show (2*k+1)/2 = k by omega]

def samples (z : Phases ℕ) (a : ℝ) (e : ℕ → ℝ) (N i r : ℕ) :=
  let n := N+i*N+r
  value z a (4^n+offset i) + e n

def record (z : Phases ℕ) (a : ℝ) (e : ℕ → ℝ) (N : ℕ) (i : Fin (2*N+1)) (r : Fin N) : Bool :=
  let u := samples z a e N i
  decide (center u r < u r)

theorem finiteRecord (z w : Phases ℕ) (a b : ℝ) (e f : ℕ → ℝ) (p : ℕ)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (he : ∀ n, |e n| ≤ amp (2*p+8)) (hf : ∀ n, |f n| ≤ amp (2*p+8))
    (same : record z a e (2*p+8) = record w b f (2*p+8)) (j : ℕ) :
    ‖coeff z j - coeff w j‖ ≤ amp (2*p) := by
  let N := 2*p+8
  apply resolution z w a b (amp N) p (DeepThought.EnergyTail.pos N).le le_rfl _ j
  intro s hs
  obtain ⟨i,rfl⟩ := listed hs
  let u := samples z a e N i
  let v := samples w b f N i
  have eq (r : ℕ) (hr : r ≤ N) : center u r = center v r := by
    induction r with
    | zero => rfl
    | succ r ih =>
      have bit : decide (center u r < u r) = decide (center v r < v r) :=
        congrFun (congrFun same i) ⟨r,hr⟩
      have iff : (center u r < u r) ↔ (center v r < v r) := by simpa using bit
      simp only [center,ih (by omega)]
      rw [ih (by omega)] at iff
      simp only [iff]
  refine ⟨center v N, ⟨ha,u,eq N le_rfl,?_⟩,⟨hb,v,rfl,?_⟩⟩
  · intro r _
    refine ⟨N+i.val*N+r,by omega,?_⟩
    simpa [u,samples] using he (N+i.val*N+r)
  · intro r _
    refine ⟨N+i.val*N+r,by omega,?_⟩
    simpa [v,samples] using hf (N+i.val*N+r)

end
end DeepThought.FiniteBits
