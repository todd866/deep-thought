import HarmonicJitter
namespace DeepThought.BoundaryPhase
open HarmonicGrid HarmonicJitter
noncomputable section
abbrev Stream := ℕ → C
def tail (x : Stream) : Stream := fun i => x (i+1)
def edge (x : Stream) (i : ℕ) := x i - (2:ℕ) • x (i+1)
def readout (n : ℕ) (x : Stream) (i : ℕ) := if i < n then edge x i else x i
def Fits (n : ℕ) (y x : Stream) (ε : ℝ) :=
  ∀ i ≤ n, ‖readout n x i - y i‖ ≤ ε

def decode : ℕ → Stream → C
  | 0, y => y 0
  | n+1, y => y 0 + (2:ℕ) • decode n (tail y)

def gain : ℕ → ℕ
  | 0 => 1
  | n+1 => 1 + 2*gain n

theorem exponential (n : ℕ) : gain n + 1 = 2^(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [gain,pow_succ _ (n+1)]; omega

private theorem positive (n : ℕ) : 0 < gain n := by cases n <;> simp [gain]

theorem exact_prefix (n : ℕ) (y : Stream) :
    ∃ x : Stream, x 0 = decode n y ∧ ∀ i ≤ n, readout n x i = y i := by
  induction n generalizing y with
  | zero => exact ⟨y,rfl,by simp [readout]⟩
  | succ n ih =>
    obtain ⟨z,h,g⟩ := ih (tail y)
    let x : Stream := fun i => Nat.casesOn i (decode (n+1) y) z
    refine ⟨x,rfl,?_⟩
    intro i le
    cases i with
    | zero =>
      change (if 0 < n+1 then decode (n+1) y - (2:ℕ) • z 0 else _) = _
      rw [ite_eq_left (by omega),decode,h,add_sub_cancel_right]
    | succ i =>
      simpa [readout,edge,x,tail] using g i (by omega)

theorem error_bound (n : ℕ) (y x : Stream) (ε : ℝ) (fit : Fits n y x ε) :
    ‖x 0 - decode n y‖ ≤ (gain n:ℝ)*ε := by
  induction n generalizing y x with
  | zero => simpa [readout,decode,gain] using fit 0 le_rfl
  | succ n ih =>
    have t : Fits n (tail y) (tail x) ε := by
      intro i le
      simpa [readout,tail,edge] using fit (i+1) (by omega)
    have b := ih _ _ t
    have a : ‖edge x 0-y 0‖ ≤ ε := by simpa [readout] using fit 0 (by omega)
    have eq : x 0-decode (n+1) y =
        edge x 0-y 0 + (2:ℕ) • (tail x 0-decode n (tail y)) := by
      rw [decode,smul_sub]
      unfold edge tail
      abel
    rw [eq,gain]
    apply (norm_add_le _ _).trans
    apply (add_le_add a (norm_nsmul_le.trans (mul_le_mul_of_nonneg_left b
      (Nat.cast_nonneg 2 : (0:ℝ) ≤ ↑(2:ℕ))))).trans
    push_cast
    exact le_of_eq (by ring)

theorem shift (n : ℕ) (y : Stream) (r : C) :
    decode n (fun i => y i+r) = decode n y + gain n • r := by
  induction n generalizing y with
  | zero => simp [decode,gain]
  | succ n ih =>
    rw [decode,decode,gain,add_smul,one_smul,mul_smul]
    change y 0+r + (2:ℕ) • decode n (fun i => tail y i+r) = _
    rw [ih,smul_add]
    abel

theorem feasible (n : ℕ) (y : Stream) (a : C) (ε : ℝ) :
    (∃ x : Stream, x 0 = a ∧ Fits n y x ε) ↔
      ‖a-decode n y‖ ≤ (gain n:ℝ)*ε := by
  constructor
  · rintro ⟨x,rfl,f⟩
    exact error_bound n y x ε f
  · intro b
    obtain ⟨r,e,g⟩ := lift_small (positive n) (a-decode n y)
    have h := (mul_le_mul_iff_right₀ (show (0:ℝ) < gain n by exact_mod_cast positive n)).mp
      (g.trans_le b)
    obtain ⟨x,u,v⟩ := exact_prefix n (fun i => y i+r)
    refine ⟨x,by rw [u,shift,e,add_sub_cancel],?_⟩
    intro i le
    rw [v i le,add_sub_cancel_left]
    exact h

theorem blind (n : ℕ) (y : Stream) (ε : ℝ) :
    (∀ a : C, ∃ x : Stream, x 0 = a ∧ Fits n y x ε) ↔
      1/2 ≤ (gain n:ℝ)*ε := by
  simp only [feasible]
  constructor
  · intro h
    have a := h ((↑((1:ℝ)/2) : C) + decode n y)
    rw [add_sub_cancel_right,(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr
      (by norm_num),abs_of_pos (by norm_num)] at a
    exact a
  · intro h a
    apply le_trans _ h
    simpa using (AddCircle.norm_le_half_period (1:ℝ)
      (x:=a-decode n y) (by norm_num))

private def half : C := ↑((1:ℝ)/2)
private theorem twice : (2:ℕ) • half = 0 := by
  unfold half
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul]
  exact (AddCircle.coe_eq_zero_iff _).mpr ⟨1,by norm_num⟩

private theorem distinct : half ≠ 0 := by
  have h : ‖half‖ = 1/2 := by
    unfold half
    rw [(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr (by norm_num)]
    norm_num
  intro e
  rw [e,norm_zero] at h
  norm_num at h

private def root (x : C) : C := (lift_small (m:=2) (by decide) x).choose
private theorem double_root (x : C) : (2:ℕ) • root x = x :=
  (lift_small (m:=2) (by decide) x).choose_spec.1

def unfoldBits (y : Stream) (a : C) (b : ℕ → Bool) : Stream
  | 0 => a
  | n+1 => root (unfoldBits y a b n - y n) + if b n then half else 0

theorem hidden (y : Stream) (a : C) (b : ℕ → Bool) :
    unfoldBits y a b 0 = a ∧ edge (unfoldBits y a b) = y := by
  refine ⟨rfl,?_⟩
  funext i
  unfold edge
  rw [unfoldBits,smul_add,double_root]
  split <;> simp [twice]

theorem faithful (y : Stream) (a : C) : Function.Injective (unfoldBits y a) := by
  intro b c e
  funext i
  have eq := congrFun e (i+1)
  rw [unfoldBits,unfoldBits,congrFun e i] at eq
  have f := add_left_cancel eq
  cases h : b i <;> cases k : c i <;> simp_all [distinct]

private theorem alternatives (x : C) (kill : (2:ℕ) • x = 0) : x = 0 ∨ x = half := by
  let r := (AddCircle.equivIco (1:ℝ) 0 x).val
  have lo : 0 ≤ r := (AddCircle.equivIco (1:ℝ) 0 x).property.1
  have hi : r < 1 := by simpa [r] using (AddCircle.equivIco (1:ℝ) 0 x).property.2
  have eq : (↑r : C) = x := AddCircle.coe_equivIco
  rw [← eq,← AddCircle.coe_nsmul,nsmul_eq_mul] at kill
  obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_iff _).mp kill
  rw [zsmul_eq_mul,mul_one] at hm
  push_cast at hm
  have ml : (0:ℤ) ≤ m := by exact_mod_cast (show (0:ℝ) ≤ m by linarith)
  have mh : m < 2 := by exact_mod_cast (show (m:ℝ) < 2 by linarith)
  interval_cases m
  · norm_num at hm
    left
    rw [← eq,show r = 0 by linarith]
    simp
  · norm_num at hm
    right
    rw [← eq,show r = 1/2 by linarith]
    rfl

theorem all_histories (y : Stream) (a : C) (x : Stream) :
    (x 0 = a ∧ edge x = y) ↔ ∃! b, unfoldBits y a b = x := by
  constructor
  · rintro ⟨head,obs⟩
    classical
    let b (i : ℕ) : Bool := decide (x (i+1) - root (x i-y i) = half)
    have eq : unfoldBits y a b = x := by
      funext i
      induction i with
      | zero => exact head.symm
      | succ i ih =>
        have e : (2:ℕ) • (x (i+1) - root (x i-y i)) = 0 := by
          rw [smul_sub,double_root,← obs]
          unfold edge
          abel
        rw [unfoldBits,ih]
        rcases alternatives _ e with z|z
        · have ne := show x (i+1) - root (x i-y i) ≠ half by rw [z]; exact distinct.symm
          have h : b i = false := by simp [b,ne]
          rw [h,ite_eq_right_iff.mpr (by simp),add_zero,← sub_eq_zero.mp z]
        · have h : b i = true := by simp [b,z]
          rw [h,ite_eq_left rfl,← z]
          abel
    exact ⟨b,eq,fun c hc => faithful y a (hc.trans eq.symm)⟩
  · rintro ⟨b,rfl,_⟩
    exact hidden y a b

open Filter Topology

theorem continuous_bits (y : Stream) (a : C) : Continuous (unfoldBits y a) := by
  apply continuous_pi
  intro i
  rw [continuous_iff_continuousAt]
  intro b
  have localEq (n : ℕ) : ∀ᶠ c in 𝓝 b, unfoldBits y a b n = unfoldBits y a c n := by
    induction n with
    | zero => exact Eventually.of_forall fun _ => rfl
    | succ n ih =>
      have st : ∀ᶠ c in 𝓝 b, c n = b n :=
        (isOpen_discrete ({b n} : Set Bool)).preimage
          (continuous_apply (A:=fun _ : ℕ => Bool) n) |>.eventually_mem (by simp)
      filter_upwards [ih,st] with c eq same
      rw [unfoldBits,unfoldBits,eq,same]
  exact (continuousAt_const (y:=unfoldBits y a b i)).congr (localEq i)

abbrev Fibre (y : Stream) (a : C) := {x : Stream // x 0 = a ∧ edge x = y}

theorem cantor (y : Stream) (a : C) : Nonempty ((ℕ → Bool) ≃ₜ Fibre y a) := by
  let f : (ℕ → Bool) → Fibre y a := fun b => ⟨unfoldBits y a b,hidden y a b⟩
  have bij : Function.Bijective f := by
    constructor
    · intro b c eq
      exact faithful y a (congrArg Subtype.val eq)
    · intro x
      obtain ⟨b,h,_⟩ := (all_histories y a x.val).mp x.property
      exact ⟨b,Subtype.ext h⟩
  have cont : Continuous (Equiv.ofBijective f bij) :=
    (continuous_bits y a).subtype_mk (fun b => hidden y a b)
  exact ⟨cont.homeoOfEquivCompactToT2⟩

theorem pointwise_limit (x : Stream) :
    Tendsto (fun n => readout n x) atTop (𝓝 (edge x)) := by
  rw [tendsto_pi_nhds]
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i] with n hn
  simp [readout,hn]

theorem no_decoder : ¬ ∃ f : Stream → C, ∀ x, f (edge x) = x 0 := by
  rintro ⟨f,h⟩
  have fixed (a : C) : f 0 = a := by
    obtain ⟨u,v⟩ := hidden 0 a (fun _ => false)
    exact v ▸ ((h _).trans u)
  exact distinct ((fixed half).symm.trans (fixed 0))

private theorem bij (n : ℕ) : Function.Bijective (readout n) := by
  induction n with
  | zero =>
    have h : readout 0 = id := by funext x i; simp [readout]
    rw [h]
    exact Function.bijective_id
  | succ n ih =>
    let shear (x : Stream) (i : ℕ) := if i = n then edge x n else x i
    let undo (x : Stream) (i : ℕ) := if i = n then x n + (2:ℕ) • x (n+1) else x i
    have inv : Function.Bijective shear := by
      have l : Function.LeftInverse undo shear := by
        intro x
        funext i
        by_cases e : i = n <;> simp [undo,shear,e,edge]
      have r : Function.RightInverse undo shear := by
        intro x
        funext i
        by_cases e : i = n <;> simp [undo,shear,e,edge]
      exact ⟨l.injective,r.surjective⟩
    have h : readout (n+1) = shear ∘ readout n := by
      funext x i
      rcases lt_trichotomy i n with lt|eq|gt
      · simp [shear,readout,lt,lt.ne,show i < n+1 by omega]
      · simp [shear,readout,edge,eq]
      · simp [shear,readout,gt.ne',not_lt.mpr gt.le,not_le.mpr gt]
    rw [h]
    exact inv.comp ih

theorem reversible (n : ℕ) : ∃ f : Stream ≃ₜ Stream, ⇑f = readout n := by
  have cont : Continuous (readout n) := by
    apply continuous_pi
    intro i
    by_cases e : i < n
    · simp only [readout,e,↓reduceIte,edge,two_smul]
      fun_prop
    · simpa [readout,e] using (continuous_apply (A:=fun _ : ℕ => C) i)
  have c : Continuous (Equiv.ofBijective (readout n) (bij n)) := cont
  exact ⟨c.homeoOfEquivCompactToT2,rfl⟩

end
end DeepThought.BoundaryPhase
