import AdaptiveDepth
noncomputable section
namespace DeepThought.JointCost
open RootCoin AdaptiveDepth

-- m is the current accessible level. b counts all remaining actions.
inductive Strategy (d : ℕ) : ℕ → ℕ → Type
  | stop {m b} (f : ℝ) (lo : 0 ≤ f) (hi : f ≤ 1) : Strategy d m b
  | move {m b} (next : Strategy d (m+1) b) : Strategy d m (b+1)
  | ask {m b} (s : ℝ) (lo : 0 ≤ s) (le : s ≤ ceiling d m)
      (next : Bool → Strategy d m b) : Strategy d m (b+1)

variable {d m b : ℕ}

def prob : {m b : ℕ} → Strategy d m b → Bool → ℝ
  | _,_,.stop f _ _,_ => f
  | _,_,.move next,z => prob next z
  | _,_,.ask s _ _ next,z => ∑ y : Bool, ticket s z y * prob (next y) z

theorem limits (d m : ℕ) (h : m ≤ d) : 0 ≤ ceiling d m ∧ ceiling d m < 1 := by
  unfold ceiling
  constructor
  · exact div_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by positivity)
  · rw [div_lt_iff₀ (by positivity : (0:ℝ) < 2^d)]
    linarith [pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h]

theorem add (d m b : ℕ) : ceiling d m + ceiling d (m+b) ≤ ceiling d (m+b+1) := by
  unfold ceiling
  rw [← add_div,pow_succ]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_add_right m b)]

theorem combine {S r s x y : ℝ} (h : r+s ≤ S) (hs : 0 ≤ s)
    (hr : 0 ≤ r) (hu : r < 1) (hS : S < 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ih : (1-r)*x ≤ (1+r)*y) (z w v : Bool) :
    (1-S)*(ticket s z v*x) ≤ (1+S)*(ticket s w v*y) := by
  have pos : 0 ≤ S := by linarith
  have a : (1-S)*(1+s)*(1+r) ≤ (1+S)*(1-s)*(1-r) := by
    linarith [mul_nonneg (mul_nonneg pos hs) hr]
  have l : ticket s z v ≤ (1+s)/2 := by unfold ticket; split <;> linarith
  have u : (1-s)/2 ≤ ticket s w v := by unfold ticket; split <;> linarith
  have mid : (1-S)*(1+s)*x ≤ (1+S)*(1-s)*y := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < 1-r)
    linarith only [mul_le_mul_of_nonneg_right a hy,
      mul_le_mul_of_nonneg_left ih (mul_nonneg (by linarith : 0 ≤ 1-S) (by linarith : 0 ≤ 1+s))]
  linarith only [mid,
    mul_le_mul_of_nonneg_right l (mul_nonneg (by linarith : 0 ≤ 1-S) hx),
    mul_le_mul_of_nonneg_right u (mul_nonneg (by linarith : 0 ≤ 1+S) hy)]

def limit (d m : ℕ) : ℕ → ℝ
  | 0 => 0
  | b+1 => ceiling d (m+b)

theorem rangeLimit (h : m+b ≤ d+1) : 0 ≤ limit d m b ∧ limit d m b < 1 := by
  cases b with
  | zero => simp [limit]
  | succ b => exact limits d (m+b) (by omega)

theorem bound (a : Strategy d m b) (h : m+b ≤ d+1) :
    (∀ z, 0 ≤ prob a z) ∧ ∀ z w,
    (1-limit d m b)*prob a z ≤ (1+limit d m b)*prob a w := by
  induction a with
  | stop f lo hi =>
    refine ⟨fun _ => lo,fun z w => ?_⟩
    simp only [prob]
    nlinarith [(rangeLimit h).1]
  | @move m b next ih =>
    have t := ih (by omega)
    cases b with
    | zero =>
      cases next
      simp only [prob,limit,add_zero] at t ⊢
      exact ⟨t.1,fun z w => by nlinarith [(limits d m (by omega)).1,t.1 z,t.2 z w]⟩
    | succ b =>
      rw [show limit d m (b+1+1) = limit d (m+1) (b+1) by
        simp only [limit]; rw [show m+(b+1) = m+1+b by omega]]
      exact t
  | @ask m b s lo le next ih =>
    have r := rangeLimit (d:=d) (m:=m) (b:=b) (by omega)
    have u := (rangeLimit h).2
    have l : limit d m b+s ≤ limit d m (b+1) := by
      cases b with
      | zero => simpa [limit] using le
      | succ b => simp only [limit,← Nat.add_assoc]; linarith [add d m b]
    have ih' := fun y => ih y (by omega)
    constructor
    · intro z
      rw [prob]
      apply Finset.sum_nonneg
      intro y _
      exact mul_nonneg (by unfold ticket; split <;> linarith [r.1]) ((ih' y).1 z)
    · intro z w
      rw [prob,prob,Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_le_sum fun y _ =>
        combine l lo r.1 r.2 u ((ih' y).1 z) ((ih' y).1 w) ((ih' y).2 z w) z w y

theorem complement (a : Strategy d m b) :
    ∃ c : Strategy d m b, ∀ z, prob c z = 1-prob a z := by
  induction a with
  | stop f l h => exact ⟨.stop (1-f) (by linarith) (by linarith),fun _ => rfl⟩
  | move _ ih =>
    obtain ⟨c,h⟩ := ih
    exact ⟨.move c,h⟩
  | ask s l h next ih =>
    choose c hc using ih
    refine ⟨.ask s l h c,fun z => ?_⟩
    rw [prob,prob]
    cases z <;> simp [ticket,hc] <;> ring

theorem simulate (a : Strategy d 1 (b+1)) (h : b+1 ≤ d) :
    ∃ f : Bool → ℝ, (∀ y, 0 ≤ f y ∧ f y ≤ 1) ∧
      ∀ z, prob a z = ∑ y : Bool, ticket (ceiling d (b+1)) z y * f y := by
  let S := ceiling d (b+1)
  have pos : 0 < S := by
    unfold S ceiling
    exact div_pos (sub_pos.mpr (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero b))) (by positivity)
  obtain ⟨c,hc⟩ := complement a
  have L := (bound a (by omega)).2
  have U := (bound c (by omega)).2
  simp only [limit,Nat.add_comm 1 b,hc] at L U
  let f := fun y : Bool => ((1+S)*prob a y - (1-S)*prob a (!y))/(2*S)
  refine ⟨f,fun y => ?_,fun z => ?_⟩
  · have l : (1-S)*prob a (!y) ≤ (1+S)*prob a y := L (!y) y
    have u : (1-S)*(1-prob a (!y)) ≤ (1+S)*(1-prob a y) := U (!y) y
    exact ⟨div_nonneg (sub_nonneg.mpr l) (by positivity),
      (div_le_iff₀ (by positivity : 0 < 2*S)).mpr (by linarith)⟩
  · change prob a z = ∑ y : Bool, ticket S z y * f y
    cases z <;> simp [ticket,f] <;> field_simp <;> ring

theorem late (d m b : ℕ) (f : Bool → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) :
    ∃ a : Strategy d m (b+1), ∀ z,
      prob a z = ∑ y : Bool, ticket (ceiling d (m+b)) z y * f y := by
  induction b generalizing m with
  | zero =>
    have lo : 0 ≤ ceiling d m := div_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by positivity)
    exact ⟨.ask _ lo le_rfl (fun y => .stop _ (hf y).1 (hf y).2),fun _ => rfl⟩
  | succ b ih =>
    obtain ⟨a,e⟩ := ih (m+1)
    rw [show m+(b+1) = m+1+b by omega]
    exact ⟨.move a,e⟩

theorem accuracy (d b : ℕ) (h : b+1 ≤ d) :
    IsGreatest (Set.range (fun a : Strategy d 1 (b+1) =>
      (prob a true + (1-prob a false))/2)) ((1+ceiling d (b+1))/2) := by
  constructor
  · obtain ⟨a,e⟩ := late d 1 b (fun y => if y then 1 else 0) (by intro y; cases y <;> norm_num)
    refine ⟨a,?_⟩
    simp [e,ticket,Nat.add_comm 1 b]
    ring
  · rintro _ ⟨a,rfl⟩
    obtain ⟨c,hc⟩ := complement a
    have l := (bound a (by omega)).2 true false
    have u := (bound c (by omega)).2 false true
    simp only [limit,Nat.add_comm 1 b,hc] at l u
    linarith

end DeepThought.JointCost
