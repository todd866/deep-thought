import SlipDrag
namespace DeepThought.SlipCode
open PhaseTravel SlipSpacing SlipDrag Finset
noncomputable section
variable {b : ℝ}

def Optimal (b : ℝ) (p : Motion) :=
  ∀ n, Budget (3*b) b p n (n * low (3*b) b)

private theorem tight (f : ℕ → ℝ) (c : ℝ) (l : ∀ i, c ≤ f i)
    (h : ∀ n : ℕ, (∑ i ∈ range n, f i) ≤ n*c) (i : ℕ) : f i = c := by
  have u := h (i+1)
  rw [sum_range_succ,Nat.cast_succ] at u
  have v : (i:ℝ)*c ≤ ∑ j ∈ range i, f j := by
    simpa using (sum_le_sum (s:=range i) (fun j _ => l j))
  exact le_antisymm (by linarith) (l i)

theorem saturated (hb : 0 < b) {p : Motion} (h : Optimal b p) (i : ℕ) :
    site (3*b) b p i = low (3*b) b :=
  tight _ _ (independent le_rfl hb.le p) (fun n => endpoints p n (h n)) i

theorem split_cost (p : Motion) (i : ℕ) (t : unitInterval)
    (l : 0 < (t:ℝ)) (r : (t:ℝ) < 1) :
    (step (3*b) b p i 0 t + step (3*b) b p i t 1 - site (3*b) b p i) *
      ((t:ℝ)*(1-t)) =
      b * (3*(p.f i t - (t:ℝ)*Travel p i)^2 +
        (delta p i t - (t:ℝ)*winding p i)^2) := by
  have u := sub_pos.mpr r
  simp only [step,delta,site,Travel,winding,Set.Icc.coe_zero,Set.Icc.coe_one,p.start,sub_zero]
  field_simp
  ring

theorem linear (hb : 0 < b) {p : Motion} (h : Optimal b p)
    (i : ℕ) (t : unitInterval) : p.f i t = (t:ℝ)*Travel p i := by
  rcases t.property.1.eq_or_lt with z|l
  · have e : t = 0 := Subtype.ext z.symm
    simp [e,p.start]
  rcases t.property.2.eq_or_lt with z|r
  · have e : t = 1 := Subtype.ext z
    simp [e,Travel]
  let times : ℕ → unitInterval := fun k => if k = 0 then 0 else if k = 1 then t else 1
  have mono : Monotone times := by
    intro j k le
    by_cases a : j = 0
    · simp [times,a]
    by_cases c : k = 1
    · rw [show j = k by omega]
    have z : times k = 1 := by simp [times,c,show k ≠ 0 by omega]
    rw [z]; exact (times j).property.2
  let f (j : ℕ) := step (3*b) b p j 0 t + step (3*b) b p j t 1
  have u (n : ℕ) : (∑ j ∈ range n, f j) ≤ n * low (3*b) b := by
    simpa [sum_range_succ,f,times] using h n 2 times mono rfl rfl
  have g (j) : (f j-low (3*b) b)*((t:ℝ)*(1-t)) =
      b * (3*(p.f j t - (t:ℝ)*Travel p j)^2 +
        (delta p j t - (t:ℝ)*winding p j)^2) := by
    rw [← saturated hb h j]
    exact split_cost p j t l r
  have lower (j) : low (3*b) b ≤ f j := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ (mul_pos l (sub_pos.mpr r))
    rw [g]
    positivity
  have e := g i
  rw [tight f _ lower u i,sub_self,zero_mul] at e
  have zero := (mul_eq_zero.mp e.symm).resolve_left hb.ne'
  nlinarith [sq_nonneg (delta p i t - (t:ℝ)*winding p i)]

theorem cost_choices (hb : 0 < b) {p : Motion} (i : ℕ)
    (cost : site (3*b) b p i = low (3*b) b) :
    Travel p i = offset i ∨ Travel p i = -2 * offset i := by
  unfold site low at cost
  have e : 3 * Travel p i ^ 2 + winding p i ^ 2 = 4/3 := by
    apply mul_left_cancel₀ hb.ne'
    linarith
  have hi : Travel p i ^ 2 ≤ 4/9 := by nlinarith [sq_nonneg (winding p i)]
  have bounds : -2/3 ≤ Travel p i ∧ Travel p i ≤ 2/3 :=
    ⟨by nlinarith,by nlinarith⟩
  have eq : (↑(Travel p i-offset i) : HarmonicGrid.C) = 0 := by
    rw [Travel,AddCircle.coe_sub,p.finish,sub_self]
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff _).mp eq
  rw [zsmul_eq_mul,mul_one] at hk
  have v := abs_le.mp (size i).le
  have kl : -1 ≤ k := by exact_mod_cast (show (-1:ℝ) ≤ k by linarith)
  have kr : k ≤ 1 := by exact_mod_cast (show (k:ℝ) ≤ 1 by linarith)
  interval_cases k
  · norm_num at hk; right; linarith
  · norm_num at hk; left; linarith
  · norm_num at hk; right; linarith

theorem choices (hb : 0 < b) {p : Motion} (h : Optimal b p) (i : ℕ) :
    Travel p i = offset i ∨ Travel p i = -2 * offset i :=
  cost_choices hb i (saturated hb h i)

theorem classification (hb : 0 < b) (p : Motion) :
    Optimal b p ↔ ∃ w, Allowed w ∧ p = drive w := by
  constructor
  · intro h
    classical
    let w (i : ℕ) : Bool := decide (Travel p i ≠ offset i)
    have val (i) : Travel p i = turn w i := by
      unfold turn w
      by_cases e : Travel p i = offset i
      · simp [e]
      · simp only [decide_eq_true e,↓reduceIte]
        exact (choices hb h i).resolve_left e
    have eq : p = drive w := by
      have fe : p.f = (drive w).f := by
        funext i
        apply ContinuousMap.ext
        intro t
        rw [linear hb h,val]
        rfl
      cases p
      congr
    exact ⟨w,(critical hb w).mp (eq ▸ h),eq⟩
  · rintro ⟨w,hw,rfl⟩
    exact (critical hb w).mpr hw

def read (p : Motion) (i : ℕ) : Bool :=
  decide (‖record p i mid‖ = 0)

theorem signal (w : ℕ → Bool) (ok : Allowed w) (i : ℕ) :
    ‖record (drive w) i mid‖ = if w i then 0 else 1/2 := by
  let r := (1:ℝ)/2 * turn w i - 2*(1/2 * turn w (i+1))
  have e : |r| = if w i then 0 else 1/2 := by
    unfold r turn
    rw [offset]
    cases h : w i
    · cases w (i+1)
      · simp only [Bool.false_eq_true,↓reduceIte]
        rw [show (1:ℝ)/2 * offset i - 2*(1/2 * -offset i) =
          3/2*offset i by ring,abs_mul,size]
        norm_num
      · simp only [Bool.false_eq_true,↓reduceIte]
        rw [show (1:ℝ)/2 * offset i - 2*(1/2 * (-2 * -offset i)) =
          -3/2*offset i by ring,abs_mul,size]
        norm_num
    · simp [ok i h]
  change ‖(↑r : HarmonicGrid.C)‖ = _
  have g : ‖(↑r : HarmonicGrid.C)‖ = |r| :=
    (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr (by rw [e,abs_one]; split <;> norm_num)
  rw [g,e]

theorem midpoint (w : ℕ → Bool) (ok : Allowed w) : read (drive w) = w := by
  funext i
  simp only [read,signal w ok]
  cases w i <;> norm_num

def scan : ℕ → (ℕ → Bool) → List Bool
  | 0, _ => []
  | n+1, w => w 0 :: scan n (fun i => w (i+1))

def words : ℕ → Finset (List Bool)
  | 0 => {[]}
  | 1 => {[false],[true]}
  | n+2 => (words (n+1)).image (fun v => false :: v) ∪
      (words n).image (fun v => true :: false :: v)

theorem count (n : ℕ) : (words n).card = Nat.fib (n+2) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n a c =>
    have dis : Disjoint ((words (n+1)).image (fun v => false :: v))
        ((words n).image (fun v => true :: false :: v)) := by
      rw [disjoint_left]
      intro v h g
      obtain ⟨u,_,rfl⟩ := mem_image.mp h
      simp at g
    rw [words,card_union_of_disjoint dis,
      card_image_of_injective _ (by intro x y e; simpa using e),
      card_image_of_injective _ (by intro x y e; simpa using e),
      c,a,Nat.fib_add_two (n:=n+2),Nat.add_comm]

private def put (a : Bool) (w : ℕ → Bool) : ℕ → Bool
  | 0 => a
  | i+1 => w i

private theorem extend {w : ℕ → Bool} (h : Allowed w) (a : Bool)
    (g : a = true → w 0 = false) : Allowed (put a w) := by
  rintro (_|i)
  · exact g
  · exact h i

theorem language (n : ℕ) (v : List Bool) :
    v ∈ words n ↔ ∃ w, Allowed w ∧ scan n w = v := by
  induction n using Nat.twoStepInduction generalizing v with
  | zero =>
    constructor
    · intro h
      exact ⟨fun _ => false,by simp [Allowed],by simpa [words,scan] using (mem_singleton.mp h).symm⟩
    · rintro ⟨w,_,rfl⟩
      simp [scan,words]
  | one =>
    constructor
    · simp only [words,mem_insert,mem_singleton]
      rintro (rfl|rfl)
      · exact ⟨fun _ => false,by simp [Allowed],rfl⟩
      · exact ⟨put true (fun _ => false),extend (by simp [Allowed]) _ (by simp),rfl⟩
    · rintro ⟨w,_,rfl⟩
      cases e : w 0 <;> simp [scan,words,e]
  | more n a c =>
    rw [words,mem_union,mem_image,mem_image]
    constructor
    · rintro (⟨u,m,rfl⟩|⟨u,m,rfl⟩)
      · obtain ⟨w,h,rfl⟩ := (c u).mp m
        exact ⟨put false w,extend h _ (by simp),rfl⟩
      · obtain ⟨w,h,rfl⟩ := (a u).mp m
        exact ⟨put true (put false w),extend (extend h _ (by simp)) _ (fun _ => rfl),rfl⟩
    · rintro ⟨w,h,rfl⟩
      rw [scan]
      cases e : w 0
      · exact Or.inl ⟨_,(c _).mpr ⟨fun i => w (i+1),fun i => h (i+1),rfl⟩,rfl⟩
      · rw [scan,show w (0+1) = false from h 0 e]
        exact Or.inr ⟨_,(a _).mpr ⟨fun i => w (i+1+1),fun i => h (i+1+1),rfl⟩,rfl⟩

theorem records (hb : 0 < b) (n : ℕ) (v : List Bool) :
    v ∈ words n ↔ ∃ p, Optimal b p ∧ scan n (read p) = v := by
  rw [language]
  constructor
  · rintro ⟨w,h,rfl⟩
    exact ⟨drive w,(critical hb _).mpr h,by rw [midpoint w h]⟩
  · rintro ⟨p,h,rfl⟩
    obtain ⟨w,g,rfl⟩ := (classification hb _).mp h
    exact ⟨w,g,by rw [midpoint w g]⟩

end
end DeepThought.SlipCode
