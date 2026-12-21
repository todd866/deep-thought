import Mathlib
namespace DeepThought.FivePhase
noncomputable section

def height (t : ℝ) := max (t/9) (9*t-80)

theorem bounds (x : ℝ) (hx : 0 ≤ x) (h : x ≤ 10) :
    x/9 ≤ height x ∧ height x ≤ x ∧ x-height x ≤ 8*(10-x) := by
  unfold height
  have u := le_max_right (x/9) (9*x-80)
  exact ⟨le_max_left _ _,max_le (by linarith) (by linarith), by linarith⟩

theorem slopes (x y : ℝ) (h : x ≤ y) :
    y-x ≤ 9*(height y-height x) ∧ height y-height x ≤ 9*(y-x) := by
  unfold height
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def radial (x : E) := (height ‖x‖ / ‖x‖) • x

theorem magnitude (x : E) : ‖radial x‖ = height ‖x‖ := by
  by_cases h : x = 0
  · simp [h,radial,height]
  have p := norm_pos_iff.mpr h
  have q : 0 ≤ height ‖x‖ := le_trans (by positivity) (le_max_left _ _)
  rw [radial,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg q p.le),div_mul_cancel₀ _ p.ne']

theorem covers (y : E) (h : ‖y‖ ≤ 10) : ∃ x : E, ‖x‖ ≤ 10 ∧ radial x = y := by
  by_cases z : y = 0
  · exact ⟨0,by simp,by simp [radial,z]⟩
  have p := norm_pos_iff.mpr z
  let t := min (9*‖y‖) ((‖y‖+80)/9)
  have u : 0 < t := lt_min (by positivity) (by positivity)
  have r : height t = ‖y‖ := by
    unfold height t
    simp only [min_def,max_def]
    split_ifs <;> linarith
  let x := (t/‖y‖) • y
  have e : ‖x‖ = t := by
    unfold x; rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos u p),div_mul_cancel₀ _ p.ne']
  refine ⟨x,?_,?_⟩
  · rw [e]; exact le_trans (min_le_right _ _) (by linarith)
  · rw [radial,e,r]
    unfold x
    rw [smul_smul,show ‖y‖ / t * (t/‖y‖) = 1 by field_simp,one_smul]

theorem compress (x : E) (h : ‖x‖ ≤ 9) : ‖radial x‖ ≤ 1 := by
  rw [magnitude,height]
  exact max_le (by linarith) (by linarith)

theorem radialBound (x y : E) (a b : ℝ) (ha : 0 ≤ a) (ua : a ≤ 9)
    (u : 0 ≤ b*‖y‖-a*‖x‖ ∧ b*‖y‖-a*‖x‖ ≤ 9*(‖y‖-‖x‖))
    (_ord : ‖x‖ ≤ ‖y‖) :
    dist (a • x) (b • y) ≤ 18*dist x y := by
  have v : |a*‖y‖ - b*‖y‖| ≤ 9*(‖y‖-‖x‖) := by
    apply abs_le.mpr
    constructor <;> nlinarith
  have q := dist_triangle (a • x) (a • y) (b • y)
  rw [dist_eq_norm (a • x) (a • y),← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,
      dist_eq_norm (a • y),← sub_smul,norm_smul,Real.norm_eq_abs] at q
  have w := norm_sub_norm_le y x
  rw [← dist_eq_norm,dist_comm] at w
  rw [← dist_eq_norm] at q
  rw [← sub_mul,abs_mul,abs_of_nonneg (norm_nonneg y)] at v
  nlinarith [dist_nonneg (x := x) (y := y)]

theorem scales (x : E) (hx : ‖x‖ ≤ 10) :
    (∃ a : ℝ, 0 ≤ a ∧ a ≤ 9 ∧ radial x = a • x ∧ a*‖x‖ = height ‖x‖) ∧
    (∃ a : ℝ, 0 ≤ a ∧ a ≤ 9 ∧ x = a • radial x ∧ a*‖radial x‖ = ‖x‖) := by
  by_cases h : x = 0
  · subst x; constructor <;> exact ⟨0,by norm_num,by norm_num,by simp [radial],by simp [height]⟩
  have p := norm_pos_iff.mpr h
  have q := bounds _ p.le hx
  have u : 0 < height ‖x‖ := by linarith
  constructor
  · exact ⟨_,(div_pos u p).le,(div_le_iff₀ p).mpr (by linarith),rfl,div_mul_cancel₀ _ p.ne'⟩
  · refine ⟨_,(div_pos p u).le,(div_le_iff₀ u).mpr (by linarith),?_,?_⟩
    · rw [radial,smul_smul,show ‖x‖ / height ‖x‖ * (height ‖x‖ / ‖x‖) = 1 by field_simp,one_smul]
    · rw [magnitude,div_mul_cancel₀ _ u.ne']

theorem ordered (x y : E) (hx : ‖x‖ ≤ 10) (hy : ‖y‖ ≤ 10) (h : ‖x‖ ≤ ‖y‖) :
    dist (radial x) (radial y) ≤ 18*dist x y ∧ dist x y ≤ 18*dist (radial x) (radial y) := by
  have s := slopes _ _ h
  constructor
  · obtain ⟨a,u,v,ax,ea⟩ := (scales x hx).1
    obtain ⟨b,_,_,byy,eb⟩ := (scales y hy).1
    rw [ax,byy]
    apply radialBound _ _ _ _ u v _ h
    rw [ea,eb]
    constructor <;> linarith
  · obtain ⟨a,u,v,ax,ea⟩ := (scales x hx).2
    obtain ⟨b,_,_,byy,eb⟩ := (scales y hy).2
    have m : ‖radial x‖ ≤ ‖radial y‖ := by rw [magnitude,magnitude]; linarith
    have t := radialBound _ _ a b u v (by
      rw [ea,eb,magnitude,magnitude]
      constructor <;> linarith) m
    rwa [← ax,← byy] at t

theorem localMap (x y : E) (hx : ‖x‖ ≤ 10) (hy : ‖y‖ ≤ 10) :
    dist (radial x) (radial y) ≤ 18*dist x y ∧ dist x y ≤ 18*dist (radial x) (radial y) := by
  rcases le_total ‖x‖ ‖y‖ with h|h
  · exact ordered x y hx hy h
  · rw [dist_comm x,dist_comm (radial x)]; exact ordered y x hy hx h

theorem motion (x : E) (hx : ‖x‖ ≤ 10) :
    dist x (radial x) ≤ 8*(10-‖x‖) ∧ dist x (radial x) ≤ 8*(10-‖radial x‖) := by
  have u := bounds _ (norm_nonneg x) hx
  have e : dist x (radial x) = ‖x‖ - height ‖x‖ := by
    by_cases h : x = 0
    · simp [h,radial,height]
    have p := norm_pos_iff.mpr h
    have a := (div_le_one p).mpr u.2.1
    rw [dist_eq_norm,radial]
    rw [show x - (height ‖x‖ / ‖x‖) • x = (1-height ‖x‖ / ‖x‖) • x by rw [sub_smul,one_smul],
      norm_smul, Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr a),sub_mul,one_mul,div_mul_cancel₀ _ p.ne']
  rw [e,magnitude]
  constructor <;> linarith

/-- Movement estimates for different patches. -/
theorem outside {X : Type} [MetricSpace X] (x y u v : X)
    (a : dist x u ≤ 8 * dist x y) (b : dist y v ≤ 8 * dist x y) :
    dist u v ≤ 18 * dist x y := by
  have p := dist_triangle u x y
  rw [dist_comm u x] at p
  linarith [dist_triangle u y v,dist_nonneg (x:=x) (y:=y)]

open Finset
variable {X I : Type} [MetricSpace X] [Fintype I]

/-- The geometric hypotheses are met on a length-50 circle. -/
structure Axis (X : Type) [MetricSpace X] where
  f : X → X
  lip : ∀ a b, dist (f a) (f b) ≤ 18*dist a b
  triple : ∀ a b c : X, dist a b ≤ 50/3 ∨ dist a c ≤ 50/3 ∨ dist b c ≤ 50/3
  toward : ∀ a b : X, ∃ u v : X, dist a u ≤ 8 ∧ dist b v ≤ 8 ∧
    dist u v ≤ max 0 (dist a b - 16)

def allowed (T : Axis X) (x z : X) := ∃ y, dist (T.f x) y ≤ 8 ∧ dist (T.f y) z ≤ 8

theorem idle (T : Axis X) (x : X) : allowed T x (T.f (T.f x)) :=
  ⟨T.f x,by simp,by simp⟩

theorem merge (T : Axis X) (a b : X) (h : dist (T.f a) (T.f b) ≤ 50/3) :
    ∃ z, allowed T a z ∧ allowed T b z := by
  obtain ⟨x,y,hx,hy,d⟩ := T.toward (T.f a) (T.f b)
  obtain ⟨u,v,hu,hv,e⟩ := T.toward (T.f x) (T.f y)
  have w : dist x y ≤ 2/3 := le_trans d (max_le (by norm_num) (by linarith))
  have q : u = v := dist_le_zero.mp (le_trans e (max_le le_rfl (by linarith [T.lip x y])))
  subst v
  exact ⟨u,⟨x,hx,hu⟩,⟨y,hy,hv⟩⟩

theorem reduce [DecidableEq X] (T : Axis X) (s : Finset X) (h : 2 < s.card) :
    ∃ g : X → X, (∀ x, allowed T x (g x)) ∧ (s.image g).card < s.card := by
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp h
  have pair : ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ dist (T.f x) (T.f y) ≤ 50/3 := by
    rcases T.triple (T.f a) (T.f b) (T.f c) with d|d|d
    · exact ⟨a,ha,b,hb,ab,d⟩
    · exact ⟨a,ha,c,hc,ac,d⟩
    · exact ⟨b,hb,c,hc,bc,d⟩
  obtain ⟨x,hx,y,hy,ne,d⟩ := pair
  obtain ⟨z,p,q⟩ := merge T x y d
  let g := fun i => if i=x ∨ i=y then z else T.f (T.f i)
  refine ⟨g,?_,lt_of_le_of_ne card_image_le ?_⟩
  · intro i
    by_cases t : i=x ∨ i=y
    · simp only [g,ite_eq_left t]
      rcases t with rfl|rfl <;> assumption
    · simpa [g,t] using idle T i
  · intro e
    exact ne (card_image_iff.mp e hx hy (by simp [g]))

theorem independent (T U : Axis X) (A : I → Set (X × X))
    (nonempty : ∀ i, (A i).Nonempty) (dis : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (stable : ∀ i x y u v, (x,y) ∈ A i → allowed T x u → allowed U y v → (u,v) ∈ A i) :
    Fintype.card I ≤ 4 := by
  classical
  let size := fun (x : I → X) => (univ.image x).card
  let P := fun k => ∃ x y : I → X, (∀ i, (x i,y i) ∈ A i) ∧ size x + size y = k
  choose w hw using nonempty
  have e : ∃ k, P k := ⟨_,fun i => (w i).1,fun i => (w i).2,hw,rfl⟩
  obtain ⟨x,y,hxy,m⟩ := Nat.find_spec e
  have lower (g f : X → X) (hg : ∀ i, allowed T i (g i)) (hf : ∀ i, allowed U i (f i)) :
      size x + size y ≤ ((univ.image x).image g).card + ((univ.image y).image f).card := by
    rw [m,image_image,image_image]
    exact Nat.find_min' e ⟨g ∘ x,f ∘ y,fun i => stable i _ _ _ _ (hxy i) (hg _) (hf _),rfl⟩
  have sx : size x ≤ 2 := by
    by_contra! h
    obtain ⟨g,hg,small⟩ := reduce T _ h
    exact (not_lt_of_ge (lower g _ hg (idle U))) (Nat.add_lt_add_of_lt_of_le small card_image_le)
  have sy : size y ≤ 2 := by
    by_contra! h
    obtain ⟨g,hg,small⟩ := reduce U _ h
    exact (not_lt_of_ge (lower _ g (idle T) hg)) (Nat.add_lt_add_of_le_of_lt card_image_le small)
  have inj : Set.InjOn (fun i => (x i,y i)) (↑(univ : Finset I)) := by
    intro i _ j _ eq
    by_contra ne
    exact Set.disjoint_left.mp (dis i j ne) (hxy i) (by change (x i,y i) = (x j,y j) at eq; rw [eq]; exact hxy j)
  have k := card_le_card_of_injOn (t := (univ.image x) ×ˢ (univ.image y)) _
    (fun i _ => mem_product.mpr ⟨mem_image_of_mem x (mem_univ i),mem_image_of_mem y (mem_univ i)⟩) inj
  rw [card_univ,card_product] at k
  exact le_trans k (Nat.mul_le_mul sx sy)

def near (x y : ℝ) : Prop := 3*|y-x| ≤ 50 ∨ 100 ≤ 3*|y-x|

theorem three (x y z : ℝ) : near x y ∨ near x z ∨ near y z := by
  unfold near
  simp only [abs_eq_max_neg,max_def]
  split_ifs <;> grind

theorem crowded (x : Fin 6 → ℝ) (box : ∀ i, 0 ≤ x i ∧ x i < 50) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ near (x i) (x j) ∧ near (x i) (x k) ∧ near (x j) (x k) := by
  let s := Tuple.sort x
  let w := x ∘ s
  have m : Monotone w := Tuple.monotone_sort x
  have a := m (show (0:Fin 6) ≤ 1 by decide)
  have b := m (show (1:Fin 6) ≤ 2 by decide)
  have c := m (show (2:Fin 6) ≤ 3 by decide)
  have d := m (show (3:Fin 6) ≤ 4 by decide)
  have e := m (show (4:Fin 6) ≤ 5 by decide)
  have f : w 5 ≤ w 0 + 50 := by
    have g : 0 ≤ w 0 := (box _).1
    have h : w 5 < 50 := (box _).2
    linarith
  by_cases u : 3*(w 2-w 0) ≤ 50
  · refine ⟨s 0,s 1,s 2,s.injective.ne (by decide),s.injective.ne (by decide),
      s.injective.ne (by decide),?_⟩
    change near (w 0) (w 1) ∧ near (w 0) (w 2) ∧ near (w 1) (w 2)
    unfold near
    refine ⟨Or.inl ?_,Or.inl ?_,Or.inl ?_⟩ <;> rw [abs_of_nonneg (by linarith)] <;> linarith
  by_cases v : 3*(w 4-w 2) ≤ 50
  · refine ⟨s 2,s 3,s 4,s.injective.ne (by decide),s.injective.ne (by decide),
      s.injective.ne (by decide),?_⟩
    change near (w 2) (w 3) ∧ near (w 2) (w 4) ∧ near (w 3) (w 4)
    unfold near
    refine ⟨Or.inl ?_,Or.inl ?_,Or.inl ?_⟩ <;> rw [abs_of_nonneg (by linarith)] <;> linarith
  refine ⟨s 0,s 4,s 5,s.injective.ne (by decide),s.injective.ne (by decide),
    s.injective.ne (by decide),?_⟩
  change near (w 0) (w 4) ∧ near (w 0) (w 5) ∧ near (w 4) (w 5)
  unfold near
  refine ⟨Or.inr ?_,Or.inr ?_,Or.inl ?_⟩ <;> rw [abs_of_nonneg (by linarith)] <;> linarith

theorem six (x y : Fin 6 → ℝ) (box : ∀ i, 0 ≤ x i ∧ x i < 50) :
    ∃ i j, i ≠ j ∧ near (x i) (x j) ∧ near (y i) (y j) := by
  obtain ⟨i,j,k,a,b,c,u,v,w⟩ := crowded x box
  rcases three (y i) (y j) (y k) with h|h|h
  · exact ⟨i,j,a,u,h⟩
  · exact ⟨i,k,b,v,h⟩
  · exact ⟨j,k,c,w,h⟩

def apart (x y : ℤ) := 20 ≤ |x-y| ∧ |x-y| ≤ 30
instance (x y : ℤ) : Decidable (apart x y) := by unfold apart; infer_instance

theorem five : ∀ i j : Fin 5, i ≠ j →
    apart (10*i.val) (10*j.val) ∨ apart ((20*i.val)%50) ((20*j.val)%50) := by
  decide +kernel

end
end DeepThought.FivePhase
