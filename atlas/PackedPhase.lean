import TorusPatch
import CubeMap
namespace DeepThought.PackedPhase
open TorusPatch CubeMap PhaseClearance Metric
noncomputable section
local instance : Fact (0 < (50:ℝ)) := ⟨by norm_num⟩
variable {d : ℕ} {I : Type}

def spaced (C : I → Space d) := ∀ i j, i ≠ j → 2*R ≤ dist (C i) (C j)

def Step (C : I → Space d) (f : V d → V d) (x y : Space d) :=
  (y = x ∧ ∀ i, R ≤ dist x (C i)) ∨
    ∃ i v, ‖v‖ ≤ R ∧ put (C i) v = x ∧ put (C i) (f v) = y

structure Local (f : V d → V d) : Prop where
  stays : ∀ x, ‖x‖ ≤ R → ‖f x‖ ≤ R
  cost : ∀ x y, dist (f x) (f y) ≤ 18*dist x y
  travel : ∀ x, ‖x‖ ≤ R → dist x (f x) ≤ 17*(R-‖x‖)

theorem direct : Local (F (d := d)) :=
  ⟨fun x h => (inverse x h).2.2.1,fun x y => (costs x y).1,fun x h => (motion x h).1⟩

theorem reverseMap : Local (G (d := d)) :=
  ⟨fun x h => (inverse x h).2.2.2,fun x y => (costs x y).2,fun x h => (motion x h).2⟩

variable {C : I → Space d} {f : V d → V d}

theorem small : R ≤ 10 := by norm_num [R]

theorem bound (a : Local f) (c : Space d) (x : V d) (h : ‖x‖ ≤ R) :
    dist (put c x) (put c (f x)) ≤ 17*(R-‖x‖) := by
  rw [localDist _ _ _ (h.trans small) ((a.stays x h).trans small)]
  exact a.travel x h

theorem joined (s : spaced C) (a : Local f) {x y u v : Space d}
    (h : Step C f x u) (k : Step C f y v) :
    dist u v ≤ 18*dist x y := by
  rcases h with ⟨rfl,hx⟩|⟨i,p,hp,rfl,rfl⟩ <;>
    rcases k with ⟨rfl,hy⟩|⟨j,q,hq,rfl,rfl⟩
  · linarith [dist_nonneg (x:=u) (y:=v)]
  · have t := dist_triangle u (put (C j) q) (C j)
    rw [radius _ _ (hq.trans small)] at t
    linarith [hx j,bound a (C j) q hq,dist_triangle u (put (C j) q) (put (C j) (f q))]
  · have t := dist_triangle v (put (C i) p) (C i)
    rw [dist_comm v (put _ _),radius _ _ (hp.trans small)] at t
    have m := bound a (C i) p hp
    rw [dist_comm] at m
    linarith [hy i,dist_triangle (put (C i) (f p)) (put (C i) p) v]
  · by_cases e : i = j
    · subst j
      rw [localDist _ _ _ (hp.trans small) (hq.trans small),
        localDist _ _ _ ((a.stays _ hp).trans small) ((a.stays _ hq).trans small)]
      exact a.cost _ _
    have t := dist_triangle (C i) (put (C i) p) (C j)
    have w := dist_triangle (put (C i) p) (put (C j) q) (C j)
    rw [dist_comm (C i) (put _ _),radius _ _ (hp.trans small)] at t
    rw [radius _ _ (hq.trans small)] at w
    have m := bound a (C i) p hp
    rw [dist_comm] at m
    linarith [s i j e,bound a (C j) q hq,
      dist_triangle (put (C i) (f p)) (put (C i) p) (put (C j) q),
      dist_triangle (put (C i) (f p)) (put (C j) q) (put (C j) (f q))]

theorem flip {x y : Space d} : Step C F x y ↔ Step C G y x := by
  constructor
  · rintro (⟨rfl,h⟩|⟨i,v,h,rfl,rfl⟩)
    · exact Or.inl ⟨rfl,h⟩
    · exact Or.inr ⟨i,F v,direct.stays v h,rfl,by rw [(inverse _ h).1]⟩
  · rintro (⟨rfl,h⟩|⟨i,v,h,rfl,rfl⟩)
    · exact Or.inl ⟨rfl,h⟩
    · exact Or.inr ⟨i,G v,reverseMap.stays v h,rfl,by rw [(inverse _ h).2.1]⟩

theorem existsStep (C : I → Space d) (f : V d → V d) (x : Space d) : ∃ y, Step C f x y := by
  by_cases h : ∀ i, R ≤ dist x (C i)
  · exact ⟨x,Or.inl ⟨rfl,h⟩⟩
  push Not at h
  obtain ⟨i,hi⟩ := h
  obtain ⟨v,hv,rfl⟩ := chart _ _ (hi.le.trans small)
  rw [radius _ _ hv] at hi
  exact ⟨_,Or.inr ⟨i,v,hi.le,rfl,rfl⟩⟩

def act (C : I → Space d) (f : V d → V d) (x : Space d) := (existsStep C f x).choose

theorem acts (C : I → Space d) (f : V d → V d) (x : Space d) :
    Step C f x (act C f x) := (existsStep C f x).choose_spec

theorem fixed (s : spaced C) (a : Local f) {x y : Space d} (h : Step C f x y) :
    act C f x = y := by simpa using joined s a (acts C f x) h

def system (s : spaced C) : Model (Space d) where
  F := ⟨act C F,act C G,fun x => fixed s reverseMap (flip.mp (acts C F x)),
    fun x => fixed s direct (flip.mpr (acts C G x))⟩
  L := 18
  r := 8
  stretch := by norm_num
  noise := by norm_num
  forward x y := joined s direct (acts C F x) (acts C F y)
  back x y := joined s reverseMap (flip.mp (acts C F x)) (flip.mp (acts C F y))
  cut := torusCut

theorem guards (s : spaced C) (i : I) : Guard (system s) (closedBall (C i) W) := by
  refine ⟨isCompact_closedBall _ _,⟨C i,by norm_num [W]⟩,?_⟩
  intro x hx y hy
  rw [mem_closedBall] at hx ⊢
  have u : W ≤ R := by norm_num [W,R]
  obtain ⟨v,hv,rfl⟩ := chart _ _ (hx.trans (u.trans small))
  rw [radius _ _ hv] at hx
  change dist (act C F (put (C i) v)) y ≤ 8 at hy
  have eq : act C F (put (C i) v) = put (C i) (F v) :=
    fixed s direct (Or.inr ⟨i,v,hx.trans u,rfl,rfl⟩)
  rw [eq,dist_comm] at hy
  apply le_trans (dist_triangle y (put (C i) (F v)) (C i))
  rw [radius _ _ ((direct.stays _ (hx.trans u)).trans small)]
  linarith [compression v hx]

theorem disjoint (s : spaced C) (i j : I) (ne : i ≠ j) :
    Disjoint (closedBall (C i) W) (closedBall (C j) W) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rw [mem_closedBall,dist_comm] at hx
  rw [mem_closedBall] at hy
  linarith [s i j ne,dist_triangle (C i) x (C j),show W < R by norm_num [W,R]]

theorem equivalence :
    (∃ (T : Model (Space d)) (A : I → Set (Space d)), T.L = 18 ∧ T.r = 8 ∧
      (∀ i, Guard T (A i)) ∧ ∀ i j, i ≠ j → Disjoint (A i) (A j)) ↔
      ∃ C : I → Space d, spaced C := by
  constructor
  · rintro ⟨T,A,hL,hr,h,k⟩
    choose x hx cx using fun i => deepest (h i)
    refine ⟨x,fun i j ne => ?_⟩
    have v := spacing (h i) (h j) (k i j ne) _ (hx i) _ (hx j) (cx i) (cx j)
    rw [hL,hr] at v
    unfold R
    linarith
  · rintro ⟨C,s⟩
    exact ⟨system s,fun i => closedBall (C i) W,rfl,rfl,guards s,disjoint s⟩

def digit (i : Fin 11) (j : Fin 3) : ℤ := (i.val * 2^j.val : ℕ) % 11

theorem code11 : ∀ i j : Fin 11, i ≠ j → ∃ k : Fin 3,
    4 ≤ |digit i k - digit j k| ∧ |digit i k - digit j k| ≤ 7 := by decide +kernel

def sites (i : Fin 11) : Space 3 := fun j => ↑((digit i j : ℝ) * 50 / 11)

theorem eleven : spaced sites := by
  intro i j ne
  obtain ⟨k,h,u⟩ := code11 i j ne
  have a : (4:ℝ) ≤ |(digit i k : ℝ)-digit j k| := by exact_mod_cast h
  have b : |(digit i k : ℝ)-digit j k| ≤ 7 := by exact_mod_cast u
  have w := abs_le.mp b
  apply le_trans _ (component (sites i) (sites j) k)
  unfold sites R
  rw [dist_eq_norm,← AddCircle.coe_sub,AddCircle.norm_eq]
  generalize round ((50:ℝ)⁻¹ * ((digit i k:ℝ)*50/11-(digit j k:ℝ)*50/11)) = l
  rcases lt_trichotomy l 0 with t|t|t
  · have v : (l:ℝ) ≤ -1 := by exact_mod_cast (show l ≤ -1 by omega)
    exact le_trans (by linarith) (le_abs_self _)
  · subst l
    simp only [Int.cast_zero,zero_mul,sub_zero]
    rcases le_total (digit i k:ℝ) (digit j k:ℝ) with e|e
    · rw [abs_of_nonpos (sub_nonpos.mpr e)] at a
      exact le_trans (by linarith) (neg_le_abs _)
    · rw [abs_of_nonneg (sub_nonneg.mpr e)] at a
      exact le_trans (by linarith) (le_abs_self _)
  · have v : (1:ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
    exact le_trans (by linarith) (neg_le_abs _)

theorem threeAxes :
    ∃ (T : Model (Space 3)) (A : Fin 11 → Set (Space 3)), T.L = 18 ∧ T.r = 8 ∧
      (∀ i, Guard T (A i)) ∧ ∀ i j, i ≠ j → Disjoint (A i) (A j) :=
  equivalence.mpr ⟨sites,eleven⟩

def gen : Fin 6 → ℤ := ![1,61,34,22,17,2]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem residues : ∀ k : Fin 145, k.val ≠ 0 →
    ∃ j, 52 ≤ (gen j * k.val) % 145 ∧ (gen j * k.val) % 145 ≤ 93 := by
  decide +kernel

def orbit (i : Fin 145) : Space 6 := fun j => ↑((gen j:ℝ) * i.val * 10 / 29)

theorem forwardOrbit (i j : Fin 145) (h : j.val < i.val) :
    2*R ≤ dist (orbit i) (orbit j) := by
  let k : Fin 145 := ⟨i.val - j.val,by omega⟩
  obtain ⟨u,a,b⟩ := residues k (by unfold k; simp;omega)
  apply le_trans _ (component (orbit i) (orbit j) u)
  unfold orbit R
  rw [dist_eq_norm,← AddCircle.coe_sub,AddCircle.norm_eq]
  generalize round ((50:ℝ)⁻¹ * ((gen u:ℝ) * i.val * 10 / 29 -
    (gen u:ℝ) * j.val * 10 / 29)) = l
  have gap : (52:ℤ) ≤ |gen u * k.val - l*145| := by
    rw [le_abs]
    omega
  have g : (52:ℝ) ≤ |(gen u:ℝ) * k.val - (l:ℝ)*145| := by exact_mod_cast gap
  have q : (k.val:ℝ) = i.val - (j.val:ℝ) := by unfold k; simp [Nat.cast_sub h.le]
  rw [q] at g
  rw [show (gen u:ℝ)*i.val*10/29 - (gen u:ℝ)*j.val*10/29 - (l:ℝ)*50 =
    ((gen u:ℝ)*(i.val-(j.val:ℝ)) - (l:ℝ)*145)*(10/29) by ring,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<10/29)]
  linarith

theorem sixAxes :
    ∃ (T : Model (Space 6)) (A : Fin 145 → Set (Space 6)), T.L = 18 ∧ T.r = 8 ∧
      (∀ i, Guard T (A i)) ∧ ∀ i j, i ≠ j → Disjoint (A i) (A j) := by
  apply equivalence.mpr
  refine ⟨orbit,fun i j ne => ?_⟩
  rcases lt_or_gt_of_ne ne with h|h
  · rw [dist_comm]; exact forwardOrbit _ _ h
  · exact forwardOrbit _ _ h

end
end DeepThought.PackedPhase
