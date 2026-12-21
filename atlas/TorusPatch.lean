import PhaseClearance
import FivePhase
namespace DeepThought.TorusPatch
open PhaseClearance FivePhase Metric
noncomputable section
local instance : Fact (0 < (50:ℝ)) := ⟨by norm_num⟩
abbrev Space (d : ℕ) := Torus 50 d
abbrev Vec (d : ℕ) := Fin d → ℝ
variable {d : ℕ} {I : Type}

def put (c : Space d) (v : Vec d) := c + project 50 v

theorem exactNorm (v : Vec d) (h : ‖v‖ ≤ 25) : ‖project 50 v‖ = ‖v‖ := by
  refine le_antisymm (shrink _) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_)
  intro i
  have a := (norm_le_pi_norm v i).trans h
  rw [Real.norm_eq_abs] at a ⊢
  rw [← (AddCircle.norm_coe_eq_abs_iff 50 (by norm_num)).mpr (show |v i| ≤ |(50:ℝ)|/2 by norm_num; linarith)]
  exact norm_le_pi_norm (project 50 v) i

theorem localDist (c : Space d) (x y : Vec d) (hx : ‖x‖ ≤ 10) (hy : ‖y‖ ≤ 10) :
    dist (put c x) (put c y) = dist x y := by
  have u : ‖x-y‖ ≤ 25 := by linarith [norm_sub_le x y]
  rw [put,put,dist_add_left,dist_eq_norm,dist_eq_norm,← exactNorm _ u]
  congr 1

theorem radius (c : Space d) (x : Vec d) (hx : ‖x‖ ≤ 10) :
    dist (put c x) c = ‖x‖ := by
  rw [put,dist_eq_norm,add_sub_cancel_left,exactNorm _ (by linarith)]

theorem chart (c x : Space d) (h : dist x c ≤ 10) :
    ∃ v : Vec d, ‖v‖ ≤ 10 ∧ put c v = x := by
  obtain ⟨v,e,hv⟩ := liftDiff (x-c)
  rw [← dist_eq_norm] at hv
  exact ⟨v,hv.trans h,by rw [put,e]; abel⟩

theorem stays (x : Vec d) (h : ‖x‖ ≤ 10) : ‖radial x‖ ≤ 10 := by
  rw [magnitude]
  exact (bounds _ (norm_nonneg _) h).2.1.trans h

def Graph (C : I → Space d) (x u : Space d) : Prop :=
  (u = x ∧ ∀ i, 10 ≤ dist x (C i)) ∨
  ∃ i v, ‖v‖ ≤ 10 ∧ put (C i) v = x ∧ put (C i) (radial v) = u

theorem total (C : I → Space d) (x : Space d) : ∃ u, Graph C x u := by
  by_cases h : ∀ i, 10 ≤ dist x (C i)
  · exact ⟨x,Or.inl ⟨rfl,h⟩⟩
  push Not at h
  obtain ⟨i,hi⟩ := h
  obtain ⟨v,hv,e⟩ := chart _ _ hi.le
  exact ⟨_,Or.inr ⟨i,v,hv,e,rfl⟩⟩

theorem onto (C : I → Space d) (u : Space d) : ∃ x, Graph C x u := by
  by_cases h : ∀ i, 10 ≤ dist u (C i)
  · exact ⟨u,Or.inl ⟨rfl,h⟩⟩
  push Not at h
  obtain ⟨i,hi⟩ := h
  obtain ⟨v,hv,e⟩ := chart _ _ hi.le
  obtain ⟨x,hx,rfl⟩ := covers _ hv
  exact ⟨_,Or.inr ⟨i,x,hx,rfl,e⟩⟩

def Separated (C : I → Space d) := ∀ i j, i ≠ j → 20 ≤ dist (C i) (C j)

theorem away {C : I → Space d} (sep : Separated C) (i j : I) (ne : i ≠ j)
    (v : Vec d) (h : ‖v‖ ≤ 10) : 10 ≤ dist (put (C i) v) (C j) := by
  have a := dist_triangle (C i) (put (C i) v) (C j)
  rw [dist_comm (C i) (put _ _),radius _ _ h] at a
  linarith [sep i j ne]

theorem moveBound (c : Space d) (v : Vec d) (h : ‖v‖ ≤ 10)
    (y : Space d) (hy : 10 ≤ dist y c) :
    dist (put c v) (put c (radial v)) ≤ 8*dist (put c v) y ∧
    dist (put c (radial v)) (put c v) ≤ 8*dist (put c (radial v)) y := by
  have u := dist_triangle y (put c v) c
  have w := dist_triangle y (put c (radial v)) c
  rw [dist_comm y (put _ _),radius _ _ h] at u
  rw [dist_comm y (put _ _),radius _ _ (stays _ h)] at w
  rw [dist_comm (put c (radial v)) (put c v), localDist _ _ _ h (stays _ h)]
  constructor <;> linarith [motion v h]

variable {C : I → Space d}

def Shared (C : I → Space d) (x y u v : Space d) := ∃ i a b,
  ‖a‖ ≤ 10 ∧ ‖b‖ ≤ 10 ∧ put (C i) a = x ∧ put (C i) b = y ∧
    put (C i) (radial a) = u ∧ put (C i) (radial b) = v

theorem splitBound (sep : Separated C) {x y u v : Space d}
    (h : Graph C x u) (k : Graph C y v) (diff : ¬ Shared C x y u v) :
    dist x u ≤ 8*dist x y ∧ dist u x ≤ 8*dist u v := by
  rcases h with ⟨rfl,_⟩|⟨i,a,ha,rfl,rfl⟩
  · simp [dist_nonneg]
  rcases k with ⟨rfl,out⟩|⟨j,b,hb,rfl,rfl⟩
  · exact moveBound _ _ ha _ (out i)
  have ne : j ≠ i := by
    rintro rfl
    exact diff ⟨_,a,b,ha,hb,rfl,rfl,rfl,rfl⟩
  exact ⟨(moveBound _ _ ha _ (away sep j i ne b hb)).1,
    (moveBound _ _ ha _ (away sep j i ne _ (stays _ hb))).2⟩

theorem globalDist (sep : Separated C) {x y u v : Space d}
    (h : Graph C x u) (k : Graph C y v) :
    dist u v ≤ 18*dist x y ∧ dist x y ≤ 18*dist u v := by
  by_cases same : Shared C x y u v
  · obtain ⟨i,a,b,ha,hb,rfl,rfl,rfl,rfl⟩ := same
    rw [localDist _ _ _ ha hb,localDist _ _ _ (stays _ ha) (stays _ hb)]
    exact localMap a b ha hb
  have l := splitBound sep h k same
  have r := splitBound sep k h (by
    rintro ⟨i,b,a,hb,ha,rfl,rfl,rfl,rfl⟩
    exact same ⟨i,a,b,ha,hb,rfl,rfl,rfl,rfl⟩)
  rw [dist_comm y x,dist_comm v u] at r
  exact ⟨outside _ _ _ _ l.1 r.1,outside _ _ _ _ l.2 r.2⟩

def update (C : I → Space d) (x : Space d) := Classical.choose (total C x)

theorem spec (C : I → Space d) (x : Space d) : Graph C x (update C x) :=
  Classical.choose_spec (total C x)

theorem unique (sep : Separated C) {x u : Space d} (g : Graph C x u) :
    update C x = u := by
  have h := (globalDist sep (spec C x) g).1
  simpa using h

theorem bijection (sep : Separated C) : Function.Bijective (update C) := by
  constructor
  · intro x y e
    have h := (globalDist sep (spec C x) (spec C y)).2
    rw [e] at h
    simpa using h
  · intro u
    obtain ⟨x,g⟩ := onto C u
    exact ⟨x,unique sep g⟩

def model (sep : Separated C) : Model (Space d) where
  F := Equiv.ofBijective (update C) (bijection sep)
  L := 18
  r := 8
  stretch := by norm_num
  noise := by norm_num
  forward x y := (globalDist sep (spec C x) (spec C y)).1
  back x y := (globalDist sep (spec C x) (spec C y)).2
  cut := torusCut

theorem protectedBall (sep : Separated C) (i : I) :
    Guard (model sep) (closedBall (C i) 9) := by
  refine ⟨isCompact_closedBall _ _,⟨C i,by simp⟩,?_⟩
  intro x hx y hy
  rw [mem_closedBall] at hx ⊢
  obtain ⟨v,hv,rfl⟩ := chart (C i) x (by linarith)
  rw [radius _ _ hv] at hx
  change dist (update C (put (C i) v)) y ≤ 8 at hy
  have eq : update C (put (C i) v) = put (C i) (radial v) :=
    unique sep (Or.inr ⟨i,v,hv,rfl,rfl⟩)
  rw [eq,dist_comm] at hy
  exact le_trans (dist_triangle y (put (C i) (radial v)) (C i)) (by
    rw [radius _ _ (stays _ hv)]
    linarith [compress v hx])

theorem distinct (sep : Separated C) (i j : I) (ne : i ≠ j) :
    Disjoint (closedBall (C i) 9) (closedBall (C j) 9) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rw [mem_closedBall,dist_comm] at hx
  rw [mem_closedBall] at hy
  linarith [sep i j ne,dist_triangle (C i) x (C j)]

def atAngle (x : ℤ) : AddCircle (50:ℝ) := ↑(x : ℝ)

theorem wrapped (x y : ℤ) (h : apart x y) : 20 ≤ dist (atAngle x) (atAngle y) := by
  rw [atAngle,atAngle,dist_eq_norm,← AddCircle.coe_sub,AddCircle.norm_eq]
  have a : (20:ℝ) ≤ |(x:ℝ)-y| := by exact_mod_cast h.1
  have b : |(x:ℝ)-y| ≤ 30 := by exact_mod_cast h.2
  have w := abs_le.mp b
  generalize round ((50:ℝ)⁻¹ * ((x:ℝ)-(y:ℝ))) = k
  rcases lt_trichotomy k 0 with u|u|u
  · have v : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    exact le_trans (by linarith) (le_abs_self _)
  · simpa [u] using a
  · have v : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    exact le_trans (by linarith) (neg_le_abs _)

def centers (i : Fin 5) : Space 2 :=
  ![atAngle (10*i.val),atAngle ((20*i.val)%50)]

theorem separatedFive : Separated centers := by
  intro i j ne
  rw [dist_eq_norm]
  rcases five i j ne with h|h
  · exact le_trans (wrapped _ _ h) (by rw [dist_eq_norm]; exact norm_le_pi_norm (centers i-centers j) 0)
  · exact le_trans (wrapped _ _ h) (by rw [dist_eq_norm]; exact norm_le_pi_norm (centers i-centers j) 1)

def paired {m : ℕ} (x : Fin m → Fin 5) : Space (m*2) := fun k =>
  let p : Fin m × Fin 2 := finProdFinEquiv.symm k
  centers (x p.1) p.2

theorem separatedPairs (m : ℕ) : Separated (paired (m := m)) := by
  intro x y ne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have u := separatedFive _ _ hi
  rw [dist_eq_norm] at u ⊢
  refine le_trans u ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_)
  intro j
  have v := norm_le_pi_norm (paired x - paired y) (finProdFinEquiv (i,j))
  simpa [paired] using v

theorem population (m : ℕ) :
    ∃ (T : Model (Space (m*2))) (A : (Fin m → Fin 5) → Set (Space (m*2))),
      T.L = 18 ∧ T.r = 8 ∧ (∀ i, Guard T (A i)) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      Fintype.card (Fin m → Fin 5) = 5^m :=
  ⟨model (separatedPairs m),fun i => closedBall (paired i) 9,rfl,rfl,
   protectedBall (separatedPairs m),distinct (separatedPairs m),by simp⟩

theorem lower :
    ∃ (T : Model (Space 2)) (A : Fin 5 → Set (Space 2)),
      T.L = 18 ∧ T.r = 8 ∧ (∀ i, Guard T (A i)) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) :=
  ⟨model separatedFive,fun i => closedBall (centers i) 9,rfl,rfl,
   protectedBall separatedFive,distinct separatedFive⟩

abbrev Circle := AddCircle (50:ℝ)
def coord (x : Circle) := (AddCircle.equivIco 50 0 x).val

theorem window (x : Circle) : 0 ≤ coord x ∧ coord x < 50 := by
  simpa [coord] using (AddCircle.equivIco 50 0 x).property

theorem nearby (x y : Circle) (h : near (coord x) (coord y)) : dist x y ≤ 50/3 := by
  have a : (↑(coord x) : Circle) = x := AddCircle.coe_equivIco
  have b : (↑(coord y) : Circle) = y := AddCircle.coe_equivIco
  have p : (↑(50:ℝ) : Circle) = 0 := (AddCircle.coe_eq_zero_iff _).mpr ⟨1,by simp⟩
  have u := window x
  have v := window y
  have get (t : ℝ) (ht : |t| ≤ 50/3) (eq : (↑t : Circle) = y-x) : dist x y ≤ 50/3 := by
    rw [dist_comm,dist_eq_norm,← eq,(AddCircle.norm_coe_eq_abs_iff 50 (by norm_num)).mpr
      (show |t| ≤ |(50:ℝ)| / 2 by norm_num;linarith)]
    exact ht
  rcases h with h|h
  · exact get (coord y-coord x) (by linarith) (by simp [a,b])
  · rcases le_total (coord x) (coord y) with e|e
    · rw [abs_of_nonneg (sub_nonneg.mpr e)] at h
      exact get (coord y-coord x-50) (by rw [abs_le]; constructor <;> linarith)
        (by simp only [AddCircle.coe_sub,p,a,b,sub_zero])
    · rw [abs_of_nonpos (sub_nonpos.mpr e)] at h
      exact get (coord y-coord x+50) (by rw [abs_le]; constructor <;> linarith)
        (by simp only [AddCircle.coe_add,AddCircle.coe_sub,p,a,b,add_zero])

theorem upper (T : Model (Space 2)) (hl : T.L = 18) (hr : T.r = 8)
    (A : Fin 6 → Set (Space 2)) (a : ∀ i, Guard T (A i))
    (dis : ∀ i j, i ≠ j → Disjoint (A i) (A j)) : False := by
  choose x hx cx using fun i => deepest (a i)
  obtain ⟨i,j,ne,u,v⟩ := six (fun i => coord (x i 0)) (fun i => coord (x i 1))
    (fun _ => window _)
  have w := spacing (a i) (a j) (dis i j ne) _ (hx i) _ (hx j) (cx i) (cx j)
  rw [hl,hr] at w
  have t : dist (x i) (x j) ≤ 50/3 := by
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 50/3)).mpr
    intro k
    rw [Pi.sub_apply,← dist_eq_norm]
    fin_cases k
    · exact nearby _ _ u
    · exact nearby _ _ v
  linarith

def single (x : Circle) : Space 1 := fun _ => x

theorem oneDist (x y : Space 1) : dist x y = dist (x 0) (y 0) := by
  rw [dist_eq_norm,dist_eq_norm]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_) (norm_le_pi_norm (x-y) 0)
  intro i
  fin_cases i
  exact le_rfl

theorem circleCut (x y : Circle) (t : ℝ) (ht : 0 ≤ t) (h : t ≤ dist x y) :
    ∃ z, dist x z = t ∧ dist z y = dist x y - t := by
  obtain ⟨z,a,b⟩ := torusCut (single x) (single y) t ht (by rw [oneDist]; exact h)
  rw [oneDist] at a
  rw [oneDist,oneDist (single x)] at b
  exact ⟨z 0,a,b⟩

def axis (f : Circle → Circle) (h : ∀ a b, dist (f a) (f b) ≤ 18*dist a b) : Axis Circle where
  f := f
  lip := h
  triple x y z := by
    rcases three (coord x) (coord y) (coord z) with a|a|a
    · exact Or.inl (nearby _ _ a)
    · exact Or.inr (Or.inl (nearby _ _ a))
    · exact Or.inr (Or.inr (nearby _ _ a))
  toward x y := by
    let t := min 8 (dist x y / 2)
    have h0 : 0 ≤ t := le_min (by norm_num) (by positivity)
    have h1 : t ≤ 8 := min_le_left _ _
    have h2 : t ≤ dist x y/2 := min_le_right _ _
    obtain ⟨u,a,b⟩ := circleCut x y t h0 (by linarith)
    obtain ⟨v,e,g⟩ := circleCut y u t h0 (by rw [dist_comm]; linarith)
    rw [dist_comm v u,dist_comm y u,b] at g
    refine ⟨u,v,a.le.trans h1,e.le.trans h1,?_⟩
    unfold t at g
    rw [g]
    simp only [min_def,max_def]
    split_ifs <;> linarith

theorem component (x y : Space d) (i : Fin d) : dist (x i) (y i) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  exact norm_le_pi_norm (x-y) i

theorem combine (x y : Space d) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ i, dist (x i) (y i) ≤ r) : dist x y ≤ r := by
  rw [dist_eq_norm]
  exact (pi_norm_le_iff_of_nonneg hr).mpr (fun i => by rw [Pi.sub_apply,← dist_eq_norm]; exact h i)

def Separate (T : Model (Space 2)) :=
  ∃ f : Fin 2 → Circle → Circle, ∀ x i, T.F x i = f i (x i)

theorem independentLimit [Fintype I] (T : Model (Space 2)) (hl : T.L = 18) (hr : T.r = 8)
    (ind : Separate T) (A : I → Set (Space 2)) (a : ∀ i, Guard T (A i))
    (dis : ∀ i j, i ≠ j → Disjoint (A i) (A j)) : Fintype.card I ≤ 4 := by
  obtain ⟨f,hf⟩ := ind
  have lip (i : Fin 2) (x y : Circle) : dist (f i x) (f i y) ≤ 18*dist x y := by
    let u : Space 2 := fun _ => x
    let v : Space 2 := fun _ => y
    have p := (component _ _ i).trans (T.forward u v)
    rw [hf,hf,hl] at p
    exact le_trans p (mul_le_mul_of_nonneg_left (combine u v _ dist_nonneg (fun _ => le_rfl)) (by norm_num))
  let B := fun i => {z : Circle × Circle | (![z.1,z.2] : Space 2) ∈ A i}
  have go (i : I) (x y u v : Circle) (hx : (![x,y] : Space 2) ∈ A i)
      (p : dist (f 0 x) u ≤ 8) (q : dist (f 1 y) v ≤ 8) : (![u,v] : Space 2) ∈ A i := by
    apply (a i).holds _ hx
    rw [hr]
    apply combine _ _ _ (by norm_num)
    intro j
    rw [hf]
    fin_cases j
    · exact p
    · exact q
  apply independent (axis _ (lip 0)) (axis _ (lip 1)) B
  · intro i
    obtain ⟨z,hz⟩ := (a i).inhabited
    have eq : (![z 0,z 1] : Space 2) = z := by funext j; fin_cases j <;> rfl
    exact ⟨(z 0,z 1),show (![z 0,z 1] : Space 2) ∈ A i by rwa [eq]⟩
  · exact fun i j ne => Set.disjoint_left.mpr fun _ h k => Set.disjoint_left.mp (dis i j ne) h k
  · rintro i x y u v hx ⟨z,p,q⟩ ⟨w,t,s⟩
    exact go i z w u v (go i x y z w hx p t) q s

def pins (b : Bool) : Circle := atAngle (if b then 25 else 0)
theorem pinSpace : Separated (fun b => single (pins b)) := by
  intro i j ne
  rw [oneDist]
  exact wrapped _ _ (show apart (if i then 25 else 0) (if j then 25 else 0)
    by cases i <;> cases j <;> first | contradiction | decide)

def oneAxis := model pinSpace

def singleEquiv : Circle ≃ Space 1 where
  toFun := single
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i; rfl

def action : Circle ≃ Circle := (singleEquiv.trans oneAxis.F).trans singleEquiv.symm

theorem axisDist (x y : Circle) :
    dist (action x) (action y) ≤ 18 * dist x y ∧ dist x y ≤ 18 * dist (action x) (action y) := by
  have a := oneAxis.forward (single x) (single y)
  have b := oneAxis.back (single x) (single y)
  rw [oneDist,oneDist (single x)] at a
  rw [oneDist,oneDist (oneAxis.F (single x))] at b
  exact ⟨a,b⟩

def productMap (d : ℕ) : Model (Space d) where
  F := Equiv.piCongrRight fun _ => action
  L := 18
  r := 8
  stretch := by norm_num
  noise := by norm_num
  forward x y := combine _ _ _ (by positivity) (fun i =>
    le_trans (axisDist (x i) (y i)).1 (mul_le_mul_of_nonneg_left (component x y i) (by norm_num)))
  back x y := combine _ _ _ (by positivity) (fun i =>
    le_trans (axisDist (x i) (y i)).2 (mul_le_mul_of_nonneg_left
      (component (fun j => action (x j)) (fun j => action (y j)) i) (by norm_num)))
  cut := torusCut

def grid (x : Fin d → Bool) : Space d := fun i => pins (x i)

theorem gridSpacing : Separated (grid (d := d)) := by
  intro x y ne
  obtain ⟨i,h⟩ := Function.ne_iff.mp ne
  have a := pinSpace _ _ h
  rw [oneDist] at a
  exact le_trans a (component (grid x) (grid y) i)

theorem gridGuard (x : Fin d → Bool) : Guard (productMap d) (closedBall (grid x) 9) := by
  refine ⟨isCompact_closedBall _ _,⟨grid x,by simp⟩,?_⟩
  intro u hu v hv
  rw [mem_closedBall] at hu ⊢
  apply combine _ _ _ (by norm_num)
  intro i
  have a : single (u i) ∈ closedBall (single (pins (x i))) 9 := by
    rw [mem_closedBall,oneDist]
    exact le_trans (component u (grid x) i) hu
  have b := (protectedBall pinSpace (x i)).holds _ a (single (v i)) (by
    rw [oneDist]
    exact le_trans (component ((productMap d).F u) v i) hv)
  rw [mem_closedBall,oneDist] at b
  exact b

theorem independentWitness :
    ∃ (T : Model (Space 2)) (A : (Fin 2 → Bool) → Set (Space 2)),
      T.L = 18 ∧ T.r = 8 ∧ Separate T ∧ (∀ i, Guard T (A i)) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ Fintype.card (Fin 2 → Bool) = 4 :=
  ⟨productMap 2,fun x => closedBall (grid x) 9,rfl,rfl,⟨fun _ => action,fun _ _ => rfl⟩,
    gridGuard,distinct gridSpacing,by decide⟩

open Finset

theorem independentPower [Fintype I] (T : Model (Space d)) (hl : T.L = 18) (hr : T.r = 8)
    (f : Fin d → Circle → Circle) (hf : ∀ x j, T.F x j = f j (x j))
    (A : I → Set (Space d)) (a : ∀ i, Guard T (A i))
    (dis : ∀ i j, i ≠ j → Disjoint (A i) (A j)) : Fintype.card I ≤ 2^d := by
  classical
  have lip (i : Fin d) (x y : Circle) : dist (f i x) (f i y) ≤ 18*dist x y := by
    let u : Space d := fun _ => x
    let v : Space d := fun _ => y
    have p := (component _ _ i).trans (T.forward u v)
    rw [hf,hf,hl] at p
    exact le_trans p (mul_le_mul_of_nonneg_left (combine u v _ dist_nonneg (fun _ => le_rfl)) (by norm_num))
  let H := fun j => axis (f j) (lip j)
  let vals := fun (x : I → Space d) (j : Fin d) => univ.image (fun i => x i j)
  let P := fun k => ∃ x : I → Space d, (∀ i, x i ∈ A i) ∧ (∑ j, (vals x j).card) = k
  choose w hw using fun i => (a i).inhabited
  have ex : ∃ k, P k := ⟨_,w,hw,rfl⟩
  obtain ⟨x,hx,minimal⟩ := Nat.find_spec ex
  have small (j : Fin d) : (vals x j).card ≤ 2 := by
    by_contra! h
    obtain ⟨g,hg,drop⟩ := reduce (H j) (vals x j) h
    let G := fun k z => if k = j then g z else f k (f k z)
    have legal (k : Fin d) (z : Circle) : allowed (H k) z (G k z) := by
      by_cases eq : k = j
      · subst k; simpa [G] using hg z
      · simp only [G,ite_eq_right eq]
        exact idle (H k) z
    let y := fun (i : I) (k : Fin d) => G k (x i k)
    have hy (i : I) : y i ∈ A i := by
      choose z hz using fun k => legal k (x i k)
      have mid : z ∈ A i := by
        apply (a i).holds _ (hx i)
        rw [hr]
        apply combine _ _ _ (by norm_num)
        intro k
        rw [hf]
        exact (hz k).1
      apply (a i).holds z mid
      rw [hr]
      apply combine _ _ _ (by norm_num)
      intro k
      rw [hf]
      exact (hz k).2
    have eq (k : Fin d) : vals y k = (vals x k).image (G k) := by
      unfold vals
      rw [image_image]
      rfl
    have lt : (∑ k, (vals y k).card) < ∑ k, (vals x k).card := by
      apply sum_lt_sum
      · intro k _
        rw [eq]
        exact card_image_le
      · refine ⟨j,mem_univ _,?_⟩
        rw [eq,show G j = g by funext z; simp [G]]
        exact drop
    rw [minimal] at lt
    exact (not_lt_of_ge (Nat.find_min' ex ⟨y,hy,rfl⟩)) lt
  let code : I → ∀ j, ↥(vals x j) := fun i j => ⟨x i j,mem_image_of_mem _ (mem_univ i)⟩
  have inj : Function.Injective code := by
    intro i j e
    have eq : x i = x j := by
      funext k
      exact congrArg Subtype.val (congrFun e k)
    by_contra ne
    exact Set.disjoint_left.mp (dis i j ne) (hx i) (by rw [eq]; exact hx j)
  have size := Fintype.card_le_of_injective code inj
  rw [Fintype.card_pi] at size
  apply le_trans size
  calc
    _ ≤ ∏ _k : Fin d, (2:ℕ) := by
      gcongr with k
      simpa using small k
    _ = _ := by simp

end
end DeepThought.TorusPatch
