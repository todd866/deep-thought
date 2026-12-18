import Mathlib

namespace DeepThought.QuarterClosed
open Equiv Perm
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℝ

theorem triple {p : Perm ι} (hp : p.IsThreeCycle) :
    ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ p x = y ∧ p y = z ∧ p z = x ∧
      ∀ i, i ≠ x → i ≠ y → i ≠ z → p i = i := by
  obtain ⟨x,y,z,xy,xz,yz,h⟩ := Finset.card_eq_three.mp hp.card_support
  have mem (i : ι) : p i ≠ i ↔ i = x ∨ i = y ∨ i = z := by
    rw [← mem_support,h]; simp
  have moved (i : ι) (hi : p i ≠ i) := (mem (p i)).mp (fun e => hi (p.injective e))
  have hx := (mem x).mpr (by simp)
  have hy := (mem y).mpr (by simp)
  have hz := (mem z).mpr (by simp)
  have mx := moved x hx
  have my := moved y hy
  have mz := moved z hz
  have hxy := p.injective.ne xy
  have hxz := p.injective.ne xz
  have hyz := p.injective.ne yz
  by_cases g : p x = y
  · exact ⟨x,y,z,xy,xz,yz,g,by grind,by grind,by grind⟩
  · exact ⟨x,z,y,xz,xy,yz.symm,by grind,by grind,by grind,by grind⟩

def cycleRows (A : Mat) (x y z : ι) (u v w : ι → ℝ) :=
  ((A.updateRow x u).updateRow y v).updateRow z w

theorem cycleDet (A : Mat) (p : Perm ι) (hp : p.IsThreeCycle) (t : ℝ) :
    ((1-t) • A + t • A.submatrix p id).det = ((1-t)^3+t^3)*A.det := by
  obtain ⟨x,y,z,xy,xz,yz,hx,hy,hz,fix⟩ := triple hp
  let R := cycleRows A x y z
  have rx (u v w) : R u v w x = u := by simp [R,cycleRows,xy,xz]
  have ry (u v w) : R u v w y = v := by simp [R,cycleRows,yz]
  have rz (u v w) : R u v w z = w := by simp [R,cycleRows]
  have dup₁ (u w) : (R u u w).det = 0 := Matrix.det_zero_of_row_eq xy (by rw [rx,ry])
  have dup₂ (u v) : (R u v u).det = 0 := Matrix.det_zero_of_row_eq xz (by rw [rx,rz])
  have dup₃ (u v) : (R u v v).det = 0 := Matrix.det_zero_of_row_eq yz (by rw [ry,rz])
  have orig : R (A x) (A y) (A z) = A := by simp [R,cycleRows,Matrix.updateRow_eq_self]
  have rot : R (A y) (A z) (A x) = A.submatrix p id := by
    ext i j
    by_cases e : i = x
    · subst i; simp [rx,hx]
    by_cases f : i = y
    · subst i; simp [ry,hy]
    by_cases g : i = z
    · subst i; simp [rz,hz]
    simp [R,cycleRows,e,f,g,fix i e f g]
  have row (i j : ι) (u v : ι → ℝ) (M : Mat) (r : ι → ℝ) (ne : i ≠ j) :
      ((M.updateRow i ((1-t) • u + t • v)).updateRow j r).det =
      (1-t)*((M.updateRow i u).updateRow j r).det +
      t*((M.updateRow i v).updateRow j r).det := by
    simp only [Matrix.updateRow_comm M ne, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
  have mix : (1-t) • A + t • A.submatrix p id =
      R ((1-t) • A x + t • A y) ((1-t) • A y + t • A z) ((1-t) • A z + t • A x) := by
    ext i j
    by_cases e : i = x
    · subst i; simp [rx,hx]
    by_cases f : i = y
    · subst i; simp [ry,hy]
    by_cases g : i = z
    · subst i; simp [rz,hz]
    simp [R,cycleRows,e,f,g,fix i e f g]; ring
  have first (u v w l) : (R ((1-t) • u + t • v) w l).det =
      (1-t)*(R u w l).det + t*(R v w l).det := by
    simp only [R,cycleRows,Matrix.updateRow_comm A xy]
    exact row x z u v _ l xz
  have second (u v w l) : (R u ((1-t) • v + t • w) l).det =
      (1-t)*(R u v l).det + t*(R u w l).det := row y z v w _ l yz
  have third (u v w l) : (R u v ((1-t) • w + t • l)).det =
      (1-t)*(R u v w).det + t*(R u v l).det := by
    simp only [R,cycleRows,Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
  rw [mix]
  simp only [first,second,third,dup₁,dup₂,dup₃,orig,rot,Matrix.det_permute,hp.sign]
  simp; ring

def domain (ι : Type) [Fintype ι] [DecidableEq ι] (full : Bool) (c σ : ℝ) :
    Set (Matrix ι ι ℝ) :=
  {A | (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j ≤ 1) ∧
    (full = true → ∀ i, ∑ j, A i j = 1) ∧ c ≤ σ*A.det}

def vertex (p : Perm ι) : Mat := (1 : Mat).submatrix p id

variable {full : Bool} {c σ : ℝ}

theorem vertexDet (p : Perm ι) : (vertex p).det = (p.sign : ℤ) := by
  simp [vertex,Matrix.det_permute]

theorem raiseRow (A : Mat) (hA : A ∈ domain ι full c σ) (hc : 0 < c) (r : ι) :
    ∃ i, JoinedIn (domain ι full c σ) A (A.updateRow r (Pi.single i 1)) := by
  let L : (ι → ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun x => (A.updateRow r x).det
    map_add' := fun x y => Matrix.det_updateRow_add A r x y
    map_smul' := fun s x => Matrix.det_updateRow_smul A r s x }
  let e (i : ι) : ι → ℝ := Pi.single i 1
  have split : A r = ∑ i, A r i • e i := by
    funext j
    simp [Finset.sum_apply,e,Pi.single_apply]
  have eq : σ*A.det = ∑ i, A r i * (σ*L (e i)) := by
    calc
      _ = σ * L (A r) := by simp [L]
      _ = _ := by
        conv_lhs => rw [split, map_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul,smul_eq_mul]
        ring
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => σ*L (e j))
    (Finset.univ_nonempty_iff.mpr ⟨r⟩)
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun j hj => mul_le_mul_of_nonneg_left (hi j hj) (hA.1 r j))
  rw [← eq, ← Finset.sum_mul] at h
  have big := hA.2.2.2
  have hm := hA.2.1 r
  have pos : 0 < σ*L (e i) := pos_of_mul_pos_right
    ((hc.trans_le big).trans_le h) (Finset.sum_nonneg fun j _ => hA.1 r j)
  have good : c ≤ σ*(A.updateRow r (e i)).det :=
    big.trans (h.trans (mul_le_of_le_one_left pos.le hm))
  let P : Path A (A.updateRow r (e i)) := {
    toFun := fun t => A.updateRow r ((1-(t:ℝ)) • A r + (t:ℝ) • e i)
    continuous_toFun := Continuous.matrix_updateRow r continuous_const (by fun_prop)
    source' := by simp
    target' := by simp }
  refine ⟨i,P,?_⟩
  intro t
  have ht := t.property.1
  have hu := t.property.2
  have h0 : 0 ≤ 1-(t:ℝ) := by linarith
  have mass : ∑ j, P t r j = (1-(t:ℝ)) * ∑ j, A r j + (t:ℝ) := by
    simp [P,e,Finset.sum_add_distrib,Pi.single_apply,Finset.mul_sum]
  refine ⟨?_,?_,?_,?_⟩
  · intro s j
    by_cases hs : s = r
    · subst s
      change 0 ≤ (A.updateRow r ((1-(t:ℝ)) • A r + (t:ℝ) • e i)) r j
      rw [Matrix.updateRow_self]
      exact add_nonneg (mul_nonneg h0 (hA.1 r j))
        (mul_nonneg ht (show 0 ≤ e i j by simp [e,Pi.single_apply]; split <;> norm_num))
    simpa [P,hs] using hA.1 s j
  · intro s
    by_cases hs : s = r
    · rw [hs,mass]; nlinarith
    simpa [P,hs] using hA.2.1 s
  · intro hf s
    by_cases hs : s = r
    · rw [hs,mass,hA.2.2.1 hf r]; ring
    simpa [P,hs] using hA.2.2.1 hf s
  · change c ≤ σ*(A.updateRow r ((1-(t:ℝ)) • A r + (t:ℝ) • e i)).det
    rw [Matrix.det_updateRow_add,Matrix.det_updateRow_smul,Matrix.det_updateRow_smul,
        Matrix.updateRow_eq_self]
    linarith [mul_le_mul_of_nonneg_left big h0,mul_le_mul_of_nonneg_left good ht]

theorem toVertex (A : Mat) (hA : A ∈ domain ι full c σ) (hc : 0 < c) :
    ∃ p : Perm ι, JoinedIn (domain ι full c σ) A (vertex p) := by
  have partialPath (S : Finset ι) : ∃ B, JoinedIn (domain ι full c σ) A B ∧
      ∀ r ∈ S, ∃ i, B r = Pi.single i 1 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨A,JoinedIn.refl hA,by simp⟩
    | @insert r S hr ih =>
      obtain ⟨B,hB,rows⟩ := ih
      obtain ⟨i,path⟩ := raiseRow B hB.target_mem hc r
      refine ⟨_,hB.trans path,?_⟩
      intro s hs
      rcases Finset.mem_insert.mp hs with e|e
      · subst s; exact ⟨i,Matrix.updateRow_self⟩
      · have ne : s ≠ r := by rintro rfl; contradiction
        rw [Matrix.updateRow_ne ne]
        exact rows s e
  obtain ⟨B,hB,h⟩ := partialPath Finset.univ
  choose p hp using fun r => h r (Finset.mem_univ r)
  have inj : Function.Injective p := by
    intro i j eq
    by_contra ne
    have z : B.det = 0 := Matrix.det_zero_of_row_eq ne (by rw [hp i,hp j,eq])
    have big := hB.target_mem.2.2.2
    rw [z,mul_zero] at big
    linarith
  let q := Equiv.ofBijective p (Finite.injective_iff_bijective.mp inj)
  have eq : B = vertex q := by
    ext i j
    simp [hp,vertex,Matrix.one_apply,Pi.single_apply,q,eq_comm]
  exact ⟨q,eq ▸ hB⟩

theorem cyclePath (p q : Perm ι) (hq : q.IsThreeCycle)
    (hp : σ*(vertex p).det = 1) (hc : c ≤ 1/4) :
    JoinedIn (domain ι full c σ) (vertex p) (vertex (p*q)) := by
  let A := vertex p
  let B := vertex (p*q)
  let P : Path A B := {
    toFun := fun t => (1-(t:ℝ)) • A + (t:ℝ) • B
    continuous_toFun := by fun_prop
    source' := by simp
    target' := by simp }
  refine ⟨P,?_⟩
  intro t
  have ht := t.property.1
  have hu := t.property.2
  have h0 : 0 ≤ 1-(t:ℝ) := by linarith
  have pt : P t = (1-(t:ℝ)) • A + (t:ℝ) • B := rfl
  have mass (i : ι) : ∑ j, P t i j = 1 := by
    rw [pt]
    simp [A,B,vertex,Matrix.one_apply,Finset.sum_add_distrib]
  refine ⟨?_,fun i => (mass i).le,fun _ => mass,?_⟩
  · intro i j
    rw [pt]
    simp [A,B,vertex,Matrix.one_apply]
    split_ifs <;> linarith
  · change c ≤ σ*((1-(t:ℝ)) • A + (t:ℝ) • A.submatrix q id).det
    rw [cycleDet A q hq, mul_left_comm, show σ*A.det = 1 from hp,mul_one]
    nlinarith [sq_nonneg ((t:ℝ)-1/2)]

theorem sameParity (p q : Perm ι) (hp : σ*(vertex p).det = 1)
    (eq : p.sign = q.sign) (hc : c ≤ 1/4) :
    JoinedIn (domain ι full c σ) (vertex p) (vertex q) := by
  have mem : p⁻¹*q ∈ Subgroup.closure {s : Perm ι | s.IsThreeCycle} := by
    rw [closure_three_cycles_eq_alternating, mem_alternatingGroup]
    simp [eq]
  have base (a : Perm ι) (ha : σ*(vertex a).det = 1) : vertex a ∈ domain ι full c σ := by
    have mass (i : ι) : ∑ j, vertex a i j = 1 := by simp [vertex,Matrix.one_apply]
    exact ⟨by intro i j; simp [vertex,Matrix.one_apply]; split <;> norm_num,
      fun i => (mass i).le,fun _ => mass, by linarith⟩
  have keep (a x : Perm ι) (ha : σ*(vertex a).det = 1)
      (hx : x ∈ Subgroup.closure {s : Perm ι | s.IsThreeCycle}) :
      σ*(vertex (a*x)).det = 1 := by
    rw [closure_three_cycles_eq_alternating,mem_alternatingGroup] at hx
    simpa [vertexDet,hx] using ha
  have path (x : Perm ι) (hx : x ∈ Subgroup.closure {s : Perm ι | s.IsThreeCycle}) :
      ∀ a : Perm ι, σ*(vertex a).det = 1 →
        JoinedIn (domain ι full c σ) (vertex a) (vertex (a*x)) := by
    induction hx using Subgroup.closure_induction with
    | mem x hx => exact fun a ha => cyclePath a x hx ha hc
    | one => intro a ha; rw [mul_one]; exact JoinedIn.refl (base a ha)
    | mul x y hx hy ix iy =>
      intro a ha
      rw [← mul_assoc]
      exact (ix a ha).trans (iy _ (keep a x ha hx))
    | inv x hx ix =>
      intro a ha
      have rev := ix _ (keep a x⁻¹ ha (Subgroup.inv_mem _ hx))
      rw [inv_mul_cancel_right] at rev
      exact rev.symm
  simpa using path _ mem p hp

theorem signedPath (A B : Mat) (ha : A ∈ domain ι full c σ)
    (hb : B ∈ domain ι full c σ) (hs : σ = 1 ∨ σ = -1)
    (hc : 0 < c) (cap : c ≤ 1/4) :
    JoinedIn (domain ι full c σ) A B := by
  obtain ⟨p,hp⟩ := toVertex A ha hc
  obtain ⟨q,hq⟩ := toVertex B hb hc
  have s (v : Perm ι) (h : vertex v ∈ domain ι full c σ) :
      σ*(vertex v).det = 1 := by
    have hi := h.2.2.2
    rw [vertexDet] at hi ⊢
    rcases hs with rfl|rfl <;> rcases Int.units_eq_one_or v.sign with e|e <;>
      norm_num [e] at hi ⊢ <;> linarith
  have u := s p hp.target_mem
  have v := s q hq.target_mem
  have eq : p.sign = q.sign := by
    rw [vertexDet] at u v
    rcases Int.units_eq_one_or p.sign with e|e <;>
      rcases Int.units_eq_one_or q.sign with f|f <;>
      norm_num [e,f] at u v ⊢ <;> linarith
  exact hp.trans ((sameParity p q u eq cap).trans hq.symm)

def closedRegion (ι : Type) [Fintype ι] [DecidableEq ι] (full : Bool) (c : ℝ) :
    Set (Matrix ι ι ℝ) :=
  {A | (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j ≤ 1) ∧
    (full = true → ∀ i, ∑ j, A i j = 1) ∧ c ≤ |A.det|}

theorem noCrossing (A B : Mat) (hc : 0 < c) (ha : A.det ≤ 0) (hb : 0 ≤ B.det)
    (path : JoinedIn (closedRegion ι full c) A B) : False := by
  obtain ⟨p,hp⟩ := path
  have h : Continuous (fun t => (p t).det) := p.continuous.matrix_det
  obtain ⟨t,_,zero⟩ := intermediate_value_Icc
    (show (0:unitInterval) ≤ 1 by exact zero_le_one) h.continuousOn
    (show (0:ℝ) ∈ Set.Icc (p 0).det (p 1).det from by simpa using And.intro ha hb)
  have big := (hp t).2.2.2
  change (p t).det = 0 at zero
  rw [zero,abs_zero] at big
  linarith

theorem classification (A B : Mat) (ha : A ∈ closedRegion ι full c)
    (hb : B ∈ closedRegion ι full c) (hc : 0 < c) (cap : c ≤ 1/4) :
    JoinedIn (closedRegion ι full c) A B ↔ (0 < A.det ↔ 0 < B.det) := by
  constructor
  · intro path
    constructor
    · intro ua
      by_contra! ub
      exact noCrossing B A hc ub ua.le path.symm
    · intro ub
      by_contra! ua
      exact noCrossing A B hc ua ub.le path
  · intro eq
    have da := ha.2.2.2
    have db := hb.2.2.2
    by_cases h : 0 < A.det
    · rw [abs_of_pos h] at da
      rw [abs_of_pos (eq.mp h)] at db
      apply JoinedIn.mono (signedPath (σ := 1) (full := full) A B
        ⟨ha.1,ha.2.1,ha.2.2.1,by simpa using da⟩
        ⟨hb.1,hb.2.1,hb.2.2.1,by simpa using db⟩ (Or.inl rfl) hc cap)
      intro M hm
      exact ⟨hm.1,hm.2.1,hm.2.2.1,by linarith [hm.2.2.2,le_abs_self M.det]⟩
    · rw [abs_of_nonpos (le_of_not_gt h)] at da
      rw [abs_of_nonpos (le_of_not_gt (mt eq.mpr h))] at db
      apply JoinedIn.mono (signedPath (σ := -1) (full := full) A B
        ⟨ha.1,ha.2.1,ha.2.2.1,by simpa using da⟩
        ⟨hb.1,hb.2.1,hb.2.2.1,by simpa using db⟩ (Or.inr rfl) hc cap)
      intro M hm
      exact ⟨hm.1,hm.2.1,hm.2.2.1,by linarith [hm.2.2.2,neg_le_abs M.det]⟩

theorem bothSigns (i j : ι) (ne : i ≠ j) (full : Bool) (cap : c ≤ 1/4) :
    ∃ A B : Mat, A ∈ closedRegion ι full c ∧ B ∈ closedRegion ι full c ∧
      A.det = 1 ∧ B.det = -1 := by
  have h (p : Perm ι) : vertex p ∈ closedRegion ι full c := by
    have mass (r : ι) : ∑ s, vertex p r s = 1 := by simp [vertex,Matrix.one_apply]
    refine ⟨by intro r s; simp [vertex,Matrix.one_apply]; split <;> norm_num,
      fun r => (mass r).le, fun _ => mass, ?_⟩
    rw [vertexDet]
    rcases Int.units_eq_one_or p.sign with e|e <;> norm_num [e] <;> linarith
  exact ⟨_,_,h 1,h (Equiv.swap i j),by simp [vertexDet], by simp [vertexDet,Equiv.Perm.sign_swap ne]⟩
end
end DeepThought.QuarterClosed
