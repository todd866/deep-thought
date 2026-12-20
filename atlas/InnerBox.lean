import EconomicalEdge
noncomputable section
namespace DeepThought.InnerBox
open CurvatureTable NormalBudget EconomicalEdge
variable {n : ℕ} {a : Fin n → Vec n} {b : Word n → Vec n} {e : ℝ}

def dual (a : Fin n → Vec n) : Vec n →ₗ[ℝ] Vec n where
  toFun z k := ∑ i, z i * a i k
  map_add' u v := by ext k; simp [add_mul,Finset.sum_add_distrib]
  map_smul' r v := by ext k; simp [Finset.mul_sum,mul_assoc]

theorem exchange (a : Fin n → Vec n) (z v : Vec n) :
    dot (dual a z) v = ∑ i, z i * dot (a i) v := by
  simp only [dot,dual,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

def Inside (e : ℝ) (y : Vec n) := ∀ i, e ≤ y i ∧ y i ≤ 1-e

theorem positive (nb : ∀ x k, 0 ≤ b x k)
    (close : ∀ i x, |target x i - dot (a i) (b x)| ≤ e)
    (z : Vec n) (nz : ∀ k, 0 ≤ dual a z k) (y : Vec n) (box : Inside e y) :
    0 ≤ dot z y := by
  let x : Word n := fun i => decide (0 ≤ z i)
  have p : 0 ≤ dot (dual a z) (b x) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (nz k) (nb x k)
  rw [exchange] at p
  refine p.trans (Finset.sum_le_sum fun i _ => ?_)
  obtain ⟨l,h⟩ := abs_le.mp (close i x)
  rcases le_or_gt 0 (z i) with s|s
  · have t : target x i = 0 := by simp [target,x,s]
    rw [t] at l
    exact mul_le_mul_of_nonneg_left (by linarith [(box i).1]) s
  · have t : target x i = 1 := by simp [target,x,s]
    rw [t] at h
    exact mul_le_mul_of_nonpos_left (by linarith [(box i).2]) s.le

def spike (e : ℝ) (i : Fin n) : Vec n := fun j => e + if j=i then 1-2*e else 0

theorem value (z : Vec n) (i : Fin n) :
    dot z (spike e i) = dot z (fun _ => e) + z i * (1-2*e) := by
  simp [dot,spike,mul_add,Finset.sum_add_distrib]

theorem inSpike (lt : 2*e < 1) (i : Fin n) : Inside e (spike e i) := by
  intro j; unfold spike; split <;> constructor <;> linarith

theorem zero (pe : 0 < e) (lt : 2*e < 1) (z : Vec n)
    (good : ∀ y, Inside e y → 0 ≤ dot z y) (eq : dot z (fun _ => e) = 0) : z = 0 := by
  have nn (i) : 0 ≤ z i * e := by
    have t := good _ (inSpike lt i)
    rw [value,eq,zero_add] at t
    exact mul_nonneg (nonneg_of_mul_nonneg_left t (by linarith)) pe.le
  ext i
  have t := (Finset.sum_eq_zero_iff_of_nonneg (s:=Finset.univ) (fun j _ => nn j)).mp eq i
    (Finset.mem_univ _)
  exact (mul_eq_zero.mp t).resolve_right pe.ne'

theorem onto (pe : 0 < e) (lt : 2*e < 1) (nb : ∀ x k, 0 ≤ b x k)
    (close : ∀ i x, |target x i - dot (a i) (b x)| ≤ e) :
    Function.Surjective (dual a) := by
  apply LinearMap.injective_iff_surjective.mp
  rw [injective_iff_map_eq_zero]
  intro z hz
  have good := positive nb close z (by simp [hz])
  have neg := positive nb close (-z) (by simp [hz])
  have box : Inside e (fun _ : Fin n => e) := fun _ => ⟨le_rfl,by linarith⟩
  apply zero pe lt z good
  have t := neg _ box
  simp only [dot,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib] at t
  exact le_antisymm (neg_nonneg.mp t) (good _ box)

def readout (a : Fin n → Vec n) : Vec n →ₗ[ℝ] Vec n where
  toFun v i := dot (a i) v
  map_add' u v := by ext i; simp [dot,mul_add,Finset.sum_add_distrib]
  map_smul' r v := by ext i; simp [dot,Finset.mul_sum,mul_left_comm]

theorem eval (z : Vec n) (k : Fin n) (hk : dual a z = Pi.single k 1) (v : Vec n) :
    dot z (readout a v) = v k := by
  change ∑ i, z i * dot (a i) v = _
  rw [← exchange,hk]
  simp [dot,Pi.single_apply]

theorem liftBox (pe : 0 < e) (lt : 2*e < 1) (nb : ∀ x k, 0 ≤ b x k)
    (close : ∀ i x, |target x i - dot (a i) (b x)| ≤ e) :
    ∃ g : Vec n →ₗ[ℝ] Vec n, (∀ y, readout a (g y) = y) ∧
      (∀ y, Inside e y → ∀ k, 0 ≤ g y k) ∧ (∀ k, 0 < g (fun _ => e) k) := by
  have sur := onto pe lt nb close
  have inj : Function.Injective (readout a) := by
    intro v w eq
    ext k
    obtain ⟨z,hz⟩ := sur (Pi.single k 1)
    rw [← eval z k hz v,← eval z k hz w,eq]
  let E := LinearEquiv.ofBijective (readout a) ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩
  let g := E.symm.toLinearMap
  have right (y) : readout a (g y) = y := E.apply_symm_apply y
  have nn (y) (hy : Inside e y) (k) : 0 ≤ g y k := by
    obtain ⟨z,hz⟩ := sur (Pi.single k 1)
    rw [← eval z k hz (g y),right]
    apply positive nb close z _ y hy
    intro j; rw [hz]; simp [Pi.single_apply]; split <;> norm_num
  refine ⟨g,right,nn,fun k => ?_⟩
  have box : Inside e (fun _ : Fin n => e) := fun _ => ⟨le_rfl,by linarith⟩
  apply lt_of_le_of_ne (nn _ box k)
  intro eq
  obtain ⟨z,hz⟩ := sur (Pi.single k 1)
  have good (y) (hy : Inside e y) : 0 ≤ dot z y := by
    have t := nn y hy k
    rwa [← eval z k hz (g y),right] at t
  rw [← eval z k hz (g _),right] at eq
  have z0 := zero pe lt z good eq.symm
  have t := congrFun hz k
  simp [z0] at t

theorem overlap (lt : 2*e < 1) (g : Vec n →ₗ[ℝ] Vec n)
    (nn : ∀ y, Inside e y → ∀ k, 0 ≤ g y k) (pos : ∀ k, 0 < g (fun _ => e) k)
    {i j : Fin n} (ne : i ≠ j) (k : Fin n) :
    0 < g (spike e i) k + g (spike e j) k := by
  let y := spike e i + spike e j - (fun _ : Fin n => e)
  have hy : Inside e y := by
    intro l
    simp only [y,Pi.sub_apply,Pi.add_apply,spike]
    split_ifs <;> grind
  have h := nn y hy k
  simp only [y,map_sub,map_add,Pi.sub_apply,Pi.add_apply] at h
  linarith [pos k]
end DeepThought.InnerBox
