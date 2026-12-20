import FiniteResolution
noncomputable section
namespace DeepThought.PairDistance
open CurvatureTable NormalBudget ContextAlias FiniteResolution
variable {n d : ℕ} {γ δ : ℝ} {u : Fin n → Vec d} {v : Word n → Vec d}
  {h : Fin n → Word n → Vec d}

def orient (x y : Word n) (i : Fin n) := lost y x i - lost x y i
def width (x y : Word n) := ∑ i, (orient x y i)^2
def gap (u : Fin n → Vec d) (v : Word n → Vec d) (x y : Word n) (i : Fin n) :=
  dot (u i) (v x) - dot (u i) (v y)
def distSq (a b : Vec d) := ∑ i, (a i - b i)^2
def contractive (u : Fin n → Vec d) :=
  ∀ a b : Vec d, ∑ i, (dot (u i) a - dot (u i) b)^2 ≤ distSq a b

theorem work (ok : robust γ u v h) (x y : Word n) :
    2*γ*width x y ≤ cost h x + cost h y + ∑ i, orient x y i * gap u v x y i := by
  unfold width cost
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have a := ok i x
  have b := ok i y
  cases p : x i <;> cases q : y i <;>
    simp [orient,lost,p,q,gauss,gap] at a b ⊢ <;>
    linarith [normNN (h i x),normNN (h i y)]

theorem lower (ok : robust γ u v h) (c : contractive u) (x y : Word n)
    (lo : 0 ≤ δ) (near : distSq (v x) (v y) ≤ width x y * δ^2) :
    width x y * (2*γ-δ) ≤ cost h x + cost h y := by
  have nn : 0 ≤ width x y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have b : ∑ i, (gap u v x y i)^2 ≤ width x y * δ^2 := (c _ _).trans near
  have a := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (orient x y) (gap u v x y)
  have e : (∑ i, orient x y i * gap u v x y i)^2 ≤ (width x y * δ)^2 := by
    exact a.trans ((mul_le_mul_of_nonneg_left b nn).trans_eq (by ring))
  have z := le_of_sq_le_sq e (mul_nonneg nn lo)
  linarith [work ok x y]

theorem stability (ok : robust γ u v h) (c : contractive u) (x y : Word n)
    (lo : 0 ≤ δ) (near : distSq (v x) (v y) ≤ width x y * δ^2) :
    (∑ i, (gap u v x y i - δ * orient x y i)^2) ≤
      2*δ*(cost h x + cost h y - width x y*(2*γ-δ)) := by
  have b : ∑ i, (gap u v x y i)^2 ≤ width x y * δ^2 := (c _ _).trans near
  have m (i : Fin n) : (gap u v x y i - δ * orient x y i)^2 =
      (gap u v x y i)^2 - 2*δ*(orient x y i * gap u v x y i) +
      δ^2*(orient x y i)^2 := by ring
  simp only [m,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  have a := mul_le_mul_of_nonneg_left (work ok x y) lo
  unfold width at *
  linarith

theorem rigid (ok : robust γ u v h) (c : contractive u) (x y : Word n)
    (lo : 0 ≤ δ) (near : distSq (v x) (v y) ≤ width x y * δ^2)
    (opt : cost h x + cost h y = width x y * (2*γ-δ)) (i : Fin n) :
    gap u v x y i = δ * orient x y i := by
  have s := stability ok c x y lo near
  rw [opt,sub_self,mul_zero] at s
  have a : (gap u v x y i - δ * orient x y i)^2 ≤ 0 :=
    (Finset.single_le_sum (f := fun j => (gap u v x y j - δ * orient x y j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans s
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm a (sq_nonneg _)))

/-- Optimal short steps force an endpoint separation even without endpoint optimality. -/
theorem chain (ok : robust γ u v h) (c : contractive u) (x y z : Word n)
    (lo : 0 ≤ δ) (xy : distSq (v x) (v y) ≤ width x y * δ^2)
    (yz : distSq (v y) (v z) ≤ width y z * δ^2)
    (a : cost h x + cost h y = width x y * (2*γ-δ))
    (b : cost h y + cost h z = width y z * (2*γ-δ)) :
    width x z * δ^2 ≤ distSq (v x) (v z) := by
  refine le_trans ?_ (c (v x) (v z))
  unfold width
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have e : orient x y i + orient y z i = orient x z i := by
    cases p : x i <;> cases q : y i <;> cases r : z i <;> norm_num [orient,lost,p,q,r]
  have t : dot (u i) (v x) - dot (u i) (v z) = δ * orient x z i := by
    rw [← e,mul_add,← rigid ok c x y lo xy a i,← rigid ok c y z lo yz b i]
    unfold gap
    ring
  rw [t,mul_pow,mul_comm]

theorem attain (x y : Word n) (hi : δ ≤ 2*γ) :
    ∃ (a : Fin n → Vec n) (b : Word n → Vec n) (h : Fin n → Word n → Vec n),
      robust γ a b h ∧ contractive a ∧ distSq (b x) (b y) = width x y * δ^2 ∧
      cost h x + cost h y = width x y * (2*γ-δ) ∧
      ∀ z, z ≠ x → z ≠ y → cost h z = 0 := by
  let f := fun z => if z = x then y else if z = y then x else z
  have fx : f x = y := by simp [f]
  have fy : f y = x := by by_cases e : y = x <;> simp [f,e]
  let a := fun i : Fin n => axis i 1
  let b := fun z => score γ δ z (f z)
  let h := fun i (z : Word n) => axis i (√((2*γ-δ)*lost z (f z) i))
  have price (i z) : dot (h i z) (h i z) = (2*γ-δ)*lost z (f z) i := by
    have nn : 0 ≤ lost z (f z) i := by unfold lost; split <;> norm_num
    unfold h
    rw [project]
    simpa only [axis,ite_true] using Real.mul_self_sqrt (mul_nonneg (sub_nonneg.mpr hi) nn)
  refine ⟨a,b,h,?_,?_,?_,?_,?_⟩
  · intro i z
    simp only [gauss,a,project,one_mul,b,price]
    cases p : z i <;> cases q : f z i <;> simp [score,lost,p,q]; linarith
  · intro s t
    simp [a,project,distSq]
  · unfold distSq width
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    cases p : x i <;> cases q : y i <;> simp [b,fx,fy,score,orient,lost,p,q]
  · unfold cost width
    rw [Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [price,fx,fy]
    cases p : x i <;> cases q : y i <;> simp [orient,lost,p,q]
  · intro z p q
    unfold cost
    apply Finset.sum_eq_zero
    intro i _
    rw [price]
    cases e : z i <;> simp [f,p,q,lost,e]

end DeepThought.PairDistance
