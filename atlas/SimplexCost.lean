import PairDistance
noncomputable section
namespace DeepThought.SimplexCost
open CurvatureTable NormalBudget ContextAlias FiniteResolution PairDistance
variable {n d : ℕ} {γ δ : ℝ} {u : Fin n → Vec d} {v : Word n → Vec d}
  {h : Fin n → Word n → Vec d}

def leaf (i : Fin n) : Word n := fun k => decide (i ≠ k)
def total (h : Fin n → Word n → Vec d) := ∑ i, cost h (leaf i)
def fits (δ : ℝ) (v : Word n → Vec d) :=
  ∀ i j : Fin n, i ≠ j → distSq (v (leaf i)) (v (leaf j)) ≤ 2*δ^2

theorem direction (i j k : Fin n) :
    orient (leaf i) (leaf j) k = (if j = k then 1 else 0) - (if i = k then 1 else 0) := by
  by_cases a : i = k <;> by_cases b : j = k <;> simp [orient,lost,leaf,a,b]

theorem two {i j : Fin n} (e : i ≠ j) : width (leaf i) (leaf j) = 2 := by
  have t (k : Fin n) : (orient (leaf i) (leaf j) k)^2 =
      (if j = k then (1:ℝ) else 0) + (if i = k then 1 else 0) := by
    rw [direction]
    split_ifs <;> first | norm_num1; done | grind
  simp [width,t,Finset.sum_add_distrib]
  norm_num

def slack (b : ℝ) (f : Fin n → ℝ) (i j : Fin n) :=
  f i + f j - 2*b - (if i = j then 2*(f i-b) else 0)

theorem accounting (b : ℝ) (f : Fin n → ℝ) :
    (∑ i, ∑ j, slack b f i j) = 2*((n:ℝ)-1)*((∑ i, f i) - n*b) := by
  simp [slack,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem optimal (hn : 2 ≤ n) (ok : robust γ u v h) (c : contractive u)
    (lo : 0 ≤ δ) (near : fits δ v) :
    n*(2*γ-δ) ≤ total h ∧ (total h = n*(2*γ-δ) →
      ∀ i j : Fin n, i ≠ j → cost h (leaf i) + cost h (leaf j) = 2*(2*γ-δ)) := by
  let f := fun i => cost h (leaf i)
  let s := slack (2*γ-δ) f
  have nn (i j : Fin n) : 0 ≤ s i j := by
    by_cases p : i = j
    · subst j; simp [s,slack]; linarith
    · have a := PairDistance.lower ok c (leaf i) (leaf j) lo
        (by rw [two p]; exact near i j p)
      rw [two p] at a
      simp [s,slack,p,f]
      linarith
  have row (i) : 0 ≤ ∑ j, s i j := Finset.sum_nonneg (fun j _ => nn i j)
  have acc : (∑ i, ∑ j, s i j) = 2*((n:ℝ)-1)*(total h - n*(2*γ-δ)) :=
    accounting _ f
  constructor
  · have a := Finset.sum_nonneg (s := Finset.univ) (fun i _ => row i)
    rw [acc] at a
    have big : (2:ℝ) ≤ n := by exact_mod_cast hn
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right a (by linarith))
  · intro opt i j p
    rw [opt,sub_self,mul_zero] at acc
    have a := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => row k)).mp acc i (Finset.mem_univ _)
    have b := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => nn i k)).mp a j (Finset.mem_univ _)
    simpa [s,slack,p,f,sub_eq_zero] using b

theorem simplex (hn : 2 ≤ n) (ok : robust γ u v h) (c : contractive u)
    (lo : 0 ≤ δ) (near : fits δ v) (opt : total h = n*(2*γ-δ))
    (i j : Fin n) (p : i ≠ j) :
    distSq (v (leaf i)) (v (leaf j)) = 2*δ^2 := by
  have a := (optimal hn ok c lo near).2 opt i j p
  have b := rigid ok c (leaf i) (leaf j) lo (by rw [two p]; exact near i j p)
    (by rw [two p]; exact a)
  apply le_antisymm (near i j p)
  refine le_trans ?_ (c _ _)
  change _ ≤ ∑ k, (gap u v (leaf i) (leaf j) k)^2
  simp only [b,mul_pow,← Finset.mul_sum]
  rw [show (∑ k, (orient (leaf i) (leaf j) k)^2) = 2 from two p,mul_comm]

theorem dimension (hn : 2 ≤ n) (pos : 0 < γ) (ok : robust γ u v h) (c : contractive u)
    (pd : 0 < δ) (near : fits δ v) (opt : total h = n*(2*γ-δ)) : n ≤ d := by
  by_contra! small
  obtain ⟨w,_,⟨j,nz⟩,ann,_⟩ := NormalBudget.kernel u Finset.univ (by simpa using small)
  have same (i : Fin n) : w i = w j := by
    by_cases p : i = j
    · rw [p]
    have a := (optimal hn ok c pd.le near).2 opt i j p
    have b := rigid ok c (leaf i) (leaf j) pd.le (by rw [two p]; exact near i j p)
      (by rw [two p]; exact a)
    have z : (∑ k, w k * gap u v (leaf i) (leaf j) k) = 0 := by
      simp only [gap,mul_sub,Finset.sum_sub_distrib,ann,sub_self]
    have m (k : Fin n) : w k * gap u v (leaf i) (leaf j) k =
        (if j = k then w k * δ else 0) - (if i = k then w k * δ else 0) := by
      rw [b,direction]
      split_ifs <;> ring
    simp only [m,Finset.sum_sub_distrib] at z
    have eq : w j * δ = w i * δ := by simpa [sub_eq_zero] using z
    exact mul_right_cancel₀ pd.ne' eq.symm
  let t : Word n := fun _ => true
  have yes (i) : 0 < dot (u i) (v t) := by
    have k := ok i t
    simp only [t,ite_true,gauss] at k
    unfold t
    linarith [normNN (h i (fun _ => true))]
  have good := Finset.sum_pos (s := Finset.univ) (fun i _ => yes i)
    (Finset.univ_nonempty_iff.mpr ⟨j⟩)
  have z := ann (v t)
  simp_rw [same,← Finset.mul_sum] at z
  exact (mul_ne_zero nz good.ne') z

theorem attainWithScores (n : ℕ) (hi : δ ≤ 2*γ) :
    ∃ (a : Fin n → Vec n) (b : Word n → Vec n) (h : Fin n → Word n → Vec n),
      robust γ a b h ∧ contractive a ∧ fits δ b ∧ total h = n*(2*γ-δ) ∧
      (∀ i, distSq (b (leaf i)) (b (fun _ => true)) = δ^2) ∧
      cost h (fun _ => true) = 0 ∧
      ∀ i k, b (leaf i) k = if i = k then γ-δ else γ := by
  let a := fun i : Fin n => axis i 1
  let b := fun (z : Word n) (i : Fin n) => if z i then γ else γ-δ
  let h := fun (i : Fin n) (z : Word n) => axis i (if z i then 0 else √(2*γ-δ))
  have price (i z) : dot (h i z) (h i z) = if z i then 0 else 2*γ-δ := by
    unfold h
    rw [project]
    split <;> simp [axis,Real.mul_self_sqrt (sub_nonneg.mpr hi)]
  have len (x y : Word n) : distSq (b x) (b y) = width x y * δ^2 := by
    unfold distSq width
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    cases p : x i <;> cases q : y i <;> simp [b,orient,lost,p,q]
  refine ⟨a,b,h,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i z
    simp only [gauss,a,project,one_mul,b,price]
    cases z i <;> simp; linarith
  · intro s t
    simp [a,project,distSq]
  · intro i j p
    rw [len,two p]
  · have m (i : Fin n) : cost h (leaf i) = 2*γ-δ := by
      unfold cost
      simp only [price,leaf,decide_eq_true_eq,ne_eq,ite_not]
      simp
    simp [total,m,mul_sub]
  · intro i
    have m (k : Fin n) : (orient (leaf i) (fun _ => true) k)^2 =
        if i = k then (1:ℝ) else 0 := by
      by_cases p : i = k <;> simp [orient,lost,leaf,p]
    simp [len,width,m]
  · simp [cost,price]
  · intro i k
    simp [b,leaf]

theorem attain (n : ℕ) (hi : δ ≤ 2*γ) :
    ∃ (a : Fin n → Vec n) (b : Word n → Vec n) (h : Fin n → Word n → Vec n),
      robust γ a b h ∧ contractive a ∧ fits δ b ∧ total h = n*(2*γ-δ) ∧
      (∀ i, distSq (b (leaf i)) (b (fun _ => true)) = δ^2) ∧
      cost h (fun _ => true) = 0 := by
  obtain ⟨a,b,h,r,c,f,t,l,z,_⟩ := attainWithScores n hi
  exact ⟨a,b,h,r,c,f,t,l,z⟩

theorem collapsed (n : ℕ) (pos : 0 < γ) :
    ∃ (a : Fin n → Vec 1) (b : Word n → Vec 1) (h : Fin n → Word n → Vec 1),
      robust γ a b h ∧ contractive a ∧ fits 0 b ∧ total h = n*(2*γ-0) := by
  let t : ℝ := n + 1
  have tp : 0 < t := by unfold t; positivity
  let a := fun _ : Fin n => fun _ : Fin 1 => 1/t
  let b := fun _ : Word n => fun _ : Fin 1 => γ*t
  let h := fun (i : Fin n) (z : Word n) (_ : Fin 1) => if z i then 0 else √(2*γ)
  have price (i z) : dot (h i z) (h i z) = if z i then 0 else 2*γ := by
    change (∑ _ : Fin 1, (if z i then (0:ℝ) else √(2*γ)) * (if z i then 0 else √(2*γ))) = _
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,one_smul]
    split
    · exact zero_mul _
    · exact Real.mul_self_sqrt (by positivity)
  have base (i z) : dot (a i) (b z) = γ := by
    simp [a,b,dot]
    field_simp
  refine ⟨a,b,h,?_,?_,?_,?_⟩
  · intro i z
    simp only [gauss,base,price]
    cases z i <;> simp; linarith
  · intro s r
    simp [a,dot,distSq]
    have le : (n:ℝ) ≤ t^2 := by unfold t; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right le (sq_nonneg (s 0 - r 0))]
  · intro i j _
    simp [b,distSq]
  · have m (i : Fin n) : cost h (leaf i) = 2*γ := by
      unfold cost
      simp only [price,leaf,decide_eq_true_eq,ne_eq,ite_not]
      simp
    simp [total,m]

end DeepThought.SimplexCost
