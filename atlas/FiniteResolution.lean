import ContextAlias
noncomputable section
namespace DeepThought.FiniteResolution
open CurvatureTable NormalBudget FullCurvature ContextAlias
variable {n d : ℕ} {γ δ r : ℝ} {I : Type}

def close (δ : ℝ) (key : Word n → I) (u : Fin n → Vec d) (v : Word n → Vec d) :=
  ∀ x y, key x = key y → ∀ i, |dot (u i) (v x) - dot (u i) (v y)| ≤ δ

theorem lower (key : Word n → I) (u : Fin n → Vec d) (v : Word n → Vec d)
    (h : Fin n → Word n → Vec d) (ok : robust γ u v h) (same : close δ key u v) :
    (2*γ-δ)*edits (unionWord key) ≤ mixed h := by
  classical
  unfold edits mixed
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  unfold lost
  split
  · next e =>
      have a := ok i x
      have m := e.2
      unfold unionWord at m
      obtain ⟨y,eq,t⟩ := of_decide_eq_true m
      have b := ok i y
      simp only [e.1,Bool.false_eq_true,ite_false,gauss] at a
      simp only [t,ite_true,gauss] at b
      linarith [(abs_le.mp (same y x eq i)).2,normNN (h i y)]
  · rw [mul_zero]; exact normNN _

theorem capacity [Fintype I] (hi : δ ≤ 2*γ) (key : Word n → I)
    (u : Fin n → Vec d) (v : Word n → Vec d) (h : Fin n → Word n → Vec d)
    (ok : robust γ u v h) (same : close δ key u v) :
    (2*γ-δ)*((2:ℝ)^n - Fintype.card I) ≤ mixed h :=
  (mul_le_mul_of_nonneg_left (ContextAlias.count key) (sub_nonneg.mpr hi)).trans
    (lower key u v h ok same)

def score (γ δ : ℝ) (x z : Word n) (i : Fin n) :=
  if x i then γ else if z i then γ-δ else -γ

theorem diameter {x y z : Word n} {i : Fin n} (lo : 0 ≤ δ)
    (hx : x i = true → z i = true) (hy : y i = true → z i = true) :
    |score γ δ x z i - score γ δ y z i| ≤ δ := by
  rw [abs_le]
  constructor <;>
    cases a : x i <;> cases b : y i <;> cases c : z i <;>
    simp [score,a,b,c] at hx hy ⊢ <;> linarith

theorem square (x z : Word n) (i : Fin n) :
    score γ δ x z i ^ 2 = γ^2 - (2*γ-δ)*δ*lost x z i := by
  cases a : x i <;> cases b : z i <;> simp [score,lost,a,b]; ring

theorem attain (key : Word n → I) (pos : 0 < γ) (lo : 0 ≤ δ) (hi : δ ≤ 2*γ)
    (hr : 0 < r) (eq : r^2 = 2^n) :
    ∃ (u : Fin n → Vec n) (v : Word n → Vec n) (h : Fin n → Word n → Vec n),
      robust γ u v h ∧ close δ key u v ∧ mixed h = (2*γ-δ)*edits (unionWord key) ∧
      full u v h = 2*γ*n*r + (2*γ-δ)*(2-δ/(γ*r))*edits (unionWord key) := by
  let f := unionWord key
  let t := √(γ*r)
  have sq : t^2 = γ*r := Real.sq_sqrt (by positivity)
  have tp : 0 < t := by unfold t; positivity
  let a := fun i : Fin n => axis i t
  let b := fun (x : Word n) i => score γ δ x (f x) i / t
  let c := fun i (x : Word n) => axis i (√((2*γ-δ)*lost x (f x) i))
  have price (i x) : dot (c i x) (c i x) = (2*γ-δ)*lost x (f x) i := by
    have nn : 0 ≤ lost x (f x) i := by unfold lost; split <;> norm_num
    unfold c
    rw [project]
    simpa only [axis,ite_true] using Real.mul_self_sqrt (mul_nonneg (sub_nonneg.mpr hi) nn)
  have base (i x) : dot (a i) (b x) = score γ δ x (f x) i := by
    rw [show a i = axis i t by rfl,project]
    unfold b
    field_simp
  have aa (i : Fin n) : dot (a i) (a i) = γ*r := by
    rw [show a i = axis i t by rfl,project]
    simpa [axis,pow_two] using sq
  have bb (x : Word n) : dot (b x) (b x) =
      n*(γ/r) - (2*γ-δ)*(δ/(γ*r))*(∑ i, lost x (f x) i) := by
    have m (i : Fin n) : b x i * b x i =
        γ/r - (2*γ-δ)*(δ/(γ*r))*lost x (f x) i := by
      unfold b
      rw [← pow_two,div_pow,sq,square]
      field_simp
    simp [dot,m,Finset.sum_sub_distrib,Finset.mul_sum]
  have cc : mixed c = (2*γ-δ)*edits f := by
    simp only [mixed,cost,price,edits,Finset.mul_sum]
  refine ⟨a,b,c,?_,?_,cc,?_⟩
  · intro i x
    simp only [gauss,base,price]
    cases e : x i <;> cases j : f x i <;> simp [score,e,j,lost]; linarith
  · intro x y p i
    have e : f x = f y := constant key p
    rw [base,base,e]
    exact diameter lo (e ▸ covers key x i : x i = true → f y i = true) (covers key y i)
  · rw [full,cc]
    simp only [size,aa,bb,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,Fintype.card_fin,edits,Finset.mul_sum]
    have card : (Fintype.card (Word n) : ℝ) = 2^n := by simp [Word]
    rw [card,← eq]
    change _ = 2*γ*n*r + ∑ x, ∑ i, (2*γ-δ)*(2-δ/(γ*r))*lost x (f x) i
    simp only [← Finset.mul_sum]
    field_simp
    ring

end DeepThought.FiniteResolution
