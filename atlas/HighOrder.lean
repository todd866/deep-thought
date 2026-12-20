import Coupling
namespace DeepThought.HighOrder
open DeepThought.Selector DeepThought.Temporal
open DeepThought.Coupling (fiber blank)
noncomputable section
variable {n : ℕ}

def a : Fin 5 → ℤ := ![1,-2,-2,1,2]
def b : Fin 5 → ℤ := ![0,-2,1,2,-1]
def g (x : Cell) := a x.1 * b x.2
def mark (x : Input n) := ∏ i, g (x i)
def floorWeight (n c : ℕ) : ℤ := 16^n + 1 + c
def W (c : ℕ) (x z : Input n) := floorWeight n c + mark x * mark z

theorem bounded (x : Input n) : |mark x| ≤ 4^n := by
  have aux (S : Finset (Fin n)) : |∏ i ∈ S, g (x i)| ≤ 4^S.card := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi,abs_mul,Finset.card_insert_of_notMem hi,pow_succ']
      have h : ∀ u v, |g (u,v)| ≤ 4 := by decide
      exact mul_le_mul (h _ _) ih (abs_nonneg _) (by decide)
  simpa [mark] using aux Finset.univ

theorem positive (c : ℕ) (x z : Input n) : 0 < W c x z := by
  have h := mul_le_mul (bounded x) (bounded z) (abs_nonneg _) (by positivity)
  rw [← abs_mul,← mul_pow] at h
  rw [show (4:ℤ)*4 = 16 by decide] at h
  unfold W floorWeight
  linarith [(abs_le.mp h).1]

theorem cancel (x : Input n) (i : Fin n) (v : Fin 5 → Cell)
    (zero : ∑ j, g (v j) = 0) :
    ∑ j, mark (Function.update x i (v j)) = 0 := by
  let S := Finset.univ.erase i
  have each (j) : mark (Function.update x i (v j)) = (∏ k ∈ S, g (x k)) * g (v j) := by
    unfold mark
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),Function.update_self]
    congr 1
    exact Finset.prod_congr rfl (fun k hk => by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1])
  simp only [each,← Finset.mul_sum,zero,mul_zero]

theorem marginal (x z : Input n) (i : Fin n) (c : ℕ) (p : Fin 5) (axis : Bool) :
    let v := fun j => if axis then (p,j) else (j,p)
    (∑ j, W c (Function.update x i (v j)) z) = 5 * floorWeight n c ∧
    (∑ j, W c z (Function.update x i (v j))) = 5 * floorWeight n c := by
  intro v
  have zero : ∑ j, g (v j) = 0 := by
    have ha : ∑ j, a j = 0 := by decide
    have hb : ∑ j, b j = 0 := by decide
    cases axis <;> simp [v,g,← Finset.mul_sum,← Finset.sum_mul,ha,hb]
  simp only [W,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,cancel x i v zero]
  simp

def score (s : Fin 3) (y : Tag) : ℤ :=
  (![![1,4,-6,-2,5,-3,-5,6],![1,4,-6,-2,7,-3,-5,4],![1,4,-6,-2,7,-3,-4,3]] s) y

set_option maxHeartbeats 1500000 in
theorem table (s : Fin 3) (y : Tag) :
    (∑ p : Cell, if emit s p = y then g p else 0) = score s y := by
  rw [Fintype.sum_prod_type]
  revert s y
  decide

def D (s : State n) (y : Output n) := ∏ i, score (s i) (y i)

theorem factor (s : State n) (y : Output n) :
    ∑ x ∈ fiber s y, mark x = D s y := by
  unfold D
  simp_rw [← table]
  rw [Fintype.prod_sum]
  unfold fiber
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.prod_ite_zero]
  simp [batch,funext_iff,mark]
/-- Count the input pairs giving exactly y followed by w. -/
def mass (c : ℕ) (F : Law n) (s : State n) (y w : Output n) :=
  ∑ x ∈ fiber s y, ∑ z ∈ fiber (F s y) w, W c x z

theorem actual (c : ℕ) (F : Law n) (s : State n) (y w : Output n) :
    mass c F s y w = ∑ x, ∑ z, if batch s x = y ∧ batch (F s (batch s x)) z = w
      then W c x z else 0 := by
  unfold mass fiber
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases e : batch s x = y
  · simp [e,Finset.sum_filter]
  · simp [e]

def background (c : ℕ) (y w : Output n) : ℤ :=
  (fiber (fun _ => 0) y).card * ((fiber (fun _ => 0) w).card * floorWeight n c)

theorem law (c : ℕ) (F : Law n) (s : State n) (y w : Output n) :
    mass c F s y w = background c y w + D s y * D (F s y) w := by
  have h : (fiber (F s y) w).card = (fiber (fun _ => 0) w).card := histogram _ _ _
  have l : (fiber s y).card = (fiber (fun _ => 0) y).card := histogram _ _ _
  rw [← factor,← factor]
  unfold mass W background
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,h,l]
  simp only [Finset.mul_sum,Finset.sum_mul]
  exact congrArg (_ + ·) Finset.sum_comm

theorem refTag (s : State n) : D s (blank n) = 1 := by
  have h : ∀ a, score a 0 = 1 := by decide
  exact Finset.prod_eq_one (fun i _ => h (s i))

theorem nonzero (s : State n) (y : Output n) : D s y ≠ 0 := by
  have h : ∀ a j, score a j ≠ 0 := by decide
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => h (s i) (y i))

def query (i : Fin n) : Output n := Function.update (blank n) i 7

theorem readSite (s : State n) (i : Fin n) : D s (query i) = score (s i) 7 := by
  have h : ∀ a, score a 0 = 1 := by decide
  unfold D query
  rw [Finset.prod_eq_single i]
  · rw [Function.update_self]
  · intro j _ ne
    rw [Function.update_of_ne ne]
    exact h _
  · simp

theorem signature (s u : State n) (eq : ∀ y, D s y = D u y) : s = u := by
  have h : ∀ a b, score a 7 = score b 7 → a = b := by decide
  funext i
  have e := eq (query i)
  rw [readSite,readSite] at e
  exact h _ _ e

theorem complete (c : ℕ) (F G : Law n) (s u : State n) :
    (∀ y w, mass c F s y w = mass c G u y w) ↔ s = u ∧ F s = G u := by
  constructor
  · intro h
    have eq : s = u := by
      apply signature
      intro y
      simpa only [law,refTag,mul_one,add_right_inj] using h y (blank n)
    subst u
    refine ⟨rfl,?_⟩
    funext y
    apply signature
    intro w
    have e := h y w
    rw [law,law] at e
    exact mul_left_cancel₀ (nonzero s y) (add_left_cancel e)
  · rintro ⟨rfl,e⟩ y w
    rw [law,law,e]

theorem wash (s : State n) (y : Output n) (i : Fin n) :
    ∑ j, D s (Function.update y i j) = 0 := by
  let S := Finset.univ.erase i
  have each (j) : D s (Function.update y i j) =
      (∏ k ∈ S, score (s k) (y k)) * score (s i) j := by
    unfold D
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),Function.update_self]
    congr 1
    exact Finset.prod_congr rfl (fun k hk => by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1])
  have z : ∀ a, ∑ j, score a j = 0 := by decide
  simp only [each,← Finset.mul_sum,z,mul_zero]

theorem dropSecond (c : ℕ) (F : Law n) (s : State n) (y w : Output n) (i : Fin n) :
    ∑ j, mass c F s y (Function.update w i j) =
    ∑ j, background c y (Function.update w i j) := by
  simp only [law,Finset.sum_add_distrib,← Finset.mul_sum,wash,mul_zero,add_zero]

theorem dropFirst (c : ℕ) (f : State n → State n) (s : State n)
    (y w : Output n) (i : Fin n) :
    ∑ j, mass c (fun v _ => f v) s (Function.update y i j) w =
    ∑ j, background c (Function.update y i j) w := by
  simp only [law,Finset.sum_add_distrib,← Finset.sum_mul,wash,zero_mul,add_zero]

/-- The same two full-state laws as in Temporal. Missing any single
public tag makes their marginal counts equal in both rounds. -/
theorem invisible (c : ℕ) (s : State n) (y w : Output n) (i : Fin n) :
    (∑ j, mass c retain s (Function.update y i j) w) =
      (∑ j, mass c erase s (Function.update y i j) w) ∧
    (∑ j, mass c retain s y (Function.update w i j)) =
      (∑ j, mass c erase s y (Function.update w i j)) := by
  constructor
  · exact (dropFirst c id s y w i).trans (dropFirst c (fun _ _ => 0) s y w i).symm
  · rw [dropSecond,dropSecond]

theorem visible (c : ℕ) (s : State n) (i : Fin n) (h : s i ≠ 0) :
    mass c retain s (blank n) (query i) ≠ mass c erase s (blank n) (query i) := by
  have ne : ∀ a, a ≠ 0 → score a 7 ≠ score 0 7 := by decide
  rw [law,law,refTag,one_mul,one_mul,readSite,readSite]
  exact fun e => ne (s i) h (add_left_cancel e)

end
end DeepThought.HighOrder
