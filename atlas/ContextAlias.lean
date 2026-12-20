import FullCurvature
noncomputable section
namespace DeepThought.ContextAlias
open CurvatureTable NormalBudget FullCurvature
variable {n d : ℕ} {γ r : ℝ} {I : Type}

def lost (x y : Word n) (i : Fin n) : ℝ := if x i = false ∧ y i = true then 1 else 0
def edits (f : Word n → Word n) := ∑ x, ∑ i, lost x (f x) i

open scoped Classical in
def unionWord (key : Word n → I) (x : Word n) (i : Fin n) :=
  decide (∃ y, key y = key x ∧ y i = true)

def shared (key : Word n → I) (v : Word n → Vec d) :=
  ∀ x y, key x = key y → v x = v y

theorem constant (key : Word n → I) {x y : Word n} (e : key x = key y) :
    unionWord key x = unionWord key y := by
  classical
  funext i
  simp [unionWord,e]

theorem covers (key : Word n → I) (x : Word n) (i : Fin n) (p : x i = true) :
    unionWord key x i = true := by
  classical
  exact decide_eq_true (show ∃ y, key y = key x ∧ y i = true from ⟨x,rfl,p⟩)

theorem forcedMixed (key : Word n → I) (u : Fin n → Vec d) (v : Word n → Vec d)
    (h : Fin n → Word n → Vec d) (ok : robust γ u v h) (same : shared key v) :
    2*γ*edits (unionWord key) ≤ mixed h := by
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
      simp only [t,ite_true,gauss,same y x eq] at b
      linarith [normNN (h i y)]
  · rw [mul_zero]; exact normNN _

def correction (γ : ℝ) (f : Word n → Word n) (i : Fin n) (x : Word n) :=
  axis i (if x i = false ∧ f x i = true then √(2*γ) else 0)

theorem charge (pos : 0 < γ) (f : Word n → Word n) (i : Fin n) (x : Word n) :
    dot (correction γ f i x) (correction γ f i x) = 2*γ*lost x (f x) i := by
  unfold correction lost
  rw [project]
  split
  · simp only [axis,ite_true,mul_one,Real.mul_self_sqrt (by positivity : 0 ≤ 2*γ)]
  · simp

theorem build (pos : 0 < γ) (hr : 0 < r) (eq : r^2 = 2^n) (f : Word n → Word n)
    (incl : ∀ x i, x i = true → f x i = true) :
    ∃ (u : Fin n → Vec n) (v : Word n → Vec n) (h : Fin n → Word n → Vec n),
      robust γ u v h ∧ shared f v ∧ mixed h = 2*γ*edits f ∧
      full u v h = 2*γ*n*r + 4*γ*edits f := by
  let t := √(γ*r)
  have sq : t^2 = γ*r := Real.sq_sqrt (by positivity)
  let a := fun i : Fin n => axis i t
  let b := fun (x : Word n) i => sign i (f x) * (t/r)
  let c := correction γ f
  have aa (i : Fin n) : dot (a i) (a i) = γ*r := by
    rw [show a i = axis i t by rfl,project]
    simpa [axis,pow_two] using sq
  have bb (x : Word n) : dot (b x) (b x) = n*(γ/r) := by
    have m (i : Fin n) : b x i * b x i = γ/r := by
      unfold b sign
      split <;> field_simp <;> nlinarith
    simp [dot,m]
  have cc : mixed c = 2*γ*edits f := by
    simp only [mixed,cost,c,charge pos,edits,Finset.mul_sum]
  refine ⟨a,b,c,?_,?_,cc,?_⟩
  · intro i x
    have k : dot (a i) (b x) = sign i (f x) * γ := by
      rw [show a i = axis i t by rfl,project]
      unfold b
      field_simp
      rw [sq]
      ring
    simp only [gauss,k,c,charge pos]
    cases e : x i
    · cases j : f x i <;> simp [sign,e,j,lost]; linarith
    · simp [sign,e,incl x i e,lost]
  · intro x y p; funext i; simp [b,p]
  · rw [full,cc]
    simp only [size,aa,bb,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fin]
    have card : (Fintype.card (Word n) : ℝ) = 2^n := by simp [Word]
    rw [card,← eq]
    field_simp
    ring

theorem sharp (key : Word n → I) (pos : 0 < γ) (hr : 0 < r) (eq : r^2 = 2^n) :
    ∃ (u : Fin n → Vec n) (v : Word n → Vec n) (h : Fin n → Word n → Vec n),
      robust γ u v h ∧ shared key v ∧ mixed h = 2*γ*edits (unionWord key) ∧
      full u v h = 2*γ*n*r + 4*γ*edits (unionWord key) := by
  obtain ⟨a,b,c,ok,s,m,k⟩ := build pos hr eq (unionWord key) (covers key)
  exact ⟨a,b,c,ok,fun x y e => s x y (constant key e),m,k⟩

theorem count [Fintype I] (key : Word n → I) :
    (2:ℝ)^n - Fintype.card I ≤ edits (unionWord key) := by
  classical
  let f := unionWord key
  let fixed := Finset.univ.filter (fun x => x = f x)
  have le : fixed.card ≤ Fintype.card I := by
    rw [← Finset.card_univ]
    apply Finset.card_le_card_of_injOn key (fun _ _ => Finset.mem_univ _)
    intro x hx y hy e
    exact (Finset.mem_filter.mp hx).2.trans ((constant key e).trans (Finset.mem_filter.mp hy).2.symm)
  have per (x : Word n) : 1 - (if x = f x then (1:ℝ) else 0) ≤ ∑ i, lost x (f x) i := by
    have nn (i) : 0 ≤ lost x (f x) i := by unfold lost; split <;> norm_num
    split
    · rw [sub_self]; exact Finset.sum_nonneg (fun i _ => nn i)
    · next e =>
        obtain ⟨i,k⟩ := Function.ne_iff.mp e
        have a : x i = false := by
          by_contra! t
          have b : x i = true := by simpa using t
          exact k (b.trans (covers key x i b).symm)
        have b : f x i = true := by
          cases z : f x i
          · exact (k (a.trans z.symm)).elim
          · rfl
        have c : lost x (f x) i = 1 := by simp [lost,a,b]
        rw [sub_zero,← c]
        exact Finset.single_le_sum (fun j _ => nn j) (Finset.mem_univ i)
  have k := Finset.sum_le_sum (s := Finset.univ) (fun x _ => per x)
  rw [Finset.sum_sub_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one] at k
  have card : (Fintype.card (Word n) : ℝ) = 2^n := by simp [Word]
  rw [card] at k
  exact le_trans (sub_le_sub_left (by exact_mod_cast le) _) k

def merge (n : ℕ) (x : Word n) : Word n :=
  if x = (fun _ => false) then (fun _ => true) else x

theorem mergeCost (n : ℕ) : edits (merge n) = n := by
  unfold edits
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp [merge,lost]
  · intro x _ e
    apply Finset.sum_eq_zero
    intro i _
    cases a : x i <;> simp [lost,merge,e,a]
  · simp

theorem antipodes (pos : 0 < γ) (hr : 0 < r) (eq : r^2 = 2^n) :
    ∃ (u : Fin n → Vec n) (v : Word n → Vec n) (h : Fin n → Word n → Vec n),
      robust γ u v h ∧ v (fun _ => false) = v (fun _ => true) ∧
      full u v h = 2*γ*n*r + 4*γ*n := by
  have incl (x : Word n) (i : Fin n) (k : x i = true) : merge n x i = true := by
    unfold merge; split <;> simp [k]
  obtain ⟨a,b,c,ok,s,_,k⟩ := build pos hr eq (merge n) incl
  rw [mergeCost] at k
  refine ⟨a,b,c,ok,s _ _ ?_,k⟩
  unfold merge
  simp

theorem excess (_pos : 0 < γ) (hr : 1 < r) (eq : r^2 = 2^n)
    (key : Word n → I) (u : Fin n → Vec d) (v : Word n → Vec d)
    (h : Fin n → Word n → Vec d) (ok : robust γ u v h) (same : shared key v) :
    4*γ*(1-1/r)*edits (unionWord key) ≤ full u v h - 2*γ*n*r := by
  have rp : 0 < r := by linarith
  have p : 0 < 1-1/r := sub_pos.mpr ((div_lt_iff₀ rp).mpr (by linarith))
  have k := mul_le_mul_of_nonneg_left (forcedMixed key u v h ok same)
    (show 0 ≤ 2*(1-1/r) by positivity)
  linarith [bound ok r rp eq]

theorem manyDistinct [Fintype I] (pos : 0 < γ) (hr : 1 < r) (eq : r^2 = 2^n)
    (key : Word n → I) (u : Fin n → Vec d) (v : Word n → Vec d)
    (h : Fin n → Word n → Vec d) (ok : robust γ u v h) (same : shared key v) :
    (2:ℝ)^n - (full u v h - 2*γ*n*r)/(4*γ*(1-1/r)) ≤ Fintype.card I := by
  have rp : 0 < r := by linarith
  have p : 0 < 1-1/r := sub_pos.mpr ((div_lt_iff₀ rp).mpr (by linarith))
  have k := (le_div_iff₀ (by positivity : 0 < 4*γ*(1-1/r))).mpr
    (show edits (unionWord key) * (4*γ*(1-1/r)) ≤ full u v h - 2*γ*n*r by
      rw [mul_comm]; exact excess pos hr eq key u v h ok same)
  linarith [count key]

end DeepThought.ContextAlias
