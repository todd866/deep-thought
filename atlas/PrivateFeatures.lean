import CorrectionFeatures
import IndependentCube
noncomputable section
namespace DeepThought.PrivateFeatures
open CurvatureTable NormalBudget CapRigidity IndependentCube
variable {n d r : ℕ} {γ : ℝ} {u : Fin n → Vec d} {v : Word n → Vec d}
  {h : Fin n → Word n → Vec d} {S : Finset (Fin n)}
  {a : Fin n → Vec r} {b : Word n → Vec r}

structure Decomposition (h : Fin n → Word n → Vec d)
    (a : Fin n → Vec r) (b : Word n → Vec r) : Prop where
  row : ∀ i k, 0 ≤ a i k
  state : ∀ w k, 0 ≤ b w k
  cost : ∀ i w, dot (h i w) (h i w) = dot (a i) (b w)

theorem single (f : Free u S) (pg : 0 < γ) (ok : robust γ u v h) (cap : Cap (2*γ) h)
    (i : ↥S) :
    ∃ x, 0 < dot (h i.val x) (h i.val x) ∧
      ∀ j : ↥S, j ≠ i → dot (h j.val x) (h j.val x) = 0 := by
  obtain ⟨z,ann,eq⟩ := f (fun k => if k = i.val then -1 else 1)
  let x : Word n := fun k => decide (0 < z k)
  have info (k) (hk : k ∈ S) := tied pg ok cap ann x (by simp [x]) k
    (by rw [eq k hk]; split <;> norm_num)
  refine ⟨x,?_,?_⟩
  · rw [(info _ i.property).2]
    norm_num [x,eq _ i.property]; linarith
  · intro j ne
    rw [(info _ j.property).2]
    simp [x,eq _ j.property,show j.val ≠ i.val from fun e => ne (Subtype.ext e)]

theorem outside (f : Free u S) (nonempty : S.Nonempty) (pg : 0 < γ)
    (ok : robust γ u v h) (cap : Cap (2*γ) h) :
    ∃ x k, 0 < dot (h k x) (h k x) ∧ ∀ j : ↥S, dot (h j.val x) (h j.val x) = 0 := by
  obtain ⟨z,ann,eq⟩ := f (fun _ => 1)
  obtain ⟨i,hi⟩ := nonempty
  have neg : ∃ k, z k < 0 := by
    by_contra! nn
    have a := Finset.sum_pos' (s:=Finset.univ) (fun j _ => nn j)
      ⟨i,Finset.mem_univ _,by rw [eq i hi]; norm_num⟩
    exact a.ne' (balanced pg ok cap z ann)
  obtain ⟨k,hk⟩ := neg
  let x : Word n := fun j => decide (0 < z j)
  have info := tied pg ok cap ann x (by simp [x])
  refine ⟨x,k,?_,?_⟩
  · rw [(info k hk.ne).2]
    simp [x,not_lt_of_ge hk.le,pg]
  · intro j
    rw [(info j.val (by rw [eq _ j.property]; norm_num)).2]
    simp [x,eq _ j.property]

theorem isolate (de : Decomposition h a b) {x : Word n} {i : Fin n}
    (p : 0 < dot (h i x) (h i x)) :
    ∃ k, 0 < a i k ∧ ∀ j, dot (h j x) (h j x) = 0 → a j k = 0 := by
  rw [de.cost] at p
  have hit : ∃ k, 0 < a i k * b x k := by
    by_contra! bad
    exact p.not_ge (Finset.sum_nonpos fun k _ => bad k)
  obtain ⟨k,pk⟩ := hit
  have pb := pos_of_mul_pos_right pk (de.row i k)
  refine ⟨k,pos_of_mul_pos_left pk (de.state x k),?_⟩
  intro j zero
  rw [de.cost] at zero
  have le : a j k * b x k ≤ dot (a j) (b x) := Finset.single_le_sum
    (f:=fun l => a j l * b x l) (fun l _ => mul_nonneg (de.row j l) (de.state x l))
    (Finset.mem_univ k)
  exact le_antisymm (le_of_mul_le_mul_right (by rw [zero_mul]; exact le.trans_eq zero) pb)
    (de.row j k)

def Layout (S : Finset (Fin n)) (a : Fin n → Vec r) (p : Option ↥S → Fin r) :=
  Function.Injective p ∧ (∀ i : ↥S, 0 < a i.val (p (some i))) ∧
    ∀ (i : ↥S) j, j ≠ some i → a i.val (p j) = 0

theorem slots (f : Free u S) (nonempty : S.Nonempty) (pg : 0 < γ)
    (ok : robust γ u v h) (cap : Cap (2*γ) h) (de : Decomposition h a b) :
    ∃ p, Layout S a p := by
  have own (i : ↥S) : ∃ k, 0 < a i.val k ∧ ∀ j : ↥S, j ≠ i → a j.val k = 0 := by
    obtain ⟨x,hit,zero⟩ := single f pg ok cap i
    obtain ⟨k,p,z⟩ := isolate de hit
    exact ⟨k,p,fun j ne => z _ (zero j ne)⟩
  choose k pos rest using own
  obtain ⟨x,j,hit,zero⟩ := outside f nonempty pg ok cap
  obtain ⟨l,_,z⟩ := isolate de hit
  let p : Option ↥S → Fin r := fun o => o.elim l k
  have unique (i : ↥S) (o : Option ↥S) (ne : o ≠ some i) : a i.val (p o) = 0 := by
    cases o with
    | none => exact z _ (zero i)
    | some t => exact rest t i (by intro e; subst t; contradiction)
  refine ⟨p,?_,pos,unique⟩
  intro i j e
  by_contra ne
  cases i with
  | some i =>
    have t := unique i j (Ne.symm ne)
    rw [← e] at t
    exact (pos i).ne' t
  | none =>
    cases j with
    | none => contradiction
    | some j =>
      have t := unique j none ne
      rw [e] at t
      exact (pos j).ne' t

theorem rigid {p : Option ↥S → Fin r} (lay : Layout S a p) (size : r = S.card+1)
    (de : Decomposition h a b) (i : ↥S) (x : Word n) :
    dot (h i.val x) (h i.val x) = a i.val (p (some i)) * b x (p (some i)) := by
  have onto := ((Fintype.bijective_iff_injective_and_card p).mpr
    ⟨lay.1,by simp [size]⟩).2
  rw [de.cost]
  unfold dot
  apply Finset.sum_eq_single (p (some i))
  · intro j _ ne
    obtain ⟨k,rfl⟩ := onto j
    rw [lay.2.2 i k (by intro e; subst k; contradiction),zero_mul]
  · simp

theorem privateChannels (pg : 0 < γ) (ok : robust γ u v h) (cap : Cap (2*γ) h)
    (hd : d < n) (de : Decomposition h a b) :
    ∃ (S : Finset (Fin n)) (p : Option ↥S → Fin r), S.card = n-d ∧ Layout S a p ∧
      (r = n-d+1 → ∀ (i : ↥S) (x : Word n),
        dot (h i.val x) (h i.val x) = a i.val (p (some i)) * b x (p (some i))) := by
  obtain ⟨S,sz,f⟩ := coordinates u (n-d) le_rfl
  obtain ⟨p,lay⟩ := slots f (Finset.card_pos.mp (by omega)) pg ok cap de
  exact ⟨S,p,sz,lay,fun size => rigid lay (by omega) de⟩

theorem switches (pg : 0 < γ) (ok : robust γ u v h) (cap : Cap (2*γ) h)
    (hd : d < n) (de : Decomposition h a b) (size : r = n-d+1) :
    ∃ (S : Finset (Fin n)) (p : Option ↥S → Fin r) (F : (↥S → Bool) → Word n),
      S.card = n-d ∧ Layout S a p ∧ Realizes S F ∧
      ∀ w (i : ↥S), dot (u i.val) (v (F w)) = γ ∧
        b (F w) (p (some i)) = if w i then 0 else 2*γ / a i.val (p (some i)) := by
  obtain ⟨S,sz,f⟩ := coordinates u (n-d) le_rfl
  obtain ⟨p,lay⟩ := slots f (Finset.card_pos.mp (by omega)) pg ok cap de
  choose z rel nz signs using pattern f
  let F := fun (w : ↥S → Bool) (i : Fin n) => decide (0 < z w i)
  have read : Realizes S F := by intro w i; simp [F,signs w i]
  refine ⟨S,p,F,sz,lay,read,?_⟩
  intro w i
  obtain ⟨score,val⟩ := tied pg ok cap (rel w) (F w) (by simp [F]) i.val
    (nz w _ (covered f _ i.property))
  rw [rigid lay (by omega) de i,read w i] at val
  refine ⟨score,?_⟩
  have ne := (lay.2.1 i).ne'
  by_cases e : w i = true <;> simp only [e,ite_true] at val ⊢
  · exact (mul_eq_zero.mp val).resolve_left ne
  · exact (eq_div_iff ne).mpr (by rw [mul_comm]; exact val)

theorem attainable (pg : 0 < γ) (pd : 0 < d) (hd : d < n) :
    ∃ (u : Fin n → Vec d) (v : Word n → Vec d) (h : Fin n → Word n → Vec d)
      (a : Fin n → Vec (n-d+1)) (b : Word n → Vec (n-d+1)),
      robust γ u v h ∧ Cap (2*γ) h ∧ Decomposition h a b := by
  cases d with
  | zero => omega
  | succ m =>
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ n by omega)
    rw [show m+r-(m+1)+1 = r by omega]
    obtain ⟨u,v,h,ok,cap,a,b,nn,nb,eq⟩ := CorrectionFeatures.positiveConstruction m r pg
    exact ⟨u,v,h,a,b,ok,cap,nn,nb,eq⟩

end DeepThought.PrivateFeatures
