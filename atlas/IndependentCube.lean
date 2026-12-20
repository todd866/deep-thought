import CapRigidity
noncomputable section
namespace DeepThought.IndependentCube
open CurvatureTable NormalBudget CapRigidity
variable {n d : ℕ} {γ : ℝ} {u : Fin n → Vec d} {v : Word n → Vec d}
  {h : Fin n → Word n → Vec d}

def Free (u : Fin n → Vec d) (S : Finset (Fin n)) :=
  ∀ w : Fin n → ℝ, ∃ z, Relation u z ∧ ∀ i ∈ S, z i = w i

theorem grow (u : Fin n → Vec d) (S : Finset (Fin n)) (f : Free u S)
    (small : S.card < n-d) : ∃ i ∉ S, Free u (insert i S) := by
  obtain ⟨c,out,⟨i,nz⟩,ann,_⟩ := kernel u Sᶜ (by rw [Finset.card_compl,Fintype.card_fin]; omega)
  have off (j) (hj : j ∈ S) : c j = 0 := out j (by simpa using hj)
  refine ⟨i,fun e => nz (off i e),?_⟩
  intro w
  obtain ⟨z,rel,eq⟩ := f w
  let t := (w i-z i)/c i
  refine ⟨fun k => z k + t*c k,?_,?_⟩
  · intro y
    simp only [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,rel y,ann y,
      mul_zero,add_zero]
  · intro k hk
    rcases Finset.mem_insert.mp hk with e|e
    · subst k
      have a : t*c i = w i-z i := div_mul_cancel₀ _ nz
      exact (show z i + t*c i = w i by linarith)
    · simp [off k e,eq k e]

theorem coordinates (u : Fin n → Vec d) (k : ℕ) (le : k ≤ n-d) :
    ∃ S : Finset (Fin n), S.card = k ∧ Free u S := by
  induction k with
  | zero =>
    refine ⟨∅,rfl,?_⟩
    intro w
    exact ⟨fun _ => 0,by simp [Relation],by simp⟩
  | succ k ih =>
    obtain ⟨S,sz,f⟩ := ih (by omega)
    obtain ⟨i,hi,more⟩ := grow u S f (by omega)
    exact ⟨insert i S,by rw [Finset.card_insert_of_notMem hi,sz],more⟩

def dependent (u : Fin n → Vec d) (i : Fin n) := ∃ z, Relation u z ∧ z i ≠ 0

theorem pattern {S : Finset (Fin n)} (f : Free u S) (w : ↥S → Bool) :
    ∃ z, Relation u z ∧ (∀ i, dependent u i → z i ≠ 0) ∧
      ∀ i : ↥S, (0 < z i.val ↔ w i = true) := by
  classical
  let A := Finset.univ.filter (dependent u)
  obtain ⟨y,hy,wideY⟩ := combine (u:=u) A (fun i hi => (Finset.mem_filter.mp hi).2)
  let b := fun i => if e : i ∈ S then (if w ⟨i,e⟩ then (1:ℝ) else -1) else 0
  obtain ⟨z,hz,eq⟩ := f b
  let M := ∑ i, |y i|
  let bad := Finset.univ.image (fun i => -y i / z i)
  obtain ⟨t,ht,miss⟩ := (Set.Ioo_infinite (show M < M+1 by linarith)).exists_notMem_finset bad
  refine ⟨fun i => y i + t*z i,?_,?_,?_⟩
  · intro a
    simp only [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,hy a,hz a,
      mul_zero,add_zero]
  · intro i hi e
    change y i + t*z i = 0 at e
    by_cases p : z i = 0
    · rw [p,mul_zero,add_zero] at e
      exact wideY i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩) e
    · exact miss (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,(div_eq_iff p).mpr (by linarith)⟩)
  · intro i
    have l : |y i.val| ≤ M := Finset.single_le_sum (f:=fun j => |y j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ _)
    have p := abs_lt.mp (l.trans_lt ht.1)
    have e : z i.val = if w i then 1 else -1 := by
      rw [eq _ i.property]
      simp [b,i.property]
    cases g : w i <;> simp [e,g] <;> linarith

theorem covered {S : Finset (Fin n)} (f : Free u S) (i : Fin n) (hi : i ∈ S) :
    dependent u i := by
  obtain ⟨z,ann,eq⟩ := f (fun _ => 1)
  exact ⟨z,ann,by rw [eq i hi]; norm_num⟩

def Realizes (S : Finset (Fin n)) (F : (↥S → Bool) → Word n) :=
  ∀ w (i : ↥S), F w i.val = w i

theorem distinct {S : Finset (Fin n)} {F : (↥S → Bool) → Word n} (read : Realizes S F) :
    Function.Injective F := by
  intro w z e
  funext i
  rw [← read w i,← read z i,e]

theorem size {S : Finset (Fin n)} {F : (↥S → Bool) → Word n} (read : Realizes S F) :
    Fintype.card (Set.range F) = 2^S.card := by
  rw [← Fintype.card_congr (Equiv.ofInjective F (distinct read))]
  simp

theorem fixed (u : Fin n → Vec d) :
    ∃ (S : Finset (Fin n)) (F : (↥S → Bool) → Word n), S.card = n-d ∧ Realizes S F ∧
      Fintype.card (Set.range F) = 2^(n-d) ∧
      (∀ i ∈ S, dependent u i) ∧
      ∀ {γ : ℝ} {v : Word n → Vec d} {h : Fin n → Word n → Vec d},
        0 < γ → robust γ u v h → Cap (2*γ) h → ∀ w i, dependent u i →
          dot (u i) (v (F w)) = γ ∧
          dot (h i (F w)) (h i (F w)) = if F w i then 0 else 2*γ := by
  obtain ⟨S,sz,f⟩ := coordinates u (n-d) le_rfl
  choose z rel nz signs using pattern f
  let F := fun (w : ↥S → Bool) (i : Fin n) => decide (0 < z w i)
  have read : Realizes S F := by
    intro w i
    simp [F,signs w i]
  refine ⟨S,F,sz,read,by rw [size read,sz],covered f,?_⟩
  intro γ v h pg ok cap w i hi
  exact tied pg ok cap (rel w) (F w) (by simp [F]) i (nz w i hi)

theorem hidden (pg : 0 < γ) (ok : robust γ u v h) (cap : Cap (2*γ) h) :
    ∃ (S : Finset (Fin n)) (F : (↥S → Bool) → Word n), S.card = n-d ∧ Realizes S F ∧
      Fintype.card (Set.range F) = 2^(n-d) ∧ ∀ w (i : ↥S),
        dot (u i.val) (v (F w)) = γ ∧
        dot (h i.val (F w)) (h i.val (F w)) = if w i then 0 else 2*γ := by
  obtain ⟨S,F,sz,read,num,sub,info⟩ := fixed u
  refine ⟨S,F,sz,read,num,?_⟩
  intro w i
  have e := info pg ok cap w i.val (sub _ i.property)
  rw [read w i] at e
  exact e

theorem sharedState (pg : 0 < γ) (ok : robust γ u v h) (cap : Cap (2*γ) h)
    (all : ∀ i, dependent u i)
    (separate : ∀ y z : Vec d, (∀ i, dot (u i) y = dot (u i) z) → y = z) :
    ∃ (S : Finset (Fin n)) (F : (↥S → Bool) → Word n), S.card = n-d ∧ Realizes S F ∧
      Fintype.card (Set.range F) = 2^(n-d) ∧ ∀ w z, v (F w) = v (F z) := by
  obtain ⟨S,F,sz,read,num,_,info⟩ := fixed u
  refine ⟨S,F,sz,read,num,?_⟩
  intro w z
  exact separate _ _ fun i => (info pg ok cap w i (all i)).1.trans
    (info pg ok cap z i (all i)).1.symm

/-- An all-yes assignment on S must have scores at most γ there if each
coordinate can also answer no without changing that direct score. -/
theorem ceiling (ok : robust γ u v h) (cap : Cap (2*γ) h)
    {S : Finset (Fin n)} {F : (↥S → Bool) → Word n} (read : Realizes S F)
    (same : ∀ w z (i : ↥S), dot (u i.val) (v (F w)) = dot (u i.val) (v (F z))) :
    ∃ x, ∀ i ∈ S, x i = true ∧ dot (u i) (v x) ≤ γ := by
  refine ⟨F (fun _ => true),?_⟩
  intro i hi
  let j : ↥S := ⟨i,hi⟩
  refine ⟨read (fun _ => true) j,?_⟩
  have a := low ok cap i (F (fun _ => false)) (read (fun _ => false) j)
  have b := same (fun _ => true) (fun _ => false) j
  change dot (u i) _ = dot (u i) _ at b
  linarith

theorem sharp (m r : ℕ) (hr : 0 < r) (pg : 0 < γ) :
    ∃ (a : Fin (m+r) → Vec (m+1)) (b : Word (m+r) → Vec (m+1))
      (g : Fin (m+r) → Word (m+r) → Vec (m+1)),
      robust γ a b g ∧ Cap (2*γ) g ∧
      ∀ (S : Finset (Fin (m+r))) (F : (↥S → Bool) → Word (m+r)), Realizes S F →
        (∀ w z (i : ↥S), dot (a i.val) (b (F w)) = dot (a i.val) (b (F z))) →
        S.card ≤ r-1 := by
  classical
  let A := Finset.univ.image (Fin.natAdd m : Fin r → Fin (m+r))
  have card : A.card = r := by
    have inj : Function.Injective (Fin.natAdd m : Fin r → Fin (m+r)) := by
      intro i j e
      have p := congrArg Fin.val e
      simp at p
      exact Fin.ext p
    simp [A,Finset.card_image_of_injective _ inj]
  let a : Fin (m+r) → Vec (m+1) := Fin.append (fun i : Fin m => axis i.succ 1)
    (fun _ : Fin r => axis 0 1)
  let b : Word (m+r) → Vec (m+1) := fun x =>
    Fin.cons (if ∀ i ∈ A, x i = true then 2*γ else γ)
      (fun i : Fin m => if x (Fin.castAdd r i) then 2*γ else -γ)
  let q := √(2*γ)
  have sq : q*q = 2*γ := Real.mul_self_sqrt (by positivity)
  let g := fun (i : Fin (m+r)) (x : Word (m+r)) =>
    axis (0 : Fin (m+1)) (if x i then 0 else q)
  have price (i x) : dot (g i x) (g i x) = if x i then 0 else 2*γ := by
    unfold g
    rw [project]
    split <;> simp [axis,sq]
  have valid : robust γ a b g := by
    intro i x
    simp only [gauss,price]
    cases i using Fin.addCases
    · next k => cases e : x (Fin.castAdd r k) <;> simp [a,b,e,project] <;> linarith
    · next j =>
      have mem : Fin.natAdd m j ∈ A := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
      cases e : x (Fin.natAdd m j)
      · have no : ¬ ∀ i ∈ A, x i = true := fun h => by simpa [e] using h _ mem
        simp [a,b,project,no]; linarith
      · simp [a,b,project]; split <;> linarith
  have cap : Cap (2*γ) g := by
    intro i x
    rw [price]
    split <;> linarith
  refine ⟨a,b,g,valid,cap,?_⟩
  intro S F read same
  obtain ⟨x,hx⟩ := ceiling valid cap read same
  have sub : S ⊆ A := by
    intro i hi
    obtain ⟨yes,lim⟩ := hx i hi
    cases i using Fin.addCases
    · simp [a,b,project,yes] at lim
      linarith
    · next j => exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have ne : S ≠ A := by
    intro eq
    subst S
    have all : ∀ i ∈ A, x i = true := fun i hi => (hx i hi).1
    let j : Fin r := ⟨0,hr⟩
    have p := (hx (Fin.natAdd m j) (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)).2
    simp [a,b,project] at p
    rw [ite_eq_left all] at p
    linarith
  have l := Finset.card_lt_card (show S ⊂ A from ⟨sub,fun rev => ne (Finset.Subset.antisymm sub rev)⟩)
  omega

end DeepThought.IndependentCube
