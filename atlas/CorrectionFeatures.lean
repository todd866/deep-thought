import NormalBudget
noncomputable section
namespace DeepThought.CorrectionFeatures
open CurvatureTable NormalBudget
variable {n d r : ℕ} {γ : ℝ} {u : Fin n → Vec d} {v : Word n → Vec d}
  {h : Fin n → Word n → Vec d}

/-- Linear features of the squared corrections. The factors themselves may have either sign. -/
def features (h : Fin n → Word n → Vec d) (r : ℕ) :=
  ∃ (a : Fin n → Vec r) (b : Word n → Vec r),
    ∀ i x, dot (h i x) (h i x) = dot (a i) (b x)

theorem halfspace (ok : ∀ i x, hasSign (x i) (dot (u i) (v x)))
    (p : Vec d) (nn : ∀ x, 0 ≤ dot p (v x)) (nz : ∃ x, 0 < dot p (v x)) :
    n+1 ≤ d := by
  by_contra! small
  let q : Fin (n+1) → Vec d := Fin.cons p u
  obtain ⟨c,_,⟨j,hj⟩,ann,_⟩ := kernel q Finset.univ (by simpa using small)
  have orient : ∃ z : Fin (n+1) → ℝ, 0 ≤ z 0 ∧ z j ≠ 0 ∧
      ∀ y, ∑ i, z i * dot (q i) y = 0 := by
    rcases le_total 0 (c 0) with l|l
    · exact ⟨c,l,hj,ann⟩
    · exact ⟨fun i => -c i,neg_nonneg.mpr l,neg_ne_zero.mpr hj,
        fun y => by simp only [neg_mul,Finset.sum_neg_distrib,ann,neg_zero]⟩
  obtain ⟨z,hz,ne,zero⟩ := orient
  let w : Word n := fun i => decide (0 < z i.succ)
  have positive (i : Fin n) (e : z i.succ ≠ 0) :
      0 < z i.succ * dot (u i) (v w) := by
    have a := ok i w
    rcases lt_or_gt_of_ne e with l|l
    · simp [hasSign,w,not_lt_of_ge l.le] at a
      exact mul_pos_of_neg_of_neg l a
    · simp [hasSign,w,l] at a
      exact mul_pos l a
  have nonneg (i : Fin n) : 0 ≤ z i.succ * dot (u i) (v w) := by
    by_cases h : z i.succ = 0
    · simp [h]
    · exact (positive i h).le
  have eq (x) := zero (v x)
  simp only [Fin.sum_univ_succ,q,Fin.cons_zero,Fin.cons_succ] at eq
  have all (i : Fin n) : z i.succ = 0 := by
    by_contra e
    have a := Finset.sum_pos' (s:=Finset.univ) (fun k _ => nonneg k)
      ⟨i,Finset.mem_univ _,positive i e⟩
    exact (add_pos_of_nonneg_of_pos (mul_nonneg hz (nn w)) a).ne' (eq w)
  obtain ⟨x,hx⟩ := nz
  have a := eq x
  simp only [all,zero_mul,Finset.sum_const_zero,add_zero] at a
  have z0 := (mul_eq_zero.mp a).resolve_right hx.ne'
  apply ne
  cases j using Fin.cases
  · exact z0
  · exact all _

theorem approximate (ok : robust γ u v h) (hd : d < n)
    (a : Fin n → Vec r) (b : Word n → Vec r)
    (nn : ∀ i x, 0 ≤ dot (a i) (b x))
    (close : ∀ i x, |dot (h i x) (h i x) - dot (a i) (b x)| < γ) :
    n+1 ≤ d+r := by
  have signs (i x) : hasSign (x i) (dot (u i) (v x) - dot (a i) (b x)) := by
    have k := ok i x
    obtain ⟨l,r⟩ := abs_lt.mp (close i x)
    cases e : x i <;> simp [hasSign,gauss,e] at k ⊢ <;> linarith
  have some : ∃ i x, 0 < dot (a i) (b x) := by
    by_contra! z
    apply hd.not_ge
    apply normalLower
    rw [rankCriterion]
    refine ⟨u,v,fun i x => ?_⟩
    simpa [lookup,le_antisymm (z i x) (nn i x)] using signs i x
  obtain ⟨j,y,hy⟩ := some
  let U := fun i => Fin.append (u i) (fun k => -a i k)
  let V := fun x => Fin.append (v x) (b x)
  let p := Fin.append (fun _ : Fin d => (0:ℝ)) (a j)
  have readout (i x) : dot (U i) (V x) = dot (u i) (v x) - dot (a i) (b x) := by
    unfold dot U V
    rw [Fin.sum_univ_add]
    simp [neg_mul,sub_eq_add_neg]
  have cost (x) : dot p (V x) = dot (a j) (b x) := by
    unfold dot p V
    rw [Fin.sum_univ_add]
    simp
  exact halfspace (u:=U) (v:=V) (fun i x => by rw [readout]; exact signs i x)
    p (fun x => by rw [cost]; exact nn j x) ⟨y,by rw [cost]; exact hy⟩

theorem necessary (pos : 0 < γ) (ok : robust γ u v h) (hd : d < n)
    (f : features h r) : n+1 ≤ d+r := by
  obtain ⟨a,b,fac⟩ := f
  apply approximate ok hd a b
  · intro i x
    rw [← fac]
    exact normNN _
  · intro i x
    simpa [fac] using pos

theorem productBound (pos : 0 < γ) (ok : robust γ u v h) (hd : d < n)
    (a : Fin n → Vec d) (b : Word n → Vec d)
    (factor : ∀ i x k, h i x k = a i k * b x k) : n+1 ≤ d+d := by
  apply necessary pos ok hd
  refine ⟨fun i k => (a i k)^2,fun x k => (b x k)^2,?_⟩
  intro i x
  unfold dot
  apply Finset.sum_congr rfl
  intro k _
  rw [factor]
  ring

theorem positiveConstruction (m r : ℕ) (pos : 0 < γ) :
    ∃ (u : Fin (m+r) → Vec (m+1)) (v : Word (m+r) → Vec (m+1))
      (h : Fin (m+r) → Word (m+r) → Vec (m+1)),
      robust γ u v h ∧ (∀ i x, dot (h i x) (h i x) ≤ 2*γ) ∧
      ∃ (a : Fin (m+r) → Vec r) (b : Word (m+r) → Vec r),
        (∀ i k, 0 ≤ a i k) ∧ (∀ x k, 0 ≤ b x k) ∧
        ∀ i x, dot (h i x) (h i x) = dot (a i) (b x) := by
  let a : Fin (m+r) → Vec r := Fin.append (fun _ : Fin m => fun _ => 0)
    (fun j : Fin r => axis j 1)
  let b := fun x : Word (m+r) => fun j : Fin r =>
    if x (Fin.natAdd m j) then (0:ℝ) else 2*γ
  let p := fun i x => dot (a i) (b x)
  let u : Fin (m+r) → Vec (m+1) := Fin.append (fun i : Fin m => axis i.succ 1)
    (fun _ : Fin r => axis 0 1)
  let v : Word (m+r) → Vec (m+1) := fun x : Word (m+r) => Fin.cons γ (fun i : Fin m =>
    if x (Fin.castAdd r i) then γ else -γ)
  let h := fun i x => axis (0 : Fin (m+1)) (Real.sqrt (p i x))
  have left (i : Fin m) (x) : p (Fin.castAdd r i) x = 0 := by simp [p,a,dot]
  have right (j : Fin r) (x) : p (Fin.natAdd m j) x =
      if x (Fin.natAdd m j) then 0 else 2*γ := by simp [p,a,b,project]
  have price (i x) : dot (h i x) (h i x) = p i x := by
    have nn : 0 ≤ p i x := by
      cases i using Fin.addCases
      · rw [left]
      · rw [right]; split <;> positivity
    unfold h
    rw [project]
    simp [axis,Real.mul_self_sqrt nn]
  have cap (i x) : dot (h i x) (h i x) ≤ 2*γ := by
    rw [price]
    cases i using Fin.addCases
    · rw [left]; positivity
    · rw [right]; split <;> linarith
  have rows (i k) : 0 ≤ a i k := by
    cases i using Fin.addCases <;> simp [a,axis]
    split <;> norm_num
  have states (x k) : 0 ≤ b x k := by unfold b; split <;> positivity
  refine ⟨u,v,h,?_,cap,a,b,rows,states,price⟩
  intro i x
  simp only [gauss,price]
  cases i using Fin.addCases
  · next k => cases e : x (Fin.castAdd r k) <;> simp [e,left,u,v,project]
  · next k => cases e : x (Fin.natAdd m k) <;> simp [e,right,u,v,project]; linarith

theorem construct (m r : ℕ) (pos : 0 < γ) :
    ∃ (u : Fin (m+r) → Vec (m+1)) (v : Word (m+r) → Vec (m+1))
      (h : Fin (m+r) → Word (m+r) → Vec (m+1)),
      robust γ u v h ∧ features h r := by
  obtain ⟨u,v,h,ok,_,a,b,_,_,p⟩ := positiveConstruction m r pos
  exact ⟨u,v,h,ok,a,b,p⟩

def possible (n d : ℕ) (γ : ℝ) : Set ℕ :=
  {r | ∃ (u : Fin n → Vec d) (v : Word n → Vec d) (h : Fin n → Word n → Vec d),
    robust γ u v h ∧ features h r}

theorem exactTrade (pos : 0 < γ) (pd : 0 < d) (hd : d < n) :
    IsLeast (possible n d γ) (n-d+1) := by
  constructor
  · cases d with
    | zero => omega
    | succ m =>
      have z : m+(n-(m+1)+1) = n := by omega
      have a : n-(m+1)+1 ∈ possible (m+(n-(m+1)+1)) (m+1) γ :=
        construct m _ pos
      rwa [z] at a
  · rintro r ⟨a,b,g,ok,f⟩
    have l := necessary pos ok hd f
    omega

theorem thousand : IsLeast (possible 1000 1 1) 1000 :=
  exactTrade (by norm_num) (by decide) (by decide)

/-- At error exactly equal to the margin, a constant approximation suffices. -/
theorem boundary (n : ℕ) (pos : 0 < γ) :
    ∃ (u : Fin n → Vec 1) (v : Word n → Vec 1) (h : Fin n → Word n → Vec 1)
      (a : Fin n → Vec 1) (b : Word n → Vec 1),
      robust γ u v h ∧ ∀ i x, dot (a i) (b x) = γ ∧
        |dot (h i x) (h i x) - dot (a i) (b x)| = γ := by
  let z := √(2*γ)
  have sq : z*z = 2*γ := Real.mul_self_sqrt (by positivity)
  refine ⟨fun _ _ => 1,fun _ _ => γ,fun i x _ => if x i then 0 else z,
    fun _ _ => 1,fun _ _ => γ,?_,?_⟩
  · intro i x
    cases e : x i <;> simp [e,gauss,dot,sq]
    linarith
  · intro i x
    cases e : x i <;> simp [e,dot,sq,
      show 2*γ-γ = γ by ring,abs_of_pos pos]

end DeepThought.CorrectionFeatures
