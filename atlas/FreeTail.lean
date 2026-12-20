import NearCap
noncomputable section
namespace DeepThought.FreeTail
open CurvatureTable NormalBudget CapRigidity NearCap
variable {m r d : ℕ} {γ ε t : ℝ}

def join (x : Word m) (s : Word r) : Word (m+r) := Fin.append x s

def pairs (x : Word m) (st : Word r × Word r) :=
  (join x st.1, join (opposite x) st.2)

theorem distinct (x : Word m) :
    Function.Injective (pairs (r:=r) x) := by
  intro a b e
  apply Prod.ext
  · funext i
    simpa [pairs,join] using congrFun (congrArg Prod.fst e) (Fin.natAdd m i)
  · funext i
    simpa [pairs,join] using congrFun (congrArg Prod.snd e) (Fin.natAdd m i)

theorem pairCount (x : Word m) (r : ℕ) :
    Fintype.card (Set.range (pairs (r:=r) x)) = 2^(2*r) := by
  rw [← Fintype.card_congr (Equiv.ofInjective (pairs (r:=r) x) (distinct x)),Fintype.card_prod,two_mul,pow_add]
  simp [Word]

def FitsPair (u : Fin (m+r) → Vec d) (v : Word (m+r) → Vec d)
    (h : Fin (m+r) → Word (m+r) → Vec d) (γ t : ℝ)
    (x : Word m) (s q : Word r) (i : Fin m) : Prop :=
  let j := Fin.castAdd r i
  let a := join x s
  let b := join (opposite x) q
  let ca := dot (h j a) (h j a)
  let cb := dot (h j b) (h j b)
  |dot (u j) (v a) - dot (u j) (v b)| ≤ t ∧
    2*γ-t ≤ (if x i then cb-ca else ca-cb)

theorem family (u : Fin (m+r) → Vec d) (pm : 0 < m) (le : d ≤ m) :
    ∃ (S : Finset (Fin m)) (x : Word m), S.card = m-d ∧
    ∀ {v : Word (m+r) → Vec d} {h : Fin (m+r) → Word (m+r) → Vec d}
      {γ ε t : ℝ} {k : ℕ}, robust γ u v h → Cap (2*γ+ε) h → 0 ≤ ε → ε ≤ t →
      (m:ℝ)*ε < k*(t+ε) → ∀ s q : Word r, ∃ T ⊆ S, m < d+k+T.card ∧
        ∀ i ∈ T, FitsPair u v h γ t x s q i := by
  classical
  let a := fun i : Fin m => u (Fin.castAdd r i)
  obtain ⟨S,x,sz,all⟩ := NearCap.uniform a le
  refine ⟨S,x,sz,?_⟩
  intro v h γ ε t k ok cap lo tol cut s q
  let ext := fun w : Word m => join w (if w = x then s else q)
  have ne : opposite x ≠ x := by
    intro e
    let j : Fin m := ⟨0,pm⟩
    have z := congrFun e j
    cases l : x j <;> simp [opposite,l] at z
  have left : ext x = join x s := by simp [ext]
  have right : ext (opposite x) = join (opposite x) q := by simp [ext,ne]
  let b := fun w => v (ext w)
  let g := fun i : Fin m => fun w => h (Fin.castAdd r i) (ext w)
  have valid : robust γ a b g := by
    intro i w
    have e : ext w (Fin.castAdd r i) = w i := by simp [ext,join]
    have z := ok (Fin.castAdd r i) (ext w)
    rw [e] at z
    exact z
  have lim : Cap (2*γ+ε) g := fun i w => cap _ _
  obtain ⟨T,sub,size,each⟩ := NearCap.select valid lim lo sz (all valid lim lo).1 tol cut
  refine ⟨T,sub,size,?_⟩
  intro i hi
  have z := each i hi
  cases l : x i <;> simp [FitsPair,direct,correction,a,b,g,left,right,l] at z ⊢
  · exact ⟨by rw [abs_sub_comm]; exact z.1,z.2⟩
  · exact z

theorem example900 (u : Fin 1000 → Vec 501) :
    ∃ (S : Finset (Fin 900)) (x : Word 900), S.card = 399 ∧
    ∀ {v : Word 1000 → Vec 501} {h : Fin 1000 → Word 1000 → Vec 501},
      robust 1 u v h → Cap (201/100) h → ∀ s q : Word 100,
      ∃ T ⊆ S, 357 ≤ T.card ∧ ∀ i ∈ T, FitsPair u v h 1 (1/5) x s q i := by
  obtain ⟨S,x,sz,all⟩ := family (m:=900) (r:=100) u (by decide) (by decide)
  refine ⟨S,x,sz,?_⟩
  intro v h ok cap s q
  have p : Cap (2*1+1/100) h := by norm_num; exact cap
  obtain ⟨T,sub,size,e⟩ := all ok p (by norm_num) (t:=1/5) (by norm_num)
    (k:=43) (by norm_num) s q
  exact ⟨T,sub,by omega,e⟩

theorem fixed {u : Fin (m+r) → Vec d} {v : Word (m+r) → Vec d}
    {h : Fin (m+r) → Word (m+r) → Vec d} (pos : 0 < γ)
    (ok : robust γ u v h) (cap : Cap (2*γ) h) (hd : d < m) :
    ∃ (S : Finset (Fin m)) (x : Word m), m+1 ≤ d+S.card ∧
      ∀ s : Word r, ∀ i ∈ S, ∀ w ∈ ({x,opposite x} : Finset (Word m)),
        dot (u (Fin.castAdd r i)) (v (join w s)) = γ ∧
        dot (h (Fin.castAdd r i) (join w s)) (h (Fin.castAdd r i) (join w s)) =
          if w i then 0 else 2*γ := by
  let a := fun i : Fin m => u (Fin.castAdd r i)
  let b := fun (s : Word r) (w : Word m) => v (join w s)
  let g := fun (s : Word r) (i : Fin m) (w : Word m) => h (Fin.castAdd r i) (join w s)
  have valid (s : Word r) : robust γ a (b s) (g s) := by
    intro i w
    have e : join w s (Fin.castAdd r i) = w i := by simp [join]
    have z := ok (Fin.castAdd r i) (join w s)
    rw [e] at z
    exact z
  have lim (s : Word r) : Cap (2*γ) (g s) := fun i w => cap _ _
  obtain ⟨S,z,size,ann,nz⟩ := wide pos (valid (fun _ => true)) hd
  let x : Word m := fun i => decide (0 < z i)
  have neg : Relation a (fun i => -z i) := by
    intro y
    simp only [neg_mul,Finset.sum_neg_distrib,ann y,neg_zero]
  have aligned (i) (e : -z i ≠ 0) : (opposite x i = true ↔ 0 < -z i) := by
    simp [opposite,x]
    constructor <;> intro l <;> grind
  refine ⟨S,x,size,?_⟩
  intro s i hi w hw
  simp only [Finset.mem_insert,Finset.mem_singleton] at hw
  rcases hw with rfl|rfl
  · exact tied pos (valid s) (lim s) ann x (by simp [x]) i (nz i hi)
  · exact tied pos (valid s) (lim s) neg (opposite x) aligned i (neg_ne_zero.mpr (nz i hi))

end DeepThought.FreeTail
