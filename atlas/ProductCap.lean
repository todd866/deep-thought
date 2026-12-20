import CorrectionFeatures
noncomputable section
namespace DeepThought.ProductCap
open CurvatureTable NormalBudget CorrectionFeatures
variable {n d : ℕ} {γ B : ℝ} {u : Fin n → Vec d} {v : Word n → Vec d}
  {h : Fin n → Word n → Vec d}

def possible (n : ℕ) (γ B : ℝ) : Set ℕ :=
  {d | ∃ (u : Fin n → Vec d) (v : Word n → Vec d)
    (a : Fin n → Vec d) (b : Word n → Vec d),
    let g := fun i x k => a i k * b x k
    robust γ u v g ∧ ∀ i x, dot (g i x) (g i x) ≤ B}

theorem below (ok : robust γ u v h)
    (bound : ∀ i x, x i = false → dot (h i x) (h i x) < 2*γ) : n ≤ d := by
  let flip := fun x : Word n => fun i => !(x i)
  have high (i x) (e : x i = true) : γ ≤ dot (u i) (v x) := by
    have r := ok i x
    simp [e,gauss] at r
    linarith [normNN (h i x)]
  have low (i x) (e : x i = false) : dot (u i) (v x) < γ := by
    have r := ok i x
    simp [e,gauss] at r
    linarith [bound i x e]
  apply normalLower
  rw [rankCriterion]
  refine ⟨u,fun x k => v x k - v (flip x) k,?_⟩
  intro i x
  have r : dot (u i) (fun k => v x k - v (flip x) k) =
      dot (u i) (v x) - dot (u i) (v (flip x)) := by
    simp [dot,mul_sub,Finset.sum_sub_distrib]
  rw [r]
  cases e : x i
  · simp [hasSign,lookup,e]
    linarith [low i x e,high i (flip x) (by simp [flip,e])]
  · simp [hasSign,lookup,e]
    linarith [high i x e,low i (flip x) (by simp [flip,e])]

theorem direct (n : ℕ) (γ : ℝ) (bn : 0 ≤ B) : n ∈ possible n γ B := by
  refine ⟨fun i => axis i 1,fun x k => if x k then γ else -γ,
    fun _ _ => 0,fun _ _ => 0,?_,?_⟩
  · intro i x
    simp only [gauss,project,one_mul]
    cases e : x i <;> simp [dot]
  · intro i x; simpa [dot] using bn

theorem build (m r : ℕ) (le : r ≤ m+1) (pos : 0 < γ) (budget : 2*γ ≤ B) :
    m+1 ∈ possible (m+r) γ B := by
  let u : Fin (m+r) → Vec (m+1) := Fin.append (fun i : Fin m => axis i.succ 1)
    (fun _ : Fin r => axis 0 1)
  let v : Word (m+r) → Vec (m+1) := fun x => Fin.cons γ (fun i : Fin m =>
    if x (Fin.castAdd r i) then γ else -γ)
  let a : Fin (m+r) → Vec (m+1) := Fin.append (fun _ : Fin m => fun _ => 0)
    (fun j : Fin r => axis (Fin.castLE le j) 1)
  let z := √(2*γ)
  have sq : z*z = 2*γ := Real.mul_self_sqrt (by positivity)
  let b := fun x : Word (m+r) => fun k : Fin (m+1) =>
    if l : k.val < r then (if x (Fin.natAdd m ⟨k.val,l⟩) then 0 else z) else 0
  let g := fun i x k => a i k * b x k
  have left (i : Fin m) (x) : dot (g (Fin.castAdd r i) x) (g (Fin.castAdd r i) x) = 0 :=
    by simp [g,a,dot]
  have right (j : Fin r) (x) : dot (g (Fin.natAdd m j) x) (g (Fin.natAdd m j) x) =
      if x (Fin.natAdd m j) then 0 else 2*γ := by
    have eq : g (Fin.natAdd m j) x = axis (Fin.castLE le j) (b x (Fin.castLE le j)) := by
      funext k
      simp [g,a,axis]
      split <;> simp_all
    rw [eq,project]
    have e : b x (Fin.castLE le j) = if x (Fin.natAdd m j) then 0 else z := by
      simp [b,j.isLt]
      rfl
    rw [e]
    split <;> simp [axis,sq]
  refine ⟨u,v,a,b,?_,?_⟩
  · intro i x
    change if x i then γ ≤ gauss (u i) (v x) (g i x) else gauss (u i) (v x) (g i x) ≤ -γ
    cases i using Fin.addCases
    · next k => cases e : x (Fin.castAdd r k) <;> simp [gauss,e,left,u,v,project]
    · next k => cases e : x (Fin.natAdd m k) <;> simp [gauss,e,right,u,v,project]; linarith
  · intro i x
    change dot (g i x) (g i x) ≤ B
    cases i using Fin.addCases
    · rw [left]; linarith
    · rw [right]; split <;> linarith

theorem exact (hn : 0 < n) (pos : 0 < γ) (bn : 0 ≤ B) :
    IsLeast (possible n γ B) (if B < 2*γ then n else n/2+1) := by
  split
  · next lt =>
    refine ⟨direct n γ bn,?_⟩
    rintro d ⟨u,v,a,b,ok,cap⟩
    exact below ok (fun i x _ => (cap i x).trans_lt lt)
  · next ge =>
    constructor
    · have z := build (n/2) (n-n/2) (by omega) pos (le_of_not_gt ge)
      rw [show n/2+(n-n/2) = n by omega] at z
      exact z
    · rintro d ⟨u,v,a,b,ok,_⟩
      by_cases hd : d < n
      · have p := productBound pos ok hd a b (by intros; rfl)
        omega
      · omega

def free (n : ℕ) (γ B : ℝ) : Set ℕ :=
  {d | ∃ (u : Fin n → Vec d) (v : Word n → Vec d) (h : Fin n → Word n → Vec d),
    robust γ u v h ∧ ∀ i x, dot (h i x) (h i x) ≤ B}

theorem relax (hd : d ∈ possible n γ B) : d ∈ free n γ B := by
  obtain ⟨u,v,a,b,p⟩ := hd
  exact ⟨u,v,fun i x k => a i k * b x k,p⟩

theorem exactFree (hn : 0 < n) (pos : 0 < γ) (bn : 0 ≤ B) :
    IsLeast (free n γ B) (if B < 2*γ then n else 1) := by
  split
  · next lt =>
    refine ⟨relax (direct n γ bn),?_⟩
    rintro d ⟨u,v,h,ok,cap⟩
    exact below ok (fun i x _ => (cap i x).trans_lt lt)
  · next ge =>
    constructor
    · obtain ⟨u,v,h,a,b,ok,f⟩ := boundary n pos
      refine ⟨u,v,h,ok,?_⟩
      intro i x
      obtain ⟨e,p⟩ := f i x
      linarith [le_abs_self (dot (h i x) (h i x) - dot (a i) (b x))]
    · rintro d ⟨u,v,h,ok,_⟩
      cases d with
      | zero =>
        have bad := ok ⟨0,hn⟩ (fun _ => true)
        simp [gauss,dot] at bad
        linarith
      | succ => omega

theorem thousand :
    IsLeast (possible 1000 1 (199/100)) 1000 ∧ IsLeast (possible 1000 1 2) 501 ∧
    IsLeast (free 1000 1 (199/100)) 1000 ∧ IsLeast (free 1000 1 2) 1 := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [ite_eq_left (by norm_num : (199:ℝ)/100 < 2*1)] using exact (n:=1000) (γ:=1) (B:=199/100) (by decide) (by norm_num) (by norm_num)
  · simpa using exact (n:=1000) (γ:=1) (B:=2) (by decide) (by norm_num) (by norm_num)
  · simpa only [ite_eq_left (by norm_num : (199:ℝ)/100 < 2*1)] using exactFree (n:=1000) (γ:=1) (B:=199/100) (by decide) (by norm_num) (by norm_num)
  · simpa using exactFree (n:=1000) (γ:=1) (B:=2) (by decide) (by norm_num) (by norm_num)

theorem many (ok : robust γ u v h) (pg : 0 < γ) (hd : d < n)
    (limit : ∀ i w, dot (h i w) (h i w) ≤ 2*γ) :
    n+1 ≤ d + (Finset.univ.filter (fun i => ∃ x : Word n,
      x i = false ∧ 2*γ ≤ dot (h i x) (h i x))).card := by
  classical
  let S := Finset.univ.filter (fun i => ∃ x : Word n, x i = false ∧ 2*γ ≤ dot (h i x) (h i x))
  have card := Finset.card_add_card_compl S
  rw [Fintype.card_fin] at card
  change n+1 ≤ d + S.card
  by_contra! bad
  have active : S.Nonempty := by
    by_contra empty
    exact hd.not_ge (below ok (fun i w e => lt_of_not_ge (fun l =>
      empty ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,e,l⟩⟩)))
  obtain ⟨p,hp⟩ := active
  have notin : p ∉ Sᶜ := by simpa using hp
  obtain ⟨z,out,⟨j,nz⟩,ann,_⟩ := kernel u (insert p Sᶜ) (by
    rw [Finset.card_insert_of_notMem notin]; omega)
  let x : Word n := fun i => decide (0 < z i)
  let y : Word n := fun i => !(x i)
  have hi (i : Fin n) (w : Word n) (e : w i = true) : γ ≤ dot (u i) (v w) := by
    have a := ok i w
    simp [e,gauss] at a
    linarith [normNN (h i w)]
  have witness : ∃ k, z k ≠ 0 ∧ k ≠ p := by
    by_contra! none
    have rest (k) (e : k ≠ p) : z k = 0 := by
      by_contra ne
      exact e (none k ne)
    let t : Word n := fun _ => true
    have a := ann (v t)
    rw [Finset.sum_eq_single p (fun k _ e => by rw [rest k e,zero_mul]) (by simp)] at a
    have positive := pg.trans_le (hi p t rfl)
    exact nz (by rw [none j nz]; exact (mul_eq_zero.mp a).resolve_right positive.ne')
  obtain ⟨k,nk,other⟩ := witness
  have lo (i : Fin n) (ne : z i ≠ 0) (other : i ≠ p) (w : Word n) (e : w i = false) :
      dot (u i) (v w) < γ := by
    have cap : dot (h i w) (h i w) < 2*γ := by
      by_contra! l
      have mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,e,l⟩
      exact ne (out i (by simp [other,mem]))
    have a := ok i w
    simp [e,gauss] at a
    linarith
  let f := fun i => z i * dot (u i) (v x) - z i * dot (u i) (v y)
  have pos (i) (ne : z i ≠ 0) (diff : i ≠ p) : 0 < f i := by
    unfold f
    rw [← mul_sub]
    rcases lt_or_gt_of_ne ne with l|l
    · have e : x i = false := by simp [x,not_lt_of_ge l.le]
      exact mul_pos_of_neg_of_neg l (sub_neg.mpr
        ((lo i ne diff x e).trans_le (hi i y (by simp [y,e]))))
    · have e : x i = true := by simp [x,l]
      exact mul_pos l (sub_pos.mpr ((lo i ne diff y (by simp [y,e])).trans_le (hi i x e)))
  have nn (i) : 0 ≤ f i := by
    by_cases l : z i = 0
    · simp [f,l]
    · have low (w : Word n) (e : w i = false) : dot (u i) (v w) ≤ γ := by
        have a := ok i w
        simp [e,gauss] at a
        linarith [limit i w]
      unfold f
      rw [← mul_sub]
      rcases lt_or_gt_of_ne l with t|t
      · have e : x i = false := by simp [x,not_lt_of_ge t.le]
        exact mul_nonneg_of_nonpos_of_nonpos t.le (sub_nonpos.mpr
          ((low x e).trans (hi i y (by simp [y,e]))))
      · have e : x i = true := by simp [x,t]
        exact mul_nonneg t.le (sub_nonneg.mpr ((low y (by simp [y,e])).trans (hi i x e)))
  have a := Finset.sum_pos' (s:=Finset.univ) (fun i _ => nn i) ⟨k,Finset.mem_univ _,pos k nk other⟩
  unfold f at a
  rw [Finset.sum_sub_distrib,ann,ann,sub_self] at a
  exact lt_irrefl _ a

end DeepThought.ProductCap
