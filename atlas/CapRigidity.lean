import OneDirection
noncomputable section
namespace DeepThought.CapRigidity
open CurvatureTable NormalBudget
variable {n d : ℕ} {γ B : ℝ} {u : Fin n → Vec d} {v : Word n → Vec d}
  {h : Fin n → Word n → Vec d}

def Mixed (x : Word n) := (∃ i, x i = true) ∧ (∃ j, x j = false)
def Cap (B : ℝ) (h : Fin n → Word n → Vec d) :=
  ∀ i x, dot (h i x) (h i x) ≤ B

theorem high (ok : robust γ u v h) (i x) (e : x i = true) :
    γ ≤ dot (u i) (v x) := by
  have r := ok i x
  simp [gauss,e] at r
  linarith [normNN (h i x)]

theorem low (ok : robust γ u v h) (cap : Cap B h) (i x) (e : x i = false) :
    dot (u i) (v x) ≤ B-γ := by
  have r := ok i x
  simp [gauss,e] at r
  linarith [cap i x]

theorem balanced (pos : 0 < γ) (ok : robust γ u v h) (cap : Cap (2*γ) h)
    (z : Fin n → ℝ) (ann : ∀ y, ∑ i, z i * dot (u i) y = 0) :
    ∑ i, z i = 0 := by
  have bound (c : Fin n → ℝ) (zero : ∀ y, ∑ i, c i * dot (u i) y = 0) :
      ∑ i, c i ≤ 0 := by
    let x : Word n := fun i => decide (0 < c i)
    have per (i) : c i * γ ≤ c i * dot (u i) (v x) := by
      rcases le_or_gt (c i) 0 with l|l
      · exact mul_le_mul_of_nonpos_left (by
          linarith [low ok cap i x (by simp [x,not_lt_of_ge l])]) l
      · exact mul_le_mul_of_nonneg_left (high ok i x (by simp [x,l])) l.le
    have a := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => per i)
    rw [← Finset.sum_mul,zero] at a
    exact nonpos_of_mul_nonpos_left a pos
  have b := bound (fun i => -z i) (fun y => by
    simp only [neg_mul,Finset.sum_neg_distrib,ann,neg_zero])
  rw [Finset.sum_neg_distrib] at b
  exact le_antisymm (bound z ann) (by linarith)

section Scalar
variable {a : Fin n → Vec 1} {b : Word n → Vec 1} {g : Fin n → Word n → Vec 1}

theorem sandwich (pos : 0 < γ) (ok : robust γ a b g) (cap : Cap B g)
    (x : Word n) (i j : Fin n) (yes : x i = true) (no : x j = false) :
    γ^2 ≤ dot (a j) (b x)*(B-γ) ∧ dot (a i) (b x)*γ ≤ (B-γ)^2 := by
  let y : Word n := fun k => !(x k)
  have p := high ok i x yes
  have q := high ok j y (by simp [y,no])
  have l := low ok cap j x no
  have m := low ok cap i y (by simp [y,yes])
  have eq := OneDirection.cross (a i) (a j) (b x) (b y)
  let t : Word n := fun _ => true
  have hp := pos.trans_le (high ok i t rfl)
  have hq := pos.trans_le (high ok j t rfl)
  have r : 0 < dot (a j) (b x) := by
    have z := mul_pos (pos.trans_le p) hq
    rw [OneDirection.cross] at z
    exact pos_of_mul_pos_left z hp.le
  have s : 0 < dot (a i) (b y) := by
    have z := mul_pos (pos.trans_le q) hp
    rw [OneDirection.cross] at z
    exact pos_of_mul_pos_left z hq.le
  constructor
  · rw [pow_two]
    exact (mul_le_mul p q pos.le (pos.trans_le p).le).trans
      (eq.le.trans (mul_le_mul_of_nonneg_left m r.le))
  · rw [pow_two]
    exact (mul_le_mul_of_nonneg_left q (pos.trans_le p).le).trans
      (eq.le.trans (mul_le_mul l m s.le (r.le.trans l)))

theorem locked (pos : 0 < γ) (ok : robust γ a b g) (cap : Cap (2*γ) g)
    {x : Word n} (mix : Mixed x) (k : Fin n) :
    dot (a k) (b x) = γ ∧ dot (g k x) (g k x) = if x k then 0 else 2*γ := by
  obtain ⟨⟨i,yes⟩,⟨j,no⟩⟩ := mix
  have r := ok k x
  cases e : x k
  · have l := (sandwich pos ok cap x i k yes e).1
    have v : γ ≤ dot (a k) (b x) := le_of_mul_le_mul_right (by nlinarith) pos
    simp only [e,gauss,Bool.false_eq_true,ite_false] at r ⊢
    constructor <;> linarith [cap k x]
  · have l := (sandwich pos ok cap x k j e no).2
    have v : dot (a k) (b x) ≤ γ := le_of_mul_le_mul_right (by nlinarith) pos
    simp only [e,gauss,ite_true] at r ⊢
    constructor <;> linarith [normNN (g k x)]

theorem sameState (pos : 0 < γ) (ok : robust γ a b g) (cap : Cap (2*γ) g)
    {x y : Word n} (mx : Mixed x) (my : Mixed y) : b x = b y := by
  obtain ⟨i,_⟩ := mx.1
  have p := (locked pos ok cap mx i).1
  have q := (locked pos ok cap my i).1
  simp [dot] at p q
  have nz : a i 0 ≠ 0 := by intro l; rw [l,zero_mul] at p; exact pos.ne p
  funext k
  fin_cases k
  exact mul_left_cancel₀ nz (p.trans q.symm)

end Scalar
def Relation (u : Fin n → Vec d) (z : Fin n → ℝ) :=
  ∀ y, ∑ i, z i * dot (u i) y = 0

theorem combine (S : Finset (Fin n))
    (can : ∀ i ∈ S, ∃ z, Relation u z ∧ z i ≠ 0) :
    ∃ z, Relation u z ∧ ∀ i ∈ S, z i ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp [Relation],by simp⟩
  | @insert i s _ ih =>
    obtain ⟨z,hz,nz⟩ := ih (fun j h => can j (Finset.mem_insert_of_mem h))
    obtain ⟨w,hw,nw⟩ := can i (Finset.mem_insert_self _ _)
    let bad := (insert i s).image (fun k => -z k / w k)
    obtain ⟨t,_,miss⟩ := (Set.Ioo_infinite (by norm_num : (0:ℝ) < 1)).exists_notMem_finset bad
    refine ⟨fun k => z k + t*w k,?_,?_⟩
    · intro y
      simp only [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,hz y,hw y,
        mul_zero,add_zero]
    · intro k hk eq
      change z k + t * w k = 0 at eq
      by_cases e : w k = 0
      · rw [e,mul_zero,add_zero] at eq
        exact nz k ((Finset.mem_insert.mp hk).resolve_left (by intro a; subst k; contradiction)) eq
      · exact miss (Finset.mem_image.mpr ⟨k,hk,(div_eq_iff e).mpr (by linarith)⟩)

theorem wide (pos : 0 < γ) (ok : robust γ u v h) (hd : d < n) :
    ∃ (S : Finset (Fin n)) (z : Fin n → ℝ), n+1 ≤ d+S.card ∧
      Relation u z ∧ ∀ i ∈ S, z i ≠ 0 := by
  classical
  let S := Finset.univ.filter (fun i => ∃ z, Relation u z ∧ z i ≠ 0)
  obtain ⟨z,hz,nz⟩ := combine (u:=u) S (fun i hi => (Finset.mem_filter.mp hi).2)
  refine ⟨S,z,?_,hz,nz⟩
  obtain ⟨w,_,⟨p,np⟩,hw,_⟩ := kernel u Finset.univ (by simpa using hd)
  have hp : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,hw,np⟩
  have card := Finset.card_add_card_compl S
  rw [Fintype.card_fin] at card
  by_contra! bad
  obtain ⟨c,out,⟨j,nj⟩,hc,_⟩ := kernel u (insert p Sᶜ) (by
    rw [Finset.card_insert_of_notMem (by simpa using hp : p ∉ Sᶜ)]; omega)
  have rest (k) (e : k ≠ p) : c k = 0 := by
    by_contra ne
    have mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,c,hc,ne⟩
    exact ne (out k (by simp [e,mem]))
  let t : Word n := fun _ => true
  have a := hc (v t)
  rw [Finset.sum_eq_single p (fun k _ e => by rw [rest k e,zero_mul]) (by simp)] at a
  have tpos := pos.trans_le (high ok p t rfl)
  by_cases eq : j = p
  · subst j; exact nj ((mul_eq_zero.mp a).resolve_right tpos.ne')
  · exact nj (rest j eq)

theorem tied (pos : 0 < γ) (ok : robust γ u v h) (cap : Cap (2*γ) h)
    {z : Fin n → ℝ} (ann : Relation u z) (x : Word n)
    (align : ∀ i, z i ≠ 0 → (x i = true ↔ 0 < z i))
    (i : Fin n) (ne : z i ≠ 0) :
    dot (u i) (v x) = γ ∧ dot (h i x) (h i x) = if x i then 0 else 2*γ := by
  let f := fun j => z j * (dot (u j) (v x) - γ)
  have nn (j) : 0 ≤ f j := by
    unfold f
    rcases lt_trichotomy (z j) 0 with l|l|l
    · have e : x j = false := Bool.eq_false_iff.mpr (mt (align j l.ne).mp (not_lt_of_ge l.le))
      exact mul_nonneg_of_nonpos_of_nonpos l.le (by linarith [low ok cap j x e])
    · simp [l]
    · exact mul_nonneg l.le (sub_nonneg.mpr (high ok j x ((align j l.ne').mpr l)))
  have zero : ∑ j, f j = 0 := by
    simp only [f,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,ann (v x),
      balanced pos ok cap z ann,zero_mul,sub_zero]
  have a := Finset.single_le_sum (f:=f) (fun j _ => nn j) (Finset.mem_univ i)
  have e := sub_eq_zero.mp ((mul_eq_zero.mp (le_antisymm (a.trans_eq zero) (nn i))).resolve_left ne)
  refine ⟨e,?_⟩
  have r := ok i x
  cases l : x i <;> simp [gauss,l] at r ⊢ <;> linarith [cap i x,normNN (h i x)]

def opposite (x : Word n) : Word n := fun i => !(x i)

theorem simultaneous (pos : 0 < γ) (ok : robust γ u v h) (cap : Cap (2*γ) h)
    (hd : d < n) :
    ∃ (S : Finset (Fin n)) (x : Word n), n+1 ≤ d+S.card ∧ ∀ i ∈ S,
      dot (u i) (v x) = γ ∧ dot (u i) (v (opposite x)) = γ ∧
      dot (h i x) (h i x) = (if x i then 0 else 2*γ) ∧
      dot (h i (opposite x)) (h i (opposite x)) = (if x i then 2*γ else 0) := by
  obtain ⟨S,z,size,ann,nz⟩ := wide pos ok hd
  let x : Word n := fun i => decide (0 < z i)
  have neg : Relation u (fun i => -z i) := by
    intro y
    simp only [neg_mul,Finset.sum_neg_distrib,ann y,neg_zero]
  have aligned (i) (e : -z i ≠ 0) : (opposite x i = true ↔ 0 < -z i) := by
    simp [opposite,x]
    constructor <;> intro l <;> grind
  refine ⟨S,x,size,?_⟩
  intro i hi
  obtain ⟨a,b⟩ := tied pos ok cap ann x (by simp [x]) i (nz i hi)
  obtain ⟨c,e⟩ := tied pos ok cap neg (opposite x) aligned i (neg_ne_zero.mpr (nz i hi))
  exact ⟨a,c,b,by cases l : x i <;> simpa [opposite,l] using e⟩

end DeepThought.CapRigidity
