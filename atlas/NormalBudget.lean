import CurvatureTable
noncomputable section
namespace DeepThought.NormalBudget
open CurvatureTable
variable {n d : ℕ}

def active (w : Fin n → ℝ) := Finset.univ.filter (fun i => 0 < w i)

theorem kernel (u : Fin n → Vec d) (s : Finset (Fin n)) (big : d < s.card) :
    ∃ c : Fin n → ℝ, (∀ i, i ∉ s → c i = 0) ∧ (∃ i, c i ≠ 0) ∧
      (∀ v, ∑ i, c i * dot (u i) v = 0) ∧ 0 ≤ ∑ i, c i := by
  classical
  have dep : ¬ LinearIndependent ℝ (fun i : ↥s => u i.val) := by
    intro indep
    have k := indep.fintype_card_le_finrank
    simp [Vec] at k
    omega
  rw [Fintype.linearIndependent_iff] at dep
  push Not at dep
  obtain ⟨a,ha,j,hj⟩ := dep
  let c := fun i => if h : i ∈ s then a ⟨i,h⟩ else 0
  have zero (i) (e : i ∉ s) : c i = 0 := by simp [c,e]
  have nz : c j.val ≠ 0 := by simpa [c,j.property] using hj
  have z (v : Vec d) : ∑ i, c i * dot (u i) v = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ s)
      (fun i _ hi => by rw [zero i hi,zero_mul])]
    rw [Finset.sum_subtype s (p := fun i => i ∈ s) (fun _ => Iff.rfl)]
    simp only [c,dite_eq_left (Subtype.property _)]
    unfold dot
    simp_rw [Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k _
    rw [← Finset.sum_mul]
    have r := congrFun ha k
    simp [Finset.sum_apply] at r
    exact mul_eq_zero_of_left r _
  rcases le_total 0 (∑ i, c i) with p|p
  · exact ⟨c,zero,⟨_,nz⟩,z,p⟩
  · refine ⟨fun i => -c i,fun i e => by simp [zero i e],⟨j.val,by simpa⟩,?_,?_⟩
    · intro v; simp only [neg_mul,Finset.sum_neg_distrib,z,neg_zero]
    · simpa using p

theorem reduce (u : Fin n → Vec d) (base : Vec d) (hp : ∀ i, 0 < dot (u i) base)
    (w : Fin n → ℝ) (nn : ∀ i, 0 ≤ w i) (big : d < (active w).card) :
    ∃ r : Fin n → ℝ, (∀ i, 0 ≤ r i) ∧ (active r).card < (active w).card ∧
      (∑ i, w i) ≤ ∑ i, r i ∧ ∀ v, ∑ i, r i * dot (u i) v = ∑ i, w i * dot (u i) v := by
  obtain ⟨c,zero,⟨j,nz⟩,z,inc⟩ := kernel u _ big
  let neg := Finset.univ.filter (fun i => c i < 0)
  have someNeg : neg.Nonempty := by
    by_contra none
    have nonneg (i) : 0 ≤ c i := le_of_not_gt (fun t =>
      none ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩⟩)
    have p : 0 < ∑ i, c i * dot (u i) base := Finset.sum_pos'
      (fun i _ => mul_nonneg (nonneg i) (hp i).le)
      ⟨j,Finset.mem_univ _,mul_pos (lt_of_le_of_ne (nonneg j) (Ne.symm nz)) (hp j)⟩
    exact p.ne' (z base)
  obtain ⟨k,hk,least⟩ := Finset.exists_min_image neg (fun i => w i / (-c i)) someNeg
  have ck : c k < 0 := (Finset.mem_filter.mp hk).2
  let t := w k / (-c k)
  have ht : 0 ≤ t := div_nonneg (nn k) (by linarith)
  let r := fun i => w i + t*c i
  have hit : r k = 0 := by
    have a : t * (-c k) = w k := div_mul_cancel₀ _ (by linarith)
    unfold r; linarith
  have subset : active r ⊆ active w := by
    intro i hi
    by_contra e
    have a : 0 < r i := (Finset.mem_filter.mp hi).2
    unfold r at a
    rw [zero i e,mul_zero,add_zero] at a
    exact e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩)
  refine ⟨r,?_,?_,?_,?_⟩
  · intro i
    rcases lt_or_ge (c i) 0 with e|e
    · have p : t ≤ w i / (-c i) :=
        least i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
      have q := (le_div_iff₀ (by linarith : 0 < -c i)).mp p
      unfold r; linarith
    · exact add_nonneg (nn i) (mul_nonneg ht e)
  · apply Finset.card_lt_card
    apply (Finset.ssubset_iff_of_subset subset).mpr
    exact ⟨k,by by_contra e; exact ck.ne (zero k e),by simp [active,hit]⟩
  · simp only [r,Finset.sum_add_distrib,← Finset.mul_sum]
    exact le_add_of_nonneg_right (mul_nonneg ht inc)
  · intro v
    simp only [r,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,z,mul_zero,add_zero]

theorem sparse (u : Fin n → Vec d) (base : Vec d) (hp : ∀ i, 0 < dot (u i) base) :
    ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ (active w).card ≤ d ∧
      (n : ℝ) ≤ ∑ i, w i ∧ ∀ v, ∑ i, w i * dot (u i) v = ∑ i, dot (u i) v := by
  suffices go : ∀ k : ℕ, ∀ a : Fin n → ℝ, (active a).card ≤ k → (∀ i, 0 ≤ a i) →
      ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ (active w).card ≤ d ∧
      (∑ i, a i) ≤ ∑ i, w i ∧ ∀ v, ∑ i, w i * dot (u i) v = ∑ i, a i * dot (u i) v by
    simpa using go _ (fun _ => 1) le_rfl (fun _ => zero_le_one)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a size nn
    by_cases small : (active a).card ≤ d
    · exact ⟨a,nn,small,le_rfl,fun _ => rfl⟩
    obtain ⟨r,nr,lt,inc,z⟩ := reduce u base hp a nn (by omega)
    obtain ⟨w,nw,b,m,e⟩ := ih _ (lt.trans_le size) r le_rfl nr
    exact ⟨w,nw,b,inc.trans m,fun v => (e v).trans (z v)⟩

abbrev Word (n : ℕ) := Fin n → Bool

def robust (γ : ℝ) (u : Fin n → Vec d) (v : Word n → Vec d) (h : Fin n → Word n → Vec d) :=
  ∀ i x, if x i then γ ≤ gauss (u i) (v x) (h i x) else gauss (u i) (v x) (h i x) ≤ -γ

def cost (h : Fin n → Word n → Vec d) (x : Word n) := ∑ i, dot (h i x) (h i x)

theorem normNN (a : Vec d) : 0 ≤ dot a a :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem charge (γ t z c : ℝ) (pos : 0 < γ) (nn : 0 ≤ t) (nc : 0 ≤ c)
    (h : if 1 ≤ t then γ ≤ z-c else z-c ≤ -γ) :
    γ*t + γ - (if 0 < t then 2*γ else 0) + (z-t*z) ≤ c := by
  by_cases l : 1 ≤ t
  · rw [ite_eq_left l] at h
    rw [ite_eq_left (by linarith : 0 < t)]
    nlinarith [mul_nonneg (sub_nonneg.mpr l) (show 0 ≤ z-γ by linarith)]
  · rw [ite_eq_right l] at h
    rcases nn.eq_or_lt with e|e
    · subst t; simp; linarith
    rw [ite_eq_left e]
    nlinarith [mul_le_mul_of_nonneg_left (show z ≤ c+γ by linarith)
      (show 0 ≤ 1-t by linarith)]

theorem forced {γ : ℝ} (pos : 0 < γ) (u : Fin n → Vec d) (v : Word n → Vec d)
    (h : Fin n → Word n → Vec d) (ok : robust γ u v h) :
    ∃ x, 2*γ*((n:ℝ)-d) ≤ cost h x := by
  have hp (i) : 0 < dot (u i) (v (fun _ => true)) := by
    have a := ok i (fun _ => true)
    simp only [ite_true,gauss] at a
    linarith [normNN (h i (fun _ => true))]
  obtain ⟨w,nn,size,mass,z⟩ := sparse u _ hp
  let x := fun i => decide (1 ≤ w i)
  refine ⟨x,?_⟩
  have bound (i : Fin n) := charge γ (w i) (dot (u i) (v x))
    (dot (h i x) (h i x)) pos (nn i) (normNN _) (by simpa [x,gauss] using ok i x)
  have a := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  have b : (∑ i, if 0 < w i then 2*γ else 0) = ((active w).card : ℝ)*(2*γ) := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]; rfl
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,b,z,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at a
  rw [← Finset.mul_sum] at a
  have sm : ((active w).card : ℝ) ≤ d := by exact_mod_cast size
  unfold cost
  linarith [mul_le_mul_of_nonneg_left mass pos.le,mul_le_mul_of_nonneg_left sm pos.le]

def axis (k : Fin d) (t : ℝ) : Vec d := fun j => if k = j then t else 0

theorem project (k : Fin d) (t : ℝ) (v : Vec d) : dot (axis k t) v = t * v k := by
  unfold dot
  rw [Finset.sum_eq_single k]
  · simp [axis]
  · intro i _ ne; simp [axis,Ne.symm ne]
  · simp

def yes (f : Fin n → Fin d) (x : Word n) (k : Fin d) :=
  ∃ i, f i = k ∧ x i = true

open scoped Classical in
def paid (f : Fin n → Fin d) (x : Word n) (i : Fin n) :=
  x i = false ∧ yes f x (f i)

open scoped Classical in
def mix (γ : ℝ) (f : Fin n → Fin d) (i : Fin n) (x : Word n) :=
  axis (f i) (if paid f x i then √(2*γ) else 0)

open scoped Classical in
def reply (γ : ℝ) (f : Fin n → Fin d) (x : Word n) (k : Fin d) :=
  if yes f x k then γ else -γ

open scoped Classical in
theorem price {γ : ℝ} (pos : 0 < γ) (f : Fin n → Fin d) (i : Fin n) (x : Word n) :
    dot (mix γ f i x) (mix γ f i x) = if paid f x i then 2*γ else 0 := by
  classical
  unfold mix
  rw [project]
  by_cases a : paid f x i
  · rw [ite_eq_left a,ite_eq_left a]
    simpa only [axis,ite_true] using Real.mul_self_sqrt (by positivity : 0 ≤ 2*γ)
  · simp [a]

theorem works {γ : ℝ} (pos : 0 < γ) (f : Fin n → Fin d) :
    robust γ (fun i => axis (f i) 1) (reply γ f) (mix γ f) := by
  classical
  intro i x
  simp only [gauss,project,price pos,one_mul,reply,paid]
  rcases (show x i = false ∨ x i = true by cases x i <;> simp) with e|e
  · by_cases a : yes f x (f i) <;> simp [e,a]; linarith
  · have a : yes f x (f i) := ⟨i,rfl,e⟩
    simp [e,a]

theorem cheap {γ : ℝ} (pos : 0 < γ) (f : Fin n → Fin d) (surj : Function.Surjective f)
    (x : Word n) : cost (mix γ f) x ≤ 2*γ*((n:ℝ)-d) := by
  classical
  let free := Finset.univ.filter (fun i => ¬paid f x i)
  have covers : free.image f = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro k
    by_cases a : yes f x k
    · obtain ⟨i,hi,e⟩ := a
      exact Finset.mem_image.mpr ⟨i,by simp [free,paid,e],hi⟩
    · obtain ⟨i,hi⟩ := surj k
      exact Finset.mem_image.mpr ⟨i,by simp [free,paid,hi,a],hi⟩
  have count : d ≤ free.card := by
    have z := Finset.card_image_le (s := free) (f := f)
    rwa [covers,Finset.card_univ,Fintype.card_fin] at z
  have t := Finset.card_filter_add_card_filter_not (s := Finset.univ) (paid f x)
  rw [Finset.card_univ,Fintype.card_fin] at t
  have m : (Finset.univ.filter (paid f x)).card + d ≤ n :=
    (Nat.add_le_add_left count _).trans t.le
  have r : ((Finset.univ.filter (paid f x)).card : ℝ) + d ≤ n := by exact_mod_cast m
  unfold cost
  simp only [price pos]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem exactBudget (hd : 0 < d) (hn : d ≤ n) {γ : ℝ} (pos : 0 < γ) (B : ℝ) :
    (∃ (u : Fin n → Vec d) (v : Word n → Vec d) (h : Fin n → Word n → Vec d),
      robust γ u v h ∧ ∀ x, cost h x ≤ B) ↔ 2*γ*((n:ℝ)-d) ≤ B := by
  constructor
  · rintro ⟨u,v,h,ok,b⟩
    obtain ⟨x,p⟩ := forced pos u v h ok
    exact p.trans (b x)
  · intro b
    let f := fun i : Fin n => (⟨i.val % d,Nat.mod_lt _ hd⟩ : Fin d)
    have surj : Function.Surjective f := by
      intro j
      exact ⟨⟨j.val,by omega⟩,Fin.ext (Nat.mod_eq_of_lt j.isLt)⟩
    exact ⟨_,_,_,works pos f,fun x => (cheap pos f surj x).trans b⟩

end DeepThought.NormalBudget
