import CapRigidity
noncomputable section
namespace DeepThought.NearCap
open CurvatureTable NormalBudget CapRigidity
variable {n d : ℕ} {γ ε : ℝ} {u : Fin n → Vec d} {v : Word n → Vec d}
  {h : Fin n → Word n → Vec d}

def face (z : Fin n → ℝ) := Finset.univ.filter (fun i => |z i| = 1)

theorem cube (u : Fin n → Vec d) :
    ∃ z, Relation u z ∧ (∀ i, |z i| ≤ 1) ∧ (face z)ᶜ.card ≤ d := by
  classical
  let sets := Finset.univ.filter (fun S : Finset (Fin n) =>
    ∃ z, Relation u z ∧ (∀ i, |z i| ≤ 1) ∧ face z = S)
  have start : sets.Nonempty := by
    refine ⟨face (fun _ => 0),Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ => 0,?_,?_,rfl⟩⟩
    · simp [Relation]
    · simp
  obtain ⟨S,mem,best⟩ := Finset.exists_max_image sets Finset.card start
  obtain ⟨z,hz,box,rfl⟩ := (Finset.mem_filter.mp mem).2
  refine ⟨z,hz,box,?_⟩
  by_contra! bad
  obtain ⟨c,out,⟨j,nz⟩,ann,_⟩ := kernel u (face z)ᶜ bad
  let R := Finset.univ.filter (fun i => c i ≠ 0)
  let edge := fun i => if 0 < c i then (1:ℝ) else -1
  let step := fun i => (edge i-z i)/c i
  obtain ⟨k,hk,least⟩ := Finset.exists_min_image R step
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩⟩
  have ck : c k ≠ 0 := (Finset.mem_filter.mp hk).2
  have nonneg : 0 ≤ step k := by
    have b := abs_le.mp (box k)
    unfold step edge
    split
    · next l => exact div_nonneg (by linarith) l.le
    · next l => exact div_nonneg_of_nonpos (by linarith) (le_of_not_gt l)
  let w := fun i => z i + step k * c i
  have hit : |w k| = 1 := by
    have t : step k * c k = edge k - z k := div_mul_cancel₀ _ ck
    unfold w
    rw [t,add_sub_cancel]
    unfold edge
    split <;> norm_num
  have inside (i) : |w i| ≤ 1 := by
    have b := abs_le.mp (box i)
    by_cases e : c i = 0
    · simpa [w,e] using box i
    have l := least i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
    unfold w
    rw [abs_le]
    rcases lt_or_gt_of_ne e with p|p
    · have a := (le_div_iff_of_neg p).mp l
      simp only [edge,ite_eq_right (not_lt_of_ge p.le)] at a
      constructor <;> linarith [mul_nonpos_of_nonneg_of_nonpos nonneg p.le]
    · have a := (le_div_iff₀ p).mp l
      simp only [edge,ite_eq_left p] at a
      constructor <;> linarith [mul_nonneg nonneg p.le]
  have hw : Relation u w := by
    intro y
    simp only [w,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,hz y,ann y,
      mul_zero,add_zero]
  have sub : face z ⊆ face w := by
    intro i hi
    have e := out i (by simpa using hi)
    simpa [face,w,e] using hi
  have strict := Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).mpr
    ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩,by
      intro a
      exact ck (out k (by simpa using a))⟩)
  exact strict.not_ge (best (face w) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,hw,inside,rfl⟩))

def direct (u : Fin n → Vec d) (v : Word n → Vec d) (x : Word n) (i : Fin n) :=
  let p := dot (u i) (v x)
  let q := dot (u i) (v (opposite x))
  if x i then p-q else q-p

def correction (h : Fin n → Word n → Vec d) (x : Word n) (i : Fin n) :=
  let p := dot (h i x) (h i x)
  let q := dot (h i (opposite x)) (h i (opposite x))
  if x i then q-p else p-q

theorem per (ok : robust γ u v h) (cap : Cap (2*γ+ε) h) (x : Word n) (i : Fin n) :
    -ε ≤ direct u v x i ∧ 2*γ ≤ direct u v x i + correction h x i := by
  have a := ok i x
  have b := ok i (opposite x)
  have c := cap i x
  have e := cap i (opposite x)
  have p := normNN (h i x)
  have q := normNN (h i (opposite x))
  cases t : x i <;> simp [opposite,t,gauss,direct,correction] at * <;> constructor <;> linarith

theorem uniform (u : Fin n → Vec d) (le : d ≤ n) :
    ∃ (S : Finset (Fin n)) (x : Word n), S.card = n-d ∧
    ∀ {γ ε : ℝ} {v : Word n → Vec d} {h : Fin n → Word n → Vec d},
      robust γ u v h → Cap (2*γ+ε) h → 0 ≤ ε →
      (∑ i ∈ S, (direct u v x i + ε)) ≤ n*ε ∧
      (∑ i ∈ S, |direct u v x i|) ≤ (2*(n:ℝ)-d)*ε ∧
      2*γ*((n:ℝ)-d) - d*ε ≤ ∑ i ∈ S, correction h x i := by
  obtain ⟨z,ann,box,size⟩ := cube u
  have card := Finset.card_add_card_compl (face z)
  rw [Fintype.card_fin] at card
  obtain ⟨S,_,sub,cs⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset (face z)) (by simp : (∅ : Finset (Fin n)).card ≤ n-d) (show n-d ≤ (face z).card by omega)
  let x : Word n := fun i => decide (0 < z i)
  refine ⟨S,x,cs,?_⟩
  intro γ ε v h ok cap lo
  let f := fun i => |z i| * direct u v x i
  have eq (i) : f i = z i * dot (u i) (v x) - z i * dot (u i) (v (opposite x)) := by
    unfold f direct
    rcases le_or_gt (z i) 0 with l|l
    · have t : x i = false := by simp [x,not_lt_of_ge l]
      simp only [t,Bool.false_eq_true,ite_false,abs_of_nonpos l]
      ring
    · have t : x i = true := by simp [x,l]
      simp only [t,ite_true,abs_of_pos l]
      ring
  have zero : ∑ i, f i = 0 := by
    simp only [eq,Finset.sum_sub_distrib,ann (v x),ann (v (opposite x)),sub_zero]
  have outside : ∑ i ∈ Sᶜ, -ε ≤ ∑ i ∈ Sᶜ, f i := by
    apply Finset.sum_le_sum
    intro i _
    unfold f
    nlinarith [mul_le_mul_of_nonneg_left (per ok cap x i).1 (abs_nonneg (z i)),
      mul_le_mul_of_nonneg_right (box i) lo]
  have cc : Sᶜ.card = d := by rw [Finset.card_compl,Fintype.card_fin,cs]; omega
  rw [Finset.sum_const,cc,nsmul_eq_mul] at outside
  have inside : ∑ i ∈ S, direct u v x i = ∑ i ∈ S, f i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [f,(Finset.mem_filter.mp (sub hi)).2,one_mul]
  have total : ∑ i ∈ S, direct u v x i ≤ d*ε := by
    rw [inside]
    linarith [Finset.sum_add_sum_compl S f]
  refine ⟨?_,?_,?_⟩
  · rw [Finset.sum_add_distrib,Finset.sum_const,cs,nsmul_eq_mul,Nat.cast_sub le]
    linarith
  · have b (i) : |direct u v x i| ≤ direct u v x i + 2*ε := by
      rw [abs_le]
      constructor <;> linarith [(per ok cap x i).1]
    have t := Finset.sum_le_sum (s:=S) (fun i _ => b i)
    rw [Finset.sum_add_distrib,Finset.sum_const,cs,nsmul_eq_mul,Nat.cast_sub le] at t
    linarith
  · have t := Finset.sum_le_sum (s:=S) (fun i _ => (per ok cap x i).2)
    rw [Finset.sum_const,cs,nsmul_eq_mul,Nat.cast_sub le,Finset.sum_add_distrib] at t
    linarith

theorem near (ok : robust γ u v h) (cap : Cap (2*γ+ε) h) (lo : 0 ≤ ε) (le : d ≤ n) :
    ∃ (S : Finset (Fin n)) (x : Word n), S.card = n-d ∧
      (∑ i ∈ S, (direct u v x i + ε)) ≤ n*ε ∧
      (∑ i ∈ S, |direct u v x i|) ≤ (2*(n:ℝ)-d)*ε ∧
      2*γ*((n:ℝ)-d) - d*ε ≤ ∑ i ∈ S, correction h x i := by
  obtain ⟨S,x,cs,f⟩ := uniform u le
  exact ⟨S,x,cs,f ok cap lo⟩

theorem select (ok : robust γ u v h) (cap : Cap (2*γ+ε) h) (lo : 0 ≤ ε) {S : Finset (Fin n)} {x : Word n}
    (cs : S.card = n-d) (mass : ∑ i ∈ S, (direct u v x i + ε) ≤ n*ε)
    {t : ℝ} (tol : ε ≤ t) {k : ℕ} (cut : (n:ℝ)*ε < k*(t+ε)) :
    ∃ T ⊆ S, n < d+k+T.card ∧
      ∀ i ∈ T, |direct u v x i| ≤ t ∧ 2*γ-t ≤ correction h x i := by
  let T := S.filter (fun i => direct u v x i ≤ t)
  have sub : T ⊆ S := Finset.filter_subset _ _
  have few : (S \ T).card < k := by
    by_contra! big
    have b := Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset : S \ T ⊆ S)
      (f:=fun i => direct u v x i + ε) (fun i _ _ => by linarith [(per ok cap x i).1])
    have c : (∑ _i ∈ S \ T, (t+ε)) ≤ ∑ i ∈ S \ T, (direct u v x i + ε) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp hi
      have gt : t < direct u v x i := lt_of_not_ge fun l => out (Finset.mem_filter.mpr ⟨mem,l⟩)
      linarith
    rw [Finset.sum_const,nsmul_eq_mul] at c
    have bc : (k:ℝ) ≤ (S \ T).card := by exact_mod_cast big
    exact cut.not_ge ((mul_le_mul_of_nonneg_right bc (by linarith : 0 ≤ t+ε)).trans
      (c.trans (b.trans mass)))
  rw [Finset.card_sdiff_of_subset sub] at few
  refine ⟨T,sub,by omega,?_⟩
  intro i hi
  have a := (Finset.mem_filter.mp hi).2
  obtain ⟨b,c⟩ := per ok cap x i
  exact ⟨abs_le.mpr ⟨by linarith,a⟩,by linarith⟩

theorem count (ok : robust γ u v h) (cap : Cap (2*γ+ε) h) (lo : 0 ≤ ε) (le : d ≤ n)
    {t : ℝ} (tol : ε ≤ t) {k : ℕ} (cut : (n:ℝ)*ε < k*(t+ε)) :
    ∃ (T : Finset (Fin n)) (x : Word n), n < d+k+T.card ∧
      ∀ i ∈ T, |direct u v x i| ≤ t ∧ 2*γ-t ≤ correction h x i := by
  obtain ⟨S,x,cs,mass,_,_⟩ := near ok cap lo le
  obtain ⟨T,_,sz,a⟩ := select ok cap lo cs mass tol cut
  exact ⟨T,x,sz,a⟩

theorem example501 {a : Fin 1000 → Vec 501} {b : Word 1000 → Vec 501}
    {g : Fin 1000 → Word 1000 → Vec 501}
    (ok : robust 1 a b g) (cap : Cap (201/100) g) :
    ∃ (T : Finset (Fin 1000)) (x : Word 1000), 452 ≤ T.card ∧
      ∀ i ∈ T, |direct a b x i| ≤ 1/5 ∧ 9/5 ≤ correction g x i := by
  have p : Cap (2*1+1/100) g := by norm_num; exact cap
  obtain ⟨T,x,sz,h⟩ := count ok p (by norm_num) (by decide) (t:=1/5) (k:=48)
    (by norm_num) (by norm_num)
  refine ⟨T,x,by omega,?_⟩
  intro i hi
  exact ⟨(h i hi).1,by linarith [(h i hi).2]⟩

end DeepThought.NearCap
