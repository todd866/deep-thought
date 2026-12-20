import PairTilt
noncomputable section
namespace DeepThought.RowBudget
open CurvatureTable NormalBudget PairDistance SimplexCost ContextEnergy DimensionGap StrictBudget
variable {n d : ℕ} {γ δ w : ℝ} {u : Fin n → Vec d} {v : Word n → Vec d}
  {h : Fin n → Word n → Vec d}

def balance (γ : ℝ) (u : Fin n → Vec d) (v : Word n → Vec d) (i : Fin n) :=
  ∑ j, (P u v i j - γ)

theorem cheap (pos : 0 < γ) (ok : robust γ u v h)
    (S : Finset (Fin n)) (neg : ∀ i ∈ S, balance γ u v i < 0) : S.card ≤ d := by
  by_contra! big
  obtain ⟨z,out,⟨j,nz⟩,ann,nn⟩ := NormalBudget.kernel u S big
  obtain ⟨i,_,least⟩ := Finset.exists_min_image Finset.univ z ⟨j,Finset.mem_univ _⟩
  have zi : z i < 0 := by
    by_contra! ge
    have nonneg (k) := ge.trans (least k (Finset.mem_univ _))
    let t : Word n := fun _ => true
    have hp (k) : 0 < dot (u k) (v t) := by
      have a := ok k t
      simp only [t,ite_true,gauss] at a
      unfold t
      linarith [normNN (h k (fun _ => true))]
    have b := Finset.sum_pos' (s := Finset.univ) (fun k _ => mul_nonneg (nonneg k) (hp k).le)
      ⟨j,Finset.mem_univ _,mul_pos (lt_of_le_of_ne (nonneg j) (Ne.symm nz)) (hp j)⟩
    exact (ann (v t)).not_gt b
  have hi : i ∈ S := by by_contra a; exact zi.ne (out i a)
  have per (k) : z i * (P u v i k - γ) ≤ z k * dot (u k) (v (leaf i)) - z k * γ := by
    change _ ≤ z k * P u v i k - z k * γ
    rw [← mul_sub]
    by_cases e : i = k
    · subst k; exact le_rfl
    · exact mul_le_mul_of_nonneg_right (least k (Finset.mem_univ _)) (sub_nonneg.mpr (yes ok i k e))
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => per k)
  rw [Finset.sum_sub_distrib,ann,← Finset.sum_mul,← Finset.mul_sum] at b
  exact (mul_pos_of_neg_of_neg zi (neg i hi)).not_ge (b.trans (by linarith [mul_nonneg nn pos.le]))

theorem rowMin (ok : robust γ u v h) (i : Fin n) :
    P u v i i - γ ≤ balance γ u v i := by
  unfold balance
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun j hj =>
    sub_nonneg.mpr (yes ok i j (Ne.symm (Finset.mem_erase.mp hj).1)))

theorem pair (ok : robust γ u v h) (c : contractive u) (lo : 0 ≤ δ) (near : fits δ v)
    (i j : Fin n) (p : i ≠ j) :
    0 ≤ (balance γ u v i + δ) + (balance γ u v j + δ) := by
    have a := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (orient (leaf i) (leaf j)) (gap u v (leaf i) (leaf j))
    have b := (c _ _).trans (near i j p)
    have z : (∑ k, orient (leaf i) (leaf j) k * gap u v (leaf i) (leaf j) k)^2 ≤
        (2*δ)^2 := by
      rw [show (∑ k, orient (leaf i) (leaf j) k ^ 2) = 2 from two p] at a
      unfold gap at *
      linarith
    have r := le_of_sq_le_sq z (by positivity)
    simp only [direction,sub_mul,ite_mul,one_mul,zero_mul,Finset.sum_sub_distrib,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true] at r
    have l := yes ok i j p
    have m := yes ok j i (Ne.symm p)
    have x := rowMin ok i
    have y := rowMin ok j
    unfold P at l m x y
    unfold gap at r
    linarith

theorem sumPair (f : Fin n → ℝ) (S : Finset (Fin n)) (hs : 2 ≤ S.card)
    (p : ∀ i j, i ≠ j → 0 ≤ f i + f j) : 0 ≤ ∑ i ∈ S, f i := by
  have nn (i j) : 0 ≤ f i + f j - (if i = j then 2*f i else 0) := by
    split
    · next e => subst j; linarith
    · next e => simpa using p i j e
  have a := Finset.sum_nonneg (s:=S) (fun i _ => Finset.sum_nonneg (s:=S) (fun j _ => nn i j))
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq,
    Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at a
  have eq : (∑ i ∈ S, if i ∈ S then 2*f i else 0) = 2*∑ i ∈ S, f i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => ite_eq_left hi
  rw [eq] at a
  have b : (2:ℝ) ≤ S.card := by exact_mod_cast hs
  exact nonneg_of_mul_nonneg_right (show 0 ≤ (2*(S.card:ℝ)-2)*(∑ i ∈ S, f i) by linarith)
    (by linarith)

theorem floorSum (pos : 0 < γ) (ok : robust γ u v h) (c : contractive u)
    (lo : 0 ≤ δ) (near : fits δ v) {m : ℕ} (hd : d ≤ m) (hm : 2 ≤ m) (le : m ≤ n) :
    -(m:ℝ)*δ ≤ ∑ i, balance γ u v i := by
  let A := Finset.univ.filter (fun i => balance γ u v i < 0)
  have ca := cheap pos ok A (fun _ hi => (Finset.mem_filter.mp hi).2)
  obtain ⟨S,sub,_,card⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ A)
    (ca.trans hd) (by simpa using le)
  have a := sumPair (fun i => balance γ u v i + δ) S (by omega) (pair ok c lo near)
  rw [Finset.sum_add_distrib,Finset.sum_const,card,nsmul_eq_mul] at a
  exact le_trans (b:=∑ i ∈ S, balance γ u v i) (by linarith)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i hi out =>
      le_of_not_gt (fun lt => out (sub (Finset.mem_filter.mpr ⟨hi,lt⟩)))))

theorem weightedRow (ok : robust γ u v h) (c : contractive u) (pw : 0 ≤ w) (cap : w ≤ 2*δ)
    (a : ℝ) (i : Fin n) :
    n*(2*a*γ-a^2) + (2*(a-δ)+w)*balance γ u v i + 2*δ*a+(2*w-2*δ)*γ-δ^2 +
      (∑ j, (P u v i j - if i = j then a-δ else a)^2) ≤
      dot (v (leaf i)) (v (leaf i)) + w*cost h (leaf i) := by
  have k := c (v (leaf i)) (fun _ => 0)
  have norm : (∑ j, P u v i j ^ 2) ≤ dot (v (leaf i)) (v (leaf i)) := by
    simpa [P,dot,distSq,pow_two] using k
  have per (j) : (2*a*γ-a^2) + (2*(a-δ)+w)*(P u v i j-γ) +
      (if i = j then 2*δ*a+(2*w-2*δ)*γ-δ^2 else 0) +
      (P u v i j - if i = j then a-δ else a)^2 ≤
      P u v i j ^ 2 + w*dot (h j (leaf i)) (h j (leaf i)) := by
    by_cases e : i = j
    · subst j
      have r := ok i (leaf i)
      simp [leaf,gauss] at r
      simp only [ite_true,P]
      nlinarith [mul_le_mul_of_nonneg_left r pw]
    · simp only [ite_eq_right e]
      nlinarith [mul_nonneg pw (normNN (h j (leaf i))),
        mul_nonneg (sub_nonneg.mpr cap) (sub_nonneg.mpr (yes ok i j e))]
  have r := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => per j)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,← Finset.mul_sum] at r
  unfold cost balance
  linarith

theorem weightedShift (hn : 4 ≤ n) (pos : 0 < γ) (ok : robust γ u v h) (c : contractive u)
    (lo : 0 ≤ δ) (hi : δ ≤ 2*γ)
    (pw : 0 ≤ w) (cap : w ≤ 2*δ) (reg : δ ≤ γ+w/2) (near : fits δ v)
    {m : ℕ} (hd : d ≤ m) (hm : 2 ≤ m) (le : m ≤ n) {e : ℝ} (he : 0 ≤ e) :
    value n γ (γ-δ) w + ((n:ℝ)-m)*δ*(2*γ+w-δ) +
      2*e*(n-m:ℝ)*δ - (n:ℝ)^2*e^2 ≤ objective w v h := by
  let a := γ+e
  have pa : 0 < a := by unfold a; positivity
  have big : (4:ℝ) ≤ n := by exact_mod_cast hn
  have p : 0 ≤ (n:ℝ)*a^2 - 2*a*(a-(a-δ)) := by
    have l : δ ≤ 2*a := by unfold a; linarith
    nlinarith [mul_le_mul_of_nonneg_right big (sq_nonneg a),
      mul_le_mul_of_nonneg_left l pa.le]
  have err := rankError u v p
  have s := mul_le_mul_of_nonneg_left (floorSum pos ok c lo near hd hm le)
    (show 0 ≤ 2*(a-δ)+w by unfold a; linarith)
  have r := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => weightedRow ok c pw cap a i)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum] at r
  have dm : (d:ℝ) ≤ m := by exact_mod_cast hd
  unfold error at err
  unfold objective value total
  unfold a at err r s
  linarith [mul_le_mul_of_nonneg_right dm (sq_nonneg δ)]

theorem weightedBudget (hn : 4 ≤ n) (pos : 0 < γ) (lo : 0 < δ) (hi : δ ≤ 2*γ)
    (pw : 0 ≤ w) (cap : w ≤ 2*δ) (reg : δ ≤ γ+w/2)
    {k : ℕ} (kp : 1 ≤ k) (kle : k+2 ≤ n) :
    IsLeast (feasible n γ δ w (value n γ (γ-δ) w + k*δ*(2*γ+w-δ))) (n-k+1) := by
  constructor
  · have build (m : ℕ) :
        m+1 ∈ feasible (m+k) γ δ w (value (m+k) γ (γ-δ) w + k*δ*(2*γ+w-δ)) := by
      obtain ⟨a,b,g,ok,c,f,z⟩ := grouped m k kp lo.le hi w
      exact ⟨a,b,g,ok,c,f,z.le⟩
    have b := build (n-k)
    rw [Nat.sub_add_cancel (by omega : k ≤ n)] at b
    exact b
  · intro d hd
    obtain ⟨a,b,g,ok,c,f,z⟩ := hd
    by_contra! l
    have np : 0 < n := by omega
    have pk : 0 < k := by omega
    let e := (k:ℝ)*δ/(n:ℝ)^2
    have pe : 0 < e := by unfold e; positivity
    have r := weightedShift hn pos ok c lo.le hi pw cap reg f (m:=n-k) (by omega) (by omega) (by omega) pe.le
    rw [Nat.cast_sub (by omega : k ≤ n)] at r
    have iden : (n:ℝ)^2*e^2 = e*k*δ := by
      unfold e
      field_simp
    linarith [show 0 < e*k*δ by positivity]

theorem shiftedRow (ok : robust γ u v h) (c : contractive u) (lo : 0 ≤ δ)
    (a : ℝ) (i : Fin n) :
    n*(2*a*γ-a^2) + 2*a*balance γ u v i + 2*δ*(γ+a)-δ^2 +
      (∑ j, (P u v i j - if i = j then a-δ else a)^2) ≤
      dot (v (leaf i)) (v (leaf i)) + 2*δ*cost h (leaf i) := by
  have r := weightedRow ok c (show 0 ≤ 2*δ by linarith) le_rfl a i
  rw [show 2*(a-δ)+2*δ = 2*a by ring] at r
  linarith

theorem shifted (hn : 4 ≤ n) (pos : 0 < γ) (ok : robust γ u v h) (c : contractive u)
    (lo : 0 ≤ δ) (hi : δ ≤ 2*γ) (near : fits δ v)
    {m : ℕ} (hd : d ≤ m) (hm : 2 ≤ m) (le : m ≤ n) {e : ℝ} (he : 0 ≤ e) :
    value n γ (γ-δ) (2*δ) + ((n:ℝ)-m)*δ*(2*γ+δ) +
      2*e*(n-m:ℝ)*δ - (n:ℝ)^2*e^2 ≤ objective (2*δ) v h := by
  have loDouble : 0 ≤ 2*δ := by linarith
  have eq : 2*γ+δ = 2*γ+2*δ-δ := by ring
  rw [eq]
  exact weightedShift hn pos ok c lo hi loDouble le_rfl (by linarith) near hd hm le he

theorem exactBudget (hn : 4 ≤ n) (pos : 0 < γ) (lo : 0 < δ) (hi : δ ≤ 2*γ)
    {k : ℕ} (kp : 1 ≤ k) (kle : k+2 ≤ n) :
    IsLeast (feasible n γ δ (2*δ) (value n γ (γ-δ) (2*δ) + k*δ*(2*γ+δ))) (n-k+1) := by
  have loDouble : 0 ≤ 2*δ := by linarith
  have eq : 2*γ+δ = 2*γ+2*δ-δ := by ring
  rw [eq]
  exact weightedBudget hn pos lo hi loDouble le_rfl (by linarith) kp kle

theorem thousand : IsLeast (feasible 1000 1 (1/2) 1 1001000) 801 := by
  have a := exactBudget (n:=1000) (γ:=1) (δ:=1/2) (k:=200)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  norm_num [value] at a
  exact a

end DeepThought.RowBudget
