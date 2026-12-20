import MomentWidth
noncomputable section
namespace DeepThought.MomentCube
open AlignedTail EchoMoments MomentWidth Finset

def M (k : ℕ) := poly (k+1) 0 / (1-x (k+1))
def D (k : ℕ) := x k * poly k (x k)

theorem small (k : ℕ) : x (k+1) ≤ 1/25 := by
  exact pow_le_of_le_one (by norm_num : (0:ℝ) ≤ 1/25) (by norm_num) (by omega)

theorem mp (k : ℕ) : 0 < M k :=
  div_pos (by rw [constantTerm]; apply positive) (by linarith [small k])

theorem drop (k : ℕ) : M (k+1) ≤ M k / 24 := by
  have a : poly (k+1) 0 ≤ M k := by
    have t := div_mul_cancel₀ (poly (k+1) 0) (by linarith [small k] : 1-x (k+1) ≠ 0)
    change M k * (1-x (k+1)) = _ at t
    nlinarith [mp k,positive (k+1)]
  have b : 0 < poly (k+1) 0 := by rw [constantTerm]; apply positive
  unfold M at ⊢
  rw [div_le_iff₀ (by linarith [small (k+1)] : 0 < 1-x (k+1+1)),poly,sub_zero]
  change _ ≤ M k / 24 * _
  nlinarith [mul_le_mul_of_nonneg_left (small k) b.le,
    mul_le_mul_of_nonneg_left (small (k+1)) (mp k).le,mp k]

theorem diagonal (k : ℕ) : 23*M k/24 ≤ D k := by
  have p (i : ℕ) : (23+x i)/24 * poly i 0 ≤ poly i (x i) := by
    induction i with
    | zero => norm_num [x,poly]
    | succ i ih =>
      have a : 0 < poly i 0 := by rw [constantTerm]; apply positive
      have b : x i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have e : x (i+1) = x i/25 := by unfold x; rw [pow_succ]; ring
      rw [e,scale,poly,sub_zero]
      have z : 0 ≤ (1-x i/25)*x i := mul_nonneg (by linarith) (positive i).le
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih z)
      have t := mul_nonneg (mul_nonneg (sub_nonneg.mpr b) (sq_nonneg (x i))) a.le
      linarith
  have h := p (k+1)
  have e : x (k+1) = x k/25 := by unfold x; rw [pow_succ]; ring
  have eq : poly (k+1) (x (k+1)) = (1-x (k+1))*D k := by
    rw [e,scale,D,mul_assoc]
  rw [eq] at h
  have a : 0 < poly (k+1) 0 := by rw [constantTerm]; apply positive
  unfold M
  rw [← mul_div_assoc,div_right_comm,div_le_iff₀ (by linarith [small k] : 0 < 1-x (k+1))]
  nlinarith [positive (k+1)]

theorem size (k m : ℕ) (r : ℝ) (f : ℕ → ℝ)
    (h : ∀ i, m ≤ i → i ≤ m+k → |f i| ≤ r) :
    |elim k f m| ≤ poly k (-1) * r := by
  induction k generalizing m with
  | zero => simpa [poly,elim] using h m (by omega) (by omega)
  | succ k ih =>
    rw [elim,poly]
    apply le_trans (abs_sub _ _)
    rw [abs_mul,abs_of_pos (positive _)]
    have a := ih m (by intros; apply h <;> omega)
    have b := ih (m+1) (by intros; apply h <;> omega)
    linarith [mul_le_mul_of_nonneg_left a (positive k).le]

theorem budget (n : ℕ) {f : ℕ → ℝ} (h : ∀ i ≤ n, |f i| ≤ radius n) :
    ∀ k ≤ n, |elim k f 0| ≤ M n := by
  have q (i : ℕ) : 0 < poly i (-1) := by
    rw [product]
    exact prod_pos (fun j _ => by linarith [positive j])
  have mono : Monotone (fun i => poly i (-1)) := by
    apply monotone_nat_of_le_succ
    intro i
    change poly i (-1) ≤ poly (i+1) (-1)
    rw [poly]; nlinarith [q i,positive i]
  have r : radius n = M n / poly n (-1) := by
    unfold radius M
    rw [constantTerm,product]
    simp [add_comm]
  intro k hk
  apply le_trans (size k 0 (radius n) f (by intros; apply h; omega))
  rw [r]
  exact (mul_le_mul_of_nonneg_right (mono hk) (div_nonneg (mp n).le (q n).le)).trans
    (le_of_eq (mul_div_cancel₀ _ (q n).ne'))

def row (k : ℕ) (c : ℕ → ℝ) := elim k (moment c) 0

theorem weights (k : ℕ) {c : ℕ → ℝ} (hc : bounded c) :
    HasSum (fun j => x j * poly k (x j) * c j) (row k c) := by
  simpa only [row,zero_add,pow_one] using reduce hc k 0

theorem residual (k : ℕ) {c : ℕ → ℝ} (hc : bounded c) :
    |row k c - D k*c k| ≤ M k - D k := by
  rw [← Real.norm_eq_abs]
  apply ((weights k hc).sub (hasSum_ite_eq k (D k*c k))).norm_le_of_bounded
    ((mass k).sub (hasSum_ite_eq k (D k)))
  intro j
  by_cases e : j = k
  · simp [e,D]
  · simp only [ite_eq_right e,sub_zero,Real.norm_eq_abs,abs_mul,
        abs_of_nonneg (mul_nonneg (positive j).le (sign k j))]
    exact mul_le_of_le_one_right (mul_nonneg (positive j).le (sign k j)) (hc j)

theorem update (k : ℕ) {c : ℕ → ℝ} (hc : bounded c) (y : ℝ) (hy : |y| ≤ M k/24) :
    ∃ b, bounded b ∧ row k b = y ∧ |b k| ≤ 2/23 ∧
      (∀ j, j ≠ k → b j = c j) ∧ ∀ l > k, row l b = row l c := by
  let v := (y - (row k c - D k*c k))/D k
  have pd : 0 < D k := by linarith [diagonal k,mp k]
  have hv : |v| ≤ 2/23 := by
    unfold v
    rw [abs_div,abs_of_pos pd,div_le_iff₀ pd]
    apply le_trans (abs_sub _ _)
    linarith [diagonal k,residual k hc]
  let b := fun j => if j = k then v else c j
  have hb : bounded b := by
    intro j
    unfold b
    split
    · linarith
    · exact hc _
  refine ⟨b,hb,?_,by simpa [b] using hv,fun j hj => ite_eq_right hj,?_⟩
  · have u : row k b = row k c + D k*(v-c k) := by
      apply (weights k hb).unique
      apply ((weights k hc).add (hasSum_ite_eq k (D k*(v-c k)))).congr_fun
      intro j
      by_cases e : j = k
      · simp only [e,b,ite_true,D]; ring
      · simp [b,e]
    rw [u,mul_sub,show D k*v = y - (row k c - D k*c k) from mul_div_cancel₀ _ pd.ne']
    ring
  · intro l hl
    apply (weights l hb).unique
    apply (weights l hc).congr_fun
    intro j
    by_cases e : j = k
    · simp [e,zeroAt l k hl]
    · simp [b,e]

theorem rowsFrom (n : ℕ) {f : ℕ → ℝ} (h : ∀ i ≤ n, |f i| ≤ radius n)
    {seed : ℕ → ℝ} (hs : bounded seed) (first : row n seed = elim n f 0)
    (k : ℕ) (hk : k ≤ n) :
    ∃ c, bounded c ∧ (∀ j, k ≤ j → j ≤ n → row j c = elim j f 0) ∧
      (∀ j, k ≤ j → j < n → |c j| ≤ 2/23) ∧ (∀ j ≥ n, c j = seed j) := by
  have mono : Antitone M := by
    apply antitone_nat_of_succ_le
    intro i; linarith [drop i,mp i]
  induction hk using Nat.decreasingInduction with
  | self =>
    refine ⟨seed,hs,?_,by intros; omega,by intros; rfl⟩
    intro j hj hn
    simpa [show j = n by omega] using first
  | of_succ k hk ih =>
    obtain ⟨c,hc,eq,smallC,tail⟩ := ih
    have hy : |elim k f 0| ≤ M k/24 :=
      (budget n h k hk.le).trans ((mono (show k+1 ≤ n from hk)).trans (drop k))
    obtain ⟨b,hb,e,v,keep,same⟩ := update k hc _ hy
    refine ⟨b,hb,?_,?_,?_⟩
    · intro j hj hn
      rcases hj.eq_or_lt with rfl|lt
      · exact e
      · exact (same j lt).trans (eq j lt hn)
    · intro j hj hn
      rcases hj.eq_or_lt with rfl|lt
      · exact v
      · rw [keep j lt.ne']; exact smallC j lt hn
    · intro j hj
      rw [keep j (by omega),tail j hj]

theorem rows (n : ℕ) {f : ℕ → ℝ} (h : ∀ i ≤ n, |f i| ≤ radius n)
    (k : ℕ) (hk : k ≤ n) :
    ∃ c, bounded c ∧ (∀ j, k ≤ j → j ≤ n → row j c = elim j f 0) ∧
      (∀ j, k ≤ j → j < n → |c j| ≤ 2/23) ∧ (∀ j ≥ n, c j = c n) := by
  let t := elim n f 0 / M n
  have ht : |t| ≤ 1 := by
    unfold t
    rw [abs_div,abs_of_pos (mp n),div_le_iff₀ (mp n),one_mul]
    exact budget n h n le_rfl
  have first : row n (fun _ => t) = elim n f 0 := by
    have u := (weights n (c:=fun _ => t) (fun _ => ht)).unique ((mass n).mul_right t)
    exact u.trans (mul_div_cancel₀ _ (mp n).ne')
  obtain ⟨c,hc,e,v,u⟩ := rowsFrom n h (fun _ => ht) first k hk
  exact ⟨c,hc,e,v,fun j hj => (u j hj).trans (u n le_rfl).symm⟩

theorem restore {f g : ℕ → ℝ} (n : ℕ)
    (h : ∀ k ≤ n, elim k f 0 = elim k g 0) (j k : ℕ) (hj : j+k ≤ n) :
    elim k f j = elim k g j := by
  induction j generalizing k with
  | zero => exact h k (by omega)
  | succ j ih =>
    have a := ih (k+1) (by omega)
    rw [elim,elim,ih k (by omega)] at a
    linarith

theorem solve (n : ℕ) {f : ℕ → ℝ} (h : ∀ i ≤ n, |f i| ≤ radius n) :
    ∃ c, bounded c ∧ (∀ j ≤ n, moment c j = f j) ∧
      (∀ j < n, |c j| ≤ 2/23) ∧ (∀ j ≥ n, c j = c n) := by
  obtain ⟨c,hc,e,v,t⟩ := rows n h 0 (Nat.zero_le _)
  exact ⟨c,hc,fun j hj => restore (f:=moment c) (g:=f) n
    (fun k hk => e k (Nat.zero_le _) hk) j 0 (by omega),fun j => v j (Nat.zero_le _),t⟩

theorem exactRadius (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (∀ f : ℕ → ℝ, (∀ i ≤ n, |f i| ≤ r) →
      ∃ c, bounded c ∧ ∀ i ≤ n, moment c i = f i) ↔ r ≤ radius n := by
  constructor
  · intro hit
    obtain ⟨c,hc,e⟩ := hit (fun i => (-1:ℝ)^i*r)
      (fun i _ => by simp [abs_mul,abs_pow,abs_of_nonneg hr])
    exact upper n r hc e
  · intro le f h
    obtain ⟨c,hc,e,_⟩ := solve n (f:=f) (fun i hi => (h i hi).trans le)
    exact ⟨c,hc,e⟩

/-- An extremal record fixes every mode in the infinite tail. -/
theorem forced (n : ℕ) {c : ℕ → ℝ} (hc : bounded c)
    (hit : ∀ j ≤ n, moment c j = (-1:ℝ)^j * radius n) : ∀ j ≥ n, c j = 1 := by
  have full : row n c = M n := by
    have q : 0 < poly n (-1) := by
      rw [product]; exact prod_pos (fun i _ => by linarith [positive i])
    have r : radius n = M n / poly n (-1) := by
      unfold radius M
      rw [constantTerm,product]
      simp [add_comm]
    unfold row
    rw [alternating n 0 (radius n) _ (by intro i _ h; apply hit; omega),pow_zero,
      one_mul,r,mul_div_cancel₀ _ q.ne']
  have neg (i : ℕ) : 0 ≤ x i * poly n (x i) - x i * poly n (x i) * c i :=
    sub_nonneg.mpr (mul_le_of_le_one_right (mul_nonneg (positive i).le (sign n i))
      (abs_le.mp (hc i)).2)
  intro j hj
  have ht := (mass n).sub (weights n hc)
  have atj := ht.summable.le_tsum j (fun i _ => neg i)
  rw [ht.tsum_eq,full,show poly (n+1) 0 / (1-x (n+1)) = M n from rfl,sub_self] at atj
  have hp : 0 < poly n (x j) := by
    rw [product]
    apply prod_pos
    intro i hi
    have h := mem_range.mp hi
    exact sub_pos.mpr (pow_right_strictAnti₀ (by norm_num : (0:ℝ)<1/25)
      (by norm_num : (1:ℝ)/25<1) (show i < j by omega))
  apply mul_left_cancel₀ (mul_pos (positive j) hp).ne'
  linarith [neg j]

theorem uniqueCorner (n : ℕ) {c b : ℕ → ℝ} (hc : bounded c) (hb : bounded b)
    (h : ∀ j ≤ n, moment c j = (-1:ℝ)^j * radius n)
    (g : ∀ j ≤ n, moment b j = (-1:ℝ)^j * radius n) : c = b := by
  have tail (j : ℕ) (hj : n ≤ j) : c j = b j :=
    (forced n hc h j hj).trans (forced n hb g j hj).symm
  have back (k : ℕ) (hk : k ≤ n) : ∀ j ≥ k, c j = b j := by
    induction hk using Nat.decreasingInduction with
    | self => exact tail
    | of_succ k hk ih =>
      intro j hj
      rcases hj.eq_or_lt with rfl|lt
      · have eq : row k c = row k b := by
          unfold row
          rw [alternating k 0 (radius n) _ (by intro i _ hi; apply h; omega),
              alternating k 0 (radius n) (moment b) (by intro i _ hi; apply g; omega)]
        have e := ((weights k hc).sub (weights k hb)).unique
          (hasSum_single k (by
            intro i hi
            by_cases u : i < k
            · simp [zeroAt k i u]
            · rw [ih i (by omega),sub_self]))
        rw [eq,sub_self] at e
        have hd : 0 < D k := by linarith [diagonal k,mp k]
        exact mul_left_cancel₀ hd.ne' (sub_eq_zero.mp e.symm)
      exact ih j lt
  exact funext fun j => back 0 (Nat.zero_le _) j (Nat.zero_le _)

end DeepThought.MomentCube
