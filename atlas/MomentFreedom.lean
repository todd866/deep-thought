import MomentCube
noncomputable section
namespace DeepThought.MomentFreedom
open AlignedTail EchoMoments MomentWidth MomentCube Finset Filter Topology

def W (n j : ℕ) := x j * poly n (x j)
def H (n L : ℕ) := ∑ j ∈ range L, W n j
def tail (n L : ℕ) (c : ℕ → ℝ) := ∑' j, W n (j+L)*c (j+L)

def Free (n L : ℕ) (f : ℕ → ℝ) :=
  ∀ b, bounded b → ∃ c, bounded c ∧ (∀ j ≤ n, moment c j = f j) ∧ ∀ j ≥ L, c j = b j

theorem part (n L : ℕ) {c : ℕ → ℝ} (hc : bounded c) :
    (∑ j ∈ range L, W n j*c j) + tail n L c = row n c := by
  exact ((weights n hc).summable.sum_add_tsum_nat_add L).trans (weights n hc).tsum_eq

theorem rest (n L : ℕ) : HasSum (fun j => W n (j+L)) (M n-H n L) := by
  have g : HasSum (W n) (M n) := mass n
  have u := (summable_nat_add_iff (f:=W n) L).mpr g.summable
  have e := (g.summable.sum_add_tsum_nat_add L).trans g.tsum_eq
  rw [← e]
  unfold H
  rw [add_sub_cancel_left]
  exact u.hasSum

theorem tailBound (n L : ℕ) {b : ℕ → ℝ} (hb : bounded b) :
    |tail n L b| ≤ M n-H n L := by
  rw [← Real.norm_eq_abs]
  have s := (summable_nat_add_iff (f:=fun j => W n j*b j) L).mpr (weights n hb).summable
  apply s.hasSum.norm_le_of_bounded (rest n L)
  intro j
  have hp : 0 ≤ W n (j+L) := mul_nonneg (positive _).le (sign _ _)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hp]
  exact mul_le_of_le_one_right hp (hb _)

theorem headBound (n L : ℕ) {c : ℕ → ℝ} (hc : bounded c) :
    |∑ j ∈ range L, W n j*c j| ≤ H n L := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  have hp : 0 ≤ W n j := mul_nonneg (positive _).le (sign _ _)
  rw [abs_mul,abs_of_nonneg hp]
  exact mul_le_of_le_one_right hp (hc _)

theorem need {n L : ℕ} {f : ℕ → ℝ} (h : Free n L f) :
    |elim n f 0| + 2*(M n - H n L) ≤ M n := by
  have side (s : ℝ) (hs : |s| ≤ 1) : |elim n f 0 - (M n-H n L)*s| ≤ H n L := by
    obtain ⟨c,hc,e,fix⟩ := h (fun _ => s) (fun _ => hs)
    have eq (k m : ℕ) (hk : k+m ≤ n) : elim k (moment c) m = elim k f m := by
      induction k generalizing m with
      | zero => exact e m (by omega)
      | succ k ih => rw [elim,elim,ih m (by omega),ih (m+1) (by omega)]
    have u : tail n L c = (M n-H n L)*s := by
      apply HasSum.tsum_eq
      apply ((rest n L).mul_right s).congr_fun
      intro j; rw [fix _ (by omega)]
    have p := part n L hc
    rw [row,eq n 0 (by omega),u] at p
    rw [← p,add_sub_cancel_right]
    exact headBound n L hc
  exact (abs_le.mp (side 1 (by norm_num))).elim fun a _ => by
    have b := (abs_le.mp (side (-1) (by norm_num))).2
    rw [← le_sub_iff_add_le]
    exact abs_le.mpr (by constructor <;> linarith)

theorem enough {n L : ℕ} {f : ℕ → ℝ} (h : ∀ i ≤ n, |f i| ≤ radius n)
    (hl : n < L) (slack : |elim n f 0| + 2*(M n - H n L) ≤ M n) : Free n L f := by
  intro b hb
  have hp : 0 < H n L := by linarith [mp n,abs_nonneg (elim n f 0)]
  let t := (elim n f 0 - tail n L b)/H n L
  have ht : |t| ≤ 1 := by
    unfold t
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    apply (abs_sub _ _).trans
    linarith [tailBound n L hb]
  let seed := fun j => if j < L then t else b j
  have hs : bounded seed := by
    intro j; unfold seed; split
    · exact ht
    · exact hb j
  have base : row n seed = elim n f 0 := by
    have a : tail n L seed = tail n L b := by
      apply tsum_congr
      intro j; simp [seed]
    have u : ∑ j ∈ range L, W n j*seed j = H n L*t := by
      rw [H,sum_mul]
      apply sum_congr rfl
      intro j hj
      simp [seed,mem_range.mp hj]
    rw [← part n L hs,u,a,show H n L*t = elim n f 0 - tail n L b from mul_div_cancel₀ _ hp.ne']
    ring
  obtain ⟨c,hc,e,_,fix⟩ := rowsFrom n h hs base 0 (Nat.zero_le _)
  refine ⟨c,hc,fun j hj => restore (f:=moment c) (g:=f) n
    (fun k hk => e k (Nat.zero_le _) hk) j 0 (by omega),?_⟩
  intro j hj
  rw [fix j (by omega)]
  simp [seed,not_lt.mpr hj]

theorem criterion (n L : ℕ) {f : ℕ → ℝ} (h : ∀ i ≤ n, |f i| ≤ radius n) :
    Free n L f ↔ |elim n f 0| + 2*(M n-H n L) ≤ M n := by
  refine ⟨need,fun s => enough h ?_ s⟩
  by_contra! le
  have z : H n L = 0 := by
    apply sum_eq_zero
    intro i hi
    have lt := mem_range.mp hi
    simp [W,zeroAt n i (by omega)]
  linarith [mp n,abs_nonneg (elim n f 0)]

theorem partialMass (n L : ℕ) : H n L = poly (n+1) (x L)/(1-x (n+1)) := by
  have p : 0 < 1-x (n+1) := by linarith [small n]
  rw [H,eq_div_iff p.ne',mul_comm,mul_sum]
  simp only [W,← increment]
  rw [sum_range_sub (fun i => poly (n+1) (x i)),zeroAt (n+1) 0 (by omega),sub_zero]

theorem eventualFreedom (n : ℕ) {f : ℕ → ℝ} (h : ∀ i ≤ n, |f i| ≤ radius n) :
    (∃ L, Free n L f) ↔ |elim n f 0| < M n := by
  constructor
  · rintro ⟨L,free⟩
    have p : 0 < W n (n+L) := by
      apply mul_pos (positive _)
      rw [product]
      apply prod_pos
      intro i hi
      have u := mem_range.mp hi
      exact sub_pos.mpr (pow_right_strictAnti₀ (by norm_num : (0:ℝ)<1/25)
        (by norm_num : (1:ℝ)/25<1) (show i < n+L by omega))
    have e := (rest n L).summable.le_tsum n (fun i _ => mul_nonneg (positive _).le (sign n _))
    rw [(rest n L).tsum_eq] at e
    linarith [need free]
  · intro slack
    have lim : Tendsto (H n) atTop (𝓝 (M n)) := (mass n).tendsto_sum_nat
    obtain ⟨L,hL⟩ := (lim.eventually (lt_mem_nhds (show (M n + |elim n f 0|)/2 < M n by linarith))).exists
    exact ⟨L,(criterion n L h).mpr (by linarith)⟩

theorem saturation {f : ℕ → ℝ} (n m : ℕ) (r s : ℝ) (hs : |s| = 1)
    (h : ∀ i, m ≤ i → i ≤ m+n → |f i| ≤ r)
    (eq : s * elim n f m = poly n (-1)*r) :
    ∀ i ≤ n, f (m+i) = (-1:ℝ)^i * (s*r) := by
  induction n generalizing m s with
  | zero =>
    intro i hi
    have z : s*s = 1 := by rw [← sq,← sq_abs,hs]; norm_num
    simp only [elim,poly,one_mul] at eq
    rw [show i=0 by omega,add_zero,pow_zero,one_mul,← eq,← mul_assoc,z,one_mul]
  | succ n ih =>
    have a : s * elim n f m ≤ poly n (-1)*r := by
      apply (le_abs_self _).trans
      rw [abs_mul,hs,one_mul]
      exact size n m r f (by intros; apply h <;> omega)
    have b : -s * elim n f (m+1) ≤ poly n (-1)*r := by
      apply (le_abs_self _).trans
      rw [abs_mul,abs_neg,hs,one_mul]
      exact size n (m+1) r f (by intros; apply h <;> omega)
    rw [elim,poly] at eq
    have u : s * elim n f m = poly n (-1)*r := by
      apply le_antisymm a
      apply le_of_mul_le_mul_left _ (positive n)
      linarith
    have v : -s * elim n f (m+1) = poly n (-1)*r := by
      linarith [congrArg (fun y => x n*y) u]
    intro i hi
    cases i with
    | zero => exact ih m s hs (by intros; apply h <;> omega) u 0 (Nat.zero_le _)
    | succ i =>
      rw [show m+(i+1) = m+1+i by omega,
        ih (m+1) (-s) (by rwa [abs_neg]) (by intros; apply h <;> omega) v i (by omega),pow_succ]
      ring

theorem exceptCorners (n : ℕ) {f : ℕ → ℝ} (h : ∀ i ≤ n, |f i| ≤ radius n) :
    (∃ L, Free n L f) ↔
      ¬ ∃ s : ℝ, |s| = 1 ∧ ∀ i ≤ n, f i = (-1:ℝ)^i*(s*radius n) := by
  have q : 0 < poly n (-1) := by
    rw [product]; exact prod_pos (fun i _ => by linarith [positive i])
  have r : poly n (-1)*radius n = M n := by
    have a : radius n = M n / poly n (-1) := by
      unfold radius M
      rw [constantTerm,product]
      simp [add_comm]
    rw [a,mul_div_cancel₀ _ q.ne']
  rw [eventualFreedom n h]
  constructor
  · rintro lt ⟨s,hs,e⟩
    have a := alternating n 0 (s*radius n) f (by intro i _ hi; apply e; omega)
    rw [pow_zero,one_mul,mul_left_comm,r] at a
    rw [a,abs_mul,hs,one_mul,abs_of_pos (mp n)] at lt
    exact lt_irrefl _ lt
  · intro ne
    by_contra! ge
    have a := le_antisymm (budget n h n le_rfl) ge
    apply ne
    obtain ⟨s,hs,e⟩ : ∃ s : ℝ, |s| = 1 ∧ s*elim n f 0 = M n := by
      rcases le_total 0 (elim n f 0) with p|p
      · exact ⟨1,by norm_num,by rwa [one_mul,← abs_of_nonneg p]⟩
      · exact ⟨-1,by norm_num,by rwa [neg_one_mul,← abs_of_nonpos p]⟩
    refine ⟨s,hs,?_⟩
    simpa using saturation (f:=f) n 0 (radius n) s hs
      (by intro i _ hi; apply h; omega) (e.trans r.symm)

theorem dichotomy (n : ℕ) {f : ℕ → ℝ} (h : ∀ i ≤ n, |f i| ≤ radius n) :
    (∃! c, bounded c ∧ ∀ i ≤ n, moment c i = f i) ↔ ¬ ∃ L, Free n L f := by
  constructor
  · rintro ⟨c,_,uniq⟩ ⟨L,free⟩
    obtain ⟨a,ha,u,ta⟩ := free (fun _ => 0) (by intro i; norm_num)
    obtain ⟨b,hb,v,tb⟩ := free (fun _ => 1) (by intro i; norm_num)
    have e := congrFun ((uniq a ⟨ha,u⟩).trans (uniq b ⟨hb,v⟩).symm) L
    rw [ta L le_rfl,tb L le_rfl] at e
    exact zero_ne_one e
  · rw [exceptCorners n h,not_not]
    rintro ⟨s,hs,e⟩
    have ss : s*s = 1 := by rw [← sq,← sq_abs,hs]; norm_num
    have act {c : ℕ → ℝ} (hc : bounded c) (u : ∀ i ≤ n, moment c i = f i) :
        bounded (fun j => s*c j) ∧
        ∀ i ≤ n, moment (fun j => s*c j) i = (-1:ℝ)^i*radius n := by
      constructor
      · intro j
        rw [abs_mul,hs,one_mul]
        exact hc j
      intro i hi
      have a : moment (fun j => s*c j) i = s*moment c i := by
        unfold moment
        rw [← tsum_mul_left]
        apply tsum_congr
        intro j; ring
      rw [a,u i hi,e i hi]
      linear_combination ((-1:ℝ)^i*radius n)*ss
    obtain ⟨c,hc,u,_⟩ := solve n h
    refine ⟨c,⟨hc,u⟩,?_⟩
    rintro b ⟨hb,v⟩
    have same := uniqueCorner n (act hb v).1 (act hc u).1 (act hb v).2 (act hc u).2
    funext j
    exact mul_left_cancel₀ (by intro z; simp [z] at hs : s ≠ 0) (congrFun same j)

end DeepThought.MomentFreedom
