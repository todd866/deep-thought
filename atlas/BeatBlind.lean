import BeatReadout
namespace DeepThought.BeatBlind
open DeepThought.BeatBarrier DeepThought.BeatThermal DeepThought.BeatReadout Finset
open scoped Classical
noncomputable section
variable {n : ℕ}
abbrev Site (n : ℕ) := Fin n × Fin n
def bad (x : Grid n) := univ.filter fun p : Site n => x p.1 p.2 = true

private theorem rowBound {x : Grid n} (s : safe x) :
    (occupied x).card ≤ 1 ∨ (occupied x).card ≤ across x := by
  by_cases h : ∃ i, full (x i)
  · obtain ⟨i,f⟩ := h
    left
    apply le_trans (b := ({i} : Finset (Fin n)).card) (card_le_card ?_) (by simp)
    intro j hj
    obtain ⟨k,hk⟩ := (mem_filter.mp hj).2
    apply mem_singleton.mpr
    by_contra ne
    simp [s i f j ne k] at hk
  right
  calc
    _ = ∑ _i ∈ occupied x, 1 := by simp
    _ ≤ ∑ i ∈ occupied x, (cuts (x i)).card := by
      apply sum_le_sum
      intro i hi
      obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
      by_contra! small
      exact h ⟨i,fun k => (flat (by omega) k j).trans hj⟩
    _ ≤ across x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem quarter (hn : 4 ≤ n) {x : Grid n} (h : region x) :
    4 * (bad x).card ≤ n*n := by
  have sub : bad x ⊆ occupied x ×ˢ occupied (tr x) := by
    intro p hp
    have m := (mem_filter.mp hp).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,p.2,m⟩,
      mem_filter.mpr ⟨mem_univ _,p.1,m⟩⟩
  have b := card_le_card sub
  rw [card_product] at b
  have cap (y : Grid n) : (occupied y).card ≤ n := by
    simpa using card_le_univ (occupied y)
  have small : 4*n ≤ n*n := Nat.mul_le_mul_right n hn
  rcases rowBound h.2.1 with r|r
  · have a := Nat.mul_le_mul r (cap (tr x)); simp only [one_mul] at a; omega
  rcases rowBound h.2.2 with c|c
  · have a := Nat.mul_le_mul (cap x) c; simp only [mul_one] at a; omega
  have l := h.1
  unfold energy at l
  have z : (occupied x).card + (occupied (tr x)).card ≤ n := by omega
  have sq := Nat.mul_le_mul z z
  zify at b sq ⊢
  nlinarith [sq_nonneg ((occupied x).card - (occupied (tr x)).card : ℤ)]

/-- Counts length-t strings over four symbols with at least k occurrences
of the one distinguished symbol. -/
def tailCount : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | t+1, k => tailCount t (k-1) + 3 * tailCount t k

theorem decreasing (t : ℕ) : Antitone (tailCount t) := by
  induction t with
  | zero =>
    intro a b h
    simp only [tailCount]; split_ifs <;> omega
  | succ t ih =>
    intro a b h
    simp only [tailCount]
    exact Nat.add_le_add (ih (Nat.sub_le_sub_right h 1)) (Nat.mul_le_mul_left 3 (ih h))

/-- Histories are newest first. A schedule sees all past sites before
choosing the current error pattern. It cannot see the current site. -/
def failures (s : List (Site n) → Grid n) : ℕ → List (Site n) → ℕ → ℕ
  | 0, _, k => if k = 0 then 1 else 0
  | t+1, hist, k => ∑ p : Site n,
      failures s t (p :: hist) (if p ∈ bad (s hist) then k-1 else k)

theorem blindBound (hn : 4 ≤ n) (s : List (Site n) → Grid n)
    (legal : ∀ h, region (s h)) (t : ℕ) (hist : List (Site n)) (k : ℕ) :
    4^t * failures s t hist k ≤ (n*n)^t * tailCount t k := by
  induction t generalizing hist k with
  | zero => simp [failures,tailCount]
  | succ t ih =>
    let B := bad (s hist)
    let a := tailCount t (k-1)
    let b := tailCount t k
    have ab : b ≤ a := decreasing t (Nat.sub_le k 1)
    have q : 4 * B.card ≤ n*n := quarter hn (legal hist)
    have eq : B.card + Bᶜ.card = n*n := by rw [card_add_card_compl]; simp [Site]
    have mix : 4 * (B.card * a + Bᶜ.card * b) ≤ n*n * (a + 3*b) := by
      nlinarith [Nat.mul_le_mul_right b eq.le, Nat.mul_le_mul_right b eq.ge,
        Nat.mul_le_mul_right (a-b) q,Nat.sub_add_cancel ab,
        Nat.mul_sub_left_distrib (4*B.card) a b,Nat.mul_sub_left_distrib (n*n) a b]
    rw [failures,pow_succ',mul_assoc,mul_sum]
    calc
      _ ≤ 4 * ∑ p : Site n, (n*n)^t * (if p ∈ B then a else b) := by
        apply Nat.mul_le_mul_left
        apply sum_le_sum
        intro p _
        by_cases m : p ∈ B
        · simpa only [B,m,ite_true,a] using ih (p :: hist) (k-1)
        · simpa only [B,m,ite_false,b] using ih (p :: hist) k
      _ = 4 * ((n*n)^t * (B.card*a + Bᶜ.card*b)) := by
        rw [← mul_sum,← sum_add_sum_compl B]
        have yes : (∑ p ∈ B, if p ∈ B then a else b) = B.card * a := by
          calc
            _ = ∑ _p ∈ B, a := sum_congr rfl fun p hp => ite_eq_left hp
            _ = _ := by simp
        have no : (∑ p ∈ Bᶜ, if p ∈ B then a else b) = Bᶜ.card * b := by
          calc
            _ = ∑ _p ∈ Bᶜ, b := sum_congr rfl fun p hp => ite_eq_right (mem_compl.mp hp)
            _ = _ := by simp
        rw [yes,no]
      _ ≤ _ := by
        rw [tailCount,pow_succ]
        change _ ≤ (n*n)^t * (n*n) * (a + 3*b)
        nlinarith [Nat.mul_le_mul_left ((n*n)^t) mix]

theorem nineteen (hn : 4 ≤ n) (s : List (Site n) → Grid n)
    (legal : ∀ h, region (s h)) :
    100 * failures s 19 [] 10 < (n*n)^19 := by
  have a := blindBound hn s legal 19 [] 10
  have b : 100 * tailCount 19 10 < 4^19 := by decide +kernel
  have u : 0 < (n*n)^19 := by positivity
  have c := Nat.mul_lt_mul_of_pos_left b u
  apply Nat.lt_of_mul_lt_mul_left (a := 4^19)
  nlinarith
/-- A complete stripe is permitted on the four-by-four sheet. -/
def stripe : Grid 4 := fun i _ => decide (i = 0)

theorem stripeLegal : region stripe ∧ (bad stripe).card = 4 := by
  unfold region readsZero safe full
  decide +kernel

theorem sharp (t k : ℕ) (hist : List (Site 4)) :
    failures (fun _ => stripe) t hist k = 4^t * tailCount t k := by
  induction t generalizing hist k with
  | zero => simp [failures,tailCount]
  | succ t ih =>
    have y := stripeLegal.2
    have z : (bad stripe)ᶜ.card = 12 := by decide +kernel
    rw [failures,← sum_add_sum_compl (bad stripe)]
    have a : (∑ p ∈ bad stripe, failures (fun _ => stripe) t (p :: hist)
        (if p ∈ bad stripe then k-1 else k)) = 4 * (4^t * tailCount t (k-1)) := by
      calc
        _ = ∑ _p ∈ bad stripe, 4^t * tailCount t (k-1) := by
          apply sum_congr rfl; intro p hp; rw [ite_eq_left hp,ih]
        _ = _ := by simp [y]
    have b : (∑ p ∈ (bad stripe)ᶜ, failures (fun _ => stripe) t (p :: hist)
        (if p ∈ bad stripe then k-1 else k)) = 12 * (4^t * tailCount t k) := by
      calc
        _ = ∑ _p ∈ (bad stripe)ᶜ, 4^t * tailCount t k := by
          apply sum_congr rfl; intro p hp; rw [ite_eq_right (mem_compl.mp hp),ih]
        _ = _ := by rw [sum_const,z,smul_eq_mul]
    rw [a,b,tailCount,pow_succ]
    ring

theorem seventeenFails :
    (4*4)^17 < 100 * failures (fun _ => stripe) 17 [] 9 := by
  rw [sharp]
  decide +kernel
end
end DeepThought.BeatBlind
