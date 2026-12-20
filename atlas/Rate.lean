import Trio
namespace DeepThought.Rate
open DeepThought.Trio DeepThought.SlipSchedule
noncomputable section

abbrev Grid (n : ℕ) := Fin n → Fin 5
def covers {n : ℕ} (x a : Grid n) := ∀ i, hit (x i) (a i).val

theorem coverCount {X : Type} [Fintype X] (P : X → X → Prop) [DecidableRel P]
    (b m : ℕ) (miss : ∀ x, Fintype.card {a // ¬ P x a} ≤ b)
    (small : Fintype.card X * b^m < Fintype.card X ^ m) :
    ∃ t : Fin m → X, ∀ x, ∃ j, P x (t j) := by
  classical
  by_contra! h
  choose x hx using h
  let f : (Fin m → X) → Σ y : X, Fin m → {a // ¬ P y a} :=
    fun t => ⟨x t, fun j => ⟨t j,hx t j⟩⟩
  have inj : Function.Injective f := by
    let g : (Σ y : X, Fin m → {a // ¬ P y a}) → Fin m → X :=
      fun s j => (s.2 j).val
    exact Function.LeftInverse.injective (g := g) (fun _ => rfl)
  apply small.not_ge
  have le := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_sigma] at le
  refine le.trans ?_
  calc
    _ ≤ ∑ _ : X, b^m := by
      apply Finset.sum_le_sum
      intro i _
      rw [Fintype.card_fun,Fintype.card_fin]
      exact Nat.pow_le_pow_left (miss i) _
    _ = _ := by simp

theorem half (a b d : ℕ) (ha : 0 < a) (hd : a ≤ d*b) :
    2*a^d ≤ (a+b)^d := by
  have aux (k : ℕ) : (a+k*b)*a^k ≤ a*(a+b)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,pow_succ]
      calc
        _ ≤ (a+k*b)*a^k*(a+b) := by
          nlinarith [Nat.zero_le (k*b*b*a^k)]
        _ ≤ _ := by rw [← mul_assoc a]; exact Nat.mul_le_mul_right _ ih
  apply Nat.le_of_mul_le_mul_left _ ha
  calc
    _ = (a+a)*a^d := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ (Nat.add_le_add_left hd a)).trans (aux d)

theorem rare (n d : ℕ) (hn : 0 < n) (hd : 5^n ≤ d*2^n) :
    5^n * (5^n-2^n)^(d*(3*n)) < (5^n : ℕ)^(d*(3*n)) := by
  have lt : (2:ℕ)^n < 5^n := Nat.pow_lt_pow_left (by decide) (by omega)
  have h := half (5^n-2^n) (2^n) d (Nat.sub_pos_of_lt lt) ((Nat.sub_le _ _).trans hd)
  rw [Nat.sub_add_cancel lt.le] at h
  simp only [pow_mul _ d (3*n)]
  calc
    _ < 2^(3*n) * ((5^n-2^n)^d)^(3*n) := by
      apply Nat.mul_lt_mul_of_pos_right
      · rw [pow_mul]; exact Nat.pow_lt_pow_left (by decide) (by omega)
      · exact pow_pos (pow_pos (Nat.sub_pos_of_lt lt) _) _
    _ ≤ _ := by rw [← mul_pow]; exact Nat.pow_le_pow_left h _

def offset (x : Fin 5) (j : Fin 2) : Fin 5 := ⟨(x.val+5-j.val)%5, Nat.mod_lt _ (by decide)⟩
theorem valid (x : Fin 5) (j : Fin 2) : hit x (offset x j).val := by
  revert x j
  decide

theorem binRate (n d : ℕ) (hn : 0 < n) (hd : 5^n ≤ d*2^n) :
    ∃ f : Grid n → Fin (d*(3*n)), ∃ dec : Fin n → ℝ → Fin (d*(3*n)) → Bool,
      localRead (1/10) (fun v => f (fun i => bin (v i))) dec := by
  classical
  have size : Fintype.card (Grid n) = 5^n := by simp [Grid]
  have miss (x : Grid n) : Fintype.card {a // ¬ covers x a} ≤ 5^n-2^n := by
    let f : (Fin n → Fin 2) → {a // covers x a} :=
      fun j => ⟨fun i => offset (x i) (j i),fun i => valid _ _⟩
    have inj : Function.Injective f := by
      intro j k h
      funext i
      have eq : offset (x i) (j i) = offset (x i) (k i) :=
        congrFun (congrArg Subtype.val h) i
      have u : ∀ a b c, offset a b = offset a c → b = c := by decide
      exact u _ _ _ eq
    have lo := Fintype.card_le_of_injective f inj
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at lo
    rw [Fintype.card_subtype_compl,size]
    exact Nat.sub_le_sub_left lo _
  obtain ⟨t,ht⟩ := coverCount (@covers n) _ (d*(3*n)) miss (by rw [size]; exact rare n d hn hd)
  choose sel hs using ht
  refine ⟨sel,fun i z c => read (t c i).val z,?_⟩
  intro v i z b e
  exact readBin (hs (fun j => bin (v j)) i) b e

theorem rate (n d : ℕ) (hn : 0 < n) (hd : 5^n ≤ d*2^n) :
    ∃ enc : (Fin n → ℝ) → Fin (d*(3*n)), ∃ dec : Fin n → ℝ → Fin (d*(3*n)) → Bool,
      localRead (1/10) enc dec := by
  obtain ⟨f,dec,h⟩ := binRate n d hn hd
  exact ⟨_,dec,h⟩

theorem converse (n : ℕ) {C : Type} [Fintype C]
    (enc : (Fin n → ℝ) → C) (dec : Fin n → ℝ → C → Bool)
    (h : localRead (1/10) enc dec) : 5^n ≤ Fintype.card C * 2^n := by
  suffices aux : ∀ k, 5^k ≤ lower k * 2^k from
    (aux n).trans (Nat.mul_le_mul_right _ (fixedTenth n enc dec h))
  intro k
  induction k with
  | zero => simp [lower]
  | succ k ih =>
    have step : lower k * 5 ≤ lower (k+1) * 2 := by rw [lower]; omega
    rw [pow_succ,pow_succ]
    calc
      _ ≤ lower k * 2^k * 5 := Nat.mul_le_mul_right _ ih
      _ = lower k * 5 * 2^k := by ring
      _ ≤ lower (k+1) * 2 * 2^k := Nat.mul_le_mul_right _ step
      _ = _ := by ring

/-- Each nonempty independent group incurs a strict integer rounding loss. -/
theorem groupGap (n : ℕ) (hn : 0 < n) {C : Type} [Fintype C]
    (enc : (Fin n → ℝ) → C) (dec : Fin n → ℝ → C → Bool)
    (h : localRead (1/10) enc dec) : 5^n + 1 ≤ Fintype.card C * 2^n := by
  have lo := converse n enc dec h
  have odd : 5^n % 2 = 1 := by rw [Nat.pow_mod]; simp
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ 2, ← mul_assoc] at lo ⊢
  omega

theorem sixtySix :
    ∃ m : ℕ, m ≤ 2^95 ∧ 2^95 < (20:ℕ)^22 ∧
    ∃ enc : (Fin 66 → ℝ) → Fin m, ∃ dec : Fin 66 → ℝ → Fin m → Bool,
      localRead (1/10) enc dec := by
  let d := (5^66+2^66-1)/2^66
  exact ⟨d*(3*66),by decide +revert,by decide,rate 66 d (by decide) (by decide +revert)⟩

end
end DeepThought.Rate
