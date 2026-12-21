import RankCeiling
namespace DeepThought.RankSearch
open DeepThought.PulseRank DeepThought.RankNoise DeepThought.RankCeiling Real
noncomputable section

abbrev Reader := ℕ → Fin 11 → ℝ × ℝ

def Valid (R : Reader) (j : Fin 12) (G d η : ℝ) :=
  ∀ n i, ∃ t g b : ℝ, G ≤ g ∧ |t-centre j.val| ≤ π/24-d ∧
    |(R n i).1 - (g*sin (t-edge i)+b)| < η ∧
    |(R n i).2 - (g*sin (t-(edge i+π))+b)| < η

def answer (R : Reader) (n : ℕ) (i : Fin 11) : Bool :=
  decide (0 < ((R n i).1-(R n i).2)/2)

theorem reliable {R : Reader} {j : Fin 12} {G d : ℝ} (hG : 0 < G)
    (hd : 0 ≤ d) (hu : d ≤ π/24) (h : Valid R j G d (G*sin d)) (n : ℕ) (i : Fin 11) :
    answer R n i = true ↔ i.val < j.val := by
  obtain ⟨t,g,b,hg,ht,a,c⟩ := h n i
  have gp := hG.trans_le hg
  have pos := sin_nonneg_of_nonneg_of_le_pi hd (by linarith [pi_pos])
  rw [show t-(edge i+π) = t-edge i-π by ring,sin_sub_pi,abs_lt] at c
  rw [abs_lt] at a
  unfold answer
  rw [decide_eq_true_iff,← div_pos_iff_of_pos_right gp]
  apply signGuard hd _ _ j.isLt i.isLt ht
  rw [div_sub' gp.ne',abs_div,abs_of_pos gp,div_lt_iff₀ gp,abs_lt]
  unfold edge at a c
  unfold signal
  constructor <;> linarith [mul_le_mul_of_nonneg_right hg pos]

-- Half-open candidate interval [lo,hi). Fuel bounds the number of pairs read.
def search (R : Reader) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | n+1, lo, hi =>
    if hi ≤ lo+1 then lo else
      let m := (lo+hi)/2
      if answer R n ⟨min (m-1) 10,by omega⟩ then search R n m hi
      else search R n lo m

theorem bisect {R : Reader} {j : Fin 12}
    (ok : ∀ n i, answer R n i = true ↔ i.val < j.val)
    (n lo hi : ℕ) (l : lo ≤ j.val) (u : j.val < hi) (cap : hi ≤ 12)
    (size : hi ≤ lo + 2^n) : search R n lo hi = j.val := by
  induction n generalizing lo hi with
  | zero => simp only [search]; simp only [pow_zero] at size; omega
  | succ n ih =>
    rw [search]
    split
    · omega
    · rw [pow_succ] at size
      simp only [ok]
      split <;> apply ih <;> omega

theorem four {R : Reader} {j : Fin 12} {G d : ℝ} (hG : 0 < G)
    (hd : 0 ≤ d) (hu : d ≤ π/24) (h : Valid R j G d (G*sin d)) :
    search R 4 0 12 = j.val :=
  bisect (reliable hG hd hu h) 4 0 12 (Nat.zero_le _) j.isLt le_rfl (by decide)

theorem necessary {n : ℕ} (record : Fin 12 → Fin n → Bool)
    (D : (Fin n → Bool) → ℕ) (ok : ∀ j, D (record j) = j.val) : 4 ≤ n := by
  have inj : Function.Injective record := by
    intro i j e
    exact Fin.ext ((ok i).symm.trans (by rw [e,ok]))
  have a := Fintype.card_le_of_injective record inj
  simp at a
  by_contra! bad
  interval_cases n <;> norm_num at a

-- Even an observer given every possible response has the same ceiling.
theorem allQueries {G d η : ℝ} (hG : 0 < G) (hd : 0 ≤ d) (hu : d ≤ π/24)
    (he : G*sin d < η) : ∃ R, Valid R 0 G d η ∧ Valid R 1 G d η := by
  let s := fun x => G*sin (π/12-x)*cos d
  have pos := mul_nonneg hG.le (sin_nonneg_of_nonneg_of_le_pi hd (by linarith [pi_pos]))
  have near (x : ℝ) : |G*sin d*cos (π/12-x)| < η := by
    rw [abs_mul,abs_of_nonneg pos]
    exact lt_of_le_of_lt (mul_le_of_le_one_right pos (abs_cos_le_one _)) he
  have left (x : ℝ) : |s x - (G*sin (π/12-d-x)+0)| < η := by
    rw [show π/12-d-x = π/12-x-d by ring,sin_sub _ d]
    convert near x using 2
    unfold s
    ring
  have right (x : ℝ) : |s x - (G*sin (π/12+d-x)+0)| < η := by
    rw [show π/12+d-x = π/12-x+d by ring,sin_add _ d,← abs_neg]
    convert near x using 2
    unfold s
    ring
  refine ⟨fun _ i => (s (edge i),s (edge i+π)),?_,?_⟩
  · intro n i
    refine ⟨π/12-d,G,0,le_rfl,?_,left _,left _⟩
    rw [abs_le]; norm_num [centre]; constructor <;> linarith
  · intro n i
    refine ⟨π/12+d,G,0,le_rfl,?_,right _,right _⟩
    rw [abs_le]; norm_num [centre]; constructor <;> linarith

theorem sharp {G d η : ℝ} (hG : 0 < G) (hd : 0 ≤ d) (hu : d ≤ π/24) :
    (∃ D : Reader → ℕ, ∀ R j, Valid R j G d η → D R = j.val) ↔ η ≤ G*sin d := by
  constructor
  · rintro ⟨D,h⟩
    by_contra! e
    obtain ⟨R,a,b⟩ := allQueries hG hd hu e
    exact (by decide : (0 : Fin 12).val ≠ (1 : Fin 12).val)
      ((h R _ a).symm.trans (h R _ b))
  · intro he
    refine ⟨fun R => search R 4 0 12,?_⟩
    intro R j h
    apply four hG hd hu
    intro n i
    obtain ⟨t,g,b,hg,ht,a,c⟩ := h n i
    exact ⟨t,g,b,hg,ht,a.trans_le he,c.trans_le he⟩
end
end DeepThought.RankSearch
