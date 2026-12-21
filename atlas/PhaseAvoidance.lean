import SpacedPhase
namespace DeepThought.PhaseAvoidance
open DeepThought.PhaseDeadline DeepThought.FastPhase DeepThought.SpacedPhase
noncomputable section

variable {B : Type} [Fintype B]
def level (B : Type) [Fintype B] := depth (Fintype.card B + 1)
def choiceSpeed (i : ℕ) (j : Fin (Fintype.card B + 1)) :=
  speed 10 i + j.val * mesh (level B)

/-- Each target can exclude at most one of the M+1 candidates. -/
theorem avoid (i : ℕ) (t : B → ℝ) :
    ∃ j : Fin (Fintype.card B + 1), ∀ b,
      mesh (level B) / 2 ≤ |choiceSpeed (B := B) i j - t b| := by
  by_contra! bad
  choose hit h using bad
  obtain ⟨x,y,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt hit (by simp)
  have a := abs_lt.mp (h x)
  have b := abs_lt.mp (h y)
  rw [eq] at a
  unfold choiceSpeed at a b
  have p : 0 < mesh (level B) := by unfold mesh; positivity
  rcases lt_or_gt_of_ne ne with l|l
  · have w : (x.val : ℝ) + 1 ≤ y.val := by exact_mod_cast (show x.val+1 ≤ y.val from l)
    linarith [mul_le_mul_of_nonneg_right w p.le]
  · have w : (y.val : ℝ) + 1 ≤ x.val := by exact_mod_cast (show y.val+1 ≤ x.val from l)
    linarith [mul_le_mul_of_nonneg_right w p.le]

def history (f : ℕ → ℝ) (i : ℕ) (r : Fin i) := f r.val

/-- Targets may be arbitrary functions of all earlier speeds. -/
theorem design (targets : (i : ℕ) → (Fin i → ℝ) → B → ℝ) (d : ℕ) :
    ∃ f : ℕ → ℝ, (∀ i < level B, f i = speed 10 i) ∧
      ∀ i < d, level B ≤ i →
        (∃ j, f i = choiceSpeed (B := B) i j) ∧
        ∀ b, mesh (level B) / 2 ≤ |f i - targets i (history f i) b| := by
  induction d with
  | zero => exact ⟨speed 10,fun _ _ => rfl,by simp⟩
  | succ d ih =>
    obtain ⟨f,start,good⟩ := ih
    by_cases hd : d < level B
    · exact ⟨f,start,fun i l h => False.elim (by omega)⟩
    obtain ⟨j,hj⟩ := avoid d (targets d (history f d))
    let g := Function.update f d (choiceSpeed (B := B) d j)
    have old (i : ℕ) (l : i < d) : g i = f i := Function.update_of_ne l.ne _ _
    have past (i : ℕ) (l : i ≤ d) : history g i = history f i := by
      funext r
      exact old r.val (by omega)
    refine ⟨g,fun i h => (old i (by omega)).trans (start i h),?_⟩
    intro i l h
    rw [past i (by omega)]
    by_cases eq : i = d
    · subst i
      rw [show g d = _ from Function.update_self d _ f]
      exact ⟨⟨j,rfl⟩,hj⟩
    · rw [old i (by omega)]
      exact good i (by omega) h
def wave (f : ℕ → ℝ) (d : ℕ) (i : Fin d) : Circle1 := ↑(f i.val)

theorem schedule {d : ℕ} (f : ℕ → ℝ)
    (start : ∀ i < level B, f i = speed 10 i)
    (rest : ∀ i < d, level B ≤ i → ∃ j, f i = choiceSpeed (B := B) i j)
    (n : ℕ) : ‖n • wave f d‖ < 1 / 10 ↔ 10^d ∣ n := by
  have base := joint (q := 10) (n := n) (d := d) (by decide)
  push_cast at base
  by_cases hd : d ≤ level B
  · have eq : wave f d = spin 10 d := by
      funext i
      exact congrArg (fun x : ℝ => (↑x : Circle1)) (start i.val (by omega))
    rwa [eq]
  have common : ‖n • wave f d‖ < 1 / 10 → 10^(level B) ∣ n := by
    intro t
    apply (joint (q := 10) (d := level B) (n := n) (by decide)).mp
    rw [← dist_zero_right]
    apply (dist_pi_lt_iff (by positivity)).mpr
    intro i
    have r := lt_of_le_of_lt (norm_le_pi_norm (n • wave f d) ⟨i.val,by omega⟩) t
    simpa [wave,spin,start i.val i.isLt] using r
  have cancelAll (dv : 10^(level B) ∣ n) : n • wave f d = n • spin 10 d := by
    funext i
    simp only [Pi.smul_apply,wave,spin]
    by_cases l : i.val < level B
    · rw [start _ l]
    obtain ⟨j,h⟩ := rest i.val i.isLt (le_of_not_gt l)
    have z := anchor (by positivity : 0 < 10^(level B)) dv
    push_cast at z
    rw [h,choiceSpeed,AddCircle.coe_add,smul_add,mesh,← nsmul_eq_mul,
      AddCircle.coe_nsmul,smul_comm n j.val,z,smul_zero,add_zero]
  constructor
  · intro t
    rw [cancelAll (common t)] at t
    exact base.mp t
  · intro dv
    rw [cancelAll (dvd_trans (pow_dvd_pow 10 (by omega : level B ≤ d)) dv)]
    exact base.mpr dv

theorem bounded {d : ℕ} (f : ℕ → ℝ)
    (start : ∀ i < level B, f i = speed 10 i)
    (rest : ∀ i < d, level B ≤ i → ∃ j, f i = choiceSpeed (B := B) i j) :
    ∀ i < d, 1/10 ≤ f i ∧ f i ≤ 12/100 := by
  · intro i l
    have a := band (q := 10) (by decide) i
    push_cast at a
    by_cases h : i < level B
    · rw [start i h]
      constructor <;> linarith
    obtain ⟨j,hj⟩ := rest i l (le_of_not_gt h)
    have u := (grid (Nat.succ_pos (Fintype.card B))).2
    push_cast at u
    have p : 0 < mesh (level B) := by unfold mesh; positivity
    have w : (j.val : ℝ) ≤ (Fintype.card B : ℝ) + 1 := by exact_mod_cast j.isLt.le
    have v := mul_le_mul_of_nonneg_right w p.le
    have z : 0 ≤ (j.val : ℝ) * mesh (level B) := by positivity
    have r := (lt_div_iff₀ (by positivity)).mp u
    rw [hj,choiceSpeed]
    unfold level at *
    constructor <;> linarith

theorem protectedSchedule (targets : (i : ℕ) → (Fin i → ℝ) → B → ℝ) (d : ℕ) :
    ∃ f : ℕ → ℝ, (∀ n : ℕ, ‖n • wave f d‖ < 1 / 10 ↔ 10^d ∣ n) ∧
      (∀ i < d, 1/10 ≤ f i ∧ f i ≤ 12/100) ∧
      ∀ i < d, level B ≤ i → ∀ b,
        1 / (2000 * ((Fintype.card B : ℝ) + 1)) ≤ |f i - targets i (history f i) b| := by
  obtain ⟨f,start,good⟩ := design targets d
  refine ⟨f,schedule f start (fun i l h => (good i l h).1),?_,?_⟩
  · exact bounded f start (fun i l h => (good i l h).1)
  · intro i l h b
    apply le_trans _ ((good i l h).2 b)
    have t := (grid (Nat.succ_pos (Fintype.card B))).1
    push_cast at t
    unfold level
    calc
      _ = (1 / (1000 * ((Fintype.card B : ℝ) + 1))) / 2 := by field_simp; ring
      _ ≤ _ := by linarith
end
end DeepThought.PhaseAvoidance
