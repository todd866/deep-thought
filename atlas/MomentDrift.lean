import MomentCommit
noncomputable section
namespace DeepThought.MomentDrift
open MomentCommit

def F (x : ℝ) := 2*x/(1+|x|)
def gain (x : ℝ) := F x - x
def Path (ρ : ℝ) (u : ℕ → ℝ) := ∀ n, |u (n+1) - F (u n)| ≤ ρ
def Reads (η : ℝ) (u y : ℕ → ℝ) := ∀ n, |y n - u n| ≤ η
def Allowed (σ : ℝ) (u : ℕ → ℝ) := σ ≤ |u 0| ∧ |u 0| ≤ 1
def Reliable (σ ρ η : ℝ) :=
  ∃ D : (ℕ → ℝ) → Prop, ∀ u y, Allowed σ u → Path ρ u → Reads η u y →
    (D y ↔ 0 < u 0)
def Deadline (σ ρ η : ℝ) :=
  ∃ N : ℕ, ∀ u y, Allowed σ u → Path ρ u → Reads η u y →
    (0 < y N ↔ 0 < u 0)

theorem exactStep (n : ℕ) (x : ℝ) : amp (n+1) x = F (amp n x) := step n x

theorem oddF (x : ℝ) : F (-x) = -F x := by simp [F,neg_div]

theorem monotonePos {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) : F x ≤ F y := by
  unfold F
  rw [abs_of_nonneg hx,abs_of_nonneg (hx.trans hy),div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem gainTest {x r : ℝ} (hx : 0 ≤ x) :
    r ≤ gain x ↔ 0 ≤ x - x^2 - r*(1+x) := by
  rw [gain,F,abs_of_nonneg hx,le_sub_iff_add_le,le_div_iff₀ (by linarith)]
  constructor <;> intro <;> nlinarith

theorem interior {s e x r : ℝ} (hs : 0 ≤ s) (lo : s ≤ x) (hi : x ≤ e)
    (a : r ≤ gain s) (b : r ≤ gain e) : r ≤ gain x := by
  rw [gainTest hs] at a
  rw [gainTest ((hs.trans lo).trans hi)] at b
  rw [gainTest (hs.trans lo)]
  by_cases h : x+s+r ≤ 1
  · nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr h)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hi)
      (show 0 ≤ e+x+r-1 by linarith)]

theorem progress {σ ρ η r : ℝ} (hs : 0 < σ) (he : σ ≤ η)
    (a : r ≤ gain σ) (b : r ≤ gain η) (p : ρ < r)
    {u : ℕ → ℝ} (init : σ ≤ u 0) (run : Path ρ u) (n : ℕ) :
    η < u n ∨ σ + n*(r-ρ) ≤ u n := by
  induction n with
  | zero => right; simpa using init
  | succ n ih =>
    have h := abs_le.mp (run n)
    by_cases hi : η < u n
    · left
      have v := monotonePos (hs.le.trans he) hi.le
      unfold gain at b
      linarith
    · right
      have v := ih.resolve_left hi
      have lo : σ ≤ u n := by
        linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sub_nonneg.mpr p.le)]
      have g := interior hs.le lo (le_of_not_gt hi) a b
      unfold gain at g
      push_cast
      linarith

theorem stalls {σ ρ η x : ℝ} (hs : 0 < σ) (lo : σ ≤ x) (hi : x ≤ η)
    (unit : x ≤ 1) (stop : gain x ≤ ρ) : ¬ Reliable σ ρ η := by
  have hx := hs.trans_le lo
  have g : 0 ≤ gain x := (gainTest hx.le).mpr (by nlinarith)
  have p : |x-F x| ≤ ρ := by unfold gain at *; rw [abs_le]; constructor <;> linarith
  rintro ⟨D,h⟩
  have u := h (fun _ => x) (fun _ => 0)
    (by simpa [Allowed,abs_of_pos hx] using And.intro lo unit)
    (fun _ => p) (by intro; simpa [abs_of_pos hx] using hi)
  have v := h (fun _ => -x) (fun _ => 0)
    (by simpa [Allowed,abs_of_pos hx] using And.intro lo unit)
    (by intro; rw [oddF,neg_sub_neg,abs_sub_comm]; exact p)
    (by intro; simpa [abs_of_pos hx] using hi)
  have neg := v.mp (u.mpr hx)
  linarith

theorem byTime {σ ρ η : ℝ} (hs : 0 < σ) (he : σ ≤ η)
    (p : ρ < min (gain σ) (gain η)) {N : ℕ}
    (enough : η < σ + N*(min (gain σ) (gain η)-ρ)) :
    ∀ u y, Allowed σ u → Path ρ u → Reads η u y → (0 < y N ↔ 0 < u 0) := by
  intro u y law run obs
  have crosses {v : ℕ → ℝ} (start : σ ≤ v 0) (path : Path ρ v) : η < v N :=
    (progress hs he (min_le_left _ _) (min_le_right _ _) p start path N).elim
      id (fun h => enough.trans_le h)
  have e := abs_le.mp (obs N)
  rcases le_abs.mp law.1 with h|h
  · have c := crosses h run
    constructor <;> intro <;> linarith
  · have inv : Path ρ (fun n => -u n) := by
      intro n; rw [oddF,neg_sub_neg,abs_sub_comm]; exact run n
    have c : η < -u N := crosses (v:=fun n => -u n) h inv
    constructor <;> intro <;> linarith

theorem criterion {σ ρ η : ℝ} (hs : 0 < σ) (he : η ≤ 1) :
    (Reliable σ ρ η ↔ η < σ ∨ ρ < min (gain σ) (gain η)) ∧
    (Reliable σ ρ η ↔ Deadline σ ρ η) := by
  have need : Reliable σ ρ η → η < σ ∨ ρ < min (gain σ) (gain η) := by
    intro h
    by_cases lt : η < σ
    · exact Or.inl lt
    have le := le_of_not_gt lt
    right
    exact lt_min (lt_of_not_ge (fun g => stalls hs le_rfl le (le.trans he) g h))
      (lt_of_not_ge (fun g => stalls hs le le_rfl he g h))
  have build : η < σ ∨ ρ < min (gain σ) (gain η) → Deadline σ ρ η := by
    intro h
    by_cases lt : η < σ
    · refine ⟨0,?_⟩
      intro u y law _ obs
      have e := abs_le.mp (obs 0)
      rcases le_abs.mp law.1 with a|a <;> constructor <;> intro <;> linarith
    have p := h.resolve_left lt
    obtain ⟨N,hN⟩ := exists_nat_gt ((η-σ)/(min (gain σ) (gain η)-ρ))
    exact ⟨N,byTime hs (le_of_not_gt lt) p (by linarith [(div_lt_iff₀ (sub_pos.mpr p)).mp hN])⟩
  have use : Deadline σ ρ η → Reliable σ ρ η := by
    rintro ⟨N,h⟩
    exact ⟨fun y => 0 < y N,h⟩
  exact ⟨⟨need,use ∘ build⟩,⟨build ∘ need,use⟩⟩

theorem tiny {ρ η : ℝ} (hp : 0 < ρ) (he : 0 < η) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ ¬ Reliable σ ρ η := by
  let σ := min ρ (min η 1)
  have p : 0 < σ := lt_min hp (lt_min he one_pos)
  have le := min_le_right ρ (min η 1)
  have u : σ ≤ 1 := le.trans (min_le_right _ _)
  refine ⟨σ,p,u,stalls p le_rfl (le.trans (min_le_left _ _)) u ?_⟩
  apply le_trans _ (min_le_left ρ (min η 1))
  change gain σ ≤ σ
  rw [gain,F,sub_le_iff_le_add,div_le_iff₀ (by positivity),abs_of_pos p]
  nlinarith [sq_nonneg σ]

end DeepThought.MomentDrift
