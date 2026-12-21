import Mathlib
namespace DeepThought.SyncBudget
open scoped Classical
noncomputable section

def succ (L i : ℕ) := if i+1 < L then i+1 else 0
def span (w L j : ℕ) := if j < w then j+1 else L
abbrev Cell (w L K : ℕ) := Σ j : Fin (w+K), Fin (span w L j.val)

structure Reader (M : Type) (w L K : ℕ) (sig : ℕ → ℕ) where
  mem : ℕ → ℕ → M
  step : ℕ → Equiv.Perm M
  out : M → Option ℕ
  update : ∀ j i, j+1 < w+K → i < L →
    step (sig i) (mem j i) = mem (j+1) (succ L i)
  report : ∀ j i, j < w+K → i < L →
    out (mem j i) = if j < w then none else some i

variable {M : Type} {w L K : ℕ} {sig : ℕ → ℕ} (R : Reader M w L K sig)
variable (hw : 0 < w) (hl : w < L) (hk : 0 < K) (low : ∀ i < w, sig i = 0)
include R hk low in
theorem forward (a b i j d : ℕ) (ha : a+d ≤ w) (hb : b+d ≤ w)
    (hi : i+d ≤ w) (hj : j+d ≤ w) (l : w < L) (eq : R.mem a i = R.mem b j) :
    R.mem (a+d) (i+d) = R.mem (b+d) (j+d) := by
  induction d with
  | zero => exact eq
  | succ d ih =>
    have z := ih (by omega) (by omega) (by omega) (by omega)
    have p := R.update (a+d) (i+d) (by omega) (by omega)
    have q := R.update (b+d) (j+d) (by omega) (by omega)
    rw [low _ (by omega),z] at p
    rw [low _ (by omega)] at q
    unfold succ at p q
    rw [ite_eq_left (by omega)] at p q
    exact p.symm.trans q

include R hk low hl in
theorem early (a b i j : ℕ) (ha : a < w) (hb : b < w) (hi : i ≤ a) (hj : j ≤ b)
    (eq : R.mem a i = R.mem b j) : a = b ∧ i = j := by
  let d := w - max a b
  have z := forward R hk low a b i j d (by omega) (by omega) (by omega) (by omega) hl eq
  have r := congrArg R.out z
  rw [R.report _ _ (by omega) (by omega),R.report _ _ (by omega) (by omega)] at r
  split_ifs at r <;> simp at r <;> omega

include R in
theorem late (a b i : ℕ) (ha : w ≤ a) (hb : a < b) (ht : b < w+K)
    (hi : i < L) (p : 0 < w) : R.mem a i ≠ R.mem b i := by
  induction a generalizing b i with
  | zero => omega
  | succ a ih =>
    obtain ⟨j,hj,e⟩ : ∃ j < L, succ L j = i := by
      by_cases z : i = 0
      · exact ⟨L-1,by omega,by unfold succ; split <;> omega⟩
      · exact ⟨i-1,by omega,by unfold succ; split <;> omega⟩
    intro eq
    have q : R.mem a j = R.mem (b-1) j := by
      apply (R.step (sig j)).injective
      rw [R.update _ _ (by omega) hj,R.update _ _ (by omega) hj,e,Nat.sub_add_cancel (by omega)]
      exact eq
    by_cases u : w ≤ a
    · exact ih (b-1) j u (by omega) (by omega) hj q
    have z := congrArg R.out q
    rw [R.report _ _ (by omega) hj,R.report _ _ (by omega) hj,
      ite_eq_left (by omega),ite_eq_right (by omega)] at z
    contradiction

include R hw hl hk low in
theorem inject : Function.Injective (fun c : Cell w L K => R.mem c.1.val c.2.val) := by
  rintro ⟨⟨a,ha⟩,⟨i,hi⟩⟩ ⟨⟨b,hb⟩,⟨j,hj⟩⟩ eq
  change R.mem a i = R.mem b j at eq
  change i < span w L a at hi
  change j < span w L b at hj
  unfold span at hi hj
  have u : i < L := by split at hi <;> omega
  have v : j < L := by split at hj <;> omega
  have z := congrArg R.out eq
  rw [R.report _ _ ha u,R.report _ _ hb v] at z
  have pair : a = b ∧ i = j := by
    split_ifs at z hi hj with x y
    · exact early R hl hk low a b i j x y (by omega) (by omega) eq
    · have e := Option.some.inj z
      subst j
      rcases lt_trichotomy a b with l|l|l
      · exact (late R a b i (by omega) l hb u hw eq).elim
      · exact ⟨l,rfl⟩
      · exact (late R b a i (by omega) l ha u hw eq.symm).elim
  obtain ⟨rfl,rfl⟩ := pair
  rfl

theorem cardinal (w L K : ℕ) :
    Fintype.card (Cell w L K) = w*(w+1)/2 + K*L := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,Fin.sum_univ_eq_sum_range,Finset.sum_range_add]
  simp [span]
  calc
    _ = ∑ i ∈ Finset.range w, (i+1) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [ite_eq_left (Finset.mem_range.mp hi)]
    _ = ∑ i ∈ Finset.range (w+1), i := by rw [Finset.sum_range_succ']; simp
    _ = _ := by rw [Finset.sum_range_id,Nat.add_sub_cancel,Nat.mul_comm]

include R hw hl hk low in
theorem lower [Fintype M] : w*(w+1)/2 + K*L ≤ Fintype.card M := by
  rw [← cardinal]
  exact Fintype.card_le_of_injective _ (inject R hw hl hk low)

include hw hl low in
theorem finiteLimit (A : Type) [Fintype A] :
    ¬ (∀ k : ℕ, 0 < k → Nonempty (Reader A w L k sig)) := by
  intro all
  obtain ⟨r⟩ := all (Fintype.card A + 1) (by omega)
  have a := lower r hw hl (by omega) low
  have b := Nat.mul_le_mul_left (Fintype.card A+1) (show 1 ≤ L by omega)
  omega
end
end DeepThought.SyncBudget
