import PhaseTolerance

namespace DeepThought.PhaseBoundary
open DeepThought.PhaseDrift (Reports)
open DeepThought.PhaseSpacing (works near bits)
open DeepThought.PhaseSpectrum (normal freq)
open DeepThought.PhaseTolerance (error sensitivity)
noncomputable section
variable {m n : ℕ}

def two (m : ℕ) (a : ℝ) : Reports (m+m) := fun i => if i.val < m then 0 else a

def count (y : Reports n) := (∑ i, 2^(near y (17/400) i).card)+1

theorem geometric (n : ℕ) : (∑ i : Fin n, (2:ℕ)^(n-1-i.val))+1 = 2^n := by
  have g (k : ℕ) : (∑ j ∈ Finset.range k, (2:ℕ)^j)+1 = 2^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ,pow_succ]; omega
  rw [← g,Finset.sum_range,← Equiv.sum_comp (Fin.revPerm (n:=n)) (fun i => (2:ℕ)^i.val)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have e : (Fin.revPerm i).val = n-(i.val+1) := by
    change n-(i.val+1) = _
    rfl
  rw [e,show n-1-i.val = n-(i.val+1) by omega]

theorem joined (m : ℕ) {a : ℝ} (lo : 0 ≤ a) (hi : a < 17/200) :
    count (two m a) = 2^(m+m) := by
  have e (i : Fin (m+m)) : near (two m a) (17/400) i = Finset.Ioi i := by
    ext j
    have d : two m a j - two m a i < 2*(17/400) := by
      unfold two
      split_ifs <;> linarith
    simp [near,d]
  simp only [count,e,Fin.card_Ioi,geometric]

theorem apart (hm : 0 < m) : count (two m (17/200)) + 1 = 2^(m+1) := by
  let cut : Fin (m+m) := ⟨m,by omega⟩
  have a (i : Fin m) : near (two m (17/200)) (17/400) (i.castAdd m) =
      Finset.Ico (⟨i.val+1,by omega⟩ : Fin (m+m)) cut := by
    ext j
    simp only [near,Finset.mem_filter,Finset.mem_univ,true_and,two,Fin.val_castAdd,
      ite_eq_left i.isLt,Finset.mem_Ico,Fin.lt_def,Fin.le_def,cut]
    split_ifs <;> norm_num <;> omega
  have b (i : Fin m) : near (two m (17/200)) (17/400) (Fin.natAdd m i) =
      Finset.Ioi (Fin.natAdd m i) := by
    ext j
    simp only [near,Finset.mem_filter,Finset.mem_univ,true_and,two,Fin.val_natAdd,
      Finset.mem_Ioi,Fin.lt_def]
    split_ifs <;> norm_num
    omega
  rw [count,Fin.sum_univ_add,pow_succ]
  simp only [a,b,Fin.card_Ico,Fin.card_Ioi,Fin.val_natAdd,cut]
  have r (i : Fin m) : m-(i.val+1) = m-1-i.val := by omega
  have s (i : Fin m) : m+m-1-(m+i.val) = m-1-i.val := by omega
  simp only [r,s]
  have := geometric m
  omega

theorem threshold (m : ℕ) {a : ℝ} (lo : 0 ≤ a) (hi : a ≤ 17/200) (k : ℕ) :
    (∃ E, works (1/5) (3/10) (17/400) (two m a) (k:=k) E) ↔ count (two m a) ≤ 2^k := by
  have h (i : Fin (m+m)) : |two m a i| ≤ 1/5 := by
    unfold two
    split <;> rw [abs_le] <;> constructor <;> linarith
  have mono : Monotone (two m a) := by
    intro i j l
    have ij := Fin.le_def.mp l
    unfold two
    split_ifs <;> linarith
  exact bits h mono (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) k

theorem jump (hm : 0 < m) {δ : ℝ} (lo : 0 < δ) (hi : δ ≤ 17/200) (k : ℕ) :
    ((∃ E, works (1/5) (3/10) (17/400) (two m (17/200)) (k:=k) E) ↔ m+1 ≤ k) ∧
    ((∃ E, works (1/5) (3/10) (17/400) (two m (17/200-δ)) (k:=k) E) ↔ m+m ≤ k) := by
  rw [threshold m (by norm_num) le_rfl,threshold m (by linarith) (by linarith),
    joined m (a:=17/200-δ) (by linarith) (by linarith)]
  constructor
  · have h := apart hm
    rw [pow_succ] at h
    have p : 1 < (2:ℕ)^m := one_lt_pow₀ (by decide) (by omega)
    constructor
    · intro a
      by_contra! b
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ m by omega)
      omega
    · intro a
      have u := Nat.pow_le_pow_right (by decide : 0 < 2) a
      rw [pow_succ] at u
      omega
  · exact pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)

theorem quiet (hm : 0 < m) {δ : ℝ} (lo : 0 < δ) :
    |(normal (two m (17/200))).re - (normal (two m (17/200-δ))).re| ≤ 2*freq*δ := by
  apply le_trans (sensitivity (by omega) _ _)
  have e : error (two m (17/200)) (two m (17/200-δ)) = δ/2 := by
    rw [error,Fin.sum_univ_add]
    simp [two,abs_of_pos lo]
    field_simp
    ring
  rw [e]
  exact le_of_eq (by ring)

end
end DeepThought.PhaseBoundary
