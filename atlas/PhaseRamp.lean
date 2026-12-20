import PhaseSplit

namespace DeepThought.PhaseRamp
open DeepThought.PhaseDrift (Reports)
open DeepThought.PhaseSpacing (near works bits)
open DeepThought.PhaseBoundary (two jump threshold)
noncomputable section
variable {m : ℕ} {δ a : ℝ}

def slope (m : ℕ) (δ : ℝ) (i : Fin (m+m)) := (i.val:ℝ)*δ/(m+m:ℕ)
def ramp (m : ℕ) (δ a : ℝ) : Reports (m+m) := fun i => two m a i + slope m δ i

theorem limits (lo : 0 < δ) (i : Fin (m+m)) : 0 ≤ slope m δ i ∧ slope m δ i < δ := by
  have h : (i.val:ℝ) < ((m+m:ℕ):ℝ) := by exact_mod_cast i.isLt
  unfold slope
  have p : (0:ℝ) < ((m+m:ℕ):ℝ) := lt_of_le_of_lt (by positivity) h
  exact ⟨by positivity,(div_lt_iff₀ p).mpr (by nlinarith)⟩

theorem increasing (lo : 0 < δ) (ha : 0 ≤ a) : StrictMono (ramp m δ a) := by
  intro i j ij
  have l : (i.val:ℝ) < j.val := by exact_mod_cast ij
  have h : 0 < m+m := by omega
  have b : two m a i ≤ two m a j := by
    unfold two
    split_ifs <;> first | omega | linarith
  exact add_lt_add_of_le_of_lt b (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right l lo) (by exact_mod_cast h))

theorem sameCount (m : ℕ) (lo : 0 < δ) (hi : δ ≤ 17/200)
    (ha : a = 17/200 ∨ a = 17/200-δ) :
    DeepThought.PhaseBoundary.count (ramp m δ a) = DeepThought.PhaseBoundary.count (two m a) := by
  have e : near (ramp m δ a) (17/400) = near (two m a) (17/400) := by
    funext i
    ext j
    simp only [near,Finset.mem_filter,Finset.mem_univ,true_and]
    apply and_congr_right
    intro ij
    have h₁ := limits lo i
    have h₂ := limits lo j
    have h₃ : slope m δ i < slope m δ j := by
      simpa [ramp,two] using increasing lo (le_refl (0:ℝ)) ij
    unfold ramp two
    split_ifs <;> rcases ha with h|h <;> constructor <;> intro t <;> linarith
  unfold DeepThought.PhaseBoundary.count
  rw [e]

theorem transfer (m : ℕ) (lo : 0 < δ) (hi : δ ≤ 17/200)
    (ha : a = 17/200 ∨ a = 17/200-δ) (k : ℕ) :
    (∃ E, works (1/5) (3/10) (17/400) (ramp m δ a) (k:=k) E) ↔
    (∃ E, works (1/5) (3/10) (17/400) (two m a) (k:=k) E) := by
  have ha0 : 0 ≤ a := by rcases ha with h|h <;> linarith
  have ha1 : a ≤ 17/200 := by rcases ha with h|h <;> linarith
  have h (i : Fin (m+m)) : |ramp m δ a i| ≤ 1/5 := by
    have := limits lo i
    rw [abs_le,ramp,two]
    split <;> constructor <;> linarith
  rw [bits h (increasing lo ha0).monotone (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) k,threshold m ha0 ha1 k,← sameCount m lo hi ha]
  rfl

theorem distinctJump (hm : 0 < m) (lo : 0 < δ) (hi : δ ≤ 17/200) (k : ℕ) :
    (∀ i, |ramp m δ (17/200) i - ramp m δ (17/200-δ) i| ≤ δ) ∧
    ((∃ E, works (1/5) (3/10) (17/400) (ramp m δ (17/200)) (k:=k) E) ↔ m+1 ≤ k) ∧
    ((∃ E, works (1/5) (3/10) (17/400) (ramp m δ (17/200-δ)) (k:=k) E) ↔ m+m ≤ k) := by
  refine ⟨?_,?_⟩
  · intro i
    rw [abs_le]
    unfold ramp two
    split <;> constructor <;> linarith
  · rw [transfer m lo hi (Or.inl rfl),transfer m lo hi (Or.inr rfl)]
    exact jump hm lo hi k

end
end DeepThought.PhaseRamp
