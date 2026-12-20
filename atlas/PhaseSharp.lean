import PhaseRamp

namespace DeepThought.PhaseSharp
open DeepThought.PhaseDrift (Reports)
open DeepThought.PhaseSpacing (near works bits)
open DeepThought.PhaseBoundary (count two)
open DeepThought.PhaseRamp (ramp slope limits increasing)
noncomputable section
variable {m n : ℕ} {a δ : ℝ}

def extra (y : Reports n) (c : ℝ) : Reports (n+1) := Fin.snoc y c

theorem appendCount (y : Reports n) (c : ℝ) (h : ∀ i, y i + 17/200 ≤ c) :
    count (extra y c) = count y + 1 := by
  have e (i : Fin n) : near (extra y c) (17/400) i.castSucc =
      (near y (17/400) i).image Fin.castSucc := by
    ext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · have t : ¬ c - y i < 2*(17/400) := by linarith [h i]
      simp [near,extra,t]
    · simp [near,extra]
  have l : near (extra y c) (17/400) (Fin.last n) = ∅ := by
    ext i
    simp [near,not_lt.mpr (Fin.le_last i)]
  unfold count
  rw [Fin.sum_univ_castSucc]
  simp only [e,l,Finset.card_empty,pow_zero,Finset.card_image_of_injective _ (Fin.castSucc_injective n)]

def sample (m : ℕ) (δ a : ℝ) := extra (ramp m δ a) (17/100+δ)

theorem isolated (lo : 0 < δ) (ha : a ≤ 17/200) (i : Fin (m+m)) :
    ramp m δ a i + 17/200 ≤ 17/100+δ := by
  unfold ramp two
  have := limits lo i
  split <;> linarith

theorem sorted (lo : 0 < δ) (ha : 0 ≤ a) (hb : a ≤ 17/200) :
    StrictMono (sample m δ a) := by
  intro i j
  refine Fin.lastCases ?_ (fun u => ?_) i
  · exact fun h => False.elim ((not_lt.mpr (Fin.le_last j)) h)
  refine Fin.lastCases ?_ (fun v => ?_) j
  · intro _
    simp only [sample,extra,Fin.snoc_castSucc,Fin.snoc_last]
    linarith [isolated lo hb u]
  · intro h
    simp only [sample,extra,Fin.snoc_castSucc]
    exact increasing lo ha (Fin.castSucc_lt_castSucc_iff.mp h)

theorem budget (m : ℕ) (lo : 0 < δ) (hi : δ ≤ 1/50)
    (ha : 0 ≤ a) (hb : a ≤ 17/200) (k : ℕ) :
    (∃ E, works (1/5) (3/10) (17/400) (sample m δ a) (k:=k) E) ↔
      count (ramp m δ a)+1 ≤ 2^k := by
  have h (i : Fin (m+m+1)) : |sample m δ a i| ≤ 1/5 := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [sample,extra,Fin.snoc_last,abs_le]
      constructor <;> linarith
    · simp only [sample,extra,Fin.snoc_castSucc,abs_le,ramp,two]
      have := limits lo j
      split <;> constructor <;> linarith
  rw [bits h (sorted lo ha hb).monotone (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) k,← appendCount _ _ (isolated lo hb)]
  rfl

theorem sharp (hm : 0 < m) (lo : 0 < δ) (hi : δ ≤ 1/50) (k : ℕ) :
    (∀ i, |sample m δ (17/200) i - sample m δ (17/200-δ) i| ≤ δ) ∧
    ((∃ E, works (1/5) (3/10) (17/400) (sample m δ (17/200)) (k:=k) E) ↔ m+1 ≤ k) ∧
    ((∃ E, works (1/5) (3/10) (17/400) (sample m δ (17/200-δ)) (k:=k) E) ↔ m+m+1 ≤ k) := by
  have u : δ ≤ 17/200 := by linarith
  refine ⟨?_,?_,?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [sample,extra] using lo.le
    · simpa [sample,extra] using (DeepThought.PhaseRamp.distinctJump hm lo u k).1 j
  · rw [budget m lo hi (by norm_num) le_rfl,DeepThought.PhaseRamp.sameCount m lo u (Or.inl rfl),
      DeepThought.PhaseBoundary.apart hm]
    exact pow_le_pow_iff_right₀ (by decide : (1:ℕ)<2)
  · rw [budget m lo hi (by linarith) (by linarith),
      DeepThought.PhaseRamp.sameCount m lo u (Or.inr rfl),
      DeepThought.PhaseBoundary.joined m (by linarith) (by linarith)]
    constructor
    · intro h
      by_contra! b
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ m+m by omega)
      omega
    · intro h
      have t := Nat.pow_le_pow_right (by decide : 0 < 2) h
      rw [pow_succ] at t
      have : 0 < (2:ℕ)^(m+m) := by positivity
      omega

end
end DeepThought.PhaseSharp
