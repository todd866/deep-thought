import PhaseRingRead
namespace DeepThought.PhaseTrigger
open DeepThought.PhaseSigns DeepThought.PhaseMargin DeepThought.PhaseWindow
open DeepThought.PhaseRingRead
noncomputable section
def early : unitInterval := ⟨9/32,by constructor <;> norm_num⟩
def late : unitInterval := ⟨23/32,by constructor <;> norm_num⟩

variable {V : C(Domain,ℂ)} {H : I → C(Domain,ℝ)}

theorem opportunity (h : Valid V H) :
    ∃ z, ‖V (early,z)‖ ≤ 21/32 ∨ ‖V (late,z)‖ ≤ 21/32 := by
  obtain ⟨_,z,c,e,l,r,cap⟩ := window V 3 0 h.start (by simp [h.finish]) (by norm_num) h.visible
  refine ⟨z,?_⟩
  rcases le_total (c:ℝ) (1/2) with k|k
  · left
    apply (cap early).trans
    change 3*|(9/32:ℝ)-c| ≤ _
    rw [abs_of_nonpos (by linarith : (9/32:ℝ)-c ≤ 0)]; linarith
  · right
    apply (cap late).trans
    change 3*|(23/32:ℝ)-c| ≤ _
    rw [abs_of_nonneg (by linarith : (23/32:ℝ)-c ≥ 0)]; linarith

theorem certify (h : Valid V H) (z : Circle) (w : unitInterval)
    (hw : w = early ∨ w = late) (v : ‖V (w,z)‖ ≤ 85/128) :
    ∀ i, 1/16 ≤ |H i (w,z)| := by
  obtain ⟨u,one,wu⟩ : ∃ u : unitInterval, ‖V (u,z)‖ = 1 ∧ |(w:ℝ)-u| ≤ 9/32 := by
    rcases hw with rfl|rfl
    · exact ⟨0,by simp [h.start],by norm_num [early]⟩
    · exact ⟨1,by simp [h.finish],by norm_num [late]⟩
  have h0 (i : I) : H i (u,z) = 0 := by
    have g := h.energy (u,z)
    rw [one] at g
    have q := Finset.single_le_sum (f := fun j => (H j (u,z))^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith
  have cap (i : I) : (H i (w,z))^2 ≤ (9/32:ℝ)^2 := by
    have a := (h.hidden i z w u).trans wu
    rw [h0,sub_zero] at a
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) a 2
  intro i
  have g := h.energy (w,z)
  have q := Finset.sum_le_sum (s := Finset.univ.erase i) (fun j _ => cap j)
  rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i)] at q
  norm_num [I] at q
  have r := pow_le_pow_left₀ (norm_nonneg _) v 2
  nlinarith [sq_abs (H i (w,z)),abs_nonneg (H i (w,z))]

def chooseTime (reading : Domain → ℝ) (z : Circle) : unitInterval :=
  if reading (early,z) ≤ 339/512 then early else late

def accepts (reading : Domain → ℝ) (z : Circle) : Prop :=
  reading (chooseTime reading z,z) ≤ 339/512

theorem sound (h : Valid V H) (reading : Domain → ℝ)
    (error : ∀ p, |reading p - ‖V p‖| ≤ 1/512)
    (z : Circle) (ok : accepts reading z) :
    ∀ i, 1/16 ≤ |H i (chooseTime reading z,z)| := by
  apply certify h z _ (by unfold chooseTime; split <;> simp)
  unfold accepts at ok
  linarith [(abs_le.mp (error (chooseTime reading z,z))).1]

theorem find (h : Valid V H) (reading : Domain → ℝ)
    (error : ∀ p, |reading p - ‖V p‖| ≤ 1/512)
    (grid : Finset Circle)
    (cover : ∀ z : Circle, ∃ y ∈ grid, ∀ t : unitInterval, t = early ∨ t = late →
      ‖V (t,y)‖ ≤ ‖V (t,z)‖ + 1/256) :
    ∃ y ∈ grid, accepts reading y := by
  obtain ⟨z,q⟩ := opportunity h
  obtain ⟨y,m,c⟩ := cover z
  refine ⟨y,m,?_⟩
  unfold accepts chooseTime
  split
  · assumption
  · rename_i n
    rcases q with l|l
    · linarith [c early (.inl rfl),(abs_le.mp (error (early,y))).2]
    · linarith [c late (.inr rfl),(abs_le.mp (error (late,y))).2]

theorem finiteSearch (h : Valid V H) (requests : ℕ → Circle) (dense : DenseRange requests) :
    ∃ N : ℕ, ∀ reading : Domain → ℝ, (∀ p, |reading p - ‖V p‖| ≤ 1/512) →
      ∃ n ≤ N, accepts reading (requests n) := by
  let U : Set Circle := {z | ‖V (early,z)‖ < 169/256 ∨ ‖V (late,z)‖ < 169/256}
  have op : IsOpen U := by
    have a : Continuous (fun z => ‖V (early,z)‖) := by fun_prop
    have b : Continuous (fun z => ‖V (late,z)‖) := by fun_prop
    exact (isOpen_lt a (continuous_const (y := (169/256:ℝ)))).union
      (isOpen_lt b (continuous_const (y := (169/256:ℝ))))
  have non : U.Nonempty := by
    obtain ⟨z,e⟩ := opportunity h
    refine ⟨z,?_⟩
    change _ < _ ∨ _ < _
    rcases e with l|l
    · left; linarith
    · right; linarith
  obtain ⟨n,e⟩ := dense.exists_mem_open op non
  refine ⟨n,fun reading err => ⟨n,le_rfl,?_⟩⟩
  unfold accepts chooseTime
  split
  · assumption
  · rename_i no
    rcases e with l|l
    · linarith [(abs_le.mp (err (early,requests n))).2]
    · linarith [(abs_le.mp (err (late,requests n))).2]

theorem identify (h : Valid V H) (reading : Domain → ℝ)
    (error : ∀ p, |reading p - ‖V p‖| ≤ 1/512)
    (z : Circle) (ok : accepts reading z) (j : I) (s t : Pattern) (y : I → ℝ)
    (a : ∀ i, i ≠ j → |y i-scan H (chooseTime reading z,z) s i| < 1/256)
    (b : ∀ i, i ≠ j → |y i-scan H (chooseTime reading z,z) t i| < 1/256) :
    s = t ∨ s = fun i => !(t i) := by
  have act := sound h reading error z ok
  apply recover s t j
  intro i ne
  have l := a i ne
  have r := b i ne
  rw [PhaseRingRead.read,abs_lt] at l r
  have q : 1/256 ≤ |H i (chooseTime reading z,z)*H (i+1) (chooseTime reading z,z)| := by
    rw [abs_mul]; nlinarith [act i,act (i+1)]
  rw [le_abs] at q
  by_cases u : parity s i <;> by_cases v : parity t i <;> simp [u,v] at l r ⊢
  all_goals rcases q with q|q <;> linarith
end
end DeepThought.PhaseTrigger
