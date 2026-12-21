import PhasePool
namespace DeepThought.PhaseSigns
open DeepThought.PhaseMargin DeepThought.PhaseWindow
noncomputable section

abbrev I := Fin 8
abbrev Pattern := I → Bool

structure Valid (V : C(Domain,ℂ)) (H : I → C(Domain,ℝ)) : Prop where
  start : ∀ z, V (0,z) = 1
  finish : ∀ z, V (1,z) = (z:ℂ)
  energy : ∀ p, ‖V p‖^2 + ∑ i, (H i p)^2 = 1
  visible : Speed V 3
  hidden : ∀ i z (s t : unitInterval), |H i (s,z)-H i (t,z)| ≤ |(s:ℝ)-t|

variable {V : C(Domain,ℂ)} {H : I → C(Domain,ℝ)}

theorem allActive (h : Valid V H) : ∃ p, ∀ i, 1/8 ≤ |H i p| := by
  obtain ⟨_,z,c,e,_⟩ := window V 3 0 h.start (by simp [h.finish]) (by norm_num) h.visible
  obtain ⟨u,hu,short⟩ : ∃ u : unitInterval, (u = 0 ∨ u = 1) ∧ |(c:ℝ)-u| ≤ 1/2 := by
    rcases le_total (c:ℝ) (1/2) with l|l
    · exact ⟨0,.inl rfl,by simpa [abs_of_nonneg c.property.1] using l⟩
    · refine ⟨1,.inr rfl,?_⟩
      change |(c:ℝ)-1| ≤ 1/2
      rw [abs_of_nonpos (sub_nonpos.mpr c.property.2)]; linarith
  have one : ‖V (u,z)‖ = 1 := by rcases hu with rfl|rfl <;> simp [h.start,h.finish]
  have h0 (i : I) : H i (u,z) = 0 := by
    have g := h.energy (u,z)
    rw [one] at g
    have q := Finset.single_le_sum (f := fun j => (H j (u,z))^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith
  let w : unitInterval := ⟨(7*(u:ℝ)+9*(c:ℝ))/16,by
    constructor <;> linarith [u.property.1,u.property.2,c.property.1,c.property.2]⟩
  have wc : |(w:ℝ)-c| ≤ 7/32 := by
    rw [show (w:ℝ)-c = 7/16*((u:ℝ)-c) by dsimp [w]; ring,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ)<7/16),abs_sub_comm]; linarith
  have wu : |(w:ℝ)-u| ≤ 9/32 := by
    rw [show (w:ℝ)-u = 9/16*((c:ℝ)-u) by dsimp [w]; ring,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ)<9/16)]; linarith
  have v := h.visible z w c
  rw [e,sub_zero] at v
  have cap (i : I) : (H i (w,z))^2 ≤ (9/32:ℝ)^2 := by
    have a := (h.hidden i z w u).trans wu
    rw [h0,sub_zero] at a
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) a 2
  refine ⟨(w,z),?_⟩
  intro i
  have g := h.energy (w,z)
  have q := Finset.sum_le_sum (s := Finset.univ.erase i) (fun j _ => cap j)
  rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i)] at q
  norm_num [I] at q
  have r := pow_le_pow_left₀ (norm_nonneg _) (show ‖V (w,z)‖ ≤ 21/32 by linarith) 2
  nlinarith [sq_abs (H i (w,z)),abs_nonneg (H i (w,z))]

def flip (H : I → C(Domain,ℝ)) (s : Pattern) (i : I) := if s i then -H i else H i

theorem invariant (h : Valid V H) (s : Pattern) : Valid V (flip H s) := by
  refine ⟨h.start,h.finish,?_,h.visible,?_⟩
  · intro p
    rw [← h.energy p]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    cases q : s i <;> simp [flip,q]
  · intro i z u v
    cases q : s i
    · simpa [flip,q] using h.hidden i z u v
    · simp only [flip,q,ite_true,ContinuousMap.neg_apply]
      rw [neg_sub_neg,abs_sub_comm]
      exact h.hidden i z u v

theorem records {R : Type} [Fintype R] (h : Valid V H)
    (encode : (I → C(Domain,ℝ)) → R) (decode : R → I → Domain → ℝ)
    (ok : ∀ s i p, |decode (encode (flip H s)) i p - flip H s i p| < 1/8) :
    256 ≤ Fintype.card R := by
  obtain ⟨p,hp⟩ := allActive h
  have inj : Function.Injective (fun s => encode (flip H s)) := by
    intro s t e
    funext i
    change encode (flip H s) = encode (flip H t) at e
    have a := ok s i p
    rw [e] at a
    have b := ok t i p
    have q := hp i
    cases hs : s i <;> cases ht : t i <;> try rfl
    all_goals
      simp [flip,hs,ht,abs_lt] at a b
      rcases le_total 0 (H i p) with v|v
      · rw [abs_of_nonneg v] at q; linarith
      · rw [abs_of_nonpos v] at q; linarith
  simpa [Pattern,I,Fintype.card_fun] using Fintype.card_le_of_injective _ inj

theorem existsValid : ∃ V H, Valid V H := by
  let k : PhasePool.Modes I := WithLp.toLp 2 (fun _ => (1:ℝ))
  have ok := (PhasePool.eight 8 (by decide) k (fun _ => rfl)).mpr le_rfl
  obtain ⟨V,H,s,f,e,g⟩ := ok
  let h : I → C(Domain,ℝ) := fun i => ⟨fun p => H p i,by fun_prop⟩
  refine ⟨V,h,s,f,?_,fun z a b => (g z a b).1,?_⟩
  · intro p
    simpa [h,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs] using e p
  · intro i z a b
    have q := (g z a b).2 i
    change _ ≤ 1 * _ at q
    rw [one_mul] at q
    exact q

theorem separate (h : Valid V H) :
    ∃ p, ∀ s t : Pattern, s ≠ t → ∃ i,
      1/4 ≤ |flip H s i p - flip H t i p| := by
  obtain ⟨p,hp⟩ := allActive h
  refine ⟨p,?_⟩
  intro s t ne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  refine ⟨i,?_⟩
  cases hs : s i <;> cases ht : t i <;> simp [hs,ht] at hi
  all_goals
    simp only [flip,hs,ht,Bool.false_eq_true,ite_false,ite_true,ContinuousMap.neg_apply]
    have a := hp i
    rw [le_abs] at a ⊢
    rcases a with l|l <;> first | left; linarith | right; linarith
end
end DeepThought.PhaseSigns
