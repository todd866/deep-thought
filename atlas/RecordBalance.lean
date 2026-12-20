import RecordDivergence

namespace DeepThought.RecordBalance
open DeepThought.RecordDivergence Real
noncomputable section
variable {H M : Type} [Fintype H] [Fintype M]

def pooled (w : H → ℝ) (R : H → M → ℝ) (x : M) := ∑ h, w h * R h x
def information (w : H → ℝ) (R : H → M → ℝ) := ∑ h, w h * KL (R h) (pooled w R)

theorem chain (w : H → ℝ) (R : H → M → ℝ) (Q : M → ℝ)
    (hw : ∀ h, 0 ≤ w h) (hr : ∀ h x, 0 ≤ R h x) (hq : ∀ x, 0 < Q x) :
    (∑ h, w h * KL (R h) Q) = information w R + KL (pooled w R) Q := by
  have localEq (x : M) :
      (∑ h, w h * term (R h x) (Q x)) =
      (∑ h, w h * term (R h x) (pooled w R x)) + term (pooled w R x) (Q x) := by
    have aux (h : H) : w h * term (R h x) (Q x) =
        w h * term (R h x) (pooled w R x) + w h * R h x * log (pooled w R x / Q x) := by
      rcases (hw h).eq_or_lt with e|a
      · simp [← e]
      rcases (hr h x).eq_or_lt with e|b
      · simp [← e,term]
      have c : 0 < pooled w R x := lt_of_lt_of_le (mul_pos a b)
        (Finset.single_le_sum (f := fun j => w j * R j x)
          (fun j _ => mul_nonneg (hw j) (hr j x)) (Finset.mem_univ h))
      unfold term
      rw [log_div b.ne' (hq x).ne',log_div b.ne' c.ne',log_div c.ne' (hq x).ne']
      ring
    simp_rw [aux]
    rw [Finset.sum_add_distrib,← Finset.sum_mul]
    rfl
  unfold information KL
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_comm (s := Finset.univ (α := H))]
  simp_rw [localEq]
  rw [Finset.sum_add_distrib]

def after (P : M → ℝ) (T : H → Equiv.Perm M) (h : H) := P ∘ (T h).symm

theorem balance (P Q : M → ℝ) (T : H → Equiv.Perm M) (w : H → ℝ)
    (hw : ∀ h, 0 ≤ w h) (one : ∑ h, w h = 1)
    (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 < Q x) (inv : ∀ h x, Q (T h x) = Q x) :
    KL P Q = information w (after P T) + KL (pooled w (after P T)) Q := by
  rw [← chain w (after P T) Q hw (fun _ _ => hp _) hq]
  have e (h : H) : KL (after P T h) Q = KL P Q := conditional P Q (T h) (inv h)
  simp_rw [e]
  rw [← Finset.sum_mul,one,one_mul]

theorem marginal [DecidableEq H] (a : H) (s : ℝ)
    (many : 1 < (Fintype.card H : ℝ)) (T : H → Equiv.Perm H) (ok : ∀ i, T i a = i) :
    pooled (fun _ => 1/(Fintype.card H:ℝ)) (after (mix a s) T) =
      fun _ => 1/(Fintype.card H:ℝ) := by
  funext x
  have e (i : H) : (T i).symm x = a ↔ i = x := by
    rw [Equiv.symm_apply_eq,ok,eq_comm]
  unfold pooled
  rw [← Finset.mul_sum]
  simp only [after,Function.comp_apply,mix,e]
  rw [sumTwo,mul_div_cancel₀ _ (by linarith : (Fintype.card H:ℝ)-1 ≠ 0)]
  ring

theorem freeDrop (P Q E : M → ℝ) (τ c : ℝ) (T : H → Equiv.Perm M) (w : H → ℝ)
    (hw : ∀ h, 0 ≤ w h) (one : ∑ h, w h = 1)
    (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 < Q x) (inv : ∀ h x, Q (T h x) = Q x)
    (p1 : ∑ x, P x = 1) (q1 : ∑ x, Q x = 1)
    (eq : ∀ x, E x + τ * log (Q x) = c) :
    free P E τ - free (pooled w (after P T)) E τ = τ * information w (after P T) := by
  have pos (x : M) : 0 ≤ pooled w (after P T) x :=
    Finset.sum_nonneg fun h _ => mul_nonneg (hw h) (hp _)
  have norm : ∑ x, pooled w (after P T) x = 1 := by
    unfold pooled
    rw [Finset.sum_comm]
    have e (h : H) : ∑ x, after P T h x = 1 := (Equiv.sum_comp (T h).symm P).trans p1
    simp_rw [← Finset.mul_sum,e,mul_one]
    exact one
  have a := gibbs P Q E τ c hp hq p1 q1 eq
  have b := gibbs _ Q E τ c pos hq norm q1 eq
  rw [balance P Q T w hw one hp hq inv] at a
  linarith

theorem saturation [DecidableEq H] (a : H) (s : ℝ) (hs : 0 ≤ s) (hu : s ≤ 1)
    (many : 1 < (Fintype.card H : ℝ)) (T : H → Equiv.Perm H) (ok : ∀ i, T i a = i) :
    hit (mix a s) T id / Fintype.card H = s ∧
    information (fun _ => 1/(Fintype.card H:ℝ)) (after (mix a s) T) =
      binary s (Fintype.card H) := by
  obtain ⟨hp,_,acc,kl⟩ := sharp a s hs hu many T ok
  refine ⟨acc,?_⟩
  let q := fun _ : H => 1/(Fintype.card H:ℝ)
  have pos : 0 < (Fintype.card H:ℝ) := by linarith
  have hq (i : H) : 0 < q i := by unfold q; positivity
  have norm : ∑ i, q i = 1 := by
    simp [q,pos.ne']
  have e := balance (mix a s) q T q (fun i => (hq i).le) norm hp hq (fun _ _ => rfl)
  have m : pooled q (after (mix a s) T) = q := marginal a s many T ok
  have z : KL q q = 0 := Finset.sum_eq_zero fun i _ => by simp [term,(hq i).ne']
  rw [m,z,add_zero] at e
  exact e.symm.trans kl

omit [Fintype M] in
theorem localInvariant (Q : M → ℝ) (U : Equiv.Perm M)
    (inv : ∀ x, Q (U x) = Q x) : Q ∘ U.symm = Q := by
  funext x
  simpa using (inv (U.symm x)).symm

omit [Fintype H] [Fintype M] in
theorem withHistory (P : M → ℝ) (T : H → Equiv.Perm M) (h : H) :
    after P T h ∘ T h = P := by
  funext x
  simp [after]

end
end DeepThought.RecordBalance
