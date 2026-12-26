import SparseCorrections
namespace DeepThought.SenderMemory
open SparseCorrections DyadicReplay Finset
open scoped Classical
noncomputable section

theorem unique_signal (t : ℕ) (b : Bool)
    (e : gate b (trace t) = trace (t+1)) : b = pulseAt t := by
  have h := congrArg (fun r : Output => r.1) (e.trans (gated t).symm)
  simpa [gate] using h

variable {Y : Type} (G : Y → Y) (emit : Y → Bool) (y : Y)
def sends (N : ℕ) := ∀ t < N, emit (G^[t] y) = pulseAt t

theorem required (N : ℕ)
    (h : ∀ t < N, gate (emit (G^[t] y)) (trace t) = trace (t+1)) :
    sends G emit y N := fun t lt => unique_signal _ _ (h t lt)

theorem equal_after {N i j : ℕ} (h : sends G emit y N) (e : G^[i] y = G^[j] y)
    (t : ℕ) (a : i+t < N) (b : j+t < N) : pulseAt (i+t) = pulseAt (j+t) := by
  rw [← h _ a,← h _ b,add_comm i t,add_comm j t,
    Function.iterate_add_apply,Function.iterate_add_apply,e]

theorem early (k i j : ℕ) (hp : 4 ≤ 2^k) (h : sends G emit y (2^k*2))
    (l : i < j) (b : j ≤ 2^k+1) : G^[i] y ≠ G^[j] y := by
  intro e
  have z : pulseAt 0 = false := by
    unfold pulseAt
    apply decide_eq_false
    rintro ⟨m,a⟩
    have : 0 < (2:ℕ)^m := by positivity
    omega
  have u : pulseAt 1 = true := at_power 0
  by_cases short : j-i < 2^k
  · have m := equal_after G emit y h e (2^k-i) (by omega) (by omega)
    rw [Nat.add_sub_of_le (by omega : i ≤ 2^k),at_power,gap k _ (by omega) (by omega)] at m
    contradiction
  by_cases first : i = 0 ∧ j = 2^k
  · obtain ⟨rfl,rfl⟩ := first
    have m := equal_after G emit y h e 0 (by omega) (by omega)
    simp [z,at_power] at m
  · have m := equal_after G emit y h e (1-i) (by omega) (by omega)
    rw [Nat.add_sub_of_le (by omega : i ≤ 1),u,gap k _ (by omega) (by omega)] at m
    contradiction

def uncoupled (p : Y × Output) := (G p.1, gate (emit p.1) p.2)

theorem joint_injective :
    Function.Injective (uncoupled G emit) ↔ Function.Injective G := by
  constructor
  · intro inj i j eq
    obtain ⟨a,ha⟩ := (reversible_gate (emit i)).2 (trace 0)
    obtain ⟨b,hb⟩ := (reversible_gate (emit j)).2 (trace 0)
    have h : (i,a) = (j,b) := inj (by simp [uncoupled,eq,ha,hb])
    exact (Prod.mk.inj h).1
  · rintro inj ⟨i,a⟩ ⟨j,b⟩ h
    simp only [uncoupled,Prod.mk.injEq] at h
    have e := inj h.1
    subst j
    exact Prod.ext rfl ((reversible_gate _).1 h.2)

variable [Fintype Y]
theorem ordinary (k : ℕ) (hp : 4 ≤ 2^k) (h : sends G emit y (2^k*2)) :
    2^k+2 ≤ Fintype.card Y := by
  apply distinct_cost G y
  intro i j l b
  exact early G emit y k i j hp h l (by omega)

theorem reversible (k : ℕ) (hp : 4 ≤ 2^k) (h : sends G emit y (2^k*2))
    (rev : Function.Injective G) : 2^k*2-1 ≤ Fintype.card Y := by
  apply distinct_cost G y
  intro i j l b e
  have eq : G^[0] y = G^[j-i] y := by
    apply rev.iterate i
    rw [Function.iterate_zero_apply,← Function.iterate_add_apply,Nat.add_sub_of_le l.le]
    exact e
  by_cases small : j-i ≤ 2^k+1
  · exact early G emit y k 0 (j-i) hp h (by omega) small eq
  · have m := equal_after G emit y h eq 1 (by omega) (by omega)
    rw [gap k (j-i+1) (by omega) (by omega)] at m
    exact Bool.noConfusion ((at_power 0).symm.trans m)

-- A repeated joint state would give a period of the visible prefix.
variable {R : Type} [DecidableEq R] (joint : Y × R → Y × R) (z : Y × R)
  (word : ℕ → R)

omit [Fintype Y] [DecidableEq R] in
theorem no_return (N : ℕ) (rev : Function.Injective joint)
    (ok : ∀ t < N, (joint^[t] z).2 = word t)
    (aper : ∀ d, 0 < d → d < N → ∃ t, t+d < N ∧ word t ≠ word (t+d))
    (i j : ℕ) (l : i < j) (b : j < N) : joint^[i] z ≠ joint^[j] z := by
  intro eq
  have cyc : z = joint^[j-i] z := by
    apply rev.iterate i
    rw [← Function.iterate_add_apply,Nat.add_sub_of_le l.le]
    exact eq
  obtain ⟨t,a,ne⟩ := aper (j-i) (by omega) (by omega)
  apply ne
  rw [← ok _ (by omega),← ok _ a,Function.iterate_add_apply]
  exact congrArg (fun w => (joint^[t] w).2) cyc

theorem feedback (N : ℕ) (rev : Function.Injective joint)
    (ok : ∀ t < N, (joint^[t] z).2 = word t)
    (aper : ∀ d, 0 < d → d < N → ∃ t, t+d < N ∧ word t ≠ word (t+d))
    (r : R) : ((range N).filter (fun t => word t = r)).card ≤ Fintype.card Y := by
  let S := (range N).filter (fun t => word t = r)
  let enc (i : ↥S) := (joint^[i.val] z).1
  have inj : Function.Injective enc := by
    intro i j e
    obtain ⟨a,p⟩ := mem_filter.mp i.property
    obtain ⟨b,q⟩ := mem_filter.mp j.property
    have u := mem_range.mp a
    have v := mem_range.mp b
    have eq : joint^[i.val] z = joint^[j.val] z :=
      Prod.ext e (by rw [ok _ u,ok _ v,p,q])
    apply Subtype.ext
    rcases lt_trichotomy i.val j.val with l|m|g
    · exact (no_return joint z word N rev ok aper _ _ l v eq).elim
    · exact m
    · exact (no_return joint z word N rev ok aper _ _ g u eq.symm).elim
  simpa [S] using Fintype.card_le_of_injective enc inj

end
end DeepThought.SenderMemory
