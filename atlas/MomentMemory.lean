import MomentRepair
noncomputable section
namespace DeepThought.MomentMemory
open Finset MomentNetwork MomentEnergy MomentRepair
variable {m : ℕ}
abbrev Wiring (m : ℕ) := Equiv.Perm (Fin m)

def links (p : Wiring m) : Links m := fun i => {p i}
def mute (p : Wiring m) (r : Fin m) : Links m :=
  fun i => if i = r then ∅ else {p i}

theorem ordinary (p : Wiring m) (a b : Values m) :
    estimate (links p) a b = gap a b / (2*m) := by
  simp [estimate,flux,links,count,sum_sub_distrib,Equiv.sum_comp p b,gap]

-- A command exchanges the partners of two rows, and is its own inverse.
abbrev Cmd (m : ℕ) := Fin m × Fin m
def step (p : Wiring m) (c : Cmd m) := (Equiv.swap c.1 c.2).trans p

theorem undo (p : Wiring m) (c : Cmd m) : step (step p c) c = p := by
  ext i; simp [step]

def run (p : Wiring m) (cs : List (Cmd m)) := cs.foldl step p

theorem compose (p : Wiring m) (u v : List (Cmd m)) :
    run p (u ++ v) = run (run p u) v := by simp [run]

theorem silent (p q : Wiring m) (u v : List (Cmd m)) :
    estimate (links (run p u)) = estimate (links (run q v)) := by
  funext a b; rw [ordinary,ordinary]

theorem probe (p : Wiring m) (r : Fin m) (a b : Values m) :
    estimate (mute p r) a b =
      (gap a b - (a r - b (p r))) / (2*((m:ℝ)-1)) := by
  have f : flux (mute p r) a b + (a r - b (p r)) = gap a b := by
    have e : ∀ i, (∑ j ∈ mute p r i, (a i-b j)) =
        (a i-b (p i)) - if i = r then a i-b (p i) else 0 := by
      intro i; by_cases h : i = r <;> simp [mute,h]
    simp [flux,e,sum_sub_distrib,Equiv.sum_comp p b,gap]
  have c : count (mute p r) = (m:ℝ)-1 := by
    have e : ∀ i, ((mute p r i).card:ℝ) = 1 - if i = r then 1 else 0 := by
      intro i; by_cases h : i = r <;> simp [mute,h]
    simp [count,e,sum_sub_distrib]
  rw [estimate,c,eq_sub_of_add_eq f]

def Separates (S : Set (Fin m)) (a b : Values m) :=
  ∀ p q : Wiring m, (∀ r ∈ S, estimate (mute p r) a b = estimate (mute q r) a b) → p = q

theorem exactSites (hm : 1 < m) (S : Set (Fin m)) (a b : Values m)
    (hb : Function.Injective b) : Separates S a b ↔ Sᶜ.Subsingleton := by
  constructor
  · intro sep i hi j hj
    have e := sep (Equiv.swap i j) (Equiv.refl _) (by
      intro r hr
      have ri : r ≠ i := fun eq => hi (eq ▸ hr)
      have rj : r ≠ j := fun eq => hj (eq ▸ hr)
      rw [probe,probe,Equiv.swap_apply_of_ne_of_ne ri rj]; rfl)
    simpa using (DFunLike.congr_fun e i).symm
  · intro small p q h
    have nz : 2*((m:ℝ)-1) ≠ 0 := by
      have : (1:ℝ) < m := by exact_mod_cast hm
      positivity
    have agree (i) (hi : i ∈ S) : p i = q i := by
      have u := h i hi
      rw [probe,probe,div_left_inj₀ nz] at u
      apply hb; linarith
    apply Equiv.ext; intro i
    by_cases hi : i ∈ S
    · exact agree i hi
    obtain ⟨j,hj⟩ := q.surjective (p i)
    by_cases hjs : j ∈ S
    · have ji := p.injective ((agree j hjs).trans hj)
      exact (hi (ji ▸ hjs)).elim
    · rw [← hj,small hjs hi]

-- Same commands, opposite order, same initial matching.
theorem order (p : Wiring m) (i j k : Fin m) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (a b : Values m) (hb : Function.Injective b) (hm : 1 < m) :
    estimate (mute (run p [(i,j),(j,k)]) i) a b ≠
    estimate (mute (run p [(j,k),(i,j)]) i) a b := by
  have nz : 2*((m:ℝ)-1) ≠ 0 := by
    have : (1:ℝ) < m := by exact_mod_cast hm
    positivity
  intro h
  rw [probe,probe,div_left_inj₀ nz,sub_right_inj,sub_right_inj] at h
  apply jk
  simpa [run,step,Equiv.swap_apply_of_ne_of_ne ij ik] using p.injective (hb h)


theorem program (p q : Wiring m) : ∃ cs, run p cs = q := by
  have h (f : Wiring m) : ∃ cs, run p cs = p * f := by
    induction f using Equiv.Perm.swap_induction_on' with
    | one => exact ⟨[], by rw [mul_one]; rfl⟩
    | mul_swap f x y _ ih =>
      obtain ⟨cs,e⟩ := ih
      exact ⟨cs ++ [(x,y)], by rw [compose,e,← mul_assoc]; rfl⟩
  simpa using h (p⁻¹ * q)

theorem spacing (hm : 1 < m) (p q : Wiring m) (r : Fin m) (a b : Values m) :
    |estimate (mute p r) a b - estimate (mute q r) a b| =
      |b (p r) - b (q r)| / (2*((m:ℝ)-1)) := by
  have : (1:ℝ) < m := by exact_mod_cast hm
  rw [probe,probe,← sub_div,abs_div,abs_of_pos (show 0 < 2*((m:ℝ)-1) by positivity)]
  congr 2
  ring

-- All single-row probes, with adversarial absolute error ε per reading.
theorem resolution (hm : 1 < m) (a b : Values m) {ε : ℝ} (he : 0 ≤ ε) :
    (∀ p q : Wiring m, (∀ r, |estimate (mute p r) a b - estimate (mute q r) a b| ≤ 2*ε)
      → p = q) ↔ ∀ i j, i ≠ j → 4*((m:ℝ)-1)*ε < |b i-b j| := by
  have : (1:ℝ) < m := by exact_mod_cast hm
  have d : 0 < 2*((m:ℝ)-1) := by positivity
  simp only [spacing hm,div_le_iff₀ d]
  rw [show 2*ε*(2*((m:ℝ)-1)) = 4*((m:ℝ)-1)*ε by ring]
  constructor
  · intro h i j ne
    by_contra! u
    have e := h (Equiv.refl _) (Equiv.swap i j) (by
      intro r
      by_cases ri : r = i
      · simpa [ri] using u
      by_cases rj : r = j
      · simpa [rj,abs_sub_comm (b j) (b i)] using u
      rw [Equiv.swap_apply_of_ne_of_ne ri rj,Equiv.refl_apply,sub_self,abs_zero]
      positivity)
    exact ne (by simpa using DFunLike.congr_fun e i)
  · intro h p q u
    apply Equiv.ext; intro i
    by_contra ne
    exact (h _ _ ne).not_ge (u i)

end DeepThought.MomentMemory
