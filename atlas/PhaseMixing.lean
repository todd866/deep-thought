import PhaseOneStep

namespace DeepThought.PhaseMixing
open DeepThought.PhasePairLatch DeepThought.PhaseSyndrome DeepThought.PhaseWordFlow
open DeepThought.PhaseRewire DeepThought.PhaseOneStep
noncomputable section
variable {ι : Type} [DecidableEq ι] [Fintype ι]

abbrev Col (ι : Type) := ι → Bit
def mass : List (Equiv.Perm ι) → Col ι → Col ι → ℕ
  | [], a, y => if a = y then 1 else 0
  | σ::l, a, y => ∑ b : Col ι, mass l (PhaseOneStep.next σ a b) y

theorem increments (σ : Equiv.Perm ι) (l : List (Equiv.Perm ι)) (a y : Col ι) :
    mass (σ::l) a y = ∑ d : Col ι, mass l (a + jump σ d) y := by
  exact Equiv.sum_comp (Equiv.subRight a) (fun d => mass l (a + jump σ d) y)

theorem translateBoth (l : List (Equiv.Perm ι)) (a y c : Col ι) :
    mass l (a+c) (y+c) = mass l a y := by
  induction l generalizing a with
  | nil => simp [mass]
  | cons σ l ih =>
    rw [increments,increments]
    apply Finset.sum_congr rfl
    intro d _
    rw [add_right_comm,ih]

theorem absorbed (l : List (Equiv.Perm ι)) (τ : Equiv.Perm ι) (h : τ ∈ l)
    (a y c : Col ι) : mass l (a+jump τ c) y = mass l a y := by
  induction l generalizing a with
  | nil => contradiction
  | cons σ l ih =>
    rw [increments,increments]
    rcases List.mem_cons.mp h with rfl|ht
    · have e := Equiv.sum_comp (Equiv.addLeft c) (fun d => mass l (a + jump τ d) y)
      simpa only [show ∀ d : Col ι, (Equiv.addLeft c) d = c + d from fun _ => rfl,PhaseOneStep.add,add_assoc] using e
    · apply Finset.sum_congr rfl
      intro d _
      rw [add_right_comm,ih ht]

def wiring (l : List (Equiv.Perm ι)) : Set (Equiv.Perm ι) := {σ | σ ∈ l}

theorem uniform (l : List (Equiv.Perm ι)) (a y z : Col ι)
    (h : totals (wiring l) y = totals (wiring l) z) :
    mass l a y = mass l a z := by
  have inv : stable (wiring l) (mass l a) := by
    intro σ hs x
    rw [actual,PhaseOneStep.next]
    generalize (fun i => digit (x i 1)) - column x = d
    exact (absorbed l σ hs a (column x + jump σ d) d).symm.trans
      (translateBoth l a (column x) (jump σ d))
  exact (allReadouts _ _).mp inv _ _ h

theorem support (l : List (Equiv.Perm ι)) (S : Set (Equiv.Perm ι)) (hl : wiring l ⊆ S)
    (a y : Col ι) (h : totals S a ≠ totals S y) : mass l a y = 0 := by
  induction l generalizing a with
  | nil => simp [mass,show a ≠ y from fun e => h (congrArg _ e)]
  | cons σ l ih =>
    rw [mass]
    apply Finset.sum_eq_zero
    intro b _
    let x : ι → Word := fun i n => decide ((if n = 0 then a i else b i) = 1)
    have dec : ∀ c : Bit, digit (decide (c = 1)) = c := by decide
    have e : column x = a := by funext i; simp [column,x,dec]
    have t : stable S (totals S) := (allReadouts _ _).mpr (fun _ _ u => u)
    have u := t σ (hl (List.mem_cons_self ..)) x
    rw [actual,e] at u
    have v : totals S (PhaseOneStep.next σ a b) = totals S a := by simpa [x,dec] using u
    exact ih (fun _ ht => hl (List.mem_cons_of_mem σ ht)) _ (by rw [v]; exact h)

theorem total (l : List (Equiv.Perm ι)) (a : Col ι) :
    ∑ y, mass l a y = (Fintype.card (Col ι)) ^ l.length := by
  induction l generalizing a with
  | nil => simp [mass]
  | cons σ l ih =>
    simp only [mass,List.length_cons]
    rw [Finset.sum_comm]
    simp [ih,pow_succ,mul_comm]

def size (l : List (Equiv.Perm ι)) (a : Col ι) :=
  (Finset.univ.filter (fun y => totals (wiring l) a = totals (wiring l) y)).card

theorem law (l : List (Equiv.Perm ι)) (a y : Col ι)
    (h : totals (wiring l) a = totals (wiring l) y) :
    size l a * mass l a y = (Fintype.card (Col ι)) ^ l.length := by
  rw [← total l a]
  unfold size
  rw [← smul_eq_mul,← Finset.sum_const,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z _
  split
  · rename_i hz
    exact uniform _ _ _ _ (h.symm.trans hz)
  · rename_i hz
    exact (support _ _ (Set.Subset.refl _) a z hz).symm

theorem schedule (l m : List (Equiv.Perm ι)) (e : wiring l = wiring m) (a y : Col ι) :
    mass l a y * (Fintype.card (Col ι)) ^ m.length =
    mass m a y * (Fintype.card (Col ι)) ^ l.length := by
  by_cases h : totals (wiring l) a = totals (wiring l) y
  · have u := law l a y h
    have v := law m a y (by rw [← e]; exact h)
    have s : size l a = size m a := by simp only [size,e]
    rw [← u,← v,s]
    ring
  · rw [support l _ (Set.Subset.refl _) a y h,
      support m _ (by rw [e]) a y h]
    simp

theorem tail (σ : Equiv.Perm ι) (x : ι → Word) (n : ℤ) (hn : 1 ≤ n) (i : ι) :
    network σ x i n = x i (n+1) := by
  change fire σ Finset.univ x i (n+1) = _
  simp [fire,PhasePairLatch.pulse,show n+1 ≠ 0 by omega,show n+1 ≠ 1 by omega]

theorem transport (σ : Equiv.Perm ι) (x : ι → Word) (b : Col ι) (k : ℕ)
    (h : ∀ n : ℤ, 1 ≤ n → n ≤ k → ∀ i, digit (x i n) = b i) (i : ι) :
    column ((network σ ^ k) x) i - b i = (column x - b) ((σ ^ k) i) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ,Equiv.Perm.mul_apply,ih (network σ x) (fun n hn hk j => by
      rw [tail σ x n hn]; exact h _ (by omega) (by omega) j)]
    rw [pow_succ',Equiv.Perm.mul_apply]
    simp only [Pi.sub_apply,column,localStep,delta,h 1 le_rfl (by omega)]
    have u : ∀ a c d : Bit, d + (a-c) - d = c-a := by decide
    exact u _ _ _

theorem returnColumn (σ : Equiv.Perm ι) (x : ι → Word) (b : Col ι) (k : ℕ)
    (h : ∀ n : ℤ, 1 ≤ n → n ≤ k → ∀ i, digit (x i n) = b i) (hk : σ ^ k = 1) :
    column ((network σ ^ k) x) = column x := by
  funext i
  have e := transport σ x b k h i
  rw [hk,Equiv.Perm.one_apply,Pi.sub_apply] at e
  exact sub_left_inj.mp e

end
end DeepThought.PhaseMixing
