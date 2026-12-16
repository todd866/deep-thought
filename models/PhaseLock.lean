import PhaseClosure

/-! A complete run of exact zero closures is rigid, even though one is not. -/
namespace DeepThought.PhaseLock
open PhaseClosure PhaseDrift
variable {G : Type*} [AddCommGroup G] {m : ℕ} {x : ℕ → G} {d : G}

def locked (m : ℕ) (x : ℕ → G) (i : ℕ) := m • x i = m • x 0

theorem next (h : residual (m+1) x = fun _ => d) (i : ℕ)
    (a : locked m x i) (b : locked m x (i+(m+1))) :
    locked m x (i+(m+1)+1) := by
  have e := congrFun (PhaseSparse.base (m+1) x d h) i
  simp only [triple,Pi.zero_apply] at e
  have t : x (i+(m+1)+1) = x (i+(m+1)) + x (i+(m+1)) - x i := by
    rw [← sub_zero (x (i+(m+1)+1)),← e]
    abel
  unfold locked at *
  rw [t,smul_sub,smul_add,a,b]
  abel

theorem initial (h : residual (m+1) x = fun _ => d)
    (z : ∀ i, i < m+1 → closure (m+1) x i = 0) :
    ∀ i, i < m+1 → locked m x i := by
  have tail : ∀ j, j ≤ m+1 → locked m x (j+(m+1)) := by
    intro j hj
    induction j with
    | zero =>
      have e := z 0 (by omega)
      rw [phase m x d h,smul_sub,sub_eq_zero] at e
      exact e
    | succ i ih =>
      have b := ih (by omega)
      have e := z i (by omega)
      rw [phase m x d h,smul_sub,sub_eq_zero] at e
      rw [show i+1+(m+1) = i+(m+1)+1 by omega]
      exact next h i (e.symm.trans b) b
  intro i hi
  have e := z i hi
  rw [phase m x d h,smul_sub,sub_eq_zero] at e
  exact e.symm.trans (tail i hi.le)

theorem forever (h : residual (m+1) x = fun _ => d)
    (z : ∀ i, i < m+1 → closure (m+1) x i = 0) :
    ∀ i, locked m x i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases lt_trichotomy i (m+1) with small | eq | big
    · exact initial h z i small
    · rw [eq]
      have e := z 0 (by omega)
      rw [phase m x d h,smul_sub,sub_eq_zero,zero_add] at e
      exact e
    · obtain ⟨j,hj⟩ : ∃ j, i = j+(m+1)+1 := ⟨i-(m+1)-1,by omega⟩
      rw [hj]
      exact next h j (ih j (by omega)) (ih (j+(m+1)) (by omega))

theorem constraint (h : residual (m+1) x = fun _ => d)
    (z : ∀ i, i < m+1 → closure (m+1) x i = 0) :
    m • (m • x 0) + m • d = 0 := by
  have e := congrFun h 0
  simp only [residual,zero_add] at e
  have eq := congrArg (fun y : G => m • y) e
  have all : ∀ i, m • x i = m • x 0 := forever h z
  have scaled : ∀ n : ℕ, m • (∑ i ∈ Finset.range n, x i) = n • (m • x 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,smul_add,ih,all n,add_smul,one_smul]
  change m • (x (m+1) - ∑ i ∈ Finset.range (m+1), x i) = m • d at eq
  rw [smul_sub,scaled,all (m+1),add_smul,one_smul] at eq
  rw [← eq]
  abel

end DeepThought.PhaseLock
