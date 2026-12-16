import PhaseSparse

/-! The measured relation cancels affine drift, even if the drift is
correlated with the hidden trajectory. -/
namespace DeepThought.PhaseClosure
open PhaseDrift PhaseSparse
variable {G : Type*} [AddCommGroup G]

def closure (k : ℕ) (x : ℕ → G) (i : ℕ) :=
  x i - (k+1) • x (i+k) + k • x (i+k+1)

theorem invariant (k : ℕ) (x : ℕ → G) (a b : G) (i : ℕ) :
    closure k (PhaseSparse.measure x a b) i = closure k x i := by
  simp only [closure,PhaseSparse.measure,Pi.add_apply,add_smul,smul_add,one_smul]
  abel

theorem phase (m : ℕ) (x : ℕ → G) (d : G)
    (h : residual (m+1) x = fun _ => d) (i : ℕ) :
    closure (m+1) x i = m • (x (i+(m+1))-x i) := by
  have e := congrFun (base (m+1) x d h) i
  simp only [triple,Pi.zero_apply] at e
  have t : x (i+(m+1)+1) = x (i+(m+1)) + x (i+(m+1)) - x i := by
    rw [← sub_zero (x (i+(m+1)+1)),← e]
    abel
  rw [closure,t]
  simp only [add_smul,one_smul,smul_add,smul_sub]
  abel

theorem measured (m : ℕ) (x : ℕ → G) (d a b : G)
    (h : residual (m+1) x = fun _ => d) (i : ℕ) :
    closure (m+1) (PhaseSparse.measure x a b) i = m • (x (i+(m+1))-x i) := by
  rw [invariant,phase m x d h]

theorem zero_iff (m : ℕ) (x : ℕ → G) (d a b : G)
    (h : residual (m+1) x = fun _ => d) (i : ℕ) :
    closure (m+1) (PhaseSparse.measure x a b) i = 0 ↔
    m • x (i+(m+1)) = m • x i := by
  rw [measured m x d a b h,smul_sub,sub_eq_zero]

theorem dither (u v w p q : G) :
    (u+p)+(v+q)+(w-p-q) = u+v+w := by abel

end DeepThought.PhaseClosure
