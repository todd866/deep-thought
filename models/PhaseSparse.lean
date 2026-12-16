import PhaseDrift

/-! A delayed four-reading relation and an earlier exception for torsion. -/
namespace DeepThought.PhaseSparse
open PhaseDrift
variable {G : Type*} [AddCommGroup G]

def measure (x : ℕ → G) (a b : G) := x + (fun i : ℕ => a + i • b)

theorem base (k : ℕ) (x : ℕ → G) (d : G) (h : residual k x = fun _ => d) :
    triple k x = 0 := by
  rw [← slide,h]
  funext i
  simp [diff]

theorem error (k : ℕ) (x : ℕ → G) (a b d : G)
    (h : residual k x = fun _ => d) (i : ℕ) :
    triple k (measure x a b) i = b - k • b := by
  have e := congrFun (base k x d h) i
  simp only [triple, Pi.zero_apply] at e
  calc
    _ = (x i - x (i+k) - x (i+k) + x (i+k+1)) + (b - k • b) := by
      simp only [triple,measure,Pi.add_apply,add_smul,one_smul]
      abel
    _ = _ := by rw [e,zero_add]

theorem four (k : ℕ) (x : ℕ → G) (a b d : G)
    (h : residual k x = fun _ => d) (i : ℕ) :
    let y := measure x a b; -y i + 2 • y (i+k) - 2 • y (i+2*k+1) + y (i+2*k+2) = 0 := by
  let y := measure x a b
  have e : triple k y (i+k+1) - triple k y i = 0 := by
    rw [show y = measure x a b from rfl,error k x a b d h,error k x a b d h,sub_self]
  change -y i + 2 • y (i+k) - 2 • y (i+2*k+1) + y (i+2*k+2) = 0
  rw [← e]
  simp only [triple,show i+k+1+k = i+2*k+1 by omega]
  abel

theorem torsion (m : ℕ) (x : ℕ → G) (a b d : G)
    (h : residual (m+1) x = fun _ => d) (i : ℕ) :
    triple (m+1) (measure x a b) i = 0 ↔ m • b = 0 := by
  rw [error (m+1) x a b d h,add_smul,one_smul,sub_eq_zero]
  exact (show b = m • b + b ↔ m • b = 0 by simp)

end DeepThought.PhaseSparse
