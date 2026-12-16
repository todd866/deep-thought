import Mathlib.Tactic.Abel

/-! Three residual identities on the additive circle. y = a,...,h and
p,q,r,s are commanded pulses five through eight. -/
namespace DeepThought.PhaseNoise
variable {X : Type*} [AddCommGroup X]
variable (a b c d e f g h p q r s : X)

def R (x y z w t u : X) := t - (x+y+z+w) - u
def U (x y z w t u : X) := R x y z w t u + 3 • z
def V (x y z w t u : X) := R x y z w t u + 3 • w

theorem ab :
    -(4 • R a b c d e p) + 5 • R b c d e f q - 3 • R c d e f g r + 2 • R d e f g h s
    + U a b c d e p + U b c d e f q + 3 • U c d e f g r - 2 • U d e f g h s =
    3 • (a-b+p) - 6 • q := by
  unfold U R
  abel

theorem ac :
    -(3 • R a b c d e p) + 4 • R b c d e f q - R d e f g h s
    + 2 • V b c d e f q - 3 • V c d e f g r + V d e f g h s =
    3 • (a-b+p) - 6 • q + 3 • r := by
  unfold V R
  abel

theorem bc :
    U a b c d e p + 5 • U b c d e f q + 2 • U c d e f g r
    - 4 • V a b c d e p + V b c d e f q - 2 • V c d e f g r =
    3 • (a-b+p) - 6 • q := by
  unfold U V R
  abel

end DeepThought.PhaseNoise
