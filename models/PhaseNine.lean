import PhaseNoise

/-! Eliminate the starting phases and sensor offset on consecutive windows. -/
namespace DeepThought.PhaseNine
open PhaseNoise
variable {X : Type*} [AddCommGroup X]
variable (a b c d e f g h i p q r s t : X)

theorem ab :
    -R a b c d e p - R b c d e f q + 2 • R c d e f g r - R d e f g h s + R e f g h i t
    + U a b c d e p + U b c d e f q + U c d e f g r + U d e f g h s - U e f g h i t =
    -(3 • r) := by
  unfold U R
  abel

theorem ac :
    -R a b c d e p - R b c d e f q - R c d e f g r + 2 • R d e f g h s + R e f g h i t
    + V a b c d e p + V b c d e f q + V c d e f g r + V d e f g h s - V e f g h i t =
    -(3 • s) := by
  unfold V R
  abel

theorem bc :
    -U a b c d e p - 2 • U b c d e f q - 3 • U c d e f g r - U d e f g h s
    + V a b c d e p + 2 • V b c d e f q + V d e f g h s =
    3 • r := by
  unfold U V R
  abel

end DeepThought.PhaseNine
