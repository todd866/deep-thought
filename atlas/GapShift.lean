import Mathlib
namespace DeepThought.GapShift
noncomputable section

-- Coordinates in units of 1/32, half-open endpoints.
abbrev R := Set.Ico (0:ℝ) 32
abbrev Letter := Fin 4

def stripe (u : ℝ) : Letter :=
  if u < 1 then 3 else if u < 9 then 0 else if u < 12 then 3 else
  if u < 20 then 1 else if u < 23 then 3 else if u < 31 then 2 else 3

def tail (u : ℝ) : ℝ :=
  if u < 1 then 4*u else if u < 9 then 4*(u-1) else if u < 12 then 4*(u-8) else
  if u < 20 then 4*(u-12) else if u < 23 then 4*(u-16) else
  if u < 31 then 4*(u-23) else 4*(u-24)

def pack (i : Letter) (x : ℝ) : ℝ :=
  if i = 3 then
    if x < 4 then x/4 else if x < 16 then x/4+8 else if x < 28 then x/4+16 else x/4+24
  else (1+11*(i.val:ℝ))+x/4

theorem splitRange (u : R) : tail u ∈ R := by
  obtain ⟨u,a,b⟩ := u
  change 0 ≤ u at a
  change u < 32 at b
  change 0 ≤ tail u ∧ tail u < 32
  unfold tail
  split_ifs <;> constructor <;> linarith

theorem packRange (i : Letter) (x : R) : pack i x ∈ R := by
  obtain ⟨x,a,b⟩ := x
  change 0 ≤ x at a
  change x < 32 at b
  change 0 ≤ pack i x ∧ pack i x < 32
  fin_cases i <;> norm_num [pack] <;> (try split_ifs) <;> constructor <;> linarith

theorem recover (u : R) : pack (stripe u) (tail u) = u := by
  obtain ⟨u,a,b⟩ := u
  change 0 ≤ u at a
  change u < 32 at b
  unfold stripe tail
  split_ifs <;> unfold pack <;> split_ifs <;> norm_num at * <;> linarith

theorem readBack (i : Letter) (x : R) :
    stripe (pack i x) = i ∧ tail (pack i x) = x := by
  obtain ⟨x,a,b⟩ := x
  change 0 ≤ x at a
  change x < 32 at b
  fin_cases i <;> norm_num [pack] <;> (try split_ifs) <;> unfold stripe tail <;>
    split_ifs <;> constructor <;> first | rfl | linarith

def code : Letter × R ≃ R where
  toFun z := ⟨pack z.1 z.2,packRange _ _⟩
  invFun u := (stripe u,⟨tail u,splitRange u⟩)
  left_inv := by
    rintro ⟨i,x⟩
    exact Prod.ext (readBack i x).1 (Subtype.ext (readBack i x).2)
  right_inv u := Subtype.ext (recover u)

def tick (z : R × R) : R × R :=
  (code ((code.symm z.2).1,z.1),(code.symm z.2).2)

theorem reverse (z : R × R) : tick (tick z).swap = z.swap := by
  simp [tick,Prod.swap]

def machine : Equiv.Perm (R × R) where
  toFun := tick
  invFun z := (tick z.swap).swap
  left_inv z := by dsimp only; rw [reverse,Prod.swap_swap]
  right_inv z := by rw [reverse,Prod.swap_swap]

end
end DeepThought.GapShift
