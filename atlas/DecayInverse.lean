import DecayGreen
import SilentDilation
namespace DeepThought.DecayInverse
open DeepThought.DecayGreen DeepThought.DecayIntervals DeepThought.SilentDilation
open scoped RealInnerProductSpace
open Matrix
noncomputable section
variable {a ε : ℝ} {N : ℕ}
abbrev Mat (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℝ
def k (a : ℝ) (i j : ℕ) := a^((i-j)+(j-i))
def T (a : ℝ) (N : ℕ) : Mat N := Matrix.of fun i j => k a i.val j.val
def M (a ε : ℝ) (N : ℕ) : Mat N := T a N + ε • (1 : Mat N)
def X (a ε : ℝ) (N : ℕ) := (M a ε N)⁻¹
def ix (N i : ℕ) : Fin (N+1) := ⟨min i N,by omega⟩
def entry (B : Mat N) (i j : ℕ) := B (ix N i) (ix N j)
def H (a ε : ℝ) (N : ℕ) := entry (1 - ε • X a ε N)
def off (a ε : ℝ) := ε*a
def edge (a ε : ℝ) := 1-a^2+ε
def diag (a ε : ℝ) := 1-a^2+ε*(1+a^2)

theorem positiveM (p : 0 < a) (s : a < 1) (e : 0 < ε) (n : ℕ) :
    (M a ε n).PosDef := by
  obtain ⟨v,h⟩ := sharp a (by nlinarith) n
  have g : T a n = gram ℝ (fun i : Fin (n+1) => v i.val) := by
    ext i j
    simp only [T,of_apply,gram_apply,k]
    rcases le_total i.val j.val with l|l
    · rw [h _ _ l (by omega),Nat.sub_eq_zero_of_le l,zero_add]
    · rw [real_inner_comm,h _ _ l (by omega),Nat.sub_eq_zero_of_le l,add_zero]
  unfold M
  rw [g]
  exact PosDef.posSemidef_add (posSemidef_gram ℝ _) (PosDef.one.smul e)

theorem reverseX (a ε : ℝ) (N : ℕ) :
    (X a ε N).submatrix Fin.revPerm Fin.revPerm = X a ε N := by
  have eq : (M a ε N).submatrix Fin.revPerm Fin.revPerm = M a ε N := by
    ext i j
    have r (u : Fin (N+1)) : (Fin.revPerm u).val = N-u.val := by
      change (Fin.rev u).val = _
      simp [Fin.rev]
      <;> omega
    simp only [submatrix_apply,M,T,k,of_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      Equiv.apply_eq_iff_eq,r]
    congr 2
    omega
  unfold X
  rw [← inv_submatrix_equiv,eq]

theorem reflectH (a ε : ℝ) (i j : ℕ) (l : i ≤ N) (u : j ≤ N) :
    H a ε N i j = H a ε N (N-i) (N-j) := by
  have r (i : ℕ) (t : i ≤ N) : ix N (N-i) = Fin.revPerm (ix N i) := by
    apply Fin.ext
    change min (N-i) N = (Fin.rev (ix N i)).val
    simp only [Fin.rev,ix]
    omega
  have z := congrArg (fun B : Mat N => B (ix N i) (ix N j)) (reverseX a ε N)
  simp only [submatrix_apply] at z
  simp only [H,entry,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,r i l,r j u,Equiv.apply_eq_iff_eq,z]

theorem symmetricH (a ε : ℝ) (N i j : ℕ) : H a ε N i j = H a ε N j i := by
  have tr : (M a ε N)ᵀ = M a ε N := by
    ext x y
    simp [M,T,k,Matrix.one_apply,eq_comm,add_comm]
  have t : (X a ε N)ᵀ = X a ε N := by unfold X; rw [transpose_nonsing_inv,tr]
  have z := congrArg (fun B : Mat N => B (ix N i) (ix N j)) t
  simp only [transpose_apply] at z
  simp only [H,entry,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,z,eq_comm]

theorem row (p : 0 < a) (s : a < 1) (e : 0 < ε) (i j : ℕ) (l : i ≤ N) :
    H a ε N i j = ∑ m : Fin (N+1), k a i m.val * X a ε N m (ix N j) := by
  have r : T a N * X a ε N = 1 - ε • X a ε N := by
    have z := Matrix.mul_nonsing_inv (M a ε N) ((Matrix.isUnit_iff_isUnit_det _).mp (positiveM p s e N).isUnit)
    change (T a N + ε • 1) * X a ε N = 1 at z
    rw [add_mul,smul_mul_assoc,one_mul] at z
    exact eq_sub_of_add_eq z
  unfold H entry
  rw [← r,Matrix.mul_apply]
  simp [T,ix,min_eq_left l]

theorem link (i j : ℕ) (l : i ≤ N) (u : j ≤ N) :
    ε * X a ε N (ix N i) (ix N j) = (if i = j then 1 else 0) - H a ε N i j := by
  have t : ix N i = ix N j ↔ i = j := by simp [ix,Fin.ext_iff,min_eq_left l,min_eq_left u]
  simp [H,entry,Matrix.one_apply,t]

end
end DeepThought.DecayInverse
