import KickPeriod

/-! Scale the response with the exact shear conjugacy of the quiet ring.
The shear fixes states with a silent second row. -/
namespace DeepThought.KickScale
open Function ArrayClock ArraySampling KickFlow KickImage KickPeriod
variable {n : ℕ}

theorem trailing (d : Equiv.Perm (Fin n)) (m : ℕ) (x : State n) (j : Fin n) :
    encode d m x j 1 = x j 1 := by
  induction m generalizing d x with
  | zero => rfl
  | succ m ih => exact ih (d*d) (shear d x)

theorem quiet (d : Equiv.Perm (Fin n)) (m : ℕ) (x : State n)
    (h : ∀ j, x j 1 = false) : encode d m x = x := by
  induction m generalizing d with
  | zero => rfl
  | succ m ih =>
    have fixed : shear d x = x := by
      apply same <;> intro i <;> simp [shear,recode,word,h]
    change encode (d*d) m (shear d x) = x
    rw [fixed,ih]

theorem transfer (d : Equiv.Perm (Fin n)) (t : ℕ) (u : Row n) :
    response d t (shift d u) = (run d t (u,0)).2 := by
  have h : tick d (u,0) = (0,shift d u) := by simp [tick]
  rw [response,← h,run,← iterate_succ_apply,iterate_succ_apply']
  rfl

theorem scale (d : Equiv.Perm (Fin n)) (m k : ℕ) (u : Row n) :
    response d (2^m*k) (shift d u) =
      response (d^(2^m)) k (shift (d^(2^m)) u) := by
  let x := (coords n).symm (u,0)
  have h : coords n x = (u,0) := (coords n).apply_symm_apply _
  have quietx : ∀ j, x j 1 = false := by
    intro j
    apply digit.injective
    exact congrFun (congrArg Prod.snd h) j
  rw [transfer,transfer,← h,← physical,← physical]
  funext j
  have eq := conjugate d m k x
  rw [quiet d m x quietx] at eq
  rw [← eq]
  exact congrArg digit (trailing d m _ j).symm

theorem full (d : Equiv.Perm (Fin n)) (m : ℕ) :
    Set.range (response d (2^m)) = Set.univ := by
  apply Set.range_eq_univ.mpr
  intro v
  obtain ⟨u,rfl⟩ := onto (d^(2^m)) v
  have h := scale d m 1 u
  rw [mul_one] at h
  exact ⟨shift d u,h⟩

def diff (d : Equiv.Perm (Fin n)) (u : Row n) := u + shift d u

theorem three (d : Equiv.Perm (Fin n)) (u : Row n) :
    response d 3 (shift d u) = diff d (shift d (shift d u)) := by
  change shift d (shift d u + shift d (0 + shift d u)) = _
  rw [zero_add]
  rfl

theorem resonant (d : Equiv.Perm (Fin n)) (m : ℕ) :
    Set.range (response d (3*2^m)) = Set.range (diff (d^(2^m))) := by
  rw [mul_comm]
  let a := d^(2^m)
  have key (u : Row n) : response d (2^m*3) (shift d u) = diff a (shift a (shift a u)) :=
    (scale d m 3 u).trans (three a u)
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := onto d x
    exact ⟨_,(key y).symm⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := onto a x
    obtain ⟨w,rfl⟩ := onto a y
    exact ⟨_,key w⟩

end DeepThought.KickScale
