import HiddenTransfer
namespace DeepThought.HiddenSpectrum
open Finset DeepThought.ParityCurrent DeepThought.ParityRigidity DeepThought.HiddenTransfer
noncomputable section
variable {n m : ℕ} (p : Bool → ℝ)
abbrev Space (n m : ℕ) := (Word n × Bool) × Fin m
variable (T : Equiv.Perm (Space n m))
/-- T maps outputs to inputs. Auxiliary states are independently uniform. -/
def signal (w : Word n) :=
  (∑ j : Fin m, ∑ r : Bool, p (T ((w,r),j)).1.2) / m - 1

def count (w : Word n) : ℕ :=
  ∑ j : Fin m, ∑ r : Bool, if (T ((w,r),j)).1.2 then 1 else 0

theorem capacity (w : Word n) : count T w ≤ 2*m := by
  unfold count
  calc
    _ ≤ ∑ _j : Fin m, 2 := by
      apply sum_le_sum
      intro j _
      rw [Fintype.sum_bool]
      split_ifs <;> omega
    _ = _ := by simp [mul_comm]

theorem countLaw (hm : 0 < m) (h : p true + p false = 1) (w : Word n) :
    signal p T w = (count T w - (m : ℝ)) * bias p / m := by
  have a (b : Bool) : p b = p false + (if b then (1:ℝ) else 0) * bias p := by
    cases b <;> simp [bias]
  have e : (∑ j : Fin m, ∑ r : Bool, p (T ((w,r),j)).1.2) =
      (m:ℝ)*(p false + p false) + (count T w : ℝ)*bias p := by
    simp only [count,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,sum_mul]
    simp_rw [a (T ((w,_),_)).1.2, sum_add_distrib]
    simp [two_mul,mul_add]
  unfold signal
  rw [e]
  have u : (m:ℝ) ≠ 0 := by positivity
  field_simp
  unfold bias
  nlinarith [congrArg (fun x : ℝ => (m:ℝ)*x) h]

theorem quantized (hm : 0 < m) (h : p true + p false = 1) (w : Word n) :
    ∃ k : ℕ, k ≤ m ∧ |signal p T w| = k * |bias p| / (m : ℝ) := by
  rw [countLaw p T hm h,abs_div,abs_mul,abs_of_pos (show 0 < (m:ℝ) by positivity)]
  have c := capacity T w
  by_cases u : m ≤ count T w
  · refine ⟨count T w - m,by omega,?_⟩
    rw [Nat.cast_sub u,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast u))]
  refine ⟨m - count T w,by omega,?_⟩
  have v : count T w ≤ m := by omega
  rw [Nat.cast_sub v,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast v))]

theorem denominator (hm : 0 < m) (h : p true + p false = 1) (ne : bias p ≠ 0)
    (w : Word n) (a b : ℕ) (hb : 0 < b) (cop : Nat.Coprime a b)
    (gain : |signal p T w| = a * |bias p| / (b : ℝ)) : b ∣ m := by
  obtain ⟨k,_,e⟩ := quantized p T hm h w
  rw [e] at gain
  have r := (div_eq_div_iff (by positivity) (by positivity)).mp gain
  have z : (a:ℝ)*m = k*(b:ℝ) := by
    apply mul_right_cancel₀ (abs_pos.mpr ne).ne'
    linarith
  have t : a*m = k*b := by exact_mod_cast z
  exact cop.symm.dvd_of_dvd_mul_left (by rw [t]; exact dvd_mul_left _ _)

variable (i : Fin n) (S : Finset (Fin m))
def gate (s : Space n m) : Space n m :=
  if s.2 ∈ S then (swapBit i s.1,s.2) else s

theorem twiceGate : Function.Involutive (gate i S) := by
  rintro ⟨x,j⟩
  by_cases a : j ∈ S <;> simp [gate,a,swapTwice i x]

def machine := (twiceGate i S).toPerm

theorem response (hm : 0 < m) (h : p true + p false = 1) (w : Word n) :
    signal p (machine i S) w =
      if parity w then S.card * bias p / (m:ℝ) else -(S.card * bias p / (m:ℝ)) := by
  have e (j : Fin m) : (∑ r : Bool, p (machine i S ((w,r),j)).1.2) =
      1 + (if j ∈ S then 2*p (parity w)-1 else 0) := by
    rw [Fintype.sum_bool]
    change p (gate i S ((w,true),j)).1.2 + p (gate i S ((w,false),j)).1.2 = _
    by_cases a : j ∈ S <;> simp [gate,a,swapBit,h]
    ring
  unfold signal
  simp_rw [e]
  rw [sum_add_distrib,← sum_filter]
  simp only [filter_mem_eq_inter,univ_inter,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have u : (m:ℝ) ≠ 0 := by positivity
  unfold bias
  cases parity w <;> simp only [Bool.false_eq_true,↓reduceIte] <;> field_simp <;>
    nlinarith [congrArg (fun x : ℝ => (S.card:ℝ)*x) h]

theorem hiddenGate (hm : 0 < m) (h : p true + p false = 1) :
    hidden (signal p (machine i S)) 0 := by
  intro j w
  rw [response p i S hm h,response p i S hm h,opposite]
  cases parity w <;> simp

include i in
theorem realize (hm : 0 < m) (h : p true + p false = 1) (k : ℕ) (hk : k ≤ m) :
    ∃ U : Equiv.Perm (Space n m), Function.Involutive U ∧ hidden (signal p U) 0 ∧
      ∀ w, |signal p U w| = k * |bias p| / (m:ℝ) := by
  let A := (univ : Finset (Fin k)).map (Fin.castLEEmb hk)
  have ha : A.card = k := by simp [A]
  refine ⟨machine i A,twiceGate i A,hiddenGate p i A hm h,fun w => ?_⟩
  rw [response p i A hm h,ha]
  cases parity w <;> simp [abs_div,abs_mul]

theorem separation (a b k : ℕ) (hb : 0 < b) (hm : 0 < m)
    (cop : Nat.Coprime a b) (miss : ¬ b ∣ m) :
    1 / ((b:ℝ)*m) ≤ |(k:ℝ)/m - (a:ℝ)/b| := by
  have ne : k*b ≠ a*m := by
    intro e
    exact miss (cop.symm.dvd_of_dvd_mul_left (by rw [← e]; exact dvd_mul_left _ _))
  have gap : (1:ℝ) ≤ |(k:ℝ)*b - (a:ℝ)*m| := by
    rcases lt_or_gt_of_ne ne with l|l
    · have e : (k:ℝ)*b + 1 ≤ (a:ℝ)*m := by exact_mod_cast Nat.succ_le_of_lt l
      exact le_trans (by linarith) (neg_le_abs _)
    have e : (a:ℝ)*m + 1 ≤ (k:ℝ)*b := by exact_mod_cast Nat.succ_le_of_lt l
    exact le_trans (by linarith) (le_abs_self _)
  rw [div_sub_div _ _ (by positivity) (by positivity),abs_div,
    abs_of_pos (show 0 < (m:ℝ)*b by positivity),mul_comm (b:ℝ)]
  rw [mul_comm (a:ℝ)] at gap
  exact div_le_div_of_nonneg_right gap (by positivity)

theorem resolution (hm : 0 < m) (h : p true + p false = 1) (ne : bias p ≠ 0)
    (w : Word n) (a b : ℕ) (hb : 0 < b) (cop : Nat.Coprime a b)
    (miss : ¬ b ∣ m) :
    1 / ((b:ℝ)*m) ≤ |(|signal p T w| / |bias p|) - (a:ℝ)/b| := by
  obtain ⟨k,_,e⟩ := quantized p T hm h w
  have u := (abs_pos.mpr ne).ne'
  rw [e,show (k:ℝ)*|bias p| / m / |bias p| = (k:ℝ)/m by field_simp]
  exact separation a b k hb hm cop miss
end
end DeepThought.HiddenSpectrum
