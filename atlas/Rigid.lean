import Twist
namespace DeepThought.Rigid
open PackedPhase TorusPatch Twist PhaseCommand
open scoped Fin.CommRing
noncomputable section
local instance : Fact (0 < (50:ℝ)) := ⟨by norm_num⟩

def residue (k : Label) (j : Fin 6) : ℤ := (gen j * k.val + 72) % 145 - 72

theorem axis (k : Label) (j : Fin 6) :
    dist (orbit k j) (orbit 0 j) = (|residue k j| : ℤ) * (10/29:ℝ) := by
  have v : |residue k j| ≤ 72 := by rw [abs_le]; unfold residue; omega
  have r : |(residue k j : ℝ)| ≤ 72 := by exact_mod_cast v
  have eq : orbit k j = (↑((residue k j:ℝ)*(10/29)) : AddCircle (50:ℝ)) := by
    unfold orbit
    apply sub_eq_zero.mp
    rw [← AddCircle.coe_sub]
    apply (AddCircle.coe_eq_zero_iff _).mpr
    let l := (gen j * k.val + 72) / 145
    refine ⟨l,?_⟩
    have b : gen j * (k.val:ℤ) = residue k j + l*145 := by unfold residue l; omega
    have c : (gen j:ℝ)*k.val = residue k j + (l:ℝ)*145 := by exact_mod_cast b
    rw [c,zsmul_eq_mul]; ring
  rw [eq,show orbit 0 j = 0 by simp [orbit],dist_zero_right,
    (AddCircle.norm_coe_eq_abs_iff 50 (by norm_num)).mpr (by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<10/29)]; norm_num; linarith),
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<10/29),Int.cast_abs]

def width (k : Label) : ℤ :=
  max (max (max |residue k 0| |residue k 1|) (max |residue k 2| |residue k 3|))
    (max |residue k 4| |residue k 5|)

theorem metric (x y : Label) :
    dist (orbit x) (orbit y) = (width (x-y):ℝ) * (10/29) := by
  have eq : dist (orbit x) (orbit y) = dist (orbit (x-y)) (orbit 0) := by
    rw [← dist_add_right (orbit (x-y)) _ (orbit y),← PhaseCommand.translate,
      ← PhaseCommand.translate,sub_add_cancel,zero_add]
  rw [eq]
  generalize x-y = k
  unfold width
  simp only [Int.cast_max,max_mul_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 10/29),← axis]
  apply le_antisymm
  · apply combine _ _ _ (by positivity)
    intro j
    fin_cases j <;> simp only [Fin.zero_eta,Fin.reduceFinMk] <;> grind
  · simp only [max_le_iff]; repeat' first | apply component | constructor

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem shell : ∀ i : Label, width i = 53 →
    i = 8 ∨ i = 9 ∨ i = -8 ∨ i = -9 := by decide +kernel
def Close (f : Label → Label) := ∀ x : Label, ∀ k : Label, k = 8 ∨ k = 16 →
    |dist (orbit (f (x+k))) (orbit (f x)) - dist (orbit (x+k)) (orbit x)| < 10/29

theorem recover {f : Label → Label} (h : Close f) (x k : Label) (hk : k = 8 ∨ k = 16) :
    width (f (x+k) - f x) = width k := by
  have e := h x k hk
  rw [metric,metric,add_sub_cancel_left,abs_lt] at e
  set m := width (f (x+k) - f x)
  set n := width k
  have a : (m:ℝ) < n + (1:ℝ) := by linarith
  have b : (n:ℝ) < m + (1:ℝ) := by linarith
  have u : m < n+1 := by exact_mod_cast a
  have v : n < m+1 := by exact_mod_cast b
  omega

theorem straight (a b : Label) (ha : width a = 53) (hb : width b = 53)
    (hab : width (a+b) = 62) : a = b := by
  rcases shell a ha with rfl|rfl|rfl|rfl <;>
    rcases shell b hb with rfl|rfl|rfl|rfl <;>
    first | rfl | exact False.elim ((by decide : ¬ width _ = 62) hab)

theorem walk (P : Label → Prop) (base : P 0) (step : ∀ x, P x → P (x+8)) : ∀ x, P x := by
  have all : ∀ i : Label, P (i*8) := by
    intro i
    induction i using Fin.induction with
    | zero => simpa using base
    | succ j ih =>
      rw [show j.succ = j.castSucc + 1 by apply Fin.ext; rw [Fin.val_add]; simp; omega,
        add_mul,one_mul]
      exact step _ ih
  intro x
  simpa only [mul_assoc,show (-18:Label)*8 = 1 by decide,mul_one] using all (x * -18)

theorem rigid {f : Label → Label} (h : Close f) : ∃ c : Cmd, f = op c := by
  have w (x : Label) : width (f (x+8) - f x) = 53 :=
    (recover h x 8 (.inl rfl)).trans (by decide)
  have e (x : Label) : f (x+8) - f x = f 8 - f 0 := by
    refine walk (fun t => f (t+8) - f t = f 8 - f 0) (by simp) ?_ x
    intro t ht
    refine (straight _ _ (w (t+8)) (w t) ?_).trans ht
    rw [sub_add_sub_cancel,add_assoc,show (8:Label)+8 = 16 by decide]
    exact (recover h t 16 (.inr rfl)).trans (by decide)
  obtain ⟨a,ha⟩ : ∃ a : Fin 4, f 8 - f 0 = (17:Label)^a.val * 8 := by
    have z := w 0
    rw [zero_add] at z
    rcases shell _ z with q|q|q|q
    · exact ⟨0,q.trans (by decide)⟩
    · exact ⟨3,q.trans (by decide)⟩
    · exact ⟨2,q.trans (by decide)⟩
    · exact ⟨1,q.trans (by decide)⟩
  refine ⟨(a,f 0),funext (walk (fun t => f t = op (a,f 0) t) (by simp [op]) ?_)⟩
  intro t ht
  rw [sub_eq_iff_eq_add.mp ((e t).trans ha),ht]
  simp only [op]; ring

theorem exactClass (f : Label → Label) : Close f ↔ f ∈ Set.range op := by
  constructor
  · intro h; obtain ⟨c,rfl⟩ := rigid h; exact ⟨c,rfl⟩
  · rintro ⟨c,rfl⟩ x k _
    unfold op
    rw [PhaseCommand.translate,PhaseCommand.translate (17^c.1.val*x),dist_add_right,
      ← turn,← turn,powerDist,sub_self,abs_zero]
    norm_num
def other (i : Label) := 38*i

theorem bijective : Function.Bijective other := by
  have inv : Function.LeftInverse (fun i : Label => 42*i) other := by
    intro i; change 42*(38*i) = i; rw [← mul_assoc,show (42:Label)*38 = 1 by decide,one_mul]
  exact Finite.injective_iff_bijective.mp inv.injective

theorem boundary (x k : Label) (hk : k = 8 ∨ k = 16) :
    |dist (orbit (other (x+k))) (orbit (other x)) - dist (orbit (x+k)) (orbit x)| = 10/29 := by
  unfold other
  rw [metric,metric,mul_add,add_sub_cancel_left,add_sub_cancel_left]
  rcases hk with rfl|rfl
  · rw [show width (38*8) = 52 by decide,show width 8 = 53 by decide]; norm_num
  · rw [show width (38*16) = 63 by decide,show width 16 = 62 by decide]; norm_num

theorem outside : other ∉ Set.range op := by
  intro h
  exact (lt_irrefl _) (((exactClass other).mpr h 0 8 (.inl rfl)).trans_eq
    (boundary 0 8 (.inl rfl)).symm)

end
end DeepThought.Rigid
