import TimeDirection
import ParityRigidity
namespace DeepThought.HiddenDirection
open DeepThought.CircularOrder TimeDirection ParityCurrent Finset
noncomputable section
variable {k : Nat}

-- Density relative to independent fair bits. Each pair is a fibre of a deletion.
def fairDrops (P : Word k → ℝ) := ∀ i w, P w + P (ParityCurrent.flip i w) = 2

def readable (P : Word k → ℝ) :=
  ∀ w v, P w ≠ 0 → backwards (List.ofFn w) (List.ofFn v) → P v = 0

def anchor (k : Nat) : Word k := fun _ => true
def code (w : Word k) : ℝ := if parity w = parity (anchor k) then 0 else 2

theorem fair : fairDrops (code (k := k)) := by
  intro i w
  unfold code
  rw [ParityCurrent.opposite]
  cases parity w <;> cases parity (anchor k) <;> norm_num

theorem normalized (hk : 0 < k) (P : Word k → ℝ) (h : fairDrops P) :
    ∑ w, P w = 2^k := by
  let i : Fin k := ⟨0,hk⟩
  have e := Equiv.sum_comp (twice i).toPerm P
  change (∑ w, P (ParityCurrent.flip i w)) = _ at e
  have g := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun w _ => h i w)
  rw [sum_add_distrib,e] at g
  simp [Word] at g
  linarith

theorem rigidity (P : Word k → ℝ) (h : fairDrops P) (z : P (anchor k) = 0) : P = code := by
  have e : ParityRigidity.hidden (fun w => P w - code w) 0 := by
    intro i w
    change |P w - code w + (P (ParityCurrent.flip i w) - code (ParityCurrent.flip i w))| ≤ 0
    rw [abs_nonpos_iff]
    linarith [h i w,fair i w]
  obtain ⟨c,hc⟩ := ParityRigidity.exactShape e
  have g := hc (anchor k)
  have a : code (anchor k) = 0 := by simp [code]
  rw [z,a,sub_self] at g
  have zero : c = 0 := by split at g <;> linarith
  funext w
  have p := hc w
  simpa [zero,sub_eq_zero] using p

theorem excluded (P : Word k → ℝ) (h : readable P) : P (anchor k) = 0 := by
  by_contra a
  apply a
  apply h _ _ a
  apply TimeDirection.flat
  simp [frame,anchor,List.mem_ofFn]

theorem count_parity (w : Word k) :
    parity w = decide ((List.ofFn w).count true % 2 = 1) := by
  rw [List.count_ofFn]
  simp [parity,Finset.sum_boole]

private theorem total (l : List Bool) : l.count true + l.count false = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp <;> omega

theorem odd_zeros (w : Word k) :
    code w ≠ 0 ↔ (frame (List.ofFn w)).count false % 2 = 1 := by
  have e := total (List.ofFn w)
  rw [List.length_ofFn] at e
  have a : parity (anchor k) = decide (k % 2 = 1) := by simp [parity,anchor]
  rw [code,count_parity,a]
  simp [frame,-List.count_ofFn]
  omega

theorem reverse_support (w v : Word k) (hw : code w ≠ 0)
    (e : backwards (List.ofFn w) (List.ofFn v)) :
    code v ≠ 0 ↔ k % 2 = 1 := by
  have odd := (odd_zeros w).mp hw
  have h : false ∈ frame (List.ofFn w) := by
    by_contra p
    rw [List.count_eq_zero_of_not_mem p] at odd
    contradiction
  rw [odd_zeros,exchange _ _ h e false]
  have a := total (frame (List.ofFn w))
  rw [show (frame (List.ofFn w)).length = k+1 by simp [frame]] at a
  change (frame (List.ofFn w)).count true % 2 = 1 ↔ _
  omega

theorem dichotomy (hk : 0 < k) (P : Word k → ℝ) (h : fairDrops P) :
    readable P ↔ k % 2 = 0 ∧ P = code := by
  constructor
  · intro r
    have p := rigidity P h (excluded P r)
    refine ⟨?_,p⟩
    subst P
    let i : Fin k := ⟨0,hk⟩
    let w := ParityCurrent.flip i (anchor k)
    have hw : code w ≠ 0 := by
      have e := fair i (anchor k)
      rw [show code (anchor k) = 0 by simp [code]] at e
      unfold w
      linarith
    obtain ⟨y,hy,len⟩ := no_intrinsic_direction (List.ofFn w)
    rw [List.length_ofFn] at len
    have existsWord : ∃ v : Word k, List.ofFn v = y := by
      exact ⟨fun j => y.get (Fin.cast len.symm j), by
        apply List.ext_getElem <;> simp [len]⟩
    obtain ⟨v,rfl⟩ := existsWord
    have a := reverse_support w v hw hy
    have b := r w v hw hy
    by_contra bad
    exact (a.mpr (by omega)) b
  · rintro ⟨he,rfl⟩ w v hw e
    by_contra hv
    have a := (reverse_support w v hw e).mp hv
    omega

-- Any statistic that ignores even one payload coordinate has the fair expectation.
theorem invisible (i : Fin k) (g : Word k → ℝ)
    (blind : ∀ w, g (ParityCurrent.flip i w) = g w) :
    (∑ w, g w * code w) = ∑ w, g w := by
  let f := fun b : Bool => if b = parity (anchor k) then (0 : ℝ) else 2
  have e : f false + f true = 2 := by
    unfold f
    cases parity (anchor k) <;> norm_num
  change (∑ w, g w * f (parity w)) = _
  rw [ParityCurrent.cancel i g blind f,e]
  ring

-- For odd frame length every nonconstant reversal pair supplies one usable reading.
theorem complete (hk : k % 2 = 0) (w v : Word k)
    (mixed : false ∈ frame (List.ofFn w))
    (e : backwards (List.ofFn w) (List.ofFn v)) :
    code w ≠ 0 ↔ code v = 0 := by
  have a := total (frame (List.ofFn w))
  rw [show (frame (List.ofFn w)).length = k+1 by simp [frame]] at a
  conv_rhs => rw [← not_ne_iff]
  rw [odd_zeros, odd_zeros v,exchange _ _ mixed e false]
  change _ ↔ ¬ (frame (List.ofFn w)).count true % 2 = 1
  omega

end
end DeepThought.HiddenDirection
