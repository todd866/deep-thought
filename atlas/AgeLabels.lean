import UnclockedMemory
noncomputable section
namespace DeepThought.AgeLabels
open PhaseODE GainTrace PhaseMemory

/-- The only side information is a deterministic label of the write count. -/
def Good {A : Type} (label : ℕ → A) :=
  ∀ u v : List Bool, ∀ x y, 11 ≤ u.length → 11 ≤ v.length →
    label u.length = label v.length → Run r u x y → Run r v x y → u.take 3 = v.take 3

def label (n : ℕ) : Fin 6 := ⟨min (n-11) 5,by omega⟩

theorem sufficient : Good label := by
  intro u v x y hu hv e a b
  have h := congrArg Fin.val e
  simp only [label] at h
  by_cases q : u.length = v.length
  · exact GainTrace.recover r PhaseMemory.unit PhaseMemory.grows 8 PhaseMemory.margin u v q hu x y a b
  exact UnclockedMemory.recover u v (by omega) (by omega) x y a b

def scale : ℕ → ℝ
  | 0 => 0
  | n+1 => scale n / 3 + 1

theorem linear (w : List Bool) (e : ℝ) :
    path e w = path 0 w + scale w.length * e := by
  induction w with
  | nil => simp [path,scale]
  | cons b w ih =>
    rw [path,path,ih,List.length_cons,scale]
    ring

theorem wide (n : ℕ) (h : 11 ≤ n) : 299/200 ≤ scale n := by
  induction n, h using Nat.le_induction with
  | base => norm_num [scale]
  | succ n _ ih => rw [scale]; linarith

theorem midpoint (u v : List Bool) (hu : 11 ≤ u.length)
    (close : |path 0 v - path 0 u| ≤ 299/10000) :
    Run r u ((path 0 u + path 0 v)/2) (-((path 0 u + path 0 v)/2)) := by
  have s := wide _ hu
  have p : 0 < 2 * scale u.length := by linarith
  let e := (path 0 v - path 0 u)/(2*scale u.length)
  have q : |e| ≤ 1/100 := by
    unfold e
    rw [abs_div,abs_of_pos p,div_le_iff₀ p]
    linarith
  have a := realise e q u
  have z : path e u = (path 0 u + path 0 v)/2 := by
    rw [linear]
    unfold e
    have t : 0 < scale u.length := by linarith
    field_simp
    ring
  rwa [z] at a

def ages (i : Fin 6) : ℕ := if i.val = 5 then 18 else i.val+11

def left (n : ℕ) := true :: decide (n ≠ 11) :: true :: List.replicate (n-3) false
def right (n m : ℕ) := true :: decide (n ≠ 11) :: false :: List.replicate (m-3) (decide (n ≠ 11))

set_option maxHeartbeats 3000000 in
theorem witness (i j : Fin 6) (lt : i < j) :
    |path 0 (right (ages i) (ages j)) - path 0 (left (ages i))| ≤ 299/10000 := by
  fin_cases i <;> fin_cases j <;> try (exfalso; revert lt; decide)
  all_goals norm_num [ages,left,right,List.replicate_succ,path,r,abs_le]

theorem separate {A : Type} (f : ℕ → A) (h : Good f) (i j : Fin 6) (lt : i < j) :
    f (ages i) ≠ f (ages j) := by
  intro eq
  have a : 11 ≤ ages i := by unfold ages; split <;> omega
  have b : 11 ≤ ages j := by unfold ages; split <;> omega
  have l : (left (ages i)).length = ages i := by simp [left]; omega
  have m : (right (ages i) (ages j)).length = ages j := by simp [right]; omega
  have d := witness i j lt
  have x := midpoint _ _ (a.trans l.ge) d
  rw [abs_sub_comm] at d
  have y := midpoint _ _ (b.trans m.ge) d
  rw [add_comm (path 0 (right _ _))] at y
  have z := h _ _ _ _ (by rwa [l]) (by rwa [m]) (by rwa [l,m]) x y
  simp [left,right] at z

theorem necessary {A : Type} [Fintype A] (f : ℕ → A) (h : Good f) :
    6 ≤ Fintype.card A := by
  have inj : Function.Injective (f ∘ ages) := by
    intro i j eq
    rcases lt_trichotomy i j with a|a|a
    · exact (separate f h _ _ a eq).elim
    · exact a
    · exact (separate f h _ _ a eq.symm).elim
  simpa using Fintype.card_le_of_injective _ inj

theorem full (n : ℕ) (h : 20 ≤ n) :
    999/1000 ≤ path 0 (List.replicate n true) ∧ path 0 (List.replicate n true) ≤ 1 := by
  induction n,h using Nat.le_induction with
  | base => norm_num [path,List.replicate_succ,r]
  | succ n hn ih =>
    have a := PhaseMemory.grows hn
    have b := (PhaseMemory.unit n).2
    have c : 999/1000 ≤ r 20 := by norm_num [r]
    rw [List.replicate_succ,path,List.length_replicate]
    simp only [↓reduceIte]
    constructor <;> linarith

theorem lateClash {A : Type} (f : ℕ → A) (h : Good f) (m : ℕ) (hm : 23 ≤ m) :
    f 15 ≠ f m := by
  intro eq
  have d : |path 0 (right 15 m) - path 0 (left 15)| ≤ 299/10000 := by
    have a := full (m-3) (by omega)
    have b := PhaseMemory.grows (show 20 ≤ (m-3)+1 by omega)
    have c := PhaseMemory.grows (show 20 ≤ (m-3)+1+1 by omega)
    have p := (PhaseMemory.unit ((m-3)+1)).2
    have q := (PhaseMemory.unit ((m-3)+1+1)).2
    have z : 999/1000 ≤ r 20 := by norm_num [r]
    have lo : 954/1000 ≤ path 0 (left 15) ∧ path 0 (left 15) ≤ 9546/10000 := by
      norm_num [left,path,r,List.replicate_succ]
    simp only [right,show decide (15 ≠ 11) = true by decide,path,List.length_cons,
      List.length_replicate,↓reduceIte,Bool.false_eq_true,abs_le]
    constructor <;> linarith
  have l : (left 15).length = 15 := by simp [left]
  have t : (right 15 m).length = m := by simp [right]; omega
  have x := midpoint _ _ (by rw [l]; decide) d
  rw [abs_sub_comm] at d
  have y := midpoint _ _ (by rw [t]; omega) d
  rw [add_comm (path 0 (right _ _))] at y
  have z := h _ _ _ _ (by rw [l]; decide) (by rw [t]; omega) (by rwa [l,t]) x y
  simp [left,right] at z

theorem noPeriod {A : Type} (f : ℕ → A) (h : Good f) (p : ℕ) (hp : 0 < p)
    (periodic : ∀ n, 15 ≤ n → f (n+p) = f n) : False := by
  have cycle (k : ℕ) : f (15+k*p) = f 15 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,← add_assoc,periodic _ (by omega),ih]
  exact lateClash f h (15+8*p) (by omega) (cycle 8).symm

/-- A deterministic autonomous generator must distinguish ages zero through sixteen. -/
theorem stateCost {S A : Type} [Fintype S] (s : ℕ → S) (step : S → S)
    (tick : ∀ n, s (n+1) = step (s n)) (out : S → A) (h : Good (out ∘ s)) :
    17 ≤ Fintype.card S := by
  have sep (i j : Fin 17) (lt : i < j) (e : s i.val = s j.val) : False := by
    have propagate (t : ℕ) : s (i.val+t) = s (j.val+t) := by
      induction t with
      | zero => exact e
      | succ t ih => rw [← add_assoc,← add_assoc,tick,tick (j.val+t),ih]
    apply noPeriod _ h (j.val-i.val) (by omega)
    intro n hn
    have z := propagate (n-i.val)
    rw [show i.val+(n-i.val) = n by omega,show j.val+(n-i.val) = n+(j.val-i.val) by omega] at z
    exact congrArg out z.symm
  have inj : Function.Injective (fun i : Fin 17 => s i.val) := by
    intro i j e
    rcases lt_trichotomy i j with a|a|a
    · exact (sep i j a e).elim
    · exact a
    · exact (sep j i a e.symm).elim
  simpa using Fintype.card_le_of_injective _ inj

theorem counter :
    ∃ (s : ℕ → Fin 17) (step : Fin 17 → Fin 17) (out : Fin 17 → Fin 6),
      (∀ n, s (n+1) = step (s n)) ∧ Good (out ∘ s) := by
  let s (n : ℕ) : Fin 17 := ⟨min n 16,by omega⟩
  let out (i : Fin 17) := label i.val
  refine ⟨s,fun i => s (i.val+1),out,?_,?_⟩
  · intro n
    apply Fin.ext
    simp only [s]
    omega
  · have eq : out ∘ s = label := by
      funext n
      apply Fin.ext
      simp only [Function.comp_apply,out,s,label]
      omega
    rw [eq]
    exact sufficient

end DeepThought.AgeLabels
