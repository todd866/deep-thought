import SilentMachine
namespace DeepThought.SilentAutonomy
open DeepThought.SilentShift DeepThought.SilentGate DeepThought.SilentStack
open DeepThought.SilentMachine Real
open scoped ContDiff
noncomputable section

abbrev Space := ℝ × Plane × Plane
variable {n : ℕ}

def embed (c : Config (Fin n)) : Space := (c.1.val,enc c.2.1,enc c.2.2)

def select (i : Fin n) (x : ℝ) :=
  gate (x - i.val + 1) * gate (i.val - x + 1)

theorem cardinal (i j : Fin n) : select i j.val = if i = j then 1 else 0 := by
  unfold select
  split
  · subst j
    simp [high 1 (by norm_num)]
  next h =>
    rcases lt_or_gt_of_ne h with h'|h'
    · have a : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val by omega)
      rw [low ((i.val:ℝ) - j.val + 1) (by linarith),mul_zero]
    · have a : (j.val:ℝ) + 1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val by omega)
      rw [low ((j.val:ℝ) - i.val + 1) (by linarith),zero_mul]

def weight (b : Bool) (p : Plane) := if b then probe p - 1 else 2 - probe p

theorem bitWeight (b : Bool) (w : List Bool) :
    weight b (enc w) = if b = w.headD false then 1 else 0 := by
  have t : enc w = writeBit (w.headD false) (enc w.tail) := by
    cases w with
    | nil => exact blank.symm
    | cons => rfl
  obtain ⟨y,h,e⟩ := closed w.tail (1/5) (by constructor <;> norm_num)
  rw [t,show enc w.tail = cell y from e,action _ h]
  unfold weight
  rw [probeValue _ h]
  cases b <;> cases w.headD false <;> norm_num

def branch (P : Program (Fin n)) (q : Fin n) (a b : Bool) (x : Space) : Space :=
  match P q b with
  | none => x
  | some (s,c,.right) => (s.val,writeBit c x.2.1,restore b x.2.2)
  | some (s,c,.left) => (s.val,restore a x.2.1,writeBit a (writeBit c (restore b x.2.2)))
  | some (s,c,.stay) => (s.val,x.2.1,writeBit c (restore b x.2.2))

def evolve (P : Program (Fin n)) (x : Space) : Space :=
  ∑ q : Fin n, ∑ a : Bool, ∑ b : Bool,
    (select q x.1 * weight a x.2.1 * weight b x.2.2) • branch P q a b x

theorem smoothBranch (P : Program (Fin n)) (q : Fin n) (a b : Bool) :
    ContDiff ℝ ∞ (branch P q a b) := by
  have w (c : Bool) := (reversibleWrite c).1
  have r (c : Bool) := (reversibleWrite c).2.1
  unfold branch
  cases P q b with
  | none => exact contDiff_id
  | some t =>
    rcases t with ⟨s,c,m⟩
    cases m <;> simp only <;> fun_prop

theorem smoothEvolution (P : Program (Fin n)) : ContDiff ℝ ∞ (evolve P) := by
  have g : ContDiff ℝ ∞ gate :=
    (smoothTransition.contDiff (n := ⊤)).comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => 2*x-1/2))
  have p : ContDiff ℝ ∞ probe := smoothSensor.comp (by unfold swap; fun_prop)
  have w (b : Bool) : ContDiff ℝ ∞ (weight b) := by
    unfold weight
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  have s (q : Fin n) : ContDiff ℝ ∞ (select q) := by unfold select; fun_prop
  have t := smoothBranch P
  unfold evolve
  fun_prop

theorem simulate (P : Program (Fin n)) (c : Config (Fin n)) :
    evolve P (embed c) = embed (step P c) := by
  rcases c with ⟨q,l,r⟩
  simp [evolve,embed,cardinal,bitWeight,mul_ite,ite_smul,-List.headD_eq_head?_getD]
  have dropBit (u : List Bool) : restore (u.headD false) (enc u) = enc u.tail := by
    simpa only [removeBit,(view u).1] using (view u).2
  simp only [branch,step,dropBit]
  cases P q (r.headD false) with
  | none => rfl
  | some t =>
    rcases t with ⟨s,c,m⟩
    cases m <;> rfl

theorem trajectory (P : Program (Fin n)) (c : Config (Fin n)) (k : ℕ) :
    (evolve P)^[k] (embed c) = embed ((step P)^[k] c) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,simulate]

def publicView (x : Space) := (sensor x.2.1,sensor x.2.2)

theorem quiet (P : Program (Fin n)) (c : Config (Fin n)) (k : ℕ) :
    publicView ((evolve P)^[k] (embed c)) = (2,2) := by
  rw [trajectory]
  simp only [publicView,embed,enc,silentWord _ (1/5) (by constructor <;> norm_num)]

def flag (P : Program (Fin n)) (q : Fin n) (b : Bool) : ℝ :=
  if (P q b).isNone then 1 else 0

def signal (P : Program (Fin n)) (x : Space) : ℝ :=
  ∑ q : Fin n, ∑ b : Bool, (select q x.1 * weight b x.2.2) •
    flag P q b

theorem smoothSignal (P : Program (Fin n)) : ContDiff ℝ ∞ (signal P) := by
  have g : ContDiff ℝ ∞ gate :=
    (smoothTransition.contDiff (n := ⊤)).comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => 2*x-1/2))
  have p : ContDiff ℝ ∞ probe := smoothSensor.comp (by unfold swap; fun_prop)
  have w (b : Bool) : ContDiff ℝ ∞ (weight b) := by
    unfold weight
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  have s (q : Fin n) : ContDiff ℝ ∞ (select q) := by unfold select; fun_prop
  unfold signal
  fun_prop

theorem reports (P : Program (Fin n)) (c : Config (Fin n)) (k : ℕ) :
    signal P ((evolve P)^[k] (embed c)) = 1 ↔
      let t := (step P)^[k] c
      P t.1 (t.2.2.headD false) = none := by
  rw [trajectory]
  simp [signal,embed,cardinal,bitWeight,mul_ite,ite_smul,-smul_eq_mul]
  simp [flag]

end
end DeepThought.SilentAutonomy
