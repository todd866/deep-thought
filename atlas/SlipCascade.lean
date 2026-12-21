import SlipCoupled
namespace DeepThought.SlipCascade
open SlipRotor SlipDelay SlipCoupled
noncomputable section
variable {N : ℕ}

def neutral (h : ℕ) := h=2 ∨ h=5
open scoped Classical
def wave (N t : ℕ) (seed : Bool) : Rule (Fin N) 3 where
  move i := decide (i.val%2=t%2)
  field z i := if h : i.val=0 then (if seed && decide (t=0) then 1 else 7)
    else if neutral (z ⟨i.val-1,by omega⟩) then 7 else 1

def ready (t : ℕ) (x : Bank (Fin N) 3) :=
  (∀ j, t ≤ j.val → neutral (height (x j))) ∧
  (∀ j, j.val+1=t → ¬ neutral (height (x j)))

theorem first_hit (p : Phase 3) (h : neutral (height p)) :
    ¬ neutral (height (p+1)) ∧ neutral (height (p+7)) := by
  revert h
  unfold neutral; fin_cases p <;> decide

theorem front_kick (t : ℕ) (x : Bank (Fin N) 3) (h : ready t x)
    (i : Fin N) (hi : t ≤ i.val) :
    kick (wave N t true) x i = if t=i.val then 1 else
      if i.val%2=t%2 then 7 else 0 := by
  by_cases e : i.val%2=t%2
  · simp only [kick,wave,e,decide_true,ite_true]
    split
    · rename_i a
      simp [show t=0 by omega,a]
    · rename_i a
      let j : Fin N := ⟨i.val-1,by omega⟩
      have eq : drivers (wave N t true) x j = height (x j) := by
        have ne : j.val%2 ≠ t%2 := by simp only [j]; omega
        simp [drivers,wave,ne,obs]
      change (if neutral (drivers (wave N t true) x j) then 7 else 1) = _
      rw [eq]
      by_cases atI : t=i.val
      · rw [ite_eq_right (h.2 j (by simp only [j]; omega)),ite_eq_left atI]
      · rw [ite_eq_left (h.1 j (by simp only [j]; omega)),ite_eq_right atI]
  · have d : t ≠ i.val := by omega
    simp [kick,wave,e,d]

theorem propagate (t : ℕ) (x : Bank (Fin N) 3) (h : ready t x) :
    ready (t+1) (step (wave N t true) x) := by
  constructor
  · intro i hi
    change neutral (height (x i + kick (wave N t true) x i))
    rw [front_kick t x h i (by omega),ite_eq_right (by omega : t ≠ i.val)]
    split
    · exact (first_hit _ (h.1 i (by omega))).2
    · simpa using h.1 i (by omega)
  · intro i hi
    change ¬ neutral (height (x i + kick (wave N t true) x i))
    rw [front_kick t x h i (by omega),ite_eq_left (by omega : t=i.val)]
    exact (first_hit _ (h.1 i (by omega))).1

def series (N : ℕ) (seed : Bool) (t : ℕ) : ℕ → List (Rule (Fin N) 3)
  | 0 => []
  | k+1 => wave N t seed :: series N seed (t+1) k

theorem front_silent (k t : ℕ) (x : Bank (Fin N) 3) (h : ready t x)
    (i : Fin N) (hi : t ≤ i.val) :
    silent (series N true t k) x i ↔ t+k ≤ i.val := by
  induction k generalizing t x with
  | zero => simp [series,silent,hi]
  | succ k ih =>
    rw [series,silent,front_kick t x h i hi]
    by_cases e : t = i.val
    · rw [ite_eq_left e]
      have b : ¬ blind (1 : Phase 3) := by unfold blind; decide
      simp [b]; omega
    · rw [ite_eq_right e,ih _ _ (propagate t x h) (by omega)]
      have b : blind (if i.val%2=t%2 then (7:Phase 3) else 0) := by
        split <;> unfold blind <;> decide
      rw [and_iff_right b]; omega

theorem quiet (k t : ℕ) (x : Bank (Fin N) 3) (h : ∀ j, neutral (height (x j)))
    (i : Fin N) : silent (series N false t k) x i := by
  induction k generalizing t x with
  | zero => trivial
  | succ k ih =>
    have field (j : Fin N) : kick (wave N t false) x j = 7 ∨ kick (wave N t false) x j = 0 := by
      by_cases e : j.val%2=t%2
      · left
        simp only [kick,wave,e,decide_true,ite_true]
        split
        · rfl
        · rename_i a
          let l : Fin N := ⟨j.val-1,by omega⟩
          have eq : drivers (wave N t false) x l = height (x l) := by
            have ne : l.val%2 ≠ t%2 := by simp only [l]; omega
            simp [drivers,wave,ne,obs]
          change (if neutral (drivers (wave N t false) x l) then 7 else 1) = _
          rw [eq,ite_eq_left (h l)]
      · right; simp [kick,wave,e]
    rw [series,silent]
    constructor
    · rcases field i with e|e <;> rw [e] <;> unfold blind <;> decide
    · apply ih
      intro j
      change neutral (height (x j + kick (wave N t false) x j))
      rcases field j with e|e
      · rw [e]; exact (first_hit _ (h j)).2
      · rw [e,add_zero]; exact h j

theorem remaining (seed : Bool) (k : ℕ) (x : Bank (Fin N) 3)
    (h : ∀ j, neutral (height (x j))) (i : Fin N) :
    hidden (series N seed 0 k) x i ↔ (if seed then k else 0) ≤ i.val := by
  have nb : ¬ blind (x i) := by
    have z := h i
    simp only [neutral,height,min_def] at z
    unfold blind; split_ifs at z <;> omega
  rw [SlipCoupled.hidden,and_iff_right nb]
  cases seed with
  | false => exact iff_of_true (quiet k 0 x h i) (Nat.zero_le _)
  | true =>
    have r : ready 0 x := ⟨fun j _ => h j,fun j a => by omega⟩
    simpa using front_silent k 0 x r i (Nat.zero_le _)

theorem count_histories (seed : Bool) (k : ℕ) (x : Bank (Fin N) 3)
    (h : ∀ j, neutral (height (x j))) :
    Nat.card (fibre (series N seed 0 k) x) = 2 ^ (N - (if seed then k else 0)) := by
  rw [ambiguity]
  let d := if seed then k else 0
  let e : {i // hidden (series N seed 0 k) x i} ≃ Fin (N-d) :=
    { toFun := fun i => ⟨i.val.val-d,by have := (remaining seed k x h i.val).mp i.property; unfold d; omega⟩
      invFun := fun i => ⟨⟨i.val+d,by omega⟩,(remaining seed k x h _).mpr (by simp [d])⟩
      left_inv := by
        intro i
        apply Subtype.ext; apply Fin.ext
        exact Nat.sub_add_cancel ((remaining seed k x h i.val).mp i.property)
      right_inv := by intro i; apply Fin.ext; simp }
  rw [Nat.card_congr e,Nat.card_fin]

theorem never_learns (x y : Bank (Fin N) 3) (h : ∀ j, neutral (height (x j)))
    (e : obs x = obs y) (k : ℕ) :
    trace (series N false 0 k) x = trace (series N false 0 k) y :=
  (trace_eq _ _ _).mpr ⟨e,fun i _ => quiet k 0 x h i⟩

theorem recovers (x y : Bank (Fin N) 3) (h : ∀ j, neutral (height (x j)))
    (e : trace (series N true 0 N) x = trace (series N true 0 N) y) : x = y := by
  obtain ⟨_,eq⟩ := (trace_eq _ _ _).mp e
  have r : ready 0 x := ⟨fun j _ => h j,fun j a => by omega⟩
  funext i
  by_contra ne
  have t := (front_silent N 0 x r i (Nat.zero_le _)).mp (eq i ne)
  omega
end
end DeepThought.SlipCascade
