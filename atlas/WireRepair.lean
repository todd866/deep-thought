import WirePorts

/-! Self-correction time for the ordinary flag after a disturbance. Its
two initial states synchronise in at most k raw updates. The bound is
attained even on the legal cyclic wires. -/
namespace DeepThought.WireRepair
open WireClock WireEvents WireRecovery WireLag WireFlag WireRaw WirePorts
open scoped Classical
noncomputable section

variable {N n k : ℕ} {w : Word}

def drive (n k : ℕ) (w : Word) (b : Bool) : ℕ → Bool
  | 0 => b
  | t+1 => update n (drive n k w b t) (view k w t)

-- If the fixed tap never sees a vacancy during k updates, those k
-- consecutive occupied bits form a full row within the same interval.
theorem force (s : Size N k n) (w : Word) :
    ∃ i < k, Full (view k w i) ∨ ready n (view k w i) := by
  have := s.width
  by_contra! no
  let q := k-(n+1)
  apply (no q (by unfold q; omega)).1
  intro i
  have missing := (no i.val i.isLt).2
  rw [trigger s] at missing
  unfold view
  rw [Nat.add_comm]
  exact Bool.eq_true_of_not_eq_false missing

theorem repairs (s : Size N k n) (w : Word) (b c : Bool) {t : ℕ} (le : k ≤ t) :
    drive n k w b t = drive n k w c t := by
  obtain ⟨i,lt,hit⟩ := force s w
  have base : drive n k w b (i+1) = drive n k w c (i+1) := by
    rw [drive,drive]
    rcases hit with f|r
    · simp [update,f]
    · simp [update,r]
  have advance (j : ℕ) : drive n k w b (i+1+j) = drive n k w c (i+1+j) := by
    induction j with
    | zero => exact base
    | succ j ih =>
      rw [← Nat.add_assoc,drive,drive,ih]
  simpa only [Nat.add_sub_of_le (by omega : i+1 ≤ t)] using advance (t-(i+1))

theorem untouched {r : ℕ} (clear : ∀ i < r, ¬ Full (view k w i) ∧ ¬ ready n (view k w i))
    (b : Bool) : drive n k w b r = b := by
  induction r with
  | zero => rfl
  | succ r ih =>
    obtain ⟨f,z⟩ := clear r (by omega)
    rw [drive,update,ite_eq_right f,ite_eq_right z,ih (fun i lt => clear i (by omega))]

theorem last_possible (s : Size N k n) :
    ∃ w, Live N w ∧ ∀ i < k-1, ¬ Full (view k w i) ∧ ¬ ready n (view k w i) := by
  have len := s.cycle
  have lt := s.width
  have hn := s.pos
  let q := k-(n+1)
  by_cases z : q = 0
  · have a := admissible (i:=k-1) le_rfl (by omega : k-1 < N+N) (by omega)
    refine ⟨_,a,?_⟩
    intro i hi
    constructor
    · intro f
      have eq := inside f (i:=k-1) (by omega) (by omega)
      simp [at_slot (by omega : k-1 < N+N)] at eq
    · rw [trigger s,show k-(n+1) = 0 from z,Nat.add_zero,at_slot (by omega)]
      simp [show i ≠ k-1 by omega]
  have big : N < k := by unfold q at z; omega
  have a := admissible (i:=0) (by omega) (by omega : k < N+N) (by omega)
  let offset := N+N+1-q
  let v := move (sparse N 0 k) offset
  have qlt : 0 < q ∧ q < k := by unfold q; omega
  have before : v (q-1) = false := by
    unfold v move
    rw [show q-1+offset = 0+(N+N) by unfold offset; omega,a.cycle,
        at_slot (by omega)]
    simp
  have after : v (q+k-1) = false := by
    unfold v move
    rw [show q+k-1+offset = k+(N+N) by unfold offset; omega,a.cycle,
        at_slot (by omega)]
    simp
  refine ⟨v,moved a _,?_⟩
  intro i hi
  constructor
  · intro f
    by_cases small : i < q
    · exact absurd (before.symm.trans (inside f (by omega) (by omega))) (by decide)
    exact absurd (after.symm.trans (inside f (by omega) (by omega))) (by decide)
  · rw [trigger s]
    change v (i+q) ≠ false
    unfold v move
    rw [show i+q+offset = i+1+(N+N) by unfold offset; omega,a.cycle,at_slot (by omega)]
    simp [show i+1 ≠ k by omega]

theorem sharp (s : Size N k n) :
    ∃ w, Live N w ∧ ∀ i < k, drive n k w false i ≠ drive n k w true i := by
  obtain ⟨v,h,clear⟩ := last_possible s
  refine ⟨v,h,?_⟩
  intro i hi
  have early : ∀ j < i, ¬ Full (view k v j) ∧ ¬ ready n (view k v j) :=
    fun j lt => clear j (by omega)
  rw [untouched early,untouched early]
  decide

end
end DeepThought.WireRepair
