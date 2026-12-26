import OnlineClock
namespace DeepThought.SparseCorrections
open ContinuousHistory DyadicReplay TolerantReplay OnlineClock Finset
open scoped Classical
noncomputable section

def gate (b : Bool) (r : Output) : Output :=
  ((forecast r).1 ^^ b, (forecast r).2.1 ^^ b, (forecast r).2.2)

theorem reversible_gate (b : Bool) : Function.Bijective (gate b) := by
  apply (Finite.injective_iff_bijective).mp
  intro x y
  revert b x y
  decide

theorem silent (r : Output) : gate false r = forecast r := by
  simp [gate]

theorem gated (t : ℕ) : gate (pulseAt t) (trace t) = trace (t+1) := by
  rw [← extract]
  unfold gate forecast diff
  have cancel (a b : Bool) : (a ^^ (a ^^ b)) = b := by revert a b; decide
  simp only [cancel]
  have aux (a b c : Bool) : ((a ^^ b) ^^ (a ^^ c)) = (c ^^ b) := by
    revert a b c
    decide
  rw [aux]
  exact (next_shape t).symm

def follow (b : ℕ → Bool) : ℕ → Output
  | 0 => trace 0
  | t+1 => gate (b t) (follow b t)

theorem tracks (t : ℕ) : follow pulseAt t = trace t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [follow,ih,gated]

variable {Y : Type} (free : Y → Y) (path : ℕ → Y)
def interventions (n : ℕ) := (range n).filter fun t => free (path t) ≠ path (t+1)

theorem event_count (k : ℕ) :
    (interventions (gate false) (follow pulseAt) (2^k+1)).card = k+1 := by
  unfold interventions
  simp_rw [tracks,silent]
  exact OnlineClock.count k

variable (out : Y → Output)

-- Any two equal states in an unforced interval have equal futures there.
theorem repeat_until (i j d : ℕ) (ij : i ≤ j) (e : path i = path j)
    (quiet : ∀ t, i ≤ t → t < j+d → free (path t) = path (t+1)) :
    path (i+d) = path (j+d) := by
  induction d with
  | zero => exact e
  | succ d ih =>
    rw [← Nat.add_assoc,← Nat.add_assoc,
      ← quiet (i+d) (by omega) (by omega),← quiet (j+d) (by omega) (by omega)]
    exact congrArg free (ih (fun t l r => quiet t l (by omega)))

theorem distinguish (k i j : ℕ) (a : 2^k < i) (b : i < j) (c : j ≤ 2^k*2+1)
    (ok : ∀ t ≤ 2^k*2+1, out (path t) = trace t)
    (quiet : ∀ t, i ≤ t → t ≤ 2^k*2 → free (path t) = path (t+1)) :
    path i ≠ path j := by
  intro eq
  let d := 2^k*2+1-j
  have h := congrArg out (repeat_until free path i j d b.le eq
    (fun t l r => quiet t l (by unfold d at r; omega)))
  rw [ok _ (by unfold d; omega),ok _ (by unfold d; omega)] at h
  have ne := opposite k (i+d) (j+d) (by unfold d; omega) (by unfold d; omega)
    (by unfold d; omega) (by unfold d; omega)
  exact ne (congrArg (fun r : Output => r.1) h)

variable [Fintype Y]
theorem deadline (k : ℕ) (large : Fintype.card Y ≤ 2^k)
    (ok : ∀ t ≤ 2^k*2+1, out (path t) = trace t) :
    ∃ t, 2^k*2 < t + Fintype.card Y ∧ t ≤ 2^k*2 ∧ free (path t) ≠ path (t+1) := by
  by_contra! quiet
  let M := Fintype.card Y
  let p (i : Fin (M+1)) := 2^k*2+1-M+i.val
  have sep (i j : Fin (M+1)) (l : i.val < j.val) : path (p i) ≠ path (p j) := by
    change M ≤ _ at large
    apply distinguish free path out k _ _ (by unfold p; omega) (by unfold p; omega)
      (by unfold p; omega) ok
    intro t h r
    apply quiet t _ r
    change _ < t + M
    unfold p at h
    omega
  have inj : Function.Injective (fun i => path (p i)) := by
    intro i j e
    rcases lt_trichotomy i.val j.val with l|m|g
    · exact (sep i j l e).elim
    · exact Fin.ext m
    · exact (sep j i g e.symm).elim
  have h := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin] at h
  exact Nat.not_succ_le_self M h

theorem growing (b n : ℕ) (large : Fintype.card Y ≤ 2^b)
    (ok : ∀ t ≤ 2^(b+n)+1, out (path t) = trace t) :
    (interventions free path (2^b+1)).card + n ≤
      (interventions free path (2^(b+n)+1)).card := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [← Nat.add_assoc b n 1,pow_succ] at ok ⊢
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show b ≤ b+n by omega)
    have enough := large.trans hp
    obtain ⟨t,l,r,forced⟩ := deadline free path out (b+n) enough ok
    have strict : interventions free path (2^(b+n)+1) ⊂
        interventions free path (2^(b+n)*2+1) := by
      constructor
      · intro i e
        obtain ⟨u,v⟩ := mem_filter.mp e
        have := mem_range.mp u
        exact mem_filter.mpr ⟨mem_range.mpr (by omega),v⟩
      · intro sub
        have e := sub (show t ∈ interventions free path (2^(b+n)*2+1) from
          mem_filter.mpr ⟨mem_range.mpr (by omega),forced⟩)
        have := mem_range.mp (mem_filter.mp e).1
        omega
    exact Nat.succ_le_of_lt (lt_of_le_of_lt
      (ih (fun i h => ok i (by omega))) (card_lt_card strict))

omit [Fintype Y] in
theorem two_futures (i j : ℕ) (e : path i = path j)
    (d : out (path (i+1)) ≠ out (path (j+1))) :
    free (path i) ≠ path (i+1) ∨ free (path j) ≠ path (j+1) := by
  by_contra! h
  rw [← h.1,← h.2,e] at d
  exact d rfl

end
end DeepThought.SparseCorrections
