import ReaderDecision
import ReaderRetry

/-! Freeze the first 3n observations, three per site. One adaptive
reading at the next tick restores exactly the first bit of every
letter. Every protected decision factors through this row. -/
namespace DeepThought.ReaderQuotient
open ReaderTree ReaderRetry ReaderDecision Function Finset
variable {n : ℕ} {A : Type*}

def row (x : Config n) (j : Fin n) := (x j).1

/-- The last site is selected from the received log. Its reply can be
the false bit if the log itself is clean. -/
def OneMore (label : Config n → A) :=
  ∃ (site : Log n → Fin n) (judge : Log n → Bool → A), ∀ x r b,
    tally r x + miss b (row x (site r)) ≤ 1 → judge r b = label x

def flag (r : Log n) :=
  (List.finRange n).find? (fun i => decide ((r i).2.2 ≠ ((r i).1 ^^ (r i).2.1)))

def readRow (r : Log n) (b : Bool) :=
  match flag r with
  | none => fun j => (r j).1
  | some i => update (fun j => (r j).1) i b

theorem recover (base : Fin n) (x : Config n) (r : Log n) (b : Bool)
    (h : tally r x + miss b (row x ((flag r).getD base)) ≤ 1) :
    readRow r b = row x := by
  unfold readRow
  cases found : flag r with
  | none =>
    funext j
    have clean := List.find?_eq_none.mp found j (List.mem_finRange j)
    have ok : ¬ suspect (r j) := by simpa [suspect] using clean
    exact congrArg Prod.fst (detect _ _ ((one r x j).trans (by omega)) ok).symm
  | some i =>
    rw [found,Option.getD_some] at h
    dsimp only
    have bad : suspect (r i) := by simpa [suspect] using List.find?_some found
    have spent : errors (r i) (x i) ≠ 0 := fun e => (sound _ _ e).1 bad
    funext j
    by_cases e : j = i
    · subst j
      rw [update_self]
      have hi := one r x i
      have m : miss b (row x i) = 0 := by omega
      simpa [miss] using m
    · rw [update_of_ne e]
      have both := two r x e
      have exactAt : errors (r j) (x j) = 0 := by omega
      exact congrArg Prod.fst (sound _ _ exactAt).2.symm

theorem attainable (base : Fin n) : OneMore (@row n) :=
  ⟨fun r => (flag r).getD base,readRow,recover base⟩

/-- Use the first two reports from x and parity from y. Each start
explains this same log with at most one lie, at the differing site. -/
theorem neighbours {label : Config n → A} (ok : OneMore label)
    (x y : Config n) (i : Fin n) (same : row x = row y)
    (rest : ∀ j, j ≠ i → x j = y j) : label x = label y := by
  obtain ⟨site,judge,reads⟩ := ok
  let r : Log n := fun j => ((x j).1, (x j).2, (y j).1 ^^ (y j).2)
  have left : tally r x ≤ 1 := by
    unfold tally
    rw [sum_eq_single i]
    · simp [r,errors,miss]; split <;> omega
    · intro j _ ne
      simp [r,rest j ne,errors,miss]
    · simp
  have right : tally r y ≤ 1 := by
    have head : (x i).1 = (y i).1 := congrFun same i
    unfold tally
    rw [sum_eq_single i]
    · simp [r,errors,miss,head]; split <;> omega
    · intro j _ ne
      simp [r,rest j ne,errors,miss]
    · simp
  exact (reads x r (row x (site r)) (by simpa [miss] using left)).symm.trans
    (reads y r _ (by simpa [same,miss] using right))

theorem fibre {label : Config n → A} (ok : OneMore label) (x y : Config n)
    (same : row x = row y) : label x = label y := by
  let lift (z : Fin n → Bool) : Config n := fun j => (row x j,z j)
  have h : ∀ u v i, (∀ j, j ≠ i → u j = v j) → label (lift u) = label (lift v) := by
    intro u v i eq
    apply neighbours ok (lift u) (lift v) i rfl
    intro j hj
    simp [lift,eq j hj]
  have hx : lift (fun j => (x j).2) = x := rfl
  have hy : lift (fun j => (y j).2) = y := by
    funext j
    exact Prod.ext (congrFun same j) rfl
  have e := connected (fun z => label (lift z)) h (fun j => (x j).2) (fun j => (y j).2)
  rwa [hx,hy] at e

theorem exactly (base : Fin n) (label : Config n → A) :
    OneMore label ↔ ∃ f : (Fin n → Bool) → A, ∀ x, label x = f (row x) := by
  constructor
  · intro ok
    exact ⟨fun u => label (fun j => (u j,false)),fun x => fibre ok _ _ rfl⟩
  · rintro ⟨f,h⟩
    obtain ⟨site,judge,ok⟩ := attainable base
    exact ⟨site,fun r b => f (judge r b),fun x r b fit =>
      (congrArg f (ok x r b fit)).trans (h x).symm⟩

end DeepThought.ReaderQuotient
