import ResetTable

/-! Reversible first answers, with a minimum wait and no deadline.
All ages below the first positive nonblank reading belong to the run. -/
namespace DeepThought.FinishTime
open Finset DeepThought.RecordFit
open scoped Classical
noncomputable section

variable {A S : Type} {b : A → A} {z : A} {H : ℕ} {t : A → ℕ}

-- Only age zero is specified by the base device.
abbrev Base (A S : Type) := Run (fun (x : A) (_ : ℕ) => x) 0 S

structure Answers (D : Base A S) (b : A → A) (z : A) (H : ℕ) (t : A → ℕ) : Prop where
  visible : z ∉ Set.range b
  floor : ∀ x, H+1 ≤ t x
  during : ∀ x i, 0 < i → i < t x → D.read (D.tick^[i] (D.seed x)) = z
  done : ∀ x, D.read (D.tick^[t x] (D.seed x)) = b x

def Shared (b : A → A) (z : A) := ∃ x, x ≠ z ∧ b x = b z
def Clock (D : Base A S) (t : A → ℕ) :=
  ∃ age : S → ℕ, ∀ x i, i < t x → age (D.tick^[i] (D.seed x)) = i

variable {D : Base A S} (ok : Answers D b z H t)

theorem initial (D : Base A S) (x) : D.read (D.seed x) = x := D.ok x 0 le_rfl

include ok in
theorem early (x y : A) (i : ℕ) (p : 0 < i) (lt : i < t x)
    (e : D.tick^[i] (D.seed x) = D.seed y) :
    y = z ∧ t x = t z + i ∧ x ≠ z ∧ b x = b z := by
  have a := ok.during x i p lt
  rw [e,initial] at a
  subst y
  have q (j : ℕ) : D.read (D.tick^[j+i] (D.seed x)) =
      D.read (D.tick^[j] (D.seed z)) := by rw [Function.iterate_add_apply,e]
  have tx := ok.floor z
  have equal : t x = t z + i := by
    rcases lt_trichotomy (t x) (t z + i) with l | u | g
    · have eq := q (t x-i)
      rw [Nat.sub_add_cancel lt.le,ok.done,ok.during z _ (by omega) (by omega)] at eq
      exact (ok.visible ⟨x,eq⟩).elim
    · exact u
    · have eq := q (t z)
      rw [ok.during x _ (by omega) g,ok.done] at eq
      exact (ok.visible ⟨z,eq.symm⟩).elim
  have eq := q (t z)
  rw [← equal,ok.done,ok.done] at eq
  exact ⟨rfl,equal,fun h => by subst x; omega,eq⟩

variable [Fintype A]

-- Ordinary incoming price. Each missing destination takes an extra step.
def ordinary (b : A → A) (H : ℕ) (y : A) := ResetTable.hold b H y + 1
def cost (b : A → A) (z : A) (H : ℕ) (y : A) :=
  if Shared b z ∧ y = z then 1 else ordinary b H y

variable [Fintype S]

include ok in
theorem regular (x : A) (h : t x ≤ wait D x + 1) :
    ordinary b H (links D x) + (t x - (H+1)) ≤ wait D x + 1 := by
  have l := ok.floor x
  unfold ordinary ResetTable.hold
  split
  · rename_i m
    have ne : t x ≠ wait D x + 1 := by
      intro eq
      have a := ok.done x
      rw [eq,arrive,initial] at a
      exact m ⟨x,a.symm⟩
    omega
  · omega

include ok in
theorem via_blank (x : A) (h : wait D x + 1 < t x) :
    links D x = z ∧ t x = t z + (wait D x + 1) ∧ x ≠ z ∧ b x = b z :=
  early ok x _ _ (Nat.succ_pos _) h (arrive D x)

include ok in
theorem edge (x : A) : cost b z H (links D x) ≤ wait D x + 1 := by
  unfold cost
  split
  · omega
  · rename_i n
    by_cases a : t x ≤ wait D x+1
    · exact le_trans (Nat.le_add_right _ _) (regular ok x a)
    obtain ⟨y,_,ne,v⟩ := via_blank ok x (by omega)
    exact (n ⟨⟨x,ne,v⟩,y⟩).elim

theorem count (D : Base A S) (p : A → ℕ) (h : ∀ x, p (links D x) ≤ wait D x + 1) :
    ∑ y, p y ≤ Fintype.card S := by
  rw [← Equiv.sum_comp (links D) p]
  apply le_trans _ (Fintype.card_le_of_injective _ (disjoint D))
  rw [size]
  exact sum_le_sum (fun x _ => h x)

include ok in
theorem lower : ∑ y, cost b z H y ≤ Fintype.card S := count D _ (edge ok)

-- On any device, no matter how much storage is unused, recovering
-- elapsed age is equivalent to keeping each preparation out of the
-- waiting interval of every other run.
def Memory (D : Base A S) (t : A → ℕ) :=
  ∃ decode : S → A × ℕ, ∀ x i, i < t x → decode (D.tick^[i] (D.seed x)) = (x,i)

include ok in
omit [Fintype A] in
theorem no_entry (c : Clock D t) (x : A) : t x ≤ wait D x+1 := by
  by_contra! lt
  obtain ⟨age,read⟩ := c
  have eq := read x _ lt
  rw [arrive] at eq
  have zero := read (successor D x) 0 (lt_of_lt_of_le (Nat.succ_pos _) (ok.floor _))
  rw [Function.iterate_zero_apply] at zero
  omega

omit [Fintype A] in
theorem decode (z : A) (free : ∀ x, t x ≤ wait D x+1) : Memory D t := by
  let _ : Nonempty (EventPhase.State (wait D)) :=
    ⟨EventPhase.start _ z⟩
  refine ⟨fun s => (Function.invFun (visit D) s).val,fun x i hi => ?_⟩
  let q : EventPhase.State (wait D) := ⟨(x,i),Nat.le_of_lt_succ (lt_of_lt_of_le hi (free x))⟩
  exact congrArg Subtype.val (Function.leftInverse_invFun (disjoint D) q)

omit [Fintype A] [Fintype S] in
theorem clock_of_memory (m : Memory D t) : Clock D t := by
  obtain ⟨read,h⟩ := m
  exact ⟨fun s => (read s).2,fun x i hi => congrArg Prod.snd (h x i hi)⟩

include ok in
omit [Fintype A] in
theorem age_iff_memory : Clock D t ↔ Memory D t :=
  ⟨fun c => decode z (no_entry ok c),clock_of_memory⟩

include ok in
omit [Fintype A] in
theorem clock_test :
    Clock D t ↔ ∀ x, t x ≤ wait D x + 1 :=
  ⟨no_entry ok,fun free => clock_of_memory (decode z free)⟩

include ok in
theorem private_answer (alone : ¬ Shared b z) : Memory D t := by
  apply decode z
  intro x
  by_contra! l
  obtain ⟨_,_,ne,v⟩ := via_blank ok x l
  exact alone ⟨x,ne,v⟩

include ok in
theorem equal_times (sync : ∀ x, t x = t z) : Memory D t := by
  apply decode z
  intro x
  by_contra! l
  have e := (via_blank ok x l).2.1
  rw [sync x] at e
  omega

include ok in
theorem clock_lower (c : Clock D t) :
    Fintype.card A * (H+1) + Fintype.card (GoalHold.Missing b) ≤ Fintype.card S := by
  rw [← ResetTable.held_size]
  apply count D (ordinary b H)
  exact fun x => le_trans (Nat.le_add_right _ _) (regular ok x (no_entry ok c x))

theorem total (h : z ∉ Set.range b) (H : ℕ) :
    (∑ y, cost b z H y) + (if Shared b z then H+1 else 0) =
      Fintype.card A * (H+1) + Fintype.card (GoalHold.Missing b) := by
  have e (y : A) : cost b z H y + (if y = z then (if Shared b z then H+1 else 0) else 0) =
      ordinary b H y := by
    by_cases eq : y = z
    · subst y; by_cases m : Shared b z <;>
        simp [cost,ordinary,ResetTable.hold,h,m]; omega
    · simp [cost,eq]
  have u := sum_congr (s₁ := univ) rfl (fun y _ => e y)
  rw [← ResetTable.held_size]
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ z)] at u
  exact u

include ok in
theorem exact_edges (tight : Fintype.card S = ∑ y, cost b z H y) (x : A) :
    wait D x + 1 = cost b z H (links D x) := by
  refine le_antisymm ?_ (edge ok x)
  by_contra! lt
  have bad : (∑ a, cost b z H (links D a)) < Fintype.card (EventPhase.State (wait D)) := by
    rw [size]
    exact sum_lt_sum (fun y _ => edge ok y) ⟨x,mem_univ _,lt⟩
  rw [Equiv.sum_comp,← tight] at bad
  exact (not_lt_of_ge (Fintype.card_le_of_injective _ (disjoint D))) bad

include ok in
theorem ordinary_time (tight : Fintype.card S = ∑ y, cost b z H y)
    (x : A) (n : ¬(Shared b z ∧ links D x = z)) : t x = H+1 := by
  have a := exact_edges ok tight x
  rw [cost,ite_eq_right n] at a
  have l := ok.floor x
  by_cases k : t x ≤ wait D x+1
  · have := regular ok x k
    omega
  obtain ⟨e,_,ne,v⟩ := via_blank ok x (by omega)
  exact (n ⟨⟨x,ne,v⟩,e⟩).elim

include ok in
theorem punctual (tight : Fintype.card S = ∑ y, cost b z H y)
    (alone : ¬ Shared b z) (x : A) : t x = H+1 :=
  ordinary_time ok tight x (fun h => alone h.1)

include ok in
theorem single_delay (tight : Fintype.card S = ∑ y, cost b z H y)
    (shared : Shared b z) :
    ∃ x, x ≠ z ∧ b x = b z ∧ D.tick (D.seed x) = D.seed z ∧
      t x = H+2 ∧ ∀ y, y ≠ x → t y = H+1 := by
  obtain ⟨x,hx⟩ := (links D).surjective z
  have s := exact_edges ok tight x
  rw [cost,ite_eq_left ⟨shared,hx⟩] at s
  have e := arrive D x
  change D.tick^[wait D x+1] (D.seed x) = D.seed (links D x) at e
  rw [s,hx,Function.iterate_one] at e
  have pos := ok.floor x
  have more : 1 < t x := by
    by_contra! l
    have a := ok.done x
    rw [show t x = 1 by omega,Function.iterate_one,e,initial] at a
    exact (ok.visible ⟨x,a.symm⟩).elim
  obtain ⟨_,time,ne,v⟩ := early ok x z 1 Nat.zero_lt_one more e
  have others (y : A) (n : y ≠ x) : t y = H+1 :=
    ordinary_time ok tight y (fun h => n ((links D).injective (h.2.trans hx.symm)))
  exact ⟨x,ne,v,e,by rw [time,others z ne.symm],others⟩

include ok in
theorem clock_iff (tight : Fintype.card S = ∑ y, cost b z H y) :
    Clock D t ↔ ¬ Shared b z := by
  constructor
  · intro c sh
    have a := clock_lower ok c
    have m := total ok.visible H
    rw [ite_eq_left sh] at m
    omega
  · exact fun alone => clock_of_memory (private_answer ok alone)

-- Reuse the fixed-horizon constructions with their last column hidden
-- from the specification of the new device.
variable {c : A → A}
def base (R : Run (ResetTable.row c z H) (H+1) S) : Base A S where
  tick := R.tick
  seed := R.seed
  distinct := R.distinct
  read := R.read
  ok := by
    intro x i le
    rw [R.ok x _ (by omega),show i = 0 by omega]
    simp [ResetTable.row]

omit [Fintype A] [Fintype S] in
theorem column (R : Run (ResetTable.row c z H) (H+1) S) (x : A) :
    R.read (R.tick^[H+1] (R.seed x)) = c x := by
  rw [R.ok x _ le_rfl,ResetTable.last]

theorem clock_attained (h : z ∉ Set.range b) (H : ℕ) :
    ∃ (Q : Type) (_ : Fintype Q) (R : Base A Q),
      Answers R b z H (fun _ => H+1) ∧ Clock R (fun _ => H+1) ∧
      Fintype.card Q = Fintype.card A * (H+1) + Fintype.card (GoalHold.Missing b) := by
  obtain ⟨Q,inst,R,⟨age,hc⟩,n⟩ := ResetTable.clock_attained b z H
  refine ⟨Q,inst,base R,⟨h,fun _ => le_rfl,?_,column R⟩,⟨age,?_⟩,n⟩
  · intro x i pos lt
    change R.read (R.tick^[i] (R.seed x)) = _
    rw [R.ok x i lt.le,ResetTable.blank _ _ _ _ i pos (by omega)]
  · exact fun x i hi => hc x i (Nat.le_of_lt_succ hi)

-- Give the delayed input u a blank in the last column. The fixed
-- optimum then forces exactly that seed to advance to the blank seed.
def postpone (b : A → A) (z u x : A) := if x = u then z else b x

theorem prices (H : ℕ) (u : A) (nu : u ≠ z) (same : b u = b z) (y : A) :
    ResetTable.price (postpone b z u) z H y = cost b z H y := by
  have sh : Shared b z := ⟨u,nu,same⟩
  by_cases e : y = z
  · subst y
    have a : z ∈ Set.range (postpone b z u) := ⟨u,by simp [postpone]⟩
    simp [cost,sh,ResetTable.price,a]
  have both : y ∈ Set.range (postpone b z u) ↔ y ∈ Set.range b := by
    constructor
    · rintro ⟨x,hx⟩
      unfold postpone at hx
      split at hx
      · exact (e hx.symm).elim
      · exact ⟨x,hx⟩
    · rintro ⟨x,hx⟩
      by_cases m : x = u
      · subst x
        exact ⟨z,by simp [postpone,Ne.symm nu,← same,hx]⟩
      exact ⟨x,by simp [postpone,m,hx]⟩
  by_cases m : y ∈ Set.range b <;>
    simp [ResetTable.price,cost,ordinary,ResetTable.hold,e,both,m]

theorem attained (h : z ∉ Set.range b) (H : ℕ) :
    ∃ (Q : Type) (_ : Fintype Q) (R : Base A Q) (times : A → ℕ),
      Answers R b z H times ∧ Fintype.card Q = ∑ y, cost b z H y := by
  by_cases share : Shared b z
  · obtain ⟨u,nu,same⟩ := share
    let c := postpone b z u
    have hit : z ∈ Set.range c := ⟨u,by simp [c,postpone]⟩
    obtain ⟨Q,inst,⟨R⟩,n⟩ := RecordFit.attained (ResetTable.row c z H) (H+1)
    obtain ⟨v,shortcut⟩ := ResetTable.shortcut R n hit
    have vu : v = u := by
      by_contra ne
      have a := column R v
      rw [Function.iterate_succ_apply,shortcut,R.ok z _ (by omega)] at a
      have e : c v = b v := by simp [c,postpone,ne]
      apply h
      refine ⟨v,?_⟩
      rw [← e,← a]
      by_cases zero : H = 0
      · simp [zero,ResetTable.row]
      exact ResetTable.blank _ _ _ _ _ (by omega) le_rfl
    subst v
    refine ⟨Q,inst,base R,fun x => if x = u then H+2 else H+1,⟨h,?_,?_,?_⟩,?_⟩
    · intro x; split <;> omega
    · intro x i pos lt
      change R.read (R.tick^[i] (R.seed x)) = z
      split at lt
      · rename_i eq; subst x
        by_cases a : i = H+1
        · rw [a,column]; simp [c,postpone]
        rw [R.ok u i (by omega),ResetTable.blank _ _ _ _ _ pos (by omega)]
      rw [R.ok x i lt.le,ResetTable.blank _ _ _ _ _ pos (by omega)]
    · intro x
      change R.read (R.tick^[if x = u then H+2 else H+1] (R.seed x)) = b x
      split
      · rename_i eq; subst x
        rw [Function.iterate_succ_apply,shortcut,column,same]
        simp [c,postpone,Ne.symm nu]
      · rename_i ne; rw [column]; simp [c,postpone,ne]
    · rw [n,ResetTable.sum_price]
      exact sum_congr rfl fun y _ => prices H u nu same y
  · obtain ⟨Q,inst,R,q,_,n⟩ := clock_attained h H
    have a := total h H
    rw [ite_eq_right share,Nat.add_zero] at a
    exact ⟨Q,inst,R,_,q,n.trans a.symm⟩

end
end DeepThought.FinishTime
