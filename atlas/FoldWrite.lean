import FoldCuts
namespace DeepThought.FoldWrite
open DeepThought.FoldCuts DeepThought.FoldOrder DeepThought.FoldMemory
open Finset
noncomputable section
variable {N : ℕ} [NeZero N] {a t : ℕ}

def bit (a : ℕ) (x : ZMod N) : Bool := decide (x.val < a)
def pulse (x : ZMod N) := x+1
def hold (a : ℕ) (x : ZMod N) := Equiv.swap 0 (a : ZMod N) (pulse x)
def flips (a : ℕ) (f : ZMod N → ZMod N) := univ.filter (fun x => bit a (f x) ≠ bit a x)

variable (ha : 0 < a) (bound : 2*a ≤ N)
include ha bound

omit ha bound [NeZero N] in
theorem legal (a : ℕ) : Fits (a : ZMod N) (hold a) := by
  intro x
  unfold hold pulse
  by_cases h : x+1 = 0
  · rw [h,Equiv.swap_apply_left]
    exact same_snap.mpr (Or.inr (by ring))
  by_cases e : x+1 = (a : ZMod N)
  · rw [e,Equiv.swap_apply_right]
    exact same_snap.mpr (Or.inr (by ring))
  rw [Equiv.swap_apply_of_ne_of_ne h e]

omit ha bound in
omit [NeZero N] in
theorem reversible (a : ℕ) : Function.Injective (hold (N := N) a) := by
  intro x y e
  exact add_right_cancel ((Equiv.swap 0 (a : ZMod N)).injective e)

omit ha bound in
omit [NeZero N] in
theorem advance (x : ZMod N) (t : ℕ) : pulse^[t] x = x+t := by
  induction t with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply',ih,Nat.cast_succ,← add_assoc]; rfl

omit ha bound in
theorem position (x : ZMod N) (t : ℕ) : (x+t).val = (x.val+t)%N := by
  rw [← ZMod.val_natCast N (x.val+t),Nat.cast_add,ZMod.natCast_zmod_val]

theorem stable : Holds (hold (N := N) a) (bit a) := by
  intro x
  have lt := x.val_lt
  have v : (x+1).val = (x.val+1)%N := by simpa using position x 1
  have va : (a : ZMod N).val = a := ZMod.val_natCast_of_lt (by omega)
  unfold hold pulse
  by_cases h : x+1 = 0
  · rw [h,Equiv.swap_apply_left]
    rw [h,ZMod.val_zero] at v
    have m : x.val+1 = N := by
      by_contra e
      rw [Nat.mod_eq_of_lt (by omega)] at v
      omega
    simp [bit,va,show ¬x.val < a by omega]
  have u : x.val+1 < N := by
    by_contra e
    apply h
    simpa using congrArg (fun i : ℕ => (i : ZMod N)) (show x.val+1 = N by omega)
  rw [Nat.mod_eq_of_lt u] at v
  by_cases e : x+1 = (a : ZMod N)
  · rw [e,Equiv.swap_apply_right]
    rw [e,va] at v
    simp [bit,ha,show x.val < a by omega]
  have ne : x.val+1 ≠ a := by
    intro b
    apply e
    simpa using congrArg (fun i : ℕ => (i : ZMod N)) b
  rw [Equiv.swap_apply_of_ne_of_ne h e]
  simp only [bit,v,decide_eq_decide]
  omega

theorem persists (x : ZMod N) (i : ℕ) : bit a ((hold a)^[i] x) = bit a x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',stable ha bound,ih]

omit ha bound in
theorem ceiling (a : ℕ) (f : ZMod N → ZMod N) (inj : Function.Injective f) :
    (flips a f).card ≤ 2*a := by
  let A := univ.filter (fun x : ZMod N => x.val < a)
  let B := univ.filter (fun x : ZMod N => (f x).val < a)
  have sub : flips a f ⊆ A ∪ B := by
    intro x hx
    simp only [flips,mem_filter,mem_univ,true_and,bit,ne_eq,decide_eq_decide] at hx
    simp only [mem_union,A,B,mem_filter,mem_univ,true_and]
    tauto
  have c (g : ZMod N → ZMod N) (h : Function.Injective g) :
      (univ.filter (fun x => (g x).val < a)).card ≤ a := by
    rw [← card_range a]
    apply card_le_card_of_injOn (fun x => (g x).val)
    · intro x hx
      exact mem_range.mpr (by simpa using (mem_filter.mp hx).2)
    · intro x _ y _ e
      apply h
      simpa using congrArg (fun i : ℕ => (i : ZMod N)) e
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    ((Nat.add_le_add (c id Function.injective_id) (c f inj)).trans (by omega)))

theorem one_pulse : (flips a (pulse (N := N))).card ≤ 2 := by
  have sub : flips a (pulse (N := N)) ⊆ {(-1 : ZMod N), (a : ZMod N)-1} := by
    intro x hx
    by_contra e
    simp only [mem_insert,mem_singleton,not_or] at e
    have h := stable ha bound x
    have z : x+1 ≠ 0 := fun u => e.1 (by linear_combination u)
    have v : x+1 ≠ (a : ZMod N) := fun u => e.2 (by linear_combination u)
    unfold hold pulse at h
    rw [Equiv.swap_apply_of_ne_of_ne z v] at h
    exact (mem_filter.mp hx).2 h
  exact (card_le_card sub).trans (card_le_two)

omit ha bound in
theorem compose (a : ℕ) (f g : ZMod N → ZMod N) (inj : Function.Injective f) :
    (flips a (g ∘ f)).card ≤ (flips a f).card + (flips a g).card := by
  let B := univ.filter fun x => f x ∈ flips a g
  have sub : flips a (g ∘ f) ⊆ flips a f ∪ B := by
    intro x hx
    simp only [B,mem_union,flips,mem_filter,mem_univ,true_and,Function.comp_apply] at *
    exact or_iff_not_imp_left.mpr fun h => fun e => hx (e.trans (not_not.mp h))
  have c : B.card ≤ (flips a g).card := by
    apply card_le_card_of_injOn f
    · exact fun _ h => (mem_filter.mp h).2
    · exact inj.injOn
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left c _))

def run (a : ℕ) : List Bool → ZMod N → ZMod N
  | [] => id
  | true :: l => run a l ∘ pulse
  | false :: l => run a l ∘ hold a

omit ha bound in
omit [NeZero N] in
theorem injective (a : ℕ) (l : List Bool) : Function.Injective (run (N := N) a l) := by
  induction l with
  | nil => exact Function.injective_id
  | cons b l ih =>
    cases b
    · exact ih.comp (reversible a)
    · exact ih.comp (fun _ _ e => add_right_cancel e)

theorem budget (l : List Bool) :
    (flips a (run (N := N) a l)).card ≤ 2*l.count true := by
  induction l with
  | nil => simp [flips,run]
  | cons b l ih =>
    cases b
    · have empty : flips a (hold (N := N) a) = ∅ := by
        ext x
        simp [flips,stable ha bound x]
      apply (compose a _ _ (reversible a)).trans
      simpa [empty] using ih
    · apply (compose a pulse (run a l) (fun _ _ e => add_right_cancel e)).trans
      have p := one_pulse ha bound
      simp
      omega

omit ha bound [NeZero N] in
theorem consecutive (a t : ℕ) : run (N := N) a (List.replicate t true) = pulse^[t] := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.replicate_succ,run,ih]
    rfl

omit ha in
theorem gain (ht : t ≤ a) :
    2*t ≤ (flips a ((pulse (N := N))^[t])).card := by
  let pos := fun i : ℕ => if i < t then a-t+i else N-2*t+i
  have lt (i : ℕ) (hi : i < 2*t) : pos i < N := by unfold pos; split <;> omega
  have value (i : ℕ) (hi : i < 2*t) : (pos i : ZMod N).val = pos i :=
    ZMod.val_natCast_of_lt (lt i hi)
  apply le_trans (le_of_eq (card_range (2*t)).symm)
  apply card_le_card_of_injOn (fun i => (pos i : ZMod N))
  · intro i hi
    have l := mem_range.mp hi
    change (pos i : ZMod N) ∈ flips a (pulse^[t])
    simp only [flips,mem_filter,mem_univ,true_and,bit,advance,position,value i l,
      ne_eq,decide_eq_decide]
    unfold pos
    split
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
  · intro i hi j hj e
    have u := mem_range.mp hi
    have v := mem_range.mp hj
    have q := congrArg ZMod.val e
    change (pos i : ZMod N).val = (pos j : ZMod N).val at q
    rw [value i u,value j v] at q
    unfold pos at q
    split_ifs at q <;> omega

theorem optimal (t : ℕ) :
    let l := List.replicate (min t a) true
    (flips a (run (N := N) a l)).card = 2*min t a ∧
    ∀ s : List Bool, s.count true ≤ t →
      (flips a (run (N := N) a s)).card ≤ 2*min t a := by
  have cap (s : List Bool) (h : s.count true ≤ t) :
      (flips a (run (N := N) a s)).card ≤ 2*min t a := by
    have u := budget ha bound s
    have v := ceiling a _ (injective (N := N) a s)
    omega
  refine ⟨le_antisymm (cap _ ?_) ?_,cap⟩
  · simp
  · rw [consecutive]
    exact gain bound (min_le_right _ _)

omit ha in
theorem no_blind_toggle (odd : N%2 = 1) (f : ZMod N → ZMod N)
    (inj : Function.Injective f) : ∃ x, bit a (f x) = bit a x := by
  by_contra! all
  have eq : flips a f = univ := by ext x; simp [flips,all x]
  have c := ceiling a f inj
  rw [eq,card_univ,ZMod.card] at c
  omega

theorem readable (nz : (2 : ZMod N) ≠ 0) :
    ∃ r : Set (Set (ZMod N)) → Bool, ∀ x, r (link (a : ZMod N) x) = bit a x :=
  decode nz (legal a) (reversible a) (stable ha bound)

omit ha in
theorem initialized (x : ZMod N) (h : bit a x = true) (i : ℕ) :
    bit a ((hold a)^[i] (pulse^[a] x)) = false := by
  have p : 0 < a := by simpa [bit] using (Nat.lt_of_le_of_lt (Nat.zero_le x.val)
    (show x.val < a by simpa [bit] using h))
  have u : x.val < a := by simpa [bit] using h
  rw [persists p bound,advance]
  simp only [bit,position,Nat.mod_eq_of_lt (by omega : x.val+a < N)]
  simp

omit ha bound in
theorem single_miss (balanced : N = 2*a+1) (x : ZMod N) :
    bit a (pulse^[a] x) = bit a x ↔ x.val = a := by
  have h := x.val_lt
  simp only [bit,advance,position,decide_eq_decide]
  by_cases e : x.val+a < N
  · rw [Nat.mod_eq_of_lt e]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

end
end DeepThought.FoldWrite
