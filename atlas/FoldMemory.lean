import PrimeFolds
namespace DeepThought.FoldMemory
noncomputable section
variable {N : ℕ} {Y : Type*}

def Named (f : ZMod N → ZMod N) :=
  (∀ x, f (-x) = -f x) ∧ (∀ x, f (1-x) = 1-f x)
def Swap (f : ZMod N → ZMod N) :=
  (∀ x, f (-x) = 1-f x) ∧ (∀ x, f (1-x) = -f x)
def Intrinsic (r : ZMod N → Y) :=
  ∀ f, Named f ∨ Swap f → ∀ x, r (f x) = r x
def Predicts (r : ZMod N → Y) :=
  ∀ x y, r x = r y → r (x+1) = r (y+1)

theorem shift {f : ZMod N → ZMod N} (h : Named f) (x : ZMod N) :
    f (x+1) = f x+1 := by
  rw [show x+1 = 1- -x by ring,h.2,h.1]
  ring

theorem named [NeZero N] {f : ZMod N → ZMod N} (h : Named f) :
    (∀ x, f x = f 0+x) ∧ 2*f 0 = 0 := by
  have go (i : ℕ) : f i = f 0+i := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.cast_succ,shift h,ih,add_assoc]
  refine ⟨fun x => by simpa using go x.val,?_⟩
  have b := h.1 0
  rw [neg_zero] at b
  rw [two_mul,← eq_neg_iff_add_eq_zero]
  exact b

theorem lag [NeZero N] (x y : ZMod N) :
    2*x = 2*y ↔ ∃ f, Named f ∧ f x = y := by
  constructor
  · intro e
    refine ⟨fun t => t+(y-x),⟨fun t => ?_,fun t => ?_⟩,by ring⟩ <;> linear_combination -e
  · rintro ⟨f,h,rfl⟩
    rw [(named h).1 x,mul_add,(named h).2,zero_add]

theorem ordered_period (i : ℕ) :
    2*(i : ZMod N) = 0 ↔ N ∣ 2*i := by
  rw [← ZMod.natCast_eq_zero_iff (2*i) N]
  simp

theorem half (odd : N%2 = 1) : ∃ b : ZMod N, 2*b = 1 := by
  refine ⟨((N/2+1 : ℕ) : ZMod N),?_⟩
  have h : 2*(N/2+1) = N+1 := by omega
  simpa using congrArg (fun t : ℕ => (t : ZMod N)) h

variable {b : ZMod N}
theorem reflection (hb : 2*b = 1) : Swap (fun x => b-x) := by
  constructor <;> intro x <;> linear_combination hb

theorem cancel (hb : 2*b = 1) {x y : ZMod N} (e : 2*x = 2*y) : x = y := by
  calc
    x = (2*b)*x := by rw [hb,one_mul]
    _ = b*(2*x) := by ring
    _ = b*(2*y) := by rw [e]
    _ = (2*b)*y := by ring
    _ = y := by rw [hb,one_mul]

theorem labels [NeZero N] (hb : 2*b = 1) {f : ZMod N → ZMod N}
    (h : Named f ∨ Swap f) : (∀ x, f x = x) ∨ (∀ x, f x = b-x) := by
  have iden (g : ZMod N → ZMod N) (hg : Named g) (x : ZMod N) : g x = x := by
    exact cancel hb ((lag x (g x)).mpr ⟨g,hg,rfl⟩).symm
  rcases h with h|h
  · exact Or.inl (iden f h)
  · have hg : Named (fun x => b-f x) := by
      constructor
      · intro x; dsimp only; rw [h.1]; linear_combination hb
      · intro x; dsimp only; rw [h.2]; linear_combination hb
    right
    intro x
    have e : b-f x = x := iden _ hg x
    linear_combination -e

theorem autonomous [NeZero N] (hb : 2*b = 1) (r : ZMod N → Y)
    (inv : Intrinsic r) (step : Predicts r) (x : ZMod N) : r x = r 0 := by
  have sym (t : ZMod N) : r (b-t) = r t := inv _ (Or.inr (reflection hb)) t
  have two (t : ZMod N) : r (t+2) = r t := by
    have e := step _ _ (sym (t+1))
    rw [show b-(t+1)+1 = b-t by ring,sym,show t+1+1 = t+2 by ring] at e
    exact e.symm
  have many (i : ℕ) : r (2*i) = r 0 := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.cast_succ,mul_add,mul_one,two,ih]
  have e := many (b*x).val
  rwa [ZMod.natCast_zmod_val,← mul_assoc,hb,one_mul] at e

def snap (b x : ZMod N) : Set (ZMod N) := {x,b-x}

theorem intrinsic_snap [NeZero N] (hb : 2*b = 1) : Intrinsic (snap b) := by
  intro f h x
  rcases labels hb h with e|e
  · rw [e]
  · rw [e]
    ext t
    simp [snap,or_comm]

theorem same_snap {x y : ZMod N} : snap b x = snap b y ↔ x = y ∨ x = b-y := by
  constructor
  · intro h
    have e : x ∈ snap b y := h ▸ (show x ∈ snap b x by simp [snap])
    exact e
  · rintro (rfl|rfl)
    · rfl
    · ext t; simp [snap,or_comm]

theorem two_frames (nz : (2 : ZMod N) ≠ 0) :
    Function.Injective (fun x => (snap b x,snap b (x+1))) := by
  intro x y e
  obtain ⟨u,v⟩ := Prod.mk.inj e
  rcases same_snap.mp u with eq|eq
  · exact eq
  rcases same_snap.mp v with a|a
  · exact add_right_cancel a
  exfalso
  apply nz
  linear_combination a - eq

theorem collision (nz : (2 : ZMod N) ≠ 0) (b : ZMod N) :
    ∃ x y, snap b x = snap b y ∧ snap b (x+1) ≠ snap b (y+1) := by
  have h : ∃ x, x ≠ b-x := by
    by_contra! all
    apply nz
    linear_combination all 1 - all 0
  obtain ⟨x,hx⟩ := h
  have e : snap b x = snap b (b-x) := (same_snap.mpr (Or.inr rfl)).symm
  exact ⟨x,b-x,e,fun a => hx (two_frames (b := b) nz (Prod.ext e a))⟩

/-- The bit is computed from the ordered pair, with no access to either hidden phase. -/
def bit [NeZero N] (b : ZMod N) (prev now : Set (ZMod N)) : Bool := by
  classical
  exact decide (∃ x : ZMod N, snap b x = prev ∧ snap b (x+1) = now ∧
    (x+1).val ≤ (b-(x+1)).val)

theorem bit_read [NeZero N] (nz : (2 : ZMod N) ≠ 0) (x : ZMod N) :
    bit b (snap b x) (snap b (x+1)) = true ↔ (x+1).val ≤ (b-(x+1)).val := by
  unfold bit
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨y,u,v,h⟩
    rwa [two_frames (b := b) nz (show (snap b y,snap b (y+1)) = _ from
      Prod.ext u v)] at h
  · exact fun h => ⟨x,rfl,rfl,h⟩

def memory [NeZero N] (b x : ZMod N) :=
  (snap b (x+1),bit b (snap b x) (snap b (x+1)))

theorem one_bit [NeZero N] (nz : (2 : ZMod N) ≠ 0) :
    Function.Injective (memory b) := by
  intro x y e
  obtain ⟨s,a⟩ := Prod.mk.inj e
  rcases same_snap.mp s with h|h
  · exact add_right_cancel h
  have v := bit_read (b := b) nz x
  rw [a,bit_read nz y,h,sub_sub_cancel] at v
  have u : (y+1).val = (b-(y+1)).val := by omega
  apply add_right_cancel (b := (1 : ZMod N))
  rw [h]
  simpa using congrArg (fun t : ℕ => (t : ZMod N)) u.symm

/-- Re-index so reflection reverses the list and two ticks advance one position. -/
def index (b x : ZMod N) := b*x - b*(1+b*b)
def mark [NeZero N] (b x : ZMod N) : Bool := decide ((index b x).val%2 = 0)

theorem reverse_index [NeZero N] (hb : 2*b = 1) (x : ZMod N) :
    (index b (b-x)).val = N-1-(index b x).val := by
  have t := (index b x).val_lt
  have h : index b (b-x) = -1-index b x := by
    unfold index
    linear_combination -(1+b*b)*hb
  have e : index b (b-x) = ((N-1-(index b x).val : ℕ) : ZMod N) := by
    rw [h,Nat.cast_sub (by omega),Nat.cast_sub (by omega),
      ZMod.natCast_self,Nat.cast_one,ZMod.natCast_zmod_val,zero_sub]
  rw [e,ZMod.val_natCast_of_lt (by omega)]

theorem invariant_bit [NeZero N] (odd : N%2 = 1) (hb : 2*b = 1) :
    Intrinsic (mark b) := by
  intro f h x
  rcases labels hb h with e|e
  · rw [e]
  · rw [e]
    unfold mark
    have t := (index b x).val_lt
    rw [reverse_index hb,show (N-1-(index b x).val)%2 = (index b x).val%2 by omega]

theorem old_bit [NeZero N] (odd : N%2 = 1) (hb : 2*b = 1) :
    Function.Injective (fun x => (mark b x,snap b (x+1))) := by
  intro x y e
  obtain ⟨a,s⟩ := Prod.mk.inj e
  rcases same_snap.mp s with h|h
  · exact add_right_cancel h
  have rev : b-y = x+2 := by linear_combination -h
  have eq : mark b x = mark b (x+2) := by
    rw [← rev,a]
    exact (invariant_bit odd hb _ (Or.inr (reflection hb)) y).symm
  have inc : index b (x+2) = index b x+1 := by
    unfold index
    linear_combination hb
  have bound := (index b x).val_lt
  by_cases last : (index b x).val+1 < N
  · have v : (index b (x+2)).val = (index b x).val+1 := by
      rw [inc,← ZMod.val_natCast_of_lt last]
      simp
    unfold mark at eq
    rw [v] at eq
    simp only [decide_eq_decide] at eq
    omega
  · have v := reverse_index hb y
    rw [rev,inc] at v
    have zero : index b x+1 = 0 := by
      have r : (index b x).val+1 = N := by omega
      simpa using congrArg (fun i : ℕ => (i : ZMod N)) r
    rw [zero,ZMod.val_zero] at v
    have l := (index b y).val_lt
    have u : (index b x).val = (index b y).val := by omega
    have eqi : index b x = index b y := by
      simpa using congrArg (fun i : ℕ => (i : ZMod N)) u
    unfold index at eqi
    have z := congrArg (fun t : ZMod N => 2*t) (sub_left_inj.mp eqi)
    simpa only [← mul_assoc,hb,one_mul] using z

theorem online [NeZero N] (odd : N%2 = 1) (hb : 2*b = 1) :
    ∃ (keep : Set (ZMod N) → Bool) (next : Bool × Set (ZMod N) → Set (ZMod N)),
      ∀ x, next (keep (snap b x),snap b (x+1)) = snap b (x+1+1) := by
  classical
  let keep := fun s : Set (ZMod N) => decide (∃ x ∈ s, mark b x = true)
  have enc (x : ZMod N) : keep (snap b x) = mark b x := by
    have e : mark b (b-x) = mark b x := invariant_bit odd hb _ (Or.inr (reflection hb)) x
    simp [keep,snap,e]
  let key := fun x : ZMod N => (mark b x,snap b (x+1))
  have inv : Function.LeftInverse (Function.invFun key) key :=
    Function.leftInverse_invFun (old_bit odd hb)
  refine ⟨keep,fun p => snap b (Function.invFun key p+1+1),fun x => ?_⟩
  rw [enc]
  exact congrArg (fun t => snap b (t+1+1)) (inv x)

end
end DeepThought.FoldMemory
