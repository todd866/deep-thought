import Mathlib
namespace DeepThought.PulseGaps
open Function
variable {S : Type} {B : ℕ}

-- Read the full auxiliary state at launch and immediately after each pulse.
def point (f : S → S) (x : S) (d : ℕ) := f^[2*d+1] x
def separates (f : S → S) (x : S) (B : ℕ) :=
  Injective (fun i : Fin (B+1) => point f x i)

def width (B : ℕ) := if B % 2 = 0 then B+1 else B+2

theorem lower [Fintype S] (f : S → S) (x : S) (h : separates f x B) :
    width B ≤ Fintype.card S := by
  have bound := Fintype.card_le_of_injective _ h
  rw [Fintype.card_fin] at bound
  unfold width
  split
  · exact bound
  · rename_i odd
    by_contra! small
    have eq : B+1 = Fintype.card S := by omega
    have sur := (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨h,by rw [Fintype.card_fin,eq]⟩
    obtain ⟨i,hi⟩ := sur.2 x
    have loop : IsPeriodicPt f (2*i.val+1) x := hi
    have pos := loop.minimalPeriod_pos (by omega)
    have cap : minimalPeriod f x ≤ Fintype.card S := minimalPeriod_le_card
    have lt : minimalPeriod f x < B+1 := by
      by_contra! big
      have div : 2 ∣ minimalPeriod f x := by omega
      have bad := div.trans loop.minimalPeriod_dvd
      omega
    have back : f^[minimalPeriod f x] x = x := isPeriodicPt_minimalPeriod f x
    have same : point f x (minimalPeriod f x) = point f x 0 := by
      unfold point
      rw [two_mul,iterate_succ_apply',iterate_add_apply,back,back]; simp
    have z := h (a₁ := ⟨_,lt⟩) (a₂ := ⟨0,by omega⟩) same
    exact (Nat.ne_of_gt pos) (congrArg Fin.val z)

theorem odd_width (B : ℕ) : Odd (width B) ∧ B < width B := by
  unfold width
  rw [Nat.odd_iff]
  split <;> omega

theorem turns {m : ℕ} (x : ZMod m) (n : ℕ) :
    (fun y : ZMod m => y+1)^[n] x = x + n := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply',ih]; simp [add_assoc]

theorem wheel {m : ℕ} (odd : Odd m) (big : B < m) (x : ZMod m) :
    separates (fun y => y+1) x B := by
  intro i j eq
  change point _ x i = point _ x j at eq
  unfold point at eq
  rw [turns,turns] at eq
  have e := add_left_cancel eq
  rw [ZMod.natCast_eq_natCast_iff] at e
  have c := Nat.ModEq.add_right_cancel' 1 e
  have t := Nat.ModEq.cancel_left_of_coprime (Nat.coprime_two_left.mpr odd).symm c
  exact Fin.ext (t.eq_of_lt_of_lt (by omega) (by omega))

def trace (f : S → S) (x : S) : List (Fin (B+1)) → List S
  | [] => []
  | i :: t => point f x i :: trace f (point f x i) t

theorem recover (f : S → S) (h : ∀ x, separates f x B) (x : S) :
    Injective (trace (B:=B) f x) := by
  intro l
  induction l generalizing x with
  | nil => intro r e; cases r <;> simp [trace] at *
  | cons i t ih =>
    intro r e
    cases r with
    | nil => simp [trace] at e
    | cons j r =>
      simp only [trace,List.cons.injEq] at e
      have eq : i = j := h x e.1
      subst j
      rw [ih _ e.2]

def duration (ds : List (Fin (B+1))) := (ds.map (fun i => 2*i.val+1)).sum

theorem two_gaps [Fintype S] (f : S → S) (x : S)
    (small : Fintype.card S < width B) :
    ∃ i j : Fin (B+1), i ≠ j ∧ duration [i,j] = duration [j,i] ∧
      trace f x [i,j] = trace f x [j,i] := by
  have bad : ¬separates f x B := fun h => (lower f x h).not_gt small
  unfold separates Injective at bad
  push Not at bad
  obtain ⟨i,j,e,ne⟩ := bad
  have first : point f x i = point f x j := e
  have last : point f (point f x i) j = point f (point f x j) i := by
    unfold point
    rw [← iterate_add_apply,← iterate_add_apply,add_comm]
  refine ⟨i,j,ne,by simp [duration,add_comm],?_⟩
  simp only [trace,List.cons.injEq]
  exact ⟨first,last,trivial⟩

theorem attain (B : ℕ) :
    ∃ (f : ZMod (width B) → ZMod (width B)), ∀ x,
      Injective (trace (B:=B) f x) := by
  obtain ⟨odd,big⟩ := odd_width B
  exact ⟨fun y => y+1,recover _ (wheel odd big)⟩

-- Chronological order. A dip forces the next move to be an advance.
def allowed : Bool → List Bool → Prop
  | _, [] => True
  | peak, c::cs => (peak = true ∨ c = true) ∧ allowed c cs

def timed : Bool → List Bool → List Bool
  | _, [] => []
  | peak, c::cs => (peak && c) :: timed c cs

def read : Bool → List Bool → List Bool
  | _, [] => []
  | peak, b::bs => (!peak || b) :: read (!peak || b) bs

theorem timed_inverse (peak : Bool) (cs : List Bool) (ok : allowed peak cs) :
    read peak (timed peak cs) = cs := by
  induction cs generalizing peak with
  | nil => rfl
  | cons c cs ih =>
    have t : (!peak || (peak && c)) = c := by
      have a := ok.1
      cases peak <;> cases c <;> simp_all
    rw [timed,read,t,ih c ok.2]

def gap : ℕ → List Bool
  | 0 => [true]
  | d+1 => false :: true :: gap d

theorem gap_shape (d : ℕ) : allowed true (gap d) ∧ (gap d).length = 2*d+1 ∧
    timed true (gap d) = List.replicate (2*d) false ++ [true] := by
  induction d with
  | zero => simp [gap,allowed,timed]
  | succ d ih =>
    rw [gap,show 2*(d+1) = 2*d+1+1 by omega]
    simp [allowed,timed,ih.1,ih.2.1,ih.2.2,List.replicate_succ]

-- Counting only retreats instead of every move uses the input symbol.
theorem selective (B : ℕ) (x : ZMod (B+1)) :
    Injective (fun i : Fin (B+1) => (fun y : ZMod (B+1) => y+1)^[i.val] x) := by
  intro i j eq
  dsimp only at eq
  rw [turns,turns] at eq
  have e := add_left_cancel eq
  rw [ZMod.natCast_eq_natCast_iff] at e
  exact Fin.ext (e.eq_of_lt_of_lt i.isLt j.isLt)

theorem unbounded [Fintype S] (f : S → S) (x : S) : ¬ ∀ B, separates f x B := by
  intro h
  exact (odd_width (Fintype.card S)).2.not_ge (lower f x (h (Fintype.card S)))

-- A run of immediate pulses can bring the observer to every orbit point.
theorem along (f : S → S) (x : S) (h : Injective (trace (B:=B) f x)) (i : ℕ) :
    separates f (f^[i] x) B := by
  induction i generalizing x with
  | zero =>
    intro a b e
    have q : [a] = [b] := h (by simpa only [trace,List.cons.injEq] using
      (show point f x a = point f x b ∧ True from ⟨e,trivial⟩))
    simpa using q
  | succ i ih =>
    rw [iterate_succ_apply]
    apply ih
    intro a b eq
    have t : (0 : Fin (B+1)) :: a = 0 :: b := by
      apply h
      simp [trace,point,eq]
    simpa using t

theorem spacing (f : S → S) (x : S) (h : separates f x B)
    (t : ℕ) (pos : 0 < t) (back : f^[t] x = x) : width B ≤ t := by
  have no (d : ℕ) (hd : 0 < d) (hb : d ≤ B) (ret : f^[2*d] x = x) : False := by
    have eq : point f x d = point f x 0 := by
      unfold point
      rw [iterate_succ_apply',ret]; simp
    have z := h (a₁ := ⟨d,by omega⟩) (a₂ := ⟨0,by omega⟩) eq
    exact hd.ne' (congrArg Fin.val z)
  have big : B < t := by
    by_contra! le
    exact no t pos le (by rw [two_mul,iterate_add_apply,back,back])
  unfold width
  split
  · omega
  · by_contra! small
    have e : 2*(t/2) = t := by omega
    exact no (t/2) (by omega) (by omega) (by rw [e,back])

theorem rigid [Fintype S] (f : S → S) (x : S) (h : Injective (trace (B:=B) f x))
    (optimal : Fintype.card S = width B) : minimalPeriod f x = width B := by
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (width B+1) => f^[k.val] x) (by simp [optimal])
  have pair : ∃ a b : ℕ, a < b ∧ b ≤ width B ∧ f^[a] x = f^[b] x := by
    rcases lt_or_gt_of_ne ne with l|l
    · exact ⟨i,j,l,by omega,eq⟩
    · exact ⟨j,i,l,by omega,eq.symm⟩
  obtain ⟨a,b,lt,le,e⟩ := pair
  have far := spacing f _ (along f x h a) (b-a) (by omega)
    (by rw [← iterate_add_apply,Nat.sub_add_cancel lt.le,e])
  have start : a = 0 := by omega
  subst a
  have cyc : IsPeriodicPt f b x := e.symm
  have pos := cyc.minimalPeriod_pos (by omega)
  exact le_antisymm (minimalPeriod_le_card.trans optimal.le)
    (spacing f x (along f x h 0) _ pos (isPeriodicPt_minimalPeriod f x))

end DeepThought.PulseGaps
