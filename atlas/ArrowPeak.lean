import ArrowNoise
namespace DeepThought.ArrowPeak
open DeepThought.ArrowNoise

def side (P : Law) (a : Bool) := ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, P a b c d
def valid (P : Law) := ∀ a b c d, 0 ≤ P a b c d
def flip (P : Law) : Law := fun a b c d => P (!a) (!b) (!c) (!d)
def onCycle (P : Law) :=
  P true true false true + P true false true false + P false true false false +
  P true false false true + P false false true true + P false true true false

theorem flipStationary (P : Law) (s : stationary P) : stationary (flip P) := by
  intro a b c
  simp only [flip,Bool.not_false,Bool.not_true]
  linarith [s (!a) (!b) (!c)]

theorem flipDelta (P : Law) (s : stationary P) : delta (flip P) = -delta P := by
  have e := profile P s false false true false
  norm_num [delta,flip,shape,sign] at e ⊢
  linarith

theorem positiveSide (P : Law) (s : stationary P) (v : valid P) (a : Bool) :
    3 * delta P ≤ side P a := by
  have h := profile P s true false true false
  have j := profile P s false true false false
  have k := profile P s false false true true
  norm_num [shape,sign] at h j k
  cases a
  · simp only [side,Fintype.sum_bool]
    linarith [s false true true,v false false false false,v false false false true,
      v false false true false,v false true false true,v true true false false,v true false true true]
  · simp only [side,Fintype.sum_bool,delta] at *
    linarith [s true false false,v true true true false,v true true true true,
      v false false true false,v false true false true,v true true false false,v true false true true]

theorem bias (P : Law) (s : stationary P) (v : valid P) (a : Bool) :
    3 * |delta P| ≤ side P a := by
  have lo := positiveSide (flip P) (flipStationary P s) (fun _ _ _ _ => v _ _ _ _) (!a)
  rw [flipDelta P s] at lo
  have e : side (flip P) (!a) = side P a := by
    simp only [side,Fintype.sum_bool,flip,Bool.not_not,Bool.not_true,Bool.not_false]
    ring
  rw [e] at lo
  rcases le_total 0 (delta P) with h|h
  · rw [abs_of_nonneg h]; exact positiveSide P s v a
  · rw [abs_of_nonpos h]; linarith

theorem peak (P : Law) (s : stationary P) (v : valid P)
    (total : side P false + side P true = 1) : variation P ≤ 2/3 := by
  rw [distance P s]
  linarith [bias P s v false,bias P s v true]

theorem stability (P : Law) (s : stationary P) (v : valid P)
    (total : side P false + side P true = 1) :
    1 - onCycle P ≤ 2*(1 - 6*delta P) := by
  have h := profile P s true false true false
  have j := profile P s false true false false
  have k := profile P s false false true true
  norm_num [shape,sign] at h j k
  simp only [side,Fintype.sum_bool] at total
  unfold onCycle
  simp only [delta] at h j k ⊢
  linarith [s true false false,s false true true,s false false false,s true true true,
    v false false false false,v true true true true,v false false true false,
    v false true false true,v true true false false,v true false true true]

noncomputable def cycleLaw : Law := fun a b c d =>
  if (a,b,c,d) ∈ ([(true,true,false,true),(true,false,true,false),(false,true,false,false),
    (true,false,false,true),(false,false,true,true),(false,true,true,false)] : List _) then 1/6 else 0

theorem attained : stationary cycleLaw ∧ valid cycleLaw ∧
    side cycleLaw false + side cycleLaw true = 1 ∧ variation cycleLaw = 2/3 := by
  have s : stationary cycleLaw := by
    intro a b c
    cases a <;> cases b <;> cases c <;> norm_num [cycleLaw]
  refine ⟨s,?_,?_,?_⟩
  · intro a b c d
    unfold cycleLaw
    split <;> norm_num
  · norm_num [side,Fintype.sum_bool,cycleLaw]
  · rw [distance _ s]
    norm_num [delta,cycleLaw]

def phase (a b c : Bool) : ℕ :=
  match a,b,c with
  | true,true,false => 0
  | true,false,true => 1
  | false,true,false => 2
  | true,false,false => 3
  | false,false,true => 4
  | false,true,true => 5
  | _,_,_ => 6

def display (j : ℕ) := decide (j = 0 ∨ j = 1 ∨ j = 3)

theorem force (P : Law) (s : stationary P) (v : valid P)
    (total : side P false + side P true = 1) (top : delta P = 1/6) :
    ∀ a b c d, 0 < P a b c d →
      phase a b c < 6 ∧ display (phase a b c) = a ∧
        phase b c d = (phase a b c + 1)%6 := by
  have l := stability P s v total
  rw [top] at l
  simp only [side,Fintype.sum_bool] at total
  unfold onCycle at l
  have t : ∀ a b c d : Bool, 0 ≤ P a b c d := v
  intro a b c d h
  cases a <;> cases b <;> cases c <;> cases d <;>
    first | decide | linarith [t false false false false,t false false false true, t false false true false,t false true false true,t false true true true, t true false false false,t true false true true,t true true false false, t true true true false,t true true true true]

theorem clock (P : Law) (s : stationary P) (v : valid P)
    (total : side P false + side P true = 1) (top : delta P = 1/6)
    (x : ℕ → Bool) (ok : ∀ i, 0 < P (x i) (x (i+1)) (x (i+2)) (x (i+3))) :
    ∃ j < 6, ∀ i, x i = display ((j+i)%6) := by
  let f (i : ℕ) := phase (x i) (x (i+1)) (x (i+2))
  have q (i : ℕ) : f i < 6 ∧ display (f i) = x i ∧ f (i+1) = (f i + 1)%6 :=
    force P s v total top _ _ _ _ (ok i)
  have eq (i : ℕ) : f i = (f 0+i)%6 := by
    induction i with
    | zero => simp [Nat.mod_eq_of_lt (q 0).1]
    | succ i ih =>
      rw [(q i).2.2,ih,Nat.mod_add_mod,Nat.add_assoc]
  exact ⟨f 0,(q 0).1,fun i => by rw [← eq i,(q i).2.1]⟩

end DeepThought.ArrowPeak
