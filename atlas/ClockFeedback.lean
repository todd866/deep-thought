import ClockGeometry
namespace DeepThought.ClockFeedback
open DeepThought.TravellingClock DeepThought.ClockArray DeepThought.ClockGeometry

def fits (w : Nat) : Tree → Nat → Prop
  | .answer _, _ => True
  | .ask _ _ _, 0 => False
  | .ask i a b, n+1 => i < w ∧ fits w a n ∧ fits w b n

def test (i : Nat) (b : Bool) (yes no : Tree) :=
  if b then Tree.ask i yes no else Tree.ask i no yes

def check (i : Nat) (b : Bool) := test i b (.answer true) (.answer false)

-- Remember the initial bit. At the first change jump forward by p.
def scan (p : Nat) (b : Bool) (j : Nat) : Nat → Tree
  | 0 => check p b
  | n+1 => test j b (scan p b (j+1) n) (check (p+j) (!b))

def observe (p : Nat) := Tree.ask 0 (scan p true 1 (p-1)) (scan p false 1 (p-1))

private theorem fitsTest {w i n : Nat} {a c : Tree} (b : Bool) (hi : i < w)
    (ha : fits w a n) (hc : fits w c n) : fits w (test i b a c) (n+1) := by
  cases b <;> simp [test,fits,hi,ha,hc]

private theorem budget (p : Nat) (hp : 1 < p) (b : Bool) (n j : Nat)
    (e : j+n=p) : fits (2*p) (scan p b j n) (n+1) := by
  induction n generalizing j with
  | zero => exact fitsTest b (by omega) (by trivial) (by trivial)
  | succ n ih =>
    exact fitsTest b (by omega) (ih (j+1) (by omega))
      (fitsTest (!b) (by omega) (by trivial) (by trivial))

theorem resources (p : Nat) (hp : 1 < p) : fits (2*p) (observe p) (p+1) := by
  have aux (b : Bool) := budget p hp b (p-1) 1 (by omega)
  rw [show p-1+1=p by omega] at aux
  exact ⟨by omega,aux true,aux false⟩

private theorem yes {x : Stream} {i : Nat} {b : Bool} (a c : Tree)
    (h : x i = (b = true)) : evaluate x (test i b a c) = evaluate x a := by
  cases b <;> simp [test,evaluate,h]

private theorem no {x : Stream} {i : Nat} {b : Bool} (a c : Tree)
    (h : x i ≠ (b = true)) : evaluate x (test i b a c) = evaluate x c := by
  cases b
  · have hi : x i := by
      apply Classical.byContradiction
      intro hn; apply h; simp [hn]
    simp [test,evaluate,hi]
  · have hi : ¬x i := by intro hi; apply h; simp [hi]
    simp [test,evaluate,hi]

private theorem checked (x : Stream) (i : Nat) (b : Bool) :
    evaluate x (check i b) = true ↔ x i = (b = true) := by
  unfold check
  by_cases h : x i = (b = true)
  · rw [yes _ _ h]; exact iff_of_true rfl h
  · rw [no _ _ h]; exact iff_of_false (by change ¬(false = true); decide) h

private theorem oddGood {p : Nat} {x : Stream} (a : periodic x p) (odd : p%2=1) :
    half x := (oddPart 0 odd (by simpa using a : periodic x (p*2^0))).mpr a

private theorem flat {x : Stream} {p k : Nat} (a : periodic x (p+1))
    (size : p+1=2^k) : half x ↔ ∀ i < p+1, x i = x 0 := by
  rw [oddPart k (show 1%2=1 by decide) (by simpa [size] using a : periodic x (1*2^k))]
  constructor
  · intro h i _
    induction i with
    | zero => rfl
    | succ i ih => exact (h i).trans (ih (by omega))
  · intro h
    have all (i : Nat) : x i = x 0 := by
      induction i using Nat.strongRecOn with
      | ind i ih =>
        by_cases hi : i < p+1
        · exact h _ hi
        have e := a (i-(p+1))
        rw [Nat.sub_add_cancel (Nat.le_of_not_lt hi)] at e
        exact e.trans (ih _ (by omega))
    intro i; exact (all _).trans (all _).symm

private theorem correctScan {x : Stream} {p k : Nat}
    (odd : p%2=1) (size : p+1=2^k) (hx : promised p x) (b : Bool)
    (n j : Nat) (hj : 0 < j) (e : j+n=p)
    (seen : ∀ i < j, x i = (b = true)) :
    evaluate x (scan p b j n) = true ↔ half x := by
  have init := seen 0 hj
  induction n generalizing j with
  | zero =>
    rw [scan,checked]
    rcases hx with a|a
    · exact iff_of_true (by simpa using (a 0).trans init) (oddGood a odd)
    · rw [flat a size]
      constructor
      · intro h i hi
        by_cases lt : i < j
        · exact (seen i lt).trans init.symm
        · rw [show i=p by omega,h,init]
      · intro h; exact (h p (by omega)).trans init
  | succ n ih =>
    rw [scan]
    by_cases bit : x j = (b=true)
    · rw [yes _ _ bit]
      apply ih (j+1) (by omega) (by omega)
      intro i hi
      by_cases lt : i < j
      · exact seen i lt
      · rw [show i=j by omega,bit]
    · rw [no _ _ bit,checked]
      rcases hx with a|a
      · have opposite : x j = ((!b)=true) := by
          cases b
          · have val : x j := by
              apply Classical.byContradiction; intro hn; apply bit; simp [hn]
            simp [val]
          · have val : ¬x j := by intro h; apply bit; simp [h]
            simp [val]
        rw [Nat.add_comm p j,a]
        exact iff_of_true opposite (oddGood a odd)
      · rw [flat a size,show p+j=j-1+(p+1) by omega,a,seen (j-1) (by omega)]
        refine iff_of_false (by cases b <;> simp) ?_
        intro h; exact bit ((h j (by omega)).trans init)

theorem correct {x : Stream} {p k : Nat} (hp : 1 < p) (odd : p%2=1)
    (size : p+1=2^k) (hx : promised p x) : evaluate x (observe p) = true ↔ half x := by
  have aux (b : Bool) (h : x 0 = (b=true)) :=
    correctScan odd size hx b (p-1) 1 (by omega) (by omega)
      (fun i hi => by rw [show i=0 by omega]; exact h)
  change evaluate x (test 0 true (scan p true 1 (p-1)) (scan p false 1 (p-1))) = true ↔ _
  by_cases h : x 0 = (true=true)
  · rw [yes _ _ h]; exact aux true h
  · rw [no _ _ h]
    have v : ¬x 0 := by intro a; apply h; simp [a]
    exact aux false (by simp [v])

private theorem indistinguishable {x y : Stream} {w : Nat} (same : ∀ i < w, x i = y i)
    (t : Tree) (n : Nat) (fit : fits w t n) :
    evaluate x t = evaluate y t ∧ (blankPath t).length ≤ n := by
  induction t generalizing n with
  | answer b => exact ⟨rfl,Nat.zero_le _⟩
  | ask i a b ia ib =>
    cases n with
    | zero => exact False.elim fit
    | succ n =>
      obtain ⟨hi,ha,hb⟩ := (show i < w ∧ fits w a n ∧ fits w b n from fit)
      have ca := (ia n ha).1
      obtain ⟨cb,sz⟩ := ib n hb
      refine ⟨?_,Nat.succ_le_succ sz⟩
      classical
      change (if x i then evaluate x a else evaluate x b) =
        (if y i then evaluate y a else evaluate y b)
      rw [same i hi,ca,cb]

theorem necessary {p w n : Nat} (hp : 1 < p) (odd : p%2=1)
    (t : Tree) (fit : fits w t n)
    (ok : ∀ x, promised p x → (evaluate x t = true ↔ half x)) :
    p+1 ≤ n ∧ 2*p ≤ w := by
  obtain ⟨a,b,e⟩ := sharp p hp odd
  refine ⟨Nat.le_trans (adaptive odd t ok)
    (indistinguishable (x:=pulse p 1) (y:=pulse p 1) (fun _ _ => rfl) t n fit).2,?_⟩
  apply Nat.le_of_not_gt
  intro narrow
  have eq := (indistinguishable (w:=w) (fun i hi => e i (by omega)) t n fit).1
  have accept := (ok _ (.inl (repeats p 1))).mpr a
  rw [eq] at accept
  exact b ((ok _ (.inr (repeats (p+1) 2))).mp accept)

end DeepThought.ClockFeedback
