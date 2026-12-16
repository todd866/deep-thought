import ReaderLink

/-! A single forward traversal suffices. Test each triple immediately.
If it fails, the one false report has been spent. Read two more bits
here, then take triples at phase two on all subsequent sites. -/
namespace DeepThought.ReaderForward
open Function ReaderTree ReaderRetry ReaderLink ReaderClock
variable {n : ℕ}

/-- The error has already occurred. Future triples start at parity,
so the second and third reports give the letter directly. -/
def after (est : Config n) (todo : List (Fin n)) : Tree n (3*todo.length) :=
  match todo with
  | [] => .leaf est
  | i :: tail => .branch (parity i) fun _ => .branch (first i) fun a =>
      .branch (second i) fun b => after (update est i (a,b)) tail

def walk (last : Fin n) (est : Config n) (todo : List (Fin n)) :
    Tree n (3*todo.length+2) :=
  match todo with
  | [] => .branch (first last) fun _ => .branch (second last) fun _ => .leaf est
  | i :: tail => .branch (first i) fun a => .branch (second i) fun b =>
      .branch (parity i) fun c =>
        if c = (a ^^ b) then walk i (update est i (a,b)) tail
        else .branch (first i) fun u => .branch (second i) fun v =>
          after (update est i (u,v)) tail

def Known (todo : List (Fin n)) (est y : Config n) := ∀ j, j ∉ todo → y j = est j

theorem extend {i : Fin n} {tail : List (Fin n)} {est y : Config n} {v : Letter}
    (prev : Known (i::tail) est y) (eq : y i = v) : Known tail (update est i v) y := by
  intro j hj
  by_cases e : j = i
  · subst j; simpa using eq
  · rw [update_of_ne e]
    exact prev j (by simp [e,hj])

theorem read_pair {u v : Bool} {a : Letter}
    (first_ok : miss u a.1 = 0) (second_ok : miss v a.2 = 0) : a = (u,v) := by
  simp [miss] at first_ok second_ok
  exact Prod.ext first_ok.symm second_ok.symm

theorem reliable (est : Config n) (todo : List (Fin n)) (cost : Config n → ℕ)
    (inv : ∀ y, cost y ≤ 1 → cost y = 1 ∧ Known todo est y) :
    Solves (after est todo) cost := by
  induction todo generalizing est cost with
  | nil =>
    intro y hy
    exact funext (fun j => (inv y hy).2 j (by simp))
  | cons i tail ih =>
    intro c a b
    apply ih
    intro y h
    change cost y + miss c ((y i).1 ^^ (y i).2) + miss a (y i).1 + miss b (y i).2 ≤ 1 at h
    obtain ⟨paid,known⟩ := inv y (by omega)
    constructor
    · change cost y + miss c ((y i).1 ^^ (y i).2) + miss a (y i).1 + miss b (y i).2 = 1
      omega
    · exact extend known (read_pair (by omega) (by omega))

theorem corrected (last : Fin n) (est : Config n) (todo : List (Fin n)) (cost : Config n → ℕ)
    (inv : ∀ y, cost y ≤ 1 → Known todo est y) :
    Solves (walk last est todo) cost := by
  induction todo generalizing last est cost with
  | nil =>
    intro a b y hy
    change cost y + miss a (y last).1 + miss b (y last).2 ≤ 1 at hy
    exact funext (fun j => inv y (by omega) j (by simp))
  | cons i tail ih =>
    rw [walk]
    intro a b c
    dsimp only
    by_cases good : c = (a ^^ b)
    · rw [ite_eq_left good]
      apply ih
      intro y h
      change cost y + miss a (y i).1 + miss b (y i).2 +
        miss c ((y i).1 ^^ (y i).2) ≤ 1 at h
      apply extend (inv y (by omega))
      exact detect (a,b,c) (y i) (by simp only [errors]; omega) (fun bad => bad good)
    · rw [ite_eq_right good]
      intro u v
      apply reliable
      intro y h
      change cost y + miss a (y i).1 + miss b (y i).2 +
        miss c ((y i).1 ^^ (y i).2) + miss u (y i).1 + miss v (y i).2 ≤ 1 at h
      have spent : errors (a,b,c) (y i) ≠ 0 := fun eq => (sound _ _ eq).1 good
      simp only [errors] at spent
      constructor
      · change cost y + miss a (y i).1 + miss b (y i).2 +
          miss c ((y i).1 ^^ (y i).2) + miss u (y i).1 + miss v (y i).2 = 1
        omega
      · exact extend (inv y (by omega)) (read_pair (by omega) (by omega))

theorem late_clock (est : Config n) (todo : List (Fin n)) (k : ℕ) (h : k%3 = 2) :
    timed k (after est todo) = after est todo := by
  induction todo generalizing est k with
  | nil => rfl
  | cons i tail ih =>
    have h1 : (k+1)%3 = 0 := by omega
    have h2 : (k+1+1)%3 = 1 := by omega
    have h3 : (k+1+1+1)%3 = 2 := by omega
    simp only [after,timed,ReaderBlocks.probe,h,h1,h2,first,second,parity]
    simp [ih _ _ h3]

theorem clock (last : Fin n) (est : Config n) (todo : List (Fin n)) (k : ℕ)
    (h : k%3 = 0) : timed k (walk last est todo) = walk last est todo := by
  induction todo generalizing last est k with
  | nil =>
    have h1 : (k+1)%3 = 1 := by omega
    simp [walk,timed,ReaderBlocks.probe,first,second,h,h1]
  | cons i tail ih =>
    have h1 : (k+1)%3 = 1 := by omega
    have h2 : (k+1+1)%3 = 2 := by omega
    have h3 : (k+1+1+1)%3 = 0 := by omega
    have h4 : (k+1+1+1+1)%3 = 1 := by omega
    have h5 : (k+1+1+1+1+1)%3 = 2 := by omega
    simp only [walk,timed,ReaderBlocks.probe,first,second,parity,h,h1,h2]
    simp only [ite_true, Nat.reduceEqDiff, ite_false]
    apply congrArg
    funext a
    apply congrArg
    funext b
    apply congrArg
    funext c
    split
    · exact ih _ _ _ h3
    · simp [timed,ReaderBlocks.probe,first,second,h3,h4,late_clock _ _ _ h5]

theorem achieve (d : Equiv.Perm (Fin n)) (m : ℕ) (close : d^(2^m) = 1)
    (i : Fin n) : ∃ tree : Tree n (3*n+2), Works d m 0 tree (fun _ => 0) := by
  let blank : Config n := fun _ => (false,false)
  let tree := walk i blank (List.finRange n)
  have ok : Works d m 0 tree (fun _ => 0) := by
    apply (interpret d m close 0 tree (fun _ => 0)).mpr
    rw [show timed 0 tree = tree from clock _ _ _ _ rfl]
    apply corrected
    intro y _ j hj
    exact False.elim (hj (List.mem_finRange j))
  have e : ∃ a : Tree n (3*(List.finRange n).length+2), Works d m 0 a (fun _ => 0) :=
    ⟨tree,ok⟩
  rw [List.length_finRange] at e
  exact e

end DeepThought.ReaderForward
