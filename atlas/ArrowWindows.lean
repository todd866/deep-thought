import LagWindow
namespace DeepThought.ArrowWindows
open DeepThought.LagWindow
variable {n : ℕ}

def mirror (t : Word n) : Word n := fun i => t i.rev
def mid (n : ℕ) (x : ℕ → Bool) (j : ℕ) : Word n := fun i => x (j+1+i.val)

def Fits (g : Word n → Bool) (x : ℕ → Bool) (k : ℕ) :=
  ∀ j < k, x (j+n+1) = (x j ^^ g (mid n x j))

def back (n k : ℕ) (x : ℕ → Bool) (j : ℕ) := x (n+k-j)

def Ambiguous (g : Word n → Bool) (x : ℕ → Bool) (k : ℕ) :=
  Fits g x k ∧ Fits g (back n k x) k

theorem backward (g : Word n → Bool) (x : ℕ → Bool) (k : ℕ) :
    Fits g (back n k x) k ↔
      ∀ j < k, x j = (x (j+n+1) ^^ g (mirror (mid n x j))) := by
  have eq (j l : ℕ) (h : j+l+1 = k) :
      mid n (back n k x) l = mirror (mid n x j) := by
    funext i
    simp only [mid,back,mirror,Fin.val_rev]
    congr 1; omega
  constructor
  · intro a j hj
    have p := a (k-1-j) (by omega)
    rw [eq j _ (by omega)] at p
    unfold back at p
    rwa [show n+k-(k-1-j+n+1) = j by omega,show n+k-(k-1-j) = j+n+1 by omega] at p
  intro a l hl
  rw [eq (k-1-l) _ (by omega)]
  unfold back
  rw [show n+k-(l+n+1) = k-1-l by omega,show n+k-l = k-1-l+n+1 by omega]
  exact a _ (by omega)

theorem criterion (g : Word n → Bool) (x : ℕ → Bool) (k : ℕ) (f : Fits g x k) :
    Ambiguous g x k ↔ ∀ j < k, g (mid n x j) = g (mirror (mid n x j)) := by
  rw [Ambiguous,backward,and_iff_right f]
  apply forall_congr'; intro j
  apply forall_congr'; intro h
  rw [f j h]
  cases x j <;> cases g (mid n x j) <;> cases g (mirror (mid n x j)) <;> decide

theorem two_blind (g : Word n → Bool) : ∃ x, Ambiguous g x 2 := by
  let x := fun i : ℕ => if i = 0 ∨ i = n+2 then g (fun _ => false) else false
  have m (j : ℕ) (h : j < 2) : mid n x j = fun _ => false := by
    funext i
    simp only [mid,x]
    simp only [show ¬ (j+1+i.val = 0 ∨ j+1+i.val = n+2) by omega, if_false]
  have f : Fits g x 2 := by
    intro j hj
    rw [m j hj]
    interval_cases j <;> simp [x,show 1+n+1 = n+2 by omega]
  refine ⟨x,(criterion g x 2 f).mpr ?_⟩
  intro j hj
  rw [m j hj]
  rfl

def turn (rank : Word n → ℕ) (t : Word n) : Bool := decide (rank (mirror t) ≤ rank t)

theorem palindrome (rank : Word n → ℕ) (inj : Function.Injective rank) (t : Word n) :
    turn rank t = turn rank (mirror t) ↔ t = mirror t := by
  have r : mirror (mirror t) = t := by funext i; simp [mirror]
  constructor
  · unfold turn
    rw [r]
    intro a
    apply inj
    by_cases b : rank (mirror t) ≤ rank t
    · simp [b] at a; omega
    simp [b] at a; omega
  exact fun h => congrArg (turn rank) h

theorem three_clear (hn : 2 ≤ n) (rank : Word n → ℕ) (inj : Function.Injective rank)
    (x : ℕ → Bool) : ¬ Ambiguous (turn rank) x 3 := by
  intro a
  have p (j : ℕ) (h : j < 3) := (palindrome rank inj _).mp
    ((criterion _ x 3 a.1).mp a j h)
  have symm (j i : ℕ) (h : j < 3) (l : i < n) :
      x (j+1+i) = x (j+n-i) := by
    have q := congrFun (p j h) ⟨i,l⟩
    simp only [mid,mirror,Fin.val_rev] at q
    rwa [show j+1+(n-(i+1)) = j+n-i by omega] at q
  have eq : x (1+n+1) = x 1 := by
    have u := symm 0 0 (by decide) (by omega)
    have v := symm 1 1 (by decide) (by omega)
    have w := symm 2 0 (by decide) (by omega)
    rw [show 1+n+1 = 2+n-0 by omega,← w,v,show 1+n-1 = 0+n-0 by omega,← u]
  have b := a.1 1 (by decide)
  rw [eq,turn,← p 1 (by decide)] at b
  cases z : x 1 <;> simp [z] at b

def block (n : ℕ) (x : ℕ → Bool) (j : ℕ) : Word (n+1) := fun i => x (j+i.val)

theorem realized (g : Word n → Bool) (x : ℕ → Bool) (k : ℕ) :
    Fits g x k ↔ ∃ s, ∀ j ≤ k, (advance (rule g))^[j] s = block n x j := by
  have t (j : ℕ) : Fin.tail (block n x j) = mid n x j := by
    funext i; simp [Fin.tail,block,mid,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  constructor
  · intro a
    refine ⟨block n x 0,?_⟩
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih (by omega)]
      funext i
      refine Fin.lastCases ?_ (fun q => ?_) i
      · rw [last,rule,t]
        simp only [block,Fin.val_zero,Nat.add_zero,Fin.val_last]
        rw [show j+1+n = j+n+1 by omega,a j hj]
      rw [shift]
      simp [block,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  rintro ⟨s,h⟩ j hj
  have e := h (j+1) hj
  rw [Function.iterate_succ_apply',h j (by omega)] at e
  have p := congrFun e (Fin.last n)
  rw [last,rule,t] at p
  simp only [block,Fin.val_zero,Nat.add_zero,Fin.val_last] at p
  rwa [show j+n+1 = j+1+n by omega,eq_comm]

theorem optimal (hn : 2 ≤ n) :
    ∃ g : Word n → Bool, Function.Bijective (advance (rule g)) ∧
      (∀ x, ¬ Ambiguous g x 3) ∧ ∃ x, Ambiguous g x 2 := by
  let r := Fintype.equivFin (Word n)
  let rank := fun t => (r t).val
  have inj : Function.Injective rank := fun _ _ h => r.injective (Fin.ext h)
  exact ⟨turn rank,reversible _,three_clear hn rank inj,two_blind _⟩

theorem reverse_law (g : Word n → Bool) (x : ℕ → Bool) (k : ℕ) (f : Fits g x k) :
    Fits (g ∘ mirror) (back n k x) k := by
  rw [backward]
  intro j hj
  have r : mirror (mirror (mid n x j)) = mid n x j := by funext i; simp [mirror]
  rw [Function.comp_apply,r,f j hj]
  cases x j <;> cases g (mid n x j) <;> decide

theorem tiny (hn : n ≤ 1) (g : Word n → Bool) (x : ℕ → Bool) (k : ℕ) (f : Fits g x k) :
    Ambiguous g x k := by
  apply (criterion g x k f).mpr
  intro j _
  apply congrArg g
  funext i
  have a : i.rev = i := Fin.ext (by simp only [Fin.val_rev]; omega)
  simp [mirror,a]
end DeepThought.ArrowWindows
