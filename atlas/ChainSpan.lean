import Std
import ChainDegree
namespace DeepThought.ChainSpan
open DeepThought.ParityChain DeepThought.ChainMemory DeepThought.ChainBoundary
  DeepThought.ChainRelations DeepThought.ChainOrder DeepThought.ChainDegree

def window (a n : Nat) (g : Row → Bool) :=
  ∀ x y, (∀ j, a ≤ j → j < a+n → x j = y j) → g x = g y

private theorem plusDegree (d : Nat) (f g : Row → Bool)
    (h : degree d (fun x => f x ^^ g x)) : degree d f ∨ degree d g := by
  induction d generalizing f g with
  | zero =>
    obtain ⟨x,hx⟩ := h
    cases e : f x with
    | true => exact Or.inl ⟨x,e⟩
    | false => exact Or.inr ⟨x,by simpa [e] using hx⟩
  | succ d ih =>
    obtain ⟨i,hi⟩ := h
    have e : diff i (fun x => f x ^^ g x) = fun x => diff i f x ^^ diff i g x := by
      funext x; simp [diff,Bool.xor_left_comm,Bool.xor_comm]
    rw [e] at hi
    rcases ih _ _ hi with u|u
    · exact Or.inl ⟨i,u⟩
    · exact Or.inr ⟨i,u⟩

private theorem translate (d : Nat) (g : Row → Bool) (v : Row)
    (h : degree d (fun x => g (mix x v))) : degree d g := by
  induction d generalizing g with
  | zero =>
    obtain ⟨x,hx⟩ := h
    exact ⟨_,hx⟩
  | succ d ih =>
    obtain ⟨i,hi⟩ := h
    have e : diff i (fun x => g (mix x v)) = fun x => diff i g (mix x v) := by
      have b (x : Row) : mix (mix x (spike i)) v = mix (mix x v) (spike i) := by
        funext j; simp [mix,Bool.xor_comm]
      funext x; simp only [diff,b]
    rw [e] at hi
    exact ⟨i,ih _ hi⟩

private theorem degreeStep (d : Nat) (g : Row → Bool)
    (h : degree d (fun x => g (step x))) : degree d g := by
  induction d generalizing g with
  | zero =>
    obtain ⟨x,hx⟩ := h
    exact ⟨_,hx⟩
  | succ d ih =>
    obtain ⟨i,hi⟩ := h
    have e : diff i (fun x => g (step x)) =
        fun x => (fun y => g y ^^ g (mix y (step (spike i)))) (step x) := by
      funext x; simp only [diff,show step (mix x (spike i)) = mix (step x) (step (spike i)) from linear 1 x (spike i)]
    rw [e] at hi
    have u := ih (fun y => g y ^^ g (mix y (step (spike i)))) hi
    cases i with
    | zero =>
      have b : step (spike 0) = spike 0 := by funext j; simp [step,spike]
      rw [b] at u
      exact ⟨0,u⟩
    | succ i =>
      have b : step (spike (i+1)) = mix (spike i) (spike (i+1)) := by
        funext j; simp [step,spike,mix,Bool.xor_comm]
      rw [b] at u
      have c : (fun y => g y ^^ g (mix y (mix (spike i) (spike (i+1))))) =
          fun y => diff i g y ^^ diff (i+1) g (mix y (spike i)) := by
        have a (y : Row) : mix y (mix (spike i) (spike (i+1))) =
            mix (mix y (spike i)) (spike (i+1)) := by funext j; simp [mix]
        funext y; simp [a,diff]
      rw [c] at u
      rcases plusDegree _ _ _ u with v|v
      · exact ⟨i,v⟩
      · exact ⟨i+1,translate _ _ _ v⟩
private theorem next (m : Nat) (x : Row) : run m (step x) = run (m+1) x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [run,ih]; rfl

-- Forgetting the common orientation shortens the required window by one.
theorem shrink (a n m : Nat) (g : Row → Bool) (localG : window a n g)
    (keep : survives (m+1) g) :
    ∃ h, g = (fun x => h (step x)) ∧ window a (n-1) h ∧ survives m h := by
  let back := assemble 1 (fun _ => false)
  have right (x) : step (back x) = x := (realisePast 1 _ x).2
  have factor (x) : g x = g (back (step x)) := by
    apply keep
    rw [← next,← next,right]
  refine ⟨fun y => g (back y),funext factor,?_,?_⟩
  · intro x y eq
    let b := back x a ^^ back y a
    let z := fun j => back y j ^^ b
    have same : step z = y := by
      have c : step z = step (back y) := by funext j; simp [step,z,Bool.xor_comm,Bool.xor_left_comm]
      exact c.trans (right y)
    have equal (i : Nat) (hi : i < n) : back x (a+i) = z (a+i) := by
      induction i with
      | zero => simp [z,b,Bool.xor_comm]
      | succ i ih =>
        have q := eq (a+i) (by omega) (by omega)
        rw [← right x,← same] at q
        unfold step at q
        rw [ih (by omega)] at q
        rw [← Nat.add_assoc]
        exact Bool.xor_right_inj.mp q
    have c : g z = g (back y) := by rw [factor z,same]
    apply Eq.trans _ c
    apply localG
    intro j lo hi
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
    exact equal i (by omega)
  · intro x y eq
    apply keep
    rw [← next,← next,right,right,eq]

private theorem count (d : Nat) (g : Row → Bool) (L : List Nat) (onL : supported g L)
    (deg : degree d g) : d ≤ L.length := by
  induction d generalizing g L with
  | zero => omega
  | succ d ih =>
    obtain ⟨i,h⟩ := deg
    have a := ih _ _ (delete onL i) h
    have mem : i ∈ L := by
      apply Classical.byContradiction
      intro no
      obtain ⟨x,e⟩ := nonzero h
      have b := onL x (mix x (spike i)) (by
        intro j hj; simp [mix,spike,show j ≠ i by intro q; subst j; contradiction])
      simp [diff,b] at e
    rw [List.length_erase_of_mem mem] at a
    have := List.length_pos_of_mem mem
    omega

theorem spanBound (a n m d : Nat) (g : Row → Bool) (localG : window a n g)
    (keep : survives m g) (deg : degree (d+1) g) : m+d+1 ≤ n := by
  induction m generalizing n g with
  | zero =>
    have q : supported g ((List.range n).map (fun i => a+i)) := by
      intro x y eq
      apply localG
      intro j lo hi
      exact eq j (List.mem_map.mpr ⟨j-a,List.mem_range.mpr (by omega),by omega⟩)
    simpa using count _ _ _ q deg
  | succ m ih =>
    obtain ⟨h,rfl,b,c⟩ := shrink _ _ _ _ localG keep
    have := ih _ _ b c (degreeStep _ _ deg)
    omega
-- Read the conjunction of d adjacent cells at time m.
def every : Nat → Row → Bool
  | 0, _ => true
  | d+1, y => every d y && y d

def test (m d : Nat) (x : Row) := every d (run m x)

theorem fitsWindow (m d : Nat) : window 0 (m+d) (test m d) := by
  induction d with
  | zero => intro x y _; rfl
  | succ d ih =>
    intro x y eq
    have a := ih x y (fun j lo hi => eq j lo (by omega))
    have b : run m x d = run m y d := locality m d (fun j _ hi => eq j (by omega) (by omega))
    change (test m d x && run m x d) = (test m d y && run m y d)
    rw [a,b]

private theorem outside (t i j : Nat) (lt : i+t < j) : run t (spike j) i = false := by
  have h : run t (spike j) i = run t (fun _ => false) i :=
    locality _ _ (by intro k _ hi; simp [spike,show k ≠ j by omega])
  rw [h]
  exact stays (n:=0) (x:=fun _ => false) (fun _ _ => rfl) t i (by omega)

private theorem edgeBit (m d : Nat) : run m (spike (m+d)) d = true := by
  induction m generalizing d with
  | zero => simp [run,spike]
  | succ m ih =>
    rw [run,step,outside m d _ (by omega),Bool.false_xor,
        show m+1+d = m+(d+1) by omega,ih]

theorem degreeTest (m d : Nat) : degree d (test m d) := by
  induction d with
  | zero => exact ⟨fun _ => false,rfl⟩
  | succ d ih =>
    refine ⟨m+d,?_⟩
    have e : diff (m+d) (test m (d+1)) = test m d := by
      funext x
      have a := fitsWindow m d (mix x (spike (m+d))) x (by
        intro i _ h; simp [mix,spike,show i ≠ m+d by omega])
      change ((test m d x && run m x d) ^^
        (test m d (mix x (spike (m+d))) && run m (mix x (spike (m+d))) d)) = test m d x
      rw [a,linear,mix,edgeBit]
      cases test m d x <;> cases run m x d <;> rfl
    rwa [e]

theorem sharp (m d : Nat) :
    window 0 (m+(d+1)) (test m (d+1)) ∧ degree (d+1) (test m (d+1)) ∧
    ¬ degree (d+2) (test m (d+1)) ∧ survives m (test m (d+1)) ∧
    ¬ survives (m+1) (test m (d+1)) := by
  have keep : survives m (test m (d+1)) := fun _ _ eq => congrArg (every _) eq
  refine ⟨fitsWindow _ _,degreeTest _ _,?_,keep,?_⟩
  · intro h
    have := spanBound 0 _ m (d+1) _ (fitsWindow _ _) keep h
    omega
  · intro h
    let pre := assemble m (fun _ => false)
    have e (y : Row) : run m (pre y) = y := (realisePast m _ y).2
    have bad := h (pre (fun _ => true)) (pre (fun _ => false)) (by
      rw [run,run,e,e]; funext j; rfl)
    have b (j : Nat) : every j (fun _ => true) = true := by
      induction j with
      | zero => rfl
      | succ j ih => simp [every,ih]
    unfold test at bad
    rw [e,e,b,every] at bad
    simp at bad
end DeepThought.ChainSpan
