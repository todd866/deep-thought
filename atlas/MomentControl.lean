import MomentExchange
noncomputable section
namespace DeepThought.MomentControl
open MomentNetwork MomentMemory MomentExchange Real
variable {m : ℕ}

-- Reading a fixed sequence of coupling zones along a real coordinate.
def phase (s : ℝ) := π * min 1 (max 0 s)
def scan : List (Cmd m) → ℝ → Bank m → Bank m
  | [], _, x => x
  | c :: cs, s, x => scan cs (s-1) (flow c (phase s) x)
def back : List (Cmd m) → ℝ → Bank m → Bank m
  | [], _, x => x
  | c :: cs, s, x => flow c (-(phase s)) (back cs (s-1) x)

theorem cancel (cs : List (Cmd m)) (s : ℝ) (x : Bank m) :
    back cs s (scan cs s x) = x ∧ scan cs s (back cs s x) = x := by
  induction cs generalizing s x with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    simp only [back,scan,(ih _ _).1,add_neg_cancel,← evolution,neg_add_cancel,start,
      (ih _ _).2,and_true]

theorem before (cs : List (Cmd m)) (s : ℝ) (hs : s ≤ 0) (x : Bank m) :
    scan cs s x = x := by
  induction cs generalizing s x with
  | nil => rfl
  | cons c cs ih =>
    rw [scan,ih _ (by linarith)]
    simp [phase,max_eq_left hs,start]

theorem after (cs : List (Cmd m)) (s : ℝ) (hs : cs.length ≤ s) (x : Bank m) :
    scan cs s x = write x cs := by
  induction cs generalizing s x with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at hs
    have h : 1 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) cs.length]
    rw [scan,ih _ (by linarith),phase,min_eq_left (le_trans h (le_max_right _ _)),mul_one]
    rfl

theorem scanTotal (cs : List (Cmd m)) (s : ℝ) (x : Bank m) :
    ∑ i, scan cs s x i = ∑ i, x i := by
  induction cs generalizing s x with
  | nil => rfl
  | cons c cs ih => rw [scan,ih,total]

theorem distinct (cs : List (Cmd m)) (s : ℝ) (p : Wiring m) (b : Values m)
    (hb : Function.Injective b) : Function.Injective (scan cs s (load p b)) := by
  induction cs generalizing s p with
  | nil =>
    intro i j h
    exact p.injective (hb (congrArg Prod.fst h))
  | cons c cs ih =>
    rw [scan]
    by_cases h : s ≤ 1
    · rw [before _ _ (by linarith)]
      exact noCollision c p b hb _
    · rw [phase,min_eq_left (le_trans (le_of_not_ge h) (le_max_right _ _)),mul_one,exchange]
      exact ih _ (step p c)

abbrev State (m : ℕ) := ℝ × Bank m
def move (cs : List (Cmd m)) (t : ℝ) (z : State m) : State m :=
  (z.1+t, scan cs (z.1+t) (back cs z.1 z.2))

theorem identity (cs : List (Cmd m)) (z : State m) : move cs 0 z = z := by
  simp [move,(cancel cs z.1 z.2).2]

theorem group (cs : List (Cmd m)) (t u : ℝ) (z : State m) :
    move cs u (move cs t z) = move cs (t+u) z := by
  simp only [move,(cancel cs _ _).1,add_assoc]

theorem rewind (cs : List (Cmd m)) (t : ℝ) (z : State m) :
    move cs (-t) (move cs t z) = z := by rw [group,add_neg_cancel,identity]

theorem hidden (cs : List (Cmd m)) (t : ℝ) (z : State m) :
    ∑ i, (move cs t z).2 i = ∑ i, z.2 i := by
  dsimp only [move]
  rw [scanTotal,← scanTotal cs z.1 (back cs z.1 z.2),(cancel cs _ _).2]

theorem launch (cs : List (Cmd m)) (s t : ℝ) (hs : s ≤ 0) (x : Bank m) :
    (move cs t (s,x)).2 = scan cs (s+t) x := by
  have h := (cancel cs s x).1
  rw [before cs s hs] at h
  simp only [move,h]

theorem stable (p q : Wiring m) :
    ∃ cs : List (Cmd m), ∀ b s t, s ≤ 0 → (cs.length : ℝ) ≤ s+t →
      (move cs t (s,load p b)).2 = load q b := by
  obtain ⟨cs,h⟩ := reachable p q
  exact ⟨cs,fun b s t hs ht => by rw [launch cs s t hs,after cs _ ht,h]⟩


set_option maxHeartbeats 800000 in
theorem continuousScan (cs : List (Cmd m)) :
    Continuous (fun z : State m => scan cs z.1 z.2) ∧
    Continuous (fun z : State m => back cs z.1 z.2) := by
  induction cs with
  | nil => exact ⟨continuous_snd,continuous_snd⟩
  | cons c cs ih =>
    have f : Continuous (fun z : State m => flow c z.1 z.2) := by
      apply continuous_pi
      intro i
      unfold flow turn
      fun_prop
    have shift : Continuous (fun z : State m => (z.1-1,z.2)) := by fun_prop
    have pos : Continuous (fun z : State m => (phase z.1,z.2)) := by unfold phase; fun_prop
    have neg : Continuous (fun z : State m => -phase z.1) := by unfold phase; fun_prop
    have first : Continuous (fun z : State m => z.1-1) := by fun_prop
    have tail : Continuous (fun z : State m => back cs (z.1-1) z.2) := ih.2.comp shift
    simp only [scan,back]
    have h₁ := ih.1.comp (first.prodMk (f.comp pos))
    have h₂ := f.comp (neg.prodMk tail)
    exact ⟨h₁,h₂⟩

theorem continuousMove (cs : List (Cmd m)) :
    Continuous (fun z : ℝ × State m => move cs z.1 z.2) := by
  have u : Continuous (fun z : ℝ × State m => z.2.1 + z.1) := by fun_prop
  exact u.prodMk ((continuousScan cs).1.comp
    (u.prodMk ((continuousScan cs).2.comp continuous_snd)))

-- The obstruction applies to any continuous reversible evolution on a product.
-- Rewinding by s distinguishes the controller at s from all sufficiently late ones.
theorem excludesReturn {C B : Type} [TopologicalSpace C] [TopologicalSpace B] [T1Space B]
    (F : ℝ → C × B → C × B) (z : C × B)
    (zero : F 0 z = z) (law : ∀ t u, F u (F t z) = F (t+u) z)
    (cont : ∀ u, Continuous (F u)) (b : B) (changed : z.2 ≠ b)
    (T : ℝ) (held : ∀ t, T ≤ t → (F t z).2 = b) (s : ℝ) (hs : T ≤ s) :
    ∃ U : Set C, IsOpen U ∧ (F s z).1 ∈ U ∧
      ∀ t, T ≤ t → T ≤ t-s → (F t z).1 ∉ U := by
  refine ⟨{c | (F (-s) (c,b)).2 ≠ b},?_,?_,?_⟩
  · have h : Continuous (fun c : C => (F (-s) (c,b)).2) := by fun_prop
    exact (isClosed_singleton (x := b)).isOpen_compl.preimage h
  · change (F (-s) ((F s z).1,b)).2 ≠ b
    rw [← held s hs,Prod.mk.eta,law,add_neg_cancel,zero,held s hs]
    exact changed
  · intro t ht hts h
    change (F (-s) ((F t z).1,b)).2 ≠ b at h
    have e : ((F t z).1,b) = F t z := by rw [← held t ht]
    rw [e,law,← sub_eq_add_neg,held _ hts] at h
    exact h rfl

end DeepThought.MomentControl
