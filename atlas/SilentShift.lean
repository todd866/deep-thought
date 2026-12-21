import Mathlib
namespace DeepThought.SilentShift
open Real
open scoped ContDiff
noncomputable section
abbrev Plane := ℝ × ℝ
abbrev Tape := ℤ → Bool

def digit (b : Bool) : ℝ := if b then 3/4 else 0
def term (s : ℕ → Bool) (n : ℕ) := (1/4:ℝ)^n * digit (s n)
def pack (s : ℕ → Bool) := ∑' n, term s n

theorem bounded (s : ℕ → Bool) :
    Summable (term s) ∧ 0 ≤ pack s ∧ pack s ≤ 1 := by
  have g := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num : (1:ℝ)/4 < 1)).mul_right (3/4:ℝ)
  have a (n) : 0 ≤ term s n := by unfold term digit; split <;> positivity
  have b (n : ℕ) : term s n ≤ (1/4:ℝ)^n * (3/4) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity : (0:ℝ) ≤ (1/4:ℝ)^n)
    unfold digit
    split <;> norm_num
  have h := Summable.of_nonneg_of_le a b g
  refine ⟨h,tsum_nonneg a,(h.tsum_le_tsum b g).trans ?_⟩
  rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem head (s : ℕ → Bool) : pack s = digit (s 0) + pack (fun n => s (n+1))/4 := by
  unfold pack
  rw [(bounded s).1.tsum_eq_zero_add]
  simp only [term,pow_zero,one_mul,pow_succ]
  rw [← tsum_div_const]
  congr 1
  apply tsum_congr
  intro n
  ring

def gate (x : ℝ) := smoothTransition (2*x-1/2)
def push (x y : ℝ) := y/4 + (3/4)*gate x
def pop (x y : ℝ) := 4*x - 3*gate y
def forward (p : Plane) : Plane := (pop p.1 (push p.1 p.2),push p.1 p.2)
def back (p : Plane) : Plane := (push p.2 p.1,pop p.2 (push p.2 p.1))

def swap (p : Plane) : Plane := (p.2,p.1)
theorem timeReversal (p : Plane) : swap (forward (swap p)) = back p := rfl

theorem reverse (p : Plane) : back (forward p) = p ∧ forward (back p) = p := by
  have a (x y : ℝ) : push y (pop x y) = x := by unfold push pop; ring
  have b (x y : ℝ) : pop (push x y) x = y := by unfold push pop; ring
  simp [forward,back,a,b]

theorem smooth : ContDiff ℝ ∞ forward ∧ ContDiff ℝ ∞ back := by
  have h : ContDiff ℝ ∞ gate :=
    (smoothTransition.contDiff (n := ⊤)).comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => 2*x-1/2))
  unfold forward back push pop
  constructor <;> fun_prop

theorem readDigit (s : ℕ → Bool) : gate (pack s) = if s 0 then 1 else 0 := by
  obtain ⟨_,a,b⟩ := bounded (fun n => s (n+1))
  rw [gate,head]
  cases e : s 0
  · apply smoothTransition.zero_of_nonpos
    norm_num [digit]
    linarith
  · apply smoothTransition.one_of_one_le
    norm_num [digit]
    linarith

def state (s : Tape) (k : ℤ) : Plane :=
  (pack (fun j => s (k+j)),pack (fun j => s (k-1-j)))

theorem box (s : Tape) (k : ℤ) :
    (0 ≤ (state s k).1 ∧ (state s k).1 ≤ 1) ∧ (0 ≤ (state s k).2 ∧ (state s k).2 ≤ 1) :=
  ⟨(bounded _).2,(bounded _).2⟩

theorem shift (s : Tape) (k : ℤ) : forward (state s k) = state s (k+1) := by
  have a : (state s k).1 = digit (s k) + (state s (k+1)).1 / 4 := by
    simpa [state,add_assoc,add_comm,add_left_comm] using head (fun j => s (k+j))
  have b : (state s (k+1)).2 = digit (s k) + (state s k).2 / 4 := by
    simpa [state,sub_sub,add_comm] using head (fun j => s (k+1-1-j))
  have c : gate (state s k).1 = if s k then 1 else 0 := by simp [state,readDigit]
  have d : gate (state s (k+1)).2 = if s k then 1 else 0 := by simp [state,readDigit]
  have eq : push (state s k).1 (state s k).2 = (state s (k+1)).2 := by
    rw [push,c,b]
    cases s k <;> norm_num [digit]; ring
  apply Prod.ext
  · change pop _ (push _ _) = _
    rw [eq,pop,d,a]
    cases s k <;> norm_num [digit] <;> ring
  · exact eq

theorem retreat (s : Tape) (k : ℤ) : back (state s k) = state s (k-1) := by
  have a := shift s (k-1)
  rw [sub_add_cancel] at a
  exact (congrArg back a).symm.trans (reverse _).1

theorem orbit (s : Tape) (k : ℤ) (n : ℕ) : forward^[n] (state s k) = state s (k+n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',ih,shift]; simp [add_assoc]

def coarse (p : Plane) := decide (p.1 < 0)
def fine (p : Plane) := decide (1/2 < p.1)

theorem visible (s : Tape) (k : ℤ) : coarse (state s k) = false ∧ fine (state s k) = s k := by
  refine ⟨decide_eq_false (not_lt.mpr (box s k).1.1),?_⟩
  have a := (bounded (fun j : ℕ => s (k+(j+1:ℕ)))).2
  unfold fine state
  simp only [head (fun j : ℕ => s (k+j)),Nat.cast_zero,add_zero]
  simp only [Nat.cast_add,Nat.cast_one] at a
  cases h : s k <;> norm_num [digit] <;> linarith

def weave (v h : Tape) : Tape := fun k => if k%2 = 0 then v (k/2) else h (k/2)
def frame (v h : Tape) (k : ℤ) := state (weave v h) (2*k)
def tick (p : Plane) := forward (forward p)
def other (p : Plane) := fine (forward p)

theorem channels (v h : Tape) (k : ℤ) :
    fine (frame v h k) = v k ∧ other (frame v h k) = h k := by
  unfold frame other
  rw [shift,(visible _ _).2,(visible _ _).2]
  simp only [weave]
  rw [ite_eq_left (by omega : 2*k%2 = 0),ite_eq_right (by omega : ¬ (2*k+1)%2 = 0),
    show 2*k/2=k by omega,show (2*k+1)/2=k by omega]
  exact ⟨rfl,rfl⟩

theorem nextFrame (v h : Tape) (k : ℤ) : tick (frame v h k) = frame v h (k+1) := by
  rw [tick,frame,shift,shift,frame,show 2*k+1+1=2*(k+1) by ring]

theorem histories (v h : Tape) (n : ℕ) :
    fine (tick^[n] (frame v h 0)) = v n ∧ other (tick^[n] (frame v h 0)) = h n := by
  have e : tick^[n] (frame v h 0) = frame v h n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply',ih,nextFrame]; simp
  rw [e]
  exact channels _ _ _

theorem faithful : Function.Injective (fun p : Tape × Tape => frame p.1 p.2 0) := by
  rintro ⟨v,h⟩ ⟨u,g⟩ e
  change state (weave v h) (2*0) = state (weave u g) (2*0) at e
  have a (k : ℤ) : state (weave v h) k = state (weave u g) k := by
    induction k using Int.induction_on with
    | zero => simpa using e
    | succ n ih => rw [← shift,← shift,ih]
    | pred n ih => rw [← retreat,← retreat,ih]
  have b (k : ℤ) : frame v h k = frame u g k := a _
  apply Prod.ext <;> funext k
  · exact (channels v h k).1.symm.trans ((congrArg fine (b k)).trans (channels u g k).1)
  · exact (channels v h k).2.symm.trans ((congrArg other (b k)).trans (channels u g k).2)

theorem smoothTick : ContDiff ℝ ∞ tick ∧ ContDiff ℝ ∞ (back ∘ back) ∧
    Function.LeftInverse (back ∘ back) tick ∧ Function.RightInverse (back ∘ back) tick := by
  refine ⟨smooth.1.comp smooth.1,smooth.2.comp smooth.2,?_,?_⟩
  · intro p
    simp only [Function.comp_apply,tick,(reverse _).1]
  · intro p
    simp only [Function.comp_apply,tick,(reverse _).2]

theorem noise (s : Tape) (k : ℤ) (ε : ℝ) (small : |ε| < 1/4) :
    decide (1/2 < (state s k).1 + ε) = s k := by
  have a := (bounded (fun j : ℕ => s (k+(j+1:ℕ)))).2
  simp only [Nat.cast_add,Nat.cast_one] at a
  rw [abs_lt] at small
  unfold state
  simp only [head (fun j : ℕ => s (k+j)),Nat.cast_zero,add_zero]
  cases h : s k <;> norm_num [digit] <;> linarith
end
end DeepThought.SilentShift
