import PhaseThree

namespace DeepThought.PhaseSequence
open DeepThought.PhasePacking (sign)
open DeepThought.PhaseThree (Word row rowRange)
noncomputable section

abbrev Four := Bool × Bool
def crowd (a b c : ℝ) := ∃ y : ℝ, ∃ f : Four → Word, Function.Injective f ∧
  ∀ i, |row a b c (f i)-y| ≤ 3/7

variable {a b c : ℝ}

theorem sortedCrowd (hc : 0 ≤ c) (hbc : c ≤ b) (hab : b ≤ a) (h : a+b+c ≤ 1) :
    crowd a b c := by
  by_cases p : b+c ≤ 3/7
  · refine ⟨a,fun i => (true,i),?_,?_⟩
    · intro i j e; exact congrArg Prod.snd e
    · rintro ⟨x,y⟩
      cases x <;> cases y <;> simp [row,sign,abs_le] <;> constructor <;> linarith
  by_cases q : 2/7 ≤ b
  · refine ⟨0,fun i => (i.1,!i.1,i.2),?_,?_⟩
    · intro i j e
      exact Prod.ext (congrArg (fun w : Word => w.1) e) (congrArg (fun w : Word => w.2.2) e)
    · rintro ⟨x,y⟩
      cases x <;> cases y <;> simp [row,sign,abs_le] <;> constructor <;> linarith
  · let f : Four → Word := fun i => (i.1 || i.2, !i.1, !i.2)
    refine ⟨a+b-c-3/7,f,?_,?_⟩
    · have t : ∀ i j, f i = f j → i = j := by unfold f; decide
      exact fun {_ _} => t _ _
    · rintro ⟨x,y⟩
      cases x <;> cases y <;> simp [f,row,sign,abs_le] <;> constructor! <;> linarith

theorem swap (h : crowd a b c) : crowd b a c := by
  obtain ⟨y,f,hf,e⟩ := h
  refine ⟨y,fun i => ((f i).2.1,(f i).1,(f i).2.2),?_,?_⟩
  · intro i j t
    simp only [Prod.mk.injEq] at t
    exact hf (Prod.ext t.2.1 (Prod.ext t.1 t.2.2))
  · intro i
    simp only [row,add_comm (b*_)]
    exact e i

theorem cycle (h : crowd a b c) : crowd b c a := by
  obtain ⟨y,f,hf,e⟩ := h
  refine ⟨y,fun i => ((f i).2.1,(f i).2.2,(f i).1),?_,?_⟩
  · intro i j t
    simp only [Prod.mk.injEq] at t
    exact hf (Prod.ext t.2.2 (Prod.ext t.1 t.2.1))
  · intro i
    simp only [row]
    rw [add_comm _ (a*_),← add_assoc]
    exact e i

theorem positiveCrowd (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a+b+c ≤ 1) :
    crowd a b c := by
  rcases le_total b a with ba|ab
  · rcases le_total c b with cb|bc
    · exact sortedCrowd hc cb ba h
    rcases le_total c a with ca|ac
    · exact cycle (swap (sortedCrowd hb bc ca (by linarith)))
    · exact cycle (sortedCrowd hb ba ac (by linarith))
  · rcases le_total c a with ca|ac
    · exact swap (sortedCrowd hc ca ab (by linarith))
    rcases le_total c b with cb|bc
    · exact cycle (cycle (sortedCrowd ha ac cb (by linarith)))
    · exact swap (cycle (sortedCrowd ha ab bc (by linarith)))

def flip (x : ℝ) (s : Bool) := if 0 ≤ x then s else !s

theorem orient (x : ℝ) (s : Bool) : x * sign (flip x s) = |x| * sign s := by
  by_cases h : 0 ≤ x
  · simp [flip,h,abs_of_nonneg h]
  · cases s <;> simp [flip,sign,h,abs_of_neg (lt_of_not_ge h)]

theorem four (h : |a|+|b|+|c| ≤ 1) : crowd a b c := by
  obtain ⟨y,f,hf,e⟩ := positiveCrowd (abs_nonneg a) (abs_nonneg b) (abs_nonneg c) h
  have inj (x : ℝ) : Function.Injective (flip x) := by
    intro s t
    unfold flip
    split <;> simp
  refine ⟨y,fun i => (flip a (f i).1,flip b (f i).2.1,flip c (f i).2.2),?_,?_⟩
  · intro i j t
    simp only [Prod.mk.injEq] at t
    exact hf (Prod.ext (inj _ t.1) (Prod.ext (inj _ t.2.1) (inj _ t.2.2)))
  · intro i
    simp only [row,orient]
    exact e i

def safe (F : Word → ℝ) (G : ℝ → Word → ℝ) (r : ℝ) :=
  ∀ u v y z, |F u-y| ≤ r → |F v-y| ≤ r →
    |G y u-z| ≤ r → |G y v-z| ≤ r → u = v

theorem limit (a b c : ℝ) (G : ℝ → Word → ℝ)
    (h : ∀ u, |row a b c u| ≤ 1) (g : ∀ y u, |G y u| ≤ 1) :
    ¬safe (row a b c) G (3/7) := by
  intro ok
  obtain ⟨y,f,hf,e⟩ := four (rowRange.mp h)
  choose k hk using fun i => DeepThought.PhasePacking.quantise 3 (by decide)
    (G y (f i)) (g y (f i))
  have p (i : Four) : |G y (f i) - DeepThought.PhasePacking.centre 3 (k i)| ≤ 3/7 :=
    (hk i).trans (by norm_num)
  have inj : Function.Injective k := by
    intro i j eq
    exact hf (ok _ _ _ _ (e i) (e j) (p i) (by rw [eq]; exact p j))
  have n := Fintype.card_le_of_injective k inj
  norm_num [Four] at n

def start := row (4/7) (2/7) (1/7)
def finish (y : ℝ) := if |y| < 2/7 then row 0 (1/2) (1/2) else row 0 (1/2) (-1/2)

theorem budget : (∀ u, |start u| ≤ 1) ∧ (∀ y u, |finish y u| ≤ 1) := by
  constructor
  · apply rowRange.mpr; norm_num
  · intro y
    unfold finish
    split <;> apply rowRange.mpr <;> norm_num

def s (b : Bool) : ℤ := if b then 1 else -1
def rank (u : Word) := 4*s u.1 + 2*s u.2.1 + s u.2.2
def follow (inner : Bool) (u : Word) :=
  s u.2.1 + if inner then s u.2.2 else -s u.2.2

theorem table (u v : Word) (b : Bool) (d : |rank u-rank v| < 6)
    (h : if b then |rank u| < 5 ∧ |rank v| < 5
         else (rank u < 1 ∧ rank v < 1) ∨ (-1 < rank u ∧ -1 < rank v))
    (e : |follow b u-follow b v| < 2) : u = v := by
  have t : ∀ (x y : Word) (p : Bool), |rank x-rank y| < 6 →
      (if p then |rank x| < 5 ∧ |rank y| < 5
       else (rank x < 1 ∧ rank y < 1) ∨ (-1 < rank x ∧ -1 < rank y)) →
      |follow p x-follow p y| < 2 → x = y := by decide
  exact t u v b d h e

theorem initial (u : Word) : (rank u:ℝ) = 7*start u := by
  rcases u with ⟨x,y,z⟩
  cases x <;> cases y <;> cases z <;> norm_num [rank,start,row,sign,s]

theorem second (y : ℝ) (u : Word) :
    (follow (decide (|y| < 2/7)) u : ℝ) = 2*finish y u := by
  rcases u with ⟨a,b,c⟩
  by_cases h : |y| < 2/7 <;> cases b <;> cases c <;> norm_num [finish,follow,row,sign,s,h]

theorem achieve (r : ℝ) (hr : r < 3/7) : safe start finish r := by
  intro u v y z a b c d
  rw [abs_le] at a b c d
  apply table u v (decide (|y| < 2/7))
  · have e : |(rank u:ℝ)-rank v| < 6 := by
      rw [initial,initial,abs_lt]; constructor <;> linarith
    exact_mod_cast e
  · by_cases h : |y| < 2/7
    · simp only [h,decide_true,ite_true]
      rw [abs_lt] at h
      have e : |(rank u:ℝ)| < 5 ∧ |(rank v:ℝ)| < 5 := by
        rw [initial,initial,abs_lt,abs_lt]
        constructor <;> constructor <;> linarith
      exact_mod_cast e
    · simp only [h,decide_false]
      have e : ((rank u:ℝ) < 1 ∧ (rank v:ℝ) < 1) ∨ (-1 < (rank u:ℝ) ∧ -1 < (rank v:ℝ)) := by
        rw [initial,initial]
        rcases le_abs.mp (le_of_not_gt h) with l|l
        · right; constructor <;> linarith
        · left; constructor <;> linarith
      exact_mod_cast e
  · have e : |(follow (decide (|y| < 2/7)) u:ℝ)-follow (decide (|y| < 2/7)) v| < 2 := by
      rw [second,second,abs_lt]; constructor <;> linarith
    exact_mod_cast e

end
end DeepThought.PhaseSequence
