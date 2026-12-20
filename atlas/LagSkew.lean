import LagTracking

namespace DeepThought.LagSkew
open DeepThought.LagGrid DeepThought.LagSpectrum DeepThought.LagTracking
noncomputable section

-- The movement budget is the total displacement under a chosen matching.
inductive Moves : List ℝ → List ℝ → ℝ → Prop where
  | nil : Moves [] [] 0
  | cons {u v : List ℝ} {D : ℝ} (x y : ℝ) :
      Moves u v D → Moves (x::u) (y::v) (|x-y|+D)

theorem displacement {u v : List ℝ} {D : ℝ} (h : Moves u v D) (t : ℝ) :
    |score t u - score t v| ≤ D := by
  induction h with
  | nil => simp [score]
  | @cons u v D x y h ih =>
    have e : |max (x-t) 0 - max (y-t) 0| ≤ |x-y| := by
      rw [abs_le]
      constructor
      · have q : max (y-t) 0 ≤ max (x-t) 0 + |x-y| :=
          max_le (by linarith [le_max_left (x-t) 0,neg_le_abs (x-y)])
            (by linarith [le_max_right (x-t) 0,abs_nonneg (x-y)])
        linarith
      · have q : max (x-t) 0 ≤ max (y-t) 0 + |x-y| :=
          max_le (by linarith [le_max_left (y-t) 0,le_abs_self (x-y)])
            (by linarith [le_max_right (y-t) 0,abs_nonneg (x-y)])
        linarith
    rw [show score t (x::u) = max (x-t) 0 + score t u by simp [score],
        show score t (y::v) = max (y-t) 0 + score t v by simp [score]]
    obtain ⟨l,r⟩ := abs_le.mp ih
    obtain ⟨i,j⟩ := abs_le.mp e
    rw [abs_le]
    constructor <;> linarith

theorem pairError {u v : List ℝ} {D ε a b y z : ℝ} (h : Moves u v D)
    (ha : |y-score a u| ≤ ε) (hb : |z-score b v| ≤ ε) :
    |(y-z) - (score a u-score b u)| ≤ 2*ε+D := by
  obtain ⟨l,r⟩ := abs_le.mp (displacement h b)
  obtain ⟨al,ar⟩ := abs_le.mp ha
  obtain ⟨bl,br⟩ := abs_le.mp hb
  rw [abs_le]
  constructor <;> linarith

-- Split the drop error between two virtual readings on the reference state.
theorem reliable {k : ℕ} (f : Frame k) (a b δ y z : ℝ)
    (hd : |(y-z) - (score a (f.p ++ f.x::f.s) - score b (f.p ++ f.x::f.s))| ≤ δ)
    (hw : 2*δ < b-a) :
    ((k+1/2 : ℝ)*(b-a) ≤ y-z → a < f.x) ∧
    (y-z < (k+1/2 : ℝ)*(b-a) → f.x < b) := by
  let S := fun t => score t (f.p ++ f.x::f.s)
  let e := (y-z)-(S a-S b)
  have h : |e| ≤ δ := hd
  have hab : a ≠ b := by linarith [(abs_nonneg _).trans h]
  let o := fun t => S t + if t = a then e/2 else -e/2
  have ha : o a = S a + e/2 := by simp [o]
  have hb : o b = S b + -e/2 := by simp [o,Ne.symm hab]
  have eq : o a-o b = y-z := by rw [ha,hb]; unfold e; ring
  obtain ⟨l,r⟩ := abs_le.mp h
  have q := bracket f.p f.s f.x a b (δ/2) o f.above f.below
    (by change |o a-S a| ≤ _; rw [ha,abs_le]; constructor <;> linarith)
    (by change |o b-S b| ≤ _; rw [hb,abs_le]; constructor <;> linarith)
    (by linarith)
  unfold high at q
  rw [f.rank,eq] at q
  exact ⟨q.1,fun h' => q.2 (not_le.mpr h')⟩

theorem skew {k : ℕ} (f : Frame k) (v : List ℝ) (a b y z ε D : ℝ)
    (hm : Moves (f.p ++ f.x::f.s) v D)
    (ha : |y-score a (f.p ++ f.x::f.s)| ≤ ε) (hb : |z-score b v| ≤ ε)
    (hw : 4*ε+2*D < b-a) :
    ((k+1/2 : ℝ)*(b-a) ≤ y-z → a < f.x) ∧
    (y-z < (k+1/2 : ℝ)*(b-a) → f.x < b) :=
  reliable f a b (2*ε+D) y z (pairError hm ha hb) (by linarith)

lemma shiftFirst (a b c z : ℝ) :
    Moves [a,c,z] [b,c,z] |a-b| := by
  simpa using Moves.cons a b (Moves.cons c c (Moves.cons z z Moves.nil))

def consistent (a b ε D m y z : ℝ) :=
  ∃ r s : ℝ, m ≤ r ∧ m ≤ s ∧ 0 ≤ m ∧ Moves [r,m,0] [s,m,0] D ∧
    |y-score a [r,m,0]| ≤ ε ∧ |z-score b [s,m,0]| ≤ ε

theorem boundary (a b ε D : ℝ) (ha : 0 ≤ a) (he : 0 ≤ ε) (hd : 0 ≤ D)
    (hw : b-a = 4*ε+2*D) :
    ∃ y z : ℝ, consistent a b ε D a y z ∧ consistent a b ε D b y z := by
  refine ⟨2*(b-a)-ε,ε+D,?_,?_⟩
  · refine ⟨b+2*ε+2*D,b+2*ε+D,by linarith,by linarith,ha,?_,?_,?_⟩
    · have h := shiftFirst (b+2*ε+2*D) (b+2*ε+D) a 0
      rwa [show b+2*ε+2*D-(b+2*ε+D) = D by ring,abs_of_nonneg hd] at h
    · simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        max_eq_left (by linarith : 0 ≤ b+2*ε+2*D-a),sub_self,max_self,
        max_eq_right (by linarith : 0-a ≤ 0)]
      rw [abs_le]; constructor <;> linarith
    · simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        max_eq_left (by linarith : 0 ≤ b+2*ε+D-b),max_eq_right (by linarith : a-b ≤ 0),
        max_eq_right (by linarith : 0-b ≤ 0)]
      rw [abs_le]; constructor <;> linarith
  · refine ⟨b,b+D,le_rfl,by linarith,by linarith,?_,?_,?_⟩
    · have h := shiftFirst b (b+D) b 0
      rwa [show b-(b+D) = -D by ring,abs_neg,abs_of_nonneg hd] at h
    · simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        max_eq_left (by linarith : 0 ≤ b-a),max_eq_right (by linarith : 0-a ≤ 0)]
      rw [abs_le]; constructor <;> linarith
    · simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        max_eq_left (by linarith : 0 ≤ b+D-b),sub_self,max_self,
        max_eq_right (by linarith : 0-b ≤ 0)]
      rw [abs_le]; constructor <;> linarith

-- Read a, b, a. Only the score at a needs a bound on its second difference.
theorem sandwich {k : ℕ} (f : Frame k) (a b l m r y z y' ε C : ℝ)
    (mid : m = score a (f.p ++ f.x::f.s))
    (curve : |l-2*m+r| ≤ C)
    (first : |y-l| ≤ ε) (last : |y'-r| ≤ ε)
    (middle : |z-score b (f.p ++ f.x::f.s)| ≤ ε)
    (width : 4*ε+C < b-a) :
    ((k+1/2 : ℝ)*(b-a) ≤ (y+y')/2-z → a < f.x) ∧
    ((y+y')/2-z < (k+1/2 : ℝ)*(b-a) → f.x < b) := by
  apply reliable f a b (2*ε+C/2) _ _ _ (by linarith)
  obtain ⟨h1,h2⟩ := abs_le.mp curve
  obtain ⟨h3,h4⟩ := abs_le.mp first
  obtain ⟨h5,h6⟩ := abs_le.mp last
  obtain ⟨h7,h8⟩ := abs_le.mp middle
  rw [abs_le]
  constructor <;> linarith

def returnTrip (a b ε C m y z : ℝ) :=
  ∃ r s : ℝ, m ≤ r ∧ m ≤ s ∧ 0 ≤ m ∧
    |score a [r,m,0] - 2*score a [s,m,0] + score a [r,m,0]| ≤ C ∧
    |y-score a [r,m,0]| ≤ ε ∧ |z-score b [s,m,0]| ≤ ε

lemma mirror {a b ε D m y z : ℝ} (h : consistent a b ε D m y z) :
    returnTrip a b ε (2*D) m y z := by
  obtain ⟨r,s,h1,h2,h3,hm,hy,hz⟩ := h
  refine ⟨r,s,h1,h2,h3,?_,hy,hz⟩
  obtain ⟨l,u⟩ := abs_le.mp (displacement hm a)
  rw [abs_le]
  constructor <;> linarith

theorem sandwichBoundary (a b ε C : ℝ) (ha : 0 ≤ a) (he : 0 ≤ ε) (hc : 0 ≤ C)
    (hw : b-a = 4*ε+C) :
    ∃ y z : ℝ, returnTrip a b ε C a y z ∧ returnTrip a b ε C b y z := by
  obtain ⟨y,z,l,h⟩ := boundary a b ε (C/2) ha he (by linarith) (by linarith)
  refine ⟨y,z,?_,?_⟩
  · simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using mirror l
  · simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using mirror h

end
end DeepThought.LagSkew
