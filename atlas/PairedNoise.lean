import SuffixNoise
noncomputable section
namespace DeepThought.PairedNoise
open ScalarMemory SuffixNoise

/-- False uses opposite polarity, true repeats the same signal. -/
def pol (same : Bool) (x : ℝ) := if same then x else -x

def observe (same : Bool) (x y : ℝ) := (x + pol same y)/2

def radius (same : Bool) (G E : ℝ) := if same then G+E else E

def pairRun (same : Bool) (G E : ℝ) : List Bool → ℝ → ℝ → Prop
  | [], x, y => x = 0 ∧ y = 0
  | b::w, x, y => ∃ u v g a c : ℝ, pairRun same G E w u v ∧
      |g| ≤ G ∧ |a| ≤ E ∧ |c| ≤ E ∧
      x = write b u + g + a ∧ y = pol same (write b (pol same v)) + g + c

theorem project (s : Bool) (G E : ℝ) (w : List Bool) (x y : ℝ)
    (h : pairRun s G E w x y) : reaches (radius s G E) w (observe s x y) := by
  induction w generalizing x y with
  | nil =>
    obtain ⟨rfl,rfl⟩ := h
    change observe s 0 0 = 0
    cases s <;> simp [observe,pol]
  | cons b w ih =>
    obtain ⟨u,v,g,a,c,r,hg,ha,hc,rfl,rfl⟩ := h
    refine ⟨_,ih _ _ r,?_⟩
    rw [abs_le] at hg ha hc ⊢
    cases s <;> simp [observe,pol,write,radius] <;> constructor <;> linarith

theorem splitError (s : Bool) (G E t : ℝ) (hg : 0 ≤ G) (he : 0 ≤ E)
    (h : |t| ≤ radius s G E) :
    ∃ g a c : ℝ, |g| ≤ G ∧ |a| ≤ E ∧ |c| ≤ E ∧ g+a = t ∧ g+c = pol s t := by
  cases s with
  | false =>
    exact ⟨0,t,-t,by simpa using hg,h,by rwa [abs_neg],zero_add _,zero_add _⟩
  | true =>
    change |t| ≤ G+E at h
    rw [abs_le] at h
    by_cases lo : t < -G
    · refine ⟨-G,t+G,t+G,?_⟩
      simp only [pol,↓reduceIte,abs_le]
      grind
    by_cases hi : G < t
    · refine ⟨G,t-G,t-G,?_⟩
      simp only [pol,↓reduceIte,abs_le]
      grind
    exact ⟨t,0,0,abs_le.mpr ⟨le_of_not_gt lo,le_of_not_gt hi⟩,by simpa using he,
      by simpa using he,add_zero _,add_zero _⟩

/-- Scalar collisions can always be realised as collisions of both readings. -/
theorem lift (s : Bool) (G E : ℝ) (hg : 0 ≤ G) (he : 0 ≤ E)
    (w : List Bool) (x : ℝ) (h : reaches (radius s G E) w x) :
    pairRun s G E w x (pol s x) := by
  induction w generalizing x with
  | nil =>
    change x = 0 at h
    subst x
    exact ⟨rfl,by cases s <;> simp [pol]⟩
  | cons b w ih =>
    obtain ⟨u,r,h⟩ := h
    obtain ⟨g,a,c,hg',ha,hc,p,q⟩ := splitError s G E _ hg he h
    refine ⟨u,_,g,a,c,ih u r,hg',ha,hc,by linarith,?_⟩
    cases s <;> simp [pol] at q ⊢ <;> linarith

def Reliable (s : Bool) (G E : ℝ) (k m : ℕ) :=
  ∀ u v : List Bool, ∀ x y, u.length = k+m → v.length = k+m →
    pairRun s G E u x y → pairRun s G E v x y → u.take k = v.take k

theorem equivalent (s : Bool) (G E : ℝ) (hg : 0 ≤ G) (he : 0 ≤ E) (k m : ℕ) :
    Reliable s G E k m ↔ Safe k m (radius s G E) := by
  constructor
  · intro h u v x a b c d
    exact h _ _ _ _ a b (lift s G E hg he _ _ c) (lift s G E hg he _ _ d)
  · intro h u v x y a b c d
    exact h _ _ _ a b (project _ _ _ _ _ _ c) (project _ _ _ _ _ _ d)

theorem depth (s : Bool) (G E : ℝ) (hg : 0 ≤ G) (he : 0 ≤ E) (k : ℕ) :
    (∀ m, Reliable s G E (k+1) m) ↔ radius s G E ≤ 1/3^(k+1+1) := by
  simp only [equivalent s G E hg he]
  apply uniform
  cases s <;> simp [radius] <;> linarith

/-- A single endpoint compatible with every word of the same length. -/
def center : ℕ → ℝ
  | 0 => 0
  | n+1 => center n / 3 + 1/3

theorem masked (G E : ℝ) (hg : 0 ≤ G) (he : 0 ≤ E) (big : 1/3 ≤ G+E)
    (w : List Bool) :
    (∃ y, pairRun false G E w (center w.length) y) ∧
    (∃ x, pairRun false G E w x (-center w.length)) ∧
    pairRun true G E w (center w.length) (center w.length) := by
  induction w with
  | nil =>
    exact ⟨⟨0,rfl,rfl⟩,⟨0,rfl,by simp [center]⟩,rfl,rfl⟩
  | cons b w ih =>
    obtain ⟨⟨v,hv⟩,⟨u,hu⟩,hr⟩ := ih
    let t := center (w.length+1) - write b (center w.length)
    have small : |t| ≤ radius true G E := by
      change |t| ≤ G+E
      rw [abs_le]
      unfold t
      rw [center]
      cases b <;> simp [write] <;> constructor <;> linarith
    obtain ⟨g,a,c,p,q,r,d,_⟩ := splitError true G E t hg he small
    unfold t at d
    rw [List.length_cons]
    refine ⟨⟨_,_,v,g,a,a,hv,p,q,q,by linarith,rfl⟩,
      ⟨_,u,_,-g,-a,-a,hu,by rwa [abs_neg],by rwa [abs_neg],by rwa [abs_neg],rfl,?_⟩,
      ⟨_,_,g,a,a,hr,p,q,q,by linarith,?_⟩⟩
    · simp [pol]; linarith
    · simp [pol]; linarith

theorem exampleDepth :
    (∀ m, Reliable false (1/3) (1/100) 3 m) ∧
    ¬ (∀ m, Reliable false (1/3) (1/100) 4 m) ∧
    ¬ (∀ m, Reliable true (1/3) (1/100) 1 m) := by
  rw [depth false _ _ (by norm_num) (by norm_num) 2,
      depth false _ _ (by norm_num) (by norm_num) 3,
      depth true _ _ (by norm_num) (by norm_num) 0]
  norm_num [radius]

end DeepThought.PairedNoise
