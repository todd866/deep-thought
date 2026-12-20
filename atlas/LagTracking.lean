import LagFeedback

namespace DeepThought.LagTracking
open DeepThought.LagGrid DeepThought.LagSpectrum
noncomputable section

structure Frame (k : ℕ) where
  x : ℝ
  p : List ℝ
  s : List ℝ
  rank : p.length = k
  above : ∀ y ∈ p, x ≤ y
  below : ∀ y ∈ s, y ≤ x

def clamp (L w c : ℝ) := max (w/2) (min (L-w/2) c)

def update (k : ℕ) (L w c r : ℝ) (obs : ℝ → ℝ) :=
  if (k+1/2 : ℝ)*w ≤ obs (c-w/2) - obs (c+w/2) then
    clamp L w (c+r/2)
  else clamp L w (c-r/2)

lemma clip (L w x c r : ℝ) (hx : 0 ≤ x) (hy : x ≤ L)
    (hr : w/2 ≤ r) (h : |x-c| ≤ r) : |x-clamp L w c| ≤ r := by
  obtain ⟨a,b⟩ := abs_le.mp h
  unfold clamp
  rw [abs_le]
  constructor
  · have e : max (w/2) (min (L-w/2) c) ≤ x+r :=
      max_le (by linarith) (min_le_of_right_le (by linarith))
    linarith
  · have e : x-r ≤ max (w/2) (min (L-w/2) c) :=
      le_max_of_le_right (le_min (by linarith) (by linarith))
    linarith

def valid {k : ℕ} (L ε : ℝ) (f : Frame k) (obs : ℝ → ℝ) :=
  0 ≤ f.x ∧ f.x ≤ L ∧ ∀ t : ℝ, 0 ≤ t → t ≤ L →
    |obs t - score t (f.p ++ f.x::f.s)| ≤ ε

theorem oneStep {k : ℕ} (L w ε c r : ℝ) (f : Frame k) (obs : ℝ → ℝ)
    (he : 0 ≤ ε) (hw : 4*ε < w) (hr : 0 ≤ r)
    (hc : w/2 ≤ c ∧ c ≤ L-w/2) (hf : valid L ε f obs)
    (h : |f.x-c| ≤ w/2+r) :
    |f.x-update k L w c r obs| ≤ w/2+r/2 := by
  obtain ⟨hx,hy,noise⟩ := hf
  obtain ⟨lc,uc⟩ := hc
  have q := bracket f.p f.s f.x (c-w/2) (c+w/2) ε obs f.above f.below
    (noise _ (by linarith) (by linarith)) (noise _ (by linarith) (by linarith)) (by linarith)
  unfold high at q
  rw [f.rank,show c+w/2-(c-w/2) = w by ring] at q
  obtain ⟨a,b⟩ := abs_le.mp h
  unfold update
  split
  · rename_i m
    apply clip _ _ _ _ _ hx hy (by linarith)
    rw [abs_le]
    constructor <;> linarith [q.1 m]
  · rename_i m
    apply clip _ _ _ _ _ hx hy (by linarith)
    rw [abs_le]
    constructor <;> linarith [q.2 m]

def excess (L w : ℝ) (drift : ℕ → ℝ) : ℕ → ℝ
  | 0 => (L-w)/2
  | i+1 => excess L w drift i / 2 + drift i

def centerAt (k : ℕ) (L w : ℝ) (drift : ℕ → ℝ) (obs : ℕ → ℝ → ℝ) : ℕ → ℝ
  | 0 => L/2
  | i+1 => update k L w (centerAt k L w drift obs i) (excess L w drift i) (obs i)

lemma safe (k : ℕ) (L w : ℝ) (d : ℕ → ℝ) (o : ℕ → ℝ → ℝ) (i : ℕ) (hl : w ≤ L) :
    w/2 ≤ centerAt k L w d o i ∧ centerAt k L w d o i ≤ L-w/2 := by
  cases i with
  | zero => rw [centerAt]; constructor <;> linarith
  | succ i =>
    rw [centerAt]
    unfold update clamp
    split <;> exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem tracking {k : ℕ} (L w ε : ℝ) (d : ℕ → ℝ) (o : ℕ → ℝ → ℝ) (f : ℕ → Frame k)
    (he : 0 ≤ ε) (hw : 4*ε < w) (hl : w ≤ L) (n : ℕ)
    (hf : ∀ i ≤ n, valid L ε (f i) (o i))
    (hd : ∀ i < n, |(f (i+1)).x-(f i).x| ≤ d i) :
    |(f n).x-centerAt k L w d o (n+1)| ≤ w/2+excess L w d n/2 := by
  have aux (i : ℕ) (hi : i ≤ n) :
      0 ≤ excess L w d i ∧ |(f i).x-centerAt k L w d o i| ≤ w/2+excess L w d i := by
    induction i with
    | zero =>
      obtain ⟨a,b,_⟩ := hf 0 hi
      rw [excess,centerAt,abs_le]
      exact ⟨by linarith,by linarith,by linarith⟩
    | succ i ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      have e := oneStep L w ε _ _ (f i) (o i) he hw a (safe k L w d o i hl)
        (hf i (by omega)) b
      have g := hd i hi
      rw [excess,centerAt]
      constructor
      · linarith [(abs_nonneg _).trans g]
      · exact (abs_sub_le _ (f i).x _).trans (by linarith)
  rw [centerAt]
  exact oneStep L w ε _ _ (f n) (o n) he hw (aux n le_rfl).1 (safe k L w d o n hl)
    (hf n le_rfl) (aux n le_rfl).2

theorem fiveRounds (d : ℕ → ℝ) (o : ℕ → ℝ → ℝ) (f : ℕ → Frame 9)
    (hf : ∀ i ≤ 4, valid 96 (1/5) (f i) (o i))
    (hd : ∀ i < 4, |(f (i+1)).x-(f i).x| ≤ d i) :
    |(f 4).x-centerAt 9 96 1 d o 5| ≤
      127/64 + d 0/16 + d 1/8 + d 2/4 + d 3/2 := by
  have e := tracking 96 1 (1/5) d o f (by norm_num) (by norm_num) (by norm_num) 4 hf hd
  norm_num [excess] at e
  linarith

-- One isolated reading per state, with arbitrary changes to all non-median entries.
def lowWorld (n : ℕ) (L t : ℝ) :=
  List.replicate n (L - min t L/n) ++ List.replicate (n+1) (0 : ℝ)
def highWorld (n : ℕ) (L : ℝ) :=
  List.replicate (n+1) (n*L/(n+1)) ++ List.replicate n (0 : ℝ)

theorem asynchronous (n : ℕ) (hn : 0 < n) (L t : ℝ) (hl : 0 ≤ L) (ht : 0 ≤ t) :
    0 ≤ L - min t L/n ∧ L - min t L/n ≤ L ∧
    0 ≤ n*L/(n+1) ∧ n*L/(n+1) ≤ L ∧
    score t (lowWorld n L t) = score t (highWorld n L) := by
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have le : min t L / (n:ℝ) ≤ L := by
    apply (div_le_iff₀ pn).mpr
    exact (min_le_right _ _).trans (le_mul_of_one_le_right hl h1)
  have nn := div_nonneg (le_min ht hl) pn.le
  have small : n*L/(n+1) ≤ L := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < n+1)).mpr
    linarith
  refine ⟨by linarith,by linarith,by positivity,small,?_⟩
  simp only [score,lowWorld,highWorld,List.map_append,List.sum_append,
    List.map_replicate,List.sum_replicate,nsmul_eq_mul,Nat.cast_succ,
    max_eq_right (by linarith : 0-t ≤ 0),mul_zero,add_zero]
  by_cases h : t ≤ L
  · rw [min_eq_left h, mul_max_of_nonneg _ _ pn.le,
      mul_max_of_nonneg _ _ (by positivity : (0:ℝ) ≤ n+1), mul_zero,mul_zero]
    congr 1
    field_simp
    ring
  · rw [max_eq_right (by linarith : L-min t L/n-t ≤ 0),
      max_eq_right (by linarith : n*L/(n+1)-t ≤ 0)]
    simp

lemma sumBounds (p : List ℝ) (a b : ℝ) (h : ∀ y ∈ p, a ≤ y ∧ y ≤ b) (ha : 0 ≤ a) :
    p.length*a ≤ score 0 p ∧ score 0 p ≤ p.length*b := by
  induction p with
  | nil => simp [score]
  | cons x p ih =>
    obtain ⟨l,r⟩ := ih (fun y hy => h y (by simp [hy]))
    obtain ⟨u,v⟩ := h x (by simp)
    rw [show score 0 (x::p) = x + score 0 p by simp [score,max_eq_left (ha.trans u)],
      List.length_cons,Nat.cast_succ]
    constructor <;> linarith

theorem isolatedUpper {n : ℕ} (L : ℝ) (f : Frame n) (hs : f.s.length = n)
    (hx : 0 ≤ f.x) (hp : ∀ y ∈ f.p, y ≤ L) (hn : ∀ y ∈ f.s, 0 ≤ y) :
    |(score 0 (f.p ++ f.x::f.s) - n*L/2)/(n+1) - f.x| ≤ n*L/2/(n+1) := by
  have a := sumBounds f.p f.x L (fun y hy => ⟨f.above y hy,hp y hy⟩) hx
  have b := sumBounds f.s 0 f.x (fun y hy => ⟨hn y hy,f.below y hy⟩) le_rfl
  rw [f.rank] at a
  rw [hs] at b
  rw [show score 0 (f.p ++ f.x::f.s) = score 0 f.p + (f.x + score 0 f.s) by
        simp [score,max_eq_left hx],abs_le]
  have h : (0:ℝ) < n+1 := by positivity
  constructor <;> field_simp <;> linarith

theorem isolatedLower (n : ℕ) (hn : 0 < n) (L : ℝ) (hl : 0 ≤ L)
    (estimate : ({t : ℝ // 0 ≤ t} → ℝ) → ℝ) :
    n*L/2/(n+1) ≤ |estimate (fun t => score t.val (lowWorld n L t.val)) - 0| ∨
    n*L/2/(n+1) ≤ |estimate (fun t => score t.val (highWorld n L)) - n*L/(n+1)| := by
  have eq : (fun t : {t : ℝ // 0 ≤ t} => score t.val (lowWorld n L t.val)) =
      (fun t => score t.val (highWorld n L)) := by
    funext t
    exact (asynchronous n hn L t.val hl t.property).2.2.2.2
  rw [eq,sub_zero,show n*L/2/(n+1) = n*L/(n+1)/2 by ring]
  generalize estimate _ = z
  rcases le_total (n*L/(n+1)/2) z with h|h
  · exact Or.inl (h.trans (le_abs_self _))
  · exact Or.inr (le_trans (by linarith) (neg_le_abs _))

theorem driftingMedian (o : ℕ → ℝ → ℝ) (f : ℕ → Frame 9)
    (hf : ∀ i ≤ 4, valid 96 (1/5) (f i) (o i))
    (hd : ∀ i < 4, |(f (i+1)).x-(f i).x| ≤ 5) :
    |(f 4).x-centerAt 9 96 1 (fun _ => 5) o 5| ≤ 427/64 := by
  have e := fiveRounds (fun _ => 5) o f hf hd
  norm_num at e ⊢
  exact e

end
end DeepThought.LagTracking
