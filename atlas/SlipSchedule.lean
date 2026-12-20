import Mathlib

namespace DeepThought.SlipSchedule
open Filter Topology
noncomputable section

structure State where
  z : ℝ
  x : ℝ
  y : ℝ

inductive Move | left | right | base | parallel

def start : State := ⟨1/3,1/3,1/3⟩
def midpoint (a b : State) : State := ⟨(a.z+b.z)/2,(a.x+b.x)/2,(a.y+b.y)/2⟩
def left (r : ℝ) (a : State) : State :=
  ⟨r*(a.z+a.x),(1-r)*(a.z+a.x),a.y⟩
def right (r : ℝ) (a : State) : State :=
  ⟨r*(a.z+a.y),a.x,(1-r)*(a.z+a.y)⟩
def step (r : ℝ) (a : State) : Move → State
  | .left => left r a
  | .right => right r a
  | .base => ⟨a.z,(a.x+a.y)/2,(a.x+a.y)/2⟩
  | .parallel => midpoint (left r a) (right r a)

def energy (r : ℝ) (a : State) := (1-r)*a.z^2 + r*(a.x^2+a.y^2)
def mass (a : State) := a.z+a.x+a.y
def limitValue (r : ℝ) := r*(1+2*r)/3
def band (r : ℝ) (a : State) :=
  mass a = 1 ∧ 2*(1-r)/3 ≤ a.x ∧ a.x ≤ 1/3 ∧ 2*(1-r)/3 ≤ a.y ∧ a.y ≤ 1/3 ∧
    a.z ≤ limitValue r

variable {r : ℝ}

theorem conserved (r : ℝ) (a : State) (m : Move) : mass (step r a m) = mass a := by
  cases m <;> simp only [step,left,right,midpoint,mass] <;> ring

theorem descent (lo : 1/2 ≤ r) (hi : r < 1) (a : State) (m : Move) :
    energy r (step r a m) ≤ energy r a := by
  have l : energy r (left r a) = energy r a - ((1-r)*a.z - r*a.x)^2 := by
    unfold energy left; simp only; ring
  have q : energy r (right r a) = energy r a - ((1-r)*a.z - r*a.y)^2 := by
    unfold energy right; simp only; ring
  cases m with
  | left => rw [step,l]; exact sub_le_self _ (sq_nonneg _)
  | right => rw [step,q]; exact sub_le_self _ (sq_nonneg _)
  | base =>
    simp only [energy,step]
    nlinarith [mul_nonneg (show 0 ≤ r by linarith) (sq_nonneg (a.x-a.y))]
  | parallel =>
    have e (u v : State) : energy r (midpoint u v) ≤ (energy r u + energy r v)/2 := by
      have p : 0 ≤ r := by linarith
      simp only [energy,midpoint]
      linarith [mul_nonneg (sub_nonneg.mpr hi.le) (sq_nonneg (u.z-v.z)),
        mul_nonneg p (sq_nonneg (u.x-v.x)),mul_nonneg p (sq_nonneg (u.y-v.y))]
    apply le_trans (e _ _)
    rw [l,q]
    nlinarith [sq_nonneg ((1-r)*a.z - r*a.x),sq_nonneg ((1-r)*a.z - r*a.y)]

theorem invariant (lo : 1/2 ≤ r) (hi : r < 1) (a : State) (h : band r a) (m : Move) :
    band r (step r a m) := by
  obtain ⟨s,x,X,y,Y,z⟩ := h
  refine ⟨(conserved r a m).trans s,?_⟩
  have bounds (b : ℝ) (l : 2*(1-r)/3 ≤ b) (u : b ≤ 1/3) :
      2*(1-r)/3 ≤ (1-r)*(1-b) ∧ (1-r)*(1-b) ≤ 1/3 ∧ r*(1-b) ≤ limitValue r := by
    have p : 0 ≤ r := by linarith
    have q : 0 ≤ 1-r := by linarith
    unfold limitValue
    refine ⟨?_,?_,?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left u q]
    · nlinarith [mul_le_mul_of_nonneg_left l q, sq_nonneg (r-1/2)]
    · nlinarith [mul_le_mul_of_nonneg_left l p]
  obtain ⟨i,j,k⟩ := bounds a.x x X
  obtain ⟨d,e,f⟩ := bounds a.y y Y
  unfold mass at s
  have t : a.z+a.x = 1-a.y := by linarith
  have u : a.z+a.y = 1-a.x := by linarith
  cases m <;> simp only [step,left,right,midpoint,t,u] <;> refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem ceiling (lo : 1/2 ≤ r) (hi : r < 1) (ms : List Move) :
    band r (ms.foldl (step r) start) := by
  have init : band r start := by
    simp only [band,start,mass,limitValue]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> nlinarith
  induction ms using List.reverseRecOn with
  | nil => exact init
  | append_singleton xs m ih => simpa using invariant lo hi _ ih m

theorem realizes (r : ℝ) : (right r (left r start)).z = limitValue r := by
  simp only [right,left,start,limitValue]
  ring

theorem anyCross (lo : 1/2 ≤ r) (hi : r < 1) :
    (∃ ms : List Move, 1/2 < (ms.foldl (step r) start).z) ↔ 3 < 2*r*(1+2*r) := by
  constructor
  · rintro ⟨ms,h⟩
    have b := (ceiling lo hi ms).2.2.2.2.2
    unfold limitValue at b
    linarith
  · intro h
    refine ⟨[.left,.right],?_⟩
    change 1/2 < (right r (left r start)).z
    rw [realizes]
    unfold limitValue
    linarith

def synced (r : ℝ) : ℕ → State
  | 0 => start
  | n+1 => step r (synced r n) .parallel

theorem syncMass (r : ℝ) (n : ℕ) : mass (synced r n) = 1 := by
  induction n with
  | zero => norm_num [synced,start,mass]
  | succ n ih => rw [synced,conserved,ih]

theorem recurrence (r : ℝ) (n : ℕ) :
    (synced r (n+1)).z = r*(1+(synced r n).z)/2 := by
  have e := syncMass r n
  unfold mass at e
  rw [synced]
  simp only [step,midpoint,left,right]
  linarith [congrArg (fun t : ℝ => r*t) e]

theorem under (lo : 1/2 ≤ r) (b : r ≤ 2/3) (n : ℕ) : (synced r n).z < 1/2 := by
  induction n with
  | zero => norm_num [synced,start]
  | succ n ih =>
    rw [recurrence]
    nlinarith [mul_lt_mul_of_pos_left ih (show 0 < r by linarith)]

def eqPoint (r : ℝ) := r/(2-r)

theorem formula (hi : r < 1) (n : ℕ) :
    (synced r n).z = eqPoint r+(r/2)^n*(1/3-eqPoint r) := by
  have e : r*(1+eqPoint r)/2 = eqPoint r := by
    unfold eqPoint
    have : 0 < 2-r := by linarith
    field_simp
    ring
  induction n with
  | zero => simp [synced,start]
  | succ n ih => rw [recurrence,ih,pow_succ]; linarith

theorem converges (lo : 1/2 ≤ r) (hi : r < 1) :
    Tendsto (fun n => (synced r n).z) atTop (𝓝 (eqPoint r)) := by
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ r/2 by linarith)
    (show r/2 < 1 by linarith)).mul_const (1/3 - eqPoint r)
  simp_rw [formula hi]
  simpa using lim.const_add (eqPoint r)

theorem syncCross (lo : 1/2 ≤ r) (hi : r < 1) :
    (∃ n, 1/2 < (synced r n).z) ↔ 2/3 < r := by
  constructor
  · rintro ⟨n,h⟩
    by_contra! b
    linarith [under lo b n]
  · intro h
    have e : 1/2 < eqPoint r := by
      unfold eqPoint
      rw [lt_div_iff₀ (by linarith)]
      linarith
    exact ((converges lo hi).eventually (Ioi_mem_nhds e)).exists

/-- On reachable states only z can leave the chosen interval. Keep positive ties. -/
def wrap (a : State) : State :=
  if 1/2 < a.z then ⟨a.z-1,a.x,a.y⟩ else a

def advance (r : ℝ) (a : State) (m : Move) := wrap (step r a m)

def free (a : State) :=
  mass a = 0 ∧ |a.z| < 1/2 ∧ |a.x| < 1/2 ∧ |a.y| < 1/2

theorem wrapDescent (lo : 1/2 ≤ r) (hi : r < 1) (a : State) (m : Move) :
    energy r (advance r a m) ≤ energy r a := by
  refine le_trans ?_ (descent lo hi a m)
  unfold advance wrap
  split
  · rename_i h
    simp only [energy]
    nlinarith [mul_pos (sub_pos.mpr hi) (sub_pos.mpr h)]
  · exact le_rfl

theorem release (hi : r < 1) {a : State} (h : band r a) (cross : 1/2 < a.z) :
    free (wrap a) := by
  obtain ⟨s,x,X,y,Y,_⟩ := h
  unfold mass at s
  rw [wrap, ite_eq_left cross]
  simp only [free,mass,abs_lt]
  exact ⟨by linarith,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
    ⟨by linarith,by linarith⟩⟩

theorem stays (lo : 1/2 ≤ r) (hi : r < 1) {a : State} (h : free a) (m : Move) :
    free (step r a m) := by
  obtain ⟨s,z,x,y⟩ := h
  refine ⟨(conserved r a m).trans s,?_⟩
  unfold mass at s
  have shrink (b : ℝ) (hb : |b| < 1/2) (k : ℝ) (kl : 0 ≤ k) (kh : k ≤ 1) :
      |k * (-b)| < 1/2 := by
    rw [abs_mul,abs_neg,abs_of_nonneg kl]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg b) kh) hb
  have avg (b c : ℝ) (u : |b| < 1/2) (v : |c| < 1/2) : |(b+c)/2| < 1/2 := by
    rw [abs_lt] at *
    constructor <;> linarith
  have i := shrink a.y y r (by linarith) hi.le
  have j := shrink a.x x r (by linarith) hi.le
  have k := shrink a.y y (1-r) (by linarith) (by linarith)
  have l := shrink a.x x (1-r) (by linarith) (by linarith)
  have t : a.z+a.x = -a.y := by linarith
  have u : a.z+a.y = -a.x := by linarith
  cases m <;> simp only [step,left,right,midpoint,t,u]
  · exact ⟨i,k,y⟩
  · exact ⟨j,x,l⟩
  · exact ⟨z,avg _ _ x y,avg _ _ x y⟩
  · exact ⟨avg _ _ i j,avg _ _ k x,avg _ _ y l⟩

theorem trapped (lo : 1/2 ≤ r) (hi : r < 1) {a : State} (h : free a)
    (ms : List Move) : free (ms.foldl (advance r) a) := by
  induction ms generalizing a with
  | nil => exact h
  | cons m ms ih =>
    apply ih
    have b := stays lo hi h m
    rw [advance,wrap,ite_eq_right (not_lt.mpr (abs_lt.mp b.2.1).2.le)]
    exact b

theorem slipPersists (lo : 1/2 ≤ r) (hi : r < 1) (cross : 3 < 2*r*(1+2*r))
    (ms : List Move) : free (([Move.left,.right] ++ ms).foldl (advance r) start) := by
  by_cases first : 1/2 < (left r start).z
  · exact trapped lo hi (release hi (ceiling lo hi [.left]) first) (.right :: ms)
  rw [List.foldl_append]
  apply trapped lo hi
  have e : advance r start .left = left r start := ite_eq_right first
  simp only [List.foldl_cons,List.foldl_nil,e]
  apply release hi (ceiling lo hi [.left,.right])
  change 1/2 < (right r (left r start)).z
  rw [realizes]
  unfold limitValue
  linarith

theorem parallelRecord (lo : 1/2 ≤ r) (b : r ≤ 2/3) (n : ℕ) :
    (List.replicate n Move.parallel).foldl (advance r) start = synced r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ',List.foldl_append,ih]
    change wrap (synced r (n+1)) = synced r (n+1)
    exact ite_eq_right (not_lt.mpr (under lo b (n+1)).le)

theorem memory (lo : 1/2 ≤ r) (b : r ≤ 2/3) (cross : 3 < 2*r*(1+2*r)) (n : ℕ) :
    let tail := List.replicate n Move.parallel
    mass (([Move.left,.right] ++ tail).foldl (advance r) start) = 0 ∧
    mass (([Move.parallel,.parallel] ++ tail).foldl (advance r) start) = 1 := by
  refine ⟨(slipPersists lo (by linarith) cross _).1,?_⟩
  change mass ((List.replicate (n+2) Move.parallel).foldl (advance r) start) = 1
  rw [parallelRecord lo b,syncMass]

/-- Until the first slip the wrapped and unwrapped states agree. -/
theorem dichotomy (lo : 1/2 ≤ r) (hi : r < 1) (ms : List Move) :
    let a := ms.foldl (advance r) start
    free a ∨ (a = ms.foldl (step r) start ∧ a.z ≤ 1/2) := by
  induction ms using List.reverseRecOn with
  | nil => right; norm_num [start]
  | append_singleton xs m ih =>
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
    rcases ih with h | ⟨h,_⟩
    · exact Or.inl (trapped lo hi h [m])
    · rw [h,advance]
      have bandNext := invariant lo hi _ (ceiling lo hi xs) m
      by_cases c : 1/2 < (step r (xs.foldl (step r) start) m).z
      · exact Or.inl (release hi bandNext c)
      · rw [wrap,ite_eq_right c]
        exact Or.inr ⟨rfl,le_of_not_gt c⟩

theorem exactThreshold (lo : 1/2 ≤ r) (hi : r < 1) :
    (∃ ms : List Move, mass (ms.foldl (advance r) start) = 0) ↔ 3 < 2*r*(1+2*r) := by
  constructor
  · rintro ⟨ms,h⟩
    by_contra! b
    have same (xs : List Move) : xs.foldl (advance r) start = xs.foldl (step r) start := by
      induction xs using List.reverseRecOn with
      | nil => rfl
      | append_singleton ys m ih =>
        have v := (invariant lo hi _ (ceiling lo hi ys) m).2.2.2.2.2
        unfold limitValue at v
        simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,ih,advance]
        rw [wrap,ite_eq_right (by linarith)]
    rw [same,(ceiling lo hi ms).1] at h
    exact one_ne_zero h
  · intro c
    exact ⟨_,(slipPersists lo hi c []).1⟩

/-- Post-write noise is added to the parallel proposal, before any wrap.
A trace is safe if it stays strictly on the original branch at every prefix. -/
def noisy (r : ℝ) (a d : State) : State :=
  let b := step r a .parallel
  ⟨b.z+d.z,b.x+d.x,b.y+d.y⟩

def kick (ε : ℝ) (d : State) :=
  mass d = 0 ∧ |d.z| ≤ ε ∧ |d.x| ≤ ε ∧ |d.y| ≤ ε

def interior (a : State) := |a.z| < 1/2 ∧ |a.x| < 1/2 ∧ |a.y| < 1/2
def margin (r : ℝ) := (2-3*r)/4
def safe (r ε : ℝ) (a : State) :=
  ∀ ds : List State, (∀ d ∈ ds, kick ε d) →
    mass (ds.foldl (noisy r) a) = mass a ∧ interior (ds.foldl (noisy r) a)

variable {ε : ℝ} {a d : State}

theorem noisyMass (r : ℝ) (h : kick ε d) (a : State) : mass (noisy r a d) = mass a := by
  have u := h.1
  have v := conserved r a .parallel
  simp only [noisy,mass] at u v ⊢
  linarith

theorem noisyZ (r : ℝ) (a d : State) :
    (noisy r a d).z = r*(mass a+a.z)/2+d.z := by
  simp only [noisy,step,midpoint,left,right,mass]
  ring

theorem noisyInterior (lo : 3/5 ≤ r) (hi : r ≤ 2/3) (e : ε ≤ margin r)
    (m : |mass a| ≤ 1) (h : interior a) (k : kick ε d) : interior (noisy r a d) := by
  obtain ⟨z,x,y⟩ := h
  obtain ⟨_,u,v,w⟩ := k
  unfold margin at e
  have side (b t : ℝ) (p : |b| < 1/2) (q : |t| ≤ ε) :
      |((1-r)*(a.z+b)+b)/2+t| < 1/2 := by
    have l : |a.z+b| < 1 := by linarith [abs_add_le a.z b]
    have j : |(1-r)*(a.z+b)| ≤ 1-r := by
      rw [abs_mul,abs_of_nonneg (show 0 ≤ 1-r by linarith)]
      exact mul_le_of_le_one_right (by linarith) l.le
    rw [abs_lt]
    rw [abs_le] at j q
    rw [abs_lt] at p
    constructor <;> linarith
  refine ⟨?_,?_,?_⟩
  · rw [noisyZ]
    have l : |mass a+a.z| < 3/2 := by linarith [abs_add_le (mass a) a.z]
    have j : |r*(mass a+a.z)| < r*(3/2) := by
      rw [abs_mul,abs_of_nonneg (show 0 ≤ r by linarith)]
      exact mul_lt_mul_of_pos_left l (by linarith)
    rw [abs_lt] at j ⊢
    rw [abs_le] at u
    constructor <;> linarith
  · exact side a.x d.x x v
  · simp only [noisy,step,midpoint,left,right]
    rw [add_comm a.y]
    exact side a.y d.y y w

theorem noiseSafe (lo : 3/5 ≤ r) (hi : r ≤ 2/3) (e : ε ≤ margin r)
    (m : |mass a| ≤ 1) (h : interior a) : safe r ε a := by
  intro ds
  induction ds generalizing a with
  | nil => intro; exact ⟨rfl,h⟩
  | cons d ds ih =>
    intro H
    have k := H d (by simp)
    have M := noisyMass r k a
    have b := ih (a := noisy r a d) (by rwa [M]) (noisyInterior lo hi e m h k)
      (fun t ht => H t (List.mem_cons_of_mem _ ht))
    exact ⟨b.1.trans M,b.2⟩

def bias (ε : ℝ) : State := ⟨ε,-ε/2,-ε/2⟩

theorem admissibleBias (p : 0 ≤ ε) : kick ε (bias ε) := by
  simp only [kick,bias,mass,abs_le]
  exact ⟨by ring,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
    ⟨by linarith,by linarith⟩⟩

theorem biasCrosses (hi : r ≤ 1) (e : margin r < ε) (m : mass a = 1) :
    ∃ n : ℕ, 1/2 < ((List.replicate n (bias ε)).foldl (noisy r) a).z := by
  by_contra! h
  have K : kick |ε| (bias ε) := by
    have b := abs_le.mp (le_refl |ε|)
    simp only [kick,bias,mass,abs_le]
    refine ⟨?_,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
  have gain (n : ℕ) :
      let b := (List.replicate n (bias ε)).foldl (noisy r) a
      mass b = 1 ∧ a.z + n*(ε-margin r) ≤ b.z := by
    induction n with
    | zero => simpa using m
    | succ n ih =>
      rw [List.replicate_succ',List.foldl_append]
      simp only [List.foldl_cons,List.foldl_nil,Nat.cast_succ]
      refine ⟨(noisyMass r K _).trans ih.1,?_⟩
      rw [noisyZ,ih.1]
      have t := mul_nonneg (show 0 ≤ 2-r by linarith) (sub_nonneg.mpr (h n))
      have g := ih.2
      simp only [bias,margin] at t g ⊢
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt ((1/2-a.z)/(ε-margin r))
  have t := (div_lt_iff₀ (sub_pos.mpr e)).mp hn
  linarith [(gain n).2,h n]

def writtenZero (r : ℝ) := [Move.left,.right].foldl (advance r) start
def writtenOne (r : ℝ) := [Move.parallel,.parallel].foldl (advance r) start

theorem memoryRadius (lo : 3/5 ≤ r) (hi : r ≤ 2/3) (cross : 3 < 2*r*(1+2*r)) :
    (safe r ε (writtenZero r) ∧ safe r ε (writtenOne r)) ↔ ε ≤ margin r := by
  have l : 1/2 ≤ r := by linarith
  have one : writtenOne r = synced r 2 := parallelRecord l hi 2
  have m : mass (writtenOne r) = 1 := by rw [one,syncMass]
  constructor
  · rintro ⟨_,s⟩
    by_contra! e
    obtain ⟨n,hn⟩ := biasCrosses (by linarith : r ≤ 1) e m
    have p : 0 ≤ ε := by unfold margin at e; linarith
    have B := s (List.replicate n (bias ε)) (by
      intro d hd
      rw [(List.mem_replicate.mp hd).2]
      exact admissibleBias p)
    linarith [(abs_lt.mp B.2.1).2]
  · intro e
    have f : free (writtenZero r) := slipPersists l (by linarith) cross []
    refine ⟨noiseSafe lo hi e (by rw [f.1]; norm_num) f.2,
      noiseSafe lo hi e (by rw [m]; norm_num) ?_⟩
    rw [one]
    have b : band r (synced r 2) := ceiling l (by linarith) [.parallel,.parallel]
    obtain ⟨s,x,X,y,Y,_⟩ := b
    unfold mass at s
    have z := under l hi 2
    simp only [interior,abs_lt]
    exact ⟨⟨by linarith,z⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem exampleRadius (ε : ℝ) :
    (safe (19/29) ε (writtenZero (19/29)) ∧ safe (19/29) ε (writtenOne (19/29))) ↔
    ε ≤ 1/116 := by
  rw [memoryRadius (by norm_num) (by norm_num) (by norm_num)]
  norm_num [margin]

/-- Exactly at the critical radius, the winding survives every finite
prefix but the weak link can lose all uniform clearance. -/
theorem criticalGap (hi : r ≤ 2/3) (m : mass a = 1) (n : ℕ) :
    let b := (List.replicate n (bias (margin r))).foldl (noisy r) a
    mass b = 1 ∧ 1/2 - b.z = (r/2)^n * (1/2 - a.z) := by
  have k := admissibleBias (show 0 ≤ margin r by unfold margin; linarith)
  induction n with
  | zero => simpa using m
  | succ n ih =>
    rw [List.replicate_succ',List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil]
    refine ⟨(noisyMass r k _).trans ih.1,?_⟩
    rw [noisyZ,ih.1,pow_succ]
    have e := congrArg (fun t : ℝ => r/2*t) ih.2
    simp only [bias,margin] at e ⊢
    linarith

theorem vanishingGap (lo : 3/5 ≤ r) (hi : r ≤ 2/3) (m : mass a = 1) :
    Tendsto (fun n : ℕ => 1/2 -
      ((List.replicate n (bias (margin r))).foldl (noisy r) a).z) atTop (𝓝 0) := by
  simp_rw [fun n => (criticalGap hi m n).2]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ r/2 by linarith)
    (show r/2 < 1 by linarith)).mul_const (1/2-a.z)

/-- The write pulse has the same additive disturbance as a parallel step. -/
def pulse (r : ℝ) (a : State) (m : Move) (d : State) : State :=
  let b := step r a m
  ⟨b.z+d.z,b.x+d.x,b.y+d.y⟩

def firstPulse (r : ℝ) (d : State) := pulse r start .left d
def proposal (r : ℝ) (d f : State) := pulse r (firstPulse r d) .right f

/-- Parallel preserves one from the outset. Left-right must write zero
on its second move and keep it under every subsequent parallel trace. -/
def reliable (r ε : ℝ) :=
  safe r ε start ∧ ∀ d f, kick ε d → kick ε f →
    interior (firstPulse r d) ∧ 1/2 < (proposal r d f).z ∧
    mass (wrap (proposal r d f)) = 0 ∧ safe r ε (wrap (proposal r d f))

theorem pulseMass (r : ℝ) (m : Move) (h : kick ε d) (a : State) :
    mass (pulse r a m d) = mass a := by
  have u := h.1
  have v := conserved r a m
  simp only [pulse,mass] at u v ⊢
  linarith

theorem writeSignal (r : ℝ) (h : kick ε d) (f : State) :
    (proposal r d f).z = limitValue r - r*d.x + f.z := by
  have u := h.1
  unfold mass at u
  simp only [proposal,pulse,firstPulse,step,left,right,start,limitValue]
  linarith [congrArg (fun t : ℝ => r*t) u]

theorem writeBounds (lo : 3/5 ≤ r) (hi : r ≤ 2/3) (e : ε ≤ margin r)
    {f : State} (u : kick ε d) (v : kick ε f) (c : 1/2 < (proposal r d f).z) :
    interior (firstPulse r d) ∧ free (wrap (proposal r d f)) := by
  have H : ε ≤ 1/20 := by unfold margin at e; linarith
  have M : mass (proposal r d f) = 1 := by
    unfold proposal firstPulse
    rw [pulseMass r _ v,pulseMass r _ u]
    norm_num [mass,start]
  have M₁ : mass (firstPulse r d) = 1 := by
    unfold firstPulse
    rw [pulseMass r _ u]
    norm_num [mass,start]
  have dz := abs_le.mp u.2.1
  have dx := abs_le.mp u.2.2.1
  have dy := abs_le.mp u.2.2.2
  have fx := abs_le.mp v.2.2.1
  have fy := abs_le.mp v.2.2.2
  constructor
  · simp only [interior,abs_lt,firstPulse,pulse,step,left,start]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
  have X : 1/10 < (firstPulse r d).x ∧ (firstPulse r d).x < 1/3 := by
    simp only [firstPulse,pulse,step,left,start]
    constructor <;> linarith
  unfold mass at M₁ M
  have A : 0 < (proposal r d f).x ∧ (proposal r d f).x < 1/2 := by
    simp only [proposal,pulse,step,right]
    constructor <;> linarith
  have B : 0 < (proposal r d f).y ∧ (proposal r d f).y < 1/2 := by
    have S : 2/3 < (firstPulse r d).z + (firstPulse r d).y ∧
        (firstPulse r d).z + (firstPulse r d).y < 1 := by constructor <;> linarith
    simp only [proposal,pulse,step,right]
    have p : 0 ≤ 1-r := by linarith
    constructor <;> linarith [mul_le_mul_of_nonneg_left S.1.le p,
      mul_le_mul_of_nonneg_left S.2.le p]
  rw [wrap,ite_eq_left c]
  simp only [free,mass,abs_lt]
  refine ⟨?_,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

theorem reliableIff (lo : 3/5 ≤ r) (hi : r ≤ 2/3) (p : 0 ≤ ε) :
    reliable r ε ↔ ε ≤ margin r ∧ 1/2 < limitValue r - (1+r)*ε := by
  have M : mass start = 1 := by norm_num [mass,start]
  constructor
  · rintro ⟨s,w⟩
    constructor
    · by_contra! e
      obtain ⟨n,hn⟩ := biasCrosses (by linarith : r ≤ 1) e M
      have B := s (List.replicate n (bias ε)) (by
        intro d hd
        rw [(List.mem_replicate.mp hd).2]
        exact admissibleBias p)
      linarith [(abs_lt.mp B.2.1).2]
    · have b : kick ε ⟨-ε,ε,0⟩ := by
        simp only [kick,mass,abs_le]
        refine ⟨?_,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
      have t := (w _ _ b b).2.1
      rw [writeSignal r b] at t
      dsimp at t
      linarith
  · rintro ⟨e,t⟩
    refine ⟨noiseSafe lo hi e (by rw [M]; norm_num) (by norm_num [interior,start]),?_⟩
    intro d f u v
    have c : 1/2 < (proposal r d f).z := by
      rw [writeSignal r u]
      linarith [mul_le_mul_of_nonneg_left (abs_le.mp u.2.2.1).2
        (show 0 ≤ r by linarith), (abs_le.mp v.2.1).1]
    obtain ⟨i,b⟩ := writeBounds lo hi e u v c
    exact ⟨i,c,b.1,noiseSafe lo hi e (by rw [b.1]; norm_num) b.2⟩

/-- At a fixed budget, take the largest r permitted by retention. -/
def tuned (ε : ℝ) := (2-4*ε)/3

theorem designIff (p : 0 ≤ ε) :
    (∃ q : ℝ, 3/5 ≤ q ∧ q ≤ 2/3 ∧ reliable q ε) ↔
      ε ≤ 1/20 ∧ 0 < 136*ε^2-178*ε+1 := by
  constructor
  · rintro ⟨q,l,h,w⟩
    obtain ⟨u,v⟩ := (reliableIff l h p).mp w
    unfold margin at u
    unfold limitValue at v
    have a : q ≤ tuned ε := by unfold tuned; linarith
    have b : 0 ≤ 1+2*(tuned ε+q)-3*ε := by linarith
    have g := mul_nonneg (sub_nonneg.mpr a) b
    unfold tuned at g
    constructor <;> linarith
  · rintro ⟨e,t⟩
    have l : 3/5 ≤ tuned ε := by unfold tuned; linarith
    have h : tuned ε ≤ 2/3 := by unfold tuned; linarith
    refine ⟨tuned ε,l,h,(reliableIff l h p).mpr ?_⟩
    unfold margin limitValue tuned
    constructor <;> linarith

theorem originalWrite (p : 0 ≤ ε) : reliable (19/29) ε ↔ ε < 23/8352 := by
  rw [reliableIff (by norm_num) (by norm_num) p]
  unfold margin limitValue
  constructor
  · intro h; linarith
  · intro h; constructor <;> linarith

theorem necessaryRange (lo : 1/2 ≤ r) (hi : r < 1) (p : 0 ≤ ε) (w : reliable r ε) :
    3/5 ≤ r ∧ r ≤ 2/3 := by
  have k : kick ε ⟨0,0,0⟩ := by simp [kick,mass,p]
  have v := (w.2 _ _ k k).2.1
  rw [writeSignal r k] at v
  simp only [limitValue] at v
  constructor
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ r by linarith)]
  · by_contra! h
    have e : margin r < ε := by unfold margin; linarith
    have M : mass start = 1 := by norm_num [mass,start]
    obtain ⟨n,hn⟩ := biasCrosses hi.le e M
    have B := w.1 (List.replicate n (bias ε)) (by
      intro d hd
      rw [(List.mem_replicate.mp hd).2]
      exact admissibleBias p)
    linarith [(abs_lt.mp B.2.1).2]

theorem optimalBudget (p : 0 ≤ ε) :
    (∃ q : ℝ, 1/2 ≤ q ∧ q < 1 ∧ reliable q ε) ↔ ε < (89-3*Real.sqrt 865)/136 := by
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 865 by norm_num)
  have pos := Real.sqrt_nonneg 865
  constructor
  · rintro ⟨q,l,h,w⟩
    obtain ⟨a,b⟩ := necessaryRange l h p w
    obtain ⟨u,v⟩ := (designIff p).mp ⟨q,a,b,w⟩
    by_contra! H
    nlinarith [mul_nonneg (show 0 ≤ 3*Real.sqrt 865-(89-136*ε) by linarith)
      (show 0 ≤ 3*Real.sqrt 865+(89-136*ε) by linarith)]
  · intro h
    have b : 28 ≤ Real.sqrt 865 := by nlinarith
    have t := mul_pos (show 0 < 89-136*ε-3*Real.sqrt 865 by linarith)
      (show 0 < 89-136*ε+3*Real.sqrt 865 by linarith)
    obtain ⟨q,l,u,w⟩ := (designIff p).mpr ⟨by linarith,by nlinarith⟩
    exact ⟨q,by linarith,by linarith,w⟩

theorem tunedExample : reliable (176/267) (1/178) := by
  rw [reliableIff (by norm_num) (by norm_num) (by norm_num)]
  norm_num [margin,limitValue]

theorem noDesign177 (lo : 1/2 ≤ r) (hi : r < 1) : ¬ reliable r (1/177) := by
  intro w
  obtain ⟨l,h⟩ := necessaryRange lo hi (by norm_num) w
  have b := (designIff (show (0:ℝ) ≤ 1/177 by norm_num)).mp ⟨r,l,h,w⟩
  norm_num at b

/-- Same two coefficients for either bit, followed by parallel storage at s. -/
def shaped (p q s ε : ℝ) :=
  ∀ d f, kick ε d → kick ε f →
    let l := firstPulse p d
    let b := noisy p start d
    let z := pulse q l .right f
    let o := noisy q b f
    interior l ∧ interior b ∧ 1/2 < z.z ∧ free (wrap z) ∧
      safe s ε (wrap z) ∧ interior o ∧ mass o = 1 ∧ safe s ε o

def slack (ε : ℝ) := 1-62*ε+48*ε^2
variable {p q s : ℝ} {f : State}

theorem pairSignal (p q : ℝ) (h : kick ε d) (f : State) :
    (pulse q (firstPulse p d) .right f).z = q*((1+2*p)/3-d.x)+f.z ∧
    (noisy q (noisy p start d) f).z = q*((1+2*p/3+d.z)/2)+f.z := by
  have u := h.1
  unfold mass at u
  simp only [pulse,firstPulse,noisy,step,midpoint,left,right,start]
  constructor <;> linarith [congrArg (fun t : ℝ => q*t) u]

theorem shapedNecessary (hq : 1/2 ≤ q) (e : 0 ≤ ε) (w : shaped p q s ε) :
    ε < 1/6 ∧ 0 < slack ε := by
  have b : kick ε ⟨-ε,ε,0⟩ := by
    simp only [kick,mass,abs_le]
    refine ⟨?_,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
  have k := admissibleBias e
  have A := (w _ _ b b).2.2.1
  have B := (abs_lt.mp (w _ _ k k).2.2.2.2.2.1.1).2
  have C := (abs_lt.mp (w _ _ k k).1.1).2
  rw [(pairSignal p q b _).1] at A
  rw [(pairSignal p q k _).2] at B
  simp only [bias,firstPulse,pulse,step,left,start] at C B
  dsimp at A
  have U : q*(2/3+2*ε) < 1/2-3*ε := by linarith
  have V : 1/2+ε < q*(5/6-2*ε) := by
    linarith [mul_lt_mul_of_pos_left C (show 0 < q by linarith)]
  have R : ε < 1/6 := by
    linarith [mul_nonneg (show 0 ≤ q by linarith)
      (show 0 ≤ 2/3+2*ε by linarith)]
  refine ⟨R,?_⟩
  unfold slack
  linarith [mul_lt_mul_of_pos_right U (show 0 < 5/6-2*ε by linarith),
    mul_lt_mul_of_pos_right V (show 0 < 2/3+2*ε by linarith)]

def prepared (a : State) := mass a = 1 ∧ interior a ∧
  1/10 < a.x ∧ a.x < 2/5 ∧ 1/10 < a.y ∧ a.y < 2/5

theorem prepareBoth (lp : 7/10 ≤ p) (hp : 2*p/3+ε < 1/2)
    (h : kick ε d) :
    prepared (firstPulse p d) ∧ prepared (noisy p start d) := by
  have x := abs_le.mp h.2.2.1
  have y := abs_le.mp h.2.2.2
  have z := abs_le.mp h.2.1
  have m := h.1
  unfold mass at m
  simp only [prepared,interior,abs_lt,mass,firstPulse,pulse,noisy,step,
    midpoint,left,right,start]
  constructor <;> refine ⟨?_,⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩,?_,?_,?_,?_⟩ <;> linarith

theorem sideBounds (l : 3/5 ≤ q) (u : q ≤ 7/10) (e : ε ≤ 1/50)
    (h : prepared a) (k : kick ε f) :
    let z := pulse q a .right f
    let o := noisy q a f
    (0 < z.x ∧ z.x < 1/2 ∧ 0 < z.y ∧ z.y < 1/2) ∧
    (0 < o.x ∧ o.x < 1/2 ∧ 0 < o.y ∧ o.y < 1/2) := by
  obtain ⟨m,_,x,X,y,Y⟩ := h
  unfold mass at m
  have i := abs_le.mp k.2.2.1
  have j := abs_le.mp k.2.2.2
  have aux (t : ℝ) (r : 3/5 < t) (v : t < 1) :
      1/10 < (1-q)*t ∧ (1-q)*t < 2/5 := by
    have p0 : 0 < 1-q := by linarith
    constructor <;> linarith [mul_lt_mul_of_pos_left r p0,mul_lt_mul_of_pos_left v p0]
  have b := aux (a.z+a.x) (by linarith) (by linarith)
  have c := aux (a.z+a.y) (by linarith) (by linarith)
  simp only [pulse,noisy,step,midpoint,left,right]
  constructor <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem shapedSufficient (lp : 7/10 ≤ p) (hp : 2*p/3+ε < 1/2)
    (l : 3/5 ≤ q) (u : q ≤ 7/10) (e : ε ≤ 1/50)
    (A : 1/2 < q*((1+2*p)/3-ε)-ε)
    (B : q*((1+2*p/3+ε)/2)+ε < 1/2) : shaped p q (3/5) ε := by
  intro d f h k
  obtain ⟨L,P⟩ := prepareBoth lp hp h
  have X := (sideBounds l u e L k).1
  have Y := (sideBounds l u e P k).2
  have M : mass (pulse q (firstPulse p d) .right f) = 1 :=
    (pulseMass q _ k _).trans L.1
  have N : mass (noisy q (noisy p start d) f) = 1 :=
    (noisyMass q k _).trans P.1
  have a0 : 0 ≤ q := by linarith
  have C : 1/2 < (pulse q (firstPulse p d) .right f).z := by
    rw [(pairSignal p q h f).1]
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp h.2.2.1).2 a0,(abs_le.mp k.2.1).1]
  have D : (noisy q (noisy p start d) f).z < 1/2 := by
    rw [(pairSignal p q h f).2]
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp h.2.1).2 a0,(abs_le.mp k.2.1).2]
  have F : free (wrap (pulse q (firstPulse p d) .right f)) := by
    rw [wrap,ite_eq_left C]
    unfold mass at M
    simp only [free,mass,abs_lt]
    refine ⟨?_,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
  have I : interior (noisy q (noisy p start d) f) := by
    unfold mass at N
    simp only [interior,abs_lt]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
  have E : ε ≤ margin (3/5) := by unfold margin; linarith
  exact ⟨L.2.1,P.2.1,C,F,noiseSafe le_rfl (by norm_num) E (by rw [F.1]; norm_num) F.2,
    I,N,noiseSafe le_rfl (by norm_num) E (by rw [N]; norm_num) I⟩

theorem shapedExample : shaped (29/40) (20/31) (3/5) (1/62) := by
  apply shapedSufficient <;> norm_num

theorem shapedBudget (e : 0 ≤ ε) :
    (∃ p q s : ℝ, (1/2 ≤ p ∧ p < 1) ∧ (1/2 ≤ q ∧ q < 1) ∧
      (1/2 ≤ s ∧ s < 1) ∧ shaped p q s ε) ↔ ε < (31-Real.sqrt 913)/48 := by
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 913 by norm_num)
  have pos := Real.sqrt_nonneg 913
  constructor
  · rintro ⟨p,q,s,_,⟨l,_⟩,_,w⟩
    obtain ⟨a,b⟩ := shapedNecessary l e w
    unfold slack at b
    by_contra! H
    nlinarith [mul_nonneg (show 0 ≤ Real.sqrt 913-(31-48*ε) by linarith)
      (show 0 ≤ Real.sqrt 913+(31-48*ε) by linarith)]
  · intro h
    have root : 301/10 ≤ Real.sqrt 913 := by nlinarith
    have E : ε ≤ 1/50 := by linarith
    have D : 0 < slack ε := by
      unfold slack
      nlinarith [mul_pos (show 0 < 31-48*ε-Real.sqrt 913 by linarith)
        (show 0 < 31-48*ε+Real.sqrt 913 by linarith)]
    have U : slack ε ≤ 1 := by unfold slack; nlinarith
    let a := 3/4-3*ε/2-slack ε/100
    let b := (2-4*ε)/3
    have l : 7/10 ≤ a := by unfold a; linarith
    have u : 2*a/3+ε < 1/2 := by unfold a; linarith
    have i : 3/5 ≤ b := by unfold b; linarith
    have j : b ≤ 7/10 := by unfold b; linarith
    refine ⟨a,b,3/5,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
      by norm_num,shapedSufficient l u i j E ?_ ?_⟩
    · have g := mul_le_mul_of_nonneg_right j D.le
      unfold a b
      unfold b at g
      unfold slack at g D ⊢
      linarith
    · have g := mul_lt_mul_of_pos_left u (show 0 < b by linarith)
      unfold b at g ⊢
      linarith

/-- Identical first scalar observations can hide a definite side-link gap
and predictably different records after the two prescribed write protocols. -/
theorem hiddenWrite (w : shaped p q s ε) (h : kick ε d) (k : kick ε f) :
    let a := firstPulse p d
    let b := noisy p start d
    a.z = b.z ∧ b.x - a.x = (2*p-1)/6 ∧
    mass (wrap (pulse q a .right f)) = 0 ∧ mass (noisy q b f) = 1 := by
  have W := w d f h k
  refine ⟨?_,?_,W.2.2.2.1.1,W.2.2.2.2.2.2.1⟩ <;>
    simp only [firstPulse,pulse,noisy,step,midpoint,left,right,start] <;> ring

/-- A common right pulse reads out hidden state. Only the first move differs. -/
theorem commonRead (h : kick (1/100) d) (k : kick (1/100) f) :
    let a := firstPulse (29/40) d
    let b := noisy (29/40) start d
    let read := fun t => wrap (pulse (20/31) t .right f)
    a.z = b.z ∧ b.x-a.x = 3/40 ∧ mass (read a) = 0 ∧ mass (read b) = 1 ∧
      safe (3/5) (1/100) (read a) ∧ safe (3/5) (1/100) (read b) := by
  have w : shaped (29/40) (20/31) (3/5) (1/100) := by
    apply shapedSufficient <;> norm_num
  obtain ⟨eq,gap,Z,_⟩ := hiddenWrite w h k
  have B := (prepareBoth (p := 29/40) (by norm_num) (by norm_num) h).2
  have S := (sideBounds (q := 20/31) (by norm_num) (by norm_num) (by norm_num) B k).1
  have M := (pulseMass (20/31) .right k _).trans B.1
  have U : (pulse (20/31) (noisy (29/40) start d) .right f).z < 1/2 := by
    have t := h.1
    unfold mass at t
    simp only [pulse,noisy,step,right,midpoint,left,start]
    linarith [(abs_le.mp h.2.2.1).1,(abs_le.mp k.2.1).2]
  have I : interior (pulse (20/31) (noisy (29/40) start d) .right f) := by
    unfold mass at M
    simp only [interior,abs_lt]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
  have N := noiseSafe (r := 3/5) (ε := 1/100) le_rfl (by norm_num)
    (by norm_num [margin]) (by rw [M]; norm_num) I
  have R : wrap (pulse (20/31) (noisy (29/40) start d) .right f) =
      pulse (20/31) (noisy (29/40) start d) .right f := ite_eq_right (not_lt.mpr U.le)
  dsimp only
  rw [R]
  exact ⟨eq,by rw [gap]; norm_num,Z,M,(w _ _ h k).2.2.2.2.1,N⟩

/-- Two mirror preparations with the same visible weak link. -/
def seedL := left (9/14) start
def seedR := right (9/14) start
def delay (a : State) (ds : List State) := ds.foldl (noisy (3/5)) a
def probe (a f : State) := pulse (7/10) a .right f
def valid (ε : ℝ) (ds : List State) := ∀ d ∈ ds, kick ε d
def reserve (ε : ℝ) (n : ℕ) :=
  (7/10)^n / 21 - (10/3)*(1-(7/10)^n)*ε

theorem reserveNext (ε : ℝ) (n : ℕ) :
    reserve ε (n+1) = 7/10*reserve ε n - ε := by
  unfold reserve
  rw [pow_succ]
  ring

theorem delayMass (h : mass a = 1) {ds : List State} (v : valid ε ds) :
    mass (delay a ds) = 1 := by
  induction ds using List.reverseRecOn with
  | nil => exact h
  | append_singleton xs d ih =>
    have k := v d (by simp)
    simp only [delay,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [noisyMass _ k]
    exact ih (fun t ht => v t (by simp [ht]))

theorem invisible (ds : List State) :
    (delay seedL ds).z = (delay seedR ds).z ∧
    (delay seedR ds).x - (delay seedL ds).x = (7/10:ℝ)^ds.length * (2/21) ∧
    (delay seedL ds).y - (delay seedR ds).y = (7/10:ℝ)^ds.length * (2/21) := by
  induction ds using List.reverseRecOn with
  | nil => norm_num [delay,seedL,seedR,left,right,start]
  | append_singleton xs d ih =>
    obtain ⟨z,x,y⟩ := ih
    simp only [delay,List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,
      List.length_cons,List.length_nil,pow_succ,noisy,step,midpoint,left,right] at *
    refine ⟨?_,?_,?_⟩ <;> linarith

theorem hiddenBounds {ds : List State} (v : valid ε ds) :
    (delay seedL ds).x ≤ 2/7 - reserve ε ds.length ∧
    2/7 + reserve ε ds.length ≤ (delay seedL ds).y ∧
    2/7 + reserve ε ds.length ≤ (delay seedR ds).x ∧
    (delay seedR ds).y ≤ 2/7 - reserve ε ds.length := by
  induction ds using List.reverseRecOn with
  | nil => norm_num [delay,seedL,seedR,left,right,start,reserve]
  | append_singleton xs d ih =>
    have V : valid ε xs := fun t ht => v t (by simp [ht])
    have m := delayMass (a := seedL) (by norm_num [mass,seedL,left,start]) V
    have n := delayMass (a := seedR) (by norm_num [mass,seedR,right,start]) V
    have k := v d (by simp)
    have x := abs_le.mp k.2.2.1
    have y := abs_le.mp k.2.2.2
    have i := ih V
    simp only [delay,List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,
      List.length_cons,List.length_nil,reserveNext,noisy,step,midpoint,left,right,mass] at i m n ⊢
    refine ⟨?_,?_,?_,?_⟩ <;> linarith

def drift (ε : ℝ) : State := ⟨0,ε,-ε⟩

theorem worstDrift (ε : ℝ) (n : ℕ) :
    delay seedL (List.replicate n (drift ε)) =
      ⟨3/7,2/7-reserve ε n,2/7+reserve ε n⟩ := by
  induction n with
  | zero => norm_num [delay,seedL,left,start,reserve]
  | succ n ih =>
    rw [List.replicate_succ',reserveNext]
    unfold delay at ih ⊢
    rw [List.foldl_append,ih]
    simp only [List.foldl_cons,List.foldl_nil,noisy,step,left,right,midpoint,drift,
      State.mk.injEq]
    refine ⟨?_,?_,?_⟩ <;> ring

def ready (a : State) := mass a = 1 ∧ interior a ∧ a.x < 7/15

theorem delayReady (h : ready a) (e : ε ≤ 1/30) {ds : List State} (v : valid ε ds) :
    ready (delay a ds) := by
  induction ds using List.reverseRecOn with
  | nil => exact h
  | append_singleton xs d ih =>
    obtain ⟨m,i,x⟩ := ih (fun t ht => v t (by simp [ht]))
    have k := v d (by simp)
    have H := noisyInterior (r := 3/5) le_rfl (by norm_num)
      (by unfold margin; linarith) (by rw [m]; norm_num) i k
    simp only [delay,List.foldl_append,List.foldl_cons,List.foldl_nil]
    refine ⟨(noisyMass _ k _).trans m,H,?_⟩
    have z := (abs_lt.mp i.1).2
    simp only [delay,noisy,step,left,right,midpoint] at z x ⊢
    linarith [(abs_le.mp k.2.2.1).2]

theorem probeBounds (h : ready a) (e : ε ≤ 1/30) (k : kick ε f) :
    let b := probe a f
    mass b = 1 ∧ b.z = 7/10*(1-a.x)+f.z ∧ 0 < b.z ∧ b.z < 1 ∧
      |b.x| < 1/2 ∧ |b.y| < 1/2 := by
  obtain ⟨m,i,x⟩ := h
  refine ⟨(pulseMass _ _ k _).trans m,?_⟩
  have z := abs_lt.mp i.1
  have y := abs_lt.mp i.2.2
  have u := abs_le.mp k.2.1
  have v := abs_le.mp k.2.2.1
  have w := abs_le.mp k.2.2.2
  unfold mass at m
  simp only [probe,pulse,step,right,abs_lt]
  refine ⟨?_,?_,?_,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

def delayedRead (ε : ℝ) (n : ℕ) :=
  ∀ ds : List State, ds.length = n → valid ε ds → ∀ f, kick ε f →
    let a := delay seedL ds
    let b := delay seedR ds
    let u := probe a f
    let v := probe b f
    interior a ∧ interior b ∧ 1/2 < u.z ∧ v.z < 1/2 ∧
      free (wrap u) ∧ mass v = 1 ∧ safe (3/5) ε (wrap u) ∧ safe (3/5) ε v

theorem delayEnough (n : ℕ) (e : ε ≤ 1/30) (g : ε < 7/10*reserve ε n) :
    delayedRead ε n := by
  intro ds len V f k
  have L := delayReady (a := seedL) (by norm_num [ready,interior,mass,seedL,left,start]) e V
  have R := delayReady (a := seedR) (by norm_num [ready,interior,mass,seedR,right,start]) e V
  obtain ⟨m,u,_,U,x,y⟩ := probeBounds L e k
  obtain ⟨t,v,B,_,i,j⟩ := probeBounds R e k
  have bounds := hiddenBounds V
  rw [len] at bounds
  have c : 1/2 < (probe (delay seedL ds) f).z := by linarith [(abs_le.mp k.2.1).1]
  have b : (probe (delay seedR ds) f).z < 1/2 := by linarith [(abs_le.mp k.2.1).2]
  have F : free (wrap (probe (delay seedL ds) f)) := by
    rw [wrap,ite_eq_left c]
    unfold mass at m
    simp only [free,mass]
    exact ⟨by linarith,abs_lt.mpr ⟨by linarith,by linarith⟩,x,y⟩
  have I : interior (probe (delay seedR ds) f) := ⟨abs_lt.mpr ⟨by linarith,b⟩,i,j⟩
  have E : ε ≤ margin (3/5) := by unfold margin; linarith
  exact ⟨L.2.1,R.2.1,c,b,F,t,noiseSafe le_rfl (by norm_num) E (by rw [F.1]; norm_num) F.2,
    noiseSafe le_rfl (by norm_num) E (by rw [t]; norm_num) I⟩

def delayRadius (n : ℕ) := (7/10:ℝ)^n / (100-70*(7/10:ℝ)^n)

theorem sharpDelay (e : 0 ≤ ε) (n : ℕ) :
    delayedRead ε n ↔ ε < delayRadius n := by
  have P : (7/10:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold delayRadius
  rw [lt_div_iff₀ (by linarith)]
  constructor
  · intro w
    have k : kick ε (drift ε) := by
      simp only [kick,drift,mass,abs_le]
      refine ⟨?_,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
    have t : kick ε ⟨-ε,ε,0⟩ := by
      simp only [kick,mass,abs_le]
      refine ⟨?_,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
    have b := (w (List.replicate n (drift ε)) (by simp) (by
      intro d hd; rw [(List.mem_replicate.mp hd).2]; exact k) _ t).2.2.1
    rw [worstDrift] at b
    simp only [probe,pulse,step,right,reserve] at b
    linarith
  · intro h
    apply delayEnough
    · linarith [mul_le_mul_of_nonneg_left P e]
    · unfold reserve
      linarith

theorem quietLimit : Tendsto delayRadius atTop (𝓝 0) := by
  have l := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 7/10 by norm_num)
    (by norm_num)
  have b := l.div (tendsto_const_nhds (x := (100:ℝ)) |>.sub (l.const_mul 70))
    (by norm_num)
  norm_num at b
  exact b

theorem noiselessDelay (n : ℕ) : delayedRead 0 n := by
  rw [sharpDelay le_rfl]
  have P : (7/10:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact div_pos (by positivity) (by linarith)

theorem finiteHorizon (e : 0 < ε) : ∀ᶠ n in atTop, ¬ delayedRead ε n := by
  filter_upwards [quietLimit.eventually (gt_mem_nhds e)] with n h
  rw [sharpDelay e.le]
  exact not_lt.mpr h.le

def seed (bit : Bool) : State := if bit then seedR else seedL

/-- A product of independent rings. Every prefix, at every site, gives
the same weak-link observation for every stored word under matched kicks. -/
theorem hiddenWord {ι : Type*} (u v : ι → Bool) (ds : ι → List State) :
    (fun i => (delay (seed (u i)) (ds i)).z) =
    (fun i => (delay (seed (v i)) (ds i)).z) := by
  funext i
  have h := (invisible (ds i)).1
  cases u i <;> cases v i <;> simp [seed,h]

/-- One common probe rule recovers every bit as a durable winding. -/
theorem readWord {ι : Type*} (u : ι → Bool) (ds : ι → List State) (f : ι → State)
    (p : 0 ≤ ε) (v : ∀ i, valid ε (ds i)) (k : ∀ i, kick ε (f i))
    (e : ∀ i, ε < delayRadius (ds i).length) (tail : ι → List State)
    (t : ∀ i, valid ε (tail i)) (i : ι) :
    mass (delay (wrap (probe (delay (seed (u i)) (ds i)) (f i))) (tail i)) =
      if u i then 1 else 0 := by
  have W := (sharpDelay p _).mpr (e i) (ds i) rfl (v i) (f i) (k i)
  obtain ⟨_,_,_,B,F,M,L,R⟩ := W
  cases u i with
  | false => exact ((L _ (t i)).1.trans F.1)
  | true =>
    simp only [seed,ite_true]
    rw [wrap,ite_eq_right (not_lt.mpr B.le)]
    exact (R _ (t i)).1.trans M

/-- The observer gets all weak-link readings, including the initial one,
and the entire final state. Taking past the end repeats the last reading. -/
def evidence (a : State) (ds : List State) : (ℕ → ℝ) × State :=
  (fun k => (delay a (ds.take k)).z, delay a ds)

def admissible (a : State) (ε : ℝ) (ds : List State) :=
  valid ε ds ∧ ∀ k, interior (delay a (ds.take k))

def recoverable (ε : ℝ) (n : ℕ) :=
  ∃ decode : ((ℕ → ℝ) × State) → Bool, ∀ bit ds,
    List.length ds = n → admissible (seed bit) ε ds →
    decode (evidence (seed bit) ds) = bit

theorem mirrorDrift (t : ℝ) (n : ℕ) :
    delay seedR (List.replicate n (drift (-t))) =
      ⟨3/7,2/7+reserve t n,2/7-reserve t n⟩ := by
  induction n with
  | zero => norm_num [delay,seedR,right,start,reserve]
  | succ n ih =>
    rw [List.replicate_succ',reserveNext]
    unfold delay at ih ⊢
    rw [List.foldl_append,ih]
    simp only [List.foldl_cons,List.foldl_nil,noisy,step,left,right,midpoint,drift,
      State.mk.injEq]
    refine ⟨?_,?_,?_⟩ <;> ring

theorem nextReserve (n : ℕ) :
    0 < reserve ε (n+1) ↔ ε < delayRadius n := by
  have P : (7/10:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [reserveNext]
  unfold delayRadius reserve
  rw [lt_div_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

theorem criticalDrift (n : ℕ) :
    0 ≤ delayRadius n ∧ delayRadius n ≤ 1/30 ∧ reserve (delayRadius n) (n+1) = 0 := by
  have P : (7/10:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have u : 0 < 100 - 70*(7/10:ℝ)^n := by linarith
  unfold delayRadius
  refine ⟨div_nonneg (by positivity) u.le,(div_le_iff₀ u).mpr (by linarith),?_⟩
  rw [reserveNext]
  unfold reserve
  linarith [div_mul_cancel₀ ((7/10:ℝ)^n) u.ne']

def erasingTrace (n : ℕ) (bit : Bool) :=
  List.replicate (n+1) (drift (if bit then -delayRadius n else delayRadius n))

def erased : (ℕ → ℝ) × State := (fun _ => 3/7, ⟨3/7,2/7,2/7⟩)

theorem sameEvidence (n : ℕ) (bit : Bool) :
    evidence (seed bit) (erasingTrace n bit) = erased := by
  have h := (criticalDrift n).2.2
  cases bit <;> apply Prod.ext
  · funext k
    simp [evidence,seed,erasingTrace,List.take_replicate,worstDrift,erased]
  · simp [evidence,seed,erasingTrace,worstDrift,erased,h]
  · funext k
    simp [evidence,seed,erasingTrace,List.take_replicate,mirrorDrift,erased]
  · simp [evidence,seed,erasingTrace,mirrorDrift,erased,h]

theorem erasingAllowed (n : ℕ) (h : delayRadius n ≤ ε) (bit : Bool) :
    admissible (seed bit) ε (erasingTrace n bit) := by
  obtain ⟨p,b,_⟩ := criticalDrift n
  have v (u : ℝ) (l : delayRadius n ≤ u) : valid u (erasingTrace n bit) := by
    intro d hd
    rw [(List.mem_replicate.mp hd).2]
    cases bit <;> simp only [kick,drift,mass,abs_le,ite_true,Bool.false_eq_true,ite_false] <;>
      refine ⟨?_,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
  refine ⟨v ε h,?_⟩
  intro k
  have r : ready (seed bit) := by
    cases bit <;> norm_num [seed,ready,interior,mass,seedL,seedR,left,right,start]
  exact (delayReady r b (ds := (erasingTrace n bit).take k)
    (fun d hd => v _ le_rfl d (List.mem_of_mem_take hd))).2.1

theorem fullStateThreshold (n : ℕ) :
    recoverable ε (n+1) ↔ ε < delayRadius n := by
  constructor
  · rintro ⟨decode,H⟩
    by_contra! h
    have witness (b : Bool) : decode erased = b := by
      rw [← sameEvidence n b]
      exact H b _ (by simp [erasingTrace]) (erasingAllowed n h b)
    exact Bool.false_ne_true ((witness false).symm.trans (witness true))
  · intro e
    have r := (nextReserve n).mpr e
    refine ⟨fun o => decide (2/7 < o.2.x),?_⟩
    intro bit ds len v
    have b := hiddenBounds v.1
    rw [len] at b
    cases bit
    · have l : ¬ 2/7 < (delay seedL ds).x := by linarith
      simp [evidence,seed,l]
    · have l : 2/7 < (delay seedR ds).x := by linarith
      simp [evidence,seed,l]

theorem probeOrWait (e : 0 ≤ ε) (n : ℕ) :
    delayedRead ε n ↔ recoverable ε (n+1) := by
  rw [sharpDelay e,fullStateThreshold]

theorem matchedDistinct (ds : List State) : delay seedL ds ≠ delay seedR ds := by
  intro h
  have x := (invisible ds).2.1
  rw [h,sub_self] at x
  exact (show 0 < (7/10:ℝ)^ds.length * (2/21) by positivity).ne x

theorem wordErasure {ι : Type*} (n : ℕ) (h : delayRadius n ≤ ε) (word : ι → Bool) :
    ∃ traces : ι → List State, (∀ i, (traces i).length = n+1 ∧
      admissible (seed (word i)) ε (traces i)) ∧
      (fun i => evidence (seed (word i)) (traces i)) = fun _ => erased := by
  refine ⟨fun i => erasingTrace n (word i),fun i => ⟨by simp [erasingTrace],
    erasingAllowed n h _⟩,funext fun i => sameEvidence n (word i)⟩

/-- Recover a state in the unwrapped model when the applied kick is known.
The three modes (sum, weak link, side difference) are triangular. -/
def undoDelay (b d : State) : State :=
  let m := mass b - mass d
  let z := (10/3)*(b.z-d.z)-m
  let gap := (10/7)*((b.x-d.x)-(b.y-d.y))
  ⟨z,(m-z+gap)/2,(m-z-gap)/2⟩

theorem undoStep (a d : State) : undoDelay (noisy (3/5) a d) d = a := by
  cases a
  simp only [undoDelay,noisy,step,midpoint,left,right,mass,State.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem redoStep (b d : State) : noisy (3/5) (undoDelay b d) d = b := by
  cases b
  simp only [undoDelay,noisy,step,midpoint,left,right,mass,State.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem loggedRecovery (a : State) (ds : List State) :
    ds.foldr (fun d b => undoDelay b d) (delay a ds) = a := by
  induction ds generalizing a with
  | nil => rfl
  | cons d ds ih =>
    change undoDelay (ds.foldr _ (delay (noisy (3/5) a d) ds)) d = a
    rw [ih,undoStep]

/-- A scalar accumulator driven only by the kicks. -/
def offset (ds : List State) : ℝ :=
  ds.foldl (fun h d => 7/10*h + (d.x-d.y)) 0

def amplitude (n : ℕ) : ℝ := (7/10)^n * (2/21)
def stripe (u : ℝ) : Bool := decide (⌊u⌋ % 2 = 0)
def tag (ds : List State) : Bool := stripe (offset ds / (2*amplitude ds.length))
def readTag (n : ℕ) (a : State) (t : Bool) : Bool :=
  decide (stripe ((a.x-a.y+amplitude n)/(2*amplitude n)) ≠ t)

theorem gapFormula (a : State) (ds : List State) :
    (delay a ds).x - (delay a ds).y =
      offset ds + (7/10:ℝ)^ds.length*(a.x-a.y) := by
  induction ds using List.reverseRecOn with
  | nil => simp [delay,offset]
  | append_singleton xs d ih =>
    simp only [delay,offset,List.foldl_append,List.foldl_cons,List.foldl_nil,
      List.length_append,List.length_cons,List.length_nil,pow_succ,noisy,
      step,midpoint,left,right] at ih ⊢
    linarith

theorem stripeFlip (u : ℝ) : stripe (u+1) ≠ stripe u := by
  unfold stripe
  rw [Int.floor_add_one]
  simp only [ne_eq,decide_eq_decide]
  omega

theorem tagRecovery (bit : Bool) (ds : List State) :
    readTag ds.length (delay (seed bit) ds) (tag ds) = bit := by
  have p : 0 < amplitude ds.length := by unfold amplitude; positivity
  unfold readTag tag
  rw [gapFormula]
  cases bit
  · have g : (seed false).x - (seed false).y = -(2/21) := by
      norm_num [seed,seedL,left,start]
    rw [g,mul_neg]
    change decide (stripe ((offset ds + -amplitude ds.length + amplitude ds.length) /
      (2*amplitude ds.length)) ≠ _) = false
    simp
  · have g : (seed true).x - (seed true).y = 2/21 := by
      norm_num [seed,seedR,right,start]
    rw [g]
    have f : (offset ds + amplitude ds.length + amplitude ds.length) /
        (2*amplitude ds.length) = offset ds / (2*amplitude ds.length) + 1 := by
      field_simp
      ring
    apply decide_eq_true
    exact f.symm ▸ stripeFlip (offset ds / (2*amplitude ds.length))

/-- Even a central encoder with access to all kick histories and all sites
must distinguish every word on the common-evidence family. -/
theorem sideCapacity {ι C : Type} [Fintype ι] [Fintype C]
    (n : ℕ) (h : delayRadius n ≤ ε)
    (encode : (ι → List State) → C)
    (decode : (ι → (ℕ → ℝ) × State) → C → (ι → Bool))
    (correct : ∀ (w : ι → Bool) (ds : ι → List State),
      (∀ i, (ds i).length = n+1 ∧ admissible (seed (w i)) ε (ds i)) →
      decode (fun i => evidence (seed (w i)) (ds i)) (encode ds) = w) :
    2 ^ Fintype.card ι ≤ Fintype.card C := by
  classical
  choose traces ok common using (wordErasure (ι := ι) n h)
  have inv : Function.LeftInverse (decode (fun _ => erased)) (encode ∘ traces) := by
    intro w
    have b := correct w (traces w) (ok w)
    rw [common w] at b
    exact b
  simpa using Fintype.card_le_of_injective _ inv.injective

/-- In units of twice the remaining amplitude, the two ideal readouts
are u and u+1. The side encoder sees only u. -/
def robustOn (S : Set ℝ) (δ : ℝ) {C : Type} (enc : ℝ → C)
    (dec : ℝ → C → Bool) :=
  ∀ u ∈ S, ∀ y : ℝ, (|y-u| < δ → dec y (enc u) = false) ∧
    (|y-(u+1)| < δ → dec y (enc u) = true)

private theorem chainUnit {C : Type} {δ : ℝ} (p : 0 < δ) (enc : ℝ → C)
    (localEq : ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
      |v-u| < δ → enc u = enc v) : enc 0 = enc 1 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/δ)
  have N : 0 < (n : ℝ) := lt_trans (by positivity) hn
  have small : 1/(n:ℝ) < δ := (div_lt_iff₀ N).mpr (by linarith [(div_lt_iff₀ p).mp hn])
  have chain (k : ℕ) (hk : k ≤ n) : enc 0 = enc (k/(n:ℝ)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      refine (ih (by omega)).trans ?_
      have l : (k:ℝ)+1 ≤ n := by exact_mod_cast hk
      rw [Nat.cast_succ]
      apply localEq _ _ (by positivity) ((div_le_one N).mpr (by linarith))
        (by positivity) ((div_le_one N).mpr l)
      rw [← sub_div,show (k:ℝ)+1-k = 1 by ring,abs_of_pos (by positivity)]
      exact small
  have h := chain n le_rfl
  rw [div_self N.ne'] at h
  exact h

theorem twoFragile {δ : ℝ} (p : 0 < δ) (enc : ℝ → Bool) (dec : ℝ → Bool → Bool) :
    ¬ robustOn (Set.Icc 0 2) δ enc dec := by
  intro H
  have diff (u v : ℝ) (a : u ∈ Set.Icc 0 2) (b : v ∈ Set.Icc 0 2)
      (d : |u+1-v| < δ) : enc u ≠ enc v := by
    intro t
    have i := (H u a (u+1)).2 (by simpa using p)
    rw [t,(H v b (u+1)).1 d] at i
    contradiction
  have localEq (u v : ℝ) (a : 0 ≤ u) (b : u ≤ 1) (c : 0 ≤ v) (d : v ≤ 1)
      (l : |v-u| < δ) : enc u = enc v := by
    have i := diff u (u+1) ⟨a,by linarith⟩ ⟨by linarith,by linarith⟩ (by simpa using p)
    have j := diff v (u+1) ⟨c,by linarith⟩ ⟨by linarith,by linarith⟩
      (by rwa [show v+1-(u+1) = v-u by ring])
    cases h : enc (u+1) <;> simp [h] at i j <;> simp [i,j]
  have h := chainUnit p enc localEq
  exact diff 0 1 (by norm_num) (by norm_num) (by simpa using p) h

def trit (u : ℝ) : Fin 3 := ⟨(⌊3*u/2⌋ % 3).toNat, by omega⟩
def readTrit (y : ℝ) (t : Fin 3) : Bool := !(stripe (y+1/6-2*t.val/3))

theorem threeRobust : robustOn Set.univ (1/6) trit readTrit := by
  intro u _ y
  let k := ⌊3*u/2⌋
  have l : (k:ℝ) ≤ 3*u/2 := Int.floor_le _
  have h : 3*u/2 < (k:ℝ)+1 := Int.lt_floor_add_one _
  have eq : (k:ℝ) = 3*((k/3 : ℤ):ℝ) + (trit u).val := by
    have e : k = 3*(k/3) + ((trit u).val : ℤ) := by unfold trit; dsimp [k]; omega
    exact_mod_cast e
  constructor
  · intro d
    rw [abs_lt] at d
    have f : ⌊y+1/6-2*(trit u).val/3⌋ = 2*(k/3) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    unfold readTrit stripe
    rw [f]
    simp
  · intro d
    rw [abs_lt] at d
    have f : ⌊y+1/6-2*(trit u).val/3⌋ = 2*(k/3)+1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    unfold readTrit stripe
    rw [f]
    simp

theorem tritLimit {δ : ℝ} (p : 1/6 < δ) (enc : ℝ → Fin 3)
    (dec : ℝ → Fin 3 → Bool) : ¬ robustOn (Set.Icc 0 2) δ enc dec := by
  intro H
  have diff (u v : ℝ) (a : u ∈ Set.Icc 0 2) (b : v ∈ Set.Icc 0 2)
      (d : |u+1-v| < 2*δ) : enc u ≠ enc v := by
    intro t
    rw [abs_lt] at d
    have i := (H u a ((u+1+v)/2)).2 (by rw [abs_lt]; constructor <;> linarith)
    have j := (H v b ((u+1+v)/2)).1 (by rw [abs_lt]; constructor <;> linarith)
    rw [t,j] at i
    contradiction
  have close : 0 < 2*δ-1/3 := by linarith
  have same : enc (2/3*0) = enc (2/3*1) := by
    apply chainUnit close (fun t => enc (2/3*t))
    intro u v a b c d h
    rw [abs_lt] at h
    let x := 2/3*u
    let y := 2/3*v
    have X : x ∈ Set.Icc 0 2 := by unfold x; constructor <;> linarith
    have Y : y ∈ Set.Icc 0 2 := by unfold y; constructor <;> linarith
    have B : x+2/3 ∈ Set.Icc 0 2 := by unfold x; constructor <;> linarith
    have C : x+4/3 ∈ Set.Icc 0 2 := by unfold x; constructor <;> linarith
    have i := diff _ _ X B (by rw [abs_lt]; constructor <;> linarith)
    have j := diff _ _ X C (by rw [abs_lt]; constructor <;> linarith)
    have k := diff _ _ B C (by rw [abs_lt]; constructor <;> linarith)
    have l := diff _ _ Y B (by rw [abs_lt]; unfold x y; constructor <;> linarith)
    have m := diff _ _ Y C (by rw [abs_lt]; unfold x y; constructor <;> linarith)
    change enc x = enc y
    omega
  exact diff _ _ (by norm_num) (by norm_num) (by rw [abs_lt]; constructor <;> linarith) same

theorem normalizedGap (b : Bool) (ds : List State) :
    let a := delay (seed b) ds
    (a.x-a.y+amplitude ds.length)/(2*amplitude ds.length) =
      offset ds/(2*amplitude ds.length) + if b then 1 else 0 := by
  dsimp only
  rw [gapFormula]
  have p : 0 < (7/10:ℝ)^ds.length := by positivity
  cases b <;> norm_num [amplitude,seed,seedL,seedR,left,right,start]; field_simp; ring

/-- The entire interval used in the impossibility proofs is reachable
with eight waits, seven zero kicks and one side-only kick. -/
theorem offsetRange (u : ℝ) (h : u ∈ Set.Icc 0 2) :
    ∃ ds : List State, ds.length = 8 ∧ (∀ b, admissible (seed b) (1/30) ds) ∧
      offset ds / (2*amplitude ds.length) = u := by
  let d := drift (amplitude 8*u)
  let ds := List.replicate 7 (drift 0) ++ [d]
  have z : kick (1/30) (drift 0) := by norm_num [kick,drift,mass]
  have k : kick (1/30) d := by
    obtain ⟨l,r⟩ := h
    simp only [kick,d,drift,mass,abs_le,amplitude]
    refine ⟨?_,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
  have v : valid (1/30) ds := by
    intro t ht
    simp [ds] at ht
    rcases ht with rfl | rfl
    · exact z
    · exact k
  refine ⟨ds,by simp [ds],?_,?_⟩
  · intro b
    refine ⟨v,?_⟩
    intro j
    have r : ready (seed b) := by
      cases b <;> norm_num [seed,ready,interior,mass,seedL,seedR,left,right,start]
    exact (delayReady r le_rfl (ds := ds.take j)
      (fun t ht => v t (List.mem_of_mem_take ht))).2.1
  · norm_num [offset,ds,d,drift,amplitude,List.replicate_succ]
    ring

/-- Finite side alphabet for the normalized delayed readout. -/
def labelRadius (m : ℕ) : ℝ := 1/2 - 1/(m:ℝ)

def residue (m : ℕ) (p : 2 ≤ m) (u : ℝ) : Fin m :=
  let k := ⌊(m:ℝ)*u/2⌋
  ⟨(k % (m:ℤ)).toNat, by
    have h : 0 < (m:ℤ) := by omega
    have l := Int.emod_nonneg k h.ne'
    have b := Int.emod_lt_of_pos k h
    omega⟩

def fromResidue {m : ℕ} (y : ℝ) (t : Fin m) : Bool :=
  !(stripe (y + labelRadius m - 2*t.val/(m:ℝ)))

theorem residueWorks (m : ℕ) (p : 2 ≤ m) :
    robustOn Set.univ (labelRadius m) (residue m p) fromResidue := by
  intro u _ y
  let k := ⌊(m:ℝ)*u/2⌋
  let j := residue m p u
  let q := k / (m:ℤ)
  have P : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have K : k = (j.val:ℤ) + m*q := by
    have l := Int.emod_nonneg k (show (m:ℤ) ≠ 0 by omega)
    change k = ((k % (m:ℤ)).toNat:ℤ) + m*(k / (m:ℤ))
    rw [Int.toNat_of_nonneg l,Int.emod_add_mul_ediv]
  have E : (k:ℝ) = (j.val:ℝ) + m*(q:ℝ) := by exact_mod_cast K
  have L : (k:ℝ) ≤ m*u/2 := Int.floor_le _
  have U : m*u/2 < (k:ℝ)+1 := Int.lt_floor_add_one _
  have a : 2*(q:ℝ) ≤ u - 2*j.val/(m:ℝ) := by
    rw [le_sub_comm,div_le_iff₀ P]
    linarith
  have b : u - 2*j.val/(m:ℝ) < 2*(q:ℝ)+2/(m:ℝ) := by
    rw [sub_lt_iff_lt_add,add_assoc,← add_div,← sub_lt_iff_lt_add',lt_div_iff₀ P]
    linarith
  have z : 2/(m:ℝ) = 2*(1/(m:ℝ)) := by ring
  rw [z] at b
  constructor
  · intro d
    rw [abs_lt] at d
    have f : ⌊y + labelRadius m - 2*j.val/(m:ℝ)⌋ = 2*q := by
      rw [Int.floor_eq_iff]
      push_cast
      unfold labelRadius at *
      constructor <;> linarith
    change (!stripe (y + labelRadius m - 2*j.val/(m:ℝ))) = false
    unfold stripe
    rw [f]
    simp
  · intro d
    rw [abs_lt] at d
    have f : ⌊y + labelRadius m - 2*j.val/(m:ℝ)⌋ = 2*q+1 := by
      rw [Int.floor_eq_iff]
      push_cast
      unfold labelRadius at *
      constructor <;> linarith
    change (!stripe (y + labelRadius m - 2*j.val/(m:ℝ))) = true
    unfold stripe
    rw [f]
    simp

/-- A sliding grid of m offsets forces every label to be used. Above
the claimed radius the first point can move without changing its label. -/
theorem labelLimit {m : ℕ} (p : 2 ≤ m) {δ : ℝ} (enc : ℝ → Fin m)
    (dec : ℝ → Fin m → Bool) (H : robustOn (Set.Icc 0 2) δ enc dec) :
    δ ≤ labelRadius m := by
  by_contra! big
  let w : ℝ := 2/(m:ℝ)
  have M : 2 ≤ (m:ℝ) := by exact_mod_cast p
  have P : 0 < (m:ℝ) := by linarith
  have W : 0 < w := by unfold w; positivity
  have T : w*m = 2 := div_mul_cancel₀ _ P.ne'
  have U : w ≤ 1 := (div_le_one P).mpr M
  have R : 0 < 2*δ-1+w := by
    unfold labelRadius at big
    have : w = 2*(1/(m:ℝ)) := by unfold w; ring
    linarith
  have diff (u v : ℝ) (a : u ∈ Set.Icc 0 2) (b : v ∈ Set.Icc 0 2)
      (d : |u+1-v| < 2*δ) : enc u ≠ enc v := by
    intro t
    rw [abs_lt] at d
    have i := (H u a ((u+1+v)/2)).2 (by rw [abs_lt]; constructor <;> linarith)
    have j := (H v b ((u+1+v)/2)).1 (by rw [abs_lt]; constructor <;> linarith)
    rw [t,j] at i
    contradiction
  have apart (u v : ℝ) (a : u ∈ Set.Icc 0 2) (b : v ∈ Set.Icc 0 2)
      (d : w ≤ v-u) (g : v-u ≤ 2-w) : enc u ≠ enc v :=
    diff _ _ a b (by rw [abs_lt]; constructor <;> linarith)
  have same : enc (w*0) = enc (w*1) := by
    apply chainUnit R (fun t => enc (w*t))
    intro x y l h a b close
    let grid := fun i : Fin m => w*x+w*i.val
    have bounds (i : Fin m) : w*x ≤ grid i ∧ grid i ≤ w*x+2-w := by
      have t : (i.val:ℝ)+1 ≤ m := by exact_mod_cast i.isLt
      unfold grid
      constructor <;> linarith [mul_le_mul_of_nonneg_left t W.le,
        mul_nonneg W.le (Nat.cast_nonneg (α := ℝ) i.val)]
    have X : 0 ≤ w*x ∧ w*x ≤ w := ⟨mul_nonneg W.le l,mul_le_of_le_one_right W.le h⟩
    have Y : 0 ≤ w*y ∧ w*y ≤ w := ⟨mul_nonneg W.le a,mul_le_of_le_one_right W.le b⟩
    have inside (i : Fin m) : grid i ∈ Set.Icc 0 2 := by
      constructor <;> linarith [bounds i]
    have dist (i j : Fin m) (ij : i < j) : w ≤ grid j - grid i := by
      have t : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from ij)
      unfold grid
      linarith [mul_le_mul_of_nonneg_left t W.le]
    have sep (i j : Fin m) (ij : i < j) : enc (grid i) ≠ enc (grid j) :=
      apart _ _ (inside i) (inside j) (dist i j ij) (by linarith [bounds i,bounds j])
    have inj : Function.Injective (fun i => enc (grid i)) := by
      intro i j eq
      rcases lt_trichotomy i j with lt|eq'|gt
      · exact (sep i j lt eq).elim
      · exact eq'
      · exact (sep j i gt eq.symm).elim
    obtain ⟨i,eq⟩ := Finite.surjective_of_injective inj (enc (w*y))
    change enc (grid i) = enc (w*y) at eq
    let z : Fin m := ⟨0,by omega⟩
    have Z : grid z = w*x := by simp [grid,z]
    by_cases iz : i = z
    · rwa [iz,Z] at eq
    have lt : z < i := by
      change 0 < i.val
      by_contra! bad
      apply iz
      apply Fin.ext
      change i.val = 0
      omega
    have D := dist z i lt
    have B := bounds i
    have small := lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg (y-x)) U) close
    rw [← abs_of_pos W,← abs_mul,abs_lt,abs_of_pos W] at small
    exact (diff _ _ ⟨Y.1,by linarith⟩ (inside i)
      (by rw [abs_lt]; constructor <;> linarith) eq.symm).elim
  simp only [mul_zero,mul_one] at same
  exact apart 0 w (by norm_num) ⟨W.le,by linarith⟩ (by linarith) (by linarith) same

/-- Environmental estimate v has closed error α. Final reading y has
open error β. Neither observer receives the other's real-valued input. -/
def jointRead {C : Type} (α β : ℝ) (enc : ℝ → C) (dec : ℝ → C → Bool) :=
  ∀ u v : ℝ, |v-u| ≤ α → ∀ y : ℝ,
    (|y-u| < β → dec y (enc v) = false) ∧
    (|y-(u+1)| < β → dec y (enc v) = true)

theorem jointIff {C : Type} {α β : ℝ} (a : 0 ≤ α) (b : 0 < β)
    (enc : ℝ → C) (dec : ℝ → C → Bool) :
    jointRead α β enc dec ↔ robustOn Set.univ (α+β) enc dec := by
  have split (x v : ℝ) (h : |x-v| < α+β) :
      ∃ u : ℝ, |v-u| ≤ α ∧ |x-u| < β := by
    rw [abs_lt] at h
    by_cases l : x < v-α
    · exact ⟨v-α,abs_le.mpr ⟨by linarith,by linarith⟩,
        abs_lt.mpr ⟨by linarith,by linarith⟩⟩
    by_cases r : v+α < x
    · exact ⟨v+α,abs_le.mpr ⟨by linarith,by linarith⟩,
        abs_lt.mpr ⟨by linarith,by linarith⟩⟩
    exact ⟨x,abs_le.mpr ⟨by linarith,by linarith⟩,by simpa using b⟩
  constructor
  · intro H v _ y
    constructor
    · intro h
      obtain ⟨u,i,j⟩ := split y v h
      exact (H u v i y).1 j
    · intro h
      obtain ⟨u,i,j⟩ := split (y-1) v (by rwa [show y-1-v = y-(v+1) by ring])
      exact (H u v i y).2 (by rwa [show y-(u+1) = y-1-u by ring])
  · intro H u v l y
    rw [abs_le] at l
    constructor
    · intro h
      rw [abs_lt] at h
      exact (H v trivial y).1 (abs_lt.mpr ⟨by linarith,by linarith⟩)
    · intro h
      rw [abs_lt] at h
      exact (H v trivial y).2 (abs_lt.mpr ⟨by linarith,by linarith⟩)

theorem labelLaw {m : ℕ} (p : 2 ≤ m) {α β : ℝ} (a : 0 ≤ α) (b : 0 < β) :
    (∃ enc : ℝ → Fin m, ∃ dec : ℝ → Fin m → Bool, jointRead α β enc dec) ↔
      α+β ≤ labelRadius m := by
  constructor
  · rintro ⟨enc,dec,h⟩
    have H := (jointIff a b enc dec).mp h
    exact labelLimit p enc dec (fun u _ => H u trivial)
  · intro h
    refine ⟨residue m p,fromResidue,(jointIff a b _ _).mpr ?_⟩
    intro v t y
    have H := residueWorks m p v t y
    exact ⟨fun i => H.1 (i.trans_le h),fun i => H.2 (i.trans_le h)⟩

/-- Joint readout. In a 7 by 7 periodic array, label k covers a
three-by-three block anchored at (k,2k). -/
def slot7 (x : ℝ) := residue 7 (by decide) x
def covers7 (i j k : Fin 7) : Prop :=
  ((i.val:ℤ)-k.val)%7 < 3 ∧ ((j.val:ℤ)-2*k.val)%7 < 3

theorem coverSeven (i j : Fin 7) : ∃ k : Fin 7, covers7 i j k := by
  revert i j
  unfold covers7
  decide

def pairLabel (x y : ℝ) : Fin 7 :=
  Classical.choose (coverSeven (slot7 x) (slot7 y))

def window7 (v : ℝ) (k : ℕ) := (⌊7*v/2⌋ - (k:ℤ)) % 7 < 3

theorem pairWindows (x y : ℝ) :
    window7 x (pairLabel x y).val ∧ window7 y (2*(pairLabel x y).val) := by
  have h : covers7 (slot7 x) (slot7 y) (pairLabel x y) :=
    Classical.choose_spec (coverSeven (slot7 x) (slot7 y))
  unfold covers7 slot7 residue at h
  unfold window7
  simp only [Nat.cast_ofNat,Nat.cast_mul,Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (7:ℤ) ≠ 0))] at h ⊢
  omega

def read7 (k : ℕ) (z : ℝ) := !(stripe (z+1/14-2*k/7))

theorem windowCorrect {v z : ℝ} {k : ℕ} (w : window7 v k)
    (bit : Bool) (e : |z-(v+if bit then 1 else 0)| < 1/14) :
    read7 k z = bit := by
  let i := ⌊7*v/2⌋
  let t := (i-(k:ℤ))/7
  have L : (i:ℝ) ≤ 7*v/2 := Int.floor_le _
  have U : 7*v/2 < (i:ℝ)+1 := Int.lt_floor_add_one _
  unfold window7 at w
  have lo : 7*t + k ≤ i := by unfold t i; omega
  have hi : i ≤ 7*t + k + 2 := by unfold t i; omega
  have l : 7*(t:ℝ)+k ≤ (i:ℝ) := by exact_mod_cast lo
  have h : (i:ℝ) ≤ 7*(t:ℝ)+k+2 := by exact_mod_cast hi
  rw [abs_lt] at e
  cases bit
  · simp only [Bool.false_eq_true,ite_false] at e
    have f : ⌊z+1/14-2*k/7⌋ = 2*t := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    unfold read7 stripe
    rw [f]
    simp
  · simp only [ite_true] at e
    have f : ⌊z+1/14-2*k/7⌋ = 2*t+1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    unfold read7 stripe
    rw [f]
    simp

theorem sharedSeven (x y z w : ℝ) (a b : Bool)
    (u : |z-(x+if a then 1 else 0)| < 1/14)
    (v : |w-(y+if b then 1 else 0)| < 1/14) :
    let k := pairLabel x y
    (read7 k.val z,read7 (2*k.val) w) = (a,b) := by
  obtain ⟨i,j⟩ := pairWindows x y
  exact Prod.ext (windowCorrect i a u) (windowCorrect j b v)

/-- One common label is broadcast to all sites. Each site sees only its
own scalar reading in addition to the label. -/
def localRead {n : ℕ} {C : Type} (δ : ℝ) (enc : (Fin n → ℝ) → C)
    (dec : Fin n → ℝ → C → Bool) :=
  ∀ (v : Fin n → ℝ) (i : Fin n) (z : ℝ) (b : Bool),
    |z-(v i + if b then 1 else 0)| < δ → dec i z (enc v) = b

private theorem rowGrowth {C : Type} [Fintype C] {δ : ℝ} (d : 0 < δ)
    (S : ℝ → Finset C) {k : ℕ} (p : 0 < k) (lo : ∀ u, k ≤ (S u).card)
    (sep : ∀ u v, |u+1-v| < δ → Disjoint (S u) (S v)) :
    2*k+1 ≤ Fintype.card C := by
  classical
  by_contra! small
  have same (u v : ℝ) (h : |v-u| < δ) : S u = S v := by
    have eq (x : ℝ) (b : |x+1-(u+1)| < δ) : S x = (S (u+1))ᶜ := by
      apply Finset.eq_of_subset_of_card_le
      · intro t ht
        exact Finset.mem_compl.mpr (Finset.disjoint_left.mp (sep _ _ b) ht)
      · rw [Finset.card_compl]
        have l := lo (u+1)
        have r := lo x
        omega
    exact (eq u (by simpa using d)).trans (eq v (by simpa using h)).symm
  have t := chainUnit d S (fun u v _ _ _ _ => same u v)
  have bad := sep 0 1 (by simpa using d)
  rw [← t] at bad
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (p.trans_le (lo 0))
  exact Finset.disjoint_left.mp bad hi hi

theorem broadcastLower {δ : ℝ} (d : 0 < δ) (n : ℕ) {C : Type} [Fintype C]
    (enc : (Fin n → ℝ) → C) (dec : Fin n → ℝ → C → Bool)
    (H : localRead δ enc dec) : 2^(n+1) ≤ Fintype.card C + 1 := by
  classical
  induction n generalizing C with
  | zero =>
    have : Nonempty C := ⟨enc (fun _ => 0)⟩
    have t := Fintype.card_pos (α := C)
    norm_num
    omega
  | succ n ih =>
    let S (x : ℝ) := Finset.univ.filter (fun c : C =>
      ∃ v : Fin n → ℝ, enc (Fin.cons x v) = c)
    have lo (x : ℝ) : 2^(n+1)-1 ≤ (S x).card := by
      let E : (Fin n → ℝ) → ↥(S x) := fun v =>
        ⟨enc (Fin.cons x v),Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,rfl⟩⟩
      let D : Fin n → ℝ → ↥(S x) → Bool := fun i z c => dec i.succ z c.val
      have R : localRead δ E D := by
        intro v i z b h
        exact H (Fin.cons x v) i.succ z b (by simpa using h)
      have b := ih E D R
      rw [Fintype.card_coe] at b
      omega
    have sep (u v : ℝ) (h : |u+1-v| < δ) : Disjoint (S u) (S v) := by
      apply Finset.disjoint_left.mpr
      intro t ht jt
      obtain ⟨x,hx⟩ := (Finset.mem_filter.mp ht).2
      obtain ⟨y,hy⟩ := (Finset.mem_filter.mp jt).2
      have A := H (Fin.cons u x) 0 (u+1) true (by simpa using d)
      have B := H (Fin.cons v y) 0 (u+1) false (by simpa using h)
      rw [hx,← hy,B] at A
      contradiction
    have p : 0 < 2^(n+1)-1 := by
      have g : 0 < 2^n := by positivity
      rw [pow_succ]
      omega
    have b := rowGrowth d S p lo sep
    rw [pow_succ _ (n+1)]
    omega

theorem broadcastSeven : ∃ enc : (Fin 2 → ℝ) → Fin 7,
    ∃ dec : Fin 2 → ℝ → Fin 7 → Bool, localRead (1/14) enc dec := by
  refine ⟨fun v => pairLabel (v 0) (v 1),
    fun i z k => read7 (if i = 0 then k.val else 2*k.val) z,?_⟩
  intro v i z b h
  obtain ⟨l,r⟩ := pairWindows (v 0) (v 1)
  fin_cases i
  · exact windowCorrect l b h
  · exact windowCorrect r b h

/-- Fix the first estimate. Each row must support the second reader. -/
private theorem sevenCycle (A B C D E F G : Finset (Fin 7))
    (ab : Disjoint A B) (bc : Disjoint B C) (cd : Disjoint C D)
    (de : Disjoint D E) (ef : Disjoint E F) (fg : Disjoint F G) (ga : Disjoint G A) :
    A.card+B.card+C.card+D.card+E.card+F.card+G.card ≤ 21 := by
  classical
  let t (S : Finset (Fin 7)) (x : Fin 7) : ℕ := if x ∈ S then 1 else 0
  have pair {S T : Finset (Fin 7)} (h : Disjoint S T) (x : Fin 7) :
      t S x + t T x ≤ 1 := by
    have u : x ∈ S → x ∈ T → False := fun a b => Finset.disjoint_left.mp h a b
    unfold t
    split_ifs <;> first | omega | tauto
  have cap (x : Fin 7) :
      t A x + t B x + t C x + t D x + t E x + t F x + t G x ≤ 3 := by
    have i := pair ab x
    have j := pair bc x
    have k := pair cd x
    have l := pair de x
    have m := pair ef x
    have n := pair fg x
    have o := pair ga x
    omega
  have eq (S : Finset (Fin 7)) : ∑ x, t S x = S.card := by simp [t]
  have b := Finset.sum_le_sum (s := Finset.univ) (fun x _ => cap x)
  simpa only [Finset.sum_add_distrib,eq,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul] using b

theorem sevenLimit {δ : ℝ} (enc : (Fin 2 → ℝ) → Fin 7)
    (dec : Fin 2 → ℝ → Fin 7 → Bool) (H : localRead δ enc dec) : δ ≤ 1/14 := by
  classical
  by_contra! big
  let S (x : ℝ) := Finset.univ.filter (fun c : Fin 7 =>
    ∃ v : Fin 1 → ℝ, enc (Fin.cons x v) = c)
  have lo (x : ℝ) : 3 ≤ (S x).card := by
    let E : (Fin 1 → ℝ) → ↥(S x) := fun v =>
      ⟨enc (Fin.cons x v),Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,rfl⟩⟩
    let D : Fin 1 → ℝ → ↥(S x) → Bool := fun i z c => dec i.succ z c.val
    have R : localRead δ E D := by
      intro v i z b h
      exact H (Fin.cons x v) i.succ z b (by simpa using h)
    have b := broadcastLower (by linarith : 0 < δ) 1 E D R
    rw [Fintype.card_coe] at b
    omega
  have sep (u v : ℝ) (h : |u+1-v| < 2*δ) : Disjoint (S u) (S v) := by
    apply Finset.disjoint_left.mpr
    intro t ht jt
    obtain ⟨x,hx⟩ := (Finset.mem_filter.mp ht).2
    obtain ⟨y,hy⟩ := (Finset.mem_filter.mp jt).2
    rw [abs_lt] at h
    have A := H (Fin.cons u x) 0 ((u+1+v)/2) true (by
      simp only [Fin.cons_zero,ite_true,abs_lt]; constructor <;> linarith)
    have B := H (Fin.cons v y) 0 ((u+1+v)/2) false (by
      simp only [Fin.cons_zero,Bool.false_eq_true,ite_false,abs_lt]; constructor <;> linarith)
    rw [hx,← hy,B] at A
    contradiction
  have same (x y : ℝ) (a : |y-x| < 2*δ-1/7) : S x = S y := by
    rw [abs_lt] at a
    have U (v : ℝ) (l : |x+1-v| < 2*δ) (r : |y+1-v| < 2*δ) :
        Disjoint (S x ∪ S y) (S v) := Finset.disjoint_union_left.mpr ⟨sep _ _ l,sep _ _ r⟩
    have b := sevenCycle (S x ∪ S y) (S (x+6/7)) (S (x+12/7)) (S (x+4/7))
      (S (x+10/7)) (S (x+2/7)) (S (x+8/7))
      (by apply U <;> rw [abs_lt] <;> constructor <;> linarith)
      (by apply sep; rw [abs_lt]; constructor <;> linarith)
      (by apply Disjoint.symm; apply sep; rw [abs_lt]; constructor <;> linarith)
      (by apply sep; rw [abs_lt]; constructor <;> linarith)
      (by apply Disjoint.symm; apply sep; rw [abs_lt]; constructor <;> linarith)
      (by apply sep; rw [abs_lt]; constructor <;> linarith)
      (by apply Disjoint.symm; apply U <;> rw [abs_lt] <;> constructor <;> linarith)
    have c : (S x ∪ S y).card ≤ 3 := by
      linarith [lo (x+6/7),lo (x+12/7),lo (x+4/7),lo (x+10/7),lo (x+2/7),lo (x+8/7)]
    exact (Finset.eq_of_subset_of_card_le Finset.subset_union_left (c.trans (lo x))).trans
      (Finset.eq_of_subset_of_card_le Finset.subset_union_right (c.trans (lo y))).symm
  have t := chainUnit (by linarith : 0 < 2*δ-1/7) S (fun u v _ _ _ _ => same u v)
  have bad := sep 0 1 (by rw [abs_lt]; constructor <;> linarith)
  rw [← t] at bad
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (lo 0))
  exact Finset.disjoint_left.mp bad hi hi

/-- Two rows excluded by the same middle row can lose at most the
slack above twice the minimum row size. -/
private theorem hopLoss {C : Type} [Fintype C] [DecidableEq C] {k : ℕ}
    {A B D : Finset C} (ab : Disjoint A B) (db : Disjoint D B)
    (b : k ≤ B.card) (d : k ≤ D.card) :
    (A \ D).card ≤ Fintype.card C - 2*k := by
  have s : Disjoint (A \ D) (D ∪ B) := by
    apply Finset.disjoint_left.mpr
    intro t ht jt
    obtain ⟨a,u⟩ := Finset.mem_sdiff.mp ht
    exact (Finset.mem_union.mp jt).elim u (Finset.disjoint_left.mp ab a)
  have h := Finset.card_le_univ ((A \ D) ∪ (D ∪ B))
  rw [Finset.card_union_of_disjoint s,Finset.card_union_of_disjoint db] at h
  omega

private theorem longCycle {C : Type} [Fintype C] {k q : ℕ} (Q : 0 < q)
    (A : Finset C) (E O : ℕ → Finset C)
    (lo : ∀ i, k ≤ (E i).card) (hi : ∀ i, k ≤ (O i).card)
    (first : Disjoint A (O 0)) (last : Disjoint A (E q))
    (left : ∀ i, Disjoint (E i) (O i)) (right : ∀ i, Disjoint (E (i+1)) (O i)) :
    A.card ≤ q*(Fintype.card C - 2*k) := by
  classical
  let L := Fintype.card C - 2*k
  have bound (i : ℕ) : (A \ E (i+1)).card ≤ (i+1)*L := by
    induction i with
    | zero => simpa [L] using hopLoss first (right 0) (hi 0) (lo 1)
    | succ i ih =>
      have s : A \ E (i+1+1) ⊆ (A \ E (i+1)) ∪ (E (i+1) \ E (i+1+1)) := by
        intro t ht
        simp only [Finset.mem_sdiff,Finset.mem_union] at ht ⊢
        tauto
      have h := (Finset.card_le_card s).trans (Finset.card_union_le _ _)
      have r := hopLoss (left (i+1)) (right (i+1)) (hi (i+1)) (lo (i+1+1))
      rw [Nat.add_mul,one_mul]
      exact h.trans (Nat.add_le_add ih r)
  have h := bound (q-1)
  rw [Nat.sub_add_cancel Q,Finset.sdiff_eq_self_of_disjoint last] at h
  exact h

theorem cycleCost {C : Type} [Fintype C] {δ : ℝ} {q k : ℕ} (Q : 0 < q)
    (cost : 1/((q:ℝ)*2+1) < 2*δ) (S : ℝ → Finset C)
    (p : 0 < k) (lo : ∀ u, k ≤ (S u).card)
    (sep : ∀ u v, |u+1-v| < 2*δ → Disjoint (S u) (S v)) :
    k < q*(Fintype.card C - 2*k) := by
  classical
  let t := 1/((q:ℝ)*2+1)
  have T : 0 < t := by unfold t; positivity
  have R : 0 < 2*δ-t := by change t < 2*δ at cost; linarith
  have eq : ((q:ℝ)*2+1)*t = 1 := by unfold t; field_simp
  by_contra! small
  have same (x y : ℝ) (a : |y-x| < 2*δ-t) : S x = S y := by
    let E := fun j : ℕ => S (x + j*2*t)
    let O := fun j : ℕ => S (x + 1 + (j*2+1)*t)
    rw [abs_lt] at a
    have u : (S x ∪ S y).card ≤ k := by
      refine (longCycle Q _ E O (fun _ => lo _) (fun _ => lo _) ?_ ?_ ?_ ?_).trans small
      · apply Finset.disjoint_union_left.mpr
        constructor <;> unfold O <;> apply sep <;> rw [abs_lt] <;> push_cast <;>
          constructor <;> linarith
      · apply Finset.disjoint_union_left.mpr
        constructor <;> unfold E <;> apply sep <;> rw [abs_lt] <;> constructor <;> linarith
      · intro j
        unfold E O
        apply sep
        rw [abs_lt]
        constructor <;> linarith
      · intro j
        unfold E O
        apply sep
        rw [abs_lt]
        push_cast
        constructor <;> linarith
    exact (Finset.eq_of_subset_of_card_le Finset.subset_union_left (u.trans (lo x))).trans
      (Finset.eq_of_subset_of_card_le Finset.subset_union_right (u.trans (lo y))).symm
  have h := chainUnit R S (fun u v _ _ _ _ => same u v)
  have bad := sep 0 1 (by rw [abs_lt]; constructor <;> linarith)
  rw [← h] at bad
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (p.trans_le (lo 0))
  exact Finset.disjoint_left.mp bad hi hi

/-- Lower bound when the same positive tolerance must hold as n grows. -/
def fixedCost (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => 2*fixedCost q n + fixedCost q n / q + 1

theorem costBase (q n : ℕ) : 2^(n+1) ≤ fixedCost q n + 1 := by
  induction n with
  | zero => norm_num [fixedCost]
  | succ n ih => rw [fixedCost,pow_succ _ (n+1)]; generalize fixedCost q n / q = x; omega

theorem fixedLower {δ : ℝ} {q : ℕ} (Q : 0 < q)
    (cost : 1/((q:ℝ)*2+1) < 2*δ) (n : ℕ) {C : Type} [Fintype C]
    (enc : (Fin n → ℝ) → C) (dec : Fin n → ℝ → C → Bool)
    (H : localRead δ enc dec) : fixedCost q n ≤ Fintype.card C := by
  classical
  induction n generalizing C with
  | zero =>
    have : Nonempty C := ⟨enc (fun _ => 0)⟩
    exact Fintype.card_pos
  | succ n ih =>
    let S (x : ℝ) := Finset.univ.filter (fun c : C =>
      ∃ v : Fin n → ℝ, enc (Fin.cons x v) = c)
    have lo (x : ℝ) : fixedCost q n ≤ (S x).card := by
      let E : (Fin n → ℝ) → ↥(S x) := fun v =>
        ⟨enc (Fin.cons x v),Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,rfl⟩⟩
      let D : Fin n → ℝ → ↥(S x) → Bool := fun i z c => dec i.succ z c.val
      have R : localRead δ E D := by
        intro v i z b h
        exact H (Fin.cons x v) i.succ z b (by simpa using h)
      simpa using ih E D R
    have sep (u v : ℝ) (h : |u+1-v| < 2*δ) : Disjoint (S u) (S v) := by
      apply Finset.disjoint_left.mpr
      intro t ht jt
      obtain ⟨x,hx⟩ := (Finset.mem_filter.mp ht).2
      obtain ⟨y,hy⟩ := (Finset.mem_filter.mp jt).2
      rw [abs_lt] at h
      have A := H (Fin.cons u x) 0 ((u+1+v)/2) true (by
        simp only [Fin.cons_zero,ite_true,abs_lt]; constructor <;> linarith)
      have B := H (Fin.cons v y) 0 ((u+1+v)/2) false (by
        simp only [Fin.cons_zero,Bool.false_eq_true,ite_false,abs_lt]; constructor <;> linarith)
      rw [hx,← hy,B] at A
      contradiction
    have p : 0 < fixedCost q n := by
      have t := costBase q n
      have g : 0 < 2^n := by positivity
      rw [pow_succ] at t
      omega
    have b := cycleCost Q cost S p lo sep
    rw [Nat.mul_comm q] at b
    have j := (Nat.div_lt_iff_lt_mul Q).mpr b
    rw [fixedCost]
    generalize fixedCost q n / q = x at j ⊢
    omega

theorem minimumRadius {δ : ℝ} (n : ℕ) {C : Type} [Fintype C]
    (size : Fintype.card C + 1 = 2^(n+1+1))
    (enc : (Fin (n+1) → ℝ) → C) (dec : Fin (n+1) → ℝ → C → Bool)
    (H : localRead δ enc dec) : δ ≤ 1/(2*(Fintype.card C:ℝ)) := by
  by_contra! h
  let q : ℕ := 2^(n+1)-1
  have g : 0 < 2^n := by positivity
  have Q : 0 < q := by unfold q; rw [pow_succ]; omega
  have T : Fintype.card C = q*2+1 := by
    rw [pow_succ _ (n+1)] at size
    unfold q
    omega
  have K : 1/((q:ℝ)*2+1) < 2*δ := by
    rw [T] at h
    push_cast at h
    have r : 1/((q:ℝ)*2+1) = 2*(1/(2*((q:ℝ)*2+1))) := by field_simp
    linarith
  have b := fixedLower Q K _ enc dec H
  have a : q ≤ fixedCost q n := by
    have t := costBase q n
    exact Nat.sub_le_iff_le_add.mpr t
  have d : 1 ≤ fixedCost q n / q := (Nat.le_div_iff_mul_le Q).mpr (by simpa using a)
  rw [fixedCost] at b
  omega

theorem tenReaderFloor {C : Type} [Fintype C]
    (enc : (Fin 10 → ℝ) → C) (dec : Fin 10 → ℝ → C → Bool)
    (H : localRead (1/12) enc dec) : 7362 ≤ Fintype.card C := by
  have h := fixedLower (q := 3) (by decide) (by norm_num) 10 enc dec H
  exact h

end
end DeepThought.SlipSchedule
