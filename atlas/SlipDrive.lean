import SlipHandoff
namespace DeepThought.SlipDrive
open Finset SlipSwitch SlipGate SlipSignal SlipSpread
open SlipLift (X lift drag base shift region error miss)
open SlipHelpers (err)
open SlipThreshold (wind)
noncomputable section
variable {n : ℕ} [NeZero n] {a b : ℝ}

def δ (n : ℕ) : ℝ := 1/(4*n)
def cap (n : ℕ) : ℝ := 1/4 + (2*n-1)*(δ n)^2
def profile (o j : Sites n) : ℝ := if j=o then 1/2 else δ n
def energy (f : Sites n → ℝ) := ∑ j, (f j)^2
def force (P : Coupling (Sites n)) (f : Sites n → ℝ) (i : Sites n) :=
  2*f i - ∑ j, P.w i j*f j

theorem big (n : ℕ) [NeZero n] : 0 < SlipSpread.count (Sites n) := by
  have t : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  simp only [SlipSpread.count,Sites,Fintype.card_sum,Fintype.card_fin,Nat.cast_add]
  linarith

def net (n : ℕ) [NeZero n] := uniform (big n)
def One (f : Sites n → ℝ) :=
  (∀ j, 0 ≤ f j ∧ f j ≤ 1/2) ∧ energy f ≤ cap n ∧
  (∀ j, 0 ≤ force (net n) f j) ∧ ∃ i, ∀ j, j ≠ i → force (net n) f j = 0
def Two (f : Sites n → ℝ) :=
  (∀ j, 0 ≤ force (net n) f j) ∧ ∃ i k, ∀ j, j ≠ i → j ≠ k → force (net n) f j = 0

private theorem delta_bound (n : ℕ) [NeZero n] : 0 < δ n ∧ δ n ≤ 1/2 := by
  have t : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  unfold δ
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩

theorem one_profile (o : Sites n) : One (profile o) := by
  have g : ∑ j ∈ univ.erase o, profile o j = SlipSpread.count (Sites n)*δ n := by
    have e (i : Sites n) (hi : i ∈ univ.erase o) : profile o i = δ n := by
      simp [profile,(mem_erase.mp hi).1]
    rw [sum_congr rfl e,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ o),card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨o⟩),Nat.cast_one]
    rfl
  have d : SlipSpread.count (Sites n) = 2*(n:ℝ)-1 := by
    simp [SlipSpread.count,Sites,two_mul]
  have f (i : Sites n) : force (net n) (profile o) i =
      if i=o then 1-δ n else 0 := by
    have e (j : Sites n) (hj : j ∈ univ.erase i) :
        (net n).w i j * profile o j = (1/SlipSpread.count (Sites n))*profile o j := by
      simp [net,uniform,Ne.symm (mem_erase.mp hj).1]
    unfold force
    rw [← sum_erase_add univ _ (mem_univ i),(net n).diag,zero_mul,add_zero,
      sum_congr rfl e,← mul_sum,sum_erase_eq_sub (mem_univ i),
      ← sum_erase_add univ (profile o) (mem_univ o),g]
    have p := big n
    have np : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    have z : 2*(n:ℝ)*δ n = 1/2 := by unfold δ; field_simp; norm_num
    have t : SlipSpread.count (Sites n)*δ n + δ n = 1/2 := by rw [d]; linarith
    by_cases h : i=o
    · subst i; simp [profile]; field_simp
    · simp [profile,h]; field_simp; linarith
  obtain ⟨dp,ds⟩ := delta_bound n
  refine ⟨?_,?_,?_,o,?_⟩
  · intro i; unfold profile; split <;> constructor <;> linarith
  · have e (j : Sites n) (hj : j ∈ univ.erase o) : profile o j ^2 = δ n ^2 := by
      simp [profile,(mem_erase.mp hj).1]
    unfold energy cap
    rw [← sum_erase_add univ _ (mem_univ o),sum_congr rfl e,sum_const,nsmul_eq_mul,
      card_erase_of_mem (mem_univ o),card_univ,Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨o⟩),
      Nat.cast_one,show profile o o = 1/2 by simp [profile]]
    unfold SlipSpread.count at d
    linarith [congrArg (fun z => z*(δ n)^2) d]
  · intro j; rw [f]; split <;> linarith
  · intro j ne; simp [f,ne]

theorem zero_profile (n : ℕ) [NeZero n] : One (0 : Sites n → ℝ) := by
  have t : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  refine ⟨by intro j; simp,?_,by intro j; simp [force],Sum.inl 0,by intros; simp [force]⟩
  simp only [energy,Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,sum_const_zero,cap]
  exact add_nonneg (by norm_num) (mul_nonneg (by linarith) (sq_nonneg _))

def slot (k : ℤ) (r : ℝ) := shift k + (2*(k:ℝ)-1)*r
def mark (u : State n) (f : Sites n → ℝ) : X n :=
  (fun i => slot (u.1 i) (f (.inl i)), fun i => slot (u.2 i) (f (.inr i)))
def binary (u : State n) := ∀ i, (u.1 i = 0 ∨ u.1 i = 1) ∧ (u.2 i = 0 ∨ u.2 i = 1)

private theorem small (k : ℤ) (h : k=0 ∨ k=1) (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1/2) :
    err (slot k r) = r := by
  rcases h with e|e <;> subst k
  · rw [err,show wind (slot 0 r) = r by norm_num [wind,slot,shift]]
    rcases hr.2.eq_or_lt with e|e
    · rw [e]; norm_num [round_eq]
    rw [round_eq_zero_iff.mpr ⟨by linarith [hr.1],e⟩]; simpa using abs_of_nonneg hr.1
  · rw [err,show wind (slot 1 r) = 1-r by norm_num [wind,slot,shift]; ring]
    have eq : round (1-r) = 1 := by
      rw [round_eq,Int.floor_eq_iff]
      norm_num
      constructor <;> linarith [hr.1,hr.2]
    rw [eq]; push_cast; rw [show 1-r-1 = -r by ring,abs_neg,abs_of_nonneg hr.1]

omit [NeZero n] in
theorem read_mark {u : State n} (bin : binary u) (f : Sites n → ℝ)
    (bounds : ∀ j, 0 ≤ f j ∧ f j ≤ 1/2) : signal (mark u f) = f := by
  funext j
  cases j with
  | inl i => exact small _ (bin i).1 _ (bounds _)
  | inr i => exact small _ (bin i).2 _ (bounds _)

omit [NeZero n] in
theorem read_energy (x : X n) : energy (signal x) = error x := by
  unfold energy error
  rw [Fintype.sum_sum_type,sum_add_distrib]
  simp [signal,err,sq_abs,miss,wind]

def safe (n : ℕ) [NeZero n] (a b : ℝ) : Set (X n) :=
  {x | x ∈ region n a b (base n a b) (cap n) ∧ Two (signal x)}

private theorem mix {f g : Sites n → ℝ} (hf : One f) (hg : One g)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (e : p+q=1) :
    let h := p • f + q • g
    (∀ j, 0 ≤ h j ∧ h j ≤ 1/2) ∧ energy h ≤ cap n ∧ Two h := by
  let h := p • f + q • g
  have lin (i : Sites n) : force (net n) h i =
      p*force (net n) f i + q*force (net n) g i := by
    simp only [force,h,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have eq (j : Sites n) : (net n).w i j*(p*f j+q*g j) =
        p*((net n).w i j*f j)+q*((net n).w i j*g j) := by ring
    simp_rw [eq]
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    ring
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    have l := hf.1 j
    have r := hg.1 j
    change 0 ≤ p*f j+q*g j ∧ p*f j+q*g j ≤ 1/2
    exact ⟨add_nonneg (mul_nonneg hp l.1) (mul_nonneg hq r.1),
      by linarith [mul_le_mul_of_nonneg_left l.2 hp,mul_le_mul_of_nonneg_left r.2 hq]⟩
  · refine le_trans (b:=p*energy f+q*energy g) ?_ ?_
    · unfold energy
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro j _
      change (p*f j+q*g j)^2 ≤ _
      have sq := mul_nonneg (mul_nonneg hp hq) (sq_nonneg (f j-g j))
      rw [show p=1-q by linarith] at sq ⊢
      linarith
    · linarith [mul_le_mul_of_nonneg_left hf.2.1 hp,mul_le_mul_of_nonneg_left hg.2.1 hq,
        congrArg (fun z => z*cap n) e]
  · intro j
    change 0 ≤ force _ h j
    rw [lin]
    exact add_nonneg (mul_nonneg hp (hf.2.2.1 j)) (mul_nonneg hq (hg.2.2.1 j))
  · obtain ⟨i,fi⟩ := hf.2.2.2
    obtain ⟨k,gk⟩ := hg.2.2.2
    refine ⟨i,k,?_⟩
    intro j l r
    change force _ h j = 0
    rw [lin,fi j l,gk j r]; ring

theorem line_safe (ha : 0 ≤ a) (hb : 0 ≤ b) {u : State n} (bin : binary u)
    {f g : Sites n → ℝ} (hf : One f) (hg : One g)
    (df : drag a b (mark u f) ≤ base n a b) (dg : drag a b (mark u g) ≤ base n a b) :
    ∀ w, Path.segment (mark u f) (mark u g) w ∈ safe n a b := by
  intro w
  rw [Path.segment_apply,AffineMap.lineMap_apply_module]
  let p := 1-w.val
  let q := w.val
  have hp : 0 ≤ p := sub_nonneg.mpr w.property.2
  have hq : 0 ≤ q := w.property.1
  have e : p+q=1 := sub_add_cancel _ _
  have eq : p • mark u f + q • mark u g = mark u (p • f + q • g) := by
    ext j <;> simp [mark,slot,show p=1-q by linarith] <;> ring
  obtain ⟨l,m,r⟩ := mix hf hg hp hq e
  have s : signal (p • mark u f + q • mark u g) = p • f + q • g :=
    eq ▸ read_mark bin _ l
  refine ⟨⟨SlipLift.convex _ _ _ _ hp hq e ha hb df dg,?_⟩,?_⟩
  · rw [← read_energy,s]; exact m
  · rw [s]; exact r

theorem segment (ha : 0 ≤ a) (hb : 0 ≤ b) {u : State n} (bin : binary u)
    {f g : Sites n → ℝ} (hf : One f) (hg : One g)
    (df : drag a b (mark u f) ≤ base n a b) (dg : drag a b (mark u g) ≤ base n a b) :
    JoinedIn (safe n a b) (mark u f) (mark u g) := by
  refine ⟨Path.segment _ _,?_⟩
  exact line_safe ha hb bin hf hg df dg

def Matches (o j : Sites n) (k l : ℤ) :=
  (j=o ∧ k+l=1) ∨ (j≠o ∧ k=l)
def Touch (u v : State n) (o : Sites n) :=
  (∀ i, Matches o (.inl i) (u.1 i) (v.1 i)) ∧
  (∀ i, Matches o (.inr i) (u.2 i) (v.2 i))
def grey (n : ℕ) : X n := (fun _ => -1/6,fun _ => -1/6)

omit [NeZero n] in
private theorem blend {o j : Sites n} {k l : ℤ} (h : Matches o j k l) :
    slot k (profile o j) = (1-2*δ n)*(1/2*(shift k+shift l))+2*δ n*(-1/6) := by
  rcases h with ⟨e,t⟩|⟨e,t⟩
  · have u : l=1-k := by omega
    subst l; simp [slot,shift,profile,e]; ring
  · subst l; simp [slot,shift,profile,e]; ring

omit [NeZero n] in
theorem blend_mark {u v : State n} {o : Sites n} (h : Touch u v o) :
    mark u (profile o) =
    (1-2*δ n) • mid (center u) (center v) + (2*δ n) • grey n := by
  ext i
  · simpa [mark,mid,center,grey,lift,mul_add] using blend (h.1 i)
  · simpa [mark,mid,center,grey,lift,mul_add] using blend (h.2 i)

def Seen (a b : ℝ) (u : State n) := ∃ f, One f ∧
  JoinedIn (safe n a b) (center (start n)) (mark u f)

theorem contact (ha : 0 ≤ a) (hb : 0 ≤ b) {u v : State n} {o : Sites n}
    (touch : Touch u v o)
    (z : u.1 = v.1 ∨ u.2 = v.2)
    (one : norm2 (center u - center v) = 1)
    (budget : 2*(drag a b (center u) + drag a b (center v) -
      2*(base n a b + (b-3*a)/4)) ≤ a+5*b) : drag a b (mark u (profile o)) ≤ base n a b ∧
      mark v (profile o) = mark u (profile o) := by
  have d : drag a b (center u - center v) = a+5*b := by
    rw [axis _ ?_,one,mul_one]
    rcases z with l|l
    · left; intro i; simp [center,lift,l]
    · right; intro i; simp [center,lift,l]
  have mb : drag a b (mid (center u) (center v)) ≤ base n a b + b/4 := by
    linarith [midpoint (center u) (center v) a b]
  have ge : drag a b (grey n) = base n a b - n*(a+b)/2 := by
    simp [drag,grey,base]; ring
  have bound : drag a b (mark u (profile o)) ≤ base n a b := by
    rw [blend_mark touch]
    obtain ⟨dp,ds⟩ := delta_bound n
    have hp : 0 ≤ 1-2*δ n := by linarith
    have np : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    have nn : δ n * n = 1/4 := by unfold δ; field_simp
    refine (SlipLift.mix_drag _ _ _ _ hp (by positivity) (by ring) ha hb).trans ?_
    rw [ge]
    linarith only [mul_le_mul_of_nonneg_left mb hp,congrArg (fun z : ℝ => z*(a+b)) nn,
      mul_nonneg dp.le hb,ha]
  have rev {j : Sites n} {k l : ℤ} (h : Matches o j k l) : Matches o j l k := by
    unfold Matches at *; grind
  have back : Touch v u o := ⟨fun i => rev (touch.1 i),fun i => rev (touch.2 i)⟩
  have eq : mark v (profile o) = mark u (profile o) := by
    rw [blend_mark back, blend_mark touch,mid,mid,add_comm (center v)]
  exact ⟨bound,eq⟩

theorem crossStep (ha : 0 ≤ a) (hb : 0 ≤ b) {u v : State n} {o : Sites n}
    (p : Seen a b u) (bin : binary u) (touch : Touch u v o)
    (z : u.1 = v.1 ∨ u.2 = v.2)
    (one : norm2 (center u - center v) = 1)
    (budget : 2*(drag a b (center u) + drag a b (center v) -
      2*(base n a b + (b-3*a)/4)) ≤ a+5*b) : Seen a b v := by
  obtain ⟨bound,eq⟩ := contact ha hb touch z one budget
  obtain ⟨f,hf,path⟩ := p
  refine ⟨profile o,one_profile o,?_⟩
  rw [eq]
  exact path.trans (segment ha hb bin hf (one_profile o) path.mem.2.1.1 bound)

theorem binFront (n k m : ℕ) : binary (front n k m) := by
  intro i; simp only [front]; split_ifs <;> simp

omit [NeZero n] in
theorem tx (k m : ℕ) (hk : k < n) :
    Touch (front n k m) (front n (k+1) m) (.inl ⟨k,hk⟩) := by
  constructor
  · intro i; simp [Matches,front,Fin.ext_iff]; split_ifs <;> omega
  · intro i; simp [Matches,front]

omit [NeZero n] in
theorem ty (k m : ℕ) (hm : m < n) :
    Touch (front n k m) (front n k (m+1)) (.inr ⟨m,hm⟩) := by
  constructor
  · intro i; simp [Matches,front]
  · intro i; simp [Matches,front,Fin.ext_iff]; split_ifs <;> omega

omit [NeZero n] in
theorem mark_zero (u : State n) : mark u 0 = center u := by
  ext i <;> simp [mark,slot,center,lift]

private theorem depart (hn : 2 ≤ n) (ha : 0 ≤ a) (hb : a < 3*b)
    (k m : ℕ) (hk : k < n) (hm : m ≤ k) (ok : m < k ∨ m = 0)
    (gap : k ≤ m+1) (p : Seen a b (front n k m)) : Seen a b (front n (k+1) m) := by
  refine crossStep ha (by linarith) p (binFront _ _ _) (tx k m hk) (Or.inr rfl) (unitX k m hk) ?_
  rw [frontDrag hn hb k m (by omega) hm (by omega),
    frontDrag hn hb (k+1) m hk (by omega) (by omega)]
  push_cast
  have g : (k:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast gap
  linarith [mul_nonneg (by linarith : 0 ≤ b-a/3) (sub_nonneg.mpr g)]

private theorem arrive (hn : 2 ≤ n) (ha : 0 ≤ a) (hb : a < 3*b)
    (k m : ℕ) (hk : k ≤ n) (hm : m < k) (ok : m+1 < k ∨ k=n)
    (gap : k ≤ m+2) (p : Seen a b (front n k m)) : Seen a b (front n k (m+1)) := by
  refine crossStep ha (by linarith) p (binFront _ _ _) (ty k m (by omega)) (Or.inl rfl) (unitY k m (by omega)) ?_
  rw [frontDrag hn hb k m hk hm.le (by omega),
    frontDrag hn hb k (m+1) hk (by omega) (by omega)]
  push_cast
  have g : (k:ℝ) ≤ (m:ℝ)+2 := by exact_mod_cast gap
  linarith [mul_nonneg (by linarith : 0 ≤ b-a/3) (sub_nonneg.mpr g)]

theorem switch_two (hn : 2 ≤ n) (ha : 0 ≤ a) (hb : a < 3*b) :
    JoinedIn (safe n a b) (center (start n)) (center (finish n)) := by
  have bp : 0 ≤ b := by linarith
  have ep := SlipLift.endpoints a b n
  have walk (k : ℕ) (hk : k ≤ n) : Seen a b (front n k (k-1)) := by
    induction k with
    | zero =>
      rw [show front n 0 (0-1) = start n by simp [front,start]]
      refine ⟨0,zero_profile n,?_⟩
      have bin : binary (start n) := by intro i; simp [start]
      have d : drag a b (mark (start n) 0) ≤ base n a b := by rw [mark_zero]; exact ep.1.le
      simpa only [mark_zero] using segment ha bp bin (zero_profile n) (zero_profile n) d d
    | succ k ih =>
      have p := depart hn ha hb k (k-1) hk (by omega) (by omega) (by omega) (ih (by omega))
      cases k with
      | zero => exact p
      | succ k => exact arrive hn ha hb (k+2) k hk (by omega) (by omega) (by omega) p
  have last := arrive hn ha hb n (n-1) le_rfl (by omega) (by omega) (by omega) (walk n le_rfl)
  have endpt : front n n n = finish n := by ext i <;> simp [front,finish]
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n),endpt] at last
  obtain ⟨f,hf,p⟩ := last
  have bin : binary (finish n) := by intro i; simp [finish]
  have d : drag a b (mark (finish n) 0) ≤ base n a b := by rw [mark_zero]; exact ep.2.le
  apply p.trans
  simpa only [mark_zero] using segment ha bp bin hf (zero_profile n) p.mem.2.1.1 d
end
end DeepThought.SlipDrive
