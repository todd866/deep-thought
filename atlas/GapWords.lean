import Mathlib
namespace DeepThought.GapWords
open Finset
abbrev Word := List Bool

def words : ℕ → Finset Word
  | 0 => {[]}
  | 1 => {[true]}
  | n+2 => (words (n+1)).image (fun w => true :: w) ∪
    (words n).image (fun w => true :: false :: w)

def pool (n : ℕ) := words (n+2) ∪
  (words n).image (fun w => false :: (w ++ [true]))

private theorem split_word {n : ℕ} {w : Word} :
    w ∈ words (n+2) ↔ (∃ v ∈ words (n+1), true :: v = w) ∨
      (∃ v ∈ words n, true :: false :: v = w) := by
  rw [words, mem_union, mem_image, mem_image]

theorem starts (n : ℕ) (w : Word) (h : w ∈ words (n+1)) : w.head? = some true := by
  cases n with
  | zero => simp [words] at h; simp [h]
  | succ n =>
    rcases split_word.mp h with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> rfl

theorem count (n : ℕ) : (words n).card = Nat.fib (n+1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [words]
  | one => simp [words]
  | more n a b =>
    have dis : Disjoint ((words (n+1)).image (fun w => true :: w))
        ((words n).image (fun w => true :: false :: w)) := by
      rw [disjoint_left]
      intro w hw hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
      obtain ⟨y,_,ey⟩ := mem_image.mp hv
      have t := starts n x hx
      rw [← (List.cons.inj ey).2] at t
      simp at t
    rw [words, card_union_of_disjoint dis,
      card_image_of_injective _ (by intro x y e; simpa using e),
      card_image_of_injective _ (by intro x y e; simpa using e),
      a,b,Nat.fib_add_two (n:=n+1), Nat.add_comm]

theorem pool_count (n : ℕ) :
    (pool n).card = Nat.fib (n+3) + Nat.fib (n+1) := by
  have dis : Disjoint (words (n+2))
      ((words n).image (fun w => false :: (w ++ [true]))) := by
    rw [disjoint_left]
    intro w hw hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    have := starts (n+1) _ hw
    simp at this
  unfold pool
  rw [card_union_of_disjoint dis,
    card_image_of_injective _ (by intro x y e; exact List.append_cancel_right (List.cons.inj e).2),
    count,count]

private theorem length_word (n : ℕ) : ∀ w ∈ words n, w.length = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [words]
  | one => simp [words]
  | more n a b =>
    intro w h
    rcases split_word.mp h with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩
    · simp [b v hv]
    · simp [a v hv]

private theorem snoc (t : Word) (m : ℕ) (ht : t ∈ words m) (n : ℕ) :
    ∀ w ∈ words n, w ++ t ∈ words (n+m) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [words] using ht
  | one =>
    intro w h
    simp [words] at h
    subst w
    rw [Nat.add_comm]
    cases m with
    | zero => simp [words] at ht; simp [ht,words]
    | succ m => exact split_word.mpr (.inl ⟨t,ht,rfl⟩)
  | more n a b =>
    intro w h
    rw [show n+2+m = n+m+2 by omega]
    apply split_word.mpr
    rcases split_word.mp h with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩
    · exact .inl ⟨v ++ t, by rw [show n+m+1 = n+1+m by omega]; exact b v hv,rfl⟩
    · exact .inr ⟨v ++ t,a v hv,rfl⟩

theorem closed (n : ℕ) (w : Word) (hw : w ∈ pool n) : w.rotate 1 ∈ pool n := by
  rcases mem_union.mp hw with h|h
  · rcases split_word.mp h with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩
    · apply mem_union_left
      simpa [List.rotate_cons_succ] using snoc [true] 1 (by simp [words]) _ v hv
    · apply mem_union_right
      exact mem_image.mpr ⟨v,hv,by simp [List.rotate_cons_succ]⟩
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    apply mem_union_left
    simpa [List.rotate_cons_succ] using snoc [true,false] 2 (by simp [words]) n v hv

variable {X B : Type} (f : X → X) (read : X → Bool)
def scan : ℕ → X → Word
  | 0, _ => []
  | n+1, x => read x :: scan n (f x)

def Covers (m : ℕ) : Prop :=
  ∀ w ∈ words m, ∃ x, scan f read (m+1) x = w ++ [true]

private theorem last_bit (n : ℕ) (x : X) :
    scan f read (n+1) x = scan f read n x ++ [read (f^[n] x)] := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [scan,ih,scan,Function.iterate_succ_apply]; rfl

theorem required {n : ℕ} (h : Covers f read (n+2)) (w : Word) (hw : w ∈ pool n) :
    ∃ x, scan f read (n+2) x = w := by
  rcases mem_union.mp hw with a|a
  · obtain ⟨x,e⟩ := h w a
    rw [last_bit] at e
    refine ⟨x,List.append_inj_left e ?_⟩
    have l := congrArg List.length e
    simpa using l
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp a
    obtain ⟨x,e⟩ := h (true :: false :: v) (split_word.mpr (.inr ⟨v,hv,rfl⟩))
    rw [scan] at e
    exact ⟨f x,(List.cons.inj e).2⟩

theorem budget [Fintype B] {n : ℕ} (h : Covers f read (n+2))
    (code : X → B) (predict : ∀ x y, code x = code y →
      scan f read (n+2) x = scan f read (n+2) y) :
    Nat.fib (n+3) + Nat.fib (n+1) ≤ Fintype.card B := by
  have ex : ∀ w : ↥(pool n), ∃ x, scan f read (n+2) x = w.val :=
    fun w => required f read h w.val w.property
  choose pick hp using ex
  have inj : Function.Injective (fun w => code (pick w)) := by
    intro x y e
    exact Subtype.ext ((hp x).symm.trans ((predict _ _ e).trans (hp y)))
  simpa [pool_count] using Fintype.card_le_of_injective _ inj

theorem minimum [Fintype X] {n : ℕ} (h : Covers f read (n+2)) :
    Nat.fib (n+3) + Nat.fib (n+1) ≤ Fintype.card X :=
  budget f read h id (fun x y e => congrArg _ (show x = y from e))

noncomputable def cycle (n : ℕ) : Equiv.Perm ↥(pool n) :=
  let g : ↥(pool n) → ↥(pool n) := fun w => ⟨w.val.rotate 1,closed n _ w.property⟩
  Equiv.ofBijective g (Finite.injective_iff_bijective.mp
    (fun _ _ e => Subtype.ext (List.rotate_injective 1 (congrArg Subtype.val e))))

def lamp (n : ℕ) (w : ↥(pool n)) := w.val.headD false

private theorem scanPrefix (n : ℕ) (u v : Word) (x : ↥(pool n)) (h : x.val = u ++ v) :
    scan (cycle n) (lamp n) u.length x = u := by
  induction u generalizing x v with
  | nil => rfl
  | cons b u ih =>
    rw [List.length_cons, scan, ih (v ++ [b]) (cycle n x) (by
      change x.val.rotate 1 = _
      simp [h,List.rotate_cons_succ])]
    simp [lamp,h]

theorem attained (n : ℕ) : Covers (cycle n) (lamp n) (n+2) := by
  intro w hw
  let x : ↥(pool n) := ⟨w,mem_union_left _ hw⟩
  have l := length_word _ _ hw
  have e := scanPrefix n w [] x (by simp [x])
  rw [l] at e
  have rot (j : ℕ) : ((cycle n)^[j] x).val = w.rotate j := by
    induction j with
    | zero => simp [x]
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      change (((cycle n)^[j] x).val).rotate 1 = _
      rw [ih,List.rotate_rotate]
  refine ⟨x,?_⟩
  rw [last_bit,e]
  have ret : ((cycle n)^[n+2] x).val = w := by rw [rot,← l,List.rotate_length]
  have b := starts (n+1) w hw
  unfold lamp
  rw [ret]
  cases w <;> simp_all

variable [MetricSpace X]

-- Only the event samples on the witnessing trajectories need a margin.
def Safe (ε : ℝ) (m : ℕ) (x : X) : Prop := ∀ j < m, read (f^[j] x) = true →
  ∀ y, dist (f^[j] x) y < ε → read y = true

def Robust (ε : ℝ) (m : ℕ) : Prop :=
  ∀ w ∈ words m, ∃ x, scan f read (m+1) x = w ++ [true] ∧ Safe f read ε (m+1) x

private theorem sensitive {ε : ℝ} {m : ℕ} {x y : X}
    (sx : Safe f read ε m x) (sy : Safe f read ε m y)
    (near : ∀ j < m, dist (f^[j] x) (f^[j] y) < ε) :
    scan f read m x = scan f read m y := by
  induction m generalizing x y with
  | zero => rfl
  | succ m ih =>
    have e : read x = read y := by
      have a : read x = true → read y = true := fun hx => sx 0 (by omega) hx _ (near 0 (by omega))
      have b : read y = true → read x = true := fun hy =>
        sy 0 (by omega) hy _ (by rw [dist_comm]; exact near 0 (by omega))
      cases hx : read x <;> cases hy : read y <;> simp_all
    rw [scan,scan,e]
    congr 1
    apply ih
    · intro j u
      exact sx (j+1) (by omega)
    · intro j u
      exact sy (j+1) (by omega)
    · intro j u
      exact near (j+1) (by omega)

theorem robust_budget [Fintype B] {ε : ℝ} {n : ℕ} (h : Robust f read ε (n+2))
    (code : X → B) (close : ∀ x y, code x = code y →
      ∀ j < n+2, dist (f^[j] x) (f^[j] y) < ε) :
    Nat.fib (n+3) + Nat.fib (n+1) ≤ Fintype.card B := by
  have ex : ∀ w : ↥(pool n), ∃ x, scan f read (n+2) x = w.val ∧ Safe f read ε (n+2) x := by
    rintro ⟨w,hw⟩
    rcases mem_union.mp hw with a|a
    · obtain ⟨x,e,s⟩ := h w a
      rw [last_bit] at e
      refine ⟨x,List.append_inj_left e ?_,fun j l => s j (by omega)⟩
      simpa using congrArg List.length e
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp a
      obtain ⟨x,e,s⟩ := h (true :: false :: v) (split_word.mpr (.inr ⟨v,hv,rfl⟩))
      rw [scan] at e
      exact ⟨f x,(List.cons.inj e).2,fun j l => s (j+1) (by omega)⟩
  choose pick hp using ex
  have inj : Function.Injective (fun w => code (pick w)) := by
    intro x y e
    have eq := sensitive f read (hp x).2 (hp y).2 (close _ _ e)
    exact Subtype.ext ((hp x).1.symm.trans (eq.trans (hp y).1))
  simpa [pool_count] using Fintype.card_le_of_injective _ inj

theorem nonexpanding [Fintype B] {ε : ℝ} {n : ℕ} (h : Robust f read ε (n+2))
    (step : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (code : X → B) (small : ∀ x y, code x = code y → dist x y < ε) :
    Nat.fib (n+3) + Nat.fib (n+1) ≤ Fintype.card B := by
  apply robust_budget f read h code
  intro x y e j hj
  induction j with
  | zero => exact small _ _ e
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact lt_of_le_of_lt (step _ _) (ih (by omega))

theorem finite_horizon [CompactSpace X] {ε : ℝ} (he : 0 < ε)
    (step : ∀ x y, dist (f x) (f y) ≤ dist x y) :
    ∃ M : ℕ, ∀ n, Robust f read ε (n+2) → Nat.fib (n+3) + Nat.fib (n+1) ≤ M := by
  obtain ⟨s,_,fin,cov⟩ := (isCompact_univ (X:=X)).finite_cover_balls
    (show 0 < ε/2 by positivity)
  let _ := fin.fintype
  have h (x : X) : ∃ y : s, dist x y.val < ε/2 := by
    obtain ⟨y,hy,mem⟩ := Set.mem_iUnion₂.mp (cov (Set.mem_univ x))
    exact ⟨⟨y,hy⟩,mem⟩
  choose code hb using h
  refine ⟨Fintype.card s,fun n a => nonexpanding f read a step code ?_⟩
  intro x y e
  have t := hb x
  rw [e] at t
  linarith [hb y,dist_triangle_right x y (code y).val]



-- Half-open bins as in PulseDeadline.circleBound.
private theorem circle_bins {q : ℕ} (hq : 2 ≤ q) :
    ∃ b : AddCircle (1 : ℝ) → Fin q, ∀ x y, b x = b y → dist x y < 1 / (q : ℝ) := by
  have qp : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have rep (x : AddCircle (1 : ℝ)) : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ↑r = x := by
    induction x using QuotientAddGroup.induction_on with
    | _ x => exact ⟨Int.fract x,Int.fract_nonneg _,Int.fract_lt_one _,AddCircle.coe_fract _⟩
  choose r hr lt eq using rep
  have pos (x) := mul_nonneg qp.le (hr x)
  let b (x) : Fin q := ⟨⌊(q : ℝ) * r x⌋₊,(Nat.floor_lt (pos x)).mpr
    (by simpa using mul_lt_mul_of_pos_left (lt x) qp)⟩
  refine ⟨b,?_⟩
  intro x y same
  have f : ⌊(q : ℝ) * r x⌋₊ = ⌊(q : ℝ) * r y⌋₊ := congrArg Fin.val same
  have l := Nat.floor_le (pos x)
  have u := Nat.lt_floor_add_one ((q : ℝ) * r x)
  rw [f] at l u
  have small : |r x - r y| < 1 / (q : ℝ) := by
    rw [lt_div_iff₀ qp,← abs_of_pos qp,← abs_mul,abs_lt]
    constructor <;> nlinarith [Nat.floor_le (pos y),Nat.lt_floor_add_one ((q : ℝ) * r y)]
  rw [← eq x, ← eq y, dist_eq_norm, ← AddCircle.coe_sub]
  have half : |r x - r y| ≤ |(1 : ℝ)| / 2 := by
    rw [abs_one]
    exact small.le.trans (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq))
  rwa [(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num : (1 : ℝ) ≠ 0)).mpr half]
theorem torus {n d q : ℕ} (hq : 2 ≤ q)
    (v : Fin d → AddCircle (1 : ℝ))
    (sensor : (Fin d → AddCircle (1 : ℝ)) → Bool)
    (h : Robust (fun x => x + v) sensor (1 / (q : ℝ)) (n+2)) :
    Nat.fib (n+3) + Nat.fib (n+1) ≤ q ^ d := by
  obtain ⟨b,hb⟩ := circle_bins hq
  have pos : (0:ℝ) < 1 / (q:ℝ) := by
    have : 0 < q := by omega
    positivity
  have c := nonexpanding _ _ h (fun x y => (dist_add_right x y v).le)
    (fun x i => b (x i)) (fun x y e =>
      (dist_pi_lt_iff pos).mpr (fun i => hb _ _ (congrFun e i)))
  simpa only [Fintype.card_fun,Fintype.card_fin] using c

end DeepThought.GapWords
