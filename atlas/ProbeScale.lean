import Mathlib
noncomputable section
namespace DeepThought.ProbeScale
open Finset
variable {S : Finset ℕ} {w : ℕ → ℝ} {ε : ℝ} {k : ℕ}

def left (S : Finset ℕ) (w : ℕ → ℝ) (ε t : ℝ) :=
  S.filter fun i => |t-w i| ≤ ε

def Limits (S : Finset ℕ) (w : ℕ → ℝ) (ε : ℝ) (k : ℕ) :=
  ∀ t, |t| ≤ ε → (left S w ε t).card ≤ k

theorem restrict (h : Limits S w ε k) {T : Finset ℕ} (sub : T ⊆ S) :
    Limits T w ε k := by
  intro t ht
  exact (card_le_card (filter_subset_filter _ sub)).trans (h t ht)

theorem pairBound (he : 0 ≤ ε) (h : Limits S w ε k)
    (a : k < S.card) (b : S.card ≤ 2*k) :
    2*((S.card:ℝ)-k)*ε^2 < ∑ i ∈ S, w i ^ 2 := by
  let e := S.equivFin.symm
  let p := (Tuple.sort (fun i => w (e i))).trans e
  have mono : Monotone (fun i => w (p i)) := Tuple.monotone_sort (fun i => w (e i))
  let f : ℕ → ℕ := fun i => if hi : i < S.card then (p ⟨i,hi⟩).val else 0
  have mem (i) (hi : i < S.card) : f i ∈ S := by simp [f,hi]
  have inj (i j) (hi : i < S.card) (hj : j < S.card) (eq : f i = f j) : i = j := by
    simp only [f,dite_eq_left hi,dite_eq_left hj] at eq
    exact congrArg Fin.val (p.injective (Subtype.ext eq))
  have ord (i j) (le : i ≤ j) (hj : j < S.card) : w (f i) ≤ w (f j) := by
    have hi := le.trans_lt hj
    simp only [f,dite_eq_left hi,dite_eq_left hj]
    exact mono (show (⟨i,hi⟩ : Fin S.card) ≤ ⟨j,hj⟩ from le)
  have gap (i : ℕ) (hi : i ∈ range (S.card-k)) :
      2*ε^2 < w (f i)^2 + w (f (k+i))^2 := by
    have r := mem_range.mp hi
    have endlt : k+i < S.card := by omega
    by_contra! bad
    let t := (w (f i)+w (f (k+i)))/2
    have ht : |t| ≤ ε := by
      unfold t; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (w (f i)-w (f (k+i)))]
    have dl : w (f (k+i))-w (f i) ≤ 2*ε := by
      nlinarith [sq_nonneg (w (f i)+w (f (k+i)))]
    have u : (range (k+1)).card ≤ (left S w ε t).card := by
      apply card_le_card_of_injOn (fun j => f (i+j))
      · intro j hj
        have := mem_range.mp hj
        refine mem_filter.mpr ⟨mem _ (by omega),?_⟩
        have l := ord i (i+j) (by omega) (by omega)
        have g := ord (i+j) (k+i) (by omega) endlt
        unfold t; rw [abs_le]; constructor <;> linarith
      · intro j hj l hl eq
        have x := mem_range.mp hj
        have y := mem_range.mp hl
        exact Nat.add_left_cancel (inj (i+j) (i+l) (by omega) (by omega) eq)
    rw [card_range] at u
    exact (Nat.not_succ_le_self k) (u.trans (h t ht))
  have lo := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega : S.card-k ≠ 0)) gap
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_sub a.le,sum_add_distrib] at lo
  have hi : ∑ i ∈ range S.card, w (f i)^2 ≤ ∑ i ∈ S, w i ^ 2 := by
    rw [← sum_image (f := fun i => w i ^ 2) (g := f) (by
      intro i hi j hj eq; exact inj i j (mem_range.mp hi) (mem_range.mp hj) eq)]
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact mem j (mem_range.mp hj)
    · intros; positivity
  have l : ∑ i ∈ range (S.card-k), w (f i)^2 ≤ ∑ i ∈ range k, w (f i)^2 :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; positivity)
  have eq := sum_range_add (fun i => w (f i)^2) k (S.card-k)
  rw [Nat.add_sub_of_le a.le] at eq
  linarith

def cost (n k : ℕ) : ℕ := 2*(n-k) + 2*(n-2*k)

theorem lower (he : 0 ≤ ε) (h : Limits S w ε k) (a : k < S.card) :
    (cost S.card k : ℝ)*ε^2 < ∑ i ∈ S, w i ^ 2 := by
  by_cases b : S.card ≤ 2*k
  · simp only [cost,Nat.sub_eq_zero_of_le b,mul_zero,add_zero,Nat.cast_mul,
      Nat.cast_ofNat,Nat.cast_sub a.le]
    exact pairBound he h a b
  let T := S.filter fun i => 2*ε < |w i|
  have cov : S ⊆ (left S w ε ε ∪ left S w ε (-ε)) ∪ T := by
    intro i hi
    by_cases u : 2*ε < |w i|
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,u⟩)
    apply mem_union_left
    have e := abs_le.mp (le_of_not_gt u)
    by_cases l : 0 ≤ w i
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,by rw [abs_le]; constructor <;> linarith⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,by rw [abs_le]; constructor <;> linarith⟩)
  have tc : S.card-2*k ≤ T.card := by
    have u := (card_le_card cov).trans (card_union_le _ _)
    have v := card_union_le (left S w ε ε) (left S w ε (-ε))
    have x := h ε (by simp [abs_of_nonneg he])
    have y := h (-ε) (by simp [abs_of_nonneg he])
    omega
  obtain ⟨A,sub,ca⟩ := exists_subset_card_eq tc
  have asub : A ⊆ S := sub.trans (filter_subset _ _)
  have c : (S \ A).card = 2*k := by rw [card_sdiff_of_subset asub,ca]; omega
  have sa : A.card * (4*ε^2) < ∑ i ∈ A, w i^2 := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_lt_sum_of_nonempty (card_pos.mp (by omega))
    intro i hi
    have u := (mem_filter.mp (sub hi)).2
    nlinarith [sq_abs (w i)]
  have sb : 2*(k:ℝ)*ε^2 ≤ ∑ i ∈ S \ A, w i^2 := by
    by_cases z : k = 0
    · simp [z]; exact sum_nonneg (by intros; positivity)
    have u := pairBound he (restrict h (sdiff_subset (t := A))) (by omega) c.le
    rw [c,Nat.cast_mul,Nat.cast_ofNat] at u
    linarith
  have e : cost S.card k = A.card*4 + 2*k := by unfold cost; omega
  rw [e,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat,
    ← sum_sdiff asub (f := fun i => w i^2)]
  linarith

theorem branches (_he : 0 ≤ ε) (h : (cost S.card k : ℝ)*ε^2 < 1) :
    ∃ (w : ℕ → ℝ) (T : Bool → Finset ℕ), (∑ i ∈ S, w i ^ 2) ≤ 1 ∧
      (∀ b, (T b).card ≤ k) ∧
      ∀ t, |t| ≤ ε → left S w ε t ⊆ T (decide (0 ≤ t)) := by
  have near : ∀ᶠ r : ℝ in nhds ε, (cost S.card k:ℝ)*r^2 < 1 :=
    (show Continuous (fun r : ℝ => (cost S.card k:ℝ)*r^2) by fun_prop).continuousAt.eventually
      (gt_mem_nhds h)
  obtain ⟨r,hr,lt⟩ := ((near.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ r in nhdsWithin ε (Set.Ioi ε), r ∈ Set.Ioi ε)).exists
  change ε < r at lt
  let p := min k (S.card-k)
  obtain ⟨A,a,ca⟩ := exists_subset_card_eq (Nat.sub_le S.card (2*k)) (s := S)
  have cp : p ≤ (S \ A).card := by rw [card_sdiff_of_subset a]; unfold p; omega
  obtain ⟨B,b,cb⟩ := exists_subset_card_eq cp
  have cq : p ≤ ((S \ A) \ B).card := by
    rw [card_sdiff_of_subset b,card_sdiff_of_subset a]; unfold p at *; omega
  obtain ⟨C,c,cc⟩ := exists_subset_card_eq cq
  let w : ℕ → ℝ := fun i => if i ∈ A then 2*r else if i ∈ B then r else if i ∈ C then -r else 0
  let T : Bool → Finset ℕ := fun bit => if bit then (S \ A) \ C else (S \ A) \ B
  refine ⟨w,T,?_,?_,?_⟩
  · have part (i : ℕ) : w i ^ 2 ≤ (if i ∈ A then 4*r^2 else 0) +
        (if i ∈ B then r^2 else 0) + (if i ∈ C then r^2 else 0) := by
      unfold w; split_ifs <;> nlinarith [sq_nonneg r]
    apply (sum_le_sum (s := S) (fun i _ => part i)).trans
    have sumPart (D : Finset ℕ) (sub : D ⊆ S) (x : ℝ) :
        (∑ i ∈ S, if i ∈ D then x else 0) = D.card * x := by
      rw [← sum_filter,show S.filter (fun i => i ∈ D) = D from by
        ext i; simp only [mem_filter]; exact and_iff_right_of_imp (fun hi => sub hi)]
      simp
    rw [sum_add_distrib,sum_add_distrib,sumPart A a,sumPart B (b.trans sdiff_subset),
      sumPart C ((c.trans sdiff_subset).trans sdiff_subset)]
    have e : cost S.card k = A.card*4 + B.card + C.card := by unfold cost p at *; omega
    rw [e] at hr
    push_cast at hr
    linarith
  · intro bit
    unfold T
    split
    · rw [card_sdiff_of_subset (c.trans sdiff_subset),card_sdiff_of_subset a]
      unfold p at *; omega
    · rw [card_sdiff_of_subset b,card_sdiff_of_subset a]
      unfold p at *; omega
  · intro t ht
    have u : left S w ε t ⊆ S \ A := by
      intro i hi
      obtain ⟨s,l⟩ := mem_filter.mp hi
      refine mem_sdiff.mpr ⟨s,fun ai => ?_⟩
      simp only [w,ite_eq_left ai] at l
      linarith [(abs_le.mp l).1,(abs_le.mp ht).2]
    by_cases sign : 0 ≤ t
    · have v : left S w ε t ⊆ (S \ A) \ C := by
        intro i hi
        refine mem_sdiff.mpr ⟨u hi,fun ci => ?_⟩
        have l := (mem_filter.mp hi).2
        simp only [w,ite_eq_right (mem_sdiff.mp (u hi)).2,ite_eq_right (mem_sdiff.mp (c ci)).2,ite_eq_left ci] at l
        linarith [(abs_le.mp l).2]
      simpa [T,sign] using v
    · have v : left S w ε t ⊆ (S \ A) \ B := by
        intro i hi
        refine mem_sdiff.mpr ⟨u hi,fun bi => ?_⟩
        have l := (mem_filter.mp hi).2
        simp only [w,ite_eq_right (mem_sdiff.mp (u hi)).2,ite_eq_left bi] at l
        linarith [(abs_le.mp l).1]
      simpa [T,sign] using v


theorem upper (he : 0 ≤ ε) (h : (cost S.card k : ℝ)*ε^2 < 1) :
    ∃ w, (∑ i ∈ S, w i ^ 2) ≤ 1 ∧ Limits S w ε k := by
  obtain ⟨w,T,b,small,cover⟩ := branches he h
  exact ⟨w,b,fun t ht => (card_le_card (cover t ht)).trans (small _)⟩

-- On a silence-compatible reply only surviving sites need further attention.
def Can (ε : ℝ) : ℕ → Finset ℕ → Prop
  | 0, S => S = ∅
  | d+1, S => ∃ w : ℕ → ℝ, (∑ i ∈ S, w i ^ 2) ≤ 1 ∧
      ∀ t, |t| ≤ ε → Can ε d (left S w ε t)

def Capacity (ε : ℝ) (d k : ℕ) := ∀ S, Can ε d S ↔ S.card ≤ k

theorem zero (ε : ℝ) : Capacity ε 0 0 := by
  intro S; simp [Can]

theorem nextStep (he : 0 ≤ ε) {d : ℕ} (c : Capacity ε d k) (S : Finset ℕ) :
    Can ε (d+1) S ↔ (cost S.card k : ℝ)*ε^2 < 1 := by
  unfold Capacity at c
  simp only [Can,c]
  constructor
  · rintro ⟨w,hw,h⟩
    by_cases a : k < S.card
    · exact (lower he (show Limits S w ε k from h) a).trans_le hw
    · simp [cost,Nat.sub_eq_zero_of_le (show S.card ≤ k by omega),
        Nat.sub_eq_zero_of_le (show S.card ≤ 2*k by omega)]
  · exact upper he

theorem advance (he : 0 ≤ ε) {d n : ℕ} (c : Capacity ε d k)
    (lo : (cost n k : ℝ)*ε^2 < 1) (hi : 1 ≤ (cost (n+1) k : ℝ)*ε^2) :
    Capacity ε (d+1) n := by
  have mono {i j : ℕ} (e : i ≤ j) : (cost i k:ℝ)*ε^2 ≤ (cost j k:ℝ)*ε^2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact_mod_cast (show cost i k ≤ cost j k by unfold cost; omega)
  intro S
  rw [nextStep he c]
  exact ⟨fun h => by_contra fun u => h.not_ge (hi.trans (mono (by omega))),
    fun h => (mono h).trans_lt lo⟩

theorem tenth (d : ℕ) : Capacity (1/10) (d+2) (60+49*d) := by
  induction d with
  | zero =>
    have a : Capacity (1/10) 1 24 :=
      advance (by norm_num) (zero _) (by norm_num [cost]) (by norm_num [cost])
    exact advance (by norm_num) a (by norm_num [cost]) (by norm_num [cost])
  | succ d ih =>
    apply advance (by norm_num) ih
    · rw [show cost (60+49*(d+1)) (60+49*d) = 98 by unfold cost; omega]; norm_num
    · rw [show cost (60+49*(d+1)+1) (60+49*d) = 100 by unfold cost; omega]; norm_num

theorem thousand (h : S.card = 1000) (d : ℕ) :
    Can (1/10) d S ↔ 22 ≤ d := by
  match d with
  | 0 => rw [zero _ S,h]; norm_num
  | 1 => rw [nextStep (by norm_num) (zero _) S,h]; norm_num [cost]
  | n+2 => rw [tenth n S,h]; omega


-- A fixed list of probes succeeds exactly when every site has some response
-- outside the overlap interval. Otherwise a midpoint transcript defeats it.
def Fixed (S : Finset ℕ) (d : ℕ) :=
  ∃ w : Fin d → ℕ → ℝ, (∀ j, (∑ i ∈ S, w j i ^ 2) ≤ 1) ∧
    ∀ i ∈ S, ∀ y : Fin d → ℝ, (∀ j, |y j| ≤ 1/10) → ∃ j, 1/10 < |y j-w j i|

theorem fixedCount (S : Finset ℕ) (d : ℕ) : Fixed S d ↔ S.card ≤ d*24 := by
  constructor
  · rintro ⟨w,b,h⟩
    let G (j : Fin d) := S.filter fun i => 1/5 < |w j i|
    have cover : S ⊆ univ.biUnion G := by
      intro i hi
      by_contra e
      have weak (j) : |w j i| ≤ 1/5 := le_of_not_gt fun a =>
        e (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hi,a⟩⟩)
      obtain ⟨j,hj⟩ := h i hi (fun l => w l i / 2) (by
        intro l; rw [abs_le]; constructor <;> linarith [abs_le.mp (weak l)])
      apply hj.not_ge; rw [abs_le]; constructor <;> linarith [abs_le.mp (weak j)]
    have bd (j : Fin d) : (G j).card ≤ 24 := by
      by_contra! bad
      have a : (G j).card * (1/25:ℝ) < ∑ i ∈ G j, w j i ^ 2 := by
        rw [← nsmul_eq_mul,← sum_const]
        apply sum_lt_sum_of_nonempty (card_pos.mp (by omega))
        intro i hi
        have v := (mem_filter.mp hi).2
        nlinarith [sq_abs (w j i)]
      have t : ∑ i ∈ G j, w j i ^ 2 ≤ ∑ i ∈ S, w j i ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
      have l : (25:ℝ) ≤ (G j).card := by exact_mod_cast bad
      linarith [b j]
    apply (card_le_card cover).trans
    apply card_biUnion_le.trans
    simpa using sum_le_sum (s := univ) (fun j _ => bd j)
  · intro hc
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card S ≤ Fintype.card (Fin d × Fin 24) by simpa using hc)
    let f := Function.extend e (fun i : S => i.val) (fun _ => (0:ℕ))
    let g (j : Fin d) := univ.image (fun l => f (j,l))
    let w (j : Fin d) (i : ℕ) : ℝ := if i ∈ g j then 201/1000 else 0
    refine ⟨w,?_,?_⟩
    · intro j
      have a : (S.filter (fun i => i ∈ g j)).card ≤ 24 := by
        have t : (g j).card ≤ 24 := by simpa using
          (card_image_le (s := univ) (f := fun l : Fin 24 => f (j,l)))
        exact (card_le_card (fun _ hi => (mem_filter.mp hi).2)).trans t
      have u : ((S.filter (fun i => i ∈ g j)).card:ℝ) ≤ 24 := by exact_mod_cast a
      simp only [w,ite_pow,zero_pow (by decide : 2 ≠ 0),← sum_filter,sum_const,nsmul_eq_mul]
      linarith
    · intro i hi y hy
      let a : S := ⟨i,hi⟩
      let j := (e a).1
      have t : i ∈ g j := mem_image.mpr ⟨(e a).2,mem_univ _,e.injective.extend_apply _ _ _⟩
      refine ⟨j,?_⟩
      simp only [w,ite_eq_left t]
      exact lt_of_lt_of_le (by linarith [abs_le.mp (hy j)]) (neg_le_abs _)

end DeepThought.ProbeScale
