import MomentShift
noncomputable section
namespace DeepThought.MomentSearch
open MomentShift Finset
variable {d : ℕ}

-- Queries can depend on all preceding noisy answers. A known unit shift
-- per step lets us address the initial pulse position i at site i+j.
abbrev Query (d : ℕ) := (j : Fin d) → (Fin j.val → ℝ) → H
def atStep (q : Query d) (y : Fin d → ℝ) (j : Fin d) :=
  q j (fun k => y ⟨k.val, lt_trans k.isLt j.isLt⟩)
def Valid (q : Query d) :=
  ∀ j h, ‖q j h‖ ≤ 1 ∧ ∀ i, 0 ≤ q j h i
def Fits (q : Query d) (ε : ℝ) (i : ℤ) (a : ℝ) (y : Fin d → ℝ) :=
  ∀ j, |y j - a * atStep q y j (i+j.val)| ≤ ε

def Solves (q : Query d) (ε : ℝ) (S : Finset ℤ) :=
  ∃ read : (Fin d → ℝ) → ℝ, ∀ i ∈ S, ∀ a ∈ ({-1,0,1} : Finset ℝ),
    ∀ y, Fits q ε i a y → read y = a

theorem response (w : H) (i k : ℤ) (a : ℝ) :
    inner ℝ (shift k (pulse i a)) w = a * w (i+k) := by
  rw [travel]
  simp [pulse,lp.inner_single_left,mul_comm]

theorem necessary {q : Query d} {ε : ℝ} {S : Finset ℤ} (he : 0 ≤ ε)
    (v : Valid q) (h : Solves q ε S) (i : ℤ) (hi : i ∈ S) :
    ∃ j : Fin d, 2*ε < atStep q (fun _ => ε) j (i+j.val) := by
  by_contra! bad
  obtain ⟨read,hr⟩ := h
  have z := hr i hi 0 (by simp) (fun _ => ε) (by intro j; simp [abs_of_nonneg he])
  have p := hr i hi 1 (by simp) (fun _ => ε) (by
    intro j
    have a : 0 ≤ atStep q (fun _ => ε) j (i+j.val) := (v j _).2 _
    rw [one_mul,abs_le]; constructor <;> linarith [bad j])
  linarith

theorem strictBudget (w : H) (S : Finset ℤ) (k : ℤ) {r : ℝ} (hr : 0 ≤ r)
    (hn : ‖w‖ ≤ 1) (h : ∀ i ∈ S, r < w (i+k)) :
    S.card * r^2 < 1 := by
  by_cases e : S.Nonempty
  · let u := shift (-k) w
    have a : ‖u‖ ≤ 1 := by
      have z : shift (-k) 0 = 0 := by apply lp.ext; funext i; rfl
      have eq := (stable (-k)).dist_eq w 0
      rw [z,dist_zero_right,dist_zero_right] at eq
      exact eq.le.trans hn
    have f : HasSum (fun i => (u i)^2) (‖u‖^2) := by
      simpa using lp.hasSum_norm (by norm_num : 0 < (2:ENNReal).toReal) u
    have b := (f.summable.sum_le_tsum S (fun i _ => sq_nonneg _)).trans_eq f.tsum_eq
    have l : ∑ _i ∈ S, r^2 < ∑ i ∈ S, (u i)^2 := by
      apply sum_lt_sum_of_nonempty e
      intro i hi
      change r^2 < (w (i - -k))^2
      rw [sub_neg_eq_add]
      nlinarith [h i hi]
    rw [sum_const,nsmul_eq_mul] at l
    nlinarith [norm_nonneg u]
  · simp [not_nonempty_iff_eq_empty.mp e]

theorem cap {q : Query d} {ε : ℝ} {S : Finset ℤ} (he : 0 ≤ ε)
    (v : Valid q) (h : Solves q ε S) {k : ℕ} (hk : 1 ≤ (k+1:ℝ)*(2*ε)^2) :
    S.card ≤ d*k := by
  let good (j : Fin d) := S.filter (fun i => 2*ε < atStep q (fun _ => ε) j (i+j.val))
  have cov : S ⊆ univ.biUnion good := by
    intro i hi
    obtain ⟨j,hj⟩ := necessary he v h i hi
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hi,hj⟩⟩
  apply (card_le_card cov).trans
  apply card_biUnion_le.trans
  have bd (j : Fin d) : (good j).card ≤ k := by
    have a := strictBudget (atStep q (fun _ => ε) j) (good j) j.val
      (show 0 ≤ 2*ε by positivity) (v j _).1 (fun i hi => (mem_filter.mp hi).2)
    by_contra! u
    have b : (k:ℝ)+1 ≤ (good j).card := by exact_mod_cast u
    exact a.not_ge (hk.trans (mul_le_mul_of_nonneg_right b (sq_nonneg _)))
  simpa using sum_le_sum (s := univ) (fun j _ => bd j)


def block (S : Finset ℤ) (r : ℝ) : H := ∑ i ∈ S, pulse i r

theorem sample (S : Finset ℤ) (r : ℝ) (j : ℤ) :
    block S r j = if j ∈ S then r else 0 := by
  induction S using Finset.induction_on with
  | empty => simp [block]
  | @insert i S hi ih =>
    rw [block,sum_insert hi]
    change pulse i r j + block S r j = _
    rw [ih]
    by_cases e : j = i <;> simp [pulse,lp.single_apply,e,hi]

theorem size (S : Finset ℤ) (r : ℝ) : ‖block S r‖^2 = S.card * r^2 := by
  have e : HasSum (fun i => (block S r i)^2) (‖block S r‖^2) := by
    simpa using lp.hasSum_norm (by norm_num : 0 < (2:ENNReal).toReal) (block S r)
  rw [← e.tsum_eq,tsum_eq_sum (s := S) (fun i hi => by simp [sample,hi])]
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl (fun i hi => by simp [sample,hi])

theorem groups (S : Finset ℤ) (d k : ℕ) (hc : S.card ≤ d*k) :
    ∃ g : Fin d → Finset ℤ, (∀ j, (g j).card ≤ k) ∧ ∀ i ∈ S, ∃ j, i ∈ g j := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card S ≤ Fintype.card (Fin d × Fin k) by simpa using hc)
  let f := Function.extend e (fun i : S => i.val) (fun _ => (0:ℤ))
  refine ⟨fun j => univ.image (fun l => f (j,l)),fun j => by simpa using
    (card_image_le (s := univ) (f := fun l : Fin k => f (j,l))),?_⟩
  intro i hi
  let a : S := ⟨i,hi⟩
  refine ⟨(e a).1,mem_image.mpr ⟨(e a).2,mem_univ _,?_⟩⟩
  exact e.injective.extend_apply _ _ _

def decode (ε : ℝ) (y : Fin d → ℝ) : ℝ :=
  if ∃ j, ε < y j then 1 else if ∃ j, y j < -ε then -1 else 0

theorem classify {q : Query d} {ε : ℝ} {S : Finset ℤ} (v : Valid q)
    (cover : ∀ i ∈ S, ∀ y, ∃ j, 2*ε < atStep q y j (i+j.val)) : Solves q ε S := by
  refine ⟨decode ε,?_⟩
  intro i hi a ha y h
  obtain ⟨j,hj⟩ := cover i hi y
  have b (l : Fin d) : 0 ≤ atStep q y l (i+l.val) := (v l _).2 _
  simp only [mem_insert,mem_singleton] at ha
  unfold decode
  rcases ha with rfl|rfl|rfl
  · rw [ite_eq_right (show ¬∃ l, ε < y l from by
      rintro ⟨l,hl⟩; linarith [(abs_le.mp (h l)).2,b l]),
      ite_eq_left (show ∃ l, y l < -ε from ⟨j,by linarith [(abs_le.mp (h j)).2]⟩)]
  · rw [ite_eq_right (show ¬∃ l, ε < y l from by
      rintro ⟨l,hl⟩; linarith [(abs_le.mp (h l)).2]),
      ite_eq_right (show ¬∃ l, y l < -ε from by
        rintro ⟨l,hl⟩; linarith [(abs_le.mp (h l)).1])]
  · rw [ite_eq_left (show ∃ l, ε < y l from ⟨j,by linarith [(abs_le.mp (h j)).1]⟩)]

theorem exactCapacity {ε : ℝ} (he : 0 ≤ ε) (S : Finset ℤ) (d k : ℕ)
    (low : (k:ℝ)*(2*ε)^2 < 1) (high : 1 ≤ (k+1:ℝ)*(2*ε)^2) :
    (∃ q : Query d, Valid q ∧ Solves q ε S) ↔ S.card ≤ d*k := by
  constructor
  · rintro ⟨q,v,h⟩; exact cap he v h high
  · intro hc
    obtain ⟨g,hg,cov⟩ := groups S d k hc
    have near : ∀ᶠ r : ℝ in nhds (2*ε), (k:ℝ)*r^2 < 1 :=
      (show Continuous (fun r : ℝ => (k:ℝ)*r^2) by fun_prop).continuousAt.eventually
        (gt_mem_nhds low)
    obtain ⟨r,hr,lt⟩ := ((near.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ r in nhdsWithin (2*ε) (Set.Ioi (2*ε)), r ∈ Set.Ioi (2*ε))).exists
    change 2*ε < r at lt
    let q : Query d := fun j _ => shift j.val (block (g j) r)
    have val (j : Fin d) (y : Fin j.val → ℝ) (i : ℤ) :
        q j y i = if i-j.val ∈ g j then r else 0 := sample _ _ _
    have v : Valid q := by
      intro j y
      constructor
      · have z : shift j.val 0 = 0 := by apply lp.ext; funext i; rfl
        have eq := (stable j.val).dist_eq (block (g j) r) 0
        rw [z,dist_zero_right,dist_zero_right] at eq
        have t := mul_le_mul_of_nonneg_right (show ((g j).card:ℝ) ≤ k by exact_mod_cast hg j)
          (sq_nonneg r)
        unfold q
        rw [eq]
        nlinarith [size (g j) r]
      · intro i; rw [val j y i]; split <;> linarith
    refine ⟨q,v,classify v ?_⟩
    intro i hi y
    obtain ⟨j,hj⟩ := cov i hi
    exact ⟨j,by simp [atStep,val,hj,lt]⟩

theorem thousand (S : Finset ℤ) (h : S.card = 1000) (d : ℕ) :
    (∃ q : Query d, Valid q ∧ Solves q (1/10) S) ↔ 42 ≤ d := by
  rw [exactCapacity (by norm_num) S d 24 (by norm_num) (by norm_num),h]
  omega

end DeepThought.MomentSearch
