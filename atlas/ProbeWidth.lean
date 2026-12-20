import ProbeThree
noncomputable section
namespace DeepThought.ProbeWidth
open Finset ProbeScale ProbeThree
variable {S : Finset ℕ} {n : ℕ}
def noise : ℝ := 101/1000

theorem plateau (d : ℕ) : Capacity noise (d+2) (60+49*d) := by
  induction d with
  | zero =>
    have a : Capacity noise 1 24 :=
      advance (by norm_num [noise]) (zero _) (by norm_num [cost,noise]) (by norm_num [cost,noise])
    exact advance (by norm_num [noise]) a (by norm_num [cost,noise]) (by norm_num [cost,noise])
  | succ d ih =>
    apply advance (by norm_num [noise]) ih
    · rw [show cost (60+49*(d+1)) (60+49*d) = 98 by unfold cost; omega]; norm_num [noise]
    · rw [show cost (60+49*(d+1)+1) (60+49*d) = 100 by unfold cost; omega]; norm_num [noise]

-- A very small response can give either sign under admissible noise.
theorem both {w : ℕ → ℝ} {T : Bool → Finset ℕ}
    (h : ∀ t b, symbol noise t = some b → left S w noise t ⊆ T b)
    {i : ℕ} (hi : i ∈ S) (small : |w i| < noise) : i ∈ T true ∧ i ∈ T false := by
  obtain ⟨amin,amax⟩ := abs_lt.mp small
  constructor
  · exact h 0 true (by norm_num [symbol,noise]) (mem_filter.mpr ⟨hi,by simpa using small.le⟩)
  · let t := (w i-noise)/2
    have u : |t| ≤ noise := by unfold t; rw [abs_le]; constructor <;> linarith
    have v : ¬ 0 ≤ t := by unfold t; linarith
    apply h t false (by simp only [symbol,ite_eq_left u,v,decide_false])
    exact mem_filter.mpr ⟨hi,by unfold t; rw [abs_le]; constructor <;> linarith⟩

theorem tight {w : ℕ → ℝ} {T : Bool → Finset ℕ} {k : ℕ}
    (sz : S.card = k+49) (budget : (∑ i ∈ S, w i ^ 2) ≤ 1)
    (small : ∀ b, (T b).card ≤ k)
    (h : ∀ t b, symbol noise t = some b → left S w noise t ⊆ T b) :
    (∀ b, (T b).card = k) ∧ S ⊆ T true ∪ T false := by
  let D := S \ (T true ∪ T false)
  have costSite (i : ℕ) (hi : i ∈ S) :
      ((if i ∈ T true then (0:ℝ) else 1) + (if i ∈ T false then 0 else 1) +
        (if i ∈ T true ∪ T false then 0 else 1)) * noise^2 ≤ w i ^ 2 := by
    by_cases weak : |w i| < noise
    · obtain ⟨a,b⟩ := both h hi weak
      simp [a,b,sq_nonneg]
    have one : noise^2 ≤ w i ^ 2 := by
      have q := pow_le_pow_left₀ (by norm_num [noise] : 0 ≤ noise) (le_of_not_gt weak) 2
      simpa using q
    by_cases u : i ∈ T true ∪ T false
    · rw [ite_eq_left u]
      rcases mem_union.mp u with a|b
      · rw [ite_eq_left a]; split <;> nlinarith [sq_nonneg (w i)]
      · rw [ite_eq_left b]; split <;> nlinarith [sq_nonneg (w i)]
    have strong : 2*noise < |w i| := by
      by_contra! bad
      obtain ⟨bmin,bmax⟩ := abs_le.mp bad
      have e : |w i / 2| ≤ noise := by rw [abs_le]; constructor <;> linarith
      have mem := h (w i/2) (decide (0 ≤ w i/2)) (by simp only [symbol,ite_eq_left e])
        (mem_filter.mpr ⟨hi,by rw [abs_le]; constructor <;> linarith⟩)
      by_cases sign : 0 ≤ w i/2
      · exact u (mem_union_left _ (by simpa [sign] using mem))
      · exact u (mem_union_right _ (by simpa [sign] using mem))
    have q := pow_le_pow_left₀ (by norm_num [noise] : 0 ≤ 2*noise) strong.le 2
    rw [sq_abs] at q
    split_ifs <;> nlinarith [sq_nonneg noise]
  have sum := (sum_le_sum costSite).trans budget
  have cnt (A : Finset ℕ) :
      (∑ i ∈ S, if i ∈ A then (0:ℝ) else 1) = ((S \ A).card:ℝ) := by
    rw [show S \ A = S.filter (fun i => i ∉ A) by ext; simp]
    simp [ite_not,← sum_boole]
  rw [← Finset.sum_mul,sum_add_distrib,sum_add_distrib,cnt,cnt,cnt] at sum
  have u : (S \ T true).card + (S \ T false).card + D.card < 99 := by
    unfold noise at sum
    unfold D
    exact_mod_cast (show ((S \ T true).card : ℝ) + (S \ T false).card +
      (S \ (T true ∪ T false)).card < 99 by linarith)
  have l (A : Finset ℕ) : S.card ≤ (S \ A).card + A.card := by
    apply le_trans _ (card_union_le _ _)
    exact card_le_card (by intro i hi; simp [hi])
  have x := l (T true)
  have y := l (T false)
  have a := small true
  have b := small false
  constructor
  · intro bit; cases bit <;> omega
  · exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (show D.card = 0 by omega))


-- A fixed policy can handle the union of any two sets it handles separately.
theorem join {d : ℕ} (p : ProbeThree.Tree d) {A B : Finset ℕ}
    (a : Works noise p A) (b : Works noise p B) : Works noise p (A ∪ B) := by
  induction p generalizing A B with
  | stop => rw [Works] at a b ⊢; simp [a,b]
  | ask w next ih =>
    rw [Works] at a b ⊢
    obtain ⟨u,T,sub,c⟩ := a
    obtain ⟨_,U,sub',c'⟩ := b
    refine ⟨u,fun bit => T bit ∪ U bit,fun bit => ih bit (sub bit) (sub' bit),?_⟩
    intro t bit e i hi
    obtain ⟨mem,l⟩ := mem_filter.mp hi
    rcases mem_union.mp mem with m|m
    · exact mem_union_left _ (c t bit e (mem_filter.mpr ⟨m,l⟩))
    · exact mem_union_right _ (c' t bit e (mem_filter.mpr ⟨m,l⟩))

-- A menu indexes the future policies available to a controller with state α.
variable {α : Type}
def Uses (menu : α → ProbeThree.Tree 2) : (n : ℕ) → ProbeThree.Tree (n+2) → Prop
  | 0, p => ∃ a, menu a = p
  | n+1, .ask _ next => ∀ bit, Uses menu n (next bit)

theorem survives (menu : α → ProbeThree.Tree 2) (p : ProbeThree.Tree (n+2)) (h : Works noise p S)
    (full : S.card = 60+49*n) (u : Uses menu n p) (i : ℕ) (hi : i ∈ S) :
    ∃ a, Works noise (menu a) {i} := by
  induction n generalizing S with
  | zero =>
    obtain ⟨a,rfl⟩ := u
    exact ⟨a,ProbeThree.sound.smaller _ (singleton_subset_iff.mpr hi) h⟩
  | succ n ih =>
    cases p with
    | ask w next =>
      rw [Works] at h
      obtain ⟨budget,T,sub,cover⟩ := h
      have small (bit) := (plateau n _).mp (sound _ (sub bit))
      have e := tight (by omega : S.card = 60+49*n+49) (budget S) small cover
      rcases mem_union.mp (e.2 hi) with a|a
      · exact ih _ (sub true) (e.1 true) (u true) a
      · exact ih _ (sub false) (e.1 false) (u false) a

theorem width [Fintype α] (menu : α → ProbeThree.Tree 2) (p : ProbeThree.Tree (n+2)) (h : Works noise p S)
    (full : S.card = 60+49*n) (u : Uses menu n p) :
    60+49*n ≤ Fintype.card α * 60 := by
  classical
  let G (a : α) := S.filter (fun i => Works noise (menu a) {i})
  have cov : S ⊆ univ.biUnion G := by
    intro i hi
    obtain ⟨a,ha⟩ := survives menu p h full u i hi
    exact mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨hi,ha⟩⟩
  have bound (a : α) : (G a).card ≤ 60 := by
    by_cases e : (G a).Nonempty
    · obtain ⟨i,hi⟩ := e
      have aux (R : Finset ℕ) (s : R ⊆ G a) : Works noise (menu a) (R ∪ {i}) := by
        induction R using Finset.induction_on with
        | empty => simpa using (mem_filter.mp hi).2
        | @insert j R _ ih =>
          rw [insert_union,← singleton_union]
          exact join _ (mem_filter.mp (s (mem_insert_self _ _))).2
            (ih ((subset_insert _ _).trans s))
      have ok := aux (G a) (Subset.refl _)
      rw [union_eq_left.mpr (singleton_subset_iff.mpr hi)] at ok
      exact (plateau 0 _).mp (sound _ ok)
    · simp [not_nonempty_iff_eq_empty.mp e]
  rw [← full]
  apply (card_le_card cov).trans
  apply card_biUnion_le.trans
  simpa using sum_le_sum (s := univ) (fun i _ => bound i)


theorem attainable (h : S.card = 60+49*n) :
    ∃ p : ProbeThree.Tree (n+2), Works noise p S :=
  (equivalent (by norm_num [noise])).mpr ((plateau n S).mpr h.le)

theorem fourBitsFail (h : S.card = 1040) (p : ProbeThree.Tree 22) (ok : Works noise p S)
    (menu : (Fin 4 → Bool) → ProbeThree.Tree 2) : ¬ Uses menu 20 p := by
  intro u
  have b := width menu p ok (by omega) u
  norm_num [Fintype.card_fun] at b

end DeepThought.ProbeWidth
