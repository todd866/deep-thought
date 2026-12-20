import ProbeCarry
noncomputable section
namespace DeepThought.ProbeRank
open Finset ProbeScale ProbeThree ProbeWidth ProbeCarry
variable {S : Finset ℕ} {n : ℕ} {α : Type}

-- Each branch is saturated even after discarding padding outside the parent.
theorem splitFull {w : ℕ → ℝ} {next : Bool → ProbeThree.Tree (n+2)}
    (h : Works noise (.ask w next) S) (full : S.card = 60+49*(n+1)) :
    ∃ T : Bool → Finset ℕ, (∀ b, T b ⊆ S ∧ (T b).card = 60+49*n ∧
      Works noise (next b) (T b)) ∧ S ⊆ T true ∪ T false := by
  rw [Works] at h
  obtain ⟨budget,U,sub,cover⟩ := h
  let T (b : Bool) := U b ∩ S
  have ok (b) : Works noise (next b) (T b) :=
    ProbeThree.sound.smaller _ inter_subset_left (sub b)
  have small (b) := (plateau n _).mp (sound _ (ok b))
  have e := tight (by omega : S.card = 60+49*n+49) (budget S) small (by
    intro t b eq i hi
    exact mem_inter.mpr ⟨cover t b eq hi,(mem_filter.mp hi).1⟩)
  exact ⟨T,fun b => ⟨inter_subset_right,e.1 b,ok b⟩,e.2⟩

-- A saturated final plan cannot also handle even one outside site.
theorem excludes {p : ProbeThree.Tree 2} {A : Finset ℕ} {i : ℕ}
    (a : Works noise p A) (sz : A.card = 60) (extra : Works noise p {i}) : i ∈ A := by
  by_contra ne
  have b := (plateau 0 _).mp (sound _ (ProbeWidth.join _ extra a))
  rw [singleton_union,card_insert_of_notMem ne] at b
  omega

theorem witness (menu : α → ProbeThree.Tree 2) (p : ProbeThree.Tree (n+2))
    (h : Works noise p S) (full : S.card = 60+49*n) (u : Uses menu n p)
    (i : ℕ) (hi : i ∈ S) :
    ∃ a A, A ⊆ S ∧ i ∈ A ∧ A.card = 60 ∧ Works noise (menu a) A := by
  induction n generalizing S with
  | zero =>
    obtain ⟨a,rfl⟩ := u
    exact ⟨a,S,Subset.refl _,hi,full,h⟩
  | succ n ih =>
    cases p with
    | ask w next =>
      obtain ⟨T,ok,cov⟩ := splitFull h full
      have go (b : Bool) (mem : i ∈ T b) :
          ∃ a A, A ⊆ S ∧ i ∈ A ∧ A.card = 60 ∧ Works noise (menu a) A := by
        obtain ⟨a,A,sub,mi,sz,works⟩ :=
          ih _ (ok b).2.2 (ok b).2.1 (u b) mem
        exact ⟨a,A,sub.trans (ok b).1,mi,sz,works⟩
      exact (mem_union.mp (cov hi)).elim (go true) (go false)

theorem independent (menu : α → ProbeThree.Tree 2) (p : ProbeThree.Tree (n+2))
    (h : Works noise p S) (full : S.card = 60+49*n) (u : Uses menu n p) :
    ∃ labels : Finset α, labels.card = n+1 ∧
      ∀ a ∈ labels, ∃ A ⊆ S, A.card = 60 ∧ Works noise (menu a) A := by
  classical
  induction n generalizing S with
  | zero =>
    obtain ⟨a,rfl⟩ := u
    refine ⟨{a},by simp,?_⟩
    intro b hb
    rw [mem_singleton.mp hb]
    exact ⟨S,Subset.refl _,full,h⟩
  | succ n ih =>
    cases p with
    | ask w next =>
      obtain ⟨T,ok,cov⟩ := splitFull h full
      obtain ⟨L,card,keep⟩ := ih _ (ok true).2.2 (ok true).2.1 (u true)
      have diff : ¬ S ⊆ T true := by
        intro sub
        have l := card_le_card sub
        have e := (ok true).2.1
        omega
      obtain ⟨i,hi,out⟩ := not_subset.mp diff
      have mem := (mem_union.mp (cov hi)).resolve_left out
      obtain ⟨a,A,sub,mi,sz,works⟩ :=
        witness menu _ (ok false).2.2 (ok false).2.1 (u false) i mem
      have new : a ∉ L := by
        intro old
        obtain ⟨B,sb,cb,wb⟩ := keep a old
        exact out (sb (excludes wb cb (ProbeThree.sound.smaller _ (singleton_subset_iff.mpr mi) works)))
      refine ⟨insert a L,by rw [card_insert_of_notMem new,card],?_⟩
      intro b hb
      rcases mem_insert.mp hb with rfl|m
      · exact ⟨A,sub.trans (ok false).1,sz,works⟩
      · obtain ⟨B,sb,cb,wb⟩ := keep b m
        exact ⟨B,sb.trans (ok true).1,cb,wb⟩

theorem exactStates (full : S.card = 60+49*n) (β : Type) [Fintype β] :
    Fits S n β ↔ n+1 ≤ Fintype.card β := by
  refine ⟨?_,sufficient full β⟩
  rintro ⟨menu,p,h,u⟩
  obtain ⟨L,c,_⟩ := independent menu p h full u
  exact c ▸ card_le_univ L

theorem exactBits (full : S.card = 60+49*n) (m : ℕ) :
    Fits S n (Bits m) ↔ n+1 ≤ 2^m := by
  rw [exactStates full]
  simp [Bits,Fintype.card_fun]

end DeepThought.ProbeRank
