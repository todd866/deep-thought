import TorusPatch
namespace DeepThought.PairBudget
open PhaseClearance TorusPatch Finset
noncomputable section
local instance : Fact (0 < (50:ℝ)) := ⟨by norm_num⟩

def allowed (f : Space 2 → Space 2) (x z : Space 2) :=
  ∃ y, dist (f x) y ≤ 8 ∧ dist (f y) z ≤ 8

theorem idle (f : Space 2 → Space 2) (x : Space 2) : allowed f x (f (f x)) :=
  ⟨f x,by simp,by simp⟩

theorem toward (x y : Space 2) : ∃ u v, dist x u ≤ 8 ∧ dist y v ≤ 8 ∧
    dist u v ≤ max 0 (dist x y-16) := by
  let t := min 8 (dist x y/2)
  have h0 : 0 ≤ t := le_min (by norm_num) (by positivity)
  have h1 : t ≤ 8 := min_le_left _ _
  have h2 : t ≤ dist x y/2 := min_le_right _ _
  obtain ⟨u,a,b⟩ := torusCut x y t h0 (by linarith)
  obtain ⟨v,e,g⟩ := torusCut y u t h0 (by rw [dist_comm]; linarith)
  rw [dist_comm v u,dist_comm y u,b] at g
  refine ⟨u,v,a.le.trans h1,e.le.trans h1,?_⟩
  unfold t at g
  rw [g]
  simp only [min_def,max_def]
  split_ifs <;> linarith

theorem reduce [DecidableEq (Space 2)] (f : Space 2 → Space 2)
    (lip : ∀ x y, dist (f x) (f y) ≤ 18*dist x y)
    (s : Finset (Space 2)) (h : 5 < s.card) :
    ∃ g : Space 2 → Space 2, (∀ x, allowed f x (g x)) ∧ (s.image g).card < s.card := by
  have size : 6 ≤ Fintype.card ↥s := by simpa
  let points := fun i : Fin 6 => (Fintype.equivFin ↥s).symm (Fin.castLE size i)
  let p := fun i => f (points i).val
  obtain ⟨i,j,ne,u,v⟩ := FivePhase.six (fun i => coord (p i 0)) (fun i => coord (p i 1))
    (fun _ => window _)
  have near : dist (p i) (p j) ≤ 50/3 := by
    apply combine _ _ _ (by norm_num)
    intro k
    fin_cases k
    · exact nearby _ _ u
    · exact nearby _ _ v
  have neq : (points i).val ≠ (points j).val := by
    intro e
    have w := (Fintype.equivFin ↥s).symm.injective (show points i = points j from Subtype.ext e)
    exact ne (Fin.ext (congrArg (fun t : Fin (Fintype.card ↥s) => t.val) w))
  obtain ⟨x,y,hx,hy,d⟩ := toward (p i) (p j)
  obtain ⟨z,t,hz,ht,e⟩ := toward (f x) (f y)
  have w : dist x y ≤ 2/3 := le_trans d (max_le (by norm_num) (by linarith))
  have q : z = t := dist_le_zero.mp (le_trans e (max_le le_rfl (by linarith [lip x y])))
  subst t
  let g := fun a => if a=(points i).val ∨ a=(points j).val then z else f (f a)
  refine ⟨g,?_,lt_of_le_of_ne card_image_le ?_⟩
  · intro a
    by_cases b : a=(points i).val ∨ a=(points j).val
    · simp only [g,ite_eq_left b]
      rcases b with rfl|rfl
      · exact ⟨x,hx,hz⟩
      · exact ⟨y,hy,ht⟩
    · simpa [g,b] using idle f a
  · intro e
    exact neq (card_image_iff.mp e (points i).property (points j).property (by simp [g]))

variable {I : Type} {d : ℕ}
abbrev Blocks (d : ℕ) := Fin d → Space 2

theorem componentB (x y : Blocks d) (i : Fin d) : dist (x i) (y i) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  exact norm_le_pi_norm (x-y) i

theorem combineB (x y : Blocks d) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ i, dist (x i) (y i) ≤ r) : dist x y ≤ r := by
  rw [dist_eq_norm]
  exact (pi_norm_le_iff_of_nonneg hr).mpr (fun i => by rw [Pi.sub_apply,← dist_eq_norm]; exact h i)

theorem pairPower [Fintype I] (T : Model (Blocks d)) (hl : T.L = 18) (hr : T.r = 8)
    (f : Fin d → Space 2 → Space 2) (hf : ∀ x j, T.F x j = f j (x j))
    (A : I → Set (Blocks d)) (a : ∀ i, Guard T (A i))
    (dis : ∀ i j, i ≠ j → Disjoint (A i) (A j)) : Fintype.card I ≤ 5^d := by
  classical
  have lip (i : Fin d) (x y : Space 2) : dist (f i x) (f i y) ≤ 18*dist x y := by
    let u : Blocks d := fun _ => x
    let v : Blocks d := fun _ => y
    have p := (componentB _ _ i).trans (T.forward u v)
    rw [hf,hf,hl] at p
    exact le_trans p (mul_le_mul_of_nonneg_left (combineB u v _ dist_nonneg (fun _ => le_rfl)) (by norm_num))
  let vals := fun (x : I → Blocks d) (j : Fin d) => univ.image (fun i => x i j)
  let P := fun k => ∃ x : I → Blocks d, (∀ i, x i ∈ A i) ∧ (∑ j, (vals x j).card) = k
  choose w hw using fun i => (a i).inhabited
  have ex : ∃ k, P k := ⟨_,w,hw,rfl⟩
  obtain ⟨x,hx,minimal⟩ := Nat.find_spec ex
  have small (j : Fin d) : (vals x j).card ≤ 5 := by
    by_contra! h
    obtain ⟨g,hg,drop⟩ := reduce (f j) (lip j) (vals x j) h
    let G := fun k z => if k = j then g z else f k (f k z)
    have legal (k : Fin d) (z : Space 2) : allowed (f k) z (G k z) := by
      by_cases eq : k = j
      · subst k; simpa [G] using hg z
      · simp only [G,ite_eq_right eq]
        exact idle (f k) z
    let y := fun (i : I) (k : Fin d) => G k (x i k)
    have hy (i : I) : y i ∈ A i := by
      choose z hz using fun k => legal k (x i k)
      have mid : z ∈ A i := by
        apply (a i).holds _ (hx i)
        rw [hr]
        apply combineB _ _ _ (by norm_num)
        intro k
        rw [hf]
        exact (hz k).1
      apply (a i).holds z mid
      rw [hr]
      apply combineB _ _ _ (by norm_num)
      intro k
      rw [hf]
      exact (hz k).2
    have eq (k : Fin d) : vals y k = (vals x k).image (G k) := by
      unfold vals
      rw [image_image]
      rfl
    have lt : (∑ k, (vals y k).card) < ∑ k, (vals x k).card := by
      apply sum_lt_sum
      · intro k _
        rw [eq]
        exact card_image_le
      · refine ⟨j,mem_univ _,?_⟩
        rw [eq,show G j = g by funext z; simp [G]]
        exact drop
    rw [minimal] at lt
    exact (not_lt_of_ge (Nat.find_min' ex ⟨y,hy,rfl⟩)) lt
  let code : I → ∀ j, ↥(vals x j) := fun i j => ⟨x i j,mem_image_of_mem _ (mem_univ i)⟩
  have inj : Function.Injective code := by
    intro i j e
    have eq : x i = x j := by
      funext k
      exact congrArg Subtype.val (congrFun e k)
    by_contra ne
    exact Set.disjoint_left.mp (dis i j ne) (hx i) (by rw [eq]; exact hx j)
  have size := Fintype.card_le_of_injective code inj
  rw [Fintype.card_pi] at size
  apply le_trans size
  calc
    _ ≤ ∏ _k : Fin d, (5:ℕ) := by
      gcongr with k
      simpa using small k
    _ = _ := by simp

end
end DeepThought.PairBudget
