import SelectorSkip
namespace DeepThought.SelectorLimit
open Finset DeepThought.SelectorReuse DeepThought.SelectorAge DeepThought.SelectorClock
open scoped Classical
noncomputable section
variable {C : Type} [Fintype C] (tag : List W → C) (rev : Reversible tag)
include rev

theorem images (n : ℕ) :
    ∃ f g : Equiv.Perm C, (∀ x ∈ layers n,
      tag (x ++ [3]) = f (tag x) ∧ tag (x ++ [1,2]) = g (tag x)) ∧
      states tag (n+1) = (states tag n).image f ∪ (states tag n).image g := by
  obtain ⟨f,g,u⟩ := rev n
  refine ⟨f,g,u,?_⟩
  unfold states
  rw [layers,image_union,image_image,image_image,image_image,image_image]
  exact congrArg₂ (· ∪ ·) (image_congr fun x hx => (u x hx).1)
    (image_congr fun x hx => (u x hx).2)

theorem shortPath (n : ℕ) (c : C) (hc : c ∈ states tag n) :
    ∃ x ∈ layers n, tag x = c ∧ x.length + 1 ≤ n + (states tag n).card := by
  induction n generalizing c with
  | zero =>
    simp [states,layers] at hc ⊢
    exact hc.symm
  | succ n ih =>
    obtain ⟨f,g,u,eq⟩ := images tag rev n
    have sub : (states tag n).image f ⊆ states tag (n+1) := by rw [eq]; exact subset_union_left
    by_cases b : c ∈ (states tag n).image f
    · obtain ⟨d,hd,rfl⟩ := mem_image.mp b
      obtain ⟨x,hx,rfl,e⟩ := ih d hd
      have a := card_le_card sub
      rw [card_image_of_injective _ f.injective] at a
      refine ⟨x ++ [3],mem_union_left _ (mem_image_of_mem _ hx),(u x hx).1,?_⟩
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    have a := card_lt_card (show (states tag n).image f ⊂ states tag (n+1) from
      ⟨sub,fun back => b (back hc)⟩)
    rw [card_image_of_injective _ f.injective] at a
    rw [eq] at hc
    obtain ⟨d,hd,rfl⟩ := mem_image.mp ((mem_union.mp hc).resolve_left b)
    obtain ⟨x,hx,rfl,e⟩ := ih d hd
    refine ⟨x ++ [1,2],mem_union_right _ (mem_image_of_mem _ hx),(u x hx).2,?_⟩
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

theorem predecessor (n : ℕ) (c : C) (hc : c ∈ states tag (n+1)) :
    ∃ d ∈ states tag n, ∃ z : List W, z.length ≤ 2 ∧
      2 + (states tag n).card ≤ z.length + (states tag (n+1)).card ∧
      ∀ y ∈ layers n, tag y = d → y ++ z ∈ layers (n+1) ∧ tag (y ++ z) = c := by
  obtain ⟨f,g,u,eq⟩ := images tag rev n
  have sub : (states tag n).image g ⊆ states tag (n+1) := by rw [eq]; exact subset_union_right
  by_cases b : c ∈ (states tag n).image g
  · obtain ⟨d,hd,rfl⟩ := mem_image.mp b
    have a := card_le_card sub
    rw [card_image_of_injective _ g.injective] at a
    refine ⟨d,hd,[1,2],by decide,Nat.add_le_add_left a 2,fun y hy e => ?_⟩
    exact ⟨mem_union_right _ (mem_image_of_mem _ hy),by rw [(u y hy).2,e]⟩
  have a := card_lt_card (show (states tag n).image g ⊂ states tag (n+1) from
    ⟨sub,fun back => b (back hc)⟩)
  rw [card_image_of_injective _ g.injective] at a
  rw [eq] at hc
  obtain ⟨d,hd,rfl⟩ := mem_image.mp ((mem_union.mp hc).resolve_right b)
  refine ⟨d,hd,[3],by decide,by simp; omega,fun y hy e => ?_⟩
  exact ⟨mem_union_left _ (mem_image_of_mem _ hy),by rw [(u y hy).1,e]⟩

variable {N e : ℕ} (clock : Register → C → ℕ)
    (ok : ∀ x : List W, x.length ≤ N → Nat.dist (clock (reg x) (tag x)) x.length ≤ e)
include ok

omit rev in
theorem near {n : ℕ} {x y : List W} (hx : x ∈ layers n) (hy : y ∈ layers n)
    (a : x.length ≤ N) (b : y.length ≤ N) (same : tag x = tag y) :
    y.length ≤ x.length + 2*e := by
  have l := ok x a
  have r := ok y b
  rw [(envelopeLayer _ _ hx).2.2,same,Nat.dist] at l
  rw [(envelopeLayer _ _ hy).2.2,Nat.dist] at r
  omega

theorem safeLong (small : Fintype.card C ≤ N/2-e) (d : ℕ) (hd : d ≤ e)
    (x : List W) (hx : x ∈ layers (N/2+d)) (room : x.length + 2*e*(d+1) ≤ N) :
    ∃ y ∈ layers (N/2+d), tag y = tag x ∧ y.length ≤ N ∧
      2*(N/2+d)+1 ≤ y.length + (states tag (N/2+d)).card := by
  induction d generalizing x with
  | zero =>
    obtain ⟨y,hy,a,b⟩ := longPath tag rev (N/2) (tag x) (mem_image_of_mem _ hx)
    have := (envelopeLayer _ _ hy).2.1
    exact ⟨y,hy,a,by omega,b⟩
  | succ d ih =>
    obtain ⟨c,hc,z,hz,inc,ext⟩ := predecessor tag rev (N/2+d) (tag x) (mem_image_of_mem _ hx)
    obtain ⟨w,hw,ew,sw⟩ := shortPath tag rev _ _ hc
    obtain ⟨hwz,ewz⟩ := ext w hw ew
    have card := card_le_univ (states tag (N/2+d))
    have positive : 0 < Fintype.card C := Fintype.card_pos_iff.mpr ⟨c⟩
    have wz : (w ++ z).length ≤ N := by rw [List.length_append]; omega
    rw [Nat.mul_succ] at room
    have pad : 2*e ≤ 2*e*(d+1) := by rw [Nat.mul_succ]; omega
    have a := near tag clock ok hx hwz (by omega) wz ewz.symm
    rw [List.length_append] at a
    obtain ⟨v,hv,ev,lv,b⟩ := ih (by omega) w hw (by omega)
    have q := near tag clock ok hw hv (by rw [List.length_append] at wz; omega) lv ev.symm
    obtain ⟨hvz,evz⟩ := ext v hv (ev.trans ew)
    refine ⟨v ++ z,hvz,evz,?_,?_⟩
    · rw [List.length_append]; omega
    · change 2*(N/2+d+1)+1 ≤ (v++z).length + (states tag (N/2+d+1)).card
      rw [List.length_append]; omega

theorem sharpLower (large : e + 2*e*(e+1) ≤ N/2) :
    N/2-e+1 ≤ Fintype.card C := by
  by_contra! h
  obtain ⟨x,hx,l⟩ := shortest (N/2+e)
  obtain ⟨y,hy,eq,b,m⟩ := safeLong tag rev clock ok (by omega) e le_rfl x hx (by omega)
  have := near tag clock ok hx hy (by omega) b eq.symm
  have c := card_le_univ (states tag (N/2+e))
  omega
end
end DeepThought.SelectorLimit
