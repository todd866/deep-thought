import Mathlib

namespace DeepThought.OrderMemory
open scoped Classical
variable {A G : Type} [Group G] (letter : A → G)

def run (w : List A) := (w.map letter).prod

theorem join (u v : List A) : run letter (u ++ v) = run letter u * run letter v := by
  simp [run,List.prod_append]

def outputs (b : List A) : Set G := {g | ∃ w, w.Perm b ∧ run letter w = g}

theorem bound (b : List A) {g : G} (hg : g ∈ outputs letter b) :
    g * (run letter b)⁻¹ ∈ commutator G := by
  obtain ⟨w,hw,rfl⟩ := hg
  rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one]
  unfold run
  rw [map_list_prod,map_list_prod]
  exact ((hw.map letter).map _).prod_eq

theorem upper (b : List A) : Nonempty (outputs letter b ↪ commutator G) := by
  refine ⟨⟨fun g => ⟨_,bound letter b g.property⟩,?_⟩⟩
  intro x y h
  exact Subtype.ext (mul_right_cancel (congrArg Subtype.val h))

variable (generates : Function.Surjective (run letter))

include generates in
theorem balanced {g : G} (hg : g ∈ commutator G) :
    ∃ b, run letter b = 1 ∧ g ∈ outputs letter b := by
  rw [commutator_eq_closure] at hg
  induction hg using Subgroup.closure_induction with
  | one => exact ⟨[],rfl,[],List.Perm.refl _,rfl⟩
  | mem z hz =>
    obtain ⟨x,y,rfl⟩ := hz
    obtain ⟨u,hu⟩ := generates x
    obtain ⟨v,hv⟩ := generates y
    obtain ⟨r,hr⟩ := generates (x⁻¹ * y⁻¹)
    refine ⟨(v ++ u) ++ r,?_,(u ++ v) ++ r,List.perm_append_comm.append_right _,?_⟩
    · rw [join,join,hv,hu,hr]; group
    · rw [join,join,hu,hv,hr,commutatorElement_def]; group
  | mul x y _ _ ix iy =>
    obtain ⟨b,hb,u,pu,hu⟩ := ix
    obtain ⟨c,hc,v,pv,hv⟩ := iy
    exact ⟨b ++ c,by rw [join,hb,hc,one_mul],u ++ v,pu.append pv,by rw [join,hu,hv]⟩
  | inv x _ ix =>
    obtain ⟨b,hb,u,pu,hu⟩ := ix
    obtain ⟨v,hv⟩ := generates x⁻¹
    exact ⟨u ++ v,by rw [join,hu,hv,mul_inv_cancel],b ++ v,pu.symm.append_right _,
      by rw [join,hb,hv,one_mul]⟩

include generates in
theorem common (S : Finset (commutator G)) :
    ∃ b, run letter b = 1 ∧ ∀ g ∈ S, g.val ∈ outputs letter b := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[],rfl,by simp⟩
  | insert x s _ ih =>
    obtain ⟨b,hb,u,pu,hu⟩ := balanced letter generates x.property
    obtain ⟨c,hc,all⟩ := ih
    refine ⟨b ++ c,by rw [join,hb,hc,one_mul],?_⟩
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | h
    · exact ⟨u ++ c,pu.append_right _,by rw [join,hu,hc,mul_one]⟩
    · obtain ⟨v,pv,hv⟩ := all g h
      exact ⟨b ++ v,pv.append_left _,by rw [join,hb,hv,one_mul]⟩

include generates in
theorem sharp [Finite (commutator G)] :
    ∃ b, outputs letter b = (commutator G : Set G) := by
  let _ := Fintype.ofFinite (commutator G)
  obtain ⟨b,hb,h⟩ := common letter generates Finset.univ
  refine ⟨b,Set.ext fun g => ⟨fun hg => ?_,fun hg => h ⟨g,hg⟩ (Finset.mem_univ _)⟩⟩
  simpa [hb] using bound letter b hg

/- A readout may use any side information invariant under reordering. -/
include generates in
theorem memory [Finite (commutator G)] {M R : Type} (record : List A → R)
    (same : ∀ u v, u.Perm v → record u = record v)
    (store : List A → M) (read : R → M → G)
    (exactRead : ∀ w, read (record w) (store w) = run letter w) :
    Nonempty (commutator G ↪ M) := by
  obtain ⟨b,hb⟩ := sharp letter generates
  have reach : ∀ g : commutator G, ∃ w, w.Perm b ∧ run letter w = g.val := by
    intro g
    change g.val ∈ outputs letter b
    rw [hb]
    exact g.property
  choose word perm value using reach
  have dec (g : commutator G) : read (record b) (store (word g)) = g.val := by
    rw [← same _ _ (perm g),exactRead,value]
  refine ⟨⟨fun g => store (word g),?_⟩⟩
  intro x y h
  apply Subtype.ext
  rw [← dec x,← dec y]
  exact congrArg (read (record b)) h

/-- Stored offset relative to a public reference order. -/
def offset (w b : List A) (h : w.Perm b) : commutator G :=
  ⟨_,bound letter b ⟨w,h,rfl⟩⟩

theorem recover (w b : List A) (h : w.Perm b) :
    (offset letter w b h).val * run letter b = run letter w := by
  change run letter w * (run letter b)⁻¹ * run letter b = _
  group

/-- Given the old and new reference orders and input block v, the
private update is right multiplication by an element independent of w. -/
theorem advance (w b v c : List A) (h : w.Perm b) (k : (b ++ v).Perm c) :
    offset letter (w ++ v) c ((h.append_right v).trans k) =
    offset letter w b h * offset letter (b ++ v) c k := by
  apply Subtype.ext
  change run letter (w ++ v) * (run letter c)⁻¹ =
    run letter w * (run letter b)⁻¹ * (run letter (b ++ v) * (run letter c)⁻¹)
  rw [join,join]
  group

end DeepThought.OrderMemory
