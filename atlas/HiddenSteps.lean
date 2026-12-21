import Seven
namespace DeepThought.HiddenSteps
open PackedPhase Twist PhaseCommand Rigid Finset
open scoped Fin.CommRing
noncomputable section
local instance : Fact (0 < (50:ℝ)) := ⟨by norm_num⟩

theorem integrate (d : Label → Label) (z : ∑ i, d i = 0) :
    ∃ f : Label → Label, ∀ x, f (x+8) - f x = d x := by
  let g (n : ℕ) := ∑ j ∈ range n, d ((j:Label)*8)
  have inv : ∀ x : Label, x * -18 * 8 = x := fun x => by
    rw [mul_assoc,show (-18:Label)*8 = 1 by decide,mul_one]
  let e : Equiv.Perm Label := ⟨fun x => x*8,fun x => x * -18,
    fun x => by change x*8* -18 = x; rw [mul_assoc,show (8:Label)* -18 = 1 by decide,mul_one],inv⟩
  have close : g 145 = 0 := by
    have t := (Equiv.sum_comp e d).trans z
    unfold g
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [Fin.cast_val_eq_self]
    exact t
  refine ⟨fun x => g (x * -18).val,fun x => ?_⟩
  change g ((x+8)* -18).val - g (x* -18).val = d x
  rw [add_mul,show (8:Label)* -18 = 1 by decide]
  have next (i : Label) : g (i+1).val = g (i.val+1) := by
    rw [Fin.val_add]
    by_cases h : i.val+1 < 145
    · simp [Nat.mod_eq_of_lt h]
    · rw [show i.val+1 = 145 by omega,close]
      simp [g,show i.val+1 = 145 by omega]
  rw [next]
  unfold g
  rw [sum_range_succ,Fin.cast_val_eq_self,inv,add_sub_cancel_left]

def cover (s : Finset Label) := s.biUnion fun x =>
  (range 7).image fun j : ℕ => x + (j:Label)*8

theorem size (s : Finset Label) : (cover s).card ≤ s.card * 7 := by
    unfold cover
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _x ∈ s, (7:ℕ) := ?_
      _ = s.card * 7 := by simp
    apply sum_le_sum
    intro x _
    exact card_image_le.trans (le_of_eq (card_range 7))

theorem enough (s : Finset Label) (u : (cover s).card ≤ 136) :
    ∃ a : Finset Label, a.card = 9 ∧ a ⊆ (cover s)ᶜ := by
  have w : 9 ≤ ((cover s)ᶜ).card := by
    rw [card_compl,show Fintype.card Label = 145 by simp [Label]]
    omega
  obtain ⟨a,ha,b⟩ := exists_subset_card_eq w
  exact ⟨a,b,ha⟩

def delta (a : Finset Label) (b x : Label) : Label :=
  8 - (if x ∈ a then 16 else 0) - (if x = b then 1 else 0)

theorem closes (a : Finset Label) (b : Label) (n : a.card = 9) :
    ∑ x, delta a b x = 0 := by
  unfold delta
  rw [sum_sub_distrib,sum_sub_distrib,← sum_filter]
  simp [n,Label]
  decide

def same (f : Label → Label) (x k : Label) :=
  dist (orbit (f (x+k))) (orbit (f x)) = dist (orbit (x+k)) (orbit x)

def winds (f : Label → Label) (n : ℤ) :=
  ∃ u : Label → ℤ, (∀ x, |u x| ≤ 72 ∧ (u x : Label) = f (x+8) - f x) ∧
    ∑ x, u x = 145*n

theorem unique {f : Label → Label} {m n : ℤ} (a : winds f m) (b : winds f n) : m = n := by
  obtain ⟨u,hu,eu⟩ := a
  obtain ⟨v,hv,ev⟩ := b
  have eq : u = v := by
    funext x
    have h := (hu x).2.trans (hv x).2.symm
    have z := congrArg Fin.val h
    simp only [Fin.val_intCast] at z
    have p := abs_le.mp (hu x).1
    have q := abs_le.mp (hv x).1
    omega
  rw [eq,ev] at eu
  omega

theorem original : winds id 8 := by
  refine ⟨fun _ => 8,fun x => ⟨by norm_num,?_⟩,?_⟩
  · simp
  · simp [Label]

theorem changed (a : Finset Label) (b : Label) (n : a.card = 9)
    (f : Label → Label) (r : ∀ x, f (x+8) - f x = delta a b x) : winds f 7 := by
  refine ⟨fun x => 8 - (if x ∈ a then 16 else 0) - (if x = b then 1 else 0),?_,?_⟩
  · intro x
    constructor
    · simp only; split_ifs <;> decide
    · rw [r]; simp [delta]
  · rw [sum_sub_distrib,sum_sub_distrib,← sum_filter]
    simp [n,Label]

theorem hidden (s : Finset Label) (h : (cover s).card ≤ 136) :
    ∃ f : Label → Label, (∀ x, same f x 8) ∧ (∀ x ∈ s, same f x 56) ∧
      f ∉ Set.range op ∧ winds f 7 := by
  obtain ⟨a,n,ha⟩ := enough s h
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < a.card by omega)
  obtain ⟨f,r⟩ := integrate _ (closes a b n)
  refine ⟨f,?_,?_,?_,changed a b n f r⟩
  · intro x
    unfold same
    rw [metric,metric,r,add_sub_cancel_left]
    by_cases e : x = b
    · subst x; simp only [delta,hb,ite_true]
      rw [show width (8-16-1) = width 8 by decide]
    by_cases t : x ∈ a
    · simp only [delta,t,e,ite_true,ite_false]
      rw [show width (8-16-0) = width 8 by decide]
    · simp [delta,t,e]
  · intro x hx
    have walk (j : ℕ) (hj : j ≤ 7) : f (x+j*8) = f x+j*8 := by
      induction j with
      | zero => simp
      | succ j ih =>
        have m : x+(j:Label)*8 ∈ cover s :=
          mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩⟩
        have out : x+(j:Label)*8 ∉ a := fun v => mem_compl.mp (ha v) m
        have ne : x+(j:Label)*8 ≠ b := fun e => out (e.symm ▸ hb)
        have p := r (x+(j:Label)*8)
        simp [delta,out,ne] at p
        rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,← add_assoc,
            sub_eq_iff_eq_add.mp p,ih (by omega)]
        ring
    have q := walk 7 le_rfl
    norm_num at q
    unfold same
    rw [metric,metric,q,add_sub_cancel_left,add_sub_cancel_left]
  · rintro ⟨c,eq⟩
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (a.erase b).card by rw [card_erase_of_mem hb,n]; decide)
    obtain ⟨ne,ym⟩ := mem_erase.mp hy
    have k : delta a b b = delta a b y := by
      rw [← r,← r,← eq]
      unfold op; ring
    simp only [delta,hb,ym,ne,ite_true,ite_false] at k
    exact (by decide : (8:Label)-16-1 ≠ 8-16-0) k

theorem lower (s : Finset Label)
    (cert : ∀ f, (∀ x, same f x 8) → (∀ x ∈ s, same f x 56) → f ∈ Set.range op) :
    137 ≤ (cover s).card ∧ 20 ≤ s.card := by
  have u : 137 ≤ (cover s).card := by
    by_contra! h
    obtain ⟨f,p,q,r⟩ := hidden s (by omega)
    exact r.1 (cert f p q)
  exact ⟨u,by have := size s; omega⟩

end
end DeepThought.HiddenSteps
