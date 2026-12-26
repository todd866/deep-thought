import SenderMemory
namespace DeepThought.PhasePort
open DyadicReplay SenderMemory
open scoped Classical
noncomputable section

theorem rescale (d t : ℕ) : pulseAt (2^d*t) = pulseAt t := by
  apply Bool.eq_iff_iff.mpr
  simp only [pulseAt,decide_eq_true_eq]
  constructor
  · rintro ⟨j,e⟩
    have pos : 0 < t := by
      by_contra! h
      rw [show t = 0 by omega,mul_zero] at e
      exact (pow_ne_zero j (by decide : (2:ℕ) ≠ 0)) e.symm
    have le : d ≤ j := by
      by_contra! l
      have g := Nat.pow_lt_pow_right (by decide : 1 < 2) l
      have a := Nat.le_mul_of_pos_right (2^d) pos
      omega
    refine ⟨j-d, Nat.eq_of_mul_eq_mul_left (show 0 < 2^d by positivity) ?_⟩
    rw [← pow_add,Nat.add_sub_of_le le,e]
  · rintro ⟨j,rfl⟩
    exact ⟨d+j,(pow_add _ _ _).symm⟩

variable {Y H : Type} (G : Y × H → Y × H) (emit : Y × H → Bool)
    (y : Y) (h : H)

def block (r : ℕ) (u : Y) := (G^[r] (u,h)).1

theorem sampling (r : ℕ) (reset : ∀ u, (G^[r] (u,h)).2 = h) (t : ℕ) :
    G^[r*t] (y,h) = ((block G h r)^[t] y,h) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,add_comm,Function.iterate_add_apply,ih,
      Function.iterate_succ_apply' (block G h r)]
    exact Prod.ext rfl (reset _)

theorem subclock (d n : ℕ) (reset : ∀ u, (G^[2^d] (u,h)).2 = h)
    (ok : sends G emit (y,h) (2^d*n)) :
    sends (block G h (2^d)) (fun u => emit (u,h)) y n := by
  intro t lt
  have e := ok (2^d*t) (Nat.mul_lt_mul_of_pos_left lt (by positivity))
  rw [sampling G y h _ reset,rescale] at e
  exact e

variable [Fintype Y]

theorem ordinary_cost (d k : ℕ) (large : 4 ≤ 2^k)
    (reset : ∀ u, (G^[2^d] (u,h)).2 = h)
    (ok : sends G emit (y,h) (2^d*(2^k*2))) :
    2^k+2 ≤ Fintype.card Y :=
  ordinary _ _ _ k large (subclock G emit y h d _ reset ok)

variable [Fintype H]

theorem reversible_cost (d k : ℕ) (large : 4 ≤ 2^k)
    (size : Fintype.card H = 2^d) (many : 2 ≤ 2^d)
    (rev : Function.Injective G) (ok : sends G emit (y,h) (2^d*(2^k*2))) :
    2^k*2 ≤ Fintype.card Y := by
  have big : 4 ≤ 2^(d+k) := by
    rw [pow_add]
    exact large.trans (Nat.le_mul_of_pos_left _ (by omega))
  rw [← mul_assoc,← pow_add] at ok
  have c := SenderMemory.reversible G emit (y,h) (d+k) big ok rev
  rw [Fintype.card_prod,size,pow_add,mul_assoc,mul_comm (Fintype.card Y)] at c
  by_contra! l
  have a := Nat.mul_le_mul_left (2^d) (show Fintype.card Y + 1 ≤ 2^k*2 by omega)
  rw [Nat.mul_add,mul_one] at a
  omega

-- An unread part of the receiver evolves by a permutation for each
-- observed state. It cannot repair a collision of observed states.
theorem lift_iff {Z W : Type} [Nonempty W] (g : Z → Z)
    (f : Z → Equiv.Perm W) :
    Function.Injective (fun z : Z × W => (g z.1, f z.1 z.2)) ↔
    Function.Injective g := by
  constructor
  · intro inj a b e
    obtain ⟨w⟩ := ‹Nonempty W›
    have r : (a,(f a).symm w) = (b,(f b).symm w) := inj (by simp [e])
    exact (Prod.mk.inj r).1
  · rintro inj ⟨a,x⟩ ⟨b,y'⟩ e
    simp only [Prod.mk.injEq] at e
    have r := inj e.1
    subst b
    exact Prod.ext rfl ((f a).injective e.2)

def reg (t : ℕ) := (trace t).1

theorem unbordered (k : ℕ) (init : reg 0 = reg (2^k)) (d : ℕ)
    (pos : 0 < d) (lt : d < 2^k*2+1) :
    ∃ t, t+d < 2^k*2+1 ∧ reg t ≠ reg (t+d) := by
  have diff (n : ℕ) (a : 2^k < n) (b : n ≤ 2^k*2) :
      reg (2^k) ≠ reg n := by
    unfold reg
    rw [TolerantReplay.constant_run k n a b]
    exact changes k
  by_cases l : d ≤ 2^k
  · exact ⟨2^k,by omega,diff _ (by omega) (by omega)⟩
  · exact ⟨0,by omega,by rw [init]; exact diff _ (by omega) (by omega)⟩

variable (J : Y × Bool → Y × Bool) (z : Y × Bool)

theorem register_rev (k : ℕ) (init : reg 0 = reg (2^k))
    (rev : Function.Injective J)
    (ok : ∀ t < 2^k*2+1, (J^[t] z).2 = reg t) (b : Bool) :
    ((Finset.range (2^k*2+1)).filter (fun t => reg t = b)).card ≤ Fintype.card Y :=
  feedback J z reg _ rev ok (unbordered k init) b

theorem register_general (k : ℕ) (hp : 4 ≤ 2^k)
    (ok : ∀ t < 2^k*2+1, (J^[t] z).2 = reg t) (b : Bool) :
    ((Finset.range (2^k+2)).filter (fun t => reg t = b)).card ≤ Fintype.card Y := by
  let S := (Finset.range (2^k+2)).filter (fun t => reg t = b)
  let sig := fun p : Y × Bool => p.2 ^^ (J p).2
  have send : sends J sig z (2^k*2) := by
    intro t ht
    unfold sig
    rw [← Function.iterate_succ_apply' J t z,ok _ (by omega),ok _ (by omega)]
    exact extract t
  let enc (i : ↥S) := (J^[i.val] z).1
  have inj : Function.Injective enc := by
    intro i j e
    obtain ⟨a,p⟩ := Finset.mem_filter.mp i.property
    obtain ⟨c,q⟩ := Finset.mem_filter.mp j.property
    have u := Finset.mem_range.mp a
    have v := Finset.mem_range.mp c
    have eq : J^[i.val] z = J^[j.val] z :=
      Prod.ext e (by rw [ok _ (by omega),ok _ (by omega),p,q])
    apply Subtype.ext
    rcases lt_trichotomy i.val j.val with l|m|g
    · exact (early J sig z k _ _ hp send l (by omega) eq).elim
    · exact m
    · exact (early J sig z k _ _ hp send g (by omega) eq.symm).elim
  simpa [S] using Fintype.card_le_of_injective enc inj

end
end DeepThought.PhasePort
