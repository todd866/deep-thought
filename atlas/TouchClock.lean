import NoCue
namespace DeepThought.TouchClock
open Function DeepThought.JitterWidth DeepThought.NoCue
variable {S : Type} {p w : ℕ}

theorem join {A B : Type} {f : A → S} {g : B → S} (hf : Injective f) (hg : Injective g)
    (apart : ∀ i j, f i ≠ g j) : Injective (Sum.elim f g) := by
  rintro (i|i) (j|j) e
  · exact congrArg Sum.inl (hf e)
  · exact (apart i j e).elim
  · exact (apart j i e.symm).elim
  · exact congrArg Sum.inr (hg e)

theorem active (u v : Equiv.Perm S) (x : S) (w a t : ℕ) (ht : t ≤ w) :
    advance u v w a (a+t) x = v^[t] (u^[a] x) := by
  rw [advance,Nat.sub_eq_zero_of_le (by omega : a+t ≤ a+w),iterate_zero_apply,
    Nat.add_sub_cancel_left,min_eq_right ht,min_eq_left (by omega : a ≤ a+t)]

-- A single decoder must work across different possible histories.
def Decodes (u v : Equiv.Perm S) (x : S) (w p : ℕ) :=
  ∀ a < w, ∀ c < w, ∀ b < w, ∀ i < p, ∀ j < p,
    advance u v w a i x ≠ advance u v w b j (advance u v w c p x)

theorem floor [Fintype S] (u v : Equiv.Perm S) (x : S) (hw : 0 < w)
    (hp : p+1 = w+w) (ok : Decodes u v x w p) : p+p ≤ Fintype.card S := by
  let z := u^[w-1] x
  let y := v^[w] z
  let s := advance u v w 0 p x
  have endEq : advance u v w (w-1) p x = y := by
    rw [show p = w-1+w by omega,active _ _ _ _ _ _ le_rfl]
  have first (a i : ℕ) (ha : a < w) (hi : i < w) (c b j : ℕ)
      (hc : c < w) (hb : b < w) (hj : j < w) :
      v^[i] (u^[a] x) ≠ v^[j] (u^[b] (advance u v w c p x)) := by
    rw [← active u v x w a i hi.le,← active u v _ w b j hj.le]
    exact ok a ha c hc b hb (a+i) (by omega) (b+j) (by omega)
  have away (a i : ℕ) (ha : a < w) (hi : i < w) : v^[i] (u^[a] x) ≠ y := by
    have h := first a i ha hi (w-1) 0 0 (by omega) hw hw
    rwa [endEq,iterate_zero_apply,iterate_zero_apply] at h
  have avoid (i : ℕ) (hi : i < w) : v^[i] z ≠ y := away _ _ (by omega) hi
  have fresh (i j : ℕ) (lt : i < j) (hj : j < w) (e : v^[i] z = v^[j] z) : False := by
    have h := congrArg (v^[w-j]) e
    rw [← iterate_add_apply,← iterate_add_apply,Nat.sub_add_cancel hj.le] at h
    exact avoid _ (by omega) h
  let A : Fin w → S := fun a => u^[a.val] x
  let B : Fin (w-1) → S := fun i => v^[i.val+1] z
  have ai : Injective A := by
    have aux (a b : Fin w) (lt : a.val < b.val) (e : A a = A b) : False := by
      have h := congrArg (u^[w-1-b.val]) e
      unfold A at h
      rw [← iterate_add_apply,← iterate_add_apply,Nat.sub_add_cancel (by omega : b.val ≤ w-1)] at h
      have bad := ok (w-1-b.val+a.val) (by omega) (w-1) (by omega) 0 hw
        (w-1-b.val+a.val+w) (by omega) 0 (by omega)
      rw [active _ _ _ _ _ _ le_rfl,h,endEq] at bad
      exact bad (by simp [advance,y,z])
    intro a b e
    rcases lt_trichotomy a.val b.val with h|h|h
    · exact (aux a b h e).elim
    · exact Fin.ext h
    · exact (aux b a h e.symm).elim
  have bi : Injective B := by
    intro i j e
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (fresh (i.val+1) (j.val+1) (by omega) (by omega) e).elim
    · exact Fin.ext h
    · exact (fresh (j.val+1) (i.val+1) (by omega) (by omega) e.symm).elim
  have ab (a : Fin w) (i : Fin (w-1)) : A a ≠ B i := by
    intro e
    apply away a.val (w-(i.val+1)) a.isLt (by omega)
    change v^[_] (A a) = _
    rw [e]
    unfold B
    rw [← iterate_add_apply,Nat.sub_add_cancel (by omega : i.val+1 ≤ w)]
  let C : Fin w → S := fun b => v^[w-1] (u^[b.val] s)
  let D : Fin (w-1) → S := fun j => v^[j.val] y
  have ci : Injective C := by
    have aux (a b : Fin w) (lt : a.val < b.val) (e : C a = C b) : False := by
      have h : u^[a.val] s = u^[b.val] s := (v.injective.iterate _) e
      have back : u^[p-w-(b.val-a.val)] (v^[w] x) = s := by
        apply u.injective.iterate b.val
        rw [← iterate_add_apply,← h]
        unfold s
        simp only [advance,Nat.zero_min,Nat.sub_zero,Nat.zero_add,
          min_eq_left (by omega : w ≤ p),iterate_zero_apply,← iterate_add_apply,
          show b.val+(p-w-(b.val-a.val)) = a.val+(p-w) by omega]
      have bad := ok 0 hw 0 hw 0 hw (p-(b.val-a.val)) (by omega) 0 (by omega)
      simp only [advance,Nat.zero_min,Nat.sub_zero,Nat.zero_add,Nat.zero_sub,Nat.min_zero,
        min_eq_left (by omega : w ≤ p-(b.val-a.val)),iterate_zero_apply,
        show p-(b.val-a.val)-w = p-w-(b.val-a.val) by omega] at bad
      apply bad
      simpa [s,advance] using back
    intro a b e
    rcases lt_trichotomy a.val b.val with h|h|h
    · exact (aux a b h e).elim
    · exact Fin.ext h
    · exact (aux b a h e.symm).elim
  have di : Injective D := by
    intro i j e
    have h : v^[i.val] z = v^[j.val] z := by
      apply v.injective.iterate w
      unfold D y at e
      rwa [← iterate_add_apply,← iterate_add_apply,add_comm i.val,add_comm j.val,
        iterate_add_apply,iterate_add_apply] at e
    rcases lt_trichotomy i.val j.val with l|l|l
    · exact (fresh _ _ l (by omega) h).elim
    · exact Fin.ext l
    · exact (fresh _ _ l (by omega) h.symm).elim
  have cd (b : Fin w) (j : Fin (w-1)) : C b ≠ D j := by
    intro e
    have h := first (w-1) (j.val+1) (by omega) (by omega) 0 b.val 0 hw b.isLt hw
    rw [iterate_zero_apply] at h
    apply h
    apply v.injective.iterate (w-1)
    change v^[w-1] (v^[j.val+1] z) = C b
    rw [e]
    unfold D y
    rw [← iterate_add_apply,← iterate_add_apply,show w-1+(j.val+1) = j.val+w by omega]
  have both := join (join ai bi ab) (join ci di cd) (by
    rintro (a|i) (b|j)
    · exact first a.val 0 a.isLt hw 0 b.val (w-1) hw b.isLt (by omega)
    · have h := first a.val 0 a.isLt hw (w-1) 0 j.val (by omega) hw (by omega)
      rw [endEq,iterate_zero_apply,iterate_zero_apply] at h
      exact h
    · exact first (w-1) (i.val+1) (by omega) (by omega) 0 b.val (w-1) hw b.isLt (by omega)
    · have h := first (w-1) (i.val+1) (by omega) (by omega) (w-1) 0 j.val (by omega) hw (by omega)
      rw [endEq,iterate_zero_apply] at h
      exact h)
  have bound := Fintype.card_le_of_injective _ both
  simp only [Fintype.card_sum,Fintype.card_fin] at bound
  omega

theorem uniform (hw : 0 < w) (fit : 2*w ≤ p) :
    Decodes (quiet p w) (pulse p w) ⟨0,by unfold NoCue.count; omega⟩ w p := by
  let x : Fin (NoCue.count p w) := ⟨0,by unfold NoCue.count; omega⟩
  intro a ha c hc b hb i hi j hj e
  have start := NoCue.first hw fit x rfl c p hc le_rfl
  have left := NoCue.first hw fit x rfl a i ha hi.le
  have right := NoCue.second fit (advance (quiet p w) (pulse p w) w c p x) (by omega) b j hb hj
  change advance _ _ _ _ _ x = advance _ _ _ _ _ (advance _ _ _ _ _ x) at e
  rw [e] at left
  omega

theorem counter (g : Equiv.Perm S) (x : S) (w a t : ℕ) :
    advance g g w a t x = g^[t] x := by
  rw [advance,← iterate_add_apply,← iterate_add_apply,
    show t-(a+w)+min w (t-a)+min a t = t by omega]

theorem attain (hp : 0 < p) (w : ℕ) :
    Decodes (turn (p+p) 0 (p+p)) (turn (p+p) 0 (p+p)) ⟨0,by omega⟩ w p := by
  intro a _ c _ b _ i hi j hj e
  rw [counter,counter,counter,← iterate_add_apply] at e
  have h := congrArg Fin.val e
  let x : Fin (p+p) := ⟨0,by omega⟩
  have hx : x.val = 0 := rfl
  have l := walk 0 (p+p) i x (by omega) (by omega) le_rfl
  have r := walk 0 (p+p) (j+p) x (by omega) (by omega) le_rfl
  rw [l,r] at h
  omega

def minimum (p w : ℕ) := if p+1 = w+w then p+p else NoCue.count p w

theorem exact_size (hw : 0 < w) (fit : w+w ≤ p+1) :
    (∀ (T : Type) [Fintype T] (u v : Equiv.Perm T) (x : T),
      Decodes u v x w p → minimum p w ≤ Fintype.card T) ∧
    (∃ (u v : Equiv.Perm (Fin (minimum p w))) (x : Fin (minimum p w)), Decodes u v x w p) := by
  by_cases h : p+1 = w+w
  · have hm : minimum p w = p+p := by simp [minimum,h]
    rw [hm]
    exact ⟨fun _ _ u v x ok => floor u v x hw h ok,
      ⟨turn (p+p) 0 (p+p),turn (p+p) 0 (p+p),⟨0,by omega⟩,attain (by omega : 0 < p) w⟩⟩
  · have hm : minimum p w = NoCue.count p w := by simp [minimum,h]
    rw [hm]
    refine ⟨?_,⟨quiet p w,pulse p w,⟨0,by unfold NoCue.count; omega⟩,uniform hw (by omega : 2*w ≤ p)⟩⟩
    intro T _ u v x ok
    exact NoCue.floor u v x hw (by omega) (fun a ha => ok a ha a ha)

end DeepThought.TouchClock
