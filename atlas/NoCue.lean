import LapCue
namespace DeepThought.NoCue
open Function DeepThought.JitterWidth DeepThought.BlindWriter
variable {S : Type} {w p : ℕ}

def Reads (u v : Equiv.Perm S) (x : S) (w p : ℕ) :=
  ∀ a < w, ∀ b < w, ∀ i < p, ∀ j < p,
    advance u v w a i x ≠ advance u v w b j (advance u v w a p x)

theorem before_repeat (u : Equiv.Perm S) (y : S) (i j : ℕ)
    (lt : i < j) (small : j < minimalPeriod u y) (e : u^[i] y = u^[j] y) : False := by
  have h : IsPeriodicPt u (j-i) y := by
    apply u.injective.iterate i
    rw [← iterate_add_apply,Nat.add_sub_of_le lt.le,e]
  have := Nat.le_of_dvd (show 0 < j-i by omega) h.minimalPeriod_dvd
  omega

theorem floor [Fintype S] (u v : Equiv.Perm S) (x : S) (hw : 0 < w)
    (fit : 2*w ≤ p) (ok : Reads u v x w p) : min (p+w) (2*(p-w)) ≤ Fintype.card S := by
  by_contra! small
  let y := v^[w] x
  let r := minimalPeriod u y
  have boundary : DeepThought.LapCue.Boundary u v x w p 1 :=
    fun i hi j hj _ => ok 0 hw (w-1) (by omega) i hi j hj
  have low : p ≤ r := DeepThought.LapCue.span u v x hw (by omega) (one_dvd _) boundary
    (period_pos u y) (one_dvd _) (isPeriodicPt_iff_minimalPeriod_dvd.mpr (dvd_refl _))
  have high : r ≤ Fintype.card S := minimalPeriod_le_card
  let f : Fin r → S := fun i => u^[i.val] y
  have inj : Injective f := by
    intro i j e
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (before_repeat u y _ _ h (by change _ < r; omega) e).elim
    · exact Fin.ext h
    · exact (before_repeat u y _ _ h (by change _ < r; omega) e.symm).elim
  let addr : Fin (min (p+w) (2*(p-w))-r) → Fin r := fun b => ⟨b.val+(p-w),by omega⟩
  have distinct : Injective addr := by
    intro a b e
    exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val e : a.val+(p-w) = b.val+(p-w)))
  let g : Fin (min (p+w) (2*(p-w))-r) → S := fun b => v^[w] (f (addr b))
  have ginj : Injective g := (v.injective.iterate w).comp (inj.comp distinct)
  have tail (t : ℕ) (ht : w ≤ t) : advance u v w 0 t x = u^[t-w] y := by
    simp only [advance,Nat.zero_min,Nat.sub_zero,Nat.zero_add,min_eq_left ht,iterate_zero_apply]; rfl
  have apart (i : Fin r) (b : Fin (min (p+w) (2*(p-w))-r)) : f i ≠ g b := by
    intro e
    have post (t : ℕ) :
        advance u v w b.val (t+(b.val+w)) (advance u v w 0 p x) = u^[t] (g b) := by
      rw [tail p (by omega),advance,Nat.add_sub_cancel,
        min_eq_left (by omega : w ≤ t+(b.val+w)-b.val),
        min_eq_left (by omega : b.val ≤ t+(b.val+w)),← iterate_add_apply]
    by_cases early : i.val < p-w
    · apply ok 0 hw b.val (by omega) (i.val+w) (by omega) (0+(b.val+w)) (by omega)
      rw [tail _ (by omega),Nat.add_sub_cancel,post,iterate_zero_apply]
      exact e
    · apply ok 0 hw b.val (by omega) w (by omega) (r-i.val+(b.val+w)) (by omega)
      rw [tail _ le_rfl,Nat.sub_self,iterate_zero_apply,post,← e]
      change y = u^[r-i.val] (u^[i.val] y)
      rw [← iterate_add_apply,Nat.sub_add_cancel (by omega : i.val ≤ r)]
      exact (show u^[r] y = y from isPeriodicPt_iff_minimalPeriod_dvd.mpr (dvd_refl _)).symm
  have both : Injective (Sum.elim f g) := by
    rintro (i|b) (j|c) e
    · exact congrArg Sum.inl (inj e)
    · exact (apart i c e).elim
    · exact (apart j b e.symm).elim
    · exact congrArg Sum.inr (ginj e)
  have h := Fintype.card_le_of_injective _ both
  simp only [Fintype.card_sum,Fintype.card_fin] at h
  omega

variable {n : ℕ}

def step (l h : ℕ) (x : Fin n) : Fin n :=
  ⟨if x.val < l ∨ h ≤ x.val then x.val else
    if x.val+1 < min h n then x.val+1 else l, by split_ifs <;> omega⟩

noncomputable def turn (n l h : ℕ) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (step l h) (Finite.injective_iff_bijective.mp (by
    intro x y e
    have eq := congrArg Fin.val e
    simp only [step] at eq
    apply Fin.ext
    split_ifs at eq <;> omega))

theorem still (l h t : ℕ) (x : Fin n) (out : x.val < l ∨ h ≤ x.val) :
    (turn n l h)^[t] x = x := by
  have base : turn n l h x = x := by
    apply Fin.ext
    change (step l h x).val = _
    simp [step,out]
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply',ih,base]

theorem walk (l h t : ℕ) (x : Fin n) (lo : l ≤ x.val) (hi : x.val+t < h) (cap : h ≤ n) :
    ((turn n l h)^[t] x).val = x.val+t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterate_succ_apply']
    change (step l h _).val = _
    simp only [step,ih (by omega)]
    split_ifs <;> omega

theorem wrap (l t : ℕ) (x : Fin n) (lo : l ≤ x.val)
    (hi : n ≤ x.val+t) (once : t ≤ n-l) :
    ((turn n l n)^[t] x).val = l+(x.val+t-n) := by
  let a := n-1-x.val
  have before := walk l n a x lo (by unfold a; omega) le_rfl
  have edge : ((turn n l n)^[a+1] x).val = l := by
    rw [iterate_succ_apply']
    change (step l n _).val = _
    simp only [step,before]
    unfold a
    split_ifs <;> omega
  have dec : x.val+t-n+(a+1) = t := by unfold a; omega
  conv_lhs => rw [← dec,iterate_add_apply]
  rw [walk _ _ _ _ (by omega) (by omega) le_rfl,edge]

def count (p w : ℕ) := min (p+w) (2*(p-w))

noncomputable def quiet (p w : ℕ) := turn (count p w) 0 p
noncomputable def pulse (p w : ℕ) := turn (count p w) (p-w) (count p w)

theorem first (hw : 0 < w) (fit : 2*w ≤ p) (x : Fin (count p w)) (hx : x.val = 0)
    (a t : ℕ) (ha : a < w) (ht : t ≤ p) :
    (advance (quiet p w) (pulse p w) w a t x).val = min a t + (t-(a+w)) := by
  have size : count p w = min (p+w) (2*(p-w)) := rfl
  unfold advance quiet pulse
  have e := walk 0 p (min a t) x (by omega) (by omega) (by omega)
  rw [still (p-w) (count p w) _ _ (Or.inl (by rw [e]; omega)),walk _ _ _ _ (by omega) (by omega) (by omega),
      e,hx,zero_add]

theorem second (fit : 2*w ≤ p) (x : Fin (count p w)) (hx : x.val = p-w)
    (b t : ℕ) (hb : b < w) (ht : t < p) :
    p-w ≤ (advance (quiet p w) (pulse p w) w b t x).val := by
  have size : count p w = min (p+w) (2*(p-w)) := rfl
  unfold advance quiet pulse
  let z := (turn (count p w) 0 p)^[min b t] x
  have e : z.val = x.val+min b t := walk 0 p (min b t) x (by omega) (by omega) (by omega)
  let h := min w (t-b)
  let y := (turn (count p w) (p-w) (count p w))^[h] z
  change p-w ≤ ((turn (count p w) 0 p)^[t-(b+w)] y).val
  by_cases cross : z.val+h < count p w
  · have f : y.val = z.val+h := walk _ _ _ _ (by omega) cross le_rfl
    by_cases done : b+w ≤ t
    · rw [still _ _ _ _ (Or.inr (by unfold h at f; omega))]
      omega
    · rw [Nat.sub_eq_zero_of_le (by omega : t ≤ b+w),iterate_zero_apply]
      omega
  · have f : y.val = p-w+(z.val+h-count p w) :=
      wrap _ _ _ (by omega) (by omega) (by unfold h; omega)
    have lim : y.val+(t-(b+w)) < p := by unfold h at f cross; omega
    rw [walk _ _ _ _ (by omega) lim (by omega)]
    omega

theorem attain (hw : 0 < w) (fit : 2*w ≤ p) :
    Reads (quiet p w) (pulse p w) ⟨0,by unfold count; omega⟩ w p := by
  let x : Fin (count p w) := ⟨0,by unfold count; omega⟩
  intro a ha b hb i hi j hj e
  have start := first hw fit x rfl a p ha le_rfl
  have left := first hw fit x rfl a i ha hi.le
  have right := second fit (advance (quiet p w) (pulse p w) w a p x) (by omega) b j hb hj
  change advance _ _ _ _ _ x = advance _ _ _ _ _ (advance _ _ _ _ _ x) at e
  rw [e] at left
  omega

end DeepThought.NoCue
