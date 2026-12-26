import TouchClock
namespace DeepThought.LapLoop
open Function DeepThought.JitterWidth DeepThought.TouchClock
variable {S : Type} {p w L : ℕ}

-- Start n may contain many states, so there is no reset requirement.
structure Runs (u v : Equiv.Perm S) (p w L : ℕ) (read : S → ℕ) (Start : ℕ → S → Prop) : Prop where
  initial : ∃ x, Start 0 x
  step : ∀ n x, Start n x → ∀ a < w, Start (n+1) (advance u v w a p x)
  label : ∀ n x, Start n x → ∀ a < w, ∀ t < p, read (advance u v w a t x) = n%L

def cost (p w : ℕ) := if p+1 = w+w then p else p-w

theorem block {T : Type} [Fintype S] [Fintype T] (read : S → ℕ)
    (pack : ∀ i : Fin L, ∃ f : T → S, Injective f ∧ ∀ j, read (f j) = i.val) :
    L * Fintype.card T ≤ Fintype.card S := by
  choose f inj mark using pack
  have both : Injective (fun a : Fin L × T => f a.1 a.2) := by
    rintro ⟨i,j⟩ ⟨k,l⟩ e
    change f i j = f k l at e
    have eq : i = k := Fin.ext ((mark i j).symm.trans ((congrArg read e).trans (mark k l)))
    subst k
    exact Prod.ext rfl (inj i e)
  simpa using Fintype.card_le_of_injective _ both

theorem pulse_pack (u v : Equiv.Perm S) (x : S) (hw : 0 < w)
    (hp : p+1 = w+w) (ok : Decodes u v x w p) :
    ∃ (A : Fin w → S) (B : Fin (w-1) → S), Injective (Sum.elim A B) ∧
      ∀ j, ∃ a < w, ∃ t < p, Sum.elim A B j = advance u v w a t x := by
  let z := u^[w-1] x
  let y := v^[w] z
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
  refine ⟨A,B,join ai bi ab,?_⟩
  rintro (a|j)
  · refine ⟨a.val,a.isLt,a.val+0,by omega,?_⟩
    rw [active _ _ _ _ _ _ (by omega),iterate_zero_apply]; rfl
  · refine ⟨w-1,by omega,w-1+(j.val+1),by omega,?_⟩
    rw [active _ _ _ _ _ _ (by omega)]; rfl

theorem lower [Fintype S] {u v : Equiv.Perm S} {read : S → ℕ} {Start : ℕ → S → Prop}
    (run : Runs u v p w L read Start) (hw : 0 < w) (fit : w+w ≤ p+1) (hl : 2 ≤ L) :
    L * cost p w ≤ Fintype.card S := by
  have existsAt (n : ℕ) : ∃ x, Start n x := by
    induction n with
    | zero => exact run.initial
    | succ n ih =>
      obtain ⟨x,hx⟩ := ih
      exact ⟨_,run.step n x hx 0 hw⟩
  have different (i : Fin L) : (i.val+1)%L ≠ i.val := by
    by_cases h : i.val+1 < L
    · rw [Nat.mod_eq_of_lt h]; omega
    rw [show i.val+1 = L by omega,Nat.mod_self]; omega
  have single (i : Fin L) (x : S) (hx : Start i.val x) : Decodes u v x w p := by
    intro a ha c hc b hb t ht j hj e
    have h := run.label _ _ hx a ha t ht
    rw [e,run.label _ _ (run.step _ _ hx c hc) b hb j hj,Nat.mod_eq_of_lt i.isLt] at h
    exact different i h
  by_cases edge : p+1 = w+w
  · have pack (i : Fin L) : ∃ f : Fin w ⊕ Fin (w-1) → S, Injective f ∧ ∀ j, read (f j) = i.val := by
      obtain ⟨x,hx⟩ := existsAt i.val
      obtain ⟨A,B,inj,cover⟩ := pulse_pack u v x hw edge (single i x hx)
      refine ⟨Sum.elim A B,inj,?_⟩
      intro j
      obtain ⟨a,ha,t,ht,e⟩ := cover j
      rw [e,run.label _ _ hx a ha t ht,Nat.mod_eq_of_lt i.isLt]
    have h := block read pack
    simp only [Fintype.card_sum,Fintype.card_fin,show w+(w-1)=p by omega] at h
    simpa [cost,edge] using h
  · have pack (i : Fin L) : ∃ f : Fin (p-w) → S, Injective f ∧ ∀ j, read (f j) = i.val := by
      obtain ⟨x,hx⟩ := existsAt i.val
      let y := v^[w] x
      have tail (t : ℕ) : advance u v w 0 (t+w) x = u^[t] y := by
        simp only [advance,Nat.zero_min,Nat.sub_zero,Nat.zero_add,Nat.add_sub_cancel,
          min_eq_left (by omega : w ≤ t+w),iterate_zero_apply]; rfl
      have mark (t : ℕ) (ht : t < p-w) : read (u^[t] y) = i.val := by
        rw [← tail,run.label _ _ hx 0 hw _ (by omega),Nat.mod_eq_of_lt i.isLt]
      have aux (a b : Fin (p-w)) (lt : a.val < b.val) (e : u^[a.val] y = u^[b.val] y) : False := by
        have h := congrArg (u^[p-w-b.val]) e
        rw [← iterate_add_apply,← iterate_add_apply,Nat.sub_add_cancel (by omega : b.val ≤ p-w),
          ← tail (p-w),Nat.sub_add_cancel (by omega : w ≤ p)] at h
        have bad := run.label _ _ (run.step _ _ hx 0 hw) 0 hw 0 (by omega)
        have at0 (z : S) : advance u v w 0 0 z = z := by simp [advance]
        rw [at0,← h,mark _ (by omega)] at bad
        exact different i bad.symm
      refine ⟨fun a => u^[a.val] y,?_,fun j => mark j.val j.isLt⟩
      intro a b e
      rcases lt_trichotomy a.val b.val with h|h|h
      · exact (aux a b h e).elim
      · exact Fin.ext h
      · exact (aux b a h e.symm).elim
    simpa [cost,edge] using block read pack
open DeepThought.NoCue

theorem build {d : ℕ} (hl : 2 ≤ L) (hd : 0 < d)
    (v : Equiv.Perm (Fin (L*d))) (h : ℕ → ℕ → ℕ)
    (eval : ∀ x a t, advance (turn (L*d) 0 (L*d)) v w a t x =
      (turn (L*d) 0 (L*d))^[h a t] x)
    (inside : ∀ a < w, ∀ t < p, h a t < d)
    (finish : ∀ a < w, h a p = d) :
    Runs (turn (L*d) 0 (L*d)) v p w L (fun x => x.val/d)
      (fun n x => x.val = n%L*d) := by
  have pos : 0 < L := by omega
  have cap : d ≤ L*d := Nat.le_mul_of_pos_left d pos
  constructor
  · exact ⟨⟨0,by omega⟩,by simp⟩
  · intro n x hx a ha
    change x.val = n%L*d at hx
    rw [eval,finish a ha,show (n+1)%L = (n%L+1)%L by rw [Nat.mod_add_mod]]
    have hm := Nat.mod_lt n pos
    by_cases lt : n%L+1 < L
    · have b := Nat.mul_lt_mul_of_pos_right lt hd
      rw [add_mul,one_mul] at b
      rw [walk _ _ _ _ (by omega) (by omega) le_rfl,Nat.mod_eq_of_lt lt,add_mul,one_mul,hx]
    · have eq : n%L+1 = L := by omega
      have b : n%L*d+d = L*d := by rw [← Nat.succ_mul,show (n%L).succ = L from eq]
      rw [wrap _ _ _ (by omega) (by omega) (by omega),eq,Nat.mod_self,zero_mul]
      omega
  · intro n x hx a ha t ht
    change x.val = n%L*d at hx
    have b := Nat.mul_le_mul_right d (show n%L+1 ≤ L from Nat.mod_lt n pos)
    rw [add_mul,one_mul] at b
    have hi := inside a ha t ht
    rw [eval,walk _ _ _ _ (by omega) (by omega) le_rfl,hx,add_comm,
      Nat.add_mul_div_right _ _ hd,Nat.div_eq_of_lt hi,zero_add]

theorem attain (hw : 0 < w) (fit : w+w ≤ p+1) (hl : 2 ≤ L) :
    ∃ (u v : Equiv.Perm (Fin (L * cost p w))) (read : Fin (L * cost p w) → ℕ)
      (Start : ℕ → Fin (L * cost p w) → Prop), Runs u v p w L read Start := by
  by_cases e : p+1 = w+w
  · rw [show cost p w = p by simp [cost,e]]
    exact ⟨_,_,_,_,build (p:=p) (w:=w) hl (by omega : 0 < p) (turn (L*p) 0 (L*p))
      (fun _ t => t) (fun x a t => counter _ x w a t) (fun _ _ _ ht => ht) (fun _ _ => rfl)⟩
  · rw [show cost p w = p-w by simp [cost,e]]
    let u := turn (L*(p-w)) 0 (L*(p-w))
    let h := fun a t : ℕ => t-(a+w)+min a t
    have eval (x : Fin (L*(p-w))) (a t : ℕ) :
        advance u (Equiv.refl _) w a t x = u^[h a t] x := by
      have iden (n : ℕ) (s : Fin (L*(p-w))) : (Equiv.refl _)^[n] s = s := by
        induction n with
        | zero => rfl
        | succ n ih => rw [iterate_succ_apply',ih]; rfl
      rw [advance,iden,← iterate_add_apply]
    exact ⟨_,_,_,_,build (p:=p) (w:=w) hl (by omega : 0 < p-w) (Equiv.refl _) h eval
      (by intros; unfold h; omega) (by intros; unfold h; omega)⟩

end DeepThought.LapLoop
