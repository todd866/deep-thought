import LapLoop
namespace DeepThought.LapRigidity
open Function DeepThought.JitterWidth DeepThought.LapLoop
variable {S : Type} {p w L : ℕ} {u v : Equiv.Perm S} {read : S → ℕ} {Start : ℕ → S → Prop}

def Exit (u : Equiv.Perm S) (read : S → ℕ) (i k : ℕ) (x : S) :=
  (∀ t < k, read (u^[t] x) = i) ∧ read (u^[k] x) ≠ i

theorem unique_time {x : S} {i j k h : ℕ} (hk : 0 < k) (hh : 0 < h)
    (a : Exit u read i k x) (b : Exit u read j h x) : i = j ∧ k = h := by
  have e := (a.1 0 hk).symm.trans (b.1 0 hh)
  subst j
  exact ⟨rfl,le_antisymm (le_of_not_gt (fun l => b.2 (a.1 h l)))
    (le_of_not_gt (fun l => a.2 (b.1 k l)))⟩

theorem after (run : Runs u v p w L read Start) (hl : 2 ≤ L) (fit : 2*w ≤ p)
    {n : ℕ} {x : S} (hx : Start n x) {a : ℕ} (ha : a < w) :
    Exit u read (n%L) (p-w-a) (v^[w] (u^[a] x)) := by
  have tail (t : ℕ) : advance u v w a (t+(a+w)) x = u^[t] (v^[w] (u^[a] x)) := by
    rw [advance,Nat.add_sub_cancel,min_eq_left (by omega : w ≤ t+(a+w)-a),
      min_eq_left (by omega : a ≤ t+(a+w))]
  constructor
  · intro t ht
    rw [← tail]
    exact run.label _ _ hx a ha _ (by omega)
  · rw [← tail,show p-w-a+(a+w) = p by omega]
    have e := run.label _ _ (run.step _ _ hx a ha) a ha 0 (by omega)
    have at0 (z : S) : advance u v w a 0 z = z := by simp [advance]
    rw [at0,show (n+1)%L = (n%L+1)%L by rw [Nat.mod_add_mod]] at e
    rw [e]
    have := Nat.mod_lt n (by omega : 0 < L)
    by_cases h : n%L+1 < L
    · rw [Nat.mod_eq_of_lt h]; omega
    rw [show n%L+1 = L by omega,Nat.mod_self]; omega

def chart (u v : Equiv.Perm S) (w : ℕ) (x : Fin L → S) (b : Fin L × Fin (p-w)) :=
  u^[b.2.val] (v^[w] (x b.1))

theorem classify [Fintype S] (run : Runs u v p w L read Start) (hl : 2 ≤ L)
    (hw : 0 < w) (fit : 2*w ≤ p) (size : Fintype.card S = L*(p-w)) :
    ∃ x : Fin L → S, (∀ i, Start i.val (x i)) ∧ Bijective (chart (p:=p) u v w x) ∧
      ∀ i : Fin L, ∀ a < p-w, ∀ z, Exit u read i.val (p-w-a) z ↔ z = u^[a] (v^[w] (x i)) := by
  have existsAt (n : ℕ) : ∃ x, Start n x := by
    induction n with
    | zero => exact run.initial
    | succ n ih =>
      obtain ⟨z,hz⟩ := ih
      exact ⟨_,run.step _ _ hz 0 hw⟩
  choose x hx using fun i : Fin L => existsAt i.val
  let F := chart (p:=p) u v w x
  have mark (b : Fin L × Fin (p-w)) : Exit u read b.1.val (p-w-b.2.val) (F b) := by
    have h := after run hl fit (hx b.1) hw
    rw [Nat.mod_eq_of_lt b.1.isLt,Nat.sub_zero,iterate_zero_apply] at h
    unfold F chart
    constructor
    · intro t ht
      rw [← iterate_add_apply]
      exact h.1 _ (by omega)
    · rw [← iterate_add_apply,Nat.sub_add_cancel b.2.isLt.le]
      exact h.2
  have inj : Injective F := by
    intro a b e
    have h := mark a
    rw [e] at h
    obtain ⟨i,j⟩ := unique_time (by omega) (by omega) h (mark b)
    exact Prod.ext (Fin.ext i) (Fin.ext (by omega))
  have bij : Bijective F := (Fintype.bijective_iff_injective_and_card F).mpr
    ⟨inj,by simp [size]⟩
  refine ⟨x,hx,bij,?_⟩
  intro i a ha z
  have eq : z = F (i,⟨a,ha⟩) ↔ z = u^[a] (v^[w] (x i)) := Iff.rfl
  rw [← eq]
  constructor
  · intro h
    obtain ⟨b,rfl⟩ := bij.2 z
    obtain ⟨e,k⟩ := unique_time (by omega) (by omega) h (mark b)
    exact congrArg F (Prod.ext (Fin.ext e.symm) (Fin.ext (show b.2.val = a by omega)))
  · rintro rfl
    exact mark (i,⟨a,ha⟩)

theorem boundary [Fintype S] (run : Runs u v p w L read Start) (hl : 2 ≤ L)
    (hw : 0 < w) (fit : 2*w ≤ p) (size : Fintype.card S = L*(p-w))
    {n m : ℕ} {x y : S} (hx : Start n x) (hy : Start m y) (eq : n%L = m%L) : x = y := by
  obtain ⟨z,_,_,law⟩ := classify run hl hw fit size
  have a := after run hl fit hx hw
  have b := after run hl fit hy hw
  rw [← eq] at b
  have rule := law ⟨n%L,Nat.mod_lt _ (by omega)⟩ 0 (by omega)
  apply v.injective.iterate w
  exact ((rule _).mp a).trans ((rule _).mp b).symm

theorem pulse_law [Fintype S] (run : Runs u v p w L read Start) (hl : 2 ≤ L)
    (hw : 0 < w) (half : p = 2*w) (size : Fintype.card S = L*(p-w)) :
    ∀ z, v^[w] z = z ∧ read (v z) = read z := by
  have fit := half.ge
  obtain ⟨x,hx,bij,law⟩ := classify run hl hw fit size
  have fixed (i : Fin L) : v^[w] (x i) = x i := by
    obtain ⟨⟨j,a⟩,e⟩ := bij.2 (x i)
    change u^[a.val] (v^[w] (x j)) = x i at e
    have mark := (law j a.val a.isLt (x i)).mpr e.symm
    have quiet (t : ℕ) (ht : t < w) : read (u^[t] (x i)) = i.val := by
      have h := run.label _ _ (hx i) t ht t (by omega)
      rw [advance,Nat.sub_eq_zero_of_le (by omega : t ≤ t+w),Nat.sub_self,
        Nat.min_zero,min_self,iterate_zero_apply,iterate_zero_apply,Nat.mod_eq_of_lt i.isLt] at h
      exact h
    have ij : i = j := Fin.ext ((quiet 0 hw).symm.trans (mark.1 0 (by omega)))
    subst j
    have zero : a.val = 0 := by
      by_contra ne
      exact mark.2 (quiet _ (by omega))
    rw [zero,iterate_zero_apply] at e
    exact e
  intro z
  obtain ⟨⟨i,a⟩,e⟩ := bij.2 z
  change u^[a.val] (v^[w] (x i)) = z at e
  rw [fixed i] at e
  have ha : a.val < w := by omega
  have h := after run hl fit (hx i) ha
  rw [Nat.mod_eq_of_lt i.isLt,e] at h
  have f := (law i a.val a.isLt _).mp h
  rw [fixed i,e] at f
  refine ⟨f,?_⟩
  by_cases small : w = 1
  · rw [small,iterate_one] at f
    rw [f]
  have r (b : ℕ) (hb : b ≤ 1) : read (v^[b] z) = i.val := by
    have k := run.label _ _ (hx i) a.val ha (a.val+b) (by omega)
    rw [DeepThought.TouchClock.active _ _ _ _ _ _ (by omega),e,Nat.mod_eq_of_lt i.isLt] at k
    exact k
  exact (r 1 le_rfl).trans (r 0 (by omega)).symm

theorem replace (run : Runs u (Equiv.refl _) p w L read Start) (fit : 2*w ≤ p)
    (law : ∀ z, v^[w] z = z ∧ read (v z) = read z) :
    Runs u v p w L read Start := by
  have iden (n : ℕ) (x : S) : (Equiv.refl _)^[n] x = x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',ih]; rfl
  have same (x : S) (t a : ℕ) (done : a+w ≤ t) :
      advance u v w a t x = advance u (Equiv.refl _) w a t x := by
    rw [advance,advance,min_eq_left (by omega : w ≤ t-a),(law _).1,iden]
  have blind (n : ℕ) (z : S) : read (v^[n] z) = read z := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',(law _).2,ih]
  refine ⟨run.initial,?_,?_⟩
  · intro n x hx a ha
    rw [same x p a (by omega)]
    exact run.step n x hx a ha
  · intro n x hx a ha t ht
    by_cases done : a+w ≤ t
    · rw [same x t a done]
      exact run.label n x hx a ha t ht
    · rw [← run.label n x hx a ha t ht,advance,advance,
        Nat.sub_eq_zero_of_le (by omega : t ≤ a+w),iterate_zero_apply,iterate_zero_apply,
        blind,iden]

-- Each label admits M distinct boundary states. They need not share histories.
def Stores {S : Type} (Start : ℕ → S → Prop) (L M : ℕ) :=
  ∀ i : Fin L, ∃ f : Fin M → S, Injective f ∧ ∀ b, ∃ n, n%L = i.val ∧ Start n (f b)

theorem memory_floor [Fintype S] {M : ℕ} (run : Runs u v p w L read Start) (hl : 2 ≤ L)
    (hw : 0 < w) (fit : 2*w ≤ p) (store : Stores Start L M) :
    L * (M*(p-w)) ≤ Fintype.card S := by
  have pack (i : Fin L) : ∃ f : Fin M × Fin (p-w) → S, Injective f ∧ ∀ j, read (f j) = i.val := by
    obtain ⟨g,inj,hg⟩ := store i
    let F := fun b : Fin M × Fin (p-w) => u^[b.2.val] (v^[w] (g b.1))
    have mark (b : Fin M × Fin (p-w)) : Exit u read i.val (p-w-b.2.val) (F b) := by
      obtain ⟨n,e,hx⟩ := hg b.1
      have h := after run hl fit hx hw
      rw [e,Nat.sub_zero,iterate_zero_apply] at h
      unfold F
      constructor
      · intro t ht
        rw [← iterate_add_apply]
        exact h.1 _ (by omega)
      · rw [← iterate_add_apply,Nat.sub_add_cancel b.2.isLt.le]
        exact h.2
    refine ⟨F,?_,fun j => (mark j).1 0 (by omega)⟩
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    have h := mark (a,b)
    rw [e] at h
    have k := (unique_time (by simp) (by simp) h (mark (c,d))).2
    change p-w-b.val = p-w-d.val at k
    have bd : b = d := Fin.ext (by omega)
    subst d
    change u^[b.val] (v^[w] (g a)) = u^[b.val] (v^[w] (g c)) at e
    exact Prod.ext (inj ((v.injective.iterate _) ((u.injective.iterate _) e))) rfl
  simpa using block read pack

theorem carry {M : ℕ} (hm : 0 < M) (hw : 0 < w)
    (run : Runs u v p w L read Start) :
    ∃ (U V : Equiv.Perm (S × Fin M)) (R : S × Fin M → ℕ) (B : ℕ → S × Fin M → Prop),
      Runs U V p w L R B ∧ Stores B L M ∧ ∀ z, (U z).2 = z.2 ∧ (V z).2 = z.2 := by
  let lift := fun g : Equiv.Perm S => Equiv.prodCongr g (Equiv.refl (Fin M))
  let B := fun (n : ℕ) (z : S × Fin M) => Start n z.1
  have project (g : Equiv.Perm S) (k : ℕ) (z : S × Fin M) :
      ((lift g)^[k] z).1 = g^[k] z.1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply',iterate_succ_apply']
      exact congrArg g ih
  have step (z : S × Fin M) (a t : ℕ) :
      (advance (lift u) (lift v) w a t z).1 = advance u v w a t z.1 := by
    rw [advance,project,project,project,advance]
  refine ⟨lift u,lift v,fun z => read z.1,B,⟨?_,?_,?_⟩,?_,fun _ => ⟨rfl,rfl⟩⟩
  · obtain ⟨x,h⟩ := run.initial
    exact ⟨(x,⟨0,hm⟩),h⟩
  · intro n z hz a ha
    unfold B
    rw [step]
    exact run.step n z.1 hz a ha
  · intro n z hz a ha t ht
    rw [step]
    exact run.label n z.1 hz a ha t ht
  · intro i
    have existsAt (n : ℕ) : ∃ x, Start n x := by
      induction n with
      | zero => exact run.initial
      | succ n ih =>
        obtain ⟨z,hz⟩ := ih
        exact ⟨_,run.step _ _ hz 0 hw⟩
    obtain ⟨x,hx⟩ := existsAt i.val
    exact ⟨fun b => (x,b),fun _ _ e => congrArg Prod.snd e,
      fun _ => ⟨i.val,Nat.mod_eq_of_lt i.isLt,hx⟩⟩
end DeepThought.LapRigidity
