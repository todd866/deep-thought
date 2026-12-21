import RecordRing
namespace DeepThought.RecordEvents
open DeepThought.RecordRing DeepThought.RecordMix DeepThought.CollectiveRecord
variable {V : Type} [DecidableEq V] {n m : ℕ}

def Step (f : (V → ZMod n) → ZMod m) (i : V) (a : ZMod m) :=
  ∀ x, f (x + pulse i 1) = f x + a

def Counts (l : List (V × V)) (S : V → Prop) (f : (V → ZMod n) → ZMod m) :=
  Keeps l f ∧ ∀ i, S i → Step f i 1

def Aligned (l : List (V × V)) (S : V → Prop) :=
  ∃ c, Paint l c ∧ ∀ i, S i → c i = false

theorem push (f : (V → ZMod n) → ZMod m) (i : V) (a : ZMod m) (h : Step f i a)
    (x : V → ZMod n) (k : ℕ) : f (x + pulse i (k : ZMod n)) = f x + k • a := by
  induction k with
  | zero =>
    have e : pulse i (0 : ZMod n) = 0 := by funext j; simp [pulse]
    simp [e]
  | succ k ih =>
    have e : pulse i ((k:ZMod n)+1) = pulse i (k : ZMod n) + pulse i (1:ZMod n) := by
      funext j; by_cases v : j = i <;> simp [pulse,v]
    rw [Nat.cast_succ,e,← add_assoc,h,ih,succ_nsmul,add_assoc]

theorem wrap (f : (V → ZMod n) → ZMod m) (i : V) (h : Step f i 1) : m ∣ n := by
  have a := push f i _ h 0 n
  have e : pulse i (0 : ZMod n) = 0 := by funext j; simp [pulse]
  rw [ZMod.natCast_self,e,add_zero,nsmul_eq_mul,mul_one] at a
  exact (ZMod.natCast_eq_zero_iff _ _).mp (add_left_cancel (a.symm.trans (add_zero _).symm))

theorem cross (l : List (V × V)) (f : (V → ZMod n) → ZMod m) (h : Keeps l f)
    (i j : V) (edge : (i,j) ∈ l ∨ (j,i) ∈ l) (a : ZMod m) (s : Step f i a) :
    Step f j (-a) := by
  intro x
  have eq : f (x+pulse j 1+pulse i 1) = f x := by
    rcases edge with e|e
    · rw [add_assoc,add_comm (pulse j _)]
      exact h _ e _ _
    rw [add_assoc]
    exact h _ e _ _
  rw [s] at eq
  exact eq_sub_iff_add_eq.mpr eq |>.trans (sub_eq_add_neg _ _)

theorem signs (l : List (V × V)) (conn : Connected l) (S : V → Prop) (root : V)
    (hr : S root) (f : (V → ZMod n) → ZMod m) (ok : Counts l S f) (j : V) :
    Step f j 1 ∨ Step f j (-1) := by
  induction conn root j with
  | refl => exact .inl (ok.2 _ hr)
  | @tail a b _ e ih =>
    rcases ih with p|p
    · exact .inr (cross l f ok.1 a b e _ p)
    left
    simpa using cross l f ok.1 a b e _ p

theorem necessary (l : List (V × V)) (conn : Connected l) (S : V → Prop) (root : V)
    (hr : S root) (f : (V → ZMod n) → ZMod m) (ok : Counts l S f) :
    m ∣ n ∧ (m ∣ 2 ∨ Aligned l S) := by
  classical
  refine ⟨wrap f root (ok.2 _ hr),?_⟩
  by_cases hd : m ∣ 2
  · exact .inl hd
  have notBoth (j : V) (h : Step f j 1) (k : Step f j (-1)) : False := by
    have e := add_left_cancel ((h 0).symm.trans (k 0))
    apply hd
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_ofNat,show (2:ZMod m) = 1+1 by norm_num,← neg_eq_iff_add_eq_zero]
    exact e.symm
  right
  refine ⟨fun j => decide (¬ Step f j 1),?_,fun i hi => by simp [ok.2 i hi]⟩
  rintro ⟨i,j⟩ e
  have t : Step f j 1 ↔ ¬ Step f i 1 := by
    constructor
    · exact fun q p => notBoth j q (cross l f ok.1 i j (.inl e) _ p)
    intro no
    have neg := (signs l conn S root hr f ok i).resolve_left no
    simpa using cross l f ok.1 i j (.inl e) _ neg
  simp [t]

theorem criterion [Fintype V] (l : List (V × V)) (conn : Connected l) (S : V → Prop)
    (root : V) (hr : S root) :
    (∃ f : (V → ZMod n) → ZMod m, Counts l S f) ↔
      m ∣ n ∧ (m ∣ 2 ∨ Aligned l S) := by
  constructor
  · rintro ⟨f,h⟩
    exact necessary l conn S root hr f h
  rintro ⟨dvd,alt⟩
  have weights : ∃ w : V → ZMod m, (∀ e ∈ l, w e.1 + w e.2 = 0) ∧
      ∀ i, S i → w i = 1 := by
    rcases alt with two|⟨c,p,h⟩
    · refine ⟨fun _ => 1,fun _ _ => ?_,fun _ _ => rfl⟩
      simpa [one_add_one_eq_two] using (ZMod.natCast_eq_zero_iff 2 m).mpr two
    refine ⟨fun i => if c i then -1 else 1,?_,fun i hi => by simp [h i hi]⟩
    intro e he
    have ne := p e he
    cases a : c e.1 <;> cases b : c e.2 <;> simp_all only [Bool.false_eq_true,
      ↓reduceIte, ne_eq, not_true_eq_false, neg_add_cancel, add_neg_cancel]
  obtain ⟨w,edge,src⟩ := weights
  let φ := ZMod.castHom dvd (ZMod m)
  let f := fun x : V → ZMod n => ∑ i, w i * φ (x i)
  have inc (i : V) (x : V → ZMod n) (g : ZMod n) :
      f (x + pulse i g) = f x + w i * φ g := by
    simp only [f,Pi.add_apply,map_add,mul_add,Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp [pulse]
    · intro j _ hj
      simp [pulse,hj]
    · simp
  refine ⟨f,?_,?_⟩
  · intro e he x g
    rw [pair,← add_assoc,inc,inc,add_assoc,← add_mul,edge e he,zero_mul,add_zero]
  intro i hi x
  rw [inc,src i hi,map_one,one_mul]

section Feedback
variable [NeZero n] (f : (V → ZMod n) → ZMod n) (i : V)

def exchange (p : (V → ZMod n) × ZMod n) :=
  (p.1 + pulse i (p.2 - f p.1), f p.1)

theorem writes (h : Step f i 1) (p : (V → ZMod n) × ZMod n) :
    f (exchange f i p).1 = p.2 := by
  have e := push f i 1 h p.1 (p.2 - f p.1).val
  rw [nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val] at e
  exact e.trans (add_sub_cancel _ _)

theorem reversible (h : Step f i 1) : Function.Involutive (exchange f i) := by
  intro p
  change ((exchange f i p).1 + pulse i ((exchange f i p).2 - f (exchange f i p).1),
    f (exchange f i p).1) = p
  rw [writes f i h p]
  apply Prod.ext
  · change p.1 + pulse i (p.2 - f p.1) + pulse i (f p.1 - p.2) = p.1
    funext j
    by_cases e : j = i <;> simp [pulse,e,add_assoc]
  · rfl

theorem protectedWrite (l : List (V × V)) (S : V → Prop) (ok : Counts l S f) (hi : S i)
    (p : (V → ZMod n) × ZMod n) (e : V × V) (he : e ∈ l) (g : ZMod n) :
    f ((exchange f i p).1 + pair e g) = p.2 := by
  rw [ok.1 e he, writes f i (ok.2 i hi)]
end Feedback

end DeepThought.RecordEvents
