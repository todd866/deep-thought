import ThermalTape
namespace DeepThought.ParitySize
open DeepThought.TransitionErrors DeepThought.ThermalTape
noncomputable section
variable {M : Type} (r : Reader M)

def Stable (n : ℕ) := ∃ label : M → Bool, ∀ (m : M) (b : Bool) (x : Tape n),
    parity (run r n b (x,m)).1 = label m

theorem front (n : ℕ) (a : Bool) (x : Tape n) :
    parity (Fin.cons (α := fun _ : Fin (n+1) => Bool) a x) = (a ^^ parity x) := by
  unfold parity
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  generalize (∑ i, (x i).toNat) = u
  cases a <;> apply Bool.eq_iff_iff.mpr <;> simp; omega

theorem rear (n : ℕ) (x : Tape n) (a : Bool) :
    parity (Fin.snoc (α := fun _ : Fin (n+1) => Bool) x a) = (a ^^ parity x) := by
  unfold parity
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_last,Fin.snoc_castSucc]
  generalize (∑ i, (x i).toNat) = u
  cases a <;> apply Bool.eq_iff_iff.mpr <;> simp; omega

theorem cancel (a b c : Bool) (e : (a ^^ c) = (b ^^ c)) : a = b := by
  revert e
  cases a <;> cases b <;> cases c <;> decide

variable [Fintype M]
theorem sensor (n : ℕ) (h : Stable r (n+1)) (s : M) (b : Bool) :
    (b ^^ r.guess s b) = r.guess s false := by
  obtain ⟨label,h⟩ := h
  obtain ⟨⟨x,m⟩,eq⟩ := (encode r (n+1) false).surjective (fun _ => false,s)
  change run r (n+1) false (x,m) = _ at eq
  have y := congrArg Prod.snd eq
  have w := (h m b x).trans (h m false x).symm
  simp only [run,front] at w y
  rw [y] at w
  have a := cancel _ _ _ w
  revert a
  cases x 0 <;> cases b <;> simp

omit [Fintype M] in
theorem extend (n : ℕ) (clean : ∀ s b, (b ^^ r.guess s b) = r.guess s false)
    (x : Tape n) (b : Bool) (m : M) :
    run r (n+1) b (Fin.snoc x false,m) =
      let v := run r n b (x,r.step false m)
      (Fin.snoc v.1 (r.guess (r.step false m) false),v.2) := by
  induction n generalizing b with
  | zero =>
    simp only [run]
    have z : Fin.snoc (α := fun _ : Fin 1 => Bool) x false 0 = false :=
      Fin.snoc_last _ _
    simp only [z,Bool.false_xor,clean]
    exact Prod.ext (funext (Fin.cases (by simp; exact (Fin.snoc_last (α := fun _ : Fin 1 => Bool) (r.guess (r.step false m) false) x).symm) (fun i => Fin.elim0 i))) rfl
  | succ n ih =>
    have z : Fin.snoc (α := fun _ : Fin (n+2) => Bool) x false 0 = x 0 :=
      Fin.snoc_castSucc _ _ 0
    have tail : Fin.tail (Fin.snoc (α := fun _ : Fin (n+2) => Bool) x false) =
        Fin.snoc (α := fun _ : Fin (n+1) => Bool) (Fin.tail x) false := by
      funext i
      induction i using Fin.lastCases with
      | last => simp [Fin.tail]
      | cast i => simp [Fin.tail,← Fin.castSucc_succ]
    rw [run,z,tail,ih,run]
    refine Prod.ext ?_ rfl
    dsimp only
    funext i
    induction i using Fin.lastCases with
    | last => simp
    | cast i =>
      induction i using Fin.cases with
      | zero => simp
      | succ j => rw [Fin.snoc_castSucc,Fin.cons_succ,Fin.castSucc_succ,Fin.cons_succ,Fin.snoc_castSucc]

theorem shorten (n : ℕ) (h : Stable r (n+1)) : Stable r n := by
  have clean := sensor r n h
  obtain ⟨label,ok⟩ := h
  refine ⟨fun s => r.guess s false ^^ label ((r.step false).symm s),?_⟩
  intro m b x
  have e := ok ((r.step false).symm m) b (Fin.snoc x false)
  rw [extend r n clean] at e
  simp only [Equiv.apply_symm_apply,rear] at e
  dsimp only
  rw [← e]
  simp

theorem fixed (n : ℕ) (h : Stable r n) (m : M) (b c : Bool) (x y : Tape n) :
    (run r n b (x,m)).1 = (run r n c (y,m)).1 := by
  induction n generalizing b c with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ n ih =>
    have t := ih (shorten r n h) (x 0) (y 0) (Fin.tail x) (Fin.tail y)
    obtain ⟨label,ok⟩ := h
    have e := (ok m b x).trans (ok m c y).symm
    simp only [run,front,t] at e ⊢
    rw [cancel _ _ _ e]

def script (n : ℕ) (m : M) : Tape n := (run r n false (fun _ => false,m)).1

theorem cover [Nonempty M] (n : ℕ) (h : Stable r n) : Function.Surjective (script r n) := by
  intro e
  obtain ⟨m⟩ := ‹Nonempty M›
  obtain ⟨⟨x,s⟩,a⟩ := (encode r n false).surjective (e,m)
  exact ⟨s,(fixed r n h s false false (fun _ => false) x).trans (congrArg Prod.fst a)⟩

theorem lower [Nonempty M] (n : ℕ) (h : Stable r n) : 2^n ≤ Fintype.card M := by
  simpa [Tape] using Fintype.card_le_of_surjective _ (cover r n h)

theorem sharp (k : ℕ) : Stable (device k parity) (k+1) ∧
    Fintype.card (Tape k × Bool) = 2^(k+1) := by
  refine ⟨⟨Prod.snd,?_⟩, by simp [Tape,pow_succ]⟩
  intro m b x
  rw [← decodeParity,(collective k parity b x m).2.1]

theorem count (n : ℕ) (h : Stable r n) (e : Tape n) :
    2^n * Fintype.card {s : M // script r n s = e} = Fintype.card M := by
  let f := fun z : Tape n × {s : M // script r n s = e} =>
    (run r n false (z.1,z.2.val)).2
  have hit (x : Tape n) (s : {s : M // script r n s = e}) :
      (run r n false (x,s.val)).1 = e :=
    (fixed r n h s.val false false x (fun _ => false)).trans s.property
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨x,s⟩ ⟨y,t⟩ eq
      have v : (x,s.val) = (y,t.val) :=
        recover r n false (Prod.ext ((hit x s).trans (hit y t).symm) eq)
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj v
      exact Prod.ext h₁ (Subtype.ext h₂)
    · intro m
      obtain ⟨⟨x,s⟩,a⟩ := (encode r n false).surjective (e,m)
      have b : script r n s = e :=
        (fixed r n h s false false (fun _ => false) x).trans (congrArg Prod.fst a)
      exact ⟨(x,⟨s,b⟩),congrArg Prod.snd a⟩
  simpa [Fintype.card_prod,Tape] using Fintype.card_congr (Equiv.ofBijective f bij)

theorem minimal [Nonempty M] (n : ℕ) (h : Stable r n) (size : Fintype.card M = 2^n) :
    Function.Bijective (script r n) := by
  rw [Fintype.bijective_iff_surjective_and_card]
  exact ⟨cover r n h,by simp [size,Tape]⟩

theorem uniform [Nonempty M] (n : ℕ) (h : Stable r n) (size : Fintype.card M = 2^n)
    (b : Bool) (p : M → ℝ) (s y : M) :
    law r n b p (script r n s,y) = p s / 2^n := by
  let T := encode r n b
  let u := T.symm (script r n s,y)
  have a : run r n b (u.1,u.2) = (script r n s,y) := T.apply_symm_apply _
  have same : script r n u.2 = script r n s :=
    (fixed r n h u.2 false b (fun _ => false) u.1).trans (by rw [a])
  change p u.2 / (Fintype.card (Tape n) : ℝ) = _
  rw [(minimal r n h size).1 same]
  simp [Tape]

open DeepThought.ReuseEntropy
theorem finalFair [Nonempty M] [DecidableEq M] (n : ℕ) (h : Stable r n)
    (size : Fintype.card M = 2^n) (b : Bool) (p : M → ℝ) (one : ∑ s, p s = 1) (y : M) :
    marginal (law r n b p) Prod.snd y = 1 / 2^n := by
  let L := Equiv.ofBijective (script r n) (minimal r n h size)
  unfold marginal
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [← Equiv.sum_comp L (fun e => law r n b p (e,y))]
  change (∑ s, law r n b p (script r n s,y)) = _
  simp_rw [uniform r n h size b p _ y,← Finset.sum_div,one]
end
end DeepThought.ParitySize
