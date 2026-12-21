import SwitchWord
namespace DeepThought.AutoMirror
open scoped Classical
open DeepThought.PortPairs DeepThought.SwitchWord
noncomputable section
variable {X Y C : Type*} {B : X → X} {U : C → X → X}

structure Controller (Y C : Type*) where
  J : Y → Y
  K : Y → Y
  emit : Y → C
  j : Function.Involutive J
  k : Function.Involutive K
  same : ∀ y, emit (K y) = emit y

variable (d : Controller Y C)
def tick := d.J ∘ d.K
def signal (y : Y) (i : ℕ) := d.emit ((tick d)^[i] y)
def mirror (B : X → X) (z : X × Y) := (B z.1, d.J z.2)
def gate (U : C → X → X) (z : X × Y) := (U (d.emit z.2) z.1, d.K z.2)
def step (B : X → X) (U : C → X → X) := mirror d B ∘ gate d U

theorem closed (p : ∀ c, Pairs B (U c)) :
    Pairs (gate d U) (mirror d B) := by
  constructor
  · rintro ⟨x,t⟩
    simp only [gate,d.same,d.k _,(p (d.emit t)).link _]
  · rintro ⟨x,t⟩
    exact Prod.ext ((p (d.emit t)).site x) (d.j t)
  · rintro ⟨x,t⟩ e
    exact (p (d.emit t)).across x (congrArg Prod.fst e)
  · rintro ⟨x,t⟩ e
    exact (p (d.emit t)).distinct x (congrArg Prod.fst e)

theorem controller_path (B : X → X) (U : C → X → X) (z : X × Y) (i : ℕ) :
    ((step d B U)^[i] z).2 = (tick d)^[i] z.2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (tick d)]
    exact congrArg (tick d) ih

theorem driven (B : X → X) (U : C → X → X) (z : X × Y) (n : ℕ) :
    Run B U (signal d z.2) n (fun i => ((step d B U)^[i] z).1) := by
  intro i _
  dsimp only
  rw [Function.iterate_succ_apply']
  change B (U (d.emit ((step d B U)^[i] z).2) _) = _
  rw [controller_path]
  rfl

theorem no_global (p : ∀ c, Pairs B (U c)) (z : X × Y) (i : ℕ) :
    (step d B U)^[i] z ≠ mirror d B z := by
  have q := closed d p
  cases i with
  | zero => exact (q.across z).symm
  | succ i =>
    intro eq
    apply separate q z i
    rw [Function.iterate_succ_apply'] at eq
    have v := q.link.injective eq
    exact q.site.injective (v.trans (q.site z).symm)

theorem reverse_signal {n : ℕ} {y : Y} (ret : (tick d)^[n+1] y = y)
    (i : ℕ) (hi : i ≤ n) : signal d (d.J y) i = signal d y (n-i) := by
  have back (j : ℕ) (hj : j ≤ n+1) :
      (tick d)^[j] (d.J y) = d.J ((tick d)^[n+1-j] y) := by
    induction j with
    | zero => simp [ret]
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih (by omega)]
      rw [show n+1-j = (n+1-(j+1))+1 by omega,Function.iterate_succ_apply' (tick d)]
      simp only [tick,Function.comp_apply,d.j _,d.k _]
  unfold signal
  rw [back i (by omega),show n+1-i = n-i+1 by omega,Function.iterate_succ_apply']
  simp only [tick, Function.comp_apply,d.j _,d.same]

theorem witness (p : ∀ c, Pairs B (U c)) (x : X) (y : Y) (n : ℕ)
    (hit : (step d B U)^[n+1] (x,y) = (B x,y)) :
    d.J y ≠ y ∧ ∃ i ≤ n, signal d y i ≠ signal d (d.J y) i := by
  have ret : (tick d)^[n+1] y = y :=
    (controller_path d B U (x,y) (n+1)).symm.trans (congrArg Prod.snd hit)
  constructor
  · intro h
    apply no_global d p (x,y) (n+1)
    rw [hit]
    exact Prod.ext rfl h.symm
  · by_contra! h
    have pal : Pal (signal d y) n := fun i hi => (h i hi).trans (reverse_signal d ret i hi)
    exact obstruction p (driven d B U (x,y) n) pal (congrArg Prod.fst hit)

variable {n : ℕ}

def tape (w : ℕ → C) (n : ℕ) : Controller (Cell n) C where
  J := base
  K z := (!z.1,z.2.rev)
  emit z := if z.1 then w z.2.rev.val else w z.2.val
  j := by
    rintro ⟨b,i⟩
    by_cases h : i.val = 0
    · have q : i = 0 := Fin.ext h
      subst i
      simp [base]
    · have u : n+1-i.val ≠ 0 := by omega
      simp [base,h,u,Fin.ext_iff]
      omega
  k := by rintro ⟨b,i⟩; simp
  same := by rintro ⟨(_|_),i⟩ <;> simp

def phase (n i : ℕ) : Cell n := (false, if h : i ≤ n then ⟨i,by omega⟩ else 0)

theorem track (w : ℕ → C) (i : ℕ) (hi : i ≤ n+1) :
    (tick (tape w n))^[i] (false,0) = phase n i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h : i ≤ n := by omega
    rw [Function.iterate_succ_apply',ih (by omega)]
    let k : Fin (n+1) := ⟨i,by omega⟩
    have v : k.rev.val = n-i := by simp [k,Fin.rev]
    rw [show phase n i = (false,k) by simp [phase,k,h]]
    change base (true,k.rev) = phase n (i+1)
    by_cases z : k.rev.val = 0
    · have t : ¬ i+1 ≤ n := by omega
      simp only [base,phase,dite_eq_right t,dite_eq_left z,Bool.not_true]
    · have t : i+1 ≤ n := by omega
      simp only [base,phase,dite_eq_left t,dite_eq_right z,Bool.not_true,Prod.mk.injEq,true_and,Fin.ext_iff]
      omega

theorem autonomous {w : ℕ → C} (h : ¬ Pal w n) :
    ∃ (V : C → Cell n → Cell n) (x : Cell n),
      (∀ c, Pairs base (V c)) ∧
      (∀ i ≤ n, signal (tape w n) (false,0) i = w i) ∧
      (step (tape w n) base V)^[n+1] (x,(false,0)) = (base x,(false,0)) := by
  obtain ⟨V,y,p,r,hit⟩ := realize h
  refine ⟨V,y 0,p,?_,?_⟩
  · intro i hi
    rw [signal,track w i (by omega)]
    simp [phase,hi,tape]
  · have path_eq (j : ℕ) (hj : j ≤ n+1) :
        (step (tape w n) base V)^[j] (y 0,(false,0)) = (y j,phase n j) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        have v : j ≤ n := by omega
        rw [Function.iterate_succ_apply',ih (by omega)]
        apply Prod.ext
        · change base (V ((tape w n).emit (phase n j)) (y j)) = y (j+1)
          rw [r j v]
          simp [phase,tape,v]
        · change tick (tape w n) (phase n j) = phase n (j+1)
          rw [← track w j (by omega),← Function.iterate_succ_apply' (tick (tape w n)),track w _ hj]
    rw [path_eq _ le_rfl,hit]
    simp [phase]

/-- Orbit of the cyclic word under rotation and reversal. -/
def variants (w : ℕ → C) (n : ℕ) (z : Cell n) (j : Fin (n+1)) :=
  let i := (j.val + z.2.val) % (n+1)
  if z.1 then w (n-i) else w i

theorem reflected_return {y : Y} (ret : (tick d)^[n+1] y = y) :
    (tick d)^[n+1] (d.J y) = d.J y := by
  have h (i : ℕ) : (tick d)^[i] (d.J ((tick d)^[i] y)) = d.J y := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply (tick d) i (d.J _), Function.iterate_succ_apply']
      simp only [tick,Function.comp_apply,d.j _,d.k _] at ih ⊢
      exact ih
  simpa only [ret] using h (n+1)

theorem wrap_signal {y : Y} (ret : (tick d)^[n+1] y = y) (i j : Fin (n+1)) :
    signal d ((tick d)^[i.val] y) j.val = signal d y ((j.val+i.val)%(n+1)) := by
  unfold signal
  rw [← Function.iterate_add_apply]
  by_cases h : j.val+i.val < n+1
  · rw [Nat.mod_eq_of_lt h]
  · rw [Nat.mod_eq_sub_mod (by omega : n+1 ≤ j.val+i.val),
      Nat.mod_eq_of_lt (by omega : j.val+i.val-(n+1) < n+1)]
    conv_lhs =>
      rw [← Nat.sub_add_cancel (by omega : n+1 ≤ j.val+i.val),
        Function.iterate_add_apply,ret]

theorem rotation_cost [Fintype Y] {w : ℕ → C} {y : Y}
    (ret : (tick d)^[n+1] y = y) (word : ∀ i ≤ n, signal d y i = w i) :
    Fintype.card (Set.range (variants w n)) ≤ Fintype.card Y := by
  let window := fun t : Y => fun j : Fin (n+1) => signal d t j.val
  have sub : Set.range (variants w n) ⊆ Set.range window := by
    rintro _ ⟨⟨b,i⟩,rfl⟩
    cases b
    · refine ⟨(tick d)^[i.val] y,?_⟩
      funext j
      exact (wrap_signal d ret i j).trans (word _ (Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))))
    · refine ⟨(tick d)^[i.val] (d.J y),?_⟩
      funext j
      have h : (j.val+i.val)%(n+1) ≤ n := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
      exact (wrap_signal d (reflected_return d ret) i j).trans
        ((reverse_signal d ret _ h).trans (word _ (by omega)))
  exact (Fintype.card_le_of_injective (Set.inclusion sub)
    (Set.inclusion_injective sub)).trans (Fintype.card_range_le window)

theorem full_cost [Fintype Y] {w : ℕ → C} {y : Y}
    (ret : (tick d)^[n+1] y = y) (word : ∀ i ≤ n, signal d y i = w i)
    (distinct : Function.Injective (variants w n)) : 2*(n+1) ≤ Fintype.card Y := by
  have h := rotation_cost d ret word
  rwa [← Fintype.card_congr (Equiv.ofInjective _ distinct), Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin] at h

/-- The distinct command windows themselves serve as controller states. -/
abbrev Windows (w : ℕ → C) (n : ℕ) := Set.range (variants w n)
def neg (i : Fin (n+1)) : Fin (n+1) :=
  if h : i.val = 0 then 0 else ⟨n+1-i.val,by omega⟩

theorem twice_neg (i : Fin (n+1)) : neg (neg i) = i := by
  by_cases h : i.val = 0
  · have e : i = 0 := Fin.ext h
    subst i
    simp [neg]
  · have u : n+1-i.val ≠ 0 := by omega
    simp [neg,h,u,Fin.ext_iff]
    omega

private theorem rem (i j : Fin (n+1)) :
    (i.val+j.val)%(n+1) = if i.val+j.val ≤ n then i.val+j.val else i.val+j.val-(n+1) := by
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega : n+1 ≤ i.val+j.val)]
    exact Nat.mod_eq_of_lt (by omega)

theorem swap_indices (i j : Fin (n+1)) :
    (j.rev.val+i.val)%(n+1) = n - (j.val+(neg i).val)%(n+1) := by
  rw [rem,rem]
  have h : j.rev.val = n-j.val := by simp [Fin.rev]
  by_cases u : i.val = 0
  · simp only [neg,dite_eq_left u,Fin.val_zero]
    split_ifs <;> omega
  · simp only [neg,dite_eq_right u]
    split_ifs <;> omega

theorem reverse_closed {w : ℕ → C} (z : Windows w n) :
    (fun j => z.val j.rev) ∈ Set.range (variants w n) := by
  obtain ⟨f,⟨⟨b,i⟩,rfl⟩⟩ := z
  refine ⟨(!b,neg i),?_⟩
  funext j
  have h := Nat.mod_lt (j.val+(neg i).val) (by omega : 0 < n+1)
  cases b <;> simp only [variants,swap_indices,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,ite_false,ite_true]
  congr 1
  omega

theorem shift_closed {w : ℕ → C} (z : Windows w n) :
    (fun j => z.val (neg j).rev) ∈ Set.range (variants w n) := by
  obtain ⟨f,⟨⟨b,i⟩,rfl⟩⟩ := z
  let prev : Fin (n+1) := if h : i.val = 0 then ⟨n,by omega⟩ else ⟨i.val-1,by omega⟩
  refine ⟨(b,prev),?_⟩
  funext j
  have e : (j.val+prev.val)%(n+1) = ((neg j).rev.val+i.val)%(n+1) := by
    rw [rem,rem]
    have h : (neg j).rev.val = n-(neg j).val := by simp [Fin.rev]
    rw [h]
    unfold prev neg
    split_ifs <;> simp only [Fin.val_zero] at * <;> omega
  simp only [variants,e]

theorem reflect_closed {w : ℕ → C} (z : Windows w n) :
    (fun j => z.val (neg j)) ∈ Set.range (variants w n) := by
  have h := shift_closed (w := w) (n := n) ⟨_,reverse_closed z⟩
  simpa only [Fin.rev_rev] using h

def minimal (w : ℕ → C) (n : ℕ) : Controller (Windows w n) C where
  J z := ⟨_,reverse_closed z⟩
  K z := ⟨_,reflect_closed z⟩
  emit z := z.val 0
  j z := by apply Subtype.ext; funext i; simp
  k z := by apply Subtype.ext; funext i; simp [twice_neg]
  same z := by simp [neg]

def start (w : ℕ → C) (n : ℕ) : Windows w n := ⟨_,⟨(false,0),rfl⟩⟩

open scoped Fin.CommRing
theorem read_at (w : ℕ → C) (z : Windows w n) (j : ℕ) (i : Fin (n+1)) :
    ((tick (minimal w n))^[j] z).val i = z.val (i+j) := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    change ((tick (minimal w n))^[j] z).val (neg i.rev) = _
    have v : neg i.rev = i+1 := by
      apply Fin.ext
      have h : i.rev.val = n-i.val := by simp [Fin.rev]
      have a : i+1 = ((↑(i.val+1) : Fin (n+1))) := by rw [Nat.cast_succ,Fin.cast_val_eq_self]
      rw [a,Fin.val_natCast]
      by_cases e : i.val = n
      · have u : i.rev.val = 0 := by omega
        simp only [neg,dite_eq_left u,Fin.val_zero,e,Nat.mod_self]
      · have u : i.rev.val ≠ 0 := by omega
        simp only [neg,dite_eq_right u,Nat.mod_eq_of_lt (by omega : i.val+1 < n+1)]
        omega
    rw [ih,v,Nat.cast_succ]
    ring_nf

theorem exact_size (w : ℕ → C) (n : ℕ) :
    (tick (minimal w n))^[n+1] (start w n) = start w n ∧
      ∀ i ≤ n, signal (minimal w n) (start w n) i = w i := by
  constructor
  · apply Subtype.ext
    funext i
    rw [read_at]
    have e : ((↑(n+1) : Fin (n+1))) = 0 := by
      apply Fin.ext
      rw [Fin.val_natCast,Nat.mod_self]; rfl
    rw [e,add_zero]
  · intro i hi
    change ((tick (minimal w n))^[i] (start w n)).val 0 = _
    rw [read_at,zero_add]
    simp [start,variants,Fin.val_natCast,Nat.mod_eq_of_lt (by omega : i < n+1)]

theorem reuse {w : ℕ → C} (h : ¬ Pal w n) :
    ∃ (V : C → Cell n → Cell n) (x : Cell n),
      (∀ c, Pairs base (V c)) ∧
      (step (minimal w n) base V)^[n+1] (x,start w n) = (base x,start w n) := by
  obtain ⟨V,y,p,r,hit⟩ := realize h
  obtain ⟨ret,out⟩ := exact_size w n
  refine ⟨V,y 0,p,Prod.ext ?_ ((controller_path _ _ _ _ _).trans ret)⟩
  have u := driven (minimal w n) base V (y 0,start w n) n
  have a (i : ℕ) (hi : i ≤ n+1) :
      ((step (minimal w n) base V)^[i] (y 0,start w n)).1 = y i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have l : i ≤ n := by omega
      have q := u i l
      dsimp only at q
      rw [q,ih (by omega),out i l,r i l]
  exact (a _ le_rfl).trans hit

end
end DeepThought.AutoMirror
