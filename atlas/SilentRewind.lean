import SilentAutonomy
namespace DeepThought.SilentRewind
open DeepThought.SilentShift DeepThought.SilentGate DeepThought.SilentStack
open DeepThought.SilentMachine DeepThought.SilentAutonomy Real
open scoped ContDiff
noncomputable section
variable {n : ℕ}
abbrev Key (m : ℕ) := Fin m × Bool × Bool
abbrev World := Space × Space × ℝ
def key (c : Config (Fin n)) : Key n := (c.1,c.2.1.headD false,c.2.2.headD false)
def label (i : Key n) : ℝ := ((Fintype.equivFin (Key n)) i).val
def base (m : ℕ) : ℝ := 4 * (Fintype.card (Key m) + 1 : ℝ)
def save (i : Key n) (h : ℝ) := label i + h / base n
def choose (i : Key n) (h : ℝ) :=
  gate (h - label i + 1) * gate (label i - h + 1)

theorem basePos (m : ℕ) : 0 < base m := by unfold base; positivity

theorem archive (i : Key n) (h : ℝ) (z : h ∈ Set.Icc 0 (base n / 4)) :
    save i h ∈ Set.Icc 0 (base n / 4) ∧
    ∀ j : Key n, choose j (save i h) = if j = i then 1 else 0 := by
  obtain ⟨l,u⟩ := z
  have a : 0 ≤ h / base n := div_nonneg l (basePos n).le
  have b : h / base n ≤ 1/4 := (div_le_iff₀ (basePos n)).mpr (by linarith)
  have t : label i < Fintype.card (Key n) := by
    unfold label
    exact_mod_cast ((Fintype.equivFin (Key n)) i).isLt
  have p : 0 ≤ label i := by unfold label; positivity
  constructor
  · unfold save
    constructor
    · linarith
    · unfold base at *
      linarith
  intro j
  unfold choose save
  split
  · subst j
    rw [high _ (by linarith),high _ (by linarith),one_mul]
  next e =>
    have d := (Fintype.equivFin (Key n)).injective.ne e
    rcases lt_or_gt_of_ne d with f|f
    · have g : label j + 1 ≤ label i := by
        unfold label
        exact_mod_cast (Nat.succ_le_of_lt f)
      rw [low (label j - (label i + h/base n) + 1) (by linarith),mul_zero]
    · have g : label i + 1 ≤ label j := by
        unfold label
        exact_mod_cast (Nat.succ_le_of_lt f)
      rw [low (label i + h/base n - label j + 1) (by linarith),zero_mul]

def tag (m : ℕ) (x : Space) : ℝ :=
  ∑ q : Fin m, ∑ a : Bool, ∑ b : Bool,
    (select q x.1 * weight a x.2.1 * weight b x.2.2) • label (q,a,b)

theorem tagCorrect (c : Config (Fin n)) : tag n (embed c) = label (key c) := by
  simp [tag,embed,key,cardinal,bitWeight,mul_ite,ite_smul,-smul_eq_mul]

def prior (P : Program (Fin n)) (i : Key n) (x : Space) : Space :=
  let (q,a,b) := i
  match P q b with
  | none => x
  | some (_,c,.right) => (q.val,restore c x.2.1,writeBit b x.2.2)
  | some (_,c,.left) => (q.val,writeBit a x.2.1,writeBit b (restore c (restore a x.2.2)))
  | some (_,c,.stay) => (q.val,x.2.1,writeBit b (restore c x.2.2))

theorem priorCorrect (P : Program (Fin n)) (c : Config (Fin n)) :
    prior P (key c) (embed (step P c)) = embed c := by
  have pop (u : List Bool) (b : Bool) : restore b (enc (b::u)) = enc u :=
    (reversibleWrite b).2.2.1 _
  have put (u : List Bool) : writeBit (u.headD false) (enc u.tail) = enc u := by
    cases u with
    | nil => exact blank
    | cons => rfl
  rcases c with ⟨q,l,r⟩
  simp only [prior,key,step,embed]
  cases P q (r.headD false) with
  | none => rfl
  | some t =>
    rcases t with ⟨s,b,m⟩
    cases m <;> simp only [pop,put]

def decode (P : Program (Fin n)) (z : ℝ × Space) : Space :=
  ∑ i : Key n, choose i z.1 • prior P i z.2

def advance (P : Program (Fin n)) (w : World) : World :=
  let y := evolve P w.1 + w.2.1
  let h := tag n w.1 + w.2.2 / base n
  (y,w.1 - decode P (h,y),h)

def rewind (P : Program (Fin n)) (w : World) : World :=
  let x := w.2.1 + decode P (w.2.2,w.1)
  (x,w.1 - evolve P x,(w.2.2 - tag n x) * base n)

theorem inverse (P : Program (Fin n)) :
    Function.LeftInverse (rewind P) (advance P) ∧ Function.RightInverse (rewind P) (advance P) := by
  have b := (basePos n).ne'
  constructor <;> rintro ⟨x,y,h⟩ <;>
    simp [advance,rewind,div_mul_cancel₀ _ b,mul_div_cancel_right₀ _ b,add_comm]

theorem smoothPrior (P : Program (Fin n)) (i : Key n) :
    ContDiff ℝ ∞ (prior P i) := by
  have w (c : Bool) := (reversibleWrite c).1
  have r (c : Bool) := (reversibleWrite c).2.1
  rcases i with ⟨q,a,b⟩
  unfold prior
  dsimp only
  cases P q b with
  | none => exact contDiff_id
  | some t =>
    rcases t with ⟨s,c,m⟩
    cases m <;> simp only <;> fun_prop

theorem smoothBoth (P : Program (Fin n)) :
    ContDiff ℝ ∞ (advance P) ∧ ContDiff ℝ ∞ (rewind P) := by
  have g : ContDiff ℝ ∞ gate :=
    (smoothTransition.contDiff (n := ⊤)).comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => 2*x-1/2))
  have p : ContDiff ℝ ∞ probe := smoothSensor.comp (by unfold swap; fun_prop)
  have w (b : Bool) : ContDiff ℝ ∞ (weight b) := by
    unfold weight
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  have s (q : Fin n) : ContDiff ℝ ∞ (select q) := by unfold select; fun_prop
  have t : ContDiff ℝ ∞ (tag n) := by unfold tag; fun_prop
  have u (i : Key n) : ContDiff ℝ ∞ (choose i) := by unfold choose; fun_prop
  have v := smoothPrior P
  have d : ContDiff ℝ ∞ (decode P) := by unfold decode; fun_prop
  have f := smoothEvolution P
  constructor
  · unfold advance
    fun_prop
  · unfold rewind
    fun_prop

def startWorld (c : Config (Fin n)) (h : ℝ) : World := (embed c,0,h)

theorem update (P : Program (Fin n)) (c : Config (Fin n)) (h : ℝ)
    (z : h ∈ Set.Icc 0 (base n / 4)) :
    advance P (startWorld c h) = startWorld (step P c) (save (key c) h) := by
  have d : decode P (save (key c) h,embed (step P c)) = embed c := by
    simp [decode,(archive (key c) h z).2,ite_smul,priorCorrect]
  simp only [advance,startWorld,tagCorrect,simulate,add_zero]
  unfold save at *
  rw [d,sub_self]

theorem follows (P : Program (Fin n)) (c : Config (Fin n)) (k : ℕ) :
    ∃ h ∈ Set.Icc 0 (base n / 4),
      (advance P)^[k] (startWorld c 0) = startWorld ((step P)^[k] c) h := by
  induction k with
  | zero => exact ⟨0,⟨le_rfl,by linarith [basePos n]⟩,rfl⟩
  | succ k ih =>
    obtain ⟨h,z,e⟩ := ih
    refine ⟨_,(archive (key ((step P)^[k] c)) h z).1,?_⟩
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',e,update P _ h z]

theorem records (P : Program (Fin n)) (c : Config (Fin n)) (k : ℕ) :
    let x := ((advance P)^[k] (startWorld c 0)).1
    let t := (step P)^[k] c
    publicView x = (2,2) ∧ (signal P x = 1 ↔ P t.1 (t.2.2.headD false) = none) := by
  obtain ⟨h,_,e⟩ := follows P c k
  rw [e]
  simp only [startWorld,← trajectory P c k,quiet,reports,true_and]

theorem recoverWorld (P : Program (Fin n)) (w : World) (k : ℕ) :
    (rewind P)^[k] ((advance P)^[k] w) = w := (inverse P).1.iterate k w

theorem sharedFuture (P : Program (Fin n)) (c : Config (Fin n)) (k : ℕ)
    (h g : ℝ) (zh : h ∈ Set.Icc 0 (base n / 4)) (zg : g ∈ Set.Icc 0 (base n / 4)) :
    ((advance P)^[k] (startWorld c h)).2.2 - ((advance P)^[k] (startWorld c g)).2.2 =
      (h-g) / (base n)^k := by
  induction k generalizing c h g with
  | zero => simp [startWorld]
  | succ k ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,update P c h zh,update P c g zg,
      ih (step P c) _ _ (archive (key c) h zh).1 (archive (key c) g zg).1]
    unfold save
    rw [add_sub_add_left_eq_sub,← sub_div,pow_succ]
    ring

def erase : Program (Fin 1) := fun _ _ => some (0,false,.stay)
def input (b : Bool) : Config (Fin 1) := (0,[],[b])

theorem merge (b : Bool) :
    advance erase (startWorld (input b) 0) =
      startWorld (input false) (label (key (input b))) := by
  rw [update erase _ 0 ⟨le_rfl,by linarith [basePos 1]⟩]
  simp only [save,zero_div,add_zero]
  rfl

theorem distinctTags : label (key (input true)) ≠ label (key (input false)) := by
  intro e
  unfold label at e
  have a := (Fintype.equivFin (Key 1)).injective (Fin.ext (Nat.cast_injective (R := ℝ) e))
  simp [key,input] at a

end
end DeepThought.SilentRewind
