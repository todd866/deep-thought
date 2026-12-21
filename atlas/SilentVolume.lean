import SilentRewind
namespace DeepThought.SilentVolume
open DeepThought.SilentShift DeepThought.SilentGate DeepThought.SilentStack
open DeepThought.SilentMachine DeepThought.SilentAutonomy DeepThought.SilentRewind Real
open MeasureTheory Measure
open scoped ContDiff
noncomputable section
variable {n : ℕ}

theorem shear {A B : Type} [MeasureSpace A] [SFinite (volume : Measure A)]
    [AddCommGroup B] [MeasureSpace B] [SFinite (volume : Measure B)]
    [MeasurableAdd₂ B] [IsAddLeftInvariant (volume : Measure B)]
    (f : A → B) (hf : Measurable f) :
    MeasurePreserving (fun p : A × B => (p.1, f p.1 + p.2)) := by
  exact (MeasurePreserving.id volume).skew_product (g := fun a b => f a + b)
    ((hf.comp measurable_fst).add measurable_snd)
    (Filter.Eventually.of_forall fun a => map_add_left_eq_self volume (f a))

def vert (a : ℝ) (p : Plane) : Plane := (p.1,a*p.1+p.2)
def hor (a : ℝ) (p : Plane) : Plane := (a*p.2+p.1,p.2)

theorem vertical (a : ℝ) : MeasurePreserving (vert a) :=
  shear (fun x : ℝ => a*x) (by fun_prop)

theorem horizontal (a : ℝ) : MeasurePreserving (hor a) := by
  have s : MeasurePreserving (@Prod.swap ℝ ℝ) := measurePreserving_swap
  exact s.comp ((vertical a).comp s)

def balance (a : ℝ) (p : Plane) : Plane := (p.1/a,a*p.2)

theorem area (a : ℝ) (ha : a ≠ 0) : MeasurePreserving (balance a) := by
  have e : balance a = vert (a*(1-a)) ∘ hor (-1/a) ∘ vert (a-1) ∘ hor 1 := by
    ext p <;> simp [balance,vert,hor] <;> field_simp <;> ring
  rw [e]
  exact (vertical _).comp ((horizontal _).comp ((vertical _).comp (horizontal _)))

abbrev PairState := Space × Space
abbrev Phase := PairState × Plane

def prepare (m : ℕ) (p : Phase) : Phase :=
  (p.1,(tag m p.1.1 + p.2.1/base m,base m*p.2.2))

def move (P : Program (Fin n)) (h : ℝ) (x : PairState) : PairState :=
  let y := evolve P x.1 + x.2
  (y,-decode P (h,y) + x.1)

def flow (P : Program (Fin n)) (p : Phase) : Phase :=
  let t := prepare n p
  (move P t.2.1 t.1,t.2)

theorem continuousParts (P : Program (Fin n)) : Continuous (tag n) ∧ Continuous (decode P) := by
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
  exact ⟨t.continuous,d.continuous⟩

theorem moveVolume (P : Program (Fin n)) (h : ℝ) : MeasurePreserving (move P h) := by
  let localInv : IsAddLeftInvariant (volume : Measure Space) := by
    let r := (volume : Measure ℝ)
    change IsAddLeftInvariant (r.prod ((r.prod r).prod (r.prod r)))
    unfold r
    let pair : IsAddLeftInvariant ((volume : Measure Plane).prod (volume : Measure Plane)) :=
      Measure.prod.instIsAddLeftInvariant
    change IsAddLeftInvariant ((volume : Measure ℝ).prod ((volume : Measure Plane).prod (volume : Measure Plane)))
    exact Measure.prod.instIsAddLeftInvariant
  have d := (continuousParts P).2
  have s : MeasurePreserving (@Prod.swap Space Space) := measurePreserving_swap
  exact (shear (fun y : Space => -decode P (h,y)) (by fun_prop)).comp
    (s.comp (shear (evolve P) (smoothEvolution P).continuous.measurable))

theorem preserves (P : Program (Fin n)) : MeasurePreserving (flow P) := by
  obtain ⟨t,d⟩ := continuousParts P
  have f := (smoothEvolution P).continuous
  have a : MeasurePreserving (prepare n) := by
    have e : prepare n = (fun p : Phase => (p.1,(tag n p.1.1,(0:ℝ)) + p.2)) ∘
        Prod.map id (balance (base n)) := by
      ext p <;> simp [prepare,balance]
    rw [e]
    exact (shear (fun x : PairState => (tag n x.1,(0:ℝ))) (by fun_prop)).comp
      ((MeasurePreserving.id volume).prod (area _ (basePos n).ne'))
  have b : MeasurePreserving (fun p : Plane × PairState => (p.1,move P p.1.1 p.2)) := by
    apply (MeasurePreserving.id volume).skew_product (g := fun (z : Plane) y => move P z.1 y)
    · unfold Function.uncurry move
      fun_prop
    · exact Filter.Eventually.of_forall fun z => (moveVolume P z.1).map_eq
  have s : MeasurePreserving (@Prod.swap PairState Plane) := measurePreserving_swap
  have r : MeasurePreserving (@Prod.swap Plane PairState) := measurePreserving_swap
  exact r.comp (b.comp (s.comp a))

def project (p : Phase) : World := (p.1.1,p.1.2,p.2.1)
def lift (w : World) (z : ℝ) : Phase := ((w.1,w.2.1),w.2.2,z)
def reverseFlow (P : Program (Fin n)) (p : Phase) :=
  lift (rewind P (project p)) (p.2.2 / base n)

theorem factor (P : Program (Fin n)) (w : World) (z : ℝ) :
    flow P (lift w z) = lift (advance P w) (base n * z) := by
  simp [flow,prepare,move,lift,advance,sub_eq_add_neg,add_comm]

theorem backwards (P : Program (Fin n)) :
    Function.LeftInverse (reverseFlow P) (flow P) ∧
    Function.RightInverse (reverseFlow P) (flow P) := by
  have pr (w : World) (z : ℝ) : project (lift w z) = w := rfl
  have b := (basePos n).ne'
  constructor
  · intro p
    change reverseFlow P (flow P (lift (project p) p.2.2)) = p
    rw [factor,reverseFlow,pr,(DeepThought.SilentRewind.inverse P).1 (project p)]
    simp [lift,project,mul_div_cancel_left₀ _ b]
  · intro p
    rw [reverseFlow,factor,(DeepThought.SilentRewind.inverse P).2 (project p)]
    simp [lift,project,mul_div_cancel₀ _ b]

theorem smoothMaps (P : Program (Fin n)) :
    ContDiff ℝ ∞ (flow P) ∧ ContDiff ℝ ∞ (reverseFlow P) := by
  obtain ⟨a,r⟩ := smoothBoth P
  have f : flow P = fun p => lift (advance P (project p)) (base n * p.2.2) :=
    funext fun p => factor P (project p) p.2.2
  rw [f]
  unfold reverseFlow lift project
  constructor <;> fun_prop

theorem trajectoryLift (P : Program (Fin n)) (w : World) (z : ℝ) (k : ℕ) :
    (flow P)^[k] (lift w z) = lift ((advance P)^[k] w) ((base n)^k * z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,factor,pow_succ',mul_assoc]

theorem reciprocal (P : Program (Fin n)) (c : Config (Fin n)) (k : ℕ)
    (h g z : ℝ) (zh : h ∈ Set.Icc 0 (base n / 4)) (zg : g ∈ Set.Icc 0 (base n / 4)) :
    let a := (flow P)^[k] (lift (startWorld c h) z)
    let b := (flow P)^[k] (lift (startWorld c g) 0)
    (a.2.1 - b.2.1) * (a.2.2 - b.2.2) = (h-g)*z := by
  simp only [trajectoryLift]
  simp only [lift,mul_zero,sub_zero,sharedFuture P c k h g zh zg]
  rw [← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero k (basePos n).ne')]

end
end DeepThought.SilentVolume
