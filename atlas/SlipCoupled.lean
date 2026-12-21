import SlipDelay
namespace DeepThought.SlipCoupled
open SlipRotor SlipDelay
noncomputable section
variable {I : Type} {n : ℕ}
abbrev Bank (I : Type) (n : ℕ) := I → Phase n
def obs (x : Bank I n) := fun i => height (x i)

structure Rule (I : Type) (n : ℕ) where
  move : I → Bool
  field : (I → ℕ) → Bank I n

def drivers (r : Rule I n) (x : Bank I n) :=
  fun i => if r.move i then 0 else obs x i
def kick (r : Rule I n) (x : Bank I n) : Bank I n :=
  fun i => if r.move i then r.field (drivers r x) i else 0

theorem step_inverse (r : Rule I n) (x : Bank I n) :
    kick r (x + kick r x) = kick r x ∧ kick r (x - kick r x) = kick r x := by
  have e : drivers r (x + kick r x) = drivers r x ∧
      drivers r (x - kick r x) = drivers r x := by
    constructor <;> funext i <;> cases h : r.move i <;> simp [drivers,obs,kick,h]
  have same (y : Bank I n) (eq : drivers r y = drivers r x) : kick r y = kick r x := by
    unfold kick; rw [eq]
  exact ⟨same _ e.1,same _ e.2⟩

def step (r : Rule I n) : Equiv.Perm (Bank I n) where
  toFun x := x + kick r x
  invFun x := x - kick r x
  left_inv x := by dsimp only; rw [(step_inverse r x).1,add_sub_cancel_right]
  right_inv x := by dsimp only; rw [(step_inverse r x).2,sub_add_cancel]

theorem equal_kick (r : Rule I n) {x y : Bank I n} (e : obs x = obs y) :
    kick r x = kick r y := by
  unfold kick drivers
  rw [e]

theorem separate (r : Rule I n) {x y : Bank I n} (e : obs x = obs y) (i : I) :
    step r x i ≠ step r y i ↔ x i ≠ y i := by
  change x i + kick r x i ≠ y i + kick r y i ↔ _
  rw [equal_kick r e,ne_eq,add_left_inj]

theorem one_step (r : Rule I n) {x y : Bank I n} (e : obs x = obs y) :
    obs (step r x) = obs (step r y) ↔ ∀ i, x i ≠ y i → blind (kick r x i) := by
  rw [funext_iff]
  have h := equal_kick r e
  change (∀ i, height (x i + kick r x i) = height (y i + kick r y i)) ↔ _
  rw [← h]
  constructor
  · intro eq i ne
    exact (collision ne (congrFun e i)).mp (eq i)
  · intro b i
    by_cases ne : x i = y i
    · rw [ne]
    exact (collision ne (congrFun e i)).mpr (b i ne)

def trace : List (Rule I n) → Bank I n → List (I → ℕ)
  | [], x => [obs x]
  | r :: rs, x => obs x :: trace rs (step r x)

def silent : List (Rule I n) → Bank I n → I → Prop
  | [], _, _ => True
  | r :: rs, x, i => blind (kick r x i) ∧ silent rs (step r x) i

theorem trace_eq (rs : List (Rule I n)) (x y : Bank I n) :
    trace rs x = trace rs y ↔ obs x = obs y ∧ ∀ i, x i ≠ y i → silent rs x i := by
  induction rs generalizing x y with
  | nil => simp [trace,silent]
  | cons r rs ih =>
    rw [trace,trace,List.cons.injEq,ih]
    apply and_congr_right
    intro e
    rw [one_step r e]
    simp only [separate r e,silent]
    exact ⟨fun ⟨a,b⟩ i ne => ⟨a i ne,b i ne⟩,
      fun f => ⟨fun i ne => (f i ne).1,fun i ne => (f i ne).2⟩⟩

def hidden (rs : List (Rule I n)) (x : Bank I n) (i : I) :=
  ¬ blind (x i) ∧ silent rs x i

def mirror (p : Phase n) : Phase n :=
  ⟨if p.val=0 then 0 else 4*n+2-p.val,by split <;> omega⟩

theorem reflected (p : Phase n) : height p = height (mirror p) := by
  rw [fold_eq]; simp only [mirror]; split <;> omega

theorem alternate {p q : Phase n} (e : height p = height q) (ne : p ≠ q) :
    ¬ blind p ∧ q = mirror p := by
  have h : p.val ≠ q.val := fun a => ne (Fin.ext a)
  rw [fold_eq] at e
  constructor
  · unfold blind; omega
  · apply Fin.ext; simp only [mirror]; split <;> omega

theorem different {p : Phase n} (h : ¬ blind p) : p ≠ mirror p := by
  intro e
  have t := congrArg Fin.val e
  unfold blind at h
  simp only [mirror] at t
  split at t <;> omega

open scoped Classical
def choose (rs : List (Rule I n)) (x : Bank I n) (bits : {i // hidden rs x i} → Bool) :
    Bank I n := fun i => if h : hidden rs x i then
      if bits ⟨i,h⟩ then mirror (x i) else x i
    else x i

theorem same_trace (rs : List (Rule I n)) (x : Bank I n) (bits : {i // hidden rs x i} → Bool) :
    trace rs x = trace rs (choose rs x bits) := by
  rw [trace_eq]
  constructor
  · funext i
    simp only [obs,choose]
    split_ifs <;> first | rfl | exact reflected _
  · intro i ne
    by_cases h : hidden rs x i
    · exact h.2
    exact False.elim (ne (by simp [choose,h]))

def fibre (rs : List (Rule I n)) (x : Bank I n) := {y : Bank I n // trace rs x = trace rs y}

def codes (rs : List (Rule I n)) (x : Bank I n) :
    ({i // hidden rs x i} → Bool) ≃ fibre rs x where
  toFun bits := ⟨choose rs x bits,same_trace rs x bits⟩
  invFun y i := decide (x i.val ≠ y.val i.val)
  left_inv bits := by
    funext i
    rcases i with ⟨i,h⟩
    have ne := different h.1
    cases b : bits ⟨i,h⟩ <;> simp [choose,h,b,ne]
  right_inv y := by
    obtain ⟨e,hs⟩ := (trace_eq rs x y.val).mp y.property
    apply Subtype.ext
    funext i
    by_cases eq : x i = y.val i
    · simp [choose,eq]
    obtain ⟨nb,rev⟩ := alternate (congrFun e i) eq
    have h : hidden rs x i := ⟨nb,hs i eq⟩
    simp [choose,h,eq,← rev]

theorem ambiguity [Fintype I] (rs : List (Rule I n)) (x : Bank I n) :
    Nat.card (fibre rs x) = 2 ^ Nat.card {i // hidden rs x i} := by
  rw [← Nat.card_congr (codes rs x),Nat.card_eq_fintype_card,Fintype.card_fun,
    Fintype.card_bool,Nat.card_eq_fintype_card]

theorem scalar [NeZero n] (x y : Bank I n) :
    (fun i => reading (x i)) = (fun i => reading (y i)) ↔ obs x = obs y := by
  constructor
  · intro h
    funext i
    have v := congrFun h i
    rcases lt_trichotomy (height (x i)) (height (y i)) with l|l|l
    · exact False.elim ((increasing l (by unfold height; omega)).ne v)
    · exact l
    · exact False.elim ((increasing l (by unfold height; omega)).ne v.symm)
  · intro e; funext i
    exact congrArg (fun t => contrast (vertex n t)) (congrFun e i)

theorem fixed_site {r : Rule I n} (x : Bank I n) {i : I} (h : r.move i = false) :
    step r x i = x i := by
  change x i + kick r x i = x i
  simp [kick,h]

theorem intervening (r s : Rule I n) (disjoint : ∀ i, r.move i = true → s.move i = false)
    (x y : Bank I n) (a : obs x = obs y)
    (b : obs (step s (step r x)) = obs (step s (step r y))) :
    obs (step r x) = obs (step r y) := by
  funext i
  cases h : r.move i with
  | false =>
    simp only [obs,fixed_site x h,fixed_site y h]
    exact congrFun a i
  | true =>
    have f := disjoint i h
    have z := congrFun b i
    simp only [obs,fixed_site (step r x) f,fixed_site (step r y) f] at z
    exact z

def pairs : List (Rule I n × Rule I n) → List (Rule I n)
  | [] => []
  | (r,s) :: rest => r :: s :: pairs rest

def frames : List (Rule I n × Rule I n) → Bank I n → List (I → ℕ)
  | [], x => [obs x]
  | (r,s) :: rest, x => obs x :: frames rest (step s (step r x))

theorem enough_frames (ls : List (Rule I n × Rule I n))
    (disj : ∀ p ∈ ls, ∀ i, p.1.move i = true → p.2.move i = false)
    (x y : Bank I n) : frames ls x = frames ls y ↔ trace (pairs ls) x = trace (pairs ls) y := by
  induction ls generalizing x y with
  | nil => simp [frames,pairs,trace]
  | cons p ls ih =>
    obtain ⟨r,s⟩ := p
    rw [frames,frames,pairs,trace,trace,trace,trace,List.cons.injEq,
      List.cons.injEq,List.cons.injEq,ih (fun p h => disj p (by simp [h]))]
    refine ⟨fun ⟨a,b⟩ => ⟨a,?_,b⟩,fun ⟨a,_,b⟩ => ⟨a,b⟩⟩
    exact intervening r s (disj (r,s) (by simp)) x y a ((trace_eq _ _ _).mp b).1
end
end DeepThought.SlipCoupled
