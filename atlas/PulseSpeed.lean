import PulseRelay

/-! A bound on all local readers and a physical layout attaining it. -/
namespace DeepThought.PulseSpeed
open ExchangePulse PulseWake PulseEcho PulseEnds PulseRelay
open scoped Classical
noncomputable section
variable {D L : ℕ} {X : Type}

abbrev Bits (D : ℕ) := Fin (D+1) → Bool
def radius (D : ℕ) := (D+1)/2
def within (i j t : ℕ) := i ≤ j+t ∧ j ≤ i+t

-- same c x y says that the two states agree at site c. Site memory
-- need not be finite, and the competing update need not be reversible.
structure Local (start : Bits D → X) (u : X → X) (f : X → ℤ) (c : ℕ)
    (same : ℕ → X → X → Prop) : Prop where
  init : ∀ b a r, (∀ i : Fin (D+1), i.val = r → b i = a i) → same r (start b) (start a)
  step : ∀ x y r, (∀ s, within s r 1 → same s x y) → same r (u x) (u y)
  see : ∀ x y, same c x y → f x = f y

variable {start : Bits D → X} {u : X → X} {f : X → ℤ} {c : ℕ} {same : ℕ → X → X → Prop}

theorem cone (h : Local start u f c same) (b a : Bits D) (t r : ℕ)
    (agree : ∀ i : Fin (D+1), within i.val r t → b i = a i) :
    same r (u^[t] (start b)) (u^[t] (start a)) := by
  induction t generalizing r with
  | zero =>
    apply h.init
    intro i e
    apply agree
    simp [within,e]
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    apply h.step
    intro s hs
    apply ih
    intro i he
    apply agree
    unfold within at *
    omega

theorem necessary (h : Local start u f c same) (hd : 0 < D) (t : ℕ)
    (works : ∀ b, f (u^[t] (start b)) = polarity (b 0) (b (Fin.last D))) :
    c ≤ t ∧ D ≤ c+t := by
  let z : Bits D := fun _ => false
  have ne : (0 : Fin (D+1)) ≠ Fin.last D := by
    intro e
    have := congrArg Fin.val e
    simp at this
    omega
  constructor
  · by_contra! lt
    let q : Bits D := fun i => decide (i = 0)
    have eq := h.see _ _ (cone h z q t c (by
      intro i a
      have v : i ≠ 0 := by
        rintro rfl
        simp [within] at a
        omega
      simp [z,q,v]))
    rw [works,works] at eq
    simp [z,q,polarity,Ne.symm ne] at eq
  · by_contra! lt
    let q : Bits D := fun i => decide (i = Fin.last D)
    have eq := h.see _ _ (cone h z q t c (by
      intro i a
      have v : i ≠ Fin.last D := by
        rintro rfl
        simp [within] at a
        omega
      simp [z,q,v]))
    rw [works,works] at eq
    simp [z,q,polarity,ne] at eq

theorem lower_bound (h : Local start u f c same) (hd : 0 < D) (t : ℕ)
    (works : ∀ b, f (u^[t] (start b)) = polarity (b 0) (b (Fin.last D))) :
    radius D ≤ t := by
  have := necessary h hd t works
  unfold radius
  omega

-- Fold each wire along the chain. One crossing time holds a round trip
-- with three spare hops. For odd D the right lane waits at the start.
def reach (D delay t : ℕ) :=
  let a := t % travel D
  min D (min (a-delay) (travel D-a))

def left (D t : ℕ) := reach D 0 t
def right (D t : ℕ) := D - reach D (D%2) t

theorem hop (D w t : ℕ) : within (reach D w t) (reach D w (t+1)) 1 := by
  have pos : 0 < travel D := by unfold travel; omega
  have a := Nat.mod_lt t pos
  have e : (t+1) % travel D = (t % travel D + 1) % travel D := by
    rw [Nat.mod_add_mod]
  unfold reach within
  dsimp
  rw [e]
  by_cases r : t % travel D + 1 = travel D
  · rw [r,Nat.mod_self]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : t % travel D + 1 < travel D)]
    omega

theorem wiring (D t : ℕ) :
    within (left D t) (left D (t+1)) 1 ∧ within (right D t) (right D (t+1)) 1 := by
  refine ⟨hop D 0 t,?_⟩
  have a := hop D (D%2) t
  unfold right within at *
  omega

theorem meeting (D : ℕ) :
    left D (radius D) = radius D ∧ right D (radius D) = radius D := by
  have e : radius D < travel D := by unfold radius travel; omega
  unfold left right reach
  dsimp
  rw [Nat.mod_eq_of_lt e]
  unfold radius travel
  omega

theorem base (D : ℕ) : left D 0 = 0 ∧ right D 0 = D := by
  simp [left,right,reach]

theorem back (D : ℕ) : left D (4*travel D) = 0 ∧ right D (4*travel D) = D := by
  simp [left,right,reach]

abbrev Machine (D L : ℕ) := State (path D) L

def launch (L : ℕ) (b : Bits D) : Machine D L := (scene (path D) Fin.val b 0,clean L)

def together (r : ℕ) (x y : Machine D L) :=
  (∀ i : Fin (D+1), i.val = r → probe i x.1 = probe i y.1) ∧
  (∀ a : Fin (L+1), left D (a.val+1) = r → (x.2 a).1 = (y.2 a).1) ∧
  (∀ a : Fin (L+1), right D (a.val+1) = r → (x.2 a).2 = (y.2 a).2)

-- The clock update is nearest-neighbour on the path, including blank tests.
theorem local_probe (x y : Pair (path D)) (i : Fin (D+1))
    (eq : ∀ j : Fin (D+1), within j.val i.val 1 → probe j x = probe j y) :
    probe i (dynamics (path D) x) = probe i (dynamics (path D) y) := by
  have self := eq i (by unfold within; omega)
  have cur : x.val.2 i = y.val.2 i := congrArg Prod.snd self
  have old : x.val.1 i = y.val.1 i := congrArg Prod.fst self
  have transfer (a b : Pair (path D))
      (e : ∀ j : Fin (D+1), within j.val i.val 1 → probe j a = probe j b)
      (h : block (path D) a.val.2 i) : block (path D) b.val.2 i := by
    obtain ⟨v,vi,j,vj,blank⟩ := h
    refine ⟨v,vi,j,vj,?_⟩
    have dist : within j.val i.val 1 := by
      unfold path at vi vj
      unfold within
      omega
    exact (congrArg Prod.snd (e j dist)).symm.trans blank
  have gate := propext (Iff.intro (transfer x y eq) (transfer y x (fun j h => (eq j h).symm)))
  change (x.val.2 i, turn (path D) x.val.2 x.val.1 i) =
    (y.val.2 i, turn (path D) y.val.2 y.val.1 i)
  unfold turn
  rw [gate,cur,old]

theorem local_relay (sized : L+1 = 4*travel D) (x y : Machine D L) (r : ℕ)
    (e : ∀ s, within s r 1 → together s x y) :
    together r (relay 0 (Fin.last D) (path D) L x) (relay 0 (Fin.last D) (path D) L y) := by
  refine ⟨?_,?_,?_⟩
  · rintro i rfl
    apply local_probe
    exact fun j h => (e _ h).1 j rfl
  · rintro a rfl
    have eq := (e _ (wiring D a.val).1)
    rw [relay_bank,relay_bank]
    by_cases z : a.val = 0
    · have s := eq.1 0 (by rw [z,(base D).1]; rfl)
      have w := eq.2.1 (Fin.last L) (by simp only [Fin.val_last,sized,z,(back D).1,(base D).1])
      simp only [roll,z,ite_true,load,ends,w,s]
    · simp only [roll,ite_eq_right z]
      exact eq.2.1 _ (by dsimp; rw [Nat.sub_add_cancel (by omega : 1 ≤ a.val)])
  · rintro a rfl
    have eq := (e _ (wiring D a.val).2)
    rw [relay_bank,relay_bank]
    by_cases z : a.val = 0
    · have s := eq.1 (Fin.last D) (by rw [z,(base D).2]; rfl)
      have w := eq.2.2 (Fin.last L) (by simp only [Fin.val_last,sized,z,(back D).2,(base D).2])
      simp only [roll,z,ite_true,load,ends,w,s]
    · simp only [roll,ite_eq_right z]
      exact eq.2.2 _ (by dsimp; rw [Nat.sub_add_cancel (by omega : 1 ≤ a.val)])

theorem layout (sized : L+1 = 4*travel D) (k : Fin (L+1)) (mid : k.val+1 = radius D) :
    Local (launch (D:=D) L) (relay 0 (Fin.last D) (path D) L) (readAt k) (radius D) together := by
  refine ⟨?_,local_relay sized,?_⟩
  · intro b a r e
    refine ⟨?_,fun _ _ => rfl,fun _ _ => rfl⟩
    intro i hi
    change (layer Fin.val b 0 i,layer Fin.val b 1 i) =
      (layer Fin.val a 0 i,layer Fin.val a 1 i)
    unfold layer
    rw [e i hi]
  · intro x y h
    have pkt := Prod.ext (h.2.1 k (by rw [mid,(meeting D).1])) (h.2.2 k (by rw [mid,(meeting D).2]))
    unfold readAt
    rw [pkt]

theorem optimal (D : ℕ) (hd : 0 < D) :
    ∃ (L : ℕ) (k : Fin (L+1)), L+1 = 4*travel D ∧ k.val+1 = radius D ∧
      Local (launch (D:=D) L) (relay 0 (Fin.last D) (path D) L) (readAt k) (radius D) together ∧
      ∀ b : Bits D, readAt k ((relay 0 (Fin.last D) (path D) L)^[radius D] (launch L b)) =
        polarity (b 0) (b (Fin.last D)) := by
  let L := 4*travel D-1
  let k : Fin (L+1) := ⟨radius D-1,by unfold L radius travel; omega⟩
  have sized : L+1 = 4*travel D := by unfold L travel; omega
  have mid : k.val+1 = radius D := by dsimp [k,radius]; omega
  refine ⟨L,k,sized,mid,layout sized k mid,?_⟩
  intro b
  have e := arrived 0 (Fin.last D) (scene (path D) Fin.val b 0) k 0 (by omega)
  rw [zero_add,mid,Function.iterate_zero_apply] at e
  exact e.trans (at_start b _ _ hd rfl rfl _)

end
end DeepThought.PulseSpeed
