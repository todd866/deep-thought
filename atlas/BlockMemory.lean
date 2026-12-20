import MemoryClock
namespace DeepThought.BlockMemory
variable {Y : Type} {D a b q : ℕ}

/-- Time is visible only modulo D. The observer has q internal states. -/
def runs (D q : ℕ) (y : ℕ → Y) :=
  ∃ (R : Fin q → ℕ → Fin q × Y) (s : ℕ → Fin q),
    ∀ t, R (s t) (t % D) = (s (t+1),y t)

def loop (y : ℕ → Y) (start period : ℕ) :=
  ∀ t, y (start+t+period) = y (start+t)

theorem necessary (y : ℕ → Y) (h : runs D q y) :
    ∃ a b : ℕ, 0 < b ∧ a+b ≤ q ∧ loop y (a*D) (b*D) := by
  obtain ⟨R,s,e⟩ := h
  obtain ⟨a,b,l,c,r⟩ := MemoryClock.repeatBlock s D
  rw [Fintype.card_fin] at c
  rw [add_mul] at r
  have step (t : ℕ) (eq : s (t+b*D) = s t) :
      (s (t+b*D+1),y (t+b*D)) = (s (t+1),y t) := by
    rw [← e,← e t,eq,Nat.add_mul_mod_self_right]
  have same (t : ℕ) : s (a*D+t+b*D) = s (a*D+t) := by
    induction t with
    | zero => simpa using r.symm
    | succ t ih =>
      rw [← Nat.add_assoc, Nat.add_right_comm (a*D+t) 1]
      exact congrArg Prod.fst (step _ ih)
  exact ⟨a,b,l,c,fun t => congrArg Prod.snd (step _ (same t))⟩

def suffix (y : ℕ → Y) (D j t : ℕ) := y (j*D+t)

theorem compress (y : ℕ → Y) (p : 0 < b) (h : loop y (a*D) (b*D)) :
    ∃ code : ℕ → Fin (a+b), ∀ j, suffix y D (code j).val = suffix y D j := by
  let code (j : ℕ) : Fin (a+b) :=
    if e : j < a then ⟨j,by omega⟩ else ⟨a+(j-a)%b,by have := Nat.mod_lt (j-a) p; omega⟩
  refine ⟨code,fun j => ?_⟩
  by_cases e : j < a
  · simp [code,e]
  have per : Function.Periodic (fun i => suffix y D (a+i)) b := by
    intro i
    funext t
    unfold suffix
    simpa only [add_mul,add_assoc,add_comm,add_left_comm] using h (i*D+t)
  have z := per.nat_mul ((j-a)/b) ((j-a)%b)
  rw [Nat.cast_id,mul_comm ((j-a)/b) b,Nat.mod_add_div,Nat.add_sub_of_le (by omega : a ≤ j)] at z
  simpa [code,e] using z.symm

theorem sufficient (d : 0 < D) (y : ℕ → Y) (p : 0 < b) (c : a+b ≤ q)
    (h : loop y (a*D) (b*D)) : runs D q y := by
  classical
  obtain ⟨code,w⟩ := compress y p h
  let label (j : ℕ) := Classical.choose (show ∃ i : Fin (a+b), suffix y D i.val = suffix y D j from
    ⟨code j,w j⟩)
  have rep (j : ℕ) : suffix y D (label j).val = suffix y D j :=
    Classical.choose_spec (show ∃ i : Fin (a+b), suffix y D i.val = suffix y D j from ⟨code j,w j⟩)
  have agree (i j : ℕ) (e : suffix y D i = suffix y D j) : label i = label j := by
    unfold label
    simp only [e]
  let s (t : ℕ) := Fin.castLE c (label (t/D))
  let out (t : ℕ) := (s (t+1), y t)
  let read (t : ℕ) := (s t, t%D)
  let _ : Nonempty (Fin q × Y) := ⟨out 0⟩
  have factor : Function.FactorsThrough out read := by
    intro x z eq
    have r : x%D = z%D := congrArg Prod.snd eq
    have v : (label (x/D)).val = (label (z/D)).val :=
      congrArg (fun u : Fin q × ℕ => u.1.val) eq
    have u := (rep (x/D)).symm.trans ((congrArg (suffix y D) v).trans (rep (z/D)))
    apply Prod.ext
    · apply congrArg (Fin.castLE c)
      apply agree
      rw [Nat.add_div d,Nat.add_div d (a:=z),r]
      funext t
      simpa only [suffix,add_mul,add_assoc] using
        congrFun u (1/D*D + (if D ≤ z%D + 1%D then 1 else 0)*D + t)
    · have v1 := congrFun u (z%D)
      unfold suffix at v1
      rw [Nat.div_add_mod' z,← r,Nat.div_add_mod'] at v1
      exact v1
  obtain ⟨f,e⟩ := (Function.factorsThrough_iff out).mp factor
  exact ⟨fun i t => f (i,t),s,fun t => (congrFun e t).symm⟩

def blocks (T D : ℕ) := (T+D-1)/D
def cycles (P D : ℕ) := P / P.gcd D

theorem ceiling (d : 0 < D) (T a : ℕ) : blocks T D ≤ a ↔ T ≤ a*D := by
  unfold blocks
  rw [Nat.div_le_iff_le_mul d]
  omega

theorem multiple (d : 0 < D) (P : ℕ) : cycles P D * D = P.lcm D := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_right P d)
  unfold cycles
  rw [← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),Nat.gcd_mul_lcm]

theorem exactCost (d : 0 < D) (y : ℕ → Y) (T P : ℕ) (p : 0 < P)
    (shape : ∀ t r, 0 < r → (loop y t r ↔ T ≤ t ∧ P ∣ r)) :
    runs D q y ↔ blocks T D + cycles P D ≤ q := by
  constructor
  · intro run
    obtain ⟨a,b,l,c,e⟩ := necessary y run
    obtain ⟨t,v⟩ := (shape _ _ (Nat.mul_pos l d)).mp e
    have u : cycles P D ≤ b := by
      apply Nat.le_of_mul_le_mul_right _ d
      rw [multiple d]
      exact Nat.le_of_dvd (Nat.mul_pos l d) (Nat.lcm_dvd v (dvd_mul_left _ _))
    exact (Nat.add_le_add ((ceiling d T a).mpr t) u).trans c
  intro bound
  have z : 0 < cycles P D * D := by rw [multiple d]; exact Nat.lcm_pos p d
  apply sufficient d y (Nat.pos_of_mul_pos_right z) bound
  exact (shape _ _ z).mpr ⟨(ceiling d T _).mp le_rfl,by rw [multiple d]; exact Nat.dvd_lcm_left _ _⟩

theorem minimal (d : 0 < D) (y : ℕ → Y) (T P : ℕ) (p : 0 < P)
    (cycle : loop y T P)
    (first : ∀ t r, 0 < r → loop y t r → T ≤ t)
    (least : ∀ r, 0 < r → loop y T r → P ≤ r) :
    runs D q y ↔ blocks T D + cycles P D ≤ q := by
  apply exactCost d y T P p
  let z (i : ℕ) := y (T+i)
  have per : Function.Periodic z P := by
    intro i
    unfold z
    rw [← Nat.add_assoc]
    exact cycle i
  intro t r hr
  constructor
  · intro h
    have a := first t r hr h
    refine ⟨a,?_⟩
    have earlier : Function.Periodic z r := by
      intro i
      have shift := per.nat_mul t
      rw [Nat.cast_id] at shift
      have l := Nat.le_mul_of_pos_right t p
      have e := h (T+i+t*P-t)
      rw [Nat.add_sub_of_le (by omega : t ≤ T+i+t*P)] at e
      have b : z (i+r+t*P) = z (i+t*P) := by
        unfold z
        rw [Nat.add_right_comm i r]
        simpa only [Nat.add_assoc] using e
      rwa [shift,shift] at b
    have rem : loop y T (r%P) := by
      intro i
      have e := per.nat_mul (r/P) (i+r%P)
      rw [Nat.cast_id,mul_comm (r/P) P,Nat.add_assoc,Nat.mod_add_div,earlier] at e
      rw [Nat.add_assoc]
      exact e.symm
    apply Nat.dvd_of_mod_eq_zero
    by_contra ne
    exact (Nat.mod_lt r p).not_ge (least _ (Nat.pos_of_ne_zero ne) rem)
  rintro ⟨a,⟨b,rfl⟩⟩ i
  have e := per.nat_mul b (t-T+i)
  unfold z at e
  rw [Nat.cast_id,mul_comm b P,← Nat.add_assoc,← Nat.add_assoc,Nat.add_sub_of_le a] at e
  exact e

end DeepThought.BlockMemory
