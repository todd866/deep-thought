import Std
namespace DeepThought.TravellingClock

abbrev Stream := Nat → Prop
def shift (n : Nat) (x : Stream) : Stream := fun i => x (i+n)
def periodic (x : Stream) (p : Nat) := ∀ i, x (i+p) = x i
def half (x : Stream) := ∃ F : Stream → Stream,
  (∀ n, ∃ m, F (shift n x) = shift m x) ∧
  ∀ n, F (F (shift n x)) = shift (n+1) x

-- A half-step must act as a fixed phase translation on the orbit.
theorem criterion (x : Stream) :
    half x ↔ ∃ m, shift (m+m) x = shift 1 x := by
  constructor
  · rintro ⟨F,keep,sq⟩
    obtain ⟨m,h⟩ := keep 0
    have move (n) : F (shift n x) = shift (m+n) x := by
      induction n with
      | zero => exact h
      | succ n ih =>
        rw [← sq n,ih,sq,Nat.add_assoc]
    exact ⟨m,(move m).symm.trans ((congrArg F h.symm).trans (sq 0))⟩
  · rintro ⟨m,h⟩
    refine ⟨shift m,fun n => ⟨m+n,?_⟩,fun n => ?_⟩
    · funext i; exact congrArg x (Nat.add_assoc i m n)
    · funext i
      have e := congrFun h (i+n)
      unfold shift at *
      rw [show i+m+m+n=i+n+(m+m) by omega, e,Nat.add_assoc]

def pulse (p offset : Nat) : Stream := fun i => p ∣ i + offset

theorem repeats (p a : Nat) : periodic (pulse p a) p := by
  intro i
  unfold pulse
  rw [show i+p+a=i+a+p by omega]
  exact propext (Nat.dvd_add_left (Nat.dvd_refl p))

private theorem single {p n : Nat} (h : 0 < n) (u : n < p+p) :
    p ∣ n ↔ n = p := by
  constructor
  · rintro ⟨k,rfl⟩
    have small : k < 2 := by
      apply Nat.lt_of_not_ge
      intro bad
      have := Nat.mul_le_mul_left p (show 2 ≤ k by omega)
      rw [Nat.mul_two] at this
      omega
    have : k = 1 := by
      by_cases z : k = 0
      · simp [z] at h
      omega
    rw [this,Nat.mul_one]
  · rintro rfl; exact Nat.dvd_refl _

theorem sharp (p : Nat) (hp : 1 < p) (odd : p % 2 = 1) :
    half (pulse p 1) ∧ ¬ half (pulse (p+1) 2) ∧
    ∀ i, i+1 < 2*p → pulse p 1 i = pulse (p+1) 2 i := by
  refine ⟨(criterion _).mpr ⟨p/2+1,?_⟩,?_,?_⟩
  · funext i
    unfold shift
    rw [show i+(p/2+1+(p/2+1))=i+1+p by omega,repeats]
  · intro h
    obtain ⟨m,e⟩ := (criterion _).mp h
    have a : shift 1 (pulse (p+1) 2) (p-2) := by
      unfold shift pulse
      rw [show p-2+1+2=p+1 by omega]
      exact Nat.dvd_refl _
    rw [← e] at a
    have even : 2 ∣ p+1 := ⟨(p+1)/2,by omega⟩
    have := Nat.dvd_trans even a
    omega
  · intro i hi
    unfold pulse
    exact propext (by rw [single (by omega) (by omega),single (by omega) (by omega)]; omega)

theorem deadline {x y : Stream} {p : Nat} (hp : 1 < p)
    (a : periodic x p) (b : periodic y (p+1))
    (same : ∀ i, i < 2*p → x i = y i) : x = y := by
  have flat (i : Nat) (hi : i < p) : x i = x 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← a (i+1),same _ (by omega),show i+1+p=i+(p+1) by omega,
        b,← same i (by omega),ih (by omega)]
  have allx (i : Nat) : x i = x 0 := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases h : i < p
      · exact flat i h
      exact (show x i = x (i-p) by simpa [Nat.sub_add_cancel (Nat.le_of_not_lt h)] using a (i-p)).trans
        (ih (i-p) (by omega))
  funext i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i < p+1
    · exact same i (by omega)
    have e := b (i-(p+1))
    rw [Nat.sub_add_cancel (Nat.le_of_not_lt h)] at e
    rw [e,← ih _ (by omega),allx i,allx (i-(p+1))]

-- Width w sampled for t consecutive frames covers w+t-1 consecutive sites.
def decides (p w t : Nat) := ∀ x y : Stream, periodic x p → periodic y (p+1) →
  (∀ n < t, ∀ i < w, shift n x i = shift n y i) → (half x ↔ half y)

theorem threshold {p w t : Nat} (hp : 1 < p) (odd : p % 2 = 1)
    (hw : 0 < w) (ht : 0 < t) : decides p w t ↔ 2*p+1 ≤ w+t := by
  constructor
  · intro d
    apply Nat.le_of_not_gt
    intro short
    obtain ⟨yes,no,same⟩ := sharp p hp odd
    exact no ((d _ _ (repeats p 1) (repeats (p+1) 2)
      (fun n hn i hi => same (i+n) (by omega))).mp yes)
  · intro bound x y a b movie
    have e := deadline hp a b (by
      intro j hj
      let n := min j (t-1)
      have hn : n < t := by unfold n; omega
      have hi : j-n < w := by unfold n; omega
      have pair := movie n hn (j-n) hi
      unfold shift at pair
      rw [Nat.sub_add_cancel (show n ≤ j by unfold n; omega)] at pair
      exact pair)
    rw [e]

end DeepThought.TravellingClock
