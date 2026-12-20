import Mathlib
noncomputable section
namespace DeepThought.GainTrace
variable (r : ℕ → ℝ)

/-- A component receives the input with gain 1, its partner with gain 1-2r.
Common drift is unrestricted. Each residual has magnitude at most 0.01. -/
def Run : List Bool → ℝ → ℝ → Prop
  | [], x, y => x = 0 ∧ y = 0
  | b::w, x, y => ∃ u v g a c : ℝ, Run w u v ∧ |a| ≤ 1/100 ∧ |c| ≤ 1/100 ∧
      x = (u + if b then 2 else 0)/3 + g + a ∧
      y = (v + (1-2*r w.length)*(if b then 2 else 0))/3 + g + c

def Seen : List Bool → ℝ → Prop
  | [], z => z = 0
  | b::w, z => ∃ q, Seen w q ∧
      |3*z - q - (if b then 2*r w.length else 0)| ≤ 3/100

theorem project (w : List Bool) (x y : ℝ) (h : Run r w x y) :
    Seen r w ((x-y)/2) := by
  induction w generalizing x y with
  | nil =>
    obtain ⟨rfl,rfl⟩ := h
    change ((0:ℝ)-0)/2 = 0
    norm_num
  | cons b w ih =>
    obtain ⟨u,v,g,a,c,hu,ha,hc,rfl,rfl⟩ := h
    refine ⟨_,ih _ _ hu,?_⟩
    rw [abs_le] at ha hc ⊢
    cases b <;> simp <;> constructor <;> linarith

theorem bounded (unit : ∀ t, 0 ≤ r t ∧ r t ≤ 1) (grows : Monotone r) (w : List Bool) (z : ℝ) (h : Seen r w z) :
    -(3/200) ≤ z ∧ z ≤ r (w.length-1) + 3/200 := by
  induction w generalizing z with
  | nil =>
    change z = 0 at h
    have u := unit 0
    constructor <;> norm_num [h]; linarith
  | cons b w ih =>
    obtain ⟨q,a,c⟩ := h
    have u := ih q a
    have v := grows (Nat.sub_le w.length 1)
    have d := unit w.length
    rw [abs_le] at c
    rw [List.length_cons,Nat.add_sub_cancel]
    cases b <;> simp at c <;> constructor <;> linarith

theorem peel (unit : ∀ t, 0 ≤ r t ∧ r t ≤ 1) (grows : Monotone r) (T : ℕ)
    (margin : ∀ n, T ≤ n → 81/100 < 2*r n - r (n-1))
    (u v : List Bool) (len : u.length = v.length) (late : T ≤ u.length)
    (b c : Bool) (x y E : ℝ) (a : Seen r (b::u) x) (d : Seen r (c::v) y)
    (close : |x-y| ≤ E) (small : E ≤ 24/100) :
    b = c ∧ ∃ p q, Seen r u p ∧ Seen r v q ∧ |p-q| ≤ 3*E+6/100 := by
  obtain ⟨p,hp,f⟩ := a
  obtain ⟨q,hq,g⟩ := d
  have lu := bounded r unit grows _ _ hp
  have lv := bounded r unit grows _ _ hq
  have m := margin _ late
  clear margin
  rw [abs_le] at close f g
  rw [← len] at g lv
  have eq : b = c := by
    by_contra ne
    cases b <;> cases c <;> simp_all only [Bool.false_eq_true,↓reduceIte,not_true_eq_false] <;> linarith
  subst c
  exact ⟨rfl,p,q,hp,hq,abs_le.mpr (by constructor <;> linarith)⟩

theorem recover (unit : ∀ t, 0 ≤ r t ∧ r t ≤ 1) (grows : Monotone r) (T : ℕ)
    (margin : ∀ n, T ≤ n → 81/100 < 2*r n - r (n-1))
    (u v : List Bool) (len : u.length = v.length) (late : T+3 ≤ u.length)
    (x y : ℝ) (a : Run r u x y) (d : Run r v x y) : u.take 3 = v.take 3 := by
  have p := project r _ _ _ a
  have q := project r _ _ _ d
  clear a d
  rcases u with _|⟨b,_|⟨c,_|⟨f,u⟩⟩⟩ <;> simp at late
  rcases v with _|⟨g,_|⟨h,_|⟨j,v⟩⟩⟩ <;> simp only [List.length_cons,List.length_nil] at len <;> try omega
  obtain ⟨rfl,s,t,p₁,q₁,e₁⟩ := peel r unit grows T margin _ _ (by simp only [List.length_cons]; omega)
    (by simp only [List.length_cons]; omega) _ _ _ _ 0 p q (by simp) (by norm_num)
  obtain ⟨rfl,l,m,p₂,q₂,e₂⟩ := peel r unit grows T margin _ _ (by simp only [List.length_cons]; omega)
    (by simp only [List.length_cons]; omega) _ _ _ _ _ p₁ q₁ e₁ (by norm_num)
  have z := (peel r unit grows T margin _ _ (by omega) (by omega) _ _ _ _ _ p₂ q₂ e₂ (by norm_num)).1
  simp [z]

/-- An adversary can hide the common component with a suitable shared offset. -/
theorem lift (w : List Bool) (z : ℝ) (h : Seen r w z) : Run r w z (-z) := by
  induction w generalizing z with
  | nil =>
    change z = 0 at h
    exact ⟨h,by rw [h,neg_zero]⟩
  | cons b w ih =>
    obtain ⟨q,hq,f⟩ := h
    let a := (3*z-q-(if b then 2*r w.length else 0))/3
    have ha : |a| ≤ 1/100 := by
      unfold a
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<3)]
      linarith
    refine ⟨q,-q,-(1-r w.length)*(if b then 2 else 0)/3,a,-a,ih _ hq,ha,by rwa [abs_neg],?_,?_⟩ <;>
      unfold a <;> cases b <;> simp <;> ring

end DeepThought.GainTrace
