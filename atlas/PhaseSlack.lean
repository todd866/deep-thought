import PhaseRing
namespace DeepThought.PhaseSlack
open Equiv DeepThought.PhaseSwitch DeepThought.PhaseRing
noncomputable section

/-- Real phase lifts in half turns. Each comparison admits any winding. -/
def arc (r x y : ℝ) := ∃ k : ℤ, |y - x - 2 * k| ≤ r

theorem join {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (x y : ℝ) :
    (∃ z, arc r x z ∧ arc s z y) ↔ arc (r+s) x y := by
  constructor
  · rintro ⟨z,⟨i,hi⟩,j,hj⟩
    refine ⟨i+j,?_⟩
    rw [Int.cast_add]
    rw [abs_le] at hi hj ⊢
    constructor <;> linarith
  · rintro ⟨k,hk⟩
    rw [abs_le] at hk
    refine ⟨max (x-r) (y-2*k-s),⟨0,?_⟩,k,?_⟩ <;>
      simp only [Int.cast_zero,abs_le] <;> rw [_root_.max_def] <;> split <;>
      constructor <;> linarith

def bit (a : Bool) : ℝ := if a then 1 else 0
variable {X : Type}

/-- Subtract the ideal binary phase at each endpoint. A single real
    phase z participates in both comparisons at a shared vertex. -/
def walk : List (Cell X) → List ℝ → ℝ → ℝ → Prop
  | [], [], x, y => arc 0 x y
  | c :: cs, r :: rs, x, y =>
    ∃ z, arc r (x-bit c.2.1) (z-bit c.2.2) ∧ walk cs rs z y
  | _, _, _, _ => False

theorem collapse {cs : List (Cell X)} {a b : Bool} (h : linked cs a b)
    {rs : List ℝ} (len : rs.length = cs.length) (pos : ∀ r ∈ rs, 0 ≤ r)
    (x y : ℝ) :
    walk cs rs x y ↔ arc rs.sum (x-bit a) (y-bit b) := by
  induction cs generalizing a rs x with
  | nil =>
    change a = b at h
    subst b
    have : rs = [] := List.length_eq_zero_iff.mp len
    subst rs
    simp [walk,arc]
  | cons c cs ih =>
    cases rs with
    | nil => simp at len
    | cons r rs =>
      obtain ⟨rfl,tail⟩ := h
      have pp : ∀ t ∈ rs, 0 ≤ t := fun t ht => pos t (by simp [ht])
      rw [walk,List.sum_cons,← join (pos r (by simp)) (List.sum_nonneg pp)]
      constructor
      · rintro ⟨z,hz,hrest⟩
        exact ⟨z-bit c.2.2,hz,(ih tail (by simpa using len) pp z).mp hrest⟩
      · rintro ⟨z,hz,hrest⟩
        refine ⟨z+bit c.2.2,by simpa using hz,?_⟩
        apply (ih tail (by simpa using len) pp _).mpr
        simpa using hrest

theorem mismatch {s : ℝ} (x : ℝ) : arc s x (x-1) ↔ 1 ≤ s := by
  constructor
  · rintro ⟨k,h⟩
    rw [abs_le] at h
    by_cases hk : 0 ≤ k
    · have : (0:ℝ) ≤ k := by exact_mod_cast hk
      linarith
    · have hk' : k ≤ -1 := by omega
      have : (k:ℝ) ≤ -1 := by exact_mod_cast hk'
      linarith
  · intro h
    exact ⟨0,by simpa using h⟩

theorem reverseArc {r x y : ℝ} (h : arc r x y) : arc r y x := by
  obtain ⟨k,hk⟩ := h
  refine ⟨-k,?_⟩
  rw [Int.cast_neg,show x-y-2*(-(k:ℝ)) = -(y-x-2*k) by ring,abs_neg]
  exact hk

/-- Two neighbouring binary targets can share a reading starting at a quarter turn. -/
theorem overlap (x r : ℝ) (hr : 0 ≤ r) :
    (∃ y, arc r x y ∧ arc r (x-1) y) ↔ 1 ≤ 2*r := by
  rw [two_mul,← mismatch x,← join hr hr]
  exact exists_congr (fun _ => and_congr_right (fun _ => ⟨reverseArc,reverseArc⟩))

theorem closure {cs : List (Cell X)} {b : Bool} (h : linked cs false b)
    {rs : List ℝ} (len : rs.length = cs.length) (pos : ∀ r ∈ rs, 0 ≤ r)
    (x : ℝ) : walk cs rs x x ↔ b = false ∨ 1 ≤ rs.sum := by
  rw [collapse h len pos]
  cases b
  · simp only [bit,Bool.false_eq_true,ite_false,sub_zero,true_or,iff_true]
    exact ⟨0,by simpa using List.sum_nonneg pos⟩
  · simpa [bit] using (mismatch (s := rs.sum) x)

variable [DecidableEq X] [Fintype X]

def implementsRing (w : List (Wire X)) (p : Perm X) (rs : List ℝ) (x : ℝ) :=
  ∃ b, ∃ cs : List (Cell X), cs.map Prod.fst = w ∧ linked cs false b ∧
    run cs = p ∧ walk cs rs x x

theorem criterion {w : List (Wire X)} (proper : ∀ u ∈ w, u.1 ≠ u.2)
    (p : Perm X) {rs : List ℝ} (len : rs.length = w.length)
    (pos : ∀ r ∈ rs, 0 ≤ r) (x : ℝ) :
    implementsRing w p rs x ↔ Realizes w p ∧ (Perm.sign p = 1 ∨ 1 ≤ rs.sum) := by
  constructor
  · rintro ⟨b,cs,hw,h,r,hx⟩
    have route : routes w false b p := ⟨cs,hw,h,r⟩
    obtain ⟨real,sgn⟩ := (exactRoutes w proper false b p).mp route
    refine ⟨real,?_⟩
    rcases (closure h (by simpa [← hw] using len) pos x).mp hx with eq|slack
    · exact Or.inl (by simpa [eq,parity] using sgn)
    · exact Or.inr slack
  · rintro ⟨⟨cs,rfl,rfl⟩,cond⟩
    obtain ⟨b,ds,hw,h,r⟩ := thread cs false
    refine ⟨b,ds,hw,h,r,?_⟩
    apply (closure h (by rw [← hw] at len; simpa using len) pos x).mpr
    rcases cond with even|slack
    · have sg := endpoint h (fun c hc => proper c.1 (hw ▸ List.mem_map_of_mem hc))
      rw [r,even] at sg
      left
      revert sg
      cases b <;> decide
    · exact Or.inr slack

theorem uniform {w : List (Wire X)} (proper : ∀ u ∈ w, u.1 ≠ u.2)
    (p : Perm X) (r x : ℝ) (hr : 0 ≤ r) :
    implementsRing w p (List.replicate w.length r) x ↔
      Realizes w p ∧ (Perm.sign p = 1 ∨ 1 ≤ (w.length : ℝ) * r) := by
  have pos : ∀ t ∈ List.replicate w.length r, 0 ≤ t := by
    intro t ht
    exact (List.mem_replicate.mp ht).2.symm ▸ hr
  rw [criterion proper p (by simp) pos x,List.sum_replicate,nsmul_eq_mul]

/-- An odd program can leave a common positive reserve precisely above threshold. -/
theorem reserve {w : List (Wire X)} (proper : ∀ u ∈ w, u.1 ≠ u.2)
    {p : Perm X} (hp : Realizes w p) (odd : Perm.sign p ≠ 1) (r x : ℝ) :
    (∃ t : ℝ, 0 ≤ t ∧ t < r ∧ implementsRing w p (List.replicate w.length t) x)
      ↔ 1 < (w.length : ℝ) * r := by
  have hn : (0:ℝ) ≤ w.length := by positivity
  constructor
  · rintro ⟨t,ht,lt,h⟩
    have bound := ((uniform proper p t x ht).mp h).2.resolve_left odd
    have pos : (0:ℝ) < w.length := by
      by_contra! e
      have z := le_antisymm e hn
      rw [z,zero_mul] at bound
      norm_num at bound
    exact lt_of_le_of_lt bound (mul_lt_mul_of_pos_left lt pos)
  · intro h
    have pos : (0:ℝ) < w.length := by
      by_contra! e
      have z := le_antisymm e hn
      rw [z,zero_mul] at h
      norm_num at h
    refine ⟨1 / w.length,by positivity,(div_lt_iff₀ pos).mpr (by rwa [mul_comm]),?_⟩
    apply (uniform proper p _ x (by positivity)).mpr
    exact ⟨hp,Or.inr (by rw [mul_one_div_cancel pos.ne'])⟩

theorem transition :
    ∃ w : List (Wire X), 2 * w.length = Fintype.card X * (Fintype.card X - 1) ∧
      ∀ (p : Perm X) (r x : ℝ), 0 ≤ r →
        (implementsRing w p (List.replicate w.length r) x ↔
          Perm.sign p = 1 ∨ 1 ≤ (w.length : ℝ) * r) := by
  obtain ⟨w,len,ok,h⟩ := properFabric (Finset.univ : Finset X)
  refine ⟨w,len,fun p r x hr => ?_⟩
  rw [uniform ok p r x hr,and_iff_right (h p (by simp))]

end
end DeepThought.PhaseSlack
