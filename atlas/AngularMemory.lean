import Mathlib
namespace DeepThought.AngularMemory
open Real
noncomputable section

def restore (a x : ℝ) := x - a * sin (2*x)
def drive (b : Bool) : ℝ := if b then π else 0
def angle (a : ℝ) (b : ℕ → Bool) (e : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => restore a (angle a b e k) + drive (b k) + e k

def oddCount (b : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | k+1 => oddCount b k ^^ b k

def offset (a : ℝ) (e : ℕ → ℝ) := angle a (fun _ => false) e

theorem shift (a : ℝ) (b : ℕ → Bool) (e : ℕ → ℝ) (n : ℕ) :
    sin (2 * angle a b e n) = sin (2 * offset a e n) ∧
    ∀ t : ℝ, cos (angle a b e n + t) =
      if oddCount b n then -cos (offset a e n + t) else cos (offset a e n + t) := by
  induction n with
  | zero => simp [angle,offset,oddCount]
  | succ k ih =>
    let d := -a * sin (2 * offset a e k) + e k
    have z : offset a e (k+1) = offset a e k + d := by
      unfold offset d
      rw [angle]
      simp [restore,drive,offset]
      ring
    have y : angle a b e (k+1) = angle a b e k + d + drive (b k) := by
      rw [angle,restore,ih.1]
      unfold d
      ring
    have aux (t : ℝ) : sin (2*(angle a b e k + t)) = sin (2*(offset a e k + t)) := by
      have c := ih.2 t
      have s := ih.2 (t-π/2)
      rw [← add_sub_assoc,← add_sub_assoc,cos_sub_pi_div_two,cos_sub_pi_div_two] at s
      rw [sin_two_mul,sin_two_mul,c,s]
      cases oddCount b k <;> simp
    rw [z,y,oddCount]
    constructor
    · cases b k <;> simp [drive,mul_add]
      <;> simpa only [mul_add] using aux d
    · intro t
      rw [add_assoc,add_assoc,add_assoc,ih.2]
      cases b k <;> cases oddCount b k <;>
        simp [drive,d,add_comm π t,← add_assoc,cos_add_pi]

theorem slope (a x y : ℝ) (ha : 0 ≤ a) (h : x ≤ y) :
    (1-2*a)*(y-x) ≤ restore a y - restore a x := by
  have u := abs_sin_sub_sin_le (2*y) (2*x)
  rw [abs_of_nonneg (show 0 ≤ 2*y-2*x by linarith)] at u
  unfold restore
  linarith [mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) u) ha]

theorem ordered (a : ℝ) (ha : 0 ≤ a) (cap : a ≤ 1/2) : Monotone (restore a) := by
  intro x y h
  linarith [slope a x y ha h,mul_nonneg (show 0 ≤ 1-2*a by linarith) (sub_nonneg.mpr h)]

theorem lock (a : ℝ) (ha : 0 ≤ a) (cap : a ≤ 1/2) (e : ℕ → ℝ)
    (he : ∀ k, |e k| ≤ a) (n : ℕ) : |offset a e n| ≤ π/4 := by
  induction n with
  | zero => simp [offset,angle]; positivity
  | succ k ih =>
    have l := ordered a ha cap (abs_le.mp ih).1
    have u := ordered a ha cap (abs_le.mp ih).2
    have v := abs_le.mp (he k)
    simp only [restore,show 2 * -(π/4) = -(π/2) by ring,
      show 2 * (π/4) = π/2 by ring,sin_neg,sin_pi_div_two] at l u
    change |restore a (offset a e k) + drive false + e k| ≤ π/4
    simp only [drive,Bool.false_eq_true,ite_false,restore]
    exact abs_le.mpr ⟨by linarith,by linarith⟩

def correct (a : ℝ) (b : ℕ → Bool) (e : ℕ → ℝ) (n : ℕ) :=
  if oddCount b n then cos (angle a b e n) < 0 else 0 < cos (angle a b e n)

theorem read (a : ℝ) (ha : 0 ≤ a) (cap : a ≤ 1/2) (b : ℕ → Bool) (e : ℕ → ℝ)
    (he : ∀ k, |e k| ≤ a) (n : ℕ) : correct a b e n := by
  have u := abs_le.mp (lock a ha cap e he n)
  have c := cos_pos_of_mem_Ioo (x := offset a e n)
    ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  have h := (shift a b e n).2 0
  simp only [add_zero] at h
  unfold correct
  rw [h]
  cases oddCount b n <;> simp [c]

/-- Constant bias alone suffices to defeat the guarantee above the threshold. -/
theorem slip (a r : ℝ) (ha : 0 ≤ a) (hr : a < r) (hsmall : r ≤ 1) :
    ∃ n, ¬ correct a (fun _ => false) (fun _ => r) n := by
  let x := offset a (fun _ => r)
  have delta (k : ℕ) : a * sin (2*x k) ≤ a ∧ -a ≤ a * sin (2*x k) := by
    constructor
    · exact mul_le_of_le_one_right ha (sin_le_one _)
    · linarith [mul_le_mul_of_nonneg_left (neg_one_le_sin (2*x k)) ha]
  have law (k : ℕ) : x (k+1) = x k - a * sin (2*x k) + r := by
    simp [x,offset,angle,restore,drive]
  have growth (k : ℕ) : k*(r-a) ≤ x k := by
    induction k with
    | zero => simp [x,offset,angle]
    | succ k ih =>
      rw [Nat.cast_succ,law]
      linarith [(delta k).1]
  obtain ⟨m,hm⟩ := exists_nat_gt ((π/2)/(r-a))
  rw [div_lt_iff₀ (by linarith : 0 < r-a)] at hm
  have reach : ∃ k, π/2 ≤ x k := ⟨m,by linarith [growth m]⟩
  classical
  have upper : x (Nat.find reach) ≤ π + π/2 := by
    cases h : Nat.find reach with
    | zero => simp only [x,offset,angle]; linarith [pi_pos]
    | succ k =>
      have prev := Nat.find_min reach (show k < Nat.find reach by omega)
      rw [law]
      linarith [(delta k).2,pi_gt_three]
  have bad := cos_nonpos_of_pi_div_two_le_of_le (Nat.find_spec reach) upper
  have even (k : ℕ) : oddCount (fun _ => false) k = false := by
    induction k with
    | zero => rfl
    | succ k ih => simp [oddCount,ih]
  refine ⟨Nat.find reach,?_⟩
  simp only [correct,even,Bool.false_eq_true,ite_false,not_lt]
  exact bad

def reliable (a r : ℝ) := ∀ (b : ℕ → Bool) (e : ℕ → ℝ), (∀ k, |e k| ≤ r) →
  ∀ n, correct a b e n

theorem sharp (a r : ℝ) (ha : 0 ≤ a) (cap : a ≤ 1/2) : reliable a r ↔ r ≤ a := by
  constructor
  · intro ok
    by_contra! h
    obtain ⟨n,bad⟩ := slip a (min r 1) ha (lt_min h (by linarith)) (min_le_right _ _)
    exact bad (ok _ _ (fun k => by
      rw [abs_of_nonneg (le_min (by linarith : 0 ≤ r) (by norm_num))]
      exact min_le_left _ _) n)
  · intro hr b e he n
    exact read a ha cap b e (fun k => (he k).trans hr) n

def arc (a : ℝ) (b : Bool) (e t x : ℝ) := restore (t*a) x + t*(drive b + e)

theorem radius (a : ℝ) (b : Bool) (e t x : ℝ) :
    ‖Complex.exp (↑(arc a b e t x) * Complex.I)‖ = 1 := by simp [Complex.norm_exp]

theorem endpoints (a : ℝ) (b : Bool) (e x : ℝ) :
    Continuous (fun t => arc a b e t x) ∧ arc a b e 0 x = x ∧
    arc a b e 1 x = restore a x + drive b + e := by
  unfold arc restore
  exact ⟨by fun_prop,by ring,by ring⟩

theorem separate (a : ℝ) (ha : 0 ≤ a) (cap : a < 1/2) (b : Bool)
    (e t x y : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (lo : x < y) (hi : y < x + 2*π) :
    arc a b e t x < arc a b e t y ∧ arc a b e t y < arc a b e t x + 2*π := by
  have pos := mul_nonneg ht.1 ha
  have h : 0 < 1-2*(t*a) := by nlinarith [ht.2]
  have inc : StrictMono (restore (t*a)) := by
    intro u v huv
    linarith [slope _ _ _ pos huv.le,mul_pos h (sub_pos.mpr huv)]
  have shift : restore (t*a) (x+2*π) = restore (t*a) x + 2*π := by
    unfold restore
    rw [show 2*(x+2*π) = 2*x + 2*π + 2*π by ring,sin_add_two_pi,sin_add_two_pi]
    ring
  unfold arc
  constructor
  · exact add_lt_add_left (inc lo) _
  · linarith [inc hi]

/-- One fundamental sector of length P, protected subinterval [0,w].
Translate copies by P to obtain the full lift. -/
def sector (P L w r : ℝ) (F : ℝ → ℝ) : Prop :=
  0 ≤ w ∧ w ≤ P ∧ F P = F 0 + P ∧
  (∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ P →
    y-x ≤ L*(F y-F x) ∧ F y-F x ≤ L*(y-x)) ∧
  (∀ x e : ℝ, 0 ≤ x → x ≤ w → |e| ≤ r → 0 ≤ F x + e ∧ F x + e ≤ w)

theorem cost {P L w r : ℝ} {F : ℝ → ℝ} (h : sector P L w r F)
    (hl : 1 ≤ L) (hr : 0 ≤ r) : 2*(L+1)*r ≤ P*(L-1) := by
  obtain ⟨hw,hp,seam,dist,guard⟩ := h
  have a := (guard 0 (-r) le_rfl hw (by simp [abs_of_nonneg hr])).1
  have b := (guard w r hw le_rfl (by simp [abs_of_nonneg hr])).2
  have c := (dist 0 w le_rfl hw hp).1
  have d := (dist w P hw hp le_rfl).2
  have m := mul_le_mul_of_nonneg_left (show F w - F 0 ≤ w - 2*r by linarith)
    (show 0 ≤ L by linarith)
  linarith

def ramp (L w r x : ℝ) := r + min x w / L + L * (x - min x w)

theorem optimal (P L : ℝ) (hp : 0 < P) (hl : 1 ≤ L) :
    let w := P*L/(L+1)
    let r := P*(L-1)/(2*(L+1))
    sector P L w r (ramp L w r) := by
  intro w r
  have l : 0 < L := by linarith
  have hw : 0 ≤ w := by unfold w; positivity
  have hP : w ≤ P := by
    unfold w
    rw [div_le_iff₀ (by positivity : 0 < L+1)]
    linarith
  have rr : 2*r + w/L = w := by unfold w r; field_simp; ring
  refine ⟨hw,hP,?_,?_,?_⟩
  · unfold ramp
    rw [min_eq_right hP,min_eq_left hw]
    unfold w
    field_simp
    ring
  · intro x y hx hxy hy
    have u : 0 ≤ min y w - min x w := sub_nonneg.mpr (min_le_min_right w hxy)
    have v : 0 ≤ (y-min y w) - (x-min x w) := by
      simp only [min_def]; split_ifs <;> linarith
    have sq : 0 ≤ L^2-1 := by nlinarith
    have eq : ramp L w r y - ramp L w r x =
        (min y w - min x w)/L + L*((y-min y w)-(x-min x w)) := by unfold ramp; ring
    rw [eq]
    constructor
    · rw [mul_add,mul_div_cancel₀ _ l.ne']
      linarith [mul_nonneg sq v]
    · have k : (min y w - min x w)/L ≤ L*(min y w - min x w) := by
        rw [div_le_iff₀ l]
        linarith [mul_nonneg sq u]
      linarith
  · intro x e hx hxw he
    have u := abs_le.mp he
    unfold ramp
    rw [min_eq_left hxw,sub_self,mul_zero]
    constructor
    · linarith [div_nonneg hx l.le]
    · linarith [div_le_div_of_nonneg_right hxw l.le]

/-- Arbitrary widths and gaps. Only endpoint conditions are needed.
The final left endpoint is the first one lifted by one full turn. -/
theorem packing (N : ℕ) (L r : ℝ) (hl : 1 ≤ L) (a b : ℕ → ℝ) (F : ℝ → ℝ)
    (wrap : a N = a 0 + 2*π)
    (left : ∀ i ≤ N, a i + r ≤ F (a i))
    (right : ∀ i < N, F (b i) + r ≤ b i)
    (core : ∀ i < N, b i - a i ≤ L*(F (b i) - F (a i)))
    (gap : ∀ i < N, F (a (i+1)) - F (b i) ≤ L*(a (i+1)-b i)) :
    N*(L+1)*r ≤ π*(L-1) := by
  have each (i : ℕ) (hi : i < N) :
      2*(L+1)*r ≤ (a (i+1)-a i)*(L-1) := by
    have u := left i hi.le
    have v := left (i+1) hi
    have w := right i hi
    have z := mul_le_mul_of_nonneg_left
      (show F (b i)-F (a i) ≤ b i - a i - 2*r by linarith) (show 0 ≤ L by linarith)
    linarith [gap i hi, core i hi]
  have total := Finset.sum_le_sum (s := Finset.range N)
    (fun i hi => each i (Finset.mem_range.mp hi))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.sum_mul,
    Finset.sum_range_sub,wrap] at total
  linarith

theorem equallySpaced (N : ℕ) (hn : 0 < N) (L : ℝ) (hl : 1 ≤ L) :
    ∃ w F, sector (2*π/N) L w (π*(L-1)/(N*(L+1))) F := by
  have h := optimal (2*π/N) L (by positivity) hl
  have eq : (2*π/N)*(L-1)/(2*(L+1)) = π*(L-1)/(N*(L+1)) := by
    have a : 0 < L+1 := by linarith
    field_simp
  dsimp only at h
  rw [eq] at h
  exact ⟨_,_,h⟩

end
end DeepThought.AngularMemory
