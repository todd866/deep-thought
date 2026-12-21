import SlipLift
namespace DeepThought.SlipGate
open Finset SlipSwitch SlipLift
noncomputable section
variable {n : ℕ} [NeZero n] {a b : ℝ}

def norm2 (x : X n) := ∑ i, ((x.1 i)^2+(x.2 i)^2)
def center (u : State n) := lift 1 u
def allowed (n : ℕ) [NeZero n] (a b : ℝ) := region n a b (base n a b) (1/4)
def CanAt (a b B : ℝ) (u : State n) := ∃ x,
  JoinedIn (region n a b B (1/4)) (center (start n)) x ∧ norm2 (x-center u) ≤ 1/4

private theorem nearest (x : ℝ) (k : ℤ) : miss x ≤ (x-shift k)^2 := by
  have g := pow_le_pow_left₀ (abs_nonneg _) (round_le (1/3-x) k) 2
  rw [sq_abs,sq_abs] at g
  unfold miss shift
  linarith

def Can (a b : ℝ) (u : State n) := CanAt a b (base n a b) u

omit [NeZero n] in
theorem ball (u : State n) (x : X n) : error x ≤ norm2 (x-center u) := by
  unfold error norm2
  apply sum_le_sum
  intro i _
  simpa [center,lift] using add_le_add (nearest (x.1 i) (u.1 i)) (nearest (x.2 i) (u.2 i))

theorem bridgeAt {B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u : State n) {x y : X n}
    (hx : drag a b x ≤ B) (hy : drag a b y ≤ B)
    (ex : norm2 (x-center u) ≤ 1/4) (ey : norm2 (y-center u) ≤ 1/4) :
    JoinedIn (region n a b B (1/4)) x y := by
  refine ⟨Path.segment _ _, ?_⟩
  intro w
  rw [Path.segment_apply, AffineMap.lineMap_apply_module]
  let p := 1-w.val
  let q := w.val
  have hp : 0 ≤ p := sub_nonneg.mpr w.property.2
  have hq : 0 ≤ q := w.property.1
  have e : p+q=1 := sub_add_cancel _ _
  refine ⟨convex p q _ _ hp hq e ha hb hx hy, (ball u _).trans ?_⟩
  have eq : p • x + q • y - center u = p • (x-center u) + q • (y-center u) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,e,one_smul]
  change norm2 (p • x + q • y - center u) ≤ _
  rw [eq]
  have f (z : X n) : drag 1 0 z = norm2 z := by simp [drag,norm2]
  rw [← f] at ex ey ⊢
  exact convex p q _ _ hp hq e (by norm_num) le_rfl ex ey

theorem bridge (ha : 0 ≤ a) (hb : 0 ≤ b) (u : State n) {x y : X n}
    (hx : drag a b x ≤ base n a b) (hy : drag a b y ≤ base n a b)
    (ex : norm2 (x-center u) ≤ 1/4) (ey : norm2 (y-center u) ≤ 1/4) :
    JoinedIn (allowed n a b) x y :=
  bridgeAt ha hb u hx hy ex ey

def mid (x y : X n) := (1/2:ℝ) • (x+y)

theorem midpoint (x y : X n) (a b : ℝ) :
    4*drag a b (mid x y) = 2*drag a b x + 2*drag a b y - drag a b (x-y) := by
  unfold drag
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp [mid]
  ring

omit [NeZero n] in
private theorem radius (x y : X n) (h : norm2 (x-y) = 1) :
    norm2 (mid x y - x) = 1/4 ∧ norm2 (mid x y - y) = 1/4 := by
  have g : norm2 (mid x y - x) = norm2 (x-y)/4 ∧
      norm2 (mid x y - y) = norm2 (x-y)/4 := by
    constructor <;> unfold norm2 <;> rw [sum_div] <;> apply sum_congr rfl <;>
      intro i _ <;> simp [mid] <;> ring
  rwa [h] at g

theorem axis (x : X n) (z : (∀ i, x.1 i = 0) ∨ (∀ i, x.2 i = 0)) :
    drag a b x = (a+5*b)*norm2 x := by
  unfold drag norm2
  rcases z with e|e
  · rw [mul_sum]
    apply sum_congr rfl
    intro i _
    simp [e]; ring
  · simp only [e,zero_pow,OfNat.ofNat_ne_zero, not_false_eq_true,ne_eq,
      mul_zero,add_zero,zero_add,mul_pow,sum_add_distrib,← mul_sum]
    have p := Equiv.sum_comp (s (n:=n)) (fun i => (x.1 i)^2)
    simp only [← mul_assoc]
    rw [p]
    ring

theorem crossAt {B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {u v : State n} (p : CanAt a b B u)
    (z : u.1 = v.1 ∨ u.2 = v.2)
    (one : norm2 (center u - center v) = 1)
    (budget : 2*(drag a b (center u) + drag a b (center v) - 2*B) ≤ a+5*b) :
    CanAt a b B v := by
  obtain ⟨x,hx,ex⟩ := p
  obtain ⟨e,f⟩ := radius _ _ one
  have d : drag a b (center u - center v) = a+5*b := by
    rw [axis _ ?_,one,mul_one]
    rcases z with l|l
    · left; intro i; simp [center,lift,l]
    · right; intro i; simp [center,lift,l]
  have h : drag a b (mid (center u) (center v)) ≤ B := by
    linarith [midpoint (center u) (center v) a b]
  exact ⟨_,hx.trans (bridgeAt ha hb u hx.mem.2.1 h ex e.le),f.le⟩

theorem cross (ha : 0 ≤ a) (hb : 0 ≤ b) {u v : State n} (p : Can a b u)
    (z : u.1 = v.1 ∨ u.2 = v.2)
    (one : norm2 (center u - center v) = 1)
    (budget : 2*(drag a b (center u) + drag a b (center v) - 2*base n a b) ≤ a+5*b) :
    Can a b v :=
  crossAt ha hb p z one budget

theorem frontDrag (hn : 2 ≤ n) (hb : a < 3*b) (k m : ℕ)
    (hk : k ≤ n) (hm : m ≤ k) (ok : m < k ∨ m = 0 ∨ k = n) :
    drag a b (center (front n k m)) = base n a b + (b-a/3)*((k:ℝ)-m) := by
  let J := 4*b/(b-a/3)
  have pos : 0 < b-a/3 := by linarith
  have mul : (b-a/3)*J = 4*b := by unfold J; rw [mul_comm, div_mul_cancel₀ _ pos.ne']
  have h := whole a b J mul (front n k m)
  rw [front_cost hn J k m hk hm ok] at h
  unfold center
  rw [scale,one_pow,one_mul]
  unfold excess base
  linarith

omit [NeZero n] in
theorem unitX (k m : ℕ) (hk : k < n) :
    norm2 (center (front n k m) - center (front n (k+1) m)) = 1 := by
  let i : Fin n := ⟨k,hk⟩
  rw [show (1:ℝ) = ∑ j : Fin n, if j=i then (1:ℝ) else 0 by simp]
  apply sum_congr rfl
  intro j _
  simp [center,lift,front,shift,i,Fin.ext_iff]
  split_ifs <;> first | omega | norm_num

omit [NeZero n] in
theorem unitY (k m : ℕ) (hm : m < n) :
    norm2 (center (front n k m) - center (front n k (m+1))) = 1 := by
  let i : Fin n := ⟨m,hm⟩
  rw [show (1:ℝ) = ∑ j : Fin n, if j=i then (1:ℝ) else 0 by simp]
  apply sum_congr rfl
  intro j _
  simp [center,lift,front,shift,i,Fin.ext_iff]
  split_ifs <;> first | omega | norm_num

private theorem depart {B : ℝ} (hn : 2 ≤ n) (ha : 0 ≤ a) (h : base n a b + (b-3*a)/4 ≤ B) (hb : a < 3*b)
    (k m : ℕ) (hk : k < n) (hm : m ≤ k) (ok : m < k ∨ m = 0)
    (gap : k ≤ m+1) (p : CanAt a b B (front n k m)) : CanAt a b B (front n (k+1) m) := by
  refine crossAt (by linarith) (by linarith) p (Or.inr rfl) (unitX k m hk) ?_
  rw [frontDrag hn hb k m (by omega) hm (by omega),
    frontDrag hn hb (k+1) m hk (by omega) (by omega)]
  push_cast
  have g : (k:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast gap
  linarith [mul_nonneg (by linarith : 0 ≤ b-a/3) (sub_nonneg.mpr g)]

private theorem arrive {B : ℝ} (hn : 2 ≤ n) (ha : 0 ≤ a) (h : base n a b + (b-3*a)/4 ≤ B) (hb : a < 3*b)
    (k m : ℕ) (hk : k ≤ n) (hm : m < k) (ok : m+1 < k ∨ k=n)
    (gap : k ≤ m+2) (p : CanAt a b B (front n k m)) : CanAt a b B (front n k (m+1)) := by
  refine crossAt (by linarith) (by linarith) p (Or.inl rfl) (unitY k m (by omega)) ?_
  rw [frontDrag hn hb k m hk hm.le (by omega),
    frontDrag hn hb k (m+1) hk (by omega) (by omega)]
  push_cast
  have g : (k:ℝ) ≤ (m:ℝ)+2 := by exact_mod_cast gap
  linarith [mul_nonneg (by linarith : 0 ≤ b-a/3) (sub_nonneg.mpr g)]

theorem shortcutAt {B : ℝ} (hn : 2 ≤ n) (ha : 0 ≤ a) (h : base n a b + (b-3*a)/4 ≤ B) (hb : a < 3*b) (cap : base n a b ≤ B) :
    JoinedIn (region n a b B (1/4)) (center (start n)) (center (finish n)) := by
  have bp : 0 ≤ b := by linarith
  have ep := endpoints a b n
  have zero (u : State n) : norm2 (center u - center u) ≤ 1/4 := by
    rw [sub_self]; norm_num [norm2]
  have walk (k : ℕ) (hk : k ≤ n) : CanAt a b B (front n k (k-1)) := by
    induction k with
    | zero =>
      rw [show front n 0 (0-1) = start n by simp [front,start]]
      exact ⟨_,JoinedIn.refl ⟨(ep.1.le.trans cap),(ball _ _).trans (zero _)⟩,zero _⟩
    | succ k ih =>
      have p := depart hn ha h hb k (k-1) hk (by omega) (by omega) (by omega) (ih (by omega))
      cases k with
      | zero => exact p
      | succ k => exact arrive hn ha h hb (k+2) k hk (by omega) (by omega) (by omega) p
  have last := arrive hn ha h hb n (n-1) le_rfl (by omega) (by omega) (by omega) (walk n le_rfl)
  have endpt : front n n n = finish n := by ext i <;> simp [front,finish]
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n),endpt] at last
  obtain ⟨x,g,f⟩ := last
  exact g.trans (bridgeAt ha bp (finish n) g.mem.2.1 (ep.2.le.trans cap) f (zero _))

theorem shortcut (hn : 2 ≤ n) (h : b ≤ 3*a) (hb : a < 3*b) :
    JoinedIn (allowed n a b) (center (start n)) (center (finish n)) :=
  shortcutAt hn (by linarith) (by linarith) hb le_rfl

theorem exact_error (hn : 2 ≤ n) (h : b ≤ 3*a) (hb : a < 3*b) (R : ℝ) :
    JoinedIn (region n a b (base n a b) R) (center (start n)) (center (finish n))
    ↔ 1/4 ≤ R := by
  refine ⟨fun p => necessary p, ?_⟩
  intro budget
  obtain ⟨γ,hγ⟩ := shortcut hn h hb
  exact ⟨γ,fun t => ⟨(hγ t).1,(hγ t).2.trans budget⟩⟩
end
end DeepThought.SlipGate
