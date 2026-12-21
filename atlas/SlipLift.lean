import SlipSwitch
namespace DeepThought.SlipLift
open Finset SlipSwitch
noncomputable section
abbrev X (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)
variable {n : ℕ} [NeZero n] {a b B R : ℝ}
def shift (x : ℤ) : ℝ := 1/3 - x
def lift (p : ℝ) (u : State n) : X n :=
  (fun i => p*shift (u.1 i), fun i => p*shift (u.2 i))
def drag (a b : ℝ) (x : X n) :=
  ∑ i, (a*(x.1 i)^2 + b*(x.1 i + 2*x.2 i)^2 +
    (a*(x.2 i)^2 + b*(x.2 i + 2*x.1 (s i))^2))
def miss (x : ℝ) := ((1/3-x) - round (1/3-x))^2
def error (x : X n) := ∑ i, (miss (x.1 i) + miss (x.2 i))
def region (n : ℕ) [NeZero n] (a b B R : ℝ) : Set (X n) :=
  {x | drag a b x ≤ B ∧ error x ≤ R}

theorem scale (p a b : ℝ) (u : State n) :
    drag a b (lift p u) = p^2*(excess a b u + n*(5*a/9+b)) := by
  unfold drag excess
  rw [sub_add_cancel, mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [lift,shift,raw]
  ring

private theorem square (p q x y : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (e : p+q=1) :
    (p*x+q*y)^2 ≤ p*x^2+q*y^2 := by
  rw [show p=1-q by linarith]
  have h := mul_nonneg (mul_nonneg hp hq) (sq_nonneg (x-y))
  rw [show p=1-q by linarith] at h
  linarith

private theorem link (p q x y u v : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (e : p+q=1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a*(p*x+q*y)^2 + b*((p*x+q*y)+2*(p*u+q*v))^2 ≤
    p*(a*x^2+b*(x+2*u)^2)+q*(a*y^2+b*(y+2*v)^2) := by
  rw [show p*x+q*y+2*(p*u+q*v)=p*(x+2*u)+q*(y+2*v) by ring]
  linarith [mul_le_mul_of_nonneg_left (square p q x y hp hq e) ha,
    mul_le_mul_of_nonneg_left (square p q (x+2*u) (y+2*v) hp hq e) hb]

theorem mix_drag (p q : ℝ) (x y : X n) (hp : 0 ≤ p) (hq : 0 ≤ q) (e : p+q=1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    drag a b (p • x + q • y) ≤ p*drag a b x + q*drag a b y := by
  unfold drag
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply,smul_eq_mul]
  linarith [link p q (x.1 i) (y.1 i) (x.2 i) (y.2 i) hp hq e ha hb,
    link p q (x.2 i) (y.2 i) (x.1 (s i)) (y.1 (s i)) hp hq e ha hb]

theorem convex (p q : ℝ) (x y : X n) (hp : 0 ≤ p) (hq : 0 ≤ q) (e : p+q=1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : drag a b x ≤ B) (hy : drag a b y ≤ B) :
    drag a b (p • x + q • y) ≤ B := by
  refine le_trans (b:=p*drag a b x + q*drag a b y) ?_ ?_
  · exact mix_drag p q x y hp hq e ha hb
  · nlinarith [mul_le_mul_of_nonneg_left hx hp, mul_le_mul_of_nonneg_left hy hq,
      congrArg (fun t => t*B) e]

private theorem half (x : ℝ) : miss x ≤ 1/4 := by
  unfold miss
  have t := abs_sub_round (1/3-x)
  nlinarith [sq_abs (1/3-x-(round (1/3-x):ℝ)), abs_nonneg (1/3-x-(round (1/3-x):ℝ))]

private theorem same (p q r t : ℝ) (k : ℤ) (hp : 0 ≤ p) (hq : 0 ≤ q) (e : p+q=1) :
    miss (p*(r*shift k)+q*(t*shift k)) ≤
    p*((1-r)^2*(shift k)^2) + q*((1-t)^2*(shift k)^2) := by
  let z := 1/3-(p*(r*shift k)+q*(t*shift k))
  have g : miss (p*(r*shift k)+q*(t*shift k)) ≤ (z-k)^2 := by
    unfold miss
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (round_le z k) 2
  have f : z-k = p*((1-r)*shift k)+q*((1-t)*shift k) := by
    unfold z shift
    linear_combination (k-1/3:ℝ)*e
  rw [f] at g
  exact g.trans (by simpa only [mul_pow] using square p q ((1-r)*shift k) ((1-t)*shift k) hp hq e)

def slack (r : ℝ) (u : State n) :=
  ∑ i, ((1-r)^2*(shift (u.1 i))^2 + (1-r)^2*(shift (u.2 i))^2)

theorem reserve (ha : 0 < a) (hb : 0 ≤ b) (u : State n) (r : ℝ) :
    slack r u ≤ (1-r)^2 * drag a b (lift 1 u) / a := by
  rw [le_div_iff₀ ha]
  unfold slack drag
  rw [sum_mul,mul_sum]
  apply sum_le_sum
  intro i _
  simp only [lift,one_mul]
  have h := mul_nonneg (sq_nonneg (1-r)) hb
  linarith [mul_nonneg h (sq_nonneg (shift (u.1 i)+2*shift (u.2 i))),
    mul_nonneg h (sq_nonneg (shift (u.2 i)+2*shift (u.1 (s i))))]

private theorem site (p q r t : ℝ) (k l : ℤ) (hp : 0 ≤ p) (hq : 0 ≤ q) (e : p+q=1) :
    miss (p*(r*shift k)+q*(t*shift l)) ≤
    p*((1-r)^2*(shift k)^2) + q*((1-t)^2*(shift l)^2) + (if k=l then 0 else 1/4) := by
  split
  · subst l; rw [add_zero]; exact same p q r t k hp hq e
  · exact (half _).trans (le_add_of_nonneg_left (by positivity))

theorem segment {u v : State n} (mv : Move u v) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {r t : ℝ} (hu : drag a b (lift r u) ≤ B) (hv : drag a b (lift t v) ≤ B)
    (su : slack r u ≤ R) (sv : slack t v ≤ R) :
    JoinedIn (region n a b B (1/4+R)) (lift r u) (lift t v) := by
  refine ⟨Path.segment _ _, ?_⟩
  intro w
  rw [Path.segment_apply, AffineMap.lineMap_apply_module]
  let p := 1-w.val
  let q := w.val
  have hp : 0 ≤ p := sub_nonneg.mpr w.property.2
  have hq : 0 ≤ q := w.property.1
  have e : p+q=1 := sub_add_cancel _ _
  refine ⟨convex p q _ _ hp hq e ha hb hu hv, ?_⟩
  obtain ⟨j,hj⟩ : ∃ j : Fin n, ∀ i : Fin n,
      (if u.1 i = v.1 i then (0:ℝ) else 1/4) +
      (if u.2 i = v.2 i then (0:ℝ) else 1/4) ≤ (if i=j then 1/4 else 0) := by
    rcases mv with ⟨l,j,g⟩|⟨l,j,g⟩
    · refine ⟨j,fun i => ?_⟩
      by_cases d : i=j
      · rw [l]; split_ifs <;> first | norm_num; done | contradiction
      · simp [d,l,g i d]
    · refine ⟨j,fun i => ?_⟩
      by_cases d : i=j
      · rw [l]; split_ifs <;> first | norm_num; done | contradiction
      · simp [d,l,g i d]
  refine le_trans (b:=p*slack r u + q*slack t v +
    ∑ i : Fin n, if i=j then (1:ℝ)/4 else 0) ?_ ?_
  · unfold slack error
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    change miss (p*(r*shift (u.1 i))+q*(t*shift (v.1 i))) +
      miss (p*(r*shift (u.2 i))+q*(t*shift (v.2 i))) ≤ _
    linarith [site p q r t (u.1 i) (v.1 i) hp hq e,
      site p q r t (u.2 i) (v.2 i) hp hq e,hj i]
  · simp only [sum_ite_eq',mem_univ,ite_true]
    nlinarith [mul_le_mul_of_nonneg_left su hp, mul_le_mul_of_nonneg_left sv hq,
      congrArg (fun z => z*R) e]

theorem necessary (p : JoinedIn (region n a b B R)
    (lift 1 (start n)) (lift 1 (finish n))) : 1/4 ≤ R := by
  obtain ⟨γ,hγ⟩ := p
  let f := fun t => (γ t).1 0
  have c : Continuous f := (continuous_apply 0).comp γ.continuous.fst
  obtain ⟨t,ht⟩ := intermediate_value_univ 0 1 c
    (show (-1/6:ℝ) ∈ Set.Icc (f 0) (f 1) by norm_num [f,lift,start,finish,shift])
  have d : miss ((γ t).1 0) = 1/4 := by
    change miss (f t) = _
    rw [ht]
    norm_num [miss,round_eq]
  have h := single_le_sum (f:=fun i => miss ((γ t).1 i) + miss ((γ t).2 i))
    (fun i _ => by unfold miss; positivity) (mem_univ (0:Fin n))
  have z : 0 ≤ miss ((γ t).2 0) := sq_nonneg _
  exact d.ge.trans ((le_add_of_nonneg_right z).trans (h.trans (hγ t).2))

def base (n : ℕ) (a b : ℝ) := n*(5*a/9+b)
def toll (a b : ℝ) := 2*(b-a/3)
def margin (n : ℕ) (a b : ℝ) := toll a b ^2 / (a*(base n a b + toll a b))

theorem endpoints (a b : ℝ) (n : ℕ) [NeZero n] :
    drag a b (lift 1 (start n)) = base n a b ∧
    drag a b (lift 1 (finish n)) = base n a b := by
  constructor <;> simp [drag,lift,start,finish,shift,base] <;> ring

private theorem shrink (ha : 0 < a) (hb : a < 3*b) {u : State n}
    (hu : excess a b u ≤ toll a b) :
    let r := base n a b / (base n a b + toll a b)
    drag a b (lift r u) ≤ base n a b ∧ slack r u ≤ margin n a b := by
  let M := base n a b
  let D := toll a b
  have bp : 0 < b := by linarith
  have dp : 0 < D := by unfold D toll; linarith
  have mp : 0 ≤ M := by unfold M base; positivity
  have plus : 0 < M+D := by positivity
  change drag a b (lift (M/(M+D)) u) ≤ M ∧ slack (M/(M+D)) u ≤ D^2/(a*(M+D))
  have g : excess a b u + M ≤ M+D := by change excess a b u ≤ D at hu; linarith
  constructor
  · rw [scale]
    refine le_trans (mul_le_mul_of_nonneg_left g (sq_nonneg (M/(M+D)))) ?_
    rw [div_pow, sq (M+D), ← div_div, div_mul_cancel₀ _ plus.ne', div_le_iff₀ plus]
    nlinarith
  · refine (reserve ha bp.le u _).trans ?_
    rw [scale, one_pow,one_mul]
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left g
      (sq_nonneg (1-M/(M+D)))) ha.le) ?_
    apply le_of_eq
    field_simp
    ring

private theorem chain (ha : 0 < a) (hb : a < 3*b) {u v : State n}
    (hu : excess a b u ≤ toll a b)
    (p : Relation.ReflTransGen (fun x y : State n =>
      Move x y ∧ excess a b x ≤ toll a b ∧ excess a b y ≤ toll a b) u v) :
    let r := base n a b / (base n a b + toll a b)
    JoinedIn (region n a b (base n a b) (1/4+margin n a b)) (lift r u) (lift r v) := by
  induction p with
  | refl =>
    have g := shrink ha hb hu
    exact segment (Or.inl ⟨rfl,0,fun _ _ => rfl⟩) ha.le (by linarith) g.1 g.1 g.2 g.2
  | tail _ t ih =>
    have g := shrink ha hb t.2.1
    have f := shrink ha hb t.2.2
    exact ih.trans (segment t.1 ha.le (by linarith) g.1 f.1 g.2 f.2)

theorem bypass (hn : 2 ≤ n) (ha : 0 < a) (hb : a < 3*b) :
    JoinedIn (region n a b (base n a b) (1/4+margin n a b))
      (lift 1 (start n)) (lift 1 (finish n)) := by
  have ep := endpoints a b n
  have bp : 0 < b := by linarith
  have dp : 0 < toll a b := by unfold toll; linarith
  have mp : 0 ≤ base n a b := by unfold base; positivity
  have safe (u : State n) (h : drag a b (lift 1 u) = base n a b) :
      excess a b u ≤ toll a b := by
    rw [scale,one_pow,one_mul] at h
    unfold base at h
    linarith
  have edge (u : State n) (h : drag a b (lift 1 u) = base n a b) :
      JoinedIn (region n a b (base n a b) (1/4+margin n a b))
        (lift 1 u) (lift (base n a b/(base n a b+toll a b)) u) := by
    have g := shrink ha hb (safe u h)
    refine segment (Or.inl ⟨rfl,0,fun _ _ => rfl⟩) ha.le bp.le h.le g.1 ?_ g.2
    simp only [slack,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      zero_mul,add_zero,sum_const_zero]
    unfold margin
    positivity
  have p := (barrier hn ha.le hb (toll a b)).mpr le_rfl
  exact (edge _ ep.1).trans ((chain ha hb (safe _ ep.1) p).trans (edge _ ep.2).symm)

theorem asymptotic (ha : 0 < a) (hb : a < 3*b) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ m : ℕ, ∀ [NeZero m], N ≤ m →
      JoinedIn (region m a b (base m a b) (1/4+ε))
        (lift 1 (start m)) (lift 1 (finish m)) := by
  have bp : 0 < b := by linarith
  have dp : 0 < toll a b := by unfold toll; linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (toll a b ^2 / (ε*a*(5*a/9+b)))
  refine ⟨max k 2, ?_⟩
  intro m inst hm
  have high : toll a b ^2 / (ε*a*(5*a/9+b)) < (m:ℝ) :=
    hk.trans_le (by exact_mod_cast (show k ≤ m by omega))
  have g := (div_lt_iff₀ (by positivity : 0 < ε*a*(5*a/9+b))).mp high
  have small : margin m a b ≤ ε := by
    unfold margin base
    rw [div_le_iff₀ (by positivity)]
    linarith [show 0 < ε*a*toll a b by positivity]
  obtain ⟨γ,t⟩ := bypass (n:=m) (by omega) ha hb
  exact ⟨γ, fun i => ⟨(t i).1, (t i).2.trans (by linarith)⟩⟩
end
end DeepThought.SlipLift
