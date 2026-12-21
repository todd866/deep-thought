import SlipGate
namespace DeepThought.SlipThreshold
open Finset SlipSwitch SlipLift SlipGate
noncomputable section
variable {n : ℕ} [NeZero n] {a b : ℝ}
def wind (z : ℝ) := 1/3-z
def oddW (x : X n) := fun i => wind (x.2 i)
def evenW (x : X n) := fun i => wind (x.1 i)
def Tie (x : X n) (i : Fin n) :=
  (oddW x i = 1/2 ∨ oddW x i = -1/2) ∧
  (∀ j, j ≠ i → oddW x j = 0) ∧ (∀ j, ∃ k : ℤ, evenW x j = k)

private theorem exact_wind {z : ℝ} (h : miss z = 0) : ∃ k : ℤ, wind z = k := by
  refine ⟨round (1/3-z), ?_⟩
  unfold wind
  unfold miss at h
  nlinarith

omit [NeZero n] in
theorem saturated {x : X n} (cap : error x ≤ 1/4) (hit : ‖oddW x‖ = 1/2) :
    ∃ i, Tie x i := by
  have mx (j : Fin n) : |oddW x j| ≤ 1/2 := (norm_le_pi_norm (oddW x) j).trans hit.le
  have ex : ∃ i, 1/2 ≤ |oddW x i| := by
    by_contra! h
    have l := (pi_norm_lt_iff (x:=oddW x) (by norm_num : (0:ℝ)<1/2)).mpr h
    linarith
  obtain ⟨i,hi⟩ := ex
  have tie : oddW x i = 1/2 ∨ oddW x i = -1/2 := by
    rcases le_total 0 (oddW x i) with k|k
    · left; have e := (mx i).antisymm hi; rwa [abs_of_nonneg k] at e
    · right; have e := (mx i).antisymm hi; rw [abs_of_nonpos k] at e; linarith
  have m : miss (x.2 i) = 1/4 := by
    change (oddW x i - round (oddW x i))^2 = _
    rcases tie with t|t <;> rw [t] <;> norm_num [round_eq]
  have bound (j : Fin n) : miss (x.1 j) + miss (x.2 j) - (if j=i then 1/4 else 0) ≥ 0 := by
    split
    · subst j; rw [m]; linarith [show 0 ≤ miss (x.1 i) from sq_nonneg _]
    · unfold miss; simp only [sub_zero]; positivity
  have zero : (∑ j, (miss (x.1 j) + miss (x.2 j) - (if j=i then 1/4 else 0))) = 0 := by
    refine le_antisymm ?_ (sum_nonneg fun j _ => bound j)
    rw [sum_sub_distrib,sum_ite_eq',ite_eq_left (mem_univ i)]
    exact sub_nonpos.mpr cap
  have z := (sum_eq_zero_iff_of_nonneg (fun j _ => bound j)).mp zero
  refine ⟨i,tie,?_,?_⟩
  · intro j h
    have w := z j (mem_univ j)
    rw [ite_eq_right h] at w
    obtain ⟨k,e⟩ := exact_wind (z:=x.2 j) (by
      linarith [show 0 ≤ miss (x.1 j) from sq_nonneg _,show 0 ≤ miss (x.2 j) from sq_nonneg _])
    change oddW x j = (k:ℝ) at e
    have l := mx j
    rw [e] at l ⊢
    have d : |k| < 1 := by exact_mod_cast (show |(k:ℝ)| < 1 by linarith)
    rw [show k=0 by rw [abs_lt] at d; omega]; simp
  · intro j
    apply exact_wind
    have w := z j (mem_univ j)
    split at w
    · rename_i e; subst j; linarith
    · linarith [show 0 ≤ miss (x.1 j) from sq_nonneg _,show 0 ≤ miss (x.2 j) from sq_nonneg _]

theorem unavoidable {B : ℝ} (p : JoinedIn (region n a b B (1/4))
    (center (start n)) (center (finish n))) :
    ∃ x : X n, drag a b x ≤ B ∧ ∃ i, Tie x i := by
  obtain ⟨γ,hγ⟩ := p
  let f := fun t => ‖oddW (γ t)‖
  have c : Continuous f := by unfold f oddW wind; fun_prop
  have l : f 0 = 0 := by
    have e : oddW (center (start n)) = 0 := by ext; simp [oddW,wind,center,lift,start,shift]
    simp [f,e]
  have r : 1 ≤ f 1 := by
    apply le_trans _ (norm_le_pi_norm (oddW (γ 1)) 0)
    norm_num [oddW,wind,center,lift,finish,shift]
  obtain ⟨t,ht⟩ := intermediate_value_univ 0 1 c
    (show (1/2:ℝ) ∈ Set.Icc (f 0) (f 1) from ⟨by linarith,by linarith⟩)
  exact ⟨γ t,(hγ t).1,saturated (hγ t).2 ht⟩

def site (a b u : ℝ) := (a+5*b)*u*(u-1)+(b-a/3)*(1-u)
def link (a b u v w : ℝ) := (a+5*b)*v*(v-1)-(b-a/3)*v + 4*b*v*(u+w)
def adjust (b u : ℝ) := 4*b*(u^2-u)

theorem expansion (x : X n) (a b : ℝ) :
    drag a b x = base n a b + ∑ i, site a b (evenW x i) +
      ∑ i, link a b (evenW x i) (oddW x i) (evenW x (s i)) := by
  have row (i : Fin n) :
      a*(x.1 i)^2 + b*(x.1 i + 2*x.2 i)^2 +
      (a*(x.2 i)^2 + b*(x.2 i + 2*x.1 (s i))^2) =
      5*a/9+b + site a b (evenW x i) + link a b (evenW x i) (oddW x i) (evenW x (s i)) +
      (adjust b (evenW x (s i))-adjust b (evenW x i)) := by
    unfold site link evenW oddW wind adjust
    ring
  unfold drag base
  simp_rw [row]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_sub_distrib,
    Equiv.sum_comp (s (n:=n)) (fun i => adjust b (evenW x i))]
  simp [mul_add]

private theorem support (ha : 0 ≤ a) (hb : a < 3*b) {u : ℝ} (hu : ∃ k : ℤ, u=k) :
    0 ≤ site a b u ∧ b-a/3 ≤ site a b u + 2*b*u ∧ -2*b ≤ site a b u - 2*b*u := by
  obtain ⟨k,rfl⟩ := hu
  have bp : 0 < b := by linarith
  have pos : 0 ≤ a+5*b := by linarith
  unfold site
  rcases le_or_gt k 0 with l|l
  · have e : (k:ℝ) ≤ 0 := by exact_mod_cast l
    have g := mul_nonneg pos (sq_nonneg (k:ℝ))
    have t := mul_nonpos_of_nonneg_of_nonpos ha e
    have r := mul_nonpos_of_nonneg_of_nonpos bp.le e
    constructor <;> [skip;constructor] <;> linarith
  · have e : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have g := mul_nonneg pos (sq_nonneg ((k:ℝ)-1))
    have t := mul_nonneg ha (sub_nonneg.mpr e)
    have r := mul_nonneg bp.le (sub_nonneg.mpr e)
    constructor <;> [skip;constructor] <;> linarith

theorem tie_cost (hn : 2 ≤ n) (ha : 0 ≤ a) (hb : a < 3*b)
    {x : X n} {i : Fin n} (hit : Tie x i) :
    base n a b + (b-3*a)/4 ≤ drag a b x := by
  obtain ⟨tie,z,integ⟩ := hit
  have d : i ≠ s i := by
    intro eq
    have t : (s i).val = (i.val+1)%n := by
      change (i + 1 : Fin n).val = _
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)]
    rw [← eq] at t
    by_cases w : i.val+1 < n
    · rw [Nat.mod_eq_of_lt w] at t; omega
    · rw [show i.val+1=n by omega,Nat.mod_self] at t; omega
  have sum := sum_le_sum_of_subset_of_nonneg (subset_univ ({i,s i} : Finset (Fin n)))
    (f:=fun j => site a b (evenW x j)) (fun j _ _ => (support ha hb (integ j)).1)
  rw [sum_pair d] at sum
  rw [expansion,sum_eq_single (f:=fun j => link a b (evenW x j) (oddW x j) (evenW x (s j))) i]
  · have l := support ha hb (integ i)
    have r := support ha hb (integ (s i))
    unfold link
    rcases tie with h|h <;> rw [h] <;> linarith [l.2.1,l.2.2,r.2.1,r.2.2]
  · intro j _ ne; simp [link,z j ne]
  · simp

theorem sharp (hn : 2 ≤ n) (ha : 0 ≤ a) (hb : a < 3*b) (E : ℝ) :
    JoinedIn (region n a b (base n a b + E) (1/4))
      (center (start n)) (center (finish n)) ↔ max 0 ((b-3*a)/4) ≤ E := by
  constructor
  · intro p
    obtain ⟨x,hx,i,t⟩ := unavoidable p
    have startCost : drag a b (center (start n)) = base n a b := (endpoints a b n).1
    have cap := p.mem.1.1
    exact max_le (by linarith) (by linarith [tie_cost hn ha hb t])
  · intro p
    obtain ⟨l,r⟩ := max_le_iff.mp p
    exact shortcutAt hn ha (by linarith) hb (by linarith)

theorem threshold (hn : 2 ≤ n) (ha : 0 ≤ a) (hb : a < 3*b) :
    JoinedIn (allowed n a b) (center (start n)) (center (finish n)) ↔ b ≤ 3*a := by
  have p := sharp hn ha hb 0
  rw [add_zero, max_le_iff] at p
  unfold allowed
  rw [p]
  constructor
  · rintro ⟨_,g⟩; linarith
  · intro g; exact ⟨le_rfl,by linarith⟩

theorem vanishing_slack (ha : 0 < a) (h : 3*a < b) :
    (∀ m : ℕ, ∀ [NeZero m], 2 ≤ m →
      ¬ JoinedIn (allowed m a b) (center (start m)) (center (finish m))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m : ℕ, ∀ [NeZero m], N ≤ m →
      JoinedIn (region m a b (base m a b) (1/4+ε))
        (center (start m)) (center (finish m))) := by
  have hb : a < 3*b := by linarith
  refine ⟨?_, fun _ he => asymptotic ha hb he⟩
  intro m inst hm p
  exact (not_le.mpr h) ((threshold hm ha.le hb).mp p)
end
end DeepThought.SlipThreshold
