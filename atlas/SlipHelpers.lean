import SlipThreshold
namespace DeepThought.SlipHelpers
open Finset SlipSwitch SlipGate SlipThreshold
open SlipLift (X lift drag base miss error region shift bypass margin toll)
noncomputable section
variable {n : ℕ} [NeZero n] {a b : ℝ}

def clip (x : ℝ) : ℝ := if round (wind x) ≤ 0 then 0 else 1
def err (x : ℝ) : ℝ := |wind x - round (wind x)|
def row (a b u v w : ℝ) := (site a b u + site a b w)/2 + link a b u v w
def grad (a b u v : ℝ) := (a+5*b)*u - (a+5*b+b-a/3)/2 + 4*b*v
def slope (a b u v w : ℝ) := 2*(a+5*b)*v-(a+5*b+b-a/3)+4*b*(u+w)

theorem split_rows (x : X n) (a b : ℝ) :
    drag a b x = base n a b +
      ∑ j, row a b (evenW x j) (oddW x j) (evenW x (s j)) := by
  rw [expansion]
  unfold row
  rw [sum_add_distrib,← sum_div,sum_add_distrib,
    Equiv.sum_comp (s (n:=n)) (fun j => site a b (evenW x j))]
  ring

private theorem tangent (ha : 0 ≤ a) (hb : 0 ≤ b) (u v w x y z : ℝ) :
    row a b u v w + grad a b u v*(x-u) + grad a b w v*(z-w) +
    slope a b u v w*(y-v) ≤ row a b x y z := by
  have f (r t : ℝ) : 0 ≤ ((a+b)/2)*(r^2+t^2)+2*b*(r+t)^2 := by positivity
  unfold row grad slope site link
  linarith only [f (x-u) (y-v), f (z-w) (y-v)]

private theorem prod (g x M : ℝ) (l : -M ≤ g) (r : g ≤ M) :
    -M*|x| ≤ g*x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]; exact mul_le_mul_of_nonneg_right l h
  rw [abs_of_nonpos h]; linarith [mul_le_mul_of_nonpos_right r h]

private theorem even_bound (ha : 0 ≤ a) (hb : 3*a < b) (x v : ℝ)
    (hv : |v| ≤ 1/2) :
    -(6*b)*err x ≤ grad a b (clip x) v * (wind x - clip x) := by
  have t := mul_le_mul_of_nonneg_left (abs_le.mp hv).1 (by linarith : 0 ≤ b)
  have r := mul_le_mul_of_nonneg_left (abs_le.mp hv).2 (by linarith : 0 ≤ b)
  let g := grad a b (clip x) v
  have bounds : -6*b ≤ g ∧ g ≤ 6*b ∧ 0 ≤ g*((round (wind x):ℝ)-clip x) := by
    unfold g grad clip
    split
    · rename_i h
      have k : (round (wind x):ℝ) ≤ 0 := by exact_mod_cast h
      exact ⟨by linarith,by linarith,mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)⟩
    · rename_i h
      have k : 1 ≤ (round (wind x):ℝ) := by exact_mod_cast (show 1 ≤ round (wind x) by omega)
      exact ⟨by linarith,by linarith,mul_nonneg (by linarith) (by linarith)⟩
  have m := prod g (wind x - round (wind x)) (6*b) (by linarith [bounds.1]) bounds.2.1
  change -(6*b)*|wind x - round (wind x)| ≤ g*_
  linarith only [m,bounds.2.2]

private theorem odd_bound (ha : 0 ≤ a) (hb : 3*a < b) (x y z : ℝ) :
    -(12*b)*|y| ≤ slope a b (clip x) 0 (clip z)*y := by
  apply prod
  all_goals unfold slope clip; split_ifs <;> linarith

def E (x : X n) (i j : Fin n) := if j=i then 0 else |oddW x j|
def V (x : X n) (i j : Fin n) := if j=i then oddW x j else 0
def mass (x : X n) (i j : Fin n) := err (x.1 j) + E x i j

private theorem row_bound (ha : 0 ≤ a) (hb : 3*a < b) (x : X n) (i j : Fin n)
    (hi : |oddW x i| = 1/2) :
    row a b (clip (x.1 j)) (V x i j) (clip (x.1 (s j))) ≤
    row a b (evenW x j) (oddW x j) (evenW x (s j)) +
      6*b*(err (x.1 j)+err (x.1 (s j))) + 12*b*E x i j := by
  have m : |V x i j| ≤ 1/2 := by unfold V; split <;> simp_all
  have t : -(12*b)*E x i j ≤ slope a b (clip (x.1 j)) (V x i j) (clip (x.1 (s j))) *
      (oddW x j - V x i j) := by
    unfold E V
    split
    · simp
    · rw [sub_zero]; exact odd_bound ha hb _ _ _
  have q := tangent ha (by linarith : 0 ≤ b) (clip (x.1 j)) (V x i j) (clip (x.1 (s j)))
    (evenW x j) (oddW x j) (evenW x (s j))
  unfold evenW at *
  linarith only [q,t,even_bound ha hb (x.1 j) _ m,even_bound ha hb (x.1 (s j)) _ m]

def target (x : X n) (i : Fin n) : X n :=
  (fun j => 1/3-clip (x.1 j), fun j => 1/3-V x i j)

theorem gap (hn : 2 ≤ n) (ha : 0 ≤ a) (hb : 3*a < b) {x : X n} {i : Fin n}
    (cap : drag a b x ≤ base n a b) (hi : |oddW x i| = 1/2) :
    (b-3*a)/4 ≤ 12*b * ∑ j, mass x i j := by
  have u (j : Fin n) : evenW (target x i) j = clip (x.1 j) := by
    simp [target,evenW,wind]
  have v (j : Fin n) : oddW (target x i) j = V x i j := by
    simp [target,oddW,wind]
  have hit : Tie (target x i) i := by
    refine ⟨?_,?_,?_⟩
    · rw [v]; simp only [V,↓reduceIte]
      rcases le_total 0 (oddW x i) with l|l
      · left; rwa [abs_of_nonneg l] at hi
      · right; rw [abs_of_nonpos l] at hi; linarith
    · intro j ne; simp [v,V,ne]
    · intro j; rw [u]; unfold clip; split
      · exact ⟨0,by norm_num⟩
      · exact ⟨1,by norm_num⟩
  have t := tie_cost hn ha (by linarith : a < 3*b) hit
  rw [split_rows] at t cap
  simp_rw [u,v] at t
  have g := sum_le_sum (s:=univ) (fun j _ => row_bound ha hb x i j hi)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,
    Equiv.sum_comp (s (n:=n)) (fun j => err (x.1 j))] at g
  unfold mass
  rw [sum_add_distrib]
  linarith only [t,cap,g]

def offsets (x : X n) (i : Fin n) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (fun j => err (x.1 j)) (E x i)

open scoped Classical in
def active (x : X n) (i : Fin n) := univ.filter (fun j => offsets x i j ≠ 0)

omit [NeZero n] in
theorem residual {x : X n} {i : Fin n} (hi : |oddW x i| = 1/2)
    (mx : ∀ j, |oddW x j| ≤ 1/2) :
    (∑ j, (offsets x i j)^2) = error x - 1/4 := by
  have exactOdd (j : Fin n) : miss (x.2 j) = (oddW x j)^2 := by
    have l := abs_le.mp (mx j)
    change (oddW x j - round (oddW x j))^2 = _
    rcases l.2.eq_or_lt with e|e
    · rw [e]; norm_num [round_eq]
    · rw [round_eq_zero_iff.mpr ⟨l.1,e⟩]; simp
  have z (j : Fin n) : (E x i j)^2 = miss (x.2 j) - (if j=i then 1/4 else 0) := by
    rw [exactOdd]; unfold E; split
    · subst j; nlinarith [sq_abs (oddW x i)]
    · simp [sq_abs]
  rw [Fintype.sum_sum_type]
  simp only [offsets,Sum.elim_inl,Sum.elim_inr,z,err,sq_abs]
  unfold error
  rw [sum_sub_distrib,sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ i)]
  unfold miss wind
  ring

omit [NeZero n] in
theorem participation (x : X n) (i : Fin n) :
    (∑ j, mass x i j)^2 ≤ ((active x i).card:ℝ) * ∑ j, (offsets x i j)^2 := by
  classical
  have h := sum_mul_sq_le_sq_mul_sq (active x i) (fun _ => (1:ℝ)) (offsets x i)
  have eq (k : ℕ) (hk : k ≠ 0) :
      ∑ j ∈ active x i, (offsets x i j)^k = ∑ j, (offsets x i j)^k := by
    apply sum_subset (filter_subset _ _)
    intro j _ ne
    simp at ne
    simp [ne,hk]
  have g := eq 1 one_ne_zero
  simp only [pow_one] at g
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,g,eq 2 (by decide)] at h
  have t : ∑ j, offsets x i j = ∑ j, mass x i j := by
    rw [Fintype.sum_sum_type]; simp [offsets,mass,sum_add_distrib]
  rwa [t] at h

def floorCost (a b : ℝ) := ((b-3*a)/(48*b))^2

theorem helpers (hn : 2 ≤ n) (ha : 0 ≤ a) (hb : 3*a < b) {ε : ℝ}
    (γ : Path (center (start n)) (center (finish n)))
    (budget : ∀ t, γ t ∈ region n a b (base n a b) (1/4+ε)) :
    ∃ t i, |oddW (γ t) i| = 1/2 ∧
      (∀ j, |oddW (γ t) j| ≤ 1/2) ∧
      (b-3*a)/(48*b) ≤ (∑ j, mass (γ t) i j) ∧
      (∑ j, (offsets (γ t) i j)^2) ≤ ε ∧
      floorCost a b ≤ ((active (γ t) i).card:ℝ) * ε := by
  let f := fun t => ‖oddW (γ t)‖
  have c : Continuous f := by unfold f oddW wind; fun_prop
  have l : f 0 = 0 := by
    have e : oddW (center (start n)) = 0 := by ext; simp [oddW,wind,center,lift,shift,start]
    simp [f,e]
  have r : 1 ≤ f 1 := by
    apply le_trans _ (norm_le_pi_norm (oddW (γ 1)) 0)
    norm_num [oddW,wind,center,lift,finish,shift]
  obtain ⟨t,ht⟩ := intermediate_value_univ 0 1 c
    (show (1/2:ℝ) ∈ Set.Icc (f 0) (f 1) from ⟨by linarith,by linarith⟩)
  change ‖oddW (γ t)‖ = 1/2 at ht
  have mx (j : Fin n) : |oddW (γ t) j| ≤ 1/2 :=
    (norm_le_pi_norm (oddW (γ t)) j).trans ht.le
  have ex : ∃ i, 1/2 ≤ |oddW (γ t) i| := by
    by_contra! h
    have z := (pi_norm_lt_iff (x:=oddW (γ t)) (by norm_num : (0:ℝ)<1/2)).mpr h
    linarith
  obtain ⟨i,hi⟩ := ex
  have tie := (mx i).antisymm hi
  refine ⟨t,i,tie,mx,?_⟩
  have g := gap hn ha hb (budget t).1 tie
  have bp : 0 < b := by linarith
  have d : (b-3*a)/(48*b) ≤ ∑ j, mass (γ t) i j := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine ⟨d,?_,?_⟩
  · rw [residual tie mx]; linarith [(budget t).2]
  have w := participation (γ t) i
  rw [residual tie mx] at w
  have low : 0 ≤ (b-3*a)/(48*b) := div_nonneg (by linarith) (by positivity)
  exact (pow_le_pow_left₀ low d 2).trans (w.trans (mul_le_mul_of_nonneg_left
    (by linarith [(budget t).2]) (by positivity)))

theorem lower (hn : 2 ≤ n) (ha : 0 ≤ a) (hb : 3*a < b) {ε : ℝ}
    (p : JoinedIn (region n a b (base n a b) (1/4+ε))
      (center (start n)) (center (finish n))) :
    floorCost a b / (2*n) ≤ ε := by
  have ep : 0 ≤ ε := by linarith [SlipLift.necessary p]
  obtain ⟨γ,hγ⟩ := p
  obtain ⟨t,i,_,_,_,_,g⟩ := helpers hn ha hb γ hγ
  have z := card_le_univ (active (γ t) i)
  rw [Fintype.card_sum,Fintype.card_fin] at z
  have h : ((active (γ t) i).card:ℝ) ≤ 2*n := by
    exact_mod_cast (show (active (γ t) i).card ≤ 2*n by omega)
  rw [div_le_iff₀ (by positivity),mul_comm ε]
  exact g.trans (mul_le_mul_of_nonneg_right h ep)

theorem upper (hn : 2 ≤ n) (ha : 0 < a) (hb : 3*a < b) :
    JoinedIn (region n a b (base n a b) (1/4+(toll a b)^2/(a*(5*a/9+b))/n))
      (center (start n)) (center (finish n)) := by
  obtain ⟨γ,hγ⟩ := bypass hn ha (by linarith : a < 3*b)
  have bp : 0 < b := by linarith
  have d : 0 < toll a b := by unfold toll; linarith
  have z : margin n a b ≤ (toll a b)^2/(a*(5*a/9+b))/n := by
    unfold margin base
    rw [div_div]
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    linarith [mul_pos ha d]
  exact ⟨γ, fun t => ⟨(hγ t).1,(hγ t).2.trans (by linarith)⟩⟩
end
end DeepThought.SlipHelpers
