import GuardedTorus
noncomputable section
namespace DeepThought.TightTorus
open CurvatureTable TorusEncoding BalancedTorus PhaseGain RootProbes
variable {n d : ℕ}

def quarter : Circle := Circle.exp (Real.pi / 2)

theorem qval : (quarter : ℂ) = Complex.I := by
  simp [quarter,Circle.coe_exp,Complex.exp_mul_I]

def tip (p : Fin n × Bool) : Phases n := fun i =>
  if i = p.1 then (if p.2 then quarter else -quarter) else 1

theorem side (p : Fin n × Bool) : input (tip p) 1 = 2 := by
  unfold input
  rw [Finset.sum_eq_single p.1]
  · cases h : p.2 <;> norm_num [tip,h,Circle.coe_neg,qval,BalancedTorus.sq]
  · intro i _ ne; simp [tip,ne,BalancedTorus.sq]
  · simp

theorem across (p q : Fin n × Bool) (ne : p ≠ q) : input (tip p) (tip q) = 4 := by
  unfold input
  by_cases e : p.1 = q.1
  · rw [Finset.sum_eq_single p.1]
    · have a : p.2 ≠ q.2 := fun h => ne (Prod.ext e h)
      cases u : p.2 <;> cases v : q.2
      · exact (a (u.trans v.symm)).elim
      · norm_num [tip,u,v,e,Circle.coe_neg,qval,BalancedTorus.sq]
      · norm_num [tip,u,v,e,Circle.coe_neg,qval,BalancedTorus.sq]
      · exact (a (u.trans v.symm)).elim
    · intro i _ h; simp [tip,← e,h,BalancedTorus.sq]
    · simp
  · have h (i : Fin n) : BalancedTorus.sq (tip p i) (tip q i) =
        (if i = p.1 then 2 else 0) + (if i = q.1 then 2 else 0) := by
      by_cases a : i = p.1
      · subst i; cases u : p.2 <;> norm_num [tip,u,e,Circle.coe_neg,qval,BalancedTorus.sq]
      by_cases b : i = q.1
      · subst i; cases u : q.2 <;> norm_num [tip,u,a,Circle.coe_neg,qval,BalancedTorus.sq]
      simp [tip,a,b,BalancedTorus.sq]
    simp_rw [h]
    norm_num [Finset.sum_add_distrib]

theorem polar (x y o : Vec d) :
    2*dot (x-o) (y-o) = output x o + output y o - output x y := by
  unfold dot output
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.sub_apply]
  ring

theorem lower (F : Phases n → Vec d) (c : ℝ) (hc : 0 < c)
    (iso : ∀ x y, output (F x) (F y) = c * input x y) : 2*n ≤ d := by
  let u := fun p : Fin n × Bool => F (tip p) - F 1
  have gram (p q : Fin n × Bool) : dot (u p) (u q) = if p = q then 2*c else 0 := by
    have h := polar (F (tip p)) (F (tip q)) (F 1)
    rw [iso,iso,side,side] at h
    unfold u
    split
    · next e =>
      subst q
      have k : output (F (tip p)) (F (tip p)) = 0 := by simp [output]
      linarith
    · next ne => rw [iso,across p q ne] at h; linarith
  have li : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro a h i
    have zero : ∑ j, a j * dot (u j) (u i) = 0 := by
      unfold dot
      simp_rw [Finset.mul_sum,← mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro k _
      rw [← Finset.sum_mul]
      have e := congrFun h k
      simp [Finset.sum_apply] at e
      rw [e,zero_mul]
    simp [gram,hc.ne'] at zero
    exact zero
  simpa [Vec,Module.finrank_pi,Nat.mul_comm] using li.fintype_card_le_finrank

def diag := Circle.exp (Real.pi/4)
def step (a : ℝ) := (1+a)/2 * (Real.sqrt 2/2)

theorem split (a : ℝ) : (branch a diag).re = step a ∧ (branch a diag).im = step a := by
  unfold branch diag
  rw [Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
    Real.cos_pi_div_four,Real.sin_pi_div_four]
  simp [step]

def fork {d : ℕ} (x y : Phases (nodes d)) : Phases (nodes (d+1)) :=
  Fin.cons (α:=fun _ : Fin (nodes d + nodes d + 1) => Circle) diag (Fin.append x y)

theorem joined (d : ℕ) (a : ℝ) (x y z w : Phases (nodes d)) :
    cost (d+1) a a (fork (d:=d) x y) (fork (d:=d) z w) =
      cost d (step a) (step a) x z + cost d (step a) (step a) y w := by
  have head (u v : Phases (nodes d)) : fork (d:=d) u v (root d) = diag := rfl
  have l (u v : Phases (nodes d)) : left (k:=nodes d) (h:=nodes d) (fork (d:=d) u v) = u := by
    funext i; simp only [fork,left,Fin.cons_succ,Fin.append_left]
  have r (u v : Phases (nodes d)) : right (k:=nodes d) (h:=nodes d) (fork (d:=d) u v) = v := by
    funext i; simp only [fork,right,Fin.cons_succ,Fin.append_right]
  rw [down,head,head,l,l,r,r,(split a).1,(split a).2]

def pack : (h : ℕ) → Phases (width h) → Phases (nodes (h+1))
  | 0,z => sign 0 (z (0 : Fin 1))
  | h+1,z => fork (d:=h+1)
      (pack h (fun i => z (Fin.castAdd (width h) i)))
      (pack h (fun i => z (Fin.natAdd (width h) i)))

def gain : ℕ → ℝ → ℝ
  | 0,a => (1+a)/2
  | h+1,a => gain h (step a)

theorem scale (h : ℕ) (a : ℝ) (ha : 0 ≤ a) : 1/2 ≤ gain h a := by
  induction h generalizing a with
  | zero => rw [gain]; linarith
  | succ h ih => rw [gain]; exact ih _ (by unfold step; positivity)

theorem packed (h : ℕ) (z w : Phases (width h)) (a : ℝ) :
    cost (h+1) a a (pack h z) (pack h w) = gain h a ^ 2 * input z w := by
  induction h generalizing a with
  | zero =>
    have c (x y : ℝ) (u v : Phases (nodes 0)) : cost 0 x y u v = (x-y)^2 := by
      change output (fun _ : Fin 1 => x) (fun _ => y) = _
      simp [output]
    have e : input z w = BalancedTorus.sq (z (0 : Fin 1)) (w (0 : Fin 1)) := by
      change input (k:=1) _ _ = _
      simp [input]
    have head (s : Circle) : sign 0 s (root 0) = s := rfl
    rw [pack,pack,down,head,head,c,c,gain,e]
    have k := splitCost a a (z (0 : Fin 1)) (w (0 : Fin 1))
    unfold BalancedTorus.sq at k ⊢
    linarith
  | succ h ih =>
    erw [pack,pack,joined,ih,ih,gain,← mul_add]
    congr 1
    unfold input
    symm
    exact Fin.sum_univ_add _

theorem tight (h : ℕ) :
    IsLeast {d : ℕ | ∃ F : Phases (width h) → Vec d, ∃ c : ℝ, 0 < c ∧
      ∀ z w, output (F z) (F w) = c * input z w} (2*width h) := by
  constructor
  · rw [show 2*width h = width (h+1) by rw [width,two_mul]]
    have g : 0 < gain h 0 := by linarith [scale h 0 le_rfl]
    exact ⟨fun z => (full (h+1)).enc 0 (pack h z),gain h 0^2,by positivity,
      fun z w => packed h z w 0⟩
  · rintro d ⟨F,c,hc,e⟩
    exact lower F c hc e

end DeepThought.TightTorus
