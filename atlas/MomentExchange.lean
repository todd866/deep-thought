import MomentMemory
noncomputable section
namespace DeepThought.MomentExchange
open MomentNetwork MomentEnergy MomentRepair MomentMemory Real
variable {m : ℕ}

abbrev Bank (m : ℕ) := Fin m → ℝ × ℝ
def partner (c : Cmd m) := Equiv.swap c.1 c.2
def turn (t : ℝ) (z w : ℝ × ℝ) : ℝ × ℝ :=
  ((z.1+w.1 + cos t*(z.1-w.1) - sin t*(z.2-w.2))/2,
   (z.2+w.2 + sin t*(z.1-w.1) + cos t*(z.2-w.2))/2)
def flow (c : Cmd m) (t : ℝ) (x : Bank m) : Bank m :=
  fun i => turn t (x i) (x (partner c i))

theorem start (c : Cmd m) (x : Bank m) : flow c 0 x = x := by
  funext i; apply Prod.ext <;> simp [flow,turn] <;> ring

theorem exchange (c : Cmd m) (x : Bank m) :
    flow c π x = fun i => x (partner c i) := by
  funext i; apply Prod.ext <;> simp [flow,turn] <;> ring

theorem evolution (c : Cmd m) (x : Bank m) (t s : ℝ) :
    flow c (t+s) x = flow c s (flow c t x) := by
  funext i; apply Prod.ext <;> simp [flow,turn,partner,sin_add,cos_add] <;> ring

theorem reverse (c : Cmd m) (x : Bank m) (t : ℝ) :
    flow c (-t) (flow c t x) = x := by rw [← evolution,add_neg_cancel,start]

theorem dynamics (c : Cmd m) (x : Bank m) (i : Fin m) (t : ℝ) :
    let z := flow c t x i
    let w := flow c t x (partner c i)
    HasDerivAt (fun s => (flow c s x i).1) ((w.2-z.2)/2) t ∧
    HasDerivAt (fun s => (flow c s x i).2) ((z.1-w.1)/2) t := by
  let a := x i
  let b := x (partner c i)
  have h : partner c (partner c i) = i := by simp [partner]
  dsimp only [flow,turn]
  rw [h]
  constructor
  · convert ((((hasDerivAt_cos t).mul_const (a.1-b.1)).const_add (a.1+b.1)).sub
      ((hasDerivAt_sin t).mul_const (a.2-b.2))).div_const 2 using 1 <;> unfold a b <;> ring
  · convert ((((hasDerivAt_sin t).mul_const (a.1-b.1)).const_add (a.2+b.2)).add
      ((hasDerivAt_cos t).mul_const (a.2-b.2))).div_const 2 using 1 <;> unfold a b <;> ring

def distSq (z w : ℝ × ℝ) := (z.1-w.1)^2 + (z.2-w.2)^2

theorem separation (c : Cmd m) (x : Bank m) (i : Fin m) (t : ℝ) :
    distSq (flow c t x i) (flow c t x (partner c i)) = distSq (x i) (x (partner c i)) := by
  have h : partner c (partner c i) = i := by simp [partner]
  unfold flow; rw [h]
  generalize x i = z
  generalize x (partner c i) = w
  unfold distSq turn
  dsimp
  linear_combination ((z.1-w.1)^2 + (z.2-w.2)^2) * sin_sq_add_cos_sq t

theorem total (c : Cmd m) (x : Bank m) (t : ℝ) :
    ∑ i, flow c t x i = ∑ i, x i := by
  have pair (i) : flow c t x i + flow c t x (partner c i) = x i + x (partner c i) := by
    apply Prod.ext <;> simp [flow,turn,partner] <;> ring
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => pair i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Equiv.sum_comp (partner c) (flow c t x),
    Equiv.sum_comp (partner c) x] at e
  exact (smul_right_injective (ℝ × ℝ) (by norm_num : (2:ℝ) ≠ 0)) (by simpa [two_smul] using e)

def load (p : Wiring m) (b : Values m) : Bank m := fun i => (b (p i),0)
def write (x : Bank m) (cs : List (Cmd m)) := cs.foldl (fun z c => flow c π z) x

theorem implements (p : Wiring m) (b : Values m) (cs : List (Cmd m)) :
    write (load p b) cs = load (run p cs) b := by
  induction cs generalizing p with
  | nil => rfl
  | cons c cs ih =>
    change write (flow c π (load p b)) cs = load (run (step p c) cs) b
    rw [exchange]
    exact ih (step p c)

theorem reachable (p q : Wiring m) :
    ∃ cs, ∀ b, write (load p b) cs = load q b := by
  obtain ⟨cs,e⟩ := program p q
  exact ⟨cs,fun b => by rw [implements,e]⟩


theorem scalarCrossing {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : f 0 < g 0) (k : g π < f π) :
    ∃ t ∈ Set.Icc (0:ℝ) π, f t = g t := by
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc pi_pos.le (hf.sub hg).continuousOn
    (show (0:ℝ) ∈ Set.Icc ((f-g) 0) ((f-g) π) from
      ⟨sub_nonpos.mpr h.le,sub_nonneg.mpr k.le⟩)
  exact ⟨t,ht,sub_eq_zero.mp e⟩

theorem midpoint (c : Cmd m) (p : Wiring m) (b : Values m) (i : Fin m) :
    let x := flow c (π/2) (load p b)
    (x i).1 = (x (partner c i)).1 ∧
    (x i).2 - (x (partner c i)).2 = b (p i) - b (p (partner c i)) := by
  dsimp only
  constructor <;> simp [flow,turn,load,partner] <;> ring

theorem noCollision (c : Cmd m) (p : Wiring m) (b : Values m)
    (hb : Function.Injective b) (t : ℝ) :
    Function.Injective (flow c t (load p b)) := by
  intro i j e
  have u := congrArg Prod.fst e
  have v := congrArg Prod.snd e
  simp only [flow,turn,load,sub_self,mul_zero,sub_zero,add_zero,zero_add] at u v
  by_cases h : sin t = 0
  · have r := sin_sq_add_cos_sq t
    rw [h] at r
    have d : (cos t-1)*(cos t+1) = 0 := by nlinarith
    rcases mul_eq_zero.mp d with l | l
    · rw [show cos t = 1 by linarith] at u
      apply p.injective; apply hb; linarith
    · rw [show cos t = -1 by linarith] at u
      apply (partner c).injective; apply p.injective; apply hb; linarith
  · have d := mul_left_cancel₀ h ((div_left_inj₀ (by norm_num : (2:ℝ) ≠ 0)).mp v)
    rw [d] at u
    apply p.injective; apply hb; linarith

theorem invisible (c : Cmd m) (p : Wiring m) (a b : Values m) (t : ℝ) :
    ((∑ i, a i) - (∑ i, flow c t (load p b) i).1) / (2*m) =
      estimate (links p) a b := by
  rw [total,ordinary]
  simp [load,Prod.fst_sum,Equiv.sum_comp p b,gap]

end DeepThought.MomentExchange
