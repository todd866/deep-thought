import BalancedTorus
noncomputable section
namespace DeepThought.PhaseGain
open TorusEncoding BalancedTorus

def nodes : ℕ → ℕ
  | 0 => 0
  | d+1 => nodes d + nodes d + 1

def width : ℕ → ℕ
  | 0 => 1
  | d+1 => width d + width d

def full : (d : ℕ) → Tree d (nodes d) (width d)
  | 0 => leaf 0
  | d+1 => grow (full d) (full d)

theorem count (d : ℕ) : nodes d + 1 = 2^d ∧ width d = 2^d := by
  induction d with
  | zero => simp [nodes,width]
  | succ d ih => rw [nodes,width,pow_succ]; omega

def cost (d : ℕ) (a b : ℝ) (z w : Phases (nodes d)) :=
  output ((full d).enc a z) ((full d).enc b w)

def root (d : ℕ) : Fin (nodes (d+1)) := (0 : Fin (nodes d + nodes d + 1))

theorem down (d : ℕ) (a b : ℝ) (z w : Phases (nodes (d+1))) :
    cost (d+1) a b z w =
      cost d (branch a (z (root d))).re (branch b (w (root d))).re (left z) (left w) +
      cost d (branch a (z (root d))).im (branch b (w (root d))).im (right z) (right w) := by
  unfold cost
  rw [full]
  exact outSplit _ _ _ _

theorem upper (d : ℕ) (a b δ : ℝ) (ha : |a| ≤ 1-δ) (hb : |b| ≤ 1-δ)
    (hd : 0 ≤ δ) (z w : Phases (nodes d)) :
    4^d * cost d a b z w ≤ (a-b)^2 + (2^d-δ)^2 * input z w := by
  induction d generalizing a b δ with
  | zero =>
    change 4^(0:ℕ) * output (fun _ : Fin 1 => a) (fun _ => b) ≤
      (a-b)^2 + ((2:ℝ)^0-δ)^2 * input (k:=0) z w
    simp [input,output]
  | succ d ih =>
    have la := size ha hd (z (root d))
    have lb := size hb hd (w (root d))
    have L := ih _ _ _ ((Complex.abs_re_le_norm _).trans la)
      ((Complex.abs_re_le_norm _).trans lb) (by positivity) (left z) (left w)
    have R := ih _ _ _ ((Complex.abs_im_le_norm _).trans la)
      ((Complex.abs_im_le_norm _).trans lb) (by positivity) (right z) (right w)
    have top : (1+a)*(1+b) ≤ ((2:ℝ)^d*2-δ)^2 := by
      rw [abs_le] at ha hb
      have e : (1:ℝ) ≤ 2^d := one_le_pow₀ (by norm_num)
      rw [pow_two]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have scale := mul_le_mul_of_nonneg_right top
      (show 0 ≤ BalancedTorus.sq (z (root d)) (w (root d)) by unfold BalancedTorus.sq; positivity)
    have sp := splitCost a b (z (root d)) (w (root d))
    rw [down,show input z w = _ from inSplit (k:=nodes d) (h:=nodes d) z w,pow_succ (4:ℝ) d,pow_succ (2:ℝ) d]
    unfold BalancedTorus.sq at scale sp ⊢
    linarith! only [L,R,scale,sp]

theorem invariant {k : ℕ} (u z w : Phases k) : input (u*z) (u*w) = input z w := by
  have conv (x y : ℂ) : BalancedTorus.sq x y = ‖x-y‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [BalancedTorus.sq,pow_two]
  apply Finset.sum_congr rfl
  intro i _
  simp only [conv,Pi.mul_apply,Circle.coe_mul,← mul_sub,norm_mul,Circle.norm_coe,one_mul]

theorem bound (d : ℕ) (u z w : Phases (nodes d)) :
    cost d 0 0 (u*z) (u*w) ≤ ((2:ℝ)^d-1)^2 * cost d 0 0 z w := by
  have h := upper d 0 0 1 (by norm_num) (by norm_num) (by norm_num) (u*z) (u*w)
  rw [invariant] at h
  have l : input z w ≤ 4^d * cost d 0 0 z w := by
    simpa [cost] using ((full d).estimate 0 0 1 (by norm_num) (by norm_num) (by norm_num) z w).1
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 4^d)
  linarith [mul_le_mul_of_nonneg_left l (sq_nonneg ((2:ℝ)^d-1))]

def place {d : ℕ} (s : Circle) (z : Phases (nodes d)) : Phases (nodes (d+1)) :=
  Fin.cons (α:=fun _ : Fin (nodes d + nodes d + 1) => Circle) s
    (Fin.append z (fun _ : Fin (nodes d) => 1))

theorem placed {d : ℕ} (a : ℝ) (s : Circle) (z w : Phases (nodes d)) :
    cost (d+1) a a (place (d:=d) s z) (place (d:=d) s w) =
      cost d (branch a s).re (branch a s).re z w := by
  have head (x : Phases (nodes d)) : place (d:=d) s x (root d) = s := rfl
  have l (x : Phases (nodes d)) : left (k:=nodes d) (h:=nodes d) (place (d:=d) s x) = x := by
    funext i; simp only [left,place,Fin.cons_succ,Fin.append_left]
  have r (x : Phases (nodes d)) : right (k:=nodes d) (h:=nodes d) (place (d:=d) s x) = 1 := by
    funext i; simp only [right,place,Fin.cons_succ,Fin.append_right,Pi.one_apply]
  rw [down,head,head,l,l,r,r]
  simp [cost,output]

theorem multiply {d : ℕ} (s t : Circle) (z w : Phases (nodes d)) :
    place (d:=d) s z * place (d:=d) t w = place (d:=d) (s*t) (z*w) := by
  funext i
  rw [Pi.mul_apply]
  change Fin (nodes d + nodes d + 1) at i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    cases i using Fin.addCases <;>
      simp only [Pi.mul_apply,place,Fin.cons_succ,Fin.append_left,Fin.append_right,one_mul]

theorem bottom (a : ℝ) :
    cost 1 a a (place (d:=0) 1 1) (place (d:=0) (-1) 1) = (1+a)^2 := by
  rw [down]
  have h (s : Circle) : place (d:=0) s 1 (root 0) = s := rfl
  rw [h,h]
  have zero (x y : ℝ) (z w : Phases (nodes 0)) : cost 0 x y z w = (x-y)^2 := by
    change output (fun _ : Fin 1 => x) (fun _ => y) = _
    simp [output]
  rw [zero,zero]
  simp [branch]

theorem witness (d : ℕ) :
    ∃ u z w : Phases (nodes (d+2)), ∀ a : ℝ,
      4^(d+2) * cost (d+2) a a z w = 4*(1-a)^2 ∧
      4^(d+2) * cost (d+2) a a (u*z) (u*w) = 4*(2^(d+2)-1+a)^2 := by
  induction d with
  | zero =>
    refine ⟨place (d:=1) (-1) 1,place (d:=1) (-1) (place (d:=0) 1 1),
      place (d:=1) (-1) (place (d:=0) (-1) 1),fun a => ?_⟩
    rw [multiply,multiply,one_mul,one_mul,neg_mul_neg,one_mul,placed,placed,bottom,bottom]
    simp [branch]
    constructor <;> ring
  | succ d ih =>
    obtain ⟨u,z,w,h⟩ := ih
    refine ⟨place (d:=d+2) 1 u,place (d:=d+2) 1 z,place (d:=d+2) 1 w,fun a => ?_⟩
    rw [multiply,multiply,one_mul,placed,placed]
    have t := h (branch a 1).re
    rw [pow_succ (4:ℝ) (d+2),pow_succ (2:ℝ) (d+2)]
    simp [branch] at t ⊢
    constructor <;> linarith

def gains (d : ℕ) : Set ℝ := {g | ∃ u z w : Phases (nodes d),
  0 < cost d 0 0 z w ∧ cost d 0 0 (u*z) (u*w) = g * cost d 0 0 z w}

theorem sharp (d : ℕ) : IsGreatest (gains (d+2)) (((2:ℝ)^(d+2)-1)^2) := by
  constructor
  · obtain ⟨u,z,w,h⟩ := witness d
    obtain ⟨lo,hi⟩ := h 0
    have pos : 0 < (4:ℝ)^(d+2) := by positivity
    refine ⟨u,z,w,pos_of_mul_pos_right (by rw [lo]; norm_num) pos.le,?_⟩
    apply mul_left_cancel₀ pos.ne'
    rw [hi,mul_left_comm _ (((2:ℝ)^(d+2)-1)^2),lo]
    ring
  · rintro g ⟨u,z,w,pos,eq⟩
    apply le_of_mul_le_mul_right _ pos
    rw [← eq]
    exact bound _ _ _ _

end DeepThought.PhaseGain
