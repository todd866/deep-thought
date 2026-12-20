import RootRoute
noncomputable section
namespace DeepThought.DepthFrontier
open CurvatureTable TorusEncoding BalancedTorus PhaseGain RootProbes

-- Only the first b levels may differ. All deeper phases are arbitrary but shared.
def confined : (d b : ℕ) → Phases (nodes d) → Phases (nodes d) → Prop
  | _,0,z,w => z = w
  | 0,_+1,_,_ => True
  | d+1,b+1,z,w => confined d b (left z) (left w) ∧ confined d b (right z) (right w)

theorem same (d b : ℕ) (z : Phases (nodes d)) : confined d b z z := by
  induction d generalizing b with
  | zero => cases b <;> simp [confined]
  | succ d ih =>
    cases b with
    | zero => exact (show z = z from rfl)
    | succ b => rw [confined]; exact ⟨ih b _,ih b _⟩

theorem restricted (d m : ℕ) (a b δ : ℝ) (ha : |a| ≤ 1-δ) (hb : |b| ≤ 1-δ)
    (hd : 0 ≤ δ) (z w : Phases (nodes d)) (h : confined d m z w) :
    4^d * cost d a b z w ≤ (a-b)^2 + (2^m-δ)^2 * input z w := by
  induction d generalizing m a b δ with
  | zero =>
    change 4^(0:ℕ) * output (fun _ : Fin 1 => a) (fun _ => b) ≤
      (a-b)^2 + ((2:ℝ)^m-δ)^2 * input (k:=0) z w
    simp [input,output]
  | succ d ih =>
    cases m with
    | zero =>
      rw [confined] at h
      subst w
      rw [radial]
      simp [input,BalancedTorus.sq]
    | succ m =>
      rw [confined] at h
      have la := size ha hd (z (root d))
      have lb := size hb hd (w (root d))
      have L := ih m _ _ _ ((Complex.abs_re_le_norm _).trans la)
        ((Complex.abs_re_le_norm _).trans lb) (by positivity) (left z) (left w) h.1
      have R := ih m _ _ _ ((Complex.abs_im_le_norm _).trans la)
        ((Complex.abs_im_le_norm _).trans lb) (by positivity) (right z) (right w) h.2
      have top : (1+a)*(1+b) ≤ ((2:ℝ)^m*2-δ)^2 := by
        rw [abs_le] at ha hb
        have e : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
        rw [pow_two]
        exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      have scale := mul_le_mul_of_nonneg_right top
        (show 0 ≤ BalancedTorus.sq (z (root d)) (w (root d)) by unfold BalancedTorus.sq; positivity)
      have sp := splitCost a b (z (root d)) (w (root d))
      rw [down,show input z w = _ from inSplit (k:=nodes d) (h:=nodes d) z w,pow_succ (4:ℝ) d,pow_succ (2:ℝ) m]
      unfold BalancedTorus.sq at scale sp ⊢
      linarith! only [L,R,scale,sp]

theorem attain (r b : ℕ) :
    ∃ z w : Config (r+b), confined (r+b+1) (b+1) z w ∧ input z w = 4 ∧
      ∀ a : ℝ, 4^(r+b+1) * cost (r+b+1) a a z w = 4*(2^(b+1)-1+a)^2 := by
  induction b with
  | zero =>
    refine ⟨sign r 1,sign r (-1),?_,?_,?_⟩
    · rw [confined,confined,confined]; exact ⟨rfl,rfl⟩
    · simpa only [one_mul] using apart r 1
    · intro a
      have l : left (k:=nodes r) (h:=nodes r) (sign r 1) = left (k:=nodes r) (h:=nodes r) (sign r (-1)) := rfl
      have u : right (k:=nodes r) (h:=nodes r) (sign r 1) = right (k:=nodes r) (h:=nodes r) (sign r (-1)) := rfl
      have head (s : Circle) : sign r s (root r) = s := rfl
      rw [down,l,u,head,head,pow_succ (4:ℝ) (r+0)]
      have x := radial r (branch a 1).re (branch a (-1)).re (left (k:=nodes r) (h:=nodes r) (sign r (-1)))
      have y := radial r (branch a 1).im (branch a (-1)).im (right (k:=nodes r) (h:=nodes r) (sign r (-1)))
      simp only [Nat.add_zero] at *
      simp [branch] at x y ⊢
      rw [y]
      linarith
  | succ b ih =>
    obtain ⟨z,w,c,i,g⟩ := ih
    let n := r+b+1
    have l (x : Phases (nodes n)) : left (k:=nodes n) (h:=nodes n) (place (d:=n) 1 x) = x := by
      funext j; simp only [left,place,Fin.cons_succ,Fin.append_left]
    have u (x : Phases (nodes n)) : right (k:=nodes n) (h:=nodes n) (place (d:=n) 1 x) = 1 := by
      funext j; simp only [right,place,Fin.cons_succ,Fin.append_right,Pi.one_apply]
    refine ⟨place (d:=n) 1 z,place (d:=n) 1 w,?_,?_,?_⟩
    · change confined (n+1) (b+1+1) _ _
      rw [confined,l,l,u,u]
      exact ⟨c,same n (b+1) _⟩
    · rw [show input (place (d:=n) 1 z) (place (d:=n) 1 w) = _ from inSplit (k:=nodes n) (h:=nodes n) _ _,l,l,u,u,i]
      simp [place,input,BalancedTorus.sq]
    · intro a
      change 4^(n+1) * cost (n+1) a a _ _ = _
      rw [placed,pow_succ (4:ℝ) n,pow_succ (2:ℝ) (b+1)]
      have t := g (branch a 1).re
      simp [branch,n] at t ⊢
      linarith

theorem below (d : ℕ) (z w : Config d) (h : confined (d+1) d z w) (i : input z w = 4) :
    output (RootProbes.read d z) (RootProbes.read d w) < 1 := by
  have t := restricted (d+1) d 0 0 1 (by norm_num) (by norm_num) (by norm_num) z w h
  rw [i,pow_succ (4:ℝ) d,show (4:ℝ)^d = ((2:ℝ)^d)^2 by
    rw [← pow_mul,mul_comm,pow_mul]; norm_num] at t
  change cost (d+1) 0 0 z w < 1
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ ((2:ℝ)^d)^2 * 4)
  have e : (1:ℝ) ≤ 2^d := one_le_pow₀ (by norm_num)
  linarith

end DeepThought.DepthFrontier
