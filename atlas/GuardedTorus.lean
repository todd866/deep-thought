import ManySigns
noncomputable section
namespace DeepThought.GuardedTorus
open TorusEncoding BalancedTorus PhaseGain RootProbes ManySigns

def merge {d : ℕ} (x y : Phases (nodes d)) : Phases (nodes (d+1)) :=
  Fin.cons (α:=fun _ : Fin (nodes d + nodes d + 1) => Circle) 1 (Fin.append x y)

theorem sides {d : ℕ} (x y : Phases (nodes d)) :
    left (k:=nodes d) (h:=nodes d) (merge (d:=d) x y) = x ∧
    right (k:=nodes d) (h:=nodes d) (merge (d:=d) x y) = y := by
  constructor <;> funext i <;> simp only [merge,left,right,Fin.cons_succ,Fin.append_left,Fin.append_right]

theorem joined (d : ℕ) (a : ℝ) (x y z w : Phases (nodes d)) :
    cost (d+1) a a (merge (d:=d) x y) (merge (d:=d) z w) =
      cost d ((1+a)/2) ((1+a)/2) x z + cost d 0 0 y w := by
  have head (u v : Phases (nodes d)) : merge (d:=d) u v (root d) = 1 := rfl
  rw [down,head,head,(sides x y).1,(sides x y).2,(sides z w).1,(sides z w).2]
  simp [branch]

theorem joinedInput (d : ℕ) (x y z w : Phases (nodes d)) :
    input (merge (d:=d) x y) (merge (d:=d) z w) = input x z + input y w := by
  rw [show input (merge (d:=d) x y) (merge (d:=d) z w) = _ from
    inSplit (k:=nodes d) (h:=nodes d) _ _,(sides x y).1,(sides x y).2,(sides z w).1,(sides z w).2]
  simp [merge,BalancedTorus.sq]

theorem rootGap (r : ℕ) (s t : Circle) :
    4^(r+1) * cost (r+1) 0 0 (sign r s) (sign r t) = BalancedTorus.sq s t := by
  have head (u : Circle) : sign r u (root r) = u := rfl
  have l : left (k:=nodes r) (h:=nodes r) (sign r s) = left (k:=nodes r) (h:=nodes r) (sign r t) := rfl
  have u : right (k:=nodes r) (h:=nodes r) (sign r s) = right (k:=nodes r) (h:=nodes r) (sign r t) := rfl
  rw [down,l,u,head,head,pow_succ]
  have x := radial r (branch 0 s).re (branch 0 t).re (left (k:=nodes r) (h:=nodes r) (sign r t))
  have y := radial r (branch 0 s).im (branch 0 t).im (right (k:=nodes r) (h:=nodes r) (sign r t))
  have e := splitCost 0 0 s t
  unfold BalancedTorus.sq at e ⊢
  linarith

def cube (r : ℕ) : (h : ℕ) → Phases (width h) → Phases (nodes (r+2+h))
  | 0,z => merge (d:=r+1) 1 (sign r (z (0 : Fin 1)))
  | h+1,z => merge (d:=r+2+h)
      (cube r h (fun i => z (Fin.castAdd (width h) i)))
      (cube r h (fun i => z (Fin.natAdd (width h) i)))

theorem isometry (r h : ℕ) (z w : Phases (width h)) (a : ℝ) :
    input (cube r h z) (cube r h w) = input z w ∧
    4^(r+1) * cost (r+2+h) a a (cube r h z) (cube r h w) = input z w := by
  induction h generalizing a with
  | zero =>
    rw [cube,cube,joinedInput,joined]
    have e : input z w = BalancedTorus.sq (z (0 : Fin 1)) (w (0 : Fin 1)) := by
      change input (k:=1) _ _ = _
      simp [input]
    rw [e]
    constructor
    · rw [show input (sign r _) (sign r _) = _ from inSplit (k:=nodes r) (h:=nodes r) _ _]
      simp [input,sign,left,right,BalancedTorus.sq]
    · have zero : cost (r+1) ((1+a)/2) ((1+a)/2) 1 1 = 0 := by simp [cost,output]
      rw [zero,zero_add,rootGap]
  | succ h ih =>
    erw [cube,cube,joinedInput,joined,mul_add]
    have e : input z w =
        input (fun i : Fin (width h) => z (Fin.castAdd (width h) i))
          (fun i => w (Fin.castAdd (width h) i)) +
        input (fun i : Fin (width h) => z (Fin.natAdd (width h) i))
          (fun i => w (Fin.natAdd (width h) i)) := by
      unfold input
      exact Fin.sum_univ_add _
    erw [e,(ih _ _ 0).1,(ih _ _ 0).1,(ih _ _ ((1+a)/2)).2,(ih _ _ 0).2]
    exact ⟨rfl,rfl⟩

def mark {n : ℕ} (i : Fin n) : Phases n := fun j => if j = i then -1 else 1

theorem marked {n : ℕ} {i j : Fin n} (ne : i ≠ j) : input (mark i) (mark j) = 8 := by
  have e (k : Fin n) : BalancedTorus.sq (mark i k) (mark j k) =
      (if k=i then 4 else 0) + (if k=j then 4 else 0) := by
    by_cases a : k=i
    · subst k; norm_num [mark,ne,BalancedTorus.sq]
    by_cases b : k=j
    · subst k; norm_num [mark,a,BalancedTorus.sq]
    simp [mark,a,b,BalancedTorus.sq]
  unfold input
  simp_rw [e]
  norm_num [Finset.sum_add_distrib]

def point (r h : ℕ) (i : Fin (width h)) :=
  (full (r+2+h)).enc 0 (cube r h (mark i))

theorem simplex (r h : ℕ) {i j : Fin (width h)} (ne : i ≠ j) :
    4^r * output (point r h i) (point r h j) = 2 := by
  have e := (isometry r h (mark i) (mark j) 0).2
  rw [marked ne,pow_succ] at e
  unfold point
  unfold cost at e
  linarith

def report (r h : ℕ) (R : ℝ) (i : Fin (width h)) : CurvatureTable.Vec (width (r+2+h)) :=
  fun k => (2:ℝ)^r * point r h i k - (∑ j, point r h j k)/(R-1)

theorem span (r h : ℕ) (R : ℝ) {i j : Fin (width h)} (ne : i ≠ j) :
    output (report r h R i) (report r h R j) = 2 := by
  rw [← simplex r h ne]
  unfold output
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [show (4:ℝ)^r = ((2:ℝ)^r)^2 by rw [← pow_mul,mul_comm,pow_mul]; norm_num]
  unfold report
  ring

theorem mean (r h : ℕ) (R : ℝ) (u : 1 < R)
    (e : (R-1)*2^r = den (Fin (width h)) R) (i : Fin (width h)) (k) :
    ∑ j, channel R i j * report r h R j k = point r h i k := by
  have a : 0 < R-1 := by linarith
  have p := pos (Fin (width h)) u
  simp only [report,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  rw [normed u,one_mul]
  simp_rw [mul_left_comm (channel R i _) ((2:ℝ)^r)]
  rw [← Finset.mul_sum,expand R i (fun j => point r h j k)]
  rw [← e]
  field_simp
  ring

theorem calibration (r h : ℕ) (hr : 0 < r) :
    ∃ R : ℝ, 1 < R ∧ (R-1)*2^r = den (Fin (width h)) R := by
  have b : 0 < (2:ℝ)^r-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  have n : 0 < (width h : ℝ) := by rw [(count h).2]; positivity
  refine ⟨1+(width h : ℝ)/((2:ℝ)^r-1),by linarith [div_pos n b],?_⟩
  unfold den
  rw [Fintype.card_fin]
  field_simp
  ring

end DeepThought.GuardedTorus
