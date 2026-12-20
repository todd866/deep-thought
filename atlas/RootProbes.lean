import PhaseGain
noncomputable section
namespace DeepThought.RootProbes
open CurvatureTable TorusEncoding BalancedTorus PhaseGain

theorem radial (d : ℕ) (a b : ℝ) (z : Phases (nodes d)) :
    4^d * cost d a b z z = (a-b)^2 := by
  induction d generalizing a b with
  | zero =>
    change (4:ℝ)^0 * output (fun _ : Fin 1 => a) (fun _ => b) = _
    simp [output]
  | succ d ih =>
    rw [down,pow_succ]
    have l := ih (branch a (z (root d))).re (branch b (z (root d))).re (left z)
    have r := ih (branch a (z (root d))).im (branch b (z (root d))).im (right z)
    have h := splitCost a b (z (root d)) (z (root d))
    simp only [BalancedTorus.sq,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero,mul_zero] at h
    linarith

abbrev Config (d : ℕ) := Phases (nodes (d+1))
abbrev Record (d : ℕ) := Vec (width (d+1))

def sign (d : ℕ) (s : Circle) : Config d :=
  Fin.cons (α:=fun _ : Fin (nodes d + nodes d + 1) => Circle) s (fun _ => 1)

def read (d : ℕ) (z : Config d) : Record d := (full (d+1)).enc 0 z

theorem apart (d : ℕ) (u : Config d) :
    input (u * sign d 1) (u * sign d (-1)) = 4 := by
  rw [invariant]
  change input (k:=nodes d + nodes d + 1) _ _ = _
  unfold input
  rw [Fin.sum_univ_succ]
  norm_num [sign,BalancedTorus.sq]

theorem fixed (d : ℕ) (u : Config d) :
    4^(d+1) * output (read d (u * sign d 1)) (read d (u * sign d (-1))) = 4 := by
  let z := u * sign d 1
  let w := u * sign d (-1)
  have l : left (k:=nodes d) (h:=nodes d) z = left (k:=nodes d) (h:=nodes d) w := by
    funext i; rfl
  have r : right (k:=nodes d) (h:=nodes d) z = right (k:=nodes d) (h:=nodes d) w := by
    funext i; rfl
  have e : BalancedTorus.sq (z (root d)) (w (root d)) = 4 := by
    have h := inSplit (k:=nodes d) (h:=nodes d) z w
    rw [l,r] at h
    have t : input z w = 4 := apart d u
    have e0 {k : ℕ} (p : Phases k) : input p p = 0 := by simp [input,BalancedTorus.sq]
    rw [e0,e0,add_zero,add_zero] at h
    exact h.symm.trans t
  change 4^(d+1) * cost (d+1) 0 0 z w = 4
  rw [down,l,r,pow_succ]
  have a := radial d (branch 0 (z (root d))).re (branch 0 (w (root d))).re (left w)
  have b := radial d (branch 0 (z (root d))).im (branch 0 (w (root d))).im (right w)
  have h := splitCost 0 0 (z (root d)) (w (root d))
  rw [e] at h
  unfold BalancedTorus.sq at h
  linarith

def mid {l : ℕ} (x y : Vec l) : Vec l := fun i => (x i + y i)/2

theorem centre {l : ℕ} (x y : Vec l) :
    4 * output x (mid x y) = output x y ∧ 4 * output y (mid x y) = output x y := by
  unfold output
  constructor <;> rw [Finset.mul_sum] <;> apply Finset.sum_congr rfl <;>
    intro i _ <;> unfold mid <;> ring

theorem limit {l : ℕ} (x y v : Vec l) :
    output x y ≤ 2*output x v + 2*output y v := by
  unfold output
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  nlinarith [sq_nonneg (x i + y i - 2*v i)]

variable {d : ℕ} {σ : Type}

def Matches (probe : σ → Config d) (state : ℕ → σ) (report : ℕ → Record d)
    (B : ℝ) (z : Config d) :=
  ∀ t, output (read d (probe (state t) * z)) (report t) ≤ B

theorem threshold (init : σ) (probe : σ → Config d) (update : σ → Record d → σ)
    (B : ℝ) :
    (∃ (state : ℕ → σ) (report : ℕ → Record d),
       state 0 = init ∧ (∀ t, state (t+1) = update (state t) (report t)) ∧
       Matches probe state report B (sign d 1) ∧ Matches probe state report B (sign d (-1))) ↔
    1 ≤ 4^(d+1) * B := by
  have pos : (0:ℝ) < 4^(d+1) := by positivity
  let x := fun s => read d (probe s * sign d 1)
  let y := fun s => read d (probe s * sign d (-1))
  have gap (s) : 4^(d+1) * output (x s) (y s) = 4 := fixed d (probe s)
  constructor
  · rintro ⟨state,report,_,_,p,q⟩
    have l : output (x (state 0)) (report 0) ≤ B := p 0
    have r : output (y (state 0)) (report 0) ≤ B := q 0
    have h : output (x (state 0)) (y (state 0)) ≤ 4*B := by
      linarith [limit (x (state 0)) (y (state 0)) (report 0)]
    linarith [mul_le_mul_of_nonneg_left h pos.le,gap (state 0)]
  · intro big
    let tell := fun s => mid (x s) (y s)
    let state : ℕ → σ := Nat.rec init (fun _ s => update s (tell s))
    refine ⟨state,fun t => tell (state t),rfl,fun _ => rfl,?_,?_⟩
    · intro t
      change output (x (state t)) (tell (state t)) ≤ B
      apply le_of_mul_le_mul_left _ pos
      have h : 4 * output (x (state t)) (tell (state t)) = output (x (state t)) (y (state t)) :=
        (centre _ _).1
      linarith [congrArg (fun c => (4:ℝ)^(d+1)*c) h,gap (state t)]
    · intro t
      change output (y (state t)) (tell (state t)) ≤ B
      apply le_of_mul_le_mul_left _ pos
      have h : 4 * output (y (state t)) (tell (state t)) = output (x (state t)) (y (state t)) :=
        (centre _ _).2
      linarith [congrArg (fun c => (4:ℝ)^(d+1)*c) h,gap (state t)]

theorem ambiguity (u z w : Config d) (v : Record d) {B : ℝ}
    (p : output (read d (u*z)) v ≤ B) (q : output (read d (u*w)) v ≤ B) :
    input z w ≤ 4^(d+1) * (4*B) := by
  have le : input (u*z) (u*w) ≤
      4^(d+1) * output (read d (u*z)) (read d (u*w)) := by
    simpa [read] using ((full (d+1)).estimate 0 0 1 (by norm_num) (by norm_num)
      (by norm_num) (u*z) (u*w)).1
  rw [invariant] at le
  exact le.trans (mul_le_mul_of_nonneg_left
    (by linarith [limit (read d (u*z)) (read d (u*w)) v]) (by positivity))

theorem minimax (init : σ) (probe : σ → Config d) (update : σ → Record d → σ)
    (B : ℝ) :
    (∃ (z w : Config d) (state : ℕ → σ) (report : ℕ → Record d),
      4 ≤ input z w ∧ state 0 = init ∧ (∀ t, state (t+1) = update (state t) (report t)) ∧
      Matches probe state report B z ∧ Matches probe state report B w) ↔
    1 ≤ 4^(d+1) * B := by
  constructor
  · rintro ⟨z,w,state,report,le,_,_,p,q⟩
    linarith [ambiguity (probe (state 0)) z w (report 0) (p 0) (q 0)]
  · intro big
    obtain ⟨state,report,start,nextStep,p,q⟩ := (threshold init probe update B).mpr big
    have gap : input (sign d 1) (sign d (-1)) = 4 := by simpa using apart d 1
    exact ⟨_,_,state,report,gap.ge,start,nextStep,p,q⟩

end DeepThought.RootProbes
