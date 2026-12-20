import PhasePacking

namespace DeepThought.PhaseThree
open DeepThought.PhasePacking
noncomputable section

def step (i : ℝ) := i = 0 ∨ |i| = 1

def separated (a b c x y z : ℝ) :=
  ∀ i j k : ℝ, step i → step j → step k →
    |a*i+b*j+c*k| ≤ 1/3 → |x*i+y*j+z*k| ≤ 1/3 → i = 0 ∧ j = 0 ∧ k = 0

variable {a b c x y z : ℝ}

theorem rotate (h : separated a b c x y z) : separated b c a y z x := by
  intro i j k hi hj hk e f
  obtain ⟨r,s,t⟩ := h k i j hk hi hj (by rwa [add_comm _ (a*k),← add_assoc] at e)
    (by rwa [add_comm _ (x*k),← add_assoc] at f)
  exact ⟨s,t,r⟩

theorem cancel (a b : ℝ) : ∃ j : ℝ, |j| = 1 ∧ |a+b*j| = abs (|a| - |b|) := by
  rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb
  · exact ⟨-1,by norm_num,by rw [abs_of_nonneg ha,abs_of_nonneg hb]; ring_nf⟩
  · exact ⟨1,by norm_num,by rw [abs_of_nonneg ha,abs_of_nonpos hb]; ring_nf⟩
  · refine ⟨1,by norm_num,?_⟩
    rw [abs_of_nonpos ha,abs_of_nonneg hb,← abs_neg (a+b*1)]; ring_nf
  · refine ⟨-1,by norm_num,?_⟩
    rw [abs_of_nonpos ha,abs_of_nonpos hb,← abs_neg (a+b*(-1))]; ring_nf

theorem pair (h : separated a b c x y z)
    (p : |a|+|b|+|c| ≤ 1) (q : |x|+|y|+|z| ≤ 1)
    (ha : 1/3 < |a|) (hb : 1/3 < |b|) : False := by
  obtain ⟨j,hj,e⟩ := cancel a b
  have small : |a+b*j|+|c| ≤ 1/3 := by
    rw [e,← le_sub_iff_add_le,abs_le]
    constructor <;> linarith
  have zero : step 0 := Or.inl rfl
  have one : step 1 := Or.inr abs_one
  have hz : 1/3 < |z| := by
    by_contra! m
    have t := (h 0 0 1 zero zero one (by simpa using (show |c| ≤ 1/3 by
      linarith [abs_nonneg (a+b*j)])) (by simpa using m)).2.2
    norm_num at t
  have hs : 1/3 < |x+y*j| := by
    by_contra! m
    have t := (h 1 j 0 one (Or.inr hj) zero
      (by simpa using (show |a+b*j| ≤ 1/3 by linarith [abs_nonneg c])) (by simpa using m)).1
    norm_num at t
  obtain ⟨k,hk,f⟩ := cancel (x+y*j) z
  have u : |x+y*j|+|z| ≤ 1 := by
    have w := abs_add_le x (y*j)
    rw [abs_mul,hj,mul_one] at w
    linarith
  have t := h 1 j k one (Or.inr hj) (Or.inr hk)
    (by rw [mul_one]; apply (abs_add_le _ _).trans; rwa [abs_mul,hk,mul_one])
    (by rw [mul_one,f,abs_le]; constructor <;> linarith)
  exact one_ne_zero t.1

theorem majority (h : separated a b c x y z)
    (p : |a|+|b|+|c| ≤ 1) (q : |x|+|y|+|z| ≤ 1) :
    ¬ ((1/3 < |a| ∧ 1/3 < |b|) ∨ (1/3 < |b| ∧ 1/3 < |c|) ∨
       (1/3 < |c| ∧ 1/3 < |a|)) := by
  rintro (⟨u,v⟩|⟨u,v⟩|⟨u,v⟩)
  · exact pair h p q u v
  · exact pair (rotate h) (by linarith) (by linarith) u v
  · exact pair (rotate (rotate h)) (by linarith) (by linarith) u v

theorem column (h : separated a b c x y z) : 1/3 < |a| ∨ 1/3 < |x| := by
  by_contra! e
  have t := h 1 0 0 (Or.inr abs_one) (Or.inl rfl) (Or.inl rfl)
    (by simpa using e.1) (by simpa using e.2)
  exact one_ne_zero t.1

theorem obstruction (p : |a|+|b|+|c| ≤ 1) (q : |x|+|y|+|z| ≤ 1) :
    ¬ separated a b c x y z := by
  intro h
  have g : separated x y z a b c := fun i j k u v w t s => h i j k u v w s t
  have r := majority h p q
  have s := majority g q p
  have i := column h
  have j := column (rotate h)
  have k := column (rotate (rotate h))
  tauto

abbrev Word := Bool × Bool × Bool
abbrev Reading := ℝ × ℝ
def row (a b c : ℝ) (u : Word) := a*sign u.1 + b*sign u.2.1 + c*sign u.2.2
def linear (a b c x y z : ℝ) (u : Word) : Reading := (row a b c u,row x y z u)

def safe (E : Word → Reading) (r : ℝ) :=
  ∀ u v, |(E u).1-(E v).1| ≤ 2*r → |(E u).2-(E v).2| ≤ 2*r → u = v

theorem rowRange : (∀ u, |row a b c u| ≤ 1) ↔ |a|+|b|+|c| ≤ 1 := by
  constructor
  · intro h
    have chooseSign (s : ℝ) : s * sign (decide (0 ≤ s)) = |s| := by
      by_cases k : 0 ≤ s
      · simp [k,sign,abs_of_nonneg k]
      · simp [k,sign,abs_of_neg (lt_of_not_ge k)]
    have t := h (decide (0 ≤ a),decide (0 ≤ b),decide (0 ≤ c))
    simp only [row,chooseSign] at t
    exact (le_abs_self _).trans t
  · intro h u
    have e (v : Bool) : |sign v| = 1 := by cases v <;> norm_num [sign]
    unfold row
    apply (abs_add_le _ _).trans
    apply (add_le_add_left (abs_add_le _ _) _).trans
    simp only [abs_mul,e,mul_one]
    exact h

theorem signs (i : ℝ) (h : step i) : ∃ s t, sign s-sign t = 2*i := by
  rcases h with e|e
  · exact ⟨true,true,by simp [e]⟩
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp e with a|a
  · exact ⟨true,false,by norm_num [a,sign]⟩
  · exact ⟨false,true,by norm_num [a,sign]⟩

theorem linearLimit (p : |a|+|b|+|c| ≤ 1) (q : |x|+|y|+|z| ≤ 1) :
    ¬safe (linear a b c x y z) (1/3) := by
  intro hs
  apply obstruction p q
  intro i j k hi hj hk e f
  obtain ⟨s,t,l⟩ := signs i hi
  obtain ⟨u,v,m⟩ := signs j hj
  obtain ⟨w,r,n⟩ := signs k hk
  have d (A B C : ℝ) (h : |A*i+B*j+C*k| ≤ 1/3) :
      |row A B C (s,u,w) - row A B C (t,v,r)| ≤ 2*(1/3) := by
    have eq : row A B C (s,u,w) - row A B C (t,v,r) = 2*(A*i+B*j+C*k) := by
      simp only [row]
      linear_combination A*l+B*m+C*n
    rw [eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  have g := hs (s,u,w) (t,v,r) (d _ _ _ e) (d _ _ _ f)
  simp only [Prod.mk.injEq] at g
  rcases g with ⟨rfl,rfl,rfl⟩
  exact ⟨by linarith,by linarith,by linarith⟩

theorem linearSafe (r : ℝ) (hr : r < 1/3) :
    safe (linear (1/3) (2/3) 0 0 0 1) r := by
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩ e f
  simp only [linear,row,zero_mul,one_mul,add_zero,zero_add] at e f
  have g : c = z := by
    cases c <;> cases z <;> first | rfl | (norm_num [sign] at f; linarith)
  have p : (a,b) = (x,y) := by
    cases a <;> cases b <;> cases x <;> cases y <;>
      first | rfl | (norm_num [sign] at e; linarith)
  simp only [Prod.mk.injEq] at p ⊢
  exact ⟨p.1,p.2,g⟩

def grid (u : Word) : ℤ × ℤ :=
  let a : ℤ := if u.1 then 1 else -1
  let b : ℤ := if u.2.1 then 1 else -1
  if u.2.2 then (if u.1 = u.2.1 then (a,0) else (0,a)) else (a,b)

def nonlinear (u : Word) : Reading := ((grid u).1,(grid u).2)

/-- The nonlinear sensor needs only pairwise products of the signs. -/
def quadratic (a b c : ℝ) : Reading :=
  ((3*a+b-a*c+b*c)/4,(a+b+a*c-3*b*c)/4)

theorem pairwise (u : Word) :
    nonlinear u = quadratic (sign u.1) (sign u.2.1) (sign u.2.2) := by
  rcases u with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> norm_num [nonlinear,grid,quadratic,sign]

theorem overlap (E : Word → Reading) (r : ℝ) (u v : Word) :
    (|(E u).1-(E v).1| ≤ 2*r ∧ |(E u).2-(E v).2| ≤ 2*r) ↔
    ∃ y : Reading, (|(E u).1-y.1| ≤ r ∧ |(E u).2-y.2| ≤ r) ∧
      (|(E v).1-y.1| ≤ r ∧ |(E v).2-y.2| ≤ r) := by
  constructor
  · intro h
    refine ⟨(((E u).1+(E v).1)/2,((E u).2+(E v).2)/2),?_⟩
    simp only [abs_le] at h ⊢
    exact ⟨⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩,
      ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩⟩
  · rintro ⟨y,h⟩
    simp only [abs_le] at h ⊢
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem nonlinearRange (u : Word) : |(nonlinear u).1| ≤ 1 ∧ |(nonlinear u).2| ≤ 1 := by
  rcases u with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> norm_num [nonlinear,grid]

theorem nonlinearSafe (r : ℝ) (h : r < 1/2) : safe nonlinear r := by
  have inj : ∀ u v : Word, grid u = grid v → u = v := by decide
  have eq (x y : ℤ) (p : |(x:ℝ)-y| ≤ 2*r) : x = y := by
    rw [abs_le] at p
    have l : x-y < 1 := by exact_mod_cast (show (x:ℝ)-y < 1 by linarith)
    have u : -1 < x-y := by exact_mod_cast (show -1 < (x:ℝ)-y by linarith)
    omega
  intro u v a b
  exact inj u v (Prod.ext (eq _ _ a) (eq _ _ b))

theorem absoluteLimit (E : Word → Reading) (h : ∀ u, |(E u).1| ≤ 1 ∧ |(E u).2| ≤ 1) :
    ¬safe E (1/2) := by
  let code := fun u => (decide (0 < (E u).1),decide (0 < (E u).2))
  have near (x y : ℝ) (a : |x| ≤ 1) (b : |y| ≤ 1)
      (e : decide (0 < x) = decide (0 < y)) : |x-y| ≤ 2*(1/2) := by
    rw [abs_le] at a b ⊢
    by_cases hx : 0 < x <;> by_cases hy : 0 < y <;> simp [hx,hy] at e <;>
      constructor <;> linarith
  intro ok
  have inj : Function.Injective code := by
    intro u v e
    exact ok u v (near _ _ (h u).1 (h v).1 (congrArg Prod.fst e))
      (near _ _ (h u).2 (h v).2 (congrArg Prod.snd e))
  have m := Fintype.card_le_of_injective code inj
  norm_num [Word] at m

end
end DeepThought.PhaseThree
