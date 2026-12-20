import RingDelay
namespace DeepThought.RingBlind
open DeepThought.RingRelax DeepThought.RingDelay Finset
noncomputable section
variable {m : ℕ} {x y f : Profile}

/-- On a finite ring a two-periodic result has a two-periodic predecessor. -/
theorem backward (hm : 0 < m) (h : cyclic m f) (two : cyclic 2 (step f)) :
    cyclic 2 f := by
  intro i
  have drift (j : ℕ) : f (j+2+2) - f (j+2) = f (j+2) - f j := by
    have a := two j
    have b := two (j+1)
    unfold step at a b
    rw [show j+1+2 = j+2+1 by omega] at b
    linarith
  have path (k : ℕ) : f (i+2*k) = f i + k * (f (i+2) - f i) ∧
      f (i+2*k+2) - f (i+2*k) = f (i+2) - f i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show i+2*(k+1) = i+2*k+2 by omega,Nat.cast_succ]
      exact ⟨by linarith [ih.1,ih.2], (drift _).trans ih.2⟩
  have z := (path m).1
  rw [show i+2*m = i+m+m by omega,h (i+m),h i] at z
  have p : (0:ℝ) < m := by exact_mod_cast hm
  exact sub_eq_zero.mp (mul_left_cancel₀ p.ne' (by linarith : (m:ℝ)*(f (i+2)-f i) = m*0))

def offset (x y : Profile) (c : ℝ) : Profile := fun i => diff x y i - c

theorem evolve (x y g : Profile) (c : ℝ) :
    offset (adjust x g) (adjust y g) c = step (offset x y c) := by
  funext i
  simp only [offset,step,movement,edge]
  ring

theorem preserve (h : cyclic m (diff x y)) (g : Profile) :
    cyclic m (diff (adjust x g) (adjust y g)) := by
  intro i
  rw [movement,movement]
  unfold edge
  rw [show i+m+1 = i+1+m by omega,h i,h (i+1)]

theorem lost (hm : 0 < m) (h : cyclic m (diff x y)) (g : Profile)
    (no : ¬ cyclic 2 (diff x y)) :
    ¬ cyclic 2 (diff (adjust x g) (adjust y g)) := by
  intro t
  apply no
  apply backward hm h
  have e : diff (adjust x g) (adjust y g) = step (diff x y) := by
    funext i
    rw [movement,step,edge]
    ring
  rwa [← e]

theorem descent (hm : 0 < m) (h : cyclic m (diff x y)) (g : Profile)
    (no : ¬ cyclic 2 (diff x y)) (a : same x y) (b : same (adjust x g) (adjust y g))
    (c : ℝ) :
    energy m (offset (adjust x g) (adjust y g) c) + 4 ≤ energy m (offset x y c) := by
  have ho : cyclic m (offset x y c) := by intro i; simp only [offset,h i]
  have nz : ∃ i, edge x y i ≠ 0 := by
    by_contra! z
    apply no
    intro i
    exact (sub_eq_zero.mp (z (i+1))).trans (sub_eq_zero.mp (z i))
  obtain ⟨i,ne⟩ := nz
  obtain ⟨u,hu⟩ := a i
  obtain ⟨v,hv⟩ := b i
  rw [movement] at hv
  have mag : 16 ≤ (edge x y i)^2 := by
    rcases lt_trichotomy u v with lt|eq|gt
    · have q : (u:ℝ)+1 ≤ v := by exact_mod_cast lt
      nlinarith
    · subst v; exfalso; apply ne; linarith
    · have q : (v:ℝ)+1 ≤ u := by exact_mod_cast gt
      nlinarith
  let f := offset x y c
  have hf : cyclic m f := ho
  have s := RingRelax.shift (m := m) (f := fun j => (f (j+1)-f j)^2)
    (by intro j; dsimp; rw [show j+m+1=j+1+m by omega,hf j,hf (j+1)]) i
  have le := single_le_sum (f := fun j => (f (i+j+1)-f (i+j))^2)
    (fun _ _ => sq_nonneg _) (show 0 ∈ range m from mem_range.mpr hm)
  rw [s] at le
  simp only [Nat.add_zero] at le
  have e : f (i+1) - f i = edge x y i := by unfold f offset edge; ring
  rw [e] at le
  change _ ≤ rough m (offset x y c) at le
  rw [evolve]
  linarith [RingRelax.drop ho]

theorem budget (hm : 0 < m) (h : cyclic m (diff x y)) (g : Profile)
    (no : ¬ cyclic 2 (diff x y)) (c : ℝ) (n : ℕ) (obs : traceEq x y g n) :
    4 * n ≤ energy m (offset x y c) := by
  induction n generalizing x y with
  | zero => simp only [Nat.cast_zero,mul_zero]; unfold energy total; positivity
  | succ n ih =>
    have tail : traceEq (adjust x g) (adjust y g) g n := by
      intro t ht
      rw [← restart,← restart]
      exact obs _ (by omega)
    have b := ih (preserve h g) (lost hm h g no) tail
    have d := descent hm h g no (obs 0 (by omega)) (tail 0 (by omega)) c
    rw [Nat.cast_succ]
    linarith

theorem vanish (two : cyclic 2 (diff x y)) (g : Profile) :
    ∀ i, diff (adjust x g) (adjust y g) i = diff (adjust x g) (adjust y g) 0 := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    have s := RingDelay.stride x y g i
    rw [two i] at s
    unfold edge at s
    linarith

theorem common (g : Profile) (k : ℤ) (hk : ∀ i, diff x y i = 2*k) (t : ℕ) :
    ∀ i, diff (phases x g t) (phases y g t) i = 2*k := by
  induction t with
  | zero => exact hk
  | succ t ih =>
    intro i
    rw [phases,phases,movement,edge,ih i,ih (i+1)]
    ring

theorem invisible (g : Profile) (two : cyclic 2 (diff x y))
    (first : traceEq x y g 1) : ∀ n, traceEq x y g n := by
  have s : same (adjust x g) (adjust y g) := first 1 le_rfl
  obtain ⟨k,hk⟩ := s 0
  have a (i : ℕ) := (vanish two g i).trans hk
  rintro n (_|t) _
  · exact first 0 (by decide)
  · rw [restart,restart]
    exact fun i => ⟨k,common g k a t i⟩

theorem classify (hm : 0 < m) (h : cyclic m (diff x y)) (g : Profile) :
    (∀ n, traceEq x y g n) ↔ cyclic 2 (diff x y) ∧ traceEq x y g 1 := by
  refine ⟨fun all => ⟨?_,all 1⟩,fun p => invisible g p.1 p.2⟩
  by_contra no
  obtain ⟨n,hn⟩ := exists_nat_gt (energy m (offset x y 0) / 4)
  linarith [budget hm h g no 0 n (all n)]

theorem cutoff (hm : 0 < m) (h : cyclic m (diff x y)) (g : Profile)
    (c : ℝ) (n : ℕ) (long : energy m (offset x y c) < 4*n)
    (obs : traceEq x y g n) : ∀ t, traceEq x y g t := by
  have pos : 0 ≤ energy m (offset x y c) := by unfold energy total; positivity
  have one : 1 ≤ n := by
    by_contra! b
    rw [show n = 0 by omega,Nat.cast_zero] at long
    linarith
  apply invisible g _ (fun t ht => obs t (ht.trans one))
  exact of_not_not (fun no => (budget hm h g no c n obs).not_gt long)

theorem stripeStep (i : ℕ) : stripe (i+1) = -stripe i := by
  unfold stripe
  split <;> split <;> first | omega | norm_num

def probe (x : Profile) (a : ℝ) := x 0 + a * (x 1 - x 0)
def seesSame (x y : Profile) (a : ℝ) := ∃ k : ℤ, probe x a - probe y a = 2*k

theorem resolve (hm : 0 < m) (h : cyclic m (diff x y)) (g : Profile)
    (history : ∀ n, traceEq x y g n) {a : ℝ} (irr : Irrational a)
    (readout : seesSame x y a) : ∃ k : ℤ, ∀ i, diff x y i = 2*k := by
  have two := ((classify hm h g).mp history).1
  have s : same x y := history 0 0 le_rfl
  obtain ⟨u,hu⟩ := s 0
  obtain ⟨v,hv⟩ := s 1
  obtain ⟨k,hk⟩ := readout
  have eq : u = v := by
    by_contra ne
    apply (irr.mul_intCast (sub_ne_zero.mpr (Ne.symm ne))).ne_int (k-u)
    unfold probe at hk
    unfold diff at hu hv
    push_cast
    linarith [congrArg (fun z : ℝ => a*z) hu,congrArg (fun z : ℝ => a*z) hv]
  subst v
  refine ⟨u,fun i => ?_⟩
  have pair (j : ℕ) : diff x y j = 2*u ∧ diff x y (j+1) = 2*u := by
    induction j with
    | zero => exact ⟨hu,hv⟩
    | succ j ih => exact ⟨ih.2,(two j).trans ih.1⟩
  exact (pair i).1

def alt (q : ℤ) : Profile := fun i => stripe i * q

theorem rationalBlind (p q : ℤ) (hq : q ≠ 0) (g : Profile) (j : ℕ) :
    cyclic (2*(j+1)) (alt q) ∧
    (∀ n, traceEq (alt q) (fun _ => 0) g n) ∧
    seesSame (alt q) (fun _ => 0) (p / (q:ℝ)) ∧ alt q 0 ≠ alt q 1 := by
  have e : adjust (alt q) g = adjust (fun _ => 0) g := by
    funext i
    simp only [adjust, RingRelax.residual,alt,stripeStep]
    ring
  have nq : (q:ℝ) ≠ 0 := by exact_mod_cast hq
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    unfold alt
    rw [(evenLoss g j).1 i]
  · rintro n (_|t) _ i
    · simp only [phases,diff,alt,stripe]
      split
      · exact ⟨q,by ring⟩
      · exact ⟨-q,by push_cast; ring⟩
    · rw [restart,restart,e]
      exact ⟨0,by simp [diff]⟩
  · refine ⟨q-2*p,?_⟩
    norm_num [probe,alt,stripe]
    field_simp
    ring
  · norm_num [alt,stripe]
    intro h
    apply nq
    linarith

/-- A bounded pairwise discrepancy permits a rational probe with noise margin. -/
theorem boundedProbe (hm : 0 < m) (h : cyclic m (diff x y)) (g : Profile)
    (history : ∀ n, traceEq x y g n) (K : ℕ)
    (bound : |edge x y 0| ≤ 4*(K:ℝ))
    (close : ∃ k : ℤ, |probe x (1/(2*((K:ℝ)+1))) - probe y (1/(2*((K:ℝ)+1))) -
      2*k| < 2/((K:ℝ)+1)) : ∃ u : ℤ, ∀ i, diff x y i = 2*u := by
  have two := ((classify hm h g).mp history).1
  have s : same x y := history 0 0 le_rfl
  have next : same (adjust x g) (adjust y g) := history 1 1 le_rfl
  obtain ⟨u,hu⟩ := s 0
  obtain ⟨v,hv⟩ := next 0
  rw [movement,hu] at hv
  obtain ⟨k,hk⟩ := close
  let a : ℝ := 1/(2*((K:ℝ)+1))
  have id : probe x a - probe y a = 2*u + a * edge x y 0 := by
    rw [← hu]
    unfold probe edge diff
    ring
  rw [id] at hk
  have hp : 0 < (K:ℝ)+1 := by positivity
  have prod : ((K:ℝ)+1) * a = 1/2 := by unfold a; field_simp
  have sm := (lt_div_iff₀ hp).mp hk
  rw [mul_comm,← abs_of_pos hp,← abs_mul] at sm
  have eq : ((K:ℝ)+1) * (2*u + a * edge x y 0 - 2*k) =
      2 * ((((K:ℤ)+1)*(u-k)+(v-u) : ℤ) : ℝ) := by
    push_cast
    linarith [congrArg (fun z => z * edge x y 0) prod]
  rw [eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at sm
  have z : |((K:ℤ)+1)*(u-k)+(v-u)| < 1 := by
    have z' : |((((K:ℤ)+1)*(u-k)+(v-u) : ℤ) : ℝ)| < 1 := by linarith
    exact_mod_cast z'
  rw [abs_lt] at z
  have small : |v-u| ≤ (K:ℤ) := by
    have b : |((v:ℝ)-u)| ≤ K := by
      rw [abs_le] at bound ⊢
      constructor <;> linarith
    exact_mod_cast b
  rw [abs_le] at small
  have e : u = k := by
    rcases lt_trichotomy u k with l|l|l
    · nlinarith
    · exact l
    · nlinarith
  subst k
  have vu : v = u := by simp at z; omega
  subst v
  have first : diff x y 1 = 2*u := by unfold edge at hv; linarith
  refine ⟨u,fun i => ?_⟩
  have pair (j : ℕ) : diff x y j = 2*u ∧ diff x y (j+1) = 2*u := by
    induction j with
    | zero => exact ⟨hu,first⟩
    | succ j ih => exact ⟨ih.2,(two j).trans ih.1⟩
  exact (pair i).1

end
end DeepThought.RingBlind
