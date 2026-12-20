import RingRelax
namespace DeepThought.RingDelay
open DeepThought.RingRelax
noncomputable section

def diff (x y : Profile) : Profile := fun i => x i - y i
def edge (x y : Profile) (i : ℕ) := diff x y (i+1) - diff x y i
def same (x y : Profile) := ∀ i, ∃ k : ℤ, diff x y i = 2*k
def traceEq (x y g : Profile) (n : ℕ) :=
  ∀ t ≤ n, same (phases x g t) (phases y g t)
def grid (x y : Profile) (n : ℕ) :=
  ∀ i, ∃ k : ℤ, edge x y i = 2^(n+1)*(k : ℝ)

variable {x y : Profile} {m : ℕ}

theorem movement (x y g : Profile) (i : ℕ) :
    diff (adjust x g) (adjust y g) i = diff x y i + edge x y i / 2 := by
  simp only [edge,diff,adjust,RingRelax.residual]
  ring

theorem cycleStep (h : cyclic (2*m+1) (diff x y)) (g : Profile) :
    cyclic (2*m+1) (diff (adjust x g) (adjust y g)) := by
  intro i
  rw [movement,movement]
  unfold edge
  rw [h i,show i+(2*m+1)+1 = i+1+(2*m+1) by omega,h (i+1)]

/-- A difference between sites two apart is twice the updated edge. -/
theorem stride (x y g : Profile) (i : ℕ) :
    diff x y (i+2) - diff x y i = 2 * edge (adjust x g) (adjust y g) i := by
  unfold edge
  rw [movement,movement]
  unfold edge
  ring

theorem scale (h : cyclic (2*m+1) (diff x y)) (g : Profile) (n : ℕ) :
    grid (adjust x g) (adjust y g) n ↔ grid x y (n+1) := by
  constructor
  · intro hgrid i
    have path (j : ℕ) : ∃ k : ℤ, diff x y (i+1+2*j) - diff x y (i+1) =
        2^(n+1+1)*(k:ℝ) := by
      induction j with
      | zero => exact ⟨0,by simp⟩
      | succ j ih =>
        obtain ⟨k,hk⟩ := ih
        obtain ⟨z,hz⟩ := hgrid (i+1+2*j)
        have hs := stride x y g (i+1+2*j)
        rw [hz] at hs
        refine ⟨k+z,?_⟩
        rw [show i+1+2*(j+1) = i+1+2*j+2 by omega,Int.cast_add,pow_succ _ (n+1)]
        rw [pow_succ _ (n+1)] at hk
        linarith
    obtain ⟨k,hk⟩ := path m
    rw [show i+1+2*m = i+(2*m+1) by omega,h i] at hk
    refine ⟨-k,?_⟩
    rw [edge,Int.cast_neg]
    linarith
  · intro hgrid i
    obtain ⟨k,hk⟩ := hgrid i
    obtain ⟨z,hz⟩ := hgrid (i+1)
    have hs := stride x y g i
    unfold edge at hk hz
    rw [pow_succ _ (n+1)] at hk hz
    refine ⟨k+z,?_⟩
    rw [Int.cast_add]
    linarith

theorem restart (x g : Profile) (t : ℕ) :
    phases x g (t+1) = phases (adjust x g) g t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [phases,ih]; rfl

theorem criterion (h : cyclic (2*m+1) (diff x y)) (g : Profile) (n : ℕ) :
    traceEq x y g n ↔ same x y ∧ grid x y n := by
  induction n generalizing x y with
  | zero =>
    constructor
    · intro hist
      have s : same x y := hist 0 le_rfl
      refine ⟨s,fun i => ?_⟩
      obtain ⟨a,ha⟩ := s (i+1)
      obtain ⟨b,hb⟩ := s i
      exact ⟨a-b,by unfold edge; rw [ha,hb,Int.cast_sub]; ring⟩
    · rintro ⟨s,_⟩ t ht
      obtain rfl := Nat.eq_zero_of_le_zero ht
      exact s
  | succ n ih =>
    rw [← scale h g n]
    constructor
    · intro hist
      refine ⟨hist 0 (by omega),?_⟩
      apply ((ih (cycleStep h g)).mp ?_).2
      intro t ht
      rw [← restart,← restart]
      exact hist _ (by omega)
    · rintro ⟨s,hg⟩
      have next : same (adjust x g) (adjust y g) := by
        intro i
        obtain ⟨a,ha⟩ := s i
        obtain ⟨k,hk⟩ := (scale h g n).mp hg i
        refine ⟨a+2^n*k,?_⟩
        rw [movement,ha,hk]
        push_cast
        ring
      rintro (_|t) ht
      · exact s
      · rw [restart,restart]
        exact (ih (cycleStep h g)).mpr ⟨next,hg⟩ t (by omega)

private theorem tiny {v : ℝ} {z : ℤ} {n : ℕ} (hz : v = 2^(n+1)*(z:ℝ))
    (small : |v| < 2^(n+1)) : v = 0 := by
  rw [hz,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^(n+1))] at small
  have lt : |(z:ℝ)| < 1 := (mul_lt_mul_iff_right₀
    (by positivity : (0:ℝ) < 2^(n+1))).mp (by simpa using small)
  have zi : |z| < 1 := by exact_mod_cast lt
  rw [abs_lt] at zi
  rw [hz,show z = 0 by omega,Int.cast_zero,mul_zero]

theorem constantOffset (h : cyclic (2*m+1) (diff x y)) (g : Profile) (n : ℕ)
    (obs : traceEq x y g n) (bound : ∀ i, |edge x y i| < 2^(n+1)) :
    ∃ k : ℤ, ∀ i, diff x y i = 2*k := by
  obtain ⟨s,d⟩ := (criterion h g n).mp obs
  obtain ⟨k,hk⟩ := s 0
  refine ⟨k,fun i => ?_⟩
  induction i with
  | zero => exact hk
  | succ i ih =>
    obtain ⟨z,hz⟩ := d i
    have small := bound i
    exact (sub_eq_zero.mp (tiny hz small)).trans ih


theorem forever (h : cyclic (2*m+1) (diff x y)) (g : Profile) :
    (∀ n, traceEq x y g n) ↔ ∃ k : ℤ, ∀ i, diff x y i = 2*k := by
  constructor
  · intro all
    obtain ⟨k,hk⟩ := ((criterion h g 0).mp (all 0)).1 0
    refine ⟨k,fun i => ?_⟩
    induction i with
    | zero => exact hk
    | succ i ih =>
      obtain ⟨n,hh⟩ := exists_nat_gt |edge x y i|
      have hn : |edge x y i| < (2:ℝ)^n :=
        hh.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := n)))
      obtain ⟨z,hz⟩ := ((criterion h g n).mp (all n)).2 i
      have small : |edge x y i| < 2^(n+1) := by rw [pow_succ]; linarith [abs_nonneg (edge x y i)]
      exact (sub_eq_zero.mp (tiny hz small)).trans ih

  · rintro ⟨k,hk⟩ n
    exact (criterion h g n).mpr ⟨fun i => ⟨k,hk i⟩,fun i => ⟨0,by simp [edge,hk]⟩⟩

theorem nextSplit (h : cyclic (2*m+1) (diff x y)) (g : Profile) (n : ℕ)
    (obs : traceEq x y g n) (split : ¬ traceEq x y g (n+1)) :
    ¬ same (phases x g (n+1)) (phases y g (n+1)) ∧
      ∃ i, 2^(n+1) ≤ |edge x y i| := by
  constructor
  · intro eq
    apply split
    intro t ht
    rcases Nat.eq_or_lt_of_le ht with rfl|lt
    · exact eq
    · exact obs t (by omega)
  · by_contra! small
    obtain ⟨k,hk⟩ := constantOffset h g n obs small
    apply split
    apply (criterion h g _).mpr
    exact ⟨fun i => ⟨k,hk i⟩, fun i => ⟨0,by simp [edge,hk]⟩⟩

def bump (m : ℕ) (y : Profile) (n : ℕ) : Profile :=
  fun i => y i + if i % (2*m+1) = 0 then 2^(n+1) else 0

theorem sharp (hm : 0 < m) (y g : Profile) (n : ℕ) :
    cyclic (2*m+1) (diff (bump m y n) y) ∧ traceEq (bump m y n) y g n ∧
    ¬ same (phases (bump m y n) g (n+1)) (phases y g (n+1)) ∧
    ∀ i, |edge (bump m y n) y i| ≤ 2^(n+1) := by
  have form (i : ℕ) : diff (bump m y n) y i =
      if i % (2*m+1) = 0 then 2^(n+1) else 0 := by simp [diff,bump]
  have h : cyclic (2*m+1) (diff (bump m y n) y) := by intro i; simp [form]
  have obs : traceEq (bump m y n) y g n := by
    apply (criterion h g n).mpr
    constructor
    · intro i
      rw [form]
      split
      · exact ⟨2^n,by push_cast; ring⟩
      · exact ⟨0,by simp⟩
    · intro i
      rw [edge,form,form]
      split <;> split
      · exact ⟨0,by simp⟩
      · exact ⟨1,by simp⟩
      · exact ⟨-1,by simp⟩
      · exact ⟨0,by simp⟩
  have bad : ¬ traceEq (bump m y n) y g (n+1) := by
    intro obs'
    obtain ⟨k,hk⟩ := ((criterion h g _).mp obs').2 0
    have e : edge (bump m y n) y 0 = -(2^(n+1)) := by
      have one : 1 % (2*m+1) = 1 := Nat.mod_eq_of_lt (by omega)
      simp [edge,form,one]
    rw [e,pow_succ _ (n+1),mul_assoc] at hk
    have eq : (-1:ℝ) = 2*k :=
      mul_left_cancel₀ (by positivity : (2:ℝ)^(n+1) ≠ 0) (by simpa using hk)
    have z : (-1:ℤ) = 2*k := by exact_mod_cast eq
    omega
  refine ⟨h,obs,(nextSplit h g n obs bad).1,fun i => ?_⟩
  rw [edge,form,form]
  split <;> split <;> simp [abs_of_pos (by positivity : (0:ℝ) < 2^(n+1))]

def stripe : Profile := fun i => if i % 2 = 0 then 2 else -2

theorem evenLoss (g : Profile) (j : ℕ) :
    cyclic (2*(j+1)) stripe ∧ edge stripe (fun _ => 0) 0 = -4 ∧
    ∀ n, traceEq stripe (fun _ => 0) g n := by
  have eq : adjust stripe g = adjust (fun _ => 0) g := by
    funext i
    simp only [adjust,RingRelax.residual,stripe]
    split <;> split <;> first | omega | ring_nf
  refine ⟨?_,by norm_num [edge,diff,stripe],?_⟩
  · intro i
    unfold stripe
    split <;> split <;> first | rfl | omega
  · rintro n (_|t) _ i
    · simp only [phases,diff,stripe]
      split
      · exact ⟨1,by norm_num⟩
      · exact ⟨-1,by norm_num⟩
    · rw [restart,restart,eq]
      exact ⟨0,by simp [diff]⟩

end
end DeepThought.RingDelay
