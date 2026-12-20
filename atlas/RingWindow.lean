import RingNoise
namespace DeepThought.RingWindow
open DeepThought.RingRelax DeepThought.RingDelay DeepThought.RingBlind DeepThought.RingPack
open DeepThought.RingNoise
noncomputable section

def delta (f : Profile) : Profile := fun i => f (i+1) - f i
def block (f : Profile) := delta (flow f 3)
variable {m : ℕ} {f : Profile} {B c : ℝ}

theorem contract (b : ∀ i, |f i - c| ≤ B) (i : ℕ) :
    |block f i| ≤ 3/4 * B := by
  have e : block f i = ((f (i+4)-f i) + 2*(f (i+3)-f (i+1)))/8 := by
    simp only [block,delta,flow,step]
    ring
  rw [e,abs_le]
  constructor <;> linarith [abs_le.mp (b i),abs_le.mp (b (i+1)),
    abs_le.mp (b (i+3)),abs_le.mp (b (i+4))]

theorem commute (f : Profile) (t : ℕ) :
    flow (block f) t = delta (flow f (t+3)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [flow,ih,show t+1+3=t+3+1 by omega]
    change step (delta (flow f (t+3))) = delta (step (flow f (t+3)))
    funext i
    simp only [delta,step]
    ring

theorem bounded (b : ∀ i, |f i - c| ≤ B) (t i : ℕ) :
    |flow f t i - c| ≤ B := by
  induction t generalizing i with
  | zero => exact b i
  | succ t ih =>
    rw [flow,step,abs_le]
    constructor <;> linarith [abs_le.mp (ih i),abs_le.mp (ih (i+1))]

theorem flat (h : ∀ i, |f i - c| ≤ B)
    (fixed : ∀ i, delta f i = delta f 0) : ∀ i, f i = f 0 := by
  have e (i : ℕ) : f i = f 0 + i * delta f 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have d := fixed i
      change f (i+1)-f i = _ at d
      rw [Nat.cast_succ]
      linarith
  have base : delta f 0 = 0 := by
    by_contra ne
    obtain ⟨n,hn⟩ := exists_nat_gt (2*B / |delta f 0|)
    have gt := (div_lt_iff₀ (abs_pos.mpr ne)).mp hn
    have le : |f n - f 0| ≤ 2*B := by
      rw [abs_le]
      constructor <;> linarith [abs_le.mp (h n),abs_le.mp (h 0)]
    rw [e n,add_sub_cancel_left,abs_mul,abs_of_nonneg (Nat.cast_nonneg n)] at le
    exact gt.not_ge le
  intro i
  rw [e i,base,mul_zero,add_zero]

theorem wholeDelta (w : whole f) : whole (delta f) := by
  intro i
  obtain ⟨a,ha⟩ := w i
  obtain ⟨b,hb⟩ := w (i+1)
  exact ⟨b-a,by rw [delta,ha,hb,Int.cast_sub]; ring⟩

theorem flatten (k : ℕ)
    (b : ∀ i, |f i| ≤ B) (small : (3/4:ℝ)^k * B < 2)
    (w : whole (flow f (3*k))) : ∀ i, flow f (3*k) i = flow f (3*k) 0 := by
  induction k generalizing f B with
  | zero =>
    simp only [pow_zero,one_mul] at small
    have z (i : ℕ) : f i = 0 := by
      obtain ⟨u,hu⟩ := w i
      change f i = _ at hu
      have a := abs_lt.mp ((b i).trans_lt small)
      have p : (-1:ℝ) < u ∧ (u:ℝ) < 1 := by constructor <;> linarith
      have q : -1 < u ∧ u < 1 := by exact_mod_cast p
      rw [hu,show u = 0 by omega,Int.cast_zero,mul_zero]
    simp [flow,z]
  | succ k ih =>
    rw [show 3*(k+1) = 3*k+3 by omega] at w ⊢
    apply flat (bounded (f := f) (c := 0) (B := B) (by simpa using b) _)
    rw [← commute]
    apply ih (f := block f) (B := 3/4*B)
    · exact contract (c := 0) (by simpa using b)
    · rwa [pow_succ,mul_assoc] at small
    · rw [commute]
      exact wholeDelta w

def observed (r : ℝ) (x y g : Profile) (n : ℕ) := ∀ t ≤ n, ∀ i, ∃ z,
  fits r (phases x g t i) z ∧ fits r (phases y g t i) z

variable {r : ℝ} {x y g : Profile} {K : ℕ}

theorem finiteShadow (small : r < 1/4) {n : ℕ} (obs : observed r x y g n) :
    ∃ p, near r (diff x y) p ∧ ∀ t ≤ n, whole (flow p t) := by
  have recd (t : ℕ) (ht : t ≤ n) (i : ℕ) :
      ∃ k : ℤ, |flow (diff x y) t i - 2*k| ≤ 2*r := by
    rw [← difference x y g]
    exact (midpoint _ _).mp (obs t ht i)
  choose a ha using recd 0 (Nat.zero_le n)
  let p : Profile := fun i => 2*(a i:ℝ)
  have start : near r (diff x y) p := ha
  have inv (t : ℕ) (ht : t ≤ n) : near r (flow (diff x y) t) (flow p t) ∧ whole (flow p t) := by
    induction t with
    | zero => exact ⟨start,fun i => ⟨a i,rfl⟩⟩
    | succ t ih =>
      obtain ⟨b,w⟩ := ih (by omega)
      exact ⟨stable b,integerStep small w b (recd (t+1) ht)⟩
  exact ⟨p,start,fun t ht => (inv t ht).2⟩

theorem diameter (small : r < 1/4) (bound : ∀ i, |f i - c| ≤ 2*(K:ℝ))
    {p : Profile} (close : near r f p) (wh : whole p) (i j : ℕ) :
    |p i - p j| ≤ 4*(K:ℝ) := by
  obtain ⟨a,ha⟩ := wh i
  obtain ⟨b,hb⟩ := wh j
  have le : |(a:ℝ)-b| < 2*(K:ℝ)+1 := by
    rw [abs_lt]
    constructor <;> linarith [abs_le.mp (bound i),abs_le.mp (bound j),
      abs_le.mp (close i),abs_le.mp (close j)]
  have zi : |a-b| < 2*(K:ℤ)+1 := by exact_mod_cast le
  have ze : |a-b| ≤ 2*(K:ℤ) := by omega
  have zr : |(a:ℝ)-b| ≤ 2*(K:ℝ) := by exact_mod_cast ze
  rw [ha,hb,abs_le]
  constructor <;> linarith [abs_le.mp zr]

theorem fromDiameter (k : ℕ)
    (diam : ∀ i j, |f i - f j| ≤ 4*(K:ℝ))
    (small : (3/4:ℝ)^(k+1) * K < 1)
    (w : whole (flow f (3*(k+1)))) :
    ∀ i, flow f (3*(k+1)) i = flow f (3*(k+1)) 0 := by
  rw [show 3*(k+1) = 3*k+3 by omega] at w ⊢
  apply flat (bounded (fun i => diam i 0) _)
  rw [← commute]
  apply flatten (f := block f) k (B := 3/2*K)
  · intro i
    have e : block f i = ((f (i+4)-f i) + 2*(f (i+3)-f (i+1)))/8 := by
      simp only [block,delta,flow,step]
      ring
    rw [e,abs_le]
    constructor <;> linarith [abs_le.mp (diam (i+4) i),abs_le.mp (diam (i+3) (i+1))]
  · rw [pow_succ] at small
    linarith
  · rw [commute]
    exact wholeDelta w

theorem extend {n : ℕ} (hist : ∀ t ≤ n, whole (flow f t))
    (eq : ∀ i, flow f n i = flow f n 0) : exactPath f := by
  have stay (t : ℕ) (ht : n ≤ t) : ∀ i, flow f t i = flow f n 0 := by
    induction t,ht using Nat.le_induction with
    | base => exact eq
    | succ t _ ih =>
      intro i
      rw [flow,step,ih i,ih (i+1)]
      ring
  intro t
  rcases le_total t n with ht|ht
  · exact hist t ht
  · intro i
    rw [stay t ht i]
    exact hist n le_rfl 0

theorem window (small : r < 1/4)
    (bound : ∀ i, |diff x y i - c| ≤ 2*(K:ℝ)) (k : ℕ)
    (enough : (3/4:ℝ)^k * K < 1) :
    observed r x y g (3*k) ↔ shared r x y g := by
  refine ⟨fun obs => ?_,fun hist t _ => hist t⟩
  obtain ⟨p,b,hist⟩ := finiteShadow small obs
  have wh : whole p := hist 0 (Nat.zero_le _)
  have diam := diameter small bound b wh
  apply (shadow small x y g).mpr
  refine ⟨p,b,extend hist ?_⟩
  cases k with
  | zero =>
    simp only [pow_zero,one_mul] at enough
    have lt : K < 1 := by exact_mod_cast enough
    have z : K = 0 := by omega
    intro i
    have e := diam i 0
    simp [z] at e
    exact sub_eq_zero.mp e
  | succ k => exact fromDiameter k diam enough (hist _ le_rfl)

theorem liftTwo (b : ∀ i, |f i - c| ≤ B) (h : cyclic 2 (step f)) : cyclic 2 f := by
  intro i
  let q : Profile := fun j => f (i+2*j)
  have drift (j : ℕ) : delta q (j+1) = delta q j := by
    have u := h (i+2*j)
    have v := h (i+2*j+1)
    simp only [step] at u v
    rw [show i+2*j+1+2=i+2*j+2+1 by omega] at v
    simp only [delta,q,show i+2*(j+1+1) = i+2*j+2+2 by omega,
      show i+2*(j+1) = i+2*j+2 by omega]
    linarith
  have fixed (j : ℕ) : delta q j = delta q 0 := by
    induction j with
    | zero => rfl
    | succ j ih => exact (drift j).trans ih
  have e := flat (f := q) (c := c) (B := B) (fun j => b (i+2*j)) fixed 1
  simpa [q] using e

theorem pullback (b : ∀ i, |f i - c| ≤ B) (n : ℕ)
    (terminal : cyclic 2 (flow f n)) : cyclic 2 f := by
  induction n with
  | zero => exact terminal
  | succ n ih => exact ih (liftTwo (bounded b n) terminal)

theorem finiteRecovery (hk : 0 < K)
    (bound : ∀ i, |diff x y i - c| ≤ 2*(K:ℝ))
    (k : ℕ) (enough : (3/4:ℝ)^k * K < 1)
    (obs : observed r x y g (3*k)) (aux : extra r K x y)
    (low : r < 1/(2*((K:ℝ)+1))) : aligned r (diff x y) := by
  have kp : (1:ℝ) ≤ K := by exact_mod_cast hk
  have small : r < 1/4 := low.trans_le (one_div_le_one_div_of_le (by norm_num) (by linarith))
  obtain ⟨p,h,path⟩ := (shadow small x y g).mp ((window small bound k enough).mp obs)
  have diam := diameter small bound h (show whole p from path 0)
  cases k with
  | zero => simp only [pow_zero,one_mul] at enough; linarith
  | succ k =>
    have eq := fromDiameter k diam enough (path _)
    have two := pullback (fun i => diam i 0) (3*(k+1)) (fun i => (eq (i+2)).trans (eq i).symm)
    apply recoverShadow (by decide : 0 < 2) hk x y p two _ h path aux low
    rw [edge,abs_le]
    constructor <;> linarith [abs_le.mp (bound 0),abs_le.mp (bound 1)]

end
end DeepThought.RingWindow
