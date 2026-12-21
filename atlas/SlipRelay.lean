import SlipDrive
namespace DeepThought.SlipRelay
open Finset SlipSignal SlipDrive SlipSpread
open scoped Fin.CommRing
noncomputable section
variable {n : ℕ} [NeZero n]
abbrev RingSite (n : ℕ) := Fin (2*n)

structure Cell where
  home : ℝ
  left : ℝ
  right : ℝ
  acc : ℝ

def tick (u : RingSite n → Cell) (j : RingSite n) : Cell :=
  ⟨(u j).home,(u (j+1)).left,(u (j-1)).right,
   (u j).acc+(u j).left+(u (j-1)).right⟩

def undo (u : RingSite n → Cell) (j : RingSite n) : Cell :=
  ⟨(u j).home,(u (j-1)).left,(u (j+1)).right,
   (u j).acc-(u (j-1)).left-(u j).right⟩

theorem reversible : Function.LeftInverse (undo (n:=n)) tick ∧
    Function.RightInverse (undo (n:=n)) tick := by
  constructor <;> intro u <;> funext j <;>
    simp [undo,tick] <;> ring

def run (f : RingSite n → ℝ) : ℕ → RingSite n → Cell
  | 0 => fun i => ⟨f i,f i,f i,0⟩
  | t+1 => tick (run f t)

def cycle (n : ℕ) [NeZero n] : Equiv.Perm (RingSite n) := Equiv.addRight 1

theorem radius_one (f g : RingSite n → ℝ) : Local (cycle n) (run f) (run g) := by
  intro t j a b c
  rw [show (cycle n).symm j = j-1 by apply (cycle n).injective; rw [Equiv.apply_symm_apply]; change j = j-1+1; simp] at a
  change run f t (j+1) = run g t (j+1) at c
  simp only [run,tick,a,b,c]

theorem travel (f : RingSite n → ℝ) (t : ℕ) (j : RingSite n) :
    (run f t j).home = f j ∧ (run f t j).left = f (j+t) ∧
    (run f t j).right = f (j-t) ∧
    (run f t j).acc = ∑ k ∈ range (2*t), f (j-t+k) := by
  induction t generalizing j with
  | zero => simp [run]
  | succ t ih =>
    simp only [run,tick,(ih j).1,(ih (j+1)).2.1,(ih (j-1)).2.2.1,
      (ih j).2.2.2,(ih j).2.1,Nat.cast_succ]
    refine ⟨trivial,by congr 1; ring,by congr 1; ring,?_⟩
    rw [show 2*(t+1)=2*t+1+1 by omega,sum_range_succ,sum_range_succ']
    simp only [Nat.cast_succ,Nat.cast_mul,Nat.cast_zero,add_zero]
    rw [show j-(↑t+1)+((0+1+1)*↑t+1)=j+t by ring,show j-1-↑t=j-(↑t+1) by ring]
    have e (k : ℕ) : j-(↑t+1)+(↑k+1)=j-↑t+↑k := by ring
    simp_rw [e]
    ring

theorem gather (f : RingSite n → ℝ) (j : RingSite n) :
    (run f n j).acc = ∑ k, f k := by
  rw [(travel f n j).2.2.2,← Fin.sum_univ_eq_sum_range (fun k => f (j-n+k))]
  simpa using Equiv.sum_comp (Equiv.addLeft (j-(n : RingSite n))) f

def D (n : ℕ) := SlipSpread.count (Sites n)
def decode (n : ℕ) (u : Cell) := (D n*u.home+u.acc)/(2*D n+1)

theorem solve (f : RingSite n → ℝ) (j : RingSite n) :
    decode n (run f n j) = (D n*f j+∑ k, f k)/(2*D n+1) := by
  rw [decode,gather,(travel f n j).1]

theorem balance (h : Sites n → ℝ) :
    ∑ i, force (net n) h i = ∑ i, h i := by
  unfold force
  rw [sum_sub_distrib,← mul_sum,sum_comm (f:=fun i j => (net n).w i j*h j)]
  have e (j : Sites n) : ∑ i, (net n).w i j*h j = h j := by
    simp_rw [(net n).symm _ j]
    rw [← sum_mul,(net n).total,one_mul]
  simp_rw [e]
  ring

theorem reproduce (e : RingSite n ≃ Sites n) (h : Sites n → ℝ) (j : RingSite n) :
    decode n (run (fun i => force (net n) h (e i)) n j) = h (e j) := by
  rw [solve,Equiv.sum_comp e (force (net n) h),balance]
  have p : 0 < D n := big n
  have w (i : Sites n) (hi : i ∈ univ.erase (e j)) :
      (net n).w (e j) i*h i = 1/D n*h i := by
    simp [net,uniform,D,Ne.symm (mem_erase.mp hi).1]
  unfold force
  rw [← sum_erase_add univ _ (mem_univ (e j)),(net n).diag,zero_mul,add_zero,
    sum_congr rfl w,← mul_sum,sum_erase_eq_sub (mem_univ (e j))]
  field_simp
  ring

theorem speed_limit {A : Type} {u v : ℕ → RingSite n → A} {seed : RingSite n}
    (loc : Local (cycle n) u v) (init : ∀ j, j ≠ seed → u 0 j = v 0 j)
    (t : ℕ) (read : RingSite n → A → ℝ)
    (diff : ∀ j, read j (u t j) ≠ read j (v t j)) : n ≤ t := by
  have sub : univ ⊆ cone (cycle n) seed t := by
    intro j _
    by_contra outside
    exact diff j (congrArg (read j) (influence loc init t j outside))
  have h := (card_le_card sub).trans (capacity (cycle n) seed t)
  rw [card_univ,Fintype.card_fin] at h
  omega

def answer (f : RingSite n → ℝ) (j : RingSite n) :=
  (D n*f j+∑ k, f k)/(2*D n+1)

def pulse (i j : RingSite n) : ℝ := if j=i then 1 else 0

theorem pulse_limit {A : Type} {u v : ℕ → RingSite n → A} {seed : RingSite n}
    (loc : Local (cycle n) u v) (init : ∀ j, j ≠ seed → u 0 j = v 0 j)
    (t : ℕ) (read : RingSite n → A → ℝ) {ε : ℝ} (fine : 2*ε < 1/(2*D n+1))
    (on : ∀ j, |read j (u t j)-answer (pulse seed) j| ≤ ε)
    (off : ∀ j, |read j (v t j)| ≤ ε) : n ≤ t := by
  apply speed_limit loc init t read
  intro j same
  have p : 0 < D n := big n
  have a : 1/(2*D n+1) ≤ answer (pulse seed) j := by
    unfold answer
    rw [show ∑ k, pulse seed k = 1 by simp [pulse]]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact le_add_of_nonneg_left (mul_nonneg p.le (by unfold pulse; split <;> norm_num))
  have l := (abs_le.mp (on j)).1
  rw [same] at l
  linarith [(abs_le.mp (off j)).2]

theorem switch (e : RingSite n ≃ Sites n) {a b : ℝ}
    (hn : 2 ≤ n) (ha : 0 ≤ a) (hb : a < 3*b) :
    ∃ γ : Path (SlipGate.center (SlipSwitch.start n)) (SlipGate.center (SlipSwitch.finish n)),
      ∀ t, γ t ∈ safe n a b ∧
      ∀ j, decode n (run (fun i => force (net n) (signal (γ t)) (e i)) n j) =
        signal (γ t) (e j) := by
  obtain ⟨γ,hγ⟩ := switch_two hn ha hb
  exact ⟨γ,fun t => ⟨hγ t,reproduce e _⟩⟩

theorem reset (f : RingSite n → ℝ) (t : ℕ) :
    undo^[t] (run f t) = run f 0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply,show run f (t+1) = tick (run f t) from rfl,reversible.1,ih]
def guess (n : ℕ) (x : ℝ) := (D n*x+1/2)/(2*D n+1)

theorem zero_ticks (f : RingSite n → ℝ) (j : RingSite n)
    (budget : (∑ i, f i) ∈ Set.Icc (0:ℝ) 1) :
    |guess n (f j)-answer f j| ≤ (1/(2*D n+1))/2 := by
  have p : 0 < D n := big n
  obtain ⟨lo,hi⟩ := budget
  unfold guess answer
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*D n+1),
    show 1/(2*D n+1)/2 = (1/2)/(2*D n+1) by ring]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (by positivity)
end
end DeepThought.SlipRelay
