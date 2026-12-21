import ControlRecurrence
namespace DeepThought.ControlLearning
open DeepThought.ControlReplay DeepThought.ControlRecurrence

def phase (i p start : Nat) := i%p + p*(start/p+1)

theorem phaseBounds (i p start : Nat) (hp : 0 < p) :
    start ≤ phase i p start ∧ phase i p start < start + 2*p ∧
    phase i p start % p = i%p := by
  unfold phase
  refine ⟨?_,?_,by rw [Nat.add_mul_mod_self_left,Nat.mod_mod]⟩ <;>
    rw [Nat.mul_add,Nat.mul_one] <;>
    have := Nat.mod_add_div start p <;>
    have := Nat.mod_lt start hp <;>
    have := Nat.mod_lt i hp <;> omega

def base (n : Nat) := n*n
def probe (y : Stream) (i n p : Nat) :=
  y (phase i p (base n * base n)) ^^ y (phase i p ((base n+1)*(base n+1)))

-- Candidate periods are indexed from zero, so row r means period r+1.
def learn (y : Stream) (i n : Nat) : Bool :=
  (List.range n).any fun r =>
    (List.range n).all fun s => probe y i n ((r+1)*(s+1))

def Clean (y m h : Stream) (n : Nat) :=
  ∀ j, base n * base n ≤ j → j < (base n+2)*(base n+2) →
    y j = mix m squares h j

def Repeats (m h : Stream) (i p : Nat) :=
  ∀ j, j%p = i%p → m j = m i ∧ h j = h i

private theorem sample {y m h : Stream} {n i p q : Nat}
    (clean : Clean y m h n) (rep : Repeats m h i p)
    (d : p ∣ q) (pos : 0 < q) (bound : q ≤ base n) :
    probe y i n q = m i := by
  have point (k : Nat) (lo : base n ≤ k) (hi : k ≤ base n+1) :
      y (phase i q (k*k)) = (h i ^^ (m i && decide (k%2 = 1))) := by
    obtain ⟨a,b,c⟩ := phaseBounds i q (k*k) pos
    have top : phase i q (k*k) < (k+1)*(k+1) := by
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]; omega
    have e : phase i q (k*k) % p = i%p := by
      rw [← Nat.mod_mod_of_dvd (phase i q (k*k)) d,c,Nat.mod_mod_of_dvd i d]
    obtain ⟨u,v⟩ := rep _ e
    rw [clean _ (Nat.le_trans (Nat.mul_le_mul lo lo) a)
      (Nat.lt_of_lt_of_le top (Nat.mul_le_mul (by omega) (by omega)))]
    unfold mix squares
    rw [u,v,root a top]
  unfold probe
  rw [point (base n) (by omega) (by omega),point (base n+1) (by omega) (by omega)]
  by_cases e : base n % 2 = 1
  · have f : (base n+1)%2 ≠ 1 := by omega
    rw [decide_eq_true e,decide_eq_false f]
    cases h i <;> cases m i <;> decide
  · have f : (base n+1)%2 = 1 := by omega
    rw [decide_eq_false e,decide_eq_true f]
    cases h i <;> cases m i <;> decide

theorem correctWindow {y m h : Stream} {n i p : Nat}
    (clean : Clean y m h n) (rep : Repeats m h i p)
    (hp : 0 < p) (hn : p ≤ n) : learn y i n = m i := by
  have e : learn y i n = true ↔ m i = true := by
    unfold learn
    rw [List.any_eq_true]
    constructor
    · rintro ⟨r,hr,yes⟩
      have v := List.all_eq_true.mp yes (p-1) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel hp] at v
      have u := List.mem_range.mp hr
      rw [sample clean rep (Nat.dvd_mul_left p (r+1))
        (Nat.mul_pos (by omega) hp) (Nat.mul_le_mul (by omega) hn)] at v
      exact v
    · intro hit
      refine ⟨p-1,List.mem_range.mpr (by omega),List.all_eq_true.mpr ?_⟩
      intro s hs
      have u := List.mem_range.mp hs
      rw [Nat.sub_add_cancel hp,sample clean rep (Nat.dvd_mul_right p (s+1))
        (Nat.mul_pos hp (by omega)) (Nat.mul_le_mul hn (by omega)),hit]
  revert e
  cases learn y i n <;> cases m i <;> decide

theorem stabilises (y m h : Stream) (hm : Local m) (hh : Local h)
    (noise : ∃ B, ∀ j, B ≤ j → y j = mix m squares h j) (i : Nat) :
    ∃ N, ∀ n, N ≤ n → learn y i n = m i := by
  obtain ⟨B,hB⟩ := noise
  obtain ⟨p,hp,rep⟩ := common (hm i) (hh i)
  refine ⟨max B p,fun n hn => correctWindow ?_ rep hp (by omega)⟩
  intro j lo _
  have sq (k : Nat) (pos : 0 < k) : k ≤ k*k := by
    simpa using Nat.mul_le_mul_left k pos
  have s := sq n (by omega)
  have t := sq (base n) (by unfold base; omega)
  apply hB
  unfold base at *
  omega

-- The input contains exactly two adjacent square blocks.
def readBlock (y : Stream) (n : Nat) : Fin ((base n+2)*(base n+2) - base n*base n) → Bool :=
  fun j => y (base n*base n + j.val)

def estimate (n i : Nat) (block : Fin ((base n+2)*(base n+2) - base n*base n) → Bool) :=
  learn (fun j => if e : j - base n * base n < (base n+2)*(base n+2) - base n*base n
                  then block ⟨j - base n * base n,e⟩ else false) i n

theorem finiteRecovery {y m h : Stream} {n i p : Nat}
    (clean : Clean y m h n) (rep : Repeats m h i p)
    (hp : 0 < p) (hn : p ≤ n) : estimate n i (readBlock y n) = m i := by
  apply correctWindow _ rep hp hn
  intro j lo hi
  have e : j - base n * base n < (base n+2)*(base n+2) - base n*base n := by omega
  simp only [dif_pos e,readBlock,Nat.add_sub_of_le lo]
  exact clean j lo hi

theorem canBeWrong (y : Stream) (n i : Nat) :
    ∃ m h, Local m ∧ Local h ∧ readBlock (mix m squares h) n = readBlock y n ∧
      estimate n i (readBlock y n) ≠ m i := by
  let b := estimate n i (readBlock y n)
  obtain ⟨m,h,hm,hh,e⟩ := finiteAmbiguity ((base n+2)*(base n+2)+i+1)
    squares y (fun _ => !b)
  refine ⟨m,h,hm,hh,?_,?_⟩
  · funext j
    exact (e (base n*base n+j.val) (by have := j.isLt; omega)).1
  · rw [(e i (by omega)).2]
    change b ≠ !b
    cases b <;> decide
end DeepThought.ControlLearning
