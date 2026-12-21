import ClockHistoryOdd
import Mathlib
namespace DeepThought.EdgeWave
open ClockEcho ClockEcho.HistoryKernel ClockEcho.HistoryMirror ClockEcho.HistoryOdd

-- One half-cycle measured from the edited wall. At t = 2k the other edge fires.
def pulse (k i t : ℤ) : ZMod 2 :=
  if i = 0 ∨ i = 2*k+1 then 1
  else if t = 2*k then if i = 2*k then 1 else 0
  else wave k (min i (2*k+2-i)) (t+1)

set_option maxHeartbeats 3000000 in
theorem law (k i t : ℤ) (hi : 1 ≤ i) (he : i ≤ 2*k) (ht : 0 ≤ t) (hs : t < 2*k) :
    (1-pulse k i t)*(pulse k (i-1) t + pulse k (i+1) t) -
      pulse k i (t-1) = pulse k i (t+1) := by
  rcases (show i ≤ k ∨ i = k+1 ∨ i > k+1 by omega) with l|l|l
  · unfold pulse
    rw [min_eq_left (by omega : i ≤ 2*k+2-i),
        min_eq_left (by omega : i-1 ≤ 2*k+2-(i-1)),
        min_eq_left (by omega : i+1 ≤ 2*k+2-(i+1))]
    unfold wave
    split_ifs <;> first | decide | omega
  · subst i
    unfold pulse
    rw [min_eq_left (by omega : k+1 ≤ 2*k+2-(k+1)),
        min_eq_left (by omega : k+1-1 ≤ 2*k+2-(k+1-1)),
        min_eq_right (by omega : 2*k+2-(k+1+1) ≤ k+1+1)]
    unfold wave
    split_ifs <;> first | decide | omega
  · unfold pulse
    rw [min_eq_right (by omega : 2*k+2-i ≤ i),
        min_eq_right (by omega : 2*k+2-(i-1) ≤ i-1),
        min_eq_right (by omega : 2*k+2-(i+1) ≤ i+1)]
    unfold wave
    split_ifs <;> first | decide | omega

def line (p : ℤ → ℤ) := ∀ i, (p (i-1) = p i-1 ∧ p (i+1) = p i+1) ∨
    (p (i-1) = p i+1 ∧ p (i+1) = p i-1)
def rev (k : ℕ) (p : ℤ → ℤ) (i : ℤ) := p (2*k+1-i)
def ready (k : ℕ) (p : ℤ → ℤ) (s : State) :=
  wall s (p 0) ∧ wall s (p (2*k+1)) ∧ ∀ i : ℤ, 1 ≤ i → i ≤ 2*k →
    s.1 (p i) = 0 ∧ s.2 (p i) = if i = 1 then 1 else 0

variable {k : ℕ} {p : ℤ → ℤ} {s : State}

theorem trace (L : line p) (a : ready k p s) (t : ℕ) (ht : t ≤ 2*k)
    (i : ℤ) (h : 0 ≤ i) (e : i ≤ 2*k+1) :
    (run s t).1 (p i) = pulse k i (t-1) ∧ (run s t).2 (p i) = pulse k i t := by
  induction t generalizing i with
  | zero =>
    rw [show run s 0 = s from rfl]
    by_cases b : i = 0 ∨ i = 2*k+1
    · have w : wall s (p i) := b.elim (fun j => j.symm ▸ a.1) (fun j => j.symm ▸ a.2.1)
      simp [pulse,b,w.1,w.2]
    · obtain ⟨u,v⟩ := a.2.2 i (by omega) (by omega)
      rw [u,v]
      unfold pulse wave
      simp only [min_def]
      split_ifs <;> first | decide | omega
  | succ t ih =>
    by_cases b : i = 0 ∨ i = 2*k+1
    · have w : wall s (p i) := b.elim (fun j => j.symm ▸ a.1) (fun j => j.symm ▸ a.2.1)
      have z := (invariant _ _ (t+1)).mpr w
      simp [pulse,b,z.1,z.2]
    obtain ⟨u,v⟩ := ih (by omega) i h e
    rw [advance,Nat.cast_succ,add_sub_cancel_right]
    refine ⟨v,?_⟩
    change links (run s t).2 (p i) - (run s t).1 (p i) = _
    have m := (ih (by omega) (i-1) (by omega) (by omega)).2
    have n := (ih (by omega) (i+1) (by omega) (by omega)).2
    unfold links
    rw [u,v]
    have z := law k i t (by omega) (by omega) (by omega) (by omega)
    rcases L i with ⟨l,r⟩|⟨l,r⟩
    · rwa [← l,← r,m,n]
    · rw [← r,← l,m,n,add_comm (pulse _ (i+1) _)]
      exact z

theorem swap (L : line p) (a : ready k p s) :
    ready k (rev k p) (run s (2*k)) := by
  unfold ready rev
  simp only [sub_zero,sub_self]
  refine ⟨(invariant _ _ _).mpr a.2.1,(invariant _ _ _).mpr a.1,?_⟩
  intro i hi he
  obtain ⟨u,v⟩ := trace L a (2*k) le_rfl (2*k+1-i) (by omega) (by omega)
  rw [u,v]
  push_cast
  unfold pulse wave
  simp only [min_def]
  split_ifs <;> first | decide | omega

theorem active (L : line p) (a : ready k p s) (t : ℕ) (ht : 0 < t) (he : t < 2*k) :
    ∃ i : ℤ, 1 ≤ i ∧ i ≤ 2*k ∧ (run s t).1 (p i) = 1 := by
  by_cases h : (t:ℤ)%2 = 1
  · refine ⟨1,le_rfl,by omega,?_⟩
    rw [(trace L a t (by omega) 1 (by omega) (by omega)).1]
    unfold pulse wave
    simp only [min_def]
    split_ifs <;> first | decide | omega
  · refine ⟨2,by omega,by omega,?_⟩
    rw [(trace L a t (by omega) 2 (by omega) (by omega)).1]
    unfold pulse wave
    simp only [min_def]
    split_ifs <;> first | decide | omega

theorem exactReturn (L : line p) (a : ready k p s) (hk : 0 < k) :
    ready k p (run s (4*k)) ∧ ∀ t : ℕ, 0 < t → t < 4*k → ¬ ready k p (run s t) := by
  have r : line (rev k p) := by
    intro i
    unfold rev
    rw [show 2*(k:ℤ)+1-(i-1) = 2*k+1-i+1 by omega,
        show 2*(k:ℤ)+1-(i+1) = 2*k+1-i-1 by omega]
    rcases L (2*k+1-i) with ⟨u,v⟩|⟨u,v⟩
    · exact Or.inr ⟨v,u⟩
    · exact Or.inl ⟨v,u⟩
  have b := swap L a
  have add (n : ℕ) : run s (2*k+n) = run (run s (2*k)) n := by
    unfold run; rw [Nat.add_comm,Function.iterate_add_apply]
  constructor
  · have c := swap r b
    rw [show rev k (rev k p) = p from by funext i; simp [rev]] at c
    rwa [show 4*k = 2*k+2*k by omega,add]
  intro t ht he h
  rcases lt_trichotomy t (2*k) with lo|eq|hi
  · obtain ⟨i,l,u,e⟩ := active L a t ht lo
    rw [(h.2.2 i l u).1] at e
    exact zero_ne_one e
  · subst t
    have e := (b.2.2 1 le_rfl (by omega)).2
    simp only [rev,add_sub_cancel_right,ite_true] at e
    rw [(h.2.2 (2*k) (by omega) le_rfl).2,ite_eq_right (by omega)] at e
    exact zero_ne_one e
  · obtain ⟨i,l,u,e⟩ := active r b (t-2*k) (by omega) (by omega)
    rw [← add,Nat.add_sub_of_le hi.le] at e
    unfold rev at e
    rw [(h.2.2 _ (by omega) (by omega)).1] at e
    exact zero_ne_one e

noncomputable def edited (k : ℕ) : State :=
  (HistoryWorld.world.1,Function.update HistoryWorld.world.2 (HistoryOdd.sq k + 1) 1)

theorem farEdit (k : ℕ) (hk : 0 < k) :
    ready k (fun i => HistoryOdd.sq k + i) (edited k) ∧
    ∀ n : ℕ, ∀ i : ℤ, i ≤ HistoryOdd.sq k →
      matchAt (run (edited k) n) (run HistoryWorld.world n) i := by
  have a : wall (edited k) (HistoryOdd.sq k) := by
    simpa [edited,wall] using squareWall k
  have b : HistoryOdd.sq (k+1) = HistoryOdd.sq k + (2*k+1) := by
    unfold HistoryOdd.sq; push_cast; ring
  constructor
  · refine ⟨by simpa using a,?_,?_⟩
    · change wall (edited k) (HistoryOdd.sq k + (2*k+1))
      rw [← b]
      have ne : HistoryOdd.sq (k+1) ≠ HistoryOdd.sq k + 1 := by omega
      simpa [wall,edited,ne] using squareWall (k+1)
    · intro i l r
      have z := squareGap k (HistoryOdd.sq k + i) (by omega) (by omega)
      by_cases e : i = 1
      · subst i; simp [edited,z.1]
      · have ne : HistoryOdd.sq k + i ≠ HistoryOdd.sq k + 1 := by omega
        simp [edited,ne,e,z.1,z.2]
  · intro n
    apply shield _ _ _ a (squareWall k) _ n
    intro i hi
    have ne : i ≠ HistoryOdd.sq k + 1 := by omega
    simp [matchAt,edited,ne]
theorem clock (k : ℕ) (hk : 0 < k) :
    let p := fun i => HistoryOdd.sq k + i
    ready k p (run (edited k) (4*k)) ∧
      ∀ t : ℕ, 0 < t → t < 4*k → ¬ ready k p (run (edited k) t) := by
  exact exactReturn (by intro i; left; constructor <;> dsimp <;> omega) (farEdit k hk).1 hk
end DeepThought.EdgeWave
