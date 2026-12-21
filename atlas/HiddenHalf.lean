import WaveHalf
import EdgeWave
namespace DeepThought.HiddenHalf
open ClockEcho ClockEcho.HistoryKernel ClockEcho.HistoryMirror ClockEcho.HistoryWorld
open DeepThought.WaveHalf DeepThought.EdgeWave

-- The locality radius can depend on the point and the requested depth.
theorem doubled (s : State) (j : ℕ) (w : wall s j) (a : HasHalf s) :
    ∃ n : ℕ, agree j (step s) (run s (n+n)) := by
  obtain ⟨F,keep,loc,root⟩ := a
  have live (n : ℕ) : completion s (run s n) := fun _ => ⟨n,fun _ _ => ⟨rfl,rfl⟩⟩
  have comm (n : ℕ) : F (run s n) = run (F s) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [advance,← root _ (live n),root _ (keep _ (live n)),ih,advance]
  have init : completion s s := live 0
  have img := keep _ init
  obtain ⟨k,hk⟩ := loc _ img j
  obtain ⟨n,hn⟩ := img (k+j)
  have e := hk _ (live n) (fun i hi => hn i (by omega))
  rw [root _ init, comm] at e
  have wn := (invariant _ _ n).mpr w
  have wf : wall (F s) j := by
    have m := hn j (by omega)
    exact ⟨m.1.trans wn.1,m.2.trans wn.2⟩
  refine ⟨n,chain e ?_⟩
  rw [← addRun]
  exact shield _ _ _ wf wn (fun i hi => hn i (by omega)) n

theorem evenReturn {k : ℕ} (hk : 0 < k) {p : ℤ → ℤ} (L : line p)
    (t : ℕ) (s : State) (a : ready k p s) (b : ready k p (run s t)) : t % 2 = 0 := by
  induction t using Nat.strong_induction_on generalizing s with
  | ind t ih =>
    by_cases small : t < 4*k
    · by_cases z : t = 0
      · omega
      exact False.elim ((exactReturn L a hk).2 t (by omega) small b)
    have e := (exactReturn L a hk).1
    have r : ready k p (run (run s (4*k)) (t-4*k)) := by
      rw [addRun,Nat.add_sub_of_le (by omega)]
      exact b
    have := ih (t-4*k) (by omega) _ e r
    omega

theorem obstruction {k : ℕ} (hk : 0 < k) {p : ℤ → ℤ} (L : line p)
    (j : ℕ) (endpt : p (2*k+1) = j) (inside : ∀ i : ℤ, 0 ≤ i → i ≤ 2*k+1 → p i ≤ j)
    (s : State) (a : ready k p s) : ¬ HasHalf s := by
  intro h
  have w := a.2.1
  rw [endpt] at w
  obtain ⟨n,e⟩ := doubled s j w h
  have l := (invariant s j 1).mpr w
  have r := (invariant s j (n+n)).mpr w
  have m : agree j (run s (4*k)) (run s (n+n+(4*k-1))) := by
    have z := shield _ _ _ l r (fun i hi => e i hi.le) (4*k-1)
    rw [addRun,addRun,show 1+(4*k-1) = 4*k by omega] at z
    exact z
  have c := (exactReturn L a hk).1
  have d : ready k p (run s (n+n+(4*k-1))) := by
    have eq (i : ℤ) (lo : 0 ≤ i) (hi : i ≤ 2*k+1) := m (p i) (inside i lo hi)
    have u := eq 0 le_rfl (by omega)
    have v := eq (2*k+1) (by omega) le_rfl
    refine ⟨⟨u.1.symm.trans c.1.1,u.2.symm.trans c.1.2⟩,
      ⟨v.1.symm.trans c.2.1.1,v.2.symm.trans c.2.1.2⟩,?_⟩
    intro i lo hi
    have f := eq i (by omega) (by omega)
    exact ⟨f.1.symm.trans (c.2.2 i lo hi).1,f.2.symm.trans (c.2.2 i lo hi).2⟩
  have := evenReturn hk L _ _ a d
  omega

theorem distant (k : ℕ) (hk : 0 < k) : ¬ continuousHalf (edited k) := by
  have f : frozen (edited k) := by
    intro i hi
    have b : 0 ≤ HistoryOdd.sq k := by unfold HistoryOdd.sq; positivity
    simp [wall,edited,world,pattern,hi.le,show i ≠ HistoryOdd.sq k + 1 by omega]
  rw [← sameRoot f]
  apply obstruction hk (p := fun i => HistoryOdd.sq k + i) _ (k*k+2*k+1) _ _ _ (farEdit k hk).1
  · intro i; left; constructor <;> dsimp <;> omega
  · unfold HistoryOdd.sq; push_cast; ring
  · intro i lo hi
    unfold HistoryOdd.sq; push_cast; omega

theorem blind (r : ℕ) :
    continuousHalf world ∧ ∃ k : ℕ, 0 < k ∧ r < k*k ∧ ¬ continuousHalf (edited k) ∧
      ∀ t : ℕ, window r (run world t) (run (edited k) t) := by
  let k := r+1
  have h : 0 < k := by omega
  have a : r < k*k := by unfold k; nlinarith
  refine ⟨comparison.1,k,h,a,distant k h,fun t => restrictWindow (sym ?_)⟩
  intro i hi
  apply (farEdit k h).2 t
  unfold HistoryOdd.sq
  omega
end DeepThought.HiddenHalf
