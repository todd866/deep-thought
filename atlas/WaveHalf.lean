import OddRoots
import WavePerturbation
namespace DeepThought.WaveHalf
open ClockEcho ClockEcho.HistoryKernel ClockEcho.HistoryMirror ClockEcho.HistoryWorld
open ClockEcho.HistoryOdd DeepThought.OddSpectrum DeepThought.OddRoots
open DeepThought.WavePerturbation
noncomputable section

def agree (k : ℕ) (s v : State) := ∀ i : ℤ, i ≤ k → matchAt s v i
def completion (w s : State) := ∀ k, ∃ t, agree k s (run w t)
def HasHalf (w : State) := ∃ F : State → State,
  (∀ s, completion w s → completion w (F s)) ∧
  (∀ s, completion w s → ∀ k, ∃ j, ∀ v, completion w v → agree j s v → agree k (F s) (F v)) ∧
  (∀ s, completion w s → F (F s) = step s)

variable {w s v z : State} {k : ℕ}
theorem chain (a : agree k s v) (b : agree k v z) : agree k s z := by
  intro i hi
  exact ⟨(a i hi).1.trans (b i hi).1,(a i hi).2.trans (b i hi).2⟩

theorem sym (a : agree k s v) : agree k v s := fun i hi =>
  ⟨(a i hi).1.symm,(a i hi).2.symm⟩

theorem later (t j : ℕ) (h : k+t ≤ j) (a : agree j s v) : agree k (run s t) (run v t) :=
  fun i hi => cone _ _ _ i (fun u _ _ => a u (by omega))

theorem addRun (u : State) (a b : ℕ) : run (run u a) b = run u (a+b) := by
  unfold run; rw [Nat.add_comm a b,Function.iterate_add_apply]

theorem negative : ¬ HasHalf seed1 := by
  rintro ⟨F,p,c,h⟩
  have left (s : State) (u : completion seed1 s) (i : ℤ) (hi : i < 0) : wall s i := by
    obtain ⟨t,ht⟩ := u 0
    have a := ht i (by omega)
    have b : wall seed1 i := by
      simp [wall,seed1,world,pattern,hi.le,show i ≠ 3 by omega]
    have d := (invariant _ _ t).mpr b
    exact ⟨a.1.trans d.1,a.2.trans d.2⟩
  have inside (s : State) (u : completion seed1 s) : Lim s := by
    intro j
    obtain ⟨t,ht⟩ := u j
    refine ⟨t,?_⟩
    funext ⟨i,hi⟩
    exact Prod.ext (ht i hi.2).1 (ht i hi.2).2
  refine obstruct (completion seed1) (fun n _ => ⟨n,fun _ _ => ⟨rfl,rfl⟩⟩) inside F ?_ p h
  intro s u
  obtain ⟨j,hj⟩ := c s u 3
  refine ⟨j,fun v hv e => ?_⟩
  have a : agree j s v := by
    intro i hi
    by_cases b : i < 0
    · have l := left s u i b
      have r := left v hv i b
      exact ⟨l.1.trans r.1.symm,l.2.trans r.2.symm⟩
    exact Prod.mk.inj (congrFun e ⟨i,by constructor <;> omega⟩)
  have d := hj v hv a
  exact congrArg₂ (· + ·) (d 2 (by omega)).1 (d 3 (by omega)).1

def waitAt (k : ℕ) := (period (k+1) + 1) / 2

theorem twice (k : ℕ) : 2 * waitAt k = period (k+1) + 1 := by
  obtain ⟨j,h⟩ := oddPeriod (k+1)
  unfold waitAt; omega

theorem compatible {j : ℕ} (h : k ≤ j) : waitAt j ≡ waitAt k [MOD period (k+1)] := by
  apply Nat.ModEq.cancel_left_of_coprime (oddPeriod _).coprime_two_right
  rw [twice,twice]
  exact ((grows (Nat.succ_le_succ h)).modEq_zero_nat.trans
    (dvd_refl (period (k+1))).modEq_zero_nat.symm).add_right 1

theorem coincide (s : State) (l : completion world s) (k a b : ℕ)
    (h : a ≡ b [MOD period (k+1)]) : agree k (run s a) (run s b) := by
  obtain ⟨t,ht⟩ := l (k+a+b)
  refine chain (later a _ (by omega) ht) (chain ?_ (sym (later b _ (by omega) ht)))
  rw [addRun,addRun]
  have e := (frameCode (k+1) (t+a) (t+b)).mpr
    ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (h.add_left t))
  intro i hi
  by_cases m : i < 0
  · have u : wall world i := by simp [wall,world,pattern,m.le]
    have r := (invariant _ _ (t+a)).mpr u
    have q := (invariant _ _ (t+b)).mpr u
    exact ⟨r.1.trans q.1.symm,r.2.trans q.2.symm⟩
  have big : (k:ℤ) ≤ HistoryOdd.sq (k+1) := by unfold HistoryOdd.sq; push_cast; nlinarith
  exact Prod.mk.inj (congrFun e ⟨i,by constructor <;> omega⟩)

def half (s : State) : State :=
  (fun i => (run s (waitAt i.toNat)).1 i,fun i => (run s (waitAt i.toNat)).2 i)

theorem localStep (l : completion world s) (k : ℕ) :
    agree k (half s) (run s (waitAt k)) := by
  intro i h
  exact coincide s l i.toNat _ _ (compatible (by omega : i.toNat ≤ k)).symm i (by omega)

theorem positive : HasHalf world := by
  have keep (s : State) (l : completion world s) : completion world (half s) := by
    intro k
    obtain ⟨t,ht⟩ := l (k + waitAt k)
    exact ⟨t+waitAt k,by rw [← addRun]; exact chain (localStep l k) (later _ _ le_rfl ht)⟩
  refine ⟨half,keep,?_,?_⟩
  · intro s l k
    exact ⟨k + waitAt k, fun v hv h =>
      chain (localStep l k) (chain (later _ _ le_rfl h) (sym (localStep hv k)))⟩
  intro s l
  have a (k : ℕ) : agree k (half (half s)) (step s) := by
    refine chain (localStep (keep s l) k) (chain
      (later (waitAt k) _ le_rfl (localStep l (k + waitAt k))) ?_)
    rw [addRun]
    change agree k _ (run s 1)
    apply coincide s l
    apply ((compatible (Nat.le_add_right k (waitAt k))).add_right (waitAt k)).trans
    rw [← two_mul,twice]
    simp
  exact Prod.ext (funext fun i => (a i.toNat i (by omega)).1)
    (funext fun i => (a i.toNat i (by omega)).2)

def frozen (w : State) := ∀ i : ℤ, i < 0 → wall w i
def window (k : ℕ) (s v : State) := box (-(k:ℤ)) k s = box (-(k:ℤ)) k v
def closureOf (w s : State) := ∀ k, ∃ t, window k s (run w t)
def continuousHalf (w : State) := ∃ F : State → State,
  (∀ s, closureOf w s → closureOf w (F s)) ∧
  (∀ s, closureOf w s → ∀ k, ∃ j, ∀ v, closureOf w v → window j s v → window k (F s) (F v)) ∧
  (∀ s, closureOf w s → F (F s) = step s)

theorem orbitFrozen (h : frozen w) (n : ℕ) : frozen (run w n) :=
  fun i hi => (invariant _ _ _).mpr (h i hi)

theorem limitFrozen (h : frozen w) (l : closureOf w s) : frozen s := by
  intro i hi
  obtain ⟨n,e⟩ := l i.natAbs
  have a := Prod.mk.inj (congrFun e ⟨i,by constructor <;> omega⟩)
  have b := orbitFrozen h n i hi
  exact ⟨a.1.trans b.1,a.2.trans b.2⟩

theorem restrictWindow (e : agree k s v) : window k s v := by
  unfold window
  funext ⟨i,hi⟩
  exact Prod.ext (e i hi.2).1 (e i hi.2).2

theorem extendWindow (a : frozen s) (b : frozen v) (e : window k s v) : agree k s v := by
  intro i hi
  by_cases l : i < 0
  · exact ⟨(a i l).1.trans (b i l).1.symm,(a i l).2.trans (b i l).2.symm⟩
  exact Prod.mk.inj (congrFun e ⟨i,by constructor <;> omega⟩)

theorem sameClosure (h : frozen w) : completion w s ↔ closureOf w s := by
  constructor
  · intro l i
    obtain ⟨t,e⟩ := l i
    exact ⟨t,restrictWindow e⟩
  · intro l i
    obtain ⟨t,e⟩ := l i
    exact ⟨t,extendWindow (limitFrozen h l) (orbitFrozen h t) e⟩

theorem sameRoot (h : frozen w) : HasHalf w ↔ continuousHalf w := by
  unfold HasHalf
  simp only [sameClosure h]
  constructor
  · rintro ⟨F,b,c,d⟩
    refine ⟨F,b,?_,d⟩
    intro s a i
    obtain ⟨j,e⟩ := c s a i
    exact ⟨j,fun v l u => restrictWindow (e v l
      (extendWindow (limitFrozen h a) (limitFrozen h l) u))⟩
  · rintro ⟨F,b,c,d⟩
    refine ⟨F,b,?_,d⟩
    intro s a i
    obtain ⟨j,e⟩ := c s a i
    exact ⟨j,fun v l u => extendWindow (limitFrozen h (b _ a)) (limitFrozen h (b _ l))
      (e v l (restrictWindow u))⟩

theorem comparison : continuousHalf world ∧ ¬ continuousHalf seed1 := by
  have a : frozen world := by intro i hi; simp [wall,world,pattern,hi.le]
  have b : frozen seed1 := by
    intro i hi
    simpa [wall,seed1,show i ≠ 3 by omega] using a i hi
  exact ⟨(sameRoot a).mp positive,fun h => negative ((sameRoot b).mpr h)⟩
end
end DeepThought.WaveHalf
