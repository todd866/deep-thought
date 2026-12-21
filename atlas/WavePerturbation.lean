import ClockHistoryOdd
import Mathlib
namespace DeepThought.WavePerturbation
open ClockEcho ClockEcho.HistoryKernel ClockEcho.HistoryMirror ClockEcho.HistoryWorld
noncomputable section
def seed1 : State := (world.1,Function.update world.2 3 1)
abbrev Pair := (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)
def read (s : State) : Pair := ((s.1 2,s.1 3),(s.2 2,s.2 3))
def next (p : Pair) : Pair :=
  (p.2,((1-p.2.1)*(1+p.2.2)-p.1.1,(1-p.2.2)*(p.2.1+1)-p.1.2))
def initial : Pair := ((0,0),(0,1))
def bit (p : Pair) := p.1.1 + p.1.2

theorem edit : read world = ((0,0),(0,0)) ∧ read seed1 = initial ∧
    ∀ i : ℤ, i ≠ 3 → matchAt seed1 world i := by
  have a := HistoryOdd.squareGap 1 2 (by norm_num [HistoryOdd.sq]) (by norm_num [HistoryOdd.sq])
  have b := HistoryOdd.squareGap 1 3 (by norm_num [HistoryOdd.sq]) (by norm_num [HistoryOdd.sq])
  simp [read,seed1,initial,a.1,a.2,b.1,b.2,matchAt]
  intro i h
  simp [h]

theorem evolve (n : ℕ) : read (run seed1 n) = next^[n] initial := by
  induction n with
  | zero => exact edit.2.1
  | succ n ih =>
    have l : wall seed1 1 := by
      have w : wall world 1 := HistoryOdd.squareWall 1
      simpa [wall,seed1] using w
    have r : wall seed1 4 := by
      have w : wall world 4 := HistoryOdd.squareWall 2
      simpa [wall,seed1] using w
    have a := (invariant _ _ n).mpr l
    have b := (invariant _ _ n).mpr r
    rw [advance,Function.iterate_succ_apply',← ih]
    change (_, (links (run seed1 n).2 2 - _,links (run seed1 n).2 3 - _)) = _
    unfold links
    norm_num only
    rw [a.2,b.2]
    rfl

theorem cycle : next^[4] initial = initial ∧
    ∀ i : Fin 4, ∀ j : Fin 4, next^[i.val] initial = next^[j.val] initial → i = j := by decide

theorem parity (n : ℕ) : bit (read (run seed1 n)) = (n : ZMod 2) := by
  rw [evolve]
  have a : next^[n] initial = next^[n%4] initial := by
    have p : Function.Periodic (fun i : ℕ => next^[i] initial) 4 := by
      intro i
      simp only [Function.iterate_add_apply,cycle.1]
    exact (p.map_mod_nat n).symm
  rw [a]
  have b : ∀ i : Fin 4, bit (next^[i.val] initial) = (i.val : ZMod 2) := by decide
  exact (b ⟨n%4,by omega⟩).trans ((ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by
    change n%4%2 = n%2; omega))

def Lim (s : State) := ∀ k : ℕ, ∃ n, box 0 k s = box 0 k (run seed1 n)
def Local (F : State → State) := ∀ s, Lim s → ∃ k : ℕ, ∀ v, Lim v →
  box 0 k s = box 0 k v → bit (read (F s)) = bit (read (F v))

theorem obstruct (D : State → Prop) (live : ∀ n, D (run seed1 n))
    (inside : ∀ s, D s → Lim s) (F : State → State)
    (loc : ∀ s, D s → ∃ k : ℕ, ∀ v, D v → box 0 k s = box 0 k v →
      bit (read (F s)) = bit (read (F v)))
    (closed : ∀ s, D s → D (F s)) (root : ∀ s, D s → F (F s) = step s) : False := by
  have comm (n : ℕ) : F (run seed1 n) = run (F seed1) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [advance,← root _ (live n),root _ (closed _ (live n)),ih,advance]
  have init : D seed1 := live 0
  have img := closed _ init
  obtain ⟨k,hk⟩ := loc _ img
  obtain ⟨n,hn⟩ := inside _ img (k+3)
  have sub (j : ℕ) (hj : j ≤ k+3) : box 0 j (F seed1) = box 0 j (run seed1 n) := by
    funext ⟨i,hi⟩
    exact congrFun hn ⟨i, by change 0 ≤ i ∧ i ≤ (j : ℤ) at hi; constructor <;> omega⟩
  have a := hk _ (live n) (sub k (by omega))
  rw [root _ init,comm] at a
  have b : bit (read (run (F seed1) n)) = (n : ZMod 2) + bit (read (F seed1)) := by
    have flip (s : State) (hs : Lim s) : bit (read (step s)) = 1 + bit (read s) := by
      obtain ⟨m,hm⟩ := hs 3
      have eq (i : ℤ) (hi : 0 ≤ i ∧ i ≤ 3) : matchAt s (run seed1 m) i :=
        Prod.mk.inj (congrFun hm ⟨i,by simpa using hi⟩)
      have t := eq 2 (by omega)
      have u := eq 3 (by omega)
      have a : bit (read s) = bit (read (run seed1 m)) := congrArg₂ (· + ·) t.1 u.1
      have b : bit (read (step s)) = bit (read (run seed1 (m+1))) := by
        rw [advance]; exact congrArg₂ (· + ·) t.2 u.2
      rw [a,b,parity,parity,Nat.cast_add,Nat.cast_one,add_comm]
    suffices w : ∀ j : ℕ, bit (read (run (F seed1) j)) = (j : ZMod 2) + bit (read (F seed1)) from w n
    intro j
    induction j with
    | zero => simp [run]
    | succ j ih =>
      have live' : D (run (F seed1) j) := by rw [← comm]; exact closed _ (live j)
      rw [advance,flip _ (inside _ live'),ih,Nat.cast_succ]
      abel
  have e : bit (read (F seed1)) = (n : ZMod 2) := by
    rw [← parity]
    have q := sub 3 (by omega)
    exact congrArg₂ (· + ·) (Prod.mk.inj (congrFun q ⟨2,by decide⟩)).1
      (Prod.mk.inj (congrFun q ⟨3,by decide⟩)).1
  rw [b,e,show step seed1 = run seed1 1 from rfl,parity] at a
  have bad : ∀ i : ZMod 2, (↑(1:ℕ) : ZMod 2) ≠ i + i := by decide
  exact bad _ a
theorem noHalf (F : State → State) (loc : Local F) (closed : ∀ s, Lim s → Lim (F s))
    (root : ∀ s, Lim s → F (F s) = step s) : False :=
  obstruct Lim (fun n _ => ⟨n,rfl⟩) (fun _ h => h) F loc closed root
end
end DeepThought.WavePerturbation
