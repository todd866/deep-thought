import ClockHistoryOdd
import Mathlib
namespace DeepThought.OddSpectrum
open ClockEcho ClockEcho.HistoryMirror ClockEcho.HistoryWorld ClockEcho.HistoryOdd

abbrev Frame (k : ℕ) := Set.Icc (0:ℤ) (HistoryOdd.sq k) → ZMod 2 × ZMod 2
noncomputable def frame (k t : ℕ) : Frame k := box 0 (HistoryOdd.sq k) (run world t)

theorem rewind (k t u : ℕ) (h : frame k (t+1) = frame k (u+1)) :
    frame k t = frame k u := by
  have back (n : ℕ) : step.symm (run world (n+1)) = run world n := by rw [advance]; simp
  have wallEq (i : ℤ) (w : wall world i) :
      (run world t).1 i = (run world u).1 i ∧ (run world t).2 i = (run world u).2 i := by
    have a := (invariant world i t).mpr w
    have b := (invariant world i u).mpr w
    exact ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩
  funext ⟨i,hi⟩
  change 0 ≤ i ∧ i ≤ HistoryOdd.sq k at hi
  change ((run world t).1 i, (run world t).2 i) = ((run world u).1 i, (run world u).2 i)
  by_cases l : i = 0
  · subst i
    exact Prod.ext (wallEq 0 (squareWall 0)).1 (wallEq 0 (squareWall 0)).2
  by_cases r : i = HistoryOdd.sq k
  · subst i
    exact Prod.ext (wallEq _ (squareWall k)).1 (wallEq _ (squareWall k)).2
  have atSite (j : ℤ) (hj : 0 ≤ j ∧ j ≤ HistoryOdd.sq k) :
      matchAt (run world (t+1)) (run world (u+1)) j := Prod.mk.inj (congrFun h ⟨j,hj⟩)
  have a := atSite (i-1) (by omega)
  have b := atSite i hi
  have c := atSite (i+1) (by omega)
  rw [← back t, ← back u]
  refine Prod.ext ?_ b.1
  change links (run world (t+1)).1 i - (run world (t+1)).2 i =
    links (run world (u+1)).1 i - (run world (u+1)).2 i
  unfold links
  rw [a.1,b.1,c.1,b.2]

theorem exactGap (k t p : ℕ) : frame k (t+p) = frame k t ↔ period k ∣ p := by
  refine ⟨?_,fun hp => ((oscillation k).2 p).mpr hp t⟩
  induction t with
  | zero => simpa [frame,run] using (prefixPeriod k p).mp
  | succ t ih =>
    rw [show t+1+p = t+p+1 by omega]
    exact fun h => ih (rewind k _ _ h)

variable {Y : Type}
def Reads {A : Type} (o : ℕ → A) (g : ℕ → Y) := ∃ d : A → Y, ∀ t, d (o t) = g t
noncomputable def movie (k t j : ℕ) := frame k (t+j)

theorem movieLaw (k : ℕ) (g : ℕ → Y) (h : Reads (movie k) g) :
    ∀ t p, period k ∣ p → g (t+p) = g t := by
  obtain ⟨d,hd⟩ := h
  intro t p hp
  rw [← hd,← hd t]
  apply congrArg d
  funext j
  unfold movie
  rw [add_right_comm]
  exact (exactGap k _ p).mpr hp

theorem single (k : ℕ) (g : ℕ → Y) (h : ∀ t p, period k ∣ p → g (t+p) = g t) :
    Reads (frame k) g := by
  classical
  have eq (a b : ℕ) (le : a ≤ b) (e : frame k a = frame k b) : g b = g a := by
    obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le le
    exact h a p ((exactGap k a p).mp e.symm)
  refine ⟨fun x => if hx : ∃ t, frame k t = x then g hx.choose else g 0,fun t => ?_⟩
  have hx : ∃ s, frame k s = frame k t := ⟨t,rfl⟩
  simp only [dite_eq_left hx]
  rcases le_total t hx.choose with a|a
  · exact eq _ _ a hx.choose_spec.symm
  · exact (eq _ _ a hx.choose_spec).symm

theorem collapse (k : ℕ) (g : ℕ → Y) : Reads (movie k) g ↔ Reads (frame k) g := by
  refine ⟨fun h => single k g (movieLaw k g h),?_⟩
  rintro ⟨d,hd⟩
  exact ⟨fun m => d (m 0),hd⟩

theorem spectrum (k m : ℕ) : Reads (frame k) (fun t => t % m) ↔ m ∣ period k := by
  constructor
  · intro h
    have a := movieLaw k _ ((collapse k _).mpr h) 0 (period k) (dvd_refl _)
    exact Nat.dvd_of_mod_eq_zero (by simpa using a)
  · intro d
    apply single
    intro t p hp
    simp [Nat.add_mod, Nat.mod_eq_zero_of_dvd (d.trans hp)]

theorem oddPeriod (k : ℕ) : Odd (period k) := by
  induction k with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    have h : (2*k+1).Coprime 2 := Nat.coprime_two_right.mpr ⟨k,rfl⟩
    exact Nat.coprime_two_right.mp (Nat.Coprime.of_dvd_left (Nat.lcm_dvd_mul _ _)
      (ih.coprime_two_right.mul_left h))

theorem exactlyOdd (m : ℕ) : (∃ k, Reads (frame k) (fun t => t % m)) ↔ Odd m := by
  simp only [spectrum]
  constructor
  · rintro ⟨k,h⟩
    exact Nat.coprime_two_right.mp (Nat.Coprime.of_dvd_left h (oddPeriod k).coprime_two_right)
  · rintro ⟨k,rfl⟩
    exact ⟨k+1,Nat.dvd_lcm_right _ _⟩
-- A neighbourhood at t fixes the frame through some square wall.
def localAt (g : ℕ → Y) (t : ℕ) :=
  ∃ k, ∀ u, frame k u = frame k t → g u = g t

theorem localSpectrum (m t : ℕ) : localAt (fun u => u % m) t ↔ Odd m := by
  constructor
  · rintro ⟨k,h⟩
    have e := h (t + period k) ((exactGap k t _).mpr (dvd_refl _))
    have a : t + period k ≡ t + 0 [MOD m] := by rw [add_zero]; exact e
    have d : m ∣ period k := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' t a)
    exact (exactlyOdd m).mp ⟨k,(spectrum k m).mpr d⟩
  · intro ho
    obtain ⟨k,d,hd⟩ := (exactlyOdd m).mpr ho
    refine ⟨k, fun u e => ?_⟩
    exact (hd u).symm.trans ((congrArg d e).trans (hd t))
end DeepThought.OddSpectrum
