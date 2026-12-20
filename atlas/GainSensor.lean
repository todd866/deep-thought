import AgeLabels
noncomputable section
namespace DeepThought.GainSensor
open PhaseODE GainTrace

theorem peel (u v : List Bool) (n : ℕ) (hu : n ≤ u.length) (hv : n ≤ v.length)
    (u₂ : u.length ≤ n+2) (v₂ : v.length ≤ n+2)
    (b c : Bool) (x y E : ℝ) (a : Seen r (b::u) x) (d : Seen r (c::v) y)
    (close : |x-y| ≤ E) (small : 3*E + 109/100 < 2*r n) :
    b = c ∧ ∃ p q, Seen r u p ∧ Seen r v q ∧ |p-q| ≤ 3*E+6/100+2*(r (n+2)-r n) := by
  obtain ⟨p,hp,f⟩ := a
  obtain ⟨q,hq,g⟩ := d
  have lu := bounded r PhaseMemory.unit PhaseMemory.grows _ _ hp
  have lv := bounded r PhaseMemory.unit PhaseMemory.grows _ _ hq
  have pu := (PhaseMemory.unit (u.length-1)).2
  have pv := (PhaseMemory.unit (v.length-1)).2
  have a₁ := PhaseMemory.grows hu
  have a₂ := PhaseMemory.grows hv
  have b₁ := PhaseMemory.grows u₂
  have b₂ := PhaseMemory.grows v₂
  rw [abs_le] at close f g
  have eq : b = c := by
    by_contra ne
    cases b <;> cases c <;> simp_all only [Bool.false_eq_true,↓reduceIte,not_true_eq_false] <;> linarith
  subst c
  refine ⟨rfl,p,q,hp,hq,?_⟩
  rw [abs_le]
  cases b <;> simp at f g <;> constructor <;> linarith

theorem middle (u v : List Bool) (hu : 15 ≤ u.length) (hv : 15 ≤ v.length)
    (u₂ : u.length ≤ 17) (v₂ : v.length ≤ 17)
    (x y : ℝ) (a : Run r u x y) (b : Run r v x y) : u.take 3 = v.take 3 := by
  have p := project _ _ _ _ a
  have q := project _ _ _ _ b
  clear a b
  rcases u with _|⟨b,_|⟨c,_|⟨f,u⟩⟩⟩ <;> simp at hu u₂
  rcases v with _|⟨g,_|⟨h,_|⟨j,v⟩⟩⟩ <;> simp at hv v₂
  obtain ⟨rfl,s,t,p₁,q₁,e₁⟩ := peel _ _ 14 (by simp; omega) (by simp; omega)
    (by simp; omega) (by simp; omega) _ _ _ _ 0 p q (by simp) (by norm_num [r])
  obtain ⟨rfl,l,m,p₂,q₂,e₂⟩ := peel _ _ 13 (by simp; omega) (by simp; omega)
    (by simp; omega) (by simp; omega) _ _ _ _ _ p₁ q₁ e₁ (by norm_num [r])
  have z := (peel _ _ 12 (by omega) (by omega) (by omega) (by omega) _ _ _ _ _ p₂ q₂ e₂ (by norm_num [r])).1
  simp [z]

def limit := (r 18 - r 15)/2

def bin (z : ℝ) : Fin 6 :=
  if z < (r 11+r 12)/2 then 0 else
  if z < (r 12+r 13)/2 then 1 else
  if z < (r 13+r 14)/2 then 2 else
  if z < (r 14+r 15)/2 then 3 else
  if z < (r 15+r 18)/2 then 4 else 5

theorem classify (n : ℕ) (hn : 11 ≤ n) (z : ℝ) (h : |z-r n| < limit) :
    (bin z).val < 4 ∧ n = (bin z).val+11 ∨
    (bin z).val = 4 ∧ 15 ≤ n ∧ n ≤ 17 ∨ (bin z).val = 5 ∧ 16 ≤ n := by
  rw [abs_lt] at h
  by_cases late : 18 ≤ n
  · have a := PhaseMemory.grows late
    have b : (r 15+r 18)/2 < z := by unfold limit at h; linarith
    norm_num [bin,r] at b ⊢
    split_ifs <;> first | linarith | omega
  have early : n ≤ 17 := by omega
  interval_cases n <;> norm_num [bin,r,limit] at h ⊢ <;>
    split_ifs <;> first | linarith | norm_num
  linarith

def Reliable {A : Type} (f : ℝ → A) (e : ℝ) :=
  ∀ u v : List Bool, ∀ x y z t, 11 ≤ u.length → 11 ≤ v.length →
    |z-r u.length| ≤ e → |t-r v.length| ≤ e → f z = f t →
    Run r u x y → Run r v x y → u.take 3 = v.take 3

theorem sufficient (e : ℝ) (p : e < limit) : Reliable bin e := by
  intro u v x y z t hu hv a b eq c d
  have f := classify _ hu z (a.trans_lt p)
  have g := classify _ hv t (b.trans_lt p)
  rw [eq] at f
  by_cases i : (bin t).val < 4
  · exact GainTrace.recover r PhaseMemory.unit PhaseMemory.grows 8 PhaseMemory.margin
      u v (by omega) hu x y c d
  by_cases j : (bin t).val = 4
  · exact middle u v (by omega) (by omega) (by omega) (by omega) x y c d
  exact UnclockedMemory.recover u v (by omega) (by omega) x y c d

theorem labelOf {A : Type} (f : ℝ → A) (e : ℝ) (h : Reliable f e)
    (report : ℕ → ℝ) (bound : ∀ n, |report n-r n| ≤ e) :
    AgeLabels.Good (f ∘ report) := by
  intro u v x y a b eq
  exact h u v x y _ _ a b (bound _) (bound _) eq

theorem required {A : Type} [Fintype A] (f : ℝ → A) (e : ℝ)
    (he : 0 ≤ e) (h : Reliable f e) : 6 ≤ Fintype.card A :=
  AgeLabels.necessary _ (labelOf f e h r (by intro n; simpa using he))

/-- The midpoint looks identical at ages 15 and 18, even before quantisation. -/
theorem necessary {A : Type} (f : ℝ → A) (e : ℝ) (h : Reliable f e) : e < limit := by
  by_contra! bad
  let report (n : ℕ) := if n = 15 ∨ n = 18 then (r 15 + r 18)/2 else r n
  have bound (n : ℕ) : |report n-r n| ≤ e := by
    have m := PhaseMemory.grows (show 15 ≤ 18 by decide)
    unfold limit at bad
    unfold report
    split
    · next g => rcases g with rfl|rfl <;> rw [abs_le] <;> constructor <;> linarith
    · rw [sub_self,abs_zero]; linarith
  have g := labelOf f e h report bound
  have ne := AgeLabels.separate _ g 4 5 (by decide)
  exact ne (by norm_num [AgeLabels.ages,report,Function.comp])

theorem exactLimit (e : ℝ) : Reliable bin e ↔ e < 11354112 / 8619140681 := by
  have val : limit = 11354112 / 8619140681 := by norm_num [limit,r]
  rw [← val]
  exact ⟨necessary bin e,sufficient e⟩

/-- Round the exact gain to the nearest of M+1 equally spaced levels, ties up. -/
def quant (M n : ℕ) : ℕ := ⌊(M:ℝ)*r n + 1/2⌋₊

theorem roundBound (M n : ℕ) : quant M n ≤ M := by
  have p := mul_le_mul_of_nonneg_left (PhaseMemory.unit n).2 (Nat.cast_nonneg (α:=ℝ) M)
  apply Nat.lt_succ_iff.mp
  rw [quant,Nat.floor_lt (by unfold r; positivity : 0 ≤ (M:ℝ)*r n+1/2)]
  push_cast
  linarith

theorem calibrated (n : ℕ) (hn : 11 ≤ n) :
    quant 255 n = if n = 11 then 243 else if n = 12 then 249 else
      if n = 13 then 252 else if n = 14 then 253 else if n = 15 then 254 else 255 := by
  by_cases h : 16 ≤ n
  · simp only [ite_eq_right (by omega : n ≠ 11),ite_eq_right (by omega : n ≠ 12),
      ite_eq_right (by omega : n ≠ 13),ite_eq_right (by omega : n ≠ 14),ite_eq_right (by omega : n ≠ 15)]
    apply le_antisymm (roundBound _ _)
    apply Nat.le_floor
    have a := PhaseMemory.grows h
    have b : 9984/10000 ≤ r 16 := by norm_num [r]
    push_cast
    linarith
  have l : n ≤ 15 := by omega
  interval_cases n <;> norm_num [quant,r]

theorem eight : AgeLabels.Good (quant 255) := by
  intro u v x y hu hv eq
  apply AgeLabels.sufficient u v x y hu hv
  rw [calibrated _ hu,calibrated _ hv] at eq
  apply Fin.ext
  simp only [AgeLabels.label]
  split_ifs at eq <;> omega

theorem coarse (M : ℕ) (h : M ≤ 127) : ¬ AgeLabels.Good (quant M) := by
  intro good
  have same (n : ℕ) (hn : 15 ≤ n) : quant M n = M := by
    apply le_antisymm (roundBound _ _)
    apply Nat.le_floor
    have a := PhaseMemory.grows hn
    have b : 9969/10000 ≤ r 15 := by norm_num [r]
    have c : (M:ℝ) ≤ 127 := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_left (b.trans a) (Nat.cast_nonneg (α:=ℝ) M)]
  exact AgeLabels.lateClash _ good 23 (by decide) ((same 15 le_rfl).trans (same 23 (by decide)).symm)

end DeepThought.GainSensor
