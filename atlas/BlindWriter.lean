import Mathlib
namespace DeepThought.BlindWriter
open Function
variable {S : Type} {p d b : ℕ}

-- The writer gets only t modulo d. The reader sees t modulo p = d*b.
def Driven (d : ℕ) (x : ℕ → S) :=
  ∃ step : ℕ → Equiv.Perm S, ∀ t, x (t+1) = step (t%d) (x t)

def Return (p : ℕ) (x : ℕ → S) (t : ℕ) := p ∣ t ∧ x t = x 0

def Exact (p N : ℕ) (x : ℕ → S) :=
  ∀ i j, i ≤ N → j ≤ N → i % p = j % p → x i = x j → i = j

theorem criterion {x : ℕ → S} (h : Driven d x) (dv : d ∣ p) (N : ℕ) :
    Exact p N x ↔ ∀ t, 0 < t → t ≤ N → ¬ Return p x t := by
  obtain ⟨step,e⟩ := h
  constructor
  · intro good t a b r
    have u := good t 0 b (by omega) (by rw [Nat.mod_eq_zero_of_dvd r.1,Nat.zero_mod]) r.2
    omega
  · intro good
    have cancel (i t : ℕ) (ht : p ∣ t) (eq : x (t+i) = x i) : x t = x 0 := by
      induction i with
      | zero => simpa using eq
      | succ i ih =>
        rw [← Nat.add_assoc,e,e,Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_trans dv ht),
          Nat.zero_add,Nat.mod_mod] at eq
        exact ih ((step (i%d)).injective eq)
    have away (i j : ℕ) (lt : i < j) (le : j ≤ N) (ph : i%p = j%p) (eq : x i = x j) : False := by
      have v := (Nat.modEq_iff_dvd' lt.le).mp ph
      exact good (j-i) (by omega) (by omega)
        ⟨v, cancel i _ v (by rwa [Nat.sub_add_cancel lt.le, eq_comm])⟩
    intro i j hi hj ph eq
    rcases lt_trichotomy i j with a|a|a
    · exact (away i j a hj ph eq).elim
    · exact a
    · exact (away j i a hi ph.symm eq.symm).elim

theorem block {x : ℕ → S} (h : Driven d x) :
    ∃ g : Equiv.Perm S, ∀ j, x (d*j) = g^[j] (x 0) := by
  obtain ⟨s,e⟩ := h
  have blocks (i : ℕ) : ∃ g : Equiv.Perm S, ∀ j, x (d*j+i) = g (x (d*j)) := by
    induction i with
    | zero => exact ⟨Equiv.refl _, fun j => rfl⟩
    | succ i ih =>
      obtain ⟨g,hg⟩ := ih
      refine ⟨g.trans (s (i%d)), fun j => ?_⟩
      rw [← Nat.add_assoc,e,Nat.mul_add_mod,hg]
      rfl
  obtain ⟨g,hg⟩ := blocks d
  refine ⟨g, fun j => ?_⟩
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.mul_succ,hg,ih,iterate_succ_apply']

theorem period_pos [Fintype S] (g : Equiv.Perm S) (a : S) :
    0 < minimalPeriod g a := by
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (Fintype.card S + 1) => g^[t.val] a) (by simp)
  have aux (u v : ℕ) (lt : u < v) (e : g^[u] a = g^[v] a) :
      0 < minimalPeriod g a := by
    have loop : IsPeriodicPt g (v-u) a := by
      apply g.injective.iterate u
      rw [← iterate_add_apply,Nat.add_sub_of_le lt.le,e]
    exact loop.minimalPeriod_pos (by omega)
  rcases lt_or_gt_of_ne ne with l|l
  · exact aux i j l eq
  · exact aux j i l eq.symm

theorem returns {x : ℕ → S} (_hd : 0 < d) {r : ℕ}
    (h : ∀ j, x (d*j) = x 0 ↔ r ∣ j) (b t : ℕ) :
    Return (d*b) x t ↔ d * Nat.lcm b r ∣ t := by
  constructor
  · rintro ⟨⟨k,rfl⟩,eq⟩
    rw [Nat.mul_assoc] at eq ⊢
    exact mul_dvd_mul_left d (Nat.lcm_dvd (dvd_mul_right _ _) ((h _).mp eq))
  · rintro ⟨k,rfl⟩
    refine ⟨dvd_trans (mul_dvd_mul_left d (Nat.dvd_lcm_left b r)) (dvd_mul_right _ _),?_⟩
    rw [Nat.mul_assoc,h]
    exact dvd_trans (Nat.dvd_lcm_right b r) (dvd_mul_right _ _)

theorem spectrum [Fintype S] {x : ℕ → S} (h : Driven d x) (hd : 0 < d) (b : ℕ) :
    ∃ r, 0 < r ∧ r ≤ Fintype.card S ∧
      ∀ t, Return (d*b) x t ↔ d * Nat.lcm b r ∣ t := by
  obtain ⟨g,hg⟩ := block h
  refine ⟨minimalPeriod g (x 0), period_pos _ _, minimalPeriod_le_card, ?_⟩
  apply returns hd
  intro j
  rw [hg, ← isPeriodicPt_iff_minimalPeriod_dvd]
  rfl

theorem horizon {x : ℕ → S} (h : Driven d x) (hd : 0 < d) (hb : 0 < b)
    {r : ℕ} (hr : 0 < r) (ret : ∀ t, Return (d*b) x t ↔ d * Nat.lcm b r ∣ t) (N : ℕ) :
    Exact (d*b) N x ↔ N < d * Nat.lcm b r := by
  rw [criterion h (dvd_mul_right _ _)]
  have pos := Nat.mul_pos hd (Nat.lcm_pos hb hr)
  constructor
  · intro a
    by_contra! z
    exact a _ pos z ((ret _).mpr (dvd_refl _))
  · intro lt t ht le eq
    exact (not_le.mpr lt) ((Nat.le_of_dvd ht ((ret t).mp eq)).trans le)

open scoped Fin.CommRing
variable {r : ℕ} [NeZero r]

def counter (d r : ℕ) [NeZero r] (t : ℕ) : Fin r := ↑(t/d)

theorem driven_counter (hd : 0 < d) : Driven d (counter d r) := by
  refine ⟨fun i => Equiv.addRight (if i+1 = d then (1 : Fin r) else 0), fun t => ?_⟩
  have wrap : d ∣ t+1 ↔ t%d+1 = d := by
    rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod]
    have bound := Nat.mod_lt t hd
    by_cases e : t%d+1 < d
    · rw [Nat.mod_eq_of_lt e]; omega
    · rw [show t%d+1=d by omega, Nat.mod_self]; simp
  change (↑((t+1)/d) : Fin r) = ↑(t/d) + _
  simp only [Nat.succ_div, wrap]
  split <;> simp

theorem realised (hd : 0 < d) (hb : 0 < b) (N : ℕ) :
    Exact (d*b) N (counter d r) ↔ N < d * Nat.lcm b r := by
  apply horizon (driven_counter hd) hd hb (NeZero.pos r)
  apply returns hd
  intro j
  rw [counter, counter, Nat.mul_div_cancel_left _ hd, Nat.zero_div, ← Fin.val_inj]
  simp [Fin.val_natCast,Nat.dvd_iff_mod_eq_zero]

theorem single_pulse (hp : 0 < p) (N : ℕ) :
    Exact p N (counter p r) ↔ N < p*r := by
  simpa using (realised (r:=r) hp (by decide : 0 < 1) N)

theorem locked [Fintype S] {x : ℕ → S} (h : Driven d x) (hd : 0 < d)
    (hb : 0 < b) (all : ∀ a, 0 < a → a ≤ Fintype.card S → a ∣ b) :
    ¬ Exact (d*b) (d*b) x := by
  obtain ⟨a,ha,le,e⟩ := spectrum h hd b
  rw [horizon h hd hb ha e, Nat.lcm_eq_left (all a ha le)]
  exact lt_irrefl _

theorem arbitrary_gap [Fintype S] {x : ℕ → S} (h : Driven 1 x) (B : ℕ)
    (le : Fintype.card S ≤ B) :
    ¬ Exact (Nat.factorial B) (Nat.factorial B) x ∧
    Exact (Nat.factorial B) (Nat.factorial B) (counter (Nat.factorial B) 2) := by
  have pos := Nat.factorial_pos B
  constructor
  · simpa using locked (b:=Nat.factorial B) h (by decide) pos (fun a ha l =>
      Nat.dvd_factorial ha (l.trans le))
  · rw [single_pulse pos]; omega

omit [NeZero r] in
theorem all_states (hd : 0 < d) (hb : 0 < b) (hr : 0 < r) :
    d * Nat.lcm b r = d*b*r ↔ Nat.Coprime b r := by
  rw [Nat.mul_assoc, Nat.mul_right_inj hd.ne', Nat.coprime_iff_gcd_eq_one]
  have e := Nat.gcd_mul_lcm b r
  have pos := Nat.lcm_pos hb hr
  constructor
  · intro h
    apply Nat.eq_of_mul_eq_mul_right pos
    rw [e,one_mul,h]
  · intro h
    rwa [h,one_mul] at e

theorem sixty [Fintype S] {x : ℕ → S} (h : Driven 1 x)
    (le : Fintype.card S ≤ 6) : ¬ Exact 60 60 x := by
  have all : ∀ a : ℕ, 0 < a → a ≤ Fintype.card S → a ∣ 60 := by
    intro a ha he
    have lim := he.trans le
    interval_cases a <;> decide
  simpa using locked (b:=60) h (by decide) (by decide) all

end DeepThought.BlindWriter
