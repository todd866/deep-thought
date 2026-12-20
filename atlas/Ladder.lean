import BiasEdge
noncomputable section
namespace DeepThought.Ladder
open RootCoin BiasEdge
variable {α : Type} [Fintype α] {f : ℕ → ℝ} {m b d : ℕ}

def odds (s : ℝ) := (1+s)/(1-s)

inductive Can {α : Type} [Fintype α] (f : ℕ → ℝ) : ℕ → ℕ → (Bool → α → ℝ) → Prop
  | stop {m b : ℕ} (p : α → ℝ) (nonneg : ∀ x, 0 ≤ p x) (mass : ∑ x, p x = 1) :
      Can f m b (fun _ => p)
  | move {m b : ℕ} {P : Bool → α → ℝ} (a : Can f (m+1) b P) : Can f m (b+1) P
  | ask {m b : ℕ} (s : ℝ) (l : 0 ≤ s) (h : s ≤ f m) (k : Bool → Bool → α → ℝ)
      (a : ∀ y, Can f m b (k y)) :
      Can f m (b+1) (fun z x => ∑ y, ticket s z y * k y z x)

def cap (f : ℕ → ℝ) (m : ℕ) : ℕ → ℝ
  | 0 => 1
  | b+1 => odds (f (m+b))

def squares (f : ℕ → ℝ) (d : ℕ) :=
  ∀ i, i+1 < d → odds (f i)^2 ≤ odds (f (i+1))

theorem unit {s : ℝ} (l : 0 < s) (h : s < 1) : 1 ≤ odds s := by
  unfold odds
  rw [le_div_iff₀ (by linarith : 0 < 1-s)]
  linarith

theorem grow (v : ∀ i < d, 0 < f i ∧ f i < 1) (g : squares f d)
    (e : m+b < d) : odds (f m) ≤ odds (f (m+b)) := by
  induction b with
  | zero => exact le_rfl
  | succ b ih =>
    have h := v (m+b) (by omega)
    have a := unit h.1 h.2
    exact (ih (by omega)).trans (le_trans (by nlinarith : odds (f (m+b)) ≤ odds (f (m+b))^2)
      (g (m+b) (by omega)))

theorem advance (v : ∀ i < d, 0 < f i ∧ f i < 1) (g : squares f d)
    (e : m+b < d) : odds (f m) * cap f m b ≤ cap f m (b+1) := by
  cases b with
  | zero => simp [cap]
  | succ b =>
    have h := v (m+b) (by omega)
    have a := unit h.1 h.2
    simp only [cap,← Nat.add_assoc]
    exact le_trans (mul_le_mul_of_nonneg_right (grow v g (by omega : m+b < d))
      (by linarith : 0 ≤ odds (f (m+b)))) (by rw [← pow_two]; exact g _ e)

theorem control (v : ∀ i < d, 0 < f i ∧ f i < 1) (g : squares f d)
    {P : Bool → α → ℝ} (a : Can f m b P) (e : m+b ≤ d) :
    (∀ z, ∑ x, P z x = 1) ∧ (∀ z x, 0 ≤ P z x) ∧
    ∀ z x, P z x ≤ cap f m b * P (!z) x := by
  induction a with
  | @stop m b p l h =>
    refine ⟨fun _ => h,fun _ => l,fun z x => ?_⟩
    apply le_mul_of_one_le_left (l x)
    cases b with
    | zero => exact le_rfl
    | succ b => exact unit (v (m+b) (by omega)).1 (v (m+b) (by omega)).2
  | @move m b P a ih =>
    have h := ih (by omega)
    have u : cap f (m+1) b ≤ cap f m (b+1) := by
      cases b with
      | zero => exact unit (v m (by omega)).1 (v m (by omega)).2
      | succ b => simp only [cap,show m+1+b = m+(b+1) by omega,le_refl]
    exact ⟨h.1,h.2.1,fun z x => (h.2.2 z x).trans (mul_le_mul_of_nonneg_right u (h.2.1 _ _))⟩
  | @ask m b s l h k a ih =>
    have u := v m (by omega)
    have r := fun y => ih y (by omega)
    have nn (z y) : 0 ≤ ticket s z y := by unfold ticket; split <;> linarith [u.2]
    refine ⟨fun z => ?_,fun z x => Finset.sum_nonneg (fun y _ =>
      mul_nonneg (nn z y) ((r y).2.1 z x)),fun z x => ?_⟩
    · rw [Finset.sum_comm]
      have one (y) := (r y).1 z
      simp_rw [← Finset.mul_sum,one,mul_one]
      cases z <;> simp [ticket] <;> ring
    · rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro y _
      have w : ticket s z y ≤ odds (f m) * ticket s (!z) y := by
        unfold odds
        rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith [u.2] : 0 < 1-f m)]
        cases z <;> cases y <;> simp [ticket] <;> linarith
      calc
        _ ≤ (odds (f m)*ticket s (!z) y) * (cap f m b*k y (!z) x) :=
          mul_le_mul w ((r y).2.2 z x) ((r y).2.1 z x) ((nn z y).trans w)
        _ = (odds (f m)*cap f m b)*(ticket s (!z) y*k y (!z) x) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (advance v g (by omega))
          (mul_nonneg (nn _ _) ((r y).2.1 _ _))

def universal (f : ℕ → ℝ) (d : ℕ) :=
  ∀ (m b : ℕ), m+b < d → ∀ (A : Type) [Fintype A] (P : Bool → A → ℝ),
    Can f m (b+1) P → reproduces (f (m+b)) P

theorem sufficient (v : ∀ i < d, 0 < f i ∧ f i < 1) (g : squares f d) :
    universal f d := by
  intro m b e A inst P a
  obtain ⟨mass,_,l⟩ := control v g a (by omega)
  have u := v _ e
  apply (criterion u.1 u.2.le P mass).mpr
  intro z x
  have t := l z x
  rw [cap,odds,div_mul_eq_mul_div,le_div_iff₀ (by linarith [u.2] : 0 < 1-f (m+b))] at t
  linarith

theorem necessary (v : ∀ i < d, 0 < f i ∧ f i < 1) (g : universal f d) :
    squares f d := by
  intro m h
  have u := v m (by omega)
  have a := v (m+1) h
  let k := fun y w (_ : Bool) (x : Bool) => if x = (y && w) then (1:ℝ) else 0
  let l := fun y z x => ∑ w, ticket (f m) z w * k y w z x
  let P := fun z x => ∑ y, ticket (f m) z y * l y z x
  have plan : Can f m 2 P := by
    apply Can.ask (f m) u.1.le le_rfl l
    intro y
    apply Can.ask (f m) u.1.le le_rfl (k y)
    intro w
    exact Can.stop (fun x => if x = (y && w) then 1 else 0)
      (by intro x; split <;> norm_num) (by simp)
  obtain ⟨dec,n,_,e⟩ := g m 1 h Bool P plan
  have t : (1-f (m+1))*P true true ≤ (1+f (m+1))*P false true := by
    rw [e,e]
    simp [ticket]
    linarith [mul_nonneg a.1.le (n false true)]
  simp [P,l,k,ticket] at t
  unfold odds
  rw [div_pow,div_le_div_iff₀ (by exact pow_pos (by linarith [u.2]) _) (by linarith [a.2])]
  linarith

theorem exactTest (v : ∀ i < d, 0 < f i ∧ f i < 1) :
    universal f d ↔ squares f d := ⟨necessary v,sufficient v⟩

theorem growth (v : ∀ i < d, 0 < f i ∧ f i < 1) (g : universal f d)
    (n : ℕ) (hn : n < d) : odds (f 0) ^ (2^n : ℕ) ≤ odds (f n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul]
    have h := v 0 (by omega)
    have z : 0 ≤ odds (f 0) := le_trans zero_le_one (unit h.1 h.2)
    exact (pow_le_pow_left₀ (pow_nonneg z _) (ih (by omega)) 2).trans (necessary v g n hn)

theorem bounded (v : ∀ i, 0 < f i ∧ f i < 1) (C : ℝ) (capOdds : ∀ i, odds (f i) ≤ C) :
    ∃ d, ¬ universal f d := by
  have a : 1 < odds (f 0) := by
    unfold odds
    rw [lt_div_iff₀ (by linarith [(v 0).2] : 0 < 1-f 0)]
    linarith [(v 0).1]
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt C a
  refine ⟨n+1,fun u => ?_⟩
  have p := growth (fun i _ => v i) u n (by omega)
  exact h.not_ge ((pow_le_pow_right₀ a.le (Nat.lt_two_pow_self (n:=n)).le).trans (p.trans (capOdds n)))

end DeepThought.Ladder
