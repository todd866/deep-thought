import PulseRead
namespace DeepThought.PulseParity
open DeepThought.PulseRead

def Works (D d w : ℕ) (s : ℕ → Bool) (f r : Bool → Bool → Bool) :=
  (∀ i, s (i+1) = f (pulse D i) (s i)) ∧
  Window (fun i => r (pulse D i) (s i)) (2*D) d w

private theorem gap (D z a b : ℕ) (ha : a < 2*D) (hb : b < 2*D)
    (e : z+a ≡ z+b [MOD 2*D]) : a = b := by
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using
    Nat.ModEq.add_left_cancel' z e

private theorem apart (D d w : ℕ) (hd : 0 < D) (s : ℕ → Bool)
    (f r : Bool → Bool → Bool) (ok : Works D d w s f r) (i : ℕ) (late : d ≤ i) :
    s i ≠ s (i+D) := by
  intro e
  have p (h : ℕ) : pulse D (i+D+h) = pulse D (i+h) := by
    rw [show i+D+h = i+h+D by omega]
    simp [pulse,show i+h+D+1 = i+h+1+D by omega]
  have same (h : ℕ) : s (i+h) = s (i+D+h) := by
    induction h with
    | zero => exact e
    | succ h ih => rw [← Nat.add_assoc,← Nat.add_assoc (i+D),ok.1,ok.1,p,ih]
  have eq := ok.2 i late (i+D) (by omega) (fun h _ => by dsimp only; rw [same,p])
  have := gap D i 0 D (by omega) (by omega) eq
  omega

private theorem two (x y v : Bool) (ne : x ≠ y) (h : x ≠ v) : y = v := by
  revert ne h; decide +revert

private theorem inj (g : Bool → Bool) {x y : Bool} (ne : g x ≠ g y) :
    Function.Injective g := by
  intro a b e
  cases x <;> cases y <;> cases a <;> cases b <;> simp_all

private theorem iter (g : Bool → Bool) (gi : Function.Injective g)
    (y : ℕ → Bool) (n : ℕ) (h : ∀ i < n, y (i+1) = g (y i)) (ev : Even n) :
    y n = y 0 := by
  have back (b : Bool) : g (g b) = b := by
    have ne := gi.ne (by decide : false ≠ true)
    cases b <;> cases a : g false <;> cases c : g true <;> simp_all
  obtain ⟨k,rfl⟩ := ev
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show k+1+(k+1) = k+k+1+1 by omega,h _ (by omega),h _ (by omega),back]
    exact ih (fun i l => h i (by omega))

theorem evenLower (D d w : ℕ) (hd : 2 ≤ D) (ev : Even D)
    (s : ℕ → Bool) (f r : Bool → Bool → Bool) (ok : Works D d w s f r) : D ≤ w := by
  by_contra! short
  let z := d*D
  have late : d ≤ z := Nat.le_mul_of_pos_right _ (by omega)
  have quiet (b h : ℕ) (hb : b = 0 ∨ b = D) (l : h+1 < D) :
      pulse D (z+b+h) = false := by
    rcases hb with e|e <;> subst b
    · exact silence d h D l
    · rw [show z+D = (d+1)*D by simp [z,add_mul]]
      exact silence _ _ _ l
  have base (h : ℕ) (l : h+1 < D) : pulse D (z+h) = false := quiet 0 h (.inl rfl) l
  have diff := apart D d w (by omega) s f r ok z late
  have choose (v : Bool) : ∃ b, (b = 0 ∨ b = D) ∧ s (z+b) = v := by
    by_cases e : s z = v
    · exact ⟨0,.inl rfl,e⟩
    exact ⟨D,.inr rfl,two _ _ _ diff e⟩
  have gi : Function.Injective (f false) := by
    have ne := apart D d w (by omega) s f r ok (z+1) (by omega)
    rw [show z+1+D = z+D+1 by omega,ok.1 (z+D),ok.1 z,
      (show pulse D z = false from base 0 (by omega)),(show pulse D (z+D) = false from quiet D 0 (.inr rfl) (by omega))] at ne
    exact inj _ ne
  have ri : Function.Injective (r false) := by
    by_contra no
    have constant (a b : Bool) : r false a = r false b := by
      by_contra ne
      apply no
      exact inj _ ne
    have eq := ok.2 z late (z+D) (by omega) (fun h l => by
      dsimp only
      rw [base h (by omega),quiet D h (.inr rfl) (by omega),constant _ (s (z+D+h))])
    have := gap D z 0 D (by omega) (by omega) eq
    omega
  let p := D-1
  have endState : s (z+p) = f false (s z) := by
    have e : Even (D-2) := by obtain ⟨k,h⟩ := ev; exact ⟨k-1,by omega⟩
    have a := iter (f false) gi (fun h => s (z+1+h)) (D-2) (by
      intro i l
      rw [← Nat.add_assoc,ok.1,show z+1+i = z+(1+i) by omega,base _ (by omega)]) e
    rw [show z+1+(D-2) = z+p by unfold p; omega,Nat.add_zero,ok.1 z,(show pulse D z = false from base 0 (by omega))] at a
    exact a
  have same (b k : ℕ) (hb : b = 0 ∨ b = D) (l : k+1 < D)
      (e : s (z+b) = s (z+1)) : s (z+b+k) = s (z+1+k) := by
    induction k with
    | zero => exact e
    | succ k ih =>
      rw [← Nat.add_assoc,← Nat.add_assoc (z+1),ok.1,ok.1,quiet b k hb (by omega),ih (by omega),
        show z+1+k = z+(1+k) by omega,base _ (by omega)]
  have wrong : r (pulse D (z+p)) (s (z+p)) ≠ r false (s (z+p)) := by
    intro eq
    obtain ⟨b,hb,e⟩ := choose (s (z+1))
    have t := ok.2 (z+1) (by omega) (z+b) (by omega) (fun h l => by
      dsimp only
      rw [quiet b h hb (by omega),same b h hb (by omega) e]
      by_cases u : h+2 < D
      · rw [show z+1+h = z+(1+h) by omega,base _ (by omega)]
      rw [show z+1+h = z+p by unfold p; omega]
      exact eq)
    have := gap D z 1 b (by omega) (by omega) t
    omega
  obtain ⟨b,hb,e⟩ := choose (f false (s (z+D)))
  have output : r (pulse D (z+p)) (s (z+p)) = r false (s (z+b)) := by
    apply two _ _ _ (fun h => gi.ne diff (ri (by rw [← endState,← e]; exact h))) wrong.symm |>.symm
  have follow (h : ℕ) (l : h+1 < D) : s (z+b+(h+1)) = s (z+p+(h+1)) := by
    induction h with
    | zero =>
      rw [ok.1,(show pulse D (z+b) = false from quiet b 0 hb (by omega)),e,show z+p+(0+1) = z+D by unfold p; omega]
      exact iter (f false) gi (fun i => (f false)^[i] (s (z+D))) 2
        (fun i _ => Function.iterate_succ_apply' _ _ _) (by decide)
    | succ h ih =>
      rw [← Nat.add_assoc,← Nat.add_assoc (z+p),ok.1,ok.1,quiet b _ hb (by omega),ih (by omega),
        show z+p+(h+1) = z+D+h by unfold p; omega,quiet D h (.inr rfl) (by omega)]
  have t := ok.2 (z+p) (by omega) (z+b) (by omega) (fun h l => by
    dsimp only
    rw [quiet b _ hb (by omega)]
    cases h with
    | zero => exact output
    | succ h =>
      rw [follow h (by omega),show z+p+(h+1) = z+D+h by unfold p; omega,
        quiet D h (.inr rfl) (by omega)])
  have := gap D z p b (by unfold p; omega) (by omega) t
  unfold p at *
  omega

theorem baseline (D d w : ℕ) (hd : 2 ≤ D) (s : ℕ → Bool)
    (f r : Bool → Bool → Bool) (ok : Works D d w s f r) : D-1 ≤ w := by
  have h := price s f r (2*D) D d w (by omega) ok.1 ok.2
  have g : (2*D).gcd D = D := Nat.gcd_eq_right (dvd_mul_left _ _)
  rw [DeepThought.BlockMemory.cycles,g,Nat.mul_div_cancel _ (by omega : 0 < D),
    Fintype.card_bool] at h
  omega

def bit (i : ℕ) : Bool := decide (i%2 = 1)

private theorem bitEq (i j : ℕ) : bit i = bit j ↔ i ≡ j [MOD 2] := by
  simp only [bit,Nat.ModEq,decide_eq_decide]
  omega

private theorem toggle (i : ℕ) : bit (i+1) = !bit i := by
  have n : bit (i+1) ≠ bit i := by rw [ne_eq,bitEq,Nat.ModEq]; omega
  revert n
  generalize bit (i+1) = a
  generalize bit i = b
  decide +revert

private theorem cancelL {a b c : Bool} (e : xor a c = xor b c) : a = b := by
  revert e; decide +revert

private theorem cancelR {a b c : Bool} (e : xor c a = xor c b) : a = b := by
  revert e; decide +revert

theorem block (D d : ℕ) (hd : 0 < D) :
    Works D d D (fun i => bit (i/D)) (fun a y => xor a y) (fun _ y => y) := by
  have step (i : ℕ) : bit ((i+1)/D) = xor (pulse D i) (bit (i/D)) := by
    by_cases e : D ∣ i+1 <;> simp [Nat.succ_div,pulse,e,toggle]
  refine ⟨step,?_⟩
  intro i _ j _ eq
  have r := decode D i j hd (fun h l => by
    have y : bit ((i+h+1)/D) = bit ((j+h+1)/D) := eq (h+1) (by omega)
    have z : bit ((i+h)/D) = bit ((j+h)/D) := eq h (by omega)
    rw [step,step,z] at y
    exact cancelL y)
  have z := (bitEq (i/D) (j/D)).mp (eq 0 hd)
  have a : i%D+D*(i/D) ≡ j%D+D*(j/D) [MOD 2*D] := by
    rw [show i%D = j%D from r,mul_comm 2 D]
    exact Nat.ModEq.add_left _ (z.mul_left' D)
  rwa [Nat.mod_add_div,Nat.mod_add_div] at a

private theorem oneHit (D i h k : ℕ) (hh : h < D) (hk : k < D)
    (a : pulse D (i+h) = true) (b : pulse D (i+k) = true) : h = k := by
  simp only [pulse,decide_eq_true_eq] at a b
  have v := Nat.ModEq.add_left_cancel' i (Nat.ModEq.add_right_cancel' 1
    ((Nat.modEq_zero_iff_dvd.mpr a).trans (Nat.modEq_zero_iff_dvd.mpr b).symm))
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt hh,Nat.mod_eq_of_lt hk] using v

private theorem shared (D i j : ℕ) (hd : 3 ≤ D) :
    ∃ h < 3, pulse D (i+h) = pulse D (j+h) := by
  have a (x : ℕ) : ¬ (pulse D (x+0) = true ∧ pulse D (x+1) = true) ∧
      ¬ (pulse D (x+0) = true ∧ pulse D (x+2) = true) ∧
      ¬ (pulse D (x+1) = true ∧ pulse D (x+2) = true) := by
    refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
    · have := oneHit D x 0 1 (by omega) (by omega) h.1 h.2; omega
    · have := oneHit D x 0 2 (by omega) (by omega) h.1 h.2; omega
    · have := oneHit D x 1 2 (by omega) (by omega) h.1 h.2; omega
  by_contra! n
  have u := n 0 (by omega)
  have v := n 1 (by omega)
  have z := n 2 (by omega)
  have p := a i
  have q := a j
  grind

theorem alternateWindow (D d w : ℕ) (hd : 3 ≤ D) (l3 : 3 ≤ w) (lw : D-1 ≤ w) (odd : Odd D) :
    Works D d w bit (fun _ y => !y) xor := by
  refine ⟨toggle,?_⟩
  intro i _ j _ eq
  obtain ⟨k,l,h⟩ := shared D i j hd
  have a := eq k (by omega)
  dsimp only at a
  rw [h] at a
  have parity := Nat.ModEq.add_right_cancel' k ((bitEq _ _).mp (cancelR a))
  apply (Nat.modEq_and_modEq_iff_modEq_mul odd.coprime_two_left).mp
  refine ⟨parity,decode D i j (by omega) ?_⟩
  intro t lt
  have b := eq t (by omega)
  dsimp only at b
  rw [(bitEq _ _).mpr (parity.add_right t)] at b
  exact cancelL b

theorem capacity (D d w : ℕ) (s : ℕ → Bool) (f r : Bool → Bool → Bool)
    (ok : Works D d w s f r) : 2*D ≤ 2^w := by
  let word (a : Fin (2*D)) (h : Fin w) := r (pulse D (d+a.val+h.val)) (s (d+a.val+h.val))
  have injW : Function.Injective word := by
    intro a b eq
    exact Fin.ext (gap D d _ _ a.isLt b.isLt (ok.2 _ (Nat.le_add_right _ _)
      _ (Nat.le_add_right _ _) (fun h l => congrFun eq ⟨h,l⟩)))
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ injW

def deadline (D : ℕ) := if 5 ≤ D ∧ Odd D then D-1 else D

theorem minimum (D d w : ℕ) (hd : 0 < D) (s : ℕ → Bool) (f r : Bool → Bool → Bool)
    (ok : Works D d w s f r) : deadline D ≤ w := by
  unfold deadline
  split
  · exact baseline D d w (by omega) s f r ok
  next no =>
    rcases Nat.even_or_odd D with ev|odd
    · exact evenLower D d w (by obtain ⟨k,h⟩ := ev; omega) ev s f r ok
    have small : D < 5 := by by_contra! n; exact no ⟨n,odd⟩
    have bound := capacity D d w s f r ok
    obtain ⟨k,h⟩ := odd
    by_contra! short
    have top : w ≤ 3 := by omega
    interval_cases w <;> norm_num at bound <;> omega

theorem achievable (D d : ℕ) (hd : 0 < D) :
    ∃ s f r, Works D d (deadline D) s f r ∧ ∀ a, Function.Bijective (f a) := by
  unfold deadline
  split
  next h =>
    refine ⟨_,_,_,alternateWindow D d (D-1) (by omega) (by omega) le_rfl h.2,fun a => ?_⟩
    exact (show Function.Involutive (fun y : Bool => !y) from fun y => by simp).bijective
  · refine ⟨_,_,_,block D d hd,fun a => ?_⟩
    exact (show Function.Involutive (fun y => xor a y) from by intro y; cases a <;> simp).bijective

-- Even unlimited finite waiting cannot compensate for an uncoupled bit.
theorem coupling (D d w : ℕ) (hd : 0 < D) (ev : Even D)
    (s : ℕ → Bool) (f r : Bool → Bool → Bool) (ok : Works D d w s f r) :
    f false ≠ f true := by
  intro e
  have step (i : ℕ) : s (i+1) = f false (s i) := by
    rw [ok.1]
    cases pulse D i <;> simp [e]
  have ne := apart D d w hd s f r ok (d+1) (by omega)
  rw [show d+1+D = d+D+1 by omega,step,step] at ne
  have h := iter (f false) (inj _ ne) (fun i => s (d+i)) D
    (fun i _ => by rw [← Nat.add_assoc,step]) ev
  exact apart D d w hd s f r ok d le_rfl h.symm

theorem independent (D d : ℕ) (hd : 0 < D) :
    (∃ s f r, Works D d (deadline D) s f r ∧ f false = f true) ↔ Odd D := by
  constructor
  · rintro ⟨s,f,r,ok,e⟩
    exact (Nat.even_or_odd D).resolve_left (fun ev => coupling D d _ hd ev s f r ok e)
  intro odd
  by_cases one : D = 1
  · subst D
    have h := block 1 d (by decide)
    refine ⟨_,fun _ y => !y,fun _ y => y,⟨?_,h.2⟩,rfl⟩
    intro i
    simpa [pulse] using h.1 i
  have big : 3 ≤ D := by obtain ⟨k,h⟩ := odd; omega
  refine ⟨_,_,_,alternateWindow D d _ big ?_ ?_ odd,rfl⟩ <;> unfold deadline <;> split <;> omega

end DeepThought.PulseParity
