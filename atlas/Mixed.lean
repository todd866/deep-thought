import Relay Rate
namespace DeepThought.Mixed
open DeepThought.Trio DeepThought.SlipSchedule DeepThought.Relay
noncomputable section

/-- k separate two-bit links and r residual offsets known exactly at the relay. -/
structure Code (k r : ℕ) (C : Type) where
  E : Fin k → ℝ → Fin 4
  F : (Fin k → Fin 4) → (Fin r → ℝ) → C
  D : Fin k → ℝ → C → Bool
  R : Fin r → ℝ → C → Bool
  first : ∀ (x : Fin k → ℝ) v i z b, obs (x i) z b → D i z (F (fun j => E j (x j)) v) = b
  rest : ∀ x : Fin k → ℝ, localRead (1/10) (F (fun j => E j (x j))) R

variable {k r : ℕ} {C : Type}

def send (P : Code k r C) (x : Fin k → ℝ) := P.F (fun i => P.E i (x i))

theorem changeOne (P : Code k r C) (x : Fin k → ℝ) (i : Fin k) (y : ℝ)
    (same : P.E i y = P.E i (x i)) :
    send P (Function.update x i y) = send P x := by
  unfold send
  congr 1
  funext j
  by_cases h : j = i
  · subst j; simpa using same
  · simp [h]

theorem separate (P : Code k r C) (x y : Fin k → ℝ) (i : Fin k)
    (h : conflict (P.E i) (P.E i (x i)) (P.E i (y i))) (v w : Fin r → ℝ) :
    send P x v ≠ send P y w := by
  obtain ⟨a,b,z,s,t,ha,hb,p,q,ne⟩ := h
  have u := P.first (Function.update x i a) v i z s (by simpa using p)
  have l := P.first (Function.update y i b) w i z t (by simpa using q)
  change P.D i z (send P _ v) = s at u
  change P.D i z (send P _ w) = t at l
  rw [changeOne P x i a ha] at u
  rw [changeOne P y i b hb] at l
  intro e
  exact ne (u.symm.trans ((congrArg (P.D i z) e).trans l))

theorem triple (P : Code k r C) (i : Fin k) :
    ∃ t : Fin 3 → ℝ, ∀ a b, a ≠ b → conflict (P.E i) (P.E i (t a)) (P.E i (t b)) := by
  have loop (a) : ¬ conflict (P.E i) a a := by
    intro h
    obtain ⟨x,_,_,_,_,hx,_⟩ := id h
    subst a
    exact separate P (fun _ => x) (fun _ => x) i h (fun _ => 0) (fun _ => 0) rfl
  obtain ⟨t,ht⟩ := triangle (P.E i) loop
  have used (a) : ∃ x, P.E i x = t a := by
    obtain ⟨x,_,_,_,_,hx,_⟩ := ht a (if a = 0 then 1 else 0) (by split <;> omega)
    exact ⟨x,hx⟩
  choose f hf using used
  exact ⟨f,fun a b ne => by rw [hf,hf]; exact ht a b ne⟩

theorem product [Fintype C] (P : Code k r C) (m : ℕ)
    (bound : ∀ {A : Type} [Fintype A] (e : (Fin r → ℝ) → A) (d : Fin r → ℝ → A → Bool),
      localRead (1/10) e d → m ≤ Fintype.card A) :
    3^k * m ≤ Fintype.card C := by
  classical
  choose t ht using triple P
  let X (a : Fin k → Fin 3) := fun i => t i (a i)
  let S (a : Fin k → Fin 3) := Set.range (send P (X a))
  have count (a) : m ≤ Fintype.card ↥(S a) :=
    bound (fun v => (⟨send P (X a) v,v,rfl⟩ : ↥(S a))) (fun j z c => P.R j z c.val) (P.rest (X a))
  let f : (Σ a : Fin k → Fin 3, ↥(S a)) → C := fun u => u.2.val
  have inj : Function.Injective f := by
    rintro ⟨a,u⟩ ⟨b,v⟩ h
    change u.val = v.val at h
    have eq : a = b := by
      funext i
      by_contra ne
      obtain ⟨x,hx⟩ := u.property
      obtain ⟨y,hy⟩ := v.property
      exact separate P (X a) (X b) i (ht i _ _ ne) x y (hx.trans (h.trans hy.symm))
    subst b
    exact congrArg (Sigma.mk a) (Subtype.ext h)
  have H := Fintype.card_le_of_injective f inj
  rw [Fintype.card_sigma] at H
  exact le_trans (by simpa [Fintype.card_fun] using
    (Finset.sum_le_sum (s := Finset.univ) (fun a _ => count a))) H

theorem lowerBound [Fintype C] (P : Code k r C) :
    3^k * lower r ≤ Fintype.card C := product P _ (fun e d h => fixedTenth r e d h)

def attach (k : ℕ) (e : (Fin r → ℝ) → C) (d : Fin r → ℝ → C → Bool)
    (h : localRead (1/10) e d) : Code k r ((Fin k → Fin 3) × C) where
  E _ x := Fin.castSucc (trit x)
  F a v := (fun i => ⟨(a i).val % 3,by omega⟩,e v)
  D i z c := readTrit z (c.1 i)
  R i z c := d i z c.2
  first := by
    intro x v i z b p
    have eq : (⟨(trit (x i)).castSucc.val % 3,by omega⟩ : Fin 3) = trit (x i) := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt (trit (x i)).isLt
    simpa only [eq] using tritWorks (x i) z b p
  rest _ := h

theorem upper (k r d : ℕ) (hr : 0 < r) (hd : 5^r ≤ d*2^r) :
    ∃ P : Code k r ((Fin k → Fin 3) × Fin (d*(3*r))),
    ∃ f : Rate.Grid r → Fin (d*(3*r)), ∀ a v,
      (P.F a v).2 = f (fun i => bin (v i)) ∧
      (P.F a v).1 = (fun i => ⟨(a i).val % 3,by omega⟩) := by
  obtain ⟨f,D,h⟩ := Rate.binRate r d hr hd
  exact ⟨attach k _ D h,f,fun _ _ => ⟨rfl,rfl⟩⟩

theorem exchange (r a t : ℕ) : 3^a * lower (r+t) ≤ 3^(a+t) * lower r := by
  induction t with
  | zero => simp
  | succ t ih =>
    have next (j : ℕ) : lower (j+1) ≤ 3*lower j := by rw [lower]; omega
    rw [← Nat.add_assoc,← Nat.add_assoc,pow_succ]
    calc
      _ ≤ 3^a * (3*lower (r+t)) := Nat.mul_le_mul_left _ (next _)
      _ = (3^a * lower (r+t))*3 := by ring
      _ ≤ _ := by rw [mul_right_comm (3^(a+t))]; exact Nat.mul_le_mul_right _ ih

theorem threshold [Fintype C] (P : Code k r C) (a n : ℕ) (hk : a ≤ k) (hn : k+r = a+n) :
    3^a * lower n ≤ Fintype.card C := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show n = r+t by omega]
  exact (exchange r a t).trans (lowerBound P)

theorem nine [Fintype C] (P : Code k r C) (hn : k+r = 9) (size : Fintype.card C ≤ 2^13) :
    7 ≤ r := by
  by_contra! h
  have H := (threshold P 3 6 (by omega) (by omega)).trans size
  exact (by decide : ¬ 3^3 * lower 6 ≤ 2^13) H

theorem volume (r : ℕ) : 3 * 5^r ≤ lower (r+1) * 2^r := by
  induction r with
  | zero => decide
  | succ r ih =>
    have step (j : ℕ) : lower j * 5 ≤ lower (j+1)*2 := by rw [lower]; omega
    calc
      _ = (3 * 5^r) * 5 := by ring
      _ ≤ lower (r+1) * 2^r * 5 := Nat.mul_le_mul_right _ ih
      _ = (lower (r+1) * 5) * 2^r := by ring
      _ ≤ (lower (r+1+1) * 2) * 2^r := Nat.mul_le_mul_right _ (step _)
      _ = _ := by ring

theorem slope [Fintype C] (P : Code k r C) :
    3^(k+r) * 5^r ≤ Fintype.card C * 6^r := by
  have h : 5^r ≤ lower r * 2^r := by
    cases r with
    | zero => decide
    | succ j =>
      rw [pow_succ,pow_succ]
      have v := Nat.mul_le_mul_right 2 (volume j)
      nlinarith [Nat.zero_le (5^j)]
  calc
    _ ≤ 3^(k+r) * (lower r * 2^r) := Nat.mul_le_mul_left _ h
    _ = 3^k * lower r * 6^r := by rw [pow_add,show (6:ℕ) = 3*2 by decide,mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (lowerBound P)

set_option exponentiation.threshold 2500 in
theorem thousand [Fintype C] (P : Code k r C) (hn : k+r = 1024)
    (size : Fintype.card C ≤ 2^1366) : 979 ≤ r := by
  by_contra! h
  have H := (threshold P 46 (977+1) (by omega) (by omega)).trans size
  have bad : (2:ℕ)^1366 * 2^977 < 3^46 * (3 * 5^977) := by decide
  have aux (s : ℕ) (u : 3^46 * lower (s+1) ≤ 2^1366) :
      3^46 * (3 * 5^s) ≤ 2^1366 * 2^s := by
    calc
      _ ≤ 3^46 * (lower (s+1) * 2^s) := Nat.mul_le_mul_left _ (volume s)
      _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ u
  exact bad.not_ge (aux 977 H)

end
end DeepThought.Mixed
