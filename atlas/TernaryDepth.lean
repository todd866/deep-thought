import Mathlib
namespace DeepThought.TernaryDepth
open Function

-- Sequential choices of delay advance the sampled phase by two moves.
theorem saturated {Y : Type} [Fintype Y] {M : ℕ} (size : Fintype.card Y = M)
    (pos : 0 < M) (g : ℕ → Y)
    (windows : ∀ t, Injective (fun i : Fin M => g (t+i))) (t : ℕ) :
    g (t+M) = g t := by
  have onto := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨windows t,by rw [Fintype.card_fin,size]⟩
  obtain ⟨i,e⟩ := onto.2 (g (t+M))
  change g (t+i.val) = g (t+M) at e
  by_cases h : i.val = 0
  · simpa [h] using e.symm
  · have eq : (⟨i.val-1,by omega⟩ : Fin M) = ⟨M-1,by omega⟩ := by
      apply windows (t+1)
      dsimp
      rwa [show t+1+(i.val-1) = t+i.val by omega,show t+1+(M-1) = t+M by omega]
    have := congrArg Fin.val eq
    dsimp at this
    omega

variable {Y : Type}
def shift (g : ℕ → Y) (t : ℕ) := g (t+1)

theorem advance (n : ℕ) (g : ℕ → Y) (t : ℕ) : (shift^[n] g) t = g (t+n) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply']
    change (shift^[n] g) (t+1) = _
    rw [ih,show t+1+n = t+n.succ by omega]

noncomputable def period (g : ℕ → Y) := minimalPeriod shift g

theorem divides (g : ℕ → Y) (m : ℕ) :
    period g ∣ m ↔ ∀ t, g (t+m) = g t := by
  unfold period
  rw [← isPeriodicPt_iff_minimalPeriod_dvd]
  change shift^[m] g = g ↔ _
  rw [funext_iff]
  simp only [advance]

-- Any block spanning more than 3^j values needs a coordinate whose
-- least display period is at least 3^(j+1).
theorem depth {I : Type} (g : ℕ → I → Y) (k j : ℕ)
    (cyc : ∀ t, g (t+3^k) = g t)
    (many : ∀ m : ℕ, (∀ t, g (t+m) = g t) → m ≠ 3^j) :
    ∃ i, 3^(j+1) ≤ period (fun t => g t i) := by
  by_contra! bad
  apply many (3^j) _ rfl
  intro t
  funext i
  have dvd := (divides (fun t => g t i) (3^k)).mpr (fun n => congrFun (cyc n) i)
  obtain ⟨a,_,eq⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp dvd
  have lt := bad i
  rw [eq] at lt
  have le := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp lt
  apply (divides (fun t => g t i) (3^j)).mp _ t
  rw [eq]
  exact Nat.pow_dvd_pow 3 (by omega)

theorem block {I : Type} [Fintype I] (g : ℕ → I → Fin 3) (k j : ℕ)
    (cyc : ∀ t, g (t+3^k) = g t) (size : j < Fintype.card I)
    (onto : Surjective g) :
    ∃ i, 3^(j+1) ≤ period (fun t => g t i) := by
  apply depth g k j cyc
  rintro _ h rfl
  have loop : IsPeriodicPt shift (3^j) g := isPeriodicPt_iff_minimalPeriod_dvd.mpr
    ((divides g _).mpr h)
  have cover : Surjective (fun i : Fin (3^j) => g i.val) := by
    intro y
    obtain ⟨n,rfl⟩ := onto y
    refine ⟨⟨n % (3^j),Nat.mod_lt _ (by positivity)⟩,?_⟩
    simpa [advance] using congrFun (loop.iterate_mod_apply n) 0
  classical
  have c := Fintype.card_le_of_surjective _ cover
  simp only [Fintype.card_fun,Fintype.card_fin] at c
  exact (Nat.pow_lt_pow_right (by decide : 1 < 3) size).not_ge c

theorem hidden {S : Type} [Fintype S] (f : S → S) (x : S) (read : S → Y)
    (g : ℕ → Y) (realise : ∀ t, g t = read (f^[t] x))
    (m : ℕ) (pos : 0 < m) (cyc : ∀ t, g (t+m) = g t) :
    period g ≤ Fintype.card S := by
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card S+1) => f^[k.val] x) (by simp)
  have pair : ∃ a b : ℕ, a < b ∧ b ≤ Fintype.card S ∧ f^[a] x = f^[b] x := by
    rcases lt_or_gt_of_ne ne with l|l
    · exact ⟨i,j,l,by omega,eq⟩
    · exact ⟨j,i,l,by omega,eq.symm⟩
  obtain ⟨a,b,lt,le,e⟩ := pair
  have rep (t k : ℕ) : g (t+k*m) = g t := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,← add_assoc,cyc,ih]
  have d : period g ∣ b-a := by
    apply (divides g _).mpr
    intro t
    have big := Nat.le_mul_of_pos_right a pos
    rw [← rep (t+(b-a)) a,← rep t a,realise,realise]
    rw [show t+(b-a)+a*m = (t+a*m-a)+b by omega,iterate_add_apply,← e,
        ← iterate_add_apply,Nat.sub_add_cancel (by omega)]
  exact (Nat.le_of_dvd (by omega) d).trans (by omega)

end DeepThought.TernaryDepth
