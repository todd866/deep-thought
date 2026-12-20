import AnytimeMajority
import Convention
namespace DeepThought.ParityMajority
open AnytimeMajority
variable {S : Type} {m : ℕ} {s : List Bool → S} {f : ℕ → S → Bool}

def watches (m : ℕ) (s : List Bool → S) (f : ℕ → S → Bool) :=
  timed (2*m+1) s (fun k => f (k%2))

theorem oddRead (h : watches m s f) (v : Bool) (i : ℕ) (hi : i ≤ 2*m+1)
    (odd : i%2 = 1) : f 1 (s (List.replicate i v)) = v := by
  have a := h (List.replicate i v) (by simpa using hi) v (by simp [counts]; omega)
  simpa only [List.length_replicate,odd] using a

theorem noEven (r : autonomous s) (h : watches m s f) (v : Bool) (i : ℕ)
    (lo : 0 < i) (hi : i ≤ 2*m+1) (even : i%2 = 0) :
    s (List.replicate i v) ≠ s [] := by
  intro e
  have d := congrArg (f 1) ((r _ _ [!v]).mpr e)
  have p := h (List.replicate i v ++ [!v]) (by simp; omega) v (by
    rw [List.count_append,List.count_append,counts]
    cases v <;> simp <;> omega)
  simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil,
    show (i+1)%2 = 1 by omega] at p
  rw [p] at d
  have ne : v ≠ !v := by cases v <;> decide
  exact ne (d.trans (oddRead h (!v) 1 (by omega) rfl))

theorem strip (r : autonomous s) (v : Bool) (i j : ℕ) (lt : i < j)
    (e : s (List.replicate i v) = s (List.replicate j v)) :
    s (List.replicate (j-i) v) = s [] := by
  apply (r _ _ (List.replicate i v)).mp
  rw [← List.replicate_add,show j-i+i=j by omega,List.nil_append]
  exact e.symm

def runs (m : ℕ) (s : List Bool → S) (p : Bool × Fin (m+1)) :=
  s (List.replicate (2*p.2.val+1) p.1)

theorem distinct (r : autonomous s) (h : watches m s f) :
    Function.Injective (runs m s) := by
  rintro ⟨v,i⟩ ⟨w,j⟩ e
  change s (List.replicate (2*i.val+1) v) = s (List.replicate (2*j.val+1) w) at e
  have a := congrArg (f 1) e
  rw [oddRead h _ _ (by omega) (by omega),oddRead h _ _ (by omega) (by omega)] at a
  subst w
  rcases lt_trichotomy i.val j.val with p|p|p
  · exact (noEven r h v _ (by omega) (by omega) (by omega)
      (strip r v (2*i.val+1) (2*j.val+1) (by omega) e)).elim
  · rw [Fin.ext p]
  · exact (noEven r h v _ (by omega) (by omega) (by omega)
      (strip r v (2*j.val+1) (2*i.val+1) (by omega) e.symm)).elim

theorem forcedReturn (r : autonomous s) (h : watches m s f) (pos : 0 < m)
    (all : Function.Surjective (runs m s)) (v : Bool) : s [!v,v] = s [] := by
  obtain ⟨⟨w,i⟩,e⟩ := all (s [!v,v,v])
  change s (List.replicate (2*i.val+1) w) = s [!v,v,v] at e
  have a := congrArg (f 1) e
  have b : f 1 (s [!v,v,v]) = v := by
    simpa using h [!v,v,v] (by simp; omega) v (by cases v <;> decide)
  rw [oddRead h _ _ (by omega) (by omega),b] at a
  subst w
  by_cases z : i.val = 0
  · rw [z] at e
    exact (r [!v,v] [] [v]).mp e.symm
  rw [show 2*i.val+1 = (2*i.val-1)+2 by omega,List.replicate_add] at e
  have d := (r (List.replicate (2*i.val-1) v) [!v] [v,v]).mp e
  have c := congrArg (f 1) d
  rw [oddRead h _ _ (by omega) (by omega)] at c
  have ne : v ≠ !v := by cases v <;> decide
  exact (ne (c.trans (oddRead h (!v) 1 (by omega) rfl))).elim

theorem lower [Fintype S] (r : autonomous s) (h : watches m s f) (pos : 0 < m) :
    2*m+3 ≤ Fintype.card S := by
  by_contra small
  have a := Fintype.card_le_of_injective _ (distinct r h)
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at a
  have all := ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨distinct r h,by simp; omega⟩).2
  let v := !(f 1 (s []))
  have ne : v ≠ f 1 (s []) := by unfold v; cases f 1 (s []) <;> decide
  have away (i : ℕ) (lo : 0 < i) (hi : i ≤ 2*m+1) : s (List.replicate i v) ≠ s [] := by
    by_cases b : i%2 = 0
    · exact noEven r h v i lo hi b
    intro e
    exact ne ((oddRead h v i hi (by omega)).symm.trans (congrArg (f 1) e))
  let orbit := fun i : Fin (2*m+2) => s (List.replicate i.val v)
  have inj : Function.Injective orbit := by
    intro i j e
    rcases lt_trichotomy i.val j.val with p|p|p
    · exact (away (j.val-i.val) (by omega) (by omega) (strip r v _ _ p e)).elim
    · exact Fin.ext p
    · exact (away (i.val-j.val) (by omega) (by omega) (strip r v _ _ p e.symm)).elim
  obtain ⟨k,e⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj,by rw [Fintype.card_fin]; omega⟩).2 (s [!v])
  change s (List.replicate k.val v) = s [!v] at e
  by_cases last : k.val = 2*m+1
  · have d := congrArg (f 1) e
    rw [oddRead h _ _ (by omega) (by omega)] at d
    have diff : v ≠ !v := by cases v <;> decide
    exact diff (d.trans (oddRead h (!v) 1 (by omega) rfl))
  apply away (k.val+1) (by omega) (by omega)
  rw [List.replicate_add]
  exact ((r _ _ [v]).mpr e).trans (forcedReturn r h pos all v)

abbrev RingState (m : ℕ) := ZMod (2*m+3)
def phase (m : ℕ) (x : List Bool) : RingState m :=
  (x.count true : RingState m) - x.count false
def decode (m p : ℕ) (z : RingState m) := decide (z.val%2 = p)

theorem rotate (m : ℕ) (x y : List Bool) :
    phase m (x ++ y) = phase m x + phase m y := by
  simp only [phase,List.count_append,Nat.cast_add]
  abel

theorem attained (m : ℕ) : Fintype.card (RingState m) = 2*m+3 ∧
    autonomous (phase m) ∧ watches m (phase m) (decode m) := by
  refine ⟨ZMod.card _,?_,?_⟩
  · intro x y t
    rw [rotate,rotate,add_left_inj]
  intro x len v h
  have sum := AnytimeMajority.split x
  simp only [decode,phase]
  cases v
  · change x.count true < x.count false at h
    have step : ((x.count true : RingState m) - x.count false) =
        ((2*m+3+x.count true-x.count false : ℕ) : RingState m) := by
      rw [Nat.cast_sub (by omega : x.count false ≤ 2*m+3+x.count true),
        Nat.cast_add,ZMod.natCast_self,zero_add]
    apply decide_eq_false
    rw [step,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : 2*m+3+x.count true-x.count false < 2*m+3)]
    omega
  · change x.count false < x.count true at h
    apply decide_eq_true
    rw [← Nat.cast_sub h.le,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : x.count true-x.count false < 2*m+3)]
    omega

open Turnover Convention

/-- Compare one member's current incident-edge parity to its initial value. -/
def signal (j : Site) (g : Graph) (events : List Site) :=
  (parity (star j g) ^^ parity (star j (evolve g events))).toNat

theorem pulse (j : Site) (g : Graph) (events : List Site) :
    signal j g events = events.length % 2 := by
  induction events generalizing g with
  | nil => simp [signal,evolve]
  | cons i l ih =>
    have t := ih (renewOne i g)
    unfold signal at t
    rw [phaseFlips] at t
    have flip : ∀ a b : Bool, (a ^^ b).toNat + ((!a) ^^ b).toNat = 1 := by decide
    have u := flip (parity (star j g)) (parity (star j (evolve (renewOne i g) l)))
    change (parity (star j g) ^^ parity (star j (evolve (renewOne i g) l))).toNat =
      (l.length + 1) % 2
    omega

theorem populationRead (m : ℕ) (j : Site) (g : Graph) (events : List Site)
    (votes : List Bool) (sync : votes.length = events.length)
    (cap : votes.length ≤ 2*m+1) (v : Bool) (wins : votes.count (!v) < votes.count v) :
    decode m (signal j g events) (phase m votes) = v := by
  rw [pulse,← sync]
  exact (attained m).2.2 votes cap v wins
end DeepThought.ParityMajority
