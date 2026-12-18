import QuarterTiming
namespace DeepThought.QuarterAdaptive
open DeepThought.QuarterCircle DeepThought.QuarterLoop DeepThought.QuarterSchedule
open DeepThought.QuarterPair DeepThought.QuarterExact DeepThought.QuarterTiming
open DeepThought.QuarterSample DeepThought.QuarterInterpolate Real
noncomputable section

abbrev Policy := (ℕ → M) → ℕ → unitInterval
def causal (P : Policy) := ∀ (Y Z : ℕ → M) (i : ℕ),
  (∀ j < i, Y j = Z j) → P Y i = P Z i

theorem agree {L G : ℕ → ℝ} (r d : ℝ) (D i : ℕ) (h : ∀ j < i, L j = G j) :
    record r d L D i = record r d G D i := by
  have eq : reach d L i = reach d G i := by
    induction i with
    | zero => rfl
    | succ n ih => rw [reach,reach,ih (fun j hj => h j (by omega)),h n (by omega)]
  have e : travelSum L i = travelSum G i :=
    Finset.sum_congr rfl (fun j hj => h j (Finset.mem_range.mp hj))
  unfold record
  rw [eq,e]

theorem feedback {P : Policy} (hp : causal P) (r V d : ℝ) (N D : ℕ) :
    ∃ Y, record r d (lengths r V (P Y) N) D = Y := by
  let F := fun Y => record r d (lengths r V (P Y) N) D
  have dep (Y Z : ℕ → M) (i : ℕ)
      (e : ∀ j < i, j < N → Y j = Z j) : F Y i = F Z i := by
    apply agree
    intro j hj
    unfold lengths
    split
    · rename_i h
      rw [gap,gap,hp Y Z j (fun k hk => e k (by omega) (by omega)),
        hp Y Z (j+1) (fun k hk => e k (by omega) (by omega))]
    · rfl
  have finite (m : ℕ) : ∃ Y, ∀ j < m, F Y j = Y j := by
    induction m with
    | zero => exact ⟨fun _ => 0,by simp⟩
    | succ n ih =>
      obtain ⟨Y,h⟩ := ih
      exact ⟨F Y,fun j hj => dep (F Y) Y j (fun k hk _ => h k (by omega))⟩
  obtain ⟨Y,h⟩ := finite N
  exact ⟨F Y,funext fun i => dep (F Y) Y i (fun j _ hj => h j hj)⟩

def adaptive {r : ℝ} (hr : 0 < r) (small : r ≤ 1/2) (V d : ℝ) (n K : ℕ) :=
  ∃ P : Policy, causal P ∧ (∀ Y, timed (P Y) n) ∧
    ∀ (A : X (r^2)) (Y : ℕ → M) (a b : ℤ),
      possible hr small A V d (P Y) (n+1) Y a →
      possible hr small A V d (P Y) (n+1) Y b → b-a ≤ K

theorem noAdvantage {r V d : ℝ} (hr : 0 < r) (small : r ≤ 1/2)
    (hv : 0 ≤ V) (hd : 0 ≤ d) (cap : 2*d < 1) (n K : ℕ) :
    adaptive hr small V d n K ↔
    ∃ τ, timed τ n ∧ guarantees hr small V d τ n K := by
  constructor
  · rintro ⟨P,hp,times,g⟩
    by_contra fail
    obtain ⟨Y,eq⟩ := feedback hp r V d (n+1) (K+1)
    have ht := times Y
    have bad : ¬ capacity r V d (P Y) (n+1) ≤ (K:ℤ) := by
      intro h
      exact fail ⟨P Y,ht,fun _ _ _ _ p q => (bound hv hd cap p q).trans h⟩
    have high : ((K+1:ℕ):ℤ) ≤ capacity r V d (P Y) (n+1) := by omega
    obtain ⟨u,v⟩ := le_min_iff.mp high
    let L := lengths r V (P Y) (n+1)
    have e : ((K+1:ℕ):ℝ) ≤ reach d L (n+1) := by simpa using Int.le_floor.mp u
    obtain ⟨a,b,width,ok⟩ := prescribed hd cap
      (lengthsNonneg (r := r) hv ht.2.2) r (n+1) (K+1) e v
    rw [eq] at ok
    have size (i : ℕ) (hi : i < n+1) : L i*π ≤ gap V (r^2) (P Y) i := by
      simp [L,lengths,hi,pi_pos.ne']
    have ab : a ≤ b := by omega
    have p := continuousWitness hr small ht.1 ht.2.1 ht.2.2 size (ok a le_rfl ab)
    have q := continuousWitness hr small ht.1 ht.2.1 ht.2.2 size (ok b ab le_rfl)
    have z := g (state hr small 0) Y a b p q
    omega
  · rintro ⟨τ,h,g⟩
    exact ⟨fun _ => τ,fun _ _ _ _ => rfl,fun _ => h,g⟩

theorem adaptiveIff {r V d : ℝ} (hr : 0 < r) (small : r ≤ 1/2)
    (hv : 0 ≤ V) (hd : 0 ≤ d) (cap : 2*d < 1) (n K : ℕ) :
    adaptive hr small V d n K ↔
    total r V < QuarterDesign.ceilingFor d n K ∨ 2*⌊total r V/2⌋ ≤ (K:ℤ) :=
  (noAdvantage hr small hv hd cap n K).trans (designIff hr small hv hd cap n K)

end
end DeepThought.QuarterAdaptive
