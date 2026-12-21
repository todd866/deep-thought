import RankNoise
namespace DeepThought.RankBias
open DeepThought.PulseRank DeepThought.PulseBox DeepThought.RankNoise Real
noncomputable section

def bank (t g b : ℝ) (i : ℕ) := g * signal t i + b

def contrast (s : ℕ → ℝ) (i : ℕ) :=
  ((s 1 - s 9) / √3) * cos ((i+1:ℝ)*(π/12)) -
  ((s 1 - s 5) + (s 9 - s 5)) * sin ((i+1:ℝ)*(π/12))

theorem reconstruct (t g b : ℝ) (i : ℕ) :
    contrast (bank t g b) i = g * signal t i := by
  have a : signal t 1 = sin t * (√3/2) - cos t * (1/2) := by
    unfold signal
    rw [show ((1:ℕ)+1:ℝ)*(π/12) = π/6 by ring, sin_sub, cos_pi_div_six, sin_pi_div_six]
  have c : signal t 5 = -cos t := by
    unfold signal
    rw [show ((5:ℕ)+1:ℝ)*(π/12) = π/2 by norm_num; ring, sin_sub, cos_pi_div_two, sin_pi_div_two]
    ring
  have e : signal t 9 = sin t * (-(√3/2)) - cos t * (1/2) := by
    unfold signal
    rw [show ((9:ℕ)+1:ℝ)*(π/12) = π-π/6 by norm_num; ring, sin_sub,
      cos_pi_sub, sin_pi_sub, cos_pi_div_six, sin_pi_div_six]
  have p : (bank t g b 1 - bank t g b 9) / √3 = g * sin t := by
    rw [div_eq_iff (by positivity : (√3:ℝ) ≠ 0)]
    unfold bank
    rw [a,e]
    ring
  have q : (bank t g b 1 - bank t g b 5) + (bank t g b 9 - bank t g b 5) = g * cos t := by
    unfold bank
    rw [a,c,e]
    ring
  rw [contrast,p,q,signal,sin_sub]
  ring

theorem sameRank (t g b : ℝ) (hg : 0 < g) :
    rank (contrast (bank t g b)) = rank (signal t) := by
  unfold rank
  simp only [reconstruct, mul_pos_iff_of_pos_left hg]

def observe (t g b : Times 2) : Samples := fun k => bank (t k) (g k) (b k)
def corrected (s : Samples) := readout (fun k => contrast (s k))

theorem fullMargin (g b : Times 2) (hg : ∀ k, 0 < g k) :
    Robust π (π/24) write (fun t => corrected (observe t g b)) := by
  have e : (fun t => corrected (observe t g b)) = decode := by
    funext t
    simp only [corrected,observe,readout,sameRank _ _ _ (hg _),decode]
  rw [e]
  exact robust

def signs (s : Samples) := fun k i => decide (0 < s k i)

theorem saturation (t : Times 2) :
    signs (observe t (fun _ => 1) (fun _ => 2)) = fun _ _ => true := by
  funext k i
  simp only [signs,observe,bank,signal]
  apply decide_eq_true
  linarith [neg_one_le_sin (t k - (i+1:ℝ)*(π/12))]

theorem lost : ¬ ∃ D : (Fin 2 → ℕ → Bool) → Fin 128, ∀ a,
    D (signs (observe (write a) (fun _ => 1) (fun _ => 2))) = a := by
  rintro ⟨D,h⟩
  simp only [saturation] at h
  exact (by decide : (0 : Fin 128) ≠ 1) ((h 0).symm.trans (h 1))

-- Every pair can be normalised to one of three possible observations.
theorem normalise (x y : ℝ) :
    ∃ j : Fin 3, ∃ g b : ℝ, 0 < g ∧ g*x+b = 0 ∧ g*y+b = (j.val:ℝ)-1 := by
  rcases lt_trichotomy x y with h|h|h
  · refine ⟨2,1/(y-x),-(1/(y-x)*x),by exact div_pos one_pos (by linarith),by ring,?_⟩
    norm_num
    field_simp
    ring
  · subst y
    exact ⟨1,1,-x,one_pos,by ring,by norm_num⟩
  · refine ⟨0,1/(x-y),-(1/(x-y)*x),by exact div_pos one_pos (by linarith),by ring,?_⟩
    norm_num
    field_simp
    ring

theorem pairLimit {M : Type} [Fintype M] (x y : M → ℝ) (D : ℝ → ℝ → M)
    (h : ∀ a g b, 0 < g → D (g*x a+b) (g*y a+b) = a) :
    Fintype.card M ≤ 3 := by
  choose f g b p u v using fun a => normalise (x a) (y a)
  have back (a : M) : D 0 ((f a).val-1:ℝ) = a := by
    simpa only [u a,v a] using h a (g a) (b a) (p a)
  have inj : Function.Injective f := by
    intro a c e
    exact (back a).symm.trans (by rw [e]; exact back c)
  simpa using Fintype.card_le_of_injective f inj

theorem twelve (j : Fin 12) (t g b : ℝ) (hg : 0 < g)
    (ht : |t - centre j.val| < π/24) :
    rank (contrast (bank t g b)) = j.val := by
  rw [sameRank _ _ _ hg, count _ j.isLt t ht]

theorem noPair (x y : Fin 12 → ℝ) :
    ¬ ∃ D : ℝ → ℝ → Fin 12, ∀ a g b, 0 < g → D (g*x a+b) (g*y a+b) = a := by
  rintro ⟨D,h⟩
  have z := pairLimit x y D h
  norm_num at z

end
end DeepThought.RankBias
