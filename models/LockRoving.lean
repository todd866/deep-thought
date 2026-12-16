import LockTurn

/-! One driven phase at a time suffices to rewrite every weak channel.
The other channels are at equilibrium outside their assigned slots. -/
namespace DeepThought.LockRoving
open Real LockBudget LockPulse LockTurn Finset
noncomputable section

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Paths (n : ℕ) := Fin n → ℝ → ℝ

variable {n : ℕ} {g : Fin n → ℝ} {ε L : ℝ} {b c : Word n}

def Live (g : Fin n → ℝ) (x : Paths n) (i : Fin n) (t : ℝ) :=
  deriv (x i) t + g i * sin (2*x i t) ≠ 0

def Serial (g : Fin n → ℝ) (x : Paths n) :=
  ∀ t, 0 ≤ t → ∀ i j, Live g x i t → Live g x j t → i = j

def Run (g : Fin n → ℝ) (ε : ℝ) (b : Word n) (x : Paths n) :=
  ∀ i, Prepared (g i) ε (b i) (x i)

def schedule (L : ℝ) (b c : Word n) : Paths n := fun i => turn L i.val (b i) (c i)

theorem room (g : Fin n → ℝ) (ε : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ i, g i < ε → 2*π/L + g i ≤ ε := by
  let W := univ.filter fun i => g i < ε
  by_cases h : W.Nonempty
  · obtain ⟨k,hk,w⟩ := W.exists_max_image g h
    have small : g k < ε := (mem_filter.mp hk).2
    have gap := sub_pos.mpr small
    refine ⟨2*π/(ε-g k),by positivity,fun i hi => ?_⟩
    have eq : 2*π/(2*π/(ε-g k)) = ε-g k := by field_simp
    rw [eq]
    linarith [w i (mem_filter.mpr ⟨mem_univ _,hi⟩)]
  · exact ⟨1,one_pos,fun i hi => (h ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩).elim⟩

theorem arrange (hg : ∀ i, 0 ≤ g i) (he : 0 ≤ ε) (pos : 0 < L)
    (cost : ∀ i, g i < ε → 2*π/L + g i ≤ ε) (weak : ∀ i, b i ≠ c i → g i < ε) :
    Run g ε b (schedule L b c) ∧ Serial g (schedule L b c) ∧
    (∀ i t, Live g (schedule L b c) i t → b i ≠ c i) ∧
    (∀ i, schedule L b c i (n*L) = centre (c i)) := by
  have info (i : Fin n) (t : ℝ) :
      ∃ v, HasDerivAt (schedule L b c i) v t ∧
        |v + g i * sin (2*schedule L b c i t)| ≤ ε ∧
        (Live g (schedule L b c) i t → b i ≠ c i ∧
          (i.val:ℝ) < t/L ∧ t/L < (i.val:ℝ)+1) := by
    by_cases eq : b i = c i
    · unfold Live schedule
      rw [eq]
      obtain ⟨v,hv,ha,zero⟩ := constant (L := L) (g := g i) he i.val (c i) t
      exact ⟨v,hv,ha,fun ne => (ne (by rwa [hv.deriv])).elim⟩
    · obtain ⟨v,hv,ha,hit⟩ := motion (hg i) pos (cost i (weak i eq)) i.val (b i) (c i) t
      exact ⟨v,hv,ha,fun ne => ⟨eq,hit (by unfold Live schedule at ne; rwa [hv.deriv] at ne)⟩⟩
  refine ⟨fun i => ⟨fun t _ => ?_,?_⟩,?_,?_,fun i => finish pos i.isLt _ _⟩
  · obtain ⟨v,hv,hb,_⟩ := info i t
    exact ⟨v,hv,hb⟩
  · simp [schedule,start]; positivity
  · intro t _ i j a d
    have e := ((info i t).choose_spec.2.2 a).2
    have f := ((info j t).choose_spec.2.2 d).2
    have lo : (i.val:ℝ) < j.val+1 := e.1.trans f.2
    have hi : (j.val:ℝ) < i.val+1 := f.1.trans e.2
    have a' : i.val < j.val+1 := by exact_mod_cast lo
    have b' : j.val < i.val+1 := by exact_mod_cast hi
    exact Fin.ext (by omega)
  · exact fun i t h => ((info i t).choose_spec.2.2 h).1

def Meet (g : Fin n → ℝ) (ε : ℝ) (allowed : Paths n → Prop) (b c : Word n) :=
  ∃ T : ℝ, 0 ≤ T ∧ ∃ x y, Run g ε b x ∧ Run g ε c y ∧ allowed x ∧ allowed y ∧
    ∀ i, x i T = y i T

theorem agrees {allowed : Paths n → Prop} (hg : ∀ i, 0 ≤ g i)
    (h : Meet g ε allowed b c) (i : Fin n) (strong : ε ≤ g i) : b i = c i := by
  obtain ⟨_,ht,x,y,hx,hy,_,_,same⟩ := h
  rw [← recover (hg i) strong (hx i) ht,← recover (hg i) strong (hy i) ht,same i]

theorem sharp (hg : ∀ i, 0 ≤ g i) (he : 0 ≤ ε) :
    Meet g ε (Serial g) b c ↔ ∀ i, ε ≤ g i → b i = c i := by
  refine ⟨agrees hg,fun h => ?_⟩
  obtain ⟨L,pos,cost⟩ := room g ε
  have weak : ∀ i, b i ≠ c i → g i < ε :=
    fun i ne => lt_of_not_ge (fun strong => ne (h i strong))
  obtain ⟨a,x,_,e⟩ := arrange hg he pos cost weak
  obtain ⟨d,y,_,f⟩ := arrange (b := c) (c := c) hg he pos cost (by simp)
  exact ⟨n*L,by positivity,_,_,a,d,x,y,fun i => (e i).trans (f i).symm⟩

end
end DeepThought.LockRoving
