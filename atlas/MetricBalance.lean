import MetricHistory
namespace DeepThought.MetricBalance
open DeepThought.MetricHistory Finset
noncomputable section
variable {H V : Type} [Fintype H] [Nonempty H]

def smallest (h : H → ℕ) := Classical.choose (Finset.exists_min_image univ h univ_nonempty)

theorem leastSite (h : H → ℕ) (i : H) : h (smallest h) ≤ h i :=
  (Classical.choose_spec (Finset.exists_min_image univ h univ_nonempty)).2 i (mem_univ _)

def distribute : ℕ → H → ℕ
  | 0 => 0
  | t+1 => inc (distribute t) (smallest (distribute t))

theorem weight (t : ℕ) : ∑ i : H, distribute t i = t := by
  classical
  induction t with
  | zero => simp [distribute]
  | succ t ih =>
    let a := smallest (distribute t : H → ℕ)
    have q (i : H) : distribute (t+1) i = distribute t i + if i = a then 1 else 0 := by
      by_cases e : i = a <;> simp [distribute,inc,← show a = smallest (distribute t) from rfl,e]
    simp only [q,Finset.sum_add_distrib,ih]
    simp

theorem grows (i : H) : Monotone (fun t => distribute t i) := by
  classical
  apply monotone_nat_of_le_succ
  intro t
  simp only [distribute,inc,Function.update_apply]
  split
  · subst i; exact Nat.le_succ _
  · exact le_rfl

theorem close (t : ℕ) (i j : H) : distribute t i ≤ distribute t j + 1 := by
  classical
  induction t with
  | zero => simp [distribute]
  | succ t ih =>
    have g : distribute t j ≤ distribute (t+1) j := grows j (Nat.le_succ _)
    have e : distribute (t+1) i ≤ distribute t j + 1 := by
      rw [distribute,inc,Function.update_apply]
      split
      · exact Nat.succ_le_succ (leastSite _ j)
      · exact ih
    omega

theorem bounds (h : H → ℕ) (i : H) (v r : ℕ)
    (b : ∀ j, v ≤ h j + r ∧ h j ≤ v + r) :
    v ≤ distribute (∑ j, h j) i + r ∧ distribute (∑ j, h j) i ≤ v + r := by
  let t := ∑ j, h j
  have eq : ∑ j : H, distribute t j = ∑ j, h j := weight t
  change v ≤ distribute t i + r ∧ distribute t i ≤ v + r
  constructor
  · by_contra! bad
    apply (ne_of_lt _ ) eq
    apply Finset.sum_lt_sum
    · intro j _
      have l := close t j i
      have u := b j
      omega
    · exact ⟨i,mem_univ _,by have u := b i; omega⟩
  · by_contra! bad
    apply (ne_of_lt _) eq.symm
    apply Finset.sum_lt_sum
    · intro j _
      have l := close t i j
      have u := b j
      omega
    · exact ⟨i,mem_univ _,by have u := b i; omega⟩

def pack (h : V ⊕ H → ℕ) : V ⊕ H → ℕ :=
  Sum.elim (fun a => h (.inl a)) (distribute (∑ j : H, h (.inr j)))

theorem ordered {h k : V ⊕ H → ℕ} (e : h ≤ k) : pack h ≤ pack k := by
  rintro (a|i)
  · exact e (.inl a)
  · exact grows i (Finset.sum_le_sum (fun j _ => e (.inr j)))

variable (M N : Space (V ⊕ H))
def matchView :=
  (∀ a b : V, M.d (.inl a) (.inl b) = N.d (.inl a) (.inl b)) ∧
  ∀ (a : V) (i j : H), M.d (.inl a) (.inr i) = N.d (.inl a) (.inr j)

theorem valid (same : matchView M N) (h : V ⊕ H → ℕ) (l : legal M h) : legal N (pack h) := by
  have cross (a : V) (i : H) :
      pack h (.inl a) ≤ pack h (.inr i) + N.d (.inl a) (.inr i) ∧
      pack h (.inr i) ≤ pack h (.inl a) + N.d (.inl a) (.inr i) := by
    apply bounds (fun j => h (.inr j)) i (h (.inl a))
    intro j
    rw [← same.2 a j i]
    exact ⟨l _ _,by rw [M.symm]; exact l _ _⟩
  rintro (a|i) (b|j)
  · rw [← same.1]; exact l _ _
  · exact (cross a j).1
  · rw [N.symm]; exact (cross b i).2
  · by_cases e : i = j
    · subst i; exact Nat.le_add_right _ _
    · have p := N.pos (.inr i) (.inr j) (by simpa using e)
      exact le_trans (close _ i j) (Nat.add_le_add_left p _)

variable [Fintype V]
def counted (r : ℕ → V → ℕ) (w : ℕ → ℕ) :=
  ∃ h : ℕ → V ⊕ H → ℕ, h 0 = 0 ∧ (∀ t, Path M (h t) (h (t+1))) ∧
    (∀ t a, h t (.inl a) = r t a) ∧ ∀ t, ∑ j : H, h t (.inr j) = w t

theorem transfer (same : matchView M N) (r : ℕ → V → ℕ) (w : ℕ → ℕ)
    (p : counted M r w) : counted N r w := by
  obtain ⟨h,z,steps,obs,mass⟩ := p
  refine ⟨fun t => pack (h t),?_,?_,obs,?_⟩
  · change pack (h 0) = 0
    rw [z]
    funext i
    cases i <;> simp [pack,distribute]
  · intro t
    obtain ⟨a,b,c⟩ := ends M (steps t)
    exact (reach N _ _).mpr ⟨valid M N same _ a,valid M N same _ b,ordered c⟩
  · intro t
    simp only [pack,Sum.elim_inr,weight,mass]

theorem indistinguishable (same : matchView M N) (r : ℕ → V → ℕ) (w : ℕ → ℕ) :
    counted M r w ↔ counted N r w := by
  have rev : matchView N M := ⟨fun a b => (same.1 a b).symm,fun a i j => (same.2 a j i).symm⟩
  exact ⟨transfer M N same r w,transfer N M rev r w⟩

def adjacent (E : H → H → Prop) : Bool ⊕ H → Bool ⊕ H → Prop
  | .inl _, .inl _ => False
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True
  | .inr i, .inr j => E i j ∨ E j i

def fan (E : H → H → Prop) : Space (Bool ⊕ H) := by
  classical
  refine ⟨fun i j => if i = j then 0 else if adjacent E i j then 1 else 2,?_,?_,?_,?_⟩
  · intro i; simp
  · intro i j ne; split_ifs <;> first | contradiction | decide
  · intro i j
    have a : adjacent E i j ↔ adjacent E j i := by
      cases i <;> cases j <;> simp [adjacent,or_comm]
    by_cases e : i = j
    · subst j; rfl
    · simp [e,Ne.symm e,a]
  · intro i j k
    by_cases u : i = j
    · subst j; simp
    by_cases v : j = k
    · subst k; simp
    split_ifs <;> omega

theorem arbitraryWiring (E F : H → H → Prop) (r : ℕ → Bool → ℕ) (w : ℕ → ℕ) :
    counted (fan E) r w ↔ counted (fan F) r w := by
  apply indistinguishable
  constructor
  · intro a b; simp [fan,adjacent]
  · intro a i j; simp [fan,adjacent]

def probe (i j : H) (z : Bool ⊕ H) : ℕ := by
  classical
  exact if z = .inr i then 2 else if z = .inr j then 0 else 1

omit [Fintype H] [Nonempty H] in
theorem edgeTest (E : H → H → Prop) (i j : H) (ne : i ≠ j) :
    legal (fan E) (probe i j) ↔ ¬ (E i j ∨ E j i) := by
  classical
  constructor
  · intro h p
    have u := h (.inr i) (.inr j)
    simp [probe,fan,ne,Ne.symm ne,adjacent,p] at u
  · intro absent a b
    by_cases eq : a = b
    · subst b; exact Nat.le_add_right _ _
    have pos := (fan E).pos a b eq
    by_cases u : a = .inr i
    · subst a
      by_cases v : b = .inr j
      · subst b; simp [probe,fan,ne,Ne.symm ne,adjacent,absent]
      · simp only [probe,ite_true,Ne.symm eq,v,ite_false]; omega
    · unfold probe
      split_ifs <;> omega

end
end DeepThought.MetricBalance
