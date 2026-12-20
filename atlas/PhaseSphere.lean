import PhaseChain

namespace DeepThought.PhaseSphere
open DeepThought.PhaseCube DeepThought.PhaseDensity DeepThought.PhaseChain
noncomputable section
open Classical
variable {q : ℕ} {d δ a : ℝ}

abbrev Pole (q : ℕ) := Fin q × Bool
def points (q : ℕ) (a : ℝ) : Field (Pole q) q :=
  fun v j => if v.1 = j then (if v.2 then a else -a) else 0

def legal (s : Finset (Pole q)) := ∀ i, (i,false) ∈ s → (i,true) ∉ s

theorem before (ha : d ≤ a) (hb : a < 2*d) (s : Finset (Pole q)) :
    inside (points q a) d s ↔ legal s := by
  constructor
  · rintro ⟨c,h⟩ i f t
    have u := (h _ f i).1
    have v := (h _ t i).2
    simp [points] at u v
    linarith
  · intro h
    refine ⟨fun j => if (j,true) ∈ s then a/2 else -a/2,?_⟩
    rintro ⟨i,b⟩ hi j
    by_cases e : i = j
    · subst j
      cases b
      · simp only [points,ite_true,Bool.false_eq_true,ite_false,ite_eq_right (h i hi)]
        constructor <;> linarith
      · simp only [points,ite_true,ite_eq_left hi]
        constructor <;> linarith
    · simp only [points,ite_eq_right e]
      split <;> constructor <;> linarith

theorem after (lo : 0 < δ) (hi : δ ≤ d) (s : Finset (Pole q)) :
    inside (points q (d-δ)) d s := by
  refine ⟨fun _ => 0,?_⟩
  intro i _ j
  unfold points
  split_ifs <;> constructor <;> linarith

theorem small (lo : 0 < δ) (i : Pole q) (j : Fin q) :
    |points q (d-δ) i j - points q d i j| ≤ δ := by
  unfold points
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

def shell (q : ℕ) : Chain (Pole q) :=
  fun s => if legal s ∧ s.card = q then 1 else 0

theorem cycleSize (q : ℕ) : pureSize q (shell q) := by
  intro s h
  unfold shell at h
  split at h
  · exact ‹legal s ∧ s.card = q›.2
  · contradiction

theorem carried (ha : d ≤ a) (hb : a < 2*d) (q : ℕ) : supported (inside (points q a) d) (shell q) := by
  intro s h
  rw [before ha hb]
  unfold shell at h
  split at h
  · exact ‹legal s ∧ s.card = q›.1
  · contradiction

theorem extend (s : Finset (Pole q)) (i : Fin q) (a : (i,false) ∉ s) (b : (i,true) ∉ s)
    (v : Bool) : legal (insert (i,v) s) ↔ legal s := by
  constructor
  · intro h j u w
    exact h j (Finset.mem_insert_of_mem u) (Finset.mem_insert_of_mem w)
  · intro h j u w
    by_cases e : j = i
    · subst j; cases v <;> simp [a,b] at u w
    · simp [e] at u w
      exact h j u w

theorem cancel (s : Finset (Pole q)) (i : Fin q) :
    term (shell q) s (i,false) + term (shell q) s (i,true) = 0 := by
  by_cases a : (i,false) ∈ s
  · have h : ¬ legal (insert (i,true) s) :=
      fun g => g i (Finset.mem_insert_of_mem a) (Finset.mem_insert_self _ _)
    simp [term,a,shell,h]
  by_cases b : (i,true) ∈ s
  · have h : ¬ legal (insert (i,false) s) :=
      fun g => g i (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem b)
    simp [term,b,shell,h]
  simp only [term,ite_eq_right a,ite_eq_right b,shell,extend s i a b,
    Finset.card_insert_of_notMem a,Finset.card_insert_of_notMem b,twice]

theorem closed (q : ℕ) : boundary (shell q) = 0 := by
  funext s
  rw [boundary,Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro i _
  rw [Fintype.sum_bool,add_comm]
  exact cancel s i

theorem hole (ha : d ≤ a) (hb : a < 2*d) (q : ℕ) :
    ¬ ∃ c, supported (inside (points q a) d) c ∧ boundary c = shell q := by
  rintro ⟨c,h,e⟩
  let s := Finset.univ.image (fun i : Fin q => (i,false))
  have ok : legal s := by simp [legal,s]
  have sz : s.card = q := by
    unfold s
    rw [Finset.card_image_of_injective _ (by intro i j h; simpa using h)]
    simp
  have z : boundary c s = 0 := by
    apply Finset.sum_eq_zero
    rintro ⟨i,b⟩ _
    cases b
    · simp [term,s]
    · have v : c (insert (i,true) s) = 0 := by
        by_contra t
        exact (before ha hb _).mp (h _ t) i (Finset.mem_insert_of_mem (by simp [s]))
          (Finset.mem_insert_self _ _)
      simp [term,v]
  rw [e] at z
  simp [shell,ok,sz] at z

theorem filled (hq : 0 < q) (lo : 0 < δ) (hi : δ ≤ d) :
    ∃ c, pureSize (q+1) c ∧ supported (inside (points q (d-δ)) d) c ∧
      boundary c = shell q := by
  let a : Pole q := (⟨0,hq⟩,false)
  exact ⟨cone a (shell q),coneSize a _ (cycleSize q),fun s _ => after lo hi s,
    fill a _ (closed q)⟩

theorem separated (hd : 0 < d) (h : 2*d ≤ a) (s : Finset (Pole q))
    (fit : inside (points q a) d s) : s.card ≤ 1 := by
  obtain ⟨c,w⟩ := fit
  apply Finset.card_le_one.mpr
  rintro ⟨i,u⟩ hi ⟨j,v⟩ hj
  have x := w _ hi i
  have y := w _ hj i
  by_cases e : j = i
  · subst j
    cases u <;> cases v <;> simp [points] at x y ⊢ <;> linarith
  · cases u <;> simp [points,e] at x y <;> exfalso <;> linarith

theorem lifespan (hq : 2 ≤ q) (hd : 0 < d) (ha : 0 < a) :
    (supported (inside (points q a) d) (shell q) ∧
      ¬ ∃ c, supported (inside (points q a) d) c ∧ boundary c = shell q) ↔
    a/2 < d ∧ d ≤ a := by
  constructor
  · rintro ⟨support,no⟩
    constructor
    · by_contra! h
      let s := Finset.univ.image (fun i : Fin q => (i,false))
      have ok : legal s := by simp [legal,s]
      have sz : s.card = q := by
        unfold s
        rw [Finset.card_image_of_injective _ (by intro i j h; simpa using h)]
        simp
      have t := separated hd (show 2*d ≤ a by linarith) s
        (support s (by simp [shell,ok,sz]))
      omega
    · by_contra! h
      obtain ⟨c,_,u,v⟩ := filled (show 0 < q by omega)
        (show 0 < d-a by linarith) (show d-a ≤ d by linarith)
      rw [sub_sub_cancel] at u
      exact no ⟨c,u,v⟩
  · rintro ⟨x,y⟩
    exact ⟨carried y (by linarith) q,hole y (by linarith) q⟩

end
end DeepThought.PhaseSphere
