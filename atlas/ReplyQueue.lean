import SyncCounter
namespace DeepThought.ReplyQueue
open scoped Classical
open Finset
noncomputable section
variable {P S : Type} {d : ℕ}

/-- Newest symbol first. R q can include different hidden histories.
The readout is required only immediately after a write. -/
structure Machine (P S : Type) (d : ℕ) where
  R : List P → Finset S
  init : (R []).Nonempty
  W : P → Equiv.Perm S
  D : P → Equiv.Perm S
  read : S → P
  push : ∀ q : List P, q.length < d → ∀ a s, s ∈ R q →
    W a s ∈ R (a::q) ∧ read (W a s) = a
  pop : ∀ q : List P, q.length < d → ∀ a s, s ∈ R (q ++ [a]) → D a s ∈ R q

variable (M : Machine P S d)

theorem pushCard (q : List P) (h : q.length ≤ d) : (M.R []).card ≤ (M.R q).card := by
  induction q with
  | nil => exact le_rfl
  | cons a q ih =>
    have t : q.length < d := by simpa using h
    exact le_trans (ih t.le) (card_le_card_of_injOn (M.W a)
      (fun s hs => (M.push q t a s hs).1) (M.W a).injective.injOn)

theorem popCard (q : List P) (h : q.length ≤ d) : (M.R q).card ≤ (M.R []).card := by
  induction q using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton q a ih =>
    have t : q.length < d := by simpa using h
    exact le_trans (card_le_card_of_injOn (M.D a)
      (fun s hs => M.pop q t a s hs) (M.D a).injective.injOn) (ih t.le)

theorem liftWrite (q : List P) (h : q.length < d) (a : P) (s : S)
    (hs : s ∈ M.R (a::q)) : (M.W a).symm s ∈ M.R q ∧ M.read s = a := by
  have e : (M.R q).image (M.W a) = M.R (a::q) := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun u hu => (M.push q h a u hu).1
    · rw [card_image_of_injective _ (M.W a).injective]
      exact le_trans (popCard M _ (by simpa using h)) (pushCard M _ h.le)
  obtain ⟨u,hu,rfl⟩ := mem_image.mp (e.symm ▸ hs : s ∈ (M.R q).image (M.W a))
  exact ⟨by simpa, (M.push q h a u hu).2⟩

theorem liftReply (q : List P) (h : q.length < d) (a : P) (s : S)
    (hs : s ∈ M.R q) : (M.D a).symm s ∈ M.R (q ++ [a]) := by
  have e : (M.R (q ++ [a])).image (M.D a) = M.R q := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun u hu => M.pop q h a u hu
    · rw [card_image_of_injective _ (M.D a).injective]
      exact le_trans (popCard M _ h.le) (pushCard M _ (by simpa using h))
  obtain ⟨u,hu,rfl⟩ := mem_image.mp (e.symm ▸ hs : s ∈ (M.R (q ++ [a])).image (M.D a))
  simpa

variable [Nontrivial P]

theorem empty_conflict (a : P) (q : List P) (h : (a::q).length < d)
    (s : S) (he : s ∈ M.R []) (ha : s ∈ M.R (a::q)) : False := by
  obtain ⟨b,hb⟩ := exists_ne a
  have u := liftReply M [] (by simp at h ⊢; omega) b s he
  have v := liftReply M _ h b s ha
  have x := (liftWrite M [] (by simp at h ⊢; omega) b _ u).2
  have y := (liftWrite M (q ++ [b]) (by simpa using h) a _ v).2
  exact hb (x.symm.trans y)

theorem separate {q r : List P} (hq : q.length ≤ d) (hr : r.length ≤ d)
    (s : S) (u : s ∈ M.R q) (v : s ∈ M.R r) (small : q.length < d ∧ r.length < d) :
    q = r := by
  induction q generalizing r s with
  | nil =>
    cases r with
    | nil => rfl
    | cons b r => exact (empty_conflict M b r small.2 s u v).elim
  | cons a q ih =>
    cases r with
    | nil => exact (empty_conflict M a q small.1 s v u).elim
    | cons b r =>
      obtain ⟨p,e⟩ := liftWrite M q (by simpa using hq) a s u
      obtain ⟨t,f⟩ := liftWrite M r (by simpa using hr) b s v
      have eq := e.symm.trans f
      clear f; subst b
      simp only [List.length_cons] at hq hr
      exact congrArg (List.cons a) (ih (r := r) (by omega) (by omega) _ p t (by omega))

theorem distinguish (a b : P) (q r : List P) (hq : q.length < d) (hr : r.length < d)
    (s : S) (u : s ∈ M.R (a::q)) (v : s ∈ M.R (b::r)) : a::q = b::r := by
  obtain ⟨p,e⟩ := liftWrite M q hq a s u
  obtain ⟨t,f⟩ := liftWrite M r hr b s v
  have eq := e.symm.trans f
  clear f; subst b
  exact congrArg (List.cons a) (separate M hq.le hr.le _ p t ⟨hq,hr⟩)

abbrev Word (P : Type) (d : ℕ) := {q : List P // 0 < q.length ∧ q.length ≤ d}
abbrev Index (P : Type) (d : ℕ) := Σ i : Fin d, Fin (i.val+1) → P
def words (P : Type) (d : ℕ) : Index P d ≃ Word P d := by
  let f : Index P d → Word P d := fun z =>
    ⟨List.ofFn z.2, by simp [List.length_ofFn]⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨i,g⟩ ⟨j,h⟩ e
    have l := congrArg (fun w : Word P d => w.val.length) e
    simp [f] at l
    have t : i = j := Fin.ext l
    subst j
    have z : g = h := List.ofFn_injective (congrArg Subtype.val e)
    subst h
    rfl
  · rintro ⟨q,hq⟩
    cases q with
    | nil => simp at hq
    | cons a q =>
      refine ⟨⟨⟨q.length, by simpa using hq.2⟩, (a::q).get⟩, ?_⟩
      exact Subtype.ext (List.ofFn_get (a::q))

def count (p d : ℕ) := ∑ i ∈ range d, p^(i+1)

omit [Nontrivial P] in
theorem size [Fintype P] : Fintype.card (Index P d) = count (Fintype.card P) d := by
  simp only [Index, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun i => Fintype.card P ^ (i+1)) d

theorem lower [Fintype P] [Fintype S] (m : Machine P S d) :
    count (Fintype.card P) d ≤ Fintype.card S := by
  have h (q : Word P d) : (m.R q.val).Nonempty :=
    card_pos.mp (lt_of_lt_of_le (card_pos.mpr m.init) (pushCard m _ q.property.2))
  choose pick hp using h
  have inj : Function.Injective pick := by
    rintro ⟨_ | ⟨a,q⟩,hu⟩ ⟨_ | ⟨b,r⟩,hv⟩ e
    all_goals try solve | simp at hu | simp at hv
    apply Subtype.ext
    have u := hp ⟨a::q,hu⟩
    rw [e] at u
    exact distinguish m a b q r (by simpa using hu.2) (by simpa using hv.2) _ u (hp _)
  rw [← size (P := P)]
  exact Fintype.card_le_of_injective _ (inj.comp (words P d).injective)

omit [Nontrivial P] in
theorem attain [Fintype P] (hd : 0 < d) (a₀ : P) :
    Nonempty (Machine P (Word P d) d) := by
  let _ : Fintype (Word P d) := Fintype.ofEquiv _ (words P d)
  let full : Word P d := ⟨List.replicate d a₀, by simp [hd]⟩
  let enc : List P → Word P d := fun q =>
    if h : 0 < q.length ∧ q.length ≤ d then ⟨q,h⟩ else full
  have get (q : List P) (h : 0 < q.length ∧ q.length ≤ d) : (enc q).val = q := by
    simp [enc,h]
  have empty : (enc []).val.length = d := by simp [enc,full]
  let T := {q : List P // q.length < d}
  have inj : Function.Injective (fun q : T => enc q.val) := by
    intro q r e
    have v := congrArg Subtype.val e
    change (enc q.val).val = (enc r.val).val at v
    have small (z : T) : (enc z.val).val.length = d ↔ z.val = [] := by
      by_cases h : z.val = []
      · simp [h,empty]
      rw [get _ ⟨List.length_pos_of_ne_nil h,z.property.le⟩]
      simp [h, z.property.ne]
    apply Subtype.ext
    by_cases h : q.val = []
    · exact h.trans ((small r).mp (v ▸ (small q).mpr h)).symm
    have g : r.val ≠ [] := fun k => h ((small q).mp (v.symm ▸ (small r).mpr k))
    rwa [get _ ⟨List.length_pos_of_ne_nil h,q.property.le⟩,
      get _ ⟨List.length_pos_of_ne_nil g,r.property.le⟩] at v
  have front (a : P) (q : T) : (enc (a::q.val)).val = a::q.val :=
    get _ (by simp [q.property])
  have back (a : P) (q : T) : (enc (q.val ++ [a])).val = q.val ++ [a] :=
    get _ (by simp [q.property])
  have writes (a : P) := SyncCounter.extend (fun q : T => enc q.val)
    (fun q => enc (a::q.val)) (by
      intro q r
      constructor
      · intro e
        rw [inj e]
      · intro e
        have v := congrArg Subtype.val e
        rw [front, front] at v
        exact congrArg enc (List.cons.inj v).2)
  have replies (a : P) := SyncCounter.extend (fun q : T => enc (q.val ++ [a]))
    (fun q => enc q.val) (by
      intro q r
      constructor
      · intro e
        have v := congrArg Subtype.val e
        rw [back, back] at v
        exact congrArg enc (List.append_cancel_right v)
      · intro e
        rw [inj e])
  choose w hw using writes
  choose f hf using replies
  refine ⟨fun q => {enc q}, by simp, w, f, fun s => s.val.headD a₀, ?_, ?_⟩
  · intro q h a s hs
    have e := hw a ⟨q,h⟩
    simp only [mem_singleton] at hs
    subst s
    rw [e, front]
    simp
  · intro q h a s hs
    simp only [mem_singleton] at hs ⊢
    subst s
    exact hf a ⟨q,h⟩

theorem sharp [Fintype P] (hd : 0 < d) (a : P) (budget : ℕ) :
    (∃ (T : Type) (_inst : Fintype T), Fintype.card T ≤ budget ∧
       Nonempty (Machine P T d)) ↔ count (Fintype.card P) d ≤ budget := by
  constructor
  · rintro ⟨T,inst,h,⟨m⟩⟩
    let _ := inst
    exact (lower m).trans h
  · intro h
    let _ : Fintype (Word P d) := Fintype.ofEquiv _ (words P d)
    refine ⟨Word P d, inferInstance, ?_, attain hd a⟩
    rw [← Fintype.card_congr (words P d), size]
    exact h

end
end DeepThought.ReplyQueue
