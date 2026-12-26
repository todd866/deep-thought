import ReplyAddress
namespace DeepThought.HistoryTag
open scoped Classical
open Finset
noncomputable section
variable {S T : Type} {d : ℕ}

/-- The reply tag may use hidden controller state as well as the deletion. -/
structure Device (S T : Type) (d : ℕ) where
  R : List Bool → Finset S
  start : (R []).Nonempty
  W : Bool → Equiv.Perm S
  read : S → Bool
  D : Bool → T → Equiv.Perm S
  push : ∀ q : List Bool, q.length < d → ∀ a s, s ∈ R q →
    W a s ∈ R (a::q) ∧ read (W a s) = a
  pop : ∀ l r : List Bool, l.length+r.length < d → ∀ a s, s ∈ R (l ++ a::r) →
    ∃ t, D a t s ∈ R (l ++ r)

variable (M : Device S T d)

def load (s : S) (q : List Bool) := q.foldr (fun a u => M.W a u) s

theorem loaded (s : S) (hs : s ∈ M.R []) (q : List Bool) (h : q.length ≤ d) :
    load M s q ∈ M.R q := by
  induction q with
  | nil => exact hs
  | cons a q ih =>
    have t : q.length < d := by simpa using h
    exact (M.push q t a _ (ih t.le)).1

theorem recover (s : S) (hs : s ∈ M.R []) (q r : List Bool)
    (h : q.length ≤ d) (e : q.length = r.length) (u : load M s q = load M s r) : q = r := by
  induction q generalizing r with
  | nil => simpa using e.symm
  | cons a q ih =>
    cases r with
    | nil => simp at e
    | cons b r =>
      simp only [List.length_cons, Nat.succ.injEq] at e h
      have t := (M.push q h a _ (loaded M s hs q (by omega))).2
      have v := (M.push r (by omega) b _ (loaded M s hs r (by omega))).2
      change M.W a (load M s q) = M.W b (load M s r) at u
      have eq := t.symm.trans ((congrArg M.read u).trans v)
      clear v
      subst b
      exact congrArg (List.cons a) (ih r (by omega) e ((M.W a).injective u))

include M in
theorem states [Fintype S] : 2^d ≤ Fintype.card S := by
  obtain ⟨s,hs⟩ := M.start
  have inj : Function.Injective (fun f : Fin d → Bool => load M s (List.ofFn f)) :=
    fun _ _ h => List.ofFn_injective (recover M s hs _ _ (by simp) (by simp) h)
  simpa using Fintype.card_le_of_injective _ inj

include M in
theorem tags [Fintype T] (hd : 2 ≤ d) : 2 ≤ Fintype.card T := by
  obtain ⟨s,hs⟩ := M.start
  obtain ⟨t,_⟩ := M.pop [] [] (by simp; omega) true _ (M.push [] (by simp; omega) true s hs).1
  by_contra! h
  have small := Fintype.card_le_one_iff.mp (show Fintype.card T ≤ 1 by omega)
  let m : ReplyAddress.Machine Bool S T d :=
    ⟨M.R, M.start, M.W, M.read, fun _ _ _ => t, M.D, M.push, by
      intro l r e a u v
      obtain ⟨z,hz⟩ := M.pop l r e a u v
      rwa [small t z]⟩
  have := ReplyAddress.tags m true false (by decide)
  omega

theorem stack (hd : 0 < d) :
    Nonempty (Device (List.Vector Bool d) Bool d) := by
  let _ : Fintype (List.Vector Bool d) :=
    Fintype.ofEquiv _ (Equiv.vectorEquivFin Bool d).symm
  choose f hf using fun a : Bool => ReplyAddress.remove false a (⟨0,hd⟩ : Fin d)
  let enc := ReplyAddress.pad d false
  let R := fun q : List Bool => univ.filter (fun v : List.Vector Bool d =>
    ∃ z : List Bool, z.length = q.length ∧ v = enc z)
  have edge (a : Bool) (z : List Bool) (h : z.length < d) :
      f a (enc (a::z)) = enc z := hf a [] z rfl (by simpa using h)
  refine ⟨R, ⟨enc [], mem_filter.mpr ⟨mem_univ _, [], rfl,rfl⟩⟩, fun a => (f a).symm,
    fun v => v.toList.headD false, fun _ t => f t, ?_, ?_⟩
  · intro q h a s hs
    obtain ⟨z,e,rfl⟩ := (mem_filter.mp hs).2
    have hz : z.length < d := by omega
    rw [show (f a).symm (enc z) = enc (a::z) from (f a).symm_apply_eq.mpr (edge a z hz).symm]
    refine ⟨mem_filter.mpr ⟨mem_univ _, a::z, by simp [e],rfl⟩, ?_⟩
    unfold enc
    rw [ReplyAddress.padded _ _ (by simpa using hz)]
    simp
  · intro l r h a s hs
    obtain ⟨z,e,rfl⟩ := (mem_filter.mp hs).2
    cases z with
    | nil => simp at e
    | cons t z =>
      simp only [List.length_cons, List.length_append] at e
      exact ⟨t, mem_filter.mpr ⟨mem_univ _, z, by simp; omega, edge t z (by omega)⟩⟩

/-- Undo j replies all echoing true, using just their tags and the final state. -/
def restore : (j : ℕ) → (Fin j → T) → S → S
  | 0, _, s => s
  | j+1, f, s => (M.D true (f 0)).symm (restore j (fun i => f i.succ) s)

theorem drain (j : ℕ) (q : List Bool) (hq : q.length ≤ d)
    (h : q.countP id = j) (s : S) (hs : s ∈ M.R q) :
    ∃ f : Fin j → T, ∃ u ∈ M.R (List.replicate (q.length-j) false),
      restore M j f u = s := by
  induction j generalizing q s with
  | zero =>
    have e : q = List.replicate (q.length-0) false := by
      refine List.eq_replicate_iff.mpr ⟨by simp, ?_⟩
      intro b hb
      cases b with
      | false => rfl
      | true =>
        obtain ⟨l,r,rfl⟩ := List.append_of_mem hb
        simp [List.countP_append] at h
    exact ⟨Fin.elim0, s, e ▸ hs, rfl⟩
  | succ j ih =>
    have mem : true ∈ q := by
      by_contra no
      have z : q.countP id = 0 := List.countP_eq_zero.mpr (by
        intro b hb
        cases b <;> simp_all)
      omega
    obtain ⟨l,r,rfl⟩ := List.append_of_mem mem
    simp only [List.length_append, List.length_cons] at hq ⊢
    obtain ⟨t,ht⟩ := M.pop l r (by omega) true s hs
    have c : (l ++ r).countP id = j := by
      simp [List.countP_append] at h ⊢
      omega
    obtain ⟨g,u,hu,e⟩ := ih _ (by simp; omega) c _ ht
    refine ⟨Fin.cons t g,u,?_,?_⟩
    · rw [show l.length + (r.length+1) - (j+1) = (l++r).length - j by simp; omega]
      exact hu
    · simp [restore,e]

def bits (z : Finset (Fin d)) := List.ofFn (fun i => decide (i ∈ z))

theorem ambiguity [Fintype T] (j : ℕ) :
    d.choose j ≤ Fintype.card T ^ j * (M.R (List.replicate (d-j) false)).card := by
  let A := powersetCard j (univ : Finset (Fin d))
  let B := M.R (List.replicate (d-j) false)
  obtain ⟨s,hs⟩ := M.start
  have len (z : A) : (bits z.val).length = d := by simp [bits]
  have wit (z : A) : ∃ v : (Fin j → T) × B, restore M j v.1 v.2.val = load M s (bits z.val) := by
    have c : (bits z.val).countP id = j := by
      rw [bits, List.countP_ofFn]
      simpa using (mem_powersetCard.mp z.property).2
    obtain ⟨g,u,hu,e⟩ := drain M j _ (len z).le c _ (loaded M s hs _ (len z).le)
    rw [len] at hu
    exact ⟨(g,⟨u,hu⟩),e⟩
  choose v hv using wit
  have inj : Function.Injective v := by
    intro a b e
    have t := hv a
    rw [e, hv] at t
    have r := recover M s hs _ _ (len a).le ((len a).trans (len b).symm) t.symm
    have u := List.ofFn_injective r
    apply Subtype.ext
    ext i
    simpa using congrFun u i
  have le := Fintype.card_le_of_injective v inj
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun,
    Fintype.card_fin] at le
  simpa [A, B, card_powersetCard] using le

theorem sharp (hd : 2 ≤ d) (m k : ℕ) :
    (∃ (U V : Type) (_u : Fintype U) (_v : Fintype V),
      Fintype.card U ≤ m ∧ Fintype.card V ≤ k ∧ Nonempty (Device U V d)) ↔
      2^d ≤ m ∧ 2 ≤ k := by
  constructor
  · rintro ⟨U,V,fu,fv,hu,hv,⟨dev⟩⟩
    let _ := fu
    let _ := fv
    exact ⟨(states dev).trans hu, (tags dev hd).trans hv⟩
  · rintro ⟨u,v⟩
    let _ : Fintype (List.Vector Bool d) :=
      Fintype.ofEquiv _ (Equiv.vectorEquivFin Bool d).symm
    refine ⟨List.Vector Bool d, Bool, inferInstance, inferInstance, ?_, by simpa, stack (by omega)⟩
    rw [Fintype.card_congr (Equiv.vectorEquivFin Bool d)]
    simpa

theorem twelve (dev : Device S Bool 12) :
    31 ≤ (dev.R (List.replicate 8 false)).card := by
  have h := ambiguity dev 4
  rw [show Nat.choose 12 4 = 495 by decide, Fintype.card_bool] at h
  change 495 ≤ 16 * (dev.R (List.replicate 8 false)).card at h
  omega

end
end DeepThought.HistoryTag
