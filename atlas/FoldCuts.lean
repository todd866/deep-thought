import FoldOrder
namespace DeepThought.FoldCuts
open DeepThought.FoldOrder DeepThought.FoldMemory
open scoped Classical
noncomputable section
variable {N : ℕ} {b : ZMod N} {f : ZMod N → ZMod N} {Y : Type*}
def rev (b x : ZMod N) := b-(x+1)
def Holds (f : ZMod N → ZMod N) (c : ZMod N → Y) := ∀ x, c (f x) = c x

theorem choices (ok : Fits b f) (x : ZMod N) :
    f x = x+1 ∨ f x = rev b x := same_snap.mp (ok x)

theorem opposite (ok : Fits b f) (inj : Function.Injective f) (x : ZMod N)
    (h : f x = x+1) : f (rev b (x+1)) = rev b x := by
  rcases choices ok (rev b (x+1)) with e|e
  · rw [e]; unfold rev; ring
  · have u : f (rev b (x+1)) = x+1 := by rw [e]; unfold rev; ring
    have a := inj (u.trans h.symm)
    rw [a,h]
    unfold rev at *
    linear_combination -a

/-- Some passage across each fork, in either direction. -/
def Passage (b : ZMod N) (f : ZMod N → ZMod N) :=
  ∀ x, rev b x ≠ x+1 → ∃ t, snap b (t+1) = snap b (x+1) ∧ snap b (f t+1) ≠ snap b t

theorem local_test (nz : (2 : ZMod N) ≠ 0) (ok : Fits b f)
    (inj : Function.Injective f) : Passage b f ↔ ∀ x, f x = x+1 := by
  constructor
  · intro pass x
    by_contra bad
    have turn := (choices ok x).resolve_left bad
    have diff : rev b x ≠ x+1 := fun e => bad (turn.trans e)
    obtain ⟨t,m,n⟩ := pass x diff
    have go : f t = t+1 := by
      rcases choices ok t with e|e
      · exact e
      · exact (n (same_snap.mpr (Or.inr (by rw [e]; unfold rev; ring)))).elim
    rcases same_snap.mp m with e|e
    · exact bad (by rwa [add_right_cancel e] at go)
    · have a : rev b (t+1) = x := by unfold rev; linear_combination -e
      have u := opposite ok inj t go
      rw [a] at u
      exact bad (by rw [u]; unfold rev; linear_combination -e)
  · intro h x diff
    refine ⟨x,rfl,?_⟩
    rw [h]
    intro eq
    rcases same_snap.mp eq with e|e
    · exact nz (by linear_combination e)
    · exact diff (by unfold rev; linear_combination -e)

variable [NeZero N]
theorem propagate {p : ZMod N → Prop} (go : ∀ x, p x → p (x+1))
    (x : ZMod N) (h : p x) (y : ZMod N) : p y := by
  obtain ⟨i,rfl⟩ := traversal x y
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact go _ ih

theorem unordered (ok : Fits b f) (inj : Function.Injective f)
    {c : ZMod N → Y} (hc : Holds f c) (x : ZMod N) : c (rev b x) = c x := by
  by_contra bad
  have step (t : ZMod N) (a : c (rev b t) ≠ c t) : f t = t+1 := by
    rcases choices ok t with e|e
    · exact e
    · exact (a (e ▸ hc t)).elim
  have go (t : ZMod N) (a : c (rev b t) ≠ c t) : c (rev b (t+1)) ≠ c (t+1) := by
    rw [← hc (rev b (t+1)),opposite ok inj t (step t a),← step t a,hc]
    exact a
  have constant := propagate (p := fun u => c u = c x)
    (fun u e => by rw [← step u (propagate go x bad u),hc,e]) x rfl (rev b x)
  exact bad constant

theorem snapshot_constant (ok : Fits b f) (r : Set (ZMod N) → Y)
    (h : Holds f (fun x => r (snap b x))) (x y : ZMod N) : r (snap b x) = r (snap b y) := by
  have go (t : ZMod N) : r (snap b (t+1)) = r (snap b t) := by rw [← ok t]; exact h t
  exact propagate (p := fun u => r (snap b u) = r (snap b y))
    (fun u e => (go u).trans e) y rfl x

def link (b x : ZMod N) : Set (Set (ZMod N)) := {snap b x,snap b (x+1)}

omit [NeZero N] in
theorem link_cases (nz : (2 : ZMod N) ≠ 0) (x y : ZMod N)
    (e : link b x = link b y) : x = y ∨ x = rev b y := by
  have first : snap b x ∈ link b y := e ▸ (show snap b x ∈ link b x by simp [link])
  have second : snap b (x+1) ∈ link b y := e ▸ (show snap b (x+1) ∈ link b x by simp [link])
  have third : snap b y ∈ link b x := e.symm ▸ (show snap b y ∈ link b y by simp [link])
  have fourth : snap b (y+1) ∈ link b x := e.symm ▸ (show snap b (y+1) ∈ link b y by simp [link])
  have pair : (snap b x = snap b y ∧ snap b (x+1) = snap b (y+1)) ∨
      (snap b x = snap b (y+1) ∧ snap b (x+1) = snap b y) := by
    simp only [link,Set.mem_insert_iff,Set.mem_singleton_iff] at first second third fourth
    grind
  rcases pair with ⟨u,v⟩|⟨u,v⟩
  · exact Or.inl (two_frames (b := b) nz (Prod.ext u v))
  · right
    apply two_frames (b := b) nz
    exact (show edge b x = (edge b y).swap from Prod.ext u v).trans (reverse_arc b y).symm

theorem decode (nz : (2 : ZMod N) ≠ 0) (ok : Fits b f) (inj : Function.Injective f)
    {c : ZMod N → Y} (hc : Holds f c) :
    ∃ r : Set (Set (ZMod N)) → Y, ∀ x, r (link b x) = c x := by
  refine ⟨fun s => c (Function.invFun (link b) s),fun x => ?_⟩
  have e := Function.invFun_eq (f := link b) (show ∃ y, link b y = link b x from ⟨x,rfl⟩)
  rcases link_cases nz _ _ e with h|h
  · exact congrArg c h
  · exact (congrArg c h).trans (unordered ok inj hc x)

theorem orbit_bit (inj : Function.Injective f) (y : ZMod N) :
    ∃ c : ZMod N → Bool, Holds f c ∧ ∀ u, c u = true ↔ ∃ i : ℕ, f^[i] y = u := by
  let R := fun u => ∃ i : ℕ, f^[i] y = u
  have next (u) (h : R u) : R (f u) := by
    obtain ⟨i,rfl⟩ := h
    exact ⟨i+1,Function.iterate_succ_apply' _ _ _⟩
  let g : Subtype R → Subtype R := fun z => ⟨f z.val,next z.val z.property⟩
  have gi : Function.Injective g := by
    intro i j e
    exact Subtype.ext (inj (congrArg Subtype.val e))
  have eq (u) : R (f u) ↔ R u := by
    refine ⟨fun h => ?_,next u⟩
    obtain ⟨v,e⟩ := Finite.surjective_of_injective gi ⟨f u,h⟩
    have a : v.val = u := inj (congrArg Subtype.val e)
    exact a ▸ v.property
  refine ⟨fun u => decide (R u),fun u => ?_,fun u => by simp [R]⟩
  simp only [eq]

theorem cut (nz : (2 : ZMod N) ≠ 0) (ok : Fits b f) (inj : Function.Injective f)
    (x : ZMod N) :
    f x ≠ x+1 ↔ ∃ r : Set (Set (ZMod N)) → Bool,
      Holds f (r ∘ link b) ∧ r (link b x) ≠ r (link b (x+1)) := by
  constructor
  · intro bad
    obtain ⟨c,hc,orb⟩ := orbit_bit inj (f x)
    obtain ⟨r,read⟩ := decode nz ok inj hc
    have yes : c x = true := (hc x).symm.trans ((orb _).mpr ⟨0,rfl⟩)
    refine ⟨r,fun t => by simp only [Function.comp_apply,read,hc t],?_⟩
    rw [read,read,yes]
    intro e
    obtain ⟨i,h⟩ := (orb _).mp e.symm
    exact trap ok x bad i h
  · rintro ⟨r,h,ne⟩ e
    apply ne
    rw [← e]
    exact (h x).symm

theorem equivalence (nz : (2 : ZMod N) ≠ 0) (ok : Fits b f) (inj : Function.Injective f) :
    Passage b f ↔ Full f := by
  rw [local_test nz ok inj]
  constructor
  · intro h
    rw [funext h]
    exact traversal
  · exact unique_step ok

theorem hidden_at_fork (nz : (2 : ZMod N) ≠ 0) (ok : Fits b f)
    (inj : Function.Injective f) (x : ZMod N) (bad : f x ≠ x+1) :
    ∃ c : ZMod N → Bool, Holds f c ∧
      ∃ u v, snap b (u+1) = snap b (v+1) ∧ c u ≠ c v := by
  obtain ⟨r,h,ne⟩ := (cut nz ok inj x).mp bad
  refine ⟨r ∘ link b,h,x,rev b (x+1),?_,?_⟩
  · apply same_snap.mpr
    right
    unfold rev
    ring
  · rw [unordered ok inj h]
    exact ne

end
end DeepThought.FoldCuts
