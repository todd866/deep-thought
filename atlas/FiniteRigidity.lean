import HiddenMotion
namespace DeepThought.FiniteRigidity
open DeepThought.AutoMirror DeepThought.HiddenMotion
open scoped Classical
noncomputable section
variable {Y C : Type*} (d : Controller Y C) (y : Y) (w : ℕ → C) {n : ℕ}

def view (n : ℕ) (z : Y) (j : Fin (n+1)) := signal d z j.val

def Copies (n : ℕ) := ∀ j ≤ 2*n+1, signal d y j = w (j%(n+1))

def Represented (z : Y) :=
  ∃ i : ℕ, z = (tick d)^[i] y ∨ z = d.K ((tick d)^[i] y)

theorem transport (u : Windows w n) :
    ∃ f : Y → Y, Function.Injective f ∧
      ∀ y, Copies d y w n → Represented d y (f y) ∧ view d n (f y) = u.val := by
  have inj : Function.Injective (tick d) := d.j.injective.comp d.k.injective
  obtain ⟨_,⟨⟨b,i⟩,rfl⟩⟩ := u
  cases b
  · refine ⟨(tick d)^[i.val],inj.iterate _,fun y h => ⟨⟨_,Or.inl rfl⟩,?_⟩⟩
    funext j
    change signal d _ j.val = w ((j.val+i.val)%(n+1))
    rw [← h _ (by omega),signal,signal,Function.iterate_add_apply]
  · let k := 2*n+1-i.val
    refine ⟨d.K ∘ (tick d)^[k],d.k.injective.comp (inj.iterate _),fun y h => ⟨⟨_,Or.inr rfl⟩,?_⟩⟩
    funext j
    change signal d _ j.val = w (n-(j.val+i.val)%(n+1))
    rw [Function.comp_apply,echo _ _ _ _ (by unfold k; omega),h _ (by unfold k; omega)]
    congr 1
    unfold k
    by_cases s : j.val+i.val < n+1
    · rw [Nat.mod_eq_of_lt s,Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega : 2*n+1-i.val-j.val < n+1),
        Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega

theorem coverage (h : Copies d y w n) (u : Windows w n) :
    ∃ z, Represented d y z ∧ view d n z = u.val := by
  obtain ⟨f,_,hf⟩ := transport d w u
  exact ⟨f y,hf y h⟩

theorem encoding (h : Copies d y w n) :
    ∃ f : Windows w n → Y, Function.Injective f ∧
      ∀ u, Represented d y (f u) ∧ view d n (f u) = u.val := by
  choose f hf using coverage d y w h
  refine ⟨f,fun a b e => Subtype.ext ?_,hf⟩
  rw [← (hf a).2,e,(hf b).2]

variable [Fintype Y]
theorem lower (h : Copies d y w n) : Fintype.card (Windows w n) ≤ Fintype.card Y := by
  obtain ⟨f,hf,_⟩ := encoding d y w h
  exact Fintype.card_le_of_injective f hf

theorem saturation (h : Copies d y w n) (size : Fintype.card Y = Fintype.card (Windows w n)) :
    ∃ e : Y ≃ Windows w n, ∀ z, Represented d y z ∧ (e z).val = view d n z := by
  obtain ⟨f,hf,r⟩ := encoding d y w h
  let g := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hf,size.symm⟩)
  refine ⟨g.symm,fun z => ?_⟩
  obtain ⟨u,rfl⟩ := g.surjective z
  rw [g.symm_apply_apply]
  exact ⟨(r u).1,(r u).2.symm⟩

omit [Fintype Y] in
theorem returns (h : Copies d y w n) (inj : Function.Injective (view d n)) :
    (tick d)^[n+1] y = y := by
  apply inj
  funext j
  change signal d _ j.val = signal d y j.val
  rw [show signal d ((tick d)^[n+1] y) j.val = signal d y (j.val+(n+1)) by
        unfold signal; rw [Function.iterate_add_apply (tick d) j.val (n+1)],
      h _ (by omega),h j.val (by omega),Nat.add_mod_right]

omit [Fintype Y] in
theorem all_return (ret : (tick d)^[n+1] y = y) {z : Y} (hz : Represented d y z) :
    (tick d)^[n+1] z = z := by
  have shift (i : ℕ) : (tick d)^[n+1] ((tick d)^[i] y) = (tick d)^[i] y := by
    rw [← Function.iterate_add_apply,Nat.add_comm (n+1) i,
      Function.iterate_add_apply (tick d) i (n+1),ret]
  obtain ⟨i,rfl|rfl⟩ := hz
  · exact shift i
  · have e : d.K ((tick d)^[i] y) = d.J ((tick d)^[i+1] y) := by
      rw [Function.iterate_succ_apply']
      exact (d.j _).symm
    rw [e]
    exact reflected_return d (shift (i+1))

structure Identifies (n : ℕ) (e : Y ≃ Windows w n) : Prop where
  initial : e y = start w n
  output : ∀ z, (minimal w n).emit (e z) = d.emit z
  boundary : ∀ z, e (d.J z) = (minimal w n).J (e z)
  middle : ∀ z, e (d.K z) = (minimal w n).K (e z)

theorem rigidity (h : Copies d y w n) (size : Fintype.card Y = Fintype.card (Windows w n)) :
    ∃ e : Y ≃ Windows w n, Identifies d y w n e ∧ ∀ z, (tick d)^[n+1] z = z := by
  obtain ⟨e,he⟩ := saturation d y w h size
  have inj : Function.Injective (view d n) := by
    intro x z eq
    apply e.injective
    apply Subtype.ext
    rw [(he x).2,(he z).2,eq]
  have ret (z : Y) := all_return d y (returns d y w h inj) (he z).1
  refine ⟨e,⟨?_,?_,?_,?_⟩,ret⟩
  · apply Subtype.ext
    funext j
    rw [(he y).2]
    simpa [view,start,variants] using h j.val (by omega)
  · intro z
    change (e z).val 0 = _
    rw [(he z).2]
    rfl
  · intro z
    apply Subtype.ext
    funext j
    change (e (d.J z)).val j = (e z).val j.rev
    rw [(he _).2,(he z).2]
    simp only [view,Fin.rev, Nat.succ_sub_succ_eq_sub]
    exact reverse_signal d (ret z) j.val (by omega)
  · intro z
    apply Subtype.ext
    funext j
    change (e (d.K z)).val j = (e z).val (neg j)
    rw [(he _).2,(he z).2]
    by_cases b : j.val = 0
    · simp [view,neg,b,signal,d.same]
    · have t := echo d z (n+1) j.val (by omega)
      rw [ret] at t
      simpa [view,neg,b] using t

omit [Fintype Y] in
theorem path {e : Y ≃ Windows w n} (u : Identifies d y w n e) (i : ℕ) (z : Y) :
    e ((tick d)^[i] z) = (tick (minimal w n))^[i] (e z) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (tick (minimal w n))]
    simp only [tick,Function.comp_apply,u.boundary,u.middle] at ih ⊢
    rw [ih]

omit [Fintype Y] in
theorem unique_label {e : Y ≃ Windows w n} (u : Identifies d y w n e) (z : Y) :
    (e z).val = view d n z := by
  funext j
  rw [← window_read w (e z) j]
  unfold signal
  rw [← path d y w u,u.output]
  rfl

theorem unique (h : Copies d y w n) (size : Fintype.card Y = Fintype.card (Windows w n)) :
    ∃! e : Y ≃ Windows w n, Identifies d y w n e := by
  obtain ⟨e,u,_⟩ := rigidity d y w h size
  refine ⟨e,u,fun f v => ?_⟩
  ext z j
  rw [unique_label d y w v,unique_label d y w u]

theorem determined (h : Copies d y w n) (size : Fintype.card Y = Fintype.card (Windows w n)) :
    moves d y n = forced (signal (minimal w n) (start w n)) n := by
  obtain ⟨e,u,_⟩ := rigidity d y w h size
  rw [← tight]
  ext t
  simp only [moves,Finset.mem_filter]
  unfold Still
  rw [← e.injective.eq_iff (a := d.K ((tick d)^[n/2+t] y)),
    u.middle,path d y w u,u.initial]

section Lift
omit [Fintype Y]

/-- The midpoint flips an integer about a half-integer, the boundary about zero. -/
def liftClock : Controller (Y × ℤ) C where
  J z := (d.J z.1,-z.2)
  K z := (d.K z.1,-z.2-1)
  emit z := d.emit z.1
  j := by rintro ⟨z,i⟩; simp [d.j z]
  k := by rintro ⟨z,i⟩; simp [d.k z]
  same z := d.same z.1

theorem lifted (i : ℕ) :
    (tick (liftClock d))^[i] (y,0) = ((tick d)^[i] y,(i : ℤ)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply' (tick d)]
    simp [tick,liftClock]
    omega

theorem same_forever (i : ℕ) :
    signal (liftClock d) (y,0) i = signal d y i ∧ ¬ Still (liftClock d) (y,0) i := by
  unfold signal Still
  rw [lifted]
  refine ⟨rfl,fun h => ?_⟩
  have e : -(i : ℤ)-1 = i := congrArg Prod.snd h
  omega

theorem never_repeats :
    Function.Injective (fun i : ℕ => (tick (liftClock d))^[i] (y,0)) := by
  intro i j h
  simp only [lifted,Prod.mk.injEq] at h
  exact_mod_cast h.2

end Lift
end
end DeepThought.FiniteRigidity
