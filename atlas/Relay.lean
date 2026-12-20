import Trio
namespace DeepThought.Relay
open DeepThought.Trio DeepThought.SlipSchedule
noncomputable section

def obs (x z : ℝ) (b : Bool) := |z-(x+if b then 1 else 0)| < 1/10

def conflict (E : ℝ → Fin 4) (a c : Fin 4) :=
  ∃ x y z b d, E x = a ∧ E y = c ∧ obs x z b ∧ obs y z d ∧ b ≠ d

theorem symmetric {E : ℝ → Fin 4} {a c} (h : conflict E a c) : conflict E c a := by
  obtain ⟨x,y,z,b,d,hx,hy,p,q,r⟩ := h
  exact ⟨y,x,z,d,b,hy,hx,q,p,r.symm⟩

theorem noTwo (E : ℝ → Fin 4) (f : Fin 4 → Bool)
    (good : ∀ a c, conflict E a c → f a ≠ f c) : False := by
  classical
  let D (z : ℝ) (u : Bool) := decide (∃ x, f (E x) = u ∧ obs x z true)
  have ok : localRead (1/10) (fun v : Fin 1 → ℝ => f (E (v 0))) (fun _ => D) := by
    intro v i z b h
    fin_cases i
    cases b
    · apply decide_eq_false
      rintro ⟨x,hx,p⟩
      exact good _ _ ⟨x,v 0,z,true,false,rfl,rfl,p,h,by decide⟩ hx
    · exact decide_eq_true ⟨v 0,rfl,h⟩
  have h := fixedTenth 1 _ _ ok
  simp [lower] at h

theorem triangle (E : ℝ → Fin 4) (loop : ∀ a, ¬ conflict E a a) :
    ∃ v : Fin 3 → Fin 4, ∀ i j, i ≠ j → conflict E (v i) (v j) := by
  have swap (i j : Fin 4) : conflict E i j ↔ conflict E j i := ⟨symmetric,symmetric⟩
  have cases4 :
    (conflict E 0 1 ∧ conflict E 0 2 ∧ conflict E 1 2) ∨
    (conflict E 0 1 ∧ conflict E 0 3 ∧ conflict E 1 3) ∨
    (conflict E 0 2 ∧ conflict E 0 3 ∧ conflict E 2 3) ∨
    (conflict E 1 2 ∧ conflict E 1 3 ∧ conflict E 2 3) ∨
    (¬ conflict E 0 1 ∧ ¬ conflict E 0 2 ∧ ¬ conflict E 1 2) ∨
    (¬ conflict E 0 1 ∧ ¬ conflict E 0 3 ∧ ¬ conflict E 1 3) ∨
    (¬ conflict E 0 2 ∧ ¬ conflict E 0 3 ∧ ¬ conflict E 2 3) ∨
    (¬ conflict E 1 2 ∧ ¬ conflict E 1 3 ∧ ¬ conflict E 2 3) ∨
    (¬ conflict E 0 1 ∧ ¬ conflict E 2 3) ∨
    (¬ conflict E 0 2 ∧ ¬ conflict E 1 3) ∨
    (¬ conflict E 0 3 ∧ ¬ conflict E 1 2) := by grind
  rcases cases4 with ⟨h01,h02,h12⟩ | ⟨h01,h03,h13⟩ | ⟨h02,h03,h23⟩ | ⟨h12,h13,h23⟩ | ⟨h01,h02,h12⟩ | ⟨h01,h03,h13⟩ | ⟨h02,h03,h23⟩ | ⟨h12,h13,h23⟩ | ⟨h01,h23⟩ | ⟨h02,h13⟩ | ⟨h03,h12⟩
  · refine ⟨![0,1,2],?_⟩
    intro i j ne
    fin_cases i <;> fin_cases j <;> simp at ne ⊢ <;> grind
  · refine ⟨![0,1,3],?_⟩
    intro i j ne
    fin_cases i <;> fin_cases j <;> simp at ne ⊢ <;> grind
  · refine ⟨![0,2,3],?_⟩
    intro i j ne
    fin_cases i <;> fin_cases j <;> simp at ne ⊢ <;> grind
  · refine ⟨![1,2,3],?_⟩
    intro i j ne
    fin_cases i <;> fin_cases j <;> simp at ne ⊢ <;> grind
  · apply False.elim
    apply noTwo E ![true,true,true,false]
    intro i j h
    fin_cases i <;> fin_cases j <;> first | decide | grind
  · apply False.elim
    apply noTwo E ![true,true,false,true]
    intro i j h
    fin_cases i <;> fin_cases j <;> first | decide | grind
  · apply False.elim
    apply noTwo E ![true,false,true,true]
    intro i j h
    fin_cases i <;> fin_cases j <;> first | decide | grind
  · apply False.elim
    apply noTwo E ![false,true,true,true]
    intro i j h
    fin_cases i <;> fin_cases j <;> first | decide | grind
  · apply False.elim
    apply noTwo E ![true,true,false,false]
    intro i j h
    fin_cases i <;> fin_cases j <;> first | decide | grind
  · apply False.elim
    apply noTwo E ![true,false,true,false]
    intro i j h
    fin_cases i <;> fin_cases j <;> first | decide | grind
  · apply False.elim
    apply noTwo E ![true,false,false,true]
    intro i j h
    fin_cases i <;> fin_cases j <;> first | decide | grind

/-- Even if the relay sees all remaining offsets exactly, a four-symbol
first link forces three disjoint residual codes. -/
theorem bottleneck {n : ℕ} {C : Type} [Fintype C] (E : ℝ → Fin 4)
    (F : Fin 4 → (Fin n → ℝ) → C) (D : ℝ → C → Bool)
    (R : Fin n → ℝ → C → Bool)
    (front : ∀ x v z b, obs x z b → D z (F (E x) v) = b)
    (rest : ∀ x, localRead (1/10) (F (E x)) R) :
    3 * lower n ≤ Fintype.card C := by
  classical
  have sep {a c} (h : conflict E a c) (v w : Fin n → ℝ) : F a v ≠ F c w := by
    obtain ⟨x,y,z,b,d,rfl,rfl,p,q,r⟩ := h
    intro eq
    exact r ((front x v z b p).symm.trans ((congrArg (D z) eq).trans (front y w z d q)))
  obtain ⟨t,ht⟩ := triangle E (fun a h => sep h (fun _ => 0) (fun _ => 0) rfl)
  let S (i : Fin 3) := Set.range (F (t i))
  have count (i : Fin 3) : lower n ≤ Fintype.card ↥(S i) := by
    obtain ⟨x,_,_,_,_,hx,_⟩ := ht i (if i = 0 then 1 else 0) (by split <;> omega)
    have h := rest x
    rw [hx] at h
    exact fixedTenth n (fun v => (⟨F (t i) v,v,rfl⟩ : ↥(S i))) (fun j z c => R j z c.val) h
  let f : (Σ i : Fin 3, ↥(S i)) → C := fun a => a.2.val
  have inj : Function.Injective f := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    change u.val = v.val at h
    have e : i = j := by
      by_contra ne
      obtain ⟨a,ha⟩ := u.property
      obtain ⟨b,hb⟩ := v.property
      exact sep (ht i j ne) a b (ha.trans (h.trans hb.symm))
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext h)
  have H := Fintype.card_le_of_injective f inj
  rw [Fintype.card_sigma] at H
  exact le_trans (by simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => count i))) H

/-- A relay may know the second offset exactly and discard arbitrary
information when computing its final message. -/
theorem fourNeedsNine {C : Type} [Fintype C] (E : ℝ → Fin 4) (F : Fin 4 → ℝ → C)
    (D R : ℝ → C → Bool)
    (left : ∀ x y z b, obs x z b → D z (F (E x) y) = b)
    (right : ∀ x y z b, obs y z b → R z (F (E x) y) = b) :
    9 ≤ Fintype.card C := by
  have h := bottleneck (n := 1) E (fun a v => F a (v 0)) D (fun _ => R)
    (fun x v => left x (v 0)) (by
      intro x v i z b p
      fin_cases i
      exact right x (v 0) z b p)
  simpa [lower] using h

def combine (a b : Fin 5) := Classical.choose (pairGrid a b)
def leftRead (z : ℝ) (k : PairLabel) := receiver 1 z (liftPair k)
def rightRead (z : ℝ) (k : PairLabel) := receiver 2 z (liftPair k)

theorem fiveAttainsEight :
    Fintype.card PairLabel = 8 ∧
    (∀ x y z b, obs x z b → leftRead z (combine (bin x) (bin y)) = b) ∧
    (∀ x y z b, obs y z b → rightRead z (combine (bin x) (bin y)) = b) := by
  refine ⟨by decide,?_,?_⟩
  · intro x y z b p
    exact readBin (Classical.choose_spec (pairGrid (bin x) (bin y))).1 b p
  · intro x y z b p
    exact readBin (Classical.choose_spec (pairGrid (bin x) (bin y))).2 b p

theorem fourCostsTrio {C : Type} [Fintype C] (E : ℝ → Fin 4)
    (F : Fin 4 → (Fin 2 → ℝ) → C) (D : ℝ → C → Bool)
    (R : Fin 2 → ℝ → C → Bool)
    (front : ∀ x v z b, obs x z b → D z (F (E x) v) = b)
    (rest : ∀ x, localRead (1/10) (F (E x)) R) :
    24 ≤ Fintype.card C := by
  simpa [lower] using bottleneck E F D R front rest

structure RelayCode (A B C : Type) where
  l : ℝ → A
  r : ℝ → B
  join : A → B → C
  d : ℝ → C → Bool
  e : ℝ → C → Bool
  first : ∀ x y z b, obs x z b → d z (join (l x) (r y)) = b
  second : ∀ x y z b, obs y z b → e z (join (l x) (r y)) = b

variable {A B C : Type}
def flip (P : RelayCode A B C) : RelayCode B A C :=
  ⟨P.r,P.l,fun y x => P.join x y,P.e,P.d,fun x y => P.second y x,fun x y => P.first y x⟩

theorem inputMin [Fintype A] (P : RelayCode A B C) : 3 ≤ Fintype.card A := by
  have h : localRead (1/10) (fun v : Fin 1 → ℝ => P.l (v 0))
      (fun _ z a => P.d z (P.join a (P.r 0))) := by
    intro v i z b p
    fin_cases i
    exact P.first _ _ _ _ p
  simpa [lower] using fixedTenth 1 _ _ h

theorem outputMin [Fintype C] (P : RelayCode A B C) : 8 ≤ Fintype.card C := by
  have h : localRead (1/10) (fun v : Fin 2 → ℝ => P.join (P.l (v 0)) (P.r (v 1)))
      (fun i => if i = 0 then P.d else P.e) := by
    intro v i z b p
    fin_cases i
    · exact P.first _ _ _ _ p
    · exact P.second _ _ _ _ p
  simpa [lower] using fixedTenth 2 _ _ h

theorem rich [Fintype A] [Fintype C] (P : RelayCode A B C)
    (tight : Fintype.card C ≤ 8) : 5 ≤ Fintype.card A := by
  by_contra! small
  let f : A ↪ Fin 4 := (Fintype.equivFin A).toEmbedding.trans (Fin.castLEEmb (by omega))
  let : Nonempty A := ⟨P.l 0⟩
  let g := Function.invFun f
  have undo (a : A) : g (f a) = a := Function.leftInverse_invFun f.injective a
  have h := fourNeedsNine (fun x => f (P.l x)) (fun a y => P.join (g a) (P.r y)) P.d P.e
    (by intro x y; rw [undo]; exact P.first x y)
    (by intro x y; rw [undo]; exact P.second x y)
  omega

theorem frontier [Fintype A] [Fintype B] [Fintype C] (P : RelayCode A B C) :
    (3 ≤ Fintype.card A ∧ 3 ≤ Fintype.card B ∧ 9 ≤ Fintype.card C) ∨
    (5 ≤ Fintype.card A ∧ 5 ≤ Fintype.card B ∧ 8 ≤ Fintype.card C) := by
  by_cases h : Fintype.card C ≤ 8
  · exact Or.inr ⟨rich P h, rich (flip P) h, outputMin P⟩
  · exact Or.inl ⟨inputMin P,inputMin (flip P),by omega⟩

theorem tritWorks (x z : ℝ) (b : Bool) (h : obs x z b) : readTrit z (trit x) = b := by
  have p := threeRobust x (Set.mem_univ _) z
  cases b <;> simp [obs] at h
  · exact p.1 (by linarith)
  · exact p.2 (by linarith)

theorem attainable :
    Nonempty (RelayCode (Fin 3) (Fin 3) (Fin 3 × Fin 3)) ∧
    Nonempty (RelayCode (Fin 5) (Fin 5) PairLabel) := by
  exact ⟨⟨⟨trit,trit,Prod.mk,fun z c => readTrit z c.1,fun z c => readTrit z c.2,
    fun x _ => tritWorks x,fun _ y => tritWorks y⟩⟩,
    ⟨⟨bin,bin,combine,leftRead,rightRead,fiveAttainsEight.2.1,fiveAttainsEight.2.2⟩⟩⟩

theorem bits {a b c : ℕ} (P : RelayCode (Fin (2^a)) (Fin (2^b)) (Fin (2^c))) :
    (2 ≤ a ∧ 2 ≤ b ∧ 4 ≤ c) ∨ (3 ≤ a ∧ 3 ≤ b ∧ 3 ≤ c) := by
  have h := frontier P
  simp only [Fintype.card_fin] at h
  have lift (x k : ℕ) (p : 2^k < (2:ℕ)^x) : k+1 ≤ x := by
    by_contra! r
    exact p.not_ge (Nat.pow_le_pow_right (by decide) (by omega))
  rcases h with ⟨u,v,w⟩ | ⟨u,v,w⟩
  · exact Or.inl ⟨lift a 1 (by omega),lift b 1 (by omega),lift c 3 (by omega)⟩
  · exact Or.inr ⟨lift a 2 (by omega),lift b 2 (by omega),lift c 2 (by omega)⟩

theorem networkCost {a b c : ℕ} (P : RelayCode (Fin (2^a)) (Fin (2^b)) (Fin (2^c))) :
    8 ≤ a+b+c ∧ (c ≤ 3 → 9 ≤ a+b+c) := by
  have h := bits P
  omega

end
end DeepThought.Relay
