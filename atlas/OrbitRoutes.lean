import OrbitMachine
import AreaProgram

/-! An autonomous controller for the two-plane compass computer. One
transition executes one signed unit move. A final east-west pair is
reserved for a clock delimiter and restores the entire instrument. -/
namespace DeepThought.OrbitRoutes
open DeepThought.AreaProgram DeepThought.AreaPlanes DeepThought.OrbitMachine Function
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {m k L : ℕ}

def block (i r : I) (m : ℕ) (o : Op) : List (I × Dir) :=
  (first m).map (fun d => ((slots i r o).1,d)) ++
    second.map (fun d => ((slots i r o).2,d))

def routeWord (i r : I) (m : ℕ) (os : List Op) : List (I × Dir) :=
  os.flatMap (block i r m) ++ [(r,.E),(r,.W)]

omit [Fintype I] in
theorem length (i r : I) (m : ℕ) (os : List Op) :
    (routeWord i r m os).length = os.length * (2*m+10)+2 := by
  suffices (os.flatMap (block i r m)).length = os.length * (2*m+10) by
    simp [routeWord,this]
  induction os with
  | nil => simp
  | cons o os ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul]
    simp [block,first,second]
    ring

def move (i : I) (s : Device I m k) (u : I × Dir) :=
  AreaProgram.step (device m k i) u.1 u.2 s

theorem action_injective (i : I) (u : I × Dir) :
    Injective (fun s : Device I m k => move i s u) := by
  obtain ⟨r,d⟩ := u
  cases d with
  | E => exact (reversal i m k (axis r)).1.injective
  | W => exact (reversal i m k (-axis r)).1.injective
  | N => exact (reversal i m k (axis r)).2.injective
  | S => exact (reversal i m k (-axis r)).2.injective

theorem in_plane (i r : I) (ds : List Dir) (s : Device I m k) :
    (ds.map (fun d => (r,d))).foldl (move i) s = runDirs (device m k i) r ds s := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih => rw [List.map_cons,List.foldl_cons,ih]; rfl

theorem frame_list (i r : I) (os : List Op) (s : Device I m k) :
    (os.flatMap (block i r m)).foldl (move i) s = (tape i r os s).1 := by
  induction os generalizing s with
  | nil => rfl
  | cons o os ih =>
    rw [List.flatMap_cons,List.foldl_append,ih]
    unfold block
    rw [List.foldl_append,in_plane,in_plane]
    rfl

theorem finished (i r : I) (os : List Op) (s : Device I m k) :
    (routeWord i r m os).foldl (move i) s = (tape i r os s).1 := by
  unfold routeWord
  rw [List.foldl_append,frame_list]
  exact (reversal i m k (axis r)).1 _

def routine (L : ℕ) (i r : I) (m k : ℕ) (os : List Op) (z : ZMod L) (s : Device I m k) :=
  move i s (((routeWord i r m os)[z.val]?).getD (r,.E))

theorem prefix_matches [NeZero L] (i r : I) (os : List Op) (s : Device I m k)
    (len : (routeWord i r m os).length = L) (n : ℕ) (hn : n ≤ L) :
    prefixState (routine L i r m k os) s n =
      ((routeWord i r m os).take n).foldl (move i) s := by
  induction n with
  | zero => simp [prefixState]
  | succ n ih =>
    have h : n < (routeWord i r m os).length := by omega
    rw [prefixState,ih (by omega),List.take_succ_eq_append_getElem h,List.foldl_append]
    simp [routine,ZMod.val_natCast,Nat.mod_eq_of_lt (show n < L by omega),
      List.getElem?_eq_getElem h]

theorem scheduled [NeZero L] (i r : I) (os : List Op) (s : Device I m k)
    (len : (routeWord i r m os).length = L) :
    prefixState (routine L i r m k os) s L = (tape i r os s).1 := by
  rw [prefix_matches i r os s len L le_rfl,List.take_of_length_le len.le,finished]

-- The same static bank works for all inputs and for arbitrarily many
-- laps. No direction or frame index needs to be supplied during a run.
theorem autonomous (m k : ℕ) [Fact (1 < m)] [NeZero k] {i r : I} (ne : i ≠ r) :
    ∃ (L : ℕ) (_ : NeZero L) (bank : Bank L (ZMod k) (Device I m k)),
      (∀ p z, ∃ u, bank p z = fun s => move i s u) ∧
      (∀ p j n, (drive bank)^[n*L] (0,p,home I m j) =
        (0,p,home I m (p^[n] j))) ∧
      Nat.card (Set.range (active bank (home I m))) = L * (k.factorial * k) := by
  obtain ⟨n,record,h⟩ := uniform (m:=m) (k:=k) ne
  choose w hw using h
  let L := n * (2*m+10)+2
  let : NeZero L := ⟨by unfold L; omega⟩
  let bank : Bank L (ZMod k) (Device I m k) := fun p => routine L i r m k (w p)
  have done (p : Equiv.Perm (ZMod k)) (j : ZMod k) :
      prefixState (bank p) (home I m j) L = home I m (p j) := by
    have len : (routeWord i r m (w p)).length = L := by rw [length,(hw p).1]
    rw [show bank p = routine L i r m k (w p) from rfl,scheduled _ _ _ _ len,(hw p).2 j]
  have gates (p : Equiv.Perm (ZMod k)) (z : ZMod L) : Injective (bank p z) :=
    action_injective i (((routeWord i r m (w p))[z.val]?).getD (r,.E))
  have input : Injective (home I m (k:=k)) := fun _ _ e => congrArg Prod.snd e
  exact ⟨L,inferInstance,bank,fun p z => ⟨_,rfl⟩,routed_laps done,
    by simpa only [ZMod.card] using routed_count gates input⟩

end
end DeepThought.OrbitRoutes
