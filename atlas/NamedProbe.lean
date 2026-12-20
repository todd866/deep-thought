import LoopSensor
import PathFibre
namespace DeepThought.NamedProbe
open DeepThought.PairSensor DeepThought.TripleSensor DeepThought.FourthBlind
open DeepThought.LoopSensor DeepThought.PathFibre
noncomputable section

abbrev Hidden := F × F × F
def d (x : Word) := bucket (1,1) x
def info (x : Word) := (raw x, d x)
def free (x : Word) : Hidden := (x 1,x 3,x 5)
def abc (v : Label) (z : F) : Hidden :=
  (v.1 + v.2.1.1 + v.2.1.2 + z, v.2.1.1 + z, v.2.1.2 + z)

theorem buckets (x : Word) :
    (bucket (0,0) x, bucket (1,0) x, bucket (0,1) x) = abc (raw x) (d x) := by
  have delta : ∀ g : GroupId,
      ((if g = (0,0) then (1:F) else 0), (if g = (1,0) then (1:F) else 0),
        (if g = (0,1) then (1:F) else 0)) =
      abc (1,g,0) (if g = (1,1) then 1 else 0) := by decide
  refine connected (fun y => (bucket (0,0) y, bucket (1,0) y, bucket (0,1) y) =
    abc (raw y) (d y)) 0 x ?_ ?_
  · simp [bucket,abc,d,raw,total]
  · intro y i ih
    have a := delta (groupId i)
    simp only [abc,Prod.mk.injEq,raw,d,bucket,addSite,Prod.fst_add,Prod.snd_add] at ih a ⊢
    rw [ih.1,ih.2.1,ih.2.2,a.1,a.2.1,a.2.2]
    exact ⟨by ring,by ring,by ring⟩

def prod3 (u : Hidden) := u.1 * u.2.1 * u.2.2
theorem cubic (x : Word) : twist x = prod3 (abc (raw x) (d x)) := by
  rw [← buckets]; rfl

def predict (v : Label) (z : F) (i : Fin 8) : Label × F :=
  let g := groupId i
  let a := v.1 + 1
  let m := v.2.1 + g
  let t := z + if g = (1,1) then 1 else 0
  ((a, m, v.2.2 - prod3 (abc v z) + side i + prod3 (abc (a,m,0) t)), t)

theorem update (x : Word) (i : Fin 8) :
    info (tip x i) = predict (raw x) (d x) i := by
  have c := cubic x
  have t := cubic (tip x i)
  simp only [info,predict,raw,d,bucket,addSite,abc] at c t ⊢
  rw [t,← c,add_sub_cancel_right]

def probeSite (v : Label) : Fin 8 :=
  if v.2.1.1 = v.2.1.2 then 0 else if v.1 = v.2.1.1 then 2 else 4

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem distinguishes : ∀ (v : Label) (z t : F),
    (predict v z (probeSite v)).1 = (predict v t (probeSite v)).1 → z = t := by decide

theorem invisible (x y : Word) (eq : info x = info y) (w : List (Fin 8)) :
    info (walk x w) = info (walk y w) := by
  induction w generalizing x y with
  | nil => exact eq
  | cons i w ih =>
    simp only [walk]
    apply ih
    rw [update,update]
    exact congrArg (fun u : Label × F => predict u.1 u.2 i) eq

theorem oneProbe (x y : Word) (e : raw x = raw y) :
    raw (tip x (probeSite (raw x))) = raw (tip y (probeSite (raw x))) ↔
      ∀ w, record (walk x w) = record (walk y w) := by
  constructor
  · intro a w
    have step (z : Word) (i : Fin 8) : raw (tip z i) = (predict (raw z) (d z) i).1 :=
      congrArg Prod.fst (update z i)
    rw [step,step,e] at a
    have same : info x = info y := Prod.ext e (distinguishes _ _ _ a)
    exact congrArg (fun u : Label × F => pack u.1) (invisible x y same w)
  · intro a
    exact pack.injective (a [probeSite (raw x)])

def coordinates (x : Word) := (info x,free x)

theorem components (x : Word) :
    bucket (0,0) x = x 0 + x 1 ∧ bucket (1,0) x = x 2 + x 3 ∧
    bucket (0,1) x = x 4 + x 5 ∧ d x = x 6 + x 7 ∧
    total side x = x 1 + (x 3 + (x 5 + x 7)) := by
  have a : (fun i => if groupId i = (0,0) then (1:F) else 0) =
      fun i => (if i = 0 then (1:F) else 0) + (if i = 1 then 1 else 0) :=
    funext (by decide)
  have b : (fun i => if groupId i = (1,0) then (1:F) else 0) =
      fun i => (if i = 2 then (1:F) else 0) + (if i = 3 then 1 else 0) :=
    funext (by decide)
  have c : (fun i => if groupId i = (0,1) then (1:F) else 0) =
      fun i => (if i = 4 then (1:F) else 0) + (if i = 5 then 1 else 0) :=
    funext (by decide)
  have e : (fun i => if groupId i = (1,1) then (1:F) else 0) =
      fun i => (if i = 6 then (1:F) else 0) + (if i = 7 then 1 else 0) :=
    funext (by decide)
  have f : side = fun i => (if i = 1 then (1:F) else 0) +
      ((if i = 3 then 1 else 0) + ((if i = 5 then 1 else 0) + (if i = 7 then 1 else 0))) :=
    funext (by decide)
  unfold d bucket
  rw [a,b,c,e,f]
  simp [total,mul_add,Finset.sum_add_distrib,mul_ite]

theorem encode : Function.Bijective coordinates := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by simp [Word,Bits,Label,GroupId,Hidden,F,ZMod.card]⟩
  intro x y eq
  simp only [coordinates,info,free,Prod.mk.injEq] at eq
  obtain ⟨⟨r,z⟩,h1,h3,h5⟩ := eq
  have same := (buckets x).trans (by rw [r,z,← buckets] :
    abc (raw x) (d x) = (bucket (0,0) y,bucket (1,0) y,bucket (0,1) y))
  have t : twist x = twist y := by rw [cubic,cubic,r,z]
  have u := congrArg (fun v : Label => v.2.2) r
  obtain ⟨a,b,c,_,s⟩ := components x
  obtain ⟨a',b',c',_,s'⟩ := components y
  simp only [raw,s,s',t,h1,h3,h5,add_left_inj,add_right_inj] at u
  simp only [a,b,c,a',b',c',h1,h3,h5,Prod.mk.injEq,add_left_inj] at same
  rw [(components x).2.2.2.1,(components y).2.2.2.1,u] at z
  have h6 := add_right_cancel z
  funext i
  fin_cases i <;> first | exact same.1 | exact same.2.1 | exact same.2.2 | exact h1 | exact h3 | exact h5 | exact h6 | exact u

theorem eight (v : Label × F) : Fintype.card {x : Word // info x = v} = 8 := by
  let f : {x : Word // info x = v} → Hidden := fun x => free x.val
  have bij : Function.Bijective f := by
    constructor
    · intro x y e
      exact Subtype.ext (encode.1 (Prod.ext (x.property.trans y.property.symm) e))
    · intro a
      obtain ⟨x,h⟩ := encode.2 (v,a)
      exact ⟨⟨x,congrArg Prod.fst h⟩,congrArg Prod.snd h⟩
  rw [Fintype.card_congr (Equiv.ofBijective f bij)]
  simp [Hidden,F,ZMod.card]
end
end DeepThought.NamedProbe
