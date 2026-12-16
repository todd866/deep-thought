namespace ParityPair

structure Edges where
  ab : Bool
  ac : Bool
  ad : Bool
  bc : Bool
  bd : Bool
  cd : Bool

def abc (e : Edges) := e.ab ^^ e.ac ^^ e.bc
def abd (e : Edges) := e.ab ^^ e.ad ^^ e.bd
def acd (e : Edges) := e.ac ^^ e.ad ^^ e.cd
def bcd (e : Edges) := e.bc ^^ e.bd ^^ e.cd

-- Only the parity required at BCD varies.
structure Sphere (last : Bool) where
  e : Edges
  first : abc e = true
  second : abd e = false
  third : acd e = false
  fourth : bcd e = last

-- The perimeter of ABC and ABD together. Their shared edge AB cancels.
def rim (e : Edges) := e.ac ^^ e.bc ^^ e.ad ^^ e.bd

theorem sharedEdge (e : Edges) : rim e = (abc e ^^ abd e) := by
  obtain ⟨a,b,c,d,f,g⟩ := e
  cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> rfl

-- The proof does real work and is identical in both specialisations.
-- It uses neither the third nor the fourth face.
theorem rimOdd {last : Bool} (s : Sphere last) : rim s.e = true := by
  rw [sharedEdge, s.first, s.second]
  rfl

theorem live (s : Sphere true) : rim s.e = true := rimOdd s
theorem vacuous (s : Sphere false) : rim s.e = true := rimOdd s

theorem flatEven (e : Edges) (h : abc e = true) (_ : abd e = false)
    (_ : acd e = false) (_ : bcd e = true) : abc e = true := h
theorem flatOdd (e : Edges) (h : abc e = true) (_ : abd e = false)
    (_ : acd e = false) (_ : bcd e = false) : abc e = true := h

structure Envelope (last : Bool) where
  inner : Sphere last
  tag : Bool
  tagLaw : tag = true

theorem nestedA (x : Envelope false) : x.tag = true := x.tagLaw
theorem nestedB (x : Envelope true) : x.tag = true := x.tagLaw

structure Window (lo hi : Nat) where
  n : Nat
  lower : lo ≤ n
  upper : n < hi

theorem windowA (x : Window 4 5) : 4 ≤ x.n := x.lower
theorem windowB (x : Window 5 5) : 5 ≤ x.n := x.lower

theorem directA (n : Nat) (h : 3 ≤ n) (_ : n < 3) : 3 ≤ n := h
theorem directB (n : Nat) (h : 3 ≤ n) (_ : n < 4) : 3 ≤ n := h

-- The family has both empty and inhabited fibres.
theorem family (b : Bool) (x : Sphere b) : rim x.e = true := rimOdd x
theorem bit (b : Bool) : (!(!b)) = b := by cases b <;> rfl
end ParityPair
