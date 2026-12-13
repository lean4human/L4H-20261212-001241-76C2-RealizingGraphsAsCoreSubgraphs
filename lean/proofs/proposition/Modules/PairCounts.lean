import Mathlib

namespace CoreConstruction

/-- Counts for either terminal alone, then both disconnected and both unrestricted. -/
structure Counts where
  left : ℕ
  right : ℕ
  separate : ℕ
  both : ℕ
deriving DecidableEq

def parallel (p q : Counts) : Counts :=
  ⟨p.left*q.left, p.right*q.right, p.separate*q.separate, p.both*q.both⟩

def arc : Counts := ⟨1,1,1,2⟩

/-- Joining the right terminal of p to the left terminal of q at a vertex
with w choices for the attached branch when the vertex is present. -/
def joinAt (w : ℕ) (p q : Counts) : Counts :=
  let a := p.both - p.separate
  let b := q.both - q.separate
  let d := p.left*q.right + w*(p.separate*b + a*q.separate)
  ⟨p.left + w*a*q.left, q.right + w*b*p.right, d, d + w*a*b⟩

def two (a : ℕ) := joinAt a arc arc
def three (a b : ℕ) := joinAt a arc (two b)

theorem two_count (a : ℕ) : two a = ⟨1+a,1+a,1+2*a,1+3*a⟩ := by
  unfold two joinAt arc
  dsimp
  congr 1 <;> ring

theorem three_count (a b : ℕ) :
    three a b = ⟨1+a+a*b,1+b+a*b,1+a+b+3*a*b,1+a+b+4*a*b⟩ := by
  rw [three,two_count]
  unfold joinAt arc
  dsimp
  rw [show 1+3*b-(1+2*b)=b by omega]
  congr 1 <;> ring

def nonedgePaths : List Counts :=
  [two 13, three 2 1, three 3 2, three 3 2, two 2, two 2]

def edgePaths : List Counts :=
  [arc, three 1 1, three 1 1, three 9 2, three 4 1, three 8 3]

def decorate (a b : ℕ) (ps : List Counts) : Counts :=
  ps.foldr parallel ⟨a,b,a*b,a*b⟩

def uniform : Counts := ⟨392931000,392931000,233401014000000,1270738854000000⟩

theorem nonedge_counts : decorate 6237 9625 nonedgePaths = uniform := by decide
theorem edge_counts : decorate 5250 12375 edgePaths = uniform := by decide

end CoreConstruction
