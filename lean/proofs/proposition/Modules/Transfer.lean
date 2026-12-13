import ColorSum
import PairCounts

namespace CoreConstruction
open Finset

variable {q : ℕ}

def branch (w : ℕ) (x : Shade q) : ZMod (q+1) :=
  match x with
  | none => 1
  | some _ => w

def kernel (p : Counts) (x y : Shade q) : ZMod (q+1) :=
  match x,y with
  | none, none => 1
  | some _, none => p.left
  | none, some _ => p.right
  | some i, some j => if i = j then p.both else p.separate

theorem parallel_kernel (p t : Counts) (x y : Shade q) :
    kernel (parallel p t) x y = kernel p x y * kernel t x y := by
  cases x <;> cases y <;> simp [parallel,kernel]
  split <;> rfl

theorem sum_const_zero (a : ZMod (q+1)) :
    ∑ _i : Fin (q+1), a = 0 := by
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem color_dot (i j : Fin (q+1)) (a b c d : ZMod (q+1)) :
    (∑ k : Fin (q+1), (if i = k then a else b) * (if k = j then c else d)) =
    (a-b)*d + b*(c-d) + (if i = j then (a-b)*(c-d) else 0) := by
  have eq : ∀ k : Fin (q+1), (if i = k then a else b) * (if k = j then c else d) =
      b*d + (if i = k then (a-b)*d else 0) + (if k = j then b*(c-d) else 0) +
        (if i = k then (if k = j then (a-b)*(c-d) else 0) else 0) := by
    intro k
    split_ifs <;> ring
  simp_rw [eq, sum_add_distrib]
  simp

theorem color_row (i : Fin (q+1)) (a b : ZMod (q+1)) :
    (∑ k : Fin (q+1), if i = k then a else b) = a-b := by
  have eq : ∀ k : Fin (q+1), (if i = k then a else b) = b + (if i = k then a-b else 0) := by
    intro k
    split <;> ring
  simp_rw [eq, sum_add_distrib]
  simp

theorem series_kernel (w : ℕ) (p t : Counts)
    (hp : p.separate ≤ p.both) (ht : t.separate ≤ t.both) (x y : Shade q) :
    (∑ z : Shade q, branch w z * (kernel p x z * kernel t z y)) =
      kernel (joinAt w p t) x y := by
  rw [Fintype.sum_option]
  cases x <;> cases y <;> simp only [kernel,branch,joinAt,Nat.cast_add,Nat.cast_mul,
    Nat.cast_sub hp,Nat.cast_sub ht,← mul_sum]
  · rw [sum_const_zero]
    ring
  · rename_i j
    simp_rw [show ∀ k : Fin (q+1), k = j ↔ j = k from fun k => eq_comm]
    rw [color_row]
    ring
  · rw [← sum_mul,color_row]
    ring
  · rw [color_dot]
    split <;> ring

theorem extend_branch (w : ℕ) (x : Shade q) :
    (∑ z : Shade q, branch w z * kernel arc x z) = branch (w+1) x := by
  rw [Fintype.sum_option]
  cases x with
  | none => simp [kernel,arc,branch]
  | some i =>
    simp only [kernel,arc,branch,← mul_sum]
    rw [color_row]
    push_cast
    ring

theorem two_kernel (a : ℕ) (x y : Shade q) :
    (∑ z : Shade q, branch a z * (kernel arc x z * kernel arc z y)) =
      kernel (two a) x y :=
  series_kernel a arc arc (by decide) (by decide) x y

theorem three_kernel (a b : ℕ) (x y : Shade q) :
    (∑ z : Shade q, branch a z * (kernel arc x z * kernel (two b) z y)) =
      kernel (three a b) x y :=
  series_kernel a arc (two b) (by decide) (by rw [two_count]; dsimp; omega) x y

theorem bundle_kernel (a b : ℕ) (ps : List Counts) (x y : Shade q) :
    (ps.map (fun p => kernel p x y)).prod * (branch a x * branch b y) =
      kernel (decorate a b ps) x y := by
  induction ps with
  | nil =>
    cases x <;> cases y <;> simp [decorate,kernel,branch]
  | cons p ps ih =>
    change _ = kernel (parallel p (decorate a b ps)) x y
    rw [parallel_kernel, List.map_cons,List.prod_cons,mul_assoc,ih]

theorem balanced (x y : Shade q) :
    (nonedgePaths.map (fun p => kernel p x y)).prod * (branch 6237 x * branch 9625 y) =
    (edgePaths.map (fun p => kernel p x y)).prod * (branch 5250 x * branch 12375 y) := by
  rw [bundle_kernel,bundle_kernel,nonedge_counts,edge_counts]

end CoreConstruction
