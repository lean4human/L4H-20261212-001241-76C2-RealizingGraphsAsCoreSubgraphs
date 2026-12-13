import PairIteration

namespace CoreConstruction
open SimpleGraph Finset

variable {V T : Type}

/-- Orient an edge set once. Each unordered pair is represented exactly once. -/
theorem index_edges (G : SimpleGraph V) : Nonempty (EdgeIndex G G.edgeSet) := by
  have rep : ∀ e : G.edgeSet, ∃ a b : V, s(a,b) = e.val := by
    rintro ⟨e,_⟩
    induction e using Sym2.ind with
    | h a b => exact ⟨a,b,rfl⟩
  choose x y h using rep
  refine ⟨⟨x,y,?_,?_⟩⟩
  · intro a b hab
    exact Subtype.ext ((h a).symm.trans (hab.trans (h b)))
  · intro a b
    constructor
    · intro hab
      exact ⟨⟨s(a,b),hab⟩,h _⟩
    · rintro ⟨e,he⟩
      have he' := (h e).symm.trans he
      exact show s(a,b) ∈ G.edgeSet from he' ▸ e.property

variable (A : EdgeIndex (⊤ : SimpleGraph V) T) (G : SimpleGraph V)

def present (t : T) : Prop := G.Adj (A.src t) (A.dst t)

def restrict_edges : EdgeIndex G {t // present A G t} where
  src t := A.src t.val
  dst t := A.dst t.val
  inj := fun _ _ h => Subtype.ext (A.inj h)
  covers x y := by
    constructor
    · intro h
      obtain ⟨t,ht⟩ := (A.covers x y).mp (show x ≠ y from h.ne)
      have he : s(A.src t,A.dst t) ∈ G.edgeSet := ht.symm ▸
        (show s(x,y) ∈ G.edgeSet from h)
      exact ⟨⟨t,he⟩,ht⟩
    · rintro ⟨t,ht⟩
      have he : s(A.src t.val,A.dst t.val) ∈ G.edgeSet := t.property
      exact show s(x,y) ∈ G.edgeSet from ht ▸ he

open Classical in
noncomputable def extra (t : T) : Counts :=
  if present A G t then decorate 5250 12375 edgePaths.tail else uniform

theorem extra_buildable (t : T) : Buildable (extra A G t) := by
  unfold extra
  split
  · exact build_edge
  · exact build_nonedge

theorem uniform_product [Fintype T] [Fintype {t // present A G t}]
    {q : ℕ} (g : V → Shade q) :
    (∏ t, kernel (extra A G t) (g (A.src t)) (g (A.dst t))) *
      mass (restrict_edges A G) g =
    ∏ t, kernel uniform (g (A.src t)) (g (A.dst t)) := by
  classical
  let f := fun t => kernel arc (g (A.src t)) (g (A.dst t))
  have eq : mass (restrict_edges A G) g = ∏ t, if present A G t then f t else 1 := by
    rw [← prod_filter,prod_subtype (p := present A G) _ (by simp) f]
    rfl
  rw [eq,← prod_mul_distrib]
  apply prod_congr rfl
  intro t _
  by_cases ht : present A G t
  · rw [mul_comm]
    simpa [extra,ht,f] using edge_balance (g (A.src t)) (g (A.dst t))
  · simp [extra,ht]

theorem uniform_extension [Fintype V] [DecidableEq V] [Fintype T] (hc : G.Connected) :
    ∃ (W D : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype D)
      (H : SimpleGraph W) (J : EdgeIndex H D) (i : V ↪ W),
      H.Connected ∧ (∀ v u, H.Adj (i v) (i u) ↔ G.Adj v u) ∧
      ∀ (q : ℕ) (w : (V → Shade q) → ZMod (q+1)),
        (∑ f : W → Shade q, w (f ∘ i) * mass J f) =
          ∑ g : V → Shade q, w g * ∏ t, kernel uniform (g (A.src t)) (g (A.dst t)) := by
  classical
  have hne (t : T) : A.src t ≠ A.dst t :=
    ((A.covers _ _).mpr ⟨t,rfl⟩).ne
  obtain ⟨W,D,fw,dw,fd,H,J,i,hi,ri,_,si⟩ :=
    realize_pairs (restrict_edges A G) A.src A.dst (extra A G) hne (extra_buildable A G) univ
  refine ⟨W,D,fw,dw,fd,H,J,i,extension_connected hc i hi ri,hi,?_⟩
  intro q w
  refine (si q w).trans ?_
  refine sum_congr rfl fun g _ => ?_
  rw [mul_assoc,uniform_product A G g]

end CoreConstruction
