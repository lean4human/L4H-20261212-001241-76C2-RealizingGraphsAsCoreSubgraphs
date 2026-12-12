import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.Connected →
    ∃ (W : Type) (_ : Finite W) (H : SimpleGraph W),
      let subgraphNumber (v : W) : ℕ :=
        Nat.card {K : H.Subgraph // K.Connected ∧ v ∈ K.verts}
      let core : Set W := {v | ∀ w : W, subgraphNumber w ≤ subgraphNumber v}
      H.Connected ∧ Nonempty (SimpleGraph.Iso (H.induce core) G)
