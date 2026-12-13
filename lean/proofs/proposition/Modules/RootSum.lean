import Pinned

namespace CoreConstruction
open SimpleGraph Finset

variable {V : Type} [Finite V] (G : SimpleGraph V)

noncomputable def score (r : V) : ℕ :=
  Nat.card {K : G.Subgraph // K.Connected ∧ r ∈ K.verts}

abbrev AtRoot (r : V) := {K : G.Subgraph // r ∈ K.verts}

noncomputable def partition (r : V) (q : ℕ) : ℕ := by
  classical
  letI := Fintype.ofFinite (AtRoot G r)
  exact ∑ K : AtRoot G r, Nat.card (Pinned K.val.coe ⟨r,K.property⟩ q)

theorem partition_mod (r : V) (q : ℕ) :
    Nat.ModEq (q+1) (partition G r q) (score G r) := by
  classical
  let _ := Fintype.ofFinite (AtRoot G r)
  have e : {K : AtRoot G r // K.val.coe.Connected} ≃
      {K : G.Subgraph // K.Connected ∧ r ∈ K.verts} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun K : G.Subgraph => r ∈ K.verts)
      (fun K => K.coe.Connected)).trans (Equiv.subtypeEquivRight fun K =>
        by rw [Subgraph.connected_iff', and_comm])
  have he : score G r = ∑ K : AtRoot G r, if K.val.coe.Connected then 1 else 0 := by
    rw [score, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype,
      sum_boole]
    simp
  rw [he,partition]
  exact Nat.ModEq.sum fun K _ => pin_mod K.val.coe ⟨r,K.property⟩ q

theorem equal_scores (u v : V)
    (h : ∀ q : ℕ, Nat.ModEq (q+1) (partition G u q) (partition G v q)) :
    score G u = score G v := by
  let q := score G u + score G v
  have hq := ((partition_mod G u q).symm.trans (h q)).trans (partition_mod G v q)
  exact hq.eq_of_lt_of_lt (by omega) (by omega)

end CoreConstruction
