import WeightedCount
import Dominance

namespace CoreConstruction
open SimpleGraph Finset

variable {V U : Type} [Fintype V] [Fintype U] {G : SimpleGraph V} {K : SimpleGraph U}

theorem old_gap (hc : G.Connected) (i : V ↪ U)
    (hi : ∀ v u, K.Adj (i v) (i u) ↔ G.Adj v u)
    (b : ℕ) (hb : Nat.card K.Subgraph < b) (x : V) (z : U) (hz : z ∉ Set.range i) :
    rootedTotal K z (fun s => b ^ terminalCount i s) <
      rootedTotal K (i x) (fun s => b ^ terminalCount i s) := by
  classical
  let _ := Fintype.ofFinite K.Subgraph
  let sets (u : U) := univ.filter (fun L : K.Subgraph => L.Connected ∧ u ∈ L.verts)
  let P : K.Subgraph := (⊤ : K.Subgraph).induce (Set.range i)
  have cp : P.Connected := by
    apply (K.connected_induce_iff).mp
    let f : G →g K.induce (Set.range i) :=
      ⟨fun v => ⟨i v,⟨v,rfl⟩⟩, fun {u v} h => (hi u v).mpr h⟩
    apply hc.map f
    rintro ⟨_,v,rfl⟩
    exact ⟨v,rfl⟩
  have count (s : Set U) : terminalCount i s =
      (univ.filter (fun v : V => i v ∈ s)).card := by
    unfold terminalCount
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have total (u : U) : rootedTotal K u (fun s => b ^ terminalCount i s) =
      ∑ L ∈ sets u, b ^ terminalCount i L.verts := by
    unfold rootedTotal sets
    rw [sum_filter]
  rw [total,total]
  apply strict_gap (sets (i x)) (sets z) (fun L => terminalCount i L.verts)
    (Fintype.card V) b
  · let _ := hc.nonempty
    exact Fintype.card_pos
  · rw [Nat.card_eq_fintype_card] at hb
    exact lt_of_le_of_lt (card_le_univ _) hb
  · intro L hl h
    rw [count,← card_univ] at h
    have eq := eq_of_subset_of_card_le (filter_subset (fun v => i v ∈ L.verts) univ) h
    have hx := mem_filter.mp (eq.symm ▸ mem_univ x :
      x ∈ univ.filter (fun v => i v ∈ L.verts))
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hl).2.1,hx.2⟩
  · refine ⟨P,mem_filter.mpr ⟨mem_univ _,cp,?_⟩,?_,?_⟩
    · exact Set.mem_range_self x
    · exact fun h => hz (mem_filter.mp h).2.2
    · rw [count]
      rw [filter_true_of_mem (fun v _ => show i v ∈ P.verts from Set.mem_range_self v),
        card_univ]

end CoreConstruction
