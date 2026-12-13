import RootSum

namespace CoreConstruction
open SimpleGraph Finset

theorem leaf_gap {W : Type} [Finite W] {H : SimpleGraph W} {z p q : W}
    (leaf : ∀ u, H.Adj z u ↔ u = p) (edge : H.Adj p q) (hne : z ≠ q) :
    score H z < score H p := by
  classical
  let _ := Fintype.ofFinite H.Subgraph
  let S (u : W) := univ.filter (fun L : H.Subgraph => L.Connected ∧ u ∈ L.verts)
  have mem (L : H.Subgraph) (u : W) : L ∈ S u ↔ L.Connected ∧ u ∈ L.verts := by
    simp [S]
  have sc (u : W) : score H u = (S u).card := by
    rw [score,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have hzp := ((leaf p).mpr rfl).ne
  have small : S z \ S p ⊆ {H.singletonSubgraph z} := by
    intro L h
    obtain ⟨hz,hp⟩ := mem_sdiff.mp h
    obtain ⟨hc,hz⟩ := (mem L z).mp hz
    rw [mem_singleton,eq_singletonSubgraph_iff_verts_eq]
    apply Set.eq_singleton_iff_unique_mem.mpr
    refine ⟨hz,fun w hw => ?_⟩
    by_contra hne'
    let _ : Nontrivial L.verts := ⟨⟨⟨w,hw⟩,⟨z,hz⟩,fun e => hne' (congrArg Subtype.val e)⟩⟩
    obtain ⟨u,hu⟩ := hc.preconnected.exists_adj_of_nontrivial ⟨z,hz⟩
    exact hp ((mem L p).mpr ⟨hc,((leaf u).mp hu.adj_sub) ▸ hu.snd_mem⟩)
  have large : {H.singletonSubgraph p,H.subgraphOfAdj edge} ⊆ S p \ S z := by
    intro L h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl | rfl
    · rw [mem_sdiff,mem,mem]
      exact ⟨⟨Subgraph.singletonSubgraph_connected,rfl⟩,fun h => hzp h.2⟩
    · rw [mem_sdiff,mem,mem]
      refine ⟨⟨Subgraph.subgraphOfAdj_connected edge,Set.mem_insert _ _⟩,?_⟩
      exact fun h => Or.elim h.2 hzp hne
  have diff : H.singletonSubgraph p ≠ H.subgraphOfAdj edge := by
    intro h
    have hq : q ∈ (H.subgraphOfAdj edge).verts := by simp
    rw [← h] at hq
    exact edge.ne' hq
  have a := card_le_card small
  have b := card_le_card large
  rw [card_singleton] at a
  rw [card_insert_of_notMem (by simpa using diff),card_singleton] at b
  have c := card_sdiff_add_card_inter (S z) (S p)
  have d := card_sdiff_add_card_inter (S p) (S z)
  rw [inter_comm] at d
  rw [sc,sc]
  omega

end CoreConstruction
