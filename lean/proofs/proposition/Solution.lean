import Target
import ScoreGap
import LeafGap
import CoreIso

open CoreConstruction

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro V fv G hc
  let _ := Fintype.ofFinite V
  cases subsingleton_or_nontrivial V with
  | inl h =>
    refine ⟨V,fv,G,hc,?_⟩
    apply induced_core G G id Function.injective_id (fun _ _ => Iff.rfl)
    · intro x y q
      rw [Subsingleton.elim x y]
    · exact fun z hz => False.elim (hz ⟨z,rfl⟩)
  | inr h =>
    obtain ⟨U,C,fu,du,fc,K,L,i,_,hi,family⟩ := leaf_family hc
    let k := Nat.card K.Subgraph + 2
    have big : Nat.card K.Subgraph < 2 ^ k :=
      lt_trans (by unfold k; omega : Nat.card K.Subgraph < k) (Nat.lt_two_pow_self)
    obtain ⟨W,fw,H,j,ch,hj,leaf,same,weight⟩ := family k
    refine ⟨W,inferInstance,H,ch,?_⟩
    apply induced_core G H (j ∘ i) (j.injective.comp i.injective)
    · exact fun x y => (hj _ _).trans (hi x y)
    · intro x y q
      have hx := partition_mod H (j (i x)) q
      rw [same x y] at hx
      exact hx.trans (partition_mod H (j (i y)) q).symm
    intro z hz
    by_cases hz' : z ∈ Set.range j
    · obtain ⟨u,rfl⟩ := hz'
      have hu : u ∉ Set.range i := by
        rintro ⟨v,rfl⟩
        exact hz ⟨v,rfl⟩
      obtain ⟨x⟩ := hc.nonempty
      refine ⟨x,?_⟩
      have sc (a : U) := leaf_score a i L k _ (weight a)
      change score H (j u) < score H (j (i x))
      rw [sc,sc]
      exact old_gap hc i hi _ big x u hu
    obtain ⟨x,hx⟩ := leaf z hz'
    obtain ⟨y,hy⟩ := hc.preconnected.exists_adj_of_nontrivial x
    exact ⟨x, leaf_gap hx ((hj _ _).mpr ((hi x y).mpr hy))
      (fun e => hz' ⟨i y,e.symm⟩)⟩
