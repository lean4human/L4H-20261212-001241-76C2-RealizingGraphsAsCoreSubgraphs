import RootSum

namespace CoreConstruction
open SimpleGraph

variable {V W : Type} [Finite W] (G : SimpleGraph V) (H : SimpleGraph W)

theorem induced_core (f : V → W) (inj : Function.Injective f)
    (adj : ∀ x y, H.Adj (f x) (f y) ↔ G.Adj x y)
    (eq : ∀ x y q, Nat.ModEq (q+1) (partition H (f x) q) (partition H (f y) q))
    (gap : ∀ w, w ∉ Set.range f → ∃ x, score H w < score H (f x)) :
    Nonempty (SimpleGraph.Iso (H.induce {v | ∀ w, score H w ≤ score H v}) G) := by
  let C : Set W := {v | ∀ w, score H w ≤ score H v}
  have same (x y : V) := equal_scores H (f x) (f y) (eq x y)
  have mem (x : V) : f x ∈ C := by
    intro w
    by_cases hw : w ∈ Set.range f
    · obtain ⟨y, rfl⟩ := hw
      exact (same y x).le
    obtain ⟨y,hy⟩ := gap w hw
    exact hy.le.trans (same y x).le
  let g : V → C := fun x => ⟨f x,mem x⟩
  have bij : Function.Bijective g := by
    refine ⟨fun _ _ h => inj (congrArg Subtype.val h), ?_⟩
    intro u
    have hw : u.val ∈ Set.range f := by
      by_contra hn
      obtain ⟨x,hx⟩ := gap u.val hn
      exact (not_lt_of_ge (u.property (f x))) hx
    obtain ⟨x,hx⟩ := hw
    exact ⟨x,Subtype.ext hx⟩
  let iso : SimpleGraph.Iso G (H.induce C) :=
    { toEquiv := Equiv.ofBijective g bij
      map_rel_iff' := by intro x y; exact adj x y }
  exact ⟨iso.symm⟩

end CoreConstruction
