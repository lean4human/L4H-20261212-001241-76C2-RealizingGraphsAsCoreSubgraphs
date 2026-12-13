import Decorated

namespace CoreConstruction
open SimpleGraph

abbrev Shade (q : ℕ) := Option (Fin (q+1))

variable {V : Type} (G : SimpleGraph V) (r : V) (q : ℕ)
abbrev Assign := {f : V → Shade q // f r = some 0}

def eligible (f : V → Shade q) : Set (Sym2 V) :=
  {e | ∀ x y, e = s(x,y) → G.Adj x y ∧ f x ≠ none ∧ f x = f y}

def choicesEquiv : Decorated G r q ≃
    Σ c : Assign r q, ↥(𝒫 (eligible G q c.val)) where
  toFun d := ⟨⟨d.color,d.root⟩, d.edges, by
    intro e he x y h
    subst e
    exact d.valid x y he⟩
  invFun p := ⟨p.1.val,p.1.property,p.2.val,fun x y h => p.2.property h x y rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem color_sum [Fintype V] [DecidableEq V] :
    Nat.card (Decorated G r q) =
      ∑ c : Assign r q, 2 ^ Nat.card (eligible G q c.val) := by
  classical
  rw [Nat.card_congr (choicesEquiv G r q), Nat.card_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Nat.card_congr (Equiv.Set.powerset (eligible G q c.val)),
    Nat.card_eq_fintype_card,Fintype.card_set,Nat.card_eq_fintype_card]

end CoreConstruction
