import Mathlib

namespace CoreConstruction
open SimpleGraph

variable {V : Type} (G : SimpleGraph V) (r : V) (q : ℕ)

def Pinned := {f : V → Fin (q+1) // f r = 0 ∧ ∀ a b, G.Adj a b → f a = f b}

abbrev Other := {c : G.ConnectedComponent // c ≠ G.connectedComponentMk r}

theorem constant_on_walk (f : Pinned G r q) {a b : V} (p : G.Walk a b) :
    f.val a = f.val b := by
  induction p with
  | nil => rfl
  | cons e _ ih => exact (f.property.2 _ _ e).trans ih

def fromVertex (f : Pinned G r q) : G.ConnectedComponent → Fin (q+1) :=
  ConnectedComponent.lift f.val (fun _ _ p _ => constant_on_walk G r q f p)

noncomputable def toVertex (f : Other G r → Fin (q+1)) : Pinned G r q := by
  classical
  let g := fun c : G.ConnectedComponent =>
    if h : c ≠ G.connectedComponentMk r then f ⟨c,h⟩ else 0
  exact ⟨fun x => g (G.connectedComponentMk x), by simp [g],
    fun x y e => congrArg g (ConnectedComponent.sound e.reachable)⟩

noncomputable def pinEquiv : Pinned G r q ≃ (Other G r → Fin (q+1)) where
  toFun f c := fromVertex G r q f c.val
  invFun := toVertex G r q
  left_inv f := by
    classical
    apply Subtype.ext
    funext x
    change (if h : G.connectedComponentMk x ≠ G.connectedComponentMk r
      then fromVertex G r q f (G.connectedComponentMk x) else 0) = f.val x
    split
    · rfl
    · rename_i h
      have he := congrArg (fromVertex G r q f) (not_not.mp h)
      exact f.property.1.symm.trans he.symm
  right_inv f := by
    classical
    funext c
    obtain ⟨c,hc⟩ := c
    induction c using ConnectedComponent.ind with
    | h x =>
      change (if h : G.connectedComponentMk x ≠ G.connectedComponentMk r
        then f ⟨_,h⟩ else 0) = f ⟨_,hc⟩
      rw [dite_eq_left hc]

theorem pin_card [Finite V] :
    Nat.card (Pinned G r q) = (q+1) ^ Nat.card (Other G r) := by
  classical
  rw [Nat.card_congr (pinEquiv G r q), Nat.card_fun, Nat.card_fin]

theorem other_empty : IsEmpty (Other G r) ↔ G.Connected := by
  constructor
  · intro he
    apply (G.connected_iff_exists_forall_reachable).mpr
    refine ⟨r, fun y => ?_⟩
    apply Reachable.symm
    apply ConnectedComponent.exact
    by_contra hn
    exact he.false ⟨G.connectedComponentMk y,hn⟩
  · intro hc
    exact ⟨fun c => c.property (hc.preconnected.subsingleton_connectedComponent.elim _ _)⟩

theorem pin_mod [Finite V] [Decidable G.Connected] :
    Nat.ModEq (q+1) (Nat.card (Pinned G r q)) (if G.Connected then 1 else 0) := by
  rw [pin_card]
  split
  · rename_i h
    have := (other_empty G r).mpr h
    simp
    exact Nat.ModEq.refl _
  · rename_i h
    have : Nonempty (Other G r) := not_isEmpty_iff.mp (mt (other_empty G r).mp h)
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self _ (Nat.card_pos.ne'))

end CoreConstruction
