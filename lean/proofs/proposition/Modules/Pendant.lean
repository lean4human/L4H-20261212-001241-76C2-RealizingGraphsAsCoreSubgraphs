import PathStep

namespace CoreConstruction
open SimpleGraph

/-- Realize the branch factor by adding a chain of exactly n new vertices. -/
theorem pendant (n : ℕ) {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : SimpleGraph V} (I : EdgeIndex G E) (x : V) :
    ∃ (W D : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype D)
      (H : SimpleGraph W) (J : EdgeIndex H D) (i : V ↪ W),
      Fintype.card W = Fintype.card V + n ∧
      (∀ v u, H.Adj (i v) (i u) ↔ G.Adj v u) ∧
      (∀ z, ∃ v, H.Reachable z (i v)) ∧
      ∀ (q : ℕ) (w : (V → Shade q) → ZMod (q+1)),
        (∑ f : W → Shade q, w (f ∘ i) * mass J f) =
          ∑ g : V → Shade q, (w g * branch (n+1) (g x)) * mass I g := by
  induction n generalizing V E with
  | zero =>
    refine ⟨V,E,inferInstance,inferInstance,inferInstance,G,I,Function.Embedding.refl V,
      rfl,fun _ _ => Iff.rfl,fun z => ⟨z,Reachable.rfl⟩,?_⟩
    intro q w
    refine Finset.sum_congr rfl fun g _ => ?_
    change w g * mass I g = (w g * branch 1 (g x)) * mass I g
    cases g x <;> simp [branch]
  | succ n ih =>
    obtain ⟨W,D,fw,dw,fd,H,J,i,hcard,hadj,hreach,hsum⟩ :=
      ih (attachIndex I (oneEnd x)) none
    let e : V ↪ W := ⟨fun v => i (some v),fun _ _ h => Option.some.inj (i.injective h)⟩
    refine ⟨W,D,fw,dw,fd,H,J,e,?_,fun u v => hadj (some u) (some v),?_,?_⟩
    · rw [hcard,Fintype.card_option]
      omega
    · intro z
      obtain ⟨v,hv⟩ := hreach z
      cases v with
      | some u => exact ⟨u,hv⟩
      | none =>
        have ha : H.Adj (i none) (i (some x)) := (hadj _ _).mpr ⟨(),rfl⟩
        exact ⟨x,hv.trans ha.reachable⟩
    · intro q w
      refine (hsum q (fun f => w (f ∘ some))).trans ?_
      rw [pendant_step I x (n+1) w]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end CoreConstruction
