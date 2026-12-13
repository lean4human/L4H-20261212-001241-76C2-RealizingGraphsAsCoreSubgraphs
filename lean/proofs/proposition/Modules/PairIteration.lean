import ParallelPaths

namespace CoreConstruction
open SimpleGraph Finset

variable {V E T : Type} [Fintype V] [DecidableEq V] [Fintype E]
  {G : SimpleGraph V} (I : EdgeIndex G E)

/-- Iterate independent extensions with all terminals on the original graph. -/
theorem realize_pairs (x y : T → V) (p : T → Counts)
    (hne : ∀ t, x t ≠ y t) (hb : ∀ t, Buildable (p t)) (s : Finset T) :
    ∃ (W D : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype D)
      (H : SimpleGraph W) (J : EdgeIndex H D) (i : V ↪ W),
      (∀ v u, H.Adj (i v) (i u) ↔ G.Adj v u) ∧
      (∀ z, ∃ v, H.Reachable z (i v)) ∧
      (∀ t ∈ s, H.Reachable (i (x t)) (i (y t))) ∧
      ∀ (q : ℕ) (w : (V → Shade q) → ZMod (q+1)),
        (∑ f : W → Shade q, w (f ∘ i) * mass J f) =
          ∑ g : V → Shade q,
            (w g * ∏ t ∈ s, kernel (p t) (g (x t)) (g (y t))) * mass I g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨V,E,inferInstance,inferInstance,inferInstance,G,I,
      Function.Embedding.refl V,fun _ _ => Iff.rfl,fun z => ⟨z,Reachable.rfl⟩,
      fun t ht => False.elim (notMem_empty t ht),?_⟩
    intro q w
    refine sum_congr rfl fun f _ => ?_
    rw [prod_empty,mul_one]
    rfl
  | @insert t s ht ih =>
    obtain ⟨U,C,fu,du,fc,K,L,i,hi,ri,li,si⟩ := ih
    obtain ⟨W,D,fw,dw,fd,H,J,j,hj,rj,link,sj⟩ :=
      hb t L (i (x t)) (i (y t)) (fun he => hne t (i.injective he))
    let m : K →g H := ⟨j, fun {u v} huv => (hj u v).mpr huv⟩
    refine ⟨W,D,fw,dw,fd,H,J,i.trans j,fun u v => (hj _ _).trans (hi u v),?_,?_,?_⟩
    · intro z
      obtain ⟨u,hu⟩ := rj z
      obtain ⟨v,hv⟩ := ri u
      exact ⟨v,hu.trans (hv.map m)⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact link
      · exact (li a ha).map m
    · intro q w
      refine (sj q (fun f => w (f ∘ i))).trans ?_
      refine (si q (fun f => w f * kernel (p t) (f (x t)) (f (y t)))).trans ?_
      refine sum_congr rfl fun f _ => ?_
      rw [prod_insert ht,← mul_assoc]

omit [Fintype V] [DecidableEq V] in
theorem extension_connected {W : Type} {H : SimpleGraph W} (hG : G.Connected)
    (i : V ↪ W) (adj : ∀ v u, H.Adj (i v) (i u) ↔ G.Adj v u)
    (reach : ∀ z, ∃ v, H.Reachable z (i v)) : H.Connected := by
  let m : G →g H := ⟨i, fun {u v} h => (adj u v).mpr h⟩
  obtain ⟨v⟩ := hG.nonempty
  let _ : Nonempty W := ⟨i v⟩
  refine { preconnected := ?_ }
  intro z w
  obtain ⟨a,ha⟩ := reach z
  obtain ⟨b,hb⟩ := reach w
  exact ha.trans (((hG a b).map m).trans hb.symm)

end CoreConstruction
