import UniformPairs

namespace CoreConstruction
open SimpleGraph Finset

variable {V T : Type} {q : ℕ} (A : EdgeIndex (⊤ : SimpleGraph V) T)

theorem uniform_swap (x y : Shade q) :
    kernel uniform x y = kernel uniform y x := by
  cases x <;> cases y <;> simp [uniform,kernel,eq_comm]

/-- A vertex permutation reindexes the unordered pairs, possibly reversing endpoints. -/
theorem uniform_perm [Fintype T] (e : Equiv.Perm V) (g : V → Shade q) :
    (∏ t, kernel uniform (g (e (A.src t))) (g (e (A.dst t)))) =
    ∏ t, kernel uniform (g (A.src t)) (g (A.dst t)) := by
  have pair (t : T) : ∃ u, s(A.src u,A.dst u) = s(e (A.src t),e (A.dst t)) := by
    apply (A.covers _ _).mp
    exact show e (A.src t) ≠ e (A.dst t) from
      fun h => ((A.covers _ _).mpr ⟨t,rfl⟩).ne (e.injective h)
  choose r hr using pair
  have inj : Function.Injective r := by
    intro i j hij
    apply A.inj
    have he := (hr i).symm.trans ((congrArg (fun t => s(A.src t,A.dst t)) hij).trans (hr j))
    rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact Sym2.eq_iff.mpr (Or.inl ⟨e.injective ha,e.injective hb⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨e.injective ha,e.injective hb⟩)
  let b := Equiv.ofBijective r (Finite.injective_iff_bijective.mp inj)
  refine Fintype.prod_equiv b _ _ fun t => ?_
  change _ = kernel uniform (g (A.src (r t))) (g (A.dst (r t)))
  rcases Sym2.eq_iff.mp (hr t) with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [ha,hb]
  · rw [ha,hb,uniform_swap]

theorem uniform_pinned [Fintype V] [DecidableEq V] [Fintype T] (u v : V) (n : ℕ) :
    (∑ g : V → Shade n, pin (g u) * ∏ t, kernel uniform (g (A.src t)) (g (A.dst t))) =
    ∑ g : V → Shade n, pin (g v) * ∏ t, kernel uniform (g (A.src t)) (g (A.dst t)) := by
  let e := Equiv.swap u v
  let b : Equiv.Perm (V → Shade n) :=
    ⟨fun f => f ∘ e,fun f => f ∘ e.symm,
      fun f => by funext x; simp,fun f => by funext x; simp⟩
  refine Fintype.sum_equiv b _ _ fun g => ?_
  change _ = pin (g (e v)) * ∏ t, kernel uniform (g (e (A.src t))) (g (e (A.dst t)))
  rw [uniform_perm A e g, show e v = u from Equiv.swap_apply_right u v]

theorem equal_extension [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hc : G.Connected) :
    ∃ (W D : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype D)
      (H : SimpleGraph W) (_ : EdgeIndex H D) (i : V ↪ W),
      H.Connected ∧ (∀ v u, H.Adj (i v) (i u) ↔ G.Adj v u) ∧
      ∀ u v, score H (i u) = score H (i v) := by
  classical
  obtain ⟨B⟩ := index_edges (⊤ : SimpleGraph V)
  let _ := Fintype.ofFinite (⊤ : SimpleGraph V).edgeSet
  obtain ⟨W,D,fw,dw,fd,H,J,i,ch,adj,weight⟩ := uniform_extension B G hc
  refine ⟨W,D,fw,dw,fd,H,J,i,ch,adj,?_⟩
  intro u v
  apply score_eq_of_mass J
  intro n
  exact (weight n (fun g => pin (g u))).trans
    ((uniform_pinned B u v n).trans (weight n (fun g => pin (g v))).symm)

end CoreConstruction
