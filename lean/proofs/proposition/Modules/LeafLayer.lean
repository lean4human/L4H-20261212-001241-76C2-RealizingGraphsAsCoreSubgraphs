import RootSymmetry

namespace CoreConstruction
open SimpleGraph Finset

variable {V E T : Type} [Fintype V] [DecidableEq V] [Fintype E]
  {G : SimpleGraph V} (I : EdgeIndex G E)

/-- Attach one leaf for each label. Labels may have the same parent. -/
theorem leaf_layer (parent : T → V) (s : Finset T) :
    ∃ (W D : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype D)
      (H : SimpleGraph W) (J : EdgeIndex H D) (i : V ↪ W),
      (∀ v u, H.Adj (i v) (i u) ↔ G.Adj v u) ∧
      (∀ z, z ∉ Set.range i → ∃ t ∈ s, ∀ u, H.Adj z u ↔ u = i (parent t)) ∧
      ∀ (q : ℕ) (w : (V → Shade q) → ZMod (q+1)),
        (∑ f : W → Shade q, w (f ∘ i) * mass J f) =
          ∑ g : V → Shade q,
            (w g * ∏ t ∈ s, branch 2 (g (parent t))) * mass I g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨V,E,inferInstance,inferInstance,inferInstance,G,I,
      Function.Embedding.refl V,fun _ _ => Iff.rfl,?_,?_⟩
    · exact fun z hz => False.elim (hz ⟨z,rfl⟩)
    · intro q w
      refine sum_congr rfl fun f _ => ?_
      rw [prod_empty,mul_one]
      rfl
  | @insert t s ht ih =>
    obtain ⟨W,D,fw,dw,fd,H,J,i,adj,leaf,weight⟩ := ih
    let a := i (parent t)
    let j : V ↪ Option W := ⟨fun v => some (i v),fun _ _ h => i.injective (Option.some.inj h)⟩
    refine ⟨Option W,D ⊕ Unit,inferInstance,inferInstance,inferInstance,
      attach H (oneEnd a),attachIndex J (oneEnd a),j,adj,?_,?_⟩
    · intro z hz
      cases z with
      | none =>
        refine ⟨t,mem_insert_self _ _,?_⟩
        intro u
        cases u with
        | none => exact iff_of_false id (by change none ≠ some a; simp)
        | some u =>
          change (∃ _ : Unit, a = u) ↔ some u = some a
          simp [eq_comm]
      | some v =>
        have hv : v ∉ Set.range i := by
          rintro ⟨b,rfl⟩
          exact hz ⟨b,rfl⟩
        obtain ⟨r,hr,hl⟩ := leaf v hv
        refine ⟨r,mem_insert_of_mem hr,?_⟩
        intro u
        cases u with
        | none =>
          have hne : a ≠ v := fun h => hv ⟨parent t,h⟩
          change (∃ _ : Unit, a = v) ↔ none = some (i (parent r))
          simp [hne]
        | some u =>
          change H.Adj v u ↔ some u = some (i (parent r))
          simpa using hl u
    · intro q w
      have step := pendant_step J a 1 (fun f : W → Shade q => w (f ∘ i))
      have unit (z : Shade q) : (branch 1 z : ZMod (q+1)) = 1 := by
        cases z <;> simp [branch]
      simp only [unit,mul_one] at step
      refine step.trans ?_
      simp_rw [mul_comm (mass J _)]
      refine (weight q (fun g => w g * branch 2 (g (parent t)))).trans ?_
      refine sum_congr rfl fun g _ => ?_
      rw [prod_insert ht,← mul_assoc]

theorem leaf_pinned [Fintype T] (A : EdgeIndex (⊤ : SimpleGraph V) T)
    (u v : V) (n k : ℕ) :
    (∑ g : V → Shade n, (pin (g u) * ∏ a : V × Fin k, branch 2 (g a.1)) *
      ∏ t, kernel uniform (g (A.src t)) (g (A.dst t))) =
    ∑ g : V → Shade n, (pin (g v) * ∏ a : V × Fin k, branch 2 (g a.1)) *
      ∏ t, kernel uniform (g (A.src t)) (g (A.dst t)) := by
  let e := Equiv.swap u v
  let b : Equiv.Perm (V → Shade n) :=
    ⟨fun f => f ∘ e,fun f => f ∘ e.symm,
      fun f => by funext x; simp,fun f => by funext x; simp⟩
  refine Fintype.sum_equiv b _ _ fun g => ?_
  have he : (∏ a : V × Fin k, branch 2 (g (e a.1))) =
      ∏ a : V × Fin k, branch 2 (g a.1) :=
    Fintype.prod_equiv (Equiv.prodCongr e (Equiv.refl (Fin k))) _ _ (fun _ => rfl)
  change _ = (pin (g (e v)) * ∏ a : V × Fin k, branch 2 (g (e a.1))) *
    ∏ t, kernel uniform (g (e (A.src t))) (g (e (A.dst t)))
  rw [he,uniform_perm A e g,show e v = u from Equiv.swap_apply_right u v]

/-- The same intermediate graph works for every number of leaves per terminal. -/
theorem leaf_family (hc : G.Connected) :
    ∃ (U C : Type) (_ : Fintype U) (_ : DecidableEq U) (_ : Fintype C)
      (K : SimpleGraph U) (L : EdgeIndex K C) (i : V ↪ U),
      K.Connected ∧ (∀ v u, K.Adj (i v) (i u) ↔ G.Adj v u) ∧
      ∀ k : ℕ, ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (j : U ↪ W),
        H.Connected ∧ (∀ v u, H.Adj (j v) (j u) ↔ K.Adj v u) ∧
        (∀ z, z ∉ Set.range j → ∃ v, ∀ u, H.Adj z u ↔ u = j (i v)) ∧
        (∀ u v, score H (j (i u)) = score H (j (i v))) ∧
        ∀ (u : U) (n : ℕ), (score H (j u) : ZMod (n+1)) =
          ∑ g : U → Shade n, (pin (g u) * ∏ t : V × Fin k, branch 2 (g (i t.1))) * mass L g := by
  classical
  obtain ⟨A⟩ := index_edges (⊤ : SimpleGraph V)
  let _ := Fintype.ofFinite (⊤ : SimpleGraph V).edgeSet
  obtain ⟨U,C,fu,du,fc,K,L,i,ck,hi,si⟩ := uniform_extension A G hc
  refine ⟨U,C,fu,du,fc,K,L,i,ck,hi,?_⟩
  intro k
  obtain ⟨W,D,fw,dw,fd,H,J,j,hj,leaf,sj⟩ :=
    leaf_layer L (fun t : V × Fin k => i t.1) univ
  refine ⟨W,fw,H,j,?_,hj,?_,?_,?_⟩
  · apply extension_connected ck j hj
    intro z
    by_cases hz : z ∈ Set.range j
    · obtain ⟨u,rfl⟩ := hz
      exact ⟨u,Reachable.rfl⟩
    obtain ⟨t,_,ht⟩ := leaf z hz
    exact ⟨i t.1,((ht _).mpr rfl).reachable⟩
  · intro z hz
    obtain ⟨t,_,ht⟩ := leaf z hz
    exact ⟨t.1,ht⟩
  · intro u v
    apply score_eq_of_mass J
    intro n
    have transfer (x : V) := (sj n (fun f => pin (f (i x)))).trans
      (si n (fun g => pin (g x) * ∏ a : V × Fin k, branch 2 (g a.1)))
    exact (transfer u).trans ((leaf_pinned A u v n k).trans (transfer v).symm)
  · intro u n
    exact (score_sum J (j u) n).trans (sj n (fun g => pin (g u)))

end CoreConstruction
