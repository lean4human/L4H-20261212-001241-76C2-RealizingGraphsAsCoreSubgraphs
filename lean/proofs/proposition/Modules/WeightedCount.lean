import LeafLayer

namespace CoreConstruction
open SimpleGraph Finset

variable {V E : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (r : V) (q : ℕ) (w : Set V → ℕ)

/-- Group the same weighted colorings first by subgraph and then by assignment. -/
theorem regroup_weight (G : SimpleGraph V) [Fintype (AtRoot G r)] :
    (∑ K : AtRoot G r, w K.val.verts * Nat.card (Pinned K.val.coe ⟨r,K.property⟩ q)) =
    ∑ c : Assign r q, w {x | c.val x ≠ none} * 2 ^ Nat.card (eligible G q c.val) := by
  classical
  let _ : ∀ K : AtRoot G r, Fintype (Pinned K.val.coe ⟨r,K.property⟩ q) :=
    fun K => by unfold Pinned; infer_instance
  let _ : ∀ c : Assign r q, Fintype ↥(𝒫 (eligible G q c.val)) :=
    fun c => Fintype.ofFinite _
  let b := (decorateEquiv G r q).trans (choicesEquiv G r q)
  calc
    _ = ∑ p : Painted G r q, w p.1.val.verts := by
      rw [Fintype.sum_sigma]
      refine sum_congr rfl fun K _ => ?_
      change _ = ∑ _ : Pinned K.val.coe ⟨r,K.property⟩ q, w K.val.verts
      rw [sum_const,card_univ,smul_eq_mul,Nat.card_eq_fintype_card,mul_comm]
    _ = ∑ p : (Σ c : Assign r q, ↥(𝒫 (eligible G q c.val))),
        w {x | p.1.val x ≠ none} := by
      refine Fintype.sum_equiv b _ _ fun p => ?_
      apply congrArg w
      ext x
      exact (paint_mem G r q p x).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      refine sum_congr rfl fun c _ => ?_
      change (∑ _ : ↥(𝒫 (eligible G q c.val)), w {x | c.val x ≠ none}) = _
      rw [sum_const,card_univ,smul_eq_mul,mul_comm,← Nat.card_eq_fintype_card,
        Nat.card_congr (Equiv.Set.powerset (eligible G q c.val)),
        Nat.card_eq_fintype_card,Fintype.card_set,Nat.card_eq_fintype_card]

noncomputable def rootedTotal (G : SimpleGraph V) (r : V) (w : Set V → ℕ) : ℕ := by
  classical
  let _ := Fintype.ofFinite G.Subgraph
  exact ∑ K : G.Subgraph, if K.Connected ∧ r ∈ K.verts then w K.verts else 0

theorem weighted_mod (G : SimpleGraph V) :
    Nat.ModEq (q+1) (rootedTotal G r w)
      (∑ c : Assign r q, w {x | c.val x ≠ none} * 2 ^ Nat.card (eligible G q c.val)) := by
  classical
  let _ := Fintype.ofFinite G.Subgraph
  let _ := Fintype.ofFinite (AtRoot G r)
  have he : rootedTotal G r w =
      ∑ K : AtRoot G r, w K.val.verts * (if K.val.coe.Connected then 1 else 0) := by
    let f := fun K : G.Subgraph => w K.verts * (if K.coe.Connected then 1 else 0)
    have h := sum_subtype (p := fun K : G.Subgraph => r ∈ K.verts)
      (F := inferInstanceAs (Fintype (AtRoot G r)))
      (univ.filter (fun K => r ∈ K.verts)) (by simp) f
    refine Eq.trans ?_ h
    unfold rootedTotal
    rw [sum_filter]
    refine sum_congr rfl fun K _ => ?_
    by_cases hm : r ∈ K.verts <;> simp [f,hm,Subgraph.connected_iff']
  rw [he,← regroup_weight r q w G]
  exact Nat.ModEq.sum fun K _ =>
    (Nat.ModEq.refl (w K.val.verts)).mul (pin_mod K.val.coe ⟨r,K.property⟩ q).symm

theorem weighted_mass [Fintype E] (I : EdgeIndex G E) :
    (rootedTotal G r w : ZMod (q+1)) =
      ∑ f : V → Shade q, (pin (f r) * (w {x | f x ≠ none} : ZMod (q+1))) * mass I f := by
  classical
  rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr (weighted_mod r q w G), Nat.cast_sum]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hm : ∀ f : V → Shade q, (2 : ZMod (q+1)) ^ Nat.card (eligible G q f) = mass I f :=
    edge_product I
  simp_rw [hm]
  unfold Assign
  rw [← Fintype.sum_subtype_add_sum_subtype (fun f : V → Shade q => f r = some 0)
    (fun f => (pin (f r) * (w {x | f x ≠ none} : ZMod (q+1))) * mass I f)]
  have yes : ∀ f : {f : V → Shade q // f r = some 0}, pin (f.val r) = 1 :=
    fun f => by simp [pin,f.property]
  have no : ∀ f : {f : V → Shade q // ¬ f r = some 0}, pin (f.val r) = 0 :=
    fun f => by simp [pin,f.property]
  simp only [yes,no,one_mul,zero_mul,Finset.sum_const_zero,add_zero]

variable {U : Type} [Fintype U] (i : U ↪ V)

noncomputable def terminalCount (s : Set V) : ℕ :=
  Nat.card {u : U // i u ∈ s}

omit [Fintype V] [DecidableEq V] in
theorem leaf_factor (k : ℕ) (f : V → Shade q) :
    (∏ t : U × Fin k, branch 2 (f (i t.1))) =
    (((2 ^ k : ℕ) ^ terminalCount i {x | f x ≠ none} : ℕ) : ZMod (q+1)) := by
  classical
  rw [Fintype.prod_prod_type]
  have step (u : U) : (∏ _ : Fin k, branch 2 (f (i u))) =
      if f (i u) ≠ none then (2 : ZMod (q+1)) ^ k else 1 := by
    cases f (i u) <;> simp [branch]
  simp_rw [step]
  rw [← prod_filter,prod_const]
  have card : terminalCount i {x | f x ≠ none} =
      (univ.filter (fun u => f (i u) ≠ none)).card := by
    unfold terminalCount
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    rfl
  rw [card,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]

theorem leaf_score [Fintype E] (I : EdgeIndex G E) (k a : ℕ)
    (ha : ∀ n : ℕ, (a : ZMod (n+1)) =
      ∑ f : V → Shade n, (pin (f r) * ∏ t : U × Fin k, branch 2 (f (i t.1))) * mass I f) :
    a = rootedTotal G r (fun s => (2^k)^terminalCount i s) := by
  let w := fun s => (2^k)^terminalCount i s
  let n := a + rootedTotal G r w
  have eq : (a : ZMod (n+1)) = (rootedTotal G r w : ZMod (n+1)) := by
    rw [ha n,weighted_mass r n w I]
    refine sum_congr rfl fun f _ => ?_
    rw [leaf_factor n i k f]
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq).eq_of_lt_of_lt (by omega) (by omega)

end CoreConstruction
