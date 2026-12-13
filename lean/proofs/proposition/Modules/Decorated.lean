import RootSum

namespace CoreConstruction
open SimpleGraph

variable {V : Type} (G : SimpleGraph V) (r : V) (q : ℕ)

abbrev Painted := Σ K : AtRoot G r, Pinned K.val.coe ⟨r,K.property⟩ q

@[ext] structure Decorated where
  color : V → Option (Fin (q+1))
  root : color r = some 0
  edges : Set (Sym2 V)
  valid : ∀ x y, s(x,y) ∈ edges → G.Adj x y ∧ color x ≠ none ∧ color x = color y

noncomputable def paint (p : Painted G r q) : V → Option (Fin (q+1)) := by
  classical
  exact fun v => if h : v ∈ p.1.val.verts then some (p.2.val ⟨v,h⟩) else none

noncomputable def encode (p : Painted G r q) : Decorated G r q where
  color := paint G r q p
  root := by simp [paint, p.1.property, p.2.property.1]
  edges := p.1.val.edgeSet
  valid x y e := by
    have h : p.1.val.Adj x y := e
    have hx := p.1.val.edge_vert h
    have hy := p.1.val.edge_vert (p.1.val.symm.symm _ _ h)
    have hc := p.2.property.2 ⟨x,hx⟩ ⟨y,hy⟩ h
    exact ⟨p.1.val.adj_sub h, by simp [paint,hx], by simp [paint,hx,hy,hc]⟩

def base (d : Decorated G r q) : AtRoot G r :=
  ⟨{ verts := {x | d.color x ≠ none}
     Adj := fun x y => s(x,y) ∈ d.edges
     adj_sub := fun h => (d.valid _ _ h).1
     edge_vert := fun h => (d.valid _ _ h).2.1
     symm := ⟨fun x y h => by rwa [Sym2.eq_swap]⟩ },
    show d.color r ≠ none by simp [d.root]⟩

def decode (d : Decorated G r q) : Painted G r q :=
  ⟨base G r q d, fun v => (d.color v.val).getD 0,
    by simp [d.root], fun x y h => congrArg (fun t : Option (Fin (q+1)) => t.getD 0)
      (d.valid _ _ h).2.2⟩

theorem paint_mem (p : Painted G r q) (x : V) :
    paint G r q p x ≠ none ↔ x ∈ p.1.val.verts := by
  classical
  by_cases h : x ∈ p.1.val.verts <;> simp [paint,h]

theorem encode_injective : Function.Injective (encode G r q) := by
  classical
  rintro ⟨k,f⟩ ⟨j,g⟩ h
  have c : paint G r q ⟨k,f⟩ = paint G r q ⟨j,g⟩ := congrArg Decorated.color h
  have e : k.val.edgeSet = j.val.edgeSet := congrArg Decorated.edges h
  have kj : k = j := by
    apply Subtype.ext
    apply Subgraph.ext
    · ext x
      exact (paint_mem G r q ⟨k,f⟩ x).symm.trans
        (by rw [c]; exact paint_mem G r q ⟨j,g⟩ x)
    · funext x y
      apply propext
      change s(x,y) ∈ k.val.edgeSet ↔ s(x,y) ∈ j.val.edgeSet
      rw [e]
  subst j
  have fg : f = g := by
    apply Subtype.ext
    funext x
    simpa [paint,x.property] using congrFun c x.val
  rw [fg]

theorem encode_decode (d : Decorated G r q) : encode G r q (decode G r q d) = d := by
  classical
  have hc : (encode G r q (decode G r q d)).color = d.color := by
    funext x
    cases e : d.color x <;> simp [encode, paint, decode, base, e]
  have he : (encode G r q (decode G r q d)).edges = d.edges := by
    ext e
    induction e using Sym2.ind with
    | h x y => rfl
  exact Decorated.ext hc he

noncomputable def decorateEquiv : Painted G r q ≃ Decorated G r q :=
  ⟨encode G r q,decode G r q,
    fun p => encode_injective G r q (encode_decode G r q (encode G r q p)),encode_decode G r q⟩

theorem decorated_card [Finite V] : Nat.card (Decorated G r q) = partition G r q := by
  classical
  let _ := Fintype.ofFinite (AtRoot G r)
  have inst : ∀ K : AtRoot G r, Finite (Pinned K.val.coe ⟨r,K.property⟩ q) := by
    intro K
    unfold Pinned
    infer_instance
  rw [← Nat.card_congr (decorateEquiv G r q)]
  unfold Painted partition
  exact Nat.card_sigma

theorem decorated_mod [Finite V] :
    Nat.ModEq (q+1) (Nat.card (Decorated G r q)) (score G r) := by
  rw [decorated_card]
  exact partition_mod G r q

end CoreConstruction
