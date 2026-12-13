import Transfer

namespace CoreConstruction
open SimpleGraph Finset

variable {V E : Type} {q : ℕ}

/-- Each edge is listed once, with an arbitrary orientation. -/
structure EdgeIndex (G : SimpleGraph V) (E : Type) where
  src : E → V
  dst : E → V
  inj : Function.Injective (fun i => s(src i,dst i))
  covers : ∀ x y, G.Adj x y ↔ ∃ i, s(src i,dst i) = s(x,y)

variable {G : SimpleGraph V} (I : EdgeIndex G E)

theorem eligible_pair (f : V → Shade q) (x y : V) :
    s(x,y) ∈ eligible G q f ↔ G.Adj x y ∧ f x ≠ none ∧ f x = f y := by
  refine ⟨fun h => h x y rfl, ?_⟩
  rintro ⟨h,hx,e⟩ a b hab
  rcases Sym2.eq_iff.mp hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨h,hx,e⟩
  · exact ⟨h.symm, e ▸ hx, e.symm⟩

def matching (f : V → Shade q) (i : E) : Prop :=
  f (I.src i) ≠ none ∧ f (I.src i) = f (I.dst i)

def indexedEdge (f : V → Shade q) (i : {i // matching I f i}) :
    ↥(eligible G q f) :=
  ⟨s(I.src i.val,I.dst i.val), (eligible_pair _ _ _).mpr
    ⟨(I.covers _ _).mpr ⟨i.val,rfl⟩,i.property⟩⟩

theorem indexed_bijective (f : V → Shade q) :
    Function.Bijective (indexedEdge I f) := by
  constructor
  · intro a b h
    exact Subtype.ext (I.inj (congrArg Subtype.val h))
  · rintro ⟨e,h⟩
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨i,hi⟩ := (I.covers x y).mp ((eligible_pair f x y).mp h).1
      have hm := (eligible_pair f (I.src i) (I.dst i) (G := G)).mp (hi.symm ▸ h)
      exact ⟨⟨i,hm.2⟩, Subtype.ext hi⟩

theorem edge_product [Fintype E] (f : V → Shade q) :
    (2 : ZMod (q+1)) ^ Nat.card (eligible G q f) =
      ∏ i, kernel arc (f (I.src i)) (f (I.dst i)) := by
  classical
  rw [← Nat.card_congr (Equiv.ofBijective _ (indexed_bijective I f)),
    Nat.card_eq_fintype_card,Fintype.card_subtype,← prod_const, prod_filter]
  refine prod_congr rfl fun i _ => ?_
  unfold matching
  cases f (I.src i) <;> cases f (I.dst i) <;> simp [kernel,arc]

def mass [Fintype E] (f : V → Shade q) : ZMod (q+1) :=
  ∏ i, kernel arc (f (I.src i)) (f (I.dst i))

def pin (c : Shade q) : ZMod (q+1) := if c = some 0 then 1 else 0

theorem score_sum [Fintype V] [DecidableEq V] [Fintype E] (r : V) (n : ℕ) :
    (score G r : ZMod (n+1)) = ∑ f : V → Shade n, pin (f r) * mass I f := by
  classical
  have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (decorated_mod G r n)
  rw [← he, color_sum, Nat.cast_sum]
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  have hm : ∀ f : V → Shade n, (2 : ZMod (n+1)) ^ Nat.card (eligible G n f) = mass I f :=
    edge_product I
  simp_rw [hm]
  unfold Assign
  rw [← Fintype.sum_subtype_add_sum_subtype (fun f : V → Shade n => f r = some 0)
    (fun f => pin (f r) * mass I f)]
  have yes : ∀ f : {f : V → Shade n // f r = some 0}, pin (f.val r) = 1 :=
    fun f => by simp [pin,f.property]
  have no : ∀ f : {f : V → Shade n // ¬ f r = some 0}, pin (f.val r) = 0 :=
    fun f => by simp [pin,f.property]
  simp only [yes,no,one_mul,zero_mul,Finset.sum_const_zero,add_zero]

theorem score_eq_of_mass [Fintype V] [DecidableEq V] [Fintype E] (u v : V)
    (h : ∀ n : ℕ, (∑ f : V → Shade n, pin (f u) * mass I f) =
      ∑ f : V → Shade n, pin (f v) * mass I f) : score G u = score G v := by
  let n := score G u + score G v
  have eq := h n
  rw [← score_sum, ← score_sum] at eq
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq).eq_of_lt_of_lt (by omega) (by omega)

end CoreConstruction
