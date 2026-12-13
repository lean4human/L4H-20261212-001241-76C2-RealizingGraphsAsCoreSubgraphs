import EdgeProduct

namespace CoreConstruction
open SimpleGraph

variable {V E T : Type} {G : SimpleGraph V} (I : EdgeIndex G E) (a : T ↪ V)

def attach (H : SimpleGraph V) (b : T ↪ V) : SimpleGraph (Option V) where
  Adj
    | some x, some y => H.Adj x y
    | some x, none => ∃ i, b i = x
    | none, some y => ∃ i, b i = y
    | none, none => False
  symm := by
    constructor
    intro x y h
    cases x <;> cases y
    · exact h
    · exact h
    · exact h
    · exact SimpleGraph.Adj.symm h
  loopless := by
    constructor
    intro x
    cases x with
    | none => exact id
    | some x => exact H.loopless.irrefl x

def attachIndex : EdgeIndex (attach G a) (E ⊕ T) where
  src := Sum.elim (some ∘ I.src) (some ∘ a)
  dst := Sum.elim (some ∘ I.dst) (fun _ => none)
  inj := by
    intro i j h
    cases i <;> cases j <;> simp at h
    · exact congrArg Sum.inl (I.inj (Sym2.eq_iff.mpr h))
    · exact congrArg Sum.inr h
  covers := by
    intro x y
    cases x <;> cases y <;>
      simp [attach, Sum.exists, I.covers]

theorem attach_mass [Fintype E] [Fintype T] {q : ℕ} (f : Option V → Shade q) :
    mass (attachIndex I a) f = mass I (f ∘ some) *
      ∏ t, kernel arc (f (some (a t))) (f none) := by
  unfold mass
  rw [Fintype.prod_sum_type]
  rfl

def splitShade (V : Type) (q : ℕ) :
    (Option V → Shade q) ≃ (V → Shade q) × Shade q where
  toFun f := (f ∘ some,f none)
  invFun p := fun x => Option.elim x p.2 p.1
  left_inv f := by funext x; cases x <;> rfl
  right_inv p := rfl

theorem sum_attach [Fintype V] [DecidableEq V] [Fintype E] [Fintype T] {q : ℕ}
    (w : (V → Shade q) → Shade q → ZMod (q+1)) :
    (∑ f : Option V → Shade q, w (f ∘ some) (f none) * mass (attachIndex I a) f) =
    ∑ g : V → Shade q, mass I g * ∑ z : Shade q, w g z *
      ∏ t, kernel arc (g (a t)) z := by
  rw [← Equiv.sum_comp (splitShade V q).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [attach_mass]
  exact mul_left_comm _ _ _

theorem arc_swap {q : ℕ} (x y : Shade q) :
    kernel arc x y = kernel arc y x := by
  cases x <;> cases y <;> simp [kernel,arc,eq_comm]

theorem sum_path_two [Fintype V] [DecidableEq V] [Fintype E] {q : ℕ}
    (ends : Fin 2 ↪ V) (b : ℕ) (w : (V → Shade q) → ZMod (q+1)) :
    (∑ f : Option V → Shade q, (w (f ∘ some) * branch b (f none)) *
      mass (attachIndex I ends) f) =
    ∑ g : V → Shade q, mass I g * (w g * kernel (two b) (g (ends 0)) (g (ends 1))) := by
  rw [sum_attach I ends (fun g z => w g * branch b z)]
  refine Finset.sum_congr rfl fun g _ => ?_
  apply congrArg (fun x => mass I g * x)
  rw [← two_kernel,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Fin.prod_univ_two,arc_swap (g (ends 1)) z,mul_assoc]

end CoreConstruction
