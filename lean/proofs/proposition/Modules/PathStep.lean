import Attach

namespace CoreConstruction
open SimpleGraph

variable {V E : Type} {G : SimpleGraph V} (I : EdgeIndex G E)
  [Fintype V] [DecidableEq V] [Fintype E] {q : ℕ}

def oneEnd (x : V) : Unit ↪ V := ⟨fun _ => x, fun _ _ _ => Subsingleton.elim _ _⟩

theorem pendant_step (x : V) (b : ℕ) (w : (V → Shade q) → ZMod (q+1)) :
    (∑ f : Option V → Shade q, (w (f ∘ some) * branch b (f none)) *
      mass (attachIndex I (oneEnd x)) f) =
    ∑ g : V → Shade q, mass I g * (w g * branch (b+1) (g x)) := by
  rw [sum_attach I (oneEnd x) (fun g z => w g * branch b z)]
  refine Finset.sum_congr rfl fun g _ => ?_
  apply congrArg (fun z => mass I g * z)
  rw [← extend_branch, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp [mul_assoc]
  rfl

def toNew (y : V) : Fin 2 ↪ Option V where
  toFun := ![none,some y]
  inj' := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp

theorem sum_path_three (x y : V) (a b : ℕ) (w : (V → Shade q) → ZMod (q+1)) :
    (∑ f : Option (Option V) → Shade q,
      ((w ((f ∘ some) ∘ some) * branch a ((f ∘ some) none)) * branch b (f none)) *
      mass (attachIndex (attachIndex I (oneEnd x)) (toNew y)) f) =
    ∑ g : V → Shade q, mass I g * (w g * kernel (three a b) (g x) (g y)) := by
  rw [sum_path_two (attachIndex I (oneEnd x)) (toNew y) b (fun h => w (h ∘ some) * branch a (h none))]
  have h0 : toNew y 0 = none := rfl
  have h1 : toNew y 1 = some y := rfl
  simp only [h0,h1]
  simp_rw [mul_comm (mass (attachIndex I (oneEnd x)) _)]
  refine (sum_attach I (oneEnd x) (fun g z => (w g * branch a z) * kernel (two b) z (g y))).trans ?_
  refine Finset.sum_congr rfl fun g _ => ?_
  apply congrArg (fun z => mass I g * z)
  rw [← three_kernel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have he : oneEnd x () = x := rfl
  simp [he]
  ring

end CoreConstruction
