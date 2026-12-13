import Pendant

namespace CoreConstruction
open SimpleGraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  {G : SimpleGraph V} (I : EdgeIndex G E)

/-- A graph extension whose interior can be summed out for every boundary weight. -/
def Realizes (x y : V) (p : Counts) : Prop :=
  ∃ (W D : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype D)
    (H : SimpleGraph W) (J : EdgeIndex H D) (i : V ↪ W),
    (∀ v u, H.Adj (i v) (i u) ↔ G.Adj v u) ∧
    (∀ z, ∃ v, H.Reachable z (i v)) ∧
    H.Reachable (i x) (i y) ∧
    ∀ (q : ℕ) (w : (V → Shade q) → ZMod (q+1)),
      (∑ f : W → Shade q, w (f ∘ i) * mass J f) =
        ∑ g : V → Shade q, (w g * kernel p (g x) (g y)) * mass I g

theorem realize_two (ends : Fin 2 ↪ V) (a : ℕ) :
    Realizes I (ends 0) (ends 1) (two (a+1)) := by
  obtain ⟨W,D,fw,dw,fd,H,J,i,_,hadj,hreach,hsum⟩ :=
    pendant a (attachIndex I ends) none
  let e : V ↪ W := ⟨fun v => i (some v),fun _ _ h => Option.some.inj (i.injective h)⟩
  have link (k : Fin 2) : H.Adj (i none) (e (ends k)) :=
    (hadj none (some (ends k))).mpr ⟨k,rfl⟩
  refine ⟨W,D,fw,dw,fd,H,J,e,fun u v => hadj (some u) (some v),?_,
    (link 0).symm.reachable.trans (link 1).reachable,?_⟩
  · intro z
    obtain ⟨v,hv⟩ := hreach z
    cases v with
    | some u => exact ⟨u,hv⟩
    | none => exact ⟨ends 0,hv.trans (link 0).reachable⟩
  · intro q w
    refine (hsum q (fun f => w (f ∘ some))).trans ?_
    rw [sum_path_two I ends (a+1) w]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem realize_three (x y : V) (a b : ℕ) :
    Realizes I x y (three (a+1) (b+1)) := by
  obtain ⟨U,C,fu,du,fc,K,L,i,_,hi,ri,si⟩ :=
    pendant a (attachIndex (attachIndex I (oneEnd x)) (toNew y)) (some none)
  obtain ⟨W,D,fw,dw,fd,H,J,j,_,hj,rj,sj⟩ :=
    pendant b L (i none)
  let e := i.trans j
  let k : V ↪ W := ⟨fun v => e (some (some v)),fun _ _ h =>
    Option.some.inj (Option.some.inj (e.injective h))⟩
  have adj (v u) : H.Adj (e v) (e u) ↔
      (attach (attach G (oneEnd x)) (toNew y)).Adj v u :=
    (hj _ _).trans (hi v u)
  have lx : H.Adj (e (some none)) (k x) :=
    (adj (some none) (some (some x))).mpr ⟨(),rfl⟩
  have ly : H.Adj (e none) (k y) :=
    (adj none (some (some y))).mpr ⟨1,rfl⟩
  have mid : H.Adj (e none) (e (some none)) :=
    (adj none (some none)).mpr ⟨0,rfl⟩
  refine ⟨W,D,fw,dw,fd,H,J,k,fun u v => adj (some (some u)) (some (some v)),?_,
    lx.symm.reachable.trans (mid.symm.reachable.trans ly.reachable),?_⟩
  · let m : K →g H := ⟨j,fun {u v} huv => (hj u v).mpr huv⟩
    intro z
    obtain ⟨u,hu⟩ := rj z
    obtain ⟨v,hv⟩ := ri u
    have hz : H.Reachable z (e v) := hu.trans (hv.map m)
    cases v with
    | none => exact ⟨y,hz.trans ly.reachable⟩
    | some v =>
      cases v with
      | none => exact ⟨x,hz.trans lx.reachable⟩
      | some v => exact ⟨v,hz⟩
  · intro q w
    refine (sj q (fun f => w (fun v => f (i (some (some v)))))).trans ?_
    refine (si q (fun f => w ((f ∘ some) ∘ some) * branch (b+1) (f none))).trans ?_
    simp_rw [mul_right_comm (w _) (branch (b+1) _) (branch (a+1) _)]
    refine (sum_path_three I x y (a+1) (b+1) w).trans ?_
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end CoreConstruction
