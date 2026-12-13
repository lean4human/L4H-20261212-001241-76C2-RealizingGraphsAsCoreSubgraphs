import RealizePath

namespace CoreConstruction
open SimpleGraph

/-- A two-terminal extension that can be added to any indexed graph. -/
def Buildable (p : Counts) : Prop :=
  ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : SimpleGraph V} (I : EdgeIndex G E) (x y : V), x ≠ y → Realizes I x y p

theorem build_two (a : ℕ) : Buildable (two (a+1)) := by
  intro V E fv dv fe G I x y h
  let e : Fin 2 ↪ V := ⟨![x,y],by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h,Ne.symm h]⟩
  exact realize_two I e a

theorem build_three (a b : ℕ) : Buildable (three (a+1) (b+1)) := by
  intro V E fv dv fe G I x y _
  exact realize_three I x y a b

theorem build_parallel {p t : Counts} (hp : Buildable p) (ht : Buildable t) :
    Buildable (parallel p t) := by
  intro V E fv dv fe G I x y h
  obtain ⟨U,C,fu,du,fc,K,L,i,hi,ri,_,si⟩ := ht I x y h
  obtain ⟨W,D,fw,dw,fd,H,J,j,hj,rj,link,sj⟩ :=
    hp L (i x) (i y) (fun he => h (i.injective he))
  refine ⟨W,D,fw,dw,fd,H,J,i.trans j,fun u v => (hj _ _).trans (hi u v),?_,link,?_⟩
  · let m : K →g H := ⟨j,fun {u v} huv => (hj u v).mpr huv⟩
    intro z
    obtain ⟨u,hu⟩ := rj z
    obtain ⟨v,hv⟩ := ri u
    exact ⟨v,hu.trans (hv.map m)⟩
  · intro q w
    refine (sj q (fun f => w (f ∘ i))).trans ?_
    refine (si q (fun f => w f * kernel p (f x) (f y))).trans ?_
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [parallel_kernel,← mul_assoc]

theorem build_terminals {p : Counts} (hp : Buildable p) (a b : ℕ) :
    Buildable (parallel p (decorate (a+1) (b+1) [])) := by
  intro V E fv dv fe G I x y h
  obtain ⟨T,B,ft,dt,fb,F,M,k,hk,rk,link,sk⟩ := hp I x y h
  obtain ⟨U,C,fu,du,fc,K,L,i,_,hi,ri,si⟩ := pendant a M (k x)
  obtain ⟨W,D,fw,dw,fd,H,J,j,_,hj,rj,sj⟩ := pendant b L (i (k y))
  let f : F →g K := ⟨i,fun {u v} huv => (hi u v).mpr huv⟩
  let g : K →g H := ⟨j,fun {u v} huv => (hj u v).mpr huv⟩
  refine ⟨W,D,fw,dw,fd,H,J,(k.trans i).trans j,
    fun u v => (hj _ _).trans ((hi _ _).trans (hk u v)),?_,(link.map f).map g,?_⟩
  · intro z
    obtain ⟨u,hu⟩ := rj z
    obtain ⟨v,hv⟩ := ri u
    obtain ⟨t,ht⟩ := rk v
    exact ⟨t,hu.trans ((hv.trans (ht.map f)).map g)⟩
  · intro q w
    refine (sj q (fun s => w ((s ∘ i) ∘ k))).trans ?_
    refine (si q (fun s => w (s ∘ k) * branch (b+1) (s (k y)))).trans ?_
    refine (sk q (fun s => (w s * branch (b+1) (s y)) * branch (a+1) (s x))).trans ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [parallel_kernel,← bundle_kernel (a+1) (b+1) []]
    simp only [List.map_nil,List.prod_nil,one_mul]
    ring

theorem build_nonedge : Buildable uniform := by
  let p := parallel (two 13) (parallel (three 2 1) (parallel (three 3 2)
    (parallel (three 3 2) (parallel (two 2) (two 2)))))
  have hp : Buildable p :=
    build_parallel (build_two 12) (build_parallel (build_three 1 0)
      (build_parallel (build_three 2 1) (build_parallel (build_three 2 1)
        (build_parallel (build_two 1) (build_two 1)))))
  have eq : parallel p (decorate 6237 9625 []) = uniform := by unfold p; decide
  rw [← eq]
  intro V E fv dv fe G I x y h
  exact build_terminals hp 6236 9624 I x y h

/-- The original edge already contributes the factor arc. -/
theorem build_edge : Buildable (decorate 5250 12375 edgePaths.tail) := by
  let p := parallel (three 1 1) (parallel (three 1 1)
    (parallel (three 9 2) (parallel (three 4 1) (three 8 3))))
  have hp : Buildable p :=
    build_parallel (build_three 0 0) (build_parallel (build_three 0 0)
      (build_parallel (build_three 8 1) (build_parallel (build_three 3 0) (build_three 7 2))))
  have eq : parallel p (decorate 5250 12375 []) = decorate 5250 12375 edgePaths.tail := by
    unfold p
    decide
  rw [← eq]
  intro V E fv dv fe G I x y h
  exact build_terminals hp 5249 12374 I x y h

theorem edge_balance {q : ℕ} (x y : Shade q) :
    kernel arc x y * kernel (decorate 5250 12375 edgePaths.tail) x y = kernel uniform x y := by
  rw [← parallel_kernel,← edge_counts]
  rfl

end CoreConstruction
