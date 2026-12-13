import Mathlib

namespace CoreConstruction
open Finset

/-- A connected subgraph using k original vertices has b^k possible leaf
extensions, where b is the number of leaf subsets at one original vertex. -/
theorem strict_gap {α : Type} (A B : Finset α) (k : α → ℕ) (n b : ℕ)
    (hn : 0 < n) (hb : B.card < b)
    (hfull : ∀ i ∈ B, n ≤ k i → i ∈ A)
    (hw : ∃ i ∈ A, i ∉ B ∧ k i = n) :
    ∑ i ∈ B, b^(k i) < ∑ i ∈ A, b^(k i) := by
  classical
  obtain ⟨w,wa,wb,kw⟩ := hw
  have pos : 0 < b := by omega
  have low : ∑ i ∈ B \ A, b^(k i) < b^n := by
    calc
      _ ≤ ∑ _i ∈ B \ A, b^(n-1) := by
        apply sum_le_sum
        intro i hi
        obtain ⟨ib,ia⟩ := mem_sdiff.mp hi
        have lt := lt_of_not_ge (fun h => ia (hfull i ib h))
        exact Nat.pow_le_pow_right pos (by omega)
      _ < b * b^(n-1) := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt (card_le_card sdiff_subset) hb)
          (pow_pos pos _)
      _ = _ := by rw [← pow_succ',Nat.sub_add_cancel hn]
  have high : b^n ≤ ∑ i ∈ A \ B, b^(k i) := by
    rw [← kw]
    exact single_le_sum (f := fun i => b^(k i)) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨wa,wb⟩)
  have split (X Y : Finset α) :
      (∑ i ∈ X \ Y, b^(k i)) + (∑ i ∈ X ∩ Y, b^(k i)) = ∑ i ∈ X, b^(k i) := by
    rw [← sum_union (by simp [disjoint_left]; tauto : Disjoint (X \ Y) (X ∩ Y)),
      sdiff_union_inter]
  have l := split B A
  have r := split A B
  rw [inter_comm A B] at r
  omega

end CoreConstruction
