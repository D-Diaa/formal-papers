/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Block Upper-Triangular Determinants with Constant Diagonal Blocks

For a commutative ring `R`, dimensions `n, D : ℕ`, and a square matrix
`B : Matrix (Fin D) (Fin D) R`, every block upper-triangular matrix
`M : Matrix (Fin n × Fin D) (Fin n × Fin D) R` whose diagonal blocks all equal `B` satisfies
`M.det = B.det ^ n`, proved under standard Lean axioms.

## Main results

* `PaperLib.Matrix.det_block_upperTriangular_const_diag`: the determinant of an `n × n` block
  upper-triangular matrix of `D × D` blocks with constant diagonal block `B` equals `B.det ^ n`.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  doi:10.1017/cbo9781139020411.
-/

public section

namespace PaperLib.Matrix

/-- The determinant of a block upper-triangular matrix indexed by `Fin n × Fin D` over a
commutative ring `R`, whose diagonal blocks all equal `B : Matrix (Fin D) (Fin D) R`, equals
`B.det ^ n`. -/
theorem det_block_upperTriangular_const_diag {R : Type*} [CommRing R] {D : ℕ}
    (B : Matrix (Fin D) (Fin D) R) :
    ∀ (n : ℕ) (M : Matrix (Fin n × Fin D) (Fin n × Fin D) R),
      (∀ (i j : Fin n) (α β : Fin D), j < i → M (i, α) (j, β) = 0) →
      (∀ (i : Fin n) (α β : Fin D), M (i, α) (i, β) = B α β) →
      M.det = B.det ^ n := by
  intro n M hlower hdiag
  have hbt : M.BlockTriangular Prod.fst :=
    fun ⟨i, α⟩ ⟨j, β⟩ hij ↦ hlower i j α β hij
  rw [hbt.det]
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · have hB : B.det = 1 := Matrix.det_isEmpty
    have himg : Finset.image (Prod.fst : Fin n × Fin 0 → Fin n) Finset.univ = ∅ := by
      ext i
      simp
    rw [hB, one_pow, himg, Finset.prod_empty]
  · have himg :
        Finset.image (Prod.fst : Fin n × Fin D → Fin n) Finset.univ = Finset.univ := by
      ext i
      refine ⟨fun _ ↦ Finset.mem_univ i, fun _ ↦ ?_⟩
      exact Finset.mem_image.mpr ⟨(i, ⟨0, hD⟩), Finset.mem_univ _, rfl⟩
    rw [himg]
    have hblock (a : Fin n) : (M.toSquareBlock Prod.fst a).det = B.det := by
      let e : { x : Fin n × Fin D // x.fst = a } ≃ Fin D :=
        { toFun := fun x ↦ x.val.snd
          invFun := fun α ↦ ⟨(a, α), rfl⟩
          left_inv := fun ⟨⟨i, α⟩, hi⟩ ↦ by
            dsimp at hi
            subst hi
            rfl
          right_inv := fun _ ↦ rfl }
      rw [← Matrix.det_reindex_self e (M.toSquareBlock Prod.fst a)]
      congr 1
      ext α β
      exact hdiag a α β
    calc
      ∏ a ∈ (Finset.univ : Finset (Fin n)), (M.toSquareBlock Prod.fst a).det
          = ∏ _a ∈ (Finset.univ : Finset (Fin n)), B.det :=
        Finset.prod_congr rfl fun a _ ↦ hblock a
      _ = B.det ^ n := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private example :
    let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
      match i.val, j.val with
      | 0, 0 => 2
      | 0, 1 => 1
      | 1, 0 => 3
      | _, _ => 5
    let U : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 4 else 1
    let M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ := Matrix.of fun ⟨i, α⟩ ⟨j, β⟩ ↦
      if i = j then B α β else if i < j then U α β else 0
    U ≠ 0 ∧ M.det = B.det ^ 2 ∧ M.det = 49 := by
  intro B U M
  have hU : U ≠ 0 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [U] at h01
  have hM : M.det = B.det ^ 2 := by
    apply det_block_upperTriangular_const_diag B 2 M
    · intro i j α β hij
      have hne : i ≠ j := ne_of_gt hij
      have hnot : ¬i < j := not_lt_of_gt hij
      simp [M, hne, hnot]
    · intro i α β
      simp [M]
  have hB : B.det = 7 := by
    rw [Matrix.det_fin_two]
    decide
  refine ⟨hU, hM, ?_⟩
  rw [hM, hB]
  norm_num

end PaperLib.Matrix

end
