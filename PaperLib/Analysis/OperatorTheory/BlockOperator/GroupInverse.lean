module

public import PaperLib.Analysis.OperatorTheory.BlockOperator.Basic
public import PaperLib.RingTheory.GeneralizedInverse.AdditiveDrazin.Cline

/-!
# Cline's Formula and Group Inverses for Block Continuous Linear Operators

Heterogeneous Cline's formula, spectral-idempotent group-inverse refinements, and `2 × 2` block
group-inverse formulas for continuous linear operators `fromBlocks A B C D : X × Y →L[𝕜] X × Y`.

## Main results

* `PaperLib.ContinuousLinearMap.IsDrazinInverseOf.cline`,
  `PaperLib.ContinuousLinearMap.isDrazinInvertible_comp_comm`,
  `PaperLib.ContinuousLinearMap.drazinInverse_comp_swap`,
  `PaperLib.ContinuousLinearMap.comp_drazinInverse_comp_swap`,
  `PaperLib.ContinuousLinearMap.drazinInverse_comp_swap_comp`: heterogeneous Cline's formula and
  intertwining laws for `B : Y →L[𝕜] X` and `C : X →L[𝕜] Y`.
* Within `PaperLib.ContinuousLinearMap`:
  `comp_drazinSpectralIdempotent_comp_swap`, `drazinSpectralIdempotent_comp_swap_comp`,
  `IsDrazinInvertible.isGroupInvertible_comp_of_comp_drazinSpectralIdempotent_eq_zero`,
  `IsDrazinInvertible.isGroupInvertible_comp_of_drazinSpectralIdempotent_comp_eq_zero`,
  `IsGroupInvertible.cline_comp_of_comp_drazinSpectralIdempotent_eq_zero`,
  `IsGroupInvertible.cline_comp_of_drazinSpectralIdempotent_comp_eq_zero`:
  spectral-idempotent intertwining and index-`1` Cline group-inverse refinements.
* `PaperLib.ContinuousLinearMap.isDrazinInverseOf_fromBlocks_diag`,
  `PaperLib.ContinuousLinearMap.isDrazinInvertible_fromBlocks_diag_iff`,
  `PaperLib.ContinuousLinearMap.isGroupInvertible_fromBlocks_diag_iff`,
  `PaperLib.ContinuousLinearMap.drazinInverse_fromBlocks_diag`: block-diagonal Drazin and group
  inverses.
* `PaperLib.ContinuousLinearMap.isDrazinInverseOf_one_fromBlocks_lower`,
  `PaperLib.ContinuousLinearMap.isGroupInvertible_fromBlocks_lower`,
  `PaperLib.ContinuousLinearMap.drazinInverse_fromBlocks_lower`: lower-triangular `2 × 2` block
  group inverse under `(drazinSpectralIdempotent D).comp C = 0`.
* `PaperLib.ContinuousLinearMap.isDrazinInvertible_fromBlocks_antiDiag_iff`,
  `PaperLib.ContinuousLinearMap.drazinInverse_fromBlocks_antiDiag`,
  `PaperLib.ContinuousLinearMap.isDrazinInverseOf_one_fromBlocks_antiDiag`,
  `PaperLib.ContinuousLinearMap.isGroupInvertible_fromBlocks_antiDiag`,
  `PaperLib.ContinuousLinearMap.isGroupInvertible_fromBlocks_antiDiag_iff`: anti-diagonal `2 × 2`
  block Drazin and group inverses.
* `PaperLib.ContinuousLinearMap.isGroupInvertible_fromBlocks_of_comp_eq_zero`,
  `PaperLib.ContinuousLinearMap.drazinInverse_fromBlocks_of_comp_eq_zero`,
  `PaperLib.ContinuousLinearMap.isGroupInvertible_fromBlocks_of_upper_zero_smul_of_comp_idem`,
  `PaperLib.ContinuousLinearMap.drazinInverse_fromBlocks_of_upper_zero_smul_of_comp_idem`,
  `PaperLib.ContinuousLinearMap.isGroupInvertible_fromBlocks_of_lower_zero_smul_of_comp_idem`,
  `PaperLib.ContinuousLinearMap.drazinInverse_fromBlocks_of_lower_zero_smul_of_comp_idem`,
  `PaperLib.ContinuousLinearMap.isGroupInvertible_fromBlocks_of_lower_zero_smul_of_idem_comp`,
  `PaperLib.ContinuousLinearMap.drazinInverse_fromBlocks_of_lower_zero_smul_of_idem_comp`,
  `PaperLib.ContinuousLinearMap.isGroupInvertible_fromBlocks_of_upper_zero_smul_of_idem_comp`,
  `PaperLib.ContinuousLinearMap.drazinInverse_fromBlocks_of_upper_zero_smul_of_idem_comp`:
  orthogonal and dual `2 × 2` block-operator group-inverse theorems.
* `PaperLib.ContinuousLinearMap.exists_cline_index_jump_complexProd`,
  `PaperLib.ContinuousLinearMap.exists_fromBlocks_lower_complexProd`,
  `PaperLib.ContinuousLinearMap.exists_fromBlocks_antiDiag_complexProd`,
  `PaperLib.ContinuousLinearMap.exists_fromBlocks_dual_nonzero_complexProd`: concrete non-degenerate
  heterogeneous Banach-space witnesses on `ℂ × (ℂ × ℂ)` and `(ℂ × ℂ) × (ℂ × (ℂ × ℂ))`.

## References

* M. P. Drazin, *Pseudo-Inverses in Associative Rings and Semigroups*,
  The American Mathematical Monthly (1958), DOI: 10.1080/00029890.1958.11991949.
* R. E. Hartwig and J. M. Shoaf, *Group inverses and Drazin inverses of bidiagonal and triangular
  Toeplitz matrices*, Journal of the Australian Mathematical Society (1977),
  DOI: 10.1017/s1446788700020036.
* D. S. Cvetković-Ilić, *Explicit representations of the Drazin inverse of block matrix and
  modified matrix*, Linear and Multilinear Algebra (2008), DOI: 10.1080/03081080701772830.
* D. Mosić, *On Jacobson's lemma and Cline's formula for Drazin inverses*,
  Revista de la Unión Matemática Argentina (2020), DOI: 10.33044/revuma.v61n2a05.
* S. L. Campbell and C. D. Meyer, *Generalized Inverses of Linear Transformations*,
  Society for Industrial and Applied Mathematics, 2009, DOI: 10.1137/1.9780898719048.
* A. Ben-Israel and T. N. E. Greville, *Generalized Inverses: Theory and Applications*,
  Springer, 2003, DOI: 10.1007/b97366.
* C. Tretter, *Spectral Theory of Block Operator Matrices and Applications*,
  Imperial College Press, 2008, DOI: 10.1142/p493.
-/

public section

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

/-! ### 1. Heterogeneous Cline's formula for continuous linear maps -/

section ClineSemiring

variable {𝕜 X Y : Type*} [Semiring 𝕜]
  [TopologicalSpace X] [AddCommMonoid X] [Module 𝕜 X]
  [TopologicalSpace Y] [AddCommMonoid Y] [Module 𝕜 Y]

private lemma comp_pow_succ_comp (B : Y →L[𝕜] X) (C : X →L[𝕜] Y) (k : ℕ) :
    (C.comp B) ^ (k + 1) = C.comp (((B.comp C) ^ k).comp B) := by
  induction k with
  | zero =>
    rw [zero_add, pow_one, pow_zero, one_def, id_comp]
  | succ k ih =>
    rw [pow_succ (C.comp B) (k + 1), ih, mul_def]
    change C.comp ((((B.comp C) ^ k) * (B.comp C)).comp B) = _
    rw [← pow_succ (B.comp C) k]

private lemma comp_pow_comp_eq_pow_comp (B : Y →L[𝕜] X) (C : X →L[𝕜] Y) (k : ℕ) :
    ((C.comp B) ^ k).comp C = C.comp ((B.comp C) ^ k) := by
  induction k with
  | zero => simp [one_def]
  | succ k ih =>
    calc ((C.comp B) ^ (k + 1)).comp C
        = (((C.comp B) ^ k).comp C).comp (B.comp C) := by rw [pow_succ]; rfl
      _ = C.comp ((B.comp C) ^ (k + 1)) := by rw [ih, pow_succ]; rfl

/-- **Heterogeneous Cline's formula for continuous linear maps**: if `U : X →L[𝕜] X` is an
index-`k` Drazin inverse of `B.comp C`, then `C.comp ((U ^ 2).comp B)` is an index-`(k + 1)`
Drazin inverse of `C.comp B`. -/
theorem IsDrazinInverseOf.cline {B : Y →L[𝕜] X} {C : X →L[𝕜] Y} {U : X →L[𝕜] X} {k : ℕ}
    (h : _root_.IsDrazinInverseOf (B.comp C) U k) :
    _root_.IsDrazinInverseOf (C.comp B) (C.comp ((U ^ 2).comp B)) (k + 1) := by
  have hBCU2 : (B.comp C) * U ^ 2 = U := by
    rw [sq, ← mul_assoc, h.1.eq, mul_assoc, ← mul_assoc U, h.2.1]
  have hU2BC : U ^ 2 * (B.comp C) = U := by
    rw [sq, mul_assoc, ← h.1.eq, ← mul_assoc, h.2.1]
  have hleft : (C.comp B) * (C.comp ((U ^ 2).comp B)) = C.comp (U.comp B) := by
    change C.comp (((B.comp C) * U ^ 2).comp B) = _
    rw [hBCU2]
  have hright : (C.comp ((U ^ 2).comp B)) * (C.comp B) = C.comp (U.comp B) := by
    change C.comp ((U ^ 2 * (B.comp C)).comp B) = _
    rw [hU2BC]
  refine isDrazinInverseOf_iff.mpr ⟨hleft.trans hright.symm, ?_, ?_⟩
  · calc (C.comp ((U ^ 2).comp B)) * (C.comp B) * (C.comp ((U ^ 2).comp B))
        = (C.comp (U.comp B)).comp (C.comp ((U ^ 2).comp B)) := by rw [hright, mul_def]
      _ = C.comp ((U * (B.comp C) * U * U).comp B) := by
          rw [sq, mul_def, mul_def, mul_def]; rfl
      _ = C.comp ((U ^ 2).comp B) := by rw [h.2.1, sq, mul_def]
  · calc (C.comp B) ^ (k + 1) * (C.comp ((U ^ 2).comp B)) * (C.comp B)
        = (C.comp (((B.comp C) ^ k).comp B)).comp (C.comp (U.comp B)) := by
          rw [mul_assoc, hright, comp_pow_succ_comp, mul_def]
      _ = C.comp ((((B.comp C) ^ k) * ((B.comp C) * U)).comp B) := by
          rw [mul_def, mul_def]; rfl
      _ = C.comp ((((B.comp C) ^ k) * U * (B.comp C)).comp B) := by
          rw [h.1.eq, ← mul_assoc ((B.comp C) ^ k)]
      _ = (C.comp B) ^ (k + 1) := by rw [h.2.2, comp_pow_succ_comp]

/-- For continuous linear maps `B : Y →L[𝕜] X` and `C : X →L[𝕜] Y`, `B.comp C` is Drazin
invertible if and only if `C.comp B` is Drazin invertible. -/
theorem isDrazinInvertible_comp_comm {B : Y →L[𝕜] X} {C : X →L[𝕜] Y} :
    _root_.IsDrazinInvertible (B.comp C) ↔ _root_.IsDrazinInvertible (C.comp B) :=
  ⟨fun ⟨U, k, h⟩ ↦ ⟨C.comp ((U ^ 2).comp B), k + 1, IsDrazinInverseOf.cline h⟩,
    fun ⟨V, k, h⟩ ↦ ⟨B.comp ((V ^ 2).comp C), k + 1, IsDrazinInverseOf.cline h⟩⟩

/-- **Cline's formula for `drazinInverse` of continuous linear maps**:
`drazinInverse (C.comp B) = C.comp ((drazinInverse (B.comp C) ^ 2).comp B)` unconditionally. -/
theorem drazinInverse_comp_swap (B : Y →L[𝕜] X) (C : X →L[𝕜] Y) :
    drazinInverse (C.comp B) = C.comp ((drazinInverse (B.comp C) ^ 2).comp B) := by
  by_cases hBC : _root_.IsDrazinInvertible (B.comp C)
  · exact (IsDrazinInverseOf.cline hBC.isDrazinInverseOf_drazinInverse).eq_drazinInverse.symm
  · have hCB : ¬ _root_.IsDrazinInvertible (C.comp B) := mt isDrazinInvertible_comp_comm.mpr hBC
    rw [drazinInverse_eq_zero_of_not_isDrazinInvertible hBC,
      drazinInverse_eq_zero_of_not_isDrazinInvertible hCB, zero_pow (by decide), zero_comp,
      comp_zero]

/-- Unconditional intertwining
`B.comp (drazinInverse (C.comp B)) = (drazinInverse (B.comp C)).comp B`. -/
theorem comp_drazinInverse_comp_swap (B : Y →L[𝕜] X) (C : X →L[𝕜] Y) :
    B.comp (drazinInverse (C.comp B)) = (drazinInverse (B.comp C)).comp B := by
  rw [drazinInverse_comp_swap, sq]
  change ((B.comp C) * (drazinInverse (B.comp C) * drazinInverse (B.comp C))).comp B = _
  rw [← mul_assoc, (commute_drazinInverse (B.comp C)).eq, drazinInverse_mul_self]

/-- Unconditional intertwining
`(drazinInverse (C.comp B)).comp C = C.comp (drazinInverse (B.comp C))`. -/
theorem drazinInverse_comp_swap_comp (B : Y →L[𝕜] X) (C : X →L[𝕜] Y) :
    (drazinInverse (C.comp B)).comp C = C.comp (drazinInverse (B.comp C)) := by
  rw [drazinInverse_comp_swap, sq]
  change C.comp ((drazinInverse (B.comp C) * drazinInverse (B.comp C) * (B.comp C)).comp
    (1 : X →L[𝕜] X)) = _
  rw [mul_assoc, (commute_drazinInverse (B.comp C)).symm.eq, ← mul_assoc,
    drazinInverse_mul_self, one_def, comp_id]

end ClineSemiring

/-! ### 2. Spectral-idempotent intertwining and group-inverse refinements -/

section ClineRing

variable {𝕜 X Y : Type*} [Ring 𝕜]
  [TopologicalSpace X] [AddCommGroup X] [Module 𝕜 X] [IsTopologicalAddGroup X]
  [TopologicalSpace Y] [AddCommGroup Y] [Module 𝕜 Y] [IsTopologicalAddGroup Y]

/-- Unconditional spectral-idempotent intertwining
`B.comp (drazinSpectralIdempotent (C.comp B)) = (drazinSpectralIdempotent (B.comp C)).comp B`. -/
theorem comp_drazinSpectralIdempotent_comp_swap (B : Y →L[𝕜] X) (C : X →L[𝕜] Y) :
    B.comp (drazinSpectralIdempotent (C.comp B)) =
      (drazinSpectralIdempotent (B.comp C)).comp B := by
  simp only [drazinSpectralIdempotent_def, comp_sub, sub_comp, one_def, comp_id, id_comp]
  congr 1
  change (B.comp C).comp (B.comp (drazinInverse (C.comp B))) =
    (B.comp C).comp ((drazinInverse (B.comp C)).comp B)
  rw [comp_drazinInverse_comp_swap]

/-- Unconditional spectral-idempotent intertwining
`(drazinSpectralIdempotent (C.comp B)).comp C = C.comp (drazinSpectralIdempotent (B.comp C))`. -/
theorem drazinSpectralIdempotent_comp_swap_comp (B : Y →L[𝕜] X) (C : X →L[𝕜] Y) :
    (drazinSpectralIdempotent (C.comp B)).comp C =
      C.comp (drazinSpectralIdempotent (B.comp C)) := by
  simp only [drazinSpectralIdempotent_def, sub_comp, comp_sub, one_def, id_comp, comp_id]
  congr 1
  rw [(commute_drazinInverse (C.comp B)).eq, mul_def, mul_def, comp_assoc]
  change ((drazinInverse (C.comp B)).comp C).comp (B.comp C) =
    C.comp ((B.comp C).comp (drazinInverse (B.comp C)))
  rw [drazinInverse_comp_swap_comp, comp_assoc, ← mul_def,
    (commute_drazinInverse (B.comp C)).symm.eq, mul_def]

private lemma isDrazinInverseOf_one_comp_of_comp_drazinSpectralIdempotent_eq_zero
    {B : Y →L[𝕜] X} {C : X →L[𝕜] Y}
    (hBC : _root_.IsDrazinInvertible (B.comp C))
    (hC : C.comp (drazinSpectralIdempotent (B.comp C)) = 0) :
    _root_.IsDrazinInverseOf (B.comp C) (drazinInverse (B.comp C)) 1 ∧
      _root_.IsDrazinInverseOf (C.comp B) (C.comp ((drazinInverse (B.comp C) ^ 2).comp B)) 1 := by
  have hd := hBC.isDrazinInverseOf_drazinInverse
  have hcl := IsDrazinInverseOf.cline hd
  have hU2BC : drazinInverse (B.comp C) ^ 2 * (B.comp C) = drazinInverse (B.comp C) := by
    rw [sq, mul_assoc, hd.1.symm.eq, ← mul_assoc, hd.2.1]
  rw [drazinSpectralIdempotent_def, comp_sub, one_def, comp_id, sub_eq_zero] at hC
  have hBC1 : _root_.IsDrazinInverseOf (B.comp C) (drazinInverse (B.comp C)) 1 := by
    refine isDrazinInverseOf_iff.mpr ⟨hd.1, hd.2.1, ?_⟩
    rw [pow_one, mul_assoc, hd.1.symm.eq]
    change B.comp (C.comp ((B.comp C) * drazinInverse (B.comp C))) = B.comp C
    rw [← hC]
  refine ⟨hBC1, isDrazinInverseOf_iff.mpr ⟨hcl.1, hcl.2.1, ?_⟩⟩
  rw [pow_one]
  change C.comp (B.comp ((C.comp (drazinInverse (B.comp C) ^ 2 * (B.comp C))).comp B)) = C.comp B
  rw [hU2BC]
  change (C.comp ((B.comp C) * drazinInverse (B.comp C))).comp B = C.comp B
  rw [← hC]

private lemma isDrazinInverseOf_one_comp_of_drazinSpectralIdempotent_comp_eq_zero
    {B : Y →L[𝕜] X} {C : X →L[𝕜] Y}
    (hBC : _root_.IsDrazinInvertible (B.comp C))
    (hB : (drazinSpectralIdempotent (B.comp C)).comp B = 0) :
    _root_.IsDrazinInverseOf (B.comp C) (drazinInverse (B.comp C)) 1 ∧
      _root_.IsDrazinInverseOf (C.comp B) (C.comp ((drazinInverse (B.comp C) ^ 2).comp B)) 1 := by
  have hd := hBC.isDrazinInverseOf_drazinInverse
  have hcl := IsDrazinInverseOf.cline hd
  have hU2BC : drazinInverse (B.comp C) ^ 2 * (B.comp C) = drazinInverse (B.comp C) := by
    rw [sq, mul_assoc, hd.1.symm.eq, ← mul_assoc, hd.2.1]
  rw [drazinSpectralIdempotent_def, sub_comp, one_def, id_comp, sub_eq_zero] at hB
  have hBC1 : _root_.IsDrazinInverseOf (B.comp C) (drazinInverse (B.comp C)) 1 := by
    refine isDrazinInverseOf_iff.mpr ⟨hd.1, hd.2.1, ?_⟩
    rw [pow_one]
    change (((B.comp C) * drazinInverse (B.comp C)).comp B).comp C = B.comp C
    rw [← hB]
  refine ⟨hBC1, isDrazinInverseOf_iff.mpr ⟨hcl.1, hcl.2.1, ?_⟩⟩
  rw [pow_one]
  change C.comp (B.comp ((C.comp (drazinInverse (B.comp C) ^ 2 * (B.comp C))).comp B)) = C.comp B
  rw [hU2BC]
  change C.comp (((B.comp C) * drazinInverse (B.comp C)).comp B) = C.comp B
  rw [← hB]

/-- Heterogeneous group-inverse refinement: if `B.comp C` is Drazin invertible and
`C.comp (drazinSpectralIdempotent (B.comp C)) = 0`, then both `B.comp C` and `C.comp B` are group
invertible. -/
theorem IsDrazinInvertible.isGroupInvertible_comp_of_comp_drazinSpectralIdempotent_eq_zero
    {B : Y →L[𝕜] X} {C : X →L[𝕜] Y}
    (hBC : _root_.IsDrazinInvertible (B.comp C))
    (hC : C.comp (drazinSpectralIdempotent (B.comp C)) = 0) :
    _root_.IsGroupInvertible (B.comp C) ∧ _root_.IsGroupInvertible (C.comp B) :=
  let ⟨h1, h2⟩ := isDrazinInverseOf_one_comp_of_comp_drazinSpectralIdempotent_eq_zero hBC hC
  ⟨⟨_, h1⟩, ⟨_, h2⟩⟩

/-- Heterogeneous group-inverse refinement: if `B.comp C` is Drazin invertible and
`(drazinSpectralIdempotent (B.comp C)).comp B = 0`, then both `B.comp C` and `C.comp B` are group
invertible. -/
theorem IsDrazinInvertible.isGroupInvertible_comp_of_drazinSpectralIdempotent_comp_eq_zero
    {B : Y →L[𝕜] X} {C : X →L[𝕜] Y}
    (hBC : _root_.IsDrazinInvertible (B.comp C))
    (hB : (drazinSpectralIdempotent (B.comp C)).comp B = 0) :
    _root_.IsGroupInvertible (B.comp C) ∧ _root_.IsGroupInvertible (C.comp B) :=
  let ⟨h1, h2⟩ := isDrazinInverseOf_one_comp_of_drazinSpectralIdempotent_comp_eq_zero hBC hB
  ⟨⟨_, h1⟩, ⟨_, h2⟩⟩

/-- Explicit index-`1` Cline witness: if `B.comp C` is group invertible and
`C.comp (drazinSpectralIdempotent (B.comp C)) = 0`, then
`C.comp ((drazinInverse (B.comp C) ^ 2).comp B)` is a group inverse of `C.comp B`. -/
theorem IsGroupInvertible.cline_comp_of_comp_drazinSpectralIdempotent_eq_zero
    {B : Y →L[𝕜] X} {C : X →L[𝕜] Y}
    (hBC : _root_.IsGroupInvertible (B.comp C))
    (hC : C.comp (drazinSpectralIdempotent (B.comp C)) = 0) :
    _root_.IsDrazinInverseOf (C.comp B) (C.comp ((drazinInverse (B.comp C) ^ 2).comp B)) 1 :=
  (isDrazinInverseOf_one_comp_of_comp_drazinSpectralIdempotent_eq_zero
    hBC.isDrazinInvertible hC).2

/-- Explicit index-`1` Cline witness: if `B.comp C` is group invertible and
`(drazinSpectralIdempotent (B.comp C)).comp B = 0`, then
`C.comp ((drazinInverse (B.comp C) ^ 2).comp B)` is a group inverse of `C.comp B`. -/
theorem IsGroupInvertible.cline_comp_of_drazinSpectralIdempotent_comp_eq_zero
    {B : Y →L[𝕜] X} {C : X →L[𝕜] Y}
    (hBC : _root_.IsGroupInvertible (B.comp C))
    (hB : (drazinSpectralIdempotent (B.comp C)).comp B = 0) :
    _root_.IsDrazinInverseOf (C.comp B) (C.comp ((drazinInverse (B.comp C) ^ 2).comp B)) 1 :=
  (isDrazinInverseOf_one_comp_of_drazinSpectralIdempotent_comp_eq_zero
    hBC.isDrazinInvertible hB).2

end ClineRing

/-! ### 3. Block-diagonal and lower-triangular `2 × 2` block group inverses -/

section BlockDiagSemiring

variable {𝕜 X Y : Type*} [Semiring 𝕜]
  [TopologicalSpace X] [AddCommMonoid X] [Module 𝕜 X] [ContinuousAdd X]
  [TopologicalSpace Y] [AddCommMonoid Y] [Module 𝕜 Y] [ContinuousAdd Y]

private lemma fromBlocks_diag_pow (A : X →L[𝕜] X) (D : Y →L[𝕜] Y) (k : ℕ) :
    (fromBlocks A (0 : Y →L[𝕜] X) (0 : X →L[𝕜] Y) D) ^ k =
      fromBlocks (A ^ k) (0 : Y →L[𝕜] X) (0 : X →L[𝕜] Y) (D ^ k) := by
  induction k with
  | zero => simp [fromBlocks_one]
  | succ k ih =>
    rw [pow_succ, ih, fromBlocks_mul]
    simp only [comp_zero, zero_comp, add_zero, zero_add, ← mul_def, ← pow_succ]

/-- Block-diagonal operators preserve `IsDrazinInverseOf`. -/
theorem isDrazinInverseOf_fromBlocks_diag {A U : X →L[𝕜] X} {D V : Y →L[𝕜] Y} {k : ℕ}
    (hA : _root_.IsDrazinInverseOf A U k) (hD : _root_.IsDrazinInverseOf D V k) :
    _root_.IsDrazinInverseOf (fromBlocks A (0 : Y →L[𝕜] X) (0 : X →L[𝕜] Y) D)
      (fromBlocks U (0 : Y →L[𝕜] X) (0 : X →L[𝕜] Y) V) k := by
  refine isDrazinInverseOf_iff.mpr ⟨?_, ?_, ?_⟩
  · rw [Commute, SemiconjBy, fromBlocks_mul, fromBlocks_mul]
    simp only [comp_zero, zero_comp, add_zero, zero_add, ← mul_def, hA.1.eq, hD.1.eq]
  · simp only [fromBlocks_mul, comp_zero, zero_comp, add_zero, zero_add, ← mul_def, hA.2.1, hD.2.1]
  · simp only [fromBlocks_diag_pow, fromBlocks_mul, comp_zero, zero_comp, add_zero, zero_add,
      ← mul_def, hA.2.2, hD.2.2]

private lemma isDrazinInverseOf_fromBlocks_diag_blocks
    {A : X →L[𝕜] X} {D : Y →L[𝕜] Y} {N : X × Y →L[𝕜] X × Y} {k : ℕ}
    (hN : _root_.IsDrazinInverseOf (fromBlocks A (0 : Y →L[𝕜] X) (0 : X →L[𝕜] Y) D) N k) :
    _root_.IsDrazinInverseOf A (block₁₁ N) k ∧ _root_.IsDrazinInverseOf D (block₂₂ N) k := by
  let M : X × Y →L[𝕜] X × Y := fromBlocks A 0 0 D
  let P : X × Y →L[𝕜] X × Y := fromBlocks 1 0 0 0
  have hMP : Commute M P := by
    rw [Commute, SemiconjBy, fromBlocks_mul, fromBlocks_mul]
    simp only [comp_zero, zero_comp, add_zero, ← mul_def, mul_one, one_mul, mul_zero, zero_mul]
  have hNP : Commute N P := hN.commute_of_commute hMP
  have hNPeq : N * P = P * N := hNP.eq
  rw [← fromBlocks_blocks N, fromBlocks_mul, fromBlocks_mul, fromBlocks_eq_iff] at hNPeq
  have hN12 : block₁₂ N = 0 := by
    simpa [P, ← mul_def, one_def, id_comp, comp_id] using hNPeq.2.1.symm
  have hN21 : block₂₁ N = 0 := by
    simpa [P, ← mul_def, one_def, id_comp, comp_id] using hNPeq.2.2.1
  have hNeq : N = fromBlocks (block₁₁ N) 0 0 (block₂₂ N) := by
    conv_lhs => rw [← fromBlocks_blocks N, hN12, hN21]
  have h1 := hN.1.eq
  have h2 := hN.2.1
  have h3 := hN.2.2
  rw [hNeq, fromBlocks_mul, fromBlocks_mul, fromBlocks_eq_iff] at h1
  rw [hNeq, fromBlocks_mul, fromBlocks_mul, fromBlocks_eq_iff] at h2
  rw [hNeq, fromBlocks_diag_pow, fromBlocks_mul, fromBlocks_mul, fromBlocks_eq_iff] at h3
  refine ⟨isDrazinInverseOf_iff.mpr ⟨?_, ?_, ?_⟩, isDrazinInverseOf_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · rw [Commute, SemiconjBy]; simpa [comp_zero, zero_comp, ← mul_def] using h1.1
  · simpa [comp_zero, zero_comp, ← mul_def] using h2.1
  · simpa [comp_zero, zero_comp, ← mul_def] using h3.1
  · rw [Commute, SemiconjBy]; simpa [comp_zero, zero_comp, ← mul_def] using h1.2.2.2
  · simpa [comp_zero, zero_comp, ← mul_def] using h2.2.2.2
  · simpa [comp_zero, zero_comp, ← mul_def] using h3.2.2.2

/-- A block-diagonal operator `fromBlocks A 0 0 D` is Drazin invertible if and only if both
`A` and `D` are Drazin invertible. -/
theorem isDrazinInvertible_fromBlocks_diag_iff {A : X →L[𝕜] X} {D : Y →L[𝕜] Y} :
    _root_.IsDrazinInvertible (fromBlocks A (0 : Y →L[𝕜] X) (0 : X →L[𝕜] Y) D) ↔
      _root_.IsDrazinInvertible A ∧ _root_.IsDrazinInvertible D := by
  constructor
  · rintro ⟨N, k, hN⟩
    have h := isDrazinInverseOf_fromBlocks_diag_blocks hN
    exact ⟨⟨block₁₁ N, k, h.1⟩, ⟨block₂₂ N, k, h.2⟩⟩
  · rintro ⟨⟨U, k₁, hA⟩, ⟨V, k₂, hD⟩⟩
    exact ⟨fromBlocks U 0 0 V, max k₁ k₂,
      isDrazinInverseOf_fromBlocks_diag (hA.mono (le_max_left _ _)) (hD.mono (le_max_right _ _))⟩

/-- A block-diagonal operator `fromBlocks A 0 0 D` is group invertible if and only if both `A`
and `D` are group invertible. -/
theorem isGroupInvertible_fromBlocks_diag_iff {A : X →L[𝕜] X} {D : Y →L[𝕜] Y} :
    _root_.IsGroupInvertible (fromBlocks A (0 : Y →L[𝕜] X) (0 : X →L[𝕜] Y) D) ↔
      _root_.IsGroupInvertible A ∧ _root_.IsGroupInvertible D := by
  constructor
  · rintro ⟨N, hN⟩
    have h := isDrazinInverseOf_fromBlocks_diag_blocks hN
    exact ⟨⟨block₁₁ N, h.1⟩, ⟨block₂₂ N, h.2⟩⟩
  · rintro ⟨⟨U, hA⟩, ⟨V, hD⟩⟩
    exact ⟨fromBlocks U 0 0 V, isDrazinInverseOf_fromBlocks_diag hA hD⟩

/-- Drazin inverse of a block-diagonal continuous linear operator when both diagonal blocks are
Drazin invertible:
`drazinInverse (fromBlocks A 0 0 D) = fromBlocks (drazinInverse A) 0 0 (drazinInverse D)`. -/
theorem drazinInverse_fromBlocks_diag {A : X →L[𝕜] X} {D : Y →L[𝕜] Y}
    (hA : _root_.IsDrazinInvertible A) (hD : _root_.IsDrazinInvertible D) :
    drazinInverse (fromBlocks A (0 : Y →L[𝕜] X) (0 : X →L[𝕜] Y) D) =
      fromBlocks (drazinInverse A) (0 : Y →L[𝕜] X) (0 : X →L[𝕜] Y) (drazinInverse D) :=
  (isDrazinInverseOf_fromBlocks_diag
    (hA.isDrazinInverseOf_drazinInverse.mono (le_max_left _ _))
    (hD.isDrazinInverseOf_drazinInverse.mono (le_max_right _ _))).eq_drazinInverse.symm

end BlockDiagSemiring

section LowerTriangular

variable {𝕜 X Y : Type*} [Ring 𝕜]
  [TopologicalSpace X] [AddCommGroup X] [Module 𝕜 X] [IsTopologicalAddGroup X]
  [TopologicalSpace Y] [AddCommGroup Y] [Module 𝕜 Y] [IsTopologicalAddGroup Y]

private lemma isDrazinInverseOf_one_drazinInverse {R : Type*} [MonoidWithZero R] {a : R}
    (ha : _root_.IsGroupInvertible a) : _root_.IsDrazinInverseOf a (drazinInverse a) 1 := by
  rcases ha with ⟨x, hx⟩
  rwa [← hx.eq_drazinInverse]

private lemma drazinSpectralIdempotent_mul_eq_zero_of_isGroupInvertible
    {R : Type*} [Ring R] {a : R} (ha : _root_.IsGroupInvertible a) :
    drazinSpectralIdempotent a * a = 0 := by
  have h := isDrazinInverseOf_one_drazinInverse ha
  rw [drazinSpectralIdempotent_def, sub_mul, one_mul]
  simpa only [pow_one] using sub_eq_zero.mpr h.pow_mul_self.symm

/-- Explicit group inverse for a lower-triangular `2 × 2` block operator `fromBlocks A 0 C D`
under `IsGroupInvertible A`, `IsGroupInvertible D`, and `(drazinSpectralIdempotent D).comp C = 0`.
-/
theorem isDrazinInverseOf_one_fromBlocks_lower {A : X →L[𝕜] X} {C : X →L[𝕜] Y} {D : Y →L[𝕜] Y}
    (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (hDC : (drazinSpectralIdempotent D).comp C = 0) :
    _root_.IsDrazinInverseOf (fromBlocks A (0 : Y →L[𝕜] X) C D)
      (fromBlocks (drazinInverse A) 0
        (-(drazinInverse D).comp (C.comp (drazinInverse A)) +
          (drazinInverse D ^ 2).comp (C.comp (drazinSpectralIdempotent A)))
        (drazinInverse D)) 1 := by
  have hA1 := isDrazinInverseOf_one_drazinInverse hA
  have hD1 := isDrazinInverseOf_one_drazinInverse hD
  set Ad := drazinInverse A
  set Dd := drazinInverse D
  set PA := drazinSpectralIdempotent A
  set Z : X →L[𝕜] Y := -(Dd.comp (C.comp Ad)) + (Dd ^ 2).comp (C.comp PA)
  have hPA_A : PA.comp A = 0 := drazinSpectralIdempotent_mul_eq_zero_of_isGroupInvertible hA
  have hPA_Ad : PA.comp Ad = 0 := drazinSpectralIdempotent_mul_drazinInverse A
  have hDDdC : (D * Dd).comp C = C := by
    rw [drazinSpectralIdempotent_def, sub_comp, one_def, id_comp, sub_eq_zero] at hDC
    exact hDC.symm
  have hDDd2 : D * Dd ^ 2 = Dd := by
    rw [sq, ← mul_assoc, hD1.1.eq, mul_assoc, ← mul_assoc Dd, hD1.2.1]
  have hDdDC : (Dd * D).comp C = C := by rwa [← hD1.1.eq]
  have hDdDZ : (Dd * D).comp Z = Z := by
    simp only [Z, comp_add, comp_neg]
    change -(Dd * D * Dd).comp (C.comp Ad) + (Dd * D * Dd * Dd).comp (C.comp PA) = _
    rw [hD1.2.1, sq]
  have hMX21 : C.comp Ad + D.comp Z = Dd.comp (C.comp PA) := by
    simp only [Z, comp_add, comp_neg]
    have h1 : C.comp Ad - (D * Dd).comp (C.comp Ad) = 0 := by
      change C.comp Ad - ((D * Dd).comp C).comp Ad = 0
      rw [hDDdC, sub_self]
    have h2 : (D.comp (Dd ^ 2)).comp (C.comp PA) = Dd.comp (C.comp PA) := by
      change (D * Dd ^ 2).comp (C.comp PA) = _
      rw [hDDd2]
    rw [← add_assoc, ← h2]
    calc C.comp Ad + -((D.comp Dd).comp (C.comp Ad)) + D.comp ((Dd ^ 2).comp (C.comp PA))
        = (C.comp Ad - (D * Dd).comp (C.comp Ad)) + (D.comp (Dd ^ 2)).comp (C.comp PA) := by
          simp only [sub_eq_add_neg, mul_def]; rfl
      _ = (D.comp (Dd ^ 2)).comp (C.comp PA) := by rw [h1, zero_add]
  have hXM21 : Z.comp A + Dd.comp C = Dd.comp (C.comp PA) := by
    simp only [Z, add_comp, neg_comp]
    have hZ2A : ((Dd ^ 2).comp (C.comp PA)).comp A = 0 := by
      change (Dd ^ 2).comp (C.comp (PA.comp A)) = 0
      rw [hPA_A, comp_zero, comp_zero]
    have hsub : Dd.comp C - Dd.comp (C.comp (Ad * A)) = Dd.comp (C.comp PA) := by
      dsimp only [PA]
      rw [drazinSpectralIdempotent_def, ← hA1.1.eq, comp_sub, comp_sub, one_def, comp_id]
    rw [hZ2A, add_zero, add_comm, ← sub_eq_add_neg]
    exact hsub
  have hMX : fromBlocks A 0 C D * fromBlocks Ad 0 Z Dd =
      fromBlocks (A * Ad) 0 (Dd.comp (C.comp PA)) (D * Dd) := by
    rw [fromBlocks_mul]
    simp only [comp_zero, zero_comp, add_zero, zero_add, hMX21]
    rfl
  have hXM : fromBlocks Ad 0 Z Dd * fromBlocks A 0 C D =
      fromBlocks (Ad * A) 0 (Dd.comp (C.comp PA)) (Dd * D) := by
    rw [fromBlocks_mul]
    simp only [comp_zero, zero_comp, add_zero, zero_add, hXM21]
    rfl
  refine isDrazinInverseOf_iff.mpr ⟨?_, ?_, ?_⟩
  · rw [Commute, SemiconjBy, hMX, hXM, hA1.1.eq, hD1.1.eq]
  · rw [hXM, fromBlocks_mul]
    simp only [comp_zero, zero_comp, add_zero, zero_add]
    congr 1
    · exact hA1.2.1
    · change (Dd.comp (C.comp (PA.comp Ad))) + (Dd * D).comp Z = Z
      rw [hPA_Ad, comp_zero, comp_zero, zero_add, hDdDZ]
    · exact hD1.2.1
  · rw [pow_one, hMX, fromBlocks_mul]
    simp only [comp_zero, zero_comp, add_zero, zero_add]
    congr 1
    · simpa [pow_one, mul_def] using hA1.2.2
    · change (Dd.comp (C.comp (PA.comp A))) + (D * Dd).comp C = C
      rw [hPA_A, comp_zero, comp_zero, zero_add, hDDdC]
    · simpa [pow_one, mul_def] using hD1.2.2

/-- A lower-triangular `2 × 2` block operator `fromBlocks A 0 C D` is group invertible whenever
`A` and `D` are group invertible and `(drazinSpectralIdempotent D).comp C = 0`. -/
theorem isGroupInvertible_fromBlocks_lower {A : X →L[𝕜] X} {C : X →L[𝕜] Y} {D : Y →L[𝕜] Y}
    (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (hDC : (drazinSpectralIdempotent D).comp C = 0) :
    _root_.IsGroupInvertible (fromBlocks A (0 : Y →L[𝕜] X) C D) :=
  ⟨_, isDrazinInverseOf_one_fromBlocks_lower hA hD hDC⟩

/-- Group inverse of a lower-triangular `2 × 2` block operator `fromBlocks A 0 C D` under
`IsGroupInvertible A`, `IsGroupInvertible D`, and `(drazinSpectralIdempotent D).comp C = 0`. -/
theorem drazinInverse_fromBlocks_lower {A : X →L[𝕜] X} {C : X →L[𝕜] Y} {D : Y →L[𝕜] Y}
    (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (hDC : (drazinSpectralIdempotent D).comp C = 0) :
    drazinInverse (fromBlocks A (0 : Y →L[𝕜] X) C D) =
      fromBlocks (drazinInverse A) 0
        (-(drazinInverse D).comp (C.comp (drazinInverse A)) +
          (drazinInverse D ^ 2).comp (C.comp (drazinSpectralIdempotent A)))
        (drazinInverse D) :=
  (isDrazinInverseOf_one_fromBlocks_lower hA hD hDC).eq_drazinInverse.symm

end LowerTriangular

/-! ### 4. Anti-diagonal `2 × 2` block Drazin and group inverses -/

section AntiDiagSemiring

variable {𝕜 X Y : Type*} [Semiring 𝕜]
  [TopologicalSpace X] [AddCommMonoid X] [Module 𝕜 X] [ContinuousAdd X]
  [TopologicalSpace Y] [AddCommMonoid Y] [Module 𝕜 Y] [ContinuousAdd Y]

private lemma fromBlocks_antiDiag_pow_two (B : Y →L[𝕜] X) (C : X →L[𝕜] Y) :
    (fromBlocks (0 : X →L[𝕜] X) B C (0 : Y →L[𝕜] Y)) ^ 2 =
      fromBlocks (B.comp C) (0 : Y →L[𝕜] X) (0 : X →L[𝕜] Y) (C.comp B) := by
  simp [fromBlocks_pow_two]

private lemma isDrazinInverseOf_antiDiag_of_isDrazinInverseOf
    {B : Y →L[𝕜] X} {C : X →L[𝕜] Y} {S : X →L[𝕜] X} {k : ℕ}
    (hS : _root_.IsDrazinInverseOf (B.comp C) S k) :
    _root_.IsDrazinInverseOf (fromBlocks (0 : X →L[𝕜] X) B C (0 : Y →L[𝕜] Y))
      (fromBlocks (0 : X →L[𝕜] X) (B.comp (drazinInverse (C.comp B)))
        (C.comp (drazinInverse (B.comp C))) (0 : Y →L[𝕜] Y)) (2 * k + 1) := by
  have hSe : S = drazinInverse (B.comp C) := hS.eq_drazinInverse
  have hS' : _root_.IsDrazinInverseOf (B.comp C) (drazinInverse (B.comp C)) k := hSe ▸ hS
  set Sd := drazinInverse (B.comp C)
  set Td := drazinInverse (C.comp B)
  set V : Y →L[𝕜] X := B.comp Td
  set U : X →L[𝕜] Y := C.comp Sd
  have hV : V = Sd.comp B := comp_drazinInverse_comp_swap B C
  have hU : U = Td.comp C := (drazinInverse_comp_swap_comp B C).symm
  have hMN : fromBlocks (0 : X →L[𝕜] X) B C 0 * fromBlocks 0 V U 0 =
      fromBlocks ((B.comp C) * Sd) 0 0 ((C.comp B) * Td) := by
    rw [fromBlocks_mul]
    simp only [comp_zero, zero_comp, add_zero, zero_add]
    rfl
  have hNM : fromBlocks 0 V U 0 * fromBlocks (0 : X →L[𝕜] X) B C 0 =
      fromBlocks ((B.comp C) * Sd) 0 0 ((C.comp B) * Td) := by
    rw [fromBlocks_mul]
    simp only [comp_zero, zero_comp, add_zero, zero_add]
    congr 1
    · rw [hV]
      change Sd * (B.comp C) = (B.comp C) * Sd
      exact (commute_drazinInverse (B.comp C)).symm.eq
    · rw [hU]
      change Td * (C.comp B) = (C.comp B) * Td
      exact (commute_drazinInverse (C.comp B)).symm.eq
  have hT : _root_.IsDrazinInverseOf (C.comp B) Td (k + 1) := by
    dsimp only [Td]
    rw [drazinInverse_comp_swap B C]
    exact IsDrazinInverseOf.cline hS'
  refine isDrazinInverseOf_iff.mpr ⟨hMN.trans hNM.symm, ?_, ?_⟩
  · rw [hNM, fromBlocks_mul]
    simp only [comp_zero, zero_comp, add_zero, zero_add]
    congr 1
    · change ((B.comp C) * Sd).comp V = V
      rw [hV]
      change ((B.comp C) * Sd * Sd).comp B = Sd.comp B
      rw [hS'.1.eq, drazinInverse_mul_self]
    · rw [hU]
      change ((C.comp B) * Td * Td).comp C = Td.comp C
      rw [hT.1.eq, drazinInverse_mul_self]
  · have hM2k : (fromBlocks (0 : X →L[𝕜] X) B C 0) ^ (2 * k) =
        fromBlocks ((B.comp C) ^ k) 0 0 ((C.comp B) ^ k) := by
      rw [pow_mul, fromBlocks_antiDiag_pow_two, fromBlocks_diag_pow]
    calc (fromBlocks (0 : X →L[𝕜] X) B C 0) ^ (2 * k + 1) * fromBlocks 0 V U 0 *
          fromBlocks 0 B C 0
        = (fromBlocks (0 : X →L[𝕜] X) B C 0) ^ (2 * k) *
            ((fromBlocks (0 : X →L[𝕜] X) B C 0 * fromBlocks 0 V U 0) * fromBlocks 0 B C 0) := by
          rw [pow_succ]; simp only [mul_assoc]
      _ = fromBlocks ((B.comp C) ^ k) 0 0 ((C.comp B) ^ k) *
            (fromBlocks ((B.comp C) * Sd) 0 0 ((C.comp B) * Td) * fromBlocks 0 B C 0) := by
          rw [hM2k, hMN]
      _ = fromBlocks 0 (((B.comp C) ^ k * ((B.comp C) * Sd)).comp B)
            ((((C.comp B) ^ k).comp ((C.comp B) * Td)).comp C) 0 := by
          rw [fromBlocks_mul, fromBlocks_mul]
          simp only [comp_zero, zero_comp, add_zero, zero_add]
          rfl
      _ = fromBlocks 0 (((B.comp C) ^ k).comp B) (((C.comp B) ^ k).comp C) 0 := by
          rw [fromBlocks_eq_iff]
          refine ⟨rfl, ?_, ?_, rfl⟩
          · rw [hS'.1.eq, ← mul_assoc, hS'.2.2]
          · have hTC : ((C.comp B) * Td).comp C = C.comp ((B.comp C) * Sd) := by
              rw [mul_def, comp_assoc, drazinInverse_comp_swap_comp]
              rfl
            change ((C.comp B) ^ k).comp (((C.comp B) * Td).comp C) = _
            rw [hTC, ← comp_assoc, comp_pow_comp_eq_pow_comp]
            change C.comp ((B.comp C) ^ k * ((B.comp C) * Sd)) = _
            rw [hS'.1.eq, ← mul_assoc, hS'.2.2, ← comp_pow_comp_eq_pow_comp]
      _ = (fromBlocks (0 : X →L[𝕜] X) B C 0) ^ (2 * k + 1) := by
          rw [pow_succ, hM2k, fromBlocks_mul]
          simp only [comp_zero, zero_comp, add_zero, zero_add]

/-- An anti-diagonal block operator `fromBlocks 0 B C 0` is Drazin invertible if and only if
`B.comp C` is Drazin invertible. -/
theorem isDrazinInvertible_fromBlocks_antiDiag_iff {B : Y →L[𝕜] X} {C : X →L[𝕜] Y} :
    _root_.IsDrazinInvertible (fromBlocks (0 : X →L[𝕜] X) B C (0 : Y →L[𝕜] Y)) ↔
      _root_.IsDrazinInvertible (B.comp C) := by
  constructor
  · intro hM
    have hM2 := hM.pow 2
    rw [fromBlocks_antiDiag_pow_two] at hM2
    exact (isDrazinInvertible_fromBlocks_diag_iff.mp hM2).1
  · rintro ⟨S, k, hS⟩
    exact ⟨_, 2 * k + 1, isDrazinInverseOf_antiDiag_of_isDrazinInverseOf hS⟩

/-- **Unconditional Drazin inverse of an anti-diagonal `2 × 2` block operator**:
`drazinInverse (fromBlocks 0 B C 0)` equals
`fromBlocks 0 (B.comp (drazinInverse (C.comp B))) (C.comp (drazinInverse (B.comp C))) 0`. -/
theorem drazinInverse_fromBlocks_antiDiag (B : Y →L[𝕜] X) (C : X →L[𝕜] Y) :
    drazinInverse (fromBlocks (0 : X →L[𝕜] X) B C (0 : Y →L[𝕜] Y)) =
      fromBlocks (0 : X →L[𝕜] X) (B.comp (drazinInverse (C.comp B)))
        (C.comp (drazinInverse (B.comp C))) (0 : Y →L[𝕜] Y) := by
  by_cases hBC : _root_.IsDrazinInvertible (B.comp C)
  · rcases hBC with ⟨S, k, hS⟩
    exact (isDrazinInverseOf_antiDiag_of_isDrazinInverseOf hS).eq_drazinInverse.symm
  · have hCB : ¬ _root_.IsDrazinInvertible (C.comp B) := mt isDrazinInvertible_comp_comm.mpr hBC
    have hM : ¬ _root_.IsDrazinInvertible (fromBlocks (0 : X →L[𝕜] X) B C (0 : Y →L[𝕜] Y)) :=
      mt isDrazinInvertible_fromBlocks_antiDiag_iff.mp hBC
    rw [drazinInverse_eq_zero_of_not_isDrazinInvertible hM,
      drazinInverse_eq_zero_of_not_isDrazinInvertible hBC,
      drazinInverse_eq_zero_of_not_isDrazinInvertible hCB]
    simp only [comp_zero, fromBlocks_zero]

end AntiDiagSemiring

section AntiDiagRing

variable {𝕜 X Y : Type*} [Ring 𝕜]
  [TopologicalSpace X] [AddCommGroup X] [Module 𝕜 X] [IsTopologicalAddGroup X]
  [TopologicalSpace Y] [AddCommGroup Y] [Module 𝕜 Y] [IsTopologicalAddGroup Y]

/-- Explicit index-`1` Drazin inverse for an anti-diagonal block operator `fromBlocks 0 B C 0`
under `IsDrazinInvertible (B.comp C)`, `(drazinSpectralIdempotent (B.comp C)).comp B = 0`, and
`C.comp (drazinSpectralIdempotent (B.comp C)) = 0`. -/
theorem isDrazinInverseOf_one_fromBlocks_antiDiag {B : Y →L[𝕜] X} {C : X →L[𝕜] Y}
    (hBC : _root_.IsDrazinInvertible (B.comp C))
    (hB : (drazinSpectralIdempotent (B.comp C)).comp B = 0)
    (hC : C.comp (drazinSpectralIdempotent (B.comp C)) = 0) :
    _root_.IsDrazinInverseOf (fromBlocks (0 : X →L[𝕜] X) B C (0 : Y →L[𝕜] Y))
      (fromBlocks (0 : X →L[𝕜] X) (B.comp (drazinInverse (C.comp B)))
        (C.comp (drazinInverse (B.comp C))) (0 : Y →L[𝕜] Y)) 1 := by
  have h1 := isDrazinInverseOf_antiDiag_of_isDrazinInverseOf hBC.isDrazinInverseOf_drazinInverse
  refine isDrazinInverseOf_iff.mpr ⟨h1.1, h1.2.1, ?_⟩
  rw [pow_one]
  set Sd := drazinInverse (B.comp C)
  set Td := drazinInverse (C.comp B)
  have hBCB : ((B.comp C) * Sd).comp B = B := by
    rw [drazinSpectralIdempotent_def, sub_comp, one_def, id_comp, sub_eq_zero] at hB
    exact hB.symm
  have hCBC : ((C.comp B) * Td).comp C = C := by
    rw [← drazinSpectralIdempotent_comp_swap_comp, drazinSpectralIdempotent_def, sub_comp, one_def,
      id_comp, sub_eq_zero] at hC
    exact hC.symm
  rw [fromBlocks_mul, fromBlocks_mul, fromBlocks_eq_iff]
  simp only [comp_zero, zero_comp, add_zero, zero_add]
  refine ⟨trivial, ?_, ?_, trivial⟩
  · simpa [mul_def, comp_assoc] using hBCB
  · simpa [mul_def, comp_assoc] using hCBC

/-- An anti-diagonal block operator `fromBlocks 0 B C 0` is group invertible when `B.comp C` is
Drazin invertible, `(drazinSpectralIdempotent (B.comp C)).comp B = 0`, and
`C.comp (drazinSpectralIdempotent (B.comp C)) = 0`. -/
theorem isGroupInvertible_fromBlocks_antiDiag {B : Y →L[𝕜] X} {C : X →L[𝕜] Y}
    (hBC : _root_.IsDrazinInvertible (B.comp C))
    (hB : (drazinSpectralIdempotent (B.comp C)).comp B = 0)
    (hC : C.comp (drazinSpectralIdempotent (B.comp C)) = 0) :
    _root_.IsGroupInvertible (fromBlocks (0 : X →L[𝕜] X) B C (0 : Y →L[𝕜] Y)) :=
  ⟨_, isDrazinInverseOf_one_fromBlocks_antiDiag hBC hB hC⟩

/-- **Exact characterization of group invertibility for anti-diagonal `2 × 2` block operators**:
`fromBlocks 0 B C 0` is group invertible if and only if `B.comp C` is group invertible,
`(drazinSpectralIdempotent (B.comp C)).comp B = 0`, and
`C.comp (drazinSpectralIdempotent (B.comp C)) = 0`. -/
theorem isGroupInvertible_fromBlocks_antiDiag_iff {B : Y →L[𝕜] X} {C : X →L[𝕜] Y} :
    _root_.IsGroupInvertible (fromBlocks (0 : X →L[𝕜] X) B C (0 : Y →L[𝕜] Y)) ↔
      _root_.IsGroupInvertible (B.comp C) ∧
        (drazinSpectralIdempotent (B.comp C)).comp B = 0 ∧
        C.comp (drazinSpectralIdempotent (B.comp C)) = 0 := by
  constructor
  · rintro ⟨N, hN⟩
    have hM2 : _root_.IsGroupInvertible ((fromBlocks (0 : X →L[𝕜] X) B C 0) ^ 2) :=
      _root_.IsGroupInvertible.pow ⟨N, hN⟩ 2
    rw [fromBlocks_antiDiag_pow_two] at hM2
    have hBC : _root_.IsGroupInvertible (B.comp C) :=
      (isGroupInvertible_fromBlocks_diag_iff.mp hM2).1
    have hNeq : N = fromBlocks 0 (B.comp (drazinInverse (C.comp B)))
        (C.comp (drazinInverse (B.comp C))) 0 := by
      rw [hN.eq_drazinInverse, drazinInverse_fromBlocks_antiDiag]
    have hMNM := hN.pow_mul_self
    rw [pow_one, hNeq, fromBlocks_mul, fromBlocks_mul, fromBlocks_eq_iff] at hMNM
    refine ⟨hBC, ?_, ?_⟩
    · have h12 := hMNM.2.1
      simp only [comp_zero, zero_comp, add_zero, zero_add] at h12
      rw [drazinSpectralIdempotent_def, sub_comp, one_def, id_comp, sub_eq_zero]
      change B = ((B.comp C) * drazinInverse (B.comp C)).comp B
      simpa [mul_def, comp_assoc] using h12.symm
    · have h21 := hMNM.2.2.1
      simp only [comp_zero, zero_comp, add_zero, zero_add] at h21
      rw [← drazinSpectralIdempotent_comp_swap_comp, drazinSpectralIdempotent_def, sub_comp,
        one_def, id_comp, sub_eq_zero]
      change C = ((C.comp B) * drazinInverse (C.comp B)).comp C
      simpa [mul_def, comp_assoc] using h21.symm
  · rintro ⟨hBC, hB, hC⟩
    exact isGroupInvertible_fromBlocks_antiDiag hBC.isDrazinInvertible hB hC

end AntiDiagRing

/-! ### 5. Orthogonal and dual `2 × 2` block-operator group-inverse theorems -/

section OrthogonalAndDualBlocks

section OrthogonalBlocks

variable {𝕜 X Y : Type*} [Ring 𝕜]
  [TopologicalSpace X] [AddCommGroup X] [Module 𝕜 X] [IsTopologicalAddGroup X]
  [TopologicalSpace Y] [AddCommGroup Y] [Module 𝕜 Y] [IsTopologicalAddGroup Y]

private lemma orthogonal_fromBlocks_split (A : X →L[𝕜] X) (B : Y →L[𝕜] X)
    (C : X →L[𝕜] Y) (D : Y →L[𝕜] Y) :
    fromBlocks A B C D = fromBlocks A 0 0 D + fromBlocks 0 B C 0 := by
  simp only [fromBlocks_add, add_zero, zero_add]

private lemma orthogonal_fromBlocks_mul_eq_zero {A : X →L[𝕜] X} {B : Y →L[𝕜] X}
    {C : X →L[𝕜] Y} {D : Y →L[𝕜] Y}
    (hAB : A.comp B = 0) (hBD : B.comp D = 0) (hCA : C.comp A = 0) (hDC : D.comp C = 0) :
    fromBlocks A 0 0 D * fromBlocks 0 B C 0 = 0 ∧
      fromBlocks 0 B C 0 * fromBlocks A 0 0 D = 0 := by
  refine ⟨?_, ?_⟩
  · rw [fromBlocks_mul]
    simp only [comp_zero, zero_comp, add_zero, hAB, hDC, fromBlocks_zero]
  · rw [fromBlocks_mul]
    simp only [comp_zero, zero_comp, add_zero, hBD, hCA, fromBlocks_zero]

/-- Orthogonal-sum group invertibility for `fromBlocks A B C D`: if `A`, `D`, and `B.comp C`
are group invertible, all four cross products `A.comp B`, `B.comp D`, `C.comp A`, `D.comp C`
vanish, and `(drazinSpectralIdempotent (B.comp C)).comp B = 0` and
`C.comp (drazinSpectralIdempotent (B.comp C)) = 0`, then `fromBlocks A B C D` is group
invertible. -/
theorem isGroupInvertible_fromBlocks_of_comp_eq_zero {A : X →L[𝕜] X} {B : Y →L[𝕜] X}
    {C : X →L[𝕜] Y} {D : Y →L[𝕜] Y}
    (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (hBC : _root_.IsGroupInvertible (B.comp C))
    (hAB : A.comp B = 0) (hBD : B.comp D = 0) (hCA : C.comp A = 0) (hDC : D.comp C = 0)
    (hB : (drazinSpectralIdempotent (B.comp C)).comp B = 0)
    (hC : C.comp (drazinSpectralIdempotent (B.comp C)) = 0) :
    _root_.IsGroupInvertible (fromBlocks A B C D) := by
  have h1 : _root_.IsGroupInvertible (fromBlocks A (0 : Y →L[𝕜] X) (0 : X →L[𝕜] Y) D) :=
    isGroupInvertible_fromBlocks_diag_iff.mpr ⟨hA, hD⟩
  have h2 : _root_.IsGroupInvertible (fromBlocks (0 : X →L[𝕜] X) B C (0 : Y →L[𝕜] Y)) :=
    isGroupInvertible_fromBlocks_antiDiag hBC.isDrazinInvertible hB hC
  have horth := orthogonal_fromBlocks_mul_eq_zero hAB hBD hCA hDC
  rw [orthogonal_fromBlocks_split]
  exact PaperLib.IsGroupInvertible.add_of_mul_eq_zero h1 h2 horth.1 horth.2

/-- Explicit group inverse for an orthogonal-sum `2 × 2` block operator `fromBlocks A B C D`. -/
theorem drazinInverse_fromBlocks_of_comp_eq_zero {A : X →L[𝕜] X} {B : Y →L[𝕜] X}
    {C : X →L[𝕜] Y} {D : Y →L[𝕜] Y}
    (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (hBC : _root_.IsGroupInvertible (B.comp C))
    (hAB : A.comp B = 0) (hBD : B.comp D = 0) (hCA : C.comp A = 0) (hDC : D.comp C = 0)
    (hB : (drazinSpectralIdempotent (B.comp C)).comp B = 0)
    (hC : C.comp (drazinSpectralIdempotent (B.comp C)) = 0) :
    drazinInverse (fromBlocks A B C D) =
      fromBlocks (drazinInverse A) (B.comp (drazinInverse (C.comp B)))
        (C.comp (drazinInverse (B.comp C))) (drazinInverse D) := by
  have h1 : _root_.IsGroupInvertible (fromBlocks A (0 : Y →L[𝕜] X) (0 : X →L[𝕜] Y) D) :=
    isGroupInvertible_fromBlocks_diag_iff.mpr ⟨hA, hD⟩
  have h2 : _root_.IsGroupInvertible (fromBlocks (0 : X →L[𝕜] X) B C (0 : Y →L[𝕜] Y)) :=
    isGroupInvertible_fromBlocks_antiDiag hBC.isDrazinInvertible hB hC
  have horth := orthogonal_fromBlocks_mul_eq_zero hAB hBD hCA hDC
  rw [orthogonal_fromBlocks_split,
    PaperLib.IsGroupInvertible.drazinInverse_add_of_mul_eq_zero h1 h2 horth.1 horth.2,
    drazinInverse_fromBlocks_diag hA.isDrazinInvertible hD.isDrazinInvertible,
    drazinInverse_fromBlocks_antiDiag]
  simp only [fromBlocks_add, add_zero, zero_add]

end OrthogonalBlocks

section DualUpperZero

variable {𝕜 X Y : Type*} [Field 𝕜]
  [TopologicalSpace X] [AddCommGroup X] [Module 𝕜 X] [IsTopologicalAddGroup X]
  [TopologicalSpace Y] [AddCommGroup Y] [Module 𝕜 Y] [IsTopologicalAddGroup Y]
  [ContinuousConstSMul 𝕜 Y]

private lemma dual_upper_zero_smul_aux {c : 𝕜} (hc : c ≠ 0)
    {A : X →L[𝕜] X} {B : Y →L[𝕜] X} {C : X →L[𝕜] Y} {D : Y →L[𝕜] Y}
    (hAB : A.comp B = 0)
    (hB_PCB : B.comp (drazinSpectralIdempotent (C.comp B)) = 0)
    (hC_PBC : C.comp (drazinSpectralIdempotent (B.comp C)) = 0)
    (hDC : D.comp C = c • (C.comp A)) :
    D.comp C = 0 ∧ C.comp A = 0 ∧
      (drazinSpectralIdempotent (B.comp C)).comp B = 0 := by
  have hDCB : D.comp (C.comp B) = 0 := by
    change (D.comp C).comp B = 0
    rw [hDC, smul_comp]
    change c • (C.comp (A.comp B)) = 0
    rw [hAB, comp_zero, smul_zero]
  have hCBC : ((C.comp B) * drazinInverse (C.comp B)).comp C = C := by
    rw [← drazinSpectralIdempotent_comp_swap_comp, drazinSpectralIdempotent_def, sub_comp,
      one_def, id_comp, sub_eq_zero] at hC_PBC
    exact hC_PBC.symm
  have hDC0 : D.comp C = 0 := by
    calc D.comp C = D.comp (((C.comp B) * drazinInverse (C.comp B)).comp C) := by rw [hCBC]
      _ = ((D.comp (C.comp B)) * drazinInverse (C.comp B)).comp C := rfl
      _ = 0 := by rw [hDCB, zero_mul, zero_comp]
  have hCA0 : C.comp A = 0 := by
    have hsm : c • (C.comp A) = 0 := hDC.symm.trans hDC0
    calc C.comp A = c⁻¹ • (c • (C.comp A)) := (inv_smul_smul₀ hc (C.comp A)).symm
      _ = 0 := by rw [hsm, smul_zero]
  have hB0 : (drazinSpectralIdempotent (B.comp C)).comp B = 0 := by
    rwa [← comp_drazinSpectralIdempotent_comp_swap]
  exact ⟨hDC0, hCA0, hB0⟩

/-- **Dual block-operator group-inverse theorem (case (i))**: under `IsGroupInvertible A`,
`IsGroupInvertible D`, `IsGroupInvertible (B.comp C)`, `A.comp B = 0`, `B.comp D = 0`,
`B.comp (drazinSpectralIdempotent (C.comp B)) = 0`,
`C.comp (drazinSpectralIdempotent (B.comp C)) = 0`, and `D.comp C = c • (C.comp A)` with
`c ≠ 0`, the block operator `fromBlocks A B C D` is group invertible. -/
theorem isGroupInvertible_fromBlocks_of_upper_zero_smul_of_comp_idem
    {c : 𝕜} (hc : c ≠ 0) {A : X →L[𝕜] X} {B : Y →L[𝕜] X} {C : X →L[𝕜] Y} {D : Y →L[𝕜] Y}
    (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (hBC : _root_.IsGroupInvertible (B.comp C))
    (hAB : A.comp B = 0) (hBD : B.comp D = 0)
    (hB_PCB : B.comp (drazinSpectralIdempotent (C.comp B)) = 0)
    (hC_PBC : C.comp (drazinSpectralIdempotent (B.comp C)) = 0)
    (hDC : D.comp C = c • (C.comp A)) :
    _root_.IsGroupInvertible (fromBlocks A B C D) :=
  let ⟨hDC0, hCA0, hB0⟩ := dual_upper_zero_smul_aux hc hAB hB_PCB hC_PBC hDC
  isGroupInvertible_fromBlocks_of_comp_eq_zero hA hD hBC hAB hBD hCA0 hDC0 hB0 hC_PBC

/-- **Dual block-operator group-inverse formula (case (i))**: under the hypotheses of
`isGroupInvertible_fromBlocks_of_upper_zero_smul_of_comp_idem`, `drazinInverse (fromBlocks A B C D)`
equals `fromBlocks (drazinInverse A) (B.comp (drazinInverse (C.comp B)))`
`(C.comp (drazinInverse (B.comp C))) (drazinInverse D)`. -/
theorem drazinInverse_fromBlocks_of_upper_zero_smul_of_comp_idem
    {c : 𝕜} (hc : c ≠ 0) {A : X →L[𝕜] X} {B : Y →L[𝕜] X} {C : X →L[𝕜] Y} {D : Y →L[𝕜] Y}
    (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (hBC : _root_.IsGroupInvertible (B.comp C))
    (hAB : A.comp B = 0) (hBD : B.comp D = 0)
    (hB_PCB : B.comp (drazinSpectralIdempotent (C.comp B)) = 0)
    (hC_PBC : C.comp (drazinSpectralIdempotent (B.comp C)) = 0)
    (hDC : D.comp C = c • (C.comp A)) :
    drazinInverse (fromBlocks A B C D) =
      fromBlocks (drazinInverse A) (B.comp (drazinInverse (C.comp B)))
        (C.comp (drazinInverse (B.comp C))) (drazinInverse D) :=
  let ⟨hDC0, hCA0, hB0⟩ := dual_upper_zero_smul_aux hc hAB hB_PCB hC_PBC hDC
  drazinInverse_fromBlocks_of_comp_eq_zero hA hD hBC hAB hBD hCA0 hDC0 hB0 hC_PBC

/-- **Dual block-operator group-inverse theorem (case (iv))**: under `IsGroupInvertible A`,
`IsGroupInvertible D`, `IsGroupInvertible (B.comp C)`, `A.comp B = 0`, `B.comp D = 0`,
`(drazinSpectralIdempotent (B.comp C)).comp B = 0`,
`(drazinSpectralIdempotent (C.comp B)).comp C = 0`, and `D.comp C = c • (C.comp A)` with
`c ≠ 0`, the block operator `fromBlocks A B C D` is group invertible. -/
theorem isGroupInvertible_fromBlocks_of_upper_zero_smul_of_idem_comp
    {c : 𝕜} (hc : c ≠ 0) {A : X →L[𝕜] X} {B : Y →L[𝕜] X} {C : X →L[𝕜] Y} {D : Y →L[𝕜] Y}
    (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (hBC : _root_.IsGroupInvertible (B.comp C))
    (hAB : A.comp B = 0) (hBD : B.comp D = 0)
    (hPBC_B : (drazinSpectralIdempotent (B.comp C)).comp B = 0)
    (hPCB_C : (drazinSpectralIdempotent (C.comp B)).comp C = 0)
    (hDC : D.comp C = c • (C.comp A)) :
    _root_.IsGroupInvertible (fromBlocks A B C D) :=
  isGroupInvertible_fromBlocks_of_upper_zero_smul_of_comp_idem hc hA hD hBC hAB hBD
    ((comp_drazinSpectralIdempotent_comp_swap B C).trans hPBC_B)
    ((drazinSpectralIdempotent_comp_swap_comp B C).symm.trans hPCB_C) hDC

/-- **Dual block-operator group-inverse formula (case (iv))**: under the hypotheses of
`isGroupInvertible_fromBlocks_of_upper_zero_smul_of_idem_comp`, `drazinInverse (fromBlocks A B C D)`
equals `fromBlocks (drazinInverse A) (B.comp (drazinInverse (C.comp B)))`
`(C.comp (drazinInverse (B.comp C))) (drazinInverse D)`. -/
theorem drazinInverse_fromBlocks_of_upper_zero_smul_of_idem_comp
    {c : 𝕜} (hc : c ≠ 0) {A : X →L[𝕜] X} {B : Y →L[𝕜] X} {C : X →L[𝕜] Y} {D : Y →L[𝕜] Y}
    (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (hBC : _root_.IsGroupInvertible (B.comp C))
    (hAB : A.comp B = 0) (hBD : B.comp D = 0)
    (hPBC_B : (drazinSpectralIdempotent (B.comp C)).comp B = 0)
    (hPCB_C : (drazinSpectralIdempotent (C.comp B)).comp C = 0)
    (hDC : D.comp C = c • (C.comp A)) :
    drazinInverse (fromBlocks A B C D) =
      fromBlocks (drazinInverse A) (B.comp (drazinInverse (C.comp B)))
        (C.comp (drazinInverse (B.comp C))) (drazinInverse D) :=
  drazinInverse_fromBlocks_of_upper_zero_smul_of_comp_idem hc hA hD hBC hAB hBD
    ((comp_drazinSpectralIdempotent_comp_swap B C).trans hPBC_B)
    ((drazinSpectralIdempotent_comp_swap_comp B C).symm.trans hPCB_C) hDC

end DualUpperZero

section DualLowerZero

variable {𝕜 X Y : Type*} [Field 𝕜]
  [TopologicalSpace X] [AddCommGroup X] [Module 𝕜 X] [IsTopologicalAddGroup X]
  [ContinuousConstSMul 𝕜 X]
  [TopologicalSpace Y] [AddCommGroup Y] [Module 𝕜 Y] [IsTopologicalAddGroup Y]

private lemma dual_lower_zero_smul_aux {c : 𝕜} (hc : c ≠ 0)
    {A : X →L[𝕜] X} {B : Y →L[𝕜] X} {C : X →L[𝕜] Y} {D : Y →L[𝕜] Y}
    (hCA : C.comp A = 0)
    (hB_PCB : B.comp (drazinSpectralIdempotent (C.comp B)) = 0)
    (hAB : A.comp B = c • (B.comp D)) :
    A.comp B = 0 ∧ B.comp D = 0 ∧
      (drazinSpectralIdempotent (B.comp C)).comp B = 0 := by
  have hBCB : (B.comp (drazinInverse (C.comp B))).comp (C.comp B) = B := by
    rw [drazinSpectralIdempotent_def, comp_sub, one_def, comp_id, sub_eq_zero,
      (commute_drazinInverse (C.comp B)).eq, mul_def] at hB_PCB
    exact hB_PCB.symm
  have hBD0 : B.comp D = 0 := by
    have hsm : c • (B.comp D) = 0 := by
      let P : X →L[𝕜] X := (B.comp (drazinInverse (C.comp B))).comp C
      have hPBD : P.comp (B.comp D) = B.comp D := by
        change ((B.comp (drazinInverse (C.comp B))).comp (C.comp B)).comp D = B.comp D
        rw [hBCB]
      have hCAB : P.comp (A.comp B) = 0 := by
        change (B.comp (drazinInverse (C.comp B))).comp ((C.comp A).comp B) = 0
        rw [hCA, zero_comp, comp_zero]
      calc c • (B.comp D) = c • (P.comp (B.comp D)) := by rw [hPBD]
        _ = P.comp (c • (B.comp D)) := (P.comp_smul c (B.comp D)).symm
        _ = P.comp (A.comp B) := by rw [← hAB]
        _ = 0 := hCAB
    calc B.comp D = c⁻¹ • (c • (B.comp D)) := (inv_smul_smul₀ hc (B.comp D)).symm
      _ = 0 := by rw [hsm, smul_zero]
  have hAB0 : A.comp B = 0 := by rw [hAB, hBD0, smul_zero]
  have hB0 : (drazinSpectralIdempotent (B.comp C)).comp B = 0 := by
    rwa [← comp_drazinSpectralIdempotent_comp_swap]
  exact ⟨hAB0, hBD0, hB0⟩

/-- **Dual block-operator group-inverse theorem (case (ii))**: under `IsGroupInvertible A`,
`IsGroupInvertible D`, `IsGroupInvertible (B.comp C)`, `C.comp A = 0`, `D.comp C = 0`,
`B.comp (drazinSpectralIdempotent (C.comp B)) = 0`,
`C.comp (drazinSpectralIdempotent (B.comp C)) = 0`, and `A.comp B = c • (B.comp D)` with
`c ≠ 0`, the block operator `fromBlocks A B C D` is group invertible. -/
theorem isGroupInvertible_fromBlocks_of_lower_zero_smul_of_comp_idem
    {c : 𝕜} (hc : c ≠ 0) {A : X →L[𝕜] X} {B : Y →L[𝕜] X} {C : X →L[𝕜] Y} {D : Y →L[𝕜] Y}
    (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (hBC : _root_.IsGroupInvertible (B.comp C))
    (hCA : C.comp A = 0) (hDC : D.comp C = 0)
    (hB_PCB : B.comp (drazinSpectralIdempotent (C.comp B)) = 0)
    (hC_PBC : C.comp (drazinSpectralIdempotent (B.comp C)) = 0)
    (hAB : A.comp B = c • (B.comp D)) :
    _root_.IsGroupInvertible (fromBlocks A B C D) :=
  let ⟨hAB0, hBD0, hB0⟩ := dual_lower_zero_smul_aux hc hCA hB_PCB hAB
  isGroupInvertible_fromBlocks_of_comp_eq_zero hA hD hBC hAB0 hBD0 hCA hDC hB0 hC_PBC

/-- **Dual block-operator group-inverse formula (case (ii))**: under the hypotheses of
`isGroupInvertible_fromBlocks_of_lower_zero_smul_of_comp_idem`, `drazinInverse (fromBlocks A B C D)`
equals `fromBlocks (drazinInverse A) (B.comp (drazinInverse (C.comp B)))`
`(C.comp (drazinInverse (B.comp C))) (drazinInverse D)`. -/
theorem drazinInverse_fromBlocks_of_lower_zero_smul_of_comp_idem
    {c : 𝕜} (hc : c ≠ 0) {A : X →L[𝕜] X} {B : Y →L[𝕜] X} {C : X →L[𝕜] Y} {D : Y →L[𝕜] Y}
    (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (hBC : _root_.IsGroupInvertible (B.comp C))
    (hCA : C.comp A = 0) (hDC : D.comp C = 0)
    (hB_PCB : B.comp (drazinSpectralIdempotent (C.comp B)) = 0)
    (hC_PBC : C.comp (drazinSpectralIdempotent (B.comp C)) = 0)
    (hAB : A.comp B = c • (B.comp D)) :
    drazinInverse (fromBlocks A B C D) =
      fromBlocks (drazinInverse A) (B.comp (drazinInverse (C.comp B)))
        (C.comp (drazinInverse (B.comp C))) (drazinInverse D) :=
  let ⟨hAB0, hBD0, hB0⟩ := dual_lower_zero_smul_aux hc hCA hB_PCB hAB
  drazinInverse_fromBlocks_of_comp_eq_zero hA hD hBC hAB0 hBD0 hCA hDC hB0 hC_PBC

/-- **Dual block-operator group-inverse theorem (case (iii))**: under `IsGroupInvertible A`,
`IsGroupInvertible D`, `IsGroupInvertible (B.comp C)`, `C.comp A = 0`, `D.comp C = 0`,
`(drazinSpectralIdempotent (C.comp B)).comp C = 0`,
`(drazinSpectralIdempotent (B.comp C)).comp B = 0`, and `A.comp B = c • (B.comp D)` with
`c ≠ 0`, the block operator `fromBlocks A B C D` is group invertible. -/
theorem isGroupInvertible_fromBlocks_of_lower_zero_smul_of_idem_comp
    {c : 𝕜} (hc : c ≠ 0) {A : X →L[𝕜] X} {B : Y →L[𝕜] X} {C : X →L[𝕜] Y} {D : Y →L[𝕜] Y}
    (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (hBC : _root_.IsGroupInvertible (B.comp C))
    (hCA : C.comp A = 0) (hDC : D.comp C = 0)
    (hPCB_C : (drazinSpectralIdempotent (C.comp B)).comp C = 0)
    (hPBC_B : (drazinSpectralIdempotent (B.comp C)).comp B = 0)
    (hAB : A.comp B = c • (B.comp D)) :
    _root_.IsGroupInvertible (fromBlocks A B C D) :=
  isGroupInvertible_fromBlocks_of_lower_zero_smul_of_comp_idem hc hA hD hBC hCA hDC
    ((comp_drazinSpectralIdempotent_comp_swap B C).trans hPBC_B)
    ((drazinSpectralIdempotent_comp_swap_comp B C).symm.trans hPCB_C) hAB

/-- **Dual block-operator group-inverse formula (case (iii))**: under the hypotheses of
`isGroupInvertible_fromBlocks_of_lower_zero_smul_of_idem_comp`, `drazinInverse (fromBlocks A B C D)`
equals `fromBlocks (drazinInverse A) (B.comp (drazinInverse (C.comp B)))`
`(C.comp (drazinInverse (B.comp C))) (drazinInverse D)`. -/
theorem drazinInverse_fromBlocks_of_lower_zero_smul_of_idem_comp
    {c : 𝕜} (hc : c ≠ 0) {A : X →L[𝕜] X} {B : Y →L[𝕜] X} {C : X →L[𝕜] Y} {D : Y →L[𝕜] Y}
    (hA : _root_.IsGroupInvertible A) (hD : _root_.IsGroupInvertible D)
    (hBC : _root_.IsGroupInvertible (B.comp C))
    (hCA : C.comp A = 0) (hDC : D.comp C = 0)
    (hPCB_C : (drazinSpectralIdempotent (C.comp B)).comp C = 0)
    (hPBC_B : (drazinSpectralIdempotent (B.comp C)).comp B = 0)
    (hAB : A.comp B = c • (B.comp D)) :
    drazinInverse (fromBlocks A B C D) =
      fromBlocks (drazinInverse A) (B.comp (drazinInverse (C.comp B)))
        (C.comp (drazinInverse (B.comp C))) (drazinInverse D) :=
  drazinInverse_fromBlocks_of_lower_zero_smul_of_comp_idem hc hA hD hBC hCA hDC
    ((comp_drazinSpectralIdempotent_comp_swap B C).trans hPBC_B)
    ((drazinSpectralIdempotent_comp_swap_comp B C).symm.trans hPCB_C) hAB

end DualLowerZero

end OrthogonalAndDualBlocks

/-! ### 6. Concrete non-degenerate heterogeneous Banach-space witnesses -/

section Witnesses

private lemma not_isUnit_of_apply_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) {v : E} (hv0 : v ≠ 0) (hTv : T v = 0) : ¬ IsUnit T := by
  rintro ⟨u, hu⟩
  have h1 : (↑u⁻¹ * (u : E →L[ℂ] E)) v = v := by rw [u.inv_mul]; rfl
  rw [mul_def, comp_apply, hu, hTv, map_zero] at h1
  exact hv0 h1.symm

private lemma isGroupInvertible_smul_one_complex {a : ℂ} (ha : a ≠ 0) :
    _root_.IsGroupInvertible (a • (1 : ℂ →L[ℂ] ℂ)) ∧
      drazinInverse (a • (1 : ℂ →L[ℂ] ℂ)) = a⁻¹ • (1 : ℂ →L[ℂ] ℂ) := by
  have hU : IsUnit (a • (1 : ℂ →L[ℂ] ℂ)) := by
    refine isUnit_iff_exists.mpr ⟨a⁻¹ • (1 : ℂ →L[ℂ] ℂ), ?_, ?_⟩
    · refine _root_.ContinuousLinearMap.ext fun z ↦ ?_; simp [ha]
    · refine _root_.ContinuousLinearMap.ext fun z ↦ ?_; simp [ha]
  refine ⟨hU.isGroupInvertible, ?_⟩
  rw [drazinInverse_of_isUnit hU]
  apply Units.inv_eq_of_mul_eq_one_right
  rw [hU.unit_spec]
  refine _root_.ContinuousLinearMap.ext fun z ↦ ?_
  simp [ha]

/-- Heterogeneous Cline index-jump witness on `X = ℂ`, `Y = ℂ × ℂ`: nonzero operators
`B : ℂ × ℂ →L[ℂ] ℂ` and `C : ℂ →L[ℂ] ℂ × ℂ` such that `B.comp C = 0` is group invertible
(`drazinIndex (B.comp C) = 1`), whereas `C.comp B` is Drazin invertible yet not group invertible
(`drazinIndex (C.comp B) = 2`), demonstrating sharpness of the spectral-idempotent condition. -/
theorem exists_cline_index_jump_complexProd :
    ∃ (B : ℂ × ℂ →L[ℂ] ℂ) (C : ℂ →L[ℂ] ℂ × ℂ),
      B ≠ 0 ∧ C ≠ 0 ∧ _root_.IsGroupInvertible (B.comp C) ∧ drazinIndex (B.comp C) = 1 ∧
        _root_.IsDrazinInvertible (C.comp B) ∧ ¬ _root_.IsGroupInvertible (C.comp B) ∧
        drazinIndex (C.comp B) = 2 ∧
        C.comp (drazinSpectralIdempotent (B.comp C)) ≠ 0 ∧
        (drazinSpectralIdempotent (B.comp C)).comp B ≠ 0 := by
  let B : ℂ × ℂ →L[ℂ] ℂ := snd ℂ ℂ ℂ
  let C : ℂ →L[ℂ] ℂ × ℂ := inl ℂ ℂ ℂ
  have hB_ne : B ≠ 0 := fun h0 ↦ by simpa [B] using DFunLike.congr_fun h0 (0, 1)
  have hC_ne : C ≠ 0 := fun h0 ↦ by simpa [C] using DFunLike.congr_fun h0 1
  have hBC0 : B.comp C = 0 := _root_.ContinuousLinearMap.ext fun z ↦ by simp [B, C]
  have hCB_ne : C.comp B ≠ 0 := fun h0 ↦ by simpa [B, C] using DFunLike.congr_fun h0 (0, 1)
  have hCB_sq : (C.comp B) ^ 2 = 0 :=
    _root_.ContinuousLinearMap.ext fun ⟨y₁, y₂⟩ ↦ Prod.ext (by simp [sq, B, C]) (by simp [sq, B, C])
  have hBC_grp : _root_.IsGroupInvertible (B.comp C) := by
    rw [hBC0]; exact isGroupInvertible_zero
  have hBC_idx : drazinIndex (B.comp C) = 1 := by
    rw [hBC0]; exact drazinIndex_zero
  have hCB_drz : _root_.IsDrazinInvertible (C.comp B) :=
    isDrazinInvertible_comp_comm.mp hBC_grp.isDrazinInvertible
  have hCB_not_grp : ¬ _root_.IsGroupInvertible (C.comp B) := by
    rintro ⟨V, hV⟩
    have heq := hV.pow_succ_mul_eq_pow le_rfl
    rw [one_add_one_eq_two, pow_one, hCB_sq, zero_mul] at heq
    exact hCB_ne heq.symm
  have hCB_idx : drazinIndex (C.comp B) = 2 := by
    refine le_antisymm (_root_.IsDrazinInverseOf.zero_of_pow_eq_zero hCB_sq).drazinIndex_le ?_
    by_contra! hlt
    exact hCB_not_grp ⟨drazinInverse (C.comp B),
      hCB_drz.isDrazinInverseOf_drazinInverse.mono (Nat.lt_succ_iff.mp hlt)⟩
  have hC_idem : C.comp (drazinSpectralIdempotent (B.comp C)) ≠ 0 := by
    rw [hBC0, drazinSpectralIdempotent_zero, one_def, comp_id]; exact hC_ne
  have hB_idem : (drazinSpectralIdempotent (B.comp C)).comp B ≠ 0 := by
    rw [hBC0, drazinSpectralIdempotent_zero, one_def, id_comp]; exact hB_ne
  exact ⟨B, C, hB_ne, hC_ne, hBC_grp, hBC_idx, hCB_drz, hCB_not_grp, hCB_idx, hC_idem, hB_idem⟩

/-- Concrete non-degenerate heterogeneous Banach-space witness on `ℂ × (ℂ × ℂ)` (`X = ℂ`,
`Y = ℂ × ℂ`) for the lower-triangular block group-inverse theorem: `A`, `C`, `D` are all
nonzero, `D` is singular, `(drazinSpectralIdempotent D).comp C = 0`, `fromBlocks A 0 C D` is
group invertible and singular, and its exact `drazinInverse` matches
`drazinInverse_fromBlocks_lower`. -/
theorem exists_fromBlocks_lower_complexProd :
    ∃ (A : ℂ →L[ℂ] ℂ) (C : ℂ →L[ℂ] ℂ × ℂ) (D : ℂ × ℂ →L[ℂ] ℂ × ℂ),
      A ≠ 0 ∧ C ≠ 0 ∧ D ≠ 0 ∧ ¬ IsUnit D ∧
        _root_.IsGroupInvertible A ∧ _root_.IsGroupInvertible D ∧
        (drazinSpectralIdempotent D).comp C = 0 ∧
        _root_.IsGroupInvertible (fromBlocks A (0 : ℂ × ℂ →L[ℂ] ℂ) C D) ∧
        ¬ IsUnit (fromBlocks A (0 : ℂ × ℂ →L[ℂ] ℂ) C D) ∧
        drazinInverse (fromBlocks A (0 : ℂ × ℂ →L[ℂ] ℂ) C D) =
          fromBlocks ((2 : ℂ)⁻¹ • (1 : ℂ →L[ℂ] ℂ)) 0 (-((6 : ℂ)⁻¹ • inl ℂ ℂ ℂ))
            (fromBlocks ((3 : ℂ)⁻¹ • (1 : ℂ →L[ℂ] ℂ)) 0 0 0) := by
  let A : ℂ →L[ℂ] ℂ := (2 : ℂ) • (1 : ℂ →L[ℂ] ℂ)
  let C : ℂ →L[ℂ] ℂ × ℂ := inl ℂ ℂ ℂ
  let D : ℂ × ℂ →L[ℂ] ℂ × ℂ := fromBlocks ((3 : ℂ) • (1 : ℂ →L[ℂ] ℂ)) 0 0 0
  have hA_ne : A ≠ 0 := fun h0 ↦ by simpa [A] using DFunLike.congr_fun h0 1
  have hC_ne : C ≠ 0 := fun h0 ↦ by simpa [C] using DFunLike.congr_fun h0 1
  have hD_ne : D ≠ 0 := fun h0 ↦ by simpa [D] using DFunLike.congr_fun h0 (1, 0)
  have hD_nsing : ¬ IsUnit D :=
    not_isUnit_of_apply_eq_zero D (v := (0, 1)) (by simp) (by simp [D])
  have hA_grp := isGroupInvertible_smul_one_complex (a := (2 : ℂ)) (by norm_num)
  have h3 := isGroupInvertible_smul_one_complex (a := (3 : ℂ)) (by norm_num)
  have hD_grp : _root_.IsGroupInvertible D :=
    isGroupInvertible_fromBlocks_diag_iff.mpr ⟨h3.1, isGroupInvertible_zero⟩
  have hDd : drazinInverse D = fromBlocks ((3 : ℂ)⁻¹ • (1 : ℂ →L[ℂ] ℂ)) 0 0 0 := by
    rw [show D = fromBlocks ((3 : ℂ) • (1 : ℂ →L[ℂ] ℂ)) 0 0 0 from rfl,
      drazinInverse_fromBlocks_diag h3.1.isDrazinInvertible
        isGroupInvertible_zero.isDrazinInvertible, h3.2, drazinInverse_zero]
  have hPD : drazinSpectralIdempotent D = fromBlocks 0 0 0 1 := by
    rw [drazinSpectralIdempotent_def, hDd, show D = fromBlocks ((3 : ℂ) • (1 : ℂ →L[ℂ] ℂ)) 0 0 0
      from rfl, fromBlocks_mul, ← fromBlocks_one, fromBlocks_sub]
    refine _root_.ContinuousLinearMap.ext fun ⟨y₁, y₂⟩ ↦ Prod.ext ?_ ?_ <;> simp [← mul_def]
  have hDC : (drazinSpectralIdempotent D).comp C = 0 := by
    rw [hPD]
    exact _root_.ContinuousLinearMap.ext fun z ↦ Prod.ext (by simp [C]) (by simp [C])
  have hM_grp := isGroupInvertible_fromBlocks_lower hA_grp.1 hD_grp hDC
  have hM_nsing : ¬ IsUnit (fromBlocks A (0 : ℂ × ℂ →L[ℂ] ℂ) C D) :=
    not_isUnit_of_apply_eq_zero (fromBlocks A (0 : ℂ × ℂ →L[ℂ] ℂ) C D)
      (v := (0, (0, 1))) (by simp) (by simp [A, C, D])
  have hPA : drazinSpectralIdempotent A = 0 := by
    rw [drazinSpectralIdempotent_def, hA_grp.2]
    exact _root_.ContinuousLinearMap.ext fun z ↦ by simp [A]
  have hM_inv : drazinInverse (fromBlocks A (0 : ℂ × ℂ →L[ℂ] ℂ) C D) =
      fromBlocks ((2 : ℂ)⁻¹ • (1 : ℂ →L[ℂ] ℂ)) 0 (-((6 : ℂ)⁻¹ • inl ℂ ℂ ℂ))
        (fromBlocks ((3 : ℂ)⁻¹ • (1 : ℂ →L[ℂ] ℂ)) 0 0 0) := by
    rw [drazinInverse_fromBlocks_lower hA_grp.1 hD_grp hDC, hA_grp.2, hDd, hPA, fromBlocks_eq_iff]
    refine ⟨rfl, rfl, _root_.ContinuousLinearMap.ext fun z ↦ Prod.ext ?_ ?_, rfl⟩
    · simp only [add_apply, neg_apply, comp_apply, fromBlocks_apply, inl_apply, smul_apply,
        C, zero_apply, add_zero, smul_eq_mul, Prod.fst_add, Prod.fst_neg]
      norm_num; ring
    · simp [C]
  exact ⟨A, C, D, hA_ne, hC_ne, hD_ne, hD_nsing, hA_grp.1, hD_grp, hDC, hM_grp, hM_nsing, hM_inv⟩

/-- Concrete non-degenerate heterogeneous Banach-space witness on `ℂ × (ℂ × ℂ)` (`X = ℂ`,
`Y = ℂ × ℂ`) for the anti-diagonal block group-inverse theorem: `B` and `C` are nonzero,
`C.comp B` is singular, `fromBlocks 0 B C 0` is group invertible, and its exact `drazinInverse`
matches `drazinInverse_fromBlocks_antiDiag`. -/
theorem exists_fromBlocks_antiDiag_complexProd :
    ∃ (B : ℂ × ℂ →L[ℂ] ℂ) (C : ℂ →L[ℂ] ℂ × ℂ),
      B ≠ 0 ∧ C ≠ 0 ∧ ¬ IsUnit (C.comp B) ∧
        _root_.IsGroupInvertible (B.comp C) ∧
        (drazinSpectralIdempotent (B.comp C)).comp B = 0 ∧
        C.comp (drazinSpectralIdempotent (B.comp C)) = 0 ∧
        _root_.IsGroupInvertible (fromBlocks (0 : ℂ →L[ℂ] ℂ) B C (0 : ℂ × ℂ →L[ℂ] ℂ × ℂ)) ∧
        drazinInverse (fromBlocks (0 : ℂ →L[ℂ] ℂ) B C (0 : ℂ × ℂ →L[ℂ] ℂ × ℂ)) =
          fromBlocks 0 (fst ℂ ℂ ℂ) ((2 : ℂ)⁻¹ • inl ℂ ℂ ℂ) 0 := by
  let B : ℂ × ℂ →L[ℂ] ℂ := (2 : ℂ) • fst ℂ ℂ ℂ
  let C : ℂ →L[ℂ] ℂ × ℂ := inl ℂ ℂ ℂ
  have hB_ne : B ≠ 0 := fun h0 ↦ by simpa [B] using DFunLike.congr_fun h0 (1, 0)
  have hC_ne : C ≠ 0 := fun h0 ↦ by simpa [C] using DFunLike.congr_fun h0 1
  have hCB_nsing : ¬ IsUnit (C.comp B) :=
    not_isUnit_of_apply_eq_zero (C.comp B) (v := (0, 1)) (by simp) (by simp [B, C])
  have hBC_eq : B.comp C = (2 : ℂ) • (1 : ℂ →L[ℂ] ℂ) :=
    _root_.ContinuousLinearMap.ext fun z ↦ by simp [B, C]
  have h2 := isGroupInvertible_smul_one_complex (a := (2 : ℂ)) (by norm_num)
  have hBC_grp : _root_.IsGroupInvertible (B.comp C) := by rw [hBC_eq]; exact h2.1
  have hPBC : drazinSpectralIdempotent (B.comp C) = 0 := by
    rw [hBC_eq, drazinSpectralIdempotent_def, h2.2]
    exact _root_.ContinuousLinearMap.ext fun z ↦ by simp
  have hB_idem : (drazinSpectralIdempotent (B.comp C)).comp B = 0 := by rw [hPBC, zero_comp]
  have hC_idem : C.comp (drazinSpectralIdempotent (B.comp C)) = 0 := by rw [hPBC, comp_zero]
  have hM_grp := isGroupInvertible_fromBlocks_antiDiag hBC_grp.isDrazinInvertible hB_idem hC_idem
  have hCB_eq : C.comp B = fromBlocks ((2 : ℂ) • (1 : ℂ →L[ℂ] ℂ)) 0 0 0 :=
    _root_.ContinuousLinearMap.ext fun ⟨y₁, y₂⟩ ↦ Prod.ext (by simp [B, C]) (by simp [B, C])
  have hCB_inv : drazinInverse (C.comp B) = fromBlocks ((2 : ℂ)⁻¹ • (1 : ℂ →L[ℂ] ℂ)) 0 0 0 := by
    rw [hCB_eq, drazinInverse_fromBlocks_diag h2.1.isDrazinInvertible
      isGroupInvertible_zero.isDrazinInvertible, h2.2, drazinInverse_zero]
  have hM_inv : drazinInverse (fromBlocks (0 : ℂ →L[ℂ] ℂ) B C (0 : ℂ × ℂ →L[ℂ] ℂ × ℂ)) =
      fromBlocks 0 (fst ℂ ℂ ℂ) ((2 : ℂ)⁻¹ • inl ℂ ℂ ℂ) 0 := by
    rw [drazinInverse_fromBlocks_antiDiag, hBC_eq, h2.2, hCB_inv, fromBlocks_eq_iff]
    refine ⟨rfl, _root_.ContinuousLinearMap.ext fun ⟨y₁, y₂⟩ ↦ ?_,
      _root_.ContinuousLinearMap.ext fun z ↦ Prod.ext ?_ ?_, rfl⟩
    · simp [B]
    · simp [C]
    · simp [C]
  exact ⟨B, C, hB_ne, hC_ne, hCB_nsing, hBC_grp, hB_idem, hC_idem, hM_grp, hM_inv⟩

/-- Concrete non-degenerate heterogeneous Banach-space witness on `(ℂ × ℂ) × (ℂ × (ℂ × ℂ))`
(`X = ℂ × ℂ`, `Y = ℂ × (ℂ × ℂ)`) where `A`, `B`, `C`, `D` are all nonzero, `A`, `D`, `B.comp C`,
and `C.comp B` are all singular, all four dual block-operator group-inverse hypothesis bundles
hold simultaneously (with `c = 2 ≠ 0`), `fromBlocks A B C D` is group invertible and singular,
and its exact `drazinInverse` matches all four dual theorems. -/
theorem exists_fromBlocks_dual_nonzero_complexProd :
    ∃ (A : ℂ × ℂ →L[ℂ] ℂ × ℂ) (B : ℂ × (ℂ × ℂ) →L[ℂ] ℂ × ℂ)
      (C : ℂ × ℂ →L[ℂ] ℂ × (ℂ × ℂ)) (D : ℂ × (ℂ × ℂ) →L[ℂ] ℂ × (ℂ × ℂ)),
      A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ D ≠ 0 ∧
        ¬ IsUnit A ∧ ¬ IsUnit D ∧ ¬ IsUnit (B.comp C) ∧ ¬ IsUnit (C.comp B) ∧
        _root_.IsGroupInvertible A ∧ _root_.IsGroupInvertible D ∧
        _root_.IsGroupInvertible (B.comp C) ∧
        A.comp B = 0 ∧ B.comp D = 0 ∧ C.comp A = 0 ∧ D.comp C = 0 ∧
        D.comp C = (2 : ℂ) • (C.comp A) ∧ A.comp B = (2 : ℂ) • (B.comp D) ∧
        B.comp (drazinSpectralIdempotent (C.comp B)) = 0 ∧
        C.comp (drazinSpectralIdempotent (B.comp C)) = 0 ∧
        (drazinSpectralIdempotent (B.comp C)).comp B = 0 ∧
        (drazinSpectralIdempotent (C.comp B)).comp C = 0 ∧
        _root_.IsGroupInvertible (fromBlocks A B C D) ∧
        ¬ IsUnit (fromBlocks A B C D) ∧
        drazinInverse (fromBlocks A B C D) =
          fromBlocks (fromBlocks ((2 : ℂ)⁻¹ • (1 : ℂ →L[ℂ] ℂ)) 0 0 0) ((5 : ℂ)⁻¹ • B)
            ((5 : ℂ)⁻¹ • C) (fromBlocks 0 0 0 (fromBlocks 0 0 0 ((3 : ℂ)⁻¹ • (1 : ℂ →L[ℂ] ℂ))))
    := by
  let A : ℂ × ℂ →L[ℂ] ℂ × ℂ := fromBlocks ((2 : ℂ) • (1 : ℂ →L[ℂ] ℂ)) 0 0 0
  let B : ℂ × (ℂ × ℂ) →L[ℂ] ℂ × ℂ :=
    fromBlocks (0 : ℂ →L[ℂ] ℂ) (0 : ℂ × ℂ →L[ℂ] ℂ) (1 : ℂ →L[ℂ] ℂ) (fst ℂ ℂ ℂ)
  let C : ℂ × ℂ →L[ℂ] ℂ × (ℂ × ℂ) :=
    fromBlocks (0 : ℂ →L[ℂ] ℂ) ((5 : ℂ) • (1 : ℂ →L[ℂ] ℂ)) (0 : ℂ →L[ℂ] ℂ × ℂ) 0
  let D : ℂ × (ℂ × ℂ) →L[ℂ] ℂ × (ℂ × ℂ) :=
    fromBlocks 0 0 0 (fromBlocks 0 0 0 ((3 : ℂ) • (1 : ℂ →L[ℂ] ℂ)))
  have hA_ne : A ≠ 0 := fun h0 ↦ by simpa [A] using DFunLike.congr_fun h0 (1, 0)
  have hB_ne : B ≠ 0 := fun h0 ↦ by simpa [B] using DFunLike.congr_fun h0 (1, (0, 0))
  have hC_ne : C ≠ 0 := fun h0 ↦ by simpa [C] using DFunLike.congr_fun h0 (0, 1)
  have hD_ne : D ≠ 0 := fun h0 ↦ by simpa [D] using DFunLike.congr_fun h0 (0, (0, 1))
  have hA_nsing : ¬ IsUnit A :=
    not_isUnit_of_apply_eq_zero A (v := (0, 1)) (by simp) (by simp [A])
  have hD_nsing : ¬ IsUnit D :=
    not_isUnit_of_apply_eq_zero D (v := (1, (0, 0))) (by simp) (by simp [D])
  have hBC_eq : B.comp C = fromBlocks 0 0 0 ((5 : ℂ) • (1 : ℂ →L[ℂ] ℂ)) :=
    _root_.ContinuousLinearMap.ext fun ⟨x₁, x₂⟩ ↦ Prod.ext (by simp [B, C]) (by simp [B, C])
  have hBC_nsing : ¬ IsUnit (B.comp C) :=
    not_isUnit_of_apply_eq_zero (B.comp C) (v := (1, 0)) (by simp) (by simp [hBC_eq])
  have hCB_nsing : ¬ IsUnit (C.comp B) :=
    not_isUnit_of_apply_eq_zero (C.comp B) (v := (0, (0, 1))) (by simp) (by simp [B, C])
  have h2 := isGroupInvertible_smul_one_complex (a := (2 : ℂ)) (by norm_num)
  have h3 := isGroupInvertible_smul_one_complex (a := (3 : ℂ)) (by norm_num)
  have h5 := isGroupInvertible_smul_one_complex (a := (5 : ℂ)) (by norm_num)
  have hA_grp : _root_.IsGroupInvertible A :=
    isGroupInvertible_fromBlocks_diag_iff.mpr ⟨h2.1, isGroupInvertible_zero⟩
  have hD_grp : _root_.IsGroupInvertible D :=
    isGroupInvertible_fromBlocks_diag_iff.mpr ⟨isGroupInvertible_zero,
      isGroupInvertible_fromBlocks_diag_iff.mpr ⟨isGroupInvertible_zero, h3.1⟩⟩
  have hBC_grp : _root_.IsGroupInvertible (B.comp C) := by
    rw [hBC_eq]
    exact isGroupInvertible_fromBlocks_diag_iff.mpr ⟨isGroupInvertible_zero, h5.1⟩
  have hAB : A.comp B = 0 :=
    _root_.ContinuousLinearMap.ext fun ⟨y₁, ⟨y₂, y₃⟩⟩ ↦ Prod.ext (by simp [A, B]) (by simp [A, B])
  have hBD : B.comp D = 0 :=
    _root_.ContinuousLinearMap.ext fun ⟨y₁, ⟨y₂, y₃⟩⟩ ↦ Prod.ext (by simp [B, D]) (by simp [B, D])
  have hCA : C.comp A = 0 :=
    _root_.ContinuousLinearMap.ext fun ⟨x₁, x₂⟩ ↦ Prod.ext (by simp [C, A]) (by simp [C, A])
  have hDC : D.comp C = 0 :=
    _root_.ContinuousLinearMap.ext fun ⟨x₁, x₂⟩ ↦ Prod.ext (by simp [D, C]) (by simp [D, C])
  have hDC_smul : D.comp C = (2 : ℂ) • (C.comp A) := by
    rw [hDC, hCA]
    exact _root_.ContinuousLinearMap.ext fun _ ↦ by simp
  have hAB_smul : A.comp B = (2 : ℂ) • (B.comp D) := by
    rw [hAB, hBD]
    exact _root_.ContinuousLinearMap.ext fun _ ↦ by simp
  have hBC_inv : drazinInverse (B.comp C) = fromBlocks 0 0 0 ((5 : ℂ)⁻¹ • (1 : ℂ →L[ℂ] ℂ)) := by
    rw [hBC_eq, drazinInverse_fromBlocks_diag isGroupInvertible_zero.isDrazinInvertible
      h5.1.isDrazinInvertible, drazinInverse_zero, h5.2]
  have hPBC : drazinSpectralIdempotent (B.comp C) = fromBlocks 1 0 0 0 := by
    rw [drazinSpectralIdempotent_def, hBC_inv, hBC_eq, fromBlocks_mul, ← fromBlocks_one,
      fromBlocks_sub]
    refine _root_.ContinuousLinearMap.ext fun ⟨x₁, x₂⟩ ↦ Prod.ext ?_ ?_ <;> simp [← mul_def]
  have hPBC_B : (drazinSpectralIdempotent (B.comp C)).comp B = 0 := by
    rw [hPBC]
    exact _root_.ContinuousLinearMap.ext fun ⟨y₁, ⟨y₂, y₃⟩⟩ ↦ Prod.ext (by simp [B]) (by simp [B])
  have hC_PBC : C.comp (drazinSpectralIdempotent (B.comp C)) = 0 := by
    rw [hPBC]
    exact _root_.ContinuousLinearMap.ext fun ⟨x₁, x₂⟩ ↦ Prod.ext (by simp [C]) (by simp [C])
  have hB_PCB : B.comp (drazinSpectralIdempotent (C.comp B)) = 0 :=
    (comp_drazinSpectralIdempotent_comp_swap B C).trans hPBC_B
  have hPCB_C : (drazinSpectralIdempotent (C.comp B)).comp C = 0 :=
    (drazinSpectralIdempotent_comp_swap_comp B C).trans hC_PBC
  have hM_grp := isGroupInvertible_fromBlocks_of_upper_zero_smul_of_comp_idem (c := (2 : ℂ))
    (by norm_num) hA_grp hD_grp hBC_grp hAB hBD hB_PCB hC_PBC hDC_smul
  have hM_nsing : ¬ IsUnit (fromBlocks A B C D) :=
    not_isUnit_of_apply_eq_zero (fromBlocks A B C D)
      (v := ((0, 0), (1, (-1, 0)))) (by simp) (by simp [A, B, C, D])
  have hM_inv : drazinInverse (fromBlocks A B C D) =
      fromBlocks (fromBlocks ((2 : ℂ)⁻¹ • (1 : ℂ →L[ℂ] ℂ)) 0 0 0) ((5 : ℂ)⁻¹ • B)
        ((5 : ℂ)⁻¹ • C) (fromBlocks 0 0 0 (fromBlocks 0 0 0 ((3 : ℂ)⁻¹ • (1 : ℂ →L[ℂ] ℂ)))) := by
    rw [drazinInverse_fromBlocks_of_upper_zero_smul_of_comp_idem (c := (2 : ℂ)) (by norm_num)
      hA_grp hD_grp hBC_grp hAB hBD hB_PCB hC_PBC hDC_smul]
    have hAd : drazinInverse A = fromBlocks ((2 : ℂ)⁻¹ • (1 : ℂ →L[ℂ] ℂ)) 0 0 0 := by
      rw [show A = fromBlocks ((2 : ℂ) • (1 : ℂ →L[ℂ] ℂ)) 0 0 0 from rfl,
        drazinInverse_fromBlocks_diag h2.1.isDrazinInvertible
          isGroupInvertible_zero.isDrazinInvertible, h2.2, drazinInverse_zero]
    have hDd : drazinInverse D =
        fromBlocks 0 0 0 (fromBlocks 0 0 0 ((3 : ℂ)⁻¹ • (1 : ℂ →L[ℂ] ℂ))) := by
      rw [show D = fromBlocks 0 0 0 (fromBlocks 0 0 0 ((3 : ℂ) • (1 : ℂ →L[ℂ] ℂ))) from rfl,
        drazinInverse_fromBlocks_diag isGroupInvertible_zero.isDrazinInvertible
          (isGroupInvertible_fromBlocks_diag_iff.mpr ⟨isGroupInvertible_zero,
            h3.1⟩).isDrazinInvertible,
        drazinInverse_zero, drazinInverse_fromBlocks_diag isGroupInvertible_zero.isDrazinInvertible
          h3.1.isDrazinInvertible, drazinInverse_zero, h3.2]
    have hB_inv : B.comp (drazinInverse (C.comp B)) = (5 : ℂ)⁻¹ • B := by
      rw [comp_drazinInverse_comp_swap, hBC_inv]
      exact _root_.ContinuousLinearMap.ext fun ⟨y₁, ⟨y₂, y₃⟩⟩ ↦ Prod.ext (by simp [B]) (by simp [B])
    have hC_inv : C.comp (drazinInverse (B.comp C)) = (5 : ℂ)⁻¹ • C := by
      rw [hBC_inv]
      exact _root_.ContinuousLinearMap.ext fun ⟨x₁, x₂⟩ ↦ Prod.ext (by simp [C]) (by simp [C])
    rw [hAd, hDd, hB_inv, hC_inv]
  exact ⟨A, B, C, D, hA_ne, hB_ne, hC_ne, hD_ne, hA_nsing, hD_nsing, hBC_nsing, hCB_nsing,
    hA_grp, hD_grp, hBC_grp, hAB, hBD, hCA, hDC, hDC_smul, hAB_smul, hB_PCB, hC_PBC, hPBC_B,
    hPCB_C, hM_grp, hM_nsing, hM_inv⟩

end Witnesses

end PaperLib.ContinuousLinearMap
