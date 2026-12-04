module

public import PaperLib.NumericalAnalysis.FiniteElement.DualPrimal
public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialTrace

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Unsymmetric Elemental Static Condensation, Sparsity Preservation, and Cut-Polyhedron Consistency

This module develops algebraic, assembly, and geometric consistency infrastructure for unsymmetric
element-level static condensation of enriched finite element spaces on cut polyhedra:

1. **Unsymmetric $2 \times 2$ block systems, static condensation, and decondensation**:
   Given elemental stiffness $K$, coupling $B$, interface consistency $D$, and enrichment blocks
   $K_{\mathrm{enr}}, D_{\mathrm{enr}}$, we define `enrichedBlockMatrix`, the unsymmetric Schur
   complement `condensedStiffness`, `condensedRhs`, and `recoverEnrichedDof`. When
   $K_{\mathrm{enr}} - D_{\mathrm{enr}}$ is invertible, we prove
   `enrichedBlockMatrix_mulVec_iff_condensed`, `enrichedBlockMatrix_mulVec_zero_iff_condensed`,
   `isUnit_enrichedBlockMatrix_iff`, `det_enrichedBlockMatrix`, and the scalar
   ($\kappa = \mathrm{Unit}$) reduction `scalarCondensedStiffness`, `scalarRecoverEnrichedDof`, and
   `scalarCondensedStiffness_mulVec_zero_iff`.
2. **Global assembly and sparsity-graph preservation**:
   Using connectivity-indexed elemental scatter-add `assembleElementMatrix`, we prove linearity,
   transposition, gathered bilinear energy decomposition
   (`dotProduct_assembleElementMatrix_mulVec`), and zero-entry preservation
   `assembleElementMatrix_eq_zero_of_not_coincident` and
   `assembleElementMatrix_scalarCondensedStiffness_eq_zero_of_not_coincident`.
3. **Polyhedral interface Gauss--Green consistency**:
   For two bounded open convex polyhedra $\Omega^+, \Omega^- \subset \mathbb{R}^d$ sharing an
   interface facet $\Gamma$ with opposite outward normals $\nu^- = -\nu^+$, we prove
   `cutPolyhedron_flux_jump_identity`, `cutPolyhedron_flux_balance`,
   `setIntegral_cutPolyhedron_grad_inner_sub_boundary`, and a 2D cut-unit-square witness
   (`cutSquarePlusNormals`, `cutSquareMinusNormals`, `cutSquare_flux_balance_witness`) allowing
   tangential flux jumps.
4. **Concrete $3 \times 3$ cut-triangle witness and unstabilized ($D = 0$) counterexample**:
   An explicit $3 \times 3$ cut-triangle witness verifying
   $k_{\mathrm{enr}} - d_{\mathrm{enr}} \ne 0$, agreement between the $4 \times 4$ block system and
   scalar static condensation, vanishing enrichment recovery on linear fields under
   $(b - d) \cdot u = 0$, and spurious excitation for $D = 0$.

## Main declarations

* **Unsymmetric block condensation**: `FiniteElement.enrichedBlockMatrix`,
  `FiniteElement.enrichedBlockMatrix_def`, `FiniteElement.enrichedBlockMatrix_apply_inl_inl`,
  `FiniteElement.enrichedBlockMatrix_apply_inl_inr`,
  `FiniteElement.enrichedBlockMatrix_apply_inr_inl`,
  `FiniteElement.enrichedBlockMatrix_apply_inr_inr`, `FiniteElement.enrichedBlockMatrix_mulVec`,
  `FiniteElement.condensedStiffness`, `FiniteElement.condensedStiffness_def`,
  `FiniteElement.condensedStiffness_mulVec`, `FiniteElement.condensedRhs`,
  `FiniteElement.condensedRhs_def`, `FiniteElement.recoverEnrichedDof`,
  `FiniteElement.recoverEnrichedDof_def`, `FiniteElement.enrichedBlockMatrix_mulVec_iff_condensed`,
  `FiniteElement.enrichedBlockMatrix_mulVec_zero_iff_condensed`,
  `FiniteElement.isUnit_enrichedBlockMatrix_iff`, `FiniteElement.det_enrichedBlockMatrix`.
* **Scalar enrichment**: `FiniteElement.scalarCondensedStiffness`,
  `FiniteElement.scalarCondensedStiffness_def`, `FiniteElement.scalarCondensedStiffness_apply`,
  `FiniteElement.scalarCondensedStiffness_mulVec`, `FiniteElement.scalarRecoverEnrichedDof`,
  `FiniteElement.scalarRecoverEnrichedDof_def`,
  `FiniteElement.scalarCondensedStiffness_mulVec_zero_iff`,
  `FiniteElement.condensedStiffness_unit_eq_scalarCondensedStiffness`,
  `FiniteElement.scalarRecoverEnrichedDof_eq_recoverEnrichedDof`.
* **Global assembly & sparsity**: `FiniteElement.assembleElementMatrix`,
  `FiniteElement.assembleElementMatrix_def`, `FiniteElement.assembleElementMatrix_apply`,
  `FiniteElement.assembleElementMatrix_add`, `FiniteElement.assembleElementMatrix_sub`,
  `FiniteElement.assembleElementMatrix_smul`, `FiniteElement.assembleElementMatrix_transpose`,
  `FiniteElement.dotProduct_assembleElementMatrix_mulVec`,
  `FiniteElement.assembleElementMatrix_eq_zero_of_not_coincident`,
  `FiniteElement.assembleElementMatrix_condensedStiffness_eq_zero_of_not_coincident`,
  `FiniteElement.assembleElementMatrix_scalarCondensedStiffness_eq_zero_of_not_coincident`.
* **Polyhedral interface consistency**: `FiniteElement.cutPolyhedron_flux_jump_identity`,
  `FiniteElement.cutPolyhedron_flux_balance`,
  `FiniteElement.setIntegral_cutPolyhedron_grad_inner_sub_boundary`,
  `FiniteElement.cutSquarePlusNormals`, `FiniteElement.cutSquareMinusNormals`,
  `FiniteElement.cutSquare_flux_balance_witness`.
* **Concrete $3 \times 3$ cut-element witnesses**: `FiniteElement.cutTriangleStiffness`,
  `FiniteElement.cutTriangleCoupling`, `FiniteElement.cutTriangleConsistency`,
  `FiniteElement.cutTriangle_enr_diff_ne_zero`, `FiniteElement.cutTriangle_block_iff_condensed`,
  `FiniteElement.cutTriangle_linear_consistency_witness`,
  `FiniteElement.cutTriangle_unstabilized_counterexample`,
  `FiniteElement.cutTriangle_sparsity_witness`.
-/

@[expose] public section

namespace FiniteElement

open Bornology Filter Function Matrix MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

/-! ### 1. Unsymmetric $2 \times 2$ Block Systems, Static Condensation, and Decondensation -/

section UnsymmetricStaticCondensation

section BlockDefs

variable {ι κ : Type*}

/-- The unsymmetric $2 \times 2$ elemental block matrix
`fromBlocks K B (Bᵀ - D) (KEnr - DEnr)` coupling standard DOFs `ι` and enriched DOFs `κ`. -/
def enrichedBlockMatrix (K : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (D : Matrix κ ι ℝ)
    (KEnr DEnr : Matrix κ κ ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  Matrix.fromBlocks K B (Bᵀ - D) (KEnr - DEnr)

/-- Definitional unfolding of `FiniteElement.enrichedBlockMatrix`. -/
theorem enrichedBlockMatrix_def (K : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (D : Matrix κ ι ℝ)
    (KEnr DEnr : Matrix κ κ ℝ) :
    enrichedBlockMatrix K B D KEnr DEnr = Matrix.fromBlocks K B (Bᵀ - D) (KEnr - DEnr) := rfl

@[simp, grind =]
theorem enrichedBlockMatrix_apply_inl_inl (K : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (D : Matrix κ ι ℝ)
    (KEnr DEnr : Matrix κ κ ℝ) (i j : ι) :
    enrichedBlockMatrix K B D KEnr DEnr (Sum.inl i) (Sum.inl j) = K i j := rfl

@[simp, grind =]
theorem enrichedBlockMatrix_apply_inl_inr (K : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (D : Matrix κ ι ℝ)
    (KEnr DEnr : Matrix κ κ ℝ) (i : ι) (k : κ) :
    enrichedBlockMatrix K B D KEnr DEnr (Sum.inl i) (Sum.inr k) = B i k := rfl

@[simp, grind =]
theorem enrichedBlockMatrix_apply_inr_inl (K : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (D : Matrix κ ι ℝ)
    (KEnr DEnr : Matrix κ κ ℝ) (k : κ) (i : ι) :
    enrichedBlockMatrix K B D KEnr DEnr (Sum.inr k) (Sum.inl i) = B i k - D k i := rfl

@[simp, grind =]
theorem enrichedBlockMatrix_apply_inr_inr (K : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (D : Matrix κ ι ℝ)
    (KEnr DEnr : Matrix κ κ ℝ) (k l : κ) :
    enrichedBlockMatrix K B D KEnr DEnr (Sum.inr k) (Sum.inr l) = KEnr k l - DEnr k l := rfl

/-- Block matrix-vector product of `FiniteElement.enrichedBlockMatrix` with `Sum.elim u uEnr`. -/
theorem enrichedBlockMatrix_mulVec [Fintype ι] [Fintype κ]
    (K : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (D : Matrix κ ι ℝ)
    (KEnr DEnr : Matrix κ κ ℝ) (u : ι → ℝ) (uEnr : κ → ℝ) :
    enrichedBlockMatrix K B D KEnr DEnr *ᵥ Sum.elim u uEnr =
      Sum.elim (K *ᵥ u + B *ᵥ uEnr) ((Bᵀ - D) *ᵥ u + (KEnr - DEnr) *ᵥ uEnr) := by
  rw [enrichedBlockMatrix_def, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]

/-- The unsymmetric statically condensed elemental stiffness matrix
`K - B * (KEnr - DEnr)⁻¹ * (Bᵀ - D)`. -/
noncomputable def condensedStiffness [Fintype κ] [DecidableEq κ]
    (K : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (D : Matrix κ ι ℝ)
    (KEnr DEnr : Matrix κ κ ℝ) : Matrix ι ι ℝ :=
  K - B * (KEnr - DEnr)⁻¹ * (Bᵀ - D)

/-- Definitional unfolding of `FiniteElement.condensedStiffness`. -/
theorem condensedStiffness_def [Fintype κ] [DecidableEq κ]
    (K : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (D : Matrix κ ι ℝ)
    (KEnr DEnr : Matrix κ κ ℝ) :
    condensedStiffness K B D KEnr DEnr = K - B * (KEnr - DEnr)⁻¹ * (Bᵀ - D) := rfl

/-- Action of `FiniteElement.condensedStiffness` on a standard DOF vector `u`. -/
theorem condensedStiffness_mulVec [Fintype ι] [Fintype κ] [DecidableEq κ]
    (K : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (D : Matrix κ ι ℝ)
    (KEnr DEnr : Matrix κ κ ℝ) (u : ι → ℝ) :
    condensedStiffness K B D KEnr DEnr *ᵥ u =
      K *ᵥ u - B *ᵥ ((KEnr - DEnr)⁻¹ *ᵥ ((Bᵀ - D) *ᵥ u)) := by
  rw [condensedStiffness_def, sub_mulVec, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]

/-- The statically condensed elemental load vector `f - B *ᵥ ((KEnr - DEnr)⁻¹ *ᵥ fEnr)`. -/
noncomputable def condensedRhs [Fintype κ] [DecidableEq κ]
    (B : Matrix ι κ ℝ) (KEnr DEnr : Matrix κ κ ℝ) (f : ι → ℝ) (fEnr : κ → ℝ) : ι → ℝ :=
  f - B *ᵥ ((KEnr - DEnr)⁻¹ *ᵥ fEnr)

/-- Definitional unfolding of `FiniteElement.condensedRhs`. -/
theorem condensedRhs_def [Fintype κ] [DecidableEq κ]
    (B : Matrix ι κ ℝ) (KEnr DEnr : Matrix κ κ ℝ) (f : ι → ℝ) (fEnr : κ → ℝ) :
    condensedRhs B KEnr DEnr f fEnr = f - B *ᵥ ((KEnr - DEnr)⁻¹ *ᵥ fEnr) := rfl

@[simp]
theorem condensedRhs_zero [Fintype κ] [DecidableEq κ]
    (B : Matrix ι κ ℝ) (KEnr DEnr : Matrix κ κ ℝ) :
    condensedRhs B KEnr DEnr 0 0 = 0 := by simp [condensedRhs_def]

/-- Element-level decondensation map `(KEnr - DEnr)⁻¹ *ᵥ (fEnr - (Bᵀ - D) *ᵥ u)` recovering the
enriched DOFs from the standard DOFs `u`. -/
noncomputable def recoverEnrichedDof [Fintype ι] [Fintype κ] [DecidableEq κ]
    (B : Matrix ι κ ℝ) (D : Matrix κ ι ℝ) (KEnr DEnr : Matrix κ κ ℝ)
    (fEnr : κ → ℝ) (u : ι → ℝ) : κ → ℝ :=
  (KEnr - DEnr)⁻¹ *ᵥ (fEnr - (Bᵀ - D) *ᵥ u)

/-- Definitional unfolding of `FiniteElement.recoverEnrichedDof`. -/
theorem recoverEnrichedDof_def [Fintype ι] [Fintype κ] [DecidableEq κ]
    (B : Matrix ι κ ℝ) (D : Matrix κ ι ℝ) (KEnr DEnr : Matrix κ κ ℝ)
    (fEnr : κ → ℝ) (u : ι → ℝ) :
    recoverEnrichedDof B D KEnr DEnr fEnr u = (KEnr - DEnr)⁻¹ *ᵥ (fEnr - (Bᵀ - D) *ᵥ u) := rfl

@[simp]
theorem recoverEnrichedDof_zero [Fintype ι] [Fintype κ] [DecidableEq κ]
    (B : Matrix ι κ ℝ) (D : Matrix κ ι ℝ) (KEnr DEnr : Matrix κ κ ℝ) :
    recoverEnrichedDof B D KEnr DEnr 0 0 = 0 := by simp [recoverEnrichedDof_def]

end BlockDefs

section BlockEquiv

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- **Unsymmetric $2 \times 2$ block static condensation and decondensation equivalence**: when
`KEnr - DEnr` is invertible,
`enrichedBlockMatrix K B D KEnr DEnr *ᵥ Sum.elim u uEnr = Sum.elim f fEnr` holds if and only if
`condensedStiffness K B D KEnr DEnr *ᵥ u = condensedRhs B KEnr DEnr f fEnr` and
`uEnr = recoverEnrichedDof B D KEnr DEnr fEnr u`. -/
theorem enrichedBlockMatrix_mulVec_iff_condensed
    (K : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (D : Matrix κ ι ℝ)
    (KEnr DEnr : Matrix κ κ ℝ) (hUnit : IsUnit (KEnr - DEnr))
    (u : ι → ℝ) (uEnr : κ → ℝ) (f : ι → ℝ) (fEnr : κ → ℝ) :
    enrichedBlockMatrix K B D KEnr DEnr *ᵥ Sum.elim u uEnr = Sum.elim f fEnr ↔
      condensedStiffness K B D KEnr DEnr *ᵥ u = condensedRhs B KEnr DEnr f fEnr ∧
        uEnr = recoverEnrichedDof B D KEnr DEnr fEnr u := by
  have hdet : IsUnit (KEnr - DEnr).det := (Matrix.isUnit_iff_isUnit_det _).mp hUnit
  have hInvMul : (KEnr - DEnr)⁻¹ * (KEnr - DEnr) = 1 := Matrix.nonsing_inv_mul _ hdet
  have hMulInv : (KEnr - DEnr) * (KEnr - DEnr)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hrow : enrichedBlockMatrix K B D KEnr DEnr *ᵥ Sum.elim u uEnr = Sum.elim f fEnr ↔
      K *ᵥ u + B *ᵥ uEnr = f ∧ (Bᵀ - D) *ᵥ u + (KEnr - DEnr) *ᵥ uEnr = fEnr := by
    rw [enrichedBlockMatrix_mulVec]
    exact ⟨fun h ↦ ⟨congrArg (· ∘ Sum.inl) h, congrArg (· ∘ Sum.inr) h⟩,
      fun ⟨h1, h2⟩ ↦ by ext (i | k) <;> simp [h1, h2]⟩
  rw [hrow, condensedStiffness_mulVec, condensedRhs_def, recoverEnrichedDof_def]
  constructor
  · rintro ⟨h1, h2⟩
    have huEnr : uEnr = (KEnr - DEnr)⁻¹ *ᵥ (fEnr - (Bᵀ - D) *ᵥ u) := by
      rw [← eq_sub_of_add_eq' h2, mulVec_mulVec, hInvMul, one_mulVec]
    refine ⟨?_, huEnr⟩
    rw [huEnr, mulVec_sub, mulVec_sub] at h1
    rw [← h1]; abel
  · rintro ⟨hCond, huEnr⟩
    refine ⟨?_, ?_⟩
    · rw [huEnr, mulVec_sub, mulVec_sub]
      calc K *ᵥ u + (B *ᵥ ((KEnr - DEnr)⁻¹ *ᵥ fEnr) -
            B *ᵥ ((KEnr - DEnr)⁻¹ *ᵥ ((Bᵀ - D) *ᵥ u)))
          = (K *ᵥ u - B *ᵥ ((KEnr - DEnr)⁻¹ *ᵥ ((Bᵀ - D) *ᵥ u))) +
              B *ᵥ ((KEnr - DEnr)⁻¹ *ᵥ fEnr) := by abel
        _ = (f - B *ᵥ ((KEnr - DEnr)⁻¹ *ᵥ fEnr)) + B *ᵥ ((KEnr - DEnr)⁻¹ *ᵥ fEnr) := by rw [hCond]
        _ = f := sub_add_cancel _ _
    · rw [huEnr, mulVec_mulVec, hMulInv, one_mulVec, add_sub_cancel]

/-- Homogeneous specialization of `FiniteElement.enrichedBlockMatrix_mulVec_iff_condensed` for
vanishing elemental load vectors (`f = 0`, `fEnr = 0`). -/
theorem enrichedBlockMatrix_mulVec_zero_iff_condensed
    (K : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (D : Matrix κ ι ℝ)
    (KEnr DEnr : Matrix κ κ ℝ) (hUnit : IsUnit (KEnr - DEnr))
    (u : ι → ℝ) (uEnr : κ → ℝ) :
    enrichedBlockMatrix K B D KEnr DEnr *ᵥ Sum.elim u uEnr = 0 ↔
      condensedStiffness K B D KEnr DEnr *ᵥ u = 0 ∧
        uEnr = -((KEnr - DEnr)⁻¹ *ᵥ ((Bᵀ - D) *ᵥ u)) := by
  have h := enrichedBlockMatrix_mulVec_iff_condensed K B D KEnr DEnr hUnit u uEnr 0 0
  have hElim : Sum.elim (0 : ι → ℝ) (0 : κ → ℝ) = 0 := by ext (i | k) <;> rfl
  have hRec : recoverEnrichedDof B D KEnr DEnr 0 u = -((KEnr - DEnr)⁻¹ *ᵥ ((Bᵀ - D) *ᵥ u)) := by
    rw [recoverEnrichedDof_def, zero_sub, mulVec_neg]
  simpa only [hElim, condensedRhs_zero, hRec] using h

/-- Block invertibility of `FiniteElement.enrichedBlockMatrix` reduces to invertibility of
`FiniteElement.condensedStiffness` whenever `KEnr - DEnr` is invertible. -/
theorem isUnit_enrichedBlockMatrix_iff [DecidableEq ι]
    (K : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (D : Matrix κ ι ℝ)
    (KEnr DEnr : Matrix κ κ ℝ) (hUnit : IsUnit (KEnr - DEnr)) :
    IsUnit (enrichedBlockMatrix K B D KEnr DEnr) ↔
      IsUnit (condensedStiffness K B D KEnr DEnr) := by
  let _ : Invertible (KEnr - DEnr) := hUnit.invertible
  simpa only [enrichedBlockMatrix_def, condensedStiffness_def, invOf_eq_nonsing_inv] using
    (isUnit_fromBlocks_iff_of_invertible₂₂ (A := K) (B := B) (C := Bᵀ - D) (D := KEnr - DEnr))

/-- Schur determinant factorization of `FiniteElement.enrichedBlockMatrix` around an invertible
enrichment block `KEnr - DEnr`. -/
theorem det_enrichedBlockMatrix [DecidableEq ι]
    (K : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (D : Matrix κ ι ℝ)
    (KEnr DEnr : Matrix κ κ ℝ) (hUnit : IsUnit (KEnr - DEnr)) :
    (enrichedBlockMatrix K B D KEnr DEnr).det =
      (KEnr - DEnr).det * (condensedStiffness K B D KEnr DEnr).det := by
  let _ : Invertible (KEnr - DEnr) := hUnit.invertible
  simpa only [enrichedBlockMatrix_def, condensedStiffness_def, invOf_eq_nonsing_inv] using
    (det_fromBlocks₂₂ K B (Bᵀ - D) (KEnr - DEnr))

end BlockEquiv

section ScalarEnrichment

variable {ι : Type*}

/-- Single-scalar-enrichment ($\kappa = \mathrm{Unit}$) statically condensed stiffness matrix
`K - (kEnr - dEnr)⁻¹ • vecMulVec b (b - d)`. -/
noncomputable def scalarCondensedStiffness (K : Matrix ι ι ℝ) (b d : ι → ℝ)
    (kEnr dEnr : ℝ) : Matrix ι ι ℝ :=
  K - (kEnr - dEnr)⁻¹ • Matrix.vecMulVec b (b - d)

/-- Definitional unfolding of `FiniteElement.scalarCondensedStiffness`. -/
theorem scalarCondensedStiffness_def (K : Matrix ι ι ℝ) (b d : ι → ℝ) (kEnr dEnr : ℝ) :
    scalarCondensedStiffness K b d kEnr dEnr = K - (kEnr - dEnr)⁻¹ • Matrix.vecMulVec b (b - d) :=
  rfl

@[simp, grind =]
theorem scalarCondensedStiffness_apply (K : Matrix ι ι ℝ) (b d : ι → ℝ) (kEnr dEnr : ℝ) (i j : ι) :
    scalarCondensedStiffness K b d kEnr dEnr i j =
      K i j - (kEnr - dEnr)⁻¹ * (b i * (b j - d j)) := by
  simp [scalarCondensedStiffness_def, vecMulVec_apply]

private lemma vecMulVec_mulVec_eq_dotProduct_smul [Fintype ι] (b v u : ι → ℝ) :
    Matrix.vecMulVec b v *ᵥ u = dotProduct v u • b := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Matrix-vector action of `FiniteElement.scalarCondensedStiffness`. -/
theorem scalarCondensedStiffness_mulVec [Fintype ι] (K : Matrix ι ι ℝ) (b d : ι → ℝ)
    (kEnr dEnr : ℝ) (u : ι → ℝ) :
    scalarCondensedStiffness K b d kEnr dEnr *ᵥ u =
      K *ᵥ u - ((kEnr - dEnr)⁻¹ * dotProduct (b - d) u) • b := by
  rw [scalarCondensedStiffness_def, sub_mulVec, smul_mulVec,
    vecMulVec_mulVec_eq_dotProduct_smul, smul_smul]

/-- Single-scalar-enrichment ($\kappa = \mathrm{Unit}$) recovery formula
`-(kEnr - dEnr)⁻¹ * dotProduct (b - d) u` for the enriched DOF from `u` under zero enriched load. -/
noncomputable def scalarRecoverEnrichedDof [Fintype ι] (b d : ι → ℝ)
    (kEnr dEnr : ℝ) (u : ι → ℝ) : ℝ :=
  -(kEnr - dEnr)⁻¹ * dotProduct (b - d) u

/-- Definitional unfolding of `FiniteElement.scalarRecoverEnrichedDof`. -/
theorem scalarRecoverEnrichedDof_def [Fintype ι] (b d : ι → ℝ) (kEnr dEnr : ℝ) (u : ι → ℝ) :
    scalarRecoverEnrichedDof b d kEnr dEnr u = -(kEnr - dEnr)⁻¹ * dotProduct (b - d) u := rfl

@[simp]
theorem scalarRecoverEnrichedDof_zero [Fintype ι] (b d : ι → ℝ) (kEnr dEnr : ℝ) :
    scalarRecoverEnrichedDof b d kEnr dEnr 0 = 0 := by simp [scalarRecoverEnrichedDof_def]

private lemma unit_sub_matrix_inv (kEnr dEnr : ℝ) :
    ((Matrix.of fun (_ _ : Unit) ↦ kEnr) - (Matrix.of fun (_ _ : Unit) ↦ dEnr))⁻¹ =
      Matrix.of fun (_ _ : Unit) ↦ (kEnr - dEnr)⁻¹ := by
  by_cases h : kEnr - dEnr = 0
  · have h0 : (Matrix.of fun (_ _ : Unit) ↦ kEnr) - (Matrix.of fun (_ _ : Unit) ↦ dEnr) = 0 := by
      ext u v; simp [h]
    rw [h0, Matrix.inv_zero]; ext u v; simp [h]
  · refine Matrix.inv_eq_left_inv ?_; ext u v; simp [Matrix.mul_apply, inv_mul_cancel₀ h]

/-- Identification of `FiniteElement.condensedStiffness` on $\kappa = \mathrm{Unit}$ with
`FiniteElement.scalarCondensedStiffness`. -/
theorem condensedStiffness_unit_eq_scalarCondensedStiffness (K : Matrix ι ι ℝ) (b d : ι → ℝ)
    (kEnr dEnr : ℝ) :
    condensedStiffness K (Matrix.of fun i (_ : Unit) ↦ b i) (Matrix.of fun (_ : Unit) j ↦ d j)
        (Matrix.of fun (_ _ : Unit) ↦ kEnr) (Matrix.of fun (_ _ : Unit) ↦ dEnr) =
      scalarCondensedStiffness K b d kEnr dEnr := by
  rw [condensedStiffness_def, unit_sub_matrix_inv]
  ext i j; simp [Matrix.mul_apply, scalarCondensedStiffness_apply]; ring

/-- Identification of `FiniteElement.recoverEnrichedDof` on $\kappa = \mathrm{Unit}$ (with zero
enriched load) with `FiniteElement.scalarRecoverEnrichedDof`. -/
theorem scalarRecoverEnrichedDof_eq_recoverEnrichedDof [Fintype ι] (b d : ι → ℝ)
    (kEnr dEnr : ℝ) (u : ι → ℝ) :
    scalarRecoverEnrichedDof b d kEnr dEnr u =
      recoverEnrichedDof (Matrix.of fun i (_ : Unit) ↦ b i) (Matrix.of fun (_ : Unit) j ↦ d j)
        (Matrix.of fun (_ _ : Unit) ↦ kEnr) (Matrix.of fun (_ _ : Unit) ↦ dEnr) 0 u () := by
  rw [recoverEnrichedDof_def, unit_sub_matrix_inv]
  simp only [mulVec, dotProduct, Fintype.univ_punit, Finset.sum_singleton, Matrix.sub_apply,
    Matrix.transpose_apply, of_apply, Pi.zero_apply, zero_sub, Pi.sub_apply, sub_mul, mul_neg,
    neg_mul, scalarRecoverEnrichedDof_def]

/-- **Single-scalar-enrichment static condensation equivalence**: when `kEnr - dEnr ≠ 0`,
`(K *ᵥ u + uStar • b = 0 ∧ dotProduct (b - d) u + (kEnr - dEnr) * uStar = 0)` holds if and only
if `scalarCondensedStiffness K b d kEnr dEnr *ᵥ u = 0` and
`uStar = scalarRecoverEnrichedDof b d kEnr dEnr u`. -/
theorem scalarCondensedStiffness_mulVec_zero_iff [Fintype ι] (K : Matrix ι ι ℝ) (b d : ι → ℝ)
    (kEnr dEnr : ℝ) (hkd : kEnr - dEnr ≠ 0) (u : ι → ℝ) (uStar : ℝ) :
    (K *ᵥ u + uStar • b = 0 ∧ dotProduct (b - d) u + (kEnr - dEnr) * uStar = 0) ↔
      (scalarCondensedStiffness K b d kEnr dEnr *ᵥ u = 0 ∧
        uStar = scalarRecoverEnrichedDof b d kEnr dEnr u) := by
  rw [scalarCondensedStiffness_mulVec, scalarRecoverEnrichedDof_def]
  have hEquiv : dotProduct (b - d) u + (kEnr - dEnr) * uStar = 0 ↔
      uStar = -(kEnr - dEnr)⁻¹ * dotProduct (b - d) u := by
    constructor
    · intro h
      have hmul : (kEnr - dEnr) * uStar = -dotProduct (b - d) u := eq_neg_of_add_eq_zero_right h
      rw [← one_mul uStar, ← inv_mul_cancel₀ hkd, mul_assoc, hmul, mul_neg, neg_mul]
    · intro h
      rw [h, neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ hkd, one_mul, add_neg_cancel]
  rw [hEquiv]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by rwa [h2, neg_mul, neg_smul, ← sub_eq_add_neg] at h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by rwa [h2, neg_mul, neg_smul, ← sub_eq_add_neg], h2⟩

end ScalarEnrichment

end UnsymmetricStaticCondensation

/-! ### 2. Global Assembly and Sparsity-Graph Preservation -/

section GlobalAssembly

/-- Connectivity-based global finite element matrix assembly over `E` elements with `m` local DOFs
per element and `N` global DOFs. -/
def assembleElementMatrix {E : Type*} [Fintype E] (N m : ℕ)
    (conn : E → Fin m → Fin N) (Ke : E → Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  ∑ e : E, Matrix.of fun I J ↦
    ∑ a : Fin m, ∑ b : Fin m, if conn e a = I ∧ conn e b = J then Ke e a b else 0

/-- Definitional unfolding of `FiniteElement.assembleElementMatrix`. -/
theorem assembleElementMatrix_def {E : Type*} [Fintype E] (N m : ℕ)
    (conn : E → Fin m → Fin N) (Ke : E → Matrix (Fin m) (Fin m) ℝ) :
    assembleElementMatrix N m conn Ke =
      ∑ e : E, Matrix.of fun I J ↦
        ∑ a : Fin m, ∑ b : Fin m, if conn e a = I ∧ conn e b = J then Ke e a b else 0 := rfl

/-- Entrywise evaluation of `FiniteElement.assembleElementMatrix`. -/
@[simp, grind =]
theorem assembleElementMatrix_apply {E : Type*} [Fintype E] (N m : ℕ)
    (conn : E → Fin m → Fin N) (Ke : E → Matrix (Fin m) (Fin m) ℝ) (I J : Fin N) :
    assembleElementMatrix N m conn Ke I J =
      ∑ e : E, ∑ a : Fin m, ∑ b : Fin m, if conn e a = I ∧ conn e b = J then Ke e a b else 0 := by
  rw [assembleElementMatrix_def, Matrix.sum_apply]; rfl

@[simp]
theorem assembleElementMatrix_zero {E : Type*} [Fintype E] (N m : ℕ)
    (conn : E → Fin m → Fin N) : assembleElementMatrix N m conn 0 = 0 := by ext I J; simp

theorem assembleElementMatrix_add {E : Type*} [Fintype E] (N m : ℕ)
    (conn : E → Fin m → Fin N) (Ke₁ Ke₂ : E → Matrix (Fin m) (Fin m) ℝ) :
    assembleElementMatrix N m conn (Ke₁ + Ke₂) =
      assembleElementMatrix N m conn Ke₁ + assembleElementMatrix N m conn Ke₂ := by
  ext I J
  simp only [assembleElementMatrix_apply, Matrix.add_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun a _ ↦
    Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs <;> ring

theorem assembleElementMatrix_sub {E : Type*} [Fintype E] (N m : ℕ)
    (conn : E → Fin m → Fin N) (Ke₁ Ke₂ : E → Matrix (Fin m) (Fin m) ℝ) :
    assembleElementMatrix N m conn (Ke₁ - Ke₂) =
      assembleElementMatrix N m conn Ke₁ - assembleElementMatrix N m conn Ke₂ := by
  ext I J
  simp only [assembleElementMatrix_apply, Matrix.sub_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun a _ ↦
    Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs <;> ring

theorem assembleElementMatrix_smul {E : Type*} [Fintype E] (N m : ℕ)
    (conn : E → Fin m → Fin N) (c : ℝ) (Ke : E → Matrix (Fin m) (Fin m) ℝ) :
    assembleElementMatrix N m conn (c • Ke) = c • assembleElementMatrix N m conn Ke := by
  ext I J
  simp only [assembleElementMatrix_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun a _ ↦
    Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs <;> ring

/-- Transposition commutes with `FiniteElement.assembleElementMatrix`. -/
theorem assembleElementMatrix_transpose {E : Type*} [Fintype E] (N m : ℕ)
    (conn : E → Fin m → Fin N) (Ke : E → Matrix (Fin m) (Fin m) ℝ) :
    (assembleElementMatrix N m conn Ke)ᵀ =
      assembleElementMatrix N m conn (fun e ↦ (Ke e)ᵀ) := by
  ext I J
  simp only [Matrix.transpose_apply, assembleElementMatrix_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases h1 : conn e a = I <;> by_cases h2 : conn e b = J <;> simp [h1, h2]

/-- Global bilinear pairing `v ⬝ᵥ (assembleElementMatrix N m conn Ke *ᵥ u)` equals the sum of
elemental bilinear pairings with gathered local DOF vectors. -/
theorem dotProduct_assembleElementMatrix_mulVec {E : Type*} [Fintype E] (N m : ℕ)
    (conn : E → Fin m → Fin N) (Ke : E → Matrix (Fin m) (Fin m) ℝ) (v u : Fin N → ℝ) :
    dotProduct v (assembleElementMatrix N m conn Ke *ᵥ u) =
      ∑ e : E, dotProduct (fun a ↦ v (conn e a)) (Ke e *ᵥ fun b ↦ u (conn e b)) := by
  simp only [dotProduct, mulVec, assembleElementMatrix_apply]
  have hRow : ∀ I : Fin N, v I * ∑ J : Fin N, (∑ e : E, ∑ a : Fin m, ∑ b : Fin m,
      if conn e a = I ∧ conn e b = J then Ke e a b else 0) * u J =
      ∑ e : E, ∑ a : Fin m, ∑ b : Fin m,
        if conn e a = I then v (conn e a) * (Ke e a b * u (conn e b)) else 0 := by
    intro I
    have hJ : ∀ e a b,
        (∑ J : Fin N, (if conn e a = I ∧ conn e b = J then Ke e a b else 0) * u J) =
        if conn e a = I then Ke e a b * u (conn e b) else 0 := fun e a b ↦ by
      by_cases hI : conn e a = I <;> simp [hI]
    calc v I * ∑ J : Fin N, (∑ e : E, ∑ a : Fin m, ∑ b : Fin m,
          if conn e a = I ∧ conn e b = J then Ke e a b else 0) * u J
        = v I * ∑ J : Fin N, ∑ e : E, ∑ a : Fin m, ∑ b : Fin m,
            (if conn e a = I ∧ conn e b = J then Ke e a b else 0) * u J := by
          simp_rw [Finset.sum_mul]
      _ = v I * ∑ e : E, ∑ a : Fin m, ∑ b : Fin m,
            if conn e a = I then Ke e a b * u (conn e b) else 0 := by
          congr 1
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ hJ e a b
      _ = ∑ e : E, ∑ a : Fin m, ∑ b : Fin m,
            if conn e a = I then v (conn e a) * (Ke e a b * u (conn e b)) else 0 := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun a _ ↦
            Finset.sum_congr rfl fun b _ ↦ by by_cases hI : conn e a = I <;> simp [hI]
  simp_rw [hRow]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]; simp [Finset.mul_sum]

/-- **Sparsity-graph preservation**: if global DOFs `I` and `J` never co-occur in any element's
local connectivity image, then the `(I, J)` entry of `FiniteElement.assembleElementMatrix` is zero
for any family of elemental matrices `Ke`. -/
theorem assembleElementMatrix_eq_zero_of_not_coincident {E : Type*} [Fintype E]
    (N m : ℕ) (conn : E → Fin m → Fin N) (Ke : E → Matrix (Fin m) (Fin m) ℝ)
    {I J : Fin N} (h : ∀ e : E, ∀ a b : Fin m, ¬ (conn e a = I ∧ conn e b = J)) :
    assembleElementMatrix N m conn Ke I J = 0 := by
  rw [assembleElementMatrix_apply]
  refine Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun a _ ↦
    Finset.sum_eq_zero fun b _ ↦ by simp [h e a b]

/-- Replacing elemental matrices `Ke e` by unsymmetric condensed elemental matrices
`condensedStiffness (Ke e) (Be e) (De e) (KEnr e) (DEnr e)` preserves every zero entry of the
global sparsity graph. -/
theorem assembleElementMatrix_condensedStiffness_eq_zero_of_not_coincident
    {E : Type*} [Fintype E] {κ : Type*} [Fintype κ] [DecidableEq κ] (N m : ℕ)
    (conn : E → Fin m → Fin N) (Ke : E → Matrix (Fin m) (Fin m) ℝ)
    (Be : E → Matrix (Fin m) κ ℝ) (De : E → Matrix κ (Fin m) ℝ)
    (KEnr DEnr : E → Matrix κ κ ℝ)
    {I J : Fin N} (h : ∀ e : E, ∀ a b : Fin m, ¬ (conn e a = I ∧ conn e b = J)) :
    assembleElementMatrix N m conn
      (fun e ↦ condensedStiffness (Ke e) (Be e) (De e) (KEnr e) (DEnr e)) I J = 0 :=
  assembleElementMatrix_eq_zero_of_not_coincident N m conn _ h

/-- Replacing elemental matrices `Ke e` by scalar-enrichment condensed elemental matrices
`scalarCondensedStiffness (Ke e) (be e) (de e) (kEnr e) (dEnr e)` preserves both the global
matrix dimension `N × N` and every zero entry of the global sparsity graph. -/
theorem assembleElementMatrix_scalarCondensedStiffness_eq_zero_of_not_coincident
    {E : Type*} [Fintype E] (N m : ℕ)
    (conn : E → Fin m → Fin N) (Ke : E → Matrix (Fin m) (Fin m) ℝ)
    (be de : E → Fin m → ℝ) (kEnr dEnr : E → ℝ)
    {I J : Fin N} (h : ∀ e : E, ∀ a b : Fin m, ¬ (conn e a = I ∧ conn e b = J)) :
    assembleElementMatrix N m conn
      (fun e ↦ scalarCondensedStiffness (Ke e) (be e) (de e) (kEnr e) (dEnr e)) I J = 0 :=
  assembleElementMatrix_eq_zero_of_not_coincident N m conn _ h

end GlobalAssembly

/-! ### 3. Polyhedral Interface Gauss–Green Consistency Identity -/

section PolyhedralInterfaceConsistency

private lemma setIntegral_openPolyhedron_fderiv_split_facet
    {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ν : ι → EuclideanSpace ℝ (Fin d)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : IsBounded (TauCeti.openPolyhedron ν c)) (i₀ : ι)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ContDiff ℝ 1 w) (q : EuclideanSpace ℝ (Fin d)) :
    ∫ x in TauCeti.openPolyhedron ν c, fderiv ℝ w x q =
      ⟪q, ν i₀⟫ * (∫ x in TauCeti.polyhedronFacet ν c i₀, w x ∂μHE[d - 1]) +
        ∑ i ∈ Finset.univ.erase i₀,
          ⟪q, ν i⟫ * ∫ x in TauCeti.polyhedronFacet ν c i, w x ∂μHE[d - 1] := by
  have hgg := TauCeti.setIntegral_openPolyhedron_fderiv_apply hν hdist c hbdd hw q
  rw [finrank_euclideanSpace_fin] at hgg
  rw [hgg, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]

/-- **Two-subdomain polyhedral Gauss--Green flux-jump identity**: on two bounded open convex
polyhedra sharing an interface facet `Γ = polyhedronFacet νPlus cPlus iPlus =
polyhedronFacet νMinus cMinus iMinus` with opposite unit outer normals
`νMinus iMinus = -νPlus iPlus`, the sum of bulk directional integrals equals the interface
flux-jump integral plus the exterior boundary facet integrals. -/
theorem cutPolyhedron_flux_jump_identity {d : ℕ} {ιPlus ιMinus : Type*}
    [Fintype ιPlus] [Fintype ιMinus] [DecidableEq ιPlus] [DecidableEq ιMinus]
    {νPlus : ιPlus → EuclideanSpace ℝ (Fin d)} (hνPlus : ∀ i, ‖νPlus i‖ = 1)
    (hdistPlus : Pairwise fun i j ↦ νPlus i ≠ νPlus j) (cPlus : ιPlus → ℝ)
    (hbddPlus : IsBounded (TauCeti.openPolyhedron νPlus cPlus))
    {νMinus : ιMinus → EuclideanSpace ℝ (Fin d)} (hνMinus : ∀ j, ‖νMinus j‖ = 1)
    (hdistMinus : Pairwise fun i j ↦ νMinus i ≠ νMinus j) (cMinus : ιMinus → ℝ)
    (hbddMinus : IsBounded (TauCeti.openPolyhedron νMinus cMinus)) (iPlus : ιPlus) (iMinus : ιMinus)
    (hFacet :
      TauCeti.polyhedronFacet νPlus cPlus iPlus = TauCeti.polyhedronFacet νMinus cMinus iMinus)
    (hNormal : νMinus iMinus = -νPlus iPlus) {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ContDiff ℝ 1 w) (qPlus qMinus : EuclideanSpace ℝ (Fin d)) :
    (∫ x in TauCeti.openPolyhedron νPlus cPlus, fderiv ℝ w x qPlus) +
        (∫ x in TauCeti.openPolyhedron νMinus cMinus, fderiv ℝ w x qMinus) =
      ⟪qPlus - qMinus, νPlus iPlus⟫ *
          (∫ x in TauCeti.polyhedronFacet νPlus cPlus iPlus, w x ∂μHE[d - 1]) +
        (∑ i ∈ Finset.univ.erase iPlus, ⟪qPlus, νPlus i⟫ *
          ∫ x in TauCeti.polyhedronFacet νPlus cPlus i, w x ∂μHE[d - 1]) +
        (∑ j ∈ Finset.univ.erase iMinus, ⟪qMinus, νMinus j⟫ *
          ∫ x in TauCeti.polyhedronFacet νMinus cMinus j, w x ∂μHE[d - 1]) := by
  have hP := setIntegral_openPolyhedron_fderiv_split_facet
    hνPlus hdistPlus cPlus hbddPlus iPlus hw qPlus
  have hM := setIntegral_openPolyhedron_fderiv_split_facet
    hνMinus hdistMinus cMinus hbddMinus iMinus hw qMinus
  rw [hP, hM, ← hFacet, hNormal, inner_neg_right, inner_sub_left]; ring

/-- **Polyhedral interface Gauss--Green flux-balance consistency identity**: when the normal flux
jump across the shared interface facet vanishes (`⟪qPlus, νPlus iPlus⟫ = ⟪qMinus, νPlus iPlus⟫`),
the interface facet integrals cancel identically and the sum of the two bulk directional integrals
reduces to the exterior boundary facet integrals. -/
theorem cutPolyhedron_flux_balance {d : ℕ} {ιPlus ιMinus : Type*}
    [Fintype ιPlus] [Fintype ιMinus] [DecidableEq ιPlus] [DecidableEq ιMinus]
    {νPlus : ιPlus → EuclideanSpace ℝ (Fin d)} (hνPlus : ∀ i, ‖νPlus i‖ = 1)
    (hdistPlus : Pairwise fun i j ↦ νPlus i ≠ νPlus j) (cPlus : ιPlus → ℝ)
    (hbddPlus : IsBounded (TauCeti.openPolyhedron νPlus cPlus))
    {νMinus : ιMinus → EuclideanSpace ℝ (Fin d)} (hνMinus : ∀ j, ‖νMinus j‖ = 1)
    (hdistMinus : Pairwise fun i j ↦ νMinus i ≠ νMinus j) (cMinus : ιMinus → ℝ)
    (hbddMinus : IsBounded (TauCeti.openPolyhedron νMinus cMinus)) (iPlus : ιPlus) (iMinus : ιMinus)
    (hFacet :
      TauCeti.polyhedronFacet νPlus cPlus iPlus = TauCeti.polyhedronFacet νMinus cMinus iMinus)
    (hNormal : νMinus iMinus = -νPlus iPlus) {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ContDiff ℝ 1 w) {qPlus qMinus : EuclideanSpace ℝ (Fin d)}
    (hFlux : ⟪qPlus, νPlus iPlus⟫ = ⟪qMinus, νPlus iPlus⟫) :
    (∫ x in TauCeti.openPolyhedron νPlus cPlus, fderiv ℝ w x qPlus) +
        (∫ x in TauCeti.openPolyhedron νMinus cMinus, fderiv ℝ w x qMinus) =
      (∑ i ∈ Finset.univ.erase iPlus, ⟪qPlus, νPlus i⟫ *
          ∫ x in TauCeti.polyhedronFacet νPlus cPlus i, w x ∂μHE[d - 1]) +
        (∑ j ∈ Finset.univ.erase iMinus, ⟪qMinus, νMinus j⟫ *
          ∫ x in TauCeti.polyhedronFacet νMinus cMinus j, w x ∂μHE[d - 1]) := by
  rw [cutPolyhedron_flux_jump_identity hνPlus hdistPlus cPlus hbddPlus hνMinus hdistMinus cMinus
    hbddMinus iPlus iMinus hFacet hNormal hw qPlus qMinus, inner_sub_left, hFlux, sub_self,
    zero_mul, zero_add]

/-- Gradient inner-product formulation of `FiniteElement.cutPolyhedron_flux_balance`. -/
theorem setIntegral_cutPolyhedron_grad_inner_sub_boundary {d : ℕ} {ιPlus ιMinus : Type*}
    [Fintype ιPlus] [Fintype ιMinus] [DecidableEq ιPlus] [DecidableEq ιMinus]
    {νPlus : ιPlus → EuclideanSpace ℝ (Fin d)} (hνPlus : ∀ i, ‖νPlus i‖ = 1)
    (hdistPlus : Pairwise fun i j ↦ νPlus i ≠ νPlus j) (cPlus : ιPlus → ℝ)
    (hbddPlus : IsBounded (TauCeti.openPolyhedron νPlus cPlus))
    {νMinus : ιMinus → EuclideanSpace ℝ (Fin d)} (hνMinus : ∀ j, ‖νMinus j‖ = 1)
    (hdistMinus : Pairwise fun i j ↦ νMinus i ≠ νMinus j) (cMinus : ιMinus → ℝ)
    (hbddMinus : IsBounded (TauCeti.openPolyhedron νMinus cMinus)) (iPlus : ιPlus) (iMinus : ιMinus)
    (hFacet :
      TauCeti.polyhedronFacet νPlus cPlus iPlus = TauCeti.polyhedronFacet νMinus cMinus iMinus)
    (hNormal : νMinus iMinus = -νPlus iPlus) {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ContDiff ℝ 1 w) {qPlus qMinus : EuclideanSpace ℝ (Fin d)}
    (hFlux : ⟪qPlus, νPlus iPlus⟫ = ⟪qMinus, νPlus iPlus⟫) :
    (∫ x in TauCeti.openPolyhedron νPlus cPlus, ⟪∇ w x, qPlus⟫) +
        (∫ x in TauCeti.openPolyhedron νMinus cMinus, ⟪∇ w x, qMinus⟫) =
      (∑ i ∈ Finset.univ.erase iPlus, ⟪qPlus, νPlus i⟫ *
          ∫ x in TauCeti.polyhedronFacet νPlus cPlus i, w x ∂μHE[d - 1]) +
        (∑ j ∈ Finset.univ.erase iMinus, ⟪qMinus, νMinus j⟫ *
          ∫ x in TauCeti.polyhedronFacet νMinus cMinus j, w x ∂μHE[d - 1]) := by
  have hgrad : ∀ (q : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)),
      ⟪∇ w x, q⟫ = fderiv ℝ w x q := fun q x ↦ by
    have hdv : HasFDerivAt w (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (∇ w x)) x :=
      (hw.differentiable one_ne_zero x).hasGradientAt.hasFDerivAt
    rw [hdv.fderiv, InnerProductSpace.toDual_apply_apply]
  simp_rw [hgrad]
  exact cutPolyhedron_flux_balance hνPlus hdistPlus cPlus hbddPlus hνMinus hdistMinus cMinus
    hbddMinus iPlus iMinus hFacet hNormal hw hFlux

/-- Unit outer normals for the left cut rectangle `(0, 1/2) × (0, 1) ⊂ ℝ²`. -/
noncomputable def cutSquarePlusNormals (i : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun k ↦ ((![ ![1, 0], ![-1, 0], ![0, 1], ![0, -1] ] : Fin 4 → Fin 2 → ℤ) i k : ℝ))

/-- Facet thresholds for the left cut rectangle `(0, 1/2) × (0, 1) ⊂ ℝ²`. -/
noncomputable def cutSquarePlusThresholds : Fin 4 → ℝ := ![1 / 2, 0, 1, 0]

/-- Unit outer normals for the right cut rectangle `(1/2, 1) × (0, 1) ⊂ ℝ²`. -/
noncomputable def cutSquareMinusNormals (j : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun k ↦ ((![ ![-1, 0], ![1, 0], ![0, 1], ![0, -1] ] : Fin 4 → Fin 2 → ℤ) j k : ℝ))

/-- Facet thresholds for the right cut rectangle `(1/2, 1) × (0, 1) ⊂ ℝ²`. -/
noncomputable def cutSquareMinusThresholds : Fin 4 → ℝ := ![-(1 / 2), 1, 1, 0]

private lemma pairwise_ne_int_dir (d : Fin 4 → Fin 2 → ℤ) (hd : ∀ a b : Fin 4, a ≠ b → d a ≠ d b) :
    Pairwise fun i j : Fin 4 ↦
      (WithLp.toLp 2 (fun k ↦ (d i k : ℝ)) : EuclideanSpace ℝ (Fin 2)) ≠
        WithLp.toLp 2 (fun k ↦ (d j k : ℝ)) := by
  intro i j hij hEq
  obtain ⟨k, hk⟩ := Function.ne_iff.mp (hd i j hij)
  exact hk (Int.cast_injective (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v k) hEq))

private lemma inner_euclidean2 (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma forall_fin_four {P : Fin 4 → Prop} :
    (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma isBounded_of_coord_bounds {s : Set (EuclideanSpace ℝ (Fin 2))}
    (hs : ∀ x ∈ s, |x 0| ≤ 1 ∧ |x 1| ≤ 1) : IsBounded s := by
  refine isBounded_iff_forall_norm_le.mpr ⟨2, fun x hx ↦ ?_⟩
  rcases hs x hx with ⟨h0, h1⟩
  rw [EuclideanSpace.norm_eq]
  calc √(∑ i : Fin 2, ‖x i‖ ^ 2)
      = √(|x 0| ^ 2 + |x 1| ^ 2) := by simp [Fin.sum_univ_two, Real.norm_eq_abs]
    _ ≤ √(1 ^ 2 + 1 ^ 2) := by gcongr
    _ ≤ 2 := by norm_num

/-- **2D cut-unit-square flux-balance witness**: splitting `(0, 1)²` along `x₀ = 1/2` into
`(0, 1/2) × (0, 1)` and `(1/2, 1) × (0, 1)` yields opposite interface outer normals and exact
interface flux cancellation for any fluxes `(qPlus, qMinus)` with continuous normal component
`qPlus 0 = qMinus 0` (allowing arbitrary tangential flux jump `qPlus 1 ≠ qMinus 1`). -/
theorem cutSquare_flux_balance_witness
    {w : EuclideanSpace ℝ (Fin 2) → ℝ} (hw : ContDiff ℝ 1 w)
    {qPlus qMinus : EuclideanSpace ℝ (Fin 2)} (hq : qPlus 0 = qMinus 0) :
    (∫ x in TauCeti.openPolyhedron cutSquarePlusNormals cutSquarePlusThresholds,
        fderiv ℝ w x qPlus) +
      (∫ x in TauCeti.openPolyhedron cutSquareMinusNormals cutSquareMinusThresholds,
        fderiv ℝ w x qMinus) =
      (∑ i ∈ Finset.univ.erase (0 : Fin 4), ⟪qPlus, cutSquarePlusNormals i⟫ *
          ∫ x in TauCeti.polyhedronFacet cutSquarePlusNormals cutSquarePlusThresholds i,
            w x ∂μHE[2 - 1]) +
        (∑ j ∈ Finset.univ.erase (0 : Fin 4), ⟪qMinus, cutSquareMinusNormals j⟫ *
          ∫ x in TauCeti.polyhedronFacet cutSquareMinusNormals cutSquareMinusThresholds j,
            w x ∂μHE[2 - 1]) := by
  have hνP : ∀ i, ‖cutSquarePlusNormals i‖ = 1 := fun i ↦ by
    rw [EuclideanSpace.norm_eq]; fin_cases i <;> simp [cutSquarePlusNormals, Fin.sum_univ_two]
  have hνM : ∀ j, ‖cutSquareMinusNormals j‖ = 1 := fun j ↦ by
    rw [EuclideanSpace.norm_eq]; fin_cases j <;> simp [cutSquareMinusNormals, Fin.sum_univ_two]
  have hmemP : ∀ x, x ∈ TauCeti.openPolyhedron cutSquarePlusNormals cutSquarePlusThresholds ↔
      (0 < x 0 ∧ x 0 < 1 / 2) ∧ (0 < x 1 ∧ x 1 < 1) := fun x ↦ by
    rw [TauCeti.mem_openPolyhedron_iff, forall_fin_four]
    simp [inner_euclidean2, cutSquarePlusNormals, cutSquarePlusThresholds]; tauto
  have hmemM : ∀ x, x ∈ TauCeti.openPolyhedron cutSquareMinusNormals cutSquareMinusThresholds ↔
      (1 / 2 < x 0 ∧ x 0 < 1) ∧ (0 < x 1 ∧ x 1 < 1) := fun x ↦ by
    rw [TauCeti.mem_openPolyhedron_iff, forall_fin_four]
    simp [inner_euclidean2, cutSquareMinusNormals, cutSquareMinusThresholds]; tauto
  have hnePlus : (TauCeti.openPolyhedron cutSquarePlusNormals cutSquarePlusThresholds).Nonempty :=
    ⟨WithLp.toLp 2 ![1 / 4, 1 / 2], by rw [hmemP]; norm_num⟩
  have hneMinus :
      (TauCeti.openPolyhedron cutSquareMinusNormals cutSquareMinusThresholds).Nonempty :=
    ⟨WithLp.toLp 2 ![3 / 4, 1 / 2], by rw [hmemM]; norm_num⟩
  have hbddPlus : IsBounded (TauCeti.openPolyhedron cutSquarePlusNormals cutSquarePlusThresholds) :=
    isBounded_of_coord_bounds fun x hx ↦ by
      rw [hmemP] at hx
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hbddMinus :
      IsBounded (TauCeti.openPolyhedron cutSquareMinusNormals cutSquareMinusThresholds) :=
    isBounded_of_coord_bounds fun x hx ↦ by
      rw [hmemM] at hx
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hFacet :
      TauCeti.polyhedronFacet cutSquarePlusNormals cutSquarePlusThresholds 0 =
        TauCeti.polyhedronFacet cutSquareMinusNormals cutSquareMinusThresholds 0 := by
    rw [TauCeti.polyhedronFacet_eq_closedPolyhedron_inter hnePlus,
      TauCeti.polyhedronFacet_eq_closedPolyhedron_inter hneMinus]
    ext x
    simp only [mem_inter_iff]
    have hP : (x ∈ TauCeti.closedPolyhedron cutSquarePlusNormals cutSquarePlusThresholds ∧
        x ∈ TauCeti.polyhedronHyperplane cutSquarePlusNormals cutSquarePlusThresholds 0) ↔
        (x.ofLp 0 ≤ 2⁻¹ ∧ 0 ≤ x.ofLp 0 ∧ x.ofLp 1 ≤ 1 ∧ 0 ≤ x.ofLp 1) ∧ x.ofLp 0 = 2⁻¹ := by
      simp [TauCeti.mem_closedPolyhedron_iff, TauCeti.mem_polyhedronHyperplane_iff,
        forall_fin_four, inner_euclidean2, cutSquarePlusNormals, cutSquarePlusThresholds]
    have hM : (x ∈ TauCeti.closedPolyhedron cutSquareMinusNormals cutSquareMinusThresholds ∧
        x ∈ TauCeti.polyhedronHyperplane cutSquareMinusNormals cutSquareMinusThresholds 0) ↔
        (2⁻¹ ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 1 ∧ x.ofLp 1 ≤ 1 ∧ 0 ≤ x.ofLp 1) ∧
        -x.ofLp 0 = -(2⁻¹ : ℝ) := by
      simp [TauCeti.mem_closedPolyhedron_iff, TauCeti.mem_polyhedronHyperplane_iff,
        forall_fin_four, inner_euclidean2, cutSquareMinusNormals, cutSquareMinusThresholds]
    rw [hP, hM]
    constructor <;> rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩ <;> refine ⟨⟨?_, ?_, h3, h4⟩, ?_⟩ <;> linarith
  have hNormal : cutSquareMinusNormals 0 = -cutSquarePlusNormals 0 := by
    ext k; fin_cases k <;> simp [cutSquarePlusNormals, cutSquareMinusNormals]
  have hFlux : ⟪qPlus, cutSquarePlusNormals 0⟫ = ⟪qMinus, cutSquarePlusNormals 0⟫ := by
    simp [inner_euclidean2, cutSquarePlusNormals, hq]
  exact cutPolyhedron_flux_balance hνP (pairwise_ne_int_dir _ (by decide))
    cutSquarePlusThresholds hbddPlus hνM (pairwise_ne_int_dir _ (by decide))
    cutSquareMinusThresholds hbddMinus 0 0 hFacet hNormal hw hFlux

end PolyhedralInterfaceConsistency

/-! ### 4. Concrete $3 \times 3$ Cut-Element Witness and Unstabilized ($D = 0$) Counterexample -/

section ConcreteCutElementWitness

/-- Standard unit-permittivity $P_1$ stiffness matrix on `refTriangle2D` with vertices `(0, 0)`,
`(1, 0)`, `(0, 1)`. -/
noncomputable def cutTriangleStiffness : Matrix (Fin 3) (Fin 3) ℝ :=
  ![ ![1, -(1 / 2), -(1 / 2)], ![-(1 / 2), 1 / 2, 0], ![-(1 / 2), 0, 1 / 2] ]

/-- Definitional unfolding of `FiniteElement.cutTriangleStiffness`. -/
theorem cutTriangleStiffness_def :
    cutTriangleStiffness =
      ![ ![1, -(1 / 2), -(1 / 2)], ![-(1 / 2), 1 / 2, 0], ![-(1 / 2), 0, 1 / 2] ] := rfl

/-- Exact elemental bulk coupling vector `b` on `refTriangle2D` cut by `dCut = ![1, -1, -1]` with
permittivities `(ε₁, ε₂) = (5, 1)`. -/
noncomputable def cutTriangleCoupling : Fin 3 → ℝ := ![(-1 : ℝ), 1 / 2, 1 / 2]

/-- Definitional unfolding of `FiniteElement.cutTriangleCoupling`. -/
theorem cutTriangleCoupling_def : cutTriangleCoupling = ![(-1 : ℝ), 1 / 2, 1 / 2] := rfl

/-- Exact elemental interface consistency vector `d` on `refTriangle2D` cut by `dCut = ![1, -1, -1]`
with permittivities `(ε₁, ε₂) = (5, 1)`. -/
noncomputable def cutTriangleConsistency : Fin 3 → ℝ := ![(3 : ℝ), -(3 / 2), -(3 / 2)]

/-- Definitional unfolding of `FiniteElement.cutTriangleConsistency`. -/
theorem cutTriangleConsistency_def :
    cutTriangleConsistency = ![(3 : ℝ), -(3 / 2), -(3 / 2)] := rfl

/-- Exact enrichment bulk stiffness `kEnr = 8` on `refTriangle2D` cut by `dCut = ![1, -1, -1]`
with permittivities `(ε₁, ε₂) = (5, 1)`. -/
def cutTriangleEnrStiffness : ℝ := 8

/-- Definitional unfolding of `FiniteElement.cutTriangleEnrStiffness`. -/
theorem cutTriangleEnrStiffness_def : cutTriangleEnrStiffness = 8 := rfl

/-- Exact enrichment interface consistency scalar `dEnr = -4` on `refTriangle2D` cut by
`dCut = ![1, -1, -1]` with permittivities `(ε₁, ε₂) = (5, 1)`. -/
def cutTriangleEnrConsistency : ℝ := -4

/-- Definitional unfolding of `FiniteElement.cutTriangleEnrConsistency`. -/
theorem cutTriangleEnrConsistency_def : cutTriangleEnrConsistency = -4 := rfl

/-- Nodal trace `![1, 4, 4]` of the exact piecewise-affine bimaterial potential
`(L⁺(x, y), L⁻(x, y)) = (1 + x + y, -1 + 5x + 5y)` across `1 - 2x - 2y = 0` for `(5, 1)`. -/
def cutTriangleLinearField : Fin 3 → ℝ := ![(1 : ℝ), 4, 4]

/-- Definitional unfolding of `FiniteElement.cutTriangleLinearField`. -/
theorem cutTriangleLinearField_def : cutTriangleLinearField = ![(1 : ℝ), 4, 4] := rfl

/-- Non-equilibrium nodal field `![0, 3, 3]` exciting the enrichment mode with `uStar = -1`. -/
def cutTriangleNonlinearField : Fin 3 → ℝ := ![(0 : ℝ), 3, 3]

/-- Definitional unfolding of `FiniteElement.cutTriangleNonlinearField`. -/
theorem cutTriangleNonlinearField_def : cutTriangleNonlinearField = ![(0 : ℝ), 3, 3] := rfl

/-- Nondegeneracy of the condensed enrichment denominator `kEnr - dEnr = 12 ≠ 0`. -/
theorem cutTriangle_enr_diff_ne_zero : cutTriangleEnrStiffness - cutTriangleEnrConsistency ≠ 0 := by
  norm_num [cutTriangleEnrStiffness, cutTriangleEnrConsistency]

/-- **Concrete $4 \times 4$ block vs. scalar static condensation witness**: for the non-equilibrium
nodal field `cutTriangleNonlinearField = ![0, 3, 3]` and pure primal load `![-2, 1, 1]` (with zero
enriched load), the $4 \times 4$ `enrichedBlockMatrix` solution with `uStar = -1` agrees identically
with `scalarCondensedStiffness` and `scalarRecoverEnrichedDof`. -/
theorem cutTriangle_block_iff_condensed :
    let B : Matrix (Fin 3) Unit ℝ := Matrix.of fun i (_ : Unit) ↦ cutTriangleCoupling i
    let D : Matrix Unit (Fin 3) ℝ := Matrix.of fun (_ : Unit) j ↦ cutTriangleConsistency j
    let KEnr : Matrix Unit Unit ℝ := Matrix.of fun (_ _ : Unit) ↦ cutTriangleEnrStiffness
    let DEnr : Matrix Unit Unit ℝ := Matrix.of fun (_ _ : Unit) ↦ cutTriangleEnrConsistency
    let f : Fin 3 → ℝ := ![-2, 1, 1]
    enrichedBlockMatrix cutTriangleStiffness B D KEnr DEnr *ᵥ
        Sum.elim cutTriangleNonlinearField (fun _ : Unit ↦ -1) = Sum.elim f 0 ∧
      scalarCondensedStiffness cutTriangleStiffness cutTriangleCoupling cutTriangleConsistency
          cutTriangleEnrStiffness cutTriangleEnrConsistency *ᵥ cutTriangleNonlinearField = f ∧
      scalarRecoverEnrichedDof cutTriangleCoupling cutTriangleConsistency
          cutTriangleEnrStiffness cutTriangleEnrConsistency cutTriangleNonlinearField = -1 := by
  let f : Fin 3 → ℝ := ![-2, 1, 1]
  have h1 : cutTriangleStiffness *ᵥ cutTriangleNonlinearField +
      (-1 : ℝ) • cutTriangleCoupling = f := by
    ext i; fin_cases i <;>
      simp [f, cutTriangleStiffness, cutTriangleNonlinearField, cutTriangleCoupling,
        mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have h2 : dotProduct (cutTriangleCoupling - cutTriangleConsistency) cutTriangleNonlinearField +
      (cutTriangleEnrStiffness - cutTriangleEnrConsistency) * (-1) = 0 := by
    simp [cutTriangleCoupling, cutTriangleConsistency, cutTriangleNonlinearField,
      cutTriangleEnrStiffness, cutTriangleEnrConsistency, dotProduct, Fin.sum_univ_three]; norm_num
  have hdot :
      dotProduct (cutTriangleCoupling - cutTriangleConsistency) cutTriangleNonlinearField = 12 := by
    simp [cutTriangleCoupling, cutTriangleConsistency, cutTriangleNonlinearField, dotProduct,
      Fin.sum_univ_three]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · ext (i | u)
    · have hi := congrFun h1 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul] at hi
      simpa [enrichedBlockMatrix_mulVec, cutTriangleCoupling, mulVec, dotProduct,
        Fin.sum_univ_three] using hi
    · simpa [enrichedBlockMatrix_mulVec, cutTriangleCoupling, cutTriangleConsistency,
        cutTriangleEnrStiffness, cutTriangleEnrConsistency, mulVec, dotProduct,
        Fin.sum_univ_three] using h2
  · rw [scalarCondensedStiffness_mulVec, hdot]
    ext i; fin_cases i <;>
      simp [cutTriangleStiffness, cutTriangleNonlinearField, cutTriangleCoupling,
        cutTriangleEnrStiffness, cutTriangleEnrConsistency, mulVec, dotProduct,
        Fin.sum_univ_three] <;> norm_num
  · rw [scalarRecoverEnrichedDof_def, hdot]
    norm_num [cutTriangleEnrStiffness, cutTriangleEnrConsistency]

/-- **Bimaterial linear patch-test consistency witness**: on the nodal trace `![1, 4, 4]` of the
exact piecewise-affine bimaterial potential `(1 + x + y, -1 + 5x + 5y)`, static condensation
recovers the exact enrichment coefficient `scalarRecoverEnrichedDof = -1` and condensed load
`![-2, 1, 1]`. -/
theorem cutTriangle_linear_consistency_witness :
    dotProduct (cutTriangleCoupling - cutTriangleConsistency) cutTriangleLinearField = 12 ∧
      scalarRecoverEnrichedDof cutTriangleCoupling cutTriangleConsistency
        cutTriangleEnrStiffness cutTriangleEnrConsistency cutTriangleLinearField = -1 ∧
      scalarCondensedStiffness cutTriangleStiffness cutTriangleCoupling cutTriangleConsistency
        cutTriangleEnrStiffness cutTriangleEnrConsistency *ᵥ cutTriangleLinearField =
        ![-2, 1, 1] := by
  have hdot :
      dotProduct (cutTriangleCoupling - cutTriangleConsistency) cutTriangleLinearField = 12 := by
    simp [cutTriangleCoupling, cutTriangleConsistency, cutTriangleLinearField, dotProduct,
      Fin.sum_univ_three]; norm_num
  have hrec : scalarRecoverEnrichedDof cutTriangleCoupling cutTriangleConsistency
      cutTriangleEnrStiffness cutTriangleEnrConsistency cutTriangleLinearField = -1 := by
    rw [scalarRecoverEnrichedDof_def, hdot]
    norm_num [cutTriangleEnrStiffness, cutTriangleEnrConsistency]
  refine ⟨hdot, hrec, ?_⟩
  rw [scalarCondensedStiffness_mulVec, hdot]
  ext i; fin_cases i <;>
    simp [cutTriangleStiffness, cutTriangleLinearField, cutTriangleCoupling,
      cutTriangleEnrStiffness, cutTriangleEnrConsistency, mulVec, dotProduct,
      Fin.sum_univ_three] <;> norm_num

/-- **Unstabilized ($D = 0$) counterexample**: omitting interface consistency (`d = 0`, `dEnr = 0`)
leaves `b ⬝ᵥ u_exact = 3 ≠ 0` on `cutTriangleLinearField`, producing the wrong enrichment
amplitude `scalarRecoverEnrichedDof b 0 kEnr 0 u_exact = -(3 / 8) ≠ -1`. -/
theorem cutTriangle_unstabilized_counterexample :
    dotProduct cutTriangleCoupling cutTriangleLinearField ≠ 0 ∧
      scalarRecoverEnrichedDof cutTriangleCoupling 0 cutTriangleEnrStiffness 0
        cutTriangleLinearField = -(3 / 8) ∧
      scalarRecoverEnrichedDof cutTriangleCoupling 0 cutTriangleEnrStiffness 0
        cutTriangleLinearField ≠ -1 := by
  have hdot : dotProduct cutTriangleCoupling cutTriangleLinearField = 3 := by
    simp [cutTriangleCoupling, cutTriangleLinearField, dotProduct, Fin.sum_univ_three]; norm_num
  have hrec : scalarRecoverEnrichedDof cutTriangleCoupling 0 cutTriangleEnrStiffness 0
      cutTriangleLinearField = -(3 / 8) := by
    simp only [scalarRecoverEnrichedDof_def, sub_zero, hdot]; norm_num [cutTriangleEnrStiffness]
  refine ⟨by rw [hdot]; norm_num, hrec, ?_⟩
  rw [hrec]; norm_num

/-- **Two-triangle sparsity-preservation witness**: on a 4-vertex mesh of 2 triangles sharing edge
`(0, 3)`, non-adjacent vertices `(1, 2)` have zero coupling in both the uncondensed global stiffness
matrix and the statically condensed global stiffness matrix. -/
theorem cutTriangle_sparsity_witness :
    let conn : Fin 2 → Fin 3 → Fin 4 := ![ ![0, 1, 3], ![0, 3, 2] ]
    let Ke : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ cutTriangleStiffness
    let be : Fin 2 → Fin 3 → ℝ := fun _ ↦ cutTriangleCoupling
    let de : Fin 2 → Fin 3 → ℝ := fun _ ↦ cutTriangleConsistency
    let kEnr : Fin 2 → ℝ := fun _ ↦ cutTriangleEnrStiffness
    let dEnr : Fin 2 → ℝ := fun _ ↦ cutTriangleEnrConsistency
    assembleElementMatrix 4 3 conn Ke 1 2 = 0 ∧
      assembleElementMatrix 4 3 conn
        (fun e ↦ scalarCondensedStiffness (Ke e) (be e) (de e) (kEnr e) (dEnr e)) 1 2 = 0 := by
  intro conn Ke be de kEnr dEnr
  have hnot : ∀ e : Fin 2, ∀ a b : Fin 3, ¬ (conn e a = 1 ∧ conn e b = 2) := by
    intro e a b ⟨ha, hb⟩
    fin_cases e <;> fin_cases a <;> fin_cases b <;> simp [conn] at ha hb
  exact ⟨assembleElementMatrix_eq_zero_of_not_coincident 4 3 conn Ke hnot,
    assembleElementMatrix_scalarCondensedStiffness_eq_zero_of_not_coincident 4 3 conn Ke be de
      kEnr dEnr hnot⟩

end ConcreteCutElementWitness

end FiniteElement
