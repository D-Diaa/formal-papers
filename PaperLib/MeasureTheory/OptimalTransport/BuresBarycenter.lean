module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Basic

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Sqrt
import TauCeti.Topology.Instances.Matrix

/-!
# Bures–Wasserstein Covariance Divergence, Strict Convexity, and Measure-Indexed Barycenters

This module develops the Bures–Wasserstein covariance divergence `Matrix.buresSq` and the
measure-indexed covariance barycenter functional `MeasureTheory.buresBarycenterObj` under
standard Lean axioms:

1. **Bures–Wasserstein squared covariance divergence**: `Matrix.buresSq`, its mean–covariance
   decomposition `Matrix.gaussianWassersteinSq_eq_norm_sub_sq_add_buresSq`, symmetry,
   nonnegativity, definiteness (`Matrix.buresSq_eq_zero_iff`), trace coercivity
   (`Matrix.sq_sqrt_trace_sub_le_buresSq`), and the `Unique` scalar closed form
   (`Matrix.buresSq_of_unique`).
2. **Variational trace inequality and strict convexity on `PosDef`**: Frobenius-square bound
   `Matrix.two_mul_trace_sqrt_le` with equality iff `X = Y` (`Matrix.two_mul_trace_sqrt_eq_iff`),
   strict concavity `Matrix.strictConcaveOn_trace_sqrt` of `X ↦ (CFC.sqrt X).trace`, and strict
   convexity `Matrix.strictConvexOn_buresSq_left` / `Matrix.strictConvexOn_buresSq_right`.
3. **Measure-indexed Bures–Wasserstein covariance barycenters**: integrability, continuity on
   `{S | S.PosSemidef}`, strict convexity on `{S | S.PosDef}`, global PSD existence, boundary
   repulsion (`MeasureTheory.posDef_of_posSemidef_isMinOn_buresBarycenterObj`), existence and
   uniqueness (`MeasureTheory.existsUnique_posDef_le_posSemidef_buresBarycenterObj`,
   `MeasureTheory.existsUnique_posDef_isMin_buresBarycenterObj`,
   `MeasureTheory.existsUnique_posSemidef_isMin_buresBarycenterObj`), constant-field
   specialization, and a non-commuting `Fin 2` witness.

## Main declarations

- `Matrix.buresSq`, `Matrix.buresSq_def`, `Matrix.gaussianWassersteinSq_eq_norm_sub_sq_add_buresSq`,
  `Matrix.buresSq_self`, `Matrix.buresSq_comm`, `Matrix.buresSq_nonneg`,
  `Matrix.buresSq_eq_zero_iff`, `Matrix.sq_sqrt_trace_sub_le_buresSq`, `Matrix.buresSq_of_unique`.
- `Matrix.two_mul_trace_sqrt_le`, `Matrix.two_mul_trace_sqrt_eq_iff`, `Matrix.trace_sqrt_combo_gt`,
  `Matrix.strictConcaveOn_trace_sqrt`, `Matrix.strictConvexOn_buresSq_left`,
  `Matrix.strictConvexOn_buresSq_right`.
- `MeasureTheory.buresBarycenterObj`, `MeasureTheory.buresBarycenterObj_def`,
  `MeasureTheory.buresBarycenterObj_apply`, `MeasureTheory.integrable_buresSq`,
  `MeasureTheory.continuousOn_buresBarycenterObj`,
  `MeasureTheory.strictConvexOn_buresBarycenterObj`,
  `MeasureTheory.eq_of_posDef_isMinOn_buresBarycenterObj`,
  `MeasureTheory.exists_posSemidef_isMinOn_buresBarycenterObj`,
  `MeasureTheory.posDef_of_posSemidef_isMinOn_buresBarycenterObj`,
  `MeasureTheory.existsUnique_posDef_le_posSemidef_buresBarycenterObj`,
  `MeasureTheory.existsUnique_posDef_isMin_buresBarycenterObj`,
  `MeasureTheory.existsUnique_posSemidef_isMin_buresBarycenterObj`,
  `MeasureTheory.buresBarycenterObj_const_self`, `MeasureTheory.isMin_buresBarycenterObj_const_iff`,
  `MeasureTheory.existsUnique_buresBarycenter_noncomm_fin_two`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Matrix MatrixOrder

namespace Matrix

section SqrtHelpers

attribute [local instance] Classical.decEq

variable {ι : Type*} [Fintype ι]

private lemma sqrt_transpose {S : Matrix ι ι ℝ} : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq

private lemma frobenius_norm_sqrt_eq_sqrt_trace {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    @Norm.norm (Matrix ι ι ℝ) frobeniusNormedAddCommGroup.toNorm (CFC.sqrt S) =
      Real.sqrt S.trace := by
  open scoped Matrix.Norms.Frobenius in
  have hsq : ‖CFC.sqrt S‖ ^ 2 = S.trace := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self, sqrt_transpose,
      CFC.sqrt_mul_sqrt_self S hS.nonneg]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma posDef_sqrt {S : Matrix ι ι ℝ} (hS : S.PosDef) : (CFC.sqrt S).PosDef := by
  refine (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).posDef_iff_det_ne_zero.mpr ?_
  have hdet : (CFC.sqrt S).det * (CFC.sqrt S).det = S.det := by
    rw [← det_mul, CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]
  exact left_ne_zero_of_mul (hdet.trans_ne hS.det_pos.ne')

private lemma posDef_sqrt_conj {A S : Matrix ι ι ℝ} (hA : A.PosDef) (hS : S.PosDef) :
    (CFC.sqrt A * S * CFC.sqrt A).PosDef := by
  have hU : (CFC.sqrt A).PosDef := posDef_sqrt hA
  have hpsd : (CFC.sqrt A * S * CFC.sqrt A).PosSemidef := by
    have h := hS.posSemidef.mul_mul_conjTranspose_same (CFC.sqrt A)
    rwa [conjTranspose_eq_transpose_of_trivial, sqrt_transpose] at h
  refine hpsd.posDef_iff_det_ne_zero.mpr ?_
  rw [det_mul, det_mul]
  exact mul_ne_zero (mul_ne_zero hU.det_pos.ne' hS.det_pos.ne') hU.det_pos.ne'

end SqrtHelpers

section BuresSq

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Bures–Wasserstein squared covariance divergence** between square real matrices:
`tr S₁ + tr S₂ - 2 tr √(√S₁ · S₂ · √S₁)`. -/
def buresSq (S₁ S₂ : Matrix ι ι ℝ) : ℝ :=
  S₁.trace + S₂.trace - 2 * (CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁)).trace

/-- Definitional expansion of `Matrix.buresSq`. -/
theorem buresSq_def (S₁ S₂ : Matrix ι ι ℝ) :
    buresSq S₁ S₂ =
      S₁.trace + S₂.trace - 2 * (CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁)).trace := by
  rw [buresSq]

/-- Mean–covariance decomposition of `TauCeti.gaussianWassersteinSq` into `‖m₁ - m₂‖ ^ 2` plus
`Matrix.buresSq S₁ S₂`. -/
theorem gaussianWassersteinSq_eq_norm_sub_sq_add_buresSq
    (m₁ m₂ : EuclideanSpace ℝ ι) (S₁ S₂ : Matrix ι ι ℝ) :
    TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂ = ‖m₁ - m₂‖ ^ 2 + buresSq S₁ S₂ := by
  rw [TauCeti.gaussianWassersteinSq_def, buresSq_def]; ring

private lemma buresSq_eq_gaussianWassersteinSq_zero (S₁ S₂ : Matrix ι ι ℝ) :
    buresSq S₁ S₂ = TauCeti.gaussianWassersteinSq 0 0 S₁ S₂ := by
  rw [gaussianWassersteinSq_eq_norm_sub_sq_add_buresSq]; simp

@[simp, grind =]
theorem buresSq_self {S : Matrix ι ι ℝ} (hS : S.PosSemidef) : buresSq S S = 0 := by
  rw [buresSq_eq_gaussianWassersteinSq_zero]; exact MeasureTheory.gaussianWassersteinSq_self hS 0

/-- Symmetry of `Matrix.buresSq` on positive semidefinite matrices. -/
theorem buresSq_comm {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    buresSq S₁ S₂ = buresSq S₂ S₁ := by
  rw [buresSq_eq_gaussianWassersteinSq_zero, buresSq_eq_gaussianWassersteinSq_zero]
  exact MeasureTheory.gaussianWassersteinSq_comm hS₁ hS₂ 0 0

/-- Nonnegativity of `Matrix.buresSq` on positive semidefinite matrices. -/
theorem buresSq_nonneg {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    0 ≤ buresSq S₁ S₂ := by
  rw [buresSq_eq_gaussianWassersteinSq_zero]
  exact MeasureTheory.gaussianWassersteinSq_nonneg_of_posSemidef hS₁ hS₂ 0 0

/-- **Definiteness of `Matrix.buresSq`**: for positive semidefinite `S₁, S₂`,
`buresSq S₁ S₂ = 0 ↔ S₁ = S₂`. -/
theorem buresSq_eq_zero_iff {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) : buresSq S₁ S₂ = 0 ↔ S₁ = S₂ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ buresSq_self hS₁⟩
  open scoped Matrix.Norms.Frobenius in
  have hleast := isLeast_frobenius_sub_sq_orthogonal_eq_gaussianWassersteinSq
    (CFC.sqrt S₁) (CFC.sqrt S₂)
  rw [hS₁.sqrt_mul_transpose_sqrt, hS₂.sqrt_mul_transpose_sqrt,
    ← buresSq_eq_gaussianWassersteinSq_zero, h0] at hleast
  obtain ⟨Q, hQ, hQ0⟩ := hleast.1
  have hsub : CFC.sqrt S₁ = CFC.sqrt S₂ * Q :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hQ0))
  calc S₁ = CFC.sqrt S₁ * (CFC.sqrt S₁)ᵀ := hS₁.sqrt_mul_transpose_sqrt.symm
    _ = CFC.sqrt S₂ * (Q * Qᵀ) * (CFC.sqrt S₂)ᵀ := by
        rw [hsub, transpose_mul]; simp only [Matrix.mul_assoc]
    _ = S₂ := by rw [mul_eq_one_comm.mp hQ, Matrix.mul_one, hS₂.sqrt_mul_transpose_sqrt]

/-- **Trace lower bound (coercivity)**: `(√(tr S₁) - √(tr S₂))² ≤ buresSq S₁ S₂` for positive
semidefinite `S₁, S₂`. -/
theorem sq_sqrt_trace_sub_le_buresSq {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    (Real.sqrt S₁.trace - Real.sqrt S₂.trace) ^ 2 ≤ buresSq S₁ S₂ := by
  open scoped Matrix.Norms.Frobenius in
  have hleast := isLeast_frobenius_sub_sq_orthogonal_eq_gaussianWassersteinSq
    (CFC.sqrt S₁) (CFC.sqrt S₂)
  rw [hS₁.sqrt_mul_transpose_sqrt, hS₂.sqrt_mul_transpose_sqrt,
    ← buresSq_eq_gaussianWassersteinSq_zero] at hleast
  obtain ⟨Q, hQ, hQeq⟩ := hleast.1
  have hMQ : ‖CFC.sqrt S₂ * Q‖ = ‖CFC.sqrt S₂‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [frobenius_norm_sq_eq_trace_transpose_mul_self,
        frobenius_norm_sq_eq_trace_transpose_mul_self, transpose_mul,
        show Qᵀ * (CFC.sqrt S₂)ᵀ * (CFC.sqrt S₂ * Q) = Qᵀ * ((CFC.sqrt S₂)ᵀ * CFC.sqrt S₂) * Q by
          simp only [Matrix.mul_assoc],
        trace_mul_comm, ← Matrix.mul_assoc Q Qᵀ, mul_eq_one_comm.mp hQ, Matrix.one_mul]
  rw [← frobenius_norm_sqrt_eq_sqrt_trace hS₁, ← frobenius_norm_sqrt_eq_sqrt_trace hS₂, ← hMQ,
    ← hQeq, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2

/-- **One-dimensional closed form**: when `[Unique ι]` and `0 ≤ σ₁, σ₂`,
`buresSq (fun _ _ ↦ σ₁) (fun _ _ ↦ σ₂) = (√σ₁ - √σ₂) ^ 2`. -/
theorem buresSq_of_unique [Unique ι] {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) :
    buresSq (Matrix.of fun _ _ : ι ↦ σ₁) (Matrix.of fun _ _ : ι ↦ σ₂) =
      (Real.sqrt σ₁ - Real.sqrt σ₂) ^ 2 := by
  have hmat (r : ℝ) : (Matrix.of fun _ _ : ι ↦ r) = algebraMap ℝ (Matrix ι ι ℝ) r := by
    ext i j; rw [Subsingleton.elim i j]; simp [Algebra.algebraMap_eq_smul_one]
  have hsqrt (r : ℝ) :
      CFC.sqrt (algebraMap ℝ (Matrix ι ι ℝ) r) = algebraMap ℝ (Matrix ι ι ℝ) (Real.sqrt r) :=
    le_antisymm (CFC.sqrt_le_algebraMap (a := algebraMap ℝ (Matrix ι ι ℝ) r) le_rfl)
      (CFC.algebraMap_le_sqrt (a := algebraMap ℝ (Matrix ι ι ℝ) r) le_rfl)
  have htr (r : ℝ) : (algebraMap ℝ (Matrix ι ι ℝ) r).trace = r := by
    simp [trace, Algebra.algebraMap_eq_smul_one]
  have hmul : algebraMap ℝ (Matrix ι ι ℝ) (Real.sqrt σ₁) * algebraMap ℝ (Matrix ι ι ℝ) σ₂ *
      algebraMap ℝ (Matrix ι ι ℝ) (Real.sqrt σ₁) = algebraMap ℝ (Matrix ι ι ℝ) (σ₁ * σ₂) := by
    rw [← map_mul, ← map_mul, show Real.sqrt σ₁ * σ₂ * Real.sqrt σ₁ =
      (Real.sqrt σ₁ * Real.sqrt σ₁) * σ₂ by ring, Real.mul_self_sqrt hσ₁]
  rw [hmat σ₁, hmat σ₂, buresSq_def, hsqrt σ₁, hmul, hsqrt, Real.sqrt_mul hσ₁, htr, htr, htr,
    sub_sq, Real.sq_sqrt hσ₁, Real.sq_sqrt hσ₂]
  ring

end BuresSq

section VariationalInequality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma mul_inv_posDef {V : Matrix ι ι ℝ} (hV : V.PosDef) : V * V⁻¹ = 1 :=
  mul_nonsing_inv V (isUnit_iff_isUnit_det _ |>.mp hV.isUnit)

private lemma inv_mul_posDef {V : Matrix ι ι ℝ} (hV : V.PosDef) : V⁻¹ * V = 1 :=
  nonsing_inv_mul V (isUnit_iff_isUnit_det _ |>.mp hV.isUnit)

private lemma transpose_inv_symm {V : Matrix ι ι ℝ} (hV : V.PosDef) : (V⁻¹)ᵀ = V⁻¹ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hV.inv.isHermitian.eq

private lemma frobenius_sq_variational {X Y : Matrix ι ι ℝ} (hX : X.PosDef) (hY : Y.PosDef) :
    @Norm.norm (Matrix ι ι ℝ) frobeniusNormedAddCommGroup.toNorm
        (CFC.sqrt X * (CFC.sqrt (CFC.sqrt Y))⁻¹ - CFC.sqrt (CFC.sqrt Y)) ^ 2 =
      ((CFC.sqrt Y)⁻¹ * X).trace - 2 * (CFC.sqrt X).trace + (CFC.sqrt Y).trace := by
  open scoped Matrix.Norms.Frobenius in
  set U := CFC.sqrt X; set W := CFC.sqrt (CFC.sqrt Y); set M := U * W⁻¹ - W
  have hV : (CFC.sqrt Y).PosDef := posDef_sqrt hY
  have hW : W.PosDef := posDef_sqrt hV
  have hWW : W * W = CFC.sqrt Y := CFC.sqrt_mul_sqrt_self _ hV.posSemidef.nonneg
  have hMt : Mᵀ = W⁻¹ * U - W := by
    dsimp only [M, W, U]
    rw [transpose_sub, transpose_mul, sqrt_transpose, sqrt_transpose, transpose_inv_symm hW]
  have hexp : M * Mᵀ = U * (CFC.sqrt Y)⁻¹ * U - U - U + CFC.sqrt Y := by
    rw [hMt, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      show U * W⁻¹ * (W⁻¹ * U) = U * (W⁻¹ * W⁻¹) * U by simp only [Matrix.mul_assoc],
      ← Matrix.mul_inv_rev, hWW, show U * W⁻¹ * W = U * (W⁻¹ * W) from Matrix.mul_assoc _ _ _,
      inv_mul_posDef hW, Matrix.mul_one,
      show W * (W⁻¹ * U) = (W * W⁻¹) * U from (Matrix.mul_assoc _ _ _).symm,
      mul_inv_posDef hW, Matrix.one_mul]
    abel
  have hcyc : (U * (CFC.sqrt Y)⁻¹ * U).trace = ((CFC.sqrt Y)⁻¹ * X).trace := by
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc,
      CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg]
  rw [frobenius_norm_sq_eq_trace_transpose_mul_self, trace_mul_comm, hexp, trace_add, trace_sub,
    trace_sub, hcyc]
  ring

/-- **Variational trace inequality** on `PosDef`:
`2 * (CFC.sqrt X).trace ≤ ((CFC.sqrt Y)⁻¹ * X).trace + (CFC.sqrt Y).trace`. -/
theorem two_mul_trace_sqrt_le {X Y : Matrix ι ι ℝ} (hX : X.PosDef) (hY : Y.PosDef) :
    2 * (CFC.sqrt X).trace ≤ ((CFC.sqrt Y)⁻¹ * X).trace + (CFC.sqrt Y).trace := by
  open scoped Matrix.Norms.Frobenius in
  linarith [frobenius_sq_variational hX hY,
    sq_nonneg ‖CFC.sqrt X * (CFC.sqrt (CFC.sqrt Y))⁻¹ - CFC.sqrt (CFC.sqrt Y)‖]

/-- **Equality characterization in the variational trace inequality**: equality holds if and only
if `X = Y`. -/
theorem two_mul_trace_sqrt_eq_iff {X Y : Matrix ι ι ℝ} (hX : X.PosDef) (hY : Y.PosDef) :
    2 * (CFC.sqrt X).trace = ((CFC.sqrt Y)⁻¹ * X).trace + (CFC.sqrt Y).trace ↔ X = Y := by
  open scoped Matrix.Norms.Frobenius in
  have hid := frobenius_sq_variational hX hY
  have hV : (CFC.sqrt Y).PosDef := posDef_sqrt hY
  have hW : (CFC.sqrt (CFC.sqrt Y)).PosDef := posDef_sqrt hV
  set W := CFC.sqrt (CFC.sqrt Y)
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hM0 : CFC.sqrt X * W⁻¹ - W = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have hUW : CFC.sqrt X = CFC.sqrt Y := by
      calc CFC.sqrt X = (CFC.sqrt X * W⁻¹) * W := by
            rw [Matrix.mul_assoc, inv_mul_posDef hW, Matrix.mul_one]
        _ = CFC.sqrt Y := by rw [sub_eq_zero.mp hM0, CFC.sqrt_mul_sqrt_self _ hV.posSemidef.nonneg]
    rw [← CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg, hUW,
      CFC.sqrt_mul_sqrt_self Y hY.posSemidef.nonneg]
  · rintro rfl
    have hM0 : CFC.sqrt X * W⁻¹ - W = 0 := by
      rw [← CFC.sqrt_mul_sqrt_self _ hV.posSemidef.nonneg, Matrix.mul_assoc, mul_inv_posDef hW,
        Matrix.mul_one, sub_self]
    rw [hM0, norm_zero, zero_pow two_ne_zero] at hid; linarith

end VariationalInequality

section StrictConcavitySqrt

attribute [local instance] Classical.decEq

variable {ι : Type*} [Fintype ι]

/-- Pointwise strict concavity inequality for `X ↦ (CFC.sqrt X).trace` on `{X | X.PosDef}`. -/
theorem trace_sqrt_combo_gt {X₁ X₂ : Matrix ι ι ℝ} (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef)
    (hne : X₁ ≠ X₂) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a * (CFC.sqrt X₁).trace + b * (CFC.sqrt X₂).trace < (CFC.sqrt (a • X₁ + b • X₂)).trace := by
  set Y := a • X₁ + b • X₂
  have hY : Y.PosDef := (hX₁.smul ha).add (hX₂.smul hb)
  have hV : (CFC.sqrt Y).PosDef := posDef_sqrt hY
  have hne₁ : X₁ ≠ Y := fun heq ↦ hne <| smul_right_injective _ hb.ne' <| by
    calc b • X₁ = (1 - a) • X₁ := by congr 1; linarith
      _ = X₁ - a • X₁ := by rw [sub_smul, one_smul]
      _ = b • X₂ := by nth_rw 1 [heq]; simp [Y]
  have hlt₁ := lt_of_le_of_ne (two_mul_trace_sqrt_le hX₁ hY)
    (mt (two_mul_trace_sqrt_eq_iff hX₁ hY).mp hne₁)
  have hle₂ := two_mul_trace_sqrt_le hX₂ hY
  have hVY : (CFC.sqrt Y)⁻¹ * Y = CFC.sqrt Y := by
    calc (CFC.sqrt Y)⁻¹ * Y = ((CFC.sqrt Y)⁻¹ * CFC.sqrt Y) * CFC.sqrt Y := by
          rw [Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self Y hY.posSemidef.nonneg]
      _ = CFC.sqrt Y := by rw [inv_mul_posDef hV, Matrix.one_mul]
  have hsum : ((CFC.sqrt Y)⁻¹ * Y).trace =
      a * ((CFC.sqrt Y)⁻¹ * X₁).trace + b * ((CFC.sqrt Y)⁻¹ * X₂).trace := by
    simp [Y, Matrix.mul_add, trace_add, trace_smul]
  have hcomb : 2 * (a * (CFC.sqrt X₁).trace + b * (CFC.sqrt X₂).trace) <
      ((CFC.sqrt Y)⁻¹ * Y).trace + (a + b) * (CFC.sqrt Y).trace := by nlinarith
  rw [hVY, hab, one_mul] at hcomb; linarith

/-- **Strict concavity of `X ↦ (CFC.sqrt X).trace`** on the positive-definite cone. -/
theorem strictConcaveOn_trace_sqrt :
    StrictConcaveOn ℝ {X : Matrix ι ι ℝ | X.PosDef} (fun X ↦ (CFC.sqrt X).trace) :=
  ⟨TauCeti.convex_setOfPred_posDef, fun _ hX₁ _ hX₂ hne _ _ ha hb hab ↦
    trace_sqrt_combo_gt hX₁ hX₂ hne ha hb hab⟩

end StrictConcavitySqrt

section StrictConvexityBuresSq

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Strict convexity of `S ↦ buresSq S A`** on `{S | S.PosDef}` for any `A.PosDef`. -/
theorem strictConvexOn_buresSq_left {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    StrictConvexOn ℝ {S : Matrix ι ι ℝ | S.PosDef} (fun S ↦ buresSq S A) := by
  refine ⟨TauCeti.convex_setOfPred_posDef, fun S₁ hS₁ S₂ hS₂ hne a b ha hb hab ↦ ?_⟩
  have hU : (CFC.sqrt A).PosDef := posDef_sqrt hA
  have hS : (a • S₁ + b • S₂).PosDef := (hS₁.smul ha).add (hS₂.smul hb)
  have hne' : CFC.sqrt A * S₁ * CFC.sqrt A ≠ CFC.sqrt A * S₂ * CFC.sqrt A := fun heq ↦ hne <| by
    have hrec (M : Matrix ι ι ℝ) :
        (CFC.sqrt A)⁻¹ * (CFC.sqrt A * M * CFC.sqrt A) * (CFC.sqrt A)⁻¹ = M := by
      rw [show (CFC.sqrt A)⁻¹ * (CFC.sqrt A * M * CFC.sqrt A) * (CFC.sqrt A)⁻¹ =
        ((CFC.sqrt A)⁻¹ * CFC.sqrt A) * M * (CFC.sqrt A * (CFC.sqrt A)⁻¹) by
          simp only [Matrix.mul_assoc],
        inv_mul_posDef hU, mul_inv_posDef hU, Matrix.one_mul, Matrix.mul_one]
    rw [← hrec S₁, ← hrec S₂, heq]
  have hlin : CFC.sqrt A * (a • S₁ + b • S₂) * CFC.sqrt A =
      a • (CFC.sqrt A * S₁ * CFC.sqrt A) + b • (CFC.sqrt A * S₂ * CFC.sqrt A) := by
    simp [Matrix.mul_add, Matrix.add_mul]
  have hsc := trace_sqrt_combo_gt (posDef_sqrt_conj hA hS₁) (posDef_sqrt_conj hA hS₂) hne' ha hb hab
  have hAtr : a * A.trace + b * A.trace = A.trace := by rw [← add_mul, hab, one_mul]
  dsimp only
  rw [buresSq_comm hS.posSemidef hA.posSemidef, buresSq_comm hS₁.posSemidef hA.posSemidef,
    buresSq_comm hS₂.posSemidef hA.posSemidef, buresSq_def, buresSq_def, buresSq_def, hlin,
    trace_add, trace_smul, trace_smul]
  simp only [smul_eq_mul]; linarith

/-- **Strict convexity of `S ↦ buresSq A S`** on `{S | S.PosDef}` for any `A.PosDef`. -/
theorem strictConvexOn_buresSq_right {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    StrictConvexOn ℝ {S : Matrix ι ι ℝ | S.PosDef} (fun S ↦ buresSq A S) :=
  (strictConvexOn_buresSq_left hA).congr fun _ hS ↦ buresSq_comm hS.posSemidef hA.posSemidef

end StrictConvexityBuresSq

end Matrix

namespace MeasureTheory

section Helpers

private lemma continuous_matrix_trace {ι : Type*} [Fintype ι] :
    Continuous (Matrix.trace : Matrix ι ι ℝ → ℝ) := by
  change Continuous fun M : Matrix ι ι ℝ ↦ ∑ i, M i i; fun_prop

private lemma aestronglyMeasurable_comp_on {X : Type*} [MeasurableSpace X] {ι : Type*} [Finite ι]
    {μ : Measure X} {s : Set (Matrix ι ι ℝ)} {g : Matrix ι ι ℝ → ℝ} (hg : ContinuousOn g s)
    {C : X → Matrix ι ι ℝ} (hC_mem : ∀ x, C x ∈ s) (hC_meas : AEStronglyMeasurable C μ) :
    AEStronglyMeasurable (fun x ↦ g (C x)) μ :=
  ((continuousOn_iff_continuous_domRestrict.mp hg).measurable.comp_aemeasurable
    (hC_meas.aemeasurable.subtype_mk (s := s) (hfs := hC_mem))).aestronglyMeasurable

private lemma integral_pos_of_forall_pos {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [NeZero μ] {f : X → ℝ} (hf_int : Integrable f μ) (hf_pos : ∀ x, 0 < f x) :
    0 < ∫ x, f x ∂μ := by
  have hsupp : Function.support f = Set.univ := Set.eq_univ_of_forall fun x ↦ (hf_pos x).ne'
  rw [integral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun x ↦ (hf_pos x).le)
    hf_int, hsupp]
  exact Measure.measure_univ_pos.mpr (NeZero.ne μ)

end Helpers

section Barycenter

variable {X : Type*} [MeasurableSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **Bures–Wasserstein covariance barycenter objective**
`S ↦ ∫ x, Matrix.buresSq S (C x) ∂μ`. -/
def buresBarycenterObj (μ : Measure X) (C : X → Matrix ι ι ℝ) (S : Matrix ι ι ℝ) : ℝ :=
  ∫ x, Matrix.buresSq S (C x) ∂μ

/-- Definitional expansion of `MeasureTheory.buresBarycenterObj`. -/
theorem buresBarycenterObj_def (μ : Measure X) (C : X → Matrix ι ι ℝ) :
    buresBarycenterObj μ C = fun S ↦ ∫ x, Matrix.buresSq S (C x) ∂μ := by
  ext S; rw [buresBarycenterObj]

@[simp, grind =]
theorem buresBarycenterObj_apply (μ : Measure X) (C : X → Matrix ι ι ℝ) (S : Matrix ι ι ℝ) :
    buresBarycenterObj μ C S = ∫ x, Matrix.buresSq S (C x) ∂μ := by
  rw [buresBarycenterObj]

private lemma continuousOn_buresSq_prod :
    ContinuousOn (fun p : Matrix ι ι ℝ × Matrix ι ι ℝ ↦ Matrix.buresSq p.1 p.2)
      {p | p.1.PosSemidef ∧ p.2.PosSemidef} := by
  have hsqrt : ContinuousOn (CFC.sqrt : Matrix ι ι ℝ → Matrix ι ι ℝ) {M | 0 ≤ M} := by
    open scoped Matrix.Norms.L2Operator in
    let := Matrix.l2OpNormedAlgebraReal (n := ι) (𝕜 := ℝ)
    exact CFC.continuousOn_sqrt
  have hp1 : ContinuousOn (fun p : Matrix ι ι ℝ × Matrix ι ι ℝ ↦ CFC.sqrt p.1)
      {p | p.1.PosSemidef ∧ p.2.PosSemidef} :=
    hsqrt.comp continuous_fst.continuousOn fun p hp ↦ hp.1.nonneg
  have houter : ContinuousOn
      (fun p : Matrix ι ι ℝ × Matrix ι ι ℝ ↦ CFC.sqrt (CFC.sqrt p.1 * p.2 * CFC.sqrt p.1))
      {p | p.1.PosSemidef ∧ p.2.PosSemidef} :=
    hsqrt.comp ((hp1.mul continuous_snd.continuousOn).mul hp1) fun p hp ↦
      conjugate_nonneg_of_nonneg hp.2.nonneg (CFC.sqrt_nonneg p.1)
  exact ((continuous_matrix_trace.comp continuous_fst).continuousOn.add
    (continuous_matrix_trace.comp continuous_snd).continuousOn).sub
    (continuousOn_const.mul (continuous_matrix_trace.comp_continuousOn houter))

private lemma buresSq_le_add_trace {S A : Matrix ι ι ℝ} :
    Matrix.buresSq S A ≤ S.trace + A.trace := by
  rw [Matrix.buresSq_def]
  linarith [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg
    (CFC.sqrt S * A * CFC.sqrt S))).trace_nonneg]

/-- **Integrability of `x ↦ Matrix.buresSq S (C x)`** on a finite measure space whenever
`S.PosSemidef`, `∀ x, (C x).PosSemidef`, `AEStronglyMeasurable C μ`, and `(C ·).trace` is
`μ`-integrable. -/
theorem integrable_buresSq {μ : Measure X} [IsFiniteMeasure μ] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {C : X → Matrix ι ι ℝ} (hC_psd : ∀ x, (C x).PosSemidef)
    (hC_meas : AEStronglyMeasurable C μ) (h_int : Integrable (fun x ↦ (C x).trace) μ) :
    Integrable (fun x ↦ Matrix.buresSq S (C x)) μ := by
  have hg : ContinuousOn (fun A : Matrix ι ι ℝ ↦ Matrix.buresSq S A) {A | A.PosSemidef} :=
    continuousOn_buresSq_prod.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hA ↦ ⟨hS, hA⟩
  refine ((integrable_const S.trace).add h_int).mono'
    (aestronglyMeasurable_comp_on hg hC_psd hC_meas) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Matrix.buresSq_nonneg hS (hC_psd x))]; exact buresSq_le_add_trace

/-- **Continuity of `buresBarycenterObj μ C`** on the positive semidefinite cone. -/
theorem continuousOn_buresBarycenterObj {μ : Measure X} [IsFiniteMeasure μ]
    {C : X → Matrix ι ι ℝ} (hC_psd : ∀ x, (C x).PosSemidef)
    (hC_meas : AEStronglyMeasurable C μ) (h_int : Integrable (fun x ↦ (C x).trace) μ) :
    ContinuousOn (buresBarycenterObj μ C) {S : Matrix ι ι ℝ | S.PosSemidef} := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro u s hus
  have hu_tend : Tendsto (fun n ↦ (u n : Matrix ι ι ℝ)) atTop (𝓝 (s : Matrix ι ι ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hus
  obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto _
    (continuous_matrix_trace.continuousAt.tendsto.comp hu_tend)).subset_closedBall 0
  have htr_le (n : ℕ) : (u n : Matrix ι ι ℝ).trace ≤ M := by
    have hmem := hM ⟨n, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_0_eq_abs] at hmem
    exact (le_abs_self _).trans hmem
  refine tendsto_integral_of_dominated_convergence (fun x ↦ M + (C x).trace)
    (fun n ↦ (integrable_buresSq (u n).2 hC_psd hC_meas h_int).aestronglyMeasurable)
    ((integrable_const M).add h_int) (fun n ↦ Filter.Eventually.of_forall fun x ↦ ?_)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  · rw [Real.norm_of_nonneg (Matrix.buresSq_nonneg (u n).2 (hC_psd x))]
    linarith [buresSq_le_add_trace (S := (u n : Matrix ι ι ℝ)) (A := C x), htr_le n]
  · have hcont : ContinuousOn (fun S : Matrix ι ι ℝ ↦ Matrix.buresSq S (C x))
        {S | S.PosSemidef} :=
      continuousOn_buresSq_prod.comp (continuous_id.prodMk continuous_const).continuousOn
        fun S hS ↦ ⟨hS, hC_psd x⟩
    exact (hcont (s : Matrix ι ι ℝ) s.2).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
        (Filter.Eventually.of_forall fun n ↦ (u n).2))

/-- **Strict convexity of `buresBarycenterObj μ C`** on `{S | S.PosDef}` when `μ` is finite and
nonzero and `∀ x, (C x).PosDef`. -/
theorem strictConvexOn_buresBarycenterObj {μ : Measure X} [IsFiniteMeasure μ] [NeZero μ]
    {C : X → Matrix ι ι ℝ} (hC_pd : ∀ x, (C x).PosDef)
    (hC_meas : AEStronglyMeasurable C μ) (h_int : Integrable (fun x ↦ (C x).trace) μ) :
    StrictConvexOn ℝ {S : Matrix ι ι ℝ | S.PosDef} (buresBarycenterObj μ C) := by
  have hC_psd : ∀ x, (C x).PosSemidef := fun x ↦ (hC_pd x).posSemidef
  refine ⟨TauCeti.convex_setOfPred_posDef, fun S₁ hS₁ S₂ hS₂ hne a b ha hb hab ↦ ?_⟩
  have hS : (a • S₁ + b • S₂).PosDef := (hS₁.smul ha).add (hS₂.smul hb)
  have hint₁ := integrable_buresSq hS₁.posSemidef hC_psd hC_meas h_int
  have hint₂ := integrable_buresSq hS₂.posSemidef hC_psd hC_meas h_int
  have hintS := integrable_buresSq hS.posSemidef hC_psd hC_meas h_int
  have hint₁₂ : Integrable (fun x ↦ a * Matrix.buresSq S₁ (C x) + b * Matrix.buresSq S₂ (C x)) μ :=
    (hint₁.const_mul a).add (hint₂.const_mul b)
  have hpos := integral_pos_of_forall_pos (hint₁₂.sub hintS)
    fun x ↦ sub_pos.mpr ((Matrix.strictConvexOn_buresSq_left (hC_pd x)).2 hS₁ hS₂ hne ha hb hab)
  dsimp only [Pi.sub_apply] at hpos
  rw [integral_sub hint₁₂ hintS, integral_add (hint₁.const_mul a) (hint₂.const_mul b),
    integral_const_mul, integral_const_mul] at hpos
  simp only [buresBarycenterObj_apply, smul_eq_mul]; linarith

/-- **Uniqueness of positive-definite Bures–Wasserstein barycenters** by strict convexity. -/
theorem eq_of_posDef_isMinOn_buresBarycenterObj {μ : Measure X} [IsFiniteMeasure μ] [NeZero μ]
    {C : X → Matrix ι ι ℝ} (hC_pd : ∀ x, (C x).PosDef)
    (hC_meas : AEStronglyMeasurable C μ) (h_int : Integrable (fun x ↦ (C x).trace) μ)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (hmin₁ : ∀ T : Matrix ι ι ℝ, T.PosDef → buresBarycenterObj μ C S₁ ≤ buresBarycenterObj μ C T)
    (hmin₂ : ∀ T : Matrix ι ι ℝ, T.PosDef → buresBarycenterObj μ C S₂ ≤ buresBarycenterObj μ C T) :
    S₁ = S₂ := by
  by_contra hne
  have hmid : ((1 / 2 : ℝ) • S₁ + (1 / 2 : ℝ) • S₂).PosDef :=
    (hS₁.smul (by norm_num)).add (hS₂.smul (by norm_num))
  have hlt := (strictConvexOn_buresBarycenterObj hC_pd hC_meas h_int).2 hS₁ hS₂ hne
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  have hle₁ := hmin₁ _ hmid; have hle₂ := hmin₂ _ hmid
  simp only [smul_eq_mul] at hlt; linarith

/-- **Global existence on the positive semidefinite cone**: for any finite nonzero measure `μ` and
integrable PSD covariance field `C`, `buresBarycenterObj μ C` attains a global minimum over
`{S | S.PosSemidef}`. -/
theorem exists_posSemidef_isMinOn_buresBarycenterObj {μ : Measure X} [IsFiniteMeasure μ]
    [NeZero μ] {C : X → Matrix ι ι ℝ} (hC_psd : ∀ x, (C x).PosSemidef)
    (hC_meas : AEStronglyMeasurable C μ) (h_int : Integrable (fun x ↦ (C x).trace) μ) :
    ∃ S : Matrix ι ι ℝ, S.PosSemidef ∧
      ∀ T : Matrix ι ι ℝ, T.PosSemidef → buresBarycenterObj μ C S ≤ buresBarycenterObj μ C T := by
  have hm_pos : 0 < μ.real Set.univ :=
    ENNReal.toReal_pos (NeZero.ne _) (measure_ne_top μ Set.univ)
  set V₀ := buresBarycenterObj μ C 0
  have hV₀_eq : V₀ = ∫ x, (C x).trace ∂μ := by simp [V₀, Matrix.buresSq_def]
  have hV₀_nn : 0 ≤ V₀ := hV₀_eq ▸ integral_nonneg fun x ↦ (hC_psd x).trace_nonneg
  set R₀ : ℝ := 4 * V₀ / μ.real Set.univ + 1
  have hR₀_pos : 0 < R₀ := by positivity
  set K : Set (Matrix ι ι ℝ) := {S | S.PosSemidef ∧ S.trace ≤ R₀}
  have hK_comp : IsCompact K := by
    open scoped Matrix.Norms.Frobenius in
    have hK_eq : K = {S | 0 ≤ S} ∩ {S | S.trace ≤ R₀} := by
      ext S; simp [K, Matrix.nonneg_iff_posSemidef]
    refine Metric.isCompact_of_isClosed_isBounded
      (hK_eq ▸ (isClosed_Ici (a := (0 : Matrix ι ι ℝ))).inter
        (isClosed_le continuous_matrix_trace continuous_const))
      ((Metric.isBounded_closedBall (x := (0 : Matrix ι ι ℝ)) (r := R₀)).subset fun S hS ↦ ?_)
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases eq_or_lt_of_le (norm_nonneg S) with h0 | hpos
    · linarith
    · have hsq : ‖S‖ * ‖S‖ ≤ ‖S‖ * S.trace :=
        calc ‖S‖ * ‖S‖ = ‖S‖ ^ 2 := (sq ‖S‖).symm
          _ ≤ @Norm.norm (Matrix ι ι ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm S *
              Matrix.nuclearNorm S := Matrix.frobeniusNorm_sq_le_l2_opNorm_mul_nuclearNorm S
          _ ≤ ‖S‖ * S.trace := by
              rw [← Matrix.nuclearNorm_of_posSemidef hS.1]
              exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_le_frobeniusNorm S)
                (Matrix.nuclearNorm_nonneg S)
      exact (le_of_mul_le_mul_left hsq hpos).trans hS.2
  have h0_mem : (0 : Matrix ι ι ℝ) ∈ K := ⟨Matrix.PosSemidef.zero, by simp [hR₀_pos.le]⟩
  obtain ⟨S₀, hS₀K, hS₀_min⟩ := hK_comp.exists_isMinOn ⟨0, h0_mem⟩
    ((continuousOn_buresBarycenterObj hC_psd hC_meas h_int).mono fun _ h ↦ h.1)
  refine ⟨S₀, hS₀K.1, fun T hT ↦ ?_⟩
  by_cases htr : T.trace ≤ R₀
  · exact hS₀_min ⟨hT, htr⟩
  · push Not at htr
    have hle : ∫ x, (T.trace / 2 - (C x).trace) ∂μ ≤ ∫ x, Matrix.buresSq T (C x) ∂μ :=
      integral_mono ((integrable_const (T.trace / 2)).sub h_int)
        (integrable_buresSq hT hC_psd hC_meas h_int) fun x ↦ by
          have hsq := Matrix.sq_sqrt_trace_sub_le_buresSq hT (hC_psd x)
          have hu := Real.sq_sqrt hT.trace_nonneg
          have hv := Real.sq_sqrt (hC_psd x).trace_nonneg
          linarith [sq_nonneg (Real.sqrt T.trace - 2 * Real.sqrt (C x).trace)]
    rw [integral_sub (integrable_const (T.trace / 2)) h_int, integral_const, smul_eq_mul,
      ← hV₀_eq] at hle
    have h1 : R₀ * μ.real Set.univ < T.trace * μ.real Set.univ :=
      mul_lt_mul_of_pos_right htr hm_pos
    have h2 : R₀ * μ.real Set.univ = 4 * V₀ + μ.real Set.univ := by
      simp only [R₀, add_mul, div_mul_cancel₀ _ hm_pos.ne', one_mul]
    have hgt : V₀ < buresBarycenterObj μ C T := by simp only [buresBarycenterObj_apply]; linarith
    exact (hS₀_min h0_mem).trans hgt.le

private lemma exists_null_proj_of_not_posDef {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosSemidef)
    (hnot : ¬ S₀.PosDef) :
    ∃ P₀ R₀ : Matrix ι ι ℝ,
      P₀.PosSemidef ∧ P₀ᵀ = P₀ ∧ P₀ * P₀ = P₀ ∧ 1 ≤ P₀.trace ∧
        CFC.sqrt S₀ * P₀ = 0 ∧ P₀ * CFC.sqrt S₀ = 0 ∧ CFC.sqrt S₀ * R₀ = 1 - P₀ := by
  let A₀ := CFC.sqrt S₀
  have hA₀ : A₀.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S₀)
  have hA₀_not : ¬ A₀.PosDef := fun hpd ↦ hnot <| hS₀.posDef_iff_det_ne_zero.mpr <| by
    rw [← CFC.sqrt_mul_sqrt_self S₀ hS₀.nonneg, Matrix.det_mul]
    exact mul_ne_zero hpd.det_pos.ne' hpd.det_pos.ne'
  let hH := hA₀.isHermitian
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
  have hU : Uᵀ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  let d : ι → ℝ := hH.eigenvalues
  have hspec : A₀ = U * Matrix.diagonal d * Uᵀ := by
    simpa only [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp]
      using hH.spectral_theorem
  have hconj (a b : ι → ℝ) :
      (U * Matrix.diagonal a * Uᵀ) * (U * Matrix.diagonal b * Uᵀ) =
        U * Matrix.diagonal (a * b) * Uᵀ := by
    calc (U * Matrix.diagonal a * Uᵀ) * (U * Matrix.diagonal b * Uᵀ)
        = U * Matrix.diagonal a * (Uᵀ * U) * Matrix.diagonal b * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal a * Matrix.diagonal b) * Uᵀ := by
          rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (a * b) * Uᵀ := by rw [Matrix.diagonal_mul_diagonal]; rfl
  obtain ⟨i₀, hi₀_le⟩ : ∃ i₀, ¬ 0 < d i₀ := by
    by_contra hall; push Not at hall; exact hA₀_not (hH.posDef_iff_eigenvalues_pos.mpr hall)
  have hi₀ : d i₀ = 0 := le_antisymm (not_lt.mp hi₀_le) (hA₀.eigenvalues_nonneg i₀)
  let e : ι → ℝ := fun i ↦ if d i = 0 then 1 else 0
  let r : ι → ℝ := fun i ↦ if d i = 0 then 0 else (d i)⁻¹
  let P₀ : Matrix ι ι ℝ := U * Matrix.diagonal e * Uᵀ
  let R₀ : Matrix ι ι ℝ := U * Matrix.diagonal r * Uᵀ
  have hPt : P₀ᵀ = P₀ := by
    simp [P₀, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hPP : P₀ * P₀ = P₀ := by
    have hee : e * e = e := by ext i; simp only [Pi.mul_apply, e]; split_ifs <;> ring
    rw [show P₀ * P₀ = U * Matrix.diagonal (e * e) * Uᵀ from hconj e e, hee]
  have hP_psd : P₀.PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self P₀
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hPt, hPP] at h
  have hP_tr : 1 ≤ P₀.trace := by
    have htr : P₀.trace = ∑ i, e i := by
      rw [show P₀ = (U * Matrix.diagonal e) * Uᵀ from rfl, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.trace_diagonal]
    exact htr ▸ (show (1 : ℝ) = e i₀ by simp [e, hi₀]).trans_le
      (Finset.single_le_sum (fun i _ ↦ by dsimp [e]; split_ifs <;> norm_num) (Finset.mem_univ i₀))
  have hAP : A₀ * P₀ = 0 := by
    have hde : d * e = 0 := by
      ext i; simp only [Pi.mul_apply, Pi.zero_apply, e]; split_ifs with h <;> simp [h]
    rw [hspec, show (U * Matrix.diagonal d * Uᵀ) * P₀ = U * Matrix.diagonal (d * e) * Uᵀ from
      hconj d e, hde]
    simp
  have hPA : P₀ * A₀ = 0 := by
    simpa only [Matrix.transpose_mul, show A₀ᵀ = A₀ from Matrix.sqrt_transpose, hPt,
      Matrix.transpose_zero] using congrArg Matrix.transpose hAP
  have hAR : A₀ * R₀ = 1 - P₀ := by
    rw [hspec, show (U * Matrix.diagonal d * Uᵀ) * R₀ = U * Matrix.diagonal (d * r) * Uᵀ from
      hconj d r]
    have hdr : Matrix.diagonal (d * r) = 1 - Matrix.diagonal e := by
      ext i j; rcases eq_or_ne i j with rfl | hne
      · simp only [Matrix.diagonal_apply_eq, Pi.mul_apply, Matrix.sub_apply, Matrix.one_apply_eq,
          r, e]
        split_ifs with h <;> [simp [h]; rw [mul_inv_cancel₀ h, sub_zero]]
      · simp [hne]
    rw [hdr, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, mul_eq_one_comm.mp hU]
  exact ⟨P₀, R₀, hP_psd, hPt, hPP, hP_tr, hAP, hPA, hAR⟩

private lemma exists_null_contraction_nuclear_lb {A₀ B P₀ R₀ : Matrix ι ι ℝ}
    (hA₀t : A₀ᵀ = A₀) (hB : B.PosDef) (hBt : Bᵀ = B) (hPt : P₀ᵀ = P₀) (hPP : P₀ * P₀ = P₀)
    (hP_tr : 1 ≤ P₀.trace) (hPA : P₀ * A₀ = 0) (hAR : A₀ * R₀ = 1 - P₀) :
    ∃ Qx : Matrix ι ι ℝ,
      @Norm.norm (Matrix ι ι ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm Qx ≤ 1 ∧
        (A₀ * B * Qx).trace = Matrix.nuclearNorm (A₀ * B) ∧
        (Real.sqrt (B * B)⁻¹.trace + 1)⁻¹ ≤ (P₀ * B * Qx).trace := by
  obtain ⟨Uₓ, Vₓ, σₓ, hUₓ, hVₓ, hσₓ, hsvd⟩ := Matrix.exists_real_svd (A₀ * B)
  set Q₀ : Matrix ι ι ℝ := Vₓ * Uₓᵀ
  have hQ₀_orth : Q₀ᵀ * Q₀ = 1 := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Vₓᵀ Vₓ, hVₓ, Matrix.one_mul, mul_eq_one_comm.mp hUₓ]
  have hQ₀_max : Q₀ ∈ Matrix.traceMaximizerSet (A₀ * B) :=
    Matrix.mul_transpose_mem_traceMaximizerSet_of_svd hUₓ hVₓ hσₓ hsvd
  have hQBA : Q₀ᵀ * B * A₀ = A₀ * B * Q₀ := by
    have heq : A₀ * B * Q₀ = Uₓ * Matrix.diagonal σₓ * Uₓᵀ := by
      rw [hsvd]; simp only [Q₀, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Vₓᵀ Vₓ, hVₓ, Matrix.one_mul]
    have hsym : (A₀ * B * Q₀)ᵀ = A₀ * B * Q₀ := by
      rw [heq]; simp [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
    simpa only [Matrix.transpose_mul, hBt, hA₀t, Matrix.mul_assoc] using hsym
  have hperp : (1 - P₀) * B * Q₀ * P₀ = 0 := by
    have h1 : P₀ * Q₀ᵀ * B * (1 - P₀) = 0 := by
      rw [← hAR, show P₀ * Q₀ᵀ * B * (A₀ * R₀) = P₀ * (Q₀ᵀ * B * A₀) * R₀ by
        simp only [Matrix.mul_assoc], hQBA, show P₀ * (A₀ * B * Q₀) * R₀ =
        (P₀ * A₀) * B * Q₀ * R₀ by simp only [Matrix.mul_assoc], hPA]
      simp
    simpa only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_transpose, hPt, hBt, Matrix.transpose_zero, Matrix.mul_assoc] using
      congrArg Matrix.transpose h1
  set M : Matrix ι ι ℝ := P₀ * B * Q₀ * P₀
  have hP_rec : P₀ = Q₀ᵀ * B⁻¹ * M := by
    have hM_eq : M = B * Q₀ * P₀ := by
      calc M = P₀ * B * Q₀ * P₀ + (1 - P₀) * B * Q₀ * P₀ := by rw [hperp, add_zero]
        _ = B * Q₀ * P₀ := by simp [Matrix.sub_mul]
    rw [hM_eq, show Q₀ᵀ * B⁻¹ * (B * Q₀ * P₀) = Q₀ᵀ * (B⁻¹ * B) * Q₀ * P₀ by
      simp only [Matrix.mul_assoc], Matrix.inv_mul_posDef hB, Matrix.mul_one, hQ₀_orth,
      Matrix.one_mul]
  open scoped Matrix.Norms.Frobenius in
  have hM_lb : (Real.sqrt (B * B)⁻¹.trace + 1)⁻¹ ≤ ‖M‖ := by
    have hP_frob : 1 ≤ ‖P₀‖ := (sq_le_sq₀ zero_le_one (norm_nonneg P₀)).mp <| by
      rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, hPt, hPP]; linarith
    have hQt_iso : ‖Q₀ᵀ * (B⁻¹ * M)‖ = ‖B⁻¹ * M‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
          Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, Matrix.transpose_mul,
          Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Q₀ Q₀ᵀ,
          mul_eq_one_comm.mp hQ₀_orth, Matrix.one_mul]
    have hBi_frob : ‖B⁻¹‖ = Real.sqrt (B * B)⁻¹.trace := by
      have hsq : ‖B⁻¹‖ ^ 2 = (B * B)⁻¹.trace := by
        rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, Matrix.transpose_inv_symm hB,
          ← Matrix.mul_inv_rev]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    refine (inv_le_iff_one_le_mul₀' (by positivity)).mpr ?_
    calc (1 : ℝ) ≤ ‖P₀‖ := hP_frob
      _ = ‖B⁻¹ * M‖ := by rw [hP_rec, Matrix.mul_assoc Q₀ᵀ B⁻¹ M, hQt_iso]
      _ ≤ ‖B⁻¹‖ * ‖M‖ := Matrix.frobenius_norm_mul B⁻¹ M
      _ ≤ (Real.sqrt (B * B)⁻¹.trace + 1) * ‖M‖ := by
          rw [hBi_frob]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg M)
  have hM_pos : 0 < ‖M‖ := lt_of_lt_of_le (by positivity) hM_lb
  set K : Matrix ι ι ℝ := ‖M‖⁻¹ • Mᵀ
  have hMt : Mᵀ = P₀ * Q₀ᵀ * B * P₀ := by
    simp [M, Matrix.transpose_mul, hPt, hBt, Matrix.mul_assoc]
  have hPK : P₀ * K = K := by simp only [K, Matrix.mul_smul, hMt, ← Matrix.mul_assoc, hPP]
  have hKP : K * P₀ = K := by simp only [K, Matrix.smul_mul, hMt, Matrix.mul_assoc, hPP]
  have hK_frob : ‖K‖ = 1 := by
    have hMt_norm : ‖Mᵀ‖ = ‖M‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
        Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, Matrix.transpose_transpose,
        Matrix.trace_mul_comm]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le), hMt_norm,
      inv_mul_cancel₀ hM_pos.ne']
  refine ⟨Q₀ * (1 - P₀) + Q₀ * K, ?_, ?_, ?_⟩
  · open scoped Matrix.Norms.L2Operator in
    have hK_psd : (1 - Kᵀ * K).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one K).mpr
          ((Matrix.l2_opNorm_le_frobeniusNorm K).trans_eq hK_frob)
    rw [← Matrix.posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    have h1P_K : (1 - P₀) * K = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPK, sub_self]
    have hKt_1P : Kᵀ * (1 - P₀) = 0 := by
      simpa only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, hPt,
        Matrix.transpose_zero] using congrArg Matrix.transpose h1P_K
    have h1P_sq : (1 - P₀) * (1 - P₀) = 1 - P₀ := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul, hPP]; abel
    have hKtP : P₀ * Kᵀ = Kᵀ := by
      simpa only [Matrix.transpose_mul, hPt] using congrArg Matrix.transpose hKP
    have hQxtQx : 1 - (Q₀ * (1 - P₀) + Q₀ * K)ᵀ * (Q₀ * (1 - P₀) + Q₀ * K) =
        P₀ * (1 - Kᵀ * K) * P₀ᴴ := by
      rw [← Matrix.mul_add Q₀ (1 - P₀) K, Matrix.transpose_mul, Matrix.transpose_add,
        Matrix.transpose_sub, Matrix.transpose_one, hPt, Matrix.mul_assoc,
        ← Matrix.mul_assoc Q₀ᵀ Q₀, hQ₀_orth, Matrix.one_mul, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_add, h1P_sq, h1P_K, hKt_1P, Matrix.conjTranspose_eq_transpose_of_trivial, hPt]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPP]
      rw [← Matrix.mul_assoc P₀ Kᵀ, hKtP, Matrix.mul_assoc, hKP]; abel
    rw [hQxtQx]; exact hK_psd.mul_mul_conjTranspose_same P₀
  · have hKA₀ : K * A₀ = 0 := by rw [← hKP, Matrix.mul_assoc, hPA, Matrix.mul_zero]
    have hQA₀ : (Q₀ * (1 - P₀) + Q₀ * K) * A₀ = Q₀ * A₀ := by
      rw [Matrix.add_mul, Matrix.mul_assoc Q₀ (1 - P₀) A₀, Matrix.mul_assoc Q₀ K A₀,
        Matrix.sub_mul, Matrix.one_mul, hPA, sub_zero, hKA₀, Matrix.mul_zero, add_zero]
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hQA₀,
      ← Matrix.mul_assoc B Q₀ A₀, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ₀_max.2]
  · have hQP₀ : (Q₀ * (1 - P₀) + Q₀ * K) * P₀ = Q₀ * K := by
      rw [Matrix.add_mul, Matrix.mul_assoc Q₀ (1 - P₀) P₀, Matrix.mul_assoc Q₀ K P₀,
        Matrix.sub_mul, Matrix.one_mul, hPP, sub_self, Matrix.mul_zero, zero_add, hKP]
    have htr : (P₀ * B * (Q₀ * (1 - P₀) + Q₀ * K)).trace = ‖M‖ := by
      calc (P₀ * B * (Q₀ * (1 - P₀) + Q₀ * K)).trace
          = ((B * Q₀) * (P₀ * K * P₀)).trace := by
              rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hQP₀, hPK, hKP,
                ← Matrix.mul_assoc]
        _ = (M * K).trace := by
              rw [show (B * Q₀) * (P₀ * K * P₀) = (B * Q₀ * (P₀ * K)) * P₀ by
                simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
              simp only [M, Matrix.mul_assoc]
        _ = ‖M‖ := by
              simp only [K, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
                Matrix.trace_mul_comm _ Mᵀ,
                ← Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self M, sq]
              rw [← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul]
    exact htr ▸ hM_lb

private lemma buresSq_add_smul_null_proj_le {S₀ P₀ R₀ A : Matrix ι ι ℝ}
    (hS₀ : S₀.PosSemidef) (hP₀ : P₀.PosSemidef) (hPt : P₀ᵀ = P₀) (hPP : P₀ * P₀ = P₀)
    (hP_tr : 1 ≤ P₀.trace) (hAP : CFC.sqrt S₀ * P₀ = 0) (hPA : P₀ * CFC.sqrt S₀ = 0)
    (hAR : CFC.sqrt S₀ * R₀ = 1 - P₀) (hA : A.PosDef) {t : ℝ} (ht : 0 ≤ t) :
    Matrix.buresSq (S₀ + t • P₀) A ≤
      Matrix.buresSq S₀ A + t * P₀.trace - 2 * Real.sqrt t * (Real.sqrt A⁻¹.trace + 1)⁻¹ := by
  let A₀ := CFC.sqrt S₀; let B := CFC.sqrt A
  have hA₀t : A₀ᵀ = A₀ := Matrix.sqrt_transpose
  have hB : B.PosDef := Matrix.posDef_sqrt hA
  have hsqrt_sum : CFC.sqrt (S₀ + t • P₀) = A₀ + Real.sqrt t • P₀ := by
    refine (CFC.sqrt_eq_iff (S₀ + t • P₀) (A₀ + Real.sqrt t • P₀)
      (hS₀.add (hP₀.smul ht)).nonneg
      (add_nonneg (CFC.sqrt_nonneg S₀) (smul_nonneg (Real.sqrt_nonneg t) hP₀.nonneg))).mpr ?_
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, CFC.sqrt_mul_sqrt_self S₀ hS₀.nonneg,
      show A₀ * P₀ = 0 from hAP, show P₀ * A₀ = 0 from hPA, hPP, Real.mul_self_sqrt ht,
      smul_zero, add_zero, zero_add]
  obtain ⟨Qx, hQx_op, htr_0, htr_P⟩ := exists_null_contraction_nuclear_lb hA₀t hB
    Matrix.sqrt_transpose hPt hPP hP_tr hPA hAR
  rw [CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg] at htr_P
  have hnuc_sum : (CFC.sqrt (CFC.sqrt (S₀ + t • P₀) * A * CFC.sqrt (S₀ + t • P₀))).trace =
      Matrix.nuclearNorm ((A₀ + Real.sqrt t • P₀) * B) := by
    have hAt : (A₀ + Real.sqrt t • P₀) * (A₀ + Real.sqrt t • P₀)ᵀ = S₀ + t • P₀ := by
      rw [Matrix.transpose_add, Matrix.transpose_smul, hA₀t, hPt, ← hsqrt_sum,
        CFC.sqrt_mul_sqrt_self _ (hS₀.add (hP₀.smul ht)).nonneg]
    have hbr := Matrix.trace_sqrt_sqrt_mul_transpose_mul_self_eq_nuclearNorm
      (A₀ + Real.sqrt t • P₀) B
    rwa [hAt, hA.posSemidef.sqrt_mul_transpose_sqrt, Matrix.transpose_add, Matrix.transpose_smul,
      hA₀t, hPt] at hbr
  have hnuc_0 : (CFC.sqrt (CFC.sqrt S₀ * A * CFC.sqrt S₀)).trace =
      Matrix.nuclearNorm (A₀ * B) := by
    have hbr := Matrix.trace_sqrt_sqrt_mul_transpose_mul_self_eq_nuclearNorm A₀ B
    rwa [show A₀ * A₀ᵀ = S₀ from hS₀.sqrt_mul_transpose_sqrt,
      hA.posSemidef.sqrt_mul_transpose_sqrt, hA₀t] at hbr
  have hnuc_ge : Matrix.nuclearNorm (A₀ * B) + Real.sqrt t * (P₀ * B * Qx).trace ≤
      Matrix.nuclearNorm ((A₀ + Real.sqrt t • P₀) * B) := by
    have htr_Qx : (((A₀ + Real.sqrt t • P₀) * B) * Qx).trace =
        Matrix.nuclearNorm (A₀ * B) + Real.sqrt t * (P₀ * B * Qx).trace := by
      rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
        Matrix.trace_smul, smul_eq_mul, htr_0]
    rw [← htr_Qx]
    exact (le_abs_self _).trans (Matrix.abs_trace_mul_le_nuclearNorm_of_opNorm_le_one hQx_op)
  have hrt_mul := mul_le_mul_of_nonneg_left htr_P (Real.sqrt_nonneg t)
  rw [Matrix.buresSq_def, Matrix.buresSq_def, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    hnuc_sum, hnuc_0]
  linarith

/-- **Boundary repulsion**: if `μ` is finite and nonzero and `∀ x, (C x).PosDef`, then every
global minimizer of `buresBarycenterObj μ C` on `{T | T.PosSemidef}` is strictly positive
definite (`S₀.PosDef`). -/
theorem posDef_of_posSemidef_isMinOn_buresBarycenterObj {μ : Measure X} [IsFiniteMeasure μ]
    [NeZero μ] {C : X → Matrix ι ι ℝ} (hC_pd : ∀ x, (C x).PosDef)
    (hC_meas : AEStronglyMeasurable C μ) (h_int : Integrable (fun x ↦ (C x).trace) μ)
    {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosSemidef)
    (hmin : ∀ T : Matrix ι ι ℝ, T.PosSemidef →
      buresBarycenterObj μ C S₀ ≤ buresBarycenterObj μ C T) : S₀.PosDef := by
  by_contra hnot
  have hC_psd : ∀ x, (C x).PosSemidef := fun x ↦ (hC_pd x).posSemidef
  obtain ⟨P₀, R₀, hP₀, hPt, hPP, hP_tr, hAP, hPA, hAR⟩ := exists_null_proj_of_not_posDef hS₀ hnot
  let g : Matrix ι ι ℝ → ℝ := fun A ↦ (Real.sqrt A⁻¹.trace + 1)⁻¹
  have hg_cont : ContinuousOn g {A : Matrix ι ι ℝ | A.PosDef} := fun A hA ↦
    (((Real.continuous_sqrt.continuousAt.comp (continuous_matrix_trace.continuousAt.comp
      (continuousAt_id.matrix_inv hA.det_pos.ne'))).add continuousAt_const).inv₀
      (ne_of_gt (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one))).continuousWithinAt
  have hc_int : Integrable (fun x ↦ g (C x)) μ :=
    (integrable_const (1 : ℝ)).mono' (aestronglyMeasurable_comp_on hg_cont hC_pd hC_meas)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (by dsimp [g]; positivity)]
        exact inv_le_one_of_one_le₀ (by linarith [Real.sqrt_nonneg (C x)⁻¹.trace]))
  set Ic : ℝ := ∫ x, g (C x) ∂μ
  have hIc_pos : 0 < Ic := integral_pos_of_forall_pos hc_int fun x ↦ by dsimp [g]; positivity
  have hden_pos : 0 < P₀.trace * μ.real Set.univ + 1 := by
    have hPtr_nn : 0 ≤ P₀.trace := by linarith
    positivity
  set r : ℝ := Ic / (P₀.trace * μ.real Set.univ + 1)
  have hr_pos : 0 < r := div_pos hIc_pos hden_pos
  set t : ℝ := r ^ 2
  have ht_nn : 0 ≤ t := sq_nonneg r
  have hS_pert : (S₀ + t • P₀).PosSemidef := hS₀.add (hP₀.smul ht_nn)
  have hint₀ := integrable_buresSq hS₀ hC_psd hC_meas h_int
  have hint₀_add : Integrable (fun x ↦ Matrix.buresSq S₀ (C x) + t * P₀.trace) μ :=
    hint₀.add (integrable_const (t * P₀.trace))
  have hint_le : ∫ x, Matrix.buresSq (S₀ + t • P₀) (C x) ∂μ ≤
      ∫ x, (Matrix.buresSq S₀ (C x) + t * P₀.trace - 2 * Real.sqrt t * g (C x)) ∂μ :=
    integral_mono (integrable_buresSq hS_pert hC_psd hC_meas h_int)
      (hint₀_add.sub (hc_int.const_mul (2 * Real.sqrt t))) fun x ↦
        buresSq_add_smul_null_proj_le hS₀ hP₀ hPt hPP hP_tr hAP hPA hAR (hC_pd x) ht_nn
  rw [integral_sub hint₀_add (hc_int.const_mul _), integral_add hint₀ (integrable_const _),
    integral_const, integral_const_mul, smul_eq_mul, Real.sqrt_sq hr_pos.le] at hint_le
  have hprod_lt : r * (P₀.trace * μ.real Set.univ) < Ic := by
    nlinarith [div_mul_cancel₀ Ic hden_pos.ne']
  have hlt : buresBarycenterObj μ C (S₀ + t • P₀) < buresBarycenterObj μ C S₀ := by
    simp only [buresBarycenterObj_apply] at hint_le ⊢
    have : t * (P₀.trace * μ.real Set.univ) = r * (r * (P₀.trace * μ.real Set.univ)) := by
      simp [t, sq]; ring
    nlinarith
  exact hlt.not_ge (hmin _ hS_pert)

/-- **Existence and uniqueness of a `PosDef` covariance barycenter minimizing over all
`PosSemidef` matrices**. -/
theorem existsUnique_posDef_le_posSemidef_buresBarycenterObj {μ : Measure X} [IsFiniteMeasure μ]
    [NeZero μ] {C : X → Matrix ι ι ℝ} (hC_pd : ∀ x, (C x).PosDef)
    (hC_meas : AEStronglyMeasurable C μ) (h_int : Integrable (fun x ↦ (C x).trace) μ) :
    ∃! S : Matrix ι ι ℝ, S.PosDef ∧
      ∀ T : Matrix ι ι ℝ, T.PosSemidef → buresBarycenterObj μ C S ≤ buresBarycenterObj μ C T := by
  obtain ⟨S₀, hS₀_psd, hS₀_min⟩ := exists_posSemidef_isMinOn_buresBarycenterObj
    (fun x ↦ (hC_pd x).posSemidef) hC_meas h_int
  have hS₀_pd := posDef_of_posSemidef_isMinOn_buresBarycenterObj hC_pd hC_meas h_int hS₀_psd hS₀_min
  exact ⟨S₀, ⟨hS₀_pd, hS₀_min⟩, fun S' ⟨hS'_pd, hS'_min⟩ ↦
    eq_of_posDef_isMinOn_buresBarycenterObj hC_pd hC_meas h_int hS'_pd hS₀_pd
      (fun T hT ↦ hS'_min T hT.posSemidef) (fun T hT ↦ hS₀_min T hT.posSemidef)⟩

/-- **Existence and uniqueness of a `PosDef` covariance barycenter on `{S | S.PosDef}`**. -/
theorem existsUnique_posDef_isMin_buresBarycenterObj {μ : Measure X} [IsFiniteMeasure μ]
    [NeZero μ] {C : X → Matrix ι ι ℝ} (hC_pd : ∀ x, (C x).PosDef)
    (hC_meas : AEStronglyMeasurable C μ) (h_int : Integrable (fun x ↦ (C x).trace) μ) :
    ∃! S : Matrix ι ι ℝ, S.PosDef ∧
      ∀ T : Matrix ι ι ℝ, T.PosDef → buresBarycenterObj μ C S ≤ buresBarycenterObj μ C T := by
  obtain ⟨S₀, ⟨hS₀_pd, hS₀_min⟩, _⟩ :=
    existsUnique_posDef_le_posSemidef_buresBarycenterObj hC_pd hC_meas h_int
  exact ⟨S₀, ⟨hS₀_pd, fun T hT ↦ hS₀_min T hT.posSemidef⟩, fun S' ⟨hS'_pd, hS'_min⟩ ↦
    eq_of_posDef_isMinOn_buresBarycenterObj hC_pd hC_meas h_int hS'_pd hS₀_pd hS'_min
      (fun T hT ↦ hS₀_min T hT.posSemidef)⟩

/-- **Existence and uniqueness on the entire `PosSemidef` cone** when `∀ x, (C x).PosDef`. -/
theorem existsUnique_posSemidef_isMin_buresBarycenterObj {μ : Measure X} [IsFiniteMeasure μ]
    [NeZero μ] {C : X → Matrix ι ι ℝ} (hC_pd : ∀ x, (C x).PosDef)
    (hC_meas : AEStronglyMeasurable C μ) (h_int : Integrable (fun x ↦ (C x).trace) μ) :
    ∃! S : Matrix ι ι ℝ, S.PosSemidef ∧
      ∀ T : Matrix ι ι ℝ, T.PosSemidef → buresBarycenterObj μ C S ≤ buresBarycenterObj μ C T := by
  obtain ⟨S₀, ⟨hS₀_pd, hS₀_min⟩, huniq⟩ :=
    existsUnique_posDef_le_posSemidef_buresBarycenterObj hC_pd hC_meas h_int
  exact ⟨S₀, ⟨hS₀_pd.posSemidef, hS₀_min⟩, fun S' ⟨hS'_psd, hS'_min⟩ ↦
    huniq S' ⟨posDef_of_posSemidef_isMinOn_buresBarycenterObj hC_pd hC_meas h_int hS'_psd hS'_min,
      hS'_min⟩⟩

/-- **Constant-covariance evaluation**: when `∀ x, C x = S₀` (`S₀.PosSemidef`),
`buresBarycenterObj μ C S₀ = 0`. -/
theorem buresBarycenterObj_const_self (μ : Measure X) {C : X → Matrix ι ι ℝ}
    {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosSemidef) (hC : ∀ x, C x = S₀) :
    buresBarycenterObj μ C S₀ = 0 := by
  simp [buresBarycenterObj_apply, hC, hS₀]

/-- **Constant-covariance minimizer characterization**: if `∀ x, C x = S₀` (`S₀.PosSemidef`) on
a finite nonzero measure space, a PSD matrix `S` minimizes `buresBarycenterObj μ C` over
`{T | T.PosSemidef}` if and only if `S = S₀`. -/
theorem isMin_buresBarycenterObj_const_iff {μ : Measure X} [IsFiniteMeasure μ] [NeZero μ]
    {C : X → Matrix ι ι ℝ} {S₀ S : Matrix ι ι ℝ} (hS₀ : S₀.PosSemidef) (hS : S.PosSemidef)
    (hC : ∀ x, C x = S₀) :
    (∀ T : Matrix ι ι ℝ, T.PosSemidef →
      buresBarycenterObj μ C S ≤ buresBarycenterObj μ C T) ↔ S = S₀ := by
  have heval (T : Matrix ι ι ℝ) :
      buresBarycenterObj μ C T = μ.real Set.univ * Matrix.buresSq T S₀ := by
    simp [buresBarycenterObj_apply, hC, integral_const, smul_eq_mul]
  have hm_pos : 0 < μ.real Set.univ :=
    ENNReal.toReal_pos (NeZero.ne _) (measure_ne_top μ Set.univ)
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · have hle := hmin S₀ hS₀
    rw [buresBarycenterObj_const_self μ hS₀ hC, heval S] at hle
    exact (Matrix.buresSq_eq_zero_iff hS hS₀).mp <|
      (mul_eq_zero.mp (le_antisymm hle (mul_nonneg hm_pos.le (Matrix.buresSq_nonneg hS hS₀))))
        |>.resolve_left hm_pos.ne'
  · rintro rfl T hT
    rw [buresBarycenterObj_const_self μ hS₀ hC, heval T]
    exact mul_nonneg hm_pos.le (Matrix.buresSq_nonneg hT hS₀)

end Barycenter

section FinTwoWitness

private def witnessCov₁ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then if i = 0 then 2 else 1 else 0

private def witnessCov₂ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

private lemma fin_two_ne_zero {x : Fin 2 → ℝ} (hx : x ≠ 0) : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
  by_contra hc; push Not at hc; exact hx (funext fun i ↦ by fin_cases i <;> simp [hc])

private lemma posDef_witnessCov₁ : witnessCov₁.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, fun x hx ↦ ?_⟩
  have hquad : star x ⬝ᵥ (witnessCov₁ *ᵥ x) = 2 * x 0 ^ 2 + x 1 ^ 2 := by
    simp [witnessCov₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [hquad]
  rcases fin_two_ne_zero hx with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1)]
  · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0)]

private lemma posDef_witnessCov₂ : witnessCov₂.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, fun x hx ↦ ?_⟩
  have hquad : star x ⬝ᵥ (witnessCov₂ *ᵥ x) = x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by
    simp [witnessCov₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [hquad]
  rcases fin_two_ne_zero hx with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
  · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0), sq_nonneg (x 0 + x 1)]

/-- **Non-commuting `2 × 2` positive-definite witness**: there exist two non-commuting positive
definite `2 × 2` matrices `A₁, A₂` with `0 < Matrix.buresSq A₁ A₂` whose uniform two-point
covariance field on `Bool` admits a unique positive-definite Bures–Wasserstein barycenter
minimizing `buresBarycenterObj` over all `2 × 2` positive semidefinite matrices. -/
theorem existsUnique_buresBarycenter_noncomm_fin_two :
    ∃ A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ,
      A₁.PosDef ∧ A₂.PosDef ∧ A₁ * A₂ ≠ A₂ * A₁ ∧ 0 < Matrix.buresSq A₁ A₂ ∧
        ∃! S : Matrix (Fin 2) (Fin 2) ℝ, S.PosDef ∧
          ∀ T : Matrix (Fin 2) (Fin 2) ℝ, T.PosSemidef →
            buresBarycenterObj (Measure.count : Measure Bool)
              (fun b : Bool ↦ if b then A₁ else A₂) S ≤
            buresBarycenterObj (Measure.count : Measure Bool)
              (fun b : Bool ↦ if b then A₁ else A₂) T := by
  refine ⟨witnessCov₁, witnessCov₂, posDef_witnessCov₁, posDef_witnessCov₂, ?_, ?_, ?_⟩
  · intro hcomm
    have h01 := congrFun (congrFun hcomm 0) 1
    simp [witnessCov₁, witnessCov₂, Matrix.mul_apply, Fin.sum_univ_two] at h01
  · refine lt_of_le_of_ne (Matrix.buresSq_nonneg posDef_witnessCov₁.posSemidef
      posDef_witnessCov₂.posSemidef) fun h0 ↦ ?_
    have h01 := congrFun (congrFun ((Matrix.buresSq_eq_zero_iff posDef_witnessCov₁.posSemidef
      posDef_witnessCov₂.posSemidef).mp h0.symm) 0) 1
    simp [witnessCov₁, witnessCov₂] at h01
  · exact existsUnique_posDef_le_posSemidef_buresBarycenterObj
      (fun b ↦ by cases b <;> [exact posDef_witnessCov₂; exact posDef_witnessCov₁])
      (measurable_of_countable _).aestronglyMeasurable Integrable.of_finite

end FinTwoWitness

end MeasureTheory

end
