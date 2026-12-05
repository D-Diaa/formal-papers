/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.MatrixHardy

import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Existence and Backward Uniqueness of Outer Matrix Hardy Spectral Factorization

This module establishes transposition compatibility, disk-level inverse lifting, unitary uniqueness
of backward outer matrix Hardy factors, and the existence of both forward (`h * hᴴ = w`) and
backward (`h_sharpᴴ * h_sharp = w`) outer matrix Hardy spectral factorizations for almost everywhere
positive-definite integrable matrix weights `w` with integrable inverse on `UnitAddCircle`.

## Main declarations

- `Matrix.boundaryHardy_transpose`, `Matrix.diskHardy_transpose`,
  `Matrix.isOuterMatrixHardy_transpose_iff`: transposition compatibility for matrix Hardy functions.
- `Matrix.diskHardy_mul_eq_one_of_boundaryHardy_mul_eq_one_ae`: lifting a.e. boundary matrix
  inverses to the open unit disk.
- `Matrix.IsOuterMatrixHardy.exists_left_unitary_mul_ae`,
  `Matrix.IsOuterMatrixHardy.exists_left_unitary_mul_ae_and_inv`: uniqueness of backward outer
  matrix Hardy factors up to a constant left unitary matrix.
- `Matrix.exists_backward_outer_factorization`, `Matrix.exists_forward_outer_factorization`,
  `Matrix.exists_outer_spectral_factorization`: proved under standard Lean axioms, existence of
  forward and backward outer
  matrix Hardy spectral factorizations via innovation subspaces and Jensen's mean-value equality.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace ComplexOrder Matrix.Norms.Frobenius

namespace Matrix

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

/-! ### Transposition, disk inverses, and backward outer uniqueness -/

section TransposeAndDiskInv

variable {l m n : Type*}

/-- Boundary values commute with matrix transposition. -/
@[simp]
theorem boundaryHardy_transpose (F : Matrix m n TauCeti.HardySpace) (t : UnitAddCircle) :
    Fᵀ.boundaryHardy t = (F.boundaryHardy t)ᵀ := by
  ext i j
  rw [Matrix.transpose_apply, boundaryHardy_apply, boundaryHardy_apply, Matrix.transpose_apply]

/-- Disk extensions commute with matrix transposition. -/
@[simp]
theorem diskHardy_transpose (F : Matrix m n TauCeti.HardySpace) (z : ℂ) :
    Fᵀ.diskHardy z = (F.diskHardy z)ᵀ := by
  ext i j
  rw [Matrix.transpose_apply, diskHardy_apply, diskHardy_apply, Matrix.transpose_apply]

/-- Transposition preserves the outer matrix Hardy property. -/
theorem isOuterMatrixHardy_transpose_iff {d : Type*} [Fintype d] [DecidableEq d]
    {F : Matrix d d TauCeti.HardySpace} :
    IsOuterMatrixHardy Fᵀ ↔ IsOuterMatrixHardy F := by
  simp only [isOuterMatrixHardy_iff, boundaryHardy_transpose, diskHardy_transpose,
    Matrix.det_transpose]

/-- If `F.boundaryHardy t * G.boundaryHardy t = 1` almost everywhere on the circle, then
`F.diskHardy z * G.diskHardy z = 1` for every `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem diskHardy_mul_eq_one_of_boundaryHardy_mul_eq_one_ae {d : Type*} [Fintype d] [DecidableEq d]
    {F G : Matrix d d TauCeti.HardySpace}
    (h_mul : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      F.boundaryHardy t * G.boundaryHardy t = 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    F.diskHardy z * G.diskHardy z = 1 := by
  let U : UnitAddCircle → Matrix d d ℂ := fun _ ↦ 1
  have hU_ae : U =ᵐ[μT] fun t ↦ F.boundaryHardy t * G.boundaryHardy t :=
    h_mul.mono fun _ ht ↦ ht.symm
  have hU_mem : ∀ i j, MemLp (fun t ↦ U t i j) 2 μT := fun _ _ ↦ memLp_const _
  let H : Matrix d d TauCeti.HardySpace := liftMulBoundaryHardy F G U hU_ae hU_mem
  have hdisk := diskHardy_liftMulBoundaryHardy F G U hU_ae hU_mem hz
  change H.diskHardy z = F.diskHardy z * G.diskHardy z at hdisk
  rw [← hdisk]; ext i j
  rw [diskHardy_apply, TauCeti.HardySpace.diskFunction_def]
  have hcoeff (k : ℕ) : fourierCoeff ((H i j : TauCeti.HardySpace) : L2T) k =
      if k = 0 then (1 : Matrix d d ℂ) i j else 0 := by
    have hc := congrFun (congrFun
      (hardyCoeff_liftMulBoundaryHardy_eq_fourierCoeff F G U hU_ae hU_mem k) i) j
    rw [hardyCoeff_apply, Matrix.of_apply] at hc; rw [hc]
    by_cases hk : k = 0
    · subst hk; simp [U, fourierCoeff]
    · simp only [hk, ↓reduceIte, U, fourierCoeff, smul_eq_mul]
      have h0 := congrFun (fourierCoeff_fourier (T := 1) 0) (k : ℤ)
      rw [fourierCoeff] at h0
      simp only [fourier_zero, smul_eq_mul, mul_one, Pi.single_apply,
        show (k : ℤ) ≠ 0 by omega, ↓reduceIte] at h0
      rw [integral_mul_const, h0, zero_mul]
  rw [tsum_eq_single 0 fun k hk ↦ by simp [hcoeff k, hk]]; simpa using hcoeff 0

/-- **Uniqueness of backward outer matrix Hardy factors up to a constant left unitary factor.**
If `h` and `h₀` are outer matrix Hardy functions where `h₀` admits a matrix Hardy boundary inverse
`h₀_inv` and `hᴴ * h = h₀ᴴ * h₀` a.e., then there exists a constant unitary matrix
`U₀ ∈ Matrix.unitaryGroup d ℂ` such that `h.boundaryHardy t = U₀ * h₀.boundaryHardy t` a.e. -/
theorem IsOuterMatrixHardy.exists_left_unitary_mul_ae {d : Type*} [Fintype d] [DecidableEq d]
    {h h₀ h₀_inv : Matrix d d TauCeti.HardySpace}
    (hh : IsOuterMatrixHardy h) (hh₀ : IsOuterMatrixHardy h₀)
    (h₀_mul : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      h₀.boundaryHardy t * h₀_inv.boundaryHardy t = 1)
    (h_eq : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      (h.boundaryHardy t)ᴴ * h.boundaryHardy t = (h₀.boundaryHardy t)ᴴ * h₀.boundaryHardy t) :
    ∃ U₀ : Matrix.unitaryGroup d ℂ,
      ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        h.boundaryHardy t = (U₀ : Matrix d d ℂ) * h₀.boundaryHardy t := by
  have h₀_mul_T : ∀ᵐ t ∂μT, h₀ᵀ.boundaryHardy t * h₀_invᵀ.boundaryHardy t = 1 :=
    h₀_mul.mono fun _ ht ↦ by
      rw [boundaryHardy_transpose, boundaryHardy_transpose, ← Matrix.transpose_mul,
        mul_eq_one_comm.mp ht, Matrix.transpose_one]
  have hconj (A : Matrix d d ℂ) : Aᵀ * (Aᵀ)ᴴ = (Aᴴ * A)ᵀ := by
    ext i j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]
  have h_eq_T : ∀ᵐ t ∂μT, hᵀ.boundaryHardy t * (hᵀ.boundaryHardy t)ᴴ =
      h₀ᵀ.boundaryHardy t * (h₀ᵀ.boundaryHardy t)ᴴ :=
    h_eq.mono fun _ ht ↦ by rw [boundaryHardy_transpose, boundaryHardy_transpose, hconj, hconj, ht]
  obtain ⟨V₀, hV₀⟩ := (isOuterMatrixHardy_transpose_iff.mpr hh).exists_unitary_mul_ae
    (isOuterMatrixHardy_transpose_iff.mpr hh₀) h₀_mul_T h_eq_T
  have hU₀_mem : ((V₀ : Matrix d d ℂ)ᵀ) ∈ Matrix.unitaryGroup d ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    have hV_unit := Matrix.mem_unitaryGroup_iff'.mp V₀.prop
    ext i j
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm, mul_comm]
      using congrFun (congrFun hV_unit j) i
  exact ⟨⟨(V₀ : Matrix d d ℂ)ᵀ, hU₀_mem⟩, hV₀.mono fun _ ht ↦ by
    simpa [boundaryHardy_transpose, Matrix.transpose_mul] using congrArg Matrix.transpose ht⟩

/-- Symmetric uniqueness corollary for backward outer matrix Hardy factors: when both `h` and `h₀`
admit boundary inverses `h_inv` and `h₀_inv`, the constant left unitary `U₀` satisfies both
`h = U₀ * h₀` and `h_inv = h₀_inv * U₀ᴴ` almost everywhere. -/
theorem IsOuterMatrixHardy.exists_left_unitary_mul_ae_and_inv {d : Type*} [Fintype d]
    [DecidableEq d] {h h₀ h_inv h₀_inv : Matrix d d TauCeti.HardySpace}
    (hh : IsOuterMatrixHardy h) (hh₀ : IsOuterMatrixHardy h₀)
    (h_mul : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      h.boundaryHardy t * h_inv.boundaryHardy t = 1)
    (h₀_mul : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      h₀.boundaryHardy t * h₀_inv.boundaryHardy t = 1)
    (h_eq : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      (h.boundaryHardy t)ᴴ * h.boundaryHardy t = (h₀.boundaryHardy t)ᴴ * h₀.boundaryHardy t) :
    ∃ U₀ : Matrix.unitaryGroup d ℂ,
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        h.boundaryHardy t = (U₀ : Matrix d d ℂ) * h₀.boundaryHardy t) ∧
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        h_inv.boundaryHardy t = h₀_inv.boundaryHardy t * (U₀ : Matrix d d ℂ)ᴴ) := by
  obtain ⟨U₀, hU₀⟩ := hh.exists_left_unitary_mul_ae hh₀ h₀_mul h_eq
  refine ⟨U₀, hU₀, ?_⟩
  filter_upwards [hU₀, h_mul, h₀_mul] with t ht htm ht₀m
  have hU₀_inv' : (U₀ : Matrix d d ℂ)ᴴ * (U₀ : Matrix d d ℂ) = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U₀.prop
  calc h_inv.boundaryHardy t
      = (h₀_inv.boundaryHardy t * h₀.boundaryHardy t) * h_inv.boundaryHardy t := by
        rw [mul_eq_one_comm.mp ht₀m, one_mul]
    _ = h₀_inv.boundaryHardy t * (U₀ : Matrix d d ℂ)ᴴ *
          (((U₀ : Matrix d d ℂ) * h₀.boundaryHardy t) * h_inv.boundaryHardy t) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (U₀ : Matrix d d ℂ)ᴴ, hU₀_inv', Matrix.one_mul]
    _ = h₀_inv.boundaryHardy t * (U₀ : Matrix d d ℂ)ᴴ := by rw [← ht, htm, mul_one]

end TransposeAndDiskInv

/-! ### Existence of outer matrix Hardy spectral factorization -/

section Existence

variable {d : Type*} [Fintype d]

private lemma norm_toLp_mulVec_le (B : Matrix d d ℂ) (v : d → ℂ) :
    ‖WithLp.toLp 2 (B *ᵥ v)‖ ≤ √(∑ i : d, ∑ j : d, ‖B i j‖ ^ 2) * ‖WithLp.toLp 2 v‖ := by
  have hsq : ‖WithLp.toLp 2 (B *ᵥ v)‖ ^ 2 ≤
      (∑ i : d, ∑ j : d, ‖B i j‖ ^ 2) * ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    have htri : ‖∑ j : d, B i j * v j‖ ≤ ∑ j : d, ‖B i j‖ * ‖v j‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ norm_mul _ _)
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖B i j‖) (fun j ↦ ‖v j‖))
  have hnn : 0 ≤ √(∑ i : d, ∑ j : d, ‖B i j‖ ^ 2) * ‖WithLp.toLp 2 v‖ := by positivity
  have hrhs : (√(∑ i : d, ∑ j : d, ‖B i j‖ ^ 2) * ‖WithLp.toLp 2 v‖) ^ 2 =
      (∑ i : d, ∑ j : d, ‖B i j‖ ^ 2) * ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  nlinarith [norm_nonneg (WithLp.toLp 2 (B *ᵥ v)), hsq, hrhs, hnn]

private lemma cfc_sqrt_eq_cfc_real_sqrt [DecidableEq d] {A : Matrix d d ℂ} (hA : A.PosSemidef) :
    open scoped MatrixOrder in CFC.sqrt A = cfc Real.sqrt A := by
  open scoped MatrixOrder in
  rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ A]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : 0 ≤ x
  · simp [Real.coe_toNNReal', hx]
  · have hle : x ≤ 0 := le_of_not_ge hx
    simp [Real.coe_toNNReal', hle, Real.sqrt_eq_zero_of_nonpos hle]

private lemma aestronglyMeasurable_cfc_sqrt [DecidableEq d] {w : UnitAddCircle → Matrix d d ℂ}
    (hw_pos : ∀ᵐ t ∂μT, (w t).PosDef)
    (hw_meas : ∀ i j, AEStronglyMeasurable (fun t ↦ w t i j) μT) :
    AEStronglyMeasurable (fun t ↦ cfc Real.sqrt (w t)) μT := by
  open scoped MatrixOrder Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ (Matrix d d ℂ) := Matrix.l2OpNormedAlgebraReal
  have hw_m : AEMeasurable w μT := (Matrix.measurable_of d d ℂ).comp_aemeasurable
    (AEMeasurable.of_eval fun i ↦ AEMeasurable.of_eval fun j ↦ (hw_meas i j).aemeasurable)
  exact (((CFC.measurable_sqrt (A := Matrix d d ℂ)).comp_aemeasurable hw_m).congr
    (hw_pos.mono fun _ ht ↦ cfc_sqrt_eq_cfc_real_sqrt ht.posSemidef)).aestronglyMeasurable

private lemma trace_re_mul_conjTranspose (M : Matrix d d ℂ) :
    (M * Mᴴ).trace.re = ∑ i : d, ∑ j : d, ‖M i j‖ ^ 2 := by
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
    Complex.ofReal_re]

private lemma sum_sq_cfc_sqrt [DecidableEq d] {A : Matrix d d ℂ} (hA : A.PosSemidef) :
    ∑ i : d, ∑ j : d, ‖cfc Real.sqrt A i j‖ ^ 2 = A.trace.re := by
  rw [← trace_re_mul_conjTranspose, hA.isHermitian_cfc_sqrt.eq, hA.cfc_sqrt_mul_self]

private lemma frobenius_norm_sq (M : Matrix d d ℂ) :
    ‖M‖ ^ 2 = ∑ i : d, ∑ j : d, ‖M i j‖ ^ 2 := by
  have hnn : 0 ≤ ∑ i : d, ∑ j : d, ‖M i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdef : ‖M‖ = (∑ i : d, ∑ j : d, ‖M i j‖ ^ 2) ^ (1 / 2 : ℝ) := by
    simpa using Matrix.frobenius_norm_def M
  rw [hdef, ← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]

private lemma exists_mulInvSqrt_fourierCoeff_clm [DecidableEq d]
    {w : UnitAddCircle → Matrix d d ℂ} (hw_pos : ∀ᵐ t ∂μT, (w t).PosDef)
    (hw_inv_int : ∀ i j, Integrable (fun t ↦ (w t)⁻¹ i j) μT) :
    (∀ g : Lp (EuclideanSpace ℂ d) 2 μT,
      Integrable (fun t ↦ WithLp.toLp 2 (cfc Real.sqrt (w t)⁻¹ *ᵥ (g t).ofLp)) μT) ∧
    ∀ m : ℤ, ∃ L : Lp (EuclideanSpace ℂ d) 2 μT →L[ℂ] EuclideanSpace ℂ d,
      ∀ g, L g = fourierCoeff (fun t ↦ WithLp.toLp 2 (cfc Real.sqrt (w t)⁻¹ *ᵥ (g t).ofLp)) m := by
  have hw_inv_pos : ∀ᵐ t ∂μT, (w t)⁻¹.PosDef := hw_pos.mono fun _ ht ↦ ht.inv
  have hB_meas : AEStronglyMeasurable (fun t ↦ cfc Real.sqrt (w t)⁻¹) μT :=
    aestronglyMeasurable_cfc_sqrt hw_inv_pos fun i j ↦ (hw_inv_int i j).aestronglyMeasurable
  let fB : UnitAddCircle → ℝ := fun t ↦ √(∑ i : d, ∑ j : d, ‖cfc Real.sqrt (w t)⁻¹ i j‖ ^ 2)
  have hfB_mem : MemLp fB 2 μT := by
    have hfB_m : AEStronglyMeasurable fB μT := by
      have hc : Continuous fun M : Matrix d d ℂ ↦ √(∑ i : d, ∑ j : d, ‖M i j‖ ^ 2) :=
        Real.continuous_sqrt.comp <| continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _
          fun j _ ↦ (continuous_norm.comp ((continuous_apply j).comp (continuous_apply i))).pow 2
      exact hc.comp_aestronglyMeasurable hB_meas
    rw [memLp_two_iff_integrable_sq_norm hfB_m]
    have hsq_ae : (fun t ↦ ‖fB t‖ ^ 2) =ᵐ[μT] fun t ↦ ((w t)⁻¹).trace.re :=
      hw_inv_pos.mono fun t ht ↦ by
        dsimp only [fB]
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        exact sum_sq_cfc_sqrt ht.posSemidef
    have htr_int : Integrable (fun t ↦ ((w t)⁻¹).trace.re) μT := by
      simp only [Matrix.trace, Complex.re_sum]
      exact integrable_finsetSum Finset.univ fun i _ ↦ by
        simpa [Matrix.diag_apply] using Complex.reCLM.integrable_comp (hw_inv_int i i)
    exact htr_int.congr hsq_ae.symm
  let mulInv (g : Lp (EuclideanSpace ℂ d) 2 μT) : UnitAddCircle → EuclideanSpace ℂ d :=
    fun t ↦ WithLp.toLp 2 (cfc Real.sqrt (w t)⁻¹ *ᵥ (g t).ofLp)
  have hmulInv_int (g : Lp (EuclideanSpace ℂ d) 2 μT) : Integrable (mulInv g) μT := by
    have hcont : Continuous fun p : Matrix d d ℂ × EuclideanSpace ℂ d ↦
        WithLp.toLp 2 (p.1 *ᵥ p.2.ofLp) :=
      (PiLp.continuous_toLp 2 (fun _ : d ↦ ℂ)).comp <| continuous_pi fun i ↦
        continuous_finsetSum _ fun j _ ↦
          ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).mul
            ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd))
    exact (hfB_mem.integrable_mul (Lp.memLp g).norm).mono'
      (hcont.comp_aestronglyMeasurable (hB_meas.prodMk (Lp.aestronglyMeasurable g)))
      (Eventually.of_forall fun t ↦ norm_toLp_mulVec_le (cfc Real.sqrt (w t)⁻¹) (g t).ofLp)
  refine ⟨hmulInv_int, fun m ↦ ?_⟩
  let lin : Lp (EuclideanSpace ℂ d) 2 μT →ₗ[ℂ] EuclideanSpace ℂ d :=
    { toFun := fun g ↦ fourierCoeff (mulInv g) m
      map_add' := fun g₁ g₂ ↦ by
        have hae : mulInv (g₁ + g₂) =ᵐ[μT] fun t ↦ mulInv g₁ t + mulInv g₂ t :=
          (Lp.coeFn_add g₁ g₂).mono fun t ht ↦ by
            ext i; change (cfc Real.sqrt (w t)⁻¹ *ᵥ ((g₁ + g₂) t).ofLp) i = _
            rw [ht, Pi.add_apply, WithLp.ofLp_add, Matrix.mulVec_add, Pi.add_apply]; rfl
        rw [fourierCoeff_congr_ae hae]; simp only [fourierCoeff, smul_add]
        exact integral_add ((hmulInv_int g₁).fourier_smul (-m)) ((hmulInv_int g₂).fourier_smul (-m))
      map_smul' := fun c g ↦ by
        have hae : mulInv (c • g) =ᵐ[μT] fun t ↦ c • mulInv g t :=
          (Lp.coeFn_smul c g).mono fun t ht ↦ by
            ext i; change (cfc Real.sqrt (w t)⁻¹ *ᵥ ((c • g) t).ofLp) i = _
            rw [ht, Pi.smul_apply, WithLp.ofLp_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
            rfl
        rw [fourierCoeff_congr_ae hae]
        simp only [fourierCoeff, RingHom.id_apply, smul_comm (fourier (-m) _) c]
        exact integral_smul c _ }
  refine ⟨lin.mkContinuous ‖hfB_mem.toLp fB‖ fun g ↦ ?_, fun _ ↦ rfl⟩
  change ‖∫ t, fourier (-m) t • mulInv g t ∂μT‖ ≤ ‖hfB_mem.toLp fB‖ * ‖g‖
  have hle1 : ‖∫ t, fourier (-m) t • mulInv g t ∂μT‖ ≤ ∫ t, fB t * ‖g t‖ ∂μT :=
    (norm_integral_le_integral_norm _).trans <|
      integral_mono ((hmulInv_int g).fourier_smul (-m)).norm
        (hfB_mem.integrable_mul (Lp.memLp g).norm) fun t ↦ by
          rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
          exact norm_toLp_mulVec_le (cfc Real.sqrt (w t)⁻¹) (g t).ofLp
  have hle2 : ∫ t, fB t * ‖g t‖ ∂μT ≤ ‖hfB_mem.toLp fB‖ * ‖g‖ := by
    have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    have h1 : ∫ t, fB t * ‖g t‖ ∂μT = ∫ t, ‖(hfB_mem.toLp fB) t‖ * ‖g t‖ ∂μT :=
      integral_congr_ae (hfB_mem.coeFn_toLp.mono fun t ht ↦ by
        dsimp only; rw [ht, Real.norm_of_nonneg (Real.sqrt_nonneg _)])
    have hmem1 : MemLp (fun t ↦ ‖(hfB_mem.toLp fB) t‖) (ENNReal.ofReal 2) μT := by
      rw [← h2eq]; exact (Lp.memLp (hfB_mem.toLp fB)).norm
    have hmem2 : MemLp (fun t ↦ ‖g t‖) (ENNReal.ofReal 2) μT := by
      rw [← h2eq]; exact (Lp.memLp g).norm
    have hcs := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      hmem1 hmem2
    have hnorm1 : (∫ t, ‖(hfB_mem.toLp fB) t‖ ^ (2 : ℝ) ∂μT) ^ (1 / (2 : ℝ)) =
        ‖hfB_mem.toLp fB‖ := by
      rw [← Real.sqrt_eq_rpow]
      simpa only [Real.rpow_two, Lp.integral_norm_sq_eq_norm_sq] using
        Real.sqrt_sq (norm_nonneg (hfB_mem.toLp fB))
    have hnorm2 : (∫ t, ‖g t‖ ^ (2 : ℝ) ∂μT) ^ (1 / (2 : ℝ)) = ‖g‖ := by
      rw [← Real.sqrt_eq_rpow]
      simpa only [Real.rpow_two, Lp.integral_norm_sq_eq_norm_sq] using Real.sqrt_sq (norm_nonneg g)
    have hle' : ∫ t, ‖(hfB_mem.toLp fB) t‖ * ‖g t‖ ∂μT ≤
        (∫ t, ‖(hfB_mem.toLp fB) t‖ ^ (2 : ℝ) ∂μT) ^ (1 / (2 : ℝ)) *
          (∫ t, ‖g t‖ ^ (2 : ℝ) ∂μT) ^ (1 / (2 : ℝ)) := by
      simpa [Real.norm_of_nonneg (norm_nonneg _)] using hcs
    rw [h1]; exact hle'.trans_eq (congrArg₂ (· * ·) hnorm1 hnorm2)
  exact hle1.trans hle2

private lemma fourierCoeff_fourier_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (k m : ℤ) (v : E) :
    fourierCoeff (fun t : UnitAddCircle ↦ fourier k t • v) m =
      (if m = k then (1 : ℂ) else 0) • v := by
  simp only [fourierCoeff, smul_smul, ← fourier_add]; rw [integral_smul_const]
  have h0 := congrFun (fourierCoeff_fourier (T := 1) k) m; rw [fourierCoeff] at h0
  rw [show ∫ t : UnitAddCircle, fourier (-m + k) t ∂μT = if m = k then 1 else 0 by
    simpa [smul_eq_mul, ← fourier_add, Pi.single_apply, eq_comm] using h0.symm]

private lemma memLp_fourier_smul_lp (k : ℤ) (v : Lp (EuclideanSpace ℂ d) 2 μT) :
    MemLp (fun t ↦ fourier k t • v t) 2 μT :=
  MemLp.mono' (Lp.memLp v).norm
    ((fourier k).continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable v))
    (Eventually.of_forall fun t ↦ by rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul])

private def shiftFourier (k : ℤ) :
    Lp (EuclideanSpace ℂ d) 2 μT →L[ℂ] Lp (EuclideanSpace ℂ d) 2 μT :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ (memLp_fourier_smul_lp k v).toLp _
      map_add' := fun u v ↦ Lp.ext <| by
        filter_upwards [(memLp_fourier_smul_lp k (u + v)).coeFn_toLp,
          (memLp_fourier_smul_lp k u).coeFn_toLp, (memLp_fourier_smul_lp k v).coeFn_toLp,
          Lp.coeFn_add u v, Lp.coeFn_add ((memLp_fourier_smul_lp k u).toLp _)
            ((memLp_fourier_smul_lp k v).toLp _)] with t h1 h2 h3 ha1 ha2
        rw [h1, ha1, Pi.add_apply, smul_add, ← h2, ← h3, ha2, Pi.add_apply]
      map_smul' := fun c v ↦ Lp.ext <| by
        filter_upwards [(memLp_fourier_smul_lp k (c • v)).coeFn_toLp,
          (memLp_fourier_smul_lp k v).coeFn_toLp, Lp.coeFn_smul c v,
          Lp.coeFn_smul c ((memLp_fourier_smul_lp k v).toLp _)] with t h1 h2 hs1 hs2
        rw [h1, hs1, Pi.smul_apply, smul_comm, ← h2, RingHom.id_apply, hs2, Pi.smul_apply] }
    1 fun v ↦ by
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine le_of_eq (congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
        (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable v) ?_))
      filter_upwards [(memLp_fourier_smul_lp k v).coeFn_toLp] with t ht
      dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [ht, norm_smul, fourier_apply, Circle.norm_coe, one_mul]

private lemma coeFn_shiftFourier (k : ℤ) (v : Lp (EuclideanSpace ℂ d) 2 μT) :
    ⇑(shiftFourier k v) =ᵐ[μT] fun t ↦ fourier k t • v t := (memLp_fourier_smul_lp k v).coeFn_toLp

private lemma shiftFourier_weightedFourierLp [DecidableEq d] {w : UnitAddCircle → Matrix d d ℂ}
    (hw_pos : ∀ᵐ t ∂μT, (w t).PosDef) (hw_int : ∀ i j, Integrable (fun t ↦ w t i j) μT)
    (k m : ℤ) (r : d) :
    shiftFourier k (weightedFourierLp w hw_pos hw_int m r) =
      weightedFourierLp w hw_pos hw_int (m - k) r := by
  apply Lp.ext
  filter_upwards [coeFn_shiftFourier k (weightedFourierLp w hw_pos hw_int m r),
    coeFn_weightedFourierLp w hw_pos hw_int m r,
    coeFn_weightedFourierLp w hw_pos hw_int (m - k) r] with t h1 h2 h3
  rw [h1, h2, h3, smul_smul, ← fourier_add]
  exact congrArg (fun n : ℤ ↦ fourier n t • _) (by omega)

private lemma inner_shiftFourier (k : ℤ) (u v : Lp (EuclideanSpace ℂ d) 2 μT) :
    ⟪u, shiftFourier k v⟫_ℂ = ∫ t, fourier k t * ⟪u t, v t⟫_ℂ ∂μT := by
  rw [L2.inner_def]
  exact integral_congr_ae
    ((coeFn_shiftFourier k v).mono fun t ht ↦ by dsimp only; rw [ht, inner_smul_right])

private lemma lp_coeFn_sum {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (s : Finset ι) (f : ι → Lp E p μ) :
    ⇑(∑ i ∈ s, f i) =ᵐ[μ] fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Lp.coeFn_zero E p μ).mono fun _ hx ↦ by simpa using hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx hih
    rw [hx, Pi.add_apply, hih, Finset.sum_insert ha]

private lemma memLp_cfc_sqrt_apply [DecidableEq d] {w : UnitAddCircle → Matrix d d ℂ}
    (hw_pos : ∀ᵐ t ∂μT, (w t).PosDef)
    (hw_int : ∀ i j, Integrable (fun t ↦ w t i j) μT) (i j : d) :
    MemLp (fun t ↦ cfc Real.sqrt (w t) i j) 2 μT := by
  have hmeas : AEStronglyMeasurable (fun t ↦ cfc Real.sqrt (w t) i j) μT :=
    (continuous_apply_apply i j).comp_aestronglyMeasurable
      (aestronglyMeasurable_cfc_sqrt hw_pos fun a b ↦ (hw_int a b).aestronglyMeasurable)
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hle_ae : ∀ᵐ t ∂μT, ‖cfc Real.sqrt (w t) i j‖ ^ 2 ≤ (w t j j).re :=
    hw_pos.mono fun t ht ↦ by
      have hjj : ∑ a : d, ‖cfc Real.sqrt (w t) a j‖ ^ 2 = (w t j j).re := by
        have hdiag : ((cfc Real.sqrt (w t))ᴴ * cfc Real.sqrt (w t)) j j = w t j j := by
          rw [ht.posSemidef.isHermitian_cfc_sqrt.eq, ht.posSemidef.cfc_sqrt_mul_self]
        rw [← hdiag, Matrix.mul_apply, Complex.re_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by
          rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
            Complex.ofReal_re]
      rw [← hjj]
      exact Finset.single_le_sum (fun a _ ↦ sq_nonneg ‖cfc Real.sqrt (w t) a j‖) (Finset.mem_univ i)
  exact (Complex.reCLM.integrable_comp (hw_int j j)).mono' (hmeas.norm.pow 2)
    (hle_ae.mono fun t ht ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact ht)

private lemma pratt_integral_eq_const {φ : ℕ → UnitAddCircle → ℝ} {φ₀ : UnitAddCircle → ℝ}
    {M : ℕ → UnitAddCircle → ℝ} {M₀ : UnitAddCircle → ℝ} {c : ℝ}
    (hφ_meas : ∀ j, AEStronglyMeasurable (φ j) μT) (hφ_int : Integrable φ₀ μT)
    (hM_int : ∀ j, Integrable (M j) μT) (hM₀_int : Integrable M₀ μT)
    (habs : ∀ j t, |φ j t| ≤ M j t)
    (hφ_ae : ∀ᵐ t ∂μT, Tendsto (fun j ↦ φ j t) atTop (𝓝 (φ₀ t)))
    (hM_ae : ∀ᵐ t ∂μT, Tendsto (fun j ↦ M j t) atTop (𝓝 (M₀ t)))
    (hMint_lim : Tendsto (fun j ↦ ∫ t, M j t ∂μT) atTop (𝓝 (∫ t, M₀ t ∂μT)))
    (hφint_eq : ∀ j, ∫ t, φ j t ∂μT = c) : c = ∫ t, φ₀ t ∂μT := by
  have hφ_int_j (j : ℕ) : Integrable (φ j) μT := (hM_int j).mono' (hφ_meas j)
    (Eventually.of_forall fun t ↦ (Real.norm_eq_abs _).trans_le (habs j t))
  have h_le (s : ℝ) (hs : s ∈ ({-1, 1} : Set ℝ)) : s * c ≤ s * ∫ t, φ₀ t ∂μT := by
    have habs₀ : ∀ᵐ t ∂μT, |φ₀ t| ≤ M₀ t := (hφ_ae.and hM_ae).mono fun _ ⟨h1, h2⟩ ↦
      le_of_tendsto_of_tendsto h1.abs h2 (Eventually.of_forall fun j ↦ habs j _)
    let u : ℕ → UnitAddCircle → ℝ := fun j t ↦ M j t - s * φ j t
    let u₀ : UnitAddCircle → ℝ := fun t ↦ M₀ t - s * φ₀ t
    have hu_nn (j : ℕ) (t : UnitAddCircle) : 0 ≤ u j t := by
      rcases hs with rfl | rfl <;> have h := abs_le.mp (habs j t) <;> dsimp only [u] <;> linarith
    have hu₀_nn : ∀ᵐ t ∂μT, 0 ≤ u₀ t := habs₀.mono fun _ ht ↦ by
      rcases hs with rfl | rfl <;> have h := abs_le.mp ht <;> dsimp only [u₀] <;> linarith
    have hu_int (j : ℕ) : Integrable (u j) μT := (hM_int j).sub ((hφ_int_j j).const_mul s)
    have hu₀_int : Integrable u₀ μT := hM₀_int.sub (hφ_int.const_mul s)
    have hu_lim : Tendsto (fun j ↦ ∫ t, u j t ∂μT) atTop (𝓝 (∫ t, M₀ t ∂μT - s * c)) :=
      (hMint_lim.sub tendsto_const_nhds).congr fun j ↦ by
        simp [u, integral_sub (hM_int j) ((hφ_int_j j).const_mul s), integral_const_mul,
          hφint_eq j]
    have hL_nn := ge_of_tendsto hu_lim (Eventually.of_forall fun j ↦ integral_nonneg (hu_nn j))
    have hfatou : ENNReal.ofReal (∫ t, u₀ t ∂μT) ≤ ENNReal.ofReal (∫ t, M₀ t ∂μT - s * c) := by
      rw [ofReal_integral_eq_lintegral_ofReal hu₀_int hu₀_nn,
        ← ((ENNReal.continuous_ofReal.tendsto _).comp hu_lim).liminf_eq,
        show (ENNReal.ofReal ∘ fun j ↦ ∫ t, u j t ∂μT) = fun j ↦ ∫⁻ t, ENNReal.ofReal (u j t) ∂μT
          from funext fun j ↦ ofReal_integral_eq_lintegral_ofReal (hu_int j)
            (Eventually.of_forall (hu_nn j))]
      refine (lintegral_congr_ae ((hM_ae.and hφ_ae).mono fun t ⟨hMt, hφt⟩ ↦ ?_)).le.trans
        (lintegral_liminf_le' fun j ↦ (hu_int j).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      exact ((ENNReal.continuous_ofReal.tendsto _).comp
        (hMt.sub (tendsto_const_nhds.mul hφt))).liminf_eq.symm
    have hu₀_eq : ∫ t, u₀ t ∂μT = ∫ t, M₀ t ∂μT - s * ∫ t, φ₀ t ∂μT := by
      simp only [u₀, integral_sub hM₀_int (hφ_int.const_mul s), integral_const_mul]
    rw [ENNReal.ofReal_le_ofReal_iff hL_nn, hu₀_eq] at hfatou; linarith
  linarith [h_le 1 (Or.inr rfl), h_le (-1) (Or.inl rfl)]

private lemma analyticOnNhd_det_diskHardy [DecidableEq d] (F : Matrix d d TauCeti.HardySpace) :
    AnalyticOnNhd ℂ (fun z ↦ (F.diskHardy z).det) (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
  have hfun : (fun w ↦ (F.diskHardy w).det) =
      fun w ↦ ∑ σ : Equiv.Perm d, (Equiv.Perm.sign σ : ℂ) * ∏ i : d, F.diskHardy w (σ i) i :=
    funext fun w ↦ by rw [Matrix.det_apply]; simp only [Units.smul_def, zsmul_eq_mul]
  rw [hfun]
  exact Finset.analyticAt_fun_sum Finset.univ fun σ _ ↦
    analyticAt_const.mul (Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ by
      simpa only [diskHardy_apply] using (F (σ i) i).analyticOnNhd_diskFunction z hz)

private lemma integrable_frobenius_sq_boundaryHardy (F : Matrix d d TauCeti.HardySpace) :
    Integrable (fun t ↦ ‖F.boundaryHardy t‖ ^ 2) μT := by
  simp_rw [frobenius_norm_sq]
  exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    (F.memLp_boundaryHardy_apply i j).norm.integrable_sq

private lemma integrable_frobenius_sq_radialSlice [DecidableEq d]
    (F : Matrix d d TauCeti.HardySpace) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Integrable (fun t ↦ ‖F.diskHardy ((r : ℂ) * AddCircle.toCircle t)‖ ^ 2) μT :=
  (((F.differentiableOn_diskHardy.continuousOn.norm.pow 2).comp_continuous
    (continuous_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle) :
      Continuous (fun t : UnitAddCircle ↦ (r : ℂ) * AddCircle.toCircle t)) fun t ↦ by
      change (r : ℂ) * AddCircle.toCircle t ∈ Metric.ball (0 : ℂ) 1
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
        Circle.norm_coe, mul_one]; exact hr1).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))

private lemma tendsto_integral_frobenius_sq_radialSlice [DecidableEq d]
    (F : Matrix d d TauCeti.HardySpace) :
    Tendsto (fun r : ℝ ↦ ∫ t, ‖F.diskHardy ((r : ℂ) * AddCircle.toCircle t)‖ ^ 2 ∂μT)
      (𝓝[<] 1) (𝓝 (∫ t, ‖F.boundaryHardy t‖ ^ 2 ∂μT)) := by
  have hsum_int {f : d → d → UnitAddCircle → ℝ} (hf : ∀ i j, Integrable (f i j) μT) :
      ∫ t, (∑ i : d, ∑ j : d, f i j t) ∂μT = ∑ i : d, ∑ j : d, ∫ t, f i j t ∂μT := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hf i j]
    exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum Finset.univ fun j _ ↦ hf i j
  have heq_rhs : ∑ i : d, ∑ j : d, ‖F i j‖ ^ 2 = ∫ t, ‖F.boundaryHardy t‖ ^ 2 ∂μT := by
    simp_rw [frobenius_norm_sq]
    rw [hsum_int fun i j ↦ (F.memLp_boundaryHardy_apply i j).norm.integrable_sq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Submodule.norm_coe, ← Lp.integral_norm_sq_eq_norm_sq]; simp_rw [boundaryHardy_apply]
  rw [← heq_rhs]
  refine (tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦
    (F i j).tendsto_circleAverage_norm_sq_diskFunction).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
  have hint_ij (i j : d) :
      Integrable (fun t ↦ ‖(F i j).diskFunction ((r : ℂ) * AddCircle.toCircle t)‖ ^ 2) μT :=
    ((((F i j).analyticOnNhd_diskFunction.continuousOn.norm.pow 2).comp_continuous
      (continuous_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle) :
        Continuous (fun t : UnitAddCircle ↦ (r : ℂ) * AddCircle.toCircle t)) fun t ↦ by
        change (r : ℂ) * AddCircle.toCircle t ∈ Metric.ball (0 : ℂ) 1
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
          Circle.norm_coe, mul_one]; exact hr1).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  simp_rw [frobenius_norm_sq, diskHardy_apply]; rw [hsum_int hint_ij]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    (AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
      (fun w ↦ ‖(F i j).diskFunction w‖ ^ 2) 0 r).symm.trans (by simp only [add_zero])

private lemma isOuterMatrixHardy_of_boundary_mul_eq_one [DecidableEq d]
    {F G : Matrix d d TauCeti.HardySpace}
    (h_mul : ∀ᵐ t ∂μT, F.boundaryHardy t * G.boundaryHardy t = 1)
    (h_int : Integrable (fun t ↦ Real.log ‖(F.boundaryHardy t).det‖) μT) :
    IsOuterMatrixHardy F := by
  have hdisk_mul : ∀ z ∈ Metric.ball (0 : ℂ) 1, F.diskHardy z * G.diskHardy z = 1 :=
    fun _ hz ↦ diskHardy_mul_eq_one_of_boundaryHardy_mul_eq_one_ae h_mul hz
  have hdet_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, (F.diskHardy z).det ≠ 0 := fun z hz h0 ↦ by
    have hd := congrArg Matrix.det (hdisk_mul z hz)
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd; exact zero_ne_one hd
  rw [isOuterMatrixHardy_iff]
  refine ⟨h_int, hdet_ne 0 (mem_ball_self zero_lt_one), ?_⟩
  let rseq : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hrseq_mem (k : ℕ) : rseq k ∈ Set.Ioo (0 : ℝ) 1 := by
    have hgt1 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
    exact ⟨by linarith [(div_lt_one (zero_lt_one.trans hgt1)).mpr hgt1],
      by linarith [div_pos one_pos (zero_lt_one.trans hgt1)]⟩
  have hrseq_tend : Tendsto rseq atTop (𝓝[<] (1 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa [rseq, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)),
      Eventually.of_forall fun k ↦ (hrseq_mem k).2⟩
  obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (p := (2 : ℝ≥0∞))
    two_ne_zero ((tendsto_radialSlice_boundaryHardy F).comp hrseq_tend)).exists_seq_tendsto_ae
  obtain ⟨ms, hms_mono, hms_ae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (p := (2 : ℝ≥0∞))
    two_ne_zero (((tendsto_radialSlice_boundaryHardy G).comp hrseq_tend).comp
      hns_mono.tendsto_atTop)).exists_seq_tendsto_ae
  let ρ : ℕ → ℝ := fun j ↦ rseq (ns (ms j))
  have hρ_mem (j : ℕ) : ρ j ∈ Set.Ioo (0 : ℝ) 1 := hrseq_mem _
  have hρ_tend : Tendsto ρ atTop (𝓝[<] (1 : ℝ)) :=
    hrseq_tend.comp (hns_mono.tendsto_atTop.comp hms_mono.tendsto_atTop)
  let φ : ℕ → UnitAddCircle → ℝ := fun j t ↦
    Real.log ‖(F.diskHardy ((ρ j : ℂ) * AddCircle.toCircle t)).det‖
  let φ₀ : UnitAddCircle → ℝ := fun t ↦ Real.log ‖(F.boundaryHardy t).det‖
  let M : ℕ → UnitAddCircle → ℝ := fun j t ↦
    (1 / 2 : ℝ) * (‖F.diskHardy ((ρ j : ℂ) * AddCircle.toCircle t)‖ ^ 2 +
      ‖G.diskHardy ((ρ j : ℂ) * AddCircle.toCircle t)‖ ^ 2)
  let M₀ : UnitAddCircle → ℝ := fun t ↦
    (1 / 2 : ℝ) * (‖F.boundaryHardy t‖ ^ 2 + ‖G.boundaryHardy t‖ ^ 2)
  have hball_pt (j : ℕ) (t : UnitAddCircle) :
      (ρ j : ℂ) * AddCircle.toCircle t ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ_mem j).1.le,
      Circle.norm_coe, mul_one]; exact (hρ_mem j).2
  refine pratt_integral_eq_const (φ := φ) (φ₀ := φ₀) (M := M) (M₀ := M₀) (fun j ↦ ?_) h_int
    (fun j ↦ ((integrable_frobenius_sq_radialSlice F (hρ_mem j).1.le (hρ_mem j).2).add
      (integrable_frobenius_sq_radialSlice G (hρ_mem j).1.le (hρ_mem j).2)).const_mul _)
    (((integrable_frobenius_sq_boundaryHardy F).add
      (integrable_frobenius_sq_boundaryHardy G)).const_mul _)
    (fun j t ↦ ?_) ?_ ?_ ?_ (fun j ↦ ?_)
  · have hcont : ContinuousOn (fun z : ℂ ↦ Real.log ‖(F.diskHardy z).det‖)
        (Metric.ball (0 : ℂ) 1) := fun z hz ↦
      (ContinuousAt.log (analyticOnNhd_det_diskHardy F z hz).continuousAt.norm
        (norm_ne_zero_iff.mpr (hdet_ne z hz))).continuousWithinAt
    exact (hcont.comp_continuous (continuous_const.mul (continuous_subtype_val.comp
      AddCircle.continuous_toCircle) :
        Continuous (fun t : UnitAddCircle ↦ (ρ j : ℂ) * AddCircle.toCircle t))
      (hball_pt j)).aestronglyMeasurable
  · have hbound := abs_log_norm_det_le_frobenius (hdet_ne _ (hball_pt j t))
    rwa [Matrix.inv_eq_right_inv (hdisk_mul _ (hball_pt j t))] at hbound
  · filter_upwards [hns_ae, h_mul] with t ht htm
    have hdet_bdy : (F.boundaryHardy t).det ≠ 0 := fun h0 ↦ by
      have hd := congrArg Matrix.det htm
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd; exact zero_ne_one hd
    exact (Real.continuousAt_log (norm_ne_zero_iff.mpr hdet_bdy)).tendsto.comp
      ((continuous_norm.continuousAt.comp continuous_id.matrix_det.continuousAt).tendsto.comp
        (ht.comp hms_mono.tendsto_atTop))
  · filter_upwards [hns_ae, hms_ae] with t ht1 ht2
    exact tendsto_const_nhds.mul
      ((((continuous_norm.pow 2).tendsto _).comp (ht1.comp hms_mono.tendsto_atTop)).add
        (((continuous_norm.pow 2).tendsto _).comp ht2))
  · simp only [M, M₀, integral_const_mul, integral_add
      (integrable_frobenius_sq_radialSlice F (hρ_mem _).1.le (hρ_mem _).2)
      (integrable_frobenius_sq_radialSlice G (hρ_mem _).1.le (hρ_mem _).2),
      integral_add (integrable_frobenius_sq_boundaryHardy F)
        (integrable_frobenius_sq_boundaryHardy G)]
    exact tendsto_const_nhds.mul
      (((tendsto_integral_frobenius_sq_radialSlice F).comp hρ_tend).add
        ((tendsto_integral_frobenius_sq_radialSlice G).comp hρ_tend))
  · have hcirc : ∫ t, φ j t ∂μT =
        Real.circleAverage (fun w ↦ Real.log ‖(F.diskHardy w).det‖) 0 (ρ j) := by
      simpa only [add_zero, φ] using AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
        (fun w ↦ Real.log ‖(F.diskHardy w).det‖) 0 (ρ j)
    have hsub : Metric.closedBall (0 : ℂ) |ρ j| ⊆ Metric.ball (0 : ℂ) 1 := fun w hw ↦ by
      rw [mem_closedBall_zero_iff, abs_of_pos (hρ_mem j).1] at hw
      exact mem_ball_zero_iff.mpr (hw.trans_lt (hρ_mem j).2)
    rw [hcirc]
    exact (analyticOnNhd_det_diskHardy F |>.mono hsub).circleAverage_log_norm_of_ne_zero
      fun u hu ↦ hdet_ne u (hsub hu)

/-- **Existence of backward outer matrix Hardy spectral factorization.**
For an almost everywhere positive-definite matrix weight `w : UnitAddCircle → Matrix d d ℂ` such
that both `w` and `w⁻¹` are entrywise integrable on `UnitAddCircle`, there exist
`h_sharp, h_sharp_inv : Matrix d d TauCeti.HardySpace` such that `IsOuterMatrixHardy h_sharp`,
`(h_sharp.boundaryHardy t)ᴴ * h_sharp.boundaryHardy t = w t` almost everywhere, and
`h_sharp.boundaryHardy t * h_sharp_inv.boundaryHardy t = 1` and
`h_sharp_inv.boundaryHardy t * h_sharp.boundaryHardy t = 1` almost everywhere. -/
theorem exists_backward_outer_factorization [DecidableEq d]
    {w : UnitAddCircle → Matrix d d ℂ}
    (hw_pos : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), (w t).PosDef)
    (hw_int : ∀ i j, Integrable (fun t ↦ w t i j) (AddCircle.haarAddCircle (T := 1)))
    (hw_inv_int : ∀ i j, Integrable (fun t ↦ (w t)⁻¹ i j) (AddCircle.haarAddCircle (T := 1))) :
    ∃ h_sharp h_sharp_inv : Matrix d d TauCeti.HardySpace,
      IsOuterMatrixHardy h_sharp ∧
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        (h_sharp.boundaryHardy t)ᴴ * h_sharp.boundaryHardy t = w t) ∧
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        h_sharp.boundaryHardy t * h_sharp_inv.boundaryHardy t = 1 ∧
          h_sharp_inv.boundaryHardy t * h_sharp.boundaryHardy t = 1) := by
  let V_neg1 : Submodule ℂ (Lp (EuclideanSpace ℂ d) 2 μT) :=
    (Submodule.span ℂ {v | ∃ (k : ℤ) (r : d), k ≤ -1 ∧
      v = weightedFourierLp w hw_pos hw_int k r}).topologicalClosure
  let V_zero : Submodule ℂ (Lp (EuclideanSpace ℂ d) 2 μT) :=
    (Submodule.span ℂ {v | ∃ (k : ℤ) (r : d), k ≤ 0 ∧
      v = weightedFourierLp w hw_pos hw_int k r}).topologicalClosure
  have hV_sub : V_neg1 ≤ V_zero := Submodule.topologicalClosure_mono <| Submodule.span_mono <| by
    rintro _ ⟨k, r, hk, rfl⟩; exact ⟨k, r, by omega, rfl⟩
  have hV_closed : IsClosed (V_neg1 : Set (Lp (EuclideanSpace ℂ d) 2 μT)) :=
    Submodule.isClosed_topologicalClosure _
  have : CompleteSpace V_neg1 := hV_closed.completeSpace_coe
  let ξ : d → Lp (EuclideanSpace ℂ d) 2 μT := fun r ↦
    weightedFourierLp w hw_pos hw_int 0 r -
      V_neg1.starProjection (weightedFourierLp w hw_pos hw_int 0 r)
  have hξ_mem_zero (r : d) : ξ r ∈ V_zero := V_zero.sub_mem
    (Submodule.le_topologicalClosure _ <| Submodule.subset_span ⟨0, r, le_rfl, rfl⟩)
    (hV_sub (V_neg1.starProjection_apply_mem _))
  have hξ_orth (r : d) : ξ r ∈ V_neg1ᗮ := V_neg1.sub_starProjection_mem_orthogonal _
  let G_mat : Matrix d d ℂ := Matrix.of fun r s ↦ ⟪ξ r, ξ s⟫_ℂ
  have hG_herm : G_mat.IsHermitian := by
    ext r s; simp [G_mat, Matrix.conjTranspose_apply, inner_conj_symm]
  obtain ⟨hmulInv_int, hLm⟩ := exists_mulInvSqrt_fourierCoeff_clm hw_pos hw_inv_int
  have hmulInv_gen (k : ℤ) (r : d) :
      (fun t ↦ WithLp.toLp 2 (cfc Real.sqrt (w t)⁻¹ *ᵥ
          ((weightedFourierLp w hw_pos hw_int k r) t).ofLp)) =ᵐ[μT]
        fun t ↦ fourier (-k) t • WithLp.toLp 2 (Pi.single r (1 : ℂ)) := by
    filter_upwards [hw_pos, coeFn_weightedFourierLp w hw_pos hw_int k r] with t ht hg
    rw [hg]; ext i
    have hprod : cfc Real.sqrt (w t)⁻¹ * cfc Real.sqrt (w t) = 1 := ht.cfc_sqrt_inv ▸
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp ht.isUnit_cfc_sqrt)
    simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hprod,
      Matrix.one_mulVec, Pi.smul_apply]
  have hfcoeff_gen (m k : ℤ) (r : d) :
      fourierCoeff (fun t ↦ WithLp.toLp 2 (cfc Real.sqrt (w t)⁻¹ *ᵥ
          ((weightedFourierLp w hw_pos hw_int k r) t).ofLp)) m =
        (if m = -k then (1 : ℂ) else 0) • WithLp.toLp 2 (Pi.single r (1 : ℂ)) := by
    rw [fourierCoeff_congr_ae (hmulInv_gen k r)]; exact fourierCoeff_fourier_smul (-k) m _
  have hL_vanish (cut : ℤ) {V : Submodule ℂ (Lp (EuclideanSpace ℂ d) 2 μT)}
      (hV : V = (Submodule.span ℂ {v | ∃ (k : ℤ) (r : d), k ≤ cut ∧
        v = weightedFourierLp w hw_pos hw_int k r}).topologicalClosure)
      (m : ℤ) (hm : m + cut < 0) {v : Lp (EuclideanSpace ℂ d) 2 μT} (hv : v ∈ V) :
      fourierCoeff (fun t ↦ WithLp.toLp 2 (cfc Real.sqrt (w t)⁻¹ *ᵥ (v t).ofLp)) m = 0 := by
    obtain ⟨L, hL⟩ := hLm m; rw [← hL v]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) L.isClosed_ker
      (hV ▸ hv)
    rintro _ ⟨k, r, hk, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hL, hfcoeff_gen]
    simp [show m ≠ -k by omega]
  have hG_pos : G_mat.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hG_herm fun x hx ↦ ?_
    let η : Lp (EuclideanSpace ℂ d) 2 μT := ∑ r : d, x r • ξ r
    have hdot : star x ⬝ᵥ (G_mat *ᵥ x) = ⟪η, η⟫_ℂ := by
      simp only [η, sum_inner, inner_sum, inner_smul_left, inner_smul_right, dotProduct,
        Matrix.mulVec, Finset.mul_sum, Pi.star_apply, RCLike.star_def, G_mat, Matrix.of_apply]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        ring
    have hη_ne : η ≠ 0 := fun hη0 ↦ by
      obtain ⟨L₀, hL₀⟩ := hLm 0
      have hterm (r : d) : L₀ (ξ r) = WithLp.toLp 2 (Pi.single r (1 : ℂ)) := by
        have h1 : L₀ (weightedFourierLp w hw_pos hw_int 0 r) = WithLp.toLp 2 (Pi.single r 1) := by
          rw [hL₀, hfcoeff_gen]; simp
        have h2 : L₀ (V_neg1.starProjection (weightedFourierLp w hw_pos hw_int 0 r)) = 0 := by
          rw [hL₀]; exact hL_vanish (-1) rfl 0 (by omega) (V_neg1.starProjection_apply_mem _)
        simp only [ξ, map_sub, h1, h2, sub_zero]
      have hL₀_calc : L₀ η = WithLp.toLp 2 x := by
        simp only [η, map_sum, map_smul, hterm]
        ext i; simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]
      rw [hη0, map_zero] at hL₀_calc
      exact hx (funext fun i ↦ congrArg (fun v : EuclideanSpace ℂ d ↦ v.ofLp i) hL₀_calc.symm)
    rw [hdot, inner_self_eq_norm_sq_to_K, Complex.pos_iff]
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨sq_pos_of_pos (norm_pos_iff.mpr hη_ne), trivial⟩
  have hshift_V_zero {k : ℤ} (hk : 1 ≤ k) {v : Lp (EuclideanSpace ℂ d) 2 μT} (hv : v ∈ V_zero) :
      shiftFourier k v ∈ V_neg1 := by
    change v ∈ V_neg1.comap (shiftFourier k).toLinearMap
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (hV_closed.preimage (shiftFourier k).continuous) hv
    rintro _ ⟨m, r, hm, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
      shiftFourier_weightedFourierLp]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨m - k, r, by omega, rfl⟩)
  have hξ_shift_orth (r s : d) {k : ℤ} (hk : k ≠ 0) :
      ∫ t, fourier k t * ⟪ξ s t, ξ r t⟫_ℂ ∂μT = 0 := by
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have h0 : ⟪ξ r, shiftFourier (-k) (ξ s)⟫_ℂ = 0 := inner_eq_zero_symm.mp
        ((Submodule.mem_orthogonal _ _).mp (hξ_orth r) _ (hshift_V_zero (by omega) (hξ_mem_zero s)))
      rw [inner_shiftFourier] at h0
      have hconj := (congrArg (starRingEnd ℂ) h0).trans (map_zero _)
      rw [← integral_conj] at hconj
      exact (integral_congr_ae (Eventually.of_forall fun t ↦ by
        simp only [map_mul, ← fourier_neg, neg_neg, inner_conj_symm])).trans hconj
    · have h0 : ⟪ξ s, shiftFourier k (ξ r)⟫_ℂ = 0 := inner_eq_zero_symm.mp
        ((Submodule.mem_orthogonal _ _).mp (hξ_orth s) _ (hshift_V_zero (by omega) (hξ_mem_zero r)))
      rwa [inner_shiftFourier] at h0
  have hξ_gram_ae (r s : d) : (fun t ↦ ⟪ξ r t, ξ s t⟫_ℂ) =ᵐ[μT] fun _ ↦ G_mat r s := by
    refine (L2.integrable_inner (ξ r) (ξ s)).ae_eq_of_forall_fourierCoeff_eq (integrable_const _)
      fun m ↦ ?_
    simp only [fourierCoeff, smul_eq_mul]
    by_cases hm : m = 0
    · subst hm; simp only [neg_zero, fourier_zero, one_mul, integral_const, probReal_univ, one_smul]
      rw [← L2.inner_def]; rfl
    · rw [hξ_shift_orth s r (by omega)]
      have hf0 := congrFun (fourierCoeff_fourier (T := 1) 0) m; rw [fourierCoeff] at hf0
      simp only [fourier_zero, smul_eq_mul, mul_one, Pi.single_apply, hm, ↓reduceIte] at hf0
      rw [integral_mul_const, hf0, zero_mul]
  let S : Matrix d d ℂ := cfc Real.sqrt G_mat⁻¹
  have hS_herm : S.IsHermitian := hG_pos.inv.posSemidef.isHermitian_cfc_sqrt
  have hS_mul_G_mul_S : S * G_mat * S = 1 := by
    have hunit := (Matrix.isUnit_iff_isUnit_det _).mp hG_pos.isUnit_cfc_sqrt
    have h1 : S * cfc Real.sqrt G_mat = 1 := by
      dsimp only [S]; rw [hG_pos.cfc_sqrt_inv.symm, Matrix.nonsing_inv_mul _ hunit]
    have h2 : cfc Real.sqrt G_mat * S = 1 := by
      dsimp only [S]; rw [hG_pos.cfc_sqrt_inv.symm, Matrix.mul_nonsing_inv _ hunit]
    calc S * G_mat * S = S * (cfc Real.sqrt G_mat * cfc Real.sqrt G_mat) * S := by
          rw [hG_pos.posSemidef.cfc_sqrt_mul_self]
      _ = (S * cfc Real.sqrt G_mat) * (cfc Real.sqrt G_mat * S) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1, h2, Matrix.one_mul]
  let ε : d → Lp (EuclideanSpace ℂ d) 2 μT := fun s ↦ ∑ r : d, S r s • ξ r
  let U : UnitAddCircle → Matrix d d ℂ := fun t ↦ Matrix.of fun i s ↦ (ε s t).ofLp i
  have hU_unit_ae : ∀ᵐ t ∂μT, (U t)ᴴ * U t = 1 := by
    have hall : ∀ᵐ t ∂μT, ∀ r s : d, ⟪ξ r t, ξ s t⟫_ℂ = G_mat r s :=
      ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun s ↦ hξ_gram_ae r s
    have hε_coe : ∀ᵐ t ∂μT, ∀ s : d, ε s t = ∑ r : d, S r s • ξ r t := ae_all_iff.mpr fun s ↦ by
      filter_upwards [lp_coeFn_sum Finset.univ (fun r ↦ S r s • ξ r),
        ae_all_iff.mpr fun r ↦ Lp.coeFn_smul (S r s) (ξ r)] with t hsum hsmul
      rw [hsum]; exact Finset.sum_congr rfl fun r _ ↦ hsmul r
    filter_upwards [hall, hε_coe] with t ht hεt
    ext a b; rw [Matrix.mul_apply]
    have hsum_ab : ∑ i : d, (U t)ᴴ a i * U t i b = ⟪ε a t, ε b t⟫_ℂ := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
        simp [U, Matrix.conjTranspose_apply, RCLike.inner_apply, RCLike.star_def, mul_comm]
    rw [hsum_ab, hεt a, hεt b, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, ht]
    rw [← (congrFun (congrFun hS_mul_G_mul_S a) b)]
    simp only [Matrix.mul_apply, Finset.sum_mul]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    have hSa : starRingEnd ℂ (S r a) = S a r := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hS_herm.eq a) r
    rw [hSa]; ring
  have hU_unit_right_ae : ∀ᵐ t ∂μT, U t * (U t)ᴴ = 1 := hU_unit_ae.mono fun _ ↦ mul_eq_one_comm.mp
  have hU_bd_ae : ∀ᵐ t ∂μT, ∀ i j : d, ‖U t i j‖ ≤ 1 := by
    filter_upwards [hU_unit_right_ae] with t ht i j
    have hsum : ∑ k : d, ‖U t i k‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re (by rw [ht, Matrix.one_apply_eq] : (U t * (U t)ᴴ) i i = 1)
      rw [Matrix.mul_apply, Complex.re_sum, Complex.one_re] at hre; rw [← hre]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
          Complex.ofReal_re]
    nlinarith [norm_nonneg (U t i j),
      hsum ▸ Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖U t i k‖) (Finset.mem_univ j)]
  have hU_mem (i j : d) : MemLp (fun t ↦ U t i j) 2 μT := MemLp.of_bound
    (((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (ε j))) 1 (hU_bd_ae.mono fun t ht ↦ ht i j)
  let F_fun : UnitAddCircle → Matrix d d ℂ := fun t ↦ (U t)ᴴ * cfc Real.sqrt (w t)
  let G_fun : UnitAddCircle → Matrix d d ℂ := fun t ↦ cfc Real.sqrt (w t)⁻¹ * U t
  have hF_mem (i j : d) : MemLp (fun t ↦ F_fun t i j) 2 μT := by
    have hW := memLp_cfc_sqrt_apply hw_pos hw_int
    rw [show (fun t ↦ F_fun t i j) = fun t ↦ ∑ a : d, star (U t a i) * cfc Real.sqrt (w t) a j from
      funext fun t ↦ by simp [F_fun, Matrix.mul_apply, Matrix.conjTranspose_apply]]
    exact memLp_finsetSum Finset.univ fun a _ ↦ (hW a j).norm.mono'
      ((hU_mem a i).aestronglyMeasurable.star.mul (hW a j).aestronglyMeasurable)
      (hU_bd_ae.mono fun t ht ↦ by
        rw [norm_mul, norm_star]; exact mul_le_of_le_one_left (norm_nonneg _) (ht a i))
  have hG_mem (i j : d) : MemLp (fun t ↦ G_fun t i j) 2 μT := by
    have hWi := memLp_cfc_sqrt_apply (hw_pos.mono fun _ ht ↦ ht.inv) hw_inv_int
    rw [show (fun t ↦ G_fun t i j) = fun t ↦ ∑ a : d, cfc Real.sqrt (w t)⁻¹ i a * U t a j from
      funext fun t ↦ by simp [G_fun, Matrix.mul_apply]]
    exact memLp_finsetSum Finset.univ fun a _ ↦ (hWi i a).norm.mono'
      ((hWi i a).aestronglyMeasurable.mul (hU_mem a j).aestronglyMeasurable)
      (hU_bd_ae.mono fun t ht ↦ by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (ht a j))
  have hF_neg (i j : d) (k : ℤ) (hk : k < 0) : fourierCoeff (fun t ↦ F_fun t i j) k = 0 := by
    have hint_eq : fourierCoeff (fun t ↦ F_fun t i j) k =
        ⟪ε i, shiftFourier (-k) (weightedFourierLp w hw_pos hw_int 0 j)⟫_ℂ := by
      rw [inner_shiftFourier, fourierCoeff]
      refine integral_congr_ae ((coeFn_weightedFourierLp w hw_pos hw_int 0 j).mono fun t ht ↦ ?_)
      dsimp only; rw [ht]; dsimp only
      rw [neg_zero, fourier_zero, one_smul, PiLp.inner_apply, smul_eq_mul]
      congr 1; simp [F_fun, Matrix.mul_apply, Matrix.conjTranspose_apply, U, RCLike.inner_apply,
        RCLike.star_def, mul_comm]
    rw [hint_eq, shiftFourier_weightedFourierLp, zero_sub, neg_neg]
    exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp
      (V_neg1ᗮ.sum_mem fun r _ ↦ V_neg1ᗮ.smul_mem _ (hξ_orth r)) _
      (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, j, by omega, rfl⟩)))
  have hG_neg (i j : d) (k : ℤ) (hk : k < 0) : fourierCoeff (fun t ↦ G_fun t i j) k = 0 := by
    have hε_mem : ε j ∈ V_zero := V_zero.sum_mem fun r _ ↦ V_zero.smul_mem (S r j) (hξ_mem_zero r)
    have hcomp := congrArg (fun v : EuclideanSpace ℂ d ↦ v.ofLp i)
      (hL_vanish 0 rfl k (by omega) hε_mem)
    have hint_comm : (fourierCoeff
        (fun t ↦ WithLp.toLp 2 (cfc Real.sqrt (w t)⁻¹ *ᵥ (ε j t).ofLp)) k).ofLp i =
        fourierCoeff (fun t ↦ G_fun t i j) k := by
      have heval :=
        (EuclideanSpace.proj i).integral_comp_comm ((hmulInv_int (ε j)).fourier_smul (-k))
      have hproj : ∀ v : EuclideanSpace ℂ d, EuclideanSpace.proj i v = v.ofLp i := fun _ ↦ rfl
      rw [fourierCoeff, fourierCoeff, ← hproj, ← heval]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ by
        simp [hproj, G_fun, U, Matrix.mul_apply, Matrix.mulVec, dotProduct])
    rw [← hint_comm, hcomp, WithLp.ofLp_zero, Pi.zero_apply]
  let h_sharp : Matrix d d TauCeti.HardySpace := liftBoundaryHardy F_fun hF_mem hF_neg
  let h_sharp_inv : Matrix d d TauCeti.HardySpace := liftBoundaryHardy G_fun hG_mem hG_neg
  have h_spec : ∀ᵐ t ∂μT, (h_sharp.boundaryHardy t)ᴴ * h_sharp.boundaryHardy t = w t := by
    filter_upwards [boundaryHardy_liftBoundaryHardy_ae F_fun hF_mem hF_neg,
      hw_pos, hU_unit_right_ae] with t ht hwt hUt
    rw [ht]
    calc (F_fun t)ᴴ * F_fun t
        = (cfc Real.sqrt (w t)) * (U t * (U t)ᴴ) * cfc Real.sqrt (w t) := by
          simp [F_fun, hwt.posSemidef.isHermitian_cfc_sqrt.eq, Matrix.mul_assoc]
      _ = w t := by rw [hUt, Matrix.mul_one, hwt.posSemidef.cfc_sqrt_mul_self]
  have h_invs : ∀ᵐ t ∂μT,
      h_sharp.boundaryHardy t * h_sharp_inv.boundaryHardy t = 1 ∧
        h_sharp_inv.boundaryHardy t * h_sharp.boundaryHardy t = 1 := by
    filter_upwards [boundaryHardy_liftBoundaryHardy_ae F_fun hF_mem hF_neg,
      boundaryHardy_liftBoundaryHardy_ae G_fun hG_mem hG_neg, hw_pos, hU_unit_ae] with
      t h1 h2 hwt hUt
    rw [h1, h2]
    have hsqrt_inv : cfc Real.sqrt (w t) * cfc Real.sqrt (w t)⁻¹ = 1 := hwt.cfc_sqrt_inv ▸
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hwt.isUnit_cfc_sqrt)
    have hmul1 : F_fun t * G_fun t = 1 := by
      simp only [F_fun, G_fun, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (cfc Real.sqrt (w t)), hsqrt_inv, Matrix.one_mul, hUt]
    exact ⟨hmul1, mul_eq_one_comm.mp hmul1⟩
  have h_log_int : Integrable (fun t ↦ Real.log ‖(h_sharp.boundaryHardy t).det‖) μT := by
    have hdet_eq : (fun t ↦ Real.log ‖(h_sharp.boundaryHardy t).det‖) =ᵐ[μT]
        fun t ↦ (1 / 2 : ℝ) * Real.log ‖(w t).det‖ := h_spec.mono fun t ht ↦ by
      have hd := congrArg Matrix.det ht
      rw [Matrix.det_mul, Matrix.det_conjTranspose, RCLike.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow] at hd
      dsimp only
      rw [show ‖(w t).det‖ = ‖(h_sharp.boundaryHardy t).det‖ ^ 2 by
        rw [← hd, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)], Real.log_pow,
        Nat.cast_ofNat]; ring
    exact ((integrable_log_norm_det_of_posDef hw_pos hw_int hw_inv_int).const_mul (1 / 2)).congr
      hdet_eq.symm
  exact ⟨h_sharp, h_sharp_inv,
    isOuterMatrixHardy_of_boundary_mul_eq_one (h_invs.mono fun _ ht ↦ ht.1) h_log_int,
    h_spec, h_invs⟩

/-- **Existence of forward outer matrix Hardy spectral factorization.**
For a.e. positive-definite integrable `w` with integrable `w⁻¹`, there exist forward outer factor
`h` (`IsOuterMatrixHardy h`, `h * hᴴ = w` a.e.) and Hardy boundary inverse `h_inv`. -/
theorem exists_forward_outer_factorization [DecidableEq d]
    {w : UnitAddCircle → Matrix d d ℂ}
    (hw_pos : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), (w t).PosDef)
    (hw_int : ∀ i j, Integrable (fun t ↦ w t i j) (AddCircle.haarAddCircle (T := 1)))
    (hw_inv_int : ∀ i j, Integrable (fun t ↦ (w t)⁻¹ i j) (AddCircle.haarAddCircle (T := 1))) :
    ∃ h h_inv : Matrix d d TauCeti.HardySpace,
      IsOuterMatrixHardy h ∧
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        h.boundaryHardy t * (h.boundaryHardy t)ᴴ = w t) ∧
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        h.boundaryHardy t * h_inv.boundaryHardy t = 1 ∧
          h_inv.boundaryHardy t * h.boundaryHardy t = 1) := by
  have hwT_inv_int : ∀ i j, Integrable (fun t ↦ ((w t)ᵀ)⁻¹ i j) μT := fun i j ↦ by
    simpa only [← Matrix.transpose_nonsing_inv, Matrix.transpose_apply] using hw_inv_int j i
  obtain ⟨g, g_inv, hg_outer, hg_spec, hg_invs⟩ := exists_backward_outer_factorization
    (hw_pos.mono fun _ ht ↦ ht.transpose) (fun i j ↦ hw_int j i) hwT_inv_int
  refine ⟨gᵀ, g_invᵀ, isOuterMatrixHardy_transpose_iff.mpr hg_outer, ?_, ?_⟩
  · have hconj (A : Matrix d d ℂ) : Aᵀ * (Aᵀ)ᴴ = (Aᴴ * A)ᵀ := by
      ext i j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]
    exact hg_spec.mono fun _ ht ↦ by
      rw [boundaryHardy_transpose, hconj, ht, Matrix.transpose_transpose]
  · exact hg_invs.mono fun _ ⟨h1, h2⟩ ↦ by
      rw [boundaryHardy_transpose, boundaryHardy_transpose, ← Matrix.transpose_mul,
        ← Matrix.transpose_mul, h2, h1, Matrix.transpose_one]; exact ⟨rfl, rfl⟩

/-- **Existence of forward and backward outer matrix Hardy spectral factorizations.**
For a.e. positive-definite integrable `w` with integrable `w⁻¹`, there exist forward (`h * hᴴ = w`)
and backward (`h_sharpᴴ * h_sharp = w`) outer matrix Hardy spectral factors with Hardy boundary
inverses. -/
theorem exists_outer_spectral_factorization [DecidableEq d]
    {w : UnitAddCircle → Matrix d d ℂ}
    (hw_pos : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), (w t).PosDef)
    (hw_int : ∀ i j, Integrable (fun t ↦ w t i j) (AddCircle.haarAddCircle (T := 1)))
    (hw_inv_int : ∀ i j, Integrable (fun t ↦ (w t)⁻¹ i j) (AddCircle.haarAddCircle (T := 1))) :
    ∃ h h_inv h_sharp h_sharp_inv : Matrix d d TauCeti.HardySpace,
      IsOuterMatrixHardy h ∧ IsOuterMatrixHardy h_sharp ∧
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        h.boundaryHardy t * (h.boundaryHardy t)ᴴ = w t) ∧
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        (h_sharp.boundaryHardy t)ᴴ * h_sharp.boundaryHardy t = w t) ∧
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        h.boundaryHardy t * h_inv.boundaryHardy t = 1 ∧
          h_inv.boundaryHardy t * h.boundaryHardy t = 1) ∧
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        h_sharp.boundaryHardy t * h_sharp_inv.boundaryHardy t = 1 ∧
          h_sharp_inv.boundaryHardy t * h_sharp.boundaryHardy t = 1) := by
  obtain ⟨h, h_inv, hh_outer, hh_spec, hh_invs⟩ :=
    exists_forward_outer_factorization hw_pos hw_int hw_inv_int
  obtain ⟨h_sharp, h_sharp_inv, hs_outer, hs_spec, hs_invs⟩ :=
    exists_backward_outer_factorization hw_pos hw_int hw_inv_int
  exact ⟨h, h_inv, h_sharp, h_sharp_inv, hh_outer, hs_outer, hh_spec, hs_spec, hh_invs, hs_invs⟩

end Existence

end Matrix
