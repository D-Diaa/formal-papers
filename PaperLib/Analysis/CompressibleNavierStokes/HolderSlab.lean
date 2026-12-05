module

public import PaperLib.Analysis.ParabolicEllipticSchauder.CauchyProblem.Forward
public import TauCeti.Analysis.Holder.Algebra
public import TauCeti.Analysis.Holder.Inclusion
public import TauCeti.Analysis.Holder.Integral

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Dimensional Parabolic Hölder Slab Calculus

This module provides one-dimensional Euclidean parabolic Hölder utilities on closed space-time
slabs `E1 × [t₀, t₁]` (`E1 := EuclideanSpace ℝ (Fin 1)`), supporting local Banach fixed-point
existence and all-order spatial regularity for the 1D Lagrangian compressible Navier–Stokes Cauchy
problem:

1. **1D Euclidean coordinates and scalar derivative operators**: `E1`, `coord1`, `coord1LI`, `e0`,
   `dx1L`, `dx2L`, and 1D specializations of `euclideanParabolicOperatorL` and uniform ellipticity.
2. **Temporal integration operator**: `timeIntL` on `HolderSpace α (slab t₀ t₁) ℝ` with explicit
   small-slab norm bound `((t₁ - t₀) + (t₁ - t₀) ^ (1 - α / 2)) * ‖f‖`, temporal FTC, and spatial
   differentiation under the integral sign.
3. **Real-power composition and Lipschitz stability in `HolderSpace`**: `holderRpow` for strictly
   positive bounded Hölder functions, with explicit norm and Lipschitz bounds via integral MVT.
-/

public section

noncomputable section

namespace CompressibleNavierStokes

open Set Filter Topology MeasureTheory TauCeti ParabolicSpaceTime ParabolicC2HolderSpace
open scoped NNReal ENNReal BoundedContinuousFunction ContDiff

/-! ### 1D Euclidean Coordinates and Scalar Derivative Operators -/

section OneDEuclidean

/-- One-dimensional Euclidean space `ℝ¹` matching `euclideanCauchyDataCLE`. -/
abbrev E1 : Type := EuclideanSpace ℝ (Fin 1)

/-- Canonical continuous linear equivalence `EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ`. -/
def coord1 : E1 ≃L[ℝ] ℝ :=
  PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 ↦ ℝ

/-- Standard unit basis vector in `E1`. -/
def e0 : E1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

@[simp]
theorem coord1_e0 : coord1 e0 = 1 := by
  simp [coord1, e0]

@[simp]
theorem norm_e0 : ‖e0‖ = 1 := by
  simp [e0]

@[simp]
theorem coord1_symm_apply (x : ℝ) : coord1.symm x = x • e0 := by
  ext i
  fin_cases i
  simp [coord1, e0]

theorem norm_eq_abs_coord1 (x : E1) : ‖x‖ = |coord1 x| := by
  simp [EuclideanSpace.norm_eq, coord1, Real.sqrt_sq_eq_abs]

/-- Canonical linear isometry equivalence `E1 ≃ₗᵢ[ℝ] ℝ`. -/
def coord1LI : E1 ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := coord1.toLinearEquiv
  norm_map' x := by
    change |coord1 x| = ‖x‖
    exact (norm_eq_abs_coord1 x).symm

@[simp]
theorem coord1LI_apply (x : E1) : coord1LI x = coord1 x := by
  simp [coord1LI]

@[simp]
theorem coord1LI_symm_apply (x : ℝ) : coord1LI.symm x = coord1.symm x := by
  apply coord1LI.injective
  simp [coord1LI_apply]

theorem eq_coord1_smul_e0 (x : E1) : x = coord1 x • e0 := by
  rw [← coord1_symm_apply, coord1.symm_apply_apply]

theorem dist_coord1 (x y : E1) : dist (coord1 x) (coord1 y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_eq_abs_coord1, Real.norm_eq_abs]

theorem isometry_coord1 : Isometry coord1 :=
  Isometry.of_dist_eq dist_coord1

theorem isometry_coord1_symm : Isometry coord1.symm :=
  isometry_coord1.right_inv coord1.apply_symm_apply

theorem lipschitzWith_coord1 : LipschitzWith 1 coord1 :=
  isometry_coord1.lipschitzWith

theorem lipschitzWith_coord1_symm : LipschitzWith 1 coord1.symm :=
  isometry_coord1_symm.lipschitzWith

theorem hasDerivAt_coord1_symm (x : ℝ) : HasDerivAt coord1.symm e0 x := by
  have h : (coord1.symm : ℝ → E1) = fun y ↦ y • e0 := funext coord1_symm_apply
  rw [h]
  simpa using (hasDerivAt_id x).smul_const e0

variable {α : ℝ≥0} {t₀ t₁ : ℝ} {ht : t₀ < t₁}

private local instance : NormedAddCommGroup (E1 →L[ℝ] ℝ) := inferInstance

private local instance : NormedSpace ℝ (E1 →L[ℝ] ℝ) := inferInstance

private local instance : NormedAddCommGroup (E1 →L[ℝ] E1 →L[ℝ] ℝ) := inferInstance

private local instance : NormedSpace ℝ (E1 →L[ℝ] E1 →L[ℝ] ℝ) := inferInstance

/-- Scalar first spatial derivative `∂ₓ u` on `ParabolicC2HolderSpace α E1 ℝ ht`. -/
def dx1L (hα : α ≤ 1) :
    ParabolicC2HolderSpace α E1 ℝ ht →L[ℝ] HolderSpace α (slab (E := E1) t₀ t₁) ℝ :=
  (HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ ℝ e0)).comp (spatialFDerivHolderL hα)

/-- Scalar second spatial derivative `∂ₓ² u` on `ParabolicC2HolderSpace α E1 ℝ ht`. -/
def dx2L :
    ParabolicC2HolderSpace α E1 ℝ ht →L[ℝ] HolderSpace α (slab (E := E1) t₀ t₁) ℝ :=
  (HolderSpace.compLeftL ((ContinuousLinearMap.apply ℝ ℝ e0).comp
    (ContinuousLinearMap.apply ℝ (E1 →L[ℝ] ℝ) e0))).comp spatialSecondFDerivL

@[simp]
theorem dx1L_apply (hα : α ≤ 1) (u : ParabolicC2HolderSpace α E1 ℝ ht)
    (p : slab (E := E1) t₀ t₁) :
    dx1L hα u p = spatialFDerivL u p e0 := by
  simp [dx1L]

@[simp]
theorem dx2L_apply (u : ParabolicC2HolderSpace α E1 ℝ ht) (p : slab (E := E1) t₀ t₁) :
    dx2L u p = spatialSecondFDerivL u p e0 e0 := by
  simp [dx2L]

theorem norm_dx1L_le (hα : α ≤ 1) (u : ParabolicC2HolderSpace α E1 ℝ ht) :
    ‖dx1L hα u‖ ≤ 24 * ‖u‖ := by
  have hev : ‖ContinuousLinearMap.apply ℝ ℝ e0‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
      simpa [norm_e0] using L.le_opNorm e0
  have h1 : ‖dx1L hα u‖ ≤ 1 * ‖spatialFDerivHolderL hα u‖ := by
    rw [dx1L, ContinuousLinearMap.comp_apply]
    exact (HolderSpace.compLeftL _).le_of_opNorm_le
      ((HolderSpace.norm_compLeftL_le _).trans hev) _
  have h2 : ‖spatialFDerivHolderL hα u‖ ≤ 24 * ‖u‖ := by
    have h := norm_valueHolderL_add_norm_spatialFDerivHolderL_le hα u one_pos le_rfl
    simp only [Real.one_rpow, mul_one] at h
    linarith [norm_nonneg (valueHolderL hα u), norm_valueL_le u]
  linarith

theorem norm_dx2L_le (u : ParabolicC2HolderSpace α E1 ℝ ht) :
    ‖dx2L u‖ ≤ ‖u‖ := by
  have hev : ‖(ContinuousLinearMap.apply ℝ ℝ e0).comp
      (ContinuousLinearMap.apply ℝ (E1 →L[ℝ] ℝ) e0)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun H ↦ by
      simpa [norm_e0] using H.le_opNorm₂ e0 e0
  rw [dx2L, ContinuousLinearMap.comp_apply]
  exact ((HolderSpace.compLeftL _).le_of_opNorm_le
    ((HolderSpace.norm_compLeftL_le _).trans hev) _).trans
    (by simpa using norm_spatialSecondFDerivL_le u)

theorem hasDerivAt_spatialSlice_coord1 (hα : α ≤ 1) (u : ParabolicC2HolderSpace α E1 ℝ ht)
    (t : Icc t₀ t₁) (x : ℝ) :
    HasDerivAt (fun y ↦ u (slabMk (coord1.symm y) t))
      (dx1L hα u (slabMk (coord1.symm x) t)) x := by
  rw [dx1L_apply]
  exact (u.hasSpatialFDerivAt t (coord1.symm x)).comp_hasDerivAt x (hasDerivAt_coord1_symm x)

theorem hasDerivAt_dx1L_coord1 (hα : α ≤ 1) (u : ParabolicC2HolderSpace α E1 ℝ ht)
    (t : Icc t₀ t₁) (x : ℝ) :
    HasDerivAt (fun y ↦ dx1L hα u (slabMk (coord1.symm y) t))
      (dx2L u (slabMk (coord1.symm x) t)) x := by
  rw [dx2L_apply]
  have hfun : (fun y ↦ dx1L hα u (slabMk (coord1.symm y) t)) =
      (fun L : E1 →L[ℝ] ℝ ↦ L e0) ∘ (fun y ↦ spatialFDerivL u (slabMk (coord1.symm y) t)) := by
    ext y; simp
  rw [hfun]
  have h1 : HasDerivAt (fun y ↦ spatialFDerivL u (slabMk (coord1.symm y) t))
      (spatialSecondFDerivL u (slabMk (coord1.symm x) t) e0) x :=
    (u.hasSpatialSecondFDerivAt t (coord1.symm x)).comp_hasDerivAt x (hasDerivAt_coord1_symm x)
  exact (ContinuousLinearMap.apply ℝ ℝ e0).hasFDerivAt.comp_hasDerivAt x h1

theorem euclideanParabolicOperatorL_oneD_apply (hα : α ≤ 1)
    (a b c : HolderSpace α (slab (E := E1) t₀ t₁) ℝ)
    (u : ParabolicC2HolderSpace α E1 ℝ ht) (p : slab (E := E1) t₀ t₁) :
    euclideanParabolicOperatorL hα (fun _ _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) c u p =
      timeDerivL u p - (a p * dx2L u p + b p * dx1L hα u p + c p * u p) := by
  rw [euclideanParabolicOperatorL_apply, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one,
    dx1L_apply, dx2L_apply, e0]

theorem uniformlyElliptic_oneD {a : HolderSpace α (slab (E := E1) t₀ t₁) ℝ} {lam : ℝ}
    (ha : ∀ p, lam ≤ a p) :
    ∀ p (ξ : E1), lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun _ _ : Fin 1 ↦ a p).toQuadraticForm' ξ := by
  intro p ξ
  simp only [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Matrix.of_apply,
    Fin.sum_univ_one]
  have hnorm : ‖ξ‖ ^ 2 = ξ 0 * ξ 0 := by
    rw [norm_eq_abs_coord1, sq_abs, sq]; rfl
  rw [hnorm]
  have hsq : 0 ≤ ξ 0 * ξ 0 := mul_self_nonneg (ξ 0)
  have hle := ha p
  nlinarith

end OneDEuclidean

/-! ### Temporal Integration Operator on Slabs -/

section TimeIntegration

variable {α : ℝ≥0} {t₀ t₁ : ℝ}

/-- Raw temporal integral `p = (x, t) ↦ ∫_{t₀}^t f(x, s) ds` on a closed slab. -/
def timeIntFun (ht : t₀ < t₁) (f : HolderSpace α (slab (E := E1) t₀ t₁) ℝ)
    (p : slab (E := E1) t₀ t₁) : ℝ :=
  ∫ s in t₀..(slabTime p : ℝ),
    timeExtension ht.le (f : slab (E := E1) t₀ t₁ → ℝ) (p : ParabolicSpaceTime E1).space s

theorem timeIntFun_slabMk (ht : t₀ < t₁) (f : HolderSpace α (slab (E := E1) t₀ t₁) ℝ)
    (x : E1) (t : Icc t₀ t₁) :
    timeIntFun ht f (slabMk x t) =
      ∫ s in t₀..(t : ℝ), timeExtension ht.le (f : slab (E := E1) t₀ t₁ → ℝ) x s := by
  simp [timeIntFun]

private lemma norm_timeExtension_holder_le (ht : t₀ < t₁)
    (f : HolderSpace α (slab (E := E1) t₀ t₁) ℝ) (s : ℝ) (x : E1) :
    ‖timeExtension ht.le (f : slab (E := E1) t₀ t₁ → ℝ) x s‖ ≤ ‖f.toBoundedContinuousFunction‖ := by
  simpa only [HolderSpace.coe_toBoundedContinuousFunction] using
    norm_timeExtension_le ht.le f.toBoundedContinuousFunction s x

private lemma intervalIntegrable_timeExtension (ht : t₀ < t₁)
    (f : HolderSpace α (slab (E := E1) t₀ t₁) ℝ) (x : E1) (s₁ s₂ : ℝ) :
    IntervalIntegrable (timeExtension ht.le (f : slab (E := E1) t₀ t₁ → ℝ) x) volume s₁ s₂ := by
  have hc : Continuous (timeExtension ht.le (f : slab (E := E1) t₀ t₁ → ℝ) x) :=
    (continuous_timeExtension ht.le f.continuous).comp (continuous_id.prodMk continuous_const)
  exact hc.intervalIntegrable s₁ s₂

private lemma abs_timeIntFun_le (ht : t₀ < t₁) (f : HolderSpace α (slab (E := E1) t₀ t₁) ℝ)
    (p : slab (E := E1) t₀ t₁) :
    |timeIntFun ht f p| ≤ (t₁ - t₀) * ‖f.toBoundedContinuousFunction‖ := by
  have hsub : t₀ ≤ (slabTime p : ℝ) ∧ (slabTime p : ℝ) ≤ t₁ := (slabTime p).2
  have hbd : ∀ s ∈ uIoc t₀ (slabTime p : ℝ),
      ‖timeExtension ht.le (f : slab (E := E1) t₀ t₁ → ℝ) (p : ParabolicSpaceTime E1).space s‖ ≤
        ‖f.toBoundedContinuousFunction‖ := fun s _ ↦
    norm_timeExtension_holder_le ht f s _
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hsub.1)] at h1
  calc |timeIntFun ht f p|
      ≤ ‖f.toBoundedContinuousFunction‖ * ((slabTime p : ℝ) - t₀) := h1
    _ ≤ ‖f.toBoundedContinuousFunction‖ * (t₁ - t₀) := by gcongr; exact hsub.2
    _ = (t₁ - t₀) * ‖f.toBoundedContinuousFunction‖ := mul_comm _ _

private lemma dist_timeIntFun_space_le (ht : t₀ < t₁)
    (f : HolderSpace α (slab (E := E1) t₀ t₁) ℝ) (t : Icc t₀ t₁) (x y : E1) :
    dist (timeIntFun ht f (slabMk x t)) (timeIntFun ht f (slabMk y t)) ≤
      (t₁ - t₀) * (nnHolderNorm α (f : slab (E := E1) t₀ t₁ → ℝ) : ℝ) * dist x y ^ (α : ℝ) := by
  rw [timeIntFun_slabMk, timeIntFun_slabMk, Real.dist_eq,
    ← intervalIntegral.integral_sub (intervalIntegrable_timeExtension ht f x _ _)
      (intervalIntegrable_timeExtension ht f y _ _)]
  have hbd : ∀ s ∈ uIoc t₀ (t : ℝ),
      ‖timeExtension ht.le (f : slab (E := E1) t₀ t₁ → ℝ) x s -
        timeExtension ht.le (f : slab (E := E1) t₀ t₁ → ℝ) y s‖ ≤
        (nnHolderNorm α (f : slab (E := E1) t₀ t₁ → ℝ) : ℝ) * dist x y ^ (α : ℝ) := fun s _ ↦ by
    have hH := (holderWith_timeExtension ht.le f.holderWith s).dist_le x y
    simpa [Real.dist_eq, Real.norm_eq_abs] using hH
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 t.2.1)] at h1
  calc _ ≤ (nnHolderNorm α (f : slab (E := E1) t₀ t₁ → ℝ) : ℝ) * dist x y ^ (α : ℝ) *
        ((t : ℝ) - t₀) := h1
    _ ≤ (nnHolderNorm α (f : slab (E := E1) t₀ t₁ → ℝ) : ℝ) * dist x y ^ (α : ℝ) *
        (t₁ - t₀) := by gcongr; exact t.2.2
    _ = (t₁ - t₀) * (nnHolderNorm α (f : slab (E := E1) t₀ t₁ → ℝ) : ℝ) *
        dist x y ^ (α : ℝ) := by ring

private lemma dist_timeIntFun_time_le (ht : t₀ < t₁) (hα : α ≤ 1)
    (f : HolderSpace α (slab (E := E1) t₀ t₁) ℝ) (x : E1) (t s : Icc t₀ t₁) :
    dist (timeIntFun ht f (slabMk x t)) (timeIntFun ht f (slabMk x s)) ≤
      (t₁ - t₀) ^ (1 - (α : ℝ) / 2) * ‖f.toBoundedContinuousFunction‖ *
        dist t s ^ ((α / 2 : ℝ≥0) : ℝ) := by
  rw [timeIntFun_slabMk, timeIntFun_slabMk, Real.dist_eq]
  have hsub :
      (∫ τ in t₀..(t : ℝ), timeExtension ht.le (f : slab (E := E1) t₀ t₁ → ℝ) x τ) -
      (∫ τ in t₀..(s : ℝ), timeExtension ht.le (f : slab (E := E1) t₀ t₁ → ℝ) x τ) =
      ∫ τ in (s : ℝ)..(t : ℝ), timeExtension ht.le (f : slab (E := E1) t₀ t₁ → ℝ) x τ := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_timeExtension ht f x t₀ s)
      (intervalIntegrable_timeExtension ht f x s t)
    linarith
  rw [hsub]
  have hbd : ∀ τ ∈ uIoc (s : ℝ) (t : ℝ),
      ‖timeExtension ht.le (f : slab (E := E1) t₀ t₁ → ℝ) x τ‖ ≤
        ‖f.toBoundedContinuousFunction‖ := fun τ _ ↦
    norm_timeExtension_holder_le ht f τ x
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs] at h1
  have hts_le : |(t : ℝ) - (s : ℝ)| ≤ t₁ - t₀ := by
    rw [abs_le]; constructor <;> linarith [t.2.1, t.2.2, s.2.1, s.2.2]
  have hexp : 0 ≤ 1 - (α : ℝ) / 2 := by
    have : (α : ℝ) ≤ 1 := hα
    linarith
  have hpow : |(t : ℝ) - (s : ℝ)| =
      |(t : ℝ) - (s : ℝ)| ^ (1 - (α : ℝ) / 2) * |(t : ℝ) - (s : ℝ)| ^ ((α / 2 : ℝ≥0) : ℝ) := by
    rcases eq_or_lt_of_le (abs_nonneg ((t : ℝ) - (s : ℝ))) with h0 | hpos
    · rw [← h0]
      have hne1 : (1 - (α : ℝ) / 2) ≠ 0 := by
        have : (α : ℝ) ≤ 1 := hα; linarith
      rw [Real.zero_rpow hne1, zero_mul]
    · rw [← Real.rpow_add hpos]
      have : 1 - (α : ℝ) / 2 + ((α / 2 : ℝ≥0) : ℝ) = 1 := by
        push_cast; ring
      rw [this, Real.rpow_one]
  have hdist_ts : dist t s = |(t : ℝ) - (s : ℝ)| := by
    rw [Subtype.dist_eq, Real.dist_eq]
  rw [hdist_ts]
  calc _ ≤ ‖f.toBoundedContinuousFunction‖ * |(t : ℝ) - (s : ℝ)| := h1
    _ = ‖f.toBoundedContinuousFunction‖ *
        (|(t : ℝ) - (s : ℝ)| ^ (1 - (α : ℝ) / 2) * |(t : ℝ) - (s : ℝ)| ^ ((α / 2 : ℝ≥0) : ℝ)) := by
        rw [← hpow]
    _ ≤ ‖f.toBoundedContinuousFunction‖ *
        ((t₁ - t₀) ^ (1 - (α : ℝ) / 2) * |(t : ℝ) - (s : ℝ)| ^ ((α / 2 : ℝ≥0) : ℝ)) := by
        gcongr
    _ = (t₁ - t₀) ^ (1 - (α : ℝ) / 2) * ‖f.toBoundedContinuousFunction‖ *
        |(t : ℝ) - (s : ℝ)| ^ ((α / 2 : ℝ≥0) : ℝ) := by ring

private lemma eHolderNorm_timeIntFun_le (ht : t₀ < t₁) (hα : α ≤ 1)
    (f : HolderSpace α (slab (E := E1) t₀ t₁) ℝ) :
    eHolderNorm α (timeIntFun ht f) ≤
      ENNReal.ofReal ((t₁ - t₀) * (nnHolderNorm α (f : slab (E := E1) t₀ t₁ → ℝ) : ℝ)) +
        ENNReal.ofReal ((t₁ - t₀) ^ (1 - (α : ℝ) / 2) * ‖f.toBoundedContinuousFunction‖) := by
  refine (eHolderNorm_le_spaceEHolderNorm_add_timeEHolderNorm α (timeIntFun ht f)).trans
    (add_le_add ?_ ?_)
  · refine spaceEHolderNorm_le_iff.2 fun t x y ↦ ?_
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (dist_timeIntFun_space_le ht f t x y)
  · refine timeEHolderNorm_le_iff.2 fun x t s ↦ ?_
    rw [edist_dist, edist_dist,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg (α / 2)),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (dist_timeIntFun_time_le ht hα f x t s)

private lemma memHolder_timeIntFun (ht : t₀ < t₁) (hα : α ≤ 1)
    (f : HolderSpace α (slab (E := E1) t₀ t₁) ℝ) :
    MemHolder α (timeIntFun ht f) :=
  eHolderNorm_lt_top.1 ((eHolderNorm_timeIntFun_le ht hα f).trans_lt
    (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩))

private lemma continuous_timeIntFun (ht : t₀ < t₁) (hα : α ≤ 1)
    (f : HolderSpace α (slab (E := E1) t₀ t₁) ℝ) :
    Continuous (timeIntFun ht f) := by
  rcases eq_or_ne α 0 with rfl | hα0
  · refine Metric.continuous_iff.2 fun p ε hε ↦ ?_
    have hcont_t : Continuous (fun q : ℝ × E1 ↦
        ∫ s in t₀..q.1, timeExtension ht.le (f : slab (E := E1) t₀ t₁ → ℝ) q.2 s) := by
      have hjoint := continuous_timeExtension ht.le f.continuous
      refine Metric.continuous_iff.2 fun ⟨t, x⟩ η hη ↦ ?_
      have hcomp : IsCompact (Icc (min t₀ (t - 1)) (max t₀ (t + 1)) ×ˢ Metric.closedBall x 1) :=
        isCompact_Icc.prod (isCompact_closedBall x 1)
      have huc := hcomp.uniformContinuousOn_of_continuous hjoint.continuousOn
      rw [Metric.uniformContinuousOn_iff] at huc
      set L := |t - t₀| + 1
      have hL : 0 < L := by positivity
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := huc (η / (2 * L)) (by positivity)
      set δ := min (min δ₁ 1) (η / (2 * (‖f.toBoundedContinuousFunction‖ + 1)))
      have hδ_pos : 0 < δ := by positivity
      refine ⟨δ, hδ_pos, fun ⟨t', x'⟩ hdist ↦ ?_⟩
      have ht' : |t' - t| < δ := by
        have := (le_max_left _ _).trans_lt hdist
        simpa [Prod.dist_eq, Real.dist_eq] using this
      have hx' : dist x' x < δ := by
        have := (le_max_right _ _).trans_lt hdist
        simpa [Prod.dist_eq] using this
      have hsplit : (∫ s in t₀..t', timeExtension ht.le (f : slab (E := E1) t₀ t₁ → ℝ) x' s) -
          (∫ s in t₀..t, timeExtension ht.le (f : slab (E := E1) t₀ t₁ → ℝ) x s) =
          (∫ s in t₀..t, (timeExtension ht.le (f : slab (E := E1) t₀ t₁ → ℝ) x' s -
            timeExtension ht.le (f : slab (E := E1) t₀ t₁ → ℝ) x s)) +
          ∫ s in t..t', timeExtension ht.le (f : slab (E := E1) t₀ t₁ → ℝ) x' s := by
        rw [intervalIntegral.integral_sub (intervalIntegrable_timeExtension ht f x' _ _)
          (intervalIntegrable_timeExtension ht f x _ _)]
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_timeExtension ht f x' t₀ t)
          (intervalIntegrable_timeExtension ht f x' t t')
        linarith
      rw [Real.dist_eq, hsplit]
      have hpart1 : |∫ s in t₀..t, (timeExtension ht.le (f : slab (E := E1) t₀ t₁ → ℝ) x' s -
          timeExtension ht.le (f : slab (E := E1) t₀ t₁ → ℝ) x s)| ≤
          (η / (2 * L)) * |t - t₀| := by
        have hbd : ∀ s ∈ uIoc t₀ t,
            ‖timeExtension ht.le (f : slab (E := E1) t₀ t₁ → ℝ) x' s -
              timeExtension ht.le (f : slab (E := E1) t₀ t₁ → ℝ) x s‖ ≤ η / (2 * L) := by
          intro s hs
          have hs_mem : s ∈ Icc (min t₀ (t - 1)) (max t₀ (t + 1)) := by
            have h1 := (uIoc_subset_uIcc hs).1
            have h2 := (uIoc_subset_uIcc hs).2
            constructor
            · exact (min_le_min le_rfl (by linarith)).trans h1
            · exact h2.trans (max_le_max le_rfl (by linarith))
          have hx'_mem : x' ∈ Metric.closedBall x 1 := by
            rw [Metric.mem_closedBall]
            exact hx'.le.trans ((min_le_left _ _).trans (min_le_right _ _))
          have hx_mem : x ∈ Metric.closedBall x 1 := Metric.mem_closedBall_self zero_le_one
          have hpair : dist (s, x') (s, x) < δ₁ := by
            rw [Prod.dist_eq, dist_self]
            exact max_lt hδ₁_pos (hx'.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
          have := hδ₁ (s, x') ⟨hs_mem, hx'_mem⟩ (s, x) ⟨hs_mem, hx_mem⟩ hpair
          simpa [Real.dist_eq, Real.norm_eq_abs] using this.le
        simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hbd
      have hpart2 : |∫ s in t..t', timeExtension ht.le (f : slab (E := E1) t₀ t₁ → ℝ) x' s| ≤
          ‖f.toBoundedContinuousFunction‖ * |t' - t| := by
        have hbd : ∀ s ∈ uIoc t t',
            ‖timeExtension ht.le (f : slab (E := E1) t₀ t₁ → ℝ) x' s‖ ≤
              ‖f.toBoundedContinuousFunction‖ := fun s _ ↦
          norm_timeExtension_holder_le ht f s x'
        simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hbd
      have h1_lt : (η / (2 * L)) * |t - t₀| < η / 2 := by
        have : |t - t₀| < L := by dsimp [L]; linarith
        calc (η / (2 * L)) * |t - t₀|
            < (η / (2 * L)) * L := mul_lt_mul_of_pos_left this (by positivity)
          _ = η / 2 := by field_simp
      have h2_lt : ‖f.toBoundedContinuousFunction‖ * |t' - t| < η / 2 := by
        have ht'_lt : |t' - t| < η / (2 * (‖f.toBoundedContinuousFunction‖ + 1)) :=
          ht'.trans_le (min_le_right _ _)
        calc ‖f.toBoundedContinuousFunction‖ * |t' - t|
            ≤ (‖f.toBoundedContinuousFunction‖ + 1) * |t' - t| := by
              nlinarith [abs_nonneg (t' - t)]
          _ < (‖f.toBoundedContinuousFunction‖ + 1) *
              (η / (2 * (‖f.toBoundedContinuousFunction‖ + 1))) :=
              mul_lt_mul_of_pos_left ht'_lt (by positivity)
          _ = η / 2 := by field_simp
      exact (abs_add_le _ _).trans_lt (by linarith)
    have hmap : timeIntFun ht f =
        (fun q : ℝ × E1 ↦ ∫ s in t₀..q.1,
          timeExtension ht.le (f : slab (E := E1) t₀ t₁ → ℝ) q.2 s) ∘
        (fun p : slab (E := E1) t₀ t₁ ↦ ((slabTime p : ℝ), (p : ParabolicSpaceTime E1).space)) :=
      rfl
    rw [hmap]
    exact Metric.continuous_iff.1 (hcont_t.comp
      ((continuous_subtype_val.comp continuous_slabTime).prodMk
        (continuous_space.comp continuous_subtype_val))) p ε hε
  · exact (memHolder_timeIntFun ht hα f).holderWith.continuous (pos_iff_ne_zero.2 hα0)

/-- Temporal integration `f ↦ ((x, t) ↦ ∫_{t₀}^t f(x, s) ds)` as a continuous linear map on
`HolderSpace α (slab E1 t₀ t₁) ℝ`. -/
def timeIntL (ht : t₀ < t₁) (hα : α ≤ 1) :
    HolderSpace α (slab (E := E1) t₀ t₁) ℝ →L[ℝ] HolderSpace α (slab (E := E1) t₀ t₁) ℝ :=
  LinearMap.mkContinuous
    { toFun f := HolderSpace.ofBoundedContinuousFunction
        (BoundedContinuousFunction.ofNormedAddCommGroup (timeIntFun ht f)
          (continuous_timeIntFun ht hα f) ((t₁ - t₀) * ‖f.toBoundedContinuousFunction‖)
          fun p ↦ by simpa [Real.norm_eq_abs] using abs_timeIntFun_le ht f p)
        (by simpa [BoundedContinuousFunction.coe_ofNormedAddCommGroup] using
          memHolder_timeIntFun ht hα f)
      map_add' f g := HolderSpace.ext fun p ↦ by
        simp only [HolderSpace.ofBoundedContinuousFunction_apply,
          BoundedContinuousFunction.coe_ofNormedAddCommGroup, HolderSpace.add_apply]
        change timeIntFun ht (f + g) p = timeIntFun ht f p + timeIntFun ht g p
        unfold timeIntFun
        have hadd : (fun s ↦ timeExtension ht.le ((f + g : HolderSpace α _ ℝ) : _ → ℝ)
            (p : ParabolicSpaceTime E1).space s) =
            (fun s ↦ timeExtension ht.le (f : _ → ℝ) (p : ParabolicSpaceTime E1).space s +
              timeExtension ht.le (g : _ → ℝ) (p : ParabolicSpaceTime E1).space s) := by
          ext s; simp [timeExtension_def]
        rw [hadd, intervalIntegral.integral_add (intervalIntegrable_timeExtension ht f _ _ _)
          (intervalIntegrable_timeExtension ht g _ _ _)]
      map_smul' c f := HolderSpace.ext fun p ↦ by
        simp only [HolderSpace.ofBoundedContinuousFunction_apply,
          BoundedContinuousFunction.coe_ofNormedAddCommGroup, HolderSpace.smul_apply,
          RingHom.id_apply, smul_eq_mul]
        change timeIntFun ht (c • f) p = c * timeIntFun ht f p
        unfold timeIntFun
        have hsmul : (fun s ↦ timeExtension ht.le ((c • f : HolderSpace α _ ℝ) : _ → ℝ)
            (p : ParabolicSpaceTime E1).space s) =
            (fun s ↦ c * timeExtension ht.le (f : _ → ℝ) (p : ParabolicSpaceTime E1).space s) := by
          ext s; simp [timeExtension_def]
        rw [hsmul, intervalIntegral.integral_const_mul] }
    ((t₁ - t₀) + (t₁ - t₀) ^ (1 - (α : ℝ) / 2)) fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, HolderSpace.norm_def,
        HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]
      have hsup : ‖BoundedContinuousFunction.ofNormedAddCommGroup (timeIntFun ht f)
          (continuous_timeIntFun ht hα f) ((t₁ - t₀) * ‖f.toBoundedContinuousFunction‖)
          (fun p ↦ by simpa [Real.norm_eq_abs] using abs_timeIntFun_le ht f p)‖ ≤
          (t₁ - t₀) * ‖f.toBoundedContinuousFunction‖ :=
        BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _
      have hsemi_e := eHolderNorm_timeIntFun_le ht hα f
      have hsemi : (nnHolderNorm α (timeIntFun ht f) : ℝ) ≤
          (t₁ - t₀) * (nnHolderNorm α (f : slab (E := E1) t₀ t₁ → ℝ) : ℝ) +
            (t₁ - t₀) ^ (1 - (α : ℝ) / 2) * ‖f.toBoundedContinuousFunction‖ := by
        have hfin : ENNReal.ofReal ((t₁ - t₀) *
            (nnHolderNorm α (f : slab (E := E1) t₀ t₁ → ℝ) : ℝ)) +
            ENNReal.ofReal ((t₁ - t₀) ^ (1 - (α : ℝ) / 2) * ‖f.toBoundedContinuousFunction‖) ≠ ⊤ :=
          ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
        have hto := ENNReal.toReal_mono hfin hsemi_e
        rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hto
        exact hto
      have hf_norm : ‖f‖ = ‖f.toBoundedContinuousFunction‖ +
          (nnHolderNorm α (f : slab (E := E1) t₀ t₁ → ℝ) : ℝ) := by
        rw [HolderSpace.norm_def, HolderSpace.coe_toBoundedContinuousFunction]
      have hnn1 : 0 ≤ (t₁ - t₀) ^ (1 - (α : ℝ) / 2) := by positivity
      have hnn2 : 0 ≤ (nnHolderNorm α (f : slab (E := E1) t₀ t₁ → ℝ) : ℝ) := NNReal.coe_nonneg _
      have hcoe : ((BoundedContinuousFunction.ofNormedAddCommGroup (timeIntFun ht f)
          (continuous_timeIntFun ht hα f) ((t₁ - t₀) * ‖f.toBoundedContinuousFunction‖)
          (fun p ↦ by simpa [Real.norm_eq_abs] using abs_timeIntFun_le ht f p) :
          slab (E := E1) t₀ t₁ →ᵇ ℝ) : slab (E := E1) t₀ t₁ → ℝ) = timeIntFun ht f := rfl
      rw [hcoe, hf_norm]
      nlinarith

@[simp]
theorem timeIntL_apply (ht : t₀ < t₁) (hα : α ≤ 1)
    (f : HolderSpace α (slab (E := E1) t₀ t₁) ℝ) (p : slab (E := E1) t₀ t₁) :
    timeIntL ht hα f p =
      ∫ s in t₀..(slabTime p : ℝ),
        timeExtension ht.le (f : slab (E := E1) t₀ t₁ → ℝ) (p : ParabolicSpaceTime E1).space s := by
  simp [timeIntL, HolderSpace.ofBoundedContinuousFunction_apply, timeIntFun]

theorem timeIntL_slabMk (ht : t₀ < t₁) (hα : α ≤ 1)
    (f : HolderSpace α (slab (E := E1) t₀ t₁) ℝ) (x : E1) (t : Icc t₀ t₁) :
    timeIntL ht hα f (slabMk x t) =
      ∫ s in t₀..(t : ℝ), timeExtension ht.le (f : slab (E := E1) t₀ t₁ → ℝ) x s := by
  simp [timeIntL_apply]

theorem timeIntL_initial (ht : t₀ < t₁) (hα : α ≤ 1)
    (f : HolderSpace α (slab (E := E1) t₀ t₁) ℝ) (x : E1) :
    timeIntL ht hα f (slabMk x ⟨t₀, left_mem_Icc.2 ht.le⟩) = 0 := by
  rw [timeIntL_slabMk, intervalIntegral.integral_same]

theorem norm_timeIntL_le (ht : t₀ < t₁) (hα : α ≤ 1) :
    ‖timeIntL (α := α) ht hα‖ ≤ (t₁ - t₀) + (t₁ - t₀) ^ (1 - (α : ℝ) / 2) :=
  LinearMap.mkContinuous_norm_le _ (add_nonneg (sub_nonneg.2 ht.le) (by positivity)) _

theorem hasDerivWithinAt_timeIntL (ht : t₀ < t₁) (hα : α ≤ 1)
    (f : HolderSpace α (slab (E := E1) t₀ t₁) ℝ) (x : E1) (t : Icc t₀ t₁) :
    HasDerivWithinAt (timeExtension ht.le (timeIntL ht hα f : slab (E := E1) t₀ t₁ → ℝ) x)
      (f (slabMk x t)) (Icc t₀ t₁) t := by
  have hc : Continuous (timeExtension ht.le (f : slab (E := E1) t₀ t₁ → ℝ) x) :=
    (continuous_timeExtension ht.le f.continuous).comp (continuous_id.prodMk continuous_const)
  have hd : HasDerivAt (fun s ↦ ∫ τ in t₀..s,
      timeExtension ht.le (f : slab (E := E1) t₀ t₁ → ℝ) x τ)
      (timeExtension ht.le (f : slab (E := E1) t₀ t₁ → ℝ) x t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable t₀ t)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  rw [timeExtension_of_mem] at hd
  exact hd.hasDerivWithinAt.congr_of_mem (fun s hs ↦ by
    simp [timeExtension_def, projIcc_of_mem ht.le hs]) t.2

/-- Spatial differentiation under the temporal integral on a closed slab. -/
theorem hasDerivAt_timeIntL_of_hasDerivAt (ht : t₀ < t₁) (hα : α ≤ 1)
    (f f' : HolderSpace α (slab (E := E1) t₀ t₁) ℝ)
    (hf : ∀ (t : Icc t₀ t₁) (x : ℝ),
      HasDerivAt (fun y ↦ f (slabMk (coord1.symm y) t)) (f' (slabMk (coord1.symm x) t)) x)
    (t : Icc t₀ t₁) (x : ℝ) :
    HasDerivAt (fun y ↦ timeIntL ht hα f (slabMk (coord1.symm y) t))
      (timeIntL ht hα f' (slabMk (coord1.symm x) t)) x := by
  have hfun : (fun y ↦ timeIntL ht hα f (slabMk (coord1.symm y) t)) =
      fun y ↦ ∫ s in t₀..(t : ℝ),
        timeExtension ht.le (f : slab (E := E1) t₀ t₁ → ℝ) (coord1.symm y) s := by
    ext y; exact timeIntL_slabMk ht hα f (coord1.symm y) t
  rw [hfun, timeIntL_slabMk]
  have hmeas_f : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable
      (fun s ↦ timeExtension ht.le (f : slab (E := E1) t₀ t₁ → ℝ) (coord1.symm y) s)
      (volume.restrict (uIoc t₀ (t : ℝ))) :=
    Eventually.of_forall fun y ↦
      ((continuous_timeExtension ht.le f.continuous).comp
        (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have hint_f : IntervalIntegrable
      (fun s ↦ timeExtension ht.le (f : slab (E := E1) t₀ t₁ → ℝ) (coord1.symm x) s)
      volume t₀ (t : ℝ) := intervalIntegrable_timeExtension ht f (coord1.symm x) t₀ t
  have hmeas_f' : AEStronglyMeasurable
      (fun s ↦ timeExtension ht.le (f' : slab (E := E1) t₀ t₁ → ℝ) (coord1.symm x) s)
      (volume.restrict (uIoc t₀ (t : ℝ))) :=
    ((continuous_timeExtension ht.le f'.continuous).comp
      (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have hbound : ∀ᵐ s ∂volume, s ∈ uIoc t₀ (t : ℝ) → ∀ y ∈ Metric.ball x 1,
      ‖timeExtension ht.le (f' : slab (E := E1) t₀ t₁ → ℝ) (coord1.symm y) s‖ ≤
        ‖f'.toBoundedContinuousFunction‖ :=
    Eventually.of_forall fun s _ y _ ↦
      norm_timeExtension_holder_le ht f' s (coord1.symm y)
  have hint_b : IntervalIntegrable (fun _ : ℝ ↦ ‖f'.toBoundedContinuousFunction‖) volume t₀ t :=
    intervalIntegrable_const
  have hdiff : ∀ᵐ s ∂volume, s ∈ uIoc t₀ (t : ℝ) → ∀ y ∈ Metric.ball x 1,
      HasDerivAt (fun z ↦ timeExtension ht.le (f : slab (E := E1) t₀ t₁ → ℝ) (coord1.symm z) s)
        (timeExtension ht.le (f' : slab (E := E1) t₀ t₁ → ℝ) (coord1.symm y) s) y :=
    Eventually.of_forall fun s _ y _ ↦ by
      simp only [timeExtension_def]
      exact hf (projIcc t₀ t₁ ht.le s) y
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds x zero_lt_one) hmeas_f hint_f hmeas_f' hbound hint_b hdiff).2

end TimeIntegration

/-! ### Real-Power Composition and Lipschitz Stability in `HolderSpace` -/

section HolderRpow

variable {α : ℝ≥0} {X : Type*} [MetricSpace X]

private lemma rpow_abs_le_max {c C : ℝ} (hc : 0 < c) {x : ℝ} (hx : c ≤ x ∧ x ≤ C) (p : ℝ) :
    |x ^ p| ≤ max (c ^ p) (C ^ p) := by
  have hx_pos : 0 < x := hc.trans_le hx.1
  rw [abs_of_pos (Real.rpow_pos_of_pos hx_pos p)]
  rcases le_or_gt 0 p with hp | hp
  · exact (Real.rpow_le_rpow hx_pos.le hx.2 hp).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos hc hx.1 hp.le).trans (le_max_left _ _)

private lemma abs_rpow_sub_rpow_le {c C : ℝ} (hc : 0 < c) {x y : ℝ}
    (hx : c ≤ x ∧ x ≤ C) (hy : c ≤ y ∧ y ≤ C) (p : ℝ) :
    |x ^ p - y ^ p| ≤ |p| * max (c ^ (p - 1)) (C ^ (p - 1)) * |x - y| := by
  have hconv : Convex ℝ (Icc c C) := convex_Icc c C
  have hderiv : ∀ z ∈ Icc c C,
      HasDerivWithinAt (fun u : ℝ ↦ u ^ p) (p * z ^ (p - 1)) (Icc c C) z :=
    fun z hz ↦ (Real.hasDerivAt_rpow_const (Or.inl (hc.trans_le hz.1).ne')).hasDerivWithinAt
  have hbound : ∀ z ∈ Icc c C, ‖p * z ^ (p - 1)‖ ≤ |p| * max (c ^ (p - 1)) (C ^ (p - 1)) :=
    fun z hz ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (rpow_abs_le_max hc hz (p - 1)) (abs_nonneg p)
  have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hy hx
  simpa [Real.norm_eq_abs] using h

/-- Real power `x ↦ (f x) ^ p` of a uniformly positive bounded Hölder function. -/
def holderRpow (p : ℝ) (f : HolderSpace α X ℝ) {c C : ℝ} (hc : 0 < c)
    (hf : ∀ x, c ≤ f x ∧ f x ≤ C) : HolderSpace α X ℝ :=
  let M0 := max (c ^ p) (C ^ p)
  let L1 : ℝ≥0 := ⟨|p| * max (c ^ (p - 1)) (C ^ (p - 1)),
    mul_nonneg (abs_nonneg p) ((Real.rpow_pos_of_pos hc _).le.trans (le_max_left _ _))⟩
  let u : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ f x ^ p)
    (f.continuous.rpow_const fun x ↦ Or.inl (hc.trans_le (hf x).1).ne') M0
    fun x ↦ by rw [Real.norm_eq_abs]; exact rpow_abs_le_max hc (hf x) p
  have hH : HolderWith (L1 * nnHolderNorm α (f : X → ℝ)) α (u : X → ℝ) := by
    intro x y
    rw [edist_dist, edist_dist]
    have h1 : dist (f x ^ p) (f y ^ p) ≤ (L1 : ℝ) * dist (f x) (f y) := by
      rw [Real.dist_eq, Real.dist_eq]
      exact abs_rpow_sub_rpow_le hc (hf x) (hf y) p
    have h2 : dist (f x) (f y) ≤ (nnHolderNorm α (f : X → ℝ) : ℝ) * dist x y ^ (α : ℝ) :=
      f.holderWith.dist_le x y
    have h3 : dist (f x ^ p) (f y ^ p) ≤
        ((L1 * nnHolderNorm α (f : X → ℝ) : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
      have := h1.trans (mul_le_mul_of_nonneg_left h2 L1.2)
      rw [NNReal.coe_mul, mul_assoc]
      exact this
    rw [ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    exact ENNReal.ofReal_le_ofReal h3
  HolderSpace.ofBoundedContinuousFunction u hH.memHolder

@[simp]
theorem holderRpow_apply (p : ℝ) (f : HolderSpace α X ℝ) {c C : ℝ} (hc : 0 < c)
    (hf : ∀ x, c ≤ f x ∧ f x ≤ C) (x : X) :
    holderRpow p f hc hf x = f x ^ p := by
  simp [holderRpow, HolderSpace.ofBoundedContinuousFunction_apply]

theorem norm_holderRpow_le (p : ℝ) (f : HolderSpace α X ℝ) {c C : ℝ} (hc : 0 < c)
    (hf : ∀ x, c ≤ f x ∧ f x ≤ C) :
    ‖holderRpow p f hc hf‖ ≤
      max (c ^ p) (C ^ p) + |p| * max (c ^ (p - 1)) (C ^ (p - 1)) * ‖f‖ := by
  set M0 := max (c ^ p) (C ^ p)
  set L1 : ℝ≥0 := ⟨|p| * max (c ^ (p - 1)) (C ^ (p - 1)),
    mul_nonneg (abs_nonneg p) ((Real.rpow_pos_of_pos hc _).le.trans (le_max_left _ _))⟩
  have hM0 : 0 ≤ M0 := (Real.rpow_pos_of_pos hc _).le.trans (le_max_left _ _)
  rw [HolderSpace.norm_def]
  have hsup : ‖(holderRpow p f hc hf).toBoundedContinuousFunction‖ ≤ M0 :=
    (BoundedContinuousFunction.norm_le hM0).2 fun x ↦ by
      rw [HolderSpace.toBoundedContinuousFunction_apply, holderRpow_apply, Real.norm_eq_abs]
      exact rpow_abs_le_max hc (hf x) p
  have hH : HolderWith (L1 * nnHolderNorm α (f : X → ℝ)) α
      ((holderRpow p f hc hf).toBoundedContinuousFunction : X → ℝ) := by
    intro x y
    rw [HolderSpace.coe_toBoundedContinuousFunction, holderRpow_apply, holderRpow_apply,
      edist_dist, edist_dist]
    have h1 : dist (f x ^ p) (f y ^ p) ≤ (L1 : ℝ) * dist (f x) (f y) := by
      rw [Real.dist_eq, Real.dist_eq]
      exact abs_rpow_sub_rpow_le hc (hf x) (hf y) p
    have h2 : dist (f x) (f y) ≤ (nnHolderNorm α (f : X → ℝ) : ℝ) * dist x y ^ (α : ℝ) :=
      f.holderWith.dist_le x y
    rw [ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [NNReal.coe_mul, mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 L1.2)
  have hsemi : (nnHolderNorm α ((holderRpow p f hc hf).toBoundedContinuousFunction : X → ℝ) : ℝ) ≤
      (L1 : ℝ) * (nnHolderNorm α (f : X → ℝ) : ℝ) := by
    exact_mod_cast hH.nnholderNorm_le
  have hfn : (nnHolderNorm α (f : X → ℝ) : ℝ) ≤ ‖f‖ := by
    simpa [HolderSpace.coe_toBoundedContinuousFunction] using f.nnHolderNorm_le
  have hL1 : (0 : ℝ) ≤ (L1 : ℝ) := L1.2
  have hL1_eq : (L1 : ℝ) = |p| * max (c ^ (p - 1)) (C ^ (p - 1)) := rfl
  rw [← hL1_eq]
  nlinarith

/-- Explicit Hölder-norm Lipschitz bound for `f ↦ f ^ p` on `[c, C]`, via the integral form of
the mean value theorem and submultiplicativity of `HolderSpace`. -/
theorem norm_holderRpow_sub_le (p : ℝ) (f g : HolderSpace α X ℝ) {c C : ℝ} (hc : 0 < c)
    (hf : ∀ x, c ≤ f x ∧ f x ≤ C) (hg : ∀ x, c ≤ g x ∧ g x ≤ C) :
    ‖holderRpow p f hc hf - holderRpow p g hc hg‖ ≤
      (|p| * max (c ^ (p - 1)) (C ^ (p - 1)) +
        |p| * |p - 1| * max (c ^ (p - 2)) (C ^ (p - 2)) * (‖f‖ + ‖g‖)) * ‖f - g‖ := by
  set M1 := max (c ^ (p - 1)) (C ^ (p - 1))
  set L2 := |p - 1| * max (c ^ (p - 2)) (C ^ (p - 2))
  have hM1 : 0 ≤ M1 := (Real.rpow_pos_of_pos hc _).le.trans (le_max_left _ _)
  have hL2 : 0 ≤ L2 := mul_nonneg (abs_nonneg _)
    ((Real.rpow_pos_of_pos hc _).le.trans (le_max_left _ _))
  let q : ℝ → X → ℝ := fun θ x ↦ p * ((1 - θ) * g x + θ * f x) ^ (p - 1)
  have hconv_val : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ x,
      c ≤ (1 - θ) * g x + θ * f x ∧ (1 - θ) * g x + θ * f x ≤ C := fun θ hθ x ↦ by
    constructor <;> nlinarith [hθ.1, hθ.2, (hf x).1, (hf x).2, (hg x).1, (hg x).2]
  have hq_cont : ∀ x, ContinuousOn (fun θ ↦ q θ x) (Icc 0 1) := fun x ↦ by
    refine continuousOn_const.mul (ContinuousOn.rpow_const ?_ fun θ hθ ↦
      Or.inl (hc.trans_le (hconv_val θ hθ x).1).ne')
    exact ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add
      (continuousOn_id.mul continuousOn_const)
  have hq_int : ∀ x, IntervalIntegrable (fun θ ↦ q θ x) volume 0 1 := fun x ↦
    (hq_cont x).intervalIntegrable_of_Icc zero_le_one
  let hfun : X → ℝ := fun x ↦ ∫ θ in (0 : ℝ)..1, q θ x
  have hftc : ∀ x, f x ^ p - g x ^ p = (f x - g x) * hfun x := fun x ↦ by
    let φ : ℝ → ℝ := fun θ ↦ ((1 - θ) * g x + θ * f x) ^ p
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt φ ((f x - g x) * q θ x) θ := fun θ hθ ↦ by
      rw [uIcc_of_le zero_le_one] at hθ
      have hlin : HasDerivAt (fun s : ℝ ↦ (1 - s) * g x + s * f x) (f x - g x) θ := by
        have h1 := ((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ)).mul_const (g x)
        have h2 := (hasDerivAt_id θ).mul_const (f x)
        have h3 := h1.add h2
        have hderiv_eq : (0 - 1) * g x + 1 * f x = f x - g x := by ring
        rw [hderiv_eq] at h3
        exact h3
      have hrp := (Real.hasDerivAt_rpow_const (p := p)
        (Or.inl (hc.trans_le (hconv_val θ hθ x).1).ne')).comp θ hlin
      have hmul_eq : p * ((1 - θ) * g x + θ * f x) ^ (p - 1) * (f x - g x) =
          (f x - g x) * q θ x := by
        dsimp [q]; ring
      rw [hmul_eq] at hrp
      exact hrp
    have hint : IntervalIntegrable (fun θ ↦ (f x - g x) * q θ x) volume 0 1 :=
      (hq_int x).const_mul (f x - g x)
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [intervalIntegral.integral_const_mul] at hI
    have hφ1 : φ 1 = f x ^ p := by simp [φ]
    have hφ0 : φ 0 = g x ^ p := by simp [φ]
    rw [hφ1, hφ0] at hI
    exact hI.symm
  have hp2 : p - 1 - 1 = p - 2 := by ring
  let cL : ℝ≥0 := ⟨|p| * L2, by positivity⟩
  have hq_hold : ∀ θ ∈ uIoc (0 : ℝ) 1,
      HolderWith (cL * (nnHolderNorm α (f : X → ℝ) + nnHolderNorm α (g : X → ℝ))) α (q θ) :=
    fun θ hθ ↦ by
      rw [uIoc_of_le zero_le_one] at hθ
      have hθI : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2⟩
      intro x y
      rw [edist_dist, edist_dist]
      have hd : dist (q θ x) (q θ y) ≤
          |p| * L2 * ((nnHolderNorm α (f : X → ℝ) : ℝ) + (nnHolderNorm α (g : X → ℝ) : ℝ)) *
            dist x y ^ (α : ℝ) := by
        rw [Real.dist_eq]
        dsimp [q]
        rw [← mul_sub, abs_mul]
        have hlip := abs_rpow_sub_rpow_le hc (hconv_val θ hθI x) (hconv_val θ hθI y) (p - 1)
        rw [hp2] at hlip
        have harg : |((1 - θ) * g x + θ * f x) - ((1 - θ) * g y + θ * f y)| ≤
            ((nnHolderNorm α (f : X → ℝ) : ℝ) + (nnHolderNorm α (g : X → ℝ) : ℝ)) *
              dist x y ^ (α : ℝ) := by
          have hrew : ((1 - θ) * g x + θ * f x) - ((1 - θ) * g y + θ * f y) =
              (1 - θ) * (g x - g y) + θ * (f x - f y) := by ring
          rw [hrew]
          have h1 : |g x - g y| ≤ (nnHolderNorm α (g : X → ℝ) : ℝ) * dist x y ^ (α : ℝ) := by
            simpa [Real.dist_eq] using g.holderWith.dist_le x y
          have h2 : |f x - f y| ≤ (nnHolderNorm α (f : X → ℝ) : ℝ) * dist x y ^ (α : ℝ) := by
            simpa [Real.dist_eq] using f.holderWith.dist_le x y
          calc |(1 - θ) * (g x - g y) + θ * (f x - f y)|
              ≤ |(1 - θ) * (g x - g y)| + |θ * (f x - f y)| := abs_add_le _ _
            _ = (1 - θ) * |g x - g y| + θ * |f x - f y| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hθI.2), abs_of_nonneg hθI.1]
            _ ≤ 1 * |g x - g y| + 1 * |f x - f y| := by
                gcongr <;> linarith [hθI.1, hθI.2]
            _ ≤ _ := by linarith
        calc |p| * |((1 - θ) * g x + θ * f x) ^ (p - 1) - ((1 - θ) * g y + θ * f y) ^ (p - 1)|
            ≤ |p| * (L2 * |((1 - θ) * g x + θ * f x) - ((1 - θ) * g y + θ * f y)|) := by
              gcongr
          _ ≤ |p| * (L2 * (((nnHolderNorm α (f : X → ℝ) : ℝ) +
                (nnHolderNorm α (g : X → ℝ) : ℝ)) * dist x y ^ (α : ℝ))) := by gcongr
          _ = _ := by ring
      rw [ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α),
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [NNReal.coe_mul, NNReal.coe_add]
      exact hd
  have hh_hold := holderWith_intervalIntegral q _ α hq_int hq_hold
  have hh_norm_one : ‖(1 : ℝ) - 0‖₊ = 1 := by simp
  rw [hh_norm_one, one_mul] at hh_hold
  have hh_bd : ∀ x, ‖hfun x‖ ≤ |p| * M1 := fun x ↦ by
    have hbd : ∀ θ ∈ uIoc (0 : ℝ) 1, ‖q θ x‖ ≤ |p| * M1 := fun θ hθ ↦ by
      rw [uIoc_of_le zero_le_one] at hθ
      rw [Real.norm_eq_abs]; dsimp [q]; rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (rpow_abs_le_max hc (hconv_val θ ⟨hθ.1.le, hθ.2⟩ x) (p - 1)) (abs_nonneg p)
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    simpa using h
  have hh_cont : Continuous hfun := by
    rcases eq_or_ne α 0 with rfl | hα0
    · refine Metric.continuous_iff.2 fun x ε hε ↦ ?_
      have hfd : Continuous (fun y ↦ f y) := f.continuous
      have hgd : Continuous (fun y ↦ g y) := g.continuous
      have hq_lip : ∀ y θ, θ ∈ Icc (0 : ℝ) 1 →
          |q θ y - q θ x| ≤ |p| * L2 * (|f y - f x| + |g y - g x|) := fun y θ hθ ↦ by
        dsimp [q]; rw [← mul_sub, abs_mul]
        have hlip := abs_rpow_sub_rpow_le hc (hconv_val θ hθ y) (hconv_val θ hθ x) (p - 1)
        rw [hp2] at hlip
        have harg : |((1 - θ) * g y + θ * f y) - ((1 - θ) * g x + θ * f x)| ≤
            |f y - f x| + |g y - g x| := by
          have hrew : ((1 - θ) * g y + θ * f y) - ((1 - θ) * g x + θ * f x) =
              (1 - θ) * (g y - g x) + θ * (f y - f x) := by ring
          rw [hrew]
          calc |(1 - θ) * (g y - g x) + θ * (f y - f x)|
              ≤ (1 - θ) * |g y - g x| + θ * |f y - f x| := by
                refine (abs_add_le _ _).trans_eq ?_
                rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hθ.2), abs_of_nonneg hθ.1]
            _ ≤ 1 * |g y - g x| + 1 * |f y - f x| := by gcongr <;> linarith [hθ.1, hθ.2]
            _ = _ := by ring
        calc |p| * _ ≤ |p| * (L2 * |((1 - θ) * g y + θ * f y) - ((1 - θ) * g x + θ * f x)|) := by
              gcongr
          _ ≤ |p| * (L2 * (|f y - f x| + |g y - g x|)) := by gcongr
          _ = _ := by ring
      set K := |p| * L2 + 1
      have hK_pos : 0 < K := by positivity
      obtain ⟨δ₁, hδ₁, hfδ⟩ := Metric.continuous_iff.1 hfd x (ε / (2 * K)) (by positivity)
      obtain ⟨δ₂, hδ₂, hgδ⟩ := Metric.continuous_iff.1 hgd x (ε / (2 * K)) (by positivity)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy ↦ ?_⟩
      rw [Real.dist_eq]
      dsimp [hfun]
      rw [← intervalIntegral.integral_sub (hq_int y) (hq_int x)]
      have hbd : ∀ θ ∈ uIoc (0 : ℝ) 1,
          ‖q θ y - q θ x‖ ≤ |p| * L2 * (|f y - f x| + |g y - g x|) := fun θ hθ ↦ by
        rw [uIoc_of_le zero_le_one] at hθ
        simpa [Real.norm_eq_abs] using hq_lip y θ ⟨hθ.1.le, hθ.2⟩
      have h1 : |∫ θ in (0 : ℝ)..1, (q θ y - q θ x)| ≤
          |p| * L2 * (|f y - f x| + |g y - g x|) := by
        simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hbd
      have hfy : |f y - f x| < ε / (2 * K) := by
        simpa [Real.dist_eq] using hfδ y (hy.trans_le (min_le_left _ _))
      have hgy : |g y - g x| < ε / (2 * K) := by
        simpa [Real.dist_eq] using hgδ y (hy.trans_le (min_le_right _ _))
      have hsum : |f y - f x| + |g y - g x| < ε / K := by
        have : ε / (2 * K) + ε / (2 * K) = ε / K := by field_simp; ring
        linarith
      calc |∫ θ in (0 : ℝ)..1, (q θ y - q θ x)|
          ≤ |p| * L2 * (|f y - f x| + |g y - g x|) := h1
        _ ≤ K * (|f y - f x| + |g y - g x|) := by
            gcongr; dsimp [K]; linarith
        _ < K * (ε / K) := mul_lt_mul_of_pos_left hsum hK_pos
        _ = ε := mul_div_cancel₀ ε hK_pos.ne'
    · exact hh_hold.continuous (pos_iff_ne_zero.2 hα0)
  let hH : HolderSpace α X ℝ :=
    HolderSpace.ofBoundedContinuousFunction
      (BoundedContinuousFunction.ofNormedAddCommGroup hfun hh_cont (|p| * M1) hh_bd)
      (by simpa [BoundedContinuousFunction.coe_ofNormedAddCommGroup] using hh_hold.memHolder)
  have hprod : holderRpow p f hc hf - holderRpow p g hc hg = (f - g) * hH := by
    ext x
    simp only [HolderSpace.sub_apply, HolderSpace.mul_apply, holderRpow_apply]
    change f x ^ p - g x ^ p = (f x - g x) * hH x
    have hhH_apply : hH x = hfun x := by
      simp [hH, HolderSpace.ofBoundedContinuousFunction_apply]
    rw [hhH_apply]
    exact hftc x
  have hhH_norm : ‖hH‖ ≤ |p| * M1 + |p| * L2 * (‖f‖ + ‖g‖) := by
    rw [HolderSpace.norm_def]
    have hsup : ‖hH.toBoundedContinuousFunction‖ ≤ |p| * M1 :=
      (BoundedContinuousFunction.norm_le (by positivity)).2 fun x ↦ by
        rw [HolderSpace.toBoundedContinuousFunction_apply]
        change ‖hH x‖ ≤ |p| * M1
        have : hH x = hfun x := by simp [hH, HolderSpace.ofBoundedContinuousFunction_apply]
        rw [this]
        exact hh_bd x
    have hsemi : (nnHolderNorm α (hH.toBoundedContinuousFunction : X → ℝ) : ℝ) ≤
        |p| * L2 * ((nnHolderNorm α (f : X → ℝ) : ℝ) + (nnHolderNorm α (g : X → ℝ) : ℝ)) := by
      have hcoe : (hH.toBoundedContinuousFunction : X → ℝ) = hfun := by
        ext x
        simp [hH]
      rw [hcoe]
      have hle : (nnHolderNorm α hfun : ℝ) ≤
          ((cL * (nnHolderNorm α (f : X → ℝ) + nnHolderNorm α (g : X → ℝ)) : ℝ≥0) : ℝ) :=
        NNReal.coe_le_coe.2 hh_hold.nnholderNorm_le
      rw [NNReal.coe_mul, NNReal.coe_add] at hle
      exact hle
    have hfn : (nnHolderNorm α (f : X → ℝ) : ℝ) ≤ ‖f‖ := by
      simpa [HolderSpace.coe_toBoundedContinuousFunction] using f.nnHolderNorm_le
    have hgn : (nnHolderNorm α (g : X → ℝ) : ℝ) ≤ ‖g‖ := by
      simpa [HolderSpace.coe_toBoundedContinuousFunction] using g.nnHolderNorm_le
    have hpL2 : 0 ≤ |p| * L2 := by positivity
    nlinarith
  rw [hprod]
  calc ‖(f - g) * hH‖ ≤ ‖f - g‖ * ‖hH‖ := norm_mul_le _ _
    _ ≤ ‖f - g‖ * (|p| * M1 + |p| * L2 * (‖f‖ + ‖g‖)) :=
        mul_le_mul_of_nonneg_left hhH_norm (norm_nonneg _)
    _ = _ := by dsimp [M1, L2]; ring

end HolderRpow

end CompressibleNavierStokes

end
