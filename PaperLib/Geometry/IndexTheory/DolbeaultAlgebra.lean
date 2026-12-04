/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Contraction
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
public import TauCeti.Topology.Algebra.Module.Alternating.AlmostComplexType
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.Riemannian.FormMetric
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm
public import PaperLib.Geometry.IndexTheory.DolbeaultReduce
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Basic

/-!
# Pointwise Hermitian algebra of complex alternating forms

This module builds the fiberwise Hermitian inner product, the orthogonality of `(p, q)`-type
subspaces, the `(0, 1)` Clifford anticommutation identities, the model Hilbert space of `(0, q)`
forms on `CoordinateSpace (2 * n)`, and the bridge between `integralTopForm` and integration
against `riemannianVolume` on a compact complex manifold.

## Main declarations

* `TauCeti.hermitianFormInner`: pointwise Hermitian inner product (conjugate-linear in the first
  argument, linear in the second) on complex-valued alternating `k`-forms over a finite-dimensional
  real inner product space.
* `TauCeti.hermitianFormInner_typeProjection_left`: for an orthogonal almost complex structure `J`,
  the type projections `J.typeProjection p q` are pointwise self-adjoint and distinct `(p, q)`
  types are orthogonal.
* `TauCeti.wedgeZeroOne` and `TauCeti.interiorZeroOne`: `(0, 1)` exterior multiplication and its
  exact Hermitian adjoint, satisfying the Clifford identity
  `e_η e_η^* + e_η^* e_η = ½ ‖u‖² Id`.
* `TauCeti.zeroQSubmodule`: the Hilbert space of `(0, q)`-forms on `CoordinateSpace (2 * n)`.
* `TauCeti.integralTopForm_smul_riemannianVolumeForm_eq_integral`: identifies the top-form
  integral of `f • vol` with the Bochner integral against `riemannianVolume`.
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set
open scoped ComplexConjugate ContDiff InnerProductSpace Manifold TauCeti.ComplexManifold Topology

namespace TauCeti

/-! ### Real/imaginary decomposition and pointwise Hermitian inner product -/

section FiberAlgebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Real part of a complex-valued alternating form. -/
def reAlternating {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℂ) : V [⋀^Fin k]→L[ℝ] ℝ :=
  Complex.reCLM.compContinuousAlternatingMap α

/-- Imaginary part of a complex-valued alternating form. -/
def imAlternating {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℂ) : V [⋀^Fin k]→L[ℝ] ℝ :=
  Complex.imCLM.compContinuousAlternatingMap α

/-- Embedding of a real alternating form as a complex-valued alternating form. -/
def ofRealAlternating {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℝ) : V [⋀^Fin k]→L[ℝ] ℂ :=
  Complex.ofRealCLM.compContinuousAlternatingMap α

omit [FiniteDimensional ℝ V] in
@[simp]
theorem reAlternating_apply {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℂ) (v : Fin k → V) :
    reAlternating α v = (α v).re := by rfl

omit [FiniteDimensional ℝ V] in
@[simp]
theorem imAlternating_apply {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℂ) (v : Fin k → V) :
    imAlternating α v = (α v).im := by rfl

omit [FiniteDimensional ℝ V] in
@[simp]
theorem ofRealAlternating_apply {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℝ) (v : Fin k → V) :
    ofRealAlternating α v = (α v : ℂ) := by rfl

omit [FiniteDimensional ℝ V] in
@[simp]
theorem reAlternating_zero {k : ℕ} : reAlternating (0 : V [⋀^Fin k]→L[ℝ] ℂ) = 0 := by
  ext v; simp

omit [FiniteDimensional ℝ V] in
@[simp]
theorem imAlternating_zero {k : ℕ} : imAlternating (0 : V [⋀^Fin k]→L[ℝ] ℂ) = 0 := by
  ext v; simp

omit [FiniteDimensional ℝ V] in
@[simp]
theorem reAlternating_add {k : ℕ} (α β : V [⋀^Fin k]→L[ℝ] ℂ) :
    reAlternating (α + β) = reAlternating α + reAlternating β := by
  ext v; simp

omit [FiniteDimensional ℝ V] in
@[simp]
theorem imAlternating_add {k : ℕ} (α β : V [⋀^Fin k]→L[ℝ] ℂ) :
    imAlternating (α + β) = imAlternating α + imAlternating β := by
  ext v; simp

omit [FiniteDimensional ℝ V] in
@[simp]
theorem reAlternating_smul {k : ℕ} (c : ℂ) (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    reAlternating (c • α) = c.re • reAlternating α - c.im • imAlternating α := by
  ext v; simp [Complex.mul_re]

omit [FiniteDimensional ℝ V] in
@[simp]
theorem imAlternating_smul {k : ℕ} (c : ℂ) (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    imAlternating (c • α) = c.re • imAlternating α + c.im • reAlternating α := by
  ext v; simp [Complex.mul_im]

omit [FiniteDimensional ℝ V] in
@[simp]
theorem reAlternating_ofReal {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    reAlternating (ofRealAlternating α) = α := by
  ext v; simp

omit [FiniteDimensional ℝ V] in
@[simp]
theorem imAlternating_ofReal {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    imAlternating (ofRealAlternating α) = 0 := by
  ext v; simp

omit [FiniteDimensional ℝ V] in
theorem ofRealAlternating_re_add_im {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    ofRealAlternating (reAlternating α) + Complex.I • ofRealAlternating (imAlternating α) = α := by
  ext v
  simp [mul_comm Complex.I, Complex.re_add_im]

variable (V) in
/-- Pointwise Hermitian inner product on complex-valued alternating `k`-forms (conjugate-linear
in the first argument, linear in the second). -/
def hermitianFormInner (k : ℕ) (α β : V [⋀^Fin k]→L[ℝ] ℂ) : ℂ :=
  ((alternatingFormInner V k (reAlternating α) (reAlternating β) +
      alternatingFormInner V k (imAlternating α) (imAlternating β) : ℝ) : ℂ) +
    Complex.I * ((alternatingFormInner V k (reAlternating α) (imAlternating β) -
      alternatingFormInner V k (imAlternating α) (reAlternating β) : ℝ) : ℂ)

@[simp]
theorem hermitianFormInner_re {k : ℕ} (α β : V [⋀^Fin k]→L[ℝ] ℂ) :
    (hermitianFormInner V k α β).re =
      alternatingFormInner V k (reAlternating α) (reAlternating β) +
        alternatingFormInner V k (imAlternating α) (imAlternating β) := by
  simp [hermitianFormInner]

@[simp]
theorem hermitianFormInner_im {k : ℕ} (α β : V [⋀^Fin k]→L[ℝ] ℂ) :
    (hermitianFormInner V k α β).im =
      alternatingFormInner V k (reAlternating α) (imAlternating β) -
        alternatingFormInner V k (imAlternating α) (reAlternating β) := by
  simp [hermitianFormInner]

theorem hermitianFormInner_eq_sum {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : OrthonormalBasis ι ℝ V) {k : ℕ} (α β : V [⋀^Fin k]→L[ℝ] ℂ) :
    hermitianFormInner V k α β =
      ∑ s : powersetCard ι k,
        conj (α (b ∘ powersetCard.ofFinEmbEquiv.symm s)) *
          β (b ∘ powersetCard.ofFinEmbEquiv.symm s) := by
  apply Complex.ext
  · rw [hermitianFormInner_re, alternatingFormInner_eq_sum b, alternatingFormInner_eq_sum b,
      ← Finset.sum_add_distrib, Complex.re_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [Complex.mul_re]
  · rw [hermitianFormInner_im, alternatingFormInner_eq_sum b, alternatingFormInner_eq_sum b,
      ← Finset.sum_sub_distrib, Complex.im_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [Complex.mul_im]
    ring

theorem hermitianFormInner_conj_symm {k : ℕ} (α β : V [⋀^Fin k]→L[ℝ] ℂ) :
    conj (hermitianFormInner V k α β) = hermitianFormInner V k β α := by
  apply Complex.ext
  · simp only [Complex.conj_re, hermitianFormInner_re,
      alternatingFormInner_comm (V := V) (reAlternating α),
      alternatingFormInner_comm (V := V) (imAlternating α)]
  · simp only [Complex.conj_im, hermitianFormInner_im,
      alternatingFormInner_comm (V := V) (reAlternating α),
      alternatingFormInner_comm (V := V) (imAlternating α)]
    ring

@[simp]
theorem hermitianFormInner_zero_left {k : ℕ} (β : V [⋀^Fin k]→L[ℝ] ℂ) :
    hermitianFormInner V k 0 β = 0 := by
  apply Complex.ext <;> simp

@[simp]
theorem hermitianFormInner_zero_right {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    hermitianFormInner V k α 0 = 0 := by
  apply Complex.ext <;> simp

theorem hermitianFormInner_add_left {k : ℕ} (α₁ α₂ β : V [⋀^Fin k]→L[ℝ] ℂ) :
    hermitianFormInner V k (α₁ + α₂) β =
      hermitianFormInner V k α₁ β + hermitianFormInner V k α₂ β := by
  apply Complex.ext <;> simp <;> ring

theorem hermitianFormInner_add_right {k : ℕ} (α β₁ β₂ : V [⋀^Fin k]→L[ℝ] ℂ) :
    hermitianFormInner V k α (β₁ + β₂) =
      hermitianFormInner V k α β₁ + hermitianFormInner V k α β₂ := by
  apply Complex.ext <;> simp <;> ring

theorem hermitianFormInner_smul_left {k : ℕ} (c : ℂ) (α β : V [⋀^Fin k]→L[ℝ] ℂ) :
    hermitianFormInner V k (c • α) β = conj c * hermitianFormInner V k α β := by
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

theorem hermitianFormInner_smul_right {k : ℕ} (c : ℂ) (α β : V [⋀^Fin k]→L[ℝ] ℂ) :
    hermitianFormInner V k α (c • β) = c * hermitianFormInner V k α β := by
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

theorem hermitianFormInner_neg_left {k : ℕ} (α β : V [⋀^Fin k]→L[ℝ] ℂ) :
    hermitianFormInner V k (-α) β = -hermitianFormInner V k α β := by
  simpa using hermitianFormInner_smul_left (-1 : ℂ) α β

theorem hermitianFormInner_neg_right {k : ℕ} (α β : V [⋀^Fin k]→L[ℝ] ℂ) :
    hermitianFormInner V k α (-β) = -hermitianFormInner V k α β := by
  simpa using hermitianFormInner_smul_right (-1 : ℂ) α β

theorem hermitianFormInner_sub_left {k : ℕ} (α₁ α₂ β : V [⋀^Fin k]→L[ℝ] ℂ) :
    hermitianFormInner V k (α₁ - α₂) β =
      hermitianFormInner V k α₁ β - hermitianFormInner V k α₂ β := by
  rw [sub_eq_add_neg, hermitianFormInner_add_left, hermitianFormInner_neg_left, sub_eq_add_neg]

theorem hermitianFormInner_sub_right {k : ℕ} (α β₁ β₂ : V [⋀^Fin k]→L[ℝ] ℂ) :
    hermitianFormInner V k α (β₁ - β₂) =
      hermitianFormInner V k α β₁ - hermitianFormInner V k α β₂ := by
  rw [sub_eq_add_neg, hermitianFormInner_add_right, hermitianFormInner_neg_right, sub_eq_add_neg]

theorem hermitianFormInner_sum_left {ι : Type*} (s : Finset ι) {k : ℕ}
    (α : ι → V [⋀^Fin k]→L[ℝ] ℂ) (β : V [⋀^Fin k]→L[ℝ] ℂ) :
    hermitianFormInner V k (∑ i ∈ s, α i) β = ∑ i ∈ s, hermitianFormInner V k (α i) β := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hermitianFormInner_add_left, ih]

theorem hermitianFormInner_sum_right {ι : Type*} (s : Finset ι) {k : ℕ}
    (α : V [⋀^Fin k]→L[ℝ] ℂ) (β : ι → V [⋀^Fin k]→L[ℝ] ℂ) :
    hermitianFormInner V k α (∑ i ∈ s, β i) = ∑ i ∈ s, hermitianFormInner V k α (β i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hermitianFormInner_add_right, ih]

variable (V) in
/-- Pointwise Hermitian squared norm of a complex-valued alternating `k`-form. -/
def hermitianFormNormSq (k : ℕ) (α : V [⋀^Fin k]→L[ℝ] ℂ) : ℝ :=
  (hermitianFormInner V k α α).re

theorem hermitianFormNormSq_def {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    hermitianFormNormSq V k α =
      alternatingFormInner V k (reAlternating α) (reAlternating α) +
        alternatingFormInner V k (imAlternating α) (imAlternating α) := by
  simp [hermitianFormNormSq]

theorem hermitianFormInner_self_im {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    (hermitianFormInner V k α α).im = 0 := by
  simp [alternatingFormInner_comm]

theorem hermitianFormInner_self_eq_ofReal {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    hermitianFormInner V k α α = (hermitianFormNormSq V k α : ℂ) := by
  apply Complex.ext
  · simp [hermitianFormNormSq]
  · rw [Complex.ofReal_im, hermitianFormInner_self_im]

theorem hermitianFormNormSq_nonneg {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    0 ≤ hermitianFormNormSq V k α := by
  rw [hermitianFormNormSq_def]
  exact add_nonneg (alternatingFormInner_self_nonneg _) (alternatingFormInner_self_nonneg _)

@[simp]
theorem hermitianFormNormSq_eq_zero {k : ℕ} {α : V [⋀^Fin k]→L[ℝ] ℂ} :
    hermitianFormNormSq V k α = 0 ↔ α = 0 := by
  rw [hermitianFormNormSq_def, add_eq_zero_iff_of_nonneg (alternatingFormInner_self_nonneg _)
    (alternatingFormInner_self_nonneg _), alternatingFormInner_self_eq_zero,
    alternatingFormInner_self_eq_zero]
  constructor
  · rintro ⟨hre, him⟩
    rw [← ofRealAlternating_re_add_im α, hre, him]
    ext v; simp
  · rintro rfl; simp

@[simp]
theorem hermitianFormNormSq_zero {k : ℕ} : hermitianFormNormSq V k 0 = 0 :=
  hermitianFormNormSq_eq_zero.mpr rfl

theorem hermitianFormNormSq_smul {k : ℕ} (c : ℂ) (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    hermitianFormNormSq V k (c • α) = ‖c‖ ^ 2 * hermitianFormNormSq V k α := by
  have h : hermitianFormInner V k (c • α) (c • α) =
      ((‖c‖ ^ 2 * hermitianFormNormSq V k α : ℝ) : ℂ) := by
    rw [hermitianFormInner_smul_left, hermitianFormInner_smul_right,
      hermitianFormInner_self_eq_ofReal, ← mul_assoc, mul_comm (conj c) c, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    push_cast; rfl
  have hre := congrArg Complex.re h
  rw [Complex.ofReal_re] at hre
  exact hre

/-- Real Cauchy–Schwarz inequality for `hermitianFormInner`. -/
theorem norm_hermitianFormInner_le {k : ℕ} (α β : V [⋀^Fin k]→L[ℝ] ℂ) :
    ‖hermitianFormInner V k α β‖ ≤
      Real.sqrt (hermitianFormNormSq V k α) * Real.sqrt (hermitianFormNormSq V k β) := by
  let b := stdOrthonormalBasis ℝ V
  let toVec (γ : V [⋀^Fin k]→L[ℝ] ℂ) :
      EuclideanSpace ℂ (powersetCard (Fin (finrank ℝ V)) k) :=
    WithLp.toLp 2 fun s ↦ γ (b ∘ powersetCard.ofFinEmbEquiv.symm s)
  have hinner (γ δ : V [⋀^Fin k]→L[ℝ] ℂ) :
      ⟪toVec γ, toVec δ⟫_ℂ = hermitianFormInner V k γ δ := by
    rw [hermitianFormInner_eq_sum b, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [toVec, mul_comm]
  have hnorm (γ : V [⋀^Fin k]→L[ℝ] ℂ) :
      ‖toVec γ‖ = Real.sqrt (hermitianFormNormSq V k γ) := by
    have hsq : ‖toVec γ‖ ^ 2 = hermitianFormNormSq V k γ := by
      have h1 : (‖toVec γ‖ ^ 2 : ℝ) = (⟪toVec γ, toVec γ⟫_ℂ).re := by
        simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) (toVec γ)).symm
      rw [h1, hinner γ γ]
      rfl
    rw [← hsq, Real.sqrt_sq (norm_nonneg (toVec γ))]
  rw [← hinner α β, ← hnorm α, ← hnorm β]
  exact norm_inner_le_norm (toVec α) (toVec β)

/-! ### Orthogonality of `(p, q)` types and self-adjointness of `typeProjection` -/

/-- Pullback of real alternating forms along a linear isometry equivalence preserves
`alternatingFormInner`. -/
theorem alternatingFormInner_comp_isometryEquiv {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (e : V ≃ₗᵢ[ℝ] W) {k : ℕ} (α β : W [⋀^Fin k]→L[ℝ] ℝ) :
    alternatingFormInner V k (α.compContinuousLinearMap e.toContinuousLinearMap)
        (β.compContinuousLinearMap e.toContinuousLinearMap) =
      alternatingFormInner W k α β := by
  have hmap (γ : W [⋀^Fin k]→L[ℝ] ℝ) :
      (alternatingFormEquiv V k).symm (γ.compContinuousLinearMap e.toContinuousLinearMap) =
        exteriorPower.map k e.symm.toLinearMap ((alternatingFormEquiv W k).symm γ) := by
    apply (alternatingFormEquiv V k).injective
    rw [LinearEquiv.apply_symm_apply]
    have h := LinearIsometry.alternatingFormEquiv_map e.symm.toLinearIsometry
      ((alternatingFormEquiv W k).symm γ)
    rw [LinearEquiv.apply_symm_apply] at h
    ext v
    have hv := congrArg (fun η ↦ η (e ∘ v)) h
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply] at hv
    have hev : (⇑e.symm.toLinearIsometry.toContinuousLinearMap) ∘ (⇑e ∘ v) = v := by
      ext i; simp
    rw [hev] at hv
    exact hv.symm
  rw [alternatingFormInner_apply, alternatingFormInner_apply, hmap α, hmap β]
  exact exteriorPower.inner_map_map e.symm.toLinearIsometry _ _

/-- Pullback of complex alternating forms along a linear isometry equivalence preserves
`hermitianFormInner`. -/
theorem hermitianFormInner_comp_isometryEquiv {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (e : V ≃ₗᵢ[ℝ] W) {k : ℕ} (α β : W [⋀^Fin k]→L[ℝ] ℂ) :
    hermitianFormInner V k (α.compContinuousLinearMap e.toContinuousLinearMap)
        (β.compContinuousLinearMap e.toContinuousLinearMap) =
      hermitianFormInner W k α β := by
  have hre (γ : W [⋀^Fin k]→L[ℝ] ℂ) :
      reAlternating (γ.compContinuousLinearMap e.toContinuousLinearMap) =
        (reAlternating γ).compContinuousLinearMap e.toContinuousLinearMap := by
    ext v; rfl
  have him (γ : W [⋀^Fin k]→L[ℝ] ℂ) :
      imAlternating (γ.compContinuousLinearMap e.toContinuousLinearMap) =
        (imAlternating γ).compContinuousLinearMap e.toContinuousLinearMap := by
    ext v; rfl
  apply Complex.ext <;>
    simp only [hermitianFormInner_re, hermitianFormInner_im, hre, him,
      alternatingFormInner_comp_isometryEquiv]

section OrthogonalComplexStructure

variable {J : V →L[ℝ] V}

omit [FiniteDimensional ℝ V] in
/-- For an orthogonal complex structure `J`, every vector is orthogonal to `J v`. -/
theorem inner_self_apply_of_orthogonal (hJ_sq : ∀ v, J (J v) = -v)
    (hJ_iso : ∀ v w, ⟪J v, J w⟫_ℝ = ⟪v, w⟫_ℝ) (v : V) :
    ⟪v, J v⟫_ℝ = 0 := by
  have h : ⟪v, J v⟫_ℝ = -⟪v, J v⟫_ℝ := by
    calc ⟪v, J v⟫_ℝ = ⟪J v, J (J v)⟫_ℝ := (hJ_iso v (J v)).symm
      _ = ⟪J v, -v⟫_ℝ := by rw [hJ_sq]
      _ = -⟪J v, v⟫_ℝ := inner_neg_right _ _
      _ = -⟪v, J v⟫_ℝ := by rw [real_inner_comm]
  linarith

/-- One-parameter family of orthogonal rotations `R(t) = cos t • id + sin t • J`. -/
private def complexRot (hJ_sq : ∀ v, J (J v) = -v)
    (hJ_iso : ∀ v w, ⟪J v, J w⟫_ℝ = ⟪v, w⟫_ℝ) (t : ℝ) : V ≃ₗᵢ[ℝ] V :=
  let f (s : ℝ) : V →ₗ[ℝ] V := Real.cos s • LinearMap.id + Real.sin s • J.toLinearMap
  have hcomp (s r : ℝ) (v : V) : f s (f r v) = f (s + r) v := by
    simp only [f, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      ContinuousLinearMap.coe_coe, map_add, map_smul, hJ_sq, Real.cos_add, Real.sin_add]
    module
  have hzero (v : V) : f 0 v = v := by simp [f]
  have hnorm (s : ℝ) (v : V) : ‖f s v‖ = ‖v‖ := by
    have hsq : ‖f s v‖ ^ 2 = ‖v‖ ^ 2 := by
      have horth : ⟪v, J v⟫_ℝ = 0 := inner_self_apply_of_orthogonal hJ_sq hJ_iso v
      have horth' : ⟪J v, v⟫_ℝ = 0 := by rw [real_inner_comm]; exact horth
      simp only [f, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
        ContinuousLinearMap.coe_coe, ← real_inner_self_eq_norm_sq, inner_add_left,
        inner_add_right, real_inner_smul_left, real_inner_smul_right, hJ_iso, horth, horth']
      linear_combination ⟪v, v⟫_ℝ * Real.cos_sq_add_sin_sq s
    nlinarith [norm_nonneg (f s v), norm_nonneg v]
  { toLinearEquiv := LinearEquiv.ofLinearMap (f t) (f (-t))
      (LinearMap.ext fun v ↦ by simpa [hzero] using hcomp t (-t) v)
      (LinearMap.ext fun v ↦ by simpa [hzero] using hcomp (-t) t v)
    norm_map' := hnorm t }

omit [FiniteDimensional ℝ V] in
private theorem hasDerivAt_apply_complexRot (hJ_sq : ∀ v, J (J v) = -v)
    (hJ_iso : ∀ v w, ⟪J v, J w⟫_ℝ = ⟪v, w⟫_ℝ) {k : ℕ}
    (α : V [⋀^Fin k]→L[ℝ] ℝ) (w : Fin k → V) :
    HasDerivAt (fun t : ℝ ↦ α (fun i ↦ complexRot hJ_sq hJ_iso t (w i)))
      ((J.alternatingDerivation (ofRealAlternating α) w).re) 0 := by
  let g : ℝ → Fin k → V := fun t i ↦ Real.cos t • w i + Real.sin t • J (w i)
  have hg : HasDerivAt g (fun i ↦ J (w i)) 0 := by
    rw [hasDerivAt_pi]
    intro i
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.cos t • w i) (0 : V) 0 := by
      simpa using (Real.hasDerivAt_cos 0).smul_const (w i)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin t • J (w i)) (J (w i)) 0 := by
      simpa using (Real.hasDerivAt_sin 0).smul_const (J (w i))
    simpa [g] using h1.fun_add h2
  have hcomp := (α.toContinuousMultilinearMap.hasFDerivAt (x := g 0)).comp_hasDerivAt 0 hg
  have hg0 : g 0 = w := by ext i; simp [g]
  have hval : α.toContinuousMultilinearMap.linearDeriv (g 0) (fun i ↦ J (w i)) =
      (J.alternatingDerivation (ofRealAlternating α) w).re := by
    rw [hg0, ContinuousMultilinearMap.linearDeriv_apply,
      ContinuousLinearMap.alternatingDerivation_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  rw [hval] at hcomp
  exact hcomp

/-- For an orthogonal almost complex structure `J`, the derivation `J.alternatingDerivation` is
skew-Hermitian with respect to `hermitianFormInner`. -/
theorem hermitianFormInner_alternatingDerivation_add (hJ_sq : ∀ v, J (J v) = -v)
    (hJ_iso : ∀ v w, ⟪J v, J w⟫_ℝ = ⟪v, w⟫_ℝ) {k : ℕ} (α β : V [⋀^Fin k]→L[ℝ] ℂ) :
    hermitianFormInner V k (J.alternatingDerivation α) β +
      hermitianFormInner V k α (J.alternatingDerivation β) = 0 := by
  have hreal (γ δ : V [⋀^Fin k]→L[ℝ] ℝ) :
      alternatingFormInner V k (reAlternating (J.alternatingDerivation (ofRealAlternating γ))) δ +
        alternatingFormInner V k γ
          (reAlternating (J.alternatingDerivation (ofRealAlternating δ))) = 0 := by
    let b := stdOrthonormalBasis ℝ V
    let F : ℝ → ℝ := fun t ↦
      alternatingFormInner V k
        (γ.compContinuousLinearMap (complexRot hJ_sq hJ_iso t).toContinuousLinearMap)
        (δ.compContinuousLinearMap (complexRot hJ_sq hJ_iso t).toContinuousLinearMap)
    have hF_const : F = fun _ ↦ alternatingFormInner V k γ δ :=
      funext fun t ↦ alternatingFormInner_comp_isometryEquiv (complexRot hJ_sq hJ_iso t) γ δ
    have hF_deriv0 : HasDerivAt F 0 0 := by
      rw [hF_const]; exact hasDerivAt_const 0 _
    have hF_sum : HasDerivAt F
        (∑ s : powersetCard (Fin (finrank ℝ V)) k,
          ((J.alternatingDerivation (ofRealAlternating γ)
              (b ∘ powersetCard.ofFinEmbEquiv.symm s)).re *
              δ (b ∘ powersetCard.ofFinEmbEquiv.symm s) +
            γ (b ∘ powersetCard.ofFinEmbEquiv.symm s) *
              (J.alternatingDerivation (ofRealAlternating δ)
                (b ∘ powersetCard.ofFinEmbEquiv.symm s)).re)) 0 := by
      have hFeq : F = fun t ↦
          ∑ s : powersetCard (Fin (finrank ℝ V)) k,
            γ (fun i ↦ complexRot hJ_sq hJ_iso t
                ((b ∘ powersetCard.ofFinEmbEquiv.symm s) i)) *
              δ (fun i ↦ complexRot hJ_sq hJ_iso t
                ((b ∘ powersetCard.ofFinEmbEquiv.symm s) i)) := by
        funext t
        simp [F, alternatingFormInner_eq_sum b,
          ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def]
      rw [hFeq]
      refine HasDerivAt.fun_sum fun s _ ↦ ?_
      have h1 := hasDerivAt_apply_complexRot hJ_sq hJ_iso γ
        (b ∘ powersetCard.ofFinEmbEquiv.symm s)
      have h2 := hasDerivAt_apply_complexRot hJ_sq hJ_iso δ
        (b ∘ powersetCard.ofFinEmbEquiv.symm s)
      have h0 (x : V) : complexRot hJ_sq hJ_iso 0 x = x := by simp [complexRot]
      simpa [h0, Function.comp_def] using h1.fun_mul h2
    have hzero := hF_sum.unique hF_deriv0
    rw [alternatingFormInner_eq_sum b, alternatingFormInner_eq_sum b, ← Finset.sum_add_distrib]
    simpa [reAlternating_apply] using hzero
  have hreD (γ : V [⋀^Fin k]→L[ℝ] ℂ) :
      reAlternating (J.alternatingDerivation γ) =
        reAlternating (J.alternatingDerivation (ofRealAlternating (reAlternating γ))) := by
    ext v; simp [ContinuousLinearMap.alternatingDerivation_apply]
  have himD (γ : V [⋀^Fin k]→L[ℝ] ℂ) :
      imAlternating (J.alternatingDerivation γ) =
        reAlternating (J.alternatingDerivation (ofRealAlternating (imAlternating γ))) := by
    ext v; simp [ContinuousLinearMap.alternatingDerivation_apply]
  apply Complex.ext
  · rw [Complex.add_re, hermitianFormInner_re, hermitianFormInner_re,
      hreD α, hreD β, himD α, himD β, Complex.zero_re]
    linarith [hreal (reAlternating α) (reAlternating β), hreal (imAlternating α) (imAlternating β)]
  · rw [Complex.add_im, hermitianFormInner_im, hermitianFormInner_im,
      hreD α, hreD β, himD α, himD β, Complex.zero_im]
    linarith [hreal (reAlternating α) (imAlternating β), hreal (imAlternating α) (reAlternating β)]

/-- Forms of distinct `(p, q)` types are pointwise orthogonal for an orthogonal
complex structure. -/
theorem hermitianFormInner_eq_zero_of_isOfType_ne (hJ_sq : ∀ v, J (J v) = -v)
    (hJ_iso : ∀ v w, ⟪J v, J w⟫_ℝ = ⟪v, w⟫_ℝ) {k p q p' q' : ℕ}
    {α β : V [⋀^Fin k]→L[ℝ] ℂ} (hα : α.IsOfType J p q) (hβ : β.IsOfType J p' q')
    (hne : (p, q) ≠ (p', q')) :
    hermitianFormInner V k α β = 0 := by
  have h := hermitianFormInner_alternatingDerivation_add hJ_sq hJ_iso α β
  rw [hα.alternatingDerivation_eq, hβ.alternatingDerivation_eq,
    hermitianFormInner_smul_left, hermitianFormInner_smul_right] at h
  have hconj : conj (((p : ℂ) - q) * Complex.I) = -(((p : ℂ) - q) * Complex.I) := by
    simp [Complex.conj_I]
  rw [hconj, ← add_mul] at h
  have hcoeff : -(((p : ℂ) - q) * Complex.I) + ((p' : ℂ) - q') * Complex.I ≠ 0 := by
    intro h0
    have h1 : (((p' : ℂ) - q') - ((p : ℂ) - q)) * Complex.I = 0 := by linear_combination h0
    have h2 : ((p' : ℂ) - q') = (p : ℂ) - q :=
      sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right Complex.I_ne_zero)
    have h3 : (p' : ℤ) - q' = (p : ℤ) - q := by exact_mod_cast h2
    have h4 : p + q = p' + q' := hα.add_eq.trans hβ.add_eq.symm
    exact hne (Prod.ext (by omega) (by omega))
  exact (mul_eq_zero.mp h).resolve_left hcoeff

/-- The type projections `J.typeProjection p q` are pointwise self-adjoint for an orthogonal
almost complex structure `J`. -/
theorem hermitianFormInner_typeProjection_left (hJ_sq : ∀ v, J (J v) = -v)
    (hJ_iso : ∀ v w, ⟪J v, J w⟫_ℝ = ⟪v, w⟫_ℝ) {k : ℕ} (p q : ℕ) (α β : V [⋀^Fin k]→L[ℝ] ℂ) :
    hermitianFormInner V k (J.typeProjection p q α) β =
      hermitianFormInner V k α (J.typeProjection p q β) := by
  by_cases hpq : p + q = k
  · have hα_type : (J.typeProjection p q α).IsOfType J p q := J.isOfType_typeProjection hJ_sq hpq α
    have hβ_type : (J.typeProjection p q β).IsOfType J p q := J.isOfType_typeProjection hJ_sq hpq β
    conv_lhs => rw [← J.sum_typeProjection β, hermitianFormInner_sum_right]
    conv_rhs => rw [← J.sum_typeProjection α, hermitianFormInner_sum_left]
    rw [Finset.sum_eq_single (p, q), Finset.sum_eq_single (p, q)]
    · intro pq hpq' hne
      exact hermitianFormInner_eq_zero_of_isOfType_ne hJ_sq hJ_iso
        (J.isOfType_typeProjection hJ_sq (Finset.mem_antidiagonal.mp hpq') α) hβ_type hne
    · intro hmem; exact (hmem (Finset.mem_antidiagonal.mpr hpq)).elim
    · intro pq hpq' hne
      exact hermitianFormInner_eq_zero_of_isOfType_ne hJ_sq hJ_iso hα_type
        (J.isOfType_typeProjection hJ_sq (Finset.mem_antidiagonal.mp hpq') β) (Ne.symm hne)
    · intro hmem; exact (hmem (Finset.mem_antidiagonal.mpr hpq)).elim
  · rw [J.typeProjection_eq_zero hJ_sq hpq]
    simp

/-- Pointwise Pythagoras identity across the `(p, q)`-type decomposition. -/
theorem hermitianFormNormSq_eq_sum_typeProjection (hJ_sq : ∀ v, J (J v) = -v)
    (hJ_iso : ∀ v w, ⟪J v, J w⟫_ℝ = ⟪v, w⟫_ℝ) {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    hermitianFormNormSq V k α =
      ∑ pq ∈ Finset.antidiagonal k, hermitianFormNormSq V k (J.typeProjection pq.1 pq.2 α) := by
  have h : hermitianFormInner V k α α =
      ∑ pq ∈ Finset.antidiagonal k,
        hermitianFormInner V k (J.typeProjection pq.1 pq.2 α) (J.typeProjection pq.1 pq.2 α) := by
    conv_lhs =>
      arg 3
      rw [← J.sum_typeProjection α]
    rw [hermitianFormInner_sum_left]
    refine Finset.sum_congr rfl fun pq hpq ↦ ?_
    have hidem :=
      (J.isOfType_typeProjection hJ_sq (Finset.mem_antidiagonal.mp hpq) α).typeProjection_self
    conv_lhs =>
      arg 3
      rw [← hidem]
    rw [hermitianFormInner_typeProjection_left hJ_sq hJ_iso]
  simpa [hermitianFormNormSq, Complex.re_sum] using congrArg Complex.re h

end OrthogonalComplexStructure

/-! ### Real and `(0, 1)` exterior multiplication, interior product, and Clifford identity -/

/-- Exterior multiplication on the left by `⟪u, ·⟫` on real `k`-forms. -/
def wedgeLeftR (u : V) {k : ℕ} :
    (V [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ] (V [⋀^Fin (k + 1)]→L[ℝ] ℝ) :=
  (alternatingFormEquiv V (k + 1)).toLinearMap ∘ₗ
    ExteriorAlgebra.wedgeLeft u k ∘ₗ (alternatingFormEquiv V k).symm.toLinearMap

/-- Interior product (contraction) by `u` on real `(k + 1)`-forms. -/
def interiorLeftR (u : V) {k : ℕ} :
    (V [⋀^Fin (k + 1)]→L[ℝ] ℝ) →ₗ[ℝ] (V [⋀^Fin k]→L[ℝ] ℝ) where
  toFun α := α.curryLeft u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [FiniteDimensional ℝ V] in
@[simp]
theorem interiorLeftR_apply (u : V) {k : ℕ} (α : V [⋀^Fin (k + 1)]→L[ℝ] ℝ) (v : Fin k → V) :
    interiorLeftR u α v = α (Fin.cons u v) := by rfl

theorem interiorLeftR_alternatingFormEquiv (u : V) {k : ℕ} (x : ⋀[ℝ]^(k + 1) V) :
    interiorLeftR u (alternatingFormEquiv V (k + 1) x) =
      alternatingFormEquiv V k (koszulDifferential (innerₗ V u) k x) :=
  (alternatingFormEquiv_koszulDifferential u x).symm

theorem wedgeLeftR_alternatingFormEquiv (u : V) {k : ℕ} (x : ⋀[ℝ]^k V) :
    wedgeLeftR u (alternatingFormEquiv V k x) =
      alternatingFormEquiv V (k + 1) (ExteriorAlgebra.wedgeLeft u k x) := by
  simp [wedgeLeftR]

/-- Explicit alternating expansion of `wedgeLeftR u α`. -/
theorem wedgeLeftR_apply (u : V) {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℝ) (v : Fin (k + 1) → V) :
    wedgeLeftR u α v =
      ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) * ⟪u, v i⟫_ℝ * α (i.removeNth v) := by
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv V k).surjective α
  rw [wedgeLeftR_alternatingFormEquiv]
  let lhs : ⋀[ℝ]^k V →ₗ[ℝ] ℝ :=
    (ContinuousAlternatingMap.apply ℝ V ℝ v).toLinearMap ∘ₗ
      (alternatingFormEquiv V (k + 1)).toLinearMap ∘ₗ ExteriorAlgebra.wedgeLeft u k
  let rhs : ⋀[ℝ]^k V →ₗ[ℝ] ℝ :=
    ∑ i : Fin (k + 1), ((-1 : ℝ) ^ (i : ℕ) * ⟪u, v i⟫_ℝ) •
      ((ContinuousAlternatingMap.apply ℝ V ℝ (i.removeNth v)).toLinearMap ∘ₗ
        (alternatingFormEquiv V k).toLinearMap)
  have hlr : lhs = rhs := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun w ↦ ?_)
    simp only [lhs, rhs, LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, ContinuousLinearMap.coe_coe, ContinuousAlternatingMap.apply_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, ExteriorAlgebra.wedgeLeft_ιMulti,
      alternatingFormEquiv_ιMulti_apply]
    rw [Matrix.det_succ_column_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.of_apply, Fin.cons_zero, Fin.removeNth_apply]
    have hmat :
        (Matrix.of fun a j ↦ ⟪Fin.cons (α := fun _ ↦ V) u w j, v a⟫_ℝ).submatrix
            i.succAbove Fin.succ =
          Matrix.of fun a j ↦ ⟪w j, v (i.succAbove a)⟫_ℝ := by
      ext a j
      simp [Matrix.submatrix_apply, Matrix.of_apply, Fin.cons_succ]
    rw [hmat]
  simpa [lhs, rhs] using LinearMap.congr_fun hlr x

/-- `wedgeLeftR u` is the exact adjoint of `interiorLeftR u` for `alternatingFormInner`. -/
theorem alternatingFormInner_wedgeLeftR (u : V) {k : ℕ}
    (α : V [⋀^Fin k]→L[ℝ] ℝ) (β : V [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    alternatingFormInner V (k + 1) (wedgeLeftR u α) β =
      alternatingFormInner V k α (interiorLeftR u β) := by
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv V k).surjective α
  obtain ⟨y, rfl⟩ := (alternatingFormEquiv V (k + 1)).surjective β
  rw [wedgeLeftR_alternatingFormEquiv, interiorLeftR_alternatingFormEquiv,
    alternatingFormInner_alternatingFormEquiv, alternatingFormInner_alternatingFormEquiv]
  exact inner_wedgeLeft_eq_inner_koszulDifferential u k x y

/-- Real Clifford anticommutator on positive-degree forms. -/
theorem wedgeLeftR_interiorLeftR_add (u v : V) {k : ℕ} (α : V [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    wedgeLeftR u (interiorLeftR v α) + interiorLeftR v (wedgeLeftR u α) = ⟪v, u⟫_ℝ • α := by
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv V (k + 1)).surjective α
  rw [interiorLeftR_alternatingFormEquiv, wedgeLeftR_alternatingFormEquiv,
    wedgeLeftR_alternatingFormEquiv, interiorLeftR_alternatingFormEquiv,
    ← map_add, ← map_smul]
  congr 1
  have h := LinearMap.congr_fun (wedgeLeft_comp_koszulDifferential_add (φ := innerₗ V v) u k) x
  simpa using h

/-- Real Clifford identity on `0`-forms. -/
theorem interiorLeftR_wedgeLeftR_zero (u v : V) (α : V [⋀^Fin 0]→L[ℝ] ℝ) :
    interiorLeftR v (wedgeLeftR u α) = ⟪v, u⟫_ℝ • α := by
  ext w
  rw [interiorLeftR_apply, wedgeLeftR_apply, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.cons_zero, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, real_inner_comm u v]
  congr 1

/-- Exterior multiplication on the left by `⟪u, ·⟫` on complex-valued `k`-forms. -/
def wedgeLeftC (u : V) {k : ℕ} :
    (V [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℂ] (V [⋀^Fin (k + 1)]→L[ℝ] ℂ) where
  toFun α :=
    ofRealAlternating (wedgeLeftR u (reAlternating α)) +
      Complex.I • ofRealAlternating (wedgeLeftR u (imAlternating α))
  map_add' α β := by
    ext v; simp [map_add]; ring
  map_smul' c α := by
    ext v
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- Interior product (contraction) by `u` on complex-valued `(k + 1)`-forms. -/
def interiorLeftC (u : V) {k : ℕ} :
    (V [⋀^Fin (k + 1)]→L[ℝ] ℂ) →ₗ[ℂ] (V [⋀^Fin k]→L[ℝ] ℂ) where
  toFun α := α.curryLeft u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [FiniteDimensional ℝ V] in
@[simp]
theorem interiorLeftC_apply (u : V) {k : ℕ} (α : V [⋀^Fin (k + 1)]→L[ℝ] ℂ) (v : Fin k → V) :
    interiorLeftC u α v = α (Fin.cons u v) := by rfl

@[simp]
theorem reAlternating_wedgeLeftC (u : V) {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    reAlternating (wedgeLeftC u α) = wedgeLeftR u (reAlternating α) := by
  ext v; simp [wedgeLeftC]

@[simp]
theorem imAlternating_wedgeLeftC (u : V) {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    imAlternating (wedgeLeftC u α) = wedgeLeftR u (imAlternating α) := by
  ext v; simp [wedgeLeftC]

omit [FiniteDimensional ℝ V] in
@[simp]
theorem reAlternating_interiorLeftC (u : V) {k : ℕ} (α : V [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
    reAlternating (interiorLeftC u α) = interiorLeftR u (reAlternating α) := by
  ext v; rfl

omit [FiniteDimensional ℝ V] in
@[simp]
theorem imAlternating_interiorLeftC (u : V) {k : ℕ} (α : V [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
    imAlternating (interiorLeftC u α) = interiorLeftR u (imAlternating α) := by
  ext v; rfl

/-- Explicit alternating expansion of `wedgeLeftC u α`. -/
theorem wedgeLeftC_apply (u : V) {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℂ) (v : Fin (k + 1) → V) :
    wedgeLeftC u α v =
      ∑ i : Fin (k + 1), (-1 : ℂ) ^ (i : ℕ) * (⟪u, v i⟫_ℝ : ℂ) * α (i.removeNth v) := by
  have hneg (i : Fin (k + 1)) : (-1 : ℂ) ^ (i : ℕ) = (((-1 : ℝ) ^ (i : ℕ) : ℝ) : ℂ) := by
    push_cast; rfl
  apply Complex.ext
  · rw [← reAlternating_apply, reAlternating_wedgeLeftC, wedgeLeftR_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hneg i, ← Complex.ofReal_mul]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      reAlternating_apply]
  · rw [← imAlternating_apply, imAlternating_wedgeLeftC, wedgeLeftR_apply, Complex.im_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hneg i, ← Complex.ofReal_mul]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      imAlternating_apply]

theorem wedgeLeftC_neg (u : V) {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    wedgeLeftC (-u) α = -wedgeLeftC u α := by
  ext v
  simp [wedgeLeftC_apply, Finset.sum_neg_distrib]

/-- `wedgeLeftC u` is the exact Hermitian adjoint of `interiorLeftC u`. -/
theorem hermitianFormInner_wedgeLeftC (u : V) {k : ℕ}
    (α : V [⋀^Fin k]→L[ℝ] ℂ) (β : V [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
    hermitianFormInner V (k + 1) (wedgeLeftC u α) β =
      hermitianFormInner V k α (interiorLeftC u β) := by
  apply Complex.ext <;>
    simp [alternatingFormInner_wedgeLeftR]

/-- Complex Clifford anticommutator on positive-degree forms. -/
theorem wedgeLeftC_interiorLeftC_add (u v : V) {k : ℕ} (α : V [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
    wedgeLeftC u (interiorLeftC v α) + interiorLeftC v (wedgeLeftC u α) = (⟪v, u⟫_ℝ : ℂ) • α := by
  ext w
  apply Complex.ext
  · have h := congrArg (fun η ↦ η w) (wedgeLeftR_interiorLeftR_add u v (reAlternating α))
    simpa [← reAlternating_apply] using h
  · have h := congrArg (fun η ↦ η w) (wedgeLeftR_interiorLeftR_add u v (imAlternating α))
    simpa [← imAlternating_apply] using h

/-- Complex Clifford identity on `0`-forms. -/
theorem interiorLeftC_wedgeLeftC_zero (u v : V) (α : V [⋀^Fin 0]→L[ℝ] ℂ) :
    interiorLeftC v (wedgeLeftC u α) = (⟪v, u⟫_ℝ : ℂ) • α := by
  ext w
  apply Complex.ext
  · have h := congrArg (fun η ↦ η w) (interiorLeftR_wedgeLeftR_zero u v (reAlternating α))
    simpa [← reAlternating_apply] using h
  · have h := congrArg (fun η ↦ η w) (interiorLeftR_wedgeLeftR_zero u v (imAlternating α))
    simpa [← imAlternating_apply] using h

/-- Exterior multiplication by the `(0, 1)` component
`π_{0,1}(⟪u, ·⟫) = ½ (⟪u, ·⟫ - i ⟪J u, ·⟫)`. -/
def wedgeZeroOne (J : V →L[ℝ] V) (u : V) {k : ℕ} :
    (V [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℂ] (V [⋀^Fin (k + 1)]→L[ℝ] ℂ) :=
  (2 : ℂ)⁻¹ • (wedgeLeftC u - Complex.I • wedgeLeftC (J u))

/-- Hermitian adjoint of `wedgeZeroOne J u`: contraction `½ (ι_u + i ι_{J u})`. -/
def interiorZeroOne (J : V →L[ℝ] V) (u : V) {k : ℕ} :
    (V [⋀^Fin (k + 1)]→L[ℝ] ℂ) →ₗ[ℂ] (V [⋀^Fin k]→L[ℝ] ℂ) :=
  (2 : ℂ)⁻¹ • (interiorLeftC u + Complex.I • interiorLeftC (J u))

@[simp]
theorem wedgeZeroOne_apply (J : V →L[ℝ] V) (u : V) {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    wedgeZeroOne J u α = (2 : ℂ)⁻¹ • (wedgeLeftC u α - Complex.I • wedgeLeftC (J u) α) := by rfl

omit [FiniteDimensional ℝ V] in
@[simp]
theorem interiorZeroOne_apply (J : V →L[ℝ] V) (u : V) {k : ℕ} (α : V [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
    interiorZeroOne J u α = (2 : ℂ)⁻¹ • (interiorLeftC u α + Complex.I • interiorLeftC (J u) α) :=
  by rfl

/-- `wedgeZeroOne J u` is the exact Hermitian adjoint of `interiorZeroOne J u`. -/
theorem hermitianFormInner_wedgeZeroOne (J : V →L[ℝ] V) (u : V) {k : ℕ}
    (α : V [⋀^Fin k]→L[ℝ] ℂ) (β : V [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
    hermitianFormInner V (k + 1) (wedgeZeroOne J u α) β =
      hermitianFormInner V k α (interiorZeroOne J u β) := by
  simp only [wedgeZeroOne_apply, interiorZeroOne_apply, hermitianFormInner_smul_left,
    hermitianFormInner_sub_left, hermitianFormInner_smul_right, hermitianFormInner_add_right,
    hermitianFormInner_wedgeLeftC, map_inv₀, map_ofNat, Complex.conj_I, neg_mul, sub_neg_eq_add]

/-- Intertwining of `J.alternatingDerivation` with `wedgeLeftC`:
`D_J (e_u α) = e_u (D_J α) - e_{J u} α`. -/
theorem alternatingDerivation_wedgeLeftC {J : V →L[ℝ] V} (hJ_sq : ∀ v, J (J v) = -v)
    (hJ_iso : ∀ v w, ⟪J v, J w⟫_ℝ = ⟪v, w⟫_ℝ) (u : V) {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    J.alternatingDerivation (wedgeLeftC u α) =
      wedgeLeftC u (J.alternatingDerivation α) - wedgeLeftC (J u) α := by
  have hskew (w : V) : ⟪u, J w⟫_ℝ = -⟪J u, w⟫_ℝ := by
    calc ⟪u, J w⟫_ℝ = ⟪J u, J (J w)⟫_ℝ := (hJ_iso u (J w)).symm
      _ = ⟪J u, -w⟫_ℝ := by rw [hJ_sq]
      _ = -⟪J u, w⟫_ℝ := inner_neg_right _ _
  ext v
  simp only [ContinuousLinearMap.alternatingDerivation_apply, ContinuousAlternatingMap.sub_apply,
    wedgeLeftC_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_succAbove _ i]
  have hdiag : (-1 : ℂ) ^ (i : ℕ) * (⟪u, Function.update v i (J (v i)) i⟫_ℝ : ℂ) *
      α (i.removeNth (Function.update v i (J (v i)))) =
      -((-1 : ℂ) ^ (i : ℕ) * (⟪J u, v i⟫_ℝ : ℂ) * α (i.removeNth v)) := by
    have hrem : i.removeNth (Function.update v i (J (v i))) = i.removeNth v := by
      ext j
      rw [Fin.removeNth_apply, Fin.removeNth_apply, Function.update_of_ne (Fin.succAbove_ne i j)]
    rw [Function.update_self, hskew, hrem]
    push_cast; ring
  have hoff : ∑ j : Fin k, (-1 : ℂ) ^ (i : ℕ) *
      (⟪u, Function.update v (i.succAbove j) (J (v (i.succAbove j))) i⟫_ℝ : ℂ) *
      α (i.removeNth (Function.update v (i.succAbove j) (J (v (i.succAbove j))))) =
      ∑ j : Fin k, (-1 : ℂ) ^ (i : ℕ) * (⟪u, v i⟫_ℝ : ℂ) *
        α (Function.update (i.removeNth v) j (J (i.removeNth v j))) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Function.update_of_ne (Fin.succAbove_ne i j).symm]
    congr 2
    ext l
    simp only [Fin.removeNth_apply, Function.update]
    by_cases hlj : l = j
    · subst hlj; simp
    · have hne : i.succAbove l ≠ i.succAbove j := fun h ↦ hlj (Fin.succAbove_right_injective h)
      simp [hlj, hne]
  rw [hdiag, hoff]
  ring

/-- `wedgeZeroOne J u` raises the bidegree `(p, q)` to `(p, q + 1)`. -/
theorem isOfType_wedgeZeroOne {J : V →L[ℝ] V} (hJ_sq : ∀ v, J (J v) = -v)
    (hJ_iso : ∀ v w, ⟪J v, J w⟫_ℝ = ⟪v, w⟫_ℝ) {k p q : ℕ}
    {α : V [⋀^Fin k]→L[ℝ] ℂ} (hα : α.IsOfType J p q) (u : V) :
    (wedgeZeroOne J u α).IsOfType J p (q + 1) := by
  refine ContinuousAlternatingMap.isOfType_iff.2 ⟨by have := hα.add_eq; omega, ?_⟩
  simp only [wedgeZeroOne_apply, map_smul, map_sub,
    alternatingDerivation_wedgeLeftC hJ_sq hJ_iso, hα.alternatingDerivation_eq, hJ_sq,
    wedgeLeftC_neg, sub_neg_eq_add]
  ext v
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.add_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- On a `(p, q)`-form, `wedgeZeroOne J u` agrees with
`J.typeProjection p (q + 1) ∘ wedgeLeftC u`. -/
theorem wedgeZeroOne_eq_typeProjection {J : V →L[ℝ] V} (hJ_sq : ∀ v, J (J v) = -v)
    (hJ_iso : ∀ v w, ⟪J v, J w⟫_ℝ = ⟪v, w⟫_ℝ) {k p q : ℕ}
    {α : V [⋀^Fin k]→L[ℝ] ℂ} (hα : α.IsOfType J p q) (u : V) :
    wedgeZeroOne J u α = J.typeProjection p (q + 1) (wedgeLeftC u α) := by
  let w10 : V [⋀^Fin (k + 1)]→L[ℝ] ℂ :=
    (2 : ℂ)⁻¹ • (wedgeLeftC u α + Complex.I • wedgeLeftC (J u) α)
  have hw10 : w10.IsOfType J (p + 1) q := by
    refine ContinuousAlternatingMap.isOfType_iff.2 ⟨by have := hα.add_eq; omega, ?_⟩
    simp only [w10, map_smul, map_add, alternatingDerivation_wedgeLeftC hJ_sq hJ_iso,
      hα.alternatingDerivation_eq, hJ_sq, wedgeLeftC_neg, sub_neg_eq_add]
    ext v
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.sub_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hsum : wedgeLeftC u α = w10 + wedgeZeroOne J u α := by
    ext v
    simp only [w10, wedgeZeroOne_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply, smul_eq_mul]
    ring
  rw [hsum, map_add, hw10.typeProjection_of_ne (by simp), zero_add,
    (isOfType_wedgeZeroOne hJ_sq hJ_iso hα u).typeProjection_self]

/-- `interiorZeroOne J u` lowers the bidegree `(p, q + 1)` to `(p, q)`. -/
theorem isOfType_interiorZeroOne {J : V →L[ℝ] V} (hJ_sq : ∀ v, J (J v) = -v)
    (hJ_iso : ∀ v w, ⟪J v, J w⟫_ℝ = ⟪v, w⟫_ℝ) {k p q : ℕ}
    {β : V [⋀^Fin (k + 1)]→L[ℝ] ℂ} (hβ : β.IsOfType J p (q + 1)) (u : V) :
    (interiorZeroOne J u β).IsOfType J p q := by
  have hpq : p + q = k := by have := hβ.add_eq; omega
  refine (ContinuousLinearMap.isOfType_iff_typeProjection_eq hJ_sq).2 ⟨hpq, ?_⟩
  suffices h : hermitianFormNormSq V k
      (J.typeProjection p q (interiorZeroOne J u β) - interiorZeroOne J u β) = 0 by
    exact sub_eq_zero.mp (hermitianFormNormSq_eq_zero.mp h)
  have horth : ∀ γ : V [⋀^Fin k]→L[ℝ] ℂ,
      hermitianFormInner V k γ (J.typeProjection p q (interiorZeroOne J u β) -
        interiorZeroOne J u β) = 0 := by
    intro γ
    rw [hermitianFormInner_sub_right, ← hermitianFormInner_typeProjection_left hJ_sq hJ_iso,
      ← hermitianFormInner_wedgeZeroOne, ← hermitianFormInner_wedgeZeroOne]
    conv_lhs =>
      arg 2
      rw [← J.sum_typeProjection γ, map_sum, hermitianFormInner_sum_left]
    rw [Finset.sum_eq_single (p, q)]
    · rw [sub_self]
    · intro rs hrs hne
      have htype := isOfType_wedgeZeroOne hJ_sq hJ_iso
        (J.isOfType_typeProjection hJ_sq (Finset.mem_antidiagonal.mp hrs) γ) u
      exact hermitianFormInner_eq_zero_of_isOfType_ne hJ_sq hJ_iso htype hβ
        (fun heq ↦ hne (Prod.ext (Prod.mk.inj heq).1 (Nat.succ.inj (Prod.mk.inj heq).2)))
    · intro hmem; exact (hmem (Finset.mem_antidiagonal.mpr hpq)).elim
  have h0 := horth (J.typeProjection p q (interiorZeroOne J u β) - interiorZeroOne J u β)
  simpa [hermitianFormNormSq] using congrArg Complex.re h0

/-- **Polarized `(0, 1)` Clifford anticommutator** on positive-degree forms. -/
theorem wedgeZeroOne_interiorZeroOne_polarized {J : V →L[ℝ] V}
    (hJ_sq : ∀ v, J (J v) = -v) (hJ_iso : ∀ v w, ⟪J v, J w⟫_ℝ = ⟪v, w⟫_ℝ)
    (u v : V) {k : ℕ} (α : V [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
    (wedgeZeroOne J u (interiorZeroOne J v α) + interiorZeroOne J v (wedgeZeroOne J u α)) +
      (wedgeZeroOne J v (interiorZeroOne J u α) + interiorZeroOne J u (wedgeZeroOne J v α)) =
      (⟪u, v⟫_ℝ : ℂ) • α := by
  have h1 := wedgeLeftC_interiorLeftC_add u v α
  have h2 := wedgeLeftC_interiorLeftC_add u (J v) α
  have h3 := wedgeLeftC_interiorLeftC_add (J u) v α
  have h4 := wedgeLeftC_interiorLeftC_add (J u) (J v) α
  have h1' := wedgeLeftC_interiorLeftC_add v u α
  have h2' := wedgeLeftC_interiorLeftC_add v (J u) α
  have h3' := wedgeLeftC_interiorLeftC_add (J v) u α
  have h4' := wedgeLeftC_interiorLeftC_add (J v) (J u) α
  have hvu : ⟪v, u⟫_ℝ = ⟪u, v⟫_ℝ := real_inner_comm u v
  have hJvu : ⟪J v, u⟫_ℝ = ⟪u, J v⟫_ℝ := real_inner_comm u (J v)
  have hJuv : ⟪J u, v⟫_ℝ = -⟪u, J v⟫_ℝ := by
    calc ⟪J u, v⟫_ℝ = ⟪J (J u), J v⟫_ℝ := (hJ_iso (J u) v).symm
      _ = ⟪-u, J v⟫_ℝ := by rw [hJ_sq]
      _ = -⟪u, J v⟫_ℝ := inner_neg_left _ _
  have hvJu : ⟪v, J u⟫_ℝ = -⟪u, J v⟫_ℝ := (real_inner_comm (J u) v).trans hJuv
  have hJvJu : ⟪J v, J u⟫_ℝ = ⟪u, v⟫_ℝ := (hJ_iso v u).trans hvu
  have hJuJv : ⟪J u, J v⟫_ℝ = ⟪u, v⟫_ℝ := hJ_iso u v
  ext w
  have e1 := congrArg (fun η ↦ η w) h1
  have e2 := congrArg (fun η ↦ η w) h2
  have e3 := congrArg (fun η ↦ η w) h3
  have e4 := congrArg (fun η ↦ η w) h4
  have e1' := congrArg (fun η ↦ η w) h1'
  have e2' := congrArg (fun η ↦ η w) h2'
  have e3' := congrArg (fun η ↦ η w) h3'
  have e4' := congrArg (fun η ↦ η w) h4'
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, hvu, hJvu, hJuv, hvJu, hJvJu, hJuJv, Complex.ofReal_neg]
    at e1 e2 e3 e4 e1' e2' e3' e4'
  simp only [wedgeZeroOne_apply, interiorZeroOne_apply, map_smul, map_add, map_sub,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring))
    (4 : ℂ)⁻¹ * e1 + (4 : ℂ)⁻¹ * Complex.I * e2 - (4 : ℂ)⁻¹ * Complex.I * e3 + (4 : ℂ)⁻¹ * e4 +
    (4 : ℂ)⁻¹ * e1' + (4 : ℂ)⁻¹ * Complex.I * e2' - (4 : ℂ)⁻¹ * Complex.I * e3' + (4 : ℂ)⁻¹ * e4'

/-- **Clifford identity for `wedgeZeroOne` on positive-degree forms**:
`e_η e_η^* + e_η^* e_η = ½ ‖u‖² Id`. -/
theorem wedgeZeroOne_interiorZeroOne_add {J : V →L[ℝ] V}
    (hJ_sq : ∀ v, J (J v) = -v) (hJ_iso : ∀ v w, ⟪J v, J w⟫_ℝ = ⟪v, w⟫_ℝ)
    (u : V) {k : ℕ} (α : V [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
    wedgeZeroOne J u (interiorZeroOne J u α) + interiorZeroOne J u (wedgeZeroOne J u α) =
      (((2 : ℝ)⁻¹ * ‖u‖ ^ 2 : ℝ) : ℂ) • α := by
  have h := wedgeZeroOne_interiorZeroOne_polarized hJ_sq hJ_iso u u α
  rw [real_inner_self_eq_norm_sq] at h
  ext w
  have hw := congrArg (fun η ↦ η w) h
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat] at hw ⊢
  linear_combination (2 : ℂ)⁻¹ * hw

/-- **Polarized `(0, 1)` Clifford identity on `0`-forms**. -/
theorem interiorZeroOne_wedgeZeroOne_zero_polarized {J : V →L[ℝ] V}
    (hJ_sq : ∀ v, J (J v) = -v) (hJ_iso : ∀ v w, ⟪J v, J w⟫_ℝ = ⟪v, w⟫_ℝ)
    (u v : V) (α : V [⋀^Fin 0]→L[ℝ] ℂ) :
    interiorZeroOne J v (wedgeZeroOne J u α) + interiorZeroOne J u (wedgeZeroOne J v α) =
      (⟪u, v⟫_ℝ : ℂ) • α := by
  have h1 := interiorLeftC_wedgeLeftC_zero u v α
  have h2 := interiorLeftC_wedgeLeftC_zero u (J v) α
  have h3 := interiorLeftC_wedgeLeftC_zero (J u) v α
  have h4 := interiorLeftC_wedgeLeftC_zero (J u) (J v) α
  have h1' := interiorLeftC_wedgeLeftC_zero v u α
  have h2' := interiorLeftC_wedgeLeftC_zero v (J u) α
  have h3' := interiorLeftC_wedgeLeftC_zero (J v) u α
  have h4' := interiorLeftC_wedgeLeftC_zero (J v) (J u) α
  have hvu : ⟪v, u⟫_ℝ = ⟪u, v⟫_ℝ := real_inner_comm u v
  have hJvu : ⟪J v, u⟫_ℝ = ⟪u, J v⟫_ℝ := real_inner_comm u (J v)
  have hJuv : ⟪J u, v⟫_ℝ = -⟪u, J v⟫_ℝ := by
    calc ⟪J u, v⟫_ℝ = ⟪J (J u), J v⟫_ℝ := (hJ_iso (J u) v).symm
      _ = ⟪-u, J v⟫_ℝ := by rw [hJ_sq]
      _ = -⟪u, J v⟫_ℝ := inner_neg_left _ _
  have hvJu : ⟪v, J u⟫_ℝ = -⟪u, J v⟫_ℝ := (real_inner_comm (J u) v).trans hJuv
  have hJvJu : ⟪J v, J u⟫_ℝ = ⟪u, v⟫_ℝ := (hJ_iso v u).trans hvu
  have hJuJv : ⟪J u, J v⟫_ℝ = ⟪u, v⟫_ℝ := hJ_iso u v
  ext w
  have e1 := congrArg (fun η ↦ η w) h1
  have e2 := congrArg (fun η ↦ η w) h2
  have e3 := congrArg (fun η ↦ η w) h3
  have e4 := congrArg (fun η ↦ η w) h4
  have e1' := congrArg (fun η ↦ η w) h1'
  have e2' := congrArg (fun η ↦ η w) h2'
  have e3' := congrArg (fun η ↦ η w) h3'
  have e4' := congrArg (fun η ↦ η w) h4'
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, hvu, hJvu, hJuv, hvJu, hJvJu,
    hJuJv, Complex.ofReal_neg] at e1 e2 e3 e4 e1' e2' e3' e4'
  simp only [wedgeZeroOne_apply, interiorZeroOne_apply, map_smul, map_sub,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring))
    (4 : ℂ)⁻¹ * e1 + (4 : ℂ)⁻¹ * Complex.I * e2 - (4 : ℂ)⁻¹ * Complex.I * e3 + (4 : ℂ)⁻¹ * e4 +
    (4 : ℂ)⁻¹ * e1' + (4 : ℂ)⁻¹ * Complex.I * e2' - (4 : ℂ)⁻¹ * Complex.I * e3' + (4 : ℂ)⁻¹ * e4'

/-- **Clifford identity for `wedgeZeroOne` on `0`-forms**: `e_η^* e_η = ½ ‖u‖² Id`. -/
theorem interiorZeroOne_wedgeZeroOne_zero {J : V →L[ℝ] V}
    (hJ_sq : ∀ v, J (J v) = -v) (hJ_iso : ∀ v w, ⟪J v, J w⟫_ℝ = ⟪v, w⟫_ℝ)
    (u : V) (α : V [⋀^Fin 0]→L[ℝ] ℂ) :
    interiorZeroOne J u (wedgeZeroOne J u α) = (((2 : ℝ)⁻¹ * ‖u‖ ^ 2 : ℝ) : ℂ) • α := by
  have h := interiorZeroOne_wedgeZeroOne_zero_polarized hJ_sq hJ_iso u u α
  rw [real_inner_self_eq_norm_sq] at h
  ext w
  have hw := congrArg (fun η ↦ η w) h
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat] at hw ⊢
  linear_combination (2 : ℂ)⁻¹ * hw

/-- Sharp pointwise squared-norm identity: `‖e_η α‖² + ‖e_η^* α‖² = ½ ‖u‖² ‖α‖²`. -/
theorem hermitianFormNormSq_wedgeZeroOne_add_interiorZeroOne {J : V →L[ℝ] V}
    (hJ_sq : ∀ v, J (J v) = -v) (hJ_iso : ∀ v w, ⟪J v, J w⟫_ℝ = ⟪v, w⟫_ℝ)
    (u : V) {k : ℕ} (α : V [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
    hermitianFormNormSq V (k + 2) (wedgeZeroOne J u α) +
      hermitianFormNormSq V k (interiorZeroOne J u α) =
      (2 : ℝ)⁻¹ * ‖u‖ ^ 2 * hermitianFormNormSq V (k + 1) α := by
  have h1 : hermitianFormInner V (k + 2) (wedgeZeroOne J u α) (wedgeZeroOne J u α) =
      hermitianFormInner V (k + 1) α (interiorZeroOne J u (wedgeZeroOne J u α)) :=
    hermitianFormInner_wedgeZeroOne J u α _
  have h2 : hermitianFormInner V k (interiorZeroOne J u α) (interiorZeroOne J u α) =
      hermitianFormInner V (k + 1) α (wedgeZeroOne J u (interiorZeroOne J u α)) := by
    rw [← hermitianFormInner_conj_symm (V := V) (k := k + 1), hermitianFormInner_wedgeZeroOne,
      hermitianFormInner_conj_symm]
  have hsum : hermitianFormInner V (k + 2) (wedgeZeroOne J u α) (wedgeZeroOne J u α) +
      hermitianFormInner V k (interiorZeroOne J u α) (interiorZeroOne J u α) =
      (((2 : ℝ)⁻¹ * ‖u‖ ^ 2 : ℝ) : ℂ) * hermitianFormInner V (k + 1) α α := by
    rw [h1, h2, ← hermitianFormInner_add_right,
      add_comm (interiorZeroOne J u (wedgeZeroOne J u α)),
      wedgeZeroOne_interiorZeroOne_add hJ_sq hJ_iso u α, hermitianFormInner_smul_right]
  have hre := congrArg Complex.re hsum
  rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at hre
  exact hre

/-- Sharp pointwise squared-norm identity on `0`-forms: `‖e_η α‖² = ½ ‖u‖² ‖α‖²`. -/
theorem hermitianFormNormSq_wedgeZeroOne_zero {J : V →L[ℝ] V}
    (hJ_sq : ∀ v, J (J v) = -v) (hJ_iso : ∀ v w, ⟪J v, J w⟫_ℝ = ⟪v, w⟫_ℝ)
    (u : V) (α : V [⋀^Fin 0]→L[ℝ] ℂ) :
    hermitianFormNormSq V 1 (wedgeZeroOne J u α) =
      (2 : ℝ)⁻¹ * ‖u‖ ^ 2 * hermitianFormNormSq V 0 α := by
  have h : hermitianFormInner V 1 (wedgeZeroOne J u α) (wedgeZeroOne J u α) =
      (((2 : ℝ)⁻¹ * ‖u‖ ^ 2 : ℝ) : ℂ) * hermitianFormInner V 0 α α := by
    rw [hermitianFormInner_wedgeZeroOne, interiorZeroOne_wedgeZeroOne_zero hJ_sq hJ_iso u α,
      hermitianFormInner_smul_right]
  have hre := congrArg Complex.re h
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
  exact hre

end FiberAlgebra

/-! ### Model complex structure and Hilbert space of `(0, q)`-forms on `CoordinateSpace (2 * n)` -/

section ModelZeroQ

/-- The standard orthogonal complex structure on `EuclideanSpace ℝ (Fin (2 * n))`, transported
from multiplication by `i` on `EuclideanSpace ℂ (Fin n)` via `complexToRealEuclideanCLE n`. -/
def stdComplexStruct (n : ℕ) :
    EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n)) :=
  (complexToRealEuclideanCLE n).toContinuousLinearMap.comp
    (((Complex.I • ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin n)))).comp
      (complexToRealEuclideanCLE n).symm.toContinuousLinearMap)

@[simp]
theorem stdComplexStruct_apply (n : ℕ) (v : EuclideanSpace ℝ (Fin (2 * n))) :
    stdComplexStruct n v =
      complexToRealEuclideanCLE n (Complex.I • (complexToRealEuclideanCLE n).symm v) := by rfl

theorem stdComplexStruct_sq (n : ℕ) (v : EuclideanSpace ℝ (Fin (2 * n))) :
    stdComplexStruct n (stdComplexStruct n v) = -v := by
  simp only [stdComplexStruct_apply, ContinuousLinearEquiv.symm_apply_apply, smul_smul,
    Complex.I_mul_I, neg_one_smul, map_neg, ContinuousLinearEquiv.apply_symm_apply]

theorem stdComplexStruct_inner (n : ℕ) (v w : EuclideanSpace ℝ (Fin (2 * n))) :
    ⟪stdComplexStruct n v, stdComplexStruct n w⟫_ℝ = ⟪v, w⟫_ℝ := by
  simpa only [stdComplexStruct_apply, ContinuousLinearEquiv.apply_symm_apply] using
    complexToRealEuclideanCLE_inner_smul_I n
      ((complexToRealEuclideanCLE n).symm v) ((complexToRealEuclideanCLE n).symm w)

/-- Linear equivalence identifying complex `q`-forms on `EuclideanSpace ℝ (Fin (2 * n))` with
`EuclideanSpace ℂ (powersetCard (Fin (2 * n)) q)` by evaluating on increasing tuples of the
standard orthonormal basis. -/
def formToEuclidean (n q : ℕ) :
    (EuclideanSpace ℝ (Fin (2 * n)) [⋀^Fin q]→L[ℝ] ℂ) ≃ₗ[ℂ]
      EuclideanSpace ℂ (powersetCard (Fin (2 * n)) q) :=
  let b := EuclideanSpace.basisFun (Fin (2 * n)) ℝ
  let toF : (EuclideanSpace ℝ (Fin (2 * n)) [⋀^Fin q]→L[ℝ] ℂ) →ₗ[ℂ]
      EuclideanSpace ℂ (powersetCard (Fin (2 * n)) q) :=
    { toFun := fun α ↦ WithLp.toLp 2 fun s ↦ α (b ∘ powersetCard.ofFinEmbEquiv.symm s)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective toF := by
    intro α β h
    have hnorm : hermitianFormNormSq (EuclideanSpace ℝ (Fin (2 * n))) q (α - β) = 0 := by
      have h0 : hermitianFormInner (EuclideanSpace ℝ (Fin (2 * n))) q (α - β) (α - β) = 0 := by
        rw [hermitianFormInner_eq_sum b]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hs : α (b ∘ powersetCard.ofFinEmbEquiv.symm s) =
            β (b ∘ powersetCard.ofFinEmbEquiv.symm s) :=
          congrArg (fun x ↦ x.ofLp s) h
        simp [hs]
      simpa [hermitianFormNormSq] using congrArg Complex.re h0
    exact sub_eq_zero.mp (hermitianFormNormSq_eq_zero.mp hnorm)
  have _ : FiniteDimensional ℂ (EuclideanSpace ℝ (Fin (2 * n)) [⋀^Fin q]→L[ℝ] ℂ) :=
    Module.Finite.of_injective toF hinj
  have hfin :
      Module.finrank ℂ (EuclideanSpace ℝ (Fin (2 * n)) [⋀^Fin q]→L[ℝ] ℂ) =
        Module.finrank ℂ (EuclideanSpace ℂ (powersetCard (Fin (2 * n)) q)) := by
    let eR := alternatingFormEquiv (EuclideanSpace ℝ (Fin (2 * n))) q
    have hdimR : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * n)) [⋀^Fin q]→L[ℝ] ℝ) =
        Fintype.card (powersetCard (Fin (2 * n)) q) := by
      rw [← eR.finrank_eq, Module.finrank_eq_card_basis (b.exteriorPower q).toBasis]
    have hdimC_real : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * n)) [⋀^Fin q]→L[ℝ] ℂ) =
        2 * Fintype.card (powersetCard (Fin (2 * n)) q) := by
      let eSplit : (EuclideanSpace ℝ (Fin (2 * n)) [⋀^Fin q]→L[ℝ] ℂ) ≃ₗ[ℝ]
          (EuclideanSpace ℝ (Fin (2 * n)) [⋀^Fin q]→L[ℝ] ℝ) ×
            (EuclideanSpace ℝ (Fin (2 * n)) [⋀^Fin q]→L[ℝ] ℝ) :=
        LinearEquiv.ofLinearMap
          { toFun := fun α ↦ (reAlternating α, imAlternating α)
            map_add' := fun _ _ ↦ by ext <;> simp
            map_smul' := fun r α ↦ by
              ext v <;> simp [reAlternating_apply, imAlternating_apply] }
          { toFun := fun p ↦ ofRealAlternating p.1 + Complex.I • ofRealAlternating p.2
            map_add' := fun _ _ ↦ by ext v; simp; ring
            map_smul' := fun r p ↦ by
              ext v; simp [Complex.real_smul]; ring }
          (LinearMap.ext fun p ↦ by
            ext v
            · simp
            · simp)
          (LinearMap.ext fun α ↦ ofRealAlternating_re_add_im α)
      rw [eSplit.finrank_eq, Module.finrank_prod, hdimR, ← two_mul]
    have hmul := Module.finrank_mul_finrank ℝ ℂ
      (EuclideanSpace ℝ (Fin (2 * n)) [⋀^Fin q]→L[ℝ] ℂ)
    rw [Complex.finrank_real_complex, hdimC_real] at hmul
    rw [finrank_euclideanSpace]
    omega
  LinearEquiv.ofBijective toF ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp
    hinj |> fun hsurj ↦ ⟨hinj, hsurj⟩)

@[simp]
theorem formToEuclidean_apply (n q : ℕ)
    (α : EuclideanSpace ℝ (Fin (2 * n)) [⋀^Fin q]→L[ℝ] ℂ)
    (s : powersetCard (Fin (2 * n)) q) :
    (formToEuclidean n q α).ofLp s =
      α (EuclideanSpace.basisFun (Fin (2 * n)) ℝ ∘ powersetCard.ofFinEmbEquiv.symm s) :=
  by rfl

theorem inner_formToEuclidean (n q : ℕ)
    (α β : EuclideanSpace ℝ (Fin (2 * n)) [⋀^Fin q]→L[ℝ] ℂ) :
    ⟪formToEuclidean n q α, formToEuclidean n q β⟫_ℂ =
      hermitianFormInner (EuclideanSpace ℝ (Fin (2 * n))) q α β := by
  rw [hermitianFormInner_eq_sum (EuclideanSpace.basisFun (Fin (2 * n)) ℝ), PiLp.inner_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp [formToEuclidean_apply, mul_comm]

/-- The Hilbert subspace of `EuclideanSpace ℂ (powersetCard (Fin (2 * n)) q)` corresponding to
`(0, q)` forms on `EuclideanSpace ℝ (Fin (2 * n))` for `stdComplexStruct n`. -/
def zeroQSubmodule (n q : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (powersetCard (Fin (2 * n)) q)) where
  carrier := { x | ((formToEuclidean n q).symm x).IsOfType (stdComplexStruct n) 0 q }
  add_mem' {x y} hx hy := by
    change ((formToEuclidean n q).symm (x + y)).IsOfType (stdComplexStruct n) 0 q
    rw [map_add]
    exact hx.add hy
  zero_mem' := by
    change ((formToEuclidean n q).symm 0).IsOfType (stdComplexStruct n) 0 q
    rw [map_zero]
    exact ContinuousAlternatingMap.isOfType_zero_iff.2 (zero_add q)
  smul_mem' c {x} hx := by
    change ((formToEuclidean n q).symm (c • x)).IsOfType (stdComplexStruct n) 0 q
    rw [map_smul]
    exact hx.smul c

/-- The `(0, q)` alternating form underlying an element of `zeroQSubmodule n q`. -/
def zeroQToForm (n q : ℕ) :
    ↥(zeroQSubmodule n q) →ₗ[ℂ] (EuclideanSpace ℝ (Fin (2 * n)) [⋀^Fin q]→L[ℝ] ℂ) :=
  (formToEuclidean n q).symm.toLinearMap.comp (zeroQSubmodule n q).subtype

@[simp]
theorem zeroQToForm_isOfType (n q : ℕ) (x : ↥(zeroQSubmodule n q)) :
    (zeroQToForm n q x).IsOfType (stdComplexStruct n) 0 q :=
  x.2

/-- The orthogonal projection from all `q`-forms on `EuclideanSpace ℝ (Fin (2 * n))` onto the
Hilbert space `zeroQSubmodule n q`. -/
def formToZeroQ (n q : ℕ) :
    (EuclideanSpace ℝ (Fin (2 * n)) [⋀^Fin q]→L[ℝ] ℂ) →ₗ[ℂ] ↥(zeroQSubmodule n q) where
  toFun α :=
    ⟨formToEuclidean n q ((stdComplexStruct n).typeProjection 0 q α), by
      change ((formToEuclidean n q).symm (formToEuclidean n q
        ((stdComplexStruct n).typeProjection 0 q α))).IsOfType (stdComplexStruct n) 0 q
      rw [LinearEquiv.symm_apply_apply]
      exact (stdComplexStruct n).isOfType_typeProjection (stdComplexStruct_sq n) (zero_add q) α⟩
  map_add' α β := Subtype.ext (by simp [map_add])
  map_smul' c α := Subtype.ext (by simp [map_smul])

@[simp]
theorem zeroQToForm_formToZeroQ (n q : ℕ)
    (α : EuclideanSpace ℝ (Fin (2 * n)) [⋀^Fin q]→L[ℝ] ℂ) :
    zeroQToForm n q (formToZeroQ n q α) = (stdComplexStruct n).typeProjection 0 q α := by
  simp [zeroQToForm, formToZeroQ]

@[simp]
theorem formToZeroQ_zeroQToForm (n q : ℕ) (x : ↥(zeroQSubmodule n q)) :
    formToZeroQ n q (zeroQToForm n q x) = x := by
  apply Subtype.ext
  change formToEuclidean n q ((stdComplexStruct n).typeProjection 0 q (zeroQToForm n q x)) = x.1
  rw [(zeroQToForm_isOfType n q x).typeProjection_self]
  exact LinearEquiv.apply_symm_apply (formToEuclidean n q) x.1

theorem inner_zeroQ (n q : ℕ) (x y : ↥(zeroQSubmodule n q)) :
    ⟪x, y⟫_ℂ =
      hermitianFormInner (EuclideanSpace ℝ (Fin (2 * n))) q (zeroQToForm n q x)
        (zeroQToForm n q y) := by
  change ⟪x.1, y.1⟫_ℂ = _
  rw [← inner_formToEuclidean n q]
  simp [zeroQToForm]

end ModelZeroQ

/-! ### Top-form integral vs Riemannian volume integral on compact complex manifolds -/

section VolumeBridge

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [T2Space M]
  [IsManifold 𝓘(ℂ, E) ∞ M]

omit [CompactSpace M] [T2Space M] in
/-- Smoothness of the pointwise Hermitian inner product of two smooth complex-valued forms. -/
theorem IsSmoothForm.contMDiff_hermitianFormInner
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {k : ℕ} {α β : SmoothForm 𝓘(ℝ, E) M ℂ k} :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
      (fun x ↦ hermitianFormInner (TangentSpace 𝓘(ℝ, E) x) k (α.1 x) (β.1 x)) := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  let αr : RoughForm 𝓘(ℝ, E) M ℝ k := (SmoothForm.mapCoeff Complex.reCLM α).1
  let αi : RoughForm 𝓘(ℝ, E) M ℝ k := (SmoothForm.mapCoeff Complex.imCLM α).1
  let βr : RoughForm 𝓘(ℝ, E) M ℝ k := (SmoothForm.mapCoeff Complex.reCLM β).1
  let βi : RoughForm 𝓘(ℝ, E) M ℝ k := (SmoothForm.mapCoeff Complex.imCLM β).1
  have hαr : IsSmoothForm 𝓘(ℝ, E) ∞ αr := (SmoothForm.mapCoeff Complex.reCLM α).isSmoothForm
  have hαi : IsSmoothForm 𝓘(ℝ, E) ∞ αi := (SmoothForm.mapCoeff Complex.imCLM α).isSmoothForm
  have hβr : IsSmoothForm 𝓘(ℝ, E) ∞ βr := (SmoothForm.mapCoeff Complex.reCLM β).isSmoothForm
  have hβi : IsSmoothForm 𝓘(ℝ, E) ∞ βi := (SmoothForm.mapCoeff Complex.imCLM β).isSmoothForm
  have h1 := hαr.contMDiff_alternatingFormInner hβr
  have h2 := hαi.contMDiff_alternatingFormInner hβi
  have h3 := hαr.contMDiff_alternatingFormInner hβi
  have h4 := hαi.contMDiff_alternatingFormInner hβr
  have hre := Complex.ofRealCLM.contMDiff.comp (h1.add h2)
  have him := Complex.ofRealCLM.contMDiff.comp (h3.sub h4)
  have hsum := hre.add ((Complex.I • ContinuousLinearMap.id ℝ ℂ).contMDiff.comp him)
  refine hsum.congr fun x ↦ ?_
  have hαr_x : αr x = reAlternating (α.1 x) := by ext v; simp [αr, reAlternating_apply]
  have hαi_x : αi x = imAlternating (α.1 x) := by ext v; simp [αi, imAlternating_apply]
  have hβr_x : βr x = reAlternating (β.1 x) := by ext v; simp [βr, reAlternating_apply]
  have hβi_x : βi x = imAlternating (β.1 x) := by ext v; simp [βi, imAlternating_apply]
  apply Complex.ext
  · simp [hαr_x, hαi_x, hβr_x, hβi_x]
  · simp [hαr_x, hαi_x, hβr_x, hβi_x]

omit [T2Space M] in
/-- On a compact complex manifold with a continuous Riemannian metric, integrating `f • vol` as a
top form with respect to `Manifold.Orientation.mk (complexOrientationLift E M)` agrees with the
Bochner integral of `f` against `riemannianVolume 𝓘(ℝ, E) M`. -/
theorem integralTopForm_smul_riemannianVolumeForm_eq_integral
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {f : M → ℝ} (hf : Continuous f) :
    let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := 𝓘(ℝ, E)) (n := ∞) (F := E)
    let o := Manifold.Orientation.mk (complexOrientationLift E M)
    integralTopForm o (fun x ↦ f x • riemannianVolumeForm o x) =
      ∫ x, f x ∂riemannianVolume 𝓘(ℝ, E) M := by
  classical
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, E)) (n := ∞) (F := E)
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let l := complexOrientationLift E M
  let o := Manifold.Orientation.mk l
  let b := Module.finBasis ℝ E
  let φ : RoughForm 𝓘(ℝ, E) M ℝ (finrank ℝ E) := fun x ↦ f x • riemannianVolumeForm o x
  -- Extract a finite open chart cover of `M`.
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x : M ↦ (chartAt E x).source)
    fun x _ ↦ (chartAt E x).open_source.mem_nhds (mem_chart_source E x)
  let eFin := t.equivFin
  let m := t.card
  let α : Fin m → M := fun i ↦ (eFin.symm i).1
  let u : Fin m → Set M := fun i ↦ (chartAt E (α i)).source
  have hu_open : ∀ i, IsOpen (u i) := fun i ↦ (chartAt E (α i)).open_source
  have hu_sub : ∀ i, u i ⊆ (extChartAt 𝓘(ℝ, E) (α i)).source := fun i ↦ by
    simp only [u, extChartAt_source]; exact Subset.rfl
  have hcover_univ : (Set.univ : Set M) ⊆ ⋃ i, u i := by
    intro x _
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (ht (mem_univ x))
    exact mem_iUnion.mpr ⟨eFin ⟨a, ha⟩, by simpa [α, u] using hxa⟩
  -- Top-form integrability of `f • vol`.
  have hvol_smooth : IsSmoothForm 𝓘(ℝ, E) 0 (riemannianVolumeForm o) :=
    (isSmoothForm_riemannianVolumeForm (n := (∞ : WithTop ℕ∞)) o).of_le bot_le
  have hφ_smooth : IsSmoothForm 𝓘(ℝ, E) 0 φ := by
    rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
    intro x v
    have hvf := (isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mp hvol_smooth) x v
    have hfc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 0 f x := (contMDiff_zero_iff.mpr hf).contMDiffAt
    exact (hfc.mul hvf).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      simp [φ, ContinuousAlternatingMap.smul_apply, smul_eq_mul])
  have hφ_int : IntegrableTopForm φ := hφ_smooth.integrableTopForm
    (isCompact_univ.of_isClosed_subset (_root_.isClosed_tsupport _) (subset_univ _)) b
  -- Expand the top-form integral along the disjointed cover pieces.
  dsimp only
  change integralTopForm (Manifold.Orientation.mk l) φ = _
  rw [integralTopForm_eq_sum_disjointed_chart_integrals l φ hφ_int b α u hu_open hu_sub
    ((subset_univ _).trans hcover_univ)]
  -- Each disjointed piece is Borel measurable in `M`.
  have hpiece_meas : ∀ i : Fin m, MeasurableSet (disjointed u i) := by
    intro i
    rw [disjointed_apply]
    have ho : IsOpen ((Finset.Iio i).sup u) := by
      rw [Finset.sup_set_eq_biUnion]
      exact isOpen_biUnion fun j _ ↦ hu_open j
    exact (hu_open i).measurableSet.diff ho.measurableSet
  -- Identify the signed chart integrand on each piece with `chartVolumeDensity * f`.
  have hpiece_eq : ∀ i : Fin m,
      (Orientation.signBasis l.modelOrientation b : ℝ) *
        ∫ y in (extChartAt 𝓘(ℝ, E) (α i)) '' disjointed u i,
          φ.signedInChartAt b (α i) (fun x ↦ l.signAt (α i) x) y ∂b.addHaar =
      ∫ x in disjointed u i, f x ∂riemannianVolume 𝓘(ℝ, E) M := by
    intro i
    have hsub_i : disjointed u i ⊆ (chartAt E (α i)).source := disjointed_subset u i
    rw [setIntegral_riemannianVolume_of_subset hsub_i (hpiece_meas i) f,
      ← integral_const_mul]
    refine setIntegral_congr_fun
      (MeasurableSet.image_extChartAt (hpiece_meas i) (α i)
        (by simpa only [extChartAt_source] using hsub_i)) ?_
    rintro y ⟨x, hx, rfl⟩
    dsimp only
    have hx_src : x ∈ (extChartAt 𝓘(ℝ, E) (α i)).source := by
      simpa only [extChartAt_source] using hsub_i hx
    have hx_chart : x ∈ (chartAt E (α i)).source := hsub_i hx
    rw [RoughForm.signedInChartAt_apply_of_mem_source _ _ _ _ hx_src,
      (extChartAt 𝓘(ℝ, E) (α i)).left_inv hx_src]
    have hsign : l.signAt (α i) x = 1 := by
      rw [Manifold.OrientationLift.signAt_of_mem l hx_chart]
      exact complexOrientationLift_sign (α i) ⟨x, hx_chart⟩
    have htriv : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (α i)).baseSet := hx_chart
    have hvol_val : φ.inChartAt (α i) (extChartAt 𝓘(ℝ, E) (α i) x) b =
        f x * riemannianVolumeForm o x
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) (α i)).basisAt b htriv) := by
      rw [RoughForm.inChartAt_apply, ← TangentBundle.symmL_trivializationAt hx_chart,
        (extChartAt 𝓘(ℝ, E) (α i)).left_inv hx_src]
      simp only [φ, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      congr 2
      funext j
      exact (Manifold.basisAt_apply b htriv j).symm
    -- Evaluate `riemannianVolumeForm o x` on the chart frame basis via `signBasis`.
    let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) (α i)
    let _ := o.fact_finrank_tangentSpace x
    have hmap_ori : e.mapOrientation (Fin (finrank ℝ E)) htriv (o.orientationAt x) =
        l.modelOrientation := by
      have hmo := l.mapOrientation_orientationAt hx_chart
      rw [Manifold.Orientation.orientationAt_mk, hmo,
        Manifold.OrientationLift.chartOrientation_eq_ite,
        complexOrientationLift_sign (α i) ⟨x, hx_chart⟩]
      simp
    have hor_iff : (e.basisAt b htriv).orientation = o.orientationAt x ↔
        b.orientation = l.modelOrientation := by
      rw [Trivialization.basisAt, Module.Basis.orientation_map, ← hmap_ori,
        Trivialization.mapOrientation_apply, ← Orientation.map_symm, Equiv.symm_apply_eq]
    have hdet : (Matrix.gram ℝ (e.basisAt b htriv)).det =
        (Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) (α i) x).det := by
      have hgram := Riemannian.Tensor.gram_basisAt_finBasis_reindex
        (I := 𝓘(ℝ, E)) (Equiv.refl (Fin (finrank ℝ E))) (α i) htriv
      simpa [e, b] using congrArg Matrix.det hgram
    have hvol_basis :
        (Orientation.signBasis l.modelOrientation b : ℝ) *
          riemannianVolumeForm o x (e.basisAt b htriv) =
        chartVolumeDensity (I := 𝓘(ℝ, E)) (α i) x := by
      rw [riemannianVolumeForm_apply, chartVolumeDensity_def, ← hdet]
      by_cases hb : b.orientation = l.modelOrientation
      · have hs : Orientation.signBasis l.modelOrientation b = 1 := by
          rw [← hb, Orientation.signBasis_orientation]
        rw [hs, Units.val_one, Int.cast_one, one_mul]
        exact (o.orientationAt x).volumeForm_apply_eq_sqrt_det_gram _ (hor_iff.2 hb)
      · have hneg : l.modelOrientation = -b.orientation := by
          rcases l.modelOrientation.eq_or_eq_neg b.orientation (by simp) with h | h
          · exact absurd h.symm hb
          · exact h
        have hs : Orientation.signBasis l.modelOrientation b = -1 := by
          rw [hneg, Orientation.signBasis_neg, Orientation.signBasis_orientation]
        rw [hs, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
        rw [(o.orientationAt x).volumeForm_apply_eq_neg_sqrt_det_gram _ (mt hor_iff.1 hb), neg_neg]
    rw [hsign, Units.val_one, Int.cast_one, one_mul, hvol_val]
    change (Orientation.signBasis l.modelOrientation b : ℝ) *
        (f x * riemannianVolumeForm o x (e.basisAt b htriv)) =
      chartVolumeDensity (I := 𝓘(ℝ, E)) (α i) x * f x
    calc (Orientation.signBasis l.modelOrientation b : ℝ) *
          (f x * riemannianVolumeForm o x (e.basisAt b htriv))
        = ((Orientation.signBasis l.modelOrientation b : ℝ) *
            riemannianVolumeForm o x (e.basisAt b htriv)) * f x := by ring
      _ = chartVolumeDensity (I := 𝓘(ℝ, E)) (α i) x * f x := by rw [hvol_basis]
  rw [Finset.mul_sum]
  simp_rw [hpiece_eq]
  have hf_int : Integrable f (riemannianVolume 𝓘(ℝ, E) M) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  rw [← integral_biUnion_finset Finset.univ (fun i _ ↦ hpiece_meas i)
    (fun i _ j _ hij ↦ disjoint_disjointed u hij) (fun i _ ↦ hf_int.integrableOn)]
  have hunion : (⋃ i ∈ (Finset.univ : Finset (Fin m)), disjointed u i) = Set.univ := by
    simpa [iUnion_disjointed] using Subset.antisymm (subset_univ _) hcover_univ
  rw [hunion, Measure.restrict_univ]

end VolumeBridge

end TauCeti
