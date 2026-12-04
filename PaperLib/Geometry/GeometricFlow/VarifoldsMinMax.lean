/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.GeometricFlowsMinMax.MinMaxWidth
public import PaperLib.Geometry.GeometricFlowsMinMax.VarifoldMonotonicity
public import PaperLib.Geometry.MeasureTheory.RectifiableCurrent.Basic
public import PaperLib.Geometry.MeasureTheory.RectifiableCurrent.Mass
public import PaperLib.MeasureTheory.Geometric.Varifold
public import PaperLib.MeasureTheory.Geometric.VarifoldExcess

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Integral
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal
import TauCeti.Geometry.MeasureTheory.Rectifiable.Density
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.MeasureTheory.Function.SpecialFunctions.Projection

/-!
# Rectifiable Varifolds, Current-to-Varifold Correspondence, and Varifold Min-Max Widths

Canonical paper-independent integration module under standard Lean axioms bridging Federer–Fleming
rectifiable and integral currents, Allard rectifiable and integral varifolds, Gaussian area
monotonicity, and sweepout min-max widths:

1. **Rectifiable varifolds and projections**: `CurvatureFlows.rectifiableVarifold`, algebraic
   properties, weight-measure and rectifiability/integrality criteria,
   `CurvatureFlows.wedgeRightCLM`, and `CurvatureFlows.simpleBivectorProjection`.
2. **Current-to-varifold correspondence**: `CurvatureFlows.currentToVarifold`, exact weight/mass
   and local-mass agreement with `Distribution.rectifiableIntegrationCurrent`, rectifiability and
   integrality preservation, and `CurvatureFlows.exists_integralVarifold_of_isIntegralCurrentOn`.
3. **Geometric witnesses, monotonicity bridge, and varifold min-max widths**:
   `CurvatureFlows.currentToVarifold_flatPlane_eq_flatPlaneVarifold`, stationary/integral flat-plane
   current witnesses, Gaussian area rigidity bridge, and `CurvatureFlows.varifoldMinMaxWidth`.

## Main declarations

* `CurvatureFlows.rectifiableVarifold`, `CurvatureFlows.varifoldWeight_rectifiableVarifold`,
  `CurvatureFlows.isVarifoldOn_rectifiableVarifold`,
  `CurvatureFlows.isRectifiableVarifoldOn_rectifiableVarifold`,
  `CurvatureFlows.isIntegralVarifoldOn_rectifiableVarifold`.
* `CurvatureFlows.wedgeRightCLM`, `CurvatureFlows.simpleBivectorProjection`,
  `CurvatureFlows.continuous_simpleBivectorProjection`,
  `CurvatureFlows.simpleBivectorProjection_ιMulti_of_orthonormal`.
* `CurvatureFlows.currentToVarifold`,
  `CurvatureFlows.varifoldWeight_currentToVarifold_eq_map_massMeasure`,
  `CurvatureFlows.varifoldWeight_currentToVarifold_eq_localMass`,
  `CurvatureFlows.isRectifiableVarifoldOn_currentToVarifold`,
  `CurvatureFlows.isIntegralVarifoldOn_currentToVarifold`,
  `CurvatureFlows.exists_integralVarifold_of_isIntegralCurrentOn`.
* `CurvatureFlows.currentToVarifold_flatPlane_eq_flatPlaneVarifold`,
  `CurvatureFlows.isIntegralVarifoldOn_currentToVarifold_flatPlane`,
  `CurvatureFlows.isStationaryVarifoldOn_currentToVarifold_flatPlane`,
  `CurvatureFlows.gaussianAreaFunctional_currentToVarifold_flatPlane_eq_one_iff`,
  `CurvatureFlows.varifoldMinMaxWidth`, `CurvatureFlows.varifoldMinMaxWidth_anti`,
  `CurvatureFlows.varifoldMinMaxWidth_mono_region`.
-/

public section

open Bundle ContinuousLinearMap Distribution Filter Function Manifold MeasureTheory Metric Set
  TauCeti TauCeti.Manifold TauCeti.WithMetric Topology
open ContMDiffRiemannianMetric (rescale_inner)
open scoped ContDiff Distributions ENNReal EuclideanSpace InnerProductSpace Manifold NNReal
  RealInnerProductSpace TauCeti

noncomputable section

namespace PaperLib.CurvatureFlows

/-! ### 1. Rectifiable Varifolds, Integral Currents, and Current-to-Varifold Correspondence -/

section RectifiableVarifoldCtor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- Canonical rectifiable `k`-varifold associated with carrier `M : Set E`, multiplicity
`θ : E → ℝ≥0`, and tangent-plane projection field `Q : E → E →L[ℝ] E`. -/
def rectifiableVarifold (k : ℕ) (M : Set E) (θ : E → ℝ≥0) (Q : E → E →L[ℝ] E) :
    Measure (E × (E →L[ℝ] E)) :=
  Measure.map (fun x ↦ (x, Q x)) ((μHE[k].restrict M).withDensity fun x ↦ (θ x : ℝ≥0∞))

/-- Definitional unfolding of `CurvatureFlows.rectifiableVarifold`. -/
theorem rectifiableVarifold_def (k : ℕ) (M : Set E) (θ : E → ℝ≥0) (Q : E → E →L[ℝ] E) :
    rectifiableVarifold k M θ Q =
      Measure.map (fun x ↦ (x, Q x)) ((μHE[k].restrict M).withDensity fun x ↦ (θ x : ℝ≥0∞)) := by
  rfl

/-- Restricting `rectifiableVarifold` to the empty set yields the zero varifold. -/
@[simp, grind =] theorem rectifiableVarifold_empty (k : ℕ) (θ : E → ℝ≥0) (Q : E → E →L[ℝ] E) :
    rectifiableVarifold k (∅ : Set E) θ Q = 0 := by
  simp [rectifiableVarifold_def]

/-- Zero multiplicity produces the zero varifold. -/
@[simp, grind =] theorem rectifiableVarifold_zero_mul (k : ℕ) (M : Set E) (Q : E → E →L[ℝ] E) :
    rectifiableVarifold k M (0 : E → ℝ≥0) Q = 0 := by
  simp [rectifiableVarifold_def]

/-- Scaling the multiplicity `θ` by `c : ℝ≥0` scales `rectifiableVarifold` by `c`. -/
theorem rectifiableVarifold_smul (k : ℕ) (M : Set E) (c : ℝ≥0) (θ : E → ℝ≥0)
    {Q : E → E →L[ℝ] E} (hQm : Measurable Q) :
    rectifiableVarifold k M (fun x ↦ c * θ x) Q = c • rectifiableVarifold k M θ Q := by
  rw [rectifiableVarifold_def, rectifiableVarifold_def]
  have hden : ((μHE[k].restrict M).withDensity fun x ↦ ((c * θ x : ℝ≥0) : ℝ≥0∞)) =
      (c : ℝ≥0∞) • ((μHE[k].restrict M).withDensity fun x ↦ (θ x : ℝ≥0∞)) := by
    ext s hs
    simp only [withDensity_apply _ hs, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ENNReal.coe_mul]
    exact lintegral_const_mul' (c : ℝ≥0∞) _ ENNReal.coe_ne_top
  have hgm : Measurable fun x : E ↦ (x, Q x) := measurable_id.prodMk hQm
  rw [hden, Measure.map_smul _ hgm.aemeasurable]
  rfl

/-- Restricting a carrier `M` to `A ∩ M` agrees with restricting the varifold measure
to `A ×ˢ univ`. -/
theorem rectifiableVarifold_restrict {k : ℕ} {M A : Set E}
    (hAm : MeasurableSet A) (θ : E → ℝ≥0) {Q : E → E →L[ℝ] E} (hQm : Measurable Q) :
    rectifiableVarifold k (A ∩ M) θ Q =
      (rectifiableVarifold k M θ Q).restrict (A ×ˢ univ) := by
  have hgm : Measurable fun x : E ↦ (x, Q x) := measurable_id.prodMk hQm
  rw [rectifiableVarifold_def, rectifiableVarifold_def,
    Measure.restrict_map hgm (hAm.prod MeasurableSet.univ)]
  have hpre : (fun x : E ↦ (x, Q x)) ⁻¹' (A ×ˢ univ) = A := by ext x; simp
  rw [hpre, restrict_withDensity hAm, Measure.restrict_restrict hAm]

variable [FiniteDimensional ℝ E]

/-- Weight measure of `rectifiableVarifold k M θ Q` when `Q` takes values in the Grassmannian
`μHE[k]`-almost everywhere on `M`. -/
theorem varifoldWeight_rectifiableVarifold {k : ℕ} {M : Set E} (hMm : MeasurableSet M)
    (θ : E → ℝ≥0) {Q : E → E →L[ℝ] E} (hQm : Measurable Q)
    (hQ_gr : ∀ᵐ x ∂μHE[k], x ∈ M → Q x ∈ projectionGrassmannian E k) :
    varifoldWeight k (rectifiableVarifold k M θ Q) =
      (μHE[k].restrict M).withDensity fun x ↦ (θ x : ℝ≥0∞) := by
  rw [rectifiableVarifold_def]
  exact varifoldWeight_map_withDensity_eq hMm hQm hQ_gr

/-- Varifold criterion for `CurvatureFlows.rectifiableVarifold`. -/
theorem isVarifoldOn_rectifiableVarifold {k : ℕ} {Ω M : Set E} {θ : E → ℝ≥0}
    {Q : E → E →L[ℝ] E} (hΩ : IsOpen Ω) (hMΩ : M ⊆ Ω) (hMm : MeasurableSet M)
    (hθloc : LocallyIntegrableOn (fun x ↦ (θ x : ℝ)) Ω μHE[k])
    (hQm : Measurable Q) (hQ_gr : ∀ᵐ x ∂μHE[k], x ∈ M → Q x ∈ projectionGrassmannian E k) :
    IsVarifoldOn k Ω (rectifiableVarifold k M θ Q) :=
  isVarifoldOn_map_withDensity_of_witness hΩ hMΩ hMm hθloc hQm hQ_gr

/-- Rectifiable varifold construction criterion for `CurvatureFlows.rectifiableVarifold`. -/
theorem isRectifiableVarifoldOn_rectifiableVarifold {k : ℕ} {Ω M : Set E} {θ : E → ℝ≥0}
    {Q : E → E →L[ℝ] E} (hΩ : IsOpen Ω) (hMΩ : M ⊆ Ω) (hMm : MeasurableSet M)
    (hMr : TauCeti.CountablyRectifiable k M)
    (hθm : Measurable θ) (hθloc : LocallyIntegrableOn (fun x ↦ (θ x : ℝ)) Ω μHE[k])
    (hθpos : ∀ x, 0 < θ x ↔ x ∈ M)
    (hQm : Measurable Q)
    (hQtan : ∀ᵐ x ∂μHE[k], x ∈ M →
      ∃ P : Submodule ℝ E, IsApproximateTangentPlaneAt k M x P ∧ Q x = P.starProjection) :
    IsRectifiableVarifoldOn k Ω (rectifiableVarifold k M θ Q) := by
  have hQ_gr : ∀ᵐ x ∂μHE[k], x ∈ M → Q x ∈ projectionGrassmannian E k := by
    filter_upwards [hQtan] with x hx hxM
    obtain ⟨P, hP, hQP⟩ := hx hxM
    rw [hQP, starProjection_mem_projectionGrassmannian_iff]
    exact hP.1
  exact ⟨isVarifoldOn_rectifiableVarifold hΩ hMΩ hMm hθloc hQm hQ_gr, M, θ, Q, hMΩ, hMm, hMr,
    hθm, hθloc, hθpos, hQm, hQtan, rectifiableVarifold_def k M θ Q⟩

/-- Integral varifold construction criterion for `CurvatureFlows.rectifiableVarifold`. -/
theorem isIntegralVarifoldOn_rectifiableVarifold {k : ℕ} {Ω M : Set E} {θ : E → ℝ≥0}
    {Q : E → E →L[ℝ] E} (hΩ : IsOpen Ω) (hMΩ : M ⊆ Ω) (hMm : MeasurableSet M)
    (hMr : TauCeti.CountablyRectifiable k M)
    (hθm : Measurable θ) (hθloc : LocallyIntegrableOn (fun x ↦ (θ x : ℝ)) Ω μHE[k])
    (hθpos : ∀ x, 0 < θ x ↔ x ∈ M)
    (hθnat : ∀ᵐ x ∂μHE[k], x ∈ M → ∃ m : ℕ, θ x = m)
    (hQm : Measurable Q)
    (hQtan : ∀ᵐ x ∂μHE[k], x ∈ M →
      ∃ P : Submodule ℝ E, IsApproximateTangentPlaneAt k M x P ∧ Q x = P.starProjection) :
    IsIntegralVarifoldOn k Ω (rectifiableVarifold k M θ Q) := by
  have hQ_gr : ∀ᵐ x ∂μHE[k], x ∈ M → Q x ∈ projectionGrassmannian E k := by
    filter_upwards [hQtan] with x hx hxM
    obtain ⟨P, hP, hQP⟩ := hx hxM
    rw [hQP, starProjection_mem_projectionGrassmannian_iff]
    exact hP.1
  exact ⟨isVarifoldOn_rectifiableVarifold hΩ hMΩ hMm hθloc hQm hQ_gr, M, θ, Q, hMΩ, hMm, hMr,
    hθm, hθloc, hθpos, hθnat, hQm, hQtan, rectifiableVarifold_def k M θ Q⟩

end RectifiableVarifoldCtor

section CurrentToVarifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def wedgeRightLinear {k : ℕ} (ξ : ⋀[ℝ]^k E) : E →ₗ[ℝ] ⋀[ℝ]^(k + 1) E where
  toFun u := TauCeti.ExteriorAlgebra.wedgeLeft u k ξ
  map_add' u v := by
    apply Subtype.ext
    simp [TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply, add_mul]
  map_smul' c u := by
    apply Subtype.ext
    simp only [TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply, map_smul, RingHom.id_apply,
      SetLike.val_smul, Algebra.smul_mul_assoc]

/-- Left exterior multiplication `u ↦ u ∧ ξ` as a continuous linear map `E →L[ℝ] ⋀[ℝ]^(k + 1) E`. -/
def wedgeRightCLM {k : ℕ} (ξ : ⋀[ℝ]^k E) : E →L[ℝ] ⋀[ℝ]^(k + 1) E :=
  (wedgeRightLinear ξ).toContinuousLinearMap

/-- Application formula for `CurvatureFlows.wedgeRightCLM`. -/
@[simp, grind =] theorem wedgeRightCLM_apply {k : ℕ} (ξ : ⋀[ℝ]^k E) (u : E) :
    wedgeRightCLM ξ u = TauCeti.ExteriorAlgebra.wedgeLeft u k ξ := by
  rfl

private lemma continuous_wedgeRightCLM {k : ℕ} :
    Continuous (wedgeRightCLM (E := E) (k := k)) := by
  let L : ⋀[ℝ]^k E →ₗ[ℝ] (E →L[ℝ] ⋀[ℝ]^(k + 1) E) :=
    { toFun := wedgeRightCLM
      map_add' := fun ξ₁ ξ₂ ↦ by
        ext u
        simp [wedgeRightCLM, wedgeRightLinear, TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply]
      map_smul' := fun c ξ ↦ by
        ext u
        simp [wedgeRightCLM, wedgeRightLinear, TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply] }
  exact L.continuous_of_finiteDimensional

/-- Orthogonal projection associated to a simple unit `k`-vector `ξ ∈ ⋀[ℝ]^k E`, given canonically
and continuously by `id - (u ↦ u ∧ ξ)† ∘ (u ↦ u ∧ ξ)`. On any orthonormal `k`-blade
`v₁ ∧ ⋯ ∧ vₖ`, this equals the orthogonal projection onto `span ℝ (range v)`. -/
def simpleBivectorProjection {k : ℕ} (ξ : ⋀[ℝ]^k E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (wedgeRightCLM ξ).adjoint.comp (wedgeRightCLM ξ)

/-- Definitional unfolding of `CurvatureFlows.simpleBivectorProjection`. -/
theorem simpleBivectorProjection_def {k : ℕ} (ξ : ⋀[ℝ]^k E) :
    simpleBivectorProjection ξ =
      ContinuousLinearMap.id ℝ E - (wedgeRightCLM ξ).adjoint.comp (wedgeRightCLM ξ) := by
  rfl

/-- Application formula for `CurvatureFlows.simpleBivectorProjection`. -/
@[simp, grind =] theorem simpleBivectorProjection_apply {k : ℕ} (ξ : ⋀[ℝ]^k E) (u : E) :
    simpleBivectorProjection ξ u =
      u - (wedgeRightCLM ξ).adjoint (TauCeti.ExteriorAlgebra.wedgeLeft u k ξ) := by
  rfl

/-- Continuity of `CurvatureFlows.simpleBivectorProjection` on `⋀[ℝ]^k E`. -/
theorem continuous_simpleBivectorProjection {k : ℕ} :
    Continuous (simpleBivectorProjection (E := E) (k := k)) := by
  have hadj : Continuous (fun ξ : ⋀[ℝ]^k E ↦ (wedgeRightCLM ξ).adjoint) :=
    ContinuousLinearMap.adjoint.continuous.comp continuous_wedgeRightCLM
  have hcomp : Continuous (fun ξ : ⋀[ℝ]^k E ↦ (wedgeRightCLM ξ).adjoint.comp (wedgeRightCLM ξ)) :=
    (ContinuousLinearMap.compL ℝ E (⋀[ℝ]^(k + 1) E) E).continuous₂.comp₂ hadj
      continuous_wedgeRightCLM
  exact continuous_const.sub hcomp

/-- On a simple unit `k`-vector `ξ = v₁ ∧ ⋯ ∧ vₖ` for an orthonormal `k`-frame `v`,
`simpleBivectorProjection ξ` equals `(Submodule.span ℝ (Set.range v)).starProjection`. -/
theorem simpleBivectorProjection_ιMulti_of_orthonormal {k : ℕ} {v : Fin k → E}
    (hv : Orthonormal ℝ v) :
    simpleBivectorProjection (exteriorPower.ιMulti ℝ k v) =
      (Submodule.span ℝ (Set.range v)).starProjection := by
  let P : Submodule ℝ E := Submodule.span ℝ (Set.range v)
  let ξ : ⋀[ℝ]^k E := exteriorPower.ιMulti ℝ k v
  have hW_mem (w : E) (hw : w ∈ P) : wedgeRightCLM ξ w = 0 := by
    apply Subtype.ext
    change (TauCeti.ExteriorAlgebra.wedgeLeft w k ξ : ExteriorAlgebra ℝ E) = 0
    rw [TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply]
    exact (TauCeti.exteriorPower.mem_span_range_iff_ι_mul_ιMulti_eq_zero hv.linearIndependent w).mp
      hw
  have hGram (u w : E) (hu : u ∈ Pᗮ) (hw : w ∈ Pᗮ) :
      inner ℝ (wedgeRightCLM ξ u) (wedgeRightCLM ξ w) = inner ℝ u w := by
    have hL (x : E) : wedgeRightCLM ξ x = exteriorPower.ιMulti ℝ (k + 1) (Fin.cons x v) := by
      change TauCeti.ExteriorAlgebra.wedgeLeft x k (exteriorPower.ιMulti ℝ k v) = _
      exact TauCeti.ExteriorAlgebra.wedgeLeft_ιMulti x k v
    rw [hL u, hL w, exteriorPower.inner_ιMulti_ιMulti]
    let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      Matrix.of fun i j ↦
        inner ℝ (Fin.cons (α := fun _ ↦ E) u v j) (Fin.cons (α := fun _ ↦ E) w v i)
    change M.det = inner ℝ u w
    rw [Matrix.det_succ_row_zero]
    have hsum :
        ∑ j : Fin (k + 1), (-1 : ℝ) ^ (j : ℕ) * M 0 j * (M.submatrix Fin.succ j.succAbove).det =
        (-1 : ℝ) ^ (0 : ℕ) * M 0 0 * (M.submatrix Fin.succ (0 : Fin (k + 1)).succAbove).det := by
      refine Finset.sum_eq_single 0 (fun j _ hj ↦ ?_) (fun h0 ↦ (h0 (Finset.mem_univ 0)).elim)
      obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj
      have hm0 : M 0 j'.succ = 0 := by
        simpa [M] using
          (Submodule.mem_orthogonal P w).mp hw (v j') (Submodule.subset_span (mem_range_self j'))
      simp [hm0]
    have hsub : M.submatrix Fin.succ (0 : Fin (k + 1)).succAbove = 1 := by
      ext i j
      simp [M, Matrix.one_apply, real_inner_comm, orthonormal_iff_ite.mp hv i j]
    rw [hsum, hsub, Matrix.det_one, pow_zero, one_mul, mul_one]
    rfl
  ext u
  have hdecomp : u = P.starProjection u + Pᗮ.starProjection u :=
    (Submodule.starProjection_add_starProjection_orthogonal u).symm
  let u₁ := P.starProjection u
  let u₂ := Pᗮ.starProjection u
  have hu₁ : u₁ ∈ P := Submodule.starProjection_apply_mem P u
  have hu₂ : u₂ ∈ Pᗮ := Submodule.starProjection_apply_mem Pᗮ u
  have h1 : simpleBivectorProjection ξ u₁ = P.starProjection u₁ := by
    rw [simpleBivectorProjection_apply]
    change u₁ - (wedgeRightCLM ξ).adjoint (wedgeRightCLM ξ u₁) = P.starProjection u₁
    rw [hW_mem u₁ hu₁, map_zero, sub_zero, Submodule.starProjection_eq_self_iff.mpr hu₁]
  have h2 : simpleBivectorProjection ξ u₂ = P.starProjection u₂ := by
    have hadj : (wedgeRightCLM ξ).adjoint (wedgeRightCLM ξ u₂) = u₂ := by
      refine ext_inner_right ℝ fun w ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left]
      have hwdecomp : w = P.starProjection w + Pᗮ.starProjection w :=
        (Submodule.starProjection_add_starProjection_orthogonal w).symm
      have hw1 : P.starProjection w ∈ P := Submodule.starProjection_apply_mem P w
      have hw2 : Pᗮ.starProjection w ∈ Pᗮ := Submodule.starProjection_apply_mem Pᗮ w
      have hwmap : wedgeRightCLM ξ w = wedgeRightCLM ξ (Pᗮ.starProjection w) := by
        conv_lhs => rw [hwdecomp]
        rw [map_add, hW_mem _ hw1, zero_add]
      rw [hwmap, hGram u₂ _ hu₂ hw2]
      conv_rhs => rw [hwdecomp]
      rw [inner_add_right, real_inner_comm (P.starProjection w) u₂,
        (Submodule.mem_orthogonal P u₂).mp hu₂ _ hw1, zero_add]
    rw [simpleBivectorProjection_apply]
    change u₂ - (wedgeRightCLM ξ).adjoint (wedgeRightCLM ξ u₂) = P.starProjection u₂
    rw [hadj, sub_self]
    exact ((Submodule.starProjection_apply_eq_zero_iff P).mpr hu₂).symm
  conv_lhs => rw [hdecomp, map_add, h1, h2, ← map_add, ← hdecomp]

variable [MeasurableSpace E] [BorelSpace E]

/-- Associated varifold `currentToVarifold k M ξ θ` of an oriented `k`-rectifiable carrier
`(M, ξ, θ)`. -/
def currentToVarifold (k : ℕ) (M : Set E) (ξ : E → ⋀[ℝ]^k E)
    (θ : E → ℝ) : Measure (E × (E →L[ℝ] E)) :=
  rectifiableVarifold k M (fun x ↦ ‖θ x‖₊) (fun x ↦ simpleBivectorProjection (ξ x))

/-- Definitional unfolding of `CurvatureFlows.currentToVarifold`. -/
theorem currentToVarifold_def (k : ℕ) (M : Set E) (ξ : E → ⋀[ℝ]^k E)
    (θ : E → ℝ) :
    currentToVarifold k M ξ θ =
      rectifiableVarifold k M (fun x ↦ ‖θ x‖₊) (fun x ↦ simpleBivectorProjection (ξ x)) := by
  rfl

/-- Weight measure of `currentToVarifold k M ξ θ` equals the pushed-forward total variation / mass
measure of `Distribution.rectifiableIntegrationCurrent Ω M ξ θ`. -/
theorem varifoldWeight_currentToVarifold_eq_map_massMeasure {k : ℕ}
    (Ω : TopologicalSpace.Opens E) {M : Set E} {ξ : E → ⋀[ℝ]^k E} {θ : E → ℝ}
    (hMm : MeasurableSet M) (hMΩ : M ⊆ (Ω : Set E)) (hξm : Measurable ξ)
    (hξo : MeasureTheory.IsSimpleUnitOrientationOn k (Ω : Set E) M ξ)
    (hθ : LocallyIntegrableOn θ (Ω : Set E) (μHE[k].restrict M)) :
    varifoldWeight k (currentToVarifold k M ξ θ) =
      Measure.map (Subtype.val : Ω → E)
        (Distribution.massMeasure (Distribution.rectifiableIntegrationCurrent Ω M ξ θ)) := by
  have hξ_orth : ∀ᵐ x ∂μHE[k], x ∈ (Ω : Set E) ∩ M →
      ∃ v : Fin k → E, Orthonormal ℝ v ∧ ξ x = exteriorPower.ιMulti ℝ k v :=
    hξo.2.mono fun _ hx hxΩM ↦ let ⟨_, v, _, hv, _, hξx⟩ := hx hxΩM; ⟨v, hv, hξx⟩
  have hQm : Measurable fun x ↦ simpleBivectorProjection (ξ x) :=
    continuous_simpleBivectorProjection.measurable.comp hξm
  have hQ_gr : ∀ᵐ x ∂μHE[k], x ∈ M →
      simpleBivectorProjection (ξ x) ∈ projectionGrassmannian E k := by
    filter_upwards [hξo.2] with x hx hxM
    obtain ⟨P, v, hP, hv, hvP, hξx⟩ := hx ⟨hMΩ hxM, hxM⟩
    have hsp : Submodule.span ℝ (Set.range v) = P := by
      refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
      · rintro _ ⟨i, rfl⟩; exact hvP i
      · rw [finrank_span_eq_card hv.linearIndependent, Fintype.card_fin, hP.1]
    rw [hξx, simpleBivectorProjection_ιMulti_of_orthonormal hv, hsp,
      starProjection_mem_projectionGrassmannian_iff]
    exact hP.1
  rw [currentToVarifold_def, varifoldWeight_rectifiableVarifold hMm (fun x ↦ ‖θ x‖₊) hQm hQ_gr,
    Distribution.map_massMeasure_rectifiableIntegrationCurrent Ω hMm hξm hξ_orth hθ,
    inter_eq_right.mpr hMΩ]
  congr 1

/-- Exact compact-subset mass agreement between `currentToVarifold k M ξ θ` and
`Distribution.rectifiableIntegrationCurrent Ω M ξ θ`. -/
theorem varifoldWeight_currentToVarifold_eq_massMeasure_preimage {k : ℕ}
    (Ω : TopologicalSpace.Opens E) {M : Set E} {ξ : E → ⋀[ℝ]^k E} {θ : E → ℝ}
    (hMm : MeasurableSet M) (hMΩ : M ⊆ (Ω : Set E)) (hξm : Measurable ξ)
    (hξo : MeasureTheory.IsSimpleUnitOrientationOn k (Ω : Set E) M ξ)
    (hθ : LocallyIntegrableOn θ (Ω : Set E) (μHE[k].restrict M))
    {A : Set E} (hAm : MeasurableSet A) :
    varifoldWeight k (currentToVarifold k M ξ θ) A =
      Distribution.massMeasure (Distribution.rectifiableIntegrationCurrent Ω M ξ θ)
        ((Subtype.val : Ω → E) ⁻¹' A) := by
  rw [varifoldWeight_currentToVarifold_eq_map_massMeasure Ω hMm hMΩ hξm hξo hθ,
    Measure.map_apply continuous_subtype_val.measurable hAm]

/-- Exact open-set local mass agreement between `currentToVarifold` and
`Distribution.localMass`. -/
theorem varifoldWeight_currentToVarifold_eq_localMass {k : ℕ} (Ω : TopologicalSpace.Opens E)
    {M : Set E} {ξ : E → ⋀[ℝ]^k E} {θ : E → ℝ} (hMm : MeasurableSet M)
    (hMΩ : M ⊆ (Ω : Set E)) (hξm : Measurable ξ)
    (hξo : MeasureTheory.IsSimpleUnitOrientationOn k (Ω : Set E) M ξ)
    (hθ : LocallyIntegrableOn θ (Ω : Set E) (μHE[k].restrict M))
    {U : Set E} (hU : IsOpen U) :
    varifoldWeight k (currentToVarifold k M ξ θ) U =
      Distribution.localMass (Distribution.rectifiableIntegrationCurrent Ω M ξ θ) U := by
  have hξ_orth : ∀ᵐ x ∂μHE[k], x ∈ (Ω : Set E) ∩ M →
      ∃ v : Fin k → E, Orthonormal ℝ v ∧ ξ x = exteriorPower.ιMulti ℝ k v :=
    hξo.2.mono fun _ hx hxΩM ↦ let ⟨_, v, _, hv, _, hξx⟩ := hx hxΩM; ⟨v, hv, hξx⟩
  have hQm : Measurable fun x ↦ simpleBivectorProjection (ξ x) :=
    continuous_simpleBivectorProjection.measurable.comp hξm
  have hQ_gr : ∀ᵐ x ∂μHE[k], x ∈ M →
      simpleBivectorProjection (ξ x) ∈ projectionGrassmannian E k := by
    filter_upwards [hξo.2] with x hx hxM
    obtain ⟨P, v, hP, hv, hvP, hξx⟩ := hx ⟨hMΩ hxM, hxM⟩
    have hsp : Submodule.span ℝ (Set.range v) = P := by
      refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
      · rintro _ ⟨i, rfl⟩; exact hvP i
      · rw [finrank_span_eq_card hv.linearIndependent, Fintype.card_fin, hP.1]
    rw [hξx, simpleBivectorProjection_ιMulti_of_orthonormal hv, hsp,
      starProjection_mem_projectionGrassmannian_iff]
    exact hP.1
  rw [currentToVarifold_def, varifoldWeight_rectifiableVarifold hMm (fun x ↦ ‖θ x‖₊) hQm hQ_gr,
    withDensity_apply _ hU.measurableSet, Measure.restrict_restrict hU.measurableSet,
    Distribution.localMass_rectifiableIntegrationCurrent Ω hMm hξm hξ_orth hθ hU]
  have hset : (Ω : Set E) ∩ U ∩ M = U ∩ M := by
    ext x; exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨hMΩ h.2, h.1⟩, h.2⟩⟩
  rw [hset]
  exact lintegral_congr fun x ↦ (eNorm_eq_nnNorm (θ x)).symm

private lemma locallyIntegrableOn_active_nnreal {k : ℕ} {Ω : TopologicalSpace.Opens E}
    {M : Set E} {θ : E → ℝ} {θ' : E → ℝ≥0}
    (hθ'_def : ∀ x, (θ' x : ℝ) = M.indicator (fun y ↦ ‖θ y‖) x)
    (hMm : MeasurableSet M) (hθm : Measurable θ)
    (hθ : LocallyIntegrableOn θ (Ω : Set E) (μHE[k].restrict M)) :
    LocallyIntegrableOn (fun x ↦ (θ' x : ℝ)) (Ω : Set E) μHE[k] := by
  rw [locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]
  intro K hKΩ hK
  have hlocK := hθ.integrableOn_compact_subset hKΩ hK
  have hfun : (fun x : E ↦ (θ' x : ℝ)) = M.indicator (fun y ↦ ‖θ y‖) :=
    funext hθ'_def
  rw [hfun]
  have hmeas_int : Measurable (M.indicator (fun y : E ↦ ‖θ y‖)) :=
    hθm.norm.indicator hMm
  refine ⟨hmeas_int.aestronglyMeasurable, ?_⟩
  have hbound : ∫⁻ x in K, ‖M.indicator (fun y ↦ ‖θ y‖) x‖ₑ ∂μHE[k] ≤
      ∫⁻ x in K, ‖θ x‖ₑ ∂(μHE[k].restrict M) := by
    rw [Measure.restrict_restrict hK.measurableSet, inter_comm K M,
      ← Measure.restrict_restrict hMm, ← lintegral_indicator hMm]
    refine lintegral_mono fun x ↦ ?_
    by_cases hxM : x ∈ M <;> simp [hxM]
  exact hbound.trans_lt hlocK.2

private lemma ae_approximateTangentPlane_subset_active {k : ℕ} (Ω : TopologicalSpace.Opens E)
    {M : Set E} {ξ : E → ⋀[ℝ]^k E} {θ : E → ℝ} (hMm : MeasurableSet M)
    (hMΩ : M ⊆ (Ω : Set E)) (hMr : TauCeti.CountablyRectifiable k M)
    (hξo : MeasureTheory.IsSimpleUnitOrientationOn k (Ω : Set E) M ξ)
    (hθm : Measurable θ) (hθ : LocallyIntegrableOn θ (Ω : Set E) (μHE[k].restrict M)) :
    ∀ᵐ x ∂μHE[k], x ∈ M ∩ {x | θ x ≠ 0} →
      ∃ P : Submodule ℝ E,
        IsApproximateTangentPlaneAt k (M ∩ {x | θ x ≠ 0}) x P ∧
          simpleBivectorProjection (ξ x) = P.starProjection := by
  let M' : Set E := M ∩ {x | θ x ≠ 0}
  obtain ⟨C, hCc, hCsub, hCU, hCm⟩ := Ω.isOpen.exists_iUnion_isClosed
  let B : ℕ × ℕ → Set E := fun ⟨n, m⟩ ↦
    M ∩ (C n ∩ closedBall (0 : E) n) ∩ {x | ((m : ℝ) + 1)⁻¹ ≤ ‖θ x‖}
  have hB_cov : M' ⊆ ⋃ p : ℕ × ℕ, B p := by
    intro x ⟨hxM, hx0⟩
    have hxΩ : x ∈ ⋃ n, C n := hCU ▸ hMΩ hxM
    rw [mem_iUnion] at hxΩ
    obtain ⟨n₀, hn₀⟩ := hxΩ
    obtain ⟨n₁, hn₁⟩ := exists_nat_ge ‖x‖
    let n := max n₀ n₁
    have hxn : x ∈ C n ∩ closedBall (0 : E) n :=
      ⟨hCm (le_max_left n₀ n₁) hn₀, mem_closedBall_zero_iff.mpr
        (hn₁.trans (by exact_mod_cast le_max_right n₀ n₁))⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hx0)
    refine mem_iUnion.mpr ⟨(n, m), ⟨hxM, hxn⟩, ?_⟩
    simpa [one_div] using hm.le
  have hB_dens (p : ℕ × ℕ) : ∀ᵐ x ∂μHE[k], x ∈ B p →
      Tendsto (fun r ↦ μHE[k] (B p ∩ closedBall x r) /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) (𝓝[>] 0) (𝓝 1) := by
    have hBp_meas : MeasurableSet (B p) :=
      (hMm.inter ((hCc p.1).measurableSet.inter measurableSet_closedBall)).inter
        (measurableSet_le measurable_const hθm.norm)
    have hBp_rect : TauCeti.CountablyRectifiable k (B p) :=
      hMr.mono (inter_subset_left.trans inter_subset_left)
    have hK_comp : IsCompact (C p.1 ∩ closedBall (0 : E) p.1) :=
      (isCompact_closedBall (0 : E) p.1).inter_left (hCc p.1)
    have hK_sub : C p.1 ∩ closedBall (0 : E) p.1 ⊆ (Ω : Set E) :=
      inter_subset_left.trans (hCsub p.1)
    have hloc := hθ.integrableOn_compact_subset hK_sub hK_comp
    have hfin_Bp : μHE[k] (B p) < ⊤ := by
      have hc : (0 : ℝ≥0∞) < ENNReal.ofReal (((p.2 : ℝ) + 1)⁻¹) :=
        ENNReal.ofReal_pos.mpr (by positivity)
      have hle : ENNReal.ofReal (((p.2 : ℝ) + 1)⁻¹) * μHE[k] (B p) ≤
          ∫⁻ x in C p.1 ∩ closedBall (0 : E) p.1, ‖θ x‖ₑ ∂(μHE[k].restrict M) := by
        rw [← setLIntegral_const (B p), Measure.restrict_restrict hK_comp.measurableSet,
          inter_comm _ M]
        have hsubK : B p ⊆ M ∩ (C p.1 ∩ closedBall (0 : E) p.1) := inter_subset_left
        refine le_trans ?_ (lintegral_mono_set hsubK)
        refine setLIntegral_mono' hBp_meas fun x hxB ↦ ?_
        exact (ENNReal.ofReal_le_ofReal hxB.2).trans (by rw [ofReal_norm])
      have hmul_lt := hle.trans_lt hloc.2
      rcases ENNReal.mul_lt_top_iff.mp hmul_lt with ⟨_, h⟩ | h | h
      · exact h
      · exact absurd h hc.ne'
      · simp [h]
    have _ : IsFiniteMeasure (μHE[k].restrict (B p)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hfin_Bp⟩
    exact hBp_rect.ae_tendsto_euclideanHausdorffMeasure_inter_closedBall_div
      hBp_meas.nullMeasurableSet
  filter_upwards [hξo.2, ae_all_iff.mpr hB_dens] with x hx_xi hx_dens hxM'
  obtain ⟨P, v, hP, hv, hvP, hξx⟩ := hx_xi ⟨hMΩ hxM'.1, hxM'.1⟩
  have hsp : Submodule.span ℝ (Set.range v) = P := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨i, rfl⟩; exact hvP i
    · rw [finrank_span_eq_card hv.linearIndependent, Fintype.card_fin, hP.1]
  have hproj : simpleBivectorProjection (ξ x) = P.starProjection := by
    rw [hξx, simpleBivectorProjection_ιMulti_of_orthonormal hv, hsp]
  obtain ⟨p, hxp⟩ := mem_iUnion.mp (hB_cov hxM')
  have hlim1 := hx_dens p hxp
  have hlimsup_pos : 0 < limsup (fun r ↦ μHE[k] (M' ∩ closedBall x r) /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) (𝓝[>] 0) := by
    have hle_ev : (fun r ↦ μHE[k] (B p ∩ closedBall x r) /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) ≤
        (fun r ↦ μHE[k] (M' ∩ closedBall x r) /
          volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) := fun r ↦ by
      dsimp only
      gcongr
      intro z ⟨⟨hzM, _, hzn⟩, hzm⟩
      refine ⟨hzM, norm_ne_zero_iff.mp (lt_of_lt_of_le ?_ hzm).ne'⟩
      positivity
    have h1 : (1 : ℝ≥0∞) ≤ limsup (fun r ↦ μHE[k] (B p ∩ closedBall x r) /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) (𝓝[>] 0) :=
      hlim1.limsup_eq.ge
    refine lt_of_lt_of_le zero_lt_one (h1.trans ?_)
    exact limsup_le_limsup (Eventually.of_forall hle_ev)
  have hcone : ∀ ε > (0 : ℝ), Tendsto (fun r ↦
      μHE[k] {z ∈ M' ∩ closedBall x r | ε * dist z x < infDist (z - x) (P : Set E)} /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) (𝓝[>] 0) (𝓝 0) := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hP.2.2 ε hε)
      (fun _ ↦ zero_le) (fun r ↦ ?_)
    gcongr
    exact inter_subset_left
  exact ⟨P, ⟨hP.1, hlimsup_pos, hcone⟩, hproj⟩

/-- Every rectifiable `k`-current `T = rectifiableIntegrationCurrent Ω M ξ θ` induces a
rectifiable `k`-varifold `currentToVarifold k M ξ θ` on `(Ω : Set E)`. -/
theorem isRectifiableVarifoldOn_currentToVarifold {k : ℕ} (Ω : TopologicalSpace.Opens E)
    {M : Set E} {ξ : E → ⋀[ℝ]^k E} {θ : E → ℝ} (hMm : MeasurableSet M)
    (hMΩ : M ⊆ (Ω : Set E)) (hMr : TauCeti.CountablyRectifiable k M) (hξm : Measurable ξ)
    (hξo : MeasureTheory.IsSimpleUnitOrientationOn k (Ω : Set E) M ξ) (hθm : Measurable θ)
    (hθ : LocallyIntegrableOn θ (Ω : Set E) (μHE[k].restrict M)) :
    IsRectifiableVarifoldOn k (Ω : Set E) (currentToVarifold k M ξ θ) := by
  classical
  let M' : Set E := M ∩ {x | θ x ≠ 0}
  let θ' : E → ℝ≥0 := fun x ↦ if θ x ≠ 0 ∧ x ∈ M then ‖θ x‖₊ else 0
  let Q : E → E →L[ℝ] E := fun x ↦ simpleBivectorProjection (ξ x)
  have hne : MeasurableSet {x : E | θ x ≠ 0} := (hθm (measurableSet_singleton (0 : ℝ))).compl
  have hM'm : MeasurableSet M' := hMm.inter hne
  have hM'Ω : M' ⊆ (Ω : Set E) := inter_subset_left.trans hMΩ
  have hM'r : TauCeti.CountablyRectifiable k M' := hMr.mono inter_subset_left
  have hθ'm : Measurable θ' := hθm.nnNorm.ite (hne.inter hMm) measurable_const
  have hθ'loc : LocallyIntegrableOn (fun x ↦ (θ' x : ℝ)) (Ω : Set E) μHE[k] :=
    locallyIntegrableOn_active_nnreal (fun x ↦ by
      by_cases hxM : x ∈ M <;> by_cases hx0 : θ x = 0 <;> simp [θ', hxM, hx0]) hMm hθm hθ
  have hθ'pos (x : E) : 0 < θ' x ↔ x ∈ M' := by
    by_cases hxM : x ∈ M <;> by_cases hx0 : θ x = 0 <;> simp [θ', M', hxM, hx0]
  have hQm : Measurable Q := continuous_simpleBivectorProjection.measurable.comp hξm
  have hQtan := ae_approximateTangentPlane_subset_active Ω hMm hMΩ hMr hξo hθm hθ
  have hV_eq : currentToVarifold k M ξ θ = rectifiableVarifold k M' θ' Q := by
    rw [currentToVarifold_def, rectifiableVarifold_def, rectifiableVarifold_def]
    congr 1
    ext s hs
    rw [withDensity_apply _ hs, withDensity_apply _ hs,
      Measure.restrict_restrict hs, inter_comm s M, ← Measure.restrict_restrict hMm,
      Measure.restrict_restrict hs, inter_comm s M', ← Measure.restrict_restrict hM'm,
      ← lintegral_indicator hMm, ← lintegral_indicator hM'm]
    refine lintegral_congr fun x ↦ ?_
    by_cases hxM : x ∈ M <;> by_cases hx0 : θ x = 0 <;> simp [M', θ', hxM, hx0]
  rw [hV_eq]
  exact isRectifiableVarifoldOn_rectifiableVarifold Ω.isOpen hM'Ω hM'm hM'r hθ'm hθ'loc hθ'pos
    hQm hQtan

/-- Integer-multiplicity rectifiable integration currents induce integral `k`-varifolds. -/
theorem isIntegralVarifoldOn_currentToVarifold {k : ℕ} (Ω : TopologicalSpace.Opens E)
    {M : Set E} {ξ : E → ⋀[ℝ]^k E} {θ : E → ℝ} (hMm : MeasurableSet M)
    (hMΩ : M ⊆ (Ω : Set E)) (hMr : TauCeti.CountablyRectifiable k M) (hξm : Measurable ξ)
    (hξo : MeasureTheory.IsSimpleUnitOrientationOn k (Ω : Set E) M ξ) (hθm : Measurable θ)
    (hθ : LocallyIntegrableOn θ (Ω : Set E) (μHE[k].restrict M))
    (hθint : ∀ᵐ x ∂μHE[k], x ∈ M → ∃ z : ℤ, θ x = z) :
    IsIntegralVarifoldOn k (Ω : Set E) (currentToVarifold k M ξ θ) := by
  classical
  let M' : Set E := M ∩ {x | θ x ≠ 0}
  let θ' : E → ℝ≥0 := fun x ↦ if θ x ≠ 0 ∧ x ∈ M then ‖θ x‖₊ else 0
  let Q : E → E →L[ℝ] E := fun x ↦ simpleBivectorProjection (ξ x)
  have hne : MeasurableSet {x : E | θ x ≠ 0} := (hθm (measurableSet_singleton (0 : ℝ))).compl
  have hM'm : MeasurableSet M' := hMm.inter hne
  have hM'Ω : M' ⊆ (Ω : Set E) := inter_subset_left.trans hMΩ
  have hM'r : TauCeti.CountablyRectifiable k M' := hMr.mono inter_subset_left
  have hθ'm : Measurable θ' := hθm.nnNorm.ite (hne.inter hMm) measurable_const
  have hθ'loc : LocallyIntegrableOn (fun x ↦ (θ' x : ℝ)) (Ω : Set E) μHE[k] :=
    locallyIntegrableOn_active_nnreal (fun x ↦ by
      by_cases hxM : x ∈ M <;> by_cases hx0 : θ x = 0 <;> simp [θ', hxM, hx0]) hMm hθm hθ
  have hθ'pos (x : E) : 0 < θ' x ↔ x ∈ M' := by
    by_cases hxM : x ∈ M <;> by_cases hx0 : θ x = 0 <;> simp [θ', M', hxM, hx0]
  have hθ'nat : ∀ᵐ x ∂μHE[k], x ∈ M' → ∃ m : ℕ, θ' x = m := by
    filter_upwards [hθint] with x hx ⟨hxM, hx0⟩
    obtain ⟨z, hz⟩ := hx hxM
    refine ⟨z.natAbs, ?_⟩
    have hθx : θ' x = ‖(z : ℝ)‖₊ := by
      change (if θ x ≠ 0 ∧ x ∈ M then ‖θ x‖₊ else 0) = ‖(z : ℝ)‖₊
      split_ifs with h
      · rw [hz]
      · exact (h ⟨hx0, hxM⟩).elim
    rw [hθx]
    ext
    change ‖(z : ℝ)‖ = (z.natAbs : ℝ)
    rw [Real.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hQm : Measurable Q := continuous_simpleBivectorProjection.measurable.comp hξm
  have hQtan := ae_approximateTangentPlane_subset_active Ω hMm hMΩ hMr hξo hθm hθ
  have hV_eq : currentToVarifold k M ξ θ = rectifiableVarifold k M' θ' Q := by
    rw [currentToVarifold_def, rectifiableVarifold_def, rectifiableVarifold_def]
    congr 1
    ext s hs
    rw [withDensity_apply _ hs, withDensity_apply _ hs,
      Measure.restrict_restrict hs, inter_comm s M, ← Measure.restrict_restrict hMm,
      Measure.restrict_restrict hs, inter_comm s M', ← Measure.restrict_restrict hM'm,
      ← lintegral_indicator hMm, ← lintegral_indicator hM'm]
    refine lintegral_congr fun x ↦ ?_
    by_cases hxM : x ∈ M <;> by_cases hx0 : θ x = 0 <;> simp [M', θ', hxM, hx0]
  rw [hV_eq]
  exact isIntegralVarifoldOn_rectifiableVarifold Ω.isOpen hM'Ω hM'm hM'r hθ'm hθ'loc hθ'pos
    hθ'nat hQm hQtan

/-- Every integral `k`-current `T` on `Ω` is locally normal and admits an integral `k`-varifold
`V` on `(Ω : Set E)` whose weight measure equals the pushforward of `Distribution.massMeasure T`. -/
theorem exists_integralVarifold_of_isIntegralCurrentOn {k : ℕ} {Ω : TopologicalSpace.Opens E}
    {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ} (hT : IsIntegralCurrentOn Ω T) :
    IsLocallyNormal T ∧ ∃ V : Measure (E × (E →L[ℝ] E)),
      IsIntegralVarifoldOn k (Ω : Set E) V ∧
        varifoldWeight k V = Measure.map (Subtype.val : Ω → E) (Distribution.massMeasure T) := by
  obtain ⟨M, ξ, θ, hMm, hMΩ, hMr, hξm, hξo, hθm, hloc, hθint, rfl⟩ :=
    hT.isIntegerRectifiableCurrentOn
  have hθloc := Distribution.locallyIntegrableOn_of_locallyIntegrableOn_smul hMm hξo hθm hloc
  refine ⟨hT.isLocallyNormal, currentToVarifold k M ξ θ,
    isIntegralVarifoldOn_currentToVarifold Ω hMm hMΩ hMr hξm hξo hθm hθloc hθint,
    varifoldWeight_currentToVarifold_eq_map_massMeasure Ω hMm hMΩ hξm hξo hθloc⟩

/-! ### 2. Geometric Witnesses, Monotonicity Bridge, and Varifold Min-Max Widths -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- On an orthonormal `k`-frame `v`, `simpleBivectorProjection (ιMulti ℝ k v)` fixes every
frame vector `v i`. -/
theorem simpleBivectorProjection_ιMulti_self {k : ℕ} {v : Fin k → E} (hv : Orthonormal ℝ v)
    (i : Fin k) :
    simpleBivectorProjection (exteriorPower.ιMulti ℝ k v) (v i) = v i := by
  rw [simpleBivectorProjection_ιMulti_of_orthonormal hv]
  exact Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span (mem_range_self i))

omit [MeasurableSpace E] [BorelSpace E] in
/-- Negative/orthogonality witness: `simpleBivectorProjection (ιMulti ℝ k v)` annihilates every
vector orthogonal to `span ℝ (range v)`. -/
theorem simpleBivectorProjection_ιMulti_orthogonal {k : ℕ} {v : Fin k → E} (hv : Orthonormal ℝ v)
    {u : E} (hu : u ∈ (Submodule.span ℝ (Set.range v))ᗮ) :
    simpleBivectorProjection (exteriorPower.ιMulti ℝ k v) u = 0 := by
  rw [simpleBivectorProjection_ιMulti_of_orthonormal hv]
  exact (Submodule.starProjection_apply_eq_zero_iff _).mpr hu

/-- **Flat `k`-plane current-to-varifold identity**: for any `k`-dimensional linear subspace
`W ⊆ E` with orthonormal basis `v : Fin k → E` spanning `W`, the unit-multiplicity oriented
current carrier `(W, ιMulti v, 1)` induces the canonical `flatPlaneVarifold k W`. -/
theorem currentToVarifold_flatPlane_eq_flatPlaneVarifold {k : ℕ} (W : Submodule ℝ E)
    {v : Fin k → E} (hv : Orthonormal ℝ v) (hsp : Submodule.span ℝ (Set.range v) = W) :
    currentToVarifold k (W : Set E) (fun _ ↦ exteriorPower.ιMulti ℝ k v) (fun _ ↦ 1) =
      flatPlaneVarifold k W := by
  rw [currentToVarifold_def, rectifiableVarifold_def, flatPlaneVarifold_def,
    simpleBivectorProjection_ιMulti_of_orthonormal hv, hsp]
  have hden : ((μHE[k].restrict (W : Set E)).withDensity fun _ ↦ ((‖(1 : ℝ)‖₊ : ℝ≥0) : ℝ≥0∞)) =
      μHE[k].restrict (W : Set E) := by simp
  rw [hden]

/-- **Positive witness**: the flat `k`-plane current varifold is an integral `k`-varifold on
`Set.univ`. -/
theorem isIntegralVarifoldOn_currentToVarifold_flatPlane {k : ℕ} (W : Submodule ℝ E)
    (hW : Module.finrank ℝ W = k) {v : Fin k → E} (hv : Orthonormal ℝ v)
    (hsp : Submodule.span ℝ (Set.range v) = W) :
    IsIntegralVarifoldOn k (Set.univ : Set E)
      (currentToVarifold k (W : Set E) (fun _ ↦ exteriorPower.ιMulti ℝ k v) (fun _ ↦ 1)) := by
  rw [currentToVarifold_flatPlane_eq_flatPlaneVarifold W hv hsp]
  exact isIntegralVarifoldOn_flatPlaneVarifold W hW

/-- **Stationarity witness**: the flat `k`-plane current varifold is stationary on `Set.univ`. -/
theorem isStationaryVarifoldOn_currentToVarifold_flatPlane {k : ℕ} (W : Submodule ℝ E)
    (hW : Module.finrank ℝ W = k) {v : Fin k → E} (hv : Orthonormal ℝ v)
    (hsp : Submodule.span ℝ (Set.range v) = W) :
    IsStationaryVarifoldOn k (Set.univ : Set E)
      (currentToVarifold k (W : Set E) (fun _ ↦ exteriorPower.ιMulti ℝ k v) (fun _ ↦ 1)) := by
  rw [currentToVarifold_flatPlane_eq_flatPlaneVarifold W hv hsp]
  exact isStationaryVarifoldOn_flatPlaneVarifold W hW

/-- **Gaussian area rigidity bridge** for flat `k`-plane current varifolds: at scale `σ > 0`,
`gaussianAreaFunctional k x₀ σ` equals `1` if and only if `x₀ ∈ W`. -/
theorem gaussianAreaFunctional_currentToVarifold_flatPlane_eq_one_iff {k : ℕ} (W : Submodule ℝ E)
    (hW : Module.finrank ℝ W = k) {v : Fin k → E} (hv : Orthonormal ℝ v)
    (hsp : Submodule.span ℝ (Set.range v) = W) (x₀ : E) {σ : ℝ} (hσ : 0 < σ) :
    gaussianAreaFunctional k x₀ σ
        (currentToVarifold k (W : Set E) (fun _ ↦ exteriorPower.ιMulti ℝ k v) (fun _ ↦ 1)) = 1 ↔
      x₀ ∈ W := by
  rw [currentToVarifold_flatPlane_eq_flatPlaneVarifold W hv hsp]
  exact gaussianAreaFunctional_flatPlaneVarifold_eq_one_iff W hW x₀ hσ

end CurrentToVarifold

section VarifoldMinMax

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- **Varifold min-max width** of a sweepout family `P : Set (K → Measure (E × (E →L[ℝ] E)))`
measured by `k`-varifold mass on a region `A : Set E`, bridging directly to
`TauCeti.minMaxWidth`. -/
def varifoldMinMaxWidth {K : Type*} (k : ℕ) (A : Set E)
    (P : Set (K → Measure (E × (E →L[ℝ] E)))) : ℝ :=
  TauCeti.minMaxWidth (fun V ↦ (varifoldWeight k V A).toReal) P

/-- Definitional unfolding of `CurvatureFlows.varifoldMinMaxWidth`. -/
theorem varifoldMinMaxWidth_def {K : Type*} (k : ℕ) (A : Set E)
    (P : Set (K → Measure (E × (E →L[ℝ] E)))) :
    varifoldMinMaxWidth k A P = TauCeti.minMaxWidth (fun V ↦ (varifoldWeight k V A).toReal) P := by
  rfl

/-- Singleton sweepout evaluation of `CurvatureFlows.varifoldMinMaxWidth`. -/
@[simp, grind =] theorem varifoldMinMaxWidth_singleton {K : Type*} (k : ℕ) (A : Set E)
    (γ : K → Measure (E × (E →L[ℝ] E))) :
    varifoldMinMaxWidth k A {γ} =
      TauCeti.sweepoutSup (fun V ↦ (varifoldWeight k V A).toReal) γ := by
  rw [varifoldMinMaxWidth_def, TauCeti.minMaxWidth_singleton]

/-- Enlarging the sweepout class `P₁ ⊆ P₂` can only decrease `varifoldMinMaxWidth`. -/
theorem varifoldMinMaxWidth_anti {K : Type*} {k : ℕ} {A : Set E}
    {P₁ P₂ : Set (K → Measure (E × (E →L[ℝ] E)))} (hP₁ : P₁.Nonempty) (hsub : P₁ ⊆ P₂)
    (hbdd₂ : BddBelow (TauCeti.sweepoutSup (fun V ↦ (varifoldWeight k V A).toReal) '' P₂)) :
    varifoldMinMaxWidth k A P₂ ≤ varifoldMinMaxWidth k A P₁ :=
  TauCeti.minMaxWidth_anti hP₁ hsub hbdd₂

/-- Monotonicity of `varifoldMinMaxWidth` with respect to enlarging the region `A ⊆ B`, under
finite weight on `B`. -/
theorem varifoldMinMaxWidth_mono_region {K : Type*} [Nonempty K] {k : ℕ} {A B : Set E}
    (hAB : A ⊆ B) {P : Set (K → Measure (E × (E →L[ℝ] E)))} (hP : P.Nonempty)
    (hfin : ∀ γ ∈ P, ∀ t : K, varifoldWeight k (γ t) B ≠ ⊤)
    (hbddB : ∀ γ ∈ P, BddAbove (Set.range (fun t ↦ (varifoldWeight k (γ t) B).toReal)))
    (hbddA : BddBelow (TauCeti.sweepoutSup (fun V ↦ (varifoldWeight k V A).toReal) '' P)) :
    varifoldMinMaxWidth k A P ≤ varifoldMinMaxWidth k B P := by
  rw [varifoldMinMaxWidth_def, varifoldMinMaxWidth_def]
  refine TauCeti.le_minMaxWidth hP fun γ hγ ↦ ?_
  have hle : TauCeti.sweepoutSup (fun V ↦ (varifoldWeight k V A).toReal) γ ≤
      TauCeti.sweepoutSup (fun V ↦ (varifoldWeight k V B).toReal) γ := by
    refine TauCeti.sweepoutSup_le fun t ↦ ?_
    have h1 : (varifoldWeight k (γ t) A).toReal ≤ (varifoldWeight k (γ t) B).toReal :=
      ENNReal.toReal_mono (hfin γ hγ t) (measure_mono hAB)
    exact h1.trans (TauCeti.le_sweepoutSup (hbddB γ hγ) t)
  exact (TauCeti.minMaxWidth_le_sweepoutSup hγ hbddA).trans hle

end VarifoldMinMax

end PaperLib.CurvatureFlows

end
