module

public import TauCeti.Geometry.Manifold.Riemannian.Nil.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Einstein Tensor and Spherical Averages of Sectional Curvature

This module develops the algebraic properties of the Riemannian Einstein tensor and the spherical
averaging identities relating sectional curvature, Ricci curvature, scalar curvature, and the
Einstein tensor on a smooth Riemannian manifold.

For a finite-dimensional real inner product space `W`, we first prove that the expectation of the
quadratic form `u ↦ B u u` under the uniform sphere measure equals `bilinFormTrace B / dim W`, and
that for `2 ≤ dim W` any single point of the unit sphere has uniform sphere measure zero (so the
antipodal pair `{±e}` is null). Using linear-isometry invariance of `uniformSphereMeasure` under
orthogonal transformations fixing a tangent vector `v ≠ 0`, we evaluate the spherical average of
the sectional curvature `K(u, v)` over unit vectors `u ∈ S(T_x M)` and the average of `K(w₁, w₂)`
over unit vectors `w₁, w₂` in the orthogonal complement `(ℝ ∙ v)ᗮ`.

## Main declarations

* Spherical-average linear algebra (`namespace TauCeti.Probability`):
  * `TauCeti.Probability.uniformSphereMeasure_singleton_eq_zero`: in dimension `≥ 2`, singletons on
    the unit sphere have uniform sphere measure `0`.
  * `TauCeti.Probability.integral_bilinForm_self_uniformSphereMeasure`:
    `∫ u ∈ S(W), B u u = bilinFormTrace B / dim W` for any bilinear form `B : BilinForm ℝ W`.
* Einstein tensor (`namespace CovariantDerivative`):
  * `CovariantDerivative.einsteinTensor`: `G_x = Ric_x - (Scal(x) / 2) g_x`, with
    `einsteinTensor_def` and `einsteinTensor_apply`.
  * `CovariantDerivative.IsMetricCompatible.einsteinTensor_comm`,
    `CovariantDerivative.IsMetricCompatible.einsteinTensor_isSymm`,
    `CovariantDerivative.IsMetricCompatible.einsteinTensor_eq_of_diag_eq`: symmetry and
    polarization from the diagonal `v ↦ G_x(v, v)`.
  * `CovariantDerivative.bilinFormTrace_einsteinTensor`,
    `CovariantDerivative.bilinFormTrace_einsteinTensor_of_finrank_eq_two`: metric trace
    `tr_g G_x = (1 - n / 2) Scal(x)` (vanishing in dimension `2`).
  * `CovariantDerivative.einsteinTensor_eq_zero_of_finrank_eq_two`: for a metric-compatible
    connection on a surface (`n = 2`), the Einstein tensor vanishes identically.
  * `CovariantDerivative.HasSectionalCurvatureAt.einsteinTensor_eq`: constant-curvature formula
    `G_x = -((n - 1)(n - 2) / 2) κ g_x`.
* Spherical averages of sectional curvature (`namespace CovariantDerivative`):
  * `CovariantDerivative.avgSectionalCurvatureAt`: spherical average `κ(v) = ∫_{S(T_x M)} K(u, v)`
    with one vector `v` fixed.
  * `CovariantDerivative.avgSectionalCurvature`: full spherical average
    `κ = ∫_{S(T_x M)} κ(v)`.
  * `CovariantDerivative.orthoAvgSectionalCurvatureAt`: spherical average of `K(w₁, w₂)` over
    pairs `w₁, w₂ ∈ S((ℝ ∙ v)ᗮ)` orthogonal to `v`.
  * `CovariantDerivative.ricciTensor_diag_eq_avgSectionalCurvatureAt`:
    `Ric_x(v, v) = (n - 1) κ(v) ‖v‖²` for `2 ≤ n` and `v ≠ 0`.
  * `CovariantDerivative.scalarCurvature_eq_avgSectionalCurvature`:
    `Scal(x) = n (n - 1) κ` for `2 ≤ n`.
  * `CovariantDerivative.einsteinTensor_diag_eq_avgSectionalCurvature`:
    `G_x(v, v) = (n - 1) κ(v) ‖v‖² - (1 / 2) n (n - 1) κ ‖v‖²` for `2 ≤ n` and `v ≠ 0`.
  * `CovariantDerivative.einsteinTensor_diag_eq_orthoAvgSectionalCurvature`:
    `G_x(v, v) = -((n - 1)(n - 2) / 2) κ_⊥(v) ‖v‖²` for `3 ≤ n`, `cov.torsion = 0`, and `v ≠ 0`.
* Concrete witnesses (`namespace TauCeti`):
  * `TauCeti.einsteinTensor_sphere`, `TauCeti.einsteinTensor_sphere_two`,
    `TauCeti.einsteinTensor_sphere_three`, `TauCeti.avgSectionalCurvatureAt_sphere`,
    `TauCeti.avgSectionalCurvature_sphere`, `TauCeti.orthoAvgSectionalCurvatureAt_sphere`.
  * `TauCeti.Nil.einsteinTensor_eq`, `TauCeti.Nil.avgSectionalCurvature_eq`,
    `TauCeti.Nil.avgSectionalCurvatureAt_central`, `TauCeti.Nil.avgSectionalCurvatureAt_horizontal`,
    `TauCeti.Nil.orthoAvgSectionalCurvatureAt_central`.
-/

public section

open Bundle LinearMap.BilinForm Manifold MeasureTheory Metric Module Set
open LinearMap (BilinForm)
open TauCeti TauCeti.Probability
open scoped ContDiff ENNReal InnerProductSpace Manifold

noncomputable section

/-! ### Section 1: Spherical averages and null singletons on inner product spaces -/

namespace TauCeti.Probability

section BilinearSphereAverage

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

/-- In dimension at least `2`, every singleton on the unit sphere has uniform sphere measure `0`. -/
theorem uniformSphereMeasure_singleton_eq_zero (hd : 2 ≤ Module.finrank ℝ W)
    (e : sphere (0 : W) 1) :
    uniformSphereMeasure W {e} = 0 := by
  have he_norm : ‖(e : W)‖ = 1 := norm_eq_of_mem_sphere e
  have hsub : ({e} : Set (sphere (0 : W) 1)) ⊆
      (fun u : sphere (0 : W) 1 ↦ ⟪(e : W), (u : W)⟫_ℝ) ⁻¹' {1} := by
    intro u hu
    rw [Set.mem_singleton_iff] at hu
    subst hu
    simp [Set.mem_preimage, he_norm]
  have hmeas_beta :
      (ProbabilityTheory.betaMeasure (((Module.finrank ℝ W : ℝ) - 1) / 2)
        (((Module.finrank ℝ W : ℝ) - 1) / 2))
        ((fun x : ℝ ↦ ‖(e : W)‖ * (-1 + 2 * x)) ⁻¹' {1}) = 0 := by
    have hpre : (fun x : ℝ ↦ ‖(e : W)‖ * (-1 + 2 * x)) ⁻¹' {1} = {1} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, he_norm, one_mul]
      constructor <;> intro hx <;> linarith
    rw [hpre, betaMeasure_eq_withDensity_ofReal, withDensity_apply _ (measurableSet_singleton 1)]
    exact setLIntegral_measure_zero {1} _ Real.volume_singleton
  have hmap_zero :
      (uniformSphereMeasure W) ((fun u : sphere (0 : W) 1 ↦ ⟪(e : W), (u : W)⟫_ℝ) ⁻¹' {1}) = 0 := by
    have hmap := congrArg (fun μ : Measure ℝ ↦ μ {1}) (map_inner_uniformSphereMeasure hd (e : W))
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton 1),
      Measure.map_apply (by fun_prop) (measurableSet_singleton 1)] at hmap
    exact hmap.trans hmeas_beta
  exact measure_mono_null hsub hmap_zero

/-- The spherical expectation of the diagonal of any bilinear form `B : BilinForm ℝ W` equals
`TauCeti.bilinFormTrace B / Module.finrank ℝ W`. Symmetry of `B` is not required. -/
theorem integral_bilinForm_self_uniformSphereMeasure (B : BilinForm ℝ W) :
    ∫ u : sphere (0 : W) 1, B u u ∂uniformSphereMeasure W =
      TauCeti.bilinFormTrace B / (Module.finrank ℝ W : ℝ) := by
  let b := stdOrthonormalBasis ℝ W
  let Bc : W →L[ℝ] W →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap : (W →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (W →L[ℝ] ℝ)).toLinearMap.comp B)
  have hBc (u v : W) : Bc u v = B u v := rfl
  have h := integral_bilinear_self_uniformSphereMeasure b Bc
  simp_rw [hBc] at h
  rw [h, TauCeti.bilinFormTrace_eq_sum B b]

end BilinearSphereAverage

end TauCeti.Probability

/-! ### Section 2: Einstein tensor and its algebraic properties -/

namespace CovariantDerivative

section EinsteinBasic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [RiemannianBundle (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) [ContMDiffCovariantDerivative cov ∞]

/-- The **Einstein tensor** `G_x = Ric_x - (Scal(x) / 2) g_x` of a smooth connection on a
Riemannian tangent bundle. -/
def einsteinTensor (x : M) : BilinForm ℝ (TangentSpace I x) :=
  cov.ricciTensor x - (cov.scalarCurvature x / 2) • innerₗ (TangentSpace I x)

/-- Unfolding identity for `einsteinTensor`. -/
theorem einsteinTensor_def (x : M) :
    cov.einsteinTensor x =
      cov.ricciTensor x - (cov.scalarCurvature x / 2) • innerₗ (TangentSpace I x) := by
  rfl

/-- Pointwise evaluation formula for `einsteinTensor`. -/
@[simp, grind =]
theorem einsteinTensor_apply (x : M) (u v : TangentSpace I x) :
    cov.einsteinTensor x u v =
      cov.ricciTensor x u v - (cov.scalarCurvature x / 2) * inner ℝ u v := by
  rfl

/-- The metric trace of the Einstein tensor equals `(1 - n / 2) Scal(x)` in dimension `n`. -/
theorem bilinFormTrace_einsteinTensor (x : M) :
    TauCeti.bilinFormTrace (cov.einsteinTensor x) =
      (1 - (Module.finrank ℝ (TangentSpace I x) : ℝ) / 2) * cov.scalarCurvature x := by
  rw [einsteinTensor_def, map_sub, map_smul, TauCeti.bilinFormTrace_inner, smul_eq_mul,
    ← cov.scalarCurvature_apply]
  ring

/-- In dimension `2`, the metric trace of the Einstein tensor vanishes identically. -/
theorem bilinFormTrace_einsteinTensor_of_finrank_eq_two (x : M)
    (hx : Module.finrank ℝ (TangentSpace I x) = 2) :
    TauCeti.bilinFormTrace (cov.einsteinTensor x) = 0 := by
  rw [cov.bilinFormTrace_einsteinTensor x, hx]
  norm_num

end EinsteinBasic

section EinsteinMetricCompatible

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- For a metric-compatible torsion-free connection, the Einstein tensor is symmetric. -/
theorem IsMetricCompatible.einsteinTensor_comm
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (x : M) (u v : TangentSpace I x) :
    cov.einsteinTensor x u v = cov.einsteinTensor x v u := by
  rw [einsteinTensor_apply, einsteinTensor_apply,
    IsMetricCompatible.ricciTensor_comm cov hcov ht x u v, real_inner_comm u v]

/-- For a metric-compatible torsion-free connection, `cov.einsteinTensor x` is a symmetric
bilinear form. -/
theorem IsMetricCompatible.einsteinTensor_isSymm
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (x : M) :
    (cov.einsteinTensor x).IsSymm :=
  ⟨IsMetricCompatible.einsteinTensor_comm cov hcov ht x⟩

/-- Polarization for the Einstein tensor: for a metric-compatible torsion-free connection,
`cov.einsteinTensor x` is uniquely determined among symmetric bilinear forms by its diagonal
values `v ↦ cov.einsteinTensor x v v`. -/
theorem IsMetricCompatible.einsteinTensor_eq_of_diag_eq
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (x : M) {B : BilinForm ℝ (TangentSpace I x)} (hB : B.IsSymm)
    (hdiag : ∀ v : TangentSpace I x, cov.einsteinTensor x v v = B v v) :
    cov.einsteinTensor x = B := by
  have hG := IsMetricCompatible.einsteinTensor_isSymm cov hcov ht x
  ext u v
  have hadd := hdiag (u + v)
  have hu := hdiag u
  have hv := hdiag v
  simp only [map_add, LinearMap.add_apply] at hadd
  have hGuv : cov.einsteinTensor x v u = cov.einsteinTensor x u v := hG.eq v u
  have hBuv : B v u = B u v := hB.eq v u
  linarith

/-- In dimension `2`, the Einstein tensor of any metric-compatible connection vanishes
identically (no torsion-free hypothesis is needed). -/
theorem einsteinTensor_eq_zero_of_finrank_eq_two
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (x : M) (hx : Module.finrank ℝ (TangentSpace I x) = 2) :
    cov.einsteinTensor x = 0 := by
  have hric : cov.ricciTensor x =
      (cov.scalarCurvature x / 2) • innerₗ (TangentSpace I x) := by
    have hcurv := cov.curvatureTensor_eq_scalarCurvature_div_two_smul hcov hx
    have h := cov.ricciTensor_eq_of_curvatureTensor_eq_smul_inner_sub x
      (cov.scalarCurvature x / 2) hcurv
    rw [hx] at h
    simpa only [Nat.cast_ofNat, show ((2 : ℝ) - 1) * (cov.scalarCurvature x / 2) =
      cov.scalarCurvature x / 2 by ring] using h
  ext u v
  simp [einsteinTensor_apply, hric]

variable {cov} in
/-- At a point of constant sectional curvature `κ`, the Einstein tensor of a metric-compatible
torsion-free connection equals `-((n - 1)(n - 2) / 2) κ g_x` in dimension `n`. -/
theorem HasSectionalCurvatureAt.einsteinTensor_eq
    {hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov}
    {x : M} {κ : ℝ} (h : cov.HasSectionalCurvatureAt hcov x κ) (ht : cov.torsion = 0) :
    cov.einsteinTensor x =
      (-(((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1) *
        ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 2) / 2) * κ) •
        innerₗ (TangentSpace I x) := by
  ext u v
  rw [einsteinTensor_apply, h.ricciTensor_eq ht, h.scalarCurvature_eq]
  simp only [LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul]
  ring

end EinsteinMetricCompatible

/-! ### Section 3: Spherical averages of sectional curvature -/

section SphericalAverageDefs

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- The **spherical average of sectional curvature along a fixed vector `v`**,
`κ(v) = ∫_{u ∈ S(T_x M)} K(u, v) dσ(u)`, integrated against the uniform probability measure on the
unit sphere of `T_x M` equipped with its Borel σ-algebra. -/
def avgSectionalCurvatureAt
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (x : M) (v : TangentSpace I x) : ℝ :=
  let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
  have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
  ∫ u : sphere (0 : TangentSpace I x) 1,
    cov.sectionalCurvature hcov x u v ∂uniformSphereMeasure (TangentSpace I x)

/-- Unfolding identity for `avgSectionalCurvatureAt`. -/
theorem avgSectionalCurvatureAt_def
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (x : M) (v : TangentSpace I x) :
    cov.avgSectionalCurvatureAt hcov x v =
      let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
      have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
      ∫ u : sphere (0 : TangentSpace I x) 1,
        cov.sectionalCurvature hcov x u v ∂uniformSphereMeasure (TangentSpace I x) := by
  rfl

/-- The **full spherical average of sectional curvature** at `x`,
`κ = ∫_{v ∈ S(T_x M)} κ(v) dσ(v)`. -/
def avgSectionalCurvature
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (x : M) : ℝ :=
  let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
  have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
  ∫ v : sphere (0 : TangentSpace I x) 1,
    cov.avgSectionalCurvatureAt hcov x v ∂uniformSphereMeasure (TangentSpace I x)

/-- Unfolding identity for `avgSectionalCurvature`. -/
theorem avgSectionalCurvature_def
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (x : M) :
    cov.avgSectionalCurvature hcov x =
      let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
      have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
      ∫ v : sphere (0 : TangentSpace I x) 1,
        cov.avgSectionalCurvatureAt hcov x v ∂uniformSphereMeasure (TangentSpace I x) := by
  rfl

/-- The **orthogonal-complement average sectional curvature** `κ_⊥(v)` at `x`, defined as the
iterated spherical average of `K(w₁, w₂)` over pairs `w₁, w₂` in the unit sphere of `(ℝ ∙ v)ᗮ`. -/
def orthoAvgSectionalCurvatureAt
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (x : M) (v : TangentSpace I x) : ℝ :=
  let V := (Submodule.span ℝ ({v} : Set (TangentSpace I x)))ᗮ
  let _ : MeasurableSpace V := borel V
  have _ : BorelSpace V := ⟨rfl⟩
  ∫ w₁ : sphere (0 : V) 1,
    (∫ w₂ : sphere (0 : V) 1,
      cov.sectionalCurvature hcov x (w₁ : TangentSpace I x) (w₂ : TangentSpace I x)
      ∂uniformSphereMeasure V)
    ∂uniformSphereMeasure V

/-- Unfolding identity for `orthoAvgSectionalCurvatureAt`. -/
theorem orthoAvgSectionalCurvatureAt_def
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (x : M) (v : TangentSpace I x) :
    cov.orthoAvgSectionalCurvatureAt hcov x v =
      let V := (Submodule.span ℝ ({v} : Set (TangentSpace I x)))ᗮ
      let _ : MeasurableSpace V := borel V
      have _ : BorelSpace V := ⟨rfl⟩
      ∫ w₁ : sphere (0 : V) 1,
        (∫ w₂ : sphere (0 : V) 1,
          cov.sectionalCurvature hcov x (w₁ : TangentSpace I x) (w₂ : TangentSpace I x)
          ∂uniformSphereMeasure V)
        ∂uniformSphereMeasure V := by
  rfl

end SphericalAverageDefs

/-! ### Section 4: Linear-isometry invariance and Ricci/scalar/Einstein averaging theorems -/

section SphericalAverageHelpers

/-- Linear isometry of `EuclideanSpace ℝ (Fin d)` negating coordinate `i`. -/
private def coordSignEquiv {d : ℕ} (i : Fin d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 (Function.update x.ofLp i (-x i))
  invFun x := WithLp.toLp 2 (Function.update x.ofLp i (-x i))
  map_add' x y := by ext j; by_cases hj : j = i <;> simp [hj]; ring
  map_smul' c x := by ext j; by_cases hj : j = i <;> simp [hj]
  left_inv x := by ext j; by_cases hj : j = i <;> simp [hj]
  right_inv x := by ext j; by_cases hj : j = i <;> simp [hj]
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j = i <;> simp [hj]

private lemma coordSignEquiv_apply {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d))
    (j : Fin d) :
    coordSignEquiv i x j = if j = i then -x i else x j := by
  change Function.update x.ofLp i (-x i) j = _; by_cases hj : j = i <;> simp [hj]

/-- Linear isometry of `EuclideanSpace ℝ (Fin d)` permuting coordinates by `σ : Equiv.Perm (Fin d)`.
-/
private def coordPermEquiv {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 (fun j ↦ x (σ j))
  invFun x := WithLp.toLp 2 (fun j ↦ x (σ.symm j))
  map_add' x y := by ext j; simp
  map_smul' c x := by ext j; simp
  left_inv x := by ext j; simp
  right_inv x := by ext j; simp
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Equiv.sum_comp σ (fun j ↦ ‖x j‖ ^ 2)

private lemma coordPermEquiv_apply {d : ℕ} (σ : Equiv.Perm (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    coordPermEquiv σ x j = x (σ j) := rfl

/-- On `S^{m}` (`m ≥ 1`), the normalized off-diagonal ratio `x_i x_j / ∑_{k ≠ r} x_k²` (with
`i ≠ j`) has uniform spherical integral `0`. -/
private lemma integral_coord_mul_div_sum_sq_eq_zero {d : ℕ} (r i j : Fin d) (hij : i ≠ j) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (((u : EuclideanSpace ℝ (Fin d)) i * (u : EuclideanSpace ℝ (Fin d)) j) /
          ∑ k ∈ Finset.univ.erase r, (u : EuclideanSpace ℝ (Fin d)) k ^ 2)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) = 0 := by
  let f := coordSignEquiv i
  let g : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    Subtype.map f fun x hx ↦ by simpa using hx
  have hg : Measurable g := f.continuous.measurable.subtype_map _
  let φ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ := fun u ↦
    ((u : EuclideanSpace ℝ (Fin d)) i * (u : EuclideanSpace ℝ (Fin d)) j) /
      ∑ k ∈ Finset.univ.erase r, (u : EuclideanSpace ℝ (Fin d)) k ^ 2
  have hφ_meas : Measurable φ := by
    have hcoord (k : Fin d) : Measurable (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        (u : EuclideanSpace ℝ (Fin d)) k) :=
      ((PiLp.continuous_apply 2 _ k).comp continuous_subtype_val).measurable
    exact ((hcoord i).mul (hcoord j)).div
      (Finset.measurable_sum _ fun k _ ↦ (hcoord k).pow_const 2)
  have hmap := integral_map (μ := uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
    hg.aemeasurable hφ_meas.aestronglyMeasurable
  rw [f.map_uniformSphereMeasure] at hmap
  have hneg (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : φ (g u) = -φ u := by
    have hden : ∑ k ∈ Finset.univ.erase r, ((g u : EuclideanSpace ℝ (Fin d)) k) ^ 2 =
        ∑ k ∈ Finset.univ.erase r, ((u : EuclideanSpace ℝ (Fin d)) k) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change (coordSignEquiv i (u : EuclideanSpace ℝ (Fin d)) k) ^ 2 = _
      rw [coordSignEquiv_apply]
      split_ifs with hki
      · subst hki; ring
      · rfl
    have hi' : (g u : EuclideanSpace ℝ (Fin d)) i = -(u : EuclideanSpace ℝ (Fin d)) i := by
      change coordSignEquiv i (u : EuclideanSpace ℝ (Fin d)) i = _
      simp [coordSignEquiv_apply]
    have hj' : (g u : EuclideanSpace ℝ (Fin d)) j = (u : EuclideanSpace ℝ (Fin d)) j := by
      change coordSignEquiv i (u : EuclideanSpace ℝ (Fin d)) j = _
      simp [coordSignEquiv_apply, hij.symm]
    simp only [φ, hden, hi', hj']; ring
  have hI : ∫ u, φ u ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
      -(∫ u, φ u ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
    calc ∫ u, φ u ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
        = ∫ u, φ (g u) ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := hmap
      _ = ∫ u, -φ u ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by simp_rw [hneg]
      _ = -(∫ u, φ u ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := integral_neg _
  linarith

/-- On `S^{d-1}` (`d ≥ 2`), for every `i ≠ r`, the normalized squared coordinate
`x_i² / ∑_{k ≠ r} x_k²` has uniform spherical integral `1 / (d - 1)`. -/
private lemma integral_coord_sq_div_sum_sq_eq {d : ℕ} (hd : 2 ≤ d) (r i : Fin d) (hir : i ≠ r) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (((u : EuclideanSpace ℝ (Fin d)) i) ^ 2 /
          ∑ k ∈ Finset.univ.erase r, (u : EuclideanSpace ℝ (Fin d)) k ^ 2)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
      1 / ((d : ℝ) - 1) := by
  let μ := uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  have _ : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let ψ (m : Fin d) : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ := fun u ↦
    ((u : EuclideanSpace ℝ (Fin d)) m) ^ 2 /
      ∑ k ∈ Finset.univ.erase r, (u : EuclideanSpace ℝ (Fin d)) k ^ 2
  have hψ_meas (m : Fin d) : Measurable (ψ m) := by
    have hcoord (k : Fin d) : Measurable (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        (u : EuclideanSpace ℝ (Fin d)) k) :=
      ((PiLp.continuous_apply 2 _ k).comp continuous_subtype_val).measurable
    exact ((hcoord m).pow_const 2).div
      (Finset.measurable_sum _ fun k _ ↦ (hcoord k).pow_const 2)
  have hψ_int (m : Fin d) (hmr : m ≠ r) : Integrable (ψ m) μ := by
    refine Integrable.of_bound (hψ_meas m).aestronglyMeasurable 1 (Filter.Eventually.of_forall ?_)
    intro u
    have hnum_nonneg : 0 ≤ ((u : EuclideanSpace ℝ (Fin d)) m) ^ 2 := sq_nonneg _
    have hden_nonneg : 0 ≤ ∑ k ∈ Finset.univ.erase r, ((u : EuclideanSpace ℝ (Fin d)) k) ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    have hle : ((u : EuclideanSpace ℝ (Fin d)) m) ^ 2 ≤
        ∑ k ∈ Finset.univ.erase r, ((u : EuclideanSpace ℝ (Fin d)) k) ^ 2 :=
      Finset.single_le_sum (fun k _ ↦ sq_nonneg _) (Finset.mem_erase.mpr ⟨hmr, Finset.mem_univ m⟩)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum_nonneg hden_nonneg)]
    rcases eq_or_lt_of_le hden_nonneg with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · exact (div_le_one hpos).mpr hle
  -- Equal integrals for all `m ≠ r` by swapping `m` and `i` while fixing `r`.
  have hsymm (m : Fin d) (hmr : m ≠ r) : ∫ u, ψ m u ∂μ = ∫ u, ψ i u ∂μ := by
    let σ := Equiv.swap m i
    let f := coordPermEquiv σ
    let g : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      Subtype.map f fun x hx ↦ by simpa using hx
    have hg : Measurable g := f.continuous.measurable.subtype_map _
    have hmap := integral_map (μ := μ) hg.aemeasurable (hψ_meas m).aestronglyMeasurable
    rw [f.map_uniformSphereMeasure] at hmap
    have hσr : σ r = r := Equiv.swap_apply_of_ne_of_ne hmr.symm hir.symm
    have hcomp (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : ψ m (g u) = ψ i u := by
      have hnum : (g u : EuclideanSpace ℝ (Fin d)) m = (u : EuclideanSpace ℝ (Fin d)) i := by
        change coordPermEquiv σ (u : EuclideanSpace ℝ (Fin d)) m = _
        rw [coordPermEquiv_apply, Equiv.swap_apply_left]
      have hden : ∑ k ∈ Finset.univ.erase r, ((g u : EuclideanSpace ℝ (Fin d)) k) ^ 2 =
          ∑ k ∈ Finset.univ.erase r, ((u : EuclideanSpace ℝ (Fin d)) k) ^ 2 := by
        have hmaps : ∀ k ∈ Finset.univ.erase r, σ k ∈ Finset.univ.erase r := fun k hk ↦ by
          rw [Finset.mem_erase] at hk ⊢
          refine ⟨fun h0 ↦ hk.1 (σ.injective (h0.trans hσr.symm)), Finset.mem_univ _⟩
        refine Finset.sum_bij (fun k _ ↦ σ k) hmaps (fun a _ b _ h ↦ σ.injective h) ?_ ?_
        · intro b hb
          refine ⟨σ.symm b, ?_, σ.apply_symm_apply b⟩
          rw [Finset.mem_erase] at hb ⊢
          refine ⟨fun h0 ↦ hb.1 ?_, Finset.mem_univ _⟩
          have := congrArg σ h0; simpa [hσr] using this
        · intro k _; rfl
      simp only [ψ, hnum, hden]
    simpa only [hcomp] using hmap
  -- The sum over `m ≠ r` equals `1` a.e. (off the antipodal pair `{± e_r}`).
  let er : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨EuclideanSpace.single r 1, by simp⟩
  have hnull_pos : μ {er} = 0 :=
    uniformSphereMeasure_singleton_eq_zero (by rw [finrank_euclideanSpace_fin]; exact hd) er
  have hnull_neg : μ {-er} = 0 :=
    uniformSphereMeasure_singleton_eq_zero (by rw [finrank_euclideanSpace_fin]; exact hd) (-er)
  have hae : ∀ᵐ u ∂μ, ∑ m ∈ Finset.univ.erase r, ψ m u = 1 := by
    have hpair : μ ({er, -er} : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) = 0 := by
      rw [show ({er, -er} : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) = {er} ∪ {-er} from rfl]
      exact measure_union_null hnull_pos hnull_neg
    rw [Filter.Eventually, mem_ae_iff]
    refine measure_mono_null (fun u hu ↦ ?_) hpair
    by_contra hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    have hden_pos : 0 < ∑ k ∈ Finset.univ.erase r, ((u : EuclideanSpace ℝ (Fin d)) k) ^ 2 := by
      have htot : ∑ k : Fin d, ((u : EuclideanSpace ℝ (Fin d)) k) ^ 2 = 1 := by
        have hn := norm_eq_of_mem_sphere u
        have hsq := EuclideanSpace.real_norm_sq_eq (u : EuclideanSpace ℝ (Fin d))
        rw [hn, one_pow] at hsq
        exact hsq.symm
      by_contra hle
      push Not at hle
      have hden0 : ∑ k ∈ Finset.univ.erase r, ((u : EuclideanSpace ℝ (Fin d)) k) ^ 2 = 0 :=
        le_antisymm hle (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
      have hzero (k : Fin d) (hkr : k ≠ r) : (u : EuclideanSpace ℝ (Fin d)) k = 0 := by
        have hk2 : ((u : EuclideanSpace ℝ (Fin d)) k) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hden0 k
            (Finset.mem_erase.mpr ⟨hkr, Finset.mem_univ k⟩)
        exact sq_eq_zero_iff.mp hk2
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun k : Fin d ↦ ((u : EuclideanSpace ℝ (Fin d)) k) ^ 2) (Finset.mem_univ r)
      rw [hden0, add_zero, htot] at hsplit
      have hur : (u : EuclideanSpace ℝ (Fin d)) r = 1 ∨ (u : EuclideanSpace ℝ (Fin d)) r = -1 :=
        sq_eq_one_iff.mp hsplit
      rcases hur with h1 | hm1
      · apply hnot.1; apply Subtype.ext; ext k
        by_cases hkr : k = r
        · subst hkr; simp [er, h1]
        · simp [er, hzero k hkr, hkr]
      · apply hnot.2; apply Subtype.ext; ext k
        by_cases hkr : k = r
        · subst hkr; simp [er, hm1]
        · simp [er, hzero k hkr, hkr]
    have hsum1 : ∑ m ∈ Finset.univ.erase r, ψ m u = 1 := by
      simp only [ψ]
      rw [← Finset.sum_div, div_self hden_pos.ne']
    exact hu hsum1
  have hsum_eq : ∑ m ∈ Finset.univ.erase r, ∫ u, ψ m u ∂μ = 1 := by
    rw [← integral_finsetSum _ fun m hm ↦ hψ_int m (Finset.mem_erase.mp hm).1,
      integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  have hsum_const : ∑ m ∈ Finset.univ.erase r, ∫ u, ψ m u ∂μ =
      ((d : ℝ) - 1) * ∫ u, ψ i u ∂μ := by
    calc ∑ m ∈ Finset.univ.erase r, ∫ u, ψ m u ∂μ
        = ∑ _m ∈ Finset.univ.erase r, ∫ u, ψ i u ∂μ :=
          Finset.sum_congr rfl fun m hm ↦ hsymm m (Finset.mem_erase.mp hm).1
      _ = ((Finset.univ.erase r).card : ℝ) * ∫ u, ψ i u ∂μ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((d : ℝ) - 1) * ∫ u, ψ i u ∂μ := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin,
            Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [hsum_const] at hsum_eq
  exact (eq_div_iff hd1).mpr (by linarith)

/-- Pure linear-algebra core for sectional-curvature averaging: on an inner product space `W` of
dimension `d ≥ 2`, if `B : BilinForm ℝ W` vanishes on `v` in both slots (`B v · = 0` and
`B · v = 0`) for a nonzero `v`, then the spherical average of `u ↦ B u u / (‖u‖²‖v‖² - ⟪u, v⟫²)`
over `S(W)` equals `bilinFormTrace B / ((d - 1) ‖v‖²)`. -/
private lemma integral_bilinForm_div_gram_uniformSphereMeasure {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    (hd : 2 ≤ Module.finrank ℝ W) {v : W} (hv : v ≠ 0) (B : BilinForm ℝ W)
    (hBv_left : ∀ w, B v w = 0) (hBv_right : ∀ w, B w v = 0) :
    ∫ u : sphere (0 : W) 1, B u u / (Matrix.gram ℝ ![(u : W), v]).det ∂uniformSphereMeasure W =
      TauCeti.bilinFormTrace B / (((Module.finrank ℝ W : ℝ) - 1) * ‖v‖ ^ 2) := by
  let d := Module.finrank ℝ W
  let r : Fin d := ⟨0, by omega⟩
  obtain ⟨f, hfv⟩ := TauCeti.exists_linearIsometryEquiv_inner_eq_norm_mul_eval v r
  have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  -- `f v` points along coordinate `r`: `f v = ‖v‖ • e_r`.
  have hfv_eq : f v = ‖v‖ • EuclideanSpace.single r (1 : ℝ) := by
    have h1 := hfv v
    rw [real_inner_self_eq_norm_sq, sq] at h1
    have hfr : f v r = ‖v‖ := mul_left_cancel₀ hv_norm h1.symm
    have hnorm : ‖f v‖ ^ 2 = ‖v‖ ^ 2 := by rw [f.norm_map]
    rw [EuclideanSpace.real_norm_sq_eq,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), hfr] at hnorm
    have hrest : ∑ k ∈ Finset.univ.erase r, (f v k) ^ 2 = 0 := by linarith
    ext k
    by_cases hkr : k = r
    · subst hkr; simp [hfr]
    · have hk2 : (f v k) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hrest k
          (Finset.mem_erase.mpr ⟨hkr, Finset.mem_univ k⟩)
      simp [sq_eq_zero_iff.mp hk2, hkr]
  -- Define orthonormal basis `b k = f.symm (e_k)` of `W`; `b r = ‖v‖⁻¹ • v`.
  let e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    EuclideanSpace.basisFun (Fin d) ℝ
  let b : OrthonormalBasis (Fin d) ℝ W := e.map f.symm
  have hbr : b r = ‖v‖⁻¹ • v := by
    apply f.injective
    simp only [b, OrthonormalBasis.map_apply, LinearIsometryEquiv.apply_symm_apply, map_smul,
      hfv_eq, smul_smul, inv_mul_cancel₀ hv_norm, one_smul]
    ext k; simp [e, EuclideanSpace.basisFun_apply]
  have hB_br_left (w : W) : B (b r) w = 0 := by
    rw [hbr, map_smul, LinearMap.smul_apply, hBv_left]; simp
  have hB_br_right (w : W) : B w (b r) = 0 := by rw [hbr, map_smul, hBv_right]; simp
  -- Transport integral from `W` to `EuclideanSpace ℝ (Fin d)` via `f`.
  let gs : sphere (0 : W) 1 → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    Subtype.map f fun x hx ↦ by simpa using hx
  have hgs : Measurable gs := f.continuous.measurable.subtype_map _
  let φ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ := fun u ↦
    B (f.symm u) (f.symm u) / (Matrix.gram ℝ ![f.symm (u : EuclideanSpace ℝ (Fin d)), v]).det
  have hφ_eq (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      φ u = (‖v‖ ^ 2)⁻¹ * ∑ i ∈ Finset.univ.erase r, ∑ j ∈ Finset.univ.erase r,
        B (b i) (b j) * (((u : EuclideanSpace ℝ (Fin d)) i * (u : EuclideanSpace ℝ (Fin d)) j) /
          ∑ k ∈ Finset.univ.erase r, ((u : EuclideanSpace ℝ (Fin d)) k) ^ 2) := by
    have hexp : f.symm (u : EuclideanSpace ℝ (Fin d)) =
        ∑ i : Fin d, (u : EuclideanSpace ℝ (Fin d)) i • b i := by
      have hu : (u : EuclideanSpace ℝ (Fin d)) =
          ∑ i : Fin d, (u : EuclideanSpace ℝ (Fin d)) i • e i := by
        simpa [e, EuclideanSpace.basisFun_repr] using
          (e.sum_repr (u : EuclideanSpace ℝ (Fin d))).symm
      conv_lhs => rw [hu]
      simp [b, map_sum, map_smul]
    have hnum : B (f.symm u) (f.symm u) =
        ∑ i ∈ Finset.univ.erase r, ∑ j ∈ Finset.univ.erase r,
          B (b i) (b j) *
            ((u : EuclideanSpace ℝ (Fin d)) i * (u : EuclideanSpace ℝ (Fin d)) j) := by
      conv_lhs => rw [hexp]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
      have hright0 : (u : EuclideanSpace ℝ (Fin d)) r *
          ∑ x : Fin d, (u : EuclideanSpace ℝ (Fin d)) x * B (b x) (b r) = 0 := by
        simp [hB_br_right]
      rw [hright0, zero_add]
      have hflip : ∑ j ∈ Finset.univ.erase r, (u : EuclideanSpace ℝ (Fin d)) j *
            ∑ i : Fin d, (u : EuclideanSpace ℝ (Fin d)) i * B (b i) (b j) =
          ∑ j ∈ Finset.univ.erase r, ∑ i ∈ Finset.univ.erase r,
            B (b i) (b j) *
              ((u : EuclideanSpace ℝ (Fin d)) i * (u : EuclideanSpace ℝ (Fin d)) j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), hB_br_left, mul_zero,
          zero_add, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hflip, Finset.sum_comm]
    have hdet : (Matrix.gram ℝ ![f.symm (u : EuclideanSpace ℝ (Fin d)), v]).det =
        ‖v‖ ^ 2 * ∑ k ∈ Finset.univ.erase r, ((u : EuclideanSpace ℝ (Fin d)) k) ^ 2 := by
      rw [Matrix.real_det_gram_fin_two, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        f.symm.norm_map, norm_eq_of_mem_sphere u, one_pow, one_mul,
        show inner ℝ (f.symm (u : EuclideanSpace ℝ (Fin d))) v =
          inner ℝ v (f.symm (u : EuclideanSpace ℝ (Fin d))) from real_inner_comm _ _,
        hfv, LinearIsometryEquiv.apply_symm_apply]
      have htot : ∑ k : Fin d, ((u : EuclideanSpace ℝ (Fin d)) k) ^ 2 = 1 := by
        have hsq := EuclideanSpace.real_norm_sq_eq (u : EuclideanSpace ℝ (Fin d))
        rw [norm_eq_of_mem_sphere u, one_pow] at hsq
        exact hsq.symm
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)] at htot
      have hsub : 1 - ((u : EuclideanSpace ℝ (Fin d)) r) ^ 2 =
          ∑ k ∈ Finset.univ.erase r, ((u : EuclideanSpace ℝ (Fin d)) k) ^ 2 := by linarith
      calc ‖v‖ ^ 2 - (‖v‖ * (u : EuclideanSpace ℝ (Fin d)) r) ^ 2
          = ‖v‖ ^ 2 * (1 - ((u : EuclideanSpace ℝ (Fin d)) r) ^ 2) := by ring
        _ = ‖v‖ ^ 2 * ∑ k ∈ Finset.univ.erase r, ((u : EuclideanSpace ℝ (Fin d)) k) ^ 2 := by
            rw [hsub]
    rw [show φ u = B (f.symm u) (f.symm u) /
        (Matrix.gram ℝ ![f.symm (u : EuclideanSpace ℝ (Fin d)), v]).det from rfl, hnum, hdet]
    rw [← div_div, div_eq_inv_mul (b := ‖v‖ ^ 2), mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ mul_div_assoc _ _ _
  have hterm_meas (i j : Fin d) : Measurable (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      B (b i) (b j) * (((u : EuclideanSpace ℝ (Fin d)) i * (u : EuclideanSpace ℝ (Fin d)) j) /
        ∑ k ∈ Finset.univ.erase r, ((u : EuclideanSpace ℝ (Fin d)) k) ^ 2)) := by
    have hcoord (k : Fin d) : Measurable (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        (u : EuclideanSpace ℝ (Fin d)) k) :=
      ((PiLp.continuous_apply 2 _ k).comp continuous_subtype_val).measurable
    exact measurable_const.mul (((hcoord i).mul (hcoord j)).div
      (Finset.measurable_sum _ fun k _ ↦ (hcoord k).pow_const 2))
  have hterm_int (i j : Fin d) (hir : i ≠ r) (hjr : j ≠ r) :
      Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        B (b i) (b j) * (((u : EuclideanSpace ℝ (Fin d)) i * (u : EuclideanSpace ℝ (Fin d)) j) /
          ∑ k ∈ Finset.univ.erase r, ((u : EuclideanSpace ℝ (Fin d)) k) ^ 2))
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
    refine Integrable.of_bound (hterm_meas i j).aestronglyMeasurable |B (b i) (b j)|
      (Filter.Eventually.of_forall fun u ↦ ?_)
    have hden_nonneg : 0 ≤ ∑ k ∈ Finset.univ.erase r, ((u : EuclideanSpace ℝ (Fin d)) k) ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    have hratio_le : |((u : EuclideanSpace ℝ (Fin d)) i * (u : EuclideanSpace ℝ (Fin d)) j) /
        ∑ k ∈ Finset.univ.erase r, ((u : EuclideanSpace ℝ (Fin d)) k) ^ 2| ≤ 1 := by
      rcases eq_or_lt_of_le hden_nonneg with h0 | hpos
      · rw [← h0, div_zero, abs_zero]; norm_num
      · rw [abs_div, abs_of_pos hpos, div_le_one hpos, abs_mul]
        have hi2 : ((u : EuclideanSpace ℝ (Fin d)) i) ^ 2 ≤
            ∑ k ∈ Finset.univ.erase r, ((u : EuclideanSpace ℝ (Fin d)) k) ^ 2 :=
          Finset.single_le_sum (fun k _ ↦ sq_nonneg _)
            (Finset.mem_erase.mpr ⟨hir, Finset.mem_univ i⟩)
        have hj2 : ((u : EuclideanSpace ℝ (Fin d)) j) ^ 2 ≤
            ∑ k ∈ Finset.univ.erase r, ((u : EuclideanSpace ℝ (Fin d)) k) ^ 2 :=
          Finset.single_le_sum (fun k _ ↦ sq_nonneg _)
            (Finset.mem_erase.mpr ⟨hjr, Finset.mem_univ j⟩)
        nlinarith [sq_abs ((u : EuclideanSpace ℝ (Fin d)) i),
          sq_abs ((u : EuclideanSpace ℝ (Fin d)) j),
          sq_nonneg (|(u : EuclideanSpace ℝ (Fin d)) i| - |(u : EuclideanSpace ℝ (Fin d)) j|)]
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hratio_le
  have hφ_meas : Measurable φ := by
    rw [show φ = fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        (‖v‖ ^ 2)⁻¹ * ∑ i ∈ Finset.univ.erase r, ∑ j ∈ Finset.univ.erase r,
          B (b i) (b j) * (((u : EuclideanSpace ℝ (Fin d)) i * (u : EuclideanSpace ℝ (Fin d)) j) /
            ∑ k ∈ Finset.univ.erase r, ((u : EuclideanSpace ℝ (Fin d)) k) ^ 2) from funext hφ_eq]
    exact measurable_const.mul
      (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ hterm_meas i j)
  have hmap := integral_map (μ := uniformSphereMeasure W) hgs.aemeasurable
    hφ_meas.aestronglyMeasurable
  rw [f.map_uniformSphereMeasure] at hmap
  have hcomp (u : sphere (0 : W) 1) :
      φ (gs u) = B u u / (Matrix.gram ℝ ![(u : W), v]).det := by
    simp only [φ, gs, Subtype.map_coe, LinearIsometryEquiv.symm_apply_apply]
  have htr : ∑ i ∈ Finset.univ.erase r, B (b i) (b i) = TauCeti.bilinFormTrace B := by
    rw [TauCeti.bilinFormTrace_eq_sum B b,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), hB_br_left, zero_add]
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 hv_norm
  calc ∫ u : sphere (0 : W) 1, B u u / (Matrix.gram ℝ ![(u : W), v]).det
          ∂uniformSphereMeasure W
      = ∫ u : sphere (0 : W) 1, φ (gs u) ∂uniformSphereMeasure W := by simp_rw [hcomp]
    _ = ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, φ u
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := hmap.symm
    _ = (‖v‖ ^ 2)⁻¹ * ∑ i ∈ Finset.univ.erase r, ∑ j ∈ Finset.univ.erase r,
          B (b i) (b j) * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            (((u : EuclideanSpace ℝ (Fin d)) i * (u : EuclideanSpace ℝ (Fin d)) j) /
              ∑ k ∈ Finset.univ.erase r, ((u : EuclideanSpace ℝ (Fin d)) k) ^ 2)
            ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
        simp_rw [hφ_eq]
        rw [integral_const_mul,
          integral_finsetSum _ fun i hi ↦ integrable_finsetSum _ fun j hj ↦
            hterm_int i j (Finset.mem_erase.mp hi).1 (Finset.mem_erase.mp hj).1]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [integral_finsetSum _ fun j hj ↦
          hterm_int i j (Finset.mem_erase.mp hi).1 (Finset.mem_erase.mp hj).1]
        refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    _ = (‖v‖ ^ 2)⁻¹ * ∑ i ∈ Finset.univ.erase r, B (b i) (b i) * (1 / ((d : ℝ) - 1)) := by
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hir : i ≠ r := (Finset.mem_erase.mp hi).1
        rw [Finset.sum_eq_single i]
        · have hsq := integral_coord_sq_div_sum_sq_eq hd r i hir
          rw [show (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
              ((u : EuclideanSpace ℝ (Fin d)) i * (u : EuclideanSpace ℝ (Fin d)) i) /
                ∑ k ∈ Finset.univ.erase r, ((u : EuclideanSpace ℝ (Fin d)) k) ^ 2) =
            fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
              ((u : EuclideanSpace ℝ (Fin d)) i) ^ 2 /
                ∑ k ∈ Finset.univ.erase r, ((u : EuclideanSpace ℝ (Fin d)) k) ^ 2 from
              funext fun u ↦ by rw [sq]]
          rw [hsq]
        · intro j _ hji
          rw [integral_coord_mul_div_sum_sq_eq_zero r i j hji.symm, mul_zero]
        · intro hi'; exact absurd hi hi'
    _ = TauCeti.bilinFormTrace B / (((d : ℝ) - 1) * ‖v‖ ^ 2) := by
        rw [← Finset.sum_mul, htr]
        field_simp [hd1, hv2]

end SphericalAverageHelpers

section SphericalAverageTheorems

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

local notation "curvature" => cov.curvatureTensor (I := I) (M := M) (F := E) (V := TangentSpace I)

/-- The bilinear form `u, w ↦ ⟪R(u, v)v, w⟫` on `T_x M` associated to a fixed tangent vector `v`. -/
private def directionalCurvatureBilin (x : M) (v : TangentSpace I x) :
    BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ (fun u w ↦ inner ℝ (curvature x u v v) w)
    (fun _ _ _ ↦ by simp [inner_add_left]) (fun _ _ _ ↦ by simp [real_inner_smul_left])
    (fun _ _ _ ↦ by simp [inner_add_right]) (fun _ _ _ ↦ by simp [real_inner_smul_right])

omit [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)] in
private lemma bilinFormTrace_directionalCurvatureBilin (x : M) (v : TangentSpace I x) :
    TauCeti.bilinFormTrace (cov.directionalCurvatureBilin x v) = cov.ricciTensor x v v := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [TauCeti.bilinFormTrace_eq_sum _ b, cov.ricciTensor_eq_sum_inner x b v v]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change inner ℝ (curvature x (b i) v v) (b i) = inner ℝ (b i) (curvature x (b i) v v)
  exact real_inner_comm _ _

/-- **Directional average sectional curvature formula:** in dimension `n ≥ 2`, for every nonzero
tangent vector `v : T_x M`,
`cov.avgSectionalCurvatureAt hcov x v = cov.ricciTensor x v v / ((n - 1) ‖v‖²)`. -/
theorem avgSectionalCurvatureAt_eq_ricciTensor_div
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (hn : 2 ≤ Module.finrank ℝ E) (x : M) {v : TangentSpace I x} (hv : v ≠ 0) :
    cov.avgSectionalCurvatureAt hcov x v =
      cov.ricciTensor x v v / (((Module.finrank ℝ E : ℝ) - 1) * ‖v‖ ^ 2) := by
  rw [avgSectionalCurvatureAt_def]
  let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
  have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
  have hdim : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E :=
    TauCeti.finrank_tangentSpace (I := I) x
  have hleft (w : TangentSpace I x) : cov.directionalCurvatureBilin x v v w = 0 := by
    change inner ℝ (curvature x v v v) w = 0
    simp [cov.curvatureTensor_self]
  have hright (w : TangentSpace I x) : cov.directionalCurvatureBilin x v w v = 0 := by
    change inner ℝ (curvature x w v v) v = 0
    have hskew := hcov.inner_curvatureTensor_eq_neg x w v v v
    have hcomm : inner ℝ v (curvature x w v v) = inner ℝ (curvature x w v v) v :=
      real_inner_comm _ _
    linarith
  have h := integral_bilinForm_div_gram_uniformSphereMeasure (by rw [hdim]; exact hn) hv
    (cov.directionalCurvatureBilin x v) hleft hright
  rw [cov.bilinFormTrace_directionalCurvatureBilin x v, hdim] at h
  refine (integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)).trans h
  rw [sectionalCurvature_apply]
  rfl

/-- **Ricci diagonal from average sectional curvature:** in dimension `n ≥ 2`, for every nonzero
`v : T_x M`, `Ric_x(v, v) = (n - 1) κ(v) ‖v‖²`. -/
theorem ricciTensor_diag_eq_avgSectionalCurvatureAt
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (hn : 2 ≤ Module.finrank ℝ E) (x : M) {v : TangentSpace I x} (hv : v ≠ 0) :
    cov.ricciTensor x v v =
      ((Module.finrank ℝ E : ℝ) - 1) * cov.avgSectionalCurvatureAt hcov x v * ‖v‖ ^ 2 := by
  have hn1 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
    linarith
  have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  rw [cov.avgSectionalCurvatureAt_eq_ricciTensor_div hcov hn x hv]
  field_simp [hn1, hv2]

/-- **Full average sectional curvature formula:** in dimension `n ≥ 2`,
`cov.avgSectionalCurvature hcov x = Scal(x) / (n (n - 1))`. -/
theorem avgSectionalCurvature_eq_scalarCurvature_div
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (hn : 2 ≤ Module.finrank ℝ E) (x : M) :
    cov.avgSectionalCurvature hcov x =
      cov.scalarCurvature x / ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1)) := by
  let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
  have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
  have hdim : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E :=
    TauCeti.finrank_tangentSpace (I := I) x
  have hn0 : (Module.finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast (by omega : Module.finrank ℝ E ≠ 0)
  have hn1 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
    linarith
  have hfun (v : sphere (0 : TangentSpace I x) 1) :
      cov.avgSectionalCurvatureAt hcov x v =
        ((Module.finrank ℝ E : ℝ) - 1)⁻¹ * cov.ricciTensor x v v := by
    have hv : (v : TangentSpace I x) ≠ 0 := ne_zero_of_mem_sphere one_ne_zero v
    rw [cov.avgSectionalCurvatureAt_eq_ricciTensor_div hcov hn x hv, norm_eq_of_mem_sphere v,
      one_pow, mul_one, div_eq_inv_mul]
  rw [avgSectionalCurvature_def]
  simp_rw [hfun]
  rw [integral_const_mul, integral_bilinForm_self_uniformSphereMeasure (cov.ricciTensor x),
    ← cov.scalarCurvature_apply, hdim]
  field_simp [hn0, hn1]

/-- **Scalar curvature from full average sectional curvature:** in dimension `n ≥ 2`,
`Scal(x) = n (n - 1) κ`. -/
theorem scalarCurvature_eq_avgSectionalCurvature
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (hn : 2 ≤ Module.finrank ℝ E) (x : M) :
    cov.scalarCurvature x =
      (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) *
        cov.avgSectionalCurvature hcov x := by
  have hn0 : (Module.finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast (by omega : Module.finrank ℝ E ≠ 0)
  have hn1 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
    linarith
  rw [cov.avgSectionalCurvature_eq_scalarCurvature_div hcov hn x]
  field_simp [hn0, hn1]

/-- **Einstein diagonal from directional and full average sectional curvature:** in dimension
`n ≥ 2`, for every nonzero `v : T_x M`,
`G_x(v, v) = (n - 1) κ(v) ‖v‖² - (1 / 2) n (n - 1) κ ‖v‖²`. -/
theorem einsteinTensor_diag_eq_avgSectionalCurvature
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (hn : 2 ≤ Module.finrank ℝ E) (x : M) {v : TangentSpace I x} (hv : v ≠ 0) :
    cov.einsteinTensor x v v =
      ((Module.finrank ℝ E : ℝ) - 1) * cov.avgSectionalCurvatureAt hcov x v * ‖v‖ ^ 2 -
        (1 / 2) * (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) *
          cov.avgSectionalCurvature hcov x * ‖v‖ ^ 2 := by
  rw [einsteinTensor_apply, cov.ricciTensor_diag_eq_avgSectionalCurvatureAt hcov hn x hv,
    cov.scalarCurvature_eq_avgSectionalCurvature hcov hn x, real_inner_self_eq_norm_sq]
  ring

/-- **Einstein diagonal from orthogonal-complement average sectional curvature:** in dimension
`n ≥ 3`, for a metric-compatible torsion-free connection and any nonzero `v : T_x M`,
`G_x(v, v) = -((n - 1)(n - 2) / 2) κ_⊥(v) ‖v‖²`. -/
theorem einsteinTensor_diag_eq_orthoAvgSectionalCurvature
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (hn : 3 ≤ Module.finrank ℝ E) (x : M) {v : TangentSpace I x}
    (hv : v ≠ 0) :
    cov.einsteinTensor x v v =
      -(((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 2) / 2) *
        cov.orthoAvgSectionalCurvatureAt hcov x v * ‖v‖ ^ 2 := by
  let V := (Submodule.span ℝ ({v} : Set (TangentSpace I x)))ᗮ
  let _ : MeasurableSpace V := borel V
  have _ : BorelSpace V := ⟨rfl⟩
  have hdim_T : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E :=
    TauCeti.finrank_tangentSpace (I := I) x
  have hdim_span : Module.finrank ℝ (Submodule.span ℝ ({v} : Set (TangentSpace I x))) = 1 :=
    finrank_span_singleton hv
  have hdim_V : Module.finrank ℝ V = Module.finrank ℝ E - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal
      (Submodule.span ℝ ({v} : Set (TangentSpace I x)))
    rw [hdim_span, hdim_T] at hadd
    change 1 + Module.finrank ℝ V = Module.finrank ℝ E at hadd
    omega
  have hdim_V2 : 2 ≤ Module.finrank ℝ V := by rw [hdim_V]; omega
  -- Evaluate the inner spherical integral over `w₂ ∈ S(V)` using the subspace linear-algebra core.
  let Bw (w₁ : V) : BilinForm ℝ V :=
    LinearMap.mk₂ ℝ
      (fun u z ↦ inner ℝ (curvature x (u : TangentSpace I x) (w₁ : TangentSpace I x)
        (w₁ : TangentSpace I x)) (z : TangentSpace I x))
      (fun _ _ _ ↦ by simp [inner_add_left]) (fun _ _ _ ↦ by simp [real_inner_smul_left])
      (fun _ _ _ ↦ by simp [inner_add_right]) (fun _ _ _ ↦ by simp [real_inner_smul_right])
  have hinner_eq (w₁ : sphere (0 : V) 1) :
      ∫ w₂ : sphere (0 : V) 1,
          cov.sectionalCurvature hcov x (w₁ : TangentSpace I x) (w₂ : TangentSpace I x)
          ∂uniformSphereMeasure V =
        TauCeti.bilinFormTrace (Bw w₁) / ((Module.finrank ℝ V : ℝ) - 1) := by
    have hw₁_ne : (w₁ : V) ≠ 0 := ne_zero_of_mem_sphere one_ne_zero w₁
    have hleft (z : V) : Bw w₁ w₁ z = 0 := by
      change inner ℝ (curvature x (w₁ : TangentSpace I x) w₁ w₁) (z : TangentSpace I x) = 0
      simp [cov.curvatureTensor_self]
    have hright (z : V) : Bw w₁ z w₁ = 0 := by
      change inner ℝ (curvature x (z : TangentSpace I x) w₁ w₁) (w₁ : TangentSpace I x) = 0
      have hskew := hcov.inner_curvatureTensor_eq_neg x (z : TangentSpace I x) w₁ w₁ w₁
      have hcomm : inner ℝ (w₁ : TangentSpace I x) (curvature x (z : TangentSpace I x) w₁ w₁) =
          inner ℝ (curvature x (z : TangentSpace I x) w₁ w₁) (w₁ : TangentSpace I x) :=
        real_inner_comm _ _
      linarith
    have hcore := integral_bilinForm_div_gram_uniformSphereMeasure (W := V) hdim_V2 hw₁_ne
      (Bw w₁) hleft hright
    rw [norm_eq_of_mem_sphere w₁, one_pow, mul_one] at hcore
    rw [← hcore]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w₂ ↦ ?_)
    dsimp only
    rw [hcov.sectionalCurvature_comm x (w₁ : TangentSpace I x) (w₂ : TangentSpace I x),
      sectionalCurvature_apply]
    congr 1
  -- Define the bilinear form `Q` on `V` whose diagonal `Q w₁ w₁` equals `bilinFormTrace (Bw w₁)`.
  let bV := stdOrthonormalBasis ℝ V
  let Q : BilinForm ℝ V :=
    LinearMap.mk₂ ℝ
      (fun u z ↦ ∑ j, inner ℝ (bV j : TangentSpace I x)
        (curvature x (bV j : TangentSpace I x) (u : TangentSpace I x) (z : TangentSpace I x)))
      (fun _ _ _ ↦ by simp [inner_add_right, Finset.sum_add_distrib])
      (fun _ _ _ ↦ by simp [real_inner_smul_right, Finset.mul_sum])
      (fun _ _ _ ↦ by simp [inner_add_right, Finset.sum_add_distrib])
      (fun _ _ _ ↦ by simp [real_inner_smul_right, Finset.mul_sum])
  have htr_Bw (w₁ : V) : TauCeti.bilinFormTrace (Bw w₁) = Q w₁ w₁ := by
    rw [TauCeti.bilinFormTrace_eq_sum (Bw w₁) bV]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change inner ℝ (curvature x (bV j : TangentSpace I x) w₁ w₁) (bV j : TangentSpace I x) =
      inner ℝ (bV j : TangentSpace I x) (curvature x (bV j : TangentSpace I x) w₁ w₁)
    exact real_inner_comm _ _
  -- Compute the double contraction `bilinFormTrace Q = Scal(x) - 2 Ric(v, v) / ‖v‖²`.
  let e_v : TangentSpace I x := ‖v‖⁻¹ • v
  have he_v_norm : ‖e_v‖ = 1 := by
    simp [e_v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have he_v_orth (w : V) : inner ℝ e_v (w : TangentSpace I x) = 0 :=
    w.2 e_v (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v)))
  -- Extend `bV` by `e_v` to an orthonormal basis `bFull` of `T_x M`.
  let bFull_vec : Option (Fin (Module.finrank ℝ V)) → TangentSpace I x
    | none => e_v
    | some i => (bV i : TangentSpace I x)
  have hbFull_orth : Orthonormal ℝ bFull_vec := by
    rw [orthonormal_iff_ite]
    intro a c
    cases a with
    | none =>
      cases c with
      | none => simp [bFull_vec, he_v_norm]
      | some j => simp [bFull_vec, he_v_orth (bV j)]
    | some i =>
      cases c with
      | none => simp [bFull_vec, real_inner_comm, he_v_orth (bV i)]
      | some j =>
        change inner ℝ (bV i) (bV j) = if some i = some j then 1 else 0
        rw [orthonormal_iff_ite.mp bV.orthonormal]
        simp
  have hbFull_card : Fintype.card (Option (Fin (Module.finrank ℝ V))) =
      Module.finrank ℝ (TangentSpace I x) := by
    simp [hdim_V, hdim_T]; omega
  let bFull : OrthonormalBasis (Option (Fin (Module.finrank ℝ V))) ℝ (TangentSpace I x) :=
    OrthonormalBasis.mk hbFull_orth (by
      have hspan : Submodule.span ℝ (Set.range bFull_vec) = ⊤ :=
        Submodule.eq_top_of_finrank_eq
          (by rw [finrank_span_eq_card hbFull_orth.linearIndependent, hbFull_card])
      rw [hspan])
  have hbFull_none : bFull none = e_v := by
    dsimp only [bFull]; rw [OrthonormalBasis.coe_mk]
  have hbFull_some (i : Fin (Module.finrank ℝ V)) : bFull (some i) = (bV i : TangentSpace I x) := by
    dsimp only [bFull]; rw [OrthonormalBasis.coe_mk]
  -- Split `Scal(x)` along `bFull` into the `e_v` terms and the `V × V` terms.
  have hQ_trace : TauCeti.bilinFormTrace Q =
      cov.scalarCurvature x - 2 * cov.ricciTensor x e_v e_v := by
    have hscal := cov.scalarCurvature_eq_sum_inner_curvatureTensor x bFull
    rw [Fintype.sum_option] at hscal
    simp_rw [Fintype.sum_option, hbFull_none, hbFull_some] at hscal
    have hric1 : ∑ k, inner ℝ (bV k : TangentSpace I x)
        (curvature x (bV k : TangentSpace I x) e_v e_v) = cov.ricciTensor x e_v e_v := by
      rw [cov.ricciTensor_eq_sum_inner x bFull e_v e_v, Fintype.sum_option, hbFull_none]
      simp_rw [hbFull_some]
      simp [cov.curvatureTensor_self]
    have hric2 : ∑ j, inner ℝ e_v (curvature x e_v (bV j : TangentSpace I x)
        (bV j : TangentSpace I x)) = cov.ricciTensor x e_v e_v := by
      rw [← hric1]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      -- Pair symmetry: `⟪e_v, R(e_v, bV j)(bV j)⟫ = ⟪bV j, R(bV j, e_v)e_v⟫`.
      calc inner ℝ e_v (curvature x e_v (bV j : TangentSpace I x) (bV j : TangentSpace I x))
          = inner ℝ (curvature x e_v (bV j : TangentSpace I x) (bV j : TangentSpace I x)) e_v :=
            real_inner_comm _ _
        _ = inner ℝ (curvature x (bV j : TangentSpace I x) e_v e_v) (bV j : TangentSpace I x) :=
            hcov.inner_curvatureTensor_swap_pairs ht x e_v (bV j : TangentSpace I x)
              (bV j : TangentSpace I x) e_v
        _ = inner ℝ (bV j : TangentSpace I x)
              (curvature x (bV j : TangentSpace I x) e_v e_v) :=
            real_inner_comm _ _
    have htrQ : TauCeti.bilinFormTrace Q =
        ∑ j, ∑ k, inner ℝ (bV k : TangentSpace I x)
          (curvature x (bV k : TangentSpace I x) (bV j : TangentSpace I x)
            (bV j : TangentSpace I x)) := by
      rw [TauCeti.bilinFormTrace_eq_sum Q bV]
      rfl
    rw [cov.curvatureTensor_self, LinearMap.zero_apply, inner_zero_right, zero_add,
      Finset.sum_add_distrib, hric1, hric2, ← htrQ] at hscal
    linarith
  have hn1 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
    linarith
  have hn2 : (Module.finrank ℝ E : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
    linarith
  -- Compute `orthoAvgSectionalCurvatureAt hcov x v` from `bilinFormTrace Q`.
  have hortho_eq : cov.orthoAvgSectionalCurvatureAt hcov x v =
      (cov.scalarCurvature x - 2 * cov.ricciTensor x e_v e_v) /
        (((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 2)) := by
    rw [orthoAvgSectionalCurvatureAt_def]
    change ∫ w₁ : sphere (0 : V) 1,
        (∫ w₂ : sphere (0 : V) 1,
          cov.sectionalCurvature hcov x (w₁ : TangentSpace I x) (w₂ : TangentSpace I x)
          ∂uniformSphereMeasure V)
        ∂uniformSphereMeasure V = _
    simp_rw [hinner_eq, htr_Bw]
    rw [integral_div, integral_bilinForm_self_uniformSphereMeasure Q, hQ_trace, hdim_V,
      Nat.cast_sub (by omega : 1 ≤ Module.finrank ℝ E), Nat.cast_one,
      show (Module.finrank ℝ E : ℝ) - 1 - 1 = (Module.finrank ℝ E : ℝ) - 2 by ring]
    field_simp [hn1, hn2]
  have hric_ev : cov.ricciTensor x e_v e_v = cov.ricciTensor x v v / ‖v‖ ^ 2 := by
    change cov.ricciTensor x (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) = _
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  rw [hortho_eq, hric_ev, einsteinTensor_apply, real_inner_self_eq_norm_sq]
  field_simp [hn1, hn2, hv2]
  ring

end SphericalAverageTheorems

end CovariantDerivative

/-! ### Section 5: Concrete witnesses on round spheres and `TauCeti.Nil` -/

namespace TauCeti

section SphereWitnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (Module.finrank ℝ E = n + 1)]

local notation "∇S" => CovariantDerivative.leviCivitaConnection (𝓡 n) (sphere (0 : E) 1)

/-- The Einstein tensor of the round unit `n`-sphere equals `-((n - 1)(n - 2) / 2)` times the
round metric. -/
theorem einsteinTensor_sphere (p : sphere (0 : E) 1) (u v : TangentSpace (𝓡 n) p) :
    ∇S.einsteinTensor p u v = -(((n : ℝ) - 1) * ((n : ℝ) - 2) / 2) * inner ℝ u v := by
  rw [CovariantDerivative.einsteinTensor_apply, ricciTensor_sphere, scalarCurvature_sphere]
  ring

/-- On the round `2`-sphere `S²`, the Einstein tensor vanishes identically. -/
theorem einsteinTensor_sphere_two {E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [Fact (Module.finrank ℝ E₂ = 3)] (p : sphere (0 : E₂) 1) :
    (CovariantDerivative.leviCivitaConnection (𝓡 2) (sphere (0 : E₂) 1)).einsteinTensor p = 0 := by
  ext u v
  rw [einsteinTensor_sphere]
  norm_num

/-- On the round `3`-sphere `S³`, the Einstein tensor equals `-innerₗ`. -/
theorem einsteinTensor_sphere_three {E₃ : Type*} [NormedAddCommGroup E₃] [InnerProductSpace ℝ E₃]
    [Fact (Module.finrank ℝ E₃ = 4)] (p : sphere (0 : E₃) 1) :
    (CovariantDerivative.leviCivitaConnection (𝓡 3) (sphere (0 : E₃) 1)).einsteinTensor p =
      -innerₗ (TangentSpace (𝓡 3) p) := by
  ext u v
  rw [einsteinTensor_sphere]
  simp only [LinearMap.neg_apply, innerₗ_apply_apply]
  norm_num

/-- On the round unit `n`-sphere (`n ≥ 2`), the directional average sectional curvature along any
nonzero tangent vector is `1`. -/
theorem avgSectionalCurvatureAt_sphere (hn : 2 ≤ n) (p : sphere (0 : E) 1)
    {v : TangentSpace (𝓡 n) p} (hv : v ≠ 0) :
    ∇S.avgSectionalCurvatureAt (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 n))
      p v = 1 := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  rw [∇S.avgSectionalCurvatureAt_eq_ricciTensor_div
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 n))
      (by rw [finrank_euclideanSpace_fin]; exact hn) p hv,
    ricciTensor_sphere, real_inner_self_eq_norm_sq, finrank_euclideanSpace_fin]
  field_simp [hn1, hv2]

/-- On the round unit `n`-sphere (`n ≥ 2`), the full average sectional curvature is `1`. -/
theorem avgSectionalCurvature_sphere (hn : 2 ≤ n) (p : sphere (0 : E) 1) :
    ∇S.avgSectionalCurvature (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 n))
      p = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [∇S.avgSectionalCurvature_eq_scalarCurvature_div
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 n))
      (by rw [finrank_euclideanSpace_fin]; exact hn) p,
    scalarCurvature_sphere, finrank_euclideanSpace_fin]
  field_simp [hn0, hn1]

/-- On the round unit `n`-sphere (`n ≥ 3`), the orthogonal-complement average sectional curvature
along any nonzero tangent vector is `1`. -/
theorem orthoAvgSectionalCurvatureAt_sphere (hn : 3 ≤ n) (p : sphere (0 : E) 1)
    {v : TangentSpace (𝓡 n) p} (hv : v ≠ 0) :
    ∇S.orthoAvgSectionalCurvatureAt
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 n)) p v = 1 := by
  have hG := ∇S.einsteinTensor_diag_eq_orthoAvgSectionalCurvature
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 n))
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (𝓡 n))
    (by rw [finrank_euclideanSpace_fin]; exact hn) p hv
  rw [einsteinTensor_sphere, real_inner_self_eq_norm_sq, finrank_euclideanSpace_fin] at hG
  have hcoef : -(((n : ℝ) - 1) * ((n : ℝ) - 2) / 2) * ‖v‖ ^ 2 ≠ 0 := by
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have hpos : 0 < ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 := by nlinarith
    exact mul_ne_zero (neg_ne_zero.mpr hpos.ne') hv2.ne'
  have hG' : -(((n : ℝ) - 1) * ((n : ℝ) - 2) / 2) * ‖v‖ ^ 2 * 1 =
      -(((n : ℝ) - 1) * ((n : ℝ) - 2) / 2) * ‖v‖ ^ 2 *
        ∇S.orthoAvgSectionalCurvatureAt
          (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 n)) p v := by
    linarith
  exact (mul_left_cancel₀ hcoef hG').symm

end SphereWitnesses

namespace Nil

local notation "P" => ℝ × ℝ × ℝ
local notation "J" => 𝓘(ℝ, P)
local notation "∇N" => CovariantDerivative.leviCivitaConnection J Nil

private def orthoFrame (p : Nil) : Fin 3 → TangentSpace J p
  | 0 => (tangentSpaceCastModel J p).symm (1, 0, 0)
  | 1 => (tangentSpaceCastModel J p).symm (0, 1, p.x)
  | 2 => (tangentSpaceCastModel J p).symm (0, 0, 1)

private def orthoBasis (p : Nil) : OrthonormalBasis (Fin 3) ℝ (TangentSpace J p) :=
  OrthonormalBasis.mk (v := orthoFrame p)
    (by
      refine orthonormal_iff_ite.mpr fun i j ↦ ?_
      rw [inner_def p (orthoFrame p i) (orthoFrame p j)]
      fin_cases i <;> fin_cases j <;> simp [orthoFrame])
    (by
      rw [top_le_iff]; refine Submodule.eq_top_iff'.mpr fun v ↦ ?_
      set V := tangentSpaceCastModel J p v
      have hv : v = V.1 • orthoFrame p 0 + V.2.1 • orthoFrame p 1 +
          (V.2.2 - p.x * V.2.1) • orthoFrame p 2 := by
        apply (tangentSpaceCastModel J p).injective
        simp only [orthoFrame, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
        exact Prod.ext (by simp [V]) (Prod.ext (by simp [V]) (by simp [V]; ring))
      rw [hv]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)))

private lemma scalarCurvature_nil (p : Nil) : ∇N.scalarCurvature p = -1 / 2 := by
  rw [∇N.scalarCurvature_eq_sum p (orthoBasis p), Fin.sum_univ_three]
  simp only [orthoBasis, OrthonormalBasis.coe_mk, orthoFrame, ricciTensor_eq,
    ContinuousLinearEquiv.apply_symm_apply]
  norm_num

private lemma finrank_model : Module.finrank ℝ P = 3 := by
  simp [Module.finrank_prod, Module.finrank_self]

private lemma norm_and_ne_zero_of_inner_eq_one {p : Nil} {v : TangentSpace J p}
    (h : inner ℝ v v = 1) : ‖v‖ = 1 ∧ v ≠ 0 := by
  have hnorm : ‖v‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg v]
  exact ⟨hnorm, fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm⟩

/-- On Thurston's Heisenberg manifold `Nil`, the Einstein tensor in global coordinates is
`(-dx² - dy² + 3 (dz - x dy)²) / 4`, with eigenvalues `-1/4, -1/4, 3/4`. -/
theorem einsteinTensor_eq (p : Nil) (u v : TangentSpace J p) :
    let a := tangentSpaceCastModel J p u
    let b := tangentSpaceCastModel J p v
    ∇N.einsteinTensor p u v =
      (-a.1 * b.1 - a.2.1 * b.2.1 +
        3 * (a.2.2 - p.x * a.2.1) * (b.2.2 - p.x * b.2.1)) / 4 := by
  simp only [CovariantDerivative.einsteinTensor_apply, ricciTensor_eq, scalarCurvature_nil,
    inner_def]
  ring

/-- On `Nil` (a non-constant-curvature 3-manifold), the full spherical average of sectional
curvature is `-1 / 12` at every point. -/
theorem avgSectionalCurvature_eq (p : Nil) :
    ∇N.avgSectionalCurvature (CovariantDerivative.isMetricCompatible_leviCivitaConnection J) p =
      -1 / 12 := by
  rw [∇N.avgSectionalCurvature_eq_scalarCurvature_div
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection J)
      (by rw [finrank_model]; omega) p,
    scalarCurvature_nil, finrank_model]
  norm_num

/-- On `Nil`, the directional average sectional curvature along the central unit vector `∂_z` is
`1 / 4`. -/
theorem avgSectionalCurvatureAt_central (p : Nil) :
    ∇N.avgSectionalCurvatureAt (CovariantDerivative.isMetricCompatible_leviCivitaConnection J) p
      ((tangentSpaceCastModel J p).symm (0, 0, 1)) = 1 / 4 := by
  set v : TangentSpace J p := (tangentSpaceCastModel J p).symm (0, 0, 1)
  obtain ⟨hv_norm, hv⟩ := norm_and_ne_zero_of_inner_eq_one (v := v) (by rw [inner_def]; simp [v])
  rw [∇N.avgSectionalCurvatureAt_eq_ricciTensor_div
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection J)
      (by rw [finrank_model]; omega) p hv,
    finrank_model, hv_norm, ricciTensor_eq]
  simp [v]
  norm_num

/-- On `Nil`, the directional average sectional curvature along the horizontal unit vector `∂_x` is
`-1 / 4`, illustrating non-constant sectional curvature. -/
theorem avgSectionalCurvatureAt_horizontal (p : Nil) :
    ∇N.avgSectionalCurvatureAt (CovariantDerivative.isMetricCompatible_leviCivitaConnection J) p
      ((tangentSpaceCastModel J p).symm (1, 0, 0)) = -1 / 4 := by
  set v : TangentSpace J p := (tangentSpaceCastModel J p).symm (1, 0, 0)
  obtain ⟨hv_norm, hv⟩ := norm_and_ne_zero_of_inner_eq_one (v := v) (by rw [inner_def]; simp [v])
  rw [∇N.avgSectionalCurvatureAt_eq_ricciTensor_div
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection J)
      (by rw [finrank_model]; omega) p hv,
    finrank_model, hv_norm, ricciTensor_eq]
  simp [v]
  norm_num

/-- On `Nil`, the orthogonal-complement average sectional curvature along the central unit vector
`∂_z` equals `-3 / 4` (the sectional curvature of the horizontal plane `span{∂_x, ∂_y + x ∂_z}`). -/
theorem orthoAvgSectionalCurvatureAt_central (p : Nil) :
    ∇N.orthoAvgSectionalCurvatureAt
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection J) p
      ((tangentSpaceCastModel J p).symm (0, 0, 1)) = -3 / 4 := by
  set v : TangentSpace J p := (tangentSpaceCastModel J p).symm (0, 0, 1)
  obtain ⟨hv_norm, hv⟩ := norm_and_ne_zero_of_inner_eq_one (v := v) (by rw [inner_def]; simp [v])
  have hG := ∇N.einsteinTensor_diag_eq_orthoAvgSectionalCurvature
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection J)
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero J)
    (by rw [finrank_model]) p hv
  rw [einsteinTensor_eq, finrank_model, hv_norm] at hG
  simp [v] at hG
  linarith

end Nil

end TauCeti

