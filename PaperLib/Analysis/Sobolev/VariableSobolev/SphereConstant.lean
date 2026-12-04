/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.MeasureTheory.Constructions.HaarToSphere

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Geometry.Euclidean.Volume.Polar
import TauCeti.MeasureTheory.Integral.Gamma

/-!
# The Bourgain--Brezis--Mironescu spherical constant

For a positive dimension `n` and exponent `p > 0`, the Bourgain--Brezis--Mironescu (BBM)
spherical constant is the normalized directional moment over the unit sphere `S^{n-1} ⊆ ℝ^n`
against `(n - 1)`-dimensional Euclidean Hausdorff measure `μHE[n - 1]`:

`bbmConst n p = p⁻¹ * ∫ ω in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,`
`  |ω (0 : Fin n).rev| ^ p ∂μHE[n - 1]`.

Because `μHE[n - 1].restrict (Metric.sphere 0 1)` is invariant under every linear isometry
equivalence of `EuclideanSpace ℝ (Fin n)`, this integral is independent of the chosen unit vector:
for every `v : EuclideanSpace ℝ (Fin n)` and `0 < p`,

`p⁻¹ * ∫ ω in Metric.sphere 0 1, |⟪v, ω⟫_ℝ| ^ p ∂μHE[n - 1] = bbmConst n p * ‖v‖ ^ p`.

Comparing the Gaussian integral
`∫ x : EuclideanSpace ℝ (Fin n), |x (0 : Fin n).rev| ^ p * exp (-‖x‖ ^ 2)`
computed in Cartesian coordinates via Fubini's theorem against its polar-coordinate evaluation gives
the exact Gamma-function formula:

`bbmConst n p = 2 * π ^ (((n : ℝ) - 1) / 2) * (Γ ((p + 1) / 2) / Γ (((n : ℝ) + p) / 2)) * p⁻¹`.

From this closed form we obtain strict positivity and continuity on `(0, ∞)`, exact benchmark
identities at `p = 2` (`|S^{n-1}| / (2n)`) and `n = 1` (`2 / p`), the rotational invariance and
positivity of spherical caps `sphericalCap e δ`, and a uniform positive lower bound on every compact
interval `[p₀, p₁] ⊆ (0, ∞)`.

## Main declarations

* `PaperLib.MeasureTheory.bbmConst`, `PaperLib.MeasureTheory.bbmConst_def`: definition of the BBM
  spherical constant and its unfolding identity.
* `PaperLib.MeasureTheory.measurePreserving_restrict_sphere_euclideanHausdorffMeasure`,
  `PaperLib.MeasureTheory.map_restrict_sphere_euclideanHausdorffMeasure`: orthogonal invariance of
  `(μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict (Metric.sphere 0 1)`.
* `PaperLib.MeasureTheory.integrableOn_sphere_abs_coord_rpow`,
  `PaperLib.MeasureTheory.setIntegral_sphere_abs_coord_rpow`,
  `PaperLib.MeasureTheory.mul_bbmConst_eq_setIntegral_sphere_abs_coord_rpow`: coordinate symmetry
  and integrability of `|ω i| ^ p` on the unit sphere.
* `PaperLib.MeasureTheory.integrableOn_sphere_abs_inner_rpow`,
  `PaperLib.MeasureTheory.setIntegral_sphere_abs_inner_rpow`,
  `PaperLib.MeasureTheory.setIntegral_sphere_abs_inner_rpow_eq_mul`,
  `PaperLib.MeasureTheory.setLIntegral_sphere_abs_inner_rpow`: directional power moment identities
  on the unit sphere.
* `PaperLib.MeasureTheory.bbmConst_eq_gamma`: exact Gamma-function formula for `bbmConst n p`.
* `PaperLib.MeasureTheory.bbmConst_pos`, `PaperLib.MeasureTheory.bbmConst_nonneg`,
  `PaperLib.MeasureTheory.continuousOn_bbmConst`: positivity and continuity on `(0, ∞)`.
* `PaperLib.MeasureTheory.bbmConst_two`, `PaperLib.MeasureTheory.bbmConst_one`: explicit benchmark
  formulas at `p = 2` and `n = 1`.
* `PaperLib.MeasureTheory.sphericalCap`, `PaperLib.MeasureTheory.sphericalCap_def`,
  `PaperLib.MeasureTheory.mem_sphericalCap`, `PaperLib.MeasureTheory.sphericalCap_measurableSet`,
  `PaperLib.MeasureTheory.sphericalCap_subset_sphere`,
  `PaperLib.MeasureTheory.sphericalCap_measure_pos`,
  `PaperLib.MeasureTheory.sphericalCap_measure_eq`,
  `PaperLib.MeasureTheory.sphericalCap_mul_rpow_le_setLIntegral_sphere_abs_inner_rpow`: spherical
  cap geometry, measure positivity, rotational invariance, and moment lower bound.
* `PaperLib.MeasureTheory.exists_pos_le_bbmConst_Icc`: uniform positive lower bound on compact
  exponent intervals `[p₀, p₁] ⊆ (0, ∞)`.
-/

public section

noncomputable section

open MeasureTheory Measure Metric Set Filter
open scoped ENNReal NNReal InnerProductSpace

namespace PaperLib.MeasureTheory

/-! ### Definition and orthogonal invariance -/

/-- The Bourgain--Brezis--Mironescu spherical constant `K_{n, p}` in dimension `n ≥ 1`, defined as
`p⁻¹` times the integral of `|ω_{n-1}| ^ p` over the unit sphere of `EuclideanSpace ℝ (Fin n)`
with respect to `(n - 1)`-dimensional Euclidean Hausdorff measure. -/
noncomputable def bbmConst (n : ℕ) [NeZero n] (p : ℝ) : ℝ :=
  p⁻¹ * ∫ ω in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    |ω (0 : Fin n).rev| ^ p ∂μHE[n - 1]

/-- Unfolding identity for `PaperLib.MeasureTheory.bbmConst`. -/
theorem bbmConst_def (n : ℕ) [NeZero n] (p : ℝ) :
    bbmConst n p =
      p⁻¹ * ∫ ω in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        |ω (0 : Fin n).rev| ^ p ∂μHE[n - 1] := by
  rfl

/-- Every linear isometry equivalence of `EuclideanSpace ℝ (Fin n)` preserves the Euclidean
Hausdorff measure restricted to the unit sphere. -/
theorem measurePreserving_restrict_sphere_euclideanHausdorffMeasure {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    MeasurePreserving A
      ((μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict (Metric.sphere 0 1))
      ((μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict (Metric.sphere 0 1)) := by
  have hpre : A ⁻¹' Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 = Metric.sphere 0 1 := by
    ext x
    simp
  refine ⟨A.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply A.continuous.measurable hs,
    Measure.restrict_apply' isClosed_sphere.measurableSet,
    Measure.restrict_apply' isClosed_sphere.measurableSet]
  conv_lhs => rw [← hpre, ← Set.preimage_inter]
  rw [A.isometry.euclideanHausdorffMeasure_preimage, A.surjective.range_eq, Set.inter_univ]

/-- Pushing forward the restricted spherical Hausdorff measure by a linear isometry equivalence
leaves it unchanged. -/
@[simp]
theorem map_restrict_sphere_euclideanHausdorffMeasure {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    Measure.map A
      ((μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict (Metric.sphere 0 1)) =
      (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict (Metric.sphere 0 1) :=
  (measurePreserving_restrict_sphere_euclideanHausdorffMeasure A).map_eq

private lemma continuous_abs_inner_rpow {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) {p : ℝ}
    (hp : 0 ≤ p) :
    Continuous (fun ω : EuclideanSpace ℝ (Fin n) ↦ |⟪v, ω⟫_ℝ| ^ p) := by
  rcases hp.eq_or_lt with rfl | hp'
  · simpa using continuous_const
  · exact (continuous_const.inner continuous_id).abs.rpow_const fun _ ↦ Or.inr hp'.le

private lemma finite_euclideanHausdorffMeasure_sphere (n : ℕ) :
    (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))) (Metric.sphere 0 1) < ⊤ := by
  have h := TauCeti.euclideanHausdorffMeasure_sphere_zero_one_eq_ofReal
    (E := EuclideanSpace ℝ (Fin n))
  rw [finrank_euclideanSpace_fin] at h
  rw [h]
  exact ENNReal.ofReal_lt_top

/-! ### Coordinate symmetry and directional power moments -/

/-- For `0 ≤ p` and any coordinate `i : Fin n`, the function `ω ↦ |ω i| ^ p` is integrable on
the unit sphere against `μHE[n - 1]`. -/
theorem integrableOn_sphere_abs_coord_rpow {n : ℕ} (i : Fin n) {p : ℝ}
    (hp : 0 ≤ p) :
    IntegrableOn (fun ω : EuclideanSpace ℝ (Fin n) ↦ |ω i| ^ p) (Metric.sphere 0 1)
      μHE[n - 1] := by
  have hcont : Continuous (fun ω : EuclideanSpace ℝ (Fin n) ↦ |ω i| ^ p) := by
    have heq : (fun ω : EuclideanSpace ℝ (Fin n) ↦ |ω i| ^ p) =
        fun ω ↦ |⟪EuclideanSpace.single i 1, ω⟫_ℝ| ^ p := by
      ext ω
      simp [EuclideanSpace.inner_single_left]
    rw [heq]
    exact continuous_abs_inner_rpow (EuclideanSpace.single i 1) hp
  exact hcont.continuousOn.integrableOn_of_subset_isCompact
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    isClosed_sphere.measurableSet Subset.rfl (finite_euclideanHausdorffMeasure_sphere n).ne

/-- By coordinate permutation invariance of the unit sphere, the integral of `|ω i| ^ p` over the
unit sphere is independent of the coordinate `i : Fin n`. -/
theorem setIntegral_sphere_abs_coord_rpow {n : ℕ} [NeZero n] (i : Fin n) (p : ℝ) :
    ∫ ω in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, |ω i| ^ p ∂μHE[n - 1] =
      ∫ ω in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        |ω (0 : Fin n).rev| ^ p ∂μHE[n - 1] := by
  let e : Equiv.Perm (Fin n) := Equiv.swap i (0 : Fin n).rev
  let A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  have hmp := measurePreserving_restrict_sphere_euclideanHausdorffMeasure A
  rw [← hmp.integral_comp A.toMeasurableEquiv.measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp [A, e, Equiv.piCongrLeft']

/-- For `0 < p` and any coordinate `i : Fin n`, the spherical integral of `|ω i| ^ p` equals
`p * bbmConst n p`. -/
theorem mul_bbmConst_eq_setIntegral_sphere_abs_coord_rpow {n : ℕ} [NeZero n] (i : Fin n)
    {p : ℝ} (hp : 0 < p) :
    ∫ ω in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, |ω i| ^ p ∂μHE[n - 1] =
      p * bbmConst n p := by
  rw [bbmConst_def, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul,
    setIntegral_sphere_abs_coord_rpow]

/-- For `0 ≤ p` and every `v : EuclideanSpace ℝ (Fin n)`, the directional power function
`ω ↦ |⟪v, ω⟫_ℝ| ^ p` is integrable on the unit sphere against `μHE[n - 1]`. -/
theorem integrableOn_sphere_abs_inner_rpow {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n)) {p : ℝ} (hp : 0 ≤ p) :
    IntegrableOn (fun ω : EuclideanSpace ℝ (Fin n) ↦ |⟪v, ω⟫_ℝ| ^ p) (Metric.sphere 0 1)
      μHE[n - 1] :=
  (continuous_abs_inner_rpow v hp).continuousOn.integrableOn_of_subset_isCompact
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    isClosed_sphere.measurableSet Subset.rfl (finite_euclideanHausdorffMeasure_sphere n).ne

/-- **Directional power moment identity on the unit sphere.** For every
`v : EuclideanSpace ℝ (Fin n)` and `0 < p`, the normalized spherical integral of
`|⟪v, ω⟫_ℝ| ^ p` equals `bbmConst n p * ‖v‖ ^ p`. -/
theorem setIntegral_sphere_abs_inner_rpow {n : ℕ} [NeZero n]
    (v : EuclideanSpace ℝ (Fin n)) {p : ℝ} (hp : 0 < p) :
    p⁻¹ * ∫ ω in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        |⟪v, ω⟫_ℝ| ^ p ∂μHE[n - 1] =
      bbmConst n p * ‖v‖ ^ p := by
  by_cases hv : v = 0
  · subst hv
    simp [Real.zero_rpow hp.ne']
  have hvnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let u : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, hvnorm]
  have hvu : v = ‖v‖ • u := by
    simp [u, smul_smul, mul_inv_cancel₀ hvnorm]
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n).rev 1
  have he₀ : ‖e₀‖ = 1 := by
    simp [e₀]
  let A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ℝ ∙ (e₀ - u))ᗮ.reflection
  have hAe₀ : A e₀ = u := Submodule.reflection_sub (he₀.trans hu.symm)
  have hmp := measurePreserving_restrict_sphere_euclideanHausdorffMeasure A
  have hu_int :
      ∫ ω in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, |⟪u, ω⟫_ℝ| ^ p ∂μHE[n - 1] =
        ∫ ω in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          |ω (0 : Fin n).rev| ^ p ∂μHE[n - 1] := by
    rw [← hmp.integral_comp A.toMeasurableEquiv.measurableEmbedding]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    have hinner : ⟪u, A ω⟫_ℝ = ω (0 : Fin n).rev := by
      rw [← hAe₀, A.inner_map_map]
      simp [e₀, EuclideanSpace.inner_single_left]
    dsimp only
    rw [hinner]
  have hscale :
      ∫ ω in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, |⟪v, ω⟫_ℝ| ^ p ∂μHE[n - 1] =
        ‖v‖ ^ p *
          ∫ ω in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, |⟪u, ω⟫_ℝ| ^ p ∂μHE[n - 1] := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    conv_lhs => rw [hvu]
    dsimp only
    rw [real_inner_smul_left, abs_mul, abs_of_nonneg (norm_nonneg v),
      Real.mul_rpow (norm_nonneg v) (abs_nonneg _)]
  rw [hscale, hu_int, bbmConst_def]
  ring

/-- Unnormalized directional power moment identity on the unit sphere. -/
theorem setIntegral_sphere_abs_inner_rpow_eq_mul {n : ℕ} [NeZero n]
    (v : EuclideanSpace ℝ (Fin n)) {p : ℝ} (hp : 0 < p) :
    ∫ ω in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, |⟪v, ω⟫_ℝ| ^ p ∂μHE[n - 1] =
      p * bbmConst n p * ‖v‖ ^ p := by
  have h := congrArg (fun x : ℝ ↦ p * x) (setIntegral_sphere_abs_inner_rpow v hp)
  rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul] at h
  rw [h, mul_assoc]

/-- Lower-integral form of the directional power moment identity on the unit sphere. -/
theorem setLIntegral_sphere_abs_inner_rpow {n : ℕ} [NeZero n]
    (v : EuclideanSpace ℝ (Fin n)) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ENNReal.ofReal (|⟪v, ω⟫_ℝ| ^ p) ∂μHE[n - 1] =
      ENNReal.ofReal (p * bbmConst n p * ‖v‖ ^ p) := by
  have hint := integrableOn_sphere_abs_inner_rpow v hp.le
  have hnn : 0 ≤ᵐ[(μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (Metric.sphere 0 1)] fun ω : EuclideanSpace ℝ (Fin n) ↦ |⟪v, ω⟫_ℝ| ^ p :=
    ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    setIntegral_sphere_abs_inner_rpow_eq_mul v hp]

/-! ### Exact Gamma-function evaluation -/

private lemma abs_last_rpow_mul_exp_neg_norm_sq_toLp {n : ℕ} [NeZero n] (p : ℝ)
    (y : Fin n → ℝ) :
    |(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n)) (0 : Fin n).rev| ^ p *
        Real.exp (-‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ ^ 2) =
      ∏ i : Fin n,
        if i = (0 : Fin n).rev then |y i| ^ p * Real.exp (-y i ^ 2) else Real.exp (-y i ^ 2) := by
  let i₀ : Fin n := (0 : Fin n).rev
  let g : Fin n → ℝ → ℝ := fun i t ↦
    if i = i₀ then |t| ^ p * Real.exp (-t ^ 2) else Real.exp (-t ^ 2)
  rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_neg_distrib, Real.exp_sum]
  have hsep := Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
    (fun i ↦ g i (y i)) (Finset.mem_univ i₀)
  have hsep' := Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
    (fun i ↦ Real.exp (-(y i) ^ 2)) (Finset.mem_univ i₀)
  have herase : ∏ i ∈ Finset.univ.erase i₀, g i (y i) =
      ∏ i ∈ Finset.univ.erase i₀, Real.exp (-(y i) ^ 2) :=
    Finset.prod_congr rfl fun i hi ↦ by simp [g, (Finset.mem_erase.1 hi).1]
  rw [← hsep', ← herase, ← mul_assoc]
  have hleft : |(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n)) i₀| ^ p * Real.exp (-y i₀ ^ 2) =
      g i₀ (y i₀) := by
    simp [g, i₀]
  rw [hleft, hsep]

private lemma integrable_abs_last_rpow_mul_exp_neg_norm_sq {n : ℕ} [NeZero n] {p : ℝ}
    (hp : 0 < p) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      |x (0 : Fin n).rev| ^ p * Real.exp (-‖x‖ ^ 2)) := by
  let i₀ : Fin n := (0 : Fin n).rev
  let g : Fin n → ℝ → ℝ := fun i t ↦
    if i = i₀ then |t| ^ p * Real.exp (-t ^ 2) else Real.exp (-t ^ 2)
  rw [← (PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
  have hcomp :
      ((fun x : EuclideanSpace ℝ (Fin n) ↦ |x i₀| ^ p * Real.exp (-‖x‖ ^ 2)) ∘ WithLp.toLp 2) =
        fun y : Fin n → ℝ ↦ ∏ i : Fin n, g i (y i) :=
    funext fun y ↦ abs_last_rpow_mul_exp_neg_norm_sq_toLp p y
  rw [hcomp]
  refine Integrable.fintype_prod_dep (μ := fun _ ↦ (volume : Measure ℝ)) fun i ↦ ?_
  by_cases hi : i = i₀
  · subst hi
    simp only [g, ↓reduceIte]
    have h2 : Integrable (fun t : ℝ ↦ |t| ^ p * Real.exp (-|t| ^ (2 : ℝ))) :=
      (TauCeti.integrable_abs_rpow_mul_exp_neg_abs_rpow_iff two_pos).2 (by linarith)
    simpa [Real.rpow_two] using h2
  · simp only [g, hi, ↓reduceIte]
    simpa using integrable_exp_neg_mul_sq one_pos

private lemma integral_abs_last_rpow_mul_exp_neg_norm_sq_eq_cartesian {n : ℕ} [NeZero n]
    {p : ℝ} (hp : 0 < p) :
    ∫ x : EuclideanSpace ℝ (Fin n), |x (0 : Fin n).rev| ^ p * Real.exp (-‖x‖ ^ 2) =
      Real.pi ^ (((n : ℝ) - 1) / 2) * Real.Gamma ((p + 1) / 2) := by
  let i₀ : Fin n := (0 : Fin n).rev
  let g : Fin n → ℝ → ℝ := fun i t ↦
    if i = i₀ then |t| ^ p * Real.exp (-t ^ 2) else Real.exp (-t ^ 2)
  rw [← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
  have hcomp :
      (fun y : Fin n → ℝ ↦
          |(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n)) i₀| ^ p *
            Real.exp (-‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ ^ 2)) =
        fun y : Fin n → ℝ ↦ ∏ i : Fin n, g i (y i) :=
    funext fun y ↦ abs_last_rpow_mul_exp_neg_norm_sq_toLp p y
  dsimp only
  rw [hcomp, MeasureTheory.integral_fintype_prod_volume_eq_prod]
  rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin n)) (fun i ↦ ∫ t : ℝ, g i t)
    (Finset.mem_univ i₀)]
  have hi₀ : ∫ t : ℝ, g i₀ t = Real.Gamma ((p + 1) / 2) := by
    simp only [g, ↓reduceIte]
    have h := TauCeti.integral_abs_rpow_mul_exp_neg_abs_rpow two_pos (q := p) (by linarith)
    simpa [Real.rpow_two] using h
  have herase : ∏ i ∈ Finset.univ.erase i₀, ∫ t : ℝ, g i t = Real.pi ^ (((n : ℝ) - 1) / 2) := by
    have hconst : ∀ i ∈ Finset.univ.erase i₀, ∫ t : ℝ, g i t = √Real.pi := by
      intro i hi
      simp only [g, (Finset.mem_erase.1 hi).1, ↓reduceIte]
      simpa using integral_gaussian 1
    rw [Finset.prod_congr rfl hconst, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin,
      Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le,
      Nat.cast_sub (NeZero.pos n), Nat.cast_one]
    congr 1
    ring
  rw [hi₀, herase, mul_comm]

private lemma integral_abs_last_rpow_mul_exp_neg_norm_sq_eq_polar {n : ℕ} [NeZero n]
    {p : ℝ} (hp : 0 < p) :
    ∫ x : EuclideanSpace ℝ (Fin n), |x (0 : Fin n).rev| ^ p * Real.exp (-‖x‖ ^ 2) =
      (2⁻¹ * Real.Gamma (((n : ℝ) + p) / 2)) * (p * bbmConst n p) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact NeZero.pos n)
  rw [TauCeti.integral_eq_integral_Ioi_setIntegral_sphere 0
      (integrable_abs_last_rpow_mul_exp_neg_norm_sq hp),
    finrank_euclideanSpace_fin]
  have hinner : ∀ r ∈ Set.Ioi (0 : ℝ),
      ∫ y in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r,
          |y (0 : Fin n).rev| ^ p * Real.exp (-‖y‖ ^ 2) ∂μHE[n - 1] =
        (r ^ ((n : ℝ) - 1 + p) * Real.exp (-r ^ 2)) * (p * bbmConst n p) := by
    intro r (hr : 0 < r)
    rw [TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one (n - 1) 0 hr,
      smul_eq_mul]
    have hω :
        ∫ ω in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            |(0 + r • ω) (0 : Fin n).rev| ^ p * Real.exp (-‖0 + r • ω‖ ^ 2) ∂μHE[n - 1] =
          (r ^ p * Real.exp (-r ^ 2)) * (p * bbmConst n p) := by
      rw [← mul_bbmConst_eq_setIntegral_sphere_abs_coord_rpow (0 : Fin n).rev hp,
        ← integral_const_mul]
      refine setIntegral_congr_fun isClosed_sphere.measurableSet fun ω hω ↦ ?_
      have hnorm : ‖ω‖ = 1 := mem_sphere_zero_iff_norm.1 hω
      simp only [zero_add, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr,
        Real.mul_rpow hr.le (abs_nonneg _), norm_smul, Real.norm_of_nonneg hr.le, hnorm, mul_one]
      ring
    rw [hω, ← Real.rpow_natCast r (n - 1), Nat.cast_sub (NeZero.pos n), Nat.cast_one]
    calc r ^ ((n : ℝ) - 1) * (r ^ p * Real.exp (-r ^ 2) * (p * bbmConst n p))
        = (r ^ ((n : ℝ) - 1) * r ^ p) * Real.exp (-r ^ 2) * (p * bbmConst n p) := by ring
      _ = (r ^ ((n : ℝ) - 1 + p) * Real.exp (-r ^ 2)) * (p * bbmConst n p) := by
          rw [← Real.rpow_add hr]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_mul_const]
  have hrad :
      ∫ r in Set.Ioi (0 : ℝ), r ^ ((n : ℝ) - 1 + p) * Real.exp (-r ^ 2) =
        2⁻¹ * Real.Gamma (((n : ℝ) + p) / 2) := by
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
    have hq : (-1 : ℝ) < (n : ℝ) - 1 + p := by linarith
    have h := integral_rpow_mul_exp_neg_rpow two_pos hq
    simp_rw [Real.rpow_two] at h
    rw [h]
    ring_nf
  rw [hrad]

/-- **Gamma-function formula for the BBM spherical constant.** For every `n ≥ 1` and `p > 0`,
`bbmConst n p = 2 * π ^ ((n - 1) / 2) * (Γ ((p + 1) / 2) / Γ ((n + p) / 2)) * p⁻¹`. -/
theorem bbmConst_eq_gamma (n : ℕ) [NeZero n] {p : ℝ} (hp : 0 < p) :
    bbmConst n p =
      2 * Real.pi ^ (((n : ℝ) - 1) / 2) *
          (Real.Gamma ((p + 1) / 2) / Real.Gamma (((n : ℝ) + p) / 2)) *
        p⁻¹ := by
  have heq :=
    (integral_abs_last_rpow_mul_exp_neg_norm_sq_eq_cartesian (n := n) hp).symm.trans
      (integral_abs_last_rpow_mul_exp_neg_norm_sq_eq_polar (n := n) hp)
  have hnp : 0 < ((n : ℝ) + p) / 2 := by
    have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
    positivity
  have hΓ : Real.Gamma (((n : ℝ) + p) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hnp).ne'
  have hp0 : p ≠ 0 := hp.ne'
  field_simp at heq ⊢
  linarith

/-! ### Positivity and continuity -/

/-- For every `n ≥ 1` and `p > 0`, `bbmConst n p` is strictly positive. -/
theorem bbmConst_pos (n : ℕ) [NeZero n] {p : ℝ} (hp : 0 < p) : 0 < bbmConst n p := by
  rw [bbmConst_eq_gamma n hp]
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  positivity

/-- For every `n ≥ 1` and `0 ≤ p`, `bbmConst n p` is nonnegative. -/
theorem bbmConst_nonneg (n : ℕ) [NeZero n] {p : ℝ} (hp : 0 ≤ p) : 0 ≤ bbmConst n p := by
  rcases hp.eq_or_lt with rfl | hp'
  · simp [bbmConst_def]
  · exact (bbmConst_pos n hp').le

/-- The map `p ↦ bbmConst n p` is continuous on `(0, ∞)`. -/
theorem continuousOn_bbmConst (n : ℕ) [NeZero n] :
    ContinuousOn (bbmConst n) (Set.Ioi 0) := by
  have hformula :
      ContinuousOn
        (fun p : ℝ ↦
          2 * Real.pi ^ (((n : ℝ) - 1) / 2) *
              (Real.Gamma ((p + 1) / 2) / Real.Gamma (((n : ℝ) + p) / 2)) *
            p⁻¹)
        (Set.Ioi 0) := by
    refine ((continuousOn_const.mul ?_).mul (continuousOn_id.inv₀ fun p hp ↦ ne_of_gt hp))
    refine ContinuousOn.div ?_ ?_ fun p (hp : 0 < p) ↦ ?_
    · exact Real.differentiableOn_Gamma_Ioi.continuousOn.comp
        ((continuousOn_id.add continuousOn_const).div_const 2)
        fun p (hp : 0 < p) ↦ Set.mem_Ioi.2 (by positivity)
    · exact Real.differentiableOn_Gamma_Ioi.continuousOn.comp
        ((continuousOn_const.add continuousOn_id).div_const 2)
        fun p (hp : 0 < p) ↦ by
          have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
          exact Set.mem_Ioi.2 (by positivity)
    · have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
      exact (Real.Gamma_pos_of_pos (by positivity)).ne'
  exact hformula.congr fun p hp ↦ bbmConst_eq_gamma n hp

/-! ### Explicit benchmarks -/

/-- At `p = 2`, the BBM spherical constant is `|S^{n-1}| / (2n)`. -/
theorem bbmConst_two (n : ℕ) [NeZero n] :
    bbmConst n 2 = TauCeti.roundSphereVolume (n - 1) / (2 * n) := by
  have hsum :
      ∑ i : Fin n,
          ∫ ω in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, |ω i| ^ (2 : ℝ) ∂μHE[n - 1] =
        (n : ℝ) * (2 * bbmConst n 2) := by
    have hterm : ∀ i : Fin n,
        ∫ ω in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, |ω i| ^ (2 : ℝ) ∂μHE[n - 1] =
          2 * bbmConst n 2 := fun i ↦ mul_bbmConst_eq_setIntegral_sphere_abs_coord_rpow i two_pos
    simp_rw [hterm]
    simp
  have hmeas :
      (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))) (Metric.sphere 0 1) =
        ENNReal.ofReal (TauCeti.roundSphereVolume (n - 1)) := by
    have h := TauCeti.euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume
      (n := n - 1) (E := EuclideanSpace ℝ (Fin n))
      (by rw [finrank_euclideanSpace_fin]; exact (Nat.sub_add_cancel (NeZero.pos n)).symm)
    simpa using h
  have hint :
      ∑ i : Fin n,
          ∫ ω in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, |ω i| ^ (2 : ℝ) ∂μHE[n - 1] =
        TauCeti.roundSphereVolume (n - 1) := by
    rw [← integral_finsetSum _ fun i _ ↦ integrableOn_sphere_abs_coord_rpow i (by norm_num)]
    have hconst :
        ∫ ω in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            ∑ i : Fin n, |ω i| ^ (2 : ℝ) ∂μHE[n - 1] =
          ∫ _ω in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (1 : ℝ) ∂μHE[n - 1] := by
      refine setIntegral_congr_fun isClosed_sphere.measurableSet fun ω hω ↦ ?_
      have hnorm : ‖ω‖ = 1 := mem_sphere_zero_iff_norm.1 hω
      simp_rw [Real.rpow_two, sq_abs]
      rw [← EuclideanSpace.real_norm_sq_eq, hnorm, one_pow]
    rw [hconst, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, hmeas,
      ENNReal.toReal_ofReal (TauCeti.roundSphereVolume_pos (n - 1)).le]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  field_simp
  linarith [hsum.symm.trans hint]

/-- In dimension `n = 1`, `bbmConst 1 p = 2 / p` for every `p > 0`. -/
theorem bbmConst_one {p : ℝ} (hp : 0 < p) : bbmConst 1 p = 2 / p := by
  rw [bbmConst_eq_gamma 1 hp]
  have hΓ : Real.Gamma ((1 + p) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [Nat.cast_one, sub_self, zero_div, Real.rpow_zero, mul_one, add_comm p 1, div_self hΓ,
    mul_one, div_eq_mul_inv]

/-! ### Spherical caps and uniform lower bounds -/

/-- The symmetric spherical cap of threshold `δ` around `e`:
`{ω ∈ sphere 0 1 | δ ≤ |⟪e, ω⟫_ℝ|}`. -/
def sphericalCap {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {ω | ω ∈ Metric.sphere 0 1 ∧ δ ≤ |⟪e, ω⟫_ℝ|}

/-- Unfolding identity for `PaperLib.MeasureTheory.sphericalCap`. -/
theorem sphericalCap_def {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    sphericalCap e δ = {ω | ω ∈ Metric.sphere 0 1 ∧ δ ≤ |⟪e, ω⟫_ℝ|} := by
  rfl

/-- Membership characterization for `PaperLib.MeasureTheory.sphericalCap`. -/
@[simp, grind =]
theorem mem_sphericalCap {n : ℕ} {e ω : EuclideanSpace ℝ (Fin n)} {δ : ℝ} :
    ω ∈ sphericalCap e δ ↔ ω ∈ Metric.sphere 0 1 ∧ δ ≤ |⟪e, ω⟫_ℝ| :=
  Iff.rfl

/-- Every spherical cap is contained in the unit sphere. -/
theorem sphericalCap_subset_sphere {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    sphericalCap e δ ⊆ Metric.sphere 0 1 :=
  fun _ hω ↦ hω.1

/-- Every spherical cap is a measurable (in fact closed) subset of `EuclideanSpace ℝ (Fin n)`. -/
theorem sphericalCap_measurableSet {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    MeasurableSet (sphericalCap e δ) := by
  rw [sphericalCap_def, Set.ofPred_and]
  exact isClosed_sphere.measurableSet.inter
    (measurableSet_le measurable_const (continuous_const.inner continuous_id).abs.measurable)

/-- For any unit vector `e` and `δ < 1`, the spherical cap `sphericalCap e δ` has strictly
positive `(n - 1)`-dimensional Euclidean Hausdorff measure. -/
theorem sphericalCap_measure_pos {n : ℕ}
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) {δ : ℝ} (hδ : δ < 1) :
    0 < μHE[n - 1] (sphericalCap e δ) := by
  have hsub : sphericalCap e δ ⊆ Metric.sphere 0 1 := sphericalCap_subset_sphere e δ
  have hrest :
      (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict (Metric.sphere 0 1)
          (sphericalCap e δ) =
        μHE[n - 1] (sphericalCap e δ) := by
    rw [Measure.restrict_apply' isClosed_sphere.measurableSet, Set.inter_eq_left.mpr hsub]
  rw [← hrest,
    show n - 1 = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1 by
      rw [finrank_euclideanSpace_fin],
    TauCeti.euclideanHausdorffMeasure_restrict_sphere,
    Measure.map_apply measurable_subtype_coe (sphericalCap_measurableSet e δ)]
  let U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    {ω | δ < |⟪e, (ω : EuclideanSpace ℝ (Fin n))⟫_ℝ|}
  have hUopen : IsOpen U :=
    isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val).abs
  have hemem : (⟨e, mem_sphere_zero_iff_norm.2 he⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∈ U := by
    simpa [U, real_inner_self_eq_norm_sq, he] using hδ
  have hUsub : U ⊆ Subtype.val ⁻¹' sphericalCap e δ := fun ω hω ↦
    ⟨ω.2, le_of_lt hω⟩
  exact (hUopen.measure_pos _ ⟨_, hemem⟩).trans_le (measure_mono hUsub)

/-- The `(n - 1)`-dimensional Euclidean Hausdorff measure of `sphericalCap e δ` is independent
of the unit vector `e`. -/
theorem sphericalCap_measure_eq {n : ℕ}
    {e₁ e₂ : EuclideanSpace ℝ (Fin n)} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (δ : ℝ) :
    μHE[n - 1] (sphericalCap e₁ δ) = μHE[n - 1] (sphericalCap e₂ δ) := by
  let A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ℝ ∙ (e₁ - e₂))ᗮ.reflection
  have hAe₁ : A e₁ = e₂ := Submodule.reflection_sub (he₁.trans he₂.symm)
  have himg : A '' sphericalCap e₁ δ = sphericalCap e₂ δ := by
    ext ω
    constructor
    · rintro ⟨ω₀, hω₀, rfl⟩
      refine ⟨by simpa [mem_sphere_zero_iff_norm, A.norm_map] using hω₀.1, ?_⟩
      rw [← hAe₁, A.inner_map_map]
      exact hω₀.2
    · intro hω
      refine ⟨A.symm ω, ⟨by simpa [mem_sphere_zero_iff_norm, A.symm.norm_map] using hω.1, ?_⟩,
        A.apply_symm_apply ω⟩
      have hinner : ⟪e₁, A.symm ω⟫_ℝ = ⟪e₂, ω⟫_ℝ := by
        calc ⟪e₁, A.symm ω⟫_ℝ = ⟪A e₁, A (A.symm ω)⟫_ℝ := (A.inner_map_map _ _).symm
          _ = ⟪e₂, ω⟫_ℝ := by rw [hAe₁, A.apply_symm_apply]
      rw [hinner]
      exact hω.2
  rw [← himg, A.isometry.euclideanHausdorffMeasure_image]

/-- Pointwise spherical cap lower bound for the directional moment integral. -/
theorem sphericalCap_mul_rpow_le_setLIntegral_sphere_abs_inner_rpow {n : ℕ}
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (v : EuclideanSpace ℝ (Fin n))
    {δ p : ℝ} (hδ : 0 ≤ δ) (hp : 0 < p) :
    μHE[n - 1] (sphericalCap e δ) * ENNReal.ofReal (δ ^ p * ‖v‖ ^ p) ≤
      ∫⁻ ω in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ENNReal.ofReal (|⟪v, ω⟫_ℝ| ^ p) ∂μHE[n - 1] := by
  by_cases hv : v = 0
  · subst hv
    simp [Real.zero_rpow hp.ne']
  have hvnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let u : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, hvnorm]
  rw [sphericalCap_measure_eq he hu δ]
  have hconst :
      μHE[n - 1] (sphericalCap u δ) * ENNReal.ofReal (δ ^ p * ‖v‖ ^ p) =
        ∫⁻ _ω in sphericalCap u δ, ENNReal.ofReal (δ ^ p * ‖v‖ ^ p) ∂μHE[n - 1] := by
    rw [setLIntegral_const, mul_comm]
  rw [hconst]
  refine le_trans ?_ (lintegral_mono_set (sphericalCap_subset_sphere u δ))
  refine setLIntegral_mono' (sphericalCap_measurableSet u δ) fun ω hω ↦ ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have hvu : v = ‖v‖ • u := by
    simp [u, smul_smul, mul_inv_cancel₀ hvnorm]
  have hle : δ * ‖v‖ ≤ |⟪v, ω⟫_ℝ| := by
    conv_rhs => rw [hvu]
    rw [real_inner_smul_left, abs_mul, abs_of_nonneg (norm_nonneg v), mul_comm ‖v‖]
    exact mul_le_mul_of_nonneg_right hω.2 (norm_nonneg v)
  rw [← Real.mul_rpow hδ (norm_nonneg v)]
  exact Real.rpow_le_rpow (mul_nonneg hδ (norm_nonneg v)) hle hp.le

/-- **Uniform positive lower bound on compact exponent intervals.** For every `0 < p₀ ≤ p₁`,
there exists `c > 0` such that `c ≤ bbmConst n p` for all `p ∈ Set.Icc p₀ p₁`. -/
theorem exists_pos_le_bbmConst_Icc (n : ℕ) [NeZero n] {p₀ p₁ : ℝ}
    (hp₀ : 0 < p₀) (hp₀₁ : p₀ ≤ p₁) :
    ∃ c > 0, ∀ p ∈ Set.Icc p₀ p₁, c ≤ bbmConst n p := by
  have hsub : Set.Icc p₀ p₁ ⊆ Set.Ioi 0 := fun p hp ↦ lt_of_lt_of_le hp₀ hp.1
  obtain ⟨pₘ, hpₘ, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hp₀₁) ((continuousOn_bbmConst n).mono hsub)
  exact ⟨bbmConst n pₘ, bbmConst_pos n (hsub hpₘ), fun p hp ↦ hmin hp⟩

end PaperLib.MeasureTheory
