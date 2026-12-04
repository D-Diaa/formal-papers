module

public import PaperLib.Geometry.Convex.Polar
public import PaperLib.Geometry.Symmetrization.Basic

import PaperLib.Geometry.Symmetrization.DenseRounding
import PaperLib.MeasureTheory.Integral.MultiplicativePrekopa
import PaperLib.Probability.GaussianCorrelation.Anderson
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Gaussian Blaschke–Santaló Inequality and Polar Steiner Symmetrization

This module establishes the Gaussian Blaschke–Santaló inequality and polar Steiner symmetrization
on finite-dimensional real inner product spaces:

1. **Product decomposition of `stdGaussian E` along a unit vector**:
   under the orthogonal splitting `((ℝ ∙ e)ᗮ × ℝ) ≃L[ℝ] E`, the standard Gaussian measure
   `stdGaussian E` is the pushforward of `(stdGaussian (ℝ ∙ e)ᗮ).prod (gaussianReal 0 1)`,
   yielding Fubini slicing formulas along parallel lines and orthogonal hyperplanes, as well as the
   fiber integral for Steiner symmetrals.
2. **Direct and polar Steiner monotonicity of `stdGaussian`**:
   the direct Steiner inequality (`ProbabilityTheory.stdGaussian_le_steinerSymmetral`) via 1D
   Anderson's inequality (`ProbabilityTheory.gaussianReal_vadd_le_of_convex_symmetric`), and the
   Meyer–Pajor polar fiber lemma
   (`InnerProductSpace.half_smul_add_neg_hyperplaneSection_oneSidedPolar_subset`) plus polar Steiner
   inequality (`ProbabilityTheory.stdGaussian_smul_oneSidedPolar_le_steinerSymmetral`) via midpoint
   characterization of Steiner symmetrization and Prékopa–Leindler on `(ℝ ∙ e)ᗮ`.
3. **Radial ball continuity and radial ball Gaussian Santaló inequality**:
   continuity of `r ↦ stdGaussian E (Metric.closedBall 0 r)` and the radial log-concavity bound
   via polar coordinates, exponential substitution, and log-concavity of cumulative integrals.
4. **Gaussian Blaschke–Santaló inequality**:
   for compact origin-symmetric convex bodies via dense iterated Steiner rounding, and for
   arbitrary centrally symmetric convex sets `L : Set E` without compactness, boundedness,
   measurability, or interior assumptions.
5. **Equality and strict inequality cases**:
   exact equality on the unit closed ball and strict inequality on `[-2, 2] ⊆ ℝ`.

## Main declarations

- `ProbabilityTheory.stdGaussian_real_eq_gaussianReal`,
  `ProbabilityTheory.measurePreserving_id_gaussianReal_stdGaussian`,
  `ProbabilityTheory.measurePreserving_orthogonalLineEquiv_stdGaussian`,
  `ProbabilityTheory.stdGaussian_eq_map_orthogonalLineEquiv`,
  `ProbabilityTheory.stdGaussian_apply_eq_lintegral_orthogonalLine`,
  `ProbabilityTheory.stdGaussian_apply_eq_lintegral_hyperplaneSection`,
  `ProbabilityTheory.stdGaussian_steinerSymmetral_eq_lintegral`
- `ConvexBody.isOriginSymmetric_steinerSymmetral`,
  `ConvexBody.isOriginSymmetric_iteratedSteinerSymmetral`,
  `ConvexBody.mem_interior_zero_steinerSymmetral`,
  `ConvexBody.mem_interior_zero_iteratedSteinerSymmetral`,
  `ProbabilityTheory.stdGaussian_le_steinerSymmetral`,
  `ProbabilityTheory.stdGaussian_smul_le_smul_steinerSymmetral`,
  `ProbabilityTheory.stdGaussian_smul_le_smul_iteratedSteinerSymmetral`,
  `InnerProductSpace.half_smul_add_neg_hyperplaneSection_oneSidedPolar_subset`,
  `ProbabilityTheory.stdGaussian_hyperplaneSection_oneSidedPolar_le_steinerSymmetral`,
  `ProbabilityTheory.stdGaussian_smul_oneSidedPolar_le_steinerSymmetral`,
  `ProbabilityTheory.stdGaussian_oneSidedPolar_le_steinerSymmetral`,
  `ProbabilityTheory.stdGaussian_smul_polarBody_le_steinerSymmetral`,
  `ProbabilityTheory.stdGaussian_smul_oneSidedPolar_le_iteratedSteinerSymmetral`
- `ProbabilityTheory.stdGaussian_sphere_eq_zero`,
  `ProbabilityTheory.monotone_stdGaussian_closedBall`,
  `ProbabilityTheory.continuous_stdGaussian_real_closedBall`,
  `ProbabilityTheory.continuous_stdGaussian_closedBall`,
  `ProbabilityTheory.continuousOn_stdGaussian_closedBall_Ici`,
  `ProbabilityTheory.continuousAt_stdGaussian_closedBall_of_pos`,
  `ProbabilityTheory.stdGaussian_closedBall_mul_div_le_sq`,
  `ProbabilityTheory.stdGaussian_real_closedBall_mul_div_le_sq`
- `ConvexBody.closedBall_sandwich_of_dist_closedBall_lt`,
  `ProbabilityTheory.stdGaussian_smul_mul_polarBody_le`,
  `ProbabilityTheory.stdGaussian_mul_polarBody_le`,
  `ProbabilityTheory.stdGaussian_smul_mul_oneSidedPolar_le_of_convex_symmetric`,
  `ProbabilityTheory.stdGaussian_smul_mul_oneSidedPolar_le_smul_unitBall`,
  `ProbabilityTheory.stdGaussian_real_smul_mul_oneSidedPolar_le_of_convex_symmetric`,
  `ProbabilityTheory.stdGaussian_mul_oneSidedPolar_le_of_convex_symmetric`,
  `ProbabilityTheory.stdGaussian_real_mul_oneSidedPolar_le_of_convex_symmetric`
- `ProbabilityTheory.gaussianSantalo_closedBall_equality_witness`,
  `ProbabilityTheory.gaussianSantalo_real_strict_witness`
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Real RealInnerProductSpace Topology

/-! ### 1. Product Decomposition of `stdGaussian E` Along a Unit Vector -/

namespace ProbabilityTheory

section OrthogonalDecomposition

private lemma two_pi_rpow_neg_half :
    (2 * π) ^ (-(1 : ℝ) / 2) = (√(2 * π))⁻¹ := by
  have h2pi : 0 ≤ 2 * π := by positivity
  rw [neg_div, Real.rpow_neg h2pi, Real.sqrt_eq_rpow]

/-- The one-dimensional standard Gaussian `stdGaussian ℝ` coincides with `gaussianReal 0 1`. -/
theorem stdGaussian_real_eq_gaussianReal : stdGaussian ℝ = gaussianReal 0 1 := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm ℝ,
    gaussianReal_of_var_ne_zero 0 one_ne_zero]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  rw [gaussianPDF_def]
  dsimp only
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, Module.finrank_self,
    Nat.cast_one, Real.norm_eq_abs, sq_abs, two_pi_rpow_neg_half, neg_div]

/-- The identity map is measure-preserving between `gaussianReal 0 1` and `stdGaussian ℝ`. -/
theorem measurePreserving_id_gaussianReal_stdGaussian :
    MeasurePreserving id (gaussianReal 0 1) (stdGaussian ℝ) :=
  ⟨measurable_id, by simpa only [Measure.map_id] using stdGaussian_real_eq_gaussianReal.symm⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma finrank_orthogonal_singleton_add_one {e : E} (he : ‖e‖ = 1) :
    Module.finrank ℝ (ℝ ∙ e)ᗮ + 1 = Module.finrank ℝ E := by
  have he_ne : e ≠ 0 := fun h ↦ by simp [h] at he
  have h1 : Module.finrank ℝ (ℝ ∙ e) = 1 := finrank_span_singleton he_ne
  have hadd := (ℝ ∙ e).finrank_add_finrank_orthogonal
  linarith

variable [MeasurableSpace E] [BorelSpace E]

/-- The orthogonal line splitting along a unit vector `e` is measure-preserving from
`(stdGaussian (ℝ ∙ e)ᗮ).prod (gaussianReal 0 1)` to `stdGaussian E`. -/
theorem measurePreserving_orthogonalLineEquiv_stdGaussian (e : E) (he : ‖e‖ = 1) :
    MeasurePreserving (TauCeti.orthogonalLineEquiv e he)
      ((stdGaussian (ℝ ∙ e)ᗮ).prod (gaussianReal 0 1)) (stdGaussian E) := by
  let L := TauCeti.orthogonalLineEquiv e he
  let Le : ((ℝ ∙ e)ᗮ × ℝ) ≃ᵐ E := L.toHomeomorph.toMeasurableEquiv
  have hmp_vol : MeasurePreserving Le (volume.prod volume) volume :=
    TauCeti.measurePreserving_orthogonalLineEquiv e he
  let d₁ : ℕ := Module.finrank ℝ (ℝ ∙ e)ᗮ
  let f₁ : (ℝ ∙ e)ᗮ → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal ((2 * π) ^ (-(d₁ : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 2))
  let f₂ : ℝ → ℝ≥0∞ := gaussianPDF 0 1
  have hf₁ : Measurable f₁ := by fun_prop
  have hf₂ : Measurable f₂ := measurable_gaussianPDF 0 1
  have hprod :
      (stdGaussian (ℝ ∙ e)ᗮ).prod (gaussianReal 0 1) =
        (volume.prod volume).withDensity fun p : (ℝ ∙ e)ᗮ × ℝ ↦ f₁ p.1 * f₂ p.2 := by
    rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm (ℝ ∙ e)ᗮ,
      gaussianReal_of_var_ne_zero 0 one_ne_zero, MeasureTheory.prod_withDensity hf₁ hf₂]
  have hmap :
      ((stdGaussian (ℝ ∙ e)ᗮ).prod (gaussianReal 0 1)).map L = stdGaussian E := by
    change ((stdGaussian (ℝ ∙ e)ᗮ).prod (gaussianReal 0 1)).map Le = stdGaussian E
    rw [hprod, MeasurableEquiv.map_withDensity, hmp_vol.map_eq,
      TauCeti.Probability.stdGaussian_eq_withDensity_norm E]
    refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [Function.comp_apply, f₁, f₂]
    set p : (ℝ ∙ e)ᗮ × ℝ := Le.symm x
    have hx : x = (p.1 : E) + p.2 • e := by
      have h1 : Le p = x := Le.apply_symm_apply x
      change L (p.1, p.2) = x at h1
      rw [TauCeti.orthogonalLineEquiv_apply] at h1
      exact h1.symm
    have hnorm : ‖x‖ ^ 2 = ‖p.1‖ ^ 2 + p.2 ^ 2 := by
      rw [hx, TauCeti.norm_add_smul_sq e he p.1 p.2]
    have hdim : (Module.finrank ℝ E : ℝ) = (d₁ : ℝ) + 1 := by
      exact_mod_cast (finrank_orthogonal_singleton_add_one he).symm
    rw [gaussianPDF_def]
    dsimp only
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, ← two_pi_rpow_neg_half,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h2pi : (0 : ℝ) < 2 * π := by positivity
    calc (2 * π) ^ (-(d₁ : ℝ) / 2) * Real.exp (-‖p.1‖ ^ 2 / 2) *
          ((2 * π) ^ (-(1 : ℝ) / 2) * Real.exp (-(p.2 ^ 2 / 2)))
        = ((2 * π) ^ (-(d₁ : ℝ) / 2) * (2 * π) ^ (-(1 : ℝ) / 2)) *
            (Real.exp (-‖p.1‖ ^ 2 / 2) * Real.exp (-(p.2 ^ 2 / 2))) := by ring
      _ = (2 * π) ^ (-(d₁ : ℝ) / 2 + -(1 : ℝ) / 2) *
            Real.exp (-‖p.1‖ ^ 2 / 2 + -(p.2 ^ 2 / 2)) := by
          rw [← Real.rpow_add h2pi, ← Real.exp_add]
      _ = (2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) := by
          rw [hnorm, hdim]; congr 2 <;> ring
  exact ⟨L.continuous.measurable, hmap⟩

/-- `stdGaussian E` equals the pushforward of `(stdGaussian (ℝ ∙ e)ᗮ).prod (gaussianReal 0 1)`
along the orthogonal line splitting associated with a unit vector `e`. -/
theorem stdGaussian_eq_map_orthogonalLineEquiv (e : E) (he : ‖e‖ = 1) :
    stdGaussian E =
      ((stdGaussian (ℝ ∙ e)ᗮ).prod (gaussianReal 0 1)).map (TauCeti.orthogonalLineEquiv e he) :=
  (measurePreserving_orthogonalLineEquiv_stdGaussian e he).map_eq.symm

/-- Line-fiber slicing formula for `stdGaussian E` along a unit vector `e`. -/
theorem stdGaussian_apply_eq_lintegral_orthogonalLine (e : E) (he : ‖e‖ = 1)
    {A : Set E} (hA : MeasurableSet A) :
    stdGaussian E A =
      ∫⁻ y : (ℝ ∙ e)ᗮ, gaussianReal 0 1 {t : ℝ | (y : E) + t • e ∈ A} ∂stdGaussian (ℝ ∙ e)ᗮ := by
  have hmp := measurePreserving_orthogonalLineEquiv_stdGaussian e he
  have hpre : MeasurableSet (TauCeti.orthogonalLineEquiv e he ⁻¹' A) :=
    hA.preimage (TauCeti.orthogonalLineEquiv e he).continuous.measurable
  rw [← hmp.measure_preimage hA.nullMeasurableSet, Measure.prod_apply hpre]
  refine lintegral_congr fun y ↦ ?_
  congr 1 with t
  simp [TauCeti.orthogonalLineEquiv_apply]

/-- Hyperplane-section slicing formula for `stdGaussian E` along a unit vector `e`. -/
theorem stdGaussian_apply_eq_lintegral_hyperplaneSection (e : E) (he : ‖e‖ = 1)
    {A : Set E} (hA : MeasurableSet A) :
    stdGaussian E A =
      ∫⁻ s : ℝ, stdGaussian (ℝ ∙ e)ᗮ {w : (ℝ ∙ e)ᗮ | (w : E) + s • e ∈ A} ∂gaussianReal 0 1 := by
  have hmp := measurePreserving_orthogonalLineEquiv_stdGaussian e he
  have hpre : MeasurableSet (TauCeti.orthogonalLineEquiv e he ⁻¹' A) :=
    hA.preimage (TauCeti.orthogonalLineEquiv e he).continuous.measurable
  rw [← hmp.measure_preimage hA.nullMeasurableSet, Measure.prod_apply_symm hpre]
  refine lintegral_congr fun s ↦ ?_
  congr 1 with w
  simp [TauCeti.orthogonalLineEquiv_apply]

/-- Integral formula for `stdGaussian E (K.steinerSymmetral e : Set E)` along a unit vector `e`. -/
theorem stdGaussian_steinerSymmetral_eq_lintegral (e : E) (he : ‖e‖ = 1) (K : ConvexBody E) :
    stdGaussian E (K.steinerSymmetral e : Set E) =
      ∫⁻ y : (ℝ ∙ e)ᗮ, gaussianReal 0 1 {t : ℝ | (y : E) + t • e ∈ K.steinerSymmetral e}
        ∂stdGaussian (ℝ ∙ e)ᗮ :=
  stdGaussian_apply_eq_lintegral_orthogonalLine e he (K.steinerSymmetral e).isClosed.measurableSet

end OrthogonalDecomposition

end ProbabilityTheory

/-! ### 2. Direct and Polar Steiner Monotonicity of `stdGaussian` -/

namespace ConvexBody

section SymmetryAndInterior

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Steiner symmetrization preserves central symmetry about the origin. -/
theorem isOriginSymmetric_steinerSymmetral {K : ConvexBody E}
    (hK : ∀ x ∈ K, -x ∈ K) (u : E) :
    ∀ x ∈ K.steinerSymmetral u, -x ∈ K.steinerSymmetral u := by
  by_cases hu : u = 0
  · simpa [hu] using hK
  · intro x hx
    rw [← SetLike.mem_coe, coe_steinerSymmetral,
      Set.mem_steinerSymmetral_iff_midpoint hu K.isCompact K.convex] at hx ⊢
    obtain ⟨x₁, hx₁, x₂, hx₂, hproj, rfl⟩ := hx
    refine ⟨-x₁, hK x₁ hx₁, -x₂, hK x₂ hx₂, by simp only [map_neg, hproj], ?_⟩
    rw [map_neg, ← smul_neg, neg_add]

/-- Iterated Steiner symmetrization preserves central symmetry about the origin. -/
theorem isOriginSymmetric_iteratedSteinerSymmetral {K : ConvexBody E}
    (hK : ∀ x ∈ K, -x ∈ K) (u : ℕ → E) (n : ℕ) :
    ∀ x ∈ K.iteratedSteinerSymmetral u n, -x ∈ K.iteratedSteinerSymmetral u n := by
  induction n with
  | zero => exact hK
  | succ k ih => exact isOriginSymmetric_steinerSymmetral ih (u k)

/-- Steiner symmetrization preserves `0 ∈ interior (K : Set E)`. -/
theorem mem_interior_zero_steinerSymmetral [FiniteDimensional ℝ E] {K : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) (u : E) :
    (0 : E) ∈ interior (K.steinerSymmetral u : Set E) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hK)
  have hsub : closedBall (0 : E) _ (half_pos hr).le ≤ K := fun x hx ↦
    hball (Metric.closedBall_subset_ball (half_lt_self hr) (by simpa [coe_closedBall] using hx))
  have hsub' : closedBall (0 : E) _ (half_pos hr).le ≤ K.steinerSymmetral u := by
    simpa only [steinerSymmetral_closedBall] using steinerSymmetral_mono u hsub
  exact interior_mono hsub' (zero_mem_interior_closedBall (half_pos hr))

/-- Iterated Steiner symmetrization preserves `0 ∈ interior (K : Set E)`. -/
theorem mem_interior_zero_iteratedSteinerSymmetral [FiniteDimensional ℝ E] {K : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) (u : ℕ → E) (n : ℕ) :
    (0 : E) ∈ interior (K.iteratedSteinerSymmetral u n : Set E) := by
  induction n with
  | zero => exact hK
  | succ k ih => exact mem_interior_zero_steinerSymmetral ih (u k)

end SymmetryAndInterior

end ConvexBody

namespace ProbabilityTheory

section DirectSteiner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma isCompact_lineSection_convexBody (K : ConvexBody E) {e : E} (he : ‖e‖ = 1)
    (y : (ℝ ∙ e)ᗮ) : IsCompact {t : ℝ | (y : E) + t • e ∈ K} := by
  have hclosed : IsClosed {t : ℝ | (y : E) + t • e ∈ K} :=
    K.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨R, hR⟩ := K.isBounded.subset_closedBall (0 : E)
  refine Metric.isCompact_of_isClosed_isBounded hclosed
    ((Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mpr ⟨R, fun t ht ↦ ?_⟩)
  have hnorm_le : ‖(y : E) + t • e‖ ≤ R := mem_closedBall_zero_iff.mp (hR ht)
  have hsq : t ^ 2 ≤ ‖(y : E) + t • e‖ ^ 2 := by
    rw [TauCeti.norm_add_smul_sq e he y t]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs,
    ← sq_le_sq₀ (abs_nonneg t) (by linarith [norm_nonneg ((y : E) + t • e)]), sq_abs]
  exact hsq.trans (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2)

private lemma convex_lineSection_convexBody (K : ConvexBody E) (e : E) (y : (ℝ ∙ e)ᗮ) :
    Convex ℝ {t : ℝ | (y : E) + t • e ∈ K} := by
  intro t₁ ht₁ t₂ ht₂ a b ha hb hab
  change (y : E) + (a * t₁ + b * t₂) • e ∈ K
  have heq : (y : E) + (a * t₁ + b * t₂) • e =
      a • ((y : E) + t₁ • e) + b • ((y : E) + t₂ • e) := by
    calc (y : E) + (a * t₁ + b * t₂) • e
        = (a + b) • (y : E) + (a * t₁ + b * t₂) • e := by rw [hab, one_smul]
      _ = a • ((y : E) + t₁ • e) + b • ((y : E) + t₂ • e) := by module
  rw [heq]
  exact K.convex ht₁ ht₂ ha hb hab

private lemma lineSection_convexBody_eq_Icc (K : ConvexBody E) {e : E} (he : ‖e‖ = 1)
    (y : (ℝ ∙ e)ᗮ) (hne : {t : ℝ | (y : E) + t • e ∈ K}.Nonempty) :
    {t : ℝ | (y : E) + t • e ∈ K} =
      Set.Icc (sInf {t : ℝ | (y : E) + t • e ∈ K}) (sSup {t : ℝ | (y : E) + t • e ∈ K}) := by
  have hcpt := isCompact_lineSection_convexBody K he y
  have hconv := convex_lineSection_convexBody K e y
  exact Subset.antisymm
    (fun _ ht ↦ ⟨csInf_le hcpt.bddBelow ht, le_csSup hcpt.bddAbove ht⟩)
    (fun _ ht ↦ hconv.ordConnected.out
      (hcpt.isClosed.csInf_mem hne hcpt.bddBelow) (hcpt.isClosed.csSup_mem hne hcpt.bddAbove) ht)

private lemma lineSection_steinerSymmetral_eq (K : ConvexBody E) {e : E} (he : ‖e‖ = 1)
    (y : (ℝ ∙ e)ᗮ) :
    {t : ℝ | (y : E) + t • e ∈ K.steinerSymmetral e} =
      {t : ℝ | {s : ℝ | (y : E) + s • e ∈ K}.Nonempty ∧
        |t| ≤ (sSup {s : ℝ | (y : E) + s • e ∈ K} - sInf {s : ℝ | (y : E) + s • e ∈ K}) / 2} := by
  have he_ne : e ≠ 0 := fun h ↦ by simp [h] at he
  have hproj : ∀ t : ℝ, EuclideanGeometry.orthComplProj e ((y : E) + t • e) = (y : E) := fun t ↦ by
    rw [map_add, (EuclideanGeometry.orthComplProj_eq_self_iff e (y : E)).mpr
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2),
      EuclideanGeometry.orthComplProj_smul_self, add_zero]
  have hsect : ∀ t : ℝ, Set.steinerLineSection e (K : Set E) ((y : E) + t • e) =
      {s : ℝ | (y : E) + s • e ∈ K} := fun t ↦ by
    ext s
    simp only [Set.mem_steinerLineSection_iff, hproj t, he, inv_one, one_smul, Set.mem_ofPred_eq]
    rfl
  ext t
  change (y : E) + t • e ∈ Set.steinerSymmetral e (K : Set E) ↔ _
  rw [Set.mem_steinerSymmetral_iff_of_ne_zero he_ne, hsect t, he, inv_one, one_smul,
    TauCeti.inner_add_smul e he y t]
  rfl

private lemma gaussianReal_lineSection_le_steinerSymmetral (K : ConvexBody E) {e : E}
    (he : ‖e‖ = 1) (y : (ℝ ∙ e)ᗮ) :
    gaussianReal 0 1 {t : ℝ | (y : E) + t • e ∈ K} ≤
      gaussianReal 0 1 {t : ℝ | (y : E) + t • e ∈ K.steinerSymmetral e} := by
  let I : Set ℝ := {t : ℝ | (y : E) + t • e ∈ K}
  let J : Set ℝ := {t : ℝ | (y : E) + t • e ∈ K.steinerSymmetral e}
  by_cases hIne : I.Nonempty
  · set a : ℝ := sInf I
    set b : ℝ := sSup I
    set r : ℝ := (b - a) / 2
    have hI_eq : I = Set.Icc a b := lineSection_convexBody_eq_Icc K he y hIne
    have hJ_eq : J = Set.Icc (-r) r := by
      rw [show J = {t : ℝ | (y : E) + t • e ∈ K.steinerSymmetral e} from rfl,
        lineSection_steinerSymmetral_eq K he y]
      ext t
      simp only [Set.mem_ofPred_eq, hIne, true_and, abs_le, Set.mem_Icc, r, a, b, I]
    have hJ_sym : ∀ t ∈ J, -t ∈ J := fun t ht ↦ by
      rw [hJ_eq, Set.mem_Icc] at ht ⊢; exact ⟨by linarith, by linarith⟩
    have hvadd : I = ((a + b) / 2) +ᵥ J := by
      rw [hI_eq, hJ_eq]; ext t
      simp only [Set.mem_Icc, Set.mem_vadd_set, vadd_eq_add, r]
      exact ⟨fun ht ↦ ⟨t - (a + b) / 2, ⟨by linarith, by linarith⟩, by ring⟩,
        fun ⟨s, hs, h⟩ ↦ h ▸ ⟨by linarith, by linarith⟩⟩
    rw [show {t : ℝ | (y : E) + t • e ∈ K} = I from rfl,
      show {t : ℝ | (y : E) + t • e ∈ K.steinerSymmetral e} = J from rfl, hvadd]
    exact gaussianReal_vadd_le_of_convex_symmetric 1 (hJ_eq ▸ measurableSet_Icc)
      (hJ_eq ▸ convex_Icc (-r) r) hJ_sym ((a + b) / 2)
  · have hI_empty : I = ∅ := Set.not_nonempty_iff_eq_empty.mp hIne
    change gaussianReal 0 1 I ≤ gaussianReal 0 1 J
    rw [hI_empty, measure_empty]
    exact zero_le

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Direct Steiner inequality for `stdGaussian`**: Steiner symmetrization along any direction
`u : E` does not decrease the standard Gaussian measure of a convex body. -/
theorem stdGaussian_le_steinerSymmetral (K : ConvexBody E) (u : E) :
    stdGaussian E (K : Set E) ≤ stdGaussian E (K.steinerSymmetral u : Set E) := by
  by_cases hu : u = 0
  · simp [hu]
  · have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
    set e : E := ‖u‖⁻¹ • u
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le), inv_mul_cancel₀ hnorm.ne']
    rw [← K.steinerSymmetral_smul_left (inv_ne_zero hnorm.ne') u,
      stdGaussian_apply_eq_lintegral_orthogonalLine e he K.isClosed.measurableSet,
      stdGaussian_steinerSymmetral_eq_lintegral e he K]
    exact lintegral_mono fun y ↦ gaussianReal_lineSection_le_steinerSymmetral K he y

/-- **Scaled direct Steiner inequality for `stdGaussian`**: for every `α > 0`,
`stdGaussian E (α • (K : Set E)) ≤ stdGaussian E (α • (K.steinerSymmetral u : Set E))`. -/
theorem stdGaussian_smul_le_smul_steinerSymmetral (K : ConvexBody E) (u : E)
    {α : ℝ} (hα : 0 < α) :
    stdGaussian E (α • (K : Set E)) ≤ stdGaussian E (α • (K.steinerSymmetral u : Set E)) := by
  rw [← ConvexBody.coe_smul α K, ← ConvexBody.coe_smul α (K.steinerSymmetral u),
    ← K.steinerSymmetral_smul_of_pos hα u]
  exact stdGaussian_le_steinerSymmetral (α • K) u

/-- **Iterated direct Steiner inequality for `stdGaussian`**. -/
theorem stdGaussian_smul_le_smul_iteratedSteinerSymmetral (K : ConvexBody E) (u : ℕ → E)
    {α : ℝ} (hα : 0 < α) (n : ℕ) :
    stdGaussian E (α • (K : Set E)) ≤
      stdGaussian E (α • (K.iteratedSteinerSymmetral u n : Set E)) := by
  induction n with
  | zero => exact le_rfl
  | succ k ih =>
    exact ih.trans
      (stdGaussian_smul_le_smul_steinerSymmetral (K.iteratedSteinerSymmetral u k) (u k) hα)

end DirectSteiner

end ProbabilityTheory

/-! ### 2b. Meyer–Pajor Polar Fiber Lemma and Polar Steiner Inequality -/

namespace InnerProductSpace

section PolarFiber

private lemma mem_smul_oneSidedPolar_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S : Set E} {α : ℝ} (hα : 0 < α) {y : E} :
    y ∈ α • oneSidedPolar S ↔ ∀ x ∈ S, inner ℝ x y ≤ α := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hα.ne', mem_oneSidedPolar]
  refine forall₂_congr fun x _ ↦ ?_
  rw [real_inner_smul_right, inv_mul_le_iff₀ hα, mul_one]

/-- **Meyer–Pajor polar fiber lemma**: for an origin-symmetric convex body `K : ConvexBody E`,
a unit vector `e : E`, `α > 0`, and height `s : ℝ`, the average of the polar hyperplane slice `A_s`
and its negation `-A_s` is contained in the polar hyperplane slice `A*_s` of
`K.steinerSymmetral e`. -/
theorem half_smul_add_neg_hyperplaneSection_oneSidedPolar_subset
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ConvexBody E} (hK_sym : ∀ x ∈ K, -x ∈ K)
    {e : E} (he : ‖e‖ = 1) {α : ℝ} (hα : 0 < α) (s : ℝ) :
    (1 / 2 : ℝ) • {w : (ℝ ∙ e)ᗮ | (w : E) + s • e ∈ α • oneSidedPolar (K : Set E)} +
      (1 / 2 : ℝ) • (-{w : (ℝ ∙ e)ᗮ | (w : E) + s • e ∈ α • oneSidedPolar (K : Set E)}) ⊆
      {w : (ℝ ∙ e)ᗮ | (w : E) + s • e ∈ α • oneSidedPolar (K.steinerSymmetral e : Set E)} := by
  have he_ne : e ≠ 0 := fun h ↦ by simp [h] at he
  rintro _ ⟨_, ⟨w₁, hw₁, rfl⟩, _, ⟨w₂, hw₂, rfl⟩, rfl⟩
  rw [Set.mem_neg] at hw₂
  rw [Set.mem_ofPred_eq, mem_smul_oneSidedPolar_iff hα] at hw₁ hw₂ ⊢
  intro x hx
  rw [ConvexBody.coe_steinerSymmetral,
    Set.mem_steinerSymmetral_iff_midpoint he_ne K.isCompact K.convex] at hx
  obtain ⟨x₁, hx₁, x₂, hx₂, hproj, rfl⟩ := hx
  let y₀ : E := EuclideanGeometry.orthComplProj e x₁
  let t₁ : ℝ := ⟪e, x₁⟫_ℝ
  let t₂ : ℝ := ⟪e, x₂⟫_ℝ
  have hx₁_eq : x₁ = t₁ • e + y₀ :=
    (EuclideanGeometry.inner_smul_add_orthComplProj_of_norm_eq_one he x₁).symm
  have hx₂_eq : x₂ = t₂ • e + y₀ := by
    have h := (EuclideanGeometry.inner_smul_add_orthComplProj_of_norm_eq_one he x₂).symm
    rwa [← hproj] at h
  have hy₀_inner : ⟪y₀, e⟫_ℝ = 0 := by
    dsimp only [y₀]
    rw [EuclideanGeometry.orthComplProj_apply_of_norm_eq_one he, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one,
      real_inner_comm x₁ e, sub_self]
  have hw₁_inner : ⟪e, (w₁ : E)⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp w₁.2
  have hw₂_inner : ⟪e, (w₂ : E)⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp w₂.2
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hx₂_inner : ⟪e, x₂⟫_ℝ = t₂ := rfl
  have hrefl : EuclideanGeometry.orthReflection e x₂ = (-t₂) • e + y₀ := by
    rw [EuclideanGeometry.orthReflection_apply_of_norm_eq_one he, hx₂_inner, hx₂_eq]
    module
  have hmid_eq : (1 / 2 : ℝ) • (x₁ + EuclideanGeometry.orthReflection e x₂) =
      ((t₁ - t₂) / 2) • e + y₀ := by rw [hx₁_eq, hrefl]; module
  have hcoord : ((1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂ : (ℝ ∙ e)ᗮ).1 =
      (1 / 2 : ℝ) • (w₁ : E) + (1 / 2 : ℝ) • (w₂ : E) := rfl
  have h1 : ⟪x₁, (w₁ : E) + s • e⟫_ℝ = ⟪y₀, (w₁ : E)⟫_ℝ + t₁ * s := by
    rw [hx₁_eq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hw₁_inner, hy₀_inner, hee]
    ring
  have h2 : ⟪-x₂, (-w₂ : (ℝ ∙ e)ᗮ).1 + s • e⟫_ℝ = ⟪y₀, (w₂ : E)⟫_ℝ - t₂ * s := by
    have hneg_w₂ : (-w₂ : (ℝ ∙ e)ᗮ).1 = -(w₂ : E) := rfl
    rw [hneg_w₂, hx₂_eq]
    simp only [neg_add, inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
      real_inner_smul_left, real_inner_smul_right, hw₂_inner, hy₀_inner, hee]
    ring
  have hLHS : ⟪(1 / 2 : ℝ) • (x₁ + EuclideanGeometry.orthReflection e x₂),
      ((1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂ : (ℝ ∙ e)ᗮ).1 + s • e⟫_ℝ =
      (1 / 2 : ℝ) * ⟪x₁, (w₁ : E) + s • e⟫_ℝ +
        (1 / 2 : ℝ) * ⟪-x₂, (-w₂ : (ℝ ∙ e)ᗮ).1 + s • e⟫_ℝ := by
    rw [hmid_eq, hcoord, h1, h2]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hw₁_inner, hw₂_inner, hy₀_inner, hee]
    ring
  rw [hLHS]
  linarith [hw₁ x₁ hx₁, hw₂ (-x₂) (hK_sym x₂ hx₂)]

end PolarFiber

end InnerProductSpace

namespace ProbabilityTheory

section PolarSteiner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma isClosed_smul_oneSidedPolar (S : Set E) {α : ℝ} (hα : 0 < α) :
    IsClosed (α • InnerProductSpace.oneSidedPolar S) :=
  (Homeomorph.smulOfNeZero α hα.ne').isClosed_image.mpr
    (InnerProductSpace.isClosed_oneSidedPolar S)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Slice-wise measure inequality for the Meyer–Pajor polar fiber lemma under `stdGaussian`. -/
theorem stdGaussian_hyperplaneSection_oneSidedPolar_le_steinerSymmetral
    {K : ConvexBody E} (hK_sym : ∀ x ∈ K, -x ∈ K)
    {e : E} (he : ‖e‖ = 1) {α : ℝ} (hα : 0 < α) (s : ℝ) :
    stdGaussian (ℝ ∙ e)ᗮ
        {w : (ℝ ∙ e)ᗮ | (w : E) + s • e ∈ α • InnerProductSpace.oneSidedPolar (K : Set E)} ≤
      stdGaussian (ℝ ∙ e)ᗮ
        {w : (ℝ ∙ e)ᗮ |
          (w : E) + s • e ∈
            α • InnerProductSpace.oneSidedPolar (K.steinerSymmetral e : Set E)} := by
  let ν := stdGaussian (ℝ ∙ e)ᗮ
  let A : Set (ℝ ∙ e)ᗮ :=
    {w : (ℝ ∙ e)ᗮ | (w : E) + s • e ∈ α • InnerProductSpace.oneSidedPolar (K : Set E)}
  let Astar : Set (ℝ ∙ e)ᗮ :=
    {w : (ℝ ∙ e)ᗮ |
      (w : E) + s • e ∈
        α • InnerProductSpace.oneSidedPolar (K.steinerSymmetral e : Set E)}
  have hcont : Continuous (fun w : (ℝ ∙ e)ᗮ ↦ (w : E) + s • e) :=
    continuous_subtype_val.add continuous_const
  have hA_meas : MeasurableSet A :=
    ((isClosed_smul_oneSidedPolar (K : Set E) hα).preimage hcont).measurableSet
  have hnegA_meas : MeasurableSet (-A) := hA_meas.neg
  have hAstar_meas : MeasurableSet Astar :=
    ((isClosed_smul_oneSidedPolar (K.steinerSymmetral e : Set E) hα).preimage hcont).measurableSet
  have hPL := (Measure.hasPrekopaLeindler_def ν (1 / 2)).mp
    (hasPrekopaLeindler_stdGaussian (ℝ ∙ e)ᗮ (by norm_num) (by norm_num))
    (measurable_one.indicator hA_meas) (measurable_one.indicator hnegA_meas)
    (measurable_one.indicator hAstar_meas) ?_
  · have hneg_eq : ν (-A) = ν A := by
      have hmap : ν.map (fun w : (ℝ ∙ e)ᗮ ↦ -w) = ν :=
        IsGaussian.map_neg_eq_self ν integral_id_stdGaussian
      have hpre : (fun w : (ℝ ∙ e)ᗮ ↦ -w) ⁻¹' A = -A := rfl
      rw [← hpre, ← Measure.map_apply measurable_neg hA_meas, hmap]
    simp only [lintegral_indicator_one hA_meas, lintegral_indicator_one hnegA_meas,
      lintegral_indicator_one hAstar_meas, hneg_eq] at hPL
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)] at hPL
    norm_num at hPL
    exact hPL
  · intro u v
    by_cases hu : u ∈ A
    · by_cases hv : v ∈ -A
      · have hmid : (1 - (1 / 2 : ℝ)) • u + (1 / 2 : ℝ) • v ∈ Astar := by
          rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num]
          exact InnerProductSpace.half_smul_add_neg_hyperplaneSection_oneSidedPolar_subset
            hK_sym he hα s ⟨(1 / 2 : ℝ) • u, ⟨u, hu, rfl⟩, (1 / 2 : ℝ) • v, ⟨v, hv, rfl⟩, rfl⟩
        rw [indicator_of_mem hu, indicator_of_mem hv, indicator_of_mem hmid]
        simp
      · rw [indicator_of_notMem hv, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          mul_zero]
        exact zero_le
    · rw [indicator_of_notMem hu, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2),
        zero_mul]
      exact zero_le

/-- **Polar Steiner inequality for `stdGaussian`** (scaled one-sided polar): for any
origin-symmetric convex body `K : ConvexBody E`, direction `u : E`, and `α > 0`,
`stdGaussian E (α • K°) ≤ stdGaussian E (α • (S_u K)°)`. -/
theorem stdGaussian_smul_oneSidedPolar_le_steinerSymmetral {K : ConvexBody E}
    (hK_sym : ∀ x ∈ K, -x ∈ K) (u : E) {α : ℝ} (hα : 0 < α) :
    stdGaussian E (α • InnerProductSpace.oneSidedPolar (K : Set E)) ≤
      stdGaussian E (α • InnerProductSpace.oneSidedPolar (K.steinerSymmetral u : Set E)) := by
  by_cases hu : u = 0
  · simp [hu]
  · have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
    set e : E := ‖u‖⁻¹ • u
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le), inv_mul_cancel₀ hnorm.ne']
    rw [← K.steinerSymmetral_smul_left (inv_ne_zero hnorm.ne') u,
      stdGaussian_apply_eq_lintegral_hyperplaneSection e he
        (isClosed_smul_oneSidedPolar (K : Set E) hα).measurableSet,
      stdGaussian_apply_eq_lintegral_hyperplaneSection e he
        (isClosed_smul_oneSidedPolar (K.steinerSymmetral e : Set E) hα).measurableSet]
    exact lintegral_mono fun s ↦
      stdGaussian_hyperplaneSection_oneSidedPolar_le_steinerSymmetral hK_sym he hα s

/-- **Polar Steiner inequality for `stdGaussian`** (unscaled `α = 1`). -/
theorem stdGaussian_oneSidedPolar_le_steinerSymmetral {K : ConvexBody E}
    (hK_sym : ∀ x ∈ K, -x ∈ K) (u : E) :
    stdGaussian E (InnerProductSpace.oneSidedPolar (K : Set E)) ≤
      stdGaussian E (InnerProductSpace.oneSidedPolar (K.steinerSymmetral u : Set E)) := by
  simpa using stdGaussian_smul_oneSidedPolar_le_steinerSymmetral hK_sym u zero_lt_one

/-- **Polar Steiner inequality for `ConvexBody.polarBody`** under `0 ∈ interior (K : Set E)`. -/
theorem stdGaussian_smul_polarBody_le_steinerSymmetral {K : ConvexBody E}
    (hK_sym : ∀ x ∈ K, -x ∈ K) (hK_int : (0 : E) ∈ interior (K : Set E))
    (u : E) {α : ℝ} (hα : 0 < α) :
    stdGaussian E (α • (K.polarBody hK_int : Set E)) ≤
      stdGaussian E
        (α • ((K.steinerSymmetral u).polarBody (K.mem_interior_zero_steinerSymmetral hK_int u) :
          Set E)) := by
  simpa only [ConvexBody.coe_polarBody] using
    stdGaussian_smul_oneSidedPolar_le_steinerSymmetral hK_sym u hα

/-- **Iterated polar Steiner inequality for `stdGaussian`**. -/
theorem stdGaussian_smul_oneSidedPolar_le_iteratedSteinerSymmetral {K : ConvexBody E}
    (hK_sym : ∀ x ∈ K, -x ∈ K) (u : ℕ → E) {α : ℝ} (hα : 0 < α) (n : ℕ) :
    stdGaussian E (α • InnerProductSpace.oneSidedPolar (K : Set E)) ≤
      stdGaussian E
        (α • InnerProductSpace.oneSidedPolar (K.iteratedSteinerSymmetral u n : Set E)) := by
  induction n with
  | zero => exact le_rfl
  | succ k ih =>
    exact ih.trans
      (stdGaussian_smul_oneSidedPolar_le_steinerSymmetral
        (K.isOriginSymmetric_iteratedSteinerSymmetral hK_sym u k) (u k) hα)

end PolarSteiner

end ProbabilityTheory

/-! ### 3. Radial Ball Continuity and Radial Ball Gaussian Santaló Inequality -/

namespace ProbabilityTheory

section RadialBallContinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma stdGaussian_null_of_volume_null {s : Set E} (hs : volume s = 0) :
    stdGaussian E s = 0 := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E]
  exact withDensity_absolutelyContinuous volume _ hs

/-- In a nontrivial finite-dimensional real inner product space, every sphere centered at `0` has
zero standard Gaussian measure. -/
theorem stdGaussian_sphere_eq_zero [Nontrivial E] (r : ℝ) :
    stdGaussian E (Metric.sphere (0 : E) r) = 0 := by
  refine stdGaussian_null_of_volume_null ?_
  rw [← Metric.closedBall_sdiff_ball,
    measure_sdiff Metric.ball_subset_closedBall measurableSet_ball.nullMeasurableSet
      Metric.isBounded_ball.measure_lt_top.ne,
    Measure.addHaar_closedBall_eq_addHaar_ball, tsub_self]

end RadialBallContinuity

section RadialBallContinuityExplicit

/-- Monotonicity of `r ↦ stdGaussian E (Metric.closedBall (0 : E) r)`. -/
theorem monotone_stdGaussian_closedBall (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] :
    Monotone fun r : ℝ ↦ stdGaussian E (Metric.closedBall (0 : E) r) :=
  fun _ _ h ↦ measure_mono (Metric.closedBall_subset_closedBall h)

/-- Continuity of `r ↦ (stdGaussian E).real (Metric.closedBall (0 : E) r)` on `ℝ` in nontrivial
dimension. -/
theorem continuous_stdGaussian_real_closedBall (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] :
    Continuous fun r : ℝ ↦ (stdGaussian E).real (Metric.closedBall (0 : E) r) := by
  rw [continuous_iff_continuousAt]
  intro r₀
  rw [ContinuousAt, tendsto_nhds_iff_seq_tendsto]
  intro r hr
  let f : ℕ → E → ℝ := fun n ↦ (Metric.closedBall (0 : E) (r n)).indicator (fun _ ↦ 1)
  let f₀ : E → ℝ := (Metric.closedBall (0 : E) r₀).indicator (fun _ ↦ 1)
  have hreal_eq : ∀ rho : ℝ,
      (stdGaussian E).real (Metric.closedBall (0 : E) rho) =
        ∫ x, (Metric.closedBall (0 : E) rho).indicator (fun _ ↦ (1 : ℝ)) x ∂stdGaussian E :=
    fun rho ↦ by
      rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_one]
  have hmeas : ∀ n, AEStronglyMeasurable (f n) (stdGaussian E) := fun n ↦
    (stronglyMeasurable_const.indicator measurableSet_closedBall).aestronglyMeasurable
  have hbound : ∀ n, ∀ᵐ x ∂stdGaussian E, ‖f n x‖ ≤ (1 : ℝ) := fun n ↦
    ae_of_all _ fun x ↦ by
      by_cases hx : x ∈ Metric.closedBall (0 : E) (r n) <;> simp [f, hx]
  have hae : ∀ᵐ x ∂stdGaussian E, Tendsto (fun n ↦ f n x) atTop (𝓝 (f₀ x)) := by
    have hnot : ∀ᵐ x ∂stdGaussian E, x ∉ Metric.sphere (0 : E) r₀ :=
      compl_mem_ae_iff.mpr (by simpa only [compl_compl] using stdGaussian_sphere_eq_zero r₀)
    filter_upwards [hnot] with x hx
    rw [Metric.mem_sphere] at hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hev : ∀ᶠ n in atTop, dist x 0 < r n := (tendsto_order.mp hr).1 _ hlt
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [hev] with n hn
      have hx1 : x ∈ Metric.closedBall (0 : E) (r n) := Metric.mem_closedBall.mpr hn.le
      have hx0 : x ∈ Metric.closedBall (0 : E) r₀ := Metric.mem_closedBall.mpr hlt.le
      simp [f, f₀, hx1, hx0]
    · have hev : ∀ᶠ n in atTop, r n < dist x 0 := (tendsto_order.mp hr).2 _ hgt
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [hev] with n hn
      have hx1 : x ∉ Metric.closedBall (0 : E) (r n) :=
        fun h ↦ hn.not_ge (Metric.mem_closedBall.mp h)
      have hx0 : x ∉ Metric.closedBall (0 : E) r₀ :=
        fun h ↦ hgt.not_ge (Metric.mem_closedBall.mp h)
      simp [f, f₀, hx1, hx0]
  have hint := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hmeas
    (integrable_const 1) hbound hae
  have hfn : (fun n ↦ (stdGaussian E).real (Metric.closedBall (0 : E) (r n))) =
      fun n ↦ ∫ x, f n x ∂stdGaussian E := funext fun n ↦ hreal_eq (r n)
  change Tendsto (fun n ↦ (stdGaussian E).real (Metric.closedBall (0 : E) (r n))) atTop
    (𝓝 ((stdGaussian E).real (Metric.closedBall (0 : E) r₀)))
  rw [hfn, hreal_eq r₀]
  exact hint

/-- Continuity of `r ↦ stdGaussian E (Metric.closedBall (0 : E) r)` on `ℝ` in nontrivial
dimension. -/
theorem continuous_stdGaussian_closedBall (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] :
    Continuous fun r : ℝ ↦ stdGaussian E (Metric.closedBall (0 : E) r) := by
  have heq : (fun r : ℝ ↦ stdGaussian E (Metric.closedBall (0 : E) r)) =
      fun r : ℝ ↦ ENNReal.ofReal ((stdGaussian E).real (Metric.closedBall (0 : E) r)) :=
    funext fun r ↦ (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [heq]
  exact ENNReal.continuous_ofReal.comp (continuous_stdGaussian_real_closedBall E)

/-- Continuity of `r ↦ stdGaussian E (Metric.closedBall (0 : E) r)` on `[0, ∞)` in arbitrary
finite dimension (including zero-dimensional spaces). -/
theorem continuousOn_stdGaussian_closedBall_Ici (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ContinuousOn (fun r : ℝ ↦ stdGaussian E (Metric.closedBall (0 : E) r)) (Set.Ici 0) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hconst : EqOn (fun r : ℝ ↦ stdGaussian E (Metric.closedBall (0 : E) r))
        (fun _ ↦ (1 : ℝ≥0∞)) (Set.Ici 0) := fun r hr ↦ by
      have huniv : Metric.closedBall (0 : E) r = Set.univ :=
        Set.eq_univ_of_forall fun x ↦ by
          rw [Subsingleton.elim x 0]
          exact Metric.mem_closedBall_self hr
      dsimp only
      rw [huniv, measure_univ]
    exact continuousOn_const.congr hconst
  · exact (continuous_stdGaussian_closedBall E).continuousOn

/-- Continuity of `r ↦ stdGaussian E (Metric.closedBall (0 : E) r)` at any positive radius
`r > 0` in arbitrary finite dimension. -/
theorem continuousAt_stdGaussian_closedBall_of_pos (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {r : ℝ} (hr : 0 < r) :
    ContinuousAt (fun t : ℝ ↦ stdGaussian E (Metric.closedBall (0 : E) t)) r :=
  (continuousOn_stdGaussian_closedBall_Ici E).continuousAt (Ici_mem_nhds hr)

end RadialBallContinuityExplicit

section RadialBallSantalo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Radial ball Gaussian Santaló inequality (`ℝ≥0∞` form)**: for every finite-dimensional real
inner product space `E` and every `α > 0`, `R > 0`,
`stdGaussian E (closedBall 0 (α * R)) * stdGaussian E (closedBall 0 (α / R))` is at most
`stdGaussian E (closedBall 0 α) ^ 2`. -/
theorem stdGaussian_closedBall_mul_div_le_sq {α R : ℝ} (hα : 0 < α) (hR : 0 < R) :
    stdGaussian E (Metric.closedBall (0 : E) (α * R)) *
        stdGaussian E (Metric.closedBall (0 : E) (α / R)) ≤
      stdGaussian E (Metric.closedBall (0 : E) α) ^ 2 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hsub : ∀ r : ℝ, 0 ≤ r → Metric.closedBall (0 : E) r = Set.univ := fun r hr ↦
      Set.eq_univ_of_forall fun x ↦ by
        rw [Subsingleton.elim x 0]; exact Metric.mem_closedBall_self hr
    rw [hsub (α * R) (mul_pos hα hR).le, hsub (α / R) (div_pos hα hR).le,
      hsub α hα.le, measure_univ, mul_one, one_pow]
  · set d : ℕ := Module.finrank ℝ E
    have hd : 1 ≤ d := Module.finrank_pos
    let c : ℝ := (2 * π) ^ (-(d : ℝ) / 2)
    let φ : ℝ → ℝ≥0∞ := fun v ↦
      ENNReal.ofReal (Real.exp ((d : ℝ) * v - Real.exp (2 * v) / 2))
    have hφ_lc : TauCeti.LogConcave φ := by
      refine TauCeti.logConcave_ofReal_exp_iff.mpr ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have hexp : Real.exp (2 * (a * x + b * y)) ≤ a * Real.exp (2 * x) + b * Real.exp (2 * y) := by
        simpa [smul_eq_mul, mul_add, mul_left_comm] using
          convexOn_exp.2 (Set.mem_univ (2 * x)) (Set.mem_univ (2 * y)) ha hb hab
      simp only [smul_eq_mul]
      linarith [show a * ((d : ℝ) * x) + b * ((d : ℝ) * y) = (d : ℝ) * (a * x + b * y) by ring]
    have hF_lc : TauCeti.LogConcave fun t : ℝ ↦ ∫⁻ v in Set.Iic t, φ v :=
      hφ_lc.lintegral_Iic (by fun_prop)
    let K₀ : ℝ≥0∞ := volume.toSphere (Set.univ : Set (Metric.sphere (0 : E) 1)) * ENNReal.ofReal c
    have hball_eq : ∀ r : ℝ, 0 < r →
        stdGaussian E (Metric.closedBall (0 : E) r) = K₀ * ∫⁻ v in Set.Iic (Real.log r), φ v := by
      intro r hr
      let ρ : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (c * Real.exp (-‖x‖ ^ 2 / 2))
      rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E,
        withDensity_apply _ measurableSet_closedBall,
        ← lintegral_indicator measurableSet_closedBall]
      rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
        ((by fun_prop : Measurable ρ).indicator measurableSet_closedBall)]
      have hray : ∀ u : Metric.sphere (0 : E) 1,
          (∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ (d - 1)) *
            (Metric.closedBall (0 : E) r).indicator ρ (s • (u : E))) =
            ENNReal.ofReal c * ∫⁻ v in Set.Iic (Real.log r), φ v := by
        intro u
        have hstep1 :
            (∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ (d - 1)) *
              (Metric.closedBall (0 : E) r).indicator ρ (s • (u : E))) =
              ENNReal.ofReal c * ∫⁻ s in Set.Ioi (0 : ℝ),
                (Set.Iic r).indicator
                  (fun s : ℝ ↦ ENNReal.ofReal (s ^ (d - 1) * Real.exp (-s ^ 2 / 2))) s := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
          have hs_pos : 0 < s := hs
          have hnorm : ‖s • (u : E)‖ = s := by
            rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hs_pos.le]
          by_cases hsr : s ≤ r
          · have hmem : s • (u : E) ∈ Metric.closedBall (0 : E) r := by
              rwa [mem_closedBall_zero_iff, hnorm]
            rw [indicator_of_mem hmem, indicator_of_mem (mem_Iic.mpr hsr)]
            dsimp only [ρ]
            rw [hnorm, ← ENNReal.ofReal_mul (pow_nonneg hs_pos.le _),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
          · have hnmem : s • (u : E) ∉ Metric.closedBall (0 : E) r := by
              rwa [mem_closedBall_zero_iff, hnorm]
            rw [indicator_of_notMem hnmem, indicator_of_notMem (mem_Iic.not.mpr hsr), mul_zero,
              mul_zero]
        rw [hstep1, MeasureTheory.lintegral_Ioi_eq_lintegral_exp,
          ← lintegral_indicator measurableSet_Iic]
        congr 1
        refine lintegral_congr fun v ↦ ?_
        by_cases hv : v ≤ Real.log r
        · have hexp_le : Real.exp v ≤ r := by rw [← Real.exp_log hr]; exact Real.exp_le_exp.mpr hv
          rw [indicator_of_mem (mem_Iic.mpr hexp_le), indicator_of_mem (mem_Iic.mpr hv),
            ← ENNReal.ofReal_mul (Real.exp_pos v).le]
          dsimp only [φ]
          congr 1
          have hpow : Real.exp v * Real.exp v ^ (d - 1) = Real.exp ((d : ℝ) * v) := by
            rw [← pow_succ', Nat.sub_add_cancel hd, ← Real.exp_nat_mul]
          have hsq : -(Real.exp v) ^ 2 / 2 = -(Real.exp (2 * v) / 2) := by
            rw [← Real.exp_nat_mul]; push_cast; ring
          calc Real.exp v * (Real.exp v ^ (d - 1) * Real.exp (-(Real.exp v) ^ 2 / 2))
              = (Real.exp v * Real.exp v ^ (d - 1)) * Real.exp (-(Real.exp v) ^ 2 / 2) := by ring
            _ = Real.exp ((d : ℝ) * v) * Real.exp (-(Real.exp (2 * v) / 2)) := by rw [hpow, hsq]
            _ = Real.exp ((d : ℝ) * v - Real.exp (2 * v) / 2) := by
                rw [← Real.exp_add, sub_eq_add_neg]
        · have hexp_nle : ¬ Real.exp v ≤ r := fun h ↦ hv (by
            rw [← Real.exp_log hr] at h; exact Real.exp_le_exp.mp h)
          rw [indicator_of_notMem (mem_Iic.not.mpr hexp_nle),
            indicator_of_notMem (mem_Iic.not.mpr hv), mul_zero]
      rw [lintegral_congr hray, lintegral_const, mul_comm, mul_assoc]
    rw [hball_eq (α * R) (mul_pos hα hR), hball_eq (α / R) (div_pos hα hR), hball_eq α hα]
    have hlog : (1 / 2 : ℝ) • Real.log (α * R) + (1 / 2 : ℝ) • Real.log (α / R) = Real.log α := by
      rw [smul_eq_mul, smul_eq_mul, Real.log_mul hα.ne' hR.ne', Real.log_div hα.ne' hR.ne']
      ring
    have hmid := hF_lc.rpow_mul_rpow_le (x := Real.log (α * R)) (y := Real.log (α / R))
      (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    rw [hlog] at hmid
    have hsq : (∫⁻ v in Set.Iic (Real.log (α * R)), φ v) *
          (∫⁻ v in Set.Iic (Real.log (α / R)), φ v) ≤
        (∫⁻ v in Set.Iic (Real.log α), φ v) ^ 2 := by
      calc (∫⁻ v in Set.Iic (Real.log (α * R)), φ v) *
            (∫⁻ v in Set.Iic (Real.log (α / R)), φ v)
          = ((∫⁻ v in Set.Iic (Real.log (α * R)), φ v) ^ (1 / 2 : ℝ) *
              (∫⁻ v in Set.Iic (Real.log (α / R)), φ v) ^ (1 / 2 : ℝ)) ^ 2 := by
            rw [← ENNReal.rpow_two, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
              ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num),
              ENNReal.rpow_one, ENNReal.rpow_one]
        _ ≤ (∫⁻ v in Set.Iic (Real.log α), φ v) ^ 2 := by gcongr
    calc (K₀ * ∫⁻ v in Set.Iic (Real.log (α * R)), φ v) *
          (K₀ * ∫⁻ v in Set.Iic (Real.log (α / R)), φ v)
        = K₀ ^ 2 * ((∫⁻ v in Set.Iic (Real.log (α * R)), φ v) *
            (∫⁻ v in Set.Iic (Real.log (α / R)), φ v)) := by ring
      _ ≤ K₀ ^ 2 * (∫⁻ v in Set.Iic (Real.log α), φ v) ^ 2 := mul_le_mul_right hsq _
      _ = (K₀ * ∫⁻ v in Set.Iic (Real.log α), φ v) ^ 2 := by ring

/-- **Radial ball Gaussian Santaló inequality (real form)**: for every finite-dimensional real
inner product space `E` and every `α > 0`, `R > 0`,
`(stdGaussian E).real (closedBall 0 (α * R)) * (stdGaussian E).real (closedBall 0 (α / R))`
is at most `(stdGaussian E).real (closedBall 0 α) ^ 2`. -/
theorem stdGaussian_real_closedBall_mul_div_le_sq {α R : ℝ} (hα : 0 < α) (hR : 0 < R) :
    (stdGaussian E).real (Metric.closedBall (0 : E) (α * R)) *
        (stdGaussian E).real (Metric.closedBall (0 : E) (α / R)) ≤
      (stdGaussian E).real (Metric.closedBall (0 : E) α) ^ 2 := by
  have h := stdGaussian_closedBall_mul_div_le_sq (E := E) hα hR
  have hto := ENNReal.toReal_mono (ENNReal.pow_ne_top (measure_ne_top _ _)) h
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_pow] using hto

end RadialBallSantalo

end ProbabilityTheory

/-! ### 4. Gaussian Blaschke–Santaló Inequality -/

namespace ConvexBody

section BallSandwich

/-- If `K : ConvexBody E` has Hausdorff distance `< δ` (`0 ≤ δ ≤ R`) from `closedBall 0 R`, then
`closedBall 0 (R - δ) ≤ K ≤ closedBall 0 (R + δ)`. -/
theorem closedBall_sandwich_of_dist_closedBall_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : ConvexBody E} {R δ : ℝ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδR : δ ≤ R)
    (hdist : dist (closedBall (0 : E) _ hR) K < δ) :
    closedBall (0 : E) _ (sub_nonneg.mpr hδR) ≤ K ∧
      K ≤ closedBall (0 : E) _ (add_nonneg hR hδ) := by
  have hunit : ∀ g : StrongDual ℝ E, ‖g‖ ≤ 1 →
      |(closedBall (0 : E) _ hR).supportFun g - K.supportFun g| ≤ δ := fun g hg ↦ by
    let g' : Metric.closedBall (0 : StrongDual ℝ E) 1 := ⟨g, mem_closedBall_zero_iff.mpr hg⟩
    have hcoe := BoundedContinuousFunction.dist_coe_le_dist
      (f := (closedBall (0 : E) _ hR).radstromEmbedding) (g := K.radstromEmbedding) g'
    rw [radstromEmbedding_apply, radstromEmbedding_apply, Real.dist_eq,
      (isometry_radstromEmbedding (V := E)).dist_eq] at hcoe
    exact hcoe.trans hdist.le
  have hsup : ∀ f : StrongDual ℝ E,
      (closedBall (0 : E) _ (sub_nonneg.mpr hδR)).supportFun f ≤ K.supportFun f ∧
        K.supportFun f ≤ (closedBall (0 : E) _ (add_nonneg hR hδ)).supportFun f := fun f ↦ by
    by_cases hf : f = 0
    · simp [hf]
    · have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
      set g : StrongDual ℝ E := ‖f‖⁻¹ • f
      have hg_norm : ‖g‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hf_pos.ne']
      have habs := hunit g hg_norm.le
      rw [supportFun_closedBall, map_zero, zero_add, hg_norm, mul_one, abs_sub_le_iff] at habs
      have hscale : K.supportFun f = ‖f‖ * K.supportFun g := by
        conv_lhs => rw [show f = ‖f‖ • g by simp [g, smul_smul, mul_inv_cancel₀ hf_pos.ne']]
        rw [K.supportFun_smul_of_nonneg g hf_pos.le]
      rw [supportFun_closedBall, supportFun_closedBall, map_zero, zero_add, zero_add,
        hscale, mul_comm (R - δ) ‖f‖, mul_comm (R + δ) ‖f‖]
      exact ⟨mul_le_mul_of_nonneg_left (by linarith [habs.1]) hf_pos.le,
        mul_le_mul_of_nonneg_left (by linarith [habs.2]) hf_pos.le⟩
  exact ⟨le_iff_forall_supportFun_le.mpr fun f ↦ (hsup f).1,
    le_iff_forall_supportFun_le.mpr fun f ↦ (hsup f).2⟩

end BallSandwich

end ConvexBody

namespace ProbabilityTheory

section GaussianSantalo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Gaussian Blaschke–Santaló inequality for origin-symmetric convex bodies**:
for any compact convex body `K : ConvexBody E` with `∀ x ∈ K, -x ∈ K`, `0 ∈ interior (K : Set E)`,
and `α > 0`, `stdGaussian E (α • K) * stdGaussian E (α • K.polarBody hK_int)` is at most
`stdGaussian E (Metric.closedBall (0 : E) α) ^ 2`. -/
theorem stdGaussian_smul_mul_polarBody_le {K : ConvexBody E}
    (hK_sym : ∀ x ∈ K, -x ∈ K) (hK_int : (0 : E) ∈ interior (K : Set E))
    {α : ℝ} (hα : 0 < α) :
    stdGaussian E (α • (K : Set E)) * stdGaussian E (α • (K.polarBody hK_int : Set E)) ≤
      stdGaussian E (Metric.closedBall (0 : E) α) ^ 2 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hsub_univ : ∀ {S : Set E}, S.Nonempty → α • S = Set.univ := fun hS ↦
      Set.eq_univ_of_forall fun x ↦ by
        obtain ⟨y, hy⟩ := hS
        have hmem : α • y ∈ α • _ := Set.smul_mem_smul_set hy
        rwa [Subsingleton.elim x (α • y)]
    have hball_univ : Metric.closedBall (0 : E) α = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ by
        rw [Subsingleton.elim x 0]; exact Metric.mem_closedBall_self hα.le
    rw [hsub_univ K.nonempty, hsub_univ (K.polarBody hK_int).nonempty, hball_univ, measure_univ,
      mul_one, one_pow]
  · set R : ℝ := K.volumeRadius
    have hR_nn : 0 ≤ R := K.volumeRadius_nonneg
    have hvol_pos : 0 < volume.real (K : Set E) := by
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hK_int)
      have hv_pos : 0 < volume (K : Set E) :=
        (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hr)).trans_le
          (measure_mono hball)
      rw [measureReal_def]
      exact ENNReal.toReal_pos hv_pos.ne' K.isCompact.measure_lt_top.ne
    have hR_pos : 0 < R := lt_of_le_of_ne hR_nn
      (Ne.symm ((K.volumeRadius_eq_zero_iff_volume_eq_zero).not.mpr hvol_pos.ne'))
    let δ : ℕ → ℝ := fun k ↦ R / ((k : ℝ) + 2)
    have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ by positivity
    have hδ_lt : ∀ k : ℕ, δ k < R := fun k ↦
      div_lt_self hR_pos (by linarith : (1 : ℝ) < (k : ℝ) + 2)
    have hbound : ∀ k : ℕ,
        stdGaussian E (α • (K : Set E)) * stdGaussian E (α • (K.polarBody hK_int : Set E)) ≤
          stdGaussian E (Metric.closedBall (0 : E) (α * (R + δ k))) *
            stdGaussian E (Metric.closedBall (0 : E) (α / (R - δ k))) := by
      intro k
      obtain ⟨n, u, -, hdist⟩ :=
        ConvexBody.exists_iteratedSteinerSymmetral_hausdorffDist_lt_of_dense
          (T := Set.univ) dense_univ ⟨0, hK_int⟩ (hδ_pos k)
      set M : ConvexBody E := K.iteratedSteinerSymmetral u n
      have hdist' : dist (ConvexBody.closedBall (0 : E) _ hR_nn) M < δ k := by rwa [dist_comm]
      obtain ⟨h_lo, h_hi⟩ := ConvexBody.closedBall_sandwich_of_dist_closedBall_lt hR_nn
        (hδ_pos k).le (hδ_lt k).le hdist'
      have hM_sub : (M : Set E) ⊆ Metric.closedBall (0 : E) (R + δ k) := by
        rw [← ConvexBody.coe_closedBall (0 : E) _ (add_nonneg hR_nn (hδ_pos k).le)]
        exact h_hi
      have hM_polar_sub : InnerProductSpace.oneSidedPolar (M : Set E) ⊆
          Metric.closedBall (0 : E) ((R - δ k)⁻¹) := by
        rw [← InnerProductSpace.oneSidedPolar_closedBall (sub_pos.mpr (hδ_lt k))]
        have hlo_set : Metric.closedBall (0 : E) (R - δ k) ⊆ (M : Set E) := by
          rw [← ConvexBody.coe_closedBall (0 : E) _ (sub_nonneg.mpr (hδ_lt k).le)]
          exact h_lo
        exact InnerProductSpace.oneSidedPolar_antitone hlo_set
      have hsmul_M : α • (M : Set E) ⊆ Metric.closedBall (0 : E) (α * (R + δ k)) :=
        (Set.smul_set_mono hM_sub).trans_eq <| by
          rw [smul_closedBall α (0 : E) (add_nonneg hR_nn (hδ_pos k).le), smul_zero,
            Real.norm_of_nonneg hα.le]
      have hsmul_M_polar : α • InnerProductSpace.oneSidedPolar (M : Set E) ⊆
          Metric.closedBall (0 : E) (α / (R - δ k)) :=
        (Set.smul_set_mono hM_polar_sub).trans_eq <| by
          rw [smul_closedBall α (0 : E) (inv_nonneg.mpr (sub_nonneg.mpr (hδ_lt k).le)),
            smul_zero, Real.norm_of_nonneg hα.le, div_eq_mul_inv]
      have h1 : stdGaussian E (α • (K : Set E)) ≤
          stdGaussian E (Metric.closedBall (0 : E) (α * (R + δ k))) :=
        (stdGaussian_smul_le_smul_iteratedSteinerSymmetral K u hα n).trans
          (measure_mono hsmul_M)
      have h2 : stdGaussian E (α • (K.polarBody hK_int : Set E)) ≤
          stdGaussian E (Metric.closedBall (0 : E) (α / (R - δ k))) := by
        rw [ConvexBody.coe_polarBody]
        exact (stdGaussian_smul_oneSidedPolar_le_iteratedSteinerSymmetral hK_sym u hα n).trans
          (measure_mono hsmul_M_polar)
      exact mul_le_mul' h1 h2
    have hδ_lim : Tendsto δ atTop (𝓝 0) := by
      simpa only [div_zero] using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hr1 : Tendsto (fun k : ℕ ↦ α * (R + δ k)) atTop (𝓝 (α * R)) := by
      simpa only [add_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.add hδ_lim)
    have hr2 : Tendsto (fun k : ℕ ↦ α / (R - δ k)) atTop (𝓝 (α / R)) := by
      have hRnz : R - 0 ≠ 0 := by simpa only [sub_zero] using hR_pos.ne'
      have hdiv : Tendsto (fun k : ℕ ↦ α / (R - δ k)) atTop (𝓝 (α / (R - 0))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.sub hδ_lim) hRnz
      simpa only [sub_zero] using hdiv
    have hmul_lim := ENNReal.Tendsto.mul
      (((continuous_stdGaussian_closedBall E).continuousAt.tendsto).comp hr1)
      (Or.inr (measure_ne_top _ _))
      (((continuous_stdGaussian_closedBall E).continuousAt.tendsto).comp hr2)
      (Or.inr (measure_ne_top _ _))
    exact (ge_of_tendsto hmul_lim (Eventually.of_forall hbound)).trans
      (stdGaussian_closedBall_mul_div_le_sq hα hR_pos)

/-- Unscaled (`α = 1`) Gaussian Blaschke–Santaló inequality for origin-symmetric convex bodies. -/
theorem stdGaussian_mul_polarBody_le {K : ConvexBody E}
    (hK_sym : ∀ x ∈ K, -x ∈ K) (hK_int : (0 : E) ∈ interior (K : Set E)) :
    stdGaussian E (K : Set E) * stdGaussian E (K.polarBody hK_int : Set E) ≤
      stdGaussian E (Metric.closedBall (0 : E) 1) ^ 2 := by
  simpa using stdGaussian_smul_mul_polarBody_le hK_sym hK_int zero_lt_one

private lemma stdGaussian_closure_eq_of_convex {S : Set E} (hS_conv : Convex ℝ S) :
    stdGaussian E (closure S) = stdGaussian E S := by
  refine le_antisymm ?_ (measure_mono subset_closure)
  have hsub : closure S ⊆ S ∪ frontier S := fun x hx ↦ by
    by_cases hxS : x ∈ S
    · exact Or.inl hxS
    · exact Or.inr ⟨hx, fun hx_int ↦ hxS (interior_subset hx_int)⟩
  have hfr : stdGaussian E (frontier S) = 0 :=
    stdGaussian_null_of_volume_null (hS_conv.addHaar_frontier volume)
  calc stdGaussian E (closure S)
      ≤ stdGaussian E (S ∪ frontier S) := measure_mono hsub
    _ ≤ stdGaussian E S + stdGaussian E (frontier S) := measure_union_le _ _
    _ = stdGaussian E S := by rw [hfr, add_zero]

/-- **Gaussian Blaschke–Santaló inequality for arbitrary centrally symmetric convex sets**
(`ℝ≥0∞`, scaled form): for any `L : Set E` that is convex and origin-symmetric (without
compactness, boundedness, measurability, or interior assumptions) and any `α > 0`,
`stdGaussian E (α • L) * stdGaussian E (α • InnerProductSpace.oneSidedPolar L)` is at most
`stdGaussian E (Metric.closedBall (0 : E) α) ^ 2`. -/
theorem stdGaussian_smul_mul_oneSidedPolar_le_of_convex_symmetric {L : Set E}
    (hL_conv : Convex ℝ L) (hL_sym : ∀ x ∈ L, -x ∈ L) {α : ℝ} (hα : 0 < α) :
    stdGaussian E (α • L) * stdGaussian E (α • InnerProductSpace.oneSidedPolar L) ≤
      stdGaussian E (Metric.closedBall (0 : E) α) ^ 2 := by
  rcases L.eq_empty_or_nonempty with rfl | hL_ne
  · simp
  · by_cases hL_int : (interior L).Nonempty
    · have h0_int : (0 : E) ∈ interior L := by
        obtain ⟨x₀, hx₀⟩ := hL_int
        have himg : (Homeomorph.neg E) '' L ⊆ L := by
          rintro _ ⟨y, hy, rfl⟩; exact hL_sym y hy
        have hx₀_neg : -x₀ ∈ interior L := by
          have hmem : -x₀ ∈ (Homeomorph.neg E) '' interior L := ⟨x₀, hx₀, rfl⟩
          rw [(Homeomorph.neg E).image_interior] at hmem
          exact interior_mono himg hmem
        have hmid : (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • (-x₀) ∈ interior L :=
          hL_conv.interior hx₀ hx₀_neg (by norm_num) (by norm_num) (by norm_num)
        simpa [smul_neg] using hmid
      let C : Set E := closure L
      have hC_conv : Convex ℝ C := hL_conv.closure
      have hC_sym : ∀ x ∈ C, -x ∈ C := fun x hx ↦ by
        have himg : (- · : E → E) '' L ⊆ L := by rintro _ ⟨y, hy, rfl⟩; exact hL_sym y hy
        exact closure_mono himg (image_closure_subset_closure_image continuous_neg ⟨x, hx, rfl⟩)
      have h0C_int : (0 : E) ∈ interior C := interior_mono subset_closure h0_int
      have h0L : (0 : E) ∈ L := interior_subset h0_int
      have hpolar_eq : InnerProductSpace.oneSidedPolar C = InnerProductSpace.oneSidedPolar L := by
        have hcc : closure (convexHull ℝ (insert (0 : E) L)) = C := by
          rw [insert_eq_of_mem h0L, hL_conv.convexHull_eq]
        rw [← hcc, InnerProductSpace.oneSidedPolar_closure_convexHull_insert_zero]
      have hgauss_L_eq : stdGaussian E (α • L) = stdGaussian E (α • C) := by
        have hcl : closure (α • L) = α • C := by
          change closure ((Homeomorph.smulOfNeZero α hα.ne') '' L) =
            (Homeomorph.smulOfNeZero α hα.ne') '' closure L
          exact ((Homeomorph.smulOfNeZero α hα.ne').image_closure L).symm
        rw [← hcl, stdGaussian_closure_eq_of_convex (hL_conv.smul α)]
      let K : ℕ → ConvexBody E := fun m ↦
        ⟨C ∩ Metric.closedBall (0 : E) ((m : ℝ) + 1),
          hC_conv.inter (convex_closedBall 0 _),
          (isCompact_closedBall 0 _).of_isClosed_subset
            (isClosed_closure.inter isClosed_closedBall) inter_subset_right,
          ⟨0, subset_closure h0L, Metric.mem_closedBall_self (by positivity)⟩⟩
      have hK_sym : ∀ m (x : E), x ∈ K m → -x ∈ K m := fun m x hx ↦
        ⟨hC_sym x hx.1, by simpa [mem_closedBall_zero_iff] using hx.2⟩
      have hK_int : ∀ m, (0 : E) ∈ interior (K m : Set E) := fun m ↦ by
        change (0 : E) ∈ interior (C ∩ Metric.closedBall (0 : E) ((m : ℝ) + 1))
        rw [interior_inter]
        exact ⟨h0C_int,
          mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 (by positivity))⟩
      have hK_iUnion : (⋃ m : ℕ, α • (K m : Set E)) = α • C := by
        ext z
        simp only [Set.mem_iUnion, Set.mem_smul_set_iff_inv_smul_mem₀ hα.ne']
        refine ⟨fun ⟨_, hm⟩ ↦ hm.1, fun hz ↦ ?_⟩
        obtain ⟨m, hm⟩ := exists_nat_ge ‖α⁻¹ • z‖
        exact ⟨m, hz, mem_closedBall_zero_iff.mpr (hm.trans (by linarith))⟩
      have hP_iInter :
          (⋂ m : ℕ, α • InnerProductSpace.oneSidedPolar (K m : Set E)) =
            α • InnerProductSpace.oneSidedPolar C := by
        ext z
        simp only [Set.mem_iInter, Set.mem_smul_set_iff_inv_smul_mem₀ hα.ne',
          InnerProductSpace.mem_oneSidedPolar]
        refine ⟨fun h x hxC ↦ ?_, fun h _ x hx ↦ h x hx.1⟩
        obtain ⟨m, hm⟩ := exists_nat_ge ‖x‖
        exact h m x ⟨hxC, mem_closedBall_zero_iff.mpr (hm.trans (by linarith))⟩
      have htK : Tendsto (fun m ↦ stdGaussian E (α • (K m : Set E))) atTop
          (𝓝 (stdGaussian E (α • C))) := by
        rw [← hK_iUnion]
        exact tendsto_measure_iUnion_atTop fun m n hmn ↦
          Set.smul_set_mono
            (inter_subset_inter_right _ (Metric.closedBall_subset_closedBall (by gcongr)))
      have htP : Tendsto (fun m ↦ stdGaussian E (α • InnerProductSpace.oneSidedPolar (K m : Set E)))
          atTop (𝓝 (stdGaussian E (α • InnerProductSpace.oneSidedPolar C))) := by
        rw [← hP_iInter]
        exact tendsto_measure_iInter_atTop
          (fun m ↦ (isClosed_smul_oneSidedPolar (K m : Set E) hα).measurableSet.nullMeasurableSet)
          (fun m n hmn ↦ Set.smul_set_mono (InnerProductSpace.oneSidedPolar_antitone
            (inter_subset_inter_right _ (Metric.closedBall_subset_closedBall (by gcongr)))))
          ⟨0, measure_ne_top _ _⟩
      have ht_mul := ENNReal.Tendsto.mul htK (Or.inr (measure_ne_top _ _))
        htP (Or.inr (measure_ne_top _ _))
      have hbound_m : ∀ m : ℕ,
          stdGaussian E (α • (K m : Set E)) *
              stdGaussian E (α • InnerProductSpace.oneSidedPolar (K m : Set E)) ≤
            stdGaussian E (Metric.closedBall (0 : E) α) ^ 2 := fun m ↦ by
        simpa only [ConvexBody.coe_polarBody] using
          stdGaussian_smul_mul_polarBody_le (hK_sym m) (hK_int m) hα
      rw [hgauss_L_eq, ← hpolar_eq]
      exact le_of_tendsto ht_mul (Eventually.of_forall hbound_m)
    · have hM_notInt : ¬ (interior (α • L)).Nonempty := by
        rintro ⟨y, hy⟩
        have heq : (Homeomorph.smulOfNeZero α hα.ne') '' interior L = interior (α • L) :=
          (Homeomorph.smulOfNeZero α hα.ne').image_interior L
        rw [← heq] at hy
        obtain ⟨x, hx, -⟩ := hy
        exact hL_int ⟨x, hx⟩
      have hspan : affineSpan ℝ (α • L) ≠ ⊤ :=
        mt (Convex.interior_nonempty_iff_affineSpan_eq_top (hL_conv.smul α)).mpr hM_notInt
      have hvol0 : volume (α • L) = 0 :=
        measure_mono_null (subset_affineSpan ℝ (α • L))
          (Measure.addHaar_affineSubspace volume (affineSpan ℝ (α • L)) hspan)
      rw [stdGaussian_null_of_volume_null hvol0, zero_mul]
      exact zero_le

/-- **Gaussian Blaschke–Santaló inequality (`ℝ≥0∞`, `α • closedBall 0 1` form)**:
for any convex origin-symmetric set `L : Set E` and `α > 0`,
`stdGaussian E (α • L) * stdGaussian E (α • InnerProductSpace.oneSidedPolar L)` is at most
`stdGaussian E (α • Metric.closedBall (0 : E) 1) ^ 2`. -/
theorem stdGaussian_smul_mul_oneSidedPolar_le_smul_unitBall {L : Set E}
    (hL_conv : Convex ℝ L) (hL_sym : ∀ x ∈ L, -x ∈ L) {α : ℝ} (hα : 0 < α) :
    stdGaussian E (α • L) * stdGaussian E (α • InnerProductSpace.oneSidedPolar L) ≤
      stdGaussian E (α • Metric.closedBall (0 : E) 1) ^ 2 := by
  have hball : α • Metric.closedBall (0 : E) 1 = Metric.closedBall (0 : E) α := by
    rw [smul_closedBall α (0 : E) zero_le_one, smul_zero, Real.norm_of_nonneg hα.le, mul_one]
  rw [hball]
  exact stdGaussian_smul_mul_oneSidedPolar_le_of_convex_symmetric hL_conv hL_sym hα

/-- **Gaussian Blaschke–Santaló inequality (real, scaled form)**:
for any convex origin-symmetric set `L : Set E` and `α > 0`,
`(stdGaussian E).real (α • L) * (stdGaussian E).real (α • InnerProductSpace.oneSidedPolar L)`
is at most `(stdGaussian E).real (Metric.closedBall (0 : E) α) ^ 2`. -/
theorem stdGaussian_real_smul_mul_oneSidedPolar_le_of_convex_symmetric {L : Set E}
    (hL_conv : Convex ℝ L) (hL_sym : ∀ x ∈ L, -x ∈ L) {α : ℝ} (hα : 0 < α) :
    (stdGaussian E).real (α • L) *
        (stdGaussian E).real (α • InnerProductSpace.oneSidedPolar L) ≤
      (stdGaussian E).real (Metric.closedBall (0 : E) α) ^ 2 := by
  have h := stdGaussian_smul_mul_oneSidedPolar_le_of_convex_symmetric hL_conv hL_sym hα
  have hto := ENNReal.toReal_mono (ENNReal.pow_ne_top (measure_ne_top _ _)) h
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_pow] using hto

/-- **Gaussian Blaschke–Santaló inequality (`ℝ≥0∞` form)**:
for any convex origin-symmetric set `L : Set E` (without compactness, boundedness, measurability,
or interior assumptions),
`stdGaussian E L * stdGaussian E (InnerProductSpace.oneSidedPolar L)` is at most
`stdGaussian E (Metric.closedBall (0 : E) 1) ^ 2`. -/
theorem stdGaussian_mul_oneSidedPolar_le_of_convex_symmetric {L : Set E}
    (hL_conv : Convex ℝ L) (hL_sym : ∀ x ∈ L, -x ∈ L) :
    stdGaussian E L * stdGaussian E (InnerProductSpace.oneSidedPolar L) ≤
      stdGaussian E (Metric.closedBall (0 : E) 1) ^ 2 := by
  simpa using stdGaussian_smul_mul_oneSidedPolar_le_of_convex_symmetric hL_conv hL_sym zero_lt_one

/-- **Gaussian Blaschke–Santaló inequality (real form)**:
for any convex origin-symmetric set `L : Set E`,
`(stdGaussian E).real L * (stdGaussian E).real (InnerProductSpace.oneSidedPolar L)` is at most
`(stdGaussian E).real (Metric.closedBall (0 : E) 1) ^ 2`. -/
theorem stdGaussian_real_mul_oneSidedPolar_le_of_convex_symmetric {L : Set E}
    (hL_conv : Convex ℝ L) (hL_sym : ∀ x ∈ L, -x ∈ L) :
    (stdGaussian E).real L * (stdGaussian E).real (InnerProductSpace.oneSidedPolar L) ≤
      (stdGaussian E).real (Metric.closedBall (0 : E) 1) ^ 2 := by
  simpa using stdGaussian_real_smul_mul_oneSidedPolar_le_of_convex_symmetric
    hL_conv hL_sym zero_lt_one

end GaussianSantalo

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Equality witness**: for `L = Metric.closedBall (0 : E) 1`, `L` is convex and
origin-symmetric, `oneSidedPolar L = L`, and exact equality holds in the Gaussian Blaschke–Santaló
inequality for every `α > 0` (and in particular at `α = 1`). -/
theorem gaussianSantalo_closedBall_equality_witness (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    {α : ℝ} (hα : 0 < α) :
    let L : Set E := Metric.closedBall (0 : E) 1
    Convex ℝ L ∧ (∀ x ∈ L, -x ∈ L) ∧ InnerProductSpace.oneSidedPolar L = L ∧
      (stdGaussian E (α • L) * stdGaussian E (α • InnerProductSpace.oneSidedPolar L) =
        stdGaussian E (Metric.closedBall (0 : E) α) ^ 2) ∧
      ((stdGaussian E).real (α • L) *
          (stdGaussian E).real (α • InnerProductSpace.oneSidedPolar L) =
        (stdGaussian E).real (Metric.closedBall (0 : E) α) ^ 2) := by
  intro L
  have hconv : Convex ℝ L := convex_closedBall 0 1
  have hsym : ∀ x ∈ L, -x ∈ L := fun x hx ↦ by simpa [L, mem_closedBall_zero_iff] using hx
  have hpolar : InnerProductSpace.oneSidedPolar L = L := by
    rw [show L = Metric.closedBall (0 : E) 1 from rfl,
      InnerProductSpace.oneSidedPolar_closedBall zero_lt_one, inv_one]
  have hball : α • L = Metric.closedBall (0 : E) α := by
    rw [show L = Metric.closedBall (0 : E) 1 from rfl, smul_closedBall α (0 : E) zero_le_one,
      smul_zero, Real.norm_of_nonneg hα.le, mul_one]
  refine ⟨hconv, hsym, hpolar, ?_, ?_⟩
  · rw [hpolar, hball, sq]
  · rw [hpolar, hball, sq]

private lemma stdGaussian_real_closedBall_eq {r : ℝ} (hr : 0 ≤ r) :
    stdGaussian ℝ (Metric.closedBall (0 : ℝ) r) =
      ENNReal.ofReal ((√(2 * π))⁻¹ * (2 * ∫ x in (0 : ℝ)..r, Real.exp (-x ^ 2 / 2))) := by
  rw [stdGaussian_real_eq_gaussianReal, gaussianReal_apply_eq_integral 0 one_ne_zero,
    Real.closedBall_eq_Icc, zero_sub, zero_add, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hcont : Continuous fun x : ℝ ↦ Real.exp (-x ^ 2 / 2) := by fun_prop
  have h_eq :
      (∫ x in (-r)..r, gaussianPDFReal 0 1 x) =
        (√(2 * π))⁻¹ * (2 * ∫ x in (0 : ℝ)..r, Real.exp (-x ^ 2 / 2)) := by
    have hfun : (fun x : ℝ ↦ gaussianPDFReal 0 1 x) =
        fun x : ℝ ↦ (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) := funext fun x ↦ by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one, neg_div]
    rw [hfun, intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (-r) 0) (hcont.intervalIntegrable 0 r)]
    have hneg : (∫ x in (-r)..0, Real.exp (-x ^ 2 / 2)) =
        ∫ x in (0 : ℝ)..r, Real.exp (-x ^ 2 / 2) := by
      have h := intervalIntegral.integral_comp_neg (f := fun x : ℝ ↦ Real.exp (-x ^ 2 / 2))
        (a := -r) (b := 0)
      simpa only [neg_sq, neg_neg, neg_zero] using h
    rw [hneg]
    ring
  rw [h_eq]

/-- **Strict inequality witness on `ℝ`**: for `L = Metric.closedBall (0 : ℝ) 2 = [-2, 2]`, `L` is
convex, origin-symmetric, and contains `0` in its interior, with
`InnerProductSpace.oneSidedPolar L = Metric.closedBall (0 : ℝ) (1 / 2)`, and the Gaussian
Blaschke–Santaló inequality holds strictly in both `ℝ≥0∞` and `.real` forms. -/
theorem gaussianSantalo_real_strict_witness :
    let L : Set ℝ := Metric.closedBall (0 : ℝ) 2
    Convex ℝ L ∧ (∀ x ∈ L, -x ∈ L) ∧ (0 : ℝ) ∈ interior L ∧
      InnerProductSpace.oneSidedPolar L = Metric.closedBall (0 : ℝ) (1 / 2) ∧
      (stdGaussian ℝ L * stdGaussian ℝ (InnerProductSpace.oneSidedPolar L) <
        stdGaussian ℝ (Metric.closedBall (0 : ℝ) 1) ^ 2) ∧
      ((stdGaussian ℝ).real L * (stdGaussian ℝ).real (InnerProductSpace.oneSidedPolar L) <
        (stdGaussian ℝ).real (Metric.closedBall (0 : ℝ) 1) ^ 2) := by
  intro L
  have hconv : Convex ℝ L := convex_closedBall 0 2
  have hsym : ∀ x ∈ L, -x ∈ L := fun x hx ↦ by simpa [L, mem_closedBall_zero_iff] using hx
  have hint : (0 : ℝ) ∈ interior L :=
    mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 (by norm_num))
  have hpolar : InnerProductSpace.oneSidedPolar L = Metric.closedBall (0 : ℝ) (1 / 2) := by
    rw [show L = Metric.closedBall (0 : ℝ) 2 from rfl,
      InnerProductSpace.oneSidedPolar_closedBall (by norm_num), one_div]
  let I : ℝ → ℝ := fun r ↦ ∫ x in (0 : ℝ)..r, Real.exp (-x ^ 2 / 2)
  have hcont : Continuous fun x : ℝ ↦ Real.exp (-x ^ 2 / 2) := by fun_prop
  have hI_nn : ∀ {r : ℝ}, 0 ≤ r → 0 ≤ I r := fun {r} hr ↦
    intervalIntegral.integral_nonneg hr fun _ _ ↦ (Real.exp_pos _).le
  have hI_half_le : I (1 / 2) ≤ 1 / 2 := by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := 1 / 2) (by norm_num)
      (hcont.intervalIntegrable 0 (1 / 2)) (continuous_const.intervalIntegrable 0 (1 / 2))
      fun x _ ↦ Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    simpa [I] using h1
  have hI_one_ge : 5 / 6 ≤ I 1 := by
    have hpoly : IntervalIntegrable (fun x : ℝ ↦ 1 - x ^ 2 / 2) volume 0 1 :=
      (continuous_const.sub ((continuous_pow 2).div_const 2)).intervalIntegrable 0 1
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := 1) (by norm_num)
      hpoly (hcont.intervalIntegrable 0 1) fun x _ ↦ by
        have h := Real.add_one_le_exp (-x ^ 2 / 2)
        linarith
    have hval : ∫ x in (0 : ℝ)..1, (1 - x ^ 2 / 2) = 5 / 6 := by
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1)
        (((continuous_pow 2).div_const 2).intervalIntegrable 0 1),
        intervalIntegral.integral_const, intervalIntegral.integral_div, integral_pow]
      norm_num
    linarith
  have hexp_half : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
    have h := Real.add_one_le_exp (1 / 2 : ℝ)
    rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have hexp_one : Real.exp (-1 : ℝ) ≤ 2 / 5 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, pow_zero, pow_one,
      Nat.cast_one, Nat.cast_ofNat, div_one] at hsum
    rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by norm_num at hsum ⊢; linarith)
  have hI_two_le : I 2 ≤ I 1 + 8 / 15 := by
    have hsplit1 : I 2 = I 1 + ∫ x in (1 : ℝ)..2, Real.exp (-x ^ 2 / 2) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 1) (hcont.intervalIntegrable 1 2)).symm
    have hsplit2 : (∫ x in (1 : ℝ)..2, Real.exp (-x ^ 2 / 2)) =
        (∫ x in (1 : ℝ)..(3 / 2), Real.exp (-x ^ 2 / 2)) +
          (∫ x in (3 / 2 : ℝ)..2, Real.exp (-x ^ 2 / 2)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 1 (3 / 2)) (hcont.intervalIntegrable (3 / 2) 2)).symm
    have hb1 : (∫ x in (1 : ℝ)..(3 / 2), Real.exp (-x ^ 2 / 2)) ≤ 1 / 3 := by
      have hm := intervalIntegral.integral_mono_on (μ := volume) (a := 1) (b := 3 / 2) (by norm_num)
        (hcont.intervalIntegrable 1 (3 / 2)) (continuous_const.intervalIntegrable 1 (3 / 2))
        fun x hx ↦ by
          have hsq : -x ^ 2 / 2 ≤ -(1 / 2 : ℝ) := by nlinarith [hx.1]
          exact (Real.exp_le_exp.mpr hsq).trans hexp_half
      simpa using hm.trans_eq (by norm_num)
    have hb2 : (∫ x in (3 / 2 : ℝ)..2, Real.exp (-x ^ 2 / 2)) ≤ 1 / 5 := by
      have hm := intervalIntegral.integral_mono_on (μ := volume) (a := 3 / 2) (b := 2) (by norm_num)
        (hcont.intervalIntegrable (3 / 2) 2) (continuous_const.intervalIntegrable (3 / 2) 2)
        fun x hx ↦ by
          have hsq : -x ^ 2 / 2 ≤ (-1 : ℝ) := by nlinarith [hx.1]
          exact (Real.exp_le_exp.mpr hsq).trans hexp_one
      simpa using hm.trans_eq (by norm_num)
    linarith
  have hI_strict : I 2 * I (1 / 2) < I 1 ^ 2 := by
    have h1 : I 2 * I (1 / 2) ≤ (I 1 + 8 / 15) * (1 / 2) :=
      mul_le_mul hI_two_le hI_half_le (hI_nn (by norm_num))
        (by linarith [hI_nn (by norm_num : (0 : ℝ) ≤ 1)])
    have h2 : (I 1 + 8 / 15) * (1 / 2) < I 1 ^ 2 := by
      have hid : I 1 ^ 2 - (I 1 + 8 / 15) * (1 / 2) =
          (I 1 - 5 / 6) * (I 1 + 1 / 3) + 1 / 90 := by ring
      have hpos : 0 < (I 1 - 5 / 6) * (I 1 + 1 / 3) + 1 / 90 := by nlinarith
      linarith
    exact lt_of_le_of_lt h1 h2
  set C : ℝ := (√(2 * π))⁻¹ * 2
  have hC_pos : 0 < C := by positivity
  have hstrict_real_val : (C * I 2) * (C * I (1 / 2)) < (C * I 1) ^ 2 := by
    have hC2 : 0 < C ^ 2 := sq_pos_of_pos hC_pos
    calc (C * I 2) * (C * I (1 / 2))
        = C ^ 2 * (I 2 * I (1 / 2)) := by ring
      _ < C ^ 2 * I 1 ^ 2 := mul_lt_mul_of_pos_left hI_strict hC2
      _ = (C * I 1) ^ 2 := by ring
  have hL_eq : stdGaussian ℝ L = ENNReal.ofReal (C * I 2) := by
    simpa [C, I, mul_assoc] using stdGaussian_real_closedBall_eq (by norm_num : (0 : ℝ) ≤ 2)
  have hP_eq :
      stdGaussian ℝ (InnerProductSpace.oneSidedPolar L) = ENNReal.ofReal (C * I (1 / 2)) := by
    rw [hpolar]
    simpa [C, I, mul_assoc] using stdGaussian_real_closedBall_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hB_eq : stdGaussian ℝ (Metric.closedBall (0 : ℝ) 1) = ENNReal.ofReal (C * I 1) := by
    simpa [C, I, mul_assoc] using stdGaussian_real_closedBall_eq (by norm_num : (0 : ℝ) ≤ 1)
  have hstrict_enn :
      stdGaussian ℝ L * stdGaussian ℝ (InnerProductSpace.oneSidedPolar L) <
        stdGaussian ℝ (Metric.closedBall (0 : ℝ) 1) ^ 2 := by
    rw [hL_eq, hP_eq, hB_eq,
      ← ENNReal.ofReal_mul (mul_nonneg hC_pos.le (hI_nn (by norm_num))),
      ← ENNReal.ofReal_pow (mul_nonneg hC_pos.le (hI_nn (by norm_num)))]
    exact (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos (by nlinarith : 0 < C * I 1))).mpr
      hstrict_real_val
  have hstrict_real :
      (stdGaussian ℝ).real L * (stdGaussian ℝ).real (InnerProductSpace.oneSidedPolar L) <
        (stdGaussian ℝ).real (Metric.closedBall (0 : ℝ) 1) ^ 2 := by
    have hB_fin : (stdGaussian ℝ (Metric.closedBall (0 : ℝ) 1) ^ 2) ≠ ⊤ :=
      ENNReal.pow_ne_top (measure_ne_top _ _)
    have hto := (ENNReal.toReal_lt_toReal
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) hB_fin).mpr hstrict_enn
    simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_pow] using hto
  exact ⟨hconv, hsym, hint, hpolar, hstrict_enn, hstrict_real⟩

end Witnesses

end ProbabilityTheory

