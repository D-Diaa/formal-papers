module

public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import Mathlib.Analysis.Calculus.Gradient.Basic

import PaperLib.Analysis.MvPolynomial.CircleZonal
import PaperLib.Geometry.Convex.StarBody
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Normalized $p$-Cosine Transform, Even Harmonic Eigenvalues, and Spherical Gradient Eigenvalues

On the unit sphere $\mathbb{S}^{n-1} \subset \mathbb{R}^n$
(`Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1`) equipped with polar surface measure
`volume.toSphere`, we develop the normalized spherical mean, the zonal $p$-cosine moment and
normalized $p$-cosine transform, exact even spherical-harmonic Funk–Hecke eigenvalues with their
quadratic decay bound, and the spherical gradient $L^2$ eigenvalue identity for harmonic homogeneous
polynomials.

## Main declarations

1. **Normalized spherical mean**: `MvPolynomial.sphericalMean`,
   `MvPolynomial.sphericalMean_def`, `MvPolynomial.sphericalMean_zero`,
   `MvPolynomial.sphericalMean_const`, `MvPolynomial.sphericalMean_add`,
   `MvPolynomial.sphericalMean_sub`, `MvPolynomial.sphericalMean_smul`,
   `MvPolynomial.mul_sphericalMean_eq_integral`,
   `MvPolynomial.sphericalMean_sphericalHarmonic_eq_zero`.
2. **Zonal $p$-cosine moment and normalized $p$-cosine transform**:
   `MvPolynomial.cosineMoment`, `MvPolynomial.cosineMoment_def`,
   `MvPolynomial.cosineMoment_eq_of_mem_sphere`, `MvPolynomial.cosineMoment_pos`,
   `MvPolynomial.cosineTransform`, `MvPolynomial.cosineTransform_def`,
   `MvPolynomial.cosineTransform_eq_div_single`, `MvPolynomial.cosineTransform_const`,
   `MvPolynomial.cosineTransform_one`, `MvPolynomial.cosineTransform_add`,
   `MvPolynomial.cosineTransform_sub`, `MvPolynomial.cosineTransform_smul`,
   `MvPolynomial.abs_cosineTransform_le_of_forall_abs_le`,
   `MvPolynomial.continuous_cosineTransform`, `MvPolynomial.sphericalMean_cosineTransform`.
3. **Even spherical-harmonic Funk–Hecke eigenvalues**:
   `MvPolynomial.cosineEigenvalue`, `MvPolynomial.cosineEigenvalue_def`,
   `MvPolynomial.cosineEigenvalue_zero`, `MvPolynomial.cosineEigenvalue_succ`,
   `MvPolynomial.cosineEigenvalue_one`, `MvPolynomial.cosineEigenvalue_eq_zero_of_even`,
   `MvPolynomial.exists_abs_cosineEigenvalue_le_div_sq`,
   `MvPolynomial.cosineTransform_sphericalHarmonic_even`.
4. **Spherical gradient $L^2$ eigenvalue identity**:
   `MvPolynomial.homogZeroExt`, `MvPolynomial.homogZeroExt_def`,
   `MvPolynomial.homogZeroExt_sphere`, `MvPolynomial.homogZeroExt_smul_of_pos`,
   `MvPolynomial.contDiffOn_homogZeroExt`, `MvPolynomial.inner_gradient_homogZeroExt_self`,
   `MvPolynomial.gradient_homogZeroExt_smul_of_pos`,
   `MvPolynomial.integral_norm_gradient_homogZeroExt_sq`.
5. **Concrete non-vacuity witnesses**:
   `MvPolynomial.cosineEigenvalue_three_two_one`,
   `MvPolynomial.cosineTransform_fin_three_sub_sq_witness`,
   `MvPolynomial.cosineTransform_fin_two_sub_sq_witness`,
   `MvPolynomial.integral_norm_gradient_homogZeroExt_sq_fin_three_witness`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set TauCeti TauCeti.Probability
open scoped ENNReal RealInnerProductSpace Topology Gradient

namespace MvPolynomial

private abbrev 𝔼 (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev 𝕊 (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1

private abbrev σₛ (n : ℕ) :=
  MeasureTheory.Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))

private lemma isFiniteMeasure_toSphere (n : ℕ) : IsFiniteMeasure (σₛ n) :=
  ⟨by rw [TauCeti.toSphere_volume_apply_univ]; exact ENNReal.ofReal_lt_top⟩

/-! ### Section 1: Normalized spherical mean -/

section SphericalMean

/-- Normalized spherical mean $\langle q \rangle_\sigma = \sigma(\mathbb{S}^{n-1})^{-1}
\int_{\mathbb{S}^{n-1}} q\,d\sigma$ on the Euclidean unit sphere. -/
def sphericalMean {n : ℕ}
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) : ℝ :=
  ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ)⁻¹ *
    ∫ u, q u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- Definitional unfolding of `MvPolynomial.sphericalMean`. -/
theorem sphericalMean_def {n : ℕ}
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    sphericalMean q =
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ)⁻¹ *
        ∫ u, q u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := rfl

@[simp, grind =]
theorem sphericalMean_zero (n : ℕ) :
    sphericalMean (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (0 : ℝ)) = 0 := by
  simp [sphericalMean_def]

/-- For `1 ≤ n`, the normalized spherical mean of a constant function is that constant. -/
theorem sphericalMean_const {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    sphericalMean (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ c) = c := by
  have hfin := isFiniteMeasure_toSphere n
  have harea : 0 < (σₛ n).real univ := by
    rw [toSphere_volume_real_univ hn]; exact sphereSurfaceArea_pos hn
  rw [sphericalMean_def, integral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ harea.ne',
    one_mul]

/-- Additivity of `MvPolynomial.sphericalMean` for `volume.toSphere`-integrable functions. -/
theorem sphericalMean_add {n : ℕ}
    {q₁ q₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hq₁ : Integrable q₁ (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hq₂ : Integrable q₂ (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) :
    sphericalMean (fun u ↦ q₁ u + q₂ u) = sphericalMean q₁ + sphericalMean q₂ := by
  simp only [sphericalMean_def, integral_add hq₁ hq₂, mul_add]

/-- Subtractivity of `MvPolynomial.sphericalMean` for `volume.toSphere`-integrable functions. -/
theorem sphericalMean_sub {n : ℕ}
    {q₁ q₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hq₁ : Integrable q₁ (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hq₂ : Integrable q₂ (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) :
    sphericalMean (fun u ↦ q₁ u - q₂ u) = sphericalMean q₁ - sphericalMean q₂ := by
  simp only [sphericalMean_def, integral_sub hq₁ hq₂, mul_sub]

/-- Scalar homogeneity of `MvPolynomial.sphericalMean`. -/
theorem sphericalMean_smul {n : ℕ} (c : ℝ)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    sphericalMean (fun u ↦ c * q u) = c * sphericalMean q := by
  rw [sphericalMean_def, sphericalMean_def, integral_const_mul]; ring

/-- Multiplying `sphericalMean q` by surface area recovers the sphere integral (`1 ≤ n`). -/
theorem mul_sphericalMean_eq_integral {n : ℕ} (hn : 1 ≤ n)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ) *
        sphericalMean q =
      ∫ u, q u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have harea : 0 < (σₛ n).real univ := by
    rw [toSphere_volume_real_univ hn]; exact sphereSurfaceArea_pos hn
  rw [sphericalMean_def, ← mul_assoc, mul_inv_cancel₀ harea.ne', one_mul]

/-- Every spherical harmonic of degree `d ≥ 1` has normalized spherical mean `0`. -/
theorem sphericalMean_sphericalHarmonic_eq_zero {n d : ℕ} (hd : 1 ≤ d)
    (Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ))
    (hY : Y ∈ sphericalHarmonicSubmodule (Fin n) d) :
    sphericalMean Y = 0 := by
  rcases mem_sphericalHarmonicSubmodule_iff.mp hY with ⟨p, hp, hYp⟩
  have h1 : (1 : MvPolynomial (Fin n) ℝ) ∈ harmonicSubmodule (Fin n) ℝ 0 :=
    mem_harmonicSubmodule_iff.mpr ⟨isHomogeneous_one (Fin n) ℝ, by simpa using laplacian_C (1 : ℝ)⟩
  have horth := integral_sphereEval_mul_toSphere_eq_zero_of_ne h1 hp (by omega)
  have hint0 : ∫ u : 𝕊 n, Y u ∂(σₛ n) = 0 := by
    rw [← horth]; refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    have he1 : sphereEval (1 : MvPolynomial (Fin n) ℝ) u = 1 := by simp
    change Y u = sphereEval (1 : MvPolynomial (Fin n) ℝ) u * sphereEval p u
    rw [he1, one_mul, hYp]
  rw [sphericalMean_def, hint0, mul_zero]

end SphericalMean

/-! ### Section 2: Zonal $p$-cosine moment and normalized $p$-cosine transform -/

section CosineTransform

/-- Unnormalized zonal $p$-cosine moment
$\int_{\mathbb{S}^{n-1}} |\langle u, v \rangle|^p\,d\sigma(v)$ at direction $u$. -/
def cosineMoment {n : ℕ} (p : ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    |⟪(u : EuclideanSpace ℝ (Fin n)), (v : EuclideanSpace ℝ (Fin n))⟫| ^ p
    ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- Definitional unfolding of `MvPolynomial.cosineMoment`. -/
theorem cosineMoment_def {n : ℕ} (p : ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    cosineMoment p u =
      ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        |⟪(u : EuclideanSpace ℝ (Fin n)), (v : EuclideanSpace ℝ (Fin n))⟫| ^ p
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := rfl

/-- Rotational invariance of `cosineMoment p u` over the unit sphere. -/
theorem cosineMoment_eq_of_mem_sphere {n : ℕ} (p : ℝ)
    (u₁ u₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    cosineMoment p u₁ = cosineMoment p u₂ := by
  obtain ⟨T, hT⟩ := Convex.exists_linearIsometryEquiv_apply_eq
    ((norm_eq_of_mem_sphere u₁).trans (norm_eq_of_mem_sphere u₂).symm)
  let g : 𝕊 n → 𝕊 n := Subtype.map T fun x hx ↦ by simpa using hx
  have hmap : (σₛ n).map g = σₛ n := by rw [T.map_toSphere volume, T.measurePreserving.map_eq]
  have hf_meas : AEStronglyMeasurable
      (fun v : 𝕊 n ↦ |⟪(u₂ : 𝔼 n), (v : 𝔼 n)⟫| ^ p) ((σₛ n).map g) :=
    ((continuous_abs.comp ((continuous_const (y := (u₂ : 𝔼 n))).inner
      continuous_subtype_val)).measurable.pow_const p).aestronglyMeasurable
  calc cosineMoment p u₁
      = ∫ v : 𝕊 n, |⟪(u₂ : 𝔼 n), (g v : 𝔼 n)⟫| ^ p ∂(σₛ n) := by
        rw [cosineMoment_def]
        exact integral_congr_ae (ae_of_all _ fun v ↦ by
          dsimp only; have hgv : (g v : 𝔼 n) = T v.1 := rfl; rw [hgv, ← hT, T.inner_map_map])
    _ = ∫ v : 𝕊 n, |⟪(u₂ : 𝔼 n), (v : 𝔼 n)⟫| ^ p ∂((σₛ n).map g) :=
        (integral_map (T.continuous.measurable.subtype_map _).aemeasurable hf_meas).symm
    _ = cosineMoment p u₂ := by rw [hmap, ← cosineMoment_def]

/-- Strict positivity of `cosineMoment p u` for `0 ≤ p` and `u ∈ 𝕊^{n-1}`. -/
theorem cosineMoment_pos {n : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 < cosineMoment p u := by
  have hcont : Continuous (fun v : 𝕊 n ↦ |⟪(u : 𝔼 n), (v : 𝔼 n)⟫| ^ p) :=
    (continuous_abs.comp ((continuous_const (y := (u : 𝔼 n))).inner
      continuous_subtype_val)).rpow_const fun _ ↦ Or.inr hp
  have hne : |⟪(u : 𝔼 n), (u : 𝔼 n)⟫| ^ p ≠ 0 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u]; simp
  rw [cosineMoment_def]
  open scoped MvPolynomial in
  exact hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero (.of_compactSpace _)
    (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hne

/-- Normalized $p$-cosine transform:
$(\mathcal{T}_p q)(u) = M_{n,p}(u)^{-1}
\int_{\mathbb{S}^{n-1}} |\langle u, v \rangle|^p q(v)\,d\sigma(v)$. -/
def cosineTransform {n : ℕ} (p : ℝ)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  (cosineMoment p u)⁻¹ *
    ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      |⟪(u : EuclideanSpace ℝ (Fin n)), (v : EuclideanSpace ℝ (Fin n))⟫| ^ p * q v
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- Definitional unfolding of `MvPolynomial.cosineTransform`. -/
theorem cosineTransform_def {n : ℕ} (p : ℝ)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    cosineTransform p q u = (cosineMoment p u)⁻¹ *
      ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        |⟪(u : EuclideanSpace ℝ (Fin n)), (v : EuclideanSpace ℝ (Fin n))⟫| ^ p * q v
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := rfl

/-- Normalization of `cosineTransform p q u` using the first standard basis pole `e_0`. -/
theorem cosineTransform_eq_div_single {n : ℕ} (hn : 1 ≤ n) (p : ℝ)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    cosineTransform p q u =
      (∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        |⟪(u : EuclideanSpace ℝ (Fin n)), (v : EuclideanSpace ℝ (Fin n))⟫| ^ p * q v
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) /
      (∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        |⟪EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), (v : EuclideanSpace ℝ (Fin n))⟫| ^ p
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) := by
  let e₀ : 𝕊 n := ⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), by simp⟩
  rw [cosineTransform_def, cosineMoment_eq_of_mem_sphere p u e₀, cosineMoment_def, div_eq_inv_mul]

/-- The normalized $p$-cosine transform preserves constant functions (`0 ≤ p`). -/
@[simp]
theorem cosineTransform_const {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (c : ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    cosineTransform p (fun _ ↦ c) u = c := by
  have hm := cosineMoment_pos hp u
  rw [cosineTransform_def, integral_mul_const, ← cosineMoment_def, ← mul_assoc,
    inv_mul_cancel₀ hm.ne', one_mul]

/-- The normalized $p$-cosine transform maps `1` to `1` (`0 ≤ p`). -/
theorem cosineTransform_one {n : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    cosineTransform p (fun _ ↦ 1) u = 1 :=
  cosineTransform_const hp 1 u

private lemma integrable_abs_inner_rpow_mul {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (u : 𝕊 n)
    {q : 𝕊 n → ℝ} (hq : Integrable q (σₛ n)) :
    Integrable (fun v : 𝕊 n ↦ |⟪(u : 𝔼 n), (v : 𝔼 n)⟫| ^ p * q v) (σₛ n) := by
  refine hq.bdd_mul (c := 1) (((continuous_abs.comp (continuous_const.inner
    continuous_subtype_val)).rpow_const fun _ ↦ Or.inr hp).aestronglyMeasurable)
    (ae_of_all _ fun v ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
  have hle : |⟪(u : 𝔼 n), (v : 𝔼 n)⟫| ≤ 1 := by
    simpa [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere v] using
      abs_real_inner_le_norm (u : 𝔼 n) (v : 𝔼 n)
  exact Real.rpow_le_one (abs_nonneg _) hle hp

/-- Additivity of `cosineTransform p` on `volume.toSphere`-integrable functions (`0 ≤ p`). -/
theorem cosineTransform_add {n : ℕ} {p : ℝ} (hp : 0 ≤ p)
    {q₁ q₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hq₁ : Integrable q₁ (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hq₂ : Integrable q₂ (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    cosineTransform p (fun v ↦ q₁ v + q₂ v) u =
      cosineTransform p q₁ u + cosineTransform p q₂ u := by
  simp only [cosineTransform_def, mul_add]
  rw [integral_add (integrable_abs_inner_rpow_mul hp u hq₁)
    (integrable_abs_inner_rpow_mul hp u hq₂), mul_add]

/-- Subtractivity of `cosineTransform p` on `volume.toSphere`-integrable functions (`0 ≤ p`). -/
theorem cosineTransform_sub {n : ℕ} {p : ℝ} (hp : 0 ≤ p)
    {q₁ q₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hq₁ : Integrable q₁ (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hq₂ : Integrable q₂ (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    cosineTransform p (fun v ↦ q₁ v - q₂ v) u =
      cosineTransform p q₁ u - cosineTransform p q₂ u := by
  simp only [cosineTransform_def, mul_sub]
  rw [integral_sub (integrable_abs_inner_rpow_mul hp u hq₁)
    (integrable_abs_inner_rpow_mul hp u hq₂), mul_sub]

/-- Scalar homogeneity of `cosineTransform p`. -/
theorem cosineTransform_smul {n : ℕ} (p c : ℝ)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    cosineTransform p (fun v ↦ c * q v) u = c * cosineTransform p q u := by
  simp only [cosineTransform_def, show ∀ v : 𝕊 n,
      |⟪(u : 𝔼 n), (v : 𝔼 n)⟫| ^ p * (c * q v) = c * (|⟪(u : 𝔼 n), (v : 𝔼 n)⟫| ^ p * q v) from
    fun _ ↦ by ring, integral_const_mul]
  ring

/-- Uniform $L^\infty$ contraction of `cosineTransform p` (`0 ≤ p`). -/
theorem abs_cosineTransform_le_of_forall_abs_le {n : ℕ} {p : ℝ} (hp : 0 ≤ p)
    {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hq : Continuous q) {M : ℝ}
    (hM : ∀ v, |q v| ≤ M) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    |cosineTransform p q u| ≤ M := by
  have hm := cosineMoment_pos hp u
  have hfin := isFiniteMeasure_toSphere n
  have hcont_k : Continuous (fun v : 𝕊 n ↦ |⟪(u : 𝔼 n), (v : 𝔼 n)⟫| ^ p) :=
    (continuous_abs.comp (continuous_const.inner continuous_subtype_val)).rpow_const
      fun _ ↦ Or.inr hp
  have hint_M : Integrable (fun v : 𝕊 n ↦ |⟪(u : 𝔼 n), (v : 𝔼 n)⟫| ^ p * M) (σₛ n) :=
    (hcont_k.mul continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint_q : Integrable (fun v : 𝕊 n ↦ |⟪(u : 𝔼 n), (v : 𝔼 n)⟫| ^ p * q v) (σₛ n) :=
    (hcont_k.mul hq).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [cosineTransform_def, abs_mul, abs_of_pos (inv_pos.mpr hm)]
  calc (cosineMoment p u)⁻¹ * |∫ v : 𝕊 n, |⟪(u : 𝔼 n), (v : 𝔼 n)⟫| ^ p * q v ∂(σₛ n)|
      ≤ (cosineMoment p u)⁻¹ * ∫ v : 𝕊 n, |⟪(u : 𝔼 n), (v : 𝔼 n)⟫| ^ p * M ∂(σₛ n) := by
        gcongr
        refine abs_integral_le_integral_abs.trans (integral_mono hint_q.abs hint_M fun v ↦ ?_)
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
        exact mul_le_mul_of_nonneg_left (hM v) (Real.rpow_nonneg (abs_nonneg _) p)
    _ = M := by
        rw [integral_mul_const, ← cosineMoment_def, ← mul_assoc, inv_mul_cancel₀ hm.ne', one_mul]

/-- Continuity of `cosineTransform p q` for continuous `q` and `0 ≤ p`. -/
theorem continuous_cosineTransform {n : ℕ} {p : ℝ} (hp : 0 ≤ p)
    {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hq : Continuous q) :
    Continuous (cosineTransform p q) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (𝔼 0) := inferInstance
    have : IsEmpty (𝕊 0) :=
      ⟨fun u ↦ by simpa [Subsingleton.elim u.1 0] using norm_eq_of_mem_sphere u⟩
    exact continuous_of_discreteTopology
  · have hfin := isFiniteMeasure_toSphere n
    let e₀ : 𝕊 n := ⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), by simp⟩
    have hfun : cosineTransform p q = fun u : 𝕊 n ↦ (cosineMoment p e₀)⁻¹ *
        ∫ v : 𝕊 n, |⟪(u : 𝔼 n), (v : 𝔼 n)⟫| ^ p * q v ∂(σₛ n) := by
      ext u; rw [cosineTransform_def, cosineMoment_eq_of_mem_sphere p u e₀]
    rw [hfun]; refine continuous_const.mul ?_
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hq.continuousOn
    refine continuous_of_dominated (bound := fun _ ↦ max M 0) (fun u ↦ ?_) (fun u ↦ ?_)
      (integrable_const (max M 0)) (ae_of_all _ fun v ↦ ?_)
    · exact (((continuous_abs.comp (continuous_const.inner continuous_subtype_val)).rpow_const
        fun _ ↦ Or.inr hp).mul hq).aestronglyMeasurable
    · refine ae_of_all _ fun v ↦ ?_
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
      have hle : |⟪(u : 𝔼 n), (v : 𝔼 n)⟫| ≤ 1 := by
        simpa [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere v] using
          abs_real_inner_le_norm (u : 𝔼 n) (v : 𝔼 n)
      exact (mul_le_mul (Real.rpow_le_one (abs_nonneg _) hle hp)
        ((hM v (mem_univ v)).trans (le_max_left M (0 : ℝ))) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    · exact ((continuous_abs.comp (continuous_subtype_val.inner continuous_const)).rpow_const
        fun _ ↦ Or.inr hp).mul continuous_const

/-- `cosineTransform p` preserves the normalized spherical mean (`1 ≤ n`, `0 ≤ p`,
continuous `q`). -/
theorem sphericalMean_cosineTransform {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 0 ≤ p)
    {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hq : Continuous q) :
    sphericalMean (cosineTransform p q) = sphericalMean q := by
  have hfin := isFiniteMeasure_toSphere n
  let μ := σₛ n
  let e₀ : 𝕊 n := ⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), by simp⟩
  set c₀ : ℝ := cosineMoment p e₀
  have hc₀_pos : 0 < c₀ := cosineMoment_pos hp e₀
  have hint_joint : Integrable (Function.uncurry fun u v : 𝕊 n ↦
      |⟪(u : 𝔼 n), (v : 𝔼 n)⟫| ^ p * q v) (μ.prod μ) :=
    (((continuous_abs.comp ((continuous_subtype_val.comp continuous_fst).inner
      (continuous_subtype_val.comp continuous_snd))).rpow_const fun _ ↦ Or.inr hp).mul
      (hq.comp continuous_snd)).integrable_of_hasCompactSupport
      (μ := μ.prod μ) (.of_compactSpace _)
  have hint_eq : ∫ u, cosineTransform p q u ∂μ = ∫ v, q v ∂μ := by
    have hrew : (fun u : 𝕊 n ↦ cosineTransform p q u) = fun u : 𝕊 n ↦
        c₀⁻¹ * ∫ v, |⟪(u : 𝔼 n), (v : 𝔼 n)⟫| ^ p * q v ∂μ := by
      ext u; rw [cosineTransform_def, cosineMoment_eq_of_mem_sphere p u e₀]
    rw [hrew, integral_const_mul, integral_integral_swap hint_joint]
    have hinner (v : 𝕊 n) :
        ∫ u : 𝕊 n, |⟪(u : 𝔼 n), (v : 𝔼 n)⟫| ^ p * q v ∂μ = c₀ * q v := by
      rw [integral_mul_const, show (fun u : 𝕊 n ↦ |⟪(u : 𝔼 n), (v : 𝔼 n)⟫| ^ p) =
          fun u : 𝕊 n ↦ |⟪(v : 𝔼 n), (u : 𝔼 n)⟫| ^ p from
          funext fun u ↦ by rw [real_inner_comm],
        ← cosineMoment_def, cosineMoment_eq_of_mem_sphere p v e₀]
    simp_rw [hinner, integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hc₀_pos.ne', one_mul]
  rw [sphericalMean_def, sphericalMean_def, hint_eq]

end CosineTransform

/-! ### Section 3: Even spherical-harmonic Funk–Hecke eigenvalues -/

section CosineEigenvalues

/-- Even spherical-harmonic Funk–Hecke eigenvalue of the normalized $p$-cosine transform on
$\mathbb{S}^{n-1}$ at degree $2j$:
$$a_{n, p, 2j} = \prod_{r = 0}^{j - 1} \frac{p - 2r}{n + p + 2r}.$$ -/
def cosineEigenvalue (n : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  ∏ r ∈ Finset.range j, (p - 2 * (r : ℝ)) / ((n : ℝ) + p + 2 * (r : ℝ))

/-- Definitional unfolding of `MvPolynomial.cosineEigenvalue`. -/
theorem cosineEigenvalue_def (n : ℕ) (p : ℝ) (j : ℕ) :
    cosineEigenvalue n p j =
      ∏ r ∈ Finset.range j, (p - 2 * (r : ℝ)) / ((n : ℝ) + p + 2 * (r : ℝ)) := rfl

@[simp, grind =]
theorem cosineEigenvalue_zero (n : ℕ) (p : ℝ) : cosineEigenvalue n p 0 = 1 := by
  simp [cosineEigenvalue_def]

/-- Successor recurrence for `MvPolynomial.cosineEigenvalue`. -/
theorem cosineEigenvalue_succ (n : ℕ) (p : ℝ) (j : ℕ) :
    cosineEigenvalue n p (j + 1) =
      cosineEigenvalue n p j * ((p - 2 * (j : ℝ)) / ((n : ℝ) + p + 2 * (j : ℝ))) := by
  rw [cosineEigenvalue_def, cosineEigenvalue_def, Finset.prod_range_succ]

/-- Degree-$2$ eigenvalue `cosineEigenvalue n p 1 = p / (n + p)`. -/
theorem cosineEigenvalue_one (n : ℕ) (p : ℝ) :
    cosineEigenvalue n p 1 = p / ((n : ℝ) + p) := by
  simp [cosineEigenvalue_def]

/-- When `p = 2 * m` is an even nonnegative integer, `cosineEigenvalue n p j = 0` for `m < j`. -/
theorem cosineEigenvalue_eq_zero_of_even (n : ℕ) {p : ℝ} {m j : ℕ}
    (hp : p = 2 * (m : ℝ)) (hmj : m < j) :
    cosineEigenvalue n p j = 0 := by
  rw [cosineEigenvalue_def]; exact Finset.prod_eq_zero (Finset.mem_range.mpr hmj) (by simp [hp])

/-- Telescoping quadratic decay: for `2 ≤ n` and `1 < p`,
`∃ C > 0, ∀ j ≥ 1, |cosineEigenvalue n p j| ≤ C / j ^ 2`. -/
theorem exists_abs_cosineEigenvalue_le_div_sq {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p) :
    ∃ C > 0, ∀ j : ℕ, 1 ≤ j → |cosineEigenvalue n p j| ≤ C / (j : ℝ) ^ 2 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let r₀ : ℕ := max 1 (Nat.ceil (p / 2))
  have hr₀_pos : 1 ≤ r₀ := le_max_left 1 _
  have hr₀_ge : p / 2 ≤ (r₀ : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hstep : ∀ r : ℕ, r₀ ≤ r →
      ((r : ℝ) + 1) ^ 2 * |((p - 2 * (r : ℝ)) / ((n : ℝ) + p + 2 * (r : ℝ)))| ≤
        (r : ℝ) ^ 2 := fun r hr ↦ by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr₀_pos.trans hr
    have hrp : p ≤ 2 * (r : ℝ) := by linarith [(by exact_mod_cast hr : (r₀ : ℝ) ≤ r)]
    have hden_pos : 0 < (n : ℝ) + p + 2 * (r : ℝ) := by linarith
    rw [abs_div, abs_of_pos hden_pos, abs_of_nonpos (sub_nonpos.mpr hrp), neg_sub,
      ← mul_div_assoc, mul_comm (((r : ℝ) + 1) ^ 2), div_le_iff₀ hden_pos]
    have hdiff : (r : ℝ) ^ 2 * ((n : ℝ) + p + 2 * (r : ℝ)) -
        (2 * (r : ℝ) - p) * ((r : ℝ) + 1) ^ 2 =
        ((n : ℝ) + 2 * p - 4) * (r : ℝ) ^ 2 + (2 * p - 2) * (r : ℝ) + p := by ring
    have hpos1 : 0 ≤ ((n : ℝ) + 2 * p - 4) * (r : ℝ) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hpos2 : 0 ≤ (2 * p - 2) * (r : ℝ) := mul_nonneg (by linarith) (by linarith)
    linarith
  have htail : ∀ k : ℕ, (((r₀ + k : ℕ) : ℝ)) ^ 2 * |cosineEigenvalue n p (r₀ + k)| ≤
      (r₀ : ℝ) ^ 2 * |cosineEigenvalue n p r₀| := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show r₀ + (k + 1) = (r₀ + k) + 1 by omega, cosineEigenvalue_succ, abs_mul]
      have hs := hstep (r₀ + k) (by omega)
      push_cast at hs ⊢
      calc (((r₀ : ℝ) + k + 1) ^ 2 * (|cosineEigenvalue n p (r₀ + k)| *
              |(p - 2 * ((r₀ : ℝ) + k)) / ((n : ℝ) + p + 2 * ((r₀ : ℝ) + k))|))
          = ((((r₀ : ℝ) + k) + 1) ^ 2 *
              |(p - 2 * ((r₀ : ℝ) + k)) / ((n : ℝ) + p + 2 * ((r₀ : ℝ) + k))|) *
            |cosineEigenvalue n p (r₀ + k)| := by ring
        _ ≤ ((r₀ : ℝ) + k) ^ 2 * |cosineEigenvalue n p (r₀ + k)| :=
            mul_le_mul_of_nonneg_right hs (abs_nonneg _)
        _ ≤ (r₀ : ℝ) ^ 2 * |cosineEigenvalue n p r₀| := by exact_mod_cast ih
  let C : ℝ := (∑ m ∈ Finset.Icc 1 r₀, (m : ℝ) ^ 2 * |cosineEigenvalue n p m|) + 1
  refine ⟨C, by positivity, fun j hj ↦ ?_⟩
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) ^ 2), mul_comm]
  by_cases hjr : j ≤ r₀
  · have hle := Finset.single_le_sum (f := fun m : ℕ ↦ (m : ℝ) ^ 2 * |cosineEigenvalue n p m|)
      (fun m _ ↦ mul_nonneg (sq_nonneg _) (abs_nonneg _)) (Finset.mem_Icc.mpr ⟨hj, hjr⟩)
    dsimp only [C]; linarith
  · obtain ⟨k, rfl⟩ : ∃ k, j = r₀ + k := ⟨j - r₀, by omega⟩
    have hle := Finset.single_le_sum (f := fun m : ℕ ↦ (m : ℝ) ^ 2 * |cosineEigenvalue n p m|)
      (fun m _ ↦ mul_nonneg (sq_nonneg _) (abs_nonneg _)) (Finset.mem_Icc.mpr ⟨hr₀_pos, le_rfl⟩)
    have hk := (htail k).trans hle
    dsimp only [C]; linarith

private lemma integral_even_pi_eq_two_mul_half_pi {f : ℝ → ℝ} (hf_cont : Continuous f)
    (heven : ∀ θ : ℝ, f (Real.pi - θ) = f θ) :
    ∫ θ in (0 : ℝ)..Real.pi, f θ = 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), f θ := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
    (hf_cont.intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)
  have hsub := intervalIntegral.integral_comp_sub_left f Real.pi (a := 0) (b := Real.pi / 2)
  rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hsub
  have h2 : ∫ θ in (Real.pi / 2)..Real.pi, f θ = ∫ θ in (0 : ℝ)..(Real.pi / 2), f θ := by
    rw [← hsub]; exact intervalIntegral.integral_congr fun φ _ ↦ heven φ
  rw [← hsplit, h2, two_mul]

private lemma continuousOn_cos_rpow {p : ℝ} (hp : 0 ≤ p) :
    ContinuousOn (fun θ : ℝ ↦ (Real.cos θ) ^ p) (Icc 0 (Real.pi / 2)) :=
  Real.continuous_cos.continuousOn.rpow_const fun _ _ ↦ Or.inr hp

private lemma integral_cos_rpow_mul_cos_two_mul_half_pi {p : ℝ} (hp : 0 ≤ p) (k : ℕ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.cos θ) ^ p * Real.cos (2 * (k : ℝ) * θ) =
      cosineEigenvalue 2 p k *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.cos θ) ^ p * Real.cos (2 * ((0 : ℕ) : ℝ) * θ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let F : ℝ → ℝ := fun θ ↦ (Real.cos θ) ^ (p + 1) * Real.sin ((2 * (k : ℝ) + 1) * θ)
    let G : ℝ → ℝ := fun θ ↦
      ((2 * (k : ℝ) - p) / 2) * ((Real.cos θ) ^ p * Real.cos (2 * (k : ℝ) * θ)) +
      ((2 + p + 2 * (k : ℝ)) / 2) * ((Real.cos θ) ^ p * Real.cos (2 * ((k + 1 : ℕ) : ℝ) * θ))
    have hF_cont : ContinuousOn F (Icc 0 (Real.pi / 2)) :=
      ((Real.continuous_cos.continuousOn.rpow_const fun _ _ ↦ Or.inr (by linarith))).mul
        (by fun_prop)
    have hrpow_cont := continuousOn_cos_rpow hp
    have hG_cont : ContinuousOn G (uIcc 0 (Real.pi / 2)) := by
      rw [uIcc_of_le Real.pi_div_two_pos.le]
      exact (continuousOn_const.mul (hrpow_cont.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).continuousOn)).add
        (continuousOn_const.mul (hrpow_cont.mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_id)).continuousOn))
    have hF_deriv : ∀ θ ∈ Ioo 0 (Real.pi / 2), HasDerivAt F (G θ) θ := fun θ hθ ↦ by
      have hcos_pos : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      have hd1 : HasDerivAt (fun x : ℝ ↦ (Real.cos x) ^ (p + 1))
          ((p + 1) * (Real.cos θ) ^ p * (-Real.sin θ)) θ :=
        ((Real.hasDerivAt_cos θ).rpow_const (Or.inl hcos_pos.ne') (p := p + 1)).congr_deriv
          (by simp [add_sub_cancel_right]; ring)
      have hd2 : HasDerivAt (fun x : ℝ ↦ Real.sin ((2 * (k : ℝ) + 1) * x))
          (Real.cos ((2 * (k : ℝ) + 1) * θ) * (2 * (k : ℝ) + 1)) θ := by
        simpa using ((hasDerivAt_id θ).const_mul (2 * (k : ℝ) + 1)).sin
      refine (hd1.mul hd2).congr_deriv ?_
      have hcos_sub := Real.cos_sub ((2 * (k : ℝ) + 1) * θ) θ
      have hcos_add := Real.cos_add ((2 * (k : ℝ) + 1) * θ) θ
      rw [show (2 * (k : ℝ) + 1) * θ - θ = 2 * (k : ℝ) * θ by ring] at hcos_sub
      rw [show (2 * (k : ℝ) + 1) * θ + θ = 2 * ((k + 1 : ℕ) : ℝ) * θ by push_cast; ring] at hcos_add
      dsimp only [G]
      rw [Real.rpow_add_one hcos_pos.ne' p, hcos_sub, hcos_add]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_div_two_pos.le
      hF_cont hF_deriv hG_cont.intervalIntegrable
    rw [show F (Real.pi / 2) = 0 by
        simp [F, Real.cos_pi_div_two, Real.zero_rpow (by linarith : p + 1 ≠ 0)],
      show F 0 = 0 by simp [F], sub_zero] at hftc
    rw [← uIcc_of_le Real.pi_div_two_pos.le] at hrpow_cont
    have hi1 : IntervalIntegrable (fun θ : ℝ ↦ ((2 * (k : ℝ) - p) / 2) *
        ((Real.cos θ) ^ p * Real.cos (2 * (k : ℝ) * θ))) volume 0 (Real.pi / 2) :=
      (continuousOn_const.mul (hrpow_cont.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).continuousOn)).intervalIntegrable
    have hi2 : IntervalIntegrable (fun θ : ℝ ↦ ((2 + p + 2 * (k : ℝ)) / 2) *
        ((Real.cos θ) ^ p * Real.cos (2 * ((k + 1 : ℕ) : ℝ) * θ))) volume 0 (Real.pi / 2) :=
      (continuousOn_const.mul (hrpow_cont.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).continuousOn)).intervalIntegrable
    change ∫ θ in (0 : ℝ)..(Real.pi / 2), _ = 0 at hftc
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hftc
    have hden : 2 + p + 2 * (k : ℝ) ≠ 0 := by positivity
    have hrec : ∫ θ in (0 : ℝ)..(Real.pi / 2),
          (Real.cos θ) ^ p * Real.cos (2 * ((k + 1 : ℕ) : ℝ) * θ) =
        ((p - 2 * (k : ℝ)) / (2 + p + 2 * (k : ℝ))) *
          ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.cos θ) ^ p * Real.cos (2 * (k : ℝ) * θ) := by
      field_simp [hden]; linarith
    rw [hrec, ih, cosineEigenvalue_succ]; push_cast; ring

private lemma cosineTransform_sphericalHarmonic_even_fin_two {p : ℝ} (hp : 0 ≤ p) (j : ℕ)
    (Y : C(𝕊 2, ℝ)) (hY : Y ∈ sphericalHarmonicSubmodule (Fin 2) (2 * j)) (u : 𝕊 2) :
    cosineTransform p Y u = cosineEigenvalue 2 p j * Y u := by
  have hg : ContinuousOn (fun t : ℝ ↦ |t| ^ p) (Set.Icc (-1 : ℝ) 1) :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr hp).continuousOn
  have hfhY := integral_toSphere_funkHecke_fin_two u hg ⟨Y, hY⟩
  have h1 : (1 : C(𝕊 2, ℝ)) ∈ sphericalHarmonicSubmodule (Fin 2) 0 := by
    simpa using sphereEval_one_mem_sphericalHarmonicSubmodule_zero (σ := Fin 2)
  have hfh1 := integral_toSphere_funkHecke_fin_two u hg ⟨1, h1⟩
  have hT (k : ℕ) : ∫ θ in (0 : ℝ)..Real.pi,
      |Real.cos θ| ^ p * (Polynomial.Chebyshev.T ℝ ((2 * k : ℕ) : ℤ)).eval (Real.cos θ) =
      2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.cos θ) ^ p * Real.cos (2 * (k : ℝ) * θ) := by
    have hcont : Continuous (fun θ : ℝ ↦ |Real.cos θ| ^ p * Real.cos (2 * (k : ℝ) * θ)) :=
      ((continuous_abs.comp Real.continuous_cos).rpow_const fun _ ↦ Or.inr hp).mul (by fun_prop)
    have heven (θ : ℝ) : |Real.cos (Real.pi - θ)| ^ p * Real.cos (2 * (k : ℝ) * (Real.pi - θ)) =
        |Real.cos θ| ^ p * Real.cos (2 * (k : ℝ) * θ) := by
      rw [Real.cos_pi_sub, abs_neg,
        show 2 * (k : ℝ) * (Real.pi - θ) = ((2 * k : ℕ) : ℝ) * Real.pi - 2 * (k : ℝ) * θ by
          push_cast; ring,
        Real.cos_sub, Real.sin_nat_mul_pi, zero_mul, add_zero, Real.cos_nat_mul_pi,
        show (-1 : ℝ) ^ (2 * k) = 1 by rw [pow_mul, neg_one_sq, one_pow], one_mul]
    rw [show ∫ θ in (0 : ℝ)..Real.pi, |Real.cos θ| ^ p *
          (Polynomial.Chebyshev.T ℝ ((2 * k : ℕ) : ℤ)).eval (Real.cos θ) =
        ∫ θ in (0 : ℝ)..Real.pi, |Real.cos θ| ^ p * Real.cos (2 * (k : ℝ) * θ) from
        intervalIntegral.integral_congr fun θ _ ↦ by
          rw [Polynomial.Chebyshev.T_real_cos]; push_cast; rfl,
      integral_even_pi_eq_two_mul_half_pi hcont heven]
    congr 1; refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le Real.pi_div_two_pos.le] at hθ
    rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)]
  have hm_eq : cosineMoment p u = 4 *
      ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.cos θ) ^ p * Real.cos (2 * ((0 : ℕ) : ℝ) * θ) := by
    rw [cosineMoment_def]; have h0 := hfh1; dsimp only at h0
    simp only [ContinuousMap.one_apply, mul_one] at h0
    have hT0 := hT 0; simp only [Nat.mul_zero] at hT0; rw [h0, hT0]; ring
  have hnum_eq : ∫ v : 𝕊 2, |⟪(u : 𝔼 2), (v : 𝔼 2)⟫| ^ p * Y v ∂(σₛ 2) =
      cosineEigenvalue 2 p j * cosineMoment p u * Y u := by
    have hY' := hfhY; dsimp only at hY'
    rw [hY', hT j, integral_cos_rpow_mul_cos_two_mul_half_pi hp j, hm_eq]; ring
  have hm_pos := cosineMoment_pos (n := 2) hp u
  rw [cosineTransform_def, hnum_eq]; field_simp [hm_pos.ne']

private lemma gegenbauerPoly_deriv_rec_aux (lam : ℝ) :
    ∀ m : ℕ,
      (Polynomial.X * (Polynomial.gegenbauerPoly ℝ lam (m + 1)).derivative -
          (Polynomial.gegenbauerPoly ℝ lam m).derivative =
        Polynomial.C ((m : ℝ) + 1) * Polynomial.gegenbauerPoly ℝ lam (m + 1)) ∧
      ((Polynomial.gegenbauerPoly ℝ lam (m + 1)).derivative =
        Polynomial.X * (Polynomial.gegenbauerPoly ℝ lam m).derivative +
          Polynomial.C ((m : ℝ) + 2 * lam) * Polynomial.gegenbauerPoly ℝ lam m)
  | 0 => ⟨by simp; ring, by simp⟩
  | k + 1 => by
    obtain ⟨ih1, ih2⟩ := gegenbauerPoly_deriv_rec_aux lam k
    have hrec := Polynomial.gegenbauerPoly_recurrence ℝ lam k
    rw [Polynomial.smul_eq_C_mul] at hrec
    have hd := congrArg Polynomial.derivative hrec
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X, mul_one, Polynomial.derivative_C_mul] at hd
    have hk_ne : (Polynomial.C ((k : ℝ) + 2) : Polynomial ℝ) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (by positivity)
    simp only [map_add, map_mul, map_ofNat, map_one] at hd hrec ih1 ih2
    have h2 : (Polynomial.gegenbauerPoly ℝ lam (k + 2)).derivative =
        Polynomial.X * (Polynomial.gegenbauerPoly ℝ lam (k + 1)).derivative +
          Polynomial.C (((k + 1 : ℕ) : ℝ) + 2 * lam) * Polynomial.gegenbauerPoly ℝ lam (k + 1) := by
      apply mul_left_cancel₀ hk_ne
      simp only [Nat.cast_add, Nat.cast_one, map_add, map_mul, map_ofNat, map_one]
      linear_combination hd + (Polynomial.C (k : ℝ) + 2 * Polynomial.C lam) * ih1
    have hfirst : (1 - Polynomial.X ^ 2) * (Polynomial.gegenbauerPoly ℝ lam (k + 1)).derivative =
        -Polynomial.C ((k : ℝ) + 1) * Polynomial.X * Polynomial.gegenbauerPoly ℝ lam (k + 1) +
        Polynomial.C ((k : ℝ) + 2 * lam) * Polynomial.gegenbauerPoly ℝ lam k := by
      simp only [map_add, map_mul, map_ofNat, map_one]
      linear_combination ih2 - Polynomial.X * ih1
    have h1 : Polynomial.X * (Polynomial.gegenbauerPoly ℝ lam (k + 2)).derivative -
          (Polynomial.gegenbauerPoly ℝ lam (k + 1)).derivative =
        Polynomial.C (((k + 1 : ℕ) : ℝ) + 1) * Polynomial.gegenbauerPoly ℝ lam (k + 2) := by
      simp only [Nat.cast_add, Nat.cast_one, map_add, map_mul, map_ofNat, map_one] at h2 hfirst ⊢
      linear_combination Polynomial.X * h2 - hfirst - hrec
    exact ⟨h1, h2⟩

private lemma eval_one_gegenbauerPoly_ratio_pred {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    (Polynomial.gegenbauerPoly ℝ lam k).eval 1 /
        (Polynomial.gegenbauerPoly ℝ lam (k + 1)).eval 1 =
      ((k : ℝ) + 1) / ((k : ℝ) + 2 * lam) := by
  rw [Polynomial.eval_one_gegenbauerPoly_eq_gamma hlam k,
    Polynomial.eval_one_gegenbauerPoly_eq_gamma hlam (k + 1),
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    show (k : ℝ) + 1 + 2 * lam = ((k : ℝ) + 2 * lam) + 1 by ring,
    Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) k])]
  have hG1 : Real.Gamma (2 * lam) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma ((k : ℝ) + 2 * lam) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).ne'
  have hk_f : ((Nat.factorial k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hk2l : (k : ℝ) + 2 * lam ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  field_simp [hG1, hG2, hk_f, hk2l]

private lemma gegenbauerPoly_antideriv_identity_aux {l : ℝ} (hl_pos : 0 < l)
    (p : ℝ) (j : ℕ) (t : ℝ) :
    let P2j := Polynomial.C ((Polynomial.gegenbauerPoly ℝ l (2 * j)).eval 1)⁻¹ *
      Polynomial.gegenbauerPoly ℝ l (2 * j)
    let P2j1 := Polynomial.C ((Polynomial.gegenbauerPoly ℝ l (2 * j + 1)).eval 1)⁻¹ *
      Polynomial.gegenbauerPoly ℝ l (2 * j + 1)
    let P2j2 := Polynomial.C ((Polynomial.gegenbauerPoly ℝ l (2 * j + 2)).eval 1)⁻¹ *
      Polynomial.gegenbauerPoly ℝ l (2 * j + 2)
    let c0 : ℝ := ((2 * (j : ℝ) + 1) * (2 * (j : ℝ) + 2 * l + 1)) / (4 * (j : ℝ) + 2 * l + 2)
    (-(p + 1)) * (1 - t ^ 2) * (Polynomial.derivative P2j1).eval t +
        (2 * l + 1) * t ^ 2 * (Polynomial.derivative P2j1).eval t -
        t * (1 - t ^ 2) * (Polynomial.derivative (Polynomial.derivative P2j1)).eval t =
      c0 * ((2 * l + 2 + p + 2 * (j : ℝ)) * P2j2.eval t - (p - 2 * (j : ℝ)) * P2j.eval t) := by
  dsimp only
  have hode := congrArg (Polynomial.eval t) (Polynomial.gegenbauerPoly_ode ℝ l (2 * j + 1))
  have hshift := congrArg (Polynomial.eval t) <| by
    obtain ⟨h1, h2⟩ := gegenbauerPoly_deriv_rec_aux l (2 * j)
    push_cast at h1 h2
    exact (by linear_combination h2 - Polynomial.X * h1 :
      (1 - Polynomial.X ^ 2) * (Polynomial.gegenbauerPoly ℝ l (2 * j + 1)).derivative =
        -Polynomial.C (2 * (j : ℝ) + 1) * Polynomial.X * Polynomial.gegenbauerPoly ℝ l (2 * j + 1) +
        Polynomial.C (2 * (j : ℝ) + 2 * l) * Polynomial.gegenbauerPoly ℝ l (2 * j))
  have hrec := Polynomial.eval_gegenbauerPoly_recurrence ℝ l (2 * j) t
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hode hshift hrec
  rw [Polynomial.eval_neg, Polynomial.eval_C] at hshift
  have hC1_2j1 : (Polynomial.gegenbauerPoly ℝ l (2 * j + 1)).eval 1 ≠ 0 :=
    (Polynomial.eval_one_gegenbauerPoly_pos hl_pos _).ne'
  have hC1_2j2 : (Polynomial.gegenbauerPoly ℝ l (2 * j + 2)).eval 1 ≠ 0 :=
    (Polynomial.eval_one_gegenbauerPoly_pos hl_pos _).ne'
  have hr0 := eval_one_gegenbauerPoly_ratio_pred hl_pos (2 * j)
  have hr2 := eval_one_gegenbauerPoly_ratio_pred hl_pos (2 * j + 1)
  rw [show 2 * j + 1 + 1 = 2 * j + 2 by omega] at hr2; push_cast at hr0 hr2
  have hC2j_rel : (Polynomial.gegenbauerPoly ℝ l (2 * j)).eval 1 =
      ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) + 2 * l)) *
        (Polynomial.gegenbauerPoly ℝ l (2 * j + 1)).eval 1 := by
    rw [← hr0]; field_simp [hC1_2j1]
  have hC2j2_rel : (Polynomial.gegenbauerPoly ℝ l (2 * j + 2)).eval 1 =
      ((2 * (j : ℝ) + 1 + 2 * l) / (2 * (j : ℝ) + 2)) *
        (Polynomial.gegenbauerPoly ℝ l (2 * j + 1)).eval 1 := by
    have hden22 : (2 * (j : ℝ) + 2) ≠ 0 := by positivity
    rw [div_eq_div_iff hC1_2j2 (by positivity)] at hr2; field_simp [hden22]; linarith
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_C_mul]
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  rw [hC2j_rel, hC2j2_rel]
  have hden1 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
  have hden2 : (2 * (j : ℝ) + 2 * l) ≠ 0 := by positivity
  have hden3 : (2 * (j : ℝ) + 1 + 2 * l) ≠ 0 := by positivity
  have hden4 : (2 * (j : ℝ) + 2) ≠ 0 := by positivity
  have hden5 : 4 * (j : ℝ) + 2 * l + 2 ≠ 0 := by positivity
  have hclear :
      2 * (2 * (j : ℝ) + 1 + l) * ((-(p + 1)) * (1 - t ^ 2) *
          (Polynomial.gegenbauerPoly ℝ l (2 * j + 1)).derivative.eval t +
        (2 * l + 1) * t ^ 2 * (Polynomial.gegenbauerPoly ℝ l (2 * j + 1)).derivative.eval t -
        t * (1 - t ^ 2) *
          (Polynomial.gegenbauerPoly ℝ l (2 * j + 1)).derivative.derivative.eval t) =
      (2 * (j : ℝ) + 1) * (2 * (j : ℝ) + 2) * (2 * l + 2 + p + 2 * (j : ℝ)) *
          (Polynomial.gegenbauerPoly ℝ l (2 * j + 2)).eval t -
        (2 * (j : ℝ) + 2 * l + 1) * (2 * (j : ℝ) + 2 * l) * (p - 2 * (j : ℝ)) *
          (Polynomial.gegenbauerPoly ℝ l (2 * j)).eval t := by
    linear_combination -2 * (2 * (j : ℝ) + 1 + l) * t * hode -
      2 * (2 * (j : ℝ) + 1 + l) * (p + 1) * hshift +
      (2 * (j : ℝ) + 1) * (p + 2 * (j : ℝ) + 2 + 2 * l) * hrec
  calc (-(p + 1)) * (1 - t ^ 2) *
          (((Polynomial.gegenbauerPoly ℝ l (2 * j + 1)).eval 1)⁻¹ *
            (Polynomial.gegenbauerPoly ℝ l (2 * j + 1)).derivative.eval t) +
        (2 * l + 1) * t ^ 2 *
          (((Polynomial.gegenbauerPoly ℝ l (2 * j + 1)).eval 1)⁻¹ *
            (Polynomial.gegenbauerPoly ℝ l (2 * j + 1)).derivative.eval t) -
        t * (1 - t ^ 2) *
          (((Polynomial.gegenbauerPoly ℝ l (2 * j + 1)).eval 1)⁻¹ *
            (Polynomial.gegenbauerPoly ℝ l (2 * j + 1)).derivative.derivative.eval t)
      = ((Polynomial.gegenbauerPoly ℝ l (2 * j + 1)).eval 1)⁻¹ *
          ((2 * (2 * (j : ℝ) + 1 + l) *
            ((-(p + 1)) * (1 - t ^ 2) *
                (Polynomial.gegenbauerPoly ℝ l (2 * j + 1)).derivative.eval t +
              (2 * l + 1) * t ^ 2 *
                (Polynomial.gegenbauerPoly ℝ l (2 * j + 1)).derivative.eval t -
              t * (1 - t ^ 2) *
                (Polynomial.gegenbauerPoly ℝ l (2 * j + 1)).derivative.derivative.eval t)) /
            (4 * (j : ℝ) + 2 * l + 2)) := by
          field_simp [hC1_2j1, hden5]; ring
    _ = ((Polynomial.gegenbauerPoly ℝ l (2 * j + 1)).eval 1)⁻¹ *
          (((2 * (j : ℝ) + 1) * (2 * (j : ℝ) + 2) * (2 * l + 2 + p + 2 * (j : ℝ)) *
              (Polynomial.gegenbauerPoly ℝ l (2 * j + 2)).eval t -
            (2 * (j : ℝ) + 2 * l + 1) * (2 * (j : ℝ) + 2 * l) * (p - 2 * (j : ℝ)) *
              (Polynomial.gegenbauerPoly ℝ l (2 * j)).eval t) /
            (4 * (j : ℝ) + 2 * l + 2)) := by rw [hclear]
    _ = (2 * (j : ℝ) + 1) * (2 * (j : ℝ) + 2 * l + 1) / (4 * (j : ℝ) + 2 * l + 2) *
          ((2 * l + 2 + p + 2 * (j : ℝ)) *
              ((((2 * (j : ℝ) + 1 + 2 * l) / (2 * (j : ℝ) + 2)) *
                (Polynomial.gegenbauerPoly ℝ l (2 * j + 1)).eval 1)⁻¹ *
                (Polynomial.gegenbauerPoly ℝ l (2 * j + 2)).eval t) -
            (p - 2 * (j : ℝ)) *
              ((((2 * (j : ℝ) + 1) / (2 * (j : ℝ) + 2 * l)) *
                (Polynomial.gegenbauerPoly ℝ l (2 * j + 1)).eval 1)⁻¹ *
                (Polynomial.gegenbauerPoly ℝ l (2 * j)).eval t)) := by
          field_simp [hC1_2j1, hden1, hden2, hden3, hden4, hden5]; ring

private lemma gegenbauerPoly_antideriv_identity {n : ℕ} (hn : 3 ≤ n) (p : ℝ) (j : ℕ) (t : ℝ) :
    let P2j := sphericalLegendrePoly n (2 * j)
    let P2j1 := sphericalLegendrePoly n (2 * j + 1)
    let P2j2 := sphericalLegendrePoly n (2 * (j + 1))
    let c0 : ℝ := ((2 * (j : ℝ) + 1) * (2 * (j : ℝ) + (n : ℝ) - 1)) / (4 * (j : ℝ) + (n : ℝ))
    (-(p + 1)) * (1 - t ^ 2) * (Polynomial.derivative P2j1).eval t +
        ((n : ℝ) - 1) * t ^ 2 * (Polynomial.derivative P2j1).eval t -
        t * (1 - t ^ 2) * (Polynomial.derivative (Polynomial.derivative P2j1)).eval t =
      c0 * (((n : ℝ) + p + 2 * (j : ℝ)) * P2j2.eval t - (p - 2 * (j : ℝ)) * P2j.eval t) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have haux := gegenbauerPoly_antideriv_identity_aux (l := ((n : ℝ) - 2) / 2) (by linarith) p j t
  dsimp only at haux ⊢
  rw [sphericalLegendrePoly_def, sphericalLegendrePoly_def, sphericalLegendrePoly_def,
    show 2 * (j + 1) = 2 * j + 2 by omega,
    show ((n : ℝ) - 1) = 2 * (((n : ℝ) - 2) / 2) + 1 by ring,
    show ((n : ℝ) + p + 2 * (j : ℝ)) = 2 * (((n : ℝ) - 2) / 2) + 2 + p + 2 * (j : ℝ) by ring,
    show ((2 * (j : ℝ) + 1) * (2 * (j : ℝ) + (n : ℝ) - 1)) / (4 * (j : ℝ) + (n : ℝ)) =
      ((2 * (j : ℝ) + 1) * (2 * (j : ℝ) + 2 * (((n : ℝ) - 2) / 2) + 1)) /
        (4 * (j : ℝ) + 2 * (((n : ℝ) - 2) / 2) + 2) by ring]
  exact haux

private lemma integral_cos_rpow_mul_sphericalLegendrePoly_half_pi {n : ℕ} (hn : 3 ≤ n)
    {p : ℝ} (hp : 0 ≤ p) (j : ℕ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.cos θ) ^ p *
        (sphericalLegendrePoly n (2 * j)).eval (Real.cos θ) * (Real.sin θ) ^ (n - 2) =
      cosineEigenvalue n p j *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.cos θ) ^ p *
          (sphericalLegendrePoly n (2 * 0)).eval (Real.cos θ) * (Real.sin θ) ^ (n - 2) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  induction j with
  | zero => simp
  | succ j ih =>
    let P2j := sphericalLegendrePoly n (2 * j)
    let P2j1 := sphericalLegendrePoly n (2 * j + 1)
    let P2j2 := sphericalLegendrePoly n (2 * (j + 1))
    let c0 : ℝ := ((2 * (j : ℝ) + 1) * (2 * (j : ℝ) + (n : ℝ) - 1)) / (4 * (j : ℝ) + (n : ℝ))
    let H : ℝ → ℝ := fun θ ↦ (Real.cos θ) ^ (p + 1) * (Real.sin θ) ^ (n - 1) *
      (Polynomial.derivative P2j1).eval (Real.cos θ)
    let G : ℝ → ℝ := fun θ ↦ c0 * ((Real.cos θ) ^ p * (Real.sin θ) ^ (n - 2) *
      (((n : ℝ) + p + 2 * (j : ℝ)) * P2j2.eval (Real.cos θ) -
        (p - 2 * (j : ℝ)) * P2j.eval (Real.cos θ)))
    have hrpow_cont := continuousOn_cos_rpow hp
    have hH_cont : ContinuousOn H (Icc 0 (Real.pi / 2)) :=
      ((Real.continuous_cos.continuousOn.rpow_const fun _ _ ↦ Or.inr (by linarith)).mul
        (Real.continuous_sin.pow (n - 1)).continuousOn).mul
        ((Polynomial.derivative P2j1).continuous.comp Real.continuous_cos).continuousOn
    have hG_cont : ContinuousOn G (uIcc 0 (Real.pi / 2)) := by
      rw [uIcc_of_le Real.pi_div_two_pos.le]
      exact continuousOn_const.mul ((hrpow_cont.mul
        (Real.continuous_sin.pow (n - 2)).continuousOn).mul
        ((continuousOn_const.mul (P2j2.continuous.comp Real.continuous_cos).continuousOn).sub
          (continuousOn_const.mul (P2j.continuous.comp Real.continuous_cos).continuousOn)))
    have hH_deriv : ∀ θ ∈ Ioo 0 (Real.pi / 2), HasDerivAt H (G θ) θ := fun θ hθ ↦ by
      have hcos_pos : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      have hd1 : HasDerivAt (fun x : ℝ ↦ (Real.cos x) ^ (p + 1))
          ((p + 1) * (Real.cos θ) ^ p * (-Real.sin θ)) θ :=
        ((Real.hasDerivAt_cos θ).rpow_const (Or.inl hcos_pos.ne') (p := p + 1)).congr_deriv
          (by simp [add_sub_cancel_right]; ring)
      have hd2 : HasDerivAt (fun x : ℝ ↦ (Real.sin x) ^ (n - 1))
          (((n - 1 : ℕ) : ℝ) * (Real.sin θ) ^ (n - 2) * Real.cos θ) θ := by
        have hd2' := (Real.hasDerivAt_sin θ).pow (n - 1)
        rw [show n - 1 - 1 = n - 2 by omega] at hd2'; exact hd2'
      have hd3 : HasDerivAt (fun x : ℝ ↦ (Polynomial.derivative P2j1).eval (Real.cos x))
          ((Polynomial.derivative (Polynomial.derivative P2j1)).eval (Real.cos θ) * (-Real.sin θ))
          θ := ((Polynomial.derivative P2j1).hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
      refine ((hd1.mul hd2).mul hd3).congr_deriv ?_
      have hsin_pow : (Real.sin θ) ^ (n - 1) = (Real.sin θ) ^ (n - 2) * Real.sin θ := by
        rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
      have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      have hid := gegenbauerPoly_antideriv_identity hn p j (Real.cos θ)
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega)
      dsimp only [Pi.mul_apply]
      rw [Real.rpow_add_one hcos_pos.ne' p, hsin_pow, hcast]
      calc ((p + 1) * (Real.cos θ) ^ p * -Real.sin θ * ((Real.sin θ) ^ (n - 2) * Real.sin θ) +
            (Real.cos θ) ^ p * Real.cos θ * (((n : ℝ) - 1) * (Real.sin θ) ^ (n - 2) *
              Real.cos θ)) * (Polynomial.derivative P2j1).eval (Real.cos θ) +
            (Real.cos θ) ^ p * Real.cos θ * ((Real.sin θ) ^ (n - 2) * Real.sin θ) *
              ((Polynomial.derivative (Polynomial.derivative P2j1)).eval (Real.cos θ) * -Real.sin θ)
          = (Real.cos θ) ^ p * (Real.sin θ) ^ (n - 2) *
              (-(p + 1) * (Real.sin θ ^ 2) * (Polynomial.derivative P2j1).eval (Real.cos θ) +
                ((n : ℝ) - 1) * Real.cos θ ^ 2 * (Polynomial.derivative P2j1).eval (Real.cos θ) -
                Real.cos θ * (Real.sin θ ^ 2) *
                  (Polynomial.derivative (Polynomial.derivative P2j1)).eval (Real.cos θ)) := by ring
        _ = (Real.cos θ) ^ p * (Real.sin θ) ^ (n - 2) *
              (c0 * (((n : ℝ) + p + 2 * (j : ℝ)) * P2j2.eval (Real.cos θ) -
                (p - 2 * (j : ℝ)) * P2j.eval (Real.cos θ))) := by rw [hsin2, hid]
        _ = G θ := by dsimp only [G]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_div_two_pos.le
      hH_cont hH_deriv hG_cont.intervalIntegrable
    rw [show H (Real.pi / 2) = 0 by
        simp [H, Real.cos_pi_div_two, Real.zero_rpow (by linarith : p + 1 ≠ 0)],
      show H 0 = 0 by simp [H, zero_pow (by omega : n - 1 ≠ 0)], sub_zero] at hftc
    have hG_eq : G = fun θ ↦ c0 * (((n : ℝ) + p + 2 * (j : ℝ)) *
          ((Real.cos θ) ^ p * P2j2.eval (Real.cos θ) * (Real.sin θ) ^ (n - 2)) -
        (p - 2 * (j : ℝ)) *
          ((Real.cos θ) ^ p * P2j.eval (Real.cos θ) * (Real.sin θ) ^ (n - 2))) := by
      ext θ; dsimp only [G]; ring
    rw [← uIcc_of_le Real.pi_div_two_pos.le] at hrpow_cont
    have hi1 : IntervalIntegrable (fun θ : ℝ ↦ ((n : ℝ) + p + 2 * (j : ℝ)) *
        ((Real.cos θ) ^ p * P2j2.eval (Real.cos θ) * (Real.sin θ) ^ (n - 2))) volume
        0 (Real.pi / 2) :=
      (continuousOn_const.mul ((hrpow_cont.mul
        (P2j2.continuous.comp Real.continuous_cos).continuousOn).mul
        (Real.continuous_sin.pow (n - 2)).continuousOn)).intervalIntegrable
    have hi2 : IntervalIntegrable (fun θ : ℝ ↦ (p - 2 * (j : ℝ)) *
        ((Real.cos θ) ^ p * P2j.eval (Real.cos θ) * (Real.sin θ) ^ (n - 2))) volume
        0 (Real.pi / 2) :=
      (continuousOn_const.mul ((hrpow_cont.mul
        (P2j.continuous.comp Real.continuous_cos).continuousOn).mul
        (Real.continuous_sin.pow (n - 2)).continuousOn)).intervalIntegrable
    rw [hG_eq, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
    have hc0_pos : 0 < c0 :=
      div_pos (mul_pos (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j])) (by positivity)
    have hden_pos : 0 < (n : ℝ) + p + 2 * (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hinner0 := (mul_eq_zero.mp hftc).resolve_left hc0_pos.ne'
    have hrec_I : ∫ θ in (0 : ℝ)..(Real.pi / 2),
          (Real.cos θ) ^ p * P2j2.eval (Real.cos θ) * (Real.sin θ) ^ (n - 2) =
        ((p - 2 * (j : ℝ)) / ((n : ℝ) + p + 2 * (j : ℝ))) *
          ∫ θ in (0 : ℝ)..(Real.pi / 2),
            (Real.cos θ) ^ p * P2j.eval (Real.cos θ) * (Real.sin θ) ^ (n - 2) := by
      field_simp [hden_pos.ne']; linarith
    dsimp only [P2j2, P2j] at hrec_I
    rw [hrec_I, ih, cosineEigenvalue_succ]; ring

private lemma cosineTransform_sphericalHarmonic_even_ge_three {n : ℕ} (hn : 3 ≤ n) {p : ℝ}
    (hp : 0 ≤ p) (j : ℕ) (Y : C(𝕊 n, ℝ))
    (hY : Y ∈ sphericalHarmonicSubmodule (Fin n) (2 * j)) (u : 𝕊 n) :
    cosineTransform p Y u = cosineEigenvalue n p j * Y u := by
  have hg : ContinuousOn (fun t : ℝ ↦ |t| ^ p) (Set.Icc (-1 : ℝ) 1) :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr hp).continuousOn
  have hfhY := integral_toSphere_funkHecke hn u hg ⟨Y, hY⟩
  have h1 : (1 : C(𝕊 n, ℝ)) ∈ sphericalHarmonicSubmodule (Fin n) 0 := by
    simpa using sphereEval_one_mem_sphericalHarmonicSubmodule_zero (σ := Fin n)
  have hfh1 := integral_toSphere_funkHecke hn u hg ⟨1, h1⟩
  have hsplit (k : ℕ) : ∫ θ in (0 : ℝ)..Real.pi, |Real.cos θ| ^ p *
      (sphericalLegendrePoly n (2 * k)).eval (Real.cos θ) * (Real.sin θ) ^ (n - 2) =
      2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.cos θ) ^ p *
        (sphericalLegendrePoly n (2 * k)).eval (Real.cos θ) * (Real.sin θ) ^ (n - 2) := by
    have hcont : Continuous (fun θ : ℝ ↦ |Real.cos θ| ^ p *
        (sphericalLegendrePoly n (2 * k)).eval (Real.cos θ) * (Real.sin θ) ^ (n - 2)) :=
      (((continuous_abs.comp Real.continuous_cos).rpow_const fun _ ↦ Or.inr hp).mul
        ((sphericalLegendrePoly n (2 * k)).continuous.comp Real.continuous_cos)).mul
        (Real.continuous_sin.pow (n - 2))
    have heven (θ : ℝ) : |Real.cos (Real.pi - θ)| ^ p *
        (sphericalLegendrePoly n (2 * k)).eval (Real.cos (Real.pi - θ)) *
          (Real.sin (Real.pi - θ)) ^ (n - 2) =
        |Real.cos θ| ^ p * (sphericalLegendrePoly n (2 * k)).eval (Real.cos θ) *
          (Real.sin θ) ^ (n - 2) := by
      rw [Real.cos_pi_sub, Real.sin_pi_sub, abs_neg, eval_sphericalLegendrePoly_eq_div,
        eval_sphericalLegendrePoly_eq_div, Polynomial.gegenbauerPoly_eval_neg, pow_mul, neg_one_sq,
        one_pow, one_mul]
    rw [integral_even_pi_eq_two_mul_half_pi hcont heven]
    congr 1; refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le Real.pi_div_two_pos.le] at hθ
    rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)]
  have hm_eq : cosineMoment p u = 2 * sphereSurfaceArea (n - 1) *
      ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.cos θ) ^ p *
        (sphericalLegendrePoly n (2 * 0)).eval (Real.cos θ) * (Real.sin θ) ^ (n - 2) := by
    rw [cosineMoment_def]; have h0 := hfh1; dsimp only at h0
    simp only [ContinuousMap.one_apply, mul_one] at h0
    have hsplit0 := hsplit 0; simp only [Nat.mul_zero] at hsplit0; rw [h0, hsplit0]; ring
  have hnum_eq : ∫ v : 𝕊 n, |⟪(u : 𝔼 n), (v : 𝔼 n)⟫| ^ p * Y v ∂(σₛ n) =
      cosineEigenvalue n p j * cosineMoment p u * Y u := by
    have hY' := hfhY; dsimp only at hY'
    rw [hY', hsplit j, integral_cos_rpow_mul_sphericalLegendrePoly_half_pi hn hp j, hm_eq]; ring
  have hm_pos := cosineMoment_pos (n := n) hp u
  rw [cosineTransform_def, hnum_eq]; field_simp [hm_pos.ne']

/-- **Even spherical-harmonic Funk–Hecke eigenvalue theorem**: for `2 ≤ n`, `0 ≤ p`, every
degree-`2j` spherical harmonic `Y ∈ sphericalHarmonicSubmodule (Fin n) (2 * j)` is an
eigenfunction of `cosineTransform p` with eigenvalue `cosineEigenvalue n p j`. -/
theorem cosineTransform_sphericalHarmonic_even {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 ≤ p)
    (j : ℕ) (Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ))
    (hY : Y ∈ sphericalHarmonicSubmodule (Fin n) (2 * j))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    cosineTransform p Y u = cosineEigenvalue n p j * Y u := by
  by_cases hn2 : n = 2
  · subst hn2; exact cosineTransform_sphericalHarmonic_even_fin_two hp j Y hY u
  · exact cosineTransform_sphericalHarmonic_even_ge_three (by omega) hp j Y hY u

end CosineEigenvalues

/-! ### Section 4: Spherical gradient $L^2$ eigenvalue identity -/

section SphericalGradientEigenvalue

/-- Degree-$0$ homogeneous extension $\widetilde{P}(x) = \|x\|^{-d} P(x)$ on $\mathbb{R}^n$
for a polynomial $P \in \mathbb{R}[X_0, \dots, X_{n-1}]$. -/
def homogZeroExt {n : ℕ} (d : ℕ) (P : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x‖ ^ (-(d : ℝ)) * MvPolynomial.eval x P

/-- Definitional unfolding of `MvPolynomial.homogZeroExt`. -/
theorem homogZeroExt_def {n : ℕ} (d : ℕ) (P : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    homogZeroExt d P x = ‖x‖ ^ (-(d : ℝ)) * MvPolynomial.eval x P := rfl

/-- On the unit sphere, `homogZeroExt d P u` agrees with polynomial evaluation `eval u P`. -/
@[simp, grind =]
theorem homogZeroExt_sphere {n : ℕ} (d : ℕ) (P : MvPolynomial (Fin n) ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    homogZeroExt d P u.1 = MvPolynomial.eval u.1 P := by
  rw [homogZeroExt_def, norm_eq_of_mem_sphere u, Real.one_rpow, one_mul]

/-- Positive $0$-homogeneity of `homogZeroExt d P` when `P.IsHomogeneous d`. -/
theorem homogZeroExt_smul_of_pos {n d : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hP : P.IsHomogeneous d) {c : ℝ} (hc : 0 < c) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    homogZeroExt d P (c • x) = homogZeroExt d P x := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hscale : MvPolynomial.eval (c • x : 𝔼 n) P = c ^ d * MvPolynomial.eval x P := by
    have hsm : (c • x : 𝔼 n).ofLp = c • x.ofLp := rfl
    rw [hsm, hP.eval_smul]
  rw [homogZeroExt_def, homogZeroExt_def, norm_smul, Real.norm_of_nonneg hc.le,
    Real.mul_rpow hc.le hx_pos.le, hscale]
  have hc_pow : c ^ (-(d : ℝ)) * c ^ d = 1 := by
    rw [← Real.rpow_natCast c d, ← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero]
  calc (c ^ (-(d : ℝ)) * ‖x‖ ^ (-(d : ℝ))) * (c ^ d * MvPolynomial.eval x P)
      = (c ^ (-(d : ℝ)) * c ^ d) * (‖x‖ ^ (-(d : ℝ)) * MvPolynomial.eval x P) := by ring
    _ = ‖x‖ ^ (-(d : ℝ)) * MvPolynomial.eval x P := by rw [hc_pow, one_mul]

private lemma contDiff_eval_euclidean' {n : ℕ} (P : MvPolynomial (Fin n) ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun x : 𝔼 n ↦ MvPolynomial.eval x P) :=
  (AnalyticOnNhd.eval_continuousLinearMap
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap P).contDiff

/-- Smoothness (`C^∞`) of `homogZeroExt d P` away from the origin. -/
theorem contDiffOn_homogZeroExt {n : ℕ} (d : ℕ) (P : MvPolynomial (Fin n) ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (homogZeroExt d P) ({0}ᶜ) := fun _ hx ↦
  ((contDiffAt_norm ℝ hx).rpow contDiffAt_const (norm_ne_zero_iff.mpr hx)).mul
    (contDiff_eval_euclidean' P).contDiffAt |>.contDiffWithinAt

private lemma hasGradientAt_eval_euclidean {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (x : 𝔼 n) :
    HasGradientAt (fun y : 𝔼 n ↦ MvPolynomial.eval y P)
      (WithLp.toLp 2 fun i ↦ MvPolynomial.eval x (pderiv i P)) x := by
  have hd := (contDiff_eval_euclidean' P (k := 1)).differentiable one_ne_zero x
  rw [hasGradientAt_iff_hasFDerivAt]; convert hd.hasFDerivAt using 1; ext v
  rw [InnerProductSpace.toDual_apply_apply, fderiv_eval_euclidean_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

private lemma gradient_homogZeroExt_eq {n : ℕ} (d : ℕ) (P : MvPolynomial (Fin n) ℝ)
    {x : 𝔼 n} (hx : x ≠ 0) :
    gradient (homogZeroExt d P) x =
      ‖x‖ ^ (-(d : ℝ)) • gradient (fun y : 𝔼 n ↦ MvPolynomial.eval y P) x -
        ((d : ℝ) * ‖x‖ ^ (-(d : ℝ) - 2) * MvPolynomial.eval x P) • x := by
  have hrpow : HasFDerivAt (fun y : 𝔼 n ↦ ‖y‖ ^ (-(d : ℝ)))
      (((-(d : ℝ)) * ‖x‖ ^ (-(d : ℝ) - 2)) • innerSL ℝ x) x := by
    have hd := ((hasStrictFDerivAt_norm_sq x).rpow_const (p := -(d : ℝ) / 2)
      (by simp [hx])).hasFDerivAt
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
    · dsimp only; rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y)]; congr 1; ring
    · ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x),
        show (2 : ℕ) * (-(d : ℝ) / 2 - 1) = -(d : ℝ) - 2 by push_cast; ring]; ring
  have hgrad : HasGradientAt (homogZeroExt d P)
      (‖x‖ ^ (-(d : ℝ)) • gradient (fun y : 𝔼 n ↦ MvPolynomial.eval y P) x -
        ((d : ℝ) * ‖x‖ ^ (-(d : ℝ) - 2) * MvPolynomial.eval x P) • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hrpow.mul (hasGradientAt_eval_euclidean P x).hasFDerivAt).congr_fderiv ?_; ext v
    rw [(hasGradientAt_eval_euclidean P x).gradient]
    simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, map_sub, map_smul,
      sub_apply, InnerProductSpace.toDual_apply_apply]
    have hinner : ⟪WithLp.toLp 2 (fun i ↦ MvPolynomial.eval x (pderiv i P)), v⟫ =
        ∑ i, MvPolynomial.eval x (pderiv i P) * v i := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, mul_comm]
    rw [← fderiv_eval_euclidean_apply P x v] at hinner
    rw [hinner, real_inner_comm v x]; ring
  exact hgrad.gradient

/-- Radial orthogonality: for homogeneous `P` of degree `d` and `x ≠ 0`,
`⟪gradient (homogZeroExt d P) x, x⟫_ℝ = 0`. -/
theorem inner_gradient_homogZeroExt_self {n d : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hP : P.IsHomogeneous d) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ⟪gradient (homogZeroExt d P) x, x⟫ = 0 := by
  rw [gradient_homogZeroExt_eq d P hx, inner_sub_left, inner_smul_left, inner_smul_left,
    (hasGradientAt_eval_euclidean P x).gradient]
  have heuler : ⟪WithLp.toLp 2 (fun i ↦ MvPolynomial.eval x (pderiv i P)), x⟫ =
      (d : ℝ) * MvPolynomial.eval x P := by
    rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    rw [show ∑ i : Fin n, x i * MvPolynomial.eval x (pderiv i P) =
        MvPolynomial.eval x (∑ i : Fin n, X i * pderiv i P) by simp [map_sum],
      hP.sum_X_mul_pderiv, map_nsmul, nsmul_eq_mul]
  have hnorm_rel : ‖x‖ ^ (-(d : ℝ) - 2) * ‖x‖ ^ 2 = ‖x‖ ^ (-(d : ℝ)) := by
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_add (norm_pos_iff.mpr hx)]; congr 1; ring
  rw [heuler, real_inner_self_eq_norm_sq]; simp only [starRingEnd_apply, star_trivial]
  linear_combination -((d : ℝ) * MvPolynomial.eval x P) * hnorm_rel

/-- Negative $1$-homogeneity of `gradient (homogZeroExt d P)` when `P.IsHomogeneous d`. -/
theorem gradient_homogZeroExt_smul_of_pos {n d : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hP : P.IsHomogeneous d) {c : ℝ} (hc : 0 < c) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    gradient (homogZeroExt d P) (c • x) = c⁻¹ • gradient (homogZeroExt d P) x := by
  have hdiff_x : DifferentiableAt ℝ (homogZeroExt d P) x :=
    (((contDiffOn_homogZeroExt d P) x hx).differentiableWithinAt (by simp)).differentiableAt
      (isOpen_ne.mem_nhds hx)
  have hdiff_cx : DifferentiableAt ℝ (homogZeroExt d P) (c • x) :=
    (((contDiffOn_homogZeroExt d P) (c • x) (smul_ne_zero hc.ne' hx)).differentiableWithinAt
      (by simp)).differentiableAt (isOpen_ne.mem_nhds (smul_ne_zero hc.ne' hx))
  have hscale : homogZeroExt d P =ᶠ[𝓝 x] fun y : 𝔼 n ↦ homogZeroExt d P (c • y) :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hx) fun _ hy ↦
      (homogZeroExt_smul_of_pos hP hc hy).symm
  have hcomp : HasFDerivAt (fun y : 𝔼 n ↦ homogZeroExt d P (c • y))
      ((fderiv ℝ (homogZeroExt d P) (c • x)).comp (c • ContinuousLinearMap.id ℝ _)) x :=
    hdiff_cx.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul c)
  have heq := (hcomp.congr_of_eventuallyEq hscale).unique hdiff_x.hasFDerivAt
  refine ext_inner_right ℝ fun v ↦ ?_
  have hv := congrArg (fun L : 𝔼 n →L[ℝ] ℝ ↦ L v) heq
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.coe_id', id_eq,
    map_smul, smul_eq_mul, ← inner_gradient_left] at hv
  rw [inner_smul_left, ← hv]; simp only [starRingEnd_apply, star_trivial]; field_simp [hc.ne']

private lemma sum_sq_pderiv_gaussian_eq {n d : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hP_hom : P.IsHomogeneous d) (hΔ : laplacian P = 0) :
    ∑ i : Fin n, ∫ x : 𝔼 n,
        MvPolynomial.eval x (pderiv i P) * MvPolynomial.eval x (pderiv i P) *
          Real.exp (-‖x‖ ^ 2) =
      2 * (d : ℝ) * ∫ x : 𝔼 n,
        MvPolynomial.eval x P * MvPolynomial.eval x P * Real.exp (-‖x‖ ^ 2) := by
  have hd_mul (R : MvPolynomial (Fin n) ℝ) (x : 𝔼 n) (i : Fin n) :
      fderiv ℝ (fun y : 𝔼 n ↦ MvPolynomial.eval y R * Real.exp (-‖y‖ ^ 2)) x
          (EuclideanSpace.single i 1) =
        MvPolynomial.eval x (pderiv i R - 2 * X i * R) * Real.exp (-‖x‖ ^ 2) := by
    have hR := ((contDiff_eval_euclidean' R (k := 1)).differentiable one_ne_zero x).hasFDerivAt
    have hexp : HasFDerivAt (fun y : 𝔼 n ↦ -‖y‖ ^ 2) (-(2 • innerSL ℝ x)) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt.neg
    rw [(hR.fun_mul hexp.exp).fderiv]
    simp only [add_apply, neg_apply, smul_apply, fderiv_eval_euclidean_single, innerSL_apply_apply,
      EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial, nsmul_eq_mul,
      Nat.cast_ofNat, smul_eq_mul, map_sub, map_mul, map_ofNat, eval_X]
    ring
  have hibp (i : Fin n) :
      ∫ x : 𝔼 n, MvPolynomial.eval x (pderiv i P) * MvPolynomial.eval x (pderiv i P) *
          Real.exp (-‖x‖ ^ 2) =
        ∫ x : 𝔼 n, MvPolynomial.eval x (P * (2 * X i * pderiv i P - pderiv i (pderiv i P))) *
          Real.exp (-‖x‖ ^ 2) := by
    let f : 𝔼 n → ℝ := fun x ↦ MvPolynomial.eval x (pderiv i P) * Real.exp (-‖x‖ ^ 2)
    let g : 𝔼 n → ℝ := fun x ↦ MvPolynomial.eval x P
    have hdiff_f (x : 𝔼 n) : DifferentiableAt ℝ f x :=
      ((contDiff_eval_euclidean' (pderiv i P) (k := 1)).differentiable one_ne_zero x).mul
        ((contDiff_norm_sq ℝ (n := 1)).neg.exp.differentiable one_ne_zero x)
    have hf'g : Integrable (fun x : 𝔼 n ↦ fderiv ℝ f x (EuclideanSpace.single i 1) * g x) volume :=
      (integrable_eval_mul_eval_mul_exp_neg_norm_sq
        (pderiv i (pderiv i P) - 2 * X i * pderiv i P) P).congr
        (ae_of_all _ fun x ↦ by dsimp only [f, g]; rw [hd_mul (pderiv i P) x i]; ring)
    have hfg' : Integrable (fun x : 𝔼 n ↦ f x * fderiv ℝ g x (EuclideanSpace.single i 1)) volume :=
      (integrable_eval_mul_eval_mul_exp_neg_norm_sq (pderiv i P) (pderiv i P)).congr
        (ae_of_all _ fun x ↦ by dsimp only [f, g]; rw [fderiv_eval_euclidean_single]; ring)
    have hfg : Integrable (fun x : 𝔼 n ↦ f x * g x) volume :=
      (integrable_eval_mul_eval_mul_exp_neg_norm_sq (pderiv i P) P).congr
        (ae_of_all _ fun x ↦ by dsimp only [f, g]; ring)
    have heq := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (v := EuclideanSpace.single i 1) hf'g hfg' hfg (fun x _ ↦ hdiff_f x)
      (fun x _ ↦ (contDiff_eval_euclidean' P (k := 1)).differentiable one_ne_zero x)
    have hL : (fun x : 𝔼 n ↦ MvPolynomial.eval x (pderiv i P) * MvPolynomial.eval x (pderiv i P) *
        Real.exp (-‖x‖ ^ 2)) = fun x ↦ f x * fderiv ℝ g x (EuclideanSpace.single i 1) := by
      funext x; dsimp only [f, g]; rw [fderiv_eval_euclidean_single]; ring
    have hR : (fun x : 𝔼 n ↦ MvPolynomial.eval x (P * (2 * X i * pderiv i P -
        pderiv i (pderiv i P))) * Real.exp (-‖x‖ ^ 2)) =
        fun x ↦ -(fderiv ℝ f x (EuclideanSpace.single i 1) * g x) := by
      funext x; dsimp only [f, g]; rw [hd_mul (pderiv i P) x i]; simp only [map_mul, map_sub]; ring
    rw [hL, hR, integral_neg, heq]
  simp_rw [hibp]
  rw [← integral_finsetSum _ fun i _ ↦
    (integrable_eval_mul_eval_mul_exp_neg_norm_sq P
      (2 * X i * pderiv i P - pderiv i (pderiv i P))).congr (ae_of_all _ fun x ↦ by simp [map_mul])]
  have hsum_poly : ∑ i : Fin n, P * (2 * X i * pderiv i P - pderiv i (pderiv i P)) =
      C (2 * (d : ℝ)) * (P * P) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← laplacian_apply, hΔ, sub_zero,
      show ∑ i : Fin n, 2 * X i * pderiv i P = 2 * ∑ i : Fin n, X i * pderiv i P by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring,
      hP_hom.sum_X_mul_pderiv, nsmul_eq_mul, map_mul, map_ofNat, map_natCast]; ring
  have hfun : (fun x : 𝔼 n ↦ ∑ i : Fin n, MvPolynomial.eval x (P * (2 * X i * pderiv i P -
      pderiv i (pderiv i P))) * Real.exp (-‖x‖ ^ 2)) =
      fun x : 𝔼 n ↦ (2 * (d : ℝ)) * (MvPolynomial.eval x P * MvPolynomial.eval x P *
        Real.exp (-‖x‖ ^ 2)) := by
    funext x; rw [← Finset.sum_mul, ← map_sum, hsum_poly, eval_mul, eval_C, eval_mul]; ring
  rw [hfun, integral_const_mul]

/-- **Spherical gradient $L^2$ eigenvalue identity**: for `2 ≤ n` and every degree-`d` harmonic
homogeneous polynomial `P ∈ harmonicSubmodule (Fin n) ℝ d`,
$$\int_{\mathbb{S}^{n-1}} \|\nabla \widetilde{P}(u)\|^2\,d\sigma(u) =
  d(d + n - 2) \int_{\mathbb{S}^{n-1}} P(u)^2\,d\sigma(u).$$ -/
theorem integral_norm_gradient_homogZeroExt_sq {n : ℕ} (hn : 2 ≤ n) (d : ℕ)
    {P : MvPolynomial (Fin n) ℝ} (hP : P ∈ harmonicSubmodule (Fin n) ℝ d) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖gradient (homogZeroExt d P) u.1‖ ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ((d : ℝ) * ((d : ℝ) + (n : ℝ) - 2)) *
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (MvPolynomial.eval u.1 P) ^ 2
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  obtain ⟨hP_hom, hΔ⟩ := mem_harmonicSubmodule_iff.mp hP
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hP0 : P = C (P.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp
      (le_antisymm (Finset.sup_le fun s hs ↦ by
        have hw := hP_hom (mem_support_iff.mp hs); rw [Finsupp.weight_apply] at hw
        simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw; exact hw.le) (Nat.zero_le _))
    have hpd (i : Fin n) : pderiv i P = 0 := by rw [hP0, pderiv_C]
    have hgrad0 (u : 𝕊 n) : gradient (homogZeroExt 0 P) u.1 = 0 := by
      rw [gradient_homogZeroExt_eq 0 P (ne_zero_of_mem_sphere one_ne_zero u),
        (hasGradientAt_eval_euclidean P u.1).gradient]
      have hlp : (WithLp.toLp 2 fun _ : Fin n ↦ (0 : ℝ)) = (0 : 𝔼 n) := rfl
      simp [hpd, hlp]
    simp [hgrad0]
  · have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hfin := isFiniteMeasure_toSphere n
    have hgrad_norm_sq (u : 𝕊 n) :
        ∑ i : Fin n, (MvPolynomial.eval u.1 (pderiv i P)) ^ 2 =
          (d : ℝ) ^ 2 * (MvPolynomial.eval u.1 P) ^ 2 + ‖gradient (homogZeroExt d P) u.1‖ ^ 2 := by
      have hu0 : u.1 ≠ 0 := ne_zero_of_mem_sphere one_ne_zero u
      have hu_norm : ‖u.1‖ = 1 := norm_eq_of_mem_sphere u
      have hsplit : gradient (fun y : 𝔼 n ↦ MvPolynomial.eval y P) u.1 =
          ((d : ℝ) * MvPolynomial.eval u.1 P) • u.1 + gradient (homogZeroExt d P) u.1 := by
        rw [gradient_homogZeroExt_eq d P hu0, hu_norm, Real.one_rpow, Real.one_rpow, one_smul,
          mul_one]; abel
      have horth : ⟪((d : ℝ) * MvPolynomial.eval u.1 P) • u.1,
          gradient (homogZeroExt d P) u.1⟫ = 0 := by
        rw [inner_smul_left, real_inner_comm, inner_gradient_homogZeroExt_self hP_hom hu0, mul_zero]
      have hpyth := congrArg (fun v : 𝔼 n ↦ ‖v‖ ^ 2) hsplit
      rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, hu_norm, mul_one,
        Real.norm_eq_abs, sq_abs, mul_pow, (hasGradientAt_eval_euclidean P u.1).gradient,
        EuclideanSpace.norm_sq_eq] at hpyth
      simpa [Real.norm_eq_abs, sq_abs] using hpyth
    have hgauss := sum_sq_pderiv_gaussian_eq hP_hom hΔ
    have hz_pos : 0 < ((n : ℝ) + 2 * (d : ℝ) - 2) / 2 := by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hgauss_L : ∑ i : Fin n, ∫ x : 𝔼 n, MvPolynomial.eval x (pderiv i P) *
          MvPolynomial.eval x (pderiv i P) * Real.exp (-‖x‖ ^ 2) =
        ((1 / 2 : ℝ) * Real.Gamma (((n : ℝ) + 2 * (d : ℝ) - 2) / 2)) *
          ∫ u : 𝕊 n, (∑ i : Fin n, (MvPolynomial.eval u.1 (pderiv i P)) ^ 2) ∂(σₛ n) := by
      have hterm (i : Fin n) : ∫ x : 𝔼 n, MvPolynomial.eval x (pderiv i P) *
            MvPolynomial.eval x (pderiv i P) * Real.exp (-‖x‖ ^ 2) =
          ((1 / 2 : ℝ) * Real.Gamma (((n : ℝ) + 2 * (d : ℝ) - 2) / 2)) *
            ∫ u : 𝕊 n, (MvPolynomial.eval u.1 (pderiv i P)) ^ 2 ∂(σₛ n) := by
        have hid := integral_eval_mul_eval_mul_exp_neg_norm_sq (hP_hom.pderiv (i := i))
          (hP_hom.pderiv (i := i))
        rw [Fintype.card_fin,
          show ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 by exact_mod_cast Nat.cast_sub hd,
          show (n : ℝ) + ((d : ℝ) - 1) + ((d : ℝ) - 1) = (n : ℝ) + 2 * (d : ℝ) - 2 by ring] at hid
        rw [hid]; congr 1
        exact integral_congr_ae (ae_of_all _ fun u ↦ by simp [sphereEval_apply, sq])
      simp_rw [hterm, ← Finset.mul_sum]; congr 1
      exact (integral_finsetSum Finset.univ (f := fun i (u : 𝕊 n) ↦
          (MvPolynomial.eval u.1 (pderiv i P)) ^ 2) fun i _ ↦
        ((contDiff_eval_euclidean' (pderiv i P) (k := 1)).continuous.comp
          continuous_subtype_val |>.pow 2).integrable_of_hasCompactSupport
          (.of_compactSpace _)).symm
    have hgauss_R : 2 * (d : ℝ) * ∫ x : 𝔼 n,
          MvPolynomial.eval x P * MvPolynomial.eval x P * Real.exp (-‖x‖ ^ 2) =
        ((1 / 2 : ℝ) * Real.Gamma (((n : ℝ) + 2 * (d : ℝ) - 2) / 2)) *
          ((d : ℝ) * ((n : ℝ) + 2 * (d : ℝ) - 2) *
            ∫ u : 𝕊 n, (MvPolynomial.eval u.1 P) ^ 2 ∂(σₛ n)) := by
      have hid := integral_eval_mul_eval_mul_exp_neg_norm_sq hP_hom hP_hom
      rw [Fintype.card_fin] at hid
      have hG : Real.Gamma (((n : ℝ) + (d : ℝ) + (d : ℝ)) / 2) =
          (((n : ℝ) + 2 * (d : ℝ) - 2) / 2) * Real.Gamma (((n : ℝ) + 2 * (d : ℝ) - 2) / 2) := by
        rw [show ((n : ℝ) + (d : ℝ) + (d : ℝ)) / 2 = (((n : ℝ) + 2 * (d : ℝ) - 2) / 2) + 1 by ring]
        exact Real.Gamma_add_one hz_pos.ne'
      rw [hid, hG, show ∫ u : 𝕊 n, sphereEval P u * sphereEval P u ∂(σₛ n) =
          ∫ u : 𝕊 n, (MvPolynomial.eval u.1 P) ^ 2 ∂(σₛ n) from
          integral_congr_ae (ae_of_all _ fun u ↦ by simp [sphereEval_apply, sq])]
      ring
    rw [hgauss_L, hgauss_R] at hgauss
    have hpref_pos : 0 < (1 / 2 : ℝ) * Real.Gamma (((n : ℝ) + 2 * (d : ℝ) - 2) / 2) :=
      mul_pos (by norm_num) (Real.Gamma_pos_of_pos hz_pos)
    have hsph_eq := mul_left_cancel₀ hpref_pos.ne' hgauss
    have hint_P2 : Integrable (fun u : 𝕊 n ↦ (d : ℝ) ^ 2 * (MvPolynomial.eval u.1 P) ^ 2)
        (σₛ n) :=
      (continuous_const.mul ((contDiff_eval_euclidean' P (k := 1)).continuous.comp
        continuous_subtype_val |>.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hint_grad : Integrable (fun u : 𝕊 n ↦ ‖gradient (homogZeroExt d P) u.1‖ ^ 2) (σₛ n) := by
      have hcont_fderiv := (contDiffOn_homogZeroExt d P).continuousOn_fderiv_of_isOpen isOpen_ne
        (by simp)
      have hcont_grad : Continuous (fun u : 𝕊 n ↦ gradient (homogZeroExt d P) u.1) :=
        ((InnerProductSpace.toDual ℝ (𝔼 n)).symm.continuous).comp
          (hcont_fderiv.comp_continuous continuous_subtype_val fun u ↦
            ne_zero_of_mem_sphere one_ne_zero u)
      exact (hcont_grad.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hcongr_lhs : ∫ u : 𝕊 n, (∑ i : Fin n, (MvPolynomial.eval u.1 (pderiv i P)) ^ 2) ∂(σₛ n) =
        (d : ℝ) ^ 2 * ∫ u : 𝕊 n, (MvPolynomial.eval u.1 P) ^ 2 ∂(σₛ n) +
          ∫ u : 𝕊 n, ‖gradient (homogZeroExt d P) u.1‖ ^ 2 ∂(σₛ n) := by
      simp_rw [hgrad_norm_sq, integral_add hint_P2 hint_grad, integral_const_mul]
    rw [hcongr_lhs] at hsph_eq
    linarith

end SphericalGradientEigenvalue

/-! ### Section 5: Concrete non-vacuity witnesses on `Fin 2` and `Fin 3` -/

section Witnesses

/-- Concrete eigenvalue witness: `cosineEigenvalue 3 2 1 = 2 / 5`. -/
theorem cosineEigenvalue_three_two_one : cosineEigenvalue 3 2 1 = 2 / 5 := by
  rw [cosineEigenvalue_one]; norm_num

private lemma sub_sq_mem_harmonicSubmodule_fin_three :
    (X 0 ^ 2 - X 1 ^ 2 : MvPolynomial (Fin 3) ℝ) ∈ harmonicSubmodule (Fin 3) ℝ 2 := by
  refine mem_harmonicSubmodule_iff.mpr
    ⟨((isHomogeneous_X ℝ (0 : Fin 3)).pow 2).sub ((isHomogeneous_X ℝ (1 : Fin 3)).pow 2), ?_⟩
  rw [map_sub, laplacian_apply, laplacian_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  have hp0 : pderiv (0 : Fin 3) (X 0 ^ 2 : MvPolynomial (Fin 3) ℝ) = 2 * X 0 := by simp [sq]; ring
  have hp1 : pderiv (1 : Fin 3) (X 1 ^ 2 : MvPolynomial (Fin 3) ℝ) = 2 * X 1 := by simp [sq]; ring
  have h2 (i : Fin 3) : pderiv i (2 : MvPolynomial (Fin 3) ℝ) = 0 := by
    simpa using (pderiv i).map_natCast 2
  rw [hp0, show pderiv (1 : Fin 3) (X 0 ^ 2 : MvPolynomial (Fin 3) ℝ) = 0 by simp [sq],
    show pderiv (2 : Fin 3) (X 0 ^ 2 : MvPolynomial (Fin 3) ℝ) = 0 by simp [sq],
    show pderiv (0 : Fin 3) (X 1 ^ 2 : MvPolynomial (Fin 3) ℝ) = 0 by simp [sq], hp1,
    show pderiv (2 : Fin 3) (X 1 ^ 2 : MvPolynomial (Fin 3) ℝ) = 0 by simp [sq]]
  simp [h2]

/-- Concrete witness on $\mathbb{S}^2 \subset \mathbb{R}^3$: for
$Y = (X_0^2 - X_1^2)|_{\mathbb{S}^2}$, `cosineTransform 2 Y` scales $Y$ by `2 / 5` and is
non-constant (`2 / 5 ≠ -(2 / 5)` at $e_0$ and $e_1$), with `sphericalMean Y = 0`. -/
theorem cosineTransform_fin_three_sub_sq_witness :
    let Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ) :=
      sphereEval (X 0 ^ 2 - X 1 ^ 2 : MvPolynomial (Fin 3) ℝ)
    let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    let e₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨EuclideanSpace.single 1 1, by simp⟩
    Y ∈ sphericalHarmonicSubmodule (Fin 3) 2 ∧
      (∀ u, cosineTransform 2 Y u = (2 / 5 : ℝ) * Y u) ∧
      cosineTransform 2 Y e₀ = 2 / 5 ∧
      cosineTransform 2 Y e₁ = -(2 / 5) ∧
      cosineTransform 2 Y e₀ ≠ cosineTransform 2 Y e₁ ∧
      sphericalMean Y = 0 := by
  intro Y e₀ e₁
  have hY : Y ∈ sphericalHarmonicSubmodule (Fin 3) (2 * 1) :=
    sphereEval_mem_sphericalHarmonicSubmodule sub_sq_mem_harmonicSubmodule_fin_three
  have hTf (u : 𝕊 3) : cosineTransform 2 Y u = (2 / 5 : ℝ) * Y u := by
    rw [cosineTransform_sphericalHarmonic_even (by omega) (by norm_num) 1 Y hY u,
      cosineEigenvalue_three_two_one]
  have he0 : Y e₀ = 1 := by simp [Y, e₀, sphereEval_apply]
  have he1 : Y e₁ = -1 := by simp [Y, e₁, sphereEval_apply]
  refine ⟨hY, hTf, by rw [hTf, he0, mul_one], by rw [hTf, he1]; ring, ?_,
    sphericalMean_sphericalHarmonic_eq_zero (by omega) Y hY⟩
  rw [hTf, hTf, he0, he1]; norm_num

/-- Concrete witness on $\mathbb{S}^1 \subset \mathbb{R}^2$: for
$Y = (X_0^2 - X_1^2)|_{\mathbb{S}^1}$, `cosineTransform 2 Y` scales $Y$ by `1 / 2` and is
non-constant (`1 / 2 ≠ -(1 / 2)` at $e_0$ and $e_1$). -/
theorem cosineTransform_fin_two_sub_sq_witness :
    let Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ℝ) :=
      sphereEval (X 0 ^ 2 - X 1 ^ 2 : MvPolynomial (Fin 2) ℝ)
    let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    let e₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨EuclideanSpace.single 1 1, by simp⟩
    Y ∈ sphericalHarmonicSubmodule (Fin 2) 2 ∧
      (∀ u, cosineTransform 2 Y u = (1 / 2 : ℝ) * Y u) ∧
      cosineTransform 2 Y e₀ = 1 / 2 ∧
      cosineTransform 2 Y e₁ = -(1 / 2) ∧
      cosineTransform 2 Y e₀ ≠ cosineTransform 2 Y e₁ := by
  intro Y e₀ e₁
  have hY : Y ∈ sphericalHarmonicSubmodule (Fin 2) (2 * 1) :=
    sphereEval_sub_sq_mem_sphericalHarmonicSubmodule_fin_two.1
  have hTf (u : 𝕊 2) : cosineTransform 2 Y u = (1 / 2 : ℝ) * Y u := by
    rw [cosineTransform_sphericalHarmonic_even (by omega) (by norm_num) 1 Y hY u,
      cosineEigenvalue_one]; norm_num
  have he0 : Y e₀ = 1 := by simp [Y, e₀, sphereEval_apply]
  have he1 : Y e₁ = -1 := by simp [Y, e₁, sphereEval_apply]
  refine ⟨hY, hTf, by rw [hTf, he0, mul_one], by rw [hTf, he1]; ring, ?_⟩
  rw [hTf, hTf, he0, he1]; norm_num

/-- Concrete gradient eigenvalue witness on $\mathbb{S}^2 \subset \mathbb{R}^3$ for
$P = X_0^2 - X_1^2 \in \mathcal{H}_2(\mathbb{R}^3)$: the spherical gradient $L^2$ eigenvalue is
$2(2 + 3 - 2) = 6$. -/
theorem integral_norm_gradient_homogZeroExt_sq_fin_three_witness :
    let P : MvPolynomial (Fin 3) ℝ := X 0 ^ 2 - X 1 ^ 2
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ‖gradient (homogZeroExt 2 P) u.1‖ ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      6 * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (MvPolynomial.eval u.1 P) ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  intro P
  have hid := integral_norm_gradient_homogZeroExt_sq (n := 3) (by omega) 2
    sub_sq_mem_harmonicSubmodule_fin_three
  have h6 : ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) + ((3 : ℕ) : ℝ) - 2) = 6 := by norm_num
  rw [h6] at hid; exact hid

end Witnesses

end MvPolynomial
end
