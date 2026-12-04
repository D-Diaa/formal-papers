module

public import PaperLib.Probability.Distributions.Elliptical
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosDef

/-!
# Angular Central Gaussian Distributions on the Unit Sphere

For a finite-dimensional real Euclidean space `E = EuclideanSpace ℝ ι` (`[Nonempty ι]`) and a
positive-definite scatter matrix `S : Matrix ι ι ℝ`, the **angular central Gaussian (ACG)**
distribution on the unit sphere `Metric.sphere (0 : E) 1` is the law of the radial direction
`Z / ‖Z‖` of a centered multivariate Gaussian vector `Z ~ N(0, S)` (or, more generally, any
centered elliptically symmetric random vector with radial density and scatter `S = P * Pᵀ`). Its
density with respect to the unnormalized surface Hausdorff measure
`(volume : Measure E).toSphere` is

`p(x; S) = Γ(n / 2) / (2 * π ^ (n / 2) * √(det S)) * ⟪x, S⁻¹ x⟫ ^ (-n / 2)`,

where `n = Fintype.card ι`.

## Main declarations

* `ProbabilityTheory.angularCentralGaussianPDFReal`: real-valued ACG density on `E` (vanishing off
  `S.PosDef ∧ x ≠ 0`).
* `ProbabilityTheory.angularCentralGaussianPDF`: `ℝ≥0∞`-valued ACG density on
  `Metric.sphere (0 : E) 1`.
* `ProbabilityTheory.angularCentralGaussianMeasure`: ACG measure on `Metric.sphere (0 : E) 1`,
  defined via `Measure.withDensity` against `(volume : Measure E).toSphere`.
* `ProbabilityTheory.angularCentralGaussianMeasure_one`: for `S = 1`, the ACG measure coincides
  with `TauCeti.Probability.uniformSphereMeasure E`.
* `ProbabilityTheory.multivariateGaussian_zero_eq_map_stdGaussian_matrix`: pushforward of
  `stdGaussian E` under `P : Matrix ι ι ℝ` equals `multivariateGaussian 0 (P * Pᵀ)`.
* `ProbabilityTheory.multivariateGaussian_map_sphereDirection`: for `S.PosDef` and `[Nonempty ι]`,
  pushing `multivariateGaussian 0 S` forward along `TauCeti.sphereDirection e` yields
  `angularCentralGaussianMeasure S`.
* `ProbabilityTheory.isProbabilityMeasure_angularCentralGaussianMeasure`:
  `angularCentralGaussianMeasure S` is a probability measure whenever `S.PosDef` and
  `[Nonempty ι]`.
* `ProbabilityTheory.hasPDF_of_hasLaw_angularCentralGaussianMeasure` and
  `ProbabilityTheory.pdf_eq_angularCentralGaussianPDF_of_hasLaw`: `HasPDF` and `MeasureTheory.pdf`
  identifications against `(volume : Measure E).toSphere`.
* `ProbabilityTheory.elliptical_radialDensity_map_sphereDirection`: invariance of the directional
  law under the radial generator `φ` of any centered elliptically symmetric probability measure
  `(volume.withDensity (fun x ↦ φ ‖x‖)).map (ellipticalTransform 0 P)` with invertible `P`.
* `ProbabilityTheory.isProbabilityMeasure_angularCentralGaussianMeasure_fin_two` and
  `ProbabilityTheory.angularCentralGaussianMeasure_anisotropic_ne_uniformSphereMeasure_fin_two`:
  nontrivial `Fin 2` witnesses separating anisotropic ACG laws from the uniform sphere law.

## References

* D. E. Tyler, "Statistical analysis for the angular central Gaussian distribution on the sphere",
  *Biometrika* 74(3), 579–589, 1987.
* A. M. Zoubir, V. Koivunen, E. Ollila, and M. Muma, *Robust Statistics for Signal Processing*,
  Cambridge University Press, 2018, Section 4.2.
-/

public section

noncomputable section

open Matrix MeasureTheory Metric Real Set TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace MatrixOrder

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### 1. Angular Central Gaussian Density -/

section Density

/-- Real-valued density of the angular central Gaussian distribution with scatter matrix `S` on
`EuclideanSpace ℝ ι` relative to `(volume : Measure (EuclideanSpace ℝ ι)).toSphere`, vanishing
when `¬ S.PosDef` or `x = 0`. -/
def angularCentralGaussianPDFReal (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ := by
  classical
  exact if S.PosDef ∧ x ≠ 0 then
    Real.Gamma ((Fintype.card ι : ℝ) / 2) /
      (2 * Real.pi ^ ((Fintype.card ι : ℝ) / 2) * Real.sqrt S.det) *
      ⟪x, S⁻¹.toEuclideanLin x⟫_ℝ ^ (-((Fintype.card ι : ℝ) / 2))
  else 0

theorem angularCentralGaussianPDFReal_def (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    angularCentralGaussianPDFReal S x = by
      classical
      exact if S.PosDef ∧ x ≠ 0 then
        Real.Gamma ((Fintype.card ι : ℝ) / 2) /
          (2 * Real.pi ^ ((Fintype.card ι : ℝ) / 2) * Real.sqrt S.det) *
          ⟪x, S⁻¹.toEuclideanLin x⟫_ℝ ^ (-((Fintype.card ι : ℝ) / 2))
      else 0 := by
  rw [angularCentralGaussianPDFReal]

@[simp]
theorem angularCentralGaussianPDFReal_of_posDef {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    angularCentralGaussianPDFReal S x =
      Real.Gamma ((Fintype.card ι : ℝ) / 2) /
        (2 * Real.pi ^ ((Fintype.card ι : ℝ) / 2) * Real.sqrt S.det) *
        ⟪x, S⁻¹.toEuclideanLin x⟫_ℝ ^ (-((Fintype.card ι : ℝ) / 2)) := by
  classical
  rw [angularCentralGaussianPDFReal]
  simp [hS, hx]

@[simp]
theorem angularCentralGaussianPDFReal_of_not_posDef {S : Matrix ι ι ℝ} (hS : ¬ S.PosDef)
    (x : EuclideanSpace ℝ ι) :
    angularCentralGaussianPDFReal S x = 0 := by
  classical
  rw [angularCentralGaussianPDFReal]
  simp [hS]

@[simp]
theorem angularCentralGaussianPDFReal_zero (S : Matrix ι ι ℝ) :
    angularCentralGaussianPDFReal S 0 = 0 := by
  classical
  rw [angularCentralGaussianPDFReal]
  simp

private lemma inner_inv_toEuclideanLin_pos {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    0 < ⟪x, S⁻¹.toEuclideanLin x⟫_ℝ := by
  have hinv : S⁻¹.PosDef := hS.inv
  have hne : (WithLp.ofLp x : ι → ℝ) ≠ 0 := fun h ↦ hx (WithLp.ofLp_injective 2 h)
  have hdot := hinv.dotProduct_mulVec_pos hne
  simpa [Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct_comm] using hdot

/-- For a positive-definite scatter matrix `S` on a nonempty index type `ι` and any nonzero
vector `x`, `angularCentralGaussianPDFReal S x` is strictly positive. -/
theorem angularCentralGaussianPDFReal_pos [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    0 < angularCentralGaussianPDFReal S x := by
  rw [angularCentralGaussianPDFReal_of_posDef hS hx]
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hgamma : 0 < Real.Gamma ((Fintype.card ι : ℝ) / 2) :=
    Real.Gamma_pos_of_pos (half_pos hcard)
  have hdet : 0 < Real.sqrt S.det := Real.sqrt_pos.2 hS.det_pos
  have hquad : 0 < ⟪x, S⁻¹.toEuclideanLin x⟫_ℝ := inner_inv_toEuclideanLin_pos hS hx
  positivity

/-- `angularCentralGaussianPDFReal S x` is nonnegative for all `S` and `x`. -/
theorem angularCentralGaussianPDFReal_nonneg (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    0 ≤ angularCentralGaussianPDFReal S x := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [angularCentralGaussianPDFReal]
    split_ifs <;> simp [Fintype.card_eq_zero]
  by_cases h : S.PosDef ∧ x ≠ 0
  · exact (angularCentralGaussianPDFReal_pos h.1 h.2).le
  · rw [angularCentralGaussianPDFReal]
    simp [h]

/-- At the identity scatter matrix `S = 1` and a unit vector `x`, the real ACG density equals the
reciprocal surface area of the unit sphere. -/
theorem angularCentralGaussianPDFReal_one {x : EuclideanSpace ℝ ι} (hx : ‖x‖ = 1) :
    angularCentralGaussianPDFReal (1 : Matrix ι ι ℝ) x =
      (2 * Real.pi ^ ((Fintype.card ι : ℝ) / 2) /
        Real.Gamma ((Fintype.card ι : ℝ) / 2))⁻¹ := by
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
  rw [angularCentralGaussianPDFReal_of_posDef Matrix.PosDef.one hx0]
  have hquad : ⟪x, (1 : Matrix ι ι ℝ)⁻¹.toEuclideanLin x⟫_ℝ = 1 := by
    simp [inv_one, hx]
  simp only [Matrix.det_one, Real.sqrt_one, mul_one, hquad, Real.one_rpow]
  field_simp

/-- Measurability of `angularCentralGaussianPDFReal S` on `EuclideanSpace ℝ ι`. -/
@[fun_prop]
theorem measurable_angularCentralGaussianPDFReal (S : Matrix ι ι ℝ) :
    Measurable (angularCentralGaussianPDFReal S) := by
  classical
  by_cases hS : S.PosDef
  · have hfn : angularCentralGaussianPDFReal S =
        fun x ↦ if x ≠ 0 then
          Real.Gamma ((Fintype.card ι : ℝ) / 2) /
            (2 * Real.pi ^ ((Fintype.card ι : ℝ) / 2) * Real.sqrt S.det) *
            ⟪x, S⁻¹.toEuclideanLin x⟫_ℝ ^ (-((Fintype.card ι : ℝ) / 2))
        else 0 := by
      funext x
      rw [angularCentralGaussianPDFReal]
      simp [hS]
    rw [hfn]
    refine Measurable.ite (measurableSet_singleton (0 : EuclideanSpace ℝ ι)).compl ?_
      measurable_const
    have hcont : Continuous fun x : EuclideanSpace ℝ ι ↦ ⟪x, S⁻¹.toEuclideanLin x⟫_ℝ :=
      continuous_id.inner ((Matrix.toEuclideanLin S⁻¹).continuous_of_finiteDimensional)
    exact measurable_const.mul (hcont.measurable.pow_const _)
  · have hfn : angularCentralGaussianPDFReal S = 0 := by
      funext x
      exact angularCentralGaussianPDFReal_of_not_posDef hS x
    rw [hfn]
    exact measurable_const

/-- Continuity of `angularCentralGaussianPDFReal S` on the unit sphere `Metric.sphere 0 1`. -/
theorem continuousOn_angularCentralGaussianPDFReal (S : Matrix ι ι ℝ) :
    ContinuousOn (angularCentralGaussianPDFReal S) (sphere (0 : EuclideanSpace ℝ ι) 1) := by
  by_cases hS : S.PosDef
  · have hEq : Set.EqOn (angularCentralGaussianPDFReal S)
        (fun x ↦ Real.Gamma ((Fintype.card ι : ℝ) / 2) /
          (2 * Real.pi ^ ((Fintype.card ι : ℝ) / 2) * Real.sqrt S.det) *
          ⟪x, S⁻¹.toEuclideanLin x⟫_ℝ ^ (-((Fintype.card ι : ℝ) / 2)))
        (sphere (0 : EuclideanSpace ℝ ι) 1) := fun x hx ↦
      angularCentralGaussianPDFReal_of_posDef hS (ne_zero_of_mem_sphere one_ne_zero ⟨x, hx⟩)
    refine ContinuousOn.congr ?_ hEq
    refine continuousOn_const.mul ?_
    have hquad : Continuous fun x : EuclideanSpace ℝ ι ↦ ⟪x, S⁻¹.toEuclideanLin x⟫_ℝ :=
      continuous_id.inner ((Matrix.toEuclideanLin S⁻¹).continuous_of_finiteDimensional)
    refine hquad.continuousOn.rpow_const fun x hx ↦ Or.inl ?_
    exact (inner_inv_toEuclideanLin_pos hS (ne_zero_of_mem_sphere one_ne_zero ⟨x, hx⟩)).ne'
  · have hEq : Set.EqOn (angularCentralGaussianPDFReal S) 0
        (sphere (0 : EuclideanSpace ℝ ι) 1) := fun x _ ↦
      angularCentralGaussianPDFReal_of_not_posDef hS x
    exact continuousOn_const.congr hEq

/-- Extended nonnegative ACG density on `Metric.sphere (0 : EuclideanSpace ℝ ι) 1`. -/
def angularCentralGaussianPDF (S : Matrix ι ι ℝ)
    (x : sphere (0 : EuclideanSpace ℝ ι) 1) : ℝ≥0∞ :=
  ENNReal.ofReal (angularCentralGaussianPDFReal S (x : EuclideanSpace ℝ ι))

theorem angularCentralGaussianPDF_def (S : Matrix ι ι ℝ)
    (x : sphere (0 : EuclideanSpace ℝ ι) 1) :
    angularCentralGaussianPDF S x =
      ENNReal.ofReal (angularCentralGaussianPDFReal S (x : EuclideanSpace ℝ ι)) := by
  rw [angularCentralGaussianPDF]

@[simp]
theorem angularCentralGaussianPDF_eq_ofReal (S : Matrix ι ι ℝ)
    (x : sphere (0 : EuclideanSpace ℝ ι) 1) :
    angularCentralGaussianPDF S x =
      ENNReal.ofReal (angularCentralGaussianPDFReal S (x : EuclideanSpace ℝ ι)) := by
  rw [angularCentralGaussianPDF]

/-- Positivity of the extended ACG density on the unit sphere for positive-definite `S` and
nonempty `ι`. -/
theorem angularCentralGaussianPDF_pos [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (x : sphere (0 : EuclideanSpace ℝ ι) 1) :
    0 < angularCentralGaussianPDF S x := by
  rw [angularCentralGaussianPDF_def, ENNReal.ofReal_pos]
  exact angularCentralGaussianPDFReal_pos hS (ne_zero_of_mem_sphere one_ne_zero x)

/-- Measurability of `angularCentralGaussianPDF S` on the unit sphere. -/
@[fun_prop]
theorem measurable_angularCentralGaussianPDF (S : Matrix ι ι ℝ) :
    Measurable (angularCentralGaussianPDF S) := by
  have hfun : angularCentralGaussianPDF S =
      fun x : sphere (0 : EuclideanSpace ℝ ι) 1 ↦
        ENNReal.ofReal (angularCentralGaussianPDFReal S (x : EuclideanSpace ℝ ι)) :=
    funext (angularCentralGaussianPDF_def S)
  rw [hfun]
  fun_prop

end Density

/-! ### 2. Angular Central Gaussian Measure and Gaussian/Elliptical Pushforwards -/

section Measure

/-- The **angular central Gaussian (ACG) measure** on `Metric.sphere (0 : EuclideanSpace ℝ ι) 1`
with scatter matrix `S`, defined as `(volume : Measure (EuclideanSpace ℝ ι)).toSphere` weighted
by `angularCentralGaussianPDF S`. -/
def angularCentralGaussianMeasure (S : Matrix ι ι ℝ) :
    Measure (sphere (0 : EuclideanSpace ℝ ι) 1) :=
  ((volume : Measure (EuclideanSpace ℝ ι)).toSphere).withDensity (angularCentralGaussianPDF S)

theorem angularCentralGaussianMeasure_def (S : Matrix ι ι ℝ) :
    angularCentralGaussianMeasure S =
      ((volume : Measure (EuclideanSpace ℝ ι)).toSphere).withDensity
        (angularCentralGaussianPDF S) := by
  rw [angularCentralGaussianMeasure]

/-- At `S = 1`, the angular central Gaussian measure coincides with
`TauCeti.Probability.uniformSphereMeasure`. -/
theorem angularCentralGaussianMeasure_one :
    angularCentralGaussianMeasure (1 : Matrix ι ι ℝ) =
      uniformSphereMeasure (EuclideanSpace ℝ ι) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · ext s
    have hs : s = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x _ ↦
      ne_zero_of_mem_sphere one_ne_zero x (Subsingleton.elim _ _)
    simp [hs]
  rw [angularCentralGaussianMeasure_def, uniformSphereMeasure_def, toSphere_volume_apply_univ,
    finrank_euclideanSpace]
  have hconst : angularCentralGaussianPDF (1 : Matrix ι ι ℝ) =
      fun _ ↦ (ENNReal.ofReal (2 * Real.pi ^ ((Fintype.card ι : ℝ) / 2) /
        Real.Gamma ((Fintype.card ι : ℝ) / 2)))⁻¹ := by
    funext x
    rw [angularCentralGaussianPDF_def,
      angularCentralGaussianPDFReal_one (mem_sphere_zero_iff_norm.1 x.2)]
    have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
    have hgamma : 0 < Real.Gamma ((Fintype.card ι : ℝ) / 2) :=
      Real.Gamma_pos_of_pos (half_pos hcard)
    exact ENNReal.ofReal_inv_of_pos (by positivity)
  rw [hconst, withDensity_const]

/-- Pushing `stdGaussian (EuclideanSpace ℝ ι)` forward under the linear map induced by any
matrix `P : Matrix ι ι ℝ` produces `multivariateGaussian 0 (P * Pᵀ)`. -/
theorem multivariateGaussian_zero_eq_map_stdGaussian_matrix (P : Matrix ι ι ℝ) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (Matrix.toEuclideanCLM (𝕜 := ℝ) P) =
      multivariateGaussian 0 (P * Pᵀ) := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) P
  have hPSD : (P * Pᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.one.posSemidef.mul_mul_conjTranspose_same P
  refine IsGaussian.ext ?_ ?_
  · rw [integral_map L.continuous.measurable.aemeasurable aestronglyMeasurable_id]
    change ∫ x, L x ∂stdGaussian (EuclideanSpace ℝ ι) =
      ∫ x, x ∂multivariateGaussian 0 (P * Pᵀ)
    rw [integral_id_multivariateGaussian, L.integral_comp_id_comm IsGaussian.integrable_id,
      integral_id_stdGaussian, map_zero]
  · ext x y
    rw [covarianceBilin_multivariateGaussian hPSD,
      covarianceBilin_map IsGaussian.memLp_two_id L, covarianceBilin_stdGaussian,
      innerSL_apply_apply]
    have hadj : ContinuousLinearMap.adjoint L = Matrix.toEuclideanCLM (𝕜 := ℝ) Pᵀ := by
      rw [Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_adjoint,
      hadj, ← mul_apply_eq_comp, ← map_mul, Matrix.inner_toEuclideanCLM]

omit [DecidableEq ι] in
private lemma radial_gaussian_integral [Nonempty ι] {a : ℝ} (ha : 0 < a) :
    ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (Fintype.card ι - 1)) *
        ENNReal.ofReal ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
          Real.exp (-(a * r ^ 2) / 2)) =
      ENNReal.ofReal (Real.Gamma ((Fintype.card ι : ℝ) / 2) /
        (2 * Real.pi ^ ((Fintype.card ι : ℝ) / 2)) * a ^ (-((Fintype.card ι : ℝ) / 2))) := by
  set n : ℕ := Fintype.card ι
  have hn : 0 < n := Fintype.card_pos
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have hb : 0 < a / 2 := half_pos ha
  have hint_eq :
      (∫ r in Ioi (0 : ℝ), r ^ (n - 1) * Real.exp (-(a / 2) * r ^ 2)) =
        (a / 2) ^ (-(n : ℝ) / 2) * (1 / 2) * Real.Gamma ((n : ℝ) / 2) := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (n : ℝ) - 1) (b := a / 2)
      two_pos (by linarith) hb
    have hpow : Set.EqOn (fun r : ℝ ↦ r ^ (n - 1) * Real.exp (-(a / 2) * r ^ 2))
        (fun r : ℝ ↦ r ^ ((n : ℝ) - 1) * Real.exp (-(a / 2) * r ^ 2)) (Ioi 0) := by
      intro r _
      dsimp only
      rw [← hcast, Real.rpow_natCast]
    have hsub : ((n : ℝ) - 1 + 1) = (n : ℝ) := by ring
    rw [setIntegral_congr_fun measurableSet_Ioi hpow]
    simpa [hsub, neg_div] using h
  have hint_lin :
      (∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (n - 1)) *
          ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(a * r ^ 2) / 2))) =
        ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) *
          ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * Real.exp (-(a / 2) * r ^ 2)) := by
    have hfun : ∀ r ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (n - 1)) *
          ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(a * r ^ 2) / 2)) =
          ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) *
            (r ^ (n - 1) * Real.exp (-(a / 2) * r ^ 2))) := by
      intro r hr
      rw [← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
      congr 1
      ring_nf
    rw [setLIntegral_congr_fun measurableSet_Ioi hfun]
    have hint_integrable :
        IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * Real.exp (-(a / 2) * r ^ 2)) (Ioi 0) := by
      have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := (n : ℝ) - 1) (b := a / 2)
        (by linarith) two_pos hb
      refine hi.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [← hcast, Real.rpow_natCast]
      congr 2
      norm_cast
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_integrable.const_mul _)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
        mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (mul_nonneg (pow_nonneg hr.le _) (Real.exp_pos _).le)),
      integral_const_mul]
  rw [hint_lin, hint_eq]
  congr 1
  have h2pi : (2 * Real.pi) ^ (-(n : ℝ) / 2) =
      (2 : ℝ) ^ (-(n : ℝ) / 2) * Real.pi ^ (-(n : ℝ) / 2) := by
    rw [Real.mul_rpow two_pos.le Real.pi_pos.le]
  have ha2 : (a / 2) ^ (-(n : ℝ) / 2) =
      a ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [div_eq_mul_inv, Real.mul_rpow ha.le (by positivity),
      Real.inv_rpow two_pos.le, neg_div, Real.rpow_neg two_pos.le, inv_inv]
  have h2cancel : (2 : ℝ) ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add two_pos, neg_div, neg_add_cancel, Real.rpow_zero]
  have hpi_inv : Real.pi ^ (-(n : ℝ) / 2) = (Real.pi ^ ((n : ℝ) / 2))⁻¹ := by
    rw [neg_div, Real.rpow_neg Real.pi_pos.le]
  rw [h2pi, ha2, hpi_inv, ← neg_div]
  calc (2 : ℝ) ^ (-(n : ℝ) / 2) * (Real.pi ^ ((n : ℝ) / 2))⁻¹ *
        (a ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 2) * (1 / 2) * Real.Gamma ((n : ℝ) / 2))
      = ((2 : ℝ) ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 2)) *
          (Real.Gamma ((n : ℝ) / 2) / (2 * Real.pi ^ ((n : ℝ) / 2)) * a ^ (-(n : ℝ) / 2)) := by
        ring
    _ = Real.Gamma ((n : ℝ) / 2) / (2 * Real.pi ^ ((n : ℝ) / 2)) * a ^ (-(n : ℝ) / 2) := by
        rw [h2cancel, one_mul]

/-- **Gaussian-to-ACG pushforward theorem**: if `Z ~ N(0, S)` with `S.PosDef` and `[Nonempty ι]`,
then `TauCeti.sphereDirection e Z` follows `angularCentralGaussianMeasure S`. -/
theorem multivariateGaussian_map_sphereDirection [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (e : sphere (0 : EuclideanSpace ℝ ι) 1) :
    (multivariateGaussian 0 S).map (sphereDirection e) = angularCentralGaussianMeasure S := by
  ext s hs
  rw [Measure.map_apply (measurable_sphereDirection e) hs,
    multivariateGaussian_eq_withDensity hS 0,
    withDensity_apply _ ((measurable_sphereDirection e) hs),
    ← lintegral_indicator ((measurable_sphereDirection e) hs),
    angularCentralGaussianMeasure_def, withDensity_apply _ hs, ← lintegral_indicator hs]
  let φ : EuclideanSpace ℝ ι → ℝ≥0∞ :=
    ((sphereDirection e ⁻¹' s).indicator (multivariateGaussianPDF 0 S))
  have hφ : Measurable φ :=
    (measurable_multivariateGaussianPDF 0 S).indicator ((measurable_sphereDirection e) hs)
  rw [lintegral_eq_lintegral_toSphere_lintegral_Ioi hφ]
  refine lintegral_congr fun u ↦ ?_
  by_cases hu : u ∈ s
  · have hinner : ∀ r ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (Module.finrank ℝ (EuclideanSpace ℝ ι) - 1)) * φ (r • (u : _)) =
          ENNReal.ofReal (S.det ^ (-(1 : ℝ) / 2)) *
            (ENNReal.ofReal (r ^ (Fintype.card ι - 1)) *
              ENNReal.ofReal ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
                Real.exp (-(⟪(u : EuclideanSpace ℝ ι),
                  S⁻¹.toEuclideanLin (u : EuclideanSpace ℝ ι)⟫_ℝ * r ^ 2) / 2))) := by
      intro r hr
      have hr0 : 0 < r := mem_Ioi.1 hr
      have hdir : sphereDirection e (r • (u : EuclideanSpace ℝ ι)) = u :=
        sphereDirection_smul_of_pos e hr0 u
      have hmem : r • (u : EuclideanSpace ℝ ι) ∈ sphereDirection e ⁻¹' s := by
        simpa [hdir] using hu
      simp only [φ, Set.indicator_of_mem hmem, multivariateGaussianPDF_def,
        multivariateGaussianPDFReal_def, sub_zero]
      have hquad : ⟪r • (u : EuclideanSpace ℝ ι),
          S⁻¹.toEuclideanLin (r • (u : EuclideanSpace ℝ ι))⟫_ℝ =
          r ^ 2 * ⟪(u : EuclideanSpace ℝ ι), S⁻¹.toEuclideanLin (u : EuclideanSpace ℝ ι)⟫_ℝ := by
        rw [map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
        ring
      have harg : -⟪r • (u : EuclideanSpace ℝ ι),
          S⁻¹.toEuclideanLin (r • (u : EuclideanSpace ℝ ι))⟫_ℝ / 2 =
          -(⟪(u : EuclideanSpace ℝ ι), S⁻¹.toEuclideanLin (u : EuclideanSpace ℝ ι)⟫_ℝ * r ^ 2) /
            2 := by
        rw [hquad]
        ring
      rw [harg,
        show (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
          Real.exp (-(⟪(u : EuclideanSpace ℝ ι),
            S⁻¹.toEuclideanLin (u : EuclideanSpace ℝ ι)⟫_ℝ * r ^ 2) / 2) =
          S.det ^ (-(1 : ℝ) / 2) * ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
            Real.exp (-(⟪(u : EuclideanSpace ℝ ι),
              S⁻¹.toEuclideanLin (u : EuclideanSpace ℝ ι)⟫_ℝ * r ^ 2) / 2)) by ring,
        ENNReal.ofReal_mul (Real.rpow_nonneg hS.det_pos.le _), finrank_euclideanSpace]
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner, lintegral_const_mul _ (by fun_prop),
      radial_gaussian_integral (inner_inv_toEuclideanLin_pos hS
        (ne_zero_of_mem_sphere one_ne_zero u)),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hS.det_pos.le _),
      Set.indicator_of_mem hu, angularCentralGaussianPDF_eq_ofReal,
      angularCentralGaussianPDFReal_of_posDef hS (ne_zero_of_mem_sphere one_ne_zero u)]
    congr 1
    have hdet : S.det ^ (-(1 : ℝ) / 2) = (Real.sqrt S.det)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hS.det_pos.le]
      congr 1
      ring
    rw [hdet]
    field_simp
  · have hzero : ∀ r ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (Module.finrank ℝ (EuclideanSpace ℝ ι) - 1)) * φ (r • (u : _)) = 0 := by
      intro r hr
      have hdir : sphereDirection e (r • (u : EuclideanSpace ℝ ι)) = u :=
        sphereDirection_smul_of_pos e (mem_Ioi.1 hr) u
      have hnot : r • (u : EuclideanSpace ℝ ι) ∉ sphereDirection e ⁻¹' s := by
        simpa [hdir] using hu
      simp [φ, Set.indicator_of_notMem hnot]
    rw [setLIntegral_congr_fun measurableSet_Ioi hzero, lintegral_zero, Set.indicator_of_notMem hu]

/-- For `S.PosDef` and `[Nonempty ι]`, `angularCentralGaussianMeasure S` is a probability measure
on the unit sphere. -/
theorem isProbabilityMeasure_angularCentralGaussianMeasure [Nonempty ι] {S : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    IsProbabilityMeasure (angularCentralGaussianMeasure S) := by
  obtain ⟨u⟩ := (inferInstance : Nonempty ι)
  let e : sphere (0 : EuclideanSpace ℝ ι) 1 :=
    ⟨EuclideanSpace.single u 1, by simp [mem_sphere_iff_norm, PiLp.norm_single]⟩
  rw [← multivariateGaussian_map_sphereDirection hS e]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_sphereDirection e).aemeasurable).2
    inferInstance

/-- Every random vector distributed according to `angularCentralGaussianMeasure S` has a density
with respect to `(volume : Measure (EuclideanSpace ℝ ι)).toSphere`. -/
theorem hasPDF_of_hasLaw_angularCentralGaussianMeasure {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → sphere (0 : EuclideanSpace ℝ ι) 1}
    {S : Matrix ι ι ℝ} (hX : HasLaw X (angularCentralGaussianMeasure S) P) :
    HasPDF X P ((volume : Measure (EuclideanSpace ℝ ι)).toSphere) :=
  Probability.hasPDF_of_hasLaw_withDensity (measurable_angularCentralGaussianPDF S).aemeasurable
    (by rwa [← angularCentralGaussianMeasure_def])

/-- The density of an ACG-distributed random vector with respect to
`(volume : Measure (EuclideanSpace ℝ ι)).toSphere` agrees almost everywhere with
`angularCentralGaussianPDF S`. -/
theorem pdf_eq_angularCentralGaussianPDF_of_hasLaw {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → sphere (0 : EuclideanSpace ℝ ι) 1}
    {S : Matrix ι ι ℝ} (hX : HasLaw X (angularCentralGaussianMeasure S) P) :
    pdf X P ((volume : Measure (EuclideanSpace ℝ ι)).toSphere) =ᵐ[volume.toSphere]
      angularCentralGaussianPDF S :=
  Probability.pdf_eq_of_hasLaw_withDensity (measurable_angularCentralGaussianPDF S).aemeasurable
    (by rwa [← angularCentralGaussianMeasure_def])

/-- **Generator-invariance of the angular central Gaussian law**: for any radial probability
measure `Q = volume.withDensity (fun x ↦ φ ‖x‖)` on `EuclideanSpace ℝ ι` and any invertible matrix
`P : Matrix ι ι ℝ`, the radial direction `sphereDirection e` of an elliptical draw
`Q.map (ellipticalTransform 0 P)` follows `angularCentralGaussianMeasure (P * Pᵀ)`, independent
of the radial generator `φ`. -/
theorem elliptical_radialDensity_map_sphereDirection [Nonempty ι]
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ)
    [IsProbabilityMeasure ((volume : Measure (EuclideanSpace ℝ ι)).withDensity fun x ↦ φ ‖x‖)]
    {P : Matrix ι ι ℝ} (hP : IsUnit P) (e : sphere (0 : EuclideanSpace ℝ ι) 1) :
    (((volume : Measure (EuclideanSpace ℝ ι)).withDensity fun x ↦ φ ‖x‖).map
        (ellipticalTransform 0 P)).map (sphereDirection e) =
      angularCentralGaussianMeasure (P * Pᵀ) := by
  let Q : Measure (EuclideanSpace ℝ ι) := volume.withDensity fun x ↦ φ ‖x‖
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) P
  let ψ : sphere (0 : EuclideanSpace ℝ ι) 1 → sphere (0 : EuclideanSpace ℝ ι) 1 :=
    fun u ↦ sphereDirection e (L (u : EuclideanSpace ℝ ι))
  have hψ : Measurable ψ := (measurable_sphereDirection e).comp (L.continuous.measurable.comp
    measurable_subtype_coe)
  have hae_comp (μ : Measure (EuclideanSpace ℝ ι)) (hμ0 : μ {0} = 0) :
      (μ.map (ellipticalTransform 0 P)).map (sphereDirection e) =
        (μ.map (sphereDirection e)).map ψ := by
    rw [Measure.map_map (measurable_sphereDirection e) (measurable_ellipticalTransform 0 P),
      Measure.map_map hψ (measurable_sphereDirection e)]
    refine Measure.map_congr ?_
    have hnz : ∀ᵐ x ∂μ, x ≠ 0 := by
      simpa [ae_iff] using hμ0
    filter_upwards [hnz] with x hx
    simp only [Function.comp_apply, ellipticalTransform_apply, add_zero, ψ]
    have hL_apply : Matrix.toEuclideanLin P x = L x := rfl
    rw [hL_apply]
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hscale : L x = ‖x‖ • L (sphereDirection e x : EuclideanSpace ℝ ι) := by
      rw [← L.map_smul, norm_smul_sphereDirection]
    have hLdir_ne : L (sphereDirection e x : EuclideanSpace ℝ ι) ≠ 0 := by
      intro h0
      have hinj : Function.Injective L := fun u v huv ↦ by
        have hdet : P.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det P).mp hP).ne_zero
        exact (P.toEuclideanCLE hdet).injective (by simpa [L] using huv)
      have hdir0 : (sphereDirection e x : EuclideanSpace ℝ ι) = 0 := hinj (by simpa using h0)
      exact ne_zero_of_mem_sphere one_ne_zero (sphereDirection e x) hdir0
    rw [hscale]
    ext1
    rw [coe_sphereDirection_of_ne_zero e (smul_ne_zero hnorm_pos.ne' hLdir_ne),
      coe_sphereDirection_of_ne_zero e hLdir_ne, NormedSpace.normalize_smul_of_pos hnorm_pos]
  have hQ0 : Q {0} = 0 := by
    rw [withDensity_apply _ (measurableSet_singleton 0),
      setLIntegral_measure_zero _ _ (measure_singleton _)]
  have hQ_dir : Q.map (sphereDirection e) = uniformSphereMeasure (EuclideanSpace ℝ ι) := by
    have hprod := map_sphereDirection_prod_norm_withDensity e hφ
    have hfst := congrArg (Measure.map Prod.fst) hprod
    have hprobQ : IsProbabilityMeasure (Q.map (‖·‖)) :=
      (Measure.isProbabilityMeasure_map_iff measurable_norm.aemeasurable).2 inferInstance
    rwa [Measure.map_map measurable_fst ((measurable_sphereDirection e).prodMk measurable_norm),
      Measure.map_fst_prod, measure_univ, one_smul] at hfst
  have hG0 : (stdGaussian (EuclideanSpace ℝ ι)) {0} = 0 := by
    rw [stdGaussian_eq_withDensity, withDensity_apply _ (measurableSet_singleton 0),
      setLIntegral_measure_zero _ _ (measure_singleton _)]
  have hL_ell : (ellipticalTransform (0 : EuclideanSpace ℝ ι) P) = L := by
    funext x
    simp [L, ellipticalTransform_apply, Matrix.toEuclideanCLM_apply]
  have hPPT : (P * Pᵀ).PosDef := by
    have hinj : Function.Injective P.vecMul := fun u v huv ↦ by
      have hunit := (Matrix.isUnit_iff_isUnit_det P).mp hP
      have h1 := congrArg (· ᵥ* P⁻¹) huv
      simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv P hunit] using h1
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.one.mul_mul_conjTranspose_same hinj
  rw [hae_comp Q hQ0, hQ_dir, ← stdGaussian_map_sphereDirection e,
    ← hae_comp (stdGaussian (EuclideanSpace ℝ ι)) hG0, hL_ell,
    multivariateGaussian_zero_eq_map_stdGaussian_matrix P,
    multivariateGaussian_map_sphereDirection hPPT e]

end Measure

/-! ### 3. Nontrivial `Fin 2` Witnesses -/

section Witnesses

/-- Positive witness: `angularCentralGaussianMeasure` on `EuclideanSpace ℝ (Fin 2)` with
anisotropic positive-definite scatter `diagonal ![4, 1]` is a probability measure. -/
theorem isProbabilityMeasure_angularCentralGaussianMeasure_fin_two :
    IsProbabilityMeasure (angularCentralGaussianMeasure (Matrix.diagonal ![4, 1])) := by
  have hpd : (Matrix.diagonal ![4, 1] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  exact isProbabilityMeasure_angularCentralGaussianMeasure hpd

/-- Separation witness: on `EuclideanSpace ℝ (Fin 2)`, the anisotropic ACG measure with scatter
`diagonal ![4, 1]` differs from the uniform sphere measure. -/
theorem angularCentralGaussianMeasure_anisotropic_ne_uniformSphereMeasure_fin_two :
    angularCentralGaussianMeasure (Matrix.diagonal ![4, 1]) ≠
      uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := by
  intro heq
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
  have hS : S.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hpdf := congrArg (fun μ : Measure _ ↦
    μ.rnDeriv (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) heq
  let e : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp [mem_sphere_iff_norm, PiLp.norm_single]⟩
  have hRN1 :
      (angularCentralGaussianMeasure S).rnDeriv
          (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere =ᵐ[volume.toSphere]
        angularCentralGaussianPDF S :=
    Measure.rnDeriv_withDensity _ (measurable_angularCentralGaussianPDF S)
  have hRN2 :
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).rnDeriv
          (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere =ᵐ[volume.toSphere]
        angularCentralGaussianPDF (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [← angularCentralGaussianMeasure_one]
    exact Measure.rnDeriv_withDensity _ (measurable_angularCentralGaussianPDF 1)
  have hae : angularCentralGaussianPDF S =ᵐ[volume.toSphere]
      angularCentralGaussianPDF (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    hRN1.symm.trans (hpdf.symm ▸ hRN2)
  have hcontS : Continuous (angularCentralGaussianPDF S) := by
    have hcontR := continuousOn_angularCentralGaussianPDFReal S
    have hc : Continuous (fun x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        angularCentralGaussianPDFReal S (x : EuclideanSpace ℝ (Fin 2))) :=
      hcontR.comp_continuous continuous_subtype_val (fun x ↦ x.2)
    have hfun : angularCentralGaussianPDF S =
        ENNReal.ofReal ∘ fun x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          angularCentralGaussianPDFReal S (x : EuclideanSpace ℝ (Fin 2)) :=
      funext (angularCentralGaussianPDF_def S)
    rw [hfun]
    exact ENNReal.continuous_ofReal.comp hc
  have hcont1 : Continuous (angularCentralGaussianPDF (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    have hcontR := continuousOn_angularCentralGaussianPDFReal (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have hc : Continuous (fun x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        angularCentralGaussianPDFReal (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (x : EuclideanSpace ℝ (Fin 2))) :=
      hcontR.comp_continuous continuous_subtype_val (fun x ↦ x.2)
    have hfun : angularCentralGaussianPDF (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        ENNReal.ofReal ∘ fun x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          angularCentralGaussianPDFReal (1 : Matrix (Fin 2) (Fin 2) ℝ)
            (x : EuclideanSpace ℝ (Fin 2)) :=
      funext (angularCentralGaussianPDF_def 1)
    rw [hfun]
    exact ENNReal.continuous_ofReal.comp hc
  have heq_all : angularCentralGaussianPDF S =
      angularCentralGaussianPDF (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    (Continuous.ae_eq_iff_eq (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere)
      hcontS hcont1).1 hae
  have hval := congrFun heq_all e
  have hvalR := congrArg ENNReal.toReal hval
  have he0 : (e : EuclideanSpace ℝ (Fin 2)) ≠ 0 := ne_zero_of_mem_sphere one_ne_zero e
  have h1 : angularCentralGaussianPDFReal S (e : EuclideanSpace ℝ (Fin 2)) =
      1 / Real.pi := by
    rw [angularCentralGaussianPDFReal_of_posDef hS he0]
    have hdet : S.det = 4 := by simp [S]
    have hinv : S⁻¹ = Matrix.diagonal ![1 / 4, 1] := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [S]
    have hquad : ⟪(e : EuclideanSpace ℝ (Fin 2)),
        S⁻¹.toEuclideanLin (e : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 1 / 4 := by
      simp [e, hinv, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
    simp [hdet, hquad, hsqrt4, Real.Gamma_one]
    ring
  have h2 : angularCentralGaussianPDFReal (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (e : EuclideanSpace ℝ (Fin 2)) = 1 / (2 * Real.pi) := by
    rw [angularCentralGaussianPDFReal_one (mem_sphere_zero_iff_norm.1 e.2)]
    simp [Real.Gamma_one]
  rw [angularCentralGaussianPDF_eq_ofReal, angularCentralGaussianPDF_eq_ofReal,
    ENNReal.toReal_ofReal (angularCentralGaussianPDFReal_nonneg _ _),
    ENNReal.toReal_ofReal (angularCentralGaussianPDFReal_nonneg _ _), h1, h2] at hvalR
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp at hvalR
  linarith

end Witnesses

end ProbabilityTheory
