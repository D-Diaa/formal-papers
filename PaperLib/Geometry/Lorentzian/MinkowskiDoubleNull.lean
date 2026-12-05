module

public import PaperLib.Geometry.Lorentzian.DoubleNullFrame

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Concrete Four-Dimensional Lorentzian Double Null Frame Witnesses

This module constructs explicit four-dimensional Lorentzian double null frame witnesses and
sharpness counterexamples complementing `PaperLib.Geometry.Lorentzian.DoubleNullFrame`:

* The **Minkowski spherical double null frame** `Lorentzian.minkowskiDoubleNullFrame`
  `(∂_t + ∂_r, ∂_t - ∂_r, θ̂, φ̂)` on `{x ∈ ℝ⁴ | x₁² + x₂² > 0}` with `minkowskiMetric4`,
  verifying `IsOpticalUnitLapse`, computing `χ_{AB} = (1/r) δ_{AB}`, `χ̄_{AB} = -(1/r) δ_{AB}`,
  `η_A = η̄_A = 0`, and proving the strict inequality
  `∇_{e₀} e₀ ≠ ∇̸_{e₀} e₀ + (1/2) χ₀₀ L + (1/2) χ̄₀₀ Lbar` (refuting the swapped `χ`/`χ̄`
  covariant-derivative formula).
* The globally smooth curved four-dimensional Lorentzian spacetime `(ℝ⁴, twistedNullMetric)` with
  metric `g = -2 (du ⊗ dv + dv ⊗ du) + (dx + 2 u dv)² + dy²` and global unit-lapse optical frame
  `Lorentzian.twistedDoubleNullFrame`, proving `IsLorentzianMetric 3 twistedNullMetric`,
  `IsOpticalUnitLapse`, nonvanishing torsion `η₀ = -1/2`, and nonvanishing deformation tensor
  component `⁽ᴸ⁾π(Lbar, e₀) = -2`.

All proofs use standard Lean axioms only.

## Main declarations

* `Lorentzian.minkowskiNullOpen`, `Lorentzian.minkowskiRadius`,
  `Lorentzian.minkowskiDoubleNullFrame`
* `Lorentzian.isOpticalUnitLapse_minkowskiDoubleNullFrame`,
  `Lorentzian.minkowskiDoubleNullFrame_chi`, `Lorentzian.minkowskiDoubleNullFrame_chiBar`,
  `Lorentzian.minkowskiDoubleNullFrame_eta`, `Lorentzian.minkowskiDoubleNullFrame_etaBar`,
  `Lorentzian.minkowskiDoubleNullFrame_covDeriv_e_e_ne_swapped`
* `Lorentzian.twistedNullMetric`, `Lorentzian.isLorentzianMetric_twistedNullMetric`,
  `Lorentzian.twistedDoubleNullFrame`, `Lorentzian.isOpticalUnitLapse_twistedDoubleNullFrame`,
  `Lorentzian.twistedDoubleNullFrame_eta_zero`,
  `Lorentzian.twistedDoubleNullFrame_lieDerivMetric_L_Lbar_e_zero`
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Manifold Set TauCeti.Manifold Topology
  VectorField
open scoped ContDiff Manifold

namespace Lorentzian

/-! ### 1. Minkowski Spherical Double Null Frame Witness -/

section MinkowskiWitness

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private def b4 (i : Fin 4) : E4 := EuclideanSpace.basisFun (Fin 4) ℝ i

@[simp] private theorem b4_apply (i j : Fin 4) : b4 i j = if j = i then 1 else 0 := by
  simp [b4, EuclideanSpace.basisFun_apply]

/-- Open domain `{x ∈ ℝ⁴ | x₁² + x₂² > 0}` (complement of the spatial `x₃`-axis) for the standard
spherical double null frame on 4D Minkowski space. -/
def minkowskiNullOpen : Set (EuclideanSpace ℝ (Fin 4)) := {x | 0 < x 1 ^ 2 + x 2 ^ 2}

/-- Unfolding lemma for `minkowskiNullOpen`. -/
theorem minkowskiNullOpen_def :
    minkowskiNullOpen = {x : EuclideanSpace ℝ (Fin 4) | 0 < x 1 ^ 2 + x 2 ^ 2} := by rfl

/-- Membership characterization for `minkowskiNullOpen`. -/
@[simp] theorem mem_minkowskiNullOpen {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ minkowskiNullOpen ↔ 0 < x 1 ^ 2 + x 2 ^ 2 := by rfl

/-- `minkowskiNullOpen` is open in `ℝ⁴`. -/
theorem isOpen_minkowskiNullOpen : IsOpen minkowskiNullOpen :=
  isOpen_lt continuous_const <|
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.pow 2))

/-- Spatial Euclidean radius `r(x) = √(x₁² + x₂² + x₃²)` on `ℝ⁴`. -/
def minkowskiRadius (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  Real.sqrt (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)

/-- Unfolding lemma for `minkowskiRadius`. -/
theorem minkowskiRadius_def (x : EuclideanSpace ℝ (Fin 4)) :
    minkowskiRadius x = Real.sqrt (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by rfl

private def minkowskiRho (x : E4) : ℝ := Real.sqrt (x 1 ^ 2 + x 2 ^ 2)

private theorem minkowskiRho_pos {x : E4} (hx : x ∈ minkowskiNullOpen) : 0 < minkowskiRho x :=
  Real.sqrt_pos.mpr hx

private theorem minkowskiRadius_pos {x : E4} (hx : x ∈ minkowskiNullOpen) :
    0 < minkowskiRadius x := by
  refine Real.sqrt_pos.mpr ?_
  have h1 : 0 < x 1 ^ 2 + x 2 ^ 2 := hx
  nlinarith [sq_nonneg (x 3)]

private theorem minkowskiRho_sq {x : E4} (hx : x ∈ minkowskiNullOpen) :
    minkowskiRho x ^ 2 = x 1 ^ 2 + x 2 ^ 2 :=
  Real.sq_sqrt (le_of_lt hx)

private theorem minkowskiRadius_sq {x : E4} (hx : x ∈ minkowskiNullOpen) :
    minkowskiRadius x ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  have h1 : 0 < x 1 ^ 2 + x 2 ^ 2 := hx
  exact Real.sq_sqrt (by nlinarith [sq_nonneg (x 3)])

private theorem contDiffOn_minkowskiRho : ContDiffOn ℝ ∞ minkowskiRho minkowskiNullOpen := by
  have h1 : ContDiffOn ℝ ∞ (fun x : E4 ↦ x 1 ^ 2 + x 2 ^ 2) minkowskiNullOpen :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.pow 2)).contDiffOn
  exact h1.sqrt fun x hx ↦ ne_of_gt hx

private theorem contDiffOn_minkowskiRadius :
    ContDiffOn ℝ ∞ minkowskiRadius minkowskiNullOpen := by
  have h1 : ContDiffOn ℝ ∞ (fun x : E4 ↦ x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) minkowskiNullOpen :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.pow 2)).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.pow 2)).contDiffOn
  exact h1.sqrt fun x hx ↦ by
    have hpos : 0 < x 1 ^ 2 + x 2 ^ 2 := hx
    linarith [sq_nonneg (x 3)]

private def minkLVec (x : E4) : E4 :=
  b4 0 + (x 1 / minkowskiRadius x) • b4 1 + (x 2 / minkowskiRadius x) • b4 2 +
    (x 3 / minkowskiRadius x) • b4 3

private def minkLbarVec (x : E4) : E4 :=
  b4 0 - (x 1 / minkowskiRadius x) • b4 1 - (x 2 / minkowskiRadius x) • b4 2 -
    (x 3 / minkowskiRadius x) • b4 3

private def minkEVec : Fin 2 → E4 → E4
  | ⟨0, _⟩, x =>
      (x 1 * x 3 / (minkowskiRadius x * minkowskiRho x)) • b4 1 +
      (x 2 * x 3 / (minkowskiRadius x * minkowskiRho x)) • b4 2 -
      (minkowskiRho x / minkowskiRadius x) • b4 3
  | ⟨1, _⟩, x => (-(x 2 / minkowskiRho x)) • b4 1 + (x 1 / minkowskiRho x) • b4 2

private def minkL (x : E4) : TangentSpace 𝓘(ℝ, E4) x :=
  (NormedSpace.fromTangentSpace x).symm (minkLVec x)

private def minkLbar (x : E4) : TangentSpace 𝓘(ℝ, E4) x :=
  (NormedSpace.fromTangentSpace x).symm (minkLbarVec x)

private def minkE : Fin 2 → Π x : E4, TangentSpace 𝓘(ℝ, E4) x
  | A, x => (NormedSpace.fromTangentSpace x).symm (minkEVec A x)

/-- The standard **Minkowski spherical double null frame** `(∂_t + ∂_r, ∂_t - ∂_r, θ̂, φ̂)` on
`minkowskiNullOpen = {x ∈ ℝ⁴ | x₁² + x₂² > 0}` with `minkowskiMetric4`. -/
def minkowskiDoubleNullFrame : DoubleNullFrame minkowskiMetric4 minkowskiNullOpen where
  isOpen := isOpen_minkowskiNullOpen
  finrank_eq_four := by simp
  L := minkL
  Lbar := minkLbar
  e := minkE
  contMDiffOn_L := by
    rw [contMDiffOn_vectorSpace_iff_contDiffOn]
    have hr := contDiffOn_minkowskiRadius
    have hr0 : ∀ x ∈ minkowskiNullOpen, minkowskiRadius x ≠ 0 :=
      fun x hx ↦ (minkowskiRadius_pos hx).ne'
    have hq (i : Fin 4) : ContDiffOn ℝ ∞ (fun x : E4 ↦ x i / minkowskiRadius x)
        minkowskiNullOpen :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn).div hr hr0
    exact (((contDiffOn_const.add ((hq 1).smul contDiffOn_const)).add
      ((hq 2).smul contDiffOn_const)).add ((hq 3).smul contDiffOn_const))
  contMDiffOn_Lbar := by
    rw [contMDiffOn_vectorSpace_iff_contDiffOn]
    have hr := contDiffOn_minkowskiRadius
    have hr0 : ∀ x ∈ minkowskiNullOpen, minkowskiRadius x ≠ 0 :=
      fun x hx ↦ (minkowskiRadius_pos hx).ne'
    have hq (i : Fin 4) : ContDiffOn ℝ ∞ (fun x : E4 ↦ x i / minkowskiRadius x)
        minkowskiNullOpen :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn).div hr hr0
    exact (((contDiffOn_const.sub ((hq 1).smul contDiffOn_const)).sub
      ((hq 2).smul contDiffOn_const)).sub ((hq 3).smul contDiffOn_const))
  contMDiffOn_e A := by
    rw [contMDiffOn_vectorSpace_iff_contDiffOn]
    have hr := contDiffOn_minkowskiRadius
    have hρ := contDiffOn_minkowskiRho
    have hr0 : ∀ x ∈ minkowskiNullOpen, minkowskiRadius x ≠ 0 :=
      fun x hx ↦ (minkowskiRadius_pos hx).ne'
    have hρ0 : ∀ x ∈ minkowskiNullOpen, minkowskiRho x ≠ 0 :=
      fun x hx ↦ (minkowskiRho_pos hx).ne'
    fin_cases A
    · have hc (i : Fin 4) : ContDiffOn ℝ ∞
          (fun x : E4 ↦ x i * x 3 / (minkowskiRadius x * minkowskiRho x)) minkowskiNullOpen :=
        (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.contDiffOn)).div
          (hr.mul hρ) (fun x hx ↦ mul_ne_zero (hr0 x hx) (hρ0 x hx))
      exact (((hc 1).smul contDiffOn_const).add ((hc 2).smul contDiffOn_const)).sub
        ((hρ.div hr hr0).smul contDiffOn_const)
    · have h1 : ContDiffOn ℝ ∞ (fun x : E4 ↦ -(x 2 / minkowskiRho x)) minkowskiNullOpen :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.contDiffOn).div hρ hρ0).neg
      have h2 : ContDiffOn ℝ ∞ (fun x : E4 ↦ x 1 / minkowskiRho x) minkowskiNullOpen :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.contDiffOn).div hρ hρ0
      exact (h1.smul contDiffOn_const).add (h2.smul contDiffOn_const)
  g_L_L x hx := by
    have hr0 : minkowskiRadius x ≠ 0 := (minkowskiRadius_pos hx).ne'
    have hrsq := minkowskiRadius_sq hx
    rw [minkowskiMetric4_apply]
    simp only [minkL, ContinuousLinearEquiv.apply_symm_apply, minkLVec, minkowskiBilin4CLM_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b4_apply, Fin.isValue]
    norm_num
    field_simp [hr0]; linarith
  g_Lbar_Lbar x hx := by
    have hr0 : minkowskiRadius x ≠ 0 := (minkowskiRadius_pos hx).ne'
    have hrsq := minkowskiRadius_sq hx
    rw [minkowskiMetric4_apply]
    simp only [minkLbar, ContinuousLinearEquiv.apply_symm_apply, minkLbarVec,
      minkowskiBilin4CLM_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, b4_apply, Fin.isValue]
    norm_num
    field_simp [hr0]; linarith
  g_L_Lbar x hx := by
    have hr0 : minkowskiRadius x ≠ 0 := (minkowskiRadius_pos hx).ne'
    have hrsq := minkowskiRadius_sq hx
    rw [minkowskiMetric4_apply]
    simp only [minkL, minkLbar, ContinuousLinearEquiv.apply_symm_apply, minkLVec, minkLbarVec,
      minkowskiBilin4CLM_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      b4_apply, Fin.isValue]
    norm_num
    field_simp [hr0]; linarith
  g_L_e x hx A := by
    have hr0 : minkowskiRadius x ≠ 0 := (minkowskiRadius_pos hx).ne'
    have hρ0 : minkowskiRho x ≠ 0 := (minkowskiRho_pos hx).ne'
    have hρsq := minkowskiRho_sq hx
    rw [minkowskiMetric4_apply]
    fin_cases A
    · simp only [minkL, minkE, ContinuousLinearEquiv.apply_symm_apply, minkLVec, minkEVec,
        minkowskiBilin4CLM_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        b4_apply, Fin.isValue]
      norm_num
      field_simp [hr0, hρ0]; rw [hρsq]; ring
    · simp only [minkL, minkE, ContinuousLinearEquiv.apply_symm_apply, minkLVec, minkEVec,
        minkowskiBilin4CLM_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b4_apply,
        Fin.isValue]
      norm_num
      field_simp [hr0, hρ0]; ring
  g_Lbar_e x hx A := by
    have hr0 : minkowskiRadius x ≠ 0 := (minkowskiRadius_pos hx).ne'
    have hρ0 : minkowskiRho x ≠ 0 := (minkowskiRho_pos hx).ne'
    have hρsq := minkowskiRho_sq hx
    rw [minkowskiMetric4_apply]
    fin_cases A
    · simp only [minkLbar, minkE, ContinuousLinearEquiv.apply_symm_apply, minkLbarVec, minkEVec,
        minkowskiBilin4CLM_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        b4_apply, Fin.isValue]
      norm_num
      field_simp [hr0, hρ0]; rw [hρsq]; ring
    · simp only [minkLbar, minkE, ContinuousLinearEquiv.apply_symm_apply, minkLbarVec, minkEVec,
        minkowskiBilin4CLM_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        b4_apply, Fin.isValue]
      norm_num
      field_simp [hr0, hρ0]; ring
  g_e_e x hx A B := by
    have hr0 : minkowskiRadius x ≠ 0 := (minkowskiRadius_pos hx).ne'
    have hρ0 : minkowskiRho x ≠ 0 := (minkowskiRho_pos hx).ne'
    have hρsq := minkowskiRho_sq hx
    have hrsq := minkowskiRadius_sq hx
    rw [minkowskiMetric4_apply]
    fin_cases A <;> fin_cases B
    · simp only [minkE, ContinuousLinearEquiv.apply_symm_apply, minkEVec, minkowskiBilin4CLM_apply,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, b4_apply, Fin.isValue]
      norm_num
      field_simp [hr0, hρ0]; nlinarith
    · simp only [minkE, ContinuousLinearEquiv.apply_symm_apply, minkEVec, minkowskiBilin4CLM_apply,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, b4_apply, Fin.isValue]
      norm_num
      field_simp [hr0, hρ0]; ring
    · simp only [minkE, ContinuousLinearEquiv.apply_symm_apply, minkEVec, minkowskiBilin4CLM_apply,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, b4_apply, Fin.isValue]
      norm_num
      field_simp [hr0, hρ0]; ring
    · simp only [minkE, ContinuousLinearEquiv.apply_symm_apply, minkEVec, minkowskiBilin4CLM_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b4_apply, Fin.isValue]
      norm_num
      field_simp [hr0, hρ0]; linarith

/-- Explicit formula for the outgoing null vector field `L = ∂_t + ∂_r` of
`minkowskiDoubleNullFrame`. -/
@[simp] theorem minkowskiDoubleNullFrame_L (x : EuclideanSpace ℝ (Fin 4)) :
    minkowskiDoubleNullFrame.L x =
      (NormedSpace.fromTangentSpace x).symm
        (EuclideanSpace.basisFun (Fin 4) ℝ 0 +
          (x 1 / minkowskiRadius x) • EuclideanSpace.basisFun (Fin 4) ℝ 1 +
          (x 2 / minkowskiRadius x) • EuclideanSpace.basisFun (Fin 4) ℝ 2 +
          (x 3 / minkowskiRadius x) • EuclideanSpace.basisFun (Fin 4) ℝ 3) := by
  rfl

/-- Explicit formula for the incoming null vector field `Lbar = ∂_t - ∂_r` of
`minkowskiDoubleNullFrame`. -/
@[simp] theorem minkowskiDoubleNullFrame_Lbar (x : EuclideanSpace ℝ (Fin 4)) :
    minkowskiDoubleNullFrame.Lbar x =
      (NormedSpace.fromTangentSpace x).symm
        (EuclideanSpace.basisFun (Fin 4) ℝ 0 -
          (x 1 / minkowskiRadius x) • EuclideanSpace.basisFun (Fin 4) ℝ 1 -
          (x 2 / minkowskiRadius x) • EuclideanSpace.basisFun (Fin 4) ℝ 2 -
          (x 3 / minkowskiRadius x) • EuclideanSpace.basisFun (Fin 4) ℝ 3) := by
  rfl

/-- Explicit formula for the polar unit frame field `e₀ = θ̂` of `minkowskiDoubleNullFrame`. -/
@[simp] theorem minkowskiDoubleNullFrame_e_zero (x : EuclideanSpace ℝ (Fin 4)) :
    minkowskiDoubleNullFrame.e 0 x =
      (NormedSpace.fromTangentSpace x).symm
        ((x 1 * x 3 / (minkowskiRadius x * Real.sqrt (x 1 ^ 2 + x 2 ^ 2))) •
            EuclideanSpace.basisFun (Fin 4) ℝ 1 +
          (x 2 * x 3 / (minkowskiRadius x * Real.sqrt (x 1 ^ 2 + x 2 ^ 2))) •
            EuclideanSpace.basisFun (Fin 4) ℝ 2 -
          (Real.sqrt (x 1 ^ 2 + x 2 ^ 2) / minkowskiRadius x) •
            EuclideanSpace.basisFun (Fin 4) ℝ 3) := by
  rfl

/-- Explicit formula for the azimuthal unit frame field `e₁ = φ̂` of `minkowskiDoubleNullFrame`. -/
@[simp] theorem minkowskiDoubleNullFrame_e_one (x : EuclideanSpace ℝ (Fin 4)) :
    minkowskiDoubleNullFrame.e 1 x =
      (NormedSpace.fromTangentSpace x).symm
        ((-(x 2 / Real.sqrt (x 1 ^ 2 + x 2 ^ 2))) • EuclideanSpace.basisFun (Fin 4) ℝ 1 +
          (x 1 / Real.sqrt (x 1 ^ 2 + x 2 ^ 2)) • EuclideanSpace.basisFun (Fin 4) ℝ 2) := by
  rfl

private theorem hasFDerivAt_minkowskiRadius {x : E4} (hx : x ∈ minkowskiNullOpen) :
    HasFDerivAt minkowskiRadius
      ((x 1 / minkowskiRadius x) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4) +
       (x 2 / minkowskiRadius x) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4) +
       (x 3 / minkowskiRadius x) • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)) x := by
  have hr0 : minkowskiRadius x ≠ 0 := (minkowskiRadius_pos hx).ne'
  have hs0 : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≠ 0 := by
    have h1 : 0 < x 1 ^ 2 + x 2 ^ 2 := hx
    linarith [sq_nonneg (x 3)]
  have hp (i : Fin 4) : HasFDerivAt (fun y : E4 ↦ y i ^ 2)
      ((2 * x i) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
    simpa [pow_one, mul_comm] using ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := x)).pow 2
  have hsq := ((hp 1).add (hp 2)).add (hp 3)
  have hraw := hsq.sqrt hs0
  have hraw' : HasFDerivAt minkowskiRadius _ x := hraw
  convert hraw' using 1
  ext u
  simp only [add_apply, smul_apply, smul_eq_mul, EuclideanSpace.proj, PiLp.proj_apply]
  change _ = 1 / (2 * minkowskiRadius x) * (2 * x 1 * u 1 + 2 * x 2 * u 2 + 2 * x 3 * u 3)
  field_simp [hr0]

private theorem minkowskiMetric4_leviCivita_L {x : E4} (hx : x ∈ minkowskiNullOpen)
    (u v : TangentSpace 𝓘(ℝ, E4) x) :
    minkowskiMetric4 x (minkowskiMetric4.leviCivitaConnection minkowskiDoubleNullFrame.L x u) v =
      (NormedSpace.fromTangentSpace x u 1 * NormedSpace.fromTangentSpace x v 1 +
        NormedSpace.fromTangentSpace x u 2 * NormedSpace.fromTangentSpace x v 2 +
        NormedSpace.fromTangentSpace x u 3 * NormedSpace.fromTangentSpace x v 3) /
        minkowskiRadius x -
        (x 1 * NormedSpace.fromTangentSpace x u 1 +
          x 2 * NormedSpace.fromTangentSpace x u 2 +
          x 3 * NormedSpace.fromTangentSpace x u 3) *
          (x 1 * NormedSpace.fromTangentSpace x v 1 +
            x 2 * NormedSpace.fromTangentSpace x v 2 +
            x 3 * NormedSpace.fromTangentSpace x v 3) /
          minkowskiRadius x ^ 3 := by
  have hr0 : minkowskiRadius x ≠ 0 := (minkowskiRadius_pos hx).ne'
  have hdr := hasFDerivAt_minkowskiRadius hx
  have hq (i : Fin 4) : HasFDerivAt (fun y : E4 ↦ y i / minkowskiRadius y)
      ((minkowskiRadius x ^ 2)⁻¹ •
        ((minkowskiRadius x) • EuclideanSpace.proj (𝕜 := ℝ) i -
          x i • ((x 1 / minkowskiRadius x) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4) +
            (x 2 / minkowskiRadius x) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4) +
            (x 3 / minkowskiRadius x) • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)))) x := by
    have hmul := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := x)).mul
      ((hasFDerivAt_inv hr0).comp x hdr)
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
    · simp only [Pi.mul_apply, Function.comp_apply, EuclideanSpace.proj, PiLp.proj_apply,
        div_eq_mul_inv]
    · ext w
      simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply, smul_eq_mul,
        EuclideanSpace.proj, PiLp.proj_apply]
      field_simp [hr0]; ring
  have hL_fd : HasFDerivAt minkLVec
      (0 +
        ((minkowskiRadius x ^ 2)⁻¹ •
          (minkowskiRadius x • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4) -
            x 1 • ((x 1 / minkowskiRadius x) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4) +
              (x 2 / minkowskiRadius x) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4) +
              (x 3 / minkowskiRadius x) • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)))).smulRight
          (b4 1) +
        ((minkowskiRadius x ^ 2)⁻¹ •
          (minkowskiRadius x • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4) -
            x 2 • ((x 1 / minkowskiRadius x) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4) +
              (x 2 / minkowskiRadius x) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4) +
              (x 3 / minkowskiRadius x) • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)))).smulRight
          (b4 2) +
        ((minkowskiRadius x ^ 2)⁻¹ •
          (minkowskiRadius x • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4) -
            x 3 • ((x 1 / minkowskiRadius x) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4) +
              (x 2 / minkowskiRadius x) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4) +
              (x 3 / minkowskiRadius x) • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)))).smulRight
          (b4 3)) x :=
    (((hasFDerivAt_const (b4 0) x).add ((hq 1).smul_const (b4 1))).add
      ((hq 2).smul_const (b4 2))).add ((hq 3).smul_const (b4 3))
  have hmd : MDiffAt (T% minkowskiDoubleNullFrame.L) x := minkowskiDoubleNullFrame.mdiffAt_L hx
  have hcov : NormedSpace.fromTangentSpace x
      (minkowskiMetric4.leviCivitaConnection minkowskiDoubleNullFrame.L x u) =
      fderiv ℝ minkLVec x (NormedSpace.fromTangentSpace x u) := by
    have hlc := leviCivitaConnection_constNondegenerateMetric_apply minkowskiBilin4CLM
      minkowskiBilin4CLM_isSymm minkowskiBilin4CLM_nondegenerate hmd u
    change NormedSpace.fromTangentSpace x
        ((constNondegenerateMetric minkowskiBilin4CLM minkowskiBilin4CLM_isSymm
          minkowskiBilin4CLM_nondegenerate).leviCivitaConnection
          minkowskiDoubleNullFrame.L x u) = _
    rw [hlc]
    have hflat := leviCivitaConnection_eq_fderiv_model_space
      (V := minkowskiDoubleNullFrame.L) hL_fd.differentiableAt (NormedSpace.fromTangentSpace x u)
    have hsymm : (tangentSpaceCastModel (𝓡 4) x).symm (NormedSpace.fromTangentSpace x u) = u :=
      (NormedSpace.fromTangentSpace x).symm_apply_apply u
    rwa [hsymm] at hflat
  rw [minkowskiMetric4_apply, hcov, hL_fd.fderiv]
  simp only [minkowskiBilin4CLM_apply, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b4_apply,
    EuclideanSpace.proj, PiLp.proj_apply, Fin.isValue]
  norm_num
  field_simp [hr0]; ring

private theorem minkowskiMetric4_leviCivita_Lbar {x : E4} (hx : x ∈ minkowskiNullOpen)
    (u v : TangentSpace 𝓘(ℝ, E4) x) :
    minkowskiMetric4 x
        (minkowskiMetric4.leviCivitaConnection minkowskiDoubleNullFrame.Lbar x u) v =
      -minkowskiMetric4 x
        (minkowskiMetric4.leviCivitaConnection minkowskiDoubleNullFrame.L x u) v := by
  have hr0 : minkowskiRadius x ≠ 0 := (minkowskiRadius_pos hx).ne'
  have hdr := hasFDerivAt_minkowskiRadius hx
  have hq (i : Fin 4) : HasFDerivAt (fun y : E4 ↦ y i / minkowskiRadius y)
      ((minkowskiRadius x ^ 2)⁻¹ •
        ((minkowskiRadius x) • EuclideanSpace.proj (𝕜 := ℝ) i -
          x i • ((x 1 / minkowskiRadius x) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4) +
            (x 2 / minkowskiRadius x) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4) +
            (x 3 / minkowskiRadius x) • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)))) x := by
    have hmul := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := x)).mul
      ((hasFDerivAt_inv hr0).comp x hdr)
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
    · simp only [Pi.mul_apply, Function.comp_apply, EuclideanSpace.proj, PiLp.proj_apply,
        div_eq_mul_inv]
    · ext w
      simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply, smul_eq_mul,
        EuclideanSpace.proj, PiLp.proj_apply]
      field_simp [hr0]; ring
  have hLb_fd : HasFDerivAt minkLbarVec
      (0 -
        ((minkowskiRadius x ^ 2)⁻¹ •
          (minkowskiRadius x • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4) -
            x 1 • ((x 1 / minkowskiRadius x) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4) +
              (x 2 / minkowskiRadius x) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4) +
              (x 3 / minkowskiRadius x) • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)))).smulRight
          (b4 1) -
        ((minkowskiRadius x ^ 2)⁻¹ •
          (minkowskiRadius x • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4) -
            x 2 • ((x 1 / minkowskiRadius x) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4) +
              (x 2 / minkowskiRadius x) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4) +
              (x 3 / minkowskiRadius x) • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)))).smulRight
          (b4 2) -
        ((minkowskiRadius x ^ 2)⁻¹ •
          (minkowskiRadius x • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4) -
            x 3 • ((x 1 / minkowskiRadius x) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4) +
              (x 2 / minkowskiRadius x) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4) +
              (x 3 / minkowskiRadius x) • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)))).smulRight
          (b4 3)) x :=
    (((hasFDerivAt_const (b4 0) x).sub ((hq 1).smul_const (b4 1))).sub
      ((hq 2).smul_const (b4 2))).sub ((hq 3).smul_const (b4 3))
  have hmd : MDiffAt (T% minkowskiDoubleNullFrame.Lbar) x :=
    minkowskiDoubleNullFrame.mdiffAt_Lbar hx
  have hcov : NormedSpace.fromTangentSpace x
      (minkowskiMetric4.leviCivitaConnection minkowskiDoubleNullFrame.Lbar x u) =
      fderiv ℝ minkLbarVec x (NormedSpace.fromTangentSpace x u) := by
    have hlc := leviCivitaConnection_constNondegenerateMetric_apply minkowskiBilin4CLM
      minkowskiBilin4CLM_isSymm minkowskiBilin4CLM_nondegenerate hmd u
    change NormedSpace.fromTangentSpace x
        ((constNondegenerateMetric minkowskiBilin4CLM minkowskiBilin4CLM_isSymm
          minkowskiBilin4CLM_nondegenerate).leviCivitaConnection
          minkowskiDoubleNullFrame.Lbar x u) = _
    rw [hlc]
    have hflat := leviCivitaConnection_eq_fderiv_model_space
      (V := minkowskiDoubleNullFrame.Lbar) hLb_fd.differentiableAt
      (NormedSpace.fromTangentSpace x u)
    have hsymm : (tangentSpaceCastModel (𝓡 4) x).symm (NormedSpace.fromTangentSpace x u) = u :=
      (NormedSpace.fromTangentSpace x).symm_apply_apply u
    rwa [hsymm] at hflat
  rw [minkowskiMetric4_apply, hcov, hLb_fd.fderiv, minkowskiMetric4_leviCivita_L hx u v]
  simp only [minkowskiBilin4CLM_apply, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, b4_apply, EuclideanSpace.proj, PiLp.proj_apply, Fin.isValue]
  norm_num
  field_simp [hr0]; ring

/-- The Minkowski spherical double null frame satisfies `IsOpticalUnitLapse`. -/
theorem isOpticalUnitLapse_minkowskiDoubleNullFrame :
    minkowskiDoubleNullFrame.IsOpticalUnitLapse :=
  minkowskiDoubleNullFrame.isOpticalUnitLapse_of_closed
    (fun _ hx u v ↦ by
      rw [minkowskiMetric4_leviCivita_L hx, minkowskiMetric4_leviCivita_L hx]; ring)
    (fun _ hx u v ↦ by
      rw [minkowskiMetric4_leviCivita_Lbar hx, minkowskiMetric4_leviCivita_Lbar hx,
        minkowskiMetric4_leviCivita_L hx, minkowskiMetric4_leviCivita_L hx]; ring)

/-- Outgoing null second fundamental form of the Minkowski spherical frame:
`χ_{AB}(x) = (1 / r(x)) δ_{AB}`. -/
theorem minkowskiDoubleNullFrame_chi {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ minkowskiNullOpen)
    (A B : Fin 2) :
    minkowskiDoubleNullFrame.chi A B x = if A = B then 1 / minkowskiRadius x else 0 := by
  have hr0 : minkowskiRadius x ≠ 0 := (minkowskiRadius_pos hx).ne'
  have hρ0 : minkowskiRho x ≠ 0 := (minkowskiRho_pos hx).ne'
  have hρsq := minkowskiRho_sq hx
  have hrsq := minkowskiRadius_sq hx
  have hρ4 : minkowskiRho x ^ 4 = (x 1 ^ 2 + x 2 ^ 2) ^ 2 := by
    linear_combination (minkowskiRho x ^ 2 + x 1 ^ 2 + x 2 ^ 2) * hρsq
  have hr4 : minkowskiRadius x ^ 4 = (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 2 := by
    linear_combination (minkowskiRadius x ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * hrsq
  rw [DoubleNullFrame.chi_def, minkowskiMetric4_leviCivita_L hx]
  fin_cases A <;> fin_cases B <;>
    simp only [minkowskiDoubleNullFrame, minkE, ContinuousLinearEquiv.apply_symm_apply, minkEVec,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, b4_apply, Fin.isValue,
      ite_true]
  · norm_num; field_simp [hr0, hρ0]; rw [hρ4, hr4, hρsq, hrsq]; ring
  · norm_num; field_simp [hr0, hρ0]; rw [hρsq]; ring
  · norm_num; field_simp [hr0, hρ0]; rw [hρsq]; ring
  · norm_num; field_simp [hr0, hρ0]; rw [hρsq]; ring

/-- Incoming null second fundamental form of the Minkowski spherical frame:
`χ̄_{AB}(x) = -(1 / r(x)) δ_{AB}`. -/
theorem minkowskiDoubleNullFrame_chiBar {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ minkowskiNullOpen) (A B : Fin 2) :
    minkowskiDoubleNullFrame.chiBar A B x = if A = B then -(1 / minkowskiRadius x) else 0 := by
  rw [DoubleNullFrame.chiBar_def, minkowskiMetric4_leviCivita_Lbar hx,
    ← DoubleNullFrame.chi_def, minkowskiDoubleNullFrame_chi hx A B]
  split_ifs <;> simp

/-- Vanishing torsion `η_A = 0` for the Minkowski spherical double null frame. -/
theorem minkowskiDoubleNullFrame_eta {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ minkowskiNullOpen)
    (A : Fin 2) : minkowskiDoubleNullFrame.eta A x = 0 := by
  have hr0 : minkowskiRadius x ≠ 0 := (minkowskiRadius_pos hx).ne'
  have hρ0 : minkowskiRho x ≠ 0 := (minkowskiRho_pos hx).ne'
  have hρsq := minkowskiRho_sq hx
  have hrsq := minkowskiRadius_sq hx
  rw [DoubleNullFrame.eta_def, minkowskiMetric4_leviCivita_L hx]
  fin_cases A <;>
    simp only [minkowskiDoubleNullFrame, minkLbar, minkE, ContinuousLinearEquiv.apply_symm_apply,
      minkLbarVec, minkEVec, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      b4_apply, Fin.isValue]
  · norm_num; field_simp [hr0, hρ0]; rw [hρsq, hrsq]; ring
  · norm_num; field_simp [hr0, hρ0]; ring

/-- Vanishing conjugate torsion `η̄_A = 0` for the Minkowski spherical double null frame. -/
theorem minkowskiDoubleNullFrame_etaBar {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ minkowskiNullOpen) (A : Fin 2) : minkowskiDoubleNullFrame.etaBar A x = 0 := by
  rw [isOpticalUnitLapse_minkowskiDoubleNullFrame.etaBar_eq_neg_eta hx A,
    minkowskiDoubleNullFrame_eta hx A, neg_zero]

/-- **Counterexample to the swapped `χ`/`χ̄` formula for `∇_{e_B} e_A`**: at `x₀ = (0, 1, 0, 0)`
in the Minkowski spherical double null frame,
`∇_{e₀} e₀ ≠ ∇̸_{e₀} e₀ + (1/2) χ₀₀ L + (1/2) χ̄₀₀ Lbar`. -/
theorem minkowskiDoubleNullFrame_covDeriv_e_e_ne_swapped :
    let x₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ 1
    x₀ ∈ minkowskiNullOpen ∧
      minkowskiMetric4.leviCivitaConnection (minkowskiDoubleNullFrame.e 0) x₀
          (minkowskiDoubleNullFrame.e 0 x₀) ≠
        minkowskiDoubleNullFrame.sphereCovDeriv (minkowskiDoubleNullFrame.e 0)
            (minkowskiDoubleNullFrame.e 0) x₀ +
          ((1 / 2 : ℝ) * minkowskiDoubleNullFrame.chi 0 0 x₀) • minkowskiDoubleNullFrame.L x₀ +
          ((1 / 2 : ℝ) * minkowskiDoubleNullFrame.chiBar 0 0 x₀) •
            minkowskiDoubleNullFrame.Lbar x₀ := by
  dsimp only
  set x₀ : E4 := EuclideanSpace.basisFun (Fin 4) ℝ 1
  have hx₀ : x₀ ∈ minkowskiNullOpen := by
    change 0 < (b4 1) 1 ^ 2 + (b4 1) 2 ^ 2
    simp
  refine ⟨hx₀, fun heq ↦ ?_⟩
  have htrue := isOpticalUnitLapse_minkowskiDoubleNullFrame.covDeriv_e_e hx₀ 0 0
  have hrad : minkowskiRadius x₀ = 1 := by
    rw [minkowskiRadius_def]
    simp [x₀, EuclideanSpace.basisFun_apply]
  have hchi : minkowskiDoubleNullFrame.chi 0 0 x₀ = 1 := by
    rw [minkowskiDoubleNullFrame_chi hx₀ 0 0, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), hrad]
    norm_num
  have hchiBar : minkowskiDoubleNullFrame.chiBar 0 0 x₀ = -1 := by
    rw [minkowskiDoubleNullFrame_chiBar hx₀ 0 0, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), hrad]
    norm_num
  have hpair := congrArg (fun v ↦ minkowskiMetric4 x₀ v (minkowskiDoubleNullFrame.L x₀))
    (htrue.symm.trans heq)
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    minkowskiDoubleNullFrame.g_L_L x₀ hx₀, minkowskiDoubleNullFrame.g_Lbar_L hx₀, hchi,
    hchiBar] at hpair
  linarith

end MinkowskiWitness

/-! ### 2. Globally Smooth Curved Twisted Double Null Witness -/

section CurvedTwistedWitness

private def twistedNullBilinCLM (p : E4) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  (-2 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4))) +
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4) +
      (2 * p 0) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4) +
        (2 * p 0) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)) +
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4))

private theorem twistedNullBilinCLM_apply (p u v : E4) :
    twistedNullBilinCLM p u v =
      -2 * (u 0 * v 1 + u 1 * v 0) + (u 2 + 2 * p 0 * u 1) * (v 2 + 2 * p 0 * v 1) + u 3 * v 3 := by
  simp only [twistedNullBilinCLM, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul, EuclideanSpace.proj, PiLp.proj_apply]

private def twistedNullForm (p : E4) :
    TangentSpace 𝓘(ℝ, E4) p →L[ℝ] TangentSpace 𝓘(ℝ, E4) p →L[ℝ] ℝ :=
  (((twistedNullBilinCLM p).comp
    (NormedSpace.fromTangentSpace p).toContinuousLinearMap).flip.comp
    (NormedSpace.fromTangentSpace p).toContinuousLinearMap).flip

private theorem twistedNullForm_apply (p : E4) (u v : TangentSpace 𝓘(ℝ, E4) p) :
    twistedNullForm p u v =
      twistedNullBilinCLM p (NormedSpace.fromTangentSpace p u)
        (NormedSpace.fromTangentSpace p v) := by
  simp [twistedNullForm]

private def twistedToMinkowski (p : E4) : E4 ≃ₗ[ℝ] E4 where
  toFun w := (w 0 + w 1) • b4 0 + (w 0 - w 1) • b4 1 + (w 2 + 2 * p 0 * w 1) • b4 2 + w 3 • b4 3
  invFun z := ((z 0 + z 1) / 2) • b4 0 + ((z 0 - z 1) / 2) • b4 1 +
    (z 2 - p 0 * (z 0 - z 1)) • b4 2 + z 3 • b4 3
  left_inv w := by
    ext i
    (fin_cases i <;>
      (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b4_apply, Fin.isValue]; norm_num));
      ring
  right_inv z := by
    ext i
    (fin_cases i <;>
      (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b4_apply, Fin.isValue]; norm_num))
      <;> ring
  map_add' u v := by
    ext i
    (fin_cases i <;>
      (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b4_apply, Fin.isValue]; norm_num))
      <;> ring
  map_smul' c u := by
    ext i
    (fin_cases i <;>
      (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b4_apply, Fin.isValue,
         RingHom.id_apply]; norm_num))
      <;> ring

private theorem minkowskiBilin4CLM_twistedToMinkowski (p u v : E4) :
    minkowskiBilin4CLM (twistedToMinkowski p u) (twistedToMinkowski p v) =
      twistedNullBilinCLM p u v := by
  simp only [minkowskiBilin4CLM_apply, twistedToMinkowski, twistedNullBilinCLM_apply,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, b4_apply, Fin.isValue]
  norm_num; ring

/-- A globally smooth curved four-dimensional Lorentzian metric on `ℝ⁴` in double-null coordinates
`(u, v, x, y)`,
`g = -2 (du ⊗ dv + dv ⊗ du) + (dx + 2 u dv)² + dy²`,
whose optical functions `u = p₀, v = p₁` have unit lapse `Ω ≡ 1` and nonvanishing torsion
`η₀ = -1/2`. -/
def twistedNullMetric :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := EuclideanSpace ℝ (Fin 4)) where
  toContMDiffSection :=
    ⟨fun p ↦ twistedNullForm p, by
      let A : (p : E4) → TangentSpace 𝓘(ℝ, E4) p →L[ℝ] TangentSpace 𝓘(ℝ, E4) p →L[ℝ] ℝ :=
        fun p ↦ twistedNullForm p
      apply (TauCeti.Manifold.contMDiff_hom_iff
        (V := TangentSpace 𝓘(ℝ, E4)) (W := fun y ↦ TangentSpace 𝓘(ℝ, E4) y →L[ℝ] ℝ) A).2
      intro X hX
      apply (TauCeti.Manifold.contMDiff_hom_iff
        (V := TangentSpace 𝓘(ℝ, E4)) (W := Bundle.Trivial E4 ℝ) (fun y ↦ A y (X y))).2
      intro Y hY
      let X' : E4 → E4 := X
      let Y' : E4 → E4 := Y
      have hX' : ContDiff ℝ ∞ X' := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).1 hX
      have hY' : ContDiff ℝ ∞ Y' := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).1 hY
      have hXc (i : Fin 4) : ContDiff ℝ ∞ (fun p : E4 ↦ X' p i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hX'
      have hYc (i : Fin 4) : ContDiff ℝ ∞ (fun p : E4 ↦ Y' p i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hY'
      have hp0 : ContDiff ℝ ∞ (fun p : E4 ↦ p 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
      have hval : ContDiff ℝ ∞ (fun p : E4 ↦ A p (X p) (Y p)) := by
        have heq : (fun p : E4 ↦ A p (X p) (Y p)) = fun p ↦
            -2 * (X' p 0 * Y' p 1 + X' p 1 * Y' p 0) +
              (X' p 2 + 2 * p 0 * X' p 1) * (Y' p 2 + 2 * p 0 * Y' p 1) +
              X' p 3 * Y' p 3 :=
          funext fun p ↦ (twistedNullForm_apply p (X p) (Y p)).trans
            (twistedNullBilinCLM_apply p (X' p) (Y' p))
        rw [heq]
        exact ((contDiff_const.mul (((hXc 0).mul (hYc 1)).add ((hXc 1).mul (hYc 0)))).add
          (((hXc 2).add ((contDiff_const.mul hp0).mul (hXc 1))).mul
            ((hYc 2).add ((contDiff_const.mul hp0).mul (hYc 1))))).add ((hXc 3).mul (hYc 3))
      intro x; rw [contMDiffAt_totalSpace_iff]
      exact ⟨contMDiffAt_id, hval.contMDiff.contMDiffAt⟩⟩
  symm p := ⟨fun u v ↦ by
    change twistedNullForm p u v = twistedNullForm p v u
    rw [twistedNullForm_apply, twistedNullForm_apply, twistedNullBilinCLM_apply,
      twistedNullBilinCLM_apply]
    ring⟩
  nondegenerate p := by
    have hsep : ∀ u : TangentSpace 𝓘(ℝ, E4) p,
        (∀ v : TangentSpace 𝓘(ℝ, E4) p, (twistedNullForm p).toBilinForm u v = 0) → u = 0 := by
      intro u hu
      apply (NormedSpace.fromTangentSpace p).injective
      rw [map_zero]
      apply (twistedToMinkowski p).injective
      rw [map_zero]
      refine minkowskiBilin4CLM_nondegenerate.1 _ fun w ↦ ?_
      have h := hu ((NormedSpace.fromTangentSpace p).symm ((twistedToMinkowski p).symm w))
      rw [ContinuousLinearMap.toBilinForm_apply, twistedNullForm_apply,
        ContinuousLinearEquiv.apply_symm_apply, ← minkowskiBilin4CLM_twistedToMinkowski,
        LinearEquiv.apply_symm_apply] at h
      exact h
    exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by
      rw [ContinuousLinearMap.toBilinForm_apply, twistedNullForm_apply, twistedNullBilinCLM_apply]
      have h : twistedNullForm p u v = 0 := hv u
      rw [twistedNullForm_apply, twistedNullBilinCLM_apply] at h
      linarith⟩

/-- Pointwise evaluation of `twistedNullMetric`. -/
theorem twistedNullMetric_apply (p u v : EuclideanSpace ℝ (Fin 4)) :
    twistedNullMetric p u v =
      -2 * (u 0 * v 1 + u 1 * v 0) + (u 2 + 2 * p 0 * u 1) * (v 2 + 2 * p 0 * v 1) +
        u 3 * v 3 :=
  (twistedNullForm_apply p u v).trans (twistedNullBilinCLM_apply p u v)

/-- Pointwise evaluation of `twistedNullMetric` on `TangentSpace` vectors. -/
theorem twistedNullMetric_apply_tangent (p : EuclideanSpace ℝ (Fin 4))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) p) :
    twistedNullMetric p u v =
      -2 * (NormedSpace.fromTangentSpace p u 0 * NormedSpace.fromTangentSpace p v 1 +
          NormedSpace.fromTangentSpace p u 1 * NormedSpace.fromTangentSpace p v 0) +
        (NormedSpace.fromTangentSpace p u 2 + 2 * p 0 * NormedSpace.fromTangentSpace p u 1) *
          (NormedSpace.fromTangentSpace p v 2 + 2 * p 0 * NormedSpace.fromTangentSpace p v 1) +
        NormedSpace.fromTangentSpace p u 3 * NormedSpace.fromTangentSpace p v 3 :=
  (twistedNullForm_apply p u v).trans (twistedNullBilinCLM_apply p _ _)

private theorem twistedNullMetric_tangent_apply (p : E4) (u v : TangentSpace 𝓘(ℝ, E4) p) :
    twistedNullMetric p u v =
      twistedNullBilinCLM p (NormedSpace.fromTangentSpace p u)
        (NormedSpace.fromTangentSpace p v) :=
  twistedNullForm_apply p u v

/-- `twistedNullMetric` is a genuine four-dimensional Lorentzian metric (`IsLorentzianMetric 3`). -/
theorem isLorentzianMetric_twistedNullMetric : IsLorentzianMetric 3 twistedNullMetric := by
  rw [isLorentzianMetric_iff]
  intro p
  let φ : TangentSpace 𝓘(ℝ, E4) p ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, E4) p :=
    (NormedSpace.fromTangentSpace p).toLinearEquiv.trans
      ((twistedToMinkowski p).trans (NormedSpace.fromTangentSpace p).symm.toLinearEquiv)
  let e : (twistedNullMetric p).toBilinForm.toQuadraticMap.IsometryEquiv
      (minkowskiMetric4 p).toBilinForm.toQuadraticMap :=
    { toLinearEquiv := φ
      map_app' := fun v ↦ by
        rw [LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply,
          LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply,
          minkowskiMetric4_apply, twistedNullMetric_tangent_apply]
        simp only [φ]
        exact minkowskiBilin4CLM_twistedToMinkowski p _ _ }
  have hm := isLorentzianMetric_iff 3 minkowskiMetric4 |>.1 isLorentzianMetric_minkowskiMetric4 p
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst, QuadraticMap.Equivalent.sigPos_eq ⟨e⟩,
      ← ContMDiffNondegenerateMetric.signature_fst, hm]
  · rw [ContMDiffNondegenerateMetric.signature_snd, QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩,
      ← ContMDiffNondegenerateMetric.signature_snd, hm]

private def twistedLVec (p : E4) : E4 := b4 1 - (2 * p 0) • b4 2

private def twistedL (p : E4) : TangentSpace 𝓘(ℝ, E4) p :=
  (NormedSpace.fromTangentSpace p).symm (twistedLVec p)

private def twistedLbar (p : E4) : TangentSpace 𝓘(ℝ, E4) p :=
  (NormedSpace.fromTangentSpace p).symm (b4 0)

private def twistedEVec : Fin 2 → E4
  | ⟨0, _⟩ => b4 2
  | ⟨1, _⟩ => b4 3

private def twistedE : Fin 2 → Π p : E4, TangentSpace 𝓘(ℝ, E4) p
  | A, p => (NormedSpace.fromTangentSpace p).symm (twistedEVec A)

/-- The global optical unit-lapse double null frame `(∂_v - 2 u ∂_x, ∂_u, ∂_x, ∂_y)` on
`(ℝ⁴, twistedNullMetric)`. -/
def twistedDoubleNullFrame : DoubleNullFrame twistedNullMetric Set.univ where
  isOpen := isOpen_univ
  finrank_eq_four := by simp
  L := twistedL
  Lbar := twistedLbar
  e := twistedE
  contMDiffOn_L := by
    rw [contMDiffOn_vectorSpace_iff_contDiffOn]
    exact contDiffOn_const.sub
      ((contDiffOn_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffOn).smul
        contDiffOn_const)
  contMDiffOn_Lbar := contMDiffOn_vectorSpace_iff_contDiffOn.2 contDiffOn_const
  contMDiffOn_e A := by
    fin_cases A <;> exact contMDiffOn_vectorSpace_iff_contDiffOn.2 contDiffOn_const
  g_L_L p _ := by
    rw [twistedNullMetric_tangent_apply]
    simp only [twistedL, ContinuousLinearEquiv.apply_symm_apply, twistedLVec,
      twistedNullBilinCLM_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, b4_apply,
      Fin.isValue]
    norm_num
  g_Lbar_Lbar p _ := by
    rw [twistedNullMetric_tangent_apply]
    simp only [twistedLbar, ContinuousLinearEquiv.apply_symm_apply, twistedNullBilinCLM_apply,
      b4_apply, Fin.isValue]
    norm_num
  g_L_Lbar p _ := by
    rw [twistedNullMetric_tangent_apply]
    simp only [twistedL, twistedLbar, ContinuousLinearEquiv.apply_symm_apply, twistedLVec,
      twistedNullBilinCLM_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, b4_apply,
      Fin.isValue]
    norm_num
  g_L_e p _ A := by
    rw [twistedNullMetric_tangent_apply]
    fin_cases A <;>
      (simp only [twistedL, twistedE, ContinuousLinearEquiv.apply_symm_apply, twistedLVec,
         twistedEVec, twistedNullBilinCLM_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
         b4_apply, Fin.isValue];
       norm_num)
  g_Lbar_e p _ A := by
    rw [twistedNullMetric_tangent_apply]
    fin_cases A <;>
      (simp only [twistedLbar, twistedE, ContinuousLinearEquiv.apply_symm_apply, twistedEVec,
         twistedNullBilinCLM_apply, b4_apply, Fin.isValue];
       norm_num)
  g_e_e p _ A B := by
    rw [twistedNullMetric_tangent_apply]
    fin_cases A <;> fin_cases B <;>
      (simp only [twistedE, ContinuousLinearEquiv.apply_symm_apply, twistedEVec,
         twistedNullBilinCLM_apply, b4_apply, Fin.isValue];
       norm_num)

/-- Explicit formula for the outgoing null vector field `L = ∂_v - 2 u ∂_x` of
`twistedDoubleNullFrame`. -/
@[simp] theorem twistedDoubleNullFrame_L (p : EuclideanSpace ℝ (Fin 4)) :
    twistedDoubleNullFrame.L p =
      (NormedSpace.fromTangentSpace p).symm
        (EuclideanSpace.basisFun (Fin 4) ℝ 1 -
          (2 * p 0) • EuclideanSpace.basisFun (Fin 4) ℝ 2) := by
  rfl

/-- Explicit formula for the incoming null vector field `Lbar = ∂_u` of
`twistedDoubleNullFrame`. -/
@[simp] theorem twistedDoubleNullFrame_Lbar (p : EuclideanSpace ℝ (Fin 4)) :
    twistedDoubleNullFrame.Lbar p =
      (NormedSpace.fromTangentSpace p).symm (EuclideanSpace.basisFun (Fin 4) ℝ 0) := by
  rfl

/-- Explicit formula for the first angular frame field `e₀ = ∂_x` of `twistedDoubleNullFrame`. -/
@[simp] theorem twistedDoubleNullFrame_e_zero (p : EuclideanSpace ℝ (Fin 4)) :
    twistedDoubleNullFrame.e 0 p =
      (NormedSpace.fromTangentSpace p).symm (EuclideanSpace.basisFun (Fin 4) ℝ 2) := by
  rfl

/-- Explicit formula for the second angular frame field `e₁ = ∂_y` of `twistedDoubleNullFrame`. -/
@[simp] theorem twistedDoubleNullFrame_e_one (p : EuclideanSpace ℝ (Fin 4)) :
    twistedDoubleNullFrame.e 1 p =
      (NormedSpace.fromTangentSpace p).symm (EuclideanSpace.basisFun (Fin 4) ℝ 3) := by
  rfl

/-- `twistedDoubleNullFrame` satisfies `IsOpticalUnitLapse`, with `L = -2 ∇u` and `Lbar = -2 ∇v`
for `u(p) = p₀` and `v(p) = p₁`. -/
theorem isOpticalUnitLapse_twistedDoubleNullFrame :
    twistedDoubleNullFrame.IsOpticalUnitLapse := by
  have hu : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ) ∞ (fun p : E4 ↦ p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contMDiff
  have hv : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ) ∞ (fun p : E4 ↦ p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.contMDiff
  refine twistedDoubleNullFrame.isOpticalUnitLapse_of_lorentzGrad (c₁ := -2) (c₂ := -2) hu hv
    (fun p _ ↦ ?_) (fun p _ ↦ ?_)
  · have hproj0 : fderiv ℝ (fun y : E4 ↦ y 0) p = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.fderiv
    have hgrad : lorentzGrad twistedNullMetric (fun y : E4 ↦ y 0) p =
        (-(1 / 2 : ℝ)) • twistedDoubleNullFrame.L p := by
      refine ((eq_lorentzGrad_iff twistedNullMetric (fun y : E4 ↦ y 0) p _).2 fun w ↦ ?_).symm
      rw [map_smul, smul_apply, smul_eq_mul, twistedNullMetric_tangent_apply, mvfderiv_eq_fderiv,
        hproj0]
      simp only [twistedDoubleNullFrame, twistedL, ContinuousLinearEquiv.apply_symm_apply,
        twistedLVec, twistedNullBilinCLM_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, b4_apply,
        EuclideanSpace.proj, PiLp.proj_apply, Fin.isValue]
      norm_num; ring
    rw [hgrad, smul_smul]; norm_num
  · have hproj1 : fderiv ℝ (fun y : E4 ↦ y 1) p = EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt.fderiv
    have hgrad : lorentzGrad twistedNullMetric (fun y : E4 ↦ y 1) p =
        (-(1 / 2 : ℝ)) • twistedDoubleNullFrame.Lbar p := by
      refine ((eq_lorentzGrad_iff twistedNullMetric (fun y : E4 ↦ y 1) p _).2 fun w ↦ ?_).symm
      rw [map_smul, smul_apply, smul_eq_mul, twistedNullMetric_tangent_apply, mvfderiv_eq_fderiv,
        hproj1]
      simp only [twistedDoubleNullFrame, twistedLbar, ContinuousLinearEquiv.apply_symm_apply,
        twistedNullBilinCLM_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        b4_apply, EuclideanSpace.proj, PiLp.proj_apply, Fin.isValue]
      norm_num; ring
    rw [hgrad, smul_smul]; norm_num

/-- In the curved unit-lapse optical frame `twistedDoubleNullFrame`, the torsion 1-form is
identically nonzero: `η₀(p) = -1/2`. -/
theorem twistedDoubleNullFrame_eta_zero (p : EuclideanSpace ℝ (Fin 4)) :
    twistedDoubleNullFrame.eta 0 p = -(1 / 2 : ℝ) := by
  have hL : MDiffAt (T% twistedDoubleNullFrame.L) p :=
    twistedDoubleNullFrame.mdiffAt_L (mem_univ p)
  have hLb : MDiffAt (T% twistedDoubleNullFrame.Lbar) p :=
    twistedDoubleNullFrame.mdiffAt_Lbar (mem_univ p)
  have he0 : MDiffAt (T% (twistedDoubleNullFrame.e 0)) p :=
    twistedDoubleNullFrame.mdiffAt_e (mem_univ p) 0
  have hkos := twistedNullMetric.two_apply_leviCivitaConnection_eq_koszul hLb hL he0
  rw [twistedNullMetric.koszul_apply] at hkos
  have h1 : (fun y : E4 ↦ twistedNullMetric y (twistedDoubleNullFrame.L y)
      (twistedDoubleNullFrame.e 0 y)) = fun _ ↦ 0 :=
    funext fun y ↦ twistedDoubleNullFrame.g_L_e y (mem_univ y) 0
  have h2 : (fun y : E4 ↦ twistedNullMetric y (twistedDoubleNullFrame.e 0 y)
      (twistedDoubleNullFrame.Lbar y)) = fun _ ↦ 0 :=
    funext fun y ↦ twistedDoubleNullFrame.g_e_Lbar (mem_univ y) 0
  have h3 : (fun y : E4 ↦ twistedNullMetric y (twistedDoubleNullFrame.Lbar y)
      (twistedDoubleNullFrame.L y)) = fun _ ↦ -2 :=
    funext fun y ↦ twistedDoubleNullFrame.g_Lbar_L (mem_univ y)
  have hfdL : HasFDerivAt twistedLVec
      (((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight (-b4 2)) p := by
    have hsub := (hasFDerivAt_const (b4 1) p).sub
      ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt (x := p)).const_mul 2).smul_const
        (b4 2))
    have hsub' : HasFDerivAt twistedLVec _ p := hsub
    convert hsub' using 1
    ext w
    simp [smul_neg]
  have hL_eq : (twistedL : E4 → E4) = twistedLVec := rfl
  have hbr1 : mlieBracket 𝓘(ℝ, E4) twistedDoubleNullFrame.Lbar twistedDoubleNullFrame.L p =
      (NormedSpace.fromTangentSpace p).symm ((-2 : ℝ) • b4 2) := by
    change mlieBracket 𝓘(ℝ, E4) (fun _ : E4 ↦ b4 0) twistedL p = (-2 : ℝ) • b4 2
    rw [mlieBracket_const_left_model_space, hL_eq, hfdL.fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, EuclideanSpace.proj,
      PiLp.proj_apply, b4_apply, Fin.isValue]
    norm_num; rfl
  have hbr2 : mlieBracket 𝓘(ℝ, E4) twistedDoubleNullFrame.Lbar (twistedDoubleNullFrame.e 0) p =
      0 := by
    change mlieBracket 𝓘(ℝ, E4) (fun _ : E4 ↦ b4 0) (fun _ : E4 ↦ b4 2) p = 0
    exact mlieBracket_const_model_space (b4 0) (b4 2) p
  have hbr3 : mlieBracket 𝓘(ℝ, E4) twistedDoubleNullFrame.L (twistedDoubleNullFrame.e 0) p =
      0 := by
    change mlieBracket 𝓘(ℝ, E4) twistedL (fun _ : E4 ↦ b4 2) p = 0
    rw [mlieBracket_const_right_model_space, hL_eq, hfdL.fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, EuclideanSpace.proj,
      PiLp.proj_apply, b4_apply, Fin.isValue]
    norm_num; rfl
  have hmvf0 : mvfderiv 𝓘(ℝ, E4) (fun _ : E4 ↦ (0 : ℝ)) p = 0 := mvfderiv_const (0 : ℝ)
  have hmvf3 : mvfderiv 𝓘(ℝ, E4) (fun _ : E4 ↦ (-2 : ℝ)) p = 0 := mvfderiv_const (-2 : ℝ)
  rw [h1, h2, h3, hmvf0, hmvf3, hbr1, hbr2, hbr3] at hkos
  have hg : twistedNullMetric p ((NormedSpace.fromTangentSpace p).symm ((-2 : ℝ) • b4 2))
      (twistedDoubleNullFrame.e 0 p) = -2 := by
    rw [twistedNullMetric_tangent_apply]
    simp only [twistedDoubleNullFrame, twistedE, ContinuousLinearEquiv.apply_symm_apply,
      twistedEVec, twistedNullBilinCLM_apply, PiLp.smul_apply, smul_eq_mul, b4_apply,
      Fin.isValue]
    norm_num
  simp only [zero_apply, map_zero, hg] at hkos
  rw [DoubleNullFrame.eta_def]
  linarith

/-- Nonvanishing deformation tensor witness under `IsOpticalUnitLapse`: in
`twistedDoubleNullFrame`, `⁽ᴸ⁾π(Lbar, e₀) = 4 η₀ = -2 ≠ 0`. -/
theorem twistedDoubleNullFrame_lieDerivMetric_L_Lbar_e_zero (p : EuclideanSpace ℝ (Fin 4)) :
    twistedNullMetric.lieDerivMetric twistedNullMetric.leviCivitaConnection
        twistedDoubleNullFrame.L p (twistedDoubleNullFrame.Lbar p)
        (twistedDoubleNullFrame.e 0 p) = -2 := by
  rw [isOpticalUnitLapse_twistedDoubleNullFrame.lieDerivMetric_L_Lbar_e (mem_univ p) 0,
    twistedDoubleNullFrame_eta_zero p]
  norm_num

end CurvedTwistedWitness

end Lorentzian
