/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.SphereMoments
public import PaperLib.Probability.Diffusion.MartingaleProblem
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Probability.Process.Progressive

/-!
# Spectral Heat Semigroup on Round Spheres, Exponential Mixing, and Martingale-Problem Bridge

On the unit round `d`-sphere `S^d = Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1` equipped
with `σ = TauCeti.Probability.uniformSphereMeasure`, we construct the spectral heat semigroup
$P_t = \exp(t \varepsilon_0 \Delta_{\mathbb{S}^d})$ on `L²(S^d, σ)` by conjugating a bounded
`ℓ²` diagonal multiplier operator with `MvPolynomial.sphericalHarmonicHilbertBasis.repr`.

We establish:
1. **Eigenvalues and multipliers** (`sphericalLaplacianEigenvalue`, `sphericalHeatMultiplier`).
2. **Spectral heat semigroup** (`sphereHeatSemigroup`): coordinate action, `t = 0` identity,
   semigroup composition, `L²` self-adjointness, harmonic eigenfunction action, constant
   invariance, integral conservation, and time differentiation on spherical harmonics.
3. **Exponential mixing, ergodicity, and unique invariant law**: sharp `exp(-ε₀ d t)` contraction
   on mean-zero `L²` functions and densities, `L²` ergodicity for `d ≥ 1`, `ε₀ > 0`, and
   uniqueness of `uniformSphereMeasure` as the invariant probability measure of `Δ_{S^d}`.
4. **Martingale-problem bridge**: `𝔼[Y(X_t)] = exp(-ε₀ λ_{d,ℓ} t) 𝔼[Y(X_0)]` for solutions of
   `ProbabilityTheory.IsMartingaleProblemSolution`, exponential convergence, weak convergence on
   `C(S^d, ℝ)`, stationarity of `uniformSphereMeasure`, and `L²`-density duality.
5. **Witnesses on `S²` (`d = 2`)**: exact `exp(-2 ε₀ t)` contraction witness on `sphereEval (X 0)`
   and separating negative witnesses for constants, Dirac masses, and constant Dirac processes.

## Main declarations

* `Manifold.sphericalLaplacianEigenvalue`, `Manifold.sphericalHeatMultiplier`,
  `Manifold.sphericalHeatLpMultiplier`, `Manifold.sphereHeatSemigroup`.
* `Manifold.repr_sphereHeatSemigroup_apply`, `Manifold.sphereHeatSemigroup_zero`,
  `Manifold.sphereHeatSemigroup_add`, `Manifold.inner_sphereHeatSemigroup_left`,
  `Manifold.sphereHeatSemigroup_apply_of_mem_sphericalHarmonicSubmodule`,
  `Manifold.sphereHeatSemigroup_const`, `Manifold.sphereHeatSemigroup_one`,
  `Manifold.integral_sphereHeatSemigroup`,
  `Manifold.hasDerivWithinAt_sphereHeatSemigroup_harmonic`,
  `Manifold.hasDerivAt_sphereHeatSemigroup_harmonic`.
* `Manifold.norm_sphereHeatSemigroup_le`,
  `Manifold.norm_sphereHeatSemigroup_le_of_integral_eq_zero`,
  `Manifold.norm_sphereHeatSemigroup_sub_const_integral_le`,
  `Manifold.tendsto_sphereHeatSemigroup_atTop`,
  `Manifold.norm_sphereHeatSemigroup_sub_one_le`,
  `Manifold.integral_laplaceBeltrami_uniformSphereMeasure_eq_zero`,
  `Manifold.eq_uniformSphereMeasure_of_integral_laplaceBeltrami_eq_zero`,
  `Manifold.eq_uniformSphereMeasure_of_stationary_harmonics`.
* `ProbabilityTheory.IsMartingaleProblemSolution.integral_harmonic_eq_sphericalHeatMultiplier_mul`,
  `ProbabilityTheory.IsMartingaleProblemSolution.abs_integral_harmonic_sub_uniform_le`,
  `ProbabilityTheory.IsMartingaleProblemSolution.tendsto_integral_harmonic_atTop`,
  `ProbabilityTheory.IsMartingaleProblemSolution.tendsto_integral_continuous_atTop`,
  `ProbabilityTheory.IsMartingaleProblemSolution.map_eq_uniformSphereMeasure`,
  `ProbabilityTheory.IsMartingaleProblemSolution.integral_continuous_eq_inner_sphereHeatSemigroup`.
* `Manifold.sphereHeatSemigroup_two_coord_witness`,
  `Manifold.sphereHeatSemigroup_two_const_sharp_witness`,
  `Manifold.not_integral_laplaceBeltrami_dirac_sphere_two_witness`,
  `Manifold.not_isMartingaleProblemSolution_const_dirac_sphere_two_witness`.
-/

@[expose] public section

noncomputable section

open Filter Manifold MeasureTheory Metric MvPolynomial Set TauCeti
open TauCeti.Manifold TauCeti.Probability
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology lp

namespace Manifold

/-! ### Section 1: Spherical Laplacian eigenvalues and heat multipliers -/

section EigenvaluesAndMultipliers

/-- Eigenvalue magnitude `ℓ (ℓ + d - 1)` of `-Δ_{S^d}` on degree-`ℓ` spherical harmonics. -/
def sphericalLaplacianEigenvalue (d ℓ : ℕ) : ℝ :=
  (ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1)

/-- Definitional unfolding of `Manifold.sphericalLaplacianEigenvalue`. -/
theorem sphericalLaplacianEigenvalue_def (d ℓ : ℕ) :
    sphericalLaplacianEigenvalue d ℓ = (ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1) := rfl

/-- Degree-`0` spherical Laplacian eigenvalue vanishes. -/
@[simp, grind =]
theorem sphericalLaplacianEigenvalue_zero (d : ℕ) : sphericalLaplacianEigenvalue d 0 = 0 := by
  simp [sphericalLaplacianEigenvalue_def]

/-- Degree-`1` spherical Laplacian eigenvalue on `S^d` equals `d`. -/
@[simp, grind =]
theorem sphericalLaplacianEigenvalue_one (d : ℕ) :
    sphericalLaplacianEigenvalue d 1 = (d : ℝ) := by
  simp [sphericalLaplacianEigenvalue_def]

/-- Nonnegativity of `Manifold.sphericalLaplacianEigenvalue` for all `d, ℓ : ℕ`. -/
theorem sphericalLaplacianEigenvalue_nonneg (d ℓ : ℕ) :
    0 ≤ sphericalLaplacianEigenvalue d ℓ := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp
  · have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    rw [sphericalLaplacianEigenvalue_def]; nlinarith

/-- Spectral gap lower bound: for every `ℓ ≥ 1`, `d ≤ sphericalLaplacianEigenvalue d ℓ`. -/
theorem sphericalLaplacianEigenvalue_ge (d : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (d : ℝ) ≤ sphericalLaplacianEigenvalue d ℓ := by
  have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  rw [sphericalLaplacianEigenvalue_def]; nlinarith

/-- Monotonicity of `Manifold.sphericalLaplacianEigenvalue` in the harmonic degree `ℓ`. -/
theorem sphericalLaplacianEigenvalue_mono (d : ℕ) {k ℓ : ℕ} (hkl : k ≤ ℓ) :
    sphericalLaplacianEigenvalue d k ≤ sphericalLaplacianEigenvalue d ℓ := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · rw [Nat.eq_zero_of_le_zero hkl]
  · have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    have hklR : (k : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr hkl
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    rw [sphericalLaplacianEigenvalue_def, sphericalLaplacianEigenvalue_def]; nlinarith

/-- Strict positivity of `sphericalLaplacianEigenvalue d ℓ` when `1 ≤ d` and `1 ≤ ℓ`. -/
theorem sphericalLaplacianEigenvalue_pos (d ℓ : ℕ) (hd : 1 ≤ d) (hℓ : 1 ≤ ℓ) :
    0 < sphericalLaplacianEigenvalue d ℓ :=
  lt_of_lt_of_le (by exact_mod_cast hd) (sphericalLaplacianEigenvalue_ge d hℓ)

/-- For `1 ≤ d`, `sphericalLaplacianEigenvalue d ℓ = 0` holds if and only if `ℓ = 0`. -/
@[simp, grind =]
theorem sphericalLaplacianEigenvalue_eq_zero_iff {d ℓ : ℕ} (hd : 1 ≤ d) :
    sphericalLaplacianEigenvalue d ℓ = 0 ↔ ℓ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hne
  exact (sphericalLaplacianEigenvalue_pos d ℓ hd (Nat.pos_of_ne_zero hne)).ne' h

/-- Heat semigroup spectral multiplier `exp(-ε₀ * λ_{d,ℓ} * t)` on degree-`ℓ` harmonics. -/
def sphericalHeatMultiplier (d : ℕ) (ε₀ t : ℝ) (ℓ : ℕ) : ℝ :=
  Real.exp (-ε₀ * sphericalLaplacianEigenvalue d ℓ * t)

/-- Definitional unfolding of `Manifold.sphericalHeatMultiplier`. -/
theorem sphericalHeatMultiplier_def (d : ℕ) (ε₀ t : ℝ) (ℓ : ℕ) :
    sphericalHeatMultiplier d ε₀ t ℓ =
      Real.exp (-ε₀ * sphericalLaplacianEigenvalue d ℓ * t) := rfl

/-- On degree-`0` harmonics, the heat multiplier equals `1`. -/
@[simp, grind =]
theorem sphericalHeatMultiplier_zero_deg (d : ℕ) (ε₀ t : ℝ) :
    sphericalHeatMultiplier d ε₀ t 0 = 1 := by simp [sphericalHeatMultiplier_def]

/-- At time `t = 0`, the heat multiplier equals `1`. -/
@[simp, grind =]
theorem sphericalHeatMultiplier_zero_time (d : ℕ) (ε₀ : ℝ) (ℓ : ℕ) :
    sphericalHeatMultiplier d ε₀ 0 ℓ = 1 := by simp [sphericalHeatMultiplier_def]

/-- Strict positivity of `Manifold.sphericalHeatMultiplier`. -/
theorem sphericalHeatMultiplier_pos (d : ℕ) (ε₀ t : ℝ) (ℓ : ℕ) :
    0 < sphericalHeatMultiplier d ε₀ t ℓ := Real.exp_pos _

/-- Nonnegativity of `Manifold.sphericalHeatMultiplier`. -/
theorem sphericalHeatMultiplier_nonneg (d : ℕ) (ε₀ t : ℝ) (ℓ : ℕ) :
    0 ≤ sphericalHeatMultiplier d ε₀ t ℓ := (sphericalHeatMultiplier_pos d ε₀ t ℓ).le

/-- Spectral-gap decay bound `sphericalHeatMultiplier d ε₀ t ℓ ≤ exp(-ε₀ d t)` for `ℓ ≥ 1`. -/
theorem sphericalHeatMultiplier_le_exp {d ℓ : ℕ} {ε₀ t : ℝ} (hε : 0 ≤ ε₀) (ht : 0 ≤ t)
    (hℓ : 1 ≤ ℓ) : sphericalHeatMultiplier d ε₀ t ℓ ≤ Real.exp (-ε₀ * (d : ℝ) * t) := by
  rw [sphericalHeatMultiplier_def, Real.exp_le_exp]
  nlinarith [mul_nonneg hε ht, sphericalLaplacianEigenvalue_ge d hℓ]

/-- Uniform upper bound `sphericalHeatMultiplier d ε₀ t ℓ ≤ 1` for `0 ≤ ε₀` and `0 ≤ t`. -/
theorem sphericalHeatMultiplier_le_one {d ℓ : ℕ} {ε₀ t : ℝ} (hε : 0 ≤ ε₀) (ht : 0 ≤ t) :
    sphericalHeatMultiplier d ε₀ t ℓ ≤ 1 := by
  rw [sphericalHeatMultiplier_def, Real.exp_le_one_iff]
  nlinarith [mul_nonneg hε ht, sphericalLaplacianEigenvalue_nonneg d ℓ]

/-- Additive time composition law for `Manifold.sphericalHeatMultiplier`. -/
@[simp, grind =]
theorem sphericalHeatMultiplier_add (d : ℕ) (ε₀ s t : ℝ) (ℓ : ℕ) :
    sphericalHeatMultiplier d ε₀ (s + t) ℓ =
      sphericalHeatMultiplier d ε₀ s ℓ * sphericalHeatMultiplier d ε₀ t ℓ := by
  rw [sphericalHeatMultiplier_def, sphericalHeatMultiplier_def, sphericalHeatMultiplier_def,
    ← Real.exp_add]
  congr 1; ring

end EigenvaluesAndMultipliers

/-! ### Section 2: Spectral heat semigroup on `L²(S^d, uniformSphereMeasure)` -/

section HeatSemigroup

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private def diagHilbertCLM {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) (μ : ℓ^∞(ι, ℝ)) : H →L[ℝ] H :=
  b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((lp.diagonalCLM (p := 2) μ).comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap)

private lemma repr_diagHilbertCLM_apply {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H) (μ : ℓ^∞(ι, ℝ)) (f : H) (idx : ι) :
    b.repr (diagHilbertCLM b μ f) idx = μ idx * b.repr f idx := by
  change b.repr (b.repr.symm (lp.diagonalCLM (p := 2) μ (b.repr f))) idx = μ idx * b.repr f idx
  rw [b.repr.apply_symm_apply, lp.diagonalCLM_apply]

private lemma diagHilbertCLM_one {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) : diagHilbertCLM b 1 = ContinuousLinearMap.id ℝ H := by
  refine ContinuousLinearMap.ext fun f ↦ b.repr.injective (lp.ext <| funext fun idx ↦ ?_)
  rw [repr_diagHilbertCLM_apply, lp.infty_coeFn_one, Pi.one_apply, one_mul,
    ContinuousLinearMap.id_apply]

private lemma diagHilbertCLM_comp {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) (μ ν : ℓ^∞(ι, ℝ)) :
    (diagHilbertCLM b μ).comp (diagHilbertCLM b ν) = diagHilbertCLM b (μ * ν) := by
  refine ContinuousLinearMap.ext fun f ↦ b.repr.injective (lp.ext <| funext fun idx ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, repr_diagHilbertCLM_apply, lp.infty_coeFn_mul,
    Pi.mul_apply, mul_assoc]

private lemma inner_diagHilbertCLM_left {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H) (μ : ℓ^∞(ι, ℝ)) (f g : H) :
    ⟪diagHilbertCLM b μ f, g⟫_ℝ = ⟪f, diagHilbertCLM b μ g⟫_ℝ := by
  rw [← b.repr.inner_map_map (diagHilbertCLM b μ f) g,
    ← b.repr.inner_map_map f (diagHilbertCLM b μ g), lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun idx ↦ ?_
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, repr_diagHilbertCLM_apply]; ring

private lemma diagHilbertCLM_eq_smul_of_ortho {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H) (μ : ℓ^∞(ι, ℝ)) (c : ℝ) (f : H)
    (h : ∀ idx, μ idx = c ∨ ⟪b idx, f⟫_ℝ = 0) : diagHilbertCLM b μ f = c • f := by
  refine b.repr.injective (lp.ext <| funext fun idx ↦ ?_)
  rw [repr_diagHilbertCLM_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rcases h idx with hμ | horth
  · rw [hμ]
  · rw [b.repr_apply_apply, horth, mul_zero, mul_zero]

private lemma opNorm_diagHilbertCLM_le {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H) (μ : ℓ^∞(ι, ℝ)) :
    ‖diagHilbertCLM b μ‖ ≤ ‖μ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg μ) fun f ↦ ?_
  change ‖b.repr.symm (lp.diagonalCLM (p := 2) μ (b.repr f))‖ ≤ ‖μ‖ * ‖f‖
  rw [b.repr.symm.norm_map]
  calc ‖lp.diagonalCLM (p := 2) μ (b.repr f)‖
      ≤ ‖lp.diagonalCLM (p := 2) μ‖ * ‖b.repr f‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖μ‖ * ‖f‖ := by rw [lp.norm_diagonalCLM, b.repr.norm_map]

private lemma norm_diagHilbertCLM_le_of_deg_zero {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H) (μ : ℓ^∞(ι, ℝ)) (deg : ι → ℕ)
    {r : ℝ} (hr : 0 ≤ r) (f : H) (h0 : ∀ idx, deg idx = 0 → ⟪b idx, f⟫_ℝ = 0)
    (hpos : ∀ idx, 1 ≤ deg idx → |μ idx| ≤ r) : ‖diagHilbertCLM b μ f‖ ≤ r * ‖f‖ := by
  rw [← b.repr.norm_map (diagHilbertCLM b μ f), ← b.repr.norm_map f,
    ← abs_of_nonneg hr, ← Real.norm_eq_abs, ← norm_smul r (b.repr f)]
  refine lp.norm_mono (by norm_num) fun idx ↦ ?_
  rw [repr_diagHilbertCLM_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hr]
  rcases Nat.eq_zero_or_pos (deg idx) with hd0 | hdpos
  · rw [b.repr_apply_apply, h0 idx hd0]; simp
  · exact mul_le_mul_of_nonneg_right (hpos idx hdpos) (abs_nonneg _)

/-- Bounded `ℓ^∞` multiplier sequence `idx ↦ sphericalHeatMultiplier d ε₀ t idx.1`. -/
def sphericalHeatLpMultiplier (d : ℕ) (ε₀ t : ℝ) (hε : 0 ≤ ε₀) (ht : 0 ≤ t) :
    ℓ^∞(Σ ℓ : ℕ, Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) ℓ)), ℝ) :=
  ⟨fun idx ↦ sphericalHeatMultiplier d ε₀ t idx.1,
    memℓp_infty ⟨1, by
      rintro _ ⟨idx, rfl⟩
      dsimp only
      rw [Real.norm_eq_abs, abs_of_pos (sphericalHeatMultiplier_pos d ε₀ t idx.1)]
      exact sphericalHeatMultiplier_le_one hε ht⟩⟩

/-- Definitional coordinate evaluation of `Manifold.sphericalHeatLpMultiplier`. -/
@[simp, grind =]
theorem sphericalHeatLpMultiplier_apply (d : ℕ) (ε₀ t : ℝ) (hε : 0 ≤ ε₀) (ht : 0 ≤ t)
    (idx : Σ ℓ : ℕ, Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) ℓ))) :
    sphericalHeatLpMultiplier d ε₀ t hε ht idx = sphericalHeatMultiplier d ε₀ t idx.1 := rfl

/-- Spectral heat semigroup `P_t = exp(t ε₀ Δ_{S^d})` on `L²(S^d, uniformSphereMeasure)` defined by
conjugating the bounded `ℓ²` diagonal multiplier operator `lp.diagonalCLM` with
`MvPolynomial.sphericalHarmonicHilbertBasis.repr`. -/
def sphereHeatSemigroup (d : ℕ) (ε₀ t : ℝ) (hε : 0 ≤ ε₀) (ht : 0 ≤ t) :
    Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) →L[ℝ]
      Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
  let b := MvPolynomial.sphericalHarmonicHilbertBasis (σ := Fin (d + 1))
  b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((lp.diagonalCLM (p := 2) (sphericalHeatLpMultiplier d ε₀ t hε ht)).comp
      b.repr.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Definitional unfolding of `Manifold.sphereHeatSemigroup`. -/
theorem sphereHeatSemigroup_def (d : ℕ) (ε₀ t : ℝ) (hε : 0 ≤ ε₀) (ht : 0 ≤ t) :
    sphereHeatSemigroup d ε₀ t hε ht =
      let b := MvPolynomial.sphericalHarmonicHilbertBasis (σ := Fin (d + 1))
      b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((lp.diagonalCLM (p := 2) (sphericalHeatLpMultiplier d ε₀ t hε ht)).comp
          b.repr.toContinuousLinearEquiv.toContinuousLinearMap) := rfl

private lemma sphereHeatSemigroup_eq_diagHilbertCLM {d : ℕ} {ε₀ t : ℝ} (hε : 0 ≤ ε₀)
    (ht : 0 ≤ t) :
    sphereHeatSemigroup d ε₀ t hε ht =
      diagHilbertCLM (MvPolynomial.sphericalHarmonicHilbertBasis (σ := Fin (d + 1)))
        (sphericalHeatLpMultiplier d ε₀ t hε ht) := rfl

/-- Spectral coordinate action of `Manifold.sphereHeatSemigroup` in
`MvPolynomial.sphericalHarmonicHilbertBasis`. -/
@[simp, grind =]
theorem repr_sphereHeatSemigroup_apply {d : ℕ} {ε₀ t : ℝ} (hε : 0 ≤ ε₀) (ht : 0 ≤ t)
    (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
    (idx : Σ ℓ : ℕ, Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) ℓ))) :
    MvPolynomial.sphericalHarmonicHilbertBasis.repr (sphereHeatSemigroup d ε₀ t hε ht f) idx =
      sphericalHeatMultiplier d ε₀ t idx.1 *
        MvPolynomial.sphericalHarmonicHilbertBasis.repr f idx :=
  repr_diagHilbertCLM_apply _ _ f idx

private lemma sphereHeatSemigroup_congr_time {d : ℕ} {ε₀ t₁ t₂ : ℝ} (hε : 0 ≤ ε₀)
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (heq : t₁ = t₂) :
    sphereHeatSemigroup d ε₀ t₁ hε ht₁ = sphereHeatSemigroup d ε₀ t₂ hε ht₂ := by
  subst heq; rfl

/-- At `t = 0`, `Manifold.sphereHeatSemigroup` equals the identity operator. -/
@[simp]
theorem sphereHeatSemigroup_zero (d : ℕ) (ε₀ : ℝ) (hε : 0 ≤ ε₀) (h0 : 0 ≤ (0 : ℝ) := le_rfl) :
    sphereHeatSemigroup d ε₀ 0 hε h0 =
      ContinuousLinearMap.id ℝ
        (Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) := by
  have h1 : sphericalHeatLpMultiplier d ε₀ 0 hε h0 = 1 := lp.ext (funext fun idx ↦ by simp)
  rw [sphereHeatSemigroup_eq_diagHilbertCLM, h1, diagHilbertCLM_one]

/-- Semigroup composition law `P_s ∘ P_t = P_{s + t}` for `Manifold.sphereHeatSemigroup`. -/
theorem sphereHeatSemigroup_add {d : ℕ} {ε₀ s t : ℝ} (hε : 0 ≤ ε₀) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : 0 ≤ s + t := add_nonneg hs ht) :
    (sphereHeatSemigroup d ε₀ s hε hs).comp (sphereHeatSemigroup d ε₀ t hε ht) =
      sphereHeatSemigroup d ε₀ (s + t) hε hst := by
  have hmul : sphericalHeatLpMultiplier d ε₀ s hε hs * sphericalHeatLpMultiplier d ε₀ t hε ht =
      sphericalHeatLpMultiplier d ε₀ (s + t) hε hst := by
    ext idx; simp [lp.infty_coeFn_mul]
  rw [sphereHeatSemigroup_eq_diagHilbertCLM, sphereHeatSemigroup_eq_diagHilbertCLM,
    sphereHeatSemigroup_eq_diagHilbertCLM, diagHilbertCLM_comp, hmul]

/-- Pointwise semigroup composition law `P_s (P_t f) = P_{s + t} f`. -/
theorem sphereHeatSemigroup_add_apply {d : ℕ} {ε₀ s t : ℝ} (hε : 0 ≤ ε₀) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hst : 0 ≤ s + t := add_nonneg hs ht)
    (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) :
    sphereHeatSemigroup d ε₀ s hε hs (sphereHeatSemigroup d ε₀ t hε ht f) =
      sphereHeatSemigroup d ε₀ (s + t) hε hst f :=
  DFunLike.congr_fun (sphereHeatSemigroup_add hε hs ht hst) f

/-- `L²` symmetry of `Manifold.sphereHeatSemigroup`: `⟪P_t f, g⟫ = ⟪f, P_t g⟫`. -/
theorem inner_sphereHeatSemigroup_left {d : ℕ} {ε₀ t : ℝ} (hε : 0 ≤ ε₀) (ht : 0 ≤ t)
    (f g : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) :
    ⟪sphereHeatSemigroup d ε₀ t hε ht f, g⟫_ℝ = ⟪f, sphereHeatSemigroup d ε₀ t hε ht g⟫_ℝ :=
  inner_diagHilbertCLM_left _ _ f g

/-- `L²` right symmetry of `Manifold.sphereHeatSemigroup`: `⟪f, P_t g⟫ = ⟪P_t f, g⟫`. -/
theorem inner_sphereHeatSemigroup_right {d : ℕ} {ε₀ t : ℝ} (hε : 0 ≤ ε₀) (ht : 0 ≤ t)
    (f g : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) :
    ⟪f, sphereHeatSemigroup d ε₀ t hε ht g⟫_ℝ = ⟪sphereHeatSemigroup d ε₀ t hε ht f, g⟫_ℝ :=
  (inner_sphereHeatSemigroup_left hε ht f g).symm

/-- Linear symmetry of `Manifold.sphereHeatSemigroup` on `L²`. -/
theorem isSymmetric_sphereHeatSemigroup {d : ℕ} {ε₀ t : ℝ} (hε : 0 ≤ ε₀) (ht : 0 ≤ t) :
    (sphereHeatSemigroup d ε₀ t hε ht).toLinearMap.IsSymmetric :=
  fun f g ↦ inner_sphereHeatSemigroup_left hε ht f g

/-- Self-adjointness of `Manifold.sphereHeatSemigroup` in `L²(uniformSphereMeasure)`. -/
theorem isSelfAdjoint_sphereHeatSemigroup {d : ℕ} {ε₀ t : ℝ} (hε : 0 ≤ ε₀) (ht : 0 ≤ t) :
    IsSelfAdjoint (sphereHeatSemigroup d ε₀ t hε ht) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (isSymmetric_sphereHeatSemigroup hε ht)

/-- Action of `sphereHeatSemigroup` on `MvPolynomial.sphericalHarmonicLpSubmodule`. -/
theorem sphereHeatSemigroup_apply_of_mem_sphericalHarmonicLpSubmodule {d ℓ : ℕ} {ε₀ t : ℝ}
    (hε : 0 ≤ ε₀) (ht : 0 ≤ t)
    {f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))}
    (hf : f ∈ MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) ℓ) :
    sphereHeatSemigroup d ε₀ t hε ht f = sphericalHeatMultiplier d ε₀ t ℓ • f := by
  refine diagHilbertCLM_eq_smul_of_ortho _ _ (sphericalHeatMultiplier d ε₀ t ℓ) f fun idx ↦ ?_
  by_cases hdeg : idx.1 = ℓ
  · exact Or.inl (by simp [hdeg])
  · exact Or.inr (MvPolynomial.orthogonalFamily_sphericalHarmonicLpSubmodule hdeg
      ⟨MvPolynomial.sphericalHarmonicHilbertBasis idx,
        MvPolynomial.sphericalHarmonicHilbertBasis_mem idx⟩ ⟨f, hf⟩)

/-- Eigenfunction action of `sphereHeatSemigroup` on embedded spherical harmonics:
`P_t (toLp Y) = exp(-ε₀ * λ_{d,ℓ} * t) • toLp Y`. -/
theorem sphereHeatSemigroup_apply_of_mem_sphericalHarmonicSubmodule {d ℓ : ℕ} {ε₀ t : ℝ}
    (hε : 0 ≤ ε₀) (ht : 0 ≤ t)
    {Y : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ) :
    sphereHeatSemigroup d ε₀ t hε ht
        (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ Y) =
      sphericalHeatMultiplier d ε₀ t ℓ •
        ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ Y :=
  sphereHeatSemigroup_apply_of_mem_sphericalHarmonicLpSubmodule hε ht
    (MvPolynomial.mem_sphericalHarmonicLpSubmodule_iff.mpr ⟨Y, hY, rfl⟩)

private lemma toLp_one_mem_sphericalHarmonicLpSubmodule_zero (d : ℕ) :
    ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ 1 ∈
      MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) 0 := by
  refine MvPolynomial.mem_sphericalHarmonicLpSubmodule_iff.mpr ⟨1, ?_, rfl⟩
  simpa using MvPolynomial.sphereEval_one_mem_sphericalHarmonicSubmodule_zero (σ := Fin (d + 1))

private lemma lpConst_eq_smul_toLp_one (d : ℕ) (c : ℝ) :
    Lp.const 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) c =
      c • ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ
        (1 : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) := by
  ext1
  have h1 := Lp.coeFn_const 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) c
  have h2 := Lp.coeFn_smul c (ContinuousMap.toLp 2
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ
    (1 : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)))
  have h3 := (1 : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)).coeFn_toLp (p := 2)
    (𝕜 := ℝ) (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  rw [hx1, hx2, Pi.smul_apply, hx3]; simp

/-- Fixed-point property on the constant function `1` in `L²(uniformSphereMeasure)`. -/
@[simp]
theorem sphereHeatSemigroup_one (d : ℕ) {ε₀ t : ℝ} (hε : 0 ≤ ε₀) (ht : 0 ≤ t) :
    sphereHeatSemigroup d ε₀ t hε ht
        (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ 1) =
      ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ 1 := by
  rw [sphereHeatSemigroup_apply_of_mem_sphericalHarmonicLpSubmodule hε ht
    (toLp_one_mem_sphericalHarmonicLpSubmodule_zero d), sphericalHeatMultiplier_zero_deg, one_smul]

/-- Invariance of constant functions `Lp.const 2 _ c` under `sphereHeatSemigroup`. -/
@[simp]
theorem sphereHeatSemigroup_const (d : ℕ) {ε₀ t : ℝ} (hε : 0 ≤ ε₀) (ht : 0 ≤ t) (c : ℝ) :
    sphereHeatSemigroup d ε₀ t hε ht
        (Lp.const 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) c) =
      Lp.const 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) c := by
  rw [lpConst_eq_smul_toLp_one, map_smul, sphereHeatSemigroup_one]

private lemma inner_toLp_one_eq_integral {d : ℕ}
    (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) :
    ⟪ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ 1, f⟫_ℝ =
      ∫ x, f x ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(1 : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)).coeFn_toLp (p := 2)
    (𝕜 := ℝ) (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))] with x hx
  rw [hx, ContinuousMap.one_apply, RCLike.inner_apply]; simp

/-- Conservation of integral under `Manifold.sphereHeatSemigroup`: `∫ P_t f dσ = ∫ f dσ`. -/
@[simp]
theorem integral_sphereHeatSemigroup {d : ℕ} {ε₀ t : ℝ} (hε : 0 ≤ ε₀) (ht : 0 ≤ t)
    (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) :
    ∫ x, sphereHeatSemigroup d ε₀ t hε ht f x
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) =
      ∫ x, f x ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) := by
  rw [← inner_toLp_one_eq_integral, inner_sphereHeatSemigroup_right, sphereHeatSemigroup_one,
    inner_toLp_one_eq_integral]

/-- Continuity of `ε₀ * Δ_{S^d} Y` for any spherical harmonic `Y`. -/
theorem continuous_smul_laplaceBeltrami_of_mem_sphericalHarmonicSubmodule {d ℓ : ℕ} (ε₀ : ℝ)
    {Y : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ) :
    Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
      ε₀ * laplaceBeltrami (𝓡 d) (Y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ) p := by
  have heq : (fun p : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
      ε₀ * laplaceBeltrami (𝓡 d) (Y : _ → ℝ) p) =
      fun p ↦ (-ε₀ * sphericalLaplacianEigenvalue d ℓ) * Y p := by
    funext p
    rw [MvPolynomial.laplaceBeltrami_of_mem_sphericalHarmonicSubmodule hY,
      sphericalLaplacianEigenvalue_def]; ring
  rw [heq]; exact continuous_const.mul Y.continuous

/-- Identification of `ε₀ * Δ_{S^d} Y` with `(-ε₀ * λ_{d,ℓ}) • Y` in `C(S^d, ℝ)`. -/
theorem continuousMap_mul_laplaceBeltrami_eq_smul {d ℓ : ℕ} (ε₀ : ℝ)
    {Y : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ) :
    (⟨fun p ↦ ε₀ * laplaceBeltrami (𝓡 d)
        (Y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ) p,
      continuous_smul_laplaceBeltrami_of_mem_sphericalHarmonicSubmodule ε₀ hY⟩ :
      C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) =
      (-ε₀ * sphericalLaplacianEigenvalue d ℓ) • Y := by
  ext p
  rw [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul,
    MvPolynomial.laplaceBeltrami_of_mem_sphericalHarmonicSubmodule hY,
    sphericalLaplacianEigenvalue_def]; ring

private lemma hasDerivAt_sphericalHeatMultiplier_smul {d ℓ : ℕ} (ε₀ t : ℝ)
    (v : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) :
    HasDerivAt (fun s : ℝ ↦ sphericalHeatMultiplier d ε₀ s ℓ • v)
      ((-ε₀ * sphericalLaplacianEigenvalue d ℓ * sphericalHeatMultiplier d ε₀ t ℓ) • v) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -ε₀ * sphericalLaplacianEigenvalue d ℓ * s)
      (-ε₀ * sphericalLaplacianEigenvalue d ℓ) t := by
    simpa using (hasDerivAt_id t).const_mul (-ε₀ * sphericalLaplacianEigenvalue d ℓ)
  exact (h1.exp.congr_deriv (mul_comm _ _)).smul_const v

/-- One-sided Kolmogorov equation on `[0, ∞)` for a spherical harmonic `Y`. -/
theorem hasDerivWithinAt_sphereHeatSemigroup_harmonic {d ℓ : ℕ} {ε₀ t : ℝ} (hε : 0 ≤ ε₀)
    (ht : 0 ≤ t) {Y : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ) :
    HasDerivWithinAt
      (fun s : ℝ ↦ sphereHeatSemigroup d ε₀ (max s 0) hε (le_max_right s 0)
        (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ Y))
      (sphereHeatSemigroup d ε₀ t hε ht
        (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ
          ⟨fun p ↦ ε₀ * laplaceBeltrami (𝓡 d)
            (Y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ) p,
            continuous_smul_laplaceBeltrami_of_mem_sphericalHarmonicSubmodule ε₀ hY⟩))
      (Set.Ici 0) t := by
  let yLp := ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ Y
  have hval : sphereHeatSemigroup d ε₀ t hε ht
      (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ
        ⟨fun p ↦ ε₀ * laplaceBeltrami (𝓡 d)
          (Y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ) p,
          continuous_smul_laplaceBeltrami_of_mem_sphericalHarmonicSubmodule ε₀ hY⟩) =
      (-ε₀ * sphericalLaplacianEigenvalue d ℓ * sphericalHeatMultiplier d ε₀ t ℓ) • yLp := by
    rw [continuousMap_mul_laplaceBeltrami_eq_smul ε₀ hY, map_smul, map_smul,
      sphereHeatSemigroup_apply_of_mem_sphericalHarmonicSubmodule hε ht hY, smul_smul, mul_comm]
  rw [hval]
  refine (hasDerivAt_sphericalHeatMultiplier_smul ε₀ t yLp).hasDerivWithinAt.congr
    (fun s hs ↦ ?_) ?_
  · rw [sphereHeatSemigroup_congr_time hε (le_max_right s 0) (Set.mem_Ici.mp hs)
      (max_eq_left (Set.mem_Ici.mp hs)),
      sphereHeatSemigroup_apply_of_mem_sphericalHarmonicSubmodule hε (Set.mem_Ici.mp hs) hY]
  · rw [sphereHeatSemigroup_congr_time hε (le_max_right t 0) ht (max_eq_left ht),
      sphereHeatSemigroup_apply_of_mem_sphericalHarmonicSubmodule hε ht hY]

/-- Two-sided Kolmogorov equation on `(0, ∞)` for a spherical harmonic `Y`. -/
theorem hasDerivAt_sphereHeatSemigroup_harmonic {d ℓ : ℕ} {ε₀ t : ℝ} (hε : 0 ≤ ε₀)
    (ht : 0 < t) {Y : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ) :
    HasDerivAt
      (fun s : ℝ ↦ sphereHeatSemigroup d ε₀ (max s 0) hε (le_max_right s 0)
        (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ Y))
      (sphereHeatSemigroup d ε₀ t hε ht.le
        (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ
          ⟨fun p ↦ ε₀ * laplaceBeltrami (𝓡 d)
            (Y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ) p,
            continuous_smul_laplaceBeltrami_of_mem_sphericalHarmonicSubmodule ε₀ hY⟩)) t :=
  (hasDerivWithinAt_sphereHeatSemigroup_harmonic hε ht.le hY).hasDerivAt (Ici_mem_nhds ht)

/-- Pointwise derivative form of `hasDerivAt_sphereHeatSemigroup_harmonic` at `t > 0`. -/
theorem deriv_sphereHeatSemigroup_harmonic {d ℓ : ℕ} {ε₀ t : ℝ} (hε : 0 ≤ ε₀) (ht : 0 < t)
    {Y : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ) :
    deriv (fun s : ℝ ↦ sphereHeatSemigroup d ε₀ (max s 0) hε (le_max_right s 0)
        (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ Y)) t =
      sphereHeatSemigroup d ε₀ t hε ht.le
        (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ
          ⟨fun p ↦ ε₀ * laplaceBeltrami (𝓡 d)
            (Y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ) p,
            continuous_smul_laplaceBeltrami_of_mem_sphericalHarmonicSubmodule ε₀ hY⟩) :=
  (hasDerivAt_sphereHeatSemigroup_harmonic hε ht hY).deriv

/-- Right derivative at `t = 0` for `sphereHeatSemigroup` on a spherical harmonic `Y`. -/
theorem derivWithin_sphereHeatSemigroup_harmonic_zero {d ℓ : ℕ} {ε₀ : ℝ} (hε : 0 ≤ ε₀)
    {Y : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ) :
    derivWithin (fun s : ℝ ↦ sphereHeatSemigroup d ε₀ (max s 0) hε (le_max_right s 0)
        (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ Y))
        (Set.Ici 0) 0 =
      ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ
        ⟨fun p ↦ ε₀ * laplaceBeltrami (𝓡 d)
          (Y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ) p,
          continuous_smul_laplaceBeltrami_of_mem_sphericalHarmonicSubmodule ε₀ hY⟩ := by
  simpa using (hasDerivWithinAt_sphereHeatSemigroup_harmonic hε le_rfl hY).derivWithin
    (uniqueDiffWithinAt_Ici 0)

end HeatSemigroup

/-! ### Section 3: Exponential mixing, ergodicity, and unique stationary probability measure -/

section MixingAndUniqueness

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private lemma eq_const_of_mem_sphericalHarmonicSubmodule_zero {d : ℕ}
    {Y : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) 0) :
    ∃ c : ℝ, Y = c • (1 : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) := by
  rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY with ⟨p, hp, hYp⟩
  have hp0 : p.IsHomogeneous 0 := (MvPolynomial.mem_harmonicSubmodule_iff.mp hp).1
  rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
    MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hp0
  refine ⟨p.coeff 0, ?_⟩
  ext u; rw [← hYp, MvPolynomial.sphereEval_apply]
  conv_lhs => rw [hp0]; exact MvPolynomial.eval_C _
  simp

private lemma inner_toLp_zero_eq_zero_of_integral_eq_zero {d : ℕ}
    {f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))}
    (hf : ∫ x, f x ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) = 0)
    (idx : Σ ℓ : ℕ, Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) ℓ)))
    (hidx : idx.1 = 0) :
    ⟪MvPolynomial.sphericalHarmonicHilbertBasis (σ := Fin (d + 1)) idx, f⟫_ℝ = 0 := by
  have hb_mem := MvPolynomial.sphericalHarmonicHilbertBasis_mem (σ := Fin (d + 1)) idx
  rw [hidx] at hb_mem
  rcases MvPolynomial.mem_sphericalHarmonicLpSubmodule_iff.mp hb_mem with ⟨Y, hY, hYb⟩
  rcases eq_const_of_mem_sphericalHarmonicSubmodule_zero hY with ⟨c, rfl⟩
  rw [← hYb, map_smul, real_inner_smul_left, inner_toLp_one_eq_integral, hf, mul_zero]

private lemma integral_sphericalHarmonic_uniformSphereMeasure_eq_zero {d ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {Y : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ) :
    ∫ x, Y x ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) = 0 := by
  have hinner := MvPolynomial.orthogonalFamily_sphericalHarmonicLpSubmodule (σ := Fin (d + 1))
    (by omega : (0 : ℕ) ≠ ℓ)
    ⟨ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ 1,
      toLp_one_mem_sphericalHarmonicLpSubmodule_zero d⟩
    ⟨ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ Y,
      MvPolynomial.mem_sphericalHarmonicLpSubmodule_iff.mpr ⟨Y, hY, rfl⟩⟩
  change ⟪ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ 1,
    ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ Y⟫_ℝ = 0
    at hinner
  rw [ContinuousMap.inner_toLp] at hinner; simpa using hinner

private lemma continuousLinearMap_eq_zero_of_sphericalHarmonic {d : ℕ}
    (Λ : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ) →L[ℝ] ℝ)
    (h : ∀ ℓ : ℕ, ∀ Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ, Λ Y = 0)
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) : Λ f = 0 := by
  have hsup : (⨆ ℓ : ℕ, MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ) ≤
      LinearMap.ker Λ.toLinearMap := iSup_le fun ℓ Y hY ↦ h ℓ Y hY
  have htop : (⊤ : Submodule ℝ C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) ≤
      LinearMap.ker Λ.toLinearMap := by
    rw [← MvPolynomial.topologicalClosure_iSup_sphericalHarmonicSubmodule (σ := Fin (d + 1))]
    exact Submodule.topologicalClosure_minimal _ hsup (isClosed_eq Λ.continuous continuous_const)
  exact htop Submodule.mem_top

/-- Operator norm contraction bound `‖sphereHeatSemigroup d ε₀ t‖ ≤ 1`. -/
theorem opNorm_sphereHeatSemigroup_le (d : ℕ) {ε₀ t : ℝ} (hε : 0 ≤ ε₀) (ht : 0 ≤ t) :
    ‖sphereHeatSemigroup d ε₀ t hε ht‖ ≤ 1 := by
  rw [sphereHeatSemigroup_eq_diagHilbertCLM]
  refine (opNorm_diagHilbertCLM_le _ _).trans (lp.norm_le_of_forall_le zero_le_one fun idx ↦ ?_)
  rw [sphericalHeatLpMultiplier_apply, Real.norm_eq_abs,
    abs_of_pos (sphericalHeatMultiplier_pos d ε₀ t idx.1)]
  exact sphericalHeatMultiplier_le_one hε ht

/-- Nonexpansiveness of `Manifold.sphereHeatSemigroup` on `L²`: `‖P_t f‖ ≤ ‖f‖`. -/
theorem norm_sphereHeatSemigroup_le {d : ℕ} {ε₀ t : ℝ} (hε : 0 ≤ ε₀) (ht : 0 ≤ t)
    (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) :
    ‖sphereHeatSemigroup d ε₀ t hε ht f‖ ≤ ‖f‖ :=
  ((sphereHeatSemigroup d ε₀ t hε ht).le_opNorm f).trans
    (mul_le_of_le_one_left (norm_nonneg f) (opNorm_sphereHeatSemigroup_le d hε ht))

/-- **Sharp `L²` spectral-gap exponential mixing** on mean-zero functions:
if `∫ f dσ = 0`, then `‖P_t f‖ ≤ exp(-ε₀ * d * t) * ‖f‖`. -/
theorem norm_sphereHeatSemigroup_le_of_integral_eq_zero {d : ℕ} {ε₀ t : ℝ} (hε : 0 ≤ ε₀)
    (ht : 0 ≤ t) {f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))}
    (hf : ∫ x, f x ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) = 0) :
    ‖sphereHeatSemigroup d ε₀ t hε ht f‖ ≤ Real.exp (-ε₀ * (d : ℝ) * t) * ‖f‖ := by
  rw [sphereHeatSemigroup_eq_diagHilbertCLM]
  refine norm_diagHilbertCLM_le_of_deg_zero
    (MvPolynomial.sphericalHarmonicHilbertBasis (σ := Fin (d + 1)))
    (sphericalHeatLpMultiplier d ε₀ t hε ht) Sigma.fst (Real.exp_pos _).le f
    (fun idx h0 ↦ inner_toLp_zero_eq_zero_of_integral_eq_zero hf idx h0)
    (fun idx hpos ↦ ?_)
  rw [sphericalHeatLpMultiplier_apply, abs_of_pos (sphericalHeatMultiplier_pos d ε₀ t idx.1)]
  exact sphericalHeatMultiplier_le_exp hε ht hpos

private lemma integral_sub_lpConst_integral_eq_zero {d : ℕ}
    (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) :
    ∫ x, (f - Lp.const 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
        (∫ y, f y ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) x
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) = 0 := by
  let σ := uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))
  let m : ℝ := ∫ y, f y ∂σ
  have hf_int : Integrable (fun x ↦ f x) σ := (Lp.memLp f).integrable one_le_two
  have hm_int : Integrable (fun x ↦ Lp.const 2 σ m x) σ :=
    (Lp.memLp (Lp.const 2 σ m)).integrable one_le_two
  have hm_eq : ∫ x, Lp.const 2 σ m x ∂σ = m := by
    rw [integral_congr_ae (Lp.coeFn_const 2 σ m)]; simp [probReal_univ]
  have hsub : (fun x ↦ (f - Lp.const 2 σ m) x) =ᵐ[σ] fun x ↦ f x - Lp.const 2 σ m x :=
    (Lp.coeFn_sub f (Lp.const 2 σ m)).mono fun x hx ↦ by simpa [Pi.sub_apply] using hx
  rw [integral_congr_ae hsub, integral_sub hf_int hm_int, hm_eq]
  change m - m = 0; ring

/-- `L²` convergence to the mean with sharp exponential rate `exp(-ε₀ * d * t)`. -/
theorem norm_sphereHeatSemigroup_sub_const_integral_le {d : ℕ} {ε₀ t : ℝ} (hε : 0 ≤ ε₀)
    (ht : 0 ≤ t) (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) :
    ‖sphereHeatSemigroup d ε₀ t hε ht f -
        Lp.const 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
          (∫ x, f x ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))‖ ≤
      Real.exp (-ε₀ * (d : ℝ) * t) *
        ‖f - Lp.const 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
          (∫ x, f x ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))‖ := by
  let mLp := Lp.const 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
    (∫ x, f x ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
  rw [show sphereHeatSemigroup d ε₀ t hε ht f - mLp =
    sphereHeatSemigroup d ε₀ t hε ht (f - mLp) by rw [map_sub, sphereHeatSemigroup_const]]
  exact norm_sphereHeatSemigroup_le_of_integral_eq_zero hε ht
    (integral_sub_lpConst_integral_eq_zero f)

/-- **`L²` ergodicity of the spherical heat semigroup**: when `1 ≤ d` and `0 < ε₀`, `P_t f`
converges in `L²(uniformSphereMeasure)` to `∫ f dσ` as `t → ∞`. -/
theorem tendsto_sphereHeatSemigroup_atTop {d : ℕ} (hd : 1 ≤ d) {ε₀ : ℝ} (hε : 0 < ε₀)
    (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) :
    Tendsto
      (fun t : ℝ ↦ sphereHeatSemigroup d ε₀ (max t 0) hε.le (le_max_right t 0) f)
      atTop
      (𝓝 (Lp.const 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
        (∫ x, f x ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))) := by
  let mLp := Lp.const 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
    (∫ x, f x ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hrate : Tendsto (fun t : ℝ ↦ Real.exp (-ε₀ * (d : ℝ) * max t 0) * ‖f - mLp‖)
      atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ -(ε₀ * (d : ℝ)) * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (mul_pos hε hd_pos)) tendsto_id
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-ε₀ * (d : ℝ) * t)) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp hlin).congr fun t ↦ by simp [mul_assoc]
    have hexp_max : Tendsto (fun t : ℝ ↦ Real.exp (-ε₀ * (d : ℝ) * max t 0)) atTop (𝓝 0) :=
      hexp.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ by simp [max_eq_left ht])
    simpa using hexp_max.mul_const ‖f - mLp‖
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hrate (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun t ↦
      norm_sphereHeatSemigroup_sub_const_integral_le hε.le (le_max_right t 0) f))

/-- Exponential `L²` convergence to `1` for probability densities `ρ₀` satisfying `∫ ρ₀ dσ = 1`. -/
theorem norm_sphereHeatSemigroup_sub_one_le {d : ℕ} {ε₀ t : ℝ} (hε : 0 ≤ ε₀) (ht : 0 ≤ t)
    {ρ₀ : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))}
    (hρ₀ : ∫ x, ρ₀ x ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) = 1) :
    ‖sphereHeatSemigroup d ε₀ t hε ht ρ₀ -
        Lp.const 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) 1‖ ≤
      Real.exp (-ε₀ * (d : ℝ) * t) *
        ‖ρ₀ - Lp.const 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) 1‖ := by
  simpa [hρ₀] using norm_sphereHeatSemigroup_sub_const_integral_le hε ht ρ₀

/-- Infinitesimal invariance of `uniformSphereMeasure`: `∫ Δ_{S^d} f dσ = 0` for `C²` `f`. -/
theorem integral_laplaceBeltrami_uniformSphereMeasure_eq_zero {d : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ) 2 f) :
    ∫ x, laplaceBeltrami (𝓡 d) f x ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) = 0 := by
  have hVpos : 0 < riemannianTotalVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
    PaperLib.Geometry.Riemannian.riemannianTotalVolume_sphere_pos (d := d)
  have hdiv := integral_laplaceBeltrami_eq_zero hf (HasCompactSupport.of_compactSpace f)
  rw [PaperLib.Geometry.Riemannian.integral_riemannianVolume_sphere_eq_mul_uniformSphereMeasure,
    smul_eq_mul] at hdiv
  exact (mul_eq_zero.mp hdiv).resolve_left hVpos.ne'

/-- **Harmonic moment characterization of `uniformSphereMeasure`**: any Borel probability measure
on `S^d` integrating every degree `ℓ ≥ 1` harmonic to `0` equals `uniformSphereMeasure`. -/
theorem eq_uniformSphereMeasure_of_forall_integral_harmonic_eq_zero {d : ℕ}
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)} [IsProbabilityMeasure μ]
    (hμ : ∀ ℓ : ℕ, 1 ≤ ℓ →
      ∀ Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ, ∫ x, Y x ∂μ = 0) :
    μ = uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
  let σ : Measure S := uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))
  let Λ : C(S, ℝ) →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ ∫ x, g x ∂μ - ∫ x, g x ∂σ
        map_add' := fun g h ↦ by
          have hgμ := g.continuous.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
          have hhμ := h.continuous.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
          have hgσ := g.continuous.integrable_of_hasCompactSupport (μ := σ) (.of_compactSpace _)
          have hhσ := h.continuous.integrable_of_hasCompactSupport (μ := σ) (.of_compactSpace _)
          change ∫ x, (g x + h x) ∂μ - ∫ x, (g x + h x) ∂σ = _
          rw [integral_add hgμ hhμ, integral_add hgσ hhσ]; ring
        map_smul' := fun c g ↦ by
          change ∫ x, (c * g x) ∂μ - ∫ x, (c * g x) ∂σ = c * _
          rw [integral_const_mul, integral_const_mul]; ring }
      2 fun g ↦ by
        have hbd (ν : Measure S) [IsProbabilityMeasure ν] : ‖∫ x, g x ∂ν‖ ≤ ‖g‖ := by
          simpa using norm_integral_le_of_norm_le_const (μ := ν) (f := g) (C := ‖g‖)
            (ae_of_all _ fun x ↦ ContinuousMap.norm_coe_le_norm g x)
        exact (norm_sub_le _ _).trans (by linarith [hbd μ, hbd σ])
  have hker := continuousLinearMap_eq_zero_of_sphericalHarmonic Λ fun ℓ Y hY ↦ by
    change ∫ x, Y x ∂μ - ∫ x, Y x ∂σ = 0
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · rcases eq_const_of_mem_sphericalHarmonicSubmodule_zero hY with ⟨c, rfl⟩
      simp [probReal_univ, σ]
    · rw [hμ ℓ hℓ Y hY, integral_sphericalHarmonic_uniformSphereMeasure_eq_zero hℓ hY, sub_zero]
  exact Measure.ext_of_integral_eq_on_compactlySupported fun f ↦
    sub_eq_zero.mp (hker f.toContinuousMap)

/-- **Uniqueness of the invariant probability measure for `Δ_{S^d}`** (`d ≥ 1`). -/
theorem eq_uniformSphereMeasure_of_integral_laplaceBeltrami_eq_zero {d : ℕ} (hd : 1 ≤ d)
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)} [IsProbabilityMeasure μ]
    (hμ : ∀ f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ,
      ContMDiff (𝓡 d) 𝓘(ℝ) ∞ f → ∫ x, laplaceBeltrami (𝓡 d) f x ∂μ = 0) :
    μ = uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) := by
  refine eq_uniformSphereMeasure_of_forall_integral_harmonic_eq_zero fun ℓ hℓ Y hY ↦ ?_
  have hΔ := hμ Y (MvPolynomial.contMDiff_of_mem_sphericalHarmonicSubmodule hY)
  simp_rw [MvPolynomial.laplaceBeltrami_of_mem_sphericalHarmonicSubmodule hY,
    ← sphericalLaplacianEigenvalue_def] at hΔ
  rw [integral_const_mul] at hΔ
  exact (mul_eq_zero.mp hΔ).resolve_left
    (neg_ne_zero.mpr (sphericalLaplacianEigenvalue_pos d ℓ hd hℓ).ne')

/-- **Uniqueness of stationary measure via spherical harmonics** (`d ≥ 1`). -/
theorem eq_uniformSphereMeasure_of_stationary_harmonics {d : ℕ} (hd : 1 ≤ d) {ε₀ t : ℝ}
    (hε : 0 < ε₀) (ht : 0 < t)
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)} [IsProbabilityMeasure μ]
    (hstat : ∀ (ℓ : ℕ) (Y : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)),
      Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ →
      ∫ x, sphericalHeatMultiplier d ε₀ t ℓ * Y x ∂μ = ∫ x, Y x ∂μ) :
    μ = uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) := by
  refine eq_uniformSphereMeasure_of_forall_integral_harmonic_eq_zero fun ℓ hℓ Y hY ↦ ?_
  have h := hstat ℓ Y hY
  rw [integral_const_mul] at h
  have hlt : sphericalHeatMultiplier d ε₀ t ℓ < 1 := by
    rw [sphericalHeatMultiplier_def, Real.exp_lt_one_iff]
    nlinarith [mul_pos hε ht, sphericalLaplacianEigenvalue_pos d ℓ hd hℓ]
  have hsub : (sphericalHeatMultiplier d ε₀ t ℓ - 1) * ∫ x, Y x ∂μ = 0 := by linarith
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hlt.ne)

end MixingAndUniqueness

end Manifold

/-! ### Section 4: Martingale-problem / diffusion semigroup bridge -/

namespace ProbabilityTheory

section SphereMartingaleBridge

open Manifold TauCeti.Manifold

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private lemma integrable_continuous_comp_process {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    (hprog : IsStronglyProgressive ℱ X)
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) (t : ℝ≥0) :
    Integrable (fun w ↦ f (X t w)) P :=
  Integrable.of_bound (f.continuous.comp_stronglyMeasurable
      ((hprog.stronglyAdapted t).mono (ℱ.le t))).aestronglyMeasurable
    ‖f‖ (ae_of_all _ fun w ↦ by
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f (X t w))

private lemma stronglyMeasurable_cap_continuous {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    (hprog : IsStronglyProgressive ℱ X)
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) (T : ℝ≥0) :
    StronglyMeasurable (fun p : ℝ × Ω ↦ f (X (min p.1.toNNReal T) p.2)) := by
  have hsub : Measurable (fun p : ℝ × Ω ↦ (⟨min (Real.toNNReal p.1) T,
      mem_Iic.mpr (min_le_right _ _)⟩ : Iic T)) :=
    ((continuous_real_toNNReal.measurable.comp measurable_fst).min measurable_const).subtype_mk
  exact f.continuous.comp_stronglyMeasurable
    (((hprog T).mono (MeasurableSpace.prod_mono le_rfl (ℱ.le T))).comp_measurable
      (hsub.prodMk measurable_snd))

private lemma integral_intervalIntegral_swap_continuous {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    (hprog : IsStronglyProgressive ℱ X)
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) (T : ℝ≥0) :
    (∫ w, (∫ s in (0 : ℝ)..(T : ℝ), f (X s.toNNReal w)) ∂P) =
      ∫ s in (0 : ℝ)..(T : ℝ), (∫ w, f (X s.toNNReal w) ∂P) := by
  have _ : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (T : ℝ))) := ⟨by simp⟩
  have hint : Integrable (Function.uncurry fun s w ↦ f (X (min s.toNNReal T) w))
      ((volume.restrict (Ioc 0 (T : ℝ))).prod P) :=
    Integrable.of_bound (stronglyMeasurable_cap_continuous hprog f T).aestronglyMeasurable
      ‖f‖ (ae_of_all _ fun p ↦ by
        simpa [Function.uncurry, Real.norm_eq_abs] using
          ContinuousMap.norm_coe_le_norm f (X (min p.1.toNNReal T) p.2))
  have hswap := integral_integral_swap hint
  rw [intervalIntegral.integral_of_le T.coe_nonneg]
  have hleft : ∫ w, (∫ s in (0 : ℝ)..(T : ℝ), f (X s.toNNReal w)) ∂P =
      ∫ w, (∫ s in Ioc (0 : ℝ) (T : ℝ), f (X (min s.toNNReal T) w)) ∂P := by
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only; rw [intervalIntegral.integral_of_le T.coe_nonneg]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      simp [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs.2)]
  rw [hleft, ← hswap]
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
    simp [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs.2)]

private lemma intervalIntegrable_integral_continuous {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    (hprog : IsStronglyProgressive ℱ X)
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ ∫ w, f (X s.toNNReal w) ∂P) volume a b := by
  let T : ℝ≥0 := (max a b).toNNReal
  have hsm_int : StronglyMeasurable (fun s : ℝ ↦ ∫ w, f (X (min s.toNNReal T) w) ∂P) :=
    (stronglyMeasurable_cap_continuous hprog f T).integral_prod_right'
  have hle_T : ∀ s ∈ uIcc a b, s.toNNReal ≤ T := fun s hs ↦ by
    have hs_le : s ≤ max a b := by
      rcases Set.mem_uIcc.mp hs with h | h
      · exact h.2.trans (le_max_right a b)
      · exact h.2.trans (le_max_left a b)
    exact Real.toNNReal_le_toNNReal hs_le
  have hint_T : IntervalIntegrable (fun s : ℝ ↦ ∫ w, f (X (min s.toNNReal T) w) ∂P) volume a b :=
    (IntegrableOn.of_bound isCompact_uIcc.measure_lt_top hsm_int.aestronglyMeasurable
      (‖f‖ * P.real univ) (ae_of_all _ fun s ↦ by
        simpa [mul_comm] using norm_integral_le_of_norm_le_const (μ := P)
          (f := fun w ↦ f (X (min s.toNNReal T) w)) (C := ‖f‖)
          (ae_of_all _ fun w ↦ ContinuousMap.norm_coe_le_norm f _))).intervalIntegrable
  exact hint_T.congr fun s hs ↦ by
    rw [min_eq_left (hle_T s (uIoc_subset_uIcc hs))]

/-- **Harmonic expectation evolution for spherical martingale-problem solutions**:
`𝔼[Y(X_t)] = exp(-ε₀ * λ_{d,ℓ} * t) * 𝔼[Y(X_0)]`. -/
theorem IsMartingaleProblemSolution.integral_harmonic_eq_sphericalHeatMultiplier_mul
    {d ℓ : ℕ} {ε₀ : ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {𝒟 : Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ)}
    {X : ℝ≥0 → Ω → sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    (hX : IsMartingaleProblemSolution (fun f p ↦ ε₀ * laplaceBeltrami (𝓡 d) f p) 𝒟 ℱ X P)
    (hprog : IsStronglyProgressive ℱ X)
    {Y : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ)
    (hY𝒟 : (Y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ) ∈ 𝒟) (t : ℝ≥0) :
    ∫ w, Y (X t w) ∂P = sphericalHeatMultiplier d ε₀ (t : ℝ) ℓ * ∫ w, Y (X 0 w) ∂P := by
  let c : ℝ := -(ε₀ * sphericalLaplacianEigenvalue d ℓ)
  let u : ℝ → ℝ := fun s ↦ ∫ w, Y (X s.toNNReal w) ∂P
  let v : ℝ → ℝ := fun s ↦ u 0 + c * ∫ r in (0 : ℝ)..s, u r
  have huv_nonneg (T : ℝ≥0) : u (T : ℝ) = v (T : ℝ) := by
    have hdyn := hX.integral_comp_sub_eq hY𝒟 (integrable_continuous_comp_process P hprog Y T)
      (integrable_continuous_comp_process P hprog Y 0)
    have hL : ∀ (w : Ω) (s : ℝ), ε₀ * laplaceBeltrami (𝓡 d) (Y : _ → ℝ) (X s.toNNReal w) =
        c * Y (X s.toNNReal w) := fun w s ↦ by
      rw [MvPolynomial.laplaceBeltrami_of_mem_sphericalHarmonicSubmodule hY]
      dsimp [c, sphericalLaplacianEigenvalue]; ring
    simp_rw [hL, intervalIntegral.integral_const_mul, integral_const_mul,
      integral_intervalIntegral_swap_continuous hprog Y T] at hdyn
    dsimp [u, v]; rw [Real.toNNReal_coe, Real.toNNReal_zero]; linarith
  have hv_cont : Continuous v := continuous_const.add (continuous_const.mul
    (intervalIntegral.continuous_primitive
      (fun a b ↦ intervalIntegrable_integral_continuous hprog Y a b) 0))
  have hu_eq_max (s : ℝ) : u s = v (max s 0) := by
    have hs : s.toNNReal = (max s 0).toNNReal := by
      rcases le_total s 0 with hle | hge
      · rw [max_eq_right hle, Real.toNNReal_of_nonpos hle, Real.toNNReal_zero]
      · rw [max_eq_left hge]
    dsimp only [u]; rw [hs, ← Real.coe_toNNReal (max s 0) (le_max_right s 0)]
    exact huv_nonneg (max s 0).toNNReal
  have hu_cont : Continuous u := by
    rw [show u = fun s ↦ v (max s 0) from funext hu_eq_max]
    exact hv_cont.comp (continuous_id.max continuous_const)
  have hv_deriv (s : ℝ) : HasDerivAt v (c * u s) s := by
    have hint := intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_integral_continuous hprog Y 0 s)
      (hu_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hu_cont.continuousAt
    simpa [v] using (hint.const_mul c).const_add (u 0)
  let w : ℝ → ℝ := fun s ↦ Real.exp (-c * s) * v s
  have hw_cont : Continuous w :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hv_cont
  have hw_deriv (s : ℝ) (hs : 0 ≤ s) : HasDerivAt w 0 s := by
    have hvs : u s = v s := by simpa [Real.coe_toNNReal s hs] using huv_nonneg s.toNNReal
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-c * r)) (-c * Real.exp (-c * s)) s :=
      (((hasDerivAt_id s).const_mul (-c)).congr_deriv (by simp)).exp.congr_deriv (mul_comm _ _)
    exact (hexp.mul ((hv_deriv s).congr_deriv (by rw [hvs]))).congr_deriv (by ring)
  have hw_eq : w (t : ℝ) = w 0 := by
    rcases eq_or_lt_of_le t.coe_nonneg with ht0 | ht_pos
    · rw [← ht0]
    · obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope w (fun _ ↦ 0) ht_pos
        hw_cont.continuousOn (fun s hs ↦ hw_deriv s hs.1.le)
      rw [sub_zero] at hslope
      have hsub : w (t : ℝ) - w 0 = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right ht_pos.ne'
      linarith
  have hwt : w (t : ℝ) = Real.exp (-c * (t : ℝ)) * ∫ w, Y (X t w) ∂P := by
    dsimp [w]; rw [← huv_nonneg t]; simp [u]
  have hw0 : w 0 = ∫ w, Y (X 0 w) ∂P := by
    have h0 := huv_nonneg 0; simp only [NNReal.coe_zero] at h0
    dsimp [w]; rw [mul_zero, Real.exp_zero, one_mul, ← h0]; simp [u]
  rw [hwt, hw0] at hw_eq
  have hmul := congrArg (Real.exp (c * (t : ℝ)) * ·) hw_eq
  rw [← mul_assoc, ← Real.exp_add, show c * (t : ℝ) + -c * (t : ℝ) = 0 by ring,
    Real.exp_zero, one_mul] at hmul
  rw [hmul, sphericalHeatMultiplier_def]; congr 2; dsimp [c]; ring

/-- Right-continuous adapted specialization of
`ProbabilityTheory.IsMartingaleProblemSolution.integral_harmonic_eq_sphericalHeatMultiplier_mul`. -/
theorem IsMartingaleProblemSolution.integral_harmonic_eq_sphericalHeatMultiplier_mul_of_isRC
    {d ℓ : ℕ} {ε₀ : ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {𝒟 : Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ)}
    {X : ℝ≥0 → Ω → sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    (hX : IsMartingaleProblemSolution (fun f p ↦ ε₀ * laplaceBeltrami (𝓡 d) f p) 𝒟 ℱ X P)
    (hadp : StronglyAdapted ℱ X) (hrc : ∀ w, IsRightContinuous (fun t ↦ X t w))
    {Y : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ)
    (hY𝒟 : (Y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ) ∈ 𝒟) (t : ℝ≥0) :
    ∫ w, Y (X t w) ∂P = sphericalHeatMultiplier d ε₀ (t : ℝ) ℓ * ∫ w, Y (X 0 w) ∂P :=
  hX.integral_harmonic_eq_sphericalHeatMultiplier_mul
    (MeasureTheory.StronglyAdapted.isStronglyProgressive_of_isRightContinuous hadp hrc) hY hY𝒟 t

/-- Deterministic-start identification `𝔼[Y(X_t)] = exp(-ε₀ * λ_{d,ℓ} * t) * Y(x₀)` when
`X 0 =ᵐ[P] fun _ ↦ x₀`. -/
theorem IsMartingaleProblemSolution.integral_harmonic_eq_sphericalHeatMultiplier_mul_of_ae_const
    {d ℓ : ℕ} {ε₀ : ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {𝒟 : Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ)}
    {X : ℝ≥0 → Ω → sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    (hX : IsMartingaleProblemSolution (fun f p ↦ ε₀ * laplaceBeltrami (𝓡 d) f p) 𝒟 ℱ X P)
    (hprog : IsStronglyProgressive ℱ X)
    {x₀ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1} (hstart : X 0 =ᵐ[P] fun _ ↦ x₀)
    {Y : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ)
    (hY𝒟 : (Y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ) ∈ 𝒟) (t : ℝ≥0) :
    ∫ w, Y (X t w) ∂P = sphericalHeatMultiplier d ε₀ (t : ℝ) ℓ * Y x₀ := by
  rw [hX.integral_harmonic_eq_sphericalHeatMultiplier_mul hprog hY hY𝒟 t,
    integral_congr_ae (hstart.mono fun w hw ↦ congrArg Y hw)]
  simp [probReal_univ]

/-- Exponential convergence rate of harmonic expectations to `∫ Y dσ`. -/
theorem IsMartingaleProblemSolution.abs_integral_harmonic_sub_uniform_le
    {d ℓ : ℕ} {ε₀ : ℝ} (hε : 0 ≤ ε₀) {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {𝒟 : Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ)}
    {X : ℝ≥0 → Ω → sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    (hX : IsMartingaleProblemSolution (fun f p ↦ ε₀ * laplaceBeltrami (𝓡 d) f p) 𝒟 ℱ X P)
    (hprog : IsStronglyProgressive ℱ X)
    {Y : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ)
    (hY𝒟 : (Y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ) ∈ 𝒟) (t : ℝ≥0) :
    |∫ w, Y (X t w) ∂P - ∫ x, Y x ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))| ≤
      Real.exp (-ε₀ * (d : ℝ) * (t : ℝ)) *
        |∫ w, Y (X 0 w) ∂P - ∫ x, Y x ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))| := by
  rw [hX.integral_harmonic_eq_sphericalHeatMultiplier_mul hprog hY hY𝒟 t]
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · rcases eq_const_of_mem_sphericalHarmonicSubmodule_zero hY with ⟨c, rfl⟩
    simp [probReal_univ]
  · rw [integral_sphericalHarmonic_uniformSphereMeasure_eq_zero hℓ hY, sub_zero, sub_zero, abs_mul,
      abs_of_pos (sphericalHeatMultiplier_pos d ε₀ (t : ℝ) ℓ)]
    exact mul_le_mul_of_nonneg_right (sphericalHeatMultiplier_le_exp hε t.coe_nonneg hℓ)
      (abs_nonneg _)

/-- Convergence of harmonic expectations `∫ w, Y (X t w) ∂P → ∫ x, Y x ∂σ` as `t → ∞`. -/
theorem IsMartingaleProblemSolution.tendsto_integral_harmonic_atTop
    {d ℓ : ℕ} (hd : 1 ≤ d) {ε₀ : ℝ} (hε : 0 < ε₀)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {𝒟 : Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ)}
    {X : ℝ≥0 → Ω → sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    (hX : IsMartingaleProblemSolution (fun f p ↦ ε₀ * laplaceBeltrami (𝓡 d) f p) 𝒟 ℱ X P)
    (hprog : IsStronglyProgressive ℱ X)
    {Y : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ)
    (hY𝒟 : (Y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ) ∈ 𝒟) :
    Tendsto (fun t : ℝ≥0 ↦ ∫ w, Y (X t w) ∂P) atTop
      (𝓝 (∫ x, Y x ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) := by
  let L := ∫ x, Y x ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hrate : Tendsto (fun t : ℝ≥0 ↦ Real.exp (-ε₀ * (d : ℝ) * (t : ℝ)) *
      |∫ w, Y (X 0 w) ∂P - L|) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ≥0 ↦ -(ε₀ * (d : ℝ)) * (t : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (mul_pos hε hd_pos))
        (NNReal.tendsto_coe_atTop.mpr tendsto_id)
    have hexp : Tendsto (fun t : ℝ≥0 ↦ Real.exp (-ε₀ * (d : ℝ) * (t : ℝ))) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp hlin).congr fun t ↦ by simp [mul_assoc]
    simpa using hexp.mul_const |∫ w, Y (X 0 w) ∂P - L|
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hrate (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun t ↦ by
      simpa [Real.norm_eq_abs] using
        hX.abs_integral_harmonic_sub_uniform_le hε.le hprog hY hY𝒟 t))

/-- Weak ergodic convergence `∫ w, f (X t w) ∂P → ∫ x, f x ∂σ` for EVERY `f ∈ C(S^d, ℝ)`. -/
theorem IsMartingaleProblemSolution.tendsto_integral_continuous_atTop
    {d : ℕ} (hd : 1 ≤ d) {ε₀ : ℝ} (hε : 0 < ε₀)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {𝒟 : Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ)}
    {X : ℝ≥0 → Ω → sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    (hX : IsMartingaleProblemSolution (fun f p ↦ ε₀ * laplaceBeltrami (𝓡 d) f p) 𝒟 ℱ X P)
    (hprog : IsStronglyProgressive ℱ X)
    (h𝒟 : ∀ ℓ : ℕ, ∀ Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ,
      (Y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ) ∈ 𝒟)
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) :
    Tendsto (fun t : ℝ≥0 ↦ ∫ w, f (X t w) ∂P) atTop
      (𝓝 (∫ x, f x ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
  let σ : Measure S := uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))
  let W : Submodule ℝ C(S, ℝ) :=
    { carrier := {g : C(S, ℝ) | Tendsto (fun t : ℝ≥0 ↦ ∫ w, g (X t w) ∂P) atTop (𝓝 (∫ x, g x ∂σ))}
      zero_mem' := by simp
      add_mem' := fun {g h} hg hh ↦ by
        have hsum_P (t : ℝ≥0) : ∫ w, (g + h) (X t w) ∂P =
            ∫ w, g (X t w) ∂P + ∫ w, h (X t w) ∂P := by
          simpa only [ContinuousMap.add_apply] using integral_add
            (integrable_continuous_comp_process P hprog g t)
            (integrable_continuous_comp_process P hprog h t)
        have hsum_σ : ∫ x, (g + h) x ∂σ = ∫ x, g x ∂σ + ∫ x, h x ∂σ := by
          simpa only [ContinuousMap.add_apply] using integral_add
            (g.continuous.integrable_of_hasCompactSupport (μ := σ) (.of_compactSpace _))
            (h.continuous.integrable_of_hasCompactSupport (μ := σ) (.of_compactSpace _))
        change Tendsto (fun t : ℝ≥0 ↦ ∫ w, (g + h) (X t w) ∂P) atTop (𝓝 (∫ x, (g + h) x ∂σ))
        rw [hsum_σ]; exact (hg.add hh).congr fun t ↦ (hsum_P t).symm
      smul_mem' := fun c {g} hg ↦ by
        have hsmul_P (t : ℝ≥0) : ∫ w, (c • g) (X t w) ∂P = c * ∫ w, g (X t w) ∂P := by
          simp_rw [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul]
        have hsmul_σ : ∫ x, (c • g) x ∂σ = c * ∫ x, g x ∂σ := by
          simp_rw [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul]
        change Tendsto (fun t : ℝ≥0 ↦ ∫ w, (c • g) (X t w) ∂P) atTop (𝓝 (∫ x, (c • g) x ∂σ))
        rw [hsmul_σ]; exact (tendsto_const_nhds.mul hg).congr fun t ↦ (hsmul_P t).symm }
  have hsup : (⨆ ℓ : ℕ, MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ) ≤ W :=
    iSup_le fun ℓ Y hY ↦ hX.tendsto_integral_harmonic_atTop hd hε hprog hY (h𝒟 ℓ Y hY)
  rw [Metric.tendsto_atTop]
  intro ε hε_pos
  have hf_mem : f ∈ (⨆ ℓ : ℕ, MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ :
      Submodule ℝ C(S, ℝ)).topologicalClosure := by
    rw [MvPolynomial.topologicalClosure_iSup_sphericalHarmonicSubmodule (σ := Fin (d + 1))]
    exact Submodule.mem_top
  obtain ⟨g, hg, hdist⟩ := Metric.mem_closure_iff.mp hf_mem (ε / 3) (by positivity)
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp (hsup hg) (ε / 3) (by positivity)
  refine ⟨T, fun t ht ↦ ?_⟩
  have h1 : |∫ w, f (X t w) ∂P - ∫ w, g (X t w) ∂P| ≤ ε / 3 := by
    rw [← integral_sub (integrable_continuous_comp_process P hprog f t)
      (integrable_continuous_comp_process P hprog g t)]
    calc |∫ w, (f (X t w) - g (X t w)) ∂P|
        = ‖∫ w, (f (X t w) - g (X t w)) ∂P‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖f - g‖ * P.real univ := norm_integral_le_of_norm_le_const (ae_of_all _ fun w ↦ by
          simpa using ContinuousMap.norm_coe_le_norm (f - g) (X t w))
      _ ≤ ε / 3 := by rw [probReal_univ, mul_one]; exact (dist_eq_norm f g ▸ hdist).le
  have h2 : |∫ w, g (X t w) ∂P - ∫ x, g x ∂σ| < ε / 3 := by simpa [Real.dist_eq] using hT t ht
  have h3 : |∫ x, g x ∂σ - ∫ x, f x ∂σ| ≤ ε / 3 := by
    rw [← integral_sub
      (g.continuous.integrable_of_hasCompactSupport (μ := σ) (.of_compactSpace _))
      (f.continuous.integrable_of_hasCompactSupport (μ := σ) (.of_compactSpace _))]
    calc |∫ x, (g x - f x) ∂σ|
        = ‖∫ x, (g x - f x) ∂σ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖g - f‖ * σ.real univ := norm_integral_le_of_norm_le_const (ae_of_all _ fun x ↦ by
          simpa using ContinuousMap.norm_coe_le_norm (g - f) x)
      _ ≤ ε / 3 := by rw [probReal_univ, mul_one, ← dist_eq_norm, dist_comm]; exact hdist.le
  rw [Real.dist_eq]
  linarith [abs_sub_le (∫ w, f (X t w) ∂P) (∫ w, g (X t w) ∂P) (∫ x, f x ∂σ),
    abs_sub_le (∫ w, g (X t w) ∂P) (∫ x, g x ∂σ) (∫ x, f x ∂σ)]

/-- **Stationarity of `uniformSphereMeasure`**: if `P.map (X 0) = uniformSphereMeasure`, then
`P.map (X t) = uniformSphereMeasure` for every `t ≥ 0`. -/
theorem IsMartingaleProblemSolution.map_eq_uniformSphereMeasure
    {d : ℕ} {ε₀ : ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {𝒟 : Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ)}
    {X : ℝ≥0 → Ω → sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    (hX : IsMartingaleProblemSolution (fun f p ↦ ε₀ * laplaceBeltrami (𝓡 d) f p) 𝒟 ℱ X P)
    (hprog : IsStronglyProgressive ℱ X)
    (h𝒟 : ∀ ℓ : ℕ, ∀ Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ,
      (Y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ) ∈ 𝒟)
    (hinit : P.map (X 0) = uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) (t : ℝ≥0) :
    P.map (X t) = uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) := by
  have hmeas (r : ℝ≥0) : Measurable (X r) :=
    ((hprog.stronglyAdapted r).mono (ℱ.le r)).measurable
  refine eq_uniformSphereMeasure_of_forall_integral_harmonic_eq_zero fun ℓ hℓ Y hY ↦ ?_
  rw [integral_map (hmeas t).aemeasurable Y.continuous.aestronglyMeasurable,
    hX.integral_harmonic_eq_sphericalHeatMultiplier_mul hprog hY (h𝒟 ℓ Y hY) t,
    ← integral_map (hmeas 0).aemeasurable Y.continuous.aestronglyMeasurable, hinit,
    integral_sphericalHarmonic_uniformSphereMeasure_eq_zero hℓ hY, mul_zero]

/-- **Duality / semigroup identification on continuous observables** for `L²` initial density `ρ₀`.
If `∫ Y(X_0) dP = ⟪toLp Y, ρ₀⟫` for all harmonics `Y`, then `∫ f(X_t) dP = ⟪toLp f, P_t ρ₀⟫`. -/
theorem IsMartingaleProblemSolution.integral_continuous_eq_inner_sphereHeatSemigroup
    {d : ℕ} {ε₀ : ℝ} (hε : 0 ≤ ε₀) {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {𝒟 : Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ)}
    {X : ℝ≥0 → Ω → sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    (hX : IsMartingaleProblemSolution (fun f p ↦ ε₀ * laplaceBeltrami (𝓡 d) f p) 𝒟 ℱ X P)
    (hprog : IsStronglyProgressive ℱ X)
    (h𝒟 : ∀ ℓ : ℕ, ∀ Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ,
      (Y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ) ∈ 𝒟)
    {ρ₀ : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))}
    (hρ₀ : ∀ ℓ : ℕ, ∀ Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ,
      ∫ w, Y (X 0 w) ∂P =
        ⟪ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ Y,
          ρ₀⟫_ℝ)
    (t : ℝ≥0) (f : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) :
    ∫ w, f (X t w) ∂P =
      ⟪ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ f,
        sphereHeatSemigroup d ε₀ (t : ℝ) hε t.coe_nonneg ρ₀⟫_ℝ := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
  let σ : Measure S := uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))
  let Ptρ := sphereHeatSemigroup d ε₀ (t : ℝ) hε t.coe_nonneg ρ₀
  let Λ : C(S, ℝ) →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ ∫ w, g (X t w) ∂P - ⟪ContinuousMap.toLp 2 σ ℝ g, Ptρ⟫_ℝ
        map_add' := fun g h ↦ by
          have hg := integrable_continuous_comp_process P hprog g t
          have hh := integrable_continuous_comp_process P hprog h t
          change ∫ w, (g (X t w) + h (X t w)) ∂P -
              ⟪ContinuousMap.toLp 2 σ ℝ g + ContinuousMap.toLp 2 σ ℝ h, Ptρ⟫_ℝ = _
          rw [integral_add hg hh, inner_add_left]; ring
        map_smul' := fun c g ↦ by
          change ∫ w, (c * g (X t w)) ∂P - ⟪c • ContinuousMap.toLp 2 σ ℝ g, Ptρ⟫_ℝ = c * _
          rw [integral_const_mul, real_inner_smul_left]; ring }
      (P.real univ + ‖ContinuousMap.toLp (E := ℝ) 2 σ ℝ‖ * ‖Ptρ‖) fun g ↦ by
        have h1 : ‖∫ w, g (X t w) ∂P‖ ≤ ‖g‖ * P.real univ :=
          norm_integral_le_of_norm_le_const (ae_of_all _ fun w ↦ by
            simpa using ContinuousMap.norm_coe_le_norm g (X t w))
        have h2 : ‖⟪ContinuousMap.toLp 2 σ ℝ g, Ptρ⟫_ℝ‖ ≤
            ‖ContinuousMap.toLp (E := ℝ) 2 σ ℝ‖ * ‖g‖ * ‖Ptρ‖ := by
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
            ((ContinuousMap.toLp 2 σ ℝ).le_opNorm g) (norm_nonneg _))
        change ‖∫ w, g (X t w) ∂P - ⟪ContinuousMap.toLp 2 σ ℝ g, Ptρ⟫_ℝ‖ ≤ _
        linarith [norm_sub_le (∫ w, g (X t w) ∂P) ⟪ContinuousMap.toLp 2 σ ℝ g, Ptρ⟫_ℝ]
  exact sub_eq_zero.mp (continuousLinearMap_eq_zero_of_sphericalHarmonic Λ (fun ℓ Y hY ↦ by
    change ∫ w, Y (X t w) ∂P - ⟪ContinuousMap.toLp 2 σ ℝ Y, Ptρ⟫_ℝ = 0
    rw [hX.integral_harmonic_eq_sphericalHeatMultiplier_mul hprog hY (h𝒟 ℓ Y hY) t,
      hρ₀ ℓ Y hY, show Ptρ = sphereHeatSemigroup d ε₀ (t : ℝ) hε t.coe_nonneg ρ₀ from rfl,
      inner_sphereHeatSemigroup_right,
      sphereHeatSemigroup_apply_of_mem_sphericalHarmonicSubmodule hε t.coe_nonneg hY,
      real_inner_smul_left, sub_self]) f)

end SphereMartingaleBridge

end ProbabilityTheory

/-! ### Section 5: Domain-authentic witnesses on `S²` (`d = 2`) -/

namespace Manifold

section SphereTwoWitnesses

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private lemma sphereEval_X_zero_mem_sphericalHarmonicSubmodule_one :
    (MvPolynomial.sphereEval (X 0 : MvPolynomial (Fin 3) ℝ) :
      C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)) ∈
      MvPolynomial.sphericalHarmonicSubmodule (Fin 3) 1 := by
  refine MvPolynomial.sphereEval_mem_sphericalHarmonicSubmodule
    (MvPolynomial.mem_harmonicSubmodule_iff.mpr ⟨isHomogeneous_X ℝ 0, ?_⟩)
  rw [MvPolynomial.laplacian_apply, Fin.sum_univ_three]
  simp [MvPolynomial.pderiv_X]

/-- **Exact spectral-gap witness on `S²`**: `Y₀ = sphereEval (X 0)` is mean-zero, has `L²` norm
`√(1/3) > 0`, satisfies `Δ_{S²} Y₀ = -2 Y₀`, and attains `‖P_t Y₀‖ = exp(-2 ε₀ t) ‖Y₀‖`. -/
theorem sphereHeatSemigroup_two_coord_witness {ε₀ t : ℝ} (hε : 0 ≤ ε₀) (ht : 0 ≤ t) :
    let Y₀ : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ) :=
      MvPolynomial.sphereEval (X 0 : MvPolynomial (Fin 3) ℝ)
    let y₀ := ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) ℝ Y₀
    Y₀ ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin 3) 1 ∧
      (∀ p, laplaceBeltrami (𝓡 2) (Y₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) p =
        -2 * Y₀ p) ∧
      ∫ x, y₀ x ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = 0 ∧
      0 < ‖y₀‖ ∧ ‖y₀‖ ^ 2 = 1 / 3 ∧
      sphereHeatSemigroup 2 ε₀ t hε ht y₀ = Real.exp (-2 * ε₀ * t) • y₀ ∧
      ‖sphereHeatSemigroup 2 ε₀ t hε ht y₀‖ = Real.exp (-ε₀ * (2 : ℝ) * t) * ‖y₀‖ := by
  intro Y₀ y₀
  have hY₀ := sphereEval_X_zero_mem_sphericalHarmonicSubmodule_one
  have hnorm_sq : ‖y₀‖ ^ 2 = 1 / 3 := by
    rw [← real_inner_self_eq_norm_sq, ContinuousMap.inner_toLp]
    simp only [starRingEnd_apply, star_trivial]
    have hsq : ∫ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Y₀ x * Y₀ x
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) =
        ∫ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          (x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) :=
      integral_congr_ae (ae_of_all _ fun x ↦ by simp [Y₀, MvPolynomial.sphereEval_apply, sq])
    rw [hsq, PaperLib.Geometry.Riemannian.integral_coord_sq_uniformSphereMeasure (d := 2) 0]
    norm_num
  have hnorm_pos : 0 < ‖y₀‖ := by nlinarith [norm_nonneg y₀, hnorm_sq]
  have hsg : sphereHeatSemigroup 2 ε₀ t hε ht y₀ = Real.exp (-2 * ε₀ * t) • y₀ := by
    rw [sphereHeatSemigroup_apply_of_mem_sphericalHarmonicSubmodule hε ht hY₀,
      sphericalHeatMultiplier_def, sphericalLaplacianEigenvalue_one]
    congr 2; ring
  have hint_y0 : ∫ x, y₀ x ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = 0 := by
    rw [← inner_toLp_one_eq_integral, ContinuousMap.inner_toLp]
    simp only [ContinuousMap.one_apply, starRingEnd_apply, star_trivial, mul_one]
    exact integral_sphericalHarmonic_uniformSphereMeasure_eq_zero le_rfl hY₀
  refine ⟨hY₀, fun p ↦ MvPolynomial.laplaceBeltrami_sphereEval_X_zero_fin_three p,
    hint_y0, hnorm_pos, hnorm_sq, hsg, ?_⟩
  rw [hsg, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; congr 2; ring

/-- **Sharpness witness for the mean-zero hypothesis on `S²`**: when `0 < ε₀` and `0 < t`, the
constant `1` has positive `L²` norm and strictly violates the spectral-gap bound. -/
theorem sphereHeatSemigroup_two_const_sharp_witness {ε₀ t : ℝ} (hε : 0 < ε₀) (ht : 0 < t) :
    let y₁ := ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) ℝ
      (1 : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ))
    0 < ‖y₁‖ ∧ ∫ x, y₁ x ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = 1 ∧
      Real.exp (-ε₀ * (2 : ℝ) * t) * ‖y₁‖ <
        ‖sphereHeatSemigroup 2 ε₀ t hε.le ht.le y₁‖ := by
  intro y₁
  have hsq : ‖y₁‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, ContinuousMap.inner_toLp]; simp [probReal_univ]
  have hnorm : ‖y₁‖ = 1 := by nlinarith [norm_nonneg y₁, hsq]
  have hint : ∫ x, y₁ x ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = 1 := by
    rw [integral_congr_ae ((1 : C(_, ℝ)).coeFn_toLp (p := 2) (𝕜 := ℝ) _)]; simp [probReal_univ]
  refine ⟨by linarith, hint, ?_⟩
  rw [sphereHeatSemigroup_one, hnorm, mul_one, Real.exp_lt_one_iff]; nlinarith

/-- **Non-invariant measure witness on `S²`**: the Dirac point mass `δ_{e₀}` at the north pole
`e₀` integrates `Δ_{S²} x₀` to `-2 ≠ 0` and differs from `uniformSphereMeasure`. -/
theorem not_integral_laplaceBeltrami_dirac_sphere_two_witness :
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    let Y₀ : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ) :=
      MvPolynomial.sphereEval (X 0 : MvPolynomial (Fin 3) ℝ)
    ∫ x, laplaceBeltrami (𝓡 2) (Y₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) x
        ∂Measure.dirac e₀ = -2 ∧
      Measure.dirac e₀ ≠ uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := by
  intro e₀ Y₀
  have hcont : Continuous fun x ↦ laplaceBeltrami (𝓡 2) (Y₀ : _ → ℝ) x := by
    simpa using continuous_smul_laplaceBeltrami_of_mem_sphericalHarmonicSubmodule 1
      sphereEval_X_zero_mem_sphericalHarmonicSubmodule_one
  have hdirac : ∫ x, laplaceBeltrami (𝓡 2) (Y₀ : _ → ℝ) x ∂Measure.dirac e₀ = -2 := by
    rw [integral_dirac' _ e₀ hcont.stronglyMeasurable,
      MvPolynomial.laplaceBeltrami_sphereEval_X_zero_fin_three e₀]
    simp [MvPolynomial.sphereEval_apply, e₀]
  refine ⟨hdirac, fun heq ↦ ?_⟩
  have h0 := integral_laplaceBeltrami_uniformSphereMeasure_eq_zero (d := 2)
    ((MvPolynomial.contMDiff_sphereEval (X 0 : MvPolynomial (Fin 3) ℝ)).of_le (by simp))
  change ∫ x, laplaceBeltrami (𝓡 2) (Y₀ : _ → ℝ) x ∂uniformSphereMeasure _ = 0 at h0
  rw [← heq, hdirac] at h0; norm_num at h0

/-- **Negative martingale-problem witness on `S²`**: the constant-in-time process `X_t(w) = w`
under the Dirac law `δ_{e₀}` fails to solve the `Δ_{S²}` martingale problem on `{x₀}`. -/
theorem not_isMartingaleProblemSolution_const_dirac_sphere_two_witness :
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    let Y₀ : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ) :=
      MvPolynomial.sphereEval (X 0 : MvPolynomial (Fin 3) ℝ)
    let mS : MeasurableSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := inferInstance
    let ℱ : Filtration ℝ≥0 mS := ⟨fun _ ↦ mS, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    ¬ ProbabilityTheory.IsMartingaleProblemSolution
      (fun f p ↦ (1 : ℝ) * laplaceBeltrami (𝓡 2) f p)
      {(Y₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ)} ℱ (fun _ w ↦ w)
      (Measure.dirac e₀) := by
  intro e₀ Y₀ mS ℱ hsol
  have hint_zero := hsol.integral_dynkinProcess_eq_zero (mem_singleton (Y₀ : _ → ℝ)) 1
  have hdyn : ∀ w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ProbabilityTheory.dynkinProcess
        (fun f p ↦ (1 : ℝ) * laplaceBeltrami (𝓡 2) f p) (fun _ x ↦ x) (Y₀ : _ → ℝ) 1 w =
      2 * Y₀ w := fun w ↦ by
    rw [ProbabilityTheory.dynkinProcess_apply]; dsimp only [Y₀]
    simp_rw [one_mul, MvPolynomial.laplaceBeltrami_sphereEval_X_zero_fin_three]; simp
  simp_rw [hdyn] at hint_zero
  rw [integral_dirac' (fun w ↦ 2 * Y₀ w) e₀
    (continuous_const.mul Y₀.continuous).stronglyMeasurable] at hint_zero
  have heval : Y₀ e₀ = 1 := by simp [Y₀, MvPolynomial.sphereEval_apply, e₀]
  rw [heval] at hint_zero; norm_num at hint_zero

end SphereTwoWitnesses

end Manifold
