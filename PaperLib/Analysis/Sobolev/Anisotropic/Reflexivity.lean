module

public import PaperLib.Analysis.Sobolev.Anisotropic.Basic
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Topology.MetricSpace.Antilipschitz

import PaperLib.Analysis.BanachLocalTheory.ThreeSpaceReflexivity
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Reflexivity and Weak Compactness of Anisotropic Sobolev Spaces

This module proves reflexivity, weak compactness, weak sequential compactness, and
weak-convergence transfer properties for the zero-boundary anisotropic Sobolev space
`AnisotropicSobolev.W1p0Aniso` under standard Lean axioms.

On any open set `Omega ⊆ EuclideanSpace ℝ (Fin N)` of finite Lebesgue measure (in particular, any
bounded open set) with vector exponent `p : Fin N → ℝ` satisfying `∀ j, 1 < p j`, the space
`W1p0Aniso Omega p` is reflexive:
* In positive dimension (`[NeZero N]`), the finite-measure `W^{1,1}_0` Poincaré inequality and
  `L^{p j} ↪ L^1` Hölder comparison show that the continuous linear gradient jet map
  `W1p0Aniso.gradientPiL : W1p0Aniso Omega p →L[ℝ] ∀ j : Fin N, L^{p j}(Omega)` is
  antilipschitz, hence injective with closed range. Reflexivity of each `L^{p j}(Omega)`
  (`1 < p j < ∞`) passes through finite products (`Pi.surjective_inclusionInDoubleDual`), closed
  subspaces, and continuous linear equivalences to `W1p0Aniso Omega p`.
* In dimension `N = 0`, `W1p0Aniso Omega p` is finite-dimensional, hence reflexive directly.

Consequently, every norm-bounded subset of `W1p0Aniso Omega p` has weakly compact closure and
every norm-bounded sequence admits a weakly convergent subsequence. Moreover, on bounded domains,
weak convergence in `W1p0Aniso Omega p` transfers to weak convergence of each partial derivative
against Hölder-conjugate test densities and to strong convergence of the underlying values in
`L^1(Omega)` (by Rellich–Kondrachov compactness of `W^{1,1}_0(Omega) ↪ L^1(Omega)`), yielding
subsequences converging weakly in `W1p0Aniso Omega p`, strongly in `L^1(Omega)`, and almost
everywhere on `Omega`.

## Main declarations

* `AnisotropicSobolev.W1p0Aniso.partialDerivLpL`, `AnisotropicSobolev.W1p0Aniso.gradientPiL`:
  continuous linear coordinate weak-derivative maps and gradient jet embedding into
  `∀ j : Fin N, L^{p j}(Omega)`.
* `AnisotropicSobolev.W1p0Aniso.exists_antilipschitzWith_gradientPiL`,
  `AnisotropicSobolev.W1p0Aniso.gradientPiL_injective`,
  `AnisotropicSobolev.W1p0Aniso.isClosed_range_gradientPiL`: antilipschitz bound, injectivity, and
  closed range of `gradientPiL` on finite-measure domains in positive dimension.
* `AnisotropicSobolev.W1p0Aniso.surjective_inclusionInDoubleDual_of_measure_ne_top`,
  `AnisotropicSobolev.W1p0Aniso.surjective_inclusionInDoubleDual`: reflexivity of
  `W1p0Aniso Omega p` when `∀ j, 1 < p j`.
* `AnisotropicSobolev.W1p0Aniso.isCompact_closure_toWeakSpace`,
  `AnisotropicSobolev.W1p0Aniso.exists_subseq_tendsto_toWeakSpace`: weak compactness and weak
  sequential compactness of bounded sets and sequences in `W1p0Aniso Omega p`.
* `AnisotropicSobolev.W1p0Aniso.partialDerivPairing`,
  `AnisotropicSobolev.W1p0Aniso.tendsto_toWeakSpace_partialDerivLp`,
  `AnisotropicSobolev.W1p0Aniso.tendsto_integral_partialDerivLp_mul_of_tendsto_toWeakSpace`,
  `AnisotropicSobolev.W1p0Aniso.tendsto_value_Lp_one_of_tendsto_toWeakSpace`,
  `AnisotropicSobolev.W1p0Aniso.exists_subseq_tendsto_weak_and_value_Lp_and_ae`: weak-convergence
  transfer for partial derivatives, strong `L^1` Rellich–Kondrachov transfer, and joint weak,
  strong-`L^1`, and a.e. subsequence extraction.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Gradient jet operator and reflexivity of `W1p0Aniso` -/

namespace AnisotropicSobolev

open TauCeti

/-- Local coordinatewise `Fact (1 ≤ ENNReal.ofReal (p j))` derived from `Fact (∀ i, 1 ≤ p i)`. -/
local instance instFactOneLeOfRealAniso {N : ℕ} {p : Fin N → ℝ} [Fact (∀ i, 1 ≤ p i)]
    (j : Fin N) : Fact (1 ≤ ENNReal.ofReal (p j)) :=
  aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)

section GradientJet

variable {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]

/-- The `j`-th weak partial derivative on `W1p0Aniso Omega p` as a continuous linear map into
`Lp ℝ (ENNReal.ofReal (p j)) (volume.restrict Omega)`. -/
def W1p0Aniso.partialDerivLpL (j : Fin N) :
    W1p0Aniso Omega p →L[ℝ]
      Lp ℝ (ENNReal.ofReal (p j)) (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ W1p0Aniso.partialDerivLp u j
      map_add' := fun u v ↦ W1p0Aniso.partialDerivLp_add u v j
      map_smul' := fun c u ↦ W1p0Aniso.partialDerivLp_smul c u j }
    1 fun u ↦ by
      rw [one_mul]
      change ‖W1p0Aniso.partialDerivLp u j‖ ≤ ‖u‖
      rw [W1p0Aniso.partialDerivLp_def, ← W1p0Aniso.toW1pAnisoₗᵢ.norm_map u,
        W1p0Aniso.toW1pAnisoₗᵢ_apply]
      exact W1pAniso.norm_partialDerivLp_le u.toW1pAniso j

/-- Definitional unfolding of `W1p0Aniso.partialDerivLpL`. -/
theorem W1p0Aniso.partialDerivLpL_def (j : Fin N) :
    W1p0Aniso.partialDerivLpL (Omega := Omega) (p := p) j =
      LinearMap.mkContinuous
        { toFun := fun u ↦ W1p0Aniso.partialDerivLp u j
          map_add' := fun u v ↦ W1p0Aniso.partialDerivLp_add u v j
          map_smul' := fun c u ↦ W1p0Aniso.partialDerivLp_smul c u j }
        1 fun u ↦ by
          rw [one_mul]
          change ‖W1p0Aniso.partialDerivLp u j‖ ≤ ‖u‖
          rw [W1p0Aniso.partialDerivLp_def, ← W1p0Aniso.toW1pAnisoₗᵢ.norm_map u,
            W1p0Aniso.toW1pAnisoₗᵢ_apply]
          exact W1pAniso.norm_partialDerivLp_le u.toW1pAniso j := by rfl

/-- Evaluation of `W1p0Aniso.partialDerivLpL` at `u` is `W1p0Aniso.partialDerivLp u j`. -/
@[simp, grind =]
theorem W1p0Aniso.partialDerivLpL_apply (j : Fin N) (u : W1p0Aniso Omega p) :
    W1p0Aniso.partialDerivLpL j u = W1p0Aniso.partialDerivLp u j := by rfl

/-- `W1p0Aniso.partialDerivLpL` is a norm contraction. -/
theorem W1p0Aniso.norm_partialDerivLpL_le (j : Fin N) :
    ‖W1p0Aniso.partialDerivLpL (Omega := Omega) (p := p) j‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul, W1p0Aniso.partialDerivLpL_apply, W1p0Aniso.partialDerivLp_def,
      ← W1p0Aniso.toW1pAnisoₗᵢ.norm_map u, W1p0Aniso.toW1pAnisoₗᵢ_apply]
    exact W1pAniso.norm_partialDerivLp_le u.toW1pAniso j

/-- The continuous linear gradient jet map
`W1p0Aniso Omega p →L[ℝ] ∀ j : Fin N, Lp ℝ (ENNReal.ofReal (p j)) (volume.restrict Omega)`. -/
def W1p0Aniso.gradientPiL :
    W1p0Aniso Omega p →L[ℝ]
      ∀ j : Fin N,
        Lp ℝ (ENNReal.ofReal (p j)) (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
  ContinuousLinearMap.pi fun j ↦ W1p0Aniso.partialDerivLpL j

/-- Definitional unfolding of `W1p0Aniso.gradientPiL`. -/
theorem W1p0Aniso.gradientPiL_def :
    W1p0Aniso.gradientPiL (Omega := Omega) (p := p) =
      ContinuousLinearMap.pi fun j ↦ W1p0Aniso.partialDerivLpL j := by rfl

/-- Coordinatewise evaluation of `W1p0Aniso.gradientPiL`. -/
@[simp, grind =]
theorem W1p0Aniso.gradientPiL_apply (u : W1p0Aniso Omega p) (j : Fin N) :
    W1p0Aniso.gradientPiL u j = W1p0Aniso.partialDerivLp u j := by rfl

/-- `W1p0Aniso.gradientPiL` is a norm contraction. -/
theorem W1p0Aniso.norm_gradientPiL_le :
    ‖W1p0Aniso.gradientPiL (Omega := Omega) (p := p)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg u)]
    intro j
    rw [W1p0Aniso.gradientPiL_apply, W1p0Aniso.partialDerivLp_def,
      ← W1p0Aniso.toW1pAnisoₗᵢ.norm_map u, W1p0Aniso.toW1pAnisoₗᵢ_apply]
    exact W1pAniso.norm_partialDerivLp_le u.toW1pAniso j

/-- Euclidean norm of a vector in `EuclideanSpace ℝ (Fin N)` is bounded by the `ℓ^1` sum of its
coordinates. -/
private lemma enorm_euclideanSpace_le_sum {M : ℕ} (v : EuclideanSpace ℝ (Fin M)) :
    ‖v‖ₑ ≤ ∑ j : Fin M, ‖v j‖ₑ := by
  rw [← ofReal_norm]
  have hle : ‖v‖ ≤ ∑ j : Fin M, ‖v j‖ := by
    have hv : v = ∑ j : Fin M, v j • EuclideanSpace.single j (1 : ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    calc ‖v‖ = ‖∑ j : Fin M, v j • EuclideanSpace.single j (1 : ℝ)‖ := by rw [← hv]
      _ ≤ ∑ j : Fin M, ‖v j • EuclideanSpace.single j (1 : ℝ)‖ := norm_sum_le _ _
      _ = ∑ j : Fin M, ‖v j‖ := Finset.sum_congr rfl fun j _ ↦ by
          rw [norm_smul, PiLp.norm_single, norm_one, mul_one]
  calc ENNReal.ofReal ‖v‖ ≤ ENNReal.ofReal (∑ j : Fin M, ‖v j‖) := ENNReal.ofReal_le_ofReal hle
    _ = ∑ j : Fin M, ENNReal.ofReal ‖v j‖ :=
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _
    _ = ∑ j : Fin M, ‖v j‖ₑ := Finset.sum_congr rfl fun _ _ ↦ ofReal_norm _

/-- On a finite-measure open domain, the `L^1` gradient norm of `u` is controlled by the product
norm of `W1p0Aniso.gradientPiL u`. -/
private lemma norm_gradient_le_mul_norm_gradientPiL
    (hOmega : volume (Omega : Set (EuclideanSpace ℝ (Fin N))) ≠ ∞) (u : W1p0Aniso Omega p) :
    ‖W1p.gradient u.toW1pAniso.toW1p1‖ ≤
      (∑ j : Fin N, ((volume (Omega : Set (EuclideanSpace ℝ (Fin N)))) ^ (1 - (p j)⁻¹)).toReal) *
        ‖W1p0Aniso.gradientPiL u‖ := by
  let μ : Measure (EuclideanSpace ℝ (Fin N)) :=
    volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have hμ_univ : μ Set.univ = volume (Omega : Set (EuclideanSpace ℝ (Fin N))) := by simp [μ]
  have hgrad_le : ‖W1p.gradient u.toW1pAniso.toW1p1‖ₑ ≤
      ∑ j : Fin N,
        ‖W1p0Aniso.partialDerivLp u j‖ₑ *
          (volume (Omega : Set (EuclideanSpace ℝ (Fin N)))) ^ (1 - (p j)⁻¹) := by
    calc ‖W1p.gradient u.toW1pAniso.toW1p1‖ₑ
        = eLpNorm (W1p.gradient u.toW1pAniso.toW1p1 : EuclideanSpace ℝ (Fin N) → _) 1 μ :=
          Lp.eNorm_def _
      _ = ∫⁻ x, ‖W1p.gradient u.toW1pAniso.toW1p1 x‖ₑ ∂μ :=
          eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)
      _ ≤ ∫⁻ x, ∑ j : Fin N, ‖anisoPartialDerivFun u.toW1pAniso.toW1p1 j x‖ₑ ∂μ :=
          lintegral_mono fun x ↦ by
            simpa only [anisoPartialDerivFun_def] using
              enorm_euclideanSpace_le_sum (W1p.gradient u.toW1pAniso.toW1p1 x)
      _ = ∑ j : Fin N, ∫⁻ x, ‖anisoPartialDerivFun u.toW1pAniso.toW1p1 j x‖ₑ ∂μ :=
          lintegral_finsetSum' _ fun j _ ↦
            (anisoPartialDerivFun_aestronglyMeasurable u.toW1pAniso.toW1p1 j).eNorm
      _ = ∑ j : Fin N, eLpNorm (anisoPartialDerivFun u.toW1pAniso.toW1p1 j) 1 μ :=
          Finset.sum_congr rfl fun j _ ↦
            (eLpNorm_one_eq_lintegral_eNorm
              (anisoPartialDerivFun_aestronglyMeasurable u.toW1pAniso.toW1p1 j)).symm
      _ ≤ ∑ j : Fin N,
            ‖W1p0Aniso.partialDerivLp u j‖ₑ *
              (volume (Omega : Set (EuclideanSpace ℝ (Fin N)))) ^ (1 - (p j)⁻¹) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hp1 : 1 ≤ p j := Fact.out (p := ∀ i, 1 ≤ p i) j
          have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.one_le_ofReal.mpr hp1)
            (anisoPartialDerivFun_aestronglyMeasurable u.toW1pAniso.toW1p1 j)
          have hcongr : eLpNorm (anisoPartialDerivFun u.toW1pAniso.toW1p1 j)
              (ENNReal.ofReal (p j)) μ = ‖W1p0Aniso.partialDerivLp u j‖ₑ := by
            rw [← eLpNorm_congr_ae (W1p0Aniso.coeFn_partialDerivLp_ae u j), ← Lp.eNorm_def]
          have hexp :
              1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal (p j)).toReal = 1 - (p j)⁻¹ := by
            rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (by linarith), div_one, one_div]
          rw [hcongr, hμ_univ, hexp] at hcmp
          exact hcmp
  have hfin : ∀ j : Fin N,
      ‖W1p0Aniso.partialDerivLp u j‖ₑ *
        (volume (Omega : Set (EuclideanSpace ℝ (Fin N)))) ^ (1 - (p j)⁻¹) ≠ ∞ := fun j ↦ by
    have hp1 : 1 ≤ p j := Fact.out (p := ∀ i, 1 ≤ p i) j
    exact ENNReal.mul_ne_top eNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hp1)) hOmega)
  have hreal := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun j _ ↦ hfin j) hgrad_le
  rw [ENNReal.toReal_sum (fun j _ ↦ hfin j), toReal_eNorm] at hreal
  calc ‖W1p.gradient u.toW1pAniso.toW1p1‖
      ≤ ∑ j : Fin N,
          (‖W1p0Aniso.partialDerivLp u j‖ₑ *
            (volume (Omega : Set (EuclideanSpace ℝ (Fin N)))) ^ (1 - (p j)⁻¹)).toReal := hreal
    _ = ∑ j : Fin N,
          ((volume (Omega : Set (EuclideanSpace ℝ (Fin N)))) ^ (1 - (p j)⁻¹)).toReal *
            ‖W1p0Aniso.partialDerivLp u j‖ :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [ENNReal.toReal_mul, toReal_eNorm, mul_comm]
    _ ≤ ∑ j : Fin N,
          ((volume (Omega : Set (EuclideanSpace ℝ (Fin N)))) ^ (1 - (p j)⁻¹)).toReal *
            ‖W1p0Aniso.gradientPiL u‖ :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (by simpa [W1p0Aniso.gradientPiL_apply] using norm_le_pi_norm (W1p0Aniso.gradientPiL u) j)
          ENNReal.toReal_nonneg
    _ = (∑ j : Fin N,
          ((volume (Omega : Set (EuclideanSpace ℝ (Fin N)))) ^ (1 - (p j)⁻¹)).toReal) *
          ‖W1p0Aniso.gradientPiL u‖ := (Finset.sum_mul _ _ _).symm

/-- On a finite-measure open domain in positive dimension, the gradient jet operator
`W1p0Aniso.gradientPiL` is antilipschitz. -/
theorem W1p0Aniso.exists_antilipschitzWith_gradientPiL [NeZero N]
    (hOmega : volume (Omega : Set (EuclideanSpace ℝ (Fin N))) ≠ ∞) :
    ∃ K : ℝ≥0, AntilipschitzWith K (W1p0Aniso.gradientPiL (Omega := Omega) (p := p)) := by
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have _instNontriv : Nontrivial (EuclideanSpace ℝ (Fin N)) := by
    refine ⟨⟨EuclideanSpace.single ⟨0, hNpos⟩ (1 : ℝ), 0, fun h ↦ ?_⟩⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v ⟨0, hNpos⟩) h
    simp at h0
  let C_P : ℝ≥0∞ :=
    ENNReal.ofReal ((Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ)⁻¹ *
      (volume : Measure (EuclideanSpace ℝ (Fin N))).real (Metric.ball 0 1) ^
        (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ)⁻¹) *
      ((1 - (0 : ℝ)) / ((Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ)⁻¹ - 0)) ^
        (1 - (0 : ℝ))) *
      (volume (Omega : Set (EuclideanSpace ℝ (Fin N)))) ^
        ((Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ)⁻¹ - 0)
  have hfin_pos : (0 : ℝ) < (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ)⁻¹ := by
    rw [finrank_euclideanSpace_fin]; positivity
  have hC_P_ne : C_P ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) hOmega)
  let M : ℝ :=
    (C_P.toReal + 1) *
      (∑ j : Fin N, ((volume (Omega : Set (EuclideanSpace ℝ (Fin N)))) ^ (1 - (p j)⁻¹)).toReal) +
      (N : ℝ)
  have hM_nn : 0 ≤ M := by
    have h1 : 0 ≤ C_P.toReal + 1 := by linarith [ENNReal.toReal_nonneg (a := C_P)]
    have h2 : 0 ≤ ∑ j : Fin N,
        ((volume (Omega : Set (EuclideanSpace ℝ (Fin N)))) ^ (1 - (p j)⁻¹)).toReal :=
      Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    positivity
  refine ⟨M.toNNReal, AntilipschitzWith.of_le_mul_dist fun u v ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, Real.coe_toNNReal M hM_nn]
  generalize u - v = w
  have hw_mem : w.toW1pAniso.toW1p1 ∈ w1p0Submodule volume Omega 1 := by
    rw [← W1p0Aniso.coe_toW1p01]; exact w.toW1p01.2
  have hpoinc_enorm :
      ‖W1p.value w.toW1pAniso.toW1p1‖ₑ ≤ C_P * ‖W1p.gradient w.toW1pAniso.toW1p1‖ₑ := by
    rw [Lp.eNorm_def]
    exact W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient_of_lt
      (mu := volume) (Omega := Omega) (p := (1 : ℝ≥0∞)) (q := (1 : ℝ≥0)) (δ := (0 : ℝ))
      ENNReal.one_ne_top hOmega le_rfl (by simp) hfin_pos hw_mem
  have hpoinc : ‖W1p.value w.toW1pAniso.toW1p1‖ ≤
      C_P.toReal * ‖W1p.gradient w.toW1pAniso.toW1p1‖ := by
    simpa [ENNReal.toReal_mul] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top hC_P_ne eNorm_ne_top) hpoinc_enorm
  have hw1p1 : ‖w.toW1pAniso.toW1p1‖ ≤
      (C_P.toReal + 1) * ‖W1p.gradient w.toW1pAniso.toW1p1‖ := by
    have hjet := W1p.norm_le_norm_value_add_norm_gradient w.toW1pAniso.toW1p1
    linarith
  have hgrad := norm_gradient_le_mul_norm_gradientPiL hOmega w
  have hsum : ∑ j : Fin N, ‖W1p0Aniso.partialDerivLp w j‖ ≤
      (N : ℝ) * ‖W1p0Aniso.gradientPiL w‖ :=
    (Finset.sum_le_sum fun j _ ↦ by
      simpa [W1p0Aniso.gradientPiL_apply] using
        norm_le_pi_norm (W1p0Aniso.gradientPiL w) j).trans_eq (by simp)
  rw [W1p0Aniso.norm_eq]
  have h1 : ‖w.toW1pAniso.toW1p1‖ ≤ (C_P.toReal + 1) *
      ((∑ j : Fin N,
        ((volume (Omega : Set (EuclideanSpace ℝ (Fin N)))) ^ (1 - (p j)⁻¹)).toReal) *
        ‖W1p0Aniso.gradientPiL w‖) :=
    hw1p1.trans (mul_le_mul_of_nonneg_left hgrad (by linarith [ENNReal.toReal_nonneg (a := C_P)]))
  dsimp only [M]
  linarith

/-- Injectivity of `W1p0Aniso.gradientPiL` on a finite-measure open domain in positive dimension.
-/
theorem W1p0Aniso.gradientPiL_injective [NeZero N]
    (hOmega : volume (Omega : Set (EuclideanSpace ℝ (Fin N))) ≠ ∞) :
    Function.Injective (W1p0Aniso.gradientPiL (Omega := Omega) (p := p)) := by
  obtain ⟨_, hK⟩ := W1p0Aniso.exists_antilipschitzWith_gradientPiL (p := p) hOmega
  exact hK.injective

/-- The range of `W1p0Aniso.gradientPiL` is closed on a finite-measure open domain in positive
dimension. -/
theorem W1p0Aniso.isClosed_range_gradientPiL [NeZero N]
    (hOmega : volume (Omega : Set (EuclideanSpace ℝ (Fin N))) ≠ ∞) :
    IsClosed (Set.range (W1p0Aniso.gradientPiL (Omega := Omega) (p := p))) := by
  obtain ⟨_, hK⟩ := W1p0Aniso.exists_antilipschitzWith_gradientPiL (p := p) hOmega
  exact hK.isClosed_range (W1p0Aniso.gradientPiL (Omega := Omega) (p := p)).uniformContinuous

end GradientJet

/-! ### Reflexivity and weak compactness of `W1p0Aniso` -/

section Reflexivity

/-- In dimension `N = 0`, every `Lp ℝ 1 μ` space on `EuclideanSpace ℝ (Fin 0)` is
finite-dimensional. -/
private lemma finiteDimensional_lp_finZero (μ : Measure (EuclideanSpace ℝ (Fin 0))) :
    FiniteDimensional ℝ (Lp ℝ 1 μ) := by
  by_cases hμ : μ {0} = 0
  · have huniv : μ Set.univ = 0 := by
      have h : (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = {0} := by
        ext x; simp [Subsingleton.elim x 0]
      rw [h, hμ]
    have _hsub : Subsingleton (Lp ℝ 1 μ) :=
      ⟨fun f g ↦ Lp.ext (ae_iff.mpr (measure_mono_null (Set.subset_univ _) huniv))⟩
    infer_instance
  · have hae_zero : ∀ {P : EuclideanSpace ℝ (Fin 0) → Prop}, (∀ᵐ x ∂μ, P x) → P 0 := by
      intro P hP
      by_contra hP0
      have hsub : ({0} : Set (EuclideanSpace ℝ (Fin 0))) ⊆ {x | ¬ P x} := fun x hx ↦ by
        rw [Set.mem_singleton_iff] at hx; simpa [hx] using hP0
      rw [ae_iff] at hP
      exact hμ (le_antisymm ((measure_mono hsub).trans_eq hP) bot_le)
    let ev : Lp ℝ 1 μ →ₗ[ℝ] ℝ :=
      { toFun := fun f ↦ (f : EuclideanSpace ℝ (Fin 0) → ℝ) 0
        map_add' := fun f g ↦ hae_zero (Lp.coeFn_add f g)
        map_smul' := fun c f ↦ hae_zero (Lp.coeFn_smul c f) }
    have hev_inj : Function.Injective ev := fun f g hfg ↦
      Lp.ext (Filter.Eventually.of_forall fun x ↦ by
        have hx : x = 0 := Subsingleton.elim x 0; simpa [hx, ev] using hfg)
    exact FiniteDimensional.of_injective ev hev_inj

/-- In dimension `N = 0`, `W1p0Aniso Omega p` is finite-dimensional. -/
private lemma finiteDimensional_w1p0Aniso_finZero (Omega : Opens (EuclideanSpace ℝ (Fin 0)))
    (p : Fin 0 → ℝ) [Fact (∀ j, 1 ≤ p j)] : FiniteDimensional ℝ (W1p0Aniso Omega p) := by
  have _hfd := finiteDimensional_lp_finZero (volume.restrict (Omega : Set _))
  let valLin : W1p0Aniso Omega p →ₗ[ℝ]
      Lp ℝ 1 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 0)))) :=
    { toFun := W1p0Aniso.value
      map_add' := W1p0Aniso.value_add
      map_smul' := W1p0Aniso.value_smul }
  exact FiniteDimensional.of_injective valLin fun _ _ h ↦ W1p0Aniso.ext_value h

variable {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]

/-- **Reflexivity of `W1p0Aniso Omega p` on finite-measure open domains.** When
`volume Omega ≠ ∞` and every directional exponent satisfies `1 < p j`, the canonical evaluation
map into the continuous bidual is surjective. -/
theorem W1p0Aniso.surjective_inclusionInDoubleDual_of_measure_ne_top
    (hOmega : volume (Omega : Set (EuclideanSpace ℝ (Fin N))) ≠ ∞) (hp : ∀ j, 1 < p j) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (W1p0Aniso Omega p)) := by
  cases N with
  | zero =>
    have _hfd := finiteDimensional_w1p0Aniso_finZero Omega p
    exact TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
  | succ n =>
    have hpi : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ
        (∀ j : Fin (n + 1),
          Lp ℝ (ENNReal.ofReal (p j))
            (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))) := by
      refine Pi.surjective_inclusionInDoubleDual fun j ↦ ?_
      have h1lt : (1 : ℝ≥0∞) < ENNReal.ofReal (p j) := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hp j])).mpr (hp j)
      exact MeasureTheory.Lp.surjective_inclusionInDoubleDual h1lt ENNReal.ofReal_ne_top
    have hinj := W1p0Aniso.gradientPiL_injective (p := p) hOmega
    have hclo := W1p0Aniso.isClosed_range_gradientPiL (p := p) hOmega
    let e := (W1p0Aniso.gradientPiL (Omega := Omega) (p := p)).equivRange hinj hclo
    have hrange := Submodule.surjective_inclusionInDoubleDual
      (W1p0Aniso.gradientPiL (Omega := Omega) (p := p)).range
      (by simpa [LinearMap.coe_range] using hclo) hpi
    exact (e.surjective_inclusionInDoubleDual_iff).mpr hrange

/-- **Reflexivity of `W1p0Aniso Omega p` on bounded open domains.** When `Omega` is bounded and
every directional exponent satisfies `1 < p j`, `W1p0Aniso Omega p` is reflexive. -/
theorem W1p0Aniso.surjective_inclusionInDoubleDual
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N)))) (hp : ∀ j, 1 < p j) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (W1p0Aniso Omega p)) :=
  W1p0Aniso.surjective_inclusionInDoubleDual_of_measure_ne_top hOmega.measure_lt_top.ne hp

/-- Every norm-bounded subset of `W1p0Aniso Omega p` has weakly compact closure when
`volume Omega ≠ ∞` and `∀ j, 1 < p j`. -/
theorem W1p0Aniso.isCompact_closure_toWeakSpace_of_measure_ne_top
    (hOmega : volume (Omega : Set (EuclideanSpace ℝ (Fin N))) ≠ ∞) (hp : ∀ j, 1 < p j)
    {s : Set (W1p0Aniso Omega p)} (hs : IsBounded s) :
    IsCompact (closure (toWeakSpace ℝ (W1p0Aniso Omega p) '' s)) :=
  TauCeti.isCompact_closure_toWeakSpace_of_isBounded
    (W1p0Aniso.surjective_inclusionInDoubleDual_of_measure_ne_top hOmega hp) hs

/-- Every norm-bounded subset of `W1p0Aniso Omega p` has weakly compact closure on a bounded open
domain when `∀ j, 1 < p j`. -/
theorem W1p0Aniso.isCompact_closure_toWeakSpace
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N)))) (hp : ∀ j, 1 < p j)
    {s : Set (W1p0Aniso Omega p)} (hs : IsBounded s) :
    IsCompact (closure (toWeakSpace ℝ (W1p0Aniso Omega p) '' s)) :=
  W1p0Aniso.isCompact_closure_toWeakSpace_of_measure_ne_top hOmega.measure_lt_top.ne hp hs

/-- Weak sequential compactness of `W1p0Aniso Omega p` on finite-measure open domains when
`∀ j, 1 < p j`. -/
theorem W1p0Aniso.exists_subseq_tendsto_toWeakSpace_of_measure_ne_top
    (hOmega : volume (Omega : Set (EuclideanSpace ℝ (Fin N))) ≠ ∞) (hp : ∀ j, 1 < p j)
    {u : ℕ → W1p0Aniso Omega p} (hu : IsBounded (Set.range u)) :
    ∃ u₀ : W1p0Aniso Omega p, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (W1p0Aniso Omega p) (u (φ n)))
        atTop (𝓝 (toWeakSpace ℝ (W1p0Aniso Omega p) u₀)) :=
  TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure (𝕜 := ℝ) (E := W1p0Aniso Omega p)
    (W1p0Aniso.isCompact_closure_toWeakSpace_of_measure_ne_top hOmega hp hu)
    (fun n ↦ Set.mem_range_self n)

/-- Weak sequential compactness of `W1p0Aniso Omega p` on bounded open domains when
`∀ j, 1 < p j`: every norm-bounded sequence admits a weakly convergent subsequence. -/
theorem W1p0Aniso.exists_subseq_tendsto_toWeakSpace
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N)))) (hp : ∀ j, 1 < p j)
    {u : ℕ → W1p0Aniso Omega p} (hu : IsBounded (Set.range u)) :
    ∃ u₀ : W1p0Aniso Omega p, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (W1p0Aniso Omega p) (u (φ n)))
        atTop (𝓝 (toWeakSpace ℝ (W1p0Aniso Omega p) u₀)) :=
  W1p0Aniso.exists_subseq_tendsto_toWeakSpace_of_measure_ne_top hOmega.measure_lt_top.ne hp hu

end Reflexivity

/-! ### Weak-convergence transfer and strong `L^1` compactness -/

section WeakTransfer

variable {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]

/-- Continuous linear functional on `W1p0Aniso Omega p` pairing the `j`-th weak partial derivative
against a Hölder-conjugate density `g ∈ L^q(Omega)`. -/
def W1p0Aniso.partialDerivPairing (j : Fin N) {q : ℝ≥0∞} [(ENNReal.ofReal (p j)).HolderConjugate q]
    (g : Lp ℝ q (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))) :
    StrongDual ℝ (W1p0Aniso Omega p) :=
  have _ : Fact (1 ≤ q) := ⟨(ENNReal.HolderConjugate.symm (p := ENNReal.ofReal (p j))).one_le⟩
  (((ContinuousLinearMap.mul ℝ ℝ).lpPairing
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
      (ENNReal.ofReal (p j)) q).flip g).comp (W1p0Aniso.partialDerivLpL j)

/-- Definitional unfolding of `W1p0Aniso.partialDerivPairing`. -/
theorem W1p0Aniso.partialDerivPairing_def (j : Fin N) {q : ℝ≥0∞}
    [(ENNReal.ofReal (p j)).HolderConjugate q]
    (g : Lp ℝ q (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))) :
    W1p0Aniso.partialDerivPairing (p := p) j g =
      (have _ : Fact (1 ≤ q) :=
          ⟨(ENNReal.HolderConjugate.symm (p := ENNReal.ofReal (p j))).one_le⟩
      (((ContinuousLinearMap.mul ℝ ℝ).lpPairing
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
          (ENNReal.ofReal (p j)) q).flip g).comp (W1p0Aniso.partialDerivLpL j)) := by
  rfl

/-- Integral evaluation formula for `W1p0Aniso.partialDerivPairing`. -/
@[simp, grind =]
theorem W1p0Aniso.partialDerivPairing_apply (j : Fin N) {q : ℝ≥0∞}
    [(ENNReal.ofReal (p j)).HolderConjugate q]
    (g : Lp ℝ q (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
    (v : W1p0Aniso Omega p) :
    W1p0Aniso.partialDerivPairing j g v =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))), W1p0Aniso.partialDerivLp v j x * g x := by
  have _ : Fact (1 ≤ q) := ⟨(ENNReal.HolderConjugate.symm (p := ENNReal.ofReal (p j))).one_le⟩
  rw [W1p0Aniso.partialDerivPairing_def]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    W1p0Aniso.partialDerivLpL_apply, ContinuousLinearMap.lpPairing_mul_eq_integral]

/-- Weak convergence in `W1p0Aniso Omega p` implies weak convergence of each directional partial
derivative in `L^{p j}(Omega)`. -/
theorem W1p0Aniso.tendsto_toWeakSpace_partialDerivLp
    {u : ℕ → W1p0Aniso Omega p} {u₀ : W1p0Aniso Omega p}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (W1p0Aniso Omega p) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (W1p0Aniso Omega p) u₀))) (j : Fin N) :
    Tendsto
      (fun n ↦ toWeakSpace ℝ
        (Lp ℝ (ENNReal.ofReal (p j)) (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
        (W1p0Aniso.partialDerivLp (u n) j))
      atTop
      (𝓝 (toWeakSpace ℝ
        (Lp ℝ (ENNReal.ofReal (p j)) (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
        (W1p0Aniso.partialDerivLp u₀ j))) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu ⊢
  intro f
  simpa only [ContinuousLinearMap.comp_apply, W1p0Aniso.partialDerivLpL_apply] using
    hu (f.comp (W1p0Aniso.partialDerivLpL j))

/-- Weak convergence in `W1p0Aniso Omega p` transfers to convergence of directional derivative
integrals tested against any Hölder-conjugate `MemLp` function `g`. -/
theorem W1p0Aniso.tendsto_integral_partialDerivLp_mul_of_tendsto_toWeakSpace
    {u : ℕ → W1p0Aniso Omega p} {u₀ : W1p0Aniso Omega p}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (W1p0Aniso Omega p) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (W1p0Aniso Omega p) u₀)))
    (j : Fin N) {q : ℝ≥0∞} [(ENNReal.ofReal (p j)).HolderConjugate q]
    {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg : MemLp g q (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))) :
    Tendsto
      (fun n ↦ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        W1p0Aniso.partialDerivLp (u n) j x * g x)
      atTop
      (𝓝 (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        W1p0Aniso.partialDerivLp u₀ j x * g x)) := by
  have _ : Fact (1 ≤ q) := ⟨(ENNReal.HolderConjugate.symm (p := ENNReal.ofReal (p j))).one_le⟩
  have hlim := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu)
    (W1p0Aniso.partialDerivPairing j (hg.toLp g))
  have heq : ∀ v : W1p0Aniso Omega p,
      W1p0Aniso.partialDerivPairing j (hg.toLp g) v =
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
          W1p0Aniso.partialDerivLp v j x * g x := fun v ↦ by
    rw [W1p0Aniso.partialDerivPairing_apply]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]
  simpa only [heq] using hlim

/-- On a bounded open domain, weak convergence in `W1p0Aniso Omega p` implies **strong**
convergence of the underlying values in `L^1(Omega)` by Rellich–Kondrachov compactness. -/
theorem W1p0Aniso.tendsto_value_Lp_one_of_tendsto_toWeakSpace
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {u : ℕ → W1p0Aniso Omega p} {u₀ : W1p0Aniso Omega p}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (W1p0Aniso Omega p) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (W1p0Aniso Omega p) u₀))) :
    Tendsto (fun n ↦ W1p0Aniso.value (u n)) atTop (𝓝 (W1p0Aniso.value u₀)) := by
  let T : W1p0Aniso Omega p →L[ℝ]
      Lp ℝ 1 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
    (W1p0.valueL (mu := volume) (Omega := Omega) (p := (1 : ℝ≥0∞))).comp W1p0Aniso.toW1p0One
  have hT_apply : ∀ v : W1p0Aniso Omega p, T v = W1p0Aniso.value v := fun v ↦ by
    simp only [T, ContinuousLinearMap.comp_apply, W1p0Aniso.toW1p0One_apply, W1p0.valueL_apply,
      W1p0Aniso.coe_toW1p01, W1p0Aniso.value_def, W1pAniso.value_def]
  have hT_comp : IsCompactOperator T :=
    (W1p0.isCompactOperator_valueL (mu := volume) (Omega := Omega) (p := (1 : ℝ≥0∞))
      ENNReal.one_ne_top hOmega).comp_clm W1p0Aniso.toW1p0One
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hu.isBounded_range_of_toWeakSpace
  obtain ⟨K, hK, hTK⟩ := hT_comp.image_closedBall_subset_compact (f := T.toLinearMap) R
  have hmem : ∀ᶠ n in atTop, T (u n) ∈ K :=
    Filter.Eventually.of_forall fun n ↦ hTK ⟨u n, by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR _ (Set.mem_range_self n), rfl⟩
  have hweak : Tendsto
      (fun n ↦ toWeakSpace ℝ
        (Lp ℝ 1 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))) (T (u n)))
      atTop
      (𝓝 (toWeakSpace ℝ
        (Lp ℝ 1 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))) (T u₀))) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu ⊢
    intro f
    simpa only [ContinuousLinearMap.comp_apply] using hu (f.comp T)
  simpa only [hT_apply] using
    TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact (𝕜 := ℝ) hK hmem hweak

/-- **Combined weak, strong-`L^1`, and almost-everywhere subsequence extraction.** On a bounded
open domain with `∀ j, 1 < p j`, every norm-bounded sequence in `W1p0Aniso Omega p` admits a
subsequence converging weakly in `W1p0Aniso Omega p`, strongly in `L^1(Omega)`, and almost
everywhere on `Omega`. -/
theorem W1p0Aniso.exists_subseq_tendsto_weak_and_value_Lp_and_ae
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N)))) (hp : ∀ j, 1 < p j)
    {u : ℕ → W1p0Aniso Omega p} (hu : IsBounded (Set.range u)) :
    ∃ u₀ : W1p0Aniso Omega p, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (W1p0Aniso Omega p) (u (φ n)))
        atTop (𝓝 (toWeakSpace ℝ (W1p0Aniso Omega p) u₀)) ∧
      Tendsto (fun n ↦ W1p0Aniso.value (u (φ n))) atTop (𝓝 (W1p0Aniso.value u₀)) ∧
      ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
        Tendsto (fun n ↦ W1p0Aniso.value (u (φ n)) x) atTop (𝓝 (W1p0Aniso.value u₀ x)) := by
  obtain ⟨u₀, ψ, hψ, hweak⟩ := W1p0Aniso.exists_subseq_tendsto_toWeakSpace hOmega hp hu
  have hL1 : Tendsto (fun n ↦ W1p0Aniso.value (u (ψ n))) atTop (𝓝 (W1p0Aniso.value u₀)) :=
    W1p0Aniso.tendsto_value_Lp_one_of_tendsto_toWeakSpace hOmega hweak
  obtain ⟨τ, hτ, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hL1).exists_seq_tendsto_ae
  refine ⟨u₀, ψ ∘ τ, hψ.comp hτ, hweak.comp hτ.tendsto_atTop, hL1.comp hτ.tendsto_atTop, hae⟩

end WeakTransfer

end AnisotropicSobolev
