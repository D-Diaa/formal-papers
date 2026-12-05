/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.ComplexificationSpectrum
public import PaperLib.Analysis.Spectral.AnalyticPerturbation.Resolvent
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Pinned-Eigenvalue Affine Perturbations, Complexification Lifting, and Witnesses

Building on `PaperLib.Analysis.Spectral.AnalyticPerturbation.Resolvent`, this module develops
the exact Neumann-series perturbation and response calculus for pinned-eigenvalue affine operator
families `T₀ + z • D` preserving a continuous linear functional `ℓ`:

* uniform `NontriviallyNormedField` restriction `kerRestrict`, reduced resolvent perturbation
  operator `pinnedPerturbationOp`, canonical eigenvector branch `pinnedEigenvector`, exact
  power-series expansion, `n`-th response derivatives, uniqueness, and observable response;
* complex direct-sum spectral splitting, spectral-gap persistence, and iterate convergence;
* real-Banach lifting via `TauCeti.Complexification` (`complexifyFunctional`,
  `complexificationKerEquiv`, `exists_pinnedAffinePerturbation_real`, and
  `observable_response_pinnedAffinePerturbation_real`);
* concrete `[Nontrivial]` positive (real `2 × 2` affine stochastic-matrix perturbation) and
  negative (non-simple `2 × 2` Jordan block) witnesses.

## Main declarations

* `ContinuousLinearMap.kerRestrict`, `ContinuousLinearMap.pinnedPerturbationOp`,
  `ContinuousLinearMap.pinnedEigenvector`,
  `ContinuousLinearMap.smul_sub_apply_pinnedPerturbationOp`,
  `ContinuousLinearMap.eq_pinnedPerturbationOp_of_ker`: pinned-eigenvalue operator calculus.
* `ContinuousLinearMap.hasFPowerSeriesOnBall_pinnedEigenvector`,
  `ContinuousLinearMap.iteratedDeriv_pinnedEigenvector_zero`,
  `ContinuousLinearMap.deriv_pinnedEigenvector_zero`,
  `ContinuousLinearMap.hasSum_pinnedEigenvector`,
  `ContinuousLinearMap.analyticOnNhd_pinnedEigenvector`,
  `ContinuousLinearMap.apply_pinnedEigenvector_eq_one`,
  `ContinuousLinearMap.affine_apply_pinnedEigenvector`,
  `ContinuousLinearMap.eq_pinnedEigenvector_of_apply_eq`,
  `ContinuousLinearMap.observable_response_pinnedEigenvector`: exact Neumann series, derivatives,
  uniqueness, and observable response.
* `ContinuousLinearMap.spectrum_eq_insert_kerRestrict`,
  `ContinuousLinearMap.pointRieszProjection_eq_smulRight_of_mem_resolventSet_kerRestrict`,
  `ContinuousLinearMap.isSimpleSpectralPole_of_mem_resolventSet_kerRestrict`,
  `ContinuousLinearMap.spectrum_kerRestrict_eq_sdiff`,
  `ContinuousLinearMap.tendsto_pow_apply_of_gelfandRadius_kerRestrict_lt_one`,
  `ContinuousLinearMap.tendsto_pow_apply_of_spectrum_kerRestrict_subset_ball`,
  `ContinuousLinearMap.exists_pinnedAffinePerturbation_complex`,
  `ContinuousLinearMap.exists_pinnedAffinePerturbation_complex_unit`: complex spectral splitting,
  spectral-gap persistence, and iterate convergence.
* `ContinuousLinearMap.complexifyFunctional`, `ContinuousLinearMap.complexificationKerEquiv`,
  `ContinuousLinearMap.spectrum_complexify_kerRestrict`,
  `ContinuousLinearMap.exists_pinnedAffinePerturbation_real`,
  `ContinuousLinearMap.observable_response_pinnedAffinePerturbation_real`: real-Banach lifting
  via `Complexification` and observable response.
* `ContinuousLinearMap.stochasticTwoOp_analyticPerturbation_witness`,
  `ContinuousLinearMap.jordanTwoOp_not_simple_perturbation_witness`: concrete positive and
  negative witnesses.
-/

@[expose] public section

noncomputable section

open Filter Metric Set TauCeti TauCeti.Contour Topology
open scoped ENNReal Interval NNReal Real

namespace ContinuousLinearMap

/-! ### Elementary norm-bound helpers -/

private lemma mul_lt_one_of_lt_inv_add_one {a M : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M)
    (h : a < (M + 1)⁻¹) : a * M < 1 :=
  ((mul_le_mul_of_nonneg_left (by linarith) ha).trans_lt
    (mul_lt_mul_of_pos_right h (by positivity))).trans_eq (inv_mul_cancel₀ (by positivity))

private lemma mul_lt_of_lt_div_add_one {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a < δ / (b + 1)) : a * b < δ :=
  ((mul_le_mul_of_nonneg_left (by linarith) ha).trans_lt
    (mul_lt_mul_of_pos_right h (by positivity))).trans_eq (div_mul_cancel₀ δ (by positivity))

/-! ### Pinned-eigenvalue affine families over any `NontriviallyNormedField 𝕜` -/

section PinnedAffineDefs

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

section KerRestrict
variable (T : E →L[𝕜] E) (ℓ : E →L[𝕜] 𝕜) {μ₀ : 𝕜} (hℓT : ∀ x, ℓ (T x) = μ₀ * ℓ x)

/-- Restriction of a bounded operator `T` to `ker ℓ` when `ℓ ∘ T = μ₀ • ℓ`. -/
def kerRestrict : LinearMap.ker ℓ.toLinearMap →L[𝕜] LinearMap.ker ℓ.toLinearMap :=
  (T.comp (LinearMap.ker ℓ.toLinearMap).subtypeL).codRestrict (LinearMap.ker ℓ.toLinearMap)
    fun x ↦ by change ℓ (T (x : E)) = 0; rw [hℓT, show ℓ (x : E) = 0 from x.2, mul_zero]

/-- Unfolding lemma for `ContinuousLinearMap.kerRestrict`. -/
theorem kerRestrict_def : kerRestrict T ℓ hℓT =
    (T.comp (LinearMap.ker ℓ.toLinearMap).subtypeL).codRestrict (LinearMap.ker ℓ.toLinearMap)
      fun x ↦ by
        change ℓ (T (x : E)) = 0; rw [hℓT, show ℓ (x : E) = 0 from x.2, mul_zero] := rfl

@[simp] theorem coe_kerRestrict_apply (x : LinearMap.ker ℓ.toLinearMap) :
    (kerRestrict T ℓ hℓT x : E) = T (x : E) := rfl

@[simp] theorem coe_kerRestrict_pow_apply (n : ℕ) (x : LinearMap.ker ℓ.toLinearMap) :
    ((kerRestrict T ℓ hℓT ^ n) x : E) = (T ^ n) (x : E) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, coe_kerRestrict_apply, ih]

end KerRestrict

private lemma norm_kerRestrict_add_smul_sub_le {T₀ D : E →L[𝕜] E} {ℓ : E →L[𝕜] 𝕜} {μ₀ z : 𝕜}
    (hℓT₀ : ∀ x, ℓ (T₀ x) = μ₀ * ℓ x) (hℓTz : ∀ x, ℓ ((T₀ + z • D) x) = μ₀ * ℓ x) :
    ‖kerRestrict (T₀ + z • D) ℓ hℓTz - kerRestrict T₀ ℓ hℓT₀‖ ≤ ‖z‖ * ‖D‖ :=
  opNorm_le_bound _ (by positivity) fun x ↦ by
    change ‖(T₀ (x : E) + z • D (x : E)) - T₀ (x : E)‖ ≤ ‖z‖ * ‖D‖ * ‖(x : E)‖
    rw [add_sub_cancel_left, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (D.le_opNorm (x : E)) (norm_nonneg _)

section PinnedOp
variable (T₀ D : E →L[𝕜] E) (ℓ : E →L[𝕜] 𝕜) (μ₀ : 𝕜)
  (hℓT₀ : ∀ x, ℓ (T₀ x) = μ₀ * ℓ x) (hℓD : ∀ x, ℓ (D x) = 0)

/-- The reduced resolvent perturbation operator `R₀ ∘ D : E →L[𝕜] E`. -/
def pinnedPerturbationOp : E →L[𝕜] E :=
  (LinearMap.ker ℓ.toLinearMap).subtypeL.comp
    ((resolvent (kerRestrict T₀ ℓ hℓT₀) μ₀).comp
      (D.codRestrict (LinearMap.ker ℓ.toLinearMap) hℓD))

/-- Unfolding lemma for `ContinuousLinearMap.pinnedPerturbationOp`. -/
theorem pinnedPerturbationOp_def : pinnedPerturbationOp T₀ D ℓ μ₀ hℓT₀ hℓD =
    (LinearMap.ker ℓ.toLinearMap).subtypeL.comp
      ((resolvent (kerRestrict T₀ ℓ hℓT₀) μ₀).comp
        (D.codRestrict (LinearMap.ker ℓ.toLinearMap) hℓD)) := rfl

@[simp] theorem map_pinnedPerturbationOp_eq_zero (x : E) :
    ℓ (pinnedPerturbationOp T₀ D ℓ μ₀ hℓT₀ hℓD x) = 0 :=
  (resolvent (kerRestrict T₀ ℓ hℓT₀) μ₀ (D.codRestrict _ hℓD x)).2

/-- Canonical Neumann-series eigenvector branch `z ↦ (1 - z • K)⁻¹ h₀`. -/
def pinnedEigenvector (h₀ : E) (z : 𝕜) : E :=
  Ring.inverse (1 - z • pinnedPerturbationOp T₀ D ℓ μ₀ hℓT₀ hℓD) h₀

/-- Unfolding lemma for `ContinuousLinearMap.pinnedEigenvector`. -/
theorem pinnedEigenvector_def (h₀ : E) (z : 𝕜) :
    pinnedEigenvector T₀ D ℓ μ₀ hℓT₀ hℓD h₀ z =
      Ring.inverse (1 - z • pinnedPerturbationOp T₀ D ℓ μ₀ hℓT₀ hℓD) h₀ := rfl

@[simp] theorem pinnedEigenvector_zero (h₀ : E) :
    pinnedEigenvector T₀ D ℓ μ₀ hℓT₀ hℓD h₀ 0 = h₀ := by
  simp [pinnedEigenvector_def]

end PinnedOp

/-- Characterizing identity `(μ₀ • 1 - T₀) (K x) = D x`. -/
theorem smul_sub_apply_pinnedPerturbationOp {T₀ D : E →L[𝕜] E} {ℓ : E →L[𝕜] 𝕜} {μ₀ : 𝕜}
    {hℓT₀ : ∀ x, ℓ (T₀ x) = μ₀ * ℓ x} {hℓD : ∀ x, ℓ (D x) = 0}
    (hμ₀ : μ₀ ∈ resolventSet 𝕜 (kerRestrict T₀ ℓ hℓT₀)) (x : E) :
    μ₀ • pinnedPerturbationOp T₀ D ℓ μ₀ hℓT₀ hℓD x -
      T₀ (pinnedPerturbationOp T₀ D ℓ μ₀ hℓT₀ hℓD x) = D x := by
  let S₀ := kerRestrict T₀ ℓ hℓT₀
  have hmul : (algebraMap 𝕜 _ μ₀ - S₀) * resolvent S₀ μ₀ = 1 := Ring.mul_inverse_cancel _ hμ₀
  have h := congrArg (fun f : LinearMap.ker ℓ.toLinearMap →L[𝕜] LinearMap.ker ℓ.toLinearMap ↦
    (f (D.codRestrict (LinearMap.ker ℓ.toLinearMap) hℓD x) : E)) hmul
  exact (by simpa [mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one, pinnedPerturbationOp_def,
    S₀] using h : _ = (D.codRestrict (LinearMap.ker ℓ.toLinearMap) hℓD x : E))

/-- Uniqueness characterization of `pinnedPerturbationOp`. -/
theorem eq_pinnedPerturbationOp_of_ker {T₀ D : E →L[𝕜] E} {ℓ : E →L[𝕜] 𝕜} {μ₀ : 𝕜}
    {hℓT₀ : ∀ x, ℓ (T₀ x) = μ₀ * ℓ x} {hℓD : ∀ x, ℓ (D x) = 0}
    (hμ₀ : μ₀ ∈ resolventSet 𝕜 (kerRestrict T₀ ℓ hℓT₀)) {w y : E}
    (hw : ℓ w = 0) (heq : μ₀ • w - T₀ w = D y) :
    w = pinnedPerturbationOp T₀ D ℓ μ₀ hℓT₀ hℓD y := by
  let S₀ := kerRestrict T₀ ℓ hℓT₀
  have hmul : resolvent S₀ μ₀ * (algebraMap 𝕜 _ μ₀ - S₀) = 1 := Ring.inverse_mul_cancel _ hμ₀
  have hsub : (algebraMap 𝕜 _ μ₀ - S₀) ⟨w, hw⟩ =
      D.codRestrict (LinearMap.ker ℓ.toLinearMap) hℓD y :=
    Subtype.ext <| by change μ₀ • w - T₀ w = D y; exact heq
  have hval := congrArg (fun f : LinearMap.ker ℓ.toLinearMap →L[𝕜] LinearMap.ker ℓ.toLinearMap ↦
    (f ⟨w, hw⟩ : E)) hmul
  rw [mul_apply_eq_comp, hsub] at hval; exact hval.symm

end PinnedAffineDefs

section PinnedAffineNeumann

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E]

section Explicit
variable (T₀ D : E →L[𝕜] E) (ℓ : E →L[𝕜] 𝕜) (μ₀ : 𝕜)
  (hℓT₀ : ∀ x, ℓ (T₀ x) = μ₀ * ℓ x) (hℓD : ∀ x, ℓ (D x) = 0) (h₀ : E)

/-- **Neumann power series for `pinnedEigenvector`.** -/
theorem hasFPowerSeriesOnBall_pinnedEigenvector :
    HasFPowerSeriesOnBall (pinnedEigenvector T₀ D ℓ μ₀ hℓT₀ hℓD h₀)
      (fun n ↦ ContinuousMultilinearMap.mkPiRing 𝕜 (Fin n)
        ((pinnedPerturbationOp T₀ D ℓ μ₀ hℓT₀ hℓD ^ n) h₀))
      0 ‖pinnedPerturbationOp T₀ D ℓ μ₀ hℓT₀ hℓD‖₊⁻¹ := by
  let K := pinnedPerturbationOp T₀ D ℓ μ₀ hℓT₀ hℓD
  refine (show (apply 𝕜 E h₀).compFormalMultilinearSeries
      (fun n ↦ ContinuousMultilinearMap.mkPiRing 𝕜 (Fin n) (K ^ n)) =
      fun n ↦ ContinuousMultilinearMap.mkPiRing 𝕜 (Fin n) ((K ^ n) h₀) by
    funext n; apply ContinuousMultilinearMap.ext; intro m
    change (ContinuousMultilinearMap.mkPiRing 𝕜 (Fin n) (K ^ n) m) h₀ =
      ContinuousMultilinearMap.mkPiRing 𝕜 (Fin n) ((K ^ n) h₀) m
    simp [ContinuousMultilinearMap.mkPiRing_apply]) ▸
    (apply 𝕜 E h₀).comp_hasFPowerSeriesOnBall
      (spectrum.hasFPowerSeriesOnBall_inverse_one_sub_smul 𝕜 K)

/-- Exact `n`-th response derivative `iteratedDeriv n h 0 = n! • (K ^ n) h₀`. -/
theorem iteratedDeriv_pinnedEigenvector_zero (n : ℕ) :
    iteratedDeriv n (pinnedEigenvector T₀ D ℓ μ₀ hℓT₀ hℓD h₀) 0 =
      (n.factorial : 𝕜) • ((pinnedPerturbationOp T₀ D ℓ μ₀ hℓT₀ hℓD ^ n) h₀) := by
  have hps := hasFPowerSeriesOnBall_pinnedEigenvector T₀ D ℓ μ₀ hℓT₀ hℓD h₀
  rw [iteratedDeriv_eq_iteratedFDeriv, hps.iteratedFDeriv_eq_sum_of_completeSpace]
  simp [ContinuousMultilinearMap.mkPiRing_apply, Fintype.card_perm, Nat.cast_smul_eq_nsmul]

/-- Exact first-order response derivative `deriv h 0 = K h₀`. -/
theorem deriv_pinnedEigenvector_zero :
    deriv (pinnedEigenvector T₀ D ℓ μ₀ hℓT₀ hℓD h₀) 0 =
      pinnedPerturbationOp T₀ D ℓ μ₀ hℓT₀ hℓD h₀ := by
  rw [← iteratedDeriv_one, iteratedDeriv_pinnedEigenvector_zero]; simp

end Explicit

section Implicit
variable {T₀ D : E →L[𝕜] E} {ℓ : E →L[𝕜] 𝕜} {μ₀ : 𝕜}
  {hℓT₀ : ∀ x, ℓ (T₀ x) = μ₀ * ℓ x} {hℓD : ∀ x, ℓ (D x) = 0}

/-- Explicit Neumann series summation for `pinnedEigenvector` whenever `‖z‖ * ‖K‖ < 1`. -/
theorem hasSum_pinnedEigenvector (h₀ : E) {z : 𝕜}
    (hz : ‖z‖ * ‖pinnedPerturbationOp T₀ D ℓ μ₀ hℓT₀ hℓD‖ < 1) :
    HasSum (fun n : ℕ ↦ z ^ n • ((pinnedPerturbationOp T₀ D ℓ μ₀ hℓT₀ hℓD ^ n) h₀))
      (pinnedEigenvector T₀ D ℓ μ₀ hℓT₀ hℓD h₀ z) := by
  simpa only [pinnedEigenvector_def, apply_apply, smul_pow, smul_apply] using
    (apply 𝕜 E h₀).hasSum (hasSum_geom_series_inverse
      (z • pinnedPerturbationOp T₀ D ℓ μ₀ hℓT₀ hℓD) (by rwa [norm_smul]))

/-- Analyticity of `pinnedEigenvector` on `Metric.ball 0 ε₀` whenever `ε₀ * ‖K‖ ≤ 1`. -/
theorem analyticOnNhd_pinnedEigenvector (h₀ : E) {ε₀ : ℝ}
    (hε₀ : ε₀ * ‖pinnedPerturbationOp T₀ D ℓ μ₀ hℓT₀ hℓD‖ ≤ 1) :
    AnalyticOnNhd 𝕜 (pinnedEigenvector T₀ D ℓ μ₀ hℓT₀ hℓD h₀) (Metric.ball 0 ε₀) := by
  let K := pinnedPerturbationOp T₀ D ℓ μ₀ hℓT₀ hℓD
  refine (hasFPowerSeriesOnBall_pinnedEigenvector T₀ D ℓ μ₀ hℓT₀ hℓD h₀).analyticOnNhd.mono
    fun z hz ↦ ?_
  rw [Metric.mem_ball, dist_zero_right] at hz; rw [Metric.mem_eball, edist_zero_right]
  by_cases hK : ‖K‖₊ = 0
  · rw [hK, ENNReal.coe_zero, ENNReal.inv_zero]; exact eNorm_lt_top
  · rw [eNorm_eq_nnNorm, ← ENNReal.coe_inv hK, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe,
      NNReal.coe_inv, coe_nnNorm, coe_nnNorm]
    have hKpos : 0 < ‖K‖ :=
      by rw [← coe_nnNorm]; exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK)
    exact hz.trans_le (((le_div_iff₀ hKpos).mpr hε₀).trans_eq (one_div ‖K‖))

/-- Normalization `ℓ (h z) = 1` for every `z` with `‖z‖ * ‖K‖ < 1`. -/
theorem apply_pinnedEigenvector_eq_one {h₀ : E} (hℓh₀ : ℓ h₀ = 1) {z : 𝕜}
    (hz : ‖z‖ * ‖pinnedPerturbationOp T₀ D ℓ μ₀ hℓT₀ hℓD‖ < 1) :
    ℓ (pinnedEigenvector T₀ D ℓ μ₀ hℓT₀ hℓD h₀ z) = 1 := by
  let K := pinnedPerturbationOp T₀ D ℓ μ₀ hℓT₀ hℓD
  have hu : IsUnit (1 - z • K) := isUnit_one_sub_of_norm_lt_one (by rwa [norm_smul])
  have heq : (1 - z • K) (pinnedEigenvector T₀ D ℓ μ₀ hℓT₀ hℓD h₀ z) = h₀ := by
    simpa [pinnedEigenvector_def, mul_apply_eq_comp] using
      congrArg (fun f : E →L[𝕜] E ↦ f h₀) (Ring.mul_inverse_cancel _ hu)
  simpa only [sub_apply, one_apply_eq_self, smul_apply, map_sub, map_smul, smul_eq_mul,
    K, map_pinnedPerturbationOp_eq_zero, mul_zero, sub_zero, hℓh₀] using congrArg ℓ heq

/-- Eigenvalue equation `(T₀ + z • D) (h z) = μ₀ • h z` when `‖z‖ * ‖K‖ < 1`. -/
theorem affine_apply_pinnedEigenvector {h₀ : E} (hT₀h₀ : T₀ h₀ = μ₀ • h₀)
    (hμ₀ : μ₀ ∈ resolventSet 𝕜 (kerRestrict T₀ ℓ hℓT₀)) {z : 𝕜}
    (hz : ‖z‖ * ‖pinnedPerturbationOp T₀ D ℓ μ₀ hℓT₀ hℓD‖ < 1) :
    (T₀ + z • D) (pinnedEigenvector T₀ D ℓ μ₀ hℓT₀ hℓD h₀ z) =
      μ₀ • pinnedEigenvector T₀ D ℓ μ₀ hℓT₀ hℓD h₀ z := by
  let K := pinnedPerturbationOp T₀ D ℓ μ₀ hℓT₀ hℓD
  let hz_vec := pinnedEigenvector T₀ D ℓ μ₀ hℓT₀ hℓD h₀ z
  have hu : IsUnit (1 - z • K) := isUnit_one_sub_of_norm_lt_one (by rwa [norm_smul])
  have heq : hz_vec - z • K hz_vec = h₀ := by
    simpa [hz_vec, pinnedEigenvector_def, mul_apply_eq_comp] using
      congrArg (fun f : E →L[𝕜] E ↦ f h₀) (Ring.mul_inverse_cancel _ hu)
  have h1 : μ₀ • (hz_vec - h₀) - T₀ (hz_vec - h₀) = z • D hz_vec := by
    rw [sub_eq_iff_eq_add'.mpr (sub_eq_iff_eq_add.mp heq), smul_comm μ₀ z, map_smul,
      ← smul_sub, smul_sub_apply_pinnedPerturbationOp hμ₀ hz_vec]
  rw [smul_sub, map_sub, hT₀h₀, sub_sub_sub_cancel_right] at h1
  change T₀ hz_vec + z • D hz_vec = μ₀ • hz_vec; rw [← h1]; abel

/-- Uniqueness of the normalized eigenvector `h z` for `T₀ + z • D`. -/
theorem eq_pinnedEigenvector_of_apply_eq {h₀ : E} (hℓh₀ : ℓ h₀ = 1)
    (hT₀h₀ : T₀ h₀ = μ₀ • h₀) (hμ₀ : μ₀ ∈ resolventSet 𝕜 (kerRestrict T₀ ℓ hℓT₀)) {z : 𝕜}
    (hz : ‖z‖ * ‖pinnedPerturbationOp T₀ D ℓ μ₀ hℓT₀ hℓD‖ < 1) {v : E}
    (hv_eig : (T₀ + z • D) v = μ₀ • v) (hv_norm : ℓ v = 1) :
    v = pinnedEigenvector T₀ D ℓ μ₀ hℓT₀ hℓD h₀ z := by
  let K := pinnedPerturbationOp T₀ D ℓ μ₀ hℓT₀ hℓD
  have hKeq : v - h₀ = z • K v := by
    simpa [map_smul] using eq_pinnedPerturbationOp_of_ker hμ₀ (w := v - h₀) (y := z • v)
      (by rw [map_sub, hv_norm, hℓh₀, sub_self]) (by
        rw [smul_sub, map_sub, hT₀h₀, map_smul, sub_sub_sub_cancel_right, ← hv_eig]
        change T₀ v + z • D v - T₀ v = z • D v; abel)
  have h1zK : (1 - z • K) v = h₀ := by change v - z • K v = h₀; rw [← hKeq]; abel
  have hu : IsUnit (1 - z • K) := isUnit_one_sub_of_norm_lt_one (by rwa [norm_smul])
  simpa only [pinnedEigenvector_def, mul_apply_eq_comp, h1zK, one_apply_eq_self] using
    (congrArg (fun f : E →L[𝕜] E ↦ f v) (Ring.inverse_mul_cancel _ hu)).symm

/-- **Observable response for pinned-eigenvalue affine perturbations.** -/
theorem observable_response_pinnedEigenvector {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] (h₀ : E) {ε₀ : ℝ}
    (hε₀ : ε₀ * ‖pinnedPerturbationOp T₀ D ℓ μ₀ hℓT₀ hℓD‖ ≤ 1) (Φ : E →L[𝕜] F) :
    AnalyticOnNhd 𝕜 (fun z ↦ Φ (pinnedEigenvector T₀ D ℓ μ₀ hℓT₀ hℓD h₀ z)) (Metric.ball 0 ε₀) ∧
      deriv (fun z ↦ Φ (pinnedEigenvector T₀ D ℓ μ₀ hℓT₀ hℓD h₀ z)) 0 =
        Φ (pinnedPerturbationOp T₀ D ℓ μ₀ hℓT₀ hℓD h₀) ∧
      ∀ n : ℕ, iteratedDeriv n (fun z ↦ Φ (pinnedEigenvector T₀ D ℓ μ₀ hℓT₀ hℓD h₀ z)) 0 =
        (n.factorial : 𝕜) • Φ ((pinnedPerturbationOp T₀ D ℓ μ₀ hℓT₀ hℓD ^ n) h₀) := by
  have hps := hasFPowerSeriesOnBall_pinnedEigenvector T₀ D ℓ μ₀ hℓT₀ hℓD h₀
  have hiter : ∀ n : ℕ,
      iteratedDeriv n (fun z ↦ Φ (pinnedEigenvector T₀ D ℓ μ₀ hℓT₀ hℓD h₀ z)) 0 =
        (n.factorial : 𝕜) • Φ ((pinnedPerturbationOp T₀ D ℓ μ₀ hℓT₀ hℓD ^ n) h₀) := fun n ↦ by
    change iteratedDeriv n (Φ ∘ pinnedEigenvector T₀ D ℓ μ₀ hℓT₀ hℓD h₀) 0 = _
    rw [iteratedDeriv_eq_iteratedFDeriv,
      Φ.iteratedFDeriv_comp_left hps.analyticAt.contDiffAt le_rfl,
      compContinuousMultilinearMap_coe, Function.comp_apply,
      ← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_pinnedEigenvector_zero, map_smul]
  refine ⟨Φ.comp_analyticOnNhd (analyticOnNhd_pinnedEigenvector h₀ hε₀), ?_, hiter⟩
  rw [← iteratedDeriv_one, hiter 1]; simp

end Implicit

end PinnedAffineNeumann

/-! ### Complex spectral splitting, spectral-gap persistence, and iterate convergence -/

section ComplexPinnedSplitting

private lemma resolventSet_subset_conj {M N : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    [NormedAddCommGroup N] [NormedSpace ℂ N] (e : M ≃L[ℂ] N)
    {A : M →L[ℂ] M} {B : N →L[ℂ] N} (hconj : ∀ x, e (A x) = B (e x)) :
    resolventSet ℂ A ⊆ resolventSet ℂ B := fun z ⟨u, hu⟩ ↦ by
  have hAB : ∀ x, e ((algebraMap ℂ _ z - A) x) = (algebraMap ℂ _ z - B) (e x) := fun _ ↦ by
    simp [Algebra.algebraMap_eq_smul_one, map_sub, map_smul, hconj]
  have hBA : ∀ y, e.symm ((algebraMap ℂ _ z - B) y) = (algebraMap ℂ _ z - A) (e.symm y) :=
    fun _ ↦ e.injective (by rw [e.apply_symm_apply, hAB, e.apply_symm_apply])
  refine ⟨⟨algebraMap ℂ _ z - B, e.toContinuousLinearMap.comp
    (((u⁻¹ : (M →L[ℂ] M)ˣ) : M →L[ℂ] M).comp e.symm.toContinuousLinearMap), ?_, ?_⟩, rfl⟩
  · ext y
    change (algebraMap ℂ _ z - B) (e (((u⁻¹ : (M →L[ℂ] M)ˣ) : M →L[ℂ] M) (e.symm y))) = y
    rw [← hAB, ← hu, ← mul_apply_eq_comp, u.mul_inv, one_apply_eq_self, e.apply_symm_apply]
  · ext y
    change e (((u⁻¹ : (M →L[ℂ] M)ˣ) : M →L[ℂ] M) (e.symm ((algebraMap ℂ _ z - B) y))) = y
    rw [hBA, ← hu, ← mul_apply_eq_comp, u.inv_mul, one_apply_eq_self, e.apply_symm_apply]

private lemma spectrum_conj_eq {M N : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    [NormedAddCommGroup N] [NormedSpace ℂ N] (e : M ≃L[ℂ] N)
    {A : M →L[ℂ] M} {B : N →L[ℂ] N} (hconj : ∀ x, e (A x) = B (e x)) :
    spectrum ℂ A = spectrum ℂ B := by
  have hconj' : ∀ y, e.symm (B y) = A (e.symm y) :=
    fun _ ↦ e.injective (by rw [e.apply_symm_apply, hconj, e.apply_symm_apply])
  ext z; simp only [spectrum.mem_iff, not_iff_not]
  exact ⟨fun h ↦ resolventSet_subset_conj e hconj h,
    fun h ↦ resolventSet_subset_conj e.symm hconj' h⟩

private def kerProj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ℓ : E →L[ℂ] ℂ) {h : E} (hℓh : ℓ h = 1) : E →L[ℂ] LinearMap.ker ℓ.toLinearMap :=
  (1 - ℓ.smulRight h).codRestrict _ fun y ↦ by
    change ℓ (y - ℓ y • h) = 0; rw [map_sub, map_smul, smul_eq_mul, hℓh, mul_one, sub_self]

private lemma functional_resolvent_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : E →L[ℂ] E} {ℓ : E →L[ℂ] ℂ} {μ₀ s : ℂ} (hℓT : ∀ x, ℓ (T x) = μ₀ * ℓ x)
    (hsR : s ∈ resolventSet ℂ T) (x : E) : (s - μ₀) * ℓ (resolvent T s x) = ℓ x := by
  have hℓ := congrArg ℓ (show (algebraMap ℂ (E →L[ℂ] E) s - T) (resolvent T s x) = x by
    simpa [resolvent, mul_apply_eq_comp] using
      congrArg (fun f : E →L[ℂ] E ↦ f x) (Ring.mul_inverse_cancel _ hsR))
  simpa only [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
    map_sub, map_smul, smul_eq_mul, hℓT, ← sub_mul] using hℓ

private lemma direct_sum_smul_sub_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : E →L[ℂ] E} {ℓ : E →L[ℂ] ℂ} {μ₀ z : ℂ} {h : E}
    (hℓT : ∀ x, ℓ (T x) = μ₀ * ℓ x) (hℓh : ℓ h = 1) (hTh : T h = μ₀ • h)
    (hne : z ≠ μ₀) (hzS : z ∈ resolventSet ℂ (kerRestrict T ℓ hℓT)) (x : E) :
    (algebraMap ℂ (E →L[ℂ] E) z - T) ((z - μ₀)⁻¹ • (ℓ x • h) +
      (resolvent (kerRestrict T ℓ hℓT) z (kerProj ℓ hℓh x) : E)) = x := by
  let S := kerRestrict T ℓ hℓT
  have hmul : (algebraMap ℂ _ z - S) * resolvent S z = 1 := Ring.mul_inverse_cancel _ hzS
  have hRS : z • (resolvent S z (kerProj ℓ hℓh x) : E) -
      T (resolvent S z (kerProj ℓ hℓh x) : E) = x - ℓ x • h := by
    simpa [mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one, kerProj, S] using
      congrArg (fun f : LinearMap.ker ℓ.toLinearMap →L[ℂ] LinearMap.ker ℓ.toLinearMap ↦
        (f (kerProj ℓ hℓh x) : E)) hmul
  have hterm : (z * (z - μ₀)⁻¹ * ℓ x) • h - ((z - μ₀)⁻¹ * ℓ x * μ₀) • h = ℓ x • h := by
    rw [← sub_smul]; congr 1; field_simp [sub_ne_zero.mpr hne]
  change z • ((z - μ₀)⁻¹ • (ℓ x • h) + (resolvent S z (kerProj ℓ hℓh x) : E)) -
      T ((z - μ₀)⁻¹ • (ℓ x • h) + (resolvent S z (kerProj ℓ hℓh x) : E)) = x
  rw [smul_add, map_add, map_smul, map_smul, hTh, smul_smul, smul_smul, smul_smul, smul_smul]
  calc (z * (z - μ₀)⁻¹ * ℓ x) • h + z • (resolvent S z (kerProj ℓ hℓh x) : E) -
        (((z - μ₀)⁻¹ * ℓ x * μ₀) • h + T (resolvent S z (kerProj ℓ hℓh x) : E))
      = ((z * (z - μ₀)⁻¹ * ℓ x) • h - ((z - μ₀)⁻¹ * ℓ x * μ₀) • h) +
          (z • (resolvent S z (kerProj ℓ hℓh x) : E) -
            T (resolvent S z (kerProj ℓ hℓh x) : E)) := by abel
    _ = x := by rw [hterm, hRS]; abel

/-- **Direct-sum spectrum splitting:**
`spectrum ℂ T = insert μ₀ (spectrum ℂ (kerRestrict T ℓ hℓT))`. -/
theorem spectrum_eq_insert_kerRestrict {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : E →L[ℂ] E} {ℓ : E →L[ℂ] ℂ} {μ₀ : ℂ} {h : E}
    (hℓT : ∀ x, ℓ (T x) = μ₀ * ℓ x) (hℓh : ℓ h = 1) (hTh : T h = μ₀ • h) :
    spectrum ℂ T = insert μ₀ (spectrum ℂ (kerRestrict T ℓ hℓT)) := by
  let S := kerRestrict T ℓ hℓT; let N := LinearMap.ker ℓ.toLinearMap
  have hh_ne : h ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hℓh; exact zero_ne_one hℓh
  ext z
  rw [Set.mem_insert_iff, spectrum.mem_iff, spectrum.mem_iff, ← not_iff_not, not_or, not_not,
    not_not]
  refine ⟨fun hz ↦ ?_, fun ⟨hne, hzS⟩ ↦ ?_⟩
  · have hne : z ≠ μ₀ := fun heq ↦ hh_ne <| by
      have h0 : (algebraMap ℂ (E →L[ℂ] E) z - T) h = 0 := by
        rw [heq, Algebra.algebraMap_eq_smul_one]; simp [hTh]
      simpa only [mul_apply_eq_comp, h0, map_zero, one_apply_eq_self] using
        (congrArg (fun f : E →L[ℂ] E ↦ f h) (Ring.inverse_mul_cancel _ hz)).symm
    refine ⟨hne, ⟨⟨algebraMap ℂ (N →L[ℂ] N) z - S,
      ((resolvent T z).comp N.subtypeL).codRestrict N fun y ↦
        (mul_eq_zero.mp ((functional_resolvent_apply hℓT hz y.1).trans y.2)).resolve_left
          (sub_ne_zero.mpr hne), ?_, ?_⟩, rfl⟩⟩
    · ext y; change z • resolvent T z (y : E) - T (resolvent T z (y : E)) = (y : E)
      simpa [resolvent, mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one] using
        congrArg (fun f : E →L[ℂ] E ↦ f (y : E)) (Ring.mul_inverse_cancel _ hz)
    · ext y; change resolvent T z (z • (y : E) - T (y : E)) = (y : E)
      simpa [resolvent, mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one] using
        congrArg (fun f : E →L[ℂ] E ↦ f (y : E)) (Ring.inverse_mul_cancel _ hz)
  · refine ⟨⟨algebraMap ℂ (E →L[ℂ] E) z - T, (z - μ₀)⁻¹ • ℓ.smulRight h +
      N.subtypeL.comp ((resolvent S z).comp (kerProj ℓ hℓh)), ?_, ?_⟩, rfl⟩
    · ext x; exact direct_sum_smul_sub_apply hℓT hℓh hTh hne hzS x
    · ext x
      have hQ : kerProj ℓ hℓh (z • x - T x) = (algebraMap ℂ (N →L[ℂ] N) z - S)
          (kerProj ℓ hℓh x) := Subtype.ext <| by
        change (z • x - T x) - ℓ (z • x - T x) • h = z • (x - ℓ x • h) - T (x - ℓ x • h)
        rw [map_sub, map_smul, smul_eq_mul, hℓT, smul_sub, map_sub, map_smul, hTh, smul_smul,
          smul_smul, sub_smul, mul_comm μ₀ (ℓ x)]; abel
      have hRS_l : resolvent S z (kerProj ℓ hℓh (z • x - T x)) = kerProj ℓ hℓh x := by
        rw [hQ]; simpa only [resolvent, mul_apply_eq_comp, one_apply_eq_self, S] using
          congrArg (fun f : N →L[ℂ] N ↦ f (kerProj ℓ hℓh x)) (Ring.inverse_mul_cancel _ hzS)
      change (z - μ₀)⁻¹ • (ℓ (z • x - T x) • h) +
        (resolvent S z (kerProj ℓ hℓh (z • x - T x)) : E) = x
      rw [hRS_l, map_sub, map_smul, smul_eq_mul, hℓT, ← sub_mul, smul_smul,
        inv_mul_cancel_left₀ (sub_ne_zero.mpr hne)]
      change ℓ x • h + (x - ℓ x • h) = x; abel

private lemma ne_of_mem_trace_circleCycle {μ₀ s : ℂ} {ρ : ℝ} (hρ0 : 0 < ρ)
    (hs : s ∈ Cycle.trace (circleCycle μ₀ ρ)) : s ≠ μ₀ := fun hEq ↦ by
  rw [Cycle.trace_circleCycle, abs_of_pos hρ0, Metric.mem_sphere, hEq, dist_self] at hs; linarith

private lemma inv_two_pi_I_smul_circleCycle_inv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {μ₀ : ℂ} {ρ : ℝ} (hρ0 : 0 < ρ) (v : F) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      Cycle.integral (fun s ↦ (s - μ₀)⁻¹ • v) (circleCycle μ₀ ρ) = v := by
  rw [Cycle.integral_smul_const, Cycle.integral_circleCycle,
    circleIntegral.integral_sub_center_inv μ₀ hρ0.ne', smul_smul,
    inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]), one_smul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- If `μ₀ ∈ resolventSet ℂ (kerRestrict T ℓ hℓT)`, then `μ₀` is an isolated spectral point of
`T` whose canonical point Riesz projection is `ℓ.smulRight h`. -/
theorem pointRieszProjection_eq_smulRight_of_mem_resolventSet_kerRestrict
    {T : E →L[ℂ] E} {ℓ : E →L[ℂ] ℂ} {μ₀ : ℂ} {h : E}
    (hℓT : ∀ x, ℓ (T x) = μ₀ * ℓ x) (hℓh : ℓ h = 1) (hTh : T h = μ₀ • h)
    (hμ₀ : μ₀ ∈ resolventSet ℂ (kerRestrict T ℓ hℓT)) :
    (T.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint μ₀ ∧
      (T.toLinearMap.toPMap ⊤).pointRieszProjection μ₀ = ℓ.smulRight h := by
  let S := kerRestrict T ℓ hℓT; let N := LinearMap.ker ℓ.toLinearMap
  have : CompleteSpace N := ℓ.isClosed_ker.completeSpace_coe
  obtain ⟨r, hr, hball_res⟩ := Metric.isOpen_iff.mp
    ((Set.ext fun s ↦ (mem_resolventSet_toPMap_top_iff S s).symm) ▸
      (S.toLinearMap.toPMap ⊤).isOpen_resolventSet) μ₀ hμ₀
  have hiso_ball : Metric.ball μ₀ r ∩ (T.toLinearMap.toPMap ⊤).spectrum = {μ₀} := by
    rw [spectrum_toPMap_top, spectrum_eq_insert_kerRestrict hℓT hℓh hTh]
    ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hzb, hzs⟩ ↦ hzs.elim id fun hSmem ↦ (hSmem (hball_res hzb)).elim,
      fun h ↦ by subst h; exact ⟨Metric.mem_ball_self hr, Or.inl rfl⟩⟩
  have hiso := LinearPMap.isIsolatedSpectralPoint_iff.mpr ⟨r, hr, hiso_ball⟩
  refine ⟨hiso, ?_⟩
  set ρ := r / 2; have hρ0 : 0 < ρ := half_pos hr; have hρr : ρ < r := half_lt_self hr
  let C : Cycle := circleCycle μ₀ ρ
  have hC := LinearPMap.isSpectralCycle_circleCycle hiso_ball hρ0 hρr
  rw [LinearPMap.pointRieszProjection_eq_rieszProjection hiso hC]; ext x
  rw [LinearPMap.rieszProjection_def,
    LinearPMap.rieszIntegral_apply hC.isIn_resolventSet continuousOn_const x]
  have htr_ball : Cycle.trace C ⊆ Metric.ball μ₀ r := fun s hs ↦ by
    rw [Cycle.trace_circleCycle, abs_of_pos hρ0, Metric.mem_sphere] at hs
    exact Metric.mem_ball.mpr (hs.trans_lt hρr)
  have hdecomp : ∀ s ∈ Cycle.trace C, (1 : ℂ) • (T.toLinearMap.toPMap ⊤).resolvent s x =
      (s - μ₀)⁻¹ • (ℓ x • h) + (resolvent S s (kerProj ℓ hℓh x) : E) := fun s hs ↦ by
    have hsR := (mem_resolventSet_toPMap_top_iff T s).mp (Cycle.isIn_iff.mp hC.isIn_resolventSet hs)
    rw [one_smul, resolvent_toPMap_top T hsR]
    have hinv := congrArg (fun f : E →L[ℂ] E ↦ f ((s - μ₀)⁻¹ • (ℓ x • h) +
      (resolvent S s (kerProj ℓ hℓh x) : E))) (Ring.inverse_mul_cancel _ hsR)
    rwa [mul_apply_eq_comp, one_apply_eq_self, direct_sum_smul_sub_apply hℓT hℓh hTh
      (ne_of_mem_trace_circleCycle hρ0 hs) (hball_res (htr_ball hs)) x] at hinv
  have hdiff_S : DifferentiableOn ℂ (fun s ↦ (resolvent S s (kerProj ℓ hℓh x) : E))
      (Metric.ball μ₀ r) := fun s hs ↦ by
    have hs_p := (mem_resolventSet_toPMap_top_iff S s).mpr (hball_res hs)
    exact ((N.subtypeL.comp (apply ℂ N (kerProj ℓ hℓh x))).analyticAt _ |>.comp
      (((S.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent s hs_p).congr <| by
        filter_upwards [(S.toLinearMap.toPMap ⊤).isOpen_resolventSet.mem_nhds hs_p] with w hw
        exact resolvent_toPMap_top S ((mem_resolventSet_toPMap_top_iff S w).mp hw))
      ).differentiableAt.differentiableWithinAt
  have hcont1 : ContinuousOn (fun s ↦ (s - μ₀)⁻¹ • (ℓ x • h)) (Cycle.trace C) :=
    ((continuousOn_id.sub continuousOn_const).inv₀ fun _ hs ↦
      sub_ne_zero.mpr (ne_of_mem_trace_circleCycle hρ0 hs)).smul continuousOn_const
  have hS_zero : Cycle.integral (fun s ↦ (resolvent S s (kerProj ℓ hℓh x) : E)) C = 0 :=
    Cycle.homologyCauchyTheorem Metric.isOpen_ball (Cycle.isIn_iff.mpr htr_ball) hdiff_S
      (Cycle.isNullHomologous_iff.mpr fun _ hz ↦ Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist
        hρ0.le (hρr.trans_le (not_lt.mp fun hlt ↦ hz (Metric.mem_ball.mpr hlt))))
  rw [Cycle.integral_congr hdecomp, Cycle.integral_add hcont1 (hdiff_S.continuousOn.mono htr_ball),
    hS_zero, add_zero, inv_two_pi_I_smul_circleCycle_inv hρ0]; rfl

/-- If `μ₀ ∈ resolventSet ℂ (kerRestrict T ℓ hℓT)`, then `μ₀` is a simple spectral pole of
`T` of algebraic multiplicity `1` and `spectrum ℂ T \ {μ₀} = spectrum ℂ (kerRestrict T ℓ hℓT)`. -/
theorem isSimpleSpectralPole_of_mem_resolventSet_kerRestrict
    {T : E →L[ℂ] E} {ℓ : E →L[ℂ] ℂ} {μ₀ : ℂ} {h : E}
    (hℓT : ∀ x, ℓ (T x) = μ₀ * ℓ x) (hℓh : ℓ h = 1) (hTh : T h = μ₀ • h)
    (hμ₀ : μ₀ ∈ resolventSet ℂ (kerRestrict T ℓ hℓT)) :
    (T.toLinearMap.toPMap ⊤).IsSimpleSpectralPole μ₀ ∧
      Module.finrank ℂ (LinearMap.range
        ((T.toLinearMap.toPMap ⊤).pointRieszProjection μ₀).toLinearMap) = 1 ∧
      spectrum ℂ T \ {μ₀} = spectrum ℂ (kerRestrict T ℓ hℓT) := by
  obtain ⟨hiso, hP⟩ := pointRieszProjection_eq_smulRight_of_mem_resolventSet_kerRestrict
    hℓT hℓh hTh hμ₀
  have hh_ne : h ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hℓh; exact zero_ne_one hℓh
  have hdim : Module.finrank ℂ (LinearMap.range
      ((T.toLinearMap.toPMap ⊤).pointRieszProjection μ₀).toLinearMap) = 1 := by
    rw [show LinearMap.range ((T.toLinearMap.toPMap ⊤).pointRieszProjection μ₀).toLinearMap =
        Submodule.span ℂ ({h} : Set E) by
      rw [hP]; ext y
      simp only [LinearMap.mem_range, coe_coe, smulRight_apply, Submodule.mem_span_singleton]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨ℓ x, hx⟩, fun ⟨c, hc⟩ ↦
        ⟨c • h, by rw [map_smul, smul_eq_mul, hℓh, mul_one, hc]⟩⟩,
      finrank_span_singleton hh_ne]
  exact ⟨isSimpleSpectralPole_of_finrank_range_pointRieszProjection_eq_one hiso hdim, hdim, by
    rw [spectrum_eq_insert_kerRestrict hℓT hℓh hTh,
      Set.insert_sdiff_self_of_notMem (spectrum.notMem_iff.mpr hμ₀)]⟩

/-- Conversely, if `μ₀` is an isolated algebraically simple eigenvalue of `T`, then
`spectrum ℂ (kerRestrict T ℓ hℓT) = spectrum ℂ T \ {μ₀}`. -/
theorem spectrum_kerRestrict_eq_sdiff {T : E →L[ℂ] E} {ℓ : E →L[ℂ] ℂ} {μ₀ : ℂ} {h : E}
    (hℓT : ∀ x, ℓ (T x) = μ₀ * ℓ x) (hℓh : ℓ h = 1) (hTh : T h = μ₀ • h)
    (hiso : (T.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint μ₀)
    (hdim : Module.finrank ℂ (LinearMap.range
      ((T.toLinearMap.toPMap ⊤).pointRieszProjection μ₀).toLinearMap) = 1) :
    spectrum ℂ (kerRestrict T ℓ hℓT) = spectrum ℂ T \ {μ₀} ∧
      μ₀ ∈ resolventSet ℂ (kerRestrict T ℓ hℓT) := by
  obtain ⟨r, hr, hball⟩ := LinearPMap.isIsolatedSpectralPoint_iff.mp hiso
  set ρ := r / 2; have hρ0 : 0 < ρ := half_pos hr; let C : Cycle := circleCycle μ₀ ρ
  have hC := LinearPMap.isSpectralCycle_circleCycle hball hρ0 (half_lt_self hr)
  let P := (T.toLinearMap.toPMap ⊤).pointRieszProjection μ₀
  have hPC : P = (T.toLinearMap.toPMap ⊤).rieszProjection C :=
    LinearPMap.pointRieszProjection_eq_rieszProjection hiso hC
  have hh_ne : h ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hℓh; exact zero_ne_one hℓh
  have : Module.Finite ℂ (LinearMap.range P.toLinearMap) :=
    Module.finite_of_finrank_pos (hdim ▸ zero_lt_one)
  have hrange_eq : Submodule.span ℂ ({h} : Set E) = LinearMap.range P.toLinearMap :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (LinearPMap.eigenspace_subset_range_pointRieszProjection hiso (x := ⟨h, Submodule.mem_top⟩)
        hTh))) (by rw [finrank_span_singleton hh_ne, hdim])
  have hP_eq : P = ℓ.smulRight h := by
    ext x
    have hx_span : P x ∈ Submodule.span ℂ ({h} : Set E) :=
      hrange_eq.symm ▸ (⟨x, rfl⟩ : P x ∈ LinearMap.range P.toLinearMap)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx_span
    have hℓPx : ℓ (P x) = ℓ x := by
      have hcont : ContinuousOn (fun s ↦ (1 : ℂ) • (T.toLinearMap.toPMap ⊤).resolvent s x)
          (Cycle.trace C) := continuousOn_const.smul <| (apply ℂ E x).continuous.comp_continuousOn
        ((T.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent.continuousOn.mono
          (Cycle.isIn_iff.mp hC.isIn_resolventSet))
      rw [hPC, LinearPMap.rieszProjection_def,
        LinearPMap.rieszIntegral_apply hC.isIn_resolventSet continuousOn_const x, map_smul,
        ← Cycle.integral_comp_comm (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont hγ) ℓ,
        Cycle.integral_congr (g := fun s ↦ (s - μ₀)⁻¹ • ℓ x) (fun s hs ↦ by
          have hsR := (mem_resolventSet_toPMap_top_iff T s).mp
            (Cycle.isIn_iff.mp hC.isIn_resolventSet hs)
          rw [one_smul, resolvent_toPMap_top T hsR]; dsimp only
          rw [smul_eq_mul, ← functional_resolvent_apply hℓT hsR x,
            inv_mul_cancel_left₀ (sub_ne_zero.mpr (ne_of_mem_trace_circleCycle hρ0 hs))])]
      exact inv_two_pi_I_smul_circleCycle_inv hρ0 (ℓ x)
    have h1 := congrArg ℓ hc; rw [map_smul, smul_eq_mul, hℓh, mul_one, hℓPx] at h1
    rw [← hc, h1]; rfl
  let Kker := LinearMap.ker ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap
  have hker_eq : Kker = LinearMap.ker ℓ.toLinearMap := by
    change LinearMap.ker ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap = _
    rw [← hPC, hP_eq]; ext x
    simp only [LinearMap.mem_ker, coe_coe, smulRight_apply, smul_eq_zero]
    exact ⟨fun h ↦ h.resolve_right hh_ne, Or.inl⟩
  let eK : Kker ≃L[ℂ] LinearMap.ker ℓ.toLinearMap :=
    { toFun := fun x ↦ ⟨x.1, hker_eq ▸ x.2⟩, invFun := fun x ↦ ⟨x.1, hker_eq.symm ▸ x.2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  let TN : Kker →L[ℂ] Kker := (T.comp Kker.subtypeL).codRestrict Kker fun x ↦
    (LinearPMap.isInvariant_ker_rieszProjection hC.isIn_resolventSet).apply_mem
      ⟨x.1, Submodule.mem_top⟩ x.2
  have hpmap : TN.toLinearMap.toPMap ⊤ = LinearPMap.spectralPartOnKer hC.isIn_resolventSet := by
    apply LinearPMap.ext
    · ext x; rw [LinearMap.toPMap_domain, LinearPMap.mem_spectralPartOnKer_domain]; simp
    · intro x _ hg; exact Subtype.ext
        (LinearPMap.coe_spectralPartOnKer_apply hC.isIn_resolventSet ⟨x, hg⟩).symm
  have hspec_ker : spectrum ℂ (kerRestrict T ℓ hℓT) = spectrum ℂ T \ {μ₀} := by
    rw [← spectrum_conj_eq eK (A := TN) (B := kerRestrict T ℓ hℓT) (fun _ ↦ rfl),
      ← spectrum_toPMap_top TN, hpmap, LinearPMap.spectrum_spectralPartOnKer hC,
      spectrum_toPMap_top]
  exact ⟨hspec_ker, spectrum.notMem_iff.mp (by rw [hspec_ker]; exact fun hmem ↦ hmem.2 rfl)⟩

private lemma gelfandRadius_lt_one_of_spectrum_subset_ball {M : Type*} [NormedAddCommGroup M]
    [NormedSpace ℂ M] [CompleteSpace M] {S : M →L[ℂ] M} {r : ℝ}
    (hspec : spectrum ℂ S ⊆ Metric.ball 0 r) (hr : r < 1) : gelfandRadius S < 1 := by
  have hsr : spectralRadius ℂ S ≤ ENNReal.ofReal (max r 0) := by
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun z hz ↦ ?_
    have hlt : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hspec hz
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    exact ENNReal.ofReal_le_ofReal (hlt.le.trans (le_max_left r 0))
  rw [spectrum.spectralRadius_eq_gelfandRadius] at hsr
  exact ((ENNReal.ofReal_le_ofReal_iff (le_max_right r 0)).mp hsr).trans_lt (max_lt hr zero_lt_one)

/-- **Iterate convergence under a spectral gap at `1`** over `𝕜 = ℝ` or `ℂ`. -/
theorem tendsto_pow_apply_of_gelfandRadius_kerRestrict_lt_one {𝕜 F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {T : F →L[𝕜] F} {ℓ : F →L[𝕜] 𝕜} {h : F}
    (hℓT : ∀ x, ℓ (T x) = 1 * ℓ x) (hℓh : ℓ h = 1) (hTh : T h = h)
    (hgr : gelfandRadius (kerRestrict T ℓ hℓT) < 1) (x : F) :
    Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (𝓝 (ℓ x • h)) := by
  let S := kerRestrict T ℓ hℓT
  let w : LinearMap.ker ℓ.toLinearMap := ⟨x - ℓ x • h, by
    change ℓ (x - ℓ x • h) = 0; rw [map_sub, map_smul, smul_eq_mul, hℓh, mul_one, sub_self]⟩
  have hpow_h : ∀ n : ℕ, (T ^ n) h = h := fun n ↦ by
    induction n with | zero => simp | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, hTh]
  have hdecomp : ∀ n : ℕ, (T ^ n) x = ℓ x • h + ((S ^ n) w : F) := fun n ↦ by
    conv_lhs => rw [show x = ℓ x • h + (w : F) by dsimp only [w]; abel]
    rw [map_add, map_smul, hpow_h n, coe_kerRestrict_pow_apply]
  obtain ⟨C, _, hbound⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt S
    (by linarith : gelfandRadius S < (gelfandRadius S + 1) / 2)
  have hSn_zero : Tendsto (fun n : ℕ ↦ ((S ^ n) w : F)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ((S ^ n).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (hbound n) (norm_nonneg _)))
      (by simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
        (by linarith [gelfandRadius_nonneg S]) (by linarith)).const_mul C).mul_const ‖w‖)
  simpa [hdecomp] using tendsto_const_nhds.add hSn_zero

/-- **Complex iterate convergence under a spectral-ball gap at `1`.** -/
theorem tendsto_pow_apply_of_spectrum_kerRestrict_subset_ball {T : E →L[ℂ] E} {ℓ : E →L[ℂ] ℂ}
    {h : E} {r : ℝ} (hℓT : ∀ x, ℓ (T x) = 1 * ℓ x) (hℓh : ℓ h = 1) (hTh : T h = h)
    (hspec : spectrum ℂ (kerRestrict T ℓ hℓT) ⊆ Metric.ball 0 r) (hr : r < 1) (x : E) :
    Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (𝓝 (ℓ x • h)) :=
  have : CompleteSpace (LinearMap.ker ℓ.toLinearMap) := ℓ.isClosed_ker.completeSpace_coe
  tendsto_pow_apply_of_gelfandRadius_kerRestrict_lt_one hℓT hℓh hTh
    (gelfandRadius_lt_one_of_spectrum_subset_ball hspec hr) x

/-- **Pinned-eigenvalue affine perturbation theorem (complex Banach space).** -/
theorem exists_pinnedAffinePerturbation_complex {T₀ D : E →L[ℂ] E} {ℓ : E →L[ℂ] ℂ} {μ₀ : ℂ}
    {h₀ : E} {r r' : ℝ}
    (hℓT₀ : ∀ x, ℓ (T₀ x) = μ₀ * ℓ x) (hℓD : ∀ x, ℓ (D x) = 0)
    (hℓh₀ : ℓ h₀ = 1) (hT₀h₀ : T₀ h₀ = μ₀ • h₀)
    (hμ₀ : μ₀ ∈ resolventSet ℂ (kerRestrict T₀ ℓ hℓT₀))
    (hspec : spectrum ℂ T₀ \ {μ₀} ⊆ Metric.ball 0 r) (hrr' : r < r') (hr'μ : r' < ‖μ₀‖) :
    let K := pinnedPerturbationOp T₀ D ℓ μ₀ hℓT₀ hℓD
    let h := pinnedEigenvector T₀ D ℓ μ₀ hℓT₀ hℓD h₀
    ∃ ε₀ > 0,
      AnalyticOnNhd ℂ h (Metric.ball 0 ε₀) ∧ deriv h 0 = K h₀ ∧
      (∀ n : ℕ, iteratedDeriv n h 0 = (n.factorial : ℂ) • ((K ^ n) h₀)) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) ε₀,
        HasSum (fun n : ℕ ↦ z ^ n • ((K ^ n) h₀)) (h z) ∧
        (T₀ + z • D) (h z) = μ₀ • h z ∧ ℓ (h z) = 1 ∧
        (∀ v : E, (T₀ + z • D) v = μ₀ • v → ℓ v = 1 → v = h z) ∧
        ((T₀ + z • D).toLinearMap.toPMap ⊤).IsSimpleSpectralPole μ₀ ∧
        Module.finrank ℂ (LinearMap.range
          (((T₀ + z • D).toLinearMap.toPMap ⊤).pointRieszProjection μ₀).toLinearMap) = 1 ∧
        spectrum ℂ (T₀ + z • D) \ {μ₀} ⊆ Metric.ball 0 r' := by
  intro K h
  have : CompleteSpace (LinearMap.ker ℓ.toLinearMap) := ℓ.isClosed_ker.completeSpace_coe
  obtain ⟨δ, hδ, hstab⟩ := exists_pos_forall_spectrum_subset_ball_of_spectrum_subset_ball
    ((isSimpleSpectralPole_of_mem_resolventSet_kerRestrict hℓT₀ hℓh₀ hT₀h₀ hμ₀).2.2 ▸ hspec)
    hrr'
  let ε₀ : ℝ := min (‖K‖ + 1)⁻¹ (δ / (‖D‖ + 1))
  have hε₀K : ε₀ * ‖K‖ ≤ 1 := (mul_le_mul (min_le_left _ _) (by linarith) (norm_nonneg _)
    (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))
  refine ⟨ε₀, lt_min (inv_pos.mpr (by positivity)) (div_pos hδ (by positivity)),
    analyticOnNhd_pinnedEigenvector h₀ hε₀K,
    deriv_pinnedEigenvector_zero T₀ D ℓ μ₀ hℓT₀ hℓD h₀,
    iteratedDeriv_pinnedEigenvector_zero T₀ D ℓ μ₀ hℓT₀ hℓD h₀, fun z hz ↦ ?_⟩
  have hz_lt : ‖z‖ < ε₀ := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hzK := mul_lt_one_of_lt_inv_add_one (norm_nonneg z) (norm_nonneg K)
    (hz_lt.trans_le (min_le_left _ _))
  have hℓTz : ∀ x, ℓ ((T₀ + z • D) x) = μ₀ * ℓ x := fun x ↦ by simp [hℓT₀, hℓD]
  have hSz_spec := hstab _ ((norm_kerRestrict_add_smul_sub_le hℓT₀ hℓTz).trans_lt
    (mul_lt_of_lt_div_add_one (norm_nonneg z) (norm_nonneg D) (hz_lt.trans_le (min_le_right _ _))))
  have hμ₀_Sz : μ₀ ∈ resolventSet ℂ (kerRestrict (T₀ + z • D) ℓ hℓTz) :=
    spectrum.notMem_iff.mp fun hm ↦ by
      have : ‖μ₀‖ < r' := by simpa [Metric.mem_ball, dist_zero_right] using hSz_spec hm
      linarith
  have hTz_h := affine_apply_pinnedEigenvector hT₀h₀ hμ₀ hzK
  have hℓ_h := apply_pinnedEigenvector_eq_one hℓh₀ hzK
  obtain ⟨hsp, hdim, hsdiff⟩ :=
    isSimpleSpectralPole_of_mem_resolventSet_kerRestrict hℓTz hℓ_h hTz_h hμ₀_Sz
  exact ⟨hasSum_pinnedEigenvector h₀ hzK, hTz_h, hℓ_h,
    fun _ hv1 hv2 ↦ eq_pinnedEigenvector_of_apply_eq hℓh₀ hT₀h₀ hμ₀ hzK hv1 hv2,
    hsp, hdim, hsdiff.symm ▸ hSz_spec⟩

/-- **Unit-eigenvalue complex pinned-eigenvalue perturbation theorem** with iterate convergence. -/
theorem exists_pinnedAffinePerturbation_complex_unit {T₀ D : E →L[ℂ] E} {ℓ : E →L[ℂ] ℂ}
    {h₀ : E} {r r' : ℝ} (hℓT₀ : ∀ x, ℓ (T₀ x) = ℓ x) (hℓD : ∀ x, ℓ (D x) = 0)
    (hℓh₀ : ℓ h₀ = 1) (hT₀h₀ : T₀ h₀ = h₀)
    (hμ₀ : (1 : ℂ) ∈ resolventSet ℂ (kerRestrict T₀ ℓ (μ₀ := (1 : ℂ))
      (fun x ↦ by rw [one_mul, hℓT₀])))
    (hspec : spectrum ℂ T₀ \ {1} ⊆ Metric.ball 0 r) (hrr' : r < r') (hr'1 : r' < 1) :
    let hℓT₀' : ∀ x, ℓ (T₀ x) = (1 : ℂ) * ℓ x := fun x ↦ by rw [one_mul, hℓT₀]
    let K := pinnedPerturbationOp T₀ D ℓ 1 hℓT₀' hℓD
    let h := pinnedEigenvector T₀ D ℓ 1 hℓT₀' hℓD h₀
    ∃ ε₀ > 0,
      AnalyticOnNhd ℂ h (Metric.ball 0 ε₀) ∧ deriv h 0 = K h₀ ∧
      (∀ n : ℕ, iteratedDeriv n h 0 = (n.factorial : ℂ) • ((K ^ n) h₀)) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) ε₀,
        HasSum (fun n : ℕ ↦ z ^ n • ((K ^ n) h₀)) (h z) ∧
        (T₀ + z • D) (h z) = h z ∧ ℓ (h z) = 1 ∧
        (∀ v : E, (T₀ + z • D) v = v → ℓ v = 1 → v = h z) ∧
        ((T₀ + z • D).toLinearMap.toPMap ⊤).IsSimpleSpectralPole 1 ∧
        Module.finrank ℂ (LinearMap.range
          (((T₀ + z • D).toLinearMap.toPMap ⊤).pointRieszProjection 1).toLinearMap) = 1 ∧
        spectrum ℂ (T₀ + z • D) \ {1} ⊆ Metric.ball 0 r' ∧
        ∀ x : E, Tendsto (fun n : ℕ ↦ ((T₀ + z • D) ^ n) x) atTop (𝓝 (ℓ x • h z)) := by
  intro hℓT₀' K h
  obtain ⟨ε₀, hε₀, hana, hderiv, hiter, hmain⟩ := exists_pinnedAffinePerturbation_complex
    (μ₀ := (1 : ℂ)) hℓT₀' hℓD hℓh₀ (by simpa using hT₀h₀) hμ₀ hspec hrr' (by simpa using hr'1)
  refine ⟨ε₀, hε₀, hana, hderiv, hiter, fun z hz ↦ ?_⟩
  obtain ⟨hsum, heig, hnorm, huniq, hsp, hdim, hgap⟩ := hmain z hz
  have hℓTz : ∀ x, ℓ ((T₀ + z • D) x) = (1 : ℂ) * ℓ x := fun x ↦ by simp [hℓT₀, hℓD]
  have heig' : (T₀ + z • D) (h z) = h z := by simpa using heig
  exact ⟨hsum, heig', hnorm, fun v hv1 hv2 ↦ huniq v (by simpa using hv1) hv2, hsp, hdim, hgap,
    fun x ↦ tendsto_pow_apply_of_spectrum_kerRestrict_subset_ball hℓTz hnorm heig'
      ((spectrum_kerRestrict_eq_sdiff hℓTz hnorm heig hsp.isIsolated hdim).1.symm ▸ hgap) hr'1 x⟩

end ComplexPinnedSplitting

/-! ### Real-Banach specialization via `Complexification` -/

section RealComplexification

open Complexification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Complexification of `ℓ : E →L[ℝ] ℝ` to `Complexification E →L[ℂ] ℂ`. -/
def complexifyFunctional (ℓ : E →L[ℝ] ℝ) : Complexification E →L[ℂ] ℂ where
  toFun z := ⟨ℓ z.re, ℓ z.im⟩
  map_add' z w := Complex.ext (ℓ.map_add z.re w.re) (ℓ.map_add z.im w.im)
  map_smul' c z := Complex.ext
    (by simp [Complexification.smul_re, map_sub, map_smul, Complex.mul_re])
    (by simp [Complexification.smul_im, map_add, map_smul, Complex.mul_im]; ring)
  cont := by
    have hre : Continuous (Complexification.re : Complexification E → E) := by
      simpa only [funext (reCLM_apply (X := E))] using (reCLM E).continuous
    have him : Continuous (Complexification.im : Complexification E → E) := by
      simpa only [funext (imCLM_apply (X := E))] using (imCLM E).continuous
    exact Complex.equivRealProdCLM.symm.continuous.comp <|
      (ℓ.continuous.comp hre).prodMk (ℓ.continuous.comp him)

/-- Unfolding lemma for `ContinuousLinearMap.complexifyFunctional`. -/
theorem complexifyFunctional_def (ℓ : E →L[ℝ] ℝ) (z : Complexification E) :
    complexifyFunctional ℓ z = ⟨ℓ z.re, ℓ z.im⟩ := rfl

@[simp] theorem complexifyFunctional_re (ℓ : E →L[ℝ] ℝ) (z : Complexification E) :
    (complexifyFunctional ℓ z).re = ℓ z.re := rfl

@[simp] theorem complexifyFunctional_im (ℓ : E →L[ℝ] ℝ) (z : Complexification E) :
    (complexifyFunctional ℓ z).im = ℓ z.im := rfl

@[simp] theorem complexifyFunctional_ofReal (ℓ : E →L[ℝ] ℝ) (x : E) :
    complexifyFunctional ℓ (ofReal x) = (ℓ x : ℂ) := Complex.ext (by simp) (by simp)

/-- Canonical `ℂ`-linear topological isomorphism `Complexification (ker ℓ) ≃L[ℂ]
ker (complexifyFunctional ℓ)`. -/
def complexificationKerEquiv (ℓ : E →L[ℝ] ℝ) :
    Complexification (LinearMap.ker ℓ.toLinearMap) ≃L[ℂ]
      LinearMap.ker (complexifyFunctional ℓ).toLinearMap where
  toFun w := ⟨⟨w.re.1, w.im.1⟩, Complex.ext w.re.2 w.im.2⟩
  invFun z := ⟨⟨z.1.re, congrArg Complex.re z.2⟩, ⟨z.1.im, congrArg Complex.im z.2⟩⟩
  map_add' _ _ := Subtype.ext (Complexification.ext rfl rfl)
  map_smul' _ _ := Subtype.ext (Complexification.ext (by simp [Complexification.smul_re])
    (by simp [Complexification.smul_im]))
  left_inv _ := Complexification.ext (Subtype.ext rfl) (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Complexification.ext rfl rfl)
  continuous_toFun := by
    let N := LinearMap.ker ℓ.toLinearMap
    have hre : Continuous (Complexification.re : Complexification N → N) := by
      simpa only [funext (reCLM_apply (X := N))] using (reCLM N).continuous
    have him : Continuous (Complexification.im : Complexification N → N) := by
      simpa only [funext (imCLM_apply (X := N))] using (imCLM N).continuous
    exact Continuous.subtype_mk
      ((show (fun w : Complexification N ↦ (⟨w.re.1, w.im.1⟩ : Complexification E)) =
          (equivProd E).symm ∘ fun w ↦ ((w.re : E), (w.im : E)) by
        ext w <;> simp [equivProd_symm_apply]) ▸
      (equivProd E).symm.continuous.comp
        ((continuous_subtype_val.comp hre).prodMk
          (continuous_subtype_val.comp him))) _
  continuous_invFun := by
    let N := LinearMap.ker ℓ.toLinearMap
    let Nℂ := LinearMap.ker (complexifyFunctional ℓ).toLinearMap
    have hre : Continuous (Complexification.re : Complexification E → E) := by
      simpa only [funext (reCLM_apply (X := E))] using (reCLM E).continuous
    have him : Continuous (Complexification.im : Complexification E → E) := by
      simpa only [funext (imCLM_apply (X := E))] using (imCLM E).continuous
    exact (show (fun z : Nℂ ↦ (⟨⟨z.1.re, congrArg Complex.re z.2⟩,
        ⟨z.1.im, congrArg Complex.im z.2⟩⟩ : Complexification N)) =
        (equivProd N).symm ∘ fun z ↦
          (⟨z.1.re, congrArg Complex.re z.2⟩, ⟨z.1.im, congrArg Complex.im z.2⟩) by
      ext z <;> simp [equivProd_symm_apply]) ▸
      (equivProd N).symm.continuous.comp
        (((hre.comp continuous_subtype_val).subtype_mk _).prodMk
          ((him.comp continuous_subtype_val).subtype_mk _))

@[simp] theorem complexificationKerEquiv_apply_val (ℓ : E →L[ℝ] ℝ)
    (w : Complexification (LinearMap.ker ℓ.toLinearMap)) :
    (complexificationKerEquiv ℓ w : Complexification E) = ⟨w.re.1, w.im.1⟩ := rfl

@[simp] theorem complexificationKerEquiv_symm_apply_re (ℓ : E →L[ℝ] ℝ)
    (z : LinearMap.ker (complexifyFunctional ℓ).toLinearMap) :
    (((complexificationKerEquiv ℓ).symm z).re : E) = z.1.re := rfl

@[simp] theorem complexificationKerEquiv_symm_apply_im (ℓ : E →L[ℝ] ℝ)
    (z : LinearMap.ker (complexifyFunctional ℓ).toLinearMap) :
    (((complexificationKerEquiv ℓ).symm z).im : E) = z.1.im := rfl

/-- Complexification commutes with restriction to `ker ℓ` at the level of complex spectra. -/
theorem spectrum_complexify_kerRestrict {T : E →L[ℝ] E} {ℓ : E →L[ℝ] ℝ} {μ₀ : ℝ}
    (hℓT : ∀ x, ℓ (T x) = μ₀ * ℓ x) :
    let hℓTℂ : ∀ z, complexifyFunctional ℓ (T.complexify z) =
        (μ₀ : ℂ) * complexifyFunctional ℓ z :=
      fun z ↦ Complex.ext (by simp [hℓT]) (by simp [hℓT])
    spectrum ℂ (kerRestrict T ℓ hℓT).complexify =
      spectrum ℂ (kerRestrict T.complexify (complexifyFunctional ℓ) hℓTℂ) :=
  spectrum_conj_eq (complexificationKerEquiv ℓ) fun _ ↦
    Subtype.ext (Complexification.ext (by simp) (by simp))

variable [CompleteSpace E]

/-- **Real-Banach pinned-eigenvalue affine perturbation theorem.** -/
theorem exists_pinnedAffinePerturbation_real {T₀ D : E →L[ℝ] E} {ℓ : E →L[ℝ] ℝ} {h₀ : E}
    {r r' : ℝ} (hℓT₀ : ∀ x, ℓ (T₀ x) = ℓ x) (hℓD : ∀ x, ℓ (D x) = 0)
    (hℓh₀ : ℓ h₀ = 1) (hT₀h₀ : T₀ h₀ = h₀)
    (hiso : (T₀.complexify.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint 1)
    (hdim : Module.finrank ℂ (LinearMap.range
      ((T₀.complexify.toLinearMap.toPMap ⊤).pointRieszProjection 1).toLinearMap) = 1)
    (hspec : spectrum ℂ T₀.complexify \ {1} ⊆ Metric.ball 0 r) (hrr' : r < r')
    (hr'1 : r' < 1) :
    let hℓT₀' : ∀ x, ℓ (T₀ x) = (1 : ℝ) * ℓ x := fun x ↦ by rw [one_mul, hℓT₀]
    let K := pinnedPerturbationOp T₀ D ℓ 1 hℓT₀' hℓD
    let h := pinnedEigenvector T₀ D ℓ 1 hℓT₀' hℓD h₀
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧ AnalyticOnNhd ℝ h (Metric.ball 0 ε₀) ∧ deriv h 0 = K h₀ ∧
      (∀ n : ℕ, iteratedDeriv n h 0 = (n.factorial : ℝ) • ((K ^ n) h₀)) ∧
      ∀ ε ∈ Metric.ball (0 : ℝ) ε₀,
        (((T₀ + ε • D).complexify.toLinearMap.toPMap ⊤).IsSimpleSpectralPole 1) ∧
        Module.finrank ℂ (LinearMap.range
          ((((T₀ + ε • D).complexify.toLinearMap.toPMap ⊤).pointRieszProjection 1)).toLinearMap)
            = 1 ∧
        spectrum ℂ (T₀ + ε • D).complexify \ {1} ⊆ Metric.ball 0 r' ∧
        (T₀ + ε • D) (h ε) = h ε ∧ ℓ (h ε) = 1 ∧
        (∀ v : E, (T₀ + ε • D) v = v → ℓ v = 1 → v = h ε) ∧
        HasSum (fun n : ℕ ↦ ε ^ n • ((K ^ n) h₀)) (h ε) ∧
        ∀ x : E, Tendsto (fun n : ℕ ↦ ((T₀ + ε • D) ^ n) x) atTop (𝓝 (ℓ x • h ε)) := by
  intro hℓT₀' K h
  have : CompleteSpace (LinearMap.ker ℓ.toLinearMap) := ℓ.isClosed_ker.completeSpace_coe
  let S₀ := kerRestrict T₀ ℓ hℓT₀'; let ℓℂ := complexifyFunctional ℓ
  have hℓT₀ℂ : ∀ z, ℓℂ (T₀.complexify z) = (1 : ℂ) * ℓℂ z := fun z ↦
    Complex.ext (by simp [ℓℂ, hℓT₀]) (by simp [ℓℂ, hℓT₀])
  have hS₀_spec : spectrum ℂ S₀.complexify = spectrum ℂ T₀.complexify \ {1} := by
    rw [spectrum_complexify_kerRestrict hℓT₀']
    exact (spectrum_kerRestrict_eq_sdiff hℓT₀ℂ (h := ofReal h₀) (by simp [ℓℂ, hℓh₀])
      (by rw [one_smul, complexify_ofReal, hT₀h₀]) hiso hdim).1
  have h1_S₀ : (1 : ℝ) ∈ resolventSet ℝ S₀ := spectrum.notMem_iff.mp <| by
    rw [← ofReal_mem_spectrum_complexify_iff, Complex.ofReal_one, hS₀_spec]
    exact fun hm ↦ hm.2 rfl
  obtain ⟨δ, hδ, hstab⟩ := exists_pos_forall_spectrum_subset_ball_of_spectrum_subset_ball
    (hS₀_spec.symm ▸ hspec) hrr'
  let ε₀ : ℝ := min (min (‖K‖ + 1)⁻¹ (δ / (‖D‖ + 1))) (1 / 2)
  have hε₀K : ε₀ * ‖K‖ ≤ 1 :=
    (mul_le_mul ((min_le_left _ _).trans (min_le_left _ _)) (by linarith) (norm_nonneg _)
      (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))
  refine ⟨ε₀, lt_min (lt_min (inv_pos.mpr (by positivity)) (div_pos hδ (by positivity)))
    (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    analyticOnNhd_pinnedEigenvector h₀ hε₀K,
    deriv_pinnedEigenvector_zero T₀ D ℓ 1 hℓT₀' hℓD h₀,
    iteratedDeriv_pinnedEigenvector_zero T₀ D ℓ 1 hℓT₀' hℓD h₀, fun ε hε ↦ ?_⟩
  have hε_lt : ‖ε‖ < ε₀ := by simpa [Metric.mem_ball, dist_zero_right] using hε
  have hεK := mul_lt_one_of_lt_inv_add_one (norm_nonneg ε) (norm_nonneg K)
    (hε_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hℓTε : ∀ x, ℓ ((T₀ + ε • D) x) = (1 : ℝ) * ℓ x := fun x ↦ by simp [hℓT₀, hℓD]
  let Sε := kerRestrict (T₀ + ε • D) ℓ hℓTε
  have hSε_spec : spectrum ℂ Sε.complexify ⊆ Metric.ball 0 r' := hstab Sε.complexify <| by
    rw [← complexify_sub, norm_complexify]
    exact (norm_kerRestrict_add_smul_sub_le hℓT₀' hℓTε).trans_lt
      (mul_lt_of_lt_div_add_one (norm_nonneg ε) (norm_nonneg D)
        (hε_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))))
  have hℓTεℂ : ∀ z, ℓℂ ((T₀ + ε • D).complexify z) = (1 : ℂ) * ℓℂ z := fun z ↦
    Complex.ext (by simp [ℓℂ, hℓT₀, hℓD]) (by simp [ℓℂ, hℓT₀, hℓD])
  have hSε_spec' :
      spectrum ℂ (kerRestrict (T₀ + ε • D).complexify ℓℂ hℓTεℂ) ⊆ Metric.ball 0 r' :=
    (spectrum_complexify_kerRestrict hℓTε).symm ▸ hSε_spec
  have h1_Sεℂ :
      (1 : ℂ) ∈ resolventSet ℂ (kerRestrict (T₀ + ε • D).complexify ℓℂ hℓTεℂ) :=
    spectrum.notMem_iff.mp fun hm ↦ by
      have hlt : ‖(1 : ℂ)‖ < r' := by
        simpa [Metric.mem_ball, dist_zero_right] using hSε_spec' hm
      rw [norm_one] at hlt; linarith
  have heig : (T₀ + ε • D) (h ε) = h ε := by
    simpa using affine_apply_pinnedEigenvector (by simpa using hT₀h₀) h1_S₀ hεK
  have hnorm : ℓ (h ε) = 1 := apply_pinnedEigenvector_eq_one hℓh₀ hεK
  obtain ⟨hsp, hdimε, hsdiff⟩ := isSimpleSpectralPole_of_mem_resolventSet_kerRestrict hℓTεℂ
    (h := ofReal (h ε)) (by simp [ℓℂ, hnorm])
    (by rw [one_smul, complexify_ofReal, heig]) h1_Sεℂ
  exact ⟨hsp, hdimε, hsdiff.symm ▸ hSε_spec', heig, hnorm,
    fun _ hv1 hv2 ↦ eq_pinnedEigenvector_of_apply_eq hℓh₀ (by simpa using hT₀h₀)
      h1_S₀ hεK (by simpa using hv1) hv2, hasSum_pinnedEigenvector h₀ hεK,
    fun x ↦ tendsto_pow_apply_of_gelfandRadius_kerRestrict_lt_one hℓTε hnorm heig
      (gelfandRadius_complexify Sε ▸
        gelfandRadius_lt_one_of_spectrum_subset_ball hSε_spec hr'1) x⟩

/-- **Real-Banach observable response corollary.** -/
theorem observable_response_pinnedAffinePerturbation_real {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {T₀ D : E →L[ℝ] E} {ℓ : E →L[ℝ] ℝ} {h₀ : E} {r r' : ℝ}
    (hℓT₀ : ∀ x, ℓ (T₀ x) = ℓ x) (hℓD : ∀ x, ℓ (D x) = 0)
    (hℓh₀ : ℓ h₀ = 1) (hT₀h₀ : T₀ h₀ = h₀)
    (hiso : (T₀.complexify.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint 1)
    (hdim : Module.finrank ℂ (LinearMap.range
      ((T₀.complexify.toLinearMap.toPMap ⊤).pointRieszProjection 1).toLinearMap) = 1)
    (hspec : spectrum ℂ T₀.complexify \ {1} ⊆ Metric.ball 0 r)
    (hrr' : r < r') (hr'1 : r' < 1) (Φ : E →L[ℝ] F) :
    let hℓT₀' : ∀ x, ℓ (T₀ x) = (1 : ℝ) * ℓ x := fun x ↦ by rw [one_mul, hℓT₀]
    let K := pinnedPerturbationOp T₀ D ℓ 1 hℓT₀' hℓD
    let h := pinnedEigenvector T₀ D ℓ 1 hℓT₀' hℓD h₀
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧ AnalyticOnNhd ℝ (fun ε ↦ Φ (h ε)) (Metric.ball 0 ε₀) ∧
      deriv (fun ε ↦ Φ (h ε)) 0 = Φ (K h₀) ∧
      ∀ n : ℕ, iteratedDeriv n (fun ε ↦ Φ (h ε)) 0 =
        (n.factorial : ℝ) • Φ ((K ^ n) h₀) := by
  intro hℓT₀' K h
  obtain ⟨ε₁, hε₁_pos, hε₁_lt, _, _, _, _⟩ :=
    exists_pinnedAffinePerturbation_real hℓT₀ hℓD hℓh₀ hT₀h₀ hiso hdim hspec hrr' hr'1
  obtain ⟨hana, hderiv, hiter⟩ := observable_response_pinnedEigenvector h₀
    ((mul_le_mul (min_le_right ε₁ (‖K‖ + 1)⁻¹) (by linarith) (norm_nonneg K)
      (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))) Φ
  exact ⟨min ε₁ (‖K‖ + 1)⁻¹, lt_min hε₁_pos (inv_pos.mpr (by positivity)),
    (min_le_left _ _).trans_lt hε₁_lt, hana, hderiv, hiter⟩

end RealComplexification

/-! ### Concrete `[Nontrivial]` positive and negative witnesses -/

section Witnesses

/-- **Positive witness (real `2 × 2` affine stochastic-matrix perturbation).** -/
theorem stochasticTwoOp_analyticPerturbation_witness :
    ∃ (T₀ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (ℓ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (h₀ : EuclideanSpace ℝ (Fin 2))
      (ε₀ : ℝ) (h : ℝ → EuclideanSpace ℝ (Fin 2)),
      0 < ε₀ ∧ ε₀ < 1 ∧ h 0 = h₀ ∧ AnalyticOnNhd ℝ h (Metric.ball 0 ε₀) ∧
      deriv h 0 = WithLp.toLp 2 ![(-2 : ℝ), 2] ∧ deriv h 0 ≠ 0 ∧
      ∀ ε ∈ Metric.ball (0 : ℝ) ε₀,
        (T₀ + ε • D) (h ε) = h ε ∧ ℓ (h ε) = 1 ∧
        ∀ x : EuclideanSpace ℝ (Fin 2),
          Tendsto (fun n : ℕ ↦ ((T₀ + ε • D) ^ n) x) atTop (𝓝 (ℓ x • h ε)) := by
  let T₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 ![x 0 + (1 / 2 : ℝ) * x 1, (1 / 2 : ℝ) * x 1]
        map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 ![-x 0, x 0]
        map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [add_comm]
        map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
  let ℓ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ x 0 + x 1
      map_add' := fun _ _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ by simp; ring }
  let h₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hℓT₀ : ∀ x, ℓ (T₀ x) = ℓ x := fun x ↦ by
    change (x 0 + (1 / 2 : ℝ) * x 1) + (1 / 2 : ℝ) * x 1 = x 0 + x 1; ring
  have hℓD : ∀ x, ℓ (D x) = 0 := fun x ↦ by change -x 0 + x 0 = 0; ring
  have hℓh₀ : ℓ h₀ = 1 := by change (1 : ℝ) + 0 = 1; ring
  have hT₀h₀ : T₀ h₀ = h₀ := by ext i; fin_cases i <;> simp [T₀, h₀]
  have hℓT₀' : ∀ x, ℓ (T₀ x) = (1 : ℝ) * ℓ x := fun x ↦ by rw [one_mul, hℓT₀]
  have hS₀_eq : kerRestrict T₀ ℓ hℓT₀' = (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ _ := by
    ext x i
    have hx : (x : EuclideanSpace ℝ (Fin 2)) 0 + (x : EuclideanSpace ℝ (Fin 2)) 1 = 0 := x.2
    fin_cases i
    · change (x : EuclideanSpace ℝ (Fin 2)) 0 + (1 / 2 : ℝ) *
        (x : EuclideanSpace ℝ (Fin 2)) 1 = (1 / 2 : ℝ) * (x : EuclideanSpace ℝ (Fin 2)) 0
      linarith
    · rfl
  let ℓℂ := complexifyFunctional ℓ
  have hℓT₀ℂ : ∀ z, ℓℂ (T₀.complexify z) = (1 : ℂ) * ℓℂ z := fun z ↦
    Complex.ext (by simp [ℓℂ, hℓT₀]) (by simp [ℓℂ, hℓT₀])
  have hS₀ℂ_spec :
      spectrum ℂ (kerRestrict T₀.complexify ℓℂ hℓT₀ℂ) ⊆ Metric.ball 0 (3 / 4 : ℝ) := by
    rw [← spectrum_complexify_kerRestrict hℓT₀', hS₀_eq, complexify_smul, complexify_id]
    intro z hz; rw [spectrum.mem_iff] at hz
    have hz_eq : z = ((1 / 2 : ℝ) : ℂ) := by_contra fun hne ↦ hz <| by
      rw [Algebra.algebraMap_eq_smul_one, show ContinuousLinearMap.id ℂ _ = 1 from rfl,
        ← sub_smul]
      have hne' := sub_ne_zero.mpr hne
      exact ⟨⟨(z - ((1 / 2 : ℝ) : ℂ)) • 1, (z - ((1 / 2 : ℝ) : ℂ))⁻¹ • 1,
        by rw [smul_mul_smul_comm, mul_inv_cancel₀ hne', one_mul, one_smul],
        by rw [smul_mul_smul_comm, inv_mul_cancel₀ hne', one_mul, one_smul]⟩, rfl⟩
    rw [hz_eq, Metric.mem_ball, dist_zero_right]; norm_num
  have h1_res : (1 : ℂ) ∈ resolventSet ℂ (kerRestrict T₀.complexify ℓℂ hℓT₀ℂ) :=
    spectrum.notMem_iff.mp fun hm ↦ by
      have hlt : ‖(1 : ℂ)‖ < (3 / 4 : ℝ) := by
        simpa [Metric.mem_ball, dist_zero_right] using hS₀ℂ_spec hm
      rw [norm_one] at hlt; linarith
  obtain ⟨hsp, hdim, hsdiff⟩ := isSimpleSpectralPole_of_mem_resolventSet_kerRestrict hℓT₀ℂ
    (h := Complexification.ofReal h₀) (by simp [ℓℂ, hℓh₀])
    (by rw [one_smul, complexify_ofReal, hT₀h₀]) h1_res
  obtain ⟨ε₀, hε₀_pos, hε₀_lt, hana, hderiv, _, hmain⟩ :=
    exists_pinnedAffinePerturbation_real (r := 3 / 4) (r' := 7 / 8) hℓT₀ hℓD hℓh₀ hT₀h₀
      hsp.isIsolated hdim (hsdiff.symm ▸ hS₀ℂ_spec) (by norm_num) (by norm_num)
  have h1_S₀ : (1 : ℝ) ∈ resolventSet ℝ (kerRestrict T₀ ℓ hℓT₀') :=
    spectrum.notMem_iff.mp <| by
      rw [← ofReal_mem_spectrum_complexify_iff, Complex.ofReal_one,
        spectrum_complexify_kerRestrict hℓT₀']
      exact spectrum.notMem_iff.mpr h1_res
  have hKh₀ : pinnedPerturbationOp T₀ D ℓ 1 hℓT₀' hℓD h₀ = WithLp.toLp 2 ![(-2 : ℝ), 2] :=
    (eq_pinnedPerturbationOp_of_ker h1_S₀ (w := WithLp.toLp 2 ![(-2 : ℝ), 2])
      (by change (-2 : ℝ) + 2 = 0; ring)
      (by ext i; fin_cases i <;> norm_num [T₀, D, h₀])).symm
  have hne0 : WithLp.toLp 2 ![(-2 : ℝ), 2] ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; norm_num at h
  exact ⟨T₀, D, ℓ, h₀, ε₀, pinnedEigenvector T₀ D ℓ 1 hℓT₀' hℓD h₀, hε₀_pos, hε₀_lt,
    pinnedEigenvector_zero T₀ D ℓ 1 hℓT₀' hℓD h₀, hana, hderiv.trans hKh₀,
    (hderiv.trans hKh₀).symm ▸ hne0, fun ε hε ↦
      let ⟨_, _, _, heig, hnorm, _, _, htend⟩ := hmain ε hε; ⟨heig, hnorm, htend⟩⟩

/-- **Negative witness (non-simple `2 × 2` Jordan block).** -/
theorem jordanTwoOp_not_simple_perturbation_witness :
    ∃ T₀ D : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      (T₀.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint 0 ∧
      ¬ (T₀.toLinearMap.toPMap ⊤).IsSimpleSpectralPole 0 ∧
      (∀ z : ℂ, z ≠ 0 → (0 : ℂ) ∉ spectrum ℂ (T₀ + z • D)) ∧
      ∀ z w : ℂ, w ^ 2 = z → w ∈ spectrum ℂ (T₀ + z • D) := by
  let D : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 ![0, x 0]
        map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
  refine ⟨LinearPMap.jordanTwoOp, D, LinearPMap.not_isSimpleSpectralPole_jordanTwoOp_zero.1,
    LinearPMap.not_isSimpleSpectralPole_jordanTwoOp_zero.2, fun z hz ↦ ?_, fun z w hw ↦ ?_⟩
  · rw [spectrum.mem_iff, not_not]
    let invOp : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun x ↦ WithLp.toLp 2 ![-(z⁻¹ * x 1), -x 0]
          map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
          map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
    refine ⟨⟨algebraMap ℂ _ (0 : ℂ) - (LinearPMap.jordanTwoOp + z • D), invOp, ?_, ?_⟩, rfl⟩
    · ext x i; fin_cases i; · simp [D, invOp]
      · simp [D, invOp, mul_inv_cancel_left₀ hz]
    · ext x i; fin_cases i; · simp [D, invOp, inv_mul_cancel_left₀ hz]
      · simp [D, invOp]
  · rw [spectrum.mem_iff]; intro hu
    let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, w]
    have hv_ker : (algebraMap ℂ _ w - (LinearPMap.jordanTwoOp + z • D)) v = 0 := by
      ext i; fin_cases i
      · simp [D, v, Algebra.algebraMap_eq_smul_one]
      · simp only [Fin.mk_one, sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply,
          one_apply_eq_self, add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
          smul_eq_mul, LinearPMap.jordanTwoOp_apply_one, PiLp.zero_apply, D, v]
        change w * w - (0 + z * 1) = 0; rw [← sq, hw]; ring
    have hinv := congrArg (fun f ↦ f v) (Ring.inverse_mul_cancel _ hu)
    simp only [mul_apply_eq_comp, hv_ker, map_zero, one_apply_eq_self] at hinv
    have h0 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) hinv.symm; simp [v] at h0

end Witnesses

end ContinuousLinearMap

end
