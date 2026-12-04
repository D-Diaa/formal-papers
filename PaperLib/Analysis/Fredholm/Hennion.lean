/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fredholm.EssentialSpectralRadius
public import PaperLib.Analysis.Fredholm.SemiFredholm
public import PaperLib.Analysis.Normed.ComplexificationSpectrum

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Ehrling
import TauCeti.Analysis.Normed.Operator.Compact.Estimate

/-!
# Hennion's Essential Spectral Radius Theorem

This module formalizes Hennion's essential spectral radius theorem (1993) for bounded linear
endomorphisms satisfying a compact-error (Doeblin--Fortet / Lasota--Yorke) inequality on complex
Banach spaces, together with its asymptotic, iterated Lasota--Yorke, Ehrling--Lasota--Yorke, and
real-Banach complexification lifting corollaries.

The proof avoids finite-rank approximation entirely and proceeds in two steps:
1. **Polynomial factoring and Peetre's lemma**: factoring `T ^ n - μ ^ n • 1` through `T - μ • 1`
   converts an `n`-step compact-error bound `‖(T ^ n) x‖ ≤ a * ‖x‖ + b * ‖K x‖` into a Peetre
   estimate for `T - μ • 1` whenever `a < ‖μ‖ ^ n`, placing `T - μ • 1` in `Φ_+(E)`.
2. **Connected outer annulus index continuation**: by Kato perturbation stability of `Φ_+`
   (`IsUpperSemiFredholm.exists_pos_norm_sub_lt`), `z ↦ (T - z • 1).extendedIndex` is locally
   constant on the connected annulus `{z : ℂ | r < ‖z‖}` and vanishes at `max r ‖T‖ + 1`, so
   `T - z • 1` is Weyl (Fredholm of index `0`) on `{z : ℂ | r < ‖z‖}` and
   `T.essentialSpectralRadiusReal ≤ r`.

## Main declarations

* `ContinuousLinearMap.isUpperSemiFredholm_sub_smul_of_pow_compact_estimate`: Peetre upper
  semi-Fredholm criterion from a compact-error power bound.
* `ContinuousLinearMap.isWeyl_sub_smul_of_forall_isUpperSemiFredholm`,
  `ContinuousLinearMap.essentialSpectralRadiusReal_le_of_forall_isUpperSemiFredholm`: connected
  outer annulus index continuation for `Φ_+`.
* `ContinuousLinearMap.essentialSpectralRadiusReal_le_of_pow_compact_estimate`,
  `ContinuousLinearMap.essentialSpectralRadiusReal_pow_le_of_pow_compact_estimate`: Hennion's
  theorem in single-power form.
* `ContinuousLinearMap.essentialSpectralRadiusReal_le_of_forall_gt_compact_estimate`,
  `ContinuousLinearMap.essentialSpectralRadiusReal_le_of_tendsto_pow_compact_estimate`: asymptotic
  Hennion bounds.
* `ContinuousLinearMap.norm_pow_le_of_lasotaYorke`,
  `ContinuousLinearMap.norm_pow_le_of_lasotaYorke_contraction`,
  `ContinuousLinearMap.essentialSpectralRadiusReal_le_of_lasotaYorke`,
  `ContinuousLinearMap.isQuasiCompactOperator_of_lasotaYorke`: Doeblin--Fortet / Lasota--Yorke
  iteration and quasi-compactness.
* `ContinuousLinearMap.exists_lasotaYorke_comp_of_isCompactOperator`,
  `ContinuousLinearMap.exists_pow_le_of_lasotaYorke_ehrling`,
  `ContinuousLinearMap.essentialSpectralRadiusReal_le_of_lasotaYorke_ehrling`,
  `ContinuousLinearMap.isQuasiCompactOperator_and_powerBounded_of_lasotaYorke_ehrling`:
  Ehrling--Lasota--Yorke norm weakening, essential spectral radius bound, and power boundedness.
* `ContinuousLinearMap.norm_complexify_le_add_norm_complexify`,
  `ContinuousLinearMap.injective_complexify_iff`,
  `ContinuousLinearMap.essentialSpectralRadiusReal_complexify_le_of_pow_compact_estimate`,
  `ContinuousLinearMap.gelfandRadius_calkinMk_le_of_pow_compact_estimate`,
  `ContinuousLinearMap.essentialSpectralRadiusReal_complexify_le_of_lasotaYorke`,
  `ContinuousLinearMap.essentialSpectralRadiusReal_complexify_le_of_lasotaYorke_ehrling`,
  `ContinuousLinearMap.isQuasiCompactOperator_complexify_and_powerBounded_of_lasotaYorke_ehrling`:
  real-Banach complexification lifting with exact constants via the Taylor norm.
* `ContinuousLinearMap.hennion_l2Complex_witness`,
  `ContinuousLinearMap.hennion_l2Real_complexify_witness`,
  `ContinuousLinearMap.hennion_compactness_sharp_witness`: non-vacuity and sharpness witnesses on
  `lp (fun _ : ℕ ↦ ℂ) 2` and `lp (fun _ : ℕ ↦ ℝ) 2`.
-/

public section

open Filter Set
open scoped Topology ENNReal NNReal lp

namespace ContinuousLinearMap

/-! ### 1. Polynomial Factoring and Peetre Upper Semi-Fredholm Estimate -/

section PeetreEstimate

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

private lemma exists_mul_sub_smul_eq_pow_sub_pow (T : E →L[𝕜] E) (μ : 𝕜) (n : ℕ) :
    ∃ P : E →L[𝕜] E, P * (T - μ • (1 : E →L[𝕜] E)) = T ^ n - μ ^ n • (1 : E →L[𝕜] E) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨μ • P + T ^ n, ?_⟩
    rw [add_mul, smul_mul_assoc, hP, mul_sub, mul_smul_comm, mul_one, ← pow_succ, smul_sub,
      smul_smul, ← pow_succ']
    abel

/-- **Peetre upper semi-Fredholm criterion from a compact-error power bound**: if `K : E →L[𝕜] F`
is compact, `‖(T ^ n) x‖ ≤ a * ‖x‖ + b * ‖K x‖` for all `x : E`, and `a < ‖μ‖ ^ n`, then
`T - μ • 1` is upper semi-Fredholm. -/
theorem isUpperSemiFredholm_sub_smul_of_pow_compact_estimate [CompleteSpace E]
    {T : E →L[𝕜] E} {K : E →L[𝕜] F} {n : ℕ} {a b : ℝ} {μ : 𝕜}
    (hK : IsCompactOperator K)
    (hbound : ∀ x : E, ‖(T ^ n) x‖ ≤ a * ‖x‖ + b * ‖K x‖)
    (hμ : a < ‖μ‖ ^ n) :
    (T - μ • (1 : E →L[𝕜] E)).IsUpperSemiFredholm := by
  obtain ⟨P, hP⟩ := exists_mul_sub_smul_eq_pow_sub_pow T μ n
  set δ : ℝ := ‖μ‖ ^ n - a
  have hδ : 0 < δ := sub_pos.mpr hμ
  set c : ℝ := max b 0 / δ
  have hc : 0 ≤ c := div_nonneg (le_max_right b 0) hδ.le
  let K' : E →L[𝕜] F := (RCLike.ofReal c : 𝕜) • K
  have hK' : IsCompactOperator K' := by
    simpa only [K', FunLike.coe_smul] using hK.smul (RCLike.ofReal c : 𝕜)
  have hpeetre : ∀ x : E, ‖x‖ ≤ (‖P‖ / δ) * ‖(T - μ • (1 : E →L[𝕜] E)) x‖ + ‖K' x‖ := by
    intro x
    have hsplit : μ ^ n • x = (T ^ n) x - (P * (T - μ • (1 : E →L[𝕜] E))) x := by
      rw [hP]; simp
    have htri : ‖μ‖ ^ n * ‖x‖ ≤ ‖(T ^ n) x‖ + ‖(P * (T - μ • (1 : E →L[𝕜] E))) x‖ := by
      have hlhs : ‖μ ^ n • x‖ = ‖μ‖ ^ n * ‖x‖ := by rw [norm_smul, norm_pow]
      rw [← hlhs, hsplit]
      exact norm_sub_le _ _
    have hPnorm : ‖(P * (T - μ • (1 : E →L[𝕜] E))) x‖ ≤ ‖P‖ * ‖(T - μ • (1 : E →L[𝕜] E)) x‖ :=
      P.le_opNorm ((T - μ • (1 : E →L[𝕜] E)) x)
    have hKnorm : ‖K' x‖ = c * ‖K x‖ := by
      simp [K', norm_smul, abs_of_nonneg hc]
    have hbmax : b * ‖K x‖ ≤ max b 0 * ‖K x‖ :=
      mul_le_mul_of_nonneg_right (le_max_left b 0) (norm_nonneg _)
    have hmul : δ * ‖x‖ ≤ ‖P‖ * ‖(T - μ • (1 : E →L[𝕜] E)) x‖ + max b 0 * ‖K x‖ := by
      have h1 := hbound x
      dsimp only [δ]
      linarith
    rw [hKnorm, show (‖P‖ / δ) * ‖(T - μ • (1 : E →L[𝕜] E)) x‖ + c * ‖K x‖ =
      (‖P‖ * ‖(T - μ • (1 : E →L[𝕜] E)) x‖ + max b 0 * ‖K x‖) / δ by
        dsimp only [c]; ring]
    exact (le_div_iff₀ hδ).mpr (by linarith)
  exact .of_isClosed_range_of_finite_ker (T - μ • (1 : E →L[𝕜] E))
    ((T - μ • (1 : E →L[𝕜] E)).isClosed_range_of_compact_estimate hK' hpeetre)
    ((T - μ • (1 : E →L[𝕜] E)).finiteDimensional_ker_of_compact_estimate hK' hpeetre)

end PeetreEstimate

/-! ### 2. Connected Outer Annulus Index Continuation and Hennion's Theorem -/

section HennionComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [SeminormedAddCommGroup F] [NormedSpace ℂ F]

private lemma isConnected_outerAnnulus {r : ℝ} (hr : 0 ≤ r) : IsConnected {z : ℂ | r < ‖z‖} := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · rw [show {z : ℂ | (0 : ℝ) < ‖z‖} = Complex.exp '' Set.univ by
      ext z; simp only [Set.mem_ofPred_eq, norm_pos_iff, Set.image_univ, Set.mem_range]
      exact ⟨fun hz ↦ ⟨Complex.log z, Complex.exp_log hz⟩,
        fun ⟨w, hw⟩ ↦ hw ▸ Complex.exp_ne_zero w⟩]
    exact isConnected_univ.image Complex.exp Complex.continuous_exp.continuousOn
  · let H : Set ℂ := {w : ℂ | Real.log r < w.re}
    have hH : IsConnected H := ⟨⟨((Real.log r + 1 : ℝ) : ℂ), by simp [H]⟩,
      ((convex_Ioi (Real.log r)).linear_preimage Complex.reCLM.toLinearMap).isPreconnected⟩
    rw [show {z : ℂ | r < ‖z‖} = Complex.exp '' H by
      ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, H]
      refine ⟨fun hz ↦ ⟨Complex.log z, by rw [Complex.log_re]; exact Real.log_lt_log hrpos hz,
        Complex.exp_log (norm_pos_iff.mp (hrpos.trans hz))⟩, fun ⟨w, hw, hzw⟩ ↦ hzw ▸ ?_⟩
      rw [Complex.norm_exp, ← Real.exp_log hrpos]; exact Real.exp_lt_exp.mpr hw]
    exact hH.image Complex.exp Complex.continuous_exp.continuousOn

/-- **Connected outer annulus index continuation**: if `0 ≤ r` and `T - z • 1` is upper
semi-Fredholm for every `z : ℂ` with `r < ‖z‖`, then `T - z • 1` is Weyl (Fredholm of index `0`)
for every `z : ℂ` with `r < ‖z‖`. -/
theorem isWeyl_sub_smul_of_forall_isUpperSemiFredholm {T : E →L[ℂ] E} {r : ℝ} (hr : 0 ≤ r)
    (hU : ∀ z : ℂ, r < ‖z‖ → (T - z • (1 : E →L[ℂ] E)).IsUpperSemiFredholm) :
    ∀ z : ℂ, r < ‖z‖ → (T - z • (1 : E →L[ℂ] E)).IsWeyl := by
  let U : Set ℂ := {z : ℂ | r < ‖z‖}
  have hU_conn : IsConnected U := isConnected_outerAnnulus hr
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hU_conn.isPreconnected
  let f : U → E →L[ℂ] E := fun z ↦ T - (z : ℂ) • (1 : E →L[ℂ] E)
  have hf_cont : Continuous f := by fun_prop
  have hloc : IsLocallyConstant fun z : U ↦ (f z).extendedIndex := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z₀
    obtain ⟨ε, hε, hball⟩ := (hU z₀.1 z₀.2).exists_pos_norm_sub_lt
    filter_upwards [hf_cont.continuousAt.tendsto (Metric.ball_mem_nhds (f z₀) hε)] with z hz
    exact (hball (f z) (by simpa [dist_eq_norm] using hz)).2.2
  let z₀ : ℂ := ((max r ‖T‖ + 1 : ℝ) : ℂ)
  have hz₀_norm : ‖z₀‖ = max r ‖T‖ + 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hz₀U : z₀ ∈ U := by
    change r < ‖z₀‖
    rw [hz₀_norm]
    linarith [le_max_left r ‖T‖]
  have hz₀_unit : IsUnit (T - z₀ • (1 : E →L[ℂ] E)) := by
    have hres : z₀ ∈ resolventSet ℂ T := spectrum.mem_resolventSet_of_norm_lt_mul (by
      rw [hz₀_norm]
      have h1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := norm_id_le
      nlinarith [le_max_right r ‖T‖, norm_nonneg T])
    rw [resolventSet, Set.mem_ofPred_eq, Algebra.algebraMap_eq_smul_one] at hres
    simpa only [neg_sub] using hres.neg
  have hz₀_idx : (f ⟨z₀, hz₀U⟩).extendedIndex = 0 := by
    have hW : (f ⟨z₀, hz₀U⟩).IsWeyl := hz₀_unit.isWeyl
    rw [extendedIndex_of_isFredholm hW.isFredholm, hW.index_eq_zero]
    simp
  intro z hz
  have hidx_eq : (f ⟨z, hz⟩).extendedIndex = 0 :=
    (hloc.apply_eq_of_preconnectedSpace ⟨z, hz⟩ ⟨z₀, hz₀U⟩).trans hz₀_idx
  have hupper : (f ⟨z, hz⟩).IsUpperSemiFredholm := hU z hz
  have hcoker : (f ⟨z, hz⟩).range.CoFG := by
    by_contra hnot
    have hbot : (f ⟨z, hz⟩).extendedIndex = ⊥ :=
      (extendedIndex_eq_bot_iff (f ⟨z, hz⟩)).mpr ⟨hupper.finite_ker, hnot⟩
    rw [hidx_eq] at hbot
    exact EReal.zero_ne_bot hbot
  have hfred : (f ⟨z, hz⟩).IsFredholm :=
    (isFredholm_iff_isUpperSemiFredholm_and_hasClosedFiniteCoker (f ⟨z, hz⟩)).mpr
      ⟨hupper, .of_cofg_range (f ⟨z, hz⟩) hcoker⟩
  refine isWeyl_iff.mpr ⟨hfred, ?_⟩
  rw [extendedIndex_of_isFredholm hfred] at hidx_eq
  exact Int.cast_injective (α := ℝ) (EReal.coe_injective (by simpa using hidx_eq))

/-- **Essential spectral radius bound from outer upper semi-Fredholmness**: if `0 ≤ r` and
`T - z • 1` is upper semi-Fredholm for every `z : ℂ` with `r < ‖z‖`, then
`T.essentialSpectralRadiusReal ≤ r`. -/
theorem essentialSpectralRadiusReal_le_of_forall_isUpperSemiFredholm {T : E →L[ℂ] E} {r : ℝ}
    (hr : 0 ≤ r) (hU : ∀ z : ℂ, r < ‖z‖ → (T - z • (1 : E →L[ℂ] E)).IsUpperSemiFredholm) :
    T.essentialSpectralRadiusReal ≤ r := by
  have hW := isWeyl_sub_smul_of_forall_isUpperSemiFredholm hr hU
  have hle : T.essentialSpectralRadius ≤ ENNReal.ofReal r := by
    rw [essentialSpectralRadius_def, spectralRadius_eq_of_unital]
    refine iSup₂_le fun μ hμ ↦ ?_
    have hmem : μ ∈ essentialSpectrum ℂ T := by
      rw [essentialSpectrum_eq_spectrum_calkinMk]
      exact hμ
    have hnorm : ‖μ‖ ≤ r :=
      not_lt.mp fun hgt ↦ (mem_essentialSpectrum_iff.mp hmem) (hW μ hgt).isFredholm
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hnorm
  rw [essentialSpectralRadius_eq_ofReal] at hle
  exact (ENNReal.ofReal_le_ofReal_iff hr).mp hle

/-- **Hennion's essential spectral radius theorem**: if `1 ≤ n`, `0 ≤ a`, `K : E →L[ℂ] F` is
compact, and `‖(T ^ n) x‖ ≤ a * ‖x‖ + b * ‖K x‖` for all `x : E`, then
`T.essentialSpectralRadiusReal ≤ a ^ (1 / (n : ℝ))`. -/
theorem essentialSpectralRadiusReal_le_of_pow_compact_estimate
    {T : E →L[ℂ] E} {K : E →L[ℂ] F} {n : ℕ} {a b : ℝ}
    (hn : 1 ≤ n) (ha : 0 ≤ a) (hK : IsCompactOperator K)
    (hbound : ∀ x : E, ‖(T ^ n) x‖ ≤ a * ‖x‖ + b * ‖K x‖) :
    T.essentialSpectralRadiusReal ≤ a ^ (1 / (n : ℝ)) := by
  set r : ℝ := a ^ (1 / (n : ℝ))
  have hr : 0 ≤ r := Real.rpow_nonneg ha _
  have hn0 : n ≠ 0 := by omega
  refine essentialSpectralRadiusReal_le_of_forall_isUpperSemiFredholm hr fun z hz ↦ ?_
  have hpow : a < ‖z‖ ^ n := by
    have hlt : r ^ n < ‖z‖ ^ n := pow_lt_pow_left₀ hz hr hn0
    rwa [show r ^ n = a by
      dsimp only [r]; rw [one_div, Real.rpow_inv_natCast_pow ha hn0]] at hlt
  exact isUpperSemiFredholm_sub_smul_of_pow_compact_estimate hK hbound hpow

/-- **Power form of Hennion's theorem**: under the compact-error bound
`‖(T ^ n) x‖ ≤ a * ‖x‖ + b * ‖K x‖` with `1 ≤ n` and `0 ≤ a`,
`T.essentialSpectralRadiusReal ^ n ≤ a`. -/
theorem essentialSpectralRadiusReal_pow_le_of_pow_compact_estimate
    {T : E →L[ℂ] E} {K : E →L[ℂ] F} {n : ℕ} {a b : ℝ}
    (hn : 1 ≤ n) (ha : 0 ≤ a) (hK : IsCompactOperator K)
    (hbound : ∀ x : E, ‖(T ^ n) x‖ ≤ a * ‖x‖ + b * ‖K x‖) :
    T.essentialSpectralRadiusReal ^ n ≤ a := by
  have hle := essentialSpectralRadiusReal_le_of_pow_compact_estimate hn ha hK hbound
  have hn0 : n ≠ 0 := by omega
  calc
    T.essentialSpectralRadiusReal ^ n ≤ (a ^ (1 / (n : ℝ))) ^ n :=
      pow_le_pow_left₀ (essentialSpectralRadiusReal_nonneg T) hle n
    _ = a := by rw [one_div, Real.rpow_inv_natCast_pow ha hn0]

/-- **Asymptotic Hennion bound (`∀ b > r` form)**: if `0 ≤ r` and for every `b > r` there exist
`n ≥ 1`, `C : ℝ`, and a compact operator `K : E →L[ℂ] F` with
`‖(T ^ n) x‖ ≤ b ^ n * ‖x‖ + C * ‖K x‖` for all `x : E`, then
`T.essentialSpectralRadiusReal ≤ r`. -/
theorem essentialSpectralRadiusReal_le_of_forall_gt_compact_estimate
    {T : E →L[ℂ] E} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ b > r, ∃ (n : ℕ) (C : ℝ) (K : E →L[ℂ] F),
      1 ≤ n ∧ IsCompactOperator K ∧ ∀ x : E, ‖(T ^ n) x‖ ≤ b ^ n * ‖x‖ + C * ‖K x‖) :
    T.essentialSpectralRadiusReal ≤ r := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  obtain ⟨n, C, K, hn, hK, hbound⟩ := h b hb
  have hb0 : 0 ≤ b := hr.trans hb.le
  have hle := essentialSpectralRadiusReal_le_of_pow_compact_estimate hn (pow_nonneg hb0 n) hK hbound
  have hn0 : n ≠ 0 := by omega
  rwa [one_div, Real.pow_rpow_inv_natCast hb0 hn0] at hle

/-- **Sequence-limit form of Hennion's theorem**: if for every `n ≥ 1` there exist `a n ≥ 0`,
`b n : ℝ`, and a compact operator `K n : E →L[ℂ] F` with
`‖(T ^ n) x‖ ≤ a n * ‖x‖ + b n * ‖K n x‖` for all `x : E`, and
`(a n) ^ (1 / n) → r`, then `T.essentialSpectralRadiusReal ≤ r`. -/
theorem essentialSpectralRadiusReal_le_of_tendsto_pow_compact_estimate
    {T : E →L[ℂ] E} {a b : ℕ → ℝ} {K : ℕ → (E →L[ℂ] F)} {r : ℝ}
    (ha : ∀ n ≥ 1, 0 ≤ a n) (hK : ∀ n ≥ 1, IsCompactOperator (K n))
    (hbound : ∀ n ≥ 1, ∀ x : E, ‖(T ^ n) x‖ ≤ a n * ‖x‖ + b n * ‖K n x‖)
    (hlim : Tendsto (fun n : ℕ ↦ (a n) ^ (1 / (n : ℝ))) atTop (𝓝 r)) :
    T.essentialSpectralRadiusReal ≤ r :=
  ge_of_tendsto hlim <| eventually_atTop.mpr ⟨1, fun n hn ↦
    essentialSpectralRadiusReal_le_of_pow_compact_estimate hn (ha n hn) (hK n hn) (hbound n hn)⟩

/-- **Single-step Doeblin--Fortet / Lasota--Yorke essential spectral radius bound**: if `0 ≤ r`,
`K : E →L[ℂ] F` is compact, and `‖T x‖ ≤ r * ‖x‖ + C * ‖K x‖` for all `x : E`, then
`T.essentialSpectralRadiusReal ≤ r`. -/
theorem essentialSpectralRadiusReal_le_of_lasotaYorke
    {T : E →L[ℂ] E} {K : E →L[ℂ] F} {r C : ℝ}
    (hr : 0 ≤ r) (hK : IsCompactOperator K)
    (hLY : ∀ x : E, ‖T x‖ ≤ r * ‖x‖ + C * ‖K x‖) :
    T.essentialSpectralRadiusReal ≤ r := by
  have h1 := essentialSpectralRadiusReal_le_of_pow_compact_estimate (n := 1) le_rfl hr hK
    (by simpa [pow_one] using hLY)
  simpa using h1

/-- **Lasota--Yorke quasi-compactness criterion**: if `0 ≤ r < 1`, `K : E →L[ℂ] F` is compact, and
`‖T x‖ ≤ r * ‖x‖ + C * ‖K x‖` for all `x : E`, then `T` is quasi-compact. -/
theorem isQuasiCompactOperator_of_lasotaYorke
    {T : E →L[ℂ] E} {K : E →L[ℂ] F} {r C : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) (hK : IsCompactOperator K)
    (hLY : ∀ x : E, ‖T x‖ ≤ r * ‖x‖ + C * ‖K x‖) :
    T.IsQuasiCompactOperator :=
  .of_le_lt_one (essentialSpectralRadiusReal_le_of_lasotaYorke hr hK hLY) hr1

end HennionComplex

/-! ### 3. Iterated Lasota--Yorke and Ehrling--Lasota--Yorke Estimates -/

section LasotaYorkeIteration

variable {𝕜 E F G H : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]

private lemma norm_apply_pow_le_of_weak_bound {T : E →L[𝕜] E} {K : E →L[𝕜] F} {M : ℝ}
    (hM : 0 ≤ M) (hweak : ∀ x : E, ‖K (T x)‖ ≤ M * ‖K x‖) :
    ∀ (n : ℕ) (x : E), ‖K ((T ^ n) x)‖ ≤ M ^ n * ‖K x‖
  | 0, x => by simp
  | n + 1, x => by
    rw [pow_succ', mul_apply_eq_comp, pow_succ']
    calc
      ‖K (T ((T ^ n) x))‖ ≤ M * ‖K ((T ^ n) x)‖ := hweak _
      _ ≤ M * (M ^ n * ‖K x‖) :=
        mul_le_mul_of_nonneg_left (norm_apply_pow_le_of_weak_bound hM hweak n x) hM
      _ = M * M ^ n * ‖K x‖ := (mul_assoc _ _ _).symm

/-- **Iterated Doeblin--Fortet / Lasota--Yorke inequality**: if `0 ≤ r`, `0 ≤ C`, `0 ≤ M`,
`‖T x‖ ≤ r * ‖x‖ + C * ‖K x‖`, and `‖K (T x)‖ ≤ M * ‖K x‖` for all `x : E`, then for every
`n : ℕ` and `x : E`,
`‖(T ^ n) x‖ ≤ r ^ n * ‖x‖ + (C * ∑ k ∈ Finset.range n, r ^ (n - 1 - k) * M ^ k) * ‖K x‖`. -/
theorem norm_pow_le_of_lasotaYorke
    {T : E →L[𝕜] E} {K : E →L[𝕜] F} {r C M : ℝ}
    (hr : 0 ≤ r) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hLY : ∀ x : E, ‖T x‖ ≤ r * ‖x‖ + C * ‖K x‖)
    (hweak : ∀ x : E, ‖K (T x)‖ ≤ M * ‖K x‖) :
    ∀ (n : ℕ) (x : E),
      ‖(T ^ n) x‖ ≤
        r ^ n * ‖x‖ + (C * ∑ k ∈ Finset.range n, r ^ (n - 1 - k) * M ^ k) * ‖K x‖
  | 0, x => by simp
  | n + 1, x => by
    have ih := norm_pow_le_of_lasotaYorke hr hC hM hLY hweak n x
    have hw := norm_apply_pow_le_of_weak_bound hM hweak n x
    have hsum :
        ∑ k ∈ Finset.range (n + 1), r ^ (n - k) * M ^ k =
          r * (∑ k ∈ Finset.range n, r ^ (n - 1 - k) * M ^ k) + M ^ n := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hklt : k < n := Finset.mem_range.mp hk
      rw [← mul_assoc, ← pow_succ', show n - 1 - k + 1 = n - k by omega]
    rw [pow_succ', mul_apply_eq_comp, Nat.add_sub_cancel, hsum]
    calc
      ‖T ((T ^ n) x)‖ ≤ r * ‖(T ^ n) x‖ + C * ‖K ((T ^ n) x)‖ := hLY _
      _ ≤ r * (r ^ n * ‖x‖ + (C * ∑ k ∈ Finset.range n, r ^ (n - 1 - k) * M ^ k) * ‖K x‖) +
            C * (M ^ n * ‖K x‖) :=
          add_le_add (mul_le_mul_of_nonneg_left ih hr) (mul_le_mul_of_nonneg_left hw hC)
      _ = r ^ (n + 1) * ‖x‖ +
            (C * (r * ∑ k ∈ Finset.range n, r ^ (n - 1 - k) * M ^ k + M ^ n)) * ‖K x‖ := by
          rw [pow_succ']; ring

/-- **Uniform-in-`n` Doeblin--Fortet / Lasota--Yorke bound**: if `0 ≤ r < 1`, `0 ≤ C`,
`‖T x‖ ≤ r * ‖x‖ + C * ‖K x‖`, and `‖K (T x)‖ ≤ ‖K x‖` for all `x : E`, then for every `n : ℕ`
and `x : E`, `‖(T ^ n) x‖ ≤ r ^ n * ‖x‖ + (C / (1 - r)) * ‖K x‖`. -/
theorem norm_pow_le_of_lasotaYorke_contraction
    {T : E →L[𝕜] E} {K : E →L[𝕜] F} {r C : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C)
    (hLY : ∀ x : E, ‖T x‖ ≤ r * ‖x‖ + C * ‖K x‖)
    (hweak : ∀ x : E, ‖K (T x)‖ ≤ ‖K x‖) (n : ℕ) (x : E) :
    ‖(T ^ n) x‖ ≤ r ^ n * ‖x‖ + (C / (1 - r)) * ‖K x‖ := by
  have hiter := norm_pow_le_of_lasotaYorke hr hC zero_le_one hLY
    (fun y ↦ by simpa using hweak y) n x
  have hgeom : ∑ k ∈ Finset.range n, r ^ (n - 1 - k) * (1 : ℝ) ^ k ≤ (1 - r)⁻¹ := by
    have hsum_eq : ∑ k ∈ Finset.range n, r ^ (n - 1 - k) * (1 : ℝ) ^ k =
        ∑ k ∈ Finset.range n, r ^ k := by
      simp_rw [one_pow, mul_one]
      exact Finset.sum_range_reflect (fun k ↦ r ^ k) n
    rw [hsum_eq, geom_sum_eq hr1.ne, inv_eq_one_div]
    have hpos : 0 < 1 - r := sub_pos.mpr hr1
    have hneg : (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) := by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
    rw [hneg]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr n]) hpos.le
  have hCsum : C * ∑ k ∈ Finset.range n, r ^ (n - 1 - k) * (1 : ℝ) ^ k ≤ C / (1 - r) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hgeom hC
  exact hiter.trans (add_le_add_right (mul_le_mul_of_nonneg_right hCsum (norm_nonneg _)) _)

/-- **Ehrling norm-weakening of a Lasota--Yorke inequality**: if `0 ≤ C`, `J : E →L[𝕜] G` is
compact, `I : G →L[𝕜] H` is injective, and `‖T x‖ ≤ r * ‖x‖ + C * ‖J x‖` for all `x : E`, then
for every `b > r` there exists `D ≥ 0` such that `‖T x‖ ≤ b * ‖x‖ + D * ‖I (J x)‖` for all
`x : E`. -/
theorem exists_lasotaYorke_comp_of_isCompactOperator
    {T : E →L[𝕜] E} {J : E →L[𝕜] G} {I : G →L[𝕜] H} {r C b : ℝ}
    (hC : 0 ≤ C) (hJ : IsCompactOperator J) (hI : Function.Injective I)
    (hLY : ∀ x : E, ‖T x‖ ≤ r * ‖x‖ + C * ‖J x‖) (hb : r < b) :
    ∃ D ≥ 0, ∀ x : E, ‖T x‖ ≤ b * ‖x‖ + D * ‖I (J x)‖ := by
  have hε : 0 < (b - r) / (C + 1) := div_pos (sub_pos.mpr hb) (by linarith)
  obtain ⟨D₀, hD₀, hEhr⟩ := hJ.exists_norm_le_mul_norm_add_mul_norm hI hε
  refine ⟨C * D₀, mul_nonneg hC hD₀, fun x ↦ ?_⟩
  have h1 : ‖T x‖ ≤ r * ‖x‖ + C * (((b - r) / (C + 1)) * ‖x‖ + D₀ * ‖I (J x)‖) :=
    (hLY x).trans (add_le_add_right (mul_le_mul_of_nonneg_left (hEhr x) hC) _)
  have hcoeff : r + C * ((b - r) / (C + 1)) ≤ b := by
    have hdiv : C * ((b - r) / (C + 1)) ≤ b - r := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < C + 1)]
      nlinarith [sub_pos.mpr hb]
    linarith
  have h2 : (r + C * ((b - r) / (C + 1))) * ‖x‖ ≤ b * ‖x‖ :=
    mul_le_mul_of_nonneg_right hcoeff (norm_nonneg x)
  linarith

/-- **Iterated Ehrling--Lasota--Yorke inequality**: if `0 ≤ r`, `0 ≤ C`, `0 ≤ M`, `J : E →L[𝕜] G`
is compact, `I : G →L[𝕜] H` is injective, `‖T x‖ ≤ r * ‖x‖ + C * ‖J x‖`, and
`‖I (J (T x))‖ ≤ M * ‖I (J x)‖` for all `x : E`, then for every `b > r` there exists `D ≥ 0` such
that for all `n : ℕ` and `x : E`,
`‖(T ^ n) x‖ ≤ b ^ n * ‖x‖ + (D * ∑ k ∈ Finset.range n, b ^ (n - 1 - k) * M ^ k) * ‖I (J x)‖`. -/
theorem exists_pow_le_of_lasotaYorke_ehrling
    {T : E →L[𝕜] E} {J : E →L[𝕜] G} {I : G →L[𝕜] H} {r C M b : ℝ}
    (hr : 0 ≤ r) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hJ : IsCompactOperator J) (hI : Function.Injective I)
    (hLY : ∀ x : E, ‖T x‖ ≤ r * ‖x‖ + C * ‖J x‖)
    (hweak : ∀ x : E, ‖I (J (T x))‖ ≤ M * ‖I (J x)‖) (hb : r < b) :
    ∃ D ≥ 0, ∀ (n : ℕ) (x : E),
      ‖(T ^ n) x‖ ≤
        b ^ n * ‖x‖ + (D * ∑ k ∈ Finset.range n, b ^ (n - 1 - k) * M ^ k) * ‖I (J x)‖ := by
  obtain ⟨D, hD, hLYb⟩ := exists_lasotaYorke_comp_of_isCompactOperator hC hJ hI hLY hb
  refine ⟨D, hD, fun n x ↦ ?_⟩
  exact norm_pow_le_of_lasotaYorke (K := I.comp J) (hr.trans hb.le) hD hM hLYb hweak n x

end LasotaYorkeIteration

section EhrlingHennionComplex

variable {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [SeminormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- **Ehrling--Lasota--Yorke--Hennion theorem**: if `0 ≤ r`, `0 ≤ C`, `0 ≤ M`, `J : E →L[ℂ] G` is
compact, `I : G →L[ℂ] H` is injective, `‖T x‖ ≤ r * ‖x‖ + C * ‖J x‖`, and
`‖I (J (T x))‖ ≤ M * ‖I (J x)‖` for all `x : E`, then `T.essentialSpectralRadiusReal ≤ r` and for
every `b > r` an iterated Lasota--Yorke inequality holds in the weaker `H`-norm. -/
theorem essentialSpectralRadiusReal_le_of_lasotaYorke_ehrling
    {T : E →L[ℂ] E} {J : E →L[ℂ] G} {I : G →L[ℂ] H} {r C M : ℝ}
    (hr : 0 ≤ r) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hJ : IsCompactOperator J) (hI : Function.Injective I)
    (hLY : ∀ x : E, ‖T x‖ ≤ r * ‖x‖ + C * ‖J x‖)
    (hweak : ∀ x : E, ‖I (J (T x))‖ ≤ M * ‖I (J x)‖) :
    T.essentialSpectralRadiusReal ≤ r ∧
      ∀ b > r, ∃ D ≥ 0, ∀ (n : ℕ) (x : E),
        ‖(T ^ n) x‖ ≤
          b ^ n * ‖x‖ + (D * ∑ k ∈ Finset.range n, b ^ (n - 1 - k) * M ^ k) * ‖I (J x)‖ := by
  have hiter : ∀ b > r, ∃ D ≥ 0, ∀ (n : ℕ) (x : E),
      ‖(T ^ n) x‖ ≤
        b ^ n * ‖x‖ + (D * ∑ k ∈ Finset.range n, b ^ (n - 1 - k) * M ^ k) * ‖I (J x)‖ :=
    fun b hb ↦ exists_pow_le_of_lasotaYorke_ehrling hr hC hM hJ hI hLY hweak hb
  refine ⟨?_, hiter⟩
  refine essentialSpectralRadiusReal_le_of_forall_gt_compact_estimate (F := H) hr fun b hb ↦ ?_
  obtain ⟨D, -, hDb⟩ := hiter b hb
  refine ⟨1, D * ∑ k ∈ Finset.range 1, b ^ (1 - 1 - k) * M ^ k, I.comp J, le_rfl,
    hJ.clm_comp I, fun x ↦ hDb 1 x⟩

/-- **Ionescu-Tulcea--Marinescu / Ehrling quasi-compactness and power-boundedness**: if
`0 ≤ r < 1`, `0 ≤ C`, `J : E →L[ℂ] G` is compact, `I : G →L[ℂ] H` is injective,
`‖T x‖ ≤ r * ‖x‖ + C * ‖J x‖`, and `‖I (J (T x))‖ ≤ ‖I (J x)‖` for all `x : E`, then
`T.essentialSpectralRadiusReal ≤ r`, `T` is quasi-compact, `T` is power-bounded, and
`gelfandRadius T ≤ 1`. -/
theorem isQuasiCompactOperator_and_powerBounded_of_lasotaYorke_ehrling
    {T : E →L[ℂ] E} {J : E →L[ℂ] G} {I : G →L[ℂ] H} {r C : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C)
    (hJ : IsCompactOperator J) (hI : Function.Injective I)
    (hLY : ∀ x : E, ‖T x‖ ≤ r * ‖x‖ + C * ‖J x‖)
    (hweak : ∀ x : E, ‖I (J (T x))‖ ≤ ‖I (J x)‖) :
    T.essentialSpectralRadiusReal ≤ r ∧
      T.IsQuasiCompactOperator ∧
      (∃ B ≥ 0, ∀ n : ℕ, ‖T ^ n‖ ≤ B) ∧
      gelfandRadius T ≤ 1 := by
  have hesr : T.essentialSpectralRadiusReal ≤ r :=
    (essentialSpectralRadiusReal_le_of_lasotaYorke_ehrling hr hC zero_le_one hJ hI hLY
      (fun x ↦ by simpa using hweak x)).1
  set b : ℝ := (r + 1) / 2
  have hrb : r < b := by dsimp only [b]; linarith
  have hb0 : 0 ≤ b := hr.trans hrb.le
  have hb1 : b < 1 := by dsimp only [b]; linarith
  obtain ⟨D, hD, hLYb⟩ := exists_lasotaYorke_comp_of_isCompactOperator hC hJ hI hLY hrb
  set B : ℝ := 1 + (D / (1 - b)) * ‖I.comp J‖
  have hB : 0 ≤ B := by
    have hpos : 0 < 1 - b := sub_pos.mpr hb1
    positivity
  have hpowB : ∀ n : ℕ, ‖T ^ n‖ ≤ B := fun n ↦ opNorm_le_bound _ hB fun x ↦ by
    have h1 := norm_pow_le_of_lasotaYorke_contraction (K := I.comp J) hb0 hb1 hD hLYb hweak n x
    have hbn : b ^ n ≤ 1 := pow_le_one₀ hb0 hb1.le
    have hIJ : ‖I (J x)‖ ≤ ‖I.comp J‖ * ‖x‖ := (I.comp J).le_opNorm x
    have hdiv : 0 ≤ D / (1 - b) := div_nonneg hD (sub_pos.mpr hb1).le
    calc
      ‖(T ^ n) x‖ ≤ b ^ n * ‖x‖ + (D / (1 - b)) * ‖I (J x)‖ := h1
      _ ≤ 1 * ‖x‖ + (D / (1 - b)) * (‖I.comp J‖ * ‖x‖) :=
        add_le_add (mul_le_mul_of_nonneg_right hbn (norm_nonneg x))
          (mul_le_mul_of_nonneg_left hIJ hdiv)
      _ = B * ‖x‖ := by dsimp only [B]; ring
  have hgr : gelfandRadius T ≤ 1 := by
    have hB1 : 0 < B + 1 := by linarith
    have hlim : Tendsto (fun n : ℕ ↦ (B + 1) ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) :=
      ((Real.continuous_const_rpow hB1.ne').tendsto' 0 1 (Real.rpow_zero _)).comp
        tendsto_inv_atTop_nhds_zero_nat
    refine le_of_tendsto_of_tendsto (tendsto_gelfandRadius T) hlim (Eventually.of_forall fun n ↦ ?_)
    exact Real.rpow_le_rpow (norm_nonneg _) ((hpowB n).trans (by linarith))
      (inv_nonneg.mpr (Nat.cast_nonneg n))
  exact ⟨hesr, .of_le_lt_one hesr hr1, ⟨B, hB, hpowB⟩, hgr⟩

end EhrlingHennionComplex

/-! ### 4. Real Banach Space Complexification Lifting -/

section RealComplexification

open TauCeti TauCeti.Complexification

/-- **Exact Taylor-norm lifting of two-term operator estimates**: if `0 ≤ a`, `0 ≤ b`, and
`‖S x‖ ≤ a * ‖x‖ + b * ‖K x‖` for all `x : E`, then
`‖S.complexify z‖ ≤ a * ‖z‖ + b * ‖K.complexify z‖` for all `z : Complexification E` with no loss
in either constant. -/
theorem norm_complexify_le_add_norm_complexify
    {E F G : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    [SeminormedAddCommGroup G] [NormedSpace ℝ G]
    {S : E →L[ℝ] G} {K : E →L[ℝ] F} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbound : ∀ x : E, ‖S x‖ ≤ a * ‖x‖ + b * ‖K x‖) (z : Complexification E) :
    ‖S.complexify z‖ ≤ a * ‖z‖ + b * ‖K.complexify z‖ := by
  refine norm_le_iff.mpr fun w ↦ ?_
  have hSre : ((w : ℂ) • S.complexify z).re = S (((w : ℂ) • z).re) := by
    rw [← map_smul, complexify_apply_re]
  have hKre : ((w : ℂ) • K.complexify z).re = K (((w : ℂ) • z).re) := by
    rw [← map_smul, complexify_apply_re]
  rw [hSre]
  calc
    ‖S (((w : ℂ) • z).re)‖ ≤ a * ‖((w : ℂ) • z).re‖ + b * ‖K (((w : ℂ) • z).re)‖ :=
      hbound _
    _ = a * ‖((w : ℂ) • z).re‖ + b * ‖((w : ℂ) • K.complexify z).re‖ := by rw [hKre]
    _ ≤ a * ‖z‖ + b * ‖K.complexify z‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (norm_circle_smul_re_le w z) ha)
        (mul_le_mul_of_nonneg_left (norm_circle_smul_re_le w (K.complexify z)) hb)

/-- Complexification of a bounded real linear map is injective if and only if the original map is
injective. -/
@[simp]
theorem injective_complexify_iff
    {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] {I : E →L[ℝ] F} :
    Function.Injective I.complexify ↔ Function.Injective I := by
  refine ⟨fun hinj x y hxy ↦ ?_, fun hinj z w hzw ↦ ?_⟩
  · have h : I.complexify (ofReal x) = I.complexify (ofReal y) := by simp [hxy]
    simpa using congrArg Complexification.re (hinj h)
  · exact Complexification.ext
      (hinj (by simpa using congrArg Complexification.re hzw))
      (hinj (by simpa using congrArg Complexification.im hzw))

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]
  [SeminormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- **Real-Banach Hennion theorem (complexification form)**: if `1 ≤ n`, `0 ≤ a`,
`K : E →L[ℝ] F` is compact, and `‖(T ^ n) x‖ ≤ a * ‖x‖ + b * ‖K x‖` for all `x : E`, then
`T.complexify.essentialSpectralRadiusReal ≤ a ^ (1 / (n : ℝ))`. -/
theorem essentialSpectralRadiusReal_complexify_le_of_pow_compact_estimate
    {T : E →L[ℝ] E} {K : E →L[ℝ] F} {n : ℕ} {a b : ℝ}
    (hn : 1 ≤ n) (ha : 0 ≤ a) (hK : IsCompactOperator K)
    (hbound : ∀ x : E, ‖(T ^ n) x‖ ≤ a * ‖x‖ + b * ‖K x‖) :
    T.complexify.essentialSpectralRadiusReal ≤ a ^ (1 / (n : ℝ)) := by
  have hbound' : ∀ x : E, ‖(T ^ n) x‖ ≤ a * ‖x‖ + max b 0 * ‖K x‖ := fun x ↦
    (hbound x).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_left b 0) (norm_nonneg _)) _)
  refine essentialSpectralRadiusReal_le_of_pow_compact_estimate (b := max b 0) hn ha hK.complexify
    fun z ↦ ?_
  rw [← complexify_pow]
  exact norm_complexify_le_add_norm_complexify ha (le_max_right b 0) hbound' z

/-- **Real-Banach Hennion theorem (Calkin Gelfand radius form)**: under the compact-error bound
`‖(T ^ n) x‖ ≤ a * ‖x‖ + b * ‖K x‖` on a real Banach space `E`,
`gelfandRadius (calkinMk ℝ E T) ≤ a ^ (1 / (n : ℝ))`. -/
theorem gelfandRadius_calkinMk_le_of_pow_compact_estimate
    {T : E →L[ℝ] E} {K : E →L[ℝ] F} {n : ℕ} {a b : ℝ}
    (hn : 1 ≤ n) (ha : 0 ≤ a) (hK : IsCompactOperator K)
    (hbound : ∀ x : E, ‖(T ^ n) x‖ ≤ a * ‖x‖ + b * ‖K x‖) :
    gelfandRadius (calkinMk ℝ E T) ≤ a ^ (1 / (n : ℝ)) := by
  rw [← gelfandRadius_calkinMk_complexify T, ← essentialSpectralRadiusReal_def]
  exact essentialSpectralRadiusReal_complexify_le_of_pow_compact_estimate hn ha hK hbound

/-- **Real-Banach Lasota--Yorke--Hennion bound**: if `0 ≤ r`, `K : E →L[ℝ] F` is compact, and
`‖T x‖ ≤ r * ‖x‖ + C * ‖K x‖` for all `x : E`, then
`T.complexify.essentialSpectralRadiusReal ≤ r`. -/
theorem essentialSpectralRadiusReal_complexify_le_of_lasotaYorke
    {T : E →L[ℝ] E} {K : E →L[ℝ] F} {r C : ℝ}
    (hr : 0 ≤ r) (hK : IsCompactOperator K)
    (hLY : ∀ x : E, ‖T x‖ ≤ r * ‖x‖ + C * ‖K x‖) :
    T.complexify.essentialSpectralRadiusReal ≤ r := by
  have h1 := essentialSpectralRadiusReal_complexify_le_of_pow_compact_estimate (n := 1) le_rfl hr
    hK (by simpa [pow_one] using hLY)
  simpa using h1

/-- **Real-Banach Ehrling--Lasota--Yorke--Hennion theorem**: if `0 ≤ r`, `0 ≤ C`, `0 ≤ M`,
`J : E →L[ℝ] G` is compact, `I : G →L[ℝ] H` is injective, `‖T x‖ ≤ r * ‖x‖ + C * ‖J x‖`, and
`‖I (J (T x))‖ ≤ M * ‖I (J x)‖` for all `x : E`, then
`T.complexify.essentialSpectralRadiusReal ≤ r` and for every `b > r` an iterated Lasota--Yorke
inequality holds on `E` in the weaker `H`-norm. -/
theorem essentialSpectralRadiusReal_complexify_le_of_lasotaYorke_ehrling
    {T : E →L[ℝ] E} {J : E →L[ℝ] G} {I : G →L[ℝ] H} {r C M : ℝ}
    (hr : 0 ≤ r) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hJ : IsCompactOperator J) (hI : Function.Injective I)
    (hLY : ∀ x : E, ‖T x‖ ≤ r * ‖x‖ + C * ‖J x‖)
    (hweak : ∀ x : E, ‖I (J (T x))‖ ≤ M * ‖I (J x)‖) :
    T.complexify.essentialSpectralRadiusReal ≤ r ∧
      ∀ b > r, ∃ D ≥ 0, ∀ (n : ℕ) (x : E),
        ‖(T ^ n) x‖ ≤
          b ^ n * ‖x‖ + (D * ∑ k ∈ Finset.range n, b ^ (n - 1 - k) * M ^ k) * ‖I (J x)‖ := by
  refine ⟨essentialSpectralRadiusReal_complexify_le_of_lasotaYorke hr hJ hLY, fun b hb ↦
    exists_pow_le_of_lasotaYorke_ehrling hr hC hM hJ hI hLY hweak hb⟩

/-- **Real-Banach Ionescu-Tulcea--Marinescu / Ehrling quasi-compactness and power-boundedness**:
under the real Ehrling--Lasota--Yorke contraction hypotheses (`0 ≤ r < 1`), `T.complexify` is
quasi-compact with `T.complexify.essentialSpectralRadiusReal ≤ r`, `T` is power-bounded, and
`gelfandRadius T ≤ 1`. -/
theorem isQuasiCompactOperator_complexify_and_powerBounded_of_lasotaYorke_ehrling
    {T : E →L[ℝ] E} {J : E →L[ℝ] G} {I : G →L[ℝ] H} {r C : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C)
    (hJ : IsCompactOperator J) (hI : Function.Injective I)
    (hLY : ∀ x : E, ‖T x‖ ≤ r * ‖x‖ + C * ‖J x‖)
    (hweak : ∀ x : E, ‖I (J (T x))‖ ≤ ‖I (J x)‖) :
    T.complexify.essentialSpectralRadiusReal ≤ r ∧
      T.complexify.IsQuasiCompactOperator ∧
      (∃ B ≥ 0, ∀ n : ℕ, ‖T ^ n‖ ≤ B) ∧
      gelfandRadius T ≤ 1 := by
  have hweakC : ∀ z : Complexification E,
      ‖I.complexify (J.complexify (T.complexify z))‖ ≤ ‖I.complexify (J.complexify z)‖ := by
    intro z
    have h1 := norm_complexify_le_add_norm_complexify (S := (I.comp J).comp T) (K := I.comp J)
      le_rfl zero_le_one (fun x ↦ by simpa using hweak x) z
    simpa only [complexify_comp, comp_apply, zero_mul, zero_add, one_mul] using h1
  obtain ⟨hesr, hqc, ⟨B, hB, hpowB⟩, hgr⟩ :=
    isQuasiCompactOperator_and_powerBounded_of_lasotaYorke_ehrling hr hr1 hC hJ.complexify
      (injective_complexify_iff.mpr hI)
      (norm_complexify_le_add_norm_complexify hr hC hLY) hweakC
  refine ⟨hesr, hqc, ⟨B, hB, fun n ↦ ?_⟩, ?_⟩
  · simpa only [← complexify_pow, norm_complexify] using hpowB n
  · rwa [gelfandRadius_complexify] at hgr

end RealComplexification

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

open TauCeti

/-- **Complex `[Nontrivial]` non-vacuity and sharpness witness**: on `lp (fun _ : ℕ ↦ ℂ) 2`, for
every `r ≥ 0`, `T = r • 1 + rankOneProj e₀` satisfies a Lasota--Yorke inequality with nonzero
compact error term `rankOneProj e₀`, has `‖T‖ ≥ r + 1 > r`, and attains Hennion's bound
`T.essentialSpectralRadiusReal = r` with equality. -/
theorem hennion_l2Complex_witness {r : ℝ} (hr : 0 ≤ r) :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    ∃ (T K : H →L[ℂ] H),
      IsCompactOperator K ∧ K ≠ 0 ∧
      (∀ x : H, ‖T x‖ ≤ r * ‖x‖ + 1 * ‖K x‖) ∧
      T.essentialSpectralRadiusReal = r ∧
      r + 1 ≤ ‖T‖ := by
  intro H
  let e₀ : H := lp.single 2 0 (1 : ℂ)
  have he₀ : ‖e₀‖ = 1 := by dsimp only [e₀]; rw [lp.norm_single (by norm_num), norm_one]
  let K : H →L[ℂ] H := rankOneProj e₀
  let T : H →L[ℂ] H := (r : ℂ) • ContinuousLinearMap.id ℂ H + K
  have hK_cpt : IsCompactOperator K := isCompactOperator_rankOneProj e₀
  have hKe₀ : K e₀ = e₀ := by simp [K, rankOneProj_apply, inner_self_eq_norm_sq_to_K, he₀]
  have hK_ne : K ≠ 0 := fun h0 ↦ by
    have h1 : (0 : H) = e₀ := by simpa [h0] using hKe₀
    have : (0 : ℝ) = 1 := by simpa [he₀] using congrArg norm h1
    norm_num at this
  have hLY : ∀ x : H, ‖T x‖ ≤ r * ‖x‖ + 1 * ‖K x‖ := fun x ↦ by
    calc
      ‖T x‖ = ‖(r : ℂ) • x + K x‖ := rfl
      _ ≤ ‖(r : ℂ) • x‖ + ‖K x‖ := norm_add_le _ _
      _ = r * ‖x‖ + 1 * ‖K x‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr, one_mul]
  have hinf : ¬ FiniteDimensional ℂ H :=
    nontrivial_calkinAlgebra_iff.mp instNontrivialCalkinAlgebraL2Complex
  have hesr : T.essentialSpectralRadiusReal = r := by
    rw [show T = (r : ℂ) • ContinuousLinearMap.id ℂ H + K from rfl,
      essentialSpectralRadiusReal_add_of_isCompactOperator _ hK_cpt,
      essentialSpectralRadiusReal_smul, essentialSpectralRadiusReal_id hinf,
      Complex.norm_real, Real.norm_of_nonneg hr, mul_one]
  have hnorm : r + 1 ≤ ‖T‖ := by
    have hTe₀ : T e₀ = ((r + 1 : ℝ) : ℂ) • e₀ := by
      simp only [T, add_apply, smul_apply, id_apply, hKe₀, Complex.ofReal_add, Complex.ofReal_one,
        add_smul, one_smul]
    have hle := T.le_opNorm e₀
    rw [hTe₀, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith), he₀, mul_one,
      mul_one] at hle
    exact hle
  exact ⟨T, K, hK_cpt, hK_ne, hLY, hesr, hnorm⟩

/-- **Real complexification `[Nontrivial]` witness**: on `lp (fun _ : ℕ ↦ ℝ) 2`, for every
`r ≥ 0`, `T = r • 1 + rankOneProj_ℝ e₀` satisfies a real Lasota--Yorke inequality with nonzero
compact error term `K`, has `r + 1 ≤ ‖T‖`, and attains
`T.complexify.essentialSpectralRadiusReal = gelfandRadius (calkinMk ℝ E T) = r`. -/
theorem hennion_l2Real_complexify_witness {r : ℝ} (hr : 0 ≤ r) :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    ∃ (T K : E →L[ℝ] E),
      IsCompactOperator K ∧ K ≠ 0 ∧
      (∀ x : E, ‖T x‖ ≤ r * ‖x‖ + 1 * ‖K x‖) ∧
      T.complexify.essentialSpectralRadiusReal = r ∧
      gelfandRadius (calkinMk ℝ E T) = r ∧
      r + 1 ≤ ‖T‖ := by
  intro E
  let e₀ : E := lp.single 2 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by dsimp only [e₀]; rw [lp.norm_single (by norm_num), norm_one]
  let K : E →L[ℝ] E := ContinuousLinearMap.smulRight (innerSL ℝ e₀) e₀
  let T : E →L[ℝ] E := r • ContinuousLinearMap.id ℝ E + K
  have hK_cpt : IsCompactOperator K := by
    have hle : LinearMap.range K.toLinearMap ≤ Submodule.span ℝ ({e₀} : Set E) := by
      rintro _ ⟨x, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have : FiniteDimensional ℝ (LinearMap.range K.toLinearMap) :=
      Submodule.finiteDimensional_of_le hle
    exact LinearMap.HasFiniteRange.isCompactOperator (Module.Finite.iff_fg.mp inferInstance)
  have hKe₀ : K e₀ = e₀ := by
    simp [K, inner_self_eq_norm_sq_to_K, he₀]
  have hK_ne : K ≠ 0 := fun h0 ↦ by
    have h1 : (0 : E) = e₀ := by simpa [h0] using hKe₀
    have : (0 : ℝ) = 1 := by simpa [he₀] using congrArg norm h1
    norm_num at this
  have hLY : ∀ x : E, ‖T x‖ ≤ r * ‖x‖ + 1 * ‖K x‖ := fun x ↦ by
    calc
      ‖T x‖ = ‖r • x + K x‖ := rfl
      _ ≤ ‖r • x‖ + ‖K x‖ := norm_add_le _ _
      _ = r * ‖x‖ + 1 * ‖K x‖ := by rw [norm_smul, Real.norm_of_nonneg hr, one_mul]
  have hid_esr :
      (ContinuousLinearMap.id ℂ (Complexification E)).essentialSpectralRadiusReal = 1 := by
    rw [essentialSpectralRadiusReal_def, ← complexify_id]
    exact l2Real_id_complexify_witness.2.2
  have hesr : T.complexify.essentialSpectralRadiusReal = r := by
    have hTc :
        T.complexify = (r : ℂ) • ContinuousLinearMap.id ℂ (Complexification E) + K.complexify := by
      simp [T]
    rw [hTc, essentialSpectralRadiusReal_add_of_isCompactOperator _ hK_cpt.complexify,
      essentialSpectralRadiusReal_smul, hid_esr,
      Complex.norm_real, Real.norm_of_nonneg hr, mul_one]
  have hgr : gelfandRadius (calkinMk ℝ E T) = r := by
    rw [← gelfandRadius_calkinMk_complexify T, ← essentialSpectralRadiusReal_def]
    exact hesr
  have hnorm : r + 1 ≤ ‖T‖ := by
    have hTe₀ : T e₀ = (r + 1) • e₀ := by simp [T, hKe₀, add_smul]
    have hle := T.le_opNorm e₀
    rw [hTe₀, norm_smul, Real.norm_of_nonneg (by linarith), he₀, mul_one, mul_one] at hle
    exact hle
  exact ⟨T, K, hK_cpt, hK_ne, hLY, hesr, hgr, hnorm⟩

/-- **Sharpness counterexample for compactness**: on `lp (fun _ : ℕ ↦ ℂ) 2`, taking `T = K = id`
satisfies `‖T x‖ ≤ 0 * ‖x‖ + 1 * ‖K x‖` for all `x` (with `K` non-compact), yet
`T.essentialSpectralRadiusReal = 1 > 0`, showing that `IsCompactOperator K` cannot be dropped from
Hennion's theorem. -/
theorem hennion_compactness_sharp_witness :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    ∃ (T K : H →L[ℂ] H),
      ¬ IsCompactOperator K ∧
      (∀ x : H, ‖T x‖ ≤ 0 * ‖x‖ + 1 * ‖K x‖) ∧
      0 < T.essentialSpectralRadiusReal := by
  intro H
  have hinf : ¬ FiniteDimensional ℂ H :=
    nontrivial_calkinAlgebra_iff.mp instNontrivialCalkinAlgebraL2Complex
  refine ⟨ContinuousLinearMap.id ℂ H, ContinuousLinearMap.id ℂ H, ?_, fun x ↦ by simp, ?_⟩
  · rw [coe_id', isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ) (E := H)]
    exact hinf
  · rw [essentialSpectralRadiusReal_id hinf]
    exact zero_lt_one

end Witnesses

end ContinuousLinearMap

end
