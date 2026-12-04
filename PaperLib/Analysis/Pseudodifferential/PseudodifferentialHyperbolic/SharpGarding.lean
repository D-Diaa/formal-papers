/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Analysis.Pseudodifferential.Quantization
public import TauCeti.Analysis.Pseudodifferential.Symbol.Frequency
public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz

import PaperLib.Analysis.PseudodifferentialHyperbolic.Garding.GramSum
import PaperLib.Analysis.PseudodifferentialHyperbolic.Garding.UniformCalculus
import PaperLib.Analysis.PseudodifferentialHyperbolic.SharpGarding.FriedrichsOperator
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The Lax–Nirenberg and Hörmander Sharp Gårding Inequality

This module establishes the Lax–Nirenberg / Hörmander sharp Gårding inequality for uniform
first-order pseudodifferential systems `P ∈ S¹_{\mathrm{unif}}(ℝⁿ; 𝓛(V, V))` on
finite-dimensional complex Hilbert spaces, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) via Friedrichs symmetrization and the
Calderón–Vaillancourt `S⁰_{0,0}` `L²` bound, together with elementary base cases, standard
corollaries, and hypothesis-sharpness counterexamples.

## Main results

* `PaperLib.Analysis.Pseudodifferential.sharpGarding_ofFrequency_of_highFreq_nonneg`,
  `PaperLib.Analysis.Pseudodifferential.sharpGarding_ofSpatial_nonneg`,
  `PaperLib.Analysis.Pseudodifferential.sharpGarding_ofSpatial_bound`,
  `PaperLib.Analysis.Pseudodifferential.sharpGarding_ofSpatial_norm_le`,
  `PaperLib.Analysis.Pseudodifferential.sharpGarding_of_order_zero`: base cases for
  high-frequency nonnegative frequency-only symbols, spatial `C^∞_b` symbols, and uniform
  order-`0` symbols.
* `PaperLib.Analysis.Pseudodifferential.laxNirenberg_matrix_sharpGarding`: Lax–Nirenberg /
  Hörmander sharp Gårding inequality for first-order systems on finite-dimensional complex Hilbert
  spaces.
* `PaperLib.Analysis.Pseudodifferential.hormander_scalar_sharpGarding`,
  `PaperLib.Analysis.Pseudodifferential.laxNirenberg_matrix_sharpGarding_fin`,
  `PaperLib.Analysis.Pseudodifferential.sharpGarding_shifted`,
  `PaperLib.Analysis.Pseudodifferential.sharpGarding_elliptic_coercive`,
  `PaperLib.Analysis.Pseudodifferential.sharpGarding_monotone`,
  `PaperLib.Analysis.Pseudodifferential.sharpGarding_global_nonneg`: scalar specialization,
  `M × M` matrix systems, shifted bounds, `H^{1/2}` elliptic coercivity, monotonicity modulo `L²`,
  and global nonnegativity.
* `PaperLib.Analysis.Pseudodifferential.not_sharpGarding_neg_besselPotential_one`,
  `PaperLib.Analysis.Pseudodifferential.not_sharpGarding_of_lowFreq_nonneg`,
  `PaperLib.Analysis.Pseudodifferential.exists_nonneg_symbol_neg_quadraticForm`:
  hypothesis-sharpness counterexamples showing that high-frequency positivity cannot be dropped or
  restricted to a bounded ball and that the `-C ‖u‖_{L²}²` error term cannot be replaced by `0`.

## References

* L. Hörmander, *Pseudo-differential operators and non-elliptic boundary problems* (1966), Annals of
  Mathematics 83(1), 129--209, Theorem 1.3.3, doi:10.2307/1970473.
* P. D. Lax and L. Nirenberg, *On stability for difference schemes; a sharp form of Gårding's
  inequality* (1966), Communications on Pure and Applied Mathematics 19(4), 473--492, Section 3,
  doi:10.1002/cpa.3160190409.
* M. E. Taylor, *Pseudodifferential Operators* (1981), Princeton Mathematical Series 34, Ch. VII,
  §2, ISBN 0-691-08282-0.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III: Pseudo-Differential
  Operators* (1985), Grundlehren der mathematischen Wissenschaften 274, Theorem 18.1.14, ISBN
  3-540-13828-5.
* [M. E. Taylor, *Partial Differential Equations I: Basic Theory*][taylorPDE1] (2011), Applied
  Mathematical Sciences 115, Ch. 0 & Ch. 4, doi:10.1007/978-1-4419-7055-8, ISBN 978-1-4419-7054-1,
  MR2744150.

## Tags

pseudodifferential operators, sharp Gårding inequality, Lax–Nirenberg, Hörmander, Friedrichs
symmetrization, elliptic coercivity
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform Finset Metric Set Filter TauCeti TauCeti.Symbol
open scoped ContDiff RealInnerProductSpace InnerProductSpace SchwartzMap BesselPotentialSpace
  ENNReal LineDeriv Topology

namespace PaperLib.Analysis.Pseudodifferential

section Helpers

private lemma re_ofReal_mul_inner_self {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (c : ℝ) (x : U) : ((c : ℂ) * ⟪x, x⟫_ℂ).re = c * ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K, sq, sq]; simp

private lemma re_integral_inner_quantize_eq {n : ℕ} {m : ℝ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {a : Symbol n V V m} (ha : a.IsUniform)
    (u : 𝓢(CoordinateSpace n, V)) :
    (∫ x, ⟪quantizeSchwartzValue a.coefficient u x, u x⟫_ℂ).re =
      ∫ x, (⟪quantizeSchwartzValue a.coefficient u x, u x⟫_ℂ).re :=
  (integral_re ((L2.integrable_inner (𝕜 := ℂ) ((quantizeUniformCLM a ha u).toLp 2 volume)
    (u.toLp 2 volume)).congr (by
      filter_upwards [(quantizeUniformCLM a ha u).coeFn_toLp 2 volume, u.coeFn_toLp 2 volume]
        with x h₁ h₂; rw [h₁, h₂, quantizeUniformCLM_apply]))).symm

private lemma re_integral_inner_quantize_neg {n : ℕ} {m : ℝ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {a : Symbol n V V m} (ha : a.IsUniform)
    (u : 𝓢(CoordinateSpace n, V)) :
    (∫ x, ⟪quantizeSchwartzValue (-a).coefficient u x, u x⟫_ℂ).re =
      -(∫ x, ⟪quantizeSchwartzValue a.coefficient u x, u x⟫_ℂ).re := by
  have h0 := integral_inner_quantize_sub (isUniform_zero (n := n) (V := V) (m := m)) ha u
  rw [zero_sub] at h0
  simp only [h0, coefficient_zero, quantizeSchwartzValue_zero_left, inner_zero_left,
    integral_zero, zero_sub, Complex.neg_re]

private lemma integral_re_inner_const_id {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (c : ℝ) (u : 𝓢(CoordinateSpace n, V)) :
    (∫ x, ⟪quantizeSchwartzValue
      (Symbol.const ((c : ℂ) • ContinuousLinearMap.id ℂ V)).coefficient u x, u x⟫_ℂ).re =
      c * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 := by
  rw [show ∫ x, ⟪quantizeSchwartzValue
      (Symbol.const ((c : ℂ) • ContinuousLinearMap.id ℂ V)).coefficient u x, u x⟫_ℂ =
      (c : ℂ) * ⟪u.toLp 2 volume, u.toLp 2 volume⟫_ℂ by
    rw [SchwartzMap.inner_toL2_toL2_eq (μ := volume), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [← quantizeUniformCLM_apply _ (isUniform_const _), quantizeUniformCLM_const,
        SchwartzMap.postcompCLM_apply, smul_apply, ContinuousLinearMap.id_apply, inner_smul_left,
        Complex.conj_ofReal]), re_ofReal_mul_inner_self]

private lemma norm_toLp_two_sq_eq_integral {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (u : 𝓢(CoordinateSpace n, V)) :
    ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 =
      ∫ x : CoordinateSpace n, ‖u x‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  exact integral_congr_ae (by filter_upwards [u.coeFn_toLp 2 volume] with x hx; rw [hx])

private lemma fourierTransformₗᵢ_toLp_eq {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (u : 𝓢(CoordinateSpace n, V)) :
    (Lp.fourierTransformₗᵢ (CoordinateSpace n) V) (u.toLp 2 volume) = (𝓕 u).toLp 2 volume :=
  SchwartzMap.toLp_fourier_eq u

private lemma norm_toLp_two_sq_eq_integral_fourier {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (u : 𝓢(CoordinateSpace n, V)) :
    ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 =
      ∫ ζ : CoordinateSpace n, ‖𝓕 u ζ‖ ^ 2 := by
  rw [← (Lp.fourierTransformₗᵢ (CoordinateSpace n) V).norm_map, fourierTransformₗᵢ_toLp_eq,
    norm_toLp_two_sq_eq_integral]

private lemma re_integral_inner_quantize_snd_eq {n : ℕ} {m : ℝ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {a : Symbol n V V m}
    {b : CoordinateSpace n → V →L[ℂ] V} (hcoeff : a.coefficient = fun p ↦ b p.2)
    (hb : b.HasTemperateGrowth) (u : 𝓢(CoordinateSpace n, V)) :
    (∫ x, ⟪quantizeSchwartzValue a.coefficient u x, u x⟫_ℂ).re =
      ∫ ζ : CoordinateSpace n, (⟪b ((2 * π) • ζ) (𝓕 u ζ), 𝓕 u ζ⟫_ℂ).re ∧
      Integrable fun ζ : CoordinateSpace n ↦ (⟪b ((2 * π) • ζ) (𝓕 u ζ), 𝓕 u ζ⟫_ℂ).re := by
  let Bu := quantizeFrequencyCLM b u
  have hint : Integrable fun ζ : CoordinateSpace n ↦ ⟪𝓕 Bu ζ, 𝓕 u ζ⟫_ℂ :=
    (L2.integrable_inner (𝕜 := ℂ) ((𝓕 Bu).toLp 2 volume) ((𝓕 u).toLp 2 volume)).congr
      (by filter_upwards [(𝓕 Bu).coeFn_toLp 2 volume, (𝓕 u).coeFn_toLp 2 volume] with ζ h₁ h₂
          rw [h₁, h₂])
  have hint_eq : (fun ζ : CoordinateSpace n ↦ (⟪𝓕 Bu ζ, 𝓕 u ζ⟫_ℂ).re) =
      fun ζ : CoordinateSpace n ↦ (⟪b ((2 * π) • ζ) (𝓕 u ζ), 𝓕 u ζ⟫_ℂ).re :=
    funext fun ζ ↦ by dsimp only [Bu]; rw [fourier_quantizeFrequencyCLM_apply hb u ζ]
  refine ⟨?_, hint_eq ▸ (Complex.reCLM.integrable_comp hint)⟩
  rw [show ∫ x, ⟪quantizeSchwartzValue a.coefficient u x, u x⟫_ℂ = ∫ ζ, ⟪𝓕 Bu ζ, 𝓕 u ζ⟫_ℂ by
      rw [show ∫ x, ⟪quantizeSchwartzValue a.coefficient u x, u x⟫_ℂ = ∫ x, ⟪Bu x, u x⟫_ℂ from
          integral_congr_ae (.of_forall fun x ↦ by
            dsimp only [Bu]; rw [hcoeff, quantizeSchwartzValue_comp_snd hb]),
        ← SchwartzMap.inner_toL2_toL2_eq (μ := volume),
        ← (Lp.fourierTransformₗᵢ (CoordinateSpace n) V).inner_map_map, fourierTransformₗᵢ_toLp_eq,
        fourierTransformₗᵢ_toLp_eq, SchwartzMap.inner_toL2_toL2_eq (μ := volume)],
    show (∫ ζ, ⟪𝓕 Bu ζ, 𝓕 u ζ⟫_ℂ).re = RCLike.re (∫ ζ, ⟪𝓕 Bu ζ, 𝓕 u ζ⟫_ℂ) from rfl,
    ← integral_re hint]
  exact integral_congr_ae (.of_forall fun ζ ↦ by
    dsimp only [Bu]; rw [fourier_quantizeFrequencyCLM_apply hb u ζ]; rfl)

private lemma re_integral_inner_besselPotential {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (s : ℝ) (u : 𝓢(CoordinateSpace n, V)) :
    (∫ x, ⟪quantizeSchwartzValue (besselPotential s : Symbol n V V s).coefficient u x, u x⟫_ℂ).re =
      ‖SchwartzMap.toBesselPotentialSpaceCLM (s / 2) 2 u‖ ^ 2 := by
  have hb : (fun ξ : CoordinateSpace n ↦
      (((1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) •
        ContinuousLinearMap.id ℂ V).HasTemperateGrowth :=
    (by fun_prop : (fun ξ : CoordinateSpace n ↦
      (((1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth).smul
      (Function.HasTemperateGrowth.const _)
  have hm := SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier (s / 2) u 2
  rw [(re_integral_inner_quantize_snd_eq (funext (coefficient_besselPotential s)) hb u).1,
    SchwartzMap.norm_toBesselPotentialSpaceCLM, ← Lp.norm_toLp _ hm, MemLp.norm_toLp_sq]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_); dsimp only
  have hsq : ((1 + ‖ζ‖ ^ 2) ^ (s / 2 / 2)) ^ 2 = (1 + ‖ζ‖ ^ 2) ^ (s / 2) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; ring
  rw [inv_smul_smul₀ Real.two_pi_pos.ne', smul_apply, ContinuousLinearMap.id_apply,
    inner_smul_left, Complex.conj_ofReal, re_ofReal_mul_inner_self, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), mul_pow, hsq]

end Helpers

/-! ### Base cases -/

section BaseCases

/-- **Base case 1 (frequency-only symbols)**: every smooth frequency-only symbol
`g ∈ S^m(ℝⁿ; 𝓛(V, V))` on a complex Hilbert space `V` whose Hermitian part is positive semidefinite
for `‖ξ‖ ≥ R₀` satisfies the sharp Gårding `L²` lower bound via Plancherel's theorem and
compactness of `closedBall 0 R₀`. -/
theorem sharpGarding_ofFrequency_of_highFreq_nonneg
    {n : ℕ} {m : ℝ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {g : CoordinateSpace n → V →L[ℂ] V} (hg_smooth : ContDiff ℝ ∞ g)
    (hg_bound : ∀ k : ℕ, ∃ C, ∀ ξ, ‖iteratedFDeriv ℝ k g ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - k) / 2))
    {R₀ : ℝ} (hnn : ∀ ξ : CoordinateSpace n, R₀ ≤ ‖ξ‖ → ∀ v : V, 0 ≤ (⟪g ξ v, v⟫_ℂ).re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, V),
      -(C * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2) ≤
        (∫ x, ⟪quantizeSchwartzValue (ofFrequency g hg_smooth hg_bound).coefficient u x,
          u x⟫_ℂ).re := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : CoordinateSpace n) R₀).exists_bound_of_continuousOn
    hg_smooth.continuous.continuousOn
  let C : ℝ := max B 0
  have hC0 : 0 ≤ C := le_max_right B 0
  have htg : g.HasTemperateGrowth :=
    Function.HasTemperateGrowth.of_norm_iteratedFDeriv_le_one_add_norm_sq_rpow hg_smooth hg_bound
  refine ⟨C, hC0, fun u ↦ ?_⟩
  obtain ⟨hre, hint⟩ := re_integral_inner_quantize_snd_eq
    (funext (coefficient_ofFrequency hg_smooth hg_bound)) htg u
  rw [hre, norm_toLp_two_sq_eq_integral_fourier u, ← integral_const_mul, ← integral_neg]
  have hint_lhs : Integrable fun ζ : CoordinateSpace n ↦ -(C * ‖𝓕 u ζ‖ ^ 2) :=
    ((((𝓕 u).memLp 2 volume).norm.integrable_sq).const_mul C).neg
  refine integral_mono hint_lhs hint fun ζ ↦ ?_
  by_cases hξ : R₀ ≤ ‖(2 * π) • ζ‖
  · exact (neg_nonpos.2 (mul_nonneg hC0 (sq_nonneg _))).trans (hnn _ hξ _)
  · have hle : ‖g ((2 * π) • ζ)‖ ≤ C :=
      (hB _ (mem_closedBall_zero_iff.2 (not_le.1 hξ).le)).trans (le_max_left B 0)
    have hnorm : |(⟪g ((2 * π) • ζ) (𝓕 u ζ), 𝓕 u ζ⟫_ℂ).re| ≤ C * ‖𝓕 u ζ‖ ^ 2 := by
      calc |(⟪g ((2 * π) • ζ) (𝓕 u ζ), 𝓕 u ζ⟫_ℂ).re|
          ≤ ‖g ((2 * π) • ζ) (𝓕 u ζ)‖ * ‖𝓕 u ζ‖ :=
            (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
        _ ≤ ‖g ((2 * π) • ζ)‖ * ‖𝓕 u ζ‖ * ‖𝓕 u ζ‖ :=
            mul_le_mul_of_nonneg_right ((g _).le_opNorm _) (norm_nonneg _)
        _ ≤ C * ‖𝓕 u ζ‖ * ‖𝓕 u ζ‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
              (norm_nonneg _)
        _ = C * ‖𝓕 u ζ‖ ^ 2 := by ring
    linarith [neg_abs_le (⟪g ((2 * π) • ζ) (𝓕 u ζ), 𝓕 u ζ⟫_ℂ).re]

/-- **Base case 2 (nonnegative spatial symbols)**: every uniform smooth spatial symbol `f(x)` on a
complex Hilbert space `V` with pointwise nonnegative Hermitian part satisfies the sharp Gårding
inequality with exact constant `C = 0`. -/
theorem sharpGarding_ofSpatial_nonneg
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {f : CoordinateSpace n → V →L[ℂ] V} (hf : ContDiff ℝ ∞ f)
    (hunif : (ofSpatial f hf).IsUniform)
    (hnn : ∀ x : CoordinateSpace n, ∀ v : V, 0 ≤ (⟪f x v, v⟫_ℂ).re)
    (u : 𝓢(CoordinateSpace n, V)) :
    0 ≤ (∫ x, ⟪quantizeSchwartzValue (ofSpatial f hf).coefficient u x, u x⟫_ℂ).re := by
  rw [re_integral_inner_quantize_eq hunif u]
  refine integral_nonneg fun x ↦ ?_
  rw [show (ofSpatial f hf).coefficient = fun p ↦ f p.1 from
      funext fun ⟨_, _⟩ ↦ coefficient_ofSpatial f hf _,
    quantizeSchwartzValue_comp_fst]
  exact hnn x (u x)

/-- **Base case 2b (spatial symbols in `S¹`)**: the sharp Gårding `-C ‖u‖_{L²}²` bound for a
uniform nonnegative spatial symbol viewed in `S¹(ℝⁿ; 𝓛(V, V))`. -/
theorem sharpGarding_ofSpatial_bound
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {f : CoordinateSpace n → V →L[ℂ] V} (hf : ContDiff ℝ ∞ f)
    (hunif : (ofSpatial f hf).IsUniform)
    (hnn : ∀ x : CoordinateSpace n, ∀ v : V, 0 ≤ (⟪f x v, v⟫_ℂ).re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, V),
      -(C * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2) ≤
        (∫ x, ⟪quantizeSchwartzValue
          (Symbol.inclusion (by norm_num : (0 : ℝ) ≤ 1) (ofSpatial f hf)).coefficient u x,
          u x⟫_ℂ).re :=
  ⟨0, le_rfl, fun u ↦ by
    simpa only [zero_mul, neg_zero, coefficient_inclusion] using
      sharpGarding_ofSpatial_nonneg hf hunif hnn u⟩

/-- **Base case 2c (norm-bounded spatial symbols)**: any uniform smooth spatial symbol `f(x)` on a
complex Hilbert space `V` with `‖f x‖ ≤ C` (without assuming sign-definiteness) obeys the explicit
`L²` lower bound `-(C ‖u‖_{L²}²) ≤ Re ∫ ⟪Op(f) u, u⟫`. -/
theorem sharpGarding_ofSpatial_norm_le
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {f : CoordinateSpace n → V →L[ℂ] V} (hf : ContDiff ℝ ∞ f)
    (hunif : (ofSpatial f hf).IsUniform) {C : ℝ} (hC : ∀ x : CoordinateSpace n, ‖f x‖ ≤ C)
    (u : 𝓢(CoordinateSpace n, V)) :
    -(C * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2) ≤
      (∫ x, ⟪quantizeSchwartzValue (ofSpatial f hf).coefficient u x, u x⟫_ℂ).re := by
  have hint_lhs : Integrable (fun x : CoordinateSpace n ↦ -(C * ‖u x‖ ^ 2)) volume :=
    ((((u.memLp 2 volume).norm.integrable_sq).const_mul C).neg)
  have hint_rhs : Integrable (fun x : CoordinateSpace n ↦
      (⟪quantizeSchwartzValue (ofSpatial f hf).coefficient u x, u x⟫_ℂ).re) volume :=
    ((L2.integrable_inner (𝕜 := ℂ) ((quantizeUniformCLM (ofSpatial f hf) hunif u).toLp 2 volume)
      (u.toLp 2 volume)).congr (by
        filter_upwards [(quantizeUniformCLM (ofSpatial f hf) hunif u).coeFn_toLp 2 volume,
          u.coeFn_toLp 2 volume] with x h₁ h₂
        rw [h₁, h₂, quantizeUniformCLM_apply])).re
  rw [re_integral_inner_quantize_eq hunif u, norm_toLp_two_sq_eq_integral u, ← integral_const_mul,
    ← integral_neg]
  refine integral_mono hint_lhs hint_rhs fun x ↦ ?_
  rw [show (ofSpatial f hf).coefficient = fun p ↦ f p.1 from
      funext fun ⟨_, _⟩ ↦ coefficient_ofSpatial f hf _,
    quantizeSchwartzValue_comp_fst]
  have hre : -(‖f x (u x)‖ * ‖u x‖) ≤ (⟪f x (u x), u x⟫_ℂ).re := by
    have h1 := Complex.abs_re_le_norm ⟪f x (u x), u x⟫_ℂ
    have h2 := norm_inner_le_norm (𝕜 := ℂ) (f x (u x)) (u x)
    linarith [(neg_le_abs _).trans (h1.trans h2)]
  have hle : ‖f x (u x)‖ * ‖u x‖ ≤ C * ‖u x‖ ^ 2 := by
    calc ‖f x (u x)‖ * ‖u x‖ ≤ (‖f x‖ * ‖u x‖) * ‖u x‖ :=
          mul_le_mul_of_nonneg_right ((f x).le_opNorm _) (norm_nonneg _)
      _ ≤ (C * ‖u x‖) * ‖u x‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
            (norm_nonneg _)
      _ = C * ‖u x‖ ^ 2 := by ring
  linarith

/-- **Base case 3 (order-zero uniform symbols)**: every uniform order-`0` symbol on a complex
Hilbert space `V` satisfies the sharp Gårding `L²` lower bound directly from Calderón–Vaillancourt
`L²` boundedness. -/
theorem sharpGarding_of_order_zero
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (a : Symbol n V V 0) (ha : a.IsUniform) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, V),
      -(C * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2) ≤
        (∫ x, ⟪quantizeSchwartzValue a.coefficient u x, u x⟫_ℂ).re := by
  obtain ⟨C, hC0, hC⟩ := ha.exists_abs_re_integral_inner_quantize_order_zero_le
  exact ⟨C, hC0, fun u ↦ by linarith [(neg_le_abs _).trans (hC u)]⟩

end BaseCases

/-! ### Lax–Nirenberg / Hörmander sharp Gårding inequality -/

section SharpGardingTheorem

/-- **Lax–Nirenberg / Hörmander sharp Gårding inequality for first-order systems**
(Lax–Nirenberg 1966; Hörmander 1966, 1985): for any finite-dimensional complex Hilbert space `V`
and any uniform first-order symbol `P ∈ S¹_{\mathrm{unif}}(ℝⁿ; 𝓛(V, V))` whose Hermitian part is
positive semidefinite for `‖ξ‖ ≥ R₀`, there exists `C ≥ 0` such that
`-(C ‖u‖_{L²}²) ≤ Re ∫ ⟪Op(P) u, u⟫` for every Schwartz function `u : 𝓢(ℝⁿ, V)`.

Unlike Fefferman–Phong (`S²`), sharp Gårding holds for arbitrary finite-dimensional systems
without requiring self-adjointness of `P`, and loses a full derivative from order `1` to `L²`. -/
theorem laxNirenberg_matrix_sharpGarding
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (P : Symbol n V V 1) (hP : P.IsUniform) {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hnn : ∀ x ξ : CoordinateSpace n, R₀ ≤ ‖ξ‖ → ∀ v : V,
      0 ≤ (⟪P.coefficient (x, ξ) v, v⟫_ℂ).re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, V),
      -(C * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2) ≤
        (∫ x, ⟪quantizeSchwartzValue P.coefficient u x, u x⟫_ℂ).re :=
  laxNirenberg_matrix_sharpGarding_aux P hP hR₀ hnn

end SharpGardingTheorem

/-! ### Corollaries of the sharp Gårding inequality -/

section Corollaries

/-- **Hörmander's scalar sharp Gårding inequality**: for any uniform scalar symbol
`a ∈ S¹_{\mathrm{unif}}(ℝⁿ; 𝓛(ℂ, ℂ))` (not required to be self-adjoint) satisfying
`0 ≤ Re(a(x, ξ) 1)` for `‖ξ‖ ≥ R₀`, there exists `C ≥ 0` such that
`-(C ‖u‖_{L²}²) ≤ Re ∫ ⟪Op(a) u, u⟫` for all `u : 𝓢(ℝⁿ, ℂ)`. -/
theorem hormander_scalar_sharpGarding {n : ℕ} (a : Symbol n ℂ ℂ 1) (ha : a.IsUniform)
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hnn : ∀ x ξ : CoordinateSpace n, R₀ ≤ ‖ξ‖ → 0 ≤ (a.coefficient (x, ξ) 1).re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, ℂ),
      -(C * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2) ≤
        (∫ x, ⟪quantizeSchwartzValue a.coefficient u x, u x⟫_ℂ).re :=
  laxNirenberg_matrix_sharpGarding a ha hR₀ fun x ξ hξ v ↦ by
    have hact : a.coefficient (x, ξ) v = v * a.coefficient (x, ξ) 1 := by
      simpa [smul_eq_mul] using (a.coefficient (x, ξ)).map_smul v (1 : ℂ)
    rw [hact, RCLike.inner_apply, map_mul, mul_left_comm, ← mul_assoc, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.conj_re]
    exact mul_nonneg (sq_nonneg _) (hnn x ξ hξ)

private def matrixEntryLiftCLM {M : ℕ} (i j : Fin M) :
    (ℂ →L[ℂ] ℂ) →L[ℝ] (EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M)) :=
  let singleI : ℂ →L[ℂ] EuclideanSpace ℂ (Fin M) :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single i (1 : ℂ))
  let projJ : EuclideanSpace ℂ (Fin M) →L[ℂ] ℂ := EuclideanSpace.proj (𝕜 := ℂ) j
  let compL := ContinuousLinearMap.compL ℂ (EuclideanSpace ℂ (Fin M)) ℂ (EuclideanSpace ℂ (Fin M))
  ((compL singleI).comp
    ((ContinuousLinearMap.compL ℂ (EuclideanSpace ℂ (Fin M)) ℂ ℂ).flip projJ)).restrictScalars ℝ

private lemma matrixEntryLiftCLM_apply {M : ℕ} (i j : Fin M) (T : ℂ →L[ℂ] ℂ)
    (v : EuclideanSpace ℂ (Fin M)) :
    matrixEntryLiftCLM i j T v = T (v j) • EuclideanSpace.single i (1 : ℂ) := by
  simp [matrixEntryLiftCLM]

private lemma quantizeSchwartzValue_matrixEntryLift {n M : ℕ} (i j : Fin M)
    (a : Symbol n ℂ ℂ 1) (ha : a.IsUniform)
    (u : 𝓢(CoordinateSpace n, EuclideanSpace ℂ (Fin M))) (x : CoordinateSpace n) :
    quantizeSchwartzValue (a.map (matrixEntryLiftCLM i j)).coefficient u x =
      (quantizeSchwartzValue a.coefficient
        (u.postcompCLM (EuclideanSpace.proj (𝕜 := ℂ) j)) x) •
        EuclideanSpace.single i (1 : ℂ) := by
  let singleI : ℂ →L[ℂ] EuclideanSpace ℂ (Fin M) :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single i (1 : ℂ))
  let projJ : EuclideanSpace ℂ (Fin M) →L[ℂ] ℂ := EuclideanSpace.proj (𝕜 := ℂ) j
  have hF (ζ : CoordinateSpace n) : 𝓕 (u.postcompCLM projJ) ζ = projJ (𝓕 u ζ) := by
    simp only [SchwartzMap.fourier_coe, Real.fourier_eq, SchwartzMap.postcompCLM_apply,
      Circle.smul_def, ← map_smul]
    exact projJ.integral_comp_comm ((u.integrable (μ := volume)).norm.mono'
      (((by fun_prop : Continuous fun y : CoordinateSpace n ↦ (𝐞 (-⟪y, ζ⟫) : ℂ)).smul
        u.continuous).aestronglyMeasurable) (.of_forall fun y ↦ by
          rw [norm_smul, Circle.norm_coe, one_mul]))
  obtain ⟨C, _, hC⟩ := isUniform_iff.1 ha [] []
  have hC' : ∀ ξ : CoordinateSpace n,
      ‖a.coefficient (x, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) := fun ξ ↦ by
    simpa only [mixedDeriv_nil_nil, List.length_nil, Nat.cast_zero, sub_zero] using hC x ξ
  have hint : Integrable fun ζ : CoordinateSpace n ↦
      𝐞 ⟪ζ, x⟫ • a.coefficient (x, (2 * π) • ζ) (𝓕 (u.postcompCLM projJ) ζ) :=
    integrable_quantizeSchwartzValue_integrand
      (a.continuous_coefficient_slice x).aestronglyMeasurable hC' (𝓕 (u.postcompCLM projJ))
  have hcomm := singleI.integral_comp_comm hint
  rw [quantizeSchwartzValue_def]
  have hfn : (fun ζ : CoordinateSpace n ↦
      𝐞 ⟪ζ, x⟫ • (a.map (matrixEntryLiftCLM i j)).coefficient (x, (2 * π) • ζ) (𝓕 u ζ)) =
      fun ζ : CoordinateSpace n ↦
        singleI (𝐞 ⟪ζ, x⟫ • a.coefficient (x, (2 * π) • ζ) (𝓕 (u.postcompCLM projJ) ζ)) := by
    funext ζ
    rw [coefficient_map, matrixEntryLiftCLM_apply, hF ζ]
    simp [singleI, projJ, Circle.smul_def, smul_smul]
  rw [hfn, hcomm, ← quantizeSchwartzValue_def]; simp [singleI, projJ]

/-- **Lax–Nirenberg matrix sharp Gårding inequality on `Fin M`**: for an `M × M` matrix of uniform
first-order scalar symbols `P i j ∈ S¹_{\mathrm{unif}}(ℝⁿ; 𝓛(ℂ, ℂ))` whose symbol matrix has
positive semidefinite Hermitian part for `‖ξ‖ ≥ R₀`, there exists `C ≥ 0` such that
`-(C ∑ i, ‖U i‖_{L²}²) ≤ Re ∑ i, ∑ j, ∫ ⟪Op(P i j) (U j), U i⟫` for all
`U : Fin M → 𝓢(ℝⁿ, ℂ)`. -/
theorem laxNirenberg_matrix_sharpGarding_fin {n M : ℕ}
    (P : Fin M → Fin M → Symbol n ℂ ℂ 1) (hP : ∀ i j, (P i j).IsUniform)
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hnn : ∀ x ξ : CoordinateSpace n, R₀ ≤ ‖ξ‖ → ∀ v : EuclideanSpace ℂ (Fin M),
      0 ≤ (⟪Matrix.toEuclideanLin (Matrix.of fun i j ↦ (P i j).coefficient (x, ξ) 1) v, v⟫_ℂ).re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : Fin M → 𝓢(CoordinateSpace n, ℂ),
      -(C * ∑ i : Fin M, ‖(U i).toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2) ≤
        (∑ i : Fin M, ∑ j : Fin M,
          ∫ x, ⟪quantizeSchwartzValue (P i j).coefficient (U j) x, U i x⟫_ℂ).re := by
  let Pop : Symbol n (EuclideanSpace ℂ (Fin M)) (EuclideanSpace ℂ (Fin M)) 1 :=
    ∑ i : Fin M, ∑ j : Fin M, (P i j).map (matrixEntryLiftCLM i j)
  have hPop_unif : Pop.IsUniform :=
    isUniform_sum Finset.univ fun i _ ↦ isUniform_sum Finset.univ fun j _ ↦
      (hP i j).map (matrixEntryLiftCLM i j)
  have hPop_apply (x ξ : CoordinateSpace n) (v : EuclideanSpace ℂ (Fin M)) :
      Pop.coefficient (x, ξ) v =
        Matrix.toEuclideanLin (Matrix.of fun i j ↦ (P i j).coefficient (x, ξ) 1) v := by
    ext k
    simp only [Pop, coefficient_sum, Finset.sum_apply, FunLike.coe_sum, coefficient_map,
      matrixEntryLiftCLM_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
      Matrix.of_apply]
    rw [Finset.sum_eq_single k]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : (EuclideanSpace.single k (1 : ℂ)).ofLp k = 1 := by simp
      rw [h1, mul_one]
      simpa [smul_eq_mul, mul_comm] using (P k j).coefficient (x, ξ) |>.map_smul (v j) (1 : ℂ)
    · intro i _ hik
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have h0 : (EuclideanSpace.single i (1 : ℂ)).ofLp k = 0 := by simp [hik.symm]
      rw [h0, mul_zero]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  obtain ⟨C, hC0, hC⟩ := laxNirenberg_matrix_sharpGarding Pop hPop_unif hR₀
    fun x ξ hξ v ↦ by rw [hPop_apply]; exact hnn x ξ hξ v
  refine ⟨C, hC0, fun U ↦ ?_⟩
  let singleCLM (k : Fin M) : ℂ →L[ℂ] EuclideanSpace ℂ (Fin M) :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single k (1 : ℂ))
  let u : 𝓢(CoordinateSpace n, EuclideanSpace ℂ (Fin M)) :=
    ∑ k : Fin M, (U k).postcompCLM (singleCLM k)
  have hu_apply (x : CoordinateSpace n) (k : Fin M) : u x k = U k x := by
    simp [u, singleCLM, Pi.single_apply]
  have hproj (j : Fin M) : u.postcompCLM (EuclideanSpace.proj (𝕜 := ℂ) j) = U j := by
    ext x; simp [hu_apply]
  have hL2 : ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 =
      ∑ i : Fin M, ‖(U i).toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 := by
    rw [norm_toLp_two_sq_eq_integral u]
    simp_rw [norm_toLp_two_sq_eq_integral]
    rw [← integral_finsetSum _ fun i _ ↦ ((U i).memLp 2 volume).norm.integrable_sq]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hu_apply]
  have hquad : ∫ x, ⟪quantizeSchwartzValue Pop.coefficient u x, u x⟫_ℂ =
      ∑ i : Fin M, ∑ j : Fin M,
        ∫ x, ⟪quantizeSchwartzValue (P i j).coefficient (U j) x, U i x⟫_ℂ := by
    rw [show Pop = ∑ i : Fin M, ∑ j : Fin M, (P i j).map (matrixEntryLiftCLM i j) from rfl,
      integral_inner_quantize_sum Finset.univ
        (fun i _ ↦ isUniform_sum Finset.univ fun j _ ↦ (hP i j).map _) u]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_inner_quantize_sum Finset.univ (fun j _ ↦ (hP i j).map _) u]
    refine Finset.sum_congr rfl fun j _ ↦ integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [quantizeSchwartzValue_matrixEntryLift i j (P i j) (hP i j) u x, hproj j,
      PiLp.inner_apply, Finset.sum_eq_single i]
    · simp [hu_apply]
    · intro k _ hki; simp [hki]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hbound := hC u
  rw [hL2, hquad] at hbound
  exact hbound

/-- Shifted sharp Gårding inequality: if `c ‖v‖² ≤ Re ⟪P(x, ξ) v, v⟫` for `‖ξ‖ ≥ R₀`, then
`(c - C) ‖u‖_{L²}² ≤ Re ∫ ⟪Op(P) u, u⟫`. -/
theorem sharpGarding_shifted
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (P : Symbol n V V 1) (hP : P.IsUniform) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) {c : ℝ}
    (hlb : ∀ x ξ : CoordinateSpace n, R₀ ≤ ‖ξ‖ → ∀ v : V,
      c * ‖v‖ ^ 2 ≤ (⟪P.coefficient (x, ξ) v, v⟫_ℂ).re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, V),
      (c - C) * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 ≤
        (∫ x, ⟪quantizeSchwartzValue P.coefficient u x, u x⟫_ℂ).re := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  let cSym : Symbol n V V 1 := Symbol.inclusion (by norm_num : (0 : ℝ) ≤ 1)
    (Symbol.const ((c : ℂ) • ContinuousLinearMap.id ℂ V))
  have hcSym : cSym.IsUniform := (isUniform_const _).inclusion _
  obtain ⟨C, hC0, hC⟩ := laxNirenberg_matrix_sharpGarding (P - cSym) (hP.sub hcSym) hR₀
    fun x ξ hξ v ↦ by
      simp only [cSym, coefficient_sub, Pi.sub_apply, coefficient_inclusion, coefficient_const,
        sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left, inner_smul_left,
        Complex.conj_ofReal, Complex.sub_re, re_ofReal_mul_inner_self]
      linarith [hlb x ξ hξ v]
  exact ⟨C, hC0, fun u ↦ by
    have h1 := hC u
    rw [integral_inner_quantize_sub hP hcSym u, Complex.sub_re] at h1
    simp only [cSym, coefficient_inclusion, integral_re_inner_const_id] at h1
    linarith⟩

/-- Elliptic `H^{1/2}` coercivity from sharp Gårding: if
`c₀ (1 + ‖(2π)⁻¹ ξ‖²)^{1/2} ‖v‖² ≤ Re ⟪P(x, ξ) v, v⟫` for `‖ξ‖ ≥ R₀`, then
`c₀ ‖u‖_{H^{1/2}}² - C ‖u‖_{L²}² ≤ Re ∫ ⟪Op(P) u, u⟫`. -/
theorem sharpGarding_elliptic_coercive
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (P : Symbol n V V 1) (hP : P.IsUniform) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) {c₀ : ℝ}
    (hell : ∀ x ξ : CoordinateSpace n, R₀ ≤ ‖ξ‖ → ∀ v : V,
      c₀ * (1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) ^ ((1 : ℝ) / 2) * ‖v‖ ^ 2 ≤
        (⟪P.coefficient (x, ξ) v, v⟫_ℂ).re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, V),
      c₀ * ‖SchwartzMap.toBesselPotentialSpaceCLM (1 / 2) 2 u‖ ^ 2 -
        C * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 ≤
        (∫ x, ⟪quantizeSchwartzValue P.coefficient u x, u x⟫_ℂ).re := by
  let b : Symbol n V V 1 := (c₀ : ℂ) • (besselPotential 1 : Symbol n V V 1)
  have hb : b.IsUniform := (isUniform_besselPotential 1).smul (c₀ : ℂ)
  have hb_coeff (x ξ : CoordinateSpace n) : b.coefficient (x, ξ) =
      ((c₀ * (1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) •
        ContinuousLinearMap.id ℂ V := by
    simp only [b, coefficient_smul, Pi.smul_apply, coefficient_besselPotential, smul_smul,
      Complex.ofReal_mul]
  obtain ⟨C, hC0, hC⟩ := laxNirenberg_matrix_sharpGarding (P - b) (hP.sub hb) hR₀
    fun x ξ hξ v ↦ by
      rw [coefficient_sub, Pi.sub_apply, sub_apply, hb_coeff, smul_apply,
        ContinuousLinearMap.id_apply, inner_sub_left, inner_smul_left, Complex.conj_ofReal,
        Complex.sub_re, re_ofReal_mul_inner_self]
      linarith [hell x ξ hξ v]
  refine ⟨C, hC0, fun u ↦ ?_⟩
  have hb_int : (∫ x, ⟪quantizeSchwartzValue b.coefficient u x, u x⟫_ℂ).re =
      c₀ * ‖SchwartzMap.toBesselPotentialSpaceCLM (1 / 2) 2 u‖ ^ 2 := by
    rw [show ∫ x, ⟪quantizeSchwartzValue b.coefficient u x, u x⟫_ℂ =
        (c₀ : ℂ) * ∫ x, ⟪quantizeSchwartzValue
          (besselPotential 1 : Symbol n V V 1).coefficient u x, u x⟫_ℂ by
      rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun x ↦ by
        dsimp only [b]; rw [coefficient_smul, quantizeSchwartzValue_smul_left, inner_smul_left,
          Complex.conj_ofReal]), Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, re_integral_inner_besselPotential 1]
  have h1 := hC u
  rw [integral_inner_quantize_sub hP hb u, Complex.sub_re, hb_int] at h1
  linarith

/-- Monotonicity modulo `L²`-bounded errors for first-order uniform symbols: if
`Re ⟪P(x, ξ) v, v⟫ ≤ Re ⟪Q(x, ξ) v, v⟫` for `‖ξ‖ ≥ R₀`, then
`Re ∫ ⟪Op(P) u, u⟫ ≤ Re ∫ ⟪Op(Q) u, u⟫ + C ‖u‖_{L²}²`. -/
theorem sharpGarding_monotone
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (P Q : Symbol n V V 1) (hP : P.IsUniform) (hQ : Q.IsUniform) {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hle : ∀ x ξ : CoordinateSpace n, R₀ ≤ ‖ξ‖ → ∀ v : V,
      (⟪P.coefficient (x, ξ) v, v⟫_ℂ).re ≤ (⟪Q.coefficient (x, ξ) v, v⟫_ℂ).re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, V),
      (∫ x, ⟪quantizeSchwartzValue P.coefficient u x, u x⟫_ℂ).re ≤
        (∫ x, ⟪quantizeSchwartzValue Q.coefficient u x, u x⟫_ℂ).re +
          C * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := laxNirenberg_matrix_sharpGarding (Q - P) (hQ.sub hP) hR₀
    fun x ξ hξ v ↦ by
      simp only [coefficient_sub, Pi.sub_apply, sub_apply, inner_sub_left, Complex.sub_re]
      linarith [hle x ξ hξ v]
  exact ⟨C, hC0, fun u ↦ by
    have h1 := hC u
    rw [integral_inner_quantize_sub hQ hP u, Complex.sub_re] at h1
    linarith⟩

/-- Global nonnegativity specialization (`R₀ = 0`) of the Lax–Nirenberg / Hörmander sharp Gårding
inequality. -/
theorem sharpGarding_global_nonneg
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (P : Symbol n V V 1) (hP : P.IsUniform)
    (hnn : ∀ z : CoordinateSpace n × CoordinateSpace n, ∀ v : V,
      0 ≤ (⟪P.coefficient z v, v⟫_ℂ).re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, V),
      -(C * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2) ≤
        (∫ x, ⟪quantizeSchwartzValue P.coefficient u x, u x⟫_ℂ).re :=
  laxNirenberg_matrix_sharpGarding P hP le_rfl fun x ξ _ v ↦ hnn (x, ξ) v

end Corollaries

/-! ### Hypothesis-sharpness counterexamples -/

section Sharpness

private lemma exists_schwartz_toLp_pos_supported_outside
    {n : ℕ} (hn : 0 < n) {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Nontrivial V] {M : ℝ} (hM : 0 ≤ M) :
    ∃ ψ : 𝓢(CoordinateSpace n, V),
      0 < ‖ψ.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 ∧
      ∀ ζ : CoordinateSpace n, ‖ζ‖ < M → ψ ζ = 0 := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let y₀ : CoordinateSpace n := (M + 1) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have hy₀ : ‖y₀‖ = M + 1 := by
    simp [y₀, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ M + 1)]
  let b : ContDiffBump y₀ := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let φ : 𝓢(CoordinateSpace n, ℝ) := b.hasCompactSupport.toSchwartzMap b.contDiff
  let L : ℝ →L[ℝ] V := (ContinuousLinearMap.id ℝ ℝ).smulRight v₀
  let ψ : 𝓢(CoordinateSpace n, V) := φ.postcompCLM L
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    have h1 : ψ y₀ = v₀ := by
      simp [ψ, φ, L, b.one_of_mem_closedBall (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 2))]
    rw [h0, zero_apply] at h1
    exact hv₀ h1.symm
  have hpos : 0 < ‖ψ.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 := by
    refine sq_pos_of_pos (norm_pos_iff.2 fun hlp ↦ hψ_ne ?_)
    have hae : (ψ : CoordinateSpace n → V) =ᵐ[volume] (0 : CoordinateSpace n → V) := by
      filter_upwards [ψ.coeFn_toLp 2 volume,
        Lp.coeFn_zero V 2 (volume : Measure (CoordinateSpace n))] with x h₁ h₂
      rw [← h₁, hlp, h₂]
    exact SchwartzMap.ext fun x ↦
      congrFun ((Continuous.ae_eq_iff_eq volume ψ.continuous continuous_const).1 hae) x
  refine ⟨ψ, hpos, fun ζ hζ ↦ ?_⟩
  have hdist : b.rOut ≤ dist ζ y₀ := by
    rw [dist_eq_norm, show b.rOut = 1 from rfl]
    have htri := norm_sub_norm_le y₀ ζ
    rw [norm_sub_rev, hy₀] at htri
    linarith
  simp [ψ, φ, L, b.zero_of_le_dist hdist]

/-- **Sharpness 1 — Dropping nonnegativity fails**: for every `n ≥ 1` and nontrivial complex
Hilbert space `V`, the uniform first-order symbol `-besselPotential 1` has strictly negative
Hermitian part everywhere and violates every sharp Gårding `L²` lower bound. -/
theorem not_sharpGarding_neg_besselPotential_one
    {n : ℕ} (hn : 0 < n) {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] [Nontrivial V] :
    (-(besselPotential 1 : Symbol n V V 1)).IsUniform ∧
      (∀ z : CoordinateSpace n × CoordinateSpace n, ∀ v : V, v ≠ 0 →
        (⟪(-(besselPotential 1 : Symbol n V V 1)).coefficient z v, v⟫_ℂ).re < 0) ∧
      ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, V),
        -(C * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2) ≤
          (∫ x, ⟪quantizeSchwartzValue (-(besselPotential 1 : Symbol n V V 1)).coefficient u x,
            u x⟫_ℂ).re := by
  refine ⟨(isUniform_besselPotential 1).neg, fun ⟨_, ξ⟩ v hv ↦ ?_, ?_⟩
  · simp only [coefficient_neg, Pi.neg_apply, coefficient_besselPotential, neg_apply,
      smul_apply, ContinuousLinearMap.id_apply, inner_neg_left, inner_smul_left,
      Complex.conj_ofReal, Complex.neg_re, re_ofReal_mul_inner_self]
    have h1 : (0 : ℝ) < (1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) ^ ((1 : ℝ) / 2) := by positivity
    have h2 : (0 : ℝ) < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv)
    nlinarith
  · rintro ⟨C, hC0, hC⟩
    obtain ⟨ψ, hψ_pos, hsupp⟩ :=
      exists_schwartz_toLp_pos_supported_outside (n := n) (V := V) hn (M := C + 2) (by linarith)
    let u : 𝓢(CoordinateSpace n, V) := 𝓕⁻ ψ
    have hfu : 𝓕 u = ψ := FourierTransform.fourier_fourierInv_eq ψ
    have hu_L2 : ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 =
        ‖ψ.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 := by
      rw [← (Lp.fourierTransformₗᵢ (CoordinateSpace n) V).norm_map, fourierTransformₗᵢ_toLp_eq, hfu]
    have hneg_eq : (∫ x, ⟪quantizeSchwartzValue (-(besselPotential 1 : Symbol n V V 1)).coefficient
        u x, u x⟫_ℂ).re = -‖SchwartzMap.toBesselPotentialSpaceCLM (1 / 2) 2 u‖ ^ 2 := by
      rw [re_integral_inner_quantize_neg (isUniform_besselPotential 1) u,
        re_integral_inner_besselPotential 1]
    have hhm : (C + 2) * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 ≤
        ‖SchwartzMap.toBesselPotentialSpaceCLM (1 / 2) 2 u‖ ^ 2 := by
      have hm := SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier (1 / 2) u 2
      rw [norm_toLp_two_sq_eq_integral_fourier u, hfu, ← integral_const_mul,
        SchwartzMap.norm_toBesselPotentialSpaceCLM, ← Lp.norm_toLp _ hm, MemLp.norm_toLp_sq]
      refine integral_mono ((((ψ.memLp 2 volume).norm.integrable_sq)).const_mul (C + 2))
        (hm.integrable_norm_pow two_ne_zero) fun ζ ↦ ?_
      dsimp only; rw [hfu]
      by_cases hζ : ‖ζ‖ < C + 2
      · simp [hsupp ζ hζ]
      · have hsq : ((1 + ‖ζ‖ ^ 2) ^ ((1 / 2 : ℝ) / 2)) ^ 2 = (1 + ‖ζ‖ ^ 2) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; ring
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, hsq]
        have hge : C + 2 ≤ (1 + ‖ζ‖ ^ 2) ^ ((1 : ℝ) / 2) := by
          have h1 : ‖ζ‖ ≤ √(1 + ‖ζ‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg ζ)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
          rw [← Real.sqrt_eq_rpow]
          linarith [not_lt.1 hζ]
        exact mul_le_mul_of_nonneg_right hge (sq_nonneg _)
    have hbound := hC u
    rw [hneg_eq] at hbound
    nlinarith [hu_L2 ▸ hψ_pos]

/-- **Sharpness 2 — Low-frequency nonnegativity does not suffice**: for every `n ≥ 1`, every
nontrivial complex Hilbert space `V`, and every radius `R₀ ≥ 0`, there exists a uniform first-order
symbol `P ∈ S¹_{\mathrm{unif}}(ℝⁿ; 𝓛(V, V))` whose Hermitian part is positive semidefinite on
the ball `‖ξ‖ ≤ R₀` yet violates every sharp Gårding `L²` lower bound. -/
theorem not_sharpGarding_of_lowFreq_nonneg
    {n : ℕ} (hn : 0 < n) {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] [Nontrivial V] {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∃ P : Symbol n V V 1, P.IsUniform ∧
      (∀ x ξ : CoordinateSpace n, ‖ξ‖ ≤ R₀ → ∀ v : V,
        0 ≤ (⟪P.coefficient (x, ξ) v, v⟫_ℂ).re) ∧
      ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, V),
        -(C * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2) ≤
          (∫ x, ⟪quantizeSchwartzValue P.coefficient u x, u x⟫_ℂ).re := by
  let M : ℝ := 1 + R₀
  have hM : 0 ≤ M := by positivity
  let cSym : Symbol n V V 1 := Symbol.inclusion (by norm_num : (0 : ℝ) ≤ 1)
    (Symbol.const ((M : ℂ) • ContinuousLinearMap.id ℂ V))
  have hcSym : cSym.IsUniform := (isUniform_const _).inclusion _
  let P : Symbol n V V 1 := cSym - besselPotential 1
  refine ⟨P, hcSym.sub (isUniform_besselPotential 1), fun x ξ hξ v ↦ ?_, ?_⟩
  · simp only [P, cSym, coefficient_sub, Pi.sub_apply, coefficient_inclusion, coefficient_const,
      coefficient_besselPotential, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      inner_sub_left, inner_smul_left, Complex.conj_ofReal, Complex.sub_re,
      re_ofReal_mul_inner_self]
    have hnorm : ‖(2 * π)⁻¹ • ξ‖ ≤ R₀ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hinv : (2 * π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
      nlinarith [norm_nonneg ξ]
    have hle : (1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) ^ ((1 : ℝ) / 2) ≤ M := by
      rw [← Real.sqrt_eq_rpow]
      refine Real.sqrt_le_iff.2 ⟨hM, ?_⟩
      dsimp only [M]; nlinarith [norm_nonneg ((2 * π)⁻¹ • ξ)]
    nlinarith [sq_nonneg ‖v‖]
  · rintro ⟨C, hC0, hC⟩
    have hneg := (not_sharpGarding_neg_besselPotential_one (n := n) (V := V) hn).2.2
    refine hneg ⟨C + M, add_nonneg hC0 hM, fun u ↦ ?_⟩
    have h1 := hC u
    rw [integral_inner_quantize_sub hcSym (isUniform_besselPotential 1) u, Complex.sub_re] at h1
    simp only [cSym, coefficient_inclusion, integral_re_inner_const_id] at h1
    have hneg_re := re_integral_inner_quantize_neg (isUniform_besselPotential (n := n) (V := V) 1) u
    linarith

private lemma coordinateDeriv_sin_zero :
    ∀ α : List (Fin 1), ∀ x : CoordinateSpace 1,
      coordinateDeriv α (fun y : CoordinateSpace 1 ↦ Real.sin (y 0)) x =
        iteratedDeriv α.length Real.sin (x 0) := by
  intro α
  let pr : CoordinateSpace 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let f (y : CoordinateSpace 1) : ℝ := Real.sin (y 0)
  induction α with
  | nil => intro _; simp
  | cons i α ih =>
    intro x
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have hg' := Real.contDiff_sin.differentiable_iteratedDeriv α.length
      (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top _)) (pr x)
    rw [coordinateDeriv_cons,
      show coordinateDeriv α f = (iteratedDeriv α.length Real.sin) ∘ pr from funext ih,
      (hg'.hasDerivAt.comp_hasFDerivAt x pr.hasFDerivAt).fderiv]
    simp [pr, iteratedDeriv_succ]

private lemma integral_sin_mul_deriv_mul_neg {g g' : ℝ → ℝ}
    (hg_deriv : ∀ t, HasDerivAt g (g' t) t) (hcont_g : Continuous g) (hcont_g' : Continuous g')
    (hg_zero : ∀ {t : ℝ}, 1 / 2 ≤ |t| → g t = 0) (hg0 : g 0 = 1) :
    ∫ t : ℝ, Real.sin t * g' t * g t < 0 := by
  have hnotIcc {t : ℝ} (ht : t ∉ Set.Icc (-(1 / 2) : ℝ) (1 / 2)) : 1 / 2 ≤ |t| := by
    rw [Set.mem_Icc, ← abs_le] at ht; linarith
  have hsupp_g : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (-(1 / 2) : ℝ)) (b := 1 / 2)) fun t ht ↦ by
      by_contra hmem; exact ht (hg_zero (hnotIcc hmem))
  have hF_lim : Tendsto (fun t : ℝ ↦ Real.sin t * g t ^ 2) (cocompact ℝ) (𝓝 0) := by
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [(isCompact_Icc (a := (-(1 / 2) : ℝ)) (b := 1 / 2)).compl_mem_cocompact]
      with t ht
    simp [hg_zero (hnotIcc ht)]
  have hF_deriv (t : ℝ) : HasDerivAt (fun s ↦ Real.sin s * g s ^ 2)
      (Real.cos t * g t ^ 2 + 2 * (Real.sin t * g' t * g t)) t :=
    ((Real.hasDerivAt_sin t).mul ((hg_deriv t).pow 2)).congr_deriv
      (by simp only [Pi.pow_apply]; ring)
  have hint_cos : Integrable fun t : ℝ ↦ Real.cos t * g t ^ 2 :=
    (Real.continuous_cos.mul (hcont_g.pow 2)).integrable_of_hasCompactSupport <|
      HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := (-(1 / 2) : ℝ)) (b := 1 / 2))
        fun t ht ↦ by by_contra hmem; exact ht (by simp [hg_zero (hnotIcc hmem)])
  have hint_sin : Integrable fun t : ℝ ↦ Real.sin t * g' t * g t :=
    ((Real.continuous_sin.mul hcont_g').mul hcont_g).integrable_of_hasCompactSupport
      hsupp_g.mul_left
  have hibp := integral_of_hasDerivAt_of_tendsto hF_deriv
    (hint_cos.add (hint_sin.const_mul 2)) (hF_lim.mono_left atBot_le_cocompact)
    (hF_lim.mono_left atTop_le_cocompact)
  rw [sub_self, integral_add hint_cos (hint_sin.const_mul 2), integral_const_mul] at hibp
  have hcos_pos : 0 < ∫ t : ℝ, Real.cos t * g t ^ 2 := by
    refine integral_pos_of_integrable_nonneg_ne_zero (x := 0)
      (Real.continuous_cos.mul (hcont_g.pow 2)) hint_cos (fun t ↦ ?_) (by simp [hg0])
    by_cases ht : 1 / 2 ≤ |t|
    · simp [hg_zero ht]
    · have hlt : |t| < 1 / 2 := not_le.1 ht
      have hmem : t ∈ Ioo (-(π / 2)) (π / 2) := by
        rw [abs_lt] at hlt; constructor <;> linarith [Real.two_le_pi]
      exact mul_nonneg (Real.cos_pos_of_mem_Ioo hmem).le (sq_nonneg _)
  linarith

/-- **Sharpness 3 — The `-C ‖u‖_{L²}²` lower-order error cannot be dropped to `C = 0`**: on
`CoordinateSpace 1`, the uniform first-order symbol `a(x, ξ) = i sin(x₀) ξ₀ • id_ℂ` satisfies
`0 ≤ Re ⟪a(x, ξ) v, v⟫` everywhere (its Hermitian part vanishes identically), yet there exists a
Schwartz function `u` with `Re ∫ ⟪Op(a) u, u⟫ < 0`. -/
theorem exists_nonneg_symbol_neg_quadraticForm :
    ∃ a : Symbol 1 ℂ ℂ 1, a.IsUniform ∧
      (∀ z : CoordinateSpace 1 × CoordinateSpace 1, ∀ v : ℂ, 0 ≤ (⟪a.coefficient z v, v⟫_ℂ).re) ∧
      ∃ u : 𝓢(CoordinateSpace 1, ℂ),
        (∫ x, ⟪quantizeSchwartzValue a.coefficient u x, u x⟫_ℂ).re < 0 := by
  -- Step 1: Build the uniform first-order symbol `a(x, ξ) = i sin(x₀) ξ₀ • id_ℂ`.
  let e₀ : CoordinateSpace 1 := EuclideanSpace.single 0 1
  let L : ℝ →L[ℝ] (ℂ →L[ℂ] ℂ) := Complex.ofRealCLM.smulRight (Complex.I • .id ℂ ℂ)
  let s₀ : Symbol 1 ℂ ℂ 0 := ofSpatial (fun x : CoordinateSpace 1 ↦
      (Real.sin (x 0) : ℂ) • (Complex.I • .id ℂ ℂ))
    ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff)).smul contDiff_const)
  have hs₀_unif : s₀.IsUniform := by
    have hf : ContDiff ℝ ∞ (fun x : CoordinateSpace 1 ↦ Real.sin (x 0)) :=
      Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
    refine (isUniform_ofSpatial_iff _).2 fun α ↦ ⟨‖L‖, fun x ↦ ?_⟩
    rw [show (fun x : CoordinateSpace 1 ↦ (Real.sin (x 0) : ℂ) • (Complex.I • .id ℂ ℂ)) =
        L ∘ (fun x : CoordinateSpace 1 ↦ Real.sin (x 0)) from rfl,
      L.coordinateDeriv_comp_left α (hf.of_le (by simp))]
    refine (L.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
    rw [coordinateDeriv_sin_zero α x]
    rcases Nat.even_or_odd α.length with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hm, ← two_mul, Real.iteratedDeriv_even_sin]; simp [Real.abs_sin_le_one]
    · rw [hm, Real.iteratedDeriv_odd_sin]; simp [Real.abs_cos_le_one]
  let a : Symbol 1 ℂ ℂ 1 := Symbol.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1)
    (s₀.comp (ofInner e₀))
  have ha_unif : a.IsUniform := (hs₀_unif.comp (isUniform_ofInner e₀)).inclusion _
  have ha_coeff (x ξ : CoordinateSpace 1) : a.coefficient (x, ξ) =
      (Complex.I * ((Real.sin (x 0) * ξ 0 : ℝ) : ℂ)) • .id ℂ ℂ := by
    simp only [a, s₀, e₀, coefficient_inclusion, coefficient_comp, coefficient_ofSpatial,
      coefficient_ofInner, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply,
      star_trivial, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.id_comp, smul_smul, Complex.ofReal_mul]
    congr 1; ring
  refine ⟨a, ha_unif, fun ⟨x, ξ⟩ v ↦ ?_, ?_⟩
  · -- Step 2: Verify `Re ⟪a(x, ξ) v, v⟫ = 0 ≥ 0`.
    rw [ha_coeff, smul_apply, ContinuousLinearMap.id_apply, inner_smul_left,
      inner_self_eq_norm_sq_to_K, map_mul, Complex.conj_I, Complex.conj_ofReal,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, neg_zero, le_refl]
  · -- Step 3: Evaluate `Re ∫ ⟪Op(a) u, u⟫` on a real smooth bump `u` via integration by parts.
    let b₀ : ContDiffBump (0 : CoordinateSpace 1) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
    let φ : 𝓢(CoordinateSpace 1, ℝ) := b₀.hasCompactSupport.toSchwartzMap b₀.contDiff
    let u : 𝓢(CoordinateSpace 1, ℂ) := φ.postcompCLM Complex.ofRealCLM
    refine ⟨u, ?_⟩
    have hOp (x : CoordinateSpace 1) : quantizeSchwartzValue a.coefficient u x =
        ((Real.sin (x 0) : ℂ)) * ∂_{e₀} u x := by
      let bf : CoordinateSpace 1 → ℂ →L[ℂ] ℂ :=
        fun ξ ↦ ((⟪e₀, ξ⟫ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ
      have htb : bf.HasTemperateGrowth :=
        (Complex.ofRealCLM.hasTemperateGrowth.comp (innerSL ℝ e₀).hasTemperateGrowth).smul
          (Function.HasTemperateGrowth.const _)
      have hD : quantizeFrequencyCLM bf u = -Complex.I • ∂_{e₀} u := by
        ext y
        rw [← quantizeSchwartzValue_comp_snd htb,
          show (fun p : CoordinateSpace 1 × CoordinateSpace 1 ↦ bf p.2) =
            (ofInner e₀ : Symbol 1 ℂ ℂ 1).coefficient from
            funext fun ⟨_, _⟩ ↦ by dsimp only [bf]; rw [coefficient_ofInner, real_inner_comm],
          quantizeSchwartzValue_ofInner]
        rfl
      let fsp : CoordinateSpace 1 → ℂ →L[ℂ] ℂ :=
        fun y ↦ (Real.sin (y 0) : ℂ) • (Complex.I • ContinuousLinearMap.id ℂ ℂ)
      have hs₀_coeff (p : CoordinateSpace 1 × CoordinateSpace 1) : s₀.coefficient p = fsp p.1 :=
        coefficient_ofSpatial _ _ p
      rw [show a.coefficient = fun p ↦ (fsp p.1).comp (bf p.2) from
          funext fun ⟨y, ξ⟩ ↦ by
            simp only [a, bf, e₀, coefficient_inclusion, coefficient_comp, hs₀_coeff,
              coefficient_ofInner, real_inner_comm],
        ← quantizeSchwartzValue_quantizeFrequencyCLM htb, hD, quantizeSchwartzValue_comp_fst fsp]
      simp only [fsp, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      linear_combination -(Real.sin (x 0) : ℂ) * ∂_{e₀} u x * Complex.I_sq
    let g (t : ℝ) : ℝ := φ (t • e₀)
    let g' (t : ℝ) : ℝ := ∂_{e₀} φ (t • e₀)
    have hcoord_eq (x : CoordinateSpace 1) : x = x 0 • e₀ := by
      ext i; obtain rfl : i = 0 := Subsingleton.elim i 0; simp [e₀]
    have hg_deriv (t : ℝ) : HasDerivAt g (g' t) t := by
      have h := (φ.differentiableAt (x := t • e₀)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).smul_const e₀)
      simpa only [Function.comp_def, id_eq, one_smul, SchwartzMap.lineDerivOp_apply_eq_fderiv,
        g, g'] using h
    have hdu (x : CoordinateSpace 1) : ∂_{e₀} u x = (g' (x 0) : ℂ) := by
      have h := Complex.ofRealCLM.hasFDerivAt.comp (x := x)
        (φ.differentiableAt (x := x)).hasFDerivAt
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,
        show (u : CoordinateSpace 1 → ℂ) = Complex.ofRealCLM ∘ (φ : CoordinateSpace 1 → ℝ) from rfl,
        h.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        ← SchwartzMap.lineDerivOp_apply_eq_fderiv]
      dsimp only [g']; rw [← hcoord_eq x]
    have hre_pt (x : CoordinateSpace 1) :
        (⟪quantizeSchwartzValue a.coefficient u x, u x⟫_ℂ).re =
          Real.sin (x 0) * g' (x 0) * g (x 0) := by
      rw [hOp x, hdu x, show u x = (g (x 0) : ℂ) by dsimp only [u, g]; rw [← hcoord_eq x]; rfl,
        RCLike.inner_apply, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    have hcoord1 (h : ℝ → ℝ) : ∫ x : CoordinateSpace 1, h (x 0) = ∫ t : ℝ, h t := by
      let e : CoordinateSpace 1 ≃ᵐ ℝ :=
        (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.piUnique fun _ ↦ ℝ)
      have he : MeasurePreserving e volume volume :=
        (volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ)).comp
          (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
      exact he.integral_comp' (g := h)
    rw [re_integral_inner_quantize_eq ha_unif u, integral_congr_ae (.of_forall hre_pt),
      hcoord1 (fun t ↦ Real.sin t * g' t * g t)]
    exact integral_sin_mul_deriv_mul_neg hg_deriv
      (φ.continuous.comp (continuous_id.smul continuous_const))
      ((∂_{e₀} φ).continuous.comp (continuous_id.smul continuous_const))
      (fun {t} ht ↦ b₀.zero_of_le_dist (by
        rw [dist_zero_right, norm_smul, Real.norm_eq_abs, show ‖e₀‖ = 1 by simp [e₀], mul_one]
        exact ht))
      (by
        simp [g, φ,
          b₀.one_of_mem_closedBall (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 4))])

end Sharpness

end PaperLib.Analysis.Pseudodifferential
