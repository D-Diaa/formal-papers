module

public import TauCeti.Analysis.Pseudodifferential.Adjoint.Expansion
public import TauCeti.Analysis.Pseudodifferential.CalderonVaillancourt
public import TauCeti.Analysis.Pseudodifferential.Composition.Basic
public import TauCeti.Analysis.Pseudodifferential.Composition.Expansion
public import TauCeti.Analysis.Pseudodifferential.Frequency.Multiplier
public import TauCeti.Analysis.Pseudodifferential.SchwartzMapping
public import TauCeti.Analysis.Pseudodifferential.Symbol.Basic

import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# Uniform Quantization Adjoint Identities, Sobolev Mapping, and Bessel Commutators

This module derives formal-adjoint identities for `quantizeUniformCLM`, extends uniform
pseudodifferential operators of real order `m` from `H^m(ℝⁿ; V)` to `L²(ℝⁿ; W)`, establishes
order-zero and negative-order quadratic-form bounds, and proves the Bessel-potential commutator
theorem `[J^s, Op(L)]`.

## Main declarations

* `TauCeti.Symbol.isUniform_sum`, `TauCeti.Symbol.toLp_quantizeUniformCLM_eq_of_ae`: finite-sum
  closure of uniform symbols and `L²` identification.
* `TauCeti.Symbol.integral_inner_quantizeUniformCLM_adjoint`,
  `TauCeti.Symbol.inner_toLp_quantizeUniformCLM_adjoint`: integral and `L²` inner-product
  formal-adjoint identities for `quantizeUniformCLM`.
* `TauCeti.Symbol.IsUniform.exists_quantizeSobolevToLp`,
  `TauCeti.Symbol.IsUniform.exists_norm_quantizeUniformCLM_toLp_le`,
  `TauCeti.Symbol.IsUniform.exists_abs_re_integral_inner_quantize_order_zero_le`,
  `TauCeti.Symbol.IsUniform.exists_abs_re_integral_inner_quantizeSchwartzValue_le`: `H^m → L²`
  boundedness and order-zero / order-`-1` quadratic-form bounds.
* `TauCeti.Symbol.exists_besselPotential_commutator_symbol`,
  `TauCeti.Symbol.exists_norm_besselPotential_commutator_le`: Bessel-potential commutator
  representation `[J^s, Op(L)] = Op(r)` and quantitative `H^{s + m - 1} → L²` estimate.
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform Finset Metric Set
open scoped ContDiff RealInnerProductSpace InnerProductSpace SchwartzMap BesselPotentialSpace

namespace TauCeti.Symbol

section UniformSharp

variable {n : ℕ} {m : ℝ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- Finite sums preserve uniform symbol estimates. -/
theorem isUniform_sum {ι : Type*} (s : Finset ι) {a : ι → Symbol n V W m}
    (ha : ∀ i ∈ s, (a i).IsUniform) : (∑ i ∈ s, a i).IsUniform := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isUniform_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (ha i (mem_insert_self i s)).add (ih fun j hj ↦ ha j (mem_insert_of_mem hj))

/-- Identification in `L²(ℝⁿ; W)` of `quantizeUniformCLM a ha u` with any `L²` function agreeing
almost everywhere with `quantizeSchwartzValue a.coefficient u`. -/
theorem toLp_quantizeUniformCLM_eq_of_ae {a : Symbol n V W m} (ha : a.IsUniform)
    {u : 𝓢(CoordinateSpace n, V)} {g : Lp W 2 (volume : Measure (CoordinateSpace n))}
    (hg : g =ᵐ[volume] quantizeSchwartzValue a.coefficient u) :
    (quantizeUniformCLM a ha u).toLp 2 volume = g :=
  Lp.ext (((quantizeUniformCLM a ha u).coeFn_toLp 2 volume).trans
    ((coe_quantizeUniformCLM a ha u) ▸ hg.symm))

end UniformSharp

section AdjointAndSobolev

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- Integral formal-adjoint identity for `quantizeUniformCLM` of a compactly supported symbol `b`
between complex Hilbert spaces. -/
theorem integral_inner_quantizeUniformCLM_adjoint {m : ℝ} {b : Symbol n V W m}
    (hb : b.HasCompactSpatialSupport) (u : 𝓢(CoordinateSpace n, V))
    (v : 𝓢(CoordinateSpace n, W)) :
    ∫ x, ⟪quantizeUniformCLM b hb.isUniform u x, v x⟫_ℂ =
      ∫ x, ⟪u x, quantizeUniformCLM (b.adjoint hb) (isUniform_adjoint b hb) v x⟫_ℂ := by
  simp only [quantizeUniformCLM_apply]; exact integral_inner_quantizeSchwartzValue_adjoint b hb u v

/-- `L²` inner-product formal-adjoint identity for `quantizeUniformCLM` of a compactly supported
symbol `b` between complex Hilbert spaces. -/
theorem inner_toLp_quantizeUniformCLM_adjoint {m : ℝ} {b : Symbol n V W m}
    (hb : b.HasCompactSpatialSupport) (u : 𝓢(CoordinateSpace n, V))
    (v : 𝓢(CoordinateSpace n, W)) :
    ⟪(quantizeUniformCLM b hb.isUniform u).toLp 2, v.toLp 2⟫_ℂ =
      ⟪u.toLp 2, (quantizeUniformCLM (b.adjoint hb) (isUniform_adjoint b hb) v).toLp 2⟫_ℂ := by
  rw [SchwartzMap.inner_toL2_toL2_eq (μ := volume), SchwartzMap.inner_toL2_toL2_eq (μ := volume)]
  exact integral_inner_quantizeUniformCLM_adjoint hb u v

private lemma hasTemperateGrowth_besselWeight_ofReal (r : ℝ) :
    (fun ζ : CoordinateSpace n ↦ (((1 + ‖ζ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)).HasTemperateGrowth :=
  Complex.ofRealCLM.hasTemperateGrowth.comp
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow (CoordinateSpace n) (r / 2))

/-- Every uniform symbol `a ∈ S^m_{\mathrm{unif}}(ℝⁿ; 𝓛(V, W))` between complex Hilbert spaces
extends to a continuous linear operator `H^m(ℝⁿ; V) →L[ℂ] L²(ℝⁿ; W)`. -/
theorem IsUniform.exists_quantizeSobolevToLp {m : ℝ} {a : Symbol n V W m} (ha : a.IsUniform) :
    ∃ T : H^{m}(CoordinateSpace n, V) →L[ℂ] Lp W 2 (volume : Measure (CoordinateSpace n)),
      ∀ u : 𝓢(CoordinateSpace n, V),
        T (SchwartzMap.toBesselPotentialSpaceCLM m 2 u) =ᵐ[volume]
          quantizeSchwartzValue a.coefficient u := by
  have hm0 : m + -m ≤ 0 := by linarith
  let a₀ : Symbol n V W 0 := Symbol.inclusion hm0 (a.comp (besselPotential (-m)))
  obtain ⟨T₀, hT₀⟩ := a₀.exists_quantizeUniformOrderZeroLp
    ((ha.comp (isUniform_besselPotential (-m))).inclusion hm0)
  let J : H^{m}(CoordinateSpace n, V) →L[ℂ] Lp V 2 (volume : Measure (CoordinateSpace n)) :=
    (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) V m 2).toContinuousLinearEquiv
  refine ⟨T₀ ∘L J, fun u ↦ ?_⟩
  let w : 𝓢(CoordinateSpace n, V) := SchwartzMap.fourierMultiplierCLM V
    (fun ζ : CoordinateSpace n ↦ (((1 + ‖ζ‖ ^ 2) ^ (m / 2) : ℝ) : ℂ)) u
  have hJu : J (SchwartzMap.toBesselPotentialSpaceCLM m 2 u) = w.toLp 2 volume := by
    change (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) V m 2)
      (SchwartzMap.toBesselPotentialSpaceCLM m 2 u) = w.toLp 2 volume
    rw [BesselPotentialSpace.toLpₗᵢ_apply, SchwartzMap.toLp_toBesselPotentialSpaceCLM]
  have hu_eq : u = SchwartzMap.fourierMultiplierCLM V
      (fun ζ : CoordinateSpace n ↦ (((1 + ‖ζ‖ ^ 2) ^ ((-m) / 2) : ℝ) : ℂ)) w := by
    simpa only [w, neg_div, neg_neg] using
      (SchwartzMap.fourierMultiplierCLM_one_add_norm_sq_rpow_fourierMultiplierCLM_neg (-m) u).symm
  have hq : quantizeSchwartzValue a₀.coefficient w = quantizeSchwartzValue a.coefficient u := by
    funext x; conv_rhs => rw [hu_eq]
    rw [quantizeSchwartzValue_fourierMultiplierCLM (hasTemperateGrowth_besselWeight_ofReal (-m))]
    exact quantizeSchwartzValue_congr_left (fun ξ ↦ by simp [a₀]) w
  rw [ContinuousLinearMap.comp_apply, hJu, ← hq]; exact hT₀ w

/-- Quantitative Schwartz-space bound `‖Op(a) u‖_{L²} ≤ C ‖u‖_{H^m}` for a uniform symbol `a`. -/
theorem IsUniform.exists_norm_quantizeUniformCLM_toLp_le {m : ℝ} {a : Symbol n V W m}
    (ha : a.IsUniform) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, V),
      ‖(quantizeUniformCLM a ha u).toLp 2‖ ≤ C * ‖SchwartzMap.toBesselPotentialSpaceCLM m 2 u‖ := by
  obtain ⟨T, hT⟩ := ha.exists_quantizeSobolevToLp
  refine ⟨‖T‖, ContinuousLinearMap.opNorm_nonneg T, fun u ↦ ?_⟩
  rw [toLp_quantizeUniformCLM_eq_of_ae ha (hT u)]
  exact T.le_opNorm _

/-- Order-zero quadratic form bound `|Re ∫ ⟪Op(r) u, u⟫| ≤ C ‖u‖_{L²}²` for a uniform symbol
`r ∈ S^0_{\mathrm{unif}}(ℝⁿ; 𝓛(V))`. -/
theorem IsUniform.exists_abs_re_integral_inner_quantize_order_zero_le {r : Symbol n V V 0}
    (hr : r.IsUniform) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, V),
      |(∫ x, ⟪quantizeSchwartzValue r.coefficient u x, u x⟫_ℂ).re| ≤
        C * ‖u.toLp 2 volume‖ ^ 2 := by
  obtain ⟨T, hT⟩ := r.exists_quantizeUniformOrderZeroLp hr
  refine ⟨‖T‖, T.opNorm_nonneg, fun u ↦ ?_⟩
  have hlp : ∫ x, ⟪quantizeSchwartzValue r.coefficient u x, u x⟫_ℂ =
      ⟪T (u.toLp 2 volume), u.toLp 2 volume⟫_ℂ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hT u, u.coeFn_toLp 2 volume] with x h₁ h₂; rw [h₁, h₂]
  rw [hlp]
  calc |(⟪T (u.toLp 2 volume), u.toLp 2 volume⟫_ℂ).re|
      ≤ ‖T (u.toLp 2 volume)‖ * ‖u.toLp 2 volume‖ :=
        (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ ‖T‖ * ‖u.toLp 2 volume‖ * ‖u.toLp 2 volume‖ :=
        mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg _)
    _ = ‖T‖ * ‖u.toLp 2 volume‖ ^ 2 := by ring

/-- Negative-order quadratic error absorption for a uniform symbol `r` of order `-1`. -/
theorem IsUniform.exists_abs_re_integral_inner_quantizeSchwartzValue_le
    {r : Symbol n V V (-1)} (hr : r.IsUniform) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, V),
      |(∫ x, ⟪quantizeSchwartzValue r.coefficient u x, u x⟫_ℂ).re| ≤
        ε * ‖u.toLp 2‖ ^ 2 + C * ‖SchwartzMap.toBesselPotentialSpaceCLM (-1) 2 u‖ ^ 2 := by
  obtain ⟨M, _, hM⟩ := hr.exists_norm_quantizeUniformCLM_toLp_le
  refine ⟨M ^ 2 / (4 * ε), by positivity, fun u ↦ ?_⟩
  have hint : ∫ x, ⟪quantizeSchwartzValue r.coefficient u x, u x⟫_ℂ =
      ⟪(quantizeUniformCLM r hr u).toLp 2 volume, u.toLp 2 volume⟫_ℂ := by
    rw [SchwartzMap.inner_toL2_toL2_eq (μ := volume)]; simp only [quantizeUniformCLM_apply]
  have hre : |(∫ x, ⟪quantizeSchwartzValue r.coefficient u x, u x⟫_ℂ).re| ≤
      M * ‖SchwartzMap.toBesselPotentialSpaceCLM (-1) 2 u‖ * ‖u.toLp 2 volume‖ := by
    rw [hint]; exact ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans
      (mul_le_mul_of_nonneg_right (hM u) (norm_nonneg _))
  refine hre.trans ?_
  rw [← sub_nonneg, show ε * ‖u.toLp 2 volume‖ ^ 2 + M ^ 2 / (4 * ε) *
      ‖SchwartzMap.toBesselPotentialSpaceCLM (-1) 2 u‖ ^ 2 -
      M * ‖SchwartzMap.toBesselPotentialSpaceCLM (-1) 2 u‖ * ‖u.toLp 2 volume‖ =
    (2 * ε * ‖u.toLp 2 volume‖ - M * ‖SchwartzMap.toBesselPotentialSpaceCLM (-1) 2 u‖) ^ 2 /
      (4 * ε) by field_simp; ring]
  positivity

/-- Bessel-potential commutator representation `[J^s, Op(L)] = Op(r)` with `r` uniform of order
`s + m - 1`. -/
theorem exists_besselPotential_commutator_symbol (s m : ℝ) (L : Symbol n V V m)
    (hL : L.HasCompactSpatialSupport) :
    ∃ r : Symbol n V V (s + m - 1), ∃ hr : r.IsUniform, ∀ u : 𝓢(CoordinateSpace n, V),
      quantizeUniformCLM (besselPotential s) (isUniform_besselPotential s)
          (quantizeUniformCLM L hL.isUniform u) -
        quantizeUniformCLM L hL.isUniform
          (quantizeUniformCLM (besselPotential s) (isUniform_besselPotential s) u) =
        quantizeUniformCLM r hr u := by
  have hord : s + m - (1 : ℕ) ≤ s + m - 1 := by simp
  let r : Symbol n V V (s + m - 1) :=
    Symbol.inclusion hord ((besselPotential s).sharpRemainder L hL 1)
  have hr : r.IsUniform := ((isUniform_besselPotential s).sharpRemainder hL 1).inclusion hord
  refine ⟨r, hr, fun u ↦ ?_⟩
  have h1 : quantizeUniformCLM (besselPotential s) (isUniform_besselPotential s)
        (quantizeUniformCLM L hL.isUniform u) =
      quantizeUniformCLM ((besselPotential s).sharp L hL)
        ((isUniform_besselPotential s).sharp hL) u := by
    rw [quantizeUniformCLM_sharp (isUniform_besselPotential s) hL, ContinuousLinearMap.comp_apply]
  have h2 : quantizeUniformCLM L hL.isUniform
        (quantizeUniformCLM (besselPotential s) (isUniform_besselPotential s) u) =
      quantizeUniformCLM ((besselPotential s).comp L)
        ((isUniform_besselPotential s).comp hL.isUniform) u := by
    ext x; simp only [quantizeUniformCLM_apply]
    rw [show quantizeUniformCLM (besselPotential s) (isUniform_besselPotential s) u =
        SchwartzMap.fourierMultiplierCLM V
          (fun ζ : CoordinateSpace n ↦ (((1 + ‖ζ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) u by
        ext y; rw [quantizeUniformCLM_apply, quantizeSchwartzValue_besselPotential],
      quantizeSchwartzValue_fourierMultiplierCLM (hasTemperateGrowth_besselWeight_ofReal s)]
    exact quantizeSchwartzValue_congr_left (fun _ ↦ by simp) u
  have hexp : (besselPotential s).sharp L hL =
      (besselPotential s).comp L + Symbol.inclusion (by linarith) r :=
    Symbol.ext (funext fun p ↦ by simp [r])
  have hsum := DFunLike.congr_fun (quantizeUniformCLM_add
    ((isUniform_besselPotential s).comp hL.isUniform) (hr.inclusion (by linarith))) u
  rw [add_apply, quantizeUniformCLM_inclusion hr (by linarith)] at hsum
  have hsharp : quantizeUniformCLM ((besselPotential s).sharp L hL)
        ((isUniform_besselPotential s).sharp hL) u =
      quantizeUniformCLM ((besselPotential s).comp L)
        ((isUniform_besselPotential s).comp hL.isUniform) u + quantizeUniformCLM r hr u :=
    (SchwartzMap.ext fun x ↦ by simp only [quantizeUniformCLM_apply, hexp]).trans hsum
  rw [h1, h2, hsharp, add_sub_cancel_left]

/-- Quantitative Bessel-potential commutator estimate on Schwartz space. -/
theorem exists_norm_besselPotential_commutator_le (s m : ℝ) (L : Symbol n V V m)
    (hL : L.HasCompactSpatialSupport) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, V),
      ‖(quantizeUniformCLM (besselPotential s) (isUniform_besselPotential s)
          (quantizeUniformCLM L hL.isUniform u) -
        quantizeUniformCLM L hL.isUniform
          (quantizeUniformCLM (besselPotential s) (isUniform_besselPotential s) u)).toLp 2‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM (s + m - 1) 2 u‖ := by
  obtain ⟨r, hr, hcomm⟩ := exists_besselPotential_commutator_symbol s m L hL
  obtain ⟨C, hC0, hC⟩ := hr.exists_norm_quantizeUniformCLM_toLp_le
  exact ⟨C, hC0, fun u ↦ by rw [hcomm u]; exact hC u⟩

end AdjointAndSobolev

end TauCeti.Symbol
