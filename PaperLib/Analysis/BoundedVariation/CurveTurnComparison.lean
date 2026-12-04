/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.BoundedVariation.DerivativeTurn
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Equivalence of Graph-Lift Curve Turn and Derivative Total Variation

Quantitative two-sided comparison and equivalence between the unit-speed graph-lift curve turn
`Analysis.eCurveTurnOn` (and `Analysis.curveTurnOn`) and the derivative total variation
`Analysis.eDerivVariationOn` (and `Analysis.derivVariationOn`) for Lipschitz scalar functions
composed with unit-speed curves.

## Main declarations

* `Analysis.eCurveTurnOn_le_eDerivVariationOn`: upper bound
  `eCurveTurnOn f r a b ≤ eDerivVariationOn r a b + 2 * eDerivVariationOn (f ∘ r) a b`.
* `Analysis.eDerivVariationOn_le_eCurveTurnOn_of_compact_ac`,
  `Analysis.eDerivVariationOn_le_eCurveTurnOn_of_absolutelyContinuousOnInterval`,
  `Analysis.eDerivVariationOn_le_eCurveTurnOn`,
  `Analysis.eDerivVariationOn_le_eCurveTurnOn_of_Icc`: lower bounds comparing
  `eDerivVariationOn (f ∘ r)` against `(1 + L ^ 2) ^ (3 / 2) * eCurveTurnOn f r` for curves
  that are absolutely continuous on every compact subinterval of `(a, b)`, globally absolutely
  continuous on `[a, b]`, or Lipschitz on `(a, b)` or `[a, b]`.
* `Analysis.exists_eCurveTurnOn_bound_iff_exists_eDerivVariationOn_bound`,
  `Analysis.exists_eCurveTurnOn_strict_bound_iff_exists_eDerivVariationOn_strict_bound`:
  extended-real equivalence of uniform linear variation bounds across any curve family.
* `Analysis.curveTurnOn_le_derivVariationOn`, `Analysis.derivVariationOn_le_curveTurnOn`,
  `Analysis.exists_curveTurnOn_bound_iff_exists_derivVariationOn_bound`: real-valued counterparts
  on finite-variation curves.
-/

@[expose] public section

open scoped ENNReal NNReal Topology
open Filter MeasureTheory Set

/-! ### Curve-turn vs derivative-variation quantitative bounds and equivalence -/

namespace Analysis

section CurveTurnBounds

private lemma norm_unitGraphTangent_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v₁ v₂ : E) (hv₁ : ‖v₁‖ = 1) (s₁ s₂ : ℝ) :
    let ρ₁ := Real.sqrt (1 + s₁ ^ 2)
    let ρ₂ := Real.sqrt (1 + s₂ ^ 2)
    ‖WithLp.toLp 2 (ρ₂⁻¹ • v₂, ρ₂⁻¹ * s₂) - WithLp.toLp 2 (ρ₁⁻¹ • v₁, ρ₁⁻¹ * s₁)‖ ≤
      ‖v₂ - v₁‖ + 2 * |s₂ - s₁| := by
  intro ρ₁ ρ₂
  have hρ₁ : 1 ≤ ρ₁ := Real.one_le_sqrt.mpr (by linarith [sq_nonneg s₁])
  have hρ₂ : 1 ≤ ρ₂ := Real.one_le_sqrt.mpr (by linarith [sq_nonneg s₂])
  have hρ₁_pos : 0 < ρ₁ := lt_of_lt_of_le zero_lt_one hρ₁
  have hρ₂_pos : 0 < ρ₂ := lt_of_lt_of_le zero_lt_one hρ₂
  have hρ_diff : |ρ₁ - ρ₂| ≤ |s₁ - s₂| := by
    have hsum_pos : 0 < ρ₁ + ρ₂ := add_pos hρ₁_pos hρ₂_pos
    have hs1_le : |s₁| ≤ ρ₁ := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    have hs2_le : |s₂| ≤ ρ₂ := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsq : ρ₁ ^ 2 - ρ₂ ^ 2 = s₁ ^ 2 - s₂ ^ 2 := by
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      ring
    have hid : |ρ₁ - ρ₂| * (ρ₁ + ρ₂) = |s₁ - s₂| * |s₁ + s₂| := by
      rw [← abs_of_pos hsum_pos, ← abs_mul, ← abs_mul]
      have hmul : (ρ₁ - ρ₂) * (ρ₁ + ρ₂) = (s₁ - s₂) * (s₁ + s₂) := by linarith
      rw [hmul]
    have hle : |ρ₁ - ρ₂| * (ρ₁ + ρ₂) ≤ |s₁ - s₂| * (ρ₁ + ρ₂) := by
      calc |ρ₁ - ρ₂| * (ρ₁ + ρ₂)
          = |s₁ - s₂| * |s₁ + s₂| := hid
        _ ≤ |s₁ - s₂| * (|s₁| + |s₂|) :=
            mul_le_mul_of_nonneg_left (abs_add_le s₁ s₂) (abs_nonneg _)
        _ ≤ |s₁ - s₂| * (ρ₁ + ρ₂) :=
            mul_le_mul_of_nonneg_left (add_le_add hs1_le hs2_le) (abs_nonneg _)
    exact le_of_mul_le_mul_right hle hsum_pos
  have hsplit : WithLp.toLp 2 (ρ₂⁻¹ • v₂, ρ₂⁻¹ * s₂) - WithLp.toLp 2 (ρ₁⁻¹ • v₁, ρ₁⁻¹ * s₁) =
      WithLp.toLp 2 (ρ₂⁻¹ • (v₂ - v₁), ρ₂⁻¹ * (s₂ - s₁)) +
        WithLp.toLp 2 ((ρ₂⁻¹ - ρ₁⁻¹) • v₁, (ρ₂⁻¹ - ρ₁⁻¹) * s₁) := by
    rw [← WithLp.toLp_sub, ← WithLp.toLp_add]
    congr 1
    ext
    · dsimp
      rw [smul_sub, sub_smul]
      abel
    · dsimp
      ring
  have hnorm1 : ‖WithLp.toLp 2 (ρ₂⁻¹ • (v₂ - v₁), ρ₂⁻¹ * (s₂ - s₁))‖ ≤
      ‖v₂ - v₁‖ + |s₂ - s₁| := by
    rw [WithLp.prod_norm_eq_of_L2, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h1 : ‖ρ₂⁻¹ • (v₂ - v₁)‖ ≤ ‖v₂ - v₁‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ₂_pos.le)]
      simpa using mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hρ₂) (norm_nonneg (v₂ - v₁))
    have h2 : ‖ρ₂⁻¹ * (s₂ - s₁)‖ ≤ |s₂ - s₁| := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hρ₂_pos)]
      simpa using mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hρ₂) (abs_nonneg (s₂ - s₁))
    calc ‖ρ₂⁻¹ • (v₂ - v₁)‖ ^ 2 + ‖ρ₂⁻¹ * (s₂ - s₁)‖ ^ 2
        ≤ ‖v₂ - v₁‖ ^ 2 + |s₂ - s₁| ^ 2 := by gcongr
      _ ≤ (‖v₂ - v₁‖ + |s₂ - s₁|) ^ 2 := by
          nlinarith [norm_nonneg (v₂ - v₁), abs_nonneg (s₂ - s₁)]
  have hnorm2 : ‖WithLp.toLp 2 ((ρ₂⁻¹ - ρ₁⁻¹) • v₁, (ρ₂⁻¹ - ρ₁⁻¹) * s₁)‖ ≤ |s₂ - s₁| := by
    rw [WithLp.prod_norm_eq_of_L2]
    dsimp
    have hsq : ‖(ρ₂⁻¹ - ρ₁⁻¹) • v₁‖ ^ 2 + |(ρ₂⁻¹ - ρ₁⁻¹) * s₁| ^ 2 =
        (ρ₂⁻¹ - ρ₁⁻¹) ^ 2 * (1 + s₁ ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, hv₁, mul_one, sq_abs, sq_abs]
      ring
    rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    have heq : ρ₂⁻¹ - ρ₁⁻¹ = (ρ₁ - ρ₂) / (ρ₁ * ρ₂) := by
      rw [inv_sub_inv hρ₂_pos.ne' hρ₁_pos.ne', mul_comm ρ₂ ρ₁]
    have hρ₁_eq : Real.sqrt (1 + s₁ ^ 2) = ρ₁ := rfl
    have hdiv_eq : |ρ₂⁻¹ - ρ₁⁻¹| * Real.sqrt (1 + s₁ ^ 2) = |ρ₁ - ρ₂| / ρ₂ := by
      rw [hρ₁_eq, heq, abs_div, abs_of_pos (mul_pos hρ₁_pos hρ₂_pos)]
      field_simp [hρ₁_pos.ne', hρ₂_pos.ne']
    rw [hdiv_eq, abs_sub_comm s₂ s₁]
    exact (div_le_self (abs_nonneg _) hρ₂).trans hρ_diff
  calc ‖WithLp.toLp 2 (ρ₂⁻¹ • v₂, ρ₂⁻¹ * s₂) - WithLp.toLp 2 (ρ₁⁻¹ • v₁, ρ₁⁻¹ * s₁)‖
      = ‖WithLp.toLp 2 (ρ₂⁻¹ • (v₂ - v₁), ρ₂⁻¹ * (s₂ - s₁)) +
          WithLp.toLp 2 ((ρ₂⁻¹ - ρ₁⁻¹) • v₁, (ρ₂⁻¹ - ρ₁⁻¹) * s₁)‖ := by rw [hsplit]
    _ ≤ ‖WithLp.toLp 2 (ρ₂⁻¹ • (v₂ - v₁), ρ₂⁻¹ * (s₂ - s₁))‖ +
          ‖WithLp.toLp 2 ((ρ₂⁻¹ - ρ₁⁻¹) • v₁, (ρ₂⁻¹ - ρ₁⁻¹) * s₁)‖ := norm_add_le _ _
    _ ≤ (‖v₂ - v₁‖ + |s₂ - s₁|) + |s₂ - s₁| := add_le_add hnorm1 hnorm2
    _ = ‖v₂ - v₁‖ + 2 * |s₂ - s₁| := by ring

/-- **Upper bound on curve turn by derivative variation**: along any unit-speed curve `r`, the
extended curve turn `eCurveTurnOn f r a b` is bounded by
`eDerivVariationOn r a b + 2 * eDerivVariationOn (f ∘ r) a b`. -/
theorem eCurveTurnOn_le_eDerivVariationOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) {r : ℝ → E} {a b : ℝ}
    (hr_unit : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ r t → ‖deriv r t‖ = 1) :
    eCurveTurnOn f r a b ≤ eDerivVariationOn r a b + 2 * eDerivVariationOn (f ∘ r) a b := by
  let S := {t ∈ Set.Ioo a b | DifferentiableAt ℝ r t ∧ DifferentiableAt ℝ (f ∘ r) t}
  let T_vec : ℝ → WithLp 2 (E × ℝ) := fun t ↦
    ‖deriv (graphLift f r) t‖⁻¹ • deriv (graphLift f r) t
  have hpoint : ∀ t₁ ∈ S, ∀ t₂ ∈ S,
      edist (T_vec t₂) (T_vec t₁) ≤
        edist (deriv r t₂) (deriv r t₁) +
          2 * edist (deriv (f ∘ r) t₂) (deriv (f ∘ r) t₁) := by
    intro t₁ ht₁ t₂ ht₂
    have hv₁ : ‖deriv r t₁‖ = 1 := hr_unit t₁ ht₁.1 ht₁.2.1
    have hv₂ : ‖deriv r t₂‖ = 1 := hr_unit t₂ ht₂.1 ht₂.2.1
    have hT₁ : T_vec t₁ = WithLp.toLp 2
        ((Real.sqrt (1 + (deriv (f ∘ r) t₁) ^ 2))⁻¹ • deriv r t₁,
         (Real.sqrt (1 + (deriv (f ∘ r) t₁) ^ 2))⁻¹ * deriv (f ∘ r) t₁) := by
      dsimp [T_vec]
      rw [norm_deriv_graphLift_eq_sqrt ht₁.2.2 hv₁, deriv_graphLift ht₁.2.1 ht₁.2.2]
      rfl
    have hT₂ : T_vec t₂ = WithLp.toLp 2
        ((Real.sqrt (1 + (deriv (f ∘ r) t₂) ^ 2))⁻¹ • deriv r t₂,
         (Real.sqrt (1 + (deriv (f ∘ r) t₂) ^ 2))⁻¹ * deriv (f ∘ r) t₂) := by
      dsimp [T_vec]
      rw [norm_deriv_graphLift_eq_sqrt ht₂.2.2 hv₂, deriv_graphLift ht₂.2.1 ht₂.2.2]
      rfl
    rw [hT₁, hT₂, edist_dist, dist_eq_norm]
    have hreal := norm_unitGraphTangent_sub_le (deriv r t₁) (deriv r t₂)
      hv₁ (deriv (f ∘ r) t₁) (deriv (f ∘ r) t₂)
    calc ENNReal.ofReal ‖WithLp.toLp 2 _ - WithLp.toLp 2 _‖
        ≤ ENNReal.ofReal (‖deriv r t₂ - deriv r t₁‖ +
            2 * |deriv (f ∘ r) t₂ - deriv (f ∘ r) t₁|) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal ‖deriv r t₂ - deriv r t₁‖ +
            ENNReal.ofReal (2 * |deriv (f ∘ r) t₂ - deriv (f ∘ r) t₁|) :=
          ENNReal.ofReal_add (norm_nonneg _) (by positivity)
      _ = edist (deriv r t₂) (deriv r t₁) +
            2 * edist (deriv (f ∘ r) t₂) (deriv (f ∘ r) t₁) := by
          rw [ENNReal.ofReal_mul zero_le_two, edist_dist, dist_eq_norm,
            edist_dist, Real.dist_eq]
          simp
  rw [eCurveTurnOn_def]
  refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ ↦ ?_
  calc ∑ i ∈ Finset.range n, edist (T_vec (u (i + 1))) (T_vec (u i))
      ≤ ∑ i ∈ Finset.range n,
          (edist (deriv r (u (i + 1))) (deriv r (u i)) +
            2 * edist (deriv (f ∘ r) (u (i + 1))) (deriv (f ∘ r) (u i))) :=
        Finset.sum_le_sum fun i _ ↦ hpoint (u i) (hu_mem i) (u (i + 1)) (hu_mem (i + 1))
    _ = (∑ i ∈ Finset.range n, edist (deriv r (u (i + 1))) (deriv r (u i))) +
          2 * ∑ i ∈ Finset.range n, edist (deriv (f ∘ r) (u (i + 1))) (deriv (f ∘ r) (u i)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ eDerivVariationOn r a b + 2 * eDerivVariationOn (f ∘ r) a b := by
        have h1 : ∑ i ∈ Finset.range n, edist (deriv r (u (i + 1))) (deriv r (u i)) ≤
            eDerivVariationOn r a b :=
          eVariationOn.sum_le hu_mono fun i ↦ ⟨(hu_mem i).1, (hu_mem i).2.1⟩
        have h2 : ∑ i ∈ Finset.range n, edist (deriv (f ∘ r) (u (i + 1))) (deriv (f ∘ r) (u i)) ≤
            eDerivVariationOn (f ∘ r) a b :=
          eVariationOn.sum_le hu_mono fun i ↦ ⟨(hu_mem i).1, (hu_mem i).2.2⟩
        gcongr

private lemma abs_deriv_comp_le_of_lipschitzOnWith {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {D : Set E} {f : E → ℝ} {r : ℝ → E} {L : ℝ≥0} {a b t : ℝ}
    (ht : t ∈ Set.Ioo a b) (hrD : Set.MapsTo r (Set.Ioo a b) D) (hf : LipschitzOnWith L f D)
    (hfr : DifferentiableAt ℝ (f ∘ r) t) (hr_unit : ‖deriv r t‖ = 1) :
    |deriv (f ∘ r) t| ≤ L := by
  have hdr : DifferentiableAt ℝ r t := by
    by_contra h
    rw [deriv_zero_of_not_differentiableAt h, norm_zero] at hr_unit
    exact zero_ne_one hr_unit
  have htend1 : Tendsto (fun x ↦ ‖slope (f ∘ r) t x‖) (𝓝[≠] t) (𝓝 ‖deriv (f ∘ r) t‖) :=
    hfr.hasDerivAt.tendsto_slope.norm
  have htend2 : Tendsto (fun x ↦ (L : ℝ) * ‖slope r t x‖) (𝓝[≠] t) (𝓝 ((L : ℝ) * ‖deriv r t‖)) :=
    (hdr.hasDerivAt.tendsto_slope.norm).const_mul (L : ℝ)
  have hev : ∀ᶠ x in 𝓝[≠] t, ‖slope (f ∘ r) t x‖ ≤ (L : ℝ) * ‖slope r t x‖ := by
    have hmem : Set.Ioo a b ∈ 𝓝[≠] t := nhdsWithin_le_nhds (Ioo_mem_nhds ht.1 ht.2)
    rw [lipschitzOnWith_iff_dist_le_mul] at hf
    refine Filter.eventually_of_mem hmem fun x hx ↦ ?_
    rw [slope_def_module, slope_def_module, norm_smul, norm_smul]
    have hsub_le : ‖(f ∘ r) x - (f ∘ r) t‖ ≤ (L : ℝ) * ‖r x - r t‖ := by
      simpa [Real.dist_eq, dist_eq_norm] using hf (r x) (hrD hx) (r t) (hrD ht)
    have hnn : (0 : ℝ) ≤ ‖(x - t)⁻¹‖ := norm_nonneg _
    have hmul : ‖(x - t)⁻¹‖ * ‖(f ∘ r) x - (f ∘ r) t‖ ≤
        ‖(x - t)⁻¹‖ * ((L : ℝ) * ‖r x - r t‖) :=
      mul_le_mul_of_nonneg_left hsub_le hnn
    calc ‖(x - t)⁻¹‖ * ‖(f ∘ r) x - (f ∘ r) t‖
        ≤ ‖(x - t)⁻¹‖ * ((L : ℝ) * ‖r x - r t‖) := hmul
      _ = (L : ℝ) * (‖(x - t)⁻¹‖ * ‖r x - r t‖) := by ring
  have hle := le_of_tendsto_of_tendsto htend1 htend2 hev
  simpa [Real.norm_eq_abs, hr_unit] using hle

private lemma abs_sub_le_of_pos_slopes {L : ℝ} (hL : 0 ≤ L) {s₁ s₂ : ℝ}
    (hs₁_pos : 0 < s₁) (hs₂_pos : 0 < s₂) (hs₁ : s₁ ≤ L) (hs₂ : s₂ ≤ L) :
    let ρ₁ := Real.sqrt (1 + s₁ ^ 2)
    let ρ₂ := Real.sqrt (1 + s₂ ^ 2)
    |s₂ - s₁| ≤ (1 + L ^ 2) * Real.sqrt (1 + L ^ 2) * |ρ₂⁻¹ * s₂ - ρ₁⁻¹ * s₁| := by
  intro ρ₁ ρ₂
  set S_L := Real.sqrt (1 + L ^ 2)
  have hS_pos : 0 < S_L := Real.sqrt_pos.mpr (by positivity)
  have hρ₁_pos : 0 < ρ₁ := Real.sqrt_pos.mpr (by positivity)
  have hρ₂_pos : 0 < ρ₂ := Real.sqrt_pos.mpr (by positivity)
  have hρ₁_le : ρ₁ ≤ S_L := Real.sqrt_le_sqrt (by nlinarith)
  have hρ₂_le : ρ₂ ≤ S_L := Real.sqrt_le_sqrt (by nlinarith)
  have hsum_pos : 0 < s₂ + s₁ := by linarith
  have hρ_sum_pos : 0 < s₂ * ρ₁ + s₁ * ρ₂ := by positivity
  have hρ_sum_le : s₂ * ρ₁ + s₁ * ρ₂ ≤ (s₂ + s₁) * S_L := by nlinarith
  have hid : (s₂ * ρ₁ - s₁ * ρ₂) * (s₂ * ρ₁ + s₁ * ρ₂) = (s₂ - s₁) * (s₂ + s₁) := by
    have h1 : ρ₁ ^ 2 = 1 + s₁ ^ 2 := Real.sq_sqrt (by positivity)
    have h2 : ρ₂ ^ 2 = 1 + s₂ ^ 2 := Real.sq_sqrt (by positivity)
    calc (s₂ * ρ₁ - s₁ * ρ₂) * (s₂ * ρ₁ + s₁ * ρ₂)
        = s₂ ^ 2 * ρ₁ ^ 2 - s₁ ^ 2 * ρ₂ ^ 2 := by ring
      _ = s₂ ^ 2 * (1 + s₁ ^ 2) - s₁ ^ 2 * (1 + s₂ ^ 2) := by rw [h1, h2]
      _ = (s₂ - s₁) * (s₂ + s₁) := by ring
  have habs_eq : |s₂ - s₁| * (s₂ + s₁) = |s₂ * ρ₁ - s₁ * ρ₂| * (s₂ * ρ₁ + s₁ * ρ₂) := by
    rw [← abs_of_pos hsum_pos, ← abs_of_pos hρ_sum_pos, ← abs_mul, ← abs_mul, hid]
  have habs_le : |s₂ - s₁| * (s₂ + s₁) ≤ |s₂ * ρ₁ - s₁ * ρ₂| * ((s₂ + s₁) * S_L) :=
    habs_eq ▸ mul_le_mul_of_nonneg_left hρ_sum_le (abs_nonneg _)
  have hstep1 : |s₂ - s₁| ≤ S_L * |s₂ * ρ₁ - s₁ * ρ₂| := by
    have hre : |s₂ * ρ₁ - s₁ * ρ₂| * ((s₂ + s₁) * S_L) =
        (S_L * |s₂ * ρ₁ - s₁ * ρ₂|) * (s₂ + s₁) := by ring
    exact le_of_mul_le_mul_right (hre ▸ habs_le) hsum_pos
  have hnum : s₂ * ρ₁ - s₁ * ρ₂ = (ρ₁ * ρ₂) * (ρ₂⁻¹ * s₂ - ρ₁⁻¹ * s₁) := by
    field_simp [hρ₁_pos.ne', hρ₂_pos.ne']
  rw [hnum, abs_mul, abs_of_pos (mul_pos hρ₁_pos hρ₂_pos)] at hstep1
  have hρ_prod : ρ₁ * ρ₂ ≤ 1 + L ^ 2 := by
    calc ρ₁ * ρ₂ ≤ S_L * S_L := mul_le_mul hρ₁_le hρ₂_le hρ₂_pos.le hS_pos.le
      _ = 1 + L ^ 2 := Real.mul_self_sqrt (by positivity)
  calc |s₂ - s₁|
      ≤ S_L * ((ρ₁ * ρ₂) * |ρ₂⁻¹ * s₂ - ρ₁⁻¹ * s₁|) := hstep1
    _ ≤ S_L * ((1 + L ^ 2) * |ρ₂⁻¹ * s₂ - ρ₁⁻¹ * s₁|) := by
        refine mul_le_mul_of_nonneg_left ?_ hS_pos.le
        exact mul_le_mul_of_nonneg_right hρ_prod (abs_nonneg _)
    _ = (1 + L ^ 2) * S_L * |ρ₂⁻¹ * s₂ - ρ₁⁻¹ * s₁| := by ring

private lemma abs_sub_le_rpow_three_halves_mul_norm_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L : ℝ} (hL : 0 ≤ L) {s₁ s₂ : ℝ} (hs₁ : |s₁| ≤ L) (hs₂ : |s₂| ≤ L)
    (v₁ v₂ : E) :
    let ρ₁ := Real.sqrt (1 + s₁ ^ 2)
    let ρ₂ := Real.sqrt (1 + s₂ ^ 2)
    |s₂ - s₁| ≤ (1 + L ^ 2) ^ ((3 : ℝ) / 2) *
      ‖WithLp.toLp 2 (ρ₂⁻¹ • v₂, ρ₂⁻¹ * s₂) - WithLp.toLp 2 (ρ₁⁻¹ • v₁, ρ₁⁻¹ * s₁)‖ := by
  intro ρ₁ ρ₂
  set S_L := Real.sqrt (1 + L ^ 2)
  have hS_pos : 0 < S_L := Real.sqrt_pos.mpr (by positivity)
  have hρ₁_pos : 0 < ρ₁ := Real.sqrt_pos.mpr (by positivity)
  have hρ₂_pos : 0 < ρ₂ := Real.sqrt_pos.mpr (by positivity)
  have hs1_sq : s₁ ^ 2 ≤ L ^ 2 := by
    simpa [sq_abs] using sq_le_sq' (abs_le.mp hs₁).1 (abs_le.mp hs₁).2
  have hs2_sq : s₂ ^ 2 ≤ L ^ 2 := by
    simpa [sq_abs] using sq_le_sq' (abs_le.mp hs₂).1 (abs_le.mp hs₂).2
  have hρ₁_le : ρ₁ ≤ S_L := Real.sqrt_le_sqrt (by linarith)
  have hρ₂_le : ρ₂ ≤ S_L := Real.sqrt_le_sqrt (by linarith)
  have hrpow : (1 + L ^ 2) ^ ((3 : ℝ) / 2) = (1 + L ^ 2) * S_L := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hsnd_bound : |s₂ - s₁| ≤ (1 + L ^ 2) * S_L * |ρ₂⁻¹ * s₂ - ρ₁⁻¹ * s₁| := by
    rcases le_or_gt (s₁ * s₂) 0 with hmul | hmul
    · have habs_sub : |s₂ - s₁| = |s₂| + |s₁| := by
        rcases le_total 0 s₁ with h1 | h1 <;> rcases le_total 0 s₂ with h2 | h2
        · have h12 : s₁ * s₂ = 0 := le_antisymm hmul (mul_nonneg h1 h2)
          rcases mul_eq_zero.mp h12 with rfl | rfl <;> simp [abs_of_nonneg, h1, h2]
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos h2, abs_of_nonneg h1]; ring
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg h2, abs_of_nonpos h1]; ring
        · have h12 : s₁ * s₂ = 0 := le_antisymm hmul (mul_nonneg_of_nonpos_of_nonpos h1 h2)
          rcases mul_eq_zero.mp h12 with rfl | rfl <;> simp [abs_of_nonpos, h1, h2]
      have hmul_inv : (ρ₁⁻¹ * s₁) * (ρ₂⁻¹ * s₂) ≤ 0 := by
        have heq : (ρ₁⁻¹ * s₁) * (ρ₂⁻¹ * s₂) = (ρ₁⁻¹ * ρ₂⁻¹) * (s₁ * s₂) := by ring
        rw [heq]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hmul
      have habs_inv : |ρ₂⁻¹ * s₂ - ρ₁⁻¹ * s₁| = ρ₂⁻¹ * |s₂| + ρ₁⁻¹ * |s₁| := by
        have hsub_eq : |ρ₂⁻¹ * s₂ - ρ₁⁻¹ * s₁| = |ρ₂⁻¹ * s₂| + |ρ₁⁻¹ * s₁| := by
          rcases le_total 0 (ρ₁⁻¹ * s₁) with h1 | h1 <;>
            rcases le_total 0 (ρ₂⁻¹ * s₂) with h2 | h2
          · have h12 : (ρ₁⁻¹ * s₁) * (ρ₂⁻¹ * s₂) = 0 := le_antisymm hmul_inv (mul_nonneg h1 h2)
            rcases mul_eq_zero.mp h12 with h0 | h0 <;> simp [h0, abs_of_nonneg, h1, h2]
          · rw [abs_of_nonpos (by linarith), abs_of_nonpos h2, abs_of_nonneg h1]; ring
          · rw [abs_of_nonneg (by linarith), abs_of_nonneg h2, abs_of_nonpos h1]; ring
          · have h12 : (ρ₁⁻¹ * s₁) * (ρ₂⁻¹ * s₂) = 0 :=
              le_antisymm hmul_inv (mul_nonneg_of_nonpos_of_nonpos h1 h2)
            rcases mul_eq_zero.mp h12 with h0 | h0 <;> simp [h0, abs_of_nonpos, h1, h2]
        rw [hsub_eq, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hρ₂_pos),
          abs_of_pos (inv_pos.mpr hρ₁_pos)]
      have hinv1 : S_L⁻¹ ≤ ρ₁⁻¹ := inv_anti₀ hρ₁_pos hρ₁_le
      have hinv2 : S_L⁻¹ ≤ ρ₂⁻¹ := inv_anti₀ hρ₂_pos hρ₂_le
      have h1 : |s₂ - s₁| ≤ S_L * |ρ₂⁻¹ * s₂ - ρ₁⁻¹ * s₁| := by
        rw [habs_sub, habs_inv]
        have hlow : S_L⁻¹ * (|s₂| + |s₁|) ≤ ρ₂⁻¹ * |s₂| + ρ₁⁻¹ * |s₁| := by
          rw [mul_add]
          exact add_le_add (mul_le_mul_of_nonneg_right hinv2 (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hinv1 (abs_nonneg _))
        have hmul_S := mul_le_mul_of_nonneg_left hlow hS_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hS_pos.ne', one_mul] at hmul_S
      have hL2 : (1 : ℝ) ≤ 1 + L ^ 2 := by linarith [sq_nonneg L]
      calc |s₂ - s₁|
          ≤ 1 * (S_L * |ρ₂⁻¹ * s₂ - ρ₁⁻¹ * s₁|) := by simpa using h1
        _ ≤ (1 + L ^ 2) * (S_L * |ρ₂⁻¹ * s₂ - ρ₁⁻¹ * s₁|) :=
            mul_le_mul_of_nonneg_right hL2 (by positivity)
        _ = (1 + L ^ 2) * S_L * |ρ₂⁻¹ * s₂ - ρ₁⁻¹ * s₁| := by ring
    · rcases mul_pos_iff.mp hmul with ⟨hs1_pos, hs2_pos⟩ | ⟨hs1_neg, hs2_neg⟩
      · exact abs_sub_le_of_pos_slopes hL hs1_pos hs2_pos
          ((abs_of_pos hs1_pos) ▸ hs₁) ((abs_of_pos hs2_pos) ▸ hs₂)
      · have hs1' : -s₁ ≤ L := (abs_of_neg hs1_neg) ▸ hs₁
        have hs2' : -s₂ ≤ L := (abs_of_neg hs2_neg) ▸ hs₂
        have hpos := abs_sub_le_of_pos_slopes hL (neg_pos.mpr hs1_neg) (neg_pos.mpr hs2_neg)
          hs1' hs2'
        dsimp only at hpos
        rw [neg_sq s₁, neg_sq s₂] at hpos
        rw [show (-s₂) - (-s₁) = -(s₂ - s₁) by ring, abs_neg] at hpos
        rw [show (Real.sqrt (1 + s₂ ^ 2))⁻¹ * (-s₂) - (Real.sqrt (1 + s₁ ^ 2))⁻¹ * (-s₁) =
          -(ρ₂⁻¹ * s₂ - ρ₁⁻¹ * s₁) by ring, abs_neg] at hpos
        exact hpos
  have hsnd_le_norm : |ρ₂⁻¹ * s₂ - ρ₁⁻¹ * s₁| ≤
      ‖WithLp.toLp 2 (ρ₂⁻¹ • v₂, ρ₂⁻¹ * s₂) - WithLp.toLp 2 (ρ₁⁻¹ • v₁, ρ₁⁻¹ * s₁)‖ := by
    rw [← WithLp.toLp_sub, WithLp.prod_norm_eq_of_L2]
    exact Real.le_sqrt_of_sq_le (by simp [sq_abs, norm_nonneg])
  rw [hrpow]
  exact hsnd_bound.trans (mul_le_mul_of_nonneg_left hsnd_le_norm (by positivity))

private lemma eVariationOn_deriv_comp_joint_le_eCurveTurnOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {D : Set E} {f : E → ℝ} {r : ℝ → E} {L : ℝ≥0} {a b : ℝ}
    (hrD : Set.MapsTo r (Set.Ioo a b) D) (hf : LipschitzOnWith L f D)
    (hr_unit : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ r t → ‖deriv r t‖ = 1) :
    eVariationOn (deriv (f ∘ r))
        {t ∈ Set.Ioo a b | DifferentiableAt ℝ r t ∧ DifferentiableAt ℝ (f ∘ r) t} ≤
      ENNReal.ofReal ((1 + (L : ℝ) ^ 2) ^ ((3 : ℝ) / 2)) * eCurveTurnOn f r a b := by
  let S := {t ∈ Set.Ioo a b | DifferentiableAt ℝ r t ∧ DifferentiableAt ℝ (f ∘ r) t}
  let T_vec : ℝ → WithLp 2 (E × ℝ) := fun t ↦
    ‖deriv (graphLift f r) t‖⁻¹ • deriv (graphLift f r) t
  let C_L : ℝ := (1 + (L : ℝ) ^ 2) ^ ((3 : ℝ) / 2)
  have hCL_nonneg : 0 ≤ C_L := by positivity
  have hpoint : ∀ t₁ ∈ S, ∀ t₂ ∈ S,
      edist (deriv (f ∘ r) t₂) (deriv (f ∘ r) t₁) ≤
        ENNReal.ofReal C_L * edist (T_vec t₂) (T_vec t₁) := by
    intro t₁ ht₁ t₂ ht₂
    have hv₁ : ‖deriv r t₁‖ = 1 := hr_unit t₁ ht₁.1 ht₁.2.1
    have hv₂ : ‖deriv r t₂‖ = 1 := hr_unit t₂ ht₂.1 ht₂.2.1
    have hs₁ : |deriv (f ∘ r) t₁| ≤ L :=
      abs_deriv_comp_le_of_lipschitzOnWith ht₁.1 hrD hf ht₁.2.2 hv₁
    have hs₂ : |deriv (f ∘ r) t₂| ≤ L :=
      abs_deriv_comp_le_of_lipschitzOnWith ht₂.1 hrD hf ht₂.2.2 hv₂
    have hT₁ : T_vec t₁ = WithLp.toLp 2
        ((Real.sqrt (1 + (deriv (f ∘ r) t₁) ^ 2))⁻¹ • deriv r t₁,
         (Real.sqrt (1 + (deriv (f ∘ r) t₁) ^ 2))⁻¹ * deriv (f ∘ r) t₁) := by
      dsimp [T_vec]
      rw [norm_deriv_graphLift_eq_sqrt ht₁.2.2 hv₁, deriv_graphLift ht₁.2.1 ht₁.2.2]
      rfl
    have hT₂ : T_vec t₂ = WithLp.toLp 2
        ((Real.sqrt (1 + (deriv (f ∘ r) t₂) ^ 2))⁻¹ • deriv r t₂,
         (Real.sqrt (1 + (deriv (f ∘ r) t₂) ^ 2))⁻¹ * deriv (f ∘ r) t₂) := by
      dsimp [T_vec]
      rw [norm_deriv_graphLift_eq_sqrt ht₂.2.2 hv₂, deriv_graphLift ht₂.2.1 ht₂.2.2]
      rfl
    have hreal := abs_sub_le_rpow_three_halves_mul_norm_sub L.coe_nonneg hs₁ hs₂
      (deriv r t₁) (deriv r t₂)
    dsimp only at hreal
    rw [← hT₁, ← hT₂] at hreal
    rw [edist_dist, Real.dist_eq, edist_dist, dist_eq_norm, ← ENNReal.ofReal_mul hCL_nonneg]
    exact ENNReal.ofReal_le_ofReal hreal
  rw [eCurveTurnOn_def]
  refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ ↦ ?_
  calc ∑ i ∈ Finset.range n, edist (deriv (f ∘ r) (u (i + 1))) (deriv (f ∘ r) (u i))
      ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal C_L * edist (T_vec (u (i + 1))) (T_vec (u i)) :=
        Finset.sum_le_sum fun i _ ↦ hpoint (u i) (hu_mem i) (u (i + 1)) (hu_mem (i + 1))
    _ = ENNReal.ofReal C_L * ∑ i ∈ Finset.range n, edist (T_vec (u (i + 1))) (T_vec (u i)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ENNReal.ofReal C_L *
          eVariationOn (fun t ↦ ‖deriv (graphLift f r) t‖⁻¹ • deriv (graphLift f r) t) S := by
        have hvar := eVariationOn.sum_le
          (f := fun t ↦ ‖deriv (graphLift f r) t‖⁻¹ • deriv (graphLift f r) t)
          (n := n) hu_mono hu_mem
        gcongr

private lemma eVariationOn_deriv_comp_Ico_le_of_ac
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Set E} {f : E → ℝ} {r : ℝ → E} {L : ℝ≥0} {a b c d : ℝ}
    (hcd : c ≤ d) (hsub : Set.Icc c d ⊆ Set.Ioo a b)
    (hrD : Set.MapsTo r (Set.Ioo a b) D) (hf : LipschitzOnWith L f D)
    (hr_ac : AbsolutelyContinuousOnInterval r c d)
    (hr_unit : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ r t → ‖deriv r t‖ = 1) :
    eVariationOn (deriv (f ∘ r)) {t ∈ Set.Ico c d | DifferentiableAt ℝ (f ∘ r) t} ≤
      ENNReal.ofReal ((1 + (L : ℝ) ^ 2) ^ ((3 : ℝ) / 2)) * eCurveTurnOn f r a b := by
  let C_L : ℝ := (1 + (L : ℝ) ^ 2) ^ ((3 : ℝ) / 2)
  have hCL_pos : 0 < C_L := by positivity
  by_cases htop : eCurveTurnOn f r a b = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hCL_pos).ne']
    exact le_top
  let S₂ := {t ∈ Set.Ioo a b | DifferentiableAt ℝ r t ∧ DifferentiableAt ℝ (f ∘ r) t}
  have hvar_S₂ : eVariationOn (deriv (f ∘ r)) S₂ ≤ ENNReal.ofReal C_L * eCurveTurnOn f r a b :=
    eVariationOn_deriv_comp_joint_le_eCurveTurnOn hrD hf hr_unit
  have hbv_S₂ : BoundedVariationOn (deriv (f ∘ r)) S₂ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop) hvar_S₂
  have hfr_ac : AbsolutelyContinuousOnInterval (f ∘ r) c d :=
    hf.comp_absolutelyContinuousOnInterval
      (fun t ht ↦ hrD (hsub ((Set.uIcc_of_le hcd).symm ▸ ht))) hr_ac
  have hae_S₂ : ∀ᵐ t ∂volume, t ∈ Set.Icc c d → t ∈ S₂ := by
    filter_upwards [hr_ac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc,
      hfr_ac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t htr htfr htIcc
    have htu : t ∈ Set.uIcc c d := (Set.uIcc_of_le hcd).symm ▸ htIcc
    exact ⟨hsub htIcc, htr htu, htfr htu⟩
  have htend_right : ∀ t₀ ∈ Set.Ico c d, DifferentiableAt ℝ (f ∘ r) t₀ →
      Tendsto (deriv (f ∘ r)) (𝓝[S₂ ∩ Set.Ioi t₀] t₀) (𝓝 (deriv (f ∘ r) t₀)) := by
    intro t₀ ht₀ hdt₀
    obtain ⟨l, hl⟩ := hbv_S₂.exists_tendsto_right t₀
    suffices heq : deriv (f ∘ r) t₀ = l by rwa [heq]
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hl ε hε
    let δ : ℝ := min δ₁ (d - t₀)
    have hδ : 0 < δ := lt_min hδ₁ (sub_pos.mpr ht₀.2)
    have hslope_bound : ∀ h ∈ Set.Ioo 0 δ,
        |h⁻¹ * ((f ∘ r) (t₀ + h) - (f ∘ r) t₀) - l| ≤ ε := by
      intro h hh
      have hsub_h : Set.uIcc t₀ (t₀ + h) ⊆ Set.uIcc c d := by
        rw [Set.uIcc_of_le (by linarith [hh.1]), Set.uIcc_of_le hcd]
        exact fun t ht ↦
          ⟨ht₀.1.trans ht.1, ht.2.trans (by linarith [hh.2, min_le_right δ₁ (d - t₀)])⟩
      have hfr_h : AbsolutelyContinuousOnInterval (f ∘ r) t₀ (t₀ + h) := hfr_ac.mono hsub_h
      have hftc : ∫ t in t₀..(t₀ + h), deriv (f ∘ r) t = (f ∘ r) (t₀ + h) - (f ∘ r) t₀ :=
        hfr_h.integral_deriv_eq_sub
      have hint_sub : ∫ t in t₀..(t₀ + h), (deriv (f ∘ r) t - l) =
          ((f ∘ r) (t₀ + h) - (f ∘ r) t₀) - h * l := by
        rw [intervalIntegral.integral_sub hfr_h.intervalIntegrable_deriv intervalIntegrable_const,
          hftc, intervalIntegral.integral_const]
        ring
      have hae_integrand :
          ∀ᵐ t ∂volume, t ∈ Set.uIoc t₀ (t₀ + h) → ‖deriv (f ∘ r) t - l‖ ≤ ε := by
        filter_upwards [hae_S₂] with t ht htIoc
        rw [Set.uIoc_of_le (by linarith [hh.1])] at htIoc
        have htIcc : t ∈ Set.Icc c d :=
          ⟨ht₀.1.trans htIoc.1.le, htIoc.2.trans (by linarith [hh.2, min_le_right δ₁ (d - t₀)])⟩
        have ht_mem : t ∈ S₂ ∩ Set.Ioi t₀ := ⟨ht htIcc, htIoc.1⟩
        have ht_dist : dist t t₀ < δ₁ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htIoc.1)]
          linarith [htIoc.2, hh.2, min_le_left δ₁ (d - t₀)]
        exact (Real.dist_eq _ _ ▸ hball₁ ht_mem ht_dist).le
      have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const_ae hae_integrand
      have habs_h : |t₀ + h - t₀| = h := by
        rw [add_sub_cancel_left]
        exact abs_of_pos hh.1
      rw [hint_sub, Real.norm_eq_abs, habs_h] at hnorm_le
      have heq_mul : |h⁻¹ * ((f ∘ r) (t₀ + h) - (f ∘ r) t₀) - l| =
          h⁻¹ * |((f ∘ r) (t₀ + h) - (f ∘ r) t₀) - h * l| := by
        have h1 : ((f ∘ r) (t₀ + h) - (f ∘ r) t₀) - h * l =
            h * (h⁻¹ * ((f ∘ r) (t₀ + h) - (f ∘ r) t₀) - l) := by
          rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hh.1.ne', one_mul]
        rw [h1, abs_mul, abs_of_pos hh.1, ← mul_assoc, inv_mul_cancel₀ hh.1.ne', one_mul]
      rw [heq_mul]
      have hnn : (0 : ℝ) ≤ h⁻¹ := inv_nonneg.mpr hh.1.le
      calc h⁻¹ * |((f ∘ r) (t₀ + h) - (f ∘ r) t₀) - h * l|
          ≤ h⁻¹ * (ε * h) := mul_le_mul_of_nonneg_left hnorm_le hnn
        _ = ε := by field_simp [hh.1.ne']
    have htend_slope : Tendsto (fun h : ℝ ↦ h⁻¹ * ((f ∘ r) (t₀ + h) - (f ∘ r) t₀))
        (𝓝[>] 0) (𝓝 (deriv (f ∘ r) t₀)) := by
      simpa [smul_eq_mul] using hdt₀.hasDerivAt.tendsto_slope_zero_right
    have hev_slope : ∀ᶠ h : ℝ in 𝓝[>] 0, |h⁻¹ * ((f ∘ r) (t₀ + h) - (f ∘ r) t₀) - l| ≤ ε :=
      Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) hslope_bound
    have hlim : |deriv (f ∘ r) t₀ - l| ≤ ε :=
      le_of_tendsto (htend_slope.sub tendsto_const_nhds).abs hev_slope
    simpa [Real.dist_eq] using hlim
  have hexists_near : ∀ t₀ ∈ Set.Ico c d, ∀ η > 0, t₀ + η ≤ d →
      ∃ τ ∈ S₂, t₀ < τ ∧ τ ≤ t₀ + η := by
    intro t₀ ht₀ η hη hle_d
    by_contra hnone
    push Not at hnone
    have hsub_null : Set.Ioc t₀ (t₀ + η) ⊆ {t | ¬ (t ∈ Set.Icc c d → t ∈ S₂)} := by
      intro t ht hmem
      have hlt : t₀ + η < t :=
        hnone t (hmem ⟨ht₀.1.trans ht.1.le, ht.2.trans hle_d⟩) ht.1
      exact lt_irrefl _ (ht.2.trans_lt hlt)
    have hvol_zero : volume (Set.Ioc t₀ (t₀ + η)) = 0 :=
      measure_mono_null hsub_null (ae_iff.mp hae_S₂)
    rw [Real.volume_Ioc, add_sub_cancel_left, ENNReal.ofReal_eq_zero] at hvol_zero
    linarith
  let V₂ : ℝ := (eVariationOn (deriv (f ∘ r)) S₂).toReal
  have hV₂_eq : ENNReal.ofReal V₂ = eVariationOn (deriv (f ∘ r)) S₂ :=
    ENNReal.ofReal_toReal hbv_S₂
  rw [eVariationOn.eVariationOn_eq_strictMonoOn]
  refine iSup_le fun ⟨n, t, ht_strict, ht_mem⟩ ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hn_mem : n ∈ Set.Iic n := Set.mem_Iic.mpr le_rfl
  have hsum_real : ∑ j ∈ Finset.range n,
      ‖deriv (f ∘ r) (t (j + 1)) - deriv (f ∘ r) (t j)‖ ≤ V₂ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let ε' : ℝ := ε / (2 * n)
    have hε' : 0 < ε' := by positivity
    have hδ_each : ∀ j : Fin (n + 1), ∃ δj > 0,
        ∀ τ ∈ S₂ ∩ Set.Ioi (t j), dist τ (t j) < δj →
          |deriv (f ∘ r) τ - deriv (f ∘ r) (t j)| ≤ ε' := by
      intro j
      have hj_mem : (j : ℕ) ∈ Set.Iic n := Nat.le_of_lt_succ j.2
      have htend := htend_right (t j) (ht_mem j hj_mem).1 (ht_mem j hj_mem).2
      obtain ⟨δj, hδj, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend ε' hε'
      exact ⟨δj, hδj, fun τ hτ hdist ↦ (Real.dist_eq _ _ ▸ hball hτ hdist).le⟩
    choose δj hδj_pos hδj_bound using hδ_each
    let δ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty δj
    have hδ_min : 0 < δ_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hδj_pos j
    let gap : ℝ := (Finset.range n).inf' ⟨0, Finset.mem_range.mpr hn_pos⟩
      fun j ↦ t (j + 1) - t j
    have hgap : 0 < gap := (Finset.lt_inf'_iff ⟨0, Finset.mem_range.mpr hn_pos⟩).mpr fun j hj ↦ by
      have hj_lt : j < n := Finset.mem_range.mp hj
      exact sub_pos.mpr (ht_strict hj_lt.le (Nat.succ_le_of_lt hj_lt) (Nat.lt_succ_self j))
    have hdn : 0 < d - t n := sub_pos.mpr (ht_mem n hn_mem).1.2
    let η : ℝ := min (δ_min / 2) (min (d - t n) (gap / 2))
    have hη : 0 < η := by dsimp [η]; positivity
    have hτ_each : ∀ j : Fin (n + 1), ∃ τj ∈ S₂,
        t j < τj ∧ τj ≤ t j + η ∧ |deriv (f ∘ r) τj - deriv (f ∘ r) (t j)| ≤ ε' := by
      intro j
      have hj_mem : (j : ℕ) ∈ Set.Iic n := Nat.le_of_lt_succ j.2
      have hle_d : t j + η ≤ d := by
        have h1 : t j ≤ t n := ht_strict.monotoneOn hj_mem hn_mem hj_mem
        have h2 : η ≤ d - t n := (min_le_right _ _).trans (min_le_left _ _)
        linarith
      obtain ⟨τj, hτj_S₂, hτj_gt, hτj_le⟩ := hexists_near (t j) (ht_mem j hj_mem).1 η hη hle_d
      have hdist : dist τj (t j) < δj j := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hτj_gt)]
        have h1 : η ≤ δ_min / 2 := min_le_left _ _
        have h2 : δ_min ≤ δj j := Finset.inf'_le δj (Finset.mem_univ j)
        linarith
      exact ⟨τj, hτj_S₂, hτj_gt, hτj_le, hδj_bound j τj ⟨hτj_S₂, hτj_gt⟩ hdist⟩
    choose τ hτ_S₂ hτ_gt hτ_le hτ_diff using hτ_each
    let τ_fun : ℕ → ℝ := fun j ↦
      if h : j ≤ n then τ ⟨j, Nat.lt_succ_of_le h⟩ else τ ⟨n, Nat.lt_succ_self n⟩
    have hτ_mono : MonotoneOn τ_fun (Set.Iic n) := by
      intro i hi j hj hij
      rcases eq_or_lt_of_le hij with rfl | hij_lt
      · exact le_rfl
      · have hi_le : i ≤ n := hi
        have hj_le : j ≤ n := hj
        have hi_lt : i < n := hij_lt.trans_le hj_le
        simp only [τ_fun, hi_le, hj_le, ↓reduceDIte]
        have h1 := hτ_le ⟨i, Nat.lt_succ_of_le hi_le⟩
        have h2 := hτ_gt ⟨j, Nat.lt_succ_of_le hj_le⟩
        have h3 : η ≤ gap / 2 := (min_le_right _ _).trans (min_le_right _ _)
        have h4 : gap ≤ t (i + 1) - t i :=
          Finset.inf'_le (fun k ↦ t (k + 1) - t k) (Finset.mem_range.mpr hi_lt)
        have h5 : t (i + 1) ≤ t j := ht_strict.monotoneOn (Nat.succ_le_of_lt hi_lt) hj_le
          (Nat.succ_le_of_lt hij_lt)
        linarith
    have hτ_mem : ∀ j ≤ n, τ_fun j ∈ S₂ := fun j hj ↦ by
      simp only [τ_fun, hj, ↓reduceDIte]
      exact hτ_S₂ ⟨j, Nat.lt_succ_of_le hj⟩
    have hsum_τ_enn := eVariationOn.sum_le_of_monotoneOn_Iic (f := deriv (f ∘ r)) hτ_mono hτ_mem
    have hsum_τ_real : ∑ j ∈ Finset.range n,
        |deriv (f ∘ r) (τ_fun (j + 1)) - deriv (f ∘ r) (τ_fun j)| ≤ V₂ := by
      have heq : ENNReal.ofReal (∑ j ∈ Finset.range n,
          |deriv (f ∘ r) (τ_fun (j + 1)) - deriv (f ∘ r) (τ_fun j)|) =
          ∑ j ∈ Finset.range n,
            edist (deriv (f ∘ r) (τ_fun (j + 1))) (deriv (f ∘ r) (τ_fun j)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [edist_dist, Real.dist_eq]
      rw [← hV₂_eq, ← heq] at hsum_τ_enn
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hsum_τ_enn
    have hε_eq : ∑ _j ∈ Finset.range n, (2 * ε') = ε := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ε']
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      field_simp [hn_ne]
    calc ∑ j ∈ Finset.range n, ‖deriv (f ∘ r) (t (j + 1)) - deriv (f ∘ r) (t j)‖
        ≤ ∑ j ∈ Finset.range n,
            (|deriv (f ∘ r) (τ_fun (j + 1)) - deriv (f ∘ r) (τ_fun j)| + 2 * ε') := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_lt : j < n := Finset.mem_range.mp hj
          have hj1 : j + 1 ≤ n := Nat.succ_le_of_lt hj_lt
          have hd1 : |deriv (f ∘ r) (τ_fun (j + 1)) - deriv (f ∘ r) (t (j + 1))| ≤ ε' := by
            simp only [τ_fun, hj1, ↓reduceDIte]
            exact hτ_diff ⟨j + 1, Nat.lt_succ_of_le hj1⟩
          have hd0 : |deriv (f ∘ r) (τ_fun j) - deriv (f ∘ r) (t j)| ≤ ε' := by
            simp only [τ_fun, hj_lt.le, ↓reduceDIte]
            exact hτ_diff ⟨j, Nat.lt_succ_of_le hj_lt.le⟩
          rw [Real.norm_eq_abs]
          have h1 : |deriv (f ∘ r) (t (j + 1)) - deriv (f ∘ r) (t j)| ≤
              |(deriv (f ∘ r) (τ_fun (j + 1)) - deriv (f ∘ r) (τ_fun j)) -
                (deriv (f ∘ r) (τ_fun (j + 1)) - deriv (f ∘ r) (t (j + 1)))| +
              |deriv (f ∘ r) (τ_fun j) - deriv (f ∘ r) (t j)| := by
            have hid : deriv (f ∘ r) (t (j + 1)) - deriv (f ∘ r) (t j) =
                ((deriv (f ∘ r) (τ_fun (j + 1)) - deriv (f ∘ r) (τ_fun j)) -
                (deriv (f ∘ r) (τ_fun (j + 1)) - deriv (f ∘ r) (t (j + 1)))) +
                (deriv (f ∘ r) (τ_fun j) - deriv (f ∘ r) (t j)) := by ring
            rw [hid]
            exact abs_add_le _ _
          have h2 : |(deriv (f ∘ r) (τ_fun (j + 1)) - deriv (f ∘ r) (τ_fun j)) -
                (deriv (f ∘ r) (τ_fun (j + 1)) - deriv (f ∘ r) (t (j + 1)))| ≤
              |deriv (f ∘ r) (τ_fun (j + 1)) - deriv (f ∘ r) (τ_fun j)| +
              |deriv (f ∘ r) (τ_fun (j + 1)) - deriv (f ∘ r) (t (j + 1))| :=
            abs_sub _ _
          linarith
      _ = (∑ j ∈ Finset.range n, |deriv (f ∘ r) (τ_fun (j + 1)) - deriv (f ∘ r) (τ_fun j)|) +
            ∑ _j ∈ Finset.range n, (2 * ε') := Finset.sum_add_distrib
      _ ≤ V₂ + ε := add_le_add hsum_τ_real hε_eq.le
  calc ∑ j ∈ Finset.range n, edist (deriv (f ∘ r) (t (j + 1))) (deriv (f ∘ r) (t j))
      = ENNReal.ofReal (∑ j ∈ Finset.range n,
          ‖deriv (f ∘ r) (t (j + 1)) - deriv (f ∘ r) (t j)‖) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [edist_dist, dist_eq_norm]
    _ ≤ ENNReal.ofReal V₂ := ENNReal.ofReal_le_ofReal hsum_real
    _ = eVariationOn (deriv (f ∘ r)) S₂ := hV₂_eq
    _ ≤ ENNReal.ofReal C_L * eCurveTurnOn f r a b := hvar_S₂

/-- **Lower bound on curve turn by derivative variation** for curves that are absolutely continuous
on every compact subinterval `[c, d] ⊆ (a, b)`: if
`∀ c d, a < c → c ≤ d → d < b → AbsolutelyContinuousOnInterval r c d`,
`Set.MapsTo r (Set.Ioo a b) D`, `LipschitzOnWith L f D`, and `‖deriv r t‖ = 1` wherever `r` is
differentiable on `(a, b)`, then
`eDerivVariationOn (f ∘ r) a b ≤ ENNReal.ofReal ((1 + (L : ℝ) ^ 2) ^ ((3 : ℝ) / 2)) *
eCurveTurnOn f r a b`. -/
theorem eDerivVariationOn_le_eCurveTurnOn_of_compact_ac
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Set E} {f : E → ℝ} {r : ℝ → E} {L : ℝ≥0} {a b : ℝ}
    (hr_ac : ∀ c d, a < c → c ≤ d → d < b → AbsolutelyContinuousOnInterval r c d)
    (hrD : Set.MapsTo r (Set.Ioo a b) D) (hf : LipschitzOnWith L f D)
    (hr_unit : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ r t → ‖deriv r t‖ = 1) :
    eDerivVariationOn (f ∘ r) a b ≤
      ENNReal.ofReal ((1 + (L : ℝ) ^ 2) ^ ((3 : ℝ) / 2)) * eCurveTurnOn f r a b := by
  rw [eDerivVariationOn_def, eVariationOn.eVariationOn_eq_strictMonoOn]
  refine iSup_le fun ⟨n, t, ht_strict, ht_mem⟩ ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hn_mem : n ∈ Set.Iic n := Set.mem_Iic.mpr le_rfl
  have htn_lt : t n < b := (ht_mem n hn_mem).1.2
  let c : ℝ := t 0
  let d : ℝ := (t n + b) / 2
  have hcd : c ≤ d := by
    have h0n : t 0 ≤ t n := ht_strict.monotoneOn (Nat.zero_le n) hn_mem (Nat.zero_le n)
    dsimp [c, d]; linarith
  have hc_gt : a < c := (ht_mem 0 (Nat.zero_le n)).1.1
  have hd_lt : d < b := by dsimp [d]; linarith
  have hsub_oo : Set.Icc c d ⊆ Set.Ioo a b := fun x hx ↦
    ⟨hc_gt.trans_le hx.1, hx.2.trans_lt hd_lt⟩
  have ht_Ico : ∀ j ≤ n, t j ∈ {τ ∈ Set.Ico c d | DifferentiableAt ℝ (f ∘ r) τ} := fun j hj ↦
    ⟨⟨ht_strict.monotoneOn (Nat.zero_le n) hj (Nat.zero_le j),
      (ht_strict.monotoneOn hj hn_mem hj).trans_lt (by dsimp [d]; linarith)⟩,
      (ht_mem j hj).2⟩
  have h1 := eVariationOn.sum_le_of_monotoneOn_Iic (f := deriv (f ∘ r))
    ht_strict.monotoneOn ht_Ico
  exact h1.trans (eVariationOn_deriv_comp_Ico_le_of_ac hcd hsub_oo hrD hf
    (hr_ac c d hc_gt hcd hd_lt) hr_unit)

/-- **Lower bound on curve turn by derivative variation** for absolutely continuous unit-speed
curves: if `a ≤ b`, `r` is `AbsolutelyContinuousOnInterval r a b`, `Set.MapsTo r (Set.Ioo a b) D`,
`LipschitzOnWith L f D`, and `‖deriv r t‖ = 1` wherever `r` is differentiable on `(a, b)`, then
`eDerivVariationOn (f ∘ r) a b ≤ ENNReal.ofReal ((1 + (L : ℝ) ^ 2) ^ ((3 : ℝ) / 2)) *
eCurveTurnOn f r a b`. -/
theorem eDerivVariationOn_le_eCurveTurnOn_of_absolutelyContinuousOnInterval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Set E} {f : E → ℝ} {r : ℝ → E} {L : ℝ≥0} {a b : ℝ}
    (hab : a ≤ b) (hr_ac : AbsolutelyContinuousOnInterval r a b)
    (hrD : Set.MapsTo r (Set.Ioo a b) D) (hf : LipschitzOnWith L f D)
    (hr_unit : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ r t → ‖deriv r t‖ = 1) :
    eDerivVariationOn (f ∘ r) a b ≤
      ENNReal.ofReal ((1 + (L : ℝ) ^ 2) ^ ((3 : ℝ) / 2)) * eCurveTurnOn f r a b := by
  refine eDerivVariationOn_le_eCurveTurnOn_of_compact_ac (fun c d hc hcd hd ↦ ?_) hrD hf hr_unit
  have hsub_cc : Set.uIcc c d ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le hcd, Set.uIcc_of_le hab]
    exact fun x hx ↦ ⟨(hc.trans_le hx.1).le, (hx.2.trans_lt hd).le⟩
  exact hr_ac.mono hsub_cc

/-- **Lower bound on curve turn by derivative variation** for Lipschitz unit-speed curves on
`(a, b)`: if `Set.MapsTo r (Set.Ioo a b) D`, `LipschitzOnWith L f D`, `LipschitzOnWith K r
(Set.Ioo a b)`, and `‖deriv r t‖ = 1` wherever `r` is differentiable on `(a, b)`, then
`eDerivVariationOn (f ∘ r) a b ≤ ENNReal.ofReal ((1 + (L : ℝ) ^ 2) ^ ((3 : ℝ) / 2)) *
eCurveTurnOn f r a b`. -/
theorem eDerivVariationOn_le_eCurveTurnOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Set E} {f : E → ℝ} {r : ℝ → E} {L K : ℝ≥0} {a b : ℝ}
    (hrD : Set.MapsTo r (Set.Ioo a b) D) (hf : LipschitzOnWith L f D)
    (hr_lip : LipschitzOnWith K r (Set.Ioo a b))
    (hr_unit : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ r t → ‖deriv r t‖ = 1) :
    eDerivVariationOn (f ∘ r) a b ≤
      ENNReal.ofReal ((1 + (L : ℝ) ^ 2) ^ ((3 : ℝ) / 2)) * eCurveTurnOn f r a b := by
  refine eDerivVariationOn_le_eCurveTurnOn_of_compact_ac (fun c d hc hcd hd ↦ ?_) hrD hf hr_unit
  have hsub_uIcc : Set.uIcc c d ⊆ Set.Ioo a b := by
    rw [Set.uIcc_of_le hcd]
    exact fun x hx ↦ ⟨hc.trans_le hx.1, hx.2.trans_lt hd⟩
  exact (hr_lip.mono hsub_uIcc).absolutelyContinuousOnInterval

/-- Closed-interval Lipschitz variant of `Analysis.eDerivVariationOn_le_eCurveTurnOn`. -/
theorem eDerivVariationOn_le_eCurveTurnOn_of_Icc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Set E} {f : E → ℝ} {r : ℝ → E} {L K : ℝ≥0} {a b : ℝ}
    (hrD : Set.MapsTo r (Set.Ioo a b) D) (hf : LipschitzOnWith L f D)
    (hr_lip : LipschitzOnWith K r (Set.Icc a b))
    (hr_unit : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ r t → ‖deriv r t‖ = 1) :
    eDerivVariationOn (f ∘ r) a b ≤
      ENNReal.ofReal ((1 + (L : ℝ) ^ 2) ^ ((3 : ℝ) / 2)) * eCurveTurnOn f r a b :=
  eDerivVariationOn_le_eCurveTurnOn hrD hf (hr_lip.mono Set.Ioo_subset_Icc_self) hr_unit

/-- **Equivalence between uniform derivative-variation bounds and uniform curve-turn bounds**
(non-strict `ENNReal` formulation) for families of Lipschitz unit-speed curves. -/
theorem exists_eCurveTurnOn_bound_iff_exists_eDerivVariationOn_bound
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Set E} {f : E → ℝ} {L : ℝ≥0} (hf : LipschitzOnWith L f D)
    (r : ι → ℝ → E) (T : ι → ℝ)
    (hrD : ∀ i, Set.MapsTo (r i) (Set.Ioo 0 (T i)) D)
    (hr_lip : ∀ i, ∃ K : ℝ≥0, LipschitzOnWith K (r i) (Set.Ioo 0 (T i)))
    (hr_unit : ∀ i, ∀ t ∈ Set.Ioo 0 (T i), DifferentiableAt ℝ (r i) t → ‖deriv (r i) t‖ = 1) :
    (∃ c : ℝ, 0 < c ∧ ∀ i,
      eDerivVariationOn (f ∘ r i) 0 (T i) ≤
        ENNReal.ofReal c * (1 + eDerivVariationOn (r i) 0 (T i))) ↔
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ i,
      eCurveTurnOn f (r i) 0 (T i) ≤
        ENNReal.ofReal c₁ + ENNReal.ofReal c₂ * eDerivVariationOn (r i) 0 (T i)) := by
  constructor
  · rintro ⟨c, hc, hbound⟩
    refine ⟨2 * c, 1 + 2 * c, by linarith, by linarith, fun i ↦ ?_⟩
    have hturn := eCurveTurnOn_le_eDerivVariationOn f (hr_unit i)
    have hfr := hbound i
    have h2c : ENNReal.ofReal (2 * c) = 2 * ENNReal.ofReal c := by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    have h12c : ENNReal.ofReal (1 + 2 * c) = 1 + 2 * ENNReal.ofReal c := by
      rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, h2c]
    calc eCurveTurnOn f (r i) 0 (T i)
        ≤ eDerivVariationOn (r i) 0 (T i) + 2 * eDerivVariationOn (f ∘ r i) 0 (T i) := hturn
      _ ≤ eDerivVariationOn (r i) 0 (T i) +
            2 * (ENNReal.ofReal c * (1 + eDerivVariationOn (r i) 0 (T i))) := by gcongr
      _ = ENNReal.ofReal (2 * c) +
            ENNReal.ofReal (1 + 2 * c) * eDerivVariationOn (r i) 0 (T i) := by
          rw [h2c, h12c]
          ring
  · rintro ⟨c₁, c₂, hc₁, hc₂, hbound⟩
    let M_L : ℝ := (1 + (L : ℝ) ^ 2) ^ ((3 : ℝ) / 2)
    have hML : 0 < M_L := by positivity
    let c : ℝ := M_L * max c₁ c₂
    have hc : 0 < c := mul_pos hML (lt_max_of_lt_left hc₁)
    refine ⟨c, hc, fun i ↦ ?_⟩
    obtain ⟨K, hK⟩ := hr_lip i
    have hfr := eDerivVariationOn_le_eCurveTurnOn (hrD i) hf hK (hr_unit i)
    have hturn := hbound i
    have hc1_le : ENNReal.ofReal (M_L * c₁) ≤ ENNReal.ofReal c :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_max_left c₁ c₂) hML.le)
    have hc2_le : ENNReal.ofReal (M_L * c₂) ≤ ENNReal.ofReal c :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_max_right c₁ c₂) hML.le)
    calc eDerivVariationOn (f ∘ r i) 0 (T i)
        ≤ ENNReal.ofReal M_L * eCurveTurnOn f (r i) 0 (T i) := hfr
      _ ≤ ENNReal.ofReal M_L *
            (ENNReal.ofReal c₁ + ENNReal.ofReal c₂ * eDerivVariationOn (r i) 0 (T i)) := by gcongr
      _ = ENNReal.ofReal (M_L * c₁) +
            ENNReal.ofReal (M_L * c₂) * eDerivVariationOn (r i) 0 (T i) := by
          rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hML.le, ← ENNReal.ofReal_mul hML.le]
      _ ≤ ENNReal.ofReal c + ENNReal.ofReal c * eDerivVariationOn (r i) 0 (T i) := by gcongr
      _ = ENNReal.ofReal c * (1 + eDerivVariationOn (r i) 0 (T i)) := by
          rw [mul_add, mul_one]

/-- **Strict equivalence between derivative-variation bounds and curve-turn bounds** when
every curve in the family has finite derivative variation `eDerivVariationOn (r i) 0 (T i) < ⊤`. -/
theorem exists_eCurveTurnOn_strict_bound_iff_exists_eDerivVariationOn_strict_bound
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Set E} {f : E → ℝ} {L : ℝ≥0} (hf : LipschitzOnWith L f D)
    (r : ι → ℝ → E) (T : ι → ℝ)
    (hrD : ∀ i, Set.MapsTo (r i) (Set.Ioo 0 (T i)) D)
    (hr_lip : ∀ i, ∃ K : ℝ≥0, LipschitzOnWith K (r i) (Set.Ioo 0 (T i)))
    (hr_unit : ∀ i, ∀ t ∈ Set.Ioo 0 (T i), DifferentiableAt ℝ (r i) t → ‖deriv (r i) t‖ = 1)
    (hfin : ∀ i, eDerivVariationOn (r i) 0 (T i) < ⊤) :
    (∃ c : ℝ, 0 < c ∧ ∀ i,
      eDerivVariationOn (f ∘ r i) 0 (T i) <
        ENNReal.ofReal c * (1 + eDerivVariationOn (r i) 0 (T i))) ↔
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ i,
      eCurveTurnOn f (r i) 0 (T i) <
        ENNReal.ofReal c₁ + ENNReal.ofReal c₂ * eDerivVariationOn (r i) 0 (T i)) := by
  constructor
  · rintro ⟨c, hc, hbound⟩
    refine ⟨2 * c, 1 + 2 * c, by linarith, by linarith, fun i ↦ ?_⟩
    have hturn := eCurveTurnOn_le_eDerivVariationOn f (hr_unit i)
    have h2_lt : 2 * eDerivVariationOn (f ∘ r i) 0 (T i) <
        2 * (ENNReal.ofReal c * (1 + eDerivVariationOn (r i) 0 (T i))) :=
      ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) (hbound i)
    have hadd_lt := ENNReal.add_lt_add_left (hfin i).ne h2_lt
    have h2c : ENNReal.ofReal (2 * c) = 2 * ENNReal.ofReal c := by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    have h12c : ENNReal.ofReal (1 + 2 * c) = 1 + 2 * ENNReal.ofReal c := by
      rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, h2c]
    have hrhs : eDerivVariationOn (r i) 0 (T i) +
        2 * (ENNReal.ofReal c * (1 + eDerivVariationOn (r i) 0 (T i))) =
        ENNReal.ofReal (2 * c) +
          ENNReal.ofReal (1 + 2 * c) * eDerivVariationOn (r i) 0 (T i) := by
      rw [h2c, h12c]
      ring
    exact hturn.trans_lt (hrhs ▸ hadd_lt)
  · rintro ⟨c₁, c₂, hc₁, hc₂, hbound⟩
    let M_L : ℝ := (1 + (L : ℝ) ^ 2) ^ ((3 : ℝ) / 2)
    have hML : 0 < M_L := by positivity
    let c : ℝ := M_L * max c₁ c₂
    have hc : 0 < c := mul_pos hML (lt_max_of_lt_left hc₁)
    refine ⟨c, hc, fun i ↦ ?_⟩
    obtain ⟨K, hK⟩ := hr_lip i
    have hfr := eDerivVariationOn_le_eCurveTurnOn (hrD i) hf hK (hr_unit i)
    have hML_pos : (ENNReal.ofReal M_L) ≠ 0 := (ENNReal.ofReal_pos.mpr hML).ne'
    have hmul_lt := ENNReal.mul_lt_mul_right hML_pos ENNReal.ofReal_ne_top (hbound i)
    have hc1_le : ENNReal.ofReal (M_L * c₁) ≤ ENNReal.ofReal c :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_max_left c₁ c₂) hML.le)
    have hc2_le : ENNReal.ofReal (M_L * c₂) ≤ ENNReal.ofReal c :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_max_right c₁ c₂) hML.le)
    calc eDerivVariationOn (f ∘ r i) 0 (T i)
        ≤ ENNReal.ofReal M_L * eCurveTurnOn f (r i) 0 (T i) := hfr
      _ < ENNReal.ofReal M_L *
            (ENNReal.ofReal c₁ + ENNReal.ofReal c₂ * eDerivVariationOn (r i) 0 (T i)) := hmul_lt
      _ = ENNReal.ofReal (M_L * c₁) +
            ENNReal.ofReal (M_L * c₂) * eDerivVariationOn (r i) 0 (T i) := by
          rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hML.le, ← ENNReal.ofReal_mul hML.le]
      _ ≤ ENNReal.ofReal c + ENNReal.ofReal c * eDerivVariationOn (r i) 0 (T i) := by gcongr
      _ = ENNReal.ofReal c * (1 + eDerivVariationOn (r i) 0 (T i)) := by
          rw [mul_add, mul_one]

/-- Real-valued upper bound on `Analysis.curveTurnOn` by `Analysis.derivVariationOn` when both
derivative variations are finite. -/
theorem curveTurnOn_le_derivVariationOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) {r : ℝ → E} {a b : ℝ}
    (hr_unit : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ r t → ‖deriv r t‖ = 1)
    (hr_fin : eDerivVariationOn r a b < ⊤)
    (hfr_fin : eDerivVariationOn (f ∘ r) a b < ⊤) :
    curveTurnOn f r a b ≤ derivVariationOn r a b + 2 * derivVariationOn (f ∘ r) a b := by
  have hle := eCurveTurnOn_le_eDerivVariationOn f hr_unit
  rw [curveTurnOn_def, derivVariationOn_def, derivVariationOn_def]
  have hrhs_ne : eDerivVariationOn r a b + 2 * eDerivVariationOn (f ∘ r) a b ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hr_fin.ne, ENNReal.mul_ne_top (by norm_num) hfr_fin.ne⟩
  have htoReal := ENNReal.toReal_mono hrhs_ne hle
  rwa [ENNReal.toReal_add hr_fin.ne (ENNReal.mul_ne_top (by norm_num) hfr_fin.ne),
    ENNReal.toReal_mul, ENNReal.toReal_ofNat] at htoReal

/-- Real-valued lower bound on `Analysis.curveTurnOn` by `Analysis.derivVariationOn` when the
curve turn is finite. -/
theorem derivVariationOn_le_curveTurnOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Set E} {f : E → ℝ} {r : ℝ → E} {L K : ℝ≥0} {a b : ℝ}
    (hrD : Set.MapsTo r (Set.Ioo a b) D) (hf : LipschitzOnWith L f D)
    (hr_lip : LipschitzOnWith K r (Set.Ioo a b))
    (hr_unit : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ r t → ‖deriv r t‖ = 1)
    (hturn_fin : eCurveTurnOn f r a b < ⊤) :
    derivVariationOn (f ∘ r) a b ≤ (1 + (L : ℝ) ^ 2) ^ ((3 : ℝ) / 2) * curveTurnOn f r a b := by
  have hle := eDerivVariationOn_le_eCurveTurnOn hrD hf hr_lip hr_unit
  rw [derivVariationOn_def, curveTurnOn_def]
  have hrhs_ne : ENNReal.ofReal ((1 + (L : ℝ) ^ 2) ^ ((3 : ℝ) / 2)) * eCurveTurnOn f r a b ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hturn_fin.ne
  have htoReal := ENNReal.toReal_mono hrhs_ne hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htoReal

/-- Real-valued finite-variation equivalence between uniform derivative-variation bounds and
uniform curve-turn bounds for families of Lipschitz unit-speed curves. -/
theorem exists_curveTurnOn_bound_iff_exists_derivVariationOn_bound
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Set E} {f : E → ℝ} {L : ℝ≥0} (hf : LipschitzOnWith L f D)
    (r : ι → ℝ → E) (T : ι → ℝ)
    (hrD : ∀ i, Set.MapsTo (r i) (Set.Ioo 0 (T i)) D)
    (hr_lip : ∀ i, ∃ K : ℝ≥0, LipschitzOnWith K (r i) (Set.Ioo 0 (T i)))
    (hr_unit : ∀ i, ∀ t ∈ Set.Ioo 0 (T i), DifferentiableAt ℝ (r i) t → ‖deriv (r i) t‖ = 1)
    (hfin : ∀ i, eDerivVariationOn (r i) 0 (T i) < ⊤) :
    (∃ c : ℝ, 0 < c ∧ ∀ i,
      eDerivVariationOn (f ∘ r i) 0 (T i) < ⊤ ∧
      derivVariationOn (f ∘ r i) 0 (T i) ≤ c * (1 + derivVariationOn (r i) 0 (T i))) ↔
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ i,
      eCurveTurnOn f (r i) 0 (T i) < ⊤ ∧
      curveTurnOn f (r i) 0 (T i) ≤ c₁ + c₂ * derivVariationOn (r i) 0 (T i)) := by
  have h1 : (∃ c : ℝ, 0 < c ∧ ∀ i,
      eDerivVariationOn (f ∘ r i) 0 (T i) < ⊤ ∧
      derivVariationOn (f ∘ r i) 0 (T i) ≤ c * (1 + derivVariationOn (r i) 0 (T i))) ↔
      (∃ c : ℝ, 0 < c ∧ ∀ i,
        eDerivVariationOn (f ∘ r i) 0 (T i) ≤
          ENNReal.ofReal c * (1 + eDerivVariationOn (r i) 0 (T i))) := by
    refine exists_congr fun c ↦ and_congr_right fun hc ↦ forall_congr' fun i ↦ ?_
    have hrhs_fin : ENNReal.ofReal c * (1 + eDerivVariationOn (r i) 0 (T i)) < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hfin i⟩)
    have hrhs_eq : ENNReal.ofReal (c * (1 + derivVariationOn (r i) 0 (T i))) =
        ENNReal.ofReal c * (1 + eDerivVariationOn (r i) 0 (T i)) := by
      rw [derivVariationOn_def, ENNReal.ofReal_mul hc.le,
        ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg,
        ENNReal.ofReal_one, ENNReal.ofReal_toReal (hfin i).ne]
    constructor
    · rintro ⟨hfr_fin, hle⟩
      rw [← ENNReal.ofReal_toReal hfr_fin.ne, ← hrhs_eq]
      exact ENNReal.ofReal_le_ofReal hle
    · intro hle
      have hfr_fin : eDerivVariationOn (f ∘ r i) 0 (T i) < ⊤ := hle.trans_lt hrhs_fin
      refine ⟨hfr_fin, ?_⟩
      have hnonneg : 0 ≤ c * (1 + derivVariationOn (r i) 0 (T i)) :=
        mul_nonneg hc.le (add_nonneg zero_le_one ENNReal.toReal_nonneg)
      rw [derivVariationOn_def, ← ENNReal.ofReal_le_ofReal_iff hnonneg,
        ENNReal.ofReal_toReal hfr_fin.ne, hrhs_eq]
      exact hle
  have h2 : (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ i,
      eCurveTurnOn f (r i) 0 (T i) < ⊤ ∧
      curveTurnOn f (r i) 0 (T i) ≤ c₁ + c₂ * derivVariationOn (r i) 0 (T i)) ↔
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ i,
        eCurveTurnOn f (r i) 0 (T i) ≤
          ENNReal.ofReal c₁ + ENNReal.ofReal c₂ * eDerivVariationOn (r i) 0 (T i)) := by
    refine exists_congr fun c₁ ↦ exists_congr fun c₂ ↦
      and_congr_right fun hc₁ ↦ and_congr_right fun hc₂ ↦ forall_congr' fun i ↦ ?_
    have hrhs_fin : ENNReal.ofReal c₁ + ENNReal.ofReal c₂ * eDerivVariationOn (r i) 0 (T i) < ⊤ :=
      ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfin i)⟩
    have hrhs_eq : ENNReal.ofReal (c₁ + c₂ * derivVariationOn (r i) 0 (T i)) =
        ENNReal.ofReal c₁ + ENNReal.ofReal c₂ * eDerivVariationOn (r i) 0 (T i) := by
      rw [derivVariationOn_def,
        ENNReal.ofReal_add hc₁.le (mul_nonneg hc₂.le ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul hc₂.le, ENNReal.ofReal_toReal (hfin i).ne]
    constructor
    · rintro ⟨hturn_fin, hle⟩
      rw [← ENNReal.ofReal_toReal hturn_fin.ne, ← hrhs_eq]
      exact ENNReal.ofReal_le_ofReal hle
    · intro hle
      have hturn_fin : eCurveTurnOn f (r i) 0 (T i) < ⊤ := hle.trans_lt hrhs_fin
      refine ⟨hturn_fin, ?_⟩
      have hnonneg : 0 ≤ c₁ + c₂ * derivVariationOn (r i) 0 (T i) :=
        add_nonneg hc₁.le (mul_nonneg hc₂.le ENNReal.toReal_nonneg)
      rw [curveTurnOn_def, ← ENNReal.ofReal_le_ofReal_iff hnonneg,
        ENNReal.ofReal_toReal hturn_fin.ne, hrhs_eq]
      exact hle
  exact h1.trans ((exists_eCurveTurnOn_bound_iff_exists_eDerivVariationOn_bound
    hf r T hrD hr_lip hr_unit).trans h2.symm)

end CurveTurnBounds

end Analysis
