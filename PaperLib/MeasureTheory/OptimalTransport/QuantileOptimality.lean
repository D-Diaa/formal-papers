/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement

/-!
# Quantile Optimality and Uniqueness for Causal Reciprocal-Increment Costs

This module establishes continuity, optimality, strict uniqueness, and monotone transport-map
factorization on `ℝ` for the causal reciprocal-increment cost `c_w(x, y) = w / (y - x)` on
`{x < y}` (and `⊤` on `{y ≤ x}`) for `w > 0`, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) on top of `TauCeti.IsCoupling`,
`TauCeti.transportCost`, `TauCeti.IsOptimalCoupling`, `TauCeti.graphPlan`,
`MeasureTheory.Measure.quantile`, and `MeasureTheory.Measure.quantileCoupling`:

1. **Causal reciprocal-increment cost**: `MeasureTheory.causalInverseDiffCost`, its evaluation and
   finiteness characterizations, joint continuity on all of `ℝ × ℝ` into `ℝ≥0∞` (including across
   the diagonal `{x = y}` via `0⁻¹ = ⊤`), lower semicontinuity, Borel measurability, and strict
   Monge cross-difference inequality on `{x < x' < y < y'}`.
2. **Tonelli downward-hinge mixture & exact excess identity**: exact representation of
   `causalInverseDiffCost w z` as `∫⁻ r in Ioi 0, ofReal (2 * w / r ^ 3) * ofReal (max (r - (z.2 -
   z.1)) 0)`, together with an exact `ℝ≥0∞` cost decomposition over couplings of integrable real
   probability laws in terms of the Fréchet–Hoeffding quadrant excess
   `π (Iic a ×ˢ Ioi (a + r)) - μ.quantileCoupling ν (Iic a ×ˢ Ioi (a + r))`.
3. **Quantile optimality & strict uniqueness**: unconditional optimality of `μ.quantileCoupling ν`
   among couplings of integrable probability laws, and strict uniqueness
   `π = μ.quantileCoupling ν` whenever `π` has finite cost at most that of `μ.quantileCoupling ν`.
4. **Monotone transport-map factorization for atomless marginals**:
   `MeasureTheory.quantileTransportMap`, measurability, monotonicity under nonnegativity and upper
   support boundedness, and graph-plan representations
   `μ.quantileCoupling σ = σ.map (fun t ↦ (quantileTransportMap μ σ t, t))` and
   `σ.quantileCoupling ν = TauCeti.graphPlan (quantileTransportMap ν σ) σ` when
   `[NullSingletonClass σ]`.
5. **Non-vacuity and sharpness witnesses**: exact transport cost `1 / 2` and unique Monge
   graph-plan optimality between uniform laws on `(0, 1)` and `(2, 3)`, failure of graph-plan
   purity when `σ` is a Dirac mass coupled to a two-point law, and failure of uniqueness when the
   optimal cost is `⊤`.

## Main definitions

- `MeasureTheory.causalInverseDiffCost`: the causal reciprocal-increment cost on `ℝ × ℝ` at scale
  `w : ℝ`, taking `ENNReal.ofReal (w / (z.2 - z.1))` on `{z | z.1 < z.2}` and `⊤` on
  `{z | z.2 ≤ z.1}`.
- `MeasureTheory.quantileTransportMap`: the monotone quantile pushforward map
  `t ↦ μ.quantile (cdf σ t)` sending a real source law `σ` toward a target law `μ`.

## Main results

- `MeasureTheory.continuous_causalInverseDiffCost`,
  `MeasureTheory.lowerSemicontinuous_causalInverseDiffCost`,
  `MeasureTheory.measurable_causalInverseDiffCost`,
  `MeasureTheory.causalInverseDiffCost_cross_lt`: regularity and strict Monge submodularity of
  `causalInverseDiffCost`.
- `MeasureTheory.causalInverseDiffCost_eq_lintegral_Ioi`,
  `MeasureTheory.lintegral_causalInverseDiffCost_eq_add`: exact Tonelli downward-hinge
  representation and `ℝ≥0∞` Fréchet–Hoeffding excess-cost identity.
- `MeasureTheory.isOptimalCoupling_quantileCoupling_causalInverseDiffCost`,
  `MeasureTheory.transportCost_causalInverseDiffCost_eq_lintegral_quantileCoupling`: optimality
  of `μ.quantileCoupling ν` for integrable real probability laws.
- `MeasureTheory.eq_quantileCoupling_of_lintegral_causalInverseDiffCost_le`,
  `MeasureTheory.eq_quantileCoupling_of_isOptimalCoupling_causalInverseDiffCost`: strict
  uniqueness of the quantile coupling under finite optimal cost.
- `MeasureTheory.monotoneOn_Icc_quantile`, `MeasureTheory.monotone_quantileTransportMap`,
  `MeasureTheory.quantileCoupling_eq_graphPlan_quantileTransportMap`,
  `MeasureTheory.map_quantileTransportMap`,
  `MeasureTheory.isOptimalCoupling_graphPlan_causalInverseDiffCost`,
  `MeasureTheory.eq_graphPlan_of_isOptimalCoupling_causalInverseDiffCost`: monotonicity and
  Monge graph-plan optimality/uniqueness for atomless source marginals.
- `MeasureTheory.transportCost_causalInverseDiffCost_uniform_Ioo`,
  `MeasureTheory.not_exists_graphPlan_quantileCoupling_dirac_twoPoint`,
  `MeasureTheory.exists_ne_quantileCoupling_isOptimalCoupling_top`: non-vacuity and sharpness
  witnesses.

## References

* S. Cambanis, G. Simons, and W. Stout, *Inequalities for $\mathbb{E}k(X, Y)$ when the marginals
  are fixed*, Z. Wahrscheinlichkeitstheorie verw. Gebiete **36** (1976), 285–294,
  doi:10.1007/BF00532695.
* S. T. Rachev and L. Rüschendorf, *Mass Transportation Problems, Vol. I: Theory*, Probability and
  its Applications, Springer-Verlag, New York, 1998, doi:10.1007/b98893, ISBN 978-0-387-98350-9.
* C. Villani, *Topics in Optimal Transportation*, Graduate Studies in Mathematics **58**,
  American Mathematical Society, Providence, RI, 2003, doi:10.1090/gsm/058,
  ISBN 978-0-8218-3312-4.
* C. Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen Wissenschaften
  **338**, Springer-Verlag, Berlin, 2009, doi:10.1007/978-3-540-71050-9,
  ISBN 978-3-540-71049-3.
* F. Santambrogio, *Optimal Transport for Applied Mathematicians: Calculus of Variations, PDEs,
  and Modeling*, Progress in Nonlinear Differential Equations and Their Applications **87**,
  Birkhäuser, Cham, 2015, doi:10.1007/978-3-319-20828-2, ISBN 978-3-319-20827-5.

## Tags

optimal transport, quantile coupling, Monge map, causal cost, rearrangement inequality
-/

public section

noncomputable section

open Filter ProbabilityTheory Set Topology
open scoped ENNReal

namespace MeasureTheory

/-! ### 1. Causal reciprocal-increment cost -/

/-- The causal reciprocal-increment cost on `ℝ × ℝ` at scale `w : ℝ`: equal to
`ENNReal.ofReal (w / (z.2 - z.1))` on the strict causal half-plane `{z | z.1 < z.2}` and `⊤` on
`{z | z.2 ≤ z.1}`. -/
def causalInverseDiffCost (w : ℝ) (z : ℝ × ℝ) : ℝ≥0∞ :=
  if z.1 < z.2 then ENNReal.ofReal (w / (z.2 - z.1)) else ⊤

/-- Function-level unfolding of `causalInverseDiffCost`. -/
theorem causalInverseDiffCost_def (w : ℝ) :
    causalInverseDiffCost w =
      fun z : ℝ × ℝ ↦ if z.1 < z.2 then ENNReal.ofReal (w / (z.2 - z.1)) else ⊤ :=
  (rfl)

@[simp, grind =]
theorem causalInverseDiffCost_apply (w : ℝ) (z : ℝ × ℝ) :
    causalInverseDiffCost w z =
      if z.1 < z.2 then ENNReal.ofReal (w / (z.2 - z.1)) else ⊤ :=
  (rfl)

/-- On `{z | z.1 < z.2}`, `causalInverseDiffCost w z` evaluates to
`ENNReal.ofReal (w / (z.2 - z.1))`. -/
theorem causalInverseDiffCost_of_lt {w : ℝ} {z : ℝ × ℝ} (h : z.1 < z.2) :
    causalInverseDiffCost w z = ENNReal.ofReal (w / (z.2 - z.1)) := by
  rw [causalInverseDiffCost_apply, ite_eq_left_iff.mpr fun h' ↦ absurd h h']

/-- On `{z | z.2 ≤ z.1}`, `causalInverseDiffCost w z` evaluates to `⊤`. -/
theorem causalInverseDiffCost_of_le {w : ℝ} {z : ℝ × ℝ} (h : z.2 ≤ z.1) :
    causalInverseDiffCost w z = ⊤ := by
  rw [causalInverseDiffCost_apply, ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_lt.mpr h)]

/-- For any `w : ℝ` and `z : ℝ × ℝ`, `causalInverseDiffCost w z` is finite iff `z.1 < z.2`. -/
theorem causalInverseDiffCost_ne_top_iff {w : ℝ} {z : ℝ × ℝ} :
    causalInverseDiffCost w z ≠ ⊤ ↔ z.1 < z.2 := by
  by_cases h : z.1 < z.2 <;> simp [h]

private lemma causalInverseDiffCost_eq_mul_inv {w : ℝ} (hw : 0 < w) (z : ℝ × ℝ) :
    causalInverseDiffCost w z = ENNReal.ofReal w * (ENNReal.ofReal (z.2 - z.1))⁻¹ := by
  rcases lt_or_ge z.1 z.2 with h | h
  · rw [causalInverseDiffCost_of_lt h, ENNReal.ofReal_div_of_pos (sub_pos.mpr h), div_eq_mul_inv]
  · rw [causalInverseDiffCost_of_le h, ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h),
      ENNReal.inv_zero, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hw).ne']

/-- For every `w : ℝ`, `causalInverseDiffCost w` is Borel measurable on `ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_causalInverseDiffCost (w : ℝ) : Measurable (causalInverseDiffCost w) := by
  rw [causalInverseDiffCost_def]
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
    (ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_snd.sub measurable_fst)))
    measurable_const

/-- For `0 < w`, `causalInverseDiffCost w : ℝ × ℝ → ℝ≥0∞` is continuous everywhere on `ℝ × ℝ`
(including along the diagonal `{z | z.1 = z.2}`, where `w / (z.2 - z.1) → +∞ = ⊤`). -/
@[fun_prop]
theorem continuous_causalInverseDiffCost {w : ℝ} (hw : 0 < w) :
    Continuous (causalInverseDiffCost w) := by
  have heq : causalInverseDiffCost w =
      fun z : ℝ × ℝ ↦ ENNReal.ofReal w * (ENNReal.ofReal (z.2 - z.1))⁻¹ := by
    ext z
    exact causalInverseDiffCost_eq_mul_inv hw z
  rw [heq]
  exact (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
    ((ENNReal.continuous_ofReal.comp (continuous_snd.sub continuous_fst)).inv)

/-- For `0 < w`, `causalInverseDiffCost w` is lower semicontinuous on `ℝ × ℝ`. -/
theorem lowerSemicontinuous_causalInverseDiffCost {w : ℝ} (hw : 0 < w) :
    LowerSemicontinuous (causalInverseDiffCost w) :=
  (continuous_causalInverseDiffCost hw).lowerSemicontinuous

/-- Strict Monge cross-difference inequality for the reciprocal-increment cost: whenever `w > 0`
and `x < x' < y < y'`, pairing `(x, y)` and `(x', y')` strictly beats `(x, y')` and `(x', y)`. -/
theorem causalInverseDiffCost_cross_lt {w x x' y y' : ℝ} (hw : 0 < w)
    (hxx' : x < x') (hyy' : y < y') (hx'y : x' < y) :
    w / (y - x) + w / (y' - x') < w / (y' - x) + w / (y - x') := by
  have hyx : 0 < y - x := by linarith
  have hy'x' : 0 < y' - x' := by linarith
  have hy'x : 0 < y' - x := by linarith
  have hyx' : 0 < y - x' := by linarith
  have hdiff :
      w / (y' - x) + w / (y - x') - (w / (y - x) + w / (y' - x')) =
        w * (x' - x) * (y' - y) * (y - x + (y' - x')) /
          ((y - x) * (y' - x') * (y' - x) * (y - x')) := by
    field_simp
    ring
  have hpos :
      0 < w * (x' - x) * (y' - y) * (y - x + (y' - x')) /
        ((y - x) * (y' - x') * (y' - x) * (y - x')) := by
    have : 0 < x' - x := sub_pos.mpr hxx'
    have : 0 < y' - y := sub_pos.mpr hyy'
    positivity
  linarith

/-! ### 2. Tonelli downward-hinge mixture & quantile optimality -/

private lemma rpow_neg_two_eq_inv {r : ℝ} (hr : 0 ≤ r) : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by
  rw [Real.rpow_neg hr, Real.rpow_ofNat]

private lemma rpow_neg_three_eq_inv {r : ℝ} (hr : 0 ≤ r) : r ^ (-3 : ℝ) = (r ^ 3)⁻¹ := by
  rw [Real.rpow_neg hr, Real.rpow_ofNat]

private lemma lintegral_Ioi_rpow_neg_two_eq_top :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (-2 : ℝ))) = ⊤ := by
  by_contra hne
  have hlt : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (-2 : ℝ))) < ⊤ :=
    lt_top_iff_ne_top.mpr hne
  have hmeas : AEStronglyMeasurable (fun r : ℝ ↦ r ^ (-2 : ℝ)) (volume.restrict (Ioi 0)) :=
    (measurable_id.pow_const (-2 : ℝ)).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun r : ℝ ↦ r ^ (-2 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    exact Real.rpow_nonneg hr.le _
  have hint : IntegrableOn (fun r : ℝ ↦ r ^ (-2 : ℝ)) (Ioi (0 : ℝ)) :=
    ⟨hmeas, (hasFiniteIntegral_iff_ofReal hnn).mpr hlt⟩
  exact not_integrableOn_Ioi_rpow (-2 : ℝ) hint

/-- Exact Tonelli downward-hinge integral representation of `w / z` (for `z > 0`) and `⊤`
(for `z ≤ 0`) against the weight `2 * w / r ^ 3` on `(0, ∞)`. -/
theorem lintegral_Ioi_ofReal_cube_inv_mul_hinge {w : ℝ} (hw : 0 < w) (z : ℝ) :
    ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (2 * w / r ^ 3) * ENNReal.ofReal (max (r - z) 0) =
      if 0 < z then ENNReal.ofReal (w / z) else ⊤ := by
  split_ifs with hz
  · -- Step 1: For `z > 0`, restrict to `(z, ∞)` and evaluate the convergent power-law integral.
    have hsupp :
        (∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (2 * w / r ^ 3) * ENNReal.ofReal (max (r - z) 0)) =
        ∫⁻ r in Ioi z,
          ENNReal.ofReal (2 * w * r ^ (-2 : ℝ) - 2 * w * z * r ^ (-3 : ℝ)) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun r ↦ ?_
      by_cases hrz : z < r
      · have hr0 : 0 < r := hz.trans hrz
        rw [indicator_of_mem (mem_Ioi.mpr hr0), indicator_of_mem (mem_Ioi.mpr hrz),
          max_eq_left (sub_nonneg.mpr hrz.le),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * w / r ^ 3)]
        congr 1
        rw [rpow_neg_two_eq_inv hr0.le, rpow_neg_three_eq_inv hr0.le]
        field_simp
      · rw [indicator_of_notMem (show r ∉ Ioi z from hrz)]
        by_cases hr0 : 0 < r
        · rw [indicator_of_mem (mem_Ioi.mpr hr0),
            max_eq_right (sub_nonpos.mpr (not_lt.mp hrz)), ENNReal.ofReal_zero, mul_zero]
        · rw [indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr0)]
    rw [hsupp]
    have hint1 : IntegrableOn (fun r : ℝ ↦ 2 * w * r ^ (-2 : ℝ)) (Ioi z) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hz).const_mul (2 * w)
    have hint2 : IntegrableOn (fun r : ℝ ↦ 2 * w * z * r ^ (-3 : ℝ)) (Ioi z) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hz).const_mul (2 * w * z)
    have hint : IntegrableOn
        (fun r : ℝ ↦ 2 * w * r ^ (-2 : ℝ) - 2 * w * z * r ^ (-3 : ℝ)) (Ioi z) :=
      hint1.sub hint2
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi z)]
        fun r : ℝ ↦ 2 * w * r ^ (-2 : ℝ) - 2 * w * z * r ^ (-3 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hrz : z < r)
      have hr0 : 0 < r := hz.trans hrz
      have heq : 2 * w * r ^ (-2 : ℝ) - 2 * w * z * r ^ (-3 : ℝ) = 2 * w * (r - z) / r ^ 3 := by
        rw [rpow_neg_two_eq_inv hr0.le, rpow_neg_three_eq_inv hr0.le]; field_simp
      rw [heq]
      have : 0 < r - z := sub_pos.mpr hrz
      positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    congr 1
    rw [integral_sub hint1 hint2, integral_const_mul, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hz,
      integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hz]
    have hz1 : z ^ ((-2 : ℝ) + 1) = z⁻¹ := by
      rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    have hz2 : z ^ ((-3 : ℝ) + 1) = (z ^ 2)⁻¹ := by
      rw [show (-3 : ℝ) + 1 = -2 by norm_num, rpow_neg_two_eq_inv hz.le]
    rw [hz1, hz2]
    field_simp
    ring
  · -- Step 2: For `z ≤ 0`, dominate from below by the divergent `2 * w * r ^ (-2)` integral.
    have hz' : z ≤ 0 := not_lt.mp hz
    rw [← top_le_iff]
    have hm_rpow : Measurable fun r : ℝ ↦ ENNReal.ofReal (r ^ (-2 : ℝ)) := by fun_prop
    calc
      (⊤ : ℝ≥0∞)
          = ENNReal.ofReal (2 * w) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (-2 : ℝ)) := by
            rw [lintegral_Ioi_rpow_neg_two_eq_top,
              ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
      _ = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2 * w) * ENNReal.ofReal (r ^ (-2 : ℝ)) := by
            rw [lintegral_const_mul _ hm_rpow]
      _ ≤ ∫⁻ r in Ioi (0 : ℝ),
            ENNReal.ofReal (2 * w / r ^ 3) * ENNReal.ofReal (max (r - z) 0) := by
            refine setLIntegral_mono' measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hrmax : r ≤ max (r - z) 0 := le_trans (by linarith) (le_max_left _ _)
            calc
              2 * w * r ^ (-2 : ℝ) = 2 * w / r ^ 3 * r := by
                rw [rpow_neg_two_eq_inv hr.le]; field_simp
              _ ≤ 2 * w / r ^ 3 * max (r - z) 0 :=
                mul_le_mul_of_nonneg_left hrmax (by positivity)

/-- Pointwise everywhere on `ℝ × ℝ`, `causalInverseDiffCost w z` equals the positive Tonelli
mixture of downward hinges `max (r - (z.2 - z.1)) 0` against `2 * w / r ^ 3` over `r ∈ (0, ∞)`. -/
theorem causalInverseDiffCost_eq_lintegral_Ioi {w : ℝ} (hw : 0 < w) (z : ℝ × ℝ) :
    causalInverseDiffCost w z =
      ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (2 * w / r ^ 3) * ENNReal.ofReal (max (r - (z.2 - z.1)) 0) := by
  rw [lintegral_Ioi_ofReal_cube_inv_mul_hinge hw (z.2 - z.1), causalInverseDiffCost_apply]
  simp [sub_pos]

private lemma measurable_quadrant_slice (m : Measure (ℝ × ℝ)) [SFinite m] :
    Measurable fun p : ℝ × ℝ ↦ m (Iic p.1 ×ˢ Ioi p.2) := by
  let S : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {q | q.2.1 ≤ q.1.1 ∧ q.1.2 < q.2.2}
  have hS : MeasurableSet S :=
    (measurableSet_le (measurable_fst.comp measurable_snd)
      (measurable_fst.comp measurable_fst)).inter
      (measurableSet_lt (measurable_snd.comp measurable_fst)
        (measurable_snd.comp measurable_snd))
  have heq : (fun p : ℝ × ℝ ↦ m (Iic p.1 ×ˢ Ioi p.2)) = fun p ↦ m (Prod.mk p ⁻¹' S) := by
    ext p
    congr 1
  rw [heq]
  exact measurable_measure_prodMk_left hS

private lemma integrable_hinge_down {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    {π : Measure (ℝ × ℝ)} (hπ : TauCeti.IsCoupling π μ ν)
    (hμ : Integrable id μ) (hν : Integrable id ν) (r : ℝ) :
    Integrable (fun z : ℝ × ℝ ↦ max (r - (z.2 - z.1)) 0) π := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  exact ((integrable_const r).sub ((hπ.integrable_comp_snd hν).sub
    (hπ.integrable_comp_fst hμ))).sup (integrable_const 0)

private lemma integrable_hinge_up {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    {π : Measure (ℝ × ℝ)} (hπ : TauCeti.IsCoupling π μ ν)
    (hμ : Integrable id μ) (hν : Integrable id ν) (r : ℝ) :
    Integrable (fun z : ℝ × ℝ ↦ max (z.2 - z.1 - r) 0) π := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  exact (((hπ.integrable_comp_snd hν).sub (hπ.integrable_comp_fst hμ)).sub
    (integrable_const r)).sup (integrable_const 0)

private lemma integral_sub_diff_eq {μ ν : Measure ℝ}
    {m : Measure (ℝ × ℝ)} [IsProbabilityMeasure m] (hm : TauCeti.IsCoupling m μ ν)
    (hμ : Integrable id μ) (hν : Integrable id ν) (r : ℝ) :
    (∫ z, (r - (z.2 - z.1)) ∂m) = r - ((∫ y, y ∂ν) - ∫ x, x ∂μ) := by
  have hm1 : Integrable (fun z : ℝ × ℝ ↦ z.1) m := hm.integrable_comp_fst hμ
  have hm2 : Integrable (fun z : ℝ × ℝ ↦ z.2) m := hm.integrable_comp_snd hν
  have hm21 : Integrable (fun z : ℝ × ℝ ↦ z.2 - z.1) m := hm2.sub hm1
  rw [integral_sub (integrable_const r) hm21, integral_sub hm2 hm1,
    integral_const, probReal_univ, one_smul,
    hm.integral_comp_fst (f := fun x : ℝ ↦ x) hμ.aestronglyMeasurable,
    hm.integral_comp_snd (f := fun y : ℝ ↦ y) hν.aestronglyMeasurable]

private lemma ofReal_integral_hinge_up_eq {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    {m : Measure (ℝ × ℝ)} [IsProbabilityMeasure m] (hm : TauCeti.IsCoupling m μ ν)
    (hμ : Integrable id μ) (hν : Integrable id ν) (r : ℝ) :
    ENNReal.ofReal (∫ z, max (z.2 - z.1 - r) 0 ∂m) = ∫⁻ a, m (Iic a ×ˢ Ioi (a + r)) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_hinge_up hm hμ hν r)
    (.of_forall fun _ ↦ le_max_right _ _)]
  have hofReal_max :
      (∫⁻ z, ENNReal.ofReal (max (z.2 - z.1 - r) 0) ∂m) =
        ∫⁻ z, ENNReal.ofReal (z.2 - z.1 - r) ∂m := by
    refine lintegral_congr fun z ↦ ?_
    rcases le_total 0 (z.2 - z.1 - r) with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  rw [hofReal_max, TauCeti.lintegral_ofReal_sub_sub_eq]

private lemma lintegral_ofReal_hinge_down_eq_add {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {π : Measure (ℝ × ℝ)}
    (hπ : TauCeti.IsCoupling π μ ν) (hμ : Integrable id μ) (hν : Integrable id ν) (r : ℝ) :
    (∫⁻ z, ENNReal.ofReal (max (r - (z.2 - z.1)) 0) ∂π) =
      (∫⁻ z, ENNReal.ofReal (max (r - (z.2 - z.1)) 0) ∂(μ.quantileCoupling ν)) +
        ∫⁻ a, (π (Iic a ×ˢ Ioi (a + r)) - μ.quantileCoupling ν (Iic a ×ˢ Ioi (a + r))) := by
  set q := μ.quantileCoupling ν
  have hq : TauCeti.IsCoupling q μ ν := μ.isCoupling_quantileCoupling ν
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hdown_π := integrable_hinge_down hπ hμ hν r
  have hdown_q := integrable_hinge_down hq hμ hν r
  -- Step 1: Express the downward-hinge excess via the upward-hinge excess (affine term cancels).
  have hpt : ∀ z : ℝ × ℝ,
      max (r - (z.2 - z.1)) 0 = max (z.2 - z.1 - r) 0 + (r - (z.2 - z.1)) := by
    intro z
    rcases le_total (z.2 - z.1) r with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), zero_add]
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
  have hsplit_m : ∀ (m : Measure (ℝ × ℝ)) [IsProbabilityMeasure m],
      TauCeti.IsCoupling m μ ν →
      (∫ z, max (r - (z.2 - z.1)) 0 ∂m) =
        (∫ z, max (z.2 - z.1 - r) 0 ∂m) + ∫ z, (r - (z.2 - z.1)) ∂m := by
    intro m _ hm
    have hlin : Integrable (fun z : ℝ × ℝ ↦ r - (z.2 - z.1)) m :=
      (integrable_const r).sub ((hm.integrable_comp_snd hν).sub (hm.integrable_comp_fst hμ))
    rw [← integral_add (integrable_hinge_up hm hμ hν r) hlin]
    exact integral_congr_ae (.of_forall hpt)
  have hdiff_real :
      (∫ z, max (r - (z.2 - z.1)) 0 ∂π) - (∫ z, max (r - (z.2 - z.1)) 0 ∂q) =
        (∫ z, max (z.2 - z.1 - r) 0 ∂π) - (∫ z, max (z.2 - z.1 - r) 0 ∂q) := by
    rw [hsplit_m π hπ, hsplit_m q hq, integral_sub_diff_eq hπ hμ hν r,
      integral_sub_diff_eq hq hμ hν r]
    ring
  -- Step 2: Decompose the upward-hinge layer-cake integral via Fréchet–Hoeffding quadrant excess.
  have hl_up_π := ofReal_integral_hinge_up_eq hπ hμ hν r
  have hl_up_q := ofReal_integral_hinge_up_eq hq hμ hν r
  have hle_quad : ∀ a : ℝ, q (Iic a ×ˢ Ioi (a + r)) ≤ π (Iic a ×ˢ Ioi (a + r)) := fun a ↦
    (Measure.quantileCoupling_Iic_prod_Ioi μ ν a (a + r)).trans_le
      (TauCeti.ofReal_cdf_sub_le_measure hπ a (a + r))
  have hm_q : Measurable fun a : ℝ ↦ q (Iic a ×ˢ Ioi (a + r)) :=
    (measurable_quadrant_slice q).comp (measurable_id.prodMk (measurable_id.add_const r))
  have hsplit_quad :
      (∫⁻ a, π (Iic a ×ˢ Ioi (a + r))) =
        (∫⁻ a, q (Iic a ×ˢ Ioi (a + r))) +
          ∫⁻ a, (π (Iic a ×ˢ Ioi (a + r)) - q (Iic a ×ˢ Ioi (a + r))) := by
    rw [← lintegral_add_left hm_q]
    exact lintegral_congr fun a ↦ (add_tsub_cancel_of_le (hle_quad a)).symm
  -- Step 3: Transfer back to `ℝ≥0∞` downward-hinge Lebesgue integrals.
  have hup_le : (∫ z, max (z.2 - z.1 - r) 0 ∂q) ≤ ∫ z, max (z.2 - z.1 - r) 0 ∂π := by
    have hnn_π : 0 ≤ ∫ z, max (z.2 - z.1 - r) 0 ∂π :=
      integral_nonneg fun _ ↦ le_max_right _ _
    rw [← ENNReal.ofReal_le_ofReal_iff hnn_π, hl_up_q, hl_up_π, hsplit_quad]
    exact le_self_add
  have hrem_eq :
      ENNReal.ofReal ((∫ z, max (z.2 - z.1 - r) 0 ∂π) - ∫ z, max (z.2 - z.1 - r) 0 ∂q) =
        ∫⁻ a, (π (Iic a ×ˢ Ioi (a + r)) - q (Iic a ×ˢ Ioi (a + r))) := by
    have hnn_q : 0 ≤ ∫ z, max (z.2 - z.1 - r) 0 ∂q :=
      integral_nonneg fun _ ↦ le_max_right _ _
    have hfin_q : (∫⁻ a, q (Iic a ×ˢ Ioi (a + r))) ≠ ⊤ := by
      rw [← hl_up_q]
      exact ENNReal.ofReal_ne_top
    rw [ENNReal.ofReal_sub _ hnn_q, hl_up_π, hl_up_q, hsplit_quad,
      ENNReal.add_sub_cancel_left hfin_q]
  have hnn_down_q : 0 ≤ ∫ z, max (r - (z.2 - z.1)) 0 ∂q :=
    integral_nonneg fun _ ↦ le_max_right _ _
  have hnn_diff : 0 ≤ (∫ z, max (z.2 - z.1 - r) 0 ∂π) - ∫ z, max (z.2 - z.1 - r) 0 ∂q :=
    sub_nonneg.mpr hup_le
  calc
    (∫⁻ z, ENNReal.ofReal (max (r - (z.2 - z.1)) 0) ∂π)
        = ENNReal.ofReal (∫ z, max (r - (z.2 - z.1)) 0 ∂π) :=
          (ofReal_integral_eq_lintegral_ofReal hdown_π
            (.of_forall fun _ ↦ le_max_right _ _)).symm
    _ = ENNReal.ofReal ((∫ z, max (r - (z.2 - z.1)) 0 ∂q) +
          ((∫ z, max (z.2 - z.1 - r) 0 ∂π) - ∫ z, max (z.2 - z.1 - r) 0 ∂q)) := by
          congr 1; linarith
    _ = ENNReal.ofReal (∫ z, max (r - (z.2 - z.1)) 0 ∂q) +
          ENNReal.ofReal ((∫ z, max (z.2 - z.1 - r) 0 ∂π) -
            ∫ z, max (z.2 - z.1 - r) 0 ∂q) :=
          ENNReal.ofReal_add hnn_down_q hnn_diff
    _ = (∫⁻ z, ENNReal.ofReal (max (r - (z.2 - z.1)) 0) ∂q) +
          ∫⁻ a, (π (Iic a ×ˢ Ioi (a + r)) - q (Iic a ×ˢ Ioi (a + r))) := by
          rw [ofReal_integral_eq_lintegral_ofReal hdown_q
            (.of_forall fun _ ↦ le_max_right _ _), hrem_eq]

/-- Among all couplings of two integrable probability laws `μ` and `ν` on `ℝ`, the monotone
quantile coupling `μ.quantileCoupling ν` minimizes every downward hinge functional
`z ↦ max (r - (z.2 - z.1)) 0`. -/
theorem lintegral_ofReal_hinge_sub_quantileCoupling_le {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {π : Measure (ℝ × ℝ)}
    (hπ : TauCeti.IsCoupling π μ ν) (hμ : Integrable id μ) (hν : Integrable id ν) (r : ℝ) :
    ∫⁻ z, ENNReal.ofReal (max (r - (z.2 - z.1)) 0) ∂(μ.quantileCoupling ν) ≤
      ∫⁻ z, ENNReal.ofReal (max (r - (z.2 - z.1)) 0) ∂π := by
  rw [lintegral_ofReal_hinge_down_eq_add hπ hμ hν r]
  exact le_self_add

/-- **Exact `ℝ≥0∞` excess-cost identity for causal reciprocal-increment transport.** For `w > 0`
and any coupling `π` of integrable probability laws `μ` and `ν` on `ℝ`, the transport integral of
`causalInverseDiffCost w` under `π` equals that under `μ.quantileCoupling ν` plus the
`2 * w / r ^ 3`-weighted integral of the Fréchet–Hoeffding quadrant excess. -/
theorem lintegral_causalInverseDiffCost_eq_add {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {π : Measure (ℝ × ℝ)} {w : ℝ}
    (hw : 0 < w) (hπ : TauCeti.IsCoupling π μ ν) (hμ : Integrable id μ) (hν : Integrable id ν) :
    (∫⁻ z, causalInverseDiffCost w z ∂π) =
      (∫⁻ z, causalInverseDiffCost w z ∂(μ.quantileCoupling ν)) +
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2 * w / r ^ 3) *
          ∫⁻ a, (π (Iic a ×ˢ Ioi (a + r)) - μ.quantileCoupling ν (Iic a ×ˢ Ioi (a + r))) := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hker_meas :
      Measurable fun p : (ℝ × ℝ) × ℝ ↦
        ENNReal.ofReal (2 * w / p.2 ^ 3) *
          ENNReal.ofReal (max (p.2 - (p.1.2 - p.1.1)) 0) := by
    refine (ENNReal.measurable_ofReal.comp
      (measurable_const.div (measurable_snd.pow_const 3))).mul ?_
    exact ENNReal.measurable_ofReal.comp
      ((measurable_snd.sub ((measurable_snd.comp measurable_fst).sub
        (measurable_fst.comp measurable_fst))).max measurable_const)
  have hswap : ∀ (m : Measure (ℝ × ℝ)) [SFinite m],
      (∫⁻ z, causalInverseDiffCost w z ∂m) =
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2 * w / r ^ 3) *
          ∫⁻ z, ENNReal.ofReal (max (r - (z.2 - z.1)) 0) ∂m := by
    intro m _
    simp_rw [causalInverseDiffCost_eq_lintegral_Ioi hw]
    rw [lintegral_lintegral_swap hker_meas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [lintegral_const_mul]
    exact ENNReal.measurable_ofReal.comp
      ((measurable_const.sub (measurable_snd.sub measurable_fst)).max measurable_const)
  rw [hswap π, hswap (μ.quantileCoupling ν)]
  have hm_hq : Measurable fun r : ℝ ↦
      ENNReal.ofReal (2 * w / r ^ 3) *
        ∫⁻ z, ENNReal.ofReal (max (r - (z.2 - z.1)) 0) ∂(μ.quantileCoupling ν) := by
    refine (ENNReal.measurable_ofReal.comp
      (measurable_const.div (measurable_id.pow_const 3))).mul ?_
    have hm2 : Measurable fun p : (ℝ × ℝ) × ℝ ↦
        ENNReal.ofReal (max (p.2 - (p.1.2 - p.1.1)) 0) :=
      ENNReal.measurable_ofReal.comp
        ((measurable_snd.sub ((measurable_snd.comp measurable_fst).sub
          (measurable_fst.comp measurable_fst))).max measurable_const)
    exact hm2.lintegral_prod_left'
  rw [← lintegral_add_left hm_hq]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  rw [lintegral_ofReal_hinge_down_eq_add hπ hμ hν r, mul_add]

/-- **Quantile optimality for causal reciprocal-increment costs.** For `0 < w` and integrable
probability laws `μ` and `ν` on `ℝ`, no coupling of `μ` and `ν` has strictly smaller expected
`causalInverseDiffCost w` than `μ.quantileCoupling ν`. -/
theorem lintegral_causalInverseDiffCost_quantileCoupling_le {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {π : Measure (ℝ × ℝ)} {w : ℝ}
    (hw : 0 < w) (hπ : TauCeti.IsCoupling π μ ν) (hμ : Integrable id μ) (hν : Integrable id ν) :
    ∫⁻ z, causalInverseDiffCost w z ∂(μ.quantileCoupling ν) ≤
      ∫⁻ z, causalInverseDiffCost w z ∂π := by
  rw [lintegral_causalInverseDiffCost_eq_add hw hπ hμ hν]
  exact le_self_add

/-- For `0 < w` and integrable probability laws `μ` and `ν` on `ℝ`, `μ.quantileCoupling ν` is an
optimal coupling for `causalInverseDiffCost w`. -/
theorem isOptimalCoupling_quantileCoupling_causalInverseDiffCost {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {w : ℝ}
    (hw : 0 < w) (hμ : Integrable id μ) (hν : Integrable id ν) :
    TauCeti.IsOptimalCoupling (causalInverseDiffCost w) (μ.quantileCoupling ν) μ ν :=
  TauCeti.isOptimalCoupling_iff.mpr
    ⟨μ.isCoupling_quantileCoupling ν,
      fun _ hσ ↦ lintegral_causalInverseDiffCost_quantileCoupling_le hw hσ hμ hν⟩

/-- The Kantorovich transport cost for `causalInverseDiffCost w` between integrable probability
laws `μ` and `ν` on `ℝ` is attained by `μ.quantileCoupling ν`. -/
theorem transportCost_causalInverseDiffCost_eq_lintegral_quantileCoupling {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {w : ℝ}
    (hw : 0 < w) (hμ : Integrable id μ) (hν : Integrable id ν) :
    TauCeti.transportCost (causalInverseDiffCost w) μ ν =
      ∫⁻ z, causalInverseDiffCost w z ∂(μ.quantileCoupling ν) :=
  (isOptimalCoupling_quantileCoupling_causalInverseDiffCost hw hμ hν).lintegral_eq.symm

/-! ### 3. Strict uniqueness under finite causal cost -/

private lemma exists_antitone_seq_in_dense_set {S : Set ℝ} (hS : volume Sᶜ = 0)
    (x y : ℝ) (hxy : x < y) :
    ∃ c : ℕ → ℝ, Antitone c ∧ (∀ n, c n ∈ S ∧ x < c n ∧ c n < y) ∧ Tendsto c atTop (𝓝 x) := by
  have hnonempty : ∀ u v : ℝ, u < v → (S ∩ Ioo u v).Nonempty := by
    intro u v huv
    by_contra hemp
    have hsub : Ioo u v ⊆ Sᶜ := fun t ht hs ↦ hemp ⟨t, hs, ht⟩
    have hvol : volume (Ioo u v) = 0 := measure_mono_null hsub hS
    rw [Real.volume_Ioo] at hvol
    have : 0 < v - u := sub_pos.mpr huv
    exact (ENNReal.ofReal_pos.mpr this).ne' hvol
  let hxub_step (k : ℕ)
      (prev : {t : ℝ // t ∈ S ∧ x < t ∧ t < y ∧ t ≤ x + 1 / ((k : ℝ) + 1)}) :
      x < min prev.1 (x + 1 / ((k : ℝ) + 2)) :=
    lt_min prev.2.2.1 (by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      linarith)
  let seq : (n : ℕ) → {t : ℝ // t ∈ S ∧ x < t ∧ t < y ∧ t ≤ x + 1 / ((n : ℝ) + 1)} :=
    Nat.rec
      (let p0 := hnonempty x (min y (x + 1)) (lt_min hxy (lt_add_one x))
       ⟨p0.choose, p0.choose_spec.1, p0.choose_spec.2.1,
        p0.choose_spec.2.2.trans_le (min_le_left _ _),
        by
          have hle := (p0.choose_spec.2.2.trans_le (min_le_right y (x + 1))).le
          simpa using hle⟩)
      (fun k prev ↦
        let pk := hnonempty x (min prev.1 (x + 1 / ((k : ℝ) + 2))) (hxub_step k prev)
        ⟨pk.choose, pk.choose_spec.1, pk.choose_spec.2.1,
          (pk.choose_spec.2.2.trans_le (min_le_left _ _)).trans prev.2.2.2.1,
          by
            have hle := (pk.choose_spec.2.2.trans_le
              (min_le_right prev.1 (x + 1 / ((k : ℝ) + 2)))).le
            have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
            rwa [hcast]⟩)
  have hstep : ∀ n : ℕ, (seq (n + 1)).1 ≤ (seq n).1 := fun n ↦
    ((hnonempty x (min (seq n).1 (x + 1 / ((n : ℝ) + 2)))
      (hxub_step n (seq n))).choose_spec.2.2.trans_le (min_le_left _ _)).le
  refine ⟨fun n ↦ (seq n).1, antitone_nat_of_succ_le hstep,
    fun n ↦ ⟨(seq n).2.1, (seq n).2.2.1, (seq n).2.2.2.1⟩, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (f := fun n : ℕ ↦ (seq n).1)
    (h := fun n : ℕ ↦ x + 1 / ((n : ℝ) + 1)) ?_ (fun n ↦ ((seq n).2.2.1).le)
    fun n ↦ (seq n).2.2.2.2
  simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private lemma eq_of_measure_Iic_prod_Iic_eq {π q : Measure (ℝ × ℝ)} [IsProbabilityMeasure π]
    (hrect : ∀ a b : ℝ, π (Iic a ×ˢ Iic b) = q (Iic a ×ˢ Iic b)) : π = q := by
  have hslice_a : ∀ (a : ℝ) {B : Set ℝ}, MeasurableSet B →
      π (Iic a ×ˢ B) = q (Iic a ×ˢ B) := by
    intro a B hB
    let m₁ : Measure ℝ := (π.restrict (Iic a ×ˢ univ)).snd
    let m₂ : Measure ℝ := (q.restrict (Iic a ×ˢ univ)).snd
    have hm_eq : m₁ = m₂ := by
      refine Measure.ext_of_Iic m₁ m₂ fun b ↦ ?_
      rw [Measure.snd_apply measurableSet_Iic, Measure.snd_apply measurableSet_Iic,
        Measure.restrict_apply (measurable_snd measurableSet_Iic),
        Measure.restrict_apply (measurable_snd measurableSet_Iic)]
      have hset : Prod.snd ⁻¹' Iic b ∩ (Iic a ×ˢ (univ : Set ℝ)) = Iic a ×ˢ Iic b := by
        ext z
        exact ⟨fun ⟨h2, h1, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, trivial⟩⟩
      rw [hset, hrect a b]
    have hB_eq := congrArg (fun m : Measure ℝ ↦ m B) hm_eq
    dsimp only [m₁, m₂] at hB_eq
    rw [Measure.snd_apply hB, Measure.snd_apply hB,
      Measure.restrict_apply (measurable_snd hB),
      Measure.restrict_apply (measurable_snd hB)] at hB_eq
    have hset : Prod.snd ⁻¹' B ∩ (Iic a ×ˢ (univ : Set ℝ)) = Iic a ×ˢ B := by
      ext z
      exact ⟨fun ⟨h2, h1, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, trivial⟩⟩
    rwa [hset] at hB_eq
  have hprod_eq : ∀ {A B : Set ℝ}, MeasurableSet A → MeasurableSet B →
      π (A ×ˢ B) = q (A ×ˢ B) := by
    intro A B hA hB
    let n₁ : Measure ℝ := (π.restrict (univ ×ˢ B)).fst
    let n₂ : Measure ℝ := (q.restrict (univ ×ˢ B)).fst
    have hn_eq : n₁ = n₂ := by
      refine Measure.ext_of_Iic n₁ n₂ fun a ↦ ?_
      rw [Measure.fst_apply measurableSet_Iic, Measure.fst_apply measurableSet_Iic,
        Measure.restrict_apply (measurable_fst measurableSet_Iic),
        Measure.restrict_apply (measurable_fst measurableSet_Iic)]
      have hset : Prod.fst ⁻¹' Iic a ∩ ((univ : Set ℝ) ×ˢ B) = Iic a ×ˢ B := by
        ext z
        simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Iic, mem_univ, true_and]
      rw [hset, hslice_a a hB]
    have hA_eq := congrArg (fun m : Measure ℝ ↦ m A) hn_eq
    dsimp only [n₁, n₂] at hA_eq
    rw [Measure.fst_apply hA, Measure.fst_apply hA,
      Measure.restrict_apply (measurable_fst hA),
      Measure.restrict_apply (measurable_fst hA)] at hA_eq
    have hset : Prod.fst ⁻¹' A ∩ ((univ : Set ℝ) ×ˢ B) = A ×ˢ B := by
      ext z
      simp only [mem_inter_iff, mem_preimage, mem_prod, mem_univ, true_and]
    rwa [hset] at hA_eq
  exact Measure.ext_prod fun {A B} hA hB ↦ hprod_eq hA hB

private lemma quadrant_eq_of_ae_zero_above {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] {π : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π] (hπ : TauCeti.IsCoupling π μ ν) {A₀ : Set ℝ}
    (hA₀_compl : volume A₀ᶜ = 0)
    (hA₀_ae : ∀ a ∈ A₀, ∀ᵐ t ∂(volume.restrict (Ioi a)),
      π (Iic a ×ˢ Ioi t) - μ.quantileCoupling ν (Iic a ×ˢ Ioi t) = 0) :
    ∀ a b : ℝ, a < b → π (Iic a ×ˢ Ioi b) = μ.quantileCoupling ν (Iic a ×ˢ Ioi b) := by
  set q := μ.quantileCoupling ν
  -- Step 1: Upgrade `a.e.` equality in `t > a` to every `b > a` via inner continuity along `Ioi`.
  have hA₀_eq : ∀ a ∈ A₀, ∀ b : ℝ, a < b → π (Iic a ×ˢ Ioi b) = q (Iic a ×ˢ Ioi b) := by
    intro a ha b hab
    let B_a : Set ℝ := {t : ℝ | a < t → π (Iic a ×ˢ Ioi t) = q (Iic a ×ˢ Ioi t)}
    have hBa_compl : volume B_aᶜ = 0 := by
      have hae_b := hA₀_ae a ha
      rw [ae_restrict_iff' measurableSet_Ioi] at hae_b
      have hnull_b :
          volume {t : ℝ | ¬ (t ∈ Ioi a → π (Iic a ×ˢ Ioi t) - q (Iic a ×ˢ Ioi t) = 0)} = 0 :=
        ae_iff.mp hae_b
      refine measure_mono_null ?_ hnull_b
      intro t ht h
      apply ht
      intro hat
      have h0 : π (Iic a ×ˢ Ioi t) - q (Iic a ×ˢ Ioi t) = 0 := h hat
      have hle_qt : q (Iic a ×ˢ Ioi t) ≤ π (Iic a ×ˢ Ioi t) :=
        (Measure.quantileCoupling_Iic_prod_Ioi μ ν a t).trans_le
          (TauCeti.ofReal_cdf_sub_le_measure hπ a t)
      exact le_antisymm (tsub_eq_zero_iff_le.mp h0) hle_qt
    obtain ⟨c, hanti, hc_mem, hctend⟩ :=
      exists_antitone_seq_in_dense_set hBa_compl b (b + 1) (lt_add_one b)
    have hmono : Monotone fun n : ℕ ↦ Iic a ×ˢ Ioi (c n) := fun i j hij ↦
      prod_mono le_rfl (Ioi_subset_Ioi (hanti hij))
    have hunion : (⋃ n : ℕ, Iic a ×ˢ Ioi (c n)) = Iic a ×ˢ Ioi b := by
      ext z
      simp only [mem_iUnion, mem_prod, mem_Iic, mem_Ioi]
      refine ⟨fun ⟨n, h1, h2⟩ ↦ ⟨h1, (hc_mem n).2.1.trans h2⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
      obtain ⟨n, hn⟩ := (hctend.eventually (eventually_lt_nhds h2)).exists
      exact ⟨n, h1, hn⟩
    have htπ := tendsto_measure_iUnion_atTop hmono (μ := π)
    have htq := tendsto_measure_iUnion_atTop hmono (μ := q)
    rw [hunion] at htπ htq
    have heq_n :
        (⇑π ∘ fun n : ℕ ↦ Iic a ×ˢ Ioi (c n)) = ⇑q ∘ fun n : ℕ ↦ Iic a ×ˢ Ioi (c n) :=
      funext fun n ↦ (hc_mem n).1 (hab.trans (hc_mem n).2.1)
    rw [heq_n] at htπ
    exact tendsto_nhds_unique htπ htq
  -- Step 2: Extend from `a ∈ A₀` to arbitrary `a < b` via outer continuity along `Iic`.
  intro a b hab
  obtain ⟨a_seq, hanti, ha_mem, hatend⟩ :=
    exists_antitone_seq_in_dense_set hA₀_compl a b hab
  have hanti_set : Antitone fun n : ℕ ↦ Iic (a_seq n) ×ˢ Ioi b := fun i j hij ↦
    prod_mono (Iic_subset_Iic.mpr (hanti hij)) le_rfl
  have hinter : (⋂ n : ℕ, Iic (a_seq n) ×ˢ Ioi b) = Iic a ×ˢ Ioi b := by
    ext z
    simp only [mem_iInter, mem_prod, mem_Iic, mem_Ioi]
    refine ⟨fun h ↦ ⟨ge_of_tendsto' hatend fun n ↦ (h n).1, (h 0).2⟩,
      fun ⟨h1, h2⟩ n ↦ ⟨h1.trans (ha_mem n).2.1.le, h2⟩⟩
  have htπ := tendsto_measure_iInter_atTop
    (fun n ↦ (measurableSet_Iic.prod measurableSet_Ioi).nullMeasurableSet)
    hanti_set ⟨0, measure_ne_top π _⟩
  have htq := tendsto_measure_iInter_atTop
    (fun n ↦ (measurableSet_Iic.prod measurableSet_Ioi).nullMeasurableSet)
    hanti_set ⟨0, measure_ne_top q _⟩
  rw [hinter] at htπ htq
  have heq_n :
      (⇑π ∘ fun n : ℕ ↦ Iic (a_seq n) ×ˢ Ioi b) =
        ⇑q ∘ fun n : ℕ ↦ Iic (a_seq n) ×ˢ Ioi b :=
    funext fun n ↦ hA₀_eq (a_seq n) (ha_mem n).1 b (ha_mem n).2.2
  rw [heq_n] at htπ
  exact tendsto_nhds_unique htπ htq

private lemma measure_Iic_prod_Iic_eq_of_noncausal_null {μ ν : Measure ℝ}
    {m : Measure (ℝ × ℝ)} [IsProbabilityMeasure m] (hm : TauCeti.IsCoupling m μ ν)
    (hnull : m {z : ℝ × ℝ | z.2 ≤ z.1} = 0) (a b : ℝ) :
    m (Iic a ×ˢ Iic b) = if a < b then μ (Iic a) - m (Iic a ×ˢ Ioi b) else ν (Iic b) := by
  split_ifs with hab
  · have hunion : Iic a ×ˢ (univ : Set ℝ) = (Iic a ×ˢ Iic b) ∪ (Iic a ×ˢ Ioi b) := by
      rw [← prod_union, Iic_union_Ioi]
    have hdisj : Disjoint (Iic a ×ˢ Iic b) (Iic a ×ˢ Ioi b) :=
      disjoint_left.mpr fun z h1 h2 ↦ not_lt.mpr h1.2 h2.2
    have hm_univ : μ (Iic a) = m (Iic a ×ˢ Iic b) + m (Iic a ×ˢ Ioi b) := by
      rw [← hm.measure_prod_univ measurableSet_Iic, hunion,
        measure_union hdisj (measurableSet_Iic.prod measurableSet_Ioi)]
    rw [hm_univ, ENNReal.add_sub_cancel_right (measure_ne_top m _)]
  · have hba : b ≤ a := not_lt.mp hab
    have hunion : (univ : Set ℝ) ×ˢ Iic b = (Iic a ×ˢ Iic b) ∪ (Ioi a ×ˢ Iic b) := by
      rw [← union_prod, Iic_union_Ioi]
    have hdisj : Disjoint (Iic a ×ˢ Iic b) (Ioi a ×ˢ Iic b) :=
      disjoint_left.mpr fun z h1 h2 ↦ not_lt.mpr h1.1 h2.1
    have hzero : m (Ioi a ×ˢ Iic b) = 0 :=
      measure_mono_null (fun z hz ↦ hz.2.trans (hba.trans hz.1.le)) hnull
    rw [← hm.measure_univ_prod measurableSet_Iic, hunion,
      measure_union hdisj (measurableSet_Ioi.prod measurableSet_Iic), hzero, add_zero]

/-- **Strict uniqueness of the monotone quantile coupling** for causal reciprocal-increment costs:
if `0 < w`, `μ` and `ν` are integrable probability laws on `ℝ`, and `π` is any coupling of `μ` and
`ν` with finite causal cost at most that of `μ.quantileCoupling ν`, then
`π = μ.quantileCoupling ν`. -/
theorem eq_quantileCoupling_of_lintegral_causalInverseDiffCost_le {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {π : Measure (ℝ × ℝ)} {w : ℝ}
    (hw : 0 < w) (hπ : TauCeti.IsCoupling π μ ν) (hμ : Integrable id μ) (hν : Integrable id ν)
    (hle : ∫⁻ z, causalInverseDiffCost w z ∂π ≤
      ∫⁻ z, causalInverseDiffCost w z ∂(μ.quantileCoupling ν))
    (hfin : ∫⁻ z, causalInverseDiffCost w z ∂π ≠ ⊤) :
    π = μ.quantileCoupling ν := by
  set q := μ.quantileCoupling ν
  have hq : TauCeti.IsCoupling q μ ν := μ.isCoupling_quantileCoupling ν
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  -- Step 1: Cancel the finite optimal cost in the exact excess-cost decomposition.
  have hcost_eq : ∫⁻ z, causalInverseDiffCost w z ∂π = ∫⁻ z, causalInverseDiffCost w z ∂q :=
    le_antisymm hle (lintegral_causalInverseDiffCost_quantileCoupling_le hw hπ hμ hν)
  have hfin_q : ∫⁻ z, causalInverseDiffCost w z ∂q ≠ ⊤ := hcost_eq ▸ hfin
  have hrem_zero :
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2 * w / r ^ 3) *
        ∫⁻ a, (π (Iic a ×ˢ Ioi (a + r)) - q (Iic a ×ˢ Ioi (a + r)))) = 0 := by
    have hadd := lintegral_causalInverseDiffCost_eq_add hw hπ hμ hν
    rw [hcost_eq] at hadd
    calc
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2 * w / r ^ 3) *
          ∫⁻ a, (π (Iic a ×ˢ Ioi (a + r)) - q (Iic a ×ˢ Ioi (a + r))))
          = ((∫⁻ z, causalInverseDiffCost w z ∂q) +
              ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2 * w / r ^ 3) *
                ∫⁻ a, (π (Iic a ×ˢ Ioi (a + r)) - q (Iic a ×ˢ Ioi (a + r)))) -
              ∫⁻ z, causalInverseDiffCost w z ∂q :=
            (ENNReal.add_sub_cancel_left hfin_q).symm
      _ = (∫⁻ z, causalInverseDiffCost w z ∂q) - ∫⁻ z, causalInverseDiffCost w z ∂q := by
            rw [← hadd]
      _ = 0 := tsub_self _
  -- Step 2: Use positivity of `2 * w / r ^ 3` and Tonelli to deduce `a.e.` vanishing of `Δ`.
  let Δ : ℝ × ℝ → ℝ≥0∞ := fun p ↦ π (Iic p.1 ×ˢ Ioi p.2) - q (Iic p.1 ×ˢ Ioi p.2)
  have hmΔ : Measurable Δ := (measurable_quadrant_slice π).sub (measurable_quadrant_slice q)
  have hmΔ_uncurry : Measurable (Function.uncurry fun r a : ℝ ↦ Δ (a, a + r)) :=
    hmΔ.comp (measurable_snd.prodMk (measurable_snd.add measurable_fst))
  have hm_int : Measurable fun r : ℝ ↦ ∫⁻ a, Δ (a, a + r) :=
    hmΔ_uncurry.lintegral_prod_right'
  have hae_r : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), (∫⁻ a, Δ (a, a + r)) = 0 := by
    have h0 := (lintegral_eq_zero_iff
      ((ENNReal.measurable_ofReal.comp
        (measurable_const.div (measurable_id.pow_const 3))).mul hm_int)).mp hrem_zero
    filter_upwards [h0, ae_restrict_mem measurableSet_Ioi] with r hr (hrpos : 0 < r)
    have hwpos : ENNReal.ofReal (2 * w / r ^ 3) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    exact (mul_eq_zero.mp hr).resolve_left hwpos
  have hswap_zero : (∫⁻ a, ∫⁻ b in Ioi a, Δ (a, b)) = 0 := by
    have h1 : (∫⁻ r in Ioi (0 : ℝ), ∫⁻ a, Δ (a, a + r)) = 0 :=
      (lintegral_eq_zero_iff hm_int).mpr hae_r
    rw [← h1, lintegral_lintegral_swap hmΔ_uncurry.aemeasurable]
    refine lintegral_congr fun a ↦ ?_
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    have htrans := lintegral_add_left_eq_self (μ := volume)
      (fun b ↦ (Ioi a).indicator (fun t ↦ Δ (a, t)) b) a
    rw [← htrans]
    refine lintegral_congr fun r ↦ ?_
    by_cases hr : 0 < r
    · rw [indicator_of_mem (mem_Ioi.mpr (lt_add_of_pos_right a hr)),
        indicator_of_mem (mem_Ioi.mpr hr)]
    · rw [indicator_of_notMem (by simp [hr]), indicator_of_notMem hr]
  have hm_inner : Measurable fun a : ℝ ↦ ∫⁻ b in Ioi a, Δ (a, b) := by
    have hmf : Measurable fun p : ℝ × ℝ ↦ (Ioi p.1).indicator (fun b ↦ Δ (p.1, b)) p.2 :=
      hmΔ.indicator (measurableSet_lt measurable_fst measurable_snd)
    simpa [lintegral_indicator measurableSet_Ioi] using hmf.lintegral_prod_right'
  have hae_a : ∀ᵐ a : ℝ, (∫⁻ b in Ioi a, Δ (a, b)) = 0 :=
    (lintegral_eq_zero_iff hm_inner).mp hswap_zero
  -- Step 3: Upgrade `a.e.` quadrant equality to all `a < b` by measure continuity.
  have hall_quad : ∀ a b : ℝ, a < b → π (Iic a ×ˢ Ioi b) = q (Iic a ×ˢ Ioi b) :=
    quadrant_eq_of_ae_zero_above hπ (A₀ := {a : ℝ | (∫⁻ b in Ioi a, Δ (a, b)) = 0})
      (ae_iff.mp hae_a) fun a ha ↦
        (lintegral_eq_zero_iff (hmΔ.comp (measurable_const.prodMk measurable_id))).mp ha
  -- Step 4: Both plans vanish on `{z.2 ≤ z.1}`, so they agree on all lower quadrants.
  have hnull_diag : ∀ (m : Measure (ℝ × ℝ)),
      ∫⁻ z, causalInverseDiffCost w z ∂m ≠ ⊤ → m {z : ℝ × ℝ | z.2 ≤ z.1} = 0 := by
    intro m hmfin
    have hae := ae_lt_top (measurable_causalInverseDiffCost w) hmfin
    refine measure_mono_null ?_ (ae_iff.mp hae)
    intro z hz hlt
    exact not_lt_of_ge hz (causalInverseDiffCost_ne_top_iff.mp hlt.ne)
  refine eq_of_measure_Iic_prod_Iic_eq fun a b ↦ ?_
  rw [measure_Iic_prod_Iic_eq_of_noncausal_null hπ (hnull_diag π hfin) a b,
    measure_Iic_prod_Iic_eq_of_noncausal_null hq (hnull_diag q hfin_q) a b]
  split_ifs with hab
  · rw [hall_quad a b hab]
  · rfl

/-- Any finite-cost optimal coupling of integrable probability laws `μ` and `ν` on `ℝ` for
`causalInverseDiffCost w` (`0 < w`) equals `μ.quantileCoupling ν`. -/
theorem eq_quantileCoupling_of_isOptimalCoupling_causalInverseDiffCost {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {π : Measure (ℝ × ℝ)} {w : ℝ}
    (hw : 0 < w) (hμ : Integrable id μ) (hν : Integrable id ν)
    (hπ : TauCeti.IsOptimalCoupling (causalInverseDiffCost w) π μ ν)
    (hfin : ∫⁻ z, causalInverseDiffCost w z ∂π ≠ ⊤) :
    π = μ.quantileCoupling ν :=
  eq_quantileCoupling_of_lintegral_causalInverseDiffCost_le hw hπ.toIsCoupling hμ hν
    (hπ.lintegral_le (μ.isCoupling_quantileCoupling ν)) hfin

/-! ### 4. Monotone transport map representation for atomless marginals -/

/-- The quantile transport map pushing a source law `σ` toward a target law `μ` on `ℝ`:
`quantileTransportMap μ σ t = μ.quantile (cdf σ t)`. -/
def quantileTransportMap (μ σ : Measure ℝ) (t : ℝ) : ℝ :=
  μ.quantile (cdf σ t)

/-- Function-level unfolding of `quantileTransportMap`. -/
theorem quantileTransportMap_def (μ σ : Measure ℝ) :
    quantileTransportMap μ σ = fun t : ℝ ↦ μ.quantile (cdf σ t) :=
  (rfl)

@[simp, grind =]
theorem quantileTransportMap_apply (μ σ : Measure ℝ) (t : ℝ) :
    quantileTransportMap μ σ t = μ.quantile (cdf σ t) :=
  (rfl)

/-- `quantileTransportMap μ σ` is Borel measurable for arbitrary measures `μ` and `σ` on `ℝ`. -/
@[fun_prop]
theorem measurable_quantileTransportMap (μ σ : Measure ℝ) :
    Measurable (quantileTransportMap μ σ) :=
  μ.measurable_quantile.comp (monotone_cdf σ).measurable

/-- When a probability measure `μ` on `ℝ` puts zero mass on `(-∞, 0)` and on `(M, ∞)` for some
`M : ℝ`, its quantile function `μ.quantile` is monotone across the entire closed unit interval
`[0, 1]` (matching the boundary conventions `μ.quantile 0 = 0` and `μ.quantile 1 = sInf {x | 1 ≤
cdf μ x}`). -/
theorem monotoneOn_Icc_quantile {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Iio 0) = 0) (hbdd : ∃ M : ℝ, μ (Ioi M) = 0) :
    MonotoneOn μ.quantile (Icc 0 1) := by
  obtain ⟨M, hM⟩ := hbdd
  have hcdf_neg : ∀ x < (0 : ℝ), cdf μ x = 0 := by
    intro x hx
    rw [cdf_eq_real, measureReal_def, measure_mono_null (Iic_subset_Iio.mpr hx) h0,
      ENNReal.toReal_zero]
  have hlb_pos : ∀ {u : ℝ}, 0 < u → ∀ x ∈ {y : ℝ | u ≤ cdf μ y}, (0 : ℝ) ≤ x := by
    intro u hu x hx
    by_contra hneg
    have hzero := hcdf_neg x (not_le.mp hneg)
    exact (not_le_of_gt hu) (hx.trans_eq hzero)
  have hcdf_M : 1 ≤ cdf μ M := by
    have hunion : (univ : Set ℝ) = Iic M ∪ Ioi M := Iic_union_Ioi.symm
    have hm1 : μ (Iic M) = 1 := by
      have h := measure_univ (μ := μ)
      rw [hunion, measure_union (disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1 h2)
        measurableSet_Ioi, hM, add_zero] at h
      exact h
    rw [cdf_eq_real, measureReal_def, hm1, ENNReal.toReal_one]
  have hne1 : {x : ℝ | 1 ≤ cdf μ x}.Nonempty := ⟨M, hcdf_M⟩
  have hq1_nonneg : 0 ≤ μ.quantile 1 := by
    rw [Measure.quantile_def]
    exact le_csInf hne1 (hlb_pos zero_lt_one)
  intro u hu v hv huv
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · rw [μ.quantile_of_nonpos le_rfl]
    rcases eq_or_lt_of_le huv with rfl | hv0
    · rw [μ.quantile_of_nonpos le_rfl]
    · rcases lt_or_eq_of_le hv.2 with hv1 | rfl
      · rw [Measure.quantile_def]
        exact le_csInf ⟨M, hv.2.trans hcdf_M⟩ (hlb_pos hv0)
      · exact hq1_nonneg
  · rcases lt_or_eq_of_le hv.2 with hv1 | rfl
    · exact μ.monotoneOn_quantile ⟨hu0, huv.trans_lt hv1⟩ ⟨hu0.trans_le huv, hv1⟩ huv
    · rcases lt_or_eq_of_le huv with hu1 | rfl
      · rw [Measure.quantile_def, Measure.quantile_def]
        exact csInf_le_csInf (μ.bddBelow_setOf_le_cdf hu0) hne1 fun x hx ↦ hu1.le.trans hx
      · exact le_rfl

/-- If `μ` is a probability measure supported in `[0, M]` (`μ (Iio 0) = 0` and
`∃ M, μ (Ioi M) = 0`), then `quantileTransportMap μ σ` is monotone on all of `ℝ` for every measure
`σ` on `ℝ`. -/
theorem monotone_quantileTransportMap {μ σ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Iio 0) = 0) (hbdd : ∃ M : ℝ, μ (Ioi M) = 0) :
    Monotone (quantileTransportMap μ σ) := by
  intro s t hst
  exact monotoneOn_Icc_quantile h0 hbdd ⟨cdf_nonneg σ s, cdf_le_one σ s⟩
    ⟨cdf_nonneg σ t, cdf_le_one σ t⟩ (monotone_cdf σ hst)

/-- When the right marginal `σ` is an atomless probability measure, `μ.quantileCoupling σ` is the
pushforward of `σ` along `t ↦ (quantileTransportMap μ σ t, t)` for any measure `μ` on `ℝ`. -/
theorem quantileCoupling_eq_map_quantileTransportMap_left (μ σ : Measure ℝ)
    [IsProbabilityMeasure σ] [NullSingletonClass σ] :
    μ.quantileCoupling σ = σ.map fun t ↦ (quantileTransportMap μ σ t, t) := by
  have hIoo : volume.restrict (Ioo (0 : ℝ) 1) = volume.restrict (Icc (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  rw [Measure.quantileCoupling_def, hIoo, ← σ.cdf_map_eq_volume_restrict,
    Measure.map_map (μ.measurable_quantile.prodMk σ.measurable_quantile)
      (monotone_cdf σ).measurable]
  refine Measure.map_congr ?_
  filter_upwards [σ.quantile_cdf_ae] with t ht
  simp only [Function.comp_apply, quantileTransportMap_apply, ht, id_eq]

/-- When the left marginal `σ` is an atomless probability measure, `σ.quantileCoupling ν` is the
pushforward of `σ` along `t ↦ (t, quantileTransportMap ν σ t)` for any measure `ν` on `ℝ`. -/
theorem quantileCoupling_eq_map_quantileTransportMap_right (σ ν : Measure ℝ)
    [IsProbabilityMeasure σ] [NullSingletonClass σ] :
    σ.quantileCoupling ν = σ.map fun t ↦ (t, quantileTransportMap ν σ t) := by
  have hm : Measurable fun t : ℝ ↦ (quantileTransportMap ν σ t, t) :=
    (measurable_quantileTransportMap ν σ).prodMk measurable_id
  rw [← Measure.map_swap_quantileCoupling ν σ,
    quantileCoupling_eq_map_quantileTransportMap_left ν σ,
    Measure.map_map measurable_swap hm]
  rfl

/-- Reformulation of `quantileCoupling_eq_map_quantileTransportMap_right` in terms of
`TauCeti.graphPlan`: when `σ` is an atomless probability measure and `ν` is any measure on `ℝ`,
`σ.quantileCoupling ν = TauCeti.graphPlan (quantileTransportMap ν σ) σ`. -/
theorem quantileCoupling_eq_graphPlan_quantileTransportMap (σ ν : Measure ℝ)
    [IsProbabilityMeasure σ] [NullSingletonClass σ] :
    σ.quantileCoupling ν = TauCeti.graphPlan (quantileTransportMap ν σ) σ := by
  rw [TauCeti.graphPlan_def, quantileCoupling_eq_map_quantileTransportMap_right]

/-- Inverse-transform pushforward identity: when `σ` is an atomless probability measure and `μ` is
a probability measure on `ℝ`, `σ.map (quantileTransportMap μ σ) = μ`. -/
theorem map_quantileTransportMap (μ σ : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure σ] [NullSingletonClass σ] :
    σ.map (quantileTransportMap μ σ) = μ := by
  calc
    σ.map (quantileTransportMap μ σ)
        = (TauCeti.graphPlan (quantileTransportMap μ σ) σ).snd :=
          (TauCeti.snd_graphPlan (measurable_quantileTransportMap μ σ).aemeasurable).symm
    _ = (σ.quantileCoupling μ).snd := by
          rw [← quantileCoupling_eq_graphPlan_quantileTransportMap]
    _ = μ := (σ.isCoupling_quantileCoupling μ).snd_eq

/-- When `0 < w`, `σ` is an atomless integrable probability measure, and `ν` is an integrable
probability measure on `ℝ`, the deterministic Monge graph plan of `quantileTransportMap ν σ` is an
optimal coupling for `causalInverseDiffCost w`. -/
theorem isOptimalCoupling_graphPlan_causalInverseDiffCost {σ ν : Measure ℝ}
    [IsProbabilityMeasure σ] [IsProbabilityMeasure ν] [NullSingletonClass σ] {w : ℝ}
    (hw : 0 < w) (hσ : Integrable id σ) (hν : Integrable id ν) :
    TauCeti.IsOptimalCoupling (causalInverseDiffCost w)
      (TauCeti.graphPlan (quantileTransportMap ν σ) σ) σ ν := by
  rw [← quantileCoupling_eq_graphPlan_quantileTransportMap]
  exact isOptimalCoupling_quantileCoupling_causalInverseDiffCost hw hσ hν

/-- Under finite optimal cost and atomlessness of `σ`, the Monge graph plan
`TauCeti.graphPlan (quantileTransportMap ν σ) σ` is the unique optimal coupling of `σ` and `ν` for
`causalInverseDiffCost w` (`0 < w`). -/
theorem eq_graphPlan_of_isOptimalCoupling_causalInverseDiffCost {σ ν : Measure ℝ}
    [IsProbabilityMeasure σ] [IsProbabilityMeasure ν] [NullSingletonClass σ]
    {π : Measure (ℝ × ℝ)} {w : ℝ} (hw : 0 < w) (hσ : Integrable id σ) (hν : Integrable id ν)
    (hπ : TauCeti.IsOptimalCoupling (causalInverseDiffCost w) π σ ν)
    (hfin : ∫⁻ z, causalInverseDiffCost w z ∂π ≠ ⊤) :
    π = TauCeti.graphPlan (quantileTransportMap ν σ) σ := by
  rw [← quantileCoupling_eq_graphPlan_quantileTransportMap]
  exact eq_quantileCoupling_of_isOptimalCoupling_causalInverseDiffCost hw hσ hν hπ hfin

/-! ### 5. Non-vacuity and sharpness witnesses -/

/-- Explicit atomless uniform witness on `(0, 1)` and `(2, 3)`: the causal reciprocal-increment
transport cost at scale `w = 1` equals `1 / 2 < ⊤`, and the deterministic Monge graph plan of
`quantileTransportMap` is the unique optimal coupling. -/
theorem transportCost_causalInverseDiffCost_uniform_Ioo :
    let μ₀ : Measure ℝ := volume.restrict (Ioo 0 1)
    let ν₀ : Measure ℝ := (volume.restrict (Ioo 0 1)).map fun u : ℝ ↦ u + 2
    TauCeti.transportCost (causalInverseDiffCost 1) μ₀ ν₀ = ENNReal.ofReal (1 / 2) ∧
      TauCeti.IsOptimalCoupling (causalInverseDiffCost 1)
        (TauCeti.graphPlan (quantileTransportMap ν₀ μ₀) μ₀) μ₀ ν₀ ∧
      ∀ π : Measure (ℝ × ℝ),
        TauCeti.IsOptimalCoupling (causalInverseDiffCost 1) π μ₀ ν₀ →
          π = TauCeti.graphPlan (quantileTransportMap ν₀ μ₀) μ₀ := by
  intro μ₀ ν₀
  have hprob_μ₀ : IsProbabilityMeasure μ₀ := ⟨by simp [μ₀]⟩
  have hshift_meas : Measurable fun u : ℝ ↦ u + 2 := measurable_id.add_const 2
  have hprob_ν₀ : IsProbabilityMeasure ν₀ :=
    (Measure.isProbabilityMeasure_map_iff hshift_meas.aemeasurable).mpr hprob_μ₀
  have hint_μ₀ : Integrable id μ₀ := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) aestronglyMeasurable_id ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [id_eq, Real.norm_eq_abs, abs_of_pos hx.1]
    exact hx.2.le
  have hint_ν₀ : Integrable id ν₀ := by
    rw [integrable_map_measure aestronglyMeasurable_id hshift_meas.aemeasurable]
    exact hint_μ₀.add (integrable_const 2)
  have hq_μ₀ : μ₀.quantile =ᵐ[μ₀] id := by
    simpa [μ₀] using Measure.quantile_map_volume_Ioo_ae (f := id) (monotone_id.monotoneOn _)
  have hq_ν₀ : ν₀.quantile =ᵐ[μ₀] fun u : ℝ ↦ u + 2 :=
    Measure.quantile_map_volume_Ioo_ae ((monotone_id.add_const 2).monotoneOn _)
  have hcost_q :
      ∫⁻ z, causalInverseDiffCost 1 z ∂(μ₀.quantileCoupling ν₀) = ENNReal.ofReal (1 / 2) := by
    rw [Measure.quantileCoupling_def,
      lintegral_map (measurable_causalInverseDiffCost 1)
        (μ₀.measurable_quantile.prodMk ν₀.measurable_quantile)]
    have hae :
        (fun t : ℝ ↦ causalInverseDiffCost 1 (μ₀.quantile t, ν₀.quantile t)) =ᵐ[μ₀]
          fun _ : ℝ ↦ ENNReal.ofReal (1 / 2) := by
      filter_upwards [hq_μ₀, hq_ν₀] with t ht1 ht2
      rw [ht1, ht2, id_eq, causalInverseDiffCost_of_lt (by linarith : t < t + 2)]
      ring_nf
    change ∫⁻ t, causalInverseDiffCost 1 (μ₀.quantile t, ν₀.quantile t) ∂μ₀ = _
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  have htc : TauCeti.transportCost (causalInverseDiffCost 1) μ₀ ν₀ = ENNReal.ofReal (1 / 2) := by
    rw [transportCost_causalInverseDiffCost_eq_lintegral_quantileCoupling zero_lt_one
      hint_μ₀ hint_ν₀, hcost_q]
  refine ⟨htc, isOptimalCoupling_graphPlan_causalInverseDiffCost zero_lt_one hint_μ₀ hint_ν₀,
    fun π hπ ↦ eq_graphPlan_of_isOptimalCoupling_causalInverseDiffCost zero_lt_one hint_μ₀ hint_ν₀
      hπ ?_⟩
  rw [hπ.lintegral_eq, htc]
  exact ENNReal.ofReal_ne_top

private lemma integrable_id_dirac (c : ℝ) : Integrable id (Measure.dirac c) :=
  integrable_dirac (by simp : ‖id c‖ₑ < ⊤)

private lemma isProbabilityMeasure_half_dirac_add_dirac (a b : ℝ) :
    IsProbabilityMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b) :=
  ⟨by simp [Measure.dirac_apply' _ MeasurableSet.univ, ENNReal.inv_two_add_inv_two]⟩

private lemma integrable_id_half_dirac_add_dirac (a b : ℝ) :
    Integrable id ((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b) := by
  have hhalf : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  exact ((integrable_id_dirac a).smul_measure hhalf).add_measure
    ((integrable_id_dirac b).smul_measure hhalf)

/-- Sharpness of `[NullSingletonClass σ]`: when `σ = Measure.dirac 0` has an atom and `ν` is the
symmetric two-point law `1/2 • dirac 1 + 1/2 • dirac 2`, `σ.quantileCoupling ν` is a finite-cost
optimal coupling for `causalInverseDiffCost 1`, yet no map `T : ℝ → ℝ` realizes it as
`TauCeti.graphPlan T σ`. -/
theorem not_exists_graphPlan_quantileCoupling_dirac_twoPoint :
    let σ : Measure ℝ := Measure.dirac 0
    let ν : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2
    IsProbabilityMeasure ν ∧
      TauCeti.IsOptimalCoupling (causalInverseDiffCost 1) (σ.quantileCoupling ν) σ ν ∧
      ∫⁻ z, causalInverseDiffCost 1 z ∂(σ.quantileCoupling ν) ≠ ⊤ ∧
      ¬ ∃ T : ℝ → ℝ, σ.quantileCoupling ν = TauCeti.graphPlan T σ := by
  intro σ ν
  have hprob_ν : IsProbabilityMeasure ν := isProbabilityMeasure_half_dirac_add_dirac 1 2
  have hint_σ : Integrable id σ := integrable_id_dirac 0
  have hint_ν : Integrable id ν := integrable_id_half_dirac_add_dirac 1 2
  have hopt : TauCeti.IsOptimalCoupling (causalInverseDiffCost 1) (σ.quantileCoupling ν) σ ν :=
    isOptimalCoupling_quantileCoupling_causalInverseDiffCost zero_lt_one hint_σ hint_ν
  have hfin : ∫⁻ z, causalInverseDiffCost 1 z ∂(σ.quantileCoupling ν) ≠ ⊤ := by
    have heq := (σ.isCoupling_quantileCoupling ν).eq_map_prodMk
    have hm0 : Measurable (Prod.mk (0 : ℝ) : ℝ → ℝ × ℝ) := measurable_const.prodMk measurable_id
    rw [heq, lintegral_map (measurable_causalInverseDiffCost 1) hm0]
    simp [ν, lintegral_add_measure, lintegral_smul_measure, ENNReal.mul_ne_top]
  refine ⟨hprob_ν, hopt, hfin, ?_⟩
  rintro ⟨T, hT⟩
  have hgraph_eq : TauCeti.graphPlan T σ = Measure.dirac (0, T 0) := by
    rw [TauCeti.graphPlan_def]
    have hae : (fun x : ℝ ↦ (x, T x)) =ᵐ[σ] fun _ : ℝ ↦ (0, T 0) := by
      change ∀ᵐ x ∂(Measure.dirac (0 : ℝ)), (x, T x) = (0, T 0)
      have hmeas0 : MeasurableSet {x : ℝ | (x, T x) = (0, T 0)} := by
        have hset : {x : ℝ | (x, T x) = (0, T 0)} = {(0 : ℝ)} := by
          ext x
          exact ⟨fun h ↦ (Prod.mk.inj h).1, fun h ↦ by rw [mem_singleton_iff.mp h]; rfl⟩
        rw [hset]
        exact measurableSet_singleton 0
      exact (ae_dirac_iff hmeas0).mpr rfl
    rw [Measure.map_congr hae, Measure.map_const]
    simp [σ]
  have heval := congrArg (fun m : Measure (ℝ × ℝ) ↦ m (univ ×ˢ ({1} : Set ℝ)))
    (hT.trans hgraph_eq)
  rw [(σ.isCoupling_quantileCoupling ν).measure_univ_prod (measurableSet_singleton 1),
    Measure.dirac_apply' _ (MeasurableSet.univ.prod (measurableSet_singleton 1))] at heval
  have hν1 : ν {1} = 1 / 2 := by simp [ν]
  rw [hν1] at heval
  by_cases h1 : T 0 = 1
  · simp [h1] at heval
  · simp [h1] at heval

/-- Sharpness of the finite-cost hypothesis in
`eq_quantileCoupling_of_isOptimalCoupling_causalInverseDiffCost`: for the two-point law
`μ = 1/2 • dirac 0 + 1/2 • dirac 1`, the independent coupling `μ.prod μ` is an optimal coupling
of `μ` and `μ` for `causalInverseDiffCost 1` (at cost `⊤`), yet
`μ.prod μ ≠ μ.quantileCoupling μ`. -/
theorem exists_ne_quantileCoupling_isOptimalCoupling_top :
    let μ : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
    IsProbabilityMeasure μ ∧ Integrable id μ ∧
      TauCeti.IsOptimalCoupling (causalInverseDiffCost 1) (μ.prod μ) μ μ ∧
      μ.prod μ ≠ μ.quantileCoupling μ := by
  intro μ
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_half_dirac_add_dirac 0 1
  have hint : Integrable id μ := integrable_id_half_dirac_add_dirac 0 1
  have hq_top : ∫⁻ z, causalInverseDiffCost 1 z ∂(μ.quantileCoupling μ) = ⊤ := by
    rw [Measure.quantileCoupling_def,
      lintegral_map (measurable_causalInverseDiffCost 1)
        (μ.measurable_quantile.prodMk μ.measurable_quantile)]
    have hconst :
        (fun t : ℝ ↦ causalInverseDiffCost 1 (μ.quantile t, μ.quantile t)) = fun _ ↦ ⊤ := by
      ext t
      exact causalInverseDiffCost_of_le le_rfl
    rw [hconst, lintegral_const]
    simp
  have hopt_prod : TauCeti.IsOptimalCoupling (causalInverseDiffCost 1) (μ.prod μ) μ μ := by
    refine TauCeti.isOptimalCoupling_iff.mpr ⟨TauCeti.isCoupling_prod μ μ, fun σ hσ ↦ ?_⟩
    have hle := lintegral_causalInverseDiffCost_quantileCoupling_le zero_lt_one hσ hint hint
    rw [hq_top, top_le_iff] at hle
    rw [hle]
    exact le_top
  refine ⟨hprob, hint, hopt_prod, fun heq ↦ ?_⟩
  have hval := congrArg (fun m : Measure (ℝ × ℝ) ↦ m (Iic 0 ×ˢ Ioi 0)) heq
  rw [Measure.quantileCoupling_Iic_prod_Ioi, sub_self, ENNReal.ofReal_zero,
    Measure.prod_prod] at hval
  have hμ_iic : μ (Iic 0) = 1 / 2 := by
    simp [μ, Measure.dirac_apply' _ measurableSet_Iic]
  have hμ_ioi : μ (Ioi 0) = 1 / 2 := by
    simp [μ, Measure.dirac_apply' _ measurableSet_Ioi]
  rw [hμ_iic, hμ_ioi] at hval
  norm_num at hval

end MeasureTheory
