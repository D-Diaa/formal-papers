/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Bregman–Wasserstein Divergences

Defines `MeasureTheory.bregmanWassersteinEDiv` and `MeasureTheory.bregmanWassersteinDiv` via
`TauCeti.transportCost` of `(x, y) ↦ ENNReal.ofReal (bregmanDivergence φ x y)`, proves their basic
API, identifies `‖·‖ ^ 2` with `W₂²` and bounds diagonal quadratics by `W₂²`, proves 1D
comonotonic optimality of `Measure.quantileCoupling` for convex differentiable potentials, derives
first-argument quantile convexity and strict-convexity separation, and records `Real.exp` witnesses.

## Main declarations

- **Definitions & API**: `bregmanWassersteinEDiv`, `bregmanWassersteinDiv`, coupling bounds,
  self-vanishing, scaling, monotonicity, pushforward bounds, and Dirac evaluations.
- **Quadratic bridges**: `bregmanDivergence_norm_sq`,
  `bregmanWassersteinEDiv_norm_sq_eq_wassersteinEDist_sq`, `hasFDerivAt_weighted_sq`,
  `bregmanDivergence_weighted_sq`, and Mahalanobis bounds with `TauCeti.wassersteinEDist 2`.
- **1D comonotonic optimality**: `isOptimalCoupling_bregman_quantileCoupling`,
  `bregmanWassersteinEDiv_real_eq_lintegral_quantile`, `bregmanWassersteinDiv_eq_integral_quantile`.
- **Convexity, uniqueness & witnesses**: `convexOn_bregmanDivergence_left`,
  `convexOn_integral_bregmanDivergence_quantile`, `bregmanWassersteinEDiv_real_eq_zero_iff`,
  `bregmanWassersteinDiv_real_eq_zero_iff`, and `Real.exp` Dirac witnesses.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

/-! ### 1. Definitions and Basic Transport-Cost API -/

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Extended Bregman–Wasserstein divergence from `μ` to `ν` induced by `φ : E → ℝ`, defined as
`TauCeti.transportCost` for `(x, y) ↦ ENNReal.ofReal (bregmanDivergence φ x y)`. -/
noncomputable def bregmanWassersteinEDiv (φ : E → ℝ) (μ ν : Measure E) : ℝ≥0∞ :=
  TauCeti.transportCost (fun z : E × E ↦ ENNReal.ofReal (bregmanDivergence φ z.1 z.2)) μ ν

/-- Definitional unfolding of `MeasureTheory.bregmanWassersteinEDiv`. -/
theorem bregmanWassersteinEDiv_def (φ : E → ℝ) (μ ν : Measure E) :
    bregmanWassersteinEDiv φ μ ν =
      TauCeti.transportCost (fun z : E × E ↦ ENNReal.ofReal (bregmanDivergence φ z.1 z.2)) μ ν :=
  (rfl)

/-- Real-valued Bregman–Wasserstein divergence `(bregmanWassersteinEDiv φ μ ν).toReal`. -/
noncomputable def bregmanWassersteinDiv (φ : E → ℝ) (μ ν : Measure E) : ℝ :=
  (bregmanWassersteinEDiv φ μ ν).toReal

/-- Definitional unfolding of `MeasureTheory.bregmanWassersteinDiv`. -/
theorem bregmanWassersteinDiv_def (φ : E → ℝ) (μ ν : Measure E) :
    bregmanWassersteinDiv φ μ ν = (bregmanWassersteinEDiv φ μ ν).toReal := (rfl)

/-- Every coupling of `μ` and `ν` bounds `bregmanWassersteinEDiv` from above. -/
theorem bregmanWassersteinEDiv_le {φ : E → ℝ} {μ ν : Measure E} {π : Measure (E × E)}
    (hπ : TauCeti.IsCoupling π μ ν) :
    bregmanWassersteinEDiv φ μ ν ≤ ∫⁻ z, ENNReal.ofReal (bregmanDivergence φ z.1 z.2) ∂π :=
  TauCeti.transportCost_le_lintegral hπ _

/-- A lower bound valid on every coupling of `μ` and `ν` bounds `bregmanWassersteinEDiv`. -/
theorem le_bregmanWassersteinEDiv {φ : E → ℝ} {μ ν : Measure E} {a : ℝ≥0∞}
    (h : ∀ π, TauCeti.IsCoupling π μ ν →
      a ≤ ∫⁻ z, ENNReal.ofReal (bregmanDivergence φ z.1 z.2) ∂π) :
    a ≤ bregmanWassersteinEDiv φ μ ν := TauCeti.le_transportCost h

/-- The extended Bregman–Wasserstein divergence from a measure to itself vanishes. -/
@[simp]
theorem bregmanWassersteinEDiv_self (φ : E → ℝ) (μ : Measure E) :
    bregmanWassersteinEDiv φ μ μ = 0 :=
  nonpos_iff_eq_zero.mp <|
    (TauCeti.transportCost_le_lintegral_of_hasLaw ProbabilityTheory.HasLaw.id _).trans_eq (by simp)

/-- Positive scaling of the potential scales `bregmanWassersteinEDiv` unconditionally. -/
theorem bregmanWassersteinEDiv_const_mul_pos {c : ℝ} (hc : 0 < c) (φ : E → ℝ) (μ ν : Measure E) :
    bregmanWassersteinEDiv (fun z ↦ c * φ z) μ ν =
      ENNReal.ofReal c * bregmanWassersteinEDiv φ μ ν := by
  simp_rw [bregmanWassersteinEDiv_def, bregmanDivergence_const_mul, ENNReal.ofReal_mul hc.le]
  exact TauCeti.transportCost_const_mul (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top

/-- Nonnegative scaling of the potential scales `bregmanWassersteinEDiv` when a coupling exists. -/
theorem bregmanWassersteinEDiv_const_mul {c : ℝ} (hc : 0 ≤ c) {μ ν : Measure E}
    (h : ∃ π, TauCeti.IsCoupling π μ ν) (φ : E → ℝ) :
    bregmanWassersteinEDiv (fun z ↦ c * φ z) μ ν =
      ENNReal.ofReal c * bregmanWassersteinEDiv φ μ ν := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp_rw [bregmanWassersteinEDiv_def, bregmanDivergence_const_mul, zero_mul, ENNReal.ofReal_zero]
    rw [TauCeti.transportCost_zero h, zero_mul]
  · exact bregmanWassersteinEDiv_const_mul_pos hc_pos φ μ ν

/-- Pointwise dominance of Bregman divergences gives monotonicity of `bregmanWassersteinEDiv`. -/
theorem bregmanWassersteinEDiv_mono {φ₁ φ₂ : E → ℝ} {μ ν : Measure E}
    (h : ∀ x y : E, bregmanDivergence φ₁ x y ≤ bregmanDivergence φ₂ x y) :
    bregmanWassersteinEDiv φ₁ μ ν ≤ bregmanWassersteinEDiv φ₂ μ ν :=
  TauCeti.transportCost_mono fun z ↦ ENNReal.ofReal_le_ofReal (h z.1 z.2)

/-- Transport-map upper bound for `bregmanWassersteinEDiv` against any target law `T`. -/
theorem bregmanWassersteinEDiv_le_lintegral_of_hasLaw {φ : E → ℝ} {μ ν : Measure E} {T : E → E}
    (hT : ProbabilityTheory.HasLaw T ν μ) :
    bregmanWassersteinEDiv φ μ ν ≤ ∫⁻ x, ENNReal.ofReal (bregmanDivergence φ x (T x)) ∂μ :=
  TauCeti.transportCost_le_lintegral_of_hasLaw hT _

/-- Pushforward upper bound for `bregmanWassersteinEDiv` from `μ` to `μ.map T`. -/
theorem bregmanWassersteinEDiv_map_le_lintegral {φ : E → ℝ} {μ : Measure E} {T : E → E}
    (hT : AEMeasurable T μ) :
    bregmanWassersteinEDiv φ μ (μ.map T) ≤ ∫⁻ x, ENNReal.ofReal (bregmanDivergence φ x (T x)) ∂μ :=
  bregmanWassersteinEDiv_le_lintegral_of_hasLaw ⟨hT, rfl⟩

/-- The real-valued Bregman–Wasserstein divergence is always nonnegative. -/
theorem bregmanWassersteinDiv_nonneg (φ : E → ℝ) (μ ν : Measure E) :
    0 ≤ bregmanWassersteinDiv φ μ ν := ENNReal.toReal_nonneg

/-- When `bregmanWassersteinEDiv` is finite, `ENNReal.ofReal` recovers it from the real value. -/
theorem ofReal_bregmanWassersteinDiv_eq {φ : E → ℝ} {μ ν : Measure E}
    (h : bregmanWassersteinEDiv φ μ ν ≠ ⊤) :
    ENNReal.ofReal (bregmanWassersteinDiv φ μ ν) = bregmanWassersteinEDiv φ μ ν :=
  ENNReal.ofReal_toReal h

/-- The real-valued Bregman–Wasserstein divergence from a measure to itself vanishes. -/
@[simp]
theorem bregmanWassersteinDiv_self (φ : E → ℝ) (μ : Measure E) :
    bregmanWassersteinDiv φ μ μ = 0 := by simp [bregmanWassersteinDiv_def]

/-- Equal measures have zero real-valued Bregman–Wasserstein divergence. -/
theorem bregmanWassersteinDiv_eq_zero_of_eq (φ : E → ℝ) {μ ν : Measure E} (h : μ = ν) :
    bregmanWassersteinDiv φ μ ν = 0 := by subst h; simp

/-- Between two Dirac measures on a space with measurable singletons, `bregmanWassersteinEDiv`
equals `ENNReal.ofReal (bregmanDivergence φ x y)`. -/
@[simp]
theorem bregmanWassersteinEDiv_dirac_dirac [MeasurableSingletonClass E] (φ : E → ℝ) (x y : E) :
    bregmanWassersteinEDiv φ (Measure.dirac x) (Measure.dirac y) =
      ENNReal.ofReal (bregmanDivergence φ x y) :=
  le_antisymm
    ((bregmanWassersteinEDiv_le (TauCeti.isCoupling_dirac_dirac x y)).trans_eq
      (lintegral_dirac (x, y) _))
    (le_bregmanWassersteinEDiv fun _ hπ ↦ by rw [hπ.eq_dirac, lintegral_dirac])

/-- Between Dirac measures with `0 ≤ bregmanDivergence φ x y`, `bregmanWassersteinDiv` equals
`bregmanDivergence φ x y`. -/
theorem bregmanWassersteinDiv_dirac_dirac [MeasurableSingletonClass E] {φ : E → ℝ} {x y : E}
    (h : 0 ≤ bregmanDivergence φ x y) :
    bregmanWassersteinDiv φ (Measure.dirac x) (Measure.dirac y) = bregmanDivergence φ x y := by
  rw [bregmanWassersteinDiv_def, bregmanWassersteinEDiv_dirac_dirac, ENNReal.toReal_ofReal h]

end Basic

/-! ### 2. Squared-Norm Bridge and Diagonal Quadratic Bounds -/

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- On any real inner product space, `bregmanDivergence (fun x ↦ ‖x‖ ^ 2) x y = ‖x - y‖ ^ 2`. -/
@[simp]
theorem bregmanDivergence_norm_sq (x y : H) :
    bregmanDivergence (fun z : H ↦ ‖z‖ ^ 2) x y = ‖x - y‖ ^ 2 := by
  rw [show (fun z : H ↦ ‖z‖ ^ 2) = fun z : H ↦ 2 * ((1 / 2 : ℝ) * ‖z‖ ^ 2) by ext; ring,
    bregmanDivergence_const_mul, bregmanDivergence_half_norm_sq]; ring

/-- Under joint measurability of `edist`, `bregmanWassersteinEDiv` for `‖·‖ ^ 2` equals `W₂²`. -/
theorem bregmanWassersteinEDiv_norm_sq_eq_wassersteinEDist_sq [MeasurableSpace H]
    (hd : Measurable fun z : H × H ↦ edist z.1 z.2) (μ ν : Measure H) :
    bregmanWassersteinEDiv (fun x : H ↦ ‖x‖ ^ 2) μ ν = TauCeti.wassersteinEDist 2 μ ν ^ 2 := by
  have hbr := TauCeti.wassersteinEDist_rpow_eq_transportCost hd two_ne_zero ENNReal.ofNat_ne_top μ ν
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hbr
  rw [hbr, bregmanWassersteinEDiv_def]; congr 1; funext z
  rw [bregmanDivergence_norm_sq, ← dist_eq_norm, edist_dist, ENNReal.ofReal_pow dist_nonneg]

end InnerProduct

section DiagonalQuadratic

variable {ι : Type*} [Fintype ι]

/-- Fréchet derivative of `x ↦ ∑ i, q i * (x i) ^ 2` on `EuclideanSpace ℝ ι`. -/
theorem hasFDerivAt_weighted_sq (q : ι → ℝ) (y : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun x : EuclideanSpace ℝ ι ↦ ∑ i, q i * (x i) ^ 2)
      (∑ i, (2 * q i * y i) • (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ ι))) y := by
  refine (HasFDerivAt.fun_sum fun i _ ↦ (((EuclideanSpace.proj i :
    StrongDual ℝ (EuclideanSpace ℝ ι)).hasFDerivAt.pow 2).const_mul (q i))).congr_fderiv ?_
  ext v
  simp only [PiLp.proj_apply, Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat,
    _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Bregman divergence of `x ↦ ∑ i, q i * (x i) ^ 2` on `EuclideanSpace ℝ ι`. -/
theorem bregmanDivergence_weighted_sq (q : ι → ℝ) (x y : EuclideanSpace ℝ ι) :
    bregmanDivergence (fun z : EuclideanSpace ℝ ι ↦ ∑ i, q i * (z i) ^ 2) x y =
      ∑ i, q i * (x i - y i) ^ 2 := by
  rw [(hasFDerivAt_weighted_sq q y).bregmanDivergence_eq]
  simp only [_root_.sum_apply, _root_.smul_apply, EuclideanSpace.coe_proj, PiLp.sub_apply,
    smul_eq_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Lower Mahalanobis comparison for diagonal quadratic potentials on `EuclideanSpace ℝ ι`. -/
theorem mul_wassersteinEDist_sq_le_bregmanWassersteinEDiv_weighted_sq
    {q : ι → ℝ} {q_min : ℝ} (hqmin : 0 ≤ q_min) (hq : ∀ i, q_min ≤ q i)
    (μ ν : Measure (EuclideanSpace ℝ ι)) :
    ENNReal.ofReal q_min * TauCeti.wassersteinEDist 2 μ ν ^ 2 ≤
      bregmanWassersteinEDiv (fun x : EuclideanSpace ℝ ι ↦ ∑ i, q i * (x i) ^ 2) μ ν := by
  rcases hqmin.eq_or_lt with rfl | hqmin_pos
  · simp
  · rw [← bregmanWassersteinEDiv_norm_sq_eq_wassersteinEDist_sq measurable_edist,
      ← bregmanWassersteinEDiv_const_mul_pos hqmin_pos]
    refine bregmanWassersteinEDiv_mono fun x y ↦ ?_
    rw [bregmanDivergence_const_mul, bregmanDivergence_norm_sq, bregmanDivergence_weighted_sq,
      EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hq i) (sq_nonneg _)

/-- Upper Mahalanobis comparison for diagonal quadratic potentials under `0 < q_max`. -/
theorem bregmanWassersteinEDiv_weighted_sq_le_mul_wassersteinEDist_sq_of_pos
    {q : ι → ℝ} {q_max : ℝ} (hqmax : 0 < q_max) (hq : ∀ i, q i ≤ q_max)
    (μ ν : Measure (EuclideanSpace ℝ ι)) :
    bregmanWassersteinEDiv (fun x : EuclideanSpace ℝ ι ↦ ∑ i, q i * (x i) ^ 2) μ ν ≤
      ENNReal.ofReal q_max * TauCeti.wassersteinEDist 2 μ ν ^ 2 := by
  rw [← bregmanWassersteinEDiv_norm_sq_eq_wassersteinEDist_sq measurable_edist,
    ← bregmanWassersteinEDiv_const_mul_pos hqmax]
  refine bregmanWassersteinEDiv_mono fun x y ↦ ?_
  rw [bregmanDivergence_const_mul, bregmanDivergence_norm_sq, bregmanDivergence_weighted_sq,
    EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hq i) (sq_nonneg _)

/-- Two-sided Mahalanobis sandwich for diagonal quadratic potentials between feasible measures. -/
theorem bregmanWassersteinEDiv_weighted_sq_between
    {q : ι → ℝ} {q_min q_max : ℝ} (hqmin : 0 ≤ q_min) (hq : ∀ i, q_min ≤ q i ∧ q i ≤ q_max)
    {μ ν : Measure (EuclideanSpace ℝ ι)} (hfeas : ∃ π, TauCeti.IsCoupling π μ ν) :
    ENNReal.ofReal q_min * TauCeti.wassersteinEDist 2 μ ν ^ 2 ≤
        bregmanWassersteinEDiv (fun x : EuclideanSpace ℝ ι ↦ ∑ i, q i * (x i) ^ 2) μ ν ∧
      bregmanWassersteinEDiv (fun x : EuclideanSpace ℝ ι ↦ ∑ i, q i * (x i) ^ 2) μ ν ≤
        ENNReal.ofReal q_max * TauCeti.wassersteinEDist 2 μ ν ^ 2 := by
  refine ⟨mul_wassersteinEDist_sq_le_bregmanWassersteinEDiv_weighted_sq hqmin
    (fun i ↦ (hq i).1) μ ν, ?_⟩
  by_cases hpos : 0 < q_max
  · exact bregmanWassersteinEDiv_weighted_sq_le_mul_wassersteinEDist_sq_of_pos hpos
      (fun i ↦ (hq i).2) μ ν
  · have hq0 : ∀ i, q i = 0 := fun i ↦
      le_antisymm ((hq i).2.trans (not_lt.mp hpos)) (hqmin.trans (hq i).1)
    simp_rw [ENNReal.ofReal_of_nonpos (not_lt.mp hpos), zero_mul, bregmanWassersteinEDiv_def,
      bregmanDivergence_weighted_sq, hq0, zero_mul, Finset.sum_const_zero, ENNReal.ofReal_zero]
    exact (TauCeti.transportCost_zero hfeas).le

end DiagonalQuadratic

/-! ### 3. One-Dimensional Comonotonic Optimality -/

section OneDimComonotonic

private lemma monotone_deriv_of_convexOn_univ {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ)
    (hφd : Differentiable ℝ φ) : Monotone (deriv φ) :=
  monotoneOn_univ.mp (hφ.monotoneOn_deriv fun x _ ↦ hφd x)

private lemma bregmanDivergence_real_eq_deriv {φ : ℝ → ℝ} (hφd : Differentiable ℝ φ) (x y : ℝ) :
    bregmanDivergence φ x y = φ x - φ y - deriv φ y * (x - y) := by
  simpa [mul_comm] using ((hφd y).hasDerivAt.hasFDerivAt).bregmanDivergence_eq x

private lemma bregmanDivergence_real_eq_intervalIntegral {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ)
    (hφd : Differentiable ℝ φ) (x y : ℝ) :
    bregmanDivergence φ x y = ∫ t in y..x, (deriv φ t - deriv φ y) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ by
      simpa only [mul_one] using (hφd t).hasDerivAt.fun_sub ((hasDerivAt_id' t).const_mul _))
    ((monotone_deriv_of_convexOn_univ hφ hφd).intervalIntegrable.sub intervalIntegrable_const),
    bregmanDivergence_real_eq_deriv hφd]; ring

private lemma measurable_ofReal_bregmanDivergence_real {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ)
    (hφd : Differentiable ℝ φ) :
    Measurable fun z : ℝ × ℝ ↦ ENNReal.ofReal (bregmanDivergence φ z.1 z.2) := by
  simp_rw [bregmanDivergence_real_eq_deriv hφd]
  exact ENNReal.measurable_ofReal.comp (((hφd.continuous.measurable.comp measurable_fst).sub
    (hφd.continuous.measurable.comp measurable_snd)).sub (((monotone_deriv_of_convexOn_univ hφ
      hφd).measurable.comp measurable_snd).mul (measurable_fst.sub measurable_snd)))

private noncomputable def bregSlice₁ (d : ℝ → ℝ) (z p : ℝ × ℝ) : ℝ≥0∞ :=
  if (p.2 ≤ z.1 ∧ d z.2 < p.1) ∧ p.1 ≤ d p.2 then 1 else 0

private noncomputable def bregSlice₂ (d : ℝ → ℝ) (z p : ℝ × ℝ) : ℝ≥0∞ :=
  if (z.1 ≤ p.2 ∧ p.1 ≤ d z.2) ∧ d p.2 < p.1 then 1 else 0

private lemma measurable_bregSlice₁ {d : ℝ → ℝ} (hd : Measurable d) :
    Measurable (Function.uncurry (bregSlice₁ d)) :=
  Measurable.ite (((measurableSet_le measurable_snd.snd measurable_fst.fst).inter
    (measurableSet_lt (hd.comp measurable_fst.snd) measurable_snd.fst)).inter
    (measurableSet_le measurable_snd.fst (hd.comp measurable_snd.snd)))
    measurable_const measurable_const

private lemma measurable_bregSlice₂ {d : ℝ → ℝ} (hd : Measurable d) :
    Measurable (Function.uncurry (bregSlice₂ d)) :=
  Measurable.ite (((measurableSet_le measurable_fst.fst measurable_snd.snd).inter
    (measurableSet_le measurable_snd.fst (hd.comp measurable_fst.snd))).inter
    (measurableSet_lt (hd.comp measurable_snd.snd) measurable_snd.fst))
    measurable_const measurable_const

private lemma lintegral_ite_Ioc (a b : ℝ) :
    (∫⁻ s : ℝ, if a < s ∧ s ≤ b then (1 : ℝ≥0∞) else 0) = ENNReal.ofReal (b - a) := by
  by_cases hab : a < b
  · rw [show (fun s : ℝ ↦ if a < s ∧ s ≤ b then (1 : ℝ≥0∞) else 0) = (Ioc a b).indicator 1 from
      funext fun s ↦ by simp [Set.indicator_apply], lintegral_indicator_one measurableSet_Ioc,
      Real.volume_Ioc]
  · rw [show (fun s : ℝ ↦ if a < s ∧ s ≤ b then (1 : ℝ≥0∞) else 0) = fun _ ↦ 0 from
      funext fun s ↦ ite_eq_right_iff.mpr fun ⟨h₁, h₂⟩ ↦ absurd (h₁.trans_le h₂) hab,
      lintegral_zero, ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (not_lt.mp hab))]

private lemma ofReal_bregmanDivergence_eq_lintegral_prod {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ)
    (hφd : Differentiable ℝ φ) (x y : ℝ) :
    ENNReal.ofReal (bregmanDivergence φ x y) =
      (∫⁻ p : ℝ × ℝ, bregSlice₁ (deriv φ) (x, y) p) +
        (∫⁻ p : ℝ × ℝ, bregSlice₂ (deriv φ) (x, y) p) := by
  have hmono := monotone_deriv_of_convexOn_univ hφ hφd
  have hF₁ : Measurable (bregSlice₁ (deriv φ) (x, y)) :=
    (measurable_bregSlice₁ hmono.measurable).comp (measurable_const.prodMk measurable_id)
  have hF₂ : Measurable (bregSlice₂ (deriv φ) (x, y)) :=
    (measurable_bregSlice₂ hmono.measurable).comp (measurable_const.prodMk measurable_id)
  rw [Measure.volume_eq_prod ℝ ℝ, lintegral_prod_symm' _ hF₁, lintegral_prod_symm' _ hF₂]
  rcases le_or_gt y x with hyx | hxy
  · have hF₂_zero : ∀ t s : ℝ, bregSlice₂ (deriv φ) (x, y) (s, t) = 0 := fun t s ↦
      ite_eq_right_iff.mpr fun h ↦ by linarith [hmono (hyx.trans h.1.1), h.1.2, h.2]
    have hinner₁ (t : ℝ) : (∫⁻ s : ℝ, bregSlice₁ (deriv φ) (x, y) (s, t)) =
        (Ioc y x).indicator (fun r ↦ ENNReal.ofReal (deriv φ r - deriv φ y)) t := by
      by_cases htx : t ≤ x
      · rw [show (fun s : ℝ ↦ bregSlice₁ (deriv φ) (x, y) (s, t)) = fun s ↦
            if deriv φ y < s ∧ s ≤ deriv φ t then (1 : ℝ≥0∞) else 0 from
            funext fun s ↦ by simp [bregSlice₁, htx], lintegral_ite_Ioc]
        by_cases hty : y < t
        · simp [hty, htx]
        · simp [hty, hmono (not_lt.mp hty)]
      · simp [bregSlice₁, htx]
    simp_rw [hF₂_zero, lintegral_zero, add_zero, hinner₁]
    rw [lintegral_indicator measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hyx).mp
        (hmono.intervalIntegrable.sub (intervalIntegrable_const (μ := volume))))
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦ sub_nonneg.mpr (hmono ht.1.le)),
      ← intervalIntegral.integral_of_le hyx, bregmanDivergence_real_eq_intervalIntegral hφ hφd]
  · have hF₁_zero : ∀ t s : ℝ, bregSlice₁ (deriv φ) (x, y) (s, t) = 0 := fun t s ↦
      ite_eq_right_iff.mpr fun h ↦ by linarith [hmono (h.1.1.trans hxy.le), h.1.2, h.2]
    have hinner₂ (t : ℝ) : (∫⁻ s : ℝ, bregSlice₂ (deriv φ) (x, y) (s, t)) =
        (Icc x y).indicator (fun r ↦ ENNReal.ofReal (deriv φ y - deriv φ r)) t := by
      by_cases hxt : x ≤ t
      · rw [show (fun s : ℝ ↦ bregSlice₂ (deriv φ) (x, y) (s, t)) = fun s ↦
            if deriv φ t < s ∧ s ≤ deriv φ y then (1 : ℝ≥0∞) else 0 from
            funext fun s ↦ by simp only [bregSlice₂, hxt, true_and, and_comm], lintegral_ite_Ioc]
        by_cases hty : t ≤ y
        · simp [hxt, hty]
        · simp [hty, hmono (not_le.mp hty).le]
      · simp [bregSlice₂, hxt]
    simp_rw [hF₁_zero, lintegral_zero, zero_add, hinner₂]
    rw [lintegral_congr_ae (indicator_ae_eq_of_ae_eq_set Ioc_ae_eq_Icc.symm),
      lintegral_indicator measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxy.le).mp
        ((intervalIntegrable_const (μ := volume)).sub hmono.intervalIntegrable))
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦ sub_nonneg.mpr (hmono ht.2)),
      ← intervalIntegral.integral_of_le hxy.le, bregmanDivergence_real_eq_intervalIntegral hφ hφd,
      intervalIntegral.integral_symm x y, ← intervalIntegral.integral_neg]
    simp_rw [neg_sub]

private lemma volume_inter_upward_downward_Ioo {U L : Set ℝ}
    (hLm : MeasurableSet L) (hU_sub : U ⊆ Ioo 0 1) (hL_sub : L ⊆ Ioo 0 1)
    (hU : ∀ ⦃u v : ℝ⦄, u ∈ U → v ∈ Ioo 0 1 → u ≤ v → v ∈ U)
    (hL : ∀ ⦃u v : ℝ⦄, v ∈ L → u ∈ Ioo 0 1 → u ≤ v → u ∈ L) :
    volume (U ∩ L) = volume L - (1 - volume U) := by
  have hvol1 : volume (Ioo (0 : ℝ) 1) = 1 := by simp
  have hU_le : volume U ≤ 1 := (measure_mono hU_sub).trans_eq hvol1
  have hU_ne : volume U ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hU_le
  by_cases hcov : U ∪ L = Ioo 0 1
  · have hinc := measure_union_add_inter₀ (μ := volume) U hLm.nullMeasurableSet
    rw [hcov, hvol1] at hinc
    have h1 : volume (U ∩ L) + (1 - volume U) = volume L := (ENNReal.add_left_inj hU_ne).mp <| by
      rw [add_assoc, tsub_add_cancel_of_le hU_le, add_comm (volume (U ∩ L)) 1, hinc, add_comm]
    rw [← h1, ENNReal.add_sub_cancel_right (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)]
  · obtain ⟨w, hw, hw_not⟩ :=
      exists_of_ssubset (ssubset_iff_subset_ne.mpr ⟨union_subset hU_sub hL_sub, hcov⟩)
    have hdisj : Disjoint U L := Set.disjoint_left.mpr fun x hxU hxL ↦
      lt_asymm (lt_of_not_ge fun h ↦ hw_not (Or.inl (hU hxU hw h)))
        (lt_of_not_ge fun h ↦ hw_not (Or.inr (hL hxL hw h)))
    have hsum : volume U + volume L ≤ 1 := by
      rw [← measure_union hdisj hLm, ← hvol1]; exact measure_mono (union_subset hU_sub hL_sub)
    rw [hdisj.inter_eq, measure_empty]
    exact (tsub_eq_zero_of_le
      (ENNReal.le_sub_of_add_le_left hU_ne (add_comm (volume U) (volume L) ▸ hsum))).symm

private lemma frechet_hoeffding_prod_bound {μ ν : Measure ℝ} {π : Measure (ℝ × ℝ)}
    (hπ : TauCeti.IsCoupling π μ ν) {B A : Set ℝ} (hB : MeasurableSet B) (hA : MeasurableSet A) :
    ν A - μ Bᶜ ≤ π (B ×ˢ A) := by
  rw [tsub_le_iff_right, ← hπ.measure_univ_prod hA, ← hπ.measure_prod_univ hB.compl]
  refine (measure_mono fun z hz ↦ ?_).trans (measure_union_le _ _)
  simp only [mem_prod, mem_univ, true_and, mem_union, mem_compl_iff, and_true] at hz ⊢
  exact (em (z.1 ∈ B)).imp (fun h ↦ ⟨h, hz⟩) id

private lemma volume_Ioo_inter_preimage_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {S : Set ℝ} (hS : MeasurableSet S) : volume (Ioo (0 : ℝ) 1 ∩ μ.quantile ⁻¹' S) = μ S := by
  conv_rhs => rw [← μ.map_quantile_volume_Ioo]
  rw [Measure.map_apply (Measure.measurable_quantile μ) hS,
    Measure.restrict_apply (hS.preimage (Measure.measurable_quantile μ)), inter_comm]

private lemma quantileCoupling_prod_le_up_down {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {π : Measure (ℝ × ℝ)} (hπ : TauCeti.IsCoupling π μ ν)
    {B A : Set ℝ} (hB : MeasurableSet B) (hA : MeasurableSet A)
    (hB_up : ∀ ⦃x y : ℝ⦄, x ∈ B → x ≤ y → y ∈ B)
    (hA_down : ∀ ⦃x y : ℝ⦄, y ∈ A → x ≤ y → x ∈ A) :
    (μ.quantileCoupling ν) (B ×ˢ A) ≤ π (B ×ˢ A) := by
  let U : Set ℝ := Ioo 0 1 ∩ μ.quantile ⁻¹' B
  let L : Set ℝ := Ioo 0 1 ∩ ν.quantile ⁻¹' A
  have hq : Measurable (fun u ↦ (μ.quantile u, ν.quantile u)) :=
    (Measure.measurable_quantile μ).prodMk (Measure.measurable_quantile ν)
  have hqmap : (μ.quantileCoupling ν) (B ×ˢ A) = volume (U ∩ L) := by
    rw [Measure.quantileCoupling_def, Measure.map_apply hq (hB.prod hA),
      Measure.restrict_apply ((hB.prod hA).preimage hq)]
    congr 1; ext u; simp only [U, L, mem_inter_iff, mem_preimage, mem_prod, mem_Ioo]; tauto
  rw [hqmap, volume_inter_upward_downward_Ioo (U := U) (L := L)
    (measurableSet_Ioo.inter (hA.preimage (Measure.measurable_quantile ν))) inter_subset_left
    inter_subset_left
    (fun _ _ hu hv huv ↦ ⟨hv, hB_up hu.2 (Measure.monotoneOn_quantile μ hu.1 hv huv)⟩)
    (fun _ _ hv hu huv ↦ ⟨hu, hA_down hv.2 (Measure.monotoneOn_quantile ν hu hv.1 huv)⟩),
    volume_Ioo_inter_preimage_quantile ν hA, volume_Ioo_inter_preimage_quantile μ hB,
    ← measure_univ (μ := μ), ← measure_compl hB (measure_ne_top μ B)]
  exact frechet_hoeffding_prod_bound hπ hB hA

private lemma quantileCoupling_prod_le_down_up {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {π : Measure (ℝ × ℝ)} (hπ : TauCeti.IsCoupling π μ ν)
    {B A : Set ℝ} (hB : MeasurableSet B) (hA : MeasurableSet A)
    (hB_down : ∀ ⦃x y : ℝ⦄, y ∈ B → x ≤ y → x ∈ B)
    (hA_up : ∀ ⦃x y : ℝ⦄, x ∈ A → x ≤ y → y ∈ A) :
    (μ.quantileCoupling ν) (B ×ˢ A) ≤ π (B ×ˢ A) := by
  have h := quantileCoupling_prod_le_up_down hπ.swap hA hB hA_up hB_down
  have hpre : Prod.swap ⁻¹' (A ×ˢ B) = B ×ˢ A := by ext; simp
  rwa [← Measure.map_swap_quantileCoupling, Measure.map_apply measurable_swap (hA.prod hB),
    Measure.map_apply measurable_swap (hA.prod hB), hpre] at h

private lemma quantileCoupling_bregman_le_lintegral {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ)
    (hφd : Differentiable ℝ φ) {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {π : Measure (ℝ × ℝ)} (hπ : TauCeti.IsCoupling π μ ν) :
    ∫⁻ z, ENNReal.ofReal (bregmanDivergence φ z.1 z.2) ∂(μ.quantileCoupling ν) ≤
      ∫⁻ z, ENNReal.ofReal (bregmanDivergence φ z.1 z.2) ∂π := by
  have hmono := monotone_deriv_of_convexOn_univ hφ hφd
  have hdm : Measurable (deriv φ) := hmono.measurable
  have hf₁ := measurable_bregSlice₁ hdm
  have hf₂ := measurable_bregSlice₂ hdm
  have hsplit (σ : Measure (ℝ × ℝ)) [SFinite σ] :
      (∫⁻ z, ENNReal.ofReal (bregmanDivergence φ z.1 z.2) ∂σ) =
        (∫⁻ p, ∫⁻ z, bregSlice₁ (deriv φ) z p ∂σ) +
          (∫⁻ p, ∫⁻ z, bregSlice₂ (deriv φ) z p ∂σ) := by
    rw [show (fun z : ℝ × ℝ ↦ ENNReal.ofReal (bregmanDivergence φ z.1 z.2)) =
        fun z ↦ (∫⁻ p, bregSlice₁ (deriv φ) z p) + (∫⁻ p, bregSlice₂ (deriv φ) z p) from
        funext fun z ↦ ofReal_bregmanDivergence_eq_lintegral_prod hφ hφd z.1 z.2,
      lintegral_add_left hf₁.lintegral_prod_right _ (μ := σ),
      lintegral_lintegral_swap hf₁.aemeasurable, lintegral_lintegral_swap hf₂.aemeasurable]
  have _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  rw [hsplit (μ.quantileCoupling ν), hsplit π]
  refine add_le_add (lintegral_mono fun p ↦ ?_) (lintegral_mono fun p ↦ ?_)
  · by_cases hp : p.1 ≤ deriv φ p.2
    · have hs (σ : Measure (ℝ × ℝ)) :
          (∫⁻ z, bregSlice₁ (deriv φ) z p ∂σ) = σ (Ici p.2 ×ˢ {y : ℝ | deriv φ y < p.1}) := by
        rw [show (fun z ↦ bregSlice₁ (deriv φ) z p) =
            (Ici p.2 ×ˢ {y : ℝ | deriv φ y < p.1}).indicator 1 from
            funext fun z ↦ by simp [bregSlice₁, hp, Set.indicator_apply],
          lintegral_indicator_one (measurableSet_Ici.prod (measurableSet_lt hdm measurable_const))]
      rw [hs, hs]
      exact quantileCoupling_prod_le_up_down hπ measurableSet_Ici
        (measurableSet_lt hdm measurable_const) (fun _ _ h hxy ↦ h.trans hxy)
        (fun _ _ hy hxy ↦ lt_of_le_of_lt (hmono hxy) hy)
    · simp [bregSlice₁, hp]
  · by_cases hp : deriv φ p.2 < p.1
    · have hs (σ : Measure (ℝ × ℝ)) :
          (∫⁻ z, bregSlice₂ (deriv φ) z p ∂σ) = σ (Iic p.2 ×ˢ {y : ℝ | p.1 ≤ deriv φ y}) := by
        rw [show (fun z ↦ bregSlice₂ (deriv φ) z p) =
            (Iic p.2 ×ˢ {y : ℝ | p.1 ≤ deriv φ y}).indicator 1 from
            funext fun z ↦ by simp [bregSlice₂, hp, Set.indicator_apply],
          lintegral_indicator_one (measurableSet_Iic.prod (measurableSet_le measurable_const hdm))]
      rw [hs, hs]
      exact quantileCoupling_prod_le_down_up hπ measurableSet_Iic
        (measurableSet_le measurable_const hdm) (fun _ _ h hxy ↦ hxy.trans h)
        (fun _ _ hx hxy ↦ hx.trans (hmono hxy))
    · simp [bregSlice₂, hp]

/-- **1D comonotonic optimality (coupling form)**: `μ.quantileCoupling ν` minimizes the expected
Bregman divergence for any convex differentiable `φ : ℝ → ℝ`. -/
theorem isOptimalCoupling_bregman_quantileCoupling {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ)
    (hφd : Differentiable ℝ φ) (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    TauCeti.IsOptimalCoupling (fun z : ℝ × ℝ ↦ ENNReal.ofReal (bregmanDivergence φ z.1 z.2))
      (μ.quantileCoupling ν) μ ν :=
  TauCeti.isOptimalCoupling_iff.mpr
    ⟨μ.isCoupling_quantileCoupling ν, fun _ hπ ↦ quantileCoupling_bregman_le_lintegral hφ hφd hπ⟩

/-- **1D comonotonic optimality (Carlier–Jimenez quantile formula)**: `bregmanWassersteinEDiv φ μ ν`
equals the extended integral of `bregmanDivergence φ (μ.quantile u) (ν.quantile u)` on `(0, 1)`. -/
theorem bregmanWassersteinEDiv_real_eq_lintegral_quantile {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ)
    (hφd : Differentiable ℝ φ) (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    bregmanWassersteinEDiv φ μ ν =
      ∫⁻ u in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (bregmanDivergence φ (μ.quantile u) (ν.quantile u)) := by
  have hopt := isOptimalCoupling_bregman_quantileCoupling hφ hφd μ ν
  rw [bregmanWassersteinEDiv_def, ← hopt.lintegral_eq, Measure.quantileCoupling_def,
    lintegral_map (measurable_ofReal_bregmanDivergence_real hφ hφd)
      ((Measure.measurable_quantile μ).prodMk (Measure.measurable_quantile ν))]

/-- **1D comonotonic optimality (Bochner integral form)**: under integrability on `(0, 1)`,
`bregmanWassersteinDiv φ μ ν` equals its Bochner integral over `(0, 1)`. -/
theorem bregmanWassersteinDiv_eq_integral_quantile {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ)
    (hφd : Differentiable ℝ φ) (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hint : IntegrableOn
      (fun u ↦ bregmanDivergence φ (μ.quantile u) (ν.quantile u)) (Ioo (0 : ℝ) 1)) :
    bregmanWassersteinDiv φ μ ν =
      ∫ u in Ioo (0 : ℝ) 1, bregmanDivergence φ (μ.quantile u) (ν.quantile u) := by
  have hnn : ∀ u, 0 ≤ bregmanDivergence φ (μ.quantile u) (ν.quantile u) := fun u ↦
    (convexOn_univ_iff_bregmanDivergence_nonneg hφd).mp hφ _ _
  rw [bregmanWassersteinDiv_def, bregmanWassersteinEDiv_real_eq_lintegral_quantile hφ hφd,
    ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnn),
    ENNReal.toReal_ofReal (integral_nonneg hnn)]

end OneDimComonotonic

/-! ### 4. First-Argument Convexity, Strict-Convexity Uniqueness, and Witnesses -/

section ConvexityAndUniqueness

/-- For a convex `φ : E → ℝ` on convex `s`, `x ↦ bregmanDivergence φ x y` is convex on `s`. -/
theorem convexOn_bregmanDivergence_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {φ : E → ℝ} (hφ : ConvexOn ℝ s φ) (y : E) :
    ConvexOn ℝ s (fun x ↦ bregmanDivergence φ x y) := by
  refine ⟨hφ.1, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  have hcomb : (a • x₁ + b • x₂) - y = a • (x₁ - y) + b • (x₂ - y) := by
    calc (a • x₁ + b • x₂) - y = (a • x₁ + b • x₂) - (a + b) • y := by rw [hab, one_smul]
      _ = a • (x₁ - y) + b • (x₂ - y) := by module
  have hφ_ineq := hφ.2 hx₁ hx₂ ha hb hab
  have hy_split : φ y = a * φ y + b * φ y := by rw [← add_mul, hab, one_mul]
  simp only [bregmanDivergence_def, hcomb, map_add, map_smul, smul_eq_mul] at hφ_ineq ⊢
  linarith

/-- Pointwise convexity of the 1D quantile Bregman integral along `a • j₁ + b • j₂`. -/
theorem integral_bregmanDivergence_quantile_convex_le {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ)
    (ν : Measure ℝ) {j₁ j₂ : ℝ → ℝ} {a b : ℝ}
    (hj₁ : IntegrableOn (fun u ↦ bregmanDivergence φ (j₁ u) (ν.quantile u)) (Ioo (0 : ℝ) 1))
    (hj₂ : IntegrableOn (fun u ↦ bregmanDivergence φ (j₂ u) (ν.quantile u)) (Ioo (0 : ℝ) 1))
    (hjm : IntegrableOn (fun u ↦ bregmanDivergence φ (a * j₁ u + b * j₂ u) (ν.quantile u))
      (Ioo (0 : ℝ) 1))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (∫ u in Ioo (0 : ℝ) 1, bregmanDivergence φ (a * j₁ u + b * j₂ u) (ν.quantile u)) ≤
      a * (∫ u in Ioo (0 : ℝ) 1, bregmanDivergence φ (j₁ u) (ν.quantile u)) +
        b * (∫ u in Ioo (0 : ℝ) 1, bregmanDivergence φ (j₂ u) (ν.quantile u)) := by
  have hpt : ∀ u : ℝ, bregmanDivergence φ (a * j₁ u + b * j₂ u) (ν.quantile u) ≤
      a * bregmanDivergence φ (j₁ u) (ν.quantile u) +
        b * bregmanDivergence φ (j₂ u) (ν.quantile u) := fun u ↦ by
    simpa only [smul_eq_mul] using
      (convexOn_bregmanDivergence_left hφ (ν.quantile u)).2 (mem_univ _) (mem_univ _) ha hb hab
  have hrhs : IntegrableOn (fun u ↦ a * bregmanDivergence φ (j₁ u) (ν.quantile u) +
      b * bregmanDivergence φ (j₂ u) (ν.quantile u)) (Ioo (0 : ℝ) 1) :=
    (hj₁.const_mul a).add (hj₂.const_mul b)
  calc (∫ u in Ioo (0 : ℝ) 1, bregmanDivergence φ (a * j₁ u + b * j₂ u) (ν.quantile u))
      ≤ ∫ u in Ioo (0 : ℝ) 1, (a * bregmanDivergence φ (j₁ u) (ν.quantile u) +
          b * bregmanDivergence φ (j₂ u) (ν.quantile u)) := integral_mono hjm hrhs hpt
    _ = _ := by rw [integral_add (hj₁.const_mul a) (hj₂.const_mul b),
        integral_const_mul, integral_const_mul]

/-- Convexity of `j ↦ ∫ u in Ioo 0 1, bregmanDivergence φ (j u) (ν.quantile u)` on the convex
cone of measurable profiles with integrable Bregman divergence against `ν.quantile`. -/
theorem convexOn_integral_bregmanDivergence_quantile {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ)
    (hφd : Differentiable ℝ φ) (ν : Measure ℝ) :
    ConvexOn ℝ
      {j : ℝ → ℝ | AEMeasurable j (volume.restrict (Ioo (0 : ℝ) 1)) ∧
        IntegrableOn (fun u ↦ bregmanDivergence φ (j u) (ν.quantile u)) (Ioo (0 : ℝ) 1)}
      (fun j ↦ ∫ u in Ioo (0 : ℝ) 1, bregmanDivergence φ (j u) (ν.quantile u)) := by
  let S := {j : ℝ → ℝ | AEMeasurable j (volume.restrict (Ioo (0 : ℝ) 1)) ∧
    IntegrableOn (fun u ↦ bregmanDivergence φ (j u) (ν.quantile u)) (Ioo (0 : ℝ) 1)}
  have hmono := monotone_deriv_of_convexOn_univ hφ hφd
  have hcomb {j₁ j₂ : ℝ → ℝ} (hj₁ : j₁ ∈ S) (hj₂ : j₂ ∈ S) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
      (hab : a + b = 1) :
      IntegrableOn (fun u ↦ bregmanDivergence φ (a * j₁ u + b * j₂ u) (ν.quantile u))
        (Ioo (0 : ℝ) 1) := by
    have hjm : AEMeasurable (fun u ↦ a * j₁ u + b * j₂ u) (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (hj₁.1.const_mul a).add (hj₂.1.const_mul b)
    have hq : AEMeasurable ν.quantile (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (Measure.measurable_quantile ν).aemeasurable
    refine ((hj₁.2.const_mul a).add (hj₂.2.const_mul b)).mono' ?_ (.of_forall fun u ↦ ?_)
    · simp_rw [bregmanDivergence_real_eq_deriv hφd]
      exact (((hφd.continuous.measurable.comp_aemeasurable hjm).sub
        (hφd.continuous.measurable.comp_aemeasurable hq)).sub
        ((hmono.measurable.comp_aemeasurable hq).mul (hjm.sub hq))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg ((convexOn_univ_iff_bregmanDivergence_nonneg hφd).mp hφ _ _)]
      simpa only [smul_eq_mul, Pi.add_apply] using
        (convexOn_bregmanDivergence_left hφ (ν.quantile u)).2 (mem_univ _) (mem_univ _) ha hb hab
  exact ⟨fun j₁ hj₁ j₂ hj₂ a b ha hb hab ↦ ⟨(hj₁.1.const_mul a).add (hj₂.1.const_mul b),
      by simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hcomb hj₁ hj₂ ha hb hab⟩,
    fun j₁ hj₁ j₂ hj₂ a b ha hb hab ↦ by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        integral_bregmanDivergence_quantile_convex_le hφ ν hj₁.2 hj₂.2 (hcomb hj₁ hj₂ ha hb hab)
          ha hb hab⟩

/-- **Separation of 1D probability measures (extended form)**: for strictly convex differentiable
`φ : ℝ → ℝ`, `bregmanWassersteinEDiv φ μ ν = 0 ↔ μ = ν` with no integrability assumption. -/
theorem bregmanWassersteinEDiv_real_eq_zero_iff {φ : ℝ → ℝ} (hφ : StrictConvexOn ℝ univ φ)
    (hφd : Differentiable ℝ φ) (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    bregmanWassersteinEDiv φ μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ bregmanWassersteinEDiv_self φ μ⟩
  have hm : Measurable fun u ↦ ENNReal.ofReal (bregmanDivergence φ (μ.quantile u) (ν.quantile u)) :=
    (measurable_ofReal_bregmanDivergence_real hφ.convexOn hφd).comp
      ((Measure.measurable_quantile μ).prodMk (Measure.measurable_quantile ν))
  rw [bregmanWassersteinEDiv_real_eq_lintegral_quantile hφ.convexOn hφd,
    lintegral_eq_zero_iff hm] at h
  have hq : μ.quantile =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] ν.quantile := by
    filter_upwards [h] with u hu
    by_contra hne
    exact absurd hu (ENNReal.ofReal_pos.mpr
      ((strictConvexOn_univ_iff_bregmanDivergence_pos hφd).mp hφ _ _ hne)).ne'
  rw [← μ.map_quantile_volume_Ioo, ← ν.map_quantile_volume_Ioo]
  exact Measure.map_congr hq

/-- If a strictly convex differentiable potential gives `bregmanWassersteinDiv φ μ ν = 0` under
quantile integrability on `(0, 1)`, then `μ.quantile =ᵐ[volume.restrict (Ioo 0 1)] ν.quantile`. -/
theorem ae_eq_quantile_of_bregmanWassersteinDiv_eq_zero {φ : ℝ → ℝ} (hφ : StrictConvexOn ℝ univ φ)
    (hφd : Differentiable ℝ φ) {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hint : IntegrableOn
      (fun u ↦ bregmanDivergence φ (μ.quantile u) (ν.quantile u)) (Ioo (0 : ℝ) 1))
    (h : bregmanWassersteinDiv φ μ ν = 0) :
    μ.quantile =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] ν.quantile := by
  rw [bregmanWassersteinDiv_eq_integral_quantile hφ.convexOn hφd μ ν hint] at h
  have hnn : ∀ u, 0 ≤ bregmanDivergence φ (μ.quantile u) (ν.quantile u) := fun u ↦
    (convexOn_univ_iff_bregmanDivergence_nonneg hφd).mp hφ.convexOn _ _
  filter_upwards [(integral_eq_zero_iff_of_nonneg hnn hint).mp h] with u hu
  by_contra hne
  exact ((strictConvexOn_univ_iff_bregmanDivergence_pos hφd).mp hφ _ _ hne).ne' hu

/-- **Strict-convexity uniqueness (real-valued form)**: under quantile integrability on `(0, 1)`,
`bregmanWassersteinDiv φ μ ν = 0` for strictly convex differentiable `φ : ℝ → ℝ` forces `μ = ν`. -/
theorem eq_of_bregmanWassersteinDiv_eq_zero {φ : ℝ → ℝ} (hφ : StrictConvexOn ℝ univ φ)
    (hφd : Differentiable ℝ φ) {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hint : IntegrableOn
      (fun u ↦ bregmanDivergence φ (μ.quantile u) (ν.quantile u)) (Ioo (0 : ℝ) 1))
    (h : bregmanWassersteinDiv φ μ ν = 0) : μ = ν :=
  (μ.map_quantile_volume_Ioo.symm.trans <| Measure.map_congr
    (ae_eq_quantile_of_bregmanWassersteinDiv_eq_zero hφ hφd hint h)).trans
    ν.map_quantile_volume_Ioo

/-- Equivalence `bregmanWassersteinDiv φ μ ν = 0 ↔ μ = ν` for strictly convex differentiable
potentials on `ℝ` under quantile integrability on `(0, 1)`. -/
theorem bregmanWassersteinDiv_real_eq_zero_iff {φ : ℝ → ℝ} (hφ : StrictConvexOn ℝ univ φ)
    (hφd : Differentiable ℝ φ) (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hint : IntegrableOn
      (fun u ↦ bregmanDivergence φ (μ.quantile u) (ν.quantile u)) (Ioo (0 : ℝ) 1)) :
    bregmanWassersteinDiv φ μ ν = 0 ↔ μ = ν :=
  ⟨eq_of_bregmanWassersteinDiv_eq_zero hφ hφd hint, bregmanWassersteinDiv_eq_zero_of_eq φ⟩

/-- Exact value `bregmanWassersteinDiv Real.exp (Measure.dirac 0) (Measure.dirac 1) = 1`. -/
theorem bregmanWassersteinDiv_exp_dirac_zero_one :
    bregmanWassersteinDiv Real.exp (Measure.dirac 0) (Measure.dirac 1) = 1 := by
  have hdiv : bregmanDivergence Real.exp 0 1 = 1 := by
    rw [bregmanDivergence_real_eq_deriv Real.differentiable_exp, Real.deriv_exp, Real.exp_zero]
    ring
  rw [bregmanWassersteinDiv_dirac_dirac (by linarith), hdiv]

/-- Exact value
`bregmanWassersteinDiv Real.exp (Measure.dirac 1) (Measure.dirac 0) = Real.exp 1 - 2`. -/
theorem bregmanWassersteinDiv_exp_dirac_one_zero :
    bregmanWassersteinDiv Real.exp (Measure.dirac 1) (Measure.dirac 0) = Real.exp 1 - 2 := by
  have hdiv : bregmanDivergence Real.exp 1 0 = Real.exp 1 - 2 := by
    rw [bregmanDivergence_real_eq_deriv Real.differentiable_exp, Real.deriv_exp, Real.exp_zero]
    ring
  rw [bregmanWassersteinDiv_dirac_dirac (by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]), hdiv]

/-- **Non-symmetry witness**: `bregmanWassersteinDiv Real.exp` is strictly asymmetric between
`Measure.dirac 0` and `Measure.dirac 1` (`e - 2 < 1`). -/
theorem bregmanWassersteinDiv_exp_dirac_ne_comm :
    0 < bregmanWassersteinDiv Real.exp (Measure.dirac 1) (Measure.dirac 0) ∧
      bregmanWassersteinDiv Real.exp (Measure.dirac 1) (Measure.dirac 0) <
        bregmanWassersteinDiv Real.exp (Measure.dirac 0) (Measure.dirac 1) ∧
      bregmanWassersteinDiv Real.exp (Measure.dirac 0) (Measure.dirac 1) ≠
        bregmanWassersteinDiv Real.exp (Measure.dirac 1) (Measure.dirac 0) := by
  rw [bregmanWassersteinDiv_exp_dirac_one_zero, bregmanWassersteinDiv_exp_dirac_zero_one]
  have hlow : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  exact ⟨by linarith, by linarith [Real.exp_one_lt_three], by linarith [Real.exp_one_lt_three]⟩

/-- **Positive separation witness**: for `φ = Real.exp`, `bregmanWassersteinDiv` vanishes at
`(dirac 0, dirac 0)` and is strictly positive at `(dirac 0, dirac 1)`. -/
theorem bregmanWassersteinDiv_exp_dirac_pos_witness :
    bregmanWassersteinDiv Real.exp (Measure.dirac 0) (Measure.dirac 0) = 0 ∧
      0 < bregmanWassersteinDiv Real.exp (Measure.dirac 0) (Measure.dirac 1) ∧
      ((bregmanWassersteinDiv Real.exp (Measure.dirac 0) (Measure.dirac 1) = 0) ↔
        (Measure.dirac (0 : ℝ) = Measure.dirac 1)) := by
  rw [bregmanWassersteinDiv_self, bregmanWassersteinDiv_exp_dirac_zero_one]
  exact ⟨rfl, zero_lt_one, ⟨fun h ↦ absurd h one_ne_zero,
    fun h ↦ absurd (dirac_eq_dirac_iff.mp h) zero_ne_one⟩⟩

end ConvexityAndUniqueness

end MeasureTheory
