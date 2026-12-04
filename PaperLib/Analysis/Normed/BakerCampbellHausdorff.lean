/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Normed.Algebra.BCH.FirstOrder

import PaperLib.Analysis.BanachAlgebra.ExponentialLogarithm
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Matrix.Basic
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Normed.Algebra.Logarithm.Inverse

/-!
# Baker–Campbell–Hausdorff Series, Dynkin Bounds, and Cubic Asymptotics in Banach Algebras

This module develops the Baker–Campbell–Hausdorff (BCH) formula in complete normed algebras under
standard Lean axioms: `NormOneClass`-free Mercator logarithm convergence and `log (exp x) = x` on
`‖x‖ < Real.log 2`, full joint absolute convergence and sharp majorants for the BCH multi-index
and Dynkin nested-commutator series, homogeneous degree decomposition `bchHomog` (degrees `0`–`3`),
and the degree-`≤ 3` truncation `bchCubicTrunc` with `O(‖(x, y)‖ ^ 4)` logarithmic, `localBCH`,
and multiplicative product asymptotics.

## Main definitions

* `PaperLib.NormedSpace.BchPair`, `PaperLib.NormedSpace.BchIndex`,
  `PaperLib.NormedSpace.bchPairTerm`, `PaperLib.NormedSpace.bchMultiTerm`,
  `PaperLib.NormedSpace.bchOuterTerm`, `PaperLib.NormedSpace.bchSeries`: BCH multi-index expansion.
* `PaperLib.NormedSpace.bchDegree`, `PaperLib.NormedSpace.bchDegFinset`,
  `PaperLib.NormedSpace.bchHomog`: total degree and homogeneous BCH components.
* `PaperLib.NormedSpace.rightNestedComm`, `PaperLib.NormedSpace.bchWord`,
  `PaperLib.NormedSpace.dynkinMultiTerm`: right-nested commutators and Dynkin terms.
* `PaperLib.NormedSpace.bchCubicTrunc`: degree-`≤ 3` BCH truncation
  `x + y + 2⁻¹ • [x, y] + 12⁻¹ • [x, [x, y]] - 12⁻¹ • [y, [x, y]]`.

## Main results

* `PaperLib.NormedSpace.summable_norm_log_term`, `PaperLib.NormedSpace.hasSum_log`,
  `PaperLib.NormedSpace.norm_log_le`, `PaperLib.NormedSpace.norm_exp_sub_one_le`,
  `PaperLib.NormedSpace.norm_exp_mul_exp_sub_one_le`, `PaperLib.NormedSpace.log_exp`.
* `PaperLib.NormedSpace.summable_norm_bchMultiTerm`, `PaperLib.NormedSpace.bchOuterTerm_eq`,
  `PaperLib.NormedSpace.summable_norm_bchMultiTerm_sigma`,
  `PaperLib.NormedSpace.tsum_norm_bchMultiTerm_le`,
  `PaperLib.NormedSpace.bchSeries_eq_log_exp_mul_exp`, `PaperLib.NormedSpace.exp_bchSeries`,
  `PaperLib.NormedSpace.bchSeries_rossmann`, `PaperLib.NormedSpace.bchSeries_of_commute`,
  `PaperLib.NormedSpace.bchSeries_eq_add_half_comm_of_nilpotent`.
* `PaperLib.NormedSpace.mem_bchDegFinset`, `PaperLib.NormedSpace.bchHomog_zero`,
  `PaperLib.NormedSpace.bchHomog_one`, `PaperLib.NormedSpace.bchHomog_two`,
  `PaperLib.NormedSpace.bchHomog_three`, `PaperLib.NormedSpace.hasSum_bchHomog`.
* `PaperLib.NormedSpace.summable_norm_dynkinMultiTerm_sigma`,
  `PaperLib.NormedSpace.tsum_norm_dynkinMultiTerm_le`.
* `PaperLib.NormedSpace.expSeries_partialSum_four`,
  `PaperLib.NormedSpace.logSeries_partialSum_four`, `PaperLib.NormedSpace.isBigO_exp_sub_cubic`,
  `PaperLib.NormedSpace.isBigO_log_one_add_sub_cubic`,
  `PaperLib.NormedSpace.bchCubicTrunc_eq_cubic_poly`,
  `PaperLib.NormedSpace.bchCubicTrunc_eq_sum_bchHomog`,
  `PaperLib.NormedSpace.isBigO_exp_mul_exp_sub_one_sub_cubic`,
  `PaperLib.NormedSpace.isBigO_log_exp_mul_exp_sub_bchCubicTrunc`,
  `PaperLib.NormedSpace.isBigO_sub_bchCubicTrunc_of_coe_eq_localBCH`,
  `PaperLib.NormedSpace.isBigO_exp_mul_exp_sub_exp_bchCubicTrunc`.

## References

* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Springer, 2015,
  doi:10.1007/978-3-319-13467-3.
* V. S. Varadarajan, *Lie Groups, Lie Algebras, and Their Representations*, Springer, 1984,
  doi:10.1007/978-1-4612-1126-6.
* W. Magnus, *On the exponential solution of differential equations for a linear operator*,
  Comm. Pure Appl. Math. **7** (1954), no. 4, 649–673, doi:10.1002/cpa.3160070404.
* F. F. Bonsall and J. Duncan, *Complete Normed Algebras*, Springer, 1973,
  doi:10.1007/978-3-642-65669-9.
* S. Blanes and F. Casas, *On the convergence and optimization of the Baker–Campbell–Hausdorff
  formula*, Linear Algebra Appl. **378** (2004), 135–158, doi:10.1016/j.laa.2003.09.010.
* P. de la Harpe, *Classical Banach-Lie Algebras and Banach-Lie Groups of Operators in Hilbert
  Space*, Lecture Notes in Math. 285, Springer, 1972, doi:10.1007/bfb0071306.
* H. G. Dales, *Banach Algebras and Automatic Continuity*, Oxford Univ. Press, 2001,
  doi:10.1093/oso/9780198500131.001.0001.
-/

public section

open Asymptotics Filter Metric NormedSpace Set Topology

namespace PaperLib.NormedSpace

/-! ### Logarithm Series and Basic Convergence -/

section Logarithm

private lemma tsum_log_eq_normedSpace_log {B : Type*} [Ring B] [Algebra ℚ B] [TopologicalSpace B]
    [IsTopologicalRing B] [T2Space B] (x : B) :
    (∑' k : ℕ, (((-1 : ℚ) ^ k / ((k + 1 : ℕ) : ℚ))) • (x - 1) ^ (k + 1)) =
      NormedSpace.log x := by
  rw [NormedSpace.log_eq_tsum ℚ]
  let g : ℕ → B := fun n ↦ ((-1 : ℚ) ^ (n + 1) / (n : ℚ)) • (x - 1) ^ n
  let f : ℕ → B := fun k ↦ (((-1 : ℚ) ^ k / ((k + 1 : ℕ) : ℚ))) • (x - 1) ^ (k + 1)
  have hgf (k : ℕ) : g (k + 1) = f k := by
    simp only [g, f]; congr 2; rw [pow_succ, pow_succ]; ring
  have hsum_iff : Summable g ↔ Summable f := by
    rw [← summable_nat_add_iff (f := g) 1]; simp_rw [hgf]
  change ∑' k : ℕ, f k = ∑' n : ℕ, g n
  by_cases hf : Summable f
  · rw [(hsum_iff.mpr hf).tsum_eq_zero_add, show g 0 = 0 by simp [g], zero_add]
    exact tsum_congr fun k ↦ (hgf k).symm
  · rw [tsum_eq_zero_of_not_summable hf, tsum_eq_zero_of_not_summable (mt hsum_iff.mp hf)]

private lemma norm_neg_one_pow_div_succ_rat (k : ℕ) :
    ‖((-1 : ℚ) ^ k / ((k + 1 : ℕ) : ℚ))‖ = (((k + 1 : ℕ) : ℝ))⁻¹ := by
  rw [← Rat.norm_cast_real]; push_cast
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1), one_div]

private lemma norm_log_term_le {B : Type*} [NormedRing B] [NormedAlgebra ℚ B] (x : B) (k : ℕ) :
    ‖(((-1 : ℚ) ^ k / ((k + 1 : ℕ) : ℚ))) • (x - 1) ^ (k + 1)‖ ≤
      ‖x - 1‖ ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  calc
    _ ≤ ‖((-1 : ℚ) ^ k / ((k + 1 : ℕ) : ℚ))‖ * ‖(x - 1) ^ (k + 1)‖ := norm_smul_le _ _
    _ = (((k + 1 : ℕ) : ℝ))⁻¹ * ‖(x - 1) ^ (k + 1)‖ := by rw [norm_neg_one_pow_div_succ_rat]
    _ ≤ (((k + 1 : ℕ) : ℝ))⁻¹ * ‖x - 1‖ ^ (k + 1) :=
        mul_le_mul_of_nonneg_left (norm_pow_le' _ (Nat.succ_pos k)) (by positivity)
    _ = ‖x - 1‖ ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by rw [div_eq_inv_mul]

private lemma hasSum_log_majorant {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k : ℕ ↦ r ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) (-Real.log (1 - r)) := by
  simpa [Nat.cast_add, Nat.cast_one] using
    Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg hr0])

/-- The terms of the Mercator logarithm series are absolutely summable whenever `‖x - 1‖ < 1`. -/
theorem summable_norm_log_term {B : Type*} [NormedRing B] [NormedAlgebra ℚ B]
    {x : B} (hx : ‖x - 1‖ < 1) :
    Summable fun k : ℕ ↦ ‖(((-1 : ℚ) ^ k / ((k + 1 : ℕ) : ℚ))) • (x - 1) ^ (k + 1)‖ :=
  .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_log_term_le x)
    (hasSum_log_majorant (norm_nonneg _) hx).summable

/-- In a complete normed `ℚ`-algebra, the Mercator series sums to `NormedSpace.log x` for
`‖x - 1‖ < 1`. -/
theorem hasSum_log {B : Type*} [NormedRing B] [NormedAlgebra ℚ B] [CompleteSpace B]
    {x : B} (hx : ‖x - 1‖ < 1) :
    HasSum (fun k : ℕ ↦ (((-1 : ℚ) ^ k / ((k + 1 : ℕ) : ℚ))) • (x - 1) ^ (k + 1))
      (NormedSpace.log x) := by
  rw [← tsum_log_eq_normedSpace_log]
  exact (summable_norm_log_term hx).of_norm.hasSum

/-- `NormOneClass`-free norm bound `‖NormedSpace.log x‖ ≤ -Real.log (1 - ‖x - 1‖)` for
`‖x - 1‖ < 1`. -/
theorem norm_log_le {B : Type*} [NormedRing B] [NormedAlgebra ℚ B]
    {x : B} (hx : ‖x - 1‖ < 1) :
    ‖NormedSpace.log x‖ ≤ -Real.log (1 - ‖x - 1‖) := by
  rw [← tsum_log_eq_normedSpace_log]
  exact tsum_of_norm_bounded (hasSum_log_majorant (norm_nonneg _) hx) (norm_log_term_le x)

end Logarithm

/-! ### Exponential Norm Bounds and Exponential–Logarithm Inverses -/

section ExpLog

/-- `NormOneClass`-free bound `‖exp x - 1‖ ≤ Real.exp ‖x‖ - 1` in a complete normed `ℚ`-algebra. -/
theorem norm_exp_sub_one_le {B : Type*} [NormedRing B] [NormedAlgebra ℚ B] [CompleteSpace B]
    (x : B) :
    ‖NormedSpace.exp x - 1‖ ≤ Real.exp ‖x‖ - 1 := by
  have hexp_sum :
      HasSum (fun n : ℕ ↦ (((n + 1).factorial : ℚ)⁻¹) • x ^ (n + 1)) (NormedSpace.exp x - 1) := by
    simpa [Nat.factorial] using
      (hasSum_nat_add_iff' 1).2 (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) x)
  have hreal : HasSum (fun n : ℕ ↦ ‖x‖ ^ (n + 1) / ((n + 1).factorial : ℝ)) (Real.exp ‖x‖ - 1) := by
    simpa [Real.exp_eq_exp_ℝ] using
      (hasSum_nat_add_iff' 1).2 (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) ‖x‖)
  rw [← hexp_sum.tsum_eq]
  refine tsum_of_norm_bounded hreal fun n ↦ ?_
  calc
    _ ≤ ‖(((n + 1).factorial : ℚ)⁻¹)‖ * ‖x ^ (n + 1)‖ := norm_smul_le _ _
    _ = (((n + 1).factorial : ℝ))⁻¹ * ‖x ^ (n + 1)‖ := by
        rw [← Rat.norm_cast_real]; push_cast; rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    _ ≤ (((n + 1).factorial : ℝ))⁻¹ * ‖x‖ ^ (n + 1) :=
        mul_le_mul_of_nonneg_left (norm_pow_le' x n.succ_pos) (by positivity)
    _ = ‖x‖ ^ (n + 1) / ((n + 1).factorial : ℝ) := by rw [div_eq_inv_mul]

/-- `NormOneClass`-free bound `‖exp L * exp R - 1‖ ≤ Real.exp (‖L‖ + ‖R‖) - 1`. -/
theorem norm_exp_mul_exp_sub_one_le {B : Type*} [NormedRing B] [NormedAlgebra ℚ B]
    [CompleteSpace B] (L R : B) :
    ‖NormedSpace.exp L * NormedSpace.exp R - 1‖ ≤ Real.exp (‖L‖ + ‖R‖) - 1 := by
  have hL := norm_exp_sub_one_le L
  have hR := norm_exp_sub_one_le R
  have hL0 : 0 ≤ Real.exp ‖L‖ - 1 := sub_nonneg.mpr (Real.one_le_exp (norm_nonneg L))
  rw [show NormedSpace.exp L * NormedSpace.exp R - 1 = (NormedSpace.exp L - 1) +
    (NormedSpace.exp R - 1) + (NormedSpace.exp L - 1) * (NormedSpace.exp R - 1) by noncomm_ring]
  calc
    _ ≤ ‖(NormedSpace.exp L - 1) + (NormedSpace.exp R - 1)‖ +
          ‖(NormedSpace.exp L - 1) * (NormedSpace.exp R - 1)‖ := norm_add_le _ _
    _ ≤ (‖NormedSpace.exp L - 1‖ + ‖NormedSpace.exp R - 1‖) +
          ‖NormedSpace.exp L - 1‖ * ‖NormedSpace.exp R - 1‖ :=
        add_le_add (norm_add_le _ _) (norm_mul_le _ _)
    _ ≤ (Real.exp ‖L‖ - 1 + (Real.exp ‖R‖ - 1)) + (Real.exp ‖L‖ - 1) * (Real.exp ‖R‖ - 1) :=
        add_le_add (add_le_add hL hR) (mul_le_mul hL hR (norm_nonneg _) hL0)
    _ = Real.exp (‖L‖ + ‖R‖) - 1 := by rw [Real.exp_add]; ring

private lemma isPreconnected_ball_of_normedSpace_rat {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℚ E] [CompleteSpace E] (x₀ : E) (r : ℝ) : IsPreconnected (ball x₀ r) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.mpr hr]; exact isPreconnected_empty
  · suffices hpc : IsPathConnected (ball x₀ r) from hpc.isConnected.isPreconnected
    refine ⟨x₀, mem_ball_self hr, fun {y} hy ↦ ?_⟩
    have hv : ‖y - x₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hy
    let φ : ℚ → E := fun q ↦ q • (y - x₀)
    have hφ_uc : UniformContinuous φ :=
      (LipschitzWith.of_dist_le_mul (K := ‖y - x₀‖₊) fun q₁ q₂ ↦ by
        rw [dist_eq_norm, ← sub_smul, norm_smul, coe_nnNorm, ← dist_eq_norm,
          mul_comm]).uniformContinuous
    let γ : ℝ → E := Rat.isDenseEmbedding_coe_real.isDenseInducing.extend φ
    have hγ_cont : Continuous γ :=
      (uniformContinuous_uniformly_extend Rat.isUniformEmbedding_coe_real.isUniformInducing
        Rat.denseRange_cast hφ_uc).continuous
    have hγ_rat (q : ℚ) : γ (q : ℝ) = q • (y - x₀) :=
      Rat.isDenseEmbedding_coe_real.isDenseInducing.extend_eq hφ_uc.continuous q
    have hγ_bound (t : ℝ) : ‖γ t‖ ≤ |t| * ‖y - x₀‖ :=
      Rat.denseRange_cast.induction_on t
        (isClosed_le hγ_cont.norm (continuous_abs.mul continuous_const)) fun q ↦ by
          rw [hγ_rat q, norm_smul, ← Rat.norm_cast_real, Real.norm_eq_abs]
    refine ⟨{
      toFun := fun t ↦ x₀ + γ t
      continuous_toFun := continuous_const.add (hγ_cont.comp continuous_subtype_val)
      source' := by simp [show γ 0 = 0 by simpa using hγ_rat 0]
      target' := by simp [show γ 1 = y - x₀ by simpa using hγ_rat 1] }, fun t ↦ ?_⟩
    rw [mem_ball, dist_eq_norm]
    change ‖x₀ + γ t - x₀‖ < r
    rw [add_sub_cancel_left]
    calc
      ‖γ t‖ ≤ |(t : ℝ)| * ‖y - x₀‖ := hγ_bound t
      _ = (t : ℝ) * ‖y - x₀‖ := by rw [abs_of_nonneg t.2.1]
      _ ≤ 1 * ‖y - x₀‖ := mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg _)
      _ < r := by rwa [one_mul]

/-- Left inverse identity `NormedSpace.log (NormedSpace.exp x) = x` on the open ball
`‖x‖ < Real.log 2`. -/
theorem log_exp {B : Type*} [NormedRing B] [NormedAlgebra ℚ B] [CompleteSpace B]
    {x : B} (hx : ‖x‖ < Real.log 2) :
    NormedSpace.log (NormedSpace.exp x) = x := by
  have hlog_exp : AnalyticOnNhd ℚ (fun y : B ↦ NormedSpace.log (NormedSpace.exp y))
      (ball (0 : B) (Real.log 2)) := by
    intro y hy
    have hy' : ‖y‖ < Real.log 2 := by simpa [mem_ball, dist_eq_norm] using hy
    have h1 : Real.exp ‖y‖ < 2 := by
      rw [← Real.exp_log two_pos]; exact Real.exp_lt_exp.mpr hy'
    have hmem : NormedSpace.exp y ∈ Metric.eball (1 : B) 1 := by
      rw [Metric.mem_eball, edist_dist, dist_eq_norm, ENNReal.ofReal_lt_one]
      linarith [norm_exp_sub_one_le y]
    exact ((NormedSpace.log_hasFPowerSeriesOnBall ℚ B).analyticAt_of_mem hmem).comp
      (NormedSpace.exp_analytic (𝕂 := ℚ) y)
  exact hlog_exp.eqOn_of_preconnected_of_eventuallyEq (fun _ _ ↦ analyticAt_id)
    (isPreconnected_ball_of_normedSpace_rat (0 : B) (Real.log 2))
    (mem_ball_self (Real.log_pos one_lt_two)) (NormedSpace.eventually_log_exp B)
    (by simpa [mem_ball, dist_eq_norm] using hx)

end ExpLog

/-! ### Baker–Campbell–Hausdorff Multi-Index Series and Absolute Convergence -/

section BCHSeries

/-- Nonzero exponent pair `(leftExp, rightExp)` with `0 < leftExp + rightExp`, indexing the
Cauchy expansion of `exp L * exp R - 1`. -/
@[ext]
structure BchPair where
  /-- Exponent of the left generator `L`. -/
  leftExp : ℕ
  /-- Exponent of the right generator `R`. -/
  rightExp : ℕ
  /-- Positivity of the total degree `leftExp + rightExp`. -/
  pos : 0 < leftExp + rightExp
deriving DecidableEq

/-- Multi-index `(k, p)` with `k : ℕ` and `p : Fin (k + 1) → BchPair` for the BCH series. -/
abbrev BchIndex := (k : ℕ) × (Fin (k + 1) → BchPair)

private def bchPairEquiv : BchPair ≃ {st : ℕ × ℕ // 0 < st.1 + st.2} where
  toFun st := ⟨(st.leftExp, st.rightExp), st.pos⟩
  invFun st := ⟨st.1.1, st.1.2, st.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Single pair term `(s! * t!)⁻¹ • (L ^ s * R ^ t)` in the Cauchy expansion of `exp L * exp R`. -/
@[expose]
noncomputable def bchPairTerm {B : Type*} [Ring B] [Algebra ℚ B] (L R : B) (st : ℕ × ℕ) : B :=
  ((st.1.factorial * st.2.factorial : ℚ)⁻¹) • (L ^ st.1 * R ^ st.2)

/-- Multi-index term `((-1)^k / (k + 1)) • ∏_{i=0}^k bchPairTerm L R (p i)` of the BCH series. -/
@[expose]
noncomputable def bchMultiTerm {B : Type*} [Ring B] [Algebra ℚ B] (L R : B) (k : ℕ)
    (p : Fin (k + 1) → BchPair) : B :=
  (((-1 : ℚ) ^ k / ((k + 1 : ℕ) : ℚ))) •
    (List.ofFn (fun i : Fin (k + 1) ↦ bchPairTerm L R ((p i).leftExp, (p i).rightExp))).prod

/-- The `k`-th outer term `∑' p, bchMultiTerm L R k p` of the BCH series. -/
@[expose]
noncomputable def bchOuterTerm {B : Type*} [Ring B] [Algebra ℚ B] [TopologicalSpace B]
    (L R : B) (k : ℕ) : B :=
  ∑' p : Fin (k + 1) → BchPair, bchMultiTerm L R k p

/-- The Baker–Campbell–Hausdorff series `∑' k, bchOuterTerm L R k`. -/
@[expose]
noncomputable def bchSeries {B : Type*} [Ring B] [Algebra ℚ B] [TopologicalSpace B]
    (L R : B) : B :=
  ∑' k : ℕ, bchOuterTerm L R k

private noncomputable def pairBound (a b : ℝ) (st : BchPair) : ℝ :=
  (a ^ st.leftExp / (st.leftExp.factorial : ℝ)) * (b ^ st.rightExp / (st.rightExp.factorial : ℝ))

private lemma pairBound_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (st : BchPair) :
    0 ≤ pairBound a b st := by
  unfold pairBound; positivity

private lemma norm_pow_mul_pow_le_of_pos {B : Type*} [NormedRing B] (L R : B)
    {s t : ℕ} (h : 0 < s + t) :
    ‖L ^ s * R ^ t‖ ≤ ‖L‖ ^ s * ‖R‖ ^ t := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simpa using norm_pow_le' R (by omega : 0 < t)
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · simpa using norm_pow_le' L hs
    · exact (norm_mul_le _ _).trans (mul_le_mul (norm_pow_le' L hs) (norm_pow_le' R ht)
        (norm_nonneg _) (by positivity))

private lemma norm_bchPairTerm_le {B : Type*} [NormedRing B] [NormedAlgebra ℚ B]
    (L R : B) (st : BchPair) :
    ‖bchPairTerm L R (st.leftExp, st.rightExp)‖ ≤ pairBound ‖L‖ ‖R‖ st := by
  unfold bchPairTerm pairBound
  calc
    ‖((st.leftExp.factorial * st.rightExp.factorial : ℚ)⁻¹) •
        (L ^ st.leftExp * R ^ st.rightExp)‖
        ≤ ‖((st.leftExp.factorial * st.rightExp.factorial : ℚ)⁻¹)‖ *
            ‖L ^ st.leftExp * R ^ st.rightExp‖ := norm_smul_le _ _
    _ = ((st.leftExp.factorial : ℝ) * (st.rightExp.factorial : ℝ))⁻¹ *
          ‖L ^ st.leftExp * R ^ st.rightExp‖ := by
        rw [← Rat.norm_cast_real]; push_cast
        rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    _ ≤ ((st.leftExp.factorial : ℝ) * (st.rightExp.factorial : ℝ))⁻¹ *
          (‖L‖ ^ st.leftExp * ‖R‖ ^ st.rightExp) :=
        mul_le_mul_of_nonneg_left (norm_pow_mul_pow_le_of_pos L R st.pos) (by positivity)
    _ = (‖L‖ ^ st.leftExp / (st.leftExp.factorial : ℝ)) *
          (‖R‖ ^ st.rightExp / (st.rightExp.factorial : ℝ)) := by ring

private lemma hasSum_bchPair_of_prod {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] {f : ℕ × ℕ → E} {S : E} (hf : HasSum f S) :
    HasSum (fun st : BchPair ↦ f (st.leftExp, st.rightExp)) (S - f (0, 0)) := by
  have hsub : HasSum (fun st : ℕ × ℕ ↦ f st - if st = (0, 0) then f (0, 0) else 0)
      (S - f (0, 0)) := hf.sub (hasSum_ite_eq (0, 0) (f (0, 0)))
  have hsub' : HasSum (fun st : {st : ℕ × ℕ // 0 < st.1 + st.2} ↦ f st.1) (S - f (0, 0)) := by
    refine (hasSum_subtype_iff_indicator (s := {st : ℕ × ℕ | 0 < st.1 + st.2})).2 ?_
    refine hsub.congr_fun fun ⟨s, t⟩ ↦ ?_
    by_cases h0 : (s, t) = (0, 0)
    · rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩; simp [Set.indicator]
    · have hmem : (s, t) ∈ {st : ℕ × ℕ | 0 < st.1 + st.2} := by
        simp only [Set.mem_ofPred_eq]; by_contra; exact h0 (Prod.ext (by omega) (by omega))
      rw [Set.indicator_of_mem hmem]; simp [h0]
  exact (bchPairEquiv.hasSum_iff).2 hsub'

private lemma hasSum_pairBound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    HasSum (pairBound a b) (Real.exp (a + b) - 1) := by
  let f : ℕ × ℕ → ℝ := fun st ↦
    (a ^ st.1 / (st.1.factorial : ℝ)) * (b ^ st.2 / (st.2.factorial : ℝ))
  have hf_a : HasSum (fun s : ℕ ↦ a ^ s / (s.factorial : ℝ)) (Real.exp a) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) a
  have hf_b : HasSum (fun t : ℕ ↦ b ^ t / (t.factorial : ℝ)) (Real.exp b) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) b
  have hf : HasSum f (Real.exp (a + b)) := by
    rw [Real.exp_add]
    exact hf_a.mul hf_b (hf_a.summable.mul_of_nonneg hf_b.summable
      (fun _ ↦ by positivity) (fun _ ↦ by positivity))
  have h0 : f (0, 0) = 1 := by simp [f]
  have h1 := hasSum_bchPair_of_prod hf
  rw [h0] at h1
  exact h1

private lemma hasSum_bchPairTerm {B : Type*} [NormedRing B] [NormedAlgebra ℚ B] [CompleteSpace B]
    (L R : B) :
    HasSum (fun st : BchPair ↦ bchPairTerm L R (st.leftExp, st.rightExp))
        (NormedSpace.exp L * NormedSpace.exp R - 1) ∧
      Summable (fun st : BchPair ↦ ‖bchPairTerm L R (st.leftExp, st.rightExp)‖) := by
  have hnorm : Summable fun st : BchPair ↦ ‖bchPairTerm L R (st.leftExp, st.rightExp)‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_bchPairTerm_le L R)
      (hasSum_pairBound (norm_nonneg L) (norm_nonneg R)).summable
  have hprod_has : HasSum (fun st : ℕ × ℕ ↦ bchPairTerm L R st)
      (NormedSpace.exp L * NormedSpace.exp R) := by
    have hmul := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) L).mul
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) R)
      (summable_mul_of_summable_norm (NormedSpace.norm_expSeries_summable' (𝕂 := ℚ) L)
        (NormedSpace.norm_expSeries_summable' (𝕂 := ℚ) R))
    refine hmul.congr_fun fun st ↦ ?_
    rw [bchPairTerm, smul_mul_smul_comm, ← mul_inv]
  have h0 : bchPairTerm L R (0, 0) = 1 := by simp [bchPairTerm]
  have h1 := hasSum_bchPair_of_prod hprod_has
  rw [h0] at h1
  exact ⟨h1, hnorm⟩

private lemma listProd_ofFn_eq_finsetProd {R : Type*} [CommMonoid R] :
    ∀ (k : ℕ) (f : Fin (k + 1) → R), (List.ofFn f).prod = ∏ i : Fin (k + 1), f i
  | 0, f => by simp [List.ofFn_succ]
  | k + 1, f => by
      rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ,
        listProd_ofFn_eq_finsetProd k (fun i ↦ f i.succ)]

private lemma hasSum_fin_listProd {α B : Type*} [NormedRing B] [CompleteSpace B]
    {g : α → B} {S : B} (hgn : Summable fun a ↦ ‖g a‖) (hg : HasSum g S) (k : ℕ) :
    HasSum (fun p : Fin (k + 1) → α ↦ (List.ofFn (fun i : Fin (k + 1) ↦ g (p i))).prod)
      (S ^ (k + 1)) ∧
    Summable fun p : Fin (k + 1) → α ↦ ‖(List.ofFn (fun i : Fin (k + 1) ↦ g (p i))).prod‖ := by
  induction k with
  | zero =>
    rw [pow_one]
    refine ⟨(((Equiv.funUnique (Fin 1) α).hasSum_iff).2 hg).congr_fun fun p ↦ ?_,
      (((Equiv.funUnique (Fin 1) α).summable_iff).2 hgn).congr fun p ↦ ?_⟩
    · simp [List.ofFn_succ]
    · simp [List.ofFn_succ]
  | succ k ih =>
    obtain ⟨ih_sum, ih_norm⟩ := ih
    have hmul_norm := hgn.mul_norm ih_norm
    have hmul_sum := summable_mul_of_summable_norm hgn ih_norm
    have hprod : HasSum
        (fun x : α × (Fin (k + 1) → α) ↦
          g x.1 * (List.ofFn (fun i : Fin (k + 1) ↦ g (x.2 i))).prod)
        (S ^ (k + 2)) := by
      rw [pow_succ']
      exact hg.mul ih_sum hmul_sum
    let e : (Fin (k + 2) → α) ≃ α × (Fin (k + 1) → α) :=
      (Fin.consEquiv (fun _ : Fin (k + 2) ↦ α)).symm
    refine ⟨((e.hasSum_iff).2 hprod).congr_fun fun p ↦ ?_,
      ((e.summable_iff).2 hmul_norm).congr fun p ↦ ?_⟩
    · change (List.ofFn (fun i : Fin (k + 2) ↦ g (p i))).prod =
        g (p 0) * (List.ofFn (fun i : Fin (k + 1) ↦ g (p i.succ))).prod
      rw [List.ofFn_succ, List.prod_cons]
    · change ‖g (p 0) * (List.ofFn (fun i : Fin (k + 1) ↦ g (p i.succ))).prod‖ =
        ‖(List.ofFn (fun i : Fin (k + 2) ↦ g (p i))).prod‖
      exact congrArg norm (by rw [List.ofFn_succ, List.prod_cons] :
        (List.ofFn (fun i : Fin (k + 2) ↦ g (p i))).prod = _).symm

private lemma hasSum_fin_prod_real {α : Type*} {f : α → ℝ} {r : ℝ}
    (hf0 : ∀ a, 0 ≤ f a) (hf : HasSum f r) (k : ℕ) :
    HasSum (fun p : Fin (k + 1) → α ↦ ∏ i : Fin (k + 1), f (p i)) (r ^ (k + 1)) :=
  (hasSum_fin_listProd
    (hf.summable.congr fun a ↦ (Real.norm_of_nonneg (hf0 a)).symm) hf k).1.congr_fun
    fun p ↦ (listProd_ofFn_eq_finsetProd k (fun i ↦ f (p i))).symm

private lemma hasSum_exp_sub_one_pow_div {c : ℝ} (hc0 : 0 ≤ c) (hc : c < Real.log 2) :
    HasSum (fun k : ℕ ↦ (Real.exp c - 1) ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
      (-Real.log (2 - Real.exp c)) := by
  have hr0 : 0 ≤ Real.exp c - 1 := sub_nonneg.mpr (Real.one_le_exp hc0)
  have hexp : Real.exp c < 2 :=
    (Real.exp_lt_exp.mpr hc).trans_eq (Real.exp_log two_pos)
  have habs : |Real.exp c - 1| < 1 := by rw [abs_of_nonneg hr0]; linarith
  have hlog := Real.hasSum_pow_div_log_of_abs_lt_one habs
  rw [show 1 - (Real.exp c - 1) = 2 - Real.exp c by ring] at hlog
  simpa [Nat.cast_add, Nat.cast_one] using hlog

private lemma summable_inner_of_pairBound {f : BchIndex → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf0 : ∀ kp, 0 ≤ f kp)
    (hbound : ∀ kp : BchIndex,
      f kp ≤ (((kp.1 + 1 : ℕ) : ℝ))⁻¹ * ∏ i : Fin (kp.1 + 1), pairBound a b (kp.2 i))
    (k : ℕ) : Summable (fun p : Fin (k + 1) → BchPair ↦ f ⟨k, p⟩) := by
  have hmaj : Summable fun p : Fin (k + 1) → BchPair ↦
      (((k + 1 : ℕ) : ℝ))⁻¹ * ∏ i : Fin (k + 1), pairBound a b (p i) :=
    (hasSum_fin_prod_real (pairBound_nonneg ha hb) (hasSum_pairBound ha hb)
      k).summable.mul_left (((k + 1 : ℕ) : ℝ))⁻¹
  exact Summable.of_nonneg_of_le (fun p ↦ hf0 ⟨k, p⟩) (fun p ↦ hbound ⟨k, p⟩) hmaj

private lemma summable_and_tsum_le_of_pairBound {f : BchIndex → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf0 : ∀ kp, 0 ≤ f kp)
    (hbound : ∀ kp : BchIndex,
      f kp ≤ (((kp.1 + 1 : ℕ) : ℝ))⁻¹ * ∏ i : Fin (kp.1 + 1), pairBound a b (kp.2 i))
    (hab : a + b < Real.log 2) :
    Summable f ∧ (∑' kp : BchIndex, f kp) ≤ -Real.log (2 - Real.exp (a + b)) := by
  have hinner : ∀ k : ℕ, Summable (fun p : Fin (k + 1) → BchPair ↦ f ⟨k, p⟩) :=
    summable_inner_of_pairBound ha hb hf0 hbound
  have hinner_le (k : ℕ) :
      (∑' p : Fin (k + 1) → BchPair, f ⟨k, p⟩) ≤
        (Real.exp (a + b) - 1) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
    have hreal := (hasSum_fin_prod_real (pairBound_nonneg ha hb) (hasSum_pairBound ha hb)
      k).mul_left (((k + 1 : ℕ) : ℝ))⁻¹
    rw [← div_eq_inv_mul] at hreal; rw [← hreal.tsum_eq]
    exact (hinner k).tsum_le_tsum (fun p ↦ hbound ⟨k, p⟩) hreal.summable
  have hreal := hasSum_exp_sub_one_pow_div (add_nonneg ha hb) hab
  have houter : Summable fun k : ℕ ↦ ∑' p : Fin (k + 1) → BchPair, f ⟨k, p⟩ :=
    .of_nonneg_of_le (fun k ↦ tsum_nonneg fun p ↦ hf0 ⟨k, p⟩) hinner_le hreal.summable
  have hsig : Summable f := (summable_sigma_of_nonneg hf0).2 ⟨hinner, houter⟩
  refine ⟨hsig, ?_⟩
  rw [hsig.tsum_sigma' hinner, ← hreal.tsum_eq]
  exact houter.tsum_le_tsum hinner_le hreal.summable

private lemma norm_listProd_ofFn_le {B : Type*} [NormedRing B] :
    ∀ (k : ℕ) (f : Fin (k + 1) → B), ‖(List.ofFn f).prod‖ ≤ ∏ i : Fin (k + 1), ‖f i‖
  | 0, f => by simp [List.ofFn_succ]
  | k + 1, f => by
      rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
      exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (norm_listProd_ofFn_le k (fun i ↦ f i.succ)) (norm_nonneg _))

private lemma norm_bchMultiTerm_le {B : Type*} [NormedRing B] [NormedAlgebra ℚ B]
    (L R : B) (k : ℕ) (p : Fin (k + 1) → BchPair) :
    ‖bchMultiTerm L R k p‖ ≤
      (((k + 1 : ℕ) : ℝ))⁻¹ * ∏ i : Fin (k + 1), pairBound ‖L‖ ‖R‖ (p i) := by
  unfold bchMultiTerm
  calc
    ‖(((-1 : ℚ) ^ k / ((k + 1 : ℕ) : ℚ))) •
        (List.ofFn (fun i : Fin (k + 1) ↦ bchPairTerm L R ((p i).leftExp, (p i).rightExp))).prod‖
        ≤ ‖((-1 : ℚ) ^ k / ((k + 1 : ℕ) : ℚ))‖ *
            ‖(List.ofFn (fun i : Fin (k + 1) ↦
              bchPairTerm L R ((p i).leftExp, (p i).rightExp))).prod‖ := norm_smul_le _ _
    _ = (((k + 1 : ℕ) : ℝ))⁻¹ *
          ‖(List.ofFn (fun i : Fin (k + 1) ↦
            bchPairTerm L R ((p i).leftExp, (p i).rightExp))).prod‖ := by
        rw [norm_neg_one_pow_div_succ_rat]
    _ ≤ (((k + 1 : ℕ) : ℝ))⁻¹ *
          ∏ i : Fin (k + 1), ‖bchPairTerm L R ((p i).leftExp, (p i).rightExp)‖ :=
        mul_le_mul_of_nonneg_left (norm_listProd_ofFn_le k _) (by positivity)
    _ ≤ (((k + 1 : ℕ) : ℝ))⁻¹ * ∏ i : Fin (k + 1), pairBound ‖L‖ ‖R‖ (p i) :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          (fun i _ ↦ norm_bchPairTerm_le L R (p i))) (by positivity)

/-- For every fixed outer index `k`, the BCH multi-index terms `bchMultiTerm L R k p` are
absolutely summable over `p : Fin (k + 1) → BchPair`. -/
theorem summable_norm_bchMultiTerm {B : Type*} [NormedRing B] [NormedAlgebra ℚ B]
    (L R : B) (k : ℕ) :
    Summable fun p : Fin (k + 1) → BchPair ↦ ‖bchMultiTerm L R k p‖ :=
  summable_inner_of_pairBound (f := fun kp : BchIndex ↦ ‖bchMultiTerm L R kp.1 kp.2‖)
    (norm_nonneg L) (norm_nonneg R) (fun _ ↦ norm_nonneg _)
    (fun kp ↦ norm_bchMultiTerm_le L R kp.1 kp.2) k

/-- Closed form of the `k`-th outer BCH term:
`bchOuterTerm L R k = ((-1)^k / (k + 1)) • (exp L * exp R - 1) ^ (k + 1)`. -/
theorem bchOuterTerm_eq {B : Type*} [NormedRing B] [NormedAlgebra ℚ B] [CompleteSpace B]
    (L R : B) (k : ℕ) :
    bchOuterTerm L R k =
      (((-1 : ℚ) ^ k / ((k + 1 : ℕ) : ℚ))) •
        (NormedSpace.exp L * NormedSpace.exp R - 1) ^ (k + 1) := by
  obtain ⟨hpair, hpair_norm⟩ := hasSum_bchPairTerm L R
  obtain ⟨hprod, _⟩ := hasSum_fin_listProd hpair_norm hpair k
  exact (hprod.const_smul (((-1 : ℚ) ^ k / ((k + 1 : ℕ) : ℚ)))).tsum_eq

/-- Joint absolute convergence of the full BCH multi-index series over
`BchIndex = (k : ℕ) × (Fin (k + 1) → BchPair)` whenever `‖L‖ + ‖R‖ < Real.log 2`. -/
theorem summable_norm_bchMultiTerm_sigma {B : Type*} [NormedRing B] [NormedAlgebra ℚ B]
    {L R : B} (h : ‖L‖ + ‖R‖ < Real.log 2) :
    Summable fun kp : BchIndex ↦ ‖bchMultiTerm L R kp.1 kp.2‖ :=
  (summable_and_tsum_le_of_pairBound (norm_nonneg L) (norm_nonneg R) (fun _ ↦ norm_nonneg _)
    (fun kp ↦ norm_bchMultiTerm_le L R kp.1 kp.2) h).1

/-- Sharp absolute-sum majorant for the BCH multi-index series on `‖L‖ + ‖R‖ < Real.log 2`:
`∑' kp, ‖bchMultiTerm L R kp.1 kp.2‖ ≤ -Real.log (2 - Real.exp (‖L‖ + ‖R‖))`. -/
theorem tsum_norm_bchMultiTerm_le {B : Type*} [NormedRing B] [NormedAlgebra ℚ B]
    {L R : B} (h : ‖L‖ + ‖R‖ < Real.log 2) :
    (∑' kp : BchIndex, ‖bchMultiTerm L R kp.1 kp.2‖) ≤
      -Real.log (2 - Real.exp (‖L‖ + ‖R‖)) :=
  (summable_and_tsum_le_of_pairBound (norm_nonneg L) (norm_nonneg R) (fun _ ↦ norm_nonneg _)
    (fun kp ↦ norm_bchMultiTerm_le L R kp.1 kp.2) h).2

/-- The BCH series equals `NormedSpace.log (exp L * exp R)` in every complete normed
`ℚ`-algebra. -/
theorem bchSeries_eq_log_exp_mul_exp {B : Type*} [NormedRing B] [NormedAlgebra ℚ B]
    [CompleteSpace B] (L R : B) :
    bchSeries L R = NormedSpace.log (NormedSpace.exp L * NormedSpace.exp R) := by
  rw [bchSeries, ← tsum_log_eq_normedSpace_log]
  exact tsum_congr (bchOuterTerm_eq L R)

/-- Exponential of the BCH series: `exp (bchSeries L R) = exp L * exp R` whenever
`‖L‖ + ‖R‖ < Real.log 2`. -/
theorem exp_bchSeries {B : Type*} [NormedRing B] [NormedAlgebra ℚ B] [CompleteSpace B]
    {L R : B} (h : ‖L‖ + ‖R‖ < Real.log 2) :
    NormedSpace.exp (bchSeries L R) = NormedSpace.exp L * NormedSpace.exp R := by
  rw [bchSeries_eq_log_exp_mul_exp]
  apply NormedSpace.exp_log_of_mem_ball
  rw [Metric.mem_ball, dist_eq_norm]
  have hexp : Real.exp (‖L‖ + ‖R‖) < 2 :=
    (Real.exp_lt_exp.mpr h).trans_eq (Real.exp_log two_pos)
  linarith [norm_exp_mul_exp_sub_one_le L R]

/-- Rossmann's threshold corollary: on `‖L‖ + ‖R‖ < Real.log 2 / 2`, the BCH multi-index series is
jointly absolutely convergent, sums to `NormedSpace.log (exp L * exp R)`, and satisfies
`exp (bchSeries L R) = exp L * exp R`. -/
theorem bchSeries_rossmann {B : Type*} [NormedRing B] [NormedAlgebra ℚ B] [CompleteSpace B]
    {L R : B} (h : ‖L‖ + ‖R‖ < Real.log 2 / 2) :
    Summable (fun kp : BchIndex ↦ ‖bchMultiTerm L R kp.1 kp.2‖) ∧
      bchSeries L R = NormedSpace.log (NormedSpace.exp L * NormedSpace.exp R) ∧
      NormedSpace.exp (bchSeries L R) = NormedSpace.exp L * NormedSpace.exp R := by
  have h' : ‖L‖ + ‖R‖ < Real.log 2 := by linarith [Real.log_pos one_lt_two]
  exact ⟨summable_norm_bchMultiTerm_sigma h', bchSeries_eq_log_exp_mul_exp L R, exp_bchSeries h'⟩

/-- If `L` and `R` commute and `‖L‖ + ‖R‖ < Real.log 2`, then `bchSeries L R = L + R`. -/
theorem bchSeries_of_commute {B : Type*} [NormedRing B] [NormedAlgebra ℚ B] [CompleteSpace B]
    {L R : B} (hcomm : Commute L R) (h : ‖L‖ + ‖R‖ < Real.log 2) :
    bchSeries L R = L + R := by
  rw [bchSeries_eq_log_exp_mul_exp, ← NormedSpace.exp_add_of_commute hcomm]
  exact log_exp ((norm_add_le L R).trans_lt h)

private lemma exp_eq_one_add_of_sq_eq_zero {B : Type*} [NormedRing B] [NormedAlgebra ℚ B]
    {x : B} (hx : x ^ 2 = 0) :
    NormedSpace.exp x = 1 + x := by
  have hpow : ∀ n : ℕ, 2 ≤ n → x ^ n = 0 := fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [pow_add, hx, mul_zero]
  rw [NormedSpace.exp_eq_tsum_rat]; dsimp only
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, Nat.factorial]
  · intro n hn; simp only [Finset.mem_range, not_lt] at hn; rw [hpow n hn, smul_zero]

/-- Exact BCH evaluation for step-2 nilpotent pairs satisfying `L ^ 2 = 0`, `R ^ 2 = 0`, and
`R * L = 0`: `bchSeries L R = L + R + (2⁻¹ : ℚ) • (L * R - R * L)` (valid without any norm
restriction). -/
theorem bchSeries_eq_add_half_comm_of_nilpotent {B : Type*} [NormedRing B] [NormedAlgebra ℚ B]
    [CompleteSpace B] {L R : B} (hL2 : L ^ 2 = 0) (hR2 : R ^ 2 = 0) (hRL : R * L = 0) :
    bchSeries L R = L + R + (2⁻¹ : ℚ) • (L * R - R * L) := by
  have hS : NormedSpace.exp L * NormedSpace.exp R - 1 = L + R + L * R := by
    rw [exp_eq_one_add_of_sq_eq_zero hL2, exp_eq_one_add_of_sq_eq_zero hR2]; noncomm_ring
  have hLL : L * L = 0 := by simpa [sq] using hL2
  have hRR : R * R = 0 := by simpa [sq] using hR2
  have hS2 : (L + R + L * R) ^ 2 = L * R := by
    rw [sq, show (L + R + L * R) * (L + R + L * R) = (L * L) + L * R + (L * L) * R + R * L +
      (R * R) + (R * L) * R + L * (R * L) + L * (R * R) + L * (R * L) * R by noncomm_ring]
    simp [hLL, hRR, hRL]
  have hS3 : (L + R + L * R) ^ 3 = 0 := by
    rw [pow_succ, hS2, show L * R * (L + R + L * R) =
      L * (R * L) + L * (R * R) + L * (R * L) * R by noncomm_ring]
    simp [hRR, hRL]
  have hSpow : ∀ n : ℕ, 3 ≤ n → (L + R + L * R) ^ n = 0 := fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [pow_add, hS3, mul_zero]
  rw [bchSeries, tsum_eq_sum (s := Finset.range 2)]
  · rw [Finset.sum_range_succ, Finset.sum_range_one, bchOuterTerm_eq, bchOuterTerm_eq,
      hS, pow_one, hS2, hRL, sub_zero]
    rw [show ((-1 : ℚ) ^ 0 / ((0 + 1 : ℕ) : ℚ)) = 1 by norm_num,
      show ((-1 : ℚ) ^ 1 / ((1 + 1 : ℕ) : ℚ)) = -(2⁻¹ : ℚ) by norm_num, one_smul]
    module
  · intro k hk
    rw [bchOuterTerm_eq, hS, hSpow (k + 1) (by simp at hk; omega), smul_zero]

end BCHSeries

/-! ### Homogeneous Degree Decomposition and Low-Order Lie Polynomials -/

section Homogeneous

/-- Total degree `∑ i, ((p i).leftExp + (p i).rightExp)` of a BCH multi-index tuple `p`. -/
@[expose]
def bchDegree {k : ℕ} (p : Fin (k + 1) → BchPair) : ℕ :=
  ∑ i : Fin (k + 1), ((p i).leftExp + (p i).rightExp)

private lemma add_one_le_bchDegree {k : ℕ} (p : Fin (k + 1) → BchPair) :
    k + 1 ≤ bchDegree p := by
  calc
    k + 1 = ∑ _i : Fin (k + 1), (1 : ℕ) := by simp
    _ ≤ ∑ i : Fin (k + 1), ((p i).leftExp + (p i).rightExp) :=
        Finset.sum_le_sum fun i _ ↦ (p i).pos

private def bchPairFinset (m : ℕ) : Finset BchPair :=
  ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).subtype fun st ↦ 0 < st.1 + st.2).map
    bchPairEquiv.symm.toEmbedding

private lemma mem_bchPairFinset (m : ℕ) (st : BchPair) :
    st ∈ bchPairFinset m ↔ st.leftExp ≤ m ∧ st.rightExp ≤ m := by
  simp only [bchPairFinset, Finset.mem_map, Finset.mem_subtype, Finset.mem_product,
    Finset.mem_range, Equiv.coe_toEmbedding, bchPairEquiv, Equiv.coe_fn_symm_mk]
  constructor
  · rintro ⟨⟨⟨s, t⟩, hpos⟩, ⟨hs, ht⟩, hEq⟩
    cases hEq
    exact ⟨Nat.lt_succ_iff.mp hs, Nat.lt_succ_iff.mp ht⟩
  · rintro ⟨hs, ht⟩
    exact ⟨⟨(st.leftExp, st.rightExp), st.pos⟩, ⟨Nat.lt_succ_of_le hs, Nat.lt_succ_of_le ht⟩, rfl⟩

/-- Finite set of all BCH multi-indices `(k, p) : BchIndex` of total degree `m`. -/
def bchDegFinset (m : ℕ) : Finset BchIndex :=
  ((Finset.range m).sigma fun k ↦
    Fintype.piFinset fun _ : Fin (k + 1) ↦ bchPairFinset m).filter
      fun kp ↦ bchDegree kp.2 = m

/-- Membership criterion for `bchDegFinset`: `kp ∈ bchDegFinset m ↔ bchDegree kp.2 = m`. -/
@[simp]
theorem mem_bchDegFinset (m : ℕ) (kp : BchIndex) :
    kp ∈ bchDegFinset m ↔ bchDegree kp.2 = m := by
  simp only [bchDegFinset, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
    Fintype.mem_piFinset, mem_bchPairFinset]
  refine ⟨fun h ↦ h.2, fun hdeg ↦ ⟨⟨?_, fun i ↦ ?_⟩, hdeg⟩⟩
  · have := add_one_le_bchDegree kp.2; omega
  · have hle : (kp.2 i).leftExp + (kp.2 i).rightExp ≤ bchDegree kp.2 :=
      Finset.single_le_sum (f := fun j : Fin (kp.1 + 1) ↦ (kp.2 j).leftExp + (kp.2 j).rightExp)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega

/-- Homogeneous degree-`m` component of the Baker–Campbell–Hausdorff series. -/
@[expose]
noncomputable def bchHomog {B : Type*} [Ring B] [Algebra ℚ B] (L R : B) (m : ℕ) : B :=
  ∑ kp ∈ bchDegFinset m, bchMultiTerm L R kp.1 kp.2

/-- The degree-`0` homogeneous component of the BCH series vanishes. -/
@[simp]
theorem bchHomog_zero {B : Type*} [Ring B] [Algebra ℚ B] (L R : B) :
    bchHomog L R 0 = 0 := by
  have hempty : bchDegFinset 0 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro kp hkp
    rw [mem_bchDegFinset] at hkp
    have := add_one_le_bchDegree kp.2; omega
  rw [bchHomog, hempty, Finset.sum_empty]

private def bchPairExact (d : ℕ) : Finset BchPair :=
  (bchPairFinset d).filter fun st ↦ st.leftExp + st.rightExp = d

private lemma mem_bchPairExact (d : ℕ) (st : BchPair) :
    st ∈ bchPairExact d ↔ st.leftExp + st.rightExp = d := by
  simp only [bchPairExact, Finset.mem_filter, mem_bchPairFinset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by omega, by omega⟩, h⟩⟩

private def bchSliceFinset (m k : ℕ) : Finset (Fin (k + 1) → BchPair) :=
  (Fintype.piFinset fun _ : Fin (k + 1) ↦ bchPairFinset m).filter fun p ↦ bchDegree p = m

private lemma mem_bchSliceFinset (m k : ℕ) (p : Fin (k + 1) → BchPair) :
    p ∈ bchSliceFinset m k ↔ bchDegree p = m := by
  simp only [bchSliceFinset, Finset.mem_filter, Fintype.mem_piFinset, mem_bchPairFinset]
  refine ⟨fun h ↦ h.2, fun hdeg ↦ ⟨fun i ↦ ?_, hdeg⟩⟩
  have hle : (p i).leftExp + (p i).rightExp ≤ bchDegree p :=
    Finset.single_le_sum (f := fun j : Fin (k + 1) ↦ (p j).leftExp + (p j).rightExp)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

private lemma bchHomog_eq_sum_slice {B : Type*} [Ring B] [Algebra ℚ B] (L R : B) (m : ℕ) :
    bchHomog L R m =
      ∑ k ∈ Finset.range m, ∑ p ∈ bchSliceFinset m k, bchMultiTerm L R k p := by
  have hset : bchDegFinset m = (Finset.range m).sigma (bchSliceFinset m) := by
    ext ⟨k, p⟩
    simp only [mem_bchDegFinset, Finset.mem_sigma, Finset.mem_range, mem_bchSliceFinset]
    exact ⟨fun hdeg ↦ ⟨by have := add_one_le_bchDegree p; omega, hdeg⟩, fun h ↦ h.2⟩
  rw [bchHomog, hset, Finset.sum_sigma]

private noncomputable def bchLayerSum {B : Type*} [Ring B] [Algebra ℚ B] (L R : B) (d : ℕ) : B :=
  ∑ st ∈ bchPairExact d, bchPairTerm L R (st.leftExp, st.rightExp)

private lemma bchLayerSum_one {B : Type*} [Ring B] [Algebra ℚ B] (L R : B) :
    bchLayerSum L R 1 = L + R := by
  have h : bchPairExact 1 = {⟨1, 0, by decide⟩, ⟨0, 1, by decide⟩} := by
    ext ⟨s, t, _⟩; simp only [mem_bchPairExact, Finset.mem_insert, Finset.mem_singleton,
      BchPair.mk.injEq]; omega
  rw [bchLayerSum, h, Finset.sum_pair (by decide)]; simp [bchPairTerm]

private lemma bchLayerSum_two {B : Type*} [Ring B] [Algebra ℚ B] (L R : B) :
    bchLayerSum L R 2 = (2⁻¹ : ℚ) • L ^ 2 + L * R + (2⁻¹ : ℚ) • R ^ 2 := by
  have h : bchPairExact 2 = {⟨2, 0, by decide⟩, ⟨1, 1, by decide⟩, ⟨0, 2, by decide⟩} := by
    ext ⟨s, t, _⟩; simp only [mem_bchPairExact, Finset.mem_insert, Finset.mem_singleton,
      BchPair.mk.injEq]; omega
  rw [bchLayerSum, h, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [bchPairTerm, Nat.factorial, Nat.cast_mul, Nat.cast_one,
    mul_one, one_mul, pow_zero, pow_one, inv_one, one_smul]
  norm_num; abel

private lemma bchLayerSum_three {B : Type*} [Ring B] [Algebra ℚ B] (L R : B) :
    bchLayerSum L R 3 =
      (6⁻¹ : ℚ) • L ^ 3 + (2⁻¹ : ℚ) • (L ^ 2 * R) +
        (2⁻¹ : ℚ) • (L * R ^ 2) + (6⁻¹ : ℚ) • R ^ 3 := by
  have h : bchPairExact 3 =
      {⟨3, 0, by decide⟩, ⟨2, 1, by decide⟩, ⟨1, 2, by decide⟩, ⟨0, 3, by decide⟩} := by
    ext ⟨s, t, _⟩; simp only [mem_bchPairExact, Finset.mem_insert, Finset.mem_singleton,
      BchPair.mk.injEq]; omega
  rw [bchLayerSum, h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  simp only [bchPairTerm, Nat.factorial, Nat.cast_mul, Nat.cast_one,
    mul_one, one_mul, pow_zero, pow_one]
  norm_num; abel

private lemma sum_bchSlice_zero {B : Type*} [Ring B] [Algebra ℚ B] (L R : B) (m : ℕ) :
    (∑ p ∈ bchSliceFinset m 0, bchMultiTerm L R 0 p) = bchLayerSum L R m := by
  rw [bchLayerSum]
  refine Finset.sum_nbij (fun p ↦ p 0) ?_ ?_ ?_ ?_
  · intro p hp; rw [mem_bchSliceFinset, bchDegree, Fin.sum_univ_one] at hp; rwa [mem_bchPairExact]
  · intro _ _ _ _ h; funext i; rw [Fin.eq_zero i]; exact h
  · intro st hst
    rw [Finset.mem_coe, mem_bchPairExact] at hst
    refine ⟨fun _ ↦ st, ?_, rfl⟩
    rwa [Finset.mem_coe, mem_bchSliceFinset, bchDegree, Fin.sum_univ_one]
  · intro _ _; simp [bchMultiTerm, List.ofFn_succ]

private lemma sum_bchSlice_one {B : Type*} [Ring B] [Algebra ℚ B] (L R : B) (m : ℕ)
    (S : Finset (BchPair × BchPair))
    (hS : ∀ q : BchPair × BchPair,
      q ∈ S ↔ (q.1.leftExp + q.1.rightExp) + (q.2.leftExp + q.2.rightExp) = m) :
    (∑ p ∈ bchSliceFinset m 1, bchMultiTerm L R 1 p) =
      (-(2⁻¹ : ℚ)) • ∑ q ∈ S,
        bchPairTerm L R (q.1.leftExp, q.1.rightExp) *
          bchPairTerm L R (q.2.leftExp, q.2.rightExp) := by
  rw [Finset.smul_sum]
  refine Finset.sum_nbij (fun p ↦ (p 0, p 1)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_bchSliceFinset, bchDegree, Fin.sum_univ_two] at hp
    exact (hS _).2 hp
  · intro _ _ _ _ h
    simp only [Prod.mk.injEq] at h; funext i; fin_cases i <;> [exact h.1; exact h.2]
  · intro q hq
    exact ⟨![q.1, q.2], by simp [mem_bchSliceFinset, bchDegree, Fin.sum_univ_two, (hS q).1 hq],
      by simp⟩
  · intro _ _
    rw [bchMultiTerm, show ((-1 : ℚ) ^ 1 / ((1 + 1 : ℕ) : ℚ)) = -(2⁻¹ : ℚ) by norm_num]
    simp [List.ofFn_succ]

private lemma sum_bchSlice_two_three {B : Type*} [Ring B] [Algebra ℚ B] (L R : B) :
    (∑ p ∈ bchSliceFinset 3 2, bchMultiTerm L R 2 p) =
      (3⁻¹ : ℚ) • (bchLayerSum L R 1 * bchLayerSum L R 1 * bchLayerSum L R 1) := by
  have hprod :
      bchLayerSum L R 1 * bchLayerSum L R 1 * bchLayerSum L R 1 =
        ∑ q ∈ (bchPairExact 1 ×ˢ bchPairExact 1) ×ˢ bchPairExact 1,
          bchPairTerm L R (q.1.1.leftExp, q.1.1.rightExp) *
            (bchPairTerm L R (q.1.2.leftExp, q.1.2.rightExp) *
              bchPairTerm L R (q.2.leftExp, q.2.rightExp)) := by
    rw [bchLayerSum, Finset.sum_product]; simp_rw [Finset.sum_product]
    rw [Finset.sum_mul_sum]; simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [hprod, Finset.smul_sum]
  refine Finset.sum_nbij (fun p ↦ ((p 0, p 1), p 2)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_bchSliceFinset, bchDegree, Fin.sum_univ_three] at hp
    have := (p 0).pos; have := (p 1).pos; have := (p 2).pos
    simp only [Finset.mem_product, mem_bchPairExact]; omega
  · intro _ _ _ _ h
    simp only [Prod.mk.injEq] at h; funext i
    fin_cases i <;> [exact h.1.1; exact h.1.2; exact h.2]
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_product, mem_bchPairExact] at hq
    exact ⟨![q.1.1, q.1.2, q.2],
      by simp [mem_bchSliceFinset, bchDegree, Fin.sum_univ_three, hq.1.1, hq.1.2, hq.2], by simp⟩
  · intro _ _
    rw [bchMultiTerm, show ((-1 : ℚ) ^ 2 / ((2 + 1 : ℕ) : ℚ)) = (3⁻¹ : ℚ) by norm_num]
    simp [List.ofFn_succ]

/-- Degree-1 homogeneous BCH term: `bchHomog L R 1 = L + R`. -/
theorem bchHomog_one {B : Type*} [Ring B] [Algebra ℚ B] (L R : B) :
    bchHomog L R 1 = L + R := by
  rw [bchHomog_eq_sum_slice, Finset.sum_range_one, sum_bchSlice_zero, bchLayerSum_one]

/-- Degree-2 homogeneous BCH term: `bchHomog L R 2 = (2⁻¹ : ℚ) • (L * R - R * L)`. -/
theorem bchHomog_two {B : Type*} [Ring B] [Algebra ℚ B] (L R : B) :
    bchHomog L R 2 = (2⁻¹ : ℚ) • (L * R - R * L) := by
  have h1 : (∑ p ∈ bchSliceFinset 2 1, bchMultiTerm L R 1 p) =
      (-(2⁻¹ : ℚ)) • (bchLayerSum L R 1 * bchLayerSum L R 1) := by
    rw [sum_bchSlice_one L R 2 (bchPairExact 1 ×ˢ bchPairExact 1) (fun q ↦ by
      have := q.1.pos; have := q.2.pos
      simp only [Finset.mem_product, mem_bchPairExact]; omega)]
    rw [bchLayerSum, Finset.sum_mul_sum, Finset.sum_product]
  rw [bchHomog_eq_sum_slice, Finset.sum_range_succ, Finset.sum_range_one,
    sum_bchSlice_zero, h1, bchLayerSum_one, bchLayerSum_two]
  rw [show (L + R) * (L + R) = L ^ 2 + L * R + R * L + R ^ 2 by noncomm_ring]
  module

/-- Degree-3 homogeneous BCH term:
`bchHomog L R 3 = (12⁻¹ : ℚ) • ([L, [L, R]] - [R, [L, R]])`. -/
theorem bchHomog_three {B : Type*} [Ring B] [Algebra ℚ B] (L R : B) :
    bchHomog L R 3 =
      (12⁻¹ : ℚ) • ((L * (L * R - R * L) - (L * R - R * L) * L) -
        (R * (L * R - R * L) - (L * R - R * L) * R)) := by
  have hdisj : Disjoint (bchPairExact 1 ×ˢ bchPairExact 2) (bchPairExact 2 ×ˢ bchPairExact 1) :=
    Finset.disjoint_left.2 fun q h1 h2 ↦ by
      simp only [Finset.mem_product, mem_bchPairExact] at h1 h2; omega
  have h1 : (∑ p ∈ bchSliceFinset 3 1, bchMultiTerm L R 1 p) =
      (-(2⁻¹ : ℚ)) •
        (bchLayerSum L R 1 * bchLayerSum L R 2 + bchLayerSum L R 2 * bchLayerSum L R 1) := by
    rw [sum_bchSlice_one L R 3
      ((bchPairExact 1 ×ˢ bchPairExact 2) ∪ (bchPairExact 2 ×ˢ bchPairExact 1)) (fun q ↦ by
      have := q.1.pos; have := q.2.pos
      simp only [Finset.mem_union, Finset.mem_product, mem_bchPairExact]; omega)]
    rw [Finset.sum_union hdisj, bchLayerSum, bchLayerSum, Finset.sum_mul_sum, Finset.sum_mul_sum,
      Finset.sum_product, Finset.sum_product]
  rw [bchHomog_eq_sum_slice, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    sum_bchSlice_zero, h1, sum_bchSlice_two_three,
    bchLayerSum_one, bchLayerSum_two, bchLayerSum_three]
  have h12 : (L + R) * ((2⁻¹ : ℚ) • L ^ 2 + L * R + (2⁻¹ : ℚ) • R ^ 2) =
      (2⁻¹ : ℚ) • L ^ 3 + L ^ 2 * R + (2⁻¹ : ℚ) • (L * R ^ 2) +
        (2⁻¹ : ℚ) • (R * L ^ 2) + R * L * R + (2⁻¹ : ℚ) • R ^ 3 := by
    simp only [mul_add, add_mul, mul_smul_comm, smul_add, pow_succ, pow_zero, one_mul, mul_assoc]
    abel
  have h21 : ((2⁻¹ : ℚ) • L ^ 2 + L * R + (2⁻¹ : ℚ) • R ^ 2) * (L + R) =
      (2⁻¹ : ℚ) • L ^ 3 + (2⁻¹ : ℚ) • (L ^ 2 * R) + L * R * L + L * R ^ 2 +
        (2⁻¹ : ℚ) • (R ^ 2 * L) + (2⁻¹ : ℚ) • R ^ 3 := by
    simp only [mul_add, add_mul, smul_mul_assoc, pow_succ, pow_zero, one_mul, mul_assoc]
    abel
  have h111 : (L + R) * (L + R) * (L + R) =
      L ^ 3 + L ^ 2 * R + L * R * L + L * R ^ 2 + R * L ^ 2 + R * L * R + R ^ 2 * L + R ^ 3 := by
    noncomm_ring
  have hrhs : (L * (L * R - R * L) - (L * R - R * L) * L) -
      (R * (L * R - R * L) - (L * R - R * L) * R) =
      L ^ 2 * R - (2 : ℚ) • (L * R * L) + R * L ^ 2 + L * R ^ 2 -
        (2 : ℚ) • (R * L * R) + R ^ 2 * L := by
    rw [two_smul, two_smul]; noncomm_ring
  rw [h12, h21, h111, hrhs]
  module

private lemma hasSum_degree_fiber {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] [RegularSpace E] {f : BchIndex → E} {S : E} (hf : HasSum f S) :
    HasSum (fun m : ℕ ↦ ∑ kp ∈ bchDegFinset m, f kp) S := by
  let e : ((m : ℕ) × {kp : BchIndex // bchDegree kp.2 = m}) ≃ BchIndex :=
    Equiv.sigmaFiberEquiv (fun kp : BchIndex ↦ bchDegree kp.2)
  refine ((e.hasSum_iff).2 hf).sigma fun m ↦ ?_
  let e_m : {kp : BchIndex // bchDegree kp.2 = m} ≃ {kp : BchIndex // kp ∈ bchDegFinset m} :=
    Equiv.subtypeEquivRight fun kp ↦ (mem_bchDegFinset m kp).symm
  have hfin : HasSum (fun kp : {kp : BchIndex // kp ∈ bchDegFinset m} ↦ f kp.1)
      (∑ kp ∈ bchDegFinset m, f kp) := by
    rw [← Finset.sum_attach (bchDegFinset m) f]
    exact hasSum_fintype (fun kp : {kp : BchIndex // kp ∈ bchDegFinset m} ↦ f kp.1)
  exact (e_m.hasSum_iff).2 hfin

/-- Rearrangement by total degree: on `‖L‖ + ‖R‖ < Real.log 2`, the homogeneous components
`bchHomog L R m` sum unconditionally to `bchSeries L R`. -/
theorem hasSum_bchHomog {B : Type*} [NormedRing B] [NormedAlgebra ℚ B] [CompleteSpace B]
    {L R : B} (h : ‖L‖ + ‖R‖ < Real.log 2) :
    HasSum (bchHomog L R) (bchSeries L R) := by
  have hsig : Summable fun kp : BchIndex ↦ bchMultiTerm L R kp.1 kp.2 :=
    (summable_norm_bchMultiTerm_sigma h).of_norm
  have hsum_eq : (∑' kp : BchIndex, bchMultiTerm L R kp.1 kp.2) = bchSeries L R := by
    rw [bchSeries, hsig.tsum_sigma' (fun k ↦ (summable_norm_bchMultiTerm L R k).of_norm)]
    rfl
  exact hasSum_degree_fiber (hsum_eq ▸ hsig.hasSum)

end Homogeneous

/-! ### Dynkin Nested-Commutator Series and Absolute Convergence -/

section Dynkin

/-- Right-nested Lie commutator of a word over `{L, R}` encoded as `List Bool`
(`true` denotes `L`, `false` denotes `R`):
`[] ↦ 0`, `[b] ↦ (if b then L else R)`, and
`b :: b' :: bs ↦ [a, rightNestedComm L R (b' :: bs)]`. -/
@[expose]
def rightNestedComm {B : Type*} [Ring B] (L R : B) : List Bool → B
  | [] => 0
  | [b] => if b then L else R
  | b :: b' :: bs =>
      let a := if b then L else R
      let c := rightNestedComm L R (b' :: bs)
      a * c - c * a

/-- Evaluation of `rightNestedComm` on the empty word. -/
@[simp]
theorem rightNestedComm_nil {B : Type*} [Ring B] (L R : B) :
    rightNestedComm L R [] = 0 := rfl

/-- Evaluation of `rightNestedComm` on a singleton word. -/
@[simp]
theorem rightNestedComm_singleton {B : Type*} [Ring B] (L R : B) (b : Bool) :
    rightNestedComm L R [b] = if b then L else R := rfl

/-- Evaluation of `rightNestedComm` on a word of length at least `2`. -/
@[simp]
theorem rightNestedComm_cons_cons {B : Type*} [Ring B] (L R : B) (b b' : Bool)
    (bs : List Bool) :
    rightNestedComm L R (b :: b' :: bs) =
      (if b then L else R) * rightNestedComm L R (b' :: bs) -
        rightNestedComm L R (b' :: bs) * (if b then L else R) := rfl

/-- Word in `List Bool` associated to a multi-index `p : Fin (k + 1) → BchPair`, concatenating
`(p i).leftExp` copies of `true` (`L`) followed by `(p i).rightExp` copies of `false` (`R`) for
`i = 0, ..., k`. -/
@[expose]
def bchWord {k : ℕ} (p : Fin (k + 1) → BchPair) : List Bool :=
  (List.ofFn fun i : Fin (k + 1) ↦
    List.replicate (p i).leftExp true ++ List.replicate (p i).rightExp false).flatten

/-- Dynkin nested-commutator multi-index term
`((-1)^k / ((k + 1) * deg(p) * ∏ i, s_i! * t_i!)) • rightNestedComm L R (bchWord p)`. -/
@[expose]
noncomputable def dynkinMultiTerm {B : Type*} [Ring B] [Algebra ℚ B] (L R : B) (k : ℕ)
    (p : Fin (k + 1) → BchPair) : B :=
  (((-1 : ℚ) ^ k / (((k + 1 : ℕ) : ℚ) * (bchDegree p : ℚ) *
    ∏ i : Fin (k + 1), (((p i).leftExp.factorial * (p i).rightExp.factorial : ℕ) : ℚ)))) •
    rightNestedComm L R (bchWord p)

private lemma norm_rightNestedComm_le {B : Type*} [NormedRing B] (L R : B) :
    ∀ w : List Bool,
      ‖rightNestedComm L R w‖ ≤ 2 ^ w.length * ‖L‖ ^ w.count true * ‖R‖ ^ w.count false
  | [] => by simp
  | [b] => by cases b <;> simp [pow_one] <;> linarith [norm_nonneg L, norm_nonneg R]
  | b :: b' :: bs => by
      rw [rightNestedComm_cons_cons]
      have ih := norm_rightNestedComm_le L R (b' :: bs)
      have hcomm :
          ‖(if b then L else R) * rightNestedComm L R (b' :: bs) -
              rightNestedComm L R (b' :: bs) * (if b then L else R)‖ ≤
            2 * ‖if b then L else R‖ * ‖rightNestedComm L R (b' :: bs)‖ := by
        calc
          _ ≤ ‖(if b then L else R) * rightNestedComm L R (b' :: bs)‖ +
                ‖rightNestedComm L R (b' :: bs) * (if b then L else R)‖ := norm_sub_le _ _
          _ ≤ ‖if b then L else R‖ * ‖rightNestedComm L R (b' :: bs)‖ +
                ‖rightNestedComm L R (b' :: bs)‖ * ‖if b then L else R‖ :=
              add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
          _ = 2 * ‖if b then L else R‖ * ‖rightNestedComm L R (b' :: bs)‖ := by ring
      refine hcomm.trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq ?_)
      cases b <;> (simp [List.count_cons, pow_succ]; ring)

private lemma bchWord_count_true {k : ℕ} (p : Fin (k + 1) → BchPair) :
    (bchWord p).count true = ∑ i : Fin (k + 1), (p i).leftExp := by
  rw [bchWord, List.count_flatten, List.map_ofFn, List.sum_ofFn]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [List.count_append, List.count_replicate]

private lemma bchWord_count_false {k : ℕ} (p : Fin (k + 1) → BchPair) :
    (bchWord p).count false = ∑ i : Fin (k + 1), (p i).rightExp := by
  rw [bchWord, List.count_flatten, List.map_ofFn, List.sum_ofFn]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [List.count_append, List.count_replicate]

private lemma bchWord_length {k : ℕ} (p : Fin (k + 1) → BchPair) :
    (bchWord p).length = bchDegree p := by
  rw [bchWord, bchDegree, List.length_flatten, List.map_ofFn, List.sum_ofFn]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

private lemma norm_dynkinMultiTerm_le {B : Type*} [NormedRing B] [NormedAlgebra ℚ B]
    (L R : B) (k : ℕ) (p : Fin (k + 1) → BchPair) :
    ‖dynkinMultiTerm L R k p‖ ≤
      (((k + 1 : ℕ) : ℝ))⁻¹ * ∏ i : Fin (k + 1), pairBound (2 * ‖L‖) (2 * ‖R‖) (p i) := by
  unfold dynkinMultiTerm
  let P : ℝ := ∏ i : Fin (k + 1), ((p i).leftExp.factorial : ℝ) * ((p i).rightExp.factorial : ℝ)
  have hP_pos : 0 < P := Finset.prod_pos fun _ _ ↦ by positivity
  have hdeg_pos : (1 : ℝ) ≤ (bchDegree p : ℝ) := by
    have := add_one_le_bchDegree p; exact_mod_cast (show 1 ≤ bchDegree p by omega)
  have hcoeff_norm :
      ‖((-1 : ℚ) ^ k / (((k + 1 : ℕ) : ℚ) * (bchDegree p : ℚ) *
        ∏ i : Fin (k + 1), (((p i).leftExp.factorial * (p i).rightExp.factorial : ℕ) : ℚ)))‖ =
      ((((k + 1 : ℕ) : ℝ) * (bchDegree p : ℝ) * P))⁻¹ := by
    rw [← Rat.norm_cast_real]; push_cast
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity), one_div]
  have hword_bound :
      ‖rightNestedComm L R (bchWord p)‖ ≤
        ∏ i : Fin (k + 1), (2 * ‖L‖) ^ (p i).leftExp * (2 * ‖R‖) ^ (p i).rightExp := by
    refine (norm_rightNestedComm_le L R (bchWord p)).trans_eq ?_
    rw [bchWord_length, bchWord_count_true, bchWord_count_false, bchDegree]
    simp_rw [← Finset.prod_pow_eq_pow_sum, pow_add, mul_pow, Finset.prod_mul_distrib]; ring
  have hinv_le : ((((k + 1 : ℕ) : ℝ) * (bchDegree p : ℝ) * P))⁻¹ ≤
      ((((k + 1 : ℕ) : ℝ) * P))⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    have hmul := mul_le_mul_of_nonneg_left hdeg_pos (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
    rw [mul_one] at hmul; exact mul_le_mul_of_nonneg_right hmul hP_pos.le
  calc
    _ ≤ _ * ‖rightNestedComm L R (bchWord p)‖ := norm_smul_le _ _
    _ = ((((k + 1 : ℕ) : ℝ) * (bchDegree p : ℝ) * P))⁻¹ * ‖rightNestedComm L R (bchWord p)‖ := by
        rw [hcoeff_norm]
    _ ≤ ((((k + 1 : ℕ) : ℝ) * P))⁻¹ *
          ∏ i : Fin (k + 1), (2 * ‖L‖) ^ (p i).leftExp * (2 * ‖R‖) ^ (p i).rightExp :=
        mul_le_mul hinv_le hword_bound (norm_nonneg _) (by positivity)
    _ = (((k + 1 : ℕ) : ℝ))⁻¹ * ∏ i : Fin (k + 1), pairBound (2 * ‖L‖) (2 * ‖R‖) (p i) := by
        dsimp [P, pairBound]
        rw [mul_inv, mul_assoc, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
        congr 1; exact Finset.prod_congr rfl fun _ _ ↦ by ring

/-- Joint absolute convergence of the Dynkin nested-commutator series over `BchIndex` whenever
`‖L‖ + ‖R‖ < Real.log 2 / 2`. -/
theorem summable_norm_dynkinMultiTerm_sigma {B : Type*} [NormedRing B] [NormedAlgebra ℚ B]
    {L R : B} (h : ‖L‖ + ‖R‖ < Real.log 2 / 2) :
    Summable fun kp : BchIndex ↦ ‖dynkinMultiTerm L R kp.1 kp.2‖ :=
  (summable_and_tsum_le_of_pairBound (a := 2 * ‖L‖) (b := 2 * ‖R‖) (by positivity) (by positivity)
    (fun _ ↦ norm_nonneg _) (fun kp ↦ norm_dynkinMultiTerm_le L R kp.1 kp.2) (by linarith)).1

/-- Sharp absolute-sum majorant for the Dynkin nested-commutator series on
`‖L‖ + ‖R‖ < Real.log 2 / 2`:
`∑' kp, ‖dynkinMultiTerm L R kp.1 kp.2‖ ≤ -Real.log (2 - Real.exp (2 * (‖L‖ + ‖R‖)))`. -/
theorem tsum_norm_dynkinMultiTerm_le {B : Type*} [NormedRing B] [NormedAlgebra ℚ B]
    {L R : B} (h : ‖L‖ + ‖R‖ < Real.log 2 / 2) :
    (∑' kp : BchIndex, ‖dynkinMultiTerm L R kp.1 kp.2‖) ≤
      -Real.log (2 - Real.exp (2 * (‖L‖ + ‖R‖))) := by
  simpa [show 2 * ‖L‖ + 2 * ‖R‖ = 2 * (‖L‖ + ‖R‖) by ring] using
    (summable_and_tsum_le_of_pairBound (a := 2 * ‖L‖) (b := 2 * ‖R‖) (by positivity) (by positivity)
      (fun _ ↦ norm_nonneg _) (fun kp ↦ norm_dynkinMultiTerm_le L R kp.1 kp.2) (by linarith)).2

end Dynkin

/-! ### Cubic Taylor Estimates for Exponential and Logarithm -/

section CubicTaylor

/-- For an algebra `A` over a field, with `A` a topological ring, the fourth partial sum of the
exponential series is the cubic truncation `1 + x + 2⁻¹ • x ^ 2 + 6⁻¹ • x ^ 3`. -/
theorem expSeries_partialSum_four (𝕂 : Type*) {A : Type*} [Field 𝕂] [Ring A] [Algebra 𝕂 A]
    [TopologicalSpace A] [IsTopologicalRing A] (x : A) :
    (expSeries 𝕂 A).partialSum 4 x =
      1 + x + (2⁻¹ : 𝕂) • x ^ 2 + (6⁻¹ : 𝕂) • x ^ 3 := by
  simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, expSeries_apply_eq,
    Nat.factorial]

/-- The fourth partial sum of `logSeries` is the cubic truncation
`u - 2⁻¹ • u ^ 2 + 3⁻¹ • u ^ 3`. -/
theorem logSeries_partialSum_four (𝕂 : Type*) {A : Type*} [Field 𝕂] [Ring A] [Algebra 𝕂 A]
    [TopologicalSpace A] [IsTopologicalRing A] (u : A) :
    (logSeries 𝕂 A).partialSum 4 u =
      u - (2⁻¹ : 𝕂) • u ^ 2 + (3⁻¹ : 𝕂) • u ^ 3 := by
  simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, logSeries_apply, List.ofFn_const, List.prod_replicate]
  norm_num [neg_div, neg_smul, sub_eq_add_neg]

/-- **The cubic Taylor estimate for the exponential.** In a complete normed algebra,
`exp x - (1 + x + 2⁻¹ • x ^ 2 + 6⁻¹ • x ^ 3)` is `O(‖x‖ ^ 4)` as `x → 0`. -/
theorem isBigO_exp_sub_cubic (𝕂 : Type*) {A : Type*} [NontriviallyNormedField 𝕂] [NormedRing A]
    [NormedAlgebra 𝕂 A] [CharZero 𝕂] [CompleteSpace A] [ContinuousSMul ℚ 𝕂] :
    (fun x : A ↦ exp x - (1 + x + (2⁻¹ : 𝕂) • x ^ 2 + (6⁻¹ : 𝕂) • x ^ 3))
      =O[𝓝 (0 : A)] fun x ↦ ‖x‖ ^ 4 := by
  simpa only [zero_add, expSeries_partialSum_four] using
    (exp_hasFPowerSeriesAt_zero (𝕂 := 𝕂) (𝔸 := A)).isBigO_sub_partialSum_pow 4

/-- **The cubic Taylor estimate for the Banach algebra logarithm.** The difference
`log (1 + u) - (u - 2⁻¹ • u ^ 2 + 3⁻¹ • u ^ 3)` is `O(‖u‖ ^ 4)` as `u → 0`. -/
theorem isBigO_log_one_add_sub_cubic (𝕂 : Type*) {A : Type*} [NontriviallyNormedField 𝕂]
    [NormedRing A] [NormedAlgebra 𝕂 A] [CharZero 𝕂] [CompleteSpace A] :
    (fun u : A ↦ log (1 + u) - (u - (2⁻¹ : 𝕂) • u ^ 2 + (3⁻¹ : 𝕂) • u ^ 3))
      =O[𝓝 (0 : A)] fun u ↦ ‖u‖ ^ 4 := by
  simpa only [logSeries_partialSum_four] using
    (log_hasFPowerSeriesOnBall 𝕂 A).hasFPowerSeriesAt.isBigO_sub_partialSum_pow 4

end CubicTaylor

/-! ### The Cubic Baker–Campbell–Hausdorff Truncation and Dynkin Identity -/

section CubicTrunc

variable {A : Type*} [Ring A] [Module ℝ A]

/-- The degree-`≤ 3` Baker–Campbell–Hausdorff truncation
`x + y + 2⁻¹ • [x, y] + 12⁻¹ • [x, [x, y]] - 12⁻¹ • [y, [x, y]]`, written in associative
commutators `x * y - y * x`. -/
@[expose]
noncomputable def bchCubicTrunc (x y : A) : A :=
  x + y + (2⁻¹ : ℝ) • (x * y - y * x) +
    (12⁻¹ : ℝ) • (x * (x * y - y * x) - (x * y - y * x) * x) -
    (12⁻¹ : ℝ) • (y * (x * y - y * x) - (x * y - y * x) * y)

/-- Left identity law: `bchCubicTrunc 0 y = y`. -/
@[simp]
theorem bchCubicTrunc_zero_left (y : A) : bchCubicTrunc 0 y = y := by
  simp [bchCubicTrunc]

/-- Right identity law: `bchCubicTrunc x 0 = x`. -/
@[simp]
theorem bchCubicTrunc_zero_right (x : A) : bchCubicTrunc x 0 = x := by
  simp [bchCubicTrunc]

/-- Diagonal law: `bchCubicTrunc x x = x + x`. -/
@[simp]
theorem bchCubicTrunc_self (x : A) : bchCubicTrunc x x = x + x := by
  simp [bchCubicTrunc]

/-- When `x` and `y` commute, all commutator corrections vanish and
`bchCubicTrunc x y = x + y`. -/
theorem bchCubicTrunc_of_commute {x y : A} (h : Commute x y) :
    bchCubicTrunc x y = x + y := by
  simp [bchCubicTrunc, h.eq]

/-- Negating and swapping arguments negates `bchCubicTrunc`. -/
theorem bchCubicTrunc_neg_swap (x y : A) :
    bchCubicTrunc (-y) (-x) = -bchCubicTrunc x y := by
  simp only [bchCubicTrunc, neg_mul, mul_neg, neg_neg, mul_sub, sub_mul, mul_assoc]
  module

/-- Antiautomorphic star compatibility:
`star (bchCubicTrunc x y) = bchCubicTrunc (star y) (star x)`. -/
@[simp]
theorem star_bchCubicTrunc [StarRing A] [StarModule ℝ A] (x y : A) :
    star (bchCubicTrunc x y) = bchCubicTrunc (star y) (star x) := by
  simp only [bchCubicTrunc, star_add, star_sub, star_mul, star_smul, star_trivial,
    mul_sub, sub_mul, mul_assoc]
  module

/-- **Algebraic Dynkin cubic identity.** Writing `p₁ = x + y`,
`p₂ = 2⁻¹ • x ^ 2 + x * y + 2⁻¹ • y ^ 2`, and
`p₃ = 6⁻¹ • x ^ 3 + 2⁻¹ • (x ^ 2 * y) + 2⁻¹ • (x * y ^ 2) + 6⁻¹ • y ^ 3`, the degree-`≤ 3` part
of `log (exp x * exp y)` matches `bchCubicTrunc x y` identically in any associative
`ℝ`-algebra. -/
theorem bchCubicTrunc_eq_cubic_poly [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] (x y : A) :
    let p₁ : A := x + y
    let p₂ : A := (2⁻¹ : ℝ) • x ^ 2 + x * y + (2⁻¹ : ℝ) • y ^ 2
    let p₃ : A :=
      (6⁻¹ : ℝ) • x ^ 3 + (2⁻¹ : ℝ) • (x ^ 2 * y) + (2⁻¹ : ℝ) • (x * y ^ 2) +
        (6⁻¹ : ℝ) • y ^ 3
    (p₁ + p₂ + p₃) - (2⁻¹ : ℝ) • (p₁ ^ 2 + p₁ * p₂ + p₂ * p₁) + (3⁻¹ : ℝ) • p₁ ^ 3 =
      bchCubicTrunc x y := by
  intro p₁ p₂ p₃
  simp only [p₁, p₂, p₃, bchCubicTrunc, pow_two, pow_three, add_mul, mul_add, sub_mul,
    mul_sub, mul_assoc, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul]
  norm_num; module

/-- The cubic Baker–Campbell–Hausdorff truncation agrees with the sum of the first three
homogeneous BCH components `bchHomog x y 1 + bchHomog x y 2 + bchHomog x y 3`. -/
theorem bchCubicTrunc_eq_sum_bchHomog [Algebra ℚ A] [IsScalarTower ℚ ℝ A] (x y : A) :
    bchCubicTrunc x y = bchHomog x y 1 + bchHomog x y 2 + bchHomog x y 3 := by
  rw [bchCubicTrunc, bchHomog_one, bchHomog_two, bchHomog_three]
  have hq (q : ℚ) (a : A) : q • a = (q : ℝ) • a := by
    rw [← smul_one_smul ℝ q a, Rat.smul_def, mul_one]
  simp only [hq, Rat.cast_inv, Rat.cast_ofNat, smul_sub]
  abel

end CubicTrunc

/-! ### Cubic Asymptotic Baker–Campbell–Hausdorff Expansions -/

section CubicAsymptotics

variable (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

attribute [local instance] TauCeti.normedAlgebraRatOfReal

private noncomputable def expCubicTrunc (x : A) : A :=
  1 + x + (2⁻¹ : ℝ) • x ^ 2 + (6⁻¹ : ℝ) • x ^ 3

omit [CompleteSpace A] in
private lemma exp_mul_exp_sub_cubic_eq (x y : A) :
    exp x * exp y - 1 - (x + y) - ((2⁻¹ : ℝ) • x ^ 2 + x * y + (2⁻¹ : ℝ) • y ^ 2) -
        ((6⁻¹ : ℝ) • x ^ 3 + (2⁻¹ : ℝ) • (x ^ 2 * y) + (2⁻¹ : ℝ) • (x * y ^ 2) +
          (6⁻¹ : ℝ) • y ^ 3) =
      (exp x - expCubicTrunc A x) * exp y + expCubicTrunc A x * (exp y - expCubicTrunc A y) +
        (x * ((6⁻¹ : ℝ) • y ^ 3) +
          (2⁻¹ : ℝ) • x ^ 2 * ((2⁻¹ : ℝ) • y ^ 2 + (6⁻¹ : ℝ) • y ^ 3) +
          (6⁻¹ : ℝ) • x ^ 3 * (y + (2⁻¹ : ℝ) • y ^ 2 + (6⁻¹ : ℝ) • y ^ 3)) := by
  have hcancel : (exp x - expCubicTrunc A x) * exp y +
      expCubicTrunc A x * (exp y - expCubicTrunc A y) =
      exp x * exp y - expCubicTrunc A x * expCubicTrunc A y := by
    simp only [sub_mul, mul_sub]; abel
  rw [hcancel]
  suffices hpoly :
      expCubicTrunc A x * expCubicTrunc A y - 1 - (x + y) -
          ((2⁻¹ : ℝ) • x ^ 2 + x * y + (2⁻¹ : ℝ) • y ^ 2) -
          ((6⁻¹ : ℝ) • x ^ 3 + (2⁻¹ : ℝ) • (x ^ 2 * y) + (2⁻¹ : ℝ) • (x * y ^ 2) +
            (6⁻¹ : ℝ) • y ^ 3) =
        x * ((6⁻¹ : ℝ) • y ^ 3) +
          (2⁻¹ : ℝ) • x ^ 2 * ((2⁻¹ : ℝ) • y ^ 2 + (6⁻¹ : ℝ) • y ^ 3) +
          (6⁻¹ : ℝ) • x ^ 3 * (y + (2⁻¹ : ℝ) • y ^ 2 + (6⁻¹ : ℝ) • y ^ 3) by
    rw [← hpoly]; abel
  simp only [expCubicTrunc, pow_two, pow_three, add_mul, mul_add, one_mul, mul_one, mul_assoc,
    smul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
  norm_num; module

omit [CompleteSpace A] in
private lemma isBigO_quartic_poly_remainder :
    (fun p : A × A ↦ p.1 * ((6⁻¹ : ℝ) • p.2 ^ 3) +
        (2⁻¹ : ℝ) • p.1 ^ 2 * ((2⁻¹ : ℝ) • p.2 ^ 2 + (6⁻¹ : ℝ) • p.2 ^ 3) +
        (6⁻¹ : ℝ) • p.1 ^ 3 * (p.2 + (2⁻¹ : ℝ) • p.2 ^ 2 + (6⁻¹ : ℝ) • p.2 ^ 3))
      =O[𝓝 ((0, 0) : A × A)] fun p ↦ ‖p‖ ^ 4 := by
  have h1 : (fun p : A × A ↦ p.1) =O[𝓝 ((0, 0) : A × A)] fun p ↦ ‖p‖ := isBigO_fst_prod'.norm_right
  have h2 : (fun p : A × A ↦ p.2) =O[𝓝 ((0, 0) : A × A)] fun p ↦ ‖p‖ := isBigO_snd_prod'.norm_right
  have h2_1 : (fun p : A × A ↦ ‖p‖ ^ 2) =O[𝓝 ((0, 0) : A × A)] fun p ↦ ‖p‖ :=
    (isBigO_norm_pow_norm_pow_nhds_zero_of_le (E := A × A) (show 1 ≤ 2 by norm_num)).congr'
      EventuallyEq.rfl (.of_forall fun _ ↦ pow_one _)
  have h3_2 : (fun p : A × A ↦ ‖p‖ ^ 3) =O[𝓝 ((0, 0) : A × A)] fun p ↦ ‖p‖ ^ 2 :=
    isBigO_norm_pow_norm_pow_nhds_zero_of_le (E := A × A) (show 2 ≤ 3 by norm_num)
  have ht1 : (fun p : A × A ↦ p.1 * ((6⁻¹ : ℝ) • p.2 ^ 3))
      =O[𝓝 ((0, 0) : A × A)] fun p ↦ ‖p‖ ^ 4 :=
    (h1.mul ((h2.pow 3).const_smul_left (6⁻¹ : ℝ))).congr' EventuallyEq.rfl
      (.of_forall fun _ ↦ by ring)
  have ht2 : (fun p : A × A ↦
        (2⁻¹ : ℝ) • p.1 ^ 2 * ((2⁻¹ : ℝ) • p.2 ^ 2 + (6⁻¹ : ℝ) • p.2 ^ 3))
      =O[𝓝 ((0, 0) : A × A)] fun p ↦ ‖p‖ ^ 4 :=
    (((h1.pow 2).const_smul_left (2⁻¹ : ℝ)).mul
      (((h2.pow 2).const_smul_left (2⁻¹ : ℝ)).add
        (((h2.pow 3).const_smul_left (6⁻¹ : ℝ)).trans h3_2))).congr' EventuallyEq.rfl
      (.of_forall fun _ ↦ by ring)
  have ht3 : (fun p : A × A ↦
        (6⁻¹ : ℝ) • p.1 ^ 3 * (p.2 + (2⁻¹ : ℝ) • p.2 ^ 2 + (6⁻¹ : ℝ) • p.2 ^ 3))
      =O[𝓝 ((0, 0) : A × A)] fun p ↦ ‖p‖ ^ 4 :=
    (((h1.pow 3).const_smul_left (6⁻¹ : ℝ)).mul
      ((h2.add (((h2.pow 2).const_smul_left (2⁻¹ : ℝ)).trans h2_1)).add
        (((h2.pow 3).const_smul_left (6⁻¹ : ℝ)).trans (h3_2.trans h2_1)))).congr'
      EventuallyEq.rfl (.of_forall fun _ ↦ by ring)
  exact (ht1.add ht2).add ht3

private lemma isBigO_exp_cubic_remainder_mul :
    (fun p : A × A ↦ (exp p.1 - expCubicTrunc A p.1) * exp p.2 +
        expCubicTrunc A p.1 * (exp p.2 - expCubicTrunc A p.2))
      =O[𝓝 ((0, 0) : A × A)] fun p ↦ ‖p‖ ^ 4 := by
  have hexpFst : (fun p : A × A ↦ exp p.1 - expCubicTrunc A p.1)
      =O[𝓝 ((0, 0) : A × A)] fun p ↦ ‖p‖ ^ 4 :=
    ((isBigO_exp_sub_cubic ℝ (A := A)).comp_tendsto (continuous_fst.tendsto' _ _ rfl)).trans
      (isBigO_fst_prod'.norm_right.norm_left.pow 4)
  have hexpSnd : (fun p : A × A ↦ exp p.2 - expCubicTrunc A p.2)
      =O[𝓝 ((0, 0) : A × A)] fun p ↦ ‖p‖ ^ 4 :=
    ((isBigO_exp_sub_cubic ℝ (A := A)).comp_tendsto (continuous_snd.tendsto' _ _ rfl)).trans
      (isBigO_snd_prod'.norm_right.norm_left.pow 4)
  have hbddExp : (fun p : A × A ↦ exp p.2) =O[𝓝 ((0, 0) : A × A)] fun _ ↦ (1 : ℝ) :=
    ((tendsto_exp_nhds_zero_nhds_one ℝ (A := A)).comp
      (continuous_snd.tendsto' _ _ rfl)).isBigO_one ℝ
  have hbddTrunc : (fun p : A × A ↦ expCubicTrunc A p.1)
      =O[𝓝 ((0, 0) : A × A)] fun _ ↦ (1 : ℝ) :=
    Tendsto.isBigO_one ℝ (c := (1 : A)) (by
      have hc : Continuous fun p : A × A ↦ expCubicTrunc A p.1 := by
        simp only [expCubicTrunc]; fun_prop
      simpa [expCubicTrunc] using hc.tendsto' ((0, 0) : A × A) 1 (by simp [expCubicTrunc]))
  exact (show (fun p : A × A ↦ (exp p.1 - expCubicTrunc A p.1) * exp p.2)
      =O[𝓝 ((0, 0) : A × A)] fun p ↦ ‖p‖ ^ 4 by simpa using hexpFst.mul hbddExp).add
    (show (fun p : A × A ↦ expCubicTrunc A p.1 * (exp p.2 - expCubicTrunc A p.2))
      =O[𝓝 ((0, 0) : A × A)] fun p ↦ ‖p‖ ^ 4 by simpa using hbddTrunc.mul hexpSnd)

/-- **The cubic Taylor estimate for `exp x * exp y - 1`.** Multiplying the two cubic truncations
of the exponential leaves monomials of degree at least four. -/
theorem isBigO_exp_mul_exp_sub_one_sub_cubic :
    (fun p : A × A ↦ exp p.1 * exp p.2 - 1 - (p.1 + p.2) -
        ((2⁻¹ : ℝ) • p.1 ^ 2 + p.1 * p.2 + (2⁻¹ : ℝ) • p.2 ^ 2) -
        ((6⁻¹ : ℝ) • p.1 ^ 3 + (2⁻¹ : ℝ) • (p.1 ^ 2 * p.2) +
          (2⁻¹ : ℝ) • (p.1 * p.2 ^ 2) + (6⁻¹ : ℝ) • p.2 ^ 3))
      =O[𝓝 ((0, 0) : A × A)] fun p ↦ ‖p‖ ^ 4 :=
  ((isBigO_exp_cubic_remainder_mul A).add (isBigO_quartic_poly_remainder A)).congr'
    (.of_forall fun p ↦ (exp_mul_exp_sub_cubic_eq A p.1 p.2).symm) EventuallyEq.rfl

private lemma tendsto_exp_mul_exp_nhds_one :
    Tendsto (fun p : A × A ↦ exp p.1 * exp p.2) (𝓝 ((0, 0) : A × A)) (𝓝 (1 : A)) := by
  have h0 := tendsto_exp_nhds_zero_nhds_one ℝ (A := A)
  simpa only [Function.comp_def, exp_zero, mul_one] using
    (h0.comp (continuous_fst.tendsto' ((0, 0) : A × A) 0 rfl)).mul
      (h0.comp (continuous_snd.tendsto' ((0, 0) : A × A) 0 rfl))

/-- **The cubic Baker–Campbell–Hausdorff expansion.** Near the origin in any real Banach
algebra, `log (exp x * exp y) - bchCubicTrunc x y` is `O(‖(x, y)‖ ^ 4)`. -/
theorem isBigO_log_exp_mul_exp_sub_bchCubicTrunc :
    (fun p : A × A ↦ log (exp p.1 * exp p.2) - bchCubicTrunc p.1 p.2)
      =O[𝓝 ((0, 0) : A × A)] fun p ↦ ‖p‖ ^ 4 := by
  let R₀ : ℝ := Real.log 2 / 4
  have hR₀ : 0 < R₀ := by dsimp [R₀]; linarith [Real.log_pos one_lt_two]
  have h2R₀ : R₀ + R₀ < Real.log 2 := by dsimp [R₀]; linarith [Real.log_pos one_lt_two]
  let M : BchIndex → ℝ := fun kp ↦
    (((kp.1 + 1 : ℕ) : ℝ))⁻¹ * ∏ i : Fin (kp.1 + 1), pairBound R₀ R₀ (kp.2 i)
  have hM0 : ∀ kp, 0 ≤ M kp := fun kp ↦
    mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ pairBound_nonneg hR₀.le hR₀.le _)
  obtain ⟨hMsig, hMle⟩ := summable_and_tsum_le_of_pairBound hR₀.le hR₀.le hM0 (fun _ ↦ le_rfl) h2R₀
  have hMdeg := hasSum_degree_fiber hMsig.hasSum
  have : IsScalarTower ℚ ℝ A :=
    IsScalarTower.of_algebraMap_smul fun q a ↦ by
      rw [← smul_one_smul ℝ q a]; simp [Algebra.smul_def]
  rw [Asymptotics.isBigO_iff]
  refine ⟨(R₀ ^ 4)⁻¹ * (-Real.log (2 - Real.exp (R₀ + R₀))), ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds ((0, 0) : A × A) hR₀] with p hp
  have hpR : ‖p‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_eq_norm, Prod.mk_zero_zero] using hp
  have hxy : ‖p.1‖ + ‖p.2‖ < Real.log 2 := by
    linarith [(norm_fst_le p).trans hpR, (norm_snd_le p).trans hpR]
  have htail : HasSum (fun m : ℕ ↦ bchHomog p.1 p.2 (m + 4))
      (log (exp p.1 * exp p.2) - bchCubicTrunc p.1 p.2) := by
    have hfull : HasSum (bchHomog p.1 p.2) (log (exp p.1 * exp p.2)) := by
      rw [← bchSeries_eq_log_exp_mul_exp]; exact hasSum_bchHomog hxy
    have hsub := (hasSum_nat_add_iff' 4).2 hfull
    have hsum4 : ∑ i ∈ Finset.range 4, bchHomog p.1 p.2 i = bchCubicTrunc p.1 p.2 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        bchHomog_zero, bchCubicTrunc_eq_sum_bchHomog]
    rwa [hsum4] at hsub
  let s : ℝ := ‖p‖ / R₀
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := (div_le_one hR₀).2 hpR
  have hpair_le (st : BchPair) :
      pairBound ‖p.1‖ ‖p.2‖ st ≤ s ^ (st.leftExp + st.rightExp) * pairBound R₀ R₀ st := by
    have hsr : s * R₀ = ‖p‖ := div_mul_cancel₀ _ hR₀.ne'
    have ha := pow_le_pow_left₀ (norm_nonneg p.1) (hsr.symm ▸ norm_fst_le p) st.leftExp
    have hb := pow_le_pow_left₀ (norm_nonneg p.2) (hsr.symm ▸ norm_snd_le p) st.rightExp
    unfold pairBound
    calc
      _ ≤ ((s * R₀) ^ st.leftExp / (st.leftExp.factorial : ℝ)) *
            ((s * R₀) ^ st.rightExp / (st.rightExp.factorial : ℝ)) :=
          mul_le_mul (div_le_div_of_nonneg_right ha (by positivity))
            (div_le_div_of_nonneg_right hb (by positivity)) (by positivity) (by positivity)
      _ = s ^ (st.leftExp + st.rightExp) * ((R₀ ^ st.leftExp / (st.leftExp.factorial : ℝ)) *
            (R₀ ^ st.rightExp / (st.rightExp.factorial : ℝ))) := by
          rw [mul_pow, mul_pow, pow_add]; ring
  have hterm_le (m : ℕ) :
      ‖bchHomog p.1 p.2 (m + 4)‖ ≤ s ^ 4 * ∑ kp ∈ bchDegFinset (m + 4), M kp := by
    rw [bchHomog, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun kp hkp ↦ ?_)
    have hdeg : bchDegree kp.2 = m + 4 := (mem_bchDegFinset (m + 4) kp).1 hkp
    have hprod : ∏ i : Fin (kp.1 + 1), pairBound ‖p.1‖ ‖p.2‖ (kp.2 i) ≤
        s ^ 4 * ∏ i : Fin (kp.1 + 1), pairBound R₀ R₀ (kp.2 i) := by
      calc
        _ ≤ ∏ i : Fin (kp.1 + 1),
              (s ^ ((kp.2 i).leftExp + (kp.2 i).rightExp) * pairBound R₀ R₀ (kp.2 i)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ pairBound_nonneg (norm_nonneg _) (norm_nonneg _) _)
              (fun i _ ↦ hpair_le (kp.2 i))
        _ = s ^ (bchDegree kp.2) * ∏ i : Fin (kp.1 + 1), pairBound R₀ R₀ (kp.2 i) := by
            rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; rfl
        _ ≤ s ^ 4 * ∏ i : Fin (kp.1 + 1), pairBound R₀ R₀ (kp.2 i) :=
            mul_le_mul_of_nonneg_right (hdeg ▸ pow_le_pow_of_le_one hs0 hs1 (by omega))
              (Finset.prod_nonneg fun _ _ ↦ pairBound_nonneg hR₀.le hR₀.le _)
    calc
      ‖bchMultiTerm p.1 p.2 kp.1 kp.2‖
          ≤ (((kp.1 + 1 : ℕ) : ℝ))⁻¹ * ∏ i : Fin (kp.1 + 1), pairBound ‖p.1‖ ‖p.2‖ (kp.2 i) :=
          norm_bchMultiTerm_le p.1 p.2 kp.1 kp.2
      _ ≤ (((kp.1 + 1 : ℕ) : ℝ))⁻¹ * (s ^ 4 * ∏ i : Fin (kp.1 + 1), pairBound R₀ R₀ (kp.2 i)) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = s ^ 4 * M kp := by dsimp [M]; ring
  have hMtail := ((hasSum_nat_add_iff' 4).2 hMdeg).mul_left (s ^ 4)
  have hsub_le : (∑' kp : BchIndex, M kp) - ∑ i ∈ Finset.range 4, ∑ kp ∈ bchDegFinset i, M kp ≤
      -Real.log (2 - Real.exp (R₀ + R₀)) :=
    (sub_le_self _ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun kp _ ↦ hM0 kp)).trans hMle
  calc
    ‖log (exp p.1 * exp p.2) - bchCubicTrunc p.1 p.2‖
        = ‖∑' m : ℕ, bchHomog p.1 p.2 (m + 4)‖ := by rw [htail.tsum_eq]
    _ ≤ s ^ 4 * ((∑' kp : BchIndex, M kp) - ∑ i ∈ Finset.range 4, ∑ kp ∈ bchDegFinset i, M kp) :=
        tsum_of_norm_bounded hMtail hterm_le
    _ ≤ s ^ 4 * (-Real.log (2 - Real.exp (R₀ + R₀))) :=
        mul_le_mul_of_nonneg_left hsub_le (by positivity)
    _ = (R₀ ^ 4)⁻¹ * (-Real.log (2 - Real.exp (R₀ + R₀))) * ‖‖p‖ ^ 4‖ := by
        rw [Real.norm_of_nonneg (by positivity), div_pow, div_eq_mul_inv]; ring

/-- The cubic Baker–Campbell–Hausdorff expansion holds for every representative of the local
Baker–Campbell–Hausdorff germ `localBCH A`. -/
theorem isBigO_sub_bchCubicTrunc_of_coe_eq_localBCH (f : A × A → A)
    (hf : (↑f : Germ (𝓝 ((0, 0) : A × A)) A) = localBCH A) :
    (fun p : A × A ↦ f p - bchCubicTrunc p.1 p.2)
      =O[𝓝 ((0, 0) : A × A)] fun p ↦ ‖p‖ ^ 4 := by
  rw [localBCH_def, Germ.coe_eq] at hf
  exact (isBigO_log_exp_mul_exp_sub_bchCubicTrunc A).congr'
    (hf.symm.sub EventuallyEq.rfl) EventuallyEq.rfl

/-- **The cubic multiplicative Baker–Campbell–Hausdorff product formula.** Near the origin in
any real Banach algebra, `exp x * exp y - exp (bchCubicTrunc x y)` is `O(‖(x, y)‖ ^ 4)`. -/
theorem isBigO_exp_mul_exp_sub_exp_bchCubicTrunc :
    (fun p : A × A ↦ exp p.1 * exp p.2 - exp (bchCubicTrunc p.1 p.2))
      =O[𝓝 ((0, 0) : A × A)] fun p ↦ ‖p‖ ^ 4 := by
  have hlog : Tendsto (fun p : A × A ↦ log (exp p.1 * exp p.2))
      (𝓝 ((0, 0) : A × A)) (𝓝 (0 : A)) := by
    simpa only [Function.comp_def, log_one] using
      (analyticAt_log_one ℝ A).continuousAt.tendsto.comp (tendsto_exp_mul_exp_nhds_one A)
  have hbch : Tendsto (fun p : A × A ↦ bchCubicTrunc p.1 p.2)
      (𝓝 ((0, 0) : A × A)) (𝓝 (0 : A)) := by
    have hc : Continuous fun p : A × A ↦ bchCubicTrunc p.1 p.2 := by
      simp only [bchCubicTrunc]; fun_prop
    simpa using hc.tendsto' ((0, 0) : A × A) 0 (by simp)
  have hstrict :
      (fun p : A × A ↦ exp (log (exp p.1 * exp p.2)) - exp (bchCubicTrunc p.1 p.2))
        =O[𝓝 ((0, 0) : A × A)]
      fun p : A × A ↦ log (exp p.1 * exp p.2) - bchCubicTrunc p.1 p.2 := by
    simpa only [Function.comp_def] using
      (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A)).isBigO_sub.comp_tendsto
        (hlog.prodMk_nhds hbch)
  have hexplog : (fun p : A × A ↦ exp (log (exp p.1 * exp p.2)))
      =ᶠ[𝓝 ((0, 0) : A × A)] fun p : A × A ↦ exp p.1 * exp p.2 :=
    (tendsto_exp_mul_exp_nhds_one A).eventually (eventually_exp_log A)
  exact (hstrict.trans (isBigO_log_exp_mul_exp_sub_bchCubicTrunc A)).congr'
    (hexplog.sub EventuallyEq.rfl) EventuallyEq.rfl

end CubicAsymptotics

/-! ### Non-Degenerate Matrix and Operator Witnesses -/

section Witness

private lemma noncomm_and_cubic_ne_zero {A : Type*} [Ring A] [Module ℝ A] {x y : A}
    (hxy : x * y = y) (hyx : y * x = 0) (hyy : y * y = 0) (hy : y ≠ 0) :
    x * y ≠ y * x ∧ bchCubicTrunc x y - (x + y + (2⁻¹ : ℝ) • (x * y - y * x)) ≠ 0 := by
  refine ⟨fun h ↦ hy (hxy.symm.trans (h.trans hyx)), fun h ↦ ?_⟩
  have hcomm : x * y - y * x = y := by rw [hxy, hyx, sub_zero]
  have hdiff : bchCubicTrunc x y - (x + y + (2⁻¹ : ℝ) • (x * y - y * x)) = (12⁻¹ : ℝ) • y := by
    rw [bchCubicTrunc, hcomm, hxy, hyx, sub_zero, hyy, sub_self, smul_zero, sub_zero]; abel
  exact smul_ne_zero (by norm_num : (12⁻¹ : ℝ) ≠ 0) hy (hdiff.symm.trans h)

-- Non-degenerate cubic commutator witness on `Matrix (Fin 2) (Fin 2) ℝ`.
example :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    X * Y ≠ Y * X ∧ bchCubicTrunc X Y - (X + Y + (2⁻¹ : ℝ) • (X * Y - Y * X)) ≠ 0 := by
  intro X Y
  refine noncomm_and_cubic_ne_zero ?_ ?_ ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [X, Y, Matrix.mul_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [X, Y, Matrix.mul_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Y, Matrix.mul_apply]
  · intro h; have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h; simp [Y] at h01

-- Non-degenerate Banach-algebra witness on `(Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)`.
example :
    let e₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let T₁ : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).smulRight e₀
    let T₂ : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).smulRight e₀
    T₁ * T₂ ≠ T₂ * T₁ ∧
      bchCubicTrunc T₁ T₂ - (T₁ + T₂ + (2⁻¹ : ℝ) • (T₁ * T₂ - T₂ * T₁)) ≠ 0 ∧
      (fun p : ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) × ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) ↦
        log (exp p.1 * exp p.2) - bchCubicTrunc p.1 p.2)
        =O[𝓝 (0, 0)] fun p ↦ ‖p‖ ^ 4 := by
  intro e₀ T₁ T₂
  have h := noncomm_and_cubic_ne_zero (x := T₁) (y := T₂)
    (by ext v i; simp [T₁, T₂, e₀]) (by ext v i; simp [T₁, T₂, e₀])
    (by ext v i; simp [T₂, e₀]) (fun h0 ↦ by
      have hv := congr_arg (fun L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) ↦ L (fun _ ↦ 1) 0) h0
      simp [T₂, e₀] at hv)
  exact ⟨h.1, h.2, isBigO_log_exp_mul_exp_sub_bchCubicTrunc ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))⟩

end Witness

end PaperLib.NormedSpace

end
