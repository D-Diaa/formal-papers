/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MellinTransform.Plancherel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The $b$-Line Weighted Sobolev Space $W_b^{2N, 2}(\mathbb{R}_{>0})$

This module defines the $b$-line weighted Sobolev Hilbert space $W_b^{2N, 2}(\mathbb{R}_{>0})$
for $b \in \mathbb{R}$ and $N \in \mathbb{N}$ directly on canonical `MeasureTheory.Lp ℂ 2` over
the canonical multiplicative Haar measure `MeasureTheory.mellinMeasure 0` ($dt/t$) weighted by the
$b$-line Sobolev polynomial weight
$$w_{b, N}(t) = t^{2b} \sum_{k=0}^{N} (\log t)^{2k},$$
and establishes under standard Lean axioms:

* the $b$-line weighted Sobolev measure $\mu_{b, N} = w_{b, N} \, d(\mathrm{mellinMeasure}\; 0)$
  (which coincides with `MeasureTheory.mellinMeasure b` when $N = 0$), and its exact logarithmic
  pullback under $t = e^\xi$ to the additive weight $\sum_{k=0}^N \xi^{2k} \, d\xi$ on $\mathbb{R}$;
* the equivalent smooth weight $w^{\mathrm{sm}}_{b, N}(t) = t^{2b} (1 + (\log t)^2)^N$ and the
  explicit two-sided norm comparison between the sum-of-powers weight and the binomial weight;
* the individual seminorms
  $\|\phi\|_{b, k} = (\int_0^\infty |\phi(t) (\log t)^k|^2 t^{2b} dt/t)^{1/2}$
  for $0 \le k \le N$, showing that $\|f\|_{W_b^{2N,2}}^2 = \sum_{k=0}^N \|f\|_{b, k}^2$;
* the unitary logarithmic exponential isomorphism
  `PaperLib.HardySobolev.bLineSobolevLogEquiv :
    BLineSobolevSpace b N ≃ₗᵢ[ℂ] Lp ℂ 2 (logPolyMeasure N)`
  sending $f(t) \mapsto e^{b \xi} f(e^\xi)$;
* a general `Lp ℂ 2 μ` indicator multiplication projection API
  `PaperLib.HardySobolev.lpIndicatorProj` and closed support subspace
  `PaperLib.HardySobolev.lpSupportSubmodule` on an arbitrary measurable space `(α, μ)`, yielding
  a split short exact sequence
  $$0 \to L^2(A, \mu) \to L^2(E, \mu) \to L^2(B, \mu) \to 0$$
  for any essentially disjoint measurable decomposition $E =_{\mu\text{-a.e.}} A \cup B$ with
  $A, B \subseteq E$, together with specializations to `BLineSobolevSpace b N`.

## Main definitions

* `PaperLib.HardySobolev.bLinePolyWeight`, `PaperLib.HardySobolev.bLineSobolevSmoothWeight`:
  the $b$-line Sobolev weight $t^{2b} \sum_{k=0}^N (\log t)^{2k}$ and its equivalent smooth weight
  $t^{2b} (1 + (\log t)^2)^N$.
* `PaperLib.HardySobolev.bLinePolyMeasure`, `PaperLib.HardySobolev.logPolyWeight`,
  `PaperLib.HardySobolev.logPolyMeasure`: the $b$-line Sobolev measure on $(0, \infty)$ and its
  logarithmic pullback on $\mathbb{R}$.
* `PaperLib.HardySobolev.BLineSobolevSpace`: the Hilbert space
  $W_b^{2N, 2}(\mathbb{R}_{>0}) = L^2(\mu_{b, N})$.
* `PaperLib.HardySobolev.bLineSobolevSeminormSq`, `PaperLib.HardySobolev.bLineSobolevSeminorm`:
  the $k$-th seminorm $\|\cdot\|_{b, k}$ for $0 \le k \le N$.
* `PaperLib.HardySobolev.bLineSobolevLogEquiv`: unitary isomorphism
  `BLineSobolevSpace b N ≃ₗᵢ[ℂ] Lp ℂ 2 (logPolyMeasure N)`.
* `PaperLib.HardySobolev.lpIndicatorProj`, `PaperLib.HardySobolev.lpSupportSubmodule`,
  `PaperLib.HardySobolev.lpSupportIncl`, `PaperLib.HardySobolev.lpSupportProj`: general
  indicator multiplication projections, closed support subspaces, and split short exact sequences on
  `Lp ℂ 2 μ`.
* `PaperLib.HardySobolev.bLineSobolevIndicatorProj`,
  `PaperLib.HardySobolev.bLineSobolevSupportSubmodule`: specializations to `BLineSobolevSpace b N`.

## Main results

* `PaperLib.HardySobolev.bLinePolyMeasure_zero_eq_mellinMeasure`: identification of
  `bLinePolyMeasure b 0` with `MeasureTheory.mellinMeasure b`.
* `PaperLib.HardySobolev.norm_sq_eq_sum_bLineSobolevSeminormSq`: exact decomposition
  $\|f\|_{W_b^{2N,2}}^2 = \sum_{k=0}^N \|f\|_{b, k}^2$.
* `PaperLib.HardySobolev.norm_sq_logPolyMeasure_eq_sum`: exact decomposition on
  `Lp ℂ 2 (logPolyMeasure N)`.
* `PaperLib.HardySobolev.lpIndicatorProj_eq_add_of_ae_partition`,
  `PaperLib.HardySobolev.ker_lpSupportProj_eq_range_lpSupportIncl`,
  `PaperLib.HardySobolev.isOpenMap_lpSupportProj`: general operator decomposition and split short
  exact sequence for essentially disjoint measurable subsets.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2010. DOI: `10.1007/978-0-387-70914-7`.
* P. L. Butzer and S. Jansche, *A Direct Approach to the Mellin Transform*, J. Fourier Anal. Appl.
  3 (1997), 325–376. DOI: `10.1007/bf02649101`.
* R. Meyer, *On a representation of the idele class group related to primes and zeros of
  $L$-functions*, Duke Math. J. 127 (2005), 519–595. DOI: `10.1215/s0012-7094-04-12734-4`.
* H. Triebel, *Theory of Function Spaces*, Birkhäuser / Springer, 1983.
  DOI: `10.1007/978-3-0346-0416-1`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace PaperLib.HardySobolev

/-! ### Multiplicative Haar measure and $b$-line Sobolev weights -/

section WeightsAndMeasures

/-- The sum-of-even-powers logarithmic weight $\sum_{k=0}^N \xi^{2k}$ on $\mathbb{R}$. -/
def logPolyWeight (N : ℕ) (ξ : ℝ) : ℝ :=
  ∑ k ∈ range (N + 1), ξ ^ (2 * k)

theorem logPolyWeight_def (N : ℕ) (ξ : ℝ) :
    logPolyWeight N ξ = ∑ k ∈ range (N + 1), ξ ^ (2 * k) := by rfl

@[simp]
theorem logPolyWeight_zero (ξ : ℝ) : logPolyWeight 0 ξ = 1 := by
  simp [logPolyWeight]

/-- Pointwise unit lower bound `1 ≤ logPolyWeight N ξ`. -/
theorem one_le_logPolyWeight (N : ℕ) (ξ : ℝ) : 1 ≤ logPolyWeight N ξ := by
  rw [logPolyWeight_def]
  have h0 : 0 ∈ range (N + 1) := mem_range.mpr (Nat.succ_pos N)
  calc
    (1 : ℝ) = ξ ^ (2 * 0) := by simp
    _ ≤ ∑ k ∈ range (N + 1), ξ ^ (2 * k) :=
      Finset.single_le_sum (f := fun k ↦ ξ ^ (2 * k))
        (fun k _ ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg ξ) k) h0

/-- Strict positivity `0 < logPolyWeight N ξ` for all `N` and `ξ`. -/
theorem logPolyWeight_pos (N : ℕ) (ξ : ℝ) : 0 < logPolyWeight N ξ :=
  zero_lt_one.trans_le (one_le_logPolyWeight N ξ)

/-- Nonnegativity `0 ≤ logPolyWeight N ξ` for all `N` and `ξ`. -/
theorem logPolyWeight_nonneg (N : ℕ) (ξ : ℝ) : 0 ≤ logPolyWeight N ξ :=
  (logPolyWeight_pos N ξ).le

/-- Monomial dominance `ξ ^ (2 * k) ≤ logPolyWeight N ξ` for `k ≤ N`. -/
theorem pow_two_mul_le_logPolyWeight {N k : ℕ} (hk : k ≤ N) (ξ : ℝ) :
    ξ ^ (2 * k) ≤ logPolyWeight N ξ := by
  rw [logPolyWeight_def]
  exact Finset.single_le_sum (f := fun j ↦ ξ ^ (2 * j))
    (fun j _ ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg ξ) j)
    (mem_range.mpr (Nat.lt_succ_of_le hk))

/-- Continuity of `logPolyWeight N` on `ℝ`. -/
theorem continuous_logPolyWeight (N : ℕ) : Continuous (logPolyWeight N) := by
  rw [show logPolyWeight N = fun ξ ↦ ∑ k ∈ range (N + 1), ξ ^ (2 * k) from
    funext (logPolyWeight_def N)]
  fun_prop

/-- Measurability of `logPolyWeight N` on `ℝ`. -/
theorem measurable_logPolyWeight (N : ℕ) : Measurable (logPolyWeight N) :=
  (continuous_logPolyWeight N).measurable

/-- Equivalence between `logPolyWeight N ξ` and the smooth binomial weight `(1 + ξ^2)^N`:
lower bound `logPolyWeight N ξ ≤ (1 + ξ^2)^N`. -/
theorem logPolyWeight_le_one_add_sq_pow (N : ℕ) (ξ : ℝ) :
    logPolyWeight N ξ ≤ (1 + ξ ^ 2) ^ N := by
  rw [logPolyWeight_def, add_comm (1 : ℝ), add_pow]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have h1 : (1 : ℝ) ≤ (N.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp (mem_range.mp hk))
  rw [one_pow, mul_one, ← pow_mul]
  exact le_mul_of_one_le_right (by rw [pow_mul]; exact pow_nonneg (sq_nonneg ξ) k) h1

/-- Equivalence between `logPolyWeight N ξ` and `(1 + ξ^2)^N`:
upper bound `(1 + ξ^2)^N ≤ 2^N * logPolyWeight N ξ`. -/
theorem one_add_sq_pow_le_two_pow_mul_logPolyWeight (N : ℕ) (ξ : ℝ) :
    (1 + ξ ^ 2) ^ N ≤ (2 : ℝ) ^ N * logPolyWeight N ξ := by
  rw [logPolyWeight_def, add_comm (1 : ℝ), add_pow, mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hle : (N.choose k : ℝ) ≤ (2 : ℝ) ^ N := by
    have hsum : ∑ j ∈ range (N + 1), N.choose j = 2 ^ N := Nat.sum_range_choose N
    exact_mod_cast (Finset.single_le_sum (f := fun j ↦ N.choose j)
      (fun _ _ ↦ Nat.zero_le _) hk).trans_eq hsum
  rw [one_pow, mul_one, ← pow_mul, mul_comm (ξ ^ (2 * k))]
  exact mul_le_mul_of_nonneg_right hle (by rw [pow_mul]; exact pow_nonneg (sq_nonneg ξ) k)

/-- The $b$-line Sobolev weight
$w_{b, N}(t) = t^{2b} \sum_{k=0}^N (\log t)^{2k}$ on $(0, \infty)$. -/
def bLinePolyWeight (b : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  t ^ (2 * b) * logPolyWeight N (Real.log t)

theorem bLinePolyWeight_def (b : ℝ) (N : ℕ) (t : ℝ) :
    bLinePolyWeight b N t = t ^ (2 * b) * logPolyWeight N (Real.log t) := by rfl

/-- The equivalent smooth $b$-line Sobolev weight
$w^{\mathrm{sm}}_{b, N}(t) = t^{2b} (1 + (\log t)^2)^N$. -/
def bLineSobolevSmoothWeight (b : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  t ^ (2 * b) * (1 + (Real.log t) ^ 2) ^ N

theorem bLineSobolevSmoothWeight_def (b : ℝ) (N : ℕ) (t : ℝ) :
    bLineSobolevSmoothWeight b N t = t ^ (2 * b) * (1 + (Real.log t) ^ 2) ^ N := by rfl

/-- Strict positivity of `bLinePolyWeight b N t` for `0 < t`. -/
theorem bLinePolyWeight_pos {t : ℝ} (ht : 0 < t) (b : ℝ) (N : ℕ) :
    0 < bLinePolyWeight b N t :=
  mul_pos (Real.rpow_pos_of_pos ht (2 * b)) (logPolyWeight_pos N (Real.log t))

/-- Nonnegativity of `bLinePolyWeight b N t` for `0 ≤ t`. -/
theorem bLinePolyWeight_nonneg {t : ℝ} (ht : 0 ≤ t) (b : ℝ) (N : ℕ) :
    0 ≤ bLinePolyWeight b N t :=
  mul_nonneg (Real.rpow_nonneg ht (2 * b)) (logPolyWeight_nonneg N (Real.log t))

/-- Strict positivity of `bLineSobolevSmoothWeight b N t` for `0 < t`. -/
theorem bLineSobolevSmoothWeight_pos {t : ℝ} (ht : 0 < t) (b : ℝ) (N : ℕ) :
    0 < bLineSobolevSmoothWeight b N t :=
  mul_pos (Real.rpow_pos_of_pos ht (2 * b)) (pow_pos (by positivity) N)

/-- Nonnegativity of `bLineSobolevSmoothWeight b N t` for `0 ≤ t`. -/
theorem bLineSobolevSmoothWeight_nonneg {t : ℝ} (ht : 0 ≤ t) (b : ℝ) (N : ℕ) :
    0 ≤ bLineSobolevSmoothWeight b N t :=
  mul_nonneg (Real.rpow_nonneg ht (2 * b)) (pow_nonneg (by positivity) N)

/-- Lower comparison `bLinePolyWeight b N t ≤ bLineSobolevSmoothWeight b N t` for `0 ≤ t`. -/
theorem bLinePolyWeight_le_smoothWeight {t : ℝ} (ht : 0 ≤ t) (b : ℝ) (N : ℕ) :
    bLinePolyWeight b N t ≤ bLineSobolevSmoothWeight b N t :=
  mul_le_mul_of_nonneg_left (logPolyWeight_le_one_add_sq_pow N (Real.log t))
    (Real.rpow_nonneg ht (2 * b))

/-- Upper comparison `bLineSobolevSmoothWeight b N t ≤ 2^N * bLinePolyWeight b N t` for `0 ≤ t`. -/
theorem bLineSobolevSmoothWeight_le_two_pow_mul {t : ℝ} (ht : 0 ≤ t) (b : ℝ) (N : ℕ) :
    bLineSobolevSmoothWeight b N t ≤ (2 : ℝ) ^ N * bLinePolyWeight b N t := by
  rw [bLineSobolevSmoothWeight_def, bLinePolyWeight_def, mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (one_add_sq_pow_le_two_pow_mul_logPolyWeight N (Real.log t))
    (Real.rpow_nonneg ht (2 * b))

/-- Measurability of `bLinePolyWeight b N` on `ℝ`. -/
theorem measurable_bLinePolyWeight (b : ℝ) (N : ℕ) :
    Measurable (bLinePolyWeight b N) := by
  rw [show bLinePolyWeight b N = fun t ↦ t ^ (2 * b) * logPolyWeight N (Real.log t) from
    funext (bLinePolyWeight_def b N)]
  exact (measurable_id.pow_const (2 * b)).mul
    ((measurable_logPolyWeight N).comp Real.measurable_log)

/-- The weighted measure
$\mu_{\mathrm{log}, N} = (\sum_{k=0}^N \xi^{2k}) \, d\xi$ on $\mathbb{R}$. -/
def logPolyMeasure (N : ℕ) : Measure ℝ :=
  volume.withDensity (fun ξ ↦ ENNReal.ofReal (logPolyWeight N ξ))

theorem logPolyMeasure_def (N : ℕ) :
    logPolyMeasure N = volume.withDensity (fun ξ ↦ ENNReal.ofReal (logPolyWeight N ξ)) := by rfl

/-- The $b$-line Sobolev measure $\mu_{b, N} = w_{b, N}(t) \, dt / t$ on $(0, \infty)$,
defined as a density over `MeasureTheory.mellinMeasure 0`. -/
def bLinePolyMeasure (b : ℝ) (N : ℕ) : Measure ℝ :=
  (mellinMeasure 0).withDensity (fun t ↦ ENNReal.ofReal (bLinePolyWeight b N t))

theorem bLinePolyMeasure_def (b : ℝ) (N : ℕ) :
    bLinePolyMeasure b N =
      (mellinMeasure 0).withDensity (fun t ↦ ENNReal.ofReal (bLinePolyWeight b N t)) := by rfl

/-- Density representation of `bLinePolyMeasure b N` with respect to
`volume.restrict (Ioi 0)`. -/
theorem bLinePolyMeasure_eq_withDensity_volume (b : ℝ) (N : ℕ) :
    bLinePolyMeasure b N =
      (volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun t ↦ ENNReal.ofReal (t ^ (2 * b - 1) * logPolyWeight N (Real.log t))) := by
  ext s hs
  have h1 : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ (2 * (0 : ℝ) - 1))) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  have h2 : Measurable (fun t : ℝ ↦ ENNReal.ofReal (bLinePolyWeight b N t)) :=
    ENNReal.measurable_ofReal.comp (measurable_bLinePolyWeight b N)
  rw [bLinePolyMeasure_def, mellinMeasure_def 0, withDensity_apply _ hs,
    withDensity_apply _ hs, setLIntegral_withDensity_eq_setLIntegral_mul _ h1 h2 hs]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (ae_restrict_mem measurableSet_Ioi)] with t (ht : 0 < t)
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), bLinePolyWeight_def]
  congr 1
  rw [← mul_assoc, ← Real.rpow_add ht, show 2 * (0 : ℝ) - 1 + 2 * b = 2 * b - 1 by ring]

/-- For $N = 0$, the weighted Sobolev measure `bLinePolyMeasure b 0` coincides with the canonical
multiplicative Mellin measure `MeasureTheory.mellinMeasure b`
($t^{2b - 1}\,dt|_{(0, \infty)}$). -/
theorem bLinePolyMeasure_zero_eq_mellinMeasure (b : ℝ) :
    bLinePolyMeasure b 0 = mellinMeasure b := by
  rw [bLinePolyMeasure_eq_withDensity_volume, mellinMeasure_def]
  simp [logPolyWeight_zero]

/-- `logPolyMeasure N` is sigma-finite. -/
instance instSigmaFinite_logPolyMeasure (N : ℕ) : SigmaFinite (logPolyMeasure N) := by
  rw [logPolyMeasure_def]
  exact SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)

/-- `logPolyMeasure N` is finite on compact subsets of `ℝ`. -/
instance instIsFiniteMeasureOnCompacts_logPolyMeasure (N : ℕ) :
    IsFiniteMeasureOnCompacts (logPolyMeasure N) := by
  refine ⟨fun K hK ↦ ?_⟩
  rw [logPolyMeasure_def, withDensity_apply _ hK.measurableSet]
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (continuous_logPolyWeight N).continuousOn
  have hle : (∫⁻ ξ in K, ENNReal.ofReal (logPolyWeight N ξ)) ≤
      ∫⁻ _ in K, ENNReal.ofReal C := by
    refine setLIntegral_mono' hK.measurableSet fun ξ hξ ↦ ENNReal.ofReal_le_ofReal ?_
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC ξ hξ)
  exact lt_of_le_of_lt hle (by
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top)

/-- `bLinePolyMeasure b N` is sigma-finite. -/
instance instSigmaFinite_bLinePolyMeasure (b : ℝ) (N : ℕ) :
    SigmaFinite (bLinePolyMeasure b N) := by
  rw [bLinePolyMeasure_def]
  exact SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)

private lemma ae_pos_mellinMeasure_zero : ∀ᵐ t ∂mellinMeasure 0, 0 < t :=
  ae_mellinMeasure_iff.2 (ae_restrict_mem measurableSet_Ioi)

/-- `bLinePolyMeasure b N` assigns zero mass to `(-∞, 0]`. -/
theorem bLinePolyMeasure_Iic_zero (b : ℝ) (N : ℕ) :
    bLinePolyMeasure b N (Iic (0 : ℝ)) = 0 := by
  rw [bLinePolyMeasure_eq_withDensity_volume, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  have hdisj : Iic (0 : ℝ) ∩ Ioi (0 : ℝ) = ∅ := by ext x; simp
  rw [hdisj, Measure.restrict_empty, lintegral_zero_measure]

/-- `bLinePolyMeasure b N`-almost every point is strictly positive. -/
theorem ae_pos_bLinePolyMeasure (b : ℝ) (N : ℕ) :
    ∀ᵐ t ∂(bLinePolyMeasure b N), 0 < t := by
  rw [ae_iff]
  have hcompl : {t : ℝ | ¬ 0 < t} = Iic (0 : ℝ) := by ext t; simp
  rw [hcompl]
  exact bLinePolyMeasure_Iic_zero b N

/-- Singletons have zero `bLinePolyMeasure b N`-measure. -/
theorem bLinePolyMeasure_singleton (b : ℝ) (N : ℕ) (c : ℝ) :
    bLinePolyMeasure b N {c} = 0 := by
  rw [bLinePolyMeasure_eq_withDensity_volume, withDensity_apply _ (measurableSet_singleton c),
    Measure.restrict_restrict (measurableSet_singleton c)]
  have h0 : volume ({c} ∩ Ioi (0 : ℝ)) = 0 :=
    measure_mono_null Set.inter_subset_left (measure_singleton c)
  rw [Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]

/-- `Real.exp : ℝ → ℝ` is a measurable embedding onto `(0, ∞)`. -/
theorem measurableEmbedding_exp : MeasurableEmbedding Real.exp where
  injective := Real.exp_injective
  measurable := Real.continuous_exp.measurable
  measurableSet_image' s hs := by
    have heq : Real.exp '' s = Ioi (0 : ℝ) ∩ Real.log ⁻¹' s := by
      ext t
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_preimage]
      constructor
      · rintro ⟨ξ, hξ, rfl⟩
        exact ⟨Real.exp_pos ξ, by rwa [Real.log_exp]⟩
      · rintro ⟨ht, hlog⟩
        exact ⟨Real.log t, hlog, Real.exp_log ht⟩
    rw [heq]
    exact measurableSet_Ioi.inter (Real.measurable_log hs)

/-- Under the exponential diffeomorphism $\xi \mapsto e^\xi$, the Lebesgue measure pushes forward
to `MeasureTheory.mellinMeasure 0`. -/
theorem measurePreserving_exp_mellinMeasure_zero :
    MeasurePreserving Real.exp volume (mellinMeasure 0) := by
  refine ⟨Real.continuous_exp.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply Real.continuous_exp.measurable hs, mellinMeasure_def 0,
    withDensity_apply _ hs]
  have himg : Real.exp '' (Real.exp ⁻¹' s) = s ∩ Ioi (0 : ℝ) := by
    ext t
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioi]
    constructor
    · rintro ⟨ξ, hξ, rfl⟩
      exact ⟨hξ, Real.exp_pos ξ⟩
    · rintro ⟨ht, ht0⟩
      exact ⟨Real.log t, by rwa [Real.exp_log ht0], Real.exp_log ht0⟩
  rw [Measure.restrict_restrict hs, ← himg,
    lintegral_image_eq_lintegral_abs_deriv_mul (Real.continuous_exp.measurable hs)
      (fun ξ _ ↦ (Real.hasDerivAt_exp ξ).hasDerivWithinAt) Real.exp_injective.injOn]
  have heq : ∀ ξ ∈ Real.exp ⁻¹' s,
      ENNReal.ofReal |Real.exp ξ| * ENNReal.ofReal (Real.exp ξ ^ (2 * (0 : ℝ) - 1)) = 1 :=
    fun ξ _ ↦ by
    rw [abs_of_pos (Real.exp_pos ξ), show (2 : ℝ) * 0 - 1 = -1 by ring, Real.rpow_neg_one,
      ← ENNReal.ofReal_mul (Real.exp_pos ξ).le, mul_inv_cancel₀ (Real.exp_pos ξ).ne',
      ENNReal.ofReal_one]
  rw [setLIntegral_congr_fun (Real.continuous_exp.measurable hs) heq, setLIntegral_one]

/-- Pushing forward `(e^{2b\xi} \sum_{k=0}^N \xi^{2k}) d\xi` by `Real.exp` yields
`bLinePolyMeasure b N`. -/
theorem map_exp_weightedLogMeasure (b : ℝ) (N : ℕ) :
    Measure.map Real.exp
        (volume.withDensity
          (fun ξ ↦ ENNReal.ofReal (Real.exp (2 * b * ξ) * logPolyWeight N ξ))) =
      bLinePolyMeasure b N := by
  have hmeas_exp : Measurable Real.exp := Real.continuous_exp.measurable
  have hmeas_w : Measurable (fun t : ℝ ↦ ENNReal.ofReal (bLinePolyWeight b N t)) :=
    ENNReal.measurable_ofReal.comp (measurable_bLinePolyWeight b N)
  ext s hs
  rw [Measure.map_apply hmeas_exp hs, withDensity_apply _ (hmeas_exp hs),
    bLinePolyMeasure_def, withDensity_apply _ hs,
    ← measurePreserving_exp_mellinMeasure_zero.map_eq,
    setLIntegral_map hs hmeas_w hmeas_exp]
  refine setLIntegral_congr_fun (hmeas_exp hs) fun ξ _ ↦ ?_
  rw [bLinePolyWeight_def, Real.log_exp, Real.rpow_def_of_pos (Real.exp_pos ξ),
    Real.log_exp, mul_comm ξ (2 * b)]

private lemma withDensity_ac_withDensity_of_pos {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hg_pos : ∀ x, 0 < g x) :
    μ.withDensity (fun x ↦ ENNReal.ofReal (f x)) ≪
      μ.withDensity (fun x ↦ ENNReal.ofReal (g x)) := by
  intro s hs
  have hfm : Measurable (fun x : ℝ ↦ ENNReal.ofReal (f x)) := ENNReal.measurable_ofReal.comp hf
  have hgm : Measurable (fun x : ℝ ↦ ENNReal.ofReal (g x)) := ENNReal.measurable_ofReal.comp hg
  rw [withDensity_apply_eq_zero hgm] at hs
  rw [withDensity_apply_eq_zero hfm]
  have hset : {x : ℝ | ENNReal.ofReal (g x) ≠ 0} = Set.univ := by
    ext x
    simp [ENNReal.ofReal_eq_zero, hg_pos x]
  rw [hset, Set.univ_inter] at hs
  exact measure_mono_null Set.inter_subset_right hs

/-- `logPolyMeasure N` is absolutely continuous with respect to the exponentially weighted
logarithmic measure. -/
theorem logPolyMeasure_ac_weightedLogMeasure (b : ℝ) (N : ℕ) :
    logPolyMeasure N ≪
      volume.withDensity
        (fun ξ ↦ ENNReal.ofReal (Real.exp (2 * b * ξ) * logPolyWeight N ξ)) :=
  withDensity_ac_withDensity_of_pos (measurable_logPolyWeight N)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
      (measurable_logPolyWeight N))
    (fun ξ ↦ mul_pos (Real.exp_pos _) (logPolyWeight_pos N ξ))

/-- The exponentially weighted logarithmic measure is absolutely continuous with respect to
`logPolyMeasure N`. -/
theorem weightedLogMeasure_ac_logPolyMeasure (b : ℝ) (N : ℕ) :
    volume.withDensity
        (fun ξ ↦ ENNReal.ofReal (Real.exp (2 * b * ξ) * logPolyWeight N ξ)) ≪
      logPolyMeasure N :=
  withDensity_ac_withDensity_of_pos
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
      (measurable_logPolyWeight N))
    (measurable_logPolyWeight N)
    (logPolyWeight_pos N)

/-- `volume` is absolutely continuous with respect to `logPolyMeasure N`. -/
theorem volume_ac_logPolyMeasure (N : ℕ) : (volume : Measure ℝ) ≪ logPolyMeasure N := by
  have h1 : (volume : Measure ℝ) = volume.withDensity (fun _ ↦ ENNReal.ofReal 1) := by simp
  rw [h1]
  exact withDensity_ac_withDensity_of_pos measurable_const (measurable_logPolyWeight N)
    (logPolyWeight_pos N)

/-- Pulling an a.e. predicate along `Real.exp` from `bLinePolyMeasure b N` to
`logPolyMeasure N`. -/
theorem ae_comp_exp_of_ae_bLineSobolev {b : ℝ} {N : ℕ} {P : ℝ → Prop}
    (hP : ∀ᵐ t ∂(bLinePolyMeasure b N), P t) :
    ∀ᵐ ξ ∂(logPolyMeasure N), P (Real.exp ξ) := by
  let μw : Measure ℝ := volume.withDensity
    (fun ξ ↦ ENNReal.ofReal (Real.exp (2 * b * ξ) * logPolyWeight N ξ))
  have hP' : ∀ᵐ t ∂(Measure.map Real.exp μw), P t := by rwa [map_exp_weightedLogMeasure]
  have hpull : ∀ᵐ ξ ∂μw, P (Real.exp ξ) := by
    rw [ae_iff] at hP' ⊢
    obtain ⟨t, ht_sub, ht_meas, ht_null⟩ := exists_measurable_superset_of_null hP'
    have hsub : {a : ℝ | ¬ P (Real.exp a)} ⊆ Real.exp ⁻¹' t := fun ξ hξ ↦ ht_sub hξ
    refine measure_mono_null hsub ?_
    rwa [← Measure.map_apply Real.continuous_exp.measurable ht_meas]
  exact (logPolyMeasure_ac_weightedLogMeasure b N).ae_le hpull

/-- Pushing an a.e. predicate along `Real.log` from `logPolyMeasure N` to
`bLinePolyMeasure b N`. -/
theorem ae_comp_log_of_ae_logPoly {b : ℝ} {N : ℕ} {P : ℝ → Prop}
    (hP : ∀ᵐ ξ ∂(logPolyMeasure N), P ξ) :
    ∀ᵐ t ∂(bLinePolyMeasure b N), P (Real.log t) := by
  let μw : Measure ℝ := volume.withDensity
    (fun ξ ↦ ENNReal.ofReal (Real.exp (2 * b * ξ) * logPolyWeight N ξ))
  have hP_w : ∀ᵐ ξ ∂μw, P ξ := (weightedLogMeasure_ac_logPolyMeasure b N).ae_le hP
  rw [ae_iff] at hP_w ⊢
  obtain ⟨s, hs_sub, hs_meas, hs_null⟩ := exists_measurable_superset_of_null hP_w
  have hset : {t : ℝ | ¬ P (Real.log t)} ⊆ Iic (0 : ℝ) ∪ Real.exp '' s := by
    intro t ht
    by_cases ht0 : 0 < t
    · right
      exact ⟨Real.log t, hs_sub ht, Real.exp_log ht0⟩
    · left
      exact not_lt.mp ht0
  refine measure_mono_null hset (measure_union_null (bLinePolyMeasure_Iic_zero b N) ?_)
  have himg_meas : MeasurableSet (Real.exp '' s) :=
    measurableEmbedding_exp.measurableSet_image.mpr hs_meas
  rw [← map_exp_weightedLogMeasure b N,
    Measure.map_apply Real.continuous_exp.measurable himg_meas,
    Set.preimage_image_eq _ Real.exp_injective]
  exact hs_null

end WeightsAndMeasures

/-! ### The Hilbert space $W_b^{2N, 2}(\mathbb{R}_{>0})$ and its seminorms -/

section BLineSobolevSpace

/-- The $b$-line Sobolev Hilbert space $W_b^{2N, 2}(\mathbb{R}_{>0})$, realized as
$L^2(\mathbb{R}_{>0}, w_{b, N}(t)\, dt/t; \mathbb{C})$ with
$w_{b, N}(t) = t^{2b} \sum_{k=0}^N (\log t)^{2k}$. -/
abbrev BLineSobolevSpace (b : ℝ) (N : ℕ) : Type :=
  Lp ℂ 2 (bLinePolyMeasure b N)

private lemma lp_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖(f : α → ℂ) x‖ ^ 2 ∂μ := by
  have hre : ‖f‖ ^ 2 = RCLike.re (⟪f, f⟫_ℂ) := norm_sq_eq_re_inner (𝕜 := ℂ) f
  rw [hre, L2.inner_def]
  change Complex.reCLM (∫ x, ⟪(f : α → ℂ) x, (f : α → ℂ) x⟫_ℂ ∂μ) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) f f)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) ((f : α → ℂ) x)).symm

/-- The squared $k$-th $b$-line Sobolev seminorm
$$\|f\|_{b, k}^2 = \int_0^\infty |f(t) (\log t)^k|^2 t^{2b} \frac{dt}{t}.$$ -/
def bLineSobolevSeminormSq (b : ℝ) (k : ℕ) (f : ℝ → ℂ) : ℝ :=
  ∫ t, ‖f t * ((Real.log t : ℂ) ^ k)‖ ^ 2 * t ^ (2 * b) ∂mellinMeasure 0

theorem bLineSobolevSeminormSq_def (b : ℝ) (k : ℕ) (f : ℝ → ℂ) :
    bLineSobolevSeminormSq b k f =
      ∫ t, ‖f t * ((Real.log t : ℂ) ^ k)‖ ^ 2 * t ^ (2 * b) ∂mellinMeasure 0 := by rfl

/-- For $k = 0$, the squared seminorm `bLineSobolevSeminormSq b 0 f` equals the squared
$L^2$-integral against `MeasureTheory.mellinMeasure b`. -/
theorem bLineSobolevSeminormSq_zero_eq_integral_mellinMeasure (b : ℝ) (f : ℝ → ℂ) :
    bLineSobolevSeminormSq b 0 f = ∫ t, ‖f t‖ ^ 2 ∂mellinMeasure b := by
  have hmeas : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ (2 * (0 : ℝ) - 1))) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  rw [bLineSobolevSeminormSq_def, mellinMeasure_def 0,
    integral_withDensity_eq_integral_toReal_smul hmeas (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_norm_sq_mellinMeasure b f]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le _), smul_eq_mul, pow_zero, mul_one]
  calc
    t ^ (2 * (0 : ℝ) - 1) * (‖f t‖ ^ 2 * t ^ (2 * b))
        = (t ^ (2 * (0 : ℝ) - 1) * t ^ (2 * b)) * ‖f t‖ ^ 2 := by ring
    _ = t ^ (2 * b - 1) * ‖f t‖ ^ 2 := by
        rw [← Real.rpow_add ht, show 2 * (0 : ℝ) - 1 + 2 * b = 2 * b - 1 by ring]

/-- The $k$-th $b$-line Sobolev seminorm $\|f\|_{b, k} = (\|f\|_{b, k}^2)^{1/2}$. -/
def bLineSobolevSeminorm (b : ℝ) (k : ℕ) (f : ℝ → ℂ) : ℝ :=
  Real.sqrt (bLineSobolevSeminormSq b k f)

theorem bLineSobolevSeminorm_def (b : ℝ) (k : ℕ) (f : ℝ → ℂ) :
    bLineSobolevSeminorm b k f = Real.sqrt (bLineSobolevSeminormSq b k f) := by rfl

/-- Nonnegativity of the squared $k$-th $b$-line Sobolev seminorm. -/
theorem bLineSobolevSeminormSq_nonneg (b : ℝ) (k : ℕ) (f : ℝ → ℂ) :
    0 ≤ bLineSobolevSeminormSq b k f := by
  rw [bLineSobolevSeminormSq_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_pos_mellinMeasure_zero] with t ht
  exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht.le _)

/-- Nonnegativity of the $k$-th $b$-line Sobolev seminorm. -/
theorem bLineSobolevSeminorm_nonneg (b : ℝ) (k : ℕ) (f : ℝ → ℂ) :
    0 ≤ bLineSobolevSeminorm b k f :=
  Real.sqrt_nonneg _

/-- Squaring `bLineSobolevSeminorm b k f` recovers `bLineSobolevSeminormSq b k f`. -/
theorem bLineSobolevSeminorm_sq (b : ℝ) (k : ℕ) (f : ℝ → ℂ) :
    bLineSobolevSeminorm b k f ^ 2 = bLineSobolevSeminormSq b k f :=
  Real.sq_sqrt (bLineSobolevSeminormSq_nonneg b k f)

private lemma norm_mul_log_pow_sq (z : ℂ) (x : ℝ) (k : ℕ) :
    ‖z * ((x : ℂ) ^ k)‖ ^ 2 = ‖z‖ ^ 2 * x ^ (2 * k) := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow, ← pow_mul,
    mul_comm k 2, pow_mul, sq_abs, ← pow_mul]

/-- For any $f \in W_b^{2N, 2}(\mathbb{R}_{>0})$ and $0 \le k \le N$, the $k$-th seminorm
integrand is integrable against `MeasureTheory.mellinMeasure 0`. -/
theorem integrable_bLineSobolevSeminorm_integrand {b : ℝ} {N k : ℕ} (hk : k ≤ N)
    (f : BLineSobolevSpace b N) :
    Integrable (fun t ↦ ‖f t * ((Real.log t : ℂ) ^ k)‖ ^ 2 * t ^ (2 * b)) (mellinMeasure 0) := by
  have hL2 : Integrable (fun t ↦ ‖(f : ℝ → ℂ) t‖ ^ 2)
      ((mellinMeasure 0).withDensity (fun t ↦ ENNReal.ofReal (bLinePolyWeight b N t))) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hw_meas : Measurable (fun t : ℝ ↦ ENNReal.ofReal (bLinePolyWeight b N t)) :=
    ENNReal.measurable_ofReal.comp (measurable_bLinePolyWeight b N)
  have hw_lt : ∀ᵐ t ∂mellinMeasure 0, ENNReal.ofReal (bLinePolyWeight b N t) < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff_integrable_smul₀' hw_meas.aemeasurable hw_lt] at hL2
  have hdom : Integrable (fun t ↦ ‖(f : ℝ → ℂ) t‖ ^ 2 * bLinePolyWeight b N t)
      (mellinMeasure 0) := by
    refine hL2.congr ?_
    filter_upwards [ae_pos_mellinMeasure_zero] with t ht
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (bLinePolyWeight_nonneg ht.le b N), mul_comm]
  have hf_meas : AEStronglyMeasurable (fun t ↦ (f : ℝ → ℂ) t) (mellinMeasure 0) := by
    have h1 : AEStronglyMeasurable (fun t ↦ (f : ℝ → ℂ) t)
        ((mellinMeasure 0).withDensity (fun t ↦ ENNReal.ofReal (bLinePolyWeight b N t))) :=
      Lp.aestronglyMeasurable f
    have hac : mellinMeasure 0 ≪ (mellinMeasure 0).withDensity
        (fun t ↦ ENNReal.ofReal (bLinePolyWeight b N t)) := by
      intro s hs
      rw [withDensity_apply_eq_zero hw_meas] at hs
      have hsub : s ⊆ Iic (0 : ℝ) ∪
          ({x : ℝ | ENNReal.ofReal (bLinePolyWeight b N x) ≠ 0} ∩ s) := by
        intro t ht
        by_cases ht0 : 0 < t
        · right
          exact ⟨(ENNReal.ofReal_pos.mpr (bLinePolyWeight_pos ht0 b N)).ne', ht⟩
        · left; exact not_lt.mp ht0
      exact measure_mono_null hsub (measure_union_null (mellinMeasure_Iic_zero 0) hs)
    exact h1.mono_ac hac
  have hmeas_int : AEStronglyMeasurable
      (fun t ↦ ‖(f : ℝ → ℂ) t * ((Real.log t : ℂ) ^ k)‖ ^ 2 * t ^ (2 * b))
      (mellinMeasure 0) := by
    have hlog_m : Measurable (fun t : ℝ ↦ (Real.log t : ℂ) ^ k) :=
      (Complex.continuous_ofReal.measurable.comp Real.measurable_log).pow_const k
    exact ((hf_meas.mul hlog_m.aestronglyMeasurable).norm.pow 2).mul
      (measurable_id.pow_const (2 * b)).aestronglyMeasurable
  refine hdom.mono' hmeas_int ?_
  filter_upwards [ae_pos_mellinMeasure_zero] with t ht
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht.le _)),
    norm_mul_log_pow_sq, bLinePolyWeight_def]
  calc
    ‖(f : ℝ → ℂ) t‖ ^ 2 * Real.log t ^ (2 * k) * t ^ (2 * b)
        = (‖(f : ℝ → ℂ) t‖ ^ 2 * t ^ (2 * b)) * Real.log t ^ (2 * k) := by ring
    _ ≤ (‖(f : ℝ → ℂ) t‖ ^ 2 * t ^ (2 * b)) * logPolyWeight N (Real.log t) :=
        mul_le_mul_of_nonneg_left (pow_two_mul_le_logPolyWeight hk (Real.log t))
          (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht.le _))
    _ = ‖(f : ℝ → ℂ) t‖ ^ 2 * (t ^ (2 * b) * logPolyWeight N (Real.log t)) := by ring

/-- The squared Hilbert norm of $f \in W_b^{2N, 2}(\mathbb{R}_{>0})$ equals the sum of the
squared seminorms $\sum_{k=0}^N \|f\|_{b, k}^2$. -/
theorem norm_sq_eq_sum_bLineSobolevSeminormSq {b : ℝ} {N : ℕ} (f : BLineSobolevSpace b N) :
    ‖f‖ ^ 2 = ∑ k ∈ range (N + 1), bLineSobolevSeminormSq b k f := by
  have hnorm : ‖f‖ ^ 2 = ∫ t, ‖(f : ℝ → ℂ) t‖ ^ 2 ∂((mellinMeasure 0).withDensity
      (fun t ↦ ENNReal.ofReal (bLinePolyWeight b N t))) :=
    lp_norm_sq_eq_integral f
  rw [hnorm]
  have hw_meas : Measurable (fun t : ℝ ↦ ENNReal.ofReal (bLinePolyWeight b N t)) :=
    ENNReal.measurable_ofReal.comp (measurable_bLinePolyWeight b N)
  have hw_lt : ∀ᵐ t ∂mellinMeasure 0, ENNReal.ofReal (bLinePolyWeight b N t) < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul₀ hw_meas.aemeasurable hw_lt]
  have hcongr : (fun t ↦ (ENNReal.ofReal (bLinePolyWeight b N t)).toReal •
        ‖(f : ℝ → ℂ) t‖ ^ 2) =ᵐ[mellinMeasure 0]
      fun t ↦ ∑ k ∈ range (N + 1), ‖(f : ℝ → ℂ) t * ((Real.log t : ℂ) ^ k)‖ ^ 2 * t ^ (2 * b) := by
    filter_upwards [ae_pos_mellinMeasure_zero] with t ht
    rw [smul_eq_mul, ENNReal.toReal_ofReal (bLinePolyWeight_nonneg ht.le b N),
      bLinePolyWeight_def, logPolyWeight_def, mul_sum, sum_mul]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [norm_mul_log_pow_sq]
    ring
  rw [integral_congr_ae hcongr, integral_finsetSum]
  · rfl
  · intro k hk
    exact integrable_bLineSobolevSeminorm_integrand (Nat.lt_succ_iff.mp (mem_range.mp hk)) f

/-- Each individual seminorm $\|f\|_{b, k}$ ($0 \le k \le N$) is bounded by $\|f\|_{W_b^{2N,2}}$. -/
theorem bLineSobolevSeminorm_le_norm {b : ℝ} {N k : ℕ} (hk : k ≤ N) (f : BLineSobolevSpace b N) :
    bLineSobolevSeminorm b k f ≤ ‖f‖ := by
  rw [bLineSobolevSeminorm_def]
  refine Real.sqrt_le_iff.mpr ⟨norm_nonneg f, ?_⟩
  rw [norm_sq_eq_sum_bLineSobolevSeminormSq f]
  exact single_le_sum (fun j _ ↦ bLineSobolevSeminormSq_nonneg b j f)
    (mem_range.mpr (Nat.lt_succ_of_le hk))

end BLineSobolevSpace

/-! ### Unitary logarithmic exponential isomorphism to weighted $L^2(\mathbb{R})$ -/

section LogarithmicIsomorphism

/-- Pointwise logarithmic transform $(U_b f)(\xi) = e^{b \xi} f(e^\xi)$. -/
def logTransformFun (b : ℝ) (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ((Real.exp (b * ξ) : ℝ) : ℂ) * f (Real.exp ξ)

theorem logTransformFun_def (b : ℝ) (f : ℝ → ℂ) (ξ : ℝ) :
    logTransformFun b f ξ = ((Real.exp (b * ξ) : ℝ) : ℂ) * f (Real.exp ξ) := by rfl

/-- Pointwise inverse logarithmic transform $(U_b^{-1} g)(t) = t^{-b} g(\log t)$ on $(0, \infty)$
(and $0$ for $t \le 0$). -/
def logTransformInvFun (b : ℝ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  if 0 < t then ((t ^ (-b) : ℝ) : ℂ) * g (Real.log t) else 0

theorem logTransformInvFun_def (b : ℝ) (g : ℝ → ℂ) (t : ℝ) :
    logTransformInvFun b g t = if 0 < t then ((t ^ (-b) : ℝ) : ℂ) * g (Real.log t) else 0 := by rfl

/-- Left inverse identity `logTransformFun b (logTransformInvFun b g) ξ = g ξ`. -/
@[simp]
theorem logTransformFun_logTransformInvFun (b : ℝ) (g : ℝ → ℂ) (ξ : ℝ) :
    logTransformFun b (logTransformInvFun b g) ξ = g ξ := by
  rw [logTransformFun_def, logTransformInvFun_def,
    ite_eq_left_iff.mpr (fun h ↦ (h (Real.exp_pos ξ)).elim),
    Real.log_exp, ← mul_assoc, ← Complex.ofReal_mul, Real.rpow_def_of_pos (Real.exp_pos ξ),
    Real.log_exp, ← Real.exp_add]
  have h0 : b * ξ + ξ * -b = 0 := by ring
  rw [h0, Real.exp_zero, Complex.ofReal_one, one_mul]

/-- Right inverse identity `logTransformInvFun b (logTransformFun b f) t = f t` for `0 < t`. -/
theorem logTransformInvFun_logTransformFun {b : ℝ} (f : ℝ → ℂ) {t : ℝ} (ht : 0 < t) :
    logTransformInvFun b (logTransformFun b f) t = f t := by
  rw [logTransformInvFun_def, ite_eq_left_iff.mpr (fun h ↦ (h ht).elim), logTransformFun_def,
    Real.exp_log ht, ← mul_assoc, ← Complex.ofReal_mul, Real.rpow_def_of_pos ht, ← Real.exp_add]
  have h0 : Real.log t * -b + b * Real.log t = 0 := by ring
  rw [h0, Real.exp_zero, Complex.ofReal_one, one_mul]

/-- The logarithmic transform preserves the $L^2$-`eLpNorm` from `bLinePolyMeasure b N` to
`logPolyMeasure N`. -/
theorem eLpNorm_logTransformFun_eq (b : ℝ) (N : ℕ) {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f (bLinePolyMeasure b N)) :
    eLpNorm (logTransformFun b f) 2 (logPolyMeasure N) =
      eLpNorm f 2 (bLinePolyMeasure b N) := by
  have hmeas_exp : Measurable Real.exp := Real.continuous_exp.measurable
  have hmeas_w : Measurable
      (fun ξ ↦ ENNReal.ofReal (Real.exp (2 * b * ξ) * logPolyWeight N ξ)) :=
    ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
        (measurable_logPolyWeight N))
  have hmeas_lp : Measurable (fun ξ ↦ ENNReal.ofReal (logPolyWeight N ξ)) :=
    ENNReal.measurable_ofReal.comp (measurable_logPolyWeight N)
  have hf_map : AEStronglyMeasurable f (Measure.map Real.exp (volume.withDensity
      (fun ξ ↦ ENNReal.ofReal (Real.exp (2 * b * ξ) * logPolyWeight N ξ)))) := by
    rwa [map_exp_weightedLogMeasure]
  have hlog_meas : AEStronglyMeasurable (logTransformFun b f) (logPolyMeasure N) :=
    ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).aestronglyMeasurable).mul
      ((hf_map.comp_measurable hmeas_exp).mono_ac (logPolyMeasure_ac_weightedLogMeasure b N))
  have hlog_meas_vol : AEStronglyMeasurable (logTransformFun b f) volume :=
    hlog_meas.mono_ac (volume_ac_logPolyMeasure N)
  have hf_exp_vol : AEStronglyMeasurable (fun ξ ↦ f (Real.exp ξ)) volume :=
    ((hf_map.comp_measurable hmeas_exp).mono_ac (logPolyMeasure_ac_weightedLogMeasure b N)).mono_ac
      (volume_ac_logPolyMeasure N)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hlog_meas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
  congr 1
  simp only [ENNReal.toReal_ofNat]
  have hlhs : ∫⁻ x, ‖logTransformFun b f x‖ₑ ^ (2 : ℝ) ∂(logPolyMeasure N) =
      ∫⁻ x, ENNReal.ofReal (logPolyWeight N x) * ‖logTransformFun b f x‖ₑ ^ (2 : ℝ) ∂volume := by
    rw [logPolyMeasure_def, lintegral_withDensity_eq_lintegral_mul₀ hmeas_lp.aemeasurable
      (hlog_meas_vol.eNorm.pow_const (2 : ℝ))]
    rfl
  have hrhs : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂(bLinePolyMeasure b N) =
      ∫⁻ ξ, ENNReal.ofReal (Real.exp (2 * b * ξ) * logPolyWeight N ξ) *
        ‖f (Real.exp ξ)‖ₑ ^ (2 : ℝ) ∂volume := by
    rw [← map_exp_weightedLogMeasure b N,
      lintegral_map' (hf_map.eNorm.pow_const (2 : ℝ)) hmeas_exp.aemeasurable,
      lintegral_withDensity_eq_lintegral_mul₀ hmeas_w.aemeasurable
        (hf_exp_vol.eNorm.pow_const (2 : ℝ))]
    rfl
  rw [hlhs, hrhs]
  refine lintegral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  have hexp_enorm : ‖((Real.exp (b * ξ) : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (Real.exp (b * ξ)) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [logTransformFun_def, eNorm_mul, hexp_enorm,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ENNReal.rpow_two, ENNReal.rpow_two,
    ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul,
    ← mul_assoc, ← ENNReal.ofReal_mul (logPolyWeight_nonneg N ξ), mul_comm (logPolyWeight N ξ)]
  congr 2
  push_cast
  ring_nf

/-- Membership in `Lp ℂ 2 (logPolyMeasure N)` for `logTransformFun b f` when
`f ∈ L^2(bLinePolyMeasure b N)`. -/
theorem memLp_logTransformFun {b : ℝ} {N : ℕ} {f : ℝ → ℂ}
    (hf : MemLp f 2 (bLinePolyMeasure b N)) :
    MemLp (logTransformFun b f) 2 (logPolyMeasure N) := by
  rw [memLp_iff, eLpNorm_logTransformFun_eq b N hf.aestronglyMeasurable]
  exact hf.eLpNorm_lt_top

/-- Membership in `Lp ℂ 2 (bLinePolyMeasure b N)` for `logTransformInvFun b g` when
`g ∈ L^2(logPolyMeasure N)`. -/
theorem memLp_logTransformInvFun {b : ℝ} {N : ℕ} {g : ℝ → ℂ}
    (hg : MemLp g 2 (logPolyMeasure N)) :
    MemLp (logTransformInvFun b g) 2 (bLinePolyMeasure b N) := by
  have hmeas_inv : AEStronglyMeasurable (logTransformInvFun b g) (bLinePolyMeasure b N) := by
    obtain ⟨g', hg'_meas, hg'_ae⟩ := hg.aestronglyMeasurable
    refine ⟨logTransformInvFun b g', ?_, ?_⟩
    · have hmeas_ite : Measurable (logTransformInvFun b g') :=
        Measurable.ite measurableSet_Ioi
          ((Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const (-b))).mul
            (hg'_meas.measurable.comp Real.measurable_log))
          measurable_const
      exact hmeas_ite.stronglyMeasurable
    · filter_upwards [ae_comp_log_of_ae_logPoly (b := b) (N := N) hg'_ae,
        ae_pos_bLinePolyMeasure b N] with t ht htpos
      simp only [logTransformInvFun_def, ite_eq_left_iff.mpr (fun h ↦ (h htpos).elim), ht]
  rw [memLp_iff, ← eLpNorm_logTransformFun_eq b N hmeas_inv]
  have hcomp : logTransformFun b (logTransformInvFun b g) = g :=
    funext (logTransformFun_logTransformInvFun b g)
  rw [hcomp]
  exact hg.eLpNorm_lt_top

/-- The unitary logarithmic exponential isomorphism
`BLineSobolevSpace b N ≃ₗᵢ[ℂ] Lp ℂ 2 (logPolyMeasure N)` sending
$f(t) \mapsto e^{b\xi} f(e^\xi)$. -/
def bLineSobolevLogEquiv (b : ℝ) (N : ℕ) :
    BLineSobolevSpace b N ≃ₗᵢ[ℂ] Lp ℂ 2 (logPolyMeasure N) where
  toFun f := (memLp_logTransformFun (Lp.memLp f)).toLp (logTransformFun b f)
  invFun g := (memLp_logTransformInvFun (Lp.memLp g)).toLp (logTransformInvFun b g)
  map_add' f₁ f₂ := by
    apply Lp.ext
    filter_upwards [(memLp_logTransformFun (Lp.memLp (f₁ + f₂))).coeFn_toLp,
      Lp.coeFn_add ((memLp_logTransformFun (Lp.memLp f₁)).toLp _)
        ((memLp_logTransformFun (Lp.memLp f₂)).toLp _),
      (memLp_logTransformFun (Lp.memLp f₁)).coeFn_toLp,
      (memLp_logTransformFun (Lp.memLp f₂)).coeFn_toLp,
      ae_comp_exp_of_ae_bLineSobolev (Lp.coeFn_add f₁ f₂)] with ξ h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, logTransformFun_def, logTransformFun_def, logTransformFun_def,
      h5, Pi.add_apply, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(memLp_logTransformFun (Lp.memLp (c • f))).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_logTransformFun (Lp.memLp f)).toLp _),
      (memLp_logTransformFun (Lp.memLp f)).coeFn_toLp,
      ae_comp_exp_of_ae_bLineSobolev (Lp.coeFn_smul c f)] with ξ h1 h2 h3 h4
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, smul_eq_mul, h3, logTransformFun_def,
      logTransformFun_def, h4, Pi.smul_apply, smul_eq_mul]
    ring
  left_inv f := by
    apply Lp.ext
    let gf : Lp ℂ 2 (logPolyMeasure N) :=
      (memLp_logTransformFun (Lp.memLp f)).toLp (logTransformFun b f)
    have h1 := (memLp_logTransformInvFun (b := b) (Lp.memLp gf)).coeFn_toLp
    have h2 := ae_comp_log_of_ae_logPoly (b := b) (N := N)
      (memLp_logTransformFun (Lp.memLp f)).coeFn_toLp
    filter_upwards [h1, h2, ae_pos_bLinePolyMeasure b N] with t ht1 ht2 htpos
    change ((memLp_logTransformInvFun (b := b) (Lp.memLp gf)).toLp
      (logTransformInvFun b gf) : ℝ → ℂ) t = f t
    rw [ht1, logTransformInvFun_def, ite_eq_left_iff.mpr (fun h ↦ (h htpos).elim), ht2]
    simpa [logTransformInvFun_def, ite_eq_left_iff.mpr (fun h ↦ (h htpos).elim)] using
      logTransformInvFun_logTransformFun f htpos
  right_inv g := by
    apply Lp.ext
    let fg : BLineSobolevSpace b N :=
      (memLp_logTransformInvFun (b := b) (Lp.memLp g)).toLp (logTransformInvFun b g)
    have h1 := (memLp_logTransformFun (b := b) (Lp.memLp fg)).coeFn_toLp
    have h2 := ae_comp_exp_of_ae_bLineSobolev
      (memLp_logTransformInvFun (b := b) (Lp.memLp g)).coeFn_toLp
    filter_upwards [h1, h2] with ξ hξ1 hξ2
    change ((memLp_logTransformFun (b := b) (Lp.memLp fg)).toLp
      (logTransformFun b fg) : ℝ → ℂ) ξ = g ξ
    rw [hξ1, logTransformFun_def, hξ2]
    exact logTransformFun_logTransformInvFun b g ξ
  norm_map' f := by
    change ‖(memLp_logTransformFun (Lp.memLp f)).toLp (logTransformFun b f)‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_logTransformFun_eq b N (Lp.aestronglyMeasurable f)]

/-- Almost-everywhere evaluation formula for `bLineSobolevLogEquiv b N f`. -/
theorem coeFn_bLineSobolevLogEquiv (b : ℝ) (N : ℕ) (f : BLineSobolevSpace b N) :
    (bLineSobolevLogEquiv b N f : ℝ → ℂ) =ᵐ[logPolyMeasure N]
      fun ξ ↦ ((Real.exp (b * ξ) : ℝ) : ℂ) * f (Real.exp ξ) :=
  (memLp_logTransformFun (Lp.memLp f)).coeFn_toLp

/-- Almost-everywhere evaluation formula for `(bLineSobolevLogEquiv b N).symm g`. -/
theorem coeFn_bLineSobolevLogEquiv_symm (b : ℝ) (N : ℕ) (g : Lp ℂ 2 (logPolyMeasure N)) :
    ((bLineSobolevLogEquiv b N).symm g : ℝ → ℂ) =ᵐ[bLinePolyMeasure b N]
      fun t ↦ if 0 < t then ((t ^ (-b) : ℝ) : ℂ) * g (Real.log t) else 0 :=
  (memLp_logTransformInvFun (Lp.memLp g)).coeFn_toLp

/-- The weighted $L^2(\mathbb{R})$ norm on `logPolyMeasure N` equals the sum of the
squared moment norms $\int_{\mathbb{R}} |\xi^k g(\xi)|^2 \, d\xi$ for $0 \le k \le N$. -/
theorem norm_sq_logPolyMeasure_eq_sum {N : ℕ} (g : Lp ℂ 2 (logPolyMeasure N)) :
    ‖g‖ ^ 2 = ∑ k ∈ range (N + 1), ∫ ξ : ℝ, ‖g ξ * ((ξ : ℂ) ^ k)‖ ^ 2 := by
  have hnorm : ‖g‖ ^ 2 =
      ∫ ξ, ‖(g : ℝ → ℂ) ξ‖ ^ 2
        ∂(volume.withDensity (fun ξ ↦ ENNReal.ofReal (logPolyWeight N ξ))) :=
    lp_norm_sq_eq_integral g
  have hmeas_lp : Measurable (fun ξ ↦ ENNReal.ofReal (logPolyWeight N ξ)) :=
    ENNReal.measurable_ofReal.comp (measurable_logPolyWeight N)
  have hL2 : Integrable (fun ξ ↦ ‖(g : ℝ → ℂ) ξ‖ ^ 2)
      (volume.withDensity (fun ξ ↦ ENNReal.ofReal (logPolyWeight N ξ))) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  rw [integrable_withDensity_iff_integrable_smul₀' hmeas_lp.aemeasurable
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hL2
  have hg_meas : AEStronglyMeasurable (fun ξ ↦ (g : ℝ → ℂ) ξ) volume :=
    (Lp.aestronglyMeasurable g).mono_ac (volume_ac_logPolyMeasure N)
  have hdom : Integrable (fun ξ ↦ logPolyWeight N ξ * ‖(g : ℝ → ℂ) ξ‖ ^ 2) volume := by
    refine hL2.congr (ae_of_all _ fun ξ ↦ ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (logPolyWeight_nonneg N ξ)]
  have hint : ∀ k ∈ range (N + 1),
      Integrable (fun ξ : ℝ ↦ ‖(g : ℝ → ℂ) ξ * ((ξ : ℂ) ^ k)‖ ^ 2) volume := by
    intro k hk
    have hle : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
    refine hdom.mono'
      ((hg_meas.mul ((Complex.continuous_ofReal.pow k).aestronglyMeasurable)).norm.pow 2)
      (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul_log_pow_sq, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_two_mul_le_logPolyWeight hle ξ) (sq_nonneg _)
  rw [hnorm, integral_withDensity_eq_integral_toReal_smul₀ hmeas_lp.aemeasurable
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun ξ ↦ (ENNReal.ofReal (logPolyWeight N ξ)).toReal • ‖(g : ℝ → ℂ) ξ‖ ^ 2) =
      fun ξ ↦ ∑ k ∈ range (N + 1), ‖(g : ℝ → ℂ) ξ * ((ξ : ℂ) ^ k)‖ ^ 2 := by
    ext ξ
    rw [smul_eq_mul, ENNReal.toReal_ofReal (logPolyWeight_nonneg N ξ), logPolyWeight_def, sum_mul]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [norm_mul_log_pow_sq, mul_comm]
  rw [hcongr, integral_finsetSum _ hint]

end LogarithmicIsomorphism

/-! ### Indicator multiplication projections and split short exact sequences -/

section IndicatorProjections

/-- The idempotent multiplication operator $M_{\mathbf{1}_s} : L^2(\mu; \mathbb{C}) \to
L^2(\mu; \mathbb{C})$ multiplying by the indicator function $\mathbf{1}_s$ of a measurable
set $s \subseteq \alpha$. -/
def lpIndicatorProj {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : Set α} (hs : MeasurableSet s) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f)
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [((Lp.memLp (f + g)).indicator hs.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_add (((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f))
            (((Lp.memLp g).indicator hs.nullMeasurableSet).toLp (s.indicator g)),
          ((Lp.memLp f).indicator hs.nullMeasurableSet).coeFn_toLp,
          ((Lp.memLp g).indicator hs.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases hx : x ∈ s
        · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx, h5, Pi.add_apply]
        · rw [indicator_of_notMem hx, indicator_of_notMem hx, indicator_of_notMem hx, add_zero]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [((Lp.memLp (c • f)).indicator hs.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_smul c (((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f)),
          ((Lp.memLp f).indicator hs.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_smul c f] with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3]
        by_cases hx : x ∈ s
        · rw [indicator_of_mem hx, indicator_of_mem hx, h4, Pi.smul_apply]
        · rw [indicator_of_notMem hx, indicator_of_notMem hx, smul_zero] }
    1 fun f ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
        (eLpNorm_indicator_le (f : α → ℂ) hs.nullMeasurableSet)

/-- Almost-everywhere evaluation formula for `lpIndicatorProj μ hs f`. -/
theorem coeFn_lpIndicatorProj {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : Set α} (hs : MeasurableSet s) (f : Lp ℂ 2 μ) :
    (lpIndicatorProj μ hs f : α → ℂ) =ᵐ[μ] s.indicator f :=
  ((Lp.memLp f).indicator hs.nullMeasurableSet).coeFn_toLp

/-- Contraction bound `‖lpIndicatorProj μ hs f‖ ≤ ‖f‖`. -/
theorem norm_lpIndicatorProj_apply_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : Set α} (hs : MeasurableSet s) (f : Lp ℂ 2 μ) :
    ‖lpIndicatorProj μ hs f‖ ≤ ‖f‖ := by
  have h1 : ‖lpIndicatorProj μ hs‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc
    ‖lpIndicatorProj μ hs f‖
        ≤ ‖lpIndicatorProj μ hs‖ * ‖f‖ := (lpIndicatorProj μ hs).le_opNorm f
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg f)
    _ = ‖f‖ := one_mul _

/-- The indicator multiplication operator $M_{\mathbf{1}_s}$ is idempotent:
$M_{\mathbf{1}_s} \circ M_{\mathbf{1}_s} = M_{\mathbf{1}_s}$. -/
@[simp]
theorem lpIndicatorProj_idem {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : Set α} (hs : MeasurableSet s) (f : Lp ℂ 2 μ) :
    lpIndicatorProj μ hs (lpIndicatorProj μ hs f) = lpIndicatorProj μ hs f := by
  apply Lp.ext
  filter_upwards [coeFn_lpIndicatorProj μ hs (lpIndicatorProj μ hs f),
    coeFn_lpIndicatorProj μ hs f] with x h1 h2
  rw [h1]
  by_cases hx : x ∈ s <;> simp [hx, h2]

/-- Composition of two indicator multiplication operators equals multiplication by the
intersection indicator. -/
theorem lpIndicatorProj_comp_eq_inter {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) (f : Lp ℂ 2 μ) :
    lpIndicatorProj μ hs (lpIndicatorProj μ ht f) =
      lpIndicatorProj μ (hs.inter ht) f := by
  apply Lp.ext
  filter_upwards [coeFn_lpIndicatorProj μ hs (lpIndicatorProj μ ht f),
    coeFn_lpIndicatorProj μ ht f,
    coeFn_lpIndicatorProj μ (hs.inter ht) f] with x h1 h2 h3
  rw [h1, h3]
  by_cases hxs : x ∈ s <;> by_cases hxt : x ∈ t <;> simp [hxs, hxt, h2]

/-- Almost-everywhere congruence of indicator multiplication operators. -/
theorem lpIndicatorProj_congr_ae {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s =ᵐ[μ] t)
    (f : Lp ℂ 2 μ) :
    lpIndicatorProj μ hs f = lpIndicatorProj μ ht f := by
  apply Lp.ext
  filter_upwards [coeFn_lpIndicatorProj μ hs f, coeFn_lpIndicatorProj μ ht f, hst] with x h1 h2 hx
  rw [h1, h2]
  have hiff : x ∈ s ↔ x ∈ t := by simpa using hx
  by_cases hxs : x ∈ s
  · rw [indicator_of_mem hxs, indicator_of_mem (hiff.mp hxs)]
  · rw [indicator_of_notMem hxs, indicator_of_notMem (mt hiff.mpr hxs)]

/-- Indicator multiplication over a null set vanishes. -/
theorem lpIndicatorProj_eq_zero_of_measure_zero {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : Set α} (hs : MeasurableSet s) (hμs : μ s = 0) (f : Lp ℂ 2 μ) :
    lpIndicatorProj μ hs f = 0 := by
  apply Lp.ext
  have hnot : ∀ᵐ x ∂μ, x ∉ s := ae_iff.mpr (by simpa using hμs)
  filter_upwards [coeFn_lpIndicatorProj μ hs f, Lp.coeFn_zero ℂ 2 μ, hnot] with x h1 h0 hx
  rw [h1, h0, indicator_of_notMem hx, Pi.zero_apply]

/-- Additivity of indicator multiplication over essentially disjoint measurable sets. -/
theorem lpIndicatorProj_union_of_ae_disjoint {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B) (hdisj : μ (A ∩ B) = 0)
    (f : Lp ℂ 2 μ) :
    lpIndicatorProj μ (hA.union hB) f =
      lpIndicatorProj μ hA f + lpIndicatorProj μ hB f := by
  apply Lp.ext
  have hnot : ∀ᵐ x ∂μ, x ∉ A ∩ B := ae_iff.mpr (by simpa using hdisj)
  filter_upwards [coeFn_lpIndicatorProj μ (hA.union hB) f,
    Lp.coeFn_add (lpIndicatorProj μ hA f) (lpIndicatorProj μ hB f),
    coeFn_lpIndicatorProj μ hA f, coeFn_lpIndicatorProj μ hB f, hnot] with x h1 h2 h3 h4 hx
  rw [h1, h2, Pi.add_apply, h3, h4]
  by_cases hxA : x ∈ A
  · have hxB : x ∉ B := fun h ↦ hx ⟨hxA, h⟩
    rw [indicator_of_mem (Or.inl hxA), indicator_of_mem hxA, indicator_of_notMem hxB, add_zero]
  · by_cases hxB : x ∈ B
    · rw [indicator_of_mem (Or.inr hxB), indicator_of_notMem hxA, indicator_of_mem hxB, zero_add]
    · rw [indicator_of_notMem (by simp [hxA, hxB]), indicator_of_notMem hxA,
        indicator_of_notMem hxB, add_zero]

/-- Decomposition $M_{\mathbf{1}_E} = M_{\mathbf{1}_A} + M_{\mathbf{1}_B}$ for an
almost-everywhere disjoint measurable partition $E =_{\mu\text{-a.e.}} A \cup B$. -/
theorem lpIndicatorProj_eq_add_of_ae_partition {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {A B E : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B) (hE : MeasurableSet E)
    (hdisj : μ (A ∩ B) = 0) (hunion : E =ᵐ[μ] A ∪ B) (f : Lp ℂ 2 μ) :
    lpIndicatorProj μ hE f = lpIndicatorProj μ hA f + lpIndicatorProj μ hB f :=
  (lpIndicatorProj_congr_ae μ hE (hA.union hB) hunion f).trans
    (lpIndicatorProj_union_of_ae_disjoint μ hA hB hdisj f)

/-- The closed subspace $M_{\mathbf{1}_s} L^2(\mu; \mathbb{C})$ of elements supported
almost everywhere in $s$, equivalently the fixed-point subspace $\ker(I - M_{\mathbf{1}_s})$. -/
def lpSupportSubmodule {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : Set α} (hs : MeasurableSet s) : Submodule ℂ (Lp ℂ 2 μ) :=
  LinearMap.range (lpIndicatorProj μ hs).toLinearMap

/-- Membership in `lpSupportSubmodule μ hs` characterized by projection invariance. -/
theorem mem_lpSupportSubmodule_iff {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : Set α} (hs : MeasurableSet s) {f : Lp ℂ 2 μ} :
    f ∈ lpSupportSubmodule μ hs ↔ lpIndicatorProj μ hs f = f := by
  constructor
  · rintro ⟨g, rfl⟩
    exact lpIndicatorProj_idem μ hs g
  · intro h
    exact ⟨f, h⟩

/-- Membership in `lpSupportSubmodule μ hs` characterized by almost-everywhere vanishing
outside `s`. -/
theorem mem_lpSupportSubmodule_iff_ae_zero_compl {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : Set α} (hs : MeasurableSet s) {f : Lp ℂ 2 μ} :
    f ∈ lpSupportSubmodule μ hs ↔ ∀ᵐ x ∂μ, x ∉ s → f x = 0 := by
  rw [mem_lpSupportSubmodule_iff]
  constructor
  · intro h
    filter_upwards [coeFn_lpIndicatorProj μ hs f] with x hx hxs
    have heq : (lpIndicatorProj μ hs f : α → ℂ) x = f x := by rw [h]
    rw [← heq, hx, indicator_of_notMem hxs]
  · intro h
    apply Lp.ext
    filter_upwards [coeFn_lpIndicatorProj μ hs f, h] with x hx h0
    rw [hx]
    by_cases hxs : x ∈ s
    · simp [hxs]
    · simp [hxs, h0 hxs]

/-- The range of $M_{\mathbf{1}_s}$ is a closed subspace of $L^2(\mu; \mathbb{C})$. -/
theorem isClosed_lpSupportSubmodule {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : Set α} (hs : MeasurableSet s) :
    IsClosed (lpSupportSubmodule μ hs : Set (Lp ℂ 2 μ)) := by
  have heq : (lpSupportSubmodule μ hs : Set (Lp ℂ 2 μ)) =
      {f | lpIndicatorProj μ hs f = f} := by
    ext f
    exact mem_lpSupportSubmodule_iff μ hs
  rw [heq]
  exact isClosed_eq (lpIndicatorProj μ hs).continuous continuous_id

/-- Completeness of `lpSupportSubmodule μ hs`. -/
instance instCompleteSpace_lpSupportSubmodule {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : Set α} (hs : MeasurableSet s) :
    CompleteSpace (lpSupportSubmodule μ hs) :=
  (isClosed_lpSupportSubmodule μ hs).completeSpace_coe

private lemma lpSupportSubmodule_mono {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {A E : Set α} (hA : MeasurableSet A) (hE : MeasurableSet E) (hAE : A ⊆ E) :
    lpSupportSubmodule μ hA ≤ lpSupportSubmodule μ hE := by
  intro f hf
  rw [mem_lpSupportSubmodule_iff_ae_zero_compl] at hf ⊢
  filter_upwards [hf] with x hx hnot
  exact hx fun hmem ↦ hnot (hAE hmem)

/-- Continuous isometric inclusion
$M_{\mathbf{1}_A} L^2(\mu; \mathbb{C}) \hookrightarrow M_{\mathbf{1}_E} L^2(\mu; \mathbb{C})$
for measurable sets $A \subseteq E$. -/
def lpSupportIncl {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {A E : Set α} (hA : MeasurableSet A) (hE : MeasurableSet E) (hAE : A ⊆ E) :
    lpSupportSubmodule μ hA →L[ℂ] lpSupportSubmodule μ hE :=
  (Submodule.subtypeL (lpSupportSubmodule μ hA)).codRestrict (lpSupportSubmodule μ hE)
    fun f ↦ lpSupportSubmodule_mono μ hA hE hAE f.2

/-- Underlying `Lp ℂ 2 μ` coercion of `lpSupportIncl`. -/
@[simp]
theorem lpSupportIncl_coe {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {A E : Set α} (hA : MeasurableSet A) (hE : MeasurableSet E) (hAE : A ⊆ E)
    (f : lpSupportSubmodule μ hA) :
    (lpSupportIncl μ hA hE hAE f : Lp ℂ 2 μ) = f.1 := by rfl

/-- `lpSupportIncl μ hA hE hAE` is an isometry. -/
theorem lpSupportIncl_isometry {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {A E : Set α} (hA : MeasurableSet A) (hE : MeasurableSet E) (hAE : A ⊆ E) :
    Isometry (lpSupportIncl μ hA hE hAE) :=
  Isometry.of_dist_eq fun x y ↦ by simp only [Subtype.dist_eq, lpSupportIncl_coe]

/-- Injectivity of `lpSupportIncl μ hA hE hAE`. -/
theorem lpSupportIncl_injective {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {A E : Set α} (hA : MeasurableSet A) (hE : MeasurableSet E) (hAE : A ⊆ E) :
    Function.Injective (lpSupportIncl μ hA hE hAE) :=
  (lpSupportIncl_isometry μ hA hE hAE).injective

/-- Closedness of the range of `lpSupportIncl μ hA hE hAE`. -/
theorem isClosed_range_lpSupportIncl {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {A E : Set α} (hA : MeasurableSet A) (hE : MeasurableSet E) (hAE : A ⊆ E) :
    IsClosed (Set.range (lpSupportIncl μ hA hE hAE)) :=
  (lpSupportIncl_isometry μ hA hE hAE).isClosedEmbedding.isClosed_range

/-- Continuous restriction projection
$M_{\mathbf{1}_E} L^2(\mu; \mathbb{C}) \to M_{\mathbf{1}_B} L^2(\mu; \mathbb{C})$
given by $M_{\mathbf{1}_B}$. -/
def lpSupportProj {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {E B : Set α} (hE : MeasurableSet E) (hB : MeasurableSet B) :
    lpSupportSubmodule μ hE →L[ℂ] lpSupportSubmodule μ hB :=
  ((lpIndicatorProj μ hB).comp (Submodule.subtypeL (lpSupportSubmodule μ hE))).codRestrict
    (lpSupportSubmodule μ hB) fun f ↦
      (mem_lpSupportSubmodule_iff μ hB).mpr (lpIndicatorProj_idem μ hB f.1)

/-- Underlying `Lp ℂ 2 μ` coercion of `lpSupportProj`. -/
@[simp]
theorem lpSupportProj_coe {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {E B : Set α} (hE : MeasurableSet E) (hB : MeasurableSet B)
    (f : lpSupportSubmodule μ hE) :
    (lpSupportProj μ hE hB f : Lp ℂ 2 μ) = lpIndicatorProj μ hB f.1 := by rfl

/-- Right inverse splitting relation
`lpSupportProj μ hE hB (lpSupportIncl μ hB hE hBE g) = g` for `B ⊆ E`. -/
theorem lpSupportProj_comp_incl_right {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {E B : Set α} (hE : MeasurableSet E) (hB : MeasurableSet B) (hBE : B ⊆ E)
    (g : lpSupportSubmodule μ hB) :
    lpSupportProj μ hE hB (lpSupportIncl μ hB hE hBE g) = g := by
  apply Subtype.ext
  exact (mem_lpSupportSubmodule_iff μ hB).mp g.2

/-- Surjectivity of `lpSupportProj μ hE hB` when `B ⊆ E`. -/
theorem lpSupportProj_surjective {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {E B : Set α} (hE : MeasurableSet E) (hB : MeasurableSet B) (hBE : B ⊆ E) :
    Function.Surjective (lpSupportProj μ hE hB) :=
  fun g ↦ ⟨lpSupportIncl μ hB hE hBE g, lpSupportProj_comp_incl_right μ hE hB hBE g⟩

/-- Vanishing of `lpSupportProj μ hE hB ∘ lpSupportIncl μ hA hE hAE` when `μ (A ∩ B) = 0`. -/
theorem lpSupportProj_comp_incl_left {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {A B E : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B) (hE : MeasurableSet E)
    (hAE : A ⊆ E) (hdisj : μ (A ∩ B) = 0) (g : lpSupportSubmodule μ hA) :
    lpSupportProj μ hE hB (lpSupportIncl μ hA hE hAE g) = 0 := by
  apply Subtype.ext
  rw [lpSupportProj_coe, lpSupportIncl_coe, Submodule.coe_zero]
  have hg : lpIndicatorProj μ hA g.1 = g.1 := (mem_lpSupportSubmodule_iff μ hA).mp g.2
  rw [← hg, lpIndicatorProj_comp_eq_inter μ hB hA g.1]
  exact lpIndicatorProj_eq_zero_of_measure_zero μ (hB.inter hA)
    (by simpa [Set.inter_comm] using hdisj) g.1

/-- Exactness of the support-subspace sequence at the middle term:
$\ker(M_{\mathbf{1}_B}|_{M_{\mathbf{1}_E} L^2(\mu)}) =
\mathrm{im}(M_{\mathbf{1}_A} \hookrightarrow M_{\mathbf{1}_E})$
whenever $A \subseteq E$, $\mu(A \cap B) = 0$, and $E =_{\mu\text{-a.e.}} A \cup B$. -/
theorem ker_lpSupportProj_eq_range_lpSupportIncl {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {A B E : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hE : MeasurableSet E) (hAE : A ⊆ E) (hdisj : μ (A ∩ B) = 0)
    (hunion : E =ᵐ[μ] A ∪ B) :
    LinearMap.ker (lpSupportProj μ hE hB).toLinearMap =
      LinearMap.range (lpSupportIncl μ hA hE hAE).toLinearMap := by
  ext f
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, LinearMap.mem_range]
  constructor
  · intro hf
    have hfB : lpIndicatorProj μ hB f.1 = 0 := by
      rw [← lpSupportProj_coe μ hE hB f]
      exact (congrArg Subtype.val hf).trans Submodule.coe_zero
    have hfE : lpIndicatorProj μ hE f.1 = f.1 := (mem_lpSupportSubmodule_iff μ hE).mp f.2
    have hfA : lpIndicatorProj μ hA f.1 = f.1 := by
      have hsplit := lpIndicatorProj_eq_add_of_ae_partition μ hA hB hE hdisj hunion f.1
      rw [hfE, hfB, add_zero] at hsplit
      exact hsplit.symm
    exact ⟨⟨f.1, (mem_lpSupportSubmodule_iff μ hA).mpr hfA⟩,
      Subtype.ext (lpSupportIncl_coe _ _ _ _ _)⟩
  · rintro ⟨g, rfl⟩
    exact lpSupportProj_comp_incl_left μ hA hB hE hAE hdisj g

/-- Open mapping property of `lpSupportProj μ hE hB` for `B ⊆ E` (via its isometric right
inverse `lpSupportIncl μ hB hE hBE`). -/
theorem isOpenMap_lpSupportProj {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {E B : Set α} (hE : MeasurableSet E) (hB : MeasurableSet B) (hBE : B ⊆ E) :
    IsOpenMap (lpSupportProj μ hE hB) := by
  intro U hU
  rw [Metric.isOpen_iff] at hU ⊢
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨ε, hε, hball⟩ := hU x hx
  refine ⟨ε, hε, fun z hz ↦ ?_⟩
  let x' : lpSupportSubmodule μ hE :=
    x + lpSupportIncl μ hB hE hBE (z - lpSupportProj μ hE hB x)
  have hdist : dist x' x < ε := by
    rw [dist_eq_norm, add_sub_cancel_left, ← dist_zero_right]
    have hdist0 :
        dist (lpSupportIncl μ hB hE hBE (z - lpSupportProj μ hE hB x)) 0 =
          dist (z - lpSupportProj μ hE hB x) 0 := by
      rw [← map_zero (lpSupportIncl μ hB hE hBE)]
      exact (lpSupportIncl_isometry μ hB hE hBE).dist_eq _ _
    rw [hdist0, dist_zero_right, ← dist_eq_norm]
    exact Metric.mem_ball.mp hz
  refine ⟨x', hball (Metric.mem_ball.mpr hdist), ?_⟩
  simp only [x', map_add, lpSupportProj_comp_incl_right, add_sub_cancel]

/-- The idempotent multiplication operator $M_{\mathbf{1}_s} : W_b^{2N,2}(\mathbb{R}_{>0}) \to
W_b^{2N,2}(\mathbb{R}_{>0})$ multiplying by the indicator function $\mathbf{1}_s$ of a measurable
set $s \subseteq \mathbb{R}$. -/
abbrev bLineSobolevIndicatorProj (b : ℝ) (N : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    BLineSobolevSpace b N →L[ℂ] BLineSobolevSpace b N :=
  lpIndicatorProj (bLinePolyMeasure b N) hs

/-- Almost-everywhere evaluation formula for `bLineSobolevIndicatorProj b N hs f`. -/
theorem coeFn_bLineSobolevIndicatorProj {b : ℝ} {N : ℕ} {s : Set ℝ} (hs : MeasurableSet s)
    (f : BLineSobolevSpace b N) :
    (bLineSobolevIndicatorProj b N hs f : ℝ → ℂ) =ᵐ[bLinePolyMeasure b N] s.indicator f :=
  coeFn_lpIndicatorProj (bLinePolyMeasure b N) hs f

/-- Contraction bound `‖bLineSobolevIndicatorProj b N hs f‖ ≤ ‖f‖`. -/
theorem norm_bLineSobolevIndicatorProj_apply_le {b : ℝ} {N : ℕ} {s : Set ℝ}
    (hs : MeasurableSet s) (f : BLineSobolevSpace b N) :
    ‖bLineSobolevIndicatorProj b N hs f‖ ≤ ‖f‖ :=
  norm_lpIndicatorProj_apply_le (bLinePolyMeasure b N) hs f

/-- The indicator multiplication operator $M_{\mathbf{1}_s}$ is idempotent:
$M_{\mathbf{1}_s} \circ M_{\mathbf{1}_s} = M_{\mathbf{1}_s}$. -/
theorem bLineSobolevIndicatorProj_idem {b : ℝ} {N : ℕ} {s : Set ℝ} (hs : MeasurableSet s)
    (f : BLineSobolevSpace b N) :
    bLineSobolevIndicatorProj b N hs (bLineSobolevIndicatorProj b N hs f) =
      bLineSobolevIndicatorProj b N hs f :=
  lpIndicatorProj_idem (bLinePolyMeasure b N) hs f

/-- Composition of two indicator multiplication operators equals multiplication by the
intersection indicator. -/
theorem bLineSobolevIndicatorProj_comp_eq_inter {b : ℝ} {N : ℕ} {s t : Set ℝ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (f : BLineSobolevSpace b N) :
    bLineSobolevIndicatorProj b N hs (bLineSobolevIndicatorProj b N ht f) =
      bLineSobolevIndicatorProj b N (hs.inter ht) f :=
  lpIndicatorProj_comp_eq_inter (bLinePolyMeasure b N) hs ht f

/-- Decomposition $M_{\mathbf{1}_E} = M_{\mathbf{1}_A} + M_{\mathbf{1}_B}$ on
$W_b^{2N,2}(\mathbb{R}_{>0})$ for an almost-everywhere disjoint measurable partition
$E =_{\mu_{b,N}\text{-a.e.}} A \cup B$. -/
theorem bLineSobolevIndicatorProj_eq_add_of_ae_partition {b : ℝ} {N : ℕ} {A B E : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hE : MeasurableSet E)
    (hdisj : bLinePolyMeasure b N (A ∩ B) = 0)
    (hunion : E =ᵐ[bLinePolyMeasure b N] A ∪ B) (f : BLineSobolevSpace b N) :
    bLineSobolevIndicatorProj b N hE f =
      bLineSobolevIndicatorProj b N hA f + bLineSobolevIndicatorProj b N hB f :=
  lpIndicatorProj_eq_add_of_ae_partition (bLinePolyMeasure b N) hA hB hE hdisj hunion f

/-- The closed subspace $M_{\mathbf{1}_s} W_b^{2N,2}(\mathbb{R}_{>0})$ of elements supported
almost everywhere in $s$, equivalently the fixed-point subspace $\ker(I - M_{\mathbf{1}_s})$. -/
abbrev bLineSobolevSupportSubmodule (b : ℝ) (N : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    Submodule ℂ (BLineSobolevSpace b N) :=
  lpSupportSubmodule (bLinePolyMeasure b N) hs

/-- Membership in `bLineSobolevSupportSubmodule b N hs` characterized by projection invariance. -/
theorem mem_bLineSobolevSupportSubmodule_iff {b : ℝ} {N : ℕ} {s : Set ℝ} (hs : MeasurableSet s)
    {f : BLineSobolevSpace b N} :
    f ∈ bLineSobolevSupportSubmodule b N hs ↔ bLineSobolevIndicatorProj b N hs f = f :=
  mem_lpSupportSubmodule_iff (bLinePolyMeasure b N) hs

/-- Membership in `bLineSobolevSupportSubmodule b N hs` characterized by almost-everywhere vanishing
outside `s`. -/
theorem mem_bLineSobolevSupportSubmodule_iff_ae_zero_compl {b : ℝ} {N : ℕ} {s : Set ℝ}
    (hs : MeasurableSet s) {f : BLineSobolevSpace b N} :
    f ∈ bLineSobolevSupportSubmodule b N hs ↔
      ∀ᵐ t ∂(bLinePolyMeasure b N), t ∉ s → f t = 0 :=
  mem_lpSupportSubmodule_iff_ae_zero_compl (bLinePolyMeasure b N) hs

/-- The range of $M_{\mathbf{1}_s}$ is a closed subspace of $W_b^{2N,2}(\mathbb{R}_{>0})$. -/
theorem isClosed_bLineSobolevSupportSubmodule (b : ℝ) (N : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    IsClosed (bLineSobolevSupportSubmodule b N hs : Set (BLineSobolevSpace b N)) :=
  isClosed_lpSupportSubmodule (bLinePolyMeasure b N) hs

end IndicatorProjections

end PaperLib.HardySobolev
