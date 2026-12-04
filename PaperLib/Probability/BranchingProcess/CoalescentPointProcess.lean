/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.CDF

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Probability.Hazard

/-!
# Coalescent Point Processes, Inverse Tail Distributions, and Ultrametric Trees

This module develops the foundational analytic and combinatorial objects of coalescent point
processes (CPPs), inverse tail distributions, reversed reconstructed process (RRP) hazard rates,
ultrametric coalescent tip distances, and descending coalescent and inter-coalescent waiting
times. All results are proved under standard Lean axioms:

1. **Inverse tail distributions and RRP effective death rates**:
   `ProbabilityTheory.invTailFun` ($F_H^{\mathrm{IT}}(\tau) = (1 - F_H(\tau))^{-1}$),
   `ProbabilityTheory.cdfOfInvTail` ($F_H(\tau) = 1 - (F_H^{\mathrm{IT}}(\tau))^{-1}$), two-sided
   inversions, derivative identity $f_H(\tau) = {F_H^{\mathrm{IT}}}'(\tau) /
   (F_H^{\mathrm{IT}}(\tau))^2$, RRP effective death rate `ProbabilityTheory.rrpDeathRate`
   ($\mu_{\mathrm{eff}}(\tau) = f_H(\tau)/(1 - F_H(\tau))$), logarithmic derivative
   `ProbabilityTheory.hasDerivAt_log_invTailFun`, hazard reconstruction
   `ProbabilityTheory.cdf_eq_one_sub_exp_neg_integral_rrpDeathRate` via `TauCeti.Probability`, and
   truncated conditional node-height CDF and density `ProbabilityTheory.condNodeCdf`,
   `ProbabilityTheory.condNodePdf`.
2. **Shifted geometric leaf-count measure**:
   `ProbabilityTheory.cppLeafCount` assigning mass $p^{n - 1}(1 - p)$ to $n \ge 1$ and $0$ to
   $n = 0$, with `ProbabilityTheory.isProbabilityMeasure_cppLeafCount` for $0 \le p < 1$.
3. **Ultrametric pairwise tip distance**:
   `ProbabilityTheory.cppTipDist` on a CPP comb sequence `h : ℕ → ℝ`, proving symmetry,
   nonnegativity, and the ultrametric triangle inequality
   `cppTipDist h i k ≤ max (cppTipDist h i j) (cppTipDist h j k)`.
4. **Coalescent event times and inter-coalescent waiting times**:
   `ProbabilityTheory.cppCoalescentTime` ($T_1 = t$, $T_k = H_{(n + 1 - k)}$ for $2 \le k \le n$)
   and `ProbabilityTheory.cppWaitingTime` ($W_k = T_k - T_{k + 1}$), proving monotonicity,
   nonnegativity, and the telescoping stem-age sum `∑ k ∈ Icc 1 n, cppWaitingTime t h n k = t`.

## Main definitions

* `ProbabilityTheory.invTailFun`, `ProbabilityTheory.cdfOfInvTail`,
  `ProbabilityTheory.rrpDeathRate`, `ProbabilityTheory.condNodeCdf`,
  `ProbabilityTheory.condNodePdf`: inverse tail transform, RRP effective death rate, and
  conditional node-height CDF and density.
* `ProbabilityTheory.cppLeafCount`: shifted geometric leaf-count measure on `ℕ`.
* `ProbabilityTheory.cppTipDist`: pairwise ultrametric distance on CPP tips.
* `ProbabilityTheory.cppCoalescentTime`, `ProbabilityTheory.cppWaitingTime`: descending
  coalescent event times and inter-coalescent waiting times.

## Main results

* `ProbabilityTheory.cdfOfInvTail_invTailFun`, `ProbabilityTheory.invTailFun_cdfOfInvTail`,
  `ProbabilityTheory.hasDerivAt_cdfOfInvTail`, `ProbabilityTheory.hasDerivAt_log_invTailFun`,
  `ProbabilityTheory.cdf_eq_one_sub_exp_neg_integral_rrpDeathRate`,
  `ProbabilityTheory.hasDerivAt_condNodeCdf`: inverse tail inversion, hazard reconstruction, and
  conditional node-height differentiation.
* `ProbabilityTheory.cppLeafCount_apply_singleton`,
  `ProbabilityTheory.isProbabilityMeasure_cppLeafCount`: leaf-count singleton mass and
  probability measure verification.
* `ProbabilityTheory.cppTipDist_self`, `ProbabilityTheory.cppTipDist_symm`,
  `ProbabilityTheory.cppTipDist_succ`, `ProbabilityTheory.cppTipDist_nonneg`,
  `ProbabilityTheory.cppTipDist_ultrametric`: ultrametric properties of CPP tip distances.
* `ProbabilityTheory.cppCoalescentTime_antitone`, `ProbabilityTheory.cppWaitingTime_nonneg`,
  `ProbabilityTheory.sum_cppWaitingTime`: monotonicity, nonnegativity, and stem-age telescoping
  for coalescent and inter-coalescent waiting times.

## References

* L. Popovic, "Asymptotic genealogy of a critical branching process",
  *Ann. Appl. Probab.* **14** (2004), no. 4, 2120–2148, doi:10.1214/105051604000000486.
* T. Gernhard, "The conditioned reconstructed process",
  *J. Theoret. Biol.* **253** (2008), no. 4, 769–778, doi:10.1016/j.jtbi.2008.04.005.
* A. Lambert, "The contour of splitting trees is a Lévy process",
  *Ann. Probab.* **38** (2010), no. 1, 348–395, doi:10.1214/09-aop485.
* A. Lambert and T. Stadler, "Birth–death models and coalescent point processes: The shape and
  probability of reconstructed phylogenies", *Theor. Popul. Biol.* **90** (2013), 113–128,
  doi:10.1016/j.tpb.2013.10.002.

## Tags

coalescent point process, inverse tail distribution, reversed reconstructed process, hazard rate,
ultrametric tree
-/

public section

noncomputable section

open Finset Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Inverse Tail Distributions, RRP Hazard Rate, and Truncated Node-Height Law -/

section InverseTail

/-- Inverse tail distribution $F_H^{\mathrm{IT}}(\tau) := (1 - F_H(\tau))^{-1}$ of a cumulative
distribution function $F_H : \mathbb{R} \to \mathbb{R}$. -/
@[expose] def invTailFun (F : ℝ → ℝ) (τ : ℝ) : ℝ :=
  (1 - F τ)⁻¹

/-- Definitional unfolding of `ProbabilityTheory.invTailFun`. -/
theorem invTailFun_def (F : ℝ → ℝ) : invTailFun F = fun τ ↦ (1 - F τ)⁻¹ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.invTailFun`. -/
@[simp, grind =]
theorem invTailFun_apply (F : ℝ → ℝ) (τ : ℝ) : invTailFun F τ = (1 - F τ)⁻¹ := rfl

/-- Recovery of a cumulative distribution function from its inverse tail function:
$F_H(\tau) = 1 - (F_H^{\mathrm{IT}}(\tau))^{-1}$. -/
@[expose] def cdfOfInvTail (FIT : ℝ → ℝ) (τ : ℝ) : ℝ :=
  1 - (FIT τ)⁻¹

/-- Definitional unfolding of `ProbabilityTheory.cdfOfInvTail`. -/
theorem cdfOfInvTail_def (FIT : ℝ → ℝ) : cdfOfInvTail FIT = fun τ ↦ 1 - (FIT τ)⁻¹ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.cdfOfInvTail`. -/
@[simp, grind =]
theorem cdfOfInvTail_apply (FIT : ℝ → ℝ) (τ : ℝ) : cdfOfInvTail FIT τ = 1 - (FIT τ)⁻¹ := rfl

/-- Left inverse relation `cdfOfInvTail (invTailFun F) τ = F τ` whenever `F τ < 1`. -/
theorem cdfOfInvTail_invTailFun {F : ℝ → ℝ} {τ : ℝ} (hF : F τ < 1) :
    cdfOfInvTail (invTailFun F) τ = F τ := by
  have hne : 1 - F τ ≠ 0 := (sub_pos.mpr hF).ne'
  rw [cdfOfInvTail_apply, invTailFun_apply, ← eq_inv_of_mul_eq_one_right (inv_mul_cancel₀ hne),
    sub_sub_cancel]

/-- Right inverse relation `invTailFun (cdfOfInvTail FIT) τ = FIT τ` whenever `0 < FIT τ`. -/
theorem invTailFun_cdfOfInvTail {FIT : ℝ → ℝ} {τ : ℝ} (hFIT : 0 < FIT τ) :
    invTailFun (cdfOfInvTail FIT) τ = FIT τ := by
  have hne : FIT τ ≠ 0 := hFIT.ne'
  rw [invTailFun_apply, cdfOfInvTail_apply, sub_sub_cancel,
    ← eq_inv_of_mul_eq_one_right (inv_mul_cancel₀ hne)]

/-- Node-height density in terms of the inverse tail distribution:
if `FIT` has derivative `d` at `τ` and `FIT τ ≠ 0`, then `cdfOfInvTail FIT` has derivative
`d / (FIT τ) ^ 2` at `τ`. -/
theorem hasDerivAt_cdfOfInvTail {FIT : ℝ → ℝ} {d τ : ℝ} (hFIT : HasDerivAt FIT d τ)
    (hpos : FIT τ ≠ 0) :
    HasDerivAt (cdfOfInvTail FIT) (d / (FIT τ) ^ 2) τ :=
  ((hFIT.inv hpos).const_sub (1 : ℝ)).congr_deriv (by ring)

/-- Effective death rate $\mu_{\mathrm{eff}}(\tau) := f_H(\tau) / (1 - F_H(\tau))$ of the
reversed reconstructed process (RRP). -/
@[expose] def rrpDeathRate (F f : ℝ → ℝ) (τ : ℝ) : ℝ :=
  f τ / (1 - F τ)

/-- Definitional unfolding of `ProbabilityTheory.rrpDeathRate`. -/
theorem rrpDeathRate_def (F f : ℝ → ℝ) : rrpDeathRate F f = fun τ ↦ f τ / (1 - F τ) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.rrpDeathRate`. -/
@[simp, grind =]
theorem rrpDeathRate_apply (F f : ℝ → ℝ) (τ : ℝ) : rrpDeathRate F f τ = f τ / (1 - F τ) := rfl

/-- Derivative of $\log F_H^{\mathrm{IT}}(\tau) = -\log(1 - F_H(\tau))$ equals the RRP effective
death rate whenever `F` has derivative `d` at `τ` and `F τ < 1`. -/
theorem hasDerivAt_log_invTailFun {F : ℝ → ℝ} {d τ : ℝ} (hF : HasDerivAt F d τ) (hlt : F τ < 1) :
    HasDerivAt (fun s ↦ Real.log (invTailFun F s)) (rrpDeathRate F (fun _ ↦ d) τ) τ := by
  have hpos : 0 < 1 - F τ := sub_pos.mpr hlt
  have h1 : HasDerivAt (fun s ↦ 1 - F s) (-d) τ := hF.const_sub (1 : ℝ)
  have h2 : HasDerivAt (invTailFun F) (-(-d) / (1 - F τ) ^ 2) τ := h1.inv hpos.ne'
  have h3 := h2.log (inv_ne_zero hpos.ne')
  refine h3.congr_deriv ?_
  simp only [invTailFun_apply, rrpDeathRate_apply, neg_neg]
  field_simp [hpos.ne']

/-- Hazard reconstruction for a nonnegative node-height density `f` on `[0, ∞)`: whenever
`cdf μ x < 1`, `cdf μ x = 1 - exp (-∫ t in 0..x, rrpDeathRate (cdf μ) f t)`. -/
theorem cdf_eq_one_sub_exp_neg_integral_rrpDeathRate {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (h0 : μ (Iio 0) = 0) {x : ℝ} (hSx : cdf μ x < 1) :
    cdf μ x = 1 - Real.exp (-∫ t in (0 : ℝ)..x, rrpDeathRate (cdf μ) f t) := by
  have h := TauCeti.Probability.one_sub_cdf_eq_exp_neg_integral_of_eq_withDensity
    hμ hfm hnn h0 hSx
  rw [rrpDeathRate_def, ← h, sub_sub_cancel]

/-- Normalized conditional node-height CDF $F(\tau) := F_H(\tau) / F_H(t)$ given $H \le t$. -/
@[expose] def condNodeCdf (F : ℝ → ℝ) (t τ : ℝ) : ℝ :=
  F τ / F t

/-- Definitional unfolding of `ProbabilityTheory.condNodeCdf`. -/
theorem condNodeCdf_def (F : ℝ → ℝ) (t : ℝ) : condNodeCdf F t = fun τ ↦ F τ / F t := rfl

/-- Pointwise evaluation of `ProbabilityTheory.condNodeCdf`. -/
@[simp, grind =]
theorem condNodeCdf_apply (F : ℝ → ℝ) (t τ : ℝ) : condNodeCdf F t τ = F τ / F t := rfl

/-- Boundary evaluation `condNodeCdf F t t = 1` when `F t ≠ 0`. -/
theorem condNodeCdf_self {F : ℝ → ℝ} {t : ℝ} (ht : F t ≠ 0) : condNodeCdf F t t = 1 :=
  div_self ht

/-- Normalized conditional node-height density $f(\tau) := f_H(\tau) / F_H(t)$ given $H \le t$. -/
@[expose] def condNodePdf (F f : ℝ → ℝ) (t τ : ℝ) : ℝ :=
  f τ / F t

/-- Definitional unfolding of `ProbabilityTheory.condNodePdf`. -/
theorem condNodePdf_def (F f : ℝ → ℝ) (t : ℝ) : condNodePdf F f t = fun τ ↦ f τ / F t := rfl

/-- Pointwise evaluation of `ProbabilityTheory.condNodePdf`. -/
@[simp, grind =]
theorem condNodePdf_apply (F f : ℝ → ℝ) (t τ : ℝ) : condNodePdf F f t τ = f τ / F t := rfl

/-- Derivative of `condNodeCdf F t` equals `condNodePdf F (fun _ ↦ d) t` whenever `F` has
derivative `d` at `τ`. -/
theorem hasDerivAt_condNodeCdf {F : ℝ → ℝ} {d t τ : ℝ} (hF : HasDerivAt F d τ) :
    HasDerivAt (condNodeCdf F t) (condNodePdf F (fun _ ↦ d) t τ) τ := by
  simpa [condNodeCdf_def, condNodePdf_apply] using hF.div_const (F t)

end InverseTail

/-! ### 2. Shifted Geometric Leaf-Count Distribution -/

section LeafCount

/-- Shifted geometric leaf-count probability measure on `ℕ` for a CPP with stem survival
probability `p = F_H(t) ∈ [0, 1)`, assigning mass `p ^ (n - 1) * (1 - p)` to `n ≥ 1` and `0` to
`n = 0`. -/
@[expose] def cppLeafCount (p : ℝ) : Measure ℕ :=
  Measure.sum fun n : ℕ ↦ ENNReal.ofReal (if n = 0 then 0 else p ^ (n - 1) * (1 - p)) •
    Measure.dirac n

/-- Definitional unfolding of `ProbabilityTheory.cppLeafCount`. -/
theorem cppLeafCount_def (p : ℝ) :
    cppLeafCount p =
      Measure.sum fun n : ℕ ↦ ENNReal.ofReal (if n = 0 then 0 else p ^ (n - 1) * (1 - p)) •
        Measure.dirac n :=
  rfl

/-- Singleton mass of `ProbabilityTheory.cppLeafCount`. -/
@[simp]
theorem cppLeafCount_apply_singleton (p : ℝ) (n : ℕ) :
    cppLeafCount p {n} = ENNReal.ofReal (if n = 0 then 0 else p ^ (n - 1) * (1 - p)) := by
  rw [cppLeafCount_def, Measure.sum_apply _ (measurableSet_singleton n), tsum_eq_single n]
  · simp
  · intro m hm
    simp [hm.symm]

/-- Zero-leaf mass vanishes: `cppLeafCount p {0} = 0`. -/
theorem cppLeafCount_zero (p : ℝ) : cppLeafCount p {0} = 0 := by
  simp

/-- Positive leaf-count mass: `cppLeafCount p {n + 1} = ENNReal.ofReal (p ^ n * (1 - p))`. -/
theorem cppLeafCount_succ (p : ℝ) (n : ℕ) :
    cppLeafCount p {n + 1} = ENNReal.ofReal (p ^ n * (1 - p)) := by
  simp

/-- For `0 ≤ p < 1`, `ProbabilityTheory.cppLeafCount p` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_cppLeafCount {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    IsProbabilityMeasure (cppLeafCount p) := by
  refine ⟨?_⟩
  rw [cppLeafCount_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  have hgeom : Summable (fun n : ℕ ↦ p ^ n * (1 - p)) :=
    (summable_geometric_of_lt_one hp0 hp1).mul_right (1 - p)
  have hsumm : Summable (fun i : ℕ ↦ if i = 0 then (0 : ℝ) else p ^ (i - 1) * (1 - p)) := by
    rw [← summable_nat_add_iff 1]
    simpa [Nat.add_one_ne_zero, Nat.add_sub_cancel] using hgeom
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by split_ifs <;> positivity) hsumm,
    hsumm.tsum_eq_zero_add]
  simp only [↓reduceIte, Nat.add_one_ne_zero, Nat.add_sub_cancel, zero_add,
    ((hasSum_geometric_of_lt_one hp0 hp1).mul_right (1 - p)).tsum_eq,
    inv_mul_cancel₀ (sub_pos.mpr hp1).ne', ENNReal.ofReal_one]

end LeafCount

/-! ### 3. Ultrametric Pairwise Tip Distance -/

section Ultrametric

/-- Pairwise coalescent distance between tips `i` and `j` in a CPP comb representation with
inter-tip node heights `h : ℕ → ℝ`: `0` when `i = j`, and the maximum of `h r` for
`min i j ≤ r < max i j` when `i ≠ j`. -/
@[expose] def cppTipDist (h : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if hij : i = j then 0
  else (Finset.Ico (min i j) (max i j)).sup' (Finset.nonempty_Ico.mpr (by omega)) h

/-- Diagonal tip distance vanishes: `cppTipDist h i i = 0`. -/
@[simp]
theorem cppTipDist_self (h : ℕ → ℝ) (i : ℕ) : cppTipDist h i i = 0 := by
  simp [cppTipDist]

/-- Symmetry of pairwise CPP tip distance: `cppTipDist h i j = cppTipDist h j i`. -/
theorem cppTipDist_symm (h : ℕ → ℝ) (i j : ℕ) : cppTipDist h i j = cppTipDist h j i := by
  by_cases hij : i = j
  · simp [hij]
  · have hji : j ≠ i := Ne.symm hij
    simp only [cppTipDist, hij, hji, ↓reduceDIte, min_comm, max_comm]

/-- Adjacent tips `i` and `i + 1` coalesce at height `h i`. -/
@[simp]
theorem cppTipDist_succ (h : ℕ → ℝ) (i : ℕ) : cppTipDist h i (i + 1) = h i := by
  have hne : i ≠ i + 1 := by omega
  simp only [cppTipDist, hne, ↓reduceDIte, Nat.min_eq_left (Nat.le_succ i),
    Nat.max_eq_right (Nat.le_succ i), Nat.Ico_succ_singleton, sup'_singleton]

/-- Nonnegativity of CPP tip distance when node heights are nonnegative. -/
theorem cppTipDist_nonneg {h : ℕ → ℝ} (hh : ∀ r, 0 ≤ h r) (i j : ℕ) :
    0 ≤ cppTipDist h i j := by
  by_cases hij : i = j
  · simp [hij]
  · simp only [cppTipDist, hij, ↓reduceDIte]
    obtain ⟨r, hr⟩ := Finset.nonempty_Ico.mpr (by omega : min i j < max i j)
    exact (hh r).trans (le_sup' h hr)

/-- **Ultrametric triangle inequality** for CPP tip distances when node heights are nonnegative:
`cppTipDist h i k ≤ max (cppTipDist h i j) (cppTipDist h j k)`. -/
theorem cppTipDist_ultrametric {h : ℕ → ℝ} (hh : ∀ r, 0 ≤ h r) (i j k : ℕ) :
    cppTipDist h i k ≤ max (cppTipDist h i j) (cppTipDist h j k) := by
  by_cases hik : i = k
  · rw [hik, cppTipDist_self]
    exact le_max_of_le_left (cppTipDist_nonneg hh k j)
  · simp only [cppTipDist, hik, ↓reduceDIte, sup'_le_iff, Finset.mem_Ico]
    intro r hr
    by_cases hmem : min i j ≤ r ∧ r < max i j
    · have hij : i ≠ j := by omega
      refine le_max_of_le_left ?_
      simp only [hij, ↓reduceDIte]
      exact le_sup' h (Finset.mem_Ico.mpr hmem)
    · have hjk : j ≠ k := by omega
      have hmem2 : min j k ≤ r ∧ r < max j k := by omega
      refine le_max_of_le_right ?_
      simp only [hjk, ↓reduceDIte]
      exact le_sup' h (Finset.mem_Ico.mpr hmem2)

end Ultrametric

/-! ### 4. Coalescent Event Times and Inter-Coalescent Waiting Times -/

section CoalescentTimes

/-- Coalescent event time $T_k$ measured backward from the present in a CPP with stem age $t$,
$n$ leaves, and inter-tip node heights $h : \mathbb{N} \to \mathbb{R}$: $T_1 = t$,
$T_k = H_{(n + 1 - k)}$ for $2 \le k \le n$ (the $(n + 1 - k)$-th ascending order statistic of
$h_0, \dots, h_{n - 2}$), and $0$ for $k > n$. -/
@[expose] def cppCoalescentTime (t : ℝ) (h : ℕ → ℝ) (n k : ℕ) : ℝ :=
  if hk1 : k ≤ 1 then t
  else if hk : k ≤ n then
    let hFin : Fin (n - 1) → ℝ := fun i ↦ h i.1
    hFin (Tuple.sort hFin ⟨n - k, by omega⟩)
  else 0

/-- Root coalescent time equals the stem age: `cppCoalescentTime t h n 1 = t`. -/
@[simp]
theorem cppCoalescentTime_one (t : ℝ) (h : ℕ → ℝ) (n : ℕ) : cppCoalescentTime t h n 1 = t := by
  simp [cppCoalescentTime]

/-- Beyond the $n$-th event ($k > n \ge 1$), `cppCoalescentTime t h n k = 0`. -/
@[simp]
theorem cppCoalescentTime_of_gt (t : ℝ) (h : ℕ → ℝ) {n k : ℕ} (hn : 1 ≤ n) (hk : n < k) :
    cppCoalescentTime t h n k = 0 := by
  have hk1 : ¬ k ≤ 1 := by omega
  have hkn : ¬ k ≤ n := by omega
  simp [cppCoalescentTime, hk1, hkn]

/-- Coalescent times are nonincreasing in $k \in \{1, \dots, n\}$ whenever $h_r \le t$
for all $r$. -/
theorem cppCoalescentTime_antitone {t : ℝ} {h : ℕ → ℝ} (hht : ∀ r, h r ≤ t)
    {n j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (hk : k ≤ n) :
    cppCoalescentTime t h n k ≤ cppCoalescentTime t h n j := by
  by_cases hj1 : j = 1
  · subst hj1
    by_cases hk1 : k = 1
    · simp [hk1]
    · have hk1' : ¬ k ≤ 1 := by omega
      simp only [cppCoalescentTime, hk1', hk, ↓reduceDIte]
      exact hht _
  · have hj1' : ¬ j ≤ 1 := by omega
    have hk1' : ¬ k ≤ 1 := by omega
    have hjn : j ≤ n := hjk.trans hk
    simp only [cppCoalescentTime, hj1', hk1', hjn, hk, ↓reduceDIte]
    let hFin : Fin (n - 1) → ℝ := fun i ↦ h i.1
    exact Tuple.monotone_sort hFin (Fin.mk_le_mk.mpr (by omega))

/-- Inter-coalescent waiting time $W_k := T_k - T_{k + 1}$ between the $k$-th and $(k + 1)$-st
coalescent events. -/
@[expose] def cppWaitingTime (t : ℝ) (h : ℕ → ℝ) (n k : ℕ) : ℝ :=
  cppCoalescentTime t h n k - cppCoalescentTime t h n (k + 1)

/-- Definitional unfolding of `ProbabilityTheory.cppWaitingTime`. -/
theorem cppWaitingTime_def (t : ℝ) (h : ℕ → ℝ) (n k : ℕ) :
    cppWaitingTime t h n k = cppCoalescentTime t h n k - cppCoalescentTime t h n (k + 1) :=
  rfl

/-- Nonnegativity of inter-coalescent waiting times $W_k \ge 0$ for $1 \le k \le n$ whenever
$0 \le t$ and $0 \le h_r \le t$. -/
theorem cppWaitingTime_nonneg {t : ℝ} (ht : 0 ≤ t) {h : ℕ → ℝ} (hh0 : ∀ r, 0 ≤ h r)
    (hht : ∀ r, h r ≤ t) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    0 ≤ cppWaitingTime t h n k := by
  rw [cppWaitingTime_def, sub_nonneg]
  by_cases hlt : k < n
  · exact cppCoalescentTime_antitone hht hk1 (Nat.le_succ k) hlt
  · have hkn_eq : k = n := Nat.le_antisymm hkn (Nat.not_lt.mp hlt)
    subst hkn_eq
    rw [cppCoalescentTime_of_gt t h hk1 (Nat.lt_succ_self k)]
    by_cases hk1_eq : k = 1
    · simp [hk1_eq, ht]
    · have hk1' : ¬ k ≤ 1 := by omega
      simp only [cppCoalescentTime, hk1', le_rfl, ↓reduceDIte]
      exact hh0 _

/-- Telescoping identity: the inter-coalescent waiting times $W_1, \dots, W_n$ sum to the stem
age $t$ whenever $n \ge 1$. -/
theorem sum_cppWaitingTime (t : ℝ) (h : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, cppWaitingTime t h n k = t := by
  have hsum : ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Finset.Ico 1 (m + 1), cppWaitingTime t h n k =
        cppCoalescentTime t h n 1 - cppCoalescentTime t h n (m + 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp [cppWaitingTime_def]
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top (by omega), ih, cppWaitingTime_def]
      ring
  rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one, hsum n hn, cppCoalescentTime_one,
    cppCoalescentTime_of_gt t h hn (Nat.lt_succ_self n), sub_zero]

end CoalescentTimes

end ProbabilityTheory

end
