/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Data.Fintype.OrderStatistic
public import PaperLib.Statistics.Estimation.Empirical.EmpiricalMeasure
public import PaperLib.Statistics.GoodnessOfFit.RankedProbabilityScore
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import TauCeti.Probability.Quantile
import Mathlib.Probability.Moments.SubGaussian

/-!
# Finite-Sample Empirical CDF, Empirical Quantiles, and Concentration

This module develops the canonical finite-sample empirical cumulative distribution function
`PaperLib.Statistics.empiricalCDF`, its `StieltjesFunction ℝ` packaging
`PaperLib.Statistics.empiricalStieltjes`, and its generalized-inverse quantile function
`PaperLib.Statistics.empiricalQuantile` for an arbitrary finite sample `x : ι → ℝ`.

Starting from the canonical finite-sample empirical measure
`PaperLib.Statistics.sampleEmpiricalMeasure`, we define
`empiricalCDF x t := (sampleEmpiricalMeasure x).real (Set.Iic t)` and bridge directly to
the finset-indexed `Statistics.empiricalCdf`, the nonempty Stieltjes CDF
`ProbabilityTheory.empiricalCdfOfFintype`, the sequence-prefix `ProbabilityTheory.empiricalCdf`,
and `ProbabilityTheory.cdf (sampleEmpiricalMeasure x)`. For `empiricalQuantile`, we bridge to
`MeasureTheory.Measure.quantile`, prove the full Galois connection on `(0, 1]` (including `p = 1`),
and establish the exact order-statistic formula
`empiricalQuantile x p = Fintype.orderStatistic ⟨⌈p * |ι|⌉₊ - 1, _⟩ x` together with its `Fin n`
specialization to `TauCeti.orderStatistic`.

We then prove finite-sample Hoeffding concentration bounds (upper tail, lower tail, two-sided
pointwise, and finite-grid uniform union bounds via both `∃ t ∈ G` and `Finset.sup'`) using
Mathlib's sub-Gaussian MGF framework, followed by the uniform Glivenko–Cantelli almost-sure
convergence theorem and pointwise strong law for `empiricalCDF`.

## Main definitions

* `PaperLib.Statistics.empiricalCDF` — empirical CDF `(sampleEmpiricalMeasure x).real (Set.Iic t)`.
* `PaperLib.Statistics.empiricalStieltjes` — `StieltjesFunction ℝ` wrapper
  `ProbabilityTheory.cdf (sampleEmpiricalMeasure x)` (agreeing pointwise with `empiricalCDF` on
  nonempty samples).
* `PaperLib.Statistics.empiricalQuantile` — generalized inverse quantile
  `sInf {t : ℝ | p ≤ empiricalCDF x t}`.

## Main results

* `PaperLib.Statistics.empiricalCDF_eq_card_div`,
  `PaperLib.Statistics.empiricalCDF_eq_inv_mul_sum_indicator`,
  `PaperLib.Statistics.empiricalCDF_eq_empiricalCdf`,
  `PaperLib.Statistics.empiricalCDF_eq_empiricalCdfOfFintype`,
  `PaperLib.Statistics.empiricalCDF_fin_succ`,
  `PaperLib.Statistics.empiricalCDF_eq_cdf_sampleEmpiricalMeasure` — canonical bridges for
  `empiricalCDF`.
* `PaperLib.Statistics.empiricalQuantile_eq_measure_quantile`,
  `PaperLib.Statistics.empiricalQuantile_le_iff`,
  `PaperLib.Statistics.empiricalQuantile_eq_orderStatistic`,
  `PaperLib.Statistics.empiricalQuantile_fin_eq_tauCeti_orderStatistic` — quantile bridge, Galois
  connection on `(0, 1]`, and exact order-statistic identities.
* `PaperLib.Statistics.measureReal_empiricalCDF_sub_cdf_ge_le`,
  `PaperLib.Statistics.measureReal_cdf_sub_empiricalCDF_ge_le`,
  `PaperLib.Statistics.measureReal_abs_empiricalCDF_sub_cdf_ge_le`,
  `PaperLib.Statistics.measureReal_exists_abs_empiricalCDF_sub_cdf_ge_le`,
  `PaperLib.Statistics.measureReal_sup'_abs_empiricalCDF_sub_cdf_ge_le` — finite-sample pointwise
  and finite-grid Hoeffding concentration bounds.
* `PaperLib.Statistics.tendsto_sSup_abs_empiricalCDF_sub_cdf_ae`,
  `PaperLib.Statistics.tendsto_empiricalCDF_ae` — uniform Glivenko–Cantelli convergence and
  pointwise strong law.

## References

* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes: With
  Applications to Statistics*, Springer Series in Statistics, Springer-Verlag, New York, 1996.
  DOI: 10.1007/978-1-4757-2545-2.
* P. Massart, *The Tight Constant in the Dvoretzky–Kiefer–Wolfowitz Inequality*, The Annals of
  Probability 18 (1990), 1269–1283. DOI: 10.1214/aop/1176990746.
* G. R. Shorack and J. A. Wellner, *Empirical Processes with Applications to Statistics*, SIAM,
  2009. DOI: 10.1137/1.9780898719017.
* L. Wasserman, *All of Statistics: A Concise Course in Statistical Inference*, Springer Texts in
  Statistics, Springer, New York, 2004. DOI: 10.1007/978-0-387-21736-9.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace PaperLib.Statistics

variable {ι ι' Ω : Type*} [Fintype ι] [Fintype ι']

/-! ### Empirical CDF and canonical bridges -/

/-- The empirical cumulative distribution function of a finite real sample `x : ι → ℝ`, defined
at threshold `t : ℝ` as the real-valued mass `(sampleEmpiricalMeasure x).real (Set.Iic t)`.

When `[IsEmpty ι]`, `sampleEmpiricalMeasure x = 0` and hence `empiricalCDF x t = 0`. -/
def empiricalCDF (x : ι → ℝ) (t : ℝ) : ℝ :=
  (sampleEmpiricalMeasure x).real (Set.Iic t)

/-- Unfolding lemma for `empiricalCDF`. -/
lemma empiricalCDF_def (x : ι → ℝ) (t : ℝ) :
    empiricalCDF x t = (sampleEmpiricalMeasure x).real (Set.Iic t) := by
  rfl

/-- Evaluation of `empiricalCDF` as the empirical frequency count divided by the sample size. -/
theorem empiricalCDF_eq_card_div (x : ι → ℝ) (t : ℝ) :
    empiricalCDF x t =
      ((Finset.univ.filter fun i : ι ↦ x i ≤ t).card : ℝ) / (Fintype.card ι : ℝ) := by
  rw [empiricalCDF_def, sampleEmpiricalMeasure_real_apply_eq_card_div x measurableSet_Iic]
  rfl

/-- Evaluation of `empiricalCDF` as the normalized sum of half-line indicators. -/
theorem empiricalCDF_eq_inv_mul_sum_indicator (x : ι → ℝ) (t : ℝ) :
    empiricalCDF x t =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (Set.Iic t).indicator (1 : ℝ → ℝ) (x i) := by
  rw [empiricalCDF_def, sampleEmpiricalMeasure_real_apply x measurableSet_Iic]

/-- Bridge between `empiricalCDF` and the finset-indexed `Statistics.empiricalCdf` over
`Finset.univ`. -/
theorem empiricalCDF_eq_empiricalCdf (x : ι → ℝ) (t : ℝ) :
    empiricalCDF x t = _root_.Statistics.empiricalCdf Finset.univ x t := by
  rw [empiricalCDF_eq_card_div, _root_.Statistics.empiricalCdf_def, Finset.card_univ]

/-- For a nonempty sample, `empiricalCDF` agrees pointwise with
`ProbabilityTheory.empiricalCdfOfFintype`. -/
theorem empiricalCDF_eq_empiricalCdfOfFintype [Nonempty ι] (x : ι → ℝ) (t : ℝ) :
    empiricalCDF x t = ProbabilityTheory.empiricalCdfOfFintype x t := by
  rw [empiricalCDF_eq_inv_mul_sum_indicator, ProbabilityTheory.empiricalCdfOfFintype_apply]

/-- For a prefix `Fin (n + 1)` of a sequence `x : ℕ → ℝ`, `empiricalCDF` agrees with
`ProbabilityTheory.empiricalCdf`. -/
theorem empiricalCDF_fin_succ (x : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    empiricalCDF (fun i : Fin (n + 1) ↦ x i) t = ProbabilityTheory.empiricalCdf x n t := by
  rw [empiricalCDF_eq_empiricalCdfOfFintype,
    ProbabilityTheory.empiricalCdf_eq_empiricalCdfOfFintype]

/-- For a nonempty sample, `empiricalCDF` agrees pointwise with `ProbabilityTheory.cdf` of
`sampleEmpiricalMeasure`. -/
theorem empiricalCDF_eq_cdf_sampleEmpiricalMeasure [Nonempty ι] (x : ι → ℝ) (t : ℝ) :
    empiricalCDF x t = ProbabilityTheory.cdf (sampleEmpiricalMeasure x) t := by
  rw [empiricalCDF_def, ProbabilityTheory.cdf_eq_real]

/-! ### Core properties of `empiricalCDF` -/

/-- The empirical CDF of an empty sample vanishes identically. -/
@[simp, grind =]
lemma empiricalCDF_of_isEmpty [IsEmpty ι] (x : ι → ℝ) (t : ℝ) :
    empiricalCDF x t = 0 := by
  rw [empiricalCDF_def, sampleEmpiricalMeasure_of_isEmpty]
  simp

/-- Permutation (reindexing) invariance of `empiricalCDF`. -/
@[simp, grind =]
theorem empiricalCDF_comp_equiv (e : ι' ≃ ι) (x : ι → ℝ) (t : ℝ) :
    empiricalCDF (x ∘ e) t = empiricalCDF x t := by
  rw [empiricalCDF_def, empiricalCDF_def, sampleEmpiricalMeasure_comp_equiv]

/-- The empirical CDF of a constant nonempty sample is the unit step function at that value. -/
theorem empiricalCDF_const [Nonempty ι] (a t : ℝ) :
    empiricalCDF (fun _ : ι ↦ a) t = if a ≤ t then 1 else 0 := by
  rw [empiricalCDF_eq_card_div]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- The empirical CDF is everywhere nonnegative. -/
theorem empiricalCDF_nonneg (x : ι → ℝ) (t : ℝ) : 0 ≤ empiricalCDF x t := by
  rw [empiricalCDF_eq_empiricalCdf]
  exact _root_.Statistics.empiricalCdf_nonneg Finset.univ x t

/-- The empirical CDF is everywhere bounded above by `1`. -/
theorem empiricalCDF_le_one (x : ι → ℝ) (t : ℝ) : empiricalCDF x t ≤ 1 := by
  rw [empiricalCDF_eq_empiricalCdf]
  exact _root_.Statistics.empiricalCdf_le_one Finset.univ x t

/-- The empirical CDF is monotone nondecreasing in the threshold `t`. -/
theorem monotone_empiricalCDF (x : ι → ℝ) : Monotone (empiricalCDF x) := by
  intro s t hst
  rw [empiricalCDF_eq_empiricalCdf, empiricalCDF_eq_empiricalCdf]
  exact _root_.Statistics.empiricalCdf_mono Finset.univ x hst

/-- The empirical CDF is right-continuous at every point `t : ℝ`, for every finite index type `ι`
(including empty index types). -/
theorem continuousWithinAt_empiricalCDF_Ici (x : ι → ℝ) (t : ℝ) :
    ContinuousWithinAt (empiricalCDF x) (Set.Ici t) t := by
  by_cases h : Nonempty ι
  · have hfun : empiricalCDF x = ProbabilityTheory.empiricalCdfOfFintype x := by
      ext s
      exact empiricalCDF_eq_empiricalCdfOfFintype x s
    rw [hfun]
    exact ProbabilityTheory.continuousWithinAt_empiricalCdfOfFintype_Ici x t
  · have : IsEmpty ι := not_nonempty_iff.mp h
    have hfun : empiricalCDF x = fun _ ↦ (0 : ℝ) := by
      ext s
      exact empiricalCDF_of_isEmpty x s
    rw [hfun]
    exact continuousWithinAt_const

/-- The empirical CDF vanishes strictly below all sample values. -/
theorem empiricalCDF_eq_zero_of_lt {x : ι → ℝ} {t : ℝ} (h : ∀ i : ι, t < x i) :
    empiricalCDF x t = 0 := by
  rw [empiricalCDF_eq_empiricalCdf]
  exact _root_.Statistics.empiricalCdf_eq_zero_of_lt fun i _ ↦ h i

/-- For a nonempty sample, the empirical CDF equals `1` at or above all sample values. -/
theorem empiricalCDF_eq_one_of_le [Nonempty ι] {x : ι → ℝ} {t : ℝ} (h : ∀ i : ι, x i ≤ t) :
    empiricalCDF x t = 1 := by
  rw [empiricalCDF_eq_empiricalCdf]
  exact _root_.Statistics.empiricalCdf_eq_one_of_le Finset.univ_nonempty fun i _ ↦ h i

/-- As `t → -∞`, `empiricalCDF x t` converges to `0`. -/
theorem tendsto_empiricalCDF_atBot (x : ι → ℝ) :
    Tendsto (empiricalCDF x) atBot (𝓝 0) := by
  by_cases h : Nonempty ι
  · have hfun : empiricalCDF x = ProbabilityTheory.empiricalCdfOfFintype x := by
      ext s
      exact empiricalCDF_eq_empiricalCdfOfFintype x s
    rw [hfun]
    exact ProbabilityTheory.tendsto_empiricalCdfOfFintype_atBot x
  · have : IsEmpty ι := not_nonempty_iff.mp h
    have hfun : empiricalCDF x = fun _ ↦ (0 : ℝ) := by
      ext s
      exact empiricalCDF_of_isEmpty x s
    rw [hfun]
    exact tendsto_const_nhds

/-- For a nonempty sample, `empiricalCDF x t` converges to `1` as `t → +∞`. -/
theorem tendsto_empiricalCDF_atTop [Nonempty ι] (x : ι → ℝ) :
    Tendsto (empiricalCDF x) atTop (𝓝 1) := by
  have hfun : empiricalCDF x = ProbabilityTheory.empiricalCdfOfFintype x := by
    ext s
    exact empiricalCDF_eq_empiricalCdfOfFintype x s
  rw [hfun]
  exact ProbabilityTheory.tendsto_empiricalCdfOfFintype_atTop x

/-- For a fixed sample `x : ι → ℝ`, the threshold map `t ↦ empiricalCDF x t` is Borel
measurable. -/
theorem measurable_empiricalCDF (x : ι → ℝ) : Measurable (empiricalCDF x) :=
  (monotone_empiricalCDF x).measurable

/-- For a fixed threshold `t : ℝ`, the sample map `x ↦ empiricalCDF x t` is Borel measurable on
`ι → ℝ`. -/
theorem measurable_empiricalCDF_apply (t : ℝ) :
    Measurable (fun x : ι → ℝ ↦ empiricalCDF x t) := by
  simpa only [empiricalCDF_def] using
    measurable_sampleEmpiricalMeasure_real_apply (ι := ι) measurableSet_Iic

/-! ### Stieltjes function wrapper -/

/-- The empirical CDF of a finite sample `x : ι → ℝ`, packaged as a `StieltjesFunction ℝ`
via `ProbabilityTheory.cdf (sampleEmpiricalMeasure x)`. For nonempty `ι`, pointwise evaluation
recovers `empiricalCDF x`. -/
def empiricalStieltjes (x : ι → ℝ) : StieltjesFunction ℝ :=
  ProbabilityTheory.cdf (sampleEmpiricalMeasure x)

/-- Unfolding lemma for `empiricalStieltjes`. -/
lemma empiricalStieltjes_def (x : ι → ℝ) :
    empiricalStieltjes x = ProbabilityTheory.cdf (sampleEmpiricalMeasure x) := by
  rfl

/-- Pointwise evaluation of `empiricalStieltjes` recovers `empiricalCDF` on nonempty samples. -/
@[simp, grind =]
lemma empiricalStieltjes_apply [Nonempty ι] (x : ι → ℝ) (t : ℝ) :
    empiricalStieltjes x t = empiricalCDF x t := by
  rw [empiricalStieltjes_def, ← empiricalCDF_eq_cdf_sampleEmpiricalMeasure]

/-- `empiricalStieltjes` agrees with `ProbabilityTheory.empiricalCdfOfFintype`. -/
theorem empiricalStieltjes_eq_empiricalCdfOfFintype [Nonempty ι] (x : ι → ℝ) :
    empiricalStieltjes x = ProbabilityTheory.empiricalCdfOfFintype x := by
  rw [empiricalStieltjes_def, ProbabilityTheory.empiricalCdfOfFintype_def,
    sampleEmpiricalMeasure_eq_tauCeti_empiricalMeasureOfFintype]

/-- Permutation (reindexing) invariance of `empiricalStieltjes`. -/
@[simp]
theorem empiricalStieltjes_comp_equiv (e : ι' ≃ ι) (x : ι → ℝ) :
    empiricalStieltjes (x ∘ e) = empiricalStieltjes x := by
  rw [empiricalStieltjes_def, empiricalStieltjes_def, sampleEmpiricalMeasure_comp_equiv]

/-! ### Empirical generalized inverse quantile and order-statistic bridge -/

/-- The generalized inverse (left-continuous) empirical quantile function of a finite sample
`x : ι → ℝ` at probability level `p : ℝ`, defined as `sInf {t : ℝ | p ≤ empiricalCDF x t}`. -/
def empiricalQuantile (x : ι → ℝ) (p : ℝ) : ℝ :=
  sInf {t : ℝ | p ≤ empiricalCDF x t}

/-- Unfolding lemma for `empiricalQuantile`. -/
lemma empiricalQuantile_def (x : ι → ℝ) (p : ℝ) :
    empiricalQuantile x p = sInf {t : ℝ | p ≤ empiricalCDF x t} := by
  rfl

/-- For a nonempty sample, `empiricalQuantile` coincides with `MeasureTheory.Measure.quantile` of
`sampleEmpiricalMeasure`. -/
theorem empiricalQuantile_eq_measure_quantile [Nonempty ι] (x : ι → ℝ) (p : ℝ) :
    empiricalQuantile x p = (sampleEmpiricalMeasure x).quantile p := by
  rw [empiricalQuantile_def, Measure.quantile_def]
  simp_rw [empiricalCDF_eq_cdf_sampleEmpiricalMeasure]

private lemma orderStatistic_ceil_le_iff [Nonempty ι] (x : ι → ℝ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (t : ℝ) :
    Fintype.orderStatistic
      ⟨⌈p * (Fintype.card ι : ℝ)⌉₊ - 1,
        (Nat.sub_lt
          (Nat.ceil_pos.mpr (mul_pos hp0 (Nat.cast_pos.mpr Fintype.card_pos)))
          Nat.one_pos).trans_le
          (Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _) hp1))⟩
      x ≤ t ↔ p ≤ empiricalCDF x t := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hceil_pos : 0 < ⌈p * (Fintype.card ι : ℝ)⌉₊ :=
    Nat.ceil_pos.mpr (mul_pos hp0 hcard_pos)
  rw [Fintype.orderStatistic_le_iff, empiricalCDF_eq_card_div, le_div_iff₀ hcard_pos]
  dsimp only
  rw [← Nat.ceil_le]
  omega

/-- Exact order-statistic representation of the empirical quantile for every probability level
`p ∈ (0, 1]` (including `p = 1`): `empiricalQuantile x p` is the `(⌈p * |ι|⌉₊ - 1)`-th order
statistic of `x` (0-indexed). -/
theorem empiricalQuantile_eq_orderStatistic [Nonempty ι] (x : ι → ℝ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    empiricalQuantile x p =
      Fintype.orderStatistic
        ⟨⌈p * (Fintype.card ι : ℝ)⌉₊ - 1,
          (Nat.sub_lt
            (Nat.ceil_pos.mpr (mul_pos hp0 (Nat.cast_pos.mpr Fintype.card_pos)))
            Nat.one_pos).trans_le
            (Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _) hp1))⟩
        x := by
  rw [empiricalQuantile_def]
  have hset :
      {t : ℝ | p ≤ empiricalCDF x t} =
        Set.Ici (Fintype.orderStatistic
          ⟨⌈p * (Fintype.card ι : ℝ)⌉₊ - 1,
            (Nat.sub_lt
              (Nat.ceil_pos.mpr (mul_pos hp0 (Nat.cast_pos.mpr Fintype.card_pos)))
              Nat.one_pos).trans_le
              (Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _) hp1))⟩
          x) := by
    ext t
    exact (orderStatistic_ceil_le_iff x hp0 hp1 t).symm
  rw [hset, csInf_Ici]

/-- Galois connection between `empiricalQuantile` and `empiricalCDF` for all `p ∈ (0, 1]`
(including `p = 1`). -/
theorem empiricalQuantile_le_iff [Nonempty ι] (x : ι → ℝ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (t : ℝ) :
    empiricalQuantile x p ≤ t ↔ p ≤ empiricalCDF x t := by
  rw [empiricalQuantile_eq_orderStatistic x hp0 hp1]
  exact orderStatistic_ceil_le_iff x hp0 hp1 t

/-- On `Fin n` with `n ≠ 0`, `empiricalQuantile` coincides with `TauCeti.orderStatistic` at index
`⌈p * n⌉₊ - 1` for every `p ∈ (0, 1]`. -/
theorem empiricalQuantile_fin_eq_tauCeti_orderStatistic {n : ℕ} [NeZero n] (x : Fin n → ℝ)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    empiricalQuantile x p =
      TauCeti.orderStatistic
        ⟨⌈p * (n : ℝ)⌉₊ - 1,
          (Nat.sub_lt
            (Nat.ceil_pos.mpr (mul_pos hp0 (Nat.cast_pos.mpr (NeZero.pos n))))
            Nat.one_pos).trans_le
            (Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg n) hp1))⟩
        x := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  rw [empiricalQuantile_eq_orderStatistic x hp0 hp1, ← Fintype.orderStatistic_fin]
  congr 1
  ext
  simp

/-- Monotonicity of `empiricalQuantile` in the probability level `p ∈ (0, 1]`. -/
theorem empiricalQuantile_mono [Nonempty ι] (x : ι → ℝ) {p q : ℝ}
    (hp0 : 0 < p) (hpq : p ≤ q) (hq1 : q ≤ 1) :
    empiricalQuantile x p ≤ empiricalQuantile x q := by
  have hq0 : 0 < q := lt_of_lt_of_le hp0 hpq
  have hp1 : p ≤ 1 := le_trans hpq hq1
  rw [empiricalQuantile_le_iff x hp0 hp1]
  exact le_trans hpq ((empiricalQuantile_le_iff x hq0 hq1 _).mp le_rfl)

/-- `empiricalQuantile x` is monotone on `Set.Ioc (0 : ℝ) 1`. -/
theorem monotoneOn_empiricalQuantile [Nonempty ι] (x : ι → ℝ) :
    MonotoneOn (empiricalQuantile x) (Set.Ioc (0 : ℝ) 1) := by
  intro p hp q hq hpq
  exact empiricalQuantile_mono x hp.1 hpq hq.2

/-- Permutation (reindexing) invariance of `empiricalQuantile`. -/
@[simp, grind =]
theorem empiricalQuantile_comp_equiv (e : ι' ≃ ι) (x : ι → ℝ) (p : ℝ) :
    empiricalQuantile (x ∘ e) p = empiricalQuantile x p := by
  rw [empiricalQuantile_def, empiricalQuantile_def]
  simp_rw [empiricalCDF_comp_equiv]

/-- Every empirical quantile for `p ∈ (0, 1]` is bounded below by the sample minimum. -/
theorem inf'_le_empiricalQuantile [Nonempty ι] (x : ι → ℝ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Finset.univ.inf' Finset.univ_nonempty x ≤ empiricalQuantile x p := by
  rw [empiricalQuantile_eq_orderStatistic x hp0 hp1, ← Fintype.orderStatistic_zero]
  exact Fintype.orderStatistic_mono x (Fin.zero_le _)

/-- Every empirical quantile for `p ∈ (0, 1]` is bounded above by the sample maximum. -/
theorem empiricalQuantile_le_sup' [Nonempty ι] (x : ι → ℝ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    empiricalQuantile x p ≤ Finset.univ.sup' Finset.univ_nonempty x := by
  rw [empiricalQuantile_eq_orderStatistic x hp0 hp1, ← Fintype.orderStatistic_last]
  refine Fintype.orderStatistic_mono x ?_
  change ⌈p * (Fintype.card ι : ℝ)⌉₊ - 1 ≤ Fintype.card ι - 1
  exact Nat.sub_le_sub_right
    (Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _) hp1)) 1

/-- At probability level `p = 1`, the empirical quantile equals the sample maximum. -/
theorem empiricalQuantile_one [Nonempty ι] (x : ι → ℝ) :
    empiricalQuantile x 1 = Finset.univ.sup' Finset.univ_nonempty x := by
  rw [empiricalQuantile_eq_orderStatistic x zero_lt_one le_rfl, ← Fintype.orderStatistic_last]
  congr 1
  ext
  simp

/-- Translation equivariance of `empiricalQuantile` on `(0, 1]`. -/
theorem empiricalQuantile_add_const [Nonempty ι] (x : ι → ℝ) (c : ℝ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    empiricalQuantile (fun i ↦ x i + c) p = empiricalQuantile x p + c := by
  rw [empiricalQuantile_eq_orderStatistic _ hp0 hp1,
    empiricalQuantile_eq_orderStatistic _ hp0 hp1, Fintype.orderStatistic_add_const]

/-- Nonnegative (in particular positive) scale equivariance of `empiricalQuantile` on `(0, 1]`. -/
theorem empiricalQuantile_const_mul [Nonempty ι] (x : ι → ℝ) {a : ℝ} (ha : 0 ≤ a) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    empiricalQuantile (fun i ↦ a * x i) p = a * empiricalQuantile x p := by
  rw [empiricalQuantile_eq_orderStatistic _ hp0 hp1,
    empiricalQuantile_eq_orderStatistic _ hp0 hp1]
  exact Fintype.orderStatistic_comp_of_monotone (monotone_mul_left_of_nonneg ha) _ x

/-! ### Finite-sample Hoeffding concentration bounds -/

section Hoeffding

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [Fintype ι] in
private lemma isProbabilityMeasure_of_map_eq [Nonempty ι] {Q : Measure ℝ}
    {X : ι → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q) :
    IsProbabilityMeasure Q := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rw [← hmap i₀]
  exact (Measure.isProbabilityMeasure_map_iff (hX i₀).aemeasurable).mpr inferInstance

omit [IsProbabilityMeasure μ] in
private lemma integral_indicator_Iic_comp {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {X : Ω → ℝ} (hX : Measurable X) (hmap : μ.map X = Q) (t : ℝ) :
    ∫ ω, (Set.Iic t).indicator (1 : ℝ → ℝ) (X ω) ∂μ = cdf Q t := by
  have hcomp :
      (fun ω ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) (X ω)) =
        (X ⁻¹' Set.Iic t).indicator (1 : Ω → ℝ) := by
    ext ω
    by_cases h : X ω ≤ t <;> simp [h]
  rw [hcomp, integral_indicator_one (hX measurableSet_Iic), cdf_eq_real, Measure.real_def,
    Measure.real_def, ← Measure.map_apply hX measurableSet_Iic, hmap]

private lemma hasSubgaussianMGF_indicator_Iic_sub_cdf {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {X : Ω → ℝ} (hX : Measurable X) (hmap : μ.map X = Q) (t : ℝ) :
    HasSubgaussianMGF (fun ω ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) (X ω) - cdf Q t)
      ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μ := by
  have hmeas : Measurable (fun ω ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) (X ω)) :=
    (measurable_const.indicator measurableSet_Iic).comp hX
  have hmem : ∀ᵐ ω ∂μ, (Set.Iic t).indicator (1 : ℝ → ℝ) (X ω) ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards with ω
    by_cases h : X ω ≤ t <;> simp [h]
  have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hmeas.aemeasurable hmem
  rwa [integral_indicator_Iic_comp hX hmap t] at hsg

private lemma hasSubgaussianMGF_cdf_sub_indicator_Iic {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {X : Ω → ℝ} (hX : Measurable X) (hmap : μ.map X = Q) (t : ℝ) :
    HasSubgaussianMGF (fun ω ↦ cdf Q t - (Set.Iic t).indicator (1 : ℝ → ℝ) (X ω))
      ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μ := by
  have hmeas : Measurable (fun ω ↦ 1 - (Set.Iic t).indicator (1 : ℝ → ℝ) (X ω)) :=
    measurable_const.sub ((measurable_const.indicator measurableSet_Iic).comp hX)
  have hmem : ∀ᵐ ω ∂μ, 1 - (Set.Iic t).indicator (1 : ℝ → ℝ) (X ω) ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards with ω
    by_cases h : X ω ≤ t <;> simp [h]
  have hint_ind : Integrable (fun ω ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) (X ω)) μ :=
    Integrable.of_mem_Icc 0 1 ((measurable_const.indicator measurableSet_Iic).comp hX).aemeasurable
      (Filter.Eventually.of_forall fun ω ↦ by by_cases h : X ω ≤ t <;> simp [h])
  have hint :
      ∫ ω, (1 - (Set.Iic t).indicator (1 : ℝ → ℝ) (X ω)) ∂μ = 1 - cdf Q t := by
    rw [integral_sub (integrable_const (1 : ℝ)) hint_ind, integral_const,
      integral_indicator_Iic_comp hX hmap t]
    simp
  have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hmeas.aemeasurable hmem
  rw [hint] at hsg
  have heq :
      (fun ω ↦ 1 - (Set.Iic t).indicator (1 : ℝ → ℝ) (X ω) - (1 - cdf Q t)) =
        (fun ω ↦ cdf Q t - (Set.Iic t).indicator (1 : ℝ → ℝ) (X ω)) := by
    ext ω
    ring
  rwa [heq] at hsg

private lemma hoeffding_exponent_eq [Nonempty ι] (ε : ℝ) :
    -((Fintype.card ι : ℝ) * ε) ^ 2 /
        (2 * ((∑ _i : ι, ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ≥0) : ℝ)) =
      -2 * (Fintype.card ι : ℝ) * ε ^ 2 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [sub_zero, nnNorm_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat]
  field_simp [hcard]

/-- Upper-tail finite-sample Hoeffding bound for `empiricalCDF`: for i.i.d. real random variables
`X : ι → Ω → ℝ` with common marginal law `Q`,
`μ.real {ω | ε ≤ empiricalCDF (fun i ↦ X i ω) t - cdf Q t} ≤ exp (-2 * |ι| * ε ^ 2)`. -/
theorem measureReal_empiricalCDF_sub_cdf_ge_le [Nonempty ι] {Q : Measure ℝ}
    {X : ι → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q)
    (hindep : iIndepFun X μ) (t : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ empiricalCDF (fun i ↦ X i ω) t - cdf Q t} ≤
      Real.exp (-2 * (Fintype.card ι : ℝ) * ε ^ 2) := by
  have : IsProbabilityMeasure Q := isProbabilityMeasure_of_map_eq hX hmap
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hindep' :
      iIndepFun (fun i ω ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) (X i ω) - cdf Q t) μ :=
    hindep.comp (fun _ y ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) y - cdf Q t)
      (fun _ ↦ (measurable_const.indicator measurableSet_Iic).sub_const _)
  have hset :
      {ω | ε ≤ empiricalCDF (fun i ↦ X i ω) t - cdf Q t} =
        {ω | (Fintype.card ι : ℝ) * ε ≤
          ∑ i : ι, ((Set.Iic t).indicator (1 : ℝ → ℝ) (X i ω) - cdf Q t)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, empiricalCDF_eq_inv_mul_sum_indicator, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    constructor <;> intro h
    · have hmul := mul_le_mul_of_nonneg_left h hcard_pos.le
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hcard_ne, one_mul] at hmul
      exact hmul
    · have hmul := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hcard_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul, mul_sub,
        ← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul] at hmul
      exact hmul
  rw [hset]
  have hbound :=
    ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      (s := Finset.univ) hindep'
      (fun i _ ↦ hasSubgaussianMGF_indicator_Iic_sub_cdf (hX i) (hmap i) t)
      (mul_nonneg hcard_pos.le hε)
  rw [hoeffding_exponent_eq (ι := ι) ε] at hbound
  exact hbound

/-- Lower-tail finite-sample Hoeffding bound for `empiricalCDF`: for i.i.d. real random variables
`X : ι → Ω → ℝ` with common marginal law `Q`,
`μ.real {ω | ε ≤ cdf Q t - empiricalCDF (fun i ↦ X i ω) t} ≤ exp (-2 * |ι| * ε ^ 2)`. -/
theorem measureReal_cdf_sub_empiricalCDF_ge_le [Nonempty ι] {Q : Measure ℝ}
    {X : ι → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q)
    (hindep : iIndepFun X μ) (t : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ cdf Q t - empiricalCDF (fun i ↦ X i ω) t} ≤
      Real.exp (-2 * (Fintype.card ι : ℝ) * ε ^ 2) := by
  have : IsProbabilityMeasure Q := isProbabilityMeasure_of_map_eq hX hmap
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hindep' :
      iIndepFun (fun i ω ↦ cdf Q t - (Set.Iic t).indicator (1 : ℝ → ℝ) (X i ω)) μ :=
    hindep.comp (fun _ y ↦ cdf Q t - (Set.Iic t).indicator (1 : ℝ → ℝ) y)
      (fun _ ↦ measurable_const.sub (measurable_const.indicator measurableSet_Iic))
  have hset :
      {ω | ε ≤ cdf Q t - empiricalCDF (fun i ↦ X i ω) t} =
        {ω | (Fintype.card ι : ℝ) * ε ≤
          ∑ i : ι, (cdf Q t - (Set.Iic t).indicator (1 : ℝ → ℝ) (X i ω))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, empiricalCDF_eq_inv_mul_sum_indicator, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    constructor <;> intro h
    · have hmul := mul_le_mul_of_nonneg_left h hcard_pos.le
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hcard_ne, one_mul] at hmul
      exact hmul
    · have hmul := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hcard_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul, mul_sub,
        ← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul] at hmul
      exact hmul
  rw [hset]
  have hbound :=
    ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      (s := Finset.univ) hindep'
      (fun i _ ↦ hasSubgaussianMGF_cdf_sub_indicator_Iic (hX i) (hmap i) t)
      (mul_nonneg hcard_pos.le hε)
  rw [hoeffding_exponent_eq (ι := ι) ε] at hbound
  exact hbound

/-- Two-sided pointwise finite-sample Hoeffding bound for `empiricalCDF`:
`μ.real {ω | ε ≤ |empiricalCDF (fun i ↦ X i ω) t - cdf Q t|} ≤ 2 * exp (-2 * |ι| * ε ^ 2)`. -/
theorem measureReal_abs_empiricalCDF_sub_cdf_ge_le [Nonempty ι] {Q : Measure ℝ}
    {X : ι → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q)
    (hindep : iIndepFun X μ) (t : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |empiricalCDF (fun i ↦ X i ω) t - cdf Q t|} ≤
      2 * Real.exp (-2 * (Fintype.card ι : ℝ) * ε ^ 2) := by
  have hsub :
      {ω | ε ≤ |empiricalCDF (fun i ↦ X i ω) t - cdf Q t|} ⊆
        {ω | ε ≤ empiricalCDF (fun i ↦ X i ω) t - cdf Q t} ∪
          {ω | ε ≤ cdf Q t - empiricalCDF (fun i ↦ X i ω) t} := by
    intro ω hω
    change ε ≤ |empiricalCDF (fun i ↦ X i ω) t - cdf Q t| at hω
    rcases le_abs.mp hω with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (show ε ≤ cdf Q t - empiricalCDF (fun i ↦ X i ω) t by linarith)
  calc
    μ.real {ω | ε ≤ |empiricalCDF (fun i ↦ X i ω) t - cdf Q t|}
      ≤ μ.real ({ω | ε ≤ empiricalCDF (fun i ↦ X i ω) t - cdf Q t} ∪
          {ω | ε ≤ cdf Q t - empiricalCDF (fun i ↦ X i ω) t}) :=
        measureReal_mono hsub
    _ ≤ μ.real {ω | ε ≤ empiricalCDF (fun i ↦ X i ω) t - cdf Q t} +
          μ.real {ω | ε ≤ cdf Q t - empiricalCDF (fun i ↦ X i ω) t} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-2 * (Fintype.card ι : ℝ) * ε ^ 2) +
          Real.exp (-2 * (Fintype.card ι : ℝ) * ε ^ 2) :=
        add_le_add (measureReal_empiricalCDF_sub_cdf_ge_le hX hmap hindep t hε)
          (measureReal_cdf_sub_empiricalCDF_ge_le hX hmap hindep t hε)
    _ = 2 * Real.exp (-2 * (Fintype.card ι : ℝ) * ε ^ 2) := by ring

omit [IsProbabilityMeasure μ] in
private lemma measureReal_biUnion_finset_le {α : Type*} (s : Finset α) (f : α → Set Ω) :
    μ.real (⋃ a ∈ s, f a) ≤ ∑ a ∈ s, μ.real (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)

/-- Finite-grid uniform Hoeffding union bound for `empiricalCDF`: over any finite grid
`G : Finset ℝ`, the probability that the empirical CDF deviates from `cdf Q` by at least `ε` at
some grid point is at most `2 * G.card * exp (-2 * |ι| * ε ^ 2)`. -/
theorem measureReal_exists_abs_empiricalCDF_sub_cdf_ge_le [Nonempty ι] {Q : Measure ℝ}
    {X : ι → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q)
    (hindep : iIndepFun X μ) (G : Finset ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ∃ t ∈ G, ε ≤ |empiricalCDF (fun i ↦ X i ω) t - cdf Q t|} ≤
      2 * (G.card : ℝ) * Real.exp (-2 * (Fintype.card ι : ℝ) * ε ^ 2) := by
  have hset :
      {ω | ∃ t ∈ G, ε ≤ |empiricalCDF (fun i ↦ X i ω) t - cdf Q t|} =
        ⋃ t ∈ G, {ω | ε ≤ |empiricalCDF (fun i ↦ X i ω) t - cdf Q t|} := by
    ext ω
    simp
  rw [hset]
  calc
    μ.real (⋃ t ∈ G, {ω | ε ≤ |empiricalCDF (fun i ↦ X i ω) t - cdf Q t|})
      ≤ ∑ t ∈ G, μ.real {ω | ε ≤ |empiricalCDF (fun i ↦ X i ω) t - cdf Q t|} :=
        measureReal_biUnion_finset_le G _
    _ ≤ ∑ _t ∈ G, (2 * Real.exp (-2 * (Fintype.card ι : ℝ) * ε ^ 2)) :=
        Finset.sum_le_sum fun t _ ↦
          measureReal_abs_empiricalCDF_sub_cdf_ge_le hX hmap hindep t hε
    _ = 2 * (G.card : ℝ) * Real.exp (-2 * (Fintype.card ι : ℝ) * ε ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- Finite-grid uniform Hoeffding bound phrased via `Finset.sup'` over a nonempty grid
`G : Finset ℝ`. -/
theorem measureReal_sup'_abs_empiricalCDF_sub_cdf_ge_le [Nonempty ι] {Q : Measure ℝ}
    {X : ι → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q)
    (hindep : iIndepFun X μ) {G : Finset ℝ} (hG : G.Nonempty) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ G.sup' hG fun t ↦ |empiricalCDF (fun i ↦ X i ω) t - cdf Q t|} ≤
      2 * (G.card : ℝ) * Real.exp (-2 * (Fintype.card ι : ℝ) * ε ^ 2) := by
  have hset :
      {ω | ε ≤ G.sup' hG fun t ↦ |empiricalCDF (fun i ↦ X i ω) t - cdf Q t|} =
        {ω | ∃ t ∈ G, ε ≤ |empiricalCDF (fun i ↦ X i ω) t - cdf Q t|} := by
    ext ω
    simp [Finset.le_sup'_iff]
  rw [hset]
  exact measureReal_exists_abs_empiricalCDF_sub_cdf_ge_le hX hmap hindep G hε

end Hoeffding

/-! ### Glivenko–Cantelli convergence and pointwise strong law -/

section Asymptotics

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Uniform almost-sure Glivenko–Cantelli convergence for `empiricalCDF`: for pairwise independent
measurable real random variables `(X i)_{i : ℕ}` with common marginal law `Q`,
`⨆ t : ℝ, |empiricalCDF (fun i : Fin (n + 1) ↦ X i ω) t - cdf Q t| → 0` almost surely as
`n → ∞`. -/
theorem tendsto_sSup_abs_empiricalCDF_sub_cdf_ae {Q : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ ⨆ t : ℝ, |empiricalCDF (fun i : Fin (n + 1) ↦ X i ω) t - cdf Q t|)
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure Q := by
    rw [← hmap 0]
    exact (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).mpr inferInstance
  have hgc := ProbabilityTheory.tendsto_sSup_abs_empiricalCdf_sub_cdf_ae hX hmap hindep
  filter_upwards [hgc] with ω hω
  convert hω using 1
  ext n
  simp only [iSup]
  congr 1
  ext y
  constructor <;> rintro ⟨t, rfl⟩ <;>
    exact ⟨t, by dsimp only; rw [empiricalCDF_fin_succ (fun i ↦ X i ω) n t]⟩

/-- Pointwise strong law of large numbers for `empiricalCDF`: for every fixed threshold `t : ℝ`,
`empiricalCDF (fun i : Fin (n + 1) ↦ X i ω) t → cdf Q t` almost surely as `n → ∞`. -/
theorem tendsto_empiricalCDF_ae {Q : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ) (t : ℝ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ empiricalCDF (fun i : Fin (n + 1) ↦ X i ω) t)
      atTop (𝓝 (cdf Q t)) := by
  filter_upwards [tendsto_sSup_abs_empiricalCDF_sub_cdf_ae hX hmap hindep] with ω hω
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) hω
  rw [Real.norm_eq_abs]
  refine le_ciSup
    (f := fun s : ℝ ↦ |empiricalCDF (fun i : Fin (n + 1) ↦ X i ω) s - cdf Q s|) ?_ t
  refine ⟨2, ?_⟩
  rintro _ ⟨s, rfl⟩
  have h1 : 0 ≤ empiricalCDF (fun i : Fin (n + 1) ↦ X i ω) s := empiricalCDF_nonneg _ s
  have h2 : empiricalCDF (fun i : Fin (n + 1) ↦ X i ω) s ≤ 1 := empiricalCDF_le_one _ s
  have h3 : 0 ≤ cdf Q s := cdf_nonneg Q s
  have h4 : cdf Q s ≤ 1 := cdf_le_one Q s
  rw [abs_le]
  constructor <;> linarith

end Asymptotics

/-! ### Non-degenerate three-point witness -/

-- Non-degenerate three-point sample witness `x = ![1, 4, 2] : Fin 3 → ℝ` verifying non-constant
-- `empiricalCDF` values, exact `empiricalQuantile` values at `p = 1 / 3`, `1 / 2`, `1`, and
-- agreement with the corresponding `Fintype.orderStatistic` values.
example :
    ∃ x : Fin 3 → ℝ,
      empiricalCDF x 0 = 0 ∧
      empiricalCDF x 1 = 1 / 3 ∧
      empiricalCDF x 2 = 2 / 3 ∧
      empiricalCDF x 4 = 1 ∧
      empiricalQuantile x (1 / 3) = 1 ∧
      empiricalQuantile x (1 / 2) = 2 ∧
      empiricalQuantile x 1 = 4 ∧
      empiricalQuantile x (1 / 3) = Fintype.orderStatistic ⟨0, by decide⟩ x ∧
      empiricalQuantile x (1 / 2) = Fintype.orderStatistic ⟨1, by decide⟩ x ∧
      empiricalQuantile x 1 = Fintype.orderStatistic ⟨2, by decide⟩ x := by
  refine ⟨![(1 : ℝ), 4, 2], ?_⟩
  have h0 : empiricalCDF ![(1 : ℝ), 4, 2] 0 = 0 := by
    rw [empiricalCDF_eq_inv_mul_sum_indicator, Fintype.card_fin, Fin.sum_univ_three]
    norm_num [Set.indicator_apply]
  have h1 : empiricalCDF ![(1 : ℝ), 4, 2] 1 = 1 / 3 := by
    rw [empiricalCDF_eq_inv_mul_sum_indicator, Fintype.card_fin, Fin.sum_univ_three]
    norm_num [Set.indicator_apply]
  have h2 : empiricalCDF ![(1 : ℝ), 4, 2] 2 = 2 / 3 := by
    rw [empiricalCDF_eq_inv_mul_sum_indicator, Fintype.card_fin, Fin.sum_univ_three]
    norm_num [Set.indicator_apply]
  have h4 : empiricalCDF ![(1 : ℝ), 4, 2] 4 = 1 := by
    rw [empiricalCDF_eq_inv_mul_sum_indicator, Fintype.card_fin, Fin.sum_univ_three]
    norm_num [Set.indicator_apply]
  have hos0 : Fintype.orderStatistic ⟨0, by decide⟩ ![(1 : ℝ), 4, 2] = 1 := by
    rw [Fintype.orderStatistic_eq_iff]
    constructor <;>
    · rw [Finset.card_filter, Fin.sum_univ_three]
      norm_num
  have hos1 : Fintype.orderStatistic ⟨1, by decide⟩ ![(1 : ℝ), 4, 2] = 2 := by
    rw [Fintype.orderStatistic_eq_iff]
    constructor <;>
    · rw [Finset.card_filter, Fin.sum_univ_three]
      norm_num
  have hos2 : Fintype.orderStatistic ⟨2, by decide⟩ ![(1 : ℝ), 4, 2] = 4 := by
    rw [Fintype.orderStatistic_eq_iff]
    constructor <;>
    · rw [Finset.card_filter, Fin.sum_univ_three]
      norm_num
  have hq0 :
      empiricalQuantile ![(1 : ℝ), 4, 2] (1 / 3) =
        Fintype.orderStatistic ⟨0, by decide⟩ ![(1 : ℝ), 4, 2] := by
    rw [empiricalQuantile_eq_orderStatistic _ (by norm_num) (by norm_num)]
    congr 1
    ext
    simp only [Fintype.card_fin]
    norm_num
  have hq1 :
      empiricalQuantile ![(1 : ℝ), 4, 2] (1 / 2) =
        Fintype.orderStatistic ⟨1, by decide⟩ ![(1 : ℝ), 4, 2] := by
    rw [empiricalQuantile_eq_orderStatistic _ (by norm_num) (by norm_num)]
    congr 1
    ext
    have hceil : ⌈(1 / 2 : ℝ) * (Fintype.card (Fin 3) : ℝ)⌉₊ = 2 := by
      rw [Fintype.card_fin, Nat.ceil_eq_iff (by norm_num)]
      norm_num
    change ⌈(1 / 2 : ℝ) * (Fintype.card (Fin 3) : ℝ)⌉₊ - 1 = 1
    rw [hceil]
  have hq2 :
      empiricalQuantile ![(1 : ℝ), 4, 2] 1 =
        Fintype.orderStatistic ⟨2, by decide⟩ ![(1 : ℝ), 4, 2] := by
    rw [empiricalQuantile_eq_orderStatistic _ zero_lt_one le_rfl]
    congr 1
    ext
    simp
  exact ⟨h0, h1, h2, h4, hq0.trans hos0, hq1.trans hos1, hq2.trans hos2, hq0, hq1, hq2⟩

end PaperLib.Statistics

end
