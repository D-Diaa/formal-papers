/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Logic.ManyValued.ParametricFuzzyNumber
public import PaperLib.Probability.FunctionalLimit.Modulus

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fuzzy Riemann and Henstock Integration and Bede–Gal Quadrature Error Bounds

This module develops the Goetschel–Voxman fuzzy Riemann integral and the Wu–Gong fuzzy Henstock
integral for functions taking values in `FuzzySet.ParametricFuzzyNumber`, together with level-wise
interval integral formulas, Riemann-sum convergence, interval additivity, distance comparison
estimates, endpoint variation bounds, and Bede–Gal quadrature error bounds (midpoint, trapezoidal,
and Simpson rules). All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `FuzzySet.fuzzyRiemannIntegralAux`, `FuzzySet.fuzzyRiemannIntegral`: the fuzzy Riemann integral
  constructed level-wise from real interval integrals of the lower and upper endpoint curves.
- `FuzzySet.HasFuzzyHenstockIntegral`: gauge-based Henstock integrability for functions
  `ℝ → FuzzySet.ParametricFuzzyNumber`.

## Main results

- `FuzzySet.continuousOn_lower_apply`, `FuzzySet.continuousOn_upper_apply`,
  `FuzzySet.continuousOn_dist_apply`: continuity of endpoint curves and pointwise distances.
- `FuzzySet.fuzzyRiemannIntegral_lower`, `FuzzySet.fuzzyRiemannIntegral_upper`,
  `FuzzySet.fuzzyRiemannIntegral_refl`, `FuzzySet.fuzzyRiemannIntegral_const`,
  `FuzzySet.sum_fuzzyRiemannIntegral_partition`, `FuzzySet.tendsto_fuzzyRiemannSum`: level-wise
  integral formulas, constant/degenerate values, partition additivity, and uniform Riemann-sum
  convergence.
- `FuzzySet.fuzzyRiemannIntegral_add_adjacent`, `FuzzySet.fuzzyRiemannIntegral_add`,
  `FuzzySet.fuzzyRiemannIntegral_const_smul`: interval additivity and cone linearity.
- `FuzzySet.dist_fuzzyRiemannIntegral_le`, `FuzzySet.dist_fuzzyRiemannIntegral_zero_le`,
  `FuzzySet.dist_fuzzyRiemannIntegral_le_mul`,
  `FuzzySet.dist_fuzzyRiemannIntegral_sub_endpoints_le`: Hausdorff distance comparison, norm,
  uniform, and endpoint-variation bounds.
- `FuzzySet.hasFuzzyHenstockIntegral_of_continuousOn`,
  `FuzzySet.HasFuzzyHenstockIntegral.dist_riemannSum_le`,
  `FuzzySet.HasFuzzyHenstockIntegral.dist_midpoint_le`,
  `FuzzySet.HasFuzzyHenstockIntegral.dist_trapezoidal_le`,
  `FuzzySet.HasFuzzyHenstockIntegral.dist_simpson_le`: fuzzy Henstock integrability of continuous
  curves and Bede–Gal quadrature error estimates via `ContinuousMap.modulusOfContinuity`.

## References

- Roy Goetschel and William Voxman, "Elementary fuzzy calculus", *Fuzzy Sets and Systems* (1986),
  `doi:10.1016/0165-0114(86)90026-6`.
- Congxin Wu and Zengtai Gong, "On Henstock integral of fuzzy-number-valued functions (I)",
  *Fuzzy Sets and Systems* (2001), `doi:10.1016/s0165-0114(99)00057-3`.
- Barnabás Bede and Sorin G. Gal, "Quadrature rules for integrals of fuzzy-number-valued functions",
  *Fuzzy Sets and Systems* (2003), `doi:10.1016/s0165-0114(03)00182-9`.

## Tags

fuzzy integral, fuzzy Riemann integral, fuzzy Henstock integral, Bede-Gal quadrature,
modulus of continuity
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped unitInterval BigOperators

namespace FuzzySet

section Continuity

variable {α : Type*} [TopologicalSpace α]

private lemma continuousOn_endpoint_apply {endpt : ParametricFuzzyNumber → ℝ}
    (hend : ∀ p q : ParametricFuzzyNumber, |endpt p - endpt q| ≤ dist p q)
    {f : α → ParametricFuzzyNumber} {s : Set α} (hf : ContinuousOn f s) :
    ContinuousOn (fun x ↦ endpt (f x)) s := by
  intro x hx
  have hfx := hf x hx
  rw [ContinuousWithinAt, Metric.tendsto_nhds] at hfx ⊢
  intro ε hε
  exact (hfx ε hε).mono fun y hy ↦ (hend (f y) (f x)).trans_lt hy

/-- If `f : α → ParametricFuzzyNumber` is continuous on `s`, then `x ↦ (f x).lower μ` is
continuous on `s` for every level `μ : I`. -/
theorem continuousOn_lower_apply {f : α → ParametricFuzzyNumber} {s : Set α}
    (hf : ContinuousOn f s) (μ : I) : ContinuousOn (fun x ↦ (f x).lower μ) s :=
  continuousOn_endpoint_apply (fun p q ↦ ParametricFuzzyNumber.abs_lower_sub_le_dist p q μ) hf

/-- If `f : α → ParametricFuzzyNumber` is continuous on `s`, then `x ↦ (f x).upper μ` is
continuous on `s` for every level `μ : I`. -/
theorem continuousOn_upper_apply {f : α → ParametricFuzzyNumber} {s : Set α}
    (hf : ContinuousOn f s) (μ : I) : ContinuousOn (fun x ↦ (f x).upper μ) s :=
  continuousOn_endpoint_apply (fun p q ↦ ParametricFuzzyNumber.abs_upper_sub_le_dist p q μ) hf

/-- If `f, g : α → ParametricFuzzyNumber` are continuous on `s`, then `x ↦ dist (f x) (g x)` is
continuous on `s`. -/
theorem continuousOn_dist_apply {f g : α → ParametricFuzzyNumber} {s : Set α}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x ↦ dist (f x) (g x)) s :=
  Continuous.comp_continuousOn continuous_dist (hf.prodMk hg)

private lemma continuousOn_add_fuzzy {f g : α → ParametricFuzzyNumber} {s : Set α}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun t ↦ f t + g t) s := by
  intro x hx
  have hfx := hf x hx
  have hgx := hg x hx
  rw [ContinuousWithinAt, Metric.tendsto_nhds] at hfx hgx ⊢
  intro ε hε
  filter_upwards [hfx (ε / 2) (half_pos hε), hgx (ε / 2) (half_pos hε)] with y hy₁ hy₂
  exact (ParametricFuzzyNumber.dist_add_add_le _ _ _ _).trans_lt (by linarith)

private lemma continuousOn_const_smul_fuzzy {f : α → ParametricFuzzyNumber} {s : Set α}
    (hf : ContinuousOn f s) (c : ℝ) : ContinuousOn (fun t ↦ c • f t) s := by
  intro x hx
  have hfx := hf x hx
  rw [ContinuousWithinAt, Metric.tendsto_nhds] at hfx ⊢
  intro ε hε
  have hc_pos : 0 < |c| + 1 := by positivity
  filter_upwards [hfx (ε / (|c| + 1)) (div_pos hε hc_pos)] with y hy
  rw [ParametricFuzzyNumber.dist_smul]
  calc
    |c| * dist (f y) (f x) ≤ |c| * (ε / (|c| + 1)) :=
      mul_le_mul_of_nonneg_left hy.le (abs_nonneg c)
    _ < (|c| + 1) * (ε / (|c| + 1)) :=
      mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε hc_pos)
    _ = ε := mul_div_cancel₀ _ hc_pos.ne'

end Continuity

section FuzzyRiemannIntegral

/-- Level-wise interval integral construction of `fuzzyRiemannIntegral f a b` when `a ≤ b` and
`ContinuousOn f (Icc a b)`. -/
@[expose] noncomputable def fuzzyRiemannIntegralAux (f : ℝ → ParametricFuzzyNumber) (a b : ℝ)
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) : ParametricFuzzyNumber :=
  have hleftCont :
      ∀ (endpt : ParametricFuzzyNumber → I → ℝ),
        (∀ ν : I, ContinuousOn (fun t ↦ endpt (f t) ν) (Icc a b)) →
        (∀ (t : ℝ) (ν : I), |endpt (f t) ν| ≤ dist (f t) 0) →
        (∀ (t : ℝ) {μ : I}, μ ∈ Ioc (0 : I) 1 →
          ContinuousWithinAt (fun ν ↦ endpt (f t) ν) (Iic μ) μ) →
        ∀ μ ∈ Ioc (0 : I) 1,
          ContinuousWithinAt (fun ν ↦ ∫ t in a..b, endpt (f t) ν) (Iic μ) μ := by
    intro endpt hcont hbound hlc μ hμ
    have hcomp : IsCompact ((fun t ↦ dist (f t) 0) '' Icc a b) :=
      isCompact_Icc.image_of_continuousOn (continuousOn_dist_apply hf continuousOn_const)
    let M : ℝ := sSup ((fun t ↦ dist (f t) 0) '' Icc a b)
    have hM_bound : ∀ t ∈ Icc a b, ∀ ν : I, |endpt (f t) ν| ≤ M := fun t ht ν ↦
      (hbound t ν).trans (le_csSup hcomp.bddAbove ⟨t, ht, rfl⟩)
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ M) (Eventually.of_forall fun ν ↦ ?_)
      (Eventually.of_forall fun ν ↦ ?_) intervalIntegrable_const ?_
    · rw [uIoc_of_le hab]
      exact ((hcont ν).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · refine Eventually.of_forall fun t ht ↦ ?_
      rw [uIoc_of_le hab] at ht
      simpa [Real.norm_eq_abs] using hM_bound t (Ioc_subset_Icc_self ht) ν
    · exact Eventually.of_forall fun t _ ↦ (hlc t hμ).tendsto
  { lower := fun μ ↦ ∫ t in a..b, (f t).lower μ
    upper := fun μ ↦ ∫ t in a..b, (f t).upper μ
    monotone_lower := fun _ _ hμ ↦
      intervalIntegral.integral_mono_on hab
        ((continuousOn_lower_apply hf _).intervalIntegrable_of_Icc hab)
        ((continuousOn_lower_apply hf _).intervalIntegrable_of_Icc hab)
        fun t _ ↦ (f t).monotone_lower hμ
    antitone_upper := fun _ _ hμ ↦
      intervalIntegral.integral_mono_on hab
        ((continuousOn_upper_apply hf _).intervalIntegrable_of_Icc hab)
        ((continuousOn_upper_apply hf _).intervalIntegrable_of_Icc hab)
        fun t _ ↦ (f t).antitone_upper hμ
    leftContinuous_lower := hleftCont (fun p ν ↦ p.lower ν) (continuousOn_lower_apply hf)
      (fun t ν ↦ by simpa using ParametricFuzzyNumber.abs_lower_sub_le_dist (f t) 0 ν)
      (fun t {_} ht ↦ (f t).leftContinuous_lower _ ht)
    leftContinuous_upper := hleftCont (fun p ν ↦ p.upper ν) (continuousOn_upper_apply hf)
      (fun t ν ↦ by simpa using ParametricFuzzyNumber.abs_upper_sub_le_dist (f t) 0 ν)
      (fun t {_} ht ↦ (f t).leftContinuous_upper _ ht)
    lower_le_upper := fun μ ↦
      intervalIntegral.integral_mono_on hab
        ((continuousOn_lower_apply hf μ).intervalIntegrable_of_Icc hab)
        ((continuousOn_upper_apply hf μ).intervalIntegrable_of_Icc hab)
        fun t _ ↦ (f t).lower_le_upper μ }

/-- The fuzzy Riemann integral `(ℱℛ) ∫_a^b f(t) dt` of a continuous curve
`f : ℝ → ParametricFuzzyNumber` over `[a, b]` (`a ≤ b`), defined level-wise by interval integrals
of `t ↦ (f t).lower μ` and `t ↦ (f t).upper μ` (and guarded by `0` outside `a ≤ b` and
continuity on `Icc a b`). -/
@[expose] noncomputable def fuzzyRiemannIntegral (f : ℝ → ParametricFuzzyNumber) (a b : ℝ) :
    ParametricFuzzyNumber :=
  @dite _ (a ≤ b ∧ ContinuousOn f (Icc a b)) (Classical.propDecidable _)
    (fun h ↦ fuzzyRiemannIntegralAux f a b h.1 h.2)
    (fun _ ↦ 0)

/-- Lower endpoint formula for `fuzzyRiemannIntegral`. -/
@[simp] theorem fuzzyRiemannIntegral_lower {f : ℝ → ParametricFuzzyNumber} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (μ : I) :
    (fuzzyRiemannIntegral f a b).lower μ = ∫ t in a..b, (f t).lower μ := by
  dsimp [fuzzyRiemannIntegral]
  rw [dite_eq_left ⟨hab, hf⟩]
  rfl

/-- Upper endpoint formula for `fuzzyRiemannIntegral`. -/
@[simp] theorem fuzzyRiemannIntegral_upper {f : ℝ → ParametricFuzzyNumber} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (μ : I) :
    (fuzzyRiemannIntegral f a b).upper μ = ∫ t in a..b, (f t).upper μ := by
  dsimp [fuzzyRiemannIntegral]
  rw [dite_eq_left ⟨hab, hf⟩]
  rfl

/-- Over a degenerate interval `[a, a]`, `fuzzyRiemannIntegral f a a = 0`. -/
@[simp] theorem fuzzyRiemannIntegral_refl (f : ℝ → ParametricFuzzyNumber) (a : ℝ) :
    fuzzyRiemannIntegral f a a = 0 := by
  by_cases hf : ContinuousOn f (Icc a a)
  · ext μ
    · simp only [fuzzyRiemannIntegral_lower le_rfl hf, intervalIntegral.integral_same]
      rfl
    · simp only [fuzzyRiemannIntegral_upper le_rfl hf, intervalIntegral.integral_same]
      rfl
  · dsimp [fuzzyRiemannIntegral]
    exact dite_eq_right (fun h ↦ hf h.2)

/-- Adjacent-interval additivity `∫_a^c f + ∫_c^b f = ∫_a^b f` for `a ≤ c ≤ b`. -/
theorem fuzzyRiemannIntegral_add_adjacent {f : ℝ → ParametricFuzzyNumber} {a c b : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (hf : ContinuousOn f (Icc a b)) :
    fuzzyRiemannIntegral f a c + fuzzyRiemannIntegral f c b = fuzzyRiemannIntegral f a b := by
  have hab : a ≤ b := hac.trans hcb
  have hfac : ContinuousOn f (Icc a c) := hf.mono (Icc_subset_Icc_right hcb)
  have hfcb : ContinuousOn f (Icc c b) := hf.mono (Icc_subset_Icc_left hac)
  ext μ
  · simp only [ParametricFuzzyNumber.add_lower, fuzzyRiemannIntegral_lower hac hfac,
      fuzzyRiemannIntegral_lower hcb hfcb, fuzzyRiemannIntegral_lower hab hf]
    exact intervalIntegral.integral_add_adjacent_intervals
      ((continuousOn_lower_apply hfac μ).intervalIntegrable_of_Icc hac)
      ((continuousOn_lower_apply hfcb μ).intervalIntegrable_of_Icc hcb)
  · simp only [ParametricFuzzyNumber.add_upper, fuzzyRiemannIntegral_upper hac hfac,
      fuzzyRiemannIntegral_upper hcb hfcb, fuzzyRiemannIntegral_upper hab hf]
    exact intervalIntegral.integral_add_adjacent_intervals
      ((continuousOn_upper_apply hfac μ).intervalIntegrable_of_Icc hac)
      ((continuousOn_upper_apply hfcb μ).intervalIntegrable_of_Icc hcb)

/-- Additivity
`fuzzyRiemannIntegral (f + g) a b = fuzzyRiemannIntegral f a b + fuzzyRiemannIntegral g a b`. -/
theorem fuzzyRiemannIntegral_add {f g : ℝ → ParametricFuzzyNumber} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    fuzzyRiemannIntegral (fun t ↦ f t + g t) a b =
      fuzzyRiemannIntegral f a b + fuzzyRiemannIntegral g a b := by
  have hfg : ContinuousOn (fun t ↦ f t + g t) (Icc a b) := continuousOn_add_fuzzy hf hg
  ext μ
  · simp only [ParametricFuzzyNumber.add_lower, fuzzyRiemannIntegral_lower hab hfg,
      fuzzyRiemannIntegral_lower hab hf, fuzzyRiemannIntegral_lower hab hg]
    exact intervalIntegral.integral_add
      ((continuousOn_lower_apply hf μ).intervalIntegrable_of_Icc hab)
      ((continuousOn_lower_apply hg μ).intervalIntegrable_of_Icc hab)
  · simp only [ParametricFuzzyNumber.add_upper, fuzzyRiemannIntegral_upper hab hfg,
      fuzzyRiemannIntegral_upper hab hf, fuzzyRiemannIntegral_upper hab hg]
    exact intervalIntegral.integral_add
      ((continuousOn_upper_apply hf μ).intervalIntegrable_of_Icc hab)
      ((continuousOn_upper_apply hg μ).intervalIntegrable_of_Icc hab)

/-- Constant real scalar multiplication commutes with `fuzzyRiemannIntegral`. -/
theorem fuzzyRiemannIntegral_const_smul {f : ℝ → ParametricFuzzyNumber} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (c : ℝ) :
    fuzzyRiemannIntegral (fun t ↦ c • f t) a b = c • fuzzyRiemannIntegral f a b := by
  have hcf : ContinuousOn (fun t ↦ c • f t) (Icc a b) := continuousOn_const_smul_fuzzy hf c
  ext μ
  · by_cases hc : 0 ≤ c
    · simp only [fuzzyRiemannIntegral_lower hab hcf,
        ParametricFuzzyNumber.smul_lower_of_nonneg hc,
        fuzzyRiemannIntegral_lower hab hf, intervalIntegral.integral_const_mul]
    · have hc_neg : c < 0 := lt_of_not_ge hc
      simp only [fuzzyRiemannIntegral_lower hab hcf,
        ParametricFuzzyNumber.smul_lower_of_neg hc_neg,
        fuzzyRiemannIntegral_upper hab hf, intervalIntegral.integral_const_mul]
  · by_cases hc : 0 ≤ c
    · simp only [fuzzyRiemannIntegral_upper hab hcf,
        ParametricFuzzyNumber.smul_upper_of_nonneg hc,
        fuzzyRiemannIntegral_upper hab hf, intervalIntegral.integral_const_mul]
    · have hc_neg : c < 0 := lt_of_not_ge hc
      simp only [fuzzyRiemannIntegral_upper hab hcf,
        ParametricFuzzyNumber.smul_upper_of_neg hc_neg,
        fuzzyRiemannIntegral_lower hab hf, intervalIntegral.integral_const_mul]

/-- Integral of a constant fuzzy number `p` over `[a, b]` (`a ≤ b`) equals `(b - a) • p`. -/
@[simp] theorem fuzzyRiemannIntegral_const {a b : ℝ} (hab : a ≤ b) (p : ParametricFuzzyNumber) :
    fuzzyRiemannIntegral (fun _ ↦ p) a b = (b - a) • p := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  ext μ
  · simp [fuzzyRiemannIntegral_lower hab continuousOn_const, hba]
  · simp [fuzzyRiemannIntegral_upper hab continuousOn_const, hba]

private lemma abs_integral_endpoint_sub_le {f g : ℝ → ParametricFuzzyNumber} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (endpt : ParametricFuzzyNumber → ℝ)
    (hcf : ContinuousOn (fun x ↦ endpt (f x)) (Icc a b))
    (hcg : ContinuousOn (fun x ↦ endpt (g x)) (Icc a b))
    (hbound : ∀ x, |endpt (f x) - endpt (g x)| ≤ dist (f x) (g x)) :
    |(∫ x in a..b, endpt (f x)) - ∫ x in a..b, endpt (g x)| ≤ ∫ x in a..b, dist (f x) (g x) := by
  rw [← intervalIntegral.integral_sub (hcf.intervalIntegrable_of_Icc hab)
    (hcg.intervalIntegrable_of_Icc hab)]
  calc
    |∫ x in a..b, (endpt (f x) - endpt (g x))| ≤ ∫ x in a..b, |endpt (f x) - endpt (g x)| :=
      intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ x in a..b, dist (f x) (g x) :=
      intervalIntegral.integral_mono_on hab
        ((hcf.sub hcg).abs.intervalIntegrable_of_Icc hab)
        ((continuousOn_dist_apply hf hg).intervalIntegrable_of_Icc hab)
        fun x _ ↦ hbound x

/-- Distance comparison estimate between fuzzy Riemann integrals of continuous curves:
`dist (fuzzyRiemannIntegral f a b) (fuzzyRiemannIntegral g a b) ≤ ∫ x in a..b, dist (f x) (g x)`. -/
theorem dist_fuzzyRiemannIntegral_le {f g : ℝ → ParametricFuzzyNumber} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    dist (fuzzyRiemannIntegral f a b) (fuzzyRiemannIntegral g a b) ≤
      ∫ x in a..b, dist (f x) (g x) := by
  rw [ParametricFuzzyNumber.dist_le_iff]
  intro μ
  refine ⟨?_, ?_⟩
  · rw [fuzzyRiemannIntegral_lower hab hf, fuzzyRiemannIntegral_lower hab hg]
    exact abs_integral_endpoint_sub_le hab hf hg (fun p ↦ p.lower μ)
      (continuousOn_lower_apply hf μ) (continuousOn_lower_apply hg μ)
      fun x ↦ ParametricFuzzyNumber.abs_lower_sub_le_dist (f x) (g x) μ
  · rw [fuzzyRiemannIntegral_upper hab hf, fuzzyRiemannIntegral_upper hab hg]
    exact abs_integral_endpoint_sub_le hab hf hg (fun p ↦ p.upper μ)
      (continuousOn_upper_apply hf μ) (continuousOn_upper_apply hg μ)
      fun x ↦ ParametricFuzzyNumber.abs_upper_sub_le_dist (f x) (g x) μ

/-- Norm estimate `dist (fuzzyRiemannIntegral f a b) 0 ≤ ∫ x in a..b, dist (f x) 0`. -/
theorem dist_fuzzyRiemannIntegral_zero_le {f : ℝ → ParametricFuzzyNumber} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    dist (fuzzyRiemannIntegral f a b) 0 ≤ ∫ x in a..b, dist (f x) 0 := by
  have h := dist_fuzzyRiemannIntegral_le hab hf
    (continuousOn_const (c := (0 : ParametricFuzzyNumber)))
  simpa [fuzzyRiemannIntegral_const hab 0] using h

/-- Uniform distance bound: if `dist (f x) (g x) ≤ M` on `[a, b]` (`a ≤ b`), then
`dist (fuzzyRiemannIntegral f a b) (fuzzyRiemannIntegral g a b) ≤ M * (b - a)`. -/
theorem dist_fuzzyRiemannIntegral_le_mul {f g : ℝ → ParametricFuzzyNumber} {a b M : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hbound : ∀ x ∈ Icc a b, dist (f x) (g x) ≤ M) :
    dist (fuzzyRiemannIntegral f a b) (fuzzyRiemannIntegral g a b) ≤ M * (b - a) := by
  calc
    dist (fuzzyRiemannIntegral f a b) (fuzzyRiemannIntegral g a b) ≤
        ∫ x in a..b, dist (f x) (g x) := dist_fuzzyRiemannIntegral_le hab hf hg
    _ ≤ ∫ _ in a..b, M :=
        intervalIntegral.integral_mono_on hab
          ((continuousOn_dist_apply hf hg).intervalIntegrable_of_Icc hab)
          intervalIntegrable_const hbound
    _ = M * (b - a) := by simp [mul_comm]

private lemma dist_fuzzyRiemannIntegral_right_endpoint_le {f : ℝ → ParametricFuzzyNumber}
    {lo hi a₁ a₂ M : ℝ} (hlo₁ : lo ≤ a₁) (hlo₂ : lo ≤ a₂) (ha₁hi : a₁ ≤ hi) (ha₂hi : a₂ ≤ hi)
    (hf : ContinuousOn f (Icc lo hi)) (hbound : ∀ x ∈ Icc lo hi, dist (f x) 0 ≤ M) :
    dist (fuzzyRiemannIntegral f lo a₁) (fuzzyRiemannIntegral f lo a₂) ≤ M * |a₁ - a₂| := by
  wlog ha : a₁ ≤ a₂ generalizing a₁ a₂
  · rw [dist_comm, abs_sub_comm]
    exact this hlo₂ hlo₁ ha₂hi ha₁hi (le_of_not_ge ha)
  have hsub : fuzzyRiemannIntegral f lo a₁ + fuzzyRiemannIntegral f a₁ a₂ =
      fuzzyRiemannIntegral f lo a₂ :=
    fuzzyRiemannIntegral_add_adjacent hlo₁ ha (hf.mono (Icc_subset_Icc_right ha₂hi))
  rw [← hsub]
  calc
    dist (fuzzyRiemannIntegral f lo a₁)
        (fuzzyRiemannIntegral f lo a₁ + fuzzyRiemannIntegral f a₁ a₂) =
      dist (fuzzyRiemannIntegral f lo a₁ + 0)
        (fuzzyRiemannIntegral f lo a₁ + fuzzyRiemannIntegral f a₁ a₂) := by rw [add_zero]
    _ = dist 0 (fuzzyRiemannIntegral f a₁ a₂) := ParametricFuzzyNumber.dist_add_left _ _ _
    _ = dist (fuzzyRiemannIntegral f a₁ a₂) 0 := dist_comm _ _
    _ ≤ M * (a₂ - a₁) := by
      have h0 := dist_fuzzyRiemannIntegral_le_mul ha
        (hf.mono (Icc_subset_Icc hlo₁ ha₂hi)) continuousOn_const
        fun x hx ↦ by simpa using hbound x (Icc_subset_Icc hlo₁ ha₂hi hx)
      simpa [fuzzyRiemannIntegral_const ha 0] using h0
    _ = M * |a₁ - a₂| := by rw [abs_of_nonpos (sub_nonpos.mpr ha), neg_sub]

private lemma dist_fuzzyRiemannIntegral_left_endpoint_le {f : ℝ → ParametricFuzzyNumber}
    {lo hi b₁ b₂ M : ℝ} (hlob₁ : lo ≤ b₁) (hlob₂ : lo ≤ b₂) (hb₁hi : b₁ ≤ hi) (hb₂hi : b₂ ≤ hi)
    (hf : ContinuousOn f (Icc lo hi)) (hbound : ∀ x ∈ Icc lo hi, dist (f x) 0 ≤ M) :
    dist (fuzzyRiemannIntegral f b₁ hi) (fuzzyRiemannIntegral f b₂ hi) ≤ M * |b₁ - b₂| := by
  wlog hb : b₁ ≤ b₂ generalizing b₁ b₂
  · rw [dist_comm, abs_sub_comm]
    exact this hlob₂ hlob₁ hb₂hi hb₁hi (le_of_not_ge hb)
  have hsub : fuzzyRiemannIntegral f b₁ b₂ + fuzzyRiemannIntegral f b₂ hi =
      fuzzyRiemannIntegral f b₁ hi :=
    fuzzyRiemannIntegral_add_adjacent hb hb₂hi (hf.mono (Icc_subset_Icc_left hlob₁))
  rw [← hsub]
  calc
    dist (fuzzyRiemannIntegral f b₁ b₂ + fuzzyRiemannIntegral f b₂ hi)
        (fuzzyRiemannIntegral f b₂ hi) =
      dist (fuzzyRiemannIntegral f b₁ b₂ + fuzzyRiemannIntegral f b₂ hi)
        (0 + fuzzyRiemannIntegral f b₂ hi) := by rw [zero_add]
    _ = dist (fuzzyRiemannIntegral f b₁ b₂) 0 := ParametricFuzzyNumber.dist_add_right _ _ _
    _ ≤ M * (b₂ - b₁) := by
      have h0 := dist_fuzzyRiemannIntegral_le_mul hb
        (hf.mono (Icc_subset_Icc hlob₁ hb₂hi)) continuousOn_const
        fun x hx ↦ by simpa using hbound x (Icc_subset_Icc hlob₁ hb₂hi hx)
      simpa [fuzzyRiemannIntegral_const hb 0] using h0
    _ = M * |b₁ - b₂| := by rw [abs_of_nonpos (sub_nonpos.mpr hb), neg_sub]

/-- Endpoint-variation bound for `fuzzyRiemannIntegral`: if `a₁ ≤ b₁`, `a₂ ≤ b₂`, and `f` is
continuous on `[min a₁ a₂, max b₁ b₂]` with `dist (f x) 0 ≤ M`, then
`dist (fuzzyRiemannIntegral f a₁ b₁) (fuzzyRiemannIntegral f a₂ b₂)` is at most
`M * (|a₁ - a₂| + |b₁ - b₂|)`. -/
theorem dist_fuzzyRiemannIntegral_sub_endpoints_le {f : ℝ → ParametricFuzzyNumber}
    {a₁ b₁ a₂ b₂ M : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    (hf : ContinuousOn f (Icc (min a₁ a₂) (max b₁ b₂)))
    (hbound : ∀ x ∈ Icc (min a₁ a₂) (max b₁ b₂), dist (f x) 0 ≤ M) :
    dist (fuzzyRiemannIntegral f a₁ b₁) (fuzzyRiemannIntegral f a₂ b₂) ≤
      M * (|a₁ - a₂| + |b₁ - b₂|) := by
  let lo := min a₁ a₂
  let hi := max b₁ b₂
  have hlo₁ : lo ≤ a₁ := min_le_left _ _
  have hlo₂ : lo ≤ a₂ := min_le_right _ _
  have hhi₁ : b₁ ≤ hi := le_max_left _ _
  have hhi₂ : b₂ ≤ hi := le_max_right _ _
  have h1 : fuzzyRiemannIntegral f lo a₁ + fuzzyRiemannIntegral f a₁ b₁ +
      fuzzyRiemannIntegral f b₁ hi = fuzzyRiemannIntegral f lo hi := by
    rw [fuzzyRiemannIntegral_add_adjacent hlo₁ h₁ (hf.mono (Icc_subset_Icc_right hhi₁)),
      fuzzyRiemannIntegral_add_adjacent (hlo₁.trans h₁) hhi₁ hf]
  have h2 : fuzzyRiemannIntegral f lo a₂ + fuzzyRiemannIntegral f a₂ b₂ +
      fuzzyRiemannIntegral f b₂ hi = fuzzyRiemannIntegral f lo hi := by
    rw [fuzzyRiemannIntegral_add_adjacent hlo₂ h₂ (hf.mono (Icc_subset_Icc_right hhi₂)),
      fuzzyRiemannIntegral_add_adjacent (hlo₂.trans h₂) hhi₂ hf]
  have hda : dist (fuzzyRiemannIntegral f lo a₁) (fuzzyRiemannIntegral f lo a₂) ≤ M * |a₁ - a₂| :=
    dist_fuzzyRiemannIntegral_right_endpoint_le hlo₁ hlo₂ (h₁.trans hhi₁) (h₂.trans hhi₂) hf hbound
  have hdb : dist (fuzzyRiemannIntegral f b₁ hi) (fuzzyRiemannIntegral f b₂ hi) ≤ M * |b₁ - b₂| :=
    dist_fuzzyRiemannIntegral_left_endpoint_le (hlo₁.trans h₁) (hlo₂.trans h₂) hhi₁ hhi₂ hf hbound
  have hstep1 : dist (fuzzyRiemannIntegral f lo a₁ + fuzzyRiemannIntegral f a₁ b₁)
      (fuzzyRiemannIntegral f lo a₂ + fuzzyRiemannIntegral f a₂ b₂) ≤ M * |b₁ - b₂| := by
    calc
      dist (fuzzyRiemannIntegral f lo a₁ + fuzzyRiemannIntegral f a₁ b₁)
          (fuzzyRiemannIntegral f lo a₂ + fuzzyRiemannIntegral f a₂ b₂) =
        dist (fuzzyRiemannIntegral f lo a₁ + fuzzyRiemannIntegral f a₁ b₁ +
              fuzzyRiemannIntegral f b₁ hi)
            (fuzzyRiemannIntegral f lo a₂ + fuzzyRiemannIntegral f a₂ b₂ +
              fuzzyRiemannIntegral f b₁ hi) :=
          (ParametricFuzzyNumber.dist_add_right _ _ _).symm
      _ = dist (fuzzyRiemannIntegral f lo a₂ + fuzzyRiemannIntegral f a₂ b₂ +
              fuzzyRiemannIntegral f b₂ hi)
            (fuzzyRiemannIntegral f lo a₂ + fuzzyRiemannIntegral f a₂ b₂ +
              fuzzyRiemannIntegral f b₁ hi) := by rw [h1, h2]
      _ = dist (fuzzyRiemannIntegral f b₂ hi) (fuzzyRiemannIntegral f b₁ hi) :=
          ParametricFuzzyNumber.dist_add_left _ _ _
      _ ≤ M * |b₁ - b₂| := by rw [dist_comm]; exact hdb
  calc
    dist (fuzzyRiemannIntegral f a₁ b₁) (fuzzyRiemannIntegral f a₂ b₂) =
      dist (fuzzyRiemannIntegral f lo a₁ + fuzzyRiemannIntegral f a₁ b₁)
          (fuzzyRiemannIntegral f lo a₁ + fuzzyRiemannIntegral f a₂ b₂) :=
        (ParametricFuzzyNumber.dist_add_left _ _ _).symm
    _ ≤ dist (fuzzyRiemannIntegral f lo a₁ + fuzzyRiemannIntegral f a₁ b₁)
          (fuzzyRiemannIntegral f lo a₂ + fuzzyRiemannIntegral f a₂ b₂) +
        dist (fuzzyRiemannIntegral f lo a₂ + fuzzyRiemannIntegral f a₂ b₂)
          (fuzzyRiemannIntegral f lo a₁ + fuzzyRiemannIntegral f a₂ b₂) :=
        dist_triangle _ _ _
    _ ≤ M * |b₁ - b₂| + M * |a₁ - a₂| := by
        rw [ParametricFuzzyNumber.dist_add_right]
        exact add_le_add hstep1 (by rw [dist_comm]; exact hda)
    _ = M * (|a₁ - a₂| + |b₁ - b₂|) := by ring

/-- Additivity of `fuzzyRiemannIntegral` over a monotone partition `x : Fin (n + 1) → ℝ`. -/
theorem sum_fuzzyRiemannIntegral_partition {f : ℝ → ParametricFuzzyNumber} {n : ℕ}
    {x : Fin (n + 1) → ℝ} (hx : Monotone x) (hf : ContinuousOn f (Icc (x 0) (x (Fin.last n)))) :
    ∑ i : Fin n, fuzzyRiemannIntegral f (x i.castSucc) (x i.succ) =
      fuzzyRiemannIntegral f (x 0) (x (Fin.last n)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have h0m : x 0 ≤ x (Fin.last m).castSucc := hx (Fin.zero_le _)
    have hml : x (Fin.last m).castSucc ≤ x (Fin.last (m + 1)) := hx (Fin.le_last _)
    have hfm : ContinuousOn f (Icc (x 0) (x (Fin.last m).castSucc)) :=
      hf.mono (Icc_subset_Icc_right hml)
    have hsum := ih (x := fun i ↦ x i.castSucc)
      (fun i j hij ↦ hx (Fin.castSucc_le_castSucc_iff.mpr hij)) hfm
    exact (congrArg (· + fuzzyRiemannIntegral f (x (Fin.last m).castSucc) (x (Fin.last m).succ))
      hsum).trans (fuzzyRiemannIntegral_add_adjacent h0m hml hf)

private lemma sum_fin_step_eq {m : ℕ} (g : Fin (m + 1) → ℝ) :
    ∑ j : Fin m, (g j.succ - g j.castSucc) = g (Fin.last m) - g 0 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have h_ih := ih (fun i ↦ g i.castSucc)
    simp only [Fin.castSucc_succ] at h_ih
    rw [h_ih]
    simp [Fin.last]

private lemma dist_sum_le {m : ℕ} (a b : Fin m → ParametricFuzzyNumber) :
    dist (∑ i : Fin m, a i) (∑ i : Fin m, b i) ≤ ∑ i : Fin m, dist (a i) (b i) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (n := k)]
    exact (ParametricFuzzyNumber.dist_add_add_le _ _ _ _).trans
      (add_le_add_left (ih (fun j ↦ a j.castSucc) (fun j ↦ b j.castSucc)) _)

/-- Riemann-sum convergence for continuous curves `f : ℝ → ParametricFuzzyNumber`: for every
`ε > 0`, there exists `δ > 0` such that any partition of `[a, b]` with mesh `< δ` and any choice
of tags has Riemann sum within `ε` of `fuzzyRiemannIntegral f a b`. -/
theorem tendsto_fuzzyRiemannSum {f : ℝ → ParametricFuzzyNumber} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (n : ℕ) (x : Fin (n + 1) → ℝ) (ξ : Fin n → ℝ),
      x 0 = a → x (Fin.last n) = b → Monotone x →
      (∀ i : Fin n, x i.succ - x i.castSucc < δ) →
      (∀ i : Fin n, ξ i ∈ Icc (x i.castSucc) (x i.succ)) →
      dist (∑ i : Fin n, (x i.succ - x i.castSucc) • f (ξ i))
        (fuzzyRiemannIntegral f a b) < ε := by
  have hunif : UniformContinuousOn f (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at hunif
  let η : ℝ := ε / (b - a + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨δ, hδ, hmap⟩ := hunif η hη
  refine ⟨δ, hδ, fun n x ξ hx0 hxn hx_mono hmesh hξ ↦ ?_⟩
  have hpart : fuzzyRiemannIntegral f a b =
      ∑ i : Fin n, fuzzyRiemannIntegral f (x i.castSucc) (x i.succ) := by
    rw [← hx0, ← hxn]
    exact (sum_fuzzyRiemannIntegral_partition hx_mono (by simpa [hx0, hxn] using hf)).symm
  rw [hpart]
  have hterm_le : ∀ i : Fin n,
      dist ((x i.succ - x i.castSucc) • f (ξ i))
        (fuzzyRiemannIntegral f (x i.castSucc) (x i.succ)) ≤
      η * (x i.succ - x i.castSucc) := by
    intro i
    have hi_le : x i.castSucc ≤ x i.succ := hx_mono (Fin.castSucc_le_succ i)
    have hsub_Icc : Icc (x i.castSucc) (x i.succ) ⊆ Icc a b :=
      Icc_subset_Icc (hx0 ▸ hx_mono (Fin.zero_le _)) (hxn ▸ hx_mono (Fin.le_last _))
    rw [← fuzzyRiemannIntegral_const hi_le (f (ξ i))]
    refine dist_fuzzyRiemannIntegral_le_mul hi_le continuousOn_const (hf.mono hsub_Icc) ?_
    intro t ht
    have hdist_t : dist (ξ i) t < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [(hξ i).1, ht.2, hmesh i], by linarith [(hξ i).2, ht.1, hmesh i]⟩
    exact (hmap (ξ i) (hsub_Icc (hξ i)) t (hsub_Icc ht) hdist_t).le
  have hteles : (∑ i : Fin n, (x i.succ - x i.castSucc)) = b - a := by
    rw [sum_fin_step_eq, hxn, hx0]
  calc
    dist (∑ i : Fin n, (x i.succ - x i.castSucc) • f (ξ i))
        (∑ i : Fin n, fuzzyRiemannIntegral f (x i.castSucc) (x i.succ)) ≤
      ∑ i : Fin n, dist ((x i.succ - x i.castSucc) • f (ξ i))
        (fuzzyRiemannIntegral f (x i.castSucc) (x i.succ)) := dist_sum_le _ _
    _ ≤ ∑ i : Fin n, η * (x i.succ - x i.castSucc) := Finset.sum_le_sum fun i _ ↦ hterm_le i
    _ = η * (b - a) := by rw [← Finset.mul_sum, hteles]
    _ < ε := by
      dsimp [η]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith

end FuzzyRiemannIntegral

section FuzzyHenstockAndQuadrature

/-- A function `f : ℝ → ParametricFuzzyNumber` is fuzzy Henstock-integrable on `[a, b]` with
integral `val : ParametricFuzzyNumber` if for every `ε > 0` there exists a positive gauge
`δ : ℝ → ℝ` on `[a, b]` such that every `δ`-fine tagged partition has Riemann sum within `ε`
of `val`. -/
@[expose] def HasFuzzyHenstockIntegral (f : ℝ → ParametricFuzzyNumber) (a b : ℝ)
    (val : ParametricFuzzyNumber) : Prop :=
  ∀ ε > 0, ∃ δ : ℝ → ℝ, (∀ t ∈ Icc a b, 0 < δ t) ∧
    ∀ (n : ℕ) (x : Fin (n + 1) → ℝ) (ξ : Fin n → ℝ),
      x 0 = a → x (Fin.last n) = b → Monotone x →
      (∀ i : Fin n, ξ i ∈ Icc (x i.castSucc) (x i.succ)) →
      (∀ i : Fin n, x i.succ - x i.castSucc < δ (ξ i)) →
      dist (∑ i : Fin n, (x i.succ - x i.castSucc) • f (ξ i)) val < ε

/-- Every continuous curve `f : ℝ → ParametricFuzzyNumber` on `[a, b]` (`a ≤ b`) is fuzzy
Henstock-integrable with integral `fuzzyRiemannIntegral f a b`. -/
theorem hasFuzzyHenstockIntegral_of_continuousOn {f : ℝ → ParametricFuzzyNumber} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    HasFuzzyHenstockIntegral f a b (fuzzyRiemannIntegral f a b) := by
  intro ε hε
  obtain ⟨δ, hδ, hsum⟩ := tendsto_fuzzyRiemannSum hab hf hε
  exact ⟨fun _ ↦ δ, fun _ _ ↦ hδ, fun n x ξ hx0 hxn hx_mono hξ hfine ↦
    hsum n x ξ hx0 hxn hx_mono hfine hξ⟩

/-- Join two partitions `t₁ : Fin (m₁ + 1) → ℝ` and `t₂ : Fin (m₂ + 1) → ℝ` into
`Fin (m₁ + m₂ + 1) → ℝ`. -/
private def joinGrid {m₁ m₂ : ℕ} (t₁ : Fin (m₁ + 1) → ℝ) (t₂ : Fin (m₂ + 1) → ℝ)
    (k : Fin (m₁ + m₂ + 1)) : ℝ :=
  if h : (k : ℕ) ≤ m₁ then t₁ ⟨k, Nat.lt_succ_of_le h⟩ else t₂ ⟨k - m₁, by omega⟩

/-- Join two tag families `η₁ : Fin m₁ → ℝ` and `η₂ : Fin m₂ → ℝ` into `Fin (m₁ + m₂) → ℝ`. -/
private def joinTags {m₁ m₂ : ℕ} (η₁ : Fin m₁ → ℝ) (η₂ : Fin m₂ → ℝ)
    (k : Fin (m₁ + m₂)) : ℝ :=
  if h : (k : ℕ) < m₁ then η₁ ⟨k, h⟩ else η₂ ⟨k - m₁, by omega⟩

private lemma joinGrid_zero {m₁ m₂ : ℕ} (t₁ : Fin (m₁ + 1) → ℝ) (t₂ : Fin (m₂ + 1) → ℝ) :
    joinGrid t₁ t₂ 0 = t₁ 0 := by
  simp [joinGrid]

private lemma joinGrid_last {m₁ m₂ : ℕ} {t₁ : Fin (m₁ + 1) → ℝ} {t₂ : Fin (m₂ + 1) → ℝ}
    (h12 : t₁ (Fin.last m₁) = t₂ 0) :
    joinGrid t₁ t₂ (Fin.last (m₁ + m₂)) = t₂ (Fin.last m₂) := by
  by_cases hm₂ : m₂ = 0
  · subst hm₂
    simp only [joinGrid, Fin.val_last, Nat.add_zero, le_refl, ↓reduceDIte]
    exact h12
  · have hnot : ¬ m₁ + m₂ ≤ m₁ := by omega
    dsimp [joinGrid]
    simp only [dite_eq_right hnot]
    congr 1; ext; simp [Fin.last]

private lemma joinGrid_monotone {m₁ m₂ : ℕ} {t₁ : Fin (m₁ + 1) → ℝ} {t₂ : Fin (m₂ + 1) → ℝ}
    (hm₁ : Monotone t₁) (hm₂ : Monotone t₂) (h12 : t₁ (Fin.last m₁) = t₂ 0) :
    Monotone (joinGrid t₁ t₂) := by
  intro i j hij
  dsimp [joinGrid]
  split_ifs with hi hj hj
  · exact hm₁ (Fin.mk_le_mk.mpr hij)
  · have hle1 : t₁ ⟨i, Nat.lt_succ_of_le hi⟩ ≤ t₁ (Fin.last m₁) :=
      hm₁ (Fin.mk_le_mk.mpr hi)
    have hle2 : t₂ 0 ≤ t₂ ⟨j - m₁, by omega⟩ :=
      hm₂ (Fin.mk_le_mk.mpr (Nat.zero_le _))
    exact (hle1.trans_eq h12).trans hle2
  · exfalso; omega
  · exact hm₂ (Fin.mk_le_mk.mpr (by omega))

private lemma joinGrid_castAdd_castSucc {m₁ m₂ : ℕ} (t₁ : Fin (m₁ + 1) → ℝ) (t₂ : Fin (m₂ + 1) → ℝ)
    (k : Fin m₁) : joinGrid t₁ t₂ (Fin.castAdd m₂ k).castSucc = t₁ k.castSucc := by
  have h : (k : ℕ) ≤ m₁ := Nat.le_of_lt k.isLt
  dsimp [joinGrid]
  rw [dite_eq_left h]
  rfl

private lemma joinGrid_castAdd_succ {m₁ m₂ : ℕ} (t₁ : Fin (m₁ + 1) → ℝ) (t₂ : Fin (m₂ + 1) → ℝ)
    (k : Fin m₁) : joinGrid t₁ t₂ (Fin.castAdd m₂ k).succ = t₁ k.succ := by
  have h : (k : ℕ) + 1 ≤ m₁ := k.isLt
  dsimp [joinGrid]
  rw [dite_eq_left h]
  rfl

private lemma joinGrid_natAdd_castSucc {m₁ m₂ : ℕ} {t₁ : Fin (m₁ + 1) → ℝ} {t₂ : Fin (m₂ + 1) → ℝ}
    (h12 : t₁ (Fin.last m₁) = t₂ 0) (k : Fin m₂) :
    joinGrid t₁ t₂ (Fin.natAdd m₁ k).castSucc = t₂ k.castSucc := by
  dsimp [joinGrid]
  by_cases hk0 : (k : ℕ) = 0
  · have h : m₁ + (k : ℕ) ≤ m₁ := by omega
    rw [dite_eq_left h]
    have heq1 : (⟨m₁ + (k : ℕ), Nat.lt_succ_of_le h⟩ : Fin (m₁ + 1)) = Fin.last m₁ := by
      ext; simp [hk0]
    have heq0 : k.castSucc = 0 := by ext; simp [hk0]
    rw [heq1, heq0, h12]
  · have h : ¬ m₁ + (k : ℕ) ≤ m₁ := by omega
    rw [dite_eq_right h]
    congr 1; ext; simp

private lemma joinGrid_natAdd_succ {m₁ m₂ : ℕ} (t₁ : Fin (m₁ + 1) → ℝ) (t₂ : Fin (m₂ + 1) → ℝ)
    (k : Fin m₂) : joinGrid t₁ t₂ (Fin.natAdd m₁ k).succ = t₂ k.succ := by
  have h : ¬ m₁ + (k : ℕ) + 1 ≤ m₁ := by omega
  dsimp [joinGrid]
  rw [dite_eq_right h]
  congr 1; ext; simp; omega

private lemma joinGrid_step_eq_left {m₁ m₂ : ℕ} (t₁ : Fin (m₁ + 1) → ℝ) (t₂ : Fin (m₂ + 1) → ℝ)
    (k : Fin m₁) :
    joinGrid t₁ t₂ (Fin.castAdd m₂ k).succ - joinGrid t₁ t₂ (Fin.castAdd m₂ k).castSucc =
      t₁ k.succ - t₁ k.castSucc := by
  rw [joinGrid_castAdd_succ, joinGrid_castAdd_castSucc]

private lemma joinGrid_step_eq_right {m₁ m₂ : ℕ} {t₁ : Fin (m₁ + 1) → ℝ} {t₂ : Fin (m₂ + 1) → ℝ}
    (h12 : t₁ (Fin.last m₁) = t₂ 0) (k : Fin m₂) :
    joinGrid t₁ t₂ (Fin.natAdd m₁ k).succ - joinGrid t₁ t₂ (Fin.natAdd m₁ k).castSucc =
      t₂ k.succ - t₂ k.castSucc := by
  rw [joinGrid_natAdd_succ, joinGrid_natAdd_castSucc h12]

private lemma joinTags_left {m₁ m₂ : ℕ} (η₁ : Fin m₁ → ℝ) (η₂ : Fin m₂ → ℝ) (k : Fin m₁) :
    joinTags η₁ η₂ (Fin.castAdd m₂ k) = η₁ k := by
  simp [joinTags, k.isLt]

private lemma joinTags_right {m₁ m₂ : ℕ} (η₁ : Fin m₁ → ℝ) (η₂ : Fin m₂ → ℝ) (k : Fin m₂) :
    joinTags η₁ η₂ (Fin.natAdd m₁ k) = η₂ k := by
  have h : ¬ m₁ + (k : ℕ) < m₁ := by omega
  dsimp [joinTags]
  simp only [dite_eq_right h]
  congr 1; ext; simp

private lemma joinTags_mem_left {m₁ m₂ : ℕ} {t₁ : Fin (m₁ + 1) → ℝ} {t₂ : Fin (m₂ + 1) → ℝ}
    {η₁ : Fin m₁ → ℝ} (η₂ : Fin m₂ → ℝ) {k : Fin m₁}
    (hk : η₁ k ∈ Icc (t₁ k.castSucc) (t₁ k.succ)) :
    joinTags η₁ η₂ (Fin.castAdd m₂ k) ∈
      Icc (joinGrid t₁ t₂ (Fin.castAdd m₂ k).castSucc)
          (joinGrid t₁ t₂ (Fin.castAdd m₂ k).succ) := by
  rw [joinTags_left, joinGrid_castAdd_castSucc, joinGrid_castAdd_succ]
  exact hk

private lemma joinTags_mem_right {m₁ m₂ : ℕ} {t₁ : Fin (m₁ + 1) → ℝ} {t₂ : Fin (m₂ + 1) → ℝ}
    (η₁ : Fin m₁ → ℝ) {η₂ : Fin m₂ → ℝ} (h12 : t₁ (Fin.last m₁) = t₂ 0) {k : Fin m₂}
    (hk : η₂ k ∈ Icc (t₂ k.castSucc) (t₂ k.succ)) :
    joinTags η₁ η₂ (Fin.natAdd m₁ k) ∈
      Icc (joinGrid t₁ t₂ (Fin.natAdd m₁ k).castSucc)
          (joinGrid t₁ t₂ (Fin.natAdd m₁ k).succ) := by
  rw [joinTags_right, joinGrid_natAdd_castSucc h12, joinGrid_natAdd_succ]
  exact hk

/-- Cousin's bisection lemma on a compact interval `[u, v]` (`u ≤ v`): for any positive gauge
`δ : ℝ → ℝ` on `[u, v]`, there exists a `δ`-fine tagged partition of `[u, v]`. -/
private lemma exists_gauge_partition {u v : ℝ} (huv : u ≤ v) {δ : ℝ → ℝ}
    (hδ : ∀ t ∈ Icc u v, 0 < δ t) :
    ∃ (m : ℕ) (t : Fin (m + 1) → ℝ) (η : Fin m → ℝ),
      t 0 = u ∧ t (Fin.last m) = v ∧ Monotone t ∧
      (∀ j : Fin m, η j ∈ Icc (t j.castSucc) (t j.succ)) ∧
      (∀ j : Fin m, t j.succ - t j.castSucc < δ (η j)) := by
  classical
  by_contra hno
  let P : ℝ → ℝ → Prop := fun a b ↦
    ∃ (m : ℕ) (t : Fin (m + 1) → ℝ) (η : Fin m → ℝ),
      t 0 = a ∧ t (Fin.last m) = b ∧ Monotone t ∧
      (∀ j : Fin m, η j ∈ Icc (t j.castSucc) (t j.succ)) ∧
      (∀ j : Fin m, t j.succ - t j.castSucc < δ (η j))
  -- Step 1: Closure of `P` under concatenation of partitions.
  have hP_join : ∀ {a c b : ℝ}, P a c → P c b → P a b := by
    rintro a c b ⟨m₁, t₁, η₁, ht₁0, ht₁m, hm₁, hη₁, hf₁⟩
      ⟨m₂, t₂, η₂, ht₂0, ht₂m, hm₂, hη₂, hf₂⟩
    have h12 : t₁ (Fin.last m₁) = t₂ 0 := ht₁m.trans ht₂0.symm
    refine ⟨m₁ + m₂, joinGrid t₁ t₂, joinTags η₁ η₂,
      (joinGrid_zero t₁ t₂).trans ht₁0, (joinGrid_last h12).trans ht₂m,
      joinGrid_monotone hm₁ hm₂ h12, ?_, ?_⟩
    · intro k
      refine Fin.addCases (fun k₁ ↦ joinTags_mem_left η₂ (hη₁ k₁))
        (fun k₂ ↦ joinTags_mem_right η₁ h12 (hη₂ k₂)) k
    · intro k
      refine Fin.addCases (fun k₁ ↦ ?_) (fun k₂ ↦ ?_) k
      · rw [joinGrid_step_eq_left, joinTags_left]; exact hf₁ k₁
      · rw [joinGrid_step_eq_right h12, joinTags_right]; exact hf₂ k₂
  -- Step 2: Construct nested non-partitionable intervals by bisection.
  let step : ℝ × ℝ → ℝ × ℝ := fun p ↦
    if P p.1 ((p.1 + p.2) / 2) then ((p.1 + p.2) / 2, p.2) else (p.1, (p.1 + p.2) / 2)
  let seq : ℕ → ℝ × ℝ := fun k ↦ step^[k] (u, v)
  have hseq : ∀ k : ℕ, u ≤ (seq k).1 ∧ (seq k).1 ≤ (seq k).2 ∧ (seq k).2 ≤ v ∧
      (seq k).2 - (seq k).1 = (v - u) / (2 : ℝ) ^ k ∧ ¬ P (seq k).1 (seq k).2 := by
    intro k
    induction k with
    | zero => exact ⟨le_rfl, huv, le_rfl, by simp [seq], hno⟩
    | succ k ih =>
      rcases ih with ⟨hu1, h12, h2v, hlen, hnotP⟩
      have hstep_eq : seq (k + 1) = step (seq k) := Function.iterate_succ_apply' step k (u, v)
      rw [hstep_eq]
      dsimp [step]
      split_ifs with hleft
      · refine ⟨by linarith, by linarith, h2v, ?_, fun hright ↦ hnotP (hP_join hleft hright)⟩
        have hhalf : (seq k).2 - ((seq k).1 + (seq k).2) / 2 =
            ((seq k).2 - (seq k).1) / 2 := by ring
        rw [hhalf, hlen, pow_succ]; ring
      · refine ⟨hu1, by linarith, by linarith, ?_, hleft⟩
        have hhalf : ((seq k).1 + (seq k).2) / 2 - (seq k).1 =
            ((seq k).2 - (seq k).1) / 2 := by ring
        rw [hhalf, hlen, pow_succ]; ring
  have ha_mono : Monotone (fun k ↦ (seq k).1) := by
    refine monotone_nat_of_le_succ fun k ↦ ?_
    have hstep_eq : seq (k + 1) = step (seq k) := Function.iterate_succ_apply' step k (u, v)
    rw [hstep_eq]; dsimp [step]
    split_ifs <;> linarith [(hseq k).2.1]
  have hb_anti : Antitone (fun k ↦ (seq k).2) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hstep_eq : seq (k + 1) = step (seq k) := Function.iterate_succ_apply' step k (u, v)
    rw [hstep_eq]; dsimp [step]
    split_ifs <;> linarith [(hseq k).2.1]
  -- Step 3: Locate the limit point `c` and contradict non-partitionability on a small step.
  let c : ℝ := ⨆ k : ℕ, (seq k).1
  have hc_mem : c ∈ Icc u v :=
    ⟨le_ciSup_of_le ⟨v, by rintro _ ⟨k, rfl⟩; exact (hseq k).2.1.trans (hseq k).2.2.1⟩ 0
      (hseq 0).1, ciSup_le fun k ↦ (hseq k).2.1.trans (hseq k).2.2.1⟩
  have ha_le_c : ∀ k, (seq k).1 ≤ c := fun k ↦
    le_ciSup ⟨v, by rintro _ ⟨j, rfl⟩; exact (hseq j).2.1.trans (hseq j).2.2.1⟩ k
  have hc_le_b : ∀ k, c ≤ (seq k).2 := by
    intro k
    refine ciSup_le fun j ↦ ?_
    rcases le_total j k with hjk | hkj
    · exact (ha_mono hjk).trans (hseq k).2.1
    · exact (hseq j).2.1.trans (hb_anti hkj)
  obtain ⟨k, hlen_lt⟩ : ∃ k : ℕ, (seq k).2 - (seq k).1 < δ c := by
    rcases eq_or_lt_of_le huv with rfl | hlt
    · exact ⟨0, by simp [(hseq 0).2.2.2.1, hδ c hc_mem]⟩
    · have hvu_pos : 0 < v - u := sub_pos.mpr hlt
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
        (div_pos (hδ c hc_mem) hvu_pos) (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨k, ?_⟩
      rw [(hseq k).2.2.2.1, div_eq_mul_inv, ← inv_pow, ← one_div]
      calc
        (v - u) * (1 / 2 : ℝ) ^ k < (v - u) * (δ c / (v - u)) := mul_lt_mul_of_pos_left hk hvu_pos
        _ = δ c := mul_div_cancel₀ _ hvu_pos.ne'
  refine (hseq k).2.2.2.2 ⟨1, ![(seq k).1, (seq k).2], ![c], rfl, rfl, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [(hseq k).2.1] at hij ⊢
  · intro j; fin_cases j; exact ⟨ha_le_c k, hc_le_b k⟩
  · intro j; fin_cases j; simpa using hlen_lt

private lemma sum_nonneg_smul_const {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (p : ParametricFuzzyNumber) :
    (∑ i : Fin m, w i) • p = ∑ i : Fin m, w i • p := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    rw [ParametricFuzzyNumber.add_smul_of_nonneg
      (Finset.sum_nonneg fun j _ ↦ hw j.castSucc) (hw _) p,
      ih (fun j ↦ w j.castSucc) (fun j ↦ hw j.castSucc)]

/-- Helper: inductive refinement of `n` consecutive subintervals `[x i.castSucc, x i.succ]`
into a single `δ`-fine tagged partition of `[x 0, x (Fin.last n)]`. -/
private lemma exists_concat_gauge_partition {f : ℝ → ParametricFuzzyNumber} {δ : ℝ → ℝ}
    (hδ : ∀ t, 0 < δ t) {n : ℕ} (x : Fin (n + 1) → ℝ) (hx_mono : Monotone x)
    (ξ : Fin n → ℝ) (hξ : ∀ i : Fin n, ξ i ∈ Icc (x i.castSucc) (x i.succ))
    (γ : C(Icc (x 0) (x (Fin.last n)), ParametricFuzzyNumber))
    (hγ : ∀ t : Icc (x 0) (x (Fin.last n)), γ t = f t) :
    ∃ (M : ℕ) (T : Fin (M + 1) → ℝ) (H : Fin M → ℝ),
      T 0 = x 0 ∧ T (Fin.last M) = x (Fin.last n) ∧ Monotone T ∧
      (∀ k : Fin M, H k ∈ Icc (T k.castSucc) (T k.succ)) ∧
      (∀ k : Fin M, T k.succ - T k.castSucc < δ (H k)) ∧
      dist (∑ k : Fin M, (T k.succ - T k.castSucc) • f (H k))
        (∑ i : Fin n, (x i.succ - x i.castSucc) • f (ξ i)) ≤
        ∑ i : Fin n, (x i.succ - x i.castSucc) *
          γ.modulusOfContinuity (x i.succ - x i.castSucc) := by
  induction n with
  | zero =>
    refine ⟨0, ![x 0], Fin.elim0, rfl, rfl,
      fun i j hij ↦ by fin_cases i; fin_cases j; exact le_rfl,
      fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, by simp⟩
  | succ m ih =>
    -- Step 1: Obtain `δ`-fine refinements on `[x 0, x m]` and `[x m, x (m + 1)]`.
    let x' : Fin (m + 1) → ℝ := fun i ↦ x i.castSucc
    have hx'_mono : Monotone x' := fun i j hij ↦ hx_mono (Fin.castSucc_le_castSucc_iff.mpr hij)
    have h0m : x 0 ≤ x (Fin.last m).castSucc := hx_mono (Fin.zero_le _)
    have hml : x (Fin.last m).castSucc ≤ x (Fin.last (m + 1)) := hx_mono (Fin.le_last _)
    let emb : C(Icc (x' 0) (x' (Fin.last m)), Icc (x 0) (x (Fin.last (m + 1)))) :=
      ⟨fun t ↦ ⟨t.1, ⟨t.2.1, t.2.2.trans hml⟩⟩, continuous_subtype_val.subtype_mk _⟩
    let γ' : C(Icc (x' 0) (x' (Fin.last m)), ParametricFuzzyNumber) := γ.comp emb
    have hγ' : ∀ t, γ' t = f t := fun t ↦ hγ (emb t)
    obtain ⟨M₁, T₁, H₁, hT₁0, hT₁m, hm₁, hH₁, hf₁, hdist₁⟩ :=
      ih x' hx'_mono (fun i ↦ ξ i.castSucc) (fun i ↦ hξ i.castSucc) γ' hγ'
    obtain ⟨M₂, T₂, H₂, hT₂0, hT₂m, hm₂, hH₂, hf₂⟩ :=
      exists_gauge_partition hml (fun t _ ↦ hδ t)
    have h12 : T₁ (Fin.last M₁) = T₂ 0 := hT₁m.trans hT₂0.symm
    have hmod_le : ∀ i : Fin m,
        γ'.modulusOfContinuity (x' i.succ - x' i.castSucc) ≤
          γ.modulusOfContinuity (x i.castSucc.succ - x i.castSucc.castSucc) := by
      intro i
      have hlen : 0 ≤ x' i.succ - x' i.castSucc :=
        sub_nonneg.mpr (hx'_mono (Fin.castSucc_le_succ i))
      rw [ContinuousMap.modulusOfContinuity_le_iff hlen (γ.modulusOfContinuity_nonneg _)]
      intro s t hst
      exact γ.dist_le_modulusOfContinuity hlen (by simpa [emb, Subtype.dist_eq] using hst)
    -- Step 2: Bound the Riemann-sum difference on the final subinterval `[x m, x (m + 1)]`.
    have hlast_bound :
        dist (∑ j : Fin M₂, (T₂ j.succ - T₂ j.castSucc) • f (H₂ j))
          ((x (Fin.last m).succ - x (Fin.last m).castSucc) • f (ξ (Fin.last m))) ≤
        (x (Fin.last m).succ - x (Fin.last m).castSucc) *
          γ.modulusOfContinuity (x (Fin.last m).succ - x (Fin.last m).castSucc) := by
      have hteles2 : ∑ j : Fin M₂, (T₂ j.succ - T₂ j.castSucc) =
          x (Fin.last m).succ - x (Fin.last m).castSucc := by
        rw [sum_fin_step_eq, hT₂m, hT₂0]; rfl
      have hsplit : (x (Fin.last m).succ - x (Fin.last m).castSucc) • f (ξ (Fin.last m)) =
          ∑ j : Fin M₂, (T₂ j.succ - T₂ j.castSucc) • f (ξ (Fin.last m)) := by
        rw [← hteles2]
        exact sum_nonneg_smul_const _
          (fun j ↦ sub_nonneg.mpr (hm₂ (Fin.castSucc_le_succ j))) _
      rw [hsplit]
      refine (dist_sum_le _ _).trans ?_
      calc
        ∑ j : Fin M₂, dist ((T₂ j.succ - T₂ j.castSucc) • f (H₂ j))
            ((T₂ j.succ - T₂ j.castSucc) • f (ξ (Fin.last m))) =
          ∑ j : Fin M₂, (T₂ j.succ - T₂ j.castSucc) *
            dist (f (H₂ j)) (f (ξ (Fin.last m))) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [ParametricFuzzyNumber.dist_smul,
            abs_of_nonneg (sub_nonneg.mpr (hm₂ (Fin.castSucc_le_succ j)))]
        _ ≤ ∑ j : Fin M₂, (T₂ j.succ - T₂ j.castSucc) *
            γ.modulusOfContinuity (x (Fin.last m).succ - x (Fin.last m).castSucc) := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
            (sub_nonneg.mpr (hm₂ (Fin.castSucc_le_succ j)))
          have hHj1 : x (Fin.last m).castSucc ≤ H₂ j :=
            hT₂0 ▸ (hm₂ (Fin.zero_le _)).trans (hH₂ j).1
          have hHj2 : H₂ j ≤ x (Fin.last m).succ :=
            hT₂m ▸ (hH₂ j).2.trans (hm₂ (Fin.le_last _))
          have hHj_mem : H₂ j ∈ Icc (x 0) (x (Fin.last (m + 1))) := ⟨h0m.trans hHj1, hHj2⟩
          have hξm_mem : ξ (Fin.last m) ∈ Icc (x 0) (x (Fin.last (m + 1))) :=
            ⟨h0m.trans (hξ (Fin.last m)).1, (hξ (Fin.last m)).2⟩
          rw [← hγ ⟨H₂ j, hHj_mem⟩, ← hγ ⟨ξ (Fin.last m), hξm_mem⟩]
          refine γ.dist_le_modulusOfContinuity
            (sub_nonneg.mpr (hx_mono (Fin.castSucc_le_succ _))) ?_
          rw [Subtype.dist_eq, Real.dist_eq, abs_le]
          exact ⟨by linarith [(hξ (Fin.last m)).2], by linarith [(hξ (Fin.last m)).1]⟩
        _ = (x (Fin.last m).succ - x (Fin.last m).castSucc) *
            γ.modulusOfContinuity (x (Fin.last m).succ - x (Fin.last m).castSucc) := by
          rw [← Finset.sum_mul, hteles2]
    -- Step 3: Concatenate both refinements and combine the bounds.
    let T : Fin (M₁ + M₂ + 1) → ℝ := joinGrid T₁ T₂
    let H : Fin (M₁ + M₂) → ℝ := joinTags H₁ H₂
    have hH_mem : ∀ k : Fin (M₁ + M₂), H k ∈ Icc (T k.castSucc) (T k.succ) := fun k ↦
      Fin.addCases (fun k₁ ↦ joinTags_mem_left H₂ (hH₁ k₁))
        (fun k₂ ↦ joinTags_mem_right H₁ h12 (hH₂ k₂)) k
    have hH_fine : ∀ k : Fin (M₁ + M₂), T k.succ - T k.castSucc < δ (H k) := by
      intro k
      refine Fin.addCases (fun k₁ ↦ ?_) (fun k₂ ↦ ?_) k
      · dsimp [H, T]; rw [joinGrid_step_eq_left, joinTags_left]; exact hf₁ k₁
      · dsimp [H, T]; simp only [Fin.natAdd_castSucc]
        rw [joinGrid_step_eq_right h12, joinTags_right]; exact hf₂ k₂
    have hsum_split : ∑ k : Fin (M₁ + M₂), (T k.succ - T k.castSucc) • f (H k) =
        (∑ j : Fin M₁, (T₁ j.succ - T₁ j.castSucc) • f (H₁ j)) +
        (∑ j : Fin M₂, (T₂ j.succ - T₂ j.castSucc) • f (H₂ j)) := by
      rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [H, T]; rw [joinGrid_step_eq_left, joinTags_left]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [H, T]
        simp only [Fin.natAdd_castSucc]
        rw [joinGrid_step_eq_right h12, joinTags_right]
    refine ⟨M₁ + M₂, T, H, (joinGrid_zero T₁ T₂).trans hT₁0,
      (joinGrid_last h12).trans hT₂m, joinGrid_monotone hm₁ hm₂ h12, hH_mem, hH_fine, ?_⟩
    rw [hsum_split, Fin.sum_univ_castSucc (n := m), Fin.sum_univ_castSucc (n := m)]
    refine (ParametricFuzzyNumber.dist_add_add_le _ _ _ _).trans (add_le_add ?_ hlast_bound)
    exact hdist₁.trans (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hmod_le i) (sub_nonneg.mpr (hx'_mono (Fin.castSucc_le_succ i))))

/-- Bede–Gal partition quadrature error bound (Theorem 4): for a continuous curve
`γ : C(Icc a b, ParametricFuzzyNumber)` whose underlying function `f` is fuzzy
Henstock-integrable to `val`, any partition `a = x_0 ≤ x_1 ≤ ... ≤ x_n = b` with tags
`ξ_i ∈ [x_i, x_{i+1}]` satisfies
`dist val (∑ i, (x_{i+1} - x_i) • f (ξ_i))` is at most
`∑ i, (x_{i+1} - x_i) * γ.modulusOfContinuity (x_{i+1} - x_i)`. -/
theorem HasFuzzyHenstockIntegral.dist_riemannSum_le {f : ℝ → ParametricFuzzyNumber} {a b : ℝ}
    {val : ParametricFuzzyNumber} (hHen : HasFuzzyHenstockIntegral f a b val)
    (γ : C(Icc a b, ParametricFuzzyNumber)) (hγ : ∀ t : Icc a b, γ t = f t)
    {n : ℕ} (x : Fin (n + 1) → ℝ) (ξ : Fin n → ℝ)
    (hx0 : x 0 = a) (hxn : x (Fin.last n) = b) (hx_mono : Monotone x)
    (hξ : ∀ i : Fin n, ξ i ∈ Icc (x i.castSucc) (x i.succ)) :
    dist val (∑ i : Fin n, (x i.succ - x i.castSucc) • f (ξ i)) ≤
      ∑ i : Fin n, (x i.succ - x i.castSucc) *
        γ.modulusOfContinuity (x i.succ - x i.castSucc) := by
  classical
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  -- Step 1: Choose an `ε`-gauge `δ` on `[a, b]` and extend it positively to `ℝ`.
  obtain ⟨δ, hδ_pos, hfine⟩ := hHen ε hε
  let δ' : ℝ → ℝ := fun t ↦ if t ∈ Icc a b then δ t else 1
  have hδ'_pos : ∀ t, 0 < δ' t := fun t ↦ by
    dsimp [δ']; split_ifs with ht
    · exact hδ_pos t ht
    · exact zero_lt_one
  -- Step 2: Refine `(x, ξ)` into a `δ`-fine tagged partition `(T, H)`.
  let emb : C(Icc (x 0) (x (Fin.last n)), Icc a b) :=
    ⟨fun t ↦ ⟨t.1, hx0 ▸ hxn ▸ t.2⟩, continuous_subtype_val.subtype_mk _⟩
  let γx : C(Icc (x 0) (x (Fin.last n)), ParametricFuzzyNumber) := γ.comp emb
  obtain ⟨M, T, H, hT0, hTm, hT_mono, hH_mem, hH_fine, hdist_sub⟩ :=
    exists_concat_gauge_partition hδ'_pos x hx_mono ξ hξ γx (fun t ↦ hγ (emb t))
  have hH_Icc : ∀ k : Fin M, H k ∈ Icc a b := fun k ↦
    ⟨hx0 ▸ hT0 ▸ (hT_mono (Fin.zero_le _)).trans (hH_mem k).1,
     hxn ▸ hTm ▸ (hH_mem k).2.trans (hT_mono (Fin.le_last _))⟩
  have hH_fine' : ∀ k : Fin M, T k.succ - T k.castSucc < δ (H k) := fun k ↦ by
    have h1 := hH_fine k
    dsimp [δ'] at h1
    split_ifs at h1 with hmem
    · exact h1
    · exact absurd (hH_Icc k) hmem
  have hHen_M : dist (∑ k : Fin M, (T k.succ - T k.castSucc) • f (H k)) val < ε :=
    hfine M T H (hT0.trans hx0) (hTm.trans hxn) hT_mono hH_mem hH_fine'
  -- Step 3: Identify the moduli of `γx` and `γ`, and conclude by the triangle inequality.
  have hmod_eq : ∀ i : Fin n,
      γx.modulusOfContinuity (x i.succ - x i.castSucc) =
        γ.modulusOfContinuity (x i.succ - x i.castSucc) := by
    intro i
    have hlen : 0 ≤ x i.succ - x i.castSucc := sub_nonneg.mpr (hx_mono (Fin.castSucc_le_succ i))
    refine le_antisymm ?_ ?_
    · rw [ContinuousMap.modulusOfContinuity_le_iff hlen (γ.modulusOfContinuity_nonneg _)]
      intro s t hst
      exact γ.dist_le_modulusOfContinuity hlen (by simpa [γx, emb, Subtype.dist_eq] using hst)
    · rw [ContinuousMap.modulusOfContinuity_le_iff hlen (γx.modulusOfContinuity_nonneg _)]
      intro s t hst
      let s' : Icc (x 0) (x (Fin.last n)) := ⟨s.1, hx0.symm ▸ hxn.symm ▸ s.2⟩
      let t' : Icc (x 0) (x (Fin.last n)) := ⟨t.1, hx0.symm ▸ hxn.symm ▸ t.2⟩
      have hst' : dist s' t' ≤ x i.succ - x i.castSucc := by
        simpa [s', t', Subtype.dist_eq] using hst
      have h_eq_s : γ s = γx s' := by simp [γx, emb, s']
      have h_eq_t : γ t = γx t' := by simp [γx, emb, t']
      rw [h_eq_s, h_eq_t]
      exact ContinuousMap.dist_le_modulusOfContinuity hlen hst'
  calc
    dist val (∑ i : Fin n, (x i.succ - x i.castSucc) • f (ξ i)) ≤
        dist val (∑ k : Fin M, (T k.succ - T k.castSucc) • f (H k)) +
        dist (∑ k : Fin M, (T k.succ - T k.castSucc) • f (H k))
          (∑ i : Fin n, (x i.succ - x i.castSucc) • f (ξ i)) := dist_triangle _ _ _
    _ ≤ ε + ∑ i : Fin n, (x i.succ - x i.castSucc) *
          γx.modulusOfContinuity (x i.succ - x i.castSucc) :=
        add_le_add (by rw [dist_comm]; exact hHen_M.le) hdist_sub
    _ = ∑ i : Fin n, (x i.succ - x i.castSucc) *
          γ.modulusOfContinuity (x i.succ - x i.castSucc) + ε := by
        simp only [hmod_eq]; ring

/-- Bede–Gal midpoint quadrature error bound (sharp form on 2 subintervals):
`dist val ((b - a) • f ((a + b) / 2)) ≤ (b - a) * γ.modulusOfContinuity ((b - a) / 2)`. -/
theorem HasFuzzyHenstockIntegral.dist_midpoint_le {f : ℝ → ParametricFuzzyNumber} {a b : ℝ}
    {val : ParametricFuzzyNumber} (hab : a ≤ b) (hHen : HasFuzzyHenstockIntegral f a b val)
    (γ : C(Icc a b, ParametricFuzzyNumber)) (hγ : ∀ t : Icc a b, γ t = f t) :
    dist val ((b - a) • f ((a + b) / 2)) ≤
      (b - a) * γ.modulusOfContinuity ((b - a) / 2) := by
  let x : Fin 3 → ℝ := ![a, (a + b) / 2, b]
  let ξ : Fin 2 → ℝ := ![(a + b) / 2, (a + b) / 2]
  have hx_mono : Monotone x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢ <;> linarith
  have hξ : ∀ i : Fin 2, ξ i ∈ Icc (x i.castSucc) (x i.succ) := by
    intro i; fin_cases i <;> simp [x, ξ] <;> linarith
  have h := hHen.dist_riemannSum_le γ hγ x ξ rfl rfl hx_mono hξ
  simp only [Fin.sum_univ_two, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.castSucc_zero, Fin.castSucc_one, x, ξ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
  have hstep : (a + b) / 2 - a = (b - a) / 2 := by ring
  have hstep2 : b - (a + b) / 2 = (b - a) / 2 := by ring
  rw [hstep, hstep2, ← ParametricFuzzyNumber.add_smul_of_nonneg (by linarith) (by linarith)] at h
  have hhalf : (b - a) / 2 + (b - a) / 2 = b - a := by ring
  rw [hhalf] at h
  linarith

/-- Bede–Gal trapezoidal quadrature error bound (sharp form on 2 subintervals):
`dist val (((b - a) / 2) • (f a + f b)) ≤ (b - a) * γ.modulusOfContinuity ((b - a) / 2)`. -/
theorem HasFuzzyHenstockIntegral.dist_trapezoidal_le {f : ℝ → ParametricFuzzyNumber} {a b : ℝ}
    {val : ParametricFuzzyNumber} (hab : a ≤ b) (hHen : HasFuzzyHenstockIntegral f a b val)
    (γ : C(Icc a b, ParametricFuzzyNumber)) (hγ : ∀ t : Icc a b, γ t = f t) :
    dist val (((b - a) / 2) • (f a + f b)) ≤
      (b - a) * γ.modulusOfContinuity ((b - a) / 2) := by
  let x : Fin 3 → ℝ := ![a, (a + b) / 2, b]
  let ξ : Fin 2 → ℝ := ![a, b]
  have hx_mono : Monotone x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢ <;> linarith
  have hξ : ∀ i : Fin 2, ξ i ∈ Icc (x i.castSucc) (x i.succ) := by
    intro i; fin_cases i <;> simp [x, ξ] <;> linarith
  have h := hHen.dist_riemannSum_le γ hγ x ξ rfl rfl hx_mono hξ
  simp only [Fin.sum_univ_two, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.castSucc_zero, Fin.castSucc_one, x, ξ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
  have hstep : (a + b) / 2 - a = (b - a) / 2 := by ring
  have hstep2 : b - (a + b) / 2 = (b - a) / 2 := by ring
  rw [hstep, hstep2, ← ParametricFuzzyNumber.smul_add] at h
  linarith

/-- Bede–Gal Simpson quadrature error bound (Corollary 1(3)):
`dist val (((b - a) / 6) • (f a + 4 • f ((a + b) / 2) + f b))` is at most
`2 * (b - a) * γ.modulusOfContinuity ((b - a) / 6)`. -/
theorem HasFuzzyHenstockIntegral.dist_simpson_le {f : ℝ → ParametricFuzzyNumber} {a b : ℝ}
    {val : ParametricFuzzyNumber} (hab : a ≤ b) (hHen : HasFuzzyHenstockIntegral f a b val)
    (γ : C(Icc a b, ParametricFuzzyNumber)) (hγ : ∀ t : Icc a b, γ t = f t) :
    dist val (((b - a) / 6) • (f a + 4 • f ((a + b) / 2) + f b)) ≤
      2 * (b - a) * γ.modulusOfContinuity ((b - a) / 6) := by
  let h6 : ℝ := (b - a) / 6
  let mid : ℝ := (a + b) / 2
  let x : Fin 5 → ℝ
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => a + h6
    | ⟨2, _⟩ => mid
    | ⟨3, _⟩ => b - h6
    | ⟨4, _⟩ => b
  let ξ : Fin 4 → ℝ
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => mid
    | ⟨2, _⟩ => mid
    | ⟨3, _⟩ => b
  have hh6 : 0 ≤ h6 := div_nonneg (sub_nonneg.mpr hab) (by norm_num)
  have h12 : a + h6 ≤ mid := by
    have : mid - (a + h6) = 2 * h6 := by dsimp [mid, h6]; ring
    linarith
  have h23 : mid ≤ b - h6 := by
    have : (b - h6) - mid = 2 * h6 := by dsimp [mid, h6]; ring
    linarith
  have hx_mono : Monotone x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> dsimp [x] <;> linarith
  have hξ : ∀ i : Fin 4, ξ i ∈ Icc (x i.castSucc) (x i.succ) := by
    intro i
    fin_cases i <;> exact ⟨by dsimp [x, ξ]; linarith, by dsimp [x, ξ]; linarith⟩
  -- Step 1: Apply the partition quadrature bound to the 4-subinterval Simpson grid.
  have h := hHen.dist_riemannSum_le γ hγ x ξ rfl rfl hx_mono hξ
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at h
  change dist val
      ((a + h6 - a) • f a + (mid - (a + h6)) • f mid +
        (b - h6 - mid) • f mid + (b - (b - h6)) • f b) ≤
    (a + h6 - a) * γ.modulusOfContinuity (a + h6 - a) +
      (mid - (a + h6)) * γ.modulusOfContinuity (mid - (a + h6)) +
      (b - h6 - mid) * γ.modulusOfContinuity (b - h6 - mid) +
      (b - (b - h6)) * γ.modulusOfContinuity (b - (b - h6)) at h
  have hs0 : a + h6 - a = h6 := by ring
  have hs1 : mid - (a + h6) = 2 * h6 := by dsimp [mid, h6]; ring
  have hs2 : b - h6 - mid = 2 * h6 := by dsimp [mid, h6]; ring
  have hs3 : b - (b - h6) = h6 := by ring
  rw [hs0, hs1, hs2, hs3] at h
  have hsum_simp : h6 • f a + (2 * h6) • f mid + (2 * h6) • f mid + h6 • f b =
      h6 • (f a + 4 • f mid + f b) := by
    have h4 : (4 : ℕ) • f mid = f mid + f mid + f mid + f mid := by
      simp [succ_nsmul, add_assoc]
    have h2 : (2 * h6) • f mid = h6 • f mid + h6 • f mid := by
      rw [two_mul, ParametricFuzzyNumber.add_smul_of_nonneg hh6 hh6]
    rw [h4, h2]
    simp only [ParametricFuzzyNumber.smul_add, add_assoc]
  rw [hsum_simp] at h
  -- Step 2: Bound `ω(γ, 2 * h6) ≤ 2 * ω(γ, h6)` via `modulusOfContinuity_nsmul_le`.
  have hmod2 : γ.modulusOfContinuity (2 * h6) ≤ 2 * γ.modulusOfContinuity h6 := by
    simpa using γ.modulusOfContinuity_nsmul_le hab 2 hh6
  have hmod_nonneg : 0 ≤ γ.modulusOfContinuity h6 := γ.modulusOfContinuity_nonneg h6
  calc
    dist val (((b - a) / 6) • (f a + 4 • f ((a + b) / 2) + f b)) ≤
        h6 * γ.modulusOfContinuity h6 + 2 * h6 * γ.modulusOfContinuity (2 * h6) +
        2 * h6 * γ.modulusOfContinuity (2 * h6) + h6 * γ.modulusOfContinuity h6 := h
    _ ≤ h6 * γ.modulusOfContinuity h6 + 2 * h6 * (2 * γ.modulusOfContinuity h6) +
        2 * h6 * (2 * γ.modulusOfContinuity h6) + h6 * γ.modulusOfContinuity h6 := by
      gcongr
    _ = 10 * h6 * γ.modulusOfContinuity h6 := by ring
    _ ≤ 12 * h6 * γ.modulusOfContinuity h6 := by nlinarith
    _ = 2 * (b - a) * γ.modulusOfContinuity ((b - a) / 6) := by dsimp [h6]; ring

end FuzzyHenstockAndQuadrature

end FuzzySet
