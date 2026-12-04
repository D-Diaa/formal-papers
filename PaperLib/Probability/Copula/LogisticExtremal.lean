module

public import PaperLib.Probability.Copula.DiagonalTail
public import PaperLib.Probability.Copula.Archimedean.StrictLaplace

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Symmetric Logistic Extremal (Gumbel–Hougaard) Copulas

This module constructs the symmetric logistic bivariate extreme-value copula family (Gumbel–Hougaard
copulas) `Copula.symmLogistic γ hγ` for `γ ∈ (0, 1)` via the strict Laplace-type generator
`gumbelLaplaceGen γ s = exp(-s ^ γ)` and the logistic Pickands tail-dependence functional
`logisticPickands γ x y = (x ^ (-1 / γ) + y ^ (-1 / γ)) ^ γ`.

## Main declarations

* `ProbabilityTheory.logisticPickands`, `ProbabilityTheory.logisticPickands_pos`,
  `ProbabilityTheory.logisticPickands_mul`, `ProbabilityTheory.logisticPickands_comm`,
  `ProbabilityTheory.max_inv_le_logisticPickands`,
  `ProbabilityTheory.logisticPickands_le_add_inv`: the logistic Pickands exponent functional,
  positivity, homogeneity of order `-1`, symmetry, and sharp Fréchet–independence bounds.
* `ProbabilityTheory.gumbelLaplaceGen`,
  `ProbabilityTheory.isStrictLaplaceGenerator_gumbelLaplaceGen`,
  `ProbabilityTheory.isStrictLaplaceGenerator_gumbelLaplaceGen_iff`,
  `ProbabilityTheory.not_isStrictLaplaceGenerator_gumbelLaplaceGen_of_one_lt`,
  `ProbabilityTheory.strictLaplaceInv_gumbelLaplaceGen`: the Gumbel–Hougaard Laplace-type
  generator, sharp characterization on `(0, 1]`, convexity counterexample for `γ > 1`, and
  closed-form inverse `(-log u) ^ (1 / γ)` on `(0, 1]`.
* `ProbabilityTheory.Copula.symmLogistic`, `ProbabilityTheory.Copula.symmLogistic_apply_of_pos`,
  `ProbabilityTheory.Copula.symmLogistic_frechet`, `ProbabilityTheory.Copula.swap_symmLogistic`,
  `ProbabilityTheory.Copula.symmLogistic_maxStable`,
  `ProbabilityTheory.Copula.symmLogistic_diagSection`,
  `ProbabilityTheory.Copula.indep_lt_symmLogistic`,
  `ProbabilityTheory.Copula.symmLogistic_lt_frechetUpper`,
  `ProbabilityTheory.Copula.symmLogistic_strictAnti`,
  `ProbabilityTheory.Copula.tendsto_symmLogistic_nhdsLT_one`,
  `ProbabilityTheory.Copula.tendsto_symmLogistic_nhdsGT_zero`: bundled Gumbel–Hougaard copula
  family, interior and unit-Fréchet representations, symmetry, max-stability, diagonal section
  `u ^ (2 ^ γ)`, strict concordance ordering, and boundary limits toward `indep` and `frechetUpper`.
* `ProbabilityTheory.symmLogistic_tailDep_mem_Ioo`,
  `ProbabilityTheory.Copula.hasUpperTailDep_symmLogistic`,
  `ProbabilityTheory.Copula.hasLowerTailDep_symmLogistic`,
  `ProbabilityTheory.Copula.hasLowerTailDep_survival_symmLogistic`,
  `ProbabilityTheory.Copula.hasUpperTailDep_survival_symmLogistic`,
  `ProbabilityTheory.exists_symmLogistic_hasUpperTailDep`,
  `ProbabilityTheory.exists_symmLogistic_hasUpperTailDep_eq`: upper tail dependence
  `2 - 2 ^ γ ∈ (0, 1)` and lower tail independence `0`, survival duality, realization of all
  `(0, 1)` upper tail-dependence coefficients, and parameter-sharpness witnesses.
-/

public section

noncomputable section

open Filter Function ProbabilityTheory Set Topology

namespace ProbabilityTheory

/-! ### 1. Logistic Pickands Tail-Dependence Functional -/

/-- The **symmetric logistic extremal exponent** (Fréchet tail-dependence functional)
`L_γ(x, y) = (x ^ (-1 / γ) + y ^ (-1 / γ)) ^ γ`. -/
def logisticPickands (γ x y : ℝ) : ℝ := (x ^ (-1 / γ) + y ^ (-1 / γ)) ^ γ

/-- Definitional unfolding of `logisticPickands`. -/
theorem logisticPickands_def (γ : ℝ) :
    logisticPickands γ = fun x y ↦ (x ^ (-1 / γ) + y ^ (-1 / γ)) ^ γ := (rfl)

/-- Pointwise evaluation of `logisticPickands`. -/
@[simp, grind =] theorem logisticPickands_apply (γ x y : ℝ) :
    logisticPickands γ x y = (x ^ (-1 / γ) + y ^ (-1 / γ)) ^ γ := (rfl)

/-- Positivity `0 < logisticPickands γ x y` for all `x, y > 0`. -/
theorem logisticPickands_pos {γ x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < logisticPickands γ x y := by
  rw [logisticPickands_apply]
  exact Real.rpow_pos_of_pos
    (add_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _)) _

/-- Coordinate symmetry `logisticPickands γ x y = logisticPickands γ y x`. -/
theorem logisticPickands_comm (γ x y : ℝ) :
    logisticPickands γ x y = logisticPickands γ y x := by
  simp only [logisticPickands_apply, add_comm]

/-- Homogeneity of order `-1` of `logisticPickands`:
`logisticPickands γ (a * x) (a * y) = a⁻¹ * logisticPickands γ x y` for `γ ≠ 0` and
`a, x, y > 0`. -/
theorem logisticPickands_mul {γ a x y : ℝ} (hγ : γ ≠ 0) (ha : 0 < a) (hx : 0 < x) (hy : 0 < y) :
    logisticPickands γ (a * x) (a * y) = a⁻¹ * logisticPickands γ x y := by
  rw [logisticPickands_apply, logisticPickands_apply,
    Real.mul_rpow ha.le hx.le, Real.mul_rpow ha.le hy.le, ← mul_add,
    Real.mul_rpow (Real.rpow_nonneg ha.le _)
      (add_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hy.le _)),
    ← Real.rpow_mul ha.le, show (-1 / γ) * γ = -1 by field_simp [hγ], Real.rpow_neg_one]

/-- Diagonal evaluation `logisticPickands γ x x = 2 ^ γ * x⁻¹` for `γ ≠ 0` and `x > 0`. -/
theorem logisticPickands_diag {γ x : ℝ} (hγ : γ ≠ 0) (hx : 0 < x) :
    logisticPickands γ x x = (2 : ℝ) ^ γ * x⁻¹ := by
  rw [logisticPickands_apply, ← two_mul, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hx.le _),
    ← Real.rpow_mul hx.le, show (-1 / γ) * γ = -1 by field_simp [hγ], Real.rpow_neg_one]

/-- Independence boundary evaluation `logisticPickands 1 x y = x⁻¹ + y⁻¹`. -/
theorem logisticPickands_one (x y : ℝ) :
    logisticPickands 1 x y = x⁻¹ + y⁻¹ := by
  rw [logisticPickands_apply, show (-1 / (1 : ℝ)) = -1 by norm_num,
    Real.rpow_one, Real.rpow_neg_one, Real.rpow_neg_one]

/-- Fréchet–Hoeffding lower bound on `logisticPickands`:
`max x⁻¹ y⁻¹ ≤ logisticPickands γ x y` for `γ > 0` and `x, y > 0`. -/
theorem max_inv_le_logisticPickands {γ x y : ℝ} (hγ : 0 < γ) (hx : 0 < x) (hy : 0 < y) :
    max x⁻¹ y⁻¹ ≤ logisticPickands γ x y := by
  rw [logisticPickands_apply]
  have hpow {z : ℝ} (hz : 0 < z) :
      z⁻¹ ≤ (x ^ (-1 / γ) + y ^ (-1 / γ)) ^ γ ↔
        (z ^ (-1 / γ)) ^ γ ≤ (x ^ (-1 / γ) + y ^ (-1 / γ)) ^ γ := by
    rw [← Real.rpow_mul hz.le, show (-1 / γ) * γ = -1 by field_simp [hγ.ne'], Real.rpow_neg_one]
  refine max_le ?_ ?_
  · rw [hpow hx]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hx.le _)
      (le_add_of_nonneg_right (Real.rpow_nonneg hy.le _)) hγ.le
  · rw [hpow hy]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hy.le _)
      (le_add_of_nonneg_left (Real.rpow_nonneg hx.le _)) hγ.le

/-- Independence upper bound on `logisticPickands`:
`logisticPickands γ x y ≤ x⁻¹ + y⁻¹` for `γ ∈ Set.Ioo 0 1` and `x, y > 0`. -/
theorem logisticPickands_le_add_inv {γ x y : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (hx : 0 < x) (hy : 0 < y) :
    logisticPickands γ x y ≤ x⁻¹ + y⁻¹ := by
  rw [logisticPickands_apply]
  let c : ℝ := x⁻¹ + y⁻¹
  have hc : 0 < c := add_pos (inv_pos.mpr hx) (inv_pos.mpr hy)
  have hp_ge : 1 ≤ 1 / γ := (one_le_div hγ.1).mpr hγ.2.le
  have hterm {z : ℝ} (hz : 0 < z) (hz_le : z⁻¹ ≤ c) :
      z ^ (-1 / γ) / c ^ (1 / γ) ≤ z⁻¹ / c := by
    have hq_pos : 0 < z⁻¹ / c := div_pos (inv_pos.mpr hz) hc
    have hq_le : z⁻¹ / c ≤ 1 := (div_le_one hc).mpr hz_le
    have hpow := Real.rpow_le_rpow_of_exponent_ge hq_pos hq_le hp_ge
    rw [Real.rpow_one, Real.div_rpow (inv_pos.mpr hz).le hc.le,
      ← Real.rpow_neg_one z, ← Real.rpow_mul hz.le, Real.rpow_neg_one,
      show (-1 : ℝ) * (1 / γ) = -1 / γ by ring] at hpow
    exact hpow
  have hsum_div :
      x ^ (-1 / γ) / c ^ (1 / γ) + y ^ (-1 / γ) / c ^ (1 / γ) ≤ x⁻¹ / c + y⁻¹ / c :=
    add_le_add (hterm hx (le_add_of_nonneg_right (inv_pos.mpr hy).le))
      (hterm hy (le_add_of_nonneg_left (inv_pos.mpr hx).le))
  rw [← add_div, ← add_div, div_self hc.ne'] at hsum_div
  have hc_pow_pos : 0 < c ^ (1 / γ) := Real.rpow_pos_of_pos hc _
  have hsum_le : x ^ (-1 / γ) + y ^ (-1 / γ) ≤ c ^ (1 / γ) :=
    (div_le_one hc_pow_pos).mp hsum_div
  have hrpow := Real.rpow_le_rpow
    (add_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hy.le _)) hsum_le hγ.1.le
  rwa [← Real.rpow_mul hc.le, one_div_mul_cancel hγ.1.ne', Real.rpow_one] at hrpow

/-! ### 2. Gumbel–Hougaard Laplace-Type Generator and Sharp Characterization -/

/-- The **Gumbel–Hougaard strict Laplace generator** `ψ_{GH,γ}(s) = exp(-s ^ γ)`. -/
def gumbelLaplaceGen (γ s : ℝ) : ℝ := Real.exp (-s ^ γ)

/-- Definitional unfolding of `gumbelLaplaceGen`. -/
theorem gumbelLaplaceGen_def (γ : ℝ) :
    gumbelLaplaceGen γ = fun s ↦ Real.exp (-s ^ γ) := (rfl)

/-- Pointwise evaluation of `gumbelLaplaceGen`. -/
@[simp, grind =] theorem gumbelLaplaceGen_apply (γ s : ℝ) :
    gumbelLaplaceGen γ s = Real.exp (-s ^ γ) := (rfl)

/-- For every `γ ∈ Set.Ioc 0 1`, `gumbelLaplaceGen γ` is a strict Laplace-type generator on
`[0, ∞)`. -/
theorem isStrictLaplaceGenerator_gumbelLaplaceGen_of_mem_Ioc {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 1) :
    IsStrictLaplaceGenerator (gumbelLaplaceGen γ) := by
  rw [isStrictLaplaceGenerator_iff]
  refine ⟨by simp [gumbelLaplaceGen_apply, Real.zero_rpow hγ.1.ne'], ?_, ?_, ?_, ?_⟩
  · rw [gumbelLaplaceGen_def]
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_rpow_atTop hγ.1))
  · rw [gumbelLaplaceGen_def]
    exact Real.continuous_exp.comp_continuousOn
      (ContinuousOn.neg (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hγ.1.le))
  · intro s₁ hs₁ s₂ _ hlt
    simp only [gumbelLaplaceGen_apply]
    exact Real.exp_lt_exp.mpr (neg_lt_neg (Real.rpow_lt_rpow hs₁ hlt hγ.1))
  · refine ⟨convex_Ici 0, fun s₁ hs₁ s₂ hs₂ a b ha hb hab ↦ ?_⟩
    simp only [gumbelLaplaceGen_apply, smul_eq_mul]
    have hconc := (Real.concaveOn_rpow hγ.1.le hγ.2).2 hs₁ hs₂ ha hb hab
    simp only [smul_eq_mul] at hconc
    have hexp_le : -((a * s₁ + b * s₂) ^ γ) ≤ a * (-s₁ ^ γ) + b * (-s₂ ^ γ) := by linarith
    have hconv_exp := convexOn_exp.2 (mem_univ (-s₁ ^ γ)) (mem_univ (-s₂ ^ γ)) ha hb hab
    simp only [smul_eq_mul] at hconv_exp
    exact (Real.exp_le_exp.mpr hexp_le).trans hconv_exp

/-- For every `γ ∈ Set.Ioo 0 1`, `gumbelLaplaceGen γ` is a strict Laplace-type generator on
`[0, ∞)`. -/
theorem isStrictLaplaceGenerator_gumbelLaplaceGen {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    IsStrictLaplaceGenerator (gumbelLaplaceGen γ) :=
  isStrictLaplaceGenerator_gumbelLaplaceGen_of_mem_Ioc ⟨hγ.1, hγ.2.le⟩

/-- Parameter-sharpness counterexample: for every `γ > 1`, `gumbelLaplaceGen γ` fails convexity
near `0` and therefore is not a strict Laplace-type generator on `[0, ∞)`. -/
theorem not_isStrictLaplaceGenerator_gumbelLaplaceGen_of_one_lt {γ : ℝ} (hγ : 1 < γ) :
    ¬ IsStrictLaplaceGenerator (gumbelLaplaceGen γ) := fun hgen ↦ by
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  let s : ℝ := (1 / 2 : ℝ) ^ (1 / (γ - 1))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (by norm_num) _
  have hs_lt_one : s < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (one_div_pos.mpr hγ1)
  have hs_pow : s ^ γ = s * (1 / 2) := by
    calc s ^ γ = s ^ (1 + (γ - 1)) := by ring_nf
      _ = s ^ (1 : ℝ) * s ^ (γ - 1) := Real.rpow_add hs_pos 1 (γ - 1)
      _ = s * (((1 / 2 : ℝ) ^ (1 / (γ - 1))) ^ (γ - 1)) := by rw [Real.rpow_one]
      _ = s * (1 / 2) := by
        rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hγ1.ne', Real.rpow_one]
  have hlow : 1 - s * (1 / 2) ≤ gumbelLaplaceGen γ s := by
    rw [gumbelLaplaceGen_apply, hs_pow]
    linarith [Real.add_one_le_exp (-(s * (1 / 2)))]
  have hconv := hgen.convexOn.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (zero_le_one : (1 : ℝ) ∈ Set.Ici 0)
    (sub_nonneg.mpr hs_lt_one.le) hs_pos.le (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, hgen.map_zero] at hconv
  simp only [gumbelLaplaceGen_apply, Real.one_rpow] at hconv
  have hexp1 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hexp_neg1 : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) hexp1
  have hmul : s * Real.exp (-1) < s * (1 / 2) := mul_lt_mul_of_pos_left hexp_neg1 hs_pos
  change 1 - s * (1 / 2) ≤ Real.exp (-s ^ γ) at hlow
  linarith

/-- For every `γ ≤ 0`, `gumbelLaplaceGen γ` is not a strict Laplace-type generator on `[0, ∞)`. -/
theorem not_isStrictLaplaceGenerator_gumbelLaplaceGen_of_nonpos {γ : ℝ} (hγ : γ ≤ 0) :
    ¬ IsStrictLaplaceGenerator (gumbelLaplaceGen γ) := fun hgen ↦ by
  rcases eq_or_lt_of_le hγ with rfl | hneg
  · have h0 := hgen.map_zero
    rw [gumbelLaplaceGen_apply, Real.rpow_zero] at h0
    have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  · have hanti := hgen.strictAntiOn (by norm_num : (1 : ℝ) ∈ Set.Ici 0)
      (by norm_num : (2 : ℝ) ∈ Set.Ici 0) (by norm_num)
    rw [gumbelLaplaceGen_apply, gumbelLaplaceGen_apply, Real.exp_lt_exp, neg_lt_neg_iff] at hanti
    have hlt :=
      Real.rpow_lt_rpow_of_neg (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2) hneg
    linarith

/-- **Sharp parameter characterization of the Gumbel–Hougaard Laplace generator**:
`IsStrictLaplaceGenerator (gumbelLaplaceGen γ)` holds if and only if `γ ∈ Set.Ioc 0 1`. -/
theorem isStrictLaplaceGenerator_gumbelLaplaceGen_iff {γ : ℝ} :
    IsStrictLaplaceGenerator (gumbelLaplaceGen γ) ↔ γ ∈ Set.Ioc 0 1 := by
  refine ⟨fun hgen ↦ ?_, isStrictLaplaceGenerator_gumbelLaplaceGen_of_mem_Ioc⟩
  by_contra hmem
  rw [Set.mem_Ioc] at hmem
  push Not at hmem
  rcases le_or_gt γ 0 with hle | hpos
  · exact not_isStrictLaplaceGenerator_gumbelLaplaceGen_of_nonpos hle hgen
  · exact not_isStrictLaplaceGenerator_gumbelLaplaceGen_of_one_lt (hmem hpos) hgen

/-- Explicit closed-form inverse `ψ_{GH,γ}^{-1}(u) = (-log u) ^ (1 / γ)` on `(0, 1]`. -/
@[simp, grind =] theorem strictLaplaceInv_gumbelLaplaceGen {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1)
    {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    strictLaplaceInv (gumbelLaplaceGen γ) u = (-Real.log u) ^ (1 / γ) := by
  have hlog_nn : 0 ≤ -Real.log u := neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2)
  have hs_nn : 0 ≤ (-Real.log u) ^ (1 / γ) := Real.rpow_nonneg hlog_nn _
  have heval : gumbelLaplaceGen γ ((-Real.log u) ^ (1 / γ)) = u := by
    rw [gumbelLaplaceGen_apply, ← Real.rpow_mul hlog_nn, one_div_mul_cancel hγ.1.ne',
      Real.rpow_one, neg_neg, Real.exp_log hu.1]
  conv_lhs => rw [← heval]
  exact strictLaplaceInv_apply_self (isStrictLaplaceGenerator_gumbelLaplaceGen hγ) hs_nn

/-! ### 3. Symmetric Logistic Extremal (Gumbel–Hougaard) Copula Family -/

namespace Copula

/-- The **symmetric logistic extremal (Gumbel–Hougaard) copula** `C_{GH,γ}` for
`γ ∈ Set.Ioo 0 1`. -/
def symmLogistic (γ : ℝ) (hγ : γ ∈ Set.Ioo 0 1) : Copula :=
  ofStrictLaplace (gumbelLaplaceGen γ) (isStrictLaplaceGenerator_gumbelLaplaceGen hγ)

/-- Definitional unfolding of `Copula.symmLogistic`. -/
theorem symmLogistic_def (γ : ℝ) (hγ : γ ∈ Set.Ioo 0 1) :
    symmLogistic γ hγ =
      ofStrictLaplace (gumbelLaplaceGen γ) (isStrictLaplaceGenerator_gumbelLaplaceGen hγ) := (rfl)

/-- Explicit closed-form evaluation of `Copula.symmLogistic γ hγ` on `(0, 1] × (0, 1]`:
`C_{GH,γ}(u, v) = exp(-((-log u) ^ (1 / γ) + (-log v) ^ (1 / γ)) ^ γ)`. -/
@[simp, grind =] theorem symmLogistic_apply_of_pos {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1)
    {u v : unitInterval} (hu : 0 < (u : ℝ)) (hv : 0 < (v : ℝ)) :
    symmLogistic γ hγ u v =
      Real.exp (-((-Real.log (u : ℝ)) ^ (1 / γ) + (-Real.log (v : ℝ)) ^ (1 / γ)) ^ γ) := by
  rw [symmLogistic_def, ofStrictLaplace_apply_of_pos
      (isStrictLaplaceGenerator_gumbelLaplaceGen hγ) hu hv,
    strictLaplaceInv_gumbelLaplaceGen hγ ⟨hu, u.2.2⟩,
    strictLaplaceInv_gumbelLaplaceGen hγ ⟨hv, v.2.2⟩,
    gumbelLaplaceGen_apply]

/-- Unit-Fréchet representation of the symmetric logistic extremal copula:
`C_{GH,γ}(exp(-1 / x), exp(-1 / y)) = exp(-logisticPickands γ x y)` for `x, y > 0`. -/
theorem symmLogistic_frechet {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    symmLogistic γ hγ
      ⟨Real.exp (-1 / x), (Real.exp_pos _).le,
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) hx.le)⟩
      ⟨Real.exp (-1 / y), (Real.exp_pos _).le,
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) hy.le)⟩ =
      Real.exp (-logisticPickands γ x y) := by
  rw [symmLogistic_apply_of_pos hγ (Real.exp_pos _) (Real.exp_pos _),
    Real.log_exp, Real.log_exp, logisticPickands_apply]
  have hterm {z : ℝ} (hz : 0 < z) : (-(-1 / z)) ^ (1 / γ) = z ^ (-1 / γ) := by
    rw [neg_div, neg_neg, one_div, ← Real.rpow_neg_one z, ← Real.rpow_mul hz.le,
      neg_one_mul, neg_div]
  rw [hterm hx, hterm hy]

/-- Every symmetric logistic extremal copula is symmetric (`(symmLogistic γ hγ).swap = ...`). -/
@[simp] theorem swap_symmLogistic (γ : ℝ) (hγ : γ ∈ Set.Ioo 0 1) :
    (symmLogistic γ hγ).swap = symmLogistic γ hγ :=
  swap_ofStrictLaplace _ _

/-- **Max-stability (extreme-value property)** of the symmetric logistic copula:
`C_{GH,γ}(u ^ t, v ^ t) = (C_{GH,γ}(u, v)) ^ t` for all `t > 0` and `u, v ∈ unitInterval`. -/
theorem symmLogistic_maxStable {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) {t : ℝ} (ht : 0 < t)
    (u v : unitInterval) :
    symmLogistic γ hγ
      ⟨(u : ℝ) ^ t, Real.rpow_nonneg (unitInterval.nonneg u) t,
        Real.rpow_le_one (unitInterval.nonneg u) (unitInterval.le_one u) ht.le⟩
      ⟨(v : ℝ) ^ t, Real.rpow_nonneg (unitInterval.nonneg v) t,
        Real.rpow_le_one (unitInterval.nonneg v) (unitInterval.le_one v) ht.le⟩ =
      (symmLogistic γ hγ u v) ^ t := by
  rcases eq_or_lt_of_le (unitInterval.nonneg u) with hu0 | hu
  · have h0 : (⟨(u : ℝ) ^ t, Real.rpow_nonneg (unitInterval.nonneg u) t,
        Real.rpow_le_one (unitInterval.nonneg u) (unitInterval.le_one u) ht.le⟩ :
        unitInterval) = 0 := Subtype.ext (by simp [← hu0, Real.zero_rpow ht.ne'])
    have hu_eq : u = 0 := Subtype.ext hu0.symm
    rw [h0, zero_left, hu_eq, zero_left, Real.zero_rpow ht.ne']
  rcases eq_or_lt_of_le (unitInterval.nonneg v) with hv0 | hv
  · have h0 : (⟨(v : ℝ) ^ t, Real.rpow_nonneg (unitInterval.nonneg v) t,
        Real.rpow_le_one (unitInterval.nonneg v) (unitInterval.le_one v) ht.le⟩ :
        unitInterval) = 0 := Subtype.ext (by simp [← hv0, Real.zero_rpow ht.ne'])
    have hv_eq : v = 0 := Subtype.ext hv0.symm
    rw [h0, zero_right, hv_eq, zero_right, Real.zero_rpow ht.ne']
  rw [symmLogistic_apply_of_pos hγ (Real.rpow_pos_of_pos hu t) (Real.rpow_pos_of_pos hv t),
    symmLogistic_apply_of_pos hγ hu hv, ← Real.exp_mul]
  congr 1
  have hterm {w : unitInterval} (hw : 0 < (w : ℝ)) :
      (-Real.log ((w : ℝ) ^ t)) ^ (1 / γ) = t ^ (1 / γ) * (-Real.log (w : ℝ)) ^ (1 / γ) := by
    rw [Real.log_rpow hw, show -(t * Real.log (w : ℝ)) = t * (-Real.log (w : ℝ)) by ring,
      Real.mul_rpow ht.le (neg_nonneg.mpr (Real.log_nonpos hw.le w.2.2))]
  rw [hterm hu, hterm hv, ← mul_add,
    Real.mul_rpow (Real.rpow_nonneg ht.le _)
      (add_nonneg (Real.rpow_nonneg (neg_nonneg.mpr (Real.log_nonpos hu.le u.2.2)) _)
        (Real.rpow_nonneg (neg_nonneg.mpr (Real.log_nonpos hv.le v.2.2)) _)),
    ← Real.rpow_mul ht.le, one_div_mul_cancel hγ.1.ne', Real.rpow_one]
  ring

/-- Diagonal pointwise evaluation of the symmetric logistic extremal copula:
`symmLogistic γ hγ u u = u ^ (2 ^ γ)` for every `u ∈ unitInterval`. -/
@[simp] theorem symmLogistic_diag (γ : ℝ) (hγ : γ ∈ Set.Ioo 0 1) (u : unitInterval) :
    symmLogistic γ hγ u u = (u : ℝ) ^ ((2 : ℝ) ^ γ) := by
  rcases eq_or_lt_of_le (unitInterval.nonneg u) with hu0 | hu
  · have hu_eq : u = 0 := Subtype.ext hu0.symm; subst hu_eq
    rw [zero_left, Icc.coe_zero, Real.zero_rpow (Real.rpow_pos_of_pos two_pos γ).ne']
  have hlog_nn : 0 ≤ -Real.log (u : ℝ) := neg_nonneg.mpr (Real.log_nonpos hu.le u.2.2)
  rw [symmLogistic_apply_of_pos hγ hu hu, ← two_mul,
    Real.mul_rpow (by norm_num) (Real.rpow_nonneg hlog_nn _),
    ← Real.rpow_mul hlog_nn, one_div_mul_cancel hγ.1.ne', Real.rpow_one,
    Real.rpow_def_of_pos hu]
  congr 1; ring

/-- Exact diagonal section of the symmetric logistic extremal copula:
`(symmLogistic γ hγ).diagSection u = u ^ (2 ^ γ)` for every `u ∈ unitInterval`. -/
theorem symmLogistic_diagSection (γ : ℝ) (hγ : γ ∈ Set.Ioo 0 1) (u : unitInterval) :
    (symmLogistic γ hγ).diagSection u = (u : ℝ) ^ ((2 : ℝ) ^ γ) := by
  rw [diagSection_apply, symmLogistic_diag]

/-- Blomqvist's medial correlation coefficient of `Copula.symmLogistic γ hγ` equals
`4 * (1 / 2) ^ (2 ^ γ) - 1`. -/
@[simp] theorem blomqvistBeta_symmLogistic (γ : ℝ) (hγ : γ ∈ Set.Ioo 0 1) :
    (symmLogistic γ hγ).blomqvistBeta = 4 * (1 / 2 : ℝ) ^ ((2 : ℝ) ^ γ) - 1 := by
  rw [blomqvistBeta_eq_diagSection, symmLogistic_diagSection]

/-- Strict positive quadrant dependence of the symmetric logistic extremal copula:
`indep < symmLogistic γ hγ` for every `γ ∈ Set.Ioo 0 1`. -/
theorem indep_lt_symmLogistic {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) : indep < symmLogistic γ hγ := by
  have hle : indep ≤ symmLogistic γ hγ := by
    rw [← ofStrictLaplace_expLaplaceGen, symmLogistic]
    refine ofStrictLaplace_le_of_subadditive (isStrictLaplaceGenerator_gumbelLaplaceGen hγ)
      isStrictLaplaceGenerator_expLaplaceGen fun s t hs ht ↦ ?_
    have hω_eq : ∀ x ≥ 0,
        strictLaplaceInv expLaplaceGen (gumbelLaplaceGen γ x) = x ^ γ := fun x hx ↦ by
      rw [gumbelLaplaceGen_apply, ← expLaplaceGen_apply]
      exact strictLaplaceInv_apply_self isStrictLaplaceGenerator_expLaplaceGen
        (Real.rpow_nonneg hx γ)
    have hconc : ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ ↦ x ^ γ) :=
      Real.concaveOn_rpow hγ.1.le hγ.2.le
    rw [hω_eq (s + t) (add_nonneg hs ht), hω_eq s hs, hω_eq t ht]
    exact subadditive_Ici_of_concaveOn hconc (Real.zero_rpow hγ.1.ne') hs ht
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hval := congrArg (fun C : Copula ↦ C.diagSection half) heq
  rw [diagSection_indep, symmLogistic_diagSection] at hval
  have hpow_lt : (2 : ℝ) ^ γ < 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hγ.2
  have hlt : (1 / 2 : ℝ) ^ (2 : ℝ) < (1 / 2 : ℝ) ^ ((2 : ℝ) ^ γ) :=
    Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hpow_lt
  have hsq : ((half : ℝ) ^ 2) = (1 / 2 : ℝ) ^ (2 : ℝ) := by norm_num [half]
  change (half : ℝ) ^ 2 = (half : ℝ) ^ ((2 : ℝ) ^ γ) at hval
  rw [hsq] at hval
  change (1 / 2 : ℝ) ^ (2 : ℝ) = (1 / 2 : ℝ) ^ ((2 : ℝ) ^ γ) at hval
  linarith

/-- Strict upper-bound separation `symmLogistic γ hγ < frechetUpper` for every
`γ ∈ Set.Ioo 0 1`. -/
theorem symmLogistic_lt_frechetUpper {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    symmLogistic γ hγ < frechetUpper :=
  lt_of_le_of_ne le_top (ofStrictLaplace_ne_frechetUpper _ _)

/-- **Strict parameter antitonicity of the symmetric logistic extremal family**:
`0 < γ₁ < γ₂ < 1 → symmLogistic γ₂ < symmLogistic γ₁`. -/
theorem symmLogistic_strictAnti {γ₁ γ₂ : ℝ} (hγ₁ : γ₁ ∈ Set.Ioo 0 1) (hγ₂ : γ₂ ∈ Set.Ioo 0 1)
    (hγ₁₂ : γ₁ < γ₂) : symmLogistic γ₂ hγ₂ < symmLogistic γ₁ hγ₁ := by
  let p : ℝ := γ₁ / γ₂
  have hp₀ : 0 < p := div_pos hγ₁.1 hγ₂.1
  have hp₁ : p < 1 := (div_lt_one hγ₂.1).mpr hγ₁₂
  have hle : symmLogistic γ₂ hγ₂ ≤ symmLogistic γ₁ hγ₁ := by
    rw [symmLogistic, symmLogistic]
    refine ofStrictLaplace_le_of_subadditive (isStrictLaplaceGenerator_gumbelLaplaceGen hγ₁)
      (isStrictLaplaceGenerator_gumbelLaplaceGen hγ₂) fun s t hs ht ↦ ?_
    have hω_eq : ∀ x ≥ 0,
        strictLaplaceInv (gumbelLaplaceGen γ₂) (gumbelLaplaceGen γ₁ x) = x ^ p := fun x hx ↦ by
      have hmem := (isStrictLaplaceGenerator_gumbelLaplaceGen hγ₁).apply_mem_Ioc hx
      rw [strictLaplaceInv_gumbelLaplaceGen hγ₂ hmem, gumbelLaplaceGen_apply, Real.log_exp,
        neg_neg, ← Real.rpow_mul hx, show γ₁ * (1 / γ₂) = p by dsimp [p]; ring]
    rw [hω_eq (s + t) (add_nonneg hs ht), hω_eq s hs, hω_eq t ht]
    exact subadditive_Ici_of_concaveOn (Real.concaveOn_rpow hp₀.le hp₁.le)
      (Real.zero_rpow hp₀.ne') hs ht
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hval := congrArg (fun C : Copula ↦ C.diagSection half) heq
  rw [symmLogistic_diagSection, symmLogistic_diagSection] at hval
  have h2_lt : (2 : ℝ) ^ γ₁ < (2 : ℝ) ^ γ₂ := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hγ₁₂
  have hlt : (1 / 2 : ℝ) ^ ((2 : ℝ) ^ γ₂) < (1 / 2 : ℝ) ^ ((2 : ℝ) ^ γ₁) :=
    Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) h2_lt
  change (1 / 2 : ℝ) ^ ((2 : ℝ) ^ γ₂) = (1 / 2 : ℝ) ^ ((2 : ℝ) ^ γ₁) at hval
  linarith

/-- Pointwise convergence of the symmetric logistic copula to `Copula.indep` as `γ → 1⁻`. -/
theorem tendsto_symmLogistic_nhdsLT_one (u v : unitInterval) :
    Tendsto (fun γ : Set.Ioo (0 : ℝ) 1 ↦ symmLogistic γ.1 γ.2 u v)
      (Filter.comap Subtype.val (𝓝[<] 1)) (𝓝 (indep u v)) := by
  rcases eq_or_lt_of_le (unitInterval.nonneg u) with hu0 | hu
  · rw [show u = 0 from Subtype.ext hu0.symm]
    simpa using tendsto_const_nhds
  rcases eq_or_lt_of_le (unitInterval.nonneg v) with hv0 | hv
  · rw [show v = 0 from Subtype.ext hv0.symm]
    simpa using tendsto_const_nhds
  let a : ℝ := -Real.log (u : ℝ)
  let b : ℝ := -Real.log (v : ℝ)
  have ha_cont : ContinuousAt (fun γ : ℝ ↦ a ^ (1 / γ)) 1 :=
    continuousAt_const.rpow (continuousAt_const.div continuousAt_id one_ne_zero)
      (Or.inr (by norm_num))
  have hb_cont : ContinuousAt (fun γ : ℝ ↦ b ^ (1 / γ)) 1 :=
    continuousAt_const.rpow (continuousAt_const.div continuousAt_id one_ne_zero)
      (Or.inr (by norm_num))
  have hexp_cont : ContinuousAt (fun γ : ℝ ↦ Real.exp (-((a ^ (1 / γ) + b ^ (1 / γ)) ^ γ))) 1 :=
    Real.continuous_exp.continuousAt.comp
      ((ha_cont.add hb_cont).rpow continuousAt_id (Or.inr zero_lt_one)).neg
  have hval1 : Real.exp (-((a ^ (1 / (1 : ℝ)) + b ^ (1 / (1 : ℝ))) ^ (1 : ℝ))) = indep u v := by
    rw [div_one, Real.rpow_one, Real.rpow_one, Real.rpow_one]
    dsimp only [a, b]
    rw [show -(-Real.log (u : ℝ) + -Real.log (v : ℝ)) = Real.log (u : ℝ) + Real.log (v : ℝ) by
        ring,
      Real.exp_add, Real.exp_log hu, Real.exp_log hv, indep_apply]
  have htend :
      Tendsto (fun γ : ℝ ↦ Real.exp (-((a ^ (1 / γ) + b ^ (1 / γ)) ^ γ)))
        (𝓝[<] 1) (𝓝 (indep u v)) := by
    rw [← hval1]
    exact hexp_cont.tendsto.mono_left nhdsWithin_le_nhds
  refine (htend.comp tendsto_comap).congr fun γ ↦ ?_
  exact (symmLogistic_apply_of_pos γ.2 hu hv).symm

/-- Pointwise convergence of the symmetric logistic copula to `Copula.frechetUpper` as
`γ → 0⁺`. -/
theorem tendsto_symmLogistic_nhdsGT_zero (u v : unitInterval) :
    Tendsto (fun γ : Set.Ioo (0 : ℝ) 1 ↦ symmLogistic γ.1 γ.2 u v)
      (Filter.comap Subtype.val (𝓝[>] 0)) (𝓝 (frechetUpper u v)) := by
  rcases eq_or_lt_of_le (unitInterval.nonneg u) with hu0 | hu
  · rw [show u = 0 from Subtype.ext hu0.symm]
    simpa using tendsto_const_nhds
  rcases eq_or_lt_of_le (unitInterval.nonneg v) with hv0 | hv
  · rw [show v = 0 from Subtype.ext hv0.symm]
    simpa using tendsto_const_nhds
  let a : ℝ := -Real.log (u : ℝ)
  let b : ℝ := -Real.log (v : ℝ)
  have ha : 0 ≤ a := neg_nonneg.mpr (Real.log_nonpos hu.le u.2.2)
  have hb : 0 ≤ b := neg_nonneg.mpr (Real.log_nonpos hv.le v.2.2)
  let m : ℝ := max a b
  have hm : 0 ≤ m := le_max_of_le_left ha
  have hm_eq : Real.exp (-m) = frechetUpper u v := by
    rw [frechetUpper_apply]
    rcases le_total (u : ℝ) v with huv | hvu
    · have hba : b ≤ a := neg_le_neg (Real.log_le_log hu huv)
      rw [min_eq_left huv, show m = a from max_eq_left hba]
      dsimp only [a]; rw [neg_neg, Real.exp_log hu]
    · have hab : a ≤ b := neg_le_neg (Real.log_le_log hv hvu)
      rw [min_eq_right hvu, show m = b from max_eq_right hab]
      dsimp only [b]; rw [neg_neg, Real.exp_log hv]
  have h2_lim : Tendsto (fun γ : Set.Ioo (0 : ℝ) 1 ↦ (2 : ℝ) ^ γ.1 * m)
      (Filter.comap Subtype.val (𝓝[>] 0)) (𝓝 m) := by
    have hc : ContinuousAt (fun γ : ℝ ↦ (2 : ℝ) ^ γ * m) 0 :=
      (continuousAt_const.rpow continuousAt_id (Or.inl two_ne_zero)).mul continuousAt_const
    have ht : Tendsto (fun γ : ℝ ↦ (2 : ℝ) ^ γ * m) (𝓝[>] 0) (𝓝 m) := by
      simpa [Real.rpow_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact ht.comp tendsto_comap
  have h_pow_lim :
      Tendsto (fun γ : Set.Ioo (0 : ℝ) 1 ↦ (a ^ (1 / γ.1) + b ^ (1 / γ.1)) ^ γ.1)
        (Filter.comap Subtype.val (𝓝[>] 0)) (𝓝 m) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2_lim ?_ ?_
    · intro γ
      have hγ0 : 0 < γ.1 := γ.2.1
      have hle_sum : m ^ (1 / γ.1) ≤ a ^ (1 / γ.1) + b ^ (1 / γ.1) := by
        rcases le_total a b with hab | hba
        · rw [show m = b from max_eq_right hab]
          exact le_add_of_nonneg_left (Real.rpow_nonneg ha _)
        · rw [show m = a from max_eq_left hba]
          exact le_add_of_nonneg_right (Real.rpow_nonneg hb _)
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg hm _) hle_sum hγ0.le
      rwa [← Real.rpow_mul hm, one_div_mul_cancel hγ0.ne', Real.rpow_one] at hr
    · intro γ
      have hγ0 : 0 < γ.1 := γ.2.1
      have hp0 : 0 ≤ 1 / γ.1 := (one_div_pos.mpr hγ0).le
      have ha_le : a ^ (1 / γ.1) ≤ m ^ (1 / γ.1) := Real.rpow_le_rpow ha (le_max_left a b) hp0
      have hb_le : b ^ (1 / γ.1) ≤ m ^ (1 / γ.1) := Real.rpow_le_rpow hb (le_max_right a b) hp0
      have hsum_le : a ^ (1 / γ.1) + b ^ (1 / γ.1) ≤ 2 * m ^ (1 / γ.1) := by linarith
      have hr := Real.rpow_le_rpow
        (add_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)) hsum_le hγ0.le
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hm _), ← Real.rpow_mul hm,
        one_div_mul_cancel hγ0.ne', Real.rpow_one] at hr
      exact hr
  have hexp_lim :
      Tendsto (fun γ : Set.Ioo (0 : ℝ) 1 ↦ Real.exp (-((a ^ (1 / γ.1) + b ^ (1 / γ.1)) ^ γ.1)))
        (Filter.comap Subtype.val (𝓝[>] 0)) (𝓝 (frechetUpper u v)) := by
    rw [← hm_eq]
    exact (Real.continuous_exp.comp continuous_neg).continuousAt.tendsto.comp h_pow_lim
  refine hexp_lim.congr fun γ ↦ ?_
  exact (symmLogistic_apply_of_pos γ.2 hu hv).symm

end Copula

/-! ### 4. Extremal Tail Dependence and Sharpness Witnesses -/

/-- For every `γ ∈ Set.Ioo 0 1`, the Gumbel–Hougaard upper tail-dependence coefficient
`2 - 2 ^ γ` lies strictly inside `(0, 1)`. -/
theorem symmLogistic_tailDep_mem_Ioo {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    2 - (2 : ℝ) ^ γ ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 : (1 : ℝ) < (2 : ℝ) ^ γ := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hγ.1
  have h2 : (2 : ℝ) ^ γ < 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hγ.2
  exact ⟨by linarith, by linarith⟩

/-- **Gumbel–Hougaard power-law upper tail limit**:
`(1 - 2 * u + u ^ (2 ^ γ)) / (1 - u) → 2 - 2 ^ γ` as `u → 1` within `Set.Ioo 0 1`. -/
theorem tendsto_symmLogistic_upper_quotient (γ : ℝ) :
    Tendsto (fun u : ℝ ↦ (1 - 2 * u + u ^ ((2 : ℝ) ^ γ)) / (1 - u))
      (𝓝[Set.Ioo 0 1] 1) (𝓝 (2 - (2 : ℝ) ^ γ)) := by
  let p : ℝ := (2 : ℝ) ^ γ
  have hdg : HasDerivAt (fun u : ℝ ↦ u ^ p) p 1 := by
    simpa using (Real.hasDerivAt_rpow_const (p := p) (Or.inl one_ne_zero))
  have hsub_nhds : 𝓝[Set.Ioo (0 : ℝ) 1] 1 ≤ 𝓝[≠] 1 :=
    nhdsWithin_mono 1 fun _ hu ↦ hu.2.ne
  have hslope : Tendsto (fun u : ℝ ↦ (u ^ p - 1) / (u - 1)) (𝓝[Set.Ioo 0 1] 1) (𝓝 p) := by
    refine (hdg.tendsto_slope.mono_left hsub_nhds).congr' (Eventually.of_forall fun u ↦ ?_)
    rw [slope_def_field, Real.one_rpow]
  have hlim : Tendsto (fun u : ℝ ↦ 2 - (u ^ p - 1) / (u - 1))
      (𝓝[Set.Ioo 0 1] 1) (𝓝 (2 - p)) :=
    tendsto_const_nhds.sub hslope
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u ⟨_, hu1⟩
  have hne1 : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.ne'
  have hne2 : u - 1 ≠ 0 := sub_ne_zero.mpr hu1.ne
  dsimp only [p]
  field_simp [hne1, hne2]
  ring

/-- **Gumbel–Hougaard lower tail limit**: `u ^ (2 ^ γ) / u → 0` as `u → 0` within
`Set.Ioo 0 1`. -/
theorem tendsto_symmLogistic_lower_quotient {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    Tendsto (fun u : ℝ ↦ u ^ ((2 : ℝ) ^ γ) / u) (𝓝[Set.Ioo 0 1] 0) (𝓝 0) := by
  have hp_gt : (1 : ℝ) < (2 : ℝ) ^ γ := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hγ.1
  have hsub_pos : 0 < (2 : ℝ) ^ γ - 1 := sub_pos.mpr hp_gt
  have hcont : ContinuousAt (fun u : ℝ ↦ u ^ ((2 : ℝ) ^ γ - 1)) 0 :=
    Real.continuousAt_rpow_const 0 ((2 : ℝ) ^ γ - 1) (Or.inr hsub_pos.le)
  have hlim : Tendsto (fun u : ℝ ↦ u ^ ((2 : ℝ) ^ γ - 1)) (𝓝[Set.Ioo 0 1] 0) (𝓝 0) := by
    have h0 : (0 : ℝ) ^ ((2 : ℝ) ^ γ - 1) = 0 := Real.zero_rpow hsub_pos.ne'
    simpa [h0] using hcont.continuousWithinAt.tendsto
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u ⟨hu0, _⟩
  rw [Real.rpow_sub hu0, Real.rpow_one]

namespace Copula

/-- **Upper tail dependence of the symmetric logistic extremal copula**:
`(symmLogistic γ hγ).HasUpperTailDep (2 - 2 ^ γ)` for every `γ ∈ Set.Ioo 0 1`. -/
theorem hasUpperTailDep_symmLogistic {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    (symmLogistic γ hγ).HasUpperTailDep (2 - (2 : ℝ) ^ γ) := by
  rw [hasUpperTailDep_iff]
  refine (tendsto_symmLogistic_upper_quotient γ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [(symmLogistic γ hγ).upperTailQuotient_of_mem_Ioo hu]
  have hdiag := symmLogistic_diagSection γ hγ ⟨u, ⟨hu.1.le, hu.2.le⟩⟩
  rw [diagSection_apply] at hdiag
  rw [hdiag]

/-- **Lower tail independence of the symmetric logistic extremal copula**:
`(symmLogistic γ hγ).HasLowerTailDep 0` for every `γ ∈ Set.Ioo 0 1`. -/
theorem hasLowerTailDep_symmLogistic {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    (symmLogistic γ hγ).HasLowerTailDep 0 := by
  rw [hasLowerTailDep_iff]
  refine (tendsto_symmLogistic_lower_quotient hγ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [(symmLogistic γ hγ).lowerTailQuotient_of_mem_Ioo hu]
  have hdiag := symmLogistic_diagSection γ hγ ⟨u, ⟨hu.1.le, hu.2.le⟩⟩
  rw [diagSection_apply] at hdiag
  rw [hdiag]

/-- **Survival Gumbel–Hougaard lower tail dependence**:
`(symmLogistic γ hγ).survival.HasLowerTailDep (2 - 2 ^ γ)`. -/
theorem hasLowerTailDep_survival_symmLogistic {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    (symmLogistic γ hγ).survival.HasLowerTailDep (2 - (2 : ℝ) ^ γ) :=
  hasUpperTailDep_iff_survival.mp (hasUpperTailDep_symmLogistic hγ)

/-- **Survival Gumbel–Hougaard upper tail independence**:
`(symmLogistic γ hγ).survival.HasUpperTailDep 0`. -/
theorem hasUpperTailDep_survival_symmLogistic {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    (symmLogistic γ hγ).survival.HasUpperTailDep 0 :=
  hasUpperTailDep_iff_survival.mpr (by simpa using hasLowerTailDep_symmLogistic hγ)

end Copula

/-- Positive non-vacuity witness: there exists a symmetric logistic extremal copula with
nontrivial upper tail-dependence coefficient in `(0, 1)` and lower tail independence `0`. -/
theorem exists_symmLogistic_hasUpperTailDep :
    ∃ (γ : ℝ) (hγ : γ ∈ Set.Ioo 0 1) (c : ℝ),
      c ∈ Set.Ioo (0 : ℝ) 1 ∧ (Copula.symmLogistic γ hγ).HasUpperTailDep c ∧
        (Copula.symmLogistic γ hγ).HasLowerTailDep 0 :=
  let hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  ⟨1 / 2, hhalf, 2 - (2 : ℝ) ^ (1 / 2 : ℝ), symmLogistic_tailDep_mem_Ioo hhalf,
    Copula.hasUpperTailDep_symmLogistic hhalf, Copula.hasLowerTailDep_symmLogistic hhalf⟩

/-- Full `(0, 1)` upper-tail-dependence attainment: every `c ∈ Set.Ioo 0 1` is realized as the
upper tail-dependence coefficient of `Copula.symmLogistic γ hγ` for an explicit `γ ∈ (0, 1)`. -/
theorem exists_symmLogistic_hasUpperTailDep_eq {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (γ : ℝ) (hγ : γ ∈ Set.Ioo 0 1), (Copula.symmLogistic γ hγ).HasUpperTailDep c := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : 1 < 2 - c := by linarith [hc.2]
  have h2 : 2 - c < 2 := by linarith [hc.1]
  have hlog_pos : 0 < Real.log (2 - c) := Real.log_pos h1
  have hlog_lt : Real.log (2 - c) < Real.log 2 := Real.log_lt_log (by linarith) h2
  let γ : ℝ := Real.log (2 - c) / Real.log 2
  have hγ : γ ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos hlog_pos hlog2, (div_lt_one hlog2).mpr hlog_lt⟩
  have hpow : (2 : ℝ) ^ γ = 2 - c := by
    rw [Real.rpow_def_of_pos two_pos]
    dsimp only [γ]
    rw [mul_div_cancel₀ _ hlog2.ne', Real.exp_log (by linarith)]
  refine ⟨γ, hγ, ?_⟩
  have htail := Copula.hasUpperTailDep_symmLogistic hγ
  rwa [hpow, sub_sub_cancel] at htail

end ProbabilityTheory
