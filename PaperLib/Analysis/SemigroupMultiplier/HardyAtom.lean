/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SemigroupMultiplier.HeatOp

/-!
# Semigroup Hardy Space `H¹(A)` and `(μ, ω)`-Atoms

This module defines the semigroup Hardy space `H¹(A)` associated with a heat kernel `P_t(x, y)` on
a metric measure space `(Y, dist, μ)`, together with the weighted `(μ, ω)`-atoms for an
`A`-harmonic weight `ω`, the Doob `h`-transform bridge between `(μ, P)` and the Markov semigroup
`(doobMeasure μ ω, doobKernel P ω)`, and the uniform `H¹(A)` bound on `(μ, ω)`-atoms.

## Main definitions

* `MeasureTheory.eSemigroupHardyNorm`: extended Hardy norm
  `‖f‖_{H¹(A)} = ∫⁻ x, heatMaximalOp μ P f x ∂μ`.
* `MeasureTheory.MemSemigroupHardy`: membership predicate
  `f ∈ H¹(A) ↔ Integrable f μ ∧ eSemigroupHardyNorm μ P f < ⊤`.
* `MeasureTheory.IsWeightedHardyAtom`: weighted `(μ, ω)`-atom predicate requiring support in a ball
  `B = ball y₀ r` of positive finite measure, `eLpNorm a ∞ μ ≤ (μ B)⁻¹`, and weighted cancellation
  `∫ x, a x * (ω x : ℂ) ∂μ = 0`.

## Main results

* Complete API for `eSemigroupHardyNorm`, `MemSemigroupHardy`, and `IsWeightedHardyAtom`
  (`_def`, `_iff`, `congr_ae`, `zero`, `neg`, `const_smul`, `add`, `sub`, `eLpNorm_one_le_one`,
  `memLp_two`, `eLpNorm_two_le`, `of_doobAtom`).
* `MeasureTheory.isBorelRegularMetricMeasure_doobMeasure`, `MeasureTheory.heatMaximalOp_doob`,
  `MeasureTheory.eSemigroupHardyNorm_doob_bounds`,
  `MeasureTheory.aemeasurable_heatMaximalOp_of_harmonicWeight`: Doob `h`-transform bridge.
* `MeasureTheory.eSemigroupHardyNorm_le_of_isWeightedHardyAtom`: every `(μ, ω)`-atom lies in
  `H¹(A)` with a uniform bound `eSemigroupHardyNorm μ P a ≤ ENNReal.ofReal C_atom` depending only
  on the structural constants `(d, C_d, C₁, c₁, C₂, c₂)` and the bounds `(c_ω, C_ω)` of `ω`.

## Source correspondence

arXiv:1806.01060, Section 2 (`H¹(A)` definition, lines 479–482; `(μ, ω)`-atoms, lines 526–529);
Dziubański–Preisner (2017), *Hardy spaces for semigroups with Gaussian bounds*, §2–§3.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Topology PaperLib.MeasureTheory
open scoped ENNReal NNReal

namespace MeasureTheory

section ElementaryBounds

/-- Elementary exponential-power decay: for `α ≥ 0` and `c > 0`, there exists `C > 0` such that
`u ^ α * exp (-u ^ 2 / c) ≤ C` for all `u ≥ 0`. -/
private lemma exists_rpow_mul_exp_neg_sq_le {α c : ℝ} (hα : 0 ≤ α) (hc : 0 < c) :
    ∃ C > 0, ∀ u : ℝ, 0 ≤ u → u ^ α * Real.exp (-u ^ 2 / c) ≤ C := by
  set m : ℕ := Nat.ceil (α / 2) + 1
  have hm_ge : α ≤ 2 * (m : ℝ) := by
    have h1 : α / 2 ≤ (Nat.ceil (α / 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (α / 2) : ℝ) + 1 = (m : ℝ) := by simp [m]
    linarith
  set C : ℝ := max 1 ((m.factorial : ℝ) * c ^ m)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, fun u hu ↦ ?_⟩
  by_cases hu1 : u ≤ 1
  · have hpow : u ^ α ≤ 1 := by
      rcases eq_or_lt_of_le hu with rfl | hu_pos
      · rcases eq_or_lt_of_le hα with rfl | hα_pos
        · simp
        · rw [Real.zero_rpow hα_pos.ne']; exact zero_le_one
      · exact Real.rpow_le_one hu hu1 hα
    have hexp : Real.exp (-u ^ 2 / c) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg u)) hc.le)
    exact ((mul_le_mul hpow hexp (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)).trans
      (le_max_left _ _)
  · push Not at hu1
    have hu_pos : 0 < u := zero_lt_one.trans hu1
    have hpow : u ^ α ≤ (u ^ 2) ^ m := by
      calc u ^ α ≤ u ^ (2 * (m : ℝ)) := Real.rpow_le_rpow_of_exponent_le hu1.le hm_ge
        _ = (u ^ (2 : ℝ)) ^ (m : ℝ) := Real.rpow_mul hu_pos.le 2 (m : ℝ)
        _ = (u ^ 2) ^ m := by rw [Real.rpow_two, Real.rpow_natCast]
    have hts : (u ^ 2 / c) ^ m / (m.factorial : ℝ) ≤ Real.exp (u ^ 2 / c) :=
      Real.pow_div_factorial_le_exp (u ^ 2 / c) (div_nonneg (sq_nonneg u) hc.le) m
    have hfac_pos : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hexp_pos : 0 < Real.exp (u ^ 2 / c) := Real.exp_pos _
    have h1 : (u ^ 2) ^ m * Real.exp (-u ^ 2 / c) ≤ (m.factorial : ℝ) * c ^ m := by
      rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hexp_pos]
      rw [div_pow, div_le_iff₀ hfac_pos] at hts
      have h2 := mul_le_mul_of_nonneg_right hts (pow_pos hc m).le
      have hc_ne : c ^ m ≠ 0 := (pow_pos hc m).ne'
      calc (u ^ 2) ^ m = (u ^ 2) ^ m / c ^ m * c ^ m := by field_simp [hc_ne]
        _ ≤ Real.exp (u ^ 2 / c) * (m.factorial : ℝ) * c ^ m := h2
        _ = (m.factorial : ℝ) * c ^ m * Real.exp (u ^ 2 / c) := by ring
    exact (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans
      (h1.trans (le_max_right _ _))

end ElementaryBounds

/-! ### 1. Semigroup Hardy Space `H¹(A)` -/

section SemigroupHardyNorm

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

/-- Extended semigroup Hardy norm `‖f‖_{H¹(A)} = ∫⁻ x, sup_{t > 0} |P_t f(x)| dμ(x)`. -/
noncomputable def eSemigroupHardyNorm (μ : Measure Y) (P : ℝ → Y → Y → ℝ) (f : Y → ℂ) : ℝ≥0∞ :=
  ∫⁻ x, heatMaximalOp μ P f x ∂μ

/-- Definitional unfolding lemma for `eSemigroupHardyNorm`. -/
theorem eSemigroupHardyNorm_def (μ : Measure Y) (P : ℝ → Y → Y → ℝ) (f : Y → ℂ) :
    eSemigroupHardyNorm μ P f = ∫⁻ x, heatMaximalOp μ P f x ∂μ := rfl

/-- Membership in the semigroup Hardy space `H¹(A)`: `f ∈ L¹(μ)` and
`‖sup_{t > 0} |P_t f|‖_{L¹(μ)} < ∞`. -/
def MemSemigroupHardy (μ : Measure Y) (P : ℝ → Y → Y → ℝ) (f : Y → ℂ) : Prop :=
  Integrable f μ ∧ eSemigroupHardyNorm μ P f < ⊤

/-- Definitional unfolding lemma for `MemSemigroupHardy`. -/
theorem memSemigroupHardy_def (μ : Measure Y) (P : ℝ → Y → Y → ℝ) (f : Y → ℂ) :
    MemSemigroupHardy μ P f = (Integrable f μ ∧ eSemigroupHardyNorm μ P f < ⊤) := rfl

/-- Characterization of `MemSemigroupHardy`. -/
theorem memSemigroupHardy_iff {P : ℝ → Y → Y → ℝ} {f : Y → ℂ} :
    MemSemigroupHardy μ P f ↔ Integrable f μ ∧ eSemigroupHardyNorm μ P f < ⊤ := Iff.rfl

theorem MemSemigroupHardy.integrable {P : ℝ → Y → Y → ℝ} {f : Y → ℂ}
    (hf : MemSemigroupHardy μ P f) : Integrable f μ := hf.1

theorem MemSemigroupHardy.eSemigroupHardyNorm_lt_top {P : ℝ → Y → Y → ℝ} {f : Y → ℂ}
    (hf : MemSemigroupHardy μ P f) : eSemigroupHardyNorm μ P f < ⊤ := hf.2

/-- Almost-everywhere equal functions have identical heat maximal functions everywhere. -/
theorem heatMaximalOp_congr_ae {P : ℝ → Y → Y → ℝ} {f g : Y → ℂ} (hfg : f =ᵐ[μ] g) :
    heatMaximalOp μ P f = heatMaximalOp μ P g := by
  ext x
  simp only [heatMaximalOp_def]
  refine iSup_congr fun t ↦ ?_
  congr 1
  exact integral_congr_ae (hfg.mono fun y hy ↦ by dsimp only; rw [hy])

/-- Scaling homogeneity of `heatMaximalOp`. -/
theorem heatMaximalOp_const_smul (μ : Measure Y) (P : ℝ → Y → Y → ℝ) (c : ℂ) (f : Y → ℂ)
    (x : Y) :
    heatMaximalOp μ P (fun y ↦ c * f y) x = ‖c‖ₑ * heatMaximalOp μ P f x := by
  simp only [heatMaximalOp_def, ENNReal.mul_iSup]
  refine iSup_congr fun t ↦ ?_
  have heq : (fun y ↦ (P t.1 x y : ℂ) * (c * f y)) = fun y ↦ c * ((P t.1 x y : ℂ) * f y) := by
    ext y; ring
  rw [heq, integral_const_mul, eNorm_mul]

/-- Negation invariance of `heatMaximalOp`. -/
theorem heatMaximalOp_neg (μ : Measure Y) (P : ℝ → Y → Y → ℝ) (f : Y → ℂ) (x : Y) :
    heatMaximalOp μ P (fun y ↦ -f y) x = heatMaximalOp μ P f x := by
  have heq : (fun y ↦ -f y) = fun y ↦ (-1 : ℂ) * f y := by ext y; ring
  rw [heq, heatMaximalOp_const_smul, eNorm_neg, eNorm_one, one_mul]

theorem eSemigroupHardyNorm_congr_ae {P : ℝ → Y → Y → ℝ} {f g : Y → ℂ} (hfg : f =ᵐ[μ] g) :
    eSemigroupHardyNorm μ P f = eSemigroupHardyNorm μ P g := by
  rw [eSemigroupHardyNorm_def, eSemigroupHardyNorm_def, heatMaximalOp_congr_ae hfg]

@[simp]
theorem eSemigroupHardyNorm_zero (μ : Measure Y) (P : ℝ → Y → Y → ℝ) :
    eSemigroupHardyNorm μ P 0 = 0 := by
  simp [eSemigroupHardyNorm_def, heatMaximalOp_zero]

theorem eSemigroupHardyNorm_neg (μ : Measure Y) (P : ℝ → Y → Y → ℝ) (f : Y → ℂ) :
    eSemigroupHardyNorm μ P (fun y ↦ -f y) = eSemigroupHardyNorm μ P f := by
  simp [eSemigroupHardyNorm_def, heatMaximalOp_neg]

theorem eSemigroupHardyNorm_const_smul (μ : Measure Y) (P : ℝ → Y → Y → ℝ) (c : ℂ) (f : Y → ℂ) :
    eSemigroupHardyNorm μ P (fun y ↦ c * f y) = ‖c‖ₑ * eSemigroupHardyNorm μ P f := by
  simp only [eSemigroupHardyNorm_def, heatMaximalOp_const_smul]
  exact lintegral_const_mul' _ _ eNorm_ne_top

theorem MemSemigroupHardy.zero (μ : Measure Y) (P : ℝ → Y → Y → ℝ) :
    MemSemigroupHardy μ P 0 :=
  ⟨integrable_zero _ _ _, by simp⟩

theorem MemSemigroupHardy.neg {P : ℝ → Y → Y → ℝ} {f : Y → ℂ}
    (hf : MemSemigroupHardy μ P f) : MemSemigroupHardy μ P (fun y ↦ -f y) :=
  ⟨hf.1.neg, by rw [eSemigroupHardyNorm_neg]; exact hf.2⟩

theorem MemSemigroupHardy.const_smul {P : ℝ → Y → Y → ℝ} {f : Y → ℂ}
    (hf : MemSemigroupHardy μ P f) (c : ℂ) : MemSemigroupHardy μ P (fun y ↦ c * f y) :=
  ⟨hf.1.const_mul c, by
    rw [eSemigroupHardyNorm_const_smul]
    exact ENNReal.mul_lt_top eNorm_lt_top hf.2⟩

theorem MemSemigroupHardy.congr_ae {P : ℝ → Y → Y → ℝ} {f g : Y → ℂ}
    (hf : MemSemigroupHardy μ P f) (hfg : f =ᵐ[μ] g) : MemSemigroupHardy μ P g :=
  ⟨hf.1.congr hfg, by rw [← eSemigroupHardyNorm_congr_ae hfg]; exact hf.2⟩

/-- Pointwise kernel-product integrability `y ↦ (P t x y : ℂ) * f y` for `f ∈ L¹(μ)` under
`(UG)`, symmetry, and joint measurability. -/
theorem integrable_kernel_mul [PseudoMetricSpace Y] {P : ℝ → Y → Y → ℝ} {C₂ c₂ : ℝ}
    (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    {t : ℝ} (ht : 0 < t) {f : Y → ℂ} (hf : Integrable f μ) (x : Y) :
    Integrable (fun y ↦ (P t x y : ℂ) * f y) μ := by
  have hC₂_pos : 0 < C₂ := hUG.1
  have hc₂_pos : 0 < c₂ := hUG.2.1
  have hm : Measurable (fun y ↦ (P t x y : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      ((hMeas t ht).comp (measurable_const.prodMk measurable_id))
  refine hf.bdd_mul (c := C₂ * (μ (ball x (Real.sqrt t))).toReal⁻¹) hm.aestronglyMeasurable
    (.of_forall fun y ↦ ?_)
  rw [Complex.norm_real, Real.norm_eq_abs, hSymm t ht x y]
  have hexp1 : Real.exp (-(dist y x) ^ 2 / (c₂ * t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  exact (hUG.2.2 t ht y x).trans
    (mul_le_of_le_one_right (mul_nonneg hC₂_pos.le (inv_nonneg.mpr ENNReal.toReal_nonneg)) hexp1)

/-- Subadditivity of `heatMaximalOp` on `L¹(μ)` under `(UG)`, symmetry, and measurability. -/
theorem heatMaximalOp_add_le [PseudoMetricSpace Y] {P : ℝ → Y → Y → ℝ} {C₂ c₂ : ℝ}
    (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    {f g : Y → ℂ} (hf : Integrable f μ) (hg : Integrable g μ) (x : Y) :
    heatMaximalOp μ P (fun y ↦ f y + g y) x ≤ heatMaximalOp μ P f x + heatMaximalOp μ P g x := by
  refine heatMaximalOp_le fun t ht ↦ ?_
  have hadd : ∫ y, (P t x y : ℂ) * (f y + g y) ∂μ =
      (∫ y, (P t x y : ℂ) * f y ∂μ) + ∫ y, (P t x y : ℂ) * g y ∂μ := by
    rw [← integral_add (integrable_kernel_mul hUG hSymm hMeas ht hf x)
      (integrable_kernel_mul hUG hSymm hMeas ht hg x)]
    refine integral_congr_ae (.of_forall fun y ↦ ?_); ring
  rw [hadd]
  exact (eNorm_add_le _ _).trans
    (add_le_add (le_heatMaximalOp μ P f x ht) (le_heatMaximalOp μ P g x ht))

/-- Subadditivity of `eSemigroupHardyNorm` on `L¹(μ)` when one maximal function is
`AEMeasurable`. -/
theorem eSemigroupHardyNorm_add_le [PseudoMetricSpace Y] {P : ℝ → Y → Y → ℝ} {C₂ c₂ : ℝ}
    (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    {f g : Y → ℂ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfm : AEMeasurable (heatMaximalOp μ P f) μ) :
    eSemigroupHardyNorm μ P (fun y ↦ f y + g y) ≤
      eSemigroupHardyNorm μ P f + eSemigroupHardyNorm μ P g := by
  calc eSemigroupHardyNorm μ P (fun y ↦ f y + g y)
    _ ≤ ∫⁻ x, (heatMaximalOp μ P f x + heatMaximalOp μ P g x) ∂μ :=
      lintegral_mono fun x ↦ heatMaximalOp_add_le hUG hSymm hMeas hf hg x
    _ = eSemigroupHardyNorm μ P f + eSemigroupHardyNorm μ P g := lintegral_add_left' hfm _

theorem MemSemigroupHardy.add [PseudoMetricSpace Y] {P : ℝ → Y → Y → ℝ} {C₂ c₂ : ℝ}
    (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    {f g : Y → ℂ} (hf : MemSemigroupHardy μ P f) (hg : MemSemigroupHardy μ P g)
    (hfm : AEMeasurable (heatMaximalOp μ P f) μ) :
    MemSemigroupHardy μ P (fun y ↦ f y + g y) :=
  ⟨hf.1.add hg.1,
    (eSemigroupHardyNorm_add_le hUG hSymm hMeas hf.1 hg.1 hfm).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hf.2, hg.2⟩)⟩

theorem MemSemigroupHardy.sub [PseudoMetricSpace Y] {P : ℝ → Y → Y → ℝ} {C₂ c₂ : ℝ}
    (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    {f g : Y → ℂ} (hf : MemSemigroupHardy μ P f) (hg : MemSemigroupHardy μ P g)
    (hfm : AEMeasurable (heatMaximalOp μ P f) μ) :
    MemSemigroupHardy μ P (fun y ↦ f y - g y) := by
  have heq : (fun y ↦ f y - g y) = fun y ↦ f y + (-g y) := by ext y; ring
  rw [heq]
  exact hf.add hUG hSymm hMeas hg.neg hfm

end SemigroupHardyNorm

/-! ### 2. Weighted `(μ, ω)`-Atoms -/

section WeightedHardyAtom

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] {μ : Measure Y}

/-- A `(μ, ω)`-atom for the weighted Hardy space `H¹(A)`:
an integrable function `a : Y → ℂ` supported in an open ball `B = ball y₀ r` of positive finite
measure, with `‖a‖_∞ ≤ (μ B)⁻¹` and weighted cancellation `∫ x, a x * ω(x) dμ(x) = 0`. -/
def IsWeightedHardyAtom (μ : Measure Y) (ω : Y → ℝ) (a : Y → ℂ) : Prop :=
  Integrable a μ ∧
    ∃ (y₀ : Y) (r : ℝ), 0 < r ∧ 0 < μ (ball y₀ r) ∧ μ (ball y₀ r) < ⊤ ∧
      (∀ x, x ∉ ball y₀ r → a x = 0) ∧
      eLpNorm a ∞ μ ≤ (μ (ball y₀ r))⁻¹ ∧
      ∫ x, a x * (ω x : ℂ) ∂μ = 0

/-- Definitional unfolding lemma for `IsWeightedHardyAtom`. -/
theorem isWeightedHardyAtom_def (μ : Measure Y) (ω : Y → ℝ) (a : Y → ℂ) :
    IsWeightedHardyAtom μ ω a =
      (Integrable a μ ∧
        ∃ (y₀ : Y) (r : ℝ), 0 < r ∧ 0 < μ (ball y₀ r) ∧ μ (ball y₀ r) < ⊤ ∧
          (∀ x, x ∉ ball y₀ r → a x = 0) ∧
          eLpNorm a ∞ μ ≤ (μ (ball y₀ r))⁻¹ ∧
          ∫ x, a x * (ω x : ℂ) ∂μ = 0) := rfl

/-- Characterization of `IsWeightedHardyAtom`. -/
theorem isWeightedHardyAtom_iff {ω : Y → ℝ} {a : Y → ℂ} :
    IsWeightedHardyAtom μ ω a ↔
      Integrable a μ ∧
        ∃ (y₀ : Y) (r : ℝ), 0 < r ∧ 0 < μ (ball y₀ r) ∧ μ (ball y₀ r) < ⊤ ∧
          (∀ x, x ∉ ball y₀ r → a x = 0) ∧
          eLpNorm a ∞ μ ≤ (μ (ball y₀ r))⁻¹ ∧
          ∫ x, a x * (ω x : ℂ) ∂μ = 0 := Iff.rfl

theorem IsWeightedHardyAtom.integrable {ω : Y → ℝ} {a : Y → ℂ}
    (ha : IsWeightedHardyAtom μ ω a) : Integrable a μ := ha.1

theorem IsWeightedHardyAtom.integral_mul_eq_zero {ω : Y → ℝ} {a : Y → ℂ}
    (ha : IsWeightedHardyAtom μ ω a) : ∫ x, a x * (ω x : ℂ) ∂μ = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, hzero⟩ := ha
  exact hzero

theorem IsWeightedHardyAtom.neg {ω : Y → ℝ} {a : Y → ℂ}
    (ha : IsWeightedHardyAtom μ ω a) : IsWeightedHardyAtom μ ω (fun x ↦ -a x) := by
  obtain ⟨hint, y₀, r, hr, hpos, hlt, hsupp, hinf, hzero⟩ := ha
  refine ⟨hint.neg, y₀, r, hr, hpos, hlt, fun x hx ↦ by dsimp only; rw [hsupp x hx, neg_zero],
    ?_, ?_⟩
  · change eLpNorm (-a) ∞ μ ≤ _
    rw [eLpNorm_neg]; exact hinf
  · have heq : (fun x ↦ (-a x) * (ω x : ℂ)) = fun x ↦ -(a x * (ω x : ℂ)) := by ext x; ring
    rw [heq, integral_neg, hzero, neg_zero]

/-- Every `(μ, ω)`-atom has `∫⁻ x, ‖a x‖ₑ ∂μ ≤ 1`. -/
theorem IsWeightedHardyAtom.lintegral_enorm_le_one [OpensMeasurableSpace Y]
    {ω : Y → ℝ} {a : Y → ℂ} (ha : IsWeightedHardyAtom μ ω a) :
    ∫⁻ x, ‖a x‖ₑ ∂μ ≤ 1 := by
  obtain ⟨hint, y₀, r, _, hpos, hlt, hsupp, hinf, _⟩ := ha
  have hae : ∀ᵐ x ∂μ, ‖a x‖ₑ ≤ (ball y₀ r).indicator (fun _ ↦ (μ (ball y₀ r))⁻¹) x := by
    have h1 : ∀ᵐ x ∂μ, ‖a x‖ₑ ≤ eLpNormEssSup a μ := ae_le_eLpNormEssSup
    filter_upwards [h1] with x hx
    by_cases hmem : x ∈ ball y₀ r
    · rw [indicator_of_mem hmem]
      exact hx.trans ((eLpNorm_exponent_top hint.aestronglyMeasurable).symm ▸ hinf)
    · rw [indicator_of_notMem hmem, hsupp x hmem, eNorm_zero]
  calc ∫⁻ x, ‖a x‖ₑ ∂μ
    _ ≤ ∫⁻ x, (ball y₀ r).indicator (fun _ ↦ (μ (ball y₀ r))⁻¹) x ∂μ := lintegral_mono_ae hae
    _ = (μ (ball y₀ r))⁻¹ * μ (ball y₀ r) := by
      rw [lintegral_indicator measurableSet_ball, setLIntegral_const]
    _ = 1 := ENNReal.inv_mul_cancel hpos.ne' hlt.ne

/-- Every `(μ, ω)`-atom satisfies `eLpNorm a 1 μ ≤ 1`. -/
theorem IsWeightedHardyAtom.eLpNorm_one_le_one [OpensMeasurableSpace Y]
    {ω : Y → ℝ} {a : Y → ℂ} (ha : IsWeightedHardyAtom μ ω a) :
    eLpNorm a 1 μ ≤ 1 := by
  rw [eLpNorm_one_eq_lintegral_eNorm ha.integrable.aestronglyMeasurable]
  exact ha.lintegral_enorm_le_one

/-- Every `(μ, ω)`-atom supported in `ball y₀ r` satisfies
`∫⁻ x, ‖a x‖ₑ ^ 2 ∂μ ≤ (μ (ball y₀ r))⁻¹`. -/
theorem lintegral_sq_enorm_le_of_atom_ball [OpensMeasurableSpace Y]
    {a : Y → ℂ} (hint : Integrable a μ) {y₀ : Y} {r : ℝ}
    (hpos : 0 < μ (ball y₀ r)) (hlt : μ (ball y₀ r) < ⊤)
    (hsupp : ∀ x, x ∉ ball y₀ r → a x = 0)
    (hinf : eLpNorm a ∞ μ ≤ (μ (ball y₀ r))⁻¹) :
    ∫⁻ x, ‖a x‖ₑ ^ (2 : ℝ) ∂μ ≤ (μ (ball y₀ r))⁻¹ := by
  have hae : ∀ᵐ x ∂μ, ‖a x‖ₑ ^ (2 : ℝ) ≤
      (ball y₀ r).indicator (fun _ ↦ ((μ (ball y₀ r))⁻¹) ^ (2 : ℝ)) x := by
    filter_upwards [ae_le_eLpNormEssSup (f := a) (μ := μ)] with x hx
    by_cases hmem : x ∈ ball y₀ r
    · rw [indicator_of_mem hmem]
      exact ENNReal.rpow_le_rpow
        (hx.trans ((eLpNorm_exponent_top hint.aestronglyMeasurable).symm ▸ hinf)) (by norm_num)
    · rw [indicator_of_notMem hmem, hsupp x hmem, eNorm_zero,
        ENNReal.zero_rpow_of_pos (by norm_num)]
  calc ∫⁻ x, ‖a x‖ₑ ^ (2 : ℝ) ∂μ
    _ ≤ ∫⁻ x, (ball y₀ r).indicator (fun _ ↦ ((μ (ball y₀ r))⁻¹) ^ (2 : ℝ)) x ∂μ :=
      lintegral_mono_ae hae
    _ = ((μ (ball y₀ r))⁻¹) ^ (2 : ℝ) * μ (ball y₀ r) := by
      rw [lintegral_indicator measurableSet_ball, setLIntegral_const]
    _ = (μ (ball y₀ r))⁻¹ * ((μ (ball y₀ r))⁻¹ * μ (ball y₀ r)) := by
      rw [ENNReal.rpow_two, sq, mul_assoc]
    _ = (μ (ball y₀ r))⁻¹ := by rw [ENNReal.inv_mul_cancel hpos.ne' hlt.ne, mul_one]

/-- Every `(μ, ω)`-atom lies in `L²(μ)`. -/
theorem IsWeightedHardyAtom.memLp_two [OpensMeasurableSpace Y]
    {ω : Y → ℝ} {a : Y → ℂ} (ha : IsWeightedHardyAtom μ ω a) : MemLp a 2 μ := by
  obtain ⟨hint, y₀, r, _, hpos, hlt, hsupp, hinf, _⟩ := ha
  rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
    hint.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  have hsq := lintegral_sq_enorm_le_of_atom_ball hint hpos hlt hsupp hinf
  have hinv_lt : (μ (ball y₀ r))⁻¹ < ⊤ := ENNReal.inv_lt_top.mpr hpos
  exact (ENNReal.rpow_le_rpow hsq (by norm_num)).trans_lt
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hinv_lt.ne)

/-- `L²` norm bound `eLpNorm a 2 μ ≤ ((μ B)⁻¹) ^ (1 / 2)` for a `(μ, ω)`-atom supported in `B`. -/
theorem IsWeightedHardyAtom.eLpNorm_two_le [OpensMeasurableSpace Y]
    {ω : Y → ℝ} {a : Y → ℂ} (ha : IsWeightedHardyAtom μ ω a)
    {y₀ : Y} {r : ℝ} (hpos : 0 < μ (ball y₀ r)) (hlt : μ (ball y₀ r) < ⊤)
    (hsupp : ∀ x, x ∉ ball y₀ r → a x = 0)
    (hinf : eLpNorm a ∞ μ ≤ (μ (ball y₀ r))⁻¹) :
    eLpNorm a 2 μ ≤ ((μ (ball y₀ r))⁻¹) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
    ha.integrable.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  exact ENNReal.rpow_le_rpow
    (lintegral_sq_enorm_le_of_atom_ball ha.integrable hpos hlt hsupp hinf) (by norm_num)

end WeightedHardyAtom

/-! ### 3. Doob `h`-Transform Bridge -/

section DoobBridge

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
variable {μ : Measure Y}

/-- The Doob measure `doobMeasure μ ω` preserves `IsBorelRegularMetricMeasure` whenever `ω` is
measurable and bounded above and away from zero. -/
theorem isBorelRegularMetricMeasure_doobMeasure [hBR : IsBorelRegularMetricMeasure μ]
    {ω : Y → ℝ} {c C : ℝ} (hc : 0 < c) (hle : c ≤ C) (hω_m : Measurable ω)
    (hb : ∀ x : Y, c ≤ ω x ∧ ω x ≤ C) :
    IsBorelRegularMetricMeasure (doobMeasure μ ω) := by
  have hC : 0 < C := hc.trans_le hle
  have hm : Measurable (fun x ↦ ENNReal.ofReal (ω x ^ 2)) :=
    ENNReal.measurable_ofReal.comp (hω_m.pow_const 2)
  refine ⟨fun s ↦ ?_, fun x r hr ↦ ?_⟩
  · by_cases hY : Nonempty Y
    · obtain ⟨y₀⟩ := hY
      set t := toMeasurable (doobMeasure μ ω) s
      have ht_m : MeasurableSet t := measurableSet_toMeasurable _ _
      have hst : s ⊆ t := subset_toMeasurable _ _
      have hmt : doobMeasure μ ω t = doobMeasure μ ω s := measure_toMeasurable _
      have hexB : ∀ n : ℕ, ∃ B : Set Y, MeasurableSet[borel Y] B ∧
          t ∩ ball y₀ (n + 1 : ℝ) ⊆ B ∧ μ B = μ (t ∩ ball y₀ (n + 1 : ℝ)) :=
        fun n ↦ hBR.exists_borel_superset (t ∩ ball y₀ (n + 1 : ℝ))
      choose B hBm hBsub hBvol using hexB
      refine ⟨⋃ n : ℕ, B n, MeasurableSet.iUnion hBm, fun y hy ↦ ?_, ?_⟩
      · obtain ⟨n, hn⟩ := exists_nat_gt (dist y y₀)
        refine mem_iUnion.mpr ⟨n, hBsub n ⟨hst hy, ?_⟩⟩
        rw [mem_ball]; linarith
      · refine le_antisymm ?_ (measure_mono fun y hy ↦ by
          obtain ⟨n, hn⟩ := exists_nat_gt (dist y y₀)
          exact mem_iUnion.mpr ⟨n, hBsub n ⟨hst hy, by rw [mem_ball]; linarith⟩⟩)
        have hnull : ∀ n : ℕ, doobMeasure μ ω (B n \ (t ∩ ball y₀ (n + 1 : ℝ))) = 0 := fun n ↦ by
          have hfin : μ (t ∩ ball y₀ (n + 1 : ℝ)) ≠ ⊤ :=
            ((measure_mono inter_subset_right).trans_lt
              (hBR.ball_pos_and_lt_top y₀ (by positivity)).2).ne
          have hμ0 : μ (B n \ (t ∩ ball y₀ (n + 1 : ℝ))) = 0 := by
            rw [measure_sdiff (hBsub n) (ht_m.inter measurableSet_ball).nullMeasurableSet hfin,
              hBvol n, tsub_self]
          exact withDensity_absolutelyContinuous μ _ hμ0
        have hdiff_sub : (⋃ n : ℕ, B n) \ t ⊆ ⋃ n : ℕ, (B n \ (t ∩ ball y₀ (n + 1 : ℝ))) := by
          intro y ⟨hyB, hyt⟩
          obtain ⟨n, hn⟩ := mem_iUnion.mp hyB
          exact mem_iUnion.mpr ⟨n, hn, fun h ↦ hyt h.1⟩
        have hdiff0 : doobMeasure μ ω ((⋃ n : ℕ, B n) \ t) = 0 := by
          refine le_antisymm ?_ zero_le
          calc doobMeasure μ ω ((⋃ n : ℕ, B n) \ t)
            _ ≤ doobMeasure μ ω (⋃ n : ℕ, (B n \ (t ∩ ball y₀ (n + 1 : ℝ)))) :=
              measure_mono hdiff_sub
            _ ≤ ∑' n : ℕ, doobMeasure μ ω (B n \ (t ∩ ball y₀ (n + 1 : ℝ))) := measure_iUnion_le _
            _ = 0 := by simp [hnull]
        have hsub : (⋃ n : ℕ, B n) ⊆ t ∪ ((⋃ n : ℕ, B n) \ t) := fun y hy ↦ by
          by_cases hyt : y ∈ t
          · exact Or.inl hyt
          · exact Or.inr ⟨hy, hyt⟩
        calc doobMeasure μ ω (⋃ n : ℕ, B n)
          _ ≤ doobMeasure μ ω (t ∪ ((⋃ n : ℕ, B n) \ t)) := measure_mono hsub
          _ ≤ doobMeasure μ ω t + doobMeasure μ ω ((⋃ n : ℕ, B n) \ t) := measure_union_le _ _
          _ = doobMeasure μ ω s := by rw [hmt, hdiff0, add_zero]
    · rw [not_nonempty_iff] at hY
      refine ⟨∅, @MeasurableSet.empty Y (borel Y), fun y _ ↦ (hY.false y).elim, ?_⟩
      rw [Set.eq_empty_of_isEmpty s]
  · have hb_m := doobMeasure_bounds μ hc hb (A := ball x r) measurableSet_ball
    obtain ⟨hpos, hlt⟩ := hBR.ball_pos_and_lt_top x hr
    exact ⟨lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hc)).ne' hpos.ne')
        hb_m.1,
      hb_m.2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt)⟩

omit [PseudoMetricSpace Y] [OpensMeasurableSpace Y] in
/-- Absolute continuity of `μ` with respect to `doobMeasure μ ω` when `ω ≥ c > 0`. -/
theorem absolutelyContinuous_doobMeasure {ω : Y → ℝ} {c C : ℝ} (hc : 0 < c)
    (hb : ∀ x : Y, c ≤ ω x ∧ ω x ≤ C) : μ ≪ doobMeasure μ ω := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  have h1 := (doobMeasure_bounds μ hc hb hs).1
  rw [h0, nonpos_iff_eq_zero, mul_eq_zero] at h1
  exact h1.resolve_left (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hc)).ne'

omit [PseudoMetricSpace Y] [OpensMeasurableSpace Y] in
/-- Pointwise Doob transform identity for `heatMaximalOp`: for `g = f / ω`,
`heatMaximalOp (doobMeasure μ ω) (doobKernel P ω) g x = (ω x)⁻¹ * heatMaximalOp μ P f x`. -/
theorem heatMaximalOp_doob {P : ℝ → Y → Y → ℝ} {ω : Y → ℝ}
    (hω : IsHarmonicWeight μ P ω) (f : Y → ℂ) (x : Y) :
    heatMaximalOp (doobMeasure μ ω) (doobKernel P ω) (fun y ↦ (ω y : ℂ)⁻¹ * f y) x =
      ENNReal.ofReal (ω x)⁻¹ * heatMaximalOp μ P f x := by
  have hm : Measurable (fun y ↦ ENNReal.ofReal (ω y ^ 2)) :=
    ENNReal.measurable_ofReal.comp (hω.measurable.pow_const 2)
  simp only [heatMaximalOp_def, ENNReal.mul_iSup]
  refine iSup_congr fun t ↦ ?_
  rw [doobMeasure_def, integral_withDensity_eq_integral_toReal_smul hm
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hsimp : (fun y ↦ (ENNReal.ofReal (ω y ^ 2)).toReal •
        ((doobKernel P ω t.1 x y : ℂ) * ((ω y : ℂ)⁻¹ * f y))) =
      fun y ↦ (ω x : ℂ)⁻¹ * ((P t.1 x y : ℂ) * f y) := by
    ext y
    rw [Complex.real_smul, ENNReal.toReal_ofReal (sq_nonneg _), doobKernel_def,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow]
    have hx : (ω x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hω.ne_zero x)
    have hy : (ω y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hω.ne_zero y)
    field_simp [hx, hy]
  rw [hsimp, integral_const_mul, eNorm_mul, ← ofReal_norm, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (hω.pos x)]

omit [PseudoMetricSpace Y] [OpensMeasurableSpace Y] in
/-- Two-sided equivalence of Hardy norms under the Doob `h`-transform `g = f / ω`:
`c_ω * ‖f‖_{H¹(A)} ≤ ‖g‖_{H¹(Ã)} ≤ C_ω * ‖f‖_{H¹(A)}`. -/
theorem eSemigroupHardyNorm_doob_bounds {P : ℝ → Y → Y → ℝ} {ω : Y → ℝ}
    (hω : IsHarmonicWeight μ P ω) {c C : ℝ}
    (hb : ∀ x : Y, c ≤ ω x ∧ ω x ≤ C) (f : Y → ℂ) :
    ENNReal.ofReal c * eSemigroupHardyNorm μ P f ≤
      eSemigroupHardyNorm (doobMeasure μ ω) (doobKernel P ω) (fun y ↦ (ω y : ℂ)⁻¹ * f y) ∧
    eSemigroupHardyNorm (doobMeasure μ ω) (doobKernel P ω) (fun y ↦ (ω y : ℂ)⁻¹ * f y) ≤
      ENNReal.ofReal C * eSemigroupHardyNorm μ P f := by
  have hm : Measurable (fun y ↦ ENNReal.ofReal (ω y ^ 2)) :=
    ENNReal.measurable_ofReal.comp (hω.measurable.pow_const 2)
  have heq : eSemigroupHardyNorm (doobMeasure μ ω) (doobKernel P ω) (fun y ↦ (ω y : ℂ)⁻¹ * f y) =
      ∫⁻ x, ENNReal.ofReal (ω x) * heatMaximalOp μ P f x ∂μ := by
    rw [eSemigroupHardyNorm_def, doobMeasure_def,
      lintegral_withDensity_eq_lintegral_mul_non_measurable μ hm
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine lintegral_congr fun x ↦ ?_
    simp only [Pi.mul_apply]
    rw [← doobMeasure_def, heatMaximalOp_doob hω f x, ← mul_assoc,
      ← ENNReal.ofReal_mul (sq_nonneg (ω x))]
    congr 2
    field_simp [(hω.ne_zero x)]
  rw [heq, eSemigroupHardyNorm_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ⟨lintegral_mono fun x ↦ mul_le_mul (ENNReal.ofReal_le_ofReal (hb x).1) le_rfl
      zero_le zero_le,
    lintegral_mono fun x ↦ mul_le_mul (ENNReal.ofReal_le_ofReal (hb x).2) le_rfl
      zero_le zero_le⟩

omit [PseudoMetricSpace Y] [OpensMeasurableSpace Y] in
/-- `Integrable` transfer under the Doob `h`-transform `f ↦ f / ω`. -/
theorem integrable_div_omega_doobMeasure {ω : Y → ℝ} {c C : ℝ} (hc : 0 < c)
    (hω_m : Measurable ω) (hb : ∀ x : Y, c ≤ ω x ∧ ω x ≤ C) {f : Y → ℂ} (hf : Integrable f μ) :
    Integrable (fun x ↦ (ω x : ℂ)⁻¹ * f x) (doobMeasure μ ω) := by
  have hm : Measurable (fun x ↦ ENNReal.ofReal (ω x ^ 2)) :=
    ENNReal.measurable_ofReal.comp (hω_m.pow_const 2)
  have hω_pos : ∀ x, 0 < ω x := fun x ↦ hc.trans_le (hb x).1
  refine ⟨?_, ?_⟩
  · exact ((Complex.continuous_ofReal.measurable.comp hω_m).inv.aestronglyMeasurable.mul
      hf.aestronglyMeasurable).mono_ac (withDensity_absolutelyContinuous μ _)
  · rw [HasFiniteIntegral, doobMeasure_def,
      lintegral_withDensity_eq_lintegral_mul_non_measurable μ hm
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    calc ∫⁻ x, ENNReal.ofReal (ω x ^ 2) * ‖(ω x : ℂ)⁻¹ * f x‖ₑ ∂μ
      _ = ∫⁻ x, ENNReal.ofReal (ω x) * ‖f x‖ₑ ∂μ := by
        refine lintegral_congr fun x ↦ ?_
        rw [eNorm_mul, ← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (hω_pos x), ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 2; field_simp [(hω_pos x).ne']
      _ ≤ ∫⁻ x, ENNReal.ofReal C * ‖f x‖ₑ ∂μ :=
        lintegral_mono fun x ↦ mul_le_mul (ENNReal.ofReal_le_ofReal (hb x).2) le_rfl
          zero_le zero_le
      _ = ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ ∂μ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2

/-- `AEMeasurable` of `heatMaximalOp μ P f` for any `f ∈ L¹(μ)` under `(D) + (UG) + (LG)` and an
`A`-harmonic weight `ω`, derived via the Doob `h`-transform from the Markov case. -/
theorem aemeasurable_heatMaximalOp_of_harmonicWeight {P : ℝ → Y → Y → ℝ} {ω : Y → ℝ}
    {d C_d C₁ c₁ C₂ c₂ : ℝ} (hω : IsHarmonicWeight μ P ω)
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hCK : HasChapmanKolmogorov μ P)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    {f : Y → ℂ} (hf : Integrable f μ) :
    AEMeasurable (heatMaximalOp μ P f) μ := by
  obtain ⟨c_ω, C_ω, hc_ω, hle_ω, hωb⟩ := hω.bounds
  have hD' := isPolyDoublingMeasure_doobMeasure hD hc_ω hle_ω hωb
  have hUG' := hasUpperGaussianBound_doobKernel hUG hc_ω hle_ω hωb
  have hLG' := hasLowerGaussianBound_doobKernel hLG hc_ω hle_ω hωb
  have hSymm' : ∀ t > 0, ∀ x y, doobKernel P ω t x y = doobKernel P ω t y x :=
    fun _ ht x y ↦ doobKernel_symm hSymm ht x y
  have hMeas' : ∀ t > 0, Measurable (Function.uncurry (doobKernel P ω t)) :=
    fun t ht ↦ measurable_doobKernel (hMeas t ht) hω.measurable
  have hCK' := hω.hasChapmanKolmogorov_doobKernel hCK
  have hBall' : ∀ x : Y, ∀ r > 0,
      0 < doobMeasure μ ω (ball x r) ∧ doobMeasure μ ω (ball x r) < ⊤ := fun x r hr ↦ by
    have hb := doobMeasure_bounds μ hc_ω hωb (A := ball x r) measurableSet_ball
    exact ⟨lt_of_lt_of_le
        (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hc_ω)).ne' (hBall x r hr).1.ne')
        hb.1,
      hb.2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hBall x r hr).2)⟩
  have hMarkov' : ∀ t > 0, ∀ x, ∫ y, doobKernel P ω t x y ∂(doobMeasure μ ω) = 1 :=
    fun t ht x ↦ hω.integral_doobKernel_eq_one ht x
  have hg_int := integrable_div_omega_doobMeasure hc_ω hω.measurable hωb hf
  have hm_doob : AEMeasurable
      (heatMaximalOp (doobMeasure μ ω) (doobKernel P ω) (fun y ↦ (ω y : ℂ)⁻¹ * f y))
      (doobMeasure μ ω) :=
    aemeasurable_heatMaximalOp_of_markov hD' hUG' hLG' hSymm' hMeas' hCK' hBall' hMarkov' hg_int
  have hm_μ : AEMeasurable
      (heatMaximalOp (doobMeasure μ ω) (doobKernel P ω) (fun y ↦ (ω y : ℂ)⁻¹ * f y)) μ :=
    hm_doob.mono_ac (absolutelyContinuous_doobMeasure hc_ω hωb)
  have heq : heatMaximalOp μ P f = fun x ↦ ENNReal.ofReal (ω x) *
      heatMaximalOp (doobMeasure μ ω) (doobKernel P ω) (fun y ↦ (ω y : ℂ)⁻¹ * f y) x := by
    ext x
    rw [heatMaximalOp_doob hω f x, ← mul_assoc,
      ← ENNReal.ofReal_mul (hω.pos x).le, mul_inv_cancel₀ (hω.ne_zero x),
      ENNReal.ofReal_one, one_mul]
  rw [heq]
  exact (ENNReal.continuous_ofReal.measurable.comp hω.measurable).aemeasurable.mul hm_μ

/-- Converting a standard `(doobMeasure μ ω, 1)`-atom `ã` into a `(μ, ω)`-atom
`a = (c_ω² / C_ω) * ω * ã`. -/
theorem isWeightedHardyAtom_of_doobAtom {ω : Y → ℝ} {c C : ℝ} (hc : 0 < c) (hle : c ≤ C)
    (hω_m : Measurable ω) (hb : ∀ x : Y, c ≤ ω x ∧ ω x ≤ C)
    {a_tilde : Y → ℂ} {y₀ : Y} {r : ℝ} (hr : 0 < r)
    (hpos : 0 < μ (ball y₀ r)) (hlt : μ (ball y₀ r) < ⊤)
    (hint : Integrable a_tilde (doobMeasure μ ω))
    (hsupp : ∀ x, x ∉ ball y₀ r → a_tilde x = 0)
    (hinf : eLpNorm a_tilde ∞ (doobMeasure μ ω) ≤ (doobMeasure μ ω (ball y₀ r))⁻¹)
    (hzero : ∫ x, a_tilde x ∂(doobMeasure μ ω) = 0) :
    IsWeightedHardyAtom μ ω (fun x ↦ Complex.ofReal (c ^ 2 / C * ω x) * a_tilde x) := by
  have hC : 0 < C := hc.trans_le hle
  have hm : Measurable (fun x ↦ ENNReal.ofReal (ω x ^ 2)) :=
    ENNReal.measurable_ofReal.comp (hω_m.pow_const 2)
  have hac : μ ≪ doobMeasure μ ω := absolutelyContinuous_doobMeasure hc hb
  have ha_aestr : AEStronglyMeasurable
      (fun x ↦ Complex.ofReal (c ^ 2 / C * ω x) * a_tilde x) μ :=
    (Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul hω_m)).aestronglyMeasurable.mul (hint.aestronglyMeasurable.mono_ac hac)
  have ha_int : Integrable (fun x ↦ Complex.ofReal (c ^ 2 / C * ω x) * a_tilde x) μ := by
    refine ⟨ha_aestr, ?_⟩
    rw [HasFiniteIntegral]
    have hdm_fin : ∫⁻ x, ‖a_tilde x‖ₑ ∂(doobMeasure μ ω) < ⊤ := hint.2
    rw [doobMeasure_def, lintegral_withDensity_eq_lintegral_mul_non_measurable μ hm
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hdm_fin
    calc ∫⁻ x, ‖Complex.ofReal (c ^ 2 / C * ω x) * a_tilde x‖ₑ ∂μ
      _ ≤ ∫⁻ x, ENNReal.ofReal (ω x ^ 2) * ‖a_tilde x‖ₑ ∂μ := by
        refine lintegral_mono fun x ↦ ?_
        have hωx : 0 < ω x := hc.trans_le (hb x).1
        rw [eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity)]
        gcongr
        have h1 : c ^ 2 / C * ω x ≤ ω x ^ 2 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hC]
          have hsq : c ^ 2 ≤ ω x ^ 2 := by nlinarith [(hb x).1]
          nlinarith [(hb x).2]
        exact h1
      _ < ⊤ := hdm_fin
  refine ⟨ha_int, y₀, r, hr, hpos, hlt, fun x hx ↦ by dsimp only; rw [hsupp x hx, mul_zero],
    ?_, ?_⟩
  · rw [eLpNorm_exponent_top ha_aestr]
    have hae_dm : ∀ᵐ x ∂(doobMeasure μ ω), ‖a_tilde x‖ₑ ≤ (doobMeasure μ ω (ball y₀ r))⁻¹ := by
      filter_upwards [ae_le_eLpNormEssSup (f := a_tilde) (μ := doobMeasure μ ω)] with x hx
      exact hx.trans ((eLpNorm_exponent_top hint.aestronglyMeasurable).symm ▸ hinf)
    have hae_μ : ∀ᵐ x ∂μ, ‖a_tilde x‖ₑ ≤ (doobMeasure μ ω (ball y₀ r))⁻¹ := hac.ae_le hae_dm
    have hvol_le : ENNReal.ofReal (c ^ 2) * μ (ball y₀ r) ≤ doobMeasure μ ω (ball y₀ r) :=
      (doobMeasure_bounds μ hc hb measurableSet_ball).1
    have hinv_le : (doobMeasure μ ω (ball y₀ r))⁻¹ ≤
        ENNReal.ofReal (c ^ 2)⁻¹ * (μ (ball y₀ r))⁻¹ := by
      calc (doobMeasure μ ω (ball y₀ r))⁻¹
        _ ≤ (ENNReal.ofReal (c ^ 2) * μ (ball y₀ r))⁻¹ := ENNReal.inv_le_inv.mpr hvol_le
        _ = (ENNReal.ofReal (c ^ 2))⁻¹ * (μ (ball y₀ r))⁻¹ :=
          ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hc)).ne')
            (Or.inl ENNReal.ofReal_ne_top)
        _ = ENNReal.ofReal (c ^ 2)⁻¹ * (μ (ball y₀ r))⁻¹ := by
          rw [ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hc)]
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [hae_μ] with x hx
    have hωx : 0 < ω x := hc.trans_le (hb x).1
    rw [eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    calc ENNReal.ofReal (c ^ 2 / C * ω x) * ‖a_tilde x‖ₑ
      _ ≤ ENNReal.ofReal (c ^ 2) * (ENNReal.ofReal (c ^ 2)⁻¹ * (μ (ball y₀ r))⁻¹) := by
        refine mul_le_mul ?_ (hx.trans hinv_le) zero_le zero_le
        refine ENNReal.ofReal_le_ofReal ?_
        calc c ^ 2 / C * ω x ≤ c ^ 2 / C * C :=
            mul_le_mul_of_nonneg_left (hb x).2 (by positivity)
          _ = c ^ 2 := div_mul_cancel₀ _ hC.ne'
      _ = (μ (ball y₀ r))⁻¹ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg c),
          mul_inv_cancel₀ (sq_pos_of_pos hc).ne', ENNReal.ofReal_one, one_mul]
  · have hrew : (fun x ↦ Complex.ofReal (c ^ 2 / C * ω x) * a_tilde x * (ω x : ℂ)) =
        fun x ↦ Complex.ofReal (c ^ 2 / C) *
          ((ENNReal.ofReal (ω x ^ 2)).toReal • a_tilde x) := by
      ext x
      rw [Complex.real_smul, ENNReal.toReal_ofReal (sq_nonneg _), Complex.ofReal_mul,
        Complex.ofReal_pow]
      ring
    rw [hrew, integral_const_mul, ← integral_withDensity_eq_integral_toReal_smul hm
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← doobMeasure_def, hzero, mul_zero]

end DoobBridge

/-! ### 4. Uniform `H¹(A)` Bound on `(μ, ω)`-Atoms -/

section ForwardAtomicBound

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
variable {μ : Measure Y}

/-- **Forward atomic bound**: under `(D)`, `(UG)`, `(LG)`, symmetry, measurability,
Chapman–Kolmogorov, and an `A`-harmonic weight `ω`, there exists `C_atom > 0` such that EVERY
`(μ, ω)`-atom `a` lies in `H¹(A)` with `eSemigroupHardyNorm μ P a ≤ ENNReal.ofReal C_atom`. -/
theorem eSemigroupHardyNorm_le_of_isWeightedHardyAtom {P : ℝ → Y → Y → ℝ} {ω : Y → ℝ}
    {d C_d C₁ c₁ C₂ c₂ : ℝ} (hω : IsHarmonicWeight μ P ω)
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hCK : HasChapmanKolmogorov μ P)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤) :
    ∃ C_atom > 0, ∀ {a : Y → ℂ}, IsWeightedHardyAtom μ ω a →
      eSemigroupHardyNorm μ P a ≤ ENNReal.ofReal C_atom := by
  have hd_pos : 0 < d := hD.dim_pos
  have hCd_pos : 0 < C_d := hD.const_pos
  have hC₂_pos : 0 < C₂ := hUG.1
  have hc₂_pos : 0 < c₂ := hUG.2.1
  have : TopologicalSpace.SeparableSpace Y :=
    (hD.isDoublingMetricMeasure hBall).toSeparableSpace
  obtain ⟨c_ω, C_ω, hc_ω, hle_ω, hωb⟩ := hω.bounds
  have hC_ω : 0 < C_ω := hc_ω.trans_le hle_ω
  obtain ⟨K₂, hK₂_pos, hL2⟩ := hUG.lintegral_rpow_heatMaximalOp_le hD (p := 2) (by norm_num)
  obtain ⟨γ, c_h, C_h, hγ_pos, hc_h_pos, hC_h_pos, hholder⟩ :=
    hω.holder_regKernel_div hD hUG hLG hSymm hMeas hCK hBall
  obtain ⟨C_e1, hC_e1, he1⟩ := exists_rpow_mul_exp_neg_sq_le (α := d + 1) (c := 4 * c₂)
    (by positivity) (by positivity)
  obtain ⟨C_e2, hC_e2, he2⟩ := exists_rpow_mul_exp_neg_sq_le (α := d + γ) (c := 4 * c_h)
    (by positivity) (by positivity)
  set β : ℝ := min γ 1
  have hβ_pos : 0 < β := lt_min hγ_pos zero_lt_one
  have hβ_le_γ : β ≤ γ := min_le_left _ _
  have hβ_le_1 : β ≤ 1 := min_le_right _ _
  set C_sm : ℝ := C₂ * C_d * (2 : ℝ) ^ d * C_e1
  have hC_sm_pos : 0 < C_sm := by
    have : 0 < (2 : ℝ) ^ d := Real.rpow_pos_of_pos two_pos d; positivity
  set C_lg1 : ℝ := C_ω * C_h * C_d * (2 : ℝ) ^ d * C_e2
  have hC_lg1_pos : 0 < C_lg1 := by
    have : 0 < (2 : ℝ) ^ d := Real.rpow_pos_of_pos two_pos d; positivity
  set C_lg2 : ℝ := C_ω * C_h * C_d * (2 : ℝ) ^ d
  have hC_lg2_pos : 0 < C_lg2 := by
    have : 0 < (2 : ℝ) ^ d := Real.rpow_pos_of_pos two_pos d; positivity
  set C_off : ℝ := max C_sm (max C_lg1 C_lg2)
  have hC_off_pos : 0 < C_off := lt_of_lt_of_le hC_sm_pos (le_max_left _ _)
  set q : ℝ := (2 : ℝ) ^ (-β)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos two_pos _
  have hq_lt1 : q < 1 := by
    change (2 : ℝ) ^ (-β) < 1
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  set C_loc : ℝ := C_d * (2 : ℝ) ^ d + K₂
  have hC_loc_pos : 0 < C_loc := by
    have : 0 < (2 : ℝ) ^ d := Real.rpow_pos_of_pos two_pos d; positivity
  set C_tail : ℝ := C_off * C_d * (2 : ℝ) ^ d * (1 - q)⁻¹
  have hC_tail_pos : 0 < C_tail := by
    have : 0 < (2 : ℝ) ^ d := Real.rpow_pos_of_pos two_pos d
    have : 0 < 1 - q := sub_pos.mpr hq_lt1
    positivity
  refine ⟨C_loc + C_tail, by positivity, fun {a} ha ↦ ?_⟩
  have hL1_a : ∫⁻ y, ‖a y‖ₑ ∂μ ≤ 1 := ha.lintegral_enorm_le_one
  obtain ⟨hint, y₀, r, hr, hpos, hlt, hsupp, hinf, hzero⟩ := ha
  have hL1_real : ∫ y, ‖a y‖ ∂μ ≤ 1 := by
    rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one, ENNReal.ofReal_one,
      ofReal_integral_norm_eq_lintegral_eNorm hint]
    exact hL1_a
  -- Split `∫⁻ heatMaximalOp μ P a = local(2B) + off-diagonal((2B)ᶜ)`
  have hsplit : eSemigroupHardyNorm μ P a =
      (∫⁻ x in ball y₀ (2 * r), heatMaximalOp μ P a x ∂μ) +
        (∫⁻ x in (ball y₀ (2 * r))ᶜ, heatMaximalOp μ P a x ∂μ) := by
    rw [eSemigroupHardyNorm_def,
      ← lintegral_add_compl _ (measurableSet_ball : MeasurableSet (ball y₀ (2 * r)))]
  rw [hsplit, ENNReal.ofReal_add hC_loc_pos.le hC_tail_pos.le]
  refine add_le_add ?_ ?_
  · -- Part 1: Local estimate on `2B = ball y₀ (2 * r)` via `u ≤ s + s⁻¹ * u^2` (`s = (μ B)⁻¹`)
    set s : ℝ≥0∞ := (μ (ball y₀ r))⁻¹
    have hs_pos : s ≠ 0 := ENNReal.inv_ne_zero.mpr hlt.ne
    have hs_top : s ≠ ⊤ := (ENNReal.inv_lt_top.mpr hpos).ne
    have hyoung : ∀ u : ℝ≥0∞, u ≤ s + s⁻¹ * u ^ (2 : ℝ) := fun u ↦ by
      rcases le_or_gt u s with hle | hgt
      · exact hle.trans le_self_add
      · refine le_add_of_nonneg_of_le zero_le ?_
        calc u = s⁻¹ * (s * u) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hs_pos hs_top, one_mul]
          _ ≤ s⁻¹ * (u * u) := mul_le_mul_right (mul_le_mul_left hgt.le u) _
          _ = s⁻¹ * u ^ (2 : ℝ) := by rw [ENNReal.rpow_two, sq]
    have h2B : μ (ball y₀ (2 * r)) ≤ ENNReal.ofReal (C_d * (2 : ℝ) ^ d) * μ (ball y₀ r) :=
      hD.measure_ball_mul_le y₀ hr (by norm_num)
    have hL2_a : ∫⁻ x, heatMaximalOp μ P a x ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal K₂ * s := by
      calc ∫⁻ x, heatMaximalOp μ P a x ^ (2 : ℝ) ∂μ
        _ ≤ ENNReal.ofReal K₂ * ∫⁻ x, ‖a x‖ₑ ^ (2 : ℝ) ∂μ :=
          hL2 hint.aestronglyMeasurable.aemeasurable
        _ ≤ ENNReal.ofReal K₂ * s :=
          mul_le_mul_right (lintegral_sq_enorm_le_of_atom_ball hint hpos hlt hsupp hinf) _
    calc ∫⁻ x in ball y₀ (2 * r), heatMaximalOp μ P a x ∂μ
      _ ≤ ∫⁻ x in ball y₀ (2 * r), (s + s⁻¹ * heatMaximalOp μ P a x ^ (2 : ℝ)) ∂μ :=
        setLIntegral_mono' measurableSet_ball fun x _ ↦ hyoung _
      _ = (∫⁻ _ in ball y₀ (2 * r), s ∂μ) +
            ∫⁻ x in ball y₀ (2 * r), s⁻¹ * heatMaximalOp μ P a x ^ (2 : ℝ) ∂μ :=
        lintegral_add_left measurable_const _
      _ ≤ s * μ (ball y₀ (2 * r)) + s⁻¹ * ∫⁻ x, heatMaximalOp μ P a x ^ (2 : ℝ) ∂μ := by
        rw [setLIntegral_const, lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hs_pos)]
        exact add_le_add le_rfl (mul_le_mul_right (setLIntegral_le_lintegral _ _) _)
      _ ≤ s * (ENNReal.ofReal (C_d * (2 : ℝ) ^ d) * μ (ball y₀ r)) +
            s⁻¹ * (ENNReal.ofReal K₂ * s) :=
        add_le_add (mul_le_mul_right h2B _) (mul_le_mul_right hL2_a _)
      _ = ENNReal.ofReal (C_d * (2 : ℝ) ^ d) + ENNReal.ofReal K₂ := by
        have h1 : s * (ENNReal.ofReal (C_d * (2 : ℝ) ^ d) * μ (ball y₀ r)) =
            ENNReal.ofReal (C_d * (2 : ℝ) ^ d) := by
          rw [mul_left_comm, ENNReal.inv_mul_cancel hpos.ne' hlt.ne, mul_one]
        have h2 : s⁻¹ * (ENNReal.ofReal K₂ * s) = ENNReal.ofReal K₂ := by
          rw [mul_left_comm, ENNReal.inv_mul_cancel hs_pos hs_top, mul_one]
        rw [h1, h2]
      _ = ENNReal.ofReal C_loc := by
        rw [← ENNReal.ofReal_add (by
          have : 0 < (2 : ℝ) ^ d := Real.rpow_pos_of_pos two_pos d; positivity) hK₂_pos.le]
  · -- Part 2: Off-diagonal pointwise estimate on `(2B)ᶜ`
    have hoff : ∀ x : Y, x ∉ ball y₀ (2 * r) →
        heatMaximalOp μ P a x ≤
          ENNReal.ofReal C_off * (μ (ball y₀ (dist x y₀)))⁻¹ *
            ENNReal.ofReal ((r / dist x y₀) ^ β) := fun x hx ↦ by
      have hdx_ge : 2 * r ≤ dist x y₀ := by rwa [mem_ball, not_lt] at hx
      have hdx_pos : 0 < dist x y₀ := by linarith
      have hratio_pos : 0 < r / dist x y₀ := div_pos hr hdx_pos
      have hratio_le1 : r / dist x y₀ ≤ 1 := (div_le_one hdx_pos).mpr (by linarith)
      have hvx_pos : 0 < (μ (ball y₀ (dist x y₀))).toReal :=
        ENNReal.toReal_pos (hBall y₀ (dist x y₀) hdx_pos).1.ne'
          (hBall y₀ (dist x y₀) hdx_pos).2.ne
      have hvx_eq : ENNReal.ofReal (μ (ball y₀ (dist x y₀))).toReal⁻¹ =
          (μ (ball y₀ (dist x y₀)))⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos hvx_pos,
          ENNReal.ofReal_toReal (hBall y₀ (dist x y₀) hdx_pos).2.ne]
      refine heatMaximalOp_le fun t ht ↦ ?_
      have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
      have hP_int : Integrable (fun y ↦ (P t x y : ℂ) * a y) μ :=
        integrable_kernel_mul hUG hSymm hMeas ht hint x
      by_cases htr : t ≤ r ^ 2
      · -- Small-time regime `0 < t ≤ r²`
        have hst_le_r : Real.sqrt t ≤ r := by
          calc Real.sqrt t ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt htr
            _ = r := Real.sqrt_sq hr.le
        have hkern : ∀ y : Y, ‖(P t x y : ℂ) * a y‖ ≤
            (C_sm * (μ (ball y₀ (dist x y₀))).toReal⁻¹ * (r / dist x y₀) ^ β) * ‖a y‖ := fun y ↦ by
          by_cases hy : y ∈ ball y₀ r
          · rw [mem_ball] at hy
            have hdxy : dist x y₀ / 2 ≤ dist x y := by
              have htri := dist_triangle x y y₀
              linarith
            have hv_yt_pos : 0 < (μ (ball y (Real.sqrt t))).toReal :=
              ENNReal.toReal_pos (hBall y (Real.sqrt t) hst).1.ne'
                (hBall y (Real.sqrt t) hst).2.ne
            have hball_sub : ball y₀ (dist x y₀) ⊆ ball y (2 * dist x y₀) := fun z hz ↦ by
              rw [mem_ball] at hz ⊢
              calc dist z y ≤ dist z y₀ + dist y₀ y := dist_triangle _ _ _
                _ < dist x y₀ + r := add_lt_add hz (by rwa [dist_comm])
                _ ≤ 2 * dist x y₀ := by linarith
            have hratio_ge1 : 1 ≤ 2 * dist x y₀ / Real.sqrt t :=
              (one_le_div hst).mpr (by linarith)
            have hvol_cmp : μ (ball y₀ (dist x y₀)) ≤
                ENNReal.ofReal (C_d * (2 * dist x y₀ / Real.sqrt t) ^ d) *
                  μ (ball y (Real.sqrt t)) := by
              calc μ (ball y₀ (dist x y₀))
                _ ≤ μ (ball y (2 * dist x y₀)) := measure_mono hball_sub
                _ = μ (ball y ((2 * dist x y₀ / Real.sqrt t) * Real.sqrt t)) := by
                  rw [div_mul_cancel₀ _ hst.ne']
                _ ≤ ENNReal.ofReal (C_d * (2 * dist x y₀ / Real.sqrt t) ^ d) *
                      μ (ball y (Real.sqrt t)) :=
                  hD.measure_ball_mul_le y hst hratio_ge1
            have hvol_real : (μ (ball y₀ (dist x y₀))).toReal ≤
                C_d * (2 * dist x y₀ / Real.sqrt t) ^ d * (μ (ball y (Real.sqrt t))).toReal := by
              have hfin : ENNReal.ofReal (C_d * (2 * dist x y₀ / Real.sqrt t) ^ d) *
                  μ (ball y (Real.sqrt t)) ≠ ⊤ :=
                ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hBall y (Real.sqrt t) hst).2.ne
              have h1 := ENNReal.toReal_mono hfin hvol_cmp
              rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
            have hinv_cmp : (μ (ball y (Real.sqrt t))).toReal⁻¹ ≤
                C_d * (2 : ℝ) ^ d * (dist x y₀ / Real.sqrt t) ^ d *
                  (μ (ball y₀ (dist x y₀))).toReal⁻¹ := by
              have h1 : (μ (ball y (Real.sqrt t))).toReal⁻¹ ≤
                  C_d * (2 * dist x y₀ / Real.sqrt t) ^ d * (μ (ball y₀ (dist x y₀))).toReal⁻¹ := by
                rw [inv_eq_one_div, inv_eq_one_div, mul_one_div,
                  div_le_div_iff₀ hv_yt_pos hvx_pos]; linarith
              refine h1.trans_eq ?_
              rw [mul_div_assoc, Real.mul_rpow (by norm_num) (by positivity)]; ring
            set u : ℝ := dist x y₀ / Real.sqrt t
            have hu_pos : 0 < u := div_pos hdx_pos hst
            have hexp_le : Real.exp (-(dist x y) ^ 2 / (c₂ * t)) ≤
                Real.exp (-u ^ 2 / (4 * c₂)) := by
              refine Real.exp_le_exp.mpr ?_
              have hsq : (dist x y₀ / 2) ^ 2 ≤ (dist x y) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hdxy 2
              have hu_sq : u ^ 2 / (4 * c₂) = (dist x y₀ / 2) ^ 2 / (c₂ * t) := by
                dsimp only [u]; rw [div_pow, Real.sq_sqrt ht.le]; ring
              rw [neg_div, neg_div, neg_le_neg_iff, hu_sq]
              exact div_le_div_of_nonneg_right hsq (by positivity)
            have hP_le : |P t x y| ≤
                C_sm * (μ (ball y₀ (dist x y₀))).toReal⁻¹ * (r / dist x y₀) ^ β := by
              calc |P t x y|
                _ ≤ C₂ * (μ (ball y (Real.sqrt t))).toReal⁻¹ *
                      Real.exp (-(dist x y) ^ 2 / (c₂ * t)) := hUG.2.2 t ht x y
                _ ≤ C₂ * (C_d * (2 : ℝ) ^ d * u ^ d * (μ (ball y₀ (dist x y₀))).toReal⁻¹) *
                      Real.exp (-u ^ 2 / (4 * c₂)) := by
                  refine mul_le_mul (mul_le_mul_of_nonneg_left hinv_cmp hC₂_pos.le) hexp_le
                    (Real.exp_pos _).le (by positivity)
                _ = C₂ * C_d * (2 : ℝ) ^ d * (μ (ball y₀ (dist x y₀))).toReal⁻¹ *
                      (u ^ (d + 1) * Real.exp (-u ^ 2 / (4 * c₂))) * (Real.sqrt t / dist x y₀) := by
                  rw [Real.rpow_add hu_pos, Real.rpow_one]
                  dsimp only [u]; field_simp [hst.ne', hdx_pos.ne']
                _ ≤ C₂ * C_d * (2 : ℝ) ^ d * (μ (ball y₀ (dist x y₀))).toReal⁻¹ *
                      C_e1 * (r / dist x y₀) := by
                  have hfac_nn : 0 ≤ C₂ * C_d * (2 : ℝ) ^ d *
                      (μ (ball y₀ (dist x y₀))).toReal⁻¹ := by
                    have : 0 < (2 : ℝ) ^ d := Real.rpow_pos_of_pos two_pos d; positivity
                  exact mul_le_mul (mul_le_mul_of_nonneg_left (he1 u hu_pos.le) hfac_nn)
                    (div_le_div_of_nonneg_right hst_le_r hdx_pos.le) (by positivity) (by positivity)
                _ ≤ C_sm * (μ (ball y₀ (dist x y₀))).toReal⁻¹ * (r / dist x y₀) ^ β := by
                  have hr1 : r / dist x y₀ ≤ (r / dist x y₀) ^ β := by
                    calc r / dist x y₀ = (r / dist x y₀) ^ (1 : ℝ) := (Real.rpow_one _).symm
                      _ ≤ (r / dist x y₀) ^ β :=
                        Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_le1 hβ_le_1
                  dsimp only [C_sm]
                  have h1 : C₂ * C_d * (2 : ℝ) ^ d * (μ (ball y₀ (dist x y₀))).toReal⁻¹ * C_e1 =
                      C₂ * C_d * (2 : ℝ) ^ d * C_e1 * (μ (ball y₀ (dist x y₀))).toReal⁻¹ := by ring
                  rw [h1]
                  exact mul_le_mul_of_nonneg_left hr1 (by positivity)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right hP_le (norm_nonneg _)
          · rw [hsupp y hy, mul_zero, norm_zero, mul_zero]
        have hnorm : ‖∫ y, (P t x y : ℂ) * a y ∂μ‖ ≤
            C_sm * (μ (ball y₀ (dist x y₀))).toReal⁻¹ * (r / dist x y₀) ^ β := by
          calc ‖∫ y, (P t x y : ℂ) * a y ∂μ‖
            _ ≤ ∫ y, ‖(P t x y : ℂ) * a y‖ ∂μ := norm_integral_le_integral_norm _
            _ ≤ ∫ y, (C_sm * (μ (ball y₀ (dist x y₀))).toReal⁻¹ * (r / dist x y₀) ^ β) *
                  ‖a y‖ ∂μ :=
              integral_mono hP_int.norm (hint.norm.const_mul _) hkern
            _ = (C_sm * (μ (ball y₀ (dist x y₀))).toReal⁻¹ * (r / dist x y₀) ^ β) *
                  ∫ y, ‖a y‖ ∂μ := integral_const_mul _ _
            _ ≤ C_sm * (μ (ball y₀ (dist x y₀))).toReal⁻¹ * (r / dist x y₀) ^ β :=
              mul_le_of_le_one_right (by positivity) hL1_real
        rw [← ofReal_norm]
        calc ENNReal.ofReal ‖∫ y, (P t x y : ℂ) * a y ∂μ‖
          _ ≤ ENNReal.ofReal (C_sm * (μ (ball y₀ (dist x y₀))).toReal⁻¹ * (r / dist x y₀) ^ β) :=
            ENNReal.ofReal_le_ofReal hnorm
          _ ≤ ENNReal.ofReal
                (C_off * (μ (ball y₀ (dist x y₀))).toReal⁻¹ * (r / dist x y₀) ^ β) := by
            gcongr; exact le_max_left _ _
          _ = ENNReal.ofReal C_off * (μ (ball y₀ (dist x y₀)))⁻¹ *
                ENNReal.ofReal ((r / dist x y₀) ^ β) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hC_off_pos.le, hvx_eq]
      · -- Large-time regime `r² < t` (so `r < √t`, using cancellation `∫ a * ω = 0` + `conlip`)
        push Not at htr
        have hr_lt_st : r < Real.sqrt t := by
          calc r = Real.sqrt (r ^ 2) := (Real.sqrt_sq hr.le).symm
            _ < Real.sqrt t := Real.sqrt_lt_sqrt (sq_nonneg r) htr
        have hreg_eq : ∫ y, (P t x y : ℂ) * a y ∂μ =
            ∫ y, (regKernel μ P t x y : ℂ) * a y ∂μ :=
          heatOp_eq_regKernel hSymm hCK ht a x
        have hint_reg : Integrable (fun y ↦ (regKernel μ P t x y : ℂ) * a y) μ :=
          integrable_regKernel_mul hD hUG hSymm hMeas hBall ht hint x
        have hint_aω : Integrable (fun y ↦ a y * (ω y : ℂ)) μ :=
          (hint.bdd_mul (c := C_ω)
            (Complex.continuous_ofReal.measurable.comp hω.measurable).aestronglyMeasurable
            (.of_forall fun y ↦ by
              dsimp only [Function.comp_apply]
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hω.pos y)]
              exact (hωb y).2)).congr (.of_forall fun y ↦ mul_comm _ _)
        have hcancel : ∫ y, (regKernel μ P t x y : ℂ) * a y ∂μ =
            ∫ y, ((regKernel μ P t x y / ω y - regKernel μ P t x y₀ / ω y₀ : ℝ) : ℂ) *
              (a y * (ω y : ℂ)) ∂μ := by
          have hsub : (fun y ↦ ((regKernel μ P t x y / ω y - regKernel μ P t x y₀ / ω y₀ : ℝ) : ℂ) *
                (a y * (ω y : ℂ))) =
              fun y ↦ (regKernel μ P t x y : ℂ) * a y -
                ((regKernel μ P t x y₀ / ω y₀ : ℝ) : ℂ) * (a y * (ω y : ℂ)) := by
            ext y
            rw [Complex.ofReal_sub, Complex.ofReal_div]
            have hωy : (ω y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hω.ne_zero y)
            field_simp [hωy]
          rw [hsub, integral_sub hint_reg (hint_aω.const_mul _), integral_const_mul, hzero,
            mul_zero, sub_zero]
        have hkern_lg : ∀ y : Y,
            ‖((regKernel μ P t x y / ω y - regKernel μ P t x y₀ / ω y₀ : ℝ) : ℂ) *
                (a y * (ω y : ℂ))‖ ≤
              (max C_lg1 C_lg2 * (μ (ball y₀ (dist x y₀))).toReal⁻¹ *
                (r / dist x y₀) ^ β) * ‖a y‖ := fun y ↦ by
          by_cases hy : y ∈ ball y₀ r
          · rw [mem_ball] at hy
            have hdxy : dist x y₀ / 2 ≤ dist x y := by
              have htri := dist_triangle x y y₀
              linarith
            have hhold := hholder t ht x y y₀ (hy.le.trans hr_lt_st.le)
            have hv_xt_pos : 0 < (μ (ball x (Real.sqrt t))).toReal :=
              ENNReal.toReal_pos (hBall x (Real.sqrt t) hst).1.ne'
                (hBall x (Real.sqrt t) hst).2.ne
            have hbound_diff : |regKernel μ P t x y / ω y - regKernel μ P t x y₀ / ω y₀| * ω y ≤
                max C_lg1 C_lg2 * (μ (ball y₀ (dist x y₀))).toReal⁻¹ * (r / dist x y₀) ^ γ := by
              by_cases hst_le : Real.sqrt t ≤ dist x y₀
              · -- Subcase `r < √t ≤ dist x y₀`
                have hball_sub : ball y₀ (dist x y₀) ⊆ ball x (2 * dist x y₀) := fun z hz ↦ by
                  rw [mem_ball] at hz ⊢
                  calc dist z x ≤ dist z y₀ + dist y₀ x := dist_triangle _ _ _
                    _ < dist x y₀ + dist x y₀ := by rw [dist_comm y₀ x]; linarith
                    _ = 2 * dist x y₀ := by ring
                have hvol_cmp : μ (ball y₀ (dist x y₀)) ≤
                    ENNReal.ofReal (C_d * (2 * dist x y₀ / Real.sqrt t) ^ d) *
                      μ (ball x (Real.sqrt t)) := by
                  calc μ (ball y₀ (dist x y₀))
                    _ ≤ μ (ball x (2 * dist x y₀)) := measure_mono hball_sub
                    _ = μ (ball x ((2 * dist x y₀ / Real.sqrt t) * Real.sqrt t)) := by
                      rw [div_mul_cancel₀ _ hst.ne']
                    _ ≤ ENNReal.ofReal (C_d * (2 * dist x y₀ / Real.sqrt t) ^ d) *
                          μ (ball x (Real.sqrt t)) :=
                      hD.measure_ball_mul_le x hst ((one_le_div hst).mpr (by linarith))
                have hvol_real : (μ (ball y₀ (dist x y₀))).toReal ≤
                    C_d * (2 * dist x y₀ / Real.sqrt t) ^ d *
                      (μ (ball x (Real.sqrt t))).toReal := by
                  have h1 := ENNReal.toReal_mono
                    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hBall x (Real.sqrt t) hst).2.ne)
                    hvol_cmp
                  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
                have hinv_cmp : (μ (ball x (Real.sqrt t))).toReal⁻¹ ≤
                    C_d * (2 : ℝ) ^ d * (dist x y₀ / Real.sqrt t) ^ d *
                      (μ (ball y₀ (dist x y₀))).toReal⁻¹ := by
                  have h1 : (μ (ball x (Real.sqrt t))).toReal⁻¹ ≤
                      C_d * (2 * dist x y₀ / Real.sqrt t) ^ d *
                        (μ (ball y₀ (dist x y₀))).toReal⁻¹ := by
                    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div,
                      div_le_div_iff₀ hv_xt_pos hvx_pos]; linarith
                  refine h1.trans_eq ?_
                  rw [mul_div_assoc, Real.mul_rpow (by norm_num) (by positivity)]; ring
                set u : ℝ := dist x y₀ / Real.sqrt t
                have hu_pos : 0 < u := div_pos hdx_pos hst
                have hexp_le : Real.exp (-(dist x y) ^ 2 / (c_h * t)) ≤
                    Real.exp (-u ^ 2 / (4 * c_h)) := by
                  refine Real.exp_le_exp.mpr ?_
                  have hsq : (dist x y₀ / 2) ^ 2 ≤ (dist x y) ^ 2 :=
                    pow_le_pow_left₀ (by positivity) hdxy 2
                  have hu_sq : u ^ 2 / (4 * c_h) = (dist x y₀ / 2) ^ 2 / (c_h * t) := by
                    dsimp only [u]; rw [div_pow, Real.sq_sqrt ht.le]; ring
                  rw [neg_div, neg_div, neg_le_neg_iff, hu_sq]
                  exact div_le_div_of_nonneg_right hsq (by positivity)
                have hdy_le : (dist y y₀ / Real.sqrt t) ^ γ ≤ (r / Real.sqrt t) ^ γ :=
                  Real.rpow_le_rpow (div_nonneg dist_nonneg hst.le)
                    (div_le_div_of_nonneg_right hy.le hst.le) hγ_pos.le
                calc |regKernel μ P t x y / ω y - regKernel μ P t x y₀ / ω y₀| * ω y
                  _ ≤ (C_h * (μ (ball x (Real.sqrt t))).toReal⁻¹ *
                        (dist y y₀ / Real.sqrt t) ^ γ *
                        Real.exp (-(dist x y) ^ 2 / (c_h * t))) * C_ω :=
                    mul_le_mul hhold (hωb y).2 (hω.pos y).le (by positivity)
                  _ ≤ C_ω * C_h *
                        (C_d * (2 : ℝ) ^ d * u ^ d * (μ (ball y₀ (dist x y₀))).toReal⁻¹) *
                        (r / Real.sqrt t) ^ γ * Real.exp (-u ^ 2 / (4 * c_h)) := by
                    have h1 : C_h * (μ (ball x (Real.sqrt t))).toReal⁻¹ *
                          (dist y y₀ / Real.sqrt t) ^ γ *
                          Real.exp (-(dist x y) ^ 2 / (c_h * t)) * C_ω =
                        C_ω * C_h * (μ (ball x (Real.sqrt t))).toReal⁻¹ *
                          (dist y y₀ / Real.sqrt t) ^ γ *
                          Real.exp (-(dist x y) ^ 2 / (c_h * t)) := by ring
                    rw [h1]
                    gcongr
                  _ = C_ω * C_h * C_d * (2 : ℝ) ^ d * (μ (ball y₀ (dist x y₀))).toReal⁻¹ *
                        (u ^ (d + γ) * Real.exp (-u ^ 2 / (4 * c_h))) * (r / dist x y₀) ^ γ := by
                    rw [Real.rpow_add hu_pos]
                    have hpow_eq2 : (r / Real.sqrt t) ^ γ = u ^ γ * (r / dist x y₀) ^ γ := by
                      rw [← Real.mul_rpow hu_pos.le hratio_pos.le]
                      dsimp only [u]; rw [div_mul_div_cancel₀' hdx_pos.ne']
                    rw [hpow_eq2]; ring
                  _ ≤ C_lg1 * (μ (ball y₀ (dist x y₀))).toReal⁻¹ * (r / dist x y₀) ^ γ := by
                    dsimp only [C_lg1]
                    have h1 : C_ω * C_h * C_d * (2 : ℝ) ^ d * (μ (ball y₀ (dist x y₀))).toReal⁻¹ *
                          (u ^ (d + γ) * Real.exp (-u ^ 2 / (4 * c_h))) * (r / dist x y₀) ^ γ ≤
                        C_ω * C_h * C_d * (2 : ℝ) ^ d * (μ (ball y₀ (dist x y₀))).toReal⁻¹ *
                          C_e2 * (r / dist x y₀) ^ γ := by
                      have : 0 < (2 : ℝ) ^ d := Real.rpow_pos_of_pos two_pos d
                      have : 0 < (r / dist x y₀) ^ γ := Real.rpow_pos_of_pos hratio_pos γ
                      gcongr; exact he2 u hu_pos.le
                    exact h1.trans_eq (by ring)
                  _ ≤ max C_lg1 C_lg2 * (μ (ball y₀ (dist x y₀))).toReal⁻¹ *
                        (r / dist x y₀) ^ γ := by
                    gcongr; exact le_max_left _ _
              · -- Subcase `dist x y₀ < √t`
                push Not at hst_le
                have hball_sub : ball y₀ (dist x y₀) ⊆ ball x (2 * Real.sqrt t) := fun z hz ↦ by
                  rw [mem_ball] at hz ⊢
                  calc dist z x ≤ dist z y₀ + dist y₀ x := dist_triangle _ _ _
                    _ < dist x y₀ + dist x y₀ := by rw [dist_comm y₀ x]; linarith
                    _ < 2 * Real.sqrt t := by linarith
                have hvol_cmp : μ (ball y₀ (dist x y₀)) ≤
                    ENNReal.ofReal (C_d * (2 : ℝ) ^ d) * μ (ball x (Real.sqrt t)) :=
                  (measure_mono hball_sub).trans (hD.measure_ball_mul_le x hst (by norm_num))
                have hvol_real : (μ (ball y₀ (dist x y₀))).toReal ≤
                    C_d * (2 : ℝ) ^ d * (μ (ball x (Real.sqrt t))).toReal := by
                  have h1 := ENNReal.toReal_mono
                    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hBall x (Real.sqrt t) hst).2.ne)
                    hvol_cmp
                  have : 0 < (2 : ℝ) ^ d := Real.rpow_pos_of_pos two_pos d
                  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
                have hinv_cmp : (μ (ball x (Real.sqrt t))).toReal⁻¹ ≤
                    C_d * (2 : ℝ) ^ d * (μ (ball y₀ (dist x y₀))).toReal⁻¹ := by
                  rw [inv_eq_one_div, inv_eq_one_div, mul_one_div,
                    div_le_div_iff₀ hv_xt_pos hvx_pos]; linarith
                have hdy_le : (dist y y₀ / Real.sqrt t) ^ γ ≤ (r / dist x y₀) ^ γ := by
                  refine Real.rpow_le_rpow (div_nonneg dist_nonneg hst.le) ?_ hγ_pos.le
                  calc dist y y₀ / Real.sqrt t ≤ r / Real.sqrt t :=
                      div_le_div_of_nonneg_right hy.le hst.le
                    _ ≤ r / dist x y₀ := div_le_div_of_nonneg_left hr.le hdx_pos hst_le.le
                have hexp1 : Real.exp (-(dist x y) ^ 2 / (c_h * t)) ≤ 1 :=
                  Real.exp_le_one_iff.mpr
                    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
                calc |regKernel μ P t x y / ω y - regKernel μ P t x y₀ / ω y₀| * ω y
                  _ ≤ (C_h * (μ (ball x (Real.sqrt t))).toReal⁻¹ *
                        (dist y y₀ / Real.sqrt t) ^ γ *
                        Real.exp (-(dist x y) ^ 2 / (c_h * t))) * C_ω :=
                    mul_le_mul hhold (hωb y).2 (hω.pos y).le (by positivity)
                  _ ≤ (C_h * (C_d * (2 : ℝ) ^ d * (μ (ball y₀ (dist x y₀))).toReal⁻¹) *
                        (r / dist x y₀) ^ γ * 1) * C_ω := by gcongr
                  _ = C_lg2 * (μ (ball y₀ (dist x y₀))).toReal⁻¹ * (r / dist x y₀) ^ γ := by
                    dsimp only [C_lg2]; ring
                  _ ≤ max C_lg1 C_lg2 * (μ (ball y₀ (dist x y₀))).toReal⁻¹ *
                        (r / dist x y₀) ^ γ := by
                    gcongr; exact le_max_right _ _
            have hr_β : (r / dist x y₀) ^ γ ≤ (r / dist x y₀) ^ β :=
              Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_le1 hβ_le_γ
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hω.pos y)]
            calc |regKernel μ P t x y / ω y - regKernel μ P t x y₀ / ω y₀| * (‖a y‖ * ω y)
              _ = (|regKernel μ P t x y / ω y - regKernel μ P t x y₀ / ω y₀| * ω y) * ‖a y‖ := by
                ring
              _ ≤ (max C_lg1 C_lg2 * (μ (ball y₀ (dist x y₀))).toReal⁻¹ *
                    (r / dist x y₀) ^ γ) * ‖a y‖ :=
                mul_le_mul_of_nonneg_right hbound_diff (norm_nonneg _)
              _ ≤ (max C_lg1 C_lg2 * (μ (ball y₀ (dist x y₀))).toReal⁻¹ *
                    (r / dist x y₀) ^ β) * ‖a y‖ := by
                gcongr
          · rw [hsupp y hy, zero_mul, mul_zero, norm_zero, mul_zero]
        have hint_diff : Integrable (fun y ↦
            ((regKernel μ P t x y / ω y - regKernel μ P t x y₀ / ω y₀ : ℝ) : ℂ) *
              (a y * (ω y : ℂ))) μ := by
          have hsub : (fun y ↦ (regKernel μ P t x y : ℂ) * a y -
                ((regKernel μ P t x y₀ / ω y₀ : ℝ) : ℂ) * (a y * (ω y : ℂ))) =
              fun y ↦ ((regKernel μ P t x y / ω y - regKernel μ P t x y₀ / ω y₀ : ℝ) : ℂ) *
                (a y * (ω y : ℂ)) := by
            ext y
            rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_div]
            have hωy : (ω y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hω.ne_zero y)
            field_simp [hωy]
          rw [← hsub]
          exact hint_reg.sub (hint_aω.const_mul _)
        have hnorm : ‖∫ y, (P t x y : ℂ) * a y ∂μ‖ ≤
            max C_lg1 C_lg2 * (μ (ball y₀ (dist x y₀))).toReal⁻¹ * (r / dist x y₀) ^ β := by
          rw [hreg_eq, hcancel]
          calc ‖∫ y, ((regKernel μ P t x y / ω y - regKernel μ P t x y₀ / ω y₀ : ℝ) : ℂ) *
                  (a y * (ω y : ℂ)) ∂μ‖
            _ ≤ ∫ y, ‖((regKernel μ P t x y / ω y - regKernel μ P t x y₀ / ω y₀ : ℝ) : ℂ) *
                  (a y * (ω y : ℂ))‖ ∂μ := norm_integral_le_integral_norm _
            _ ≤ ∫ y, (max C_lg1 C_lg2 * (μ (ball y₀ (dist x y₀))).toReal⁻¹ *
                  (r / dist x y₀) ^ β) * ‖a y‖ ∂μ :=
              integral_mono hint_diff.norm (hint.norm.const_mul _) hkern_lg
            _ = (max C_lg1 C_lg2 * (μ (ball y₀ (dist x y₀))).toReal⁻¹ *
                  (r / dist x y₀) ^ β) * ∫ y, ‖a y‖ ∂μ := integral_const_mul _ _
            _ ≤ max C_lg1 C_lg2 * (μ (ball y₀ (dist x y₀))).toReal⁻¹ * (r / dist x y₀) ^ β :=
              mul_le_of_le_one_right (by positivity) hL1_real
        rw [← ofReal_norm]
        calc ENNReal.ofReal ‖∫ y, (P t x y : ℂ) * a y ∂μ‖
          _ ≤ ENNReal.ofReal (max C_lg1 C_lg2 * (μ (ball y₀ (dist x y₀))).toReal⁻¹ *
                (r / dist x y₀) ^ β) := ENNReal.ofReal_le_ofReal hnorm
          _ ≤ ENNReal.ofReal (C_off * (μ (ball y₀ (dist x y₀))).toReal⁻¹ *
                (r / dist x y₀) ^ β) := by
            gcongr; exact le_max_right _ _
          _ = ENNReal.ofReal C_off * (μ (ball y₀ (dist x y₀)))⁻¹ *
                ENNReal.ofReal ((r / dist x y₀) ^ β) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hC_off_pos.le, hvx_eq]
    -- Integrate `hoff` over dyadic annuli `2^(k+1) r ≤ dist x y₀ < 2^(k+2) r`
    set A : ℕ → Set Y := fun k ↦
      ball y₀ ((2 : ℝ) ^ (k + 2) * r) \ ball y₀ ((2 : ℝ) ^ (k + 1) * r)
    have hcov : (ball y₀ (2 * r))ᶜ ⊆ ⋃ k : ℕ, A k := fun x hx ↦ by
      have hdx : 2 * r ≤ dist x y₀ := by rwa [mem_compl_iff, mem_ball, not_lt] at hx
      have hpos' : 1 ≤ dist x y₀ / (2 * r) := (one_le_div (by positivity)).mpr hdx
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      set k : ℕ := Nat.floor (Real.log (dist x y₀ / (2 * r)) / Real.log 2)
      refine mem_iUnion.mpr ⟨k, ?_, ?_⟩
      · rw [mem_ball]
        have hlt_k : Real.log (dist x y₀ / (2 * r)) / Real.log 2 < (k : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have h1 : Real.log (dist x y₀ / (2 * r)) < ((k : ℝ) + 1) * Real.log 2 :=
          (div_lt_iff₀ hlog2).mp hlt_k
        have h2 : dist x y₀ / (2 * r) < (2 : ℝ) ^ (k + 1) := by
          calc dist x y₀ / (2 * r)
            _ = Real.exp (Real.log (dist x y₀ / (2 * r))) :=
              (Real.exp_log (lt_of_lt_of_le zero_lt_one hpos')).symm
            _ < Real.exp (Real.log 2 * ((k : ℝ) + 1)) := Real.exp_lt_exp.mpr (by linarith)
            _ = (2 : ℝ) ^ ((k : ℝ) + 1) := (Real.rpow_def_of_pos two_pos _).symm
            _ = (2 : ℝ) ^ (k + 1) := by rw [← Nat.cast_add_one, Real.rpow_natCast]
        have h3 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * r)).mp h2
        calc dist x y₀ < (2 : ℝ) ^ (k + 1) * (2 * r) := h3
          _ = (2 : ℝ) ^ (k + 2) * r := by rw [pow_succ]; ring
      · rw [mem_ball, not_lt]
        have hle_k : (k : ℝ) ≤ Real.log (dist x y₀ / (2 * r)) / Real.log 2 :=
          Nat.floor_le (div_nonneg (Real.log_nonneg hpos') hlog2.le)
        have h1 : (k : ℝ) * Real.log 2 ≤ Real.log (dist x y₀ / (2 * r)) :=
          (le_div_iff₀ hlog2).mp hle_k
        have h2 : (2 : ℝ) ^ k ≤ dist x y₀ / (2 * r) := by
          calc (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
            _ = Real.exp (Real.log 2 * (k : ℝ)) := Real.rpow_def_of_pos two_pos _
            _ ≤ Real.exp (Real.log (dist x y₀ / (2 * r))) := Real.exp_le_exp.mpr (by linarith)
            _ = dist x y₀ / (2 * r) := Real.exp_log (lt_of_lt_of_le zero_lt_one hpos')
        have h3 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * r)).mp h2
        calc (2 : ℝ) ^ (k + 1) * r = (2 : ℝ) ^ k * (2 * r) := by rw [pow_succ]; ring
          _ ≤ dist x y₀ := h3
    have hann : ∀ k : ℕ, ∫⁻ x in A k, heatMaximalOp μ P a x ∂μ ≤
        ENNReal.ofReal (C_off * C_d * (2 : ℝ) ^ d * q ^ k) := fun k ↦ by
      have hA_meas : MeasurableSet (A k) := measurableSet_ball.diff measurableSet_ball
      have hrad_pos : 0 < (2 : ℝ) ^ (k + 1) * r := by positivity
      have hmono : ∀ x ∈ A k, heatMaximalOp μ P a x ≤
          ENNReal.ofReal C_off * (μ (ball y₀ ((2 : ℝ) ^ (k + 1) * r)))⁻¹ *
            ENNReal.ofReal (q ^ k) := fun x hx ↦ by
        have hge : (2 : ℝ) ^ (k + 1) * r ≤ dist x y₀ := by
          have := hx.2; rwa [mem_ball, not_lt] at this
        have hx2B : x ∉ ball y₀ (2 * r) := by
          rw [mem_ball, not_lt]
          have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
            calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one 2).symm
              _ ≤ (2 : ℝ) ^ (k + 1) :=
                pow_le_pow_right₀ one_le_two (Nat.succ_le_succ (Nat.zero_le k))
          nlinarith
        refine (hoff x hx2B).trans ?_
        have hvol : μ (ball y₀ ((2 : ℝ) ^ (k + 1) * r)) ≤ μ (ball y₀ (dist x y₀)) :=
          measure_mono (ball_subset_ball hge)
        have hpow_le : (r / dist x y₀) ^ β ≤ q ^ k := by
          have h1 : r / dist x y₀ ≤ ((2 : ℝ) ^ k)⁻¹ := by
            have hpow_pos : 0 < (2 : ℝ) ^ k := by positivity
            have hdx_pos : 0 < dist x y₀ := lt_of_lt_of_le hrad_pos hge
            rw [div_le_iff₀ hdx_pos, inv_mul_eq_div, le_div_iff₀ hpow_pos]
            have hpow' : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
            nlinarith
          calc (r / dist x y₀) ^ β
            _ ≤ (((2 : ℝ) ^ k)⁻¹) ^ β :=
              Real.rpow_le_rpow (div_nonneg hr.le dist_nonneg) h1 hβ_pos.le
            _ = (((2 : ℝ) ^ (k : ℝ))⁻¹) ^ β := by rw [Real.rpow_natCast]
            _ = ((2 : ℝ) ^ (-(k : ℝ))) ^ β := by rw [Real.rpow_neg two_pos.le]
            _ = (2 : ℝ) ^ (-(k : ℝ) * β) := (Real.rpow_mul two_pos.le _ _).symm
            _ = (2 : ℝ) ^ (-β * (k : ℝ)) := by congr 1; ring
            _ = ((2 : ℝ) ^ (-β)) ^ (k : ℝ) := Real.rpow_mul two_pos.le _ _
            _ = q ^ k := Real.rpow_natCast q k
        exact mul_le_mul (mul_le_mul_right (ENNReal.inv_le_inv.mpr hvol) _)
          (ENNReal.ofReal_le_ofReal hpow_le) zero_le zero_le
      have hvolA : μ (A k) ≤
          ENNReal.ofReal (C_d * (2 : ℝ) ^ d) * μ (ball y₀ ((2 : ℝ) ^ (k + 1) * r)) := by
        calc μ (A k)
          _ ≤ μ (ball y₀ ((2 : ℝ) ^ (k + 2) * r)) := measure_mono sdiff_subset
          _ = μ (ball y₀ (2 * ((2 : ℝ) ^ (k + 1) * r))) := by rw [pow_succ]; ring_nf
          _ ≤ ENNReal.ofReal (C_d * (2 : ℝ) ^ d) * μ (ball y₀ ((2 : ℝ) ^ (k + 1) * r)) :=
            hD.measure_ball_mul_le y₀ hrad_pos (by norm_num)
      calc ∫⁻ x in A k, heatMaximalOp μ P a x ∂μ
        _ ≤ ∫⁻ _ in A k, (ENNReal.ofReal C_off * (μ (ball y₀ ((2 : ℝ) ^ (k + 1) * r)))⁻¹ *
              ENNReal.ofReal (q ^ k)) ∂μ := setLIntegral_mono' hA_meas hmono
        _ = ENNReal.ofReal C_off * (μ (ball y₀ ((2 : ℝ) ^ (k + 1) * r)))⁻¹ *
              ENNReal.ofReal (q ^ k) * μ (A k) := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal C_off * (μ (ball y₀ ((2 : ℝ) ^ (k + 1) * r)))⁻¹ *
              ENNReal.ofReal (q ^ k) *
              (ENNReal.ofReal (C_d * (2 : ℝ) ^ d) * μ (ball y₀ ((2 : ℝ) ^ (k + 1) * r))) :=
          mul_le_mul_right hvolA _
        _ = ENNReal.ofReal (C_off * C_d * (2 : ℝ) ^ d * q ^ k) := by
          have hpos_k := (hBall y₀ ((2 : ℝ) ^ (k + 1) * r) hrad_pos).1.ne'
          have hlt_k := (hBall y₀ ((2 : ℝ) ^ (k + 1) * r) hrad_pos).2.ne
          have hrearr : ENNReal.ofReal C_off * (μ (ball y₀ ((2 : ℝ) ^ (k + 1) * r)))⁻¹ *
                ENNReal.ofReal (q ^ k) *
                (ENNReal.ofReal (C_d * (2 : ℝ) ^ d) * μ (ball y₀ ((2 : ℝ) ^ (k + 1) * r))) =
              (ENNReal.ofReal C_off * ENNReal.ofReal (C_d * (2 : ℝ) ^ d) *
                ENNReal.ofReal (q ^ k)) *
                ((μ (ball y₀ ((2 : ℝ) ^ (k + 1) * r)))⁻¹ *
                  μ (ball y₀ ((2 : ℝ) ^ (k + 1) * r))) := by ring
          rw [hrearr, ENNReal.inv_mul_cancel hpos_k hlt_k, mul_one,
            ← ENNReal.ofReal_mul hC_off_pos.le,
            ← ENNReal.ofReal_mul (by
              have : 0 < (2 : ℝ) ^ d := Real.rpow_pos_of_pos two_pos d; positivity)]
          congr 1; ring
    have hgeom : ∑' k : ℕ, ENNReal.ofReal (C_off * C_d * (2 : ℝ) ^ d * q ^ k) =
        ENNReal.ofReal C_tail := by
      have hsumm : Summable fun k : ℕ ↦ q ^ k := summable_geometric_of_lt_one hq_pos.le hq_lt1
      have hsum_r : ∑' k : ℕ, C_off * C_d * (2 : ℝ) ^ d * q ^ k = C_tail := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le hq_lt1, inv_eq_one_div]
        dsimp only [C_tail]; ring
      rw [← hsum_r, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by
        have : 0 < (2 : ℝ) ^ d := Real.rpow_pos_of_pos two_pos d; positivity)
        (hsumm.mul_left _)]
    calc ∫⁻ x in (ball y₀ (2 * r))ᶜ, heatMaximalOp μ P a x ∂μ
      _ ≤ ∫⁻ x in ⋃ k : ℕ, A k, heatMaximalOp μ P a x ∂μ := lintegral_mono_set hcov
      _ ≤ ∑' k : ℕ, ∫⁻ x in A k, heatMaximalOp μ P a x ∂μ := lintegral_iUnion_le _ _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (C_off * C_d * (2 : ℝ) ^ d * q ^ k) := tsum_le_tsum hann
      _ = ENNReal.ofReal C_tail := hgeom

omit [OpensMeasurableSpace Y] in
/-- Countable subadditivity of `eSemigroupHardyNorm` for `L¹`-convergent atomic series:
if `∑ n < N, lam n • a n → f` in `L¹(μ)`, then under `(UG)`, symmetry, and measurability we have
`eSemigroupHardyNorm μ P f ≤ ∑' n, ‖lam n‖ₑ * eSemigroupHardyNorm μ P (a n)`. -/
theorem eSemigroupHardyNorm_le_tsum_of_tendsto_L1 {P : ℝ → Y → Y → ℝ} {C₂ c₂ : ℝ}
    (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    {f : Y → ℂ} {lam : ℕ → ℂ} {a : ℕ → Y → ℂ}
    (hf : Integrable f μ) (ha : ∀ n, Integrable (a n) μ)
    (hL1 : Tendsto (fun N ↦ eLpNorm (fun y ↦ f y - ∑ n ∈ Finset.range N, lam n • a n y) 1 μ)
      atTop (𝓝 0))
    (ha_meas : ∀ n, AEMeasurable (heatMaximalOp μ P (a n)) μ) :
    eSemigroupHardyNorm μ P f ≤ ∑' n : ℕ, ‖lam n‖ₑ * eSemigroupHardyNorm μ P (a n) := by
  have hC₂_pos : 0 < C₂ := hUG.1
  have hc₂_pos : 0 < c₂ := hUG.2.1
  have hpt : ∀ x : Y, heatMaximalOp μ P f x ≤ ∑' n : ℕ, ‖lam n‖ₑ * heatMaximalOp μ P (a n) x := by
    intro x
    refine heatMaximalOp_le fun t ht ↦ ?_
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hv_pos : 0 < (μ (ball x (Real.sqrt t))).toReal :=
      ENNReal.toReal_pos (hBall x (Real.sqrt t) hst).1.ne' (hBall x (Real.sqrt t) hst).2.ne
    set S : ℕ → Y → ℂ := fun N y ↦ ∑ n ∈ Finset.range N, lam n • a n y
    have hS_int : ∀ N, Integrable (S N) μ := fun N ↦
      integrable_finsetSum (Finset.range N) fun n _ ↦ (ha n).smul (lam n)
    have hPt_bound : ∀ N : ℕ, ‖∫ y, (P t x y : ℂ) * (f y - S N y) ∂μ‖ₑ ≤
        ENNReal.ofReal (C₂ * (μ (ball x (Real.sqrt t))).toReal⁻¹) *
          eLpNorm (fun y ↦ f y - S N y) 1 μ := fun N ↦ by
      have hdiff_int : Integrable (fun y ↦ f y - S N y) μ := hf.sub (hS_int N)
      rw [eLpNorm_one_eq_lintegral_eNorm hdiff_int.aestronglyMeasurable]
      have h1 : ‖∫ y, (P t x y : ℂ) * (f y - S N y) ∂μ‖ₑ ≤
          ∫⁻ y, ‖(P t x y : ℂ) * (f y - S N y)‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
      refine h1.trans ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun y ↦ ?_
      rw [eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul (ENNReal.ofReal_le_ofReal ?_) le_rfl zero_le zero_le
      rw [hSymm t ht x y]
      have hbound := hUG.2.2 t ht y x
      have hexp1 : Real.exp (-(dist y x) ^ 2 / (c₂ * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      exact hbound.trans (mul_le_of_le_one_right (by positivity) hexp1)
    have hPt_sub : ∀ N : ℕ,
        (∫ y, (P t x y : ℂ) * f y ∂μ) - (∫ y, (P t x y : ℂ) * S N y ∂μ) =
          ∫ y, (P t x y : ℂ) * (f y - S N y) ∂μ := fun N ↦ by
      rw [← integral_sub (integrable_kernel_mul hUG hSymm hMeas ht hf x)
        (integrable_kernel_mul hUG hSymm hMeas ht (hS_int N) x)]
      refine integral_congr_ae (.of_forall fun y ↦ ?_); ring
    have hPt_SN : ∀ N : ℕ,
        ‖∫ y, (P t x y : ℂ) * S N y ∂μ‖ₑ ≤ ∑' n : ℕ, ‖lam n‖ₑ * heatMaximalOp μ P (a n) x := by
      intro N
      have hsum_eq : (fun y ↦ (P t x y : ℂ) * S N y) =
          fun y ↦ ∑ n ∈ Finset.range N, lam n * ((P t x y : ℂ) * a n y) := by
        ext y; dsimp only [S]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [smul_eq_mul]; ring
      rw [hsum_eq, integral_finsetSum (Finset.range N) fun n _ ↦
        (integrable_kernel_mul hUG hSymm hMeas ht (ha n) x).const_mul (lam n)]
      calc ‖∑ n ∈ Finset.range N, ∫ y, lam n * ((P t x y : ℂ) * a n y) ∂μ‖ₑ
        _ ≤ ∑ n ∈ Finset.range N, ‖∫ y, lam n * ((P t x y : ℂ) * a n y) ∂μ‖ₑ :=
          eNorm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.range N, ‖lam n‖ₑ * heatMaximalOp μ P (a n) x := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [integral_const_mul, eNorm_mul]
          exact mul_le_mul le_rfl (le_heatMaximalOp μ P (a n) x ht) zero_le zero_le
        _ ≤ ∑' n : ℕ, ‖lam n‖ₑ * heatMaximalOp μ P (a n) x := sum_le_tsum _
    have hbound_N : ∀ N : ℕ, ‖∫ y, (P t x y : ℂ) * f y ∂μ‖ₑ ≤
        (∑' n : ℕ, ‖lam n‖ₑ * heatMaximalOp μ P (a n) x) +
          ENNReal.ofReal (C₂ * (μ (ball x (Real.sqrt t))).toReal⁻¹) *
            eLpNorm (fun y ↦ f y - S N y) 1 μ := fun N ↦ by
      have heq : ∫ y, (P t x y : ℂ) * f y ∂μ =
          (∫ y, (P t x y : ℂ) * S N y ∂μ) + ∫ y, (P t x y : ℂ) * (f y - S N y) ∂μ := by
        rw [← hPt_sub N]; ring
      rw [heq]
      exact (eNorm_add_le _ _).trans (add_le_add (hPt_SN N) (hPt_bound N))
    have hlim : Tendsto (fun N : ℕ ↦
          (∑' n : ℕ, ‖lam n‖ₑ * heatMaximalOp μ P (a n) x) +
            ENNReal.ofReal (C₂ * (μ (ball x (Real.sqrt t))).toReal⁻¹) *
              eLpNorm (fun y ↦ f y - S N y) 1 μ)
        atTop (𝓝 (∑' n : ℕ, ‖lam n‖ₑ * heatMaximalOp μ P (a n) x)) := by
      have hmul : Tendsto (fun N : ℕ ↦
            ENNReal.ofReal (C₂ * (μ (ball x (Real.sqrt t))).toReal⁻¹) *
              eLpNorm (fun y ↦ f y - S N y) 1 μ) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          ENNReal.Tendsto.const_mul hL1 (Or.inr ENNReal.ofReal_ne_top)
      simpa only [add_zero] using tendsto_const_nhds.add hmul
    exact ge_of_tendsto' hlim hbound_N
  calc eSemigroupHardyNorm μ P f
    _ ≤ ∫⁻ x, ∑' n : ℕ, ‖lam n‖ₑ * heatMaximalOp μ P (a n) x ∂μ := lintegral_mono hpt
    _ = ∑' n : ℕ, ∫⁻ x, ‖lam n‖ₑ * heatMaximalOp μ P (a n) x ∂μ :=
      lintegral_tsum fun n ↦ (ha_meas n).const_mul _
    _ = ∑' n : ℕ, ‖lam n‖ₑ * eSemigroupHardyNorm μ P (a n) :=
      tsum_congr fun n ↦ lintegral_const_mul' _ _ eNorm_ne_top

end ForwardAtomicBound

end MeasureTheory
