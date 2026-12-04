module

public import PaperLib.Analysis.CompletelyMonotone.Schoenberg
public import PaperLib.InformationTheory.Entropy.Tsallis
public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Finite Jensen–Shannon Divergence, Laplace Representation, and Hilbert Embedding

This module develops the finite Jensen–Shannon divergence and distance (in nats and in bits) on
standard probability simplices `Convexity.StdSimplex ℝ ι`, together with Fuglede and Topsøe's
isometric Hilbert space embedding into $L^2((0, \infty); \mathbb{R}^\iota)$, metric axioms,
conditional negative definiteness, and Schoenberg fractional-power kernels:

1. **Scalar Jensen–Shannon kernel and finite divergence**: `InformationTheory.finiteJSKernel`,
   `InformationTheory.finiteJSD`, `InformationTheory.finiteJSDist`,
   `InformationTheory.finiteJSDBase2`, `InformationTheory.finiteJSDistBase2`, Shannon entropy
   characterization, measure-theoretic bridge to `InformationTheory.jensenShannonDiv`, sharp
   $\log 2$ and $1$-bit upper bounds with disjoint-support attainment, joint convexity, and
   Markov data-processing contractivity.
2. **Fuglede–Topsøe Laplace integral and Hilbert embedding**: `InformationTheory.frullani_integral`,
   `InformationTheory.finiteJSKernel_eq_integral`, `InformationTheory.jsdHilbertEmbed` into the
   sphere of radius $\sqrt{(\log 2)/2}$ in $L^2((0, \infty); \mathbb{R}^\iota)$, isometric distance
   identity `InformationTheory.dist_jsdHilbertEmbed`, metric triangle inequalities, conditional
   negative definiteness, Schoenberg fractional powers, and `Bool` vertex attainment witnesses.

## Main declarations

- `InformationTheory.finiteJSKernel`, `InformationTheory.finiteJSD`,
  `InformationTheory.finiteJSDist`, `InformationTheory.finiteJSDBase2`,
  `InformationTheory.finiteJSDistBase2`, `InformationTheory.finiteJSD_eq_shannonEntropy`,
  `InformationTheory.ofReal_finiteJSD_eq_jensenShannonDiv`,
  `InformationTheory.finiteJSD_le_log_two`, `InformationTheory.finiteJSDBase2_le_one`,
  `InformationTheory.finiteJSD_eq_log_two_iff`,
  `InformationTheory.finiteJSDBase2_eq_one_iff`, `InformationTheory.finiteJSD_convex_comb`,
  `InformationTheory.markovPushforward`, `InformationTheory.finiteJSD_markovPushforward_le`.
- `InformationTheory.frullani_integral`, `InformationTheory.finiteJSKernel_eq_integral`,
  `InformationTheory.jsdHilbertEmbed`, `InformationTheory.norm_sq_jsdHilbertEmbed`,
  `InformationTheory.norm_sq_jsdHilbertEmbed_sub`, `InformationTheory.dist_jsdHilbertEmbed`,
  `InformationTheory.finiteJSDist_triangle`, `InformationTheory.finiteJSDistBase2_triangle`,
  `InformationTheory.isConditionallyNegDef_finiteJSD`, `InformationTheory.finiteJSD_condNegDef`,
  `InformationTheory.isConditionallyNegDef_finiteJSDist_rpow`,
  `InformationTheory.posSemidef_exp_neg_mul_finiteJSDist_rpow`,
  `InformationTheory.finiteJSD_single_bool_false_true`,
  `InformationTheory.finiteJSDist_single_bool_false_true`.
-/

public section

noncomputable section

open Convexity Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace InformationTheory

/-! ### 1. Scalar Jensen–Shannon kernel and finite Jensen–Shannon divergence -/

section FiniteJSD

/-- Elementary scalar Jensen–Shannon kernel
$\delta_{\mathrm{JS}}(x, y) = \frac{1}{2}\bigl(x \log \frac{2x}{x+y} + y \log \frac{2y}{x+y}\bigr)$
for $x + y \ne 0$, and $0$ when $x + y = 0$. -/
def finiteJSKernel (x y : ℝ) : ℝ :=
  if x + y = 0 then 0
  else (1 / 2) * (x * Real.log (2 * x / (x + y)) + y * Real.log (2 * y / (x + y)))

/-- Definitional unfolding of `InformationTheory.finiteJSKernel`. -/
lemma finiteJSKernel_def (x y : ℝ) : finiteJSKernel x y = if x + y = 0 then 0
    else (1 / 2) * (x * Real.log (2 * x / (x + y)) + y * Real.log (2 * y / (x + y))) := by rfl

/-- Explicit logarithmic formula for `InformationTheory.finiteJSKernel` when $x + y > 0$. -/
theorem finiteJSKernel_of_add_pos {x y : ℝ} (hxy : 0 < x + y) :
    finiteJSKernel x y =
      (1 / 2) * (x * Real.log (2 * x / (x + y)) + y * Real.log (2 * y / (x + y))) := by
  rw [finiteJSKernel_def, ite_eq_right hxy.ne']

/-- The scalar Jensen–Shannon kernel vanishes on the diagonal. -/
@[simp, grind =] theorem finiteJSKernel_self (x : ℝ) : finiteJSKernel x x = 0 := by
  rw [finiteJSKernel_def]; split_ifs with h
  · rfl
  · rw [show 2 * x / (x + x) = 1 by
      rw [show x + x = 2 * x by ring, div_self (by simpa [two_mul] using h)],
      Real.log_one, mul_zero, add_zero, mul_zero]

/-- Left-zero evaluation of `InformationTheory.finiteJSKernel`. -/
@[simp, grind =]
theorem finiteJSKernel_zero_left (y : ℝ) : finiteJSKernel 0 y = Real.log 2 / 2 * y := by
  rw [finiteJSKernel_def]; split_ifs with h
  · rw [zero_add] at h; simp [h]
  · rw [zero_add] at h ⊢
    rw [mul_zero, zero_div, Real.log_zero, mul_zero, zero_add, mul_div_cancel_right₀ _ h]; ring

/-- Right-zero evaluation of `InformationTheory.finiteJSKernel`. -/
@[simp, grind =]
theorem finiteJSKernel_zero_right (x : ℝ) : finiteJSKernel x 0 = Real.log 2 / 2 * x := by
  rw [finiteJSKernel_def]; split_ifs with h
  · rw [add_zero] at h; simp [h]
  · rw [add_zero] at h ⊢
    rw [mul_zero, zero_div, Real.log_zero, mul_zero, add_zero, mul_div_cancel_right₀ _ h]; ring

/-- Symmetry of `InformationTheory.finiteJSKernel`. -/
theorem finiteJSKernel_comm (x y : ℝ) : finiteJSKernel x y = finiteJSKernel y x := by
  simp only [finiteJSKernel_def, add_comm x y]; split_ifs <;> [rfl; rw [add_comm (x * _)]]

/-- Perspective representation of `finiteJSKernel x y` in terms of `klFun` when $x + y \ne 0$. -/
theorem finiteJSKernel_eq_klFun {x y : ℝ} (hxy : x + y ≠ 0) :
    finiteJSKernel x y = (x + y) / 4 * (klFun (2 * x / (x + y)) + klFun (2 * y / (x + y))) := by
  rw [finiteJSKernel_def, ite_eq_right hxy, klFun_apply, klFun_apply]; field_simp; ring

/-- Nonnegativity of `InformationTheory.finiteJSKernel` on $[0, \infty)^2$. -/
@[simp]
theorem finiteJSKernel_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ finiteJSKernel x y := by
  by_cases hxy : x + y = 0
  · simp [finiteJSKernel_def, hxy]
  · have hs : 0 < x + y := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm hxy)
    rw [finiteJSKernel_eq_klFun hxy]
    exact mul_nonneg (by positivity)
      (add_nonneg (klFun_nonneg (by positivity)) (klFun_nonneg (by positivity)))

/-- Definiteness of `InformationTheory.finiteJSKernel` on $[0, \infty)^2$:
`finiteJSKernel x y = 0 ↔ x = y`. -/
theorem finiteJSKernel_eq_zero_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    finiteJSKernel x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ finiteJSKernel_self x⟩
  by_cases hxy : x + y = 0
  · linarith
  · have hs : 0 < x + y := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm hxy)
    rw [finiteJSKernel_eq_klFun hxy, mul_eq_zero] at h
    rcases h with h0 | hkl
    · linarith
    · have hk1 := klFun_nonneg (by positivity : 0 ≤ 2 * x / (x + y))
      have hk2 := klFun_nonneg (by positivity : 0 ≤ 2 * y / (x + y))
      have h1 : 2 * x / (x + y) = 1 := (klFun_eq_zero_iff (by positivity)).1 (by linarith)
      rw [div_eq_one_iff_eq hs.ne'] at h1; linarith

/-- Sharp linear upper bound `finiteJSKernel x y ≤ (Real.log 2 / 2) * (x + y)` on
$[0, \infty)^2$. -/
theorem finiteJSKernel_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    finiteJSKernel x y ≤ Real.log 2 / 2 * (x + y) := by
  by_cases hxy : x + y = 0
  · simp [finiteJSKernel_def, hxy]
  · have hs : 0 < x + y := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm hxy)
    set t := x / (x + y)
    have ht0 : 0 ≤ t := div_nonneg hx hs.le
    have ht1 : t ≤ 1 := div_le_one_of_le₀ (le_add_of_nonneg_right hy) hs.le
    have hcv1 := convexOn_klFun.2 (le_refl (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 2)
      (sub_nonneg.2 ht1) ht0 (by ring)
    have hcv2 := convexOn_klFun.2 (le_refl (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 2)
      ht0 (sub_nonneg.2 ht1) (by ring)
    simp only [smul_eq_mul, klFun_zero, mul_one] at hcv1 hcv2
    have hkl2 : klFun 2 = 2 * Real.log 2 - 1 := by rw [klFun_apply]; ring
    rw [show (1 - t) * 0 + t * 2 = 2 * x / (x + y) by dsimp [t]; ring, hkl2] at hcv1
    rw [show t * 0 + (1 - t) * 2 = 2 * y / (x + y) by dsimp [t]; field_simp [hs.ne']; ring,
      hkl2] at hcv2
    rw [finiteJSKernel_eq_klFun hxy]; nlinarith

/-- Equality in `InformationTheory.finiteJSKernel_le` holds if and only if $x y = 0$. -/
theorem finiteJSKernel_eq_right_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    finiteJSKernel x y = Real.log 2 / 2 * (x + y) ↔ x * y = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hmul
    rcases mul_ne_zero_iff.1 hmul with ⟨hx0, hy0⟩
    have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hy_pos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
    have hs : 0 < x + y := add_pos hx_pos hy_pos
    set t := x / (x + y)
    have ht_pos : 0 < t := div_pos hx_pos hs
    have ht1_pos : 0 < 1 - t := by rw [sub_pos, div_lt_one hs]; linarith
    have hsc1 := strictConvexOn_klFun.2 (le_refl (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 2)
      (by norm_num) ht1_pos ht_pos (by ring)
    have hsc2 := strictConvexOn_klFun.2 (le_refl (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 2)
      (by norm_num) ht_pos ht1_pos (by ring)
    simp only [smul_eq_mul, klFun_zero, mul_one] at hsc1 hsc2
    have hkl2 : klFun 2 = 2 * Real.log 2 - 1 := by rw [klFun_apply]; ring
    rw [show (1 - t) * 0 + t * 2 = 2 * x / (x + y) by dsimp [t]; ring, hkl2] at hsc1
    rw [show t * 0 + (1 - t) * 2 = 2 * y / (x + y) by dsimp [t]; field_simp [hs.ne']; ring,
      hkl2] at hsc2
    have hlt : finiteJSKernel x y < Real.log 2 / 2 * (x + y) := by
      rw [finiteJSKernel_eq_klFun hs.ne']; nlinarith
    exact hlt.ne h
  · rcases mul_eq_zero.1 h with rfl | rfl <;> simp

/-- Positive homogeneity of degree $1$ for `InformationTheory.finiteJSKernel`. -/
theorem finiteJSKernel_mul_nonneg {c x y : ℝ} (hc : 0 ≤ c) :
    finiteJSKernel (c * x) (c * y) = c * finiteJSKernel x y := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · by_cases h : x + y = 0
    · simp [finiteJSKernel_def, h, show c * x + c * y = 0 by linear_combination c * h]
    · have h0 : c * x + c * y ≠ 0 := fun hc0 ↦ h (by nlinarith)
      rw [finiteJSKernel_def, finiteJSKernel_def, ite_eq_right h0, ite_eq_right h,
        show 2 * (c * x) / (c * x + c * y) = 2 * x / (x + y) by field_simp [hc_pos.ne', h],
        show 2 * (c * y) / (c * x + c * y) = 2 * y / (x + y) by field_simp [hc_pos.ne', h]]; ring

/-- Subadditivity of `InformationTheory.finiteJSKernel` on $[0, \infty)^2$. -/
theorem finiteJSKernel_add_le {x₁ x₂ y₁ y₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) :
    finiteJSKernel (x₁ + x₂) (y₁ + y₂) ≤ finiteJSKernel x₁ y₁ + finiteJSKernel x₂ y₂ := by
  by_cases hs₁ : x₁ + y₁ = 0
  · simp [show x₁ = 0 by linarith, show y₁ = 0 by linarith]
  · by_cases hs₂ : x₂ + y₂ = 0
    · simp [show x₂ = 0 by linarith, show y₂ = 0 by linarith]
    · have hp₁ : 0 < x₁ + y₁ := lt_of_le_of_ne (add_nonneg hx₁ hy₁) (Ne.symm hs₁)
      have hp₂ : 0 < x₂ + y₂ := lt_of_le_of_ne (add_nonneg hx₂ hy₂) (Ne.symm hs₂)
      have hp : (x₁ + x₂) + (y₁ + y₂) ≠ 0 := by linarith
      have hkl_x := mul_klFun_div_add_le (by positivity : 0 ≤ 2 * x₁)
        (by positivity : 0 ≤ 2 * x₂) hp₁ hp₂
      have hkl_y := mul_klFun_div_add_le (by positivity : 0 ≤ 2 * y₁)
        (by positivity : 0 ≤ 2 * y₂) hp₁ hp₂
      rw [finiteJSKernel_eq_klFun hp, finiteJSKernel_eq_klFun hs₁, finiteJSKernel_eq_klFun hs₂]
      rw [show (x₁ + y₁) + (x₂ + y₂) = (x₁ + x₂) + (y₁ + y₂) by ring,
        show (2 * x₁ + 2 * x₂) / ((x₁ + x₂) + (y₁ + y₂)) =
          2 * (x₁ + x₂) / ((x₁ + x₂) + (y₁ + y₂)) by ring] at hkl_x
      rw [show (x₁ + y₁) + (x₂ + y₂) = (x₁ + x₂) + (y₁ + y₂) by ring,
        show (2 * y₁ + 2 * y₂) / ((x₁ + x₂) + (y₁ + y₂)) =
          2 * (y₁ + y₂) / ((x₁ + x₂) + (y₁ + y₂)) by ring] at hkl_y
      linarith

/-- Finite-sum subadditivity of `InformationTheory.finiteJSKernel` on $[0, \infty)^2$. -/
theorem finiteJSKernel_sum_le {ι : Type*} (s : Finset ι) {x y : ι → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i) :
    finiteJSKernel (∑ i ∈ s, x i) (∑ i ∈ s, y i) ≤ ∑ i ∈ s, finiteJSKernel (x i) (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    have hx_rest : ∀ i ∈ s, 0 ≤ x i := fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)
    have hy_rest : ∀ i ∈ s, 0 ≤ y i := fun i hi ↦ hy i (Finset.mem_insert_of_mem hi)
    exact (finiteJSKernel_add_le (hx a (Finset.mem_insert_self a s)) (Finset.sum_nonneg hx_rest)
      (hy a (Finset.mem_insert_self a s)) (Finset.sum_nonneg hy_rest)).trans
      (add_le_add le_rfl (ih hx_rest hy_rest))

/-- Joint convexity of `InformationTheory.finiteJSKernel` on $[0, \infty)^2$. -/
theorem finiteJSKernel_convex_comb {a b x₁ x₂ y₁ y₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) :
    finiteJSKernel (a * x₁ + b * x₂) (a * y₁ + b * y₂) ≤
      a * finiteJSKernel x₁ y₁ + b * finiteJSKernel x₂ y₂ :=
  (finiteJSKernel_add_le (mul_nonneg ha hx₁) (mul_nonneg hb hx₂)
    (mul_nonneg ha hy₁) (mul_nonneg hb hy₂)).trans_eq
    (by rw [finiteJSKernel_mul_nonneg ha, finiteJSKernel_mul_nonneg hb])

private lemma mul_log_two_mul_div_add {x y : ℝ} (hx : 0 ≤ x) (hxy : 0 < x + y) :
    x * Real.log (2 * x / (x + y)) = x * Real.log x - x * Real.log ((x + y) / 2) := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · rw [show 2 * x / (x + y) = x / ((x + y) / 2) by field_simp [hxy.ne'],
      Real.log_div hpos.ne' (by positivity), mul_sub]

/-- Continuity of `InformationTheory.finiteJSKernel` on $[0, \infty)^2$. -/
theorem continuousOn_finiteJSKernel :
    ContinuousOn (fun p : ℝ × ℝ ↦ finiteJSKernel p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0) := by
  rintro ⟨x₀, y₀⟩ ⟨hx₀, hy₀⟩
  change 0 ≤ x₀ at hx₀; change 0 ≤ y₀ at hy₀
  by_cases hxy : x₀ + y₀ = 0
  · have hx0 : x₀ = 0 := by linarith
    have hy0 : y₀ = 0 := by linarith
    subst hx0; subst hy0
    rw [ContinuousWithinAt, finiteJSKernel_self 0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (eventually_of_mem self_mem_nhdsWithin fun p hp ↦ finiteJSKernel_nonneg hp.1 hp.2)
      (eventually_of_mem self_mem_nhdsWithin fun p hp ↦ finiteJSKernel_le hp.1 hp.2)
    have hlin : Continuous (fun p : ℝ × ℝ ↦ Real.log 2 / 2 * (p.1 + p.2)) := by fun_prop
    simpa using (hlin.continuousAt (x := (0, 0))).tendsto.mono_left nhdsWithin_le_nhds
  · have hs₀ : 0 < x₀ + y₀ := lt_of_le_of_ne (add_nonneg hx₀ hy₀) (Ne.symm hxy)
    let g : ℝ × ℝ → ℝ := fun p ↦ (1 / 2) *
      (p.1 * Real.log p.1 + p.2 * Real.log p.2 - (p.1 + p.2) * Real.log ((p.1 + p.2) / 2))
    have hg_cont : ContinuousAt g (x₀, y₀) :=
      (((Real.continuous_mul_log.comp continuous_fst).continuousAt.add
        (Real.continuous_mul_log.comp continuous_snd).continuousAt).sub
        ((continuous_fst.add continuous_snd).continuousAt.mul
          (((continuous_fst.add continuous_snd).div_const 2).continuousAt.log
            (div_pos hs₀ zero_lt_two).ne'))).const_mul (1 / 2)
    have hformula : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → 0 < a + b → finiteJSKernel a b = g (a, b) := by
      intro a b ha hb hab
      rw [finiteJSKernel_def, ite_eq_right hab.ne', mul_log_two_mul_div_add ha hab,
        show 2 * b / (a + b) = 2 * b / (b + a) by ring,
        mul_log_two_mul_div_add hb (add_comm a b ▸ hab), add_comm b a]; dsimp [g]; ring
    refine hg_cont.continuousWithinAt.congr_of_eventuallyEq ?_ (hformula hx₀ hy₀ hs₀)
    filter_upwards [nhdsWithin_le_nhds
      ((isOpen_lt continuous_const (continuous_fst.add continuous_snd)).mem_nhds hs₀),
      self_mem_nhdsWithin] with p hp_pos ⟨hp1, hp2⟩
    exact hformula hp1 hp2 hp_pos

/-- Finite Jensen–Shannon divergence $D_{\mathrm{JS}}(p, q)$ (in nats) on $\Delta_\iota$. -/
def finiteJSD {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) : ℝ :=
  ∑ i : ι, finiteJSKernel (p.weights i) (q.weights i)

/-- Definitional unfolding of `InformationTheory.finiteJSD`. -/
lemma finiteJSD_def {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSD p q = ∑ i : ι, finiteJSKernel (p.weights i) (q.weights i) := by rfl

/-- Finite Jensen–Shannon distance $d_{\mathrm{JS}}(p, q) = \sqrt{D_{\mathrm{JS}}(p, q)}$. -/
def finiteJSDist {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) : ℝ := √(finiteJSD p q)

/-- Definitional unfolding of `InformationTheory.finiteJSDist`. -/
lemma finiteJSDist_def {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSDist p q = √(finiteJSD p q) := by rfl

/-- Base-2 finite Jensen–Shannon divergence $D_{\mathrm{JS}}(p, q) / \log 2$ (in bits). -/
def finiteJSDBase2 {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) : ℝ :=
  finiteJSD p q / Real.log 2

/-- Definitional unfolding of `InformationTheory.finiteJSDBase2`. -/
lemma finiteJSDBase2_def {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSDBase2 p q = finiteJSD p q / Real.log 2 := by rfl

/-- Base-2 finite Jensen–Shannon distance $\sqrt{D_{\mathrm{JS}}(p, q) / \log 2}$. -/
def finiteJSDistBase2 {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) : ℝ :=
  √(finiteJSDBase2 p q)

/-- Definitional unfolding of `InformationTheory.finiteJSDistBase2`. -/
lemma finiteJSDistBase2_def {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSDistBase2 p q = √(finiteJSDBase2 p q) := by rfl

/-- **Shannon entropy characterization of finite Jensen–Shannon divergence**:
$D_{\mathrm{JS}}(p, q) = H\bigl(\frac{p + q}{2}\bigr) - \frac{1}{2}\bigl(H(p) + H(q)\bigr)$. -/
theorem finiteJSD_eq_shannonEntropy {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSD p q = finiteShannonEntropy (fun i ↦ (p.weights i + q.weights i) / 2) -
      (finiteShannonEntropy p.weights + finiteShannonEntropy q.weights) / 2 := by
  rw [finiteJSD_def, finiteShannonEntropy_def, finiteShannonEntropy_def, finiteShannonEntropy_def,
    ← neg_add, neg_div, sub_neg_eq_add, ← Finset.sum_add_distrib, Finset.sum_div,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set x := p.weights i; set y := q.weights i
  have hx : 0 ≤ x := p.weights_nonneg i; have hy : 0 ≤ y := q.weights_nonneg i
  by_cases hxy : x + y = 0
  · simp [show x = 0 by linarith, show y = 0 by linarith]
  · have hs : 0 < x + y := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm hxy)
    rw [finiteJSKernel_def, ite_eq_right hxy, mul_log_two_mul_div_add hx hs,
      show 2 * y / (x + y) = 2 * y / (y + x) by ring,
      mul_log_two_mul_div_add hy (add_comm x y ▸ hs), add_comm y x]; ring

/-- **Measure-theoretic bridge**: for any finite measures $\mu, \nu$ on a finite measurable
singleton space $\iota$ realizing the singleton masses of $p, q \in \Delta_\iota$,
`ENNReal.ofReal (finiteJSD p q) = jensenShannonDiv μ ν`. -/
theorem ofReal_finiteJSD_eq_jensenShannonDiv {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {p q : Convexity.StdSimplex ℝ ι}
    {μ ν : Measure ι} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ i, μ.real {i} = p.weights i) (hν : ∀ i, ν.real {i} = q.weights i) :
    ENNReal.ofReal (finiteJSD p q) = jensenShannonDiv μ ν := by
  set m : Measure ι := (2⁻¹ : ℝ≥0) • μ + (2⁻¹ : ℝ≥0) • ν
  have hμm : μ ≪ m := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    have h0 : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * μ s ≤ m s := le_self_add
    rw [hs, nonpos_iff_eq_zero, mul_eq_zero] at h0; exact h0.resolve_left (by norm_num)
  have hνm : ν ≪ m := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    have h0 : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * ν s ≤ m s := le_add_self
    rw [hs, nonpos_iff_eq_zero, mul_eq_zero] at h0; exact h0.resolve_left (by norm_num)
  have hhalf : ((2⁻¹ : ℝ≥0) : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  have hm_real : ∀ i : ι, m.real {i} = (p.weights i + q.weights i) / 2 := fun i ↦ by
    simp only [m, measureReal_def, add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top μ _))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top ν _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, hhalf, ← measureReal_def, ← measureReal_def,
      hμ i, hν i]; ring
  have hterm_kl (ρ : Measure ι) [IsFiniteMeasure ρ] (w : ι → ℝ)
      (hρm : ρ ≪ m) (hρ : ∀ i, ρ.real {i} = w i) :
      ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * klDiv ρ m =
        ∑ i : ι, ENNReal.ofReal (if p.weights i + q.weights i = 0 then 0
          else (p.weights i + q.weights i) / 4 *
            klFun (2 * w i / (p.weights i + q.weights i))) := by
    rw [klDiv_eq_lintegral_klFun_of_ac hρm, lintegral_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hmi : m {i} = 0
    · have h1 : m.real {i} = 0 := by simp [measureReal_def, hmi]
      simp [hmi,
        show p.weights i = 0 by linarith [hm_real i, p.weights_nonneg i, q.weights_nonneg i],
        show q.weights i = 0 by linarith [hm_real i, p.weights_nonneg i, q.weights_nonneg i]]
    · have hm_pos : 0 < (p.weights i + q.weights i) / 2 := by
        rw [← hm_real i, measureReal_def]; exact ENNReal.toReal_pos hmi (measure_ne_top m _)
      have hxy : p.weights i + q.weights i ≠ 0 := by linarith
      have hhalf_eq : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
        rw [← ENNReal.ofReal_coe_nnreal]; norm_num
      rw [Measure.rnDeriv_eq_measure_singleton_div (μ := ρ) hmi (measure_ne_top m _),
        ENNReal.toReal_div, ← measureReal_def, ← measureReal_def, hρ i, hm_real i,
        ite_eq_right hxy, show m {i} = ENNReal.ofReal ((p.weights i + q.weights i) / 2) by
          rw [← hm_real i, ofReal_measureReal], hhalf_eq]
      have hw_nn : 0 ≤ w i := by rw [← hρ i]; exact measureReal_nonneg
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (klFun_nonneg (div_nonneg hw_nn hm_pos.le)))]
      congr 1
      rw [show w i / ((p.weights i + q.weights i) / 2) = 2 * w i / (p.weights i + q.weights i) by
        field_simp [hm_pos.ne']]; ring
  have hnonneg_term (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (i : ι) :
      0 ≤ if p.weights i + q.weights i = 0 then (0 : ℝ)
        else (p.weights i + q.weights i) / 4 * klFun (2 * w i / (p.weights i + q.weights i)) := by
    split_ifs with hxy
    · exact le_rfl
    · exact mul_nonneg (by positivity) (klFun_nonneg (div_nonneg (mul_nonneg zero_le_two (hw i))
        (lt_of_le_of_ne (add_nonneg (p.weights_nonneg i) (q.weights_nonneg i)) (Ne.symm hxy)).le))
  rw [jensenShannonDiv_def, hterm_kl μ p.weights hμm hμ, hterm_kl ν q.weights hνm hν,
    ← Finset.sum_add_distrib, finiteJSD_def, ENNReal.ofReal_sum_of_nonneg
      fun i _ ↦ finiteJSKernel_nonneg (p.weights_nonneg i) (q.weights_nonneg i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← ENNReal.ofReal_add (hnonneg_term p.weights p.weights_nonneg i)
    (hnonneg_term q.weights q.weights_nonneg i)]
  congr 1; by_cases hxy : p.weights i + q.weights i = 0
  · simp [finiteJSKernel_def, hxy]
  · simp only [hxy, ↓reduceIte]; rw [finiteJSKernel_eq_klFun hxy]; ring

/-- Symmetry of `InformationTheory.finiteJSD`. -/
theorem finiteJSD_comm {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSD p q = finiteJSD q p :=
  Finset.sum_congr rfl fun i _ ↦ finiteJSKernel_comm (p.weights i) (q.weights i)

/-- Nonnegativity of `InformationTheory.finiteJSD`. -/
@[simp] theorem finiteJSD_nonneg {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    0 ≤ finiteJSD p q :=
  Finset.sum_nonneg fun i _ ↦ finiteJSKernel_nonneg (p.weights_nonneg i) (q.weights_nonneg i)

/-- Self-divergence vanishes for `InformationTheory.finiteJSD`. -/
@[simp, grind =] theorem finiteJSD_self {ι : Type*} [Fintype ι] (p : Convexity.StdSimplex ℝ ι) :
    finiteJSD p p = 0 := by simp [finiteJSD_def]

/-- Definiteness of `InformationTheory.finiteJSD`: `finiteJSD p q = 0 ↔ p = q`. -/
@[simp, grind =] theorem finiteJSD_eq_zero_iff {ι : Type*} [Fintype ι]
    (p q : Convexity.StdSimplex ℝ ι) : finiteJSD p q = 0 ↔ p = q := by
  rw [finiteJSD_def, Finset.sum_eq_zero_iff_of_nonneg
    fun i _ ↦ finiteJSKernel_nonneg (p.weights_nonneg i) (q.weights_nonneg i)]
  simp_rw [finiteJSKernel_eq_zero_iff (p.weights_nonneg _) (q.weights_nonneg _)]
  exact ⟨fun h ↦ Convexity.StdSimplex.ext (Finsupp.ext fun i ↦ h i (Finset.mem_univ i)),
    fun h i _ ↦ by rw [h]⟩

/-- Universal $\log 2$ upper bound for `InformationTheory.finiteJSD`. -/
theorem finiteJSD_le_log_two {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSD p q ≤ Real.log 2 := by
  calc finiteJSD p q ≤ ∑ i : ι, Real.log 2 / 2 * (p.weights i + q.weights i) := by
        rw [finiteJSD_def]
        exact Finset.sum_le_sum fun i _ ↦
          finiteJSKernel_le (p.weights_nonneg i) (q.weights_nonneg i)
    _ = Real.log 2 / 2 * (∑ i : ι, p.weights i + ∑ i : ι, q.weights i) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = Real.log 2 := by rw [p.total_of_fintype, q.total_of_fintype]; ring

/-- Nonnegativity of `InformationTheory.finiteJSDBase2`. -/
@[simp] theorem finiteJSDBase2_nonneg {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    0 ≤ finiteJSDBase2 p q := div_nonneg (finiteJSD_nonneg p q) (Real.log_nonneg (by norm_num))

/-- Self-divergence vanishes for `InformationTheory.finiteJSDBase2`. -/
@[simp, grind =] theorem finiteJSDBase2_self {ι : Type*} [Fintype ι]
    (p : Convexity.StdSimplex ℝ ι) : finiteJSDBase2 p p = 0 := by simp [finiteJSDBase2_def]

/-- Symmetry of `InformationTheory.finiteJSDBase2`. -/
theorem finiteJSDBase2_comm {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSDBase2 p q = finiteJSDBase2 q p := by
  rw [finiteJSDBase2_def, finiteJSD_comm, ← finiteJSDBase2_def]

/-- Definiteness of `InformationTheory.finiteJSDBase2`. -/
@[simp, grind =] theorem finiteJSDBase2_eq_zero_iff {ι : Type*} [Fintype ι]
    (p q : Convexity.StdSimplex ℝ ι) : finiteJSDBase2 p q = 0 ↔ p = q := by
  rw [finiteJSDBase2_def, div_eq_zero_iff, or_iff_left (Real.log_pos one_lt_two).ne',
    finiteJSD_eq_zero_iff]

/-- Universal unit upper bound `finiteJSDBase2 p q ≤ 1` (in bits). -/
theorem finiteJSDBase2_le_one {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSDBase2 p q ≤ 1 := (div_le_one (Real.log_pos one_lt_two)).2 (finiteJSD_le_log_two p q)

/-- **Disjoint-support attainment of $\log 2$**: `finiteJSD p q = Real.log 2` if and only if
$p_i q_i = 0$ for every $i \in \iota$. -/
theorem finiteJSD_eq_log_two_iff {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSD p q = Real.log 2 ↔ ∀ i : ι, p.weights i * q.weights i = 0 := by
  have hlog_eq : Real.log 2 = ∑ i : ι, Real.log 2 / 2 * (p.weights i + q.weights i) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, p.total_of_fintype, q.total_of_fintype]; ring
  rw [finiteJSD_def, hlog_eq, Finset.sum_eq_sum_iff_of_le
    fun i _ ↦ finiteJSKernel_le (p.weights_nonneg i) (q.weights_nonneg i)]
  simp_rw [Finset.mem_univ, true_implies,
    finiteJSKernel_eq_right_iff (p.weights_nonneg _) (q.weights_nonneg _)]

/-- **Disjoint-support attainment of $1$ bit**: `finiteJSDBase2 p q = 1` if and only if
$p_i q_i = 0$ for every $i \in \iota$. -/
theorem finiteJSDBase2_eq_one_iff {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSDBase2 p q = 1 ↔ ∀ i : ι, p.weights i * q.weights i = 0 := by
  rw [finiteJSDBase2_def, div_eq_one_iff_eq (Real.log_pos one_lt_two).ne', finiteJSD_eq_log_two_iff]

/-- **Joint convexity of finite Jensen–Shannon divergence** on
$\Delta_\iota \times \Delta_\iota$. -/
theorem finiteJSD_convex_comb {ι : Type*} [Fintype ι] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (p₁ p₂ q₁ q₂ : Convexity.StdSimplex ℝ ι) :
    finiteJSD (Convexity.convexCombPair a b ha hb hab p₁ p₂)
        (Convexity.convexCombPair a b ha hb hab q₁ q₂) ≤
      a * finiteJSD p₁ q₁ + b * finiteJSD p₂ q₂ := by
  simp only [finiteJSD_def, Convexity.StdSimplex.weights_convexCombPair, Finsupp.coe_add,
    Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ finiteJSKernel_convex_comb ha hb (p₁.weights_nonneg i)
    (p₂.weights_nonneg i) (q₁.weights_nonneg i) (q₂.weights_nonneg i)

/-- Pushforward of $p \in \Delta_\iota$ along a row-stochastic Markov kernel
$K : \iota \times \kappa \to \mathbb{R}$. -/
def markovPushforward {ι κ : Type*} [Fintype ι] [Fintype κ]
    (K : Matrix ι κ ℝ) (hK_nonneg : ∀ i j, 0 ≤ K i j) (hK_row : ∀ i, ∑ j, K i j = 1)
    (p : Convexity.StdSimplex ℝ ι) : Convexity.StdSimplex ℝ κ where
  weights := Finsupp.equivFunOnFinite.symm (fun j ↦ ∑ i : ι, p.weights i * K i j)
  nonneg j := by
    simpa using Finset.sum_nonneg fun i _ ↦ mul_nonneg (p.weights_nonneg i) (hK_nonneg i j)
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]; simp only [Finsupp.coe_equivFunOnFinite_symm]
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hK_row, mul_one, p.total_of_fintype]

/-- Definitional unfolding of `InformationTheory.markovPushforward`. -/
lemma markovPushforward_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (K : Matrix ι κ ℝ) (hK_nonneg : ∀ i j, 0 ≤ K i j) (hK_row : ∀ i, ∑ j, K i j = 1)
    (p : Convexity.StdSimplex ℝ ι) :
    (markovPushforward K hK_nonneg hK_row p).weights =
      Finsupp.equivFunOnFinite.symm (fun j ↦ ∑ i : ι, p.weights i * K i j) := by rfl

/-- Coordinate evaluation of `InformationTheory.markovPushforward`. -/
@[simp, grind =] theorem markovPushforward_weights {ι κ : Type*} [Fintype ι] [Fintype κ]
    (K : Matrix ι κ ℝ) (hK_nonneg : ∀ i j, 0 ≤ K i j) (hK_row : ∀ i, ∑ j, K i j = 1)
    (p : Convexity.StdSimplex ℝ ι) (j : κ) :
    (markovPushforward K hK_nonneg hK_row p).weights j = ∑ i : ι, p.weights i * K i j := by rfl

/-- **Markov data-processing inequality for finite Jensen–Shannon divergence**:
$D_{\mathrm{JS}}(K_* p, K_* q) \le D_{\mathrm{JS}}(p, q)$ for any row-stochastic matrix $K$. -/
theorem finiteJSD_markovPushforward_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (K : Matrix ι κ ℝ) (hK_nonneg : ∀ i j, 0 ≤ K i j) (hK_row : ∀ i, ∑ j, K i j = 1)
    (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSD (markovPushforward K hK_nonneg hK_row p)
      (markovPushforward K hK_nonneg hK_row q) ≤ finiteJSD p q := by
  simp only [finiteJSD_def, markovPushforward_weights]
  calc ∑ j : κ, finiteJSKernel (∑ i : ι, p.weights i * K i j) (∑ i : ι, q.weights i * K i j)
      ≤ ∑ j : κ, ∑ i : ι, finiteJSKernel (p.weights i * K i j) (q.weights i * K i j) :=
        Finset.sum_le_sum fun j _ ↦ finiteJSKernel_sum_le Finset.univ
          (fun i _ ↦ mul_nonneg (p.weights_nonneg i) (hK_nonneg i j))
          (fun i _ ↦ mul_nonneg (q.weights_nonneg i) (hK_nonneg i j))
    _ = ∑ i : ι, (∑ j : κ, K i j) * finiteJSKernel (p.weights i) (q.weights i) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_comm (p.weights i), mul_comm (q.weights i),
          finiteJSKernel_mul_nonneg (hK_nonneg i j)]
    _ = finiteJSD p q := by simp [hK_row, finiteJSD_def]

end FiniteJSD

/-! ### 2. Fuglede–Topsøe Laplace integral and isometric Hilbert embedding -/

section HilbertEmbedding

private lemma integrableOn_and_frullani_of_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IntegrableOn (fun u : ℝ ↦ (Real.exp (-a * u) - Real.exp (-b * u)) / u) (Set.Ioi 0) ∧
      ∫ u in Set.Ioi (0 : ℝ), (Real.exp (-a * u) - Real.exp (-b * u)) / u = Real.log (b / a) := by
  let g : ℝ → ℝ := fun u ↦ (Real.exp (-a * u) - Real.exp (-b * u)) / u
  have hinner_u : ∀ᵐ u ∂(volume.restrict (Set.Ioi 0)),
      (∫⁻ s, ENNReal.ofReal (Real.exp (-s * u)) ∂(volume.restrict (Set.Ioo a b))) =
        ENNReal.ofReal (g u) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))] with u hu
    have hu_pos : 0 < u := hu
    have hint_s : IntegrableOn (fun s : ℝ ↦ Real.exp (-s * u)) (Set.Ioo a b) :=
      (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_s (.of_forall fun s ↦ (Real.exp_pos _).le)]
    congr 1; rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hab.le]
    have hderiv : ∀ s ∈ Set.uIcc a b,
        HasDerivAt (fun s : ℝ ↦ -Real.exp (-s * u) / u) (Real.exp (-s * u)) s := fun s _ ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s * u)) (-u * Real.exp (-s * u)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-u)).exp
      exact (hd.neg.div_const u).congr_deriv (by field_simp [hu_pos.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) a b)]; dsimp [g]; ring
  have hinner_s : ∀ᵐ s ∂(volume.restrict (Set.Ioo a b)),
      (∫⁻ u, ENNReal.ofReal (Real.exp (-s * u)) ∂(volume.restrict (Set.Ioi 0))) =
        ENNReal.ofReal (1 / s) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Set.Ioo a b))] with s hs
    have hs_pos : 0 < s := ha.trans hs.1
    have hint_u : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u)) (Set.Ioi 0) := by
      simpa only [pow_zero, one_mul, neg_mul] using
        TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hs_pos
    rw [← ofReal_integral_eq_lintegral_ofReal hint_u (.of_forall fun u ↦ (Real.exp_pos _).le)]
    congr 1
    simpa only [pow_zero, one_mul, neg_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
      using TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 hs_pos
  have hint_inv : IntegrableOn (fun s : ℝ ↦ 1 / s) (Set.Ioo a b) :=
    ((continuousOn_const (c := (1 : ℝ))).div (continuousOn_id' (Set.Icc a b))
      fun s (hs : s ∈ Set.Icc a b) ↦
        (ha.trans_le (Set.mem_Icc.1 hs).1).ne').integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hnn_inv : ∀ᵐ s ∂(volume.restrict (Set.Ioo a b)), 0 ≤ 1 / s :=
    ae_restrict_of_forall_mem (measurableSet_Ioo : MeasurableSet (Set.Ioo a b))
      fun s (hs : s ∈ Set.Ioo a b) ↦ one_div_nonneg.2 (ha.trans (Set.mem_Ioo.1 hs).1).le
  have hrhs_eval : (∫⁻ s, ENNReal.ofReal (1 / s) ∂(volume.restrict (Set.Ioo a b))) =
      ENNReal.ofReal (Real.log (b / a)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_inv hnn_inv]; congr 1
    rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab.le]
    simp_rw [one_div]; rw [integral_inv_of_pos ha (ha.trans hab)]
  have hswap : (∫⁻ u, ENNReal.ofReal (g u) ∂(volume.restrict (Set.Ioi 0))) =
      ENNReal.ofReal (Real.log (b / a)) := by
    calc (∫⁻ u, ENNReal.ofReal (g u) ∂(volume.restrict (Set.Ioi 0)))
        = ∫⁻ u, (∫⁻ s, ENNReal.ofReal (Real.exp (-s * u)) ∂(volume.restrict (Set.Ioo a b)))
            ∂(volume.restrict (Set.Ioi 0)) := (lintegral_congr_ae hinner_u).symm
      _ = ∫⁻ s, (∫⁻ u, ENNReal.ofReal (Real.exp (-s * u)) ∂(volume.restrict (Set.Ioi 0)))
            ∂(volume.restrict (Set.Ioo a b)) :=
          lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))
      _ = ∫⁻ s, ENNReal.ofReal (1 / s) ∂(volume.restrict (Set.Ioo a b)) :=
          lintegral_congr_ae hinner_s
      _ = ENNReal.ofReal (Real.log (b / a)) := hrhs_eval
  have hg_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] g := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))] with u hu
    have hu_pos : 0 < u := hu
    exact div_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith))) hu_pos.le
  have hg_int : Integrable g (volume.restrict (Set.Ioi 0)) :=
    (lintegral_ofReal_ne_top_iff_integrable
      (Measurable.aemeasurable (by fun_prop)).aestronglyMeasurable hg_nn).1
      (hswap ▸ ENNReal.ofReal_ne_top)
  exact ⟨hg_int, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hg_nn)
    (Real.log_nonneg ((one_le_div ha).2 hab.le))).1
    (by rw [ofReal_integral_eq_lintegral_ofReal hg_int hg_nn, hswap])⟩

private lemma integrableOn_frullani {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ ↦ (Real.exp (-a * u) - Real.exp (-b * u)) / u) (Set.Ioi 0) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact (integrableOn_and_frullani_of_lt ha hab).1
  · simp only [sub_self, zero_div]; exact integrableOn_zero
  · exact (integrableOn_and_frullani_of_lt hb hba).1.neg.congr_fun
      (fun u _ ↦ by simp only [Pi.neg_apply]; ring) measurableSet_Ioi

/-- **Frullani's integral identity**: for all $a, b > 0$,
$\int_0^\infty \frac{e^{-a u} - e^{-b u}}{u}\,\mathrm{d}u = \log(b / a)$. -/
theorem frullani_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ u in Set.Ioi (0 : ℝ), (Real.exp (-a * u) - Real.exp (-b * u)) / u = Real.log (b / a) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact (integrableOn_and_frullani_of_lt ha hab).2
  · simp [div_self ha.ne']
  · have h := (integrableOn_and_frullani_of_lt hb hba).2
    have hneg : (fun u : ℝ ↦ (Real.exp (-a * u) - Real.exp (-b * u)) / u) =
        fun u : ℝ ↦ -((Real.exp (-b * u) - Real.exp (-a * u)) / u) := by ext u; ring
    rw [hneg, integral_neg (f := fun u : ℝ ↦ (Real.exp (-b * u) - Real.exp (-a * u)) / u),
      h, ← Real.log_inv, inv_div]

private lemma exp_neg_sub_exp_neg_le {u x y : ℝ} (hu : 0 ≤ u) (hy : 0 ≤ y) (hyx : y ≤ x) :
    Real.exp (-u * y) - Real.exp (-u * x) ≤ u * (x - y) := by
  have h1 : 1 - Real.exp (-(u * (x - y))) ≤ u * (x - y) := by
    linarith [Real.add_one_le_exp (-(u * (x - y)))]
  have hexp_le1 : Real.exp (-u * y) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  rw [show Real.exp (-u * y) - Real.exp (-u * x) =
      Real.exp (-u * y) * (1 - Real.exp (-(u * (x - y)))) by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring]
  exact (mul_le_mul hexp_le1 h1 (sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith)))
    zero_le_one).trans_eq (one_mul _)

private lemma integrableOn_finiteJSKernel_integrand {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    IntegrableOn (fun u : ℝ ↦ ((Real.exp (-u * x) - Real.exp (-u * y)) / u) ^ 2) (Set.Ioi 0) := by
  wlog hyx : y ≤ x generalizing x y
  · exact (this hy hx (le_of_not_ge hyx)).congr_fun (fun u _ ↦ by ring) measurableSet_Ioi
  let f : ℝ → ℝ := fun u ↦ ((Real.exp (-u * x) - Real.exp (-u * y)) / u) ^ 2
  have hf_ioc : IntegrableOn f (Set.Ioc 0 1) := by
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      ((Measurable.aemeasurable (by fun_prop)).aestronglyMeasurable) ((x - y) ^ 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u ⟨hu0, _⟩
    have hdiff_nn : 0 ≤ Real.exp (-u * y) - Real.exp (-u * x) :=
      sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith))
    have hdiff_le := exp_neg_sub_exp_neg_le hu0.le hy hyx
    have hquot_nn : 0 ≤ (Real.exp (-u * y) - Real.exp (-u * x)) / u := div_nonneg hdiff_nn hu0.le
    dsimp [f]; rw [abs_pow, sq_abs, show ((Real.exp (-u * x) - Real.exp (-u * y)) / u) ^ 2 =
      ((Real.exp (-u * y) - Real.exp (-u * x)) / u) ^ 2 by ring]
    exact sq_le_sq' (by linarith) ((div_le_iff₀ hu0).2 (by linarith))
  have hf_ioi : IntegrableOn f (Set.Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).mono'
      ((Measurable.aemeasurable (by fun_prop)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu1
    have hu_pos : 0 < u := zero_lt_one.trans hu1
    have hx_le1 : Real.exp (-u * x) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have hy_le1 : Real.exp (-u * y) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have habs : |Real.exp (-u * x) - Real.exp (-u * y)| ≤ 1 :=
      abs_le.2 ⟨by linarith [Real.exp_pos (-u * x)], by linarith [Real.exp_pos (-u * y)]⟩
    dsimp [f]; rw [abs_pow, sq_abs, div_pow, ← sq_abs (Real.exp (-u * x) - Real.exp (-u * y))]
    have hnum : |Real.exp (-u * x) - Real.exp (-u * y)| ^ 2 ≤ 1 := by
      simpa using sq_le_sq' (by linarith [abs_nonneg (Real.exp (-u * x) - Real.exp (-u * y))]) habs
    calc |Real.exp (-u * x) - Real.exp (-u * y)| ^ 2 / u ^ 2
        ≤ 1 / u ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg u)
      _ = u ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu_pos.le,
            Real.rpow_natCast, one_div]
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]; exact hf_ioc.union hf_ioi

private lemma tendsto_integral_Ioc_inv_nat_atTop {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioi 0)) :
    Tendsto (fun n : ℕ ↦ ∫ u in (((n + 1 : ℕ) : ℝ)⁻¹)..((n + 1 : ℕ) : ℝ), g u)
      atTop (𝓝 (∫ u in Set.Ioi (0 : ℝ), g u)) := by
  let a : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)⁻¹
  let b : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ by positivity
  have hab : ∀ n : ℕ, a n ≤ b n := fun n ↦ by
    dsimp [a, b]; have h1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by norm_cast; omega
    exact (inv_le_one_of_one_le₀ h1).trans h1
  have heq : ∀ n : ℕ, (∫ u in a n..b n, g u) =
      ∫ u in Set.Ioi (0 : ℝ), (Set.Ioc (a n) (b n)).indicator g u := fun n ↦ by
    rw [intervalIntegral.integral_of_le (hab n),
      ← MeasureTheory.integral_indicator measurableSet_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Ioi,
      Set.indicator_indicator, Set.inter_comm, Set.inter_eq_self_of_subset_left
        (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (ha_pos n).le))]
  change Tendsto (fun n : ℕ ↦ ∫ u in a n..b n, g u) atTop _
  simp_rw [heq]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun u ↦ ‖g u‖)
    (Eventually.of_forall fun n ↦ hg.aestronglyMeasurable.indicator measurableSet_Ioc)
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun u ↦ norm_indicator_le_norm_self g u)
    hg.norm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt hu
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt u
  have h_ev : ∀ᶠ n : ℕ in atTop, u ∈ Set.Ioc (a n) (b n) := by
    rw [eventually_atTop]
    refine ⟨max n₁ n₂, fun n hn ↦ ⟨?_, ?_⟩⟩
    · have hn1 : n₁ ≤ n := (le_max_left n₁ n₂).trans hn
      have hinv : a n ≤ 1 / ((n₁ : ℝ) + 1) := by
        dsimp [a]; rw [one_div]; gcongr; exact_mod_cast Nat.add_le_add_right hn1 1
      exact hinv.trans_lt hn₁
    · have hn2 : n₂ ≤ n := (le_max_right n₁ n₂).trans hn
      exact hn₂.le.trans (by dsimp [b]; exact_mod_cast hn2.trans (Nat.le_succ n))
  exact tendsto_const_nhds.congr' (h_ev.mono fun n hn ↦ (Set.indicator_of_mem hn g).symm)

private lemma integrableOn_and_frullani_scaled (c a b : ℝ) (hc : 0 ≤ c) (ha : 0 < a)
    (hb : c = 0 ∨ 0 < b) :
    IntegrableOn (fun u : ℝ ↦ c * ((Real.exp (-a * u) - Real.exp (-b * u)) / u)) (Set.Ioi 0) ∧
      ∫ u in Set.Ioi (0 : ℝ), c * ((Real.exp (-a * u) - Real.exp (-b * u)) / u) =
        c * Real.log (b / a) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · have hb_pos : 0 < b := hb.resolve_left hc_pos.ne'
    exact ⟨(integrableOn_frullani ha hb_pos).const_mul c,
      by rw [integral_const_mul, frullani_integral ha hb_pos]⟩

/-- **Fuglede–Topsøe Laplace square-integral representation**: for all $x, y \ge 0$,
$\delta_{\mathrm{JS}}(x, y) = \frac{1}{4}\int_0^\infty
\bigl(\frac{e^{-ux} - e^{-uy}}{u}\bigr)^2\,\mathrm{d}u$. -/
theorem finiteJSKernel_eq_integral {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    finiteJSKernel x y =
      (1 / 4) * ∫ u in Set.Ioi (0 : ℝ), ((Real.exp (-u * x) - Real.exp (-u * y)) / u) ^ 2 := by
  rcases eq_or_ne x y with rfl | hne
  · simp
  wlog hyx : y < x generalizing x y
  · rw [finiteJSKernel_comm, this hy hx hne.symm (lt_of_le_of_ne (le_of_not_gt hyx) hne)]
    congr 2; ext u; ring
  have hx_pos : 0 < x := hy.trans_lt hyx
  have hxy_pos : 0 < x + y := add_pos_of_pos_of_nonneg hx_pos hy
  let f : ℝ → ℝ := fun u ↦ ((Real.exp (-u * x) - Real.exp (-u * y)) / u) ^ 2
  let U : ℝ → ℝ := fun u ↦ (Real.exp (-u * x) - Real.exp (-u * y)) ^ 2
  let dU : ℝ → ℝ := fun u ↦ 2 * x * (Real.exp (-(x + y) * u) - Real.exp (-(2 * x) * u)) +
    2 * y * (Real.exp (-(x + y) * u) - Real.exp (-(2 * y) * u))
  let a : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)⁻¹
  let b : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ by positivity
  have hab : ∀ n : ℕ, a n ≤ b n := fun n ↦ by
    dsimp [a, b]; have h1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by norm_cast; omega
    exact (inv_le_one_of_one_le₀ h1).trans h1
  have hibp : ∀ n : ℕ, (∫ u in a n..b n, f u) =
      U (a n) / a n - U (b n) / b n + ∫ u in a n..b n, dU u / u := fun n ↦ by
    have hU_deriv : ∀ u ∈ Set.uIcc (a n) (b n), HasDerivAt U (dU u) u := fun u _ ↦ by
      have hx_d : HasDerivAt (fun u : ℝ ↦ Real.exp (-u * x)) (-x * Real.exp (-u * x)) u := by
        simpa [mul_comm] using ((hasDerivAt_id u).const_mul (-x)).exp
      have hy_d : HasDerivAt (fun u : ℝ ↦ Real.exp (-u * y)) (-y * Real.exp (-u * y)) u := by
        simpa [mul_comm] using ((hasDerivAt_id u).const_mul (-y)).exp
      have hsq := (hx_d.sub hy_d).pow 2
      simp only [Nat.add_one_sub_one, pow_one] at hsq
      refine hsq.congr_deriv ?_; dsimp [dU]
      calc 2 * (Real.exp (-u * x) - Real.exp (-u * y)) *
              (-x * Real.exp (-u * x) - -y * Real.exp (-u * y))
          = 2 * x * (Real.exp (-u * x) * Real.exp (-u * y) -
              Real.exp (-u * x) * Real.exp (-u * x)) +
            2 * y * (Real.exp (-u * x) * Real.exp (-u * y) -
              Real.exp (-u * y) * Real.exp (-u * y)) := by ring
        _ = 2 * x * (Real.exp (-(x + y) * u) - Real.exp (-(2 * x) * u)) +
            2 * y * (Real.exp (-(x + y) * u) - Real.exp (-(2 * y) * u)) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            congr 2 <;> congr 1 <;> congr 1 <;> ring
    have hIcc : Set.uIcc (a n) (b n) = Set.Icc (a n) (b n) := Set.uIcc_of_le (hab n)
    have hV_deriv : ∀ u ∈ Set.uIcc (a n) (b n), HasDerivAt (fun u : ℝ ↦ -u⁻¹) (u⁻¹ ^ 2) u :=
      fun u hu ↦ by
        have hu' : u ∈ Set.Icc (a n) (b n) := hIcc ▸ hu
        exact (hasDerivAt_inv ((ha_pos n).trans_le (Set.mem_Icc.1 hu').1).ne').neg.congr_deriv
          (by field_simp)
    have hV_int : IntervalIntegrable (fun u : ℝ ↦ u⁻¹ ^ 2) volume (a n) (b n) :=
      ((continuousOn_id.inv₀ fun u hu ↦
        ((ha_pos n).trans_le (Set.mem_Icc.1 (hIcc ▸ hu)).1).ne').pow 2).intervalIntegrable
    have h_res := intervalIntegral.integral_mul_deriv_eq_deriv_mul hU_deriv hV_deriv
      (Continuous.intervalIntegrable (by fun_prop) _ _) hV_int
    rw [show (fun u : ℝ ↦ U u * u⁻¹ ^ 2) = f by ext u; dsimp [U, f]; ring] at h_res
    rw [h_res, show (∫ u in a n..b n, dU u * -u⁻¹) = -∫ u in a n..b n, dU u / u by
      rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun u _ ↦ by ring]
    ring
  have hUa_tendsto : Tendsto (fun n : ℕ ↦ U (a n) / a n) atTop (𝓝 0) := by
    have ha_tendsto : Tendsto a atTop (𝓝 0) :=
      (tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        fun n ↦ by dsimp [a]; simp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ha_tendsto.mul_const ((x - y) ^ 2))
      (fun n ↦ div_nonneg (sq_nonneg _) (ha_pos n).le) fun n ↦ ?_
    have hdiff := exp_neg_sub_exp_neg_le (ha_pos n).le hy hyx.le
    have hle_exp : Real.exp (-a n * x) ≤ Real.exp (-a n * y) :=
      Real.exp_le_exp.2 (by nlinarith [(ha_pos n).le])
    have hsq : U (a n) ≤ (a n * (x - y)) ^ 2 := by
      rw [show U (a n) = (Real.exp (-a n * y) - Real.exp (-a n * x)) ^ 2 by dsimp [U]; ring]
      exact sq_le_sq' (by linarith) hdiff
    exact (div_le_div_of_nonneg_right hsq (ha_pos n).le).trans_eq (by field_simp [(ha_pos n).ne'])
  have hUb_tendsto : Tendsto (fun n : ℕ ↦ U (b n) / b n) atTop (𝓝 0) := by
    have hb_tendsto : Tendsto (fun n : ℕ ↦ (4 : ℝ) / b n) atTop (𝓝 0) := by
      simpa [b] using tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb_tendsto
      (fun n ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) fun n ↦ ?_
    have hb_pos : 0 < b n := by positivity
    have hx_le1 : Real.exp (-b n * x) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have hy_le1 : Real.exp (-b n * y) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have habs : |Real.exp (-b n * x) - Real.exp (-b n * y)| ≤ 2 :=
      abs_le.2 ⟨by linarith [Real.exp_pos (-b n * x)], by linarith [Real.exp_pos (-b n * y)]⟩
    have hsq : U (b n) ≤ 4 := by
      dsimp [U]; rw [← sq_abs]
      exact (sq_le_sq' (by linarith [abs_nonneg (Real.exp (-b n * x) - Real.exp (-b n * y))])
        habs).trans_eq (by norm_num)
    exact div_le_div_of_nonneg_right hsq hb_pos.le
  have ht1 := integrableOn_and_frullani_scaled (2 * x) (x + y) (2 * x)
    (by positivity) hxy_pos (Or.inr (by positivity))
  have ht2 := integrableOn_and_frullani_scaled (2 * y) (x + y) (2 * y) (by positivity) hxy_pos
    (hy.eq_or_lt.imp (fun h ↦ by linarith) fun h ↦ by positivity)
  have hdU_int : IntegrableOn (fun u : ℝ ↦ dU u / u) (Set.Ioi 0) :=
    (ht1.1.add ht2.1).congr_fun (fun u _ ↦ by dsimp [dU]; ring) measurableSet_Ioi
  have hdU_int_eq : (∫ u in Set.Ioi (0 : ℝ), dU u / u) =
      2 * x * Real.log (2 * x / (x + y)) + 2 * y * Real.log (2 * y / (x + y)) := by
    rw [show (fun u : ℝ ↦ dU u / u) = fun u : ℝ ↦
        2 * x * ((Real.exp (-(x + y) * u) - Real.exp (-(2 * x) * u)) / u) +
        2 * y * ((Real.exp (-(x + y) * u) - Real.exp (-(2 * y) * u)) / u) by
          ext u; dsimp [dU]; ring,
      integral_add ht1.1 ht2.1, ht1.2, ht2.2]
  have htot := (hUa_tendsto.sub hUb_tendsto).add
    (hdU_int_eq ▸ tendsto_integral_Ioc_inv_nat_atTop hdU_int)
  rw [sub_zero, zero_add] at htot
  have h_int_eq : (∫ u in Set.Ioi (0 : ℝ), f u) =
      2 * x * Real.log (2 * x / (x + y)) + 2 * y * Real.log (2 * y / (x + y)) :=
    tendsto_nhds_unique
      (tendsto_integral_Ioc_inv_nat_atTop (integrableOn_finiteJSKernel_integrand hx hy))
      (htot.congr fun n ↦ (hibp n).symm)
  rw [finiteJSKernel_def, ite_eq_right hxy_pos.ne']
  change _ = (1 / 4) * ∫ u in Set.Ioi (0 : ℝ), f u; rw [h_int_eq]; ring

private def jsdEmbedRaw {ι : Type*} (p : Convexity.StdSimplex ℝ ι) :
    ℝ → EuclideanSpace ℝ ι :=
  fun u ↦ WithLp.toLp 2 (fun i ↦ (1 - Real.exp (-u * p.weights i)) / (2 * u))

private lemma memLp_jsdHilbertEmbed {ι : Type*} [Fintype ι] (p : Convexity.StdSimplex ℝ ι) :
    MemLp (jsdEmbedRaw p) 2 (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hcont : ContinuousOn (jsdEmbedRaw p) (Set.Ioi (0 : ℝ)) :=
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp_continuousOn <| continuousOn_pi.2 fun i ↦ by
      change ContinuousOn (fun u : ℝ ↦ (1 - Real.exp (-u * p.weights i)) / (2 * u))
        (Set.Ioi (0 : ℝ))
      fun_prop (disch := intro u hu; exact mul_ne_zero two_ne_zero (Set.mem_Ioi.1 hu).ne')
  rw [memLp_two_iff_integrable_sq_norm (hcont.aestronglyMeasurable measurableSet_Ioi)]
  have hnorm_sq : (fun u : ℝ ↦ ‖jsdEmbedRaw p u‖ ^ 2) = fun u : ℝ ↦ ∑ i : ι, (1 / 4 : ℝ) *
      ((Real.exp (-u * p.weights i) - Real.exp (-u * 0)) / u) ^ 2 := by
    ext u; rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [jsdEmbedRaw, Real.norm_eq_abs, sq_abs, mul_zero, Real.exp_zero]; ring
  rw [hnorm_sq]; exact integrable_finsetSum Finset.univ fun i _ ↦
    (integrableOn_finiteJSKernel_integrand (p.weights_nonneg i) le_rfl).const_mul (1 / 4)

/-- **Fuglede–Topsøe Hilbert space embedding**: maps $p \in \Delta_\iota$ to the
$L^2((0, \infty); \mathbb{R}^\iota)$ class of
$u \mapsto \bigl(\frac{1 - e^{-u p_i}}{2 u}\bigr)_{i \in \iota}$. -/
def jsdHilbertEmbed {ι : Type*} [Fintype ι] (p : Convexity.StdSimplex ℝ ι) :
    MeasureTheory.Lp (EuclideanSpace ℝ ι) 2 (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) :=
  (memLp_jsdHilbertEmbed p).toLp (jsdEmbedRaw p)

/-- Almost-everywhere representative of `InformationTheory.jsdHilbertEmbed`. -/
theorem jsdHilbertEmbed_coeFn {ι : Type*} [Fintype ι] (p : Convexity.StdSimplex ℝ ι) :
    (jsdHilbertEmbed p : ℝ → EuclideanSpace ℝ ι) =ᵐ[MeasureTheory.volume.restrict (Set.Ioi 0)]
      fun u ↦ WithLp.toLp 2 (fun i ↦ (1 - Real.exp (-u * p.weights i)) / (2 * u)) :=
  (memLp_jsdHilbertEmbed p).coeFn_toLp

/-- **Spherical Hilbert image**: every embedded distribution lies on the sphere of radius
$\sqrt{(\log 2) / 2}$ in $L^2((0, \infty); \mathbb{R}^\iota)$. -/
theorem norm_sq_jsdHilbertEmbed {ι : Type*} [Fintype ι] (p : Convexity.StdSimplex ℝ ι) :
    ‖jsdHilbertEmbed p‖ ^ 2 = Real.log 2 / 2 := by
  let μ : Measure ℝ := MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))
  have hnorm : ‖jsdHilbertEmbed p‖ ^ 2 = ∫ u, ‖jsdEmbedRaw p u‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ((jsdHilbertEmbed_coeFn p).mono fun u hu ↦ ?_)
    dsimp only; rw [real_inner_self_eq_norm_sq, hu]; rfl
  have hpw : (fun u : ℝ ↦ ‖jsdEmbedRaw p u‖ ^ 2) = fun u : ℝ ↦ ∑ i : ι, (1 / 4 : ℝ) *
      ((Real.exp (-u * p.weights i) - Real.exp (-u * 0)) / u) ^ 2 := by
    ext u; rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [jsdEmbedRaw, Real.norm_eq_abs, sq_abs, mul_zero, Real.exp_zero]; ring
  rw [hnorm, hpw, integral_finsetSum Finset.univ fun i _ ↦
    (integrableOn_finiteJSKernel_integrand (p.weights_nonneg i) le_rfl).const_mul (1 / 4)]
  simp_rw [integral_const_mul, ← finiteJSKernel_eq_integral (p.weights_nonneg _) le_rfl,
    finiteJSKernel_zero_right, ← Finset.mul_sum, p.total_of_fintype, mul_one]

/-- **Squared-norm isometric embedding identity**:
$\|\Phi_{\mathrm{JS}}(p) - \Phi_{\mathrm{JS}}(q)\|^2 = D_{\mathrm{JS}}(p, q)$. -/
theorem norm_sq_jsdHilbertEmbed_sub {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    ‖jsdHilbertEmbed p - jsdHilbertEmbed q‖ ^ 2 = finiteJSD p q := by
  let μ : Measure ℝ := MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))
  have hnorm : ‖jsdHilbertEmbed p - jsdHilbertEmbed q‖ ^ 2 =
      ∫ u, ‖jsdEmbedRaw p u - jsdEmbedRaw q u‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    have hsub := (Lp.coeFn_sub (jsdHilbertEmbed p) (jsdHilbertEmbed q)).trans
      ((jsdHilbertEmbed_coeFn p).sub (jsdHilbertEmbed_coeFn q))
    refine integral_congr_ae (hsub.mono fun u hu ↦ ?_)
    dsimp only; rw [real_inner_self_eq_norm_sq, hu]; rfl
  have hpw : (fun u : ℝ ↦ ‖jsdEmbedRaw p u - jsdEmbedRaw q u‖ ^ 2) = fun u : ℝ ↦
      ∑ i : ι, (1 / 4 : ℝ) *
        ((Real.exp (-u * p.weights i) - Real.exp (-u * q.weights i)) / u) ^ 2 := by
    ext u; rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [jsdEmbedRaw, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; ring
  rw [hnorm, hpw, integral_finsetSum Finset.univ fun i _ ↦
    (integrableOn_finiteJSKernel_integrand (p.weights_nonneg i) (q.weights_nonneg i)).const_mul
      (1 / 4)]
  simp_rw [integral_const_mul,
    ← finiteJSKernel_eq_integral (p.weights_nonneg _) (q.weights_nonneg _), finiteJSD_def]

/-- **Isometric Hilbert space embedding**:
$\mathrm{dist}(\Phi_{\mathrm{JS}}(p), \Phi_{\mathrm{JS}}(q)) = d_{\mathrm{JS}}(p, q)$. -/
theorem dist_jsdHilbertEmbed {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    dist (jsdHilbertEmbed p) (jsdHilbertEmbed q) = finiteJSDist p q := by
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sq_jsdHilbertEmbed_sub, finiteJSDist_def]

/-- Nonnegativity of `InformationTheory.finiteJSDist`. -/
@[simp] theorem finiteJSDist_nonneg {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    0 ≤ finiteJSDist p q := Real.sqrt_nonneg _

/-- Squared Jensen–Shannon distance recovers `InformationTheory.finiteJSD`. -/
theorem sq_finiteJSDist {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSDist p q ^ 2 = finiteJSD p q := by
  rw [finiteJSDist_def, Real.sq_sqrt (finiteJSD_nonneg p q)]

/-- Zero self-distance for `InformationTheory.finiteJSDist`. -/
@[simp, grind =] theorem finiteJSDist_self {ι : Type*} [Fintype ι]
    (p : Convexity.StdSimplex ℝ ι) : finiteJSDist p p = 0 := by simp [finiteJSDist_def]

/-- Symmetry of `InformationTheory.finiteJSDist`. -/
theorem finiteJSDist_comm {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSDist p q = finiteJSDist q p := by
  rw [finiteJSDist_def, finiteJSD_comm, ← finiteJSDist_def]

/-- **Triangle inequality for the Jensen–Shannon distance** $d_{\mathrm{JS}}$. -/
theorem finiteJSDist_triangle {ι : Type*} [Fintype ι] (p q r : Convexity.StdSimplex ℝ ι) :
    finiteJSDist p r ≤ finiteJSDist p q + finiteJSDist q r := by
  rw [← dist_jsdHilbertEmbed p r, ← dist_jsdHilbertEmbed p q, ← dist_jsdHilbertEmbed q r]
  exact dist_triangle _ _ _

/-- Definiteness of `InformationTheory.finiteJSDist`: `finiteJSDist p q = 0 ↔ p = q`. -/
@[simp, grind =] theorem finiteJSDist_eq_zero_iff {ι : Type*} [Fintype ι]
    (p q : Convexity.StdSimplex ℝ ι) : finiteJSDist p q = 0 ↔ p = q := by
  rw [finiteJSDist_def, Real.sqrt_eq_zero (finiteJSD_nonneg p q), finiteJSD_eq_zero_iff]

/-- Universal $\sqrt{\log 2}$ upper bound for `InformationTheory.finiteJSDist`. -/
theorem finiteJSDist_le_sqrt_log_two {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSDist p q ≤ √(Real.log 2) := Real.sqrt_le_sqrt (finiteJSD_le_log_two p q)

/-- Rescaling identity `finiteJSDistBase2 p q = finiteJSDist p q / √(Real.log 2)`. -/
theorem finiteJSDistBase2_eq_div {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSDistBase2 p q = finiteJSDist p q / √(Real.log 2) := by
  rw [finiteJSDistBase2_def, finiteJSDBase2_def, finiteJSDist_def,
    Real.sqrt_div (finiteJSD_nonneg p q)]

/-- Nonnegativity of `InformationTheory.finiteJSDistBase2`. -/
@[simp] theorem finiteJSDistBase2_nonneg {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    0 ≤ finiteJSDistBase2 p q := Real.sqrt_nonneg _

/-- Squared base-2 Jensen–Shannon distance recovers `InformationTheory.finiteJSDBase2`. -/
theorem sq_finiteJSDistBase2 {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSDistBase2 p q ^ 2 = finiteJSDBase2 p q := by
  rw [finiteJSDistBase2_def, Real.sq_sqrt (finiteJSDBase2_nonneg p q)]

/-- Zero self-distance for `InformationTheory.finiteJSDistBase2`. -/
@[simp, grind =] theorem finiteJSDistBase2_self {ι : Type*} [Fintype ι]
    (p : Convexity.StdSimplex ℝ ι) : finiteJSDistBase2 p p = 0 := by simp [finiteJSDistBase2_def]

/-- Symmetry of `InformationTheory.finiteJSDistBase2`. -/
theorem finiteJSDistBase2_comm {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSDistBase2 p q = finiteJSDistBase2 q p := by
  rw [finiteJSDistBase2_def, finiteJSDBase2_comm, ← finiteJSDistBase2_def]

/-- **Triangle inequality for the base-2 Jensen–Shannon distance**. -/
theorem finiteJSDistBase2_triangle {ι : Type*} [Fintype ι] (p q r : Convexity.StdSimplex ℝ ι) :
    finiteJSDistBase2 p r ≤ finiteJSDistBase2 p q + finiteJSDistBase2 q r := by
  rw [finiteJSDistBase2_eq_div, finiteJSDistBase2_eq_div, finiteJSDistBase2_eq_div, ← add_div]
  exact div_le_div_of_nonneg_right (finiteJSDist_triangle p q r) (Real.sqrt_nonneg _)

/-- Definiteness of `InformationTheory.finiteJSDistBase2`. -/
@[simp, grind =] theorem finiteJSDistBase2_eq_zero_iff {ι : Type*} [Fintype ι]
    (p q : Convexity.StdSimplex ℝ ι) : finiteJSDistBase2 p q = 0 ↔ p = q := by
  rw [finiteJSDistBase2_def, Real.sqrt_eq_zero (finiteJSDBase2_nonneg p q),
    finiteJSDBase2_eq_zero_iff]

/-- Universal unit upper bound `finiteJSDistBase2 p q ≤ 1`. -/
theorem finiteJSDistBase2_le_one {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSDistBase2 p q ≤ 1 :=
  (Real.sqrt_le_sqrt (finiteJSDBase2_le_one p q)).trans_eq Real.sqrt_one

/-- `InformationTheory.finiteJSD` is conditionally negative definite on
`Convexity.StdSimplex ℝ ι`. -/
theorem isConditionallyNegDef_finiteJSD (ι : Type*) [Fintype ι] :
    TauCeti.IsConditionallyNegDef (fun p q : Convexity.StdSimplex ℝ ι ↦ finiteJSD p q) :=
  (TauCeti.isConditionallyNegDef_norm_sub_sq.comp jsdHilbertEmbed).congr
    fun p q ↦ norm_sq_jsdHilbertEmbed_sub p q

/-- **Conditional negative definiteness of finite Jensen–Shannon divergence**:
$\sum_{r, s} a_r a_s D_{\mathrm{JS}}(p_r, p_s) \le 0$ whenever $\sum_r a_r = 0$. -/
theorem finiteJSD_condNegDef {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : κ → Convexity.StdSimplex ℝ ι) (a : κ → ℝ) (ha : ∑ r : κ, a r = 0) :
    ∑ r : κ, ∑ s : κ, a r * a s * finiteJSD (p r) (p s) ≤ 0 :=
  (isConditionallyNegDef_finiteJSD ι).sum_nonpos p ha

/-- **Schoenberg fractional-power conditional negative definiteness**: for every exponent
$\beta \in (0, 2]$, $(p, q) \mapsto d_{\mathrm{JS}}(p, q)^\beta$ is conditionally negative
definite on $\Delta_\iota$. -/
theorem isConditionallyNegDef_finiteJSDist_rpow (ι : Type*) [Fintype ι] {β : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β ≤ 2) :
    TauCeti.IsConditionallyNegDef (fun p q : Convexity.StdSimplex ℝ ι ↦ finiteJSDist p q ^ β) :=
  ((TauCeti.isConditionallyNegDef_norm_sub_rpow hβ₀ hβ₂).comp jsdHilbertEmbed).congr
    fun p q ↦ by rw [← dist_eq_norm, dist_jsdHilbertEmbed]

/-- **Schoenberg positive-semidefinite fractional exponential kernel**: for $\beta \in (0, 2]$ and
$t \ge 0$, $(p, q) \mapsto \exp(-t\, d_{\mathrm{JS}}(p, q)^\beta)$ is positive semidefinite. -/
theorem posSemidef_exp_neg_mul_finiteJSDist_rpow (ι : Type*) [Fintype ι] {β t : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β ≤ 2) (ht : 0 ≤ t) :
    Matrix.PosSemidef
      (fun p q : Convexity.StdSimplex ℝ ι ↦ Real.exp (-(t * finiteJSDist p q ^ β))) :=
  (isConditionallyNegDef_finiteJSDist_rpow ι hβ₀ hβ₂).posSemidef_real_exp_of_nonneg ht

/-- Disjoint-support vertices on `Bool` attain
$D_{\mathrm{JS}}(\delta_{\mathrm{false}}, \delta_{\mathrm{true}}) = \log 2$. -/
theorem finiteJSD_single_bool_false_true :
    finiteJSD (Convexity.StdSimplex.single false) (Convexity.StdSimplex.single true) =
      Real.log 2 := by simp [finiteJSD_def]

/-- Disjoint-support vertices on `Bool` attain
$d_{\mathrm{JS}}(\delta_{\mathrm{false}}, \delta_{\mathrm{true}}) = \sqrt{\log 2}$. -/
theorem finiteJSDist_single_bool_false_true :
    finiteJSDist (Convexity.StdSimplex.single false) (Convexity.StdSimplex.single true) =
      √(Real.log 2) := by rw [finiteJSDist_def, finiteJSD_single_bool_false_true]

/-- Disjoint-support vertices on `Bool` attain $1$ bit of base-2 Jensen–Shannon divergence. -/
theorem finiteJSDBase2_single_bool_false_true :
    finiteJSDBase2 (Convexity.StdSimplex.single false) (Convexity.StdSimplex.single true) = 1 :=
  (finiteJSDBase2_eq_one_iff _ _).2 fun b ↦ by cases b <;> simp

/-- Disjoint-support vertices on `Bool` attain unit base-2 Jensen–Shannon distance. -/
theorem finiteJSDistBase2_single_bool_false_true :
    finiteJSDistBase2 (Convexity.StdSimplex.single false) (Convexity.StdSimplex.single true) = 1 :=
  by rw [finiteJSDistBase2_def, finiteJSDBase2_single_bool_false_true, Real.sqrt_one]

end HilbertEmbedding

end InformationTheory
