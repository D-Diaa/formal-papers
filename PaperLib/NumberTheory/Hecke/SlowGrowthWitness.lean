/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_3_1.SlowGrowth

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Complex.VerticalStrip.Basic

/-!
# Slow Growth Near Poles: Canonical Examples and Sharpness Counterexample

This module re-exports the vertical-strip polynomial growth, holomorphic uniformly Schwartz,
slow-growth-near-poles, and horizontal contour vanishing theory, and establishes:

1. An explicit meromorphic example `Complex.meromorphicStripWitnessFn`
   (`s ↦ (exp (2 * π * (s - 1 / 2)) + 1)⁻¹`) with infinitely many poles along `Re s = 1 / 2`
   inside `verticalStrip (-1) 2`, satisfying `Complex.IsSlowGrowthWitness` with the odd
   sequence `T k = k` and the two-sided horizontal vanishing conclusion against
   `s ↦ exp (s ^ 2)`.
2. Sharpness of the polynomial lower bound `c * |k|^γ ≤ |T_k|` via
   `Complex.exists_counterexample_without_lower_bound`: omitting only the polynomial lower bound
   on `|T_k|` allows an entire function `f`, a sequence `T_k = (3 / π) log log (|k| + 3)`, and
   `Φ(s) = exp (s ^ 2)` satisfying every other clause of `IsSlowGrowthWitness` while the
   horizontal norm integrals diverge to `+∞`.

## Main declarations

- `Complex.meromorphicStripWitnessFn`, `Complex.meromorphicStripWitnessFn_def`,
  `Complex.meromorphicOrderAt_meromorphicStripWitnessFn_neg`,
  `Complex.isSlowGrowthWitness_meromorphicStripWitnessFn`,
  `Complex.hasSlowGrowthNearPoles_meromorphicStripWitnessFn`,
  `Complex.tendsto_horizontalIntegral_meromorphicStripWitnessFn_exp_sq`.
- `Complex.exists_counterexample_without_lower_bound`.
-/

public section

open Complex.HadamardThreeLines Filter MeasureTheory Metric Set Topology
open scoped Asymptotics Interval Real

namespace Complex

private lemma abs_intCast_eq_natAbs_cast' (k : ℤ) : |(k : ℝ)| = (k.natAbs : ℝ) := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

private lemma eventually_natAbs_ge_cocompact' (N : ℕ) :
    ∀ᶠ k : ℤ in cocompact ℤ, N ≤ k.natAbs := by
  refine Filter.mem_cocompact.mpr
    ⟨(Finset.Icc (-(N : ℤ)) N : Set ℤ), (Finset.finite_toSet _).isCompact, fun k hk ↦ ?_⟩
  simp only [mem_compl_iff, Finset.coe_Icc, mem_Icc, not_and_or, not_le] at hk
  change N ≤ k.natAbs
  omega

private lemma tendsto_natAbs_cocompact' :
    Tendsto (fun k : ℤ ↦ (k.natAbs : ℝ)) (cocompact ℤ) atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  filter_upwards [eventually_natAbs_ge_cocompact' (Nat.ceil (max M 0))] with k hk
  have h1 : M ≤ (Nat.ceil (max M 0) : ℝ) := (le_max_left M 0).trans (Nat.le_ceil _)
  exact h1.trans (Nat.cast_le.mpr hk)

/-! ### 1. Explicit Meromorphic Function with Infinitely Many Poles -/

/-- Canonical meromorphic test function `s ↦ (exp (2 * π * (s - 1 / 2)) + 1)⁻¹`, having
infinitely many simple poles along the critical line `Re s = 1 / 2` at `1 / 2 + (n + 1 / 2) * I`
(`n : ℤ`). -/
@[expose] noncomputable def meromorphicStripWitnessFn (s : ℂ) : ℂ :=
  (Complex.exp ((2 * π : ℝ) * (s - 1 / 2)) + 1)⁻¹

/-- Unfolding lemma for `meromorphicStripWitnessFn`. -/
theorem meromorphicStripWitnessFn_def (s : ℂ) :
    meromorphicStripWitnessFn s = (Complex.exp ((2 * π : ℝ) * (s - 1 / 2)) + 1)⁻¹ :=
  rfl

/-- `meromorphicStripWitnessFn` has a genuine pole (`meromorphicOrderAt < 0`) at every point
`1 / 2 + (n + 1 / 2) * I` (`n : ℤ`), all of which lie inside `verticalStrip (-1) 2`. -/
theorem meromorphicOrderAt_meromorphicStripWitnessFn_neg (n : ℤ) :
    ((1 / 2 : ℝ) : ℂ) + ((n : ℝ) + 1 / 2 : ℝ) * I ∈ verticalStrip (-1) 2 ∧
      meromorphicOrderAt meromorphicStripWitnessFn
        (((1 / 2 : ℝ) : ℂ) + ((n : ℝ) + 1 / 2 : ℝ) * I) < 0 := by
  set z₀ : ℂ := ((1 / 2 : ℝ) : ℂ) + ((n : ℝ) + 1 / 2 : ℝ) * I
  set g : ℂ → ℂ := fun s ↦ Complex.exp ((2 * π : ℝ) * (s - 1 / 2)) + 1
  have hz₀_mem : z₀ ∈ verticalStrip (-1) 2 := by
    rw [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff]
    simp only [z₀, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_zero, add_zero]
    constructor <;> norm_num
  refine ⟨hz₀_mem, ?_⟩
  have hg_an : AnalyticAt ℂ g z₀ := by
    have hd : Differentiable ℂ g :=
      (((differentiable_id.sub_const (1 / 2 : ℂ)).const_mul _).cexp).add_const 1
    exact hd.analyticAt z₀
  have hmer : MeromorphicAt meromorphicStripWitnessFn z₀ := by
    change MeromorphicAt (fun s ↦ (g s)⁻¹) z₀
    exact hg_an.meromorphicAt.inv
  rw [← tendsto_cobounded_iff_meromorphicOrderAt_neg hmer, ← tendsto_norm_atTop_iff_cobounded]
  have hg0 : g z₀ = 0 := by
    dsimp only [g, z₀]
    have hexp_arg : ((2 * π : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) + ((n : ℝ) + 1 / 2 : ℝ) * I - 1 / 2) =
        ((n : ℂ) * (2 * π * I)) + π * I := by
      push_cast
      ring
    rw [hexp_arg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
      Complex.exp_pi_mul_I]
    ring
  have hg_ne_zero : ∀ᶠ z in 𝓝[≠] z₀, g z ≠ 0 := by
    rcases hg_an.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
    · exfalso
      have hev : g =ᶠ[𝓝 z₀] fun _ ↦ (0 : ℂ) := hzero
      have hderiv_zero : deriv g z₀ = 0 := by
        rw [hev.deriv_eq, deriv_const]
      have hderiv_val : deriv g z₀ =
          ((2 * π : ℝ) : ℂ) * Complex.exp ((2 * π : ℝ) * (z₀ - 1 / 2)) := by
        have h1 : HasDerivAt (fun s : ℂ ↦ ((2 * π : ℝ) : ℂ) * (s - 1 / 2))
            ((2 * π : ℝ) : ℂ) z₀ := by
          have hsub : HasDerivAt (fun s : ℂ ↦ s - 1 / 2) 1 z₀ := (hasDerivAt_id z₀).sub_const _
          simpa only [mul_one] using hsub.const_mul ((2 * π : ℝ) : ℂ)
        have h2 : HasDerivAt g
            (Complex.exp ((2 * π : ℝ) * (z₀ - 1 / 2)) * ((2 * π : ℝ) : ℂ)) z₀ :=
          (h1.cexp).add_const 1
        rw [h2.deriv, mul_comm]
      have hne0 : ((2 * π : ℝ) : ℂ) * Complex.exp ((2 * π : ℝ) * (z₀ - 1 / 2)) ≠ 0 :=
        mul_ne_zero (ofReal_ne_zero.mpr (by positivity)) (Complex.exp_ne_zero _)
      exact hne0 (hderiv_val.symm.trans hderiv_zero)
    · exact hne
  have htend0 : Tendsto (fun z ↦ ‖g z‖) (𝓝[≠] z₀) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Tendsto (fun z ↦ ‖g z‖) (𝓝 z₀) (𝓝 ‖g z₀‖) := hg_an.continuousAt.norm.tendsto
      rw [hg0, norm_zero] at hcont
      exact hcont.mono_left nhdsWithin_le_nhds
    · filter_upwards [hg_ne_zero] with z hz
      exact norm_pos_iff.mpr hz
  have hinv_top : Tendsto (fun z ↦ (‖g z‖)⁻¹) (𝓝[≠] z₀) atTop :=
    tendsto_inv_nhdsGT_zero.comp htend0
  simpa only [meromorphicStripWitnessFn, norm_inv] using hinv_top

/-- The meromorphic function `meromorphicStripWitnessFn` (with infinitely many poles along
`Re s = 1 / 2`) satisfies `IsSlowGrowthWitness` on `verticalStrip (-1) 2` with the odd integer
witness sequence `T k = k`. -/
theorem isSlowGrowthWitness_meromorphicStripWitnessFn :
    IsSlowGrowthWitness meromorphicStripWitnessFn (-1) 2 (fun k : ℤ ↦ (k : ℝ)) := by
  set g : ℂ → ℂ := fun s ↦ Complex.exp ((2 * π : ℝ) * (s - 1 / 2)) + 1
  have hg_diff : Differentiable ℂ g :=
    (((differentiable_id.sub_const (1 / 2 : ℂ)).const_mul _).cexp).add_const 1
  refine
    { hab := by norm_num
      meromorphicOn := fun z _ ↦ (hg_diff.analyticAt z).meromorphicAt.inv
      mono_nonneg := fun m n hmn ↦ by
        change |((m : ℤ) : ℝ)| ≤ |((n : ℤ) : ℝ)|
        rw [Int.cast_natCast, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m),
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
        exact Nat.cast_le.mpr hmn
      mono_nonpos := fun m n hmn ↦ by
        change |((-(m : ℤ) : ℤ) : ℝ)| ≤ |((-(n : ℤ) : ℤ) : ℝ)|
        rw [Int.cast_neg, Int.cast_neg, Int.cast_natCast, Int.cast_natCast, abs_neg, abs_neg,
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
        exact Nat.cast_le.mpr hmn
      tendsto_abs_atTop := by
        have heq : (fun k : ℤ ↦ |(k : ℝ)|) = fun k : ℤ ↦ (k.natAbs : ℝ) :=
          funext abs_intCast_eq_natAbs_cast'
        rw [heq]
        exact tendsto_natAbs_cocompact'
      exists_upper_isBigO := ⟨1, one_pos, by
        rw [Asymptotics.isBigO_iff]
        refine ⟨1, Eventually.of_forall fun k ↦ ?_⟩
        rw [Real.rpow_one, Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul,
          abs_intCast_eq_natAbs_cast']⟩
      exists_lower_bound := ⟨1, one_pos, 1, one_pos, Eventually.of_forall fun k ↦ by
        rw [Real.rpow_one, one_mul, abs_intCast_eq_natAbs_cast']⟩
      differentiableOn_horizontalStrip := fun k ↦ by
        refine ⟨1 / 4, by norm_num, fun z hz ↦ ?_⟩
        have hre_pos : 0 < (g z).re := by
          rw [mem_reProdIm] at hz
          have him_lt : |z.im - (k : ℝ)| < 1 / 4 := abs_lt.mpr ⟨by linarith [hz.2.1],
            by linarith [hz.2.2]⟩
          have hcos_pos : 0 < Real.cos (2 * π * z.im) := by
            have hshift : 2 * π * z.im = 2 * π * (z.im - k) + (k : ℝ) * (2 * π) := by ring
            rw [hshift, Real.cos_add_int_mul_two_pi]
            apply Real.cos_pos_of_mem_Ioo
            have hbound : |2 * π * (z.im - k)| < π / 2 := by
              rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
              nlinarith [Real.pi_pos]
            exact abs_lt.mp hbound
          have hgre :
              (g z).re = Real.exp (2 * π * (z.re - 1 / 2)) * Real.cos (2 * π * z.im) + 1 := by
            dsimp only [g]
            rw [add_re, Complex.exp_re, one_re]
            have hre_arg : (((2 * π : ℝ) : ℂ) * (z - 1 / 2)).re = 2 * π * (z.re - 1 / 2) := by
              simp [mul_re]
            have him_arg : (((2 * π : ℝ) : ℂ) * (z - 1 / 2)).im = 2 * π * z.im := by
              simp [mul_im]
            rw [hre_arg, him_arg]
          rw [hgre]
          have hexp_pos : 0 < Real.exp (2 * π * (z.re - 1 / 2)) := Real.exp_pos _
          nlinarith
        have hne : g z ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hre_pos; linarith
        exact (hg_diff.differentiableAt.inv hne).differentiableWithinAt
      exists_horizontal_bound := by
        refine ⟨1, one_pos, 1, one_pos, fun k hk σ _ ↦ ?_⟩
        have hval : g ((σ : ℂ) + (k : ℝ) * I) = (Real.exp (2 * π * (σ - 1 / 2)) + 1 : ℝ) := by
          dsimp only [g]
          have harg : ((2 * π : ℝ) : ℂ) * (((σ : ℂ) + (k : ℝ) * I) - 1 / 2) =
              ((2 * π * (σ - 1 / 2) : ℝ) : ℂ) + (k : ℂ) * (2 * π * I) := by
            push_cast
            ring
          rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
            ← Complex.ofReal_exp]
          push_cast
          rfl
        have hge1 : (1 : ℝ) ≤ Real.exp (2 * π * (σ - 1 / 2)) + 1 := by
          linarith [Real.exp_pos (2 * π * (σ - 1 / 2))]
        have hk1 : (1 : ℝ) ≤ (k.natAbs : ℝ) := Nat.one_le_cast.mpr (Int.natAbs_pos.mpr hk)
        calc
          ‖meromorphicStripWitnessFn ((σ : ℂ) + (k : ℝ) * I)‖
              = ‖g ((σ : ℂ) + (k : ℝ) * I)‖⁻¹ := by simp [meromorphicStripWitnessFn, g]
          _ = (Real.exp (2 * π * (σ - 1 / 2)) + 1)⁻¹ := by
              rw [hval, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          _ ≤ 1 := inv_le_one_of_one_le₀ hge1
          _ ≤ 1 * (k.natAbs : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one, one_mul]; exact hk1
      exists_vertical_lines := by
        refine ⟨1 / 2, 1, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
        · have hlow : ∀ t : ℝ, 1 - Real.exp (-2 * π) ≤
              ‖g (((-1 + 1 / 2 : ℝ) : ℂ) + t * I)‖ := fun t ↦ by
            have hnorm_e :
                ‖Complex.exp ((2 * π : ℝ) * ((((-1 + 1 / 2 : ℝ) : ℂ) + t * I) - 1 / 2))‖ =
                  Real.exp (-2 * π) := by
              rw [Complex.norm_exp]
              congr 1
              simp only [mul_re, ofReal_re, add_re, sub_re, one_div, inv_re, re_ofNat, normSq_ofNat,
                I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero, zero_mul]
              ring
            have htri := norm_sub_norm_le (1 : ℂ)
              (-Complex.exp ((2 * π : ℝ) * ((((-1 + 1 / 2 : ℝ) : ℂ) + t * I) - 1 / 2)))
            rw [sub_neg_eq_add, norm_one, norm_neg, hnorm_e, add_comm] at htri
            exact htri
          have hpos : 0 < 1 - Real.exp (-2 * π) := by
            have : Real.exp (-2 * π) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith [Real.pi_pos])
            rw [Real.exp_zero] at this
            linarith
          have hne : ∀ t : ℝ, g (((-1 + 1 / 2 : ℝ) : ℂ) + t * I) ≠ 0 := fun t h0 ↦ by
            have := hlow t
            rw [h0, norm_zero] at this
            linarith
          have hline : Continuous (fun t : ℝ ↦ (((-1 + 1 / 2 : ℝ) : ℂ) + t * I)) :=
            continuous_const.add (continuous_ofReal.mul continuous_const)
          refine HasPolynomialGrowthOnLine.of_bounded
            ((hg_diff.continuous.comp hline).inv₀ hne) (inv_pos.mpr hpos) fun t ↦ ?_
          change ‖(g (((-1 + 1 / 2 : ℝ) : ℂ) + t * I))⁻¹‖ ≤ _
          rw [norm_inv]
          exact inv_anti₀ hpos (hlow t)
        · have hlow : ∀ t : ℝ, Real.exp π - 1 ≤ ‖g (((2 - 1 : ℝ) : ℂ) + t * I)‖ := fun t ↦ by
            have hnorm_e : ‖Complex.exp ((2 * π : ℝ) * ((((2 - 1 : ℝ) : ℂ) + t * I) - 1 / 2))‖ =
                Real.exp π := by
              rw [Complex.norm_exp]
              congr 1
              simp only [mul_re, ofReal_re, add_re, sub_re, one_div, inv_re, re_ofNat, normSq_ofNat,
                I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero, zero_mul]
              ring
            have htri := norm_sub_norm_le
              (Complex.exp ((2 * π : ℝ) * ((((2 - 1 : ℝ) : ℂ) + t * I) - 1 / 2))) (-1 : ℂ)
            rw [sub_neg_eq_add, norm_neg, norm_one, hnorm_e] at htri
            exact htri
          have hpos : 0 < Real.exp π - 1 := by
            have : Real.exp 0 < Real.exp π := Real.exp_lt_exp.mpr Real.pi_pos
            rw [Real.exp_zero] at this
            linarith
          have hne : ∀ t : ℝ, g (((2 - 1 : ℝ) : ℂ) + t * I) ≠ 0 := fun t h0 ↦ by
            have := hlow t
            rw [h0, norm_zero] at this
            linarith
          have hline : Continuous (fun t : ℝ ↦ (((2 - 1 : ℝ) : ℂ) + t * I)) :=
            continuous_const.add (continuous_ofReal.mul continuous_const)
          refine HasPolynomialGrowthOnLine.of_bounded
            ((hg_diff.continuous.comp hline).inv₀ hne) (inv_pos.mpr hpos) fun t ↦ ?_
          change ‖(g (((2 - 1 : ℝ) : ℂ) + t * I))⁻¹‖ ≤ _
          rw [norm_inv]
          exact inv_anti₀ hpos (hlow t) }

/-- `meromorphicStripWitnessFn` has slow growth near its poles on `verticalStrip (-1) 2`. -/
theorem hasSlowGrowthNearPoles_meromorphicStripWitnessFn :
    HasSlowGrowthNearPoles meromorphicStripWitnessFn (-1) 2 :=
  isSlowGrowthWitness_meromorphicStripWitnessFn.hasSlowGrowthNearPoles

/-- The horizontal integrals of `meromorphicStripWitnessFn * exp (s ^ 2)` along `± i k` over
`[-1, 2]` vanish as `|k| → ∞`. -/
theorem tendsto_horizontalIntegral_meromorphicStripWitnessFn_exp_sq :
    Tendsto
        (fun k : ℤ ↦
          ∫ σ in (-1 : ℝ)..2,
            ‖meromorphicStripWitnessFn (σ - (k : ℝ) * I) *
              Complex.exp ((σ - (k : ℝ) * I) ^ 2)‖)
        (cocompact ℤ) (𝓝 0) ∧
      Tendsto
        (fun k : ℤ ↦
          ∫ σ in (-1 : ℝ)..2,
            ‖meromorphicStripWitnessFn (σ + (k : ℝ) * I) *
              Complex.exp ((σ + (k : ℝ) * I) ^ 2)‖)
        (cocompact ℤ) (𝓝 0) :=
  isSlowGrowthWitness_meromorphicStripWitnessFn.tendsto_horizontalIntegral_norm_mul_pm_zero_of_odd
    (fun k ↦ by simp) one_pos (isUniformSchwartzOnStrip_exp_sq (-1 - 1) (2 + 1))

/-! ### 2. Sharpness Counterexample: Necessity of the Polynomial Lower Bound on `|T_k|` -/

/-- Sharpness of the polynomial lower bound `c * |k|^γ ≤ |T_k|`: without a polynomial lower
bound on `|T_k|`, there exist a meromorphic function `f` on `verticalStrip 0 6`, a sequence
`T : ℤ → ℝ` satisfying every remaining slow-growth condition on `verticalStrip 0 6` (monotonicity
of `|T_{±k}|`, `|T_k| → +∞`, `∃ α > 0, T_k = O(|k|^α)`, holomorphy on horizontal strips,
`∃ β > 0, ∃ A > 0, ‖f (σ + i T_k)‖ ≤ A * |k|^β` for `k ≠ 0`, and `∃ 0 < ε₁ < ε₂ < 3` with
continuous polynomial growth on `ε₁ + i ℝ` and `(6 - ε₂) + i ℝ`), and a uniformly Schwartz
function `Φ` on `verticalStrip (-1) 7` whose horizontal integrals
`∫ σ in (0 : ℝ)..6, ‖f (σ + T k * I) * Φ (σ + T k * I)‖` diverge to `+∞` as `|k| → ∞`. -/
theorem exists_counterexample_without_lower_bound :
    ∃ (f Φ : ℂ → ℂ) (T : ℤ → ℝ),
      MeromorphicOn f (verticalStrip 0 6) ∧
      Monotone (fun k : ℕ ↦ |T k|) ∧
      Monotone (fun k : ℕ ↦ |T (-(k : ℤ))|) ∧
      Tendsto (fun k : ℤ ↦ |T k|) (cocompact ℤ) atTop ∧
      (∃ α : ℝ, 0 < α ∧ T =O[cocompact ℤ] (fun k : ℤ ↦ (k.natAbs : ℝ) ^ α)) ∧
      (∀ k : ℤ, ∃ δ : ℝ, 0 < δ ∧
        DifferentiableOn ℂ f (Ioo 0 6 ×ℂ Ioo (T k - δ) (T k + δ))) ∧
      (∃ β : ℝ, 0 < β ∧ ∃ A : ℝ, 0 < A ∧
        ∀ k : ℤ, k ≠ 0 → ∀ σ : ℝ, σ ∈ Ioo (0 : ℝ) 6 →
          ‖f ((σ : ℂ) + T k * I)‖ ≤ A * (k.natAbs : ℝ) ^ β) ∧
      (∃ ε₁ ε₂ : ℝ, 0 < ε₁ ∧ ε₁ < ε₂ ∧ ε₂ < (6 - 0) / 2 ∧
        HasPolynomialGrowthOnLine f (0 + ε₁) ∧ HasPolynomialGrowthOnLine f (6 - ε₂)) ∧
      IsUniformSchwartzOnStrip Φ (0 - 1) (6 + 1) ∧
      Tendsto (fun k : ℤ ↦ ∫ σ in (0 : ℝ)..6, ‖f (σ + T k * I) * Φ (σ + T k * I)‖)
        (cocompact ℤ) atTop := by
  set f : ℂ → ℂ := fun s ↦ Complex.exp (Complex.cos (((π / 3 : ℝ) : ℂ) * (s - 5 / 2)))
  set Φ : ℂ → ℂ := fun s ↦ Complex.exp (s ^ 2)
  set T : ℤ → ℝ := fun k ↦ (3 / π) * Real.log (Real.log ((k.natAbs : ℝ) + 3))
  have hf_diff : Differentiable ℂ f :=
    (((differentiable_id.sub_const (5 / 2 : ℂ)).const_mul _).ccos).cexp
  have hlog3_gt1 : ∀ k : ℤ, 1 < Real.log ((k.natAbs : ℝ) + 3) := fun k ↦ by
    have hlt : Real.exp 1 < (k.natAbs : ℝ) + 3 := by
      have hnn : (0 : ℝ) ≤ (k.natAbs : ℝ) := Nat.cast_nonneg _
      linarith [Real.exp_one_lt_three]
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    exact hlt
  have hT_pos : ∀ k : ℤ, 0 < T k := fun k ↦ by
    dsimp only [T]
    exact mul_pos (div_pos (by norm_num) Real.pi_pos) (Real.log_pos (hlog3_gt1 k))
  have hT_abs : ∀ k : ℤ, |T k| = T k := fun k ↦ abs_of_pos (hT_pos k)
  have hre_cos : ∀ σ t : ℝ,
      (Complex.cos (((π / 3 : ℝ) : ℂ) * (((σ : ℂ) + t * I) - 5 / 2))).re =
        Real.cos (π / 3 * (σ - 5 / 2)) * Real.cosh (π / 3 * t) := fun σ t ↦ by
    have harg : ((π / 3 : ℝ) : ℂ) * (((σ : ℂ) + t * I) - 5 / 2) =
        ((π / 3 * (σ - 5 / 2) : ℝ) : ℂ) + ((π / 3 * t : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [harg, Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_sinh]
    simp only [sub_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, I_re, I_im, mul_one,
      zero_mul, sub_self]
  have hnorm_f : ∀ σ t : ℝ,
      ‖f ((σ : ℂ) + t * I)‖ =
        Real.exp (Real.cos (π / 3 * (σ - 5 / 2)) * Real.cosh (π / 3 * t)) := fun σ t ↦ by
    dsimp only [f]
    rw [Complex.norm_exp, hre_cos]
  have hcosh_T : ∀ k : ℤ,
      Real.log ((k.natAbs : ℝ) + 3) / 2 ≤ Real.cosh (π / 3 * T k) ∧
        Real.cosh (π / 3 * T k) ≤ (Real.log ((k.natAbs : ℝ) + 3) + 1) / 2 := fun k ↦ by
    have harg : π / 3 * T k = Real.log (Real.log ((k.natAbs : ℝ) + 3)) := by
      dsimp only [T]
      field_simp [Real.pi_pos.ne']
    have hl_pos : 0 < Real.log ((k.natAbs : ℝ) + 3) := lt_trans zero_lt_one (hlog3_gt1 k)
    rw [harg, Real.cosh_eq, Real.exp_log hl_pos, Real.exp_neg, Real.exp_log hl_pos]
    have hinv_pos : 0 < (Real.log ((k.natAbs : ℝ) + 3))⁻¹ := inv_pos.mpr hl_pos
    have hinv_le1 : (Real.log ((k.natAbs : ℝ) + 3))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (hlog3_gt1 k).le
    constructor <;> linarith
  refine ⟨f, Φ, T, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun z _ ↦ (hf_diff.analyticAt z).meromorphicAt
  · intro m n hmn
    change |T (m : ℤ)| ≤ |T (n : ℤ)|
    rw [hT_abs, hT_abs]
    dsimp only [T]
    simp only [Int.natAbs_natCast]
    have hlogm : 0 < Real.log ((m : ℝ) + 3) := by
      have : 1 < Real.log (((m : ℤ).natAbs : ℝ) + 3) := hlog3_gt1 m
      simpa only [Int.natAbs_natCast] using lt_trans zero_lt_one this
    gcongr
  · intro m n hmn
    change |T (-(m : ℤ))| ≤ |T (-(n : ℤ))|
    rw [hT_abs, hT_abs]
    dsimp only [T]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    have hlogm : 0 < Real.log ((m : ℝ) + 3) := by
      have : 1 < Real.log (((m : ℤ).natAbs : ℝ) + 3) := hlog3_gt1 m
      simpa only [Int.natAbs_natCast] using lt_trans zero_lt_one this
    gcongr
  · have heq : (fun k : ℤ ↦ |T k|) = T := funext hT_abs
    rw [heq]
    have h1 : Tendsto (fun k : ℤ ↦ (k.natAbs : ℝ) + 3) (cocompact ℤ) atTop :=
      tendsto_atTop_add_const_right _ 3 tendsto_natAbs_cocompact'
    have h2 : Tendsto (fun k : ℤ ↦ Real.log ((k.natAbs : ℝ) + 3)) (cocompact ℤ) atTop :=
      Real.tendsto_log_atTop.comp h1
    have h3 : Tendsto (fun k : ℤ ↦ Real.log (Real.log ((k.natAbs : ℝ) + 3)))
        (cocompact ℤ) atTop := Real.tendsto_log_atTop.comp h2
    exact h3.const_mul_atTop (div_pos (by norm_num) Real.pi_pos)
  · refine ⟨1, one_pos, ?_⟩
    rw [Asymptotics.isBigO_iff]
    refine ⟨12 / π, ?_⟩
    filter_upwards [eventually_natAbs_ge_cocompact' 1] with k hk
    rw [Real.norm_eq_abs, hT_abs, Real.rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hk1 : (1 : ℝ) ≤ (k.natAbs : ℝ) := Nat.one_le_cast.mpr hk
    have hll : Real.log (Real.log ((k.natAbs : ℝ) + 3)) ≤ (k.natAbs : ℝ) + 3 := by
      have h1 : Real.log (Real.log ((k.natAbs : ℝ) + 3)) ≤ Real.log ((k.natAbs : ℝ) + 3) - 1 :=
        Real.log_le_sub_one_of_pos (lt_trans zero_lt_one (hlog3_gt1 k))
      have h2 : Real.log ((k.natAbs : ℝ) + 3) ≤ (k.natAbs : ℝ) + 3 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      linarith
    have hadd : (k.natAbs : ℝ) + 3 ≤ 4 * (k.natAbs : ℝ) := by linarith
    dsimp only [T]
    have hpi : 0 < 3 / π := div_pos (by norm_num) Real.pi_pos
    calc
      3 / π * Real.log (Real.log ((k.natAbs : ℝ) + 3))
          ≤ 3 / π * (4 * (k.natAbs : ℝ)) := mul_le_mul_of_nonneg_left (hll.trans hadd) hpi.le
      _ = 12 / π * (k.natAbs : ℝ) := by ring
  · exact fun k ↦ ⟨1, one_pos, hf_diff.differentiableOn⟩
  · refine ⟨1, one_pos, 4 * Real.exp (1 / 2), by positivity, fun k hk σ _ ↦ ?_⟩
    have hk1 : (1 : ℝ) ≤ (k.natAbs : ℝ) := Nat.one_le_cast.mpr (Int.natAbs_pos.mpr hk)
    have hcosh_nn : 0 ≤ Real.cosh (π / 3 * T k) := (Real.cosh_pos _).le
    have hcos_le1 : Real.cos (π / 3 * (σ - 5 / 2)) ≤ 1 := Real.cos_le_one _
    have hprod_le :
        Real.cos (π / 3 * (σ - 5 / 2)) * Real.cosh (π / 3 * T k) ≤
          (Real.log ((k.natAbs : ℝ) + 3) + 1) / 2 :=
      calc
        Real.cos (π / 3 * (σ - 5 / 2)) * Real.cosh (π / 3 * T k)
            ≤ 1 * Real.cosh (π / 3 * T k) := mul_le_mul_of_nonneg_right hcos_le1 hcosh_nn
        _ = Real.cosh (π / 3 * T k) := one_mul _
        _ ≤ (Real.log ((k.natAbs : ℝ) + 3) + 1) / 2 := (hcosh_T k).2
    have hhalf_le : (Real.log ((k.natAbs : ℝ) + 3) + 1) / 2 ≤
        Real.log ((k.natAbs : ℝ) + 3) + 1 / 2 := by
      have : 0 ≤ Real.log ((k.natAbs : ℝ) + 3) := (lt_trans zero_lt_one (hlog3_gt1 k)).le
      linarith
    rw [hnorm_f, Real.rpow_one]
    calc
      Real.exp (Real.cos (π / 3 * (σ - 5 / 2)) * Real.cosh (π / 3 * T k))
          ≤ Real.exp (Real.log ((k.natAbs : ℝ) + 3) + 1 / 2) :=
        Real.exp_le_exp.mpr (hprod_le.trans hhalf_le)
      _ = Real.exp (Real.log ((k.natAbs : ℝ) + 3)) * Real.exp (1 / 2) := Real.exp_add _ _
      _ = ((k.natAbs : ℝ) + 3) * Real.exp (1 / 2) := by rw [Real.exp_log (by positivity)]
      _ ≤ (4 * (k.natAbs : ℝ)) * Real.exp (1 / 2) := by gcongr; linarith
      _ = 4 * Real.exp (1 / 2) * (k.natAbs : ℝ) := by ring
  · refine ⟨1, 2, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · have hline : Continuous (fun t : ℝ ↦ (((0 + 1 : ℝ) : ℂ) + t * I)) :=
        continuous_const.add (continuous_ofReal.mul continuous_const)
      refine HasPolynomialGrowthOnLine.of_bounded (hf_diff.continuous.comp hline) one_pos fun t ↦ ?_
      rw [hnorm_f]
      have hcos0 : Real.cos (π / 3 * (0 + 1 - 5 / 2)) = 0 := by
        have : π / 3 * (0 + 1 - 5 / 2) = -(π / 2) := by ring
        rw [this, Real.cos_neg, Real.cos_pi_div_two]
      rw [hcos0, zero_mul, Real.exp_zero]
    · have hline : Continuous (fun t : ℝ ↦ (((6 - 2 : ℝ) : ℂ) + t * I)) :=
        continuous_const.add (continuous_ofReal.mul continuous_const)
      refine HasPolynomialGrowthOnLine.of_bounded (hf_diff.continuous.comp hline) one_pos fun t ↦ ?_
      rw [hnorm_f]
      have hcos0 : Real.cos (π / 3 * (6 - 2 - 5 / 2)) = 0 := by
        have : π / 3 * (6 - 2 - 5 / 2) = π / 2 := by ring
        rw [this, Real.cos_pi_div_two]
      rw [hcos0, zero_mul, Real.exp_zero]
  · exact isUniformSchwartzOnStrip_exp_sq (0 - 1) (6 + 1)
  · have hTsq_small :
        ∀ᶠ k : ℤ in cocompact ℤ, (T k) ^ 2 ≤ Real.log ((k.natAbs : ℝ) + 3) / 8 := by
      have hlog_littleO : (fun y : ℝ ↦ (Real.log y) ^ 2) =o[atTop] (fun y : ℝ ↦ y) := by
        have h1 : (fun y : ℝ ↦ Real.log y) =o[atTop] (fun y : ℝ ↦ y ^ (1 / 2 : ℝ)) :=
          isLittleO_log_rpow_atTop (by norm_num)
        have h2 := h1.mul h1
        refine h2.congr' (Eventually.of_forall fun y ↦ by ring) ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        rw [← Real.rpow_add hy]
        norm_num
      have hev_y := hlog_littleO.bound (show (0 : ℝ) < π ^ 2 / 72 by positivity)
      have hy_top : Tendsto (fun k : ℤ ↦ Real.log ((k.natAbs : ℝ) + 3)) (cocompact ℤ) atTop :=
        Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 3 tendsto_natAbs_cocompact')
      filter_upwards [hy_top.eventually hev_y] with k hk
      have hyl_pos : 0 < Real.log ((k.natAbs : ℝ) + 3) := lt_trans zero_lt_one (hlog3_gt1 k)
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hyl_pos.le] at hk
      dsimp only [T]
      rw [mul_pow, div_pow]
      have hpi2 : 0 < π ^ 2 := pow_pos Real.pi_pos 2
      have hsq3 : (3 : ℝ) ^ 2 = 9 := by norm_num
      rw [hsq3]
      calc
        9 / π ^ 2 * Real.log (Real.log ((k.natAbs : ℝ) + 3)) ^ 2
            ≤ 9 / π ^ 2 * (π ^ 2 / 72 * Real.log ((k.natAbs : ℝ) + 3)) :=
          mul_le_mul_of_nonneg_left hk (by positivity)
        _ = Real.log ((k.natAbs : ℝ) + 3) / 8 := by field_simp [hpi2.ne']; ring
    have hlower :
        ∀ᶠ k : ℤ in cocompact ℤ,
          Real.exp (Real.log ((k.natAbs : ℝ) + 3) / 8) ≤
            ∫ σ in (0 : ℝ)..6, ‖f (σ + T k * I) * Φ (σ + T k * I)‖ := by
      filter_upwards [hTsq_small] with k hkT
      have hpt : ∀ σ ∈ Icc (2 : ℝ) 3,
          Real.exp (Real.log ((k.natAbs : ℝ) + 3) / 8) ≤
            ‖f (σ + T k * I) * Φ (σ + T k * I)‖ := fun σ hσ ↦ by
        have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (π / 3 * (σ - 5 / 2)) := by
          have habs : |π / 3 * (σ - 5 / 2)| ≤ π / 6 := by
            rw [abs_mul, abs_of_pos (div_pos Real.pi_pos (by norm_num))]
            have hσabs : |σ - 5 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
            nlinarith [Real.pi_pos]
          have hcos_eq : Real.cos (π / 3 * (σ - 5 / 2)) = Real.cos |π / 3 * (σ - 5 / 2)| :=
            (Real.cos_abs _).symm
          rw [hcos_eq]
          have hanti : Real.cos (π / 3) ≤ Real.cos |π / 3 * (σ - 5 / 2)| :=
            Real.strictAntiOn_cos.antitoneOn
              ⟨abs_nonneg _, habs.trans (by linarith [Real.pi_pos])⟩
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              (habs.trans (by linarith [Real.pi_pos]))
          rw [Real.cos_pi_div_three] at hanti
          exact hanti
        have hnorm_Φ : ‖Φ ((σ : ℂ) + T k * I)‖ = Real.exp (σ ^ 2 - (T k) ^ 2) := by
          dsimp only [Φ]
          rw [Complex.norm_exp]
          congr 1
          simp [sq, mul_re]
        rw [norm_mul, hnorm_f, hnorm_Φ, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hcosh_ge : Real.log ((k.natAbs : ℝ) + 3) / 2 ≤ Real.cosh (π / 3 * T k) :=
          (hcosh_T k).1
        have hcosh_nn : 0 ≤ Real.cosh (π / 3 * T k) := (Real.cosh_pos _).le
        have h1 : Real.log ((k.natAbs : ℝ) + 3) / 4 ≤
            Real.cos (π / 3 * (σ - 5 / 2)) * Real.cosh (π / 3 * T k) := by
          calc
            Real.log ((k.natAbs : ℝ) + 3) / 4 = 1 / 2 * (Real.log ((k.natAbs : ℝ) + 3) / 2) := by
              ring
            _ ≤ 1 / 2 * Real.cosh (π / 3 * T k) := by linarith
            _ ≤ Real.cos (π / 3 * (σ - 5 / 2)) * Real.cosh (π / 3 * T k) :=
              mul_le_mul_of_nonneg_right hcos_ge hcosh_nn
        nlinarith [sq_nonneg σ]
      have hcont_g : Continuous (fun σ : ℝ ↦ ‖f (σ + T k * I) * Φ (σ + T k * I)‖) := by
        have hline : Continuous (fun σ : ℝ ↦ (σ : ℂ) + T k * I) :=
          continuous_ofReal.add continuous_const
        have hΦc : Continuous Φ := Complex.continuous_exp.comp (continuous_pow 2)
        exact ((hf_diff.continuous.comp hline).mul (hΦc.comp hline)).norm
      have hint06 : IntervalIntegrable (fun σ : ℝ ↦ ‖f (σ + T k * I) * Φ (σ + T k * I)‖)
          volume 0 6 := hcont_g.intervalIntegrable 0 6
      have hint23 : IntervalIntegrable (fun σ : ℝ ↦ ‖f (σ + T k * I) * Φ (σ + T k * I)‖)
          volume 2 3 := hcont_g.intervalIntegrable 2 3
      have h23_le_06 :
          ∫ σ in (2 : ℝ)..3, ‖f (σ + T k * I) * Φ (σ + T k * I)‖ ≤
            ∫ σ in (0 : ℝ)..6, ‖f (σ + T k * I) * Φ (σ + T k * I)‖ := by
        rw [intervalIntegral.integral_of_le (by norm_num : (2 : ℝ) ≤ 3),
          intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 6)]
        refine MeasureTheory.setIntegral_mono_set
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hint06)
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall (Ioc_subset_Ioc (by norm_num) (by norm_num)))
      have hconst_le_23 :
          Real.exp (Real.log ((k.natAbs : ℝ) + 3) / 8) ≤
            ∫ σ in (2 : ℝ)..3, ‖f (σ + T k * I) * Φ (σ + T k * I)‖ := by
        have h1 :
            ∫ _ in (2 : ℝ)..3, Real.exp (Real.log ((k.natAbs : ℝ) + 3) / 8) ≤
              ∫ σ in (2 : ℝ)..3, ‖f (σ + T k * I) * Φ (σ + T k * I)‖ :=
          intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hint23 hpt
        simpa only [intervalIntegral.integral_const, smul_eq_mul,
          show (3 : ℝ) - 2 = 1 by norm_num, one_mul] using h1
      exact hconst_le_23.trans h23_le_06
    have hdiv : Tendsto (fun k : ℤ ↦ Real.exp (Real.log ((k.natAbs : ℝ) + 3) / 8))
        (cocompact ℤ) atTop := by
      have h1 : Tendsto (fun k : ℤ ↦ Real.log ((k.natAbs : ℝ) + 3)) (cocompact ℤ) atTop :=
        Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 3 tendsto_natAbs_cocompact')
      have h2 : Tendsto (fun k : ℤ ↦ Real.log ((k.natAbs : ℝ) + 3) / 8) (cocompact ℤ) atTop :=
        h1.atTop_div_const (by norm_num)
      exact Real.tendsto_exp_atTop.comp h2
    exact tendsto_atTop_mono' _ hlower hdiv

end Complex
