module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.MeasureTheory.Function.L1Space.Dual
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Bounded Distributional Divergence, Plateau Limits, and 1D Lipschitz Regularity

This module develops four analytic bridges between smooth test-function pairings, `L¹`–`L^∞`
duality, one-dimensional `W^{1,∞}` Lipschitz representatives, and continuity transfer across
measurable weights:

1. **Smooth plateau test functions and endpoint integration-by-parts limits on `(a, b)`**:
   for `0 < ε` with `2 * ε < b - a`, `TauCeti.Distribution.intervalPlateauTest` constructs a smooth
   compactly supported test function `φ_ε ∈ 𝓓((a, b), ℝ)` valued in `[0, 1]`, equal to `1` on
   `[a + ε, b - ε]`, and supported in `[a + ε / 2, b - ε / 2]`, with disjoint left-rise and
   right-fall derivative supports. As `ε → 0⁺`, pairing `φ_ε'` with any `m` continuous on `[a, b]`
   converges to `m a - m b` (`TauCeti.Distribution.tendsto_setIntegral_deriv_plateau_mul`), and
   pairing `φ_ε` with any `F ∈ L¹((a, b))` converges to `∫ t in Ioo a b, F t`
   (`TauCeti.Distribution.tendsto_setIntegral_plateau_mul`). Consequently, any distributional
   primitive identity yields `m b - m a = ∫ t in Ioo a b, F t`
   (`TauCeti.Distribution.sub_eq_setIntegral_of_testFunction_pairing`).
2. **`L¹`–`L^∞` duality for bounded distributional divergence**:
   on an open set `Ω` of finite Lebesgue measure in a finite-dimensional real inner product space,
   `TauCeti.Distribution.HasLInftyWeakDivOn Ω g r` states that `g` is locally integrable on `Ω` and
   `∫ x in Ω, ⟪g x, ∇ φ x⟫_ℝ = - ∫ x in Ω, r x * φ x` for all `φ ∈ 𝓓(Ω, ℝ)`. Uniqueness holds in
   `Lp ℝ ∞ (volume.restrict Ω)` (`TauCeti.Distribution.HasLInftyWeakDivOn.unique`), and any `L¹`
   test-function bound `|∫_Ω ⟪g, ∇ φ⟫| ≤ C ∫_Ω |φ|` produces a unique `r ∈ L^∞(Ω)` with `‖r‖ ≤ C`
   via Hahn–Banach and `MeasureTheory.Lp.dualOneEquiv`
   (`TauCeti.Distribution.exists_hasLInftyWeakDivOn_of_abs_integral_inner_gradient_le`,
   `TauCeti.Distribution.exists_linfty_pairing_of_abs_integral_inner_gradient_le`).
3. **One-dimensional `W^{1,∞}` Lipschitz representative theorem on `(a, b)`**:
   any locally integrable `h : ℝ → ℝ` on `(a, b)` satisfying `|∫_a^b h θ'| ≤ C ∫_a^b |θ|` admits
   `r ∈ L^∞((a, b))` with `‖r‖ ≤ C` and a `C`-Lipschitz representative `h̃` on `[a, b]` agreeing
   a.e. with `h` on `(a, b)` and satisfying `h̃ y₂ - h̃ y₁ = - ∫ s in y₁..y₂, r s`
   (`TauCeti.Distribution.exists_lipschitzOnWith_ae_eq_of_abs_integral_mul_deriv_le`). When `h` is
   continuous on `(a, b)`, `h` itself is `C`-Lipschitz on `(a, b)`
   (`TauCeti.Distribution.lipschitzOnWith_of_continuousOn_of_abs_integral_mul_deriv_le`).
4. **Continuity transfer from bounded measurable set integrals to bounded continuous weights**:
   uniform simple-function approximation transfers continuity in `t ∈ I` of `t ↦ ∫_A u(x, t) dx`
   over measurable subsets `A ⊆ Ω` to `t ↦ ∫_Ω u(x, t) ψ(x) dx` for any bounded continuous weight
   `ψ` on bounded measurable `Ω`
   (`TauCeti.Distribution.continuousOn_setIntegral_mul_of_continuousOn_measurableSet`).
5. **Non-vacuity and sharpness witnesses**:
   the identity field `g(x) = x` on `(0, 1)` has `L^∞` weak divergence `1`
   (`TauCeti.Distribution.hasLInftyWeakDivOn_id_Ioo_zero_one`), whereas the Heaviside step function
   on `(-1, 1)` satisfies no `L¹`-bounded distributional derivative estimate
   (`TauCeti.Distribution.not_exists_abs_integral_heaviside_mul_deriv_le`), separating `BV` from
   `W^{1,∞}`.

## Main declarations

* `TauCeti.Distribution.intervalPlateauFun`, `TauCeti.Distribution.intervalPlateauTest`
* `TauCeti.Distribution.intervalPlateauTest_nonneg`,
  `TauCeti.Distribution.intervalPlateauTest_le_one`,
  `TauCeti.Distribution.intervalPlateauTest_eq_one_of_mem_Icc`,
  `TauCeti.Distribution.tsupport_intervalPlateauTest_subset`,
  `TauCeti.Distribution.deriv_intervalPlateauTest_eq`
* `TauCeti.Distribution.tendsto_setIntegral_deriv_plateau_mul`,
  `TauCeti.Distribution.tendsto_setIntegral_plateau_mul`,
  `TauCeti.Distribution.sub_eq_setIntegral_of_testFunction_pairing`,
  `TauCeti.Distribution.sub_eq_intervalIntegral_of_testFunction_pairing`
* `TauCeti.Distribution.HasLInftyWeakDivOn`,
  `TauCeti.Distribution.hasLInftyWeakDivOn_def`,
  `TauCeti.Distribution.hasLInftyWeakDivOn_iff`,
  `TauCeti.Distribution.HasLInftyWeakDivOn.unique`,
  `TauCeti.Distribution.exists_linfty_pairing_of_abs_integral_inner_gradient_le`,
  `TauCeti.Distribution.exists_hasLInftyWeakDivOn_of_abs_integral_inner_gradient_le`
* `TauCeti.Distribution.exists_lipschitzOnWith_ae_eq_of_abs_integral_mul_deriv_le`,
  `TauCeti.Distribution.eqOn_Ioo_of_ae_eq_continuousOn`,
  `TauCeti.Distribution.lipschitzOnWith_of_continuousOn_of_abs_integral_mul_deriv_le`
* `TauCeti.Distribution.continuousOn_setIntegral_mul_of_continuousOn_measurableSet`
* `TauCeti.Distribution.hasLInftyWeakDivOn_id_Ioo_zero_one`,
  `TauCeti.Distribution.not_exists_abs_integral_heaviside_mul_deriv_le`
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology

namespace TauCeti.Distribution

/-! ### Smooth Plateau Test-Function Approximation on `(a, b)` -/

section IntervalPlateau

/-- Underlying smooth plateau function on `(a, b)` with transition width `ε / 2`, equal to `0`
outside `(a + ε / 2, b - ε / 2)` and equal to `1` on `[a + ε, b - ε]`. -/
@[expose] def intervalPlateauFun (a b ε : ℝ) (t : ℝ) : ℝ :=
  Real.smoothTransition ((t - (a + ε / 2)) / (ε / 2)) *
    Real.smoothTransition (((b - ε / 2) - t) / (ε / 2))

/-- Definitional unfolding of `intervalPlateauFun`. -/
theorem intervalPlateauFun_def (a b ε : ℝ) :
    intervalPlateauFun a b ε = fun t ↦
      Real.smoothTransition ((t - (a + ε / 2)) / (ε / 2)) *
        Real.smoothTransition (((b - ε / 2) - t) / (ε / 2)) :=
  rfl

/-- Pointwise evaluation of `intervalPlateauFun`. -/
@[simp, grind =]
theorem intervalPlateauFun_apply (a b ε t : ℝ) :
    intervalPlateauFun a b ε t =
      Real.smoothTransition ((t - (a + ε / 2)) / (ε / 2)) *
        Real.smoothTransition (((b - ε / 2) - t) / (ε / 2)) :=
  rfl

/-- The plateau function `intervalPlateauFun a b ε` is smooth (`C^∞`). -/
theorem contDiff_intervalPlateauFun (a b ε : ℝ) :
    ContDiff ℝ ∞ (intervalPlateauFun a b ε) :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

private theorem intervalPlateauFun_eq_zero_of_notMem_Ioo {a b ε : ℝ} (hε : 0 < ε) {t : ℝ}
    (ht : t ∉ Ioo (a + ε / 2) (b - ε / 2)) : intervalPlateauFun a b ε t = 0 := by
  have hε2 : 0 < ε / 2 := half_pos hε
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
  rcases ht with ht | ht
  · have h : (t - (a + ε / 2)) / (ε / 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hε2.le
    simp [intervalPlateauFun_apply, Real.smoothTransition.zero_of_nonpos h]
  · have h : ((b - ε / 2) - t) / (ε / 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hε2.le
    simp [intervalPlateauFun_apply, Real.smoothTransition.zero_of_nonpos h]

/-- The topological support of `intervalPlateauFun a b ε` lies in `[a + ε / 2, b - ε / 2]`. -/
theorem tsupport_intervalPlateauFun_subset {a b ε : ℝ} (hε : 0 < ε) :
    tsupport (intervalPlateauFun a b ε) ⊆ Icc (a + ε / 2) (b - ε / 2) := by
  refine closure_minimal (fun t ht ↦ ?_) isClosed_Icc
  by_contra hnot
  exact ht (intervalPlateauFun_eq_zero_of_notMem_Ioo hε fun hIoo ↦ hnot ⟨hIoo.1.le, hIoo.2.le⟩)

/-- The topological support of `intervalPlateauFun a b ε` lies in `(a, b)`. -/
theorem tsupport_intervalPlateauFun_subset_Ioo {a b ε : ℝ} (hε : 0 < ε) :
    tsupport (intervalPlateauFun a b ε) ⊆ Ioo a b :=
  (tsupport_intervalPlateauFun_subset hε).trans (Icc_subset_Ioo (by linarith) (by linarith))

/-- The plateau function `intervalPlateauFun a b ε` has compact support. -/
theorem hasCompactSupport_intervalPlateauFun {a b ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (intervalPlateauFun a b ε) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport _).trans (tsupport_intervalPlateauFun_subset hε))

/-- The plateau function `intervalPlateauFun a b ε` is everywhere nonnegative. -/
theorem intervalPlateauFun_nonneg (a b ε t : ℝ) : 0 ≤ intervalPlateauFun a b ε t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- The plateau function `intervalPlateauFun a b ε` is everywhere bounded above by `1`. -/
theorem intervalPlateauFun_le_one (a b ε t : ℝ) : intervalPlateauFun a b ε t ≤ 1 :=
  (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)

/-- The plateau function `intervalPlateauFun a b ε` equals `1` on `[a + ε, b - ε]`. -/
theorem intervalPlateauFun_eq_one_of_mem_Icc {a b ε : ℝ} (hε : 0 < ε)
    {t : ℝ} (ht : t ∈ Icc (a + ε) (b - ε)) : intervalPlateauFun a b ε t = 1 := by
  have hε2 : 0 < ε / 2 := half_pos hε
  have hL : 1 ≤ (t - (a + ε / 2)) / (ε / 2) := (one_le_div hε2).2 (by linarith [ht.1])
  have hR : 1 ≤ ((b - ε / 2) - t) / (ε / 2) := (one_le_div hε2).2 (by linarith [ht.2])
  simp [intervalPlateauFun_apply, Real.smoothTransition.one_of_one_le hL,
    Real.smoothTransition.one_of_one_le hR]

/-- Smooth compactly supported plateau test function in `𝓓((a, b), ℝ)` equal to `1` on
`[a + ε, b - ε]` and supported in `[a + ε / 2, b - ε / 2] ⊆ (a, b)`. -/
@[expose] def intervalPlateauTest {a b ε : ℝ} (hε : 0 < ε) :
    𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ) where
  toFun := intervalPlateauFun a b ε
  contDiff' := contDiff_intervalPlateauFun a b ε
  hasCompactSupport' := hasCompactSupport_intervalPlateauFun hε
  tsupport_subset' := tsupport_intervalPlateauFun_subset_Ioo hε

/-- Pointwise evaluation of `intervalPlateauTest`. -/
@[simp, grind =]
theorem intervalPlateauTest_apply {a b ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    (intervalPlateauTest (a := a) (b := b) hε : ℝ → ℝ) t = intervalPlateauFun a b ε t :=
  rfl

/-- The plateau test function is everywhere nonnegative. -/
theorem intervalPlateauTest_nonneg {a b ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    0 ≤ (intervalPlateauTest (a := a) (b := b) hε : ℝ → ℝ) t :=
  intervalPlateauFun_nonneg a b ε t

/-- The plateau test function is everywhere bounded above by `1`. -/
theorem intervalPlateauTest_le_one {a b ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    (intervalPlateauTest (a := a) (b := b) hε : ℝ → ℝ) t ≤ 1 :=
  intervalPlateauFun_le_one a b ε t

/-- The plateau test function equals `1` on `[a + ε, b - ε]`. -/
theorem intervalPlateauTest_eq_one_of_mem_Icc {a b ε : ℝ} (hε : 0 < ε)
    {t : ℝ} (ht : t ∈ Icc (a + ε) (b - ε)) :
    (intervalPlateauTest (a := a) (b := b) hε : ℝ → ℝ) t = 1 :=
  intervalPlateauFun_eq_one_of_mem_Icc hε ht

/-- The topological support of `intervalPlateauTest` lies in `[a + ε / 2, b - ε / 2]`. -/
theorem tsupport_intervalPlateauTest_subset {a b ε : ℝ} (hε : 0 < ε) :
    tsupport (intervalPlateauTest (a := a) (b := b) hε : ℝ → ℝ) ⊆ Icc (a + ε / 2) (b - ε / 2) :=
  tsupport_intervalPlateauFun_subset hε

/-- Exact derivative formula for `intervalPlateauTest`: because `a + ε < b - ε`, the two transition
factors have disjoint derivative supports `[a + ε / 2, a + ε]` and `[b - ε, b - ε / 2]`. -/
theorem deriv_intervalPlateauTest_eq {a b ε : ℝ} (hε : 0 < ε) (h2ε : 2 * ε < b - a) (t : ℝ) :
    deriv (intervalPlateauTest (a := a) (b := b) hε : ℝ → ℝ) t =
      (2 / ε) * deriv Real.smoothTransition ((t - (a + ε / 2)) / (ε / 2)) -
        (2 / ε) * deriv Real.smoothTransition (((b - ε / 2) - t) / (ε / 2)) := by
  have hε2 : 0 < ε / 2 := half_pos hε
  have hL : HasDerivAt (fun s ↦ Real.smoothTransition ((s - (a + ε / 2)) / (ε / 2)))
      (deriv Real.smoothTransition ((t - (a + ε / 2)) / (ε / 2)) * (1 / (ε / 2))) t :=
    (((hasDerivAt_id t).sub_const (a + ε / 2)).div_const (ε / 2)).smoothTransition
  have hR : HasDerivAt (fun s ↦ Real.smoothTransition (((b - ε / 2) - s) / (ε / 2)))
      (deriv Real.smoothTransition (((b - ε / 2) - t) / (ε / 2)) * ((-1) / (ε / 2))) t :=
    (((hasDerivAt_id t).const_sub (b - ε / 2)).div_const (ε / 2)).smoothTransition
  have hprod : deriv (intervalPlateauTest (a := a) (b := b) hε : ℝ → ℝ) t =
      deriv Real.smoothTransition ((t - (a + ε / 2)) / (ε / 2)) * (1 / (ε / 2)) *
          Real.smoothTransition (((b - ε / 2) - t) / (ε / 2)) +
        Real.smoothTransition ((t - (a + ε / 2)) / (ε / 2)) *
          (deriv Real.smoothTransition (((b - ε / 2) - t) / (ε / 2)) * ((-1) / (ε / 2))) :=
    (hL.mul hR).deriv
  have hterm1 :
      deriv Real.smoothTransition ((t - (a + ε / 2)) / (ε / 2)) *
          Real.smoothTransition (((b - ε / 2) - t) / (ε / 2)) =
        deriv Real.smoothTransition ((t - (a + ε / 2)) / (ε / 2)) := by
    by_cases ht : t ≤ a + ε
    · have h1 : 1 ≤ ((b - ε / 2) - t) / (ε / 2) := (one_le_div hε2).2 (by linarith)
      rw [Real.smoothTransition.one_of_one_le h1, mul_one]
    · have h1 : 1 < (t - (a + ε / 2)) / (ε / 2) := (one_lt_div hε2).2 (by linarith)
      rw [Real.smoothTransition.deriv_of_one_lt h1, zero_mul]
  have hterm2 :
      Real.smoothTransition ((t - (a + ε / 2)) / (ε / 2)) *
          deriv Real.smoothTransition (((b - ε / 2) - t) / (ε / 2)) =
        deriv Real.smoothTransition (((b - ε / 2) - t) / (ε / 2)) := by
    by_cases ht : b - ε ≤ t
    · have h1 : 1 ≤ (t - (a + ε / 2)) / (ε / 2) := (one_le_div hε2).2 (by linarith)
      rw [Real.smoothTransition.one_of_one_le h1, one_mul]
    · have h1 : 1 < ((b - ε / 2) - t) / (ε / 2) := (one_lt_div hε2).2 (by linarith)
      rw [Real.smoothTransition.deriv_of_one_lt h1, mul_zero]
  have hinv : 1 / (ε / 2) = 2 / ε := by field_simp
  have hinv_neg : (-1) / (ε / 2) = -(2 / ε) := by field_simp
  rw [hprod, hinv, hinv_neg]
  calc
    deriv Real.smoothTransition ((t - (a + ε / 2)) / (ε / 2)) * (2 / ε) *
          Real.smoothTransition (((b - ε / 2) - t) / (ε / 2)) +
        Real.smoothTransition ((t - (a + ε / 2)) / (ε / 2)) *
          (deriv Real.smoothTransition (((b - ε / 2) - t) / (ε / 2)) * -(2 / ε))
      = (2 / ε) * (deriv Real.smoothTransition ((t - (a + ε / 2)) / (ε / 2)) *
            Real.smoothTransition (((b - ε / 2) - t) / (ε / 2))) -
          (2 / ε) * (Real.smoothTransition ((t - (a + ε / 2)) / (ε / 2)) *
            deriv Real.smoothTransition (((b - ε / 2) - t) / (ε / 2))) := by ring
    _ = (2 / ε) * deriv Real.smoothTransition ((t - (a + ε / 2)) / (ε / 2)) -
          (2 / ε) * deriv Real.smoothTransition (((b - ε / 2) - t) / (ε / 2)) := by
        rw [hterm1, hterm2]

/-- On `(-∞, b - ε)`, the derivative of `intervalPlateauTest` reduces to its left transition. -/
theorem deriv_intervalPlateauTest_eq_left {a b ε : ℝ} (hε : 0 < ε) (h2ε : 2 * ε < b - a) {t : ℝ}
    (ht : t < b - ε) :
    deriv (intervalPlateauTest (a := a) (b := b) hε : ℝ → ℝ) t =
      (2 / ε) * deriv Real.smoothTransition ((t - (a + ε / 2)) / (ε / 2)) := by
  have hε2 : 0 < ε / 2 := half_pos hε
  have hR : 1 < ((b - ε / 2) - t) / (ε / 2) := (one_lt_div hε2).2 (by linarith)
  rw [deriv_intervalPlateauTest_eq hε h2ε t, Real.smoothTransition.deriv_of_one_lt hR, mul_zero,
    sub_zero]

/-- On `(a + ε, ∞)`, the derivative of `intervalPlateauTest` reduces to its right transition. -/
theorem deriv_intervalPlateauTest_eq_right {a b ε : ℝ} (hε : 0 < ε) (h2ε : 2 * ε < b - a) {t : ℝ}
    (ht : a + ε < t) :
    deriv (intervalPlateauTest (a := a) (b := b) hε : ℝ → ℝ) t =
      -((2 / ε) * deriv Real.smoothTransition (((b - ε / 2) - t) / (ε / 2))) := by
  have hε2 : 0 < ε / 2 := half_pos hε
  have hL : 1 < (t - (a + ε / 2)) / (ε / 2) := (one_lt_div hε2).2 (by linarith)
  rw [deriv_intervalPlateauTest_eq hε h2ε t, Real.smoothTransition.deriv_of_one_lt hL, mul_zero,
    zero_sub]

private lemma deriv_smoothTransition_eq_zero_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    deriv Real.smoothTransition x = 0 := by
  rcases hx.eq_or_lt with rfl | hgt
  · have hmax : IsLocalMax Real.smoothTransition 1 :=
      Eventually.of_forall fun y ↦ by
        simpa [Real.smoothTransition.one_of_one_le le_rfl] using Real.smoothTransition.le_one y
    exact hmax.deriv_eq_zero
  · exact Real.smoothTransition.deriv_of_one_lt hgt

/-- On the plateau `[a + ε, b - ε]`, the derivative of `intervalPlateauTest` vanishes. -/
theorem deriv_intervalPlateauTest_eq_mid {a b ε : ℝ} (hε : 0 < ε) (h2ε : 2 * ε < b - a) {t : ℝ}
    (ht : t ∈ Icc (a + ε) (b - ε)) :
    deriv (intervalPlateauTest (a := a) (b := b) hε : ℝ → ℝ) t = 0 := by
  have hε2 : 0 < ε / 2 := half_pos hε
  have hL : 1 ≤ (t - (a + ε / 2)) / (ε / 2) := (one_le_div hε2).2 (by linarith [ht.1])
  have hR : 1 ≤ ((b - ε / 2) - t) / (ε / 2) := (one_le_div hε2).2 (by linarith [ht.2])
  rw [deriv_intervalPlateauTest_eq hε h2ε t, deriv_smoothTransition_eq_zero_of_one_le hL,
    deriv_smoothTransition_eq_zero_of_one_le hR, mul_zero, sub_self]

private lemma integral_left_transition_eq_one {a b ε : ℝ} (hε : 0 < ε) (h2ε : 2 * ε < b - a) :
    ∫ t in Ioo a b, (2 / ε) * deriv Real.smoothTransition ((t - (a + ε / 2)) / (ε / 2)) = 1 := by
  have hε2 : 0 < ε / 2 := half_pos hε
  have heq : ∀ t, (2 / ε) * deriv Real.smoothTransition ((t - (a + ε / 2)) / (ε / 2)) =
      (2 / ε) * deriv Real.smoothTransition ((2 / ε) * (t - (a + ε / 2))) := by
    intro t
    congr 2
    field_simp
  simp_rw [heq]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact Real.smoothTransition.integral_mul_deriv_mul_sub (a + ε / 2) (by positivity)
  · intro t ht
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
    rcases ht with ht | ht
    · have hlt : (2 / ε) * (t - (a + ε / 2)) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) (by linarith)
      rw [Real.smoothTransition.deriv_of_neg hlt, mul_zero]
    · have hgt : 1 < (2 / ε) * (t - (a + ε / 2)) := by
        have h1 : ε / 2 < t - (a + ε / 2) := by linarith
        have := mul_lt_mul_of_pos_left h1 (show (0 : ℝ) < 2 / ε by positivity)
        simpa [show (2 / ε) * (ε / 2) = 1 by field_simp] using this
      rw [Real.smoothTransition.deriv_of_one_lt hgt, mul_zero]

private lemma integral_right_transition_eq_one {a b ε : ℝ} (hε : 0 < ε) (h2ε : 2 * ε < b - a) :
    ∫ t in Ioo a b, (2 / ε) * deriv Real.smoothTransition (((b - ε / 2) - t) / (ε / 2)) = 1 := by
  have heq : ∀ t, (2 / ε) * deriv Real.smoothTransition (((b - ε / 2) - t) / (ε / 2)) =
      (2 / ε) * deriv Real.smoothTransition ((2 / ε) * ((b - ε / 2) - t)) := by
    intro t
    congr 2
    field_simp
  simp_rw [heq]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rw [integral_const_mul,
      integral_sub_left_eq_self (fun s ↦ deriv Real.smoothTransition ((2 / ε) * s)),
      Measure.integral_comp_mul_left, Real.smoothTransition.integral_deriv,
      abs_of_pos (inv_pos.2 (show (0 : ℝ) < 2 / ε by positivity))]
    have hne : ε ≠ 0 := hε.ne'
    simp only [smul_eq_mul]
    field_simp
  · intro t ht
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
    rcases ht with ht | ht
    · have hgt : 1 < (2 / ε) * ((b - ε / 2) - t) := by
        have h1 : ε / 2 < (b - ε / 2) - t := by linarith
        have := mul_lt_mul_of_pos_left h1 (show (0 : ℝ) < 2 / ε by positivity)
        simpa [show (2 / ε) * (ε / 2) = 1 by field_simp] using this
      rw [Real.smoothTransition.deriv_of_one_lt hgt, mul_zero]
    · have hlt : (2 / ε) * ((b - ε / 2) - t) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) (by linarith)
      rw [Real.smoothTransition.deriv_of_neg hlt, mul_zero]

private lemma tendsto_left_transition_mul {a b : ℝ} (hab : a < b) {m : ℝ → ℝ}
    (hm : ContinuousOn m (Icc a b)) :
    Tendsto (fun ε ↦ ∫ t in Ioo a b,
        ((2 / ε) * deriv Real.smoothTransition ((t - (a + ε / 2)) / (ε / 2))) * m t)
      (𝓝[>] 0) (𝓝 (m a)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hcont_a : ContinuousWithinAt m (Icc a b) a := hm a (left_mem_Icc.2 hab.le)
  rw [Metric.continuousWithinAt_iff] at hcont_a
  obtain ⟨δ, hδ, hδm⟩ := hcont_a (η / 2) (half_pos hη)
  have hmem : Ioo (0 : ℝ) (min ((b - a) / 2) δ) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (lt_min (half_pos (sub_pos.2 hab)) hδ)
  filter_upwards [hmem] with ε hε
  have hεpos : 0 < ε := hε.1
  have h2ε : 2 * ε < b - a := by linarith [(lt_min_iff.1 hε.2).1]
  have hεδ : ε < δ := (lt_min_iff.1 hε.2).2
  set w : ℝ → ℝ := fun t ↦ (2 / ε) * deriv Real.smoothTransition ((t - (a + ε / 2)) / (ε / 2))
  have hw_cont : Continuous w := continuous_const.mul
    (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).comp (by fun_prop))
  have hw_int : IntegrableOn w (Ioo a b) volume :=
    (hw_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hwm_int : IntegrableOn (fun t ↦ w t * m t) (Ioo a b) volume :=
    ((hw_cont.continuousOn.mul hm).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hw_nonneg : ∀ t, 0 ≤ w t := fun t ↦
    mul_nonneg (by positivity) Real.smoothTransition.monotone.deriv_nonneg
  have hdiff : (∫ t in Ioo a b, w t * m t) - m a = ∫ t in Ioo a b, w t * (m t - m a) := by
    have h1 : ∫ t in Ioo a b, w t * m a = m a := by
      rw [integral_mul_const, integral_left_transition_eq_one hεpos h2ε, one_mul]
    conv_lhs => rw [← h1]
    rw [← integral_sub hwm_int (hw_int.mul_const (m a))]
    congr 1 with t
    ring
  have hpt : ∀ t ∈ Ioo a b, ‖w t * (m t - m a)‖ ≤ w t * (η / 2) := by
    intro t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg t)]
    by_cases hta : t < a + ε
    · refine mul_le_mul_of_nonneg_left ?_ (hw_nonneg t)
      have hdist : dist t a < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.2 ht.1)]
        linarith
      simpa [Real.dist_eq] using (hδm (Ioo_subset_Icc_self ht) hdist).le
    · have hge : 1 ≤ (t - (a + ε / 2)) / (ε / 2) :=
        (one_le_div (half_pos hεpos)).2 (by linarith)
      have hw0 : w t = 0 := by simp [w, deriv_smoothTransition_eq_zero_of_one_le hge]
      simp [hw0]
  calc dist (∫ t in Ioo a b, w t * m t) (m a)
      = ‖∫ t in Ioo a b, w t * (m t - m a)‖ := by rw [Real.dist_eq, hdiff, Real.norm_eq_abs]
    _ ≤ ∫ t in Ioo a b, w t * (η / 2) :=
        norm_integral_le_of_norm_le (hw_int.mul_const (η / 2))
          ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ hpt))
    _ = η / 2 := by rw [integral_mul_const, integral_left_transition_eq_one hεpos h2ε, one_mul]
    _ < η := half_lt_self hη

private lemma tendsto_right_transition_mul {a b : ℝ} (hab : a < b) {m : ℝ → ℝ}
    (hm : ContinuousOn m (Icc a b)) :
    Tendsto (fun ε ↦ ∫ t in Ioo a b,
        ((2 / ε) * deriv Real.smoothTransition (((b - ε / 2) - t) / (ε / 2))) * m t)
      (𝓝[>] 0) (𝓝 (m b)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hcont_b : ContinuousWithinAt m (Icc a b) b := hm b (right_mem_Icc.2 hab.le)
  rw [Metric.continuousWithinAt_iff] at hcont_b
  obtain ⟨δ, hδ, hδm⟩ := hcont_b (η / 2) (half_pos hη)
  have hmem : Ioo (0 : ℝ) (min ((b - a) / 2) δ) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (lt_min (half_pos (sub_pos.2 hab)) hδ)
  filter_upwards [hmem] with ε hε
  have hεpos : 0 < ε := hε.1
  have h2ε : 2 * ε < b - a := by linarith [(lt_min_iff.1 hε.2).1]
  have hεδ : ε < δ := (lt_min_iff.1 hε.2).2
  set w : ℝ → ℝ := fun t ↦ (2 / ε) * deriv Real.smoothTransition (((b - ε / 2) - t) / (ε / 2))
  have hw_cont : Continuous w := continuous_const.mul
    (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).comp (by fun_prop))
  have hw_int : IntegrableOn w (Ioo a b) volume :=
    (hw_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hwm_int : IntegrableOn (fun t ↦ w t * m t) (Ioo a b) volume :=
    ((hw_cont.continuousOn.mul hm).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hw_nonneg : ∀ t, 0 ≤ w t := fun t ↦
    mul_nonneg (by positivity) Real.smoothTransition.monotone.deriv_nonneg
  have hdiff : (∫ t in Ioo a b, w t * m t) - m b = ∫ t in Ioo a b, w t * (m t - m b) := by
    have h1 : ∫ t in Ioo a b, w t * m b = m b := by
      rw [integral_mul_const, integral_right_transition_eq_one hεpos h2ε, one_mul]
    conv_lhs => rw [← h1]
    rw [← integral_sub hwm_int (hw_int.mul_const (m b))]
    congr 1 with t
    ring
  have hpt : ∀ t ∈ Ioo a b, ‖w t * (m t - m b)‖ ≤ w t * (η / 2) := by
    intro t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg t)]
    by_cases htb : b - ε < t
    · refine mul_le_mul_of_nonneg_left ?_ (hw_nonneg t)
      have hdist : dist t b < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 ht.2)]
        linarith
      simpa [Real.dist_eq] using (hδm (Ioo_subset_Icc_self ht) hdist).le
    · have hge : 1 ≤ ((b - ε / 2) - t) / (ε / 2) :=
        (one_le_div (half_pos hεpos)).2 (by linarith)
      have hw0 : w t = 0 := by simp [w, deriv_smoothTransition_eq_zero_of_one_le hge]
      simp [hw0]
  calc dist (∫ t in Ioo a b, w t * m t) (m b)
      = ‖∫ t in Ioo a b, w t * (m t - m b)‖ := by rw [Real.dist_eq, hdiff, Real.norm_eq_abs]
    _ ≤ ∫ t in Ioo a b, w t * (η / 2) :=
        norm_integral_le_of_norm_le (hw_int.mul_const (η / 2))
          ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ hpt))
    _ = η / 2 := by rw [integral_mul_const, integral_right_transition_eq_one hεpos h2ε, one_mul]
    _ < η := half_lt_self hη

/-- **Plateau endpoint limit**: pairing the derivative of the smooth plateau cutoff on `(a, b)`
with any function `m` continuous on `[a, b]` converges to `m a - m b` as `ε → 0⁺`. -/
theorem tendsto_setIntegral_deriv_plateau_mul {a b : ℝ} (hab : a < b) {m : ℝ → ℝ}
    (hm : ContinuousOn m (Icc a b)) :
    Tendsto (fun ε ↦ ∫ t in Ioo a b, deriv (intervalPlateauFun a b ε) t * m t)
      (𝓝[>] 0) (𝓝 (m a - m b)) := by
  have hsub := (tendsto_left_transition_mul hab hm).sub (tendsto_right_transition_mul hab hm)
  refine hsub.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos (sub_pos.2 hab))] with ε hε
  have hεpos : 0 < ε := hε.1
  have h2ε : 2 * ε < b - a := by linarith [hε.2]
  have hL_cont : Continuous fun t ↦
      (2 / ε) * deriv Real.smoothTransition ((t - (a + ε / 2)) / (ε / 2)) :=
    continuous_const.mul
      (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).comp (by fun_prop))
  have hR_cont : Continuous fun t ↦
      (2 / ε) * deriv Real.smoothTransition (((b - ε / 2) - t) / (ε / 2)) :=
    continuous_const.mul
      (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).comp (by fun_prop))
  have hL_int : IntegrableOn (fun t ↦
      ((2 / ε) * deriv Real.smoothTransition ((t - (a + ε / 2)) / (ε / 2))) * m t)
      (Ioo a b) volume :=
    ((hL_cont.continuousOn.mul hm).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hR_int : IntegrableOn (fun t ↦
      ((2 / ε) * deriv Real.smoothTransition (((b - ε / 2) - t) / (ε / 2))) * m t)
      (Ioo a b) volume :=
    ((hR_cont.continuousOn.mul hm).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [← integral_sub hL_int hR_int]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  have hd := deriv_intervalPlateauTest_eq hεpos h2ε t
  change deriv (intervalPlateauFun a b ε) t = _ at hd
  rw [hd, sub_mul]

/-- **Plateau dominated convergence limit**: multiplying an integrable function `F` on `(a, b)`
by the smooth plateau cutoff converges in integral to `∫ t in Ioo a b, F t` as `ε → 0⁺`. -/
theorem tendsto_setIntegral_plateau_mul {a b : ℝ} (hab : a < b) {F : ℝ → ℝ}
    (hF : IntegrableOn F (Ioo a b) volume) :
    Tendsto (fun ε ↦ ∫ t in Ioo a b, intervalPlateauFun a b ε t * F t)
      (𝓝[>] 0) (𝓝 (∫ t in Ioo a b, F t)) := by
  have hmem : Ioo (0 : ℝ) ((b - a) / 2) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (half_pos (sub_pos.2 hab))
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖F t‖) ?_ ?_ hF.norm ?_
  · filter_upwards [hmem] with ε _
    exact ((contDiff_intervalPlateauFun a b ε).continuous.aestronglyMeasurable).mul
      hF.aestronglyMeasurable
  · filter_upwards [hmem] with ε hε
    refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t _ ↦ ?_)
    have hnn : 0 ≤ intervalPlateauFun a b ε t :=
      mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
    have hle : intervalPlateauFun a b ε t ≤ 1 :=
      (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)
    rw [norm_mul, Real.norm_of_nonneg hnn]
    exact mul_le_of_le_one_left (norm_nonneg _) hle
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht ↦ ?_)
    have ht0 : 0 < min (t - a) (b - t) := lt_min (sub_pos.2 ht.1) (sub_pos.2 ht.2)
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), intervalPlateauFun a b ε t * F t = F t := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos (sub_pos.2 hab)) ht0)] with ε hε
      have hεpos : 0 < ε := hε.1
      have hta : a + ε ≤ t := by linarith [(lt_min_iff.1 (lt_min_iff.1 hε.2).2).1]
      have htb : t ≤ b - ε := by linarith [(lt_min_iff.1 (lt_min_iff.1 hε.2).2).2]
      have h1 := intervalPlateauTest_eq_one_of_mem_Icc (a := a) (b := b) hεpos ⟨hta, htb⟩
      rw [intervalPlateauTest_apply] at h1
      rw [h1, one_mul]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- **Temporal integration-by-parts limit theorem**: if `m` is continuous on `[a, b]`, `F` is
integrable on `(a, b)`, and `∫_a^b (m θ' + F θ) = 0` for every test function `θ ∈ 𝓓((a, b), ℝ)`,
then `m b - m a = ∫ t in Ioo a b, F t`. -/
theorem sub_eq_setIntegral_of_testFunction_pairing {a b : ℝ} (hab : a < b)
    {m F : ℝ → ℝ} (hm : ContinuousOn m (Icc a b)) (hF : IntegrableOn F (Ioo a b) volume)
    (hpair : ∀ θ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ),
      (∫ t in Ioo a b, m t * deriv (θ : ℝ → ℝ) t) +
        (∫ t in Ioo a b, F t * (θ : ℝ → ℝ) t) = 0) :
    m b - m a = ∫ t in Ioo a b, F t := by
  have h1 : Tendsto (fun ε ↦ (∫ t in Ioo a b, deriv (intervalPlateauFun a b ε) t * m t) +
      (∫ t in Ioo a b, intervalPlateauFun a b ε t * F t))
      (𝓝[>] 0) (𝓝 ((m a - m b) + ∫ t in Ioo a b, F t)) :=
    (tendsto_setIntegral_deriv_plateau_mul hab hm).add (tendsto_setIntegral_plateau_mul hab hF)
  have h0 : Tendsto (fun ε ↦ (∫ t in Ioo a b, deriv (intervalPlateauFun a b ε) t * m t) +
      (∫ t in Ioo a b, intervalPlateauFun a b ε t * F t))
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos (sub_pos.2 hab))] with ε hε
    have hp := hpair (intervalPlateauTest (a := a) (b := b) hε.1)
    have heq1 : (∫ t in Ioo a b, deriv (intervalPlateauFun a b ε) t * m t) =
        ∫ t in Ioo a b, m t * deriv (intervalPlateauTest (a := a) (b := b) hε.1 : ℝ → ℝ) t :=
      setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ mul_comm _ _
    have heq2 : (∫ t in Ioo a b, intervalPlateauFun a b ε t * F t) =
        ∫ t in Ioo a b, F t * (intervalPlateauTest (a := a) (b := b) hε.1 : ℝ → ℝ) t :=
      setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ mul_comm _ _
    rw [heq1, heq2, hp]
  have hlim : (m a - m b) + ∫ t in Ioo a b, F t = 0 := tendsto_nhds_unique h1 h0
  linarith

/-- Interval-integral form of `sub_eq_setIntegral_of_testFunction_pairing`:
`m b - m a = ∫ t in a..b, F t`. -/
theorem sub_eq_intervalIntegral_of_testFunction_pairing {a b : ℝ} (hab : a < b)
    {m F : ℝ → ℝ} (hm : ContinuousOn m (Icc a b)) (hF : IntegrableOn F (Ioo a b) volume)
    (hpair : ∀ θ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ),
      (∫ t in Ioo a b, m t * deriv (θ : ℝ → ℝ) t) +
        (∫ t in Ioo a b, F t * (θ : ℝ → ℝ) t) = 0) :
    m b - m a = ∫ t in a..b, F t := by
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  exact sub_eq_setIntegral_of_testFunction_pairing hab hm hF hpair

end IntervalPlateau

/-! ### `L¹`–`L^∞` Duality for Bounded Distributional Divergence -/

section DivergenceLInfty

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `HasLInftyWeakDivOn Ω g r` states that the vector field `g : E → E` is locally integrable on
the open set `Ω` and has essentially bounded distributional divergence `r ∈ L^∞(Ω)`:
`∫ x in Ω, ⟪g x, ∇ φ x⟫_ℝ = - ∫ x in Ω, r x * φ x` for every test function `φ ∈ 𝓓(Ω, ℝ)`. -/
@[expose] def HasLInftyWeakDivOn (Ω : Opens E) (g : E → E)
    (r : Lp ℝ ∞ (volume.restrict (Ω : Set E))) : Prop :=
  LocallyIntegrableOn g (Ω : Set E) volume ∧
    ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set E), ⟪g x, gradient (φ : E → ℝ) x⟫_ℝ =
        - ∫ x in (Ω : Set E), r x * (φ : E → ℝ) x

/-- Definitional unfolding of `HasLInftyWeakDivOn`. -/
theorem hasLInftyWeakDivOn_def (Ω : Opens E) (g : E → E)
    (r : Lp ℝ ∞ (volume.restrict (Ω : Set E))) :
    HasLInftyWeakDivOn Ω g r =
      (LocallyIntegrableOn g (Ω : Set E) volume ∧
        ∀ φ : 𝓓(Ω, ℝ),
          ∫ x in (Ω : Set E), ⟪g x, gradient (φ : E → ℝ) x⟫_ℝ =
            - ∫ x in (Ω : Set E), r x * (φ : E → ℝ) x) :=
  rfl

/-- Characterization of `HasLInftyWeakDivOn`. -/
@[simp, grind =]
theorem hasLInftyWeakDivOn_iff (Ω : Opens E) (g : E → E)
    (r : Lp ℝ ∞ (volume.restrict (Ω : Set E))) :
    HasLInftyWeakDivOn Ω g r ↔
      LocallyIntegrableOn g (Ω : Set E) volume ∧
        ∀ φ : 𝓓(Ω, ℝ),
          ∫ x in (Ω : Set E), ⟪g x, gradient (φ : E → ℝ) x⟫_ℝ =
            - ∫ x in (Ω : Set E), r x * (φ : E → ℝ) x :=
  Iff.rfl

private lemma locallyIntegrableOn_of_lp_top {Ω : Opens E}
    (r : Lp ℝ ∞ (volume.restrict (Ω : Set E))) :
    LocallyIntegrableOn (r : E → ℝ) (Ω : Set E) volume := by
  intro x hx
  have hΩ : (Ω : Set E) ∈ 𝓝 x := Ω.isOpen.mem_nhds hx
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hΩ
  refine ⟨Metric.ball x δ, nhdsWithin_le_nhds (Metric.ball_mem_nhds x hδ), ?_⟩
  have : IsFiniteMeasure (volume.restrict (Metric.ball x δ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact Metric.isBounded_ball.measure_lt_top⟩
  have hmeas : AEStronglyMeasurable (r : E → ℝ) (volume.restrict (Metric.ball x δ)) :=
    (Lp.aestronglyMeasurable r).mono_measure (Measure.restrict_mono hball le_rfl)
  refine Integrable.of_bound hmeas ‖r‖ ?_
  exact ae_restrict_of_ae_restrict_of_subset hball (Lp.ae_norm_le_norm_top r)

private lemma lp_top_eq_of_forall_integral_mul_eq {Ω : Opens E}
    {r₁ r₂ : Lp ℝ ∞ (volume.restrict (Ω : Set E))}
    (h : ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set E), r₁ x * (φ : E → ℝ) x = ∫ x in (Ω : Set E), r₂ x * (φ : E → ℝ) x) :
    r₁ = r₂ := by
  have hloc₁ : LocallyIntegrableOn (r₁ : E → ℝ) (Ω : Set E) volume :=
    locallyIntegrableOn_of_lp_top r₁
  have hloc₂ : LocallyIntegrableOn (r₂ : E → ℝ) (Ω : Set E) volume :=
    locallyIntegrableOn_of_lp_top r₂
  have hzero : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ (Ω : Set E) →
      ∫ x, g x • ((r₁ : E → ℝ) - (r₂ : E → ℝ)) x = 0 := by
    intro g hg hgc hgs
    let φ : 𝓓(Ω, ℝ) := ⟨g, hg, hgc, hgs⟩
    have hi₁ : Integrable (fun x ↦ (φ : E → ℝ) x • (r₁ : E → ℝ) x) volume :=
      TestFunction.integrable_smul φ hloc₁
    have hi₂ : Integrable (fun x ↦ (φ : E → ℝ) x • (r₂ : E → ℝ) x) volume :=
      TestFunction.integrable_smul φ hloc₂
    have hset₁ : ∫ x, (φ : E → ℝ) x • (r₁ : E → ℝ) x =
        ∫ x in (Ω : Set E), r₁ x * (φ : E → ℝ) x := by
      rw [← setIntegral_smul_eq_integral_smul (w := (r₁ : E → ℝ)) φ]
      refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
      simp [mul_comm]
    have hset₂ : ∫ x, (φ : E → ℝ) x • (r₂ : E → ℝ) x =
        ∫ x in (Ω : Set E), r₂ x * (φ : E → ℝ) x := by
      rw [← setIntegral_smul_eq_integral_smul (w := (r₂ : E → ℝ)) φ]
      refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
      simp [mul_comm]
    have hsub : (fun x ↦ g x • ((r₁ : E → ℝ) - (r₂ : E → ℝ)) x) =
        fun x ↦ (φ : E → ℝ) x • (r₁ : E → ℝ) x - (φ : E → ℝ) x • (r₂ : E → ℝ) x := by
      ext x
      simp only [φ, TestFunction.coe_mk, Pi.sub_apply, smul_eq_mul, mul_sub]
    rw [hsub, integral_sub hi₁ hi₂, hset₁, hset₂, h φ, sub_self]
  have hae := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hloc₁.sub hloc₂) hzero
  refine Lp.ext ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
  filter_upwards [hae] with x hx hxΩ
  simpa [sub_eq_zero] using hx hxΩ

/-- **Uniqueness of `L^∞` weak divergence**: any two `r₁, r₂ ∈ L^∞(Ω)` representing the
distributional divergence of `g` on `Ω` are equal in `Lp ℝ ∞ (volume.restrict Ω)`. -/
theorem HasLInftyWeakDivOn.unique {Ω : Opens E} {g : E → E}
    {r₁ r₂ : Lp ℝ ∞ (volume.restrict (Ω : Set E))}
    (h₁ : HasLInftyWeakDivOn Ω g r₁) (h₂ : HasLInftyWeakDivOn Ω g r₂) : r₁ = r₂ := by
  refine lp_top_eq_of_forall_integral_mul_eq fun φ ↦ ?_
  exact neg_injective ((h₁.2 φ).symm.trans (h₂.2 φ))

private lemma integrable_inner_gradient_testFunction {Ω : Opens E} {g : E → E}
    (hg : LocallyIntegrableOn g (Ω : Set E) volume) (φ : 𝓓(Ω, ℝ)) :
    IntegrableOn (fun x ↦ ⟪g x, gradient (φ : E → ℝ) x⟫_ℝ) (Ω : Set E) volume := by
  have hcomp : IsCompact (tsupport (φ : E → ℝ)) := φ.hasCompactSupport
  have hsub : tsupport (φ : E → ℝ) ⊆ (Ω : Set E) := φ.tsupport_subset
  have hgK : IntegrableOn g (tsupport (φ : E → ℝ)) volume :=
    hg.integrableOn_compact_subset hsub hcomp
  have hgrad_cont : Continuous (fun x ↦ gradient (φ : E → ℝ) x) :=
    continuous_gradient_testFunction φ
  have hinnerK : IntegrableOn (fun x ↦ ⟪g x, gradient (φ : E → ℝ) x⟫_ℝ)
      (tsupport (φ : E → ℝ)) volume := by
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hgrad_cont.continuousOn
    refine Integrable.mono' (hgK.norm.const_mul (max M 0)) ?_ ?_
    · exact hgK.aestronglyMeasurable.inner hgrad_cont.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (isClosed_tsupport _).measurableSet] with x hx
      calc ‖⟪g x, gradient (φ : E → ℝ) x⟫_ℝ‖
          ≤ ‖g x‖ * ‖gradient (φ : E → ℝ) x‖ := norm_inner_le_norm _ _
        _ ≤ ‖g x‖ * M := mul_le_mul_of_nonneg_left (hM x hx) (norm_nonneg _)
        _ ≤ ‖g x‖ * max M 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)
        _ = max M 0 * ‖g x‖ := mul_comm _ _
  have hglob : Integrable (fun x ↦ ⟪g x, gradient (φ : E → ℝ) x⟫_ℝ) volume := by
    refine (integrableOn_iff_integrable_of_support_subset (s := tsupport (φ : E → ℝ)) ?_).1 hinnerK
    intro x hx
    by_contra hnot
    exact hx (by simp [gradient_of_notMem_tsupport hnot])
  exact hglob.integrableOn

private lemma norm_testFunctionLp_one_eq_setIntegral_abs {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) :
    ‖testFunctionLp (mu := volume) 1 φ‖ = ∫ x in (Ω : Set E), |(φ : E → ℝ) x| := by
  have hcont : Continuous (φ : E → ℝ) := φ.continuous
  have hint : IntegrableOn (φ : E → ℝ) (Ω : Set E) volume :=
    (hcont.integrable_of_hasCompactSupport φ.hasCompactSupport).integrableOn
  rw [norm_testFunctionLp, eLpNorm_one_eq_lintegral_eNorm hcont.aestronglyMeasurable]
  rw [← integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable]
  simp only [Real.norm_eq_abs]

/-- **Riesz–Hahn–Banach `L^∞` pairing representation**: if `g` is locally integrable on a
finite-measure open set `Ω ⊆ E` and `|∫_Ω ⟪g, ∇ φ⟫| ≤ C ∫_Ω |φ|` for all `φ ∈ 𝓓(Ω, ℝ)`, then
there exists `r ∈ L^∞(Ω)` with `‖r‖ ≤ C` representing `φ ↦ ∫_Ω ⟪g, ∇ φ⟫`. -/
theorem exists_linfty_pairing_of_abs_integral_inner_gradient_le
    {Ω : Opens E} [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    {g : E → E} {C : ℝ} (hg : LocallyIntegrableOn g (Ω : Set E) volume) (hC : 0 ≤ C)
    (hbound : ∀ φ : 𝓓(Ω, ℝ),
      |∫ x in (Ω : Set E), ⟪g x, gradient (φ : E → ℝ) x⟫_ℝ| ≤
        C * ∫ x in (Ω : Set E), |(φ : E → ℝ) x|) :
    ∃ r : Lp ℝ ∞ (volume.restrict (Ω : Set E)), ‖r‖ ≤ C ∧
      ∀ φ : 𝓓(Ω, ℝ),
        ∫ x in (Ω : Set E), ⟪g x, gradient (φ : E → ℝ) x⟫_ℝ =
          ∫ x in (Ω : Set E), r x * (φ : E → ℝ) x := by
  let ℓ : 𝓓(Ω, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun φ ↦ ∫ x in (Ω : Set E), ⟪g x, gradient (φ : E → ℝ) x⟫_ℝ
      map_add' := fun φ ψ ↦ by
        have hadd : ∀ x, gradient ((φ + ψ : 𝓓(Ω, ℝ)) : E → ℝ) x =
            gradient (φ : E → ℝ) x + gradient (ψ : E → ℝ) x := fun x ↦
          gradient_add (φ.contDiff.differentiable (by simp) x)
            (ψ.contDiff.differentiable (by simp) x)
        simp_rw [hadd, inner_add_right]
        exact integral_add (integrable_inner_gradient_testFunction hg φ)
          (integrable_inner_gradient_testFunction hg ψ)
      map_smul' := fun c φ ↦ by
        have hsmul : ∀ x, gradient ((c • φ : 𝓓(Ω, ℝ)) : E → ℝ) x =
            c • gradient (φ : E → ℝ) x := fun x ↦ by
          simpa using gradient_const_smul (f := (φ : E → ℝ)) (x := x) c
        simp_rw [hsmul, real_inner_smul_right, RingHom.id_apply, smul_eq_mul]
        exact integral_const_mul c _ }
  let T := testFunctionLpₗ volume Ω 1
  have hnorm (φ : 𝓓(Ω, ℝ)) : ‖T φ‖ = ∫ x in (Ω : Set E), |(φ : E → ℝ) x| := by
    simpa [T, testFunctionLpₗ_apply] using norm_testFunctionLp_one_eq_setIntegral_abs φ
  have hker : LinearMap.ker T.rangeRestrict ≤ LinearMap.ker ℓ := by
    rw [LinearMap.ker_rangeRestrict]
    intro φ hφ
    have h := hbound φ
    rw [← hnorm, LinearMap.mem_ker.mp hφ, norm_zero, mul_zero] at h
    exact LinearMap.mem_ker.mpr (abs_nonpos_iff.mp h)
  let f₀ : LinearMap.range T →ₗ[ℝ] ℝ :=
    T.rangeRestrict.liftOfSurjective T.surjective_rangeRestrict ⟨ℓ, hker⟩
  have hf₀_apply (φ : 𝓓(Ω, ℝ)) : f₀ (T.rangeRestrict φ) = ℓ φ :=
    LinearMap.equivOfSurjective_apply T.surjective_rangeRestrict hker
  have hf₀ : ∀ s, ‖f₀ s‖ ≤ C * ‖s‖ := by
    intro s
    obtain ⟨φ, rfl⟩ := T.surjective_rangeRestrict s
    rw [hf₀_apply, Real.norm_eq_abs, ← Submodule.norm_coe]
    exact (hbound φ).trans_eq (congrArg (C * ·) (hnorm φ).symm)
  obtain ⟨Λ, hΛ, hΛnorm⟩ := exists_extension_norm_eq _ (f₀.mkContinuous C hf₀)
  let r : Lp ℝ ∞ (volume.restrict (Ω : Set E)) :=
    (MeasureTheory.Lp.dualOneEquiv ℝ (volume.restrict (Ω : Set E))).symm Λ
  refine ⟨r, ?_, fun φ ↦ ?_⟩
  · simpa [r] using hΛnorm.trans_le (LinearMap.mkContinuous_norm_le _ hC hf₀)
  · have hcoe : (T.rangeRestrict φ : Lp ℝ 1 (volume.restrict (Ω : Set E))) =
        testFunctionLp (mu := volume) 1 φ :=
      testFunctionLpₗ_apply 1 φ
    have hΛφ : Λ (testFunctionLp (mu := volume) 1 φ) = ℓ φ := by
      have h := hΛ (T.rangeRestrict φ)
      simpa only [hcoe, LinearMap.mkContinuous_apply, hf₀_apply] using h
    have hint := MeasureTheory.Lp.integral_dualOneEquiv_symm_mul
      (μ := volume.restrict (Ω : Set E)) Λ (testFunctionLp (mu := volume) 1 φ)
    rw [hΛφ] at hint
    change ℓ φ = ∫ x in (Ω : Set E), r x * (φ : E → ℝ) x
    rw [← hint]
    refine integral_congr_ae ?_
    filter_upwards [testFunctionLp_apply_ae (mu := volume) 1 φ] with x hx
    rw [hx]

/-- **Riesz–Hahn–Banach `L^∞` divergence existence theorem**: if `g` is locally integrable on a
finite-measure open set `Ω ⊆ E` and `|∫_Ω ⟪g, ∇ φ⟫| ≤ C ∫_Ω |φ|` for all `φ ∈ 𝓓(Ω, ℝ)`, then
there exists `r ∈ L^∞(Ω)` with `‖r‖ ≤ C` and `HasLInftyWeakDivOn Ω g r`. -/
theorem exists_hasLInftyWeakDivOn_of_abs_integral_inner_gradient_le
    {Ω : Opens E} [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    {g : E → E} {C : ℝ} (hg : LocallyIntegrableOn g (Ω : Set E) volume) (hC : 0 ≤ C)
    (hbound : ∀ φ : 𝓓(Ω, ℝ),
      |∫ x in (Ω : Set E), ⟪g x, gradient (φ : E → ℝ) x⟫_ℝ| ≤
        C * ∫ x in (Ω : Set E), |(φ : E → ℝ) x|) :
    ∃ r : Lp ℝ ∞ (volume.restrict (Ω : Set E)), ‖r‖ ≤ C ∧ HasLInftyWeakDivOn Ω g r := by
  obtain ⟨r, hr_norm, hr_eq⟩ := exists_linfty_pairing_of_abs_integral_inner_gradient_le hg hC hbound
  refine ⟨-r, by simpa using hr_norm, hg, fun φ ↦ ?_⟩
  rw [hr_eq φ]
  have hneg : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      (-r) x * (φ : E → ℝ) x = -(r x * (φ : E → ℝ) x) := by
    filter_upwards [Lp.coeFn_neg r] with x hx
    rw [hx, Pi.neg_apply, neg_mul]
  rw [integral_congr_ae hneg, integral_neg, neg_neg]

end DivergenceLInfty

/-! ### One-Dimensional `W^{1,∞}` Lipschitz Representative Theorem on `(a, b)` -/

section OneDimLipschitz

private lemma integral_antideriv_mul_deriv_eq {a b : ℝ}
    (r : Lp ℝ ∞ (volume.restrict (Ioo a b))) (θ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ)) :
    ∫ y in Ioo a b, (- ∫ s in a..y, (Ioo a b).indicator (r : ℝ → ℝ) s) *
        deriv (θ : ℝ → ℝ) y =
      ∫ y in Ioo a b, r y * (θ : ℝ → ℝ) y := by
  let ρ : ℝ → ℝ := (Ioo a b).indicator (r : ℝ → ℝ)
  have hfin : volume (Ioo a b) ≠ (∞ : ℝ≥0∞) := by simp
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.2 hfin
  have hρ_int : IntegrableOn ρ (Ioo a b) volume := by
    have hmeas : AEStronglyMeasurable ρ (volume.restrict (Ioo a b)) :=
      (Lp.aestronglyMeasurable r).congr
        (indicator_ae_eq_restrict measurableSet_Ioo.nullMeasurableSet).symm
    refine Integrable.of_bound hmeas ‖r‖ ?_
    filter_upwards [Lp.ae_norm_le_norm_top r, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    simpa [ρ, Set.indicator_of_mem hxI] using hx
  have hθ'_cont : Continuous (deriv (θ : ℝ → ℝ)) :=
    (θ.contDiff.of_le (by simp)).continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hθ'_cont.continuousOn (s := Icc a b))
  have hprod_int : Integrable (Function.uncurry fun y s : ℝ ↦
      (if s ≤ y then ρ s else 0) * deriv (θ : ℝ → ℝ) y)
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))) := by
    have hmeas_le : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      measurableSet_le measurable_snd measurable_fst
    have hρ_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ρ p.2)
        ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))) :=
      hρ_int.aestronglyMeasurable.comp_snd
    have hmeas : AEStronglyMeasurable (Function.uncurry fun y s : ℝ ↦
        (if s ≤ y then ρ s else 0) * deriv (θ : ℝ → ℝ) y)
        ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))) := by
      have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then ρ p.2 else 0)
          ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))) := by
        have hind := hρ_meas.indicator hmeas_le
        refine hind.congr (ae_of_all _ fun p ↦ ?_)
        simp [Set.indicator_apply]
      exact h1.mul (hθ'_cont.comp continuous_fst).aestronglyMeasurable
    refine Integrable.of_bound hmeas (‖r‖ * max M 0) ?_
    have hae_r : ∀ᵐ s ∂volume.restrict (Ioo a b), ‖ρ s‖ ≤ ‖r‖ := by
      filter_upwards [Lp.ae_norm_le_norm_top r, ae_restrict_mem measurableSet_Ioo] with s hs hsI
      simpa [ρ, Set.indicator_of_mem hsI] using hs
    have hae_y : ∀ᵐ y ∂volume.restrict (Ioo a b), ‖deriv (θ : ℝ → ℝ) y‖ ≤ max M 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      exact (hM y (Ioo_subset_Icc_self hy)).trans (le_max_left _ _)
    have hae_prod : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b)),
        ‖deriv (θ : ℝ → ℝ) p.1‖ ≤ max M 0 ∧ ‖ρ p.2‖ ≤ ‖r‖ :=
      (Measure.quasiMeasurePreserving_fst.ae hae_y).and
        (Measure.quasiMeasurePreserving_snd.ae hae_r)
    filter_upwards [hae_prod] with p ⟨hp1, hp2⟩
    change ‖(if p.2 ≤ p.1 then ρ p.2 else 0) * deriv (θ : ℝ → ℝ) p.1‖ ≤ ‖r‖ * max M 0
    rw [norm_mul]
    split_ifs
    · exact mul_le_mul hp2 hp1 (norm_nonneg _) (norm_nonneg _)
    · simp only [norm_zero, zero_mul]
      exact mul_nonneg (norm_nonneg _) (le_max_right _ _)
  have hLHS : ∀ y ∈ Ioo a b,
      (- ∫ s in a..y, ρ s) * deriv (θ : ℝ → ℝ) y =
        - ∫ s in Ioo a b, (if s ≤ y then ρ s else 0) * deriv (θ : ℝ → ℝ) y := by
    intro y hy
    rw [neg_mul]
    congr 1
    rw [intervalIntegral.integral_of_le hy.1.le, ← integral_mul_const]
    rw [← integral_indicator measurableSet_Ioc]
    refine Eq.trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo a b) fun s hs ↦ ?_).symm ?_
    · by_cases hsI : s ∈ Ioc a y
      · exfalso
        exact hs ⟨hsI.1, hsI.2.trans_lt hy.2⟩
      · simp [Set.indicator_of_notMem hsI]
    · refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      by_cases hsy : s ≤ y
      · simp [Set.indicator_of_mem (show s ∈ Ioc a y from ⟨hs.1, hsy⟩), hsy]
      · simp [hsy]
  rw [setIntegral_congr_fun measurableSet_Ioo hLHS, integral_neg,
    integral_integral_swap hprod_int]
  have hRHS : ∀ s ∈ Ioo a b,
      ∫ y in Ioo a b, (if s ≤ y then ρ s else 0) * deriv (θ : ℝ → ℝ) y =
        - (ρ s * (θ : ℝ → ℝ) s) := by
    intro s hs
    have hsplit_ae : ∀ᵐ y ∂volume.restrict (Ioo a b),
        (if s ≤ y then ρ s else 0) * deriv (θ : ℝ → ℝ) y =
          ρ s * ((Ioc s b).indicator (deriv (θ : ℝ → ℝ)) y) := by
      have hne : ∀ᵐ y : ℝ ∂volume, y ≠ s := by simp [ae_iff]
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hne] with y hy hys
      by_cases hsy : s ≤ y
      · have hlt : s < y := lt_of_le_of_ne hsy hys.symm
        simp [hsy, Set.indicator_of_mem (show y ∈ Ioc s b from ⟨hlt, hy.2.le⟩)]
      · simp [hsy, Set.indicator_of_notMem (show y ∉ Ioc s b from fun h ↦ hsy h.1.le)]
    rw [integral_congr_ae hsplit_ae, integral_const_mul]
    have hint_ind : ∫ y in Ioo a b, (Ioc s b).indicator (deriv (θ : ℝ → ℝ)) y =
        ∫ y in s..b, deriv (θ : ℝ → ℝ) y := by
      rw [intervalIntegral.integral_of_le hs.2.le, ← integral_indicator measurableSet_Ioc]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
      by_cases hyI : y ∈ Ioc s b
      · by_cases hyb : y = b
        · have hnot : b ∉ tsupport (θ : ℝ → ℝ) := fun hb ↦ (θ.tsupport_subset hb).2.ne rfl
          have hderiv0 : deriv (θ : ℝ → ℝ) b = 0 := by
            have hev : (θ : ℝ → ℝ) =ᶠ[𝓝 b] fun _ ↦ 0 :=
              notMem_tsupport_iff_eventuallyEq.1 hnot
            rw [hev.deriv_eq, deriv_const]
          rw [hyb, Set.indicator_of_mem (hyb ▸ hyI), hderiv0]
        · exfalso
          exact hy ⟨hs.1.trans hyI.1, lt_of_le_of_ne hyI.2 hyb⟩
      · simp [Set.indicator_of_notMem hyI]
    rw [hint_ind, intervalIntegral.integral_deriv_eq_sub
      (fun x _ ↦ θ.contDiff.differentiable (by simp) x) (hθ'_cont.intervalIntegrable _ _)]
    have hθb : (θ : ℝ → ℝ) b = 0 :=
      image_eq_zero_of_notMem_tsupport fun hb ↦ (θ.tsupport_subset hb).2.ne rfl
    rw [hθb, zero_sub, mul_neg]
  rw [setIntegral_congr_fun measurableSet_Ioo hRHS, integral_neg, neg_neg]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  simp [ρ, Set.indicator_of_mem hs]

/-- Two functions agreeing almost everywhere on an open interval `(a, b)` and both continuous on
`(a, b)` agree everywhere on `(a, b)`. -/
theorem eqOn_Ioo_of_ae_eq_continuousOn {a b : ℝ} {f g : ℝ → ℝ}
    (hae : f =ᵐ[volume.restrict (Ioo a b)] g)
    (hf : ContinuousOn f (Ioo a b)) (hg : ContinuousOn g (Ioo a b)) :
    EqOn f g (Ioo a b) :=
  Measure.eqOn_open_of_ae_eq hae isOpen_Ioo hf hg

/-- **One-dimensional `W^{1,∞}` Lipschitz representative theorem**: if `h` is locally integrable on
`(a, b)` and satisfies `|∫_a^b h θ'| ≤ C ∫_a^b |θ|` for all `θ ∈ 𝓓((a, b), ℝ)`, then there exist
`r ∈ L^∞((a, b))` with `‖r‖ ≤ C` and a `C`-Lipschitz function `hRep` on `[a, b]` such that
`h =ᵐ hRep` on `(a, b)` and `hRep y₂ - hRep y₁ = - ∫ s in y₁..y₂, r s` for all `y₁, y₂ ∈ (a, b)`. -/
theorem exists_lipschitzOnWith_ae_eq_of_abs_integral_mul_deriv_le {a b C : ℝ}
    (hab : a < b) (hC : 0 ≤ C) {h : ℝ → ℝ} (hh : LocallyIntegrableOn h (Ioo a b) volume)
    (hbound : ∀ θ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ),
      |∫ y in Ioo a b, h y * deriv (θ : ℝ → ℝ) y| ≤ C * ∫ y in Ioo a b, |(θ : ℝ → ℝ) y|) :
    ∃ (r : Lp ℝ ∞ (volume.restrict (Ioo a b))) (hRep : ℝ → ℝ),
      ‖r‖ ≤ C ∧
      (∀ θ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ),
        ∫ y in Ioo a b, h y * deriv (θ : ℝ → ℝ) y = ∫ y in Ioo a b, r y * (θ : ℝ → ℝ) y) ∧
      h =ᵐ[volume.restrict (Ioo a b)] hRep ∧
      LipschitzOnWith (Real.toNNReal C) hRep (Icc a b) ∧
      ∀ y₁ ∈ Ioo a b, ∀ y₂ ∈ Ioo a b, hRep y₂ - hRep y₁ = - ∫ s in y₁..y₂, (r : ℝ → ℝ) s := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioo a b)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    simp
  have hbound_grad : ∀ θ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ),
      |∫ y in Ioo a b, ⟪h y, gradient (θ : ℝ → ℝ) y⟫_ℝ| ≤ C * ∫ y in Ioo a b, |(θ : ℝ → ℝ) y| := by
    intro θ
    have heq : ∀ y, ⟪h y, gradient (θ : ℝ → ℝ) y⟫_ℝ = h y * deriv (θ : ℝ → ℝ) y := by
      intro y
      change gradient (θ : ℝ → ℝ) y * h y = h y * deriv (θ : ℝ → ℝ) y
      rw [gradient_eq_deriv]
      simp [mul_comm]
    simp_rw [heq]
    exact hbound θ
  obtain ⟨r, hr_norm, hr_eq⟩ :=
    exists_linfty_pairing_of_abs_integral_inner_gradient_le (Ω := ⟨Ioo a b, isOpen_Ioo⟩)
      hh hC hbound_grad
  have hr_deriv : ∀ θ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ),
      ∫ y in Ioo a b, h y * deriv (θ : ℝ → ℝ) y = ∫ y in Ioo a b, r y * (θ : ℝ → ℝ) y := by
    intro θ
    have heq : ∀ y, ⟪h y, gradient (θ : ℝ → ℝ) y⟫_ℝ = h y * deriv (θ : ℝ → ℝ) y := by
      intro y
      change gradient (θ : ℝ → ℝ) y * h y = h y * deriv (θ : ℝ → ℝ) y
      rw [gradient_eq_deriv]
      simp [mul_comm]
    have hθ := hr_eq θ
    change ∫ y in Ioo a b, ⟪h y, gradient (θ : ℝ → ℝ) y⟫_ℝ =
      ∫ y in Ioo a b, r y * (θ : ℝ → ℝ) y at hθ
    simpa only [heq] using hθ
  let ρ : ℝ → ℝ := (Ioo a b).indicator (r : ℝ → ℝ)
  let H : ℝ → ℝ := fun y ↦ - ∫ s in a..y, ρ s
  have hρ_int : IntegrableOn ρ (Icc a b) volume := by
    have : IsFiniteMeasure (volume.restrict (Icc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
    have hmeas : AEStronglyMeasurable ρ (volume.restrict (Icc a b)) := by
      have h1 : AEStronglyMeasurable (r : ℝ → ℝ) (volume.restrict (Ioo a b)) :=
        Lp.aestronglyMeasurable r
      have h2 : AEStronglyMeasurable ρ volume :=
        (aestronglyMeasurable_indicator_iff measurableSet_Ioo).2 h1
      exact h2.restrict
    refine Integrable.of_bound hmeas ‖r‖ ?_
    have hae : ∀ᵐ s ∂volume, s ∈ Ioo a b → ‖r s‖ ≤ ‖r‖ :=
      (ae_restrict_iff' measurableSet_Ioo).1 (Lp.ae_norm_le_norm_top r)
    filter_upwards [ae_restrict_of_ae hae] with s hs
    by_cases hsI : s ∈ Ioo a b
    · simpa [ρ, Set.indicator_of_mem hsI] using hs hsI
    · simp [ρ, Set.indicator_of_notMem hsI]
  have hρ_ii : ∀ y₁ ∈ Icc a b, ∀ y₂ ∈ Icc a b, IntervalIntegrable ρ volume y₁ y₂ := by
    intro y₁ hy₁ y₂ hy₂
    exact (hρ_int.mono_set (uIcc_subset_Icc hy₁ hy₂)).intervalIntegrable
  have hH_sub : ∀ y₁ ∈ Icc a b, ∀ y₂ ∈ Icc a b, H y₂ - H y₁ = - ∫ s in y₁..y₂, ρ s := by
    intro y₁ hy₁ y₂ hy₂
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hρ_ii a (left_mem_Icc.2 hab.le) y₁ hy₁) (hρ_ii y₁ hy₁ y₂ hy₂)
    dsimp only [H]
    linarith
  have hH_lip : LipschitzOnWith (Real.toNNReal C) H (Icc a b) := by
    refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
    rw [Real.coe_toNNReal C hC, Real.dist_eq, Real.dist_eq, abs_sub_comm, hH_sub y₁ hy₁ y₂ hy₂,
      abs_neg, abs_sub_comm]
    have hae_bound : ∀ᵐ s ∂volume, s ∈ uIoc y₁ y₂ → ‖ρ s‖ ≤ C := by
      have hae : ∀ᵐ s ∂volume, s ∈ Ioo a b → ‖r s‖ ≤ ‖r‖ :=
        (ae_restrict_iff' measurableSet_Ioo).1 (Lp.ae_norm_le_norm_top r)
      filter_upwards [hae] with s hs _
      by_cases hsI : s ∈ Ioo a b
      · simpa [ρ, Set.indicator_of_mem hsI] using (hs hsI).trans hr_norm
      · simp [ρ, Set.indicator_of_notMem hsI, hC]
    simpa [Real.norm_eq_abs, mul_comm] using
      intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := y₁) (b := y₂) (C := C)
        hae_bound
  have hH_loc : LocallyIntegrableOn H (Ioo a b) volume :=
    (hH_lip.continuousOn.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo
  have hdb : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo a b →
      ∫ y, deriv ψ y • (h y - H y) = 0 := by
    intro ψ hψ hψs
    have hψc : HasCompactSupport ψ :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        ((subset_tsupport _).trans (hψs.trans Ioo_subset_Icc_self))
    let θ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ) := ⟨ψ, hψ, hψc, hψs⟩
    have hθ_int_h : IntegrableOn (fun y ↦ h y * deriv (θ : ℝ → ℝ) y) (Ioo a b) volume := by
      have h1 := integrable_lineDeriv_smul_of_locallyIntegrableOn hh θ (1 : ℝ)
      have heq : ∀ y, lineDeriv ℝ (θ : ℝ → ℝ) y (1 : ℝ) • h y = h y * deriv (θ : ℝ → ℝ) y := by
        intro y
        rw [(θ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv, fderiv_apply_one_eq_deriv,
          smul_eq_mul, mul_comm]
      simp_rw [heq] at h1
      exact h1.integrableOn
    have hθ_int_H : IntegrableOn (fun y ↦ H y * deriv (θ : ℝ → ℝ) y) (Ioo a b) volume := by
      have h1 := integrable_lineDeriv_smul_of_locallyIntegrableOn hH_loc θ (1 : ℝ)
      have heq : ∀ y, lineDeriv ℝ (θ : ℝ → ℝ) y (1 : ℝ) • H y = H y * deriv (θ : ℝ → ℝ) y := by
        intro y
        rw [(θ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv, fderiv_apply_one_eq_deriv,
          smul_eq_mul, mul_comm]
      simp_rw [heq] at h1
      exact h1.integrableOn
    have hset : ∫ y, deriv ψ y • (h y - H y) =
        ∫ y in Ioo a b, (h y * deriv (θ : ℝ → ℝ) y - H y * deriv (θ : ℝ → ℝ) y) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo a b)]
      · refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
        simp [θ, smul_eq_mul]
        ring
      · intro y hy
        have hnot : y ∉ tsupport ψ := fun h ↦ hy (hψs h)
        have hderiv0 : deriv ψ y = 0 := by
          have hev : ψ =ᶠ[𝓝 y] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
          rw [hev.deriv_eq, deriv_const]
        simp [hderiv0]
    rw [hset, integral_sub hθ_int_h hθ_int_H, hr_deriv θ, integral_antideriv_mul_deriv_eq r θ,
      sub_self]
  obtain ⟨k₀, hk₀⟩ :=
    (hh.sub hH_loc).exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero hdb
  let hRep : ℝ → ℝ := fun y ↦ k₀ + H y
  refine ⟨r, hRep, hr_norm, hr_deriv, ?_, ?_, ?_⟩
  · filter_upwards [hk₀] with y hy
    change h y - H y = k₀ at hy
    dsimp only [hRep]
    linarith
  · refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
    have hdist : dist (hRep y₁) (hRep y₂) = dist (H y₁) (H y₂) := by
      simp [hRep, Real.dist_eq]
    rw [hdist]
    exact hH_lip.dist_le_mul y₁ hy₁ y₂ hy₂
  · intro y₁ hy₁ y₂ hy₂
    have h1 : hRep y₂ - hRep y₁ = H y₂ - H y₁ := by simp [hRep]
    rw [h1, hH_sub y₁ (Ioo_subset_Icc_self hy₁) y₂ (Ioo_subset_Icc_self hy₂)]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hsI : s ∈ Ioo a b := by
      rcases le_total y₁ y₂ with hle | hle
      · rw [uIcc_of_le hle] at hs
        exact ⟨hy₁.1.trans_le hs.1, hs.2.trans_lt hy₂.2⟩
      · rw [uIcc_of_ge hle] at hs
        exact ⟨hy₂.1.trans_le hs.1, hs.2.trans_lt hy₁.2⟩
    exact Set.indicator_of_mem hsI _

/-- **Continuous `W^{1,∞}` Lipschitz regularity on `(a, b)`**: if `h` is continuous on `(a, b)` and
satisfies `|∫_a^b h θ'| ≤ C ∫_a^b |θ|` for all `θ ∈ 𝓓((a, b), ℝ)`, then `h` is `C`-Lipschitz on
`(a, b)`. -/
theorem lipschitzOnWith_of_continuousOn_of_abs_integral_mul_deriv_le {a b C : ℝ}
    (hab : a < b) (hC : 0 ≤ C) {h : ℝ → ℝ} (hh : ContinuousOn h (Ioo a b))
    (hbound : ∀ θ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ),
      |∫ y in Ioo a b, h y * deriv (θ : ℝ → ℝ) y| ≤ C * ∫ y in Ioo a b, |(θ : ℝ → ℝ) y|) :
    LipschitzOnWith (Real.toNNReal C) h (Ioo a b) := by
  obtain ⟨_, hRep, _, _, hae, hlip, _⟩ :=
    exists_lipschitzOnWith_ae_eq_of_abs_integral_mul_deriv_le hab hC
      (hh.locallyIntegrableOn measurableSet_Ioo) hbound
  have heq : EqOn h hRep (Ioo a b) :=
    eqOn_Ioo_of_ae_eq_continuousOn hae hh (hlip.continuousOn.mono Ioo_subset_Icc_self)
  refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
  rw [heq hy₁, heq hy₂]
  exact hlip.dist_le_mul y₁ (Ioo_subset_Icc_self hy₁) y₂ (Ioo_subset_Icc_self hy₂)

end OneDimLipschitz

/-! ### Continuity Transfer from Bounded Measurable Set Integrals to Bounded Continuous Weights -/

section ContinuityTransfer

private lemma exists_uniform_step_approx_of_continuousOn
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} (hΩm : MeasurableSet Ω) {ψ : E → ℝ} (hψc : ContinuousOn ψ Ω)
    {R' : ℝ} (hR'pos : 0 < R') (hψR' : ∀ x ∈ Ω, |ψ x| ≤ R') (n : ℕ) :
    ∃ (c : ℕ → ℝ) (A : ℕ → Set E),
      (∀ k, MeasurableSet (A k)) ∧ (∀ k, A k ⊆ Ω) ∧
      ∀ x ∈ Ω, |ψ x - ∑ k ∈ Finset.range (n + 1), c k * (A k).indicator 1 x| ≤
        2 * R' / ((n : ℝ) + 1) := by
  let c : ℕ → ℝ := fun k ↦ -R' + (k : ℝ) * (2 * R' / ((n : ℝ) + 1))
  let J : ℕ → Set ℝ := fun k ↦ if k = n then Icc (c k) R' else Ico (c k) (c (k + 1))
  let A : ℕ → Set E := fun k ↦ Ω ∩ ψ ⁻¹' J k
  have hAm : ∀ k, MeasurableSet (A k) := fun k ↦ by
    have hJm : MeasurableSet (J k) := by
      dsimp only [J]; split_ifs <;> [exact measurableSet_Icc; exact measurableSet_Ico]
    have hψm : Measurable (fun x : Ω ↦ ψ x) :=
      (continuousOn_iff_continuous_domRestrict.1 hψc).measurable
    have hsub : A k = ((↑) : Ω → E) '' ((fun x : Ω ↦ ψ x) ⁻¹' J k) := by
      ext x; simp [A, and_comm]
    rw [hsub]
    exact (MeasurableEmbedding.subtype_coe hΩm).measurableSet_image.2 (hJm.preimage hψm)
  refine ⟨c, A, hAm, fun _ ↦ inter_subset_left, fun x hx ↦ ?_⟩
  have hstep : 0 < 2 * R' / ((n : ℝ) + 1) := by positivity
  have hlo : -R' ≤ ψ x := (abs_le.1 (hψR' x hx)).1
  have hhi : ψ x ≤ R' := (abs_le.1 (hψR' x hx)).2
  have hmono : ∀ i j : ℕ, i < j → c i < c j := fun i j hij ↦ by
    dsimp only [c]; have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.2 hij; nlinarith
  have hdisj : ∀ k₁ ∈ Finset.range (n + 1), ∀ k₂ ∈ Finset.range (n + 1),
      k₁ < k₂ → x ∈ A k₁ → x ∉ A k₂ := fun k₁ _ k₂ hk₂ hlt hx₁ hx₂ ↦ by
    have h1 : ψ x ∈ J k₁ := hx₁.2
    have h2 : ψ x ∈ J k₂ := hx₂.2
    have hk₁_ne : k₁ ≠ n := by have := Finset.mem_range.1 hk₂; omega
    simp only [J, hk₁_ne, ↓reduceIte, mem_Ico] at h1
    have hc_le : c (k₁ + 1) ≤ c k₂ := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with rfl | hlt'
      · exact le_rfl
      · exact (hmono _ _ hlt').le
    have h2lo : c k₂ ≤ ψ x := by dsimp only [J] at h2; split_ifs at h2 <;> exact h2.1
    linarith [h1.2]
  have hex : ∃ k₀ ∈ Finset.range (n + 1), ψ x ∈ J k₀ := by
    let q : ℝ := (ψ x + R') / (2 * R' / ((n : ℝ) + 1))
    have hq0 : 0 ≤ q := div_nonneg (by linarith) hstep.le
    by_cases htop : ψ x = R'
    · refine ⟨n, Finset.mem_range.2 (Nat.lt_succ_self n), ?_⟩
      simp only [J, ↓reduceIte, mem_Icc, htop, le_refl, and_true]; dsimp only [c]
      have hmul : ((n : ℝ) + 1) * (2 * R' / ((n : ℝ) + 1)) = 2 * R' := by field_simp
      nlinarith
    · have hqlt : q < (n : ℝ) + 1 := by
        rw [div_lt_iff₀ hstep]
        have hmul : ((n : ℝ) + 1) * (2 * R' / ((n : ℝ) + 1)) = 2 * R' := by field_simp
        linarith [lt_of_le_of_ne hhi htop]
      let k₀ : ℕ := Nat.floor q
      have hk₀_le : (k₀ : ℝ) ≤ q := Nat.floor_le hq0
      have hq_lt_succ : q < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one q
      have hk₀_lt : k₀ < n + 1 := by exact_mod_cast hk₀_le.trans_lt hqlt
      refine ⟨k₀, Finset.mem_range.2 hk₀_lt, ?_⟩
      have hlo_k : c k₀ ≤ ψ x := by
        dsimp only [c]; have := mul_le_mul_of_nonneg_right hk₀_le hstep.le
        rw [div_mul_cancel₀ _ hstep.ne'] at this; linarith
      have hhi_k : ψ x < c (k₀ + 1) := by
        dsimp only [c]; have := mul_lt_mul_of_pos_right hq_lt_succ hstep
        rw [div_mul_cancel₀ _ hstep.ne'] at this; push_cast; linarith
      dsimp only [J]; split_ifs <;> [exact ⟨hlo_k, hhi⟩; exact ⟨hlo_k, hhi_k⟩]
  obtain ⟨k₀, hk₀_mem, hk₀_in⟩ := hex
  have hxA : x ∈ A k₀ := ⟨hx, hk₀_in⟩
  have hs_eq : ∑ k ∈ Finset.range (n + 1), c k * (A k).indicator 1 x = c k₀ := by
    rw [Finset.sum_eq_single k₀]
    · simp [Set.indicator_of_mem hxA]
    · intro k hk hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [Set.indicator_of_notMem (fun hxK ↦ hdisj k hk k₀ hk₀_mem hlt hxK hxA)]
      · simp [Set.indicator_of_notMem (hdisj k₀ hk₀_mem k hk hgt hxA)]
    · intro hnot; exact absurd hk₀_mem hnot
  rw [hs_eq]
  have hdiff_le : 0 ≤ ψ x - c k₀ ∧ ψ x - c k₀ ≤ 2 * R' / ((n : ℝ) + 1) := by
    dsimp only [J] at hk₀_in
    split_ifs at hk₀_in with hEq
    · have hcn : R' - c k₀ = 2 * R' / ((n : ℝ) + 1) := by
        rw [hEq]; dsimp only [c]
        have hne : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring
      exact ⟨by linarith [hk₀_in.1], by linarith [hk₀_in.2, hcn]⟩
    · have hdiff : c (k₀ + 1) - c k₀ = 2 * R' / ((n : ℝ) + 1) := by
        dsimp only [c]; push_cast; ring
      exact ⟨by linarith [hk₀_in.1], by linarith [hk₀_in.2, hdiff]⟩
  rw [abs_of_nonneg hdiff_le.1]; exact hdiff_le.2

/-- **Continuity transfer from measurable set integrals to bounded continuous weights**:
if `Ω ⊆ E` is bounded and measurable, `u : E → ℝ → ℝ` is uniformly essentially bounded by `M` on
`Ω` for `t ∈ I`, and `t ↦ ∫ x in A, u x t` is continuous on `I` for every measurable `A ⊆ Ω`,
then `t ↦ ∫ x in Ω, u x t * ψ x` is continuous on `I` for every bounded continuous weight `ψ` on
`Ω`. -/
theorem continuousOn_setIntegral_mul_of_continuousOn_measurableSet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [IsLocallyFiniteMeasure (volume : Measure E)]
    {Ω : Set E} (hΩb : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω)
    {I : Set ℝ} {u : E → ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ t ∈ I, AEStronglyMeasurable (fun x ↦ u x t) (volume.restrict Ω) ∧
      ∀ᵐ x ∂volume.restrict Ω, |u x t| ≤ M)
    (hcont : ∀ A : Set E, MeasurableSet A → A ⊆ Ω → ContinuousOn (fun t ↦ ∫ x in A, u x t) I)
    {ψ : E → ℝ} (hψc : ContinuousOn ψ Ω) {R : ℝ} (hψb : ∀ x ∈ Ω, |ψ x| ≤ R) :
    ContinuousOn (fun t ↦ ∫ x in Ω, u x t * ψ x) I := by
  have hΩfin : volume Ω < (∞ : ℝ≥0∞) := hΩb.measure_lt_top
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩfin⟩
  let R' : ℝ := max R 1
  have hR'pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hψR' : ∀ x ∈ Ω, |ψ x| ≤ R' := fun x hx ↦ (hψb x hx).trans (le_max_left R 1)
  choose c A hAm hAsub hs_approx using fun n ↦
    exists_uniform_step_approx_of_continuousOn hΩm hψc hR'pos hψR' n
  let s : ℕ → E → ℝ := fun n x ↦ ∑ k ∈ Finset.range (n + 1), c n k * (A n k).indicator 1 x
  let F : ℕ → ℝ → ℝ := fun n t ↦ ∑ k ∈ Finset.range (n + 1), c n k * ∫ x in A n k, u x t
  have hF_cont : ∀ n, ContinuousOn (F n) I := fun n ↦
    continuousOn_finsetSum _ fun k _ ↦
      continuousOn_const.mul (hcont (A n k) (hAm n k) (hAsub n k))
  have hF_eq : ∀ n, ∀ t ∈ I, F n t = ∫ x in Ω, u x t * s n x := by
    intro n t ht
    have hu_int : IntegrableOn (fun x ↦ u x t) Ω volume :=
      Integrable.of_bound (hu t ht).1 M
        ((hu t ht).2.mono fun _ hx ↦ by simpa [Real.norm_eq_abs] using hx)
    have hrewrite : ∀ k, (fun x ↦ u x t * (c n k * (A n k).indicator 1 x)) =
        fun x ↦ c n k * (A n k).indicator (fun x ↦ u x t) x := fun k ↦ by
      ext x; by_cases hxA : x ∈ A n k <;> simp [hxA, mul_comm]
    have hsum : ∫ x in Ω, u x t * s n x =
        ∑ k ∈ Finset.range (n + 1), ∫ x in Ω, u x t * (c n k * (A n k).indicator 1 x) := by
      simp_rw [s, Finset.mul_sum]
      exact integral_finsetSum _ fun k _ ↦ by
        rw [hrewrite k]; exact (hu_int.indicator (hAm n k)).const_mul (c n k)
    rw [hsum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hrewrite k, integral_const_mul, setIntegral_indicator (hAm n k),
      inter_eq_right.2 (hAsub n k)]
  have hunif : TendstoUniformlyOn F (fun t ↦ ∫ x in Ω, u x t * ψ x) atTop I := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * M * R' * (volume Ω).toReal / ε)
    filter_upwards [eventually_ge_atTop N] with n hn t ht
    rw [Real.dist_eq, hF_eq n t ht]
    have hψ_meas : AEStronglyMeasurable ψ (volume.restrict Ω) := hψc.aestronglyMeasurable hΩm
    have hs_meas : AEStronglyMeasurable (s n) (volume.restrict Ω) :=
      Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
        aestronglyMeasurable_const.mul (aestronglyMeasurable_const.indicator (hAm n k))
    have huψ_int : IntegrableOn (fun x ↦ u x t * ψ x) Ω volume :=
      Integrable.of_bound ((hu t ht).1.mul hψ_meas) (M * R') (by
        filter_upwards [(hu t ht).2, ae_restrict_mem hΩm] with x hxu hxΩ
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul hxu (hψR' x hxΩ) (abs_nonneg _) hM)
    have hus_int : IntegrableOn (fun x ↦ u x t * s n x) Ω volume :=
      Integrable.of_bound ((hu t ht).1.mul hs_meas) (M * (R' + 2 * R' / ((n : ℝ) + 1))) (by
        filter_upwards [(hu t ht).2, ae_restrict_mem hΩm] with x hxu hxΩ
        rw [Real.norm_eq_abs, abs_mul]
        have htri := abs_sub_abs_le_abs_sub (s n x) (ψ x); rw [abs_sub_comm] at htri
        exact mul_le_mul hxu (by linarith [hψR' x hxΩ, hs_approx n x hxΩ]) (abs_nonneg _) hM)
    rw [← integral_sub huψ_int hus_int]
    have hbound_int : ‖∫ x in Ω, (u x t * ψ x - u x t * s n x)‖ ≤
        (M * (2 * R' / ((n : ℝ) + 1))) * (volume Ω).toReal := by
      have h1 := norm_setIntegral_le_of_norm_le_const_ae (hs := hΩfin)
        (C := M * (2 * R' / ((n : ℝ) + 1))) (f := fun x ↦ u x t * ψ x - u x t * s n x) (by
          filter_upwards [(hu t ht).2, ae_restrict_mem hΩm] with x hxu hxΩ
          rw [← mul_sub, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul hxu (hs_approx n x hxΩ) (abs_nonneg _) hM)
      simpa [Measure.real, mul_comm] using h1
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hstrict : (M * (2 * R' / ((n : ℝ) + 1))) * (volume Ω).toReal < ε := by
      have h1 : 2 * M * R' * (volume Ω).toReal / ε < (n : ℝ) + 1 :=
        hN.trans (by have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn; linarith)
      have h2 := (div_lt_iff₀ hε).1 h1
      have h3 : (M * (2 * R' / ((n : ℝ) + 1))) * (volume Ω).toReal =
          2 * M * R' * (volume Ω).toReal / ((n : ℝ) + 1) := by ring
      rw [h3, div_lt_iff₀ hn_pos]; linarith
    exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using hbound_int) hstrict
  exact hunif.continuousOn (Eventually.of_forall hF_cont).frequently

end ContinuityTransfer

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Positive non-vacuity witness**: the identity field `x ↦ x` on `(0, 1)` has `L^∞` weak
divergence equal to the constant `1` class in `Lp ℝ ∞ (volume.restrict (Ioo 0 1))`. -/
theorem hasLInftyWeakDivOn_id_Ioo_zero_one :
    HasLInftyWeakDivOn (⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) id
      (indicatorConstLp (μ := volume.restrict (Ioo (0 : ℝ) 1)) (s := Ioo (0 : ℝ) 1)
        ∞ measurableSet_Ioo
        (by rw [Measure.restrict_apply_self]; exact measure_Ioo_lt_top.ne) (1 : ℝ)) := by
  refine ⟨continuousOn_id.locallyIntegrableOn measurableSet_Ioo, fun φ ↦ ?_⟩
  have h1 : ∫ x in Ioo (0 : ℝ) 1, ⟪id x, gradient (φ : ℝ → ℝ) x⟫_ℝ =
      ∫ x in (0 : ℝ)..1, x * deriv (φ : ℝ → ℝ) x := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    change gradient (φ : ℝ → ℝ) x * x = x * deriv (φ : ℝ → ℝ) x
    rw [gradient_eq_deriv]
    simp [mul_comm]
  have hφ0 : (φ : ℝ → ℝ) 0 = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ (φ.tsupport_subset h).1.ne rfl
  have hφ1 : (φ : ℝ → ℝ) 1 = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ (φ.tsupport_subset h).2.ne rfl
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun x : ℝ ↦ x) (u' := fun _ ↦ (1 : ℝ))
    (v := (φ : ℝ → ℝ)) (v' := deriv (φ : ℝ → ℝ))
    (a := (0 : ℝ)) (b := (1 : ℝ))
    (fun x _ ↦ hasDerivAt_id x)
    (fun x _ ↦ (φ.contDiff.differentiable (by simp) x).hasDerivAt)
    (continuous_const.intervalIntegrable _ _)
    (((φ.contDiff.of_le (by simp)).continuous_deriv le_rfl).intervalIntegrable _ _)
  rw [hφ0, hφ1, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  have h2 : ∫ x in Ioo (0 : ℝ) 1,
        (indicatorConstLp (μ := volume.restrict (Ioo (0 : ℝ) 1)) (s := Ioo (0 : ℝ) 1)
          ∞ measurableSet_Ioo
          (by rw [Measure.restrict_apply_self]; exact measure_Ioo_lt_top.ne) (1 : ℝ)) x *
          (φ : ℝ → ℝ) x =
      ∫ x in (0 : ℝ)..1, (1 : ℝ) * (φ : ℝ → ℝ) x := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [indicatorConstLp_coeFn (μ := volume.restrict (Ioo (0 : ℝ) 1))
      (s := Ioo (0 : ℝ) 1) (p := ∞) (hs := measurableSet_Ioo)
      (hμs := by rw [Measure.restrict_apply_self]; exact measure_Ioo_lt_top.ne) (c := (1 : ℝ)),
      ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx, Set.indicator_of_mem hxI]
  change ∫ x in Ioo (0 : ℝ) 1, ⟪id x, gradient (φ : ℝ → ℝ) x⟫_ℝ =
    - ∫ x in Ioo (0 : ℝ) 1,
      (indicatorConstLp (μ := volume.restrict (Ioo (0 : ℝ) 1)) (s := Ioo (0 : ℝ) 1)
        ∞ measurableSet_Ioo
        (by rw [Measure.restrict_apply_self]; exact measure_Ioo_lt_top.ne) (1 : ℝ)) x *
        (φ : ℝ → ℝ) x
  rw [h1, hibp, h2]

/-- **Sharpness witness separating `BV` from `W^{1,∞}`**: the Heaviside step function
`(Set.Ici 0).indicator 1` on `(-1, 1)` satisfies no `L¹`-bounded distributional derivative
estimate. -/
theorem not_exists_abs_integral_heaviside_mul_deriv_le :
    ¬ ∃ C : ℝ, 0 ≤ C ∧
      ∀ θ : 𝓓(⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩, ℝ),
        |∫ y in Ioo (-1 : ℝ) 1, (Set.Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) y * deriv (θ : ℝ → ℝ) y| ≤
          C * ∫ y in Ioo (-1 : ℝ) 1, |(θ : ℝ → ℝ) y| := by
  rintro ⟨C, hC, hbound⟩
  let h : ℝ → ℝ := (Set.Ici (0 : ℝ)).indicator (1 : ℝ → ℝ)
  have hh_loc : LocallyIntegrableOn h (Ioo (-1 : ℝ) 1) volume := by
    have : IsFiniteMeasure (volume.restrict (Ioo (-1 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
    have hmeas : AEStronglyMeasurable h (volume.restrict (Ioo (-1 : ℝ) 1)) :=
      aestronglyMeasurable_const.indicator measurableSet_Ici
    have hint : IntegrableOn h (Ioo (-1 : ℝ) 1) volume :=
      Integrable.of_bound hmeas 1 (ae_of_all _ fun y ↦ by
        by_cases hy : y ∈ Ici (0 : ℝ) <;> simp [h, hy])
    exact hint.locallyIntegrableOn
  obtain ⟨_, hRep, _, _, hae, hlip, _⟩ :=
    exists_lipschitzOnWith_ae_eq_of_abs_integral_mul_deriv_le (a := -1) (b := 1) (by norm_num)
      hC hh_loc hbound
  have hneg : EqOn h hRep (Ioo (-1 : ℝ) 0) := by
    have hae' : h =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0)] hRep :=
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right zero_le_one) hae
    have hcont : ContinuousOn h (Ioo (-1 : ℝ) 0) :=
      continuousOn_const.congr fun y hy ↦ Set.indicator_of_notMem (not_le.2 hy.2) _
    exact eqOn_Ioo_of_ae_eq_continuousOn hae' hcont
      (hlip.continuousOn.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right zero_le_one)))
  have hpos : EqOn h hRep (Ioo (0 : ℝ) 1) := by
    have hae' : h =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] hRep :=
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left (by norm_num)) hae
    have hcont : ContinuousOn h (Ioo (0 : ℝ) 1) :=
      continuousOn_const.congr fun y hy ↦ Set.indicator_of_mem hy.1.le _
    exact eqOn_Ioo_of_ae_eq_continuousOn hae' hcont
      (hlip.continuousOn.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left (by norm_num))))
  have hcont0 : ContinuousAt hRep 0 :=
    hlip.continuousOn.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  have hlim_neg : Tendsto hRep (𝓝[<] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)] with y hy
    have hy0 : h y = 0 := Set.indicator_of_notMem (not_le.2 hy.2) _
    exact hy0.symm.trans (hneg hy)
  have hlim_pos : Tendsto hRep (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with y hy
    have hy1 : h y = 1 := Set.indicator_of_mem hy.1.le _
    exact hy1.symm.trans (hpos hy)
  have h0 : hRep 0 = 0 := tendsto_nhds_unique (hcont0.tendsto.mono_left nhdsWithin_le_nhds) hlim_neg
  have h1 : hRep 0 = 1 := tendsto_nhds_unique (hcont0.tendsto.mono_left nhdsWithin_le_nhds) hlim_pos
  linarith

end Witnesses

end TauCeti.Distribution
