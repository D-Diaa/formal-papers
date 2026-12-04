/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Analysis.Convex.Subdifferential

import PaperLib.Analysis.ODE.SquareRootGronwall
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Nonautonomous Subdifferential Gradient Flows in Hilbert Spaces

Foundational definitions, uniqueness and stability estimates, a priori energy bounds, and
unconditional base-case and sharpness witnesses for nonautonomous convex subdifferential evolution
inclusions `v'(t) + ∂φ_t(v(t)) ∋ g(t)` on `[0, T]` in real Hilbert spaces `H`.

## Main declarations

* `GradientFlow.yotsutaniExponent`: Yotsutani's integrability exponent `p(α) ∈ [2, ∞]` (`2` for
  `α ≤ 1 / 2`, `1 / (1 - α)` for `1 / 2 < α < 1`, and `⊤` for `1 ≤ α`), with evaluation,
  lower bound (`2 ≤ yotsutaniExponent α`), and monotonicity lemmas.
* `GradientFlow.IsYotsutaniPotentialFamily`: Yotsutani's (1979) time-dependent proper lower
  semicontinuous convex potential family hypotheses off a measure-zero subset `Z ⊆ (0, T]`,
  together with `isYotsutaniPotentialFamily_iff`, domain/null accessors, and congruence API.
* `GradientFlow.HasCompactSublevelOnBounded`: compactness of sublevel-ball intersections
  `{w : H | φ t w ≤ M ∧ ‖w‖ ≤ R}` for `t ∈ [0, T] \ Z` (the Guillaume–Syam hypothesis), with
  `_def`, `_iff`, and proper-space sufficiency `hasCompactSublevelOnBounded_of_properSpace`.
* `GradientFlow.IsNonautonomousSubdiffStrongSolution`: strong solutions on `[0, T]` with initial
  value `v₀` and forcing `g`, with `_def`, `_iff`, boundary/regularity accessors, and a.e. forcing
  congruence `congr_ae`.
* `GradientFlow.IsNonautonomousSubdiffStrongSolution.norm_sub_le_of_le`,
  `GradientFlow.IsNonautonomousSubdiffStrongSolution.norm_sub_le_add_integral`,
  `GradientFlow.IsNonautonomousSubdiffStrongSolution.norm_sub_sq_le`,
  `GradientFlow.IsNonautonomousSubdiffStrongSolution.norm_sub_le`, and
  `GradientFlow.IsNonautonomousSubdiffStrongSolution.eq_of_eq`: full contraction stability and
  uniqueness on `[0, T]` without Yotsutani assumptions.
* `GradientFlow.IsNonautonomousSubdiffStrongSolution.norm_le_add_integral`,
  `GradientFlow.IsNonautonomousSubdiffStrongSolution.norm_le_add_sqrt_mul_eLpNorm`, and
  `GradientFlow.IsNonautonomousSubdiffStrongSolution.norm_le_add_sqrt_mul_eLpNorm_toReal`: a priori
  `L¹` and `L²` energy bounds via `TauCeti.brezis_gronwall_le`.
* `GradientFlow.isYotsutaniPotentialFamily_half_norm_sq`,
  `GradientFlow.hasCompactSublevelOnBounded_half_sq_real`,
  `GradientFlow.isNonautonomousSubdiffStrongSolution_duhamel_half_norm_sq`,
  `GradientFlow.tendstoUniformlyOn_half_sq_real`,
  `GradientFlow.not_completeContinuity_half_norm_sq_lpTwo`, and
  `GradientFlow.not_exists_strongSolution_indicator_zero`: unconditional base-case witnesses on `ℝ`
  and sharpness counterexamples showing necessity of `HasCompactSublevelOnBounded` (on `ℓ²`) and of
  `v₀ ∈ closure (dom φ 0)`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TauCeti Topology
open scoped ENNReal NNReal InnerProductSpace

namespace GradientFlow

/-! ### Yotsutani exponent -/

section Exponent

/-- The Yotsutani integrability exponent `p(α) ∈ [2, ∞]` associated with the power `α ∈ [0, 1]`
in the time-dependence regularity condition of a nonautonomous potential family: `2` for
`α ≤ 1 / 2`, `1 / (1 - α)` for `1 / 2 < α < 1`, and `⊤` for `1 ≤ α`. -/
def yotsutaniExponent (α : ℝ) : ℝ≥0∞ :=
  if α ≤ 1 / 2 then 2 else if α < 1 then ENNReal.ofReal (1 / (1 - α)) else ⊤

/-- Defining `if`-expression for `GradientFlow.yotsutaniExponent`. -/
theorem yotsutaniExponent_def (α : ℝ) :
    yotsutaniExponent α =
      if α ≤ 1 / 2 then 2 else if α < 1 then ENNReal.ofReal (1 / (1 - α)) else ⊤ := rfl

/-- Evaluation of `yotsutaniExponent α` when `α ≤ 1 / 2`. -/
@[grind =]
theorem yotsutaniExponent_of_le_half {α : ℝ} (hα : α ≤ 1 / 2) : yotsutaniExponent α = 2 := by
  rw [yotsutaniExponent_def, ite_eq_left hα]

/-- Evaluation of `yotsutaniExponent α` when `1 / 2 < α < 1`. -/
@[grind =]
theorem yotsutaniExponent_of_half_lt_lt_one {α : ℝ} (h₁ : 1 / 2 < α) (h₂ : α < 1) :
    yotsutaniExponent α = ENNReal.ofReal (1 / (1 - α)) := by
  rw [yotsutaniExponent_def, ite_eq_right (not_le.2 h₁), ite_eq_left h₂]

/-- Evaluation of `yotsutaniExponent α` when `1 ≤ α`. -/
@[simp, grind =]
theorem yotsutaniExponent_of_one_le {α : ℝ} (hα : 1 ≤ α) : yotsutaniExponent α = ⊤ := by
  rw [yotsutaniExponent_def, ite_eq_right (by linarith : ¬ α ≤ 1 / 2),
    ite_eq_right (not_lt.2 hα)]

/-- Value of `yotsutaniExponent` at `α = 0`. -/
@[simp]
theorem yotsutaniExponent_zero : yotsutaniExponent 0 = 2 :=
  yotsutaniExponent_of_le_half (by norm_num)

/-- Value of `yotsutaniExponent` at `α = 1`. -/
theorem yotsutaniExponent_one : yotsutaniExponent 1 = ⊤ :=
  yotsutaniExponent_of_one_le le_rfl

/-- `yotsutaniExponent α` is always at least `2`. -/
theorem two_le_yotsutaniExponent (α : ℝ) : 2 ≤ yotsutaniExponent α := by
  by_cases h1 : α ≤ 1 / 2
  · rw [yotsutaniExponent_of_le_half h1]
  · by_cases h2 : α < 1
    · rw [yotsutaniExponent_of_half_lt_lt_one (lt_of_not_ge h1) h2]
      have hle : (2 : ℝ) ≤ 1 / (1 - α) := by
        rw [le_div_iff₀ (by linarith)]
        linarith
      simpa using ENNReal.ofReal_le_ofReal hle
    · rw [yotsutaniExponent_of_one_le (le_of_not_gt h2)]
      exact le_top

/-- `yotsutaniExponent α` is always at least `1`. -/
theorem one_le_yotsutaniExponent (α : ℝ) : 1 ≤ yotsutaniExponent α :=
  one_le_two.trans (two_le_yotsutaniExponent α)

/-- `yotsutaniExponent` is monotone on `ℝ`. -/
theorem yotsutaniExponent_monotone : Monotone yotsutaniExponent := by
  intro α β hαβ
  by_cases hβ1 : 1 ≤ β
  · rw [yotsutaniExponent_of_one_le hβ1]; exact le_top
  have hβlt : β < 1 := lt_of_not_ge hβ1
  have hαlt : α < 1 := hαβ.trans_lt hβlt
  by_cases hαhalf : α ≤ 1 / 2
  · rw [yotsutaniExponent_of_le_half hαhalf]
    exact two_le_yotsutaniExponent β
  have hαgt : 1 / 2 < α := lt_of_not_ge hαhalf
  have hβgt : 1 / 2 < β := hαgt.trans_le hαβ
  rw [yotsutaniExponent_of_half_lt_lt_one hαgt hαlt,
    yotsutaniExponent_of_half_lt_lt_one hβgt hβlt]
  refine ENNReal.ofReal_le_ofReal ?_
  exact div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)

/-- `yotsutaniExponent α ≠ ⊤` if and only if `α < 1`. -/
theorem yotsutaniExponent_ne_top_iff {α : ℝ} : yotsutaniExponent α ≠ ⊤ ↔ α < 1 := by
  constructor
  · intro h
    by_contra! hge
    exact h (yotsutaniExponent_of_one_le hge)
  · intro hlt
    by_cases h1 : α ≤ 1 / 2
    · rw [yotsutaniExponent_of_le_half h1]; exact ENNReal.ofNat_ne_top
    · rw [yotsutaniExponent_of_half_lt_lt_one (lt_of_not_ge h1) hlt]
      exact ENNReal.ofReal_ne_top

end Exponent

/-! ### Yotsutani potential families and compact sublevel hypothesis -/

section Families

/-- A time-dependent extended-real potential family `φ : ℝ → H → EReal` satisfies Yotsutani's
(1979) assumptions on `[0, T]` with exceptional null set `Z ⊆ (0, T]` and exponent `α ∈ [0, 1]`
when each slice `φ t` (`t ∈ [0, T] \ Z`) is proper, lower semicontinuous, and convex, and on every
bounded ball `closedBall 0 r` the time variation of effective domains and energy levels is
controlled by an absolutely continuous function `g` with `g' ∈ L^{p(α)}(0, T)` and a bounded
variation function `h` on `[0, T]`. -/
structure IsYotsutaniPotentialFamily {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (T : ℝ) (Z : Set ℝ) (α : ℝ) (φ : ℝ → H → EReal) : Prop where
  /-- Time horizon `T` is strictly positive. -/
  T_pos : 0 < T
  /-- Power exponent `α` lies in `[0, 1]`. -/
  alpha_mem : α ∈ Icc 0 1
  /-- Exceptional null set `Z` lies in `(0, T]`, so `0 ∉ Z`. -/
  null_subset : Z ⊆ Ioc 0 T
  /-- Exceptional set `Z` has Lebesgue measure zero. -/
  measure_null : volume Z = 0
  /-- Every slice off `Z` avoids `⊥` everywhere. -/
  ne_bot : ∀ t ∈ Icc 0 T \ Z, ∀ w : H, φ t w ≠ ⊥
  /-- Every slice off `Z` has nonempty effective domain. -/
  proper_nonempty : ∀ t ∈ Icc 0 T \ Z, ∃ w : H, φ t w ≠ ⊤
  /-- Every slice off `Z` is lower semicontinuous. -/
  lsc : ∀ t ∈ Icc 0 T \ Z, LowerSemicontinuous (φ t)
  /-- Every slice off `Z` has convex real epigraph. -/
  convex_epigraph : ∀ t ∈ Icc 0 T \ Z, Convex ℝ {p : H × ℝ | φ t p.1 ≤ p.2}
  /-- Yotsutani time-regularity of effective domains and energy values on bounded balls. -/
  regularity : ∀ r : ℝ, 0 < r → ∃ K > 0, ∃ g h : ℝ → ℝ,
    AbsolutelyContinuousOnInterval g 0 T ∧
    MemLp (deriv g) (yotsutaniExponent α) (volume.restrict (Ioo 0 T)) ∧
    BoundedVariationOn h (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T \ Z, ∀ w ∈ {x : H | φ t x ≠ ⊤} ∩ Metric.closedBall (0 : H) r,
      0 ≤ (φ t w).toReal + K ∧
      ∀ s ∈ Icc t T \ Z, ∃ w' : H, φ s w' ≠ ⊤ ∧
        ‖w' - w‖ ≤ |g s - g t| * ((φ t w).toReal + K) ^ α ∧
        (φ s w').toReal ≤ (φ t w).toReal + |h s - h t| * ((φ t w).toReal + K)

/-- Conjunction characterization of `GradientFlow.IsYotsutaniPotentialFamily`. -/
theorem isYotsutaniPotentialFamily_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {T : ℝ} {Z : Set ℝ} {α : ℝ} {φ : ℝ → H → EReal} :
    IsYotsutaniPotentialFamily T Z α φ ↔
      0 < T ∧ α ∈ Icc 0 1 ∧ Z ⊆ Ioc 0 T ∧ volume Z = 0 ∧
      (∀ t ∈ Icc 0 T \ Z, ∀ w : H, φ t w ≠ ⊥) ∧
      (∀ t ∈ Icc 0 T \ Z, ∃ w : H, φ t w ≠ ⊤) ∧
      (∀ t ∈ Icc 0 T \ Z, LowerSemicontinuous (φ t)) ∧
      (∀ t ∈ Icc 0 T \ Z, Convex ℝ {p : H × ℝ | φ t p.1 ≤ p.2}) ∧
      (∀ r : ℝ, 0 < r → ∃ K > 0, ∃ g h : ℝ → ℝ,
        AbsolutelyContinuousOnInterval g 0 T ∧
        MemLp (deriv g) (yotsutaniExponent α) (volume.restrict (Ioo 0 T)) ∧
        BoundedVariationOn h (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T \ Z, ∀ w ∈ {x : H | φ t x ≠ ⊤} ∩ Metric.closedBall (0 : H) r,
          0 ≤ (φ t w).toReal + K ∧
          ∀ s ∈ Icc t T \ Z, ∃ w' : H, φ s w' ≠ ⊤ ∧
            ‖w' - w‖ ≤ |g s - g t| * ((φ t w).toReal + K) ^ α ∧
            (φ s w').toReal ≤ (φ t w).toReal + |h s - h t| * ((φ t w).toReal + K)) :=
  ⟨fun h ↦ ⟨h.T_pos, h.alpha_mem, h.null_subset, h.measure_null, h.ne_bot, h.proper_nonempty,
      h.lsc, h.convex_epigraph, h.regularity⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

namespace IsYotsutaniPotentialFamily

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : ℝ} {Z : Set ℝ} {α : ℝ} {φ ψ : ℝ → H → EReal}

/-- Initial time `0` belongs to `[0, T] \ Z`. -/
theorem zero_mem_sdiff (h : IsYotsutaniPotentialFamily T Z α φ) : 0 ∈ Icc 0 T \ Z :=
  ⟨⟨le_rfl, h.T_pos.le⟩, fun hz ↦ (h.null_subset hz).1.false⟩

/-- Almost every `t ∈ (0, T)` belongs to `[0, T] \ Z`. -/
theorem ae_mem_sdiff (h : IsYotsutaniPotentialFamily T Z α φ) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), t ∈ Icc 0 T \ Z := by
  have hz : ∀ᵐ t ∂volume.restrict (Ioo 0 T), t ∉ Z :=
    ae_restrict_of_ae (ae_iff.2 (by simpa [Classical.not_not] using h.measure_null))
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hz] with t ht htz
  exact ⟨Ioo_subset_Icc_self ht, htz⟩

/-- For every `t ∈ [0, T] \ Z`, the effective domain `{x | φ t x ≠ ⊤}` is convex. -/
theorem convex_effectiveDomain (h : IsYotsutaniPotentialFamily T Z α φ) {t : ℝ}
    (ht : t ∈ Icc 0 T \ Z) : Convex ℝ {x : H | φ t x ≠ ⊤} :=
  convex_setOf_ne_top (h.convex_epigraph t ht)

/-- Congruence of `IsYotsutaniPotentialFamily` under slicewise equality on `[0, T] \ Z`. -/
theorem congr_on (h : IsYotsutaniPotentialFamily T Z α φ)
    (heq : ∀ t ∈ Icc 0 T \ Z, ∀ x : H, φ t x = ψ t x) :
    IsYotsutaniPotentialFamily T Z α ψ where
  T_pos := h.T_pos
  alpha_mem := h.alpha_mem
  null_subset := h.null_subset
  measure_null := h.measure_null
  ne_bot t ht w := by simpa only [heq t ht w] using h.ne_bot t ht w
  proper_nonempty t ht := by
    obtain ⟨w, hw⟩ := h.proper_nonempty t ht
    exact ⟨w, by simpa only [heq t ht w] using hw⟩
  lsc t ht := (funext fun x ↦ (heq t ht x).symm : ψ t = φ t) ▸ h.lsc t ht
  convex_epigraph t ht := by
    simpa only [funext fun x ↦ heq t ht x] using h.convex_epigraph t ht
  regularity r hr := by
    obtain ⟨K, hK, g, fh, hg_ac, hg_lp, hfh_bv, hreg⟩ := h.regularity r hr
    refine ⟨K, hK, g, fh, hg_ac, hg_lp, hfh_bv, fun t ht w hw ↦ ?_⟩
    have hw' : w ∈ {x : H | φ t x ≠ ⊤} ∩ Metric.closedBall (0 : H) r :=
      ⟨fun h ↦ hw.1 (by simpa only [mem_ofPred_eq, heq t ht w] using h), hw.2⟩
    obtain ⟨hnn, hstep⟩ := hreg t ht w hw'
    refine ⟨by simpa only [← heq t ht w] using hnn, fun s hs ↦ ?_⟩
    have hs0 : s ∈ Icc 0 T \ Z := ⟨⟨ht.1.1.trans hs.1.1, hs.1.2⟩, hs.2⟩
    obtain ⟨w', hw'_top, hw'_dist, hw'_val⟩ := hstep s hs
    refine ⟨w', by simpa only [← heq s hs0 w'] using hw'_top,
      by simpa only [← heq t ht w] using hw'_dist,
      by simpa only [← heq s hs0 w', ← heq t ht w] using hw'_val⟩

/-- Congruence equivalence of `IsYotsutaniPotentialFamily` under equality on `[0, T] \ Z`. -/
theorem congr_on_iff (heq : ∀ t ∈ Icc 0 T \ Z, ∀ x : H, φ t x = ψ t x) :
    IsYotsutaniPotentialFamily T Z α φ ↔ IsYotsutaniPotentialFamily T Z α ψ :=
  ⟨fun h ↦ h.congr_on heq, fun h ↦ h.congr_on fun t ht x ↦ (heq t ht x).symm⟩

end IsYotsutaniPotentialFamily

/-- Compactness of sublevel sets intersected with closed balls on `[0, T] \ Z` (the
Guillaume–Syam hypothesis for weak-to-uniform complete continuity of the solution map). -/
def HasCompactSublevelOnBounded {H : Type*} [NormedAddCommGroup H]
    (T : ℝ) (Z : Set ℝ) (φ : ℝ → H → EReal) : Prop :=
  ∀ t ∈ Icc 0 T \ Z, ∀ M R : ℝ, IsCompact {w : H | φ t w ≤ (M : EReal) ∧ ‖w‖ ≤ R}

/-- Defining formula for `GradientFlow.HasCompactSublevelOnBounded`. -/
theorem hasCompactSublevelOnBounded_def {H : Type*} [NormedAddCommGroup H]
    (T : ℝ) (Z : Set ℝ) (φ : ℝ → H → EReal) :
    HasCompactSublevelOnBounded T Z φ =
      (∀ t ∈ Icc 0 T \ Z, ∀ M R : ℝ, IsCompact {w : H | φ t w ≤ (M : EReal) ∧ ‖w‖ ≤ R}) := rfl

/-- Simplification equivalence for `GradientFlow.HasCompactSublevelOnBounded`. -/
@[simp, grind =]
theorem hasCompactSublevelOnBounded_iff {H : Type*} [NormedAddCommGroup H]
    {T : ℝ} {Z : Set ℝ} {φ : ℝ → H → EReal} :
    HasCompactSublevelOnBounded T Z φ ↔
      ∀ t ∈ Icc 0 T \ Z, ∀ M R : ℝ, IsCompact {w : H | φ t w ≤ (M : EReal) ∧ ‖w‖ ≤ R} :=
  Iff.rfl

/-- Extraction accessor for `GradientFlow.HasCompactSublevelOnBounded`. -/
theorem HasCompactSublevelOnBounded.isCompact {H : Type*} [NormedAddCommGroup H]
    {T : ℝ} {Z : Set ℝ} {φ : ℝ → H → EReal} (h : HasCompactSublevelOnBounded T Z φ)
    {t : ℝ} (ht : t ∈ Icc 0 T \ Z) (M R : ℝ) :
    IsCompact {w : H | φ t w ≤ (M : EReal) ∧ ‖w‖ ≤ R} :=
  h t ht M R

/-- In any proper normed space (such as a finite-dimensional real normed space), lower
semicontinuity of every slice `φ t` (`t ∈ [0, T] \ Z`) implies `HasCompactSublevelOnBounded`. -/
theorem hasCompactSublevelOnBounded_of_properSpace {H : Type*} [NormedAddCommGroup H]
    [ProperSpace H] {T : ℝ} {Z : Set ℝ} {φ : ℝ → H → EReal}
    (hlsc : ∀ t ∈ Icc 0 T \ Z, LowerSemicontinuous (φ t)) :
    HasCompactSublevelOnBounded T Z φ := by
  intro t ht M R
  have hcl : IsClosed {w : H | φ t w ≤ (M : EReal)} := (hlsc t ht).isClosed_preimage (M : EReal)
  convert (isCompact_closedBall (0 : H) R).inter_left hcl using 1
  ext w
  simp [Metric.mem_closedBall, dist_zero_right, and_comm]

end Families

/-! ### Nonautonomous subdifferential strong solutions -/

section Solutions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A curve `v : ℝ → H` is a *strong solution* on `[0, T]` to the nonautonomous subdifferential
inclusion `v'(t) + ∂φ_t(v(t)) ∋ g(t)` with initial value `v(0) = v₀` if `v 0 = v₀`, `v` is
continuous on `[0, T]`, `v` is locally absolutely continuous on `(0, T)`, and for almost every
`t ∈ (0, T)`, `φ t (v t)` is finite and `v` admits a derivative `v'` at `t` with
`g t - v' ∈ subdifferential (innerₗ H) (φ t) (v t)`. -/
def IsNonautonomousSubdiffStrongSolution (φ : ℝ → H → EReal) (T : ℝ) (g : ℝ → H)
    (v₀ : H) (v : ℝ → H) : Prop :=
  v 0 = v₀ ∧ ContinuousOn v (Icc 0 T) ∧
    (∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → b < T → AbsolutelyContinuousOnInterval v a b) ∧
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      φ t (v t) ≠ ⊤ ∧ φ t (v t) ≠ ⊥ ∧
        ∃ v' : H, HasDerivAt v v' t ∧ g t - v' ∈ subdifferential (innerₗ H) (φ t) (v t)

/-- Defining equality for `GradientFlow.IsNonautonomousSubdiffStrongSolution`. -/
theorem isNonautonomousSubdiffStrongSolution_def (φ : ℝ → H → EReal) (T : ℝ) (g : ℝ → H)
    (v₀ : H) (v : ℝ → H) :
    IsNonautonomousSubdiffStrongSolution φ T g v₀ v =
      (v 0 = v₀ ∧ ContinuousOn v (Icc 0 T) ∧
        (∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → b < T → AbsolutelyContinuousOnInterval v a b) ∧
        ∀ᵐ t ∂volume.restrict (Ioo 0 T),
          φ t (v t) ≠ ⊤ ∧ φ t (v t) ≠ ⊥ ∧
            ∃ v' : H, HasDerivAt v v' t ∧ g t - v' ∈ subdifferential (innerₗ H) (φ t) (v t)) :=
  rfl

/-- Simplification equivalence for `GradientFlow.IsNonautonomousSubdiffStrongSolution`. -/
@[simp, grind =]
theorem isNonautonomousSubdiffStrongSolution_iff {φ : ℝ → H → EReal} {T : ℝ} {g : ℝ → H}
    {v₀ : H} {v : ℝ → H} :
    IsNonautonomousSubdiffStrongSolution φ T g v₀ v ↔
      v 0 = v₀ ∧ ContinuousOn v (Icc 0 T) ∧
        (∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → b < T → AbsolutelyContinuousOnInterval v a b) ∧
        ∀ᵐ t ∂volume.restrict (Ioo 0 T),
          φ t (v t) ≠ ⊤ ∧ φ t (v t) ≠ ⊥ ∧
            ∃ v' : H, HasDerivAt v v' t ∧ g t - v' ∈ subdifferential (innerₗ H) (φ t) (v t) :=
  Iff.rfl

namespace IsNonautonomousSubdiffStrongSolution

variable {φ : ℝ → H → EReal} {T : ℝ} {g : ℝ → H} {v₀ : H} {v : ℝ → H}

/-- A strong solution satisfies the initial condition `v 0 = v₀`. -/
theorem apply_zero (hv : IsNonautonomousSubdiffStrongSolution φ T g v₀ v) : v 0 = v₀ :=
  hv.1

/-- A strong solution is continuous on `[0, T]`. -/
theorem continuousOn (hv : IsNonautonomousSubdiffStrongSolution φ T g v₀ v) :
    ContinuousOn v (Icc 0 T) :=
  hv.2.1

/-- A strong solution is absolutely continuous on every compact subinterval `[a, b] ⊂ (0, T)`. -/
theorem locally_absolutelyContinuous (hv : IsNonautonomousSubdiffStrongSolution φ T g v₀ v)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < T) :
    AbsolutelyContinuousOnInterval v a b :=
  hv.2.2.1 ha hab hb

/-- Almost everywhere on `(0, T)`, a strong solution lies in the effective domain of `φ t` and
avoids `⊥`. -/
theorem ae_mem_effectiveDomain (hv : IsNonautonomousSubdiffStrongSolution φ T g v₀ v) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), φ t (v t) ≠ ⊤ ∧ φ t (v t) ≠ ⊥ := by
  filter_upwards [hv.2.2.2] with t ht
  exact ⟨ht.1, ht.2.1⟩

/-- Almost everywhere on `(0, T)`, a strong solution has a derivative satisfying the subdifferential
inclusion. -/
theorem ae_hasDerivAt_subdifferential (hv : IsNonautonomousSubdiffStrongSolution φ T g v₀ v) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∃ v' : H, HasDerivAt v v' t ∧ g t - v' ∈ subdifferential (innerₗ H) (φ t) (v t) := by
  filter_upwards [hv.2.2.2] with t ht
  exact ht.2.2

/-- Almost everywhere on `(0, T)`, a strong solution is differentiable. -/
theorem ae_differentiableAt (hv : IsNonautonomousSubdiffStrongSolution φ T g v₀ v) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), DifferentiableAt ℝ v t := by
  filter_upwards [hv.ae_hasDerivAt_subdifferential] with t ⟨_, hderiv, _⟩
  exact hderiv.differentiableAt

/-- Almost everywhere on `(0, T)`, `g t - deriv v t ∈ subdifferential (innerₗ H) (φ t) (v t)`. -/
theorem ae_sub_deriv_mem_subdifferential (hv : IsNonautonomousSubdiffStrongSolution φ T g v₀ v) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      g t - deriv v t ∈ subdifferential (innerₗ H) (φ t) (v t) := by
  filter_upwards [hv.ae_hasDerivAt_subdifferential] with t ⟨v', hderiv, hmem⟩
  rwa [hderiv.deriv]

/-- Strong solutions are invariant under modifying the forcing `g` on a null subset of `(0, T)`. -/
theorem congr_ae {g₁ g₂ : ℝ → H} (hg : g₁ =ᵐ[volume.restrict (Ioo 0 T)] g₂)
    (hv : IsNonautonomousSubdiffStrongSolution φ T g₁ v₀ v) :
    IsNonautonomousSubdiffStrongSolution φ T g₂ v₀ v := by
  refine ⟨hv.1, hv.2.1, hv.2.2.1, ?_⟩
  filter_upwards [hv.2.2.2, hg] with t ht hgt
  refine ⟨ht.1, ht.2.1, ?_⟩
  obtain ⟨v', hderiv, hmem⟩ := ht.2.2
  exact ⟨v', hderiv, hgt ▸ hmem⟩

/-- Equivalence of `IsNonautonomousSubdiffStrongSolution` under a.e. equality of forcings on
`(0, T)`. -/
theorem congr_ae_iff {g₁ g₂ : ℝ → H} (hg : g₁ =ᵐ[volume.restrict (Ioo 0 T)] g₂) :
    IsNonautonomousSubdiffStrongSolution φ T g₁ v₀ v ↔
      IsNonautonomousSubdiffStrongSolution φ T g₂ v₀ v :=
  ⟨fun hv ↦ hv.congr_ae hg, fun hv ↦ hv.congr_ae hg.symm⟩

end IsNonautonomousSubdiffStrongSolution

end Solutions

/-! ### Stability, uniqueness, and a priori energy bounds -/

section UniquenessAndEnergy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma ae_deriv_half_norm_sq_sub_le {φ : ℝ → H → EReal} {T a b : ℝ} {g₁ g₂ : ℝ → H}
    {v₀₁ v₀₂ : H} {v₁ v₂ : ℝ → H}
    (hv₁ : IsNonautonomousSubdiffStrongSolution φ T g₁ v₀₁ v₁)
    (hv₂ : IsNonautonomousSubdiffStrongSolution φ T g₂ v₀₂ v₂)
    (ha : 0 < a) (hb : b < T) :
    ∀ᵐ t ∂volume.restrict (Ioc a b),
      deriv (fun s ↦ ‖v₁ s - v₂ s‖ ^ 2 / 2) t ≤ ⟪v₁ t - v₂ t, g₁ t - g₂ t⟫_ℝ := by
  have hsub : Ioc a b ⊆ Ioo 0 T := fun t ht ↦ ⟨ha.trans ht.1, ht.2.trans_lt hb⟩
  have h1 := ae_mono (Measure.restrict_mono hsub le_rfl) hv₁.ae_hasDerivAt_subdifferential
  have h2 := ae_mono (Measure.restrict_mono hsub le_rfl) hv₂.ae_hasDerivAt_subdifferential
  filter_upwards [h1, h2] with t ⟨v₁', hd₁, hm₁⟩ ⟨v₂', hd₂, hm₂⟩
  have hdf : HasDerivAt (fun s ↦ ‖v₁ s - v₂ s‖ ^ 2 / 2) ⟪v₁ t - v₂ t, v₁' - v₂'⟫_ℝ t :=
    ((hd₁.sub hd₂).norm_sq.div_const 2).congr_deriv
      (by change (2 * ⟪v₁ t - v₂ t, v₁' - v₂'⟫_ℝ) / 2 = _; ring)
  rw [hdf.deriv]
  have hmono := apply_le_apply_of_mem_subdifferential (innerₗ H) hm₁ hm₂
  simp only [innerₗ_apply_apply, show v₂ t - v₁ t = -(v₁ t - v₂ t) by abel,
    inner_neg_left, inner_sub_right] at hmono
  rw [inner_sub_right, inner_sub_right]
  linarith

private lemma ac_half_norm_sq_sub {φ : ℝ → H → EReal} {T a b : ℝ} {g₁ g₂ : ℝ → H}
    {v₀₁ v₀₂ : H} {v₁ v₂ : ℝ → H}
    (hv₁ : IsNonautonomousSubdiffStrongSolution φ T g₁ v₀₁ v₁)
    (hv₂ : IsNonautonomousSubdiffStrongSolution φ T g₂ v₀₂ v₂)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < T) :
    AbsolutelyContinuousOnInterval (fun s ↦ ‖v₁ s - v₂ s‖ ^ 2 / 2) a b :=
  AbsolutelyContinuousOnInterval.comp_of_contDiffAt
    (AbsolutelyContinuousOnInterval.sub (hv₁.locally_absolutelyContinuous ha hab hb)
      (hv₂.locally_absolutelyContinuous ha hab hb))
    fun _ _ ↦ ((contDiff_norm_sq ℝ).div_const 2).contDiffAt

private lemma norm_sub_le_of_le_interior {φ : ℝ → H → EReal} {T a b : ℝ} {g : ℝ → H}
    {v₀₁ v₀₂ : H} {v₁ v₂ : ℝ → H}
    (hv₁ : IsNonautonomousSubdiffStrongSolution φ T g v₀₁ v₁)
    (hv₂ : IsNonautonomousSubdiffStrongSolution φ T g v₀₂ v₂)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < T) :
    ‖v₁ b - v₂ b‖ ≤ ‖v₁ a - v₂ a‖ := by
  have hac := ac_half_norm_sq_sub hv₁ hv₂ ha hab hb
  have hd_le : ∀ᵐ t ∂volume.restrict (Ioc a b),
      deriv (fun s ↦ ‖v₁ s - v₂ s‖ ^ 2 / 2) t ≤ 0 := by
    filter_upwards [ae_deriv_half_norm_sq_sub_le hv₁ hv₂ ha hb] with t ht
    simpa only [sub_self, inner_zero_right] using ht
  have hint_le : ‖v₁ b - v₂ b‖ ^ 2 / 2 - ‖v₁ a - v₂ a‖ ^ 2 / 2 ≤ 0 := by
    rw [← hac.integral_deriv_eq_sub, intervalIntegral.integral_of_le hab]
    exact integral_nonpos_of_ae hd_le
  nlinarith [norm_nonneg (v₁ b - v₂ b), norm_nonneg (v₁ a - v₂ a)]

private lemma norm_sub_le_of_le_right_lt {φ : ℝ → H → EReal} {T s b : ℝ} {g : ℝ → H}
    {v₀₁ v₀₂ : H} {v₁ v₂ : ℝ → H}
    (hv₁ : IsNonautonomousSubdiffStrongSolution φ T g v₀₁ v₁)
    (hv₂ : IsNonautonomousSubdiffStrongSolution φ T g v₀₂ v₂)
    (hs : 0 ≤ s) (hsb : s ≤ b) (hb : b < T) :
    ‖v₁ b - v₂ b‖ ≤ ‖v₁ s - v₂ s‖ := by
  rcases hsb.eq_or_lt with h_eq | hlt
  · rw [h_eq]
  rcases hs.eq_or_lt with hs0 | hs_pos
  · rw [← hs0]
    have h0 : ContinuousWithinAt (fun r ↦ ‖v₁ r - v₂ r‖) (Ioo 0 b) 0 :=
      ((hv₁.continuousOn.sub hv₂.continuousOn).norm 0 ⟨le_rfl, (hs0 ▸ hlt.trans hb).le⟩).mono
        fun r hr ↦ ⟨hr.1.le, (hr.2.trans hb).le⟩
    have hne : (𝓝[Ioo 0 b] 0).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (hs0 ▸ hlt).ne]
      exact ⟨le_rfl, (hs0 ▸ hlt).le⟩
    exact le_of_tendsto_of_tendsto tendsto_const_nhds h0.tendsto <|
      eventually_nhdsWithin_of_forall fun a ha ↦ norm_sub_le_of_le_interior hv₁ hv₂ ha.1 ha.2.le hb
  · exact norm_sub_le_of_le_interior hv₁ hv₂ hs_pos hsb hb

/-- **Monotone contraction between strong solutions.** For any two strong solutions `v₁, v₂` on
`[0, T]` with the same potential family `φ` and forcing `g`, `t ↦ ‖v₁ t - v₂ t‖` is antitone
on `[0, T]`. -/
theorem IsNonautonomousSubdiffStrongSolution.norm_sub_le_of_le {φ : ℝ → H → EReal} {T : ℝ}
    {g : ℝ → H} {v₀₁ v₀₂ : H} {v₁ v₂ : ℝ → H}
    (hv₁ : IsNonautonomousSubdiffStrongSolution φ T g v₀₁ v₁)
    (hv₂ : IsNonautonomousSubdiffStrongSolution φ T g v₀₂ v₂)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ‖v₁ t - v₂ t‖ ≤ ‖v₁ s - v₂ s‖ := by
  rcases hst.eq_or_lt with h_eq | hlt
  · rw [h_eq]
  rcases ht.eq_or_lt with htT | ht_lt
  · rw [htT]
    have hT : ContinuousWithinAt (fun r ↦ ‖v₁ r - v₂ r‖) (Ioo s T) T :=
      ((hv₁.continuousOn.sub hv₂.continuousOn).norm T ⟨hs.trans (htT ▸ hlt).le, le_rfl⟩).mono
        fun r hr ↦ ⟨hs.trans hr.1.le, hr.2.le⟩
    have hne : (𝓝[Ioo s T] T).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (htT ▸ hlt).ne]
      exact ⟨(htT ▸ hlt).le, le_rfl⟩
    exact le_of_tendsto_of_tendsto hT.tendsto tendsto_const_nhds <|
      eventually_nhdsWithin_of_forall fun b hb ↦
        norm_sub_le_of_le_right_lt hv₁ hv₂ hs hb.1.le hb.2
  · exact norm_sub_le_of_le_right_lt hv₁ hv₂ hs hst ht_lt

/-- Squared contraction between two strong solutions sharing `(φ, T, g)`. -/
theorem IsNonautonomousSubdiffStrongSolution.norm_sub_sq_le {φ : ℝ → H → EReal} {T : ℝ}
    {g : ℝ → H} {v₀₁ v₀₂ : H} {v₁ v₂ : ℝ → H}
    (hv₁ : IsNonautonomousSubdiffStrongSolution φ T g v₀₁ v₁)
    (hv₂ : IsNonautonomousSubdiffStrongSolution φ T g v₀₂ v₂)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖v₁ t - v₂ t‖ ^ 2 ≤ ‖v₀₁ - v₀₂‖ ^ 2 := by
  have hle := hv₁.norm_sub_le_of_le hv₂ le_rfl ht.1 ht.2
  rw [hv₁.apply_zero, hv₂.apply_zero] at hle
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- Contraction bound relative to initial data between two strong solutions sharing `(φ, T, g)`. -/
theorem IsNonautonomousSubdiffStrongSolution.norm_sub_le {φ : ℝ → H → EReal} {T : ℝ}
    {g : ℝ → H} {v₀₁ v₀₂ : H} {v₁ v₂ : ℝ → H}
    (hv₁ : IsNonautonomousSubdiffStrongSolution φ T g v₀₁ v₁)
    (hv₂ : IsNonautonomousSubdiffStrongSolution φ T g v₀₂ v₂)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖v₁ t - v₂ t‖ ≤ ‖v₀₁ - v₀₂‖ := by
  simpa only [hv₁.apply_zero, hv₂.apply_zero] using
    hv₁.norm_sub_le_of_le hv₂ le_rfl ht.1 ht.2

/-- **Uniqueness of strong solutions on `[0, T]`.** Any two strong solutions of the same
nonautonomous subdifferential inclusion `(φ, T, g, v₀)` coincide everywhere on `[0, T]`. -/
theorem IsNonautonomousSubdiffStrongSolution.eq_of_eq {φ : ℝ → H → EReal} {T : ℝ}
    {g : ℝ → H} {v₀ : H} {v₁ v₂ : ℝ → H}
    (hv₁ : IsNonautonomousSubdiffStrongSolution φ T g v₀ v₁)
    (hv₂ : IsNonautonomousSubdiffStrongSolution φ T g v₀ v₂) :
    ∀ t ∈ Icc 0 T, v₁ t = v₂ t := fun t ht ↦ by
  have hle := hv₁.norm_sub_le hv₂ ht
  rw [sub_self, norm_zero] at hle
  exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hle (norm_nonneg _)))

private lemma norm_sub_le_add_integral_right_lt {φ : ℝ → H → EReal} {T b : ℝ} {g₁ g₂ : ℝ → H}
    {v₀₁ v₀₂ : H} {v₁ v₂ : ℝ → H}
    (hv₁ : IsNonautonomousSubdiffStrongSolution φ T g₁ v₀₁ v₁)
    (hv₂ : IsNonautonomousSubdiffStrongSolution φ T g₂ v₀₂ v₂)
    (hg : IntegrableOn (fun s ↦ ‖g₁ s - g₂ s‖) (Ioo 0 T) volume)
    (hb0 : 0 < b) (hbT : b < T) :
    ‖v₁ b - v₂ b‖ ≤ ‖v₀₁ - v₀₂‖ + ∫ s in Ioc 0 b, ‖g₁ s - g₂ s‖ := by
  set u : ℝ → ℝ := fun s ↦ ‖v₁ s - v₂ s‖
  set d : ℝ → ℝ := fun s ↦ ‖g₁ s - g₂ s‖
  have hd_ioc : IntegrableOn d (Ioc 0 b) volume := by
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc]
    exact hg.mono_set (Ioo_subset_Ioo_right hbT.le)
  have h_ab : ∀ a ∈ Ioo 0 b, u b ≤ u a + ∫ s in Ioc 0 b, d s := fun a ha ↦ by
    have hu_cont : ContinuousOn u (Icc a b) :=
      (hv₁.continuousOn.sub hv₂.continuousOn).norm.mono (Icc_subset_Icc ha.1.le hbT.le)
    have hd_ab : IntegrableOn d (Icc a b) volume :=
      hg.mono_set fun s hs ↦ ⟨ha.1.trans_le hs.1, hs.2.trans_lt hbT⟩
    have hle : ∀ t ∈ Icc a b, u t ^ 2 / 2 ≤ u a ^ 2 / 2 + ∫ s in a..t, d s * u s := fun t ht ↦ by
      have hac := ac_half_norm_sq_sub hv₁ hv₂ ha.1 ht.1 (ht.2.trans_lt hbT)
      have hint_du : IntervalIntegrable (fun s ↦ d s * u s) volume a t := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
        refine ((hd_ab.mono_set (Icc_subset_Icc_right ht.2)).mul_const (max M 0)).mono'
          ((hd_ab.aestronglyMeasurable.mono_measure
            (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl)).mul
            ((hu_cont.mono (Icc_subset_Icc_right ht.2)).aestronglyMeasurable measurableSet_Icc))
          ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [norm_mul, Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _)]
        have hMs : ‖v₁ s - v₂ s‖ ≤ M := by
          have := hM s ⟨hs.1, hs.2.trans ht.2⟩
          dsimp only [u] at this
          rwa [Real.norm_of_nonneg (norm_nonneg _)] at this
        exact mul_le_mul_of_nonneg_left (hMs.trans (le_max_left M 0)) (norm_nonneg _)
      have hd_le : ∀ᵐ s ∂volume.restrict (Icc a t),
          deriv (fun r ↦ u r ^ 2 / 2) s ≤ d s * u s := by
        rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
        filter_upwards [ae_deriv_half_norm_sq_sub_le hv₁ hv₂ ha.1 (ht.2.trans_lt hbT)] with s hs
        calc deriv (fun r ↦ u r ^ 2 / 2) s ≤ ⟪v₁ s - v₂ s, g₁ s - g₂ s⟫_ℝ := hs
          _ ≤ ‖v₁ s - v₂ s‖ * ‖g₁ s - g₂ s‖ := real_inner_le_norm _ _
          _ = d s * u s := mul_comm _ _
      have hint_diff := intervalIntegral.integral_mono_ae_restrict ht.1
        hac.intervalIntegrable_deriv hint_du hd_le
      rw [hac.integral_deriv_eq_sub] at hint_diff
      linarith
    have hbg := brezis_gronwall_le hu_cont (fun _ _ ↦ norm_nonneg _) (norm_nonneg _) hd_ab
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hle b ⟨ha.2.le, le_rfl⟩
    have hint_mono : (∫ s in a..b, d s) ≤ ∫ s in Ioc 0 b, d s := by
      rw [intervalIntegral.integral_of_le ha.2.le]
      exact setIntegral_mono_set hd_ioc (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (EventuallySubset.of_subset (Ioc_subset_Ioc_left ha.1.le))
    linarith
  have h0 : ContinuousWithinAt u (Ioo 0 b) 0 :=
    ((hv₁.continuousOn.sub hv₂.continuousOn).norm 0 ⟨le_rfl, (hb0.trans hbT).le⟩).mono
      fun r hr ↦ ⟨hr.1.le, (hr.2.trans hbT).le⟩
  have hne : (𝓝[Ioo 0 b] 0).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hb0.ne]
    exact ⟨le_rfl, hb0.le⟩
  simpa only [u, hv₁.apply_zero, hv₂.apply_zero] using
    le_of_tendsto_of_tendsto tendsto_const_nhds (h0.tendsto.add tendsto_const_nhds)
      (eventually_nhdsWithin_of_forall h_ab)

/-- **Stability of strong solutions under initial-data and forcing perturbations.** If `v₁, v₂` are
strong solutions of `(φ, T, g₁, v₀₁)` and `(φ, T, g₂, v₀₂)` with `‖g₁ - g₂‖ ∈ L¹(0, T)`, then
`‖v₁ t - v₂ t‖ ≤ ‖v₀₁ - v₀₂‖ + ∫ s in Ioc 0 t, ‖g₁ s - g₂ s‖` for all `t ∈ [0, T]`. -/
theorem IsNonautonomousSubdiffStrongSolution.norm_sub_le_add_integral {φ : ℝ → H → EReal} {T : ℝ}
    {g₁ g₂ : ℝ → H} {v₀₁ v₀₂ : H} {v₁ v₂ : ℝ → H}
    (hv₁ : IsNonautonomousSubdiffStrongSolution φ T g₁ v₀₁ v₁)
    (hv₂ : IsNonautonomousSubdiffStrongSolution φ T g₂ v₀₂ v₂)
    (hg : IntegrableOn (fun s ↦ ‖g₁ s - g₂ s‖) (Ioo 0 T) volume)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖v₁ t - v₂ t‖ ≤ ‖v₀₁ - v₀₂‖ + ∫ s in Ioc 0 t, ‖g₁ s - g₂ s‖ := by
  rcases ht.1.eq_or_lt with ht0 | ht0
  · rw [← ht0]; simp [hv₁.apply_zero, hv₂.apply_zero]
  rcases ht.2.eq_or_lt with htT | htT
  · rw [htT]
    have hd_ioc : IntegrableOn (fun s ↦ ‖g₁ s - g₂ s‖) (Ioc 0 T) volume := by
      rwa [IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc]
    have hT : ContinuousWithinAt (fun r ↦ ‖v₁ r - v₂ r‖) (Ioo 0 T) T :=
      ((hv₁.continuousOn.sub hv₂.continuousOn).norm T ⟨(ht0.trans_le ht.2).le, le_rfl⟩).mono
        fun r hr ↦ ⟨hr.1.le, hr.2.le⟩
    have hne : (𝓝[Ioo 0 T] T).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (ht0.trans_le ht.2).ne]
      exact ⟨(ht0.trans_le ht.2).le, le_rfl⟩
    refine le_of_tendsto_of_tendsto hT.tendsto tendsto_const_nhds
      (eventually_nhdsWithin_of_forall fun b hb ↦ ?_)
    have hb_le := norm_sub_le_add_integral_right_lt hv₁ hv₂ hg hb.1 hb.2
    have hint_mono : (∫ s in Ioc 0 b, ‖g₁ s - g₂ s‖) ≤ ∫ s in Ioc 0 T, ‖g₁ s - g₂ s‖ :=
      setIntegral_mono_set hd_ioc (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (EventuallySubset.of_subset (Ioc_subset_Ioc_right hb.2.le))
    linarith
  · exact norm_sub_le_add_integral_right_lt hv₁ hv₂ hg ht0 htT

/-- **A priori `L¹` energy bound.** If `0 ∈ ∂φ_t(0)` for a.e. `t ∈ (0, T)`, `g ∈ L¹(0, T; H)`,
and `v` is a strong solution of `(φ, T, g, v₀)`, then
`‖v t‖ ≤ ‖v₀‖ + ∫ s in Ioc 0 t, ‖g s‖` for all `t ∈ [0, T]`. -/
theorem IsNonautonomousSubdiffStrongSolution.norm_le_add_integral {φ : ℝ → H → EReal} {T : ℝ}
    {g : ℝ → H} {v₀ : H} {v : ℝ → H}
    (hzero : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (0 : H) ∈ subdifferential (innerₗ H) (φ t) 0)
    (hg : IntegrableOn g (Ioo 0 T) volume)
    (hv : IsNonautonomousSubdiffStrongSolution φ T g v₀ v)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖v t‖ ≤ ‖v₀‖ + ∫ s in Ioc 0 t, ‖g s‖ := by
  have hv_zero : IsNonautonomousSubdiffStrongSolution φ T 0 0 (fun _ ↦ 0) := by
    refine ⟨rfl, continuousOn_const, fun a b _ _ _ ↦ ?_, ?_⟩
    · exact (LipschitzWith.const (0 : H)).lipschitzOnWith.absolutelyContinuousOnInterval
    · filter_upwards [hzero] with s hs
      exact ⟨ne_top_of_mem_subdifferential (innerₗ H) hs,
        ne_bot_of_mem_subdifferential (innerₗ H) hs, 0, hasDerivAt_const s 0, by simpa using hs⟩
  have hgnorm : IntegrableOn (fun s ↦ ‖g s - (0 : ℝ → H) s‖) (Ioo 0 T) volume := by
    rw [IntegrableOn]; simpa only [Pi.zero_apply, sub_zero] using hg.norm
  simpa only [sub_zero, Pi.zero_apply] using hv.norm_sub_le_add_integral hv_zero hgnorm ht

/-- **A priori `L²` energy bound.** If `0 < T`, `0 ∈ ∂φ_t(0)` for a.e. `t ∈ (0, T)`,
`g ∈ L²(0, T; H)`, and `v` is a strong solution of `(φ, T, g, v₀)`, then
`‖v t‖ ≤ ‖v₀‖ + √T * ‖hg.toLp g‖` for all `t ∈ [0, T]`. -/
theorem IsNonautonomousSubdiffStrongSolution.norm_le_add_sqrt_mul_eLpNorm {φ : ℝ → H → EReal}
    {T : ℝ} (hT : 0 < T) {g : ℝ → H} {v₀ : H} {v : ℝ → H}
    (hzero : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (0 : H) ∈ subdifferential (innerₗ H) (φ t) 0)
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T)))
    (hv : IsNonautonomousSubdiffStrongSolution φ T g v₀ v)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖v t‖ ≤ ‖v₀‖ + Real.sqrt T * ‖hg.toLp g‖ := by
  let : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp⟩
  have h1 := hv.norm_le_add_integral hzero (hg.integrable one_le_two) ht
  have hsq_full : IntegrableOn (fun s ↦ ‖g s‖ ^ 2) (Ioo 0 T) volume := hg.norm.integrable_sq
  have hsq_t : IntervalIntegrable (fun s ↦ ‖g s‖ ^ 2) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1, IntegrableOn,
      ← restrict_Ioo_eq_restrict_Ioc]
    exact hsq_full.mono_set (Ioo_subset_Ioo_right ht.2)
  have hcs := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq ht.1 hsq_t
  rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1, sub_zero] at hcs
  have hsq_mono : (∫ s in Ioc 0 t, ‖g s‖ ^ 2) ≤ ∫ s in Ioo 0 T, ‖g s‖ ^ 2 := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact setIntegral_mono_set hsq_full (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (EventuallySubset.of_subset (Ioo_subset_Ioo_right ht.2))
  have hsq_lp : ∫ s in Ioo 0 T, ‖g s‖ ^ 2 = ‖hg.toLp g‖ ^ 2 := by
    have hinner : ∫ s in Ioo 0 T, ‖(hg.toLp g) s‖ ^ 2 = ‖hg.toLp g‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun s ↦
        (real_inner_self_eq_norm_sq ((hg.toLp g) s)).symm)
    rw [← hinner]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with s hs
    rw [hs]
  have hsqrt_lp : Real.sqrt (∫ s in Ioc 0 t, ‖g s‖ ^ 2) ≤ ‖hg.toLp g‖ := by
    calc Real.sqrt (∫ s in Ioc 0 t, ‖g s‖ ^ 2)
        ≤ Real.sqrt (‖hg.toLp g‖ ^ 2) := Real.sqrt_le_sqrt (hsq_mono.trans_eq hsq_lp)
      _ = ‖hg.toLp g‖ := Real.sqrt_sq (norm_nonneg _)
  have hprod : (∫ s in Ioc 0 t, ‖g s‖) ≤ Real.sqrt T * ‖hg.toLp g‖ :=
    hcs.trans (mul_le_mul (Real.sqrt_le_sqrt ht.2) hsqrt_lp (Real.sqrt_nonneg _)
      (Real.sqrt_pos.2 hT).le)
  linarith

/-- Corollary of `norm_le_add_sqrt_mul_eLpNorm` expressed directly with `eLpNorm`. -/
theorem IsNonautonomousSubdiffStrongSolution.norm_le_add_sqrt_mul_eLpNorm_toReal
    {φ : ℝ → H → EReal} {T : ℝ} (hT : 0 < T) {g : ℝ → H} {v₀ : H} {v : ℝ → H}
    (hzero : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (0 : H) ∈ subdifferential (innerₗ H) (φ t) 0)
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T)))
    (hv : IsNonautonomousSubdiffStrongSolution φ T g v₀ v)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖v t‖ ≤ ‖v₀‖ + Real.sqrt T * (eLpNorm g 2 (volume.restrict (Ioo 0 T))).toReal := by
  simpa only [Lp.norm_toLp] using hv.norm_le_add_sqrt_mul_eLpNorm hT hzero hg ht

end UniquenessAndEnergy

/-! ### Unconditional base-case and sharpness witnesses -/

section Witnesses

private lemma mem_subdifferential_half_norm_sq_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : H) :
    y ∈ subdifferential (innerₗ H) (fun z : H ↦ ((1 / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) x ↔ y = x := by
  rw [mem_subdifferential_coe_iff]
  simp only [innerₗ_apply_apply]
  constructor
  · intro h
    have hy := h y
    have hid : 1 / 2 * ‖x‖ ^ 2 + ⟪y - x, y⟫_ℝ - 1 / 2 * ‖y‖ ^ 2 = 1 / 2 * ‖x - y‖ ^ 2 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_sq_real]; ring
    have hsq : 1 / 2 * ‖x - y‖ ^ 2 ≤ 0 := by linarith
    exact (sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (x - y)]))).symm
  · rintro rfl z
    have hid : 1 / 2 * ‖z‖ ^ 2 - (1 / 2 * ‖y‖ ^ 2 + ⟪z - y, y⟫_ℝ) = 1 / 2 * ‖z - y‖ ^ 2 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_sq_real]; ring
    nlinarith [sq_nonneg ‖z - y‖]

private lemma zero_regularity_witness (T α : ℝ) :
    AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ (0 : ℝ)) 0 T ∧
      MemLp (deriv (fun _ : ℝ ↦ (0 : ℝ))) (yotsutaniExponent α) (volume.restrict (Ioo 0 T)) ∧
      BoundedVariationOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 T) := by
  refine ⟨(LipschitzWith.const 0).lipschitzOnWith.absolutelyContinuousOnInterval, ?_,
    monotoneOn_const.boundedVariationOn (C := 0) fun _ _ ↦ by simp⟩
  rw [show deriv (fun _ : ℝ ↦ (0 : ℝ)) = 0 from funext fun _ ↦ deriv_const _ _]
  exact MemLp.zero

/-- **Hilbert base-case Yotsutani witness.** On any real Hilbert space `H`, the constant quadratic
potential `φ t x = (1 / 2 * ‖x‖ ^ 2 : EReal)` satisfies `IsYotsutaniPotentialFamily T ∅ 0 φ`
for every `T > 0`. -/
theorem isYotsutaniPotentialFamily_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {T : ℝ} (hT : 0 < T) :
    IsYotsutaniPotentialFamily T ∅ 0
      (fun _ (x : H) ↦ ((1 / 2 * ‖x‖ ^ 2 : ℝ) : EReal)) where
  T_pos := hT
  alpha_mem := ⟨le_rfl, zero_le_one⟩
  null_subset := empty_subset _
  measure_null := measure_empty
  ne_bot _ _ _ := EReal.coe_ne_bot _
  proper_nonempty _ _ := ⟨0, EReal.coe_ne_top _⟩
  lsc _ _ :=
    (continuous_coe_real_ereal.comp ((continuous_norm.pow 2).const_mul (1 / 2))).lowerSemicontinuous
  convex_epigraph _ _ := by
    intro ⟨x, rx⟩ hx ⟨y, ry⟩ hy a b ha hb hab
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, EReal.coe_le_coe_iff] at hx hy ⊢
    have hpar : ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖y - x‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
        mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real,
        real_inner_comm y x]
      conv_rhs => rw [← mul_one (a * ‖x‖ ^ 2), ← mul_one (b * ‖y‖ ^ 2), ← hab]
      ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖y - x‖)]
  regularity _ _ := by
    obtain ⟨hg, hlp, hbv⟩ := zero_regularity_witness T 0
    refine ⟨1, one_pos, fun _ ↦ 0, fun _ ↦ 0, hg, hlp, hbv, fun _ _ w _ ↦ ?_⟩
    exact ⟨by rw [EReal.toReal_coe]; positivity,
      fun _ _ ↦ ⟨w, EReal.coe_ne_top _, by simp, by simp⟩⟩

/-- On `H = ℝ`, the quadratic potential `φ t x = (1 / 2 * x ^ 2 : EReal)` has compact sublevel sets
on bounded sets. -/
theorem hasCompactSublevelOnBounded_half_sq_real (T : ℝ) :
    HasCompactSublevelOnBounded T ∅ (fun _ (x : ℝ) ↦ ((1 / 2 * x ^ 2 : ℝ) : EReal)) :=
  hasCompactSublevelOnBounded_of_properSpace fun _ _ ↦
    (continuous_coe_real_ereal.comp ((continuous_pow 2).const_mul (1 / 2))).lowerSemicontinuous

private lemma duhamel_half_sq_eq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (v₀ : H) (g : ℝ → H) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) • v₀ + ∫ s in Ioc 0 t, Real.exp (-(t - s)) • g s =
      Real.exp (-t) • (v₀ + ∫ s in (0 : ℝ)..t, Real.exp s • g s) := by
  rw [intervalIntegral.integral_of_le ht, smul_add, ← integral_smul]
  congr 2; ext s; rw [smul_smul, ← Real.exp_add]; congr 2; ring

/-- Explicit Duhamel strong solution for `φ t x = (1 / 2 * ‖x‖ ^ 2 : EReal)` in any real Hilbert
space `H`. -/
theorem isNonautonomousSubdiffStrongSolution_duhamel_half_norm_sq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {T : ℝ} (hT : 0 < T)
    (v₀ : H) {g : ℝ → H} (hg : IntegrableOn g (Ioo 0 T) volume) :
    IsNonautonomousSubdiffStrongSolution
      (fun _ (x : H) ↦ ((1 / 2 * ‖x‖ ^ 2 : ℝ) : EReal)) T g v₀
      (fun t ↦ Real.exp (-t) • v₀ + ∫ s in Ioc 0 t, Real.exp (-(t - s)) • g s) := by
  set v : ℝ → H := fun t ↦ Real.exp (-t) • v₀ + ∫ s in Ioc 0 t, Real.exp (-(t - s)) • g s
  set w : ℝ → H := fun t ↦ Real.exp (-t) • (v₀ + ∫ s in (0 : ℝ)..t, Real.exp s • g s)
  have heqOn : EqOn v w (Icc 0 T) := fun t ht ↦ duhamel_half_sq_eq v₀ g ht.1
  have hint_exp : IntervalIntegrable (fun s ↦ Real.exp s • g s) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le, IntegrableOn,
      ← restrict_Ioo_eq_restrict_Ioc]
    refine (hg.norm.const_mul (Real.exp T)).mono'
      ((Real.continuous_exp.aestronglyMeasurable.mono_measure
        Measure.restrict_le_self).smul hg.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hs.2.le) (norm_nonneg _)
  have hw_ac : AbsolutelyContinuousOnInterval w 0 T :=
    (Real.contDiff_exp.comp contDiff_neg).contDiffOn.absolutelyContinuousOnInterval.smul
      ((LipschitzWith.const v₀).lipschitzOnWith.absolutelyContinuousOnInterval.add
        (hint_exp.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc))
  have hv_ac : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → b < T → AbsolutelyContinuousOnInterval v a b := by
    intro a b ha hab hb
    have hsub : uIcc a b ⊆ uIcc 0 T := by
      rw [uIcc_of_le hab, uIcc_of_le hT.le]; exact Icc_subset_Icc ha.le hb.le
    refine (hw_ac.mono hsub).congr fun t ht ↦ ?_
    rw [uIcc_of_le hab] at ht
    exact (heqOn ⟨ha.le.trans ht.1, ht.2.trans hb.le⟩).symm
  refine ⟨by simp [v], (uIcc_of_le hT.le ▸ hw_ac.continuousOn).congr heqOn, hv_ac, ?_⟩
  have hderiv_int := hint_exp.ae_hasDerivAt_integral
  rw [uIcc_of_le hT.le] at hderiv_int
  have hderiv_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, Real.exp s • g s) (Real.exp t • g t) t := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc.symm, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hderiv_int] with t ht hmem
    exact ht hmem 0 ⟨le_rfl, hT.le⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hderiv_ae] with t ht hdt
  refine ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _, g t - v t, ?_, ?_⟩
  · have hdw : HasDerivAt w (g t - w t) t := by
      have hprod := (by simpa using (hasDerivAt_neg t).exp :
        HasDerivAt (fun r ↦ Real.exp (-r)) (-Real.exp (-t)) t).smul (hdt.const_add v₀)
      refine hprod.congr_deriv ?_
      have hcancel : Real.exp (-t) • (Real.exp t • g t) = g t := by
        rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
      change Real.exp (-t) • (Real.exp t • g t) +
          (-Real.exp (-t)) • (v₀ + ∫ s in (0 : ℝ)..t, Real.exp s • g s) = g t - w t
      rw [hcancel, neg_smul]
      change g t + -w t = g t - w t
      abel
    rw [heqOn (Ioo_subset_Icc_self ht)]
    exact hdw.congr_of_eventuallyEq (Eventually.mono (isOpen_Ioo.mem_nhds ht)
      fun _ hr ↦ heqOn (Ioo_subset_Icc_self hr))
  · rw [sub_sub_cancel]; exact (mem_subdifferential_half_norm_sq_iff (v t) (v t)).2 rfl

private noncomputable def expKernel (t r : ℝ) : ℝ :=
  if r ≤ t then Real.exp (-(t - r)) else 0

private lemma memLp_expKernel {T : ℝ} (t : ℝ) :
    MemLp (expKernel t) 2 (volume.restrict (Ioo 0 T)) := by
  let : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp⟩
  have hmeas : StronglyMeasurable (expKernel t) :=
    StronglyMeasurable.ite measurableSet_Iic
      (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).stronglyMeasurable
      stronglyMeasurable_const
  refine MemLp.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun r ↦ ?_)
  dsimp only [expKernel]
  split_ifs with hrt
  · rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact Real.exp_le_one_iff.2 (by linarith)
  · simp

private lemma integral_expKernel_mul {T : ℝ} {t : ℝ} (ht : t ∈ Icc 0 T) (f : ℝ → ℝ) :
    ∫ r in Ioo 0 T, expKernel t r * f r = ∫ r in Ioc 0 t, Real.exp (-(t - r)) * f r := by
  have hsplit : ∫ r in Ioo 0 T, expKernel t r * f r =
      ∫ r in Ioc 0 T, (Ioc 0 t).indicator (fun r ↦ Real.exp (-(t - r)) * f r) r := by
    rw [restrict_Ioo_eq_restrict_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    by_cases hrt : r ≤ t
    · have hmem : r ∈ Ioc 0 t := ⟨hr.1, hrt⟩
      simp [expKernel, hrt, Set.indicator_of_mem hmem]
    · simp [expKernel, hrt]
  rw [hsplit, setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.2 (Ioc_subset_Ioc_right ht.2)]

private lemma norm_toLp_expKernel_sub_le {T s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ‖(memLp_expKernel (T := T) t).toLp (expKernel t) -
        (memLp_expKernel (T := T) s).toLp (expKernel s)‖ ≤
      Real.sqrt (T * |t - s| ^ 2 + |t - s|) := by
  have hle (a b : ℝ) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hab : a ≤ b) :
      ‖(memLp_expKernel (T := T) b).toLp (expKernel b) -
          (memLp_expKernel (T := T) a).toLp (expKernel a)‖ ^ 2 ≤
        T * (b - a) ^ 2 + (b - a) := by
    set μ := volume.restrict (Ioo 0 T)
    set Kb := (memLp_expKernel (T := T) b).toLp (expKernel b)
    set Ka := (memLp_expKernel (T := T) a).toLp (expKernel a)
    have hnorm : ‖Kb - Ka‖ ^ 2 = ∫ r, (expKernel b r - expKernel a r) ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub Kb Ka, (memLp_expKernel (T := T) b).coeFn_toLp,
        (memLp_expKernel (T := T) a).coeFn_toLp] with r hsub hrb hra
      rw [RCLike.inner_apply, conj_trivial, hsub, Pi.sub_apply, hrb, hra, sq]
    have hpt : ∀ r : ℝ, (expKernel b r - expKernel a r) ^ 2 ≤
        (b - a) ^ 2 + (Ioc a b).indicator (fun _ ↦ (1 : ℝ)) r := fun r ↦ by
      by_cases hra : r ≤ a
      · have hrb : r ≤ b := hra.trans hab
        have hnot : r ∉ Ioc a b := fun h ↦ h.1.not_ge hra
        simp only [expKernel, hra, hrb, ↓reduceIte, Set.indicator_of_notMem hnot, add_zero]
        have hdiff : Real.exp (-(a - r)) - Real.exp (-(b - r)) =
            Real.exp (-(a - r)) * (1 - Real.exp (-(b - a))) := by
          rw [mul_one_sub, ← Real.exp_add]; congr 2; ring
        have h1 : 0 ≤ Real.exp (-(a - r)) := Real.exp_nonneg _
        have h2 : Real.exp (-(a - r)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        have h3 : 0 ≤ 1 - Real.exp (-(b - a)) := by
          linarith [Real.exp_le_one_iff.2 (by linarith : -(b - a) ≤ 0)]
        have h4 : 1 - Real.exp (-(b - a)) ≤ b - a := by
          linarith [Real.add_one_le_exp (-(b - a))]
        have hbd : 0 ≤ Real.exp (-(a - r)) - Real.exp (-(b - r)) ∧
            Real.exp (-(a - r)) - Real.exp (-(b - r)) ≤ b - a :=
          hdiff ▸ ⟨mul_nonneg h1 h3, (mul_le_mul h2 h4 h3 zero_le_one).trans_eq (one_mul _)⟩
        nlinarith [sq_nonneg (Real.exp (-(b - r)) - Real.exp (-(a - r)))]
      · by_cases hrb : r ≤ b
        · have hmem : r ∈ Ioc a b := ⟨lt_of_not_ge hra, hrb⟩
          simp only [expKernel, hra, hrb, ↓reduceIte, Set.indicator_of_mem hmem, sub_zero]
          have h1 : 0 ≤ Real.exp (-(b - r)) := Real.exp_nonneg _
          have h2 : Real.exp (-(b - r)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
          nlinarith [sq_nonneg (b - a)]
        · simp only [expKernel, hra, hrb, ↓reduceIte, sub_self, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow]
          exact add_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) r)
    let : IsFiniteMeasure μ := ⟨by simp [μ]⟩
    have hIoc : Integrable (fun r ↦ (Ioc a b).indicator (fun _ ↦ (1 : ℝ)) r) μ :=
      (integrable_indicator_iff measurableSet_Ioc).2 integrableOn_const
    have hmono : ∫ r, (expKernel b r - expKernel a r) ^ 2 ∂μ ≤
        (∫ _ : ℝ, (b - a) ^ 2 ∂μ) +
          ∫ r, (Ioc a b).indicator (fun _ ↦ (1 : ℝ)) r ∂μ := by
      rw [← integral_add (integrable_const _) hIoc]
      exact integral_mono
        (((memLp_expKernel (T := T) b).sub (memLp_expKernel (T := T) a)).integrable_sq)
        ((integrable_const _).add hIoc) hpt
    have hc_eq : ∫ _ : ℝ, (b - a) ^ 2 ∂μ = T * (b - a) ^ 2 := by
      simp only [μ, integral_const, measureReal_restrict_apply_univ,
        Real.volume_real_Ioo_of_le (ha.1.trans (hab.trans hb.2)), sub_zero, smul_eq_mul]
    have hi_le : ∫ r, (Ioc a b).indicator (fun _ ↦ (1 : ℝ)) r ∂μ ≤ b - a := by
      rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one]
      have hμ_le : μ.real (Ioc a b) ≤ volume.real (Ioc a b) :=
        ENNReal.toReal_mono (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
          (Measure.restrict_apply_le _ _)
      simpa only [Real.volume_real_Ioc_of_le hab] using hμ_le
    rw [hnorm]; linarith
  have hsq : ‖(memLp_expKernel (T := T) t).toLp (expKernel t) -
      (memLp_expKernel (T := T) s).toLp (expKernel s)‖ ^ 2 ≤ T * |t - s| ^ 2 + |t - s| := by
    rcases le_total s t with hst | hts
    · simpa only [abs_of_nonneg (sub_nonneg.2 hst)] using hle s t hs ht hst
    · rw [norm_sub_rev, abs_sub_comm]
      simpa only [abs_of_nonneg (sub_nonneg.2 hts)] using hle t s ht hs hts
  rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hsq

private lemma expKernel_uniform_inner_bound {T : ℝ} (hT : 0 < T)
    {G_n : ℕ → Lp ℝ 2 (volume.restrict (Ioo 0 T))}
    {G : Lp ℝ 2 (volume.restrict (Ioo 0 T))}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ _ (G_n n)) atTop (𝓝 (toWeakSpace ℝ _ G)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T,
      |⟪(memLp_expKernel (T := T) t).toLp (expKernel t), G_n n - G⟫_ℝ| < ε := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hweak.isBounded_range_of_toWeakSpace
  set B : ℝ := max C 0 + ‖G‖ + 1
  have hB : 0 < B := by positivity
  have hGn_diff (n : ℕ) : ‖G_n n - G‖ ≤ B :=
    (norm_sub_le _ _).trans (by linarith [hC _ (mem_range_self n), le_max_left C 0])
  set δ_sq : ℝ := (ε / (2 * B)) ^ 2
  set step_target : ℝ := min 1 (δ_sq / (T + 2))
  have hstep_pos : 0 < step_target :=
    lt_min zero_lt_one (div_pos (sq_pos_of_pos (by positivity)) (by linarith))
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (div_pos hstep_pos hT)
  set h : ℝ := T / (m + 1)
  have hh_pos : 0 < h := div_pos hT (by positivity)
  have hh_lt : h < step_target := by
    calc h = (1 / ((m : ℝ) + 1)) * T := by rw [one_div, inv_mul_eq_div]
      _ < (step_target / T) * T := mul_lt_mul_of_pos_right hm hT
      _ = step_target := div_mul_cancel₀ _ hT.ne'
  set grid : ℕ → ℝ := fun i ↦ min T (i * h)
  have hgrid_mem (i : ℕ) : grid i ∈ Icc 0 T :=
    ⟨le_min hT.le (mul_nonneg i.cast_nonneg hh_pos.le), min_le_left _ _⟩
  have hweak_grid : ∀ i ∈ Finset.range (m + 2), ∃ N_i : ℕ, ∀ n ≥ N_i,
      |⟪(memLp_expKernel (T := T) (grid i)).toLp (expKernel (grid i)), G_n n - G⟫_ℝ| < ε / 2 := by
    intro i _
    set Ki := (memLp_expKernel (T := T) (grid i)).toLp (expKernel (grid i))
    have hlim : Tendsto (fun n ↦ ⟪Ki, G_n n⟫_ℝ) atTop (𝓝 ⟪Ki, G⟫_ℝ) :=
      (tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak)
        (InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume.restrict (Ioo 0 T))) Ki)
    have hdiff : Tendsto (fun n ↦ ⟪Ki, G_n n - G⟫_ℝ) atTop (𝓝 0) := by
      simpa only [inner_sub_right, sub_self] using hlim.sub_const ⟪Ki, G⟫_ℝ
    simpa only [Real.dist_eq, sub_zero] using
      eventually_atTop.1 (hdiff.eventually (Metric.ball_mem_nhds 0 (half_pos hε)))
  choose N_fn hN_fn using hweak_grid
  set N : ℕ := (Finset.range (m + 2)).sup
    fun i ↦ if hi : i ∈ Finset.range (m + 2) then N_fn i hi else 0
  refine eventually_atTop.2 ⟨N, fun n hn t ht ↦ ?_⟩
  set i : ℕ := Nat.floor (t / h)
  have hi_le : (i : ℝ) * h ≤ t := (le_div_iff₀ hh_pos).1 (Nat.floor_le (div_nonneg ht.1 hh_pos.le))
  have ht_lt : t < ((i + 1 : ℕ) : ℝ) * h := by
    have := Nat.lt_floor_add_one (t / h); push_cast; exact (div_lt_iff₀ hh_pos).1 this
  have hi_bound : i < m + 2 := by
    by_contra! hge
    have hm1 : ((m : ℝ) + 1) * h = T := by dsimp only [h]; field_simp
    have hi_gt : (m : ℝ) + 1 < i := by have : m + 1 < i := hge; exact_mod_cast this
    have hm2 : T < (i : ℝ) * h := by nlinarith [hh_pos]
    linarith [hi_le, ht.2, hm2]
  have ht_grid_le : |t - grid i| ≤ h := by
    have hgrid_i : grid i = (i : ℝ) * h := min_eq_right (hi_le.trans ht.2)
    rw [hgrid_i, abs_of_nonneg (sub_nonneg.2 hi_le)]
    have : ((i + 1 : ℕ) : ℝ) * h = (i : ℝ) * h + h := by push_cast; ring
    linarith
  have hgrid_lt : |t - grid i| < step_target := ht_grid_le.trans_lt hh_lt
  have hKt_diff : ‖(memLp_expKernel (T := T) t).toLp (expKernel t) -
      (memLp_expKernel (T := T) (grid i)).toLp (expKernel (grid i))‖ < ε / (2 * B) := by
    refine (norm_toLp_expKernel_sub_le (hgrid_mem i) ht).trans_lt ?_
    have hlt1 : |t - grid i| < 1 := hgrid_lt.trans_le (min_le_left _ _)
    have hlt2 : |t - grid i| < δ_sq / (T + 2) := hgrid_lt.trans_le (min_le_right _ _)
    have h1 : |t - grid i| ^ 2 ≤ |t - grid i| := by nlinarith [abs_nonneg (t - grid i)]
    have h2 : (T + 1) * (δ_sq / (T + 2)) ≤ δ_sq := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg (ε / (2 * B))]
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left hlt2 (by linarith : (0 : ℝ) < T + 1), hT.le]
  have hgrid_err : |⟪(memLp_expKernel (T := T) (grid i)).toLp (expKernel (grid i)),
      G_n n - G⟫_ℝ| < ε / 2 := by
    have hi_mem : i ∈ Finset.range (m + 2) := Finset.mem_range.2 hi_bound
    have hsup := Finset.le_sup
      (f := fun j ↦ if hj : j ∈ Finset.range (m + 2) then N_fn j hj else 0) hi_mem
    rw [dite_eq_left hi_mem] at hsup
    exact hN_fn i hi_mem n (hsup.trans hn)
  have hcs_err : |⟪(memLp_expKernel (T := T) t).toLp (expKernel t) -
      (memLp_expKernel (T := T) (grid i)).toLp (expKernel (grid i)), G_n n - G⟫_ℝ| < ε / 2 :=
    (abs_real_inner_le_norm _ _).trans_lt <| (mul_le_mul_of_nonneg_left (hGn_diff n)
      (norm_nonneg _)).trans_lt <| (mul_lt_mul_of_pos_right hKt_diff hB).trans_eq (by field_simp)
  rw [show ⟪(memLp_expKernel (T := T) t).toLp (expKernel t), G_n n - G⟫_ℝ =
      ⟪(memLp_expKernel (T := T) t).toLp (expKernel t) -
          (memLp_expKernel (T := T) (grid i)).toLp (expKernel (grid i)), G_n n - G⟫_ℝ +
      ⟪(memLp_expKernel (T := T) (grid i)).toLp (expKernel (grid i)), G_n n - G⟫_ℝ by
    rw [← inner_add_left, sub_add_cancel]]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- **Guillaume–Syam complete-continuity base case on `H = ℝ`.** For `T > 0`, `v₀ : ℝ`, and a
weakly convergent sequence `g_n ⇀ g` in `L²(0, T; ℝ)`, the explicit Duhamel strong solutions
`v_{g_n}(t) = exp (-t) * v₀ + ∫ s in Ioc 0 t, exp (-(t - s)) * g_n s` converge uniformly on
`[0, T]` to `v_g`. -/
theorem tendstoUniformlyOn_half_sq_real {T : ℝ} (hT : 0 < T) (v₀ : ℝ) {g_n : ℕ → ℝ → ℝ}
    {g : ℝ → ℝ} (hgn : ∀ n, MemLp (g_n n) 2 (volume.restrict (Ioo 0 T)))
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T)))
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 2 (volume.restrict (Ioo 0 T)))
        ((hgn n).toLp (g_n n)))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 (volume.restrict (Ioo 0 T))) (hg.toLp g)))) :
    (∀ n, IsNonautonomousSubdiffStrongSolution
        (fun _ (x : ℝ) ↦ ((1 / 2 * x ^ 2 : ℝ) : EReal)) T (g_n n) v₀
        (fun t ↦ Real.exp (-t) * v₀ + ∫ s in Ioc 0 t, Real.exp (-(t - s)) * g_n n s)) ∧
      IsNonautonomousSubdiffStrongSolution
        (fun _ (x : ℝ) ↦ ((1 / 2 * x ^ 2 : ℝ) : EReal)) T g v₀
        (fun t ↦ Real.exp (-t) * v₀ + ∫ s in Ioc 0 t, Real.exp (-(t - s)) * g s) ∧
      TendstoUniformlyOn
        (fun n t ↦ Real.exp (-t) * v₀ + ∫ s in Ioc 0 t, Real.exp (-(t - s)) * g_n n s)
        (fun t ↦ Real.exp (-t) * v₀ + ∫ s in Ioc 0 t, Real.exp (-(t - s)) * g s)
        atTop (Icc 0 T) := by
  let : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp⟩
  have hsol (f : ℝ → ℝ) (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
      IsNonautonomousSubdiffStrongSolution
        (fun _ (x : ℝ) ↦ ((1 / 2 * x ^ 2 : ℝ) : EReal)) T f v₀
        (fun t ↦ Real.exp (-t) * v₀ + ∫ s in Ioc 0 t, Real.exp (-(t - s)) * f s) := by
    simpa only [Real.norm_eq_abs, sq_abs, smul_eq_mul] using
      isNonautonomousSubdiffStrongSolution_duhamel_half_norm_sq hT v₀ (hf.integrable one_le_two)
  refine ⟨fun n ↦ hsol (g_n n) (hgn n), hsol g hg, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [expKernel_uniform_inner_bound hT hweak hε] with n hn t ht
  have hinner (f : ℝ → ℝ) (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
      ∫ s in Ioc 0 t, Real.exp (-(t - s)) * f s =
        ⟪(memLp_expKernel (T := T) t).toLp (expKernel t), hf.toLp f⟫_ℝ := by
    rw [← integral_expKernel_mul ht f, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_expKernel (T := T) t).coeFn_toLp, hf.coeFn_toLp] with r hr1 hr2
    rw [hr1, hr2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [dist_comm, Real.dist_eq, add_sub_add_left_eq_sub, hinner _ (hgn n), hinner _ hg,
    ← inner_sub_right]
  exact hn t ht

private lemma not_tendsto_scaled_lpSingle_of_strictMono {k : ℕ → ℕ} (hk : StrictMono k)
    (w : lp (fun _ : ℕ ↦ ℝ) 2)
    (hlim : Tendsto (fun n ↦ (1 - Real.exp (-1)) • lp.single 2 (k n) (1 : ℝ)) atTop (𝓝 w)) :
    False := by
  have hc_pos : 0 < 1 - Real.exp (-1) := by
    linarith [Real.exp_lt_one_iff.2 (by norm_num : (-1 : ℝ) < 0)]
  have he_dist (n m : ℕ) (hnm : n ≠ m) : 1 ≤ ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1 -
      lp.single 2 m 1‖ := by
    have hle := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1 - lp.single 2 m 1) n
    simpa only [lp.coeFn_sub, Pi.sub_apply, lp.single_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hnm, sub_zero, norm_one] using hle
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq (1 - Real.exp (-1)) hc_pos
  have hlt := hN N le_rfl (N + 1) N.le_succ
  have hdist_ge : 1 - Real.exp (-1) ≤
      dist ((1 - Real.exp (-1)) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 (k N) 1)
        ((1 - Real.exp (-1)) • lp.single 2 (k (N + 1)) 1) := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc_pos.le]
    exact le_mul_of_one_le_right hc_pos.le (he_dist _ _ (hk N.lt_succ_self).ne)
  exact (not_le_of_gt hlt) hdist_ge

/-- **Sharpness counterexample: necessity of `HasCompactSublevelOnBounded` on `ℓ²`.** On
`E = lp (fun _ : ℕ ↦ ℝ) 2`, the constant quadratic potential `φ t x = (1 / 2 * ‖x‖ ^ 2 : EReal)`
satisfies `IsYotsutaniPotentialFamily 1 ∅ 0 φ`, has full constant effective domain and
single-valued subdifferential `∂φ_t(x) = {x}` with `0 ∈ ∂φ_t(0)`, yet the orthonormal basis
constant forcings `g_n(t) = e_n` satisfy `g_n ⇀ 0` in `L²(0, 1; ℓ²)` while the corresponding
strong solutions `v_n(t) = (1 - exp (-t)) • e_n` satisfy `‖v_n(1)‖ = 1 - exp (-1) > 0` and
admit no norm-convergent subsequence at `t = 1` (hence no uniformly convergent subsequence on
`[0, 1]`). -/
theorem not_completeContinuity_half_norm_sq_lpTwo :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    let φ : ℝ → E → EReal := fun _ x ↦ ((1 / 2 * ‖x‖ ^ 2 : ℝ) : EReal)
    let e : ℕ → E := fun n ↦ lp.single 2 n (1 : ℝ)
    let v : ℕ → ℝ → E := fun n t ↦ (1 - Real.exp (-t)) • e n
    IsYotsutaniPotentialFamily 1 ∅ 0 φ ∧
      (∀ t : ℝ, {x : E | φ t x ≠ ⊤} = univ) ∧
      (∀ t : ℝ, ∀ x : E, subdifferential (innerₗ E) (φ t) x = {x}) ∧
      ∃ (hgn : ∀ n : ℕ, MemLp (fun _ : ℝ ↦ e n) 2 (volume.restrict (Ioo 0 1))),
        Tendsto (fun n ↦ toWeakSpace ℝ (Lp E 2 (volume.restrict (Ioo 0 1)))
            ((hgn n).toLp (fun _ : ℝ ↦ e n)))
          atTop (𝓝 (toWeakSpace ℝ (Lp E 2 (volume.restrict (Ioo 0 1))) 0)) ∧
        (∀ n, IsNonautonomousSubdiffStrongSolution φ 1 (fun _ : ℝ ↦ e n) 0 (v n)) ∧
        (∀ n, ‖v n 1‖ = 1 - Real.exp (-1)) ∧
        0 < 1 - Real.exp (-1) ∧
        (∀ (k : ℕ → ℕ) (w : E), StrictMono k → ¬ Tendsto (fun n ↦ v (k n) 1) atTop (𝓝 w)) ∧
        (∀ (k : ℕ → ℕ) (v_lim : ℝ → E), StrictMono k →
          ¬ TendstoUniformlyOn (fun n ↦ v (k n)) v_lim atTop (Icc 0 1)) := by
  intro E φ e v
  let μ : Measure ℝ := volume.restrict (Ioo 0 1)
  let : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hgn : ∀ n : ℕ, MemLp (fun _ : ℝ ↦ e n) 2 μ := fun n ↦ memLp_const (e n)
  refine ⟨isYotsutaniPotentialFamily_half_norm_sq one_pos, ?_, ?_, hgn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t; ext x; exact iff_of_true (EReal.coe_ne_top _) trivial
  · intro t x; ext y; simpa only [mem_singleton_iff] using mem_subdifferential_half_norm_sq_iff x y
  · rw [tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro f
    obtain ⟨F, rfl⟩ := (InnerProductSpace.toDual ℝ (Lp E 2 μ)).surjective f
    have hF_int : Integrable (F : ℝ → E) μ := (Lp.memLp F).integrable one_le_two
    have hinner_eq (n : ℕ) : (InnerProductSpace.toDual ℝ (Lp E 2 μ) F)
        ((hgn n).toLp (fun _ : ℝ ↦ e n)) = (∫ t, F t ∂μ) n := by
      rw [InnerProductSpace.toDual_apply_apply, L2.inner_def]
      have hcongr : ∫ t, ⟪F t, ((hgn n).toLp (fun _ : ℝ ↦ e n)) t⟫_ℝ ∂μ =
          ∫ t, ⟪F t, e n⟫_ℝ ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [(hgn n).coeFn_toLp] with t ht; rw [ht]
      rw [hcongr, integral_inner_left hF_int (e n)]
      simpa only [e, RCLike.inner_apply, conj_trivial, one_mul] using
        lp.inner_single_right (𝕜 := ℝ) (G := fun _ : ℕ ↦ ℝ) n (1 : ℝ) (∫ t, F t ∂μ)
    have hsum : Summable (fun n ↦ ((∫ t, F t ∂μ) n) ^ 2) := by
      have hs := (lp.memℓp (∫ t, F t ∂μ)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hs
    have hlim_abs : Tendsto (fun n ↦ |(∫ t, F t ∂μ) n|) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsum.tendsto_atTop_zero
    simpa only [map_zero, hinner_eq] using tendsto_zero_iff_norm_tendsto_zero.2 hlim_abs
  · intro n
    have hv_ac : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → b < 1 →
        AbsolutelyContinuousOnInterval (v n) a b := fun a b _ _ _ ↦
      ((contDiff_const.sub (Real.contDiff_exp.comp contDiff_neg)).smul
        contDiff_const).contDiffOn.absolutelyContinuousOnInterval
    refine ⟨by simp [v], by fun_prop, hv_ac, Eventually.of_forall fun t ↦ ?_⟩
    refine ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _, Real.exp (-t) • e n, ?_, ?_⟩
    · have hd_sc : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-t)) t := by
        simpa only [mul_neg, mul_one, neg_neg] using ((hasDerivAt_neg t).exp).const_sub (1 : ℝ)
      exact hd_sc.smul_const (e n)
    · have hsub : e n - Real.exp (-t) • e n = v n t := by
        dsimp only [v]; rw [sub_smul, one_smul]
      rw [hsub]; exact (mem_subdifferential_half_norm_sq_iff (v n t) (v n t)).2 rfl
  · intro n
    have he_norm : ‖e n‖ = 1 := by simp only [e]; rw [lp.norm_single (by norm_num), norm_one]
    have hpos : 0 ≤ 1 - Real.exp (-1) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by norm_num))
    simp only [v, norm_smul, Real.norm_of_nonneg hpos, he_norm, mul_one]
  · linarith [Real.exp_lt_one_iff.2 (by norm_num : (-1 : ℝ) < 0)]
  · exact fun k w hk hlim ↦ not_tendsto_scaled_lpSingle_of_strictMono hk w hlim
  · intro k v_lim hk hunif
    exact not_tendsto_scaled_lpSingle_of_strictMono hk (v_lim 1)
      (hunif.tendsto_at (right_mem_Icc.2 zero_le_one))

/-- **Sharpness counterexample: necessity of `v₀ ∈ closure (dom φ 0)`.** On `H = ℝ`, the
constant indicator potential `φ t x = if x = 0 then (0 : EReal) else ⊤` satisfies both
`IsYotsutaniPotentialFamily 1 ∅ 0 φ` and `HasCompactSublevelOnBounded 1 ∅ φ`, yet
`1 ∉ closure {x : ℝ | φ 0 x ≠ ⊤}` and no strong solution exists for `v₀ = 1` and `g = 0`. -/
theorem not_exists_strongSolution_indicator_zero :
    let φ : ℝ → ℝ → EReal := fun _ x ↦ if x = 0 then (0 : EReal) else ⊤
    IsYotsutaniPotentialFamily 1 ∅ 0 φ ∧
      HasCompactSublevelOnBounded 1 ∅ φ ∧
      (1 : ℝ) ∉ closure {x : ℝ | φ 0 x ≠ ⊤} ∧
      ¬ ∃ v : ℝ → ℝ, IsNonautonomousSubdiffStrongSolution φ 1 (fun _ ↦ 0) 1 v := by
  intro φ
  have hlsc : ∀ t ∈ Icc (0 : ℝ) 1 \ ∅, LowerSemicontinuous (φ t) := fun _ _ ↦ by
    have hind : φ 0 = (({0} : Set ℝ)ᶜ).indicator (fun _ ↦ (⊤ : EReal)) := by
      ext x; by_cases hx : x = 0 <;> simp [φ, hx]
    simpa only [φ, hind] using isClosed_singleton.isOpen_compl.lowerSemicontinuous_indicator
      (by simp : (0 : EReal) ≤ ⊤)
  have hyot : IsYotsutaniPotentialFamily 1 ∅ 0 φ := by
    refine ⟨one_pos, ⟨le_rfl, zero_le_one⟩, empty_subset _, measure_empty, ?_, ?_, hlsc, ?_, ?_⟩
    · intro _ _ w; dsimp only [φ]; split_ifs <;> simp
    · intro _ _; exact ⟨0, by simp [φ]⟩
    · intro _ _
      have hepi : {p : ℝ × ℝ | φ 0 p.1 ≤ p.2} = ({0} : Set ℝ) ×ˢ Ici (0 : ℝ) := by
        ext p; by_cases hp : p.1 = 0 <;> simp [φ, hp]
      simpa only [φ, hepi] using (convex_singleton (0 : ℝ)).prod (convex_Ici (0 : ℝ))
    · intro _ _
      obtain ⟨hg, hlp, hbv⟩ := zero_regularity_witness 1 0
      refine ⟨1, one_pos, fun _ ↦ 0, fun _ ↦ 0, hg, hlp, hbv, fun _ _ w hw ↦ ?_⟩
      have hw0 : w = 0 := by by_contra hne; exact hw.1 (by simp [φ, hne])
      exact ⟨by simp [φ, hw0], fun _ _ ↦ ⟨0, by simp [φ], by simp [hw0], by simp [φ, hw0]⟩⟩
  refine ⟨hyot, hasCompactSublevelOnBounded_of_properSpace hlsc, ?_, ?_⟩
  · have hdom : {x : ℝ | φ 0 x ≠ ⊤} = {0} := by ext x; by_cases hx : x = 0 <;> simp [φ, hx]
    rw [hdom, isClosed_singleton.closure_eq]; simp
  · rintro ⟨v, hv⟩
    have hnhds : {t : ℝ | 1 / 2 < v t} ∈ 𝓝[Icc 0 1] (0 : ℝ) :=
      (hv.continuousOn 0 ⟨le_rfl, zero_le_one⟩).preimage_mem_nhdsWithin
        (isOpen_Ioi.mem_nhds (by rw [hv.apply_zero]; norm_num))
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.1 hnhds
    set ε : ℝ := min (δ / 2) 1
    have hε : 0 < ε := lt_min (half_pos hδ) zero_lt_one
    have hae_sub : ∀ᵐ t ∂volume.restrict (Ioo 0 ε), t ∈ Ioo 0 ε ∧ φ t (v t) ≠ ⊤ := by
      have hsub : Ioo 0 ε ⊆ Ioo 0 1 := Ioo_subset_Ioo_right (min_le_right _ _)
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_mono (Measure.restrict_mono hsub le_rfl) hv.ae_mem_effectiveDomain] with t ht hdom
      exact ⟨ht, hdom.1⟩
    have hne_bot : (ae (volume.restrict (Ioo 0 ε))).NeBot :=
      ae_neBot.2 (Measure.measure_univ_ne_zero.1 (by simp [hε]))
    obtain ⟨t, ht, ht_ne_top⟩ := hae_sub.exists
    have ht_ball : t ∈ Metric.ball (0 : ℝ) δ ∩ Icc 0 1 := by
      refine ⟨?_, ⟨ht.1.le, ht.2.le.trans (min_le_right _ _)⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans_le ((min_le_left _ _).trans (half_lt_self hδ).le)
    have hne : v t ≠ 0 := by linarith [show 1 / 2 < v t from hδ_sub ht_ball]
    exact ht_ne_top (by simp [φ, hne])

end Witnesses

end GradientFlow

end

