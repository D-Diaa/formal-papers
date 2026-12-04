/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.TimeScales.Basic
public import PaperLib.Analysis.TimeScales.RdContinuous
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Algebra.Field

/-!
# Regulated Functions, Subset rd-Continuity, and Vector-Valued Hilger Δ-Calculus

This module extends `PaperLib.Analysis.TimeScales.Basic` and
`PaperLib.Analysis.TimeScales.RdContinuous` with regulated functions, subset-localized
`rd`-continuity, vector-valued Hilger $\Delta$-differentiation, calculus rules, and
$C^1_{\mathrm{rd}}$ regularity under standard Lean axioms:

1. **Cluster-point characterizations, regulated functions, and subset `rd`-continuity**:
   `PaperLib.TimeScale.isRightDense_iff_neBot_nhdsWithin_Ioi`,
   `PaperLib.TimeScale.isLeftDense_iff_neBot_nhdsWithin_Iio`,
   `PaperLib.TimeScale.IsRegulatedOn`, `PaperLib.TimeScale.IsRegulated`,
   `PaperLib.TimeScale.IsRdContinuousOn`, bridge lemmas with `TimeScale.IsRdContinuous`,
   monotonicity, congruence, and uniform norm bounds on compact subsets and closed time-scale
   intervals `𝕋.Icc a b`.
2. **Algebraic closure, jump composition, uniform limits, and product/matrix characterizations**:
   `PaperLib.TimeScale.isRdContinuousOn_mu`,
   `PaperLib.TimeScale.isRdContinuous_comp_sigma_of_continuousOn`,
   `PaperLib.TimeScale.IsRdContinuousOn.comp_continuous`,
   `PaperLib.TimeScale.IsRdContinuousOn.comp_continuousLinearMap`,
   `PaperLib.TimeScale.isRdContinuousOn_bilinear`, ring/module/division closure, uniform limits
   into complete metric spaces, and coordinatewise/entrywise characterizations.
3. **Vector-valued Hilger $\Delta$-differentiation**: `PaperLib.TimeScale.HasVecDeltaDerivAt`,
   `PaperLib.TimeScale.VecDeltaDifferentiableAt`, `PaperLib.TimeScale.vecDeltaDeriv`, exact
   bridge with real-valued `TimeScale.HasDeltaDerivAt` and `TimeScale.deltaDeriv`, jump-step
   identity, continuity, right-scattered and right-dense characterizations, unconditional
   uniqueness on `𝕋.kappaTop`, specializations to `TimeScale.real` and `TimeScale.int`,
   linear/bilinear/product/matrix/inverse and quotient rules.
4. **$C^1_{\mathrm{rd}}$ regularity**: `PaperLib.TimeScale.IsRdC1`, continuity on `𝕋.kappaTop`
   and `𝕋`, `rd`-continuity of `f` and `t ↦ f (𝕋.sigma t)`, and equivalence with continuous
   differentiability on `TimeScale.real`.

## Main declarations

* `PaperLib.TimeScale.isRightDense_iff_neBot_nhdsWithin_Ioi`,
  `PaperLib.TimeScale.isLeftDense_iff_neBot_nhdsWithin_Iio`,
  `PaperLib.TimeScale.isRightDense_of_neBot_nhdsWithin_Ioi`,
  `PaperLib.TimeScale.isLeftDense_of_neBot_nhdsWithin_Iio`,
  `PaperLib.TimeScale.neBot_nhdsWithin_Icc_inter_Ioi_of_isRightDense`,
  `PaperLib.TimeScale.neBot_nhdsWithin_Icc_inter_Iio_of_isLeftDense`.
* `PaperLib.TimeScale.IsRegulatedOn`, `PaperLib.TimeScale.IsRegulated`,
  `PaperLib.TimeScale.IsRdContinuousOn`, `PaperLib.TimeScale.isRdContinuousOn_univ_iff`,
  `PaperLib.TimeScale.IsRegulatedOn.exists_norm_le_of_isCompact`,
  `PaperLib.TimeScale.IsRegulatedOn.exists_norm_le_Icc`,
  `PaperLib.TimeScale.IsRdContinuousOn.exists_norm_le_Icc`,
  `PaperLib.TimeScale.isRdContinuousOn_mu`,
  `PaperLib.TimeScale.isRdContinuous_comp_sigma_of_continuousOn`,
  `PaperLib.TimeScale.IsRdContinuousOn.comp_continuousLinearMap`,
  `PaperLib.TimeScale.isRdContinuousOn_bilinear`,
  `PaperLib.TimeScale.IsRdContinuousOn.of_tendstoUniformlyOn`,
  `PaperLib.TimeScale.isRdContinuousOn_pi_iff`,
  `PaperLib.TimeScale.isRdContinuousOn_matrix_iff`.
* `PaperLib.TimeScale.HasVecDeltaDerivAt`, `PaperLib.TimeScale.VecDeltaDifferentiableAt`,
  `PaperLib.TimeScale.vecDeltaDeriv`, `PaperLib.TimeScale.hasVecDeltaDerivAt_real_codomain_iff`,
  `PaperLib.TimeScale.vecDeltaDeriv_real_eq_deltaDeriv`,
  `PaperLib.TimeScale.HasVecDeltaDerivAt.sigma_apply`,
  `PaperLib.TimeScale.HasVecDeltaDerivAt.continuousWithinAt`,
  `PaperLib.TimeScale.hasVecDeltaDerivAt_iff_of_lt_sigma`,
  `PaperLib.TimeScale.hasVecDeltaDerivAt_iff_of_sigma_eq`,
  `PaperLib.TimeScale.HasVecDeltaDerivAt.unique`,
  `PaperLib.TimeScale.hasVecDeltaDerivAt_real_iff`, `PaperLib.TimeScale.hasVecDeltaDerivAt_int`,
  `PaperLib.TimeScale.HasVecDeltaDerivAt.comp_continuousLinearMap`,
  `PaperLib.TimeScale.hasVecDeltaDerivAt_bilinear`,
  `PaperLib.TimeScale.hasVecDeltaDerivAt_pi`,
  `PaperLib.TimeScale.hasVecDeltaDerivAt_matrix_iff`, `PaperLib.TimeScale.HasVecDeltaDerivAt.mul`,
  `PaperLib.TimeScale.HasVecDeltaDerivAt.mulVec`, `PaperLib.TimeScale.HasVecDeltaDerivAt.inv`,
  `PaperLib.TimeScale.HasVecDeltaDerivAt.div`.
* `PaperLib.TimeScale.IsRdC1`, `PaperLib.TimeScale.IsRdC1.continuousOn_coe`,
  `PaperLib.TimeScale.IsRdC1.isRdContinuous`, `PaperLib.TimeScale.IsRdC1.isRdContinuous_comp_sigma`,
  `PaperLib.TimeScale.isRdC1_real_iff_hasDerivAt`.

## References

* S. Hilger, *Analysis on measure chains — a unified approach to continuous and discrete calculus*,
  Results Math. **18** (1990), 18–56, `doi:10.1007/BF03323153`.
* D. Fraňková, *Regulated functions*, Math. Bohem. **116** (1991), 20–59,
  `doi:10.21136/MB.1991.126195`.
* V. Lakshmikantham, S. Sivasundaram, and B. Kaymakçalan, *Dynamic Systems on Measure Chains*,
  Springer, 1996, `doi:10.1007/978-1-4757-2449-3`.
* M. Bohner and A. Peterson, *Dynamic Equations on Time Scales: An Introduction with Applications*,
  Birkhäuser, Boston, 2001, `doi:10.1007/978-1-4612-0201-1`.
* C. Pötzsche, *Chain rule and invariance principle on measure chains*, J. Comput. Appl. Math.
  **141** (2002), 249–254, `doi:10.1016/S0377-0427(01)00450-2`.
-/

public section

open Set Filter Topology
open _root_.TimeScale
open scoped Matrix Matrix.Norms.Operator NNReal

namespace PaperLib.TimeScale

/-! ### 1. Cluster-Point Characterizations, Regulated Functions, and Subset rd-Continuity -/

section ClusterPoints

/-- A point `t` is right-dense in `𝕋` if and only if it is a right-sided cluster point of `𝕋`. -/
theorem isRightDense_iff_neBot_nhdsWithin_Ioi {𝕋 : TimeScale} {t : ℝ} :
    𝕋.IsRightDense t ↔ (𝓝[(𝕋 : Set ℝ) ∩ Set.Ioi t] t).NeBot := by
  rw [isRightDense_iff_forall_exists]
  refine ⟨fun ⟨_, h⟩ ↦ mem_closure_iff_nhdsWithin_neBot.mp (Metric.mem_closure_iff.mpr
      fun ε hε ↦ let ⟨s, hsT, hts, _⟩ := h ε hε; ⟨s, ⟨hsT, hts⟩, by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hts)]; linarith⟩), fun hne ↦ ?_⟩
  have htT : t ∈ (𝕋 : Set ℝ) := 𝕋.isClosed.closure_eq ▸
    closure_mono inter_subset_left (mem_closure_iff_nhdsWithin_neBot.mpr hne)
  refine ⟨htT, fun ε hε ↦ ?_⟩
  rcases Metric.mem_closure_iff.mp (mem_closure_iff_nhdsWithin_neBot.mpr hne) ε hε with
    ⟨s, ⟨hsT, hts⟩, hdist⟩
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hts)] at hdist
  exact ⟨s, hsT, hts, by linarith⟩

/-- A point `t` is left-dense in `𝕋` if and only if it is a left-sided cluster point of `𝕋`. -/
theorem isLeftDense_iff_neBot_nhdsWithin_Iio {𝕋 : TimeScale} {t : ℝ} :
    𝕋.IsLeftDense t ↔ (𝓝[(𝕋 : Set ℝ) ∩ Set.Iio t] t).NeBot := by
  rw [isLeftDense_iff_forall_exists]
  refine ⟨fun ⟨_, h⟩ ↦ mem_closure_iff_nhdsWithin_neBot.mp (Metric.mem_closure_iff.mpr
      fun ε hε ↦ let ⟨s, hsT, _, hst⟩ := h ε hε; ⟨s, ⟨hsT, hst⟩, by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hst)]; linarith⟩), fun hne ↦ ?_⟩
  have htT : t ∈ (𝕋 : Set ℝ) := 𝕋.isClosed.closure_eq ▸
    closure_mono inter_subset_left (mem_closure_iff_nhdsWithin_neBot.mpr hne)
  refine ⟨htT, fun ε hε ↦ ?_⟩
  rcases Metric.mem_closure_iff.mp (mem_closure_iff_nhdsWithin_neBot.mpr hne) ε hε with
    ⟨s, ⟨hsT, hst⟩, hdist⟩
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hst)] at hdist
  exact ⟨s, hsT, by linarith, hst⟩

/-- A right-sided cluster point of `s ∩ 𝕋` is right-dense in `𝕋`. -/
theorem isRightDense_of_neBot_nhdsWithin_Ioi {𝕋 : TimeScale} {s : Set ℝ} {t : ℝ}
    (h : (𝓝[s ∩ (𝕋 : Set ℝ) ∩ Set.Ioi t] t).NeBot) : 𝕋.IsRightDense t :=
  isRightDense_iff_neBot_nhdsWithin_Ioi.mpr <|
    h.mono (nhdsWithin_mono t (inter_subset_inter_left _ inter_subset_right))

/-- A left-sided cluster point of `s ∩ 𝕋` is left-dense in `𝕋`. -/
theorem isLeftDense_of_neBot_nhdsWithin_Iio {𝕋 : TimeScale} {s : Set ℝ} {t : ℝ}
    (h : (𝓝[s ∩ (𝕋 : Set ℝ) ∩ Set.Iio t] t).NeBot) : 𝕋.IsLeftDense t :=
  isLeftDense_iff_neBot_nhdsWithin_Iio.mpr <|
    h.mono (nhdsWithin_mono t (inter_subset_inter_left _ inter_subset_right))

/-- Every right-dense point `t` with `a ≤ t < b` is a right-sided cluster point of `𝕋.Icc a b`. -/
theorem neBot_nhdsWithin_Icc_inter_Ioi_of_isRightDense {𝕋 : TimeScale} {a b t : ℝ}
    (ht : 𝕋.IsRightDense t) (hat : a ≤ t) (htb : t < b) :
    (𝓝[𝕋.Icc a b ∩ Set.Ioi t] t).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.mp (Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨s, hsT, hts, hst⟩ :=
    (isRightDense_iff_forall_exists.mp ht).2 (min ε (b - t)) (lt_min hε (sub_pos.mpr htb))
  refine ⟨s, ⟨⟨⟨hat.trans hts.le, by linarith [min_le_right ε (b - t)]⟩, hsT⟩, hts⟩, ?_⟩
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hts)]; linarith [min_le_left ε (b - t)]

/-- Every left-dense point `t` with `a < t ≤ b` is a left-sided cluster point of `𝕋.Icc a b`. -/
theorem neBot_nhdsWithin_Icc_inter_Iio_of_isLeftDense {𝕋 : TimeScale} {a b t : ℝ}
    (ht : 𝕋.IsLeftDense t) (hat : a < t) (htb : t ≤ b) :
    (𝓝[𝕋.Icc a b ∩ Set.Iio t] t).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.mp (Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨s, hsT, hts, hst⟩ :=
    (isLeftDense_iff_forall_exists.mp ht).2 (min ε (t - a)) (lt_min hε (sub_pos.mpr hat))
  refine ⟨s, ⟨⟨⟨by linarith [min_le_right ε (t - a)], hst.le.trans htb⟩, hsT⟩, hst⟩, ?_⟩
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hst)]; linarith [min_le_left ε (t - a)]

end ClusterPoints

section RegulatedAndRdContinuous
variable {E : Type*} [TopologicalSpace E]

/-- A function `f : ℝ → E` is regulated on `s` relative to `𝕋` if right-hand and left-hand limits
within `s ∩ 𝕋` exist at right-sided and left-sided cluster points of `s ∩ 𝕋` in `s ∩ 𝕋`. -/
def IsRegulatedOn (𝕋 : TimeScale) (f : ℝ → E) (s : Set ℝ) : Prop :=
  (∀ t ∈ s ∩ (𝕋 : Set ℝ), (𝓝[s ∩ (𝕋 : Set ℝ) ∩ Set.Ioi t] t).NeBot →
    ∃ L : E, Tendsto f (𝓝[s ∩ (𝕋 : Set ℝ) ∩ Set.Ioi t] t) (𝓝 L)) ∧
  (∀ t ∈ s ∩ (𝕋 : Set ℝ), (𝓝[s ∩ (𝕋 : Set ℝ) ∩ Set.Iio t] t).NeBot →
    ∃ L : E, Tendsto f (𝓝[s ∩ (𝕋 : Set ℝ) ∩ Set.Iio t] t) (𝓝 L))

/-- Characterization of `PaperLib.TimeScale.IsRegulatedOn`. -/
theorem isRegulatedOn_iff {𝕋 : TimeScale} {f : ℝ → E} {s : Set ℝ} :
    IsRegulatedOn 𝕋 f s ↔
      (∀ t ∈ s ∩ (𝕋 : Set ℝ), (𝓝[s ∩ (𝕋 : Set ℝ) ∩ Set.Ioi t] t).NeBot →
        ∃ L : E, Tendsto f (𝓝[s ∩ (𝕋 : Set ℝ) ∩ Set.Ioi t] t) (𝓝 L)) ∧
      (∀ t ∈ s ∩ (𝕋 : Set ℝ), (𝓝[s ∩ (𝕋 : Set ℝ) ∩ Set.Iio t] t).NeBot →
        ∃ L : E, Tendsto f (𝓝[s ∩ (𝕋 : Set ℝ) ∩ Set.Iio t] t) (𝓝 L)) := by rfl

/-- A function `f : ℝ → E` is regulated on `𝕋` if `IsRegulatedOn 𝕋 f Set.univ`. -/
def IsRegulated (𝕋 : TimeScale) (f : ℝ → E) : Prop := IsRegulatedOn 𝕋 f Set.univ

/-- Unfolding lemma for `PaperLib.TimeScale.IsRegulated`. -/
theorem isRegulated_def (𝕋 : TimeScale) (f : ℝ → E) :
    IsRegulated 𝕋 f ↔ IsRegulatedOn 𝕋 f Set.univ := by rfl

/-- Characterization of `PaperLib.TimeScale.IsRegulated` via right-dense and left-dense points of
`𝕋`. -/
theorem isRegulated_iff {𝕋 : TimeScale} {f : ℝ → E} :
    IsRegulated 𝕋 f ↔
      (∀ t, 𝕋.IsRightDense t →
        ∃ L : E, Tendsto f (𝓝[(𝕋 : Set ℝ) ∩ Set.Ioi t] t) (𝓝 L)) ∧
      (∀ t, 𝕋.IsLeftDense t →
        ∃ L : E, Tendsto f (𝓝[(𝕋 : Set ℝ) ∩ Set.Iio t] t) (𝓝 L)) := by
  rw [isRegulated_def, isRegulatedOn_iff]
  simp only [univ_inter]
  refine ⟨fun ⟨hr, hl⟩ ↦ ⟨fun t ht ↦ hr t ht.1 (isRightDense_iff_neBot_nhdsWithin_Ioi.mp ht),
      fun t ht ↦ hl t ht.1 (isLeftDense_iff_neBot_nhdsWithin_Iio.mp ht)⟩,
    fun ⟨hr, hl⟩ ↦ ⟨fun t _ hne ↦ hr t (isRightDense_iff_neBot_nhdsWithin_Ioi.mpr hne),
      fun t _ hne ↦ hl t (isLeftDense_iff_neBot_nhdsWithin_Iio.mpr hne)⟩⟩

/-- A function `f : ℝ → E` is `rd`-continuous on `s` relative to `𝕋` if `f` is continuous within
`s ∩ 𝕋` at right-sided cluster points of `s ∩ 𝕋` in `s ∩ 𝕋` and admits left-hand limits within
`s ∩ 𝕋` at left-sided cluster points of `s ∩ 𝕋` in `s ∩ 𝕋`. -/
def IsRdContinuousOn (𝕋 : TimeScale) (f : ℝ → E) (s : Set ℝ) : Prop :=
  (∀ t ∈ s ∩ (𝕋 : Set ℝ), (𝓝[s ∩ (𝕋 : Set ℝ) ∩ Set.Ioi t] t).NeBot →
    ContinuousWithinAt f (s ∩ (𝕋 : Set ℝ)) t) ∧
  (∀ t ∈ s ∩ (𝕋 : Set ℝ), (𝓝[s ∩ (𝕋 : Set ℝ) ∩ Set.Iio t] t).NeBot →
    ∃ L : E, Tendsto f (𝓝[s ∩ (𝕋 : Set ℝ) ∩ Set.Iio t] t) (𝓝 L))

/-- Characterization of `PaperLib.TimeScale.IsRdContinuousOn`. -/
theorem isRdContinuousOn_iff {𝕋 : TimeScale} {f : ℝ → E} {s : Set ℝ} :
    IsRdContinuousOn 𝕋 f s ↔
      (∀ t ∈ s ∩ (𝕋 : Set ℝ), (𝓝[s ∩ (𝕋 : Set ℝ) ∩ Set.Ioi t] t).NeBot →
        ContinuousWithinAt f (s ∩ (𝕋 : Set ℝ)) t) ∧
      (∀ t ∈ s ∩ (𝕋 : Set ℝ), (𝓝[s ∩ (𝕋 : Set ℝ) ∩ Set.Iio t] t).NeBot →
        ∃ L : E, Tendsto f (𝓝[s ∩ (𝕋 : Set ℝ) ∩ Set.Iio t] t) (𝓝 L)) := by rfl

/-- Subset `rd`-continuity on `Set.univ` coincides with global `TimeScale.IsRdContinuous`. -/
@[simp]
theorem isRdContinuousOn_univ_iff {𝕋 : TimeScale} {f : ℝ → E} :
    IsRdContinuousOn 𝕋 f Set.univ ↔ 𝕋.IsRdContinuous f := by
  rw [isRdContinuousOn_iff, isRdContinuous_iff]
  simp only [univ_inter]
  refine ⟨fun ⟨hr, hl⟩ ↦ ⟨fun t ht ↦ hr t ht.1 (isRightDense_iff_neBot_nhdsWithin_Ioi.mp ht),
      fun t ht ↦ hl t ht.1 (isLeftDense_iff_neBot_nhdsWithin_Iio.mp ht)⟩,
    fun ⟨hr, hl⟩ ↦ ⟨fun t _ hne ↦ hr t (isRightDense_iff_neBot_nhdsWithin_Ioi.mpr hne),
      fun t _ hne ↦ hl t (isLeftDense_iff_neBot_nhdsWithin_Iio.mpr hne)⟩⟩

section BasicProps
variable {𝕋 : TimeScale} {f g : ℝ → E} {s s₁ s₂ : Set ℝ}

/-- Existence of a right-hand limit at a right-sided cluster point of `s ∩ 𝕋` in `s ∩ 𝕋` for a
regulated function on `s`. -/
theorem IsRegulatedOn.exists_tendsto_right (hf : IsRegulatedOn 𝕋 f s) {t : ℝ}
    (ht : t ∈ s ∩ (𝕋 : Set ℝ)) (hne : (𝓝[s ∩ (𝕋 : Set ℝ) ∩ Set.Ioi t] t).NeBot) :
    ∃ L : E, Tendsto f (𝓝[s ∩ (𝕋 : Set ℝ) ∩ Set.Ioi t] t) (𝓝 L) :=
  hf.1 t ht hne

/-- Existence of a left-hand limit at a left-sided cluster point of `s ∩ 𝕋` in `s ∩ 𝕋` for a
regulated function on `s`. -/
theorem IsRegulatedOn.exists_tendsto_left (hf : IsRegulatedOn 𝕋 f s) {t : ℝ}
    (ht : t ∈ s ∩ (𝕋 : Set ℝ)) (hne : (𝓝[s ∩ (𝕋 : Set ℝ) ∩ Set.Iio t] t).NeBot) :
    ∃ L : E, Tendsto f (𝓝[s ∩ (𝕋 : Set ℝ) ∩ Set.Iio t] t) (𝓝 L) :=
  hf.2 t ht hne

/-- Continuity within `s ∩ 𝕋` at a right-sided cluster point of `s ∩ 𝕋` in `s ∩ 𝕋` for an
`rd`-continuous function on `s`. -/
theorem IsRdContinuousOn.continuousWithinAt (hf : IsRdContinuousOn 𝕋 f s) {t : ℝ}
    (ht : t ∈ s ∩ (𝕋 : Set ℝ)) (hne : (𝓝[s ∩ (𝕋 : Set ℝ) ∩ Set.Ioi t] t).NeBot) :
    ContinuousWithinAt f (s ∩ (𝕋 : Set ℝ)) t :=
  hf.1 t ht hne

/-- Existence of a left-hand limit at a left-sided cluster point of `s ∩ 𝕋` in `s ∩ 𝕋` for an
`rd`-continuous function on `s`. -/
theorem IsRdContinuousOn.exists_tendsto_left (hf : IsRdContinuousOn 𝕋 f s) {t : ℝ}
    (ht : t ∈ s ∩ (𝕋 : Set ℝ)) (hne : (𝓝[s ∩ (𝕋 : Set ℝ) ∩ Set.Iio t] t).NeBot) :
    ∃ L : E, Tendsto f (𝓝[s ∩ (𝕋 : Set ℝ) ∩ Set.Iio t] t) (𝓝 L) :=
  hf.2 t ht hne

/-- `IsRdContinuousOn 𝕋 f Set.univ` implies global `𝕋.IsRdContinuous f`. -/
theorem IsRdContinuousOn.isRdContinuous (hf : IsRdContinuousOn 𝕋 f Set.univ) :
    𝕋.IsRdContinuous f := isRdContinuousOn_univ_iff.mp hf

/-- Every `rd`-continuous function on `s` is regulated on `s`. -/
theorem IsRdContinuousOn.isRegulatedOn (hf : IsRdContinuousOn 𝕋 f s) : IsRegulatedOn 𝕋 f s :=
  ⟨fun t ht hne ↦ ⟨f t, (hf.1 t ht hne).mono inter_subset_left⟩, hf.2⟩

/-- Every globally `rd`-continuous function on `𝕋` is regulated on `𝕋`. -/
theorem isRegulated_of_isRdContinuous (hf : 𝕋.IsRdContinuous f) : IsRegulated 𝕋 f :=
  (isRdContinuousOn_univ_iff.mpr hf).isRegulatedOn

/-- Congruence of `IsRegulatedOn` under equality on `s ∩ 𝕋`. -/
theorem IsRegulatedOn.congr (hf : IsRegulatedOn 𝕋 f s) (heq : Set.EqOn f g (s ∩ (𝕋 : Set ℝ))) :
    IsRegulatedOn 𝕋 g s :=
  ⟨fun t ht hne ↦ let ⟨L, hL⟩ := hf.1 t ht hne
    ⟨L, hL.congr' (eventuallyEq_nhdsWithin_iff.mpr <|
      Filter.Eventually.of_forall fun _ hx ↦ heq hx.1)⟩,
   fun t ht hne ↦ let ⟨L, hL⟩ := hf.2 t ht hne
    ⟨L, hL.congr' (eventuallyEq_nhdsWithin_iff.mpr <|
      Filter.Eventually.of_forall fun _ hx ↦ heq hx.1)⟩⟩

/-- Congruence of `IsRdContinuousOn` under equality on `s ∩ 𝕋`. -/
theorem IsRdContinuousOn.congr (hf : IsRdContinuousOn 𝕋 f s)
    (heq : Set.EqOn f g (s ∩ (𝕋 : Set ℝ))) : IsRdContinuousOn 𝕋 g s :=
  ⟨fun t ht hne ↦ (hf.1 t ht hne).congr (fun _ hx ↦ (heq hx).symm) (heq ht).symm,
   fun t ht hne ↦ let ⟨L, hL⟩ := hf.2 t ht hne
    ⟨L, hL.congr' (eventuallyEq_nhdsWithin_iff.mpr <|
      Filter.Eventually.of_forall fun _ hx ↦ heq hx.1)⟩⟩

/-- Monotonicity of `IsRegulatedOn` under subset inclusion `s₁ ⊆ s₂`. -/
theorem IsRegulatedOn.mono (hs : s₁ ⊆ s₂) (hf : IsRegulatedOn 𝕋 f s₂) :
    IsRegulatedOn 𝕋 f s₁ := by
  have hinter : s₁ ∩ (𝕋 : Set ℝ) ⊆ s₂ ∩ (𝕋 : Set ℝ) := inter_subset_inter_left _ hs
  refine ⟨fun t ht hne ↦ ?_, fun t ht hne ↦ ?_⟩
  · have hsub := inter_subset_inter_left (Set.Ioi t) hinter
    rcases hf.1 t (hinter ht) (hne.mono (nhdsWithin_mono t hsub)) with ⟨L, hL⟩
    exact ⟨L, hL.mono_left (nhdsWithin_mono t hsub)⟩
  · have hsub := inter_subset_inter_left (Set.Iio t) hinter
    rcases hf.2 t (hinter ht) (hne.mono (nhdsWithin_mono t hsub)) with ⟨L, hL⟩
    exact ⟨L, hL.mono_left (nhdsWithin_mono t hsub)⟩

/-- Every globally regulated function on `𝕋` is regulated on any subset `s`. -/
theorem IsRegulated.isRegulatedOn (hf : IsRegulated 𝕋 f) (s : Set ℝ) : IsRegulatedOn 𝕋 f s :=
  IsRegulatedOn.mono (subset_univ s) hf

/-- Monotonicity of `IsRdContinuousOn` under subset inclusion `s₁ ⊆ s₂`. -/
theorem IsRdContinuousOn.mono (hs : s₁ ⊆ s₂) (hf : IsRdContinuousOn 𝕋 f s₂) :
    IsRdContinuousOn 𝕋 f s₁ := by
  have hinter : s₁ ∩ (𝕋 : Set ℝ) ⊆ s₂ ∩ (𝕋 : Set ℝ) := inter_subset_inter_left _ hs
  refine ⟨fun t ht hne ↦ ?_, fun t ht hne ↦ ?_⟩
  · exact (hf.1 t (hinter ht)
      (hne.mono (nhdsWithin_mono t (inter_subset_inter_left _ hinter)))).mono hinter
  · have hsub := inter_subset_inter_left (Set.Iio t) hinter
    rcases hf.2 t (hinter ht) (hne.mono (nhdsWithin_mono t hsub)) with ⟨L, hL⟩
    exact ⟨L, hL.mono_left (nhdsWithin_mono t hsub)⟩

/-- Every globally `rd`-continuous function on `𝕋` is `rd`-continuous on any subset `s`. -/
theorem isRdContinuousOn_of_isRdContinuous (hf : 𝕋.IsRdContinuous f) (s : Set ℝ) :
    IsRdContinuousOn 𝕋 f s := (isRdContinuousOn_univ_iff.mpr hf).mono (subset_univ s)

/-- On `TimeScale.real`, global `rd`-continuity coincides with ordinary continuity. -/
theorem isRdContinuous_real_iff {f : ℝ → E} : TimeScale.real.IsRdContinuous f ↔ Continuous f := by
  refine ⟨fun hf ↦ continuous_iff_continuousAt.mpr fun t ↦ ?_, fun hf ↦
    continuousOn_isRdContinuous hf.continuousOn⟩
  have hrd : TimeScale.real.IsRightDense t :=
    ⟨mem_real t, ⟨t + 1, mem_real _, lt_add_one t⟩, real_sigma t⟩
  simpa [coe_real, continuousWithinAt_univ] using hf.1 t hrd

end BasicProps

/-- Every function continuous on `s ∩ 𝕋` is `rd`-continuous on `s` relative to `𝕋`. -/
theorem continuousOn_isRdContinuousOn {𝕋 : TimeScale} {f : ℝ → E} {s : Set ℝ}
    (hf : ContinuousOn f (s ∩ (𝕋 : Set ℝ))) : IsRdContinuousOn 𝕋 f s :=
  ⟨fun t ht _ ↦ hf t ht, fun t ht _ ↦ ⟨f t, (hf t ht).mono inter_subset_left⟩⟩

/-- Post-composition with a map continuous on a closed set `U` containing `f '' (s ∩ 𝕋)` preserves
`PaperLib.TimeScale.IsRdContinuousOn`. -/
theorem IsRdContinuousOn.comp_continuousOn_of_isClosed {F : Type*} [TopologicalSpace F]
    {𝕋 : TimeScale} {f : ℝ → E} {s : Set ℝ} (hf : IsRdContinuousOn 𝕋 f s)
    {U : Set E} {g : E → F} (hU : IsClosed U) (hg : ContinuousOn g U)
    (hmap : Set.MapsTo f (s ∩ (𝕋 : Set ℝ)) U) : IsRdContinuousOn 𝕋 (fun t ↦ g (f t)) s := by
  refine ⟨fun t ht hne ↦ (hg (f t) (hmap ht)).comp (hf.1 t ht hne) hmap,
    fun t ht hne ↦ ?_⟩
  rcases hf.2 t ht hne with ⟨L, hL⟩
  have hev : ∀ᶠ x in 𝓝[s ∩ (𝕋 : Set ℝ) ∩ Set.Iio t] t, f x ∈ U :=
    eventually_nhdsWithin_of_forall fun _ hx ↦ hmap hx.1
  exact ⟨g L, (hg L (hU.mem_of_tendsto hL hev)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hL, hev⟩)⟩

/-- Every globally continuous function is `rd`-continuous on any subset `s` relative to `𝕋`. -/
theorem continuous_isRdContinuousOn {𝕋 : TimeScale} {f : ℝ → E} (hf : Continuous f) (s : Set ℝ) :
    IsRdContinuousOn 𝕋 f s :=
  continuousOn_isRdContinuousOn hf.continuousOn

/-- Post-composition with a continuous map preserves `PaperLib.TimeScale.IsRdContinuousOn`. -/
theorem IsRdContinuousOn.comp_continuous {F : Type*} [TopologicalSpace F]
    {𝕋 : TimeScale} {f : ℝ → E} {s : Set ℝ} (hf : IsRdContinuousOn 𝕋 f s)
    {g : E → F} (hg : Continuous g) : IsRdContinuousOn 𝕋 (fun t ↦ g (f t)) s :=
  ⟨fun t ht hne ↦ hg.continuousAt.comp_continuousWithinAt (hf.1 t ht hne),
   fun t ht hne ↦ let ⟨L, hL⟩ := hf.2 t ht hne; ⟨g L, (hg.tendsto L).comp hL⟩⟩

end RegulatedAndRdContinuous

example : IsRdContinuousOn _root_.TimeScale.real (fun t ↦ if t < 1 then (0 : ℝ) else 1)
    (Set.Icc 0 1 ∪ {2}) := by
  have hS : (Set.Icc (0 : ℝ) 1 ∪ {2}) ∩ (_root_.TimeScale.real : Set ℝ) =
      Set.Icc (0 : ℝ) 1 ∪ {2} := by rw [coe_real, inter_univ]
  refine ⟨fun t ht hne ↦ ?_, fun t ht hne ↦ ?_⟩
  · rw [hS] at ht hne ⊢
    rcases ht with ⟨_, ht1⟩ | rfl
    · rcases eq_or_lt_of_le ht1 with rfl | ht1_lt
      · exfalso
        have hbot : 𝓝[(Set.Icc (0 : ℝ) 1 ∪ {2}) ∩ Set.Ioi (1 : ℝ)] 1 = ⊥ := by
          rw [← empty_mem_iff_bot, Metric.mem_nhdsWithin_iff]
          refine ⟨1, zero_lt_one, fun x ⟨hd, hx, hxgt⟩ ↦ ?_⟩
          rw [Metric.mem_ball, Real.dist_eq] at hd
          rcases hx with ⟨_, hx1⟩ | rfl
          · exact not_lt_of_ge hx1 hxgt
          · norm_num at hd
        exact hne.ne hbot
      · have hev : (fun t ↦ if t < (1 : ℝ) then (0 : ℝ) else 1) =ᶠ[𝓝[Set.Icc 0 1 ∪ {2}] t]
            (fun _ ↦ (0 : ℝ)) := by
          rw [eventuallyEq_nhdsWithin_iff]
          filter_upwards [Iio_mem_nhds ht1_lt] with x hx _; exact ite_eq_left hx
        exact continuousWithinAt_const.congr_of_eventuallyEq hev (ite_eq_left ht1_lt)
    · exfalso
      have hbot : 𝓝[(Set.Icc (0 : ℝ) 1 ∪ {2}) ∩ Set.Ioi (2 : ℝ)] 2 = ⊥ := by
        rw [← empty_mem_iff_bot, Metric.mem_nhdsWithin_iff]
        refine ⟨1 / 2, by positivity, fun x ⟨_, hx, hxgt⟩ ↦ ?_⟩
        rw [mem_Ioi] at hxgt
        rcases hx with ⟨_, hx1⟩ | rfl <;> linarith
      exact hne.ne hbot
  · rw [hS] at ht hne ⊢
    rcases ht with ⟨_, ht1⟩ | rfl
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      refine eventuallyEq_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun x hx ↦ ?_)
      exact (ite_eq_left (hx.2.trans_le ht1)).symm
    · exfalso
      have hbot : 𝓝[(Set.Icc (0 : ℝ) 1 ∪ {2}) ∩ Set.Iio (2 : ℝ)] 2 = ⊥ := by
        rw [← empty_mem_iff_bot, Metric.mem_nhdsWithin_iff]
        refine ⟨1 / 2, by positivity, fun x ⟨hd, hx, hxlt⟩ ↦ ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hxlt)] at hd
        rw [mem_Iio] at hxlt
        rcases hx with ⟨_, hx1⟩ | rfl <;> linarith
      exact hne.ne hbot

example : ¬ ContinuousWithinAt (fun t ↦ if t < 1 then (0 : ℝ) else 1)
    ((Set.Icc (0 : ℝ) 1 ∪ {2}) ∩ (_root_.TimeScale.real : Set ℝ)) 1 := by
  intro hcont
  rw [coe_real, inter_univ, Metric.continuousWithinAt_iff] at hcont
  rcases hcont (1 / 2) (by positivity) with ⟨δ, hδ, hsub⟩
  set x := max (1 / 2 : ℝ) (1 - δ / 2)
  have hx_lt : x < 1 := max_lt (by norm_num) (by linarith)
  have hres := hsub (x := x) (Or.inl ⟨by positivity, max_le (by norm_num) (by linarith)⟩) <| by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx_lt)]
    linarith [le_max_right (1 / 2 : ℝ) (1 - δ / 2)]
  rw [ite_eq_left hx_lt, ite_eq_right (lt_irrefl 1), Real.dist_eq] at hres
  norm_num at hres

/-! ### 2. Compact Boundedness, Graininess, and Jump Composition -/

section BoundednessAndGraininess

private lemma exists_local_norm_bound_of_isRegulatedOn {E : Type*} [SeminormedAddCommGroup E]
    {𝕋 : TimeScale} {f : ℝ → E} {K : Set ℝ} (hKT : K ⊆ (𝕋 : Set ℝ))
    (hf : IsRegulatedOn 𝕋 f K) {t : ℝ} (htK : t ∈ K) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ s ∈ K, dist s t < δ → ‖f s‖ ≤ C := by
  have hKT_eq : K ∩ (𝕋 : Set ℝ) = K := inter_eq_self_of_subset_left hKT
  have htT : t ∈ 𝕋 := hKT htK
  have hright : ∃ δ₁ > 0, ∃ C₁ ≥ 0, ∀ s ∈ K, t < s → dist s t < δ₁ → ‖f s‖ ≤ C₁ := by
    by_cases hneR : (𝓝[K ∩ (𝕋 : Set ℝ) ∩ Set.Ioi t] t).NeBot
    · rcases hf.1 t ⟨htK, htT⟩ hneR with ⟨L, hL⟩
      rw [hKT_eq] at hL
      rcases Metric.mem_nhdsWithin_iff.mp (hL (Metric.ball_mem_nhds L zero_lt_one)) with
        ⟨δ₁, hδ₁, hsub⟩
      refine ⟨δ₁, hδ₁, ‖L‖ + 1, by positivity, fun s hsK hts hd ↦ ?_⟩
      have hb : dist (f s) L < 1 := Metric.mem_ball.mp (hsub ⟨hd, hsK, hts⟩)
      rw [dist_eq_norm] at hb; linarith [norm_sub_norm_le (f s) L]
    · rw [Filter.not_neBot, ← empty_mem_iff_bot, Metric.mem_nhdsWithin_iff] at hneR
      rcases hneR with ⟨δ₁, hδ₁, hsub⟩
      exact ⟨δ₁, hδ₁, 0, le_rfl, fun s hsK hts hd ↦
        absurd (hsub ⟨hd, ⟨hsK, hKT hsK⟩, hts⟩) (notMem_empty s)⟩
  have hleft : ∃ δ₂ > 0, ∃ C₂ ≥ 0, ∀ s ∈ K, s < t → dist s t < δ₂ → ‖f s‖ ≤ C₂ := by
    by_cases hneL : (𝓝[K ∩ (𝕋 : Set ℝ) ∩ Set.Iio t] t).NeBot
    · rcases hf.2 t ⟨htK, htT⟩ hneL with ⟨L, hL⟩
      rw [hKT_eq] at hL
      rcases Metric.mem_nhdsWithin_iff.mp (hL (Metric.ball_mem_nhds L zero_lt_one)) with
        ⟨δ₂, hδ₂, hsub⟩
      refine ⟨δ₂, hδ₂, ‖L‖ + 1, by positivity, fun s hsK hst hd ↦ ?_⟩
      have hb : dist (f s) L < 1 := Metric.mem_ball.mp (hsub ⟨hd, hsK, hst⟩)
      rw [dist_eq_norm] at hb; linarith [norm_sub_norm_le (f s) L]
    · rw [Filter.not_neBot, ← empty_mem_iff_bot, Metric.mem_nhdsWithin_iff] at hneL
      rcases hneL with ⟨δ₂, hδ₂, hsub⟩
      exact ⟨δ₂, hδ₂, 0, le_rfl, fun s hsK hst hd ↦
        absurd (hsub ⟨hd, ⟨hsK, hKT hsK⟩, hst⟩) (notMem_empty s)⟩
  rcases hright with ⟨δ₁, hδ₁, C₁, hC₁, hr⟩
  rcases hleft with ⟨δ₂, hδ₂, C₂, hC₂, hl⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, max ‖f t‖ (max C₁ C₂), by positivity, fun s hsK hd ↦ ?_⟩
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · exact (hl s hsK hlt (hd.trans_le (min_le_right _ _))).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · exact le_max_left _ _
  · exact (hr s hsK hgt (hd.trans_le (min_le_left _ _))).trans
      ((le_max_left _ _).trans (le_max_right _ _))

/-- Every regulated function `f : ℝ → E` into a seminormed group is uniformly bounded in norm on
any compact subset `K ⊆ 𝕋`. -/
theorem IsRegulatedOn.exists_norm_le_of_isCompact {E : Type*} [SeminormedAddCommGroup E]
    {𝕋 : TimeScale} {f : ℝ → E} {K : Set ℝ} (hKT : K ⊆ (𝕋 : Set ℝ)) (hK : IsCompact K)
    (hf : IsRegulatedOn 𝕋 f K) : ∃ M ≥ 0, ∀ t ∈ K, ‖f t‖ ≤ M := by
  classical
  choose δ hδ C hC hbound using fun t : K ↦ exists_local_norm_bound_of_isRegulatedOn hKT hf t.2
  rcases hK.elim_finite_subcover (fun t : K ↦ Metric.ball t.1 (δ t)) (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hδ ⟨x, hx⟩)⟩) with ⟨F, hF⟩
  refine ⟨∑ t ∈ F, C t, Finset.sum_nonneg fun t _ ↦ hC t, fun s hsK ↦ ?_⟩
  have hsU := hF hsK; simp only [mem_iUnion] at hsU
  rcases hsU with ⟨t, htF, hball⟩
  exact (hbound t s hsK (Metric.mem_ball.mp hball)).trans
    (Finset.single_le_sum (fun u _ ↦ hC u) htF)

/-- Every function regulated on `𝕋.Icc a b` is uniformly bounded in norm on `𝕋.Icc a b`. -/
theorem IsRegulatedOn.exists_norm_le_Icc {E : Type*} [SeminormedAddCommGroup E]
    {𝕋 : TimeScale} {f : ℝ → E} {a b : ℝ} (hf : IsRegulatedOn 𝕋 f (𝕋.Icc a b)) :
    ∃ M ≥ 0, ∀ t ∈ 𝕋.Icc a b, ‖f t‖ ≤ M :=
  hf.exists_norm_le_of_isCompact (𝕋.Icc_subset_carrier a b) (𝕋.isCompact_Icc a b)

/-- Every function `rd`-continuous on `𝕋.Icc a b` is uniformly bounded in norm on `𝕋.Icc a b`. -/
theorem IsRdContinuousOn.exists_norm_le_Icc {E : Type*} [SeminormedAddCommGroup E]
    {𝕋 : TimeScale} {f : ℝ → E} {a b : ℝ} (hf : IsRdContinuousOn 𝕋 f (𝕋.Icc a b)) :
    ∃ M ≥ 0, ∀ t ∈ 𝕋.Icc a b, ‖f t‖ ≤ M := hf.isRegulatedOn.exists_norm_le_Icc

/-- On any subset `s`, the forward graininess `𝕋.mu` is `rd`-continuous. -/
theorem isRdContinuousOn_mu (𝕋 : TimeScale) (s : Set ℝ) : IsRdContinuousOn 𝕋 𝕋.mu s :=
  isRdContinuousOn_of_isRdContinuous (isRdContinuous_mu 𝕋) s

/-- If `f : ℝ → E` is continuous on `s' ∩ 𝕋`, `s ∩ 𝕋 ⊆ s' ∩ 𝕋`, and `𝕋.sigma` maps `s ∩ 𝕋` into
`s' ∩ 𝕋`, then `t ↦ f (𝕋.sigma t)` is `rd`-continuous on `s`. -/
theorem isRdContinuousOn_comp_sigma_of_continuousOn {E : Type*} [TopologicalSpace E]
    {𝕋 : TimeScale} {f : ℝ → E} {s s' : Set ℝ} (hf : ContinuousOn f (s' ∩ (𝕋 : Set ℝ)))
    (hs : s ∩ (𝕋 : Set ℝ) ⊆ s' ∩ (𝕋 : Set ℝ))
    (hmap : Set.MapsTo 𝕋.sigma (s ∩ (𝕋 : Set ℝ)) (s' ∩ (𝕋 : Set ℝ))) :
    IsRdContinuousOn 𝕋 (fun t ↦ f (𝕋.sigma t)) s := by
  refine ⟨fun t ht hne ↦ ?_, fun t ht _ ↦ ?_⟩
  · have hsig : 𝕋.sigma t = t := (isRightDense_of_neBot_nhdsWithin_Ioi hne).sigma_eq
    have hmu_c : ContinuousWithinAt 𝕋.mu (s ∩ (𝕋 : Set ℝ)) t :=
      (isRdContinuousOn_mu 𝕋 s).1 t ht hne
    have hsig_eq : 𝕋.sigma = fun x ↦ x + 𝕋.mu x := funext fun x ↦ by rw [mu_def]; ring
    have hsig_c : ContinuousWithinAt 𝕋.sigma (s ∩ (𝕋 : Set ℝ)) t := by
      rw [hsig_eq]; exact continuousWithinAt_id.add hmu_c
    exact (hf (𝕋.sigma t) (hsig.symm ▸ hs ht)).comp hsig_c hmap
  · refine ⟨f t, (hf t (hs ht)).tendsto.comp <| tendsto_nhdsWithin_iff.mpr
      ⟨Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ⟨ε, hε, fun x hx hd ↦ ?_⟩,
       eventually_nhdsWithin_of_forall fun x hx ↦ hmap hx.1⟩⟩
    have h1 := 𝕋.le_sigma x; have h2 := sigma_le_of_mem_of_lt ht.2 hx.2
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2)] at hd; linarith

/-- If `f : ℝ → E` is continuous on `𝕋`, then `t ↦ f (𝕋.sigma t)` is `rd`-continuous on `𝕋`. -/
theorem isRdContinuous_comp_sigma_of_continuousOn {E : Type*} [TopologicalSpace E]
    {𝕋 : TimeScale} {f : ℝ → E} (hf : ContinuousOn f (𝕋 : Set ℝ)) :
    𝕋.IsRdContinuous (fun t ↦ f (𝕋.sigma t)) :=
  isRdContinuousOn_univ_iff.mp <|
    isRdContinuousOn_comp_sigma_of_continuousOn (s' := Set.univ)
      (by simpa using hf) Subset.rfl (fun _ hx ↦ ⟨trivial, sigma_mem hx.2⟩)

/-- For `b ∈ 𝕋`, if `f` is continuous on `𝕋.Icc a b`, then `t ↦ f (𝕋.sigma t)` is
`rd`-continuous on `𝕋.Ico a b`. -/
theorem isRdContinuousOn_comp_sigma_Ico_of_continuousOn {E : Type*} [TopologicalSpace E]
    {𝕋 : TimeScale} {f : ℝ → E} {a b : ℝ} (hb : b ∈ 𝕋) (hf : ContinuousOn f (𝕋.Icc a b)) :
    IsRdContinuousOn 𝕋 (fun t ↦ f (𝕋.sigma t)) (𝕋.Ico a b) := by
  have h_Icc : 𝕋.Icc a b ∩ (𝕋 : Set ℝ) = 𝕋.Icc a b :=
    inter_eq_self_of_subset_left (𝕋.Icc_subset_carrier a b)
  have h_Ico : 𝕋.Ico a b ∩ (𝕋 : Set ℝ) = 𝕋.Ico a b :=
    inter_eq_self_of_subset_left (𝕋.Ico_subset_carrier a b)
  refine isRdContinuousOn_comp_sigma_of_continuousOn (s' := 𝕋.Icc a b) (by rwa [h_Icc])
    (by
      rw [h_Ico, h_Icc]; intro x hx
      rcases mem_Ico.mp hx with ⟨hax, hxb, hxT⟩
      exact mem_Icc.mpr ⟨hax, hxb.le, hxT⟩)
    fun x hx ↦ by rw [h_Ico] at hx; rw [h_Icc]; exact sigma_mem_Icc_of_mem_Ico hb hx

end BoundednessAndGraininess

/-! ### 3. Algebraic Closure, Uniform Limits, and Product/Matrix Characterizations -/

section RdContinuousAlgebra

/-- Pairing two `IsRdContinuousOn` functions into a product space. -/
theorem IsRdContinuousOn.prodMk {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {𝕋 : TimeScale} {f : ℝ → E} {g : ℝ → F} {s : Set ℝ}
    (hf : IsRdContinuousOn 𝕋 f s) (hg : IsRdContinuousOn 𝕋 g s) :
    IsRdContinuousOn 𝕋 (fun t ↦ (f t, g t)) s :=
  ⟨fun t ht hne ↦ (hf.1 t ht hne).prodMk_nhds (hg.1 t ht hne),
   fun t ht hne ↦ by
     rcases hf.2 t ht hne with ⟨L₁, hL₁⟩; rcases hg.2 t ht hne with ⟨L₂, hL₂⟩
     exact ⟨(L₁, L₂), hL₁.prodMk_nhds hL₂⟩⟩

/-- Constant functions are `rd`-continuous on any subset `s`. -/
theorem isRdContinuousOn_const {E : Type*} [TopologicalSpace E]
    (𝕋 : TimeScale) (c : E) (s : Set ℝ) : IsRdContinuousOn 𝕋 (fun _ ↦ c) s :=
  continuous_isRdContinuousOn continuous_const s

/-- Addition preserves `IsRdContinuousOn`. -/
theorem IsRdContinuousOn.add {E : Type*} [TopologicalSpace E] [Add E] [ContinuousAdd E]
    {𝕋 : TimeScale} {f g : ℝ → E} {s : Set ℝ}
    (hf : IsRdContinuousOn 𝕋 f s) (hg : IsRdContinuousOn 𝕋 g s) :
    IsRdContinuousOn 𝕋 (fun t ↦ f t + g t) s := (hf.prodMk hg).comp_continuous continuous_add

/-- Finite sums preserve `IsRdContinuousOn`. -/
theorem IsRdContinuousOn.finset_sum {ι E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [ContinuousAdd E] {𝕋 : TimeScale} {I : Finset ι} {f : ι → ℝ → E} {s : Set ℝ}
    (hf : ∀ i ∈ I, IsRdContinuousOn 𝕋 (f i) s) :
    IsRdContinuousOn 𝕋 (fun t ↦ ∑ i ∈ I, f i t) s := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using isRdContinuousOn_const 𝕋 (0 : E) s
  | @insert a J haJ ih =>
    simp only [Finset.sum_insert haJ]
    exact (hf a (Finset.mem_insert_self a J)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Negation preserves `IsRdContinuousOn`. -/
theorem IsRdContinuousOn.neg {E : Type*} [TopologicalSpace E] [Neg E] [ContinuousNeg E]
    {𝕋 : TimeScale} {f : ℝ → E} {s : Set ℝ} (hf : IsRdContinuousOn 𝕋 f s) :
    IsRdContinuousOn 𝕋 (fun t ↦ -f t) s := hf.comp_continuous continuous_neg

/-- Subtraction preserves `IsRdContinuousOn`. -/
theorem IsRdContinuousOn.sub {E : Type*} [TopologicalSpace E] [Sub E] [ContinuousSub E]
    {𝕋 : TimeScale} {f g : ℝ → E} {s : Set ℝ}
    (hf : IsRdContinuousOn 𝕋 f s) (hg : IsRdContinuousOn 𝕋 g s) :
    IsRdContinuousOn 𝕋 (fun t ↦ f t - g t) s := (hf.prodMk hg).comp_continuous continuous_sub

/-- Scalar multiplication preserves `IsRdContinuousOn`. -/
theorem IsRdContinuousOn.smul {𝕜 E : Type*} [TopologicalSpace 𝕜] [TopologicalSpace E]
    [SMul 𝕜 E] [ContinuousSMul 𝕜 E] {𝕋 : TimeScale} {c : ℝ → 𝕜} {f : ℝ → E} {s : Set ℝ}
    (hc : IsRdContinuousOn 𝕋 c s) (hf : IsRdContinuousOn 𝕋 f s) :
    IsRdContinuousOn 𝕋 (fun t ↦ c t • f t) s :=
  (hc.prodMk hf).comp_continuous continuous_smul

/-- Constant scalar multiplication preserves `IsRdContinuousOn`. -/
theorem IsRdContinuousOn.const_smul {𝕜 E : Type*} [TopologicalSpace E]
    [SMul 𝕜 E] [ContinuousConstSMul 𝕜 E] {𝕋 : TimeScale} {f : ℝ → E} {s : Set ℝ} (c : 𝕜)
    (hf : IsRdContinuousOn 𝕋 f s) : IsRdContinuousOn 𝕋 (fun t ↦ c • f t) s :=
  hf.comp_continuous (continuous_const_smul c)

/-- Multiplication in any topological multiplicative type preserves `IsRdContinuousOn`. -/
theorem IsRdContinuousOn.mul {A : Type*} [TopologicalSpace A] [Mul A] [ContinuousMul A]
    {𝕋 : TimeScale} {f g : ℝ → A} {s : Set ℝ}
    (hf : IsRdContinuousOn 𝕋 f s) (hg : IsRdContinuousOn 𝕋 g s) :
    IsRdContinuousOn 𝕋 (fun t ↦ f t * g t) s := (hf.prodMk hg).comp_continuous continuous_mul

section Division
variable {𝕂 : Type*} [NormedDivisionRing 𝕂] {𝕋 : TimeScale} {f g : ℝ → 𝕂} {s : Set ℝ}

/-- Pointwise inversion preserves `IsRdContinuousOn` under a uniform positive lower norm bound on
`s ∩ 𝕋`. -/
theorem IsRdContinuousOn.inv_of_norm_ge (hg : IsRdContinuousOn 𝕋 g s)
    (hge : ∃ c > 0, ∀ t ∈ s ∩ (𝕋 : Set ℝ), c ≤ ‖g t‖) :
    IsRdContinuousOn 𝕋 (fun t ↦ (g t)⁻¹) s := by
  rcases hge with ⟨c, hc, hbound⟩
  have hcont : ContinuousOn Inv.inv {z : 𝕂 | c ≤ ‖z‖} := fun _ hz ↦
    (continuousAt_inv₀ (norm_pos_iff.mp (hc.trans_le hz))).continuousWithinAt
  exact hg.comp_continuousOn_of_isClosed (isClosed_le continuous_const continuous_norm) hcont hbound

/-- Pointwise division preserves `IsRdContinuousOn` under a uniform positive lower norm bound on
`s ∩ 𝕋`. -/
theorem IsRdContinuousOn.div_of_norm_ge (hf : IsRdContinuousOn 𝕋 f s)
    (hg : IsRdContinuousOn 𝕋 g s) (hge : ∃ c > 0, ∀ t ∈ s ∩ (𝕋 : Set ℝ), c ≤ ‖g t‖) :
    IsRdContinuousOn 𝕋 (fun t ↦ f t / g t) s := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv_of_norm_ge hge)

/-- If `g` is continuous and nonzero on `s ∩ 𝕋`, then `t ↦ (g t)⁻¹` is `rd`-continuous on `s`. -/
theorem IsRdContinuousOn.inv_of_continuousOn (hg : ContinuousOn g (s ∩ (𝕋 : Set ℝ)))
    (h0 : ∀ t ∈ s ∩ (𝕋 : Set ℝ), g t ≠ 0) : IsRdContinuousOn 𝕋 (fun t ↦ (g t)⁻¹) s :=
  continuousOn_isRdContinuousOn (hg.inv₀ h0)

/-- If `f` is `rd`-continuous on `s` and `g` is continuous and nonzero on `s ∩ 𝕋`, then
`t ↦ f t / g t` is `rd`-continuous on `s`. -/
theorem IsRdContinuousOn.div_of_continuousOn (hf : IsRdContinuousOn 𝕋 f s)
    (hg : ContinuousOn g (s ∩ (𝕋 : Set ℝ))) (h0 : ∀ t ∈ s ∩ (𝕋 : Set ℝ), g t ≠ 0) :
    IsRdContinuousOn 𝕋 (fun t ↦ f t / g t) s := by
  simpa only [div_eq_mul_inv] using hf.mul (IsRdContinuousOn.inv_of_continuousOn hg h0)

end Division

/-- Uniform limits on `s ∩ 𝕋` into a complete metric space preserve `IsRdContinuousOn`. -/
theorem IsRdContinuousOn.of_tendstoUniformlyOn {ι E : Type*} [Nonempty ι] [SemilatticeSup ι]
    [MetricSpace E] [CompleteSpace E] {𝕋 : TimeScale} {F : ι → ℝ → E} {f : ℝ → E} {s : Set ℝ}
    (hF : ∀ n, IsRdContinuousOn 𝕋 (F n) s)
    (hunif : TendstoUniformlyOn F f Filter.atTop (s ∩ (𝕋 : Set ℝ))) :
    IsRdContinuousOn 𝕋 f s := by
  refine ⟨fun t ht hne ↦ ?_, fun t ht hne ↦ ?_⟩
  · rw [Metric.continuousWithinAt_iff]; intro ε hε
    rcases (Metric.tendstoUniformlyOn_iff.mp hunif (ε / 3) (by positivity)).exists with ⟨N, hN⟩
    rcases Metric.continuousWithinAt_iff.mp ((hF N).1 t ht hne) (ε / 3) (by positivity) with
      ⟨δ, hδ, hFN⟩
    refine ⟨δ, hδ, fun x hx hd ↦ ?_⟩
    have h3 : dist (F N t) (f t) < ε / 3 := by rw [dist_comm]; exact hN t ht
    linarith [dist_triangle4 (f x) (F N x) (F N t) (f t), hN x hx, hFN hx hd]
  · refine CompleteSpace.complete (Metric.cauchy_iff.mpr ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩)
    rcases (Metric.tendstoUniformlyOn_iff.mp hunif (ε / 3) (by positivity)).exists with ⟨N, hN⟩
    rcases (hF N).2 t ht hne with ⟨L, hL⟩
    refine ⟨f '' ((s ∩ (𝕋 : Set ℝ) ∩ Set.Iio t) ∩ (F N) ⁻¹' Metric.ball L (ε / 6)),
      Filter.image_mem_map (Filter.inter_mem self_mem_nhdsWithin
        (hL (Metric.ball_mem_nhds L (by positivity)))), ?_⟩
    rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩ _ ⟨y, ⟨hy1, hy2⟩, rfl⟩
    rw [mem_preimage, Metric.mem_ball] at hx2 hy2
    have hy2' : dist L (F N y) < ε / 6 := by rw [dist_comm]; exact hy2
    have h3 : dist (F N y) (f y) < ε / 3 := by rw [dist_comm]; exact hN y hy1.1
    linarith [dist_triangle4 (f x) (F N x) (F N y) (f y),
      dist_triangle (F N x) L (F N y), hN x hx1.1]

/-- Coordinatewise characterization of `IsRdContinuousOn` into a dependent product `∀ i, E i`. -/
theorem isRdContinuousOn_pi_iff {ι : Type*} {E : ι → Type*} [∀ i, TopologicalSpace (E i)]
    {𝕋 : TimeScale} {f : ℝ → ∀ i, E i} {s : Set ℝ} :
    IsRdContinuousOn 𝕋 f s ↔ ∀ i, IsRdContinuousOn 𝕋 (fun t ↦ f t i) s := by
  refine ⟨fun hf i ↦ hf.comp_continuous (continuous_apply i), fun hf ↦
    ⟨fun t ht hne ↦ continuousWithinAt_pi.mpr fun i ↦ (hf i).1 t ht hne,
     fun t ht hne ↦ ?_⟩⟩
  choose L hL using fun i ↦ (hf i).2 t ht hne
  exact ⟨L, tendsto_pi_nhds.mpr hL⟩

/-- Entrywise characterization of `IsRdContinuousOn` for `A : ℝ → Matrix m n 𝕜`. -/
theorem isRdContinuousOn_matrix_iff {m n 𝕜 : Type*} [TopologicalSpace 𝕜]
    {𝕋 : TimeScale} {A : ℝ → Matrix m n 𝕜} {s : Set ℝ} :
    IsRdContinuousOn 𝕋 A s ↔ ∀ i j, IsRdContinuousOn 𝕋 (fun t ↦ A t i j) s := by
  refine ⟨fun hA i j ↦ hA.comp_continuous (continuous_apply_apply i j), fun hA ↦ ?_⟩
  have hf : IsRdContinuousOn 𝕋 (fun t (i : m) (j : n) ↦ A t i j) s :=
    isRdContinuousOn_pi_iff.mpr fun i ↦ isRdContinuousOn_pi_iff.mpr fun j ↦ hA i j
  exact (hf.comp_continuous (continuous_matrixOf.mpr continuous_id)).congr
    fun _ _ ↦ by ext; rfl

/-- Continuous linear maps preserve `PaperLib.TimeScale.IsRdContinuousOn`. -/
theorem IsRdContinuousOn.comp_continuousLinearMap {𝕜 E F : Type*} [Semiring 𝕜]
    [TopologicalSpace E] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace F] [AddCommMonoid F] [Module 𝕜 F]
    {𝕋 : TimeScale} {f : ℝ → E} {s : Set ℝ} (hf : IsRdContinuousOn 𝕋 f s)
    (L : E →L[𝕜] F) : IsRdContinuousOn 𝕋 (fun t ↦ L (f t)) s :=
  hf.comp_continuous L.continuous

/-- Continuous bilinear pairings preserve `PaperLib.TimeScale.IsRdContinuousOn`. -/
theorem isRdContinuousOn_bilinear {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    (B : E →L[𝕜] F →L[𝕜] G) {𝕋 : TimeScale} {f : ℝ → E} {g : ℝ → F} {s : Set ℝ}
    (hf : IsRdContinuousOn 𝕋 f s) (hg : IsRdContinuousOn 𝕋 g s) :
    IsRdContinuousOn 𝕋 (fun t ↦ B (f t) (g t)) s :=
  (hf.prodMk hg).comp_continuous B.isBoundedBilinearMap.continuous

end RdContinuousAlgebra

/-! ### 4. Vector-Valued Hilger Δ-Differentiation: Core API, Uniqueness, and Bridge -/

section VecDeltaDerivCore
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `HasVecDeltaDerivAt 𝕋 f f' t` states that `t ∈ 𝕋.kappaTop` and `f' : E` is a vector-valued
Hilger `Δ`-derivative of `f : ℝ → E` at `t` along `𝕋`. -/
def HasVecDeltaDerivAt (𝕋 : TimeScale) (f : ℝ → E) (f' : E) (t : ℝ) : Prop :=
  t ∈ 𝕋.kappaTop ∧ ∀ ε > 0, ∃ δ > 0, ∀ s ∈ (𝕋 : Set ℝ), |s - t| < δ →
    ‖(f (𝕋.sigma t) - f s) - (𝕋.sigma t - s) • f'‖ ≤ ε * |𝕋.sigma t - s|

/-- Characterization of `PaperLib.TimeScale.HasVecDeltaDerivAt`. -/
theorem hasVecDeltaDerivAt_iff {𝕋 : TimeScale} {f : ℝ → E} {f' : E} {t : ℝ} :
    HasVecDeltaDerivAt 𝕋 f f' t ↔
      t ∈ 𝕋.kappaTop ∧ ∀ ε > 0, ∃ δ > 0, ∀ s ∈ (𝕋 : Set ℝ), |s - t| < δ →
        ‖(f (𝕋.sigma t) - f s) - (𝕋.sigma t - s) • f'‖ ≤ ε * |𝕋.sigma t - s| := by rfl

/-- `f : ℝ → E` is Hilger `Δ`-differentiable at `t` along `𝕋` if it admits a vector-valued
`Δ`-derivative at `t`. -/
def VecDeltaDifferentiableAt (𝕋 : TimeScale) (f : ℝ → E) (t : ℝ) : Prop :=
  ∃ f' : E, HasVecDeltaDerivAt 𝕋 f f' t

/-- Characterization of `PaperLib.TimeScale.VecDeltaDifferentiableAt`. -/
theorem vecDeltaDifferentiableAt_iff {𝕋 : TimeScale} {f : ℝ → E} {t : ℝ} :
    VecDeltaDifferentiableAt 𝕋 f t ↔ ∃ f' : E, HasVecDeltaDerivAt 𝕋 f f' t := by rfl

/-- The vector-valued Hilger `Δ`-derivative of `f : ℝ → E` at `t` along `𝕋`, defaulting to `0`
when `f` is not `Δ`-differentiable at `t`. -/
noncomputable def vecDeltaDeriv (𝕋 : TimeScale) (f : ℝ → E) (t : ℝ) : E := by
  classical
  exact if h : VecDeltaDifferentiableAt 𝕋 f t then
    Exists.choose (vecDeltaDifferentiableAt_iff.mp h) else 0

/-- Unfolding lemma for `PaperLib.TimeScale.vecDeltaDeriv`. -/
theorem vecDeltaDeriv_def (𝕋 : TimeScale) (f : ℝ → E) (t : ℝ) :
    vecDeltaDeriv 𝕋 f t = @dite E (VecDeltaDifferentiableAt 𝕋 f t) (Classical.propDecidable _)
      (fun h ↦ Exists.choose (vecDeltaDifferentiableAt_iff.mp h)) (fun _ ↦ 0) := by rfl

section PointAPI
variable {𝕋 : TimeScale} {f g : ℝ → E} {f' f'₁ f'₂ : E} {t : ℝ}

/-- Membership in `𝕋.kappaTop` from `HasVecDeltaDerivAt 𝕋 f f' t`. -/
theorem HasVecDeltaDerivAt.mem_kappaTop (h : HasVecDeltaDerivAt 𝕋 f f' t) : t ∈ 𝕋.kappaTop := h.1

/-- Membership in `𝕋` from `HasVecDeltaDerivAt 𝕋 f f' t`. -/
theorem HasVecDeltaDerivAt.mem (h : HasVecDeltaDerivAt 𝕋 f f' t) : t ∈ 𝕋 :=
  𝕋.kappaTop_subset_carrier h.1

/-- `HasVecDeltaDerivAt` implies `VecDeltaDifferentiableAt`. -/
theorem HasVecDeltaDerivAt.vecDeltaDifferentiableAt (h : HasVecDeltaDerivAt 𝕋 f f' t) :
    VecDeltaDifferentiableAt 𝕋 f t := ⟨f', h⟩

/-- Membership in `𝕋.kappaTop` from `VecDeltaDifferentiableAt 𝕋 f t`. -/
theorem VecDeltaDifferentiableAt.mem_kappaTop (h : VecDeltaDifferentiableAt 𝕋 f t) :
    t ∈ 𝕋.kappaTop := let ⟨_, hf'⟩ := h; hf'.mem_kappaTop

/-- Membership in `𝕋` from `VecDeltaDifferentiableAt 𝕋 f t`. -/
theorem VecDeltaDifferentiableAt.mem (h : VecDeltaDifferentiableAt 𝕋 f t) : t ∈ 𝕋 :=
  let ⟨_, hf'⟩ := h; hf'.mem

/-- If `f` is `Δ`-differentiable at `t`, then `vecDeltaDeriv 𝕋 f t` is a `Δ`-derivative of `f`
at `t`. -/
theorem VecDeltaDifferentiableAt.hasVecDeltaDerivAt (h : VecDeltaDifferentiableAt 𝕋 f t) :
    HasVecDeltaDerivAt 𝕋 f (vecDeltaDeriv 𝕋 f t) t := by
  rw [vecDeltaDeriv_def]; split_ifs
  exact Exists.choose_spec (vecDeltaDifferentiableAt_iff.mp h)

/-- When `f` is not `Δ`-differentiable at `t`, `vecDeltaDeriv 𝕋 f t = 0`. -/
theorem vecDeltaDeriv_of_not_vecDeltaDifferentiableAt (h : ¬ VecDeltaDifferentiableAt 𝕋 f t) :
    vecDeltaDeriv 𝕋 f t = 0 := by rw [vecDeltaDeriv_def]; split_ifs; rfl

/-- Local congruence of `HasVecDeltaDerivAt` when `f` and `g` agree near `t` in `𝕋` and at
`𝕋.sigma t`. -/
theorem HasVecDeltaDerivAt.congr_of_eventuallyEq (hf : HasVecDeltaDerivAt 𝕋 f f' t)
    (heq : f =ᶠ[𝓝[(𝕋 : Set ℝ)] t] g) (hsig : f (𝕋.sigma t) = g (𝕋.sigma t)) :
    HasVecDeltaDerivAt 𝕋 g f' t := by
  refine ⟨hf.1, fun ε hε ↦ ?_⟩
  rcases hf.2 ε hε with ⟨δ₁, hδ₁, h₁⟩
  rcases Metric.mem_nhdsWithin_iff.mp heq with ⟨δ₂, hδ₂, h₂⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hd ↦ ?_⟩
  have hfg : f s = g s :=
    h₂ ⟨Metric.mem_ball.mpr (by rw [Real.dist_eq]; exact hd.trans_le (min_le_right _ _)), hs⟩
  rw [← hsig, ← hfg]; exact h₁ s hs (hd.trans_le (min_le_left _ _))

/-- Jump-step identity `f (𝕋.sigma t) = f t + 𝕋.mu t • f'`. -/
theorem HasVecDeltaDerivAt.sigma_apply (h : HasVecDeltaDerivAt 𝕋 f f' t) :
    f (𝕋.sigma t) = f t + 𝕋.mu t • f' := by
  have hmu : 0 ≤ 𝕋.mu t := 𝕋.mu_nonneg t
  suffices hv : (f (𝕋.sigma t) - f t) - 𝕋.mu t • f' = 0 by
    exact sub_eq_zero.mp (by rw [← sub_sub]; exact hv)
  by_contra hne
  have hpos : 0 < ‖(f (𝕋.sigma t) - f t) - 𝕋.mu t • f'‖ := norm_pos_iff.mpr hne
  set v := (f (𝕋.sigma t) - f t) - 𝕋.mu t • f'
  set ε := ‖v‖ / (2 * (𝕋.mu t + 1))
  have hε : 0 < ε := by positivity
  rcases h.2 ε hε with ⟨δ, hδ, hbound⟩
  have ht := hbound t h.mem (by simp [hδ])
  rw [← mu_def, abs_of_nonneg hmu] at ht
  have hlt : ε * 𝕋.mu t < ‖v‖ :=
    calc ε * 𝕋.mu t < ε * (2 * (𝕋.mu t + 1)) := mul_lt_mul_of_pos_left (by linarith) hε
      _ = ‖v‖ := div_mul_cancel₀ ‖v‖ (by positivity)
  linarith

/-- Continuity within `𝕋` at every `Δ`-differentiable point `t`. -/
theorem HasVecDeltaDerivAt.continuousWithinAt (h : HasVecDeltaDerivAt 𝕋 f f' t) :
    ContinuousWithinAt f (𝕋 : Set ℝ) t := by
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  have hmu : 0 ≤ 𝕋.mu t := 𝕋.mu_nonneg t
  set ε₁ := ε / (2 * (𝕋.mu t + 1))
  have hε₁ : 0 < ε₁ := by positivity
  rcases h.2 ε₁ hε₁ with ⟨δ₁, hδ₁, hbound⟩
  set δ₂ := (ε / 2) / (ε₁ + ‖f'‖ + 1)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ (by positivity), fun s hs hd ↦ ?_⟩
  rw [Real.dist_eq] at hd
  have hb := hbound s hs (hd.trans_le (min_le_left _ _))
  have hrew : (f (𝕋.sigma t) - f s) - (𝕋.sigma t - s) • f' = (f t - f s) - (t - s) • f' := by
    rw [h.sigma_apply, show 𝕋.sigma t - s = 𝕋.mu t + (t - s) by rw [mu_def]; ring, add_smul]; abel
  rw [hrew] at hb
  have habs_sig : |𝕋.sigma t - s| ≤ 𝕋.mu t + |s - t| := by
    rw [show 𝕋.sigma t - s = 𝕋.mu t + (t - s) by rw [mu_def]; ring, abs_sub_comm s t]
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hmu])
  have hnd : ‖f s - f t‖ ≤ ε₁ * 𝕋.mu t + (ε₁ + ‖f'‖) * |s - t| :=
    calc ‖f s - f t‖
        = ‖((f t - f s) - (t - s) • f') + (t - s) • f'‖ := by rw [norm_sub_rev, sub_add_cancel]
      _ ≤ ‖(f t - f s) - (t - s) • f'‖ + ‖(t - s) • f'‖ := norm_add_le _ _
      _ ≤ ε₁ * |𝕋.sigma t - s| + |s - t| * ‖f'‖ := by
          gcongr; rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
      _ ≤ ε₁ * (𝕋.mu t + |s - t|) + |s - t| * ‖f'‖ := by gcongr
      _ = ε₁ * 𝕋.mu t + (ε₁ + ‖f'‖) * |s - t| := by ring
  have hp1 : ε₁ * 𝕋.mu t < ε / 2 :=
    calc ε₁ * 𝕋.mu t < ε₁ * (𝕋.mu t + 1) := mul_lt_mul_of_pos_left (by linarith) hε₁
      _ = ε / 2 := by dsimp [ε₁]; field_simp
  have hp2 : (ε₁ + ‖f'‖) * |s - t| < ε / 2 :=
    calc (ε₁ + ‖f'‖) * |s - t|
        ≤ (ε₁ + ‖f'‖ + 1) * |s - t| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (ε₁ + ‖f'‖ + 1) * δ₂ :=
          mul_lt_mul_of_pos_left (hd.trans_le (min_le_right _ _)) (by positivity)
      _ = ε / 2 := mul_div_cancel₀ (ε / 2) (by positivity)
  rw [dist_eq_norm]; linarith

/-- `VecDeltaDifferentiableAt` implies continuity within `𝕋`. -/
theorem VecDeltaDifferentiableAt.continuousWithinAt (h : VecDeltaDifferentiableAt 𝕋 f t) :
    ContinuousWithinAt f (𝕋 : Set ℝ) t := let ⟨_, hf'⟩ := h; hf'.continuousWithinAt

/-- Right-scattered characterization of `HasVecDeltaDerivAt` when `t ∈ 𝕋.kappaTop` and
`t < 𝕋.sigma t`. -/
theorem hasVecDeltaDerivAt_iff_of_lt_sigma (ht : t ∈ 𝕋.kappaTop) (hrs : t < 𝕋.sigma t) :
    HasVecDeltaDerivAt 𝕋 f f' t ↔
      ContinuousWithinAt f (𝕋 : Set ℝ) t ∧ f' = (𝕋.mu t)⁻¹ • (f (𝕋.sigma t) - f t) := by
  have hmu_pos : 0 < 𝕋.mu t := by rw [mu_def]; linarith
  have hmu_ne : 𝕋.mu t ≠ 0 := ne_of_gt hmu_pos
  constructor
  · intro h; refine ⟨h.continuousWithinAt, ?_⟩
    rw [h.sigma_apply, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hmu_ne, one_smul]
  · rintro ⟨hcont, rfl⟩; refine ⟨ht, fun ε hε ↦ ?_⟩
    set v := (𝕋.mu t)⁻¹ • (f (𝕋.sigma t) - f t)
    have hmu_v : 𝕋.mu t • v = f (𝕋.sigma t) - f t := by
      dsimp [v]; rw [smul_smul, mul_inv_cancel₀ hmu_ne, one_smul]
    rcases Metric.continuousWithinAt_iff.mp hcont (ε * 𝕋.mu t / 2) (by positivity) with
      ⟨δ₁, hδ₁, hc⟩
    set δ₂ := (ε * 𝕋.mu t / 2) / (‖v‖ + 1)
    refine ⟨min δ₁ (min (𝕋.mu t) δ₂), lt_min hδ₁ (lt_min hmu_pos (by positivity)),
      fun s hs hd ↦ ?_⟩
    have hd₁ : dist s t < δ₁ := by rw [Real.dist_eq]; exact hd.trans_le (min_le_left _ _)
    have hd_mu : |s - t| < 𝕋.mu t := hd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hd₂ : |s - t| < δ₂ := hd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hs_le_t : s ≤ t := by
      by_contra hgt; rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge hgt)), mu_def] at hd_mu
      exact 𝕋.notMem_of_lt_lt_sigma (lt_of_not_ge hgt) (by linarith) hs
    have hmu_le_sig : 𝕋.mu t ≤ |𝕋.sigma t - s| := by rw [abs_of_pos (by linarith), mu_def]; linarith
    have hrew : (f (𝕋.sigma t) - f s) - (𝕋.sigma t - s) • v = (f t - f s) - (t - s) • v := by
      rw [show 𝕋.sigma t - s = 𝕋.mu t + (t - s) by rw [mu_def]; ring, add_smul, hmu_v]; abel
    rw [hrew]
    have h1 : ‖f t - f s‖ < ε * 𝕋.mu t / 2 := by rw [norm_sub_rev, ← dist_eq_norm]; exact hc hs hd₁
    have h2 : ‖(t - s) • v‖ < ε * 𝕋.mu t / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
      calc |s - t| * ‖v‖ ≤ |s - t| * (‖v‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < δ₂ * (‖v‖ + 1) := mul_lt_mul_of_pos_right hd₂ (by positivity)
        _ = ε * 𝕋.mu t / 2 := div_mul_cancel₀ _ (by positivity)
    exact (norm_sub_le _ _).trans
      ((by linarith : ‖f t - f s‖ + ‖(t - s) • v‖ ≤ ε * 𝕋.mu t).trans
        (mul_le_mul_of_nonneg_left hmu_le_sig (le_of_lt hε)))

/-- Right-dense characterization of `HasVecDeltaDerivAt` when `t ∈ 𝕋.kappaTop` and
`𝕋.sigma t = t`. -/
theorem hasVecDeltaDerivAt_iff_of_sigma_eq (ht : t ∈ 𝕋.kappaTop) (hrd : 𝕋.sigma t = t) :
    HasVecDeltaDerivAt 𝕋 f f' t ↔ HasDerivWithinAt f f' (𝕋 : Set ℝ) t := by
  have hnorm : ∀ s : ℝ, ‖(f t - f s) - (t - s) • f'‖ = ‖f s - f t - (s - t) • f'‖ := fun s ↦ by
    rw [← norm_neg]; congr 1; rw [show t - s = -(s - t) by ring, neg_smul]; abel
  rw [hasVecDeltaDerivAt_iff, hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  constructor
  · rintro ⟨_, h⟩ ε hε; rcases h ε hε with ⟨δ, hδ, hb⟩
    refine Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, fun s ⟨hd, hsT⟩ ↦ ?_⟩
    rw [Set.mem_ofPred_eq]
    have hd' : |s - t| < δ := by simpa only [Metric.mem_ball, Real.dist_eq] using hd
    simpa only [hrd, hnorm s, Real.norm_eq_abs, abs_sub_comm t s] using hb s hsT hd'
  · intro h; refine ⟨ht, fun ε hε ↦ ?_⟩
    rcases Metric.mem_nhdsWithin_iff.mp (h hε) with ⟨δ, hδ, hb⟩
    refine ⟨δ, hδ, fun s hsT hd ↦ ?_⟩
    have hest : ‖f s - f t - (s - t) • f'‖ ≤ ε * ‖s - t‖ :=
      hb ⟨Metric.mem_ball.mpr (by rwa [Real.dist_eq]), hsT⟩
    simpa only [hrd, hnorm s, Real.norm_eq_abs, abs_sub_comm t s] using hest

private lemma exists_mem_abs_sub_lt_sigma_ne_vec {𝕋 : TimeScale} {t : ℝ} (ht : t ∈ 𝕋.kappaTop)
    (δ : ℝ) (hδ : 0 < δ) : ∃ s ∈ (𝕋 : Set ℝ), |s - t| < δ ∧ 𝕋.sigma t - s ≠ 0 := by
  by_cases hrs : t < 𝕋.sigma t
  · exact ⟨t, ht.1, by simp [hδ], sub_ne_zero.mpr hrs.ne'⟩
  have hsig : 𝕋.sigma t = t := le_antisymm (not_lt.mp hrs) (𝕋.le_sigma t)
  rcases ht.2 with hex | hld
  · obtain ⟨s, hs, hts, hsδ⟩ := (isRightDense_iff_forall_exists.mp ⟨ht.1, hex, hsig⟩).2 δ hδ
    exact ⟨s, hs, by rw [abs_of_pos (sub_pos.mpr hts)]; linarith,
      by rw [hsig, sub_ne_zero]; exact hts.ne⟩
  · obtain ⟨s, hs, hδs, hst⟩ := (isLeftDense_iff_forall_exists.mp hld).2 δ hδ
    exact ⟨s, hs, by rw [abs_of_neg (sub_neg.mpr hst)]; linarith,
      by rw [hsig, sub_ne_zero]; exact hst.ne'⟩

/-- Uniqueness of the vector-valued Hilger `Δ`-derivative at any right-scattered point
`t < 𝕋.sigma t`. -/
theorem HasVecDeltaDerivAt.unique_of_lt_sigma (hrs : t < 𝕋.sigma t)
    (h₁ : HasVecDeltaDerivAt 𝕋 f f'₁ t) (h₂ : HasVecDeltaDerivAt 𝕋 f f'₂ t) : f'₁ = f'₂ := by
  rw [((hasVecDeltaDerivAt_iff_of_lt_sigma h₁.mem_kappaTop hrs).mp h₁).2,
    ((hasVecDeltaDerivAt_iff_of_lt_sigma h₂.mem_kappaTop hrs).mp h₂).2]

/-- Uniqueness of the vector-valued Hilger `Δ`-derivative at any point `t ∈ 𝕋.kappaTop`. -/
theorem HasVecDeltaDerivAt.unique (h₁ : HasVecDeltaDerivAt 𝕋 f f'₁ t)
    (h₂ : HasVecDeltaDerivAt 𝕋 f f'₂ t) : f'₁ = f'₂ := by
  rw [← sub_eq_zero, ← norm_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
  rw [zero_add]
  rcases h₁.2 (ε / 2) (half_pos hε) with ⟨δ₁, hδ₁, hb₁⟩
  rcases h₂.2 (ε / 2) (half_pos hε) with ⟨δ₂, hδ₂, hb₂⟩
  obtain ⟨s, hs, hsδ, hdiff⟩ :=
    exists_mem_abs_sub_lt_sigma_ne_vec h₁.1 (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
  have h1 := hb₁ s hs (lt_of_lt_of_le hsδ (min_le_left _ _))
  have h2 := hb₂ s hs (lt_of_lt_of_le hsδ (min_le_right _ _))
  refine le_of_mul_le_mul_left ?_ (abs_pos.mpr hdiff)
  have hrew : (𝕋.sigma t - s) • (f'₁ - f'₂) =
      ((f (𝕋.sigma t) - f s) - (𝕋.sigma t - s) • f'₂) -
        ((f (𝕋.sigma t) - f s) - (𝕋.sigma t - s) • f'₁) := by rw [smul_sub]; abel
  calc |𝕋.sigma t - s| * ‖f'₁ - f'₂‖
      = ‖(𝕋.sigma t - s) • (f'₁ - f'₂)‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖(f (𝕋.sigma t) - f s) - (𝕋.sigma t - s) • f'₂‖ +
          ‖(f (𝕋.sigma t) - f s) - (𝕋.sigma t - s) • f'₁‖ := by rw [hrew]; exact norm_sub_le _ _
    _ ≤ (ε / 2) * |𝕋.sigma t - s| + (ε / 2) * |𝕋.sigma t - s| := add_le_add h2 h1
    _ = |𝕋.sigma t - s| * ε := by ring

/-- Evaluation of `vecDeltaDeriv 𝕋 f t` at a right-scattered point `t < 𝕋.sigma t`. -/
theorem HasVecDeltaDerivAt.vecDeltaDeriv_eq_of_lt_sigma (hrs : t < 𝕋.sigma t)
    (h : HasVecDeltaDerivAt 𝕋 f f' t) : vecDeltaDeriv 𝕋 f t = f' :=
  h.vecDeltaDifferentiableAt.hasVecDeltaDerivAt.unique_of_lt_sigma hrs h

/-- Evaluation of `vecDeltaDeriv 𝕋 f t` from `HasVecDeltaDerivAt 𝕋 f f' t`. -/
theorem HasVecDeltaDerivAt.vecDeltaDeriv_eq (h : HasVecDeltaDerivAt 𝕋 f f' t) :
    vecDeltaDeriv 𝕋 f t = f' := h.vecDeltaDifferentiableAt.hasVecDeltaDerivAt.unique h

end PointAPI

/-- For real-valued functions, `HasVecDeltaDerivAt` coincides with `HasDeltaDerivAt`. -/
theorem hasVecDeltaDerivAt_real_codomain_iff {𝕋 : TimeScale} {f : ℝ → ℝ} {f' t : ℝ} :
    HasVecDeltaDerivAt 𝕋 f f' t ↔ 𝕋.HasDeltaDerivAt f f' t := by
  rw [hasVecDeltaDerivAt_iff, hasDeltaDerivAt_def]
  simp only [SetLike.mem_coe, Real.norm_eq_abs, smul_eq_mul, mul_comm _ f']

/-- For real-valued functions, `vecDeltaDeriv` coincides with `deltaDeriv`. -/
theorem vecDeltaDeriv_real_eq_deltaDeriv (𝕋 : TimeScale) (f : ℝ → ℝ) (t : ℝ) :
    vecDeltaDeriv 𝕋 f t = 𝕋.deltaDeriv f t := by
  by_cases h : VecDeltaDifferentiableAt 𝕋 f t
  · exact (hasVecDeltaDerivAt_real_codomain_iff.mp h.hasVecDeltaDerivAt).deltaDeriv.symm
  · have hnd : ¬ ∃ f', 𝕋.HasDeltaDerivAt f f' t := fun ⟨f', hf'⟩ ↦
      h ⟨f', hasVecDeltaDerivAt_real_codomain_iff.mpr hf'⟩
    rw [vecDeltaDeriv_of_not_vecDeltaDifferentiableAt h, deltaDeriv_eq_zero_of_not_exists hnd]

/-- On `TimeScale.real`, `HasVecDeltaDerivAt` coincides with `HasDerivAt`. -/
theorem hasVecDeltaDerivAt_real_iff {f : ℝ → E} {f' : E} {t : ℝ} :
    HasVecDeltaDerivAt _root_.TimeScale.real f f' t ↔ HasDerivAt f f' t := by
  have ht : t ∈ _root_.TimeScale.real.kappaTop := by simp
  rw [hasVecDeltaDerivAt_iff_of_sigma_eq ht (real_sigma t), coe_real, hasDerivWithinAt_univ]

/-- On `TimeScale.real`, `vecDeltaDeriv` coincides with `deriv`. -/
@[simp]
theorem vecDeltaDeriv_real (f : ℝ → E) (t : ℝ) :
    vecDeltaDeriv _root_.TimeScale.real f t = deriv f t := by
  by_cases hd : DifferentiableAt ℝ f t
  · exact (hasVecDeltaDerivAt_real_iff.mpr hd.hasDerivAt).vecDeltaDeriv_eq
  · have hnd : ¬ VecDeltaDifferentiableAt _root_.TimeScale.real f t := fun ⟨_, hf'⟩ ↦
      hd (hasVecDeltaDerivAt_real_iff.mp hf').differentiableAt
    rw [vecDeltaDeriv_of_not_vecDeltaDifferentiableAt hnd, deriv_zero_of_not_differentiableAt hd]

/-- On `TimeScale.int`, every `f : ℝ → E` has forward-difference `Δ`-derivative
`f (k + 1) - f k`. -/
theorem hasVecDeltaDerivAt_int (f : ℝ → E) (k : ℤ) :
    HasVecDeltaDerivAt _root_.TimeScale.int f (f ((k : ℝ) + 1) - f (k : ℝ)) (k : ℝ) := by
  have ht : (k : ℝ) ∈ _root_.TimeScale.int.kappaTop := by
    rw [int_kappaTop]; exact intCast_mem_int k
  have hrs : (k : ℝ) < _root_.TimeScale.int.sigma (k : ℝ) := by rw [int_sigma]; linarith
  rw [hasVecDeltaDerivAt_iff_of_lt_sigma ht hrs]
  refine ⟨Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ⟨1, zero_lt_one, fun s hs hd ↦ ?_⟩, ?_⟩
  · rcases mem_int_iff.mp hs with ⟨m, rfl⟩
    rw [Real.dist_eq] at hd
    have hmk : m = k := by
      have h1 : (m : ℝ) - k < 1 := (abs_lt.mp hd).2
      have h2 : -1 < (m : ℝ) - k := (abs_lt.mp hd).1
      have hm1 : m < k + 1 := by exact_mod_cast (by linarith : (m : ℝ) < (k : ℝ) + 1)
      have hm2 : k - 1 < m := by exact_mod_cast (by linarith : (k : ℝ) - 1 < (m : ℝ))
      omega
    subst hmk; simpa using hε
  · rw [int_mu, int_sigma, inv_one, one_smul]

/-- Evaluation of `vecDeltaDeriv` on `TimeScale.int`. -/
@[simp]
theorem vecDeltaDeriv_int (f : ℝ → E) (k : ℤ) :
    vecDeltaDeriv _root_.TimeScale.int f (k : ℝ) = f ((k : ℝ) + 1) - f (k : ℝ) :=
  (hasVecDeltaDerivAt_int f k).vecDeltaDeriv_eq

end VecDeltaDerivCore

/-! ### 5. Linearity, Continuous Bilinear Product Rules, Matrix Rules, and Quotient Rules -/

section VecDeltaDerivRules

/-- Constant functions have vector-valued `Δ`-derivative `0` at every `t ∈ 𝕋.kappaTop`. -/
theorem hasVecDeltaDerivAt_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {𝕋 : TimeScale} {t : ℝ} (ht : t ∈ 𝕋.kappaTop) (c : E) :
    HasVecDeltaDerivAt 𝕋 (fun _ ↦ c) 0 t :=
  ⟨ht, fun ε hε ↦ ⟨1, zero_lt_one, fun _ _ _ ↦ by
    simp only [sub_self, smul_zero, norm_zero]; positivity⟩⟩

/-- The identity map on `ℝ` has vector-valued `Δ`-derivative `1` at every `t ∈ 𝕋.kappaTop`. -/
theorem hasVecDeltaDerivAt_id {𝕋 : TimeScale} {t : ℝ} (ht : t ∈ 𝕋.kappaTop) :
    HasVecDeltaDerivAt 𝕋 id 1 t :=
  ⟨ht, fun ε hε ↦ ⟨1, zero_lt_one, fun _ _ _ ↦ by
    simp only [id_eq, smul_eq_mul, mul_one, sub_self, norm_zero]; positivity⟩⟩

/-- Continuous `ℝ`-linear maps commute with `PaperLib.TimeScale.HasVecDeltaDerivAt`. -/
theorem HasVecDeltaDerivAt.comp_continuousLinearMap {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {𝕋 : TimeScale} {f : ℝ → E}
    {f' : E} {t : ℝ} (hf : HasVecDeltaDerivAt 𝕋 f f' t) (L : E →L[ℝ] F) :
    HasVecDeltaDerivAt 𝕋 (fun s ↦ L (f s)) (L f') t := by
  refine ⟨hf.1, fun ε hε ↦ ?_⟩
  rcases hf.2 (ε / (‖L‖ + 1)) (by positivity) with ⟨δ, hδ, hb⟩
  refine ⟨δ, hδ, fun s hs hd ↦ ?_⟩
  rw [← L.map_smul, ← L.map_sub, ← L.map_sub]
  calc ‖L ((f (𝕋.sigma t) - f s) - (𝕋.sigma t - s) • f')‖
      ≤ ‖L‖ * ‖(f (𝕋.sigma t) - f s) - (𝕋.sigma t - s) • f'‖ := L.le_opNorm _
    _ ≤ (‖L‖ + 1) * (ε / (‖L‖ + 1) * |𝕋.sigma t - s|) :=
        mul_le_mul (by linarith) (hb s hs hd) (norm_nonneg _) (by positivity)
    _ = ε * |𝕋.sigma t - s| := by field_simp

/-- Continuous bilinear product rule for vector-valued Hilger `Δ`-derivatives:
`(B (f ·) (g ·))^\Delta(t) = B f' (g t) + B (f (𝕋.sigma t)) g'`. -/
theorem hasVecDeltaDerivAt_bilinear {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) {𝕋 : TimeScale} {f : ℝ → E} {g : ℝ → F} {f' : E} {g' : F} {t : ℝ}
    (hf : HasVecDeltaDerivAt 𝕋 f f' t) (hg : HasVecDeltaDerivAt 𝕋 g g' t) :
    HasVecDeltaDerivAt 𝕋 (fun s ↦ B (f s) (g s)) (B f' (g t) + B (f (𝕋.sigma t)) g') t := by
  refine ⟨hf.1, fun ε hε ↦ ?_⟩
  set η₀ := min 1 ((ε / 3) / ((‖B‖ + 1) * (‖f'‖ + 1)))
  rcases Metric.continuousWithinAt_iff.mp hg.continuousWithinAt η₀ (by positivity) with
    ⟨δ₀, hδ₀, hcont_g⟩
  set ε₁ := (ε / 3) / ((‖B‖ + 1) * (‖g t‖ + 1))
  rcases hf.2 ε₁ (by positivity) with ⟨δ₁, hδ₁, hbf⟩
  set ε₂ := (ε / 3) / ((‖B‖ + 1) * (‖f (𝕋.sigma t)‖ + 1))
  rcases hg.2 ε₂ (by positivity) with ⟨δ₂, hδ₂, hbg⟩
  refine ⟨min δ₀ (min δ₁ δ₂), lt_min hδ₀ (lt_min hδ₁ hδ₂), fun s hs hd ↦ ?_⟩
  have hd₀ : dist s t < δ₀ := by rw [Real.dist_eq]; exact hd.trans_le (min_le_left _ _)
  have hd₁ : |s - t| < δ₁ := hd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hd₂ : |s - t| < δ₂ := hd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  set Δ := 𝕋.sigma t - s
  have hident : (B (f (𝕋.sigma t)) (g (𝕋.sigma t)) - B (f s) (g s)) -
      Δ • (B f' (g t) + B (f (𝕋.sigma t)) g') =
      B ((f (𝕋.sigma t) - f s) - Δ • f') (g s) +
        B (f (𝕋.sigma t)) ((g (𝕋.sigma t) - g s) - Δ • g') + Δ • B f' (g s - g t) := by
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_add, smul_sub]; abel
  rw [hident]
  have hgs_diff : ‖g s - g t‖ < η₀ := by rw [← dist_eq_norm]; exact hcont_g hs hd₀
  have hgs_norm : ‖g s‖ ≤ ‖g t‖ + 1 := by
    linarith [norm_sub_norm_le (g s) (g t), hgs_diff.trans_le (min_le_left _ _)]
  have hterm1 : ‖B ((f (𝕋.sigma t) - f s) - Δ • f') (g s)‖ ≤ (ε / 3) * |Δ| :=
    calc ‖B ((f (𝕋.sigma t) - f s) - Δ • f') (g s)‖
        ≤ ‖B‖ * ‖(f (𝕋.sigma t) - f s) - Δ • f'‖ * ‖g s‖ := B.le_opNorm₂ _ _
      _ ≤ (‖B‖ + 1) * (ε₁ * |Δ|) * (‖g t‖ + 1) :=
          mul_le_mul (mul_le_mul (by linarith) (hbf s hs hd₁) (norm_nonneg _) (by positivity))
            hgs_norm (norm_nonneg _) (by positivity)
      _ = (ε / 3) * |Δ| := by dsimp [ε₁]; field_simp
  have hterm2 : ‖B (f (𝕋.sigma t)) ((g (𝕋.sigma t) - g s) - Δ • g')‖ ≤ (ε / 3) * |Δ| :=
    calc ‖B (f (𝕋.sigma t)) ((g (𝕋.sigma t) - g s) - Δ • g')‖
        ≤ ‖B‖ * ‖f (𝕋.sigma t)‖ * ‖(g (𝕋.sigma t) - g s) - Δ • g'‖ := B.le_opNorm₂ _ _
      _ ≤ (‖B‖ + 1) * (‖f (𝕋.sigma t)‖ + 1) * (ε₂ * |Δ|) :=
          mul_le_mul (mul_le_mul (by linarith) (by linarith) (norm_nonneg _) (by positivity))
            (hbg s hs hd₂) (norm_nonneg _) (by positivity)
      _ = (ε / 3) * |Δ| := by dsimp [ε₂]; field_simp
  have hterm3 : ‖Δ • B f' (g s - g t)‖ ≤ (ε / 3) * |Δ| := by
    rw [norm_smul, Real.norm_eq_abs]
    have hBfg : ‖B f' (g s - g t)‖ ≤ ε / 3 :=
      calc ‖B f' (g s - g t)‖ ≤ ‖B‖ * ‖f'‖ * ‖g s - g t‖ := B.le_opNorm₂ _ _
        _ ≤ (‖B‖ + 1) * (‖f'‖ + 1) * ((ε / 3) / ((‖B‖ + 1) * (‖f'‖ + 1))) :=
            mul_le_mul (mul_le_mul (by linarith) (by linarith) (norm_nonneg _) (by positivity))
              ((le_of_lt hgs_diff).trans (min_le_right _ _)) (norm_nonneg _) (by positivity)
        _ = ε / 3 := mul_div_cancel₀ (ε / 3) (by positivity)
    exact (mul_le_mul_of_nonneg_left hBfg (abs_nonneg _)).trans_eq (mul_comm _ _)
  exact norm_add₃_le.trans ((add_le_add (add_le_add hterm1 hterm2) hterm3).trans_eq (by ring))

/-- Symmetric continuous bilinear product rule:
`(B (f ·) (g ·))^\Delta(t) = B (f t) g' + B f' (g (𝕋.sigma t))`. -/
theorem hasVecDeltaDerivAt_bilinear_symm {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) {𝕋 : TimeScale} {f : ℝ → E} {g : ℝ → F} {f' : E} {g' : F} {t : ℝ}
    (hf : HasVecDeltaDerivAt 𝕋 f f' t) (hg : HasVecDeltaDerivAt 𝕋 g g' t) :
    HasVecDeltaDerivAt 𝕋 (fun s ↦ B (f s) (g s)) (B (f t) g' + B f' (g (𝕋.sigma t))) t :=
  hasVecDeltaDerivAt_bilinear B.flip hg hf

end VecDeltaDerivRules

section LinearAndProductOps

section LinearOps
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {𝕋 : TimeScale} {f g : ℝ → E} {f' g' : E} {t : ℝ}

/-- Addition of `HasVecDeltaDerivAt`. -/
theorem HasVecDeltaDerivAt.add (hf : HasVecDeltaDerivAt 𝕋 f f' t)
    (hg : HasVecDeltaDerivAt 𝕋 g g' t) :
    HasVecDeltaDerivAt 𝕋 (fun s ↦ f s + g s) (f' + g') t := by
  refine ⟨hf.1, fun ε hε ↦ ?_⟩
  rcases hf.2 (ε / 2) (half_pos hε) with ⟨δ₁, hδ₁, hb₁⟩
  rcases hg.2 (ε / 2) (half_pos hε) with ⟨δ₂, hδ₂, hb₂⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hd ↦ ?_⟩
  have hrew : ((f (𝕋.sigma t) + g (𝕋.sigma t)) - (f s + g s)) - (𝕋.sigma t - s) • (f' + g') =
      ((f (𝕋.sigma t) - f s) - (𝕋.sigma t - s) • f') +
        ((g (𝕋.sigma t) - g s) - (𝕋.sigma t - s) • g') := by rw [smul_add]; abel
  rw [hrew]
  exact (norm_add_le _ _).trans <|
    (add_le_add (hb₁ s hs (hd.trans_le (min_le_left _ _)))
      (hb₂ s hs (hd.trans_le (min_le_right _ _)))).trans_eq (by ring)

/-- Negation of `HasVecDeltaDerivAt`. -/
theorem HasVecDeltaDerivAt.neg (hf : HasVecDeltaDerivAt 𝕋 f f' t) :
    HasVecDeltaDerivAt 𝕋 (fun s ↦ -f s) (-f') t := by
  simpa using hf.comp_continuousLinearMap (-ContinuousLinearMap.id ℝ E)

/-- Subtraction of `HasVecDeltaDerivAt`. -/
theorem HasVecDeltaDerivAt.sub (hf : HasVecDeltaDerivAt 𝕋 f f' t)
    (hg : HasVecDeltaDerivAt 𝕋 g g' t) :
    HasVecDeltaDerivAt 𝕋 (fun s ↦ f s - g s) (f' - g') t := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Finite sums of `HasVecDeltaDerivAt`. -/
theorem HasVecDeltaDerivAt.finset_sum {ι : Type*} {I : Finset ι} {F : ι → ℝ → E} {F' : ι → E}
    (ht : t ∈ 𝕋.kappaTop) (hF : ∀ i ∈ I, HasVecDeltaDerivAt 𝕋 (F i) (F' i) t) :
    HasVecDeltaDerivAt 𝕋 (fun s ↦ ∑ i ∈ I, F i s) (∑ i ∈ I, F' i) t := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using hasVecDeltaDerivAt_const ht (0 : E)
  | @insert a J haJ ih =>
    simp only [Finset.sum_insert haJ]
    exact (hF a (Finset.mem_insert_self a J)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

end LinearOps

private noncomputable def smulBilinearCLM (𝕜 E : Type*) [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] :
    𝕜 →L[ℝ] E →L[ℝ] E :=
  LinearMap.mkContinuous₂
    { toFun := fun c ↦
        { toFun := fun x ↦ c • x
          map_add' := fun x y ↦ smul_add c x y
          map_smul' := fun r x ↦ by
            simp only [RingHom.id_apply]
            calc c • (r • x) = c • (algebraMap ℝ 𝕜 r • x) := by
                    rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
              _ = (c * algebraMap ℝ 𝕜 r) • x := (mul_smul c (algebraMap ℝ 𝕜 r) x).symm
              _ = (r • c) • x := by rw [Algebra.smul_def, mul_comm]
              _ = r • (c • x) := smul_assoc r c x }
      map_add' := fun c₁ c₂ ↦ LinearMap.ext fun x ↦ add_smul c₁ c₂ x
      map_smul' := fun r c ↦ LinearMap.ext fun x ↦ smul_assoc r c x }
    1 (fun c x ↦ by simp [norm_smul])

/-- Constant scalar multiplication of `HasVecDeltaDerivAt` over any normed `ℝ`-algebra field
`𝕜`. -/
theorem HasVecDeltaDerivAt.const_smul {𝕜 E : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    {𝕋 : TimeScale} {f : ℝ → E} {f' : E} {t : ℝ} (c : 𝕜) (hf : HasVecDeltaDerivAt 𝕋 f f' t) :
    HasVecDeltaDerivAt 𝕋 (fun s ↦ c • f s) (c • f') t :=
  hf.comp_continuousLinearMap (smulBilinearCLM 𝕜 E c)

/-- Coordinatewise characterization of `HasVecDeltaDerivAt` into a finite product
`∀ i : ι, E i`. -/
theorem hasVecDeltaDerivAt_pi {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {𝕋 : TimeScale} {f : ℝ → ∀ i, E i} {f' : ∀ i, E i} {t : ℝ} (ht : t ∈ 𝕋.kappaTop) :
    HasVecDeltaDerivAt 𝕋 f f' t ↔ ∀ i, HasVecDeltaDerivAt 𝕋 (fun s ↦ f s i) (f' i) t := by
  constructor
  · exact fun hf i ↦ hf.comp_continuousLinearMap (ContinuousLinearMap.proj (R := ℝ) i)
  · intro hf; refine ⟨ht, fun ε hε ↦ ?_⟩
    cases isEmpty_or_nonempty ι with
    | inl _ =>
      refine ⟨1, zero_lt_one, fun _ _ _ ↦ ?_⟩
      rw [pi_norm_le_iff_of_nonneg (by positivity)]; exact fun i ↦ isEmptyElim i
    | inr _ =>
      choose δ hδ hb using fun i ↦ (hf i).2 ε hε
      refine ⟨Finset.univ.inf' Finset.univ_nonempty δ,
        (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hδ i, fun s hs hd ↦ ?_⟩
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      exact fun i ↦ hb i s hs (hd.trans_le (Finset.inf'_le δ (Finset.mem_univ i)))

/-- Entrywise characterization of `HasVecDeltaDerivAt` for `A : ℝ → Matrix m n E` under the
`L^∞` operator norm. -/
theorem hasVecDeltaDerivAt_matrix_iff {m n E : Type*} [Fintype m] [Fintype n]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {𝕋 : TimeScale} {A : ℝ → Matrix m n E} {A' : Matrix m n E} {t : ℝ} (ht : t ∈ 𝕋.kappaTop) :
    HasVecDeltaDerivAt 𝕋 A A' t ↔ ∀ i j, HasVecDeltaDerivAt 𝕋 (fun s ↦ A s i j) (A' i j) t := by
  constructor
  · intro hA i j; refine ⟨hA.1, fun ε hε ↦ ?_⟩
    rcases hA.2 ε hε with ⟨δ, hδ, hb⟩
    exact ⟨δ, hδ, fun s hs hd ↦
      (Matrix.norm_apply_le_linfty_opNorm ((A (𝕋.sigma t) - A s) - (𝕋.sigma t - s) • A') i j).trans
        (hb s hs hd)⟩
  · intro hA; refine ⟨ht, fun ε hε ↦ ?_⟩
    set ε₁ := ε / ((Fintype.card n : ℝ) + 1)
    have hε₁ : 0 < ε₁ := by positivity
    choose δ hδ hb using fun p : m × n ↦ (hA p.1 p.2).2 ε₁ hε₁
    let δ₀ : ℝ := if hne : (Finset.univ : Finset (m × n)).Nonempty then
      Finset.univ.inf' hne δ else 1
    have hδ₀ : 0 < δ₀ := by
      dsimp only [δ₀]; split_ifs with hne
      · exact (Finset.lt_inf'_iff hne).mpr fun p _ ↦ hδ p
      · exact zero_lt_one
    refine ⟨δ₀, hδ₀, fun s hs hd ↦ ?_⟩
    have h_entry : ∀ i j, ‖((A (𝕋.sigma t) - A s) - (𝕋.sigma t - s) • A') i j‖ ≤
        ε₁ * |𝕋.sigma t - s| := fun i j ↦ by
      have hne : (Finset.univ : Finset (m × n)).Nonempty := ⟨(i, j), Finset.mem_univ _⟩
      refine hb (i, j) s hs (hd.trans_le ?_)
      dsimp only [δ₀]; split_ifs; exact Finset.inf'_le δ (Finset.mem_univ (i, j))
    have hnn : 0 ≤ (Fintype.card n : ℝ) * (ε₁ * |𝕋.sigma t - s|) := by positivity
    have hsup : ‖(A (𝕋.sigma t) - A s) - (𝕋.sigma t - s) • A'‖ ≤
        (Fintype.card n : ℝ) * (ε₁ * |𝕋.sigma t - s|) := by
      rw [Matrix.linfty_opNorm_def, ← NNReal.coe_mk _ hnn, NNReal.coe_le_coe]
      refine Finset.sup_le fun i _ ↦ ?_
      rw [← NNReal.coe_le_coe, NNReal.coe_sum, NNReal.coe_mk]
      calc ∑ j : n, (‖((A (𝕋.sigma t) - A s) - (𝕋.sigma t - s) • A') i j‖₊ : ℝ)
          ≤ ∑ _j : n, ε₁ * |𝕋.sigma t - s| := Finset.sum_le_sum fun j _ ↦ h_entry i j
        _ = (Fintype.card n : ℝ) * (ε₁ * |𝕋.sigma t - s|) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine hsup.trans ?_
    calc (Fintype.card n : ℝ) * (ε₁ * |𝕋.sigma t - s|)
        ≤ ((Fintype.card n : ℝ) + 1) * ε₁ * |𝕋.sigma t - s| := by
          have h1 : (Fintype.card n : ℝ) * ε₁ ≤ ((Fintype.card n : ℝ) + 1) * ε₁ :=
            mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hε₁)
          simpa [mul_assoc] using mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = ε * |𝕋.sigma t - s| := by dsimp [ε₁]; field_simp

/-- Product rule in any normed `ℝ`-algebra `A`. -/
theorem HasVecDeltaDerivAt.mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {𝕋 : TimeScale} {f g : ℝ → A} {f' g' : A} {t : ℝ}
    (hf : HasVecDeltaDerivAt 𝕋 f f' t) (hg : HasVecDeltaDerivAt 𝕋 g g' t) :
    HasVecDeltaDerivAt 𝕋 (fun s ↦ f s * g s) (f' * g t + f (𝕋.sigma t) * g') t :=
  hasVecDeltaDerivAt_bilinear (ContinuousLinearMap.mul ℝ A) hf hg

/-- Symmetric product rule in any normed `ℝ`-algebra `A`. -/
theorem HasVecDeltaDerivAt.mul_symm {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {𝕋 : TimeScale} {f g : ℝ → A} {f' g' : A} {t : ℝ}
    (hf : HasVecDeltaDerivAt 𝕋 f f' t) (hg : HasVecDeltaDerivAt 𝕋 g g' t) :
    HasVecDeltaDerivAt 𝕋 (fun s ↦ f s * g s) (f t * g' + f' * g (𝕋.sigma t)) t :=
  hasVecDeltaDerivAt_bilinear_symm (ContinuousLinearMap.mul ℝ A) hf hg

/-- Scalar-vector product rule over any normed `ℝ`-algebra field `𝕜`. -/
theorem HasVecDeltaDerivAt.smul {𝕜 E : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    {𝕋 : TimeScale} {c : ℝ → 𝕜} {v : ℝ → E} {c' : 𝕜} {v' : E} {t : ℝ}
    (hc : HasVecDeltaDerivAt 𝕋 c c' t) (hv : HasVecDeltaDerivAt 𝕋 v v' t) :
    HasVecDeltaDerivAt 𝕋 (fun s ↦ c s • v s) (c' • v t + c (𝕋.sigma t) • v') t :=
  hasVecDeltaDerivAt_bilinear (smulBilinearCLM 𝕜 E) hc hv

private noncomputable def mulVecBilinearCLM (m n 𝕂 : Type*) [Fintype m] [Fintype n]
    [NormedCommRing 𝕂] [NormedAlgebra ℝ 𝕂] :
    Matrix m n 𝕂 →L[ℝ] (n → 𝕂) →L[ℝ] (m → 𝕂) :=
  LinearMap.mkContinuous₂
    { toFun := fun M ↦
        { toFun := fun x ↦ M *ᵥ x
          map_add' := fun x y ↦ Matrix.mulVec_add M x y
          map_smul' := fun r x ↦ by
            ext i; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, RingHom.id_apply,
              Algebra.smul_def, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring }
      map_add' := fun M₁ M₂ ↦ LinearMap.ext fun x ↦ Matrix.add_mulVec M₁ M₂ x
      map_smul' := fun r M ↦ LinearMap.ext fun x ↦ by
        ext i; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Matrix.mulVec,
          dotProduct, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply, Algebra.smul_def,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
    1 (fun M x ↦ by simpa using Matrix.linfty_opNorm_mulVec M x)

/-- Matrix-vector product rule for `A : ℝ → Matrix m n 𝕂` and `v : ℝ → n → 𝕂`. -/
theorem HasVecDeltaDerivAt.mulVec {m n 𝕂 : Type*} [Fintype m] [Fintype n]
    [NormedCommRing 𝕂] [NormedAlgebra ℝ 𝕂] {𝕋 : TimeScale}
    {A : ℝ → Matrix m n 𝕂} {v : ℝ → n → 𝕂} {A' : Matrix m n 𝕂} {v' : n → 𝕂} {t : ℝ}
    (hA : HasVecDeltaDerivAt 𝕋 A A' t) (hv : HasVecDeltaDerivAt 𝕋 v v' t) :
    HasVecDeltaDerivAt 𝕋 (fun s ↦ A s *ᵥ v s) (A' *ᵥ v t + A (𝕋.sigma t) *ᵥ v') t :=
  hasVecDeltaDerivAt_bilinear (mulVecBilinearCLM m n 𝕂) hA hv

/-- Inverse rule over any normed `ℝ`-algebra field `𝕂` when `g t ≠ 0` and `g (𝕋.sigma t) ≠ 0`. -/
theorem HasVecDeltaDerivAt.inv {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂]
    {𝕋 : TimeScale} {g : ℝ → 𝕂} {g' : 𝕂} {t : ℝ}
    (hg : HasVecDeltaDerivAt 𝕋 g g' t) (hgt : g t ≠ 0) (hgsig : g (𝕋.sigma t) ≠ 0) :
    HasVecDeltaDerivAt 𝕋 (fun s ↦ (g s)⁻¹) (-g' / (g t * g (𝕋.sigma t))) t := by
  refine ⟨hg.1, fun ε hε ↦ ?_⟩
  have hnorm_gt : 0 < ‖g t‖ := norm_pos_iff.mpr hgt
  have hnorm_gsig : 0 < ‖g (𝕋.sigma t)‖ := norm_pos_iff.mpr hgsig
  set D := (‖g t‖ / 2) * ‖g (𝕋.sigma t)‖
  have hD : 0 < D := by positivity
  set η₀ := min (‖g t‖ / 2) ((ε / 2) * (D * ‖g t‖) / (‖g'‖ + 1))
  rcases Metric.continuousWithinAt_iff.mp hg.continuousWithinAt η₀ (by positivity) with
    ⟨δ₀, hδ₀, hcont⟩
  rcases hg.2 ((ε / 2) * D) (by positivity) with ⟨δ₁, hδ₁, hbg⟩
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun s hs hd ↦ ?_⟩
  have hd₀ : dist s t < δ₀ := by rw [Real.dist_eq]; exact hd.trans_le (min_le_left _ _)
  have hd₁ : |s - t| < δ₁ := hd.trans_le (min_le_right _ _)
  have hdiff_gt : ‖g s - g t‖ < η₀ := by rw [← dist_eq_norm]; exact hcont hs hd₀
  have hgs_ge : ‖g t‖ / 2 ≤ ‖g s‖ := by
    have h1 : ‖g t - g s‖ < ‖g t‖ / 2 := by
      rw [norm_sub_rev]; exact hdiff_gt.trans_le (min_le_left _ _)
    linarith [norm_sub_norm_le (g t) (g s)]
  have hgs_ne : g s ≠ 0 := norm_pos_iff.mp ((half_pos hnorm_gt).trans_le hgs_ge)
  set Δ := 𝕋.sigma t - s
  have hident : ((g (𝕋.sigma t))⁻¹ - (g s)⁻¹) - Δ • (-g' / (g t * g (𝕋.sigma t))) =
      -((g (𝕋.sigma t) - g s) - Δ • g') / (g s * g (𝕋.sigma t)) +
        (Δ • g') * (g s - g t) / (g s * g t * g (𝕋.sigma t)) := by
    simp only [Algebra.smul_def]; field_simp; ring
  rw [hident]
  have hD_le : D ≤ ‖g s * g (𝕋.sigma t)‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right hgs_ge (le_of_lt hnorm_gsig)
  have hterm1 : ‖-((g (𝕋.sigma t) - g s) - Δ • g') / (g s * g (𝕋.sigma t))‖ ≤ (ε / 2) * |Δ| := by
    rw [norm_div, norm_neg]
    calc ‖(g (𝕋.sigma t) - g s) - Δ • g'‖ / ‖g s * g (𝕋.sigma t)‖
        ≤ ((ε / 2) * D * |Δ|) / D :=
          div_le_div₀ (by positivity) (by simpa [mul_assoc] using hbg s hs hd₁) hD hD_le
      _ = (ε / 2) * |Δ| := by field_simp
  have hterm2 : ‖(Δ • g') * (g s - g t) / (g s * g t * g (𝕋.sigma t))‖ ≤ (ε / 2) * |Δ| := by
    rw [norm_div, norm_mul, norm_smul, Real.norm_eq_abs, norm_mul, norm_mul]
    have hden_ge : D * ‖g t‖ ≤ ‖g s‖ * ‖g t‖ * ‖g (𝕋.sigma t)‖ :=
      calc D * ‖g t‖ = (‖g t‖ / 2) * ‖g t‖ * ‖g (𝕋.sigma t)‖ := by dsimp [D]; ring
        _ ≤ ‖g s‖ * ‖g t‖ * ‖g (𝕋.sigma t)‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hgs_ge (le_of_lt hnorm_gt)) (le_of_lt hnorm_gsig)
    have hnum_le : ‖g'‖ * ‖g s - g t‖ ≤ (ε / 2) * (D * ‖g t‖) :=
      calc ‖g'‖ * ‖g s - g t‖
          ≤ (‖g'‖ + 1) * ((ε / 2) * (D * ‖g t‖) / (‖g'‖ + 1)) :=
            mul_le_mul (by linarith) ((le_of_lt hdiff_gt).trans (min_le_right _ _))
              (norm_nonneg _) (by positivity)
        _ = (ε / 2) * (D * ‖g t‖) := mul_div_cancel₀ _ (by positivity)
    calc |Δ| * ‖g'‖ * ‖g s - g t‖ / (‖g s‖ * ‖g t‖ * ‖g (𝕋.sigma t)‖)
        ≤ (|Δ| * ((ε / 2) * (D * ‖g t‖))) / (D * ‖g t‖) :=
          div_le_div₀ (by positivity)
            (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hnum_le (abs_nonneg Δ))
            (by positivity) hden_ge
      _ = (ε / 2) * |Δ| := by field_simp
  calc ‖-((g (𝕋.sigma t) - g s) - Δ • g') / (g s * g (𝕋.sigma t)) +
          (Δ • g') * (g s - g t) / (g s * g t * g (𝕋.sigma t))‖
      ≤ ‖-((g (𝕋.sigma t) - g s) - Δ • g') / (g s * g (𝕋.sigma t))‖ +
          ‖(Δ • g') * (g s - g t) / (g s * g t * g (𝕋.sigma t))‖ := norm_add_le _ _
    _ ≤ (ε / 2) * |Δ| + (ε / 2) * |Δ| := add_le_add hterm1 hterm2
    _ = ε * |Δ| := by ring

/-- Quotient rule over any normed `ℝ`-algebra field `𝕂` when `g t ≠ 0` and
`g (𝕋.sigma t) ≠ 0`. -/
theorem HasVecDeltaDerivAt.div {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂]
    {𝕋 : TimeScale} {f g : ℝ → 𝕂} {f' g' : 𝕂} {t : ℝ}
    (hf : HasVecDeltaDerivAt 𝕋 f f' t) (hg : HasVecDeltaDerivAt 𝕋 g g' t)
    (hgt : g t ≠ 0) (hgsig : g (𝕋.sigma t) ≠ 0) :
    HasVecDeltaDerivAt 𝕋 (fun s ↦ f s / g s)
      ((f' * g t - f t * g') / (g t * g (𝕋.sigma t))) t := by
  have hprod := hf.mul_symm (hg.inv hgt hgsig)
  have heq : f t * (-g' / (g t * g (𝕋.sigma t))) + f' * (g (𝕋.sigma t))⁻¹ =
      (f' * g t - f t * g') / (g t * g (𝕋.sigma t)) := by field_simp; ring
  rw [heq] at hprod; simpa only [div_eq_mul_inv] using hprod

end LinearAndProductOps

/-! ### 6. Class C¹_rd Regularity -/

section RdC1
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {𝕋 : TimeScale} {f : ℝ → E}

/-- A function `f : ℝ → E` is of class $C_{\mathrm{rd}}^1$ on `𝕋` if `f` is `Δ`-differentiable at
every `t ∈ 𝕋.kappaTop` and `vecDeltaDeriv 𝕋 f` is `rd`-continuous on `𝕋`. -/
def IsRdC1 (𝕋 : TimeScale) (f : ℝ → E) : Prop :=
  (∀ t ∈ 𝕋.kappaTop, VecDeltaDifferentiableAt 𝕋 f t) ∧ 𝕋.IsRdContinuous (vecDeltaDeriv 𝕋 f)

/-- Characterization of `PaperLib.TimeScale.IsRdC1`. -/
theorem isRdC1_iff :
    IsRdC1 𝕋 f ↔
      (∀ t ∈ 𝕋.kappaTop, VecDeltaDifferentiableAt 𝕋 f t) ∧
        𝕋.IsRdContinuous (vecDeltaDeriv 𝕋 f) := by rfl

/-- Every `IsRdC1` function is `Δ`-differentiable at every `t ∈ 𝕋.kappaTop`. -/
theorem IsRdC1.vecDeltaDifferentiableAt (hf : IsRdC1 𝕋 f) {t : ℝ} (ht : t ∈ 𝕋.kappaTop) :
    VecDeltaDifferentiableAt 𝕋 f t := hf.1 t ht

/-- Every `IsRdC1` function has `Δ`-derivative `vecDeltaDeriv 𝕋 f t` at every `t ∈ 𝕋.kappaTop`. -/
theorem IsRdC1.hasVecDeltaDerivAt (hf : IsRdC1 𝕋 f) {t : ℝ} (ht : t ∈ 𝕋.kappaTop) :
    HasVecDeltaDerivAt 𝕋 f (vecDeltaDeriv 𝕋 f t) t := (hf.1 t ht).hasVecDeltaDerivAt

/-- The `Δ`-derivative of an `IsRdC1` function is `rd`-continuous on `𝕋`. -/
theorem IsRdC1.isRdContinuous_vecDeltaDeriv (hf : IsRdC1 𝕋 f) :
    𝕋.IsRdContinuous (vecDeltaDeriv 𝕋 f) := hf.2

/-- Every `IsRdC1` function is continuous on `𝕋.kappaTop`. -/
theorem IsRdC1.continuousOn (hf : IsRdC1 𝕋 f) : ContinuousOn f 𝕋.kappaTop :=
  fun t ht ↦ (hf.1 t ht).continuousWithinAt.mono 𝕋.kappaTop_subset_carrier

/-- Every `IsRdC1` function is continuous on all of `𝕋`. -/
theorem IsRdC1.continuousOn_coe (hf : IsRdC1 𝕋 f) : ContinuousOn f (𝕋 : Set ℝ) := by
  intro t htT
  by_cases htk : t ∈ 𝕋.kappaTop
  · exact (hf.1 t htk).continuousWithinAt
  · rw [mem_kappaTop_iff] at htk; push Not at htk; obtain ⟨hmax, hnld⟩ := htk htT
    by_cases hlt : ∃ s ∈ 𝕋, s < t
    · have hrho_lt : 𝕋.rho t < t := lt_of_le_of_ne (𝕋.rho_le t) fun h ↦ hnld ⟨htT, hlt, h⟩
      refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦
        ⟨t - 𝕋.rho t, sub_pos.mpr hrho_lt, fun s hsT hd ↦ ?_⟩
      rcases eq_or_lt_of_le (hmax s hsT) with rfl | hst
      · simp [hε]
      · rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hst)] at hd
        exact absurd hsT (𝕋.notMem_of_rho_lt_lt (by linarith) hst)
    · push Not at hlt
      refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ⟨1, zero_lt_one, fun s hsT _ ↦ ?_⟩
      have hst : s = t := le_antisymm (hmax s hsT) (hlt s hsT); subst hst; simp [hε]

/-- Every `IsRdC1` function is `rd`-continuous on `𝕋`. -/
theorem IsRdC1.isRdContinuous (hf : IsRdC1 𝕋 f) : 𝕋.IsRdContinuous f :=
  continuousOn_isRdContinuous hf.continuousOn_coe

/-- For every `IsRdC1` function `f`, `t ↦ f (𝕋.sigma t)` is `rd`-continuous on `𝕋`. -/
theorem IsRdC1.isRdContinuous_comp_sigma (hf : IsRdC1 𝕋 f) :
    𝕋.IsRdContinuous (fun t ↦ f (𝕋.sigma t)) :=
  isRdContinuous_comp_sigma_of_continuousOn hf.continuousOn_coe

/-- On `TimeScale.real`, `IsRdC1` coincides with being differentiable everywhere with continuous
derivative. -/
theorem isRdC1_real_iff {f : ℝ → E} :
    IsRdC1 _root_.TimeScale.real f ↔ Differentiable ℝ f ∧ Continuous (deriv f) := by
  have hderiv : vecDeltaDeriv _root_.TimeScale.real f = deriv f := funext (vecDeltaDeriv_real f)
  rw [isRdC1_iff, hderiv, isRdContinuous_real_iff]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h t
    obtain ⟨_, hf'⟩ := h t (by simp)
    exact (hasVecDeltaDerivAt_real_iff.mp hf').differentiableAt
  · intro h t _
    exact ⟨deriv f t, hasVecDeltaDerivAt_real_iff.mpr (h t).hasDerivAt⟩

/-- On `TimeScale.real`, `IsRdC1` is equivalent to having `HasDerivAt f (deriv f t) t` everywhere
with continuous derivative. -/
theorem isRdC1_real_iff_hasDerivAt {f : ℝ → E} :
    IsRdC1 _root_.TimeScale.real f ↔
      (∀ t : ℝ, HasDerivAt f (deriv f t) t) ∧ Continuous (deriv f) := by
  rw [isRdC1_real_iff]
  exact and_congr ⟨fun h t ↦ (h t).hasDerivAt, fun h t ↦ (h t).differentiableAt⟩ Iff.rfl

end RdC1
end PaperLib.TimeScale
