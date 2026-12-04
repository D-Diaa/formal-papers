/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Measure.LocalSignedWeak

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Variational Total Variation, Banach–Steinhaus Boundedness, and Local Radon–Nikodym

Establishes the variational duality characterization of the total variation measure
`LocalSignedMeasure.totalVariation` on open sets against compactly supported continuous test
functions `C_c(X, ℝ)`, deduces local weak* lower semicontinuity of total variation on open sets,
proves the Banach–Steinhaus uniform total-variation bound on closed balls for pointwise bounded
or subsequence-precompact sequences on proper metric Borel spaces, proves the local
Radon–Nikodym theorem for boundedly finite signed measures absolutely continuous with respect to a
`σ`-finite reference measure, and exhibits cancelling-dipole and unbounded total-variation
counterexample theorems on `ℝ`. All results are proved unconditionally under standard Lean axioms.

## Main results

- `PaperLib.MeasureTheory.LocalSignedMeasure.totalVariation_open_eq_iSup_integral`: variational
  duality formula for `μ.totalVariation U` on open sets `U` against `C_c(X, ℝ)` test functions.
- `PaperLib.MeasureTheory.LocalSignedMeasure.totalVariation_open_le_liminf`: local weak* lower
  semicontinuity of `μ.totalVariation U` on open sets.
- `PaperLib.MeasureTheory.exists_totalVariation_closedBall_bdd_of_forall_integral_bdd`,
  `PaperLib.MeasureTheory.exists_totalVariation_closedBall_bdd_of_forall_subseq`: Banach–Steinhaus
  uniform total-variation bounds on closed balls.
- `PaperLib.MeasureTheory.exists_localIntegrable_eq_withDensity_of_totalVariation_ac`: local
  Radon–Nikodym decomposition into a measurable, locally `ρ`-integrable real density `θ`.
- `PaperLib.MeasureTheory.dipole_tendstoLocalSignedWeak_zero_real`,
  `PaperLib.MeasureTheory.not_exists_subseq_tendstoLocalSignedWeak_unbounded_real`:
  cancelling-dipole strict-drop and unbounded-mass non-precompactness theorems on `ℝ`.

## References

- [L. Ambrosio, N. Fusco, and D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*][ambrosio_fusco_pallara_2000_bv] (2000), Clarendon Press, Oxford,
  doi:10.1093/oso/9780198502456.001.0001.
- [L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*]
  [evans_gariepy_2025] (2025), CRC Press, Boca Raton, FL, doi:10.1201/9781003583004,
  ISBN 978-1-032-94644-3.
- [P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*][mattila1995] (1995),
  Cambridge Studies in Advanced Mathematics 44, Cambridge University Press,
  doi:10.1017/cbo9780511623813, ISBN 0-521-46576-1.
- [V. I. Bogachev, *Measure Theory*][bogachev2007] (2007), Springer-Verlag, Berlin,
  doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.

## Tags

local signed measure, total variation, weak-star lower semicontinuity, Banach-Steinhaus,
Radon-Nikodym
-/

public section

noncomputable section

open Bornology (IsBounded)
open Filter Function Metric Set
open _root_.MeasureTheory
open scoped ENNReal NNReal Topology CompactlySupported ZeroAtInfty

namespace PaperLib.MeasureTheory

/-! ### 1. Variational total variation and lower semicontinuity -/

section VariationalTV

variable {X : Type*} [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

omit [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] in
private lemma measureReal_gt_sub_of_sdiff_lt {ν : Measure X} {K S₀ K₀ : Set X}
    (hKS₀ : ν (K ∩ S₀) = ν K) (hK_top : ν K ≠ ⊤) (hK₀_sub : K₀ ⊆ K ∩ S₀)
    {δ : ℝ} (hδ : 0 ≤ δ) (hsdiff : ν ((K ∩ S₀) \ K₀) < ENNReal.ofReal δ) :
    ν.real K - δ < ν.real K₀ := by
  have hK₀_top : ν K₀ ≠ ⊤ :=
    ne_top_of_le_ne_top hK_top (measure_mono (hK₀_sub.trans inter_subset_left))
  have hle : ν (K ∩ S₀) ≤ ν K₀ + ν ((K ∩ S₀) \ K₀) := by
    classical
    exact (measure_mono fun x hx ↦
      if h : x ∈ K₀ then Or.inl h else Or.inr ⟨hx, h⟩).trans (measure_union_le _ _)
  have hlt : ν K < ν K₀ + ENNReal.ofReal δ :=
    hKS₀ ▸ hle.trans_lt (ENNReal.add_lt_add_left hK₀_top hsdiff)
  have hreal := ENNReal.toReal_strict_mono
    (ENNReal.add_ne_top.mpr ⟨hK₀_top, ENNReal.ofReal_ne_top⟩) hlt
  rw [ENNReal.toReal_add hK₀_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ] at hreal
  change ν.real K < ν.real K₀ + δ at hreal; linarith

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
private lemma integral_ge_measureReal_of_eqOn_one {ν : Measure X} [IsFiniteMeasureOnCompacts ν]
    {K : Set X} (hK_comp : IsCompact K) (hK_top : ν K ≠ ⊤) {g : C_c(X, ℝ)}
    (hg_eq : EqOn (g : X → ℝ) 1 K) (hg_nn : ∀ x, 0 ≤ g x) : ν.real K ≤ ∫ x, g x ∂ν := by
  have hind : Integrable (K.indicator (1 : X → ℝ)) ν :=
    (integrableOn_const (C := (1 : ℝ)) (hs := hK_top)).integrable_indicator
      hK_comp.measurableSet
  rw [← integral_indicator_one hK_comp.measurableSet]
  refine integral_mono hind g.integrable fun x ↦ ?_
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx]; exact (hg_eq hx).ge
  · rw [Set.indicator_of_notMem hx]; exact hg_nn x

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
private lemma integral_le_measureReal_of_tsupport_subset {ν : Measure X}
    [IsFiniteMeasureOnCompacts ν] {U : Set X} (hU_open : IsOpen U) (hU_top : ν U ≠ ⊤)
    {g : C_c(X, ℝ)} (hg_supp : tsupport (g : X → ℝ) ⊆ U) (hg_le : ∀ x, g x ≤ 1) :
    ∫ x, g x ∂ν ≤ ν.real U := by
  have hind : Integrable (U.indicator (1 : X → ℝ)) ν :=
    (integrableOn_const (C := (1 : ℝ)) (hs := hU_top)).integrable_indicator
      hU_open.measurableSet
  rw [← integral_indicator_one hU_open.measurableSet]
  refine integral_mono g.integrable hind fun x ↦ ?_
  by_cases hx : x ∈ U
  · simp [hx, hg_le x]
  · simp [hx, image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hg_supp hm)]

omit [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
private lemma tsupport_sub_subset {f₁ f₂ : C_c(X, ℝ)} {K : Set X}
    (h₁ : tsupport (f₁ : X → ℝ) ⊆ K) (h₂ : tsupport (f₂ : X → ℝ) ⊆ K) :
    tsupport (⇑(f₁ - f₂) : X → ℝ) ⊆ K :=
  (tsupport_sub (f₁ : X → ℝ) (f₂ : X → ℝ)).trans (union_subset h₁ h₂)

/-- Variational characterization of the total variation measure on open sets against `C_c(X, ℝ)`
test functions supported in `U` with `|f| ≤ 1`. -/
theorem LocalSignedMeasure.totalVariation_open_eq_iSup_integral
    (μ : LocalSignedMeasure X) {U : Set X} (hU : IsOpen U) :
    μ.totalVariation U =
      ⨆ (f : C_c(X, ℝ)) (_ : tsupport (f : X → ℝ) ⊆ U ∧ ∀ x, |f x| ≤ 1),
        ENNReal.ofReal (μ.integral f) := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_lt fun r hr ↦ ?_
    -- Step 1: Inner-approximate `μ.totalVariation U` by a compact `K ⊆ U` and split on a Hahn set.
    have _ := μ.isBoundedlyFinite_totalVariation.isLocallyFiniteMeasure
    have _ := μ.isBoundedlyFinite_posPart.isLocallyFiniteMeasure
    have _ := μ.isBoundedlyFinite_negPart.isLocallyFiniteMeasure
    have _ : μ.totalVariation.Regular :=
      Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
    have _ : μ.posPart.Regular :=
      Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
    have _ : μ.negPart.Regular :=
      Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
    obtain ⟨K, hKU, hK_comp, hKr⟩ := hU.exists_lt_isCompact hr
    have hK_top := μ.isBoundedlyFinite_totalVariation.measure_ne_top hK_comp.isBounded
    have hKp_top := μ.isBoundedlyFinite_posPart.measure_ne_top hK_comp.isBounded
    have hKn_top := μ.isBoundedlyFinite_negPart.measure_ne_top hK_comp.isBounded
    have hr_top : r ≠ ⊤ := (hKr.trans hK_top.lt_top).ne
    have hr_real := ENNReal.toReal_strict_mono hK_top hKr
    change r.toReal < μ.totalVariation.real K at hr_real
    let t : ℝ := (r.toReal + μ.totalVariation.real K) / 2
    have hrt : r.toReal < t := by dsimp only [t]; linarith
    let δ : ℝ := (μ.totalVariation.real K - t) / 4
    have hδ : 0 < δ := by dsimp only [δ, t]; linarith
    have hδ_pos : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.mpr hδ).ne'
    let S := μ.mutuallySingular.nullSet
    have hS : MeasurableSet S := μ.mutuallySingular.measurableSet_nullSet
    have hKS_pos : μ.posPart (K ∩ Sᶜ) = μ.posPart K := by
      have h0 : μ.posPart (K \ Sᶜ) = 0 :=
        measure_mono_null (by rw [Set.sdiff_compl]; exact inter_subset_right)
          μ.mutuallySingular.measure_nullSet
      have hm := measure_inter_add_sdiff (μ := μ.posPart) K hS.compl
      rwa [h0, add_zero] at hm
    have hKS_neg : μ.negPart (K ∩ S) = μ.negPart K := by
      have h0 : μ.negPart (K \ S) = 0 :=
        measure_mono_null (fun _ hx ↦ hx.2) μ.mutuallySingular.measure_compl_nullSet
      have hm := measure_inter_add_sdiff (μ := μ.negPart) K hS
      rwa [h0, add_zero] at hm
    -- Step 2: Approximate `K ∩ Sᶜ` and `K ∩ S` by compacts `K₁, K₂` and separate by open sets.
    obtain ⟨K₁, hK₁_sub, hK₁_comp, hK₁_sdiff⟩ :=
      (hK_comp.measurableSet.inter hS.compl).exists_isCompact_sdiff_lt
        (ne_top_of_le_ne_top hKp_top (measure_mono inter_subset_left)) hδ_pos
    obtain ⟨K₂, hK₂_sub, hK₂_comp, hK₂_sdiff⟩ :=
      (hK_comp.measurableSet.inter hS).exists_isCompact_sdiff_lt
        (ne_top_of_le_ne_top hKn_top (measure_mono inter_subset_left)) hδ_pos
    have hK₁_neg0 : μ.negPart K₁ = 0 :=
      measure_mono_null (hK₁_sub.trans inter_subset_right)
        μ.mutuallySingular.measure_compl_nullSet
    have hK₂_pos0 : μ.posPart K₂ = 0 :=
      measure_mono_null (hK₂_sub.trans inter_subset_right) μ.mutuallySingular.measure_nullSet
    obtain ⟨V₁, V₂, hV₁_open, hV₂_open, hK₁V₁, hK₂V₂, hV_disj⟩ :=
      SeparatedNhds.of_isCompact_isCompact hK₁_comp hK₂_comp
        (disjoint_compl_left.mono (hK₁_sub.trans inter_subset_right)
          (hK₂_sub.trans inter_subset_right))
    obtain ⟨W₁, hK₁W₁, hW₁_open, hW₁_neg⟩ := Set.exists_isOpen_lt_of_lt K₁ (ENNReal.ofReal δ)
      (by rw [hK₁_neg0]; exact ENNReal.ofReal_pos.mpr hδ)
    obtain ⟨W₂, hK₂W₂, hW₂_open, hW₂_pos⟩ := Set.exists_isOpen_lt_of_lt K₂ (ENNReal.ofReal δ)
      (by rw [hK₂_pos0]; exact ENNReal.ofReal_pos.mpr hδ)
    let U₁ : Set X := V₁ ∩ U ∩ W₁
    let U₂ : Set X := V₂ ∩ U ∩ W₂
    have hU₁_open : IsOpen U₁ := (hV₁_open.inter hU).inter hW₁_open
    have hU₂_open : IsOpen U₂ := (hV₂_open.inter hU).inter hW₂_open
    have hU_disj : Disjoint U₁ U₂ := hV_disj.mono
      (inter_subset_left.trans inter_subset_left) (inter_subset_left.trans inter_subset_left)
    -- Step 3: Build `f = f₁ - f₂ ∈ C_c(X, ℝ)` via Urysohn's lemma and bound `μ.integral f > t`.
    obtain ⟨g₁, hg₁_eq, hg₁_cs, hg₁_supp, hg₁_rng⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK₁_comp hU₁_open
        (subset_inter (subset_inter hK₁V₁ (hK₁_sub.trans (inter_subset_left.trans hKU))) hK₁W₁)
    obtain ⟨g₂, hg₂_eq, hg₂_cs, hg₂_supp, hg₂_rng⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK₂_comp hU₂_open
        (subset_inter (subset_inter hK₂V₂ (hK₂_sub.trans (inter_subset_left.trans hKU))) hK₂W₂)
    let f₁ : C_c(X, ℝ) := ⟨g₁, hasCompactSupport_def.mpr hg₁_cs⟩
    let f₂ : C_c(X, ℝ) := ⟨g₂, hasCompactSupport_def.mpr hg₂_cs⟩
    let f : C_c(X, ℝ) := f₁ - f₂
    have hfU : tsupport (f : X → ℝ) ⊆ U :=
      tsupport_sub_subset (hg₁_supp.trans (inter_subset_left.trans inter_subset_right))
        (hg₂_supp.trans (inter_subset_left.trans inter_subset_right))
    have hf_abs : ∀ x, |f x| ≤ 1 := fun x ↦ by
      change |f₁ x - f₂ x| ≤ 1
      by_cases hx1 : x ∈ tsupport (f₁ : X → ℝ)
      · have hxU2 : x ∉ U₂ := fun h2 ↦ hU_disj.le_bot ⟨hg₁_supp hx1, h2⟩
        have hf2_0 : f₂ x = 0 :=
          image_eq_zero_of_notMem_tsupport fun h2 ↦ hxU2 (hg₂_supp h2)
        change |g₁ x - f₂ x| ≤ 1
        rw [hf2_0, sub_zero, abs_of_nonneg (hg₁_rng x).1]; exact (hg₁_rng x).2
      · have hf1_0 : f₁ x = 0 := image_eq_zero_of_notMem_tsupport hx1
        change |f₁ x - g₂ x| ≤ 1
        rw [hf1_0, zero_sub, abs_neg, abs_of_nonneg (hg₂_rng x).1]; exact (hg₂_rng x).2
    have hK₁_real := measureReal_gt_sub_of_sdiff_lt hKS_pos hKp_top hK₁_sub hδ.le hK₁_sdiff
    have hK₂_real := measureReal_gt_sub_of_sdiff_lt hKS_neg hKn_top hK₂_sub hδ.le hK₂_sdiff
    have hU₁_top : μ.negPart U₁ ≠ ⊤ :=
      ((measure_mono (inter_subset_right : U₁ ⊆ W₁)).trans_lt
        (hW₁_neg.trans ENNReal.ofReal_lt_top)).ne
    have hU₂_top : μ.posPart U₂ ≠ ⊤ :=
      ((measure_mono (inter_subset_right : U₂ ⊆ W₂)).trans_lt
        (hW₂_pos.trans ENNReal.ofReal_lt_top)).ne
    have hU₁_real : μ.negPart.real U₁ < δ := by
      have h := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top
        ((measure_mono (inter_subset_right : U₁ ⊆ W₁)).trans_lt hW₁_neg)
      rwa [ENNReal.toReal_ofReal hδ.le] at h
    have hU₂_real : μ.posPart.real U₂ < δ := by
      have h := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top
        ((measure_mono (inter_subset_right : U₂ ⊆ W₂)).trans_lt hW₂_pos)
      rwa [ENNReal.toReal_ofReal hδ.le] at h
    have _ := μ.isBoundedlyFinite_posPart.isFiniteMeasureOnCompacts
    have _ := μ.isBoundedlyFinite_negPart.isFiniteMeasureOnCompacts
    have hp_f1 := integral_ge_measureReal_of_eqOn_one hK₁_comp
      (ne_top_of_le_ne_top hKp_top (measure_mono (hK₁_sub.trans inter_subset_left)))
      (g := f₁) hg₁_eq (fun x ↦ (hg₁_rng x).1)
    have hn_f2 := integral_ge_measureReal_of_eqOn_one hK₂_comp
      (ne_top_of_le_ne_top hKn_top (measure_mono (hK₂_sub.trans inter_subset_left)))
      (g := f₂) hg₂_eq (fun x ↦ (hg₂_rng x).1)
    have hp_f2 := integral_le_measureReal_of_tsupport_subset hU₂_open hU₂_top
      (g := f₂) hg₂_supp (fun x ↦ (hg₂_rng x).2)
    have hn_f1 := integral_le_measureReal_of_tsupport_subset hU₁_open hU₁_top
      (g := f₁) hg₁_supp (fun x ↦ (hg₁_rng x).2)
    have htvK_real : μ.totalVariation.real K = μ.posPart.real K + μ.negPart.real K := by
      rw [LocalSignedMeasure.totalVariation_def, Measure.real, add_apply,
        ENNReal.toReal_add hKp_top hKn_top]; rfl
    have hf_eq : μ.integral f = ((∫ x, f₁ x ∂μ.posPart) - ∫ x, f₂ x ∂μ.posPart) -
        ((∫ x, f₁ x ∂μ.negPart) - ∫ x, f₂ x ∂μ.negPart) := by
      simp only [LocalSignedMeasure.integral_def, f, CompactlySupportedContinuousMap.coe_sub,
        Pi.sub_apply]
      rw [integral_sub f₁.integrable f₂.integrable, integral_sub f₁.integrable f₂.integrable]
    have hint_f : t < μ.integral f := by rw [hf_eq]; dsimp only [δ, t] at *; linarith
    have hr_lt_ofReal : r < ENNReal.ofReal (μ.integral f) := by
      rw [← ENNReal.ofReal_toReal hr_top]
      exact (ENNReal.ofReal_lt_ofReal_iff
        (lt_of_le_of_lt ENNReal.toReal_nonneg (hrt.trans hint_f))).mpr (hrt.trans hint_f)
    exact hr_lt_ofReal.trans_le (le_iSup₂_of_le f ⟨hfU, hf_abs⟩ le_rfl)
  · refine iSup₂_le fun f ⟨hfU, hf1⟩ ↦ ?_
    have hK_top := μ.isBoundedlyFinite_totalVariation.measure_ne_top f.hasCompactSupport.isBounded
    have hle : μ.integral f ≤ μ.totalVariation.real (tsupport (f : X → ℝ)) :=
      (le_abs_self _).trans <|
        (μ.abs_integral_compactlySupported_le f.hasCompactSupport f Subset.rfl hf1).trans_eq
          (one_mul _)
    calc ENNReal.ofReal (μ.integral f)
        ≤ ENNReal.ofReal (μ.totalVariation.real (tsupport (f : X → ℝ))) :=
            ENNReal.ofReal_le_ofReal hle
      _ = μ.totalVariation (tsupport (f : X → ℝ)) := ENNReal.ofReal_toReal hK_top
      _ ≤ μ.totalVariation U := measure_mono hfU

/-- Lower semicontinuity of total variation on open sets under local weak* convergence. -/
theorem LocalSignedMeasure.totalVariation_open_le_liminf
    {μs : ℕ → LocalSignedMeasure X} {μ : LocalSignedMeasure X}
    (h : TendstoLocalSignedWeak μs μ) {U : Set X} (hU : IsOpen U) :
    μ.totalVariation U ≤ liminf (fun i ↦ (μs i).totalVariation U) atTop := by
  rw [LocalSignedMeasure.totalVariation_open_eq_iSup_integral μ hU]
  refine iSup₂_le fun f ⟨hfU, hf1⟩ ↦ ?_
  have hlim : Tendsto (fun i ↦ ENNReal.ofReal ((μs i).integral f)) atTop
      (𝓝 (ENNReal.ofReal (μ.integral f))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (tendstoLocalSignedWeak_iff.mp h f)
  rw [← hlim.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun i ↦ ?_)
  rw [LocalSignedMeasure.totalVariation_open_eq_iSup_integral (μs i) hU]
  exact le_iSup₂_of_le f ⟨hfU, hf1⟩ le_rfl

end VariationalTV

/-! ### 2. Banach–Steinhaus uniform total-variation bounds on closed balls -/

section BanachSteinhausTV

variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]

private noncomputable def extendZero (U : Set X) (g : U → ℝ) (x : X) : ℝ := by
  classical
  exact if hx : x ∈ U then g ⟨x, hx⟩ else 0

omit [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
private lemma extendZero_of_mem {U : Set X} {g : U → ℝ} {x : X} (hx : x ∈ U) :
    extendZero U g x = g ⟨x, hx⟩ := by
  classical
  simp [extendZero, hx]

omit [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
private lemma extendZero_of_notMem {U : Set X} {g : U → ℝ} {x : X} (hx : x ∉ U) :
    extendZero U g x = 0 := by
  classical
  simp [extendZero, hx]

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
private lemma continuous_extendZero {U : Set X} (hU : IsOpen U) (g : C₀(U, ℝ)) :
    Continuous (extendZero U g) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · have hcontOn : ContinuousOn (extendZero U g) U := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hsub : U.domRestrict (extendZero U g) = fun u : U ↦ g u := by
        ext u; exact extendZero_of_mem u.2
      rw [hsub]
      exact g.continuous
    exact hcontOn.continuousAt (hU.mem_nhds hx)
  · rw [ContinuousAt, extendZero_of_notMem hx, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨C, hC_comp, hC⟩ := Filter.mem_cocompact.mp
      (Metric.tendsto_nhds.mp g.zero_at_infty' ε hε)
    have hK_closed : IsClosed (Subtype.val '' C) := (hC_comp.image continuous_subtype_val).isClosed
    have hx_not : x ∉ Subtype.val '' C := fun ⟨u, _, hu⟩ ↦ hx (hu ▸ u.2)
    refine Filter.mem_of_superset (hK_closed.isOpen_compl.mem_nhds hx_not) fun y hy ↦ ?_
    change dist (extendZero U g y) 0 < ε
    by_cases hyU : y ∈ U
    · rw [extendZero_of_mem hyU]
      have hmem_not : (⟨y, hyU⟩ : U) ∉ C := fun hmem ↦ hy ⟨⟨y, hyU⟩, hmem, rfl⟩
      exact hC hmem_not
    · rw [extendZero_of_notMem hyU, dist_self]
      exact hε

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
private lemma tsupport_extendZero_subset (x₀ : X) (R : ℝ)
    (g : C₀(Metric.ball x₀ (R + 1), ℝ)) :
    tsupport (extendZero (Metric.ball x₀ (R + 1)) g) ⊆ Metric.closedBall x₀ (R + 1) :=
  closure_minimal
    (fun _ hx ↦ Metric.ball_subset_closedBall
      (by_contra fun hxU ↦ hx (extendZero_of_notMem hxU)))
    Metric.isClosed_closedBall

omit [MeasurableSpace X] [BorelSpace X] in
private def extendToCc (x₀ : X) (R : ℝ) :
    C₀(Metric.ball x₀ (R + 1), ℝ) →ₗ[ℝ] C_c(X, ℝ) where
  toFun g :=
    ⟨⟨extendZero (Metric.ball x₀ (R + 1)) g, continuous_extendZero Metric.isOpen_ball g⟩,
      IsCompact.of_isClosed_subset (isCompact_closedBall x₀ (R + 1)) (isClosed_tsupport _)
        (tsupport_extendZero_subset x₀ R g)⟩
  map_add' g₁ g₂ := by
    ext x
    change extendZero (Metric.ball x₀ (R + 1)) (g₁ + g₂) x =
      extendZero (Metric.ball x₀ (R + 1)) g₁ x + extendZero (Metric.ball x₀ (R + 1)) g₂ x
    by_cases hx : x ∈ Metric.ball x₀ (R + 1)
    · rw [extendZero_of_mem hx, extendZero_of_mem hx, extendZero_of_mem hx]
      rfl
    · rw [extendZero_of_notMem hx, extendZero_of_notMem hx, extendZero_of_notMem hx, add_zero]
  map_smul' c g := by
    ext x
    change extendZero (Metric.ball x₀ (R + 1)) (c • g) x =
      c * extendZero (Metric.ball x₀ (R + 1)) g x
    by_cases hx : x ∈ Metric.ball x₀ (R + 1)
    · rw [extendZero_of_mem hx, extendZero_of_mem hx]
      rfl
    · rw [extendZero_of_notMem hx, extendZero_of_notMem hx, mul_zero]

omit [MeasurableSpace X] [BorelSpace X] in
private lemma extendToCc_abs_le_norm (x₀ : X) (R : ℝ)
    (g : C₀(Metric.ball x₀ (R + 1), ℝ)) (x : X) :
    |(extendToCc x₀ R g) x| ≤ ‖g‖ := by
  change |extendZero (Metric.ball x₀ (R + 1)) g x| ≤ ‖g‖
  by_cases hx : x ∈ Metric.ball x₀ (R + 1)
  · rw [extendZero_of_mem hx, ← Real.norm_eq_abs, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact g.toBCF.norm_coe_le_norm ⟨x, hx⟩
  · rw [extendZero_of_notMem hx, abs_zero]
    exact norm_nonneg g

private lemma extendFunctional_bound (x₀ : X) (R : ℝ) (μ : LocalSignedMeasure X)
    (g : C₀(Metric.ball x₀ (R + 1), ℝ)) :
    ‖(μ.toLinearMap.comp (extendToCc x₀ R)) g‖ ≤
      μ.totalVariation.real (Metric.closedBall x₀ (R + 1)) * ‖g‖ := by
  have hle := μ.abs_integral_compactlySupported_le (isCompact_closedBall x₀ (R + 1))
    (extendToCc x₀ R g) (tsupport_extendZero_subset x₀ R g) (extendToCc_abs_le_norm x₀ R g)
  rw [LinearMap.comp_apply, μ.toLinearMap_apply, Real.norm_eq_abs, mul_comm]
  exact hle

private def extendFunctional (x₀ : X) (R : ℝ) (μ : LocalSignedMeasure X) :
    C₀(Metric.ball x₀ (R + 1), ℝ) →L[ℝ] ℝ :=
  (μ.toLinearMap.comp (extendToCc x₀ R)).mkContinuous
    (μ.totalVariation.real (Metric.closedBall x₀ (R + 1))) (extendFunctional_bound x₀ R μ)

private lemma extendFunctional_apply (x₀ : X) (R : ℝ) (μ : LocalSignedMeasure X)
    (g : C₀(Metric.ball x₀ (R + 1), ℝ)) :
    extendFunctional x₀ R μ g = μ.integral (extendToCc x₀ R g) := by
  simp only [extendFunctional, LinearMap.mkContinuous_apply, LinearMap.comp_apply,
    LocalSignedMeasure.toLinearMap_apply]

/-- **Banach–Steinhaus uniform total-variation bound on closed balls**: if a family of locally
finite signed measures on a proper metric Borel space is pointwise bounded on every compactly
supported continuous test function `f : C_c(X, ℝ)`, then its total variation measures are
uniformly bounded on every closed ball `Metric.closedBall x₀ R`. -/
theorem exists_totalVariation_closedBall_bdd_of_forall_integral_bdd {ι : Type*}
    (x₀ : X) (μs : ι → LocalSignedMeasure X)
    (hbdd : ∀ f : C_c(X, ℝ), BddAbove (Set.range fun i ↦ |(μs i).integral f|)) :
    ∀ R : ℝ, 0 < R →
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i, (μs i).totalVariation (Metric.closedBall x₀ R) ≤ C := by
  intro R _
  have hBS : ∃ C', ∀ i, ‖extendFunctional x₀ R (μs i)‖ ≤ C' := by
    refine banach_steinhaus (g := fun i ↦ extendFunctional x₀ R (μs i)) fun g ↦ ?_
    obtain ⟨b, hb⟩ := hbdd (extendToCc x₀ R g)
    refine ⟨b, fun i ↦ ?_⟩
    rw [extendFunctional_apply, Real.norm_eq_abs]
    exact hb ⟨i, rfl⟩
  obtain ⟨C', hC'⟩ := hBS
  refine ⟨ENNReal.ofReal (max C' 0), ENNReal.ofReal_ne_top, fun i ↦ ?_⟩
  refine (measure_mono (Metric.closedBall_subset_ball (lt_add_one R) :
    Metric.closedBall x₀ R ⊆ Metric.ball x₀ (R + 1))).trans ?_
  rw [LocalSignedMeasure.totalVariation_open_eq_iSup_integral (μs i) Metric.isOpen_ball]
  refine iSup₂_le fun f ⟨hfU, hf1⟩ ↦ ENNReal.ofReal_le_ofReal ?_
  have hK_sub : IsCompact (Subtype.val ⁻¹' tsupport (f : X → ℝ) :
      Set (Metric.ball x₀ (R + 1))) := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff,
      Subtype.image_preimage_coe, inter_eq_right.mpr hfU]
    exact f.hasCompactSupport
  have hcs_sub : HasCompactSupport (fun u : Metric.ball x₀ (R + 1) ↦ f u) :=
    HasCompactSupport.of_support_subset_isCompact hK_sub fun u hu ↦
      subset_tsupport (f : X → ℝ) hu
  let g : C₀(Metric.ball x₀ (R + 1), ℝ) :=
    ⟨f.toContinuousMap.restrict (Metric.ball x₀ (R + 1)), hcs_sub.is_zero_at_infty⟩
  have htoCc_g : extendToCc x₀ R g = f := by
    ext x
    change extendZero (Metric.ball x₀ (R + 1)) g x = f x
    by_cases hx : x ∈ Metric.ball x₀ (R + 1)
    · rw [extendZero_of_mem hx]; rfl
    · rw [extendZero_of_notMem hx]
      exact (image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hfU hm)).symm
  have hg_norm : ‖g‖ ≤ 1 := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
      BoundedContinuousFunction.norm_le zero_le_one]
    intro u
    rw [ZeroAtInftyContinuousMap.toBCF_apply]
    change ‖(f : X → ℝ) u‖ ≤ 1
    rw [Real.norm_eq_abs]
    exact hf1 u
  have hTi_norm : ‖extendFunctional x₀ R (μs i) g‖ ≤ max C' 0 :=
    calc ‖extendFunctional x₀ R (μs i) g‖
        ≤ ‖extendFunctional x₀ R (μs i)‖ * ‖g‖ :=
          (extendFunctional x₀ R (μs i)).le_opNorm g
      _ ≤ ‖extendFunctional x₀ R (μs i)‖ * 1 :=
          mul_le_mul_of_nonneg_left hg_norm (norm_nonneg (extendFunctional x₀ R (μs i)))
      _ = ‖extendFunctional x₀ R (μs i)‖ := mul_one _
      _ ≤ C' := hC' i
      _ ≤ max C' 0 := le_max_left _ _
  have hle_abs : (μs i).integral f ≤ ‖extendFunctional x₀ R (μs i) g‖ := by
    rw [extendFunctional_apply, htoCc_g, Real.norm_eq_abs]
    exact le_abs_self _
  exact hle_abs.trans hTi_norm

/-- If every subsequence of a sequence of locally finite signed measures on a proper metric
Borel space admits a further locally weak*-convergent subsequence, then the total variations of
the sequence are uniformly bounded on every closed ball. -/
theorem exists_totalVariation_closedBall_bdd_of_forall_subseq
    (x₀ : X) (μs : ℕ → LocalSignedMeasure X)
    (hsub : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ (μ : LocalSignedMeasure X) (ψ : ℕ → ℕ),
        StrictMono ψ ∧ TendstoLocalSignedWeak ((μs ∘ φ) ∘ ψ) μ) :
    ∀ R : ℝ, 0 < R →
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i, (μs i).totalVariation (Metric.closedBall x₀ R) ≤ C := by
  refine exists_totalVariation_closedBall_bdd_of_forall_integral_bdd x₀ μs fun f ↦ ?_
  by_contra hnot
  have hex : ∀ (N : ℕ) (M : ℝ), ∃ i : ℕ, N < i ∧ M < |(μs i).integral f| := fun N M ↦ by
    let B : ℝ := max M ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      fun j ↦ |(μs j).integral f|)
    have hnb : ¬ ∀ y ∈ Set.range (fun i ↦ |(μs i).integral f|), y ≤ B := fun hB ↦ hnot ⟨B, hB⟩
    push Not at hnb
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hnb
    refine ⟨i, ?_, (le_max_left _ _).trans_lt hi⟩
    by_contra hiN
    have hmem : i ∈ Finset.range (N + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hiN))
    have hle : |(μs i).integral f| ≤ B :=
      (Finset.le_sup' (fun j ↦ |(μs j).integral f|) hmem).trans (le_max_right _ _)
    linarith
  let step : ∀ k : ℕ, { i : ℕ // (k : ℝ) < |(μs i).integral f| } →
      { i : ℕ // ((k + 1 : ℕ) : ℝ) < |(μs i).integral f| } := fun k p ↦
    let h := hex p.1 ((k + 1 : ℕ) : ℝ)
    ⟨Classical.choose h, (Classical.choose_spec h).2⟩
  let build : ∀ k : ℕ, { i : ℕ // (k : ℝ) < |(μs i).integral f| } :=
    Nat.rec ⟨Classical.choose (hex 0 0), by simpa using (Classical.choose_spec (hex 0 0)).2⟩ step
  let φ : ℕ → ℕ := fun k ↦ (build k).1
  have hφ_gt : ∀ k : ℕ, (k : ℝ) < |(μs (φ k)).integral f| := fun k ↦ (build k).2
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    (Classical.choose_spec (hex (build k).1 ((k + 1 : ℕ) : ℝ))).1
  obtain ⟨μ, ψ, hψ_mono, hlim⟩ := hsub φ hφ_mono
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendstoLocalSignedWeak_iff.mp hlim f) 1 zero_lt_one
  obtain ⟨k, hk⟩ := exists_nat_gt (max (N : ℝ) (|μ.integral f| + 1))
  have hdist := hN k (Nat.le_of_lt (Nat.cast_lt.mp (lt_of_le_of_lt (le_max_left _ _) hk)))
  rw [Function.comp_apply, Function.comp_apply, Real.dist_eq] at hdist
  have hbd1 : |(μs (φ (ψ k))).integral f| < |μ.integral f| + 1 := by
    have htri : |(μs (φ (ψ k))).integral f| ≤
        |(μs (φ (ψ k))).integral f - μ.integral f| + |μ.integral f| := by
      simpa [sub_add_cancel] using abs_add_le ((μs (φ (ψ k))).integral f - μ.integral f)
        (μ.integral f)
    linarith
  have hbd2 : |μ.integral f| + 1 < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
  have hk_le : (k : ℝ) ≤ (ψ k : ℝ) := Nat.cast_le.mpr (hψ_mono.id_le k)
  have hbd3 := hφ_gt (ψ k)
  linarith

end BanachSteinhausTV

/-! ### 3. Local Radon–Nikodym theorem -/

section LocalRadonNikodym

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

omit [PseudoMetricSpace X] in
private lemma rnDeriv_ae_zero_on_null {ν ρ : Measure X} [SigmaFinite ν] [SigmaFinite ρ]
    (hν_ac : ν ≪ ρ) {T : Set X} (hT : MeasurableSet T) (hνT : ν.restrict T = 0) :
    ∀ᵐ x ∂ρ, x ∈ T → (ν.rnDeriv ρ x).toReal = 0 := by
  have hzero : T.indicator (ν.rnDeriv ρ) =ᵐ[ρ] 0 := by
    rw [← withDensity_eq_zero_iff ((Measure.measurable_rnDeriv ν ρ).indicator hT).aemeasurable,
      withDensity_indicator hT, ← restrict_withDensity hT,
      Measure.withDensity_rnDeriv_eq ν ρ hν_ac, hνT]
  filter_upwards [hzero] with x hx hxT
  have h1 : ν.rnDeriv ρ x = 0 := by simpa [Set.indicator_of_mem hxT] using hx
  simp [h1]

omit [PseudoMetricSpace X] in
private lemma measureReal_withDensity_ofReal_eq_setIntegral {ρ : Measure X} [SigmaFinite ρ]
    {ψ : X → ℝ} {s : Set X} (hψ_int : IntegrableOn (fun x ↦ max (ψ x) 0) s ρ) :
    (ρ.withDensity (fun x ↦ ENNReal.ofReal (ψ x))).real s = ∫ x in s, max (ψ x) 0 ∂ρ := by
  have hden : (fun x ↦ ENNReal.ofReal (ψ x)) = fun x ↦ ENNReal.ofReal (max (ψ x) 0) := by
    ext x; rcases le_total 0 (ψ x) with hx | hx
    · rw [max_eq_left hx]
    · rw [max_eq_right hx, ENNReal.ofReal_eq_zero.mpr hx, ENNReal.ofReal_zero]
  have hnn : (0 : ℝ) ≤ ∫ x in s, max (ψ x) 0 ∂ρ := integral_nonneg fun _ ↦ le_max_right _ _
  rw [Measure.real, withDensity_apply' _ s, hden,
    ← ofReal_integral_eq_lintegral_ofReal hψ_int (ae_of_all _ fun _ ↦ le_max_right _ _),
    ENNReal.toReal_ofReal hnn]

/-- **Local Radon–Nikodym theorem** for boundedly finite signed measures: if `μ.totalVariation ≪ ρ`
for a `σ`-finite measure `ρ`, then there exists a measurable, locally `ρ`-integrable real density
`θ` representing `μ.posPart`, `μ.negPart`, `μ.totalVariation`, and `μ.apply`. -/
theorem exists_localIntegrable_eq_withDensity_of_totalVariation_ac
    (μ : LocalSignedMeasure X) {ρ : Measure X} [SigmaFinite ρ] (hac : μ.totalVariation ≪ ρ) :
    ∃ θ : X → ℝ, Measurable θ ∧ LocallyIntegrable θ ρ ∧
      μ.posPart = ρ.withDensity (fun x ↦ ENNReal.ofReal (θ x)) ∧
      μ.negPart = ρ.withDensity (fun x ↦ ENNReal.ofReal (-θ x)) ∧
      μ.totalVariation = ρ.withDensity (fun x ↦ ENNReal.ofReal |θ x|) ∧
      (∀ s : Set X, μ.totalVariation s < ∞ → IntegrableOn θ s ρ) ∧
      (∀ s : Set X, IsBounded s → IntegrableOn θ s ρ) ∧
      (∀ s : Set X, μ.totalVariation s < ∞ → μ.apply s = ∫ x in s, θ x ∂ρ) := by
  have _ := μ.isBoundedlyFinite_posPart.sigmaFinite
  have _ := μ.isBoundedlyFinite_negPart.sigmaFinite
  have hp_ac := μ.posPart_le_totalVariation.absolutelyContinuous.trans hac
  have hq_ac := μ.negPart_le_totalVariation.absolutelyContinuous.trans hac
  let f : X → ℝ := fun x ↦ (μ.posPart.rnDeriv ρ x).toReal
  let g : X → ℝ := fun x ↦ (μ.negPart.rnDeriv ρ x).toReal
  let θ : X → ℝ := fun x ↦ f x - g x
  have hθ_meas : Measurable θ :=
    (Measure.measurable_rnDeriv μ.posPart ρ).ennreal_toReal.sub
      (Measure.measurable_rnDeriv μ.negPart ρ).ennreal_toReal
  let S := μ.mutuallySingular.nullSet
  have hS : MeasurableSet S := μ.mutuallySingular.measurableSet_nullSet
  have hfp_ae0 := rnDeriv_ae_zero_on_null hp_ac hS μ.mutuallySingular.restrict_nullSet
  have hgq_ae0 :=
    rnDeriv_ae_zero_on_null hq_ac hS.compl μ.mutuallySingular.restrict_compl_nullSet
  have hθ_pos_ae : (fun x ↦ ENNReal.ofReal (θ x)) =ᵐ[ρ] μ.posPart.rnDeriv ρ := by
    filter_upwards [Measure.rnDeriv_lt_top μ.posPart ρ, hfp_ae0, hgq_ae0] with x hx_top hfp hgp
    by_cases hxS : x ∈ S
    · have hf0 : f x = 0 := hfp hxS
      have hrn0 : μ.posPart.rnDeriv ρ x = 0 := by
        by_contra hne; exact (ENNReal.toReal_pos hne hx_top.ne).ne' hf0
      rw [ENNReal.ofReal_eq_zero.mpr (by simp [θ, hf0, g, ENNReal.toReal_nonneg]), hrn0]
    · have hg0 : g x = 0 := hgp hxS
      simp [θ, hg0, f, ENNReal.ofReal_toReal hx_top.ne]
  have hθ_neg_ae : (fun x ↦ ENNReal.ofReal (-θ x)) =ᵐ[ρ] μ.negPart.rnDeriv ρ := by
    filter_upwards [Measure.rnDeriv_lt_top μ.negPart ρ, hfp_ae0, hgq_ae0] with x hx_top hfp hgp
    by_cases hxS : x ∈ S
    · have hf0 : f x = 0 := hfp hxS
      simp [θ, hf0, g, ENNReal.ofReal_toReal hx_top.ne]
    · have hg0 : g x = 0 := hgp hxS
      have hrn0 : μ.negPart.rnDeriv ρ x = 0 := by
        by_contra hne; exact (ENNReal.toReal_pos hne hx_top.ne).ne' hg0
      rw [ENNReal.ofReal_eq_zero.mpr (by simp [θ, hg0, f, ENNReal.toReal_nonneg]), hrn0]
  have hpos_wd : μ.posPart = ρ.withDensity (fun x ↦ ENNReal.ofReal (θ x)) :=
    (Measure.withDensity_rnDeriv_eq μ.posPart ρ hp_ac).symm.trans
      (withDensity_congr_ae hθ_pos_ae).symm
  have hneg_wd : μ.negPart = ρ.withDensity (fun x ↦ ENNReal.ofReal (-θ x)) :=
    (Measure.withDensity_rnDeriv_eq μ.negPart ρ hq_ac).symm.trans
      (withDensity_congr_ae hθ_neg_ae).symm
  have htv_wd : μ.totalVariation = ρ.withDensity (fun x ↦ ENNReal.ofReal |θ x|) := by
    rw [LocalSignedMeasure.totalVariation_def, hpos_wd, hneg_wd,
      ← withDensity_add_left hθ_meas.ennreal_ofReal]
    refine withDensity_congr_ae (ae_of_all ρ fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    rcases le_total 0 (θ x) with hx | hx
    · rw [abs_of_nonneg hx, ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hx), add_zero]
    · rw [abs_of_nonpos hx, ENNReal.ofReal_eq_zero.mpr hx, zero_add]
  have hint_on : ∀ s : Set X, μ.totalVariation s < ∞ → IntegrableOn θ s ρ := fun s hs ↦ by
    refine ⟨hθ_meas.aestronglyMeasurable.restrict, ?_⟩
    rw [hasFiniteIntegral_def]
    have heq : (∫⁻ x in s, ‖θ x‖ₑ ∂ρ) = μ.totalVariation s := by
      rw [htv_wd, withDensity_apply' _ s]
      exact lintegral_congr fun x ↦ by rw [← Real.norm_eq_abs, ofReal_norm]
    exact heq ▸ hs
  have hint_bd : ∀ s : Set X, IsBounded s → IntegrableOn θ s ρ := fun s hs ↦
    hint_on s (μ.isBoundedlyFinite_totalVariation s hs)
  have hloc : LocallyIntegrable θ ρ := fun x ↦
    ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, hint_bd _ isBounded_ball⟩
  have happ : ∀ s : Set X, μ.totalVariation s < ∞ → μ.apply s = ∫ x in s, θ x ∂ρ := fun s hs ↦ by
    have hpos_int := (hint_on s hs).pos_part
    have hneg_int : IntegrableOn (fun x ↦ max (-θ x) 0) s ρ := (hint_on s hs).neg.pos_part
    rw [LocalSignedMeasure.apply_def, hpos_wd, hneg_wd,
      measureReal_withDensity_ofReal_eq_setIntegral hpos_int,
      measureReal_withDensity_ofReal_eq_setIntegral hneg_int, ← integral_sub hpos_int hneg_int]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    rcases le_total 0 (θ x) with hx | hx <;> simp [hx]
  exact ⟨θ, hθ_meas, hloc, hpos_wd, hneg_wd, htv_wd, hint_on, hint_bd, happ⟩

end LocalRadonNikodym

/-! ### 4. Concrete positive and negative witnesses on `ℝ` -/

section Witnesses

/-- Cancelling dipole witness: `δ_{1/(j+1)} - δ_{-1/(j+1)} ⇀* 0` locally weak* on `ℝ`, while
total variation on `B(0, 2)` equals `2` for every `j` and drops strictly to `0` in the limit. -/
theorem dipole_tendstoLocalSignedWeak_zero_real :
    let μs : ℕ → LocalSignedMeasure ℝ := fun j ↦
      LocalSignedMeasure.ofMeasure (Measure.dirac (1 / ((j : ℝ) + 1))) (.dirac _) -
        LocalSignedMeasure.ofMeasure (Measure.dirac (-(1 / ((j : ℝ) + 1)))) (.dirac _)
    TendstoLocalSignedWeak μs 0 ∧
      (∀ j : ℕ, (μs j).totalVariation (Metric.ball 0 2) = 2) ∧
      (0 : LocalSignedMeasure ℝ).totalVariation (Metric.ball 0 2) < 2 := by
  intro μs
  have hlim : TendstoLocalSignedWeak μs 0 := tendstoLocalSignedWeak_iff.mpr fun f ↦ by
    have h1 := (f.continuous.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun j : ℕ ↦ f (-(1 / ((j : ℝ) + 1)))) atTop (𝓝 (f 0)) :=
      (f.continuous.tendsto 0).comp
        (by simpa [neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg)
    have hint : ∀ j : ℕ,
        (μs j).integral f = f (1 / ((j : ℝ) + 1)) - f (-(1 / ((j : ℝ) + 1))) := fun j ↦ by
      dsimp only [μs]
      rw [LocalSignedMeasure.integral_compactlySupported_sub,
        LocalSignedMeasure.integral_ofMeasure, LocalSignedMeasure.integral_ofMeasure,
        integral_dirac, integral_dirac]
    simpa [hint] using h1.sub h2
  have htv : ∀ j : ℕ, (μs j).totalVariation (Metric.ball 0 2) = 2 := fun j ↦ by
    have hne : (1 / ((j : ℝ) + 1)) ≠ -(1 / ((j : ℝ) + 1)) := by
      have hp : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      linarith
    have hsing :
        Measure.dirac (1 / ((j : ℝ) + 1)) ⟂ₘ Measure.dirac (-(1 / ((j : ℝ) + 1))) := by
      refine ⟨{-(1 / ((j : ℝ) + 1))}, measurableSet_singleton _, ?_, ?_⟩
      · rw [Measure.dirac_apply' _ (measurableSet_singleton _),
          Set.indicator_of_notMem (by simpa [Set.mem_singleton_iff] using hne)]
      · simp [Measure.dirac_apply' _ (measurableSet_singleton _).compl]
    have hμj : μs j = ⟨Measure.dirac (1 / ((j : ℝ) + 1)),
        Measure.dirac (-(1 / ((j : ℝ) + 1))), .dirac _, .dirac _, hsing⟩ := by
      dsimp only [μs]; rw [LocalSignedMeasure.ofMeasure_sub_ofMeasure]
      exact LocalSignedMeasure.ofSub_eq_of_add_eq (.dirac _) (.dirac _) (.dirac _) (.dirac _)
        hsing (add_comm _ _)
    have hp_mem : (1 / ((j : ℝ) + 1)) ∈ Metric.ball (0 : ℝ) 2 := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      exact (div_le_one (by positivity)).mpr (by linarith) |>.trans_lt (by norm_num)
    have hn_mem : -(1 / ((j : ℝ) + 1)) ∈ Metric.ball (0 : ℝ) 2 := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by positivity)]
      exact (div_le_one (by positivity)).mpr (by linarith) |>.trans_lt (by norm_num)
    rw [LocalSignedMeasure.totalVariation_def, congrArg LocalSignedMeasure.posPart hμj,
      congrArg LocalSignedMeasure.negPart hμj, add_apply,
      Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet,
      Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet,
      Set.indicator_of_mem hp_mem, Set.indicator_of_mem hn_mem]
    norm_num
  exact ⟨hlim, htv, by simp⟩

/-- Negative precompactness witness: unbounded total variation `(j + 1) • δ₀` on `ℝ` admits no
locally weak*-convergent subsequence. -/
theorem not_exists_subseq_tendstoLocalSignedWeak_unbounded_real :
    let νs : ℕ → LocalSignedMeasure ℝ := fun j ↦
      ((j : ℝ) + 1) • LocalSignedMeasure.ofMeasure (Measure.dirac 0) (.dirac 0)
    ¬ ∃ (ν : LocalSignedMeasure ℝ) (φ : ℕ → ℕ),
        StrictMono φ ∧ TendstoLocalSignedWeak (νs ∘ φ) ν := by
  intro νs ⟨ν, φ, hφ, hlim⟩
  obtain ⟨g, hg1, hg2, _, _⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    isCompact_singleton isOpen_univ (subset_univ {(0 : ℝ)})
  let f : C_c(ℝ, ℝ) := ⟨g, hasCompactSupport_def.mpr hg2⟩
  have hf0 : f 0 = 1 := hg1 (mem_singleton 0)
  have hcomp := tendstoLocalSignedWeak_iff.mp hlim f
  have heval : ∀ k : ℕ, (νs (φ k)).integral f = (φ k : ℝ) + 1 := fun k ↦ by
    dsimp only [νs]
    rw [LocalSignedMeasure.integral_smul_left, LocalSignedMeasure.integral_ofMeasure,
      integral_dirac, hf0, mul_one]
  simp_rw [Function.comp_apply, heval] at hcomp
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hcomp 1 zero_lt_one
  obtain ⟨k, hk⟩ := exists_nat_gt (max (N : ℝ) (ν.integral f + 1))
  have hdist := hN k (Nat.le_of_lt (Nat.cast_lt.mp (lt_of_le_of_lt (le_max_left _ _) hk)))
  rw [Real.dist_eq, abs_lt] at hdist
  have hle : (k : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hφ.id_le k)
  have hk2 : ν.integral f + 1 < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
  linarith

end Witnesses

end PaperLib.MeasureTheory
