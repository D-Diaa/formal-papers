/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Measure.DensitySemicontinuity.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Upper and Lower Semicontinuity of Radon–Nikodym Density Functionals

Establishes weighted and unweighted upper semicontinuity and lower semicontinuity for
Radon–Nikodym density functionals under vague convergence of σ-finite Radon measures on locally
compact Hausdorff Borel spaces, along with non-vacuity and sharpness witnesses on `ℝ`. All
formalized results in this module are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.MeasureTheory.integrableOn_concave_rnDeriv_mul`,
  `PaperLib.MeasureTheory.limsup_setIntegral_concave_rnDeriv_mul_le`: compact-set integrability and
  weighted upper semicontinuity of concave vanishing density functionals under vague convergence.
* `PaperLib.MeasureTheory.integrable_concave_rnDeriv_mul_of_support_subset`,
  `PaperLib.MeasureTheory.limsup_integral_concave_rnDeriv_mul_le`,
  `PaperLib.MeasureTheory.integrable_concave_rnDeriv_of_support_subset`,
  `PaperLib.MeasureTheory.limsup_integral_concave_rnDeriv_le`: global weighted and unweighted upper
  semicontinuity when the supports lie inside a fixed compact set.
* `PaperLib.MeasureTheory.setLIntegral_convex_rnDeriv_mul_le_liminf`,
  `PaperLib.MeasureTheory.setLIntegral_convex_rnDeriv_le_liminf`: weighted and unweighted
  compact-set lower semicontinuity for extended-valued convex decreasing vanishing profiles.
* `PaperLib.MeasureTheory.isConcaveVanishing_sqrt`,
  `PaperLib.MeasureTheory.isConvexDecreasingVanishing_inv_one_add`,
  `PaperLib.MeasureTheory.isConvexDecreasingVanishing_inv`,
  `PaperLib.MeasureTheory.vagueTendsto_concentratingInterval_dirac`,
  `PaperLib.MeasureTheory.concentratingInterval_sqrt_tendsto_zero`,
  `PaperLib.MeasureTheory.strict_usc_empiricalUniform_sqrt`: concrete profile instances, necessity
  of sublinear growth at `∞`, and strict upper semicontinuity witnesses on `ℝ`.

## References

* L. Ambrosio, N. Fusco, and D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford Mathematical Monographs, Clarendon Press, Oxford, 2000 (DOI:
  `10.1093/oso/9780198502456.001.0001`).
* L. Ambrosio, N. Gigli, and G. Savaré, *Gradient Flows: In Metric Spaces and in the Space of
  Probability Measures*, Lectures in Mathematics ETH Zürich, Birkhäuser, Basel, 2005 (DOI:
  `10.1007/978-3-7643-8722-8`).
* V. I. Bogachev, *Measure Theory*, Springer-Verlag, Berlin, 2007 (ISBN `978-3-540-34513-8`, DOI:
  `10.1007/978-3-540-34514-5`).
* G. Bouchitté and G. Buttazzo, *New lower semicontinuity results for nonconvex functionals
  defined on measures*, Nonlinear Anal. **15** (1990), no. 7, 679–692 (DOI:
  `10.1016/0362-546x(90)90007-4`).
-/

public section

noncomputable section

open Filter Set Topology CompactlySupportedContinuousMap _root_.MeasureTheory
open scoped ENNReal NNReal CompactlySupported

namespace PaperLib.MeasureTheory

/-! ### 4. Upper semicontinuity theorems -/

section UpperSemicontinuity

private lemma exists_nonneg_upper_bound_on_compact {X : Type*} [TopologicalSpace X]
    {C : Set X} (hC : IsCompact C)
    {w₀ : X → ℝ} (hw₀ : ContinuousOn w₀ C) (hw₀_nn : ∀ x ∈ C, 0 ≤ w₀ x) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ C, w₀ x ≤ M := by
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · exact ⟨0, le_rfl, fun _ h ↦ h.elim⟩
  · obtain ⟨x₀, hx₀, hmax⟩ := hC.exists_isMaxOn hCne hw₀
    exact ⟨w₀ x₀, hw₀_nn x₀ hx₀, fun x hx ↦ hmax hx⟩

section Integrability

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

private lemma setIntegral_concave_rnDeriv_mul_le_linear {lam ν : Measure X}
    [IsFiniteMeasureOnCompacts lam] [IsFiniteMeasureOnCompacts ν]
    {ζ : ℝ → ℝ} (hζ : IsConcaveVanishing ζ) {S L : Set X} (hS : IsCompact S)
    (hLS : L ⊆ S) (hLm : MeasurableSet L) {w : X → ℝ} (hw : Continuous w) (hw_nn : ∀ x, 0 ≤ w x)
    {t : ℝ} (ht : 0 < t) :
    ∫ x in L, ζ ((ν.rnDeriv lam x).toReal) * w x ∂lam ≤
      ζ t * ∫ x in L, w x ∂lam + (ζ t / t) * ∫ x in L, (ν.rnDeriv lam x).toReal * w x ∂lam := by
  have hint_w : IntegrableOn w L lam :=
    (hw.continuousOn.integrableOn_compact hS).mono_set hLS
  have hint_rn : IntegrableOn (fun x ↦ (ν.rnDeriv lam x).toReal * w x) L lam :=
    (integrableOn_toReal_rnDeriv_mul hS hw.continuousOn fun x _ ↦ hw_nn x).mono_set hLS
  have hmono : ∫ x in L, ζ ((ν.rnDeriv lam x).toReal) * w x ∂lam ≤
      ∫ x in L, (ζ t * w x + (ζ t / t) * ((ν.rnDeriv lam x).toReal * w x)) ∂lam := by
    refine setIntegral_mono_on ?_ ((hint_w.const_mul (ζ t)).add (hint_rn.const_mul (ζ t / t))) hLm
      fun x _ ↦ ?_
    · refine Integrable.mono' ((hint_w.const_mul (ζ t)).add (hint_rn.const_mul (ζ t / t))) ?_ ?_
      · exact ((hζ.measurable_comp (ν.measurable_rnDeriv lam).ennreal_toReal
          (fun _ ↦ ENNReal.toReal_nonneg)).aestronglyMeasurable).mul
          (hw.continuousOn.aestronglyMeasurable hLm)
      · filter_upwards [ae_restrict_mem hLm] with x _
        rw [Real.norm_of_nonneg (mul_nonneg (hζ.nonneg ENNReal.toReal_nonneg) (hw_nn x))]
        have hle := hζ.le_add_mul (s := (ν.rnDeriv lam x).toReal) ENNReal.toReal_nonneg ht
        dsimp only [Pi.add_apply]; nlinarith [hw_nn x]
    · have hle := hζ.le_add_mul (s := (ν.rnDeriv lam x).toReal) ENNReal.toReal_nonneg ht
      nlinarith [hw_nn x]
  rwa [integral_add (hint_w.const_mul _) (hint_rn.const_mul _),
    integral_const_mul, integral_const_mul] at hmono

/-- On a compact set `C`, the weighted concave density integrand
`x ↦ ζ((ν.rnDeriv lam x).toReal) * w₀ x` is `lam`-integrable for any concave vanishing profile
`ζ` and nonnegative continuous weight `w₀`. -/
theorem integrableOn_concave_rnDeriv_mul {lam ν : Measure X}
    [IsFiniteMeasureOnCompacts lam] [IsFiniteMeasureOnCompacts ν]
    {ζ : ℝ → ℝ} (hζ : IsConcaveVanishing ζ) {C : Set X} (hC : IsCompact C)
    {w₀ : X → ℝ} (hw₀ : ContinuousOn w₀ C) (hw₀_nn : ∀ x ∈ C, 0 ≤ w₀ x) :
    IntegrableOn (fun x ↦ ζ ((ν.rnDeriv lam x).toReal) * w₀ x) C lam := by
  obtain ⟨M, _, hM⟩ := exists_nonneg_upper_bound_on_compact hC hw₀ hw₀_nn
  have hdom : IntegrableOn (fun x ↦ M * ζ 1 + M * ζ 1 * (ν.rnDeriv lam x).toReal) C lam :=
    (integrableOn_const hC.measure_lt_top.ne).add
      ((ν.integrableOn_toReal_rnDeriv hC.measure_lt_top.ne).const_mul (M * ζ 1))
  refine Integrable.mono' hdom
    (((hζ.measurable_comp (ν.measurable_rnDeriv lam).ennreal_toReal
      (fun _ ↦ ENNReal.toReal_nonneg)).aestronglyMeasurable).mul
      (hw₀.aestronglyMeasurable hC.measurableSet)) ?_
  filter_upwards [ae_restrict_mem hC.measurableSet] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg (hζ.nonneg ENNReal.toReal_nonneg) (hw₀_nn x hx))]
  have h2 := hζ.le_add_mul (s := (ν.rnDeriv lam x).toReal) ENNReal.toReal_nonneg zero_lt_one
  rw [div_one] at h2
  have hζ1 : 0 ≤ ζ 1 := hζ.nonneg zero_le_one
  have h3 := mul_le_mul_of_nonneg_right h2 (hw₀_nn x hx)
  have h4 : (ζ 1 + ζ 1 * (ν.rnDeriv lam x).toReal) * w₀ x ≤
      (ζ 1 + ζ 1 * (ν.rnDeriv lam x).toReal) * M :=
    mul_le_mul_of_nonneg_left (hM x hx) (add_nonneg hζ1 (mul_nonneg hζ1 ENNReal.toReal_nonneg))
  change _ ≤ M * ζ 1 + M * ζ 1 * (ν.rnDeriv lam x).toReal
  linarith

private lemma indicator_concave_rnDeriv_mul_ae_eq {lam ν : Measure X} [ν.Regular]
    {ζ : ℝ → ℝ} (hζ : IsConcaveVanishing ζ) {C : Set X} (hC : IsCompact C)
    (hsupp : ν.support ⊆ C) (w₀ : X → ℝ) :
    C.indicator (fun x ↦ ζ ((ν.rnDeriv lam x).toReal) * w₀ x) =ᵐ[lam]
      fun x ↦ ζ ((ν.rnDeriv lam x).toReal) * w₀ x := by
  have hνCc : ν Cᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hsupp) ν.measure_compl_support_of_regular
  have hlint : ∫⁻ x in Cᶜ, ν.rnDeriv lam x ∂lam = 0 :=
    le_antisymm ((ν.setLIntegral_rnDeriv_le Cᶜ).trans hνCc.le) bot_le
  have hae : ∀ᵐ x ∂lam, x ∈ Cᶜ → ν.rnDeriv lam x = 0 :=
    (ae_restrict_iff' hC.measurableSet.compl).mp
      ((lintegral_eq_zero_iff (ν.measurable_rnDeriv lam)).mp hlint)
  filter_upwards [hae] with x hx
  by_cases hxC : x ∈ C <;> simp [hxC, hζ.map_zero, hx]

/-- Global integrability of the weighted concave density functional when `ν.support ⊆ C` for a
compact set `C`. -/
theorem integrable_concave_rnDeriv_mul_of_support_subset {lam ν : Measure X}
    [IsFiniteMeasureOnCompacts lam] [ν.Regular]
    {ζ : ℝ → ℝ} (hζ : IsConcaveVanishing ζ) {C : Set X} (hC : IsCompact C)
    (hsupp : ν.support ⊆ C)
    {w₀ : X → ℝ} (hw₀ : ContinuousOn w₀ C) (hw₀_nn : ∀ x ∈ C, 0 ≤ w₀ x) :
    Integrable (fun x ↦ ζ ((ν.rnDeriv lam x).toReal) * w₀ x) lam :=
  ((integrable_indicator_iff hC.measurableSet).mpr
    (integrableOn_concave_rnDeriv_mul hζ hC hw₀ hw₀_nn)).congr
    (indicator_concave_rnDeriv_mul_ae_eq hζ hC hsupp w₀)

/-- Global integrability of the unweighted concave density functional when `ν.support ⊆ C` for a
compact set `C`. -/
theorem integrable_concave_rnDeriv_of_support_subset {lam ν : Measure X}
    [IsFiniteMeasureOnCompacts lam] [ν.Regular]
    {ζ : ℝ → ℝ} (hζ : IsConcaveVanishing ζ) {C : Set X} (hC : IsCompact C)
    (hsupp : ν.support ⊆ C) :
    Integrable (fun x ↦ ζ ((ν.rnDeriv lam x).toReal)) lam := by
  simpa only [mul_one] using integrable_concave_rnDeriv_mul_of_support_subset hζ hC hsupp
    (w₀ := fun _ ↦ (1 : ℝ)) continuousOn_const (fun _ _ ↦ zero_le_one)

end Integrability

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

private lemma isBoundedUnder_concave_setIntegral {lam : Measure X}
    [IsFiniteMeasureOnCompacts lam]
    {μ : ℕ → Measure X} [∀ k, SigmaFinite (μ k)] [∀ k, IsFiniteMeasureOnCompacts (μ k)]
    {ν : Measure X} [IsFiniteMeasureOnCompacts ν] [ν.OuterRegular]
    (hμ : VagueTendsto μ ν) {ζ : ℝ → ℝ} (hζ : IsConcaveVanishing ζ)
    {K : Set X} (hK : IsCompact K) {w : ℕ → X → ℝ} {w₀ : X → ℝ}
    (hw : ∀ k, Continuous (w k)) (hw_nn : ∀ k x, 0 ≤ w k x)
    (hw₀ : Continuous w₀) (hw₀_nn : ∀ x, 0 ≤ w₀ x) (h_unif : TendstoUniformlyOn w w₀ atTop K) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun k ↦ ∫ x in K, ζ (((μ k).rnDeriv lam x).toReal) * w k x ∂lam) := by
  obtain ⟨U₁, hU₁⟩ := (tendsto_setIntegral_of_tendstoUniformlyOn (lam := lam) hK.measurableSet
    hK.measure_lt_top.ne (fun k ↦ (hw k).continuousOn.integrableOn_compact hK)
    (hw₀.continuousOn.integrableOn_compact hK) h_unif).isBoundedUnder_le
  obtain ⟨U₂, hU₂⟩ := hμ.isBoundedUnder_setIntegral hK hw hw₀ hw₀_nn h_unif
  refine ⟨ζ 1 * U₁ + ζ 1 * U₂, eventually_map.mpr ?_⟩
  rw [eventually_map] at hU₁ hU₂
  filter_upwards [hU₁, hU₂] with k hk₁ hk₂
  have h1 := setIntegral_concave_rnDeriv_mul_le_linear (lam := lam) (ν := μ k) hζ hK subset_rfl
    hK.measurableSet (hw k) (hw_nn k) zero_lt_one
  rw [div_one] at h1
  have h2 := setIntegral_toReal_rnDeriv_mul_le (lam := lam) (μ := μ k) hK (hw k) (hw_nn k)
  have hζ1 : 0 ≤ ζ 1 := hζ.nonneg zero_le_one
  nlinarith

private lemma limsup_setIntegral_concave_piece_le {lam : Measure X}
    [SigmaFinite lam] [IsFiniteMeasureOnCompacts lam]
    {μ : ℕ → Measure X} [∀ k, SigmaFinite (μ k)] [∀ k, IsFiniteMeasureOnCompacts (μ k)]
    {ν : Measure X} [SigmaFinite ν] [IsFiniteMeasureOnCompacts ν] [ν.OuterRegular]
    (hμ : VagueTendsto μ ν) {ζ : ℝ → ℝ} (hζ : IsConcaveVanishing ζ)
    {K : Set X} (hK : IsCompact K) (hsing : (ν.singularPart lam) K = 0)
    {w : ℕ → X → ℝ} {w₀ : X → ℝ}
    (hw : ∀ k, Continuous (w k)) (hw_nn : ∀ k x, 0 ≤ w k x)
    (hw₀ : Continuous w₀) (hw₀_nn : ∀ x, 0 ≤ w₀ x)
    (h_unif : TendstoUniformlyOn w w₀ atTop K)
    {t : ℝ} (ht0 : 0 ≤ t) (hφ_le : ∀ x ∈ K, (ν.rnDeriv lam x).toReal ≤ t) :
    limsup (fun k ↦ ∫ x in K, ζ (((μ k).rnDeriv lam x).toReal) * w k x ∂lam) atTop ≤
      ζ t * ∫ x in K, w₀ x ∂lam := by
  let I : ℕ → ℝ := fun k ↦ ∫ x in K, ζ (((μ k).rnDeriv lam x).toReal) * w k x ∂lam
  let A : ℕ → ℝ := fun k ↦ ∫ x in K, ((μ k).rnDeriv lam x).toReal * w k x ∂lam
  let B : ℕ → ℝ := fun k ↦ ∫ x in K, w k x ∂lam
  let B₀ : ℝ := ∫ x in K, w₀ x ∂lam
  have hB_tend : Tendsto B atTop (𝓝 B₀) :=
    tendsto_setIntegral_of_tendstoUniformlyOn hK.measurableSet hK.measure_lt_top.ne
      (fun k ↦ (hw k).continuousOn.integrableOn_compact hK)
      (hw₀.continuousOn.integrableOn_compact hK) h_unif
  have hA_nn : ∀ k, 0 ≤ A k := fun k ↦
    setIntegral_nonneg hK.measurableSet fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (hw_nn k x)
  obtain ⟨hA_bdd, hA_ls⟩ :=
    limsup_setIntegral_rnDeriv_mul_le hμ hK hsing hw hw_nn hw₀ hw₀_nn h_unif hφ_le
  have hI_cobdd : IsCoboundedUnder (· ≤ ·) atTop I :=
    (isBoundedUnder_of ⟨0, fun k ↦ setIntegral_nonneg hK.measurableSet fun x _ ↦
      mul_nonneg (hζ.nonneg ENNReal.toReal_nonneg) (hw_nn k x)⟩).isCoboundedUnder_le
  rcases eq_or_lt_of_le (setIntegral_nonneg hK.measurableSet fun x _ ↦ hw₀_nn x : 0 ≤ B₀) with
      hB₀_eq | hB₀_pos
  · -- Step 1: When `B₀ = 0`, linear majorization at `t = 1` forces `limsup I ≤ 0`.
    have hA_zero : Tendsto A atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      rw [← hB₀_eq, mul_zero] at hA_ls
      obtain ⟨N, hN⟩ :=
        (eventually_lt_of_limsup_lt (hA_ls.trans_lt hε) hA_bdd).exists_forall_of_atTop
      exact ⟨N, fun k hk ↦ by rw [Real.dist_eq, sub_zero, abs_of_nonneg (hA_nn k)]; exact hN k hk⟩
    have hI_lin : ∀ k, I k ≤ ζ 1 * B k + ζ 1 * A k := fun k ↦ by
      have h1 := setIntegral_concave_rnDeriv_mul_le_linear (lam := lam) (ν := μ k) hζ hK
        subset_rfl hK.measurableSet (hw k) (hw_nn k) zero_lt_one
      rwa [div_one] at h1
    have hlin : Tendsto (fun k ↦ ζ 1 * B k + ζ 1 * A k) atTop (𝓝 0) := by
      have h := (hB_tend.const_mul (ζ 1)).add (hA_zero.const_mul (ζ 1))
      have h0 : ζ 1 * B₀ + ζ 1 * 0 = 0 := by
        calc ζ 1 * B₀ + ζ 1 * 0 = ζ 1 * 0 + ζ 1 * 0 := by dsimp only [B₀]; rw [← hB₀_eq]
          _ = 0 := by ring
      exact h0 ▸ h
    have hls0 : limsup I atTop ≤ 0 :=
      hlin.limsup_eq ▸
        limsup_le_limsup (Eventually.of_forall hI_lin) hI_cobdd hlin.isBoundedUnder_le
    rw [← hB₀_eq, mul_zero]; exact hls0
  · -- Step 2: When `B₀ > 0`, Jensen's inequality on `ρ_k = w_k dλ|_K` bounds `I k ≤ ζ r * B k`.
    have h_forall_gt : ∀ r > t, limsup I atTop ≤ ζ r * B₀ := fun r hr ↦ by
      have hI_ev : ∀ᶠ k in atTop, I k ≤ ζ r * B k := by
        filter_upwards [eventually_div_le_of_limsup_le hA_bdd hA_ls hB_tend hB₀_pos ht0 hr] with
            k ⟨hBk_pos, hdiv⟩
        let ρ : Measure X := (lam.restrict K).withDensity (fun x ↦ ENNReal.ofReal (w k x))
        obtain ⟨hρ_univ, hφ_int_ρ, hint_A⟩ :=
          weightedRestrict_rnDeriv_props (lam := lam) (μ := μ k) hK (hw k) (hw_nn k)
        have : IsFiniteMeasure ρ := ⟨by rw [hρ_univ]; exact ENNReal.ofReal_lt_top⟩
        have : NeZero ρ := ⟨fun h ↦ (ENNReal.ofReal_pos.mpr hBk_pos).ne' (by
          have : ρ univ = 0 := by rw [h]; simp
          exact hρ_univ.symm.trans this)⟩
        have hζφ_int_ρ : Integrable (ζ ∘ fun x ↦ ((μ k).rnDeriv lam x).toReal) ρ := by
          rw [integrable_withDensity_iff_integrable_smul₀' (μ := lam.restrict K)
            (hw k).measurable.ennreal_ofReal.aemeasurable
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
          exact (funext fun x ↦ by
            rw [ENNReal.toReal_ofReal (hw_nn k x), smul_eq_mul, mul_comm]; rfl :
            (fun x ↦ (ENNReal.ofReal (w k x)).toReal •
              (ζ ∘ fun x ↦ ((μ k).rnDeriv lam x).toReal) x) =
              fun x ↦ ζ (((μ k).rnDeriv lam x).toReal) * w k x) ▸
            integrableOn_concave_rnDeriv_mul hζ hK (hw k).continuousOn fun x _ ↦ hw_nn k x
        have hint_I : ∫ x, ζ (((μ k).rnDeriv lam x).toReal) ∂ρ = I k := by
          rw [integral_withDensity_eq_integral_toReal_smul (hw k).measurable.ennreal_ofReal
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
          exact setIntegral_congr_fun hK.measurableSet fun x _ ↦ by
            rw [ENNReal.toReal_ofReal (hw_nn k x), smul_eq_mul, mul_comm]
        have hj := hζ.concaveOn.le_map_average hζ.continuousOn isClosed_Ici
          (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg) hφ_int_ρ hζφ_int_ρ
        rw [average_eq, average_eq, Measure.real_def, hρ_univ, ENNReal.toReal_ofReal hBk_pos.le,
          hint_A, hint_I, smul_eq_mul, smul_eq_mul] at hj
        have hI_le : I k ≤ ζ (A k / B k) * B k := by
          have h1 := mul_le_mul_of_nonneg_right hj hBk_pos.le
          rw [mul_assoc, mul_comm (I k), ← mul_assoc, inv_mul_cancel₀ hBk_pos.ne', one_mul,
            inv_mul_eq_div] at h1
          exact h1
        exact hI_le.trans (mul_le_mul_of_nonneg_right
          (hζ.monotoneOn (div_nonneg (hA_nn k) hBk_pos.le) (ht0.trans hr.le) hdiv) hBk_pos.le)
      have hrhs := hB_tend.const_mul (ζ r)
      exact hrhs.limsup_eq ▸ limsup_le_limsup hI_ev hI_cobdd hrhs.isBoundedUnder_le
    exact ge_of_tendsto
      (((hζ.continuousOn t ht0).tendsto.mono_left
        (nhdsWithin_mono t (Ioi_subset_Ici ht0))).mul_const B₀)
      (eventually_nhdsWithin_of_forall fun r hr ↦ h_forall_gt r hr)

private lemma limsup_setIntegral_concave_lusin_le {lam : Measure X}
    [SigmaFinite lam] [IsFiniteMeasureOnCompacts lam]
    {μ : ℕ → Measure X} [∀ k, SigmaFinite (μ k)] [∀ k, IsFiniteMeasureOnCompacts (μ k)]
    {ν : Measure X} [SigmaFinite ν] [IsFiniteMeasureOnCompacts ν] [ν.OuterRegular]
    (hμ : VagueTendsto μ ν) {ζ : ℝ → ℝ} (hζ : IsConcaveVanishing ζ)
    {K : Set X} (hK : IsCompact K) (hsing : (ν.singularPart lam) K = 0)
    (hφ_cont : ContinuousOn (fun x ↦ (ν.rnDeriv lam x).toReal) K)
    {w : ℕ → X → ℝ} {w₀ : X → ℝ}
    (hw : ∀ k, Continuous (w k)) (hw_nn : ∀ k x, 0 ≤ w k x)
    (hw₀ : Continuous w₀) (hw₀_nn : ∀ x, 0 ≤ w₀ x)
    (h_unif : TendstoUniformlyOn w w₀ atTop K) :
    limsup (fun k ↦ ∫ x in K, ζ (((μ k).rnDeriv lam x).toReal) * w k x ∂lam) atTop ≤
      ∫ x in K, ζ ((ν.rnDeriv lam x).toReal) * w₀ x ∂lam := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  let φ : X → ℝ := fun x ↦ (ν.rnDeriv lam x).toReal
  obtain ⟨x_max, _, hmax⟩ := hK.exists_isMaxOn hKne hφ_cont
  let b : ℝ := max (φ x_max) 1
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hB₀_nn : 0 ≤ ∫ x in K, w₀ x ∂lam := setIntegral_nonneg hK.measurableSet fun x _ ↦ hw₀_nn x
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let η : ℝ := ε / ((∫ x in K, w₀ x ∂lam) + 1)
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (hζ.continuousOn.mono Icc_subset_Ici_self))
    η (by positivity)
  have hres := compact_bisection_induction (lam := lam) hK
    (ν.measurable_rnDeriv lam).ennreal_toReal hφ_cont hb_pos.le hδ
    (fun x hx ↦ ⟨ENNReal.toReal_nonneg, (hmax hx).trans (le_max_left _ _)⟩)
    (P := fun L _ _ ↦ limsup (fun k ↦ ∫ x in L, ζ (((μ k).rnDeriv lam x).toReal) * w k x ∂lam)
      atTop ≤ (∫ x in L, ζ (φ x) * w₀ x ∂lam) + η * ∫ x in L, w₀ x ∂lam)
    (fun L u v hLK hL hu0 huv hvb hdist hrange ↦ by
      have hζd := hδ_uc v ⟨hu0.trans huv, hvb⟩ u ⟨hu0, huv.trans hvb⟩
        (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr huv)]; exact hdist)
      rw [Real.dist_eq] at hζd
      have hpiece := limsup_setIntegral_concave_piece_le hμ hζ hL (measure_mono_null hLK hsing)
        hw hw_nn hw₀ hw₀_nn (h_unif.mono hLK) (hu0.trans huv) fun x hx ↦ (hrange x hx).2
      have hlower : ζ u * ∫ x in L, w₀ x ∂lam ≤ ∫ x in L, ζ (φ x) * w₀ x ∂lam := by
        rw [← integral_const_mul]
        exact setIntegral_mono_on ((hw₀.continuousOn.integrableOn_compact hL).const_mul _)
          (integrableOn_concave_rnDeriv_mul hζ hL hw₀.continuousOn fun x _ ↦ hw₀_nn x)
          hL.measurableSet fun x hx ↦ mul_le_mul_of_nonneg_right
            (hζ.monotoneOn hu0 ENNReal.toReal_nonneg (hrange x hx).1) (hw₀_nn x)
      have hL_nn : 0 ≤ ∫ x in L, w₀ x ∂lam := setIntegral_nonneg hL.measurableSet fun x _ ↦ hw₀_nn x
      nlinarith [(abs_lt.mp hζd).2])
    (fun L₁ L₂ _ _ _ hL₁K hL₂K hL₁ hL₂ hae h1 h2 ↦ by
      have hsplit_k : (fun k ↦ ∫ x in L₁ ∪ L₂, ζ (((μ k).rnDeriv lam x).toReal) * w k x ∂lam) =
          (fun k ↦ ∫ x in L₁, ζ (((μ k).rnDeriv lam x).toReal) * w k x ∂lam) +
            (fun k ↦ ∫ x in L₂, ζ (((μ k).rnDeriv lam x).toReal) * w k x ∂lam) :=
        funext fun k ↦ setIntegral_union₀ hae hL₂.measurableSet.nullMeasurableSet
          (integrableOn_concave_rnDeriv_mul hζ hL₁ (hw k).continuousOn fun x _ ↦ hw_nn k x)
          (integrableOn_concave_rnDeriv_mul hζ hL₂ (hw k).continuousOn fun x _ ↦ hw_nn k x)
      have hsplit_ν : ∫ x in L₁ ∪ L₂, ζ (φ x) * w₀ x ∂lam =
          (∫ x in L₁, ζ (φ x) * w₀ x ∂lam) + ∫ x in L₂, ζ (φ x) * w₀ x ∂lam :=
        setIntegral_union₀ hae hL₂.measurableSet.nullMeasurableSet
          (integrableOn_concave_rnDeriv_mul (lam := lam) (ν := ν) hζ hL₁ hw₀.continuousOn
            fun x _ ↦ hw₀_nn x)
          (integrableOn_concave_rnDeriv_mul (lam := lam) (ν := ν) hζ hL₂ hw₀.continuousOn
            fun x _ ↦ hw₀_nn x)
      have hsplit_w : ∫ x in L₁ ∪ L₂, w₀ x ∂lam =
          (∫ x in L₁, w₀ x ∂lam) + ∫ x in L₂, w₀ x ∂lam :=
        setIntegral_union₀ hae hL₂.measurableSet.nullMeasurableSet
          (hw₀.continuousOn.integrableOn_compact hL₁) (hw₀.continuousOn.integrableOn_compact hL₂)
      have hadd := limsup_add_le
        (isBoundedUnder_of ⟨0, fun k ↦ setIntegral_nonneg hL₁.measurableSet fun x _ ↦
          mul_nonneg (hζ.nonneg ENNReal.toReal_nonneg) (hw_nn k x)⟩)
        (isBoundedUnder_concave_setIntegral (lam := lam) hμ hζ hL₁ hw hw_nn hw₀ hw₀_nn
          (h_unif.mono hL₁K))
        (isBoundedUnder_of ⟨0, fun k ↦ setIntegral_nonneg hL₂.measurableSet fun x _ ↦
          mul_nonneg (hζ.nonneg ENNReal.toReal_nonneg) (hw_nn k x)⟩).isCoboundedUnder_le
        (isBoundedUnder_concave_setIntegral (lam := lam) hμ hζ hL₂ hw hw_nn hw₀ hw₀_nn
          (h_unif.mono hL₂K))
      rw [hsplit_k]
      have hstep := hadd.trans (add_le_add h1 h2)
      rw [hsplit_ν, hsplit_w]; linarith [hstep])
  have hη_le : η * ∫ x in K, w₀ x ∂lam ≤ ε := by
    dsimp only [η]; rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- **Compact-set upper semicontinuity** of weighted concave Radon–Nikodym density functionals
under vague convergence of σ-finite Radon measures. -/
theorem limsup_setIntegral_concave_rnDeriv_mul_le {lam : Measure X}
    [SigmaFinite lam] [lam.Regular]
    {μ : ℕ → Measure X} [∀ k, SigmaFinite (μ k)] [∀ k, (μ k).Regular]
    {ν : Measure X} [SigmaFinite ν] [ν.Regular]
    (hμ : VagueTendsto μ ν) {ζ : ℝ → ℝ} (hζ : IsConcaveVanishing ζ)
    {C : Set X} (hC : IsCompact C)
    {w : ℕ → X → ℝ} {w₀ : X → ℝ}
    (hw : ∀ k, Continuous (w k)) (hw_nn : ∀ k x, 0 ≤ w k x)
    (hw₀ : Continuous w₀) (hw₀_nn : ∀ x, 0 ≤ w₀ x)
    (h_unif : TendstoUniformlyOn w w₀ atTop C) :
    limsup (fun k ↦ ∫ x in C, ζ (((μ k).rnDeriv lam x).toReal) * w k x ∂lam) atTop ≤
      ∫ x in C, ζ ((ν.rnDeriv lam x).toReal) * w₀ x ∂lam := by
  obtain ⟨s, hsm, hsing_s, hlam_sc⟩ := ν.mutuallySingular_singularPart lam
  obtain ⟨M, hM0, hM⟩ :=
    exists_nonneg_upper_bound_on_compact hC hw₀.continuousOn fun x _ ↦ hw₀_nn x
  have hμ_ls := hμ.limsup_setIntegral_le hC hw hw_nn hw₀ hw₀_nn h_unif
  have hμ_ge : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ ∫ x in C, w k x ∂μ k) :=
    isBoundedUnder_of ⟨0, fun k ↦ setIntegral_nonneg hC.measurableSet fun x _ ↦ hw_nn k x⟩
  have hμ_bdd := hμ.isBoundedUnder_setIntegral hC hw hw₀ hw₀_nn h_unif
  have h_step_t : ∀ t > 0,
      limsup (fun k ↦ ∫ x in C, ζ (((μ k).rnDeriv lam x).toReal) * w k x ∂lam) atTop ≤
        (∫ x in C, ζ ((ν.rnDeriv lam x).toReal) * w₀ x ∂lam) + (ζ t / t) * ∫ x in C, w₀ x ∂ν := by
    intro t ht
    have hq_nn : 0 ≤ ζ t / t := div_nonneg (hζ.nonneg ht.le) ht.le
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := ε / (ζ t * M + 1)
    have hδ : 0 < δ := by have := hζ.nonneg ht.le; positivity
    -- Step 1: Extract a compact Lusin subset `K ⊆ C \ sᶜ` and apply the Lusin bound on `K`.
    obtain ⟨K, hKsub, hKcomp, hKlam, hKcont⟩ := exists_isCompact_lusin_subset hC hsm.compl hlam_sc
      (ν.measurable_rnDeriv lam).ennreal_toReal (ENNReal.ofReal_pos.mpr hδ).ne'
    have hKC : K ⊆ C := hKsub.trans sdiff_subset
    have hsing_K : (ν.singularPart lam) K = 0 :=
      measure_mono_null (fun x hx ↦ by simpa using (hKsub hx).2) hsing_s
    have h_lusin := limsup_setIntegral_concave_lusin_le hμ hζ hKcomp hsing_K hKcont
      hw hw_nn hw₀ hw₀_nn (h_unif.mono hKC)
    -- Step 2: Split `C = K ∪ (C \ K)` and majorize the remainder via `ζ(s) ≤ ζ(t) + (ζ(t)/t) s`.
    have h_split : ∀ k, ∫ x in C, ζ (((μ k).rnDeriv lam x).toReal) * w k x ∂lam ≤
        (∫ x in K, ζ (((μ k).rnDeriv lam x).toReal) * w k x ∂lam) +
          (ζ t * ∫ x in C \ K, w k x ∂lam + (ζ t / t) * ∫ x in C, w k x ∂μ k) := fun k ↦ by
      have hintC := integrableOn_concave_rnDeriv_mul (lam := lam) (ν := μ k) hζ hC
        (hw k).continuousOn fun x _ ↦ hw_nn k x
      have h_eq : ∫ x in C, ζ (((μ k).rnDeriv lam x).toReal) * w k x ∂lam =
          (∫ x in K, ζ (((μ k).rnDeriv lam x).toReal) * w k x ∂lam) +
            ∫ x in C \ K, ζ (((μ k).rnDeriv lam x).toReal) * w k x ∂lam := by
        conv_lhs => rw [← union_sdiff_cancel hKC]
        exact setIntegral_union disjoint_sdiff_self_right
          (hC.measurableSet.diff hKcomp.measurableSet) (hintC.mono_set hKC)
          (hintC.mono_set sdiff_subset)
      rw [h_eq]; gcongr
      have h1 := setIntegral_concave_rnDeriv_mul_le_linear (lam := lam) (ν := μ k) hζ hC
        sdiff_subset (hC.measurableSet.diff hKcomp.measurableSet) (hw k) (hw_nn k) ht
      have h2 : ∫ x in C \ K, ((μ k).rnDeriv lam x).toReal * w k x ∂lam ≤
          ∫ x in C, ((μ k).rnDeriv lam x).toReal * w k x ∂lam :=
        setIntegral_mono_set
          (integrableOn_toReal_rnDeriv_mul (lam := lam) (μ := μ k) hC (hw k).continuousOn
            fun x _ ↦ hw_nn k x)
          (ae_of_all _ fun x ↦ mul_nonneg ENNReal.toReal_nonneg (hw_nn k x))
          (Eventually.of_forall sdiff_subset)
      have h3 := setIntegral_toReal_rnDeriv_mul_le (lam := lam) (μ := μ k) hC (hw k) (hw_nn k)
      nlinarith
    have hCK_fin : lam (C \ K) ≠ ⊤ :=
      ne_top_of_le_ne_top hC.measure_lt_top.ne (measure_mono sdiff_subset)
    have h_rem_tend : Tendsto (fun k ↦ ζ t * ∫ x in C \ K, w k x ∂lam) atTop
        (𝓝 (ζ t * ∫ x in C \ K, w₀ x ∂lam)) :=
      (tendsto_setIntegral_of_tendstoUniformlyOn
        (hC.measurableSet.diff hKcomp.measurableSet) hCK_fin
        (fun k ↦ ((hw k).continuousOn.integrableOn_compact hC).mono_set sdiff_subset)
        ((hw₀.continuousOn.integrableOn_compact hC).mono_set sdiff_subset)
        (h_unif.mono sdiff_subset)).const_mul (ζ t)
    have h_rem_le : ζ t * ∫ x in C \ K, w₀ x ∂lam ≤ ε := by
      have h1 : ∫ x in C \ K, w₀ x ∂lam ≤ lam.real (C \ K) * M :=
        (setIntegral_mono_on ((hw₀.continuousOn.integrableOn_compact hC).mono_set sdiff_subset)
          (integrableOn_const hCK_fin) (hC.measurableSet.diff hKcomp.measurableSet)
          fun x hx ↦ hM x hx.1).trans_eq (by rw [setIntegral_const, smul_eq_mul])
      have h2 : lam.real (C \ K) ≤ δ := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hKlam.le
        rwa [ENNReal.toReal_ofReal hδ.le] at this
      have hζt_nn : 0 ≤ ζ t := hζ.nonneg ht.le
      have h3 : (ζ t * M) * δ ≤ ε := by
        dsimp only [δ]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg hζt_nn hM0]
      nlinarith [mul_le_mul_of_nonneg_left h1 hζt_nn, mul_nonneg hζt_nn hM0]
    -- Step 3: Pass to `limsup` and combine the `K` and `C \ K` bounds.
    have hK_nn : IsBoundedUnder (· ≥ ·) atTop
        (fun k ↦ ∫ x in K, ζ (((μ k).rnDeriv lam x).toReal) * w k x ∂lam) :=
      isBoundedUnder_of ⟨0, fun k ↦ setIntegral_nonneg hKcomp.measurableSet fun x _ ↦
        mul_nonneg (hζ.nonneg ENNReal.toReal_nonneg) (hw_nn k x)⟩
    have hK_bdd := isBoundedUnder_concave_setIntegral (lam := lam) hμ hζ hKcomp hw hw_nn hw₀ hw₀_nn
      (h_unif.mono hKC)
    have hqμ_bdd : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ (ζ t / t) * ∫ x in C, w k x ∂μ k) := by
      obtain ⟨U, hU⟩ := hμ_bdd
      exact ⟨(ζ t / t) * U,
        (eventually_map.mp hU).mono fun _ hk ↦ mul_le_mul_of_nonneg_left hk hq_nn⟩
    have hqμ_nn : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ (ζ t / t) * ∫ x in C, w k x ∂μ k) :=
      isBoundedUnder_of ⟨0, fun k ↦ mul_nonneg hq_nn
        (setIntegral_nonneg hC.measurableSet fun x _ ↦ hw_nn k x)⟩
    have htail_le : limsup ((fun k ↦ ζ t * ∫ x in C \ K, w k x ∂lam) +
        (fun k ↦ (ζ t / t) * ∫ x in C, w k x ∂μ k)) atTop ≤ ε + (ζ t / t) * ∫ x in C, w₀ x ∂ν := by
      have h1 := limsup_add_le h_rem_tend.isBoundedUnder_ge h_rem_tend.isBoundedUnder_le
        hqμ_nn.isCoboundedUnder_le hqμ_bdd
      rw [h_rem_tend.limsup_eq] at h1
      have h2 := (limsup_const_mul_le_of_nonneg hq_nn hμ_ge hμ_bdd).trans
        (mul_le_mul_of_nonneg_left hμ_ls hq_nn)
      linarith
    have htail_cobdd : IsCoboundedUnder (· ≤ ·) atTop
        ((fun k ↦ ζ t * ∫ x in C \ K, w k x ∂lam) + fun k ↦ (ζ t / t) * ∫ x in C, w k x ∂μ k) :=
      (isBoundedUnder_of ⟨0, fun k ↦ add_nonneg
        (mul_nonneg (hζ.nonneg ht.le)
          (setIntegral_nonneg (hC.measurableSet.diff hKcomp.measurableSet) fun x _ ↦ hw_nn k x))
        (mul_nonneg hq_nn (setIntegral_nonneg hC.measurableSet fun x _ ↦ hw_nn k x))⟩)
        |>.isCoboundedUnder_le
    have hC_cobdd : IsCoboundedUnder (· ≤ ·) atTop
        (fun k ↦ ∫ x in C, ζ (((μ k).rnDeriv lam x).toReal) * w k x ∂lam) :=
      (isBoundedUnder_of ⟨0, fun k ↦ setIntegral_nonneg hC.measurableSet fun x _ ↦
        mul_nonneg (hζ.nonneg ENNReal.toReal_nonneg) (hw_nn k x)⟩).isCoboundedUnder_le
    have hK_le_C : ∫ x in K, ζ ((ν.rnDeriv lam x).toReal) * w₀ x ∂lam ≤
        ∫ x in C, ζ ((ν.rnDeriv lam x).toReal) * w₀ x ∂lam :=
      setIntegral_mono_set (integrableOn_concave_rnDeriv_mul (lam := lam) (ν := ν) hζ hC
          hw₀.continuousOn fun x _ ↦ hw₀_nn x)
        (ae_of_all _ fun x ↦ mul_nonneg (hζ.nonneg ENNReal.toReal_nonneg) (hw₀_nn x))
        (Eventually.of_forall hKC)
    have htail_bdd := isBoundedUnder_le_add h_rem_tend.isBoundedUnder_le hqμ_bdd
    have hmain : limsup (fun k ↦ ∫ x in C, ζ (((μ k).rnDeriv lam x).toReal) * w k x ∂lam) atTop ≤
        limsup (fun k ↦ ∫ x in K, ζ (((μ k).rnDeriv lam x).toReal) * w k x ∂lam) atTop +
          limsup ((fun k ↦ ζ t * ∫ x in C \ K, w k x ∂lam) +
            fun k ↦ (ζ t / t) * ∫ x in C, w k x ∂μ k) atTop :=
      (limsup_le_limsup (Eventually.of_forall h_split) hC_cobdd
        (isBoundedUnder_le_add hK_bdd htail_bdd)).trans
        (limsup_add_le hK_nn hK_bdd htail_cobdd htail_bdd)
    linarith
  exact ge_of_tendsto
    (by simpa using tendsto_const_nhds.add (hζ.tendsto_div_atTop.mul_const (∫ x in C, w₀ x ∂ν)))
    ((eventually_gt_atTop (0 : ℝ)).mono h_step_t)

/-- **Global weighted upper semicontinuity** of concave Radon–Nikodym density functionals for
vaguely convergent σ-finite Radon measures whose supports lie inside a fixed compact set `C`. -/
theorem limsup_integral_concave_rnDeriv_mul_le {lam : Measure X}
    [SigmaFinite lam] [lam.Regular]
    {μ : ℕ → Measure X} [∀ k, SigmaFinite (μ k)] [∀ k, (μ k).Regular]
    {ν : Measure X} [SigmaFinite ν] [ν.Regular]
    (hμ : VagueTendsto μ ν) {ζ : ℝ → ℝ} (hζ : IsConcaveVanishing ζ)
    {C : Set X} (hC : IsCompact C)
    (hsupp_μ : ∀ k, (μ k).support ⊆ C) (hsupp_ν : ν.support ⊆ C)
    {w : ℕ → X → ℝ} {w₀ : X → ℝ}
    (hw : ∀ k, Continuous (w k)) (hw_nn : ∀ k x, 0 ≤ w k x)
    (hw₀ : Continuous w₀) (hw₀_nn : ∀ x, 0 ≤ w₀ x)
    (h_unif : TendstoUniformlyOn w w₀ atTop C) :
    limsup (fun k ↦ ∫ x, ζ (((μ k).rnDeriv lam x).toReal) * w k x ∂lam) atTop ≤
      ∫ x, ζ ((ν.rnDeriv lam x).toReal) * w₀ x ∂lam := by
  have h_eq_ν : ∫ x, ζ ((ν.rnDeriv lam x).toReal) * w₀ x ∂lam =
      ∫ x in C, ζ ((ν.rnDeriv lam x).toReal) * w₀ x ∂lam := by
    rw [← integral_indicator hC.measurableSet]
    exact integral_congr_ae (indicator_concave_rnDeriv_mul_ae_eq hζ hC hsupp_ν w₀).symm
  have h_eq_μ : ∀ k, ∫ x, ζ (((μ k).rnDeriv lam x).toReal) * w k x ∂lam =
      ∫ x in C, ζ (((μ k).rnDeriv lam x).toReal) * w k x ∂lam := fun k ↦ by
    rw [← integral_indicator hC.measurableSet]
    exact integral_congr_ae (indicator_concave_rnDeriv_mul_ae_eq hζ hC (hsupp_μ k) (w k)).symm
  simp_rw [h_eq_μ, h_eq_ν]
  exact limsup_setIntegral_concave_rnDeriv_mul_le hμ hζ hC hw hw_nn hw₀ hw₀_nn h_unif

/-- **Global unweighted upper semicontinuity** of concave Radon–Nikodym density functionals for
vaguely convergent σ-finite Radon measures whose supports lie inside a fixed compact set `C`. -/
theorem limsup_integral_concave_rnDeriv_le {lam : Measure X}
    [SigmaFinite lam] [lam.Regular]
    {μ : ℕ → Measure X} [∀ k, SigmaFinite (μ k)] [∀ k, (μ k).Regular]
    {ν : Measure X} [SigmaFinite ν] [ν.Regular]
    (hμ : VagueTendsto μ ν) {ζ : ℝ → ℝ} (hζ : IsConcaveVanishing ζ)
    {C : Set X} (hC : IsCompact C)
    (hsupp_μ : ∀ k, (μ k).support ⊆ C) (hsupp_ν : ν.support ⊆ C) :
    limsup (fun k ↦ ∫ x, ζ (((μ k).rnDeriv lam x).toReal) ∂lam) atTop ≤
      ∫ x, ζ ((ν.rnDeriv lam x).toReal) ∂lam := by
  simpa only [mul_one] using
    limsup_integral_concave_rnDeriv_mul_le hμ hζ hC hsupp_μ hsupp_ν
      (w := fun _ _ ↦ (1 : ℝ)) (w₀ := fun _ ↦ (1 : ℝ))
      (fun _ ↦ continuous_const) (fun _ _ ↦ zero_le_one)
      continuous_const (fun _ ↦ zero_le_one)
      (Metric.tendstoUniformlyOn_iff.mpr fun _ hε ↦ Eventually.of_forall fun _ _ _ ↦ by simpa)

end UpperSemicontinuity

/-! ### 5. Lower semicontinuity theorems -/

section LowerSemicontinuity

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

private lemma setLIntegral_convex_piece_le_liminf {lam : Measure X}
    [SigmaFinite lam] [IsFiniteMeasureOnCompacts lam]
    {μ : ℕ → Measure X} [∀ k, SigmaFinite (μ k)] [∀ k, IsFiniteMeasureOnCompacts (μ k)]
    {ν : Measure X} [SigmaFinite ν] [IsFiniteMeasureOnCompacts ν] [ν.OuterRegular]
    (hμ : VagueTendsto μ ν) {ζ : ℝ → ℝ≥0∞} (hζ : IsConvexDecreasingVanishing ζ)
    {K : Set X} (hK : IsCompact K) (hsing : (ν.singularPart lam) K = 0)
    {w : ℕ → X → ℝ} {w₀ : X → ℝ}
    (hw : ∀ k, Continuous (w k)) (hw_nn : ∀ k x, 0 ≤ w k x)
    (hw₀ : Continuous w₀) (hw₀_nn : ∀ x, 0 ≤ w₀ x)
    (h_unif : TendstoUniformlyOn w w₀ atTop K)
    {t : ℝ} (ht0 : 0 ≤ t) (hφ_le : ∀ x ∈ K, (ν.rnDeriv lam x).toReal ≤ t) :
    ζ t * ENNReal.ofReal (∫ x in K, w₀ x ∂lam) ≤
      liminf (fun k ↦ ∫⁻ x in K, ζ (((μ k).rnDeriv lam x).toReal) *
        ENNReal.ofReal (w k x) ∂lam) atTop := by
  let L : ℕ → ℝ≥0∞ := fun k ↦
    ∫⁻ x in K, ζ (((μ k).rnDeriv lam x).toReal) * ENNReal.ofReal (w k x) ∂lam
  let A : ℕ → ℝ := fun k ↦ ∫ x in K, ((μ k).rnDeriv lam x).toReal * w k x ∂lam
  let B : ℕ → ℝ := fun k ↦ ∫ x in K, w k x ∂lam
  let B₀ : ℝ := ∫ x in K, w₀ x ∂lam
  rcases eq_or_lt_of_le (setIntegral_nonneg hK.measurableSet fun x _ ↦ hw₀_nn x : 0 ≤ B₀) with
      hB₀_eq | hB₀_pos
  · have hzero : ζ t * ENNReal.ofReal B₀ = 0 := by
      dsimp only [B₀]; rw [← hB₀_eq, ENNReal.ofReal_zero, mul_zero]
    rw [hzero]; exact bot_le
  have hB_tend : Tendsto B atTop (𝓝 B₀) :=
    tendsto_setIntegral_of_tendstoUniformlyOn hK.measurableSet hK.measure_lt_top.ne
      (fun k ↦ (hw k).continuousOn.integrableOn_compact hK)
      (hw₀.continuousOn.integrableOn_compact hK) h_unif
  have hA_nn : ∀ k, 0 ≤ A k := fun k ↦
    setIntegral_nonneg hK.measurableSet fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (hw_nn k x)
  obtain ⟨hA_bdd, hA_ls⟩ :=
    limsup_setIntegral_rnDeriv_mul_le hμ hK hsing hw hw_nn hw₀ hw₀_nn h_unif hφ_le
  have h_forall_gt : ∀ r > t, ζ r * ENNReal.ofReal B₀ ≤ liminf L atTop := fun r hr ↦ by
    have hL_ev : ∀ᶠ k in atTop, ζ r * ENNReal.ofReal (B k) ≤ L k := by
      filter_upwards [eventually_div_le_of_limsup_le hA_bdd hA_ls hB_tend hB₀_pos ht0 hr] with
          k ⟨hBk_pos, hdiv⟩
      let ρ : Measure X := (lam.restrict K).withDensity (fun x ↦ ENNReal.ofReal (w k x))
      obtain ⟨hρ_univ, hφ_int_ρ, hint_A⟩ :=
        weightedRestrict_rnDeriv_props (lam := lam) (μ := μ k) hK (hw k) (hw_nn k)
      have : IsFiniteMeasure ρ := ⟨by rw [hρ_univ]; exact ENNReal.ofReal_lt_top⟩
      have hρ_ne0 : ρ univ ≠ 0 := by rw [hρ_univ]; exact (ENNReal.ofReal_pos.mpr hBk_pos).ne'
      have hφ_lint : ∫⁻ x, ENNReal.ofReal (((μ k).rnDeriv lam x).toReal) ∂ρ ≠ ⊤ :=
        (lintegral_ofReal_ne_top_iff_integrable
          ((μ k).measurable_rnDeriv lam).ennreal_toReal.aestronglyMeasurable
          (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)).mpr hφ_int_ρ
      have hlint_L : ∫⁻ x, ζ (((μ k).rnDeriv lam x).toReal) ∂ρ = L k := by
        rw [lintegral_withDensity_eq_lintegral_mul (lam.restrict K)
          (hw k).measurable.ennreal_ofReal (hζ.measurable_comp
            ((μ k).measurable_rnDeriv lam).ennreal_toReal fun _ ↦ ENNReal.toReal_nonneg)]
        exact lintegral_congr fun x ↦ by simp only [Pi.mul_apply, mul_comm]
      have hj := hζ.apply_average_mul_le_lintegral hρ_ne0
        ((μ k).measurable_rnDeriv lam).ennreal_toReal.aemeasurable
        (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg) hφ_lint
      rw [hint_A, Measure.real_def, hρ_univ, ENNReal.toReal_ofReal hBk_pos.le, hlint_L] at hj
      exact (mul_le_mul_left (hζ.antitoneOn (mem_Ici.mpr (div_nonneg (hA_nn k) hBk_pos.le))
        (mem_Ici.mpr (ht0.trans hr.le)) hdiv) _).trans hj
    have hlhs := ENNReal.Tendsto.const_mul ((ENNReal.continuous_ofReal.tendsto B₀).comp hB_tend)
      (Or.inr (hζ.ne_top (lt_of_le_of_lt ht0 hr)))
    exact hlhs.liminf_eq.symm ▸ liminf_le_liminf hL_ev
  exact le_of_tendsto (ENNReal.Tendsto.mul_const
    ((hζ.continuousOn_Ici t ht0).tendsto.mono_left (nhdsWithin_mono t (Ioi_subset_Ici ht0)))
    (Or.inr ENNReal.ofReal_ne_top)) (eventually_nhdsWithin_of_forall h_forall_gt)

private lemma setLIntegral_convex_pos_lusin_le_liminf {lam : Measure X}
    [SigmaFinite lam] [IsFiniteMeasureOnCompacts lam]
    {μ : ℕ → Measure X} [∀ k, SigmaFinite (μ k)] [∀ k, IsFiniteMeasureOnCompacts (μ k)]
    {ν : Measure X} [SigmaFinite ν] [IsFiniteMeasureOnCompacts ν] [ν.OuterRegular]
    (hμ : VagueTendsto μ ν) {ζ : ℝ → ℝ≥0∞} (hζ : IsConvexDecreasingVanishing ζ)
    {K : Set X} (hK : IsCompact K) (hsing : (ν.singularPart lam) K = 0)
    (hφ_cont : ContinuousOn (fun x ↦ (ν.rnDeriv lam x).toReal) K)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hφ_ge : ∀ x ∈ K, δ₀ ≤ (ν.rnDeriv lam x).toReal)
    {w : ℕ → X → ℝ} {w₀ : X → ℝ}
    (hw : ∀ k, Continuous (w k)) (hw_nn : ∀ k x, 0 ≤ w k x)
    (hw₀ : Continuous w₀) (hw₀_nn : ∀ x, 0 ≤ w₀ x)
    (h_unif : TendstoUniformlyOn w w₀ atTop K) :
    ∫⁻ x in K, ζ ((ν.rnDeriv lam x).toReal) * ENNReal.ofReal (w₀ x) ∂lam ≤
      liminf (fun k ↦ ∫⁻ x in K, ζ (((μ k).rnDeriv lam x).toReal) *
        ENNReal.ofReal (w k x) ∂lam) atTop := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  let φ : X → ℝ := fun x ↦ (ν.rnDeriv lam x).toReal
  obtain ⟨x_max, _, hmax⟩ := hK.exists_isMaxOn hKne hφ_cont
  let b : ℝ := max (φ x_max) (δ₀ + 1)
  have hδb : δ₀ < b := lt_of_lt_of_le (lt_add_one δ₀) (le_max_right _ _)
  let B₀ : ℝ := ∫ x in K, w₀ x ∂lam
  have hB₀_nn : 0 ≤ B₀ := setIntegral_nonneg hK.measurableSet fun x _ ↦ hw₀_nn x
  have h_forall_eps : ∀ ε : ℝ, 0 < ε →
      ∫⁻ x in K, ζ (φ x) * ENNReal.ofReal (w₀ x) ∂lam ≤
        liminf (fun k ↦ ∫⁻ x in K, ζ (((μ k).rnDeriv lam x).toReal) *
          ENNReal.ofReal (w k x) ∂lam) atTop + ENNReal.ofReal ε := fun ε hε ↦ by
    let η : ℝ := ε / (B₀ + 1); have hη : 0 < η := by positivity
    have hcont_Ioi : ContinuousOn (fun t ↦ (ζ t).toReal) (Ioi 0) := by
      simpa [isOpen_Ioi.interior_eq] using hζ.convexOn_toReal.continuousOn_interior
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous
        (hcont_Ioi.mono fun _ hx ↦ lt_of_lt_of_le hδ₀ hx.1)) η hη
    have hres := compact_bisection_induction (lam := lam) hK
      (ν.measurable_rnDeriv lam).ennreal_toReal hφ_cont hδb.le hδ
      (fun x hx ↦ ⟨hφ_ge x hx, (hmax hx).trans (le_max_left _ _)⟩)
      (P := fun L _ _ ↦ ∫⁻ x in L, ζ (φ x) * ENNReal.ofReal (w₀ x) ∂lam ≤
        liminf (fun k ↦ ∫⁻ x in L, ζ (((μ k).rnDeriv lam x).toReal) *
          ENNReal.ofReal (w k x) ∂lam) atTop +
          ENNReal.ofReal η * ENNReal.ofReal (∫ x in L, w₀ x ∂lam))
      (fun L u v hLK hL hu hv hvb hdist hrange ↦ by
        have hu_pos : 0 < u := lt_of_lt_of_le hδ₀ hu
        have hv_pos : 0 < v := lt_of_lt_of_le hu_pos hv
        have hζd := hδ_uc u ⟨hu, hv.trans hvb⟩ v ⟨hu.trans hv, hvb⟩
          (by rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hv)]; exact hdist)
        rw [Real.dist_eq] at hζd
        have hof := ENNReal.ofReal_le_ofReal (show (ζ u).toReal ≤ (ζ v).toReal + η by
          linarith [(abs_lt.mp hζd).2])
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hη.le,
          ENNReal.ofReal_toReal (hζ.ne_top hu_pos), ENNReal.ofReal_toReal (hζ.ne_top hv_pos)] at hof
        calc ∫⁻ x in L, ζ (φ x) * ENNReal.ofReal (w₀ x) ∂lam
            ≤ ζ u * ENNReal.ofReal (∫ x in L, w₀ x ∂lam) := by
              rw [ofReal_integral_eq_lintegral_ofReal (hw₀.continuousOn.integrableOn_compact hL)
                (ae_of_all _ hw₀_nn), ← lintegral_const_mul _ hw₀.measurable.ennreal_ofReal]
              exact setLIntegral_mono' hL.measurableSet fun x hx ↦
                mul_le_mul_left (hζ.antitoneOn hu_pos.le ENNReal.toReal_nonneg (hrange x hx).1) _
          _ ≤ (ζ v + ENNReal.ofReal η) * ENNReal.ofReal (∫ x in L, w₀ x ∂lam) :=
              mul_le_mul_left hof _
          _ = ζ v * ENNReal.ofReal (∫ x in L, w₀ x ∂lam) +
                ENNReal.ofReal η * ENNReal.ofReal (∫ x in L, w₀ x ∂lam) := add_mul _ _ _
          _ ≤ _ := add_le_add_left (setLIntegral_convex_piece_le_liminf hμ hζ hL
              (measure_mono_null hLK hsing) hw hw_nn hw₀ hw₀_nn (h_unif.mono hLK) hv_pos.le
              fun x hx ↦ (hrange x hx).2) _)
      (fun L₁ L₂ _ _ _ _ _ hL₁ hL₂ hae h1 h2 ↦ by
        have hsw : ENNReal.ofReal (∫ x in L₁ ∪ L₂, w₀ x ∂lam) =
            ENNReal.ofReal (∫ x in L₁, w₀ x ∂lam) + ENNReal.ofReal (∫ x in L₂, w₀ x ∂lam) := by
          rw [setIntegral_union₀ hae hL₂.measurableSet.nullMeasurableSet
            (hw₀.continuousOn.integrableOn_compact hL₁) (hw₀.continuousOn.integrableOn_compact hL₂),
            ENNReal.ofReal_add (setIntegral_nonneg hL₁.measurableSet fun x _ ↦ hw₀_nn x)
              (setIntegral_nonneg hL₂.measurableSet fun x _ ↦ hw₀_nn x)]
        have hsplit_l : ∀ g : X → ℝ≥0∞, ∫⁻ x in L₁ ∪ L₂, g x ∂lam =
            (∫⁻ x in L₁, g x ∂lam) + ∫⁻ x in L₂, g x ∂lam := fun g ↦ by
          rw [Measure.restrict_union₀ hae hL₂.measurableSet.nullMeasurableSet,
            lintegral_add_measure]
        have hli_add :
            liminf (fun k ↦ ∫⁻ x in L₁, ζ (((μ k).rnDeriv lam x).toReal) *
              ENNReal.ofReal (w k x) ∂lam) atTop +
            liminf (fun k ↦ ∫⁻ x in L₂, ζ (((μ k).rnDeriv lam x).toReal) *
              ENNReal.ofReal (w k x) ∂lam) atTop ≤
            liminf (fun k ↦ ∫⁻ x in L₁ ∪ L₂, ζ (((μ k).rnDeriv lam x).toReal) *
              ENNReal.ofReal (w k x) ∂lam) atTop := by
          have h := ennreal_le_liminf_add
            (u := fun k ↦
              ∫⁻ x in L₁, ζ (((μ k).rnDeriv lam x).toReal) * ENNReal.ofReal (w k x) ∂lam)
            (v := fun k ↦
              ∫⁻ x in L₂, ζ (((μ k).rnDeriv lam x).toReal) * ENNReal.ofReal (w k x) ∂lam)
          exact h.trans_eq (congrArg (fun f ↦ liminf f atTop) (funext fun k ↦ (hsplit_l _).symm))
        calc ∫⁻ x in L₁ ∪ L₂, ζ (φ x) * ENNReal.ofReal (w₀ x) ∂lam
            = (∫⁻ x in L₁, ζ (φ x) * ENNReal.ofReal (w₀ x) ∂lam) +
                ∫⁻ x in L₂, ζ (φ x) * ENNReal.ofReal (w₀ x) ∂lam := hsplit_l _
          _ ≤ _ := add_le_add h1 h2
          _ = (liminf (fun k ↦ ∫⁻ x in L₁, ζ (((μ k).rnDeriv lam x).toReal) *
                  ENNReal.ofReal (w k x) ∂lam) atTop +
                liminf (fun k ↦ ∫⁻ x in L₂, ζ (((μ k).rnDeriv lam x).toReal) *
                  ENNReal.ofReal (w k x) ∂lam) atTop) +
              ENNReal.ofReal η * ENNReal.ofReal (∫ x in L₁ ∪ L₂, w₀ x ∂lam) := by
                rw [hsw, mul_add]; ring
          _ ≤ _ := add_le_add_left hli_add _)
    refine hres.trans (add_le_add_right ?_ _)
    rw [← ENNReal.ofReal_mul hη.le]
    exact ENNReal.ofReal_le_ofReal (by
      dsimp only [η, B₀]; rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith)
  have h_tend : Tendsto (fun ε : ℝ ↦ liminf (fun k ↦ ∫⁻ x in K,
      ζ (((μ k).rnDeriv lam x).toReal) * ENNReal.ofReal (w k x) ∂lam) atTop + ENNReal.ofReal ε)
      (𝓝[>] 0) (𝓝 (liminf (fun k ↦ ∫⁻ x in K, ζ (((μ k).rnDeriv lam x).toReal) *
        ENNReal.ofReal (w k x) ∂lam) atTop)) := by
    have h0 : Tendsto ENNReal.ofReal (𝓝[>] 0) (𝓝 0) :=
      (ENNReal.ofReal_zero ▸ ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [add_zero] using tendsto_const_nhds.add h0
  exact ge_of_tendsto h_tend (eventually_nhdsWithin_of_forall h_forall_eps)

private lemma setLIntegral_convex_lusin_le_liminf {lam : Measure X}
    [SigmaFinite lam] [IsFiniteMeasureOnCompacts lam]
    {μ : ℕ → Measure X} [∀ k, SigmaFinite (μ k)] [∀ k, IsFiniteMeasureOnCompacts (μ k)]
    {ν : Measure X} [SigmaFinite ν] [IsFiniteMeasureOnCompacts ν] [ν.OuterRegular]
    (hμ : VagueTendsto μ ν) {ζ : ℝ → ℝ≥0∞} (hζ : IsConvexDecreasingVanishing ζ)
    {K : Set X} (hK : IsCompact K) (hsing : (ν.singularPart lam) K = 0)
    (hφ_cont : ContinuousOn (fun x ↦ (ν.rnDeriv lam x).toReal) K)
    {w : ℕ → X → ℝ} {w₀ : X → ℝ}
    (hw : ∀ k, Continuous (w k)) (hw_nn : ∀ k x, 0 ≤ w k x)
    (hw₀ : Continuous w₀) (hw₀_nn : ∀ x, 0 ≤ w₀ x)
    (h_unif : TendstoUniformlyOn w w₀ atTop K) :
    ∫⁻ x in K, ζ ((ν.rnDeriv lam x).toReal) * ENNReal.ofReal (w₀ x) ∂lam ≤
      liminf (fun k ↦ ∫⁻ x in K, ζ (((μ k).rnDeriv lam x).toReal) *
        ENNReal.ofReal (w k x) ∂lam) atTop := by
  let φ : X → ℝ := fun x ↦ (ν.rnDeriv lam x).toReal
  let Z : Set X := K ∩ {x | φ x = 0}; let P : ℕ → Set X := fun n ↦ K ∩ {x | ((n : ℝ) + 1)⁻¹ ≤ φ x}
  have hZ_comp : IsCompact Z := hK.of_isClosed_subset
    (hφ_cont.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton) inter_subset_left
  have hP_comp : ∀ n, IsCompact (P n) := fun n ↦ hK.of_isClosed_subset
    (hφ_cont.preimage_isClosed_of_isClosed hK.isClosed isClosed_Ici) inter_subset_left
  -- Step 1: Bound the zero-density set `Z` directly at `t = 0`.
  have hZ_le : ∫⁻ x in Z, ζ (φ x) * ENNReal.ofReal (w₀ x) ∂lam ≤
      liminf (fun k ↦ ∫⁻ x in Z, ζ (((μ k).rnDeriv lam x).toReal) *
        ENNReal.ofReal (w k x) ∂lam) atTop := by
    calc ∫⁻ x in Z, ζ (φ x) * ENNReal.ofReal (w₀ x) ∂lam
        = ζ 0 * ENNReal.ofReal (∫ x in Z, w₀ x ∂lam) := by
          rw [setLIntegral_congr_fun hZ_comp.measurableSet fun x hx ↦ by rw [hx.2],
            lintegral_const_mul _ hw₀.measurable.ennreal_ofReal,
            ofReal_integral_eq_lintegral_ofReal (hw₀.continuousOn.integrableOn_compact hZ_comp)
              (ae_of_all _ hw₀_nn)]
      _ ≤ _ := setLIntegral_convex_piece_le_liminf hμ hζ hZ_comp
          (measure_mono_null inter_subset_left hsing) hw hw_nn hw₀ hw₀_nn
          (h_unif.mono inter_subset_left) le_rfl fun x hx ↦ hx.2.le
  -- Step 2: Exhaust `K` monotonically by `Z ∪ P n` and apply the positive Lusin bound on `P n`.
  have hunion : (⋃ n : ℕ, Z ∪ P n) = K := by
    ext x; simp only [mem_iUnion, mem_union, Z, P, mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun ⟨_, h⟩ ↦ h.elim And.left And.left, fun hx ↦ ?_⟩
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := ν.rnDeriv lam x)) with h0 | hpos
    · exact ⟨0, Or.inl ⟨hx, h0.symm⟩⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact ⟨n, Or.inr ⟨hx, by simpa only [one_div] using hn.le⟩⟩
  have hmono : Monotone (fun n ↦ Z ∪ P n) := fun m n hmn x hx ↦ hx.elim Or.inl fun hxP ↦
    Or.inr ⟨hxP.1, le_trans (inv_anti₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)
      (by exact_mod_cast Nat.add_le_add_right hmn 1)) hxP.2⟩
  have h_un_eq : ∫⁻ x in K, ζ (φ x) * ENNReal.ofReal (w₀ x) ∂lam =
      ⨆ n, ∫⁻ x in Z ∪ P n, ζ (φ x) * ENNReal.ofReal (w₀ x) ∂lam := by
    conv_lhs => rw [← hunion]
    exact setLIntegral_iUnion_monotone
      (fun n ↦ hZ_comp.measurableSet.union (hP_comp n).measurableSet)
      hmono ((hζ.measurable_comp (ν.measurable_rnDeriv lam).ennreal_toReal
        fun _ ↦ ENNReal.toReal_nonneg).mul hw₀.measurable.ennreal_ofReal)
  rw [h_un_eq]
  refine iSup_le fun n ↦ ?_
  have hdisj : Disjoint Z (P n) := disjoint_left.mpr fun x hxZ hxP ↦ by
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    have h0 : φ x = 0 := hxZ.2; have h1 : ((n : ℝ) + 1)⁻¹ ≤ φ x := hxP.2; linarith
  have hPn_le := setLIntegral_convex_pos_lusin_le_liminf hμ hζ (hP_comp n)
    (measure_mono_null inter_subset_left hsing) (hφ_cont.mono inter_subset_left)
    (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹) (fun x hx ↦ hx.2)
    hw hw_nn hw₀ hw₀_nn (h_unif.mono inter_subset_left)
  calc ∫⁻ x in Z ∪ P n, ζ (φ x) * ENNReal.ofReal (w₀ x) ∂lam
      = (∫⁻ x in Z, ζ (φ x) * ENNReal.ofReal (w₀ x) ∂lam) +
          ∫⁻ x in P n, ζ (φ x) * ENNReal.ofReal (w₀ x) ∂lam :=
        lintegral_union (hP_comp n).measurableSet hdisj
    _ ≤ liminf (fun k ↦
          (∫⁻ x in Z, ζ (((μ k).rnDeriv lam x).toReal) * ENNReal.ofReal (w k x) ∂lam) +
          ∫⁻ x in P n, ζ (((μ k).rnDeriv lam x).toReal) * ENNReal.ofReal (w k x) ∂lam) atTop :=
        (add_le_add hZ_le hPn_le).trans ennreal_le_liminf_add
    _ = liminf (fun k ↦ ∫⁻ x in Z ∪ P n, ζ (((μ k).rnDeriv lam x).toReal) *
          ENNReal.ofReal (w k x) ∂lam) atTop := by
        simp_rw [← lintegral_union (hP_comp n).measurableSet hdisj]
    _ ≤ liminf (fun k ↦ ∫⁻ x in K, ζ (((μ k).rnDeriv lam x).toReal) *
          ENNReal.ofReal (w k x) ∂lam) atTop :=
        liminf_le_liminf (Eventually.of_forall fun k ↦
          lintegral_mono_set (union_subset inter_subset_left inter_subset_left))

/-- **Weighted lower semicontinuity** of extended-valued convex decreasing Radon–Nikodym density
functionals on a compact set `C` under vague convergence of σ-finite Radon measures. -/
theorem setLIntegral_convex_rnDeriv_mul_le_liminf {lam : Measure X}
    [SigmaFinite lam] [lam.Regular]
    {μ : ℕ → Measure X} [∀ k, SigmaFinite (μ k)] [∀ k, (μ k).Regular]
    {ν : Measure X} [SigmaFinite ν] [ν.Regular]
    (hμ : VagueTendsto μ ν) {ζ : ℝ → ℝ≥0∞} (hζ : IsConvexDecreasingVanishing ζ)
    {C : Set X} (hC : IsCompact C)
    {w : ℕ → X → ℝ} {w₀ : X → ℝ}
    (hw : ∀ k, Continuous (w k)) (hw_nn : ∀ k x, 0 ≤ w k x)
    (hw₀ : Continuous w₀) (hw₀_nn : ∀ x, 0 ≤ w₀ x)
    (h_unif : TendstoUniformlyOn w w₀ atTop C) :
    ∫⁻ x in C, ζ ((ν.rnDeriv lam x).toReal) * ENNReal.ofReal (w₀ x) ∂lam ≤
      liminf (fun k ↦ ∫⁻ x in C, ζ (((μ k).rnDeriv lam x).toReal) *
        ENNReal.ofReal (w k x) ∂lam) atTop := by
  obtain ⟨s, hsm, hsing_s, hlam_sc⟩ := ν.mutuallySingular_singularPart lam
  -- Step 1: Build an increasing exhaustion `E n` of `C` (up to `lam`-null) by compact Lusin sets.
  choose F hFsub hFcomp hFlam hFcont using fun n : ℕ ↦
    exists_isCompact_lusin_subset hC hsm.compl hlam_sc (ν.measurable_rnDeriv lam).ennreal_toReal
      (ENNReal.inv_ne_zero.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n,
        ENNReal.one_ne_top⟩))
  let E : ℕ → Set X := fun n ↦ ⋃ j ≤ n, F j
  have hE_comp : ∀ n, IsCompact (E n) := fun n ↦ by
    simpa only [E, Set.mem_Iic] using (Set.finite_Iic n).isCompact_biUnion fun j _ ↦ hFcomp j
  have hE_sub : ∀ n, E n ⊆ C \ sᶜ := fun n ↦ iUnion₂_subset fun j _ ↦ hFsub j
  have hE_cont : ∀ n, ContinuousOn (fun x ↦ (ν.rnDeriv lam x).toReal) (E n) := fun n ↦ by
    induction n with
    | zero => simpa only [E, Nat.le_zero, iUnion_iUnion_eq_left] using hFcont 0
    | succ n ih =>
      have h_eq : E (n + 1) = E n ∪ F (n + 1) := by
        ext x; simp only [E, mem_iUnion, mem_union, Nat.le_succ_iff, exists_prop]
        constructor
        · rintro ⟨j, hj | rfl, hx⟩
          · exact Or.inl ⟨j, hj, hx⟩
          · exact Or.inr hx
        · rintro (⟨j, hj, hx⟩ | hx)
          · exact ⟨j, Or.inl hj, hx⟩
          · exact ⟨n + 1, Or.inr rfl, hx⟩
      exact h_eq ▸
        ih.union_of_isClosed (hFcont (n + 1)) (hE_comp n).isClosed (hFcomp (n + 1)).isClosed
  have hE_mono : Monotone E := fun m n hmn x hx ↦ by
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx; exact mem_iUnion₂.mpr ⟨j, hj.trans hmn, hxj⟩
  have hE_null : lam (C \ ⋃ n, E n) = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
    rw [zero_add]
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_ne_zero.mpr hε.ne')
    have hFn : F n ⊆ E n := subset_iUnion₂_of_subset n (le_rfl : n ≤ n) subset_rfl
    exact (measure_mono (sdiff_subset_sdiff_right (hFn.trans (subset_iUnion E n)))).trans
      ((hFlam n).le.trans ((ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ n)).trans hn.le))
  -- Step 2: Apply monotone convergence on `E n` and the Lusin lower bound on each `E n`.
  have h_ae : (⋃ n, E n) =ᵐ[lam] C := by
    rw [ae_eq_set]
    exact ⟨measure_mono_null (sdiff_eq_empty.mpr (iUnion_subset fun n ↦
      (hE_sub n).trans sdiff_subset)).subset measure_empty, hE_null⟩
  have h_un_eq : ∫⁻ x in C, ζ ((ν.rnDeriv lam x).toReal) * ENNReal.ofReal (w₀ x) ∂lam =
      ⨆ n, ∫⁻ x in E n, ζ ((ν.rnDeriv lam x).toReal) * ENNReal.ofReal (w₀ x) ∂lam := by
    rw [← setLIntegral_congr h_ae]
    exact setLIntegral_iUnion_monotone (fun n ↦ (hE_comp n).measurableSet) hE_mono
      ((hζ.measurable_comp (ν.measurable_rnDeriv lam).ennreal_toReal
        fun _ ↦ ENNReal.toReal_nonneg).mul hw₀.measurable.ennreal_ofReal)
  rw [h_un_eq]
  refine iSup_le fun n ↦ ?_
  have hEnC : E n ⊆ C := (hE_sub n).trans sdiff_subset
  exact (setLIntegral_convex_lusin_le_liminf hμ hζ (hE_comp n)
    (measure_mono_null (fun x hx ↦ by simpa using (hE_sub n hx).2) hsing_s) (hE_cont n)
    hw hw_nn hw₀ hw₀_nn (h_unif.mono hEnC)).trans
    (liminf_le_liminf (Eventually.of_forall fun k ↦ lintegral_mono_set hEnC))

/-- **Unweighted lower semicontinuity** of extended-valued convex decreasing Radon–Nikodym density
functionals on a compact set `C` under vague convergence of σ-finite Radon measures. -/
theorem setLIntegral_convex_rnDeriv_le_liminf {lam : Measure X}
    [SigmaFinite lam] [lam.Regular]
    {μ : ℕ → Measure X} [∀ k, SigmaFinite (μ k)] [∀ k, (μ k).Regular]
    {ν : Measure X} [SigmaFinite ν] [ν.Regular]
    (hμ : VagueTendsto μ ν) {ζ : ℝ → ℝ≥0∞} (hζ : IsConvexDecreasingVanishing ζ)
    {C : Set X} (hC : IsCompact C) :
    ∫⁻ x in C, ζ ((ν.rnDeriv lam x).toReal) ∂lam ≤
      liminf (fun k ↦ ∫⁻ x in C, ζ (((μ k).rnDeriv lam x).toReal) ∂lam) atTop := by
  simpa only [ENNReal.ofReal_one, mul_one] using
    setLIntegral_convex_rnDeriv_mul_le_liminf hμ hζ hC
      (w := fun _ _ ↦ (1 : ℝ)) (w₀ := fun _ ↦ (1 : ℝ))
      (fun _ ↦ continuous_const) (fun _ _ ↦ zero_le_one)
      continuous_const (fun _ ↦ zero_le_one)
      (Metric.tendstoUniformlyOn_iff.mpr fun _ hε ↦ Eventually.of_forall fun _ _ _ ↦ by simpa)

end LowerSemicontinuity

/-! ### 6. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- The square root function `Real.sqrt` is a concave vanishing profile. -/
theorem isConcaveVanishing_sqrt : IsConcaveVanishing Real.sqrt := by
  rw [funext Real.sqrt_eq_rpow]; exact isConcaveVanishing_rpow (by norm_num) (by norm_num)

/-- The finite-at-zero reciprocal profile `t ↦ (1 + ofReal t)⁻¹` is convex, decreasing, and
vanishing. -/
theorem isConvexDecreasingVanishing_inv_one_add :
    IsConvexDecreasingVanishing (fun t : ℝ ↦ (1 + ENNReal.ofReal t)⁻¹) := by
  refine ⟨fun _ _ _ _ hst ↦ ENNReal.inv_le_inv.mpr
      (add_le_add_right (ENNReal.ofReal_le_ofReal hst) 1),
    fun _ _ ↦ ENNReal.inv_pos.mpr
      (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩),
    fun _ _ ↦ ENNReal.inv_ne_top.mpr (ne_of_gt (lt_of_lt_of_le zero_lt_one le_self_add)),
    ?_, ?_, ?_⟩
  · refine ConvexOn.congr ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩ (fun t ht ↦ by
      dsimp only
      rw [ENNReal.toReal_inv, ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_one, ENNReal.toReal_ofReal (mem_Ioi.mp ht).le, zpow_neg_one, add_comm] :
      EqOn (fun t : ℝ ↦ (t + 1) ^ (-1 : ℤ)) (fun t : ℝ ↦ ((1 + ENNReal.ofReal t)⁻¹).toReal)
        (Ioi 0))
    have hcomb : a • x + b • y + 1 = a • (x + 1) + b • (y + 1) := by
      simp only [smul_eq_mul]; nlinarith
    change (a • x + b • y + 1) ^ (-1 : ℤ) ≤ a • (x + 1) ^ (-1 : ℤ) + b • (y + 1) ^ (-1 : ℤ)
    rw [hcomb]
    exact (convexOn_zpow (-1)).2 (mem_Ioi.mpr (by linarith [mem_Ioi.mp hx]))
      (mem_Ioi.mpr (by linarith [mem_Ioi.mp hy])) ha hb hab
  · exact tendsto_inv_iff.mpr
      ((tendsto_const_nhds.add (ENNReal.continuous_ofReal.tendsto 0)).mono_left nhdsWithin_le_nhds)
  · exact ENNReal.inv_top ▸ tendsto_inv_iff.mpr
      (by simpa using tendsto_const_nhds.add ENNReal.tendsto_ofReal_atTop)

/-- The singular-at-zero reciprocal profile `t ↦ (ofReal t)⁻¹` (with value `∞` at `0`) is convex,
decreasing, and vanishing. -/
theorem isConvexDecreasingVanishing_inv :
    IsConvexDecreasingVanishing (fun t : ℝ ↦ (ENNReal.ofReal t)⁻¹) := by
  refine ⟨fun _ _ _ _ hst ↦ ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hst),
    fun _ _ ↦ ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top,
    fun _ ht ↦ ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr ht).ne',
    (convexOn_zpow (-1)).congr fun t ht ↦ by
      dsimp only; rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (mem_Ioi.mp ht).le, zpow_neg_one],
    tendsto_inv_iff.mpr ((ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds),
    ENNReal.inv_top ▸ tendsto_inv_iff.mpr ENNReal.tendsto_ofReal_atTop⟩

/-- The concentrating interval measures `μ_k = (k + 1) • volume.restrict [0, 1 / (k + 1)]`
converge vaguely on `ℝ` to the Dirac mass `Measure.dirac 0`. -/
theorem vagueTendsto_concentratingInterval_dirac :
    VagueTendsto
      (fun k : ℕ ↦ ((k : ℝ≥0∞) + 1) • volume.restrict (Icc (0 : ℝ) (1 / ((k : ℝ) + 1))))
      (Measure.dirac 0) := by
  intro β
  rw [integral_dirac, Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hβδ⟩ :=
    Metric.continuousAt_iff.mp (β.continuous.continuousAt (x := 0)) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1 : 1 / ((k : ℝ) + 1) < δ := lt_of_le_of_lt
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)) hN
  have hvol : volume.real (Icc (0 : ℝ) (1 / ((k : ℝ) + 1))) = 1 / ((k : ℝ) + 1) := by
    rw [Measure.real_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (by positivity)]
  have hint_β : IntegrableOn (fun x ↦ β x) (Icc (0 : ℝ) (1 / ((k : ℝ) + 1))) volume :=
    β.continuous.continuousOn.integrableOn_compact isCompact_Icc
  rw [integral_smul_measure, ENNReal.toReal_add (ENNReal.natCast_ne_top k) ENNReal.one_ne_top,
    ENNReal.toReal_natCast, ENNReal.toReal_one, smul_eq_mul, Real.dist_eq]
  have hconst : β 0 = ((k : ℝ) + 1) * ∫ _ in Icc (0 : ℝ) (1 / ((k : ℝ) + 1)), β 0 ∂volume := by
    rw [setIntegral_const, hvol, smul_eq_mul]; field_simp [hk_pos.ne']
  conv_lhs =>
    rw [hconst, ← mul_sub, ← integral_sub hint_β
      (integrableOn_const isCompact_Icc.measure_lt_top.ne)]
  rw [abs_mul, abs_of_pos hk_pos]
  calc ((k : ℝ) + 1) * |∫ x in Icc (0 : ℝ) (1 / ((k : ℝ) + 1)), (β x - β 0) ∂volume|
      ≤ ((k : ℝ) + 1) * ∫ x in Icc (0 : ℝ) (1 / ((k : ℝ) + 1)), |β x - β 0| ∂volume :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hk_pos.le
    _ ≤ ((k : ℝ) + 1) * (volume.real (Icc (0 : ℝ) (1 / ((k : ℝ) + 1))) * (ε / 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ hk_pos.le
        rw [← smul_eq_mul, ← setIntegral_const]
        refine setIntegral_mono_on
          (hint_β.sub (integrableOn_const isCompact_Icc.measure_lt_top.ne)).abs
          (integrableOn_const isCompact_Icc.measure_lt_top.ne) measurableSet_Icc fun x hx ↦ ?_
        have hd : dist x 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]; exact lt_of_le_of_lt hx.2 h1
        have hlt := hβδ hd; rw [Real.dist_eq] at hlt; exact hlt.le
    _ = ε / 2 := by rw [hvol]; field_simp [hk_pos.ne']
    _ < ε := half_lt_self hε

/-- Exact non-vacuity and sharpness witness on `ℝ` with `volume`: along the concentrating interval
sequence `μ_k = (k + 1) • volume.restrict [0, 1 / (k + 1)] → Measure.dirac 0` (supported in
`[0, 1]`), the `Real.sqrt` density integral equals `(√(k + 1))⁻¹ → 0 = ∫ √(dδ₀/dx)`, whereas the
linear functional `ζ(t) = t` stays identically `1 > 0` (showing the necessity of `ζ(t)/t → 0`). -/
theorem concentratingInterval_sqrt_tendsto_zero :
    let μ : ℕ → Measure ℝ := fun k ↦
      ((k : ℝ≥0∞) + 1) • volume.restrict (Icc (0 : ℝ) (1 / ((k : ℝ) + 1)))
    (∀ k, (μ k).support ⊆ Icc (0 : ℝ) 1) ∧
    (Measure.dirac (0 : ℝ)).support ⊆ Icc (0 : ℝ) 1 ∧
    (∀ k, ∫ x, Real.sqrt (((μ k).rnDeriv volume x).toReal) ∂volume =
      (Real.sqrt ((k : ℝ) + 1))⁻¹) ∧
    ∫ x, Real.sqrt (((Measure.dirac (0 : ℝ)).rnDeriv volume x).toReal) ∂volume = 0 ∧
    (∀ k, ∫ x, ((μ k).rnDeriv volume x).toReal ∂volume = 1) ∧
    ∫ x, ((Measure.dirac (0 : ℝ)).rnDeriv volume x).toReal ∂volume = 0 := by
  intro μ
  have hdirac_rn : (Measure.dirac (0 : ℝ)).rnDeriv volume =ᵐ[volume] 0 :=
    Measure.rnDeriv_eq_zero_of_mutuallySingular
      ⟨{0}ᶜ, (measurableSet_singleton 0).compl, by simp, by simp⟩
      Measure.AbsolutelyContinuous.rfl
  have hμ_rn : ∀ k, (μ k).rnDeriv volume =ᵐ[volume]
      (Icc (0 : ℝ) (1 / ((k : ℝ) + 1))).indicator (fun _ ↦ ((k : ℝ≥0∞) + 1)) := fun k ↦ by
    have hwd : μ k = volume.withDensity
        ((Icc (0 : ℝ) (1 / ((k : ℝ) + 1))).indicator (fun _ ↦ ((k : ℝ≥0∞) + 1))) := by
      ext s hs
      rw [_root_.smul_apply, Measure.restrict_apply hs, withDensity_apply _ hs,
        setLIntegral_indicator measurableSet_Icc, setLIntegral_const, smul_eq_mul]
      simp only [inter_comm]
    exact hwd ▸ Measure.rnDeriv_withDensity volume (measurable_const.indicator measurableSet_Icc)
  refine ⟨fun k ↦ Measure.support_subset_of_isClosed isClosed_Icc ?_,
    Measure.support_subset_of_isClosed isClosed_Icc (by simp),
    fun k ↦ ?_, integral_eq_zero_of_ae (hdirac_rn.mono fun _ hx ↦ by simp [hx]),
    fun k ↦ ?_, integral_eq_zero_of_ae (hdirac_rn.mono fun _ hx ↦ by simp [hx])⟩
  · rw [mem_ae_iff, _root_.smul_apply, Measure.restrict_apply measurableSet_Icc.compl]
    have hempty : (Icc (0 : ℝ) 1)ᶜ ∩ Icc 0 (1 / ((k : ℝ) + 1)) = ∅ := by
      ext x; simp only [mem_inter_iff, mem_compl_iff, mem_Icc, mem_empty_iff_false, iff_false]
      rintro ⟨hnot, hx0, hx1⟩
      exact hnot ⟨hx0, hx1.trans (by rw [div_le_one (by positivity)]; linarith)⟩
    rw [hempty, measure_empty, smul_zero]
  · have hae : (fun x ↦ Real.sqrt (((μ k).rnDeriv volume x).toReal)) =ᵐ[volume]
        (Icc (0 : ℝ) (1 / ((k : ℝ) + 1))).indicator (fun _ ↦ Real.sqrt ((k : ℝ) + 1)) :=
      (hμ_rn k).mono fun x hx ↦ by
        dsimp only; rw [hx]; by_cases hxI : x ∈ Icc (0 : ℝ) (1 / ((k : ℝ) + 1))
        · rw [indicator_of_mem hxI, indicator_of_mem hxI,
            ENNReal.toReal_add (ENNReal.natCast_ne_top k) ENNReal.one_ne_top,
            ENNReal.toReal_natCast, ENNReal.toReal_one]
        · rw [indicator_of_notMem hxI, indicator_of_notMem hxI, ENNReal.toReal_zero, Real.sqrt_zero]
    rw [integral_congr_ae hae, integral_indicator measurableSet_Icc, setIntegral_const,
      Measure.real_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (by positivity),
      smul_eq_mul]
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    exact eq_inv_of_mul_eq_one_left (by rw [mul_assoc, Real.mul_self_sqrt hpos.le,
      one_div_mul_cancel hpos.ne'])
  · have hae : (fun x ↦ ((μ k).rnDeriv volume x).toReal) =ᵐ[volume]
        (Icc (0 : ℝ) (1 / ((k : ℝ) + 1))).indicator (fun _ ↦ (k : ℝ) + 1) :=
      (hμ_rn k).mono fun x hx ↦ by
        dsimp only; rw [hx]; by_cases hxI : x ∈ Icc (0 : ℝ) (1 / ((k : ℝ) + 1))
        · rw [indicator_of_mem hxI, indicator_of_mem hxI,
            ENNReal.toReal_add (ENNReal.natCast_ne_top k) ENNReal.one_ne_top,
            ENNReal.toReal_natCast, ENNReal.toReal_one]
        · rw [indicator_of_notMem hxI, indicator_of_notMem hxI, ENNReal.toReal_zero]
    rw [integral_congr_ae hae, integral_indicator measurableSet_Icc, setIntegral_const,
      Measure.real_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (by positivity),
      smul_eq_mul]
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    field_simp [hpos.ne']

/-- Strict upper semicontinuity witness on `ℝ` with `volume`: the empirical uniform measures
`μ_k = (k + 1)⁻¹ • ∑_{j=0}^k δ_{j / (k + 1)}` are supported in `[0, 1]`, converge vaguely to
`volume.restrict [0, 1]`, and satisfy
`limsup_k ∫ √(dμ_k/dx) dx = 0 < 1 = ∫ √(d(volume|[0,1])/dx) dx`. -/
theorem strict_usc_empiricalUniform_sqrt :
    let μ : ℕ → Measure ℝ := fun k ↦
      ((k : ℝ≥0∞) + 1)⁻¹ • ∑ j ∈ Finset.range (k + 1), Measure.dirac ((j : ℝ) / ((k : ℝ) + 1))
    let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    VagueTendsto μ ν ∧
    (∀ k, (μ k).support ⊆ Icc (0 : ℝ) 1) ∧
    ν.support ⊆ Icc (0 : ℝ) 1 ∧
    limsup (fun k ↦ ∫ x, Real.sqrt (((μ k).rnDeriv volume x).toReal) ∂volume) atTop <
      ∫ x, Real.sqrt ((ν.rnDeriv volume x).toReal) ∂volume := by
  intro μ ν
  -- Step 1: Establish mutual singularity of `μ k` with `volume` and compute `dν/dx = 1_{[0,1]}`.
  have hμ_sing : ∀ k, Measure.MutuallySingular (μ k) volume := fun k ↦ by
    let S : Set ℝ := (Finset.range (k + 1)).image (fun j : ℕ ↦ (j : ℝ) / ((k : ℝ) + 1))
    refine ⟨Sᶜ, (Finset.finite_toSet _).measurableSet.compl, ?_,
      by rw [compl_compl]; exact (Finset.finite_toSet _).measure_zero volume⟩
    rw [_root_.smul_apply, FunLike.coe_sum, Finset.sum_apply,
      Finset.sum_eq_zero fun j hj ↦ ?_, smul_zero]
    rw [Measure.dirac_apply' _ (Finset.finite_toSet _).measurableSet.compl]
    exact indicator_of_notMem (by simpa only [mem_compl_iff, not_not] using
      (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, hj, rfl⟩) :
        (j : ℝ) / ((k : ℝ) + 1) ∈ S)) 1
  have hν_rn : ν.rnDeriv volume =ᵐ[volume]
      (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    have hwd : ν = volume.withDensity ((Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞))) := by
      ext s hs; rw [Measure.restrict_apply hs, withDensity_apply _ hs,
        setLIntegral_indicator measurableSet_Icc, setLIntegral_one]; simp only [inter_comm]
    exact hwd ▸ Measure.rnDeriv_withDensity volume (measurable_const.indicator measurableSet_Icc)
  refine ⟨?_, fun k ↦ Measure.support_subset_of_isClosed isClosed_Icc ?_,
    Measure.support_subset_of_isClosed isClosed_Icc (by rw [mem_ae_iff,
      Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]), ?_⟩
  · -- Step 2: Prove vague convergence `μ k → ν` via Riemann-sum uniform approximation on `[0, 1]`.
    intro β
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ, hβδ⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
        β.continuous.continuousOn) (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun k hk ↦ ?_⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hstep_lt : 1 / ((k : ℝ) + 1) < δ := lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)) hN
    let I : ℕ → Set ℝ := fun j ↦ Icc ((j : ℝ) / ((k : ℝ) + 1)) (((j : ℝ) + 1) / ((k : ℝ) + 1))
    have hν_eq : ∫ x, β x ∂ν = ∑ j ∈ Finset.range (k + 1), ∫ x in I j, β x ∂volume := by
      have hsplit : ∀ n ≤ k + 1, ∫ x in Icc (0 : ℝ) ((n : ℝ) / ((k : ℝ) + 1)), β x ∂volume =
          ∑ j ∈ Finset.range n, ∫ x in I j, β x ∂volume := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
          intro hn; rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hn)]
          have hunion : Icc (0 : ℝ) ((n : ℝ) / ((k : ℝ) + 1)) ∪ I n =
              Icc (0 : ℝ) (((n : ℝ) + 1) / ((k : ℝ) + 1)) := by
            ext x; simp only [mem_union, mem_Icc, I]
            exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans (div_le_div_of_nonneg_right
              (by linarith) hk_pos.le)⟩) (fun ⟨h1, h2⟩ ↦ ⟨le_trans (by positivity) h1, h2⟩),
              fun ⟨h1, h2⟩ ↦ (le_or_gt x ((n : ℝ) / ((k : ℝ) + 1))).elim
                (fun h ↦ Or.inl ⟨h1, h⟩) (fun h ↦ Or.inr ⟨h.le, h2⟩)⟩
          have hae : AEDisjoint volume (Icc (0 : ℝ) ((n : ℝ) / ((k : ℝ) + 1))) (I n) :=
            measure_mono_null (fun x hx ↦ le_antisymm hx.1.2 hx.2.1) (measure_singleton _)
          rw [Nat.cast_add, Nat.cast_one, ← hunion]
          exact setIntegral_union₀ hae measurableSet_Icc.nullMeasurableSet
            (β.continuous.continuousOn.integrableOn_compact isCompact_Icc)
            (β.continuous.continuousOn.integrableOn_compact isCompact_Icc)
      have h := hsplit (k + 1) le_rfl
      rw [Nat.cast_add, Nat.cast_one, div_self hk_pos.ne'] at h; exact h
    have hμ_eq : ∫ x, β x ∂μ k =
        ∑ j ∈ Finset.range (k + 1), ((k : ℝ) + 1)⁻¹ * β ((j : ℝ) / ((k : ℝ) + 1)) := by
      dsimp only [μ]
      rw [integral_smul_measure, ENNReal.toReal_inv,
        ENNReal.toReal_add (ENNReal.natCast_ne_top k) ENNReal.one_ne_top,
        ENNReal.toReal_natCast, ENNReal.toReal_one, smul_eq_mul,
        integral_finsetSum_measure (fun _ _ ↦ integrable_dirac (by simp)), Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [integral_dirac]
    rw [Real.dist_eq, hμ_eq, hν_eq, ← Finset.sum_sub_distrib]
    calc |∑ j ∈ Finset.range (k + 1),
            (((k : ℝ) + 1)⁻¹ * β ((j : ℝ) / ((k : ℝ) + 1)) - ∫ x in I j, β x ∂volume)|
        ≤ ∑ j ∈ Finset.range (k + 1),
            |((k : ℝ) + 1)⁻¹ * β ((j : ℝ) / ((k : ℝ) + 1)) - ∫ x in I j, β x ∂volume| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range (k + 1), ((k : ℝ) + 1)⁻¹ * (ε / 2) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj1 : (j : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Finset.mem_range.mp hj
          have hvol_Ij : volume.real (I j) = ((k : ℝ) + 1)⁻¹ := by
            rw [Measure.real_def, Real.volume_Icc,
              show ((j : ℝ) + 1) / ((k : ℝ) + 1) - (j : ℝ) / ((k : ℝ) + 1) = ((k : ℝ) + 1)⁻¹ by
                rw [← sub_div, add_sub_cancel_left, one_div],
              ENNReal.toReal_ofReal (by positivity)]
          have hconst : ((k : ℝ) + 1)⁻¹ * β ((j : ℝ) / ((k : ℝ) + 1)) =
              ∫ _ in I j, β ((j : ℝ) / ((k : ℝ) + 1)) ∂volume := by
            rw [setIntegral_const, hvol_Ij, smul_eq_mul]
          have hint_c : IntegrableOn (fun _ : ℝ ↦ β ((j : ℝ) / ((k : ℝ) + 1))) (I j) volume :=
            integrableOn_const isCompact_Icc.measure_lt_top.ne
          have hint_β : IntegrableOn (fun x ↦ β x) (I j) volume :=
            β.continuous.continuousOn.integrableOn_compact isCompact_Icc
          rw [hconst, ← integral_sub hint_c hint_β]
          refine abs_integral_le_integral_abs.trans ?_
          have hbound : ∫ x in I j, |β ((j : ℝ) / ((k : ℝ) + 1)) - β x| ∂volume ≤
              ∫ _ in I j, (ε / 2) ∂volume := by
            refine setIntegral_mono_on (hint_c.sub hint_β).abs
              (integrableOn_const isCompact_Icc.measure_lt_top.ne) measurableSet_Icc
              fun x hx ↦ ?_
            have hdist : dist ((j : ℝ) / ((k : ℝ) + 1)) x < δ := by
              rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.1)]
              have : ((j : ℝ) + 1) / ((k : ℝ) + 1) - (j : ℝ) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) :=
                by rw [← sub_div, add_sub_cancel_left]
              linarith [hx.2]
            have hlt := hβδ ((j : ℝ) / ((k : ℝ) + 1))
              ⟨by positivity, (div_le_one hk_pos).mpr (by linarith)⟩
              x ⟨le_trans (by positivity) hx.1, hx.2.trans ((div_le_one hk_pos).mpr hj1)⟩ hdist
            rw [Real.dist_eq] at hlt; exact hlt.le
          exact hbound.trans_eq (by rw [setIntegral_const, hvol_Ij, smul_eq_mul])
      _ = ε / 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          field_simp [hk_pos.ne']
      _ < ε := half_lt_self hε
  · -- Step 3: Verify `support (μ k) ⊆ [0, 1]` and evaluate the `√`-density integrals.
    rw [mem_ae_iff, _root_.smul_apply, FunLike.coe_sum, Finset.sum_apply,
      Finset.sum_eq_zero fun j hj ↦ ?_, smul_zero]
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hj1 : (j : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (Finset.mem_range.mp hj).le
    have hmem : (j : ℝ) / ((k : ℝ) + 1) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hk_pos).mpr hj1⟩
    simp [hmem]
  · have hμ_zero : ∀ k, ∫ x, Real.sqrt (((μ k).rnDeriv volume x).toReal) ∂volume = 0 := fun k ↦
      integral_eq_zero_of_ae ((Measure.rnDeriv_eq_zero_of_mutuallySingular (hμ_sing k)
        Measure.AbsolutelyContinuous.rfl).mono fun _ hx ↦ by simp [hx])
    have hν_one : ∫ x, Real.sqrt ((ν.rnDeriv volume x).toReal) ∂volume = 1 := by
      have hae : (fun x ↦ Real.sqrt ((ν.rnDeriv volume x).toReal)) =ᵐ[volume]
          (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) :=
        hν_rn.mono fun x hx ↦ by
          dsimp only; rw [hx]; by_cases hxI : x ∈ Icc (0 : ℝ) 1
          · rw [indicator_of_mem hxI, indicator_of_mem hxI, ENNReal.toReal_one, Real.sqrt_one]
          · rw [indicator_of_notMem hxI, indicator_of_notMem hxI,
              ENNReal.toReal_zero, Real.sqrt_zero]
      rw [integral_congr_ae hae, integral_indicator measurableSet_Icc, setIntegral_const,
        Measure.real_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one,
        smul_eq_mul, mul_one]
    simp_rw [hμ_zero, hν_one]
    simp only [limsup_const, zero_lt_one]

end Witnesses

end PaperLib.MeasureTheory
