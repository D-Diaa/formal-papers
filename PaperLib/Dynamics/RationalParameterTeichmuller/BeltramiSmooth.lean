module

public import PaperLib.Dynamics.RationalParameterTeichmuller.TinyBeltrami
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import TauCeti.MeasureTheory.Function.Lp.Translation

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Smooth Regularity of Small-Distortion Beltrami Solutions via $L^4$ Difference Quotients

Pure-proof under standard Lean axioms that for every smooth compactly supported Beltrami
coefficient
$\mu \in C_c^\infty(\mathbb{C}, \mathbb{C})$ with $\|\mu\|_\infty \le \varepsilon_0$ and
$\mathrm{supp}\,\mu \subseteq \overline{B(0, R)}$, and every $g \in C_c^\infty(\mathbb{C})$
supported in $\overline{B(0, R)}$, the $L^4$ solution $h = (I - M_\mu T_4)^{-1} g$ yields a
$C^2$ Cauchy transform $P h$ solving $\bar\partial (P h) = g + \mu\,\partial (P h)$ everywhere
with $(P h)(w) \to 0$ at $\infty$.

## Main declarations

- `Dynamics.mollifyBump`: standard sequence of smooth bump mollifiers of outer radius `1/(m+1)`.
- `Dynamics.beurlingT4_translateLp`: translation equivariance of the $L^4$ Beurling transform.
- `Dynamics.diffQuotLp4`: real $L^4$ difference quotient along direction `v`.
- `Dynamics.tendsto_diffQuotLp4_beltramiInv`: $L^4$ difference-quotient bootstrap for
  $(I - M_\mu T_4)^{-1}$.
- `Dynamics.contDiff_two_cauchyTransform_beltramiInv`: $C^2$ regularity of $P h$ for smooth
  compactly supported $\mu, g$.
-/

@[expose] public section

open MeasureTheory Complex Metric Set Filter Function Bornology Topology TauCeti
open scoped ENNReal NNReal Topology ComplexConjugate ContDiff Convolution

namespace Dynamics

local instance instFactOneLeFourSmooth : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local instance instFactOneLeFourThirdsSmooth : Fact ((1 : ℝ≥0∞) ≤ 4 / 3) := by
  refine ⟨?_⟩
  have h43 : (4 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num)
  rw [← ENNReal.toReal_le_toReal ENNReal.one_ne_top h43, ENNReal.toReal_one, ENNReal.toReal_div,
    ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
  norm_num

local instance instHolderConjugateFourSmooth : (4 : ℝ≥0∞).HolderConjugate (4 / 3 : ℝ≥0∞) := by
  rw [ENNReal.holderConjugate_iff]
  have h43inv : (4 / 3 : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (by simp [ENNReal.div_eq_zero_iff])
  have h4inv : (4 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  rw [← ENNReal.toReal_eq_toReal_iff'
      (ENNReal.add_ne_top.mpr ⟨h4inv, h43inv⟩) ENNReal.one_ne_top,
    ENNReal.toReal_add h4inv h43inv, ENNReal.toReal_inv, ENNReal.toReal_inv,
    ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat, ENNReal.toReal_one]
  norm_num

local instance instHolderConjugateFourThirdsSmooth :
    (4 / 3 : ℝ≥0∞).HolderConjugate (4 : ℝ≥0∞) :=
  instHolderConjugateFourSmooth.symm

/-- Standard sequence of smooth normalized bump mollifiers of outer radius `1/(m+1)`. -/
noncomputable def mollifyBump (m : ℕ) : ContDiffBump (0 : ℂ) :=
  ⟨1 / (2 * (m + 1 : ℝ)), 1 / (m + 1 : ℝ), by positivity, by
    have hm : (0 : ℝ) < m + 1 := by positivity
    exact div_lt_div_of_pos_left one_pos hm (by linarith)⟩

@[simp]
theorem mollifyBump_rOut (m : ℕ) : (mollifyBump m).rOut = 1 / (m + 1 : ℝ) := rfl

theorem tendsto_mollifyBump_rOut : Tendsto (fun m ↦ (mollifyBump m).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem support_mollifyBump_convolution_subset {h : ℂ → ℂ} {R : ℝ}
    (hsupp : support h ⊆ closedBall (0 : ℂ) R) (m : ℕ) :
    support ((mollifyBump m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) ⊆
      closedBall (0 : ℂ) (max R 0 + 1) := by
  intro z hz
  by_contra hnot
  apply hz
  refine integral_eq_zero_of_ae (.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ closedBall (0 : ℂ) (1 / (m + 1 : ℝ))
  · have hzt : z - t ∉ closedBall (0 : ℂ) R := by
      intro hmem; apply hnot
      rw [mem_closedBall_zero_iff] at ht hmem ⊢
      have hm1 : (1 : ℝ) / (m + 1 : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
      have htri : ‖z‖ ≤ ‖z - t‖ + ‖t‖ := by simpa using norm_add_le (z - t) t
      linarith [le_max_left R 0]
    have hz0 : h (z - t) = 0 := notMem_support.mp fun h0 ↦ hzt (hsupp h0)
    simp [hz0]
  · have ht0 : (mollifyBump m).normed volume t = 0 := by
      rw [ContDiffBump.normed_def, div_eq_zero_iff]; left
      refine (mollifyBump m).zero_of_le_dist ?_
      rw [mem_closedBall_zero_iff, not_le] at ht
      simpa [dist_zero_right] using ht.le
    simp [ht0]

section TranslationEquivariance

theorem cauchyTransform_comp_add_right {f : ℂ → ℂ} (a w : ℂ) :
    cauchyTransform (fun z ↦ f (z + a)) w = cauchyTransform f (w + a) := by
  simp only [cauchyTransform_apply]
  congr 1
  have h := integral_add_right_eq_self (μ := (volume : Measure ℂ))
    (fun z ↦ (w + a - z)⁻¹ • f z) a
  rw [← h]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  have heq : w - z = w + a - (z + a) := by ring
  rw [heq]

private theorem wirtingerDeriv_comp_add_right {u : ℂ → ℂ} (a w : ℂ) :
    wirtingerDeriv (fun z ↦ u (z + a)) w 1 = wirtingerDeriv u (w + a) 1 := by
  rw [wirtingerDeriv_apply, wirtingerDeriv_apply, fderiv_comp_add_right a]

private theorem exists_smooth_approx_Lp4 (u : Lp ℂ (4 : ℝ≥0∞) volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : ℂ → ℂ) (hf : ContDiff ℝ (∞ : ℕ∞ω) f) (hfc : HasCompactSupport f),
      ‖(hf.continuous.memLp_of_hasCompactSupport hfc (p := 4) (μ := volume)).toLp f - u‖ <
        ε := by
  have hlim_trunc : Tendsto
      (fun k : ℕ ↦ eLpNorm ((closedBall (0 : ℂ) (k : ℝ)).indicator (u : ℂ → ℂ) - (u : ℂ → ℂ))
        4 volume) atTop (𝓝 0) := by
    have h4 : (4 : ℝ≥0∞) ≠ 0 := by norm_num
    have h4t : (4 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
    set u₀ : ℂ → ℂ := (Lp.memLp u).aestronglyMeasurable.mk u
    have hu₀_sm : StronglyMeasurable u₀ := (Lp.memLp u).aestronglyMeasurable.stronglyMeasurable_mk
    have hu₀_ae : (u : ℂ → ℂ) =ᵐ[volume] u₀ := (Lp.memLp u).aestronglyMeasurable.ae_eq_mk
    have hm_sub : ∀ k : ℕ,
        MemLp ((closedBall (0 : ℂ) (k : ℝ)).indicator u₀ - u₀) 4 volume :=
      fun k ↦ (((Lp.memLp u).ae_eq hu₀_ae).indicator (s := closedBall (0 : ℂ) (k : ℝ))
        measurableSet_closedBall.nullMeasurableSet).sub ((Lp.memLp u).ae_eq hu₀_ae)
    have hl : Tendsto
        (fun k : ℕ ↦ ∫⁻ z, ‖((closedBall (0 : ℂ) (k : ℝ)).indicator u₀ z -
          u₀ z)‖ₑ ^ (4 : ℝ) ∂volume) atTop (𝓝 0) := by
      have h0 : ∫⁻ _ : ℂ, (0 : ℝ≥0∞) ∂volume = 0 := lintegral_zero
      rw [← h0]
      refine tendsto_lintegral_of_dominated_convergence
        (bound := fun z ↦ ‖u₀ z‖ₑ ^ (4 : ℝ)) ?_ ?_ ?_ ?_
      · intro k
        exact ((hu₀_sm.measurable.indicator measurableSet_closedBall).sub
          hu₀_sm.measurable).eNorm.pow_const (4 : ℝ)
      · intro k
        refine .of_forall fun z ↦ ?_
        by_cases hz : z ∈ closedBall (0 : ℂ) (k : ℝ)
        · simp [indicator_of_mem hz]
        · simp [indicator_of_notMem hz]
      · have hmem := ((Lp.memLp u).ae_eq hu₀_ae).eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h4 h4t hu₀_sm.aestronglyMeasurable] at hmem
        simpa [ENNReal.toReal_ofNat] using
          ((ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 4)).mp hmem).ne
      · refine .of_forall fun z ↦ ?_
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_ge ‖z‖
        filter_upwards [eventually_ge_atTop N] with k hk
        have hz : z ∈ closedBall (0 : ℂ) (k : ℝ) := by
          rw [mem_closedBall_zero_iff]
          exact hN.trans (Nat.cast_le.mpr hk)
        simp [indicator_of_mem hz]
    have hrpow :=
      (ENNReal.continuous_rpow_const (y := (1 / 4 : ℝ))).continuousAt.tendsto.comp hl
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hrpow
    refine hrpow.congr fun k ↦ ?_
    simp only [Function.comp_def]
    have hae_k : ((closedBall (0 : ℂ) (k : ℝ)).indicator (u : ℂ → ℂ) - (u : ℂ → ℂ)) =ᵐ[volume]
        ((closedBall (0 : ℂ) (k : ℝ)).indicator u₀ - u₀) := by
      filter_upwards [hu₀_ae] with z hz
      simp only [Pi.sub_apply]
      by_cases hmem : z ∈ closedBall (0 : ℂ) (k : ℝ)
      · simp [indicator_of_mem hmem, hz]
      · simp [indicator_of_notMem hmem, hz]
    rw [eLpNorm_congr_ae hae_k,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal h4 h4t (hm_sub k).aestronglyMeasurable]
    simp [ENNReal.toReal_ofNat]
  have hlim_real : Tendsto
      (fun k : ℕ ↦ (eLpNorm ((closedBall (0 : ℂ) (k : ℝ)).indicator (u : ℂ → ℂ) -
        (u : ℂ → ℂ)) 4 volume).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim_trunc
  obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.mp hlim_real) (ε / 2) (half_pos hε)).exists
  have hk_lt : (eLpNorm ((closedBall (0 : ℂ) (k : ℝ)).indicator (u : ℂ → ℂ) -
      (u : ℂ → ℂ)) 4 volume).toReal < ε / 2 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hk; exact hk
  set v : ℂ → ℂ := (closedBall (0 : ℂ) (k : ℝ)).indicator (u : ℂ → ℂ)
  have hv_mem : MemLp v 4 volume :=
    (Lp.memLp u).indicator measurableSet_closedBall.nullMeasurableSet
  have hv_int : Integrable v volume := by
    have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) (k : ℝ))) :=
      isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
    exact (integrable_indicator_iff measurableSet_closedBall).2
      (((Lp.memLp u).restrict _).integrable (by norm_num))
  have hmoll := tendsto_eLpNorm_normed_convolution_sub ENNReal.ofNat_ne_top
    tendsto_mollifyBump_rOut hv_mem
  have hmoll_real : Tendsto
      (fun m ↦ (eLpNorm
        ((mollifyBump m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v - v)
        4 volume).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hmoll
  obtain ⟨m, hm⟩ := ((Metric.tendsto_nhds.mp hmoll_real) (ε / 2) (half_pos hε)).exists
  have hm_lt : (eLpNorm
      ((mollifyBump m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v - v)
      4 volume).toReal < ε / 2 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hm; exact hm
  set f : ℂ → ℂ := (mollifyBump m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v
  have hf : ContDiff ℝ (∞ : ℕ∞ω) f :=
    ((mollifyBump m).hasCompactSupport_normed).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) ((mollifyBump m).contDiff_normed) hv_int.locallyIntegrable
  have hfc : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (max (k : ℝ) 0 + 1))
      (support_mollifyBump_convolution_subset support_indicator_subset m)
  refine ⟨f, hf, hfc, ?_⟩
  have hfm := hf.continuous.memLp_of_hasCompactSupport hfc (p := 4) (μ := volume)
  calc ‖hfm.toLp f - u‖
      = ‖(hfm.toLp f - hv_mem.toLp v) + (hv_mem.toLp v - u)‖ := by abel_nf
    _ ≤ ‖hfm.toLp f - hv_mem.toLp v‖ + ‖hv_mem.toLp v - u‖ := norm_add_le _ _
    _ = (eLpNorm (f - v) 4 volume).toReal + (eLpNorm (v - (u : ℂ → ℂ)) 4 volume).toReal := by
        congr 1
        · rw [Lp.norm_def]
          congr 1; refine eLpNorm_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (hfm.toLp f) (hv_mem.toLp v),
            hfm.coeFn_toLp, hv_mem.coeFn_toLp] with z h1 h2 h3
          simp only [Pi.sub_apply] at h1 ⊢; rw [h1, h2, h3]
        · rw [Lp.norm_def]
          congr 1; refine eLpNorm_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (hv_mem.toLp v) u, hv_mem.coeFn_toLp] with z h1 h2
          simp only [Pi.sub_apply] at h1 ⊢; rw [h1, h2]
    _ < ε / 2 + ε / 2 := add_lt_add hm_lt hk_lt
    _ = ε := add_halves ε

/-- The $L^4$ Beurling transform commutes with planar translations. -/
theorem beurlingT4_translateLp (a : ℂ) (u : Lp ℂ (4 : ℝ≥0∞) volume) :
    beurlingT4 ((volume : Measure ℂ).translateLp 4 a u) =
      (volume : Measure ℂ).translateLp 4 a (beurlingT4 u) := by
  have hsmooth : ∀ (f : ℂ → ℂ) (hf : ContDiff ℝ (∞ : ℕ∞ω) f) (hfc : HasCompactSupport f),
      beurlingT4 ((volume : Measure ℂ).translateLp 4 a
        ((hf.continuous.memLp_of_hasCompactSupport hfc (p := 4) (μ := volume)).toLp f)) =
      (volume : Measure ℂ).translateLp 4 a (beurlingT4
        ((hf.continuous.memLp_of_hasCompactSupport hfc (p := 4) (μ := volume)).toLp f)) := by
    intro f hf hfc
    set fa : ℂ → ℂ := fun z ↦ f (z + a)
    have hfa : ContDiff ℝ (∞ : ℕ∞ω) fa := hf.comp (contDiff_id.add contDiff_const)
    have hfac : HasCompactSupport fa :=
      show HasCompactSupport (f ∘ Homeomorph.addRight a) from
        hfc.comp_homeomorph (Homeomorph.addRight a)
    have hfm := hf.continuous.memLp_of_hasCompactSupport hfc (p := 4) (μ := volume)
    have hfam := hfa.continuous.memLp_of_hasCompactSupport hfac (p := 4) (μ := volume)
    have htr : (volume : Measure ℂ).translateLp 4 a (hfm.toLp f) = hfam.toLp fa := by
      apply Lp.ext
      filter_upwards [hfm.coeFn_translateLp_toLp a, hfam.coeFn_toLp] with z h1 h2
      rw [h1, h2]
    rw [htr]
    have hae1 := hfc.wirtingerDeriv_cauchyTransform_ae_eq_beurlingLp hf (p := 4)
      (by norm_num) ENNReal.ofNat_ne_top
    have hae2 := hfac.wirtingerDeriv_cauchyTransform_ae_eq_beurlingLp hfa (p := 4)
      (by norm_num) ENNReal.ofNat_ne_top
    apply Lp.ext
    filter_upwards [hae2, Measure.coeFn_translateLp (mu := (volume : Measure ℂ)) a
        (beurlingT4 (hfm.toLp f)),
      (measurePreserving_add_right (volume : Measure ℂ) a).quasiMeasurePreserving.ae_eq_comp
        hae1] with z h1 h2 h3
    simp only [Function.comp_apply] at h2 h3
    rw [h2, beurlingT4_def, ← h1, ← h3]
    have hP : cauchyTransform fa = fun w ↦ cauchyTransform f (w + a) :=
      funext fun w ↦ cauchyTransform_comp_add_right a w
    rw [hP, wirtingerDeriv_comp_add_right]
  rw [← sub_eq_zero, ← norm_eq_zero]
  refine le_antisymm ?_ (norm_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  set C := 2 * ‖beurlingT4‖ + 1
  have hC : 0 < C := by positivity
  obtain ⟨f, hf, hfc, hfu⟩ := exists_smooth_approx_Lp4 u (div_pos hε hC)
  set v := (hf.continuous.memLp_of_hasCompactSupport hfc (p := 4) (μ := volume)).toLp f
  have hsplit : beurlingT4 ((volume : Measure ℂ).translateLp 4 a u) -
      (volume : Measure ℂ).translateLp 4 a (beurlingT4 u) =
      beurlingT4 ((volume : Measure ℂ).translateLp 4 a (u - v)) -
        (volume : Measure ℂ).translateLp 4 a (beurlingT4 (u - v)) := by
    rw [map_sub, map_sub, map_sub, map_sub, hsmooth f hf hfc]; abel
  rw [hsplit]
  calc ‖beurlingT4 ((volume : Measure ℂ).translateLp 4 a (u - v)) -
          (volume : Measure ℂ).translateLp 4 a (beurlingT4 (u - v))‖
      ≤ ‖beurlingT4 ((volume : Measure ℂ).translateLp 4 a (u - v))‖ +
          ‖(volume : Measure ℂ).translateLp 4 a (beurlingT4 (u - v))‖ := norm_sub_le _ _
    _ ≤ ‖beurlingT4‖ * ‖(volume : Measure ℂ).translateLp 4 a (u - v)‖ +
          ‖beurlingT4 (u - v)‖ := by
        gcongr
        · exact ContinuousLinearMap.le_opNorm _ _
        · rw [LinearIsometryEquiv.norm_map]
    _ ≤ ‖beurlingT4‖ * ‖u - v‖ + ‖beurlingT4‖ * ‖u - v‖ := by
        rw [LinearIsometryEquiv.norm_map]
        gcongr
        exact ContinuousLinearMap.le_opNorm _ _
    _ = (2 * ‖beurlingT4‖) * ‖v - u‖ := by rw [norm_sub_rev]; ring
    _ ≤ C * ‖v - u‖ := by gcongr; dsimp only [C]; linarith
    _ ≤ C * (ε / C) := mul_le_mul_of_nonneg_left hfu.le hC.le
    _ = ε := mul_div_cancel₀ ε hC.ne'

end TranslationEquivariance

section DifferenceQuotientsAndSmoothness

/-- Real difference quotient of an $L^4$ class along direction `v` with real step `t`. -/
noncomputable def diffQuotLp4 (v : ℂ) (t : ℝ) (u : Lp ℂ (4 : ℝ≥0∞) (volume : Measure ℂ)) :
    Lp ℂ (4 : ℝ≥0∞) (volume : Measure ℂ) :=
  (t⁻¹ : ℝ) • ((volume : Measure ℂ).translateLp 4 (t • v) u - u)

theorem coeFn_diffQuotLp4 (v : ℂ) (t : ℝ) (u : Lp ℂ (4 : ℝ≥0∞) (volume : Measure ℂ)) :
    (diffQuotLp4 v t u : ℂ → ℂ) =ᵐ[volume] fun z ↦ t⁻¹ • (u (z + t • v) - u z) := by
  filter_upwards [Lp.coeFn_smul (t⁻¹ : ℝ) ((volume : Measure ℂ).translateLp 4 (t • v) u - u),
    Lp.coeFn_sub ((volume : Measure ℂ).translateLp 4 (t • v) u) u,
    Measure.coeFn_translateLp (mu := (volume : Measure ℂ)) (t • v) u] with z h1 h2 h3
  simp only [diffQuotLp4, Pi.smul_apply, Pi.sub_apply, Function.comp_apply] at h1 h2 h3 ⊢
  rw [h1, h2, h3]

theorem beurlingT4_diffQuotLp4 (v : ℂ) (t : ℝ) (u : Lp ℂ (4 : ℝ≥0∞) (volume : Measure ℂ)) :
    beurlingT4 (diffQuotLp4 v t u) = diffQuotLp4 v t (beurlingT4 u) := by
  simp only [diffQuotLp4, ContinuousLinearMap.map_smul_of_tower, map_sub, beurlingT4_translateLp]

/-- Uniform convergence of real difference quotients for any smooth compactly supported
function. -/
theorem tendsto_uniform_diffQuot_of_contDiff {f : ℂ → ℂ} (hf : ContDiff ℝ (∞ : ℕ∞ω) f)
    (hfc : HasCompactSupport f) (v : ℂ) :
    ∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, t ≠ 0 → |t| < δ → ∀ z : ℂ,
      ‖t⁻¹ • (f (z + t • v) - f z) - fderiv ℝ f z v‖ ≤ ε := by
  intro ε hε
  have h1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hcont : Continuous (fun z ↦ fderiv ℝ f z v) :=
    (h1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcs : HasCompactSupport (fun z ↦ fderiv ℝ f z v) :=
    (hfc.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ ↦ L v) rfl
  have hunif : UniformContinuous (fun z ↦ fderiv ℝ f z v) :=
    hcs.uniformContinuous_of_continuous hcont
  rw [Metric.uniformContinuous_iff] at hunif
  obtain ⟨η, hη, hη_spec⟩ := hunif ε hε
  refine ⟨η / (‖v‖ + 1), by positivity, fun t ht hlt z ↦ ?_⟩
  let φ : ℝ → ℂ := fun s ↦ f (z + s • v) - s • fderiv ℝ f z v
  have hφ_deriv : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivWithinAt φ (fderiv ℝ f (z + s • v) v - fderiv ℝ f z v) (uIcc 0 t) s := by
    intro s _
    have hlin : HasDerivAt (fun r : ℝ ↦ z + r • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add z
    have hcomp : HasDerivAt (fun r : ℝ ↦ f (z + r • v)) (fderiv ℝ f (z + s • v) v) s :=
      (h1.differentiable one_ne_zero (z + s • v)).hasFDerivAt.comp_hasDerivAt s hlin
    have hsub : HasDerivAt (fun r : ℝ ↦ r • fderiv ℝ f z v) (fderiv ℝ f z v) s := by
      simpa using (hasDerivAt_id s).smul_const (fderiv ℝ f z v)
    exact (hcomp.sub hsub).hasDerivWithinAt
  have hφ_bnd : ∀ s ∈ uIcc (0 : ℝ) t, ‖fderiv ℝ f (z + s • v) v - fderiv ℝ f z v‖ ≤ ε := by
    intro s hs
    have hs_abs : |s| ≤ |t| := by
      rw [mem_uIcc] at hs
      rcases hs with ⟨h0, hst⟩ | ⟨hst, h0⟩
      · rw [abs_of_nonneg h0]; exact hst.trans (le_abs_self t)
      · rw [abs_of_nonpos h0, abs_of_nonpos (hst.trans h0)]; linarith
    have hdist : dist (z + s • v) z < η := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      calc |s| * ‖v‖ ≤ |t| * ‖v‖ := mul_le_mul_of_nonneg_right hs_abs (norm_nonneg _)
        _ ≤ |t| * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < (η / (‖v‖ + 1)) * (‖v‖ + 1) := mul_lt_mul_of_pos_right hlt (by positivity)
        _ = η := div_mul_cancel₀ η (by positivity)
    rw [← dist_eq_norm]
    exact (hη_spec hdist).le
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ_deriv hφ_bnd
    (convex_uIcc 0 t) left_mem_uIcc right_mem_uIcc
  have hφ0 : φ t - φ 0 = f (z + t • v) - f z - t • fderiv ℝ f z v := by
    simp [φ]; abel
  rw [hφ0, sub_zero, Real.norm_eq_abs] at hmvt
  have hfact : t⁻¹ • (f (z + t • v) - f z) - fderiv ℝ f z v =
      t⁻¹ • (f (z + t • v) - f z - t • fderiv ℝ f z v) := by
    rw [smul_sub (t⁻¹) (f (z + t • v) - f z) (t • fderiv ℝ f z v), inv_smul_smul₀ ht]
  rw [hfact, norm_smul, Real.norm_eq_abs, abs_inv]
  calc |t|⁻¹ * ‖f (z + t • v) - f z - t • fderiv ℝ f z v‖
      ≤ |t|⁻¹ * (ε * |t|) := mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (abs_nonneg t))
    _ = ε := by field_simp [abs_ne_zero.mpr ht]

/-- Convergence in $L^4$ of real difference quotients for any smooth compactly supported
function. -/
theorem tendsto_diffQuotLp4_of_contDiff {f : ℂ → ℂ} (hf : ContDiff ℝ (∞ : ℕ∞ω) f)
    (hfc : HasCompactSupport f) (v : ℂ) :
    Tendsto (fun t : ℝ ↦ diffQuotLp4 v t
        ((hf.continuous.memLp_of_hasCompactSupport hfc (p := 4) (μ := volume)).toLp f))
      (𝓝[≠] 0)
      (𝓝 ((((hf.of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply
        continuous_const |>.memLp_of_hasCompactSupport
        ((hfc.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ ↦ L v) rfl)
        (p := 4) (μ := volume)).toLp (fun z ↦ fderiv ℝ f z v))) := by
  set df : ℂ → ℂ := fun z ↦ fderiv ℝ f z v
  have hdf_cont : Continuous df :=
    ((hf.of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdf_cs : HasCompactSupport df :=
    (hfc.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ ↦ L v) rfl
  have hfm := hf.continuous.memLp_of_hasCompactSupport hfc (p := 4) (μ := volume)
  have hdfm := hdf_cont.memLp_of_hasCompactSupport hdf_cs (p := 4) (μ := volume)
  obtain ⟨R₀, hR₀⟩ := hfc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  set R := max R₀ 0 + ‖v‖ + 1
  have hmBall : NullMeasurableSet (closedBall (0 : ℂ) R) volume :=
    measurableSet_closedBall.nullMeasurableSet
  set V4 : ℝ := (volume (closedBall (0 : ℂ) R)).toReal ^ (1 / 4 : ℝ) + 1
  have hV4 : 0 < V4 := by positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_spec⟩ := tendsto_uniform_diffQuot_of_contDiff hf hfc v (ε / V4)
    (div_pos hε hV4)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min δ 1, lt_min hδ one_pos, fun t ht hne ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at ht
  have htδ : |t| < δ := ht.trans_le (min_le_left _ _)
  have ht1 : |t| < 1 := ht.trans_le (min_le_right _ _)
  rw [dist_eq_norm, Lp.norm_def]
  have hae : ((diffQuotLp4 v t (hfm.toLp f) - hdfm.toLp df : Lp ℂ (4 : ℝ≥0∞) volume) : ℂ → ℂ)
      =ᵐ[volume] fun z ↦ t⁻¹ • (f (z + t • v) - f z) - df z := by
    filter_upwards [Lp.coeFn_sub (diffQuotLp4 v t (hfm.toLp f)) (hdfm.toLp df),
      coeFn_diffQuotLp4 v t (hfm.toLp f), hfm.coeFn_toLp,
      (measurePreserving_add_right (volume : Measure ℂ) (t • v)).quasiMeasurePreserving.ae_eq_comp
        hfm.coeFn_toLp,
      hdfm.coeFn_toLp] with z h1 h2 h3 h4 h5
    simp only [Pi.sub_apply, Function.comp_apply] at h1 h4 ⊢
    rw [h1, h2, h3, h4, h5]
  rw [eLpNorm_congr_ae hae]
  have hle : eLpNorm (fun z ↦ t⁻¹ • (f (z + t • v) - f z) - df z) 4 volume ≤
      eLpNorm ((closedBall (0 : ℂ) R).indicator (fun _ ↦ ε / V4)) 4 volume := by
    have hmeas : AEStronglyMeasurable (fun z ↦ t⁻¹ • (f (z + t • v) - f z) - df z) volume := by
      have hf_c := hf.continuous
      fun_prop
    refine eLpNorm_mono_ae hmeas (.of_forall fun z ↦ ?_)
    by_cases hmem : z ∈ closedBall (0 : ℂ) R
    · rw [indicator_of_mem hmem, Real.norm_of_nonneg (by positivity)]
      exact hδ_spec t hne htδ z
    · have hz_out : z ∉ closedBall (0 : ℂ) R₀ := fun h ↦ hmem (by
        rw [mem_closedBall_zero_iff] at h ⊢
        have : 0 ≤ ‖v‖ := norm_nonneg v; linarith [le_max_left R₀ 0])
      have hzt_out : z + t • v ∉ closedBall (0 : ℂ) R₀ := fun h ↦ hmem (by
        rw [mem_closedBall_zero_iff] at h ⊢
        have htri : ‖z‖ ≤ ‖z + t • v‖ + ‖t • v‖ := by
          simpa using norm_sub_le (z + t • v) (t • v)
        rw [norm_smul, Real.norm_eq_abs] at htri
        have htv : |t| * ‖v‖ ≤ ‖v‖ := by nlinarith [norm_nonneg v]
        linarith [le_max_left R₀ 0])
      have hf1 : f z = 0 := notMem_support.mp fun h ↦ hz_out (hR₀ (subset_tsupport f h))
      have hf2 : f (z + t • v) = 0 :=
        notMem_support.mp fun h ↦ hzt_out (hR₀ (subset_tsupport f h))
      have hdf0 : df z = 0 := by
        have hsub : support df ⊆ closedBall (0 : ℂ) R₀ := by
          refine (subset_tsupport df).trans ?_
          have : tsupport df ⊆ tsupport (fderiv ℝ f) :=
            tsupport_comp_subset (f := fderiv ℝ f) (g := fun L : ℂ →L[ℝ] ℂ ↦ L v) rfl
          exact this.trans ((tsupport_fderiv_subset ℝ).trans hR₀)
        exact notMem_support.mp fun h ↦ hz_out (hsub h)
      rw [hf1, hf2, hdf0, indicator_of_notMem hmem]; simp
  have hind : eLpNorm ((closedBall (0 : ℂ) R).indicator (fun _ ↦ ε / V4)) 4 volume =
      ENNReal.ofReal (ε / V4) * (volume (closedBall (0 : ℂ) R)) ^ (1 / 4 : ℝ) := by
    rw [eLpNorm_indicator_const (p := (4 : ℝ≥0∞)) hmBall (by norm_num) ENNReal.ofNat_ne_top,
      Real.eNorm_eq_ofReal (by positivity)]
    norm_num
  have hfin : ENNReal.ofReal (ε / V4) * (volume (closedBall (0 : ℂ) R)) ^ (1 / 4 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_closedBall_lt_top.ne)
  calc (eLpNorm (fun z ↦ t⁻¹ • (f (z + t • v) - f z) - df z) 4 volume).toReal
      ≤ (ENNReal.ofReal (ε / V4) * (volume (closedBall (0 : ℂ) R)) ^ (1 / 4 : ℝ)).toReal :=
        ENNReal.toReal_mono hfin (hle.trans_eq hind)
    _ = (ε / V4) * (volume (closedBall (0 : ℂ) R)).toReal ^ (1 / 4 : ℝ) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_rpow]
    _ < (ε / V4) * V4 := by
        refine mul_lt_mul_of_pos_left ?_ (div_pos hε hV4)
        dsimp only [V4]; linarith
    _ = ε := div_mul_cancel₀ ε hV4.ne'

/-- Uniform pointwise bound on difference quotients of a compactly supported continuous map. -/
theorem exists_bound_diffQuot {a : ℂ → ℂ} (ha : Continuous a) (hac : HasCompactSupport a)
    (v : ℂ) (t : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, ‖t⁻¹ • (a (z + t • v) - a z)‖ ≤ M := by
  obtain ⟨M, hM⟩ := ha.bounded_above_of_compact_support hac
  refine ⟨2 * max M 0 * |t|⁻¹, by positivity, fun z ↦ ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_inv]
  have h1 : ‖a (z + t • v) - a z‖ ≤ 2 * max M 0 :=
    (norm_sub_le _ _).trans (by linarith [hM (z + t • v), hM z, le_max_left M 0])
  calc |t|⁻¹ * ‖a (z + t • v) - a z‖ ≤ |t|⁻¹ * (2 * max M 0) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 * max M 0 * |t|⁻¹ := mul_comm _ _

/-- Product of the real difference quotient of `a ∈ C_c` with the translated $L^4$ class `u`. -/
noncomputable def mulDiffQuotLp4 {a : ℂ → ℂ} (ha : Continuous a) (hac : HasCompactSupport a)
    (v : ℂ) (t : ℝ) (u : Lp ℂ (4 : ℝ≥0∞) (volume : Measure ℂ)) :
    Lp ℂ (4 : ℝ≥0∞) (volume : Measure ℂ) :=
  mulLp4CLM (fun z ↦ t⁻¹ • (a (z + t • v) - a z))
    (by fun_prop)
    (exists_bound_diffQuot ha hac v t).choose_spec.1
    (.of_forall (exists_bound_diffQuot ha hac v t).choose_spec.2)
    ((volume : Measure ℂ).translateLp 4 (t • v) u)

theorem coeFn_mulDiffQuotLp4 {a : ℂ → ℂ} (ha : Continuous a) (hac : HasCompactSupport a)
    (v : ℂ) (t : ℝ) (u : Lp ℂ (4 : ℝ≥0∞) (volume : Measure ℂ)) :
    (mulDiffQuotLp4 ha hac v t u : ℂ → ℂ) =ᵐ[volume]
      fun z ↦ (t⁻¹ • (a (z + t • v) - a z)) *
        ((volume : Measure ℂ).translateLp 4 (t • v) u : ℂ → ℂ) z :=
  coeFn_mulLp4CLM _ _ _ _ _

/-- Product rule for $L^4$ difference quotients of `(a : ℂ → ℂ) * u` with `a ∈ C_c^∞` and
`u ∈ L⁴`. -/
theorem tendsto_mulLp4_diffQuot {a : ℂ → ℂ} (ha : ContDiff ℝ (∞ : ℕ∞ω) a)
    (hac : HasCompactSupport a) (v : ℂ) (u : Lp ℂ (4 : ℝ≥0∞) (volume : Measure ℂ)) :
    let da : ℂ → ℂ := fun z ↦ fderiv ℝ a z v
    have hda_cont : Continuous da :=
      ((ha.of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hda_cs : HasCompactSupport da :=
      (hac.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ ↦ L v) rfl
    have hda_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖da z‖ ≤ M := by
      obtain ⟨M, hM⟩ := hda_cont.bounded_above_of_compact_support hda_cs
      exact ⟨max M 0, le_max_right _ _, fun z ↦ (hM z).trans (le_max_left _ _)⟩
    Tendsto (fun t : ℝ ↦ mulDiffQuotLp4 ha.continuous hac v t u) (𝓝[≠] 0)
      (𝓝 (mulLp4CLM da hda_cont.aestronglyMeasurable hda_bdd.choose_spec.1
        (.of_forall hda_bdd.choose_spec.2) u)) := by
  intro da hda_cont hda_cs hda_bdd
  set M := hda_bdd.choose
  have hM0 : 0 ≤ M := hda_bdd.choose_spec.1
  have hMb : ∀ z, ‖da z‖ ≤ M := hda_bdd.choose_spec.2
  have htr_lim : Tendsto (fun t : ℝ ↦ (volume : Measure ℂ).translateLp 4 (t • v) u)
      (𝓝[≠] 0) (𝓝 u) := by
    have hc : Continuous (fun t : ℝ ↦ (volume : Measure ℂ).translateLp 4 (t • v) u) :=
      (Measure.continuous_translateLp ENNReal.ofNat_ne_top u).comp
        (continuous_id.smul continuous_const)
    have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    simpa [Measure.translateLp_zero] using h0
  rw [Metric.tendsto_nhds]
  intro ε hε
  set C1 := ‖u‖ + 1
  have hC1 : 0 < C1 := by positivity
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := tendsto_uniform_diffQuot_of_contDiff ha hac v (ε / (4 * C1))
    (by positivity)
  have htr_ev := (Metric.tendsto_nhds.mp htr_lim) (min 1 (ε / (4 * (M + 1)))) (by positivity)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at htr_ev ⊢
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := htr_ev
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hne ↦ ?_⟩
  have ht1 : |t| < δ₁ := by
    rw [Real.dist_eq, sub_zero] at ht; exact ht.trans_le (min_le_left _ _)
  have ht2 := hδ₂_spec (ht.trans_le (min_le_right _ _)) hne
  rw [dist_eq_norm] at ht2 ⊢
  set tu : Lp ℂ (4 : ℝ≥0∞) (volume : Measure ℂ) := (volume : Measure ℂ).translateLp 4 (t • v) u
  set dtu : Lp ℂ (4 : ℝ≥0∞) (volume : Measure ℂ) := tu - u
  have htu_norm : ‖tu‖ = ‖u‖ := LinearIsometryEquiv.norm_map _ u
  have hdiff_ae : ∀ᵐ z ∂volume,
      ‖((t⁻¹ • (a (z + t • v) - a z)) * (tu : ℂ → ℂ) z) - da z * (u : ℂ → ℂ) z‖ ≤
      (ε / (4 * C1)) * ‖(tu : ℂ → ℂ) z‖ + M * ‖(dtu : ℂ → ℂ) z‖ := by
    filter_upwards [Lp.coeFn_sub tu u] with z hz
    simp only [Pi.sub_apply] at hz
    have hsplit : (t⁻¹ • (a (z + t • v) - a z)) * (tu : ℂ → ℂ) z - da z * (u : ℂ → ℂ) z =
        (t⁻¹ • (a (z + t • v) - a z) - da z) * (tu : ℂ → ℂ) z +
        da z * ((tu : ℂ → ℂ) z - (u : ℂ → ℂ) z) := by ring
    rw [hsplit, ← hz]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hδ₁_spec t hne ht1 z) (norm_nonneg _)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hMb z) (norm_nonneg _)
  set lhsLp := mulDiffQuotLp4 ha.continuous hac v t u
  have hsub_ae : ((lhsLp - mulLp4CLM da hda_cont.aestronglyMeasurable hM0 (.of_forall hMb) u :
      Lp ℂ (4 : ℝ≥0∞) volume) : ℂ → ℂ) =ᵐ[volume]
      fun z ↦ (t⁻¹ • (a (z + t • v) - a z)) * (tu : ℂ → ℂ) z - da z * (u : ℂ → ℂ) z := by
    filter_upwards [Lp.coeFn_sub lhsLp (mulLp4CLM da hda_cont.aestronglyMeasurable hM0
        (.of_forall hMb) u),
      coeFn_mulDiffQuotLp4 ha.continuous hac v t u,
      coeFn_mulLp4CLM da hda_cont.aestronglyMeasurable hM0 (.of_forall hMb) u] with z h1 h2 h3
    simp only [Pi.sub_apply] at h1 ⊢; rw [h1, h2, h3]
  rw [Lp.norm_def, eLpNorm_congr_ae hsub_ae]
  have hle_sum : eLpNorm (fun z ↦ (t⁻¹ • (a (z + t • v) - a z)) * (tu : ℂ → ℂ) z -
        da z * (u : ℂ → ℂ) z) 4 volume ≤
      ENNReal.ofReal (ε / (4 * C1)) * eLpNorm (tu : ℂ → ℂ) 4 volume +
        ENNReal.ofReal M * eLpNorm (dtu : ℂ → ℂ) 4 volume := by
    set f₁ : ℂ → ℝ := (ε / (4 * C1)) • fun z ↦ ‖(tu : ℂ → ℂ) z‖
    set f₂ : ℂ → ℝ := M • fun z ↦ ‖(dtu : ℂ → ℂ) z‖
    calc eLpNorm _ 4 volume
        ≤ eLpNorm (f₁ + f₂) 4 volume := by
          refine eLpNorm_mono_ae ((Lp.memLp (lhsLp - _)).aestronglyMeasurable.congr hsub_ae) ?_
          filter_upwards [hdiff_ae] with z hz
          simpa [f₁, f₂, Real.norm_of_nonneg (by positivity :
            0 ≤ (ε / (4 * C1)) * ‖(tu : ℂ → ℂ) z‖ + M * ‖(dtu : ℂ → ℂ) z‖)] using hz
      _ ≤ eLpNorm f₁ 4 volume + eLpNorm f₂ 4 volume :=
          eLpNorm_add_le (f := f₁) (g := f₂) (by norm_num)
      _ = ENNReal.ofReal (ε / (4 * C1)) * eLpNorm (tu : ℂ → ℂ) 4 volume +
            ENNReal.ofReal M * eLpNorm (dtu : ℂ → ℂ) 4 volume := by
          congr 1
          · have h1 := eLpNorm_const_smul (c := ε / (4 * C1))
              (f := fun z ↦ ‖(tu : ℂ → ℂ) z‖) (p := 4) (μ := volume)
            simpa [f₁, Real.eNorm_eq_ofReal (by positivity : 0 ≤ ε / (4 * C1)),
              eLpNorm_norm _ (Lp.memLp tu).aestronglyMeasurable] using h1
          · have h2 := eLpNorm_const_smul (c := M)
              (f := fun z ↦ ‖(dtu : ℂ → ℂ) z‖) (p := 4) (μ := volume)
            simpa [f₂, Real.eNorm_eq_ofReal hM0,
              eLpNorm_norm _ (Lp.memLp dtu).aestronglyMeasurable] using h2
  have hfin1 : ENNReal.ofReal (ε / (4 * C1)) * eLpNorm (tu : ℂ → ℂ) 4 volume ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp tu).eLpNorm_lt_top.ne
  have hfin2 : ENNReal.ofReal M * eLpNorm (dtu : ℂ → ℂ) 4 volume ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp dtu).eLpNorm_lt_top.ne
  calc (eLpNorm _ 4 volume).toReal
      ≤ (ENNReal.ofReal (ε / (4 * C1)) * eLpNorm (tu : ℂ → ℂ) 4 volume +
          ENNReal.ofReal M * eLpNorm (dtu : ℂ → ℂ) 4 volume).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hle_sum
    _ = (ε / (4 * C1)) * ‖tu‖ + M * ‖dtu‖ := by
        rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hM0,
          ← Lp.norm_def, ← Lp.norm_def]
    _ < ε / 4 + ε / 4 := by
        rw [htu_norm]
        refine add_lt_add ?_ ?_
        · calc (ε / (4 * C1)) * ‖u‖ < (ε / (4 * C1)) * C1 := by
                refine mul_lt_mul_of_pos_left ?_ (by positivity)
                dsimp only [C1]; linarith
            _ = ε / 4 := by field_simp [hC1.ne']
        · have hlt2 : ‖dtu‖ < ε / (4 * (M + 1)) := ht2.trans_le (min_le_right _ _)
          calc M * ‖dtu‖
              ≤ M * (ε / (4 * (M + 1))) := mul_le_mul_of_nonneg_left hlt2.le hM0
            _ < (M + 1) * (ε / (4 * (M + 1))) := by
                refine mul_lt_mul_of_pos_right (by linarith) (by positivity)
            _ = ε / 4 := by field_simp
    _ < ε := by linarith

/-- Key $L^4$ difference-quotient bootstrap: if `μ ∈ C_c^∞` has `‖μ‖_∞ ≤ beltramiEps` and
`diffQuotLp4 v t g → g_v` in $L^4$, then `diffQuotLp4 v t ((I - M_μ T_4)⁻¹ g)` converges in
$L^4$ to `(I - M_μ T_4)⁻¹ (g_v + (∂_v μ) · T_4 h)`. -/
theorem tendsto_diffQuotLp4_beltramiInv {μ : ℂ → ℂ} (hμ : ContDiff ℝ (∞ : ℕ∞ω) μ)
    (hμc : HasCompactSupport μ) (hμb : ∀ z, ‖μ z‖ ≤ beltramiEps)
    {g g_v : Lp ℂ (4 : ℝ≥0∞) volume} (v : ℂ)
    (hg : Tendsto (fun t : ℝ ↦ diffQuotLp4 v t g) (𝓝[≠] 0) (𝓝 g_v)) :
    let h := beltramiInvL4 μ hμ.continuous.aestronglyMeasurable (.of_forall hμb) g
    let dμ : ℂ → ℂ := fun z ↦ fderiv ℝ μ z v
    have hdμ_cont : Continuous dμ :=
      ((hμ.of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hdμ_cs : HasCompactSupport dμ :=
      (hμc.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ ↦ L v) rfl
    have hdμ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖dμ z‖ ≤ M := by
      obtain ⟨M, hM⟩ := hdμ_cont.bounded_above_of_compact_support hdμ_cs
      exact ⟨max M 0, le_max_right _ _, fun z ↦ (hM z).trans (le_max_left _ _)⟩
    Tendsto (fun t : ℝ ↦ diffQuotLp4 v t h) (𝓝[≠] 0)
      (𝓝 (beltramiInvL4 μ hμ.continuous.aestronglyMeasurable (.of_forall hμb)
        (g_v + mulLp4CLM dμ hdμ_cont.aestronglyMeasurable hdμ_bdd.choose_spec.1
          (.of_forall hdμ_bdd.choose_spec.2) (beurlingT4 h)))) := by
  intro h dμ hdμ_cont hdμ_cs hdμ_bdd
  have hμm : AEStronglyMeasurable μ volume := hμ.continuous.aestronglyMeasurable
  have hμb_ae : ∀ᵐ z ∂volume, ‖μ z‖ ≤ beltramiEps := .of_forall hμb
  have hprod := tendsto_mulLp4_diffQuot hμ hμc v (beurlingT4 h)
  have hrhs_lim := hg.add hprod
  have hinv_lim := ((beltramiInvL4 μ hμm hμb_ae).continuous.tendsto _).comp hrhs_lim
  refine hinv_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  dsimp only [Function.comp_def]
  symm
  refine beltramiInvL4_unique μ hμm hμb_ae ?_
  have hsub_h : h - beltramiOpL4 μ hμm beltramiEps_pos.le hμb_ae h = g :=
    beltramiInvL4_apply_sub μ hμm hμb_ae g
  apply Lp.ext
  have hae_sub : (h : ℂ → ℂ) =ᵐ[volume]
      fun z ↦ (g : ℂ → ℂ) z + μ z * (beurlingT4 h : ℂ → ℂ) z := by
    have h1 := Lp.coeFn_sub h (beltramiOpL4 μ hμm beltramiEps_pos.le hμb_ae h)
    rw [hsub_h] at h1
    filter_upwards [h1,
      coeFn_mulLp4CLM μ hμm beltramiEps_pos.le hμb_ae (beurlingT4 h)] with z hz hm
    simp only [Pi.sub_apply, beltramiOpL4_apply] at hz
    rw [hm] at hz
    linear_combination -hz
  have hae_tr :=
    (measurePreserving_add_right (volume : Measure ℂ) (t • v)).quasiMeasurePreserving.ae_eq_comp
      hae_sub
  filter_upwards [Lp.coeFn_sub (diffQuotLp4 v t h)
      (beltramiOpL4 μ hμm beltramiEps_pos.le hμb_ae (diffQuotLp4 v t h)),
    coeFn_diffQuotLp4 v t h,
    coeFn_mulLp4CLM μ hμm beltramiEps_pos.le hμb_ae (beurlingT4 (diffQuotLp4 v t h)),
    Lp.coeFn_add (diffQuotLp4 v t g) (mulDiffQuotLp4 hμ.continuous hμc v t (beurlingT4 h)),
    coeFn_diffQuotLp4 v t g,
    coeFn_mulDiffQuotLp4 hμ.continuous hμc v t (beurlingT4 h),
    Measure.coeFn_translateLp (mu := (volume : Measure ℂ)) (t • v) (beurlingT4 h),
    coeFn_diffQuotLp4 v t (beurlingT4 h),
    hae_sub, hae_tr] with z h1 h2 h3 h4 h5 h6 h7 h8 hs hst
  simp only [Pi.sub_apply, Pi.add_apply, beltramiOpL4_apply, Function.comp_apply]
    at h1 h3 h4 h7 hst ⊢
  rw [h1, h2, h3, beurlingT4_diffQuotLp4, h8, h4, h5, h6, h7, hs, hst]
  simp only [Complex.real_smul]
  ring

/-- A map `u : ℂ → ℂ` with continuous directional derivatives along `1` and `I` everywhere is
`C¹`. -/
theorem contDiff_one_of_continuous_dirDerivs {u a b : ℂ → ℂ}
    (ha : Continuous a) (hb : Continuous b)
    (h1 : ∀ w : ℂ, HasDerivAt (fun t : ℝ ↦ u (w + (t : ℂ))) (a w) 0)
    (hI : ∀ w : ℂ, HasDerivAt (fun t : ℝ ↦ u (w + (t : ℝ) • I)) (b w) 0) :
    ContDiff ℝ 1 u ∧
    (∀ w : ℂ, fderiv ℝ u w =
      Complex.reCLM.smulRight (a w) + Complex.imCLM.smulRight (b w)) := by
  let L : ℂ → (ℂ →L[ℝ] ℂ) := fun w ↦
    Complex.reCLM.smulRight (a w) + Complex.imCLM.smulRight (b w)
  have hderiv : ∀ w : ℂ, HasFDerivAt u (L w) w := by
    intro w
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := (Metric.continuousAt_iff.mp ha.continuousAt) (ε / 4)
      (by positivity)
    obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := (Metric.continuousAt_iff.mp hb.continuousAt) (ε / 4)
      (by positivity)
    refine Metric.eventually_nhds_iff.mpr
      ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun h hh ↦ ?_⟩
    rw [dist_zero_right] at hh
    have hh1 : ‖h‖ < δ₁ := hh.trans_le (min_le_left _ _)
    have hh2 : ‖h‖ < δ₂ := hh.trans_le (min_le_right _ _)
    have h1_all :
        ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ u (w + (r : ℂ))) (a (w + (s : ℂ))) s := by
      intro s
      have hsub : HasDerivAt (fun r : ℝ ↦ r - s) 1 s := by
        simpa using (hasDerivAt_id s).sub_const s
      have hcomp := (h1 (w + (s : ℂ))).scomp_of_eq s hsub (sub_self s).symm
      simp only [one_smul] at hcomp
      refine hcomp.congr_of_eventuallyEq (.of_forall fun r ↦ ?_)
      dsimp only [Function.comp_apply]
      congr 1; push_cast; ring
    have hI_all : ∀ s : ℝ,
        HasDerivAt (fun r : ℝ ↦ u (w + (h.re : ℂ) + (r : ℝ) • I))
          (b (w + (h.re : ℂ) + (s : ℝ) • I)) s := by
      intro s
      have hsub : HasDerivAt (fun r : ℝ ↦ r - s) 1 s := by
        simpa using (hasDerivAt_id s).sub_const s
      have hcomp := (hI (w + (h.re : ℂ) + (s : ℝ) • I)).scomp_of_eq s hsub (sub_self s).symm
      simp only [one_smul] at hcomp
      refine hcomp.congr_of_eventuallyEq (.of_forall fun r ↦ ?_)
      dsimp only [Function.comp_apply]
      congr 1; simp only [Complex.real_smul]; push_cast; ring
    let F₁ : ℝ → ℂ := fun r ↦ u (w + (r : ℂ)) - r • a w
    have hF₁ : ∀ s ∈ uIcc (0 : ℝ) h.re,
        HasDerivWithinAt F₁ (a (w + (s : ℂ)) - a w) (uIcc 0 h.re) s := fun s _ ↦
      ((h1_all s).sub (by simpa using (hasDerivAt_id s).smul_const (a w))).hasDerivWithinAt
    have hF₁_bnd : ∀ s ∈ uIcc (0 : ℝ) h.re, ‖a (w + (s : ℂ)) - a w‖ ≤ ε / 4 := by
      intro s hs
      have hs_le : |s| ≤ |h.re| := by
        rw [mem_uIcc] at hs
        rcases hs with ⟨h0, hle⟩ | ⟨hle, h0⟩
        · rw [abs_of_nonneg h0]; exact hle.trans (le_abs_self _)
        · rw [abs_of_nonpos h0, abs_of_nonpos (hle.trans h0)]; linarith
      have hd : dist (w + (s : ℂ)) w < δ₁ := by
        rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
        exact (hs_le.trans (Complex.abs_re_le_norm h)).trans_lt hh1
      rw [← dist_eq_norm]
      exact (hδ₁_spec hd).le
    have hmvt₁ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hF₁ hF₁_bnd
      (convex_uIcc 0 h.re) left_mem_uIcc right_mem_uIcc
    let F₂ : ℝ → ℂ := fun r ↦ u (w + (h.re : ℂ) + (r : ℝ) • I) - r • b w
    have hF₂ : ∀ s ∈ uIcc (0 : ℝ) h.im,
        HasDerivWithinAt F₂ (b (w + (h.re : ℂ) + (s : ℝ) • I) - b w) (uIcc 0 h.im) s :=
      fun s _ ↦
        ((hI_all s).sub (by simpa using (hasDerivAt_id s).smul_const (b w))).hasDerivWithinAt
    have hF₂_bnd : ∀ s ∈ uIcc (0 : ℝ) h.im,
        ‖b (w + (h.re : ℂ) + (s : ℝ) • I) - b w‖ ≤ ε / 4 := by
      intro s hs
      have hs_le : |s| ≤ |h.im| := by
        rw [mem_uIcc] at hs
        rcases hs with ⟨h0, hle⟩ | ⟨hle, h0⟩
        · rw [abs_of_nonneg h0]; exact hle.trans (le_abs_self _)
        · rw [abs_of_nonpos h0, abs_of_nonpos (hle.trans h0)]; linarith
      have hd : dist (w + (h.re : ℂ) + (s : ℝ) • I) w < δ₂ := by
        rw [dist_eq_norm]
        have hsub : w + (h.re : ℂ) + (s : ℝ) • I - w = (h.re : ℂ) + (s : ℂ) * I := by
          simp [Complex.real_smul]; ring
        rw [hsub]
        have hnsq : ‖(h.re : ℂ) + (s : ℂ) * I‖ ^ 2 ≤ ‖h‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
            Complex.mul_im, zero_add]
          have hsq : s * s ≤ h.im * h.im := by
            have h1 : |s| ^ 2 ≤ |h.im| ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg s) hs_le 2
            rw [sq_abs, sq_abs, sq, sq] at h1
            exact h1
          linarith
        have hle_n : ‖(h.re : ℂ) + (s : ℂ) * I‖ ≤ ‖h‖ := by
          nlinarith [norm_nonneg ((h.re : ℂ) + (s : ℂ) * I), norm_nonneg h]
        exact hle_n.trans_lt hh2
      rw [← dist_eq_norm]
      exact (hδ₂_spec hd).le
    have hmvt₂ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hF₂ hF₂_bnd
      (convex_uIcc 0 h.im) left_mem_uIcc right_mem_uIcc
    have hsplit : u (w + h) - u w - L w h = (F₁ h.re - F₁ 0) + (F₂ h.im - F₂ 0) := by
      have hh_eq : w + (h.re : ℂ) + (h.im : ℝ) • I = w + h := by
        simp only [Complex.real_smul]
        rw [add_assoc, Complex.re_add_im h]
      simp only [F₁, F₂, L, FunLike.coe_add, Pi.add_apply,
        ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply, Complex.imCLM_apply,
        Complex.ofReal_zero, add_zero, zero_smul, sub_zero, hh_eq]
      abel
    rw [hsplit]
    calc ‖(F₁ h.re - F₁ 0) + (F₂ h.im - F₂ 0)‖
        ≤ ‖F₁ h.re - F₁ 0‖ + ‖F₂ h.im - F₂ 0‖ := norm_add_le _ _
      _ ≤ (ε / 4) * ‖h.re - 0‖ + (ε / 4) * ‖h.im - 0‖ := add_le_add hmvt₁ hmvt₂
      _ ≤ (ε / 4) * ‖h‖ + (ε / 4) * ‖h‖ := by
          simp only [sub_zero, Real.norm_eq_abs]
          gcongr
          · exact Complex.abs_re_le_norm h
          · exact Complex.abs_im_le_norm h
      _ ≤ ε * ‖h‖ := by nlinarith [norm_nonneg h]
  have hfderiv : ∀ w : ℂ, fderiv ℝ u w = L w := fun w ↦ (hderiv w).fderiv
  have hcontL : Continuous L := by
    have h1' : Continuous (fun w ↦ Complex.reCLM.smulRight (a w)) :=
      (ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.reCLM).continuous.comp ha
    have h2' : Continuous (fun w ↦ Complex.imCLM.smulRight (b w)) :=
      (ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.imCLM).continuous.comp hb
    exact h1'.add h2'
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun w ↦ (hderiv w).differentiableAt, ?_⟩, hfderiv⟩
  rwa [show fderiv ℝ u = L from funext hfderiv]

/-- Continuous $C^1$ regularity of `cauchyTransform` applied to a compactly supported $L^4$
source whose `1` and `I` $L^4$ difference quotients converge to compactly supported $L^4$
limits. -/
theorem contDiff_one_cauchyTransform_of_diffQuot {h h₁ hI : ℂ → ℂ} {R : ℝ}
    (hh : MemLp h 4 volume) (hsupp : support h ⊆ closedBall (0 : ℂ) R)
    (hh₁ : MemLp h₁ 4 volume) (hsupp₁ : support h₁ ⊆ closedBall (0 : ℂ) R)
    (hhI : MemLp hI 4 volume) (hsuppI : support hI ⊆ closedBall (0 : ℂ) R)
    (hlim1 : Tendsto (fun t : ℝ ↦ diffQuotLp4 1 t (hh.toLp h)) (𝓝[≠] 0)
      (𝓝 (hh₁.toLp h₁)))
    (hlimI : Tendsto (fun t : ℝ ↦ diffQuotLp4 I t (hh.toLp h)) (𝓝[≠] 0)
      (𝓝 (hhI.toLp hI))) :
    ContDiff ℝ 1 (cauchyTransform h) ∧
    (∀ w, fderiv ℝ (cauchyTransform h) w 1 = cauchyTransform h₁ w) ∧
    (∀ w, fderiv ℝ (cauchyTransform h) w I = cauchyTransform hI w) := by
  have hcontP : ∀ {f : ℂ → ℂ}, MemLp f 4 volume → support f ⊆ closedBall (0 : ℂ) R →
      Continuous (cauchyTransform f) := by
    intro f hf hsf
    obtain ⟨C, _, hC⟩ := exists_holder_cauchyTransform_memLp4
    rw [continuous_iff_continuousAt]
    intro w
    rw [Metric.continuousAt_iff]
    intro ε hε
    set M := C * (eLpNorm f 4 volume).toReal + 1
    have hM : 0 < M := by positivity
    refine ⟨(ε / M) ^ 2, by positivity, fun z hz ↦ ?_⟩
    rw [dist_eq_norm] at hz ⊢
    calc ‖cauchyTransform f z - cauchyTransform f w‖
        ≤ C * (eLpNorm f 4 volume).toReal * ‖z - w‖ ^ (1 / 2 : ℝ) := hC hf hsf z w
      _ ≤ M * ‖z - w‖ ^ (1 / 2 : ℝ) := by gcongr; dsimp only [M]; linarith
      _ < M * ((ε / M) ^ 2) ^ (1 / 2 : ℝ) := by gcongr
      _ = ε := by
          rw [← Real.rpow_natCast (ε / M) 2, ← Real.rpow_mul (by positivity)]
          norm_num; field_simp
  have hdir : ∀ {v : ℂ} {hv : ℂ → ℂ} (hhv : MemLp hv 4 volume)
      (hsuppv : support hv ⊆ closedBall (0 : ℂ) R)
      (hlim : Tendsto (fun t : ℝ ↦ diffQuotLp4 v t (hh.toLp h)) (𝓝[≠] 0)
        (𝓝 (hhv.toLp hv))) (w : ℂ),
      HasDerivAt (fun t : ℝ ↦ cauchyTransform h (w + t • v)) (cauchyTransform hv w) 0 := by
    intro v hv hhv hsuppv hlim w
    rw [hasDerivAt_iff_tendsto_slope_zero]
    set R' := max R 0 + ‖v‖ + 1
    set K := Real.pi⁻¹ * (eLpNorm (truncatedCauchyKernel (R' + ‖w‖)) (4 / 3) volume).toReal
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hK_pos : 0 < K + 1 := by positivity
    have hlim_ev := (Metric.tendsto_nhds.mp hlim) (ε / (K + 1)) (div_pos hε hK_pos)
    have hball1 : ∀ᶠ t : ℝ in 𝓝[≠] 0, dist t 0 < 1 :=
      (Metric.eventually_nhds_iff.mpr ⟨1, one_pos, fun t ht ↦ ht⟩).filter_mono nhdsWithin_le_nhds
    filter_upwards [hlim_ev, self_mem_nhdsWithin, hball1] with t hlt (hne : t ≠ 0) ht1
    rw [Real.dist_eq, sub_zero] at ht1
    rw [dist_eq_norm] at hlt ⊢
    have hslope : t⁻¹ • (cauchyTransform h (w + t • v) - cauchyTransform h w) -
        cauchyTransform hv w =
        cauchyTransform (fun z ↦ t⁻¹ • (h (z + t • v) - h z) - hv z) w := by
      have hi1 : Integrable (fun z ↦ (w - z)⁻¹ • h (z + t • v)) volume :=
        integrable_sub_inv_smul_of_memLp (p := 4) (q := 4 / 3) (r := R') four_thirds_lt_two
          (hh.comp_measurePreserving (measurePreserving_add_right volume (t • v)))
          (by
            intro z hz
            rw [mem_closedBall_zero_iff]
            have hmem := hsupp hz
            rw [mem_closedBall_zero_iff] at hmem
            have htri : ‖z‖ ≤ ‖z + t • v‖ + ‖t • v‖ := by
              simpa using norm_sub_le (z + t • v) (t • v)
            rw [norm_smul, Real.norm_eq_abs] at htri
            have : |t| * ‖v‖ ≤ ‖v‖ := by nlinarith [norm_nonneg v]
            linarith [le_max_left R 0]) w
      have hi2 := integrable_sub_inv_smul_of_memLp (p := 4) (q := 4 / 3) four_thirds_lt_two
        hh hsupp w
      have hi3 := integrable_sub_inv_smul_of_memLp (p := 4) (q := 4 / 3) four_thirds_lt_two
        hhv hsuppv w
      have hi12 : Integrable
          (fun z ↦ t⁻¹ • ((w - z)⁻¹ • h (z + t • v) - (w - z)⁻¹ • h z)) volume :=
        ((hi1.sub hi2).smul t⁻¹).congr (.of_forall fun _ ↦ rfl)
      rw [← cauchyTransform_comp_add_right (t • v) w]
      simp only [cauchyTransform_apply]
      rw [← smul_sub, ← integral_sub hi1 hi2, smul_comm (t⁻¹ : ℝ) (Real.pi : ℂ)⁻¹,
        ← integral_smul, ← smul_sub, ← integral_sub hi12 hi3]
      congr 1
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      simp only [Complex.real_smul, smul_eq_mul]; ring
    rw [zero_add, zero_smul, add_zero, hslope]
    have hsupp_dq : support (fun z ↦ t⁻¹ • (h (z + t • v) - h z) - hv z) ⊆
        closedBall (0 : ℂ) R' := by
      intro z hz
      by_contra hnot
      apply hz
      have hnotR : z ∉ closedBall (0 : ℂ) R := fun h0 ↦ hnot (by
        rw [mem_closedBall_zero_iff] at h0 ⊢
        have : 0 ≤ ‖v‖ := norm_nonneg v; linarith [le_max_left R 0])
      have hnotRt : z + t • v ∉ closedBall (0 : ℂ) R := fun h0 ↦ hnot (by
        rw [mem_closedBall_zero_iff] at h0 ⊢
        have htri : ‖z‖ ≤ ‖z + t • v‖ + ‖t • v‖ := by
          simpa using norm_sub_le (z + t • v) (t • v)
        rw [norm_smul, Real.norm_eq_abs] at htri
        have : |t| * ‖v‖ ≤ ‖v‖ := by nlinarith [norm_nonneg v]
        linarith [le_max_left R 0])
      have h1 : h z = 0 := notMem_support.mp fun h0 ↦ hnotR (hsupp h0)
      have h2 : h (z + t • v) = 0 := notMem_support.mp fun h0 ↦ hnotRt (hsupp h0)
      have h3 : hv z = 0 := notMem_support.mp fun h0 ↦ hnotR (hsuppv h0)
      dsimp only; rw [h1, h2, h3]; simp
    have hh_tr : MemLp (fun z ↦ h (z + t • v)) 4 volume :=
      hh.comp_measurePreserving (measurePreserving_add_right (volume : Measure ℂ) (t • v))
    have hh_diff : MemLp (fun z ↦ h (z + t • v) - h z) 4 volume := hh_tr.sub hh
    have hh_smul : MemLp (fun z ↦ t⁻¹ • (h (z + t • v) - h z)) 4 volume := hh_diff.const_smul t⁻¹
    have hmem_dq : MemLp (fun z ↦ t⁻¹ • (h (z + t • v) - h z) - hv z) 4 volume := hh_smul.sub hhv
    have hae_dq : (fun z ↦ t⁻¹ • (h (z + t • v) - h z) - hv z) =ᵐ[volume]
        ((diffQuotLp4 v t (hh.toLp h) - hhv.toLp hv : Lp ℂ (4 : ℝ≥0∞) volume) : ℂ → ℂ) := by
      have htr_ae :=
        (measurePreserving_add_right (volume : Measure ℂ) (t • v)).quasiMeasurePreserving.ae_eq_comp
          hh.coeFn_toLp
      filter_upwards [Lp.coeFn_sub (diffQuotLp4 v t (hh.toLp h)) (hhv.toLp hv),
        coeFn_diffQuotLp4 v t (hh.toLp h), hh.coeFn_toLp, htr_ae, hhv.coeFn_toLp]
        with z h1 h2 h3 h4 h5
      simp only [Pi.sub_apply, Function.comp_apply] at h1 h4 ⊢
      rw [h1, h2, h3, h4, h5]
    have hnb := norm_cauchyTransform_le (p := 4) (q := 4 / 3) four_thirds_lt_two
      hmem_dq hsupp_dq (by simp : w ∈ closedBall (0 : ℂ) ‖w‖)
    rw [eLpNorm_congr_ae hae_dq, ← Lp.norm_def] at hnb
    calc ‖cauchyTransform (fun z ↦ t⁻¹ • (h (z + t • v) - h z) - hv z) w‖
        ≤ K * ‖diffQuotLp4 v t (hh.toLp h) - hhv.toLp hv‖ := hnb
      _ ≤ (K + 1) * ‖diffQuotLp4 v t (hh.toLp h) - hhv.toLp hv‖ := by
          gcongr; linarith
      _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left hlt hK_pos
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  have h1' : ∀ w, HasDerivAt (fun t : ℝ ↦ cauchyTransform h (w + (t : ℂ)))
      (cauchyTransform h₁ w) 0 := fun w ↦ by
    simpa [Complex.real_smul] using hdir (v := (1 : ℂ)) hh₁ hsupp₁ hlim1 w
  have hI' : ∀ w, HasDerivAt (fun t : ℝ ↦ cauchyTransform h (w + (t : ℝ) • I))
      (cauchyTransform hI w) 0 := fun w ↦ hdir (v := I) hhI hsuppI hlimI w
  obtain ⟨hc1, hfd⟩ := contDiff_one_of_continuous_dirDerivs (hcontP hh₁ hsupp₁)
    (hcontP hhI hsuppI) h1' hI'
  refine ⟨hc1, fun w ↦ ?_, fun w ↦ ?_⟩
  · simp [hfd w]
  · simp [hfd w]

private lemma mulLp4CLM_congr {f : ℂ → ℂ} {k₁ k₂ : ℝ}
    {hf₁ hf₂ : AEStronglyMeasurable f volume} {hk₁ : 0 ≤ k₁} {hk₂ : 0 ≤ k₂}
    {hb₁ : ∀ᵐ z ∂volume, ‖f z‖ ≤ k₁} {hb₂ : ∀ᵐ z ∂volume, ‖f z‖ ≤ k₂}
    (u : Lp ℂ (4 : ℝ≥0∞) volume) :
    mulLp4CLM f hf₁ hk₁ hb₁ u = mulLp4CLM f hf₂ hk₂ hb₂ u := by
  apply Lp.ext
  filter_upwards [coeFn_mulLp4CLM f hf₁ hk₁ hb₁ u, coeFn_mulLp4CLM f hf₂ hk₂ hb₂ u] with z h1 h2
  rw [h1, h2]

/-- For smooth compactly supported `μ` (`‖μ‖_∞ ≤ beltramiEps`) and `g ∈ C_c^∞`, the
pointwise representative `h_pt(z) = g(z) + μ(z) (T_4 h)(z)` of `h = (I - M_μ T_4)⁻¹ g` has
`P h_pt ∈ C²` with `bar∂(P h_pt) = g + μ ∂(P h_pt)` everywhere and `P h_pt → 0` at `∞`. -/
theorem contDiff_two_cauchyTransform_beltramiInv {μ g : ℂ → ℂ} {R : ℝ}
    (hμ : ContDiff ℝ (∞ : ℕ∞ω) μ) (hμc : HasCompactSupport μ)
    (hμb : ∀ z, ‖μ z‖ ≤ beltramiEps) (hμsupp : support μ ⊆ closedBall (0 : ℂ) R)
    (hg : ContDiff ℝ (∞ : ℕ∞ω) g) (hgc : HasCompactSupport g)
    (hgsupp : support g ⊆ closedBall (0 : ℂ) R) :
    let hLp := beltramiInvL4 μ hμ.continuous.aestronglyMeasurable (.of_forall hμb)
      ((hg.continuous.memLp_of_hasCompactSupport hgc (p := 4) (μ := volume)).toLp g)
    let hpt : ℂ → ℂ := fun z ↦ g z + μ z * (beurlingT4 hLp : ℂ → ℂ) z
    ContDiff ℝ 2 (cauchyTransform hpt) ∧
    (∀ w, conjWirtingerDeriv (cauchyTransform hpt) w 1 =
      g w + μ w * wirtingerDeriv (cauchyTransform hpt) w 1) ∧
    Tendsto (cauchyTransform hpt) (cobounded ℂ) (𝓝 0) := by
  intro hLp hpt
  have hμm : AEStronglyMeasurable μ volume := hμ.continuous.aestronglyMeasurable
  have hμb_ae : ∀ᵐ z ∂volume, ‖μ z‖ ≤ beltramiEps := .of_forall hμb
  have hgm := hg.continuous.memLp_of_hasCompactSupport hgc (p := 4) (μ := volume)
  have hpt_ae : hpt =ᵐ[volume] hLp := by
    have hsub : hLp = hgm.toLp g + beltramiOpL4 μ hμm beltramiEps_pos.le hμb_ae hLp :=
      eq_add_of_sub_eq (beltramiInvL4_apply_sub μ hμm hμb_ae (hgm.toLp g))
    have hadd := Lp.coeFn_add (hgm.toLp g) (beltramiOpL4 μ hμm beltramiEps_pos.le hμb_ae hLp)
    rw [← hsub] at hadd
    filter_upwards [hadd, hgm.coeFn_toLp,
      coeFn_mulLp4CLM μ hμm beltramiEps_pos.le hμb_ae (beurlingT4 hLp)] with z h1 h2 h3
    simp only [Pi.add_apply, beltramiOpL4_apply] at h1
    rw [h1, h2, h3]
  have hpt_mem : MemLp hpt 4 volume := (Lp.memLp hLp).ae_eq hpt_ae.symm
  have hpt_supp : support hpt ⊆ closedBall (0 : ℂ) R := fun z hz ↦ by
    by_contra hnot
    apply hz
    have h1 : g z = 0 := notMem_support.mp fun h0 ↦ hnot (hgsupp h0)
    have h2 : μ z = 0 := notMem_support.mp fun h0 ↦ hnot (hμsupp h0)
    simp [hpt, h1, h2]
  have hpt_toLp : hpt_mem.toLp hpt = hLp := Lp.ext (hpt_mem.coeFn_toLp.trans hpt_ae)
  have hstep1 : ∀ v : ℂ, ∃ (hv_pt : ℂ → ℂ) (hhv : MemLp hv_pt 4 volume),
      support hv_pt ⊆ closedBall (0 : ℂ) R ∧
      Tendsto (fun t : ℝ ↦ diffQuotLp4 v t hLp) (𝓝[≠] 0) (𝓝 (hhv.toLp hv_pt)) ∧
      ∀ w : ℂ, ∃ (hvw_pt : ℂ → ℂ) (hhvw : MemLp hvw_pt 4 volume),
        support hvw_pt ⊆ closedBall (0 : ℂ) R ∧
        Tendsto (fun t : ℝ ↦ diffQuotLp4 w t (hhv.toLp hv_pt)) (𝓝[≠] 0)
          (𝓝 (hhvw.toLp hvw_pt)) := by
    intro v
    set dg : ℂ → ℂ := fun z ↦ fderiv ℝ g z v
    set dμ : ℂ → ℂ := fun z ↦ fderiv ℝ μ z v
    have hdg_sm : ContDiff ℝ (∞ : ℕ∞ω) dg :=
      (hg.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).clm_apply contDiff_const
    have hdμ_sm : ContDiff ℝ (∞ : ℕ∞ω) dμ :=
      (hμ.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).clm_apply contDiff_const
    have hdg_cs : HasCompactSupport dg :=
      (hgc.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ ↦ L v) rfl
    have hdμ_cs : HasCompactSupport dμ :=
      (hμc.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ ↦ L v) rfl
    have hdg_supp : support dg ⊆ closedBall (0 : ℂ) R := by
      refine (subset_tsupport dg).trans ?_
      have h1 : tsupport dg ⊆ tsupport (fderiv ℝ g) :=
        tsupport_comp_subset (f := fderiv ℝ g) (g := fun L : ℂ →L[ℝ] ℂ ↦ L v) rfl
      exact h1.trans ((tsupport_fderiv_subset ℝ).trans
        (closure_minimal hgsupp isClosed_closedBall))
    have hdμ_supp : support dμ ⊆ closedBall (0 : ℂ) R := by
      refine (subset_tsupport dμ).trans ?_
      have h1 : tsupport dμ ⊆ tsupport (fderiv ℝ μ) :=
        tsupport_comp_subset (f := fderiv ℝ μ) (g := fun L : ℂ →L[ℝ] ℂ ↦ L v) rfl
      exact h1.trans ((tsupport_fderiv_subset ℝ).trans
        (closure_minimal hμsupp isClosed_closedBall))
    have hdg_m := hdg_sm.continuous.memLp_of_hasCompactSupport hdg_cs (p := 4) (μ := volume)
    obtain ⟨Mμ, hMμ⟩ := hdμ_sm.continuous.bounded_above_of_compact_support hdμ_cs
    have hMμ0 : 0 ≤ max Mμ 0 := le_max_right _ _
    have hMμb : ∀ z, ‖dμ z‖ ≤ max Mμ 0 := fun z ↦ (hMμ z).trans (le_max_left _ _)
    set Mdμ := mulLp4CLM dμ hdμ_sm.continuous.aestronglyMeasurable hMμ0 (.of_forall hMμb)
    set rhs_v := hdg_m.toLp dg + Mdμ (beurlingT4 hLp)
    set hv_Lp := beltramiInvL4 μ hμm hμb_ae rhs_v
    have hlim_v : Tendsto (fun t : ℝ ↦ diffQuotLp4 v t hLp) (𝓝[≠] 0) (𝓝 hv_Lp) := by
      have h0 := tendsto_diffQuotLp4_beltramiInv hμ hμc hμb v
        (tendsto_diffQuotLp4_of_contDiff hg hgc v)
      convert h0 using 2
      exact congrArg (beltramiInvL4 μ hμm hμb_ae)
        (congrArg (hdg_m.toLp dg + ·) (mulLp4CLM_congr (beurlingT4 hLp)))
    set hv_pt : ℂ → ℂ := fun z ↦
      dg z + dμ z * (beurlingT4 hLp : ℂ → ℂ) z + μ z * (beurlingT4 hv_Lp : ℂ → ℂ) z
    have hv_ae : hv_pt =ᵐ[volume] hv_Lp := by
      have hsub : hv_Lp = rhs_v + beltramiOpL4 μ hμm beltramiEps_pos.le hμb_ae hv_Lp :=
        eq_add_of_sub_eq (beltramiInvL4_apply_sub μ hμm hμb_ae rhs_v)
      have hadd := Lp.coeFn_add rhs_v (beltramiOpL4 μ hμm beltramiEps_pos.le hμb_ae hv_Lp)
      rw [← hsub] at hadd
      filter_upwards [hadd, Lp.coeFn_add (hdg_m.toLp dg) (Mdμ (beurlingT4 hLp)),
        hdg_m.coeFn_toLp,
        coeFn_mulLp4CLM dμ hdμ_sm.continuous.aestronglyMeasurable hMμ0 (.of_forall hMμb)
          (beurlingT4 hLp),
        coeFn_mulLp4CLM μ hμm beltramiEps_pos.le hμb_ae (beurlingT4 hv_Lp)]
        with z h1 h2 h3 h4 h5
      simp only [Pi.add_apply, beltramiOpL4_apply] at h1 h2
      rw [h1, h2, h3, h4, h5]
    have hhv_mem : MemLp hv_pt 4 volume := (Lp.memLp hv_Lp).ae_eq hv_ae.symm
    have hhv_toLp : hhv_mem.toLp hv_pt = hv_Lp := Lp.ext (hhv_mem.coeFn_toLp.trans hv_ae)
    have hhv_supp : support hv_pt ⊆ closedBall (0 : ℂ) R := fun z hz ↦ by
      by_contra hnot
      apply hz
      have h1 : dg z = 0 := notMem_support.mp fun h0 ↦ hnot (hdg_supp h0)
      have h2 : dμ z = 0 := notMem_support.mp fun h0 ↦ hnot (hdμ_supp h0)
      have h3 : μ z = 0 := notMem_support.mp fun h0 ↦ hnot (hμsupp h0)
      simp [hv_pt, h1, h2, h3]
    refine ⟨hv_pt, hhv_mem, hhv_supp, by rwa [hhv_toLp], fun w ↦ ?_⟩
    set ddg : ℂ → ℂ := fun z ↦ fderiv ℝ dg z w
    set ddμ : ℂ → ℂ := fun z ↦ fderiv ℝ dμ z w
    set dw_μ : ℂ → ℂ := fun z ↦ fderiv ℝ μ z w
    have hddg_sm : ContDiff ℝ (∞ : ℕ∞ω) ddg :=
      (hdg_sm.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).clm_apply contDiff_const
    have hddμ_sm : ContDiff ℝ (∞ : ℕ∞ω) ddμ :=
      (hdμ_sm.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).clm_apply contDiff_const
    have hdwμ_sm : ContDiff ℝ (∞ : ℕ∞ω) dw_μ :=
      (hμ.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).clm_apply contDiff_const
    have hddg_cs : HasCompactSupport ddg :=
      (hdg_cs.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ ↦ L w) rfl
    have hddμ_cs : HasCompactSupport ddμ :=
      (hdμ_cs.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ ↦ L w) rfl
    have hdwμ_cs : HasCompactSupport dw_μ :=
      (hμc.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ ↦ L w) rfl
    have hddg_supp : support ddg ⊆ closedBall (0 : ℂ) R := by
      refine (subset_tsupport ddg).trans ?_
      have h1 : tsupport ddg ⊆ tsupport (fderiv ℝ dg) :=
        tsupport_comp_subset (f := fderiv ℝ dg) (g := fun L : ℂ →L[ℝ] ℂ ↦ L w) rfl
      exact h1.trans ((tsupport_fderiv_subset ℝ).trans
        (closure_minimal hdg_supp isClosed_closedBall))
    have hddμ_supp : support ddμ ⊆ closedBall (0 : ℂ) R := by
      refine (subset_tsupport ddμ).trans ?_
      have h1 : tsupport ddμ ⊆ tsupport (fderiv ℝ dμ) :=
        tsupport_comp_subset (f := fderiv ℝ dμ) (g := fun L : ℂ →L[ℝ] ℂ ↦ L w) rfl
      exact h1.trans ((tsupport_fderiv_subset ℝ).trans
        (closure_minimal hdμ_supp isClosed_closedBall))
    have hdwμ_supp : support dw_μ ⊆ closedBall (0 : ℂ) R := by
      refine (subset_tsupport dw_μ).trans ?_
      have h1 : tsupport dw_μ ⊆ tsupport (fderiv ℝ μ) :=
        tsupport_comp_subset (f := fderiv ℝ μ) (g := fun L : ℂ →L[ℝ] ℂ ↦ L w) rfl
      exact h1.trans ((tsupport_fderiv_subset ℝ).trans
        (closure_minimal hμsupp isClosed_closedBall))
    have hddg_m := hddg_sm.continuous.memLp_of_hasCompactSupport hddg_cs (p := 4) (μ := volume)
    obtain ⟨Mdd, hMdd⟩ := hddμ_sm.continuous.bounded_above_of_compact_support hddμ_cs
    have hMdd0 : 0 ≤ max Mdd 0 := le_max_right _ _
    have hMddb : ∀ z, ‖ddμ z‖ ≤ max Mdd 0 := fun z ↦ (hMdd z).trans (le_max_left _ _)
    obtain ⟨Mdw, hMdw⟩ := hdwμ_sm.continuous.bounded_above_of_compact_support hdwμ_cs
    have hMdw0 : 0 ≤ max Mdw 0 := le_max_right _ _
    have hMdwb : ∀ z, ‖dw_μ z‖ ≤ max Mdw 0 := fun z ↦ (hMdw z).trans (le_max_left _ _)
    set Mddμ := mulLp4CLM ddμ hddμ_sm.continuous.aestronglyMeasurable hMdd0 (.of_forall hMddb)
    set Mdwμ := mulLp4CLM dw_μ hdwμ_sm.continuous.aestronglyMeasurable hMdw0 (.of_forall hMdwb)
    have hw_lim_h := tendsto_diffQuotLp4_beltramiInv hμ hμc hμb w
      (tendsto_diffQuotLp4_of_contDiff hg hgc w)
    set dw_g_Lp := (((hg.of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply
      continuous_const |>.memLp_of_hasCompactSupport
      ((hgc.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ ↦ L w) rfl)
      (p := 4) (μ := volume)).toLp (fun z ↦ fderiv ℝ g z w)
    set hw_Lp := beltramiInvL4 μ hμm hμb_ae (dw_g_Lp + Mdwμ (beurlingT4 hLp))
    have hw_lim_h' : Tendsto (fun t : ℝ ↦ diffQuotLp4 w t hLp) (𝓝[≠] 0) (𝓝 hw_Lp) := by
      convert hw_lim_h using 2
      exact congrArg (beltramiInvL4 μ hμm hμb_ae)
        (congrArg (dw_g_Lp + ·) (mulLp4CLM_congr (beurlingT4 hLp)))
    have hw_lim_Th : Tendsto (fun t : ℝ ↦ diffQuotLp4 w t (beurlingT4 hLp)) (𝓝[≠] 0)
        (𝓝 (beurlingT4 hw_Lp)) := by
      simpa only [Function.comp_def, beurlingT4_diffQuotLp4] using
        (beurlingT4.continuous.tendsto hw_Lp).comp hw_lim_h'
    have hrhs_v_lim : Tendsto (fun t : ℝ ↦ diffQuotLp4 w t rhs_v) (𝓝[≠] 0)
        (𝓝 (hddg_m.toLp ddg + (Mddμ (beurlingT4 hLp) + Mdμ (beurlingT4 hw_Lp)))) := by
      have h1 := tendsto_diffQuotLp4_of_contDiff hdg_sm hdg_cs w
      have h2 := tendsto_mulLp4_diffQuot hdμ_sm hdμ_cs w (beurlingT4 hLp)
      have h3 := (Mdμ.continuous.tendsto _).comp hw_lim_Th
      have h2' : Tendsto (fun t : ℝ ↦ mulDiffQuotLp4 hdμ_sm.continuous hdμ_cs w t
          (beurlingT4 hLp)) (𝓝[≠] 0) (𝓝 (Mddμ (beurlingT4 hLp))) := by
        convert h2 using 2
        exact mulLp4CLM_congr (beurlingT4 hLp)
      have hsum := h1.add (h2'.add h3)
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      dsimp only [Function.comp_def]
      apply Lp.ext
      have hmp := (measurePreserving_add_right (volume : Measure ℂ) (t • w)).quasiMeasurePreserving
      filter_upwards [Lp.coeFn_add (diffQuotLp4 w t (hdg_m.toLp dg)) _,
        Lp.coeFn_add (mulDiffQuotLp4 hdμ_sm.continuous hdμ_cs w t (beurlingT4 hLp))
          (Mdμ (diffQuotLp4 w t (beurlingT4 hLp))),
        coeFn_diffQuotLp4 w t (hdg_m.toLp dg),
        coeFn_mulDiffQuotLp4 hdμ_sm.continuous hdμ_cs w t (beurlingT4 hLp),
        coeFn_mulLp4CLM dμ hdμ_sm.continuous.aestronglyMeasurable hMμ0 (.of_forall hMμb)
          (diffQuotLp4 w t (beurlingT4 hLp)),
        coeFn_diffQuotLp4 w t (beurlingT4 hLp),
        Measure.coeFn_translateLp (mu := (volume : Measure ℂ)) (t • w) (beurlingT4 hLp),
        coeFn_diffQuotLp4 w t rhs_v,
        Lp.coeFn_add (hdg_m.toLp dg) (Mdμ (beurlingT4 hLp)),
        hmp.ae_eq_comp (Lp.coeFn_add (hdg_m.toLp dg) (Mdμ (beurlingT4 hLp))),
        coeFn_mulLp4CLM dμ hdμ_sm.continuous.aestronglyMeasurable hMμ0 (.of_forall hMμb)
          (beurlingT4 hLp),
        hmp.ae_eq_comp (coeFn_mulLp4CLM dμ hdμ_sm.continuous.aestronglyMeasurable hMμ0
          (.of_forall hMμb) (beurlingT4 hLp))]
        with z a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
      simp only [Pi.add_apply, Function.comp_apply] at a1 a2 a7 a9 a10 a12 ⊢
      rw [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12]
      simp only [Complex.real_smul]; ring
    have hlim_vw := tendsto_diffQuotLp4_beltramiInv hμ hμc hμb w hrhs_v_lim
    set rhs_vw :=
      (hddg_m.toLp ddg + (Mddμ (beurlingT4 hLp) + Mdμ (beurlingT4 hw_Lp))) +
        Mdwμ (beurlingT4 hv_Lp)
    set hvw_Lp := beltramiInvL4 μ hμm hμb_ae rhs_vw
    set hvw_pt : ℂ → ℂ := fun z ↦
      ddg z + ddμ z * (beurlingT4 hLp : ℂ → ℂ) z +
        dμ z * (beurlingT4 hw_Lp : ℂ → ℂ) z +
        dw_μ z * (beurlingT4 hv_Lp : ℂ → ℂ) z +
        μ z * (beurlingT4 hvw_Lp : ℂ → ℂ) z
    have hvw_ae : hvw_pt =ᵐ[volume] hvw_Lp := by
      have hsub : hvw_Lp = rhs_vw + beltramiOpL4 μ hμm beltramiEps_pos.le hμb_ae hvw_Lp :=
        eq_add_of_sub_eq (beltramiInvL4_apply_sub μ hμm hμb_ae rhs_vw)
      have hadd := Lp.coeFn_add rhs_vw (beltramiOpL4 μ hμm beltramiEps_pos.le hμb_ae hvw_Lp)
      rw [← hsub] at hadd
      filter_upwards [hadd,
        Lp.coeFn_add (hddg_m.toLp ddg + (Mddμ (beurlingT4 hLp) + Mdμ (beurlingT4 hw_Lp)))
          (Mdwμ (beurlingT4 hv_Lp)),
        Lp.coeFn_add (hddg_m.toLp ddg) (Mddμ (beurlingT4 hLp) + Mdμ (beurlingT4 hw_Lp)),
        Lp.coeFn_add (Mddμ (beurlingT4 hLp)) (Mdμ (beurlingT4 hw_Lp)),
        hddg_m.coeFn_toLp,
        coeFn_mulLp4CLM ddμ hddμ_sm.continuous.aestronglyMeasurable hMdd0 (.of_forall hMddb)
          (beurlingT4 hLp),
        coeFn_mulLp4CLM dμ hdμ_sm.continuous.aestronglyMeasurable hMμ0 (.of_forall hMμb)
          (beurlingT4 hw_Lp),
        coeFn_mulLp4CLM dw_μ hdwμ_sm.continuous.aestronglyMeasurable hMdw0 (.of_forall hMdwb)
          (beurlingT4 hv_Lp),
        coeFn_mulLp4CLM μ hμm beltramiEps_pos.le hμb_ae (beurlingT4 hvw_Lp)]
        with z a1 a2 a3 a4 a5 a6 a7 a8 a9
      simp only [Pi.add_apply, beltramiOpL4_apply] at a1 a2 a3 a4
      rw [a1, a2, a3, a4, a5, a6, a7, a8, a9]; dsimp only [hvw_pt]; ring
    have hhvw_mem : MemLp hvw_pt 4 volume := (Lp.memLp hvw_Lp).ae_eq hvw_ae.symm
    have hhvw_toLp : hhvw_mem.toLp hvw_pt = hvw_Lp := Lp.ext (hhvw_mem.coeFn_toLp.trans hvw_ae)
    have hhvw_supp : support hvw_pt ⊆ closedBall (0 : ℂ) R := fun z hz ↦ by
      by_contra hnot
      apply hz
      have h1 : ddg z = 0 := notMem_support.mp fun h0 ↦ hnot (hddg_supp h0)
      have h2 : ddμ z = 0 := notMem_support.mp fun h0 ↦ hnot (hddμ_supp h0)
      have h3 : dμ z = 0 := notMem_support.mp fun h0 ↦ hnot (hdμ_supp h0)
      have h4 : dw_μ z = 0 := notMem_support.mp fun h0 ↦ hnot (hdwμ_supp h0)
      have h5 : μ z = 0 := notMem_support.mp fun h0 ↦ hnot (hμsupp h0)
      simp [hvw_pt, h1, h2, h3, h4, h5]
    refine ⟨hvw_pt, hhvw_mem, hhvw_supp, ?_⟩
    rw [hhv_toLp, hhvw_toLp]
    convert hlim_vw using 2
    exact congrArg (beltramiInvL4 μ hμm hμb_ae)
      (congrArg ((hddg_m.toLp ddg + (Mddμ (beurlingT4 hLp) + Mdμ (beurlingT4 hw_Lp))) + ·)
        (mulLp4CLM_congr (beurlingT4 hv_Lp)))
  obtain ⟨h1_pt, hh1_mem, h1_supp, h1_lim, h1_snd⟩ := hstep1 1
  obtain ⟨hI_pt, hhI_mem, hI_supp, hI_lim, hI_snd⟩ := hstep1 I
  obtain ⟨h11_pt, hh11_mem, h11_supp, h11_lim⟩ := h1_snd 1
  obtain ⟨h1I_pt, hh1I_mem, h1I_supp, h1I_lim⟩ := h1_snd I
  obtain ⟨hI1_pt, hhI1_mem, hI1_supp, hI1_lim⟩ := hI_snd 1
  obtain ⟨hII_pt, hhII_mem, hII_supp, hII_lim⟩ := hI_snd I
  obtain ⟨hC1_main, hfd1, hfdI⟩ := contDiff_one_cauchyTransform_of_diffQuot hpt_mem hpt_supp
    hh1_mem h1_supp hhI_mem hI_supp (by rwa [hpt_toLp]) (by rwa [hpt_toLp])
  obtain ⟨hC1_1, _, _⟩ := contDiff_one_cauchyTransform_of_diffQuot hh1_mem h1_supp
    hh11_mem h11_supp hh1I_mem h1I_supp h11_lim h1I_lim
  obtain ⟨hC1_I, _, _⟩ := contDiff_one_cauchyTransform_of_diffQuot hhI_mem hI_supp
    hhI1_mem hI1_supp hhII_mem hII_supp hI1_lim hII_lim
  have hC2_main : ContDiff ℝ 2 (cauchyTransform hpt) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_fderiv]
    refine ⟨hC1_main.differentiable one_ne_zero, by simp, ?_⟩
    have hfd_eq : fderiv ℝ (cauchyTransform hpt) = fun w ↦
        Complex.reCLM.smulRight (cauchyTransform h1_pt w) +
          Complex.imCLM.smulRight (cauchyTransform hI_pt w) := by
      funext w
      ext v
      have hv_decomp : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • I := by
        simp [Complex.real_smul, Complex.re_add_im]
      conv_lhs => rw [hv_decomp]
      rw [map_add, map_smul, map_smul, hfd1 w, hfdI w]
      simp
    rw [hfd_eq]
    exact ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.reCLM).contDiff.comp hC1_1).add
      ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.imCLM).contDiff.comp hC1_I)
  have hpt_cs : HasCompactSupport hpt :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) hpt_supp
  have hpt_int : Integrable hpt volume := by
    have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) R)) :=
      isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
    have h2 := (integrable_indicator_iff measurableSet_closedBall).2
      ((hpt_mem.restrict (closedBall (0 : ℂ) R)).integrable (by norm_num))
    rwa [indicator_eq_self.2 hpt_supp] at h2
  have hinf : Tendsto (cauchyTransform hpt) (cobounded ℂ) (𝓝 0) :=
    hpt_cs.tendsto_cauchyTransform_cobounded hpt_int
  have hw_c1 := hasWeakConjWirtingerDerivOn_of_contDiffOn (μ := volume) (Ω := ⊤) hC1_main.contDiffOn
  have hw_P := hasWeakConjWirtingerDerivOn_cauchyTransform hpt_int ⊤
  have hbar_ae : (fun z ↦ conjWirtingerDeriv (cauchyTransform hpt) z 1) =ᵐ[volume] hpt := by
    simpa [Measure.restrict_univ] using hw_c1.ae_eq hw_P
  have hbar_cont : Continuous (fun z ↦ conjWirtingerDeriv (cauchyTransform hpt) z 1) := by
    have hd := hC1_main.continuous_fderiv one_ne_zero
    simp only [conjWirtingerDeriv_apply, smul_eq_mul, mul_one]; fun_prop
  have hbar_supp : HasCompactSupport (fun z ↦ conjWirtingerDeriv (cauchyTransform hpt) z 1) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun z hz ↦ ?_
    by_contra hnot
    have hopen : IsOpen (closedBall (0 : ℂ) R)ᶜ := isClosed_closedBall.isOpen_compl
    have hae_out : (fun w ↦ conjWirtingerDeriv (cauchyTransform hpt) w 1) =ᵐ[
        volume.restrict (closedBall (0 : ℂ) R)ᶜ] (fun _ ↦ (0 : ℂ)) := by
      filter_upwards [ae_restrict_of_ae hbar_ae,
        ae_restrict_mem hopen.measurableSet] with w hw hmem
      rw [hw]
      exact notMem_support.mp fun h0 ↦ hmem (hpt_supp h0)
    have heq_out :=
      Measure.eqOn_open_of_ae_eq hae_out hopen hbar_cont.continuousOn continuousOn_const
    exact hz (heq_out hnot)
  have hbar_mem : MemLp (fun z ↦ conjWirtingerDeriv (cauchyTransform hpt) z 1) 4 volume :=
    hpt_mem.ae_eq hbar_ae.symm
  have hdel_ae := (eq_cauchyTransform_of_contDiff_tendsto_zero hC1_main hbar_supp hbar_mem hinf).2
  have hbar_toLp : hbar_mem.toLp _ = hLp :=
    Lp.ext (hbar_mem.coeFn_toLp.trans (hbar_ae.trans hpt_ae))
  rw [hbar_toLp] at hdel_ae
  have hdel_cont : Continuous (fun z ↦ wirtingerDeriv (cauchyTransform hpt) z 1) := by
    have hd := hC1_main.continuous_fderiv one_ne_zero
    simp only [wirtingerDeriv_apply, smul_eq_mul, mul_one]; fun_prop
  have hpt_eq_ae : (fun z ↦ conjWirtingerDeriv (cauchyTransform hpt) z 1) =ᵐ[volume]
      fun z ↦ g z + μ z * wirtingerDeriv (cauchyTransform hpt) z 1 := by
    filter_upwards [hbar_ae, hdel_ae] with z h1 h2
    rw [h1, h2]
  have hpt_eq := Measure.eqOn_open_of_ae_eq (by rwa [Measure.restrict_univ]) isOpen_univ
    hbar_cont.continuousOn (hg.continuous.add (hμ.continuous.mul hdel_cont)).continuousOn
  exact ⟨hC2_main, fun w ↦ hpt_eq (mem_univ w), hinf⟩

end DifferenceQuotientsAndSmoothness

end Dynamics
