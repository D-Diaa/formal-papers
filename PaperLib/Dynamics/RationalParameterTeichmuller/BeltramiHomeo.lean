module

public import PaperLib.Dynamics.RationalParameterTeichmuller.BeltramiDiffeo
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Measurable Small-Distortion Beltrami Homeomorphisms

Under standard Lean axioms, measurable Riemann mapping theorem for small-distortion compactly
supported Beltrami
coefficients $\mu \in L^\infty(\mathbb{C})$ with $\|\mu\|_\infty \le \varepsilon_0$ and
$\mathrm{supp}\,\mu \subseteq \overline{B(0, R)}$.

## Main declarations

- `Dynamics.exists_cauchyTransform_sup_bound`: global uniform bound on $\|P h\|_\infty$ in terms of
  $\|h\|_{L^4}$ and the support radius $R$.
- `Dynamics.tendsto_beltramiSourceLp_and_tendstoUniformly_beltramiMap_of_ae`: $L^4$ source
  convergence and uniform convergence of `beltramiMap` on $\mathbb{C}$ under a.e. convergence.
- `Dynamics.exists_smooth_approx_beltrami`: smooth compactly supported mollification sequence
  converging a.e. and in $L^4$.
- `Dynamics.exists_uniform_beltramiMap_bounds`, `Dynamics.bijective_beltramiMap`: uniform
  displacement, $1/2$-Hölder lower bound, and bijectivity for measurable small-distortion maps.
- `Dynamics.beltramiHomeo`: global homeomorphism $\mathbb{C} \simeq_t \mathbb{C}$ for measurable
  small-distortion $\mu$.
- `Dynamics.tendstoUniformly_beltramiHomeo_and_symm_of_ae`: uniform convergence of both $e_k$ and
  $e_k^{-1}$ on $\mathbb{C}$.
- `Dynamics.beltramiSphereHomeo`: sphere extension $\widehat{\mathbb{C}} \simeq_t
  \widehat{\mathbb{C}}$ fixing $\infty$.
-/

@[expose] public section

open MeasureTheory Complex Metric Set Filter Function Bornology Topology TauCeti
open scoped ENNReal NNReal Topology ComplexConjugate ContDiff Convolution OnePoint

namespace Dynamics

local instance instFactOneLeFourHomeo : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local instance instFactOneLeFourThirdsHomeo : Fact ((1 : ℝ≥0∞) ≤ 4 / 3) := by
  refine ⟨?_⟩
  have h43 : (4 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num)
  rw [← ENNReal.toReal_le_toReal ENNReal.one_ne_top h43, ENNReal.toReal_one, ENNReal.toReal_div,
    ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
  norm_num

local instance instHolderConjugateFourHomeo : (4 : ℝ≥0∞).HolderConjugate (4 / 3 : ℝ≥0∞) := by
  rw [ENNReal.holderConjugate_iff]
  have h43inv : (4 / 3 : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (by simp [ENNReal.div_eq_zero_iff])
  have h4inv : (4 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  rw [← ENNReal.toReal_eq_toReal_iff'
      (ENNReal.add_ne_top.mpr ⟨h4inv, h43inv⟩) ENNReal.one_ne_top,
    ENNReal.toReal_add h4inv h43inv, ENNReal.toReal_inv, ENNReal.toReal_inv,
    ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat, ENNReal.toReal_one]
  norm_num

section UniformConvergence

/-- Global uniform sup-norm bound on `cauchyTransform h` for $h \in L^4(\mathbb{C})$ supported in
`closedBall 0 R`, with constant depending only on `R`. -/
theorem exists_cauchyTransform_sup_bound (R : ℝ) :
    ∃ M : ℝ, 0 < M ∧
      ∀ {h : ℂ → ℂ}, MemLp h 4 volume → support h ⊆ closedBall (0 : ℂ) R →
        ∀ w : ℂ, ‖cauchyTransform h w‖ ≤ M * (eLpNorm h 4 volume).toReal := by
  set R0 := max R 0
  set K0 : ℝ :=
    Real.pi⁻¹ * (eLpNorm (truncatedCauchyKernel (2 * R0 + 1)) (4 / 3) volume).toReal
  set M : ℝ := max (max K0 (Real.pi⁻¹ * (volume (closedBall (0 : ℂ) R0)).toReal ^ (3 / 4 : ℝ))) 1
  refine ⟨M, lt_of_lt_of_le one_pos (le_max_right _ _), fun {h} hh hsupp w ↦ ?_⟩
  have hsupp0 : support h ⊆ closedBall (0 : ℂ) R0 :=
    hsupp.trans (closedBall_subset_closedBall (le_max_left R 0))
  by_cases hw : w ∈ closedBall (0 : ℂ) (R0 + 1)
  · have hnb := norm_cauchyTransform_le (p := 4) (q := 4 / 3) four_thirds_lt_two hh hsupp0 hw
    have hK_eq : Real.pi⁻¹ *
        (eLpNorm (truncatedCauchyKernel (R0 + (R0 + 1))) (4 / 3) volume).toReal = K0 := by
      dsimp only [K0]; ring_nf
    rw [hK_eq] at hnb
    have hKM : K0 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
    exact hnb.trans (mul_le_mul_of_nonneg_right hKM ENNReal.toReal_nonneg)
  · rw [mem_closedBall_zero_iff, not_le] at hw
    have hh_int : Integrable h volume := by
      have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) R0)) :=
        isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
      have h2 := (integrable_indicator_iff measurableSet_closedBall).2
        ((hh.restrict (closedBall (0 : ℂ) R0)).integrable (by norm_num))
      rwa [indicator_eq_self.2 hsupp0] at h2
    have hL1 : ∫ z, ‖h z‖ ∂volume ≤
        (eLpNorm h 4 volume).toReal *
          (volume (closedBall (0 : ℂ) R0)).toReal ^ (3 / 4 : ℝ) := by
      have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (μ := volume.restrict (closedBall (0 : ℂ) R0)) (f := h) (p := 1) (q := 4)
        (by norm_num) hh.aestronglyMeasurable.restrict
      have h1eq : ∫ z, ‖h z‖ ∂volume =
          (eLpNorm h 1 (volume.restrict (closedBall (0 : ℂ) R0))).toReal := by
        rw [eLpNorm_one_eq_lintegral_eNorm hh.aestronglyMeasurable.restrict]
        simp_rw [← ofReal_norm]
        rw [← integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _)
          hh.aestronglyMeasurable.restrict.norm]
        symm
        rw [← integral_indicator measurableSet_closedBall]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        by_cases hmem : z ∈ closedBall (0 : ℂ) R0
        · simp [indicator_of_mem hmem]
        · have hz0 : h z = 0 := notMem_support.mp fun h0 ↦ hmem (hsupp0 h0)
          simp [hz0, indicator_of_notMem hmem]
      have h4le : eLpNorm h 4 (volume.restrict (closedBall (0 : ℂ) R0)) ≤ eLpNorm h 4 volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
      have hexp : (1 / (1 : ℝ≥0∞).toReal - 1 / (4 : ℝ≥0∞).toReal : ℝ) = 3 / 4 := by norm_num
      rw [Measure.restrict_apply_univ, hexp] at hcomp
      have hfin : eLpNorm h 4 volume * (volume (closedBall (0 : ℂ) R0)) ^ (3 / 4 : ℝ) ≠ ⊤ :=
        ENNReal.mul_ne_top hh.eLpNorm_lt_top.ne
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_closedBall_lt_top.ne)
      rw [h1eq]
      calc (eLpNorm h 1 (volume.restrict (closedBall (0 : ℂ) R0))).toReal
          ≤ (eLpNorm h 4 volume *
              (volume (closedBall (0 : ℂ) R0)) ^ (3 / 4 : ℝ)).toReal :=
            ENNReal.toReal_mono hfin (hcomp.trans (mul_le_mul_left h4le _))
        _ = (eLpNorm h 4 volume).toReal *
              (volume (closedBall (0 : ℂ) R0)).toReal ^ (3 / 4 : ℝ) := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_rpow]
    have hbd : ‖cauchyTransform h w‖ ≤ Real.pi⁻¹ * ∫ z, ‖h z‖ ∂volume := by
      rw [cauchyTransform_apply, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ‖∫ z, (w - z)⁻¹ • h z‖
          ≤ ∫ z, ‖(w - z)⁻¹ • h z‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ z, ‖h z‖ := by
            refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hh_int.norm
              (.of_forall fun z ↦ ?_)
            dsimp only
            by_cases hmem : z ∈ closedBall (0 : ℂ) R0
            · rw [mem_closedBall_zero_iff] at hmem
              rw [norm_smul, norm_inv]
              have hge1 : 1 ≤ ‖w - z‖ := by
                have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
                  have := norm_add_le (w - z) z; simpa using this
                linarith
              calc ‖w - z‖⁻¹ * ‖h z‖ ≤ 1 * ‖h z‖ :=
                    mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hge1) (norm_nonneg _)
                _ = ‖h z‖ := one_mul _
            · have hz0 : h z = 0 := notMem_support.mp fun h0 ↦ hmem (hsupp0 h0)
              simp [hz0]
    have hPM : Real.pi⁻¹ * (volume (closedBall (0 : ℂ) R0)).toReal ^ (3 / 4 : ℝ) ≤ M :=
      (le_max_right _ _).trans (le_max_left _ _)
    calc ‖cauchyTransform h w‖
        ≤ Real.pi⁻¹ * ∫ z, ‖h z‖ ∂volume := hbd
      _ ≤ Real.pi⁻¹ * ((eLpNorm h 4 volume).toReal *
            (volume (closedBall (0 : ℂ) R0)).toReal ^ (3 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hL1 (by positivity)
      _ = (Real.pi⁻¹ * (volume (closedBall (0 : ℂ) R0)).toReal ^ (3 / 4 : ℝ)) *
            (eLpNorm h 4 volume).toReal := by ring
      _ ≤ M * (eLpNorm h 4 volume).toReal :=
          mul_le_mul_of_nonneg_right hPM ENNReal.toReal_nonneg

/-- Pointwise a.e. convergence of uniformly bounded, uniformly supported small Beltrami
coefficients implies $L^4$ convergence of `beltramiSourceLp` and uniform convergence of
`beltramiMap` on all of $\mathbb{C}$. -/
theorem tendsto_beltramiSourceLp_and_tendstoUniformly_beltramiMap_of_ae {R : ℝ}
    {μs : ℕ → ℂ → ℂ} {μ : ℂ → ℂ}
    (hμsm : ∀ k, AEStronglyMeasurable (μs k) volume)
    (hμsb : ∀ k, ∀ᵐ z ∂volume, ‖μs k z‖ ≤ beltramiEps)
    (hμssupp : ∀ k, support (μs k) ⊆ closedBall (0 : ℂ) R)
    (hμm : AEStronglyMeasurable μ volume)
    (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ beltramiEps)
    (hμsupp : support μ ⊆ closedBall (0 : ℂ) R)
    (hae : ∀ᵐ z ∂volume, Tendsto (fun k ↦ μs k z) atTop (𝓝 (μ z))) :
    Tendsto (fun k ↦ beltramiSourceLp (hμsm k) (hμsb k) (hμssupp k)) atTop
      (𝓝 (beltramiSourceLp hμm hμb hμsupp)) ∧
    TendstoUniformly (fun k ↦ beltramiMap (hμsm k) (hμsb k) (hμssupp k))
      (beltramiMap hμm hμb hμsupp) atTop := by
  set hLp := beltramiSourceLp hμm hμb hμsupp
  set Th := beurlingT4 hLp
  set μ₀ : ℂ → ℂ := hμm.mk μ
  have hμ₀_sm : StronglyMeasurable μ₀ := hμm.stronglyMeasurable_mk
  have hμ₀_ae : μ =ᵐ[volume] μ₀ := hμm.ae_eq_mk
  set μs₀ : ℕ → ℂ → ℂ := fun k ↦ (hμsm k).mk (μs k)
  have hμs₀_sm : ∀ k, StronglyMeasurable (μs₀ k) := fun k ↦ (hμsm k).stronglyMeasurable_mk
  have hμs₀_ae : ∀ k, μs k =ᵐ[volume] μs₀ k := fun k ↦ (hμsm k).ae_eq_mk
  set Th₀ : ℂ → ℂ := (Lp.memLp Th).aestronglyMeasurable.mk Th
  have hTh₀_sm : StronglyMeasurable Th₀ := (Lp.memLp Th).aestronglyMeasurable.stronglyMeasurable_mk
  have hTh₀_ae : (Th : ℂ → ℂ) =ᵐ[volume] Th₀ := (Lp.memLp Th).aestronglyMeasurable.ae_eq_mk
  have hae₀ : ∀ᵐ z ∂volume, Tendsto (fun k ↦ μs₀ k z) atTop (𝓝 (μ₀ z)) := by
    have hall : ∀ᵐ z ∂volume, ∀ k, μs k z = μs₀ k z := ae_all_iff.mpr hμs₀_ae
    filter_upwards [hae, hμ₀_ae, hall] with z hz h0 hk
    rw [← h0]
    exact hz.congr hk
  have h4 : (4 : ℝ≥0∞) ≠ 0 := by norm_num
  have h4t : (4 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  -- 1. eLpNorm (μs k - μ) 4 → 0 by dominated convergence on closedBall 0 R.
  have hμ_lim : Tendsto (fun k ↦ (eLpNorm (μs k - μ) 4 volume).toReal) atTop (𝓝 0) := by
    have hl : Tendsto
        (fun k ↦ ∫⁻ z, ‖μs₀ k z - μ₀ z‖ₑ ^ (4 : ℝ) ∂volume) atTop (𝓝 0) := by
      have h0 : ∫⁻ _ : ℂ, (0 : ℝ≥0∞) ∂volume = 0 := lintegral_zero
      rw [← h0]
      refine tendsto_lintegral_of_dominated_convergence
        (bound := (closedBall (0 : ℂ) R).indicator
          (fun _ ↦ ENNReal.ofReal (2 * beltramiEps) ^ (4 : ℝ))) ?_ ?_ ?_ ?_
      · exact fun k ↦ ((hμs₀_sm k).sub hμ₀_sm).measurable.eNorm.pow_const (4 : ℝ)
      · intro k
        filter_upwards [hμsb k, hμb, hμs₀_ae k, hμ₀_ae] with z hbk hb hk h0
        rw [← hk, ← h0]
        by_cases hmem : z ∈ closedBall (0 : ℂ) R
        · rw [indicator_of_mem hmem]
          refine ENNReal.rpow_le_rpow ?_ (by positivity)
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (by linarith))
        · rw [indicator_of_notMem hmem]
          have h1 : μs k z = 0 := notMem_support.mp fun h ↦ hmem (hμssupp k h)
          have h2 : μ z = 0 := notMem_support.mp fun h ↦ hmem (hμsupp h)
          simp [h1, h2]
      · rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
        exact ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
          measure_closedBall_lt_top.ne
      · filter_upwards [hae₀] with z hz
        have hsub : Tendsto (fun k ↦ ‖μs₀ k z - μ₀ z‖ₑ) atTop (𝓝 0) := by
          have h1 : Tendsto (fun k ↦ ‖μs₀ k z - μ₀ z‖) atTop (𝓝 0) := by
            simpa [sub_self] using (hz.sub (tendsto_const_nhds (x := μ₀ z))).norm
          have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
          simpa [Function.comp_def, ofReal_norm] using h2
        simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 4)] using
          ((ENNReal.continuous_rpow_const (y := (4 : ℝ))).continuousAt.tendsto).comp hsub
    have hrpow :=
      (ENNReal.continuous_rpow_const (y := (1 / 4 : ℝ))).continuousAt.tendsto.comp hl
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hrpow
    have hto := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hrpow
    simp only [ENNReal.toReal_zero] at hto
    refine hto.congr fun k ↦ ?_
    simp only [Function.comp_def]
    congr 1
    have hae_sub : (μs k - μ) =ᵐ[volume] (μs₀ k - μ₀) := by
      filter_upwards [hμs₀_ae k, hμ₀_ae] with z h1 h2
      simp [h1, h2]
    rw [eLpNorm_congr_ae hae_sub,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal h4 h4t ((hμs₀_sm k).sub hμ₀_sm).aestronglyMeasurable]
    simp [ENNReal.toReal_ofNat]
  -- 2. eLpNorm ((μs k - μ) * Th) 4 → 0 by dominated convergence with bound (2 ε₀) |Th|.
  have hprod_lim :
      Tendsto (fun k ↦ (eLpNorm (fun z ↦ (μs k z - μ z) * (Th : ℂ → ℂ) z) 4 volume).toReal)
        atTop (𝓝 0) := by
    have hl : Tendsto
        (fun k ↦ ∫⁻ z, ‖(μs₀ k z - μ₀ z) * Th₀ z‖ₑ ^ (4 : ℝ) ∂volume) atTop (𝓝 0) := by
      have h0 : ∫⁻ _ : ℂ, (0 : ℝ≥0∞) ∂volume = 0 := lintegral_zero
      rw [← h0]
      refine tendsto_lintegral_of_dominated_convergence
        (bound := fun z ↦ ENNReal.ofReal (2 * beltramiEps) ^ (4 : ℝ) * ‖Th₀ z‖ₑ ^ (4 : ℝ))
        ?_ ?_ ?_ ?_
      · exact fun k ↦ (((hμs₀_sm k).sub hμ₀_sm).mul hTh₀_sm).measurable.eNorm.pow_const (4 : ℝ)
      · intro k
        filter_upwards [hμsb k, hμb, hμs₀_ae k, hμ₀_ae] with z hbk hb hk h0
        rw [← hk, ← h0, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
        refine mul_le_mul_left (ENNReal.rpow_le_rpow ?_ (by positivity)) _
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (by linarith))
      · rw [lintegral_const_mul _ (hTh₀_sm.measurable.eNorm.pow_const (4 : ℝ))]
        refine ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top) ?_
        have hmem := ((Lp.memLp Th).ae_eq hTh₀_ae).eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h4 h4t hTh₀_sm.aestronglyMeasurable] at hmem
        simpa [ENNReal.toReal_ofNat] using
          ((ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 4)).mp hmem).ne
      · filter_upwards [hae₀] with z hz
        have hsub : Tendsto (fun k ↦ ‖(μs₀ k z - μ₀ z) * Th₀ z‖ₑ) atTop (𝓝 0) := by
          have h1 : Tendsto (fun k ↦ ‖(μs₀ k z - μ₀ z) * Th₀ z‖) atTop (𝓝 0) := by
            simpa [sub_self] using
              ((hz.sub (tendsto_const_nhds (x := μ₀ z))).mul (tendsto_const_nhds (x := Th₀ z))).norm
          have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
          simpa [Function.comp_def, ofReal_norm] using h2
        simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 4)] using
          ((ENNReal.continuous_rpow_const (y := (4 : ℝ))).continuousAt.tendsto).comp hsub
    have hrpow :=
      (ENNReal.continuous_rpow_const (y := (1 / 4 : ℝ))).continuousAt.tendsto.comp hl
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hrpow
    have hto := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hrpow
    simp only [ENNReal.toReal_zero] at hto
    refine hto.congr fun k ↦ ?_
    simp only [Function.comp_def]
    congr 1
    have hae_p : (fun z ↦ (μs k z - μ z) * (Th : ℂ → ℂ) z) =ᵐ[volume]
        ((μs₀ k - μ₀) * Th₀) := by
      filter_upwards [hμs₀_ae k, hμ₀_ae, hTh₀_ae] with z h1 h2 h3
      simp [h1, h2, h3]
    rw [eLpNorm_congr_ae hae_p,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal h4 h4t
        (((hμs₀_sm k).sub hμ₀_sm).mul hTh₀_sm).aestronglyMeasurable]
    simp [ENNReal.toReal_ofNat]
  -- 3. Combine via resolvent identity: h_k - h = (I - M_{μ_k} T_4)⁻¹((μ_k - μ) + (μ_k - μ) T_4 h).
  have hLp_lim :
      Tendsto (fun k ↦ beltramiSourceLp (hμsm k) (hμsb k) (hμssupp k)) atTop (𝓝 hLp) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hsum_lim : Tendsto (fun k ↦ 2 * ((eLpNorm (μs k - μ) 4 volume).toReal +
        (eLpNorm (fun z ↦ (μs k z - μ z) * (Th : ℂ → ℂ) z) 4 volume).toReal)) atTop (𝓝 0) := by
      simpa using (hμ_lim.add hprod_lim).const_mul 2
    filter_upwards [(Metric.tendsto_nhds.mp hsum_lim) ε hε] with k hk
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hk
    rw [dist_eq_norm]
    have hm_sub : MemLp (μs k - μ) 4 volume :=
      (memLp4_of_support_subset_closedBall (hμsm k) (hμsb k) (hμssupp k)).sub
        (memLp4_of_support_subset_closedBall hμm hμb hμsupp)
    have h2b : ∀ᵐ z ∂volume, ‖(μs k - μ) z‖ ≤ 2 * beltramiEps := by
      filter_upwards [hμsb k, hμb] with z h1 h2
      exact (norm_sub_le _ _).trans (by linarith)
    set Mdiff := mulLp4CLM (μs k - μ) ((hμsm k).sub hμm)
      (by have := beltramiEps_pos; positivity) h2b
    set rhs := hm_sub.toLp (μs k - μ) + Mdiff Th
    have hdiff_eq : beltramiSourceLp (hμsm k) (hμsb k) (hμssupp k) - hLp =
        beltramiInvL4 (μs k) (hμsm k) (hμsb k) rhs := by
      refine beltramiInvL4_unique (μs k) (hμsm k) (hμsb k) ?_
      have heq_k := beltramiInvL4_apply_sub (μs k) (hμsm k) (hμsb k)
        ((memLp4_of_support_subset_closedBall (hμsm k) (hμsb k) (hμssupp k)).toLp (μs k))
      have heq_0 := beltramiInvL4_apply_sub μ hμm hμb
        ((memLp4_of_support_subset_closedBall hμm hμb hμsupp).toLp μ)
      rw [← beltramiSourceLp_def (hμsm k) (hμsb k) (hμssupp k)] at heq_k
      rw [← beltramiSourceLp_def hμm hμb hμsupp] at heq_0
      set hkLp := beltramiSourceLp (hμsm k) (hμsb k) (hμssupp k)
      have hsub_op : (hkLp - hLp) -
          beltramiOpL4 (μs k) (hμsm k) beltramiEps_pos.le (hμsb k) (hkLp - hLp) =
          (hkLp - beltramiOpL4 (μs k) (hμsm k) beltramiEps_pos.le (hμsb k) hkLp) -
            (hLp - beltramiOpL4 μ hμm beltramiEps_pos.le hμb hLp) +
            (beltramiOpL4 (μs k) (hμsm k) beltramiEps_pos.le (hμsb k) hLp -
              beltramiOpL4 μ hμm beltramiEps_pos.le hμb hLp) := by
        rw [map_sub]; abel
      rw [hsub_op, heq_k, heq_0]
      apply Lp.ext
      filter_upwards [
        Lp.coeFn_add ((memLp4_of_support_subset_closedBall (hμsm k) (hμsb k) (hμssupp k)).toLp
            (μs k) - (memLp4_of_support_subset_closedBall hμm hμb hμsupp).toLp μ)
          (beltramiOpL4 (μs k) (hμsm k) beltramiEps_pos.le (hμsb k) hLp -
            beltramiOpL4 μ hμm beltramiEps_pos.le hμb hLp),
        Lp.coeFn_sub ((memLp4_of_support_subset_closedBall (hμsm k) (hμsb k) (hμssupp k)).toLp
            (μs k)) ((memLp4_of_support_subset_closedBall hμm hμb hμsupp).toLp μ),
        Lp.coeFn_sub (beltramiOpL4 (μs k) (hμsm k) beltramiEps_pos.le (hμsb k) hLp)
          (beltramiOpL4 μ hμm beltramiEps_pos.le hμb hLp),
        (memLp4_of_support_subset_closedBall (hμsm k) (hμsb k) (hμssupp k)).coeFn_toLp,
        (memLp4_of_support_subset_closedBall hμm hμb hμsupp).coeFn_toLp,
        coeFn_mulLp4CLM (μs k) (hμsm k) beltramiEps_pos.le (hμsb k) Th,
        coeFn_mulLp4CLM μ hμm beltramiEps_pos.le hμb Th,
        Lp.coeFn_add (hm_sub.toLp (μs k - μ)) (Mdiff Th),
        hm_sub.coeFn_toLp,
        coeFn_mulLp4CLM (μs k - μ) ((hμsm k).sub hμm) (by have := beltramiEps_pos; positivity)
          h2b Th] with z a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
      simp only [Pi.add_apply, Pi.sub_apply, beltramiOpL4_apply] at a1 a2 a3 a8 ⊢
      rw [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]
      simp only [Pi.sub_apply]
      ring
    rw [hdiff_eq]
    have hnorm_rhs : ‖rhs‖ ≤ (eLpNorm (μs k - μ) 4 volume).toReal +
        (eLpNorm (fun z ↦ (μs k z - μ z) * (Th : ℂ → ℂ) z) 4 volume).toReal := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [Lp.norm_def, eLpNorm_congr_ae hm_sub.coeFn_toLp]
      · rw [Lp.norm_def, eLpNorm_congr_ae
          (coeFn_mulLp4CLM (μs k - μ) ((hμsm k).sub hμm)
            (by have := beltramiEps_pos; positivity) h2b Th)]
        simp only [Pi.sub_apply]
        exact le_rfl
    exact ((norm_beltramiInvL4_apply_le (μs k) (hμsm k) (hμsb k) rhs).trans
      (mul_le_mul_of_nonneg_left hnorm_rhs zero_le_two)).trans_lt hk
  -- 4. Uniform convergence of beltramiMap from L^4 convergence of beltramiSourceLp.
  refine ⟨hLp_lim, ?_⟩
  obtain ⟨M, hM_pos, hM⟩ := exists_cauchyTransform_sup_bound R
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hLp_lim) (ε / M) (div_pos hε hM_pos)] with k hk w
  rw [dist_eq_norm] at hk ⊢
  rw [beltramiMap_apply, beltramiMap_apply]
  set hk_pt := beltramiSource (hμsm k) (hμsb k) (hμssupp k)
  set h_pt := beltramiSource hμm hμb hμsupp
  have hsub_pt : (w + cauchyTransform h_pt w) - (w + cauchyTransform hk_pt w) =
      cauchyTransform (h_pt - hk_pt) w := by
    have hlin : cauchyTransform h_pt w - cauchyTransform hk_pt w =
        cauchyTransform (h_pt - hk_pt) w := by
      simp only [cauchyTransform_apply, ← smul_sub]
      congr 1
      have hi1 := integrable_sub_inv_smul_of_memLp (p := 4) (q := 4 / 3) four_thirds_lt_two
        (memLp_beltramiSource hμm hμb hμsupp) (support_beltramiSource_subset hμm hμb hμsupp) w
      have hi2 := integrable_sub_inv_smul_of_memLp (p := 4) (q := 4 / 3) four_thirds_lt_two
        (memLp_beltramiSource (hμsm k) (hμsb k) (hμssupp k))
        (support_beltramiSource_subset (hμsm k) (hμsb k) (hμssupp k)) w
      rw [← integral_sub hi1 hi2]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      simp only [smul_eq_mul, Pi.sub_apply]
      dsimp only [h_pt, hk_pt]
      ring
    calc (w + cauchyTransform h_pt w) - (w + cauchyTransform hk_pt w)
        = cauchyTransform h_pt w - cauchyTransform hk_pt w := by ring
      _ = cauchyTransform (h_pt - hk_pt) w := hlin
  rw [hsub_pt]
  have hmem_diff : MemLp (h_pt - hk_pt) 4 volume :=
    (memLp_beltramiSource hμm hμb hμsupp).sub
      (memLp_beltramiSource (hμsm k) (hμsb k) (hμssupp k))
  have hsupp_diff : support (h_pt - hk_pt) ⊆ closedBall (0 : ℂ) R := fun z hz ↦ by
    by_contra hnot
    apply hz
    have h1 : h_pt z = 0 := notMem_support.mp fun h ↦ hnot (support_beltramiSource_subset _ _ _ h)
    have h2 : hk_pt z = 0 := notMem_support.mp fun h ↦ hnot (support_beltramiSource_subset _ _ _ h)
    simp [h1, h2]
  have heLp_eq : (eLpNorm (h_pt - hk_pt) 4 volume).toReal =
      ‖beltramiSourceLp (hμsm k) (hμsb k) (hμssupp k) - hLp‖ := by
    rw [norm_sub_rev, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [beltramiSource_ae_eq_beltramiSourceLp hμm hμb hμsupp,
      beltramiSource_ae_eq_beltramiSourceLp (hμsm k) (hμsb k) (hμssupp k),
      Lp.coeFn_sub hLp (beltramiSourceLp (hμsm k) (hμsb k) (hμssupp k))] with z a1 a2 a3
    simp only [Pi.sub_apply] at a3 ⊢
    dsimp only [h_pt, hk_pt]
    rw [a1, a2, a3]
  calc ‖cauchyTransform (h_pt - hk_pt) w‖
      ≤ M * (eLpNorm (h_pt - hk_pt) 4 volume).toReal := hM hmem_diff hsupp_diff w
    _ = M * ‖beltramiSourceLp (hμsm k) (hμsb k) (hμssupp k) - hLp‖ := by rw [heLp_eq]
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hk hM_pos
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-- Smooth compactly supported approximation of any bounded compactly supported measurable
Beltrami coefficient `μ`, converging both in $L^4$ and pointwise a.e. -/
theorem exists_smooth_approx_beltrami {μ : ℂ → ℂ} {R : ℝ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ beltramiEps)
    (hμsupp : support μ ⊆ closedBall (0 : ℂ) R) :
    ∃ μs : ℕ → ℂ → ℂ,
      (∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (μs k)) ∧
      (∀ k, HasCompactSupport (μs k)) ∧
      (∀ k z, ‖μs k z‖ ≤ beltramiEps) ∧
      (∀ k, support (μs k) ⊆ closedBall (0 : ℂ) (max R 0 + 1)) ∧
      (∀ᵐ z ∂volume, Tendsto (fun k ↦ μs k z) atTop (𝓝 (μ z))) ∧
      Tendsto (fun k ↦ eLpNorm (μs k - μ) 4 volume) atTop (𝓝 0) := by
  have hμ_mem : MemLp μ 4 volume := memLp4_of_support_subset_closedBall hμm hμb hμsupp
  have hμ_locInt : LocallyIntegrable μ volume := hμ_mem.locallyIntegrable (by norm_num)
  set μraw : ℕ → ℂ → ℂ := fun m ↦
    (mollifyBump m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] μ
  have hraw_sm : ∀ m, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (μraw m) := fun m ↦
    (mollifyBump m).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (mollifyBump m).contDiff_normed hμ_locInt
  have hraw_supp : ∀ m, support (μraw m) ⊆ closedBall (0 : ℂ) (max R 0 + 1) :=
    support_mollifyBump_convolution_subset hμsupp
  have hraw_cs : ∀ m, HasCompactSupport (μraw m) := fun m ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (max R 0 + 1))
      (hraw_supp m)
  have hraw_b : ∀ m z, ‖μraw m z‖ ≤ beltramiEps := fun m z ↦ by
    dsimp only [μraw]
    rw [convolution_def]
    have hmp := Measure.measurePreserving_sub_left (volume : Measure ℂ) z
    have hsub_b : ∀ᵐ t ∂volume, ‖μ (z - t)‖ ≤ beltramiEps := hmp.quasiMeasurePreserving.ae hμb
    have hni : Integrable (fun t ↦ (mollifyBump m).normed volume t * beltramiEps) volume :=
      (mollifyBump m).integrable_normed.mul_const beltramiEps
    calc ‖∫ t, (mollifyBump m).normed volume t • μ (z - t) ∂volume‖
        ≤ ∫ t, ‖(mollifyBump m).normed volume t • μ (z - t)‖ ∂volume :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t, (mollifyBump m).normed volume t * beltramiEps ∂volume := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hni ?_
          filter_upwards [hsub_b] with t ht
          rw [norm_smul, Real.norm_of_nonneg ((mollifyBump m).nonneg_normed t)]
          exact mul_le_mul_of_nonneg_left ht ((mollifyBump m).nonneg_normed t)
      _ = (∫ t, (mollifyBump m).normed volume t ∂volume) * beltramiEps := integral_mul_const _ _
      _ = beltramiEps := by rw [(mollifyBump m).integral_normed, one_mul]
  have hL4 : Tendsto (fun m ↦ eLpNorm (μraw m - μ) 4 volume) atTop (𝓝 0) :=
    tendsto_eLpNorm_normed_convolution_sub ENNReal.ofNat_ne_top tendsto_mollifyBump_rOut hμ_mem
  have hmeas : TendstoInMeasure volume μraw atTop μ :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (4 : ℝ≥0∞) ≠ 0) hL4
  obtain ⟨ns, hns_mono, hns_ae⟩ := hmeas.exists_seq_tendsto_ae
  refine ⟨fun k ↦ μraw (ns k), fun k ↦ hraw_sm (ns k), fun k ↦ hraw_cs (ns k),
    fun k ↦ hraw_b (ns k), fun k ↦ hraw_supp (ns k), hns_ae, hL4.comp hns_mono.tendsto_atTop⟩

end UniformConvergence

section GlobalHomeomorphism

/-- Uniform displacement and lower $1/2$-Hölder bounds for arbitrary measurable small-distortion
Beltrami maps, depending only on the support radius `R`. -/
theorem exists_uniform_beltramiMap_bounds (R : ℝ) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧
      ∀ {μ : ℂ → ℂ} (hμm : AEStronglyMeasurable μ volume)
        (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ beltramiEps)
        (hμsupp : support μ ⊆ closedBall (0 : ℂ) R),
        let ψ := beltramiMap hμm hμb hμsupp
        (∀ w, ‖ψ w - w‖ ≤ C₀) ∧
        (∀ z₁ z₂,
          ‖z₁ - z₂‖ ≤ ‖ψ z₁ - ψ z₂‖ + C₁ * ‖ψ z₁ - ψ z₂‖ ^ (1 / 2 : ℝ)) := by
  set R' := max R 0 + 1
  obtain ⟨C₀, C₁, hC₀, hC₁, hbd⟩ := exists_uniform_beltramiSmooth_bounds R'
  refine ⟨C₀, C₁, hC₀, hC₁, fun {μ} hμm hμb hμsupp ↦ ?_⟩
  intro ψ
  obtain ⟨μs, hsm, hcs, hb, hsupp, hae, _⟩ := exists_smooth_approx_beltrami hμm hμb hμsupp
  have hμsupp' : support μ ⊆ closedBall (0 : ℂ) R' :=
    hμsupp.trans (closedBall_subset_closedBall (by dsimp only [R']; linarith [le_max_left R 0]))
  have hunif := (tendsto_beltramiSourceLp_and_tendstoUniformly_beltramiMap_of_ae
    (fun k ↦ (hsm k).continuous.aestronglyMeasurable) (fun k ↦ .of_forall (hb k)) hsupp
    hμm hμb hμsupp' hae).2
  have hpt : ∀ z, Tendsto (fun k ↦ beltramiMap (hsm k).continuous.aestronglyMeasurable
      (.of_forall (hb k)) (hsupp k) z) atTop (𝓝 (ψ z)) := fun z ↦ by
    have h := hunif.tendsto_at z
    have heq : beltramiMap hμm hμb hμsupp' z = ψ z := rfl
    rwa [heq] at h
  refine ⟨fun w ↦ ?_, fun z₁ z₂ ↦ ?_⟩
  · refine le_of_tendsto ((hpt w).sub tendsto_const_nhds).norm (.of_forall fun k ↦ ?_)
    exact (hbd (hsm k) (hcs k) (hb k) (hsupp k)).1 w
  · have hlim : Tendsto (fun k ↦
        ‖beltramiMap (hsm k).continuous.aestronglyMeasurable (.of_forall (hb k)) (hsupp k) z₁ -
          beltramiMap (hsm k).continuous.aestronglyMeasurable (.of_forall (hb k)) (hsupp k) z₂‖ +
        C₁ * ‖beltramiMap (hsm k).continuous.aestronglyMeasurable (.of_forall (hb k)) (hsupp k) z₁ -
          beltramiMap (hsm k).continuous.aestronglyMeasurable (.of_forall (hb k)) (hsupp k) z₂‖ ^
            (1 / 2 : ℝ)) atTop
        (𝓝 (‖ψ z₁ - ψ z₂‖ + C₁ * ‖ψ z₁ - ψ z₂‖ ^ (1 / 2 : ℝ))) := by
      have hd := ((hpt z₁).sub (hpt z₂)).norm
      have hr : Tendsto (fun k ↦
          ‖beltramiMap (hsm k).continuous.aestronglyMeasurable (.of_forall (hb k)) (hsupp k) z₁ -
            beltramiMap (hsm k).continuous.aestronglyMeasurable (.of_forall (hb k))
              (hsupp k) z₂‖ ^ (1 / 2 : ℝ)) atTop (𝓝 (‖ψ z₁ - ψ z₂‖ ^ (1 / 2 : ℝ))) :=
        ((Real.continuous_rpow_const (by norm_num)).tendsto _).comp hd
      exact hd.add (hr.const_mul C₁)
    exact ge_of_tendsto hlim (.of_forall fun k ↦ (hbd (hsm k) (hcs k) (hb k) (hsupp k)).2 z₁ z₂)

/-- Every measurable small-distortion compactly supported Beltrami map is continuous on $\mathbb{C}$
(in fact $1/2$-Hölder continuous). -/
theorem continuous_beltramiMap {μ : ℂ → ℂ} {R : ℝ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ beltramiEps)
    (hμsupp : support μ ⊆ closedBall (0 : ℂ) R) :
    Continuous (beltramiMap hμm hμb hμsupp) := by
  obtain ⟨C, hC, hhold⟩ := exists_holder_cauchyTransform_memLp4
  set h := beltramiSource hμm hμb hμsupp
  have hcontP : Continuous (cauchyTransform h) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    set K := C * (eLpNorm h 4 volume).toReal + 1
    have hK : 0 < K := by positivity
    refine ⟨(ε / K) ^ 2, by positivity, fun y hy ↦ ?_⟩
    rw [dist_eq_norm] at hy ⊢
    have h1 := hhold (memLp_beltramiSource hμm hμb hμsupp)
      (support_beltramiSource_subset hμm hμb hμsupp) y x
    have hsq : ‖y - x‖ ^ (1 / 2 : ℝ) < ε / K := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (by positivity : 0 ≤ ε / K)]
      exact Real.sqrt_lt_sqrt (norm_nonneg _) hy
    calc ‖cauchyTransform h y - cauchyTransform h x‖
        ≤ C * (eLpNorm h 4 volume).toReal * ‖y - x‖ ^ (1 / 2 : ℝ) := h1
      _ ≤ K * ‖y - x‖ ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith)
            (Real.rpow_nonneg (norm_nonneg _) _)
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hsq hK
      _ = ε := mul_div_cancel₀ ε hK.ne'
  have heq : beltramiMap hμm hμb hμsupp = fun z ↦ z + cauchyTransform h z :=
    funext (beltramiMap_apply hμm hμb hμsupp)
  rw [heq]
  exact continuous_id.add hcontP

/-- Every measurable small-distortion compactly supported Beltrami map is bijective on $\mathbb{C}$.
-/
theorem bijective_beltramiMap {μ : ℂ → ℂ} {R : ℝ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ beltramiEps)
    (hμsupp : support μ ⊆ closedBall (0 : ℂ) R) :
    Bijective (beltramiMap hμm hμb hμsupp) := by
  set ψ := beltramiMap hμm hμb hμsupp
  set R' := max R 0 + 1
  obtain ⟨C₀, C₁, _, _, hbd_sm⟩ := exists_uniform_beltramiSmooth_bounds R'
  obtain ⟨C₀', C₁', _, _, hbd_m⟩ := exists_uniform_beltramiMap_bounds R
  have ⟨_, hhold⟩ := hbd_m hμm hμb hμsupp
  constructor
  · intro z₁ z₂ heq
    have h0 := hhold z₁ z₂
    dsimp only [ψ] at heq
    rw [heq, sub_self, norm_zero, Real.zero_rpow (by norm_num), mul_zero, add_zero] at h0
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  · intro w
    obtain ⟨μs, hsm, hcs, hb, hsupp, hae, _⟩ := exists_smooth_approx_beltrami hμm hμb hμsupp
    have hμsupp' : support μ ⊆ closedBall (0 : ℂ) R' :=
      hμsupp.trans (closedBall_subset_closedBall (by dsimp only [R']; linarith [le_max_left R 0]))
    have hunif := (tendsto_beltramiSourceLp_and_tendstoUniformly_beltramiMap_of_ae
      (fun k ↦ (hsm k).continuous.aestronglyMeasurable) (fun k ↦ .of_forall (hb k)) hsupp
      hμm hμb hμsupp' hae).2
    choose es hes_eq _ _ _ using fun k ↦ exists_beltramiSmoothHomeo (hsm k) (hcs k) (hb k) (hsupp k)
    set zs : ℕ → ℂ := fun k ↦ (es k).symm w
    have hzs_mem : ∀ k, zs k ∈ closedBall w C₀ := fun k ↦ by
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
      have h1 := (hbd_sm (hsm k) (hcs k) (hb k) (hsupp k)).1 (zs k)
      have hew : beltramiMap (hsm k).continuous.aestronglyMeasurable (.of_forall (hb k))
          (hsupp k) (zs k) = w := by
        rw [← hes_eq k (zs k)]; exact (es k).apply_symm_apply w
      rwa [hew] at h1
    obtain ⟨z, _, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall w C₀).tendsto_subseq hzs_mem
    refine ⟨z, ?_⟩
    have hψ_cont : Continuous ψ := continuous_beltramiMap hμm hμb hμsupp
    have hlim_ψ : Tendsto (fun j ↦ ψ (zs (φ j))) atTop (𝓝 (ψ z)) :=
      (hψ_cont.tendsto z).comp hφ_lim
    have hlim_w : Tendsto (fun j ↦ ψ (zs (φ j))) atTop (𝓝 w) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformly_iff.mp hunif) ε hε)
      refine eventually_atTop.mpr ⟨N, fun j hj ↦ ?_⟩
      have h1 := hN (φ j) (hj.trans (hφ_mono.id_le j)) (zs (φ j))
      have hew : beltramiMap (hsm (φ j)).continuous.aestronglyMeasurable
          (.of_forall (hb (φ j))) (hsupp (φ j)) (zs (φ j)) = w := by
        rw [← hes_eq (φ j) (zs (φ j))]; exact (es (φ j)).apply_symm_apply w
      have hψeq : beltramiMap hμm hμb hμsupp' (zs (φ j)) = ψ (zs (φ j)) := rfl
      rw [hew, hψeq] at h1
      simpa [dist_comm] using h1
    exact tendsto_nhds_unique hlim_ψ hlim_w

/-- Global homeomorphism `ℂ ≃ₜ ℂ` solving the measurable Beltrami equation for any compactly
supported measurable `μ` with `‖μ‖_∞ ≤ beltramiEps` a.e. -/
noncomputable def beltramiHomeo {μ : ℂ → ℂ} {R : ℝ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ beltramiEps)
    (hμsupp : support μ ⊆ closedBall (0 : ℂ) R) : ℂ ≃ₜ ℂ where
  toEquiv := Equiv.ofBijective (beltramiMap hμm hμb hμsupp) (bijective_beltramiMap hμm hμb hμsupp)
  continuous_toFun := continuous_beltramiMap hμm hμb hμsupp
  continuous_invFun := by
    obtain ⟨_, C₁, _, hC₁, hbd⟩ := exists_uniform_beltramiMap_bounds R
    have hhold := (hbd hμm hμb hμsupp).2
    rw [Metric.continuous_iff]
    intro w ε hε
    set δ := min (ε / 2) ((ε / (2 * C₁)) ^ 2)
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    refine ⟨δ, hδ, fun w' hw' ↦ ?_⟩
    set e := Equiv.ofBijective (beltramiMap hμm hμb hμsupp) (bijective_beltramiMap hμm hμb hμsupp)
    have h1 := hhold (e.symm w') (e.symm w)
    have he1 : beltramiMap hμm hμb hμsupp (e.symm w') = w' := e.apply_symm_apply w'
    have he2 : beltramiMap hμm hμb hμsupp (e.symm w) = w := e.apply_symm_apply w
    rw [he1, he2] at h1
    rw [dist_eq_norm] at hw' ⊢
    have hlt1 : ‖w' - w‖ < ε / 2 := hw'.trans_le (min_le_left _ _)
    have hlt2 : ‖w' - w‖ < (ε / (2 * C₁)) ^ 2 := hw'.trans_le (min_le_right _ _)
    have hrpow : ‖w' - w‖ ^ (1 / 2 : ℝ) < ε / (2 * C₁) := by
      rw [← Real.sqrt_eq_rpow]
      have hsq : Real.sqrt ((ε / (2 * C₁)) ^ 2) = ε / (2 * C₁) :=
        Real.sqrt_sq (by positivity)
      rw [← hsq]
      exact Real.sqrt_lt_sqrt (norm_nonneg _) hlt2
    have hmul : C₁ * ‖w' - w‖ ^ (1 / 2 : ℝ) < ε / 2 := by
      calc C₁ * ‖w' - w‖ ^ (1 / 2 : ℝ) < C₁ * (ε / (2 * C₁)) :=
            mul_lt_mul_of_pos_left hrpow hC₁
        _ = ε / 2 := by field_simp [hC₁.ne']
    change ‖e.symm w' - e.symm w‖ < ε
    linarith

@[simp]
theorem beltramiHomeo_apply {μ : ℂ → ℂ} {R : ℝ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ beltramiEps)
    (hμsupp : support μ ⊆ closedBall (0 : ℂ) R) (z : ℂ) :
    beltramiHomeo hμm hμb hμsupp z = beltramiMap hμm hμb hμsupp z := rfl

/-- Uniform convergence of both `beltramiHomeo` and its inverse on all of $\mathbb{C}$ under a.e.
convergence of uniformly supported small Beltrami coefficients. -/
theorem tendstoUniformly_beltramiHomeo_and_symm_of_ae {R : ℝ}
    {μs : ℕ → ℂ → ℂ} {μ : ℂ → ℂ}
    (hμsm : ∀ k, AEStronglyMeasurable (μs k) volume)
    (hμsb : ∀ k, ∀ᵐ z ∂volume, ‖μs k z‖ ≤ beltramiEps)
    (hμssupp : ∀ k, support (μs k) ⊆ closedBall (0 : ℂ) R)
    (hμm : AEStronglyMeasurable μ volume)
    (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ beltramiEps)
    (hμsupp : support μ ⊆ closedBall (0 : ℂ) R)
    (hae : ∀ᵐ z ∂volume, Tendsto (fun k ↦ μs k z) atTop (𝓝 (μ z))) :
    TendstoUniformly (fun k ↦ (beltramiHomeo (hμsm k) (hμsb k) (hμssupp k) : ℂ → ℂ))
      (beltramiHomeo hμm hμb hμsupp) atTop ∧
    TendstoUniformly (fun k ↦ ((beltramiHomeo (hμsm k) (hμsb k) (hμssupp k)).symm : ℂ → ℂ))
      (beltramiHomeo hμm hμb hμsupp).symm atTop := by
  have hunif := (tendsto_beltramiSourceLp_and_tendstoUniformly_beltramiMap_of_ae
    hμsm hμsb hμssupp hμm hμb hμsupp hae).2
  refine ⟨hunif, ?_⟩
  obtain ⟨_, C₁, _, hC₁, hbd⟩ := exists_uniform_beltramiMap_bounds R
  rw [Metric.tendstoUniformly_iff] at hunif ⊢
  intro ε hε
  set δ := min (ε / 2) ((ε / (2 * C₁)) ^ 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  filter_upwards [hunif δ hδ] with k hk w
  set ek := beltramiHomeo (hμsm k) (hμsb k) (hμssupp k)
  set e := beltramiHomeo hμm hμb hμsupp
  have hhold := (hbd (hμsm k) (hμsb k) (hμssupp k)).2 (e.symm w) (ek.symm w)
  have h1 : beltramiMap (hμsm k) (hμsb k) (hμssupp k) (ek.symm w) = w := ek.apply_symm_apply w
  have h2 : beltramiMap (hμsm k) (hμsb k) (hμssupp k) (e.symm w) = ek (e.symm w) := rfl
  rw [h1, h2] at hhold
  have hdist : ‖ek (e.symm w) - w‖ < δ := by
    have h0 := hk (e.symm w)
    rw [dist_eq_norm, norm_sub_rev] at h0
    have hew : beltramiMap hμm hμb hμsupp (e.symm w) = w := e.apply_symm_apply w
    simpa [e, ek, beltramiHomeo_apply, hew] using h0
  rw [dist_eq_norm]
  have hlt1 : ‖ek (e.symm w) - w‖ < ε / 2 := hdist.trans_le (min_le_left _ _)
  have hlt2 : ‖ek (e.symm w) - w‖ < (ε / (2 * C₁)) ^ 2 := hdist.trans_le (min_le_right _ _)
  have hrpow : ‖ek (e.symm w) - w‖ ^ (1 / 2 : ℝ) < ε / (2 * C₁) := by
    rw [← Real.sqrt_eq_rpow]
    have hsq : Real.sqrt ((ε / (2 * C₁)) ^ 2) = ε / (2 * C₁) := Real.sqrt_sq (by positivity)
    rw [← hsq]
    exact Real.sqrt_lt_sqrt (norm_nonneg _) hlt2
  have hmul : C₁ * ‖ek (e.symm w) - w‖ ^ (1 / 2 : ℝ) < ε / 2 := by
    calc C₁ * ‖ek (e.symm w) - w‖ ^ (1 / 2 : ℝ) < C₁ * (ε / (2 * C₁)) :=
          mul_lt_mul_of_pos_left hrpow hC₁
      _ = ε / 2 := by field_simp [hC₁.ne']
  linarith

/-- Riemann sphere extension `OnePoint ℂ ≃ₜ OnePoint ℂ` of `beltramiHomeo` fixing `∞`. -/
noncomputable def beltramiSphereHomeo {μ : ℂ → ℂ} {R : ℝ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ beltramiEps)
    (hμsupp : support μ ⊆ closedBall (0 : ℂ) R) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  (beltramiHomeo hμm hμb hμsupp).onePointCongr

@[simp]
theorem beltramiSphereHomeo_infty {μ : ℂ → ℂ} {R : ℝ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ beltramiEps)
    (hμsupp : support μ ⊆ closedBall (0 : ℂ) R) :
    beltramiSphereHomeo hμm hμb hμsupp (∞ : OnePoint ℂ) = (∞ : OnePoint ℂ) := rfl

@[simp]
theorem beltramiSphereHomeo_coe {μ : ℂ → ℂ} {R : ℝ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ beltramiEps)
    (hμsupp : support μ ⊆ closedBall (0 : ℂ) R) (z : ℂ) :
    beltramiSphereHomeo hμm hμb hμsupp (z : OnePoint ℂ) = (beltramiHomeo hμm hμb hμsupp z : ℂ) :=
  rfl

@[simp]
theorem beltramiSphereHomeo_symm_infty {μ : ℂ → ℂ} {R : ℝ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ beltramiEps)
    (hμsupp : support μ ⊆ closedBall (0 : ℂ) R) :
    (beltramiSphereHomeo hμm hμb hμsupp).symm (∞ : OnePoint ℂ) = (∞ : OnePoint ℂ) := rfl

@[simp]
theorem beltramiSphereHomeo_symm_coe {μ : ℂ → ℂ} {R : ℝ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ beltramiEps)
    (hμsupp : support μ ⊆ closedBall (0 : ℂ) R) (w : ℂ) :
    (beltramiSphereHomeo hμm hμb hμsupp).symm (w : OnePoint ℂ) =
      ((beltramiHomeo hμm hμb hμsupp).symm w : ℂ) := rfl

end GlobalHomeomorphism

end Dynamics
