module

public import PaperLib.Analysis.CoronaCauchyBeltrami.StoilowFactorize
public import PaperLib.Analysis.CoronaCauchyBeltrami.StoilowStraightening

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Complex.Wirtinger.Weyl
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule

/-!
# Proof of the Stoilow–Ahlfors–Bers Quasiregular Beltrami Conjugacy Theorem

This module proves `Complex.stoilow_beltrami_conjugacy_proof`, establishing in Lean with standard
axioms that for
every global Beltrami quasiregular intertwining datum `(k₁, k₂, K, μ₁, μ₂, F, ρ₁, ρ₂)` satisfying
`PaperLib.Complex.IsBeltramiQuasiregularIntertwining k₁ k₂ K μ₁ μ₂ F ρ₁ ρ₂`, the conjugate map
`w ↦ ρ₂ (F (ρ₁.symm w))` is entire (`Differentiable ℂ`) on `ℂ`.

## Proof architecture

1. **Pointwise Wirtinger pullback error and distortion bounds**
   (`wirtinger_comp_pullback_error`, `norm_conj_wirtinger_sub_le_sqrt_jac`,
   `fderiv_eq_zero_of_abs_det_eq_zero`): algebraic factorization of the distributional `∂̄` error
   for `ρ₂s n ∘ F ∘ ρ₁⁻¹` together with the `√|det DF|` quasiregular control.
2. **Local holomorphicity on injectivity domains** (`differentiableOn_conj_of_injOn`): on any open
   `W ⊆ ℂ` where `F` is injective, approximating `ρ₁` and `ρ₂` by smooth Beltrami diffeomorphisms
   via `IsCompactBeltramiSolution.exists_smooth_approx`, applying
   `integral_conjWirtinger_comp_symm_of_approx`, Cauchy–Schwarz, the area formula
   `lintegral_image_eq_lintegral_abs_det_fderiv_mul`, and Hölder's inequality shows that
   `H := ρ₂ ∘ F ∘ ρ₁⁻¹` has zero distributional `∂̄`-derivative on `ρ₁ '' W`, hence is holomorphic
   on `ρ₁ '' W` by Weyl's lemma (`TauCeti.HasWeakConjWirtingerDerivOn.differentiableOn`).
3. **Global Stoilow factorization and removable singularities**
   (`stoilow_beltrami_conjugacy_proof`):
   around each `w₀ ∈ ℂ`, factor `F = h_R ∘ ψ_R` on `ball 0 R` using `stoilow_base_case`; either
   `h_R` is constant (so `H` is locally constant near `w₀`), or `deriv h_R` has isolated zeros,
   giving local injectivity of `F` on a punctured neighborhood of `ρ₁.symm w₀` and hence
   holomorphicity of `H` at `w₀` by Riemann's removable-singularity theorem.

## Main declarations

- `Complex.wirtinger_comp_pullback_error`, `Complex.fderiv_eq_zero_of_abs_det_eq_zero`,
  `Complex.norm_conj_wirtinger_sub_le_sqrt_jac`, `Complex.differentiableOn_conj_of_injOn`,
  `Complex.stoilow_beltrami_conjugacy_proof`.
-/

public section

namespace Complex

open Set Metric Filter MeasureTheory TopologicalSpace
open scoped ComplexConjugate Topology ENNReal NNReal Real ContDiff Distributions

/-! ### Section 1: Pointwise algebraic pullback error and quasiregular bounds -/

section PointwisePullback

/-- Exact algebraic factorization of the Wirtinger error when composing `F` with a smooth
approximation `g` of `ρ₂` satisfying `∂̄ g (F z) = ν₂ * ∂ g (F z)` against the pullback
intertwining relation for `(μ₁, μ₂, F)`. -/
lemma wirtinger_comp_pullback_error {g F μ₁ μ₂ : ℂ → ℂ} {z a₁ b₁ ν₂ : ℂ}
    (hg_belt : planarWirtingerDerivBar g (F z) = ν₂ * planarWirtingerDeriv g (F z))
    (h1_belt : b₁ = μ₁ z * a₁)
    (hpb : planarWirtingerDerivBar F z + μ₂ (F z) * conj (planarWirtingerDeriv F z) =
      μ₁ z * (planarWirtingerDeriv F z + μ₂ (F z) * conj (planarWirtingerDerivBar F z))) :
    wirtingerBarCLM ((fderiv ℝ g (F z)).comp (fderiv ℝ F z)) * a₁ -
        wirtingerCLM ((fderiv ℝ g (F z)).comp (fderiv ℝ F z)) * b₁ =
      a₁ * planarWirtingerDeriv g (F z) * (ν₂ - μ₂ (F z)) *
        (conj (planarWirtingerDeriv F z) - μ₁ z * conj (planarWirtingerDerivBar F z)) := by
  rw [wirtingerBarCLM_comp, wirtingerCLM_comp, wirtingerCLM_fderiv, wirtingerBarCLM_fderiv,
    wirtingerCLM_fderiv, wirtingerBarCLM_fderiv, hg_belt, h1_belt]
  linear_combination a₁ * planarWirtingerDeriv g (F z) * hpb

/-- If `‖∂̄ F z‖ ≤ kK * ‖∂ F z‖` (`0 ≤ kK < 1`) and `|(fderiv ℝ F z).det| = 0`, then
`fderiv ℝ F z = 0`. -/
lemma fderiv_eq_zero_of_abs_det_eq_zero {F : ℂ → ℂ} {z : ℂ} {kK : ℝ}
    (hkK0 : 0 ≤ kK) (hkK1 : kK < 1)
    (hF_ecc : ‖planarWirtingerDerivBar F z‖ ≤ kK * ‖planarWirtingerDeriv F z‖)
    (hdet : |(fderiv ℝ F z).det| = 0) :
    fderiv ℝ F z = 0 := by
  have hjac0 : complexJacobian F z = 0 := by
    have h := abs_eq_zero.1 hdet
    rwa [det_fderiv_eq_complexJacobian_sb] at h
  have h1 : (1 - kK ^ 2) * ‖planarWirtingerDeriv F z‖ ^ 2 ≤ complexJacobian F z := by
    rw [complexJacobian_apply]
    have hsq : ‖planarWirtingerDerivBar F z‖ ^ 2 ≤ (kK * ‖planarWirtingerDeriv F z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hF_ecc 2
    nlinarith
  have hpos : 0 < 1 - kK ^ 2 := by nlinarith
  have hp0 : planarWirtingerDeriv F z = 0 := by
    have hle : ‖planarWirtingerDeriv F z‖ ^ 2 ≤ 0 := by nlinarith
    have h0 : ‖planarWirtingerDeriv F z‖ = 0 := by
      nlinarith [norm_nonneg (planarWirtingerDeriv F z)]
    exact norm_eq_zero.1 h0
  have hb0 : planarWirtingerDerivBar F z = 0 := by
    rw [hp0, norm_zero, mul_zero] at hF_ecc
    exact norm_eq_zero.1 (le_antisymm hF_ecc (norm_nonneg _))
  ext v
  simp [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar, hp0, hb0]

/-- Pointwise quasiregular distortion bound: if `‖∂̄ F z‖ ≤ kK * ‖∂ F z‖` (`0 ≤ kK < 1`) and
`‖μ₁ z‖ ≤ k₁` (`0 ≤ k₁`), then
`‖conj (∂ F z) - μ₁ z * conj (∂̄ F z)‖ ≤ ((1 + k₁) / √(1 - kK²)) * √|(fderiv ℝ F z).det|`. -/
lemma norm_conj_wirtinger_sub_le_sqrt_jac {F μ₁ : ℂ → ℂ} {z : ℂ} {k₁ kK : ℝ}
    (hkK0 : 0 ≤ kK) (hkK1 : kK < 1) (hk₁0 : 0 ≤ k₁)
    (hμ₁ : ‖μ₁ z‖ ≤ k₁)
    (hF_ecc : ‖planarWirtingerDerivBar F z‖ ≤ kK * ‖planarWirtingerDeriv F z‖) :
    ‖conj (planarWirtingerDeriv F z) - μ₁ z * conj (planarWirtingerDerivBar F z)‖ ≤
      ((1 + k₁) / Real.sqrt (1 - kK ^ 2)) * Real.sqrt |(fderiv ℝ F z).det| := by
  have hpos : 0 < 1 - kK ^ 2 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (1 - kK ^ 2) := Real.sqrt_pos.2 hpos
  have hjac_le : (1 - kK ^ 2) * ‖planarWirtingerDeriv F z‖ ^ 2 ≤ |(fderiv ℝ F z).det| := by
    rw [det_fderiv_eq_complexJacobian_sb]
    have h1 : (1 - kK ^ 2) * ‖planarWirtingerDeriv F z‖ ^ 2 ≤ complexJacobian F z := by
      rw [complexJacobian_apply]
      have hsq : ‖planarWirtingerDerivBar F z‖ ^ 2 ≤ (kK * ‖planarWirtingerDeriv F z‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hF_ecc 2
      nlinarith
    exact h1.trans (le_abs_self _)
  have hdp_le : ‖planarWirtingerDeriv F z‖ ≤
      Real.sqrt |(fderiv ℝ F z).det| / Real.sqrt (1 - kK ^ 2) := by
    rw [le_div_iff₀ hsqrt_pos]
    calc ‖planarWirtingerDeriv F z‖ * Real.sqrt (1 - kK ^ 2)
        = Real.sqrt (1 - kK ^ 2) * Real.sqrt (‖planarWirtingerDeriv F z‖ ^ 2) := by
          rw [Real.sqrt_sq (norm_nonneg _), mul_comm]
      _ = Real.sqrt ((1 - kK ^ 2) * ‖planarWirtingerDeriv F z‖ ^ 2) :=
          (Real.sqrt_mul hpos.le _).symm
      _ ≤ Real.sqrt |(fderiv ℝ F z).det| := Real.sqrt_le_sqrt hjac_le
  calc ‖conj (planarWirtingerDeriv F z) - μ₁ z * conj (planarWirtingerDerivBar F z)‖
      ≤ ‖conj (planarWirtingerDeriv F z)‖ + ‖μ₁ z * conj (planarWirtingerDerivBar F z)‖ :=
        norm_sub_le _ _
    _ = ‖planarWirtingerDeriv F z‖ + ‖μ₁ z‖ * ‖planarWirtingerDerivBar F z‖ := by
        rw [norm_mul, norm_conj, norm_conj]
    _ ≤ ‖planarWirtingerDeriv F z‖ + k₁ * (kK * ‖planarWirtingerDeriv F z‖) := by
        gcongr
    _ ≤ (1 + k₁) * ‖planarWirtingerDeriv F z‖ := by
        have hle : kK * ‖planarWirtingerDeriv F z‖ ≤ ‖planarWirtingerDeriv F z‖ := by
          nlinarith [norm_nonneg (planarWirtingerDeriv F z)]
        nlinarith [norm_nonneg (planarWirtingerDeriv F z)]
    _ ≤ (1 + k₁) * (Real.sqrt |(fderiv ℝ F z).det| / Real.sqrt (1 - kK ^ 2)) := by
        gcongr
    _ = ((1 + k₁) / Real.sqrt (1 - kK ^ 2)) * Real.sqrt |(fderiv ℝ F z).det| := by ring

private lemma measurable_abs_det_fderiv (f : ℂ → ℂ) :
    Measurable (fun z : ℂ ↦ |(fderiv ℝ f z).det|) := by
  have heq : (fun z : ℂ ↦ |(fderiv ℝ f z).det|) =
      fun z ↦ |‖planarWirtingerDeriv f z‖ ^ 2 - ‖planarWirtingerDerivBar f z‖ ^ 2| :=
    funext fun z ↦ by rw [det_fderiv_eq_complexJacobian_sb, complexJacobian_apply]
  rw [heq]
  exact continuous_abs.measurable.comp
    (((measurable_planarWirtingerDeriv f).norm.pow_const 2).sub
      ((measurable_planarWirtingerDerivBar f).norm.pow_const 2))

private lemma continuous_planarWirtingerDeriv_of_contDiff {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) :
    Continuous (planarWirtingerDeriv f) := by
  have heq : planarWirtingerDeriv f =
      fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 - I * fderiv ℝ f z I) :=
    funext (planarWirtingerDeriv_eq_fderiv f)
  rw [heq]
  have hfd := hf.continuous_fderiv one_ne_zero
  exact continuous_const.mul ((hfd.clm_apply continuous_const).sub
    (continuous_const.mul (hfd.clm_apply continuous_const)))

private lemma isKQuasiregularOn_mono_univ {K : ℝ} {F : ℂ → ℂ}
    (hF : IsKQuasiregularOn K F Set.univ) (S : Set ℂ) :
    IsKQuasiregularOn K F S := by
  rcases hF with ⟨hK, hcont, hacl, hgrad, hdiff, hjac, hecc⟩
  refine ⟨hK, hcont.mono (subset_univ _), hacl.mono (subset_univ _),
    hgrad.mono_set (subset_univ _),
    ae_restrict_of_ae (by simpa only [Measure.restrict_univ] using hdiff),
    ae_restrict_of_ae (by simpa only [Measure.restrict_univ] using hjac),
    ae_restrict_of_ae (by simpa only [Measure.restrict_univ] using hecc)⟩

end PointwisePullback

/-! ### Section 2: Local holomorphicity on injectivity domains -/

section LocalConjugacy

/-- On any open set `W ⊆ ℂ` where `F` is injective, the Beltrami conjugate
`w ↦ ρ₂ (F (ρ₁.symm w))` is holomorphic on `ρ₁ '' W`. -/
theorem differentiableOn_conj_of_injOn {k₁ k₂ K : ℝ} {μ₁ μ₂ F : ℂ → ℂ} {ρ₁ ρ₂ : ℂ ≃ₜ ℂ}
    (hρ₁ : IsCompactBeltramiSolution k₁ μ₁ ρ₁) (hρ₂ : IsCompactBeltramiSolution k₂ μ₂ ρ₂)
    (hF_qr : IsKQuasiregularOn K F Set.univ)
    (hF_pb : SatisfiesBeltramiPullback μ₁ μ₂ F Set.univ)
    (W : Opens ℂ) (hF_inj : Set.InjOn F (W : Set ℂ)) :
    DifferentiableOn ℂ (fun w : ℂ ↦ ρ₂ (F (ρ₁.symm w))) (ρ₁ '' (W : Set ℂ)) := by
  set H : ℂ → ℂ := fun w ↦ ρ₂ (F (ρ₁.symm w))
  set kK : ℝ := beltramiEccentricity K
  have hkK0 : 0 ≤ kK := (isBeltramiCoeff_beltramiEccentricity hF_qr.1).nonneg
  have hkK1 : kK < 1 := (isBeltramiCoeff_beltramiEccentricity hF_qr.1).lt_one
  have hk₁0 : 0 ≤ k₁ := hρ₁.isCompactBeltramiCoeff.isBeltramiCoeff.nonneg
  have hk₂0 : 0 ≤ k₂ := hρ₂.isCompactBeltramiCoeff.isBeltramiCoeff.nonneg
  have hF_cont : Continuous F := continuousOn_univ.1 hF_qr.2.1
  have hH_cont : Continuous H := ρ₂.continuous.comp (hF_cont.comp ρ₁.symm.continuous)
  obtain ⟨p₁, _hp₁_fact, _hp₁1, hp₁_top, _R₁, hp₁_gt2, _hp₁_lt4, _hR₁_pos, _μ₁s, ρ₁s,
    _hμ₁s_prop, _hμ₁s_lim, hρ₁s_prop, hρ₁_unif, hρ₁_symm_unif, _hbar₁_Lp, _hμ₁_out,
    hbar₁_tend, hpart₁_tend⟩ := hρ₁.exists_smooth_approx
  obtain ⟨p₂, _hp₂_fact, hp₂1, hp₂_top, _R₂, hp₂_gt2, _hp₂_lt4, _hR₂_pos, μ₂s, ρ₂s,
    hμ₂s_prop, hμ₂s_lim, hρ₂s_prop, hρ₂_unif, _hρ₂_symm_unif, _hbar₂_Lp, _hμ₂_out,
    _hbar₂_tend, hpart₂_tend⟩ := hρ₂.exists_smooth_approx
  let V : Opens ℂ := ⟨ρ₁ '' (W : Set ℂ), ρ₁.isOpenMap W W.isOpen⟩
  have hF_weak : TauCeti.HasWeakFDerivOn volume W F (fderiv ℝ F) :=
    (isKQuasiregularOn_mono_univ hF_qr W).hasWeakFDerivOn
  have hcomp_cont : Continuous (fun p : (ℂ →L[ℝ] ℂ) × (ℂ →L[ℝ] ℂ) ↦ p.1.comp p.2) :=
    ((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).continuous.comp continuous_fst).clm_apply continuous_snd
  have hGn_weak : ∀ n, TauCeti.HasWeakFDerivOn volume W (fun z ↦ ρ₂s n (F z))
      (fun z ↦ (fderiv ℝ (ρ₂s n : ℂ → ℂ) (F z)).comp (fderiv ℝ F z)) := fun n ↦
    hF_weak.contDiff_comp hF_cont.continuousOn (hρ₂s_prop n).1
  have hDGn_l2 : ∀ n, TauCeti.MemLpLoc 2 (W : Set ℂ)
      (fun z ↦ (fderiv ℝ (ρ₂s n : ℂ → ℂ) (F z)).comp (fderiv ℝ F z)) := by
    intro n
    refine TauCeti.memLpLoc_iff.2 fun C _hCW hC_cpt ↦ ?_
    have hfd_cont : Continuous (fun z ↦ fderiv ℝ (ρ₂s n : ℂ → ℂ) (F z)) :=
      ((hρ₂s_prop n).1.continuous_fderiv one_ne_zero).comp hF_cont
    obtain ⟨M₀, hM₀⟩ := hC_cpt.exists_bound_of_continuousOn hfd_cont.continuousOn
    set M : ℝ := max M₀ 0
    have hDF_l2 : MemLp (fderiv ℝ F) 2 (volume.restrict C) :=
      (memLp_two_iff_integrable_sq_norm
        (measurable_fderiv ℝ F).aestronglyMeasurable.restrict).2
        (hF_qr.2.2.2.1.integrableOn_compact_subset (subset_univ _) hC_cpt)
    have hDG_meas : AEStronglyMeasurable
        (fun z ↦ (fderiv ℝ (ρ₂s n : ℂ → ℂ) (F z)).comp (fderiv ℝ F z)) (volume.restrict C) :=
      hcomp_cont.comp_aestronglyMeasurable
        (hfd_cont.aestronglyMeasurable.restrict.prodMk
          (measurable_fderiv ℝ F).aestronglyMeasurable.restrict)
    refine (hDF_l2.norm.const_mul M).mono' hDG_meas ?_
    filter_upwards [ae_restrict_mem hC_cpt.measurableSet] with z hz
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ((hM₀ z hz).trans (le_max_left _ _)) (norm_nonneg _))
  -- Establish `HasWeakConjWirtingerDerivOn volume V H 0` by passing to the limit `n → ∞`.
  have hweak0 : TauCeti.HasWeakConjWirtingerDerivOn volume V H 0 := by
    refine TauCeti.hasWeakConjWirtingerDerivOn_iff.2
      ⟨inferInstance, hH_cont.continuousOn.locallyIntegrableOn V.isOpen.measurableSet,
        locallyIntegrableOn_zero, fun φ ↦ ?_⟩
    set K_supp : Set ℂ := tsupport (φ : ℂ → ℝ)
    have hK_cpt : IsCompact K_supp := φ.hasCompactSupport
    set K_W : Set ℂ := ρ₁.symm '' K_supp
    have hKW_cpt : IsCompact K_W := hK_cpt.image ρ₁.symm.continuous
    have hKW_sub : K_W ⊆ (W : Set ℂ) := by
      rintro z ⟨w, hw, rfl⟩
      rcases φ.tsupport_subset hw with ⟨z', hz', rfl⟩
      simpa [ρ₁.symm_apply_apply] using hz'
    have hibp : ∀ n,
        (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w 1 • ρ₂s n (F (ρ₁.symm w))) +
          I • (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w I • ρ₂s n (F (ρ₁.symm w))) =
        -(2 : ℂ) • ∫ z in (W : Set ℂ), (φ : ℂ → ℝ) (ρ₁ z) •
          (wirtingerBarCLM ((fderiv ℝ (ρ₂s n : ℂ → ℂ) (F z)).comp (fderiv ℝ F z)) *
              planarWirtingerDeriv ρ₁ z -
            wirtingerCLM ((fderiv ℝ (ρ₂s n : ℂ → ℂ) (F z)).comp (fderiv ℝ F z)) *
              planarWirtingerDerivBar ρ₁ z) := fun n ↦
      integral_conjWirtinger_comp_symm_of_approx
        (fun m ↦ (hρ₁s_prop m).1) (fun m ↦ (hρ₁s_prop m).2.1) (fun m ↦ (hρ₁s_prop m).2.2.1)
        hρ₁_unif hρ₁_symm_unif hp₁_gt2.le hp₁_top
        (measurable_planarWirtingerDeriv ρ₁).aestronglyMeasurable
        (measurable_planarWirtingerDerivBar ρ₁).aestronglyMeasurable
        hpart₁_tend hbar₁_tend
        ((hρ₂s_prop n).1.continuous.comp hF_cont).continuousOn
        (hGn_weak n) (hDGn_l2 n) φ
    -- Step 1: LHS converges to `(∫ lineDeriv φ · 1 • H) + I • (∫ lineDeriv φ · I • H)`.
    have hLHS_dir : ∀ v : ℂ,
        Tendsto (fun n ↦ ∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w v • ρ₂s n (F (ρ₁.symm w))) atTop
          (𝓝 (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w v • H w)) := by
      intro v
      have hld_cont : Continuous (fun w ↦ lineDeriv ℝ (φ : ℂ → ℝ) w v) := by
        have heq : (fun w ↦ lineDeriv ℝ (φ : ℂ → ℝ) w v) =
            fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w v :=
          funext fun w ↦ (φ.contDiff.differentiable (by simp) w).lineDeriv_eq_fderiv
        rw [heq]
        exact (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
      let bound : ℂ → ℝ :=
        K_supp.indicator fun w ↦ ‖lineDeriv ℝ (φ : ℂ → ℝ) w v‖ * (‖H w‖ + 1)
      have hbound_int : Integrable bound volume := by
        rw [integrable_indicator_iff hK_cpt.measurableSet]
        exact ((hld_cont.norm.mul
          (hH_cont.norm.add continuous_const)).continuousOn).integrableOn_compact hK_cpt
      have hev_close : ∀ᶠ n in atTop, ∀ y : ℂ, dist (ρ₂ y) (ρ₂s n y) < 1 :=
        (Metric.tendstoUniformly_iff.1 hρ₂_unif) 1 one_pos
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_
        hbound_int ?_
      · exact Eventually.of_forall fun n ↦
          (hld_cont.smul (((hρ₂s_prop n).1.continuous.comp hF_cont).comp
            ρ₁.symm.continuous)).aestronglyMeasurable
      · filter_upwards [hev_close] with n hn
        refine ae_of_all _ fun w ↦ ?_
        by_cases hw : w ∈ K_supp
        · dsimp only [bound]
          rw [Set.indicator_of_mem hw, norm_smul]
          gcongr
          have hdist := hn (F (ρ₁.symm w))
          rw [dist_comm, dist_eq_norm] at hdist
          have htri : ‖ρ₂s n (F (ρ₁.symm w))‖ ≤
              ‖ρ₂s n (F (ρ₁.symm w)) - H w‖ + ‖H w‖ := norm_le_norm_sub_add _ _
          linarith
        · dsimp only [bound]
          rw [Set.indicator_of_notMem hw, TauCeti.lineDeriv_of_notMem_tsupport hw v,
            zero_smul, norm_zero]
      · refine ae_of_all _ fun w ↦ ?_
        exact (hρ₂_unif.tendsto_at (F (ρ₁.symm w))).const_smul (lineDeriv ℝ (φ : ℂ → ℝ) w v)
    have hLHS : Tendsto (fun n ↦
        (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w 1 • ρ₂s n (F (ρ₁.symm w))) +
          I • (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w I • ρ₂s n (F (ρ₁.symm w)))) atTop
        (𝓝 ((∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w 1 • H w) +
          I • (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w I • H w))) :=
      (hLHS_dir 1).add ((hLHS_dir I).const_smul I)
    -- Step 2: RHS converges to `0` via Cauchy–Schwarz, the area formula, and Hölder.
    have hRHS : Tendsto (fun n ↦
        -(2 : ℂ) • ∫ z in (W : Set ℂ), (φ : ℂ → ℝ) (ρ₁ z) •
          (wirtingerBarCLM ((fderiv ℝ (ρ₂s n : ℂ → ℂ) (F z)).comp (fderiv ℝ F z)) *
              planarWirtingerDeriv ρ₁ z -
            wirtingerCLM ((fderiv ℝ (ρ₂s n : ℂ → ℂ) (F z)).comp (fderiv ℝ F z)) *
              planarWirtingerDerivBar ρ₁ z)) atTop (𝓝 0) := by
      -- Restrict to the full-measure differentiability set `E_diff ⊆ K_W`.
      have hSbad_null : volume {z : ℂ | ¬ DifferentiableAt ℝ F z} = 0 := by
        simpa [Measure.restrict_univ, ae_iff] using hF_qr.2.2.2.2.1
      obtain ⟨N_diff, hNdiff_sub, hNdiff_meas, hNdiff_vol⟩ :=
        exists_measurable_superset_of_null hSbad_null
      set E_diff : Set ℂ := K_W \ N_diff
      have hEdiff_meas : MeasurableSet E_diff := hKW_cpt.measurableSet.diff hNdiff_meas
      have hEdiff_sub_W : E_diff ⊆ (W : Set ℂ) := sdiff_subset.trans hKW_sub
      have hEdiff_diff : ∀ z ∈ E_diff, DifferentiableAt ℝ F z := fun z hz ↦
        by_contra fun hnot ↦ hz.2 (hNdiff_sub hnot)
      have hEdiff_inj : Set.InjOn F E_diff := hF_inj.mono hEdiff_sub_W
      have hint_restrict : ∀ n,
          (∫ z in (W : Set ℂ), (φ : ℂ → ℝ) (ρ₁ z) •
            (wirtingerBarCLM ((fderiv ℝ (ρ₂s n : ℂ → ℂ) (F z)).comp (fderiv ℝ F z)) *
                planarWirtingerDeriv ρ₁ z -
              wirtingerCLM ((fderiv ℝ (ρ₂s n : ℂ → ℂ) (F z)).comp (fderiv ℝ F z)) *
                planarWirtingerDerivBar ρ₁ z)) =
          ∫ z in E_diff, (φ : ℂ → ℝ) (ρ₁ z) •
            (wirtingerBarCLM ((fderiv ℝ (ρ₂s n : ℂ → ℂ) (F z)).comp (fderiv ℝ F z)) *
                planarWirtingerDeriv ρ₁ z -
              wirtingerCLM ((fderiv ℝ (ρ₂s n : ℂ → ℂ) (F z)).comp (fderiv ℝ F z)) *
                planarWirtingerDerivBar ρ₁ z) := by
        intro n
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
          W.isOpen.measurableSet.nullMeasurableSet hEdiff_sub_W ?_
        have hnotN : ∀ᵐ z : ℂ ∂volume, z ∉ N_diff := by simpa [ae_iff] using hNdiff_vol
        filter_upwards [hnotN] with z hzN hzWE
        have hnotKW : z ∉ K_W := fun hmem ↦ hzWE.2 ⟨hmem, hzN⟩
        have hnotK : ρ₁ z ∉ K_supp := fun hmem ↦
          hnotKW ⟨ρ₁ z, hmem, ρ₁.symm_apply_apply z⟩
        rw [image_eq_zero_of_notMem_tsupport hnotK, zero_smul]
      -- Pick a Borel-measurable representative `μ₂₀ =ᵐ μ₂` and control `F⁻¹({μ₂ ≠ μ₂₀})`.
      let μ₂₀ : ℂ → ℂ := hρ₂.isCompactBeltramiCoeff.aestronglyMeasurable.mk μ₂
      have hμ₂₀_sm : StronglyMeasurable μ₂₀ :=
        hρ₂.isCompactBeltramiCoeff.aestronglyMeasurable.stronglyMeasurable_mk
      have hμ₂₀_ae : μ₂ =ᵐ[volume] μ₂₀ :=
        hρ₂.isCompactBeltramiCoeff.aestronglyMeasurable.ae_eq_mk
      have hS2_null : volume {w : ℂ | μ₂ w ≠ μ₂₀ w} = 0 := ae_iff.1 hμ₂₀_ae
      obtain ⟨M₂, hM₂_sub, hM₂_meas, hM₂_vol⟩ := exists_measurable_superset_of_null hS2_null
      have hnull_area :
          ∫⁻ z in E_diff, ENNReal.ofReal |(fderiv ℝ F z).det| * M₂.indicator 1 (F z) ∂volume =
            0 := by
        rw [← MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hEdiff_meas
          (fun z hz ↦ (hEdiff_diff z hz).hasFDerivAt.hasFDerivWithinAt) hEdiff_inj
          (M₂.indicator 1)]
        have hle : ∫⁻ w in F '' E_diff, M₂.indicator 1 w ∂volume ≤ volume M₂ := by
          calc ∫⁻ w in F '' E_diff, M₂.indicator 1 w ∂volume
              ≤ ∫⁻ w in (Set.univ : Set ℂ), M₂.indicator 1 w ∂volume :=
                lintegral_mono_set (subset_univ _)
            _ = volume M₂ := by rw [Measure.restrict_univ, lintegral_indicator_one hM₂_meas]
        exact nonpos_iff_eq_zero.1 (hle.trans hM₂_vol.le)
      have hdet_or_notM₂ : ∀ᵐ z : ℂ ∂volume.restrict E_diff,
          |(fderiv ℝ F z).det| = 0 ∨ F z ∉ M₂ := by
        have hmeas_prod : AEMeasurable
            (fun z ↦ ENNReal.ofReal |(fderiv ℝ F z).det| * M₂.indicator 1 (F z))
            (volume.restrict E_diff) :=
          ((measurable_abs_det_fderiv F).ennreal_ofReal.mul
            ((measurable_const.indicator hM₂_meas).comp hF_cont.measurable)).aemeasurable
        have hae0 := (lintegral_eq_zero_iff' hmeas_prod).1 hnull_area
        filter_upwards [hae0] with z hz
        by_cases hM : F z ∈ M₂
        · left
          rw [Set.indicator_of_mem hM, Pi.one_apply, mul_one, Pi.zero_apply,
            ENNReal.ofReal_eq_zero] at hz
          exact le_antisymm hz (abs_nonneg _)
        · exact Or.inr hM
      -- Uniform bound on `‖φ‖` and distortion constant `C_q`.
      obtain ⟨M_φ0, hM_φ0⟩ := hK_cpt.exists_bound_of_continuousOn φ.continuous.continuousOn
      set M_φ : ℝ := max M_φ0 0
      have hM_φ_nn : 0 ≤ M_φ := le_max_right _ _
      have hφ_le : ∀ w : ℂ, ‖(φ : ℂ → ℝ) w‖ ≤ M_φ := fun w ↦ by
        by_cases hw : w ∈ K_supp
        · exact (hM_φ0 w hw).trans (le_max_left _ _)
        · rw [image_eq_zero_of_notMem_tsupport hw, norm_zero]; exact hM_φ_nn
      set C_q : ℝ := (1 + k₁) / Real.sqrt (1 - kK ^ 2)
      have hCq_nn : 0 ≤ C_q := div_nonneg (by linarith) (Real.sqrt_nonneg _)
      -- Pointwise a.e. enorm bound on `E_diff`.
      let A : ℂ → ℝ≥0∞ := fun z ↦ ‖planarWirtingerDeriv ρ₁ z‖ₑ
      let B : ℕ → ℂ → ℝ≥0∞ := fun n z ↦
        ENNReal.ofReal (Real.sqrt |(fderiv ℝ F z).det|) *
          (‖planarWirtingerDeriv (ρ₂s n) (F z)‖ₑ * ‖μ₂s n (F z) - μ₂₀ (F z)‖ₑ)
      have hae_bound : ∀ n, ∀ᵐ z : ℂ ∂volume.restrict E_diff,
          ‖(φ : ℂ → ℝ) (ρ₁ z) •
            (wirtingerBarCLM ((fderiv ℝ (ρ₂s n : ℂ → ℂ) (F z)).comp (fderiv ℝ F z)) *
                planarWirtingerDeriv ρ₁ z -
              wirtingerCLM ((fderiv ℝ (ρ₂s n : ℂ → ℂ) (F z)).comp (fderiv ℝ F z)) *
                planarWirtingerDerivBar ρ₁ z)‖ₑ ≤
          ENNReal.ofReal (M_φ * C_q) * (A z * B n z) := by
        intro n
        filter_upwards [ae_restrict_of_ae hρ₁.ae_planarWirtingerDerivBar_eq,
          ae_restrict_of_ae hρ₁.isCompactBeltramiCoeff.ae_norm_le,
          ae_restrict_of_ae (by simpa only [Measure.restrict_univ] using hF_qr.2.2.2.2.2.2),
          ae_restrict_of_ae (by simpa only [Measure.restrict_univ] using
            satisfiesBeltramiPullback_iff.1 hF_pb),
          hdet_or_notM₂] with z hρ₁_b hμ₁_z hF_e hpb_z hor
        rcases hor with hdet0 | hnotM₂
        · have hf0 := fderiv_eq_zero_of_abs_det_eq_zero hkK0 hkK1 hF_e hdet0
          simp [hf0, wirtingerBarCLM_apply, wirtingerCLM_apply]
        · have hμ₂_eq : μ₂ (F z) = μ₂₀ (F z) := by_contra fun hne ↦ hnotM₂ (hM₂_sub hne)
          have herr := wirtinger_comp_pullback_error ((hρ₂s_prop n).2.2.2 (F z)) hρ₁_b hpb_z
          rw [herr, hμ₂_eq]
          have hnorm_le :
              ‖(φ : ℂ → ℝ) (ρ₁ z) •
                (planarWirtingerDeriv ρ₁ z * planarWirtingerDeriv (ρ₂s n) (F z) *
                  (μ₂s n (F z) - μ₂₀ (F z)) *
                  (conj (planarWirtingerDeriv F z) -
                    μ₁ z * conj (planarWirtingerDerivBar F z)))‖ ≤
              (M_φ * C_q) * (‖planarWirtingerDeriv ρ₁ z‖ *
                (Real.sqrt |(fderiv ℝ F z).det| *
                  (‖planarWirtingerDeriv (ρ₂s n) (F z)‖ * ‖μ₂s n (F z) - μ₂₀ (F z)‖))) := by
            have hsub : ‖conj (planarWirtingerDeriv F z) -
                μ₁ z * conj (planarWirtingerDerivBar F z)‖ ≤
                C_q * Real.sqrt |(fderiv ℝ F z).det| :=
              norm_conj_wirtinger_sub_le_sqrt_jac hkK0 hkK1 hk₁0 hμ₁_z hF_e
            rw [norm_smul, norm_mul, norm_mul, norm_mul]
            have hφz := hφ_le (ρ₁ z)
            have h1 : ‖(φ : ℂ → ℝ) (ρ₁ z)‖ *
                (‖planarWirtingerDeriv ρ₁ z‖ * ‖planarWirtingerDeriv (ρ₂s n) (F z)‖ *
                  ‖μ₂s n (F z) - μ₂₀ (F z)‖ *
                  ‖conj (planarWirtingerDeriv F z) -
                    μ₁ z * conj (planarWirtingerDerivBar F z)‖) ≤
                M_φ * (‖planarWirtingerDeriv ρ₁ z‖ * ‖planarWirtingerDeriv (ρ₂s n) (F z)‖ *
                  ‖μ₂s n (F z) - μ₂₀ (F z)‖ *
                  (C_q * Real.sqrt |(fderiv ℝ F z).det|)) := by
              gcongr
            exact h1.trans_eq (by ring)
          rw [← ofReal_norm]
          refine (ENNReal.ofReal_le_ofReal hnorm_le).trans_eq ?_
          dsimp only [A, B]
          rw [ENNReal.ofReal_mul (mul_nonneg hM_φ_nn hCq_nn),
            ENNReal.ofReal_mul (norm_nonneg _),
            ENNReal.ofReal_mul (Real.sqrt_nonneg _),
            ENNReal.ofReal_mul (norm_nonneg _),
            ofReal_norm, ofReal_norm, ofReal_norm]
      -- Finiteness of the `L²(E_diff)` norm of `A = ‖∂ ρ₁‖ₑ`.
      have hA_fin : (∫⁻ z in E_diff, A z ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) ≠ ⊤ := by
        have hKW_int : IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ (ρ₁ : ℂ → ℂ) z‖ ^ 2) K_W volume :=
          hρ₁.isQuasiconformalHomeomorphOn.locallyIntegrableOn.integrableOn_compact_subset
            (subset_univ _) hKW_cpt
        have hlt : ∫⁻ z in E_diff, A z ^ (2 : ℝ) ∂volume < ⊤ := by
          calc ∫⁻ z in E_diff, A z ^ (2 : ℝ) ∂volume
              ≤ ∫⁻ z in E_diff, ENNReal.ofReal (‖fderiv ℝ (ρ₁ : ℂ → ℂ) z‖ ^ 2) ∂volume := by
                refine lintegral_mono fun z ↦ ?_
                dsimp only [A]
                rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
                  Real.rpow_two]
                refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
                rw [← wirtingerCLM_fderiv]
                exact norm_wirtingerCLM_le _
            _ ≤ ∫⁻ z in K_W, ENNReal.ofReal (‖fderiv ℝ (ρ₁ : ℂ → ℂ) z‖ ^ 2) ∂volume :=
                lintegral_mono_set sdiff_subset
            _ = ∫⁻ z in K_W, ‖‖fderiv ℝ (ρ₁ : ℂ → ℂ) z‖ ^ 2‖ₑ ∂volume := by
                refine lintegral_congr fun z ↦ ?_
                rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
            _ < ⊤ := hKW_int.2
        exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hlt.ne
      -- Area formula for `∫_{E_diff} B n ^ 2` and bounding ball `B_img ⊇ F '' E_diff`.
      obtain ⟨R_img, hR_img⟩ := (hKW_cpt.image hF_cont).isBounded.subset_closedBall (0 : ℂ)
      set B_img : Set ℂ := closedBall (0 : ℂ) R_img
      have hBimg_cpt : IsCompact B_img := isCompact_closedBall 0 R_img
      have hFE_sub : F '' E_diff ⊆ B_img := (image_mono sdiff_subset).trans hR_img
      have hB_sq_le : ∀ n, ∫⁻ z in E_diff, B n z ^ (2 : ℝ) ∂volume ≤
          ∫⁻ w in B_img,
            ‖planarWirtingerDeriv (ρ₂s n) w‖ₑ ^ (2 : ℝ) *
              ‖μ₂s n w - μ₂₀ w‖ₑ ^ (2 : ℝ) ∂volume := by
        intro n
        have hrew : (fun z ↦ B n z ^ (2 : ℝ)) = fun z ↦
            ENNReal.ofReal |(fderiv ℝ F z).det| *
              (‖planarWirtingerDeriv (ρ₂s n) (F z)‖ₑ ^ (2 : ℝ) *
                ‖μ₂s n (F z) - μ₂₀ (F z)‖ₑ ^ (2 : ℝ)) := by
          ext z
          dsimp only [B]
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.rpow_two,
            Real.sq_sqrt (abs_nonneg _)]
        rw [hrew, ← MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
          hEdiff_meas (fun z hz ↦ (hEdiff_diff z hz).hasFDerivAt.hasFDerivWithinAt) hEdiff_inj
          (fun w ↦ ‖planarWirtingerDeriv (ρ₂s n) w‖ₑ ^ (2 : ℝ) * ‖μ₂s n w - μ₂₀ w‖ₑ ^ (2 : ℝ))]
        exact lintegral_mono_set hFE_sub
      -- Hölder exponents `r = p₂.toReal / 2 > 1` and `s = r / (r - 1) > 1`.
      have hp₂_gt2_real : 2 < p₂.toReal := by
        simpa using ENNReal.toReal_strict_mono hp₂_top hp₂_gt2
      set r : ℝ := p₂.toReal / 2
      have hr_gt1 : 1 < r := by dsimp [r]; linarith
      set s : ℝ := r / (r - 1)
      have hs_pos : 0 < s := div_pos (by linarith) (by linarith)
      have hr0 : r ≠ 0 := by linarith
      have hr1 : r - 1 ≠ 0 := by linarith
      have hrs : Real.HolderConjugate r s :=
        ⟨by dsimp [s]; rw [inv_one]; field_simp; ring, by linarith, hs_pos⟩
      have h22 : Real.HolderConjugate (2 : ℝ) 2 := ⟨by norm_num, by norm_num, by norm_num⟩
      -- Uniform `L^{p₂}(B_img)` bound on `∂ (ρ₂s n)` for eventually all `n`.
      obtain ⟨n₀, hn₀⟩ :=
        (hpart₂_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))).exists
      have hpart₂_B_lt : eLpNorm (planarWirtingerDeriv ρ₂) p₂ (volume.restrict B_img) < ⊤ := by
        have hd0 : MemLp (planarWirtingerDeriv (ρ₂s n₀)) p₂ (volume.restrict B_img) :=
          (continuous_planarWirtingerDeriv_of_contDiff
            (hρ₂s_prop n₀).1).continuousOn.memLp_restrict_of_subset_isCompact hBimg_cpt
            hBimg_cpt.measurableSet subset_rfl p₂
        have hdiff0 : MemLp (fun w ↦ planarWirtingerDeriv (ρ₂s n₀) w - planarWirtingerDeriv ρ₂ w)
            p₂ (volume.restrict B_img) := by
          rw [memLp_iff]
          exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt
            (hn₀.trans ENNReal.one_lt_top)
        have heq : planarWirtingerDeriv ρ₂ = fun w ↦
            planarWirtingerDeriv (ρ₂s n₀) w -
              (planarWirtingerDeriv (ρ₂s n₀) w - planarWirtingerDeriv ρ₂ w) :=
          funext fun _ ↦ by ring
        rw [heq]
        exact (hd0.sub hdiff0).eLpNorm_lt_top
      set M_d2 : ℝ≥0∞ := 1 + eLpNorm (planarWirtingerDeriv ρ₂) p₂ (volume.restrict B_img)
      have hMd2_ne_top : M_d2 ≠ ⊤ :=
        (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hpart₂_B_lt⟩).ne
      have hev_d2 : ∀ᶠ n in atTop,
          eLpNorm (planarWirtingerDeriv (ρ₂s n)) p₂ (volume.restrict B_img) ≤ M_d2 := by
        filter_upwards [hpart₂_tend.eventually
          (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))] with n hn
        have heq : planarWirtingerDeriv (ρ₂s n) = fun w ↦
            (planarWirtingerDeriv (ρ₂s n) w - planarWirtingerDeriv ρ₂ w) +
              planarWirtingerDeriv ρ₂ w := funext fun _ ↦ by ring
        rw [heq]
        refine (eLpNorm_add_le hp₂1.le).trans ?_
        dsimp only [M_d2]
        gcongr
        exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hn.le
      -- Dominated convergence of `∫_{B_img} ‖μ₂s n - μ₂₀‖ₑ ^ (2 * s) → 0`.
      have hμ_int_tend : Tendsto (fun n ↦
          ∫⁻ w in B_img, ‖μ₂s n w - μ₂₀ w‖ₑ ^ (2 * s) ∂volume) atTop (𝓝 0) := by
        have hconst_fin :
            ∫⁻ _ in B_img, (ENNReal.ofReal (2 * k₂)) ^ (2 * s) ∂volume ≠ ⊤ := by
          rw [setLIntegral_const]
          exact ENNReal.mul_ne_top
            (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
            hBimg_cpt.measure_lt_top.ne
        have h := tendsto_lintegral_of_dominated_convergence'
          (μ := volume.restrict B_img)
          (F := fun n w ↦ ‖μ₂s n w - μ₂₀ w‖ₑ ^ (2 * s))
          (fun _ ↦ (ENNReal.ofReal (2 * k₂)) ^ (2 * s))
          (fun n ↦ (((hμ₂s_prop n).1.continuous.measurable.sub
            hμ₂₀_sm.measurable).eNorm.pow_const (2 * s)).aemeasurable)
          (fun n ↦ by
            filter_upwards [ae_restrict_of_ae hρ₂.isCompactBeltramiCoeff.ae_norm_le,
              ae_restrict_of_ae hμ₂₀_ae] with w hw_le hw_eq
            refine ENNReal.rpow_le_rpow ?_ (by positivity)
            rw [← ofReal_norm]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 := (hμ₂s_prop n).2.2 w
            rw [← hw_eq]
            calc ‖μ₂s n w - μ₂ w‖ ≤ ‖μ₂s n w‖ + ‖μ₂ w‖ := norm_sub_le _ _
              _ ≤ k₂ + k₂ := add_le_add h1 hw_le
              _ = 2 * k₂ := by ring)
          hconst_fin
          (by
            filter_upwards [ae_restrict_of_ae hμ₂s_lim, ae_restrict_of_ae hμ₂₀_ae] with w hw heq
            have h0 : Tendsto (fun n ↦ μ₂s n w - μ₂₀ w) atTop (𝓝 0) := by
              rw [← heq]
              simpa [sub_self] using hw.sub (tendsto_const_nhds (x := μ₂ w))
            have h1 : Tendsto (fun n ↦ ‖μ₂s n w - μ₂₀ w‖ₑ) atTop (𝓝 0) := by
              simpa [Function.comp_def] using (continuous_eNorm.tendsto (0 : ℂ)).comp h0
            simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 2 * s)]
              using (ENNReal.continuous_rpow_const (y := 2 * s)).continuousAt.tendsto.comp h1)
        simpa only [lintegral_zero] using h
      -- Assemble the final `toReal` squeeze to `0`.
      set C_tot : ℝ≥0∞ := 2 * ENNReal.ofReal (M_φ * C_q) *
        (∫⁻ z in E_diff, A z ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) * M_d2
      have hCtot_ne_top : C_tot ≠ ⊤ :=
        ENNReal.mul_ne_top
          (ENNReal.mul_ne_top
            (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) hA_fin)
          hMd2_ne_top
      have hbound_real : ∀ᶠ n in atTop,
          ‖-(2 : ℂ) • ∫ z in (W : Set ℂ), (φ : ℂ → ℝ) (ρ₁ z) •
            (wirtingerBarCLM ((fderiv ℝ (ρ₂s n : ℂ → ℂ) (F z)).comp (fderiv ℝ F z)) *
                planarWirtingerDeriv ρ₁ z -
              wirtingerCLM ((fderiv ℝ (ρ₂s n : ℂ → ℂ) (F z)).comp (fderiv ℝ F z)) *
                planarWirtingerDerivBar ρ₁ z)‖ ≤
          C_tot.toReal *
            ((∫⁻ w in B_img, ‖μ₂s n w - μ₂₀ w‖ₑ ^ (2 * s) ∂volume) ^
              (1 / (2 * s))).toReal := by
        filter_upwards [hev_d2] with n hn_d2
        have hA_meas : AEMeasurable A (volume.restrict E_diff) :=
          (measurable_planarWirtingerDeriv ρ₁).eNorm.aemeasurable
        have hB_meas : AEMeasurable (B n) (volume.restrict E_diff) :=
          ((measurable_abs_det_fderiv F).sqrt.ennreal_ofReal.mul
            ((((continuous_planarWirtingerDeriv_of_contDiff
                (hρ₂s_prop n).1).measurable.comp hF_cont.measurable).eNorm).mul
              ((((hμ₂s_prop n).1.continuous.measurable.sub hμ₂₀_sm.measurable).comp
                hF_cont.measurable).eNorm))).aemeasurable
        have hHolder_B : ∫⁻ w in B_img,
            ‖planarWirtingerDeriv (ρ₂s n) w‖ₑ ^ (2 : ℝ) *
              ‖μ₂s n w - μ₂₀ w‖ₑ ^ (2 : ℝ) ∂volume ≤
            M_d2 ^ (2 : ℝ) *
              (∫⁻ w in B_img, ‖μ₂s n w - μ₂₀ w‖ₑ ^ (2 * s) ∂volume) ^ (1 / s) := by
          have hm1 : AEMeasurable (fun w ↦ ‖planarWirtingerDeriv (ρ₂s n) w‖ₑ ^ (2 : ℝ))
              (volume.restrict B_img) :=
            ((continuous_planarWirtingerDeriv_of_contDiff
              (hρ₂s_prop n).1).measurable.eNorm.pow_const 2).aemeasurable
          have hm2 : AEMeasurable (fun w ↦ ‖μ₂s n w - μ₂₀ w‖ₑ ^ (2 : ℝ))
              (volume.restrict B_img) :=
            (((hμ₂s_prop n).1.continuous.measurable.sub
              hμ₂₀_sm.measurable).eNorm.pow_const 2).aemeasurable
          have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict B_img) hrs hm1 hm2
          refine hhol.trans (mul_le_mul' ?_ ?_)
          · have hpow1 : (fun w ↦ (‖planarWirtingerDeriv (ρ₂s n) w‖ₑ ^ (2 : ℝ)) ^ r) =
                fun w ↦ ‖planarWirtingerDeriv (ρ₂s n) w‖ₑ ^ p₂.toReal := by
              ext w
              rw [← ENNReal.rpow_mul]
              congr 1; dsimp [r]; ring
            rw [hpow1]
            have heq_r : (∫⁻ w in B_img, ‖planarWirtingerDeriv (ρ₂s n) w‖ₑ ^ p₂.toReal ∂volume) ^
                (1 / r) =
                (eLpNorm (planarWirtingerDeriv (ρ₂s n)) p₂ (volume.restrict B_img)) ^ (2 : ℝ) := by
              rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₂1.ne_bot hp₂_top
                (continuous_planarWirtingerDeriv_of_contDiff
                  (hρ₂s_prop n).1).aestronglyMeasurable, ← ENNReal.rpow_mul]
              congr 1
              have hp₂_pos : 0 < p₂.toReal := by linarith
              dsimp [r]; field_simp
            rw [heq_r]
            exact ENNReal.rpow_le_rpow hn_d2 (by norm_num)
          · have hpow2 : (fun w ↦ (‖μ₂s n w - μ₂₀ w‖ₑ ^ (2 : ℝ)) ^ s) =
                fun w ↦ ‖μ₂s n w - μ₂₀ w‖ₑ ^ (2 * s) := by
              ext w; rw [← ENNReal.rpow_mul]
            rw [hpow2]
        have hen_le :
            ‖-(2 : ℂ) • ∫ z in (W : Set ℂ), (φ : ℂ → ℝ) (ρ₁ z) •
              (wirtingerBarCLM ((fderiv ℝ (ρ₂s n : ℂ → ℂ) (F z)).comp (fderiv ℝ F z)) *
                  planarWirtingerDeriv ρ₁ z -
                wirtingerCLM ((fderiv ℝ (ρ₂s n : ℂ → ℂ) (F z)).comp (fderiv ℝ F z)) *
                  planarWirtingerDerivBar ρ₁ z)‖ₑ ≤
            C_tot * (∫⁻ w in B_img, ‖μ₂s n w - μ₂₀ w‖ₑ ^ (2 * s) ∂volume) ^
              (1 / (2 * s)) := by
          have h2en : ‖(2 : ℂ)‖ₑ = (2 : ℝ≥0∞) := by
            rw [← ofReal_norm, Complex.norm_ofNat, ENNReal.ofReal_ofNat]
          rw [hint_restrict n, eNorm_smul, eNorm_neg, h2en]
          calc (2 : ℝ≥0∞) * ‖∫ z in E_diff, _‖ₑ
              ≤ 2 * ∫⁻ z in E_diff, ‖_‖ₑ ∂volume := by
                gcongr; exact eNorm_integral_le_lintegral_eNorm _
            _ ≤ 2 * ∫⁻ z in E_diff, ENNReal.ofReal (M_φ * C_q) * (A z * B n z) ∂volume :=
                mul_le_mul_right (lintegral_mono_ae (hae_bound n)) 2
            _ = 2 * ENNReal.ofReal (M_φ * C_q) * ∫⁻ z in E_diff, (A * B n) z ∂volume := by
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]; rfl
            _ ≤ 2 * ENNReal.ofReal (M_φ * C_q) *
                  ((∫⁻ z in E_diff, A z ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) *
                    (∫⁻ z in E_diff, B n z ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ))) := by
                gcongr
                exact ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict E_diff) h22
                  hA_meas hB_meas
            _ ≤ 2 * ENNReal.ofReal (M_φ * C_q) *
                  ((∫⁻ z in E_diff, A z ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) *
                    (M_d2 ^ (2 : ℝ) *
                      (∫⁻ w in B_img, ‖μ₂s n w - μ₂₀ w‖ₑ ^ (2 * s) ∂volume) ^ (1 / s)) ^
                        (1 / (2 : ℝ))) := by
                gcongr
                exact (hB_sq_le n).trans hHolder_B
            _ = C_tot * (∫⁻ w in B_img, ‖μ₂s n w - μ₂₀ w‖ₑ ^ (2 * s) ∂volume) ^
                  (1 / (2 * s)) := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
                  ← ENNReal.rpow_mul]
                have h2half : (2 : ℝ) * (1 / 2) = 1 := by norm_num
                have hs2 : 1 / s * (1 / 2) = 1 / (2 * s) := by ring
                rw [h2half, ENNReal.rpow_one, hs2]
                dsimp only [C_tot]
                ring
        have hfin_rhs : C_tot *
            (∫⁻ w in B_img, ‖μ₂s n w - μ₂₀ w‖ₑ ^ (2 * s) ∂volume) ^ (1 / (2 * s)) ≠ ⊤ := by
          have hterm_fin :
              ∫⁻ w in B_img, ‖μ₂s n w - μ₂₀ w‖ₑ ^ (2 * s) ∂volume ≠ ⊤ := by
            have hle : ∫⁻ w in B_img, ‖μ₂s n w - μ₂₀ w‖ₑ ^ (2 * s) ∂volume ≤
                ∫⁻ _ in B_img, (ENNReal.ofReal (2 * k₂)) ^ (2 * s) ∂volume := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_restrict_of_ae hρ₂.isCompactBeltramiCoeff.ae_norm_le,
                ae_restrict_of_ae hμ₂₀_ae] with w hw_le hw_eq
              refine ENNReal.rpow_le_rpow ?_ (by positivity)
              rw [← ofReal_norm]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [← hw_eq]
              calc ‖μ₂s n w - μ₂ w‖ ≤ ‖μ₂s n w‖ + ‖μ₂ w‖ := norm_sub_le _ _
                _ ≤ k₂ + k₂ := add_le_add ((hμ₂s_prop n).2.2 w) hw_le
                _ = 2 * k₂ := by ring
            rw [setLIntegral_const] at hle
            exact ne_top_of_le_ne_top
              (ENNReal.mul_ne_top
                (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
                hBimg_cpt.measure_lt_top.ne) hle
          exact ENNReal.mul_ne_top hCtot_ne_top
            (ENNReal.rpow_ne_top_of_nonneg (by positivity) hterm_fin)
        rw [← toReal_eNorm]
        refine (ENNReal.toReal_mono hfin_rhs hen_le).trans_eq ?_
        rw [ENNReal.toReal_mul]
      have hlim_rhs : Tendsto (fun n ↦
          C_tot.toReal *
            ((∫⁻ w in B_img, ‖μ₂s n w - μ₂₀ w‖ₑ ^ (2 * s) ∂volume) ^
              (1 / (2 * s))).toReal) atTop (𝓝 0) := by
        have hp : Tendsto (fun n ↦
            (∫⁻ w in B_img, ‖μ₂s n w - μ₂₀ w‖ₑ ^ (2 * s) ∂volume) ^ (1 / (2 * s)))
            atTop (𝓝 0) := by
          have h0 : (0 : ℝ≥0∞) ^ (1 / (2 * s)) = 0 :=
            ENNReal.zero_rpow_of_pos (by positivity)
          have ht :=
            (ENNReal.continuous_rpow_const (y := 1 / (2 * s))).continuousAt.tendsto.comp
              hμ_int_tend
          simpa only [Function.comp_def, h0] using ht
        have htr := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hp
        simpa [Function.comp_def] using htr.const_mul C_tot.toReal
      exact squeeze_zero_norm' hbound_real hlim_rhs
    have hLHS_zero : (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w 1 • H w) +
        I • (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w I • H w) = 0 :=
      tendsto_nhds_unique hLHS (hRHS.congr fun n ↦ (hibp n).symm)
    rw [hLHS_zero]
    simp
  exact hweak0.differentiableOn hH_cont.continuousOn

end LocalConjugacy

/-! ### Section 3: Global Stoilow–Ahlfors–Bers quasiregular Beltrami conjugacy -/

section GlobalConjugacy

/-- Pure-proof under standard Lean axioms of the Stoilow–Ahlfors–Bers quasiregular Beltrami
conjugacy theorem:
whenever `PaperLib.Complex.IsBeltramiQuasiregularIntertwining k₁ k₂ K μ₁ μ₂ F ρ₁ ρ₂` holds on `ℂ`,
the conjugate map `w ↦ ρ₂ (F (ρ₁.symm w))` is entire (`Differentiable ℂ`) on `ℂ`. -/
theorem stoilow_beltrami_conjugacy_proof {k₁ k₂ K : ℝ} {μ₁ μ₂ F : ℂ → ℂ} {ρ₁ ρ₂ : ℂ ≃ₜ ℂ}
    (h : PaperLib.Complex.IsBeltramiQuasiregularIntertwining k₁ k₂ K μ₁ μ₂ F ρ₁ ρ₂) :
    Differentiable ℂ (fun w : ℂ ↦ ρ₂ (F (ρ₁.symm w))) := by
  rcases h with ⟨hρ₁, hρ₂, hF_qr, hF_pb⟩
  set H : ℂ → ℂ := fun w ↦ ρ₂ (F (ρ₁.symm w))
  have hF_cont : Continuous F := continuousOn_univ.1 hF_qr.2.1
  have hH_cont : Continuous H := ρ₂.continuous.comp (hF_cont.comp ρ₁.symm.continuous)
  set kK : ℝ := beltramiEccentricity K
  have hkK0 : 0 ≤ kK := (isBeltramiCoeff_beltramiEccentricity hF_qr.1).nonneg
  have hkK1 : kK < 1 := (isBeltramiCoeff_beltramiEccentricity hF_qr.1).lt_one
  intro w₀
  set z₀ : ℂ := ρ₁.symm w₀
  set R : ℝ := ‖z₀‖ + 1
  have hR_pos : 0 < R := by dsimp [R]; linarith [norm_nonneg z₀]
  have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp [R]; linarith
  -- Local Beltrami coefficient `ν = 1_{ball 0 R} * (∂̄ F / ∂ F)` on `ball 0 R`.
  let ν : ℂ → ℂ := (Metric.ball (0 : ℂ) R).indicator (beltramiCoeff F)
  have hν_meas : AEStronglyMeasurable ν volume :=
    (((measurable_planarWirtingerDerivBar F).div
      (measurable_planarWirtingerDeriv F)).indicator isOpen_ball.measurableSet).aestronglyMeasurable
  have hF_ecc_vol : ∀ᵐ z : ℂ ∂volume,
      ‖planarWirtingerDerivBar F z‖ ≤ kK * ‖planarWirtingerDeriv F z‖ := by
    simpa only [Measure.restrict_univ] using hF_qr.2.2.2.2.2.2
  have hν_le : ∀ᵐ z : ℂ ∂volume, ‖ν z‖ ≤ kK := by
    filter_upwards [hF_ecc_vol] with z hz
    dsimp only [ν]
    by_cases hzb : z ∈ Metric.ball (0 : ℂ) R
    · rw [Set.indicator_of_mem hzb, beltramiCoeff_apply]
      by_cases hdp : planarWirtingerDeriv F z = 0
      · simp [hdp, hkK0]
      · rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hdp)]
        exact hz
    · rw [Set.indicator_of_notMem hzb, norm_zero]
      exact hkK0
  have hν_out : ∀ᵐ z : ℂ ∂volume, z ∉ closedBall (0 : ℂ) R → ν z = 0 :=
    ae_of_all _ fun z hz ↦
      Set.indicator_of_notMem (fun h' ↦ hz (Metric.ball_subset_closedBall h')) _
  obtain ⟨p, hp_fact, hp1, hp_top, hp_gt2, _hp_lt4, hkB⟩ :=
    exists_beurlingLp_mul_lt_one_sb hkK0 hkK1
  obtain ⟨ψ, h_lim, _νs, ψs, _hνs_prop, _hνs_lim, hψs_prop, hψ_unif, hψ_symm_unif, _hψ_T,
    ⟨hh_p, _hh_supp, hh_fix, hbar_tend, hpart_tend⟩⟩ :=
    exists_smooth_beltrami_approx_of_compact hkK0 hkK1 hR_pos hν_meas hν_le hν_out
      hp1 hp_top hp_gt2 hkB
  -- Stoilow base-case factorization: `h_R := F ∘ ψ⁻¹` is holomorphic on `U_R := ψ '' ball 0 R`.
  let B_open : Opens ℂ := ⟨Metric.ball (0 : ℂ) R, isOpen_ball⟩
  have hDF_l2 : TauCeti.MemLpLoc 2 (B_open : Set ℂ) (fderiv ℝ F) :=
    TauCeti.memLpLoc_iff.2 fun C _hCB hC_cpt ↦
      (memLp_two_iff_integrable_sq_norm
        (measurable_fderiv ℝ F).aestronglyMeasurable.restrict).2
        (hF_qr.2.2.2.1.integrableOn_compact_subset (subset_univ _) hC_cpt)
  have hF_belt_B : ∀ᵐ z : ℂ ∂volume.restrict (B_open : Set ℂ),
      wirtingerBarCLM (fderiv ℝ F z) = ν z * wirtingerCLM (fderiv ℝ F z) := by
    filter_upwards [ae_restrict_of_ae (by simpa only [Measure.restrict_univ] using
      hF_qr.2.2.2.2.2.2), ae_restrict_mem isOpen_ball.measurableSet] with z hz hzb
    rw [wirtingerBarCLM_fderiv, wirtingerCLM_fderiv]
    dsimp only [ν]
    have hzb' : z ∈ Metric.ball (0 : ℂ) R := hzb
    rw [Set.indicator_of_mem hzb', beltramiCoeff_apply]
    by_cases hdp : planarWirtingerDeriv F z = 0
    · rw [hdp, norm_zero, mul_zero] at hz
      have hb0 : planarWirtingerDerivBar F z = 0 :=
        norm_eq_zero.1 (le_antisymm hz (norm_nonneg _))
      simp [hdp, hb0]
    · exact (div_mul_cancel₀ _ hdp).symm
  have hh_R_diff : DifferentiableOn ℂ (fun u : ℂ ↦ F (ψ.symm u)) (ψ '' (B_open : Set ℂ)) :=
    stoilow_base_case (fun n ↦ (hψs_prop n).1) (fun n ↦ (hψs_prop n).2.1)
      (fun n ↦ (hψs_prop n).2.2.1) hψ_unif hψ_symm_unif hp_gt2.le hp_top
      (aestronglyMeasurable_const.add
        (Lp.aestronglyMeasurable (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (hh_p.toLp h_lim))))
      hh_p.aestronglyMeasurable hpart_tend hbar_tend
      hF_cont.continuousOn (isKQuasiregularOn_mono_univ hF_qr B_open).hasWeakFDerivOn
      hDF_l2 hF_belt_B (ae_restrict_of_ae hh_fix)
  set h_R : ℂ → ℂ := fun u ↦ F (ψ.symm u)
  set U_R : Set ℂ := ψ '' Metric.ball (0 : ℂ) R
  have hU_open : IsOpen U_R := ψ.isOpenMap _ isOpen_ball
  have hU_preconn : IsPreconnected U_R :=
    (convex_ball (0 : ℂ) R).isPreconnected.image ψ ψ.continuous.continuousOn
  have hu₀ : ψ z₀ ∈ U_R := ⟨z₀, hz₀_ball, rfl⟩
  by_cases hzero : ∀ u ∈ U_R, deriv h_R u = 0
  · -- Case 1: `h_R` is constant on `U_R`, hence `H` is locally constant near `w₀`.
    obtain ⟨c, hc⟩ := hU_open.exists_is_const_of_deriv_eq_zero hU_preconn hh_R_diff hzero
    have hw₀_mem : w₀ ∈ ρ₁ '' Metric.ball (0 : ℂ) R :=
      ⟨z₀, hz₀_ball, ρ₁.apply_symm_apply w₀⟩
    have hev : H =ᶠ[𝓝 w₀] fun _ ↦ ρ₂ c := by
      filter_upwards [(ρ₁.isOpenMap _ isOpen_ball).mem_nhds hw₀_mem] with w hw
      rcases hw with ⟨z, hz, rfl⟩
      dsimp only [H]
      rw [ρ₁.symm_apply_apply]
      have hFz : F z = c := by
        simpa [h_R, ψ.symm_apply_apply] using hc (ψ z) ⟨z, hz, rfl⟩
      rw [hFz]
    exact (differentiableAt_const (ρ₂ c)).congr_of_eventuallyEq hev
  · -- Case 2: `deriv h_R` is not identically zero on `U_R`, so its zeros are isolated.
    push Not at hzero
    obtain ⟨u₁, hu₁_mem, hu₁_ne⟩ := hzero
    have hh_R_an : AnalyticOnNhd ℂ h_R U_R :=
      (analyticOnNhd_iff_differentiableOn hU_open).2 hh_R_diff
    have hderiv_an : AnalyticOnNhd ℂ (deriv h_R) U_R := hh_R_an.deriv
    have h_ev_ne : ∀ᶠ u in 𝓝[≠] (ψ z₀), deriv h_R u ≠ 0 := by
      by_contra hnot
      have hfreq : ∃ᶠ u in 𝓝[≠] (ψ z₀), deriv h_R u = 0 := by
        simpa [Filter.not_eventually] using hnot
      exact hu₁_ne (hderiv_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
        hU_preconn hu₀ hfreq hu₁_mem)
    have hdiff_of_ne : ∀ u ∈ U_R, deriv h_R u ≠ 0 → DifferentiableAt ℂ H (ρ₁ (ψ.symm u)) := by
      intro u hu hne
      have hstrict : HasStrictDerivAt h_R (deriv h_R u) u := (hh_R_an u hu).hasStrictDerivAt
      let φ_loc := (hstrict.hasStrictFDerivAt_equiv hne).toOpenPartialHomeomorph h_R
      have hu_src : u ∈ φ_loc.source :=
        (hstrict.hasStrictFDerivAt_equiv hne).mem_toOpenPartialHomeomorph_source
      have hφ_inj : Set.InjOn h_R φ_loc.source := by
        have hinj := φ_loc.injOn
        rwa [(hstrict.hasStrictFDerivAt_equiv hne).toOpenPartialHomeomorph_coe] at hinj
      let D : Set ℂ := φ_loc.source ∩ U_R
      let W : Opens ℂ := ⟨ψ ⁻¹' D, (φ_loc.open_source.inter hU_open).preimage ψ.continuous⟩
      have hF_inj_W : Set.InjOn F (W : Set ℂ) := fun z₁ hz₁ z₂ hz₂ hEq ↦ by
        have hhEq : h_R (ψ z₁) = h_R (ψ z₂) := by
          simpa [h_R, ψ.symm_apply_apply] using hEq
        exact ψ.injective (hφ_inj hz₁.1 hz₂.1 hhEq)
      have hH_diff_W := differentiableOn_conj_of_injOn hρ₁ hρ₂ hF_qr hF_pb W hF_inj_W
      have hmem_W : ψ.symm u ∈ (W : Set ℂ) := by
        change ψ (ψ.symm u) ∈ φ_loc.source ∩ U_R
        rw [ψ.apply_symm_apply]
        exact ⟨hu_src, hu⟩
      exact hH_diff_W.differentiableAt
        ((ρ₁.isOpenMap _ W.isOpen).mem_nhds ⟨ψ.symm u, hmem_W, rfl⟩)
    -- Transport `u ∈ U_R ∧ deriv h_R u ≠ 0` back along the homeomorphism `e = ψ ∘ ρ₁⁻¹`.
    let e : ℂ ≃ₜ ℂ := ρ₁.symm.trans ψ
    have htend_e : Tendsto e (𝓝[≠] w₀) (𝓝[≠] (ψ z₀)) := by
      have he0 : e w₀ = ψ z₀ := rfl
      rw [← he0, tendsto_nhdsWithin_iff]
      refine ⟨(e.continuous.tendsto w₀).mono_left nhdsWithin_le_nhds, ?_⟩
      exact eventually_nhdsWithin_of_forall fun w hw hEq ↦ hw (e.injective hEq)
    have h_ev_u : ∀ᶠ u in 𝓝[≠] (ψ z₀), u ∈ U_R ∧ deriv h_R u ≠ 0 :=
      (eventually_nhdsWithin_of_eventually_nhds (hU_open.mem_nhds hu₀)).and h_ev_ne
    have h_ev_diff : ∀ᶠ w in 𝓝[≠] w₀, DifferentiableAt ℂ H w := by
      filter_upwards [htend_e.eventually h_ev_u] with w ⟨hwU, hne⟩
      have hd := hdiff_of_ne (e w) hwU hne
      simpa [e, Homeomorph.trans_apply, ψ.symm_apply_apply, ρ₁.apply_symm_apply] using hd
    exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      h_ev_diff hH_cont.continuousAt).differentiableAt

end GlobalConjugacy

end Complex
