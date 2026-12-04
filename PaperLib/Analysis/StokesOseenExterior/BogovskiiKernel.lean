module

public import PaperLib.Analysis.StokesOseenExterior.BogovskiiRaw

import PaperLib.Analysis.StokesOseenExterior.BogovskiiRadial
import PaperLib.Analysis.StokesOseenExterior.BogovskiiSingular
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Singular $L^q$ and $W^{2,q}$ Estimates for the Raw Bogovskii Operator

This module proves the uniform $L^q(\mathbb{R}^3)$ estimates ($1 < q < \infty$) for first and
second partial derivatives of the non-singular Bogovskii operator `bogovskiiRaw`, combining the
radial integral decomposition from `BogovskiiRadial` with the oscillatory Calderón–Zygmund estimate
from `BogovskiiSingular` via Fourier inversion of the weight $\eta$ and Minkowski's integral
inequality.

## Main declarations

* `TauCeti.PDE.contDiff_partialDerivComplex`: smoothness preservation under `partialDerivComplex`.
* `TauCeti.PDE.tsupport_partialDerivComplex_subset`: support inclusion for `partialDerivComplex`.
* `TauCeti.PDE.integral_partialDerivComplex_mul_eq_neg`: integration by parts on $\mathbb{R}^3$.
* `TauCeti.PDE.exists_eLpNorm_bogovskiiRawCoord_partialDeriv_le`: uniform $L^q$ bound for
  $(\mathcal{B}_\eta(\partial_k h))_j$.
* `TauCeti.PDE.exists_eLpNorm_partialDeriv_bogovskiiRawCoord_le`: uniform $L^q$ bound for
  $\partial_k (\mathcal{B}_\eta h)_j$.
* `TauCeti.PDE.exists_eLpNorm_secondDeriv_bogovskiiRawCoord_le`: uniform $L^q$ bound for
  $\partial_\ell \partial_k (\mathcal{B}_\eta h)_j$.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real InnerProductSpace FourierTransform

/-! ### Partial-Derivative Smoothness, Support, and Integration by Parts -/

/-- Smoothness preservation under `partialDerivComplex`. -/
lemma contDiff_partialDerivComplex (j : Fin 3) {ψ : Euclid3 → ℂ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (partialDerivComplex j ψ) := by
  rw [funext (partialDerivComplex_apply j ψ)]
  exact (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j 1)).contDiff.comp
    (hψ.fderiv_right (m := (∞ : ℕ∞ω)) (by simp))

/-- Topological support inclusion for `partialDerivComplex`. -/
lemma tsupport_partialDerivComplex_subset (j : Fin 3) (ψ : Euclid3 → ℂ) :
    tsupport (partialDerivComplex j ψ) ⊆ tsupport ψ := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport ψ)
  rw [Function.mem_support] at hx
  by_contra hnot
  exact hx (by rw [partialDerivComplex_apply, fderiv_of_notMem_tsupport ℝ hnot]; simp)

/-- Integration by parts on $\mathbb{R}^3$ for smooth `f` and smooth compactly supported `g`. -/
lemma integral_partialDerivComplex_mul_eq_neg {f g : Euclid3 → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g) (k : Fin 3) :
    ∫ y : Euclid3, partialDerivComplex k f y * g y =
      -∫ y : Euclid3, f y * partialDerivComplex k g y := by
  let ek : Euclid3 := EuclideanSpace.single k 1
  have h0 := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := volume)
    ((hf.mul hg).of_le (by simp)) hgs.mul_left ek
  have hpt : ∀ y : Euclid3, fderiv ℝ (fun z ↦ f z * g z) y ek =
      partialDerivComplex k f y * g y + f y * partialDerivComplex k g y := by
    intro y
    change fderiv ℝ (f * g) y ek = _
    have hfd := ((hf.differentiable (by simp) y).hasFDerivAt.mul
      (hg.differentiable (by simp) y).hasFDerivAt).fderiv
    have heval := congrArg (fun L : Euclid3 →L[ℝ] ℂ ↦ L ek) hfd
    simpa only [add_apply, smul_apply, smul_eq_mul, partialDerivComplex_apply, ek, add_comm,
      mul_comm] using heval
  have hint1 : Integrable (fun y : Euclid3 ↦ partialDerivComplex k f y * g y) volume :=
    ((continuous_partialDerivComplex hf k).mul hg.continuous).integrable_of_hasCompactSupport
      hgs.mul_left
  have hint2 : Integrable (fun y : Euclid3 ↦ f y * partialDerivComplex k g y) volume :=
    (hf.continuous.mul (continuous_partialDerivComplex hg k)).integrable_of_hasCompactSupport
      (hasCompactSupport_partialDerivComplex hgs k).mul_left
  simp_rw [hpt] at h0
  rw [integral_add hint1 hint2] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-! ### Uniform $L^q$ Estimates for First and Second Derivatives -/

/-- **Uniform $L^q(\mathbb{R}^3)$ singular estimate for $(\mathcal{B}_\eta(\partial_k h))_j$**:
for every $q > 1$ and $\eta \in C_c^\infty(B(0, R_0); \mathbb{R})$, there exists $C \ge 0$ such
that for every $h \in C_c^\infty(B(0, R_0); \mathbb{C})$ and $j, k \in \{0, 1, 2\}$,
$$\|(\mathcal{B}_\eta (\partial_k h))_j\|_{L^q(\mathbb{R}^3)} \le
  C\,\|h\|_{L^q(\mathbb{R}^3)}.$$ -/
theorem exists_eLpNorm_bogovskiiRawCoord_partialDeriv_le {η : Euclid3 → ℝ}
    (hη : ContDiff ℝ ∞ η) {R₀ : ℝ} (hR₀ : 0 < R₀) (hηR : tsupport η ⊆ ball 0 R₀)
    {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ≥0, ∀ (j k : Fin 3) (h : Euclid3 → ℂ), ContDiff ℝ ∞ h →
      tsupport h ⊆ ball 0 R₀ →
      eLpNorm (bogovskiiRawCoord η (partialDerivComplex k h) j) (ENNReal.ofReal q) volume ≤
        C * eLpNorm h (ENNReal.ofReal q) volume := by
  obtain ⟨ψ, hψ, hψs, hψe, hψ1, hψ_sub⟩ :=
    exists_even_radial_cutoff (R := 2 * R₀) (by positivity)
  have hψ_sub' : tsupport ψ ⊆ Icc (-(4 * R₀)) (4 * R₀) := by
    simpa [show 2 * (2 * R₀) = 4 * R₀ by ring] using hψ_sub
  obtain ⟨C_cz, hC_cz⟩ := exists_eLpNorm_bogovskiiOscConv_le hψ hψs hψe (R := 2 * R₀)
    (by positivity) hψ1 hq
  obtain ⟨C₀, C₁, hC₀, hC₁, hP2_ker⟩ :=
    PaperLib.Analysis.StokesOseenExterior.exists_bogovskiiRemainderKernel_bounds
      (hη.of_le (by simp)) hR₀ hηR (hψ.of_le (by simp)) hψs hψ_sub'
  -- Fourier decay of `ηC`.
  have hηs : HasCompactSupport η := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 R₀) ((subset_tsupport η).trans (hηR.trans ball_subset_closedBall))
  let ηC : Euclid3 → ℂ := fun y ↦ (η y : ℂ)
  have hηC_cd : ContDiff ℝ ∞ ηC := Complex.ofRealCLM.contDiff.comp hη
  have hηC_cs : HasCompactSupport ηC := hηs.comp_left Complex.ofReal_zero
  obtain ⟨C_f, hC_f⟩ := TauCeti.exists_one_add_norm_pow_mul_norm_fourier_le hηC_cd hηC_cs 6
  have hC_f0 : 0 ≤ C_f :=
    (mul_nonneg (pow_nonneg (by positivity) 6) (norm_nonneg (𝓕 ηC 0))).trans (hC_f 0)
  have hjb : Integrable (fun ξ : Euclid3 ↦ (1 + ‖ξ‖) ^ (-4 : ℝ)) volume := by
    refine (TauCeti.integrable_one_add_norm_rpow_neg_add_one (n := 3)).congr
      (ae_of_all _ fun ξ ↦ ?_)
    norm_num
  have hFη_cont : Continuous (𝓕 ηC) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (hηC_cd.continuous.integrable_of_hasCompactSupport hηC_cs)
  have hFη_int : Integrable (𝓕 ηC) volume := by
    refine (hjb.const_mul C_f).mono' hFη_cont.aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    have h1 : 0 < 1 + ‖ξ‖ := by positivity
    have h6 : (1 + ‖ξ‖) ^ 6 * ‖𝓕 ηC ξ‖ ≤ C_f := hC_f ξ
    have hpow : (1 + ‖ξ‖) ^ (-4 : ℝ) = ((1 + ‖ξ‖) ^ 4)⁻¹ := by
      rw [Real.rpow_neg h1.le]; norm_cast
    rw [hpow]
    calc ‖𝓕 ηC ξ‖
        ≤ C_f / (1 + ‖ξ‖) ^ 6 := (le_div_iff₀ (pow_pos h1 6)).mpr (by linarith)
      _ ≤ C_f * ((1 + ‖ξ‖) ^ 4)⁻¹ := by
          rw [div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos h1 4) ?_) hC_f0
          exact pow_le_pow_right₀ (by linarith [norm_nonneg ξ]) (by norm_num : 4 ≤ 6)
  have hFη_inv : 𝓕⁻ (𝓕 ηC) = ηC :=
    hηC_cd.continuous.fourierInv_fourier_eq
      (hηC_cd.continuous.integrable_of_hasCompactSupport hηC_cs) hFη_int
  have hFη_wt :
      ∫⁻ ξ : Euclid3, ‖𝓕 ηC ξ‖ₑ * ENNReal.ofReal ((1 + 2 * R₀ * ‖ξ‖) ^ 2) < ⊤ := by
    let M_R : ℝ := max 1 (2 * R₀)
    have hMR : 0 < M_R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hdom : ∀ ξ : Euclid3,
        ‖𝓕 ηC ξ‖ₑ * ENNReal.ofReal ((1 + 2 * R₀ * ‖ξ‖) ^ 2) ≤
          ENNReal.ofReal (C_f * M_R ^ 2 * (1 + ‖ξ‖) ^ (-4 : ℝ)) := by
      intro ξ
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : 0 < 1 + ‖ξ‖ := by positivity
      have hlin : 1 + 2 * R₀ * ‖ξ‖ ≤ M_R * (1 + ‖ξ‖) := by
        have h1M : 1 ≤ M_R := le_max_left _ _
        have h2M : 2 * R₀ ≤ M_R := le_max_right _ _
        nlinarith [norm_nonneg ξ]
      have hsq : (1 + 2 * R₀ * ‖ξ‖) ^ 2 ≤ M_R ^ 2 * (1 + ‖ξ‖) ^ 2 := by
        have hsq' : (1 + 2 * R₀ * ‖ξ‖) ^ 2 ≤ (M_R * (1 + ‖ξ‖)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hlin 2
        linarith
      have hpow : (1 + ‖ξ‖) ^ (-4 : ℝ) = ((1 + ‖ξ‖) ^ 4)⁻¹ := by
        rw [Real.rpow_neg h1.le]; norm_cast
      rw [hpow]
      have h6 : ‖𝓕 ηC ξ‖ * (1 + ‖ξ‖) ^ 6 ≤ C_f := by linarith [hC_f ξ]
      calc ‖𝓕 ηC ξ‖ * (1 + 2 * R₀ * ‖ξ‖) ^ 2
          ≤ ‖𝓕 ηC ξ‖ * (M_R ^ 2 * (1 + ‖ξ‖) ^ 2) := by gcongr
        _ = (‖𝓕 ηC ξ‖ * (1 + ‖ξ‖) ^ 6) * M_R ^ 2 * ((1 + ‖ξ‖) ^ 4)⁻¹ := by
            field_simp [h1.ne']
        _ ≤ C_f * M_R ^ 2 * ((1 + ‖ξ‖) ^ 4)⁻¹ := by gcongr
    refine (lintegral_mono hdom).trans_lt ?_
    have hfin := (hjb.const_mul (C_f * M_R ^ 2)).hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ by positivity)] at hfin
    exact hfin
  have hB_wt :
      ∫⁻ z in ball (0 : Euclid3) (4 * R₀), ENNReal.ofReal (‖z‖ ^ (-2 : ℝ)) < ⊤ := by
    have hfin := (integrableOn_norm_rpow_neg_two_ball (4 * R₀)).hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ by positivity)] at hfin
    exact hfin
  let K₁_e : ℝ≥0∞ := ENNReal.ofReal (8 * R₀ ^ 3) * (C_cz : ℝ≥0∞) *
    ∫⁻ ξ : Euclid3, ‖𝓕 ηC ξ‖ₑ * ENNReal.ofReal ((1 + 2 * R₀ * ‖ξ‖) ^ 2)
  let K₂_e : ℝ≥0∞ := ENNReal.ofReal (2 * R₀ * C₁) *
    ∫⁻ z in ball (0 : Euclid3) (4 * R₀), ENNReal.ofReal (‖z‖ ^ (-2 : ℝ))
  have hK_ne : K₁_e + K₂_e ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top) hFη_wt.ne,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB_wt.ne⟩
  refine ⟨(K₁_e + K₂_e).toNNReal, fun j k h hh hhR ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hK_ne]
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have hp_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hdh_cd : ContDiff ℝ ∞ (partialDerivComplex k h) := contDiff_partialDerivComplex k hh
  have hdhR : tsupport (partialDerivComplex k h) ⊆ ball 0 R₀ :=
    (tsupport_partialDerivComplex_subset k h).trans hhR
  have hhs : HasCompactSupport h := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 R₀) ((subset_tsupport h).trans (hhR.trans ball_subset_closedBall))
  have hdhs : HasCompactSupport (partialDerivComplex k h) :=
    hasCompactSupport_partialDerivComplex hhs k
  obtain ⟨Mdh, hMdh⟩ := hdh_cd.continuous.norm.bddAbove_range_of_hasCompactSupport hdhs.norm
  have hMdh0 : 0 ≤ Mdh := (norm_nonneg _).trans (hMdh ⟨0, rfl⟩)
  have hraw_m : AEStronglyMeasurable
      (bogovskiiRawCoord η (partialDerivComplex k h) j) volume :=
    (contDiff_bogovskiiRawCoord hη hηs hdh_cd hdhs j).continuous.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hraw_m,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hh.continuous.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq_pos.le]
  let ν_ρ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) (2 * R₀))
  let Osc : Euclid3 → ℝ → Euclid3 → ℂ := fun x ρ ξ ↦
    ∫ y : Euclid3, bogovskiiOscKernel ψ j (ρ • ξ) (x - y) * partialDerivComplex k h y
  let G₁ : Euclid3 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (4 * R₀ ^ 2) *
    ∫⁻ ρ, (∫⁻ ξ : Euclid3, ‖𝓕 ηC ξ‖ₑ * ‖Osc x ρ ξ‖ₑ) ∂ν_ρ
  let G₂ : Euclid3 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (2 * R₀ * C₁) *
    ∫⁻ z in ball (0 : Euclid3) (4 * R₀),
      ENNReal.ofReal (‖z‖ ^ (-2 : ℝ)) * ‖h (x - z)‖ₑ
  -- Pointwise enorm domination: `‖bogovskiiRawCoord η (∂_k h) j x‖ₑ ≤ G₁ x + G₂ x`.
  have hpt : ∀ x : Euclid3,
      ‖bogovskiiRawCoord η (partialDerivComplex k h) j x‖ₑ ≤ G₁ x + G₂ x := by
    intro x
    rw [PaperLib.Analysis.StokesOseenExterior.bogovskiiRawCoord_eq_radial_sum
      hη.continuous hdh_cd.continuous hR₀ hηR hdhR hψ.continuous hψ1 j x]
    refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
    · -- Piece 1: Fourier inversion of `ηC` + Fubini in `(z, ξ)` + substitution `y = x - z`.
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      dsimp only [G₁, ν_ρ]
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ ↦ ?_)
      have hρ2 : ‖((ρ ^ 2 : ℝ) : ℂ)‖ₑ ≤ ENNReal.ofReal (4 * R₀ ^ 2) := by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ρ)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [hρ.1, hρ.2])
      rw [eNorm_mul]
      refine mul_le_mul' hρ2 ?_
      have hfour_inner : ∀ z : Euclid3, z ≠ 0 →
          ((ψ ‖z‖ * (z j / ‖z‖ ^ 3) : ℝ) : ℂ) * (η (x + (ρ / ‖z‖) • z) : ℂ) *
            partialDerivComplex k h (x - z) =
          ∫ ξ : Euclid3,
            (Complex.exp (2 * Real.pi * Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * 𝓕 ηC ξ) *
            (bogovskiiOscKernel ψ j (ρ • ξ) z * partialDerivComplex k h (x - z)) := by
        intro z _
        have hη_eq : (η (x + (ρ / ‖z‖) • z) : ℂ) =
            ∫ ξ : Euclid3,
              Complex.exp (↑(2 * Real.pi * ⟪ξ, x + (ρ / ‖z‖) • z⟫_ℝ) * Complex.I) *
              𝓕 ηC ξ := by
          have := congrFun hFη_inv (x + (ρ / ‖z‖) • z)
          rw [Real.fourierInv_eq'] at this
          simpa only [ηC, smul_eq_mul] using this.symm
        rw [hη_eq, ← integral_const_mul, ← integral_mul_const]
        refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
        have hexp :
            Complex.exp (↑(2 * Real.pi * ⟪ξ, x + (ρ / ‖z‖) • z⟫_ℝ) * Complex.I) =
            Complex.exp (2 * Real.pi * Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I *
                ((⟪z, ρ • ξ⟫_ℝ / ‖z‖ : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1
          rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm ξ z]
          push_cast; ring
        dsimp only
        rw [hexp, bogovskiiOscKernel_apply]; ring
      let H : Euclid3 × Euclid3 → ℂ := fun p ↦
        (Complex.exp (2 * Real.pi * Complex.I * (⟪p.2, x⟫_ℝ : ℂ)) * 𝓕 ηC p.2) *
          (bogovskiiOscKernel ψ j (ρ • p.2) p.1 * partialDerivComplex k h (x - p.1))
      have hH_int : Integrable H (volume.prod volume) := by
        have hosc_meas : Measurable (fun p : Euclid3 × Euclid3 ↦
            bogovskiiOscKernel ψ j (ρ • p.2) p.1) := by
          have h1 : Measurable (fun p : Euclid3 × Euclid3 ↦
              ((ψ ‖p.1‖ * (p.1 j / ‖p.1‖ ^ 3) : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.measurable.comp
              ((hψ.continuous.comp continuous_fst.norm).measurable.mul
                (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp
                  continuous_fst).measurable.div (continuous_fst.norm.pow 3).measurable))
          have h2 : Measurable (fun p : Euclid3 × Euclid3 ↦
              Complex.exp (2 * Real.pi * Complex.I *
                ((⟪p.1, ρ • p.2⟫_ℝ / ‖p.1‖ : ℝ) : ℂ))) :=
            Complex.continuous_exp.measurable.comp
              (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
                (((continuous_fst.inner (continuous_snd.const_smul ρ)).measurable).div
                  continuous_fst.norm.measurable)))
          exact h1.mul h2
        have hH_meas : AEStronglyMeasurable H (volume.prod volume) :=
          (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_snd.inner continuous_const)))).measurable.mul
            (hFη_cont.comp continuous_snd).measurable).mul
            (hosc_meas.mul (hdh_cd.continuous.comp
              (continuous_const.sub continuous_fst)).measurable)).aestronglyMeasurable
        obtain ⟨Mψ, hMψ⟩ := hψ.continuous.norm.bddAbove_range_of_hasCompactSupport hψs.norm
        have hMψ0 : 0 ≤ Mψ := (norm_nonneg _).trans (hMψ ⟨0, rfl⟩)
        have hdom_z : Integrable (fun z : Euclid3 ↦
            Mψ * Mdh *
              (ball (0 : Euclid3) (5 * R₀)).indicator (fun z ↦ ‖z‖ ^ (-2 : ℝ)) z) :=
          ((integrable_indicator_iff measurableSet_ball).mpr
            (integrableOn_norm_rpow_neg_two_ball (5 * R₀))).const_mul _
        refine (hdom_z.mul_prod hFη_int.norm).mono' hH_meas ?_
        have hae := (Measure.quasiMeasurePreserving_fst
          (μ := (volume : Measure Euclid3)) (ν := (volume : Measure Euclid3))).ae
          (compl_mem_ae_iff.mpr (measure_singleton (0 : Euclid3)))
        filter_upwards [hae] with p hz0
        simp only [H, norm_mul, norm_exp_two_pi_I_mul_real, one_mul]
        by_cases hzR : ‖p.1‖ < 5 * R₀
        · rw [indicator_of_mem (mem_ball_zero_iff.mpr hzR)]
          have hzn : 0 < ‖p.1‖ := norm_pos_iff.mpr hz0
          have hzj : |p.1 j| ≤ ‖p.1‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p.1 j
          have hosc_bd :
              ‖bogovskiiOscKernel ψ j (ρ • p.2) p.1‖ ≤ Mψ * ‖p.1‖ ^ (-2 : ℝ) := by
            rw [bogovskiiOscKernel_apply, norm_mul, norm_exp_two_pi_I_mul_real, mul_one,
              Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_pos hzn,
              Real.rpow_neg hzn.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
            have hψb : |ψ ‖p.1‖| ≤ Mψ := by
              simpa [Real.norm_eq_abs] using hMψ ⟨‖p.1‖, rfl⟩
            have hdiv : |p.1 j| / ‖p.1‖ ^ 3 ≤ (‖p.1‖ ^ 2)⁻¹ := by
              rw [div_le_iff₀ (pow_pos hzn 3)]
              calc |p.1 j| ≤ ‖p.1‖ := hzj
                _ = (‖p.1‖ ^ 2)⁻¹ * ‖p.1‖ ^ 3 := by field_simp [hzn.ne']
            exact mul_le_mul hψb hdiv (by positivity) hMψ0
          calc ‖𝓕 ηC p.2‖ * (‖bogovskiiOscKernel ψ j (ρ • p.2) p.1‖ *
                  ‖partialDerivComplex k h (x - p.1)‖)
              ≤ ‖𝓕 ηC p.2‖ * (Mψ * ‖p.1‖ ^ (-2 : ℝ) * Mdh) := by
                gcongr; exact hMdh ⟨_, rfl⟩
            _ = Mψ * Mdh * ‖p.1‖ ^ (-2 : ℝ) * ‖𝓕 ηC p.2‖ := by ring
        · have hψ0 : ψ ‖p.1‖ = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
            hzR (lt_of_le_of_lt (hψ_sub' hmem).2 (by linarith))
          rw [bogovskiiOscKernel_apply, hψ0]
          simp only [zero_mul, Complex.ofReal_zero, norm_zero, mul_zero]
          exact mul_nonneg (mul_nonneg (by positivity)
            (indicator_nonneg (fun _ _ ↦ by positivity) _)) (norm_nonneg _)
      have hcongr_z : (∫ z : Euclid3, ((ψ ‖z‖ * (z j / ‖z‖ ^ 3) : ℝ) : ℂ) *
            (η (x + (ρ / ‖z‖) • z) : ℂ) * partialDerivComplex k h (x - z)) =
          ∫ z : Euclid3, ∫ ξ : Euclid3, H (z, ξ) := by
        refine integral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Euclid3))] with z hz0
        exact hfour_inner z hz0
      rw [hcongr_z, ← integral_prod H hH_int, integral_prod_symm H hH_int]
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      refine lintegral_mono fun ξ ↦ ?_
      have hsub_y : (∫ z : Euclid3, H (z, ξ)) =
          (Complex.exp (2 * Real.pi * Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * 𝓕 ηC ξ) *
            Osc x ρ ξ := by
        simp only [H, Osc, integral_const_mul]
        congr 1
        rw [← integral_sub_left_eq_self (fun y : Euclid3 ↦
          bogovskiiOscKernel ψ j (ρ • ξ) (x - y) * partialDerivComplex k h y) volume x]
        simp only [sub_sub_cancel]
      rw [hsub_y, eNorm_mul, eNorm_mul, ← ofReal_norm (Complex.exp _), norm_exp_two_pi_I_mul_real,
        ENNReal.ofReal_one, one_mul]
    · -- Piece 2: Weak-singularity IBP in `z` for each `ρ ∈ Ioo 0 (2 * R₀)`.
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      have hrho_le : ∀ ρ ∈ Ioo (0 : ℝ) (2 * R₀),
          ‖∫ z : Euclid3,
              ((ψ ‖z‖ * (2 * ρ * (z j / ‖z‖ ^ 2) + z j / ‖z‖) : ℝ) : ℂ) *
              (η (x + (ρ / ‖z‖) • z) : ℂ) * partialDerivComplex k h (x - z)‖ₑ ≤
          ENNReal.ofReal C₁ * ∫⁻ z in ball (0 : Euclid3) (4 * R₀),
            ENNReal.ofReal (‖z‖ ^ (-2 : ℝ)) * ‖h (x - z)‖ₑ := by
        intro ρ hρ
        obtain ⟨hK_cd, hK_supp, hK_bd, hKd_bd⟩ := hP2_ker j k x ρ hρ
        let K : Euclid3 → ℂ := fun z ↦
          ((ψ ‖z‖ * (2 * ρ * (z j / ‖z‖ ^ 2) + z j / ‖z‖) : ℝ) : ℂ) *
            (η (x + (ρ / ‖z‖) • z) : ℂ)
        rw [PaperLib.Analysis.StokesOseenExterior.integral_kernel_mul_partialDerivComplex_eq
          (R := 4 * R₀) (by positivity) hC₀ hC₁
          hK_cd hK_supp hK_bd hKd_bd (hh.of_le (by simp)) hhs x]
        refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        have hsupp_ae :
            (fun z : Euclid3 ↦ ‖partialDerivComplex k K z * h (x - z)‖ₑ) ≤ᵐ[volume]
            (ball (0 : Euclid3) (4 * R₀)).indicator
              (fun z ↦ ENNReal.ofReal C₁ *
                (ENNReal.ofReal (‖z‖ ^ (-2 : ℝ)) * ‖h (x - z)‖ₑ)) := by
          filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Euclid3)),
            compl_mem_ae_iff.mpr (Measure.addHaar_sphere volume (0 : Euclid3) (4 * R₀))]
            with z hz0 hzs
          by_cases hzB : z ∈ ball (0 : Euclid3) (4 * R₀)
          · rw [indicator_of_mem hzB, eNorm_mul, ← mul_assoc,
              ← ENNReal.ofReal_mul hC₁, ← ofReal_norm (partialDerivComplex k K z)]
            gcongr
            exact hKd_bd z hz0
          · have hgt : 4 * R₀ < ‖z‖ := by
              have hge : 4 * R₀ ≤ ‖z‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hzB)
              have hne : ‖z‖ ≠ 4 * R₀ := by simpa [mem_sphere_zero_iff_norm] using hzs
              exact lt_of_le_of_ne hge hne.symm
            have hev : K =ᶠ[𝓝 z] (fun _ ↦ 0) := by
              filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds hgt] with y hy
              exact hK_supp y hy.le
            rw [indicator_of_notMem hzB, partialDerivComplex_apply, hev.fderiv_eq,
              fderiv_const_apply]
            simp
        refine (lintegral_mono_ae hsupp_ae).trans_eq ?_
        rw [lintegral_indicator measurableSet_ball]
      refine (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo hrho_le)).trans_eq ?_
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
      dsimp only [G₂]
      rw [show (2 * R₀ * C₁ : ℝ) = C₁ * (2 * R₀) by ring, ENNReal.ofReal_mul hC₁]
      ring
  -- Measurability of `G₁`, `G₂` and `L^q` Minkowski bounds.
  have hOsc_meas :
      Measurable (fun p : (Euclid3 × ℝ) × Euclid3 ↦ ‖Osc p.1.1 p.1.2 p.2‖ₑ) := by
    have hinner_m : StronglyMeasurable (fun q : ((Euclid3 × ℝ) × Euclid3) × Euclid3 ↦
        bogovskiiOscKernel ψ j (q.1.1.2 • q.1.2) (q.1.1.1 - q.2) *
          partialDerivComplex k h q.2) := by
      have hdiff :
          Continuous (fun q : ((Euclid3 × ℝ) × Euclid3) × Euclid3 ↦ q.1.1.1 - q.2) :=
        ((continuous_fst.comp continuous_fst).comp continuous_fst).sub continuous_snd
      have hv :
          Continuous (fun q : ((Euclid3 × ℝ) × Euclid3) × Euclid3 ↦ q.1.1.2 • q.1.2) :=
        ((continuous_snd.comp continuous_fst).comp continuous_fst).smul
          (continuous_snd.comp continuous_fst)
      have h1 : Measurable (fun q : ((Euclid3 × ℝ) × Euclid3) × Euclid3 ↦
          ((ψ ‖q.1.1.1 - q.2‖ * ((q.1.1.1 - q.2) j / ‖q.1.1.1 - q.2‖ ^ 3) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          ((hψ.continuous.comp hdiff.norm).measurable.mul
            (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp hdiff).measurable.div
              (hdiff.norm.pow 3).measurable))
      have h2 : Measurable (fun q : ((Euclid3 × ℝ) × Euclid3) × Euclid3 ↦
          Complex.exp (2 * Real.pi * Complex.I *
            ((⟪q.1.1.1 - q.2, q.1.1.2 • q.1.2⟫_ℝ / ‖q.1.1.1 - q.2‖ : ℝ) : ℂ))) :=
        Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
            ((hdiff.inner hv).measurable.div hdiff.norm.measurable)))
      exact ((h1.mul h2).mul (hdh_cd.continuous.comp continuous_snd).measurable).stronglyMeasurable
    exact hinner_m.integral_prod_right'.measurable.eNorm
  have hG₁_meas : Measurable G₁ :=
    measurable_const.mul
      (((hFη_cont.comp continuous_snd).measurable.eNorm.mul
        hOsc_meas).lintegral_prod_right'.lintegral_prod_right')
  have hG₂_meas : Measurable G₂ := by
    have hker_m : Measurable (fun p : Euclid3 × Euclid3 ↦
        ENNReal.ofReal (‖p.2‖ ^ (-2 : ℝ)) * ‖h (p.1 - p.2)‖ₑ) :=
      (ENNReal.measurable_ofReal.comp
        (continuous_snd.norm.measurable.pow_const (-2 : ℝ))).mul
        (hh.continuous.comp (continuous_fst.sub continuous_snd)).eNorm.measurable
    exact measurable_const.mul
      (hker_m.lintegral_prod_right' (ν := volume.restrict (ball 0 (4 * R₀))))
  have hfin_h : (∫⁻ x, ‖h x‖ₑ ^ q) ^ (1 / q) ≠ ⊤ := by
    have hmp := (hh.continuous.memLp_of_hasCompactSupport hhs
      (p := ENNReal.ofReal q) (μ := volume)).eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
      hh.continuous.aestronglyMeasurable, ENNReal.toReal_ofReal hq_pos.le] at hmp
    exact hmp.ne
  have hG₁_bound :
      (∫⁻ x, G₁ x ^ q) ^ (1 / q) ≤ K₁_e * (∫⁻ x, ‖h x‖ₑ ^ q) ^ (1 / q) := by
    have hfactor : (∫⁻ x, G₁ x ^ q) ^ (1 / q) = ENNReal.ofReal (4 * R₀ ^ 2) *
        (∫⁻ x, (∫⁻ ρ, (∫⁻ ξ, ‖𝓕 ηC ξ‖ₑ * ‖Osc x ρ ξ‖ₑ) ∂ν_ρ) ^ q) ^ (1 / q) := by
      simp only [G₁, ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le]
      rw [lintegral_const_mul' _ _
          (ENNReal.rpow_ne_top_of_nonneg hq_pos.le ENNReal.ofReal_ne_top),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]
    rw [hfactor]
    have hm1 : AEMeasurable (Function.uncurry fun x ρ ↦
        ∫⁻ ξ, ‖𝓕 ηC ξ‖ₑ * ‖Osc x ρ ξ‖ₑ) (volume.prod ν_ρ) :=
      ((hFη_cont.comp continuous_snd).measurable.eNorm.mul
        hOsc_meas).lintegral_prod_right'.aemeasurable
    have hmink1 := TauCeti.lintegral_Lp_lintegral_le (μ := volume) (ν := ν_ρ)
      (f := fun x ρ ↦ ∫⁻ ξ, ‖𝓕 ηC ξ‖ₑ * ‖Osc x ρ ξ‖ₑ) hm1 hq.le
    have hmink2 : ∀ ρ : ℝ,
        (∫⁻ x, (∫⁻ ξ, ‖𝓕 ηC ξ‖ₑ * ‖Osc x ρ ξ‖ₑ) ^ q) ^ (1 / q) ≤
          ∫⁻ ξ, (∫⁻ x, (‖𝓕 ηC ξ‖ₑ * ‖Osc x ρ ξ‖ₑ) ^ q) ^ (1 / q) := fun ρ ↦
      TauCeti.lintegral_Lp_lintegral_le (μ := volume) (ν := volume)
        (f := fun x ξ ↦ ‖𝓕 ηC ξ‖ₑ * ‖Osc x ρ ξ‖ₑ)
        (((hFη_cont.comp continuous_snd).measurable.eNorm).mul
          (hOsc_meas.comp
            ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))).aemeasurable
        hq.le
    have hslice : ∀ ρ ∈ Ioo (0 : ℝ) (2 * R₀), ∀ ξ : Euclid3,
        (∫⁻ x, (‖𝓕 ηC ξ‖ₑ * ‖Osc x ρ ξ‖ₑ) ^ q) ^ (1 / q) ≤
          (C_cz : ℝ≥0∞) * (‖𝓕 ηC ξ‖ₑ * ENNReal.ofReal ((1 + 2 * R₀ * ‖ξ‖) ^ 2)) *
            (∫⁻ x, ‖h x‖ₑ ^ q) ^ (1 / q) := by
      intro ρ hρ ξ
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le]
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq_pos.le eNorm_ne_top),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]
      have hosc_est := hC_cz j k (ρ • ξ) h hh hhs
      have hosc_meas_x : AEStronglyMeasurable (fun x : Euclid3 ↦ Osc x ρ ξ) volume := by
        have h1 : Measurable (fun q : Euclid3 × Euclid3 ↦
            bogovskiiOscKernel ψ j (ρ • ξ) (q.1 - q.2) * partialDerivComplex k h q.2) := by
          have hd : Continuous (fun q : Euclid3 × Euclid3 ↦ q.1 - q.2) :=
            continuous_fst.sub continuous_snd
          exact (((Complex.continuous_ofReal.measurable.comp
              ((hψ.continuous.comp hd.norm).measurable.mul
                (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp hd).measurable.div
                  (hd.norm.pow 3).measurable))).mul
            (Complex.continuous_exp.measurable.comp
              (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
                ((hd.inner continuous_const).measurable.div hd.norm.measurable))))).mul
            (hdh_cd.continuous.comp continuous_snd).measurable)
        exact h1.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hosc_meas_x,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hh.continuous.aestronglyMeasurable,
        ENNReal.toReal_ofReal hq_pos.le] at hosc_est
      have hv_bd : ENNReal.ofReal ((1 + ‖ρ • ξ‖) ^ 2) ≤
          ENNReal.ofReal ((1 + 2 * R₀ * ‖ξ‖) ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [norm_smul, Real.norm_of_nonneg hρ.1.le]
        have : 1 + ρ * ‖ξ‖ ≤ 1 + 2 * R₀ * ‖ξ‖ := by nlinarith [hρ.2, norm_nonneg ξ]
        exact pow_le_pow_left₀ (by nlinarith [hρ.1, norm_nonneg ξ]) this 2
      calc ‖𝓕 ηC ξ‖ₑ * (∫⁻ x, ‖Osc x ρ ξ‖ₑ ^ q) ^ (1 / q)
          ≤ ‖𝓕 ηC ξ‖ₑ * ((C_cz : ℝ≥0∞) * ENNReal.ofReal ((1 + ‖ρ • ξ‖) ^ 2) *
              (∫⁻ x, ‖h x‖ₑ ^ q) ^ (1 / q)) := by gcongr
        _ ≤ ‖𝓕 ηC ξ‖ₑ * ((C_cz : ℝ≥0∞) * ENNReal.ofReal ((1 + 2 * R₀ * ‖ξ‖) ^ 2) *
              (∫⁻ x, ‖h x‖ₑ ^ q) ^ (1 / q)) := by gcongr
        _ = (C_cz : ℝ≥0∞) * (‖𝓕 ηC ξ‖ₑ * ENNReal.ofReal ((1 + 2 * R₀ * ‖ξ‖) ^ 2)) *
              (∫⁻ x, ‖h x‖ₑ ^ q) ^ (1 / q) := by ring
    calc ENNReal.ofReal (4 * R₀ ^ 2) *
            (∫⁻ x, (∫⁻ ρ, (∫⁻ ξ, ‖𝓕 ηC ξ‖ₑ * ‖Osc x ρ ξ‖ₑ) ∂ν_ρ) ^ q) ^ (1 / q)
        ≤ ENNReal.ofReal (4 * R₀ ^ 2) *
            ∫⁻ ρ, (∫⁻ x, (∫⁻ ξ, ‖𝓕 ηC ξ‖ₑ * ‖Osc x ρ ξ‖ₑ) ^ q) ^ (1 / q) ∂ν_ρ := by gcongr
      _ ≤ ENNReal.ofReal (4 * R₀ ^ 2) *
            ∫⁻ ρ, (∫⁻ ξ, (∫⁻ x, (‖𝓕 ηC ξ‖ₑ * ‖Osc x ρ ξ‖ₑ) ^ q) ^ (1 / q)) ∂ν_ρ := by
          gcongr with ρ
          exact hmink2 ρ
      _ ≤ ENNReal.ofReal (4 * R₀ ^ 2) *
            ∫⁻ ρ, (∫⁻ ξ, (C_cz : ℝ≥0∞) *
              (‖𝓕 ηC ξ‖ₑ * ENNReal.ofReal ((1 + 2 * R₀ * ‖ξ‖) ^ 2)) *
              (∫⁻ x, ‖h x‖ₑ ^ q) ^ (1 / q)) ∂ν_ρ :=
          mul_le_mul' le_rfl (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo
            fun ρ hρ ↦ lintegral_mono fun ξ ↦ hslice ρ hρ ξ))
      _ = K₁_e * (∫⁻ x, ‖h x‖ₑ ^ q) ^ (1 / q) := by
          simp_rw [lintegral_mul_const' _ _ hfin_h, lintegral_const_mul' _ _ ENNReal.coe_ne_top]
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
          have h8 : ENNReal.ofReal (8 * R₀ ^ 3) =
              ENNReal.ofReal (4 * R₀ ^ 2) * ENNReal.ofReal (2 * R₀) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
          dsimp only [K₁_e]; rw [h8]; ring
  have hG₂_bound :
      (∫⁻ x, G₂ x ^ q) ^ (1 / q) ≤ K₂_e * (∫⁻ x, ‖h x‖ₑ ^ q) ^ (1 / q) := by
    let ν_B : Measure Euclid3 := volume.restrict (ball (0 : Euclid3) (4 * R₀))
    have hfactor : (∫⁻ x, G₂ x ^ q) ^ (1 / q) = ENNReal.ofReal (2 * R₀ * C₁) *
        (∫⁻ x, (∫⁻ z, ENNReal.ofReal (‖z‖ ^ (-2 : ℝ)) *
          ‖h (x - z)‖ₑ ∂ν_B) ^ q) ^ (1 / q) := by
      simp only [G₂, ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le]
      rw [lintegral_const_mul' _ _
          (ENNReal.rpow_ne_top_of_nonneg hq_pos.le ENNReal.ofReal_ne_top),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]
    rw [hfactor]
    have hmink := TauCeti.lintegral_Lp_lintegral_le (μ := volume) (ν := ν_B)
      (f := fun x z ↦ ENNReal.ofReal (‖z‖ ^ (-2 : ℝ)) * ‖h (x - z)‖ₑ)
      (((ENNReal.measurable_ofReal.comp (continuous_snd.norm.measurable.pow_const (-2 : ℝ))).mul
        (hh.continuous.comp (continuous_fst.sub continuous_snd)).eNorm.measurable).aemeasurable)
      hq.le
    calc ENNReal.ofReal (2 * R₀ * C₁) *
            (∫⁻ x, (∫⁻ z, ENNReal.ofReal (‖z‖ ^ (-2 : ℝ)) *
              ‖h (x - z)‖ₑ ∂ν_B) ^ q) ^ (1 / q)
        ≤ ENNReal.ofReal (2 * R₀ * C₁) *
            ∫⁻ z, (∫⁻ x, (ENNReal.ofReal (‖z‖ ^ (-2 : ℝ)) *
              ‖h (x - z)‖ₑ) ^ q) ^ (1 / q) ∂ν_B := by gcongr
      _ = K₂_e * (∫⁻ x, ‖h x‖ₑ ^ q) ^ (1 / q) := by
          have hslice : ∀ z : Euclid3,
              (∫⁻ x, (ENNReal.ofReal (‖z‖ ^ (-2 : ℝ)) * ‖h (x - z)‖ₑ) ^ q) ^ (1 / q) =
                ENNReal.ofReal (‖z‖ ^ (-2 : ℝ)) * (∫⁻ x, ‖h x‖ₑ ^ q) ^ (1 / q) := by
            intro z
            simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le]
            rw [lintegral_const_mul' _ _
                (ENNReal.rpow_ne_top_of_nonneg hq_pos.le ENNReal.ofReal_ne_top),
              ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one,
              lintegral_sub_right_eq_self (fun x ↦ ‖h x‖ₑ ^ q) z]
          simp_rw [hslice]
          rw [lintegral_mul_const' _ _ hfin_h]
          dsimp only [K₂_e, ν_B]; ring
  calc (∫⁻ x, ‖bogovskiiRawCoord η (partialDerivComplex k h) j x‖ₑ ^ q) ^ (1 / q)
      ≤ (∫⁻ x, (G₁ x + G₂ x) ^ q) ^ (1 / q) := by gcongr with x; exact hpt x
    _ ≤ (∫⁻ x, G₁ x ^ q) ^ (1 / q) + (∫⁻ x, G₂ x ^ q) ^ (1 / q) :=
        ENNReal.lintegral_Lp_add_le (μ := volume)
          hG₁_meas.aemeasurable hG₂_meas.aemeasurable hq.le
    _ ≤ K₁_e * (∫⁻ x, ‖h x‖ₑ ^ q) ^ (1 / q) +
          K₂_e * (∫⁻ x, ‖h x‖ₑ ^ q) ^ (1 / q) :=
        add_le_add hG₁_bound hG₂_bound
    _ = (K₁_e + K₂_e) * (∫⁻ x, ‖h x‖ₑ ^ q) ^ (1 / q) := by ring

/-- **Uniform $L^q(\mathbb{R}^3)$ gradient estimate for `bogovskiiRawCoord`**: for every $q > 1$
and $\eta \in C_c^\infty(B(0, R_0); \mathbb{R})$, there exists $C \ge 0$ such that for all
$h \in C_c^\infty(B(0, R_0); \mathbb{C})$ and $j, k \in \{0, 1, 2\}$,
$$\|\partial_k (\mathcal{B}_\eta h)_j\|_{L^q(\mathbb{R}^3)} \le C\,\|h\|_{L^q(\mathbb{R}^3)}.$$ -/
theorem exists_eLpNorm_partialDeriv_bogovskiiRawCoord_le {η : Euclid3 → ℝ}
    (hη : ContDiff ℝ ∞ η) {R₀ : ℝ} (hR₀ : 0 < R₀) (hηR : tsupport η ⊆ ball 0 R₀)
    {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ≥0, ∀ (j k : Fin 3) (h : Euclid3 → ℂ), ContDiff ℝ ∞ h →
      tsupport h ⊆ ball 0 R₀ →
      eLpNorm (partialDerivComplex k (bogovskiiRawCoord η h j)) (ENNReal.ofReal q) volume ≤
        C * eLpNorm h (ENNReal.ofReal q) volume := by
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_bogovskiiRawCoord_partialDeriv_le hη hR₀ hηR hq
  have hC₂ : ∀ k : Fin 3, ∃ C : ℝ≥0, ∀ (j : Fin 3) (h : Euclid3 → ℂ),
      Continuous h → tsupport h ⊆ ball 0 R₀ →
      eLpNorm (bogovskiiRawCoord (partialDerivReal k η) h j) (ENNReal.ofReal q) volume ≤
        C * eLpNorm h (ENNReal.ofReal q) volume := fun k ↦
    exists_eLpNorm_bogovskiiRawCoord_le (contDiff_partialDerivReal k hη).continuous hR₀
      ((tsupport_partialDerivReal_subset k η).trans hηR) hq.le
  choose C₂ hC₂ using hC₂
  refine ⟨C₁ + ∑ k : Fin 3, C₂ k, fun j k h hh hhR ↦ ?_⟩
  have hηs : HasCompactSupport η := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 R₀) ((subset_tsupport η).trans (hηR.trans ball_subset_closedBall))
  have hhs : HasCompactSupport h := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 R₀) ((subset_tsupport h).trans (hhR.trans ball_subset_closedBall))
  have hshift : partialDerivComplex k (bogovskiiRawCoord η h j) =
      bogovskiiRawCoord η (partialDerivComplex k h) j +
        bogovskiiRawCoord (partialDerivReal k η) h j :=
    funext fun x ↦ partialDerivComplex_bogovskiiRawCoord hη hηs hh hhs j k x
  have hp1 : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq.le
  rw [hshift]
  calc eLpNorm (bogovskiiRawCoord η (partialDerivComplex k h) j +
          bogovskiiRawCoord (partialDerivReal k η) h j) (ENNReal.ofReal q) volume
      ≤ eLpNorm (bogovskiiRawCoord η (partialDerivComplex k h) j) (ENNReal.ofReal q) volume +
          eLpNorm (bogovskiiRawCoord (partialDerivReal k η) h j) (ENNReal.ofReal q) volume :=
        eLpNorm_add_le hp1
    _ ≤ C₁ * eLpNorm h (ENNReal.ofReal q) volume +
          C₂ k * eLpNorm h (ENNReal.ofReal q) volume :=
        add_le_add (hC₁ j k h hh hhR) (hC₂ k j h hh.continuous hhR)
    _ ≤ (C₁ : ℝ≥0∞) * eLpNorm h (ENNReal.ofReal q) volume +
          (∑ l : Fin 3, (C₂ l : ℝ≥0∞)) * eLpNorm h (ENNReal.ofReal q) volume := by
        gcongr
        exact Finset.single_le_sum (f := fun l : Fin 3 ↦ (C₂ l : ℝ≥0∞))
          (fun _ _ ↦ by positivity) (Finset.mem_univ k)
    _ = ((C₁ + ∑ l : Fin 3, C₂ l : ℝ≥0) : ℝ≥0∞) *
          eLpNorm h (ENNReal.ofReal q) volume := by
        push_cast; ring

/-- **Uniform $L^q(\mathbb{R}^3)$ second-derivative estimate for `bogovskiiRawCoord`**: for every
$q > 1$ and $\eta \in C_c^\infty(B(0, R_0); \mathbb{R})$, there exists $C \ge 0$ such that for all
$h \in C_c^\infty(B(0, R_0); \mathbb{C})$ and $j, k, \ell \in \{0, 1, 2\}$,
$$\|\partial_\ell \partial_k (\mathcal{B}_\eta h)_j\|_{L^q(\mathbb{R}^3)} \le
  C\,(\|h\|_{L^q(\mathbb{R}^3)} + \|\partial_k h\|_{L^q(\mathbb{R}^3)}).$$ -/
theorem exists_eLpNorm_secondDeriv_bogovskiiRawCoord_le {η : Euclid3 → ℝ}
    (hη : ContDiff ℝ ∞ η) {R₀ : ℝ} (hR₀ : 0 < R₀) (hηR : tsupport η ⊆ ball 0 R₀)
    {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ≥0, ∀ (j k l : Fin 3) (h : Euclid3 → ℂ), ContDiff ℝ ∞ h →
      tsupport h ⊆ ball 0 R₀ →
      eLpNorm (partialDerivComplex l (partialDerivComplex k (bogovskiiRawCoord η h j)))
          (ENNReal.ofReal q) volume ≤
        C * (eLpNorm h (ENNReal.ofReal q) volume +
          eLpNorm (partialDerivComplex k h) (ENNReal.ofReal q) volume) := by
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_partialDeriv_bogovskiiRawCoord_le hη hR₀ hηR hq
  have hC₂ : ∀ k : Fin 3, ∃ C : ℝ≥0, ∀ (j l : Fin 3) (h : Euclid3 → ℂ),
      ContDiff ℝ ∞ h → tsupport h ⊆ ball 0 R₀ →
      eLpNorm (partialDerivComplex l (bogovskiiRawCoord (partialDerivReal k η) h j))
          (ENNReal.ofReal q) volume ≤
        C * eLpNorm h (ENNReal.ofReal q) volume := fun k ↦
    exists_eLpNorm_partialDeriv_bogovskiiRawCoord_le (contDiff_partialDerivReal k hη) hR₀
      ((tsupport_partialDerivReal_subset k η).trans hηR) hq
  choose C₂ hC₂ using hC₂
  refine ⟨C₁ + ∑ k : Fin 3, C₂ k, fun j k l h hh hhR ↦ ?_⟩
  have hηs : HasCompactSupport η := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 R₀) ((subset_tsupport η).trans (hηR.trans ball_subset_closedBall))
  have hhs : HasCompactSupport h := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 R₀) ((subset_tsupport h).trans (hhR.trans ball_subset_closedBall))
  have hdh_cd : ContDiff ℝ ∞ (partialDerivComplex k h) := contDiff_partialDerivComplex k hh
  have hdh_cs : HasCompactSupport (partialDerivComplex k h) :=
    hasCompactSupport_partialDerivComplex hhs k
  have hdhR : tsupport (partialDerivComplex k h) ⊆ ball 0 R₀ :=
    (tsupport_partialDerivComplex_subset k h).trans hhR
  have hdη_cd : ContDiff ℝ ∞ (partialDerivReal k η) := contDiff_partialDerivReal k hη
  have hdη_cs : HasCompactSupport (partialDerivReal k η) :=
    hasCompactSupport_partialDerivReal k hηs
  have hshift : partialDerivComplex k (bogovskiiRawCoord η h j) =
      bogovskiiRawCoord η (partialDerivComplex k h) j +
        bogovskiiRawCoord (partialDerivReal k η) h j :=
    funext fun x ↦ partialDerivComplex_bogovskiiRawCoord hη hηs hh hhs j k x
  have hdiff : partialDerivComplex l (partialDerivComplex k (bogovskiiRawCoord η h j)) =
      partialDerivComplex l (bogovskiiRawCoord η (partialDerivComplex k h) j) +
        partialDerivComplex l (bogovskiiRawCoord (partialDerivReal k η) h j) := by
    ext x
    rw [hshift, Pi.add_apply, partialDerivComplex_apply, partialDerivComplex_apply,
      partialDerivComplex_apply]
    have h1 := ((contDiff_bogovskiiRawCoord hη hηs hdh_cd hdh_cs j).differentiable
      (by simp) x).hasFDerivAt
    have h2 := ((contDiff_bogovskiiRawCoord hdη_cd hdη_cs hh hhs j).differentiable
      (by simp) x).hasFDerivAt
    rw [(h1.add h2).fderiv]; simp
  rw [hdiff]
  calc eLpNorm (partialDerivComplex l (bogovskiiRawCoord η (partialDerivComplex k h) j) +
          partialDerivComplex l (bogovskiiRawCoord (partialDerivReal k η) h j))
          (ENNReal.ofReal q) volume
      ≤ eLpNorm (partialDerivComplex l (bogovskiiRawCoord η (partialDerivComplex k h) j))
          (ENNReal.ofReal q) volume +
        eLpNorm (partialDerivComplex l (bogovskiiRawCoord (partialDerivReal k η) h j))
          (ENNReal.ofReal q) volume :=
        eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hq.le)
    _ ≤ C₁ * eLpNorm (partialDerivComplex k h) (ENNReal.ofReal q) volume +
          C₂ k * eLpNorm h (ENNReal.ofReal q) volume :=
        add_le_add (hC₁ j l _ hdh_cd hdhR) (hC₂ k j l h hh hhR)
    _ ≤ ((C₁ + ∑ m : Fin 3, C₂ m : ℝ≥0) : ℝ≥0∞) *
          (eLpNorm h (ENNReal.ofReal q) volume +
            eLpNorm (partialDerivComplex k h) (ENNReal.ofReal q) volume) := by
        have hle : (C₂ k : ℝ≥0∞) ≤ ∑ m : Fin 3, (C₂ m : ℝ≥0∞) :=
          Finset.single_le_sum (f := fun m : Fin 3 ↦ (C₂ m : ℝ≥0∞))
            (fun _ _ ↦ by positivity) (Finset.mem_univ k)
        push_cast
        have h1 : (C₁ : ℝ≥0∞) *
            eLpNorm (partialDerivComplex k h) (ENNReal.ofReal q) volume ≤
            ((C₁ : ℝ≥0∞) + ∑ m : Fin 3, (C₂ m : ℝ≥0∞)) *
              eLpNorm (partialDerivComplex k h) (ENNReal.ofReal q) volume := by
          gcongr; exact le_self_add
        have h2 : (C₂ k : ℝ≥0∞) * eLpNorm h (ENNReal.ofReal q) volume ≤
            ((C₁ : ℝ≥0∞) + ∑ m : Fin 3, (C₂ m : ℝ≥0∞)) *
              eLpNorm h (ENNReal.ofReal q) volume := by
          gcongr; exact hle.trans le_add_self
        calc _ ≤ _ := add_le_add h1 h2
          _ = _ := by ring

end TauCeti.PDE
