/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.MonotoneComparison.ApproxEnergy
import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedLimitData
import PaperLib.MeasureTheory.Function.VitaliConvergence

/-!
# Strong `L^p(Ω)` Truncation-Gradient Convergence for Approximations

This module establishes the strong $L^p(\Omega)$ convergence of truncated gradients
$\nabla T_k(v_{\varphi(n)}) \to \nabla T_k(v)$ for nonnegative $W_0^{1,p}(\Omega)$ approximating
weak solutions of $-\Delta_p v_n = \mu_{0,n} + s_n\,\mathrm{d}x$ on a bounded open set
$\Omega \subseteq \mathbb{R}^N$:

1. `ApproxCtx`: internal bundle of approximation data, weak equations, energy bounds, and limit
   decompositions.
2. `eventually_rampPos_energy_le_approx` and `eventually_away_energy_le_approx`: large-truncation
   tail energy and away-from-singular-support localized truncation energy estimates.
3. `TauCeti.PDE.tendsto_gradTrunc_Lp_approx`: strong $L^p(\Omega)$ convergence of
   `gradTrunc k` along the `GradConvLimit` subsequence.

## Main declarations

* `TauCeti.PDE.tendsto_gradTrunc_Lp_approx`: strong $L^p(\Omega)$ convergence of truncated
  gradients along the `GradConvLimit` subsequence for nonnegative $W_0^{1,p}(\Omega)$
  approximating solutions.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

open PaperLib.Analysis.NonlinearPotentialPDE PaperLib.MeasureTheory

section ApproxGradConv

variable {N : ℕ}

private lemma integrable_norm_rpow_of_memLp {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {r : ℝ} (hr : 0 < r) {v : α → E}
    (hv : MemLp v (ENNReal.ofReal r) μ) : Integrable (fun x ↦ ‖v x‖ ^ r) μ := by
  simpa [ENNReal.toReal_ofReal hr.le] using
    hv.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top

private lemma conj_conj_eq {p : ℝ} (hp1 : 1 < p) : (p / (p - 1)) / (p / (p - 1) - 1) = p := by
  have : p - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne'; field_simp; ring

private lemma integrable_mul_of_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a f : α → ℝ} {B : ℝ} (hB : 0 ≤ B) (ha : AEStronglyMeasurable a μ)
    (hb : ∀ x, |a x| ≤ B) (hf : Integrable f μ) : Integrable (fun x ↦ a x * f x) μ :=
  (hf.norm.const_mul B).mono' (ha.mul hf.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hb x) le_rfl (abs_nonneg _) hB)

private lemma mul_div_le_of_add_one {a c ε : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hε : 0 ≤ ε) :
    a * (ε / (c * (a + 1))) ≤ ε / c := by
  rw [show a * (ε / (c * (a + 1))) = ε * (a / (c * (a + 1))) by ring,
    show ε / c = ε * (1 / c) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hε
  rw [div_le_div_iff₀ (by positivity) hc]; nlinarith

private lemma memLp_smul_of_bound {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {r : ℝ≥0∞} {a : α → ℝ} {v : α → E} {B : ℝ} (hB : 0 ≤ B)
    (ha : AEStronglyMeasurable a μ) (hv : MemLp v r μ) (hb : ∀ᵐ x ∂μ, |a x| ≤ B) :
    MemLp (fun x ↦ a x • v x) r μ :=
  (hv.const_smul B).mono (ha.smul hv.aestronglyMeasurable) (hb.mono fun _ hx ↦ by
    change ‖a _ • v _‖ ≤ ‖B • v _‖
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hB]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))

private lemma eLpNorm_smul_toReal_le {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {r : ℝ≥0∞} {a : α → ℝ} {v : α → E} {B : ℝ} (hB : 0 ≤ B)
    (hav : AEStronglyMeasurable (fun x ↦ a x • v x) μ) (hv : MemLp v r μ)
    (hb : ∀ x, |a x| ≤ B) :
    (eLpNorm (fun x ↦ a x • v x) r μ).toReal ≤ B * (eLpNorm v r μ).toReal := by
  have hle : eLpNorm (fun x ↦ a x • v x) r μ ≤ ENNReal.ofReal B * eLpNorm v r μ := by
    conv_rhs => rw [← Real.norm_of_nonneg hB, ofReal_norm, ← eLpNorm_const_smul]
    exact eLpNorm_mono hav fun x ↦ by
      change ‖a x • v x‖ ≤ ‖B • v x‖
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hB]
      exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv.eLpNorm_ne_top) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB] at htr

private lemma eLpNorm_le_of_integral_rpow {r C : ℝ} (hr : 0 < r)
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {v : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hv : MemLp v (ENNReal.ofReal r) (volume.restrict Ω))
    (hen : ∫ x in Ω, ‖v x‖ ^ r ∂volume ≤ C) :
    (eLpNorm v (ENNReal.ofReal r) (volume.restrict Ω)).toReal ≤ C ^ (1 / r) := by
  have hpow := Real.rpow_le_rpow (by positivity)
    (eLpNorm_toReal_rpow_eq_integral hr hv ▸ hen) (by positivity : 0 ≤ 1 / r)
  rwa [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hr.ne', Real.rpow_one] at hpow

private lemma tendsto_rpow_div_self {p C D : ℝ} (hp1 : 1 < p) (hD : 0 ≤ D) :
    Tendsto (fun M : ℝ ↦ C * (M * D) ^ (1 / p) / M) atTop (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have heq : ∀ᶠ M : ℝ in atTop, C * (M * D) ^ (1 / p) / M =
      (C * D ^ (1 / p)) * M ^ (-(1 - 1 / p)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    rw [Real.mul_rpow hM.le hD, Real.rpow_neg hM.le, Real.rpow_sub hM, Real.rpow_one]; field_simp
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  have hexp : 0 < 1 - 1 / p := by have := (div_lt_one hp0).mpr hp1; linarith
  simpa using (tendsto_rpow_neg_atTop hexp).const_mul (C * D ^ (1 / p))

/-! ### 1. Shared Context and Localized Ramp-Tail Estimates -/

private structure ApproxCtx {N : ℕ} (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (ν ν₀ μs : Measure (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) where
  hp1 : 1 < p
  hpN : p ≤ (N : ℝ)
  hΩ : IsOpen Ω
  hΩb : Bornology.IsBounded Ω
  μ₀Seq : ℕ → Measure (EuclideanSpace ℝ (Fin N))
  fSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ
  sSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ
  gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)
  w : ℕ → EuclideanSpace ℝ (Fin N) → ℝ
  hw_m : ∀ n, Measurable (w n)
  hw_nn : ∀ n x, 0 ≤ w n x
  hμ₀_fin : ∀ n, IsFiniteMeasure ((μ₀Seq n).restrict Ω)
  hμ₀_diff : ∀ n, IsPCapDiffuseOn p Ω (μ₀Seq n)
  hμ₀_rep : ∀ n, HasDivergenceRepOn p Ω (μ₀Seq n) (fSeq n) (gSeq n)
  hs_nn : ∀ n x, 0 ≤ sSeq n x
  hs_int : ∀ n, IntegrableOn (sSeq n) Ω volume
  huSeq : ∀ n, IsSignedRenormalizedPLaplaceSol p Ω (μ₀Seq n + densityMeasure Ω (sSeq n)) 0 0 0
    (fSeq n + sSeq n) (gSeq n) (fun x ↦ (w n x : EReal))
  hv_eq : ∀ n, ∀ (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
    HasWeakDirichletGrad p Ω φ gradPhi → (∃ M : ℝ, ∀ x, |φ x| ≤ M) →
    ∫ x in Ω, ⟪pLaplaceVec p (renormGradU (huSeq n) x), gradPhi x⟫_ℝ ∂volume =
      (∫ x in Ω, φ x ∂(μ₀Seq n)) + ∫ x in Ω, sSeq n x * φ x ∂volume
  M_data : ℝ
  hM_nn : 0 ≤ M_data
  hEn : ∀ n {m : ℝ}, 0 < m →
    ∫ x in Ω, ‖renormGradTrunc (huSeq n) m x‖ ^ p ∂volume ≤ m * (3 * M_data)
  hdLim : IsCapacityDecomp p Ω ν ν₀ μs f g
  hf_weak : ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ, Measurable ψ → (∃ M : ℝ, ∀ x, |ψ x| ≤ M) →
    Tendsto (fun n ↦ ∫ x in Ω, fSeq n x * ψ x ∂volume) atTop
      (𝓝 (∫ x in Ω, f x * ψ x ∂volume))
  hg_conv : Tendsto (fun n ↦ eLpNorm (fun x ↦ gSeq n x - g x)
    (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)) atTop (𝓝 0)
  hs_narrow : TendstoNarrowOn Ω atTop
    (fun n ↦ (volume.withDensity (fun x ↦ ENNReal.ofReal (sSeq n x))).restrict Ω) μs

private lemma ApproxCtx.eq_fg_s {p : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {ν ν₀ μs : Measure (EuclideanSpace ℝ (Fin N))} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (C : ApproxCtx p Ω ν ν₀ μs f g) (n : ℕ) {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hφ : HasWeakDirichletGrad p Ω φ gradPhi) {M : ℝ} (hM : 0 ≤ M) (hφ_b : ∀ x, |φ x| ≤ M) :
    ∫ x in Ω, ⟪pLaplaceVec p (renormGradU (C.huSeq n) x), gradPhi x⟫_ℝ ∂volume =
      (∫ x in Ω, C.fSeq n x * φ x ∂volume) +
      (∫ x in Ω, ⟪gradPhi x, C.gSeq n x⟫_ℝ ∂volume) +
      ∫ x in Ω, C.sSeq n x * φ x ∂volume := by
  rw [C.hv_eq n φ gradPhi hφ ⟨M, hφ_b⟩,
    pairing_of_hasDivergenceRepOn C.hp1 (C.hμ₀_fin n) (C.hμ₀_diff n) (C.hμ₀_rep n) hφ hM hφ_b]

private lemma ApproxCtx.rampPos_test_eq {p : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {ν ν₀ μs : Measure (EuclideanSpace ℝ (Fin N))} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (C : ApproxCtx p Ω ν ν₀ μs f g) (n : ℕ) {M : ℝ} (hM : 0 < M)
    {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη_cd : ContDiff ℝ 1 η) {Bη Gη : ℝ}
    (hBη : 0 ≤ Bη) (hGη : 0 ≤ Gη) (hη_b : ∀ x, |η x| ≤ Bη) (hη_g : ∀ x, ‖gradient η x‖ ≤ Gη) :
    (∫ x in Ω, deriv (rampPos M) (symmTruncEReal (2 * M) ((C.w n x : ℝ) : EReal)) * η x *
        ‖renormGradTrunc (C.huSeq n) (2 * M) x‖ ^ p ∂volume) +
      (∫ x in Ω, rampPos M (symmTruncEReal (2 * M) ((C.w n x : ℝ) : EReal)) *
        ⟪pLaplaceVec p (renormGradU (C.huSeq n) x), gradient η x⟫_ℝ ∂volume) =
    (∫ x in Ω, C.fSeq n x * (rampPos M (symmTruncEReal (2 * M) ((C.w n x : ℝ) : EReal)) * η x)
        ∂volume) +
      (∫ x in Ω, ⟪(deriv (rampPos M) (symmTruncEReal (2 * M) ((C.w n x : ℝ) : EReal)) * η x) •
          renormGradTrunc (C.huSeq n) (2 * M) x +
          rampPos M (symmTruncEReal (2 * M) ((C.w n x : ℝ) : EReal)) • gradient η x,
        C.gSeq n x⟫_ℝ ∂volume) +
      ∫ x in Ω, C.sSeq n x * (rampPos M (symmTruncEReal (2 * M) ((C.w n x : ℝ) : EReal)) * η x)
        ∂volume := by
  have hp0 : 0 < p := zero_lt_one.trans C.hp1; have h2M : 0 < 2 * M := by linarith
  have hrp := rampPos_props hM; obtain ⟨Cst, hCst_pos, hCst_b⟩ := exists_deriv_rampPos_bound
  have htr_hw := hasWeakDirichletGrad_renormGradTrunc (C.huSeq n) h2M
  have hr_hw := htr_hw.comp_contDiff_zero C.hp1 C.hΩ hrp.1 (hrp.2.2.1 0 hM.le)
    (by positivity : 0 ≤ Cst / M)
    fun t ↦ by rw [abs_of_nonneg (hCst_b hM t).1]; exact (hCst_b hM t).2.1
  let φ : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun x ↦ rampPos M (symmTruncEReal (2 * M) ((C.w n x : ℝ) : EReal)) * η x
  let gφ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := Ω.indicator fun x ↦
    (deriv (rampPos M) (symmTruncEReal (2 * M) ((C.w n x : ℝ) : EReal)) * η x) •
      renormGradTrunc (C.huSeq n) (2 * M) x +
    rampPos M (symmTruncEReal (2 * M) ((C.w n x : ℝ) : EReal)) • gradient η x
  have hφ_hw : HasWeakDirichletGrad p Ω φ gφ :=
    (hr_hw.mul_contDiff_bounded C.hp1 C.hΩ hη_cd hBη hGη hη_b hη_g).congr_grad C.hp1 C.hΩ (by
      filter_upwards [ae_restrict_mem C.hΩ.measurableSet] with x hxΩ
      simp only [indicator_of_mem hxΩ, smul_smul, mul_comm (η x)])
  have heq := C.eq_fg_s n hφ_hw hBη fun x ↦ by
    dsimp only [φ]; rw [abs_mul, abs_of_nonneg (hrp.2.1 _).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hrp.2.1 _).2).trans (hη_b x)
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using C.hΩb.measure_lt_top⟩
  have hgt_lp := (hasWeakDirichletGrad_iff.mp htr_hw).2.2.1
  have hNfrac : 1 < (N : ℝ) / ((N : ℝ) - 1) :=
    (one_lt_div (sub_pos.mpr (C.hp1.trans_le C.hpN))).mpr (by linarith [C.hp1.trans_le C.hpN])
  have hJm_int : Integrable (fun x ↦ pLaplaceVec p (renormGradU (C.huSeq n) x))
      (volume.restrict Ω) :=
    memLp_one_iff_integrable.mp (by
      simpa using (memLp_pLaplaceVec_renormGradU (C.huSeq n)
        (by linarith : 1 < (1 + (N : ℝ) / ((N : ℝ) - 1)) / 2)
        (by linarith)).mono_exponent (ENNReal.one_le_ofReal.mpr (by linarith)))
  have hTr_m := (continuous_symmTruncEReal h2M.le).measurable.comp
    ((EReal.continuous_coe_iff.mpr continuous_id).measurable.comp (C.hw_m n))
  have hi1 : Integrable (fun x ↦
      deriv (rampPos M) (symmTruncEReal (2 * M) ((C.w n x : ℝ) : EReal)) * η x *
        ‖renormGradTrunc (C.huSeq n) (2 * M) x‖ ^ p) (volume.restrict Ω) :=
    integrable_mul_of_bound (by positivity : 0 ≤ (Cst / M) * Bη)
      (((hrp.1.continuous_deriv le_rfl).measurable.comp hTr_m).aestronglyMeasurable.mul
        hη_cd.continuous.aestronglyMeasurable)
      (fun x ↦ by
        rw [abs_mul, abs_of_nonneg (hCst_b hM _).1]
        exact mul_le_mul (hCst_b hM _).2.1 (hη_b x) (abs_nonneg _) (by positivity))
      (integrable_norm_rpow_of_memLp hp0 hgt_lp)
  have hi2 : Integrable (fun x ↦
      rampPos M (symmTruncEReal (2 * M) ((C.w n x : ℝ) : EReal)) *
        ⟪pLaplaceVec p (renormGradU (C.huSeq n) x), gradient η x⟫_ℝ) (volume.restrict Ω) :=
    integrable_mul_of_bound zero_le_one
      (hrp.1.continuous.measurable.comp hTr_m).aestronglyMeasurable
      (fun _ ↦ by rw [abs_of_nonneg (hrp.2.1 _).1]; exact (hrp.2.1 _).2)
      ((hJm_int.norm.const_mul Gη).mono'
        (hJm_int.aestronglyMeasurable.inner
          (hη_cd.continuous_gradient one_ne_zero).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans
            (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hη_g x) (norm_nonneg _))))
  have hLHS : ∫ x in Ω, ⟪pLaplaceVec p (renormGradU (C.huSeq n) x), gφ x⟫_ℝ ∂volume =
      (∫ x in Ω, deriv (rampPos M) (symmTruncEReal (2 * M) ((C.w n x : ℝ) : EReal)) * η x *
        ‖renormGradTrunc (C.huSeq n) (2 * M) x‖ ^ p ∂volume) +
      ∫ x in Ω, rampPos M (symmTruncEReal (2 * M) ((C.w n x : ℝ) : EReal)) *
        ⟪pLaplaceVec p (renormGradU (C.huSeq n) x), gradient η x⟫_ℝ ∂volume := by
    rw [← integral_add hi1 hi2]
    refine integral_congr_ae ?_
    filter_upwards [gradTrunc_ae_strict (C.huSeq n) C.hp1 C.hΩ C.hΩb h2M,
      ae_restrict_mem C.hΩ.measurableSet] with x hgt hxΩ
    simp only [gφ, indicator_of_mem hxΩ, inner_add_right, inner_smul_right]; congr 1
    by_cases h2 :
        ((-(2 * M) : ℝ) : EReal) < (C.w n x : EReal) ∧ (C.w n x : EReal) < ((2 * M : ℝ) : EReal)
    · rw [show renormGradTrunc (C.huSeq n) (2 * M) x = renormGradU (C.huSeq n) x by
        simp only [hgt, h2, and_self, ↓reduceIte], inner_pLaplaceVec_self C.hp1]
    · rw [show renormGradTrunc (C.huSeq n) (2 * M) x = 0 by simp only [hgt, h2, ↓reduceIte],
        inner_zero_right, mul_zero, norm_zero, Real.zero_rpow hp0.ne', mul_zero]
  have hRHS : ∫ x in Ω, ⟪gφ x, C.gSeq n x⟫_ℝ ∂volume =
      ∫ x in Ω, ⟪(deriv (rampPos M) (symmTruncEReal (2 * M) ((C.w n x : ℝ) : EReal)) * η x) •
          renormGradTrunc (C.huSeq n) (2 * M) x +
          rampPos M (symmTruncEReal (2 * M) ((C.w n x : ℝ) : EReal)) • gradient η x,
        C.gSeq n x⟫_ℝ ∂volume :=
    setIntegral_congr_fun C.hΩ.measurableSet fun x hxΩ ↦ by simp only [gφ, indicator_of_mem hxΩ]
  linarith

private lemma eventually_rampPos_energy_le_approx {p : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {ν ν₀ μs : Measure (EuclideanSpace ℝ (Fin N))} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (C : ApproxCtx p Ω ν ν₀ μs f g)
    (L : GradConvLimit p Ω (fun n ↦ C.μ₀Seq n + densityMeasure Ω (C.sSeq n)) (fun _ ↦ 0)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun n ↦ C.fSeq n + C.sSeq n) C.gSeq (fun n x ↦ (C.w n x : EReal))
      C.huSeq C.M_data)
    {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη_cd : ContDiff ℝ 1 η)
    {Gη : ℝ} (hGη : 0 ≤ Gη) (hη_rng : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hη_g : ∀ x, ‖gradient η x‖ ≤ Gη)
    {δ : ℝ} (hδ : 0 < δ) (hη_μs : ∫ x in Ω, η x ∂μs < δ) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M → ∀ᶠ n in atTop,
      ∫ x in Ω, deriv (rampPos M) (symmTruncEReal (2 * M) ((C.w (L.φ n) x : ℝ) : EReal)) * η x *
        ‖renormGradTrunc (C.huSeq (L.φ n)) (2 * M) x‖ ^ p ∂volume ≤ 2 * δ := by
  have hp0 : 0 < p := zero_lt_one.trans C.hp1; set q := p / (p - 1)
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using C.hΩb.measure_lt_top⟩
  rcases isSignedCapacityDecomp_iff.mp (C.hdLim.toSigned hp0) with
    ⟨_, _, _, _, _, _, _, _, _, hf_int, hg_lp, _⟩
  have hη_b : ∀ x, |η x| ≤ 1 := fun x ↦ by rw [abs_of_nonneg (hη_rng x).1]; exact (hη_rng x).2
  have hNfrac : 1 < (N : ℝ) / ((N : ℝ) - 1) :=
    (one_lt_div (sub_pos.mpr (C.hp1.trans_le C.hpN))).mpr (by linarith [C.hp1.trans_le C.hpN])
  have hJ_int : Integrable (fun x ↦ pLaplaceVec p (L.gradULim x)) (volume.restrict Ω) :=
    memLp_one_iff_integrable.mp (by simpa using L.memLp_fluxLim le_rfl hNfrac)
  have hJ_L1 : Tendsto (fun n ↦ eLpNorm
      (fun x ↦ pLaplaceVec p (renormGradU (C.huSeq (L.φ n)) x) - pLaplaceVec p (L.gradULim x))
      1 (volume.restrict Ω)) atTop (𝓝 0) := by simpa using L.tendsto_flux_Lr le_rfl hNfrac
  have hgη_lp : MemLp (gradient η) (ENNReal.ofReal p) (volume.restrict Ω) :=
    MemLp.of_bound (hη_cd.continuous_gradient one_ne_zero).aestronglyMeasurable Gη
      (Eventually.of_forall hη_g)
  have hgη_g_int := integrable_inner_of_memLp C.hp1 hgη_lp hg_lp
  obtain ⟨Cst, hCst_pos, hCst_b⟩ := exists_deriv_rampPos_bound
  set Gb := (eLpNorm g (ENNReal.ofReal q) (volume.restrict Ω)).toReal + 1
  have hrp_M_zero : ∀ᵐ x ∂(volume.restrict Ω),
      Tendsto (fun M : ℝ ↦ rampPos M (symmTruncEReal (2 * M) (L.uLim x))) atTop (𝓝 0) := by
    filter_upwards [L.ae_finite_uLim] with x ⟨hb, ht⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioi_mem_atTop (max |(L.uLim x).toReal| 1)] with M (hM : _ < M)
    have hM0 : 0 < M :=
      (zero_lt_one.trans_le (le_max_right |(L.uLim x).toReal| 1)).trans hM
    have hab : |(L.uLim x).toReal| < M := lt_of_le_of_lt (le_max_left _ _) hM
    have htr : symmTruncEReal (2 * M) (L.uLim x) = (L.uLim x).toReal := by
      calc symmTruncEReal (2 * M) (L.uLim x)
          = symmTruncEReal (2 * M) ((L.uLim x).toReal : EReal) := by
            rw [EReal.coe_toReal ht hb]
        _ = symmTrunc (2 * M) (L.uLim x).toReal := symmTruncEReal_coe _ _
        _ = (L.uLim x).toReal := by
            rw [symmTrunc_def, min_eq_right (by linarith [(abs_lt.mp hab).2]),
              max_eq_right (by linarith [(abs_lt.mp hab).1])]
    rw [htr, (rampPos_props hM0).2.2.1 _ (by linarith [(abs_lt.mp hab).2])]
  have hlim_M_dom : ∀ (H : EuclideanSpace ℝ (Fin N) → ℝ), Integrable H (volume.restrict Ω) →
      Tendsto (fun M : ℝ ↦ ∫ x in Ω, rampPos M (symmTruncEReal (2 * M) (L.uLim x)) * H x ∂volume)
        atTop (𝓝 0) := fun H hH ↦ by
    rw [show (0 : ℝ) = ∫ x in Ω, (0 : ℝ) ∂volume by simp]
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖H x‖)
      (eventually_gt_atTop (0 : ℝ) |>.mono fun M hM ↦
        (((rampPos_props hM).1.continuous.comp
          (continuous_symmTruncEReal (by positivity))).measurable.comp
          L.meas_uLim).aestronglyMeasurable.mul hH.aestronglyMeasurable)
      (eventually_gt_atTop (0 : ℝ) |>.mono fun M hM ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((rampPos_props hM).2.1 _).1]
        exact mul_le_of_le_one_left (abs_nonneg _) ((rampPos_props hM).2.1 _).2) hH.norm
      (hrp_M_zero.mono fun x hx ↦ by simpa using hx.mul_const (H x))
  have hlim_fM := hlim_M_dom (fun x ↦ f x * η x)
    ((integrable_mul_of_bound zero_le_one hη_cd.continuous.aestronglyMeasurable hη_b hf_int).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ _))
  have hlim_gM := hlim_M_dom (fun x ↦ ⟪gradient η x, g x⟫_ℝ) hgη_g_int
  have hlim_JM := hlim_M_dom (fun x ↦ ⟪pLaplaceVec p (L.gradULim x), gradient η x⟫_ℝ)
    ((hJ_int.norm.const_mul Gη).mono'
      (hJ_int.aestronglyMeasurable.inner
        (hη_cd.continuous_gradient one_ne_zero).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hη_g x) (norm_nonneg _))))
  have hlim_dM : Tendsto (fun M : ℝ ↦ (Cst / M) * (2 * M * (3 * C.M_data)) ^ (1 / p) * Gb)
      atTop (𝓝 0) :=
    (tendsto_rpow_div_self (C := Cst * Gb) (D := 2 * (3 * C.M_data)) C.hp1
      (mul_nonneg zero_le_two (mul_nonneg (by norm_num) C.hM_nn))).congr
      fun M ↦ by rw [show M * (2 * (3 * C.M_data)) = 2 * M * (3 * C.M_data) by ring]; ring
  have hlim_fM' : Tendsto (fun M : ℝ ↦ |∫ x in Ω, rampPos M (symmTruncEReal (2 * M) (L.uLim x)) *
      (f x * η x) ∂volume|) atTop (𝓝 0) := by simpa only [abs_zero] using hlim_fM.abs
  have hlim_gM' : Tendsto (fun M : ℝ ↦ |∫ x in Ω, rampPos M (symmTruncEReal (2 * M) (L.uLim x)) *
      ⟪gradient η x, g x⟫_ℝ ∂volume|) atTop (𝓝 0) := by simpa only [abs_zero] using hlim_gM.abs
  have hlim_JM' : Tendsto (fun M : ℝ ↦ |∫ x in Ω, rampPos M (symmTruncEReal (2 * M) (L.uLim x)) *
      ⟪pLaplaceVec p (L.gradULim x), gradient η x⟫_ℝ ∂volume|) atTop (𝓝 0) := by
    simpa only [abs_zero] using hlim_JM.abs
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp ((((hlim_fM'.eventually (Iio_mem_nhds (by positivity :
      (0 : ℝ) < δ / 8))).and (hlim_gM'.eventually (Iio_mem_nhds (by positivity :
      (0 : ℝ) < δ / 8)))).and (hlim_JM'.eventually (Iio_mem_nhds (by positivity :
      (0 : ℝ) < δ / 8)))).and (hlim_dM.eventually (Iio_mem_nhds (by positivity :
      (0 : ℝ) < δ / 8))))
  refine ⟨max M₁ 1, by positivity, fun M hM ↦ ?_⟩
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one ((le_max_right M₁ 1).trans hM)
  have h2M : 0 < 2 * M := by linarith
  rcases hM₁ M ((le_max_left M₁ 1).trans hM) with ⟨⟨⟨hfM, hgM⟩, hJM⟩, hdM⟩
  have hrp := rampPos_props hM0
  let aSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun n x ↦ rampPos M (symmTruncEReal (2 * M) ((C.w (L.φ n) x : ℝ) : EReal))
  let aLim : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ rampPos M (symmTruncEReal (2 * M) (L.uLim x))
  have ha_ae : ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun n ↦ aSeq n x) atTop (𝓝 (aLim x)) :=
    L.ae_tendsto_uLim.mono fun x hx ↦
      ((hrp.1.continuous.comp (continuous_symmTruncEReal h2M.le)).continuousAt.tendsto).comp hx
  have ha_m : ∀ n, Measurable (aSeq n) := fun n ↦
    (hrp.1.continuous.comp (continuous_symmTruncEReal h2M.le)).measurable.comp
      ((EReal.continuous_coe_iff.mpr continuous_id).measurable.comp (C.hw_m (L.φ n)))
  have hlim_f : Tendsto (fun n ↦ ∫ x in Ω, C.fSeq (L.φ n) x * (aSeq n x * η x) ∂volume) atTop
      (𝓝 (∫ x in Ω, f x * (aLim x * η x) ∂volume)) :=
    tendsto_integral_mul_of_weakL1_ae
      (fun n ↦ (hasDivergenceRepOn_iff.mp (C.hμ₀_rep (L.φ n))).1) hf_int
      (fun ψ hψm hψb ↦ (C.hf_weak ψ hψm hψb).comp L.strictMono_φ.tendsto_atTop)
      (fun n ↦ (ha_m n).aestronglyMeasurable.mul hη_cd.continuous.aestronglyMeasurable)
      ((((hrp.1.continuous.comp (continuous_symmTruncEReal h2M.le)).measurable.comp
        L.meas_uLim).aestronglyMeasurable).mul hη_cd.continuous.aestronglyMeasurable) zero_le_one
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [abs_mul, abs_of_nonneg (hrp.2.1 _).1, abs_of_nonneg (hη_rng x).1]
        exact (mul_le_of_le_one_left (hη_rng x).1 (hrp.2.1 _).2).trans (hη_rng x).2)
      (Eventually.of_forall fun x ↦ by
        rw [abs_mul, abs_of_nonneg (hrp.2.1 _).1, abs_of_nonneg (hη_rng x).1]
        exact (mul_le_of_le_one_left (hη_rng x).1 (hrp.2.1 _).2).trans (hη_rng x).2)
      (ha_ae.mono fun _ hx ↦ hx.mul_const _)
  have hlim_J : Tendsto (fun n ↦ ∫ x in Ω, aSeq n x *
        ⟪pLaplaceVec p (renormGradU (C.huSeq (L.φ n)) x), gradient η x⟫_ℝ ∂volume) atTop
      (𝓝 (∫ x in Ω, aLim x * ⟪pLaplaceVec p (L.gradULim x), gradient η x⟫_ℝ ∂volume)) :=
    tendsto_integral_mul_inner_of_L1 zero_le_one hJ_int hJ_L1
      (fun n ↦ (memLp_pLaplaceVec_renormGradU (C.huSeq (L.φ n))
        (by linarith : 1 < (1 + (N : ℝ) / ((N : ℝ) - 1)) / 2)
        (by linarith)).aestronglyMeasurable)
      (hη_cd.continuous_gradient one_ne_zero).aestronglyMeasurable hη_g
      (fun n ↦ (ha_m n).aestronglyMeasurable)
      (fun _ _ ↦ by rw [abs_of_nonneg (hrp.2.1 _).1]; exact (hrp.2.1 _).2) ha_ae
  have hlim_gη : Tendsto (fun n ↦ ∫ x in Ω, aSeq n x *
        ⟪gradient η x, C.gSeq (L.φ n) x⟫_ℝ ∂volume) atTop
      (𝓝 (∫ x in Ω, aLim x * ⟪gradient η x, g x⟫_ℝ ∂volume)) := by
    have h1 := tendsto_integral_of_dominated_convergence (fun x ↦ ‖⟪gradient η x, g x⟫_ℝ‖)
      (F := fun n x ↦ aSeq n x * ⟪gradient η x, g x⟫_ℝ)
      (fun n ↦ (ha_m n).aestronglyMeasurable.mul hgη_g_int.aestronglyMeasurable) hgη_g_int.norm
      (fun n ↦ Eventually.of_forall fun x ↦ by
        dsimp only [aSeq]
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hrp.2.1 _).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (hrp.2.1 _).2)
      (ha_ae.mono fun _ hx ↦ hx.mul_const _)
    have htr : Tendsto (fun n ↦ (eLpNorm (fun x ↦ C.gSeq (L.φ n) x - g x) (ENNReal.ofReal q)
        (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
          (C.hg_conv.comp L.strictMono_φ.tendsto_atTop)
    have h2 : Tendsto (fun n ↦ ∫ x in Ω,
        ⟪aSeq n x • gradient η x, C.gSeq (L.φ n) x - g x⟫_ℝ ∂volume) atTop (𝓝 0) :=
      squeeze_zero_norm
        (a := fun n ↦ (eLpNorm (gradient η) (ENNReal.ofReal p) (volume.restrict Ω)).toReal *
          (eLpNorm (fun x ↦ C.gSeq (L.φ n) x - g x) (ENNReal.ofReal q) (volume.restrict Ω)).toReal)
        (fun n ↦ by
          have haη := memLp_smul_of_bound zero_le_one (ha_m n).aestronglyMeasurable hgη_lp
            (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg (hrp.2.1 _).1]; exact (hrp.2.1 _).2)
          have hgd : MemLp (fun x ↦ C.gSeq (L.φ n) x - g x) (ENNReal.ofReal q)
              (volume.restrict Ω) :=
            ((hasDivergenceRepOn_iff.mp (C.hμ₀_rep (L.φ n))).2.1).sub hg_lp
          rw [Real.norm_eq_abs]
          exact (abs_integral_inner_le_eLpNorm_mul C.hp1 haη hgd).trans
            (mul_le_mul_of_nonneg_right (by simpa only [one_mul] using
              (eLpNorm_smul_toReal_le zero_le_one haη.aestronglyMeasurable hgη_lp
                fun _ ↦ by rw [abs_of_nonneg (hrp.2.1 _).1]; exact (hrp.2.1 _).2))
              ENNReal.toReal_nonneg))
        (by
          simpa only [mul_zero] using
            (htr.const_mul (eLpNorm (gradient η) (ENNReal.ofReal p) (volume.restrict Ω)).toReal))
    have hsum := h1.add h2; rw [add_zero] at hsum
    refine hsum.congr fun n ↦ ?_
    have haη := memLp_smul_of_bound zero_le_one (ha_m n).aestronglyMeasurable hgη_lp
      (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg (hrp.2.1 _).1]; exact (hrp.2.1 _).2)
    have hgd : MemLp (fun x ↦ C.gSeq (L.φ n) x - g x) (ENNReal.ofReal q) (volume.restrict Ω) :=
      ((hasDivergenceRepOn_iff.mp (C.hμ₀_rep (L.φ n))).2.1).sub hg_lp
    rw [show ∫ x in Ω, aSeq n x * ⟪gradient η x, g x⟫_ℝ ∂volume =
      ∫ x in Ω, ⟪aSeq n x • gradient η x, g x⟫_ℝ ∂volume from
      integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; rw [real_inner_smul_left]),
      ← integral_add (integrable_inner_of_memLp C.hp1 haη hg_lp)
        (integrable_inner_of_memLp C.hp1 haη hgd)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
      dsimp only; rw [real_inner_smul_left, real_inner_smul_left, inner_sub_right]; ring)
  have hs_lim : Tendsto (fun n ↦ ∫ x in Ω, C.sSeq (L.φ n) x * η x ∂volume) atTop
      (𝓝 (∫ x in Ω, η x ∂μs)) :=
    (((tendstoNarrowOn_iff.mp C.hs_narrow) η hη_cd.continuous ⟨1, hη_b⟩).comp
      L.strictMono_φ.tendsto_atTop).congr fun n ↦
        integral_densityMeasure_eq C.hΩ.measurableSet (C.hs_nn _) (C.hs_int _)
  have hev_g_bdd := (eventually_eLpNorm_le_add_of_tendsto
    ((one_lt_div (sub_pos.mpr C.hp1)).mpr (by linarith)).le zero_lt_one
    (fun n ↦ (hasDivergenceRepOn_iff.mp (C.hμ₀_rep (L.φ n))).2.1) hg_lp
    (C.hg_conv.comp L.strictMono_φ.tendsto_atTop)).mono fun _ h ↦ h.1
  have hev_f : ∀ᶠ n in atTop,
      |∫ x in Ω, C.fSeq (L.φ n) x * (aSeq n x * η x) ∂volume| ≤ δ / 4 := by
    have hlt : |∫ x in Ω, f x * (aLim x * η x) ∂volume| < δ / 4 := by
      rw [show ∫ x in Ω, f x * (aLim x * η x) ∂volume = ∫ x in Ω, aLim x * (f x * η x) ∂volume from
        integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)]; linarith
    exact (hlim_f.abs.eventually (Iio_mem_nhds hlt)).mono fun _ h ↦ h.le
  filter_upwards [hev_g_bdd, hev_f,
    (hlim_J.abs.eventually (Iio_mem_nhds (by linarith : _ < δ / 4))).mono fun _ h ↦ h.le,
    (hlim_gη.abs.eventually (Iio_mem_nhds (by linarith : _ < δ / 4))).mono fun _ h ↦ h.le,
    (hs_lim.eventually (Iio_mem_nhds hη_μs)).mono fun _ h ↦ h.le] with n hgb hfb hJb hgηb hsb
  set m := L.φ n; have heq := C.rampPos_test_eq m hM0 hη_cd zero_le_one hGη hη_b hη_g
  have hgt_lp :=
    (hasWeakDirichletGrad_iff.mp (hasWeakDirichletGrad_renormGradTrunc (C.huSeq m) h2M)).2.2.1
  have hgn_lp := (hasDivergenceRepOn_iff.mp (C.hμ₀_rep m)).2.1
  have hD_lp : MemLp (fun x ↦ (deriv (rampPos M) (symmTruncEReal (2 * M) ((C.w m x : ℝ) : EReal)) *
      η x) • renormGradTrunc (C.huSeq m) (2 * M) x) (ENNReal.ofReal p) (volume.restrict Ω) :=
    memLp_smul_of_bound (by positivity : 0 ≤ Cst / M)
      ((((hrp.1.continuous_deriv le_rfl).comp (continuous_symmTruncEReal h2M.le)).measurable.comp
        ((EReal.continuous_coe_iff.mpr continuous_id).measurable.comp
          (C.hw_m m))).aestronglyMeasurable.mul
        hη_cd.continuous.aestronglyMeasurable) hgt_lp
      (Eventually.of_forall fun x ↦ by
        rw [abs_mul, abs_of_nonneg (hCst_b hM0 _).1, abs_of_nonneg (hη_rng x).1]
        exact (mul_le_of_le_one_right (hCst_b hM0 _).1 (hη_rng x).2).trans (hCst_b hM0 _).2.1)
  have hA_lp := memLp_smul_of_bound zero_le_one (ha_m n).aestronglyMeasurable hgη_lp
    (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg (hrp.2.1 _).1]; exact (hrp.2.1 _).2)
  have hg_sp : ∫ x in Ω, ⟪(deriv (rampPos M) (symmTruncEReal (2 * M) ((C.w m x : ℝ) : EReal)) *
        η x) • renormGradTrunc (C.huSeq m) (2 * M) x + aSeq n x • gradient η x,
        C.gSeq m x⟫_ℝ ∂volume =
      (∫ x in Ω, ⟪(deriv (rampPos M) (symmTruncEReal (2 * M) ((C.w m x : ℝ) : EReal)) * η x) •
        renormGradTrunc (C.huSeq m) (2 * M) x, C.gSeq m x⟫_ℝ ∂volume) +
      ∫ x in Ω, aSeq n x * ⟪gradient η x, C.gSeq m x⟫_ℝ ∂volume := by
    rw [show ∫ x in Ω, aSeq n x * ⟪gradient η x, C.gSeq m x⟫_ℝ ∂volume =
      ∫ x in Ω, ⟪aSeq n x • gradient η x, C.gSeq m x⟫_ℝ ∂volume from
      integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; rw [real_inner_smul_left]),
      ← integral_add (integrable_inner_of_memLp C.hp1 hD_lp hgn_lp)
        (integrable_inner_of_memLp C.hp1 hA_lp hgn_lp)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; rw [inner_add_left])
  have hD_bd : |∫ x in Ω, ⟪(deriv (rampPos M) (symmTruncEReal (2 * M) ((C.w m x : ℝ) : EReal)) *
      η x) • renormGradTrunc (C.huSeq m) (2 * M) x, C.gSeq m x⟫_ℝ ∂volume| ≤ δ / 8 := by
    have hMnn := C.hM_nn
    have hDn := (eLpNorm_smul_toReal_le (by positivity : 0 ≤ Cst / M) hD_lp.aestronglyMeasurable
      hgt_lp fun x ↦ by
        rw [abs_mul, abs_of_nonneg (hCst_b hM0 _).1, abs_of_nonneg (hη_rng x).1]
        exact (mul_le_of_le_one_right (hCst_b hM0 _).1 (hη_rng x).2).trans
          (hCst_b hM0 _).2.1).trans
      (mul_le_mul_of_nonneg_left
        (eLpNorm_le_of_integral_rpow hp0 hgt_lp (C.hEn m h2M)) (by positivity))
    exact ((abs_integral_inner_le_eLpNorm_mul C.hp1 hD_lp hgn_lp).trans
      (mul_le_mul hDn hgb ENNReal.toReal_nonneg (by positivity))).trans hdM.le
  have hs_le :
      ∫ x in Ω, C.sSeq m x * (aSeq n x * η x) ∂volume ≤ ∫ x in Ω, C.sSeq m x * η x ∂volume := by
    have hsi := (integrable_mul_of_bound zero_le_one hη_cd.continuous.aestronglyMeasurable hη_b
      (C.hs_int m)).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
    refine integral_mono ((integrable_mul_of_bound zero_le_one (ha_m n).aestronglyMeasurable
      (fun _ ↦ by rw [abs_of_nonneg (hrp.2.1 _).1]; exact (hrp.2.1 _).2) hsi).congr
      (Eventually.of_forall fun _ ↦ by ring)) hsi fun x ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (C.hs_nn m x) (hrp.2.1 _).2) (hη_rng x).1
  dsimp only [aSeq, m] at heq hg_sp hfb hJb hgηb hs_le ⊢
  linarith [le_abs_self (∫ x in Ω, C.fSeq m x * (aSeq n x * η x) ∂volume),
    le_abs_self (∫ x in Ω, ⟪(deriv (rampPos M) (symmTruncEReal (2 * M) ((C.w m x : ℝ) : EReal)) *
      η x) • renormGradTrunc (C.huSeq m) (2 * M) x, C.gSeq m x⟫_ℝ ∂volume),
    le_abs_self (∫ x in Ω, aSeq n x * ⟪gradient η x, C.gSeq m x⟫_ℝ ∂volume),
    neg_le_abs (∫ x in Ω,
      aSeq n x * ⟪pLaplaceVec p (renormGradU (C.huSeq m) x), gradient η x⟫_ℝ ∂volume)]

private lemma eventually_away_energy_le_approx {p : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {ν ν₀ μs : Measure (EuclideanSpace ℝ (Fin N))} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (C : ApproxCtx p Ω ν ν₀ μs f g)
    (L : GradConvLimit p Ω (fun n ↦ C.μ₀Seq n + densityMeasure Ω (C.sSeq n)) (fun _ ↦ 0)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun n ↦ C.fSeq n + C.sSeq n) C.gSeq (fun n x ↦ (C.w n x : EReal))
      C.huSeq C.M_data)
    {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη_cd : ContDiff ℝ 1 η)
    {Gη : ℝ} (hGη : 0 ≤ Gη) (hη_rng : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hη_g : ∀ x, ‖gradient η x‖ ≤ Gη)
    {k δ : ℝ} (hk : 0 < k) (hδ : 0 < δ) (hη_μs : ∫ x in Ω, η x ∂μs < δ) :
    ∀ᶠ n in atTop, ∫ x in Ω, η x * ‖renormGradTrunc (C.huSeq (L.φ n)) k x‖ ^ p ∂volume ≤
      (∫ x in Ω, ‖L.gradTruncLim k x‖ ^ p ∂volume) + (6 * k + 2) * δ := by
  have hp0 : 0 < p := zero_lt_one.trans C.hp1; set q := p / (p - 1)
  have hq1 : 1 < q := (one_lt_div (sub_pos.mpr C.hp1)).mpr (by linarith)
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using C.hΩb.measure_lt_top⟩
  rcases isSignedCapacityDecomp_iff.mp (C.hdLim.toSigned hp0) with
    ⟨_, _, _, _, _, _, _, _, _, hf_int, hg_lp, _⟩
  have hη_b : ∀ x, |η x| ≤ 1 := fun x ↦ by rw [abs_of_nonneg (hη_rng x).1]; exact (hη_rng x).2
  obtain ⟨M₀, _, hM₀⟩ := eventually_rampPos_energy_le_approx C L hη_cd hGη hη_rng hη_g hδ hη_μs
  obtain ⟨Cst, hCst_pos, hCst_b⟩ := exists_deriv_rampPos_bound
  set Gb := (eLpNorm g (ENNReal.ofReal q) (volume.restrict Ω)).toReal + 1
  have hlim_dM : Tendsto (fun M : ℝ ↦ 2 * k * (Cst / M) * (2 * M * (3 * C.M_data)) ^ (1 / p) * Gb)
      atTop (𝓝 0) :=
    (tendsto_rpow_div_self (C := 2 * k * Cst * Gb) (D := 2 * (3 * C.M_data)) C.hp1
      (mul_nonneg zero_le_two (mul_nonneg (by norm_num) C.hM_nn))).congr
      fun M ↦ by rw [show M * (2 * (3 * C.M_data)) = 2 * M * (3 * C.M_data) by ring]; ring
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hlim_dM.eventually (Iio_mem_nhds hδ))
  set M := max (max M₀ M₁) (k + 1)
  have hM_gt_k : k < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hM0 : 0 < M := hk.trans hM_gt_k; have h2M : 0 < 2 * M := by linarith
  have hdM : 2 * k * (Cst / M) * (2 * M * (3 * C.M_data)) ^ (1 / p) * Gb < δ :=
    hM₁ M ((le_max_right M₀ M₁).trans (le_max_left _ _))
  have hev_ramp := hM₀ M ((le_max_left M₀ M₁).trans (le_max_left _ _))
  have hrp := rampPos_props hM0; let h : ℝ → ℝ := fun t ↦ 1 - rampPos M t
  have hh_cd : ContDiff ℝ 1 h := contDiff_const.sub hrp.1
  have hh_der : ∀ t, deriv h t = -deriv (rampPos M) t := fun t ↦ by
    change deriv (fun s ↦ 1 - rampPos M s) t = _; rw [deriv_const_sub]
  have hh_rng : ∀ t, 0 ≤ h t ∧ h t ≤ 1 := fun t ↦
    ⟨by linarith [(hrp.2.1 t).2], by linarith [(hrp.2.1 t).1]⟩
  have hh_b : ∀ t, |h t| ≤ 1 := fun t ↦ by rw [abs_of_nonneg (hh_rng t).1]; exact (hh_rng t).2
  have hh_db : ∀ t, |deriv h t| ≤ Cst / M := fun t ↦ by
    rw [hh_der, abs_neg, abs_of_nonneg (hCst_b hM0 t).1]; exact (hCst_b hM0 t).2.1
  let bSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun n x ↦ h (symmTruncEReal (2 * M) ((C.w (L.φ n) x : ℝ) : EReal))
  let bLim : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ h (symmTruncEReal (2 * M) (L.uLim x))
  let dSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun n x ↦ symmTruncEReal k ((C.w (L.φ n) x : ℝ) : EReal) - L.tLim k x
  have hb_m : ∀ n, Measurable (bSeq n) := fun n ↦
    (hh_cd.continuous.comp (continuous_symmTruncEReal h2M.le)).measurable.comp
      ((EReal.continuous_coe_iff.mpr continuous_id).measurable.comp (C.hw_m (L.φ n)))
  have hb_ae : ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun n ↦ bSeq n x) atTop (𝓝 (bLim x)) :=
    L.ae_tendsto_uLim.mono fun x hx ↦
      ((hh_cd.continuous.comp (continuous_symmTruncEReal h2M.le)).continuousAt.tendsto).comp hx
  have hd_m : ∀ n, Measurable (dSeq n) := fun n ↦
    ((continuous_symmTruncEReal hk.le).measurable.comp
      ((EReal.continuous_coe_iff.mpr continuous_id).measurable.comp (C.hw_m (L.φ n)))).sub
      (L.meas_tLim k hk)
  have hd_b : ∀ n x, |dSeq n x| ≤ 2 * k := fun n x ↦
    (abs_sub _ _).trans
      (by linarith [abs_symmTruncEReal_le hk.le (C.w (L.φ n) x : EReal), L.abs_tLim_le hk x])
  have hd_ae : ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun n ↦ dSeq n x) atTop (𝓝 0) := by
    filter_upwards [L.ae_tendsto_uLim, L.tLim_ae k hk] with x hxu hxt
    dsimp only [dSeq]; rw [hxt]
    simpa [sub_self] using
      ((continuous_symmTruncEReal hk.le).continuousAt.tendsto.comp hxu).sub_const
        (symmTruncEReal k (L.uLim x))
  have hbLim_one : ∀ x, ((-k : ℝ) : EReal) < L.uLim x ∧ L.uLim x < (k : EReal) → bLim x = 1 :=
    fun x hxk ↦ by
      have hfin : L.uLim x ≠ ⊥ ∧ L.uLim x ≠ ⊤ :=
        ⟨ne_of_gt (lt_of_le_of_lt bot_le hxk.1), ne_of_lt (lt_of_lt_of_le hxk.2 le_top)⟩
      dsimp only [bLim, h]; rw [← EReal.coe_toReal hfin.2 hfin.1] at hxk ⊢
      rw [EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff] at hxk
      rw [symmTruncEReal_coe, symmTrunc_def, min_eq_right (by linarith),
        max_eq_right (by linarith), hrp.2.2.1 _ (by linarith), sub_zero]
  have hgk_lim_lp := (hasWeakDirichletGrad_iff.mp (L.hasWeakDirichletGrad_tLim k hk)).2.2.1
  have hgη_lp : MemLp (gradient η) (ENNReal.ofReal p) (volume.restrict Ω) :=
    MemLp.of_bound (hη_cd.continuous_gradient one_ne_zero).aestronglyMeasurable Gη
      (Eventually.of_forall hη_g)
  have hJ2M_b : ∀ n,
      (eLpNorm (fun x ↦ pLaplaceVec p (renormGradTrunc (C.huSeq (L.φ n)) (2 * M) x))
        (ENNReal.ofReal q) (volume.restrict Ω)).toReal ≤ (2 * M * (3 * C.M_data)) ^ ((p - 1) / p) :=
    fun n ↦ eLpNorm_pLaplaceVec_le_of_energy C.hp1
      (hasWeakDirichletGrad_iff.mp
        (hasWeakDirichletGrad_renormGradTrunc (C.huSeq (L.φ n)) h2M)).2.2.1
      (C.hEn (L.φ n) h2M)
  have hbη_b : ∀ n x, |bSeq n x * η x| ≤ 1 := fun n x ↦ by
    rw [abs_mul, abs_of_nonneg (hh_rng _).1, abs_of_nonneg (hη_rng x).1]
    exact (mul_le_of_le_one_left (hη_rng x).1 (hh_rng _).2).trans (hη_rng x).2
  have hbd_b : ∀ n x, |bSeq n x * dSeq n x| ≤ 2 * k := fun n x ↦ by
    rw [abs_mul, abs_of_nonneg (hh_rng _).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hh_rng _).2).trans (hd_b n x)
  have hlim_weak_k : Tendsto (fun n ↦ ∫ x in Ω, (bSeq n x * η x) *
        ⟪pLaplaceVec p (renormGradTrunc (C.huSeq (L.φ n)) (2 * M) x),
          L.gradTruncLim k x⟫_ℝ ∂volume) atTop
      (𝓝 (∫ x in Ω, η x * ‖L.gradTruncLim k x‖ ^ p ∂volume)) := by
    have h1 := tendsto_integral_smul_inner_of_weak hq1 zero_le_one
      (fun n ↦ memLp_pLaplaceVec_of_memLp C.hp1 (hasWeakDirichletGrad_iff.mp
        (hasWeakDirichletGrad_renormGradTrunc (C.huSeq (L.φ n)) h2M)).2.2.1) hJ2M_b
      (by rw [conj_conj_eq C.hp1]; exact hgk_lim_lp)
      (fun n ↦ (hb_m n).aestronglyMeasurable.mul hη_cd.continuous.aestronglyMeasurable)
      (((hh_cd.continuous.comp (continuous_symmTruncEReal h2M.le)).measurable.comp
        L.meas_uLim).aestronglyMeasurable.mul hη_cd.continuous.aestronglyMeasurable)
      (fun n ↦ Eventually.of_forall (hbη_b n))
      (Eventually.of_forall fun x ↦ by
        rw [Pi.mul_apply, Function.comp_apply, Function.comp_apply,
          abs_mul, abs_of_nonneg (hh_rng _).1, abs_of_nonneg (hη_rng x).1]
        exact (mul_le_of_le_one_left (hη_rng x).1 (hh_rng _).2).trans (hη_rng x).2)
      (hb_ae.mono fun _ hx ↦ hx.mul_const _)
      (fun {Φ} hΦ ↦ L.tendsto_weak_fluxTrunc (2 * M) h2M (by rwa [conj_conj_eq C.hp1] at hΦ))
    rw [show ((h ∘ symmTruncEReal (2 * M)) ∘ L.uLim * η) = fun x ↦ bLim x * η x from rfl] at h1
    have heq : ∫ x in Ω, (bLim x * η x) * ⟪pLaplaceVec p (L.gradTruncLim (2 * M) x),
        L.gradTruncLim k x⟫_ℝ ∂volume = ∫ x in Ω, η x * ‖L.gradTruncLim k x‖ ^ p ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [L.gradTruncLim_ae_strict k hk, L.gradTruncLim_ae_strict (2 * M) h2M]
        with x hgk hg2M
      by_cases hxk : ((-k : ℝ) : EReal) < L.uLim x ∧ L.uLim x < (k : EReal)
      · have hx2M : ((-(2 * M) : ℝ) : EReal) < L.uLim x ∧ L.uLim x < ((2 * M : ℝ) : EReal) :=
          ⟨(EReal.coe_lt_coe_iff.mpr (by linarith)).trans hxk.1,
            hxk.2.trans (EReal.coe_lt_coe_iff.mpr (by linarith))⟩
        rw [show L.gradTruncLim (2 * M) x = L.gradULim x by
            simp only [hg2M, hx2M, and_self, ↓reduceIte],
          show L.gradTruncLim k x = L.gradULim x by simp only [hgk, hxk, and_self, ↓reduceIte],
          hbLim_one x hxk, one_mul, inner_pLaplaceVec_self C.hp1]
      · rw [show L.gradTruncLim k x = 0 by simp only [hgk, hxk, ↓reduceIte], inner_zero_right,
          mul_zero, norm_zero, Real.zero_rpow hp0.ne', mul_zero]
    rwa [heq] at h1
  have hlim_weak_η : Tendsto (fun n ↦ ∫ x in Ω, (bSeq n x * dSeq n x) *
        ⟪pLaplaceVec p (renormGradTrunc (C.huSeq (L.φ n)) (2 * M) x), gradient η x⟫_ℝ ∂volume)
      atTop (𝓝 0) := by
    have h0 := tendsto_integral_smul_inner_of_weak (aSeq := fun n x ↦ bSeq n x * dSeq n x)
      (a := fun _ ↦ 0) hq1 (by positivity : 0 ≤ 2 * k)
      (fun n ↦ memLp_pLaplaceVec_of_memLp C.hp1 (hasWeakDirichletGrad_iff.mp
        (hasWeakDirichletGrad_renormGradTrunc (C.huSeq (L.φ n)) h2M)).2.2.1) hJ2M_b
      (by rw [conj_conj_eq C.hp1]; exact hgη_lp)
      (fun n ↦ (hb_m n).aestronglyMeasurable.mul (hd_m n).aestronglyMeasurable)
      aestronglyMeasurable_const (fun n ↦ Eventually.of_forall (hbd_b n))
      (Eventually.of_forall fun _ ↦ by rw [abs_zero]; positivity)
      (hb_ae.and hd_ae |>.mono fun _ ⟨h1, h2⟩ ↦ by simpa only [mul_zero] using h1.mul h2)
      (fun {Φ} hΦ ↦ L.tendsto_weak_fluxTrunc (2 * M) h2M (by rwa [conj_conj_eq C.hp1] at hΦ))
    simpa only [zero_mul, integral_zero] using h0
  have hlim_f : Tendsto (fun n ↦ ∫ x in Ω, C.fSeq (L.φ n) x * (bSeq n x * (dSeq n x * η x)) ∂volume)
      atTop (𝓝 0) := by
    have h0 := tendsto_integral_mul_of_weakL1_ae (ψSeq := fun n x ↦ bSeq n x * (dSeq n x * η x))
      (ψ := fun _ ↦ 0)
      (fun n ↦ (hasDivergenceRepOn_iff.mp (C.hμ₀_rep (L.φ n))).1) hf_int
      (fun ψ hψm hψb ↦ (C.hf_weak ψ hψm hψb).comp L.strictMono_φ.tendsto_atTop)
      (fun n ↦ (hb_m n).aestronglyMeasurable.mul
        ((hd_m n).aestronglyMeasurable.mul hη_cd.continuous.aestronglyMeasurable))
      aestronglyMeasurable_const (by positivity : 0 ≤ 2 * k)
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [← mul_assoc, abs_mul, abs_of_nonneg (hη_rng x).1]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hη_rng x).2).trans (hbd_b n x))
      (Eventually.of_forall fun _ ↦ by rw [abs_zero]; positivity)
      (hb_ae.and hd_ae |>.mono fun x ⟨h1, h2⟩ ↦ by
        simpa only [zero_mul, mul_zero] using h1.mul (h2.mul_const (η x)))
    simpa only [mul_zero, integral_zero] using h0
  have hlim_s : Tendsto (fun n ↦ ∫ x in Ω, C.sSeq (L.φ n) x * η x ∂volume) atTop
      (𝓝 (∫ x in Ω, η x ∂μs)) :=
    (((tendstoNarrowOn_iff.mp C.hs_narrow) η hη_cd.continuous ⟨1, hη_b⟩).comp
      L.strictMono_φ.tendsto_atTop).congr fun n ↦
        integral_densityMeasure_eq C.hΩ.measurableSet (C.hs_nn _) (C.hs_int _)
  have hlim_bdη_lp : Tendsto (fun n ↦ (eLpNorm (fun x ↦ (bSeq n x * dSeq n x) • gradient η x)
      (ENNReal.ofReal p) (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (tendsto_eLpNorm_smul_zero (a := fun n x ↦ bSeq n x * dSeq n x) (by positivity : 0 ≤ 2 * k)
          hgη_lp (fun n ↦ (hb_m n).aestronglyMeasurable.mul (hd_m n).aestronglyMeasurable)
          (fun n ↦ Eventually.of_forall (hbd_b n))
          (hb_ae.and hd_ae |>.mono fun _ ⟨h1, h2⟩ ↦ by simpa using h1.mul h2))
  have hlim_gk_g : Tendsto (fun n ↦ ∫ x in Ω, ⟪(bSeq n x * η x) •
      (renormGradTrunc (C.huSeq (L.φ n)) k x - L.gradTruncLim k x), C.gSeq (L.φ n) x⟫_ℝ ∂volume)
      atTop (𝓝 0) := by
    have hηg := memLp_smul_of_bound zero_le_one hη_cd.continuous.aestronglyMeasurable hg_lp
      (Eventually.of_forall hη_b)
    have h1 := L.tendsto_weak_gradTrunc k hk hηg
    have h2 : Tendsto (fun n ↦ ∫ x in Ω, bSeq n x * ⟪L.gradTruncLim k x, η x • g x⟫_ℝ ∂volume)
        atTop (𝓝 (∫ x in Ω, ⟪η x • g x, L.gradTruncLim k x⟫_ℝ ∂volume)) := by
      have hi := integrable_inner_of_memLp C.hp1 hgk_lim_lp hηg
      have hdom := tendsto_integral_of_dominated_convergence
        (fun x ↦ ‖⟪L.gradTruncLim k x, η x • g x⟫_ℝ‖)
        (fun n ↦ (hb_m n).aestronglyMeasurable.mul hi.aestronglyMeasurable) hi.norm
        (fun n ↦ Eventually.of_forall fun x ↦ by
          rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh_rng _).1]
          exact mul_le_of_le_one_left (abs_nonneg _) (hh_rng _).2)
        (hb_ae.mono fun _ hx ↦ hx.mul_const _)
      have heq : ∫ x in Ω, bLim x * ⟪L.gradTruncLim k x, η x • g x⟫_ℝ ∂volume =
          ∫ x in Ω, ⟪η x • g x, L.gradTruncLim k x⟫_ℝ ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards [L.gradTruncLim_ae_strict k hk] with x hgk
        by_cases hxk : ((-k : ℝ) : EReal) < L.uLim x ∧ L.uLim x < (k : EReal)
        · rw [hbLim_one x hxk, one_mul, real_inner_comm]
        · rw [show L.gradTruncLim k x = 0 by simp only [hgk, hxk, ↓reduceIte], inner_zero_left,
            inner_zero_right, mul_zero]
      rwa [heq] at hdom
    have htr : Tendsto (fun n ↦ (eLpNorm (fun x ↦ C.gSeq (L.φ n) x - g x) (ENNReal.ofReal q)
        (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
          (C.hg_conv.comp L.strictMono_φ.tendsto_atTop)
    set Ek := (k * (3 * C.M_data)) ^ (1 / p)
    have hv_lp : ∀ n, MemLp (fun x ↦ (bSeq n x * η x) •
        (renormGradTrunc (C.huSeq (L.φ n)) k x - L.gradTruncLim k x))
        (ENNReal.ofReal p) (volume.restrict Ω) := fun n ↦
      memLp_smul_of_bound zero_le_one
        ((hb_m n).aestronglyMeasurable.mul hη_cd.continuous.aestronglyMeasurable)
        ((hasWeakDirichletGrad_iff.mp
          (hasWeakDirichletGrad_renormGradTrunc (C.huSeq (L.φ n)) hk)).2.2.1.sub
          hgk_lim_lp) (Eventually.of_forall (hbη_b n))
    have h3 : Tendsto (fun n ↦ ∫ x in Ω, ⟪(bSeq n x * η x) •
        (renormGradTrunc (C.huSeq (L.φ n)) k x - L.gradTruncLim k x),
        C.gSeq (L.φ n) x - g x⟫_ℝ ∂volume) atTop (𝓝 0) :=
      squeeze_zero_norm
        (a := fun n ↦ (2 * Ek) *
          (eLpNorm (fun x ↦ C.gSeq (L.φ n) x - g x) (ENNReal.ofReal q) (volume.restrict Ω)).toReal)
        (fun n ↦ by
          have hgnk :=
            (hasWeakDirichletGrad_iff.mp
              (hasWeakDirichletGrad_renormGradTrunc (C.huSeq (L.φ n)) hk)).2.2.1
          have hgd : MemLp (fun x ↦ C.gSeq (L.φ n) x - g x) (ENNReal.ofReal q)
              (volume.restrict Ω) :=
            ((hasDivergenceRepOn_iff.mp (C.hμ₀_rep (L.φ n))).2.1).sub hg_lp
          have hvn : (eLpNorm (fun x ↦ (bSeq n x * η x) •
              (renormGradTrunc (C.huSeq (L.φ n)) k x - L.gradTruncLim k x))
              (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤ 2 * Ek := by
            have hm1 := (eLpNorm_smul_toReal_le zero_le_one (hv_lp n).aestronglyMeasurable
              (show MemLp (fun x ↦ renormGradTrunc (C.huSeq (L.φ n)) k x - L.gradTruncLim k x)
                (ENNReal.ofReal p) (volume.restrict Ω) from hgnk.sub hgk_lim_lp) (hbη_b n))
            have htri := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
              ⟨hgnk.eLpNorm_ne_top, hgk_lim_lp.eLpNorm_ne_top⟩)
              (eLpNorm_sub_le (ENNReal.one_le_ofReal.mpr C.hp1.le))
            rw [show renormGradTrunc (C.huSeq (L.φ n)) k - L.gradTruncLim k =
              fun x ↦ renormGradTrunc (C.huSeq (L.φ n)) k x - L.gradTruncLim k x from rfl] at htri
            rw [ENNReal.toReal_add hgnk.eLpNorm_ne_top hgk_lim_lp.eLpNorm_ne_top] at htri
            linarith [hm1, htri, eLpNorm_le_of_integral_rpow hp0 hgnk (C.hEn (L.φ n) hk),
              eLpNorm_le_of_integral_rpow hp0 hgk_lim_lp (L.energy_tLim_le k hk)]
          rw [Real.norm_eq_abs]
          exact (abs_integral_inner_le_eLpNorm_mul C.hp1 (hv_lp n) hgd).trans
            (mul_le_mul_of_nonneg_right hvn ENNReal.toReal_nonneg))
        (by simpa only [mul_zero] using htr.const_mul (2 * Ek))
    have hcomb := (h1.sub h2).add h3; rw [sub_self, zero_add] at hcomb
    refine hcomb.congr fun n ↦ ?_
    have hgnk :=
      (hasWeakDirichletGrad_iff.mp
        (hasWeakDirichletGrad_renormGradTrunc (C.huSeq (L.φ n)) hk)).2.2.1
    have hgd : MemLp (fun x ↦ C.gSeq (L.φ n) x - g x) (ENNReal.ofReal q) (volume.restrict Ω) :=
      ((hasDivergenceRepOn_iff.mp (C.hμ₀_rep (L.φ n))).2.1).sub hg_lp
    have hbi := integrable_inner_of_memLp C.hp1 (memLp_smul_of_bound zero_le_one
      (hb_m n).aestronglyMeasurable hgk_lim_lp (Eventually.of_forall fun _ ↦ hh_b _)) hηg
    have hi12 : Integrable (fun x ↦
        ⟪renormGradTrunc (C.huSeq (L.φ n)) k x, η x • g x⟫_ℝ -
        ⟪bSeq n x • L.gradTruncLim k x, η x • g x⟫_ℝ) (volume.restrict Ω) :=
      (integrable_inner_of_memLp C.hp1 hgnk hηg).sub hbi
    rw [show ∫ x in Ω, ⟪η x • g x, renormGradTrunc (C.huSeq (L.φ n)) k x⟫_ℝ ∂volume =
        ∫ x in Ω, ⟪renormGradTrunc (C.huSeq (L.φ n)) k x, η x • g x⟫_ℝ ∂volume from
        integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_comm _ _),
      show ∫ x in Ω, bSeq n x * ⟪L.gradTruncLim k x, η x • g x⟫_ℝ ∂volume =
        ∫ x in Ω, ⟪bSeq n x • L.gradTruncLim k x, η x • g x⟫_ℝ ∂volume from
        integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; rw [real_inner_smul_left]),
      ← integral_sub (integrable_inner_of_memLp C.hp1 hgnk hηg) hbi,
      ← integral_add hi12 (integrable_inner_of_memLp C.hp1 (hv_lp n) hgd)]
    refine integral_congr_ae ?_
    filter_upwards [gradTrunc_ae_strict (C.huSeq (L.φ n)) C.hp1 C.hΩ C.hΩb hk] with x hgk
    by_cases hwk : C.w (L.φ n) x < k
    · have hb1 : bSeq n x = 1 := by
        dsimp only [bSeq, h]
        rw [symmTruncEReal_coe, symmTrunc_def, min_eq_right (by linarith [C.hw_nn (L.φ n) x]),
          max_eq_right (by linarith [C.hw_nn (L.φ n) x]), hrp.2.2.1 _ (by linarith), sub_zero]
      simp only [hb1, one_mul, one_smul, inner_smul_left, inner_smul_right, inner_sub_left,
        inner_sub_right, conj_trivial]; ring
    · push Not at hwk
      have hnot : ¬(((-k : ℝ) : EReal) < (C.w (L.φ n) x : EReal) ∧
          (C.w (L.φ n) x : EReal) < (k : EReal)) :=
        fun h' ↦ not_lt_of_ge hwk (EReal.coe_lt_coe_iff.mp h'.2)
      rw [show renormGradTrunc (C.huSeq (L.φ n)) k x = 0 by simp only [hgk, hnot, ↓reduceIte]]
      simp only [zero_sub, inner_zero_left, inner_smul_left, inner_smul_right, inner_neg_left,
        inner_sub_right, conj_trivial]; ring
  have hev_g_bdd := (eventually_eLpNorm_le_add_of_tendsto hq1.le zero_lt_one
    (fun n ↦ (hasDivergenceRepOn_iff.mp (C.hμ₀_rep (L.φ n))).2.1) hg_lp
    (C.hg_conv.comp L.strictMono_φ.tendsto_atTop)).mono fun _ h ↦ h.1
  have hlim_weak_η' : Tendsto (fun n ↦ |∫ x in Ω, (bSeq n x * dSeq n x) *
      ⟪pLaplaceVec p (renormGradTrunc (C.huSeq (L.φ n)) (2 * M) x), gradient η x⟫_ℝ ∂volume|)
      atTop (𝓝 0) := by simpa only [abs_zero] using hlim_weak_η.abs
  have hlim_f' : Tendsto (fun n ↦ |∫ x in Ω, C.fSeq (L.φ n) x *
      (bSeq n x * (dSeq n x * η x)) ∂volume|) atTop (𝓝 0) := by
    simpa only [abs_zero] using hlim_f.abs
  have hlim_bdη' : Tendsto (fun n ↦ (eLpNorm (fun x ↦ (bSeq n x * dSeq n x) • gradient η x)
      (ENNReal.ofReal p) (volume.restrict Ω)).toReal * Gb) atTop (𝓝 0) := by
    simpa only [zero_mul] using hlim_bdη_lp.mul_const Gb
  have hlim_gk_g' : Tendsto (fun n ↦ |∫ x in Ω, ⟪(bSeq n x * η x) •
      (renormGradTrunc (C.huSeq (L.φ n)) k x - L.gradTruncLim k x), C.gSeq (L.φ n) x⟫_ℝ ∂volume|)
      atTop (𝓝 0) := by simpa only [abs_zero] using hlim_gk_g.abs
  filter_upwards [hev_ramp, hev_g_bdd,
    (hlim_weak_k.eventually (Iio_mem_nhds (by linarith :
      (∫ x in Ω, η x * ‖L.gradTruncLim k x‖ ^ p ∂volume) <
      (∫ x in Ω, η x * ‖L.gradTruncLim k x‖ ^ p ∂volume) + δ / 4))).mono fun _ h ↦ h.le,
    (hlim_weak_η'.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / 4))).mono
      fun _ h ↦ h.le,
    (hlim_f'.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / 4))).mono fun _ h ↦ h.le,
    (hlim_s.eventually (Iio_mem_nhds hη_μs)).mono fun _ h ↦ h.le,
    (hlim_bdη'.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / 8))).mono fun _ h ↦ h.le,
    (hlim_gk_g'.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / 8))).mono fun _ h ↦ h.le]
    with n hramp hgb h1 h2 h3 h4 h5 h6
  set m := L.φ n
  have htr2M_hw := hasWeakDirichletGrad_renormGradTrunc (C.huSeq m) h2M
  have htrk_hw := hasWeakDirichletGrad_renormGradTrunc (C.huSeq m) hk
  have hdη_hw := (htrk_hw.sub C.hp1 C.hΩ (L.hasWeakDirichletGrad_tLim k hk)).mul_contDiff_bounded
    C.hp1 C.hΩ hη_cd zero_le_one hGη hη_b hη_g
  have hφ_hw0 := hasWeakDirichletGrad_mul_comp_contDiff C.hp1 C.hΩ C.hΩb htr2M_hw hdη_hw hh_cd
    zero_le_one (by positivity : 0 ≤ Cst / M) (by positivity : 0 ≤ 2 * k) hh_b hh_db (fun x ↦ by
      rw [abs_mul, abs_of_nonneg (hη_rng x).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hη_rng x).2).trans (hd_b n x))
  let φ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ bSeq n x * (dSeq n x * η x)
  let gφ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := Ω.indicator fun x ↦
    (-(deriv (rampPos M) (symmTruncEReal (2 * M) ((C.w m x : ℝ) : EReal)) * (dSeq n x * η x))) •
      renormGradTrunc (C.huSeq m) (2 * M) x +
    (bSeq n x * η x) • (renormGradTrunc (C.huSeq m) k x - L.gradTruncLim k x) +
    (bSeq n x * dSeq n x) • gradient η x
  have hφ_hw : HasWeakDirichletGrad p Ω φ gφ := hφ_hw0.congr_grad C.hp1 C.hΩ (by
    filter_upwards [ae_restrict_mem C.hΩ.measurableSet] with x hxΩ
    simp only [indicator_of_mem hxΩ, hh_der, neg_mul, smul_add, smul_smul, bSeq, dSeq, m,
      Pi.sub_apply]; abel)
  have heq := C.eq_fg_s m hφ_hw (by positivity : 0 ≤ 2 * k) fun x ↦ by
    dsimp only [φ]; rw [← mul_assoc, abs_mul, abs_of_nonneg (hη_rng x).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hη_rng x).2).trans (hbd_b n x)
  have hgt2M_lp := (hasWeakDirichletGrad_iff.mp htr2M_hw).2.2.1
  have hgtk_lp := (hasWeakDirichletGrad_iff.mp htrk_hw).2.2.1
  have hgn_lp := (hasDivergenceRepOn_iff.mp (C.hμ₀_rep m)).2.1
  have hD_lp : MemLp (fun x ↦
      (-(deriv (rampPos M) (symmTruncEReal (2 * M) ((C.w m x : ℝ) : EReal)) *
        (dSeq n x * η x))) • renormGradTrunc (C.huSeq m) (2 * M) x)
      (ENNReal.ofReal p) (volume.restrict Ω) :=
    memLp_smul_of_bound (by positivity : 0 ≤ (Cst / M) * (2 * k))
      (((((hrp.1.continuous_deriv le_rfl).comp (continuous_symmTruncEReal h2M.le)).measurable.comp
        ((EReal.continuous_coe_iff.mpr continuous_id).measurable.comp
          (C.hw_m m))).aestronglyMeasurable.mul
        ((hd_m n).aestronglyMeasurable.mul hη_cd.continuous.aestronglyMeasurable)).neg) hgt2M_lp
      (Eventually.of_forall fun x ↦ by
        rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (hCst_b hM0 _).1,
          abs_of_nonneg (hη_rng x).1]
        exact mul_le_mul (hCst_b hM0 _).2.1
          ((mul_le_of_le_one_right (abs_nonneg _) (hη_rng x).2).trans (hd_b n x))
          (mul_nonneg (abs_nonneg _) (hη_rng x).1) (div_nonneg hCst_pos.le hM0.le))
  have hB_lp : MemLp (fun x ↦
      (bSeq n x * η x) • (renormGradTrunc (C.huSeq m) k x - L.gradTruncLim k x))
      (ENNReal.ofReal p) (volume.restrict Ω) :=
    memLp_smul_of_bound (a := fun x ↦ bSeq n x * η x) zero_le_one
      ((hb_m n).aestronglyMeasurable.mul hη_cd.continuous.aestronglyMeasurable)
      (hgtk_lp.sub hgk_lim_lp) (Eventually.of_forall (hbη_b n))
  have hC_lp := memLp_smul_of_bound (a := fun x ↦ bSeq n x * dSeq n x)
    (by positivity : 0 ≤ 2 * k) ((hb_m n).aestronglyMeasurable.mul (hd_m n).aestronglyMeasurable)
    hgη_lp (Eventually.of_forall (hbd_b n))
  have hLHS : ∫ x in Ω, ⟪pLaplaceVec p (renormGradU (C.huSeq m) x), gφ x⟫_ℝ ∂volume =
      (∫ x in Ω, η x * ‖renormGradTrunc (C.huSeq m) k x‖ ^ p ∂volume) -
      (∫ x in Ω, (bSeq n x * η x) *
        ⟪pLaplaceVec p (renormGradTrunc (C.huSeq m) (2 * M) x), L.gradTruncLim k x⟫_ℝ ∂volume) +
      (∫ x in Ω, (bSeq n x * dSeq n x) *
        ⟪pLaplaceVec p (renormGradTrunc (C.huSeq m) (2 * M) x), gradient η x⟫_ℝ ∂volume) -
      ∫ x in Ω, deriv (rampPos M) (symmTruncEReal (2 * M) ((C.w m x : ℝ) : EReal)) *
        (dSeq n x * η x) * ‖renormGradTrunc (C.huSeq m) (2 * M) x‖ ^ p ∂volume := by
    have hfl2M := memLp_pLaplaceVec_of_memLp C.hp1 hgt2M_lp
    have hi_k := integrable_mul_of_bound zero_le_one hη_cd.continuous.aestronglyMeasurable hη_b
      (integrable_norm_rpow_of_memLp hp0 hgtk_lp)
    have hi_wk : Integrable (fun x ↦ (bSeq n x * η x) *
        ⟪pLaplaceVec p (renormGradTrunc (C.huSeq m) (2 * M) x), L.gradTruncLim k x⟫_ℝ)
        (volume.restrict Ω) :=
      (integrable_inner_of_memLp hq1 hfl2M (by
        rw [conj_conj_eq C.hp1]
        exact memLp_smul_of_bound (a := fun x ↦ bSeq n x * η x) zero_le_one
          ((hb_m n).aestronglyMeasurable.mul hη_cd.continuous.aestronglyMeasurable)
          hgk_lim_lp (Eventually.of_forall (hbη_b n)))).congr
        (Eventually.of_forall fun _ ↦ by dsimp only; rw [inner_smul_right])
    have hi_wη : Integrable (fun x ↦ (bSeq n x * dSeq n x) *
        ⟪pLaplaceVec p (renormGradTrunc (C.huSeq m) (2 * M) x), gradient η x⟫_ℝ)
        (volume.restrict Ω) :=
      (integrable_inner_of_memLp hq1 hfl2M (by rw [conj_conj_eq C.hp1]; exact hC_lp)).congr
        (Eventually.of_forall fun _ ↦ by dsimp only; rw [inner_smul_right])
    have hi_dr : Integrable (fun x ↦
        deriv (rampPos M) (symmTruncEReal (2 * M) ((C.w m x : ℝ) : EReal)) *
          (dSeq n x * η x) * ‖renormGradTrunc (C.huSeq m) (2 * M) x‖ ^ p)
        (volume.restrict Ω) :=
      integrable_mul_of_bound (a := fun x ↦
        deriv (rampPos M) (symmTruncEReal (2 * M) ((C.w m x : ℝ) : EReal)) * (dSeq n x * η x))
        (by positivity : 0 ≤ (Cst / M) * (2 * k))
        ((((hrp.1.continuous_deriv le_rfl).comp (continuous_symmTruncEReal h2M.le)).measurable.comp
          ((EReal.continuous_coe_iff.mpr continuous_id).measurable.comp
            (C.hw_m m))).aestronglyMeasurable.mul
          ((hd_m n).aestronglyMeasurable.mul hη_cd.continuous.aestronglyMeasurable))
        (fun x ↦ by
          rw [abs_mul, abs_mul, abs_of_nonneg (hCst_b hM0 _).1, abs_of_nonneg (hη_rng x).1]
          exact mul_le_mul (hCst_b hM0 _).2.1
            ((mul_le_of_le_one_right (abs_nonneg _) (hη_rng x).2).trans (hd_b n x))
            (mul_nonneg (abs_nonneg _) (hη_rng x).1) (div_nonneg hCst_pos.le hM0.le))
        (integrable_norm_rpow_of_memLp hp0 hgt2M_lp)
    have hi_kwk : Integrable (fun x ↦ η x * ‖renormGradTrunc (C.huSeq m) k x‖ ^ p -
        (bSeq n x * η x) *
          ⟪pLaplaceVec p (renormGradTrunc (C.huSeq m) (2 * M) x), L.gradTruncLim k x⟫_ℝ)
        (volume.restrict Ω) := hi_k.sub hi_wk
    have hi_kwkη : Integrable (fun x ↦ (η x * ‖renormGradTrunc (C.huSeq m) k x‖ ^ p -
        (bSeq n x * η x) *
          ⟪pLaplaceVec p (renormGradTrunc (C.huSeq m) (2 * M) x), L.gradTruncLim k x⟫_ℝ) +
        (bSeq n x * dSeq n x) *
          ⟪pLaplaceVec p (renormGradTrunc (C.huSeq m) (2 * M) x), gradient η x⟫_ℝ)
        (volume.restrict Ω) := hi_kwk.add hi_wη
    rw [← integral_sub hi_k hi_wk, ← integral_add hi_kwk hi_wη, ← integral_sub hi_kwkη hi_dr]
    refine integral_congr_ae ?_
    filter_upwards [gradTrunc_ae_strict (C.huSeq m) C.hp1 C.hΩ C.hΩb hk,
      gradTrunc_ae_strict (C.huSeq m) C.hp1 C.hΩ C.hΩb h2M, ae_restrict_mem C.hΩ.measurableSet]
      with x hgk hg2M hxΩ
    simp only [gφ, indicator_of_mem hxΩ, inner_add_right, inner_smul_right, inner_sub_right]
    by_cases h2 : C.w m x < 2 * M
    · have h2e : ((-(2 * M) : ℝ) : EReal) < (C.w m x : EReal) ∧
          (C.w m x : EReal) < ((2 * M : ℝ) : EReal) :=
        ⟨EReal.coe_lt_coe_iff.mpr (by linarith [C.hw_nn m x]), EReal.coe_lt_coe_iff.mpr h2⟩
      rw [show renormGradTrunc (C.huSeq m) (2 * M) x = renormGradU (C.huSeq m) x by
        simp only [hg2M, h2e, and_self, ↓reduceIte], inner_pLaplaceVec_self C.hp1]
      by_cases hwk : C.w m x < k
      · have hke : ((-k : ℝ) : EReal) < (C.w m x : EReal) ∧ (C.w m x : EReal) < (k : EReal) :=
          ⟨EReal.coe_lt_coe_iff.mpr (by linarith [C.hw_nn m x]), EReal.coe_lt_coe_iff.mpr hwk⟩
        have hb1 : bSeq n x = 1 := by
          dsimp only [bSeq, h]
          rw [symmTruncEReal_coe, symmTrunc_def, min_eq_right (by linarith),
            max_eq_right (by linarith [C.hw_nn m x]), hrp.2.2.1 _ (by linarith), sub_zero]
        rw [show renormGradTrunc (C.huSeq m) k x = renormGradU (C.huSeq m) x by
          simp only [hgk, hke, and_self, ↓reduceIte], inner_pLaplaceVec_self C.hp1, hb1]; ring
      · push Not at hwk
        have hnot : ¬(((-k : ℝ) : EReal) < (C.w m x : EReal) ∧
            (C.w m x : EReal) < (k : EReal)) :=
          fun h' ↦ not_lt_of_ge hwk (EReal.coe_lt_coe_iff.mp h'.2)
        rw [show renormGradTrunc (C.huSeq m) k x = 0 by simp only [hgk, hnot, ↓reduceIte],
          inner_zero_right, norm_zero, Real.zero_rpow hp0.ne']; ring
    · push Not at h2
      have hnot2 : ¬(((-(2 * M) : ℝ) : EReal) < (C.w m x : EReal) ∧
          (C.w m x : EReal) < ((2 * M : ℝ) : EReal)) :=
        fun h' ↦ not_lt_of_ge h2 (EReal.coe_lt_coe_iff.mp h'.2)
      have hnotk : ¬(((-k : ℝ) : EReal) < (C.w m x : EReal) ∧ (C.w m x : EReal) < (k : EReal)) :=
        fun h' ↦ not_lt_of_ge (by linarith : k ≤ C.w m x) (EReal.coe_lt_coe_iff.mp h'.2)
      have hb0 : bSeq n x = 0 := by
        dsimp only [bSeq, h]
        rw [symmTruncEReal_coe, symmTrunc_def, min_eq_left h2, max_eq_right (by linarith),
          hrp.2.2.2.1 (2 * M) le_rfl, sub_self]
      rw [show renormGradTrunc (C.huSeq m) (2 * M) x = 0 by simp only [hg2M, hnot2, ↓reduceIte],
        show renormGradTrunc (C.huSeq m) k x = 0 by simp only [hgk, hnotk, ↓reduceIte], hb0,
        pLaplaceVec_zero, inner_zero_left, inner_zero_right, norm_zero,
        Real.zero_rpow hp0.ne']; ring
  have hg_sp : ∫ x in Ω, ⟪gφ x, C.gSeq m x⟫_ℝ ∂volume =
      (∫ x in Ω, ⟪(-(deriv (rampPos M) (symmTruncEReal (2 * M) ((C.w m x : ℝ) : EReal)) *
        (dSeq n x * η x))) • renormGradTrunc (C.huSeq m) (2 * M) x, C.gSeq m x⟫_ℝ ∂volume) +
      (∫ x in Ω, ⟪(bSeq n x * η x) • (renormGradTrunc (C.huSeq m) k x - L.gradTruncLim k x),
        C.gSeq m x⟫_ℝ ∂volume) +
      ∫ x in Ω, ⟪(bSeq n x * dSeq n x) • gradient η x, C.gSeq m x⟫_ℝ ∂volume := by
    have hDB : Integrable (fun x ↦
        ⟪(-(deriv (rampPos M) (symmTruncEReal (2 * M) ((C.w m x : ℝ) : EReal)) *
          (dSeq n x * η x))) • renormGradTrunc (C.huSeq m) (2 * M) x, C.gSeq m x⟫_ℝ +
        ⟪(bSeq n x * η x) • (renormGradTrunc (C.huSeq m) k x - L.gradTruncLim k x),
          C.gSeq m x⟫_ℝ) (volume.restrict Ω) :=
      (integrable_inner_of_memLp C.hp1 hD_lp hgn_lp).add
        (integrable_inner_of_memLp C.hp1 hB_lp hgn_lp)
    rw [← integral_add (integrable_inner_of_memLp C.hp1 hD_lp hgn_lp)
        (integrable_inner_of_memLp C.hp1 hB_lp hgn_lp),
      ← integral_add hDB (integrable_inner_of_memLp C.hp1 hC_lp hgn_lp)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem C.hΩ.measurableSet] with x hxΩ
    simp only [gφ, indicator_of_mem hxΩ, inner_add_left]
  have hDr_bd : |∫ x in Ω, deriv (rampPos M) (symmTruncEReal (2 * M) ((C.w m x : ℝ) : EReal)) *
      (dSeq n x * η x) * ‖renormGradTrunc (C.huSeq m) (2 * M) x‖ ^ p ∂volume| ≤ 2 * k * (2 * δ) :=
    by
    have hi_dr := integrable_mul_of_bound (by positivity : 0 ≤ Cst / M)
      ((((hrp.1.continuous_deriv le_rfl).comp (continuous_symmTruncEReal h2M.le)).measurable.comp
        ((EReal.continuous_coe_iff.mpr continuous_id).measurable.comp
          (C.hw_m m))).aestronglyMeasurable.mul hη_cd.continuous.aestronglyMeasurable)
      (fun x ↦ by
        simp only [Pi.mul_apply, Function.comp_apply]
        rw [abs_mul, abs_of_nonneg (hCst_b hM0 _).1, abs_of_nonneg (hη_rng x).1]
        exact (mul_le_of_le_one_right (hCst_b hM0 _).1 (hη_rng x).2).trans (hCst_b hM0 _).2.1)
      (integrable_norm_rpow_of_memLp hp0 hgt2M_lp)
    rw [← Real.norm_eq_abs]
    calc ‖∫ x in Ω, deriv (rampPos M) (symmTruncEReal (2 * M) ((C.w m x : ℝ) : EReal)) *
          (dSeq n x * η x) * ‖renormGradTrunc (C.huSeq m) (2 * M) x‖ ^ p ∂volume‖
        ≤ ∫ x in Ω, (2 * k) * (deriv (rampPos M) (symmTruncEReal (2 * M) ((C.w m x : ℝ) : EReal)) *
            η x * ‖renormGradTrunc (C.huSeq m) (2 * M) x‖ ^ p) ∂volume :=
          (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
            (Eventually.of_forall fun _ ↦ norm_nonneg _) (hi_dr.const_mul _)
            (Eventually.of_forall fun x ↦ by
              dsimp only
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hCst_b hM0 _).1,
                abs_of_nonneg (hη_rng x).1,
                abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
              calc deriv (rampPos M) (symmTruncEReal (2 * M) ((C.w m x : ℝ) : EReal)) *
                    (|dSeq n x| * η x) * ‖renormGradTrunc (C.huSeq m) (2 * M) x‖ ^ p
                  = |dSeq n x| * (deriv (rampPos M)
                      (symmTruncEReal (2 * M) ((C.w m x : ℝ) : EReal)) * η x *
                      ‖renormGradTrunc (C.huSeq m) (2 * M) x‖ ^ p) := by ring
                _ ≤ (2 * k) * _ := mul_le_mul_of_nonneg_right (hd_b n x)
                    (mul_nonneg (mul_nonneg (hCst_b hM0 _).1 (hη_rng x).1) (by positivity))))
      _ = 2 * k * ∫ x in Ω, deriv (rampPos M) (symmTruncEReal (2 * M) ((C.w m x : ℝ) : EReal)) *
            η x * ‖renormGradTrunc (C.huSeq m) (2 * M) x‖ ^ p ∂volume := integral_const_mul _ _
      _ ≤ 2 * k * (2 * δ) := mul_le_mul_of_nonneg_left hramp (by positivity)
  have hDg_bd : |∫ x in Ω, ⟪(-(deriv (rampPos M) (symmTruncEReal (2 * M) ((C.w m x : ℝ) : EReal)) *
      (dSeq n x * η x))) • renormGradTrunc (C.huSeq m) (2 * M) x, C.gSeq m x⟫_ℝ ∂volume| ≤ δ := by
    have hMnn := C.hM_nn
    have hDn := (eLpNorm_smul_toReal_le (by positivity : 0 ≤ 2 * k * (Cst / M))
      hD_lp.aestronglyMeasurable hgt2M_lp fun x ↦ by
        rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (hCst_b hM0 _).1, abs_of_nonneg (hη_rng x).1]
        exact (mul_le_mul (hCst_b hM0 _).2.1 ((mul_le_of_le_one_right (abs_nonneg _)
          (hη_rng x).2).trans (hd_b n x)) (mul_nonneg (abs_nonneg _) (hη_rng x).1)
          (div_nonneg hCst_pos.le hM0.le)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left
        (eLpNorm_le_of_integral_rpow hp0 hgt2M_lp (C.hEn m h2M)) (by positivity))
    exact ((abs_integral_inner_le_eLpNorm_mul C.hp1 hD_lp hgn_lp).trans
      (mul_le_mul hDn hgb ENNReal.toReal_nonneg (by positivity))).trans hdM.le
  have hC_bd : |∫ x in Ω, ⟪(bSeq n x * dSeq n x) • gradient η x, C.gSeq m x⟫_ℝ ∂volume| ≤ δ / 8 :=
    ((abs_integral_inner_le_eLpNorm_mul C.hp1 hC_lp hgn_lp).trans
      (mul_le_mul_of_nonneg_left hgb ENNReal.toReal_nonneg)).trans h5
  have hs_le : ∫ x in Ω, C.sSeq m x * φ x ∂volume ≤ 2 * k * δ := by
    have hsi := (integrable_mul_of_bound zero_le_one hη_cd.continuous.aestronglyMeasurable hη_b
      (C.hs_int m)).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
    have hle :
        ∫ x in Ω, C.sSeq m x * φ x ∂volume ≤ (2 * k) * ∫ x in Ω, C.sSeq m x * η x ∂volume := by
      rw [← integral_const_mul]
      refine integral_mono ((integrable_mul_of_bound (by positivity : 0 ≤ 2 * k)
        ((hb_m n).aestronglyMeasurable.mul (hd_m n).aestronglyMeasurable) (hbd_b n) hsi).congr
        (Eventually.of_forall fun _ ↦ by simp only [φ, Pi.mul_apply]; ring)) (hsi.const_mul _)
        fun x ↦ ?_
      dsimp only [φ]
      have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hbd_b n x))
        (mul_nonneg (C.hs_nn m x) (hη_rng x).1)
      linarith
    exact hle.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
  have hη_en : ∫ x in Ω, η x * ‖L.gradTruncLim k x‖ ^ p ∂volume ≤
      ∫ x in Ω, ‖L.gradTruncLim k x‖ ^ p ∂volume :=
    integral_mono (integrable_mul_of_bound zero_le_one hη_cd.continuous.aestronglyMeasurable hη_b
      (integrable_norm_rpow_of_memLp hp0 hgk_lim_lp))
      (integrable_norm_rpow_of_memLp hp0 hgk_lim_lp) fun x ↦
        mul_le_of_le_one_left (by positivity) (hη_rng x).2
  linarith [le_abs_self (∫ x in Ω,
      deriv (rampPos M) (symmTruncEReal (2 * M) ((C.w m x : ℝ) : EReal)) *
      (dSeq n x * η x) * ‖renormGradTrunc (C.huSeq m) (2 * M) x‖ ^ p ∂volume),
    neg_le_abs (∫ x in Ω, (bSeq n x * dSeq n x) *
      ⟪pLaplaceVec p (renormGradTrunc (C.huSeq m) (2 * M) x), gradient η x⟫_ℝ ∂volume),
    le_abs_self (∫ x in Ω, C.fSeq m x * φ x ∂volume),
    le_abs_self (∫ x in Ω, ⟪(-(deriv (rampPos M) (symmTruncEReal (2 * M) ((C.w m x : ℝ) : EReal)) *
      (dSeq n x * η x))) • renormGradTrunc (C.huSeq m) (2 * M) x, C.gSeq m x⟫_ℝ ∂volume),
    le_abs_self (∫ x in Ω,
      ⟪(bSeq n x * η x) • (renormGradTrunc (C.huSeq m) k x - L.gradTruncLim k x),
        C.gSeq m x⟫_ℝ ∂volume),
    le_abs_self (∫ x in Ω, ⟪(bSeq n x * dSeq n x) • gradient η x, C.gSeq m x⟫_ℝ ∂volume)]

/-! ### 2. Strong `L^p(Ω)` Convergence of Truncated Gradients -/

/-- Strong $L^p(\Omega)$ convergence of the truncated gradients `gradTrunc k` along the
`GradConvLimit` subsequence for nonnegative $W_0^{1,p}(\Omega)$ approximating weak solutions. -/
theorem tendsto_gradTrunc_Lp_approx [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ))
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {ν ν₀ μs : Measure (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {μ₀Seq : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {fSeq sSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {w : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hw_m : ∀ n, Measurable (w n)) (hw_nn : ∀ n x, 0 ≤ w n x)
    (hμ₀_fin : ∀ n, IsFiniteMeasure ((μ₀Seq n).restrict Ω))
    (hμ₀_diff : ∀ n, IsPCapDiffuseOn p Ω (μ₀Seq n))
    (hμ₀_rep : ∀ n, HasDivergenceRepOn p Ω (μ₀Seq n) (fSeq n) (gSeq n))
    (hs_nn : ∀ n x, 0 ≤ sSeq n x) (hs_int : ∀ n, IntegrableOn (sSeq n) Ω volume)
    (huSeq : ∀ n, IsSignedRenormalizedPLaplaceSol p Ω (μ₀Seq n + densityMeasure Ω (sSeq n)) 0 0 0
      (fSeq n + sSeq n) (gSeq n) (fun x ↦ (w n x : EReal)))
    (hv_eq : ∀ n, ∀ (φ : EuclideanSpace ℝ (Fin N) → ℝ)
      (gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      HasWeakDirichletGrad p Ω φ gradPhi → (∃ M : ℝ, ∀ x, |φ x| ≤ M) →
      ∫ x in Ω, ⟪pLaplaceVec p (renormGradU (huSeq n) x), gradPhi x⟫_ℝ ∂volume =
        (∫ x in Ω, φ x ∂(μ₀Seq n)) + ∫ x in Ω, sSeq n x * φ x ∂volume)
    {M_data : ℝ} (hM_nn : 0 ≤ M_data)
    (hEn : ∀ n {m : ℝ}, 0 < m →
      ∫ x in Ω, ‖renormGradTrunc (huSeq n) m x‖ ^ p ∂volume ≤ m * (3 * M_data))
    (L : GradConvLimit p Ω (fun n ↦ μ₀Seq n + densityMeasure Ω (sSeq n)) (fun _ ↦ 0)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun n ↦ fSeq n + sSeq n) gSeq (fun n x ↦ (w n x : EReal))
      huSeq M_data)
    (hdLim : IsCapacityDecomp p Ω ν ν₀ μs f g)
    (hf_weak : ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ, Measurable ψ → (∃ M : ℝ, ∀ x, |ψ x| ≤ M) →
      Tendsto (fun n ↦ ∫ x in Ω, fSeq n x * ψ x ∂volume) atTop
        (𝓝 (∫ x in Ω, f x * ψ x ∂volume)))
    (hg_conv : Tendsto (fun n ↦ eLpNorm (fun x ↦ gSeq n x - g x)
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)) atTop (𝓝 0))
    (hs_narrow : TendstoNarrowOn Ω atTop
      (fun n ↦ (volume.withDensity (fun x ↦ ENNReal.ofReal (sSeq n x))).restrict Ω) μs)
    {k : ℝ} (hk : 0 < k) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ renormGradTrunc (huSeq (L.φ n)) k x - L.gradTruncLim k x)
      (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0) := by
  let C : ApproxCtx p Ω ν ν₀ μs f g :=
    { hp1 := hp1, hpN := hpN, hΩ := hΩ, hΩb := hΩb, μ₀Seq := μ₀Seq, fSeq := fSeq, sSeq := sSeq
      gSeq := gSeq, w := w, hw_m := hw_m, hw_nn := hw_nn, hμ₀_fin := hμ₀_fin, hμ₀_diff := hμ₀_diff
      hμ₀_rep := hμ₀_rep, hs_nn := hs_nn, hs_int := hs_int, huSeq := huSeq, hv_eq := hv_eq
      M_data := M_data, hM_nn := hM_nn, hEn := hEn, hdLim := hdLim, hf_weak := hf_weak
      hg_conv := hg_conv, hs_narrow := hs_narrow }
  have hp0 : 0 < p := zero_lt_one.trans C.hp1; have hdS := C.hdLim.toSigned hp0
  rcases isSignedCapacityDecomp_iff.mp hdS with ⟨_, _, hμs_fin, _, _, _, _, _, _, hf_int, hg_lp, _⟩
  refine tendsto_eLpNorm_zero_of_ae_and_limsup C.hp1
    (fun n ↦ (hasWeakDirichletGrad_iff.mp
      (hasWeakDirichletGrad_renormGradTrunc (C.huSeq (L.φ n)) hk)).2.2.1)
    (hasWeakDirichletGrad_iff.mp (L.hasWeakDirichletGrad_tLim k hk)).2.2.1
    (L.ae_tendsto_gradTrunc k hk) fun ε hε ↦ ?_
  set δ : ℝ := ε / (2 * (6 * k + 2)); have hδ : 0 < δ := by positivity
  obtain ⟨K, _, hK_comp, _, hK_sub, _, _, hK_cap, _, hK_mass, _, _, _⟩ :=
    exists_disjoint_compact_cap_zero_of_signedCapacityDecomp C.hΩ hdS hδ
  set q := p / (p - 1)
  set η_cut : ℝ := min ((ε / 2 / (12 * (k * ((k * (3 * C.M_data)) ^ ((p - 1) / p) +
      ((eLpNorm g (ENNReal.ofReal q) (volume.restrict Ω)).toReal + 1)) + 1))) ^ p)
    (min ((ε / 2) / (12 * (k + 1))) ((ε / 2 / (12 * ((k * (3 * C.M_data)) ^ (1 / p) + 1))) ^ q))
  have hη_cut : 0 < η_cut := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨ψ, hψ_cd, hψ_cs, hψ_ts, hψ_rng, hψ_K, hψ_grad, hψ_f, hψ_g⟩ :=
    exists_smoothCutoff_of_compact_cap_zero C.hp1 C.hΩ C.hΩb C.hΩ Subset.rfl hK_comp hK_sub hK_cap
      hf_int hg_lp hη_cut
  have hψ_cd1 : ContDiff ℝ 1 ψ := hψ_cd.of_le (by simp)
  have hev_cut := eventually_cutoff_energy_le_approx C.hp1 C.hΩ C.hΩb C.hw_m C.hw_nn C.hμ₀_fin
    C.hμ₀_diff C.hμ₀_rep C.hs_nn C.huSeq C.hv_eq C.hM_nn C.hEn L hf_int hg_lp C.hf_weak C.hg_conv
    hk (half_pos hε) hψ_cd1 hψ_cs hψ_ts hψ_rng
    (hψ_grad.trans_le (min_le_left _ _))
    (hψ_f.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    (hψ_g.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨_, Gψ, _, hGψ, _, hψ_g_b⟩ := exists_val_and_grad_bound_of_hasCompactSupport hψ_cd1 hψ_cs
  have hη_μs : ∫ x in Ω, (1 - ψ x) ∂μs < δ :=
    (integral_le_measure_diff_of_eq_zero_on_compact C.hΩ hK_comp hμs_fin
      (f := fun x ↦ 1 - ψ x) (continuous_const.sub hψ_cd1.continuous)
      (fun x ↦ ⟨by linarith [(hψ_rng x).2], by linarith [(hψ_rng x).1]⟩)
      (fun x hx ↦ by rw [hψ_K x hx, sub_self])).trans_lt hK_mass
  have hev_away := eventually_away_energy_le_approx C L (contDiff_const.sub hψ_cd1) hGψ
    (fun x ↦ ⟨by linarith [(hψ_rng x).2], by linarith [(hψ_rng x).1]⟩)
    (fun x ↦ by
      have hg : gradient (fun y ↦ 1 - ψ y) x = -gradient ψ x := by
        simp only [gradient, fderiv_const_sub, map_neg]
      rw [hg, norm_neg]; exact hψ_g_b x) hk hδ hη_μs
  filter_upwards [hev_cut, hev_away] with n hcut haway
  have hgn_int := integrable_norm_rpow_of_memLp hp0
    (hasWeakDirichletGrad_iff.mp (hasWeakDirichletGrad_renormGradTrunc (C.huSeq (L.φ n)) hk)).2.2.1
  have hsplit : ∫ x in Ω, ‖renormGradTrunc (C.huSeq (L.φ n)) k x‖ ^ p ∂volume =
      (∫ x in Ω, ψ x * ‖renormGradTrunc (C.huSeq (L.φ n)) k x‖ ^ p ∂volume) +
      ∫ x in Ω, (1 - ψ x) * ‖renormGradTrunc (C.huSeq (L.φ n)) k x‖ ^ p ∂volume := by
    rw [← integral_add
      (integrable_mul_of_bound zero_le_one hψ_cd1.continuous.aestronglyMeasurable
        (fun x ↦ by rw [abs_of_nonneg (hψ_rng x).1]; exact (hψ_rng x).2) hgn_int)
      (integrable_mul_of_bound (a := fun x ↦ 1 - ψ x) zero_le_one
        ((continuous_const (y := (1 : ℝ))).sub hψ_cd1.continuous).aestronglyMeasurable
        (fun x ↦ by rw [abs_of_nonneg (by linarith [(hψ_rng x).2])]; linarith [(hψ_rng x).1])
        hgn_int)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  have hmul : (6 * k + 2) * δ = ε / 2 := by dsimp only [δ]; field_simp
  linarith

end ApproxGradConv

end TauCeti.PDE
