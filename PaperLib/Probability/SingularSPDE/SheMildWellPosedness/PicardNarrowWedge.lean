/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs

import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.HeatVolterra
import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.KolmogorovPatch
import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.MildMoments
import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.NarrowWedgeMoments
import PaperLib.Probability.SingularSPDE.SheWalshCalculus.Calculus
import PaperLib.Probability.SingularSPDE.SheWalshCalculus.Realization
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Narrow-Wedge (`δ₀`) Picard Iteration and Mild SHE Well-Posedness

Constructs global mild Itô–Walsh solutions of the 1D whole-line multiplicative stochastic heat
equation $\partial_t \mathcal{Z} = \frac{\alpha}{2}\partial_{xx}\mathcal{Z} +
\lambda \mathcal{Z}\,\xi$ with narrow-wedge ($\delta_0$) initial data on $(0, T] \times
\mathbb{R}$ via Picard iteration starting from the deterministic heat kernel $G_\alpha(t, x)$:

1. **Picard iteration & Beta–Gamma Volterra convergence**: using the Walsh BDG/Minkowski
   estimates and Kolmogorov increment bounds from `NarrowWedgeMoments`, constructs adapted
   continuous iterates $Z_n$ on $(0, T]$ satisfying $L^{2p}$ Gaussian envelopes with summable
   Beta–Gamma majorants `nwMaj`, yielding $L^{2p}$ convergence for every $p \ge 1$.
2. **Global mild existence and all-`L^{2p}` Gaussian envelopes**:
   `ProbabilityTheory.SheCore.exists_isNarrowWedgeMildSheSolution` constructs a Borel-measurable
   `C(Ioc 0 T, C(ℝ, ℝ))`-valued solution $Z$ for an arbitrary `IsLineWalshIntegralFor`,
   satisfying `IsNarrowWedgeMildSheSolution` and $\mathbb{E}[|Z(t, x)|^{2p}] \le
   C_p G_\alpha(t, x)^{2p}$ for every integer $p \ge 1$.
3. **Universe-polymorphic canonical existence and witnesses under standard Lean axioms**:
   `ProbabilityTheory.SheCore.exists_canonical_isNarrowWedgeMildSheSolution`,
   `ProbabilityTheory.SheCore.isNarrowWedgeMildSheSolution_zero_coupling_ae_eq`, and
   `ProbabilityTheory.SheCore.exists_canonical_isNarrowWedgeMildSheSolution_nontrivial`.

## Main declarations

* `ProbabilityTheory.SheCore.exists_isNarrowWedgeMildSheSolution`
* `ProbabilityTheory.SheCore.exists_canonical_isNarrowWedgeMildSheSolution`
* `ProbabilityTheory.SheCore.isNarrowWedgeMildSheSolution_zero_coupling_ae_eq`
* `ProbabilityTheory.SheCore.exists_canonical_isNarrowWedgeMildSheSolution_nontrivial`
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal BigOperators

namespace ProbabilityTheory.SheCore

section PicardHelpers

private lemma exists_adapted_of_tendsto_L2_sub {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} {f : Ω → ℝ}
    (hX : ∀ n, MemLp (X n) 2 μ) (hf : MemLp f 2 μ)
    (htend : Tendsto (fun n ↦ ∫ ω, (X n ω - f ω) ^ 2 ∂μ) atTop (𝓝 0))
    {m : MeasurableSpace Ω} (had : ∀ n, ∃ Y, Measurable[m] Y ∧ X n =ᵐ[μ] Y) :
    ∃ Y, Measurable[m] Y ∧ f =ᵐ[μ] Y := by
  have hmeas_tend : TendstoInMeasure μ X atTop f := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    have hε2_pos : 0 < ENNReal.ofReal (ε ^ 2) := ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)
    have h_bound (n : ℕ) : μ {ω | ε ≤ dist (X n ω) (f ω)} ≤
        ENNReal.ofReal (∫ ω, (X n ω - f ω) ^ 2 ∂μ) / ENNReal.ofReal (ε ^ 2) := by
      let g : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal ((X n ω - f ω) ^ 2)
      have hg_meas : AEMeasurable g μ :=
        (((hX n).sub hf).aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal
      have hg_eq : ∫⁻ ω, g ω ∂μ = ENNReal.ofReal (∫ ω, (X n ω - f ω) ^ 2 ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal ((hX n).sub hf).integrable_sq
          (.of_forall fun _ ↦ sq_nonneg _)).symm
      have hsub : {ω | ε ≤ dist (X n ω) (f ω)} ⊆ {ω | ENNReal.ofReal (ε ^ 2) ≤ g ω} := by
        intro ω hω; rw [mem_ofPred_eq, Real.dist_eq] at hω
        refine ENNReal.ofReal_le_ofReal ?_
        have hsq : ε ^ 2 ≤ |X n ω - f ω| ^ 2 := by nlinarith
        simpa only [sq_abs] using hsq
      refine (measure_mono hsub).trans ?_
      have hmk := meas_ge_le_lintegral_div hg_meas hε2_pos.ne' ENNReal.ofReal_ne_top
      rwa [hg_eq] at hmk
    have hrhs : Tendsto (fun n ↦ ENNReal.ofReal (∫ ω, (X n ω - f ω) ^ 2 ∂μ) /
        ENNReal.ofReal (ε ^ 2)) atTop (𝓝 0) := by
      simp_rw [div_eq_mul_inv]
      simpa [ENNReal.ofReal_zero] using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal htend)
        (Or.inr (ENNReal.inv_ne_top.mpr hε2_pos.ne'))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs (fun _ ↦ bot_le) h_bound
  obtain ⟨ns, _, hns_ae⟩ := hmeas_tend.exists_seq_tendsto_ae
  choose Y_seq hY_meas hY_ae using had
  have hae_eq : ∀ᵐ ω ∂μ, ∀ k : ℕ, X (ns k) ω = Y_seq (ns k) ω :=
    ae_all_iff.mpr fun k ↦ hY_ae (ns k)
  refine ⟨fun ω ↦ (limsup (fun k ↦ (Y_seq (ns k) ω : EReal)) atTop).toReal,
    measurable_ereal_toReal.comp (Measurable.limsup fun k ↦
      measurable_coe_real_ereal.comp (hY_meas (ns k))), ?_⟩
  filter_upwards [hns_ae, hae_eq] with ω hω_lim hω_eq
  have h_ereal : Tendsto (fun k ↦ (Y_seq (ns k) ω : EReal)) atTop (𝓝 (f ω : EReal)) :=
    EReal.tendsto_coe.mpr (hω_lim.congr hω_eq)
  simp only [h_ereal.limsup_eq, EReal.toReal_coe]

private def IsNarrowWedgePicardIterate {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (ℱ : Filtration ℝ mΩ) (T α : ℝ)
    (U : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) : Prop :=
  Measurable U ∧
  (∀ (t : Ioc (0 : ℝ) T) (x : ℝ), ∃ Y, Measurable[ℱ t.1] Y ∧ (fun ω ↦ U ω t x) =ᵐ[μ] Y) ∧
  ∀ p : ℕ, 1 ≤ p → ∃ M ≥ (0 : ℝ), ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
    MemLp (fun ω ↦ U ω t x) ((2 * p : ℕ) : ℝ≥0∞) μ ∧
    lpSqNorm μ p (fun ω ↦ U ω t x) ≤ M * lineHeatKernel α t.1 x ^ 2

private lemma isNarrowWedgePicardIterate_zero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℝ mΩ) {T α : ℝ} (hα : 0 < α) :
    IsNarrowWedgePicardIterate μ ℱ T α (fun _ : Ω ↦ lineNarrowWedgeCaloricPath α T) := by
  refine ⟨measurable_const, fun _ _ ↦ ⟨_, measurable_const, EventuallyEq.rfl⟩,
    fun p hp ↦ ⟨1, zero_le_one, fun t x ↦ ⟨memLp_const _, ?_⟩⟩⟩
  simp only [lineNarrowWedgeCaloricPath_apply hα, lpSqNorm_const hp, one_mul, le_rfl]

private lemma exists_picard_step {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ} {α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {U : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hU : IsNarrowWedgePicardIterate μ ℱ T α U) :
    ∃ V : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)),
      IsNarrowWedgePicardIterate μ ℱ T α V ∧
      ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
        IsLinePredictableWalshIntegrand μ ℱ T (lineNarrowWedgeMildIntegrand α lam U t x) ∧
        (fun ω ↦ V ω t x) =ᵐ[μ]
          fun ω ↦ lineHeatKernel α t.1 x + J (lineNarrowWedgeMildIntegrand α lam U t x) ω := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  rcases hU with ⟨hUm, hUad, hUmom⟩
  obtain ⟨M₁, hM₁, hU₂⟩ := hUmom 1 le_rfl
  have hU_sq : ∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
      MemLp (fun ω ↦ U ω s y) 2 μ ∧ ∫ ω, (U ω s y) ^ 2 ∂μ ≤ M₁ * lineHeatKernel α s.1 y ^ 2 :=
    fun s y ↦ ⟨(hU₂ s y).1, by rw [← lpSqNorm_one μ]; exact (hU₂ s y).2⟩
  have hH_pred : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      IsLinePredictableWalshIntegrand μ ℱ T (lineNarrowWedgeMildIntegrand α lam U t x) :=
    fun t x ↦ isLinePredictableWalshIntegrand_lineNarrowWedgeMildIntegrand hα hUm hUad
      hM₁ hU_sq t x
  obtain ⟨M₆, hM₆, hU₁₂⟩ := hUmom 6 (by norm_num)
  let X : ℝ → ℝ → Ω → ℝ := fun t x ω ↦
    if ht : t ∈ Ioc 0 T then J (lineNarrowWedgeMildIntegrand α lam U ⟨t, ht⟩ x) ω else 0
  have hX_eq : ∀ {t : ℝ} (ht : t ∈ Ioc 0 T) (x : ℝ),
      X t x = J (lineNarrowWedgeMildIntegrand α lam U ⟨t, ht⟩ x) :=
    fun ht x ↦ by ext ω; exact dite_eq_left ht
  have hX_lp12 : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      MemLp (J (lineNarrowWedgeMildIntegrand α lam U t x)) ((2 * 6 : ℕ) : ℝ≥0∞) μ :=
    fun t x ↦ (memLp_and_lpNorm_walsh_lineNarrowWedgeMildIntegrand hα hJ hUm (by norm_num)
      (fun _ _ ↦ hM₆) (fun s hs ↦ integrableOn_sqrt_volterra_const hs.1 M₆)
      hU₁₂ (hH_pred t x)).1
  have hX_meas : ∀ t ∈ Ioc 0 T, ∀ x : ℝ, AEStronglyMeasurable (X t x) μ := fun t ht x ↦ by
    rw [hX_eq ht x]; exact (hJ.isometry _ (hH_pred ⟨t, ht⟩ x)).1.aestronglyMeasurable
  have hX_hint : ∀ k : ℕ, ∀ t₁ ∈ Icc (T / ((k : ℝ) + 2)) T, ∀ t₂ ∈ Icc (T / ((k : ℝ) + 2)) T,
      ∀ x₁ ∈ Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ),
      ∀ x₂ ∈ Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ),
        Integrable (fun ω ↦ |X t₁ x₁ ω - X t₂ x₂ ω| ^ (12 : ℝ)) μ := by
    intro k t₁ ht₁ t₂ ht₂ x₁ _ x₂ _
    have hε : 0 < T / ((k : ℝ) + 2) := div_pos hT (by positivity)
    have hdiff : MemLp (fun ω ↦ X t₁ x₁ ω - X t₂ x₂ ω) ((2 * 6 : ℕ) : ℝ≥0∞) μ := by
      rw [hX_eq ⟨hε.trans_le ht₁.1, ht₁.2⟩ x₁, hX_eq ⟨hε.trans_le ht₂.1, ht₂.2⟩ x₂]
      exact (hX_lp12 _ x₁).sub (hX_lp12 _ x₂)
    simpa only [show (12 : ℝ) = ((2 * 6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
      integrable_abs_pow_two_mul (by norm_num) hdiff
  have hX_hmom : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t₁ ∈ Icc (T / ((k : ℝ) + 2)) T, ∀ t₂ ∈ Icc (T / ((k : ℝ) + 2)) T,
      ∀ x₁ ∈ Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ),
      ∀ x₂ ∈ Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ),
        ∫ ω, |X t₁ x₁ ω - X t₂ x₂ ω| ^ (12 : ℝ) ∂μ ≤
          C * (|t₁ - t₂| ^ (3 : ℝ) + |x₁ - x₂| ^ (6 : ℝ)) := fun k ↦ by
    obtain ⟨C, hC, hbound⟩ :=
      exists_kolmogorov_increment_bound_lineNarrowWedgeMildIntegrand hα hT hJ hM₆ k
    refine ⟨C, hC, fun t₁ ht₁ t₂ ht₂ x₁ hx₁ x₂ hx₂ ↦ ?_⟩
    have hε : 0 < T / ((k : ℝ) + 2) := div_pos hT (by positivity)
    rw [hX_eq ⟨hε.trans_le ht₁.1, ht₁.2⟩ x₁, hX_eq ⟨hε.trans_le ht₂.1, ht₂.2⟩ x₂]
    exact hbound hUm hH_pred hU₁₂ ht₁ ht₂ x₁ hx₁ x₂ hx₂
  obtain ⟨N, hN_meas, hN_ae⟩ := exists_measurable_continuous_modification_Ioc
    hT (p := 12) (q₁ := 3) (q₂ := 6) (by norm_num) (by norm_num) (by norm_num)
    hX_meas hX_hint hX_hmom
  let V : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) := fun ω ↦ lineNarrowWedgeCaloricPath α T + N ω
  have hV_ae : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), (fun ω ↦ V ω t x) =ᵐ[μ]
      fun ω ↦ lineHeatKernel α t.1 x + J (lineNarrowWedgeMildIntegrand α lam U t x) ω := by
    intro t x; filter_upwards [hN_ae t x] with ω hω
    change lineNarrowWedgeCaloricPath α T t x + N ω t x = _
    rw [lineNarrowWedgeCaloricPath_apply hα, hω, hX_eq t.2 x]
  have hV_ad : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      ∃ Y, Measurable[ℱ t.1] Y ∧ (fun ω ↦ V ω t x) =ᵐ[μ] Y := by
    intro t x
    obtain ⟨Y, hYm, hYae⟩ :=
      IsLineWalshIntegralFor.adapted_of_support t.2.1.le hJ (hH_pred t x) fun z hz ω ↦
      lineNarrowWedgeMildIntegrand_of_not_mem α lam U (fun h ↦ not_lt.mpr h.2.le hz) ω
    refine ⟨fun ω ↦ lineHeatKernel α t.1 x + Y ω, measurable_const.add hYm, ?_⟩
    filter_upwards [hV_ae t x, hYae] with ω h1 h2; rw [h1, h2]
  have hV_mom : ∀ p : ℕ, 1 ≤ p → ∃ M ≥ (0 : ℝ), ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      MemLp (fun ω ↦ V ω t x) ((2 * p : ℕ) : ℝ≥0∞) μ ∧
      lpSqNorm μ p (fun ω ↦ V ω t x) ≤ M * lineHeatKernel α t.1 x ^ 2 := by
    intro p hp
    obtain ⟨Mp, hMp, hUp⟩ := hUmom p hp
    let M' : ℝ := 2 + 2 * (nwKernelConst α lam p * (Mp * Real.pi * Real.sqrt T))
    have hM' : 0 ≤ M' := by have := nwKernelConst_nonneg hα lam p; positivity
    refine ⟨M', hM', fun t x ↦ ?_⟩
    obtain ⟨hJ_lp, hJ_norm⟩ := memLp_and_lpNorm_walsh_lineNarrowWedgeMildIntegrand hα hJ hUm
      hp (fun _ _ ↦ hMp) (fun s hs ↦ integrableOn_sqrt_volterra_const hs.1 Mp) hUp (hH_pred t x)
    have h0_lp : MemLp (fun _ : Ω ↦ lineHeatKernel α t.1 x) ((2 * p : ℕ) : ℝ≥0∞) μ := memLp_const _
    refine ⟨(h0_lp.add hJ_lp).ae_eq (hV_ae t x).symm, ?_⟩
    rw [lpSqNorm_congr_ae p (hV_ae t x)]
    have htri := lpSqNorm_add_le hp h0_lp hJ_lp
    rw [lpSqNorm_const hp] at htri
    have hJ_int_le : ∫ s in Ioc 0 t.1, Real.sqrt (t.1 / ((t.1 - s) * s)) * Mp ≤
        Mp * Real.pi * Real.sqrt T := by
      rw [integral_mul_const, integral_sqrt_volterra_one t.2.1]
      exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt t.2.2) (by positivity)).trans_eq'
        (by ring)
    have hJ_bd := hJ_norm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hJ_int_le (nwKernelConst_nonneg hα lam p)) (sq_nonneg _))
    exact htri.trans (by dsimp only [M']; linarith)
  exact ⟨V, ⟨measurable_add_const_Ioc hN_meas (lineNarrowWedgeCaloricPath α T), hV_ad, hV_mom⟩,
    fun t x ↦ ⟨hH_pred t x, hV_ae t x⟩⟩

private noncomputable def nwGammaCoeff (α lam : ℝ) (p k : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt Real.pi * (nwKernelConst α lam p * Real.sqrt Real.pi) ^ k * t ^ ((k : ℝ) / 2) /
    Real.Gamma (((k : ℝ) + 1) / 2)

private lemma nwGammaCoeff_nonneg {α : ℝ} (hα : 0 < α) (lam : ℝ) (p k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ nwGammaCoeff α lam p k t := by
  dsimp only [nwGammaCoeff]
  have h1 := nwKernelConst_nonneg hα lam p
  have h2 : 0 < Real.Gamma (((k : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

private lemma nwGammaCoeff_one (α lam : ℝ) (p : ℕ) (t : ℝ) :
    nwGammaCoeff α lam p 1 t = nwKernelConst α lam p * (Real.pi * Real.sqrt t) := by
  dsimp only [nwGammaCoeff]
  rw [Nat.cast_one, pow_one, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.Gamma_one, div_one,
    Real.sqrt_eq_rpow t, one_div]
  calc Real.sqrt Real.pi * (nwKernelConst α lam p * Real.sqrt Real.pi) * t ^ (2 : ℝ)⁻¹
    _ = nwKernelConst α lam p * ((Real.sqrt Real.pi * Real.sqrt Real.pi) * t ^ (2 : ℝ)⁻¹) := by ring
    _ = _ := by rw [Real.mul_self_sqrt Real.pi_pos.le]

private lemma integral_sqrt_volterra_nwGammaCoeff (α lam : ℝ) (p k : ℕ) {t : ℝ} (ht : 0 < t) :
    nwKernelConst α lam p *
        ∫ r in Ioc 0 t, Real.sqrt (t / ((t - r) * r)) * nwGammaCoeff α lam p (k + 1) r =
      nwGammaCoeff α lam p (k + 2) t := by
  let c : ℝ := Real.sqrt Real.pi * (nwKernelConst α lam p * Real.sqrt Real.pi) ^ (k + 1) /
    Real.Gamma ((((k + 1 : ℕ) : ℝ) + 1) / 2)
  have hf_eq : ∀ s : ℝ, nwGammaCoeff α lam p (k + 1) s = c * s ^ (((k + 1 : ℕ) : ℝ) / 2) :=
    fun s ↦ by dsimp only [nwGammaCoeff, c]; ring
  have hβ : -(1 / 2 : ℝ) < (((k + 1 : ℕ) : ℝ) / 2) := by
    linarith [show (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / 2 by positivity]
  have hcongr : EqOn (fun r : ℝ ↦ Real.sqrt (t / ((t - r) * r)) * nwGammaCoeff α lam p (k + 1) r)
      (fun r : ℝ ↦ (c * Real.sqrt t) *
        ((t - r) ^ (-(1 / 2 : ℝ)) * r ^ ((((k + 1 : ℕ) : ℝ) / 2) - 1 / 2)))
      (Ioo 0 t) := fun r hr ↦ by
    have hts : 0 < t - r := sub_pos.mpr hr.2
    simp_rw [hf_eq]
    rw [Real.sqrt_div ht.le, Real.sqrt_mul hts.le, Real.rpow_neg hts.le, ← Real.sqrt_eq_rpow,
      div_eq_mul_inv, mul_inv, show (Real.sqrt r)⁻¹ = r ^ (-(1 / 2 : ℝ)) from by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg hr.1.le],
      show r ^ ((((k + 1 : ℕ) : ℝ) / 2) - 1 / 2) =
        r ^ (-(1 / 2 : ℝ)) * r ^ (((k + 1 : ℕ) : ℝ) / 2) by
        rw [← Real.rpow_add hr.1]; ring_nf]
    ring
  have hint_eq : ∫ r in Ioc 0 t,
      Real.sqrt (t / ((t - r) * r)) * nwGammaCoeff α lam p (k + 1) r =
      c * (t ^ ((((k + 1 : ℕ) : ℝ) / 2) + 1 / 2) *
        (Real.sqrt Real.pi * Real.Gamma ((((k + 1 : ℕ) : ℝ) / 2) + 1 / 2) /
          Real.Gamma ((((k + 1 : ℕ) : ℝ) / 2) + 1))) := by
    rw [integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo hcongr,
      ← integral_Ioc_eq_integral_Ioo, integral_const_mul, mul_assoc c (Real.sqrt t),
      beta_volterra_integral ht hβ, Real.Gamma_one_half_eq]
  rw [hint_eq]
  dsimp only [nwGammaCoeff, c]
  rw [show (((k + 1 : ℕ) : ℝ) / 2) + 1 / 2 = ((k + 2 : ℕ) : ℝ) / 2 by push_cast; ring,
    show (((k + 1 : ℕ) : ℝ) / 2) + 1 = (((k + 2 : ℕ) : ℝ) + 1) / 2 by push_cast; ring,
    show ((((k + 1 : ℕ) : ℝ) + 1) / 2) = ((k + 2 : ℕ) : ℝ) / 2 by push_cast; ring,
    show k + 2 = k + 1 + 1 from rfl, pow_succ]
  have hGne : Real.Gamma (((k + 1 + 1 : ℕ) : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hGne]; ring

private noncomputable def nwMaj (α lam T : ℝ) (p k : ℕ) : ℝ :=
  Real.pi ^ (1 / (4 : ℝ)) *
    (Real.sqrt (nwKernelConst α lam p * Real.sqrt Real.pi) * T ^ (1 / (4 : ℝ))) ^ k /
    Real.sqrt (Real.Gamma (((k : ℝ) + 1) / 2))

private lemma nwMaj_nonneg (α lam T : ℝ) (p k : ℕ) (hT : 0 ≤ T) : 0 ≤ nwMaj α lam T p k := by
  dsimp only [nwMaj]; positivity

private lemma nwMaj_zero (α lam T : ℝ) (p : ℕ) : nwMaj α lam T p 0 = 1 := by
  dsimp only [nwMaj]
  rw [Nat.cast_zero, pow_zero, mul_one, zero_add, Real.Gamma_one_half_eq, Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow, ← Real.rpow_mul Real.pi_pos.le,
    show (1 / (2 : ℝ)) * (1 / (2 : ℝ)) = 1 / (4 : ℝ) by norm_num,
    div_self (Real.rpow_pos_of_pos Real.pi_pos _).ne']

private lemma summable_nwMaj (α lam T : ℝ) (hT : 0 ≤ T) (p : ℕ) : Summable (nwMaj α lam T p) := by
  let A : ℝ := Real.sqrt (nwKernelConst α lam p * Real.sqrt Real.pi) * T ^ (1 / (4 : ℝ))
  have hsum := (summable_pow_div_sqrt_gamma_half A
    (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hT _))).mul_left (Real.pi ^ (1 / (4 : ℝ)))
  exact hsum.congr fun k ↦ by dsimp only [nwMaj, A]; ring

private lemma sqrt_nwGammaCoeff_le_nwMaj {α : ℝ} (hα : 0 < α) {lam T : ℝ} {p k : ℕ} {t : ℝ}
    (ht : 0 < t) (htT : t ≤ T) : Real.sqrt (nwGammaCoeff α lam p k t) ≤ nwMaj α lam T p k := by
  have hC : 0 ≤ nwKernelConst α lam p := nwKernelConst_nonneg hα lam p
  have hT : 0 < T := ht.trans_le htT
  have h1 : nwGammaCoeff α lam p k t ≤ nwGammaCoeff α lam p k T := by
    dsimp only [nwGammaCoeff]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ht.le htT (by positivity)) (by positivity))
      (Real.Gamma_pos_of_pos (by positivity)).le
  refine (Real.sqrt_le_sqrt h1).trans_eq ?_
  dsimp only [nwGammaCoeff, nwMaj]
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_mul (Real.sqrt_nonneg _),
    show Real.sqrt (Real.sqrt Real.pi) = Real.pi ^ (1 / (4 : ℝ)) by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul Real.pi_pos.le]; norm_num,
    show Real.sqrt ((nwKernelConst α lam p * Real.sqrt Real.pi) ^ k) =
        (Real.sqrt (nwKernelConst α lam p * Real.sqrt Real.pi)) ^ k by
      have ha : 0 ≤ nwKernelConst α lam p * Real.sqrt Real.pi := by positivity
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha, mul_comm (k : ℝ),
        Real.rpow_mul ha, Real.rpow_natCast, ← Real.sqrt_eq_rpow],
    show Real.sqrt (T ^ ((k : ℝ) / 2)) = (T ^ (1 / (4 : ℝ))) ^ k by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT.le, ← Real.rpow_natCast, ← Real.rpow_mul hT.le]
      congr 1; ring,
    mul_pow, mul_assoc]

private lemma tsum_tail_tendsto_zero {a : ℕ → ℝ} (ha : Summable a) :
    Tendsto (fun n : ℕ ↦ ∑' k : ℕ, a (n + 1 + k)) atTop (𝓝 0) := by
  have heq : ∀ n : ℕ, ∑' k : ℕ, a (n + 1 + k) =
      (∑' k : ℕ, a k) - ∑ k ∈ Finset.range (n + 1), a k := fun n ↦ by
    have hsplit := ha.sum_add_tsum_nat_add (n + 1)
    rw [show (fun k : ℕ ↦ a (k + (n + 1))) = fun k : ℕ ↦ a (n + 1 + k) from
      funext fun k ↦ congrArg a (by omega)] at hsplit
    linarith
  simp_rw [heq]
  have hpart : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), a k) atTop (𝓝 (∑' k : ℕ, a k)) :=
    ha.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  simpa only [sub_self] using (tendsto_const_nhds (x := ∑' k : ℕ, a k)).sub hpart

private lemma nwPicard_diff_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ} {α lam : ℝ} (hα : 0 < α)
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : ℕ → Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ_meas : ∀ n, Measurable (Z n))
    (hZ0 : Z 0 = fun _ ↦ lineNarrowWedgeCaloricPath α T)
    (hZ_pred : ∀ n (t : Ioc (0 : ℝ) T) (x : ℝ),
      IsLinePredictableWalshIntegrand μ ℱ T (lineNarrowWedgeMildIntegrand α lam (Z n) t x))
    (hZ_step : ∀ n (t : Ioc (0 : ℝ) T) (x : ℝ),
      (fun ω ↦ Z (n + 1) ω t x) =ᵐ[μ]
        fun ω ↦ lineHeatKernel α t.1 x + J (lineNarrowWedgeMildIntegrand α lam (Z n) t x) ω) :
    ∀ (k : ℕ) {p : ℕ}, 1 ≤ p → ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      MemLp (fun ω ↦ Z (k + 1) ω t x - Z k ω t x) ((2 * p : ℕ) : ℝ≥0∞) μ ∧
      lpSqNorm μ p (fun ω ↦ Z (k + 1) ω t x - Z k ω t x) ≤
        nwGammaCoeff α lam p (k + 1) t.1 * lineHeatKernel α t.1 x ^ 2 := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  intro k
  induction k with
  | zero =>
    intro p hp t x
    have hU0 : ∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
        MemLp (fun ω ↦ Z 0 ω s y) ((2 * p : ℕ) : ℝ≥0∞) μ ∧
        lpSqNorm μ p (fun ω ↦ Z 0 ω s y) ≤ (1 : ℝ) * lineHeatKernel α s.1 y ^ 2 := fun s y ↦ by
      rw [hZ0]; refine ⟨memLp_const _, ?_⟩
      simp only [lineNarrowWedgeCaloricPath_apply hα, lpSqNorm_const hp, one_mul, le_rfl]
    obtain ⟨hJ_lp, hJ_norm⟩ := memLp_and_lpNorm_walsh_lineNarrowWedgeMildIntegrand hα hJ
      (hZ_meas 0) hp (fun _ _ ↦ zero_le_one)
      (fun s hs ↦ integrableOn_sqrt_volterra_const hs.1 1) hU0 (hZ_pred 0 t x)
    have hae : (fun ω ↦ Z 1 ω t x - Z 0 ω t x) =ᵐ[μ]
        J (lineNarrowWedgeMildIntegrand α lam (Z 0) t x) := by
      filter_upwards [hZ_step 0 t x] with ω hω
      have h0 : Z 0 ω t x = lineHeatKernel α t.1 x := by
        rw [hZ0]; exact lineNarrowWedgeCaloricPath_apply hα t x
      rw [show Z 1 ω t x = Z (0 + 1) ω t x from rfl, hω, h0, add_sub_cancel_left]
    refine ⟨hJ_lp.ae_eq hae.symm, ?_⟩
    rw [show (0 + 1 : ℕ) = 1 from rfl, lpSqNorm_congr_ae p hae, nwGammaCoeff_one]
    rw [integral_mul_const, integral_sqrt_volterra_one t.2.1, mul_one] at hJ_norm
    exact hJ_norm
  | succ k ih =>
    intro p hp t x
    let ΔU : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) := fun ω ↦ Z (k + 1) ω - Z k ω
    have hH_eq : lineNarrowWedgeMildIntegrand α lam (Z (k + 1)) t x -
        lineNarrowWedgeMildIntegrand α lam (Z k) t x =
        lineNarrowWedgeMildIntegrand α lam ΔU t x :=
      lineNarrowWedgeMildIntegrand_sub α lam (Z (k + 1)) (Z k) t x
    have hΔH_pred : IsLinePredictableWalshIntegrand μ ℱ T
        (lineNarrowWedgeMildIntegrand α lam ΔU t x) := by
      rw [← hH_eq]; exact isLinePredictableWalshIntegrand_sub (hZ_pred (k + 1) t x) (hZ_pred k t x)
    let c : ℝ := Real.sqrt Real.pi * (nwKernelConst α lam p * Real.sqrt Real.pi) ^ (k + 1) /
      Real.Gamma ((((k + 1 : ℕ) : ℝ) + 1) / 2)
    have hf_eq : ∀ s : ℝ, nwGammaCoeff α lam p (k + 1) s = c * s ^ (((k + 1 : ℕ) : ℝ) / 2) :=
      fun s ↦ by dsimp only [nwGammaCoeff, c]; ring
    obtain ⟨hJ_lp, hJ_norm⟩ := memLp_and_lpNorm_walsh_lineNarrowWedgeMildIntegrand hα hJ
      ((hZ_meas (k + 1)).sub (hZ_meas k)) hp
      (fun s hs ↦ nwGammaCoeff_nonneg hα lam p (k + 1) hs.1.le)
      (fun s hs ↦ by simpa only [hf_eq] using integrableOn_sqrt_volterra_pow hs.1 (k := k + 1) c)
      (fun s y ↦ ih hp s y) hΔH_pred
    have hae : (fun ω ↦ Z (k + 2) ω t x - Z (k + 1) ω t x) =ᵐ[μ]
        J (lineNarrowWedgeMildIntegrand α lam ΔU t x) := by
      filter_upwards [hZ_step (k + 1) t x, hZ_step k t x,
        IsLineWalshIntegralFor.map_sub hJ (hZ_pred (k + 1) t x) (hZ_pred k t x)]
        with ω h1 h2 hsub
      rw [h1, h2]
      have hsub' : J (lineNarrowWedgeMildIntegrand α lam (Z (k + 1)) t x) ω -
          J (lineNarrowWedgeMildIntegrand α lam (Z k) t x) ω =
          J (lineNarrowWedgeMildIntegrand α lam ΔU t x) ω := by rw [← hH_eq]; exact hsub.symm
      linarith
    refine ⟨hJ_lp.ae_eq hae.symm, ?_⟩
    rw [show k + 1 + 1 = k + 2 from rfl, lpSqNorm_congr_ae p hae,
      ← integral_sqrt_volterra_nwGammaCoeff α lam p k t.2.1]
    exact hJ_norm

private lemma nwPicard_lp_converge {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    {Z : ℕ → Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ0 : Z 0 = fun _ ↦ lineNarrowWedgeCaloricPath α T)
    (hZ_memLp : ∀ n {p : ℕ}, 1 ≤ p → ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      MemLp (fun ω ↦ Z n ω t x) ((2 * p : ℕ) : ℝ≥0∞) μ)
    (hdiff_bound : ∀ (k : ℕ) {p : ℕ}, 1 ≤ p → ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      MemLp (fun ω ↦ Z (k + 1) ω t x - Z k ω t x) ((2 * p : ℕ) : ℝ≥0∞) μ ∧
      lpSqNorm μ p (fun ω ↦ Z (k + 1) ω t x - Z k ω t x) ≤
        nwGammaCoeff α lam p (k + 1) t.1 * lineHeatKernel α t.1 x ^ 2)
    {p : ℕ} (hp : 1 ≤ p) (t : Ioc (0 : ℝ) T) (x : ℝ) :
    ∃ L : Ω → ℝ, MemLp L ((2 * p : ℕ) : ℝ≥0∞) μ ∧
      Tendsto (fun n ↦ ∫ ω, |Z n ω t x - L ω| ^ (2 * p) ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ ω, (Z n ω t x - L ω) ^ 2 ∂μ) atTop (𝓝 0) ∧
      ∫ ω, |L ω| ^ (2 * p) ∂μ ≤
        (∑' k : ℕ, nwMaj α lam T p k) ^ (2 * p) * lineHeatKernel α t.1 x ^ (2 * p) ∧
      (∀ n : ℕ, lpSqNorm μ p (fun ω ↦ Z n ω t x - L ω) ≤
        (∑' k : ℕ, nwMaj α lam T p (n + 1 + k)) ^ 2 * lineHeatKernel α t.1 x ^ 2) ∧
      ∀ n : ℕ, lpSqNorm μ p (fun ω ↦ Z n ω t x) ≤
        (∑' k : ℕ, nwMaj α lam T p k) ^ 2 * lineHeatKernel α t.1 x ^ 2 := by
  have : Fact (1 ≤ ((2 * p : ℕ) : ℝ≥0∞)) := ⟨by exact_mod_cast show 1 ≤ 2 * p by omega⟩
  have hstep_norm : ∀ k : ℕ,
      dist ((hZ_memLp k hp t x).toLp (fun ω ↦ Z k ω t x))
        ((hZ_memLp (k + 1) hp t x).toLp (fun ω ↦ Z (k + 1) ω t x)) ≤
        nwMaj α lam T p (k + 1) * lineHeatKernel α t.1 x := fun k ↦ by
    have hsub := (hdiff_bound k hp t x).1
    have hto : (hZ_memLp (k + 1) hp t x).toLp (fun ω ↦ Z (k + 1) ω t x) -
        (hZ_memLp k hp t x).toLp (fun ω ↦ Z k ω t x) =
        hsub.toLp (fun ω ↦ Z (k + 1) ω t x - Z k ω t x) :=
      (MemLp.toLp_sub (hZ_memLp (k + 1) hp t x) (hZ_memLp k hp t x)).symm
    rw [dist_eq_norm, norm_sub_rev, hto, ← Real.sqrt_sq (norm_nonneg _),
      ← lpSqNorm_eq_norm_sq hp hsub]
    calc Real.sqrt (lpSqNorm μ p (fun ω ↦ Z (k + 1) ω t x - Z k ω t x))
      _ ≤ Real.sqrt (nwGammaCoeff α lam p (k + 1) t.1 * lineHeatKernel α t.1 x ^ 2) :=
          Real.sqrt_le_sqrt (hdiff_bound k hp t x).2
      _ = Real.sqrt (nwGammaCoeff α lam p (k + 1) t.1) * lineHeatKernel α t.1 x := by
          rw [Real.sqrt_mul (nwGammaCoeff_nonneg hα lam p (k + 1) t.2.1.le),
            Real.sqrt_sq (lineHeatKernel_nonneg _ _ _)]
      _ ≤ nwMaj α lam T p (k + 1) * lineHeatKernel α t.1 x :=
          mul_le_mul_of_nonneg_right (sqrt_nwGammaCoeff_le_nwMaj hα t.2.1 t.2.2)
            (lineHeatKernel_nonneg _ _ _)
  obtain ⟨L, hL_tend⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable
    (fun k ↦ nwMaj α lam T p (k + 1) * lineHeatKernel α t.1 x) hstep_norm
    (((summable_nwMaj α lam T hT.le p).comp_injective Nat.succ_injective).mul_right _))
  have hz_norm_le : ∀ n : ℕ, ‖(hZ_memLp n hp t x).toLp (fun ω ↦ Z n ω t x)‖ ≤
      (∑' k : ℕ, nwMaj α lam T p k) * lineHeatKernel α t.1 x := fun n ↦ by
    have h0 : ‖(hZ_memLp 0 hp t x).toLp (fun ω ↦ Z 0 ω t x)‖ =
        nwMaj α lam T p 0 * lineHeatKernel α t.1 x := by
      rw [nwMaj_zero, one_mul, ← Real.sqrt_sq (norm_nonneg _),
        ← lpSqNorm_eq_norm_sq hp (hZ_memLp 0 hp t x)]
      simp only [hZ0, lineNarrowWedgeCaloricPath_apply hα, lpSqNorm_const hp,
        Real.sqrt_sq (lineHeatKernel_nonneg _ _ _)]
    have hsum : ‖(hZ_memLp n hp t x).toLp (fun ω ↦ Z n ω t x)‖ ≤
        (∑ k ∈ Finset.range (n + 1), nwMaj α lam T p k) * lineHeatKernel α t.1 x := by
      induction n with
      | zero => simp [h0]
      | succ n ihn =>
        rw [Finset.sum_range_succ, add_mul]
        have hstep := hstep_norm n; rw [dist_eq_norm, norm_sub_rev] at hstep
        exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add ihn hstep)
    exact hsum.trans (mul_le_mul_of_nonneg_right ((summable_nwMaj α lam T hT.le p).sum_le_tsum
      (Finset.range (n + 1)) fun k _ ↦ nwMaj_nonneg α lam T p k hT.le)
      (lineHeatKernel_nonneg _ _ _))
  have htail_le : ∀ n : ℕ, ‖(hZ_memLp n hp t x).toLp (fun ω ↦ Z n ω t x) - L‖ ≤
      (∑' k : ℕ, nwMaj α lam T p (n + 1 + k)) * lineHeatKernel α t.1 x := fun n ↦ by
    have hdt := dist_le_tsum_of_dist_le_of_tendsto
      (fun k ↦ nwMaj α lam T p (k + 1) * lineHeatKernel α t.1 x) hstep_norm
      (((summable_nwMaj α lam T hT.le p).comp_injective Nat.succ_injective).mul_right _) hL_tend n
    rw [dist_eq_norm] at hdt
    refine hdt.trans_eq ?_
    rw [← tsum_mul_right]; exact tsum_congr fun m ↦ by rw [show n + m + 1 = n + 1 + m by omega]
  have hmemL : MemLp (L : Ω → ℝ) ((2 * p : ℕ) : ℝ≥0∞) μ := Lp.memLp L
  have hdiff_lp : ∀ n : ℕ, MemLp (fun ω ↦ Z n ω t x - (L : Ω → ℝ) ω) ((2 * p : ℕ) : ℝ≥0∞) μ :=
    fun n ↦ (hZ_memLp n hp t x).sub hmemL
  have hdiff_toLp : ∀ n : ℕ,
      (hdiff_lp n).toLp _ = (hZ_memLp n hp t x).toLp (fun ω ↦ Z n ω t x) - L := fun n ↦
    Lp.ext (((hdiff_lp n).coeFn_toLp.trans
      ((hZ_memLp n hp t x).coeFn_toLp.sub EventuallyEq.rfl).symm).trans (Lp.coeFn_sub _ _).symm)
  have ht2p : Tendsto (fun n ↦ ∫ ω, |Z n ω t x - (L : Ω → ℝ) ω| ^ (2 * p) ∂μ) atTop (𝓝 0) := by
    have heq : ∀ n, ∫ ω, |Z n ω t x - (L : Ω → ℝ) ω| ^ (2 * p) ∂μ =
        ‖(hZ_memLp n hp t x).toLp (fun ω ↦ Z n ω t x) - L‖ ^ (2 * p) := fun n ↦ by
      rw [integral_abs_pow_eq_lpSqNorm_pow hp, lpSqNorm_eq_norm_sq hp (hdiff_lp n), hdiff_toLp,
        ← pow_mul]
    simp_rw [heq]
    simpa [show (2 * p : ℕ) ≠ 0 by omega] using ((hL_tend.sub_const L).norm.pow (2 * p))
  have ht2 : Tendsto (fun n ↦ ∫ ω, (Z n ω t x - (L : Ω → ℝ) ω) ^ 2 ∂μ) atTop (𝓝 0) := by
    have hbound : ∀ n : ℕ, ∫ ω, (Z n ω t x - (L : Ω → ℝ) ω) ^ 2 ∂μ ≤
        ‖(hZ_memLp n hp t x).toLp _ - L‖ ^ 2 := fun n ↦ by
      rw [← lpSqNorm_one μ, ← hdiff_toLp n, ← lpSqNorm_eq_norm_sq hp (hdiff_lp n)]
      exact lpSqNorm_mono_exp le_rfl hp (hdiff_lp n)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (hL_tend.sub_const L).norm.pow 2)
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hbound
  have hL_norm : ‖L‖ ≤ (∑' k : ℕ, nwMaj α lam T p k) * lineHeatKernel α t.1 x :=
    le_of_tendsto hL_tend.norm (Eventually.of_forall hz_norm_le)
  refine ⟨L, hmemL, ht2p, ht2, ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · have htoL : hmemL.toLp (L : Ω → ℝ) = L := Lp.ext hmemL.coeFn_toLp
    rw [integral_abs_pow_eq_lpSqNorm_pow hp, lpSqNorm_eq_norm_sq hp hmemL, htoL, ← pow_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) hL_norm _).trans_eq (mul_pow _ _ _)
  · rw [lpSqNorm_eq_norm_sq hp (hdiff_lp n), hdiff_toLp]
    exact (pow_le_pow_left₀ (norm_nonneg _) (htail_le n) 2).trans_eq (mul_pow _ _ _)
  · rw [lpSqNorm_eq_norm_sq hp (hZ_memLp n hp t x)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hz_norm_le n) 2).trans_eq (mul_pow _ _ _)

private lemma nwPicard_kolmogorov_limit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ} {α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : ℕ → Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZ_meas : ∀ n, Measurable (Z n))
    (hZ_pred : ∀ n (t : Ioc (0 : ℝ) T) (x : ℝ),
      IsLinePredictableWalshIntegrand μ ℱ T (lineNarrowWedgeMildIntegrand α lam (Z n) t x))
    (hZ_step : ∀ n (t : Ioc (0 : ℝ) T) (x : ℝ),
      (fun ω ↦ Z (n + 1) ω t x) =ᵐ[μ]
        fun ω ↦ lineHeatKernel α t.1 x + J (lineNarrowWedgeMildIntegrand α lam (Z n) t x) ω)
    {M₆ : ℝ} (hM₆ : 0 ≤ M₆)
    (hZ_12 : ∀ n (s : Ioc (0 : ℝ) T) (y : ℝ),
      MemLp (fun ω ↦ Z n ω s y) ((2 * 6 : ℕ) : ℝ≥0∞) μ ∧
      lpSqNorm μ 6 (fun ω ↦ Z n ω s y) ≤ M₆ * lineHeatKernel α s.1 y ^ 2)
    {X_lim : ℝ → ℝ → Ω → ℝ}
    (hX_lp : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), MemLp (X_lim t.1 x) ((2 * 6 : ℕ) : ℝ≥0∞) μ)
    (hX_tend : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      Tendsto (fun n ↦ ∫ ω, |Z n ω t x - X_lim t.1 x ω| ^ (2 * 6) ∂μ) atTop (𝓝 0)) :
    ∃ Z_sol : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)),
      Measurable Z_sol ∧
      ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), (fun ω ↦ Z_sol ω t x) =ᵐ[μ] X_lim t.1 x := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  have : Fact (1 ≤ ((2 * 6 : ℕ) : ℝ≥0∞)) := ⟨by norm_num⟩
  let Y_lim : ℝ → ℝ → Ω → ℝ := fun t x ω ↦
    if ht : t ∈ Ioc 0 T then X_lim t x ω - lineHeatKernel α t x else 0
  have hY_eq : ∀ {t : ℝ} (ht : t ∈ Ioc 0 T) (x : ℝ),
      Y_lim t x = fun ω ↦ X_lim t x ω - lineHeatKernel α t x :=
    fun ht x ↦ by ext ω; exact dite_eq_left ht
  have hY_lp12 : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), MemLp (Y_lim t.1 x) ((2 * 6 : ℕ) : ℝ≥0∞) μ :=
    fun t x ↦ by rw [hY_eq t.2 x]; exact (hX_lp t x).sub (memLp_const _)
  have hY_meas : ∀ t ∈ Ioc 0 T, ∀ x : ℝ, AEStronglyMeasurable (Y_lim t x) μ := fun t ht x ↦
    (hY_lp12 ⟨t, ht⟩ x).aestronglyMeasurable
  have hY_hint : ∀ k : ℕ, ∀ t₁ ∈ Icc (T / ((k : ℝ) + 2)) T, ∀ t₂ ∈ Icc (T / ((k : ℝ) + 2)) T,
      ∀ x₁ ∈ Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ),
      ∀ x₂ ∈ Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ),
        Integrable (fun ω ↦ |Y_lim t₁ x₁ ω - Y_lim t₂ x₂ ω| ^ (12 : ℝ)) μ := by
    intro k t₁ ht₁ t₂ ht₂ x₁ _ x₂ _
    have hε : 0 < T / ((k : ℝ) + 2) := div_pos hT (by positivity)
    have hsub : MemLp (fun ω ↦ Y_lim t₁ x₁ ω - Y_lim t₂ x₂ ω) ((2 * 6 : ℕ) : ℝ≥0∞) μ :=
      (hY_lp12 ⟨t₁, ⟨hε.trans_le ht₁.1, ht₁.2⟩⟩ x₁).sub
        (hY_lp12 ⟨t₂, ⟨hε.trans_le ht₂.1, ht₂.2⟩⟩ x₂)
    simpa only [show (12 : ℝ) = ((2 * 6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
      integrable_abs_pow_two_mul (by norm_num) hsub
  have hY_hmom : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t₁ ∈ Icc (T / ((k : ℝ) + 2)) T, ∀ t₂ ∈ Icc (T / ((k : ℝ) + 2)) T,
      ∀ x₁ ∈ Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ),
      ∀ x₂ ∈ Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ),
        ∫ ω, |Y_lim t₁ x₁ ω - Y_lim t₂ x₂ ω| ^ (12 : ℝ) ∂μ ≤
          C * (|t₁ - t₂| ^ (3 : ℝ) + |x₁ - x₂| ^ (6 : ℝ)) := by
    intro k
    obtain ⟨C, hC, hbound⟩ :=
      exists_kolmogorov_increment_bound_lineNarrowWedgeMildIntegrand hα hT hJ hM₆ k
    refine ⟨C, hC, fun t₁ ht₁ t₂ ht₂ x₁ hx₁ x₂ hx₂ ↦ ?_⟩
    have hε : 0 < T / ((k : ℝ) + 2) := div_pos hT (by positivity)
    let τ₁ : Ioc (0 : ℝ) T := ⟨t₁, ⟨hε.trans_le ht₁.1, ht₁.2⟩⟩
    let τ₂ : Ioc (0 : ℝ) T := ⟨t₂, ⟨hε.trans_le ht₂.1, ht₂.2⟩⟩
    let L₁ := (hX_lp τ₁ x₁).toLp (X_lim τ₁.1 x₁); let L₂ := (hX_lp τ₂ x₂).toLp (X_lim τ₂.1 x₂)
    let c₁ := (memLp_const (lineHeatKernel α t₁ x₁) : MemLp _ ((2 * 6 : ℕ) : ℝ≥0∞) μ).toLp _
    let c₂ := (memLp_const (lineHeatKernel α t₂ x₂) : MemLp _ ((2 * 6 : ℕ) : ℝ≥0∞) μ).toLp _
    let d_n : ℕ → Lp ℝ ((2 * 6 : ℕ) : ℝ≥0∞) μ := fun n ↦
      ((hZ_12 (n + 1) τ₁ x₁).1.toLp _ - c₁) - ((hZ_12 (n + 1) τ₂ x₂).1.toLp _ - c₂)
    let d_lim : Lp ℝ ((2 * 6 : ℕ) : ℝ≥0∞) μ := (L₁ - c₁) - (L₂ - c₂)
    have hL_tend : ∀ (τ : Ioc (0 : ℝ) T) (x : ℝ),
        Tendsto (fun n ↦ (hZ_12 n τ x).1.toLp (fun ω ↦ Z n ω τ x)) atTop
          (𝓝 ((hX_lp τ x).toLp (X_lim τ.1 x))) := fun τ x ↦ by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsub_eq : ∀ n, ‖(hZ_12 n τ x).1.toLp (fun ω ↦ Z n ω τ x) -
          (hX_lp τ x).toLp (X_lim τ.1 x)‖ =
          Real.sqrt ((∫ ω, |Z n ω τ x - X_lim τ.1 x ω| ^ (2 * 6) ∂μ) ^ (1 / (6 : ℝ))) :=
        fun n ↦ by
          have hmem : MemLp (fun ω ↦ Z n ω τ x - X_lim τ.1 x ω) ((2 * 6 : ℕ) : ℝ≥0∞) μ :=
            (hZ_12 n τ x).1.sub (hX_lp τ x)
          have hto : (hZ_12 n τ x).1.toLp (fun ω ↦ Z n ω τ x) -
              (hX_lp τ x).toLp (X_lim τ.1 x) =
              hmem.toLp (fun ω ↦ Z n ω τ x - X_lim τ.1 x ω) :=
            (MemLp.toLp_sub (hZ_12 n τ x).1 (hX_lp τ x)).symm
          rw [hto, ← Real.sqrt_sq (norm_nonneg _),
            ← lpSqNorm_eq_norm_sq (p := 6) (by norm_num) hmem]; rfl
      simp_rw [hsub_eq]
      have ht_rpow : Tendsto (fun n ↦ (∫ ω, |Z n ω τ x - X_lim τ.1 x ω| ^ (2 * 6) ∂μ) ^
          (1 / (6 : ℝ))) atTop (𝓝 0) := by
        simpa [Real.zero_rpow] using
          (hX_tend τ x).rpow_const (p := 1 / (6 : ℝ)) (Or.inr (by positivity))
      simpa [Real.sqrt_zero] using ht_rpow.sqrt
    have hd_tend : Tendsto d_n atTop (𝓝 d_lim) :=
      (((hL_tend τ₁ x₁).comp (tendsto_add_atTop_nat 1)).sub_const c₁).sub
        (((hL_tend τ₂ x₂).comp (tendsto_add_atTop_nat 1)).sub_const c₂)
    have hnorm_lim : ‖d_lim‖ ^ 12 = ∫ ω, |Y_lim t₁ x₁ ω - Y_lim t₂ x₂ ω| ^ (12 : ℝ) ∂μ := by
      have hae : (d_lim : Ω → ℝ) =ᵐ[μ] fun ω ↦ Y_lim t₁ x₁ ω - Y_lim t₂ x₂ ω := by
        filter_upwards [Lp.coeFn_sub (L₁ - c₁) (L₂ - c₂), Lp.coeFn_sub L₁ c₁, Lp.coeFn_sub L₂ c₂,
          (hX_lp τ₁ x₁).coeFn_toLp, (hX_lp τ₂ x₂).coeFn_toLp,
          (memLp_const (lineHeatKernel α t₁ x₁) : MemLp _ ((2 * 6 : ℕ) : ℝ≥0∞) μ).coeFn_toLp,
          (memLp_const (lineHeatKernel α t₂ x₂) : MemLp _ ((2 * 6 : ℕ) : ℝ≥0∞) μ).coeFn_toLp]
          with ω h0 h1 h2 hl1 hl2 hc1 hc2
        simp only [Pi.sub_apply] at h0 h1 h2
        rw [h0, h1, h2, hl1, hl2, hc1, hc2, hY_eq τ₁.2 x₁, hY_eq τ₂.2 x₂]
      have hdiff_lp : MemLp (fun ω ↦ Y_lim t₁ x₁ ω - Y_lim t₂ x₂ ω) ((2 * 6 : ℕ) : ℝ≥0∞) μ :=
        (hY_lp12 τ₁ x₁).sub (hY_lp12 τ₂ x₂)
      rw [show d_lim = hdiff_lp.toLp _ from Lp.ext (hae.trans hdiff_lp.coeFn_toLp.symm),
        show (12 : ℕ) = 2 * 6 from rfl, pow_mul,
        ← lpSqNorm_eq_norm_sq (p := 6) (by norm_num) hdiff_lp,
        ← integral_abs_pow_eq_lpSqNorm_pow (p := 6) (by norm_num)]
      norm_num
    have hstep_le : ∀ n : ℕ, ‖d_n n‖ ^ 12 ≤ C * (|t₁ - t₂| ^ (3 : ℝ) + |x₁ - x₂| ^ (6 : ℝ)) := by
      intro n
      have h1 : MemLp (fun ω ↦ (Z (n + 1) ω τ₁ x₁ - lineHeatKernel α t₁ x₁) -
            (Z (n + 1) ω τ₂ x₂ - lineHeatKernel α t₂ x₂)) ((2 * 6 : ℕ) : ℝ≥0∞) μ :=
        ((hZ_12 (n + 1) τ₁ x₁).1.sub (memLp_const _)).sub
          ((hZ_12 (n + 1) τ₂ x₂).1.sub (memLp_const _))
      have hto : d_n n = h1.toLp _ := by
        refine Lp.ext ?_
        filter_upwards [Lp.coeFn_sub ((hZ_12 (n + 1) τ₁ x₁).1.toLp _ - c₁)
            ((hZ_12 (n + 1) τ₂ x₂).1.toLp _ - c₂),
          Lp.coeFn_sub ((hZ_12 (n + 1) τ₁ x₁).1.toLp _) c₁,
          Lp.coeFn_sub ((hZ_12 (n + 1) τ₂ x₂).1.toLp _) c₂,
          (hZ_12 (n + 1) τ₁ x₁).1.coeFn_toLp, (hZ_12 (n + 1) τ₂ x₂).1.coeFn_toLp,
          (memLp_const (lineHeatKernel α t₁ x₁) : MemLp _ ((2 * 6 : ℕ) : ℝ≥0∞) μ).coeFn_toLp,
          (memLp_const (lineHeatKernel α t₂ x₂) : MemLp _ ((2 * 6 : ℕ) : ℝ≥0∞) μ).coeFn_toLp,
          h1.coeFn_toLp] with ω h0 h1a h2a hz1 hz2 hc1 hc2 ht
        simp only [Pi.sub_apply] at h0 h1a h2a; rw [h0, h1a, h2a, hz1, hz2, hc1, hc2, ht]
      rw [hto, show (12 : ℕ) = 2 * 6 from rfl, pow_mul,
        ← lpSqNorm_eq_norm_sq (p := 6) (by norm_num) h1,
        ← integral_abs_pow_eq_lpSqNorm_pow (p := 6) (by norm_num)]
      have hae : (fun ω ↦ |(Z (n + 1) ω τ₁ x₁ - lineHeatKernel α t₁ x₁) -
            (Z (n + 1) ω τ₂ x₂ - lineHeatKernel α t₂ x₂)| ^ (2 * 6)) =ᵐ[μ]
          fun ω ↦ |J (lineNarrowWedgeMildIntegrand α lam (Z n) τ₁ x₁) ω -
            J (lineNarrowWedgeMildIntegrand α lam (Z n) τ₂ x₂) ω| ^ (12 : ℝ) := by
        filter_upwards [hZ_step n τ₁ x₁, hZ_step n τ₂ x₂] with ω ha hb
        rw [ha, hb, show (12 : ℝ) = ((2 * 6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        dsimp only [τ₁, τ₂]; congr 1; ring_nf
      rw [integral_congr_ae hae]
      exact hbound (hZ_meas n) (hZ_pred n) (hZ_12 n) ht₁ ht₂ x₁ hx₁ x₂ hx₂
    rw [← hnorm_lim]; exact le_of_tendsto (hd_tend.norm.pow 12) (Eventually.of_forall hstep_le)
  obtain ⟨N_lim, hN_meas, hN_ae⟩ := exists_measurable_continuous_modification_Ioc
    hT (p := 12) (q₁ := 3) (q₂ := 6) (by norm_num) (by norm_num) (by norm_num)
    hY_meas hY_hint hY_hmom
  refine ⟨fun ω ↦ lineNarrowWedgeCaloricPath α T + N_lim ω,
    measurable_add_const_Ioc hN_meas _, fun t x ↦ ?_⟩
  filter_upwards [hN_ae t x] with ω hω
  change lineNarrowWedgeCaloricPath α T t x + N_lim ω t x = _
  rw [lineNarrowWedgeCaloricPath_apply hα, hω, hY_eq t.2 x]; ring

private lemma nwPicard_exists_limit_of_iterates {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ} {α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    (Z : ℕ → Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)))
    (hZ0 : Z 0 = fun _ ↦ lineNarrowWedgeCaloricPath α T)
    (hZ_it : ∀ n : ℕ, IsNarrowWedgePicardIterate μ ℱ T α (Z n))
    (hZ_pred : ∀ n (t : Ioc (0 : ℝ) T) (x : ℝ),
      IsLinePredictableWalshIntegrand μ ℱ T (lineNarrowWedgeMildIntegrand α lam (Z n) t x))
    (hZ_step : ∀ n (t : Ioc (0 : ℝ) T) (x : ℝ),
      (fun ω ↦ Z (n + 1) ω t x) =ᵐ[μ]
        fun ω ↦ lineHeatKernel α t.1 x + J (lineNarrowWedgeMildIntegrand α lam (Z n) t x) ω)
    (hZ_memLp : ∀ n {p : ℕ}, 1 ≤ p → ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      MemLp (fun ω ↦ Z n ω t x) ((2 * p : ℕ) : ℝ≥0∞) μ)
    (hdiff_bound : ∀ (k : ℕ) {p : ℕ}, 1 ≤ p → ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      MemLp (fun ω ↦ Z (k + 1) ω t x - Z k ω t x) ((2 * p : ℕ) : ℝ≥0∞) μ ∧
      lpSqNorm μ p (fun ω ↦ Z (k + 1) ω t x - Z k ω t x) ≤
        nwGammaCoeff α lam p (k + 1) t.1 * lineHeatKernel α t.1 x ^ 2) :
    ∃ Z_sol : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)),
      IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z_sol ∧
      ∀ p : ℕ, 1 ≤ p → ∃ C_p ≥ (0 : ℝ), ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
        MemLp (fun ω ↦ Z_sol ω t x) (2 * p) μ ∧
        ∫ ω, |Z_sol ω t x| ^ (2 * p) ∂μ ≤ C_p * lineHeatKernel α t.1 x ^ (2 * p) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  have hconv : ∀ (p : ℕ) (hp : 1 ≤ p) (t : Ioc (0 : ℝ) T) (x : ℝ),
      ∃ L : Ω → ℝ, MemLp L ((2 * p : ℕ) : ℝ≥0∞) μ ∧
        Tendsto (fun n ↦ ∫ ω, |Z n ω t x - L ω| ^ (2 * p) ∂μ) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ∫ ω, (Z n ω t x - L ω) ^ 2 ∂μ) atTop (𝓝 0) ∧
        ∫ ω, |L ω| ^ (2 * p) ∂μ ≤
          (∑' k : ℕ, nwMaj α lam T p k) ^ (2 * p) * lineHeatKernel α t.1 x ^ (2 * p) ∧
        (∀ n : ℕ, lpSqNorm μ p (fun ω ↦ Z n ω t x - L ω) ≤
          (∑' k : ℕ, nwMaj α lam T p (n + 1 + k)) ^ 2 * lineHeatKernel α t.1 x ^ 2) ∧
        ∀ n : ℕ, lpSqNorm μ p (fun ω ↦ Z n ω t x) ≤
          (∑' k : ℕ, nwMaj α lam T p k) ^ 2 * lineHeatKernel α t.1 x ^ 2 :=
    fun _ hp t x ↦ nwPicard_lp_converge hα hT hZ0 hZ_memLp hdiff_bound hp t x
  choose L_lim hL_mem hL_t2p hL_t2 hL_bd hL_tail hZ_bd using hconv
  let X_lim : ℝ → ℝ → Ω → ℝ := fun t x ω ↦
    if ht : t ∈ Ioc 0 T then L_lim 1 le_rfl ⟨t, ht⟩ x ω else 0
  have hX_lim_eq : ∀ {t : ℝ} (ht : t ∈ Ioc 0 T) (x : ℝ),
      X_lim t x = L_lim 1 le_rfl ⟨t, ht⟩ x := fun ht x ↦ by ext ω; exact dite_eq_left ht
  have hL_ae_X : ∀ {p : ℕ} (hp : 1 ≤ p) (t : Ioc (0 : ℝ) T) (x : ℝ),
      L_lim p hp t x =ᵐ[μ] X_lim t.1 x := fun {p} hp t x ↦ by
    rw [hX_lim_eq t.2 x]
    exact ae_eq_of_tendsto_integral_sq (fun n ↦ memLp_two_of_two_mul hp (hZ_memLp n hp t x))
      (memLp_two_of_two_mul hp (hL_mem p hp t x))
      (memLp_two_of_two_mul le_rfl (hL_mem 1 le_rfl t x))
      (hL_t2 p hp t x) (hL_t2 1 le_rfl t x)
  have hZ_12 : ∀ n (s : Ioc (0 : ℝ) T) (y : ℝ),
      MemLp (fun ω ↦ Z n ω s y) ((2 * 6 : ℕ) : ℝ≥0∞) μ ∧
      lpSqNorm μ 6 (fun ω ↦ Z n ω s y) ≤
        (∑' k : ℕ, nwMaj α lam T 6 k) ^ 2 * lineHeatKernel α s.1 y ^ 2 :=
    fun n s y ↦ ⟨hZ_memLp n (by norm_num) s y, hZ_bd 6 (by norm_num) s y n⟩
  have hX_lp6 : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), MemLp (X_lim t.1 x) ((2 * 6 : ℕ) : ℝ≥0∞) μ :=
    fun t x ↦ (hL_mem 6 (by norm_num) t x).ae_eq (hL_ae_X (p := 6) (by norm_num) t x)
  have hX_t12 : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      Tendsto (fun n ↦ ∫ ω, |Z n ω t x - X_lim t.1 x ω| ^ (2 * 6) ∂μ) atTop (𝓝 0) := by
    intro t x
    have hae : ∀ n, (fun ω ↦ |Z n ω t x - X_lim t.1 x ω| ^ (2 * 6)) =ᵐ[μ]
        fun ω ↦ |Z n ω t x - L_lim 6 (by norm_num) t x ω| ^ (2 * 6) := fun n ↦ by
      filter_upwards [hL_ae_X (p := 6) (by norm_num) t x] with ω hω; rw [hω]
    simp_rw [integral_congr_ae (hae _)]
    exact hL_t2p 6 (by norm_num) t x
  obtain ⟨Z_sol, hZ_sol_meas, hZ_sol_ae⟩ := nwPicard_kolmogorov_limit hα hT hJ
    (fun n ↦ (hZ_it n).1) hZ_pred hZ_step (sq_nonneg _) hZ_12 hX_lp6 hX_t12
  have hZ_sol_ae_p : ∀ {p : ℕ} (hp : 1 ≤ p) (t : Ioc (0 : ℝ) T) (x : ℝ),
      (fun ω ↦ Z_sol ω t x) =ᵐ[μ] L_lim p hp t x := fun hp t x ↦
    (hZ_sol_ae t x).trans (hL_ae_X hp t x).symm
  have hZ_sol_env : ∀ p : ℕ, 1 ≤ p → ∃ C_p ≥ (0 : ℝ), ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      MemLp (fun ω ↦ Z_sol ω t x) (2 * p) μ ∧
      ∫ ω, |Z_sol ω t x| ^ (2 * p) ∂μ ≤ C_p * lineHeatKernel α t.1 x ^ (2 * p) := by
    intro p hp
    refine ⟨(∑' k : ℕ, nwMaj α lam T p k) ^ (2 * p),
      pow_nonneg (tsum_nonneg fun k ↦ nwMaj_nonneg α lam T p k hT.le) _, fun t x ↦ ?_⟩
    have hae := hZ_sol_ae_p hp t x
    refine ⟨by simpa only [Nat.cast_mul, Nat.cast_ofNat] using (hL_mem p hp t x).ae_eq hae.symm, ?_⟩
    rw [integral_congr_ae (hae.mono fun ω hω ↦ congrArg (fun r ↦ |r| ^ (2 * p)) hω)]
    exact hL_bd p hp t x
  have hZ_sol_L2_tend : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      Tendsto (fun n ↦ ∫ ω, (Z n ω t x - Z_sol ω t x) ^ 2 ∂μ) atTop (𝓝 0) := fun t x ↦ by
    have heq : ∀ n, ∫ ω, (Z n ω t x - Z_sol ω t x) ^ 2 ∂μ =
        ∫ ω, (Z n ω t x - L_lim 1 le_rfl t x ω) ^ 2 ∂μ := fun n ↦
      integral_congr_ae ((hZ_sol_ae_p le_rfl t x).mono fun ω hω ↦
        congrArg (fun r ↦ (Z n ω t x - r) ^ 2) hω)
    simp_rw [heq]; exact hL_t2 1 le_rfl t x
  obtain ⟨M₁, hM₁, hZ_sol_2⟩ := hZ_sol_env 1 le_rfl
  have hZ_sol_sq : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), MemLp (fun ω ↦ Z_sol ω t x) 2 μ ∧
      ∫ ω, (Z_sol ω t x) ^ 2 ∂μ ≤ M₁ * lineHeatKernel α t.1 x ^ 2 :=
    fun t x ↦ by simpa [sq_abs] using hZ_sol_2 t x
  have hZ_sol_ad : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      ∃ Y, Measurable[ℱ t.1] Y ∧ (fun ω ↦ Z_sol ω t x) =ᵐ[μ] Y := fun t x ↦
    exists_adapted_of_tendsto_L2_sub (fun n ↦ by simpa using hZ_memLp n le_rfl t x)
      (hZ_sol_sq t x).1 (hZ_sol_L2_tend t x) (fun n ↦ (hZ_it n).2.1 t x)
  have hZ_sol_pred : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      IsLinePredictableWalshIntegrand μ ℱ T (lineNarrowWedgeMildIntegrand α lam Z_sol t x) :=
    fun t x ↦ isLinePredictableWalshIntegrand_lineNarrowWedgeMildIntegrand hα hZ_sol_meas
      hZ_sol_ad hM₁ hZ_sol_sq t x
  refine ⟨Z_sol, ⟨hZ_sol_meas, hZ_sol_ad, ⟨M₁, hM₁, hZ_sol_sq⟩, fun t x ↦
      ⟨hZ_sol_pred t x, ?_⟩⟩, hZ_sol_env⟩
  have hZ_diff_L2 : ∀ (n : ℕ) (s : Ioc (0 : ℝ) T) (y : ℝ),
      MemLp (fun ω ↦ Z n ω s y - Z_sol ω s y) ((2 * 1 : ℕ) : ℝ≥0∞) μ ∧
      lpSqNorm μ 1 (fun ω ↦ Z n ω s y - Z_sol ω s y) ≤
        (∑' k : ℕ, nwMaj α lam T 1 (n + 1 + k)) ^ 2 * lineHeatKernel α s.1 y ^ 2 := by
    intro n s y
    refine ⟨(hZ_memLp n le_rfl s y).sub (by simpa using (hZ_sol_sq s y).1), ?_⟩
    rw [lpSqNorm_congr_ae 1 ((hZ_sol_ae_p le_rfl s y).mono fun ω hω ↦
      congrArg (fun r ↦ Z n ω s y - r) hω)]
    exact hL_tail 1 le_rfl s y n
  have hJ_tend : Tendsto (fun n : ℕ ↦ ∫ ω,
      (Z (n + 1) ω t x - (lineHeatKernel α t.1 x +
        J (lineNarrowWedgeMildIntegrand α lam Z_sol t x) ω)) ^ 2 ∂μ) atTop (𝓝 0) := by
    have hle : ∀ n : ℕ, ∫ ω, (Z (n + 1) ω t x - (lineHeatKernel α t.1 x +
          J (lineNarrowWedgeMildIntegrand α lam Z_sol t x) ω)) ^ 2 ∂μ ≤
        nwKernelConst α lam 1 * ((∑' k : ℕ, nwMaj α lam T 1 (n + 1 + k)) ^ 2 *
          (Real.pi * Real.sqrt T)) * lineHeatKernel α t.1 x ^ 2 := fun n ↦ by
      let ΔU : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) := fun ω ↦ Z n ω - Z_sol ω
      have hH_eq : lineNarrowWedgeMildIntegrand α lam (Z n) t x -
          lineNarrowWedgeMildIntegrand α lam Z_sol t x =
          lineNarrowWedgeMildIntegrand α lam ΔU t x :=
        lineNarrowWedgeMildIntegrand_sub α lam (Z n) Z_sol t x
      have hΔH_pred : IsLinePredictableWalshIntegrand μ ℱ T
          (lineNarrowWedgeMildIntegrand α lam ΔU t x) := by
        rw [← hH_eq]; exact isLinePredictableWalshIntegrand_sub (hZ_pred n t x) (hZ_sol_pred t x)
      let R_n : ℝ := (∑' k : ℕ, nwMaj α lam T 1 (n + 1 + k)) ^ 2
      obtain ⟨_, hJ_norm⟩ := memLp_and_lpNorm_walsh_lineNarrowWedgeMildIntegrand hα hJ
        ((hZ_it n).1.sub hZ_sol_meas) (p := 1) le_rfl (fun _ _ ↦ sq_nonneg _)
        (fun s hs ↦ integrableOn_sqrt_volterra_const hs.1 R_n) (hZ_diff_L2 n) hΔH_pred
      have hae : (fun ω ↦ Z (n + 1) ω t x - (lineHeatKernel α t.1 x +
            J (lineNarrowWedgeMildIntegrand α lam Z_sol t x) ω)) =ᵐ[μ]
          J (lineNarrowWedgeMildIntegrand α lam ΔU t x) := by
        filter_upwards [hZ_step n t x,
          IsLineWalshIntegralFor.map_sub hJ (hZ_pred n t x) (hZ_sol_pred t x)]
          with ω h1 hsub
        have hsub' : J (lineNarrowWedgeMildIntegrand α lam (Z n) t x) ω -
            J (lineNarrowWedgeMildIntegrand α lam Z_sol t x) ω =
            J (lineNarrowWedgeMildIntegrand α lam ΔU t x) ω := by rw [← hH_eq]; exact hsub.symm
        rw [h1]; linarith
      rw [← lpSqNorm_one μ, lpSqNorm_congr_ae 1 hae]
      have hI_le : ∫ s in Ioc 0 t.1, Real.sqrt (t.1 / ((t.1 - s) * s)) * R_n ≤
          R_n * (Real.pi * Real.sqrt T) := by
        rw [integral_mul_const, integral_sqrt_volterra_one t.2.1, mul_comm _ R_n]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt t.2.2) Real.pi_pos.le) (sq_nonneg _)
      exact hJ_norm.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hI_le (nwKernelConst_nonneg hα lam 1)) (sq_nonneg _))
    have ht0 : Tendsto (fun n : ℕ ↦ nwKernelConst α lam 1 *
        ((∑' k : ℕ, nwMaj α lam T 1 (n + 1 + k)) ^ 2 * (Real.pi * Real.sqrt T)) *
        lineHeatKernel α t.1 x ^ 2) atTop (𝓝 0) := by
      simpa using (((tsum_tail_tendsto_zero (summable_nwMaj α lam T hT.le 1)).pow 2).mul_const
        (Real.pi * Real.sqrt T)).const_mul (nwKernelConst α lam 1) |>.mul_const
        (lineHeatKernel α t.1 x ^ 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht0
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hle
  exact ae_eq_of_tendsto_integral_sq
    (fun n ↦ by simpa using hZ_memLp (n + 1) le_rfl t x)
    (hZ_sol_sq t x).1 ((memLp_const _).add (hJ.isometry _ (hZ_sol_pred t x)).1)
    ((hZ_sol_L2_tend t x).comp (tendsto_add_atTop_nat 1)) hJ_tend

end PicardHelpers

/-- **Global Existence and All-`L^{2p}` Gaussian Moment Envelopes for the Narrow-Wedge (`δ₀`)
Mild SHE**: for any $\alpha > 0$, $T > 0$, $\lambda \in \mathbb{R}$, and any whole-line Walsh
integral `(W, J)` satisfying `IsLineWalshIntegralFor μ ℱ T W J`, there exists a Borel-measurable
`C(Ioc 0 T, C(ℝ, ℝ))`-valued process `Z` solving `IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z`
and satisfying $\mathbb{E}[|Z(t, x)|^{2p}] \le C_p G_\alpha(t, x)^{2p}$ for every integer
$p \ge 1$, $t \in (0, T]$, and $x \in \mathbb{R}$. -/
theorem exists_isNarrowWedgeMildSheSolution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    {α : ℝ} (hα : 0 < α) (hT : 0 < T) (hJ : IsLineWalshIntegralFor μ ℱ T W J) (lam : ℝ) :
    ∃ Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)),
      IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z ∧
      ∀ p : ℕ, 1 ≤ p → ∃ C_p ≥ (0 : ℝ), ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
        MemLp (fun ω ↦ Z ω t x) (2 * p) μ ∧
        ∫ ω, |Z ω t x| ^ (2 * p) ∂μ ≤ C_p * lineHeatKernel α t.1 x ^ (2 * p) := by
  classical
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let P_rec : ℕ → { U : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) //
      IsNarrowWedgePicardIterate μ ℱ T α U } :=
    Nat.rec ⟨fun _ ↦ lineNarrowWedgeCaloricPath α T, isNarrowWedgePicardIterate_zero ℱ hα⟩
      fun _ U ↦
        let ex := exists_picard_step (lam := lam) hα hT hJ U.2
        ⟨ex.choose, ex.choose_spec.1⟩
  let Z : ℕ → Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) := fun n ↦ (P_rec n).1
  have hZ_it : ∀ n : ℕ, IsNarrowWedgePicardIterate μ ℱ T α (Z n) := fun n ↦ (P_rec n).2
  have hZ_pred : ∀ n (t : Ioc (0 : ℝ) T) (x : ℝ),
      IsLinePredictableWalshIntegrand μ ℱ T (lineNarrowWedgeMildIntegrand α lam (Z n) t x) :=
    fun n t x ↦ ((exists_picard_step (lam := lam) hα hT hJ (P_rec n).2).choose_spec.2 t x).1
  have hZ_step : ∀ n (t : Ioc (0 : ℝ) T) (x : ℝ),
      (fun ω ↦ Z (n + 1) ω t x) =ᵐ[μ]
        fun ω ↦ lineHeatKernel α t.1 x + J (lineNarrowWedgeMildIntegrand α lam (Z n) t x) ω :=
    fun n t x ↦ ((exists_picard_step (lam := lam) hα hT hJ (P_rec n).2).choose_spec.2 t x).2
  have hZ_memLp : ∀ n {p : ℕ}, 1 ≤ p → ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      MemLp (fun ω ↦ Z n ω t x) ((2 * p : ℕ) : ℝ≥0∞) μ := fun n {p} hp t x ↦
    ((hZ_it n).2.2 p hp).choose_spec.2 t x |>.1
  have hdiff_bound := nwPicard_diff_bound hα hJ (fun n ↦ (hZ_it n).1) rfl hZ_pred hZ_step
  exact nwPicard_exists_limit_of_iterates hα hT hJ Z rfl hZ_it hZ_pred hZ_step hZ_memLp hdiff_bound

/-- **Universe-Polymorphic Canonical Existence for Narrow-Wedge (`δ₀`) Mild SHE**: for every
$\alpha > 0$, $\lambda \in \mathbb{R}$, $T > 0$, and universe $u$, there exists a probability space
$(\Omega : \mathrm{Type}\ u, \mu)$ with filtration $\mathcal{F}$, space-time white noise $W$,
Walsh integral $J$ satisfying `IsLineWalshIntegralFor μ ℱ T W J`, and a narrow-wedge mild SHE
solution $Z$ satisfying `IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z`. -/
theorem exists_canonical_isNarrowWedgeMildSheSolution.{u} (α lam T : ℝ)
    (hα : 0 < α) (hT : 0 < T) :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (ℱ : Filtration ℝ mΩ)
      (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ)
      (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))),
      IsLineWalshIntegralFor μ ℱ T W J ∧ IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z := by
  obtain ⟨Ω, _, mΩ, μ, ℱ, W, J, hJ⟩ := exists_canonical_isLineWalshIntegralFor.{u} T
  obtain ⟨Z, hZ, _⟩ := exists_isNarrowWedgeMildSheSolution hα hT hJ lam
  exact ⟨Ω, mΩ, μ, ℱ, W, J, Z, hJ, hZ⟩

/-- **standard Lean axioms Zero-Coupling Uniqueness Witness**: at $\lambda = 0$, every
narrow-wedge mild SHE
solution $Z$ agrees $\mu$-almost surely as a `C(Ioc 0 T, C(ℝ, ℝ))`-valued random path with the
deterministic narrow-wedge caloric trajectory `lineNarrowWedgeCaloricPath α T`. -/
theorem isNarrowWedgeMildSheSolution_zero_coupling_ae_eq
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    {α : ℝ} (hα : 0 < α) (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsNarrowWedgeMildSheSolution μ ℱ T J α 0 Z) :
    Z =ᵐ[μ] fun _ ↦ lineNarrowWedgeCaloricPath α T := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (Ioc (0 : ℝ) T × ℝ)
  have : Countable D := hD_count.to_subtype
  have hpt : ∀ u : D, ∀ᵐ ω ∂μ, Z ω u.1.1 u.1.2 = lineNarrowWedgeCaloricPath α T u.1.1 u.1.2 := by
    intro u
    filter_upwards [(hZ.mild_eq u.1.1 u.1.2).2, hJ.map_zero_ae_eq] with ω hω h0
    rw [lineNarrowWedgeMildIntegrand_zero_coupling] at hω
    rw [hω, h0, Pi.zero_apply, add_zero, lineNarrowWedgeCaloricPath_apply hα]
  filter_upwards [ae_all_iff.mpr hpt] with ω hω
  exact ContinuousMap.ext fun t ↦ ContinuousMap.ext fun x ↦
    congrFun (Continuous.ext_on hD_dense (ContinuousMap.uncurry (Z ω)).continuous
      (ContinuousMap.uncurry (lineNarrowWedgeCaloricPath α T)).continuous
      (fun u hu ↦ hω ⟨u, hu⟩)) (t, x)

/-- **standard Lean axioms Nontriviality Witness**: canonical `[Nontrivial]` probability-space
realization of
a narrow-wedge mild SHE solution with all-$L^{2p}$ Gaussian envelopes at $\alpha = \lambda = T = 1$.
-/
theorem exists_canonical_isNarrowWedgeMildSheSolution_nontrivial :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
      (ℱ : Filtration ℝ mΩ) (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ)
      (Z : Ω → C(Ioc (0 : ℝ) 1, C(ℝ, ℝ))),
      IsLineWalshIntegralFor μ ℱ 1 W J ∧ IsNarrowWedgeMildSheSolution μ ℱ 1 J 1 1 Z ∧
      ∀ p : ℕ, 1 ≤ p → ∃ C_p ≥ (0 : ℝ), ∀ (t : Ioc (0 : ℝ) 1) (x : ℝ),
        MemLp (fun ω ↦ Z ω t x) (2 * p) μ ∧
        ∫ ω, |Z ω t x| ^ (2 * p) ∂μ ≤ C_p * lineHeatKernel 1 t.1 x ^ (2 * p) := by
  obtain ⟨Ω, hNontriv, mΩ, μ, ℱ, W, J, hJ⟩ := exists_canonical_isLineWalshIntegralFor.{0} 1
  obtain ⟨Z, hZ, hEnv⟩ := exists_isNarrowWedgeMildSheSolution zero_lt_one zero_lt_one hJ 1
  exact ⟨Ω, hNontriv, mΩ, μ, ℱ, W, J, Z, hJ, hZ, hEnv⟩

end ProbabilityTheory.SheCore
