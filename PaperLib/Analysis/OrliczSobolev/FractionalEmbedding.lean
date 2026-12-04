/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OrliczSobolev.FractionalSpace
public import PaperLib.Analysis.Sobolev.FractionalLipschitzEmbedding
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.RieszPotential

/-!
# Fractional Orlicz–Sobolev Embeddings and Nonlocal Strong Positivity

Under standard Lean axioms, this module establishes bounded-domain continuous embeddings from
Orlicz and fractional Orlicz–Sobolev spaces `FractionalOrliczSobolev s Φ Ω` ($W^{s,\Phi}(\Omega)$)
into power-law Lebesgue and fractional Sobolev spaces `Lp` and `WspSpace φm s' Ω` (`s' < s`)
under Simonenko scaling bounds `HasScalingBounds Φ φm φp` (`1 ≤ φm ≤ φp`), deduces compact
Rellich--Kondrachov / Morrey embeddings `W^{s,\Phi}(\Omega) \to L^q(\Omega)` on bounded Lipschitz
domains in `WithLp 2 (ℝ × E₀)` and `EuclideanSpace ℝ (Fin d)` across the subcritical-gain range
`(φm)⁻¹ < q⁻¹ + s' / dim E` together with weak-to-strong sequential convergence corollaries, proves
the nonlocal strong positivity principle (`u ≥ 0, u ≠ 0` weak supersolution implies `u > 0` a.e.
in `Ω`), and provides non-vacuity and sharpness witnesses for double-phase $N$-functions.

## Main declarations

* `MeasureTheory.FractionalOrliczSobolev.memLp_of_hasScalingBounds`,
  `MeasureTheory.FractionalOrliczSobolev.eLpNorm_le_luxemburgNorm_of_hasScalingBounds`,
  `MeasureTheory.FractionalOrliczSobolev.orliczToLpCLM`: Orlicz-to-`L^{φm}` continuous embedding.
* `MeasureTheory.FractionalOrliczSobolev.memWsp_of_memFractionalOrliczSobolev`,
  `MeasureTheory.FractionalOrliczSobolev.exists_gagliardoSeminorm_le_fractionalOrliczSeminorm`,
  `MeasureTheory.FractionalOrliczSobolev.toWspSpaceCLM`: continuous embedding
  `W^{s,\Phi}(\Omega) →L[ℝ] W^{s', \varphi^-}(\Omega)` on bounded measurable sets (`s' < s`).
* `MeasureTheory.FractionalOrliczSobolev.exists_compactEmbeddingCLM_of_isLipschitzDomainWith`,
  `MeasureTheory.FractionalOrliczSobolev.exists_compactEmbeddingCLM_of_isBoundedLipschitzDomain`,
  `MeasureTheory.FractionalOrliczSobolev.exists_subseq_weak_and_strong_Lp_tendsto`,
  `MeasureTheory.FractionalOrliczSobolev.exists_subseq_tendsto_integral_rpow`,
  `MeasureTheory.FractionalOrliczSobolev.exists_subseq_ae_tendsto_and_dominated_rpow`:
  subcritical-gain compact embeddings `W^{s,\Phi}(\Omega) →L[ℝ] L^q(\Omega)` and sequential
  compactness corollaries.
* `MeasureTheory.FractionalOrliczSobolev.ae_pos_of_nonneg_ne_zero_weakSupersolution`,
  `MeasureTheory.FractionalOrliczSobolev.ae_pos_of_nonneg_ne_zero_fderiv_totalModular_nonneg`:
  nonlocal strong positivity principle for nonnegative nontrivial weak supersolutions.
* `MeasureTheory.FractionalOrliczSobolev.doublePhaseDensity`,
  `MeasureTheory.FractionalOrliczSobolev.exists_compactEmbeddingCLM_doublePhase_ball3`,
  `MeasureTheory.FractionalOrliczSobolev.exists_nonneg_ne_zero_not_ae_pos_ball_real`: double-phase
  unit-ball compact embedding witness in `ℝ³` and supersolution sharpness witness.
-/

@[expose] public noncomputable section

namespace MeasureTheory

namespace FractionalOrliczSobolev

open Filter Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

local instance instFactOneLeOfRealFoe {p : ℝ} [Fact (1 ≤ p)] : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal Fact.out⟩

/-! ### 1. Bounded-Domain Orlicz-to-`L^{φm}` and Orlicz-to-`W^{s', φm}` Embeddings -/

section OrliczToSobolev

private lemma rpow_div_le_one_add_inv_mul {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {φm φp : ℝ}
    (hφm : 0 ≤ φm) (hφmp : φm ≤ φp) (hsc : HasScalingBounds Φ φm φp) {t c : ℝ}
    (ht : 0 ≤ t) (hc : 0 < c) :
    (t / c) ^ φm ≤ 1 + (Φ 1)⁻¹ * Φ (t / c) := by
  have hΦ1 : 0 < Φ 1 := hΦ.pos_of_ne_zero one_ne_zero
  rcases le_or_gt (t / c) 1 with htc | htc
  · linarith [Real.rpow_le_one (div_nonneg ht hc.le) htc hφm,
      mul_nonneg (inv_nonneg.2 hΦ1.le) (hΦ.nonneg (t / c))]
  · have hsc1 := (hasScalingBounds_iff.1 hsc 1 zero_le_one (t / c) (div_nonneg ht hc.le)).1
    rw [one_mul, simonenkoLower_of_one_le hφmp htc.le] at hsc1
    have hmul := mul_le_mul_of_nonneg_right hsc1 (inv_nonneg.2 hΦ1.le)
    rw [mul_assoc, mul_inv_cancel₀ hΦ1.ne', mul_one, mul_comm _ (Φ 1)⁻¹] at hmul
    linarith

private lemma eLuxemburgNorm_powerYoung_le_of_lintegral {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {Φ : ℝ → ℝ} {φm M : ℝ} (hφm : 1 ≤ φm)
    (hM_pos : 0 < M) {μ : Measure α} {g₁ g₂ : α → F}
    (hg₁ : AEStronglyMeasurable g₁ μ) (hg₂ : MemOrlicz (toYoungFunction Φ) g₂ μ)
    (hzero : eLuxemburgNorm (toYoungFunction Φ) g₂ μ = 0 → g₁ =ᵐ[μ] 0)
    (hbound : eLuxemburgNorm (toYoungFunction Φ) g₂ μ ≠ 0 →
      ∫⁻ x, powerYoung φm (‖g₁ x‖₊ / (eLuxemburgNorm (toYoungFunction Φ) g₂ μ).toNNReal) ∂μ ≤
        ENNReal.ofReal M) :
    eLuxemburgNorm (powerYoung φm) g₁ μ ≤
      ENNReal.ofReal (M ^ (1 / φm)) * eLuxemburgNorm (toYoungFunction Φ) g₂ μ := by
  have hφm0 : 0 < φm := zero_lt_one.trans_le hφm
  rcases eq_or_ne (eLuxemburgNorm (toYoungFunction Φ) g₂ μ) 0 with hr0 | hr0
  · rw [(eLuxemburgNorm_eq_zero_iff_ae_eq_zero (isYoungFunction_powerYoung hφm) hg₁).2 (hzero hr0),
      hr0, mul_zero]
  · set r : ℝ≥0 := (eLuxemburgNorm (toYoungFunction Φ) g₂ μ).toNNReal
    have hr_coe : (r : ℝ≥0∞) = eLuxemburgNorm (toYoungFunction Φ) g₂ μ :=
      ENNReal.coe_toNNReal hg₂.eLuxemburgNorm_lt_top.ne
    let k : ℝ≥0 := ⟨M ^ (1 / φm), Real.rpow_nonneg hM_pos.le _⟩
    have hk_pos : 0 < k := Real.rpow_pos_of_pos hM_pos _
    have hc_pos : 0 < r * k := mul_pos (ENNReal.coe_pos.1 (hr_coe ▸ pos_iff_ne_zero.2 hr0)) hk_pos
    have hk_pow : (k : ℝ≥0∞) ^ φm = ENNReal.ofReal M := by
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_pos (NNReal.coe_pos.2 hk_pos)]
      congr 1; change (M ^ (1 / φm)) ^ φm = M
      rw [← Real.rpow_mul hM_pos.le, one_div_mul_cancel hφm0.ne', Real.rpow_one]
    have hpt : ∀ x, powerYoung φm (‖g₁ x‖₊ / (r * k)) =
        (ENNReal.ofReal M)⁻¹ * powerYoung φm (‖g₁ x‖₊ / r) := fun x ↦ by
      rw [← div_div, powerYoung_apply, powerYoung_apply, ENNReal.coe_div hk_pos.ne',
        ENNReal.div_rpow_of_nonneg _ _ hφm0.le, hk_pow, div_eq_mul_inv, mul_comm]
    have hlint : ∫⁻ x, powerYoung φm (‖g₁ x‖₊ / (r * k)) ∂μ ≤ 1 := by
      simp_rw [hpt]
      rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hM_pos).ne')]
      exact (mul_le_mul_of_nonneg_left (hbound hr0) zero_le).trans_eq
        (ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hM_pos).ne' ENNReal.ofReal_ne_top)
    refine ((eLuxemburgNorm_le_coe_iff (isYoungFunction_powerYoung hφm) hg₁ hc_pos).2
      hlint).trans_eq ?_
    rw [ENNReal.coe_mul, hr_coe, ← ENNReal.ofReal_coe_nnreal, mul_comm]; rfl

/-- On any finite-measure space `(α, μ)`, Simonenko lower scaling (`1 ≤ φm ≤ φp`) implies that
every `MemOrlicz` function belongs to `L^{φm}(μ)` with `eLpNorm` controlled by `eLuxemburgNorm`. -/
theorem memLp_of_hasScalingBounds {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {φm φp : ℝ} (hφm : 1 ≤ φm) (hφmp : φm ≤ φp)
    (hsc : HasScalingBounds Φ φm φp) {μ : Measure α} (hμ : μ Set.univ < ⊤) {f : α → F}
    (hf : MemOrlicz (toYoungFunction Φ) f μ) :
    MemLp f (ENNReal.ofReal φm) μ ∧
      eLpNorm f (ENNReal.ofReal φm) μ ≤
        ENNReal.ofReal (((μ Set.univ).toReal + (Φ 1)⁻¹ + 1) ^ (1 / φm)) *
          eLuxemburgNorm (toYoungFunction Φ) f μ := by
  have hφm0 : 0 < φm := zero_lt_one.trans_le hφm
  have hΦ1 : 0 < Φ 1 := hΦ.pos_of_ne_zero one_ne_zero
  let M : ℝ := (μ Set.univ).toReal + (Φ 1)⁻¹ + 1
  have hle : eLpNorm f (ENNReal.ofReal φm) μ ≤
      ENNReal.ofReal (M ^ (1 / φm)) * eLuxemburgNorm (toYoungFunction Φ) f μ := by
    rw [← eLuxemburgNorm_powerYoung hφm hf.aestronglyMeasurable]
    refine eLuxemburgNorm_powerYoung_le_of_lintegral hφm (by positivity) hf.aestronglyMeasurable hf
      (eLuxemburgNorm_eq_zero_iff_ae_eq_zero hΦ.isYoungFunction hf.aestronglyMeasurable).1
      fun hr0 ↦ ?_
    set r : ℝ≥0 := (eLuxemburgNorm (toYoungFunction Φ) f μ).toNNReal
    have hint1 : ∫⁻ x, toYoungFunction Φ (‖f x‖₊ / r) ∂μ ≤ 1 :=
      lintegral_div_eLuxemburgNorm_le_one hΦ.isYoungFunction hf.aestronglyMeasurable hr0
        hf.eLuxemburgNorm_lt_top.ne
    have hpt : ∀ x, powerYoung φm (‖f x‖₊ / r) ≤
        1 + ENNReal.ofReal (Φ 1)⁻¹ * toYoungFunction Φ (‖f x‖₊ / r) := fun x ↦ by
      have hreal := rpow_div_le_one_add_inv_mul hΦ hφm0.le hφmp hsc (t := (‖f x‖₊ / r : ℝ≥0))
        (c := 1) (NNReal.coe_nonneg _) zero_lt_one
      rw [div_one] at hreal
      rw [powerYoung_apply, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hφm0.le]
      refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
      rw [ENNReal.ofReal_add zero_le_one (mul_nonneg (inv_nonneg.2 hΦ1.le) (hΦ.nonneg _)),
        ENNReal.ofReal_one, ENNReal.ofReal_mul (inv_nonneg.2 hΦ1.le), toYoungFunction_apply]
    have hM_ge : μ Set.univ + ENNReal.ofReal (Φ 1)⁻¹ ≤ ENNReal.ofReal M := by
      rw [(ENNReal.ofReal_toReal hμ.ne).symm,
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg (inv_nonneg.2 hΦ1.le)]
      exact ENNReal.ofReal_le_ofReal (by dsimp [M]; linarith)
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, one_mul,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (add_le_add_right ((mul_le_mul_of_nonneg_left hint1 zero_le).trans_eq (mul_one _))
      _).trans hM_ge
  exact ⟨hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLuxemburgNorm_lt_top), hle⟩

/-- Real-valued norm inequality between `eLpNorm` at exponent `φm` and `luxemburgNorm Φ` on
finite-measure domains. -/
theorem eLpNorm_le_luxemburgNorm_of_hasScalingBounds {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {φm φp : ℝ} (hφm : 1 ≤ φm)
    (hφmp : φm ≤ φp) (hsc : HasScalingBounds Φ φm φp) {μ : Measure α} (hμ : μ Set.univ < ⊤)
    {f : α → F} (hf : MemOrlicz (toYoungFunction Φ) f μ) :
    (eLpNorm f (ENNReal.ofReal φm) μ).toReal ≤
      ((μ Set.univ).toReal + (Φ 1)⁻¹ + 1) ^ (1 / φm) * luxemburgNorm Φ f μ := by
  have hΦ1 : 0 < Φ 1 := hΦ.pos_of_ne_zero one_ne_zero
  have h1 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLuxemburgNorm_lt_top.ne)
    (memLp_of_hasScalingBounds hΦ hφm hφmp hsc hμ hf).2
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) _),
    ← luxemburgNorm_def] at h1

/-- Linear inclusion `OrliczSpace ℝ Φ μ →ₗ[ℝ] Lp ℝ (ENNReal.ofReal φm) μ` on finite-measure
spaces. -/
def orliczToLpₗ {α : Type*} [MeasurableSpace α] {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]
    {φm φp : ℝ} (hφm : 1 ≤ φm) (hφmp : φm ≤ φp) (hsc : HasScalingBounds Φ φm φp)
    {μ : Measure α} (hμ : μ Set.univ < ⊤) :
    OrliczSpace ℝ Φ μ →ₗ[ℝ] Lp ℝ (ENNReal.ofReal φm) μ :=
  let hmem (w : OrliczSpace ℝ Φ μ) :=
    (memLp_of_hasScalingBounds hΦ.out hφm hφmp hsc hμ (OrliczSpace.memOrlicz w)).1
  { toFun := fun u ↦ (hmem u).toLp u
    map_add' := fun u v ↦ Lp.ext <| by
      filter_upwards [(hmem (u + v)).coeFn_toLp, OrliczSpace.coeFn_add u v,
        Lp.coeFn_add ((hmem u).toLp u) ((hmem v).toLp v), (hmem u).coeFn_toLp,
        (hmem v).coeFn_toLp] with x h1 h2 h3 hu hv
      rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, hu, hv]
    map_smul' := fun c u ↦ Lp.ext <| by
      filter_upwards [(hmem (c • u)).coeFn_toLp, OrliczSpace.coeFn_smul c u,
        Lp.coeFn_smul c ((hmem u).toLp u), (hmem u).coeFn_toLp] with x h1 h2 h3 hu
      rw [RingHom.id_apply, h1, h2, h3, Pi.smul_apply, Pi.smul_apply, hu] }

/-- Continuous linear inclusion `OrliczSpace ℝ Φ μ →L[ℝ] Lp ℝ (ENNReal.ofReal φm) μ` on
finite-measure spaces. -/
def orliczToLpCLM {α : Type*} [MeasurableSpace α] {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]
    {φm φp : ℝ} [Fact (1 ≤ φm)] (hφmp : φm ≤ φp) (hsc : HasScalingBounds Φ φm φp)
    {μ : Measure α} (hμ : μ Set.univ < ⊤) :
    OrliczSpace ℝ Φ μ →L[ℝ] Lp ℝ (ENNReal.ofReal φm) μ :=
  LinearMap.mkContinuous (orliczToLpₗ Fact.out hφmp hsc hμ)
    (((μ Set.univ).toReal + (Φ 1)⁻¹ + 1) ^ (1 / φm)) fun u ↦ by
      change ‖(memLp_of_hasScalingBounds hΦ.out Fact.out hφmp hsc hμ
        (OrliczSpace.memOrlicz u)).1.toLp u‖ ≤ _
      rw [Lp.norm_toLp, OrliczSpace.norm_def]
      exact eLpNorm_le_luxemburgNorm_of_hasScalingBounds hΦ.out Fact.out hφmp hsc hμ
        (OrliczSpace.memOrlicz u)

theorem coeFn_orliczToLpCLM {α : Type*} [MeasurableSpace α] {Φ : ℝ → ℝ}
    [hΦ : Fact (IsNFunction Φ)] {φm φp : ℝ} [Fact (1 ≤ φm)] (hφmp : φm ≤ φp)
    (hsc : HasScalingBounds Φ φm φp) {μ : Measure α} (hμ : μ Set.univ < ⊤)
    (u : OrliczSpace ℝ Φ μ) :
    (orliczToLpCLM hφmp hsc hμ u : α → ℝ) =ᵐ[μ] (u : α → ℝ) :=
  MemLp.coeFn_toLp (memLp_of_hasScalingBounds hΦ.out Fact.out hφmp hsc hμ
    (OrliczSpace.memOrlicz u)).1

section WspTransfer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma lintegral_fractionalDiffQuotient_eq_gagliardoEnergy {p s : ℝ} (hp : 0 < p)
    {Ω : Set E} {u : E → ℝ} (hu : AEStronglyMeasurable u (volume.restrict Ω)) :
    ∫⁻ z, ‖fractionalDiffQuotient s u z‖ₑ ^ p ∂fractionalKernelMeasure E Ω =
      TauCeti.gagliardoEnergy p s Ω u := by
  rw [lintegral_congr_ae ((fractionalDiffQuotient_congr_ae (s := s) hu.ae_eq_mk).mono fun _ hz ↦
      congrArg (fun t : ℝ ↦ ‖t‖ₑ ^ p) hz),
    TauCeti.gagliardoEnergy_congr_ae hu.ae_eq_mk]
  obtain ⟨v, hvm, hv⟩ : ∃ v : E → ℝ, Measurable v ∧ hu.mk u = v :=
    ⟨_, hu.stronglyMeasurable_mk.measurable, rfl⟩
  rw [hv, fractionalKernelMeasure_def]
  have hdm : Measurable fun z : E × E ↦ ‖fractionalDiffQuotient s v z‖ₑ ^ p :=
    ((((hvm.comp measurable_fst).sub (hvm.comp measurable_snd)).div
      (((measurable_fst.sub measurable_snd).norm).pow_const s)).eNorm).pow_const p
  have hwm : Measurable fun z : E × E ↦ ‖z.1 - z.2‖ₑ ^ (-(Module.finrank ℝ E : ℝ)) :=
    ((measurable_fst.sub measurable_snd).eNorm).pow_const _
  rw [lintegral_withDensity_eq_lintegral_mul _ hwm hdm, lintegral_prod _ (hwm.mul hdm).aemeasurable,
    TauCeti.gagliardoEnergy_def]
  refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
  dsimp only [Pi.mul_apply, fractionalDiffQuotient_apply]
  by_cases hxy : x = y
  · subst hxy; simp [ENNReal.zero_rpow_of_pos hp]
  · have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
    have hdiv : ‖(v x - v y) / ‖x - y‖ ^ s‖ₑ = ‖v x - v y‖ₑ * ‖x - y‖ₑ ^ (-s) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hpos.le, eNorm_mul,
        Real.eNorm_eq_ofReal (Real.rpow_nonneg hpos.le _), ← ENNReal.ofReal_rpow_of_pos hpos,
        ofReal_norm]
    rw [hdiv, ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul, ← mul_assoc,
      mul_comm (‖x - y‖ₑ ^ _), mul_assoc,
      ← ENNReal.rpow_add _ _ (by simp [sub_eq_zero, hxy]) eNorm_lt_top.ne,
      div_eq_mul_inv, ← ENNReal.rpow_neg]
    congr 2; ring

private lemma memProd_ae_restrict {Ω : Set E} (hΩ : MeasurableSet Ω) :
    ∀ᵐ z ∂(volume.restrict Ω).prod (volume.restrict Ω), z ∈ Ω ×ˢ Ω :=
  ((Measure.quasiMeasurePreserving_fst (ν := volume.restrict Ω)).tendsto_ae.eventually
    (ae_restrict_mem hΩ)).and
  ((Measure.quasiMeasurePreserving_snd (μ := volume.restrict Ω)).tendsto_ae.eventually
    (ae_restrict_mem hΩ))

private lemma lintegral_enorm_sub_rpow_kernel_lt_top {α : ℝ} (hα : 0 < α) {Ω : Set E}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) :
    ∫⁻ z : E × E, ‖z.1 - z.2‖ₑ ^ α ∂fractionalKernelMeasure E Ω < ⊤ := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · simp only [show ∀ z : E × E, ‖z.1 - z.2‖ₑ ^ α = 0 from fun z ↦ by
      rw [Subsingleton.elim z.2 z.1, sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos hα],
      lintegral_zero, ENNReal.zero_lt_top]
  · obtain ⟨R₀, hR₀⟩ := hΩ_bdd.subset_ball (0 : E)
    let D : ℝ := max (2 * R₀) 1
    set N : ℝ := (Module.finrank ℝ E : ℝ)
    have hN1 : 1 ≤ N := by dsimp [N]; exact_mod_cast Nat.succ_le_of_lt Module.finrank_pos
    have hN_pos : 0 < N := zero_lt_one.trans_le hN1
    let β : ℝ := min α 1
    let κ : ℝ := β / N
    have hκ0 : 0 < κ := div_pos (lt_min hα zero_lt_one) hN_pos
    have hκ1 : κ ≤ 1 := (div_le_one hN_pos).2 ((min_le_right _ _).trans hN1)
    have hmeas : AEMeasurable (fun z : E × E ↦ ‖z.1 - z.2‖ₑ ^ α)
        ((volume.restrict Ω).prod (volume.restrict Ω)) :=
      ((continuous_fst.sub continuous_snd).eNorm.measurable.pow_const α).aemeasurable
    have hker_m : Measurable (fun z : E × E ↦ ‖z.1 - z.2‖ₑ ^ (-(Module.finrank ℝ E : ℝ))) :=
      (continuous_fst.sub continuous_snd).eNorm.measurable.pow_const _
    rw [fractionalKernelMeasure_def,
      lintegral_withDensity_eq_lintegral_mul₀ hker_m.aemeasurable hmeas]
    let C₀ : ℝ := D ^ (α - β)
    have hpt : ∀ᵐ z ∂(volume.restrict Ω).prod (volume.restrict Ω),
        ‖z.1 - z.2‖ₑ ^ (-N) * ‖z.1 - z.2‖ₑ ^ α ≤
          ENNReal.ofReal C₀ * ‖z.1 - z.2‖ₑ ^ (N * (κ - 1)) := by
      filter_upwards [memProd_ae_restrict hΩ_meas] with ⟨x, y⟩ ⟨hx, hy⟩
      by_cases hxy : x = y
      · subst hxy; simp [ENNReal.zero_rpow_of_pos hα]
      · have hr_pos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
        have hr_le : ‖x - y‖ ≤ D := (norm_sub_le x y).trans
          ((by linarith [mem_ball_zero_iff.1 (hR₀ hx), mem_ball_zero_iff.1 (hR₀ hy)] :
            ‖x‖ + ‖y‖ ≤ 2 * R₀).trans (le_max_left _ _))
        dsimp only
        rw [← ENNReal.rpow_add _ _ (by simp [sub_eq_zero, hxy]) eNorm_lt_top.ne,
          show -N + α = (α - β) + N * (κ - 1) by
            dsimp [κ]; rw [mul_sub, mul_div_cancel₀ _ hN_pos.ne', mul_one]; ring,
          ENNReal.rpow_add _ _ (by simp [sub_eq_zero, hxy]) eNorm_lt_top.ne, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_pos hr_pos]
        exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow hr_pos.le hr_le (sub_nonneg.2 (min_le_left _ _)))) zero_le
    refine (lintegral_mono_ae hpt).trans_lt ?_
    have hker : Measurable fun z : E × E ↦ ‖z.1 - z.2‖ₑ ^ (N * (κ - 1)) :=
      ((continuous_fst.sub continuous_snd).eNorm.measurable).pow_const _
    rw [lintegral_const_mul _ hker, lintegral_prod _ hker.aemeasurable]
    let K₁ : ℝ≥0∞ := ENNReal.ofReal (κ⁻¹ * volume.real (Metric.ball (0 : E) 1) ^ (1 - κ)) *
      volume Ω ^ κ
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (((lintegral_mono fun x ↦
      TauCeti.setLIntegral_enorm_sub_rpow_le hκ0 hκ1 hΩ_meas x).trans_eq
        (lintegral_const K₁)).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hκ0.le hΩ_bdd.measure_lt_top.ne))
        (by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top)))

/-- **Seminorm comparison `W^{s,Φ}(Ω) → W^{s', φm}(Ω)` on bounded measurable sets**: for
`s' < s` and `1 ≤ φm ≤ φp` with `HasScalingBounds Φ φm φp`, there exists `C ≥ 0`
(depending only on `E, Ω, s, s', Φ, φm`) such that every `u ∈ MemFractionalOrliczSobolev s Φ Ω`
belongs to `TauCeti.MemWsp φm s' Ω` and satisfies
`TauCeti.gagliardoSeminorm φm s' Ω u ≤ C * fractionalOrliczSeminorm s Φ Ω u`. -/
theorem exists_gagliardoSeminorm_le_fractionalOrliczSeminorm {s s' : ℝ}
    (hs's : s' < s) {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {φm φp : ℝ} (hφm : 1 ≤ φm)
    (hφmp : φm ≤ φp) (hsc : HasScalingBounds Φ φm φp) {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : E → ℝ}, MemFractionalOrliczSobolev s Φ Ω u →
      TauCeti.MemWsp φm s' Ω u ∧
        TauCeti.gagliardoSeminorm φm s' Ω u ≤ C * fractionalOrliczSeminorm s Φ Ω u := by
  have hφm0 : 0 < φm := zero_lt_one.trans_le hφm
  have hΦ1 : 0 < Φ 1 := hΦ.pos_of_ne_zero one_ne_zero
  have hα : 0 < (s - s') * φm := mul_pos (sub_pos.2 hs's) hφm0
  obtain ⟨R₀, hR₀⟩ := hΩ_bdd.subset_ball (0 : E)
  let D : ℝ := max (2 * R₀) 1
  let K_ker : ℝ≥0∞ := ∫⁻ z : E × E, ‖z.1 - z.2‖ₑ ^ ((s - s') * φm) ∂fractionalKernelMeasure E Ω
  have hK_lt : K_ker < ⊤ := lintegral_enorm_sub_rpow_kernel_lt_top hα hΩ_meas hΩ_bdd
  let C_scale : ℝ := D ^ ((s - s') * φm) * (Φ 1)⁻¹
  have hC_scale_nn : 0 ≤ C_scale :=
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (le_max_right _ _)) _) (inv_nonneg.2 hΦ1.le)
  let M : ℝ := K_ker.toReal + C_scale + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨M ^ (1 / φm), Real.rpow_nonneg hM_pos.le _, fun {u} hu ↦ ?_⟩
  have hΩ_lt : volume.restrict Ω Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top
  let μ_K : Measure (E × E) := fractionalKernelMeasure E Ω
  have hdq_meas : AEStronglyMeasurable (fractionalDiffQuotient s' u) μ_K :=
    aestronglyMeasurable_fractionalDiffQuotient hu.1.aestronglyMeasurable
  have hle_lux : eLuxemburgNorm (powerYoung φm) (fractionalDiffQuotient s' u) μ_K ≤
      ENNReal.ofReal (M ^ (1 / φm)) *
        eLuxemburgNorm (toYoungFunction Φ) (fractionalDiffQuotient s u) μ_K := by
    refine eLuxemburgNorm_powerYoung_le_of_lintegral hφm hM_pos hdq_meas hu.2
      (fun hr0 ↦ ((eLuxemburgNorm_eq_zero_iff_ae_eq_zero hΦ.isYoungFunction
        hu.2.aestronglyMeasurable).1 hr0).mono fun ⟨x, y⟩ hxy ↦ by
          by_cases hdiag : x = y
          · subst hdiag; simp
          · rw [fractionalDiffQuotient_apply] at hxy ⊢
            exact div_eq_zero_iff.2 (Or.inl ((div_eq_zero_iff.1 hxy).resolve_right
              (Real.rpow_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hdiag)) _).ne')))
      fun hr0 ↦ ?_
    set r : ℝ≥0 := (eLuxemburgNorm (toYoungFunction Φ) (fractionalDiffQuotient s u) μ_K).toNNReal
    have hint1 : ∫⁻ z, toYoungFunction Φ (‖fractionalDiffQuotient s u z‖₊ / r) ∂μ_K ≤ 1 :=
      lintegral_div_eLuxemburgNorm_le_one hΦ.isYoungFunction hu.2.aestronglyMeasurable hr0
        hu.2.eLuxemburgNorm_lt_top.ne
    have hpt : ∀ᵐ z ∂μ_K, powerYoung φm (‖fractionalDiffQuotient s' u z‖₊ / r) ≤
        ‖z.1 - z.2‖ₑ ^ ((s - s') * φm) +
          ENNReal.ofReal C_scale * toYoungFunction Φ (‖fractionalDiffQuotient s u z‖₊ / r) := by
      filter_upwards [(memProd_ae_restrict hΩ_meas).filter_mono
        (withDensity_absolutelyContinuous _ _).ae_le] with ⟨x, y⟩ ⟨hx, hy⟩
      by_cases hxy : x = y
      · subst hxy; simp [ENNReal.zero_rpow_of_pos hφm0]
      · have hr_xy : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
        have hxy_le : ‖x - y‖ ≤ D := (norm_sub_le x y).trans
          ((by linarith [mem_ball_zero_iff.1 (hR₀ hx), mem_ball_zero_iff.1 (hR₀ hy)] :
            ‖x‖ + ‖y‖ ≤ 2 * R₀).trans (le_max_left _ _))
        let ρ : ℝ≥0 := ⟨‖x - y‖ ^ (s - s'), Real.rpow_nonneg hr_xy.le _⟩
        have hrel : ‖fractionalDiffQuotient s' u (x, y)‖₊ =
            ρ * ‖fractionalDiffQuotient s u (x, y)‖₊ := by
          ext
          rw [NNReal.coe_mul, coe_nnNorm, coe_nnNorm, Real.norm_eq_abs, Real.norm_eq_abs,
            fractionalDiffQuotient_apply, fractionalDiffQuotient_apply, abs_div, abs_div,
            abs_of_nonneg (Real.rpow_nonneg hr_xy.le _),
            abs_of_nonneg (Real.rpow_nonneg hr_xy.le _), ← mul_div_assoc,
            div_eq_div_iff (Real.rpow_pos_of_pos hr_xy _).ne'
              (Real.rpow_pos_of_pos hr_xy _).ne']
          change |u x - u y| * ‖x - y‖ ^ s = ‖x - y‖ ^ (s - s') * |u x - u y| * ‖x - y‖ ^ s'
          calc |u x - u y| * ‖x - y‖ ^ s
              = |u x - u y| * (‖x - y‖ ^ (s - s') * ‖x - y‖ ^ s') := by
                  rw [← Real.rpow_add hr_xy, sub_add_cancel]
            _ = _ := by ring
        let t : ℝ≥0 := ‖fractionalDiffQuotient s u (x, y)‖₊ / r
        have hreal : ((ρ * t : ℝ≥0) : ℝ) ^ φm ≤ ‖x - y‖ ^ ((s - s') * φm) + C_scale * Φ t := by
          have ht_bd : (t : ℝ) ^ φm ≤ 1 + (Φ 1)⁻¹ * Φ t := by
            simpa using rpow_div_le_one_add_inv_mul hΦ hφm0.le hφmp hsc (t := (t : ℝ)) (c := 1)
              t.coe_nonneg zero_lt_one
          have hρ_eq : (ρ : ℝ) ^ φm = ‖x - y‖ ^ ((s - s') * φm) := by
            change (‖x - y‖ ^ (s - s')) ^ φm = _; rw [← Real.rpow_mul hr_xy.le]
          calc ((ρ * t : ℝ≥0) : ℝ) ^ φm
              = (ρ : ℝ) ^ φm * (t : ℝ) ^ φm := by
                  rw [NNReal.coe_mul, Real.mul_rpow ρ.coe_nonneg t.coe_nonneg]
            _ ≤ (ρ : ℝ) ^ φm * (1 + (Φ 1)⁻¹ * Φ t) :=
                  mul_le_mul_of_nonneg_left ht_bd (Real.rpow_nonneg ρ.coe_nonneg _)
            _ = ‖x - y‖ ^ ((s - s') * φm) +
                  (‖x - y‖ ^ ((s - s') * φm) * (Φ 1)⁻¹) * Φ t := by rw [hρ_eq]; ring
            _ ≤ ‖x - y‖ ^ ((s - s') * φm) + C_scale * Φ t := add_le_add_right
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow hr_xy.le hxy_le hα.le) (inv_nonneg.2 hΦ1.le))
                    (hΦ.nonneg t)) _
        rw [hrel, mul_div_assoc, powerYoung_apply, ← ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hφm0.le]
        refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
        rw [ENNReal.ofReal_add (Real.rpow_nonneg hr_xy.le _) (mul_nonneg hC_scale_nn (hΦ.nonneg _)),
          ← ENNReal.ofReal_rpow_of_pos hr_xy, ofReal_norm, ENNReal.ofReal_mul hC_scale_nn,
          toYoungFunction_apply]
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_add_left (f := fun z : E × E ↦ ‖z.1 - z.2‖ₑ ^ ((s - s') * φm))
        ((continuous_fst.sub continuous_snd).eNorm.measurable.pow_const _),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (add_le_add_right ((mul_le_mul_of_nonneg_left hint1 zero_le).trans_eq (mul_one _))
      _).trans ?_
    change K_ker + ENNReal.ofReal C_scale ≤ ENNReal.ofReal M
    rw [(ENNReal.ofReal_toReal hK_lt.ne).symm,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg hC_scale_nn]
    exact ENNReal.ofReal_le_ofReal (by dsimp [M]; linarith)
  have hge_eq : TauCeti.gagliardoEnergy φm s' Ω u =
      eLuxemburgNorm (powerYoung φm) (fractionalDiffQuotient s' u) μ_K ^ φm := by
    rw [← lintegral_fractionalDiffQuotient_eq_gagliardoEnergy hφm0 hu.1.aestronglyMeasurable,
      eLuxemburgNorm_powerYoung hφm hdq_meas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hφm0).ne'
        ENNReal.ofReal_ne_top hdq_meas, ENNReal.toReal_ofReal hφm0.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hφm0.ne', ENNReal.rpow_one]
  have hge_lt : TauCeti.gagliardoEnergy φm s' Ω u < ⊤ := by
    rw [hge_eq]
    exact ENNReal.rpow_lt_top_of_nonneg hφm0.le (hle_lux.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.2.eLuxemburgNorm_lt_top)).ne
  refine ⟨(TauCeti.memWsp_iff φm s' Ω u).2
    ⟨(memLp_of_hasScalingBounds hΦ hφm hφmp hsc hΩ_lt hu.1).1, hge_lt.ne⟩, ?_⟩
  rw [TauCeti.gagliardoSeminorm_def, hge_eq, ← ENNReal.toReal_rpow,
    ← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hφm0.ne', Real.rpow_one,
    fractionalOrliczSeminorm_def, luxemburgNorm_def]
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.2.eLuxemburgNorm_lt_top.ne) hle_lux
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hM_pos.le _)] at htr

/-- Membership transfer `MemFractionalOrliczSobolev s Φ Ω u → TauCeti.MemWsp φm s' Ω u` on bounded
measurable sets for `s' < s` and `1 ≤ φm ≤ φp`. -/
theorem memWsp_of_memFractionalOrliczSobolev {s s' : ℝ} (hs's : s' < s)
    {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {φm φp : ℝ} (hφm : 1 ≤ φm) (hφmp : φm ≤ φp)
    (hsc : HasScalingBounds Φ φm φp) {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {u : E → ℝ} (hu : MemFractionalOrliczSobolev s Φ Ω u) :
    TauCeti.MemWsp φm s' Ω u :=
  (exists_gagliardoSeminorm_le_fractionalOrliczSeminorm hs's hΦ hφm hφmp hsc hΩ_meas
    hΩ_bdd).choose_spec.2 hu |>.1

/-- Linear inclusion `FractionalOrliczSobolev s Φ Ω →ₗ[ℝ] WspSpace φm s' Ω` on bounded measurable
sets for `s' < s`. -/
def toWspSpaceₗ {s s' : ℝ} (hs's : s' < s) {Φ : ℝ → ℝ}
    [hΦ : Fact (IsNFunction Φ)] {φm φp : ℝ} [Fact (1 ≤ φm)] (hφmp : φm ≤ φp)
    (hsc : HasScalingBounds Φ φm φp) {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) :
    FractionalOrliczSobolev s Φ Ω →ₗ[ℝ] WspSpace φm s' Ω :=
  let hmem (w : FractionalOrliczSobolev s Φ Ω) := memWsp_of_memFractionalOrliczSobolev hs's
    hΦ.out Fact.out hφmp hsc hΩ_meas hΩ_bdd w.memFractionalOrliczSobolev
  { toFun := fun u ↦ MemWsp.toWspSpace (hmem u)
    map_add' := fun u v ↦ WspSpace.ext <| by
      filter_upwards [WspSpace.coeFn_toWspSpace (hmem (u + v)),
        FractionalOrliczSobolev.coeFn_add u v,
        WspSpace.coeFn_add (MemWsp.toWspSpace (hmem u)) (MemWsp.toWspSpace (hmem v)),
        WspSpace.coeFn_toWspSpace (hmem u), WspSpace.coeFn_toWspSpace (hmem v)] with
        x h1 h2 h3 hu hv
      rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, hu, hv]
    map_smul' := fun c u ↦ WspSpace.ext <| by
      filter_upwards [WspSpace.coeFn_toWspSpace (hmem (c • u)),
        FractionalOrliczSobolev.coeFn_smul c u, WspSpace.coeFn_smul c (MemWsp.toWspSpace (hmem u)),
        WspSpace.coeFn_toWspSpace (hmem u)] with x h1 h2 h3 hu
      rw [RingHom.id_apply, h1, h2, h3, Pi.smul_apply, Pi.smul_apply, hu] }

/-- **Continuous linear embedding `W^{s,\Phi}(\Omega) →L[ℝ] W^{s', \varphi^-}(\Omega)`** on any
bounded measurable set `Ω ⊆ E` for `s' < s` and `1 ≤ φm ≤ φp` with
`HasScalingBounds Φ φm φp`. -/
def toWspSpaceCLM {s s' : ℝ} (hs's : s' < s) {Φ : ℝ → ℝ}
    [hΦ : Fact (IsNFunction Φ)] {φm φp : ℝ} [Fact (1 ≤ φm)] (hφmp : φm ≤ φp)
    (hsc : HasScalingBounds Φ φm φp) {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) :
    FractionalOrliczSobolev s Φ Ω →L[ℝ] WspSpace φm s' Ω := by
  let hEx := exists_gagliardoSeminorm_le_fractionalOrliczSeminorm (E := E) hs's hΦ.out
    Fact.out hφmp hsc hΩ_meas hΩ_bdd
  have hΩ_lt : volume.restrict Ω Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top
  let C₁ : ℝ := ((volume.restrict Ω Set.univ).toReal + (Φ 1)⁻¹ + 1) ^ (1 / φm)
  exact LinearMap.mkContinuous (toWspSpaceₗ hs's hφmp hsc hΩ_meas hΩ_bdd) (max C₁ hEx.choose)
    fun u ↦ by
      let hu := memWsp_of_memFractionalOrliczSobolev hs's hΦ.out Fact.out hφmp hsc hΩ_meas
        hΩ_bdd u.memFractionalOrliczSobolev
      change ‖MemWsp.toWspSpace hu‖ ≤ max C₁ hEx.choose * ‖u‖
      rw [WspSpace.norm_def, FractionalOrliczSobolev.norm_def,
        TauCeti.gagliardoSeminorm_congr_ae (WspSpace.coeFn_toWspSpace hu),
        WspSpace.toLp_toWspSpace, Lp.norm_toLp, mul_add]
      have hlp : (eLpNorm (u : E → ℝ) (ENNReal.ofReal φm) (volume.restrict Ω)).toReal ≤
          C₁ * ‖u.toOrlicz‖ := by
        simpa [C₁, OrliczSpace.norm_def] using
          eLpNorm_le_luxemburgNorm_of_hasScalingBounds hΦ.out Fact.out hφmp hsc hΩ_lt
            (OrliczSpace.memOrlicz u.toOrlicz)
      exact (add_le_add hlp (hEx.choose_spec.2 u.memFractionalOrliczSobolev).2).trans
        (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (luxemburgNorm_nonneg _ _ _)))

theorem coeFn_toWspSpaceCLM {s s' : ℝ} (hs's : s' < s)
    {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] {φm φp : ℝ} [Fact (1 ≤ φm)] (hφmp : φm ≤ φp)
    (hsc : HasScalingBounds Φ φm φp) {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (u : FractionalOrliczSobolev s Φ Ω) :
    (toWspSpaceCLM hs's hφmp hsc hΩ_meas hΩ_bdd u : E → ℝ) =ᵐ[volume.restrict Ω]
      (u : E → ℝ) :=
  WspSpace.coeFn_toWspSpace (memWsp_of_memFractionalOrliczSobolev hs's hΦ.out Fact.out hφmp
    hsc hΩ_meas hΩ_bdd u.memFractionalOrliczSobolev)

@[simp, grind =] theorem toLp_toWspSpaceCLM {s s' : ℝ} (hs's : s' < s)
    {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] {φm φp : ℝ} [Fact (1 ≤ φm)] (hφmp : φm ≤ φp)
    (hsc : HasScalingBounds Φ φm φp) {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (u : FractionalOrliczSobolev s Φ Ω) :
    (toWspSpaceCLM hs's hφmp hsc hΩ_meas hΩ_bdd u).toLp =
      orliczToLpCLM hφmp hsc
        (by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top) u.toOrlicz := by
  apply Lp.ext
  change (toWspSpaceCLM hs's hφmp hsc hΩ_meas hΩ_bdd u : E → ℝ) =ᵐ[volume.restrict Ω] _
  exact (coeFn_toWspSpaceCLM hs's hφmp hsc hΩ_meas hΩ_bdd u).trans
    (coeFn_orliczToLpCLM hφmp hsc _ u.toOrlicz).symm

end WspTransfer

end OrliczToSobolev

/-! ### 2. Subcritical-Gain Compact Embeddings `W^{s,\Phi}(\Omega) →L[ℝ] L^q(\Omega)` -/

section CompactEmbedding

/-- **Subcritical-gain fractional Orlicz–Sobolev compact embedding on Lipschitz domains**:
on any bounded Lipschitz domain `Ω ⊆ WithLp 2 (ℝ × E₀)` with `0 < s' < s < 1`, `1 ≤ φm ≤ φp`,
`HasScalingBounds Φ φm φp`, and `1 ≤ q ≤ ∞` satisfying
`(ENNReal.ofReal φm)⁻¹ < q⁻¹ + ENNReal.ofReal (s' / dim E)`, there exists a compact continuous
linear embedding `FractionalOrliczSobolev s Φ Ω →L[ℝ] Lp ℝ q (volume.restrict Ω)` agreeing
almost everywhere with the identity on `Ω`. -/
theorem exists_compactEmbeddingCLM_of_isLipschitzDomainWith
    {E₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
    [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀]
    {Ω : Set (WithLp 2 (ℝ × E₀))} {L : ℝ≥0} (hΩ : Ω.IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded Ω) {s s' : ℝ} (hs'0 : 0 < s') (hs's : s' < s) (hs1 : s < 1)
    {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] {φm φp : ℝ} (hφm : 1 ≤ φm) (hφmp : φm ≤ φp)
    (hsc : HasScalingBounds Φ φm φp) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : (ENNReal.ofReal φm)⁻¹ <
      q⁻¹ + ENNReal.ofReal (s' / (Module.finrank ℝ (WithLp 2 (ℝ × E₀)) : ℝ))) :
    ∃ Emb : FractionalOrliczSobolev s Φ Ω →L[ℝ] Lp ℝ q (volume.restrict Ω),
      (∀ u : FractionalOrliczSobolev s Φ Ω,
        (Emb u : WithLp 2 (ℝ × E₀) → ℝ) =ᵐ[volume.restrict Ω] (u : WithLp 2 (ℝ × E₀) → ℝ)) ∧
      IsCompactOperator Emb := by
  have hfact : Fact (1 ≤ φm) := ⟨hφm⟩
  have hΩ_meas : MeasurableSet Ω := ((Set.isLipschitzDomainWith_iff Ω L).mp hΩ).1.measurableSet
  obtain ⟨Emb_wsp, hEmb_ae, hEmb_cpt⟩ :=
    exists_wspCompactEmbeddingCLM_of_isLipschitzDomainWith hΩ hb hs'0 (hs's.trans hs1) hq
  let T := toWspSpaceCLM (s := s) (s' := s') (Φ := Φ) (φm := φm) hs's hφmp hsc hΩ_meas hb
  refine ⟨Emb_wsp.comp T, fun u ↦ (hEmb_ae (T u)).trans (coeFn_toWspSpaceCLM hs's hφmp hsc
    hΩ_meas hb u), hEmb_cpt.comp_clm T⟩

/-- **Euclidean subcritical-gain fractional Orlicz–Sobolev compact embedding**: on any bounded
Lipschitz domain `Ω ⊆ EuclideanSpace ℝ (Fin d)` (`0 < d`), for `0 < s' < s < 1`, `1 ≤ φm ≤ φp`,
`HasScalingBounds Φ φm φp`, and `1 ≤ q ≤ ∞` with
`(ENNReal.ofReal φm)⁻¹ < q⁻¹ + ENNReal.ofReal (s' / d)`, there exists a compact continuous
linear embedding `FractionalOrliczSobolev s Φ Ω →L[ℝ] Lp ℝ q (volume.restrict Ω)`. -/
theorem exists_compactEmbeddingCLM_of_isBoundedLipschitzDomain {d : ℕ} (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    {s s' : ℝ} (hs'0 : 0 < s') (hs's : s' < s) (hs1 : s < 1)
    {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] {φm φp : ℝ} (hφm : 1 ≤ φm) (hφmp : φm ≤ φp)
    (hsc : HasScalingBounds Φ φm φp) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : (ENNReal.ofReal φm)⁻¹ <
      q⁻¹ + ENNReal.ofReal (s' / (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ))) :
    ∃ Emb : FractionalOrliczSobolev s Φ Ω →L[ℝ] Lp ℝ q (volume.restrict Ω),
      (∀ u : FractionalOrliczSobolev s Φ Ω,
        (Emb u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω]
          (u : EuclideanSpace ℝ (Fin d) → ℝ)) ∧
      IsCompactOperator Emb := by
  have hfact : Fact (1 ≤ φm) := ⟨hφm⟩
  have hΩ_bdd : Bornology.IsBounded Ω := (isBoundedLipschitzDomain_iff.mp hΩ).1
  obtain ⟨Emb_wsp, hEmb_ae, hEmb_cpt⟩ :=
    exists_wspCompactEmbeddingCLM_of_isBoundedLipschitzDomain hd hΩ hs'0 (hs's.trans hs1) hq
  let T := toWspSpaceCLM (s := s) (s' := s') (Φ := Φ) (φm := φm) hs's hφmp hsc
    hΩ.isOpen.measurableSet hΩ_bdd
  refine ⟨Emb_wsp.comp T, fun u ↦ (hEmb_ae (T u)).trans (coeFn_toWspSpaceCLM hs's hφmp hsc
    hΩ.isOpen.measurableSet hΩ_bdd u), hEmb_cpt.comp_clm T⟩

section SequentialConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Sequential strong `L^q(Ω)` and a.e. compactness** from any compact embedding operator
`Emb : FractionalOrliczSobolev s Φ Ω →L[ℝ] Lp ℝ q (volume.restrict Ω)`. -/
theorem exists_subseq_tendsto_Lp_of_isCompactOperator {s : ℝ} {Φ : ℝ → ℝ}
    [hΦ : Fact (IsNFunction Φ)] {Ω : Set E} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (Emb : FractionalOrliczSobolev s Φ Ω →L[ℝ] Lp ℝ q (volume.restrict Ω))
    (hEmb_ae : ∀ u, (Emb u : E → ℝ) =ᵐ[volume.restrict Ω] (u : E → ℝ))
    (hEmb_cpt : IsCompactOperator Emb) {u : ℕ → FractionalOrliczSobolev s Φ Ω}
    (hbdd : ∃ R, ∀ n, ‖u n‖ ≤ R) :
    ∃ (ns : ℕ → ℕ) (g : Lp ℝ q (volume.restrict Ω)), StrictMono ns ∧
      Tendsto (fun k ↦ Emb (u (ns k))) atTop (𝓝 g) ∧
      ∀ᵐ x ∂volume.restrict Ω, Tendsto (fun k ↦ u (ns k) x) atTop (𝓝 (g x)) := by
  obtain ⟨R, hR⟩ := hbdd
  have hcomp : IsCompact (closure (Emb '' Set.range u)) :=
    hEmb_cpt.isCompact_closure_image_of_bounded <|
      (Metric.isBounded_iff_subset_closedBall (0 : FractionalOrliczSobolev s Φ Ω)).2
        ⟨max R 0, by rintro _ ⟨n, rfl⟩; simpa using (hR n).trans (le_max_left R 0)⟩
  obtain ⟨g, _, ns₁, hns₁, hg_tend⟩ := hcomp.tendsto_subseq fun n ↦
    subset_closure ⟨u n, ⟨n, rfl⟩, rfl⟩
  obtain ⟨ns₂, hns₂, hae⟩ := WspSpace.exists_subseq_ae_tendsto_of_tendsto_Lp hg_tend
  refine ⟨ns₁ ∘ ns₂, g, hns₁.comp hns₂, hg_tend.comp hns₂.tendsto_atTop, ?_⟩
  filter_upwards [hae, ae_all_iff.2 fun k ↦ hEmb_ae (u (ns₁ (ns₂ k)))] with x hx heq
  exact hx.congr fun k ↦ heq k

private def setIntegralLpCLM {q : ℝ≥0∞} [Fact (1 ≤ q)] {Ω : Set E}
    (hΩ_bdd : Bornology.IsBounded Ω) (S : Set E) (hS : MeasurableSet S) :
    Lp ℝ q (volume.restrict Ω) →L[ℝ] ℝ := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩ_bdd.measure_lt_top.ne
  have hΩ_lt : volume.restrict Ω Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top
  have hq1 : (1 : ℝ≥0∞) ≤ q := Fact.out
  have hint : ∀ f : Lp ℝ q (volume.restrict Ω), Integrable (f : E → ℝ) (volume.restrict Ω) :=
    fun f ↦ memLp_one_iff_integrable.1 ((Lp.memLp f).mono_exponent hq1)
  have hC_ne : volume.restrict Ω Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal) ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ hΩ_lt.ne
    rw [ENNReal.toReal_one, div_one, sub_nonneg]
    rcases eq_or_ne q ⊤ with rfl | hqt
    · simp
    · exact div_le_one_of_le₀
        (by simpa [ENNReal.toReal_one] using ENNReal.toReal_mono hqt hq1)
        (ENNReal.toReal_pos (zero_lt_one.trans_le hq1).ne' hqt).le
  exact LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ x in S, (f : E → ℝ) x ∂volume.restrict Ω
      map_add' := fun f g ↦ by
        rw [setIntegral_congr_ae hS ((Lp.coeFn_add f g).mono fun x hx _ ↦ hx)]
        exact integral_add (hint f).integrableOn (hint g).integrableOn
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, setIntegral_congr_ae hS ((Lp.coeFn_smul c f).mono fun x hx _ ↦ hx)]
        exact integral_smul c _ }
    (volume.restrict Ω Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal)).toReal fun f ↦ by
      have htr := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (Lp.memLp f).eLpNorm_lt_top.ne hC_ne)
        (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq1 (Lp.aestronglyMeasurable f))
      rw [ENNReal.toReal_mul, mul_comm, ← Lp.norm_def,
        eLpNorm_one_eq_lintegral_eNorm (hint f).aestronglyMeasurable,
        ← integral_norm_eq_lintegral_eNorm (hint f).aestronglyMeasurable] at htr
      exact ((norm_integral_le_integral_norm _).trans (setIntegral_le_integral
        (hint f).norm (Eventually.of_forall fun _ ↦ norm_nonneg _))).trans htr

/-- **Joint weak `W^{s,\Phi}(\Omega)` and strong `L^q(\Omega)` sequential compactness**: on any
bounded Lipschitz domain `Ω ⊆ EuclideanSpace ℝ (Fin d)` (`0 < d`), with `0 < s' < s < 1`,
`1 < φm ≤ φp`, `HasScalingBounds Φ φm φp`, and `1 ≤ q ≤ ∞` satisfying
`(ENNReal.ofReal φm)⁻¹ < q⁻¹ + ENNReal.ofReal (s' / d)`, every norm-bounded sequence `(u_n)`
in `FractionalOrliczSobolev s Φ Ω` admits a strictly increasing subsequence `(u_{n_k})` and a
limit `u^* ∈ FractionalOrliczSobolev s Φ Ω` such that `u_{n_k} ⇀ u^*` weakly in
`W^{s,\Phi}(\Omega)`, `J_{s,\Phi,\Omega}(u^*) ≤ liminf_k J_{s,\Phi,\Omega}(u_{n_k})`,
`u_{n_k} → u^*` strongly in `L^q(\Omega)`, and `u_{n_k} → u^*` a.e. on `Ω`. -/
theorem exists_subseq_weak_and_strong_Lp_tendsto {d : ℕ} (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    {s s' : ℝ} (hs'0 : 0 < s') (hs's : s' < s) (hs1 : s < 1)
    {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] {φm φp : ℝ} (hφm : 1 < φm) (hφmp : φm ≤ φp)
    (hsc : HasScalingBounds Φ φm φp) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : (ENNReal.ofReal φm)⁻¹ <
      q⁻¹ + ENNReal.ofReal (s' / (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ)))
    {u : ℕ → FractionalOrliczSobolev s Φ Ω} (hbdd : ∃ R, ∀ n, ‖u n‖ ≤ R) :
    ∃ (Emb : FractionalOrliczSobolev s Φ Ω →L[ℝ] Lp ℝ q (volume.restrict Ω))
      (ns : ℕ → ℕ) (uStar : FractionalOrliczSobolev s Φ Ω),
      (∀ v, (Emb v : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] v) ∧
      StrictMono ns ∧
      (∀ L : StrongDual ℝ (FractionalOrliczSobolev s Φ Ω),
        Tendsto (fun k ↦ L (u (ns k))) atTop (𝓝 (L uStar))) ∧
      fractionalOrliczTotalModular s Φ Ω uStar ≤
        Filter.liminf (fun k ↦ fractionalOrliczTotalModular s Φ Ω (u (ns k))) atTop ∧
      Tendsto (fun k ↦ Emb (u (ns k))) atTop (𝓝 (Emb uStar)) ∧
      ∀ᵐ x ∂volume.restrict Ω, Tendsto (fun k ↦ u (ns k) x) atTop (𝓝 (uStar x)) := by
  obtain ⟨Emb, hEmb_ae, hEmb_cpt⟩ := exists_compactEmbeddingCLM_of_isBoundedLipschitzDomain
    hd hΩ hs'0 hs's hs1 hφm.le hφmp hsc hq
  obtain ⟨ns₁, uStar, hns₁, hweak, hlsc⟩ := exists_subseq_weak_tendsto hφm hφmp hsc hbdd
  obtain ⟨R, hR⟩ := hbdd
  obtain ⟨ns₂, g, hns₂, hstrong, hae⟩ := exists_subseq_tendsto_Lp_of_isCompactOperator
    Emb hEmb_ae hEmb_cpt (u := fun k ↦ u (ns₁ k)) ⟨R, fun k ↦ hR (ns₁ k)⟩
  have hΩ_bdd : Bornology.IsBounded Ω := (isBoundedLipschitzDomain_iff.mp hΩ).1
  have hΩ_lt : volume.restrict Ω Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩ_bdd.measure_lt_top.ne
  have hg_eq : (g : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] uStar := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
      (memLp_one_iff_integrable.1 ((Lp.memLp g).mono_exponent Fact.out))
      (memLp_one_iff_integrable.1 (((memLp_of_hasScalingBounds hΦ.out hφm.le hφmp hsc hΩ_lt
        (OrliczSpace.memOrlicz uStar.toOrlicz)).1).mono_exponent
        (ENNReal.one_le_ofReal.mpr hφm.le))) fun S hS _ ↦ ?_
    exact (tendsto_nhds_unique
      (((setIntegralLpCLM (q := q) hΩ_bdd S hS).continuous.tendsto g).comp hstrong)
      ((hweak ((setIntegralLpCLM (q := q) hΩ_bdd S hS).comp Emb)).comp hns₂.tendsto_atTop)).trans
      (setIntegral_congr_ae hS ((hEmb_ae uStar).mono fun x hx _ ↦ hx))
  have hmod_le : ∀ k, fractionalOrliczTotalModular s Φ Ω (u (ns₁ k)) ≤ 2 * max R 1 ^ φp := by
    intro k
    by_cases h1 : 1 ≤ ‖u (ns₁ k)‖
    · exact (totalModular_bounds_of_one_le_norm hφm hφmp hsc (u (ns₁ k)) h1).2.trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
          ((hR (ns₁ k)).trans (le_max_left R 1)) (zero_lt_one.trans (hφm.trans_le hφmp)).le)
          zero_le_two)
    · push Not at h1
      linarith [(totalModular_bounds_of_norm_le_one hφm hφmp hsc (u (ns₁ k)) h1.le).2,
        Real.rpow_le_one (norm_nonneg _) h1.le (zero_lt_one.trans hφm).le,
        Real.one_le_rpow (le_max_right R 1) (zero_lt_one.trans (hφm.trans_le hφmp)).le]
  refine ⟨Emb, ns₁ ∘ ns₂, uStar, hEmb_ae, hns₁.comp hns₂,
    fun L ↦ (hweak L).comp hns₂.tendsto_atTop,
    hlsc.trans (hns₂.tendsto_atTop.liminf_le_liminf_comp
      (isCoboundedUnder_ge_of_le (map ns₂ atTop) hmod_le)
      (isBoundedUnder_of ⟨0, fun k ↦ add_nonneg (integral_nonneg fun _ ↦ hΦ.out.nonneg _)
        (integral_nonneg fun _ ↦ hΦ.out.nonneg _)⟩)),
    Lp.ext ((hEmb_ae uStar).trans hg_eq.symm) ▸ hstrong, ?_⟩
  filter_upwards [hae, hg_eq] with x hx1 hx2; rwa [← hx2]

/-- **`L^r(\Omega)` power-integral convergence (`1 ≤ r < ∞`)** from strong `Lp ℝ (ENNReal.ofReal r)`
convergence. -/
theorem exists_subseq_tendsto_integral_rpow {d : ℕ} (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    {s s' : ℝ} (hs'0 : 0 < s') (hs's : s' < s) (hs1 : s < 1)
    {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] {φm φp : ℝ} (hφm : 1 < φm) (hφmp : φm ≤ φp)
    (hsc : HasScalingBounds Φ φm φp) {r : ℝ} (hr1 : 1 ≤ r)
    (hr : (ENNReal.ofReal φm)⁻¹ < (ENNReal.ofReal r)⁻¹ +
      ENNReal.ofReal (s' / (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ)))
    {u : ℕ → FractionalOrliczSobolev s Φ Ω} (hbdd : ∃ R, ∀ n, ‖u n‖ ≤ R) :
    ∃ (ns : ℕ → ℕ) (uStar : FractionalOrliczSobolev s Φ Ω),
      StrictMono ns ∧
      (∀ L : StrongDual ℝ (FractionalOrliczSobolev s Φ Ω),
        Tendsto (fun k ↦ L (u (ns k))) atTop (𝓝 (L uStar))) ∧
      fractionalOrliczTotalModular s Φ Ω uStar ≤
        Filter.liminf (fun k ↦ fractionalOrliczTotalModular s Φ Ω (u (ns k))) atTop ∧
      (∀ᵐ x ∂volume.restrict Ω, Tendsto (fun k ↦ u (ns k) x) atTop (𝓝 (uStar x))) ∧
      Tendsto (fun k ↦ ∫ x in Ω, |u (ns k) x - uStar x| ^ r) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ x in Ω, |u (ns k) x| ^ r) atTop (𝓝 (∫ x in Ω, |uStar x| ^ r)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have : Fact (1 ≤ r) := ⟨hr1⟩
  obtain ⟨Emb, ns, uStar, hEmb_ae, hns, hweak, hlsc, hstrong, hae⟩ :=
    exists_subseq_weak_and_strong_Lp_tendsto hd hΩ hs'0 hs's hs1 hφm hφmp hsc
      (q := ENNReal.ofReal r) hr hbdd
  have hnorm_rpow : ∀ f : Lp ℝ (ENNReal.ofReal r) (volume.restrict Ω),
      ‖f‖ ^ r = ∫ x in Ω, |(f : EuclideanSpace ℝ (Fin d) → ℝ) x| ^ r := fun f ↦ by
    have hf_int : Integrable (fun x ↦ |(f : EuclideanSpace ℝ (Fin d) → ℝ) x| ^ r)
        (volume.restrict Ω) := by
      simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hr0.le] using memLp_one_iff_integrable.1
        ((Lp.memLp f).norm_rpow (ENNReal.ofReal_pos.2 hr0).ne' ENNReal.ofReal_ne_top)
    rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hr0).ne'
      ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable f), ENNReal.toReal_ofReal hr0.le,
      ← ENNReal.toReal_rpow, ← Real.rpow_mul ENNReal.toReal_nonneg,
      one_div_mul_cancel hr0.ne', Real.rpow_one]
    simp_rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le]
    exact (integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      hf_int.aestronglyMeasurable).symm
  have hint_eq : ∀ w : FractionalOrliczSobolev s Φ Ω,
      ‖Emb w‖ ^ r = ∫ x in Ω, |w x| ^ r := fun w ↦ (hnorm_rpow (Emb w)).trans <|
    integral_congr_ae ((hEmb_ae w).mono fun x hx ↦ congrArg (fun t : ℝ ↦ |t| ^ r) hx)
  refine ⟨ns, uStar, hns, hweak, hlsc, hae, ?_, ?_⟩
  · have hsub_tend : Tendsto (fun k ↦ ‖Emb (u (ns k)) - Emb uStar‖ ^ r) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow hr0.ne'] using
        ((Real.continuousAt_rpow_const 0 r (Or.inr hr0.le)).tendsto).comp
          (tendsto_iff_norm_sub_tendsto_zero.1 hstrong)
    refine hsub_tend.congr fun k ↦ (hnorm_rpow (Emb (u (ns k)) - Emb uStar)).trans <|
      integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (Emb (u (ns k))) (Emb uStar), hEmb_ae (u (ns k)),
      hEmb_ae uStar] with x h1 h2 h3; rw [h1, Pi.sub_apply, h2, h3]
  · have h_tend := ((Real.continuousAt_rpow_const ‖Emb uStar‖ r (Or.inr hr0.le)).tendsto).comp
      hstrong.norm
    rw [hint_eq] at h_tend; exact h_tend.congr fun k ↦ hint_eq (u (ns k))

/-- **`L^r(\Omega)` almost-everywhere dominated majorant** for strongly `Lp ℝ q` convergent
sequences (`1 ≤ q < ∞`, `r = q.toReal`), enabling Lebesgue Dominated Convergence on subcritical
nonlinearities. -/
theorem exists_subseq_ae_tendsto_and_dominated_rpow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ⊤) {f : ℕ → Lp ℝ q μ}
    {g : Lp ℝ q μ} (htend : Tendsto f atTop (𝓝 g)) :
    ∃ (ns : ℕ → ℕ) (M : α → ℝ), StrictMono ns ∧ 0 ≤ M ∧
      MemLp M q μ ∧ Integrable (fun x ↦ M x ^ q.toReal) μ ∧
      (∀ᵐ x ∂μ, Tendsto (fun k ↦ f (ns k) x) atTop (𝓝 (g x))) ∧
      (∀ᵐ x ∂μ, |g x| ≤ M x) ∧ ∀ k, ∀ᵐ x ∂μ, |f (ns k) x| ≤ M x := by
  have hq1 : (1 : ℝ≥0∞) ≤ q := Fact.out
  have hex : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ‖f n - g‖ < (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htend ((1 / 2 : ℝ) ^ (k + 1)) (by positivity)
    exact ⟨N, fun n hn ↦ by simpa [dist_eq_norm] using hN n hn⟩
  choose N₀ hN₀ using hex
  let ns : ℕ → ℕ := Nat.rec (N₀ 0) fun k prev ↦ max (prev + 1) (N₀ (k + 1))
  have hns_mono : StrictMono ns :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (le_max_left (ns k + 1) (N₀ (k + 1)))
  have hns_ge : ∀ k, N₀ k ≤ ns k := by
    intro k; cases k with | zero => exact le_rfl | succ k => exact le_max_right _ _
  have heq_norm : ∀ k, eLpNorm (fun x ↦ ‖(f (ns k) - g) x‖) q μ = eLpNorm (f (ns k) - g) q μ :=
    fun k ↦ eLpNorm_congr_eNorm_ae (Lp.aestronglyMeasurable (f (ns k) - g)).norm
      (Lp.aestronglyMeasurable (f (ns k) - g)) (Eventually.of_forall fun _ ↦ eNorm_norm _)
  have hnorm_mem : ∀ k, MemLp (fun x ↦ ‖(f (ns k) - g) x‖) q μ := fun k ↦ by
    rw [MemLp, heq_norm k]; exact (Lp.memLp (f (ns k) - g)).eLpNorm_lt_top
  let h : ℕ → Lp ℝ q μ := fun k ↦ (hnorm_mem k).toLp (fun x ↦ ‖(f (ns k) - g) x‖)
  have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) :=
    (summable_geometric_two' 1).congr fun k ↦ by simp only [one_div, inv_pow, pow_succ]; ring
  have hsum : Summable h := hgeom.of_norm_bounded fun k ↦ by
    dsimp only [h]; rw [Lp.norm_toLp, heq_norm k, ← Lp.norm_def]
    exact (hN₀ k (ns k) (hns_ge k)).le
  let S : Lp ℝ q μ := ∑' k, h k
  obtain ⟨ps, hps, hS_ae⟩ :=
    WspSpace.exists_subseq_ae_tendsto_of_tendsto_Lp hsum.hasSum.tendsto_sum_nat
  have hh_ae : ∀ k, (h k : α → ℝ) =ᵐ[μ] fun x ↦ |f (ns k) x - g x| := fun k ↦ by
    filter_upwards [(hnorm_mem k).coeFn_toLp, Lp.coeFn_sub (f (ns k)) g] with x h1 h2
    rw [h1, h2, Pi.sub_apply, Real.norm_eq_abs]
  have hsum_ae : ∀ N, ((∑ k ∈ Finset.range N, h k : Lp ℝ q μ) : α → ℝ) =ᵐ[μ]
      fun x ↦ ∑ k ∈ Finset.range N, |f (ns k) x - g x| := by
    intro N; induction N with
    | zero => simp only [Finset.sum_range_zero]; exact Lp.coeFn_zero ℝ q μ
    | succ N ih =>
      simp_rw [Finset.sum_range_succ]
      filter_upwards [Lp.coeFn_add (∑ k ∈ Finset.range N, h k) (h N), ih, hh_ae N] with x h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3]
  have hsum_le : ∀ N, ∀ᵐ x ∂μ,
      ∑ k ∈ Finset.range N, |f (ns k) x - g x| ≤ (S : α → ℝ) x := fun N ↦ by
    filter_upwards [hS_ae, ae_all_iff.2 hsum_ae] with x hx hsum_x
    exact ge_of_tendsto hx ((eventually_ge_atTop N).mono fun j hj ↦ (hsum_x (ps j)).symm ▸
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (hj.trans (hps.id_le j)))
        fun _ _ _ ↦ abs_nonneg _)
  have hle_S : ∀ k, ∀ᵐ x ∂μ, |f (ns k) x - g x| ≤ (S : α → ℝ) x := fun k ↦
    (hsum_le (k + 1)).mono fun x hx ↦
      (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_self k))).trans hx
  let M : α → ℝ := fun x ↦ |(g : α → ℝ) x| + max ((S : α → ℝ) x) 0
  have hM_nn : 0 ≤ M := fun x ↦ add_nonneg (abs_nonneg _) (le_max_right _ _)
  have hM_mem : MemLp M q μ := (Lp.memLp g).norm.add ((Lp.memLp S).ae_eq
    (((hle_S 0).mono fun x hx ↦ (abs_nonneg _).trans hx).mono fun x hx ↦ (max_eq_left hx).symm))
  have hM_int : Integrable (fun x ↦ M x ^ q.toReal) μ :=
    (memLp_one_iff_integrable.1 (hM_mem.norm_rpow (zero_lt_one.trans_le hq1).ne' hq)).congr
      (Eventually.of_forall fun x ↦ by dsimp only; rw [Real.norm_of_nonneg (hM_nn x)])
  refine ⟨ns, M, hns_mono, hM_nn, hM_mem, hM_int, ?_, ?_, ?_⟩
  · filter_upwards [ae_all_iff.2 hsum_le] with x hx_sum
    exact tendsto_iff_norm_sub_tendsto_zero.2 <| by
      simpa [Real.norm_eq_abs] using
        (summable_of_sum_range_le (fun _ ↦ abs_nonneg _) hx_sum).tendsto_atTop_zero
  · exact Eventually.of_forall fun x ↦ le_add_of_nonneg_right (le_max_right _ _)
  · intro k; filter_upwards [hle_S k] with x hx
    calc |f (ns k) x| = |(f (ns k) x - g x) + g x| := by ring_nf
      _ ≤ |f (ns k) x - g x| + |g x| := abs_add_le _ _
      _ ≤ max ((S : α → ℝ) x) 0 + |g x| := add_le_add_left (hx.trans (le_max_left _ _)) _
      _ = M x := add_comm _ _

end SequentialConvergence

end CompactEmbedding

/-! ### 3. Nonlocal Strong Positivity Principle -/

section StrongPositivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_of_memOrlicz_pairing {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {f g : α → ℝ}
    (hf : MemOrlicz (toYoungFunction Φ) f μ)
    (hg : MemOrlicz (toYoungFunction (nComplement Φ)) g μ) :
    Integrable (fun x ↦ f x * g x) μ := by
  refine ⟨hf.aestronglyMeasurable.mul hg.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have h1 := lintegral_enorm_mul_le_two_mul_eLuxemburgNorm hΦ.isYoungFunction
    hf.aestronglyMeasurable hg.aestronglyMeasurable
  rw [← toYoungFunction_nComplement hΦ] at h1
  refine (lintegral_mono fun x ↦ ?_).trans_lt (h1.trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hf.eLuxemburgNorm_lt_top)
      hg.eLuxemburgNorm_lt_top))
  rw [eNorm_mul]

private lemma barrier_nonlocal_meas_and_nonneg {s : ℝ} {a : ℝ → ℝ} (ha : IsNFunctionDensity a)
    {w : E → ℝ} (hwm : Measurable w) {ε : ℝ} (hε : 0 < ε) :
    Measurable (fun z : E × E ↦
      -((fractionalDiffQuotient s w z * a |fractionalDiffQuotient s w z|) *
        (ε⁻¹ * fractionalDiffQuotient s (fun x ↦ max 0 (ε - w x)) z))) ∧
    ∀ z : E × E, 0 ≤ -((fractionalDiffQuotient s w z * a |fractionalDiffQuotient s w z|) *
      (ε⁻¹ * fractionalDiffQuotient s (fun x ↦ max 0 (ε - w x)) z)) := by
  have hmul_meas : Measurable (fun t : ℝ ↦ t * a |t|) :=
    (funext fun t ↦ (ha.hasDerivAt_all t).deriv.symm :
      (fun t : ℝ ↦ t * a |t|) = deriv (nFunctionOfDensity a)) ▸
      measurable_deriv (nFunctionOfDensity a)
  have hnorm : Measurable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ s) :=
    (measurable_fst.sub measurable_snd).norm.pow_const s
  refine ⟨((hmul_meas.comp (((hwm.comp measurable_fst).sub (hwm.comp measurable_snd)).div
    hnorm)).mul (((((measurable_const.max (measurable_const.sub hwm)).comp measurable_fst).sub
      ((measurable_const.max (measurable_const.sub hwm)).comp measurable_snd)).div
      hnorm).const_mul ε⁻¹)).neg, fun z ↦ ?_⟩
  by_cases hw_eq : w z.1 = w z.2
  · simp [fractionalDiffQuotient_apply, hw_eq]
  · have hq_ne : (w z.1 - w z.2) / ‖z.1 - z.2‖ ^ s ≠ 0 := div_ne_zero (sub_ne_zero.2 hw_eq)
      (Real.rpow_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hw_eq (congrArg w h))) s).ne'
    have ha_pos : 0 < a |(w z.1 - w z.2) / ‖z.1 - z.2‖ ^ s| :=
      (isNFunctionDensity_iff.1 ha).2.1 _ (abs_pos.2 hq_ne)
    dsimp only [fractionalDiffQuotient_apply]; rw [neg_nonneg]
    have hanti : (w z.1 - w z.2) * (max 0 (ε - w z.1) - max 0 (ε - w z.2)) ≤ 0 := by
      rcases le_total (w z.1) (w z.2) with hle | hle
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hle)
          (sub_nonneg.2 (max_le_max_left 0 (sub_le_sub_left hle _)))
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hle)
          (sub_nonpos.2 (max_le_max_left 0 (sub_le_sub_left hle _)))
    rw [show ((w z.1 - w z.2) / ‖z.1 - z.2‖ ^ s * a |(w z.1 - w z.2) / ‖z.1 - z.2‖ ^ s|) *
        (ε⁻¹ * ((max 0 (ε - w z.1) - max 0 (ε - w z.2)) / ‖z.1 - z.2‖ ^ s)) =
        ((w z.1 - w z.2) * (max 0 (ε - w z.1) - max 0 (ε - w z.2))) *
        (a |(w z.1 - w z.2) / ‖z.1 - z.2‖ ^ s| * ε⁻¹ / (‖z.1 - z.2‖ ^ s * ‖z.1 - z.2‖ ^ s))
      by ring]
    exact mul_nonpos_of_nonpos_of_nonneg hanti
      (div_nonneg (mul_nonneg ha_pos.le (inv_nonneg.2 hε.le)) (mul_self_nonneg _))

private lemma ae_liminf_ofReal_eq_zero_of_le_tendsto {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {G : ℕ → α → ℝ} (hG_meas : ∀ n, Measurable (G n))
    (hG_nn : ∀ n z, 0 ≤ G n z) (hG_int : ∀ n, Integrable (G n) ν)
    {u : ℕ → ℝ} (h_le : ∀ n, ∫ z, G n z ∂ν ≤ u n) (hu_tend : Tendsto u atTop (𝓝 0)) :
    ∀ᵐ z ∂ν, Filter.liminf (fun n ↦ ENNReal.ofReal (G n z)) atTop = 0 := by
  refine (lintegral_eq_zero_iff
    (Measurable.liminf fun n ↦ ENNReal.measurable_ofReal.comp (hG_meas n))).1 ?_
  refine nonpos_iff_eq_zero.1 <|
    (lintegral_liminf_le fun n ↦ ENNReal.measurable_ofReal.comp (hG_meas n)).trans ?_
  have h_le' : ∀ n, ∫⁻ z, ENNReal.ofReal (G n z) ∂ν ≤ ENNReal.ofReal (u n) := fun n ↦
    (ofReal_integral_eq_lintegral_ofReal (hG_int n) (Eventually.of_forall (hG_nn n))).symm ▸
      ENNReal.ofReal_le_ofReal (h_le n)
  have h_tend0 : Tendsto (fun n ↦ ENNReal.ofReal (u n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hu_tend
  exact (liminf_le_liminf (Eventually.of_forall h_le')).trans_eq h_tend0.liminf_eq

/-- **Nonlocal strong positivity principle in `W^{s,\Phi}(\Omega)`**: on any bounded domain
`Ω ⊆ E`, if `u ∈ FractionalOrliczSobolev s Φ Ω` satisfies `u ≥ 0` a.e. on `Ω`, `u ≠ 0` a.e.
on `Ω`, and `u` is a weak supersolution of `(-Δ)_a^s u + a(|u|) u ≥ 0` against all nonnegative
test functions `φ ∈ FractionalOrliczSobolev s Φ Ω`, then `u > 0` almost everywhere on `Ω`. -/
theorem ae_pos_of_nonneg_ne_zero_weakSupersolution {s : ℝ} {a Φ : ℝ → ℝ}
    [hΦ : Fact (IsNFunction Φ)] (ha : IsNFunctionDensity a) (hΦ_eq : Φ = nFunctionOfDensity a)
    {φm φp : ℝ} (hφm : 1 < φm) (hφmp : φm ≤ φp) (hsim : HasSimonenkoBounds a Φ φm φp)
    {Ω : Set E} (hΩ_bdd : Bornology.IsBounded Ω) (u : FractionalOrliczSobolev s Φ Ω)
    (hu_nn : 0 ≤ᵐ[volume.restrict Ω] (u : E → ℝ))
    (hu_ne : ¬ (u : E → ℝ) =ᵐ[volume.restrict Ω] 0)
    (hsup : ∀ φ : FractionalOrliczSobolev s Φ Ω,
      (0 ≤ᵐ[volume.restrict Ω] (φ : E → ℝ)) →
      0 ≤ (∫ z, (fractionalDiffQuotient s u z * a |fractionalDiffQuotient s u z|) *
          fractionalDiffQuotient s φ z ∂fractionalKernelMeasure E Ω) +
        ∫ x in Ω, (u x * a |u x|) * φ x) :
    ∀ᵐ x ∂volume.restrict Ω, 0 < u x := by
  let μ : Measure E := volume.restrict Ω
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · by_contra hnot
    have hex0 : ∃ x₀ : E, (u : E → ℝ) x₀ = 0 := by
      by_contra hall; push Not at hall
      exact hnot (hu_nn.mono fun x hx ↦ lt_of_le_of_ne hx (Ne.symm (hall x)))
    obtain ⟨x₀, hx₀⟩ := hex0
    exact hu_ne (EventuallyEq.of_eq (funext fun x ↦ by rw [Subsingleton.elim x x₀, hx₀]; rfl))
  · have hfin_μ : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩ_bdd.measure_lt_top.ne
    let ν : Measure (E × E) := fractionalKernelMeasure E Ω
    let w : E → ℝ := (OrliczSpace.aestronglyMeasurable u.toOrlicz).mk (u : E → ℝ)
    have hwm : Measurable w :=
      (OrliczSpace.aestronglyMeasurable u.toOrlicz).stronglyMeasurable_mk.measurable
    have huw : (u : E → ℝ) =ᵐ[μ] w := (OrliczSpace.aestronglyMeasurable u.toOrlicz).ae_eq_mk
    have hw_nn : 0 ≤ᵐ[μ] w := by filter_upwards [hu_nn, huw] with x h1 h2; rwa [← h2]
    by_contra hnot
    have hnot_w : ¬ ∀ᵐ x ∂μ, 0 < w x := fun hw_pos ↦
      hnot (by filter_upwards [hw_pos, huw] with x h1 h2; rwa [h2])
    let Z : Set E := {x : E | w x = 0}
    let P : Set E := {y : E | 0 < w y}
    have hZ_pos : 0 < μ Z := pos_iff_ne_zero.2 fun hZ0 ↦ hnot_w <| by
      have hZ_ae : ∀ᵐ x ∂μ, w x ≠ 0 := ae_iff.2 (by simpa [Z] using hZ0)
      filter_upwards [hw_nn, hZ_ae] with x h1 h2
      exact lt_of_le_of_ne h1 h2.symm
    have hP_pos : 0 < μ P := pos_iff_ne_zero.2 fun hP0 ↦ hu_ne <| huw.trans <| by
      have hP_ae : ∀ᵐ x ∂μ, ¬ 0 < w x := ae_iff.2 (by simpa [P] using hP0)
      filter_upwards [hw_nn, hP_ae] with x h1 h2
      exact le_antisymm (not_lt.1 h2) h1
    have hZP_pos : 0 < ν (Z ×ˢ P) := by
      dsimp only [ν]
      have hker_m : Measurable (fun z : E × E ↦ ‖z.1 - z.2‖ₑ ^ (-(Module.finrank ℝ E : ℝ))) :=
        (continuous_fst.sub continuous_snd).eNorm.measurable.pow_const _
      have hZP_meas : MeasurableSet (Z ×ˢ P) :=
        (hwm (measurableSet_singleton 0)).prod (measurableSet_lt measurable_const hwm)
      rw [fractionalKernelMeasure_def, withDensity_apply _ hZP_meas, setLIntegral_pos_iff hker_m]
      refine (ENNReal.mul_pos hZ_pos.ne' hP_pos.ne').trans_le ?_
      rw [← Measure.prod_prod]
      refine measure_mono fun z hz ↦ ⟨?_, hz⟩
      have hxy : z.1 ≠ z.2 := fun h ↦ by
        have hz1 : w z.1 = 0 := hz.1; have hz2 : 0 < w z.2 := hz.2; rw [h] at hz1; linarith
      exact (ENNReal.rpow_pos (by simp [sub_eq_zero, hxy]) eNorm_lt_top.ne).ne'
    let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hε_pos : ∀ n, 0 < ε n := fun n ↦ by positivity
    let φ : ℕ → FractionalOrliczSobolev s Φ Ω := fun n ↦ epsSubPosPart hΩ_bdd (ε n) u
    have hφ_ae : ∀ n, (φ n : E → ℝ) =ᵐ[μ] fun x ↦ max 0 (ε n - w x) := fun n ↦
      (coeFn_epsSubPosPart hΩ_bdd (ε n) u).trans (huw.mono fun x hx ↦ by dsimp only; rw [hx])
    have hφ_nn : ∀ n, 0 ≤ᵐ[μ] (φ n : E → ℝ) := fun n ↦
      (hφ_ae n).mono fun _ hx ↦ hx ▸ le_max_left 0 _
    let F_loc : E → ℝ := fun x ↦ u x * a |u x|
    have hF_loc_mem : MemOrlicz (toYoungFunction (nComplement Φ)) F_loc μ :=
      OrliczSpace.memOrlicz_nemytskii ha hΦ_eq hφm hφmp hsim u.toOrlicz
    have hF_loc_int : Integrable F_loc μ :=
      (integrable_of_memOrlicz_pairing hΦ.out (f := fun _ : E ↦ (1 : ℝ)) (g := F_loc)
        (memFractionalOrliczSobolev_const (s := s) (Φ := Φ) hΩ_bdd 1).1 hF_loc_mem).congr
        (Eventually.of_forall fun _ ↦ one_mul _)
    let L : ℕ → E → ℝ := fun n x ↦ F_loc x * ((ε n)⁻¹ * φ n x)
    have hL_bd : ∀ n, ∀ᵐ x ∂μ, ‖L n x‖ ≤ ‖F_loc x‖ := fun n ↦ by
      filter_upwards [hw_nn, hφ_ae n] with x hwx hφx
      change 0 ≤ w x at hwx; dsimp only [L]
      rw [hφx, norm_mul, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 (hε_pos n).le)
        (le_max_left 0 _))]
      exact mul_le_of_le_one_right (norm_nonneg _)
        ((inv_mul_le_iff₀ (hε_pos n)).2 ((max_le (hε_pos n).le (by linarith)).trans_eq
          (mul_one _).symm))
    have hL_tend : ∀ᵐ x ∂μ, Tendsto (fun n ↦ L n x) atTop (𝓝 ((0 : E → ℝ) x)) := by
      filter_upwards [hw_nn, huw, ae_all_iff.2 hφ_ae] with x hwx hux hφx
      rcases eq_or_lt_of_le hwx with hw0 | hw_pos
      · refine tendsto_const_nhds.congr fun n ↦ ?_
        have hu0 : (u : E → ℝ) x = 0 := hux.trans hw0.symm; simp [L, F_loc, hu0]
      · obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hw_pos
        refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun n hn ↦ ?_
        have hε_le : ε n ≤ 1 / ((N₀ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
        simp [L, hφx n, max_eq_left (by linarith : ε n - w x ≤ 0)]
    have hL_int_tend : Tendsto (fun n ↦ ∫ x in Ω, L n x) atTop (𝓝 0) := by
      simpa using tendsto_integral_of_dominated_convergence (f := (0 : E → ℝ)) (fun x ↦ ‖F_loc x‖)
        (fun n ↦ hF_loc_mem.aestronglyMeasurable.mul
          ((OrliczSpace.aestronglyMeasurable (φ n).toOrlicz).const_mul (ε n)⁻¹))
        hF_loc_int.norm hL_bd hL_tend
    let F_nl : E × E → ℝ := fun z ↦
      fractionalDiffQuotient s u z * a |fractionalDiffQuotient s u z|
    have hF_nl_mem : MemOrlicz (toYoungFunction (nComplement Φ)) F_nl ν :=
      (OrliczSpace.memOrlicz_nemytskii ha hΦ_eq hφm hφmp hsim (diffQuotientCLM u)).congr_ae
        ((coeFn_diffQuotientₗ u).mono fun z hz ↦ by
          dsimp only [F_nl]; rw [diffQuotientCLM_apply, hz])
    let G : ℕ → E × E → ℝ := fun n z ↦
      -((fractionalDiffQuotient s w z * a |fractionalDiffQuotient s w z|) *
        ((ε n)⁻¹ * fractionalDiffQuotient s (fun x ↦ max 0 (ε n - w x)) z))
    have hG_int_le : ∀ n, Integrable (G n) ν ∧ ∫ z, G n z ∂ν ≤ ∫ x in Ω, L n x := fun n ↦ by
      let H_n : E × E → ℝ := fun z ↦ ((ε n)⁻¹ * fractionalDiffQuotient s (φ n) z) * F_nl z
      have hH_mem : MemOrlicz (toYoungFunction Φ)
          (fun z ↦ (ε n)⁻¹ * fractionalDiffQuotient s (φ n) z) ν := by
        simpa [fractionalDiffQuotient_smul, Pi.smul_def, smul_eq_mul] using
          (φ n).memOrlicz_diffQuotient.const_smul hΦ.out.isYoungFunction (ε n)⁻¹
      have hHG : H_n =ᵐ[ν] fun z ↦ -G n z := by
        filter_upwards [fractionalDiffQuotient_congr_ae (s := s) huw,
          fractionalDiffQuotient_congr_ae (s := s) (hφ_ae n)] with z h1 h2
        dsimp only [H_n, F_nl, G]; rw [h1, h2, neg_neg, mul_comm]
      have hsup_n := mul_nonneg (inv_nonneg.2 (hε_pos n).le) (hsup (φ n) (hφ_nn n))
      rw [mul_add,
        (show (ε n)⁻¹ * ∫ z, F_nl z * fractionalDiffQuotient s (φ n) z ∂ν = ∫ z, H_n z ∂ν by
          rw [← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun z ↦ by dsimp only [H_n]; ring)),
        (show (ε n)⁻¹ * ∫ x in Ω, F_loc x * φ n x = ∫ x in Ω, L n x by
          rw [← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only [L]; ring)),
        integral_congr_ae hHG, integral_neg] at hsup_n
      exact ⟨((integrable_of_memOrlicz_pairing hΦ.out hH_mem hF_nl_mem).neg).congr
        (hHG.mono fun z hz ↦ by change -H_n z = G n z; rw [hz, neg_neg]), by linarith⟩
    have hae_lim0 : ∀ᵐ z ∂ν, Filter.liminf (fun n ↦ ENNReal.ofReal (G n z)) atTop = 0 :=
      ae_liminf_ofReal_eq_zero_of_le_tendsto (fun n ↦ (barrier_nonlocal_meas_and_nonneg ha hwm
        (hε_pos n)).1) (fun n ↦ (barrier_nonlocal_meas_and_nonneg ha hwm (hε_pos n)).2)
        (fun n ↦ (hG_int_le n).1) (fun n ↦ (hG_int_le n).2) hL_int_tend
    refine hZP_pos.ne' (measure_mono_null (fun z hz ↦ ?_) (ae_iff.1 hae_lim0))
    have hz1 : w z.1 = 0 := hz.1; have hz2 : 0 < w z.2 := hz.2
    have hr_pos : 0 < ‖z.1 - z.2‖ ^ s :=
      Real.rpow_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ by rw [h] at hz1; linarith)) s
    let c_val : ℝ := (w z.2 / ‖z.1 - z.2‖ ^ s) * a |w z.2 / ‖z.1 - z.2‖ ^ s| * (‖z.1 - z.2‖ ^ s)⁻¹
    have hc_pos : 0 < c_val := mul_pos (mul_pos (div_pos hz2 hr_pos)
      ((isNFunctionDensity_iff.1 ha).2.1 _ (abs_pos.2 (div_pos hz2 hr_pos).ne')))
      (inv_pos.2 hr_pos)
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hz2
    have hev : ∀ᶠ n in atTop, ENNReal.ofReal (G n z) = ENNReal.ofReal c_val := by
      filter_upwards [eventually_ge_atTop N₀] with n hn
      have hε_le : ε n ≤ 1 / ((N₀ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      congr 1; dsimp only [G, fractionalDiffQuotient_apply, c_val]
      rw [hz1, sub_zero, max_eq_right (hε_pos n).le, max_eq_left (by linarith), zero_sub,
        sub_zero, neg_div, abs_neg, div_eq_mul_inv (ε n), ← mul_assoc (ε n)⁻¹ (ε n) _,
        inv_mul_cancel₀ (hε_pos n).ne', one_mul]
      ring
    change Filter.liminf (fun n ↦ ENNReal.ofReal (G n z)) atTop ≠ 0
    rw [liminf_congr hev, liminf_const]
    exact (ENNReal.ofReal_pos.2 hc_pos).ne'

/-- **Nonlocal strong positivity for nonnegative Fréchet derivative of
`fractionalOrliczTotalModular`**: if `u ∈ FractionalOrliczSobolev s Φ Ω` on a bounded set `Ω`
satisfies `u ≥ 0` a.e., `u ≠ 0` a.e., and `0 ≤ fderiv ℝ (fractionalOrliczTotalModular s Φ Ω) u φ`
for all `φ ≥ 0` a.e., then `u > 0` almost everywhere on `Ω`. -/
theorem ae_pos_of_nonneg_ne_zero_fderiv_totalModular_nonneg {s : ℝ} {a Φ : ℝ → ℝ}
    [hΦ : Fact (IsNFunction Φ)] (ha : IsNFunctionDensity a) (hΦ_eq : Φ = nFunctionOfDensity a)
    {φm φp : ℝ} (hφm : 1 < φm) (hφmp : φm ≤ φp) (hsim : HasSimonenkoBounds a Φ φm φp)
    {Ω : Set E} (hΩ_bdd : Bornology.IsBounded Ω) (u : FractionalOrliczSobolev s Φ Ω)
    (hu_nn : 0 ≤ᵐ[volume.restrict Ω] (u : E → ℝ))
    (hu_ne : ¬ (u : E → ℝ) =ᵐ[volume.restrict Ω] 0)
    (hderiv : ∀ φ : FractionalOrliczSobolev s Φ Ω,
      (0 ≤ᵐ[volume.restrict Ω] (φ : E → ℝ)) →
      0 ≤ fderiv ℝ (fun w : FractionalOrliczSobolev s Φ Ω ↦
        fractionalOrliczTotalModular s Φ Ω w) u φ) :
    ∀ᵐ x ∂volume.restrict Ω, 0 < u x :=
  ae_pos_of_nonneg_ne_zero_weakSupersolution ha hΦ_eq hφm hφmp hsim hΩ_bdd u hu_nn hu_ne
    fun φ hφ ↦ (fderiv_totalModular_apply ha hΦ_eq hφm hφmp hsim u φ) ▸ hderiv φ hφ

end StrongPositivity

/-! ### 4. Double-Phase Compact Embedding Witness and Positivity Sharpness Witness -/

section Witnesses

/-- Standard `(2, 4)` double-phase density `a(t) = 1 + t^2`, generating
`Φ(t) = |t|^2 / 2 + |t|^4 / 4`. -/
def doublePhaseDensity (t : ℝ) : ℝ := 1 + t ^ 2

/-- Closed-form evaluation `nFunctionOfDensity doublePhaseDensity t = |t|^2 / 2 + |t|^4 / 4`. -/
theorem nFunctionOfDensity_doublePhaseDensity (t : ℝ) :
    nFunctionOfDensity doublePhaseDensity t = |t| ^ 2 / 2 + |t| ^ 4 / 4 := by
  rw [nFunctionOfDensity_def]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) |t|,
      HasDerivAt (fun τ : ℝ ↦ τ ^ 2 / 2 + τ ^ 4 / 4) (x * doublePhaseDensity x) x := fun x _ ↦ by
    convert ((hasDerivAt_pow 2 x).div_const 2).add ((hasDerivAt_pow 4 x).div_const 4) using 1
    dsimp [doublePhaseDensity]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_id.mul (continuous_const.add (continuous_pow 2))).intervalIntegrable 0 |t|)]
  ring

/-- `doublePhaseDensity` satisfies `IsNFunctionDensity`. -/
theorem isNFunctionDensity_doublePhaseDensity : IsNFunctionDensity doublePhaseDensity := by
  rw [isNFunctionDensity_iff]
  refine ⟨(continuous_const.add (continuous_pow 2)).continuousOn,
    fun t _ ↦ by dsimp [doublePhaseDensity]; positivity,
    fun a ha b hb hab ↦ by
      dsimp [doublePhaseDensity]
      have hsq : a ^ 2 ≤ b ^ 2 := sq_le_sq.2 (by rwa [abs_of_pos ha, abs_of_pos hb])
      calc a * (1 + a ^ 2) ≤ b * (1 + a ^ 2) := mul_le_mul_of_nonneg_right hab (by positivity)
        _ ≤ b * (1 + b ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hb.le,
    ?_, ?_⟩
  · have hc : ContinuousAt (fun t : ℝ ↦ t * (1 + t ^ 2)) 0 :=
      continuousAt_id.mul (continuousAt_const.add (continuousAt_id.pow 2))
    simpa [doublePhaseDensity] using hc.tendsto.mono_left nhdsWithin_le_nhds
  · refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    dsimp [doublePhaseDensity]; nlinarith [sq_nonneg t]

/-- `doublePhaseDensity` satisfies two-sided Simonenko bounds with sharp exponents `(2, 4)`. -/
theorem hasSimonenkoBounds_doublePhaseDensity :
    HasSimonenkoBounds doublePhaseDensity (nFunctionOfDensity doublePhaseDensity) 2 4 := by
  rw [hasSimonenkoBounds_iff]
  intro t ht
  rw [nFunctionOfDensity_doublePhaseDensity t, abs_of_pos ht]
  dsimp [doublePhaseDensity]; constructor <;> nlinarith [sq_nonneg t]

/-- **Positive double-phase witness**: on the unit ball `B(0, 1) ⊆ ℝ³` with `s = 1 / 2` and
`Φ(t) = |t|^2 / 2 + |t|^4 / 4`, `FractionalOrliczSobolev (1 / 2) Φ (ball 0 1)` admits a compact
continuous linear embedding into `L^q(B(0, 1))` for every `1 ≤ q ≤ 9 / 4`. -/
theorem exists_compactEmbeddingCLM_doublePhase_ball3 {Φ : ℝ → ℝ}
    [hΦ : Fact (IsNFunction Φ)] (hΦ_eq : Φ = nFunctionOfDensity doublePhaseDensity)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≤ ENNReal.ofReal (9 / 4)) :
    ∃ Emb : FractionalOrliczSobolev (1 / 2) Φ
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) →L[ℝ]
        Lp ℝ q (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      (∀ u, (Emb u : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[
          volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)]
        (u : EuclideanSpace ℝ (Fin 3) → ℝ)) ∧
      IsCompactOperator Emb := by
  have hsc : HasScalingBounds Φ 2 4 := by
    subst hΦ_eq
    exact isNFunctionDensity_doublePhaseDensity.hasScalingBounds (by norm_num) (by norm_num)
      hasSimonenkoBounds_doublePhaseDensity
  have hq_lt : (ENNReal.ofReal 2)⁻¹ <
      q⁻¹ + ENNReal.ofReal ((1 / 4) / (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ)) := by
    refine lt_of_lt_of_le ?_ (add_le_add_left (ENNReal.inv_le_inv.2 hq) _)
    rw [finrank_euclideanSpace_fin, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 9 / 4),
      ← ENNReal.ofReal_add (by norm_num) (by positivity)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  exact exists_compactEmbeddingCLM_of_isBoundedLipschitzDomain (by norm_num : 0 < 3)
    (isBoundedLipschitzDomain_ball3 0 one_pos) (s := 1 / 2) (s' := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsc hq_lt

/-- **Sharpness witness for strong positivity**: without the weak supersolution condition, a
nonnegative, nontrivial element `u₀ ∈ FractionalOrliczSobolev (1 / 2) Φ (ball (0 : ℝ) 1)` (namely
`x ↦ max 0 x`) can vanish on a set of strictly positive measure `(-1, 0]`. -/
theorem exists_nonneg_ne_zero_not_ae_pos_ball_real {Φ : ℝ → ℝ}
    [hΦ : Fact (IsNFunction Φ)] :
    ∃ u₀ : FractionalOrliczSobolev (1 / 2) Φ (Metric.ball (0 : ℝ) 1),
      (0 ≤ᵐ[volume.restrict (Metric.ball (0 : ℝ) 1)] (u₀ : ℝ → ℝ)) ∧
      ¬ ((u₀ : ℝ → ℝ) =ᵐ[volume.restrict (Metric.ball (0 : ℝ) 1)] 0) ∧
      ¬ (∀ᵐ x ∂volume.restrict (Metric.ball (0 : ℝ) 1), 0 < u₀ x) := by
  let B : Set ℝ := Metric.ball (0 : ℝ) 1
  have hmem : MemFractionalOrliczSobolev (1 / 2) Φ B (fun x : ℝ ↦ max 0 x) :=
    memFractionalOrliczSobolev_of_lipschitzOn hΦ.out isOpen_ball.measurableSet isBounded_ball
      (by norm_num) (by norm_num) (K := 1) (B := 1)
      (fun x hx ↦ by
        rw [abs_of_nonneg (le_max_left 0 x)]
        exact max_le zero_le_one ((le_abs_self x).trans (mem_ball_zero_iff.1 hx).le))
      ((LipschitzWith.of_dist_le_mul fun a b ↦ by
        simp only [NNReal.coe_one, one_mul, Real.dist_eq]
        cases le_total 0 a <;> cases le_total 0 b <;>
          simp only [max_eq_left, max_eq_right, *] <;> rw [abs_le] <;>
          constructor <;> linarith [le_abs_self (a - b), neg_abs_le (a - b)]).lipschitzOnWith)
  let u₀ : FractionalOrliczSobolev (1 / 2) Φ B := hmem.toSpace
  have hu₀_ae : (u₀ : ℝ → ℝ) =ᵐ[volume.restrict B] fun x : ℝ ↦ max 0 x := coeFn_toSpace hmem
  have hIoo : ∀ {a b : ℝ} (P : ℝ → Prop), a < b → (-1 : ℝ) ≤ a → b ≤ 1 →
      (∀ᵐ x ∂volume.restrict B, P x) → (∀ x ∈ Set.Ioo a b, ¬ P x) → False :=
    fun {a b} P hab ha hb hae hnp ↦ by
      have hsub : Set.Ioo a b ⊆ B := fun x hx ↦
        mem_ball_zero_iff.2 (abs_lt.2 ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩)
      have h0 : volume (Set.Ioo a b) = 0 := nonpos_iff_eq_zero.1 <| by
        rw [← Measure.restrict_eq_self _ hsub]
        exact (measure_mono fun x hx ↦ hnp x hx).trans_eq (ae_iff.1 hae)
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at h0
      exact hab.not_ge h0
  refine ⟨u₀, hu₀_ae.mono fun x hx ↦ hx ▸ le_max_left 0 x, fun h0 ↦ ?_, fun hpos ↦ ?_⟩
  · exact hIoo (fun x ↦ max 0 x = 0) zero_lt_one (by norm_num) le_rfl (hu₀_ae.symm.trans h0)
      fun x hx ↦ by change max 0 x ≠ 0; rw [max_eq_right hx.1.le]; exact hx.1.ne'
  · exact hIoo (fun x ↦ 0 < max 0 x) (by norm_num : (-1 : ℝ) < 0) le_rfl zero_le_one
      (by filter_upwards [hpos, hu₀_ae] with x h1 h2; rwa [← h2])
      fun x hx ↦ by rw [max_eq_left hx.2.le]; exact lt_irrefl 0

end Witnesses

end FractionalOrliczSobolev

end MeasureTheory

end
