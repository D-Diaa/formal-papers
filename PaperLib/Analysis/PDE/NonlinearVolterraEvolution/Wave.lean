/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.NonlinearVolterraEvolution.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Nonlinear Wave-Type Volterra Evolution, Small-Data Theory, and $L^2(0, T)$ Decay

This module develops local large-data and fixed-horizon/global small-data existence and uniqueness
for the nonlinear wave-type Volterra evolution equation
$$u(t) = u_0 + t u_1 + \int_0^t (t - \tau)\,b(\tau)\,|B u(\tau)|^p\,d\tau$$
in $L^2(\mu; \mathbb{C})$, establishes the $L^2(0, T)$ decay-monotonicity obstruction showing that
any coefficient satisfying $\|b\|_{L^2(0, T)} \le c\,T^{-\gamma}$ ($\gamma > 0$) for all $T > 0$
vanishes almost everywhere on $(0, \infty)$, and provides concrete nontrivial positive and negative
witnesses on `(Fin 2, Measure.count)`.

## Main declarations

* `MeasureTheory.exists_isWaveVolterraSolOn_local`: local existence and uniqueness on `[0, T*]`
  (`0 < T* ≤ T`) for arbitrary `u₀, u₁ ∈ L²(μ)` and `b ∈ L²(0, T)`.
* `MeasureTheory.exists_isWaveVolterraSolOn_of_small_data`: fixed-horizon `[0, T]` existence for
  sufficiently small initial data `u₀` (with `u₁ = 0`) and arbitrary `b ∈ L²(0, T)`.
* `MeasureTheory.exists_isGlobalWaveVolterraSol_of_small_data`: global existence on `[0, ∞)` for
  sufficiently small initial data `u₀` (independent of `T`, with `u₁ = 0`) under the weighted
  half-line integrability condition $\tau \mapsto (1 + \tau)^p b(\tau) \in L^1(0, \infty)$.
* `MeasureTheory.ae_zero_of_eLpNorm_Ioo_le_rpow_neg`: monotonicity obstruction proving that
  `∀ T > 0, eLpNorm b 2 (volume.restrict (Ioo 0 T)) ≤ ENNReal.ofReal (c * T ^ (-γ))` (`γ > 0`)
  implies `b =ᵐ[volume.restrict (Ioi 0)] 0`.
* `MeasureTheory.exists_nonlinearVolterra_positive_witness` and
  `MeasureTheory.exists_nonlinearVolterra_negative_witness`: concrete nontrivial positive and
  negative witnesses on `(Fin 2, Measure.count)`.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace MeasureTheory

/-! ### Wave kernel integral estimates -/

section WaveIntegralHelpers

private lemma exists_norm_bound_on_Icc {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T)) :
    ∃ C ≥ 0, ∀ t ∈ Icc 0 T, ‖g t‖ ≤ C := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hg.norm).isBounded.subset_closedBall 0
  refine ⟨max M 0, le_max_right _ _, fun t ht ↦ ?_⟩
  have hmem : ‖g t‖ ∈ Metric.closedBall (0 : ℝ) M := hM ⟨t, ht, rfl⟩
  have h1 : ‖g t‖ ≤ M := by
    simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] using hmem
  exact h1.trans (le_max_left _ _)

private lemma restrict_Ioc_le_restrict_Ioo {T t : ℝ} (ht : t ≤ T) :
    (volume : Measure ℝ).restrict (Ioc 0 t) ≤ volume.restrict (Ioo 0 T) :=
  (Measure.restrict_mono (Ioc_subset_Ioc_right ht) le_rfl).trans_eq
    (Measure.restrict_congr_set Ioo_ae_eq_Ioc).symm

private lemma integrableOn_Ioc_of_memLp_Ioo {T : ℝ} {b : ℝ → ℝ}
    (hb : MemLp b 2 (volume.restrict (Ioo 0 T))) {t : ℝ} (ht : t ≤ T) :
    IntegrableOn b (Ioc 0 t) volume :=
  (hb.mono_measure (restrict_Ioc_le_restrict_Ioo ht)).integrable (by norm_num)

private lemma intervalIntegral_abs_le_sqrt_mul_eLpNorm {T : ℝ}
    {b : ℝ → ℝ} (hb : MemLp b 2 (volume.restrict (Ioo 0 T)))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ τ in (0 : ℝ)..t, |b τ| ≤
      Real.sqrt t * (eLpNorm b 2 (volume.restrict (Ioo 0 T))).toReal := by
  rcases ht.1.eq_or_lt with rfl | htpos
  · simp
  have hmeas_le := restrict_Ioc_le_restrict_Ioo ht.2
  have hb_Ioc : MemLp b 2 (volume.restrict (Ioc 0 t)) := hb.mono_measure hmeas_le
  have h1_Ioc : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioc 0 t)) := memLp_const 1
  have hprod : eLpNorm b 1 (volume.restrict (Ioc 0 t)) ≤
      eLpNorm (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioc 0 t)) *
        eLpNorm b 2 (volume.restrict (Ioc 0 t)) := by
    have h := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
      (μ := volume.restrict (Ioc 0 t)) h1_Ioc.aestronglyMeasurable hb_Ioc.aestronglyMeasurable
    have heq : ((fun _ : ℝ ↦ (1 : ℝ)) • b) = b := by ext τ; simp
    rwa [heq] at h
  have hμ_ne : (volume : Measure ℝ).restrict (Ioc 0 t) ≠ 0 := by
    intro h0
    have hvol : volume (Ioc (0 : ℝ) t) = 0 := by
      simpa using congrArg (fun ν : Measure ℝ ↦ ν univ) h0
    rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_eq_zero] at hvol
    linarith
  have h1_norm : eLpNorm (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioc 0 t)) =
      ENNReal.ofReal (Real.sqrt t) := by
    rw [eLpNorm_const (1 : ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ 0) hμ_ne]
    simp only [eNorm_one, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]
    rw [one_mul, ENNReal.ofReal_rpow_of_nonneg ht.1 (by norm_num)]
  have hb_Ioc_int : Integrable b (volume.restrict (Ioc 0 t)) := hb_Ioc.integrable (by norm_num)
  have hint_eq : ∫ τ in (0 : ℝ)..t, |b τ| =
      (eLpNorm b 1 (volume.restrict (Ioc 0 t))).toReal := by
    rw [intervalIntegral.integral_of_le ht.1,
      eLpNorm_one_eq_lintegral_eNorm hb_Ioc_int.aestronglyMeasurable]
    have hlint : ∫⁻ τ in Ioc 0 t, ‖b τ‖ₑ = ∫⁻ τ in Ioc 0 t, ENNReal.ofReal |b τ| := by
      congr 1; ext τ; exact Real.eNorm_eq_ofReal_abs _
    have hlint2 : ∫⁻ τ in Ioc 0 t, ENNReal.ofReal |b τ| =
        ENNReal.ofReal (∫ τ in Ioc 0 t, |b τ|) :=
      (ofReal_integral_eq_lintegral_ofReal hb_Ioc_int.abs
        (Eventually.of_forall fun _ ↦ abs_nonneg _)).symm
    rw [hlint, hlint2, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
  rw [hint_eq]
  have hle_enn : eLpNorm b 1 (volume.restrict (Ioc 0 t)) ≤
      ENNReal.ofReal (Real.sqrt t) * eLpNorm b 2 (volume.restrict (Ioo 0 T)) :=
    (by simpa [h1_norm] using hprod : eLpNorm b 1 _ ≤ _).trans
      (mul_le_mul_right (eLpNorm_mono_measure b hmeas_le) _)
  have htoReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb.eLpNorm_ne_top) hle_enn
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg t)] at htoReal

private lemma intervalIntegrable_smul_of_integrableOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {T : ℝ} {w : ℝ → ℝ} (hw : IntegrableOn w (Ioc 0 T) volume)
    {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T)) {s : ℝ} (hs : s ∈ Icc 0 T) :
    IntervalIntegrable (fun τ ↦ (w τ : ℂ) • g τ) volume 0 s := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1]
  have hw' := hw.mono_set (Ioc_subset_Ioc_right hs.2)
  obtain ⟨M, _, hM⟩ := exists_norm_bound_on_Icc hg
  have hmeas : AEStronglyMeasurable (fun τ ↦ (w τ : ℂ) • g τ) (volume.restrict (Ioc 0 s)) :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hw'.aestronglyMeasurable).smul
      ((hg.mono fun _ (hτ : _ ∈ Ioc 0 s) ↦ ⟨hτ.1.le, hτ.2.trans hs.2⟩).aestronglyMeasurable
        measurableSet_Ioc)
  refine (hw'.norm.const_mul M).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  rw [norm_smul, Complex.norm_real, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM τ ⟨hτ.1.le, hτ.2.trans hs.2⟩) (norm_nonneg _)

private lemma intervalIntegrable_wave_term {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : ℝ} {b : ℝ → ℝ} (hb : IntegrableOn b (Ioc 0 T) volume)
    {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T)) (t : ℝ) {s : ℝ} (hs : s ∈ Icc 0 T) :
    IntervalIntegrable (fun τ ↦ (((t - τ) * b τ : ℝ) : ℂ) • g τ) volume 0 s := by
  have hg' : ContinuousOn (fun τ : ℝ ↦ (((t - τ : ℝ) : ℂ) • g τ)) (Icc 0 T) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn.smul hg
  have h := intervalIntegrable_smul_of_integrableOn hb hg' hs
  have heq : (fun τ : ℝ ↦ (b τ : ℂ) • (((t - τ : ℝ) : ℂ) • g τ)) =
      (fun τ : ℝ ↦ (((t - τ) * b τ : ℝ) : ℂ) • g τ) := by
    ext τ; rw [smul_smul, ← Complex.ofReal_mul, mul_comm]
  rwa [heq] at h

private lemma continuousOn_wave_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : ℝ} (hT : 0 ≤ T) {b : ℝ → ℝ} (hb : IntegrableOn b (Ioc 0 T) volume)
    {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T)) :
    ContinuousOn
      (fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t, (((t - τ) * b τ : ℝ) : ℂ) • g τ) (Icc 0 T) := by
  have hint_g1 : IntervalIntegrable (fun τ ↦ (b τ : ℂ) • g τ) volume 0 T :=
    intervalIntegrable_smul_of_integrableOn hb hg (Set.right_mem_Icc.mpr hT)
  have hint_g2 : IntervalIntegrable (fun τ ↦ ((τ * b τ : ℝ) : ℂ) • g τ) volume 0 T := by
    have hg' : ContinuousOn (fun τ : ℝ ↦ (τ : ℂ) • g τ) (Icc 0 T) :=
      Complex.continuous_ofReal.continuousOn.smul hg
    have h := intervalIntegrable_smul_of_integrableOn hb hg' (Set.right_mem_Icc.mpr hT)
    have heq : (fun τ : ℝ ↦ (b τ : ℂ) • ((τ : ℂ) • g τ)) =
        (fun τ : ℝ ↦ ((τ * b τ : ℝ) : ℂ) • g τ) := by
      ext τ; rw [smul_smul, ← Complex.ofReal_mul, mul_comm]
    rwa [heq] at h
  have h1 : ContinuousOn (fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t, (b τ : ℂ) • g τ) (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hint_g1
      (by rw [Set.uIcc_of_le hT]; exact Set.left_mem_Icc.mpr hT)
    rwa [Set.uIcc_of_le hT] at h
  have h2 : ContinuousOn (fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t, ((τ * b τ : ℝ) : ℂ) • g τ) (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hint_g2
      (by rw [Set.uIcc_of_le hT]; exact Set.left_mem_Icc.mpr hT)
    rwa [Set.uIcc_of_le hT] at h
  have hcomb : ContinuousOn (fun t : ℝ ↦ (t : ℂ) • (∫ τ in (0 : ℝ)..t, (b τ : ℂ) • g τ) -
      ∫ τ in (0 : ℝ)..t, ((τ * b τ : ℝ) : ℂ) • g τ) (Icc 0 T) :=
    (Complex.continuous_ofReal.continuousOn.smul h1).sub h2
  refine hcomb.congr fun t ht ↦ ?_
  dsimp only
  have ht1 := hint_g1.mono_set
    (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
  have ht2 := hint_g2.mono_set
    (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
  have hsmul : (t : ℂ) • ∫ τ in (0 : ℝ)..t, (b τ : ℂ) • g τ =
      ∫ τ in (0 : ℝ)..t, (t : ℂ) • ((b τ : ℂ) • g τ) :=
    (intervalIntegral.integral_smul (t : ℂ) (fun τ ↦ (b τ : ℂ) • g τ)).symm
  have hsub_int :
      (∫ τ in (0 : ℝ)..t, (t : ℂ) • ((b τ : ℂ) • g τ)) -
          ∫ τ in (0 : ℝ)..t, ((τ * b τ : ℝ) : ℂ) • g τ =
        ∫ τ in (0 : ℝ)..t, (t : ℂ) • ((b τ : ℂ) • g τ) - ((τ * b τ : ℝ) : ℂ) • g τ :=
    (intervalIntegral.integral_sub (ht1.smul (t : ℂ)) ht2).symm
  rw [hsmul, hsub_int]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [smul_smul, ← Complex.ofReal_mul, ← sub_smul, ← Complex.ofReal_sub, sub_mul]

private lemma norm_wave_integral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T Tstar : ℝ} (hTstar_le : Tstar ≤ T) {b : ℝ → ℝ}
    (hb : MemLp b 2 (volume.restrict (Ioo 0 T))) {t : ℝ} (ht : t ∈ Icc 0 Tstar)
    {C : ℝ} (hC : 0 ≤ C) {g : ℝ → E} (hg_bound : ∀ τ ∈ Icc 0 Tstar, ‖g τ‖ ≤ C) :
    ‖∫ τ in (0 : ℝ)..t, (((t - τ) * b τ : ℝ) : ℂ) • g τ‖ ≤
      t * (Real.sqrt t * (eLpNorm b 2 (volume.restrict (Ioo 0 T))).toReal) * C := by
  have hb_int := integrableOn_Ioc_of_memLp_Ioo hb (ht.2.trans hTstar_le)
  have hint_b : IntervalIntegrable (fun τ ↦ (t * C) * |b τ|) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr (hb_int.abs.const_mul (t * C))
  have hnorm_le : ‖∫ τ in (0 : ℝ)..t, (((t - τ) * b τ : ℝ) : ℂ) • g τ‖ ≤
      ∫ τ in (0 : ℝ)..t, (t * C) * |b τ| := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_ hint_b
    refine Eventually.of_forall fun τ hτ ↦ ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have htτ : |t - τ| ≤ t := by rw [abs_of_nonneg (sub_nonneg.mpr hτ.2)]; linarith [hτ.1]
    have hgτ : ‖g τ‖ ≤ C := hg_bound τ ⟨hτ.1.le, hτ.2.trans ht.2⟩
    have hstep1 : |t - τ| * |b τ| * ‖g τ‖ ≤ t * |b τ| * C :=
      mul_le_mul (mul_le_mul_of_nonneg_right htτ (abs_nonneg _)) hgτ (norm_nonneg _)
        (mul_nonneg ht.1 (abs_nonneg _))
    linarith
  have hcs := intervalIntegral_abs_le_sqrt_mul_eLpNorm hb ⟨ht.1, ht.2.trans hTstar_le⟩
  calc ‖∫ τ in (0 : ℝ)..t, (((t - τ) * b τ : ℝ) : ℂ) • g τ‖
      ≤ ∫ τ in (0 : ℝ)..t, (t * C) * |b τ| := hnorm_le
    _ = (t * C) * ∫ τ in (0 : ℝ)..t, |b τ| := intervalIntegral.integral_const_mul _ _
    _ ≤ (t * C) * (Real.sqrt t * (eLpNorm b 2 (volume.restrict (Ioo 0 T))).toReal) :=
        mul_le_mul_of_nonneg_left hcs (mul_nonneg ht.1 hC)
    _ = t * (Real.sqrt t * (eLpNorm b 2 (volume.restrict (Ioo 0 T))).toReal) * C := by ring

end WaveIntegralHelpers

/-! ### Local and global existence and uniqueness for wave-type Volterra equations -/

section WaveExistence

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Shared contraction fixed-point engine for the wave-type Volterra equation on `[0, T*]`. -/
private lemma exists_isWaveVolterraSolOn_of_contraction {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal (2 * p))]
    (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ (ENNReal.ofReal (2 * p)) μ)
    {T Tstar R : ℝ} (hTstar_pos : 0 < Tstar) (hTstar_le : Tstar ≤ T) (hR_pos : 0 < R)
    {b : ℝ → ℝ} (hb : MemLp b 2 (volume.restrict (Ioo 0 T))) (u₀ u₁ : Lp ℂ 2 μ)
    (hmaps : ‖u₀‖ + Tstar * ‖u₁‖ +
      Tstar * (Real.sqrt Tstar * (eLpNorm b 2 (volume.restrict (Ioo 0 T))).toReal) *
        (‖B‖ ^ p * R ^ p) ≤ R)
    (hlip : Tstar * (Real.sqrt Tstar * (eLpNorm b 2 (volume.restrict (Ioo 0 T))).toReal) *
      (2 * p * ‖B‖ ^ p * R ^ (p - 1)) ≤ 1 / 2) :
    ∃ u : ℝ → Lp ℂ 2 μ,
      IsWaveVolterraSolOn hp B b u₀ u₁ Tstar u ∧ MemLp u ∞ (volume.restrict (Ioo 0 Tstar)) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 ≤ p - 1 := by linarith
  have hTstar_nn : 0 ≤ Tstar := hTstar_pos.le
  let bNorm : ℝ := (eLpNorm b 2 (volume.restrict (Ioo 0 T))).toReal
  have hbNorm_nn : 0 ≤ bNorm := ENNReal.toReal_nonneg
  have hb_int := integrableOn_Ioc_of_memLp_Ioo hb hTstar_le
  let I : Type := Icc (0 : ℝ) Tstar
  have : CompleteSpace C(I, Lp ℂ 2 μ) :=
    (ContinuousMap.isometryEquivBoundedOfCompact I (Lp ℂ 2 μ)).completeSpace
  let S : Set C(I, Lp ℂ 2 μ) := {f : C(I, Lp ℂ 2 μ) | ‖f‖ ≤ R}
  have hS_complete : IsComplete S := (isClosed_le continuous_norm continuous_const).isComplete
  let Φ : C(I, Lp ℂ 2 μ) → C(I, Lp ℂ 2 μ) := fun f ↦
    let g : ℝ → Lp ℂ 2 μ := fun τ ↦ powerNonlinLp hp B (f (Set.projIcc 0 Tstar hTstar_nn τ))
    have hg_cont : ContinuousOn g (Icc 0 Tstar) :=
      ((continuous_powerNonlinLp hp B).comp (f.continuous.comp continuous_projIcc)).continuousOn
    have htot : ContinuousOn (fun t : ℝ ↦ u₀ + (t : ℂ) • u₁ +
        ∫ τ in (0 : ℝ)..t, (((t - τ) * b τ : ℝ) : ℂ) • g τ) (Icc 0 Tstar) :=
      (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.smul continuousOn_const)).add
        (continuousOn_wave_integral hTstar_nn hb_int hg_cont)
    ⟨fun t : I ↦ u₀ + ((t : ℝ) : ℂ) • u₁ +
        ∫ τ in (0 : ℝ)..(t : ℝ), (((((t : ℝ) - τ) * b τ : ℝ) : ℂ) • g τ),
      htot.comp_continuous continuous_subtype_val fun t ↦ t.2⟩
  have ht_mono : ∀ t ∈ Icc 0 Tstar, t * (Real.sqrt t * bNorm) ≤ Tstar * (Real.sqrt Tstar * bNorm) :=
    fun t ht ↦ mul_le_mul ht.2 (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht.2) hbNorm_nn)
      (by positivity) hTstar_nn
  have hΦ_maps : MapsTo Φ S S := by
    intro f hf
    change ‖Φ f‖ ≤ R
    rw [ContinuousMap.norm_le _ hR_pos.le]
    intro t
    have ht : (t : ℝ) ∈ Icc 0 Tstar := t.2
    let g : ℝ → Lp ℂ 2 μ := fun τ ↦ powerNonlinLp hp B (f (Set.projIcc 0 Tstar hTstar_nn τ))
    have hrest := norm_wave_integral_le hTstar_le hb ht (C := ‖B‖ ^ p * R ^ p) (by positivity)
      (g := g) fun τ _ ↦ (norm_powerNonlinLp_le hp B _).trans
        (by gcongr; exact (f.norm_coe_le_norm _).trans hf)
    have hinit : ‖u₀ + ((t : ℝ) : ℂ) • u₁‖ ≤ ‖u₀‖ + Tstar * ‖u₁‖ := by
      calc ‖u₀ + ((t : ℝ) : ℂ) • u₁‖ ≤ ‖u₀‖ + ‖((t : ℝ) : ℂ) • u₁‖ := norm_add_le _ _
        _ = ‖u₀‖ + (t : ℝ) * ‖u₁‖ := by
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        _ ≤ ‖u₀‖ + Tstar * ‖u₁‖ := by gcongr; exact ht.2
    have h2 : (t : ℝ) * (Real.sqrt (t : ℝ) * bNorm) * (‖B‖ ^ p * R ^ p) ≤
        Tstar * (Real.sqrt Tstar * bNorm) * (‖B‖ ^ p * R ^ p) :=
      mul_le_mul_of_nonneg_right (ht_mono (t : ℝ) ht) (by positivity)
    calc ‖u₀ + ((t : ℝ) : ℂ) • u₁ +
            ∫ τ in (0 : ℝ)..(t : ℝ), (((((t : ℝ) - τ) * b τ : ℝ) : ℂ) • g τ)‖
        ≤ ‖u₀ + ((t : ℝ) : ℂ) • u₁‖ +
            ‖∫ τ in (0 : ℝ)..(t : ℝ), (((((t : ℝ) - τ) * b τ : ℝ) : ℂ) • g τ)‖ := norm_add_le _ _
      _ ≤ (‖u₀‖ + Tstar * ‖u₁‖) +
            (t : ℝ) * (Real.sqrt (t : ℝ) * bNorm) * (‖B‖ ^ p * R ^ p) := add_le_add hinit hrest
      _ ≤ (‖u₀‖ + Tstar * ‖u₁‖) +
            Tstar * (Real.sqrt Tstar * bNorm) * (‖B‖ ^ p * R ^ p) := add_le_add le_rfl h2
      _ ≤ R := hmaps
  have hΦ_lip : ∀ f₁ ∈ S, ∀ f₂ ∈ S, dist (Φ f₁) (Φ f₂) ≤ (1 / 2 : ℝ) * dist f₁ f₂ := by
    intro f₁ hf₁ f₂ hf₂
    rw [dist_eq_norm, ContinuousMap.norm_le _ (by positivity)]
    intro t
    have ht : (t : ℝ) ∈ Icc 0 Tstar := t.2
    let g₁ : ℝ → Lp ℂ 2 μ := fun τ ↦ powerNonlinLp hp B (f₁ (Set.projIcc 0 Tstar hTstar_nn τ))
    let g₂ : ℝ → Lp ℂ 2 μ := fun τ ↦ powerNonlinLp hp B (f₂ (Set.projIcc 0 Tstar hTstar_nn τ))
    have hg₁_c : ContinuousOn g₁ (Icc 0 Tstar) :=
      ((continuous_powerNonlinLp hp B).comp (f₁.continuous.comp continuous_projIcc)).continuousOn
    have hg₂_c : ContinuousOn g₂ (Icc 0 Tstar) :=
      ((continuous_powerNonlinLp hp B).comp (f₂.continuous.comp continuous_projIcc)).continuousOn
    change ‖(u₀ + ((t : ℝ) : ℂ) • u₁ +
        ∫ τ in (0 : ℝ)..(t : ℝ), (((((t : ℝ) - τ) * b τ : ℝ) : ℂ) • g₁ τ)) -
      (u₀ + ((t : ℝ) : ℂ) • u₁ +
        ∫ τ in (0 : ℝ)..(t : ℝ), (((((t : ℝ) - τ) * b τ : ℝ) : ℂ) • g₂ τ))‖ ≤ _
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
      (intervalIntegrable_wave_term hb_int hg₁_c (t : ℝ) ht)
      (intervalIntegrable_wave_term hb_int hg₂_c (t : ℝ) ht)]
    have hsmul_sub : (fun τ ↦ (((((t : ℝ) - τ) * b τ : ℝ) : ℂ) • g₁ τ) -
        (((((t : ℝ) - τ) * b τ : ℝ) : ℂ) • g₂ τ)) =
        fun τ ↦ ((((t : ℝ) - τ) * b τ : ℝ) : ℂ) • (g₁ τ - g₂ τ) := by ext τ; rw [smul_sub]
    rw [hsmul_sub]
    let L : ℝ := 2 * p * ‖B‖ ^ p * R ^ (p - 1)
    have hrest := norm_wave_integral_le hTstar_le hb ht (C := L * dist f₁ f₂) (by positivity)
      (g := fun τ ↦ g₁ τ - g₂ τ) fun τ _ ↦ by
        have h1 := (f₁.norm_coe_le_norm (Set.projIcc 0 Tstar hTstar_nn τ)).trans hf₁
        have h2 := (f₂.norm_coe_le_norm (Set.projIcc 0 Tstar hTstar_nn τ)).trans hf₂
        have hd : ‖f₁ (Set.projIcc 0 Tstar hTstar_nn τ) -
            f₂ (Set.projIcc 0 Tstar hTstar_nn τ)‖ ≤ dist f₁ f₂ := by
          simpa [dist_eq_norm] using ContinuousMap.dist_apply_le_dist (f := f₁) (g := f₂)
            (Set.projIcc 0 Tstar hTstar_nn τ)
        calc ‖g₁ τ - g₂ τ‖
            ≤ p * ‖B‖ ^ p * (‖f₁ (Set.projIcc 0 Tstar hTstar_nn τ)‖ ^ (p - 1) +
                ‖f₂ (Set.projIcc 0 Tstar hTstar_nn τ)‖ ^ (p - 1)) *
                ‖f₁ (Set.projIcc 0 Tstar hTstar_nn τ) - f₂ (Set.projIcc 0 Tstar hTstar_nn τ)‖ :=
              norm_powerNonlinLp_sub_le hp B _ _
          _ ≤ p * ‖B‖ ^ p * (R ^ (p - 1) + R ^ (p - 1)) * dist f₁ f₂ := by gcongr
          _ = L * dist f₁ f₂ := by dsimp only [L]; ring
    have hcoef : (t : ℝ) * (Real.sqrt (t : ℝ) * bNorm) * L ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right (ht_mono (t : ℝ) ht) (by positivity)).trans hlip
    calc ‖∫ τ in (0 : ℝ)..(t : ℝ), (((((t : ℝ) - τ) * b τ : ℝ) : ℂ) • (g₁ τ - g₂ τ))‖
        ≤ (t : ℝ) * (Real.sqrt (t : ℝ) * bNorm) * (L * dist f₁ f₂) := hrest
      _ = ((t : ℝ) * (Real.sqrt (t : ℝ) * bNorm) * L) * dist f₁ f₂ := by ring
      _ ≤ (1 / 2) * dist f₁ f₂ := mul_le_mul_of_nonneg_right hcoef dist_nonneg
  have hcontract : ContractingWith (1 / 2 : ℝ≥0) (hΦ_maps.restrict Φ S S) :=
    ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun f₁ f₂ ↦ by
      simpa [Subtype.dist_eq, MapsTo.val_restrict_apply] using hΦ_lip f₁.1 f₁.2 f₂.1 f₂.2⟩
  have h0_mem : (0 : C(I, Lp ℂ 2 μ)) ∈ S := by
    change ‖(0 : C(I, Lp ℂ 2 μ))‖ ≤ R; simpa using hR_pos.le
  obtain ⟨f, -, hf_fix, -, -⟩ :=
    hcontract.exists_fixedPoint' hS_complete hΦ_maps h0_mem (edist_ne_top _ _)
  let u : ℝ → Lp ℂ 2 μ := fun t ↦ f (Set.projIcc 0 Tstar hTstar_nn t)
  have hu_cont : ContinuousOn u (Icc 0 Tstar) :=
    (f.continuous.comp continuous_projIcc).continuousOn
  refine ⟨u, ⟨hu_cont, fun t ht ↦ ?_⟩, memLp_top_Ioo_of_continuousOn_Icc hu_cont⟩
  have hfix_t := ContinuousMap.congr_fun hf_fix ⟨t, ht⟩
  have hright : f ⟨t, ht⟩ = u t := by dsimp only [u]; rw [Set.projIcc_of_mem hTstar_nn ht]
  rw [← hright, ← hfix_t]; rfl

/-- **Local existence and uniqueness for the nonlinear wave-type Volterra equation**.
For any `1 < p`, bounded linear `B : L²(μ) →L L^{2p}(μ)`, `T > 0`, `b ∈ L²(0, T)`, and initial
data `u₀, u₁ ∈ L²(μ)`, there exists `T* ∈ (0, T]` and a continuous solution `u` on `[0, T*]`
satisfying `IsWaveVolterraSolOn hp B b u₀ u₁ T* u` and `MemLp u ∞ (volume.restrict (Ioo 0 T*))`,
which is unique on `[0, T*]` among continuous solutions. -/
theorem exists_isWaveVolterraSolOn_local {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal (2 * p))]
    (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ (ENNReal.ofReal (2 * p)) μ)
    {T : ℝ} (hT : 0 < T) {b : ℝ → ℝ} (hb : MemLp b 2 (volume.restrict (Ioo 0 T)))
    (u₀ u₁ : Lp ℂ 2 μ) :
    ∃ Tstar ∈ Ioc 0 T, ∃ u : ℝ → Lp ℂ 2 μ,
      IsWaveVolterraSolOn hp B b u₀ u₁ Tstar u ∧
        MemLp u ∞ (volume.restrict (Ioo 0 Tstar)) ∧
        ∀ v : ℝ → Lp ℂ 2 μ, IsWaveVolterraSolOn hp B b u₀ u₁ Tstar v →
          ∀ t ∈ Icc 0 Tstar, v t = u t := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 ≤ p - 1 := by linarith
  let bNorm : ℝ := (eLpNorm b 2 (volume.restrict (Ioo 0 T))).toReal
  have hbNorm_nn : 0 ≤ bNorm := ENNReal.toReal_nonneg
  let R : ℝ := 2 * (‖u₀‖ + T * ‖u₁‖) + 1
  have hR_pos : 0 < R := by positivity
  let M : ℝ := 4 * p * (‖B‖ ^ p + 1) * (bNorm + 1) * (R ^ p + R ^ (p - 1) + 1) * (T + 1)
  have hM_pos : 0 < M := by positivity
  let Tstar : ℝ := min T M⁻¹
  have hTstar_pos : 0 < Tstar := lt_min hT (inv_pos.mpr hM_pos)
  have hTstar_le_T : Tstar ≤ T := min_le_left _ _
  have hTstar_le_M : Tstar ≤ M⁻¹ := min_le_right _ _
  have hsqrt_le : Real.sqrt Tstar ≤ T + 1 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [hTstar_le_T, hT.le]⟩
  have hfactor : Tstar * (Real.sqrt Tstar * bNorm) ≤ M⁻¹ * ((T + 1) * (bNorm + 1)) :=
    mul_le_mul hTstar_le_M (mul_le_mul hsqrt_le (by linarith) hbNorm_nn (by positivity))
      (by positivity) (inv_nonneg.mpr hM_pos.le)
  have hmaps_est : Tstar * (Real.sqrt Tstar * bNorm) * (‖B‖ ^ p * R ^ p) ≤ 1 / 2 := by
    have hprod : ‖B‖ ^ p * R ^ p ≤ (‖B‖ ^ p + 1) * (R ^ p + R ^ (p - 1) + 1) :=
      mul_le_mul (by linarith) (by linarith [Real.rpow_nonneg hR_pos.le (p - 1)])
        (by positivity) (by positivity)
    have h3 : (T + 1) * (bNorm + 1) * (‖B‖ ^ p * R ^ p) ≤ M / 2 := by
      dsimp only [M]
      have hmul := mul_le_mul_of_nonneg_left hprod (show 0 ≤ (T + 1) * (bNorm + 1) by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hmul (show 0 ≤ 2 * p by positivity)]
    calc Tstar * (Real.sqrt Tstar * bNorm) * (‖B‖ ^ p * R ^ p)
        ≤ M⁻¹ * ((T + 1) * (bNorm + 1)) * (‖B‖ ^ p * R ^ p) :=
          mul_le_mul_of_nonneg_right hfactor (by positivity)
      _ = M⁻¹ * ((T + 1) * (bNorm + 1) * (‖B‖ ^ p * R ^ p)) := by ring
      _ ≤ M⁻¹ * (M / 2) := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hM_pos.le)
      _ = 1 / 2 := by field_simp [hM_pos.ne']
  have hlip_est : Tstar * (Real.sqrt Tstar * bNorm) * (2 * p * ‖B‖ ^ p * R ^ (p - 1)) ≤ 1 / 2 := by
    have hprod : ‖B‖ ^ p * R ^ (p - 1) ≤ (‖B‖ ^ p + 1) * (R ^ p + R ^ (p - 1) + 1) :=
      mul_le_mul (by linarith) (by linarith [Real.rpow_nonneg hR_pos.le p])
        (by positivity) (by positivity)
    have h3 : (T + 1) * (bNorm + 1) * (2 * p * ‖B‖ ^ p * R ^ (p - 1)) ≤ M / 2 := by
      dsimp only [M]
      have hmul := mul_le_mul_of_nonneg_left hprod (show 0 ≤ (T + 1) * (bNorm + 1) by positivity)
      linarith [mul_le_mul_of_nonneg_left hmul (show 0 ≤ 4 * p by positivity)]
    calc Tstar * (Real.sqrt Tstar * bNorm) * (2 * p * ‖B‖ ^ p * R ^ (p - 1))
        ≤ M⁻¹ * ((T + 1) * (bNorm + 1)) * (2 * p * ‖B‖ ^ p * R ^ (p - 1)) :=
          mul_le_mul_of_nonneg_right hfactor (by positivity)
      _ = M⁻¹ * ((T + 1) * (bNorm + 1) * (2 * p * ‖B‖ ^ p * R ^ (p - 1))) := by ring
      _ ≤ M⁻¹ * (M / 2) := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hM_pos.le)
      _ = 1 / 2 := by field_simp [hM_pos.ne']
  have hmaps : ‖u₀‖ + Tstar * ‖u₁‖ + Tstar * (Real.sqrt Tstar * bNorm) * (‖B‖ ^ p * R ^ p) ≤ R := by
    have hT1 : Tstar * ‖u₁‖ ≤ T * ‖u₁‖ := mul_le_mul_of_nonneg_right hTstar_le_T (norm_nonneg u₁)
    dsimp only [R]; linarith [norm_nonneg u₀, norm_nonneg u₁, hT]
  obtain ⟨u, hu_sol, hu_mem⟩ :=
    exists_isWaveVolterraSolOn_of_contraction hp B hTstar_pos hTstar_le_T hR_pos hb u₀ u₁
      hmaps hlip_est
  refine ⟨Tstar, ⟨hTstar_pos, hTstar_le_T⟩, u, hu_sol, hu_mem, ?_⟩
  intro v hv
  obtain ⟨Cv, hCv0, hCv⟩ := exists_norm_bound_on_Icc hv.1
  obtain ⟨Cu, _, hCu⟩ := exists_norm_bound_on_Icc hu_sol.1
  let Ruv : ℝ := max Cv Cu
  have hRuv_nn : 0 ≤ Ruv := hCv0.trans (le_max_left _ _)
  let Luv : ℝ := 2 * p * ‖B‖ ^ p * Ruv ^ (p - 1)
  have hb_int := integrableOn_Ioc_of_memLp_Ioo hb hTstar_le_T
  let w : ℝ → ℝ := fun τ ↦ (Tstar * Luv) * |b τ|
  have hw_nn : ∀ τ ∈ Icc 0 Tstar, 0 ≤ w τ := fun _ _ ↦ by positivity
  have hw_int : IntegrableOn w (Ioc 0 Tstar) volume := hb_int.abs.const_mul (Tstar * Luv)
  let φ : ℝ → ℝ := fun t ↦ ‖v t - u t‖
  have hφ_cont : ContinuousOn φ (Icc 0 Tstar) := (hv.1.sub hu_sol.1).norm
  have hφ_le : ∀ t ∈ Icc 0 Tstar, φ t ≤ ∫ τ in (0 : ℝ)..t, w τ * φ τ := by
    intro t ht
    dsimp only [φ]
    rw [hv.2 t ht, hu_sol.2 t ht, add_sub_add_left_eq_sub]
    have hv_c : ContinuousOn (fun τ ↦ powerNonlinLp hp B (v τ)) (Icc 0 Tstar) :=
      (continuous_powerNonlinLp hp B).comp_continuousOn hv.1
    have hu_c : ContinuousOn (fun τ ↦ powerNonlinLp hp B (u τ)) (Icc 0 Tstar) :=
      (continuous_powerNonlinLp hp B).comp_continuousOn hu_sol.1
    rw [← intervalIntegral.integral_sub (intervalIntegrable_wave_term hb_int hv_c t ht)
      (intervalIntegrable_wave_term hb_int hu_c t ht)]
    have hsmul_sub : (fun τ ↦ (((t - τ) * b τ : ℝ) : ℂ) • powerNonlinLp hp B (v τ) -
        (((t - τ) * b τ : ℝ) : ℂ) • powerNonlinLp hp B (u τ)) =
        fun τ ↦ (((t - τ) * b τ : ℝ) : ℂ) •
          (powerNonlinLp hp B (v τ) - powerNonlinLp hp B (u τ)) := by ext τ; rw [smul_sub]
    rw [hsmul_sub]
    have hwφ_int : IntervalIntegrable (fun τ ↦ w τ * ‖v τ - u τ‖) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
      obtain ⟨Mφ, _, hMφ⟩ := exists_norm_bound_on_Icc hφ_cont
      have hmeas :
          AEStronglyMeasurable (fun τ ↦ w τ * ‖v τ - u τ‖) (volume.restrict (Ioc 0 t)) :=
        (hw_int.mono_set (Ioc_subset_Ioc_right ht.2)).aestronglyMeasurable.mul
          ((hφ_cont.mono fun _ (hτ : _ ∈ Ioc 0 t) ↦ ⟨hτ.1.le, hτ.2.trans ht.2⟩).aestronglyMeasurable
            measurableSet_Ioc)
      refine ((hw_int.mono_set (Ioc_subset_Ioc_right ht.2)).norm.const_mul Mφ).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      have hτ_Icc : τ ∈ Icc 0 Tstar := ⟨hτ.1.le, hτ.2.trans ht.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw_nn τ hτ_Icc) (norm_nonneg _)),
        Real.norm_eq_abs, abs_of_nonneg (hw_nn τ hτ_Icc), mul_comm]
      exact mul_le_mul_of_nonneg_right (by simpa [φ] using hMφ τ hτ_Icc) (hw_nn τ hτ_Icc)
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_ hwφ_int
    refine Eventually.of_forall fun τ hτ ↦ ?_
    have hτ_Icc : τ ∈ Icc 0 Tstar := ⟨hτ.1.le, hτ.2.trans ht.2⟩
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have htτ : |t - τ| ≤ Tstar := by rw [abs_of_nonneg (sub_nonneg.mpr hτ.2)]; linarith [hτ.1, ht.2]
    have hv_le : ‖v τ‖ ≤ Ruv := (hCv τ hτ_Icc).trans (le_max_left _ _)
    have hu_le : ‖u τ‖ ≤ Ruv := (hCu τ hτ_Icc).trans (le_max_right _ _)
    calc |t - τ| * |b τ| * ‖powerNonlinLp hp B (v τ) - powerNonlinLp hp B (u τ)‖
        ≤ Tstar * |b τ| * (p * ‖B‖ ^ p * (‖v τ‖ ^ (p - 1) + ‖u τ‖ ^ (p - 1)) * ‖v τ - u τ‖) := by
          gcongr; exact norm_powerNonlinLp_sub_le hp B (v τ) (u τ)
      _ ≤ Tstar * |b τ| * (p * ‖B‖ ^ p * (Ruv ^ (p - 1) + Ruv ^ (p - 1)) * ‖v τ - u τ‖) := by
          gcongr
      _ = w τ * ‖v τ - u τ‖ := by dsimp only [w, Luv]; ring
  have hzero := eq_zero_of_le_intervalIntegral_mul hTstar_pos.le hw_nn hw_int hφ_cont
    (fun _ _ ↦ norm_nonneg _) hφ_le
  intro t ht
  exact sub_eq_zero.mp (norm_eq_zero.mp (hzero t ht))

private lemma exists_smallDataRadius {p K : ℝ} (hp : 1 < p) (hK : 0 < K) :
    ∃ R > 0, K * R ^ (p - 1) ≤ 1 / 2 ∧ K * R ^ p ≤ R / 2 := by
  have hp1 : 0 < p - 1 := by linarith
  let R : ℝ := (2 * K) ^ (-(p - 1)⁻¹)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  have hR_pow : K * R ^ (p - 1) ≤ 1 / 2 := by
    have hpow : R ^ (p - 1) = (2 * K)⁻¹ := by
      dsimp only [R]
      rw [← Real.rpow_mul (by positivity), neg_mul, inv_mul_cancel₀ hp1.ne', Real.rpow_neg_one]
    rw [hpow]; exact (show K * (2 * K)⁻¹ = 1 / 2 by field_simp [hK.ne']).le
  have hKRp : K * R ^ p ≤ R / 2 := by
    have hRp : R ^ p = R ^ (p - 1) * R := by
      calc R ^ p = R ^ ((p - 1) + 1) := by ring_nf
        _ = R ^ (p - 1) * R ^ (1 : ℝ) := Real.rpow_add hR_pos _ _
        _ = R ^ (p - 1) * R := by rw [Real.rpow_one]
    rw [hRp, ← mul_assoc]
    linarith [mul_le_mul_of_nonneg_right hR_pow hR_pos.le]
  exact ⟨R, hR_pos, hR_pow, hKRp⟩

/-- **Fixed-horizon small-data existence for the nonlinear wave-type Volterra equation**.
For any `1 < p`, `B : L²(μ) →L L^{2p}(μ)`, `T > 0`, and `b ∈ L²(0, T)`, there exists `δ > 0` such
that for every `u₀ ∈ L²(μ)` with `‖u₀‖ ≤ δ`, the nonlinear wave-type Volterra equation with
`u₁ = 0` admits a continuous solution `u` on `[0, T]` belonging to `L^∞((0, T); L²(μ))`. -/
theorem exists_isWaveVolterraSolOn_of_small_data {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal (2 * p))]
    (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ (ENNReal.ofReal (2 * p)) μ)
    {T : ℝ} (hT : 0 < T) {b : ℝ → ℝ} (hb : MemLp b 2 (volume.restrict (Ioo 0 T))) :
    ∃ δ > 0, ∀ u₀ : Lp ℂ 2 μ, ‖u₀‖ ≤ δ → ∃ u : ℝ → Lp ℂ 2 μ,
      IsWaveVolterraSolOn hp B b u₀ 0 T u ∧ MemLp u ∞ (volume.restrict (Ioo 0 T)) := by
  have hp0 : 0 < p := by linarith
  let bNorm : ℝ := (eLpNorm b 2 (volume.restrict (Ioo 0 T))).toReal
  have hbNorm_nn : 0 ≤ bNorm := ENNReal.toReal_nonneg
  let K : ℝ := T * (Real.sqrt T * bNorm) * (4 * p * (‖B‖ ^ p + 1)) + 1
  obtain ⟨R, hR_pos, hR_pow, hKRp⟩ := exists_smallDataRadius hp (show 0 < K by positivity)
  refine ⟨R / 2, half_pos hR_pos, fun u₀ hu₀ ↦ ?_⟩
  have h1 : T * (Real.sqrt T * bNorm) * ‖B‖ ^ p ≤ K := by
    dsimp only [K]
    have hB : ‖B‖ ^ p ≤ 4 * p * (‖B‖ ^ p + 1) := by nlinarith [Real.rpow_nonneg (norm_nonneg B) p]
    linarith [mul_le_mul_of_nonneg_left hB (show 0 ≤ T * (Real.sqrt T * bNorm) by positivity)]
  have h2 : T * (Real.sqrt T * bNorm) * (2 * p * ‖B‖ ^ p) ≤ K := by
    dsimp only [K]
    have hB : 2 * p * ‖B‖ ^ p ≤ 4 * p * (‖B‖ ^ p + 1) := by
      nlinarith [Real.rpow_nonneg (norm_nonneg B) p]
    linarith [mul_le_mul_of_nonneg_left hB (show 0 ≤ T * (Real.sqrt T * bNorm) by positivity)]
  refine exists_isWaveVolterraSolOn_of_contraction hp B hT le_rfl hR_pos hb u₀ 0 ?_ ?_
  · have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hR_pos.le p)
    simp only [norm_zero, mul_zero, add_zero]
    have hmul' : T * (Real.sqrt T * bNorm) * (‖B‖ ^ p * R ^ p) ≤ K * R ^ p := by
      calc T * (Real.sqrt T * bNorm) * (‖B‖ ^ p * R ^ p)
          = (T * (Real.sqrt T * bNorm) * ‖B‖ ^ p) * R ^ p := by ring
        _ ≤ K * R ^ p := hmul
    dsimp only [bNorm] at hmul'
    linarith
  · calc T * (Real.sqrt T * (eLpNorm b 2 (volume.restrict (Ioo 0 T))).toReal) *
            (2 * p * ‖B‖ ^ p * R ^ (p - 1))
        = (T * (Real.sqrt T * bNorm) * (2 * p * ‖B‖ ^ p)) * R ^ (p - 1) := by dsimp [bNorm]; ring
      _ ≤ K * R ^ (p - 1) := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hR_pos.le _)
      _ ≤ 1 / 2 := hR_pow

/-- **Global small-data existence for the nonlinear wave-type Volterra equation**.
Assume `1 < p`, `B : L²(μ) →L L^{2p}(μ)`, and `b : ℝ → ℝ` satisfies the weighted half-line
integrability condition `IntegrableOn (fun τ ↦ (1 + τ) ^ p * b τ) (Ioi 0) volume`. Then there
exists `δ > 0` (independent of `T`) such that for every `u₀ ∈ L²(μ)` with `‖u₀‖ ≤ δ`, there
exists a global solution `u` satisfying `IsGlobalWaveVolterraSol hp B b u₀ 0 u`, and hence
`IsWaveVolterraSolOn hp B b u₀ 0 T u` and `MemLp u ∞ (volume.restrict (Ioo 0 T))` for every
`T > 0`. -/
theorem exists_isGlobalWaveVolterraSol_of_small_data {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal (2 * p))]
    (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ (ENNReal.ofReal (2 * p)) μ)
    {b : ℝ → ℝ} (hb : IntegrableOn (fun τ ↦ (1 + τ) ^ p * b τ) (Ioi 0) volume) :
    ∃ δ > 0, ∀ u₀ : Lp ℂ 2 μ, ‖u₀‖ ≤ δ → ∃ u : ℝ → Lp ℂ 2 μ,
      IsGlobalWaveVolterraSol hp B b u₀ 0 u ∧
        ∀ T : ℝ, 0 < T →
          IsWaveVolterraSolOn hp B b u₀ 0 T u ∧ MemLp u ∞ (volume.restrict (Ioo 0 T)) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hb_abs : IntegrableOn (fun τ ↦ (1 + τ) ^ p * |b τ|) (Ioi 0) volume := by
    refine Integrable.congr hb.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith [hτ.le]) _)]
  have hb_int_Ioc : ∀ T ≥ 0, IntegrableOn b (Ioc 0 T) volume := by
    intro T _
    have hsub : Ioc (0 : ℝ) T ⊆ Ioi 0 := fun _ h ↦ h.1
    have hpow_cont : ContinuousOn (fun τ : ℝ ↦ (1 + τ) ^ (-p)) (Ioc 0 T) :=
      ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun τ hτ ↦
        Or.inl (by linarith [hτ.1])
    have hmeas : AEStronglyMeasurable b (volume.restrict (Ioc 0 T)) := by
      refine ((hpow_cont.aestronglyMeasurable measurableSet_Ioc).mul
        (hb.mono_set hsub).aestronglyMeasurable).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      have hτ' : 0 < 1 + τ := by linarith [hτ.1]
      change (1 + τ) ^ (-p) * ((1 + τ) ^ p * b τ) = b τ
      rw [← mul_assoc, ← Real.rpow_add hτ', neg_add_cancel, Real.rpow_zero, one_mul]
    refine (hb_abs.mono_set hsub).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    rw [Real.norm_eq_abs]
    calc |b τ| = 1 * |b τ| := (one_mul _).symm
      _ ≤ (1 + τ) ^ p * |b τ| :=
          mul_le_mul_of_nonneg_right (Real.one_le_rpow (by linarith [hτ.1]) hp0.le) (abs_nonneg _)
  let W : ℝ := ∫ τ in Ioi (0 : ℝ), (1 + τ) ^ p * |b τ|
  have hW_nn : 0 ≤ W := setIntegral_nonneg measurableSet_Ioi fun τ hτ ↦
    mul_nonneg (Real.rpow_nonneg (by linarith [hτ.le]) _) (abs_nonneg _)
  let K : ℝ := W * (4 * p * (‖B‖ ^ p + 1)) + 1
  have hK_pos : 0 < K := by positivity
  obtain ⟨R, hR_pos, hR_pow, hKRp⟩ := exists_smallDataRadius hp hK_pos
  refine ⟨R / 2, half_pos hR_pos, fun u₀ hu₀ ↦ ?_⟩
  let J : Type := Ici (0 : ℝ)
  let S : Set (J →ᵇ Lp ℂ 2 μ) := {v : J →ᵇ Lp ℂ 2 μ | ‖v‖ ≤ R}
  have hS_complete : IsComplete S := (isClosed_le continuous_norm continuous_const).isComplete
  let uOf : (J →ᵇ Lp ℂ 2 μ) → ℝ → Lp ℂ 2 μ := fun v τ ↦
    ((1 + max 0 τ : ℝ) : ℂ) • v ⟨max 0 τ, le_max_left 0 τ⟩
  have huOf_eq : ∀ (v : J →ᵇ Lp ℂ 2 μ) {τ : ℝ} (hτ : 0 ≤ τ),
      uOf v τ = ((1 + τ : ℝ) : ℂ) • v ⟨τ, hτ⟩ := by
    intro v τ hτ
    have hm : (⟨max 0 τ, le_max_left 0 τ⟩ : J) = ⟨τ, hτ⟩ := Subtype.ext (max_eq_right hτ)
    dsimp only [uOf]; rw [hm, max_eq_right hτ]
  have huOf_norm : ∀ (v : J →ᵇ Lp ℂ 2 μ) {τ : ℝ} (hτ : 0 ≤ τ),
      ‖uOf v τ‖ ≤ (1 + τ) * ‖v‖ := fun v {τ} hτ ↦ by
    rw [huOf_eq v hτ, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left (v.norm_coe_le_norm _) (by linarith)
  have huOf_cont : ∀ v : J →ᵇ Lp ℂ 2 μ, Continuous (uOf v) := fun v ↦
    (Complex.continuous_ofReal.comp
      (continuous_const.add (continuous_const.max continuous_id))).smul
      (v.continuous.comp ((continuous_const.max continuous_id).subtype_mk fun τ ↦ le_max_left 0 τ))
  have hweight_est : ∀ (t : ℝ) (ht : 0 ≤ t) (C : ℝ) (hC : 0 ≤ C) {g : ℝ → Lp ℂ 2 μ}
      (hg_bound : ∀ τ ∈ Ioc 0 t, ‖g τ‖ ≤ C * (1 + τ) ^ p),
      ‖(((1 + t)⁻¹ : ℝ) : ℂ) •
          ∫ τ in (0 : ℝ)..t, (((t - τ) * b τ : ℝ) : ℂ) • g τ‖ ≤ C * W := by
    intro t ht C hC g hg_bound
    have ht1 : 0 < 1 + t := by linarith
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht1)]
    have hint_dom :
        IntervalIntegrable (fun τ ↦ ((1 + t) * C) * ((1 + τ) ^ p * |b τ|)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
        ((hb_abs.mono_set Ioc_subset_Ioi_self).const_mul ((1 + t) * C))
    have hnorm_int : ‖∫ τ in (0 : ℝ)..t, (((t - τ) * b τ : ℝ) : ℂ) • g τ‖ ≤
        ∫ τ in (0 : ℝ)..t, ((1 + t) * C) * ((1 + τ) ^ p * |b τ|) := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht ?_ hint_dom
      refine Eventually.of_forall fun τ hτ ↦ ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have htτ : |t - τ| ≤ 1 + t := by rw [abs_of_nonneg (sub_nonneg.mpr hτ.2)]; linarith [hτ.1]
      have h1 : |t - τ| * |b τ| * ‖g τ‖ ≤ (1 + t) * |b τ| * (C * (1 + τ) ^ p) :=
        mul_le_mul (mul_le_mul_of_nonneg_right htτ (abs_nonneg _)) (hg_bound τ hτ) (norm_nonneg _)
          (mul_nonneg ht1.le (abs_nonneg _))
      linarith
    have hset_le : ∫ τ in (0 : ℝ)..t, (1 + τ) ^ p * |b τ| ≤ W := by
      rw [intervalIntegral.integral_of_le ht]
      refine setIntegral_mono_set hb_abs ?_
        (Eventually.of_forall fun _ (h : _ ∈ Ioc 0 t) ↦ h.1)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      exact mul_nonneg (Real.rpow_nonneg (by linarith [hτ.le]) _) (abs_nonneg _)
    calc (1 + t)⁻¹ * ‖∫ τ in (0 : ℝ)..t, (((t - τ) * b τ : ℝ) : ℂ) • g τ‖
        ≤ (1 + t)⁻¹ * ∫ τ in (0 : ℝ)..t, ((1 + t) * C) * ((1 + τ) ^ p * |b τ|) :=
          mul_le_mul_of_nonneg_left hnorm_int (inv_nonneg.mpr ht1.le)
      _ = (1 + t)⁻¹ * (((1 + t) * C) * ∫ τ in (0 : ℝ)..t, (1 + τ) ^ p * |b τ|) := by
          rw [intervalIntegral.integral_const_mul]
      _ = C * ∫ τ in (0 : ℝ)..t, (1 + τ) ^ p * |b τ| := by field_simp [ht1.ne']
      _ ≤ C * W := mul_le_mul_of_nonneg_left hset_le hC
  let Ψ : (J →ᵇ Lp ℂ 2 μ) → (J →ᵇ Lp ℂ 2 μ) := fun v ↦
    let raw : J → Lp ℂ 2 μ := fun t ↦
      (((1 + (t : ℝ))⁻¹ : ℝ) : ℂ) •
        (u₀ + ∫ τ in (0 : ℝ)..(t : ℝ),
          ((((t : ℝ) - τ) * b τ : ℝ) : ℂ) • powerNonlinLp hp B (uOf v τ))
    have hraw_cont : Continuous raw := by
      rw [continuous_iff_continuousAt]
      intro t₀
      have ht₀ : 0 ≤ (t₀ : ℝ) := t₀.2
      let T₁ : ℝ := (t₀ : ℝ) + 1
      have hT₁_nn : 0 ≤ T₁ := by linarith
      have hg_c : ContinuousOn (fun τ ↦ powerNonlinLp hp B (uOf v τ)) (Icc 0 T₁) :=
        ((continuous_powerNonlinLp hp B).comp (huOf_cont v)).continuousOn
      have hwave_cont := continuousOn_wave_integral hT₁_nn (hb_int_Ioc T₁ hT₁_nn) hg_c
      have hscale : ContinuousOn (fun t : ℝ ↦ (((1 + t)⁻¹ : ℝ) : ℂ)) (Icc 0 T₁) :=
        Complex.continuous_ofReal.continuousOn.comp
          (ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun t ht ↦ by linarith [ht.1])
          (mapsTo_univ _ _)
      have hraw_Icc : ContinuousOn (fun t : ℝ ↦
          (((1 + t)⁻¹ : ℝ) : ℂ) • (u₀ + ∫ τ in (0 : ℝ)..t,
            (((t - τ) * b τ : ℝ) : ℂ) • powerNonlinLp hp B (uOf v τ))) (Icc 0 T₁) :=
        hscale.smul (continuousOn_const.add hwave_cont)
      have hmem : Subtype.val ⁻¹' Icc 0 T₁ ∈ 𝓝 t₀ :=
        Filter.mem_of_superset
          ((isOpen_lt continuous_subtype_val continuous_const).mem_nhds (by dsimp [T₁]; linarith))
          fun t ht ↦ ⟨t.2, ht.le⟩
      exact (hraw_Icc.continuousWithinAt ⟨ht₀, by dsimp [T₁]; linarith⟩).comp
        continuous_subtype_val.continuousAt.continuousWithinAt
        (fun _ h ↦ h) |>.continuousAt hmem
    have hraw_bdd : ∀ t : J, ‖raw t‖ ≤ ‖u₀‖ + (‖B‖ ^ p * ‖v‖ ^ p) * W := by
      intro t
      have ht : 0 ≤ (t : ℝ) := t.2
      have ht1 : 0 < 1 + (t : ℝ) := by linarith
      dsimp only [raw]; rw [smul_add]
      have h1 : ‖(((1 + (t : ℝ))⁻¹ : ℝ) : ℂ) • u₀‖ ≤ ‖u₀‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht1)]
        calc (1 + (t : ℝ))⁻¹ * ‖u₀‖ ≤ 1 * ‖u₀‖ :=
              mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (by linarith)) (norm_nonneg u₀)
          _ = ‖u₀‖ := one_mul _
      have h2 := hweight_est (t : ℝ) ht (‖B‖ ^ p * ‖v‖ ^ p) (by positivity) fun τ hτ ↦ by
        calc ‖powerNonlinLp hp B (uOf v τ)‖
            ≤ ‖B‖ ^ p * ‖uOf v τ‖ ^ p := norm_powerNonlinLp_le hp B _
          _ ≤ ‖B‖ ^ p * ((1 + τ) * ‖v‖) ^ p := by gcongr; exact huOf_norm v hτ.1.le
          _ = (‖B‖ ^ p * ‖v‖ ^ p) * (1 + τ) ^ p := by
              rw [Real.mul_rpow (by linarith [hτ.1]) (norm_nonneg v)]; ring
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    BoundedContinuousFunction.ofNormedAddCommGroup raw hraw_cont
      (‖u₀‖ + (‖B‖ ^ p * ‖v‖ ^ p) * W) hraw_bdd
  have hΨ_maps : MapsTo Ψ S S := by
    intro v hv
    change ‖Ψ v‖ ≤ R
    have h1 : ‖Ψ v‖ ≤ ‖u₀‖ + (‖B‖ ^ p * ‖v‖ ^ p) * W :=
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _
    have h2 : (‖B‖ ^ p * ‖v‖ ^ p) * W ≤ K * R ^ p := by
      have hv_pow : ‖v‖ ^ p ≤ R ^ p := Real.rpow_le_rpow (norm_nonneg v) hv hp0.le
      have hB_le : ‖B‖ ^ p * W ≤ K := by
        dsimp only [K]
        have hB : ‖B‖ ^ p ≤ 4 * p * (‖B‖ ^ p + 1) := by
          nlinarith [Real.rpow_nonneg (norm_nonneg B) p]
        linarith [mul_le_mul_of_nonneg_left hB hW_nn]
      calc (‖B‖ ^ p * ‖v‖ ^ p) * W = (‖B‖ ^ p * W) * ‖v‖ ^ p := by ring
        _ ≤ K * R ^ p := mul_le_mul hB_le hv_pow (by positivity) hK_pos.le
    linarith
  have hΨ_lip : ∀ v₁ ∈ S, ∀ v₂ ∈ S, dist (Ψ v₁) (Ψ v₂) ≤ (1 / 2 : ℝ) * dist v₁ v₂ := by
    intro v₁ hv₁ v₂ hv₂
    rw [dist_eq_norm, BoundedContinuousFunction.norm_le (by positivity)]
    intro t
    have ht : 0 ≤ (t : ℝ) := t.2
    change ‖Ψ v₁ t - Ψ v₂ t‖ ≤ (1 / 2) * dist v₁ v₂
    have hsub_eq : Ψ v₁ t - Ψ v₂ t = (((1 + (t : ℝ))⁻¹ : ℝ) : ℂ) •
        ∫ τ in (0 : ℝ)..(t : ℝ), ((((t : ℝ) - τ) * b τ : ℝ) : ℂ) •
          (powerNonlinLp hp B (uOf v₁ τ) - powerNonlinLp hp B (uOf v₂ τ)) := by
      have hg₁_c : ContinuousOn (fun τ ↦ powerNonlinLp hp B (uOf v₁ τ)) (Icc 0 (t : ℝ)) :=
        ((continuous_powerNonlinLp hp B).comp (huOf_cont v₁)).continuousOn
      have hg₂_c : ContinuousOn (fun τ ↦ powerNonlinLp hp B (uOf v₂ τ)) (Icc 0 (t : ℝ)) :=
        ((continuous_powerNonlinLp hp B).comp (huOf_cont v₂)).continuousOn
      have hint₁ := intervalIntegrable_wave_term (hb_int_Ioc (t : ℝ) ht) hg₁_c (t : ℝ)
        (right_mem_Icc.mpr ht)
      have hint₂ := intervalIntegrable_wave_term (hb_int_Ioc (t : ℝ) ht) hg₂_c (t : ℝ)
        (right_mem_Icc.mpr ht)
      change (((1 + (t : ℝ))⁻¹ : ℝ) : ℂ) • (u₀ + _) - (((1 + (t : ℝ))⁻¹ : ℝ) : ℂ) • (u₀ + _) = _
      rw [← smul_sub, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hint₁ hint₂]
      congr 1; refine intervalIntegral.integral_congr fun τ _ ↦ ?_; rw [smul_sub]
    rw [hsub_eq]
    let L : ℝ := 2 * p * ‖B‖ ^ p * R ^ (p - 1)
    have hrest := hweight_est (t : ℝ) ht (L * dist v₁ v₂) (by positivity) fun τ hτ ↦ by
      have hτ0 : 0 ≤ τ := hτ.1.le
      have h1τ : 0 < 1 + τ := by linarith
      have hu₁ : ‖uOf v₁ τ‖ ≤ (1 + τ) * R :=
        (huOf_norm v₁ hτ0).trans (mul_le_mul_of_nonneg_left hv₁ h1τ.le)
      have hu₂ : ‖uOf v₂ τ‖ ≤ (1 + τ) * R :=
        (huOf_norm v₂ hτ0).trans (mul_le_mul_of_nonneg_left hv₂ h1τ.le)
      have hdiff : ‖uOf v₁ τ - uOf v₂ τ‖ ≤ (1 + τ) * dist v₁ v₂ := by
        rw [huOf_eq v₁ hτ0, huOf_eq v₂ hτ0, ← smul_sub, norm_smul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg h1τ.le]
        have hd : ‖v₁ ⟨τ, hτ0⟩ - v₂ ⟨τ, hτ0⟩‖ ≤ dist v₁ v₂ := by
          simpa [dist_eq_norm] using BoundedContinuousFunction.dist_coe_le_dist (f := v₁) (g := v₂)
            ⟨τ, hτ0⟩
        exact mul_le_mul_of_nonneg_left hd h1τ.le
      have hpow_merge : (1 + τ) ^ (p - 1) * (1 + τ) = (1 + τ) ^ p := by
        calc (1 + τ) ^ (p - 1) * (1 + τ) = (1 + τ) ^ (p - 1) * (1 + τ) ^ (1 : ℝ) := by
              rw [Real.rpow_one]
          _ = (1 + τ) ^ ((p - 1) + 1) := (Real.rpow_add h1τ _ _).symm
          _ = (1 + τ) ^ p := by ring_nf
      calc ‖powerNonlinLp hp B (uOf v₁ τ) - powerNonlinLp hp B (uOf v₂ τ)‖
          ≤ p * ‖B‖ ^ p * (‖uOf v₁ τ‖ ^ (p - 1) + ‖uOf v₂ τ‖ ^ (p - 1)) * ‖uOf v₁ τ - uOf v₂ τ‖ :=
            norm_powerNonlinLp_sub_le hp B _ _
        _ ≤ p * ‖B‖ ^ p * (((1 + τ) * R) ^ (p - 1) + ((1 + τ) * R) ^ (p - 1)) *
              ((1 + τ) * dist v₁ v₂) := by gcongr
        _ = (2 * p * ‖B‖ ^ p * R ^ (p - 1) * dist v₁ v₂) * ((1 + τ) ^ (p - 1) * (1 + τ)) := by
            rw [Real.mul_rpow h1τ.le hR_pos.le]; ring
        _ = (L * dist v₁ v₂) * (1 + τ) ^ p := by dsimp only [L]; rw [hpow_merge]
    have hLW : L * W ≤ 1 / 2 := by
      have h1 : 2 * p * ‖B‖ ^ p * W ≤ K := by
        dsimp only [K]
        have hB : 2 * p * ‖B‖ ^ p ≤ 4 * p * (‖B‖ ^ p + 1) := by
          nlinarith [Real.rpow_nonneg (norm_nonneg B) p]
        linarith [mul_le_mul_of_nonneg_left hB hW_nn]
      calc L * W = (2 * p * ‖B‖ ^ p * W) * R ^ (p - 1) := by dsimp only [L]; ring
        _ ≤ K * R ^ (p - 1) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hR_pos.le _)
        _ ≤ 1 / 2 := hR_pow
    calc ‖(((1 + (t : ℝ))⁻¹ : ℝ) : ℂ) •
            ∫ τ in (0 : ℝ)..(t : ℝ), ((((t : ℝ) - τ) * b τ : ℝ) : ℂ) •
              (powerNonlinLp hp B (uOf v₁ τ) - powerNonlinLp hp B (uOf v₂ τ))‖
        ≤ (L * dist v₁ v₂) * W := hrest
      _ = (L * W) * dist v₁ v₂ := by ring
      _ ≤ (1 / 2) * dist v₁ v₂ := mul_le_mul_of_nonneg_right hLW dist_nonneg
  have hcontract : ContractingWith (1 / 2 : ℝ≥0) (hΨ_maps.restrict Ψ S S) :=
    ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun v₁ v₂ ↦ by
      simpa [Subtype.dist_eq, MapsTo.val_restrict_apply] using hΨ_lip v₁.1 v₁.2 v₂.1 v₂.2⟩
  have h0_mem : (0 : J →ᵇ Lp ℂ 2 μ) ∈ S := by
    change ‖(0 : J →ᵇ Lp ℂ 2 μ)‖ ≤ R; simpa using hR_pos.le
  obtain ⟨v, -, hv_fix, -, -⟩ :=
    hcontract.exists_fixedPoint' hS_complete hΨ_maps h0_mem (edist_ne_top _ _)
  let u : ℝ → Lp ℂ 2 μ := uOf v
  have hu_glob : IsGlobalWaveVolterraSol hp B b u₀ 0 u := by
    refine ⟨(huOf_cont v).continuousOn, fun t ht ↦ ?_⟩
    have ht1 : 0 < 1 + t := by linarith [show 0 ≤ t from ht]
    have hfix_t := DFunLike.congr_fun hv_fix ⟨t, ht⟩
    have hval : u t = ((1 + t : ℝ) : ℂ) • v ⟨t, ht⟩ := huOf_eq v ht
    have hleft : Ψ v ⟨t, ht⟩ = (((1 + t)⁻¹ : ℝ) : ℂ) •
        (u₀ + ∫ τ in (0 : ℝ)..t, (((t - τ) * b τ : ℝ) : ℂ) • powerNonlinLp hp B (u τ)) := rfl
    rw [hval, ← hfix_t, hleft, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ht1.ne']
    simp
  refine ⟨u, hu_glob, fun T _ ↦ ?_⟩
  have hsolT := hu_glob.isWaveVolterraSolOn T
  exact ⟨hsolT, memLp_top_Ioo_of_continuousOn_Icc hsolT.1⟩

end WaveExistence

/-! ### Decay-monotonicity observation on $L^2(0, T)$ -/

section DecayObservation

/-- **Monotonicity obstruction to uniform $L^2(0, T)$ decay**: if `0 < γ` and a function
`b : ℝ → ℝ` satisfies
`eLpNorm b 2 (volume.restrict (Ioo 0 T)) ≤ ENNReal.ofReal (c * T ^ (-γ))` for every `T > 0`,
then `b =ᵐ[volume.restrict (Ioi 0)] 0`. -/
theorem ae_zero_of_eLpNorm_Ioo_le_rpow_neg {b : ℝ → ℝ} {γ c : ℝ} (hγ : 0 < γ)
    (hb : ∀ T : ℝ, 0 < T →
      eLpNorm b 2 (volume.restrict (Ioo 0 T)) ≤ ENNReal.ofReal (c * T ^ (-γ))) :
    b =ᵐ[volume.restrict (Ioi 0)] 0 := by
  have hzero_Ioo : ∀ n : ℕ, b =ᵐ[volume.restrict (Ioo (0 : ℝ) (n + 1 : ℕ))] 0 := by
    intro n
    have hT₀_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hbound : ∀ᶠ T : ℝ in atTop,
        eLpNorm b 2 (volume.restrict (Ioo (0 : ℝ) (n + 1 : ℕ))) ≤
          ENNReal.ofReal (c * T ^ (-γ)) := by
      filter_upwards [eventually_ge_atTop ((n + 1 : ℕ) : ℝ)] with T hT
      have hmono : (volume : Measure ℝ).restrict (Ioo (0 : ℝ) (n + 1 : ℕ)) ≤
          volume.restrict (Ioo 0 T) :=
        Measure.restrict_mono (Ioo_subset_Ioo_right hT) le_rfl
      exact (eLpNorm_mono_measure b hmono).trans (hb T (hT₀_pos.trans_le hT))
    have htend : Tendsto (fun T : ℝ ↦ ENNReal.ofReal (c * T ^ (-γ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun T : ℝ ↦ c * T ^ (-γ)) atTop (𝓝 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop hγ)
      have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using h2
    have heq0 : eLpNorm b 2 (volume.restrict (Ioo (0 : ℝ) (n + 1 : ℕ))) = 0 :=
      le_antisymm (ge_of_tendsto htend hbound) bot_le
    exact (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp heq0
  have hIoi : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioo (0 : ℝ) (n + 1 : ℕ) := by
    ext x
    simp only [mem_Ioi, mem_iUnion, mem_Ioo]
    exact ⟨fun hx ↦ let ⟨n, hn⟩ := exists_nat_gt x; ⟨n, hx, lt_trans hn (by norm_cast; omega)⟩,
      fun ⟨_, hx, _⟩ ↦ hx⟩
  change ∀ᵐ x ∂volume.restrict (Ioi 0), b x = (0 : ℝ → ℝ) x
  rw [ae_iff, hIoi, Measure.restrict_apply' (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo),
    Set.inter_iUnion]
  refine measure_iUnion_null fun n ↦ ?_
  have hzn : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) (n + 1 : ℕ)), b x = (0 : ℝ → ℝ) x := hzero_Ioo n
  rwa [ae_iff, Measure.restrict_apply' measurableSet_Ioo] at hzn

end DecayObservation

/-! ### Concrete nontrivial positive and negative witnesses -/

section Witnesses

/-- `Fact` instance certifying `1 ≤ ENNReal.ofReal (2 * 2)` for `p = 2` witnesses. -/
private theorem fact_one_le_ofReal_four : Fact (1 ≤ ENNReal.ofReal (2 * (2 : ℝ))) :=
  ⟨by rw [ENNReal.one_le_ofReal]; norm_num⟩

attribute [local instance] fact_one_le_ofReal_four

/-- **Positive witness on the nontrivial counting-measure space `(Fin 2, Measure.count)`**:
with `p = 2`, the zero operator `B = 0`, constant nonzero initial datum `u₀ ≠ 0`, and `b ≡ 1`,
both `IsHeatVolterraSolOn` (on `[0, 1]`) and `IsGlobalWaveVolterraSol` (on `[0, ∞)`, with
`u₁ = 0`) are satisfied by the constant curve `u(t) = u₀`. -/
theorem exists_nonlinearVolterra_positive_witness :
    let _ : Fact (1 ≤ ENNReal.ofReal (2 * (2 : ℝ))) := ⟨by rw [ENNReal.one_le_ofReal]; norm_num⟩
    ∃ (B : Lp ℂ 2 (Measure.count : Measure (Fin 2)) →L[ℂ]
        Lp ℂ (ENNReal.ofReal (2 * (2 : ℝ))) (Measure.count : Measure (Fin 2)))
      (u₀ : Lp ℂ 2 (Measure.count : Measure (Fin 2)))
      (u : ℝ → Lp ℂ 2 (Measure.count : Measure (Fin 2))),
      u₀ ≠ 0 ∧
        IsHeatVolterraSolOn (by norm_num : (1 : ℝ) < 2) B u₀ 1 u ∧
        IsGlobalWaveVolterraSol (by norm_num : (1 : ℝ) < 2) B (fun _ ↦ 1) u₀ 0 u := by
  intro _
  let μ : Measure (Fin 2) := Measure.count
  let B : Lp ℂ 2 μ →L[ℂ] Lp ℂ (ENNReal.ofReal (2 * (2 : ℝ))) μ := 0
  let u₀ : Lp ℂ 2 μ := Lp.const 2 μ (1 : ℂ)
  have hu₀_ne : u₀ ≠ 0 := by
    have hμ_ne : NeZero μ := ⟨fun h0 ↦ by
      have : μ {(0 : Fin 2)} = 0 := by simp [h0]
      simp [μ] at this⟩
    have hnorm : 0 < ‖u₀‖ := by
      rw [Lp.norm_const (p := 2) (μ := μ) (c := (1 : ℂ)) (by norm_num)]
      have hreal : (0 : ℝ) < μ.real Set.univ := by simp [μ, Measure.real]
      have hrpow : (0 : ℝ) < μ.real Set.univ ^ (1 / (2 : ℝ≥0∞).toReal) :=
        Real.rpow_pos_of_pos hreal _
      simpa using hrpow
    exact norm_pos_iff.mp hnorm
  have hpow0 : ∀ w : Lp ℂ 2 μ, powerNonlinLp (by norm_num : (1 : ℝ) < 2) B w = 0 := fun w ↦
    norm_eq_zero.mp (le_antisymm
      ((norm_powerNonlinLp_le _ B w).trans_eq (by simp [B])) (norm_nonneg _))
  refine ⟨B, u₀, fun _ ↦ u₀, hu₀_ne, ?_, ?_⟩
  · exact ⟨continuousOn_const, fun t _ ↦ by simp [hpow0]⟩
  · exact ⟨continuousOn_const, fun t _ ↦ by simp [hpow0]⟩

/-- **Negative witness on the nontrivial counting-measure space `(Fin 2, Measure.count)`**:
with `p = 2`, `B = 0`, and nonzero initial datum `u₀ ≠ 0`, the zero curve `u ≡ 0` satisfies
neither `IsHeatVolterraSolOn` (on `[0, 1]`) nor `IsWaveVolterraSolOn` (on `[0, 1]`) nor
`IsGlobalWaveVolterraSol` (on `[0, ∞)`). -/
theorem exists_nonlinearVolterra_negative_witness :
    let _ : Fact (1 ≤ ENNReal.ofReal (2 * (2 : ℝ))) := ⟨by rw [ENNReal.one_le_ofReal]; norm_num⟩
    ∃ (B : Lp ℂ 2 (Measure.count : Measure (Fin 2)) →L[ℂ]
        Lp ℂ (ENNReal.ofReal (2 * (2 : ℝ))) (Measure.count : Measure (Fin 2)))
      (u₀ : Lp ℂ 2 (Measure.count : Measure (Fin 2)))
      (u : ℝ → Lp ℂ 2 (Measure.count : Measure (Fin 2))),
      u₀ ≠ 0 ∧
        ¬ IsHeatVolterraSolOn (by norm_num : (1 : ℝ) < 2) B u₀ 1 u ∧
        ¬ IsWaveVolterraSolOn (by norm_num : (1 : ℝ) < 2) B (fun _ ↦ 1) u₀ 0 1 u ∧
        ¬ IsGlobalWaveVolterraSol (by norm_num : (1 : ℝ) < 2) B (fun _ ↦ 1) u₀ 0 u := by
  intro _
  obtain ⟨B, u₀, -, hu₀_ne, -, -⟩ := exists_nonlinearVolterra_positive_witness
  refine ⟨B, u₀, fun _ ↦ 0, hu₀_ne, ?_, ?_, ?_⟩
  · intro h; have h0 := h.2 0 (by simp)
    simp only [intervalIntegral.integral_same, add_zero] at h0; exact hu₀_ne h0.symm
  · intro h; have h0 := h.2 0 (by simp)
    simp only [Complex.ofReal_zero, zero_smul, add_zero, intervalIntegral.integral_same] at h0
    exact hu₀_ne h0.symm
  · intro h; have h0 := h.2 0 (by simp)
    simp only [Complex.ofReal_zero, zero_smul, add_zero, intervalIntegral.integral_same] at h0
    exact hu₀_ne h0.symm

end Witnesses

end MeasureTheory
