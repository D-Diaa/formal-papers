/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolyhedralSteklovRegularity.SobolevScale
public import TauCeti.Analysis.Sobolev.Trace.Epigraph.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.W1p.DifferenceQuotient
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Dyadic Kernel Bounds, Whole-Space Fractional Embedding, and Epigraph Hardy Inequality

Elementary physical-space harmonic analysis lemmas supporting the fractional Sobolev trace theorem
on Lipschitz domains (`TauCeti.costabel_lipschitz_fractional_trace`):

* Dyadic-annulus tail and near-origin bounds for radial power kernels on finite-dimensional real
  normed spaces, plus a uniform Slobodeckij kernel bound for bounded Lipschitz functions.
* Whole-space Sobolev embedding `H^1(X) ↪ H^r(X)` for `0 < r < 1` via `L^2` difference quotients.
* The `d`-dimensional fractional Hardy inequality on the strict epigraph `TauCeti.normalEpigraph φ`
  of a globally Lipschitz function `φ : E → ℝ` for `0 < r < 1/2`.

All proofs operate purely in physical space using `Measure.addHaar_ball`, Tonelli's theorem, and
elementary averaging — no Fourier transform, polar coordinates, or real interpolation is required.
-/

public section
noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace TauCeti

/-! ### `L^2` `lintegral` bridges and product dimension -/

section L2Bridge

/-- Expressing the Lebesgue integral of `‖f x‖²` in terms of `eLpNorm f 2 μ` for an a.e. strongly
measurable function `f`. -/
theorem lintegral_ofReal_norm_sq_eq_eLpNorm_sq {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] (μ : Measure X) {f : X → F} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ = eLpNorm f 2 μ ^ 2 := by
  have hp0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hpt : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hf]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- Upper bound `∫⁻ x, ENNReal.ofReal (‖f x‖²) ∂μ ≤ eLpNorm f 2 μ ^ 2` without a measurability
hypothesis. -/
theorem lintegral_ofReal_norm_sq_le_eLpNorm_sq {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] (μ : Measure X) (f : X → F) :
    ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ ≤ eLpNorm f 2 μ ^ 2 := by
  classical
  by_cases hf : AEStronglyMeasurable f μ
  · exact (lintegral_ofReal_norm_sq_eq_eLpNorm_sq μ hf).le
  · rw [eLpNorm_of_not_aestronglyMeasurable hf]
    simp

/-- For an `L^2` element `u`, the `lintegral` of `‖u x‖²` equals `ENNReal.ofReal (‖u‖²)`. -/
theorem lintegral_ofReal_norm_sq_lp_eq {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] {μ : Measure X} (u : Lp F 2 μ) :
    ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) ∂μ = ENNReal.ofReal (‖u‖ ^ 2) := by
  rw [lintegral_ofReal_norm_sq_eq_eLpNorm_sq μ (Lp.aestronglyMeasurable u), ← Lp.eNorm_def,
    ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- The dimension of `WithLp 2 (ℝ × E)` is `finrank ℝ E + 1`. -/
theorem finrank_withLp_prod_real (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    Module.finrank ℝ (WithLp 2 (ℝ × E)) = Module.finrank ℝ E + 1 := by
  rw [(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).toLinearEquiv.finrank_eq,
    Module.finrank_prod, Module.finrank_self, add_comm]

end L2Bridge

/-- For `z : WithLp 2 (A × B)`, `‖z‖ ≤ ‖z.fst‖ + ‖z.snd‖`. -/
theorem withLp_norm_le_norm_fst_add_norm_snd {A B : Type*}
    [SeminormedAddCommGroup A] [SeminormedAddCommGroup B] (z : WithLp 2 (A × B)) :
    ‖z‖ ≤ ‖z.fst‖ + ‖z.snd‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)),
    WithLp.prod_norm_sq_eq_of_L2]
  nlinarith [norm_nonneg z.fst, norm_nonneg z.snd]

/-! ### Stage 1: Dyadic-annulus radial power bounds -/

section DyadicAnnuli

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

omit [Nontrivial V] in
/-- **Dyadic-annulus tail bound**: for `α > 0` and `R > 0`, the radial kernel
`‖h‖^{-(dim V + α)}` integrated over `{R ≤ ‖h‖}` is bounded by `C(V, α) R^{-α}`. -/
theorem lintegral_inv_norm_rpow_tail_le {α R : ℝ} (hα : 0 < α) (hR : 0 < R) :
    ∫⁻ h in {h : V | R ≤ ‖h‖},
      ENNReal.ofReal (1 / ‖h‖ ^ ((Module.finrank ℝ V : ℝ) + α)) ∂volume ≤
      ENNReal.ofReal (((2 : ℝ) ^ Module.finrank ℝ V *
        (volume (Metric.ball (0 : V) 1)).toReal / (1 - (2 : ℝ) ^ (-α))) * R ^ (-α)) := by
  classical
  set m : ℕ := Module.finrank ℝ V
  set v₀ : ℝ := (volume (Metric.ball (0 : V) 1)).toReal
  have hv₀_eq : volume (Metric.ball (0 : V) 1) = ENNReal.ofReal v₀ :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  have hv₀_nonneg : 0 ≤ v₀ := ENNReal.toReal_nonneg
  let A : ℕ → Set V := fun k ↦ {h : V | (2 : ℝ) ^ k * R ≤ ‖h‖ ∧ ‖h‖ < (2 : ℝ) ^ (k + 1) * R}
  have hcover : {h : V | R ≤ ‖h‖} ⊆ ⋃ k : ℕ, A k := by
    intro h hh
    have hex : ∃ k : ℕ, ‖h‖ < (2 : ℝ) ^ (k + 1) * R := by
      obtain ⟨N, hN⟩ := exists_nat_gt (‖h‖ / R)
      refine ⟨N, ?_⟩
      have h1 : (N : ℝ) < (2 : ℝ) ^ (N + 1) := by
        have hlt : N < 2 ^ N := Nat.lt_two_pow_self
        have hle : 2 ^ N ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ N)
        exact_mod_cast hlt.trans_le hle
      exact (div_lt_iff₀ hR).1 (hN.trans h1)
    let k := Nat.find hex
    have hk_lt : ‖h‖ < (2 : ℝ) ^ (k + 1) * R := Nat.find_spec hex
    have hk_le : (2 : ℝ) ^ k * R ≤ ‖h‖ := by
      cases hk : k with
      | zero => simpa using hh
      | succ j =>
        have hmin : ¬ (‖h‖ < (2 : ℝ) ^ (j + 1) * R) :=
          Nat.find_min hex (by omega)
        exact not_lt.1 hmin
    exact mem_iUnion.2 ⟨k, hk_le, hk_lt⟩
  have hstep : ∀ k : ℕ,
      ∫⁻ h in A k, ENNReal.ofReal (1 / ‖h‖ ^ ((m : ℝ) + α)) ∂volume ≤
        ENNReal.ofReal (((2 : ℝ) ^ m * v₀ * R ^ (-α)) * ((2 : ℝ) ^ (-α)) ^ k) := by
    intro k
    have hRk_pos : 0 < (2 : ℝ) ^ k * R := by positivity
    have hRk1_pos : 0 < (2 : ℝ) ^ (k + 1) * R := by positivity
    calc ∫⁻ h in A k, ENNReal.ofReal (1 / ‖h‖ ^ ((m : ℝ) + α)) ∂volume
        ≤ ∫⁻ _ in A k, ENNReal.ofReal (1 / ((2 : ℝ) ^ k * R) ^ ((m : ℝ) + α)) ∂volume := by
          refine setLIntegral_mono' (by
            have h1 : MeasurableSet {h : V | (2 : ℝ) ^ k * R ≤ ‖h‖} :=
              measurableSet_le measurable_const continuous_norm.measurable
            have h2 : MeasurableSet {h : V | ‖h‖ < (2 : ℝ) ^ (k + 1) * R} :=
              measurableSet_lt continuous_norm.measurable measurable_const
            exact h1.inter h2) fun h hh ↦ ?_
          refine ENNReal.ofReal_le_ofReal ?_
          exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hRk_pos _)
            (Real.rpow_le_rpow hRk_pos.le hh.1 (by positivity))
      _ = ENNReal.ofReal (1 / ((2 : ℝ) ^ k * R) ^ ((m : ℝ) + α)) * volume (A k) :=
          setLIntegral_const (A k) _
      _ ≤ ENNReal.ofReal (1 / ((2 : ℝ) ^ k * R) ^ ((m : ℝ) + α)) *
            volume (Metric.ball (0 : V) ((2 : ℝ) ^ (k + 1) * R)) := by
          gcongr
          intro h hh
          simpa [Metric.mem_ball, dist_zero_right] using hh.2
      _ = ENNReal.ofReal (((2 : ℝ) ^ m * v₀ * R ^ (-α)) * ((2 : ℝ) ^ (-α)) ^ k) := by
          rw [Measure.addHaar_ball_of_pos volume 0 hRk1_pos, hv₀_eq,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpow1 : ((2 : ℝ) ^ k * R) ^ ((m : ℝ) + α) =
              ((2 : ℝ) ^ k * R) ^ m * (((2 : ℝ) ^ k) ^ α * R ^ α) := by
            rw [Real.rpow_add hRk_pos, Real.rpow_natCast, Real.mul_rpow (by positivity) hR.le]
          have hpow2 : ((2 : ℝ) ^ (k + 1) * R) ^ m = (2 : ℝ) ^ m * ((2 : ℝ) ^ k * R) ^ m := by
            rw [pow_succ, mul_right_comm, mul_pow, mul_comm ((2 : ℝ) ^ m)]
          have hpow3 : (((2 : ℝ) ^ k) ^ α)⁻¹ = ((2 : ℝ) ^ (-α)) ^ k := by
            rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_neg (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (-α)) k,
              ← Real.rpow_mul (by norm_num)]
            congr 1
            ring
          rw [hpow1, hpow2, one_div, mul_inv, mul_inv, ← Real.rpow_neg hR.le, hpow3]
          have hne : ((2 : ℝ) ^ k * R) ^ m ≠ 0 := by positivity
          field_simp [hne]
  have hq0 : 0 ≤ (2 : ℝ) ^ (-α) := by positivity
  have hq1 : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  calc ∫⁻ h in {h : V | R ≤ ‖h‖},
        ENNReal.ofReal (1 / ‖h‖ ^ ((m : ℝ) + α)) ∂volume
      ≤ ∫⁻ h in ⋃ k : ℕ, A k, ENNReal.ofReal (1 / ‖h‖ ^ ((m : ℝ) + α)) ∂volume :=
        lintegral_mono_set hcover
    _ ≤ ∑' k : ℕ, ∫⁻ h in A k, ENNReal.ofReal (1 / ‖h‖ ^ ((m : ℝ) + α)) ∂volume :=
        lintegral_iUnion_le A _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ m * v₀ * R ^ (-α)) * ((2 : ℝ) ^ (-α)) ^ k) :=
        tsum_le_tsum hstep
    _ = ENNReal.ofReal (∑' k : ℕ, ((2 : ℝ) ^ m * v₀ * R ^ (-α)) * ((2 : ℝ) ^ (-α)) ^ k) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
          ((summable_geometric_of_lt_one hq0 hq1).mul_left _)]
    _ = ENNReal.ofReal (((2 : ℝ) ^ m * v₀ / (1 - (2 : ℝ) ^ (-α))) * R ^ (-α)) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
        congr 1
        ring

/-- **Dyadic-annulus near-origin bound**: for `β > 0` and `R > 0`, the radial kernel
`‖h‖^β / ‖h‖^(dim V)` integrated over `{‖h‖ < R}` is bounded by `C(V, β) R^β`. -/
theorem lintegral_norm_rpow_div_finrank_near_le {β R : ℝ} (hβ : 0 < β) (hR : 0 < R) :
    ∫⁻ h in {h : V | ‖h‖ < R},
      ENNReal.ofReal (‖h‖ ^ β / ‖h‖ ^ Module.finrank ℝ V) ∂volume ≤
      ENNReal.ofReal (((2 : ℝ) ^ Module.finrank ℝ V *
        (volume (Metric.ball (0 : V) 1)).toReal / (1 - (2 : ℝ) ^ (-β))) * R ^ β) := by
  classical
  set m : ℕ := Module.finrank ℝ V
  set v₀ : ℝ := (volume (Metric.ball (0 : V) 1)).toReal
  have hv₀_eq : volume (Metric.ball (0 : V) 1) = ENNReal.ofReal v₀ :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  have hv₀_nonneg : 0 ≤ v₀ := ENNReal.toReal_nonneg
  have hzero : volume ({(0 : V)} : Set V) = 0 := by simp
  have hdiff : ∫⁻ h in {h : V | ‖h‖ < R},
      ENNReal.ofReal (‖h‖ ^ β / ‖h‖ ^ m) ∂volume =
      ∫⁻ h in {h : V | 0 < ‖h‖ ∧ ‖h‖ < R},
        ENNReal.ofReal (‖h‖ ^ β / ‖h‖ ^ m) ∂volume := by
    have hae_set : ({h : V | ‖h‖ < R} : Set V) =ᵐ[volume] {h : V | 0 < ‖h‖ ∧ ‖h‖ < R} := by
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun h hh ↦ ?_) hzero, measure_mono_null (fun h hh ↦ ?_) hzero⟩
      · simp only [Set.mem_sdiff, mem_ofPred_eq] at hh
        have hnot : ¬ (0 < ‖h‖) := fun hpos ↦ hh.2 ⟨hpos, hh.1⟩
        have : ‖h‖ = 0 := le_antisymm (not_lt.1 hnot) (norm_nonneg h)
        exact mem_singleton_iff.2 (norm_eq_zero.1 this)
      · exact absurd hh.1.2 hh.2
    rw [Measure.restrict_congr_set hae_set]
  rw [hdiff]
  let B : ℕ → Set V := fun k ↦
    {h : V | ((2 : ℝ)⁻¹) ^ (k + 1) * R ≤ ‖h‖ ∧ ‖h‖ < ((2 : ℝ)⁻¹) ^ k * R}
  have hcover : {h : V | 0 < ‖h‖ ∧ ‖h‖ < R} ⊆ ⋃ k : ℕ, B k := by
    intro h ⟨hpos, hlt⟩
    have hex : ∃ k : ℕ, ((2 : ℝ)⁻¹) ^ (k + 1) * R ≤ ‖h‖ := by
      obtain ⟨N, hN⟩ := exists_nat_gt (R / ‖h‖)
      refine ⟨N, ?_⟩
      have h1 : (N : ℝ) < (2 : ℝ) ^ (N + 1) := by
        have hltN : N < 2 ^ N := Nat.lt_two_pow_self
        have hleN : 2 ^ N ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ N)
        exact_mod_cast hltN.trans_le hleN
      have h2 : R < (2 : ℝ) ^ (N + 1) * ‖h‖ := (div_lt_iff₀ hpos).1 (hN.trans h1)
      rw [inv_pow]
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (N + 1) := by positivity
      calc ((2 : ℝ) ^ (N + 1))⁻¹ * R ≤ ((2 : ℝ) ^ (N + 1))⁻¹ * ((2 : ℝ) ^ (N + 1) * ‖h‖) := by
            gcongr
        _ = ‖h‖ := by field_simp [hpos2.ne']
    let k := Nat.find hex
    have hk_le : ((2 : ℝ)⁻¹) ^ (k + 1) * R ≤ ‖h‖ := Nat.find_spec hex
    have hk_lt : ‖h‖ < ((2 : ℝ)⁻¹) ^ k * R := by
      cases hk : k with
      | zero => simpa using hlt
      | succ j =>
        have hmin : ¬ (((2 : ℝ)⁻¹) ^ (j + 1) * R ≤ ‖h‖) := Nat.find_min hex (by omega)
        exact not_le.1 hmin
    exact mem_iUnion.2 ⟨k, hk_le, hk_lt⟩
  have hstep : ∀ k : ℕ,
      ∫⁻ h in B k, ENNReal.ofReal (‖h‖ ^ β / ‖h‖ ^ m) ∂volume ≤
        ENNReal.ofReal (((2 : ℝ) ^ m * v₀ * R ^ β) * ((2 : ℝ) ^ (-β)) ^ k) := by
    intro k
    set rk : ℝ := ((2 : ℝ)⁻¹) ^ k * R
    have hrk_pos : 0 < rk := by positivity
    have hhalf_pos : 0 < ((2 : ℝ)⁻¹) ^ (k + 1) * R := by positivity
    have hhalf_eq : ((2 : ℝ)⁻¹) ^ (k + 1) * R = rk / 2 := by
      simp only [rk, pow_succ]
      ring
    calc ∫⁻ h in B k, ENNReal.ofReal (‖h‖ ^ β / ‖h‖ ^ m) ∂volume
        ≤ ∫⁻ _ in B k, ENNReal.ofReal (rk ^ β / (rk / 2) ^ m) ∂volume := by
          refine setLIntegral_mono' (by
            have h1 : MeasurableSet {h : V | ((2 : ℝ)⁻¹) ^ (k + 1) * R ≤ ‖h‖} :=
              measurableSet_le measurable_const continuous_norm.measurable
            have h2 : MeasurableSet {h : V | ‖h‖ < rk} :=
              measurableSet_lt continuous_norm.measurable measurable_const
            exact h1.inter h2) fun h hh ↦ ?_
          refine ENNReal.ofReal_le_ofReal ?_
          have hh_lo : rk / 2 ≤ ‖h‖ := hhalf_eq ▸ hh.1
          have hh_hi : ‖h‖ ≤ rk := hh.2.le
          exact div_le_div₀ (Real.rpow_nonneg hrk_pos.le _)
            (Real.rpow_le_rpow (norm_nonneg _) hh_hi hβ.le)
            (by positivity) (pow_le_pow_left₀ (by positivity) hh_lo m)
      _ = ENNReal.ofReal (rk ^ β / (rk / 2) ^ m) * volume (B k) := setLIntegral_const (B k) _
      _ ≤ ENNReal.ofReal (rk ^ β / (rk / 2) ^ m) * volume (Metric.ball (0 : V) rk) := by
          gcongr
          intro h hh
          simpa [Metric.mem_ball, dist_zero_right, rk] using hh.2
      _ = ENNReal.ofReal (((2 : ℝ) ^ m * v₀ * R ^ β) * ((2 : ℝ) ^ (-β)) ^ k) := by
          rw [Measure.addHaar_ball_of_pos volume 0 hrk_pos, hv₀_eq,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hrk_rpow : rk ^ β = R ^ β * ((2 : ℝ) ^ (-β)) ^ k := by
            simp only [rk]
            rw [Real.mul_rpow (by positivity) hR.le, mul_comm, inv_pow,
              Real.inv_rpow (by positivity), ← Real.rpow_natCast (2 : ℝ) k,
              ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num),
              ← Real.rpow_natCast ((2 : ℝ) ^ (-β)) k, ← Real.rpow_mul (by norm_num)]
            congr 2
            ring
          rw [div_pow, div_div_eq_mul_div, hrk_rpow]
          have hne : rk ^ m ≠ 0 := by positivity
          simp only [m] at hne ⊢
          field_simp [hne]
  have hq0 : 0 ≤ (2 : ℝ) ^ (-β) := by positivity
  have hq1 : (2 : ℝ) ^ (-β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  calc ∫⁻ h in {h : V | 0 < ‖h‖ ∧ ‖h‖ < R},
        ENNReal.ofReal (‖h‖ ^ β / ‖h‖ ^ m) ∂volume
      ≤ ∫⁻ h in ⋃ k : ℕ, B k, ENNReal.ofReal (‖h‖ ^ β / ‖h‖ ^ m) ∂volume :=
        lintegral_mono_set hcover
    _ ≤ ∑' k : ℕ, ∫⁻ h in B k, ENNReal.ofReal (‖h‖ ^ β / ‖h‖ ^ m) ∂volume :=
        lintegral_iUnion_le B _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ m * v₀ * R ^ β) * ((2 : ℝ) ^ (-β)) ^ k) :=
        tsum_le_tsum hstep
    _ = ENNReal.ofReal (∑' k : ℕ, ((2 : ℝ) ^ m * v₀ * R ^ β) * ((2 : ℝ) ^ (-β)) ^ k) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
          ((summable_geometric_of_lt_one hq0 hq1).mul_left _)]
    _ = ENNReal.ofReal (((2 : ℝ) ^ m * v₀ / (1 - (2 : ℝ) ^ (-β))) * R ^ β) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
        congr 1
        ring

/-- **Uniform Slobodeckij kernel bound for bounded Lipschitz functions**: if `0 < r < 1` and
`f : V → W` satisfies `‖f x‖ ≤ M` and `‖f x - f y‖ ≤ M ‖x - y‖` everywhere, then
`∫_V ‖f x - f y‖² / ‖x - y‖^(dim V + 2 r) dy` is uniformly bounded in `x` by a constant depending
only on `V`, `r`, and `M`. -/
theorem lintegral_lipschitz_kernel_le {W : Type*} [NormedAddCommGroup W]
    {r M : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : V → W), (∀ x, ‖f x‖ ≤ M) → (∀ x y, ‖f x - f y‖ ≤ M * ‖x - y‖) → ∀ x : V,
        ∫⁻ y, ENNReal.ofReal
          (‖f x - f y‖ ^ 2 / ‖x - y‖ ^ ((Module.finrank ℝ V : ℝ) + 2 * r)) ∂volume ≤
          ENNReal.ofReal C := by
  set m : ℕ := Module.finrank ℝ V
  set v₀ : ℝ := (volume (Metric.ball (0 : V) 1)).toReal
  have hv₀ : 0 ≤ v₀ := ENNReal.toReal_nonneg
  have hβ : 0 < 2 - 2 * r := by linarith
  have hα : 0 < 2 * r := by linarith
  have h1β : 0 < 1 - (2 : ℝ) ^ (-(2 - 2 * r)) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have h1α : 0 < 1 - (2 : ℝ) ^ (-(2 * r)) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  set Cnear : ℝ := (2 : ℝ) ^ m * v₀ / (1 - (2 : ℝ) ^ (-(2 - 2 * r)))
  set Ctail : ℝ := (2 : ℝ) ^ m * v₀ / (1 - (2 : ℝ) ^ (-(2 * r)))
  refine ⟨M ^ 2 * Cnear + 4 * M ^ 2 * Ctail, by positivity, fun f hfb hflip x ↦ ?_⟩
  -- Change variable `y = x + h` so `‖x - y‖ = ‖h‖`.
  have hchg : ∫⁻ y, ENNReal.ofReal (‖f x - f y‖ ^ 2 / ‖x - y‖ ^ ((m : ℝ) + 2 * r)) ∂volume =
      ∫⁻ h, ENNReal.ofReal (‖f x - f (x + h)‖ ^ 2 / ‖h‖ ^ ((m : ℝ) + 2 * r)) ∂volume := by
    rw [← (measurePreserving_add_left (volume : Measure V) x).lintegral_comp_emb
      (measurableEmbedding_addLeft x)]
    refine lintegral_congr fun h ↦ ?_
    simp [sub_add_cancel_left]
  rw [hchg]
  have hs_meas : MeasurableSet {h : V | ‖h‖ < 1} :=
    measurableSet_lt continuous_norm.measurable measurable_const
  have hcompl : ({h : V | ‖h‖ < 1} : Set V)ᶜ = {h : V | 1 ≤ ‖h‖} := by
    ext h
    simp
  rw [← lintegral_add_compl _ hs_meas, hcompl]
  -- Near-origin region `‖h‖ < 1`.
  have hInear : ∫⁻ h in {h : V | ‖h‖ < 1},
      ENNReal.ofReal (‖f x - f (x + h)‖ ^ 2 / ‖h‖ ^ ((m : ℝ) + 2 * r)) ∂volume ≤
      ENNReal.ofReal (M ^ 2 * Cnear) := by
    have hpt : ∀ h ∈ {h : V | ‖h‖ < 1},
        ENNReal.ofReal (‖f x - f (x + h)‖ ^ 2 / ‖h‖ ^ ((m : ℝ) + 2 * r)) ≤
          ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (‖h‖ ^ (2 - 2 * r) / ‖h‖ ^ m) := by
      intro h _
      rw [← ENNReal.ofReal_mul (sq_nonneg M)]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hh0 : ‖h‖ = 0
      · have heq : h = 0 := norm_eq_zero.1 hh0
        rw [heq, add_zero, sub_self, norm_zero, zero_pow two_ne_zero, zero_div]
        positivity
      · have hpos : 0 < ‖h‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hh0)
        have hlip : ‖f x - f (x + h)‖ ^ 2 ≤ M ^ 2 * ‖h‖ ^ 2 := by
          have h1 : ‖f x - f (x + h)‖ ≤ M * ‖h‖ := by
            simpa [sub_add_cancel_left] using hflip x (x + h)
          calc ‖f x - f (x + h)‖ ^ 2 ≤ (M * ‖h‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) h1 2
            _ = M ^ 2 * ‖h‖ ^ 2 := mul_pow M ‖h‖ 2
        have hpow : ‖h‖ ^ 2 / ‖h‖ ^ ((m : ℝ) + 2 * r) = ‖h‖ ^ (2 - 2 * r) / ‖h‖ ^ m := by
          rw [Real.rpow_add hpos, Real.rpow_natCast, Real.rpow_sub hpos, Real.rpow_two]
          have h1 : ‖h‖ ^ m ≠ 0 := by positivity
          have h2 : ‖h‖ ^ (2 * r) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
          field_simp [h1, h2]
        calc ‖f x - f (x + h)‖ ^ 2 / ‖h‖ ^ ((m : ℝ) + 2 * r)
            ≤ (M ^ 2 * ‖h‖ ^ 2) / ‖h‖ ^ ((m : ℝ) + 2 * r) := by
              gcongr
          _ = M ^ 2 * (‖h‖ ^ 2 / ‖h‖ ^ ((m : ℝ) + 2 * r)) := mul_div_assoc _ _ _
          _ = M ^ 2 * (‖h‖ ^ (2 - 2 * r) / ‖h‖ ^ m) := by rw [hpow]
    calc ∫⁻ h in {h : V | ‖h‖ < 1},
          ENNReal.ofReal (‖f x - f (x + h)‖ ^ 2 / ‖h‖ ^ ((m : ℝ) + 2 * r)) ∂volume
        ≤ ∫⁻ h in {h : V | ‖h‖ < 1},
            ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (‖h‖ ^ (2 - 2 * r) / ‖h‖ ^ m) ∂volume :=
          setLIntegral_mono' hs_meas hpt
      _ = ENNReal.ofReal (M ^ 2) *
            ∫⁻ h in {h : V | ‖h‖ < 1}, ENNReal.ofReal (‖h‖ ^ (2 - 2 * r) / ‖h‖ ^ m) ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (Cnear * (1 : ℝ) ^ (2 - 2 * r)) := by
          gcongr
          exact lintegral_norm_rpow_div_finrank_near_le (V := V) hβ zero_lt_one
      _ = ENNReal.ofReal (M ^ 2 * Cnear) := by
          rw [Real.one_rpow, mul_one, ← ENNReal.ofReal_mul (sq_nonneg M)]
  -- Far-field region `1 ≤ ‖h‖`.
  have hItail : ∫⁻ h in {h : V | 1 ≤ ‖h‖},
      ENNReal.ofReal (‖f x - f (x + h)‖ ^ 2 / ‖h‖ ^ ((m : ℝ) + 2 * r)) ∂volume ≤
      ENNReal.ofReal (4 * M ^ 2 * Ctail) := by
    have hpt : ∀ h ∈ {h : V | 1 ≤ ‖h‖},
        ENNReal.ofReal (‖f x - f (x + h)‖ ^ 2 / ‖h‖ ^ ((m : ℝ) + 2 * r)) ≤
          ENNReal.ofReal (4 * M ^ 2) *
            ENNReal.ofReal (1 / ‖h‖ ^ ((m : ℝ) + 2 * r)) := by
      intro h _
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hbd : ‖f x - f (x + h)‖ ^ 2 ≤ 4 * M ^ 2 := by
        have h1 : ‖f x - f (x + h)‖ ≤ 2 * M := by
          calc ‖f x - f (x + h)‖ ≤ ‖f x‖ + ‖f (x + h)‖ := norm_sub_le _ _
            _ ≤ M + M := add_le_add (hfb x) (hfb (x + h))
            _ = 2 * M := by ring
        calc ‖f x - f (x + h)‖ ^ 2 ≤ (2 * M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ = 4 * M ^ 2 := by ring
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hbd (Real.rpow_nonneg (norm_nonneg _) _)
    calc ∫⁻ h in {h : V | 1 ≤ ‖h‖},
          ENNReal.ofReal (‖f x - f (x + h)‖ ^ 2 / ‖h‖ ^ ((m : ℝ) + 2 * r)) ∂volume
        ≤ ∫⁻ h in {h : V | 1 ≤ ‖h‖},
            ENNReal.ofReal (4 * M ^ 2) *
              ENNReal.ofReal (1 / ‖h‖ ^ ((m : ℝ) + 2 * r)) ∂volume :=
          setLIntegral_mono' (measurableSet_le measurable_const continuous_norm.measurable) hpt
      _ = ENNReal.ofReal (4 * M ^ 2) *
            ∫⁻ h in {h : V | 1 ≤ ‖h‖},
              ENNReal.ofReal (1 / ‖h‖ ^ ((m : ℝ) + 2 * r)) ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (4 * M ^ 2) * ENNReal.ofReal (Ctail * (1 : ℝ) ^ (-(2 * r))) := by
          gcongr
          exact lintegral_inv_norm_rpow_tail_le (V := V) hα zero_lt_one
      _ = ENNReal.ofReal (4 * M ^ 2 * Ctail) := by
          rw [Real.one_rpow, mul_one, ← ENNReal.ofReal_mul (by positivity)]
  calc _ ≤ ENNReal.ofReal (M ^ 2 * Cnear) + ENNReal.ofReal (4 * M ^ 2 * Ctail) :=
        add_le_add hInear hItail
    _ = ENNReal.ofReal (M ^ 2 * Cnear + 4 * M ^ 2 * Ctail) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm

end DyadicAnnuli

/-! ### Stage 2: Whole-space embedding `H^1(X) ↪ H^r(X)` -/

section WholeSpaceEmbedding

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] [Nontrivial X]

/-- **Whole-space fractional Sobolev embedding `H^1(X) ↪ H^r(X)`** for `0 < r < 1`: the
Slobodeckij `H^r(X)` seminorm squared of `W ∈ H^1(X)` is bounded by `C(X, r) ‖W‖_{H^1(X)}²`. -/
theorem wholeSpace_slobodeckij_le_h1 {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : W1p (volume : Measure X) ⊤ 2,
      ∫⁻ x, (∫⁻ y, ENNReal.ofReal
          (|W1p.value W x - W1p.value W y| ^ 2 /
            ‖x - y‖ ^ ((Module.finrank ℝ X : ℝ) + 2 * r)) ∂volume) ∂volume ≤
        ENNReal.ofReal (C * ‖W‖ ^ 2) := by
  set d : ℕ := Module.finrank ℝ X
  set v₀ : ℝ := (volume (Metric.ball (0 : X) 1)).toReal
  have hv₀ : 0 ≤ v₀ := ENNReal.toReal_nonneg
  have hβ : 0 < 2 - 2 * r := by linarith
  have hα : 0 < 2 * r := by linarith
  have h1β : 0 < 1 - (2 : ℝ) ^ (-(2 - 2 * r)) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have h1α : 0 < 1 - (2 : ℝ) ^ (-(2 * r)) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  set Cnear : ℝ := (2 : ℝ) ^ d * v₀ / (1 - (2 : ℝ) ^ (-(2 - 2 * r)))
  set Ctail : ℝ := (2 : ℝ) ^ d * v₀ / (1 - (2 : ℝ) ^ (-(2 * r)))
  refine ⟨Cnear + 4 * Ctail, by positivity, fun W ↦ ?_⟩
  have htop : (volume : Measure X).restrict ((⊤ : Opens X) : Set X) = volume := by
    simp
  have hval_meas : AEMeasurable (W1p.value W : X → ℝ) volume := by
    simpa [htop] using (Lp.aestronglyMeasurable (W1p.value W)).aemeasurable
  let f : X → ℝ := hval_meas.mk (W1p.value W)
  have hf_meas : Measurable f := hval_meas.measurable_mk
  have hf_ae : (W1p.value W : X → ℝ) =ᵐ[volume] f := hval_meas.ae_eq_mk
  -- Replace `W1p.value W` by its measurable representative `f`, substitute `y = x + h`, and swap.
  have hrew : ∫⁻ x, (∫⁻ y, ENNReal.ofReal
        (|W1p.value W x - W1p.value W y| ^ 2 / ‖x - y‖ ^ ((d : ℝ) + 2 * r)) ∂volume) ∂volume =
      ∫⁻ h, (∫⁻ x, ENNReal.ofReal
        (|f (x + h) - f x| ^ 2 / ‖h‖ ^ ((d : ℝ) + 2 * r)) ∂volume) ∂volume := by
    calc ∫⁻ x, (∫⁻ y, ENNReal.ofReal
          (|W1p.value W x - W1p.value W y| ^ 2 / ‖x - y‖ ^ ((d : ℝ) + 2 * r)) ∂volume) ∂volume
        = ∫⁻ x, (∫⁻ y, ENNReal.ofReal
            (|f x - f y| ^ 2 / ‖x - y‖ ^ ((d : ℝ) + 2 * r)) ∂volume) ∂volume := by
          refine lintegral_congr_ae ?_
          filter_upwards [hf_ae] with x hx
          refine lintegral_congr_ae ?_
          filter_upwards [hf_ae] with y hy
          rw [hx, hy]
      _ = ∫⁻ x, (∫⁻ h, ENNReal.ofReal
            (|f (x + h) - f x| ^ 2 / ‖h‖ ^ ((d : ℝ) + 2 * r)) ∂volume) ∂volume := by
          refine lintegral_congr fun x ↦ ?_
          rw [← (measurePreserving_add_left (volume : Measure X) x).lintegral_comp_emb
            (measurableEmbedding_addLeft x)]
          refine lintegral_congr fun h ↦ ?_
          rw [sub_add_cancel_left, norm_neg, abs_sub_comm]
      _ = ∫⁻ h, (∫⁻ x, ENNReal.ofReal
            (|f (x + h) - f x| ^ 2 / ‖h‖ ^ ((d : ℝ) + 2 * r)) ∂volume) ∂volume := by
          refine lintegral_lintegral_swap ?_
          have hm1 : Measurable fun p : X × X ↦ f (p.1 + p.2) :=
            hf_meas.comp (measurable_fst.add measurable_snd)
          have hm2 : Measurable fun p : X × X ↦ f p.1 := hf_meas.comp measurable_fst
          have hm3 : Measurable fun p : X × X ↦ ‖p.2‖ ^ ((d : ℝ) + 2 * r) :=
            (continuous_norm.measurable.comp measurable_snd).pow_const _
          exact (((continuous_abs.measurable.comp (hm1.sub hm2)).pow_const 2).div
            hm3).ennreal_ofReal.aemeasurable
  rw [hrew]
  -- For every `h : X`, bound `∫⁻ x, |f (x + h) - f x|²` by `‖h‖² ‖W‖²` and by `4 ‖W‖²`.
  have hdiff_grad : ∀ h : X,
      ∫⁻ x, ENNReal.ofReal (|f (x + h) - f x| ^ 2) ∂volume ≤
        ENNReal.ofReal (‖h‖ ^ 2 * ‖W‖ ^ 2) := by
    intro h
    have hae_h : (fun x ↦ |f (x + h) - f x| ^ 2) =ᵐ[volume]
        fun x ↦ ‖W1p.value W (x + h) - W1p.value W x‖ ^ 2 := by
      have hshift_ae :=
        (measurePreserving_add_right (volume : Measure X) h).quasiMeasurePreserving.ae hf_ae
      filter_upwards [hf_ae, hshift_ae] with x h1 h2
      rw [h1, h2, Real.norm_eq_abs]
    rw [lintegral_congr_ae (hae_h.mono fun _ hx ↦ congrArg ENNReal.ofReal hx)]
    have htr := W1p.eLpNorm_value_comp_add_sub_le_of_top (mu := (volume : Measure X))
      (K := univ) (T := univ) (p := 2) ENNReal.ofNat_ne_top W h MeasurableSet.univ
      (fun _ _ _ _ ↦ mem_univ _)
    rw [Measure.restrict_univ] at htr
    have hcs : eLpNorm (fun x ↦ ⟪h, W1p.gradient W x⟫_ℝ) 2 volume ≤
        ENNReal.ofReal ‖h‖ * eLpNorm (W1p.gradient W) 2 volume := by
      have hg_asm : AEStronglyMeasurable (W1p.gradient W : X → X) volume :=
        Eq.subst (motive := fun μ ↦ AEStronglyMeasurable (W1p.gradient W : X → X) μ) htop
          (Lp.aestronglyMeasurable (W1p.gradient W))
      have hinner_asm : AEStronglyMeasurable (fun x ↦ ⟪h, W1p.gradient W x⟫_ℝ) volume :=
        continuous_inner.comp_aestronglyMeasurable (aestronglyMeasurable_const.prodMk hg_asm)
      have hpt : ∀ x, ‖⟪h, W1p.gradient W x⟫_ℝ‖ ≤ ‖h‖ * ‖W1p.gradient W x‖ := fun x ↦ by
        rw [Real.norm_eq_abs]
        exact abs_real_inner_le_norm h _
      calc eLpNorm (fun x ↦ ⟪h, W1p.gradient W x⟫_ℝ) 2 volume
          ≤ eLpNorm (‖h‖ • (W1p.gradient W : X → X)) 2 volume := by
            refine eLpNorm_mono hinner_asm fun x ↦ ?_
            rw [Pi.smul_apply, norm_smul, norm_norm]
            exact hpt x
        _ = ENNReal.ofReal ‖h‖ * eLpNorm (W1p.gradient W) 2 volume := by
            rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs,
              abs_of_nonneg (norm_nonneg h)]
    have hgrad_le : eLpNorm (W1p.gradient W) 2 volume ≤ ENNReal.ofReal ‖W‖ := by
      have hg_eq : eLpNorm (W1p.gradient W : X → X) 2 volume =
          eLpNorm (W1p.gradient W : X → X) 2 (volume.restrict (⊤ : Opens X)) :=
        congrArg (fun μ ↦ eLpNorm (W1p.gradient W : X → X) 2 μ) htop.symm
      rw [hg_eq, ← Lp.eNorm_def, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (W1p.norm_gradient_le W)
    have hcomb : eLpNorm (fun x ↦ W1p.value W (x + h) - W1p.value W x) 2 volume ≤
        ENNReal.ofReal (‖h‖ * ‖W‖) := by
      calc _ ≤ ENNReal.ofReal ‖h‖ * ENNReal.ofReal ‖W‖ :=
            htr.trans (hcs.trans (mul_le_mul_right hgrad_le _))
        _ = ENNReal.ofReal (‖h‖ * ‖W‖) := (ENNReal.ofReal_mul (norm_nonneg h)).symm
    calc ∫⁻ x, ENNReal.ofReal (‖W1p.value W (x + h) - W1p.value W x‖ ^ 2) ∂volume
        ≤ eLpNorm (fun x ↦ W1p.value W (x + h) - W1p.value W x) 2 volume ^ 2 :=
          lintegral_ofReal_norm_sq_le_eLpNorm_sq volume _
      _ ≤ ENNReal.ofReal (‖h‖ * ‖W‖) ^ 2 := by gcongr
      _ = ENNReal.ofReal (‖h‖ ^ 2 * ‖W‖ ^ 2) := by
          rw [← ENNReal.ofReal_pow (by positivity), mul_pow]
  have hdiff_L2 : ∀ h : X,
      ∫⁻ x, ENNReal.ofReal (|f (x + h) - f x| ^ 2) ∂volume ≤
        ENNReal.ofReal (4 * ‖W‖ ^ 2) := by
    intro h
    have hf_sq : ∫⁻ x, ENNReal.ofReal (|f x| ^ 2) ∂volume ≤ ENNReal.ofReal (‖W‖ ^ 2) := by
      have hae1 : (fun x ↦ ENNReal.ofReal (|f x| ^ 2)) =ᵐ[volume]
          fun x ↦ ENNReal.ofReal (‖W1p.value W x‖ ^ 2) :=
        hf_ae.symm.mono fun _ hx ↦ by dsimp only; rw [hx, Real.norm_eq_abs]
      have hv_eq : ∫⁻ x, ENNReal.ofReal (‖W1p.value W x‖ ^ 2) ∂volume =
          ENNReal.ofReal (‖W1p.value W‖ ^ 2) :=
        (congrArg (fun μ ↦ ∫⁻ x, ENNReal.ofReal (‖W1p.value W x‖ ^ 2) ∂μ) htop.symm).trans
          (lintegral_ofReal_norm_sq_lp_eq (W1p.value W))
      rw [lintegral_congr_ae hae1, hv_eq]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (W1p.norm_value_le W) 2)
    have hshift : ∫⁻ x, ENNReal.ofReal (|f (x + h)| ^ 2) ∂volume =
        ∫⁻ x, ENNReal.ofReal (|f x| ^ 2) ∂volume :=
      (measurePreserving_add_right (volume : Measure X) h).lintegral_comp_emb
        (measurableEmbedding_addRight h) (fun x ↦ ENNReal.ofReal (|f x| ^ 2))
    calc ∫⁻ x, ENNReal.ofReal (|f (x + h) - f x| ^ 2) ∂volume
        ≤ ∫⁻ x, (ENNReal.ofReal 2 * ENNReal.ofReal (|f (x + h)| ^ 2) +
            ENNReal.ofReal 2 * ENNReal.ofReal (|f x| ^ 2)) ∂volume := by
          refine lintegral_mono fun x ↦ ?_
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          nlinarith [sq_nonneg (f (x + h) + f x), sq_abs (f (x + h) - f x),
            sq_abs (f (x + h)), sq_abs (f x)]
      _ = ENNReal.ofReal 2 * ∫⁻ x, ENNReal.ofReal (|f (x + h)| ^ 2) ∂volume +
            ENNReal.ofReal 2 * ∫⁻ x, ENNReal.ofReal (|f x| ^ 2) ∂volume := by
          rw [lintegral_add_left, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact (((continuous_abs.measurable.comp
            (hf_meas.comp (measurable_id.add measurable_const))).pow_const 2
            ).ennreal_ofReal).const_mul _
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (‖W‖ ^ 2) +
            ENNReal.ofReal 2 * ENNReal.ofReal (‖W‖ ^ 2) := by
          rw [hshift]
          gcongr
      _ = ENNReal.ofReal (4 * ‖W‖ ^ 2) := by
          rw [← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  -- Split `h` into `{‖h‖ < 1}` and `{1 ≤ ‖h‖}`.
  have hs_meas : MeasurableSet {h : X | ‖h‖ < 1} :=
    measurableSet_lt continuous_norm.measurable measurable_const
  have hcompl : ({h : X | ‖h‖ < 1} : Set X)ᶜ = {h : X | 1 ≤ ‖h‖} := by
    ext h
    simp
  rw [← lintegral_add_compl _ hs_meas, hcompl]
  have hInear : ∫⁻ h in {h : X | ‖h‖ < 1},
      (∫⁻ x, ENNReal.ofReal (|f (x + h) - f x| ^ 2 / ‖h‖ ^ ((d : ℝ) + 2 * r)) ∂volume) ∂volume ≤
      ENNReal.ofReal (Cnear * ‖W‖ ^ 2) := by
    calc ∫⁻ h in {h : X | ‖h‖ < 1},
          (∫⁻ x, ENNReal.ofReal (|f (x + h) - f x| ^ 2 / ‖h‖ ^ ((d : ℝ) + 2 * r)) ∂volume) ∂volume
        ≤ ∫⁻ h in {h : X | ‖h‖ < 1},
            ENNReal.ofReal (‖W‖ ^ 2) * ENNReal.ofReal (‖h‖ ^ (2 - 2 * r) / ‖h‖ ^ d) ∂volume := by
          refine setLIntegral_mono' hs_meas fun h _ ↦ ?_
          by_cases hh0 : ‖h‖ = 0
          · have heq : h = 0 := norm_eq_zero.1 hh0
            simp [heq]
          · have hpos : 0 < ‖h‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hh0)
            have hden : 0 < ‖h‖ ^ ((d : ℝ) + 2 * r) := Real.rpow_pos_of_pos hpos _
            have hpull : ∫⁻ x, ENNReal.ofReal
                (|f (x + h) - f x| ^ 2 / ‖h‖ ^ ((d : ℝ) + 2 * r)) ∂volume =
                ENNReal.ofReal (1 / ‖h‖ ^ ((d : ℝ) + 2 * r)) *
                  ∫⁻ x, ENNReal.ofReal (|f (x + h) - f x| ^ 2) ∂volume := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine lintegral_congr fun x ↦ ?_
              rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_eq_div]
            rw [hpull]
            calc ENNReal.ofReal (1 / ‖h‖ ^ ((d : ℝ) + 2 * r)) *
                  ∫⁻ x, ENNReal.ofReal (|f (x + h) - f x| ^ 2) ∂volume
                ≤ ENNReal.ofReal (1 / ‖h‖ ^ ((d : ℝ) + 2 * r)) *
                    ENNReal.ofReal (‖h‖ ^ 2 * ‖W‖ ^ 2) := by
                  gcongr
                  exact hdiff_grad h
              _ = ENNReal.ofReal (‖W‖ ^ 2) * ENNReal.ofReal (‖h‖ ^ (2 - 2 * r) / ‖h‖ ^ d) := by
                  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (sq_nonneg _)]
                  congr 1
                  rw [Real.rpow_add hpos, Real.rpow_natCast, Real.rpow_sub hpos, Real.rpow_two]
                  have h1 : ‖h‖ ^ d ≠ 0 := by positivity
                  have h2 : ‖h‖ ^ (2 * r) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
                  field_simp [h1, h2]
      _ = ENNReal.ofReal (‖W‖ ^ 2) *
            ∫⁻ h in {h : X | ‖h‖ < 1}, ENNReal.ofReal (‖h‖ ^ (2 - 2 * r) / ‖h‖ ^ d) ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (‖W‖ ^ 2) * ENNReal.ofReal (Cnear * (1 : ℝ) ^ (2 - 2 * r)) := by
          gcongr
          exact lintegral_norm_rpow_div_finrank_near_le (V := X) hβ zero_lt_one
      _ = ENNReal.ofReal (Cnear * ‖W‖ ^ 2) := by
          rw [Real.one_rpow, mul_one, ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
  have hItail : ∫⁻ h in {h : X | 1 ≤ ‖h‖},
      (∫⁻ x, ENNReal.ofReal (|f (x + h) - f x| ^ 2 / ‖h‖ ^ ((d : ℝ) + 2 * r)) ∂volume) ∂volume ≤
      ENNReal.ofReal (4 * Ctail * ‖W‖ ^ 2) := by
    calc ∫⁻ h in {h : X | 1 ≤ ‖h‖},
          (∫⁻ x, ENNReal.ofReal (|f (x + h) - f x| ^ 2 / ‖h‖ ^ ((d : ℝ) + 2 * r)) ∂volume) ∂volume
        ≤ ∫⁻ h in {h : X | 1 ≤ ‖h‖},
            ENNReal.ofReal (4 * ‖W‖ ^ 2) *
              ENNReal.ofReal (1 / ‖h‖ ^ ((d : ℝ) + 2 * r)) ∂volume := by
          refine setLIntegral_mono' (measurableSet_le measurable_const continuous_norm.measurable)
            fun h hh ↦ ?_
          have hpos : 0 < ‖h‖ := lt_of_lt_of_le zero_lt_one hh
          have hpull : ∫⁻ x, ENNReal.ofReal
              (|f (x + h) - f x| ^ 2 / ‖h‖ ^ ((d : ℝ) + 2 * r)) ∂volume =
              ENNReal.ofReal (1 / ‖h‖ ^ ((d : ℝ) + 2 * r)) *
                ∫⁻ x, ENNReal.ofReal (|f (x + h) - f x| ^ 2) ∂volume := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_congr fun x ↦ ?_
            rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_eq_div]
          rw [hpull, mul_comm (ENNReal.ofReal (4 * ‖W‖ ^ 2))]
          gcongr
          exact hdiff_L2 h
      _ = ENNReal.ofReal (4 * ‖W‖ ^ 2) *
            ∫⁻ h in {h : X | 1 ≤ ‖h‖},
              ENNReal.ofReal (1 / ‖h‖ ^ ((d : ℝ) + 2 * r)) ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (4 * ‖W‖ ^ 2) * ENNReal.ofReal (Ctail * (1 : ℝ) ^ (-(2 * r))) := by
          gcongr
          exact lintegral_inv_norm_rpow_tail_le (V := X) hα zero_lt_one
      _ = ENNReal.ofReal (4 * Ctail * ‖W‖ ^ 2) := by
          rw [Real.one_rpow, mul_one, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  calc _ ≤ ENNReal.ofReal (Cnear * ‖W‖ ^ 2) + ENNReal.ofReal (4 * Ctail * ‖W‖ ^ 2) :=
        add_le_add hInear hItail
    _ = ENNReal.ofReal ((Cnear + 4 * Ctail) * ‖W‖ ^ 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end WholeSpaceEmbedding

/-! ### Stage 3: Epigraph coordinate change and `d`-dimensional fractional Hardy inequality -/

section EpigraphHardy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Changing variables on `normalEpigraph φ` to `(s, x) ∈ (0, ∞) × E` via `(φ x + s, x)`. -/
theorem lintegral_normalEpigraph_eq_lintegral_Ioi (φ : C(E, ℝ))
    {g : WithLp 2 (ℝ × E) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p in (normalEpigraph φ : Set (WithLp 2 (ℝ × E))), g p ∂volume =
      ∫⁻ s in Ioi (0 : ℝ), (∫⁻ x : E, g (WithLp.toLp 2 (φ x + s, x)) ∂volume) ∂volume := by
  let Ψ : ℝ × E ≃ₜ WithLp 2 (ℝ × E) :=
    (WithLp.homeomorphProd 2 ℝ E).symm.trans (graphFlattening φ φ.continuous).symm
  have hΨ_apply : ∀ z : ℝ × E, Ψ z = WithLp.toLp 2 (φ z.2 + z.1, z.2) := fun z ↦ by
    refine (WithLp.ext_iff 2).2 ?_
    simp [Ψ, WithLp.homeomorphProd, add_comm]
  have hΨ_mp : MeasurePreserving Ψ ((volume : Measure ℝ).prod (volume : Measure E))
      (volume : Measure (WithLp 2 (ℝ × E))) :=
    (measurePreserving_graphFlattening_symm φ φ.continuous).comp
      (WithLp.volume_preserving_toLp ℝ E)
  have hpre : Ψ ⁻¹' (normalEpigraph φ : Set (WithLp 2 (ℝ × E))) = Ioi (0 : ℝ) ×ˢ univ := by
    ext ⟨s, x⟩
    simp [hΨ_apply, mem_normalEpigraph]
  rw [← hΨ_mp.setLIntegral_comp_preimage_emb Ψ.measurableEmbedding g _, hpre,
    ← Measure.restrict_prod_eq_prod_univ,
    lintegral_prod (fun a ↦ g (Ψ a)) (hg.comp Ψ.continuous.measurable).aemeasurable]
  refine lintegral_congr fun s ↦ lintegral_congr fun x ↦ ?_
  rw [hΨ_apply]

/-- Elementary integral of `s ^ (-1 - 2 r)` over `(a, b)` for `0 < a < b` and `0 < r`. -/
private theorem lintegral_rpow_neg_one_sub_two_mul {r a b : ℝ} (hr : 0 < r)
    (ha : 0 < a) (hab : a < b) :
    ∫⁻ s in Ioo a b, ENNReal.ofReal (s ^ (-1 - 2 * r)) ∂volume =
      ENNReal.ofReal ((a ^ (-2 * r) - b ^ (-2 * r)) / (2 * r)) := by
  have hIoo : ∫⁻ s in Ioo a b, ENNReal.ofReal (s ^ (-1 - 2 * r)) ∂volume =
      ∫⁻ s in Ioc a b, ENNReal.ofReal (s ^ (-1 - 2 * r)) ∂volume := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [hIoo]
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ (-1 - 2 * r)) (Icc a b) :=
    continuousOn_id.rpow_const fun s hs ↦ Or.inl (lt_of_lt_of_le ha hs.1).ne'
  have hint : IntegrableOn (fun s : ℝ ↦ s ^ (-1 - 2 * r)) (Ioc a b) volume :=
    (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hnn : ∀ s ∈ Ioc a b, 0 ≤ s ^ (-1 - 2 * r) := fun s hs ↦
    Real.rpow_nonneg (lt_of_lt_of_le ha hs.1.le).le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hnn)),
    ← intervalIntegral.integral_of_le hab.le]
  have hne : (-1 - 2 * r : ℝ) ≠ -1 := by linarith
  have h0 : (0 : ℝ) ∉ uIcc a b := by
    rw [uIcc_of_le hab.le]
    intro h0
    linarith [h0.1]
  rw [integral_rpow (Or.inr ⟨hne, h0⟩)]
  congr 1
  have hexp : (-1 - 2 * r : ℝ) + 1 = -2 * r := by ring
  rw [hexp]
  field_simp [hr.ne']
  ring

/-- Pointwise averaging inequality over `(lam * s, 2 * lam * s) × ball x s`. -/
private theorem epigraph_hardy_pointwise_avg {Y : Type*} [NormedAddCommGroup Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {lam r s : ℝ} (hlam_pos : 0 < lam) (hs_pos : 0 < s)
    {G : ℝ → E → Y} (hG_meas : Measurable (Function.uncurry G)) (x : E) :
    ENNReal.ofReal (s ^ (-2 * r) * ‖G s x‖ ^ 2) ≤
      ENNReal.ofReal (2 / (lam * (volume (Metric.ball (0 : E) 1)).toReal) *
          s ^ (-(Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) - 2 * r)) *
        (∫⁻ t in Ioo (lam * s) (2 * lam * s),
          (∫⁻ y in Metric.ball x s, ENNReal.ofReal (‖G t y‖ ^ 2) ∂volume) ∂volume) +
      ENNReal.ofReal (2 / (lam * (volume (Metric.ball (0 : E) 1)).toReal) *
          s ^ (-(Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) - 2 * r)) *
        (∫⁻ t in Ioo (lam * s) (2 * lam * s),
          (∫⁻ y in Metric.ball x s, ENNReal.ofReal (‖G s x - G t y‖ ^ 2) ∂volume) ∂volume) := by
  set n : ℕ := Module.finrank ℝ E
  set d : ℕ := Module.finrank ℝ (WithLp 2 (ℝ × E))
  have hd_eq : d = n + 1 := finrank_withLp_prod_real E
  set v₀ : ℝ := (volume (Metric.ball (0 : E) 1)).toReal
  have hv₀_pos : 0 < v₀ :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne
  have hv₀_eq : volume (Metric.ball (0 : E) 1) = ENNReal.ofReal v₀ :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  have hvol_t : volume (Ioo (lam * s) (2 * lam * s)) = ENNReal.ofReal (lam * s) := by
    rw [Real.volume_Ioo]
    congr 1
    ring
  have hvol_y : volume (Metric.ball x s) = ENNReal.ofReal (v₀ * s ^ n) := by
    rw [Measure.addHaar_ball_of_pos volume x hs_pos, hv₀_eq,
      ← ENNReal.ofReal_mul (by positivity), mul_comm]
  have hprod_vol : ENNReal.ofReal (lam * v₀ * s ^ d) =
      volume (Ioo (lam * s) (2 * lam * s)) * volume (Metric.ball x s) := by
    rw [hvol_t, hvol_y, ← ENNReal.ofReal_mul (by positivity), hd_eq, pow_succ]
    congr 1
    ring
  have havg : ENNReal.ofReal (lam * v₀ * s ^ d) * ENNReal.ofReal (‖G s x‖ ^ 2) ≤
      ENNReal.ofReal 2 * (∫⁻ t in Ioo (lam * s) (2 * lam * s),
        (∫⁻ y in Metric.ball x s, ENNReal.ofReal (‖G t y‖ ^ 2) ∂volume) ∂volume) +
      ENNReal.ofReal 2 * (∫⁻ t in Ioo (lam * s) (2 * lam * s),
        (∫⁻ y in Metric.ball x s, ENNReal.ofReal (‖G s x - G t y‖ ^ 2) ∂volume) ∂volume) := by
    have hconst : ENNReal.ofReal (lam * v₀ * s ^ d) * ENNReal.ofReal (‖G s x‖ ^ 2) =
        ∫⁻ _ in Ioo (lam * s) (2 * lam * s),
          (∫⁻ _ in Metric.ball x s, ENNReal.ofReal (‖G s x‖ ^ 2) ∂volume) ∂volume := by
      simp_rw [setLIntegral_const, hprod_vol]
      ring
    rw [hconst, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left]
    · refine setLIntegral_mono' measurableSet_Ioo fun t _ ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left]
      · refine setLIntegral_mono' measurableSet_ball fun y _ ↦ ?_
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have htri : ‖G s x‖ ≤ ‖G t y‖ + ‖G s x - G t y‖ := by
          calc ‖G s x‖ = ‖G t y + (G s x - G t y)‖ := by abel_nf
            _ ≤ ‖G t y‖ + ‖G s x - G t y‖ := norm_add_le _ _
        nlinarith [sq_nonneg (‖G t y‖ - ‖G s x - G t y‖),
          pow_le_pow_left₀ (norm_nonneg _) htri 2]
      · exact ((hG_meas.comp (measurable_const.prodMk measurable_id)).norm.pow_const
          2).ennreal_ofReal.const_mul _
    · exact ((hG_meas.norm.pow_const 2).ennreal_ofReal.lintegral_prod_right').const_mul _
  have hscale_pos : 0 < (lam * v₀ * s ^ d)⁻¹ * s ^ (-2 * r) := by positivity
  have hmult := mul_le_mul_right havg (ENNReal.ofReal ((lam * v₀ * s ^ d)⁻¹ * s ^ (-2 * r)))
  rw [← mul_assoc (ENNReal.ofReal _), ← ENNReal.ofReal_mul hscale_pos.le, mul_add] at hmult
  rw [← mul_assoc (ENNReal.ofReal _) (ENNReal.ofReal 2),
    ← mul_assoc (ENNReal.ofReal _) (ENNReal.ofReal 2),
    ← ENNReal.ofReal_mul hscale_pos.le] at hmult
  have hleft : ((lam * v₀ * s ^ d)⁻¹ * s ^ (-2 * r)) * (lam * v₀ * s ^ d) = s ^ (-2 * r) := by
    have hne : lam * v₀ * s ^ d ≠ 0 := by positivity
    field_simp [hne]
  have hright : ((lam * v₀ * s ^ d)⁻¹ * s ^ (-2 * r)) * 2 =
      2 / (lam * v₀) * s ^ (-(d : ℝ) - 2 * r) := by
    rw [sub_eq_add_neg, Real.rpow_add hs_pos, Real.rpow_neg hs_pos.le, Real.rpow_natCast]
    have h1 : lam * v₀ ≠ 0 := by positivity
    have h2 : s ^ d ≠ 0 := by positivity
    field_simp [h1, h2]
  rw [hleft, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs_pos.le _), hright] at hmult
  exact hmult

/-- First averaged term bound for the truncated epigraph fractional Hardy inequality. -/
private theorem epigraph_hardy_term1_le {Y : Type*} [NormedAddCommGroup Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {lam r η R : ℝ} (hlam_gt1 : 1 < lam) (hr0 : 0 < r) (hη : 0 < η) (hηR : η < R)
    (hlam_coeff : ((2 : ℝ) ^ (2 * r) - 1) / r * lam ^ (2 * r - 1) ≤ 1 / 2)
    {G : ℝ → E → Y} (hG_meas : Measurable (Function.uncurry G)) :
    ∫⁻ s in Ioo η R,
      ENNReal.ofReal (2 / (lam * (volume (Metric.ball (0 : E) 1)).toReal) *
          s ^ (-(Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) - 2 * r)) *
        (∫⁻ x : E, (∫⁻ t in Ioo (lam * s) (2 * lam * s),
          (∫⁻ y in Metric.ball x s,
            ENNReal.ofReal (‖G t y‖ ^ 2) ∂volume) ∂volume) ∂volume) ∂volume ≤
    ENNReal.ofReal (1 / 2) *
      (∫⁻ s in Ioo η R, (∫⁻ x : E, ENNReal.ofReal (s ^ (-2 * r) * ‖G s x‖ ^ 2) ∂volume) ∂volume) +
    ENNReal.ofReal (1 / 2 * R ^ (-2 * r)) *
      (∫⁻ t in Ioi (0 : ℝ), (∫⁻ y : E, ENNReal.ofReal (‖G t y‖ ^ 2) ∂volume) ∂volume) := by
  set n : ℕ := Module.finrank ℝ E
  set d : ℕ := Module.finrank ℝ (WithLp 2 (ℝ × E))
  have hd_eq : d = n + 1 := finrank_withLp_prod_real E
  set v₀ : ℝ := (volume (Metric.ball (0 : E) 1)).toReal
  have hv₀_pos : 0 < v₀ :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne
  have hv₀_eq : volume (Metric.ball (0 : E) 1) = ENNReal.ofReal v₀ :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  have hlam_pos : 0 < lam := by linarith
  have hR : 0 < R := lt_trans hη hηR
  have hswap_xy : ∀ s : ℝ, 0 < s →
      ENNReal.ofReal (2 / (lam * v₀) * s ^ (-(d : ℝ) - 2 * r)) *
        (∫⁻ x : E, (∫⁻ t in Ioo (lam * s) (2 * lam * s),
          (∫⁻ y in Metric.ball x s, ENNReal.ofReal (‖G t y‖ ^ 2) ∂volume) ∂volume) ∂volume) =
      ENNReal.ofReal (2 / lam * s ^ (-1 - 2 * r)) *
        (∫⁻ t in Ioo (lam * s) (2 * lam * s),
          (∫⁻ y : E, ENNReal.ofReal (‖G t y‖ ^ 2) ∂volume) ∂volume) := by
    intro s hs_pos
    have hstep1 : ∫⁻ x : E, (∫⁻ t in Ioo (lam * s) (2 * lam * s),
          (∫⁻ y in Metric.ball x s, ENNReal.ofReal (‖G t y‖ ^ 2) ∂volume) ∂volume) ∂volume =
        ENNReal.ofReal (v₀ * s ^ n) *
          ∫⁻ t in Ioo (lam * s) (2 * lam * s),
            (∫⁻ y : E, ENNReal.ofReal (‖G t y‖ ^ 2) ∂volume) ∂volume := by
      have hrew_x : ∀ x : E, ∫⁻ t in Ioo (lam * s) (2 * lam * s),
            (∫⁻ y in Metric.ball x s, ENNReal.ofReal (‖G t y‖ ^ 2) ∂volume) ∂volume =
          ∫⁻ t in Ioo (lam * s) (2 * lam * s),
            (∫⁻ y : E, (if dist y x < s
              then ENNReal.ofReal (‖G t y‖ ^ 2) else 0) ∂volume) ∂volume := by
        intro x
        refine lintegral_congr fun t ↦ ?_
        rw [← lintegral_indicator measurableSet_ball]
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : y ∈ Metric.ball x s
        · simp only [Metric.mem_ball.1 hy, ↓reduceIte, indicator_of_mem hy]
        · simp only [Metric.mem_ball.not.1 hy, ↓reduceIte, indicator_of_notMem hy]
      simp_rw [hrew_x]
      have hm1 : Measurable fun q : (E × ℝ) × E ↦
          if dist q.2 q.1.1 < s then ENNReal.ofReal (‖G q.1.2 q.2‖ ^ 2) else 0 := by
        refine Measurable.ite (measurableSet_lt
          (measurable_snd.dist (measurable_fst.comp measurable_fst)) measurable_const) ?_
          measurable_const
        exact ((hG_meas.comp ((measurable_snd.comp measurable_fst).prodMk
          measurable_snd)).norm.pow_const 2).ennreal_ofReal
      rw [lintegral_lintegral_swap hm1.lintegral_prod_right'.aemeasurable,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun t ↦ ?_
      have hm2 : Measurable fun p : E × E ↦
          if dist p.2 p.1 < s then ENNReal.ofReal (‖G t p.2‖ ^ 2) else 0 :=
        Measurable.ite (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)
          ((hG_meas.comp (measurable_const.prodMk measurable_snd)).norm.pow_const 2).ennreal_ofReal
          measurable_const
      rw [lintegral_lintegral_swap hm2.aemeasurable,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun y ↦ ?_
      have hball_eq : ∫⁻ x : E, (if dist y x < s then ENNReal.ofReal (‖G t y‖ ^ 2) else 0) ∂volume =
          ∫⁻ _ in Metric.ball y s, ENNReal.ofReal (‖G t y‖ ^ 2) ∂volume := by
        rw [← lintegral_indicator measurableSet_ball]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ Metric.ball y s
        · have hlt : dist y x < s := by rw [dist_comm]; exact Metric.mem_ball.1 hx
          simp only [hlt, ↓reduceIte, indicator_of_mem hx]
        · have hnlt : ¬ dist y x < s := by rw [dist_comm]; exact Metric.mem_ball.not.1 hx
          simp only [hnlt, ↓reduceIte, indicator_of_notMem hx]
      rw [hball_eq, setLIntegral_const, Measure.addHaar_ball_of_pos volume y hs_pos, hv₀_eq,
        ← ENNReal.ofReal_mul (by positivity), mul_comm (ENNReal.ofReal (‖G t y‖ ^ 2)),
        mul_comm v₀]
    rw [hstep1, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    have hpow_d : s ^ (-(d : ℝ) - 2 * r) * s ^ n = s ^ (-1 - 2 * r) := by
      rw [← Real.rpow_natCast s n, ← Real.rpow_add hs_pos]
      congr 1
      rw [hd_eq]
      push_cast
      ring
    calc (2 / (lam * v₀) * s ^ (-(d : ℝ) - 2 * r)) * (v₀ * s ^ n)
        = 2 / lam * (v₀ / v₀) * (s ^ (-(d : ℝ) - 2 * r) * s ^ n) := by ring
      _ = 2 / lam * s ^ (-1 - 2 * r) := by rw [div_self hv₀_pos.ne', mul_one, hpow_d]
  let H : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ y : E, ENNReal.ofReal (‖G t y‖ ^ 2) ∂volume
  have hH_meas : Measurable H := (hG_meas.norm.pow_const 2).ennreal_ofReal.lintegral_prod_right'
  have hT1_eq : ∫⁻ s in Ioo η R,
        ENNReal.ofReal (2 / (lam * v₀) * s ^ (-(d : ℝ) - 2 * r)) *
          (∫⁻ x : E, (∫⁻ t in Ioo (lam * s) (2 * lam * s),
            (∫⁻ y in Metric.ball x s,
              ENNReal.ofReal (‖G t y‖ ^ 2) ∂volume) ∂volume) ∂volume) ∂volume =
      ∫⁻ s in Ioo η R, (∫⁻ t in Ioi (0 : ℝ),
        (if lam * s < t ∧ t < 2 * lam * s
          then ENNReal.ofReal (2 / lam * s ^ (-1 - 2 * r)) * H t else 0) ∂volume) ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [hswap_xy s (lt_trans hη hs.1), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator measurableSet_Ioo]
    have hsub : Ioo (lam * s) (2 * lam * s) ⊆ Ioi (0 : ℝ) := fun t ht ↦
      lt_trans (mul_pos hlam_pos (lt_trans hη hs.1)) ht.1
    rw [← setLIntegral_eq_of_support_subset (fun t ht ↦ hsub (support_indicator_subset ht))]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    by_cases ht : t ∈ Ioo (lam * s) (2 * lam * s)
    · simp only [ht.1, ht.2, and_self, ↓reduceIte, indicator_of_mem ht]
      rfl
    · have hnot : ¬ (lam * s < t ∧ t < 2 * lam * s) := ht
      simp only [hnot, ↓reduceIte, indicator_of_notMem ht]
  rw [hT1_eq]
  have hm_st : Measurable fun p : ℝ × ℝ ↦
      if lam * p.1 < p.2 ∧ p.2 < 2 * lam * p.1
        then ENNReal.ofReal (2 / lam * p.1 ^ (-1 - 2 * r)) * H p.2 else 0 := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (measurableSet_lt (measurable_fst.const_mul lam) measurable_snd).inter
        (measurableSet_lt measurable_snd (measurable_fst.const_mul (2 * lam)))
    · exact ((((measurable_fst.pow_const _).const_mul _).ennreal_ofReal).mul
        (hH_meas.comp measurable_snd))
  rw [lintegral_lintegral_swap hm_st.aemeasurable]
  have hinner_t : ∀ t ∈ Ioi (0 : ℝ),
      ∫⁻ s in Ioo η R,
        (if lam * s < t ∧ t < 2 * lam * s
          then ENNReal.ofReal (2 / lam * s ^ (-1 - 2 * r)) * H t else 0) ∂volume ≤
      (Ioo η R).indicator (fun t ↦ ENNReal.ofReal (1 / 2) * ENNReal.ofReal (t ^ (-2 * r)) * H t) t +
        ENNReal.ofReal (1 / 2 * R ^ (-2 * r)) * H t := by
    intro t ht
    have ht_pos : 0 < t := ht
    by_cases hη_lt : t ≤ lam * η
    · have hzero_s : ∫⁻ s in Ioo η R,
          (if lam * s < t ∧ t < 2 * lam * s
            then ENNReal.ofReal (2 / lam * s ^ (-1 - 2 * r)) * H t else 0) ∂volume = 0 := by
        refine (setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_).trans lintegral_zero
        have hnot : ¬ (lam * s < t ∧ t < 2 * lam * s) := by
          rintro ⟨h1, -⟩
          nlinarith [hs.1]
        simp only [hnot, ↓reduceIte]
      rw [hzero_s]
      exact zero_le
    · push Not at hη_lt
      have hgt_η : η < t := by nlinarith
      have hsub_s : ∫⁻ s in Ioo η R,
          (if lam * s < t ∧ t < 2 * lam * s
            then ENNReal.ofReal (2 / lam * s ^ (-1 - 2 * r)) * H t else 0) ∂volume ≤
          ENNReal.ofReal (2 / lam) *
            (∫⁻ s in Ioo (t / (2 * lam)) (t / lam),
              ENNReal.ofReal (s ^ (-1 - 2 * r)) ∂volume) * H t := by
        have hle1 : ∫⁻ s in Ioo η R,
            (if lam * s < t ∧ t < 2 * lam * s
              then ENNReal.ofReal (2 / lam * s ^ (-1 - 2 * r)) * H t else 0) ∂volume ≤
            ∫⁻ s in Ioo (t / (2 * lam)) (t / lam),
              ENNReal.ofReal (2 / lam * s ^ (-1 - 2 * r)) * H t ∂volume := by
          rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
          refine lintegral_mono fun s ↦ ?_
          by_cases hs : s ∈ Ioo η R
          · rw [indicator_of_mem hs]
            by_cases hcond : lam * s < t ∧ t < 2 * lam * s
            · have hs_mem : s ∈ Ioo (t / (2 * lam)) (t / lam) :=
                ⟨(div_lt_iff₀ (by positivity)).2 (by linarith [hcond.2]),
                  (lt_div_iff₀ hlam_pos).2 (by linarith [hcond.1])⟩
              simp only [hcond.1, hcond.2, and_self, ↓reduceIte, indicator_of_mem hs_mem, le_refl]
            · simp only [hcond, ↓reduceIte]
              exact zero_le
          · rw [indicator_of_notMem hs]
            exact zero_le
        refine hle1.trans_eq ?_
        have hm_s : Measurable fun s : ℝ ↦ ENNReal.ofReal (2 / lam * s ^ (-1 - 2 * r)) :=
          ((measurable_id.pow_const (-1 - 2 * r)).const_mul (2 / lam)).ennreal_ofReal
        rw [lintegral_mul_const (H t) hm_s, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
      have ha_pos : 0 < t / (2 * lam) := by positivity
      have hab : t / (2 * lam) < t / lam := by
        rw [div_lt_div_iff₀ (by positivity) hlam_pos]
        nlinarith
      have hneg2r : -(-2 * r) = 2 * r := by ring
      have heval : ENNReal.ofReal (2 / lam) *
          (∫⁻ s in Ioo (t / (2 * lam)) (t / lam),
            ENNReal.ofReal (s ^ (-1 - 2 * r)) ∂volume) ≤
          ENNReal.ofReal (1 / 2 * t ^ (-2 * r)) := by
        rw [lintegral_rpow_neg_one_sub_two_mul hr0 ha_pos hab,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpow1 : (t / (2 * lam)) ^ (-2 * r) =
            (2 : ℝ) ^ (2 * r) * lam ^ (2 * r) * t ^ (-2 * r) := by
          rw [Real.div_rpow ht_pos.le (by positivity),
            Real.mul_rpow (by norm_num) hlam_pos.le,
            div_eq_mul_inv, mul_inv,
            ← Real.rpow_neg (by norm_num), ← Real.rpow_neg hlam_pos.le, hneg2r]
          ring
        have hpow2 : (t / lam) ^ (-2 * r) = lam ^ (2 * r) * t ^ (-2 * r) := by
          rw [Real.div_rpow ht_pos.le hlam_pos.le, div_eq_mul_inv,
            ← Real.rpow_neg hlam_pos.le, hneg2r]
          ring
        have hsimp : 2 / lam * (((t / (2 * lam)) ^ (-2 * r) - (t / lam) ^ (-2 * r)) / (2 * r)) =
            (((2 : ℝ) ^ (2 * r) - 1) / r * lam ^ (2 * r - 1)) * t ^ (-2 * r) := by
          rw [hpow1, hpow2]
          have hlam_pow : lam ^ (2 * r) / lam = lam ^ (2 * r - 1) := by
            rw [sub_eq_add_neg, Real.rpow_add hlam_pos, Real.rpow_neg_one, div_eq_mul_inv]
          calc 2 / lam * (((2 : ℝ) ^ (2 * r) * lam ^ (2 * r) * t ^ (-2 * r) -
                lam ^ (2 * r) * t ^ (-2 * r)) / (2 * r))
              = ((2 : ℝ) ^ (2 * r) - 1) / r * (lam ^ (2 * r) / lam) * t ^ (-2 * r) := by
                field_simp [hr0.ne', hlam_pos.ne']
            _ = ((2 : ℝ) ^ (2 * r) - 1) / r * lam ^ (2 * r - 1) * t ^ (-2 * r) := by
                rw [hlam_pow]
        rw [hsimp]
        exact mul_le_mul_of_nonneg_right hlam_coeff (Real.rpow_nonneg ht_pos.le _)
      have hbound_t : ∫⁻ s in Ioo η R,
          (if lam * s < t ∧ t < 2 * lam * s
            then ENNReal.ofReal (2 / lam * s ^ (-1 - 2 * r)) * H t else 0) ∂volume ≤
          ENNReal.ofReal (1 / 2 * t ^ (-2 * r)) * H t :=
        hsub_s.trans (mul_le_mul_left heval _)
      by_cases htR : t < R
      · rw [indicator_of_mem (⟨hgt_η, htR⟩ : t ∈ Ioo η R)]
        rw [ENNReal.ofReal_mul (by norm_num)] at hbound_t
        exact hbound_t.trans le_self_add
      · push Not at htR
        refine (hbound_t.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)).trans le_add_self
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hR htR (by linarith)) (by norm_num)
  calc ∫⁻ t in Ioi (0 : ℝ),
        (∫⁻ s in Ioo η R,
          (if lam * s < t ∧ t < 2 * lam * s
            then ENNReal.ofReal (2 / lam * s ^ (-1 - 2 * r)) * H t else 0) ∂volume) ∂volume
      ≤ ∫⁻ t in Ioi (0 : ℝ),
          ((Ioo η R).indicator
              (fun t ↦ ENNReal.ofReal (1 / 2) * ENNReal.ofReal (t ^ (-2 * r)) * H t) t +
            ENNReal.ofReal (1 / 2 * R ^ (-2 * r)) * H t) ∂volume :=
        setLIntegral_mono' measurableSet_Ioi hinner_t
    _ = (∫⁻ t in Ioi (0 : ℝ), (Ioo η R).indicator
          (fun t ↦ ENNReal.ofReal (1 / 2) * ENNReal.ofReal (t ^ (-2 * r)) * H t) t ∂volume) +
        (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (1 / 2 * R ^ (-2 * r)) * H t ∂volume) := by
        rw [lintegral_add_left]
        exact (((measurable_id.pow_const _).ennreal_ofReal.const_mul _).mul
          hH_meas).indicator measurableSet_Ioo
    _ = ENNReal.ofReal (1 / 2) *
          (∫⁻ s in Ioo η R,
            (∫⁻ x : E, ENNReal.ofReal (s ^ (-2 * r) * ‖G s x‖ ^ 2) ∂volume) ∂volume) +
        ENNReal.ofReal (1 / 2 * R ^ (-2 * r)) * ∫⁻ t in Ioi (0 : ℝ), H t ∂volume := by
        congr 1
        · have hsub_Ioi : Ioo η R ⊆ Ioi (0 : ℝ) := fun t ht ↦ lt_trans hη ht.1
          rw [setLIntegral_indicator measurableSet_Ioo, inter_eq_left.2 hsub_Ioi]
          simp_rw [mul_assoc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun y ↦ ?_
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (lt_trans hη ht.1).le _)]
        · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Double epigraph change of variables for a measurable kernel on `normalEpigraph φ`. -/
private theorem lintegral_normalEpigraph_double_eq (φ : C(E, ℝ))
    {K : WithLp 2 (ℝ × E) × WithLp 2 (ℝ × E) → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ p in (normalEpigraph φ : Set (WithLp 2 (ℝ × E))),
        (∫⁻ q in (normalEpigraph φ : Set (WithLp 2 (ℝ × E))), K (p, q) ∂volume) ∂volume =
      ∫⁻ s in Ioi (0 : ℝ), (∫⁻ x : E,
        (∫⁻ t in Ioi (0 : ℝ), (∫⁻ y : E,
          K (WithLp.toLp 2 (φ x + s, x), WithLp.toLp 2 (φ y + t, y))
          ∂volume) ∂volume) ∂volume) ∂volume := by
  have hm_outer : Measurable fun p : WithLp 2 (ℝ × E) ↦
      ∫⁻ q in (normalEpigraph φ : Set (WithLp 2 (ℝ × E))), K (p, q) ∂volume :=
    hK.lintegral_prod_right'
  rw [lintegral_normalEpigraph_eq_lintegral_Ioi φ hm_outer]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ lintegral_congr fun x ↦ ?_
  exact lintegral_normalEpigraph_eq_lintegral_Ioi φ
    (hK.comp (measurable_const.prodMk measurable_id))

/-- Second averaged term bound (comparing with the epigraph Slobodeckij seminorm). -/
private theorem epigraph_hardy_term2_le {Y : Type*} [NormedAddCommGroup Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {φ : C(E, ℝ)} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    {lam r η R : ℝ} (hlam_gt1 : 1 < lam) (hr0 : 0 < r) (hη : 0 < η)
    {F : WithLp 2 (ℝ × E) → Y} (hF : Measurable F) :
    ∫⁻ s in Ioo η R,
      ENNReal.ofReal (2 / (lam * (volume (Metric.ball (0 : E) 1)).toReal) *
          s ^ (-(Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) - 2 * r)) *
        (∫⁻ x : E, (∫⁻ t in Ioo (lam * s) (2 * lam * s),
          (∫⁻ y in Metric.ball x s,
            ENNReal.ofReal (‖F (WithLp.toLp 2 (φ x + s, x)) -
              F (WithLp.toLp 2 (φ y + t, y))‖ ^ 2) ∂volume) ∂volume) ∂volume) ∂volume ≤
    ENNReal.ofReal (2 * ((K : ℝ) + 2 * lam + 1) ^
          ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + 2 * r) /
          (lam * (volume (Metric.ball (0 : E) 1)).toReal)) *
      ∫⁻ p in (normalEpigraph φ : Set (WithLp 2 (ℝ × E))),
        (∫⁻ q in (normalEpigraph φ : Set (WithLp 2 (ℝ × E))),
          ENNReal.ofReal (‖F p - F q‖ ^ 2 /
            ‖p - q‖ ^ ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + 2 * r)) ∂volume) ∂volume := by
  set d : ℕ := Module.finrank ℝ (WithLp 2 (ℝ × E))
  set v₀ : ℝ := (volume (Metric.ball (0 : E) 1)).toReal
  have hv₀_pos : 0 < v₀ :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne
  have hlam_pos : 0 < lam := by linarith
  set M : ℝ := (K : ℝ) + 2 * lam + 1
  have hM_pos : 0 < M := by positivity
  set C2h : ℝ := 2 * M ^ ((d : ℝ) + 2 * r) / (lam * v₀)
  let G : ℝ → E → Y := fun s x ↦ F (WithLp.toLp 2 (φ x + s, x))
  have hpt2 : ∀ s ∈ Ioo η R, ∀ x : E,
      ENNReal.ofReal (2 / (lam * v₀) * s ^ (-(d : ℝ) - 2 * r)) *
        (∫⁻ t in Ioo (lam * s) (2 * lam * s),
          (∫⁻ y in Metric.ball x s, ENNReal.ofReal (‖G s x - G t y‖ ^ 2) ∂volume) ∂volume) ≤
      ENNReal.ofReal C2h *
        (∫⁻ t in Ioi (0 : ℝ),
          (∫⁻ y : E, ENNReal.ofReal (‖G s x - G t y‖ ^ 2 /
            ‖WithLp.toLp 2 (φ x + s, x) - WithLp.toLp 2 (φ y + t, y)‖ ^ ((d : ℝ) + 2 * r))
            ∂volume) ∂volume) := by
    intro s hs x
    have hs_pos : 0 < s := lt_trans hη hs.1
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_).trans
      (lintegral_mono_set fun t ht ↦ lt_trans (mul_pos hlam_pos hs_pos) ht.1)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono' measurableSet_ball fun y hy ↦ ?_).trans
      (setLIntegral_le_lintegral _ _)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set p : WithLp 2 (ℝ × E) := WithLp.toLp 2 (φ x + s, x)
    set q : WithLp 2 (ℝ × E) := WithLp.toLp 2 (φ y + t, y)
    have hpq_ne : p ≠ q := by
      intro h
      have hxy : x = y := congrArg WithLp.snd h
      have hfst : φ x + s = φ y + t := congrArg WithLp.fst h
      rw [hxy] at hfst
      nlinarith [ht.1]
    have hpq_pos : 0 < ‖p - q‖ := norm_pos_iff.2 (sub_ne_zero.2 hpq_ne)
    have hxy_lt : ‖x - y‖ < s := by
      simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
    have hφ_le : |φ x - φ y| ≤ (K : ℝ) * s := by
      calc |φ x - φ y| = dist (φ x) (φ y) := (Real.dist_eq _ _).symm
        _ ≤ (K : ℝ) * dist x y := hφ.dist_le_mul x y
        _ = (K : ℝ) * ‖x - y‖ := by rw [dist_eq_norm]
        _ ≤ (K : ℝ) * s := mul_le_mul_of_nonneg_left hxy_lt.le K.coe_nonneg
    have hpq_le : ‖p - q‖ ≤ M * s := by
      have h1 : ‖p - q‖ ≤ ‖(p - q).fst‖ + ‖(p - q).snd‖ :=
        withLp_norm_le_norm_fst_add_norm_snd (p - q)
      have hfst : ‖(p - q).fst‖ ≤ ((K : ℝ) + 2 * lam) * s := by
        have heq : (p - q).fst = (φ x - φ y) + (s - t) := by simp [p, q]; ring
        rw [heq, Real.norm_eq_abs]
        have hst : |s - t| ≤ 2 * lam * s := by
          rw [abs_of_neg (by nlinarith [ht.1])]
          nlinarith [ht.2]
        calc |(φ x - φ y) + (s - t)| ≤ |φ x - φ y| + |s - t| := abs_add_le _ _
          _ ≤ (K : ℝ) * s + 2 * lam * s := add_le_add hφ_le hst
          _ = ((K : ℝ) + 2 * lam) * s := by ring
      have hsnd : ‖(p - q).snd‖ ≤ s := by
        simpa [p, q] using hxy_lt.le
      calc ‖p - q‖ ≤ ((K : ℝ) + 2 * lam) * s + s := h1.trans (add_le_add hfst hsnd)
        _ = M * s := by simp only [M]; ring
    have hpow_le : s ^ (-(d : ℝ) - 2 * r) ≤
        M ^ ((d : ℝ) + 2 * r) / ‖p - q‖ ^ ((d : ℝ) + 2 * r) := by
      have h1 : ‖p - q‖ ^ ((d : ℝ) + 2 * r) ≤ M ^ ((d : ℝ) + 2 * r) * s ^ ((d : ℝ) + 2 * r) := by
        rw [← Real.mul_rpow hM_pos.le hs_pos.le]
        exact Real.rpow_le_rpow hpq_pos.le hpq_le (by positivity)
      have hden1 : 0 < ‖p - q‖ ^ ((d : ℝ) + 2 * r) := Real.rpow_pos_of_pos hpq_pos _
      have hden2 : 0 < s ^ ((d : ℝ) + 2 * r) := Real.rpow_pos_of_pos hs_pos _
      rw [le_div_iff₀ hden1, show (-(d : ℝ) - 2 * r) = -((d : ℝ) + 2 * r) by ring,
        Real.rpow_neg hs_pos.le]
      calc (s ^ ((d : ℝ) + 2 * r))⁻¹ * ‖p - q‖ ^ ((d : ℝ) + 2 * r)
          ≤ (s ^ ((d : ℝ) + 2 * r))⁻¹ * (M ^ ((d : ℝ) + 2 * r) * s ^ ((d : ℝ) + 2 * r)) := by
            gcongr
        _ = M ^ ((d : ℝ) + 2 * r) := by field_simp [hden2.ne']
    have hC2_eq : C2h = 2 / (lam * v₀) * M ^ ((d : ℝ) + 2 * r) := by
      simp only [C2h]
      ring
    rw [hC2_eq]
    calc 2 / (lam * v₀) * s ^ (-(d : ℝ) - 2 * r) * ‖G s x - G t y‖ ^ 2
        ≤ 2 / (lam * v₀) * (M ^ ((d : ℝ) + 2 * r) / ‖p - q‖ ^ ((d : ℝ) + 2 * r)) *
            ‖G s x - G t y‖ ^ 2 := by gcongr
      _ = 2 / (lam * v₀) * M ^ ((d : ℝ) + 2 * r) *
            (‖G s x - G t y‖ ^ 2 / ‖p - q‖ ^ ((d : ℝ) + 2 * r)) := by ring
  have hm_pq : Measurable fun pq : WithLp 2 (ℝ × E) × WithLp 2 (ℝ × E) ↦
      ENNReal.ofReal (‖F pq.1 - F pq.2‖ ^ 2 / ‖pq.1 - pq.2‖ ^ ((d : ℝ) + 2 * r)) :=
    ((((hF.comp measurable_fst).sub (hF.comp measurable_snd)).norm.pow_const 2).div
      ((measurable_fst.sub measurable_snd).norm.pow_const _)).ennreal_ofReal
  rw [lintegral_normalEpigraph_double_eq φ hm_pq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_).trans
    (lintegral_mono_set fun s hs ↦ lt_trans hη hs.1)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun x ↦ hpt2 s hs x

/-- **Epigraph `d`-dimensional fractional Hardy inequality** for `0 < r < 1/2`:
for every measurable `F : WithLp 2 (ℝ × E) → Y` and every `R > 0`,
`∫_0^R ∫_E s^{-2r} ‖F(φ(x)+s, x)‖² dx ds ≤ C (‖F‖_{L²(Ω_φ)}² + [F]_{H^r(Ω_φ)}²)`. -/
theorem epigraph_fractional_hardy_le {Y : Type*} [NormedAddCommGroup Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {φ : C(E, ℝ)} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    {r : ℝ} (hr0 : 0 < r) (hrhalf : r < 1 / 2)
    {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : WithLp 2 (ℝ × E) → Y), Measurable F →
      ∫⁻ s in Ioo (0 : ℝ) R,
        (∫⁻ x : E, ENNReal.ofReal (s ^ (-2 * r) * ‖F (WithLp.toLp 2 (φ x + s, x))‖ ^ 2) ∂volume)
          ∂volume ≤
        ENNReal.ofReal C *
          (∫⁻ p in (normalEpigraph φ : Set (WithLp 2 (ℝ × E))),
              ENNReal.ofReal (‖F p‖ ^ 2) ∂volume +
            ∫⁻ p in (normalEpigraph φ : Set (WithLp 2 (ℝ × E))),
              (∫⁻ q in (normalEpigraph φ : Set (WithLp 2 (ℝ × E))),
                ENNReal.ofReal (‖F p - F q‖ ^ 2 /
                  ‖p - q‖ ^ ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + 2 * r)) ∂volume)
              ∂volume) := by
  set d : ℕ := Module.finrank ℝ (WithLp 2 (ℝ × E))
  set v₀ : ℝ := (volume (Metric.ball (0 : E) 1)).toReal
  have hv₀_pos : 0 < v₀ :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne
  have h12r : 0 < 1 - 2 * r := by linarith
  have h2pow_gt : (1 : ℝ) < (2 : ℝ) ^ (2 * r) :=
    Real.one_lt_rpow (by norm_num) (by linarith)
  set B : ℝ := 2 * ((2 : ℝ) ^ (2 * r) - 1) / r
  have hB_pos : 0 < B := div_pos (mul_pos zero_lt_two (sub_pos.2 h2pow_gt)) hr0
  set lam : ℝ := max 2 (B ^ (1 / (1 - 2 * r)))
  have hlam2 : (2 : ℝ) ≤ lam := le_max_left _ _
  have hlam_pos : 0 < lam := by linarith
  have hlam_gt1 : (1 : ℝ) < lam := by linarith
  have hlam_coeff : ((2 : ℝ) ^ (2 * r) - 1) / r * lam ^ (2 * r - 1) ≤ 1 / 2 := by
    have hge : B ^ (1 / (1 - 2 * r)) ≤ lam := le_max_right _ _
    have hpow : B ≤ lam ^ (1 - 2 * r) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hB_pos.le _) hge h12r.le
      rw [← Real.rpow_mul hB_pos.le, one_div_mul_cancel h12r.ne', Real.rpow_one] at h1
      exact h1
    have hmul : B * lam ^ (2 * r - 1) ≤ 1 := by
      have hpos : 0 < lam ^ (2 * r - 1) := Real.rpow_pos_of_pos hlam_pos _
      calc B * lam ^ (2 * r - 1) ≤ lam ^ (1 - 2 * r) * lam ^ (2 * r - 1) :=
            mul_le_mul_of_nonneg_right hpow hpos.le
        _ = lam ^ ((1 - 2 * r) + (2 * r - 1)) := (Real.rpow_add hlam_pos _ _).symm
        _ = 1 := by ring_nf; exact Real.rpow_zero lam
    have hB_eq : ((2 : ℝ) ^ (2 * r) - 1) / r = B / 2 := by
      simp only [B]
      ring
    rw [hB_eq]
    linarith
  set C1 : ℝ := R ^ (-2 * r)
  set C2 : ℝ := 4 * ((K : ℝ) + 2 * lam + 1) ^ ((d : ℝ) + 2 * r) / (lam * v₀)
  set C : ℝ := max C1 C2
  have hC1_pos : 0 < C1 := Real.rpow_pos_of_pos hR _
  have hC2_pos : 0 < C2 := by positivity
  have hC_pos : 0 < C := lt_of_lt_of_le hC1_pos (le_max_left _ _)
  refine ⟨C, hC_pos.le, fun F hF ↦ ?_⟩
  set L2F : ℝ≥0∞ := ∫⁻ p in (normalEpigraph φ : Set (WithLp 2 (ℝ × E))),
      ENNReal.ofReal (‖F p‖ ^ 2) ∂volume
  set SlobF : ℝ≥0∞ := ∫⁻ p in (normalEpigraph φ : Set (WithLp 2 (ℝ × E))),
      (∫⁻ q in (normalEpigraph φ : Set (WithLp 2 (ℝ × E))),
        ENNReal.ofReal (‖F p - F q‖ ^ 2 / ‖p - q‖ ^ ((d : ℝ) + 2 * r)) ∂volume) ∂volume
  by_cases hL2_top : L2F = ⊤
  · rw [hL2_top, top_add, ENNReal.mul_top (ENNReal.ofReal_pos.2 hC_pos).ne']
    exact le_top
  let G : ℝ → E → Y := fun s x ↦ F (WithLp.toLp 2 (φ x + s, x))
  have hG_meas : Measurable (Function.uncurry G) :=
    hF.comp ((WithLp.homeomorphProd 2 ℝ E).symm.continuous.measurable.comp
      (((φ.continuous.measurable.comp measurable_snd).add measurable_fst).prodMk measurable_snd))
  have hG_L2 : ∫⁻ t in Ioi (0 : ℝ),
      (∫⁻ y : E, ENNReal.ofReal (‖G t y‖ ^ 2) ∂volume) ∂volume = L2F :=
    (lintegral_normalEpigraph_eq_lintegral_Ioi φ (hF.norm.pow_const 2).ennreal_ofReal).symm
  have htrunc : ∀ η : ℝ, 0 < η → η < R →
      ∫⁻ s in Ioo η R,
        (∫⁻ x : E, ENNReal.ofReal (s ^ (-2 * r) * ‖G s x‖ ^ 2) ∂volume) ∂volume ≤
        ENNReal.ofReal C1 * L2F + ENNReal.ofReal C2 * SlobF := by
    intro η hη hηR
    set Iη : ℝ≥0∞ := ∫⁻ s in Ioo η R,
        (∫⁻ x : E, ENNReal.ofReal (s ^ (-2 * r) * ‖G s x‖ ^ 2) ∂volume) ∂volume
    have hIη_ne_top : Iη ≠ ⊤ := by
      have hbd : Iη ≤ ENNReal.ofReal (η ^ (-2 * r)) * L2F := by
        rw [← hG_L2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_).trans
          (lintegral_mono_set fun s hs ↦ lt_trans hη hs.1)
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun x ↦ ?_
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hη.le _)]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
        exact Real.rpow_le_rpow_of_nonpos hη hs.1.le (by linarith)
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hL2_top) hbd
    set T1 : ℝ≥0∞ := ∫⁻ s in Ioo η R, ENNReal.ofReal (2 / (lam * v₀) * s ^ (-(d : ℝ) - 2 * r)) *
      (∫⁻ x : E, (∫⁻ t in Ioo (lam * s) (2 * lam * s),
        (∫⁻ y in Metric.ball x s, ENNReal.ofReal (‖G t y‖ ^ 2) ∂volume) ∂volume) ∂volume) ∂volume
    set T2 : ℝ≥0∞ := ∫⁻ s in Ioo η R, ENNReal.ofReal (2 / (lam * v₀) * s ^ (-(d : ℝ) - 2 * r)) *
      (∫⁻ x : E, (∫⁻ t in Ioo (lam * s) (2 * lam * s),
        (∫⁻ y in Metric.ball x s,
          ENNReal.ofReal (‖G s x - G t y‖ ^ 2) ∂volume) ∂volume) ∂volume) ∂volume
    have hsplit : Iη ≤ T1 + T2 := by
      have hm_inner1 : Measurable fun s : ℝ ↦
          ENNReal.ofReal (2 / (lam * v₀) * s ^ (-(d : ℝ) - 2 * r)) *
            (∫⁻ x : E, (∫⁻ t in Ioo (lam * s) (2 * lam * s),
              (∫⁻ y in Metric.ball x s,
                ENNReal.ofReal (‖G t y‖ ^ 2) ∂volume) ∂volume) ∂volume) := by
        refine (((measurable_id.pow_const _).const_mul _).ennreal_ofReal).mul ?_
        have heq_f : (fun s : ℝ ↦ ∫⁻ x : E, (∫⁻ t in Ioo (lam * s) (2 * lam * s),
              (∫⁻ y in Metric.ball x s, ENNReal.ofReal (‖G t y‖ ^ 2) ∂volume) ∂volume) ∂volume) =
            fun s : ℝ ↦ ∫⁻ x : E, ∫⁻ t : ℝ, ∫⁻ y : E,
              (if lam * s < t ∧ t < 2 * lam * s ∧ dist y x < s
                then ENNReal.ofReal (‖G t y‖ ^ 2) else 0) ∂volume ∂volume ∂volume := by
          funext s
          refine lintegral_congr fun x ↦ ?_
          rw [← lintegral_indicator measurableSet_Ioo]
          refine lintegral_congr fun t ↦ ?_
          by_cases ht : t ∈ Ioo (lam * s) (2 * lam * s)
          · rw [indicator_of_mem ht, ← lintegral_indicator measurableSet_ball]
            refine lintegral_congr fun y ↦ ?_
            by_cases hy : y ∈ Metric.ball x s
            · simp only [ht.1, ht.2, Metric.mem_ball.1 hy, and_self, ↓reduceIte,
                indicator_of_mem hy]
            · simp only [Metric.mem_ball.not.1 hy, and_false, ↓reduceIte,
                indicator_of_notMem hy]
          · rw [indicator_of_notMem ht]
            symm
            refine (lintegral_congr fun y ↦ ?_).trans lintegral_zero
            have hnot : ¬ (lam * s < t ∧ t < 2 * lam * s ∧ dist y x < s) :=
              fun ⟨h1, h2, _⟩ ↦ ht ⟨h1, h2⟩
            simp only [hnot, ↓reduceIte]
        rw [heq_f]
        have hpred : MeasurableSet {q : ((ℝ × E) × ℝ) × E |
            lam * q.1.1.1 < q.1.2 ∧ q.1.2 < 2 * lam * q.1.1.1 ∧ dist q.2 q.1.1.2 < q.1.1.1} := by
          have m1 : Measurable fun q : ((ℝ × E) × ℝ) × E ↦ q.1.1.1 :=
            measurable_fst.comp (measurable_fst.comp measurable_fst)
          have m2 : Measurable fun q : ((ℝ × E) × ℝ) × E ↦ q.1.2 :=
            measurable_snd.comp measurable_fst
          have m3 : Measurable fun q : ((ℝ × E) × ℝ) × E ↦ dist q.2 q.1.1.2 :=
            measurable_snd.dist (measurable_snd.comp (measurable_fst.comp measurable_fst))
          exact (measurableSet_lt (m1.const_mul lam) m2).inter
            ((measurableSet_lt m2 (m1.const_mul (2 * lam))).inter (measurableSet_lt m3 m1))
        have hm_all : Measurable fun q : ((ℝ × E) × ℝ) × E ↦
            if lam * q.1.1.1 < q.1.2 ∧ q.1.2 < 2 * lam * q.1.1.1 ∧ dist q.2 q.1.1.2 < q.1.1.1
              then ENNReal.ofReal (‖G q.1.2 q.2‖ ^ 2) else 0 := by
          refine Measurable.ite hpred ?_ measurable_const
          exact ((hG_meas.comp ((measurable_snd.comp measurable_fst).prodMk
            measurable_snd)).norm.pow_const 2).ennreal_ofReal
        exact hm_all.lintegral_prod_right'.lintegral_prod_right'.lintegral_prod_right'
      rw [← lintegral_add_left hm_inner1]
      refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left]
      · exact lintegral_mono fun x ↦
          epigraph_hardy_pointwise_avg hlam_pos (lt_trans hη hs.1) hG_meas x
      · have hm_x : Measurable fun x : E ↦
            ∫⁻ t in Ioo (lam * s) (2 * lam * s),
              (∫⁻ y in Metric.ball x s, ENNReal.ofReal (‖G t y‖ ^ 2) ∂volume) ∂volume := by
          have heq : (fun x : E ↦ ∫⁻ t in Ioo (lam * s) (2 * lam * s),
                (∫⁻ y in Metric.ball x s, ENNReal.ofReal (‖G t y‖ ^ 2) ∂volume) ∂volume) =
              fun x : E ↦ ∫⁻ t in Ioo (lam * s) (2 * lam * s), ∫⁻ y : E,
                (if dist y x < s then ENNReal.ofReal (‖G t y‖ ^ 2) else 0) ∂volume ∂volume := by
            funext x
            refine lintegral_congr fun t ↦ ?_
            rw [← lintegral_indicator measurableSet_ball]
            refine lintegral_congr fun y ↦ ?_
            by_cases hy : y ∈ Metric.ball x s
            · simp only [Metric.mem_ball.1 hy, ↓reduceIte, indicator_of_mem hy]
            · simp only [Metric.mem_ball.not.1 hy, ↓reduceIte, indicator_of_notMem hy]
          rw [heq]
          have hpred : MeasurableSet {q : (E × ℝ) × E | dist q.2 q.1.1 < s} :=
            measurableSet_lt (measurable_snd.dist (measurable_fst.comp measurable_fst))
              measurable_const
          have hm : Measurable fun q : (E × ℝ) × E ↦
              if dist q.2 q.1.1 < s then ENNReal.ofReal (‖G q.1.2 q.2‖ ^ 2) else 0 :=
            Measurable.ite hpred
              ((hG_meas.comp ((measurable_snd.comp measurable_fst).prodMk
                measurable_snd)).norm.pow_const 2).ennreal_ofReal
              measurable_const
          exact hm.lintegral_prod_right'.lintegral_prod_right'
        exact hm_x.const_mul _
    have hT1 : T1 ≤ ENNReal.ofReal (1 / 2) * Iη + ENNReal.ofReal (1 / 2 * C1) * L2F := by
      have h1 := epigraph_hardy_term1_le hlam_gt1 hr0 hη hηR hlam_coeff hG_meas
      rwa [hG_L2] at h1
    have hT2 : T2 ≤ ENNReal.ofReal (1 / 2 * C2) * SlobF := by
      have h2 := epigraph_hardy_term2_le hφ hlam_gt1 hr0 hη hF (R := R)
      have hc2h : 2 * ((K : ℝ) + 2 * lam + 1) ^ ((d : ℝ) + 2 * r) / (lam * v₀) = 1 / 2 * C2 := by
        simp only [C2]
        ring
      rwa [hc2h] at h2
    have hineq : Iη ≤ ENNReal.ofReal (1 / 2) * Iη +
        (ENNReal.ofReal (1 / 2 * C1) * L2F + ENNReal.ofReal (1 / 2 * C2) * SlobF) := by
      calc Iη ≤ T1 + T2 := hsplit
        _ ≤ (ENNReal.ofReal (1 / 2) * Iη + ENNReal.ofReal (1 / 2 * C1) * L2F) +
              ENNReal.ofReal (1 / 2 * C2) * SlobF := add_le_add hT1 hT2
        _ = ENNReal.ofReal (1 / 2) * Iη +
              (ENNReal.ofReal (1 / 2 * C1) * L2F + ENNReal.ofReal (1 / 2 * C2) * SlobF) :=
            add_assoc _ _ _
    have hhalf_sum : Iη = ENNReal.ofReal (1 / 2) * Iη + ENNReal.ofReal (1 / 2) * Iη := by
      rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    conv_lhs at hineq => rw [hhalf_sum]
    have hhalf_le : ENNReal.ofReal (1 / 2) * Iη ≤
        ENNReal.ofReal (1 / 2 * C1) * L2F + ENNReal.ofReal (1 / 2 * C2) * SlobF :=
      (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hIη_ne_top)).1 hineq
    have hdouble := mul_le_mul_right hhalf_le (ENNReal.ofReal 2)
    have h2half : ENNReal.ofReal 2 * ENNReal.ofReal (1 / 2) = 1 := by
      rw [← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    have h2c1 : ENNReal.ofReal 2 * ENNReal.ofReal (1 / 2 * C1) = ENNReal.ofReal C1 := by
      rw [← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    have h2c2 : ENNReal.ofReal 2 * ENNReal.ofReal (1 / 2 * C2) = ENNReal.ofReal C2 := by
      rw [← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    rw [← mul_assoc, h2half, one_mul, mul_add, ← mul_assoc, h2c1, ← mul_assoc, h2c2] at hdouble
    exact hdouble
  -- Pass to `η = R / (k + 2) → 0⁺` via monotone convergence (`lintegral_iSup`).
  let f_s : ℝ → ℝ≥0∞ := fun s ↦
    ∫⁻ x : E, ENNReal.ofReal (s ^ (-2 * r) * ‖G s x‖ ^ 2) ∂volume
  have hf_s_meas : Measurable f_s :=
    (((measurable_fst.pow_const (-2 * r)).mul
      (hG_meas.norm.pow_const 2)).ennreal_ofReal).lintegral_prod_right'
  let g_seq : ℕ → ℝ → ℝ≥0∞ := fun k ↦ (Ioo (R / ((k : ℝ) + 2)) R).indicator f_s
  have hg_mono : Monotone g_seq := by
    intro k₁ k₂ hk s
    dsimp only [g_seq]
    refine indicator_le_indicator_of_subset ?_ (fun _ ↦ zero_le) s
    intro t ht
    refine ⟨lt_of_le_of_lt ?_ ht.1, ht.2⟩
    exact div_le_div_of_nonneg_left hR.le (by positivity) (by gcongr)
  have hsup : (Ioo (0 : ℝ) R).indicator f_s = ⨆ k : ℕ, g_seq k := by
    funext s
    rw [iSup_apply]
    by_cases hs : s ∈ Ioo (0 : ℝ) R
    · rw [indicator_of_mem hs]
      refine le_antisymm ?_ (iSup_le fun k ↦ ?_)
      · obtain ⟨k, hk⟩ := exists_nat_gt (R / s)
        have hlt : R / ((k : ℝ) + 2) < s := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 : R < (k : ℝ) * s := (div_lt_iff₀ hs.1).1 hk
          nlinarith [hs.1]
        exact le_iSup_of_le k (by
          dsimp only [g_seq]
          rw [indicator_of_mem (⟨hlt, hs.2⟩ : s ∈ Ioo (R / ((k : ℝ) + 2)) R)])
      · dsimp only [g_seq]
        by_cases hsk : s ∈ Ioo (R / ((k : ℝ) + 2)) R
        · rw [indicator_of_mem hsk]
        · rw [indicator_of_notMem hsk]
          exact zero_le
    · rw [indicator_of_notMem hs]
      symm
      refine le_antisymm (iSup_le fun k ↦ ?_) zero_le
      dsimp only [g_seq]
      rw [indicator_of_notMem]
      intro hsk
      exact hs ⟨lt_trans (by positivity) hsk.1, hsk.2⟩
  rw [← lintegral_indicator measurableSet_Ioo, hsup]
  simp_rw [iSup_apply]
  rw [lintegral_iSup (fun k ↦ hf_s_meas.indicator measurableSet_Ioo) hg_mono]
  refine iSup_le fun k ↦ ?_
  rw [lintegral_indicator measurableSet_Ioo]
  have hηk_pos : 0 < R / ((k : ℝ) + 2) := by positivity
  have hηk_lt : R / ((k : ℝ) + 2) < R := div_lt_self hR (by linarith [Nat.cast_nonneg (α := ℝ) k])
  calc ∫⁻ s in Ioo (R / ((k : ℝ) + 2)) R, f_s s ∂volume
      ≤ ENNReal.ofReal C1 * L2F + ENNReal.ofReal C2 * SlobF := htrunc _ hηk_pos hηk_lt
    _ ≤ ENNReal.ofReal C * L2F + ENNReal.ofReal C * SlobF := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = ENNReal.ofReal C * (L2F + SlobF) := (mul_add _ _ _).symm

end EpigraphHardy

end TauCeti
