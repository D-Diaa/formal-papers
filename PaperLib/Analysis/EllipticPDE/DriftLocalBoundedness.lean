/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.DriftEnergyForm
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.PDE.Caccioppoli.Basic
import TauCeti.Analysis.PDE.Regularity.LocalBoundedness.Basic
import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.MeasureTheory.Function.LocalBoundsOnBalls
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Local Boundedness and Negative-Power Moser Iteration with Drift

This module establishes Moser's local boundedness theorems for second-order divergence-form
uniformly elliptic operators carrying both a non-divergence drift `b` and a divergence-form drift
`d` (`EllipticPDE.driftEnergyForm`):

* **Nonnegative weak subsolutions (`L u ≤ 0`)**: $L^2 \to L^\infty$ local boundedness on half-balls
  via truncated-power Moser iteration (`EllipticPDE.exists_ae_value_le_mul_sqrt_setAverage_drift`),
  bootstrapped to every $L^\alpha$ average with $0 < \alpha \le 2$
  (`EllipticPDE.exists_ae_value_le_mul_setAverage_rpow_rpow_inv_drift`).
* **Shifted nonnegative weak supersolutions (`L u ≥ 0`, `0 ≤ u ≤ w`, `0 < ε ≤ w`, `∇w = ∇u`)**:
  negative-power Moser iteration from any $L^{p_0}$ average ($p_0 > 0$) of $w^{-1}$ to an
  essential supremum bound on the half-ball
  (`EllipticPDE.exists_ae_inv_value_le_mul_setAverage_inv_rpow_rpow_inv_drift`), together with the
  constant-shift corollary `w = u + k` (`k > 0`) on arbitrary open domains
  (`EllipticPDE.exists_ae_inv_add_const_le_mul_setAverage_inv_rpow_rpow_inv_drift`).
-/

public section

noncomputable section

open Filter MeasureTheory Matrix Set TopologicalSpace TauCeti
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

namespace EllipticPDE

/-! ### Abstract Moser iteration engine and Sobolev-Caccioppoli step -/

section MoserEngine

private theorem sum_geom_le_inv {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, t ^ k ≤ (1 - t)⁻¹ := by
  have h1t : 0 < 1 - t := sub_pos.2 ht1
  rw [geom_sum_eq ht1.ne, div_eq_mul_inv]
  have hnum : t ^ N - 1 = -(1 - t ^ N) := by ring
  have hden : t - 1 = -(1 - t) := by ring
  rw [hnum, hden, inv_neg, mul_neg, neg_mul, neg_neg]
  exact mul_le_of_le_one_left (inv_nonneg.2 h1t.le) (by linarith [pow_nonneg ht0 N])

private theorem sum_mul_geom_le_inv_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, (k : ℝ) * t ^ k ≤ (1 - t)⁻¹ ^ 2 := by
  have h1t : 0 < 1 - t := sub_pos.2 ht1
  have hid : ∀ m : ℕ, (1 - t) * (∑ k ∈ Finset.range m, (k : ℝ) * t ^ k) + (m : ℝ) * t ^ m =
      (∑ k ∈ Finset.range m, t ^ k) - 1 + t ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, pow_succ]
      push_cast; linarith
  have hle : (1 - t) * ∑ k ∈ Finset.range N, (k : ℝ) * t ^ k ≤ (1 - t)⁻¹ := by
    have hpow : t ^ N ≤ 1 := pow_le_one₀ ht0 ht1.le
    have hm : 0 ≤ (N : ℝ) * t ^ N := by positivity
    linarith [hid N, sum_geom_le_inv ht0 ht1 N]
  calc ∑ k ∈ Finset.range N, (k : ℝ) * t ^ k
      = (1 - t)⁻¹ * ((1 - t) * ∑ k ∈ Finset.range N, (k : ℝ) * t ^ k) := by field_simp
    _ ≤ (1 - t)⁻¹ * (1 - t)⁻¹ := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 h1t.le)
    _ = (1 - t)⁻¹ ^ 2 := by ring

private theorem prod_moser_factor_le {χ p₀ A Γ : ℝ} (hχ : 1 < χ) (hp₀ : 0 < p₀)
    (hA : 1 ≤ A) (hΓ : 1 ≤ Γ) (N : ℕ) :
    ∏ k ∈ Finset.range N, (A * Γ ^ k) ^ (2 / (p₀ * χ ^ k)) ≤
      A ^ (2 / (p₀ * (1 - χ⁻¹))) * Γ ^ (2 / (p₀ * (1 - χ⁻¹) ^ 2)) := by
  have hχ0 : 0 < χ := zero_lt_one.trans hχ
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hΓ0 : 0 < Γ := zero_lt_one.trans_le hΓ
  have ht0 : 0 ≤ χ⁻¹ := inv_nonneg.2 hχ0.le
  have ht1 : χ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hχ
  have hprod : ∏ k ∈ Finset.range N, (A * Γ ^ k) ^ (2 / (p₀ * χ ^ k)) =
      A ^ (2 / p₀ * ∑ k ∈ Finset.range N, (χ⁻¹) ^ k) *
        Γ ^ (2 / p₀ * ∑ k ∈ Finset.range N, (k : ℝ) * (χ⁻¹) ^ k) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Real.mul_rpow hA0.le (pow_nonneg hΓ0.le N), ← Real.rpow_natCast Γ N,
        ← Real.rpow_mul hΓ0.le, mul_add, mul_add, Real.rpow_add hA0, Real.rpow_add hΓ0]
      have h1 : 2 / (p₀ * χ ^ N) = 2 / p₀ * (χ⁻¹) ^ N := by rw [inv_pow]; field_simp
      rw [h1, show (N : ℝ) * (2 / p₀ * (χ⁻¹) ^ N) = 2 / p₀ * ((N : ℝ) * (χ⁻¹) ^ N) by ring]; ring
  rw [hprod]
  have hs1 : 2 / p₀ * ∑ k ∈ Finset.range N, (χ⁻¹) ^ k ≤ 2 / (p₀ * (1 - χ⁻¹)) :=
    (mul_le_mul_of_nonneg_left (sum_geom_le_inv ht0 ht1 N) (by positivity)).trans_eq
      (by field_simp)
  have hs2 : 2 / p₀ * ∑ k ∈ Finset.range N, (k : ℝ) * (χ⁻¹) ^ k ≤ 2 / (p₀ * (1 - χ⁻¹) ^ 2) :=
    (mul_le_mul_of_nonneg_left (sum_mul_geom_le_inv_sq ht0 ht1 N) (by positivity)).trans_eq
      (by rw [inv_pow]; field_simp)
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hA hs1)
    (Real.rpow_le_rpow_of_exponent_le hΓ hs2) (Real.rpow_nonneg hΓ0.le _)
    (Real.rpow_nonneg hA0.le _)

private theorem ae_le_of_forall_eLpNorm_le_moser {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {f : α → ℝ} {χ p₀ n R C L : ℝ} (hχ : 1 < χ) (hp₀ : 0 < p₀) (hR : 0 < R)
    (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hbound : ∀ N : ℕ, eLpNorm f (ENNReal.ofReal (p₀ * χ ^ N)) ν ≤
      ENNReal.ofReal (C * R ^ (n / (p₀ * χ ^ N) - n / p₀) * L)) :
    ∀ᵐ x ∂ν, f x ≤ C * R ^ (-n / p₀) * L := by
  set M := C * R ^ (-n / p₀) * L
  have hM0 : 0 ≤ M := by positivity
  have hnull : ∀ η : ℝ, 0 < η → ν {x | M + η ≤ f x} = 0 := fun η hη ↦ by
    by_contra hne
    set S := {x | M + η ≤ f x}
    have hStop : ν S ≠ ⊤ := measure_ne_top ν S
    have hSpos : 0 < (ν S).toReal := ENNReal.toReal_pos hne hStop
    have hstep : ∀ N : ℕ, (M + η) * (ν S).toReal ^ (p₀ * χ ^ N)⁻¹ ≤
        C * R ^ (n / (p₀ * χ ^ N) - n / p₀) * L := fun N ↦ by
      set qN := p₀ * χ ^ N
      have hqN : 0 < qN := by positivity
      have hq0 : ENNReal.ofReal qN ≠ 0 := by simp [hqN]
      have hqtop : ENNReal.ofReal qN ≠ ⊤ := ENNReal.ofReal_ne_top
      have hsub : S ⊆ {x | ENNReal.ofReal (M + η) ≤ ‖f x‖ₑ} := fun x hx ↦ by
        have hfx : M + η ≤ f x := hx
        have hpos : 0 ≤ M + η := by linarith
        rw [mem_ofPred_eq, Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (hfx.trans (le_abs_self (f x)))
      have hmarkov : ENNReal.ofReal (M + η) ^ qN * ν S ≤
          ENNReal.ofReal (C * R ^ (n / qN - n / p₀) * L) ^ qN := by
        calc ENNReal.ofReal (M + η) ^ qN * ν S
            ≤ ENNReal.ofReal (M + η) ^ qN * ν {x | ENNReal.ofReal (M + η) ≤ ‖f x‖ₑ} :=
              mul_le_mul_right (measure_mono hsub) _
          _ ≤ eLpNorm f (ENNReal.ofReal qN) ν ^ qN := by
              have hm := mul_meas_ge_le_pow_eLpNorm' ν hq0 hqtop (f := f) (ENNReal.ofReal (M + η))
              rwa [ENNReal.toReal_ofReal hqN.le] at hm
          _ ≤ ENNReal.ofReal (C * R ^ (n / qN - n / p₀) * L) ^ qN :=
              ENNReal.rpow_le_rpow (hbound N) hqN.le
      have hroot := ENNReal.rpow_le_rpow hmarkov (inv_nonneg.2 hqN.le)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hqN.le), ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul, mul_inv_cancel₀ hqN.ne', ENNReal.rpow_one, ENNReal.rpow_one] at hroot
      have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hroot
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
        ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity)] at htoReal
      exact htoReal
    have hq_top : Tendsto (fun N : ℕ ↦ p₀ * χ ^ N) atTop atTop :=
      Tendsto.const_mul_atTop hp₀ (tendsto_pow_atTop_atTop_of_one_lt hχ)
    have hinv_zero : Tendsto (fun N : ℕ ↦ (p₀ * χ ^ N)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp hq_top
    have hlhs : Tendsto (fun N : ℕ ↦ (M + η) * (ν S).toReal ^ (p₀ * χ ^ N)⁻¹)
        atTop (𝓝 (M + η)) := by
      have h1 : Tendsto (fun N : ℕ ↦ (ν S).toReal ^ (p₀ * χ ^ N)⁻¹) atTop
          (𝓝 ((ν S).toReal ^ (0 : ℝ))) :=
        (Real.continuousAt_const_rpow hSpos.ne').tendsto.comp hinv_zero
      simpa only [Real.rpow_zero, mul_one] using h1.const_mul (M + η)
    have hrhs : Tendsto (fun N : ℕ ↦ C * R ^ (n / (p₀ * χ ^ N) - n / p₀) * L) atTop (𝓝 M) := by
      have hexp : Tendsto (fun N : ℕ ↦ n / (p₀ * χ ^ N) - n / p₀) atTop (𝓝 (-n / p₀)) := by
        have h0 : Tendsto (fun N : ℕ ↦ n * (p₀ * χ ^ N)⁻¹ - n / p₀) atTop (𝓝 (n * 0 - n / p₀)) :=
          (hinv_zero.const_mul n).sub tendsto_const_nhds
        simpa only [div_eq_mul_inv, mul_zero, zero_sub, neg_mul] using h0
      have hR_lim := (Real.continuousAt_const_rpow hR.ne').tendsto.comp hexp
      exact (hR_lim.const_mul C).mul_const L
    linarith [le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hstep)]
  have hlt_null : ν {x | M < f x} = 0 := by
    refine measure_mono_null (s := {x | M < f x})
      (t := ⋃ m : ℕ, {x | M + ((m : ℝ) + 1)⁻¹ ≤ f x}) (fun x hx ↦ ?_)
      (measure_iUnion_null fun m ↦ hnull _ (by positivity))
    have hx' : M < f x := hx
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hx')
    exact mem_iUnion.2 ⟨m, by rw [one_div] at hm; simp only [mem_ofPred_eq]; linarith⟩
  rw [ae_iff]; convert hlt_null using 2; ext x; simp

private def sobolevExp (ι : Type*) [Fintype ι] [Nonempty ι] : ℝ≥0 :=
  ⟨4 * (Fintype.card ι : ℝ) / (2 * (Fintype.card ι : ℝ) - 1),
    div_nonneg (by positivity)
      (by have : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos; linarith)⟩

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]

private theorem measureReal_unitBall_pos :
    0 < mu.real (Metric.ball (0 : EuclideanSpace ℝ ι) 1) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos mu (0 : EuclideanSpace ℝ ι) one_pos).ne'
    measure_ball_lt_top.ne

private theorem ae_le_mul_setAverage_of_moser_step {χ p₀ A Γ R : ℝ}
    {x₀ : EuclideanSpace ℝ ι} {f : EuclideanSpace ℝ ι → ℝ} (hχ : 1 < χ) (hp₀ : 0 < p₀)
    (hA : 1 ≤ A) (hΓ : 1 ≤ Γ) (hR : 0 < R)
    (hf_meas : AEStronglyMeasurable f (mu.restrict (Metric.ball x₀ R)))
    (hf0 : ∀ᵐ x ∂mu.restrict (Metric.ball x₀ R), 0 ≤ f x)
    (hfin : eLpNorm f (ENNReal.ofReal p₀) (mu.restrict (Metric.ball x₀ R)) ≠ ⊤)
    (hstep : ∀ k : ℕ,
      eLpNorm f (ENNReal.ofReal (p₀ * χ ^ (k + 1)))
          (mu.restrict (Metric.ball x₀ (R * (1 / 2 + (1 / 2 : ℝ) ^ (k + 2))))) ≤
        ENNReal.ofReal ((A * Γ ^ k *
          R ^ (-((Fintype.card ι : ℝ) * ((χ - 1) / (2 * χ))))) ^ (2 / (p₀ * χ ^ k))) *
        eLpNorm f (ENNReal.ofReal (p₀ * χ ^ k))
          (mu.restrict (Metric.ball x₀ (R * (1 / 2 + (1 / 2 : ℝ) ^ (k + 1)))))) :
    ∀ᵐ x ∂mu.restrict (Metric.ball x₀ (R / 2)),
      f x ≤ A ^ (2 / (p₀ * (1 - χ⁻¹))) * Γ ^ (2 / (p₀ * (1 - χ⁻¹) ^ 2)) *
        mu.real (Metric.ball (0 : EuclideanSpace ℝ ι) 1) ^ p₀⁻¹ *
        (⨍ y in Metric.ball x₀ R, f y ^ p₀ ∂mu) ^ p₀⁻¹ := by
  set n : ℝ := (Fintype.card ι : ℝ)
  set δ : ℝ := (χ - 1) / (2 * χ)
  set C := A ^ (2 / (p₀ * (1 - χ⁻¹))) * Γ ^ (2 / (p₀ * (1 - χ⁻¹) ^ 2))
  set L := (eLpNorm f (ENNReal.ofReal p₀) (mu.restrict (Metric.ball x₀ R))).toReal
  have hχ0 : 0 < χ := zero_lt_one.trans hχ
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hΓ0 : 0 < Γ := zero_lt_one.trans_le hΓ
  have hC0 : 0 ≤ C := by positivity
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hiter : ∀ N : ℕ,
      eLpNorm f (ENNReal.ofReal (p₀ * χ ^ N))
          (mu.restrict (Metric.ball x₀ (R * (1 / 2 + (1 / 2 : ℝ) ^ (N + 1))))) ≤
        ENNReal.ofReal ((∏ k ∈ Finset.range N, (A * Γ ^ k) ^ (2 / (p₀ * χ ^ k))) *
          R ^ (n / (p₀ * χ ^ N) - n / p₀)) *
        eLpNorm f (ENNReal.ofReal p₀) (mu.restrict (Metric.ball x₀ R)) := fun N ↦ by
    induction N with
    | zero => norm_num
    | succ N ih =>
      refine (hstep N).trans ?_
      refine (mul_le_mul_right ih _).trans (le_of_eq ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      have hAG : 0 ≤ A * Γ ^ N := by positivity
      have hexp : n / (p₀ * χ ^ (N + 1)) - n / p₀ =
          -(n * δ) * (2 / (p₀ * χ ^ N)) + (n / (p₀ * χ ^ N) - n / p₀) := by
        simp only [δ, pow_succ]; field_simp; ring
      rw [Real.mul_rpow hAG (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le,
        Finset.prod_range_succ, hexp, Real.rpow_add hR]
      ring
  have : IsFiniteMeasure (mu.restrict (Metric.ball x₀ (R / 2))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hae := ae_le_of_forall_eLpNorm_le_moser (ν := mu.restrict (Metric.ball x₀ (R / 2)))
    (n := n) hχ hp₀ hR hC0 hL0 fun N ↦ by
    have hsub : Metric.ball x₀ (R / 2) ⊆ Metric.ball x₀ (R * (1 / 2 + (1 / 2 : ℝ) ^ (N + 1))) :=
      Metric.ball_subset_ball (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (N + 1)])
    calc eLpNorm f (ENNReal.ofReal (p₀ * χ ^ N)) (mu.restrict (Metric.ball x₀ (R / 2)))
        ≤ eLpNorm f (ENNReal.ofReal (p₀ * χ ^ N))
            (mu.restrict (Metric.ball x₀ (R * (1 / 2 + (1 / 2 : ℝ) ^ (N + 1))))) :=
          eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)
      _ ≤ ENNReal.ofReal ((∏ k ∈ Finset.range N, (A * Γ ^ k) ^ (2 / (p₀ * χ ^ k))) *
            R ^ (n / (p₀ * χ ^ N) - n / p₀)) * ENNReal.ofReal L := by
          rw [ENNReal.ofReal_toReal hfin]; exact hiter N
      _ ≤ ENNReal.ofReal (C * R ^ (n / (p₀ * χ ^ N) - n / p₀)) * ENNReal.ofReal L := by
          gcongr; exact prod_moser_factor_le hχ hp₀ hA hΓ N
      _ = ENNReal.ofReal (C * R ^ (n / (p₀ * χ ^ N) - n / p₀) * L) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
  have hL_eq : L = (R ^ n * mu.real (Metric.ball (0 : EuclideanSpace ℝ ι) 1)) ^ p₀⁻¹ *
      (⨍ y in Metric.ball x₀ R, f y ^ p₀ ∂mu) ^ p₀⁻¹ := by
    have hvol : mu.real (Metric.ball x₀ R) =
        R ^ n * mu.real (Metric.ball (0 : EuclideanSpace ℝ ι) 1) := by
      rw [Measure.addHaar_real_ball_of_pos mu x₀ hR, finrank_euclideanSpace, ← Real.rpow_natCast]
    rw [show L = (eLpNorm f (ENNReal.ofReal p₀) (mu.restrict (Metric.ball x₀ R))).toReal from rfl,
      toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (by simpa using hp₀)
      ENNReal.ofReal_ne_top hf_meas, ENNReal.toReal_ofReal hp₀.le,
      ← Real.mul_rpow (by positivity) (average_nonneg_of_ae (hf0.mono fun _ hx ↦
        Real.rpow_nonneg hx p₀)), ← hvol, ← smul_eq_mul,
      measure_smul_setAverage _ measure_ball_lt_top.ne]
    congr 1
    exact integral_congr_ae (hf0.mono fun _ hx ↦ by
      dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg hx])
  filter_upwards [hae] with x hx
  refine hx.trans_eq ?_
  rw [hL_eq, Real.mul_rpow (by positivity) measureReal_nonneg, ← Real.rpow_mul hR.le]
  have hR1 : R ^ (-n / p₀) * R ^ (n * p₀⁻¹) = 1 := by
    rw [← Real.rpow_add hR, show -n / p₀ + n * p₀⁻¹ = 0 by ring, Real.rpow_zero]
  linear_combination C * mu.real (Metric.ball (0 : EuclideanSpace ℝ ι) 1) ^ p₀⁻¹ *
    (⨍ y in Metric.ball x₀ R, f y ^ p₀ ∂mu) ^ p₀⁻¹ * hR1

/-- One Sobolev + Caccioppoli step on a ball `U = B(x₀, R)` at the fixed exponent
`q = 4n / (2n - 1) > 2` (`χ = 2n / (2n - 1) > 1`, `δ = 1 / (4n)`). -/
private theorem exists_sobolev_caccioppoli_step_on_ball [Nonempty ι] :
    ∃ K c : ℝ, 0 < K ∧ 0 ≤ c ∧
      ∀ {x₀ : EuclideanSpace ℝ ι} {r ρ R A₁ A₂ : ℝ}, 0 ≤ A₁ → 0 ≤ A₂ →
        0 < r → r < ρ → ρ ≤ R →
        ∀ (w : W1p mu ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ 2),
        (∀ {ψ : EuclideanSpace ℝ ι → ℝ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ Metric.ball x₀ R →
          ∫ x in Metric.ball x₀ R, ψ x ^ 2 * ‖W1p.gradient w x‖ ^ 2 ∂mu ≤
            A₁ * ∫ x in Metric.ball x₀ R, ‖∇ ψ x‖ ^ 2 * W1p.value w x ^ 2 ∂mu
            + A₂ * ∫ x in Metric.ball x₀ R, ψ x ^ 2 * W1p.value w x ^ 2 ∂mu) →
        eLpNorm (W1p.value w) (sobolevExp ι) (mu.restrict (Metric.ball x₀ r)) ≤
          ENNReal.ofReal (K * R ^ (1 - (Fintype.card ι : ℝ) * (4 * (Fintype.card ι : ℝ))⁻¹) *
            √(2 * (1 + A₁) * (2 * c) ^ 2 + 2 * A₂ * R ^ 2) / (ρ - r)) *
          eLpNorm (W1p.value w) 2 (mu.restrict (Metric.ball x₀ ρ)) := by
  obtain ⟨c, hc0, hcut⟩ := exists_forall_contDiff_cutoff_closedBall (E := EuclideanSpace ℝ ι)
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 Fintype.card_pos
  have hn0 : (0 : ℝ) < n := by linarith
  set δ : ℝ := (4 * n)⁻¹
  have hδn : δ < n⁻¹ := by
    rw [inv_lt_inv₀ (by positivity) hn0]; linarith
  have hδ1 : δ < 1 := hδn.trans_le (inv_le_one_of_one_le₀ hn1)
  set K : ℝ := n⁻¹ * mu.real (Metric.ball (0 : EuclideanSpace ℝ ι) 1) ^ (-δ) *
    ((1 - δ) / (n⁻¹ - δ)) ^ (1 - δ)
  have hK : 0 < K := by
    have : 0 < n⁻¹ - δ := sub_pos.2 hδn
    have : 0 < 1 - δ := sub_pos.2 hδ1
    have := measureReal_unitBall_pos (mu := mu)
    positivity
  refine ⟨K, c, hK, hc0, ?_⟩
  set q : ℝ≥0 := sobolevExp ι
  have hq2 : (2 : ℝ≥0∞) ≤ q := by
    have : (2 : ℝ) ≤ (q : ℝ) := by
      change 2 ≤ 4 * n / (2 * n - 1); rw [le_div_iff₀ (by linarith)]; linarith
    exact_mod_cast this
  intro x₀ r ρ R A₁ A₂ hA₁ hA₂ hr hrρ hρR w hcacc
  have hR : 0 < R := hr.trans (hrρ.trans_le hρR)
  let U : Opens (EuclideanSpace ℝ ι) := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩
  set ρ' := (r + ρ) / 2
  have hrρ' : r < ρ' := by simp only [ρ']; linarith
  have hρ'ρ : ρ' < ρ := by simp only [ρ']; linarith
  obtain ⟨ψ, hψ, hψr, hψ1, hψts, hψg, -⟩ := hcut x₀ hr.le hrρ'
  have hρ'B : Metric.closedBall x₀ ρ' ⊆ Metric.ball x₀ ρ := Metric.closedBall_subset_ball hρ'ρ
  have htsρ : tsupport ψ ⊆ Metric.ball x₀ ρ := hψts.trans hρ'B
  have htsR : tsupport ψ ⊆ Metric.ball x₀ R := htsρ.trans (Metric.ball_subset_ball hρR)
  have hcpt : HasCompactSupport ψ :=
    (isCompact_closedBall x₀ ρ').of_isClosed_subset (isClosed_tsupport ψ) hψts
  obtain ⟨M, hM, hψM, hgradM⟩ := (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hcpt
  have hψM' : ∀ x ∈ U, |ψ x| ≤ M := fun x _ ↦ hψM x
  have hgradM' : ∀ x ∈ U, ‖∇ ψ x‖ ≤ M := fun x _ ↦ hgradM x
  set z := W1p.contDiffSMul ψ hψ hM hψM' hgradM' w
  have hz : z ∈ w1p0Submodule mu U 2 :=
    W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport (by simp) hψ hM hψM' hgradM' hcpt
      htsR w
  set I := ∫ x in Metric.ball x₀ ρ, W1p.value w x ^ 2 ∂mu
  have hI0 : 0 ≤ I := integral_nonneg fun _ ↦ sq_nonneg _
  have hG : ∀ x, ‖∇ ψ x‖ ≤ 2 * c / (ρ - r) := fun x ↦ by
    have := hψg x; rwa [show ρ' - r = (ρ - r) / 2 by simp only [ρ']; ring,
      div_div_eq_mul_div, mul_comm c 2] at this
  have hgrad_term : ∫ x in Metric.ball x₀ R, ‖∇ ψ x‖ ^ 2 * W1p.value w x ^ 2 ∂mu ≤
      (2 * c / (ρ - r)) ^ 2 * I := by
    have hb := TauCeti.PDE.W1p.setIntegral_norm_gradient_sq_mul_value_sq_le (Omega := U) w hψ hG
      htsρ (Lp.memLp (W1p.value w)).integrable_sq (Eventually.of_forall fun _ ↦ le_rfl)
    have hset : (U : Set (EuclideanSpace ℝ ι)) ∩ Metric.ball x₀ ρ = Metric.ball x₀ ρ :=
      inter_eq_right.2 (Metric.ball_subset_ball hρR)
    rw [hset] at hb; exact hb
  have hval_term : ∫ x in Metric.ball x₀ R, ψ x ^ 2 * W1p.value w x ^ 2 ∂mu ≤ I := by
    have hψ_sq : ∀ x, ψ x ^ 2 ≤ 1 := fun x ↦ by
      obtain ⟨h0, h1⟩ := hψr (mem_range_self x); nlinarith only [h0, h1]
    have hb := TauCeti.PDE.W1p.setIntegral_sq_mul_value_sq_le (Omega := U) w hψ_sq htsρ
      (Lp.memLp (W1p.value w)).integrable_sq (Eventually.of_forall fun _ ↦ le_rfl)
    have hset : (U : Set (EuclideanSpace ℝ ι)) ∩ Metric.ball x₀ ρ = Metric.ball x₀ ρ :=
      inter_eq_right.2 (Metric.ball_subset_ball hρR)
    rw [hset] at hb; exact hb
  have hgradz : ‖W1p.gradient z‖ ≤
      √(2 * (1 + A₁) * (2 * c) ^ 2 + 2 * A₂ * R ^ 2) / (ρ - r) * √I := by
    have hgap : 0 < ρ - r := sub_pos.2 hrρ
    have hgapR : ρ - r ≤ R := by linarith
    have hleib := W1p.norm_gradient_contDiffSMul_sq_le hψ hM hψM' hgradM' w
    have hcacc' := hcacc hψ hcpt htsR
    have h1le : 1 ≤ (R / (ρ - r)) ^ 2 := by
      have : 1 ≤ R / (ρ - r) := (one_le_div hgap).2 hgapR; nlinarith only [this]
    have hA2_le : 2 * A₂ * I ≤ 2 * A₂ * (R / (ρ - r)) ^ 2 * I := by
      calc 2 * A₂ * I = 2 * A₂ * 1 * I := by ring
        _ ≤ 2 * A₂ * (R / (ρ - r)) ^ 2 * I := by gcongr
    have hsq : ‖W1p.gradient z‖ ^ 2 ≤
        (√(2 * (1 + A₁) * (2 * c) ^ 2 + 2 * A₂ * R ^ 2) / (ρ - r) * √I) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hI0]
      have hcomb : ‖W1p.gradient z‖ ^ 2 ≤
          2 * (1 + A₁) * ((2 * c / (ρ - r)) ^ 2 * I) + 2 * A₂ * (R / (ρ - r)) ^ 2 * I := by
        have h1 : 2 * (1 + A₁) * ∫ x in Metric.ball x₀ R, ‖∇ ψ x‖ ^ 2 * W1p.value w x ^ 2 ∂mu ≤
            2 * (1 + A₁) * ((2 * c / (ρ - r)) ^ 2 * I) :=
          mul_le_mul_of_nonneg_left hgrad_term (by positivity)
        have h2 : 2 * A₂ * ∫ x in Metric.ball x₀ R, ψ x ^ 2 * W1p.value w x ^ 2 ∂mu ≤
            2 * A₂ * I := mul_le_mul_of_nonneg_left hval_term (by positivity)
        have hleib' : ‖W1p.gradient z‖ ^ 2 ≤
            2 * ∫ x in Metric.ball x₀ R, ψ x ^ 2 * ‖W1p.gradient w x‖ ^ 2 ∂mu +
              2 * ∫ x in Metric.ball x₀ R, ‖∇ ψ x‖ ^ 2 * W1p.value w x ^ 2 ∂mu := hleib
        linarith only [hleib', hcacc', h1, h2, hA2_le]
      refine hcomb.trans_eq ?_; field_simp
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  have hsob := W1p.eLpNorm_value_le_mul_rpow_mul_enorm_gradient_of_eq_ball (mu := mu) (Omega := U)
    ENNReal.ofNat_ne_top hR Opens.coe_mk hq2 (δ := δ)
    (by rw [ENNReal.toReal_ofNat]
        change (2 : ℝ)⁻¹ - (4 * n / (2 * n - 1))⁻¹ = (4 * n)⁻¹
        have hn2 : 2 * n - 1 ≠ 0 := by linarith
        field_simp; ring)
    (by rwa [finrank_euclideanSpace]) hz
  rw [finrank_euclideanSpace] at hsob
  have hwr : eLpNorm (W1p.value w) q (mu.restrict (Metric.ball x₀ r)) ≤
      eLpNorm (W1p.value z) q (mu.restrict U) := by
    have hrR : Metric.ball x₀ r ⊆ Metric.ball x₀ R := Metric.ball_subset_ball (hrρ.le.trans hρR)
    calc eLpNorm (W1p.value w) q (mu.restrict (Metric.ball x₀ r))
        = eLpNorm (W1p.value z) q (mu.restrict (Metric.ball x₀ r)) := by
          refine eLpNorm_congr_ae ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hrR
            (W1p.value_contDiffSMul_ae hψ hM hψM' hgradM' w),
            ae_restrict_mem measurableSet_ball] with x hx hxr
          rw [hx, hψ1 (Metric.ball_subset_closedBall hxr), Pi.one_apply, one_smul]
      _ ≤ _ := eLpNorm_mono_measure _ (Measure.restrict_mono hrR le_rfl)
  have hw2 : eLpNorm (W1p.value w) 2 (mu.restrict (Metric.ball x₀ ρ)) = ENNReal.ofReal √I := by
    have hmem : MemLp (W1p.value w) 2 (mu.restrict (Metric.ball x₀ ρ)) :=
      (Lp.memLp (W1p.value w)).mono_measure
        (Measure.restrict_mono (Metric.ball_subset_ball hρR) le_rfl)
    rw [← ENNReal.ofReal_toReal hmem.eLpNorm_lt_top.ne, toReal_eLpNorm,
      lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
        ((Lp.aestronglyMeasurable (W1p.value w)).mono_measure
          (Measure.restrict_mono (Metric.ball_subset_ball hρR) le_rfl))]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, Real.sqrt_eq_rpow,
      one_div, I]
  calc eLpNorm (W1p.value w) q (mu.restrict (Metric.ball x₀ r))
      ≤ ENNReal.ofReal (K * R ^ (1 - n * δ)) * ‖W1p.gradient z‖ₑ := hwr.trans hsob
    _ ≤ ENNReal.ofReal (K * R ^ (1 - n * δ)) *
          ENNReal.ofReal (√(2 * (1 + A₁) * (2 * c) ^ 2 + 2 * A₂ * R ^ 2) / (ρ - r) * √I) := by
        gcongr; rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hgradz
    _ = ENNReal.ofReal (K * R ^ (1 - n * δ) *
          √(2 * (1 + A₁) * (2 * c) ^ 2 + 2 * A₂ * R ^ 2) / (ρ - r)) *
        eLpNorm (W1p.value w) 2 (mu.restrict (Metric.ball x₀ ρ)) := by
        rw [hw2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by
          have : 0 < ρ - r := sub_pos.2 hrρ; positivity)]
        congr 1; ring

omit [mu.IsAddHaarMeasure] in
private theorem eLpNorm_rpow_step_of_eLpNorm_le {f : EuclideanSpace ℝ ι → ℝ}
    {x₀ : EuclideanSpace ℝ ι} {r ρ p S : ℝ} {q : ℝ≥0} (hp : 0 < p) (hS : 0 ≤ S)
    (hf_meas : AEStronglyMeasurable f (mu.restrict (Metric.ball x₀ ρ)))
    (hf0 : ∀ᵐ x ∂mu.restrict (Metric.ball x₀ ρ), 0 ≤ f x) (hrρ : r ≤ ρ)
    (h : eLpNorm (fun x ↦ f x ^ (p / 2)) q (mu.restrict (Metric.ball x₀ r)) ≤
      ENNReal.ofReal S * eLpNorm (fun x ↦ f x ^ (p / 2)) 2 (mu.restrict (Metric.ball x₀ ρ))) :
    eLpNorm f (ENNReal.ofReal ((q : ℝ) / 2 * p)) (mu.restrict (Metric.ball x₀ r)) ≤
      ENNReal.ofReal (S ^ (2 / p)) *
        eLpNorm f (ENNReal.ofReal p) (mu.restrict (Metric.ball x₀ ρ)) := by
  have hconv : ∀ {t : ℝ≥0∞} {s : ℝ}, s ≤ ρ →
      eLpNorm (fun x ↦ f x ^ (p / 2)) t (mu.restrict (Metric.ball x₀ s)) =
        eLpNorm f (t * ENNReal.ofReal (p / 2)) (mu.restrict (Metric.ball x₀ s)) ^ (p / 2) := by
    intro t s hs
    have hsub := Metric.ball_subset_ball (x := x₀) hs
    rw [← eLpNorm_norm_rpow _ (hf_meas.mono_measure (Measure.restrict_mono hsub le_rfl))
      (by positivity)]
    exact eLpNorm_congr_ae ((ae_restrict_of_ae_restrict_of_subset hsub hf0).mono fun _ hx ↦ by
      dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg hx])
  rw [hconv hrρ, hconv le_rfl] at h
  have hq' : (q : ℝ≥0∞) * ENNReal.ofReal (p / 2) = ENNReal.ofReal ((q : ℝ) / 2 * p) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg q)]; ring_nf
  have h2' : (2 : ℝ≥0∞) * ENNReal.ofReal (p / 2) = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]; ring_nf
  rw [hq', h2'] at h
  have hpow := ENNReal.rpow_le_rpow h (by positivity : 0 ≤ 2 / p)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    ENNReal.ofReal_rpow_of_nonneg hS (by positivity), show p / 2 * (2 / p) = 1 by field_simp,
    ENNReal.rpow_one, ENNReal.rpow_one] at hpow
  exact hpow

end MoserEngine

/-! ### Local boundedness of nonnegative weak subsolutions with drift -/

section SubsolutionBoundedness

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure]

/-- Truncated-power monotone-convergence step for nonnegative weak subsolutions (`γ > 0`). -/
private theorem subsol_truncPower_eLpNorm_step [Nonempty ι] {x₀ : EuclideanSpace ℝ ι}
    {r ρ R lam Lam beta delta γ S : ℝ} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b d : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {uU : W1p mu ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ 2} {f : EuclideanSpace ℝ ι → ℝ}
    (hU_ell : TauCeti.PDE.UniformlyEllipticOn (Metric.ball x₀ R) a lam Lam)
    (haU : AEStronglyMeasurable a (mu.restrict (Metric.ball x₀ R)))
    (hbU : AEStronglyMeasurable b (mu.restrict (Metric.ball x₀ R)))
    (hdU : AEStronglyMeasurable d (mu.restrict (Metric.ball x₀ R)))
    (hbU' : ∀ x ∈ Metric.ball x₀ R, ‖b x‖ ≤ beta)
    (hdU' : ∀ x ∈ Metric.ball x₀ R, ‖d x‖ ≤ delta)
    (huU0 : ∀ᵐ x ∂mu.restrict (Metric.ball x₀ R), 0 ≤ W1p.value uU x)
    (huU_sub : ∀ v : W1p0 mu ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ 2,
      (∀ᵐ x ∂mu.restrict (Metric.ball x₀ R),
        0 ≤ W1p.value (v : W1p mu ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ 2) x) →
        driftEnergyForm a b d uU (v : W1p mu ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ 2) ≤ 0)
    (hf_eq : W1p.value uU =ᵐ[mu.restrict (Metric.ball x₀ R)] f)
    (hf_meas : AEStronglyMeasurable f (mu.restrict (Metric.ball x₀ r)))
    (hγ : 0 < γ) (hS0 : 0 ≤ S) (hrρ : r < ρ) (hρR : ρ ≤ R)
    (hstep_w : ∀ (w : W1p mu ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ 2),
      (∀ {ψ : EuclideanSpace ℝ ι → ℝ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ Metric.ball x₀ R →
        ∫ x in Metric.ball x₀ R, ψ x ^ 2 * ‖W1p.gradient w x‖ ^ 2 ∂mu ≤
          (8 * (Lam / lam) ^ 2 + 1) *
            ∫ x in Metric.ball x₀ R, ‖∇ ψ x‖ ^ 2 * W1p.value w x ^ 2 ∂mu
          + (8 * (γ / 2 + 1) ^ 2 * ((beta / lam) ^ 2 + (delta / lam) ^ 2)) *
            ∫ x in Metric.ball x₀ R, ψ x ^ 2 * W1p.value w x ^ 2 ∂mu) →
      eLpNorm (W1p.value w) (sobolevExp ι) (mu.restrict (Metric.ball x₀ r)) ≤
        ENNReal.ofReal S * eLpNorm (W1p.value w) 2 (mu.restrict (Metric.ball x₀ ρ))) :
    eLpNorm (fun x ↦ f x ^ (γ / 2 + 1)) (sobolevExp ι) (mu.restrict (Metric.ball x₀ r)) ≤
      ENNReal.ofReal S *
        eLpNorm (fun x ↦ f x ^ (γ / 2 + 1)) 2 (mu.restrict (Metric.ball x₀ ρ)) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 Fintype.card_pos
  set q : ℝ≥0 := sobolevExp ι
  have hq_pos : 0 < (q : ℝ) := div_pos (by positivity) (by linarith)
  set cγ : ℝ := Real.sqrt (γ + 1) / (γ / 2 + 1)
  have hcγ : 0 < cγ := by positivity
  have hf0 : ∀ᵐ x ∂mu.restrict (Metric.ball x₀ R), 0 ≤ f x := by
    filter_upwards [hf_eq, huU0] with x h1 h2; rwa [← h1]
  have htrunc : ∀ m : ℕ,
      ∫⁻ x in Metric.ball x₀ r, ‖truncPowerW γ ((m : ℝ) + 1) (f x)‖ₑ ^ (q : ℝ) ∂mu ≤
        (ENNReal.ofReal (S * cγ) *
          eLpNorm (fun x ↦ f x ^ (γ / 2 + 1)) 2 (mu.restrict (Metric.ball x₀ ρ))) ^ (q : ℝ) := by
    intro m
    have hMm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    let wm := W1p.contDiffComp (by norm_num) (contDiff_truncPowerW hγ hMm)
      (nnnorm_deriv_truncPowerW_le hγ hMm) (truncPowerW_zero γ ((m : ℝ) + 1)) uU
    have hwm_val : W1p.value wm =ᵐ[mu.restrict (Metric.ball x₀ R)]
        fun x ↦ truncPowerW γ ((m : ℝ) + 1) (f x) := by
      filter_upwards [W1p.value_contDiffComp_ae (by norm_num) (contDiff_truncPowerW hγ hMm)
        (nnnorm_deriv_truncPowerW_le hγ hMm) (truncPowerW_zero γ ((m : ℝ) + 1)) uU,
        hf_eq] with x h1 h2; rw [h1, h2]
    have hs := hstep_w wm fun hψ hcpt hts ↦
      setIntegral_sq_mul_norm_gradient_truncPowerW_sq_le_drift hU_ell haU hbU hdU hbU' hdU'
        huU0 huU_sub hγ hMm hψ hcpt hts
    have hr_eq : eLpNorm (W1p.value wm) q (mu.restrict (Metric.ball x₀ r)) =
        eLpNorm (fun x ↦ truncPowerW γ ((m : ℝ) + 1) (f x)) q (mu.restrict (Metric.ball x₀ r)) :=
      eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset
        (Metric.ball_subset_ball (hrρ.le.trans hρR)) hwm_val)
    have hρ_eq : eLpNorm (W1p.value wm) 2 (mu.restrict (Metric.ball x₀ ρ)) =
        eLpNorm (fun x ↦ truncPowerW γ ((m : ℝ) + 1) (f x)) 2 (mu.restrict (Metric.ball x₀ ρ)) :=
      eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball hρR) hwm_val)
    have hρ_meas : AEStronglyMeasurable (fun x ↦ truncPowerW γ ((m : ℝ) + 1) (f x))
        (mu.restrict (Metric.ball x₀ ρ)) :=
      ((Lp.aestronglyMeasurable (W1p.value wm)).mono_measure
        (Measure.restrict_mono (Metric.ball_subset_ball hρR) le_rfl)).congr
        (ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball hρR) hwm_val)
    have hρ_le : eLpNorm (W1p.value wm) 2 (mu.restrict (Metric.ball x₀ ρ)) ≤
        ENNReal.ofReal cγ *
          eLpNorm (fun x ↦ f x ^ (γ / 2 + 1)) 2 (mu.restrict (Metric.ball x₀ ρ)) := by
      rw [hρ_eq]
      have h1 : eLpNorm (fun x ↦ truncPowerW γ ((m : ℝ) + 1) (f x)) 2
            (mu.restrict (Metric.ball x₀ ρ)) ≤
          eLpNorm (cγ • fun x ↦ f x ^ (γ / 2 + 1)) 2 (mu.restrict (Metric.ball x₀ ρ)) := by
        refine eLpNorm_mono_ae hρ_meas ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball hρR) hf0]
          with x hx
        rw [Pi.smul_apply, smul_eq_mul, Real.norm_of_nonneg (truncPowerW_nonneg hγ hMm _),
          Real.norm_of_nonneg (by positivity)]
        exact truncPowerW_le_rpow hγ hMm hx
      refine h1.trans_eq ?_
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hcγ.le]
    have hle_m : eLpNorm (fun x ↦ truncPowerW γ ((m : ℝ) + 1) (f x)) q
          (mu.restrict (Metric.ball x₀ r)) ≤
        ENNReal.ofReal (S * cγ) *
          eLpNorm (fun x ↦ f x ^ (γ / 2 + 1)) 2 (mu.restrict (Metric.ball x₀ ρ)) := by
      rw [← hr_eq]
      refine hs.trans ((mul_le_mul_right hρ_le _).trans_eq ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_mul hS0]
    have hm_meas : AEStronglyMeasurable (fun x ↦ truncPowerW γ ((m : ℝ) + 1) (f x))
        (mu.restrict (Metric.ball x₀ r)) :=
      (contDiff_truncPowerW hγ hMm).continuous.comp_aestronglyMeasurable hf_meas
    have hpow_m := ENNReal.rpow_le_rpow hle_m hq_pos.le
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast hq_pos.ne')
      ENNReal.coe_ne_top hm_meas, ENNReal.coe_toReal, ← ENNReal.rpow_mul,
      one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one] at hpow_m
    exact hpow_m
  have hf_r0 : ∀ᵐ x ∂mu.restrict (Metric.ball x₀ r), 0 ≤ f x :=
    ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball (hrρ.le.trans hρR)) hf0
  have hF_meas : ∀ m : ℕ, AEMeasurable (fun x ↦
      ‖truncPowerW γ ((m : ℝ) + 1) (f x)‖ₑ ^ (q : ℝ)) (mu.restrict (Metric.ball x₀ r)) := fun m ↦
    (((contDiff_truncPowerW hγ
      (by positivity : (0 : ℝ) < (m : ℝ) + 1)).continuous.measurable.comp_aemeasurable
      hf_meas.aemeasurable).eNorm).pow_const _
  have hF_mono : ∀ᵐ x ∂mu.restrict (Metric.ball x₀ r),
      Monotone fun m : ℕ ↦ ‖truncPowerW γ ((m : ℝ) + 1) (f x)‖ₑ ^ (q : ℝ) :=
    hf_r0.mono fun x hx m₁ m₂ hm ↦ ENNReal.rpow_le_rpow
      (by rw [Real.eNorm_eq_ofReal (truncPowerW_nonneg hγ (by positivity) _),
              Real.eNorm_eq_ofReal (truncPowerW_nonneg hγ (by positivity) _)]
          exact ENNReal.ofReal_le_ofReal (truncPowerW_mono_cutoff hγ (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hm 1) hx)) hq_pos.le
  have hF_sup : ∀ᵐ x ∂mu.restrict (Metric.ball x₀ r),
      (⨆ m : ℕ, ‖truncPowerW γ ((m : ℝ) + 1) (f x)‖ₑ ^ (q : ℝ)) =
        ‖cγ * f x ^ (γ / 2 + 1)‖ₑ ^ (q : ℝ) :=
    hf_r0.mono fun x hx ↦ le_antisymm
      (iSup_le fun m ↦ ENNReal.rpow_le_rpow (by
        rw [Real.eNorm_eq_ofReal (truncPowerW_nonneg hγ (by positivity) _),
          Real.eNorm_eq_ofReal (by positivity)]
        exact ENNReal.ofReal_le_ofReal (truncPowerW_le_rpow hγ (by positivity) hx)) hq_pos.le)
      (le_iSup_of_le ⌈f x⌉₊ <| le_of_eq <| by
        have hle : f x ≤ (⌈f x⌉₊ : ℝ) + 1 := (Nat.le_ceil _).trans (by linarith)
        simp only [cγ]; rw [truncPowerW_of_le hγ hx hle])
  have hlim : ∫⁻ x in Metric.ball x₀ r, ‖cγ * f x ^ (γ / 2 + 1)‖ₑ ^ (q : ℝ) ∂mu ≤
      (ENNReal.ofReal (S * cγ) *
        eLpNorm (fun x ↦ f x ^ (γ / 2 + 1)) 2 (mu.restrict (Metric.ball x₀ ρ))) ^ (q : ℝ) := by
    rw [← lintegral_congr_ae hF_sup, lintegral_iSup' hF_meas hF_mono]
    exact iSup_le htrunc
  have hlim_meas : AEStronglyMeasurable (fun x ↦ cγ * f x ^ (γ / 2 + 1))
      (mu.restrict (Metric.ball x₀ r)) :=
    (continuous_const.mul (continuous_id.rpow_const fun _ ↦
      Or.inr (by positivity))).comp_aestronglyMeasurable hf_meas
  have hlhs_eq : eLpNorm (fun x ↦ cγ * f x ^ (γ / 2 + 1)) q (mu.restrict (Metric.ball x₀ r)) =
      (∫⁻ x in Metric.ball x₀ r, ‖cγ * f x ^ (γ / 2 + 1)‖ₑ ^ (q : ℝ) ∂mu) ^ (1 / (q : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast hq_pos.ne')
      ENNReal.coe_ne_top hlim_meas, ENNReal.coe_toReal]
  have hroot := ENNReal.rpow_le_rpow hlim (one_div_nonneg.2 hq_pos.le)
  rw [← hlhs_eq, ← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one] at hroot
  have hcγ_lhs : eLpNorm (fun x ↦ cγ * f x ^ (γ / 2 + 1)) q (mu.restrict (Metric.ball x₀ r)) =
      ENNReal.ofReal cγ *
        eLpNorm (fun x ↦ f x ^ (γ / 2 + 1)) q (mu.restrict (Metric.ball x₀ r)) := by
    simpa only [Pi.smul_def, smul_eq_mul, Real.eNorm_eq_ofReal hcγ.le] using
      eLpNorm_const_smul cγ (fun x ↦ f x ^ (γ / 2 + 1)) q (mu.restrict (Metric.ball x₀ r))
  rw [hcγ_lhs, mul_comm S cγ, ENNReal.ofReal_mul hcγ.le, mul_assoc] at hroot
  exact (ENNReal.mul_le_mul_iff_right (by simp [hcγ]) ENNReal.ofReal_ne_top).1 hroot

/-- **Moser's $L^2 \to L^\infty$ local boundedness for nonnegative weak subsolutions with both
drifts.** For uniformly elliptic `a` (`0 < λ ≤ Λ`), bounded measurable drifts `‖b‖ ≤ β`,
`‖d‖ ≤ δ` with `(β + δ) R / λ ≤ B`, and any nonnegative weak subsolution `u ∈ H¹(Ω)` of
`driftEnergyForm a b d`, `u ≤ D √(⨍_{B(x₀, R)} u²)` almost everywhere on `B(x₀, R/2)`. -/
theorem exists_ae_value_le_mul_sqrt_setAverage_drift [Nonempty ι] {lam Lam B : ℝ}
    (hB : 0 ≤ B) :
    ∃ D : ℝ, 0 < D ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b d : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {beta delta : ℝ} {u : W1p mu Omega 2} {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      TauCeti.PDE.UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable d (mu.restrict Omega) →
      (∀ x ∈ Omega, ‖b x‖ ≤ beta) → (∀ x ∈ Omega, ‖d x‖ ≤ delta) →
      0 < R → (beta + delta) * R / lam ≤ B →
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value u x) →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          driftEnergyForm a b d u (v : W1p mu Omega 2) ≤ 0) →
      Metric.ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∀ᵐ x ∂mu.restrict (Metric.ball x₀ (R / 2)),
        W1p.value u x ≤ D * √(⨍ y in Metric.ball x₀ R, W1p.value u y ^ 2 ∂mu) := by
  obtain ⟨K, c, hK, hc0, hsob⟩ := exists_sobolev_caccioppoli_step_on_ball (mu := mu)
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 Fintype.card_pos
  set χ : ℝ := 2 * n / (2 * n - 1)
  have hχ : 1 < χ := by simp only [χ]; rw [one_lt_div (by linarith)]; linarith
  have hχ0 : 0 < χ := zero_lt_one.trans hχ
  set C₀ : ℝ := √(2 * (2 + 8 * (Lam / lam) ^ 2) * (2 * c) ^ 2) + 4 * B
  have hC₀0 : 0 ≤ C₀ := by positivity
  set A : ℝ := max (4 * K * C₀) 1
  set Γ : ℝ := 2 * χ
  have hA : 1 ≤ A := le_max_right _ _
  have hΓ : 1 ≤ Γ := by simp only [Γ]; linarith
  set vol := mu.real (Metric.ball (0 : EuclideanSpace ℝ ι) 1)
  have hvol₁ : 0 < vol := measureReal_unitBall_pos (mu := mu)
  refine ⟨A ^ (2 / (2 * (1 - χ⁻¹))) * Γ ^ (2 / (2 * (1 - χ⁻¹) ^ 2)) * vol ^ (2 : ℝ)⁻¹,
    by positivity, ?_⟩
  intro Omega a b d beta delta u x₀ R h ha hb hd hb_bound hd_bound hR hdrift hu0 hu hball
  have hlam := h.pos
  have hx₀ : x₀ ∈ Omega := hball (Metric.mem_ball_self hR)
  have hbeta0 : 0 ≤ beta := (norm_nonneg _).trans (hb_bound x₀ hx₀)
  have hdelta0 : 0 ≤ delta := (norm_nonneg _).trans (hd_bound x₀ hx₀)
  have hbdR : ((beta / lam) ^ 2 + (delta / lam) ^ 2) * R ^ 2 ≤ B ^ 2 := by
    have h1 : ((beta / lam) ^ 2 + (delta / lam) ^ 2) * R ^ 2 ≤ ((beta + delta) * R / lam) ^ 2 := by
      have : ((beta + delta) * R / lam) ^ 2 - ((beta / lam) ^ 2 + (delta / lam) ^ 2) * R ^ 2 =
          2 * (beta * delta) * (R / lam) ^ 2 := by field_simp; ring
      have : 0 ≤ 2 * (beta * delta) * (R / lam) ^ 2 := by positivity
      linarith
    exact h1.trans (pow_le_pow_left₀ (by positivity) hdrift 2)
  let U : Opens (EuclideanSpace ℝ ι) := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩
  have hU : U ≤ Omega := hball
  have hmono : mu.restrict U ≤ mu.restrict Omega := Measure.restrict_mono hball le_rfl
  set uU := W1p.restrictL hU u
  have huU_val : W1p.value uU =ᵐ[mu.restrict (Metric.ball x₀ R)] W1p.value u :=
    W1p.value_restrictL_ae hU u
  have huU0 : ∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value uU x := by
    filter_upwards [huU_val, ae_restrict_of_ae_restrict_of_subset hball hu0] with x h1 h2; rwa [h1]
  have huU_sub := driftEnergyForm_restrictL_nonpos hU hu
  have hU_ell := h.mono_set hball
  have haU := ha.mono_measure hmono; have hbU := hb.mono_measure hmono
  have hdU := hd.mono_measure hmono
  have hbU' : ∀ x ∈ U, ‖b x‖ ≤ beta := fun x hx ↦ hb_bound x (hball hx)
  have hdU' : ∀ x ∈ U, ‖d x‖ ≤ delta := fun x hx ↦ hd_bound x (hball hx)
  set q : ℝ≥0 := sobolevExp ι
  have hq2 : (q : ℝ) / 2 = χ := by change 4 * n / (2 * n - 1) / 2 = 2 * n / (2 * n - 1); ring
  have hδ_eq : (χ - 1) / (2 * χ) = (4 * n)⁻¹ := by
    have hn2 : 2 * n - 1 ≠ 0 := by linarith
    have hn0 : n ≠ 0 := by linarith
    simp only [χ]; field_simp; ring
  have hstep : ∀ k : ℕ,
      eLpNorm (W1p.value u) (ENNReal.ofReal (2 * χ ^ (k + 1)))
          (mu.restrict (Metric.ball x₀ (R * (1 / 2 + (1 / 2 : ℝ) ^ (k + 2))))) ≤
        ENNReal.ofReal ((A * Γ ^ k * R ^ (-(n * ((χ - 1) / (2 * χ))))) ^ (2 / (2 * χ ^ k))) *
        eLpNorm (W1p.value u) (ENNReal.ofReal (2 * χ ^ k))
          (mu.restrict (Metric.ball x₀ (R * (1 / 2 + (1 / 2 : ℝ) ^ (k + 1))))) := fun k ↦ by
    set pk := 2 * χ ^ k
    set rk := R * (1 / 2 + (1 / 2 : ℝ) ^ (k + 2))
    set ρk := R * (1 / 2 + (1 / 2 : ℝ) ^ (k + 1))
    have hpk : 0 < pk := by positivity
    have hrk : 0 < rk := by positivity
    have hgap : ρk - rk = R / 2 ^ (k + 2) := by simp only [rk, ρk, one_div, inv_pow, pow_succ]; ring
    have hrρ : rk < ρk := by linarith [show 0 < R / 2 ^ (k + 2) by positivity]
    have hρR : ρk ≤ R := by
      have : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by
        simpa using pow_le_pow_of_le_one (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)
          (Nat.succ_pos k)
      simp only [ρk]; nlinarith only [hR, this]
    have hS_bound : K * R ^ (1 - n * (4 * n)⁻¹) *
        √(2 * (1 + (8 * (Lam / lam) ^ 2 + 1)) * (2 * c) ^ 2 +
          2 * (8 * (pk / 2) ^ 2 * ((beta / lam) ^ 2 + (delta / lam) ^ 2)) * R ^ 2) / (ρk - rk) ≤
        A * Γ ^ k * R ^ (-(n * ((χ - 1) / (2 * χ)))) := by
      have h1pk : 1 ≤ pk / 2 := by
        simp only [pk]; rw [mul_div_cancel_left₀ _ two_ne_zero]; exact one_le_pow₀ hχ.le
      have hrad : √(2 * (1 + (8 * (Lam / lam) ^ 2 + 1)) * (2 * c) ^ 2 +
          2 * (8 * (pk / 2) ^ 2 * ((beta / lam) ^ 2 + (delta / lam) ^ 2)) * R ^ 2) ≤
          C₀ * (pk / 2) := by
        have hC₀_sq : 2 * (2 + 8 * (Lam / lam) ^ 2) * (2 * c) ^ 2 + 16 * B ^ 2 ≤ C₀ ^ 2 := by
          have hsq' : √(2 * (2 + 8 * (Lam / lam) ^ 2) * (2 * c) ^ 2) ^ 2 =
              2 * (2 + 8 * (Lam / lam) ^ 2) * (2 * c) ^ 2 := Real.sq_sqrt (by positivity)
          have hnn : 0 ≤ √(2 * (2 + 8 * (Lam / lam) ^ 2) * (2 * c) ^ 2) := Real.sqrt_nonneg _
          have hdef : C₀ = √(2 * (2 + 8 * (Lam / lam) ^ 2) * (2 * c) ^ 2) + 4 * B := rfl
          nlinarith only [hsq', hnn, hB, hdef]
        have hsq : 2 * (1 + (8 * (Lam / lam) ^ 2 + 1)) * (2 * c) ^ 2 +
            2 * (8 * (pk / 2) ^ 2 * ((beta / lam) ^ 2 + (delta / lam) ^ 2)) * R ^ 2 ≤
            (C₀ * (pk / 2)) ^ 2 := by
          have h1sq : 1 ≤ (pk / 2) ^ 2 := by nlinarith only [h1pk]
          have h2le : 2 * (8 * (pk / 2) ^ 2 * ((beta / lam) ^ 2 + (delta / lam) ^ 2)) * R ^ 2 ≤
              16 * B ^ 2 * (pk / 2) ^ 2 := by
            have := mul_le_mul_of_nonneg_left hbdR (show 0 ≤ 16 * (pk / 2) ^ 2 by positivity)
            linarith only [this]
          have h3le : 2 * (2 + 8 * (Lam / lam) ^ 2) * (2 * c) ^ 2 ≤
              2 * (2 + 8 * (Lam / lam) ^ 2) * (2 * c) ^ 2 * (pk / 2) ^ 2 :=
            le_mul_of_one_le_right (by positivity) h1sq
          have h4le : (2 * (2 + 8 * (Lam / lam) ^ 2) * (2 * c) ^ 2 + 16 * B ^ 2) * (pk / 2) ^ 2 ≤
              C₀ ^ 2 * (pk / 2) ^ 2 := mul_le_mul_of_nonneg_right hC₀_sq (sq_nonneg _)
          rw [mul_pow]
          linarith only [h2le, h3le, h4le]
        exact (Real.sqrt_le_iff).2 ⟨by positivity, hsq⟩
      calc K * R ^ (1 - n * (4 * n)⁻¹) *
            √(2 * (1 + (8 * (Lam / lam) ^ 2 + 1)) * (2 * c) ^ 2 +
              2 * (8 * (pk / 2) ^ 2 * ((beta / lam) ^ 2 + (delta / lam) ^ 2)) * R ^ 2) / (ρk - rk)
          ≤ K * R ^ (1 - n * (4 * n)⁻¹) * (C₀ * (pk / 2)) / (R / 2 ^ (k + 2)) := by
            rw [hgap]; gcongr
        _ = (4 * K * C₀) * (2 * χ) ^ k * R ^ (-(n * (4 * n)⁻¹)) := by
            rw [Real.rpow_sub hR, Real.rpow_one, Real.rpow_neg hR.le, mul_pow]
            simp only [pk, pow_succ]; field_simp; ring
        _ ≤ A * Γ ^ k * R ^ (-(n * ((χ - 1) / (2 * χ)))) := by
            rw [hδ_eq]; gcongr; exact le_max_left _ _
    have hcore : eLpNorm (fun x ↦ W1p.value u x ^ (pk / 2)) q (mu.restrict (Metric.ball x₀ rk)) ≤
        ENNReal.ofReal (A * Γ ^ k * R ^ (-(n * ((χ - 1) / (2 * χ))))) *
        eLpNorm (fun x ↦ W1p.value u x ^ (pk / 2)) 2 (mu.restrict (Metric.ball x₀ ρk)) := by
      cases k with
      | zero =>
        have hpk0 : pk / 2 = 1 := by simp [pk]
        have hs0 := hsob (by positivity) (by positivity) hrk hrρ hρR uU fun hψ hcpt hts ↦
          setIntegral_sq_mul_norm_gradient_sq_le_drift_of_nonpos hU_ell haU hbU hdU hbU' hdU'
            huU0 huU_sub hψ hcpt hts
        have hr_eq : eLpNorm (fun x ↦ W1p.value u x ^ (pk / 2)) q
            (mu.restrict (Metric.ball x₀ rk)) =
            eLpNorm (W1p.value uU) q (mu.restrict (Metric.ball x₀ rk)) :=
          eLpNorm_congr_ae ((ae_restrict_of_ae_restrict_of_subset
            (Metric.ball_subset_ball (hrρ.le.trans hρR)) huU_val).mono fun _ hx ↦ by
              dsimp only; rw [hpk0, Real.rpow_one, hx])
        have hρ_eq : eLpNorm (fun x ↦ W1p.value u x ^ (pk / 2)) 2
            (mu.restrict (Metric.ball x₀ ρk)) =
            eLpNorm (W1p.value uU) 2 (mu.restrict (Metric.ball x₀ ρk)) :=
          eLpNorm_congr_ae ((ae_restrict_of_ae_restrict_of_subset
            (Metric.ball_subset_ball hρR) huU_val).mono fun _ hx ↦ by
              dsimp only; rw [hpk0, Real.rpow_one, hx])
        rw [hr_eq, hρ_eq]
        refine hs0.trans ?_; gcongr
        simpa only [hpk0, one_pow, mul_one] using hS_bound
      | succ k' =>
        set γ : ℝ := pk - 2
        have hγ : 0 < γ := by
          have : 1 < χ ^ (k' + 1) := one_lt_pow₀ hχ (Nat.succ_ne_zero k')
          simp only [γ, pk]; linarith
        have hγ_half : γ / 2 + 1 = pk / 2 := by simp only [γ]; ring
        rw [← hγ_half]
        refine subsol_truncPower_eLpNorm_step hU_ell haU hbU hdU hbU' hdU' huU0 huU_sub huU_val
          ((Lp.aestronglyMeasurable (W1p.value u)).mono_measure
            (Measure.restrict_mono ((Metric.ball_subset_ball (hrρ.le.trans hρR)).trans hball)
              le_rfl))
          hγ (by positivity) hrρ hρR fun w hcacc ↦ ?_
        have hs := hsob (by positivity) (by positivity) hrk hrρ hρR w hcacc
        rw [hγ_half] at hs
        exact hs.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hS_bound) _)
    have hfinal := eLpNorm_rpow_step_of_eLpNorm_le hpk (by positivity)
      ((Lp.aestronglyMeasurable (W1p.value u)).mono_measure
        (Measure.restrict_mono ((Metric.ball_subset_ball hρR).trans hball) le_rfl))
      (ae_restrict_of_ae_restrict_of_subset ((Metric.ball_subset_ball hρR).trans hball) hu0)
      hrρ.le hcore
    rwa [hq2, show χ * pk = 2 * χ ^ (k + 1) by simp only [pk, pow_succ]; ring] at hfinal
  have hae := ae_le_mul_setAverage_of_moser_step hχ zero_lt_two hA hΓ hR
    ((Lp.aestronglyMeasurable (W1p.value u)).mono_measure (Measure.restrict_mono hball le_rfl))
    (ae_restrict_of_ae_restrict_of_subset hball hu0)
    (by rw [ENNReal.ofReal_ofNat]
        exact ((Lp.memLp (W1p.value u)).mono_measure
          (Measure.restrict_mono hball le_rfl)).eLpNorm_lt_top.ne)
    hstep
  filter_upwards [hae] with x hx
  rw [Real.sqrt_eq_rpow, one_div]
  simpa only [vol, Real.rpow_two] using hx

omit [DecidableEq ι] in
private theorem radius_le_of_ball_subset_ball [Nonempty ι] {y x₀ : EuclideanSpace ℝ ι} {s R : ℝ}
    (hs : 0 < s) (hsub : Metric.ball y s ⊆ Metric.ball x₀ R) : s ≤ R := by
  classical
  by_contra h
  have hlt : R < s := lt_of_not_ge h
  have hR : 0 < R := dist_nonneg.trans_lt (Metric.mem_ball.1 (hsub (Metric.mem_ball_self hs)))
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set e : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  set t := (s + R) / 2
  have ht0 : 0 < t := by simp only [t]; linarith
  have hts : t < s := by simp only [t]; linarith
  have h1 : y + t • e ∈ Metric.ball x₀ R := hsub (by simp [Metric.mem_ball, norm_smul, he,
    abs_of_pos ht0, hts])
  have h2 : y - t • e ∈ Metric.ball x₀ R := hsub (by simp [Metric.mem_ball, norm_smul, he,
    abs_of_pos ht0, hts])
  have hd : dist (y + t • e) (y - t • e) < 2 * R := by
    calc dist (y + t • e) (y - t • e) ≤ dist (y + t • e) x₀ + dist x₀ (y - t • e) :=
          dist_triangle _ _ _
      _ = dist (y + t • e) x₀ + dist (y - t • e) x₀ := by rw [dist_comm x₀]
      _ < R + R := add_lt_add (Metric.mem_ball.1 h1) (Metric.mem_ball.1 h2)
      _ = 2 * R := by ring
  have hd2 : dist (y + t • e) (y - t • e) = 2 * t := by
    rw [dist_eq_norm, show y + t • e - (y - t • e) = (2 * t) • e by module, norm_smul, he,
      mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have htR : R < t := by simp only [t]; linarith
  linarith

/-- **Moser's $L^\alpha \to L^\infty$ local boundedness ($0 < \alpha \le 2$) for nonnegative weak
subsolutions with both drifts.** Bootstraps `exists_ae_value_le_mul_sqrt_setAverage_drift` to any
exponent `0 < α ≤ 2` via `TauCeti.exists_ae_le_mul_rpow_mul_setIntegral_rpow_of_forall_ball`. -/
theorem exists_ae_value_le_mul_setAverage_rpow_rpow_inv_drift [Nonempty ι] {lam Lam B α : ℝ}
    (hB : 0 ≤ B) (hα : 0 < α) (hα2 : α ≤ 2) :
    ∃ D : ℝ, 0 < D ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b d : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {beta delta : ℝ} {u : W1p mu Omega 2} {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      TauCeti.PDE.UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable d (mu.restrict Omega) →
      (∀ x ∈ Omega, ‖b x‖ ≤ beta) → (∀ x ∈ Omega, ‖d x‖ ≤ delta) →
      0 < R → (beta + delta) * R / lam ≤ B →
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value u x) →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          driftEnergyForm a b d u (v : W1p mu Omega 2) ≤ 0) →
      Metric.ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∀ᵐ x ∂mu.restrict (Metric.ball x₀ (R / 2)),
        W1p.value u x ≤ D * (⨍ y in Metric.ball x₀ R, W1p.value u y ^ α ∂mu) ^ α⁻¹ := by
  obtain ⟨D₂, hD₂, hL2⟩ := exists_ae_value_le_mul_sqrt_setAverage_drift (mu := mu)
    (lam := lam) (Lam := Lam) hB
  set n : ℝ := (Fintype.card ι : ℝ)
  set vol := mu.real (Metric.ball (0 : EuclideanSpace ℝ ι) 1)
  have hvol₁ : 0 < vol := measureReal_unitBall_pos (mu := mu)
  obtain ⟨C, hC, hboot⟩ := TauCeti.exists_ae_le_mul_rpow_mul_setIntegral_rpow_of_forall_ball
    (mu := mu) (-n / 2) (D₂ * vol ^ (-(1 / 2 : ℝ))) hα hα2
  refine ⟨C * vol ^ α⁻¹, by positivity, ?_⟩
  intro Omega a b d beta delta u x₀ R h ha hb hd hb_bound hd_bound hR hdrift hu0 hu hball
  have hlam := h.pos
  have hx₀ : x₀ ∈ Omega := hball (Metric.mem_ball_self hR)
  have hbeta0 : 0 ≤ beta := (norm_nonneg _).trans (hb_bound x₀ hx₀)
  have hdelta0 : 0 ≤ delta := (norm_nonneg _).trans (hd_bound x₀ hx₀)
  set w : EuclideanSpace ℝ ι → ℝ := fun x ↦ max (W1p.value u x) 0
  have hwu : w =ᵐ[mu.restrict Omega] W1p.value u := hu0.mono fun _ hx ↦ max_eq_left hx
  have hw2 : MemLp w 2 (mu.restrict (Metric.ball x₀ R)) :=
    MemLp.ae_eq (ae_restrict_of_ae_restrict_of_subset hball hwu.symm)
      ((Lp.memLp (W1p.value u)).mono_measure (Measure.restrict_mono hball le_rfl))
  have hballs : ∀ y s, 0 < s → Metric.ball y s ⊆ Metric.ball x₀ R →
      ∀ᵐ x ∂mu.restrict (Metric.ball y (s / 2)),
        w x ≤ D₂ * vol ^ (-(1 / 2 : ℝ)) * s ^ (-n / 2) *
          √(∫ z in Metric.ball y s, w z ^ 2 ∂mu) := fun y s hs hsub ↦ by
    have hsR : s ≤ R := radius_le_of_ball_subset_ball hs hsub
    have hdrift_s : (beta + delta) * s / lam ≤ B :=
      ((div_le_div_iff_of_pos_right hlam).2
        (mul_le_mul_of_nonneg_left hsR (by positivity))).trans hdrift
    have hL2s := hL2 h ha hb hd hb_bound hd_bound hs hdrift_s hu0 hu (hsub.trans hball)
    have hhalf : Metric.ball y (s / 2) ⊆ Metric.ball y s := Metric.ball_subset_ball (by linarith)
    have hvol : mu.real (Metric.ball y s) = s ^ n * vol := by
      rw [Measure.addHaar_real_ball_of_pos mu y hs, finrank_euclideanSpace, ← Real.rpow_natCast]
    have hint_eq : ∫ z in Metric.ball y s, W1p.value u z ^ 2 ∂mu =
        ∫ z in Metric.ball y s, w z ^ 2 ∂mu :=
      integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset (hsub.trans hball) hwu).mono
        fun _ hx ↦ by dsimp only; rw [hx])
    filter_upwards [hL2s, ae_restrict_of_ae_restrict_of_subset ((hhalf.trans hsub).trans hball) hwu]
      with x hx hwx
    rw [← hwx, setAverage_eq, smul_eq_mul, hvol, hint_eq, Real.sqrt_mul (by positivity),
      Real.sqrt_eq_rpow ((s ^ n * vol)⁻¹), Real.inv_rpow (by positivity),
      Real.mul_rpow (by positivity) hvol₁.le, ← Real.rpow_mul hs.le, mul_inv,
      ← Real.rpow_neg hs.le, ← Real.rpow_neg hvol₁.le,
      show -(n * (1 / 2 : ℝ)) = -n / 2 by ring] at hx
    exact hx.trans_eq (by ring)
  have hres := hboot (fun _ ↦ le_max_right _ _) hw2 hballs
  have hvolR : mu.real (Metric.ball x₀ R) = R ^ n * vol := by
    rw [Measure.addHaar_real_ball_of_pos mu x₀ hR, finrank_euclideanSpace, ← Real.rpow_natCast]
  have hintα : ∫ y in Metric.ball x₀ R, max (W1p.value u y) 0 ^ α ∂mu =
      (R ^ n * vol) * ⨍ y in Metric.ball x₀ R, W1p.value u y ^ α ∂mu := by
    rw [← hvolR, ← smul_eq_mul, measure_smul_setAverage _ measure_ball_lt_top.ne]
    exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hball hwu).mono fun _ hx ↦ by
      dsimp only [w] at hx ⊢; rw [hx])
  have hhalfR : Metric.ball x₀ (R / 2) ⊆ Metric.ball x₀ R := Metric.ball_subset_ball (by linarith)
  filter_upwards [hres, ae_restrict_of_ae_restrict_of_subset (hhalfR.trans hball) hwu] with x hx hwx
  have hwx' : max (W1p.value u x) 0 = W1p.value u x := hwx
  rw [hwx', hintα, Real.mul_rpow (by positivity)
    (average_nonneg_of_ae ((ae_restrict_of_ae_restrict_of_subset hball hu0).mono fun _ h ↦
      Real.rpow_nonneg h α)), Real.mul_rpow (by positivity) hvol₁.le, ← Real.rpow_mul hR.le] at hx
  refine hx.trans_eq ?_
  have hR1 : R ^ (2 * (-n / 2) / α) * R ^ (n * α⁻¹) = 1 := by
    rw [← Real.rpow_add hR, show 2 * (-n / 2) / α + n * α⁻¹ = 0 by ring, Real.rpow_zero]
  linear_combination C * vol ^ α⁻¹ *
    (⨍ y in Metric.ball x₀ R, W1p.value u y ^ α ∂mu) ^ α⁻¹ * hR1

end SubsolutionBoundedness

/-! ### Negative-power Moser iteration for shifted nonnegative weak supersolutions -/

section SupersolutionNegativePowers

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure]

/-- **Negative-power Moser iteration for shifted nonnegative weak supersolutions with both
drifts.** For uniformly elliptic `a` (`0 < λ ≤ Λ`), bounded measurable drifts `‖b‖ ≤ β`,
`‖d‖ ≤ δ` with `(β + δ) R / λ ≤ B`, any exponent `p₀ > 0`, a nonnegative weak supersolution
`u ∈ H¹(Ω)` of `driftEnergyForm a b d`, and `w ∈ H¹(Ω)` with `0 < ε ≤ w`, `u ≤ w`, and
`∇w = ∇u` a.e., `w⁻¹ ≤ D (⨍_{B(x₀, R)} (w⁻¹)^{p₀})^{1/p₀}` almost everywhere on `B(x₀, R/2)`,
with `D > 0` independent of `ε`, `u`, `w`, and `R`. -/
theorem exists_ae_inv_value_le_mul_setAverage_inv_rpow_rpow_inv_drift [Nonempty ι]
    {lam Lam B p₀ : ℝ} (hB : 0 ≤ B) (hp₀ : 0 < p₀) :
    ∃ D : ℝ, 0 < D ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b d : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {beta delta : ℝ} {u w : W1p mu Omega 2} {ε : ℝ} {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      TauCeti.PDE.UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable d (mu.restrict Omega) →
      (∀ x ∈ Omega, ‖b x‖ ≤ beta) → (∀ x ∈ Omega, ‖d x‖ ≤ delta) →
      0 < R → (beta + delta) * R / lam ≤ B → 0 < ε →
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value u x) →
      (∀ᵐ x ∂mu.restrict Omega, W1p.value u x ≤ W1p.value w x) →
      (∀ᵐ x ∂mu.restrict Omega, ε ≤ W1p.value w x) →
      W1p.gradient w =ᵐ[mu.restrict Omega] W1p.gradient u →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          0 ≤ driftEnergyForm a b d u (v : W1p mu Omega 2)) →
      Metric.ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∀ᵐ x ∂mu.restrict (Metric.ball x₀ (R / 2)),
        (W1p.value w x)⁻¹ ≤ D * (⨍ y in Metric.ball x₀ R, (W1p.value w y)⁻¹ ^ p₀ ∂mu) ^ p₀⁻¹ := by
  obtain ⟨K, c, hK, hc0, hsob⟩ := exists_sobolev_caccioppoli_step_on_ball (mu := mu)
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 Fintype.card_pos
  set χ : ℝ := 2 * n / (2 * n - 1)
  have hχ : 1 < χ := by simp only [χ]; rw [one_lt_div (by linarith)]; linarith
  have hχ0 : 0 < χ := zero_lt_one.trans hχ
  set C₁ : ℝ := √(2 * (2 * (Lam / lam) ^ 2 + 2) * (2 * c) ^ 2) + 2 * B
  have hC₁0 : 0 ≤ C₁ := by positivity
  set A : ℝ := max (4 * K * C₁ * (1 + p₀)) 1
  set Γ : ℝ := 2 * χ
  have hA : 1 ≤ A := le_max_right _ _
  have hΓ : 1 ≤ Γ := by simp only [Γ]; linarith
  set vol := mu.real (Metric.ball (0 : EuclideanSpace ℝ ι) 1)
  have hvol₁ : 0 < vol := measureReal_unitBall_pos (mu := mu)
  refine ⟨A ^ (2 / (p₀ * (1 - χ⁻¹))) * Γ ^ (2 / (p₀ * (1 - χ⁻¹) ^ 2)) * vol ^ p₀⁻¹,
    by positivity, ?_⟩
  intro Omega a b d beta delta u w ε x₀ R h ha hb hd hb_bound hd_bound hR hdrift hε
    hu0 huw hεw hgw hu hball
  have hlam := h.pos
  have hx₀ : x₀ ∈ Omega := hball (Metric.mem_ball_self hR)
  have hbeta0 : 0 ≤ beta := (norm_nonneg _).trans (hb_bound x₀ hx₀)
  have hdelta0 : 0 ≤ delta := (norm_nonneg _).trans (hd_bound x₀ hx₀)
  have hbdR : ((beta / lam) ^ 2 + (delta / lam) ^ 2) * R ^ 2 ≤ B ^ 2 := by
    have h1 : ((beta / lam) ^ 2 + (delta / lam) ^ 2) * R ^ 2 ≤ ((beta + delta) * R / lam) ^ 2 := by
      have : ((beta + delta) * R / lam) ^ 2 - ((beta / lam) ^ 2 + (delta / lam) ^ 2) * R ^ 2 =
          2 * (beta * delta) * (R / lam) ^ 2 := by field_simp; ring
      have : 0 ≤ 2 * (beta * delta) * (R / lam) ^ 2 := by positivity
      linarith
    exact h1.trans (pow_le_pow_left₀ (by positivity) hdrift 2)
  let U : Opens (EuclideanSpace ℝ ι) := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩
  have hU : U ≤ Omega := hball
  have hmono : mu.restrict U ≤ mu.restrict Omega := Measure.restrict_mono hball le_rfl
  set uU := W1p.restrictL hU u; set wU := W1p.restrictL hU w
  have huU_val : W1p.value uU =ᵐ[mu.restrict (Metric.ball x₀ R)] W1p.value u :=
    W1p.value_restrictL_ae hU u
  have hwU_val : W1p.value wU =ᵐ[mu.restrict (Metric.ball x₀ R)] W1p.value w :=
    W1p.value_restrictL_ae hU w
  have huU0 : ∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value uU x := by
    filter_upwards [huU_val, ae_restrict_of_ae_restrict_of_subset hball hu0] with x h1 h2; rwa [h1]
  have huwU : ∀ᵐ x ∂mu.restrict U, W1p.value uU x ≤ W1p.value wU x := by
    filter_upwards [huU_val, hwU_val,
      ae_restrict_of_ae_restrict_of_subset hball huw] with x h1 h2 h3
    rwa [h1, h2]
  have hεwU : ∀ᵐ x ∂mu.restrict U, ε ≤ W1p.value wU x := by
    filter_upwards [hwU_val, ae_restrict_of_ae_restrict_of_subset hball hεw] with x h1 h2; rwa [h1]
  have hgwU : W1p.gradient wU =ᵐ[mu.restrict U] W1p.gradient uU := by
    filter_upwards [W1p.gradient_restrictL_ae hU w, W1p.gradient_restrictL_ae hU u,
      ae_restrict_of_ae_restrict_of_subset hball hgw] with x h1 h2 h3; rw [h1, h2, h3]
  have huU_sup := driftEnergyForm_restrictL_nonneg hU hu
  have hU_ell := h.mono_set hball
  have haU := ha.mono_measure hmono; have hbU := hb.mono_measure hmono
  have hdU := hd.mono_measure hmono
  have hbU' : ∀ x ∈ U, ‖b x‖ ≤ beta := fun x hx ↦ hb_bound x (hball hx)
  have hdU' : ∀ x ∈ U, ‖d x‖ ≤ delta := fun x hx ↦ hd_bound x (hball hx)
  set q : ℝ≥0 := sobolevExp ι
  have hq2 : (q : ℝ) / 2 = χ := by change 4 * n / (2 * n - 1) / 2 = 2 * n / (2 * n - 1); ring
  have hδ_eq : (χ - 1) / (2 * χ) = (4 * n)⁻¹ := by
    have hn2 : 2 * n - 1 ≠ 0 := by linarith
    have hn0 : n ≠ 0 := by linarith
    simp only [χ]; field_simp; ring
  have hinv_meas : AEStronglyMeasurable (fun x ↦ (W1p.value w x)⁻¹)
      (mu.restrict (Metric.ball x₀ R)) :=
    (((Lp.aestronglyMeasurable (W1p.value w)).mono_measure
      (Measure.restrict_mono hball le_rfl)).aemeasurable.inv).aestronglyMeasurable
  have hinv0 : ∀ᵐ x ∂mu.restrict (Metric.ball x₀ R), 0 ≤ (W1p.value w x)⁻¹ :=
    (ae_restrict_of_ae_restrict_of_subset hball hεw).mono fun _ hx ↦
      inv_nonneg.2 (hε.le.trans hx)
  have hstep : ∀ k : ℕ,
      eLpNorm (fun x ↦ (W1p.value w x)⁻¹) (ENNReal.ofReal (p₀ * χ ^ (k + 1)))
          (mu.restrict (Metric.ball x₀ (R * (1 / 2 + (1 / 2 : ℝ) ^ (k + 2))))) ≤
        ENNReal.ofReal ((A * Γ ^ k * R ^ (-(n * ((χ - 1) / (2 * χ))))) ^ (2 / (p₀ * χ ^ k))) *
        eLpNorm (fun x ↦ (W1p.value w x)⁻¹) (ENNReal.ofReal (p₀ * χ ^ k))
          (mu.restrict (Metric.ball x₀ (R * (1 / 2 + (1 / 2 : ℝ) ^ (k + 1))))) := fun k ↦ by
    set qk := p₀ * χ ^ k
    set rk := R * (1 / 2 + (1 / 2 : ℝ) ^ (k + 2))
    set ρk := R * (1 / 2 + (1 / 2 : ℝ) ^ (k + 1))
    have hqk : 0 < qk := by positivity
    have hrk : 0 < rk := by positivity
    have hgap : ρk - rk = R / 2 ^ (k + 2) := by simp only [rk, ρk, one_div, inv_pow, pow_succ]; ring
    have hrρ : rk < ρk := by linarith [show 0 < R / 2 ^ (k + 2) by positivity]
    have hρR : ρk ≤ R := by
      have : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by
        simpa using pow_le_pow_of_le_one (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)
          (Nat.succ_pos k)
      simp only [ρk]; nlinarith only [hR, this]
    obtain ⟨vk, hvk_val, -⟩ := W1p.exists_value_gradient_ae_eq_rpow (by simp) hε
      (by linarith : (-qk) / 2 ≤ 1) hεwU
    have hvk_inv : W1p.value vk =ᵐ[mu.restrict (Metric.ball x₀ R)]
        fun x ↦ (W1p.value w x)⁻¹ ^ (qk / 2) := by
      filter_upwards [hvk_val, hwU_val, ae_restrict_of_ae_restrict_of_subset hball hεw] with
        x h1 h2 h3
      rw [h1, h2, neg_div, Real.rpow_neg (hε.le.trans h3), Real.inv_rpow (hε.le.trans h3)]
    have hs := hsob (by positivity) (by positivity) hrk hrρ hρR vk fun hψ hcpt hts ↦
      setIntegral_sq_mul_norm_gradient_sq_le_drift_of_ae_eq_rpow hU_ell haU hbU hdU hbU' hdU'
        huU0 huU_sup hε hεwU huwU hgwU (p := -qk) (by linarith) hvk_val hψ hcpt hts
    have hS_bound : K * R ^ (1 - n * (4 * n)⁻¹) *
        √(2 * (1 + (-qk / 2) ^ 2 * (8 * (Lam / lam) ^ 2 / (1 - -qk) ^ 2 + 1)) * (2 * c) ^ 2 +
          2 * ((-qk / 2) ^ 2 * (4 / (1 - -qk) ^ 2 + 4) *
            ((beta / lam) ^ 2 + (delta / lam) ^ 2)) * R ^ 2) / (ρk - rk) ≤
        A * Γ ^ k * R ^ (-(n * ((χ - 1) / (2 * χ)))) := by
      have h1qk : 1 < 1 + qk := by linarith only [hqk]
      have h1qk_sq : 1 ≤ (1 + qk) ^ 2 := by nlinarith only [h1qk]
      have hfrac : (qk / (1 + qk)) ^ 2 ≤ 1 := by
        have hle1 : qk / (1 + qk) ≤ 1 := (div_le_one (by linarith only [hqk])).2 (by linarith only)
        have hge0 : 0 ≤ qk / (1 + qk) := by positivity
        nlinarith only [hle1, hge0]
      have hA1 : 1 + (-qk / 2) ^ 2 * (8 * (Lam / lam) ^ 2 / (1 - -qk) ^ 2 + 1) ≤
          (2 * (Lam / lam) ^ 2 + 2) * (1 + qk) ^ 2 := by
        have h1 : (-qk / 2) ^ 2 * (8 * (Lam / lam) ^ 2 / (1 - -qk) ^ 2) =
            2 * (Lam / lam) ^ 2 * (qk / (1 + qk)) ^ 2 := by
          rw [sub_neg_eq_add]; field_simp; ring
        have h2 : 2 * (Lam / lam) ^ 2 * (qk / (1 + qk)) ^ 2 ≤ 2 * (Lam / lam) ^ 2 :=
          mul_le_of_le_one_right (by positivity) hfrac
        have h3 : 2 * (Lam / lam) ^ 2 ≤ 2 * (Lam / lam) ^ 2 * (1 + qk) ^ 2 :=
          le_mul_of_one_le_right (by positivity) h1qk_sq
        have h4 : 1 + (-qk / 2) ^ 2 ≤ 2 * (1 + qk) ^ 2 := by nlinarith only [hqk]
        linarith only [h1, h2, h3, h4]
      have hA2 : (-qk / 2) ^ 2 * (4 / (1 - -qk) ^ 2 + 4) *
          ((beta / lam) ^ 2 + (delta / lam) ^ 2) * R ^ 2 ≤ 2 * B ^ 2 * (1 + qk) ^ 2 := by
        have hinv1 : 4 / (1 - -qk) ^ 2 ≤ 4 := by
          rw [sub_neg_eq_add]; exact div_le_self (by norm_num) h1qk_sq
        have hfac : (-qk / 2) ^ 2 * (4 / (1 - -qk) ^ 2 + 4) ≤ 2 * (1 + qk) ^ 2 := by
          calc (-qk / 2) ^ 2 * (4 / (1 - -qk) ^ 2 + 4)
              ≤ (-qk / 2) ^ 2 * (4 + 4) := by gcongr
            _ = 2 * qk ^ 2 := by ring
            _ ≤ 2 * (1 + qk) ^ 2 := by nlinarith only [hqk]
        have hmul := mul_le_mul hfac hbdR (by positivity) (by positivity)
        linarith only [hmul]
      have hrad : √(2 * (1 + (-qk / 2) ^ 2 * (8 * (Lam / lam) ^ 2 / (1 - -qk) ^ 2 + 1)) *
            (2 * c) ^ 2 + 2 * ((-qk / 2) ^ 2 * (4 / (1 - -qk) ^ 2 + 4) *
            ((beta / lam) ^ 2 + (delta / lam) ^ 2)) * R ^ 2) ≤ C₁ * (1 + qk) := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        have hC₁_sq : 2 * (2 * (Lam / lam) ^ 2 + 2) * (2 * c) ^ 2 + 4 * B ^ 2 ≤ C₁ ^ 2 := by
          have hsq' : √(2 * (2 * (Lam / lam) ^ 2 + 2) * (2 * c) ^ 2) ^ 2 =
              2 * (2 * (Lam / lam) ^ 2 + 2) * (2 * c) ^ 2 := Real.sq_sqrt (by positivity)
          have hnn : 0 ≤ √(2 * (2 * (Lam / lam) ^ 2 + 2) * (2 * c) ^ 2) := Real.sqrt_nonneg _
          have hdef : C₁ = √(2 * (2 * (Lam / lam) ^ 2 + 2) * (2 * c) ^ 2) + 2 * B := rfl
          nlinarith only [hsq', hnn, hB, hdef]
        have h1' : 2 * (1 + (-qk / 2) ^ 2 * (8 * (Lam / lam) ^ 2 / (1 - -qk) ^ 2 + 1)) *
            (2 * c) ^ 2 ≤ 2 * (2 * (Lam / lam) ^ 2 + 2) * (2 * c) ^ 2 * (1 + qk) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hA1 (show 0 ≤ 2 * (2 * c) ^ 2 by positivity)
          linarith only [this]
        have h4' : (2 * (2 * (Lam / lam) ^ 2 + 2) * (2 * c) ^ 2 + 4 * B ^ 2) * (1 + qk) ^ 2 ≤
            C₁ ^ 2 * (1 + qk) ^ 2 := mul_le_mul_of_nonneg_right hC₁_sq (sq_nonneg _)
        rw [mul_pow]
        linarith only [h1', hA2, h4']
      have h1qk_le : 1 + qk ≤ (1 + p₀) * χ ^ k := by
        have : 1 ≤ χ ^ k := one_le_pow₀ hχ.le
        simp only [qk]; linarith only [this]
      calc K * R ^ (1 - n * (4 * n)⁻¹) *
            √(2 * (1 + (-qk / 2) ^ 2 * (8 * (Lam / lam) ^ 2 / (1 - -qk) ^ 2 + 1)) * (2 * c) ^ 2 +
              2 * ((-qk / 2) ^ 2 * (4 / (1 - -qk) ^ 2 + 4) *
                ((beta / lam) ^ 2 + (delta / lam) ^ 2)) * R ^ 2) / (ρk - rk)
          ≤ K * R ^ (1 - n * (4 * n)⁻¹) * (C₁ * ((1 + p₀) * χ ^ k)) / (R / 2 ^ (k + 2)) := by
            rw [hgap]; gcongr; exact hrad.trans (mul_le_mul_of_nonneg_left h1qk_le (by positivity))
        _ = (4 * K * C₁ * (1 + p₀)) * (2 * χ) ^ k * R ^ (-(n * (4 * n)⁻¹)) := by
            rw [Real.rpow_sub hR, Real.rpow_one, Real.rpow_neg hR.le, mul_pow]
            simp only [pow_succ]; field_simp; ring
        _ ≤ A * Γ ^ k * R ^ (-(n * ((χ - 1) / (2 * χ)))) := by
            rw [hδ_eq]; gcongr; exact le_max_left _ _
    have hcore : eLpNorm (fun x ↦ (W1p.value w x)⁻¹ ^ (qk / 2)) q
        (mu.restrict (Metric.ball x₀ rk)) ≤
        ENNReal.ofReal (A * Γ ^ k * R ^ (-(n * ((χ - 1) / (2 * χ))))) *
        eLpNorm (fun x ↦ (W1p.value w x)⁻¹ ^ (qk / 2)) 2 (mu.restrict (Metric.ball x₀ ρk)) := by
      rw [← eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset
          (Metric.ball_subset_ball (hrρ.le.trans hρR)) hvk_inv),
        ← eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball hρR)
          hvk_inv)]
      exact hs.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hS_bound) _)
    have hfinal := eLpNorm_rpow_step_of_eLpNorm_le hqk (by positivity)
      (hinv_meas.mono_measure (Measure.restrict_mono (Metric.ball_subset_ball hρR) le_rfl))
      (ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball hρR) hinv0) hrρ.le hcore
    rwa [hq2, show χ * qk = p₀ * χ ^ (k + 1) by simp only [qk, pow_succ]; ring] at hfinal
  have hfin : eLpNorm (fun x ↦ (W1p.value w x)⁻¹) (ENNReal.ofReal p₀)
      (mu.restrict (Metric.ball x₀ R)) ≠ ⊤ := by
    have hle := eLpNorm_le_of_ae_bound (p := ENNReal.ofReal p₀) hinv_meas (C := ε⁻¹)
      ((ae_restrict_of_ae_restrict_of_subset hball hεw).mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (inv_nonneg.2 (hε.le.trans hx))]
        exact inv_anti₀ hε hx)
    refine ne_top_of_le_ne_top ?_ hle
    refine ENNReal.mul_ne_top ?_ ENNReal.ofReal_ne_top
    rw [Measure.restrict_apply_univ]
    exact ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) measure_ball_lt_top.ne
  exact ae_le_mul_setAverage_of_moser_step hχ hp₀ hA hΓ hR hinv_meas hinv0 hfin hstep

/-- **Negative-power Moser iteration for `u + k` (`k > 0`) on arbitrary open domains.**
Specializes `exists_ae_inv_value_le_mul_setAverage_inv_rpow_rpow_inv_drift` by restricting a
nonnegative weak supersolution `u` to `B(x₀, R)` and shifting by `k > 0`, with `D > 0` independent
of `k`, `u`, and `R`. -/
theorem exists_ae_inv_add_const_le_mul_setAverage_inv_rpow_rpow_inv_drift [Nonempty ι]
    {lam Lam B p₀ : ℝ} (hB : 0 ≤ B) (hp₀ : 0 < p₀) :
    ∃ D : ℝ, 0 < D ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b d : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {beta delta : ℝ} {u : W1p mu Omega 2} {k : ℝ} {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      TauCeti.PDE.UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable d (mu.restrict Omega) →
      (∀ x ∈ Omega, ‖b x‖ ≤ beta) → (∀ x ∈ Omega, ‖d x‖ ≤ delta) →
      0 < R → (beta + delta) * R / lam ≤ B → 0 < k →
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value u x) →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          0 ≤ driftEnergyForm a b d u (v : W1p mu Omega 2)) →
      Metric.ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∀ᵐ x ∂mu.restrict (Metric.ball x₀ (R / 2)),
        (W1p.value u x + k)⁻¹ ≤
          D * (⨍ y in Metric.ball x₀ R, (W1p.value u y + k)⁻¹ ^ p₀ ∂mu) ^ p₀⁻¹ := by
  obtain ⟨D, hD, hmain⟩ := exists_ae_inv_value_le_mul_setAverage_inv_rpow_rpow_inv_drift
    (mu := mu) (lam := lam) (Lam := Lam) hB hp₀
  refine ⟨D, hD, ?_⟩
  intro Omega a b d beta delta u k x₀ R h ha hb hd hb_bound hd_bound hR hdrift hk hu0 hu hball
  set U : Opens (EuclideanSpace ℝ ι) := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩
  have hU : U ≤ Omega := hball
  have : IsFiniteMeasure (mu.restrict (U : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hmono : mu.restrict U ≤ mu.restrict Omega := Measure.restrict_mono hball le_rfl
  set uU := W1p.restrictL hU u
  set wU := uU + W1p.const k
  have huU_val : W1p.value uU =ᵐ[mu.restrict (Metric.ball x₀ R)] W1p.value u :=
    W1p.value_restrictL_ae hU u
  have hwU_val : W1p.value wU =ᵐ[mu.restrict (Metric.ball x₀ R)] fun x ↦ W1p.value u x + k := by
    filter_upwards [W1p.value_add_const_ae uU k, huU_val] with x h1 h2; rw [h1, h2]
  have huU0 : ∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value uU x := by
    filter_upwards [huU_val, ae_restrict_of_ae_restrict_of_subset hball hu0] with x h1 h2; rwa [h1]
  have hres := hmain (Omega := U) (u := uU) (w := wU) (ε := k) (h.mono_set hball)
    (ha.mono_measure hmono) (hb.mono_measure hmono) (hd.mono_measure hmono)
    (fun x hx ↦ hb_bound x (hball hx)) (fun x hx ↦ hd_bound x (hball hx)) hR hdrift hk huU0
    (by filter_upwards [W1p.value_add_const_ae uU k] with x hx; linarith)
    (by filter_upwards [W1p.value_add_const_ae uU k, huU0] with x hx h0; linarith)
    (by rw [W1p.gradient_add_const]) (driftEnergyForm_restrictL_nonneg hU hu) le_rfl
  have havg : ⨍ y in Metric.ball x₀ R, (W1p.value wU y)⁻¹ ^ p₀ ∂mu =
      ⨍ y in Metric.ball x₀ R, (W1p.value u y + k)⁻¹ ^ p₀ ∂mu :=
    average_congr (hwU_val.mono fun _ hx ↦ by simp only [hx])
  have hhalf : Metric.ball x₀ (R / 2) ⊆ Metric.ball x₀ R := Metric.ball_subset_ball (by linarith)
  filter_upwards [hres, ae_restrict_of_ae_restrict_of_subset hhalf hwU_val] with x hx hwx
  rwa [hwx, havg] at hx

end SupersolutionNegativePowers

end EllipticPDE
