/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.QuasilinearElliptic.WeakDivSolution
public import PaperLib.Analysis.QuasilinearElliptic.Defs

import PaperLib.Analysis.PDE.QuasilinearElliptic.MoserStep
import PaperLib.Analysis.PDE.QuasilinearElliptic.LogCaccioppoli
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.MeasureTheory.Integral.JohnNirenberg

/-!
# Moser Iteration for Nonnegative Quasilinear `p`-Elliptic Supersolutions

This module iterates the scale-invariant Caccioppoli–Sobolev Moser step
(`PaperLib.PDE.negPow_sobolev_moser_step`) for nonnegative weak divergence supersolutions of
Carathéodory `p`-elliptic inequalities (`1 < p < n`), covering both `u`-independent fluxes
`-div A(x, ∇u) ≥ a(x)` (`a ≥ 0`) and `u`-dependent quasilinear operators `-div A(x, u, ∇u) ≥ 0`.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `PaperLib.PDE.pos_moser_ball_chain`: finite positive-power Moser chain on concentric balls
  `B(x₀, R₁ * r) ⊂ B(x₀, R₂ * r)` (`0 < R₁ < R₂`) from `σ = λ / κ^k < p` up to any subcritical
  exponent `λ ∈ (0, n (p - 1) / (n - p))`, where `κ = n / (n - p)`.
* `PaperLib.PDE.neg_moser_essInf_bound`: infinite negative-power Moser iteration bounding
  `essInfOn (ball x₀ (R₁ * r)) (u + δ)` below against the `L^(-σ)` average on `ball x₀ (R₂ * r)`
  for arbitrary concentric radius factors `0 < R₁ < R₂`.
* `PaperLib.PDE.quasilinear_log_crossover`: uniform `L^q`–`L^{-q}` John–Nirenberg crossover for all
  `q ∈ (0, q₀]` on concentric balls `B(x₀, R₁ * r) ⊂ B(x₀, R₂ * r)` for nonnegative weak
  supersolutions of `-div A(x, u, ∇u) ≥ 0`.
* `PaperLib.PDE.quasilinear_neg_moser_bound`: negative Moser `L^{q₀} → L^∞` bound for
  `(u + δ)⁻¹` on `B(x₀, R₁ * r)` against the `L^{q₀}` average on `B(x₀, R₂ * r)` (`0 < R₁ < R₂`).
* `PaperLib.PDE.quasilinear_pos_moser_bound`: positive Moser `L^{q₀} → L^λ` estimate on
  `B(x₀, R₁ * r) ⊂ B(x₀, R₂ * r)` (`0 < R₁ < R₂`) for any `q₀ > 0` and
  `λ ∈ (0, n (p - 1) / (n - p))`.

## References

* J. Moser, *On Harnack's theorem for elliptic differential equations* (1961), Comm. Pure Appl.
  Math. 14(3), 577–591, `doi:10.1002/cpa.3160140329`.
* J. Serrin, *Local behavior of solutions of quasi-linear equations* (1964), Acta Math. 111,
  247–302, `doi:10.1007/bf02391014`.
* N. S. Trudinger, *On Harnack type inequalities and their application to quasilinear elliptic
  equations* (1967), Comm. Pure Appl. Math. 20(4), 721–747, `doi:10.1002/cpa.3160200406`.
* E. DiBenedetto, *Degenerate Parabolic Equations* (1993), Universitext, Springer,
  ISBN `0-387-94020-0`, `doi:10.1007/978-1-4612-0895-2`.

## Tags

PDE, quasilinear elliptic, p-Laplacian, Moser iteration, John–Nirenberg, weak supersolution
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

open PDE

namespace PaperLib.PDE

section MoserHelpers

private lemma setAverage_add_rpow_nonneg {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_nn : 0 ≤ᵐ[volume.restrict S] u)
    {δ q : ℝ} (hδ : 0 < δ) :
    0 ≤ ⨍ x in S, (u x + δ) ^ q ∂volume := by
  rw [setAverage_eq, smul_eq_mul]
  refine mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg_of_ae ?_)
  exact hu_nn.mono fun _ hux ↦ Real.rpow_nonneg (by linarith [show 0 ≤ u _ from hux]) _

private lemma aestronglyMeasurable_add_rpow {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_sm : AEStronglyMeasurable u (volume.restrict S))
    (hu_nn : 0 ≤ᵐ[volume.restrict S] u)
    {δ q : ℝ} (hδ : 0 < δ) :
    AEStronglyMeasurable (fun x ↦ (u x + δ) ^ q) (volume.restrict S) := by
  have h0 : AEStronglyMeasurable (fun x ↦ smoothShiftPow δ q (u x)) (volume.restrict S) :=
    (contDiff_smoothShiftPow hδ q (k := 1)).continuous.comp_aestronglyMeasurable hu_sm
  exact h0.congr (hu_nn.mono fun _ hux ↦ smoothShiftPow_eq_add_rpow hδ hux q)

private lemma integrableOn_add_rpow_of_lt_p {n : ℕ} {p : ℝ} (hp1 : 1 < p)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : HasWeakW1pLoc p Ω u gradU) (hu_nn : 0 ≤ᵐ[volume.restrict (Ω : Set _)] u)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R δ σ : ℝ}
    (hBΩ : Metric.closedBall x₀ R ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hδ : 0 < δ) (hσ_pos : 0 < σ) (hσ_lt : σ < p) :
    IntegrableOn (fun x ↦ (u x + δ) ^ σ) (Metric.ball x₀ R) volume := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hB_sub : Metric.ball x₀ R ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    Metric.ball_subset_closedBall.trans hBΩ
  have hu_mem := (hu.memLp_of_isCompact (isCompact_closedBall x₀ R) hBΩ).1.mono_measure
    (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)
  have : IsFiniteMeasure (volume.restrict (Metric.ball x₀ R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hB_nn := ae_restrict_of_ae_restrict_of_subset hB_sub hu_nn
  have huδ_mem : MemLp (fun x ↦ u x + δ) (ENNReal.ofReal p)
      (volume.restrict (Metric.ball x₀ R)) := hu_mem.add (memLp_const δ)
  have huδ_p : IntegrableOn (fun x ↦ (u x + δ) ^ p) (Metric.ball x₀ R) volume := by
    have h1 : IntegrableOn (fun x ↦ ‖u x + δ‖ ^ p) (Metric.ball x₀ R) volume := by
      change Integrable (fun x ↦ ‖u x + δ‖ ^ p) (volume.restrict (Metric.ball x₀ R))
      simpa only [ENNReal.toReal_ofReal hp_pos.le] using
        huδ_mem.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp_pos).ne' ENNReal.ofReal_ne_top
    refine h1.congr_fun_ae (hB_nn.mono fun x hux ↦ ?_)
    dsimp only; rw [Real.norm_of_nonneg (by linarith [show 0 ≤ u x from hux])]
  have hsm := aestronglyMeasurable_add_rpow hu_mem.aestronglyMeasurable hB_nn hδ (q := σ)
  refine (huδ_p.add (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne)).mono' hsm ?_
  filter_upwards [hB_nn] with x hux
  have hud_nn : 0 ≤ u x + δ := by linarith [show 0 ≤ u x from hux]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hud_nn _)]
  change (u x + δ) ^ σ ≤ (u x + δ) ^ p + 1
  rcases le_total (u x + δ) 1 with hle | hge
  · exact (Real.rpow_le_one hud_nn hle hσ_pos.le).trans (by linarith [Real.rpow_nonneg hud_nn p])
  · exact (Real.rpow_le_rpow_of_exponent_le hge hσ_lt.le).trans (by linarith)

private lemma integrableOn_add_neg_rpow_ball {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_sm : AEStronglyMeasurable u (volume.restrict (Ω : Set _)))
    (hu_nn : 0 ≤ᵐ[volume.restrict (Ω : Set _)] u)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R δ s : ℝ}
    (hBΩ : Metric.ball x₀ R ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hδ : 0 < δ) (hs : 0 < s) :
    IntegrableOn (fun x ↦ (u x + δ) ^ (-s)) (Metric.ball x₀ R) volume := by
  have hB_nn := ae_restrict_of_ae_restrict_of_subset hBΩ hu_nn
  have h0_sm := (contDiff_smoothShiftPow hδ (-s) (k := 1)).continuous.comp_aestronglyMeasurable
    (hu_sm.mono_measure (Measure.restrict_mono hBΩ le_rfl))
  have h0_int : IntegrableOn (fun x ↦ smoothShiftPow δ (-s) (u x)) (Metric.ball x₀ R) volume := by
    refine (integrableOn_const (C := (δ / 2) ^ (-s)) measure_ball_lt_top.ne).mono' h0_sm
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (smoothShiftPow_nonneg hδ _ _)]
    exact smoothShiftPow_le_of_nonpos hδ (by linarith) _
  exact h0_int.congr_fun_ae (hB_nn.mono fun _ hux ↦ smoothShiftPow_eq_add_rpow hδ hux (-s))

private lemma prod_geometric_rpow_le {B α ρ : ℝ} (hB1 : 1 ≤ B) (hα0 : 0 ≤ α) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) :
    ∃ C_prod : ℝ, 1 ≤ C_prod ∧
      ∀ k : ℕ, ∏ j ∈ Finset.range k, (B * ((2 : ℝ) ^ (j + 1))) ^ (α * ρ ^ j) ≤ C_prod := by
  have hsum_0 := summable_geometric_of_lt_one hρ0.le hρ1
  have hsum_1 : Summable (fun j : ℕ ↦ (j : ℝ) * ρ ^ j) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one (k := 1)
      (by rwa [Real.norm_of_nonneg hρ0.le])
  set S₀ : ℝ := ∑' j : ℕ, ρ ^ j; set S₁ : ℝ := ∑' j : ℕ, (j : ℝ) * ρ ^ j
  set E_max : ℝ := α * (Real.log B * S₀ + Real.log 2 * (S₁ + S₀))
  have hS₀_nn : 0 ≤ S₀ := tsum_nonneg fun _ ↦ pow_nonneg hρ0.le _
  have hS₁_nn : 0 ≤ S₁ := tsum_nonneg fun j ↦ mul_nonneg (Nat.cast_nonneg j) (pow_nonneg hρ0.le _)
  have hlogB_nn : 0 ≤ Real.log B := Real.log_nonneg hB1
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hE_nn : 0 ≤ E_max := mul_nonneg hα0
    (add_nonneg (mul_nonneg hlogB_nn hS₀_nn) (mul_nonneg hlog2_nn (add_nonneg hS₁_nn hS₀_nn)))
  refine ⟨Real.exp E_max, Real.one_le_exp hE_nn, fun k ↦ ?_⟩
  have h_pos : ∀ j : ℕ, 0 < (B * ((2 : ℝ) ^ (j + 1))) ^ (α * ρ ^ j) :=
    fun j ↦ Real.rpow_pos_of_pos (by positivity) _
  rw [← Real.exp_log (Finset.prod_pos fun j _ ↦ h_pos j), Real.log_prod (fun j _ ↦ (h_pos j).ne')]
  refine Real.exp_le_exp.2 ?_
  have h_term : ∀ j ∈ Finset.range k, Real.log ((B * ((2 : ℝ) ^ (j + 1))) ^ (α * ρ ^ j)) =
      α * (Real.log B * ρ ^ j + Real.log 2 * ((j : ℝ) * ρ ^ j + ρ ^ j)) := fun j _ ↦ by
    rw [Real.log_rpow (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Nat.cast_add, Nat.cast_one]; ring
  rw [Finset.sum_congr rfl h_term, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hα0
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
  refine add_le_add (mul_le_mul_of_nonneg_left (hsum_0.sum_le_tsum (Finset.range k)
    fun _ _ ↦ pow_nonneg hρ0.le _) hlogB_nn) (mul_le_mul_of_nonneg_left
    (add_le_add (hsum_1.sum_le_tsum (Finset.range k)
      fun j _ ↦ mul_nonneg (Nat.cast_nonneg j) (pow_nonneg hρ0.le _))
      (hsum_0.sum_le_tsum (Finset.range k) fun _ _ ↦ pow_nonneg hρ0.le _)) hlog2_nn)

end MoserHelpers

private lemma sobolevExp_props {n : ℕ} {p : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ)) :
    0 < p ∧ 0 < (n : ℝ) - p ∧ 0 < n ∧
      0 < (n : ℝ) / ((n : ℝ) - p) ∧ 1 < (n : ℝ) / ((n : ℝ) - p) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hnp_pos : 0 < (n : ℝ) - p := sub_pos.2 hpn
  have hn_pos : 0 < n := by
    have : (1 : ℝ) < (n : ℝ) := hp1.trans hpn
    exact_mod_cast (by linarith : (0 : ℝ) < n)
  refine ⟨hp_pos, hnp_pos, hn_pos, div_pos (by exact_mod_cast hn_pos) hnp_pos,
    (one_lt_div hnp_pos).2 (by linarith)⟩

section MoserChains

/-- **Positive-power Moser chain** (`1 < p < n`): for any `λ ∈ (0, n (p - 1) / (n - p))`,
`k ∈ ℕ` with `σ := λ / κ^k < p` (`κ = n / (n - p)`), and concentric radius factors `0 < R₁ < R₂`,
there exists `C_pos > 0` depending only on `(n, p, C₁, C₂, λ, k, R₁, R₂)` such that every
nonnegative weak divergence supersolution `-div A(x, ∇u) ≥ a(x)` (`0 ≤ᵐ a`) on `Ω` with
`closedBall x₀ (R₂ * r) ⊆ Ω` (`r > 0`, `δ > 0`) satisfies `(u + δ)^λ ∈ L¹(B(x₀, R₁ * r))` and
`(⨍_{B(x₀, R₁ r)} (u + δ)^λ)^(1/λ) ≤ C_pos * (⨍_{B(x₀, R₂ r)} (u + δ)^σ)^(1/σ)`. -/
theorem pos_moser_ball_chain {n : ℕ} {p C₁ C₂ : ℝ}
    (hp1 : 1 < p) (hpn : p < (n : ℝ)) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (k : ℕ) {lam R₁ R₂ : ℝ} (hlam0 : 0 < lam)
    (hlam : lam < (n : ℝ) * (p - 1) / ((n : ℝ) - p))
    (hσ_lt_p : lam / ((n : ℝ) / ((n : ℝ) - p)) ^ k < p)
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    ∃ C_pos : ℝ, 0 < C_pos ∧
      ∀ {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
        {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {a : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {r δ : ℝ},
        IsWeakDivSupersol p C₁ C₂ A Ω u gradU a →
        0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] u →
        0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] a →
        0 < r → 0 < δ →
        Metric.closedBall x₀ (R₂ * r) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        let σ := lam / ((n : ℝ) / ((n : ℝ) - p)) ^ k
        IntegrableOn (fun x ↦ (u x + δ) ^ lam) (Metric.ball x₀ (R₁ * r)) volume ∧
          (⨍ x in Metric.ball x₀ (R₁ * r), (u x + δ) ^ lam ∂volume) ^ (1 / lam) ≤
            C_pos * (⨍ x in Metric.ball x₀ (R₂ * r), (u x + δ) ^ σ ∂volume) ^ (1 / σ) := by
  obtain ⟨hp_pos, _, _, hκ_pos, hκ_gt1⟩ := sobolevExp_props hp1 hpn
  set κ : ℝ := (n : ℝ) / ((n : ℝ) - p)
  obtain ⟨K_step, hK_pos, hstep⟩ := negPow_sobolev_moser_step (n := n) hp1 hpn hC₁ hC₂
  induction k generalizing lam R₁ R₂ with
  | zero =>
      have hR₂ : 0 < R₂ := hR₁.trans hR₁₂
      refine ⟨((R₂ / R₁) ^ n) ^ (1 / lam), Real.rpow_pos_of_pos (by positivity) _, ?_⟩
      intro A Ω u gradU a x₀ r δ hu hu_nn _ha_nn hr hδ hBR₂
      dsimp only; rw [pow_zero, div_one]
      have hlam_p : lam < p := by simpa only [pow_zero, div_one] using hσ_lt_p
      have hint₂ := integrableOn_add_rpow_of_lt_p hp1 hu.w1pLoc hu_nn hBR₂ hδ hlam0 hlam_p
      refine ⟨hint₂.mono_set (Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hR₁₂.le hr.le)),
        ?_⟩
      have hB₁_rpos : 0 < volume.real (Metric.ball x₀ (R₁ * r)) := ENNReal.toReal_pos
        (measure_ball_pos volume x₀ (mul_pos hR₁ hr)).ne' measure_ball_lt_top.ne
      have hB₂_Ω : Metric.ball x₀ (R₂ * r) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
        Metric.ball_subset_closedBall.trans hBR₂
      have hB₁_Ω : Metric.ball x₀ (R₁ * r) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
        (Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hR₁₂.le hr.le)).trans hB₂_Ω
      have h_avg1_nn : 0 ≤ ⨍ x in Metric.ball x₀ (R₁ * r), (u x + δ) ^ lam ∂volume :=
        setAverage_add_rpow_nonneg (ae_restrict_of_ae_restrict_of_subset hB₁_Ω hu_nn) hδ
      have h_avg2_nn : 0 ≤ ⨍ x in Metric.ball x₀ (R₂ * r), (u x + δ) ^ lam ∂volume :=
        setAverage_add_rpow_nonneg (ae_restrict_of_ae_restrict_of_subset hB₂_Ω hu_nn) hδ
      have h_int_le : (∫ x in Metric.ball x₀ (R₁ * r), (u x + δ) ^ lam ∂volume) ≤
          ∫ x in Metric.ball x₀ (R₂ * r), (u x + δ) ^ lam ∂volume :=
        setIntegral_mono_set hint₂ ((ae_restrict_of_ae_restrict_of_subset hB₂_Ω hu_nn).mono
          fun _ hux ↦ Real.rpow_nonneg (by linarith [show 0 ≤ u _ from hux]) _)
          (Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hR₁₂.le hr.le)).eventuallySubset
      have hv : volume.real (Metric.ball x₀ (R₂ * r)) =
          (R₂ / R₁) ^ n * volume.real (Metric.ball x₀ (R₁ * r)) := by
        rw [show R₂ * r = (R₂ / R₁) * (R₁ * r) by field_simp [hR₁.ne']]
        exact volume_real_ball_mul_pos x₀ (div_pos hR₂ hR₁) (mul_pos hR₁ hr)
      have h_avg_le : (⨍ x in Metric.ball x₀ (R₁ * r), (u x + δ) ^ lam ∂volume) ≤
          (R₂ / R₁) ^ n * ⨍ x in Metric.ball x₀ (R₂ * r), (u x + δ) ^ lam ∂volume := by
        rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hv]
        calc (volume.real (Metric.ball x₀ (R₁ * r)))⁻¹ *
              ∫ x in Metric.ball x₀ (R₁ * r), (u x + δ) ^ lam ∂volume
            ≤ (volume.real (Metric.ball x₀ (R₁ * r)))⁻¹ *
                ∫ x in Metric.ball x₀ (R₂ * r), (u x + δ) ^ lam ∂volume :=
              mul_le_mul_of_nonneg_left h_int_le (inv_nonneg.2 hB₁_rpos.le)
          _ = (R₂ / R₁) ^ n * (((R₂ / R₁) ^ n * volume.real (Metric.ball x₀ (R₁ * r)))⁻¹ *
                ∫ x in Metric.ball x₀ (R₂ * r), (u x + δ) ^ lam ∂volume) := by
              rw [mul_inv, ← mul_assoc, ← mul_assoc,
                mul_inv_cancel₀ (by positivity : (R₂ / R₁) ^ n ≠ 0), one_mul]
      calc (⨍ x in Metric.ball x₀ (R₁ * r), (u x + δ) ^ lam ∂volume) ^ (1 / lam)
          ≤ ((R₂ / R₁) ^ n * ⨍ x in Metric.ball x₀ (R₂ * r), (u x + δ) ^ lam ∂volume) ^
              (1 / lam) := Real.rpow_le_rpow h_avg1_nn h_avg_le (by positivity)
        _ = ((R₂ / R₁) ^ n) ^ (1 / lam) *
              (⨍ x in Metric.ball x₀ (R₂ * r), (u x + δ) ^ lam ∂volume) ^ (1 / lam) :=
            Real.mul_rpow (by positivity) h_avg2_nn
  | succ k ih =>
      set q_prev : ℝ := lam / κ
      have hq_prev_pos : 0 < q_prev := div_pos hlam0 hκ_pos
      have hq_prev_lt_p1 : q_prev < p - 1 := by
        dsimp only [q_prev]; rw [div_lt_iff₀ hκ_pos]
        rwa [show (p - 1) * κ = (n : ℝ) * (p - 1) / ((n : ℝ) - p) by dsimp only [κ]; ring]
      have hq_prev_lt_crit : q_prev < (n : ℝ) * (p - 1) / ((n : ℝ) - p) := calc
        q_prev < p - 1 := hq_prev_lt_p1
        _ = 1 * (p - 1) := (one_mul _).symm
        _ < κ * (p - 1) := mul_lt_mul_of_pos_right hκ_gt1 (sub_pos.2 hp1)
        _ = (n : ℝ) * (p - 1) / ((n : ℝ) - p) := by dsimp only [κ]; ring
      have hσ_eq : q_prev / κ ^ k = lam / κ ^ (k + 1) := by
        dsimp only [q_prev]; rw [div_div, ← pow_succ']
      have hσ_prev_lt_p : q_prev / κ ^ k < p := by rwa [hσ_eq]
      set R_mid : ℝ := (R₁ + R₂) / 2
      have hR₁_mid : R₁ < R_mid := by dsimp only [R_mid]; linarith
      have hmid_R₂ : R_mid < R₂ := by dsimp only [R_mid]; linarith
      have hR_mid_pos : 0 < R_mid := hR₁.trans hR₁_mid
      obtain ⟨C_ih, hC_ih_pos, h_ih⟩ := ih (lam := q_prev) (R₁ := R_mid) (R₂ := R₂)
        hq_prev_pos hq_prev_lt_crit hR_mid_pos hmid_R₂ hσ_prev_lt_p
      set M_step : ℝ := K_step * (R_mid / R₁) ^ ((n : ℝ) / p) * (R_mid / (R_mid - R₁)) *
        max 1 (|q_prev| / (p - 1 - q_prev))
      have hM_step_pos : 0 < M_step := by
        have : 0 < R_mid - R₁ := sub_pos.2 hR₁_mid
        have : 0 < max 1 (|q_prev| / (p - 1 - q_prev)) :=
          lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        positivity
      set C_tot : ℝ := M_step ^ (p / q_prev) * C_ih
      refine ⟨C_tot, mul_pos (Real.rpow_pos_of_pos hM_step_pos _) hC_ih_pos, ?_⟩
      intro A Ω u gradU a x₀ r δ hu hu_nn ha_nn hr hδ hBR₂
      dsimp only
      obtain ⟨hint_prev, hchain_prev⟩ := h_ih hu hu_nn ha_nn hr hδ hBR₂
      have hB_mid : Metric.closedBall x₀ (R_mid * r) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
        (Metric.closedBall_subset_closedBall
          (mul_le_mul_of_nonneg_right hmid_R₂.le hr.le)).trans hBR₂
      have h_step_res := hstep hu hu_nn ha_nn (mul_pos hR₁ hr) (mul_lt_mul_of_pos_right hR₁_mid hr)
        hB_mid hδ hq_prev_lt_p1 hq_prev_pos.ne' hint_prev
      dsimp only at h_step_res
      rw [mul_div_cancel₀ lam hκ_pos.ne'] at h_step_res
      refine ⟨h_step_res.1, ?_⟩
      have h_gap_ratio : (R_mid * r) / (R_mid * r - R₁ * r) = R_mid / (R_mid - R₁) := by
        rw [← sub_mul, mul_div_mul_right _ _ hr.ne']
      have h_step_ineq := h_step_res.2
      rw [mul_div_mul_right _ _ hr.ne', h_gap_ratio] at h_step_ineq
      have hB₁_Ω : Metric.ball x₀ (R₁ * r) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
        (Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hR₁_mid.le hr.le)).trans
          (Metric.ball_subset_closedBall.trans hB_mid)
      have h_avg1_nn : 0 ≤ ⨍ x in Metric.ball x₀ (R₁ * r), (u x + δ) ^ lam ∂volume :=
        setAverage_add_rpow_nonneg (ae_restrict_of_ae_restrict_of_subset hB₁_Ω hu_nn) hδ
      have h_avgm_nn : 0 ≤ ⨍ x in Metric.ball x₀ (R_mid * r), (u x + δ) ^ q_prev ∂volume :=
        setAverage_add_rpow_nonneg
          (ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_closedBall.trans hB_mid) hu_nn)
          hδ
      have h_pow_step := Real.rpow_le_rpow (Real.rpow_nonneg h_avg1_nn _) h_step_ineq
        (div_pos hp_pos hq_prev_pos).le
      have he1 : 1 / (κ * p) * (p / q_prev) = 1 / lam := by
        dsimp only [q_prev]; field_simp [hκ_pos.ne', hp_pos.ne', hlam0.ne']
      have he2 : 1 / p * (p / q_prev) = 1 / q_prev := by field_simp [hp_pos.ne', hq_prev_pos.ne']
      rw [← Real.rpow_mul h_avg1_nn, Real.mul_rpow hM_step_pos.le (Real.rpow_nonneg h_avgm_nn _),
        ← Real.rpow_mul h_avgm_nn, he1, he2] at h_pow_step
      rw [hσ_eq] at hchain_prev
      calc (⨍ x in Metric.ball x₀ (R₁ * r), (u x + δ) ^ lam ∂volume) ^ (1 / lam)
          ≤ M_step ^ (p / q_prev) *
              (⨍ x in Metric.ball x₀ (R_mid * r), (u x + δ) ^ q_prev ∂volume) ^ (1 / q_prev) :=
            h_pow_step
        _ ≤ M_step ^ (p / q_prev) *
              (C_ih * (⨍ x in Metric.ball x₀ (R₂ * r), (u x + δ) ^ (lam / κ ^ (k + 1)) ∂volume) ^
                (1 / (lam / κ ^ (k + 1)))) :=
            mul_le_mul_of_nonneg_left hchain_prev (Real.rpow_nonneg hM_step_pos.le _)
        _ = C_tot * (⨍ x in Metric.ball x₀ (R₂ * r), (u x + δ) ^ (lam / κ ^ (k + 1)) ∂volume) ^
              (1 / (lam / κ ^ (k + 1))) := by dsimp only [C_tot]; ring

/-- **Negative-power Moser iteration to the essential infimum** (`1 < p < n`): for any `σ > 0`
and concentric radius factors `0 < R₁ < R₂`, there exists `C_neg > 0` depending only on
`(n, p, C₁, C₂, σ, R₁, R₂)` such that every nonnegative weak divergence supersolution
`-div A(x, ∇u) ≥ a(x)` (`0 ≤ᵐ a`) on `Ω` with `closedBall x₀ (R₂ * r) ⊆ Ω` (`r > 0`, `δ > 0`)
satisfies
`1 ≤ C_neg * (⨍_{B(x₀, R₂ r)} (u + δ)^(-σ))^(1/σ) * essInfOn (ball x₀ (R₁ r)) (u + δ)`. -/
theorem neg_moser_essInf_bound {n : ℕ} {p C₁ C₂ σ R₁ R₂ : ℝ}
    (hp1 : 1 < p) (hpn : p < (n : ℝ)) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hσ : 0 < σ)
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    ∃ C_neg : ℝ, 0 < C_neg ∧
      ∀ {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
        {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {a : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {r δ : ℝ},
        IsWeakDivSupersol p C₁ C₂ A Ω u gradU a →
        0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] u →
        0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] a →
        0 < r → 0 < δ → Metric.closedBall x₀ (R₂ * r) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        1 ≤ C_neg * (⨍ x in Metric.ball x₀ (R₂ * r), (u x + δ) ^ (-σ) ∂volume) ^ (1 / σ) *
            essInfOn (Metric.ball x₀ (R₁ * r)) (fun x ↦ u x + δ) := by
  obtain ⟨hp_pos, _, hn_pos, hκ_pos, hκ_gt1⟩ := sobolevExp_props hp1 hpn
  set κ : ℝ := (n : ℝ) / ((n : ℝ) - p)
  have hκ_inv0 : 0 < κ⁻¹ := inv_pos.2 hκ_pos
  have hκ_inv1 : κ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hκ_gt1
  have hR₂ : 0 < R₂ := hR₁.trans hR₁₂
  have hR_gap : 0 < R₂ - R₁ := sub_pos.2 hR₁₂
  obtain ⟨K_step, _, hstep⟩ := negPow_sobolev_moser_step (n := n) hp1 hpn hC₁ hC₂
  set B : ℝ := max 1 (K_step * (R₂ / R₁) ^ ((n : ℝ) / p) * (R₂ / (R₂ - R₁)))
  obtain ⟨C_prod, hC_prod_ge1, hC_prod⟩ :=
    prod_geometric_rpow_le (le_max_left _ _) (div_pos hp_pos hσ).le hκ_inv0 hκ_inv1
  refine ⟨C_prod, zero_lt_one.trans_le hC_prod_ge1, ?_⟩
  intro A Ω u gradU a x₀ r δ hu hu_nn ha_nn hr hδ hBR₂
  let ρ : ℕ → ℝ := fun j ↦ (R₁ + (R₂ - R₁) * (2 : ℝ)⁻¹ ^ j) * r
  let s : ℕ → ℝ := fun j ↦ σ * κ ^ j
  have hρ_gt : ∀ j, R₁ * r < ρ j := fun j ↦ by
    dsimp only [ρ]; nlinarith [show 0 < (R₂ - R₁) * (2 : ℝ)⁻¹ ^ j by positivity]
  have hρ_le : ∀ j, ρ j ≤ R₂ * r := fun j ↦ by
    dsimp only [ρ]
    have hmul : (R₂ - R₁) * (2 : ℝ)⁻¹ ^ j ≤ R₂ - R₁ :=
      mul_le_of_le_one_right hR_gap.le (pow_le_one₀ (by norm_num) (by norm_num))
    exact mul_le_mul_of_nonneg_right (by linarith) hr.le
  have hρ_dec : ∀ j, ρ (j + 1) < ρ j := fun j ↦ by
    dsimp only [ρ]
    have h2 : (2 : ℝ)⁻¹ ^ (j + 1) < (2 : ℝ)⁻¹ ^ j := by
      rw [pow_succ]; linarith [show 0 < (2 : ℝ)⁻¹ ^ j by positivity]
    exact mul_lt_mul_of_pos_right (add_lt_add_of_le_of_lt le_rfl
      (mul_lt_mul_of_pos_left h2 hR_gap)) hr
  have hs_pos : ∀ j, 0 < s j := fun j ↦ mul_pos hσ (pow_pos hκ_pos j)
  have hR₁r : 0 < R₁ * r := mul_pos hR₁ hr
  let I : ℕ → ℝ := fun j ↦ (⨍ x in Metric.ball x₀ (ρ j), (u x + δ) ^ (-s j) ∂volume) ^ (1 / s j)
  have hI_step : ∀ j : ℕ, I (j + 1) ≤ (B * (2 : ℝ) ^ (j + 1)) ^ ((p / σ) * κ⁻¹ ^ j) * I j := by
    intro j
    have hBj_Ω : Metric.closedBall x₀ (ρ j) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
      (Metric.closedBall_subset_closedBall (hρ_le j)).trans hBR₂
    have hBj_ball : Metric.ball x₀ (ρ j) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
      Metric.ball_subset_closedBall.trans hBj_Ω
    have hint_j : IntegrableOn (fun x ↦ (u x + δ) ^ (-s j)) (Metric.ball x₀ (ρ j)) volume :=
      integrableOn_add_neg_rpow_ball hu.w1pLoc.aestronglyMeasurable_val hu_nn hBj_ball hδ (hs_pos j)
    have hst := (hstep hu hu_nn ha_nn (hR₁r.trans (hρ_gt (j + 1))) (hρ_dec j) hBj_Ω hδ
      (by linarith [hs_pos j]) (neg_ne_zero.2 (hs_pos j).ne') hint_j).2
    rw [show κ * (-s j) = -s (j + 1) by dsimp only [s]; rw [pow_succ]; ring] at hst
    have h_ratio_le : ρ j / ρ (j + 1) ≤ R₂ / R₁ := by
      rw [div_le_div_iff₀ (hR₁r.trans (hρ_gt (j + 1))) hR₁]; nlinarith [hρ_le j, hρ_gt (j + 1)]
    have h_gap_le : ρ j / (ρ j - ρ (j + 1)) ≤ (R₂ / (R₂ - R₁)) * (2 : ℝ) ^ (j + 1) := by
      rw [show ρ j - ρ (j + 1) = ((R₂ - R₁) / 2) * (2 : ℝ)⁻¹ ^ j * r by
        dsimp only [ρ]; rw [pow_succ]; ring, div_le_iff₀ (by positivity)]
      have hpow_canc : (2 : ℝ) ^ (j + 1) * (2 : ℝ)⁻¹ ^ j = 2 := by
        rw [pow_succ, mul_right_comm, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]
      calc ρ j ≤ R₂ * r := hρ_le j
        _ = (R₂ / (R₂ - R₁)) * ((2 : ℝ) ^ (j + 1) * (2 : ℝ)⁻¹ ^ j) * (((R₂ - R₁) / 2) * r) := by
            rw [hpow_canc]; field_simp [hR_gap.ne']
        _ = (R₂ / (R₂ - R₁)) * (2 : ℝ) ^ (j + 1) * (((R₂ - R₁) / 2) * (2 : ℝ)⁻¹ ^ j * r) := by ring
    have h_max_le : max 1 (|-s j| / (p - 1 - -s j)) ≤ 1 := by
      refine max_le le_rfl ?_
      rw [abs_neg, abs_of_pos (hs_pos j), div_le_one (by linarith [hs_pos j])]; linarith
    have h_coeff_le : K_step * (ρ j / ρ (j + 1)) ^ ((n : ℝ) / p) * (ρ j / (ρ j - ρ (j + 1))) *
        max 1 (|-s j| / (p - 1 - -s j)) ≤ B * (2 : ℝ) ^ (j + 1) := by
      have h1 : (ρ j / ρ (j + 1)) ^ ((n : ℝ) / p) ≤ (R₂ / R₁) ^ ((n : ℝ) / p) :=
        Real.rpow_le_rpow (div_nonneg (hR₁r.trans (hρ_gt j)).le (hR₁r.trans (hρ_gt (j + 1))).le)
          h_ratio_le (by positivity)
      have hK_bd : K_step * (R₂ / R₁) ^ ((n : ℝ) / p) * (R₂ / (R₂ - R₁)) ≤ B := le_max_right _ _
      have h_gap_nn : 0 ≤ ρ j / (ρ j - ρ (j + 1)) :=
        div_nonneg (hR₁r.trans (hρ_gt j)).le (sub_pos.2 (hρ_dec j)).le
      calc K_step * (ρ j / ρ (j + 1)) ^ ((n : ℝ) / p) * (ρ j / (ρ j - ρ (j + 1))) *
              max 1 (|-s j| / (p - 1 - -s j))
          ≤ K_step * (R₂ / R₁) ^ ((n : ℝ) / p) * ((R₂ / (R₂ - R₁)) * (2 : ℝ) ^ (j + 1)) * 1 := by
            gcongr
        _ = (K_step * (R₂ / R₁) ^ ((n : ℝ) / p) * (R₂ / (R₂ - R₁))) * (2 : ℝ) ^ (j + 1) := by ring
        _ ≤ B * (2 : ℝ) ^ (j + 1) := by gcongr
    have hAvg_j_nn : 0 ≤ ⨍ x in Metric.ball x₀ (ρ j), (u x + δ) ^ (-s j) ∂volume :=
      setAverage_add_rpow_nonneg (ae_restrict_of_ae_restrict_of_subset hBj_ball hu_nn) hδ
    have hAvg_j1_nn : 0 ≤ ⨍ x in Metric.ball x₀ (ρ (j + 1)), (u x + δ) ^ (-s (j + 1)) ∂volume :=
      setAverage_add_rpow_nonneg (ae_restrict_of_ae_restrict_of_subset
        ((Metric.ball_subset_ball (hρ_dec j).le).trans hBj_ball) hu_nn) hδ
    have hst' :
        (⨍ x in Metric.ball x₀ (ρ (j + 1)), (u x + δ) ^ (-s (j + 1)) ∂volume) ^ (1 / (κ * p)) ≤
          (B * (2 : ℝ) ^ (j + 1)) *
            (⨍ x in Metric.ball x₀ (ρ j), (u x + δ) ^ (-s j) ∂volume) ^ (1 / p) :=
      hst.trans (mul_le_mul_of_nonneg_right h_coeff_le (Real.rpow_nonneg hAvg_j_nn _))
    have h_pow := Real.rpow_le_rpow (Real.rpow_nonneg hAvg_j1_nn _) hst'
      (div_pos hp_pos (hs_pos j)).le
    rw [← Real.rpow_mul hAvg_j1_nn, Real.mul_rpow (by positivity) (Real.rpow_nonneg hAvg_j_nn _),
      ← Real.rpow_mul hAvg_j_nn,
      show 1 / (κ * p) * (p / s j) = 1 / s (j + 1) by
        dsimp only [s]; rw [pow_succ]; field_simp [hκ_pos.ne', hp_pos.ne', hσ.ne'],
      show 1 / p * (p / s j) = 1 / s j by field_simp [hp_pos.ne', (hs_pos j).ne'],
      show p / s j = (p / σ) * κ⁻¹ ^ j by
        dsimp only [s]; rw [inv_pow]; field_simp [hσ.ne', (pow_pos hκ_pos j).ne']] at h_pow
    exact h_pow
  have hI_prod : ∀ k : ℕ, I k ≤ C_prod * I 0 := fun k ↦ by
    have h_ind : ∀ m : ℕ, I m ≤ (∏ j ∈ Finset.range m, (B * (2 : ℝ) ^ (j + 1)) ^
        ((p / σ) * κ⁻¹ ^ j)) * I 0 := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
          rw [Finset.prod_range_succ, mul_comm (∏ _ ∈ _, _), mul_assoc]
          exact (hI_step m).trans (mul_le_mul_of_nonneg_left ih (by positivity))
    have hI0_nn : 0 ≤ I 0 := Real.rpow_nonneg (setAverage_add_rpow_nonneg
      (ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_closedBall.trans
        ((Metric.closedBall_subset_closedBall (hρ_le 0)).trans hBR₂)) hu_nn) hδ) _
    exact (h_ind k).trans (mul_le_mul_of_nonneg_right (hC_prod k) hI0_nn)
  have hI0_eq : I 0 = (⨍ x in Metric.ball x₀ (R₂ * r), (u x + δ) ^ (-σ) ∂volume) ^ (1 / σ) := by
    dsimp only [I, ρ, s]; rw [pow_zero, mul_one, add_sub_cancel, pow_zero, mul_one]
  set m_inf : ℝ := essInfOn (Metric.ball x₀ (R₁ * r)) (fun x ↦ u x + δ)
  have hB1_pos : volume (Metric.ball x₀ (R₁ * r)) ≠ 0 := (measure_ball_pos volume x₀ hR₁r).ne'
  have hB1_Ω : Metric.ball x₀ (R₁ * r) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    (Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hR₁₂.le hr.le)).trans
      (Metric.ball_subset_closedBall.trans hBR₂)
  have hB1_nn : 0 ≤ᵐ[volume.restrict (Metric.ball x₀ (R₁ * r))] fun x ↦ u x + δ :=
    (ae_restrict_of_ae_restrict_of_subset hB1_Ω hu_nn).mono fun _ hux ↦ by
      linarith [show 0 ≤ u _ from hux]
  have hm_pos : 0 < m_inf := hδ.trans_le ((le_essInfOn_iff hB1_pos hB1_nn).2
    ((ae_restrict_of_ae_restrict_of_subset hB1_Ω hu_nn).mono fun _ hux ↦ by
      linarith [show 0 ≤ u _ from hux]))
  have h_inv_bound : ∀ t : ℝ, m_inf < t → t⁻¹ ≤ C_prod * I 0 := fun t ht ↦ by
    have ht_pos : 0 < t := hm_pos.trans ht
    set S_t : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball x₀ (R₁ * r) ∩ {x | u x + δ < t}
    have hS_pos : volume S_t ≠ 0 := by
      intro h0
      have hae : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ (R₁ * r)), t ≤ u x + δ := by
        rw [ae_iff, Measure.restrict_apply₀' measurableSet_ball.nullMeasurableSet]
        rw [show {x | ¬ t ≤ u x + δ} ∩ Metric.ball x₀ (R₁ * r) = S_t by
          ext x; simp [S_t, and_comm]]
        exact h0
      linarith [(le_essInfOn_iff hB1_pos hB1_nn).2 hae]
    have hS_top : volume S_t ≠ ⊤ :=
      ne_of_lt ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top)
    have hS_rpos : 0 < volume.real S_t := ENNReal.toReal_pos hS_pos hS_top
    have hBR₂_rpos : 0 < volume.real (Metric.ball x₀ (R₂ * r)) :=
      ENNReal.toReal_pos (measure_ball_pos volume x₀ (mul_pos hR₂ hr)).ne' measure_ball_lt_top.ne
    set θ : ℝ := volume.real S_t / volume.real (Metric.ball x₀ (R₂ * r))
    have hθ_pos : 0 < θ := div_pos hS_rpos hBR₂_rpos
    have h_lb_k : ∀ k : ℕ, θ ^ (1 / s k) * t⁻¹ ≤ C_prod * I 0 := fun k ↦ by
      have hB_k_Ω : Metric.ball x₀ (ρ k) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
        Metric.ball_subset_closedBall.trans
          ((Metric.closedBall_subset_closedBall (hρ_le k)).trans hBR₂)
      have hint_k := integrableOn_add_neg_rpow_ball hu.w1pLoc.aestronglyMeasurable_val hu_nn
        hB_k_Ω hδ (hs_pos k)
      have hS_sub_k : S_t ⊆ Metric.ball x₀ (ρ k) :=
        inter_subset_left.trans (Metric.ball_subset_ball (hρ_gt k).le)
      have h_int_lb : volume.real S_t * t ^ (-s k) ≤
          ∫ x in Metric.ball x₀ (ρ k), (u x + δ) ^ (-s k) ∂volume := by
        have h1 : volume.real S_t * t ^ (-s k) = ∫ _ in S_t, t ^ (-s k) ∂volume := by
          rw [setIntegral_const, smul_eq_mul]
        have h2 : (∫ _ in S_t, t ^ (-s k) ∂volume) ≤ ∫ x in S_t, (u x + δ) ^ (-s k) ∂volume := by
          refine integral_mono_ae (integrableOn_const hS_top) (hint_k.mono_set hS_sub_k) ?_
          have hS_meas : NullMeasurableSet S_t volume := by
            have huB1_sm := hu.w1pLoc.aestronglyMeasurable_val.mono_measure
              (Measure.restrict_mono hB1_Ω le_rfl)
            let v₀ := huB1_sm.mk u
            have heq : volume (Metric.ball x₀ (R₁ * r) ∩ {x | u x ≠ v₀ x}) = 0 := by
              have hae := ae_iff.1 huB1_sm.ae_eq_mk
              rw [Measure.restrict_apply₀' measurableSet_ball.nullMeasurableSet] at hae
              have hset : {x | ¬ u x = v₀ x} ∩ Metric.ball x₀ (R₁ * r) =
                  Metric.ball x₀ (R₁ * r) ∩ {x | u x ≠ v₀ x} := by ext x; simp [ne_eq, and_comm]
              rwa [hset] at hae
            have hm₀ : NullMeasurableSet (Metric.ball x₀ (R₁ * r) ∩ {x | v₀ x + δ < t}) volume :=
              measurableSet_ball.nullMeasurableSet.inter (measurableSet_lt
                (huB1_sm.stronglyMeasurable_mk.measurable.add measurable_const)
                measurable_const).nullMeasurableSet
            refine hm₀.congr ?_; filter_upwards [compl_mem_ae_iff.2 heq] with x hx
            by_cases hxB : x ∈ Metric.ball x₀ (R₁ * r)
            · simp [S_t, hxB, by_contra fun hne ↦ hx ⟨hxB, hne⟩]
            · simp [S_t, hxB]
          filter_upwards [ae_restrict_mem₀ hS_meas, ae_restrict_of_ae_restrict_of_subset hS_sub_k
            (ae_restrict_of_ae_restrict_of_subset hB_k_Ω hu_nn)] with x hxS hux
          exact Real.rpow_le_rpow_of_nonpos (by linarith [show 0 ≤ u x from hux]) hxS.2.le
            (neg_nonpos.2 (hs_pos k).le)
        have h3 : (∫ x in S_t, (u x + δ) ^ (-s k) ∂volume) ≤
            ∫ x in Metric.ball x₀ (ρ k), (u x + δ) ^ (-s k) ∂volume :=
          setIntegral_mono_set hint_k ((ae_restrict_of_ae_restrict_of_subset hB_k_Ω hu_nn).mono
            fun _ hux ↦ Real.rpow_nonneg (by linarith [show 0 ≤ u _ from hux]) _)
            hS_sub_k.eventuallySubset
        exact h1.le.trans (h2.trans h3)
      have h_vol_k_le : volume.real (Metric.ball x₀ (ρ k)) ≤
          volume.real (Metric.ball x₀ (R₂ * r)) :=
        measureReal_mono (Metric.ball_subset_ball (hρ_le k)) measure_ball_lt_top.ne
      have h_vol_k_pos : 0 < volume.real (Metric.ball x₀ (ρ k)) := ENNReal.toReal_pos
        (measure_ball_pos volume x₀ (hR₁r.trans (hρ_gt k))).ne' measure_ball_lt_top.ne
      have h_avg_lb : θ * t ^ (-s k) ≤ ⨍ x in Metric.ball x₀ (ρ k), (u x + δ) ^ (-s k) ∂volume := by
        rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div]
        calc θ * t ^ (-s k)
            = (volume.real S_t * t ^ (-s k)) / volume.real (Metric.ball x₀ (R₂ * r)) := by
              dsimp only [θ]; ring
          _ ≤ (volume.real S_t * t ^ (-s k)) / volume.real (Metric.ball x₀ (ρ k)) :=
              div_le_div_of_nonneg_left (mul_nonneg hS_rpos.le (Real.rpow_nonneg ht_pos.le _))
                h_vol_k_pos h_vol_k_le
          _ ≤ (∫ x in Metric.ball x₀ (ρ k), (u x + δ) ^ (-s k) ∂volume) /
                volume.real (Metric.ball x₀ (ρ k)) := by gcongr
      have h_pow_lb := Real.rpow_le_rpow (mul_nonneg hθ_pos.le (Real.rpow_nonneg ht_pos.le _))
        h_avg_lb (div_pos one_pos (hs_pos k)).le
      rw [Real.mul_rpow hθ_pos.le (Real.rpow_nonneg ht_pos.le _), ← Real.rpow_mul ht_pos.le,
        neg_mul, mul_one_div_cancel (hs_pos k).ne', Real.rpow_neg_one] at h_pow_lb
      exact h_pow_lb.trans (hI_prod k)
    have h_inv_s_zero : Tendsto (fun k : ℕ ↦ 1 / s k) atTop (nhds 0) := by
      rw [show (fun k : ℕ ↦ 1 / s k) = fun k ↦ σ⁻¹ * κ⁻¹ ^ k by
        ext k; dsimp only [s]; rw [inv_pow]; field_simp [hσ.ne', (pow_pos hκ_pos k).ne']]
      simpa using (tendsto_const_nhds (x := σ⁻¹)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hκ_inv0.le hκ_inv1)
    have h_tend : Tendsto (fun k : ℕ ↦ θ ^ (1 / s k) * t⁻¹) atTop (nhds t⁻¹) := by
      have h1 : Tendsto (fun k : ℕ ↦ θ ^ (1 / s k)) atTop (nhds 1) := by
        simpa only [Function.comp_def, Real.rpow_zero] using
          (Real.continuousAt_const_rpow hθ_pos.ne').tendsto.comp h_inv_s_zero
      simpa only [one_mul] using h1.mul tendsto_const_nhds
    exact le_of_tendsto h_tend (Eventually.of_forall h_lb_k)
  have h_inv_m : m_inf⁻¹ ≤ C_prod * I 0 := by
    have h_seq : Tendsto (fun k : ℕ ↦ (m_inf + ((k : ℝ) + 1)⁻¹)⁻¹) atTop (nhds m_inf⁻¹) := by
      have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact (by simpa using (tendsto_const_nhds (x := m_inf)).add h0 :
        Tendsto (fun k : ℕ ↦ m_inf + ((k : ℝ) + 1)⁻¹) atTop (nhds m_inf)).inv₀ hm_pos.ne'
    exact le_of_tendsto h_seq (Eventually.of_forall fun k ↦
      h_inv_bound _ (lt_add_of_pos_right m_inf (by positivity)))
  have h_mul := mul_le_mul_of_nonneg_right h_inv_m hm_pos.le
  rwa [inv_mul_cancel₀ hm_pos.ne', hI0_eq] at h_mul

end MoserChains

/-! ### Quasilinear `u`-Dependent Supersolutions: Crossover and Moser Iteration -/

section QuasilinearSupersolMoser

variable {n : ℕ}

private lemma isWeakDivSupersol_of_isWeakQuasilinearSupersol {p C₁ C₂ : ℝ}
    {Ω V : Opens (EuclideanSpace ℝ (Fin n))} (hV : V ≤ Ω)
    {A : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hAc : IsCaratheodoryOp A) (hAp : IsPStructure p C₁ C₂ A)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hsol : IsWeakQuasilinearSupersol p Ω A 0 u) :
    ∃ (A' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (gu : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      IsWeakDivSupersol p C₁ C₂ A' V u gu 0 := by
  classical
  rcases hsol with ⟨gu, hgu, _, hineq⟩
  let E := EuclideanSpace ℝ (Fin n)
  let u₀ : E → ℝ := Set.indicator (Ω : Set E) (hgu.aestronglyMeasurable.mk u)
  have hu₀_meas : Measurable u₀ :=
    hgu.aestronglyMeasurable.stronglyMeasurable_mk.measurable.indicator Ω.isOpen.measurableSet
  let S_bad : Set E :=
    toMeasurable volume {x : E | ¬ Continuous (fun q : ℝ × E ↦ A x q.1 q.2)}
  have hS_meas : MeasurableSet S_bad := measurableSet_toMeasurable _ _
  have hS_zero : volume S_bad = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 hAc.2
  have hnot_bad : ∀ x, x ∉ S_bad → Continuous (fun q : ℝ × E ↦ A x q.1 q.2) := fun x hx ↦ by
    by_contra hnc; exact hx (subset_toMeasurable volume _ hnc)
  let A' : E → E → E := fun x ξ ↦ if x ∈ S_bad then A x 0 ξ else A x (u₀ x) ξ
  have hA'_ell : IsCaratheodoryPElliptic p C₁ C₂ A' := by
    refine ⟨hAp.2.2.1, hAp.1, hAp.2.1, fun ξ ↦ ?_, ?_, ?_, ?_⟩
    · let seq : ℕ → SimpleFunc E ℝ := SimpleFunc.approxOn u₀ hu₀_meas Set.univ 0 trivial
      have hseq_m :
          ∀ k, Measurable (fun x ↦ if x ∈ S_bad then A x 0 ξ else A x (seq k x) ξ) := by
        intro k
        have heq : (fun x ↦ A x (seq k x) ξ) =
            fun x ↦ ∑ c ∈ (seq k).range, ((seq k) ⁻¹' {c}).indicator (fun y ↦ A y c ξ) x := by
          funext x; symm
          refine (@Finset.sum_eq_single _ E _ (seq k).range
            (fun c ↦ ((seq k) ⁻¹' {c}).indicator (fun y ↦ A y c ξ) x) (seq k x)
            (fun c _ hne ↦ indicator_of_notMem (s := (seq k) ⁻¹' {c})
              (fun hx ↦ hne (Set.mem_singleton_iff.1 hx).symm) _)
            (fun hmem ↦ absurd (SimpleFunc.mem_range_self (seq k) x) hmem)).trans ?_
          exact indicator_of_mem (s := (seq k) ⁻¹' {seq k x}) (Set.mem_singleton (seq k x)) _
        exact Measurable.ite hS_meas (hAc.1 0 ξ) (heq ▸ Finset.measurable_sum _ fun c _ ↦
          (hAc.1 c ξ).indicator ((seq k).measurableSet_preimage {c}))
      refine measurable_of_tendsto_metrizable hseq_m (tendsto_pi_nhds.2 fun x ↦ ?_)
      by_cases hx : x ∈ S_bad
      · simp [A', hx]
      · simp only [A', hx, ite_false]
        exact ((hnot_bad x hx).comp
          (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp
          (SimpleFunc.tendsto_approxOn hu₀_meas trivial (by simp))
    · filter_upwards [compl_mem_ae_iff.2 hS_zero] with x hx
      exact ((hnot_bad x hx).comp ((continuous_const : Continuous fun _ : E ↦ u₀ x).prodMk
        continuous_id)).congr fun ξ ↦ by dsimp only [A']; rw [ite_eq_right hx]; rfl
    · filter_upwards [hAp.2.2.2] with x hx ξ; dsimp only [A']; split_ifs <;> exact (hx _ ξ).1
    · filter_upwards [hAp.2.2.2] with x hx ξ; dsimp only [A']; split_ifs <;> exact (hx _ ξ).2
  have hguV := hgu.mono hV
  refine ⟨A', gu, hA'_ell, ⟨hguV.aestronglyMeasurable, hguV.aestronglyMeasurable_grad,
    fun _ _ _ hcb ↦ (hguV.memLp_ball hcb).1, fun _ _ _ hcb ↦ (hguV.memLp_ball hcb).2,
    hguV.hasWeakFDerivOn⟩, locallyIntegrableOn_const 0, fun φ hφ hφc hφV hφ0 ↦ ?_⟩
  have hφΩ : tsupport φ ⊆ (Ω : Set E) := hφV.trans hV
  have h0 : 0 ≤ ∫ x in (Ω : Set E), ⟪A x (u x) (gu x), ∇ φ x⟫_ℝ ∂volume := by
    simpa using hineq ⟨φ, hφ, hφc, hφΩ⟩ hφ0
  have h_ae : ∀ᵐ x ∂volume.restrict (V : Set E), A' x (gu x) = A x (u x) (gu x) := by
    have hu_mk := ae_restrict_of_ae_restrict_of_subset hV hgu.aestronglyMeasurable.ae_eq_mk
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.2 hS_zero), hu_mk,
      ae_restrict_mem V.isOpen.measurableSet] with x hxS hux hxV
    have hx_eq : hgu.aestronglyMeasurable.mk u x = u x := hux.symm
    simp only [A', hxS, ite_false, u₀, Set.indicator_of_mem (hV hxV), hx_eq]
  have h_eqV : ∫ x in (Ω : Set E), ⟪A x (u x) (gu x), ∇ φ x⟫_ℝ ∂volume =
      ∫ x in (V : Set E), ⟪A' x (gu x), ∇ φ x⟫_ℝ ∂volume := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
          simp [gradient_of_notMem_tsupport (fun h ↦ hx (hφΩ h))]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
        simp [gradient_of_notMem_tsupport (fun h ↦ hx (hφV h))])]
    refine integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' V.isOpen.measurableSet).1 h_ae] with x hx
    by_cases hxV : x ∈ (V : Set E)
    · rw [hx hxV]
    · simp [gradient_of_notMem_tsupport (fun h ↦ hxV (hφV h))]
  rw [show ∫ x in (V : Set E), (0 : E → ℝ) x * φ x ∂volume = 0 by simp, ← h_eqV]; exact h0

private lemma isWeakDivSupersol_ball_of_quasilinear {p C₁ C₂ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hAc : IsCaratheodoryOp A) (hAp : IsPStructure p C₁ C₂ A)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hsol : IsWeakQuasilinearSupersol p Ω A 0 u)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hcbΩ : Metric.closedBall x₀ R ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ (A' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (gu : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      IsWeakDivSupersol p C₁ C₂ A' ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ u gu 0 ∧
        0 ≤ᵐ[volume.restrict (Metric.ball x₀ R)] (0 : EuclideanSpace ℝ (Fin n) → ℝ) := by
  obtain ⟨A', gu, hdiv⟩ := isWeakDivSupersol_of_isWeakQuasilinearSupersol
    (V := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩) (Metric.ball_subset_closedBall.trans hcbΩ)
    hAc hAp hsol
  exact ⟨A', gu, hdiv, ae_of_all _ fun _ ↦ le_rfl⟩

private lemma setLAverage_ball_eq_ofReal_setAverage {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hR : 0 < R) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IntegrableOn f (Metric.ball x₀ R) volume)
    (hf_nn : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ R), 0 ≤ f x) :
    (⨍⁻ x in Metric.ball x₀ R, ENNReal.ofReal (f x) ∂volume) =
      ENNReal.ofReal (⨍ x in Metric.ball x₀ R, f x ∂volume) := by
  have hB0 : volume (Metric.ball x₀ R) ≠ 0 := (measure_ball_pos volume x₀ hR).ne'
  have hBtop : volume (Metric.ball x₀ R) ≠ ⊤ := measure_ball_lt_top.ne
  rw [setLAverage_eq, setAverage_eq, smul_eq_mul, inv_mul_eq_div,
    ← ofReal_integral_eq_lintegral_ofReal hf hf_nn, Measure.real_def,
    ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hB0 hBtop), ENNReal.ofReal_toReal hBtop]

private lemma setLAverage_ball_mono_radius {x₀ : EuclideanSpace ℝ (Fin n)} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂) (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    (⨍⁻ x in Metric.ball x₀ r₁, f x ∂volume) ≤
      ENNReal.ofReal ((r₂ / r₁) ^ n) * ⨍⁻ x in Metric.ball x₀ r₂, f x ∂volume := by
  have hr₂ : 0 < r₂ := hr₁.trans_le h12
  have hvol_r :
      volume.real (Metric.ball x₀ r₂) = (r₂ / r₁) ^ n * volume.real (Metric.ball x₀ r₁) := by
    have hsc : r₂ = (r₂ / r₁) * r₁ := (div_mul_cancel₀ r₂ hr₁.ne').symm
    conv_lhs => rw [hsc]
    exact volume_real_ball_mul_pos x₀ (div_pos hr₂ hr₁) hr₁
  have hvol : volume (Metric.ball x₀ r₂) =
      ENNReal.ofReal ((r₂ / r₁) ^ n) * volume (Metric.ball x₀ r₁) := by
    rw [← ENNReal.ofReal_toReal measure_ball_lt_top.ne, ← Measure.real_def, hvol_r,
      ENNReal.ofReal_mul (by positivity), Measure.real_def,
      ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  have hc0 : ENNReal.ofReal ((r₂ / r₁) ^ n) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [setLAverage_eq, setLAverage_eq, hvol, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top), ← mul_assoc, ← mul_assoc,
    ENNReal.mul_inv_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
  exact mul_le_mul' le_rfl (lintegral_mono_set (Metric.ball_subset_ball h12))

private lemma setLAverage_ball_mono_rpow {x₀ : EuclideanSpace ℝ (Fin n)} {r R₁ R₂ q : ℝ}
    (hr : 0 < r) (hR₁ : 0 < R₁) (h12 : R₁ ≤ R₂) (hq : 0 < q)
    (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    (⨍⁻ x in Metric.ball x₀ (R₁ * r), f x ∂volume) ^ (1 / q) ≤
      ENNReal.ofReal (((R₂ / R₁) ^ n) ^ (1 / q)) *
        (⨍⁻ x in Metric.ball x₀ (R₂ * r), f x ∂volume) ^ (1 / q) := by
  have h1 := setLAverage_ball_mono_radius (x₀ := x₀) (mul_pos hR₁ hr)
    (mul_le_mul_of_nonneg_right h12 hr.le) f
  rw [mul_div_mul_right _ _ hr.ne'] at h1
  have h2 := ENNReal.rpow_le_rpow h1 (by positivity : 0 ≤ 1 / q)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_pos (pow_pos (div_pos (hR₁.trans_le h12) hR₁) n)] at h2

private lemma setLAverage_ball_add_rpow_eq_ofReal {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hR : 0 < R) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_nn : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ R), 0 ≤ u x) {δ q : ℝ} (hδ : 0 < δ) (hq : 0 < q)
    (hint : IntegrableOn (fun x ↦ (u x + δ) ^ q) (Metric.ball x₀ R) volume) :
    (⨍⁻ x in Metric.ball x₀ R, ENNReal.ofReal (u x + δ) ^ q ∂volume) ^ (1 / q) =
      ENNReal.ofReal ((⨍ x in Metric.ball x₀ R, (u x + δ) ^ q ∂volume) ^ (1 / q)) := by
  have hcongr : (⨍⁻ x in Metric.ball x₀ R, ENNReal.ofReal (u x + δ) ^ q ∂volume) =
      ⨍⁻ x in Metric.ball x₀ R, ENNReal.ofReal ((u x + δ) ^ q) ∂volume := by
    rw [setLAverage_eq, setLAverage_eq]; congr 1
    refine lintegral_congr_ae (hu_nn.mono fun x hux ↦ ?_)
    have hv : 0 < u x + δ := by linarith [show 0 ≤ u x from hux]
    dsimp only; rw [ENNReal.ofReal_rpow_of_pos hv]
  rw [hcongr, setLAverage_ball_eq_ofReal_setAverage hR hint
    (hu_nn.mono fun _ hux ↦ Real.rpow_nonneg (by linarith [show 0 ≤ u _ from hux]) _),
    ENNReal.ofReal_rpow_of_nonneg (setAverage_add_rpow_nonneg hu_nn hδ) (by positivity)]

private lemma setLAverage_ball_rpow_le {x₀ : EuclideanSpace ℝ (Fin n)} {R s q : ℝ}
    (hR : 0 < R) (hs : 0 < s) (hsq : s ≤ q) {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Metric.ball x₀ R))) :
    (⨍⁻ x in Metric.ball x₀ R, f x ^ s ∂volume) ^ (1 / s) ≤
      (⨍⁻ x in Metric.ball x₀ R, f x ^ q ∂volume) ^ (1 / q) := by
  rcases eq_or_lt_of_le hsq with rfl | hlt
  · exact le_rfl
  have hB0 : volume (Metric.ball x₀ R) ≠ 0 := (measure_ball_pos volume x₀ hR).ne'
  have hBtop : volume (Metric.ball x₀ R) ≠ ⊤ := measure_ball_lt_top.ne
  have hq : 0 < q := hs.trans hlt
  have hconj : (q / s).HolderConjugate (q / (q - s)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hs).2 hlt, ?_⟩
    field_simp [hs.ne', hq.ne', (sub_pos.2 hlt).ne']; ring
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Metric.ball x₀ R)) hconj
    (hf.pow_const s) (aemeasurable_const : AEMeasurable (fun _ ↦ (1 : ℝ≥0∞)) _)
  have hpow : (fun x ↦ (f x ^ s) ^ (q / s)) = fun x ↦ f x ^ q := by
    ext x; rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hs.ne']
  have h1pow : (∫⁻ _ in Metric.ball x₀ R, (1 : ℝ≥0∞) ^ (q / (q - s)) ∂volume) ^
      ((q - s) / q) = volume (Metric.ball x₀ R) ^ ((q - s) / q) := by
    simp [ENNReal.one_rpow]
  change (∫⁻ x in Metric.ball x₀ R, f x ^ s * (1 : ℝ≥0∞) ∂volume) ≤ _ at hholder
  simp only [mul_one, hpow, one_div, inv_div] at hholder
  rw [h1pow] at hholder
  have hint_le : ∫⁻ x in Metric.ball x₀ R, f x ^ s ∂volume ≤
      (⨍⁻ x in Metric.ball x₀ R, f x ^ q ∂volume) ^ (s / q) * volume (Metric.ball x₀ R) := by
    have hsplit : ∫⁻ x in Metric.ball x₀ R, f x ^ q ∂volume =
        (⨍⁻ x in Metric.ball x₀ R, f x ^ q ∂volume) * volume (Metric.ball x₀ R) := by
      rw [setLAverage_eq, ENNReal.div_mul_cancel hB0 hBtop]
    calc ∫⁻ x in Metric.ball x₀ R, f x ^ s ∂volume
        ≤ ((⨍⁻ x in Metric.ball x₀ R, f x ^ q ∂volume) * volume (Metric.ball x₀ R)) ^ (s / q) *
            volume (Metric.ball x₀ R) ^ ((q - s) / q) := by rwa [← hsplit]
      _ = (⨍⁻ x in Metric.ball x₀ R, f x ^ q ∂volume) ^ (s / q) *
            (volume (Metric.ball x₀ R) ^ (s / q) * volume (Metric.ball x₀ R) ^ ((q - s) / q)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), mul_assoc]
      _ = (⨍⁻ x in Metric.ball x₀ R, f x ^ q ∂volume) ^ (s / q) * volume (Metric.ball x₀ R) := by
          rw [← ENNReal.rpow_add _ _ hB0 hBtop,
            show s / q + (q - s) / q = 1 by field_simp [hq.ne']; ring, ENNReal.rpow_one]
  have havg_le : ⨍⁻ x in Metric.ball x₀ R, f x ^ s ∂volume ≤
      (⨍⁻ x in Metric.ball x₀ R, f x ^ q ∂volume) ^ (s / q) := by
    rw [setLAverage_eq, ENNReal.div_le_iff hB0 hBtop]
    exact hint_le
  have hrp := ENNReal.rpow_le_rpow havg_le (by positivity : 0 ≤ 1 / s)
  rwa [← ENNReal.rpow_mul, show (s / q) * (1 / s) = 1 / q by field_simp [hs.ne', hq.ne']] at hrp

private lemma volume_ball_eq_ofReal_pow [NeZero n] (x : EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball x r) =
      ENNReal.ofReal (r ^ n) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1, 0, by simp⟩⟩
  simpa only [finrank_euclideanSpace_fin] using
    MeasureTheory.Measure.addHaar_ball volume x hr.le

private lemma log_crossover_cover [NeZero n] {x₀ : EuclideanSpace ℝ (Fin n)} {r τ : ℝ}
    (hr : 0 < r) (hτ : 1 < τ) {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv_m : Measurable v)
    {q C₀ : ℝ} (hq : 0 < q) (hC₀ : 0 < C₀) (hv_pos : ∀ x, 0 < v x)
    (hJN_local : ∀ z : EuclideanSpace ℝ (Fin n),
      dist z x₀ < r + (τ - 1) / (8 * √(n : ℝ)) * r →
      (⨍⁻ x in Metric.ball z ((τ - 1) / (8 * √(n : ℝ)) * r),
          ENNReal.ofReal (v x) ^ q ∂volume) *
        (⨍⁻ x in Metric.ball z ((τ - 1) / (8 * √(n : ℝ)) * r),
          ENNReal.ofReal ((v x)⁻¹) ^ q ∂volume) ≤
        ENNReal.ofReal C₀) :
    let ratio_δ := (τ - 1) / (8 * √(n : ℝ))
    let C_step := (4 : ℝ) ^ n * C₀
    let M_ch := Nat.ceil (8 * √(n : ℝ) / (τ - 1)) + 2
    let B_nat := Nat.ceil (8 * (n : ℝ) / (τ - 1)) + 1
    let N_grid : ℝ := ((2 * B_nat + 1 : ℕ) : ℝ) ^ n
    (⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal (v x) ^ q ∂volume) *
      (⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal ((v x)⁻¹) ^ q ∂volume) ≤
      ENNReal.ofReal ((ratio_δ ^ n * N_grid * C_step ^ M_ch) ^ 2 * C₀) := by
  dsimp only
  have hN_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  have hsN_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hN_pos
  have hτ_sub : 0 < τ - 1 := sub_pos.2 hτ
  set ratio_δ : ℝ := (τ - 1) / (8 * √(n : ℝ))
  have hratio_pos : 0 < ratio_δ := by dsimp only [ratio_δ]; positivity
  set δ_rad : ℝ := ratio_δ * r
  have hδ_rad : 0 < δ_rad := mul_pos hratio_pos hr
  set C_step : ℝ := (4 : ℝ) ^ n * C₀
  have hC_step : 0 < C_step := by dsimp only [C_step]; positivity
  set M_ch : ℕ := Nat.ceil (8 * √(n : ℝ) / (τ - 1)) + 2
  set B_nat : ℕ := Nat.ceil (8 * (n : ℝ) / (τ - 1)) + 1
  set B_int : ℤ := (B_nat : ℤ)
  set N_grid : ℝ := ((2 * B_nat + 1 : ℕ) : ℝ) ^ n
  change ∀ z : EuclideanSpace ℝ (Fin n), dist z x₀ < r + δ_rad →
    (⨍⁻ x in Metric.ball z δ_rad, ENNReal.ofReal (v x) ^ q ∂volume) *
      (⨍⁻ x in Metric.ball z δ_rad, ENNReal.ofReal ((v x)⁻¹) ^ q ∂volume) ≤
      ENNReal.ofReal C₀ at hJN_local
  let I_pos : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun z ↦ ⨍⁻ x in Metric.ball z δ_rad, ENNReal.ofReal (v x) ^ q ∂volume
  let I_neg : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun z ↦ ⨍⁻ x in Metric.ball z δ_rad, ENNReal.ofReal ((v x)⁻¹) ^ q ∂volume
  have hm_sub : ∀ a b : EuclideanSpace ℝ (Fin n), dist a b < δ_rad →
      Metric.ball ((2 : ℝ)⁻¹ • (a + b)) (δ_rad / 2) ⊆ Metric.ball a δ_rad := fun a b hab x hx ↦ by
    have hdm : dist ((2 : ℝ)⁻¹ • (a + b)) a < δ_rad / 2 := by
      rw [dist_eq_norm, show (2 : ℝ)⁻¹ • (a + b) - a = (2 : ℝ)⁻¹ • (b - a) by module, norm_smul,
        Real.norm_of_nonneg (by positivity), ← dist_eq_norm, dist_comm]; linarith
    rw [Metric.mem_ball] at hx ⊢; linarith [dist_triangle x ((2 : ℝ)⁻¹ • (a + b)) a]
  have havg_half : ∀ {m_pt z : EuclideanSpace ℝ (Fin n)}
      (F : EuclideanSpace ℝ (Fin n) → ℝ≥0∞),
      Metric.ball m_pt (δ_rad / 2) ⊆ Metric.ball z δ_rad →
      ⨍⁻ x in Metric.ball m_pt (δ_rad / 2), F x ∂volume ≤
        ENNReal.ofReal ((2 : ℝ) ^ n) * ⨍⁻ x in Metric.ball z δ_rad, F x ∂volume :=
    fun {m_pt z} F hsub ↦ by
      have hvol : volume (Metric.ball z δ_rad) =
          ENNReal.ofReal ((2 : ℝ) ^ n) * volume (Metric.ball m_pt (δ_rad / 2)) := by
        rw [volume_ball_eq_ofReal_pow z hδ_rad, volume_ball_eq_ofReal_pow m_pt (by positivity),
          ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; rw [← mul_pow]; congr 1; ring
      have hc0 : ENNReal.ofReal ((2 : ℝ) ^ n) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
      rw [setLAverage_eq, setLAverage_eq, hvol, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
        ENNReal.mul_inv (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top), ← mul_assoc, ← mul_assoc,
        ENNReal.mul_inv_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
      exact mul_le_mul' le_rfl (lintegral_mono_set hsub)
  have hoverlap_pair : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin n), dist z₁ z₂ < δ_rad →
      1 ≤ ENNReal.ofReal ((4 : ℝ) ^ n) * (I_pos z₁ * I_neg z₂) := fun z₁ z₂ hz₁₂ ↦ by
    let m_pt : EuclideanSpace ℝ (Fin n) := (2 : ℝ)⁻¹ • (z₁ + z₂)
    have hm1 : Metric.ball m_pt (δ_rad / 2) ⊆ Metric.ball z₁ δ_rad := hm_sub z₁ z₂ hz₁₂
    have hm2 : Metric.ball m_pt (δ_rad / 2) ⊆ Metric.ball z₂ δ_rad := by
      simpa only [m_pt, add_comm z₁ z₂] using hm_sub z₂ z₁ (by rw [dist_comm]; exact hz₁₂)
    let B_m : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball m_pt (δ_rad / 2)
    let f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (v x) ^ (q / 2)
    let g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((v x)⁻¹) ^ (q / 2)
    have hBm0 : volume B_m ≠ 0 := (measure_ball_pos volume m_pt (by positivity)).ne'
    have hBmtop : volume B_m ≠ ⊤ := measure_ball_lt_top.ne
    have hfg_eq : (fun _ ↦ (1 : ℝ≥0∞)) =ᵐ[volume.restrict B_m] (f * g) :=
      ae_of_all _ fun x ↦ by
        have hxv := hv_pos x; dsimp only [Pi.mul_apply, f, g]
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.ofReal_mul hxv.le,
          mul_inv_cancel₀ hxv.ne', ENNReal.ofReal_one, ENNReal.one_rpow]
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict B_m) (f := f) (g := g)
      Real.HolderConjugate.two_two
      ((ENNReal.continuous_ofReal.measurable.comp hv_m).pow_const (q / 2)).aemeasurable.restrict
      ((ENNReal.continuous_ofReal.measurable.comp hv_m.inv).pow_const (q / 2)).aemeasurable.restrict
    rw [← lintegral_congr_ae hfg_eq, setLIntegral_one] at hcs
    have hf2 : (fun x ↦ f x ^ (2 : ℝ)) = fun x ↦ ENNReal.ofReal (v x) ^ q := by
      ext x; dsimp only [f]; rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ two_ne_zero]
    have hg2 : (fun x ↦ g x ^ (2 : ℝ)) = fun x ↦ ENNReal.ofReal ((v x)⁻¹) ^ q := by
      ext x; dsimp only [g]; rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ two_ne_zero]
    rw [hf2, hg2] at hcs
    have hcs2 := ENNReal.rpow_le_rpow hcs zero_le_two
    rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show (1 / (2 : ℝ)) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one,
      ENNReal.rpow_two] at hcs2
    have havg_sq : 1 ≤ (⨍⁻ x in B_m, ENNReal.ofReal (v x) ^ q ∂volume) *
        (⨍⁻ x in B_m, ENNReal.ofReal ((v x)⁻¹) ^ q ∂volume) := by
      rw [setLAverage_eq, setLAverage_eq, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
      have hV2 : (volume B_m)⁻¹ * (volume B_m)⁻¹ = (volume B_m ^ 2)⁻¹ := by
        rw [sq, ENNReal.mul_inv (Or.inl hBm0) (Or.inl hBmtop)]
      calc (1 : ℝ≥0∞) = (volume B_m ^ 2)⁻¹ * (volume B_m ^ 2) :=
            (ENNReal.inv_mul_cancel (pow_ne_zero 2 hBm0) (ENNReal.pow_ne_top hBmtop)).symm
        _ ≤ (volume B_m ^ 2)⁻¹ * ((∫⁻ x in B_m, ENNReal.ofReal (v x) ^ q ∂volume) *
              (∫⁻ x in B_m, ENNReal.ofReal ((v x)⁻¹) ^ q ∂volume)) := mul_le_mul' le_rfl hcs2
        _ = ((volume B_m)⁻¹ * ∫⁻ x in B_m, ENNReal.ofReal (v x) ^ q ∂volume) *
              ((volume B_m)⁻¹ * ∫⁻ x in B_m, ENNReal.ofReal ((v x)⁻¹) ^ q ∂volume) := by
            rw [← hV2]; ring
    calc (1 : ℝ≥0∞) ≤ (⨍⁻ x in B_m, ENNReal.ofReal (v x) ^ q ∂volume) *
            (⨍⁻ x in B_m, ENNReal.ofReal ((v x)⁻¹) ^ q ∂volume) := havg_sq
      _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ n) * I_pos z₁) *
            (ENNReal.ofReal ((2 : ℝ) ^ n) * I_neg z₂) :=
          mul_le_mul' (havg_half _ hm1) (havg_half _ hm2)
      _ = ENNReal.ofReal ((4 : ℝ) ^ n) * (I_pos z₁ * I_neg z₂) := by
          rw [show (ENNReal.ofReal ((2 : ℝ) ^ n) * I_pos z₁) *
              (ENNReal.ofReal ((2 : ℝ) ^ n) * I_neg z₂) =
              (ENNReal.ofReal ((2 : ℝ) ^ n) * ENNReal.ofReal ((2 : ℝ) ^ n)) *
              (I_pos z₁ * I_neg z₂) by ring,
            ← ENNReal.ofReal_mul (by positivity), ← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num]
  have hstep_pos : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin n),
      dist z₂ x₀ < r + δ_rad → dist z₁ z₂ < δ_rad →
      I_pos z₂ ≤ ENNReal.ofReal C_step * I_pos z₁ := fun z₁ z₂ hz₂ hz₁₂ ↦
    calc I_pos z₂ = I_pos z₂ * 1 := (mul_one _).symm
      _ ≤ I_pos z₂ * (ENNReal.ofReal ((4 : ℝ) ^ n) * (I_pos z₁ * I_neg z₂)) :=
          mul_le_mul' le_rfl (hoverlap_pair z₁ z₂ hz₁₂)
      _ = ENNReal.ofReal ((4 : ℝ) ^ n) * (I_pos z₂ * I_neg z₂) * I_pos z₁ := by ring
      _ ≤ ENNReal.ofReal ((4 : ℝ) ^ n) * ENNReal.ofReal C₀ * I_pos z₁ :=
          mul_le_mul' (mul_le_mul' le_rfl (hJN_local z₂ hz₂)) le_rfl
      _ = ENNReal.ofReal C_step * I_pos z₁ := by rw [← ENNReal.ofReal_mul (by positivity)]
  have hstep_neg : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin n),
      dist z₂ x₀ < r + δ_rad → dist z₁ z₂ < δ_rad →
      I_neg z₂ ≤ ENNReal.ofReal C_step * I_neg z₁ := fun z₁ z₂ hz₂ hz₁₂ ↦
    calc I_neg z₂ = I_neg z₂ * 1 := (mul_one _).symm
      _ ≤ I_neg z₂ * (ENNReal.ofReal ((4 : ℝ) ^ n) * (I_pos z₂ * I_neg z₁)) :=
          mul_le_mul' le_rfl (hoverlap_pair z₂ z₁ (by rw [dist_comm]; exact hz₁₂))
      _ = ENNReal.ofReal ((4 : ℝ) ^ n) * (I_pos z₂ * I_neg z₂) * I_neg z₁ := by ring
      _ ≤ ENNReal.ofReal ((4 : ℝ) ^ n) * ENNReal.ofReal C₀ * I_neg z₁ :=
          mul_le_mul' (mul_le_mul' le_rfl (hJN_local z₂ hz₂)) le_rfl
      _ = ENNReal.ofReal C_step * I_neg z₁ := by rw [← ENNReal.ofReal_mul (by positivity)]
  have hchain : ∀ z : EuclideanSpace ℝ (Fin n), dist z x₀ < r + δ_rad →
      I_pos z ≤ ENNReal.ofReal (C_step ^ M_ch) * I_pos x₀ ∧
        I_neg z ≤ ENNReal.ofReal (C_step ^ M_ch) * I_neg x₀ := fun z hz ↦ by
    let z_pt : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦ x₀ + ((j : ℝ) / (M_ch : ℝ)) • (z - x₀)
    have hM_pos : (0 : ℝ) < (M_ch : ℝ) := by dsimp only [M_ch]; positivity
    have hceil_lt : (1 / (M_ch : ℝ)) * (r + δ_rad) < δ_rad := by
      have hceil : 8 * √(n : ℝ) / (τ - 1) ≤ (Nat.ceil (8 * √(n : ℝ) / (τ - 1)) : ℝ) :=
        Nat.le_ceil _
      have hM_cast : (M_ch : ℝ) = (Nat.ceil (8 * √(n : ℝ) / (τ - 1)) : ℝ) + 2 := by
        dsimp only [M_ch]; push_cast; ring
      have hinv : 1 / ratio_δ = 8 * √(n : ℝ) / (τ - 1) := by
        dsimp only [ratio_δ]; field_simp [hτ_sub.ne', hsN_pos.ne']
      have hM_gt : 1 + ratio_δ < (M_ch : ℝ) * ratio_δ := by
        calc 1 + ratio_δ = (1 / ratio_δ + 1) * ratio_δ := by field_simp [hratio_pos.ne']
          _ < (M_ch : ℝ) * ratio_δ := mul_lt_mul_of_pos_right (by linarith) hratio_pos
      calc (1 / (M_ch : ℝ)) * (r + δ_rad) = ((1 + ratio_δ) * r) / (M_ch : ℝ) := by
            dsimp only [δ_rad]; ring
        _ < (((M_ch : ℝ) * ratio_δ) * r) / (M_ch : ℝ) :=
            div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hM_gt hr) hM_pos
        _ = δ_rad := by dsimp only [δ_rad]; field_simp [hM_pos.ne']
    have hz_dist : ∀ j : ℕ, j ≤ M_ch → dist (z_pt j) x₀ < r + δ_rad := fun j hj ↦ by
      have h1 : dist (z_pt j) x₀ = ((j : ℝ) / (M_ch : ℝ)) * dist z x₀ := by
        rw [dist_eq_norm, show z_pt j - x₀ = ((j : ℝ) / (M_ch : ℝ)) • (z - x₀) by simp [z_pt],
          norm_smul, Real.norm_of_nonneg (by positivity), dist_eq_norm]
      rw [h1]
      exact (mul_le_of_le_one_left dist_nonneg
        ((div_le_one hM_pos).2 (by exact_mod_cast hj))).trans_lt hz
    have hind : ∀ j : ℕ, j ≤ M_ch →
        I_pos (z_pt j) ≤ ENNReal.ofReal (C_step ^ j) * I_pos x₀ ∧
          I_neg (z_pt j) ≤ ENNReal.ofReal (C_step ^ j) * I_neg x₀ := by
      intro j; induction j with
      | zero =>
        intro _; have hz0 : z_pt 0 = x₀ := by simp [z_pt]
        simp only [hz0, pow_zero, ENNReal.ofReal_one, one_mul]; exact ⟨le_rfl, le_rfl⟩
      | succ j ih =>
        intro hj
        have hstep_dist : dist (z_pt j) (z_pt (j + 1)) < δ_rad := by
          have h1 : z_pt (j + 1) - z_pt j = ((1 : ℝ) / (M_ch : ℝ)) • (z - x₀) := by
            dsimp only [z_pt]; rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; push_cast; ring
          rw [dist_comm, dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg (by positivity),
            ← dist_eq_norm]
          exact (mul_lt_mul_of_pos_left hz (by positivity)).trans hceil_lt
        obtain ⟨ihp, ihn⟩ := ih (Nat.le_of_succ_le hj)
        refine ⟨?_, ?_⟩
        · calc I_pos (z_pt (j + 1)) ≤ ENNReal.ofReal C_step * I_pos (z_pt j) :=
                hstep_pos (z_pt j) (z_pt (j + 1)) (hz_dist (j + 1) hj) hstep_dist
            _ ≤ ENNReal.ofReal C_step * (ENNReal.ofReal (C_step ^ j) * I_pos x₀) :=
                mul_le_mul' le_rfl ihp
            _ = ENNReal.ofReal (C_step ^ (j + 1)) * I_pos x₀ := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul hC_step.le, pow_succ']
        · calc I_neg (z_pt (j + 1)) ≤ ENNReal.ofReal C_step * I_neg (z_pt j) :=
                hstep_neg (z_pt j) (z_pt (j + 1)) (hz_dist (j + 1) hj) hstep_dist
            _ ≤ ENNReal.ofReal C_step * (ENNReal.ofReal (C_step ^ j) * I_neg x₀) :=
                mul_le_mul' le_rfl ihn
            _ = ENNReal.ofReal (C_step ^ (j + 1)) * I_neg x₀ := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul hC_step.le, pow_succ']
    have hzM : z_pt M_ch = z := by
      dsimp only [z_pt]; rw [div_self hM_pos.ne', one_smul, add_sub_cancel]
    simpa only [hzM] using hind M_ch le_rfl
  set h : ℝ := δ_rad / √(n : ℝ)
  have hh_pos : 0 < h := div_pos hδ_rad hsN_pos
  let I_grid : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-B_int) B_int
  let gridPt : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) :=
    fun g ↦ x₀ + WithLp.toLp 2 (fun i : Fin n ↦ (g i : ℝ) * h)
  let S_grid : Finset (Fin n → ℤ) := I_grid.filter fun g ↦ dist (gridPt g) x₀ < r + δ_rad
  have hcover : Metric.ball x₀ r ⊆ ⋃ g ∈ S_grid, Metric.ball (gridPt g) δ_rad := fun x hx ↦ by
    rw [Metric.mem_ball] at hx
    let g : Fin n → ℤ := fun i ↦ ⌊((x - x₀) i) / h⌋
    have hg_dist : dist x (gridPt g) < δ_rad := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      have hsum_lt : ∑ i : Fin n, ‖(x - gridPt g) i‖ ^ 2 < δ_rad ^ 2 := by
        have hterm : ∀ i : Fin n, ‖(x - gridPt g) i‖ ^ 2 < h ^ 2 := fun i ↦ by
          have hcoord : (x - gridPt g) i = (x - x₀) i - (g i : ℝ) * h := by
            dsimp only [gridPt]; rw [PiLp.sub_apply, PiLp.add_apply, PiLp.sub_apply]
            change x i - (x₀ i + (g i : ℝ) * h) = x i - x₀ i - (g i : ℝ) * h; ring
          rw [hcoord, Real.norm_eq_abs]
          have hlo : 0 ≤ (x - x₀) i - (g i : ℝ) * h := by
            have := (le_div_iff₀ hh_pos).1 (Int.floor_le (((x - x₀) i) / h)); linarith
          have hhi : (x - x₀) i - (g i : ℝ) * h < h := by
            have := (div_lt_iff₀ hh_pos).1 (Int.lt_floor_add_one (((x - x₀) i) / h)); linarith
          rw [abs_of_nonneg hlo]; nlinarith
        calc ∑ i : Fin n, ‖(x - gridPt g) i‖ ^ 2 < ∑ _ : Fin n, h ^ 2 :=
              Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hterm i
          _ = (n : ℝ) * h ^ 2 := by simp
          _ = δ_rad ^ 2 := by
              dsimp only [h]; rw [div_pow, Real.sq_sqrt hN_pos.le]; field_simp [hN_pos.ne']
      calc √(∑ i : Fin n, ‖(x - gridPt g) i‖ ^ 2) < √(δ_rad ^ 2) :=
            Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_lt
        _ = δ_rad := Real.sqrt_sq hδ_rad.le
    have hg_center : dist (gridPt g) x₀ < r + δ_rad := by
      calc dist (gridPt g) x₀ ≤ dist (gridPt g) x + dist x x₀ := dist_triangle _ _ _
        _ = dist x (gridPt g) + dist x x₀ := by rw [dist_comm]
        _ < δ_rad + r := add_lt_add hg_dist hx
        _ = r + δ_rad := add_comm _ _
    have hg_mem_I : g ∈ I_grid := by
      rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_Icc]
      have hci : |(x - x₀) i| ≤ r := by
        have h1 : |(x - x₀) i| ≤ ‖x - x₀‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - x₀) i
        rw [← dist_eq_norm] at h1; exact h1.trans hx.le
      have hh_eq : h = (τ - 1) * r / (8 * (n : ℝ)) := by
        dsimp only [h, δ_rad, ratio_δ]
        rw [div_mul_eq_mul_div, div_div, mul_assoc (8 : ℝ), Real.mul_self_sqrt hN_pos.le]
      have hdiv_le : |(x - x₀) i / h| ≤ 8 * (n : ℝ) / (τ - 1) := by
        rw [abs_div, abs_of_pos hh_pos]
        calc |(x - x₀) i| / h ≤ r / h := div_le_div_of_nonneg_right hci hh_pos.le
          _ = 8 * (n : ℝ) / (τ - 1) := by rw [hh_eq]; field_simp [hr.ne', hτ_sub.ne', hN_pos.ne']
      have hceil_N : 8 * (n : ℝ) / (τ - 1) ≤ (Nat.ceil (8 * (n : ℝ) / (τ - 1)) : ℝ) :=
        Nat.le_ceil _
      have hB_cast : (B_int : ℝ) = (Nat.ceil (8 * (n : ℝ) / (τ - 1)) : ℝ) + 1 := by
        dsimp only [B_int, B_nat]; push_cast; ring
      exact ⟨Int.le_floor.2 (by rw [Int.cast_neg]; linarith [(abs_le.1 hdiv_le).1]),
        Int.floor_le_iff.2 (by linarith [(abs_le.1 hdiv_le).2])⟩
    exact mem_iUnion₂.2 ⟨g, Finset.mem_filter.2 ⟨hg_mem_I, hg_center⟩, hg_dist⟩
  have hcard_le : (S_grid.card : ℝ≥0∞) ≤ ENNReal.ofReal N_grid := by
    have h2 : I_grid.card = (2 * B_nat + 1) ^ n := by
      rw [Fintype.card_piFinset]
      have hIcc : (Finset.Icc (-B_int) B_int).card = 2 * B_nat + 1 := by
        rw [Int.card_Icc, show B_int + 1 - -B_int = ((2 * B_nat + 1 : ℕ) : ℤ) by
            dsimp only [B_int]; push_cast; ring, Int.toNat_natCast]
      simp [hIcc]
    rw [← ENNReal.ofReal_natCast]; refine ENNReal.ofReal_le_ofReal ?_
    calc (S_grid.card : ℝ) ≤ (I_grid.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      _ = N_grid := by rw [h2]; dsimp only [N_grid]; push_cast; rfl
  have hvol_small : ∀ g : Fin n → ℤ, volume (Metric.ball (gridPt g) δ_rad) =
      ENNReal.ofReal (ratio_δ ^ n) * volume (Metric.ball x₀ r) := fun g ↦ by
    rw [volume_ball_eq_ofReal_pow (gridPt g) hδ_rad, volume_ball_eq_ofReal_pow x₀ hr,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; dsimp only [δ_rad]; rw [mul_pow]
  have havg_cover : ∀ (F : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (A_val : ℝ≥0∞),
      (∀ g ∈ S_grid, ⨍⁻ x in Metric.ball (gridPt g) δ_rad, F x ∂volume ≤ A_val) →
      ⨍⁻ x in Metric.ball x₀ r, F x ∂volume ≤
        ENNReal.ofReal (ratio_δ ^ n * N_grid) * A_val := fun F A_val hF ↦ by
    have hball_int : ∀ g ∈ S_grid, ∫⁻ x in Metric.ball (gridPt g) δ_rad, F x ∂volume ≤
        (ENNReal.ofReal (ratio_δ ^ n) * A_val) * volume (Metric.ball x₀ r) := fun g hg ↦ by
      have h1 := hF g hg
      rw [setLAverage_eq, ENNReal.div_le_iff
        (measure_ball_pos volume (gridPt g) hδ_rad).ne' measure_ball_lt_top.ne] at h1
      calc ∫⁻ x in Metric.ball (gridPt g) δ_rad, F x ∂volume
          ≤ A_val * volume (Metric.ball (gridPt g) δ_rad) := h1
        _ = (ENNReal.ofReal (ratio_δ ^ n) * A_val) * volume (Metric.ball x₀ r) := by
            rw [hvol_small g]; ring
    have hsum_le : ∫⁻ x in Metric.ball x₀ r, F x ∂volume ≤
        (ENNReal.ofReal (ratio_δ ^ n * N_grid) * A_val) * volume (Metric.ball x₀ r) :=
      calc ∫⁻ x in Metric.ball x₀ r, F x ∂volume
          ≤ ∫⁻ x in ⋃ g ∈ S_grid, Metric.ball (gridPt g) δ_rad, F x ∂volume :=
            lintegral_mono_set hcover
        _ ≤ ∑ g ∈ S_grid, ∫⁻ x in Metric.ball (gridPt g) δ_rad, F x ∂volume := by
            refine Finset.induction_on S_grid (by simp) fun g s hgs ih ↦ ?_
            rw [Finset.set_biUnion_insert, Finset.sum_insert hgs]
            exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)
        _ ≤ ∑ _ ∈ S_grid, (ENNReal.ofReal (ratio_δ ^ n) * A_val) * volume (Metric.ball x₀ r) :=
            Finset.sum_le_sum hball_int
        _ = (S_grid.card : ℝ≥0∞) *
              ((ENNReal.ofReal (ratio_δ ^ n) * A_val) * volume (Metric.ball x₀ r)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ENNReal.ofReal N_grid *
              ((ENNReal.ofReal (ratio_δ ^ n) * A_val) * volume (Metric.ball x₀ r)) :=
            mul_le_mul' hcard_le le_rfl
        _ = (ENNReal.ofReal (ratio_δ ^ n * N_grid) * A_val) * volume (Metric.ball x₀ r) := by
            rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_comm N_grid]
    rw [setLAverage_eq,
      ENNReal.div_le_iff (measure_ball_pos volume x₀ hr).ne' measure_ball_lt_top.ne]
    exact hsum_le
  have havg_pos : ⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal (v x) ^ q ∂volume ≤
      ENNReal.ofReal (ratio_δ ^ n * N_grid * C_step ^ M_ch) * I_pos x₀ := by
    have h1 := havg_cover _ _ fun g hg ↦ (hchain (gridPt g) (Finset.mem_filter.1 hg).2).1
    rwa [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at h1
  have havg_neg : ⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal ((v x)⁻¹) ^ q ∂volume ≤
      ENNReal.ofReal (ratio_δ ^ n * N_grid * C_step ^ M_ch) * I_neg x₀ := by
    have h1 := havg_cover _ _ fun g hg ↦ (hchain (gridPt g) (Finset.mem_filter.1 hg).2).2
    rwa [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at h1
  have hy0 : dist x₀ x₀ < r + δ_rad := by rw [dist_self]; positivity
  set C_fac : ℝ := ratio_δ ^ n * N_grid * C_step ^ M_ch
  calc (⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal (v x) ^ q ∂volume) *
        (⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal ((v x)⁻¹) ^ q ∂volume)
      ≤ (ENNReal.ofReal C_fac * I_pos x₀) * (ENNReal.ofReal C_fac * I_neg x₀) :=
        mul_le_mul' havg_pos havg_neg
    _ = ENNReal.ofReal (C_fac ^ 2) * (I_pos x₀ * I_neg x₀) := by
        rw [show ENNReal.ofReal C_fac * I_pos x₀ * (ENNReal.ofReal C_fac * I_neg x₀) =
            (ENNReal.ofReal C_fac * ENNReal.ofReal C_fac) * (I_pos x₀ * I_neg x₀) by ring,
          ← ENNReal.ofReal_mul (by positivity), ← sq]
    _ ≤ ENNReal.ofReal (C_fac ^ 2) * ENNReal.ofReal C₀ := mul_le_mul' le_rfl (hJN_local x₀ hy0)
    _ = ENNReal.ofReal (C_fac ^ 2 * C₀) := by rw [← ENNReal.ofReal_mul (by positivity)]

/-- **Logarithmic John–Nirenberg crossover** (`1 < p`, `n ≥ 1`): for any concentric radius factors
`0 < R₁ < R₂`, there exist `q₀ > 0` and `C_JN > 0` depending only on `(n, p, C₁, C₂, R₁, R₂)` such
that for every `q ∈ (0, q₀]`, every nonnegative weak quasilinear supersolution
`-div A(x, u, ∇u) ≥ 0` on `Ω` with `closedBall x₀ (R₂ * r) ⊆ Ω` (`0 ≤ᵐ u` on `ball x₀ (R₂ * r)`,
`r > 0`, `δ > 0`) satisfies
`(⨍⁻_{B(x₀, R₁ r)} (u + δ)^q) * (⨍⁻_{B(x₀, R₁ r)} (u + δ)^{-q}) ≤ C_JN`. -/
theorem quasilinear_log_crossover [NeZero n] {p C₁ C₂ R₁ R₂ : ℝ}
    (hp1 : 1 < p) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    ∃ q₀ C_JN : ℝ, 0 < q₀ ∧ 0 < C_JN ∧
      ∀ {q : ℝ}, 0 < q → q ≤ q₀ →
        ∀ {Ω : Opens (EuclideanSpace ℝ (Fin n))}
          {A : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)},
          IsCaratheodoryOp A → IsPStructure p C₁ C₂ A →
          ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ},
            IsWeakQuasilinearSupersol p Ω A 0 u →
            ∀ {x₀ : EuclideanSpace ℝ (Fin n)} {r δ : ℝ},
              0 < r → 0 < δ →
              Metric.closedBall x₀ (R₂ * r) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
              0 ≤ᵐ[volume.restrict (Metric.ball x₀ (R₂ * r))] u →
              (⨍⁻ x in Metric.ball x₀ (R₁ * r), ENNReal.ofReal (u x + δ) ^ q ∂volume) *
                (⨍⁻ x in Metric.ball x₀ (R₁ * r), ENNReal.ofReal ((u x + δ)⁻¹) ^ q ∂volume) ≤
                ENNReal.ofReal C_JN := by
  have hn_pos : 0 < n := NeZero.pos n
  have hN_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn_pos
  have hsN_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hN_pos
  have hsN_ge1 : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hn_pos)
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hn_pos⟩ 1, 0, by simp⟩⟩
  obtain ⟨M_bmo, hM_pos, hbmo⟩ := log_bmo_ball_supersol (n := n) hp1 hC₁ hC₂
  obtain ⟨A_JN, hA_JN, C_JN_nn, hJN⟩ :=
    TauCeti.exists_setLIntegral_exp_mul_mul_setLIntegral_exp_neg_mul_ball_le (ι := Fin n)
  set q₀ : ℝ := A_JN / M_bmo
  have hq₀_pos : 0 < q₀ := div_pos hA_JN hM_pos
  let M_nn : ℝ≥0 := ⟨M_bmo, hM_pos.le⟩
  set C₀ : ℝ := (C_JN_nn : ℝ) + 1
  have hC₀_pos : 0 < C₀ := by dsimp only [C₀]; positivity
  set τ : ℝ := R₂ / R₁
  have hτ : 1 < τ := (one_lt_div hR₁).2 hR₁₂
  set ratio_δ : ℝ := (τ - 1) / (8 * √(n : ℝ))
  set C_step : ℝ := (4 : ℝ) ^ n * C₀
  set M_ch : ℕ := Nat.ceil (8 * √(n : ℝ) / (τ - 1)) + 2
  set B_nat : ℕ := Nat.ceil (8 * (n : ℝ) / (τ - 1)) + 1
  set N_grid : ℝ := ((2 * B_nat + 1 : ℕ) : ℝ) ^ n
  set C_JN : ℝ := (ratio_δ ^ n * N_grid * C_step ^ M_ch) ^ 2 * C₀
  have hC_JN_pos : 0 < C_JN := by
    have hr_pos : 0 < ratio_δ := by dsimp only [ratio_δ]; positivity
    have hNg_pos : 0 < N_grid := by dsimp only [N_grid]; positivity
    have hCs_pos : 0 < C_step := by dsimp only [C_step]; positivity
    dsimp only [C_JN]; positivity
  refine ⟨q₀, C_JN, hq₀_pos, hC_JN_pos, ?_⟩
  intro q hq_pos hq_le Ω A hAc hAp u hsol x₀ r δ hr hδ hcbΩ hu_nn
  have hq_M : |q| * (M_nn : ℝ) ≤ A_JN := by
    rw [abs_of_pos hq_pos]
    calc q * (M_nn : ℝ) ≤ q₀ * M_bmo := mul_le_mul_of_nonneg_right hq_le hM_pos.le
      _ = A_JN := div_mul_cancel₀ A_JN hM_pos.ne'
  let V : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Metric.ball x₀ (R₂ * r), Metric.isOpen_ball⟩
  obtain ⟨A', gu, hdiv, ha0⟩ := isWeakDivSupersol_ball_of_quasilinear hAc hAp hsol hcbΩ
  let u_mk : EuclideanSpace ℝ (Fin n) → ℝ := hdiv.w1pLoc.aestronglyMeasurable_val.mk u
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ max (u_mk x) 0 + δ
  have hv_m : Measurable v :=
    ((hdiv.w1pLoc.aestronglyMeasurable_val.stronglyMeasurable_mk.measurable.max
      measurable_const).add measurable_const)
  have hv_pos : ∀ x, 0 < v x := fun x ↦ add_pos_of_nonneg_of_pos (le_max_right _ _) hδ
  have hv_ae_V : (fun x ↦ u x + δ) =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))] v := by
    filter_upwards [hdiv.w1pLoc.aestronglyMeasurable_val.ae_eq_mk, hu_nn] with x hx_mk hux
    have hux0 : 0 ≤ u x := hux
    dsimp only [v, u_mk]; rw [← hx_mk, max_eq_left hux0]
  set r₁ : ℝ := R₁ * r
  have hr₁_pos : 0 < r₁ := mul_pos hR₁ hr
  have hτr₁ : τ * r₁ = R₂ * r := by dsimp only [τ, r₁]; field_simp [hR₁.ne']
  set δ_rad : ℝ := ratio_δ * r₁
  have hδ_rad_pos : 0 < δ_rad := by dsimp only [δ_rad, ratio_δ]; positivity
  have hJN_local : ∀ z : EuclideanSpace ℝ (Fin n), dist z x₀ < r₁ + ratio_δ * r₁ →
      (⨍⁻ x in Metric.ball z (ratio_δ * r₁), ENNReal.ofReal (v x) ^ q ∂volume) *
        (⨍⁻ x in Metric.ball z (ratio_δ * r₁), ENNReal.ofReal ((v x)⁻¹) ^ q ∂volume) ≤
        ENNReal.ofReal C₀ := fun z hz ↦ by
    change dist z x₀ < r₁ + δ_rad at hz
    set R_jn : ℝ := 2 * √(n : ℝ) * δ_rad
    have hR_jn_pos : 0 < R_jn := by dsimp only [R_jn]; positivity
    have h2R_V : Metric.closedBall z (2 * R_jn) ⊆ (V : Set (EuclideanSpace ℝ (Fin n))) := by
      intro w hw; rw [Metric.mem_closedBall] at hw; change dist w x₀ < R₂ * r
      have h1 : 2 * R_jn = ((τ - 1) / 2) * r₁ := by
        dsimp only [R_jn, δ_rad, ratio_δ]; field_simp [hsN_pos.ne']; norm_num
      have h2 : δ_rad ≤ ((τ - 1) / 8) * r₁ := by
        dsimp only [δ_rad, ratio_δ]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (sub_pos.2 hτ).le (by positivity) (by nlinarith)) hr₁_pos.le
      calc dist w x₀ ≤ dist w z + dist z x₀ := dist_triangle w z x₀
        _ < 2 * R_jn + (r₁ + δ_rad) := add_lt_add_of_le_of_lt hw hz
        _ ≤ ((τ - 1) / 2) * r₁ + (r₁ + ((τ - 1) / 8) * r₁) := by linarith
        _ < τ * r₁ := by nlinarith [sub_pos.2 hτ]
        _ = R₂ * r := hτr₁
    have hbmo_sub : ∀ z' s, 0 < s → Metric.ball z' s ⊆ Metric.ball z R_jn →
        IntegrableOn (fun x ↦ Real.log (u x + δ)) (Metric.ball z' s) volume ∧
          (⨍ x in Metric.ball z' s,
            |Real.log (u x + δ) -
              ⨍ t in Metric.ball z' s, Real.log (u t + δ) ∂volume| ∂volume) ≤ M_bmo :=
      fun z' s hs hsub ↦ by
        have hdist : s + dist z' z ≤ R_jn := (TauCeti.ball_subset_ball_iff hs).1 hsub
        exact hbmo hdiv hu_nn ha0 hs hδ (((TauCeti.closedBall_subset_closedBall_iff
          (by positivity)).2 (by linarith [dist_nonneg (x := z') (y := z)])).trans h2R_V)
    have hBMO : ∀ z' s, Metric.ball z' s ⊆ Metric.ball z R_jn →
        ⨍⁻ x in Metric.ball z' s,
          ‖Real.log (u x + δ) - ⨍ t in Metric.ball z' s, Real.log (u t + δ) ∂volume‖ₑ ∂volume ≤
          M_nn := fun z' s hsub ↦ by
      rcases le_or_gt s 0 with hs | hs
      · simp [Metric.ball_eq_empty.2 hs]
      · obtain ⟨hint_zs, hosc_zs⟩ := hbmo_sub z' s hs hsub
        have hsub_int : IntegrableOn (fun x ↦ |Real.log (u x + δ) -
            ⨍ t in Metric.ball z' s, Real.log (u t + δ) ∂volume|) (Metric.ball z' s) volume :=
          (hint_zs.sub (integrableOn_const measure_ball_lt_top.ne)).norm
        have heq_l : (⨍⁻ x in Metric.ball z' s,
            ‖Real.log (u x + δ) - ⨍ t in Metric.ball z' s, Real.log (u t + δ) ∂volume‖ₑ ∂volume) =
            ENNReal.ofReal (⨍ x in Metric.ball z' s,
              |Real.log (u x + δ) -
                ⨍ t in Metric.ball z' s, Real.log (u t + δ) ∂volume| ∂volume) := by
          rw [← setLAverage_ball_eq_ofReal_setAverage hs hsub_int
            (ae_of_all _ fun _ ↦ abs_nonneg _)]; simp only [Real.eNorm_eq_ofReal_abs]
        rw [heq_l, show (M_nn : ℝ≥0∞) = ENNReal.ofReal M_bmo from ENNReal.ofReal_coe_nnreal.symm]
        exact ENNReal.ofReal_le_ofReal hosc_zs
    have hJ := hJN (μ := volume) (hbmo_sub z R_jn hR_jn_pos Subset.rfl).1 hBMO hq_M
    rw [show R_jn / (2 * √(Fintype.card (Fin n) : ℝ)) = δ_rad by
      rw [Fintype.card_fin]; dsimp only [R_jn]; field_simp [hsN_pos.ne']] at hJ
    have hball_V : Metric.ball z δ_rad ⊆ (V : Set (EuclideanSpace ℝ (Fin n))) :=
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall
        (by dsimp only [R_jn]; nlinarith))).trans h2R_V
    have hv_ae_z := ae_restrict_of_ae_restrict_of_subset hball_V hv_ae_V
    have hu_ae_z := ae_restrict_of_ae_restrict_of_subset hball_V hu_nn
    have hcongr_p : (∫⁻ x in Metric.ball z δ_rad, ENNReal.ofReal (v x) ^ q ∂volume) =
        ∫⁻ x in Metric.ball z δ_rad,
          ENNReal.ofReal (Real.exp (q * Real.log (u x + δ))) ∂volume := by
      refine lintegral_congr_ae ((hv_ae_z.and hu_ae_z).mono fun x ⟨hvx, hux⟩ ↦ ?_)
      have hv' : u x + δ = v x := hvx
      have hpos : 0 < u x + δ := by linarith [show 0 ≤ u x from hux]
      dsimp only; rw [← hv', ENNReal.ofReal_rpow_of_pos hpos, Real.rpow_def_of_pos hpos, mul_comm]
    have hcongr_n : (∫⁻ x in Metric.ball z δ_rad, ENNReal.ofReal ((v x)⁻¹) ^ q ∂volume) =
        ∫⁻ x in Metric.ball z δ_rad,
          ENNReal.ofReal (Real.exp (-(q * Real.log (u x + δ)))) ∂volume := by
      refine lintegral_congr_ae ((hv_ae_z.and hu_ae_z).mono fun x ⟨hvx, hux⟩ ↦ ?_)
      have hv' : u x + δ = v x := hvx
      have hpos : 0 < u x + δ := by linarith [show 0 ≤ u x from hux]
      dsimp only; rw [← hv', ENNReal.ofReal_rpow_of_pos (inv_pos.2 hpos), Real.inv_rpow hpos.le,
        ← Real.rpow_neg hpos.le, Real.rpow_def_of_pos hpos, mul_comm, ← neg_mul]
    rw [setLAverage_eq, setLAverage_eq, hcongr_p, hcongr_n]
    have hB_0 : volume (Metric.ball z δ_rad) ≠ 0 := (measure_ball_pos volume z hδ_rad_pos).ne'
    have hB_top : volume (Metric.ball z δ_rad) ≠ ⊤ := measure_ball_lt_top.ne
    calc ((∫⁻ x in Metric.ball z δ_rad,
              ENNReal.ofReal (Real.exp (q * Real.log (u x + δ))) ∂volume) /
            volume (Metric.ball z δ_rad)) *
          ((∫⁻ x in Metric.ball z δ_rad,
              ENNReal.ofReal (Real.exp (-(q * Real.log (u x + δ)))) ∂volume) /
            volume (Metric.ball z δ_rad))
        = ((∫⁻ x in Metric.ball z δ_rad,
              ENNReal.ofReal (Real.exp (q * Real.log (u x + δ))) ∂volume) *
            (∫⁻ x in Metric.ball z δ_rad,
              ENNReal.ofReal (Real.exp (-(q * Real.log (u x + δ)))) ∂volume)) /
            volume (Metric.ball z δ_rad) ^ 2 := by
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, sq,
            ENNReal.mul_inv (Or.inl hB_0) (Or.inl hB_top)]; ring
      _ ≤ ((C_JN_nn : ℝ≥0∞) * volume (Metric.ball z δ_rad) ^ 2) /
            volume (Metric.ball z δ_rad) ^ 2 := ENNReal.div_le_div_right hJ _
      _ = (C_JN_nn : ℝ≥0∞) :=
          ENNReal.mul_div_cancel_right (pow_ne_zero 2 hB_0) (ENNReal.pow_ne_top hB_top)
      _ ≤ ENNReal.ofReal C₀ := by
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (by dsimp only [C₀]; linarith)
  have hcov := log_crossover_cover hr₁_pos hτ hv_m hq_pos hC₀_pos hv_pos hJN_local
  dsimp only at hcov
  have hv_ae_B1 := ae_restrict_of_ae_restrict_of_subset
    (Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hR₁₂.le hr.le) :
      Metric.ball x₀ (R₁ * r) ⊆ (V : Set (EuclideanSpace ℝ (Fin n)))) hv_ae_V
  have hp_eq : (⨍⁻ x in Metric.ball x₀ (R₁ * r), ENNReal.ofReal (u x + δ) ^ q ∂volume) =
      ⨍⁻ x in Metric.ball x₀ (R₁ * r), ENNReal.ofReal (v x) ^ q ∂volume := by
    rw [setLAverage_eq, setLAverage_eq]; congr 1
    refine lintegral_congr_ae (hv_ae_B1.mono fun x hx ↦ ?_)
    have hx' : u x + δ = v x := hx; dsimp only; rw [hx']
  have hn_eq : (⨍⁻ x in Metric.ball x₀ (R₁ * r), ENNReal.ofReal ((u x + δ)⁻¹) ^ q ∂volume) =
      ⨍⁻ x in Metric.ball x₀ (R₁ * r), ENNReal.ofReal ((v x)⁻¹) ^ q ∂volume := by
    rw [setLAverage_eq, setLAverage_eq]; congr 1
    refine lintegral_congr_ae (hv_ae_B1.mono fun x hx ↦ ?_)
    have hx' : u x + δ = v x := hx; dsimp only; rw [hx']
  rwa [hp_eq, hn_eq]

/-- **Negative Moser `L^{q₀} → L^∞` bound for `u`-dependent operators** (`1 < p < n`): for any
`q₀ > 0` and concentric radius factors `0 < R₁ < R₂`, there exists `C_neg > 0` depending only on
`(n, p, C₁, C₂, q₀, R₁, R₂)` such that every nonnegative weak quasilinear supersolution
`-div A(x, u, ∇u) ≥ 0` on `Ω` with `closedBall x₀ (R₂ * r) ⊆ Ω` (`0 ≤ᵐ u` on `ball x₀ (R₂ * r)`,
`r > 0`, `δ > 0`) satisfies
`(u x + δ)⁻¹ ≤ C_neg * (⨍⁻_{B(x₀, R₂ r)} (u + δ)^{-q₀})^(1/q₀)` a.e. on `B(x₀, R₁ r)`. -/
theorem quasilinear_neg_moser_bound {p C₁ C₂ q₀ R₁ R₂ : ℝ}
    (hp1 : 1 < p) (hpn : p < (n : ℝ)) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hq₀ : 0 < q₀)
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    ∃ C_neg : ℝ, 0 < C_neg ∧
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin n))}
        {A : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)},
        IsCaratheodoryOp A → IsPStructure p C₁ C₂ A →
        ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ},
          IsWeakQuasilinearSupersol p Ω A 0 u →
          ∀ {x₀ : EuclideanSpace ℝ (Fin n)} {r δ : ℝ},
            0 < r → 0 < δ →
            Metric.closedBall x₀ (R₂ * r) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
            0 ≤ᵐ[volume.restrict (Metric.ball x₀ (R₂ * r))] u →
            ∀ᵐ x ∂volume.restrict (Metric.ball x₀ (R₁ * r)),
              ENNReal.ofReal ((u x + δ)⁻¹) ≤
                ENNReal.ofReal C_neg *
                  (⨍⁻ z in Metric.ball x₀ (R₂ * r),
                    ENNReal.ofReal ((u z + δ)⁻¹) ^ q₀ ∂volume) ^ (1 / q₀) := by
  set R_mid : ℝ := (R₁ + R₂) / 2
  have hR₁_mid : R₁ < R_mid := by dsimp only [R_mid]; linarith
  have hmid_R₂ : R_mid < R₂ := by dsimp only [R_mid]; linarith
  have hR_mid_pos : 0 < R_mid := hR₁.trans hR₁_mid
  obtain ⟨C_chain, hC_chain, hneg⟩ :=
    neg_moser_essInf_bound (n := n) hp1 hpn hC₁ hC₂ hq₀ hR₁ hR₁_mid
  set C_vol : ℝ := ((R₂ / R_mid) ^ n) ^ (1 / q₀)
  refine ⟨C_chain * C_vol, mul_pos hC_chain
    (Real.rpow_pos_of_pos (pow_pos (div_pos (hR₁.trans hR₁₂) hR_mid_pos) n) _), ?_⟩
  intro Ω A hAc hAp u hsol x₀ r δ hr hδ hcbΩ hu_nn
  obtain ⟨A', gu, hdiv, ha0⟩ := isWeakDivSupersol_ball_of_quasilinear hAc hAp hsol hcbΩ
  have hres := hneg hdiv hu_nn ha0 hr hδ
    (Metric.closedBall_subset_ball (mul_lt_mul_of_pos_right hmid_R₂ hr))
  have hB1_sub : Metric.ball x₀ (R₁ * r) ⊆ Metric.ball x₀ (R₂ * r) :=
    Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hR₁₂.le hr.le)
  have hBmid_sub : Metric.ball x₀ (R_mid * r) ⊆ Metric.ball x₀ (R₂ * r) :=
    Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hmid_R₂.le hr.le)
  have hu_1 := ae_restrict_of_ae_restrict_of_subset hB1_sub hu_nn
  have hu_mid := ae_restrict_of_ae_restrict_of_subset hBmid_sub hu_nn
  have hB1_pos : volume (Metric.ball x₀ (R₁ * r)) ≠ 0 :=
    (measure_ball_pos volume x₀ (mul_pos hR₁ hr)).ne'
  have hB1_nn : 0 ≤ᵐ[volume.restrict (Metric.ball x₀ (R₁ * r))] fun x ↦ u x + δ :=
    hu_1.mono fun _ hux ↦ add_nonneg hux hδ.le
  have hint_mid := integrableOn_add_neg_rpow_ball hdiv.w1pLoc.aestronglyMeasurable_val hu_nn
    hBmid_sub hδ hq₀
  have havg_mid_eq : (⨍⁻ z in Metric.ball x₀ (R_mid * r),
      ENNReal.ofReal ((u z + δ)⁻¹) ^ q₀ ∂volume) ^ (1 / q₀) =
      ENNReal.ofReal ((⨍ z in Metric.ball x₀ (R_mid * r),
        (u z + δ) ^ (-q₀) ∂volume) ^ (1 / q₀)) := by
    have hcongr : (⨍⁻ z in Metric.ball x₀ (R_mid * r),
        ENNReal.ofReal ((u z + δ)⁻¹) ^ q₀ ∂volume) =
        ⨍⁻ z in Metric.ball x₀ (R_mid * r), ENNReal.ofReal ((u z + δ) ^ (-q₀)) ∂volume := by
      rw [setLAverage_eq, setLAverage_eq]; congr 1
      refine lintegral_congr_ae (hu_mid.mono fun z huz ↦ ?_)
      have hv : 0 < u z + δ := by linarith [show 0 ≤ u z from huz]
      dsimp only
      rw [ENNReal.ofReal_rpow_of_pos (inv_pos.2 hv), Real.inv_rpow hv.le, ← Real.rpow_neg hv.le]
    rw [hcongr, setLAverage_ball_eq_ofReal_setAverage (mul_pos hR_mid_pos hr) hint_mid
      (hu_mid.mono fun _ huz ↦ Real.rpow_nonneg (by linarith [show 0 ≤ u _ from huz]) _),
      ENNReal.ofReal_rpow_of_nonneg (setAverage_add_rpow_nonneg hu_mid hδ) (by positivity)]
  have hmono := setLAverage_ball_mono_rpow (x₀ := x₀) hr hR_mid_pos hmid_R₂.le hq₀
    (fun z ↦ ENNReal.ofReal ((u z + δ)⁻¹) ^ q₀)
  filter_upwards [hu_1, essInfOn_ae_le hB1_pos hB1_nn] with x hux hinf_le
  have hv_pos : 0 < u x + δ := by linarith [show 0 ≤ u x from hux]
  have hreal : (u x + δ)⁻¹ ≤
      C_chain * (⨍ z in Metric.ball x₀ (R_mid * r), (u z + δ) ^ (-q₀) ∂volume) ^ (1 / q₀) := by
    rw [inv_le_iff_one_le_mul₀' hv_pos, mul_comm (u x + δ)]
    exact hres.trans (mul_le_mul_of_nonneg_left hinf_le
      (mul_nonneg hC_chain.le (Real.rpow_nonneg (setAverage_add_rpow_nonneg hu_mid hδ) _)))
  calc ENNReal.ofReal ((u x + δ)⁻¹)
      ≤ ENNReal.ofReal (C_chain *
          (⨍ z in Metric.ball x₀ (R_mid * r), (u z + δ) ^ (-q₀) ∂volume) ^ (1 / q₀)) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal C_chain * (⨍⁻ z in Metric.ball x₀ (R_mid * r),
          ENNReal.ofReal ((u z + δ)⁻¹) ^ q₀ ∂volume) ^ (1 / q₀) := by
        rw [ENNReal.ofReal_mul hC_chain.le, havg_mid_eq]
    _ ≤ ENNReal.ofReal C_chain * (ENNReal.ofReal C_vol * (⨍⁻ z in Metric.ball x₀ (R₂ * r),
          ENNReal.ofReal ((u z + δ)⁻¹) ^ q₀ ∂volume) ^ (1 / q₀)) :=
        mul_le_mul' le_rfl hmono
    _ = ENNReal.ofReal (C_chain * C_vol) * (⨍⁻ z in Metric.ball x₀ (R₂ * r),
          ENNReal.ofReal ((u z + δ)⁻¹) ^ q₀ ∂volume) ^ (1 / q₀) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hC_chain.le]

/-- **Positive Moser `L^{q₀} → L^λ` bound for `u`-dependent operators** (`1 < p < n`): for any
`q₀ > 0`, `λ ∈ (0, n (p - 1) / (n - p))`, and concentric radius factors `0 < R₁ < R₂`, there
exists `C_pos > 0` depending only on `(n, p, C₁, C₂, q₀, λ, R₁, R₂)` such that every nonnegative
weak quasilinear supersolution `-div A(x, u, ∇u) ≥ 0` on `Ω` with `closedBall x₀ (R₂ * r) ⊆ Ω`
(`0 ≤ᵐ u` on `ball x₀ (R₂ * r)`, `r > 0`, `δ > 0`) satisfies
`(⨍⁻_{B(x₀, R₁ r)} (u + δ)^λ)^(1/λ) ≤ C_pos * (⨍⁻_{B(x₀, R₂ r)} (u + δ)^{q₀})^(1/q₀)`. -/
theorem quasilinear_pos_moser_bound {p C₁ C₂ q₀ lam R₁ R₂ : ℝ}
    (hp1 : 1 < p) (hpn : p < (n : ℝ)) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hq₀ : 0 < q₀) (hlam0 : 0 < lam) (hlam : lam < (n : ℝ) * (p - 1) / ((n : ℝ) - p))
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    ∃ C_pos : ℝ, 0 < C_pos ∧
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin n))}
        {A : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)},
        IsCaratheodoryOp A → IsPStructure p C₁ C₂ A →
        ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ},
          IsWeakQuasilinearSupersol p Ω A 0 u →
          ∀ {x₀ : EuclideanSpace ℝ (Fin n)} {r δ : ℝ},
            0 < r → 0 < δ →
            Metric.closedBall x₀ (R₂ * r) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
            0 ≤ᵐ[volume.restrict (Metric.ball x₀ (R₂ * r))] u →
            (⨍⁻ x in Metric.ball x₀ (R₁ * r), ENNReal.ofReal (u x + δ) ^ lam ∂volume) ^ (1 / lam) ≤
              ENNReal.ofReal C_pos *
                (⨍⁻ x in Metric.ball x₀ (R₂ * r), ENNReal.ofReal (u x + δ) ^ q₀ ∂volume) ^
                  (1 / q₀) := by
  have hR₂_pos : 0 < R₂ := hR₁.trans hR₁₂
  rcases le_or_gt q₀ lam with _hq₀_le | hlam_lt
  · obtain ⟨hp_pos, _, _, hκ_pos, hκ_gt1⟩ := sobolevExp_props hp1 hpn
    set κ : ℝ := (n : ℝ) / ((n : ℝ) - p)
    have htend : Tendsto (fun k : ℕ ↦ lam / κ ^ k) atTop (nhds 0) := by
      rw [show (fun k : ℕ ↦ lam / κ ^ k) = fun k ↦ lam * κ⁻¹ ^ k by
        ext k; rw [inv_pow, div_eq_mul_inv]]
      simpa only [mul_zero] using (tendsto_const_nhds (x := lam)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.2 hκ_pos).le (inv_lt_one_of_one_lt₀ hκ_gt1))
    obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds (lt_min hq₀ (half_pos hp_pos)))).exists
    set σ : ℝ := lam / κ ^ k
    have hσ_pos : 0 < σ := div_pos hlam0 (pow_pos hκ_pos k)
    have hσ_lt_q₀ : σ < q₀ := hk.trans_le (min_le_left _ _)
    have hσ_lt_p : lam / ((n : ℝ) / ((n : ℝ) - p)) ^ k < p :=
      (hk.trans_le (min_le_right _ _)).trans (half_lt_self hp_pos)
    set R_mid : ℝ := (R₁ + R₂) / 2
    have hR₁_mid : R₁ < R_mid := by dsimp only [R_mid]; linarith
    have hmid_R₂ : R_mid < R₂ := by dsimp only [R_mid]; linarith
    have hR_mid_pos : 0 < R_mid := hR₁.trans hR₁_mid
    obtain ⟨C_chain, hC_chain, hpos⟩ :=
      pos_moser_ball_chain (n := n) hp1 hpn hC₁ hC₂ k hlam0 hlam hσ_lt_p hR₁ hR₁_mid
    set C_vol : ℝ := ((R₂ / R_mid) ^ n) ^ (1 / q₀)
    refine ⟨C_chain * C_vol, mul_pos hC_chain
      (Real.rpow_pos_of_pos (pow_pos (div_pos hR₂_pos hR_mid_pos) n) _), ?_⟩
    intro Ω A hAc hAp u hsol x₀ r δ hr hδ hcbΩ hu_nn
    obtain ⟨A', gu, hdiv, ha0⟩ := isWeakDivSupersol_ball_of_quasilinear hAc hAp hsol hcbΩ
    have hcb_mid_V : Metric.closedBall x₀ (R_mid * r) ⊆
        (⟨Metric.ball x₀ (R₂ * r), Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n))) :=
      Metric.closedBall_subset_ball (mul_lt_mul_of_pos_right hmid_R₂ hr)
    obtain ⟨hint_lam, hchain⟩ := hpos hdiv hu_nn ha0 hr hδ hcb_mid_V
    have hB1_sub : Metric.ball x₀ (R₁ * r) ⊆ Metric.ball x₀ (R₂ * r) :=
      Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hR₁₂.le hr.le)
    have hBmid_sub : Metric.ball x₀ (R_mid * r) ⊆ Metric.ball x₀ (R₂ * r) :=
      Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hmid_R₂.le hr.le)
    have hu_1 := ae_restrict_of_ae_restrict_of_subset hB1_sub hu_nn
    have hu_mid := ae_restrict_of_ae_restrict_of_subset hBmid_sub hu_nn
    have hint_σ := integrableOn_add_rpow_of_lt_p hp1 hdiv.w1pLoc hu_nn hcb_mid_V hδ hσ_pos hσ_lt_p
    have hf_am : AEMeasurable (fun x ↦ ENNReal.ofReal (u x + δ))
        (volume.restrict (Metric.ball x₀ (R_mid * r))) :=
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        (((hdiv.w1pLoc.aestronglyMeasurable_val.mono_measure
          (Measure.restrict_mono hBmid_sub le_rfl)).aemeasurable).add aemeasurable_const)
    have hholder := setLAverage_ball_rpow_le (mul_pos hR_mid_pos hr) hσ_pos hσ_lt_q₀.le hf_am
    have hmono := setLAverage_ball_mono_rpow (x₀ := x₀) hr hR_mid_pos hmid_R₂.le hq₀
      (fun x ↦ ENNReal.ofReal (u x + δ) ^ q₀)
    calc (⨍⁻ x in Metric.ball x₀ (R₁ * r), ENNReal.ofReal (u x + δ) ^ lam ∂volume) ^ (1 / lam)
        = ENNReal.ofReal ((⨍ x in Metric.ball x₀ (R₁ * r), (u x + δ) ^ lam ∂volume) ^ (1 / lam)) :=
          setLAverage_ball_add_rpow_eq_ofReal (mul_pos hR₁ hr) hu_1 hδ hlam0 hint_lam
      _ ≤ ENNReal.ofReal (C_chain *
            (⨍ x in Metric.ball x₀ (R_mid * r), (u x + δ) ^ σ ∂volume) ^ (1 / σ)) :=
          ENNReal.ofReal_le_ofReal hchain
      _ = ENNReal.ofReal C_chain * (⨍⁻ x in Metric.ball x₀ (R_mid * r),
            ENNReal.ofReal (u x + δ) ^ σ ∂volume) ^ (1 / σ) := by
          rw [ENNReal.ofReal_mul hC_chain.le,
            setLAverage_ball_add_rpow_eq_ofReal (mul_pos hR_mid_pos hr) hu_mid hδ hσ_pos hint_σ]
      _ ≤ ENNReal.ofReal C_chain * (⨍⁻ x in Metric.ball x₀ (R_mid * r),
            ENNReal.ofReal (u x + δ) ^ q₀ ∂volume) ^ (1 / q₀) := mul_le_mul' le_rfl hholder
      _ ≤ ENNReal.ofReal C_chain * (ENNReal.ofReal C_vol * (⨍⁻ x in Metric.ball x₀ (R₂ * r),
            ENNReal.ofReal (u x + δ) ^ q₀ ∂volume) ^ (1 / q₀)) := mul_le_mul' le_rfl hmono
      _ = ENNReal.ofReal (C_chain * C_vol) * (⨍⁻ x in Metric.ball x₀ (R₂ * r),
            ENNReal.ofReal (u x + δ) ^ q₀ ∂volume) ^ (1 / q₀) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hC_chain.le]
  · set C_pos : ℝ := ((R₂ / R₁) ^ n) ^ (1 / q₀)
    refine ⟨C_pos, Real.rpow_pos_of_pos (pow_pos (div_pos hR₂_pos hR₁) n) _, ?_⟩
    intro Ω A _hAc _hAp u hsol x₀ r δ hr _hδ hcbΩ _hu_nn
    rcases hsol with ⟨gu, hgu, _, _⟩
    have hB1_sub_Ω : Metric.ball x₀ (R₁ * r) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
      (Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hR₁₂.le hr.le)).trans
        (Metric.ball_subset_closedBall.trans hcbΩ)
    have hf_am : AEMeasurable (fun x ↦ ENNReal.ofReal (u x + δ))
        (volume.restrict (Metric.ball x₀ (R₁ * r))) :=
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        (((hgu.aestronglyMeasurable.mono_measure
          (Measure.restrict_mono hB1_sub_Ω le_rfl)).aemeasurable).add aemeasurable_const)
    exact (setLAverage_ball_rpow_le (mul_pos hR₁ hr) hlam0 hlam_lt.le hf_am).trans
      (setLAverage_ball_mono_rpow (x₀ := x₀) hr hR₁ hR₁₂.le hq₀
        (fun x ↦ ENNReal.ofReal (u x + δ) ^ q₀))

end QuasilinearSupersolMoser

end PaperLib.PDE
