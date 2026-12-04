/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.QuasilinearElliptic.WeakDivSolution

import PaperLib.Analysis.PDE.QuasilinearElliptic.Caccioppoli
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Normed.Module.Ball

/-!
# Scale-Invariant Caccioppoli–Sobolev Moser Step for `p`-Elliptic Supersolutions

This module establishes the single scale-invariant Caccioppoli–Sobolev Moser step
(`PaperLib.PDE.negPow_sobolev_moser_step`) for nonnegative weak divergence supersolutions
`-div A(x, ∇u) ≥ a(x)` (`a ≥ 0`) of Carathéodory `p`-elliptic inequalities (`1 < p < n`),
improving `(u + δ)^q ∈ L¹(B_{r₂})` to `(u + δ)^(κ * q) ∈ L¹(B_{r₁})` for every nonzero
`q < p - 1`, where `κ = n / (n - p)` and `0 < r₁ < r₂`.

## Main results

* `PaperLib.PDE.negPow_sobolev_moser_step`: single scale-invariant Caccioppoli–Sobolev step for
  `(u + δ)^q`.

## References

* J. Moser, *On Harnack's theorem for elliptic differential equations* (1961), Comm. Pure Appl.
  Math. 14(3), 577–591, `doi:10.1002/cpa.3160140329`.
* J. Serrin, *Local behavior of solutions of quasi-linear equations* (1964), Acta Math. 111,
  247–302, `doi:10.1007/bf02391014`.
* N. S. Trudinger, *On Harnack type inequalities and their application to quasilinear elliptic
  equations* (1967), Comm. Pure Appl. Math. 20(4), 721–747, `doi:10.1002/cpa.3160200406`.

## Tags

PDE, quasilinear elliptic, p-Laplacian, Moser iteration, Caccioppoli inequality, Sobolev embedding
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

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

end MoserHelpers

section MoserStep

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

/-- **Scale-invariant Moser Caccioppoli–Sobolev step** (`1 < p < n`): for a nonnegative weak
divergence supersolution `-div A(x, ∇u) ≥ a(x)` (`0 ≤ᵐ a`) on `Ω` and any exponent
`q_exp < p - 1` (`q_exp ≠ 0`), `(u + δ)^q_exp ∈ L¹(B_{r₂})` improves to
`(u + δ)^(κ * q_exp) ∈ L¹(B_{r₁})` (`κ = n / (n - p)`, `0 < r₁ < r₂`, `closedBall x₀ r₂ ⊆ Ω`)
with an explicit quantitative scale-invariant average bound. -/
theorem negPow_sobolev_moser_step {n : ℕ} {p C₁ C₂ : ℝ}
    (hp1 : 1 < p) (hpn : p < (n : ℝ)) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
        {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {a : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
        {r₁ r₂ δ q_exp : ℝ},
        IsWeakDivSupersol p C₁ C₂ A Ω u gradU a →
        0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] u →
        0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] a →
        0 < r₁ → r₁ < r₂ → Metric.closedBall x₀ r₂ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        0 < δ → q_exp < p - 1 → q_exp ≠ 0 →
        IntegrableOn (fun x ↦ (u x + δ) ^ q_exp) (Metric.ball x₀ r₂) volume →
        let κ := (n : ℝ) / ((n : ℝ) - p)
        IntegrableOn (fun x ↦ (u x + δ) ^ (κ * q_exp)) (Metric.ball x₀ r₁) volume ∧
          (⨍ x in Metric.ball x₀ r₁, (u x + δ) ^ (κ * q_exp) ∂volume) ^ (1 / (κ * p)) ≤
            K * (r₂ / r₁) ^ ((n : ℝ) / p) * (r₂ / (r₂ - r₁)) *
              max 1 (|q_exp| / (p - 1 - q_exp)) *
              (⨍ x in Metric.ball x₀ r₂, (u x + δ) ^ q_exp ∂volume) ^ (1 / p) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨C_sob, hC_sob_pos, hsob⟩ := HasWeakW1pLoc.ball_sobolev_mul_comp (n := n) hp1 hpn
  obtain ⟨c_cut, _, hcut⟩ := exists_forall_contDiff_cutoff_closedBall (E := E)
  obtain ⟨hp_pos, hnp_pos, hn_pos, hκ_pos, _⟩ := sobolevExp_props hp1 hpn
  have hp1_pos : 0 < p - 1 := sub_pos.2 hp1
  set κ : ℝ := (n : ℝ) / ((n : ℝ) - p)
  set q_conj : ℝ := p / (p - 1)
  have _hq_conj_pos : 0 < q_conj := div_pos hp_pos hp1_pos
  set m : ℕ := Nat.floor p + 1
  have hm : p < (m : ℝ) := by exact_mod_cast Nat.lt_floor_add_one p
  set C_base : ℝ :=
    ((1 / p) * ((m : ℝ) * C₂) ^ p * (2 / (q_conj * C₁)) ^ (p - 1)) / (C₁ / 2)
  have _hC_base_pos : 0 < C_base := by positivity
  set C_grad : ℝ :=
    (2 : ℝ) ^ ((p - 1) / p) * (C_base / p ^ p + (m : ℝ) ^ p) ^ (1 / p) * (2 * max 1 c_cut)
  have hC_grad_pos : 0 < C_grad := by positivity
  set K : ℝ := C_sob * C_grad
  refine ⟨K, mul_pos hC_sob_pos hC_grad_pos, ?_⟩
  intro A Ω u gradU a x₀ r₁ r₂ δ q_exp hu hu_nn ha_nn hr₁ hr₁₂ hB₂ hδ hq_lt _hq_ne hu_int
  dsimp only
  have hr₂ : 0 < r₂ := hr₁.trans hr₁₂
  set γ : ℝ := p - 1 - q_exp
  have hγ : 0 < γ := sub_pos.2 hq_lt
  set r_mid : ℝ := (r₁ + r₂) / 2
  have hr₁_mid : r₁ < r_mid := by dsimp only [r_mid]; linarith
  have hmid_r₂ : r_mid < r₂ := by dsimp only [r_mid]; linarith
  obtain ⟨ψ, hψ, hψ_rng, hψ_one, hψ_supp, hψ_grad, -⟩ := hcut x₀ hr₁.le hr₁_mid
  have hψ01 : ∀ x, ψ x ∈ Set.Icc 0 1 := fun x ↦ hψ_rng ⟨x, rfl⟩
  have hψ_ball₂ : tsupport ψ ⊆ Metric.ball x₀ r₂ :=
    hψ_supp.trans (Metric.closedBall_subset_ball hmid_r₂)
  have hψc : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ r_mid)
      ((subset_tsupport ψ).trans hψ_supp)
  have hB₁_sub_B₂ : Metric.ball x₀ r₁ ⊆ Metric.ball x₀ r₂ := Metric.ball_subset_ball hr₁₂.le
  have hB₂_Ω : Metric.ball x₀ r₂ ⊆ (Ω : Set E) := Metric.ball_subset_closedBall.trans hB₂
  have hB₁_Ω : Metric.ball x₀ r₁ ⊆ (Ω : Set E) := hB₁_sub_B₂.trans hB₂_Ω
  let L : Set E := tsupport ψ
  have hL_meas : MeasurableSet L := hψc.isCompact.measurableSet
  have hL_Ω : L ⊆ (Ω : Set E) := hψ_ball₂.trans hB₂_Ω
  have hψ_grad_bd : ∀ x, ‖∇ ψ x‖ ≤ 2 * max 1 c_cut / (r₂ - r₁) := fun x ↦ by
    have hgap : r_mid - r₁ = (r₂ - r₁) / 2 := by dsimp only [r_mid]; ring
    have h1 : ‖∇ ψ x‖ ≤ c_cut / ((r₂ - r₁) / 2) := by simpa only [hgap] using hψ_grad x
    calc ‖∇ ψ x‖ ≤ c_cut / ((r₂ - r₁) / 2) := h1
      _ = 2 * c_cut / (r₂ - r₁) := by rw [div_div_eq_mul_div]; ring
      _ ≤ 2 * max 1 c_cut / (r₂ - r₁) := by
          gcongr
          exact le_max_right _ _
  let η : E → ℝ := fun x ↦ ψ x ^ m
  have hη : ContDiff ℝ (⊤ : ℕ∞) η := hψ.pow m
  have hm_ne : m ≠ 0 := by
    have : (1 : ℝ) < (m : ℝ) := hp1.trans hm
    exact_mod_cast (by linarith : (0 : ℝ) < m).ne'
  have hη_supp : ∀ x, x ∉ L → η x = 0 := fun x hx ↦ by
    simp [η, image_eq_zero_of_notMem_tsupport hx, zero_pow hm_ne]
  have hηc : HasCompactSupport η := HasCompactSupport.intro hψc.isCompact hη_supp
  have hη_tsupp : tsupport η ⊆ Metric.ball x₀ r₂ :=
    (closure_minimal (fun x hx ↦ by
      by_contra hnot; exact hx (hη_supp x hnot)) hψc.isCompact.isClosed).trans hψ_ball₂
  have hη01 : ∀ x, η x ∈ Set.Icc 0 1 := fun x ↦
    ⟨pow_nonneg (hψ01 x).1 m, pow_le_one₀ (hψ01 x).1 (hψ01 x).2⟩
  have hgrad_η : ∀ x, ∇ η x = ((m : ℝ) * ψ x ^ (m - 1)) • ∇ ψ x := fun x ↦ by
    have hfd := ((hψ.differentiable (by simp) x).hasFDerivAt).pow m
    rw [gradient, hfd.fderiv, map_smul, ← gradient, nsmul_eq_mul]
  let G : ℝ → ℝ := smoothShiftPow δ (q_exp / p)
  have hG : ContDiff ℝ 1 G := contDiff_smoothShiftPow hδ (q_exp / p)
  have hqp_le1 : q_exp / p ≤ 1 := (div_le_one hp_pos).2 (by linarith)
  obtain ⟨M_G, hM_G_nn, hG_bdd⟩ := exists_abs_deriv_smoothShiftPow_le hδ hqp_le1
  have hsob_est := hsob hu.w1pLoc hr₂ hB₂ hη hηc hη_tsupp hG hM_G_nn hG_bdd
  dsimp only at hsob_est
  have hnp := negPow_caccioppoli_supersol hu hu_nn hγ hδ hm hψ hψc hL_Ω hψ01
  obtain ⟨_, hg_int, hrhs_int⟩ :=
    negPow_caccioppoli_integrableOn hu hu_nn hγ hδ m hψ hψc hL_Ω hψ01
  have ha_ge0 : 0 ≤ ∫ x in L, a x * (ψ x ^ m * (u x + δ) ^ (-γ)) ∂volume := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hL_Ω ha_nn,
      ae_restrict_of_ae_restrict_of_subset hL_Ω hu_nn] with x hax hux
    have hax0 : 0 ≤ a x := hax
    have hux0 : 0 ≤ u x := hux
    exact mul_nonneg hax0 (mul_nonneg (pow_nonneg (hψ01 x).1 _)
      (Real.rpow_nonneg (by linarith) _))
  have h_cac_energy :
      (∫ x in L, ψ x ^ m * (u x + δ) ^ (-γ - 1) * ‖gradU x‖ ^ p ∂volume) ≤
        (C_base / γ ^ p) * ∫ x in L, ‖∇ ψ x‖ ^ p * (u x + δ) ^ q_exp ∂volume := by
    have hden : 0 < C₁ * γ / 2 := by positivity
    have hmid : (C₁ * γ / 2) *
          (∫ x in L, ψ x ^ m * (u x + δ) ^ (-γ - 1) * ‖gradU x‖ ^ p ∂volume) ≤
        (1 / p) * ((m : ℝ) * C₂) ^ p * (2 / (q_conj * C₁ * γ)) ^ (p - 1) *
          ∫ x in L, ‖∇ ψ x‖ ^ p * (u x + δ) ^ q_exp ∂volume := by
      have hq_rew : p - 1 - γ = q_exp := by dsimp only [γ]; ring
      simpa only [hq_rew] using le_trans (le_add_of_nonneg_left ha_ge0) hnp
    have hdiv := (le_div_iff₀' hden).2 hmid
    have hrew :
        ((1 / p) * ((m : ℝ) * C₂) ^ p * (2 / (q_conj * C₁ * γ)) ^ (p - 1) *
            ∫ x in L, ‖∇ ψ x‖ ^ p * (u x + δ) ^ q_exp ∂volume) / (C₁ * γ / 2) =
          (C_base / γ ^ p) * ∫ x in L, ‖∇ ψ x‖ ^ p * (u x + δ) ^ q_exp ∂volume := by
      dsimp only [C_base]
      rw [show (2 / (q_conj * C₁ * γ)) ^ (p - 1) =
          (2 / (q_conj * C₁)) ^ (p - 1) * γ ^ (-(p - 1)) by
        rw [show 2 / (q_conj * C₁ * γ) = (2 / (q_conj * C₁)) * γ⁻¹ by ring_nf,
          Real.mul_rpow (by positivity) (inv_nonneg.2 hγ.le), ← Real.rpow_neg_one,
          ← Real.rpow_mul hγ.le, neg_one_mul]]
      have hgp : γ ^ (-(p - 1)) / γ = (γ ^ p)⁻¹ := by
        rw [← Real.rpow_sub_one hγ.ne', show -(p - 1) - 1 = -p by ring, Real.rpow_neg hγ.le]
      calc (((1 / p) * ((m : ℝ) * C₂) ^ p * ((2 / (q_conj * C₁)) ^ (p - 1) * γ ^ (-(p - 1))) *
            ∫ x in L, ‖∇ ψ x‖ ^ p * (u x + δ) ^ q_exp ∂volume) / (C₁ * γ / 2))
          = ((1 / p) * ((m : ℝ) * C₂) ^ p * (2 / (q_conj * C₁)) ^ (p - 1) / (C₁ / 2)) *
              (γ ^ (-(p - 1)) / γ) *
                ∫ x in L, ‖∇ ψ x‖ ^ p * (u x + δ) ^ q_exp ∂volume := by
              set Iψ := ∫ x in L, ‖∇ ψ x‖ ^ p * (u x + δ) ^ q_exp ∂volume
              ring_nf
        _ = _ := by rw [hgp]; ring
    rwa [hrew] at hdiv
  have hB₂_pos : volume (Metric.ball x₀ r₂) ≠ 0 := (measure_ball_pos volume x₀ hr₂).ne'
  have hB₂_top : volume (Metric.ball x₀ r₂) ≠ ⊤ := measure_ball_lt_top.ne
  have hB₁_pos : volume (Metric.ball x₀ r₁) ≠ 0 := (measure_ball_pos volume x₀ hr₁).ne'
  have hB₁_top : volume (Metric.ball x₀ r₁) ≠ ⊤ := measure_ball_lt_top.ne
  have hB₂_rpos : 0 < volume.real (Metric.ball x₀ r₂) := ENNReal.toReal_pos hB₂_pos hB₂_top
  have hB₁_rpos : 0 < volume.real (Metric.ball x₀ r₁) := ENNReal.toReal_pos hB₁_pos hB₁_top
  have h_gradψ_L :
      (∫ x in L, ‖∇ ψ x‖ ^ p * (u x + δ) ^ q_exp ∂volume) ≤
        (2 * max 1 c_cut / (r₂ - r₁)) ^ p *
          ∫ x in Metric.ball x₀ r₂, (u x + δ) ^ q_exp ∂volume := by
    have hq_rew : p - 1 - γ = q_exp := by dsimp only [γ]; ring
    have hrhs_int' : IntegrableOn (fun x ↦ ‖∇ ψ x‖ ^ p * (u x + δ) ^ q_exp) L volume := by
      simpa only [hq_rew] using hrhs_int
    have hpt :
        (∫ x in L, ‖∇ ψ x‖ ^ p * (u x + δ) ^ q_exp ∂volume) ≤
          ∫ x in L, (2 * max 1 c_cut / (r₂ - r₁)) ^ p * (u x + δ) ^ q_exp ∂volume := by
      have h_rhsL : IntegrableOn
          (fun x ↦ (2 * max 1 c_cut / (r₂ - r₁)) ^ p * (u x + δ) ^ q_exp) L volume :=
        (hu_int.mono_set hψ_ball₂).const_mul _
      refine integral_mono_ae hrhs_int' h_rhsL ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hL_Ω hu_nn] with x hux
      have hux0 : 0 ≤ u x := hux
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _)
      exact Real.rpow_le_rpow (norm_nonneg _) (hψ_grad_bd x) hp_pos.le
    calc (∫ x in L, ‖∇ ψ x‖ ^ p * (u x + δ) ^ q_exp ∂volume)
        ≤ (2 * max 1 c_cut / (r₂ - r₁)) ^ p * ∫ x in L, (u x + δ) ^ q_exp ∂volume := by
          rw [← integral_const_mul]; exact hpt
      _ ≤ (2 * max 1 c_cut / (r₂ - r₁)) ^ p *
            ∫ x in Metric.ball x₀ r₂, (u x + δ) ^ q_exp ∂volume := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
          refine setIntegral_mono_set hu_int ?_ hψ_ball₂.eventuallySubset
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hB₂_Ω hu_nn] with x hux
          have hux0 : 0 ≤ u x := hux
          exact Real.rpow_nonneg (by linarith) _
  set M_q : ℝ := max 1 (|q_exp| / γ)
  have hM_q_pos : 0 < M_q := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set Avg₂ : ℝ := ⨍ x in Metric.ball x₀ r₂, (u x + δ) ^ q_exp ∂volume
  have hAvg₂_nn : 0 ≤ Avg₂ := by
    dsimp only [Avg₂]
    rw [setAverage_eq, smul_eq_mul]
    refine mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg_of_ae ?_)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hB₂_Ω hu_nn] with x hux
    have hux0 : 0 ≤ u x := hux
    exact Real.rpow_nonneg (by linarith) _
  set R_rhs : ℝ := C_grad * (r₂ - r₁)⁻¹ * M_q * Avg₂ ^ (1 / p)
  have hr₂₁_pos : 0 < r₂ - r₁ := sub_pos.2 hr₁₂
  have hR_rhs_nn : 0 ≤ R_rhs := by positivity
  have h_rhs_lint :
      (⨍⁻ x in Metric.ball x₀ r₂,
          ‖(η x * deriv G (u x)) • gradU x + G (u x) • ∇ η x‖ₑ ^ p ∂volume) ^ (1 / p) ≤
        ENNReal.ofReal R_rhs := by
    let t1 : E → ℝ := fun x ↦ |q_exp / p| ^ p * (ψ x ^ m * (u x + δ) ^ (-γ - 1) * ‖gradU x‖ ^ p)
    let t2 : E → ℝ := fun x ↦ (m : ℝ) ^ p * (‖∇ ψ x‖ ^ p * (u x + δ) ^ q_exp)
    have hq_rew : p - 1 - γ = q_exp := by dsimp only [γ]; ring
    have ht1_int_B₂ : IntegrableOn t1 (Metric.ball x₀ r₂) volume := by
      have hind : Integrable (Set.indicator L t1) volume :=
        (integrable_indicator_iff hL_meas).2 (hg_int.const_mul _)
      have heq : Set.indicator (Metric.ball x₀ r₂) t1 = Set.indicator L t1 := by
        ext x
        by_cases hxL : x ∈ L
        · simp [indicator_of_mem hxL, indicator_of_mem (hψ_ball₂ hxL)]
        · have ht10 : t1 x = 0 := by
            simp [t1, image_eq_zero_of_notMem_tsupport hxL, zero_pow hm_ne]
          by_cases hxB : x ∈ Metric.ball x₀ r₂
          · simp [indicator_of_mem hxB, indicator_of_notMem hxL, ht10]
          · simp [indicator_of_notMem hxB, indicator_of_notMem hxL]
      exact (integrable_indicator_iff measurableSet_ball).1 (heq ▸ hind)
    have h_pt_enn : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ r₂),
        ‖(η x * deriv G (u x)) • gradU x + G (u x) • ∇ η x‖ₑ ^ p ≤
          (2 : ℝ≥0∞) ^ (p - 1) * (ENNReal.ofReal (t1 x) + ENNReal.ofReal (t2 x)) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hB₂_Ω hu_nn] with x hux
      have hux0 : 0 ≤ u x := hux
      have hud_pos : 0 < u x + δ := by linarith
      have htri : ‖(η x * deriv G (u x)) • gradU x + G (u x) • ∇ η x‖ₑ ^ p ≤
          (2 : ℝ≥0∞) ^ (p - 1) *
            (‖(η x * deriv G (u x)) • gradU x‖ₑ ^ p + ‖G (u x) • ∇ η x‖ₑ ^ p) :=
        (ENNReal.rpow_le_rpow (eNorm_add_le _ _) hp_pos.le).trans
          (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp1.le)
      refine htri.trans (mul_le_mul' le_rfl (add_le_add ?_ ?_))
      · have hGx' : deriv G (u x) = (q_exp / p) * (u x + δ) ^ (q_exp / p - 1) :=
          deriv_smoothShiftPow_of_nonneg hδ hux0 (q_exp / p)
        have h_nrm : ‖(η x * deriv G (u x)) • gradU x‖ ^ p ≤ t1 x := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hη01 x).1, hGx', abs_mul,
            abs_of_nonneg (Real.rpow_nonneg hud_pos.le _),
            Real.mul_rpow (mul_nonneg (hη01 x).1 (mul_nonneg (abs_nonneg _)
              (Real.rpow_nonneg hud_pos.le _))) (norm_nonneg _),
            Real.mul_rpow (hη01 x).1 (mul_nonneg (abs_nonneg _)
              (Real.rpow_nonneg hud_pos.le _)),
            Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg hud_pos.le _),
            ← Real.rpow_mul hud_pos.le]
          have hexp : (q_exp / p - 1) * p = -γ - 1 := by
            dsimp only [γ]; field_simp [hp_pos.ne']; ring
          have hηp : η x ^ p ≤ ψ x ^ m := by
            rcases eq_or_lt_of_le (hη01 x).1 with h0 | hpos
            · simp only [← h0, Real.zero_rpow hp_pos.ne']
              exact (hη01 x).1
            · exact (Real.rpow_le_rpow_of_exponent_ge hpos (hη01 x).2 hp1.le).trans_eq
                (Real.rpow_one _)
          rw [hexp]
          have hmul_le : η x ^ p * (|q_exp / p| ^ p * (u x + δ) ^ (-γ - 1)) * ‖gradU x‖ ^ p ≤
              ψ x ^ m * (|q_exp / p| ^ p * (u x + δ) ^ (-γ - 1)) * ‖gradU x‖ ^ p := by
            gcongr
          calc η x ^ p * (|q_exp / p| ^ p * (u x + δ) ^ (-γ - 1)) * ‖gradU x‖ ^ p
              ≤ ψ x ^ m * (|q_exp / p| ^ p * (u x + δ) ^ (-γ - 1)) * ‖gradU x‖ ^ p := hmul_le
            _ = t1 x := by dsimp only [t1]; ring
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
        exact ENNReal.ofReal_le_ofReal h_nrm
      · have hGx : G (u x) = (u x + δ) ^ (q_exp / p) :=
          smoothShiftPow_eq_add_rpow hδ hux0 (q_exp / p)
        have h_nrm : ‖G (u x) • ∇ η x‖ ^ p ≤ t2 x := by
          rw [hGx, hgrad_η, smul_smul, norm_smul, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (Real.rpow_nonneg hud_pos.le _),
            abs_of_nonneg (mul_nonneg (Nat.cast_nonneg m) (pow_nonneg (hψ01 x).1 _)),
            Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hud_pos.le _)
              (mul_nonneg (Nat.cast_nonneg m) (pow_nonneg (hψ01 x).1 _))) (norm_nonneg _),
            Real.mul_rpow (Real.rpow_nonneg hud_pos.le _)
              (mul_nonneg (Nat.cast_nonneg m) (pow_nonneg (hψ01 x).1 _)),
            ← Real.rpow_mul hud_pos.le, div_mul_cancel₀ _ hp_pos.ne']
          have hψ_le : (m : ℝ) * ψ x ^ (m - 1) ≤ (m : ℝ) := by
            calc (m : ℝ) * ψ x ^ (m - 1) ≤ (m : ℝ) * 1 :=
                  mul_le_mul_of_nonneg_left (pow_le_one₀ (hψ01 x).1 (hψ01 x).2)
                    (Nat.cast_nonneg m)
              _ = (m : ℝ) := mul_one _
          have hp_le : ((m : ℝ) * ψ x ^ (m - 1)) ^ p ≤ (m : ℝ) ^ p :=
            Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg m) (pow_nonneg (hψ01 x).1 _))
              hψ_le hp_pos.le
          calc (u x + δ) ^ q_exp * ((m : ℝ) * ψ x ^ (m - 1)) ^ p * ‖∇ ψ x‖ ^ p
              ≤ (u x + δ) ^ q_exp * (m : ℝ) ^ p * ‖∇ ψ x‖ ^ p := by gcongr
            _ = t2 x := by dsimp only [t2]; ring
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
        exact ENNReal.ofReal_le_ofReal h_nrm
    have h1_eq : (∫⁻ x in Metric.ball x₀ r₂, ENNReal.ofReal (t1 x) ∂volume) =
        ENNReal.ofReal (∫ x in L, t1 x ∂volume) := by
      have h_sub_eq : (∫⁻ x in Metric.ball x₀ r₂, ENNReal.ofReal (t1 x) ∂volume) =
          ∫⁻ x in L, ENNReal.ofReal (t1 x) ∂volume := by
        rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator hL_meas]
        congr 1; ext x
        by_cases hxL : x ∈ L
        · simp [indicator_of_mem hxL, indicator_of_mem (hψ_ball₂ hxL)]
        · have ht10 : t1 x = 0 := by
            simp [t1, image_eq_zero_of_notMem_tsupport hxL, zero_pow hm_ne]
          simp [indicator_of_notMem hxL, ht10]
      have ht1_int : IntegrableOn t1 L volume := hg_int.const_mul _
      have ht1_norm : (∫ x in L, t1 x ∂volume) = ∫ x in L, ‖t1 x‖ ∂volume := by
        refine setIntegral_congr_ae hL_meas ?_
        filter_upwards [(ae_restrict_iff' hL_meas).1
          (ae_restrict_of_ae_restrict_of_subset hL_Ω hu_nn)] with x hux hxL
        have hux0 : 0 ≤ u x := hux hxL
        have hnn : 0 ≤ t1 x := mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (mul_nonneg (mul_nonneg (pow_nonneg (hψ01 x).1 _) (Real.rpow_nonneg (by linarith) _))
            (Real.rpow_nonneg (norm_nonneg _) _))
        exact (Real.norm_of_nonneg hnn).symm
      rw [h_sub_eq, ht1_norm, ofReal_integral_norm_eq_lintegral_eNorm ht1_int]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hL_Ω hu_nn] with x hux
      have hux0 : 0 ≤ u x := hux
      have hnn : 0 ≤ t1 x := mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (mul_nonneg (mul_nonneg (pow_nonneg (hψ01 x).1 _) (Real.rpow_nonneg (by linarith) _))
          (Real.rpow_nonneg (norm_nonneg _) _))
      rw [← ofReal_norm, Real.norm_of_nonneg hnn]
    have h2_eq : (∫⁻ x in Metric.ball x₀ r₂, ENNReal.ofReal (t2 x) ∂volume) =
        ENNReal.ofReal (∫ x in L, t2 x ∂volume) := by
      have h_sub_eq : (∫⁻ x in Metric.ball x₀ r₂, ENNReal.ofReal (t2 x) ∂volume) =
          ∫⁻ x in L, ENNReal.ofReal (t2 x) ∂volume := by
        rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator hL_meas]
        congr 1; ext x
        by_cases hxL : x ∈ L
        · simp [indicator_of_mem hxL, indicator_of_mem (hψ_ball₂ hxL)]
        · have ht20 : t2 x = 0 := by
            simp [t2, gradient_of_notMem_tsupport hxL, Real.zero_rpow hp_pos.ne']
          simp [indicator_of_notMem hxL, ht20]
      have ht2_int : IntegrableOn t2 L volume :=
        (by simpa only [hq_rew] using hrhs_int :
          IntegrableOn (fun x ↦ ‖∇ ψ x‖ ^ p * (u x + δ) ^ q_exp) L volume).const_mul _
      have ht2_norm : (∫ x in L, t2 x ∂volume) = ∫ x in L, ‖t2 x‖ ∂volume := by
        refine setIntegral_congr_ae hL_meas ?_
        filter_upwards [(ae_restrict_iff' hL_meas).1
          (ae_restrict_of_ae_restrict_of_subset hL_Ω hu_nn)] with x hux hxL
        have hux0 : 0 ≤ u x := hux hxL
        have hnn : 0 ≤ t2 x := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _)
          (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (by linarith) _))
        exact (Real.norm_of_nonneg hnn).symm
      rw [h_sub_eq, ht2_norm, ofReal_integral_norm_eq_lintegral_eNorm ht2_int]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hL_Ω hu_nn] with x hux
      have hux0 : 0 ≤ u x := hux
      have hnn : 0 ≤ t2 x := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _)
        (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (by linarith) _))
      rw [← ofReal_norm, Real.norm_of_nonneg hnn]
    have ht1_nn : 0 ≤ ∫ x in L, t1 x ∂volume := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hL_Ω hu_nn] with x hux
      have hux0 : 0 ≤ u x := hux
      exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (mul_nonneg (mul_nonneg (pow_nonneg (hψ01 x).1 _) (Real.rpow_nonneg (by linarith) _))
          (Real.rpow_nonneg (norm_nonneg _) _))
    have ht2_nn : 0 ≤ ∫ x in L, t2 x ∂volume := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hL_Ω hu_nn] with x hux
      have hux0 : 0 ≤ u x := hux
      exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _)
        (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (by linarith) _))
    have h_sum_real :
        (2 : ℝ) ^ (p - 1) * (∫ x in L, t1 x ∂volume + ∫ x in L, t2 x ∂volume) ≤
          R_rhs ^ p * volume.real (Metric.ball x₀ r₂) := by
      have ht1_le : ∫ x in L, t1 x ∂volume ≤
          (C_base / p ^ p) * M_q ^ p * ∫ x in L, ‖∇ ψ x‖ ^ p * (u x + δ) ^ q_exp ∂volume := by
        dsimp only [t1]
        rw [integral_const_mul]
        have hqp_abs : |q_exp / p| ^ p * (C_base / γ ^ p) ≤ (C_base / p ^ p) * M_q ^ p := by
          rw [abs_div, abs_of_pos hp_pos, Real.div_rpow (abs_nonneg _) hp_pos.le]
          have hq_le : (|q_exp| / γ) ^ p ≤ M_q ^ p :=
            Real.rpow_le_rpow (by positivity) (le_max_right 1 _) hp_pos.le
          rw [Real.div_rpow (abs_nonneg _) hγ.le] at hq_le
          calc (|q_exp| ^ p / p ^ p) * (C_base / γ ^ p)
              = (C_base / p ^ p) * (|q_exp| ^ p / γ ^ p) := by ring
            _ ≤ (C_base / p ^ p) * M_q ^ p := by gcongr
        have hrhs_nn : 0 ≤ ∫ x in L, ‖∇ ψ x‖ ^ p * (u x + δ) ^ q_exp ∂volume := by
          refine integral_nonneg_of_ae ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hL_Ω hu_nn] with x hux
          have hux0 : 0 ≤ u x := hux
          exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (by linarith) _)
        calc |q_exp / p| ^ p * ∫ x in L, ψ x ^ m * (u x + δ) ^ (-γ - 1) * ‖gradU x‖ ^ p ∂volume
            ≤ |q_exp / p| ^ p *
                ((C_base / γ ^ p) * ∫ x in L, ‖∇ ψ x‖ ^ p * (u x + δ) ^ q_exp ∂volume) :=
              mul_le_mul_of_nonneg_left h_cac_energy (Real.rpow_nonneg (abs_nonneg _) _)
          _ = (|q_exp / p| ^ p * (C_base / γ ^ p)) *
                ∫ x in L, ‖∇ ψ x‖ ^ p * (u x + δ) ^ q_exp ∂volume := by ring
          _ ≤ (C_base / p ^ p) * M_q ^ p *
                ∫ x in L, ‖∇ ψ x‖ ^ p * (u x + δ) ^ q_exp ∂volume :=
              mul_le_mul_of_nonneg_right hqp_abs hrhs_nn
      have ht2_le : ∫ x in L, t2 x ∂volume ≤
          (m : ℝ) ^ p * M_q ^ p * ∫ x in L, ‖∇ ψ x‖ ^ p * (u x + δ) ^ q_exp ∂volume := by
        dsimp only [t2]
        rw [integral_const_mul]
        have h1M : 1 ≤ M_q ^ p := Real.one_le_rpow (le_max_left 1 _) hp_pos.le
        have hrhs_nn : 0 ≤ ∫ x in L, ‖∇ ψ x‖ ^ p * (u x + δ) ^ q_exp ∂volume := by
          refine integral_nonneg_of_ae ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hL_Ω hu_nn] with x hux
          have hux0 : 0 ≤ u x := hux
          exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (by linarith) _)
        calc (m : ℝ) ^ p * ∫ x in L, ‖∇ ψ x‖ ^ p * (u x + δ) ^ q_exp ∂volume
            = (m : ℝ) ^ p * 1 * ∫ x in L, ‖∇ ψ x‖ ^ p * (u x + δ) ^ q_exp ∂volume := by ring
          _ ≤ (m : ℝ) ^ p * M_q ^ p * ∫ x in L, ‖∇ ψ x‖ ^ p * (u x + δ) ^ q_exp ∂volume := by
              gcongr
      have h_avg_int : ∫ x in Metric.ball x₀ r₂, (u x + δ) ^ q_exp ∂volume =
          Avg₂ * volume.real (Metric.ball x₀ r₂) := by
        dsimp only [Avg₂]
        rw [setAverage_eq, smul_eq_mul, mul_right_comm,
          inv_mul_cancel₀ hB₂_rpos.ne', one_mul]
      have hR_pow : R_rhs ^ p =
          (2 : ℝ) ^ (p - 1) * (C_base / p ^ p + (m : ℝ) ^ p) * M_q ^ p *
            (2 * max 1 c_cut / (r₂ - r₁)) ^ p * Avg₂ := by
        dsimp only [R_rhs, C_grad]
        have h1 : 0 ≤ (2 : ℝ) ^ ((p - 1) / p) := by positivity
        have h2 : 0 ≤ (C_base / p ^ p + (m : ℝ) ^ p) ^ (1 / p) := by positivity
        have h3 : 0 ≤ 2 * max 1 c_cut := by positivity
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hAvg₂_nn _),
          Real.mul_rpow (by positivity) hM_q_pos.le,
          Real.mul_rpow (by positivity) (inv_nonneg.2 hr₂₁_pos.le),
          Real.mul_rpow (mul_nonneg h1 h2) h3,
          Real.mul_rpow h1 h2,
          ← Real.rpow_mul zero_le_two,
          ← Real.rpow_mul (by positivity : 0 ≤ C_base / p ^ p + (m : ℝ) ^ p),
          ← Real.rpow_mul hAvg₂_nn,
          div_mul_cancel₀ _ hp_pos.ne', one_div_mul_cancel hp_pos.ne',
          Real.rpow_one, Real.rpow_one,
          div_eq_mul_inv (2 * max 1 c_cut) (r₂ - r₁),
          Real.mul_rpow h3 (inv_nonneg.2 hr₂₁_pos.le)]
        ring
      calc (2 : ℝ) ^ (p - 1) * (∫ x in L, t1 x ∂volume + ∫ x in L, t2 x ∂volume)
          ≤ (2 : ℝ) ^ (p - 1) *
              (((C_base / p ^ p) + (m : ℝ) ^ p) * M_q ^ p *
                ∫ x in L, ‖∇ ψ x‖ ^ p * (u x + δ) ^ q_exp ∂volume) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith [ht1_le, ht2_le]
        _ ≤ (2 : ℝ) ^ (p - 1) *
              (((C_base / p ^ p) + (m : ℝ) ^ p) * M_q ^ p *
                ((2 * max 1 c_cut / (r₂ - r₁)) ^ p *
                  ∫ x in Metric.ball x₀ r₂, (u x + δ) ^ q_exp ∂volume)) := by
            gcongr
        _ = R_rhs ^ p * volume.real (Metric.ball x₀ r₂) := by
            rw [h_avg_int, hR_pow]; ring
    have h_lint_le :
        (∫⁻ x in Metric.ball x₀ r₂,
            ‖(η x * deriv G (u x)) • gradU x + G (u x) • ∇ η x‖ₑ ^ p ∂volume) ≤
          ENNReal.ofReal (R_rhs ^ p * volume.real (Metric.ball x₀ r₂)) := by
      have h_two_pow : (2 : ℝ≥0∞) ^ (p - 1) = ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) := by
        rw [← ENNReal.ofReal_rpow_of_pos zero_lt_two]; norm_num
      calc (∫⁻ x in Metric.ball x₀ r₂,
              ‖(η x * deriv G (u x)) • gradU x + G (u x) • ∇ η x‖ₑ ^ p ∂volume)
          ≤ ∫⁻ x in Metric.ball x₀ r₂,
              (2 : ℝ≥0∞) ^ (p - 1) * (ENNReal.ofReal (t1 x) + ENNReal.ofReal (t2 x)) ∂volume :=
            lintegral_mono_ae h_pt_enn
        _ = (2 : ℝ≥0∞) ^ (p - 1) *
              ((∫⁻ x in Metric.ball x₀ r₂, ENNReal.ofReal (t1 x) ∂volume) +
                ∫⁻ x in Metric.ball x₀ r₂, ENNReal.ofReal (t2 x) ∂volume) := by
            rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp1_pos.le (by norm_num)),
              lintegral_add_left' (ht1_int_B₂.aestronglyMeasurable.aemeasurable.ennreal_ofReal)]
        _ = ENNReal.ofReal ((2 : ℝ) ^ (p - 1) *
              (∫ x in L, t1 x ∂volume + ∫ x in L, t2 x ∂volume)) := by
            rw [h1_eq, h2_eq, ← ENNReal.ofReal_add ht1_nn ht2_nn, h_two_pow,
              ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (R_rhs ^ p * volume.real (Metric.ball x₀ r₂)) :=
            ENNReal.ofReal_le_ofReal h_sum_real
    have h_avg_enn :
        (⨍⁻ x in Metric.ball x₀ r₂,
            ‖(η x * deriv G (u x)) • gradU x + G (u x) • ∇ η x‖ₑ ^ p ∂volume) ≤
          ENNReal.ofReal (R_rhs ^ p) := by
      rw [setLAverage_eq, ENNReal.div_le_iff_le_mul (Or.inl hB₂_pos) (Or.inl hB₂_top),
        ← ENNReal.ofReal_toReal hB₂_top, ← Measure.real_def,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hR_rhs_nn _)]
      exact h_lint_le
    calc (⨍⁻ x in Metric.ball x₀ r₂,
            ‖(η x * deriv G (u x)) • gradU x + G (u x) • ∇ η x‖ₑ ^ p ∂volume) ^ (1 / p)
        ≤ (ENNReal.ofReal (R_rhs ^ p)) ^ (1 / p) := ENNReal.rpow_le_rpow h_avg_enn (by positivity)
      _ = ENNReal.ofReal R_rhs := by
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hR_rhs_nn _) (by positivity),
            ← Real.rpow_mul hR_rhs_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  set S_top : ℝ := C_sob * r₂ * R_rhs
  have hS_top_nn : 0 ≤ S_top := by positivity
  have h_lhs_sob :
      (⨍⁻ x in Metric.ball x₀ r₂, ‖η x * G (u x)‖ₑ ^ (κ * p) ∂volume) ^ (1 / (κ * p)) ≤
        ENNReal.ofReal S_top := by
    calc (⨍⁻ x in Metric.ball x₀ r₂, ‖η x * G (u x)‖ₑ ^ (κ * p) ∂volume) ^ (1 / (κ * p))
        ≤ ENNReal.ofReal (C_sob * r₂) * ENNReal.ofReal R_rhs :=
          hsob_est.trans (mul_le_mul' le_rfl h_rhs_lint)
      _ = ENNReal.ofReal S_top := by
          rw [← ENNReal.ofReal_mul (by positivity)]
  have h_lint_B₁ :
      (∫⁻ x in Metric.ball x₀ r₁, ENNReal.ofReal ((u x + δ) ^ (κ * q_exp)) ∂volume) ≤
        ENNReal.ofReal (S_top ^ (κ * p) * volume.real (Metric.ball x₀ r₂)) := by
    have h_le_B₂ :
        (∫⁻ x in Metric.ball x₀ r₁, ENNReal.ofReal ((u x + δ) ^ (κ * q_exp)) ∂volume) ≤
          ∫⁻ x in Metric.ball x₀ r₂, ‖η x * G (u x)‖ₑ ^ (κ * p) ∂volume := by
      have h_eq_B₁ :
          (∫⁻ x in Metric.ball x₀ r₁, ENNReal.ofReal ((u x + δ) ^ (κ * q_exp)) ∂volume) =
            ∫⁻ x in Metric.ball x₀ r₁, ‖η x * G (u x)‖ₑ ^ (κ * p) ∂volume := by
        refine setLIntegral_congr_fun_ae measurableSet_ball ?_
        filter_upwards [(ae_restrict_iff' measurableSet_ball).1
          (ae_restrict_of_ae_restrict_of_subset hB₁_Ω hu_nn)] with x hux hxB₁
        have hux0 : 0 ≤ u x := hux hxB₁
        have hud_pos : 0 < u x + δ := by linarith
        have hψ1 : ψ x = 1 := hψ_one (Metric.ball_subset_closedBall hxB₁)
        have hη1 : η x = 1 := by simp [η, hψ1]
        have hGx : G (u x) = (u x + δ) ^ (q_exp / p) :=
          smoothShiftPow_eq_add_rpow hδ hux0 (q_exp / p)
        rw [hη1, one_mul, hGx, ← ofReal_norm,
          Real.norm_of_nonneg (Real.rpow_nonneg hud_pos.le _),
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hud_pos.le _) (by positivity),
          ← Real.rpow_mul hud_pos.le]
        have hexp : q_exp / p * (κ * p) = κ * q_exp := by field_simp [hp_pos.ne']
        rw [hexp]
      rw [h_eq_B₁]
      exact lintegral_mono_set hB₁_sub_B₂
    have hκp_pos : 0 < κ * p := by positivity
    have h_sob_pow := ENNReal.rpow_le_rpow h_lhs_sob hκp_pos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hκp_pos.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hS_top_nn hκp_pos.le,
      setLAverage_eq, ENNReal.div_le_iff_le_mul (Or.inl hB₂_pos) (Or.inl hB₂_top),
      ← ENNReal.ofReal_toReal hB₂_top, ← Measure.real_def,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hS_top_nn _)] at h_sob_pow
    exact h_le_B₂.trans h_sob_pow
  have huB₁_nn := ae_restrict_of_ae_restrict_of_subset hB₁_Ω hu_nn
  have huB₁_sm := aestronglyMeasurable_add_rpow
    (hu.w1pLoc.aestronglyMeasurable_val.mono_measure (Measure.restrict_mono hB₁_Ω le_rfl))
    huB₁_nn hδ (q := κ * q_exp)
  have h_enorm_eq :
      (∫⁻ x in Metric.ball x₀ r₁, ‖(u x + δ) ^ (κ * q_exp)‖ₑ ∂volume) =
        ∫⁻ x in Metric.ball x₀ r₁, ENNReal.ofReal ((u x + δ) ^ (κ * q_exp)) ∂volume := by
    refine lintegral_congr_ae ?_
    filter_upwards [huB₁_nn] with x hux
    have hux0 : 0 ≤ u x := hux
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  have hint_B₁ : IntegrableOn (fun x ↦ (u x + δ) ^ (κ * q_exp)) (Metric.ball x₀ r₁) volume :=
    ⟨huB₁_sm, by
      change (∫⁻ x in Metric.ball x₀ r₁, ‖(u x + δ) ^ (κ * q_exp)‖ₑ ∂volume) < ⊤
      rw [h_enorm_eq]
      exact h_lint_B₁.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint_B₁, ?_⟩
  have h_int_real :
      (∫ x in Metric.ball x₀ r₁, (u x + δ) ^ (κ * q_exp) ∂volume) ≤
        S_top ^ (κ * p) * volume.real (Metric.ball x₀ r₂) := by
    have h_norm :
        (∫ x in Metric.ball x₀ r₁, (u x + δ) ^ (κ * q_exp) ∂volume) =
          ∫ x in Metric.ball x₀ r₁, ‖(u x + δ) ^ (κ * q_exp)‖ ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [huB₁_nn] with x hux
      have hux0 : 0 ≤ u x := hux
      exact (Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)).symm
    have h_enn :
        ENNReal.ofReal (∫ x in Metric.ball x₀ r₁, (u x + δ) ^ (κ * q_exp) ∂volume) ≤
          ENNReal.ofReal (S_top ^ (κ * p) * volume.real (Metric.ball x₀ r₂)) := by
      rw [h_norm, ofReal_integral_norm_eq_lintegral_eNorm hint_B₁, h_enorm_eq]
      exact h_lint_B₁
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (Real.rpow_nonneg hS_top_nn _) measureReal_nonneg)).1 h_enn
  have h_vol_ratio :
      volume.real (Metric.ball x₀ r₂) / volume.real (Metric.ball x₀ r₁) =
        (r₂ / r₁) ^ n := by
    have hscale : r₂ = (r₂ / r₁) * r₁ := (div_mul_cancel₀ r₂ hr₁.ne').symm
    have hv := volume_real_ball_mul_pos x₀ (div_pos hr₂ hr₁) hr₁
    rw [← hscale] at hv
    rw [hv, mul_div_cancel_right₀ _ hB₁_rpos.ne']
  have h_avg_B₁ :
      (⨍ x in Metric.ball x₀ r₁, (u x + δ) ^ (κ * q_exp) ∂volume) ≤
        S_top ^ (κ * p) * (r₂ / r₁) ^ n := by
    rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div]
    calc (∫ x in Metric.ball x₀ r₁, (u x + δ) ^ (κ * q_exp) ∂volume) /
            volume.real (Metric.ball x₀ r₁)
        ≤ (S_top ^ (κ * p) * volume.real (Metric.ball x₀ r₂)) /
            volume.real (Metric.ball x₀ r₁) := by gcongr
      _ = S_top ^ (κ * p) *
            (volume.real (Metric.ball x₀ r₂) / volume.real (Metric.ball x₀ r₁)) := by ring
      _ = S_top ^ (κ * p) * (r₂ / r₁) ^ n := by rw [h_vol_ratio]
  have h_avg_B₁_nn : 0 ≤ ⨍ x in Metric.ball x₀ r₁, (u x + δ) ^ (κ * q_exp) ∂volume := by
    rw [setAverage_eq, smul_eq_mul]
    refine mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg_of_ae ?_)
    filter_upwards [huB₁_nn] with x hux
    have hux0 : 0 ≤ u x := hux
    exact Real.rpow_nonneg (by linarith) _
  have hκp_pos : 0 < κ * p := by positivity
  calc (⨍ x in Metric.ball x₀ r₁, (u x + δ) ^ (κ * q_exp) ∂volume) ^ (1 / (κ * p))
      ≤ (S_top ^ (κ * p) * (r₂ / r₁) ^ n) ^ (1 / (κ * p)) :=
        Real.rpow_le_rpow h_avg_B₁_nn h_avg_B₁ (by positivity)
    _ = (S_top ^ (κ * p)) ^ (1 / (κ * p)) * ((r₂ / r₁) ^ n) ^ (1 / (κ * p)) :=
        Real.mul_rpow (Real.rpow_nonneg hS_top_nn _) (by positivity)
    _ = S_top * (r₂ / r₁) ^ ((n : ℝ) / (κ * p)) := by
        rw [← Real.rpow_mul hS_top_nn, mul_one_div_cancel hκp_pos.ne', Real.rpow_one,
          ← Real.rpow_natCast (r₂ / r₁) n, ← Real.rpow_mul (by positivity)]
        congr 2; ring
    _ ≤ S_top * (r₂ / r₁) ^ ((n : ℝ) / p) := by
        refine mul_le_mul_of_nonneg_left ?_ hS_top_nn
        have h1_le_div : 1 ≤ r₂ / r₁ := (one_le_div hr₁).2 hr₁₂.le
        have hκ_gt1 : 1 ≤ κ := by
          dsimp only [κ]
          exact (one_le_div hnp_pos).2 (by linarith)
        have hexp_le : (n : ℝ) / (κ * p) ≤ (n : ℝ) / p := by
          rw [div_le_div_iff₀ hκp_pos hp_pos]
          have h1 : p ≤ κ * p := le_mul_of_one_le_left hp_pos.le hκ_gt1
          exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
        exact Real.rpow_le_rpow_of_exponent_le h1_le_div hexp_le
    _ = K * (r₂ / r₁) ^ ((n : ℝ) / p) * (r₂ / (r₂ - r₁)) *
          max 1 (|q_exp| / (p - 1 - q_exp)) * Avg₂ ^ (1 / p) := by
        dsimp only [S_top, R_rhs, K, M_q, γ]
        ring

end MoserStep


end PaperLib.PDE
