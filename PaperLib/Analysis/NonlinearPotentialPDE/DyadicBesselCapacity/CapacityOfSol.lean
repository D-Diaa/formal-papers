/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedPLaplacian.BesselWolff

import PaperLib.Analysis.NonlinearPotentialPDE.DyadicBesselCapacity.BesselKernelUpper
import PaperLib.Analysis.NonlinearPotentialPDE.DyadicBesselCapacity.DyadicMartingaleMax
import PaperLib.Analysis.NonlinearPotentialPDE.DyadicMuckenhouptWheeden.BesselKernelBounds
import PaperLib.Analysis.NonlinearPotentialPDE.DyadicMuckenhouptWheeden.GoodLambda
import PaperLib.Analysis.NonlinearPotentialPDE.MonotoneComparison
import PaperLib.Analysis.NonlinearPotentialPDE.WolffUpperEstimate

/-!
# Bessel Capacity Domination from Power-Source Renormalized Solvability

This module proves the forward Phuc–Verbitsky implication `(1) → (2)` in the supercritical range
`1 < p < N`, `q > p - 1`: every finite Borel measure `μ` supported in a compact subset `K ⊆ Ω`
admitting a power-source renormalized `p`-Laplace solution (`HasPowerSourceRenormalizedSol p q Ω μ`)
satisfies the Bessel capacity domination condition `SatisfiesBesselCapacityCond p q Ω μ`.

The proof combines:
1. A compact-collar truncation `U_K` inside `Ω` on which the bilateral Kilpeläinen–Malý /
   Phuc–Verbitsky lower Wolff estimate (`kilpelainenMaly_phucVerbitsky_wolffEstimate_proved`)
   converts the cube-average Wolff potential of `Λ := (u^q dx)|_{U_K} + ε μ|_K` into the
   pointwise `L^{s'}(dx)` weight `V(x) := 1_{U_K}(x) u_*(x)^{p - 1}` (`s' = q / (p - 1)`).
2. Shifted-dyadic martingale maximal domination (`dyadicMartingaleMax_lp_le`) together with the
   continuous Muckenhoupt–Wheeden $L^{s'}$ estimate (`rieszPotentialTrunc_lp_le_fracMax`) for the
   near-diagonal Bessel kernel and exterior-ball `L^{s'}` integrability
   (`memLp_besselKernel_compl_ball`) for the far part, yielding uniform
   `L^{s'}(Λ) → L^{s'}(dx)` boundedness of convolution with `TauCeti.besselKernel p`.
3. Duality with `schwartz_eq_convolution_besselKernel` and
   `eLpNorm_fourierMultiplier_eq_toBesselPotentialSpaceCLM` against the `1`-truncated auxiliary
   potential `min (G_p ⋆ |J^p φ|) 1`, concluding `μ E ≤ C₁ * besselCapacity p s E` for all
   compact `E ⊆ Ω` (`s = q / (q - p + 1)`).

## Main declarations

* `TauCeti.PDE.satisfiesBesselCapacityCond_of_hasPowerSourceRenormalizedSol_supercritical`:
  Phuc–Verbitsky `(1) → (2)` for `1 < p < N`, `p - 1 < q`, and compactly supported finite `μ` on
  bounded open `Ω`.
* `TauCeti.PDE.satisfiesBesselCapacityCond_of_hasPowerSourceRenormalizedSol_witness_fin3`:
  active non-vacuity witness on `EuclideanSpace ℝ (Fin 3)`.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Real SchwartzMap Topology

namespace TauCeti.PDE

/-! ### 1. Measurability, Geometric Collar, and Lower Wolff Cube Bounds -/

section Helpers

private lemma compl_nonempty_of_isBounded {N : ℕ} [NeZero N]
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩb : Bornology.IsBounded Ω) :
    Ωᶜ.Nonempty := by
  obtain ⟨R, hR⟩ := hΩb.subset_closedBall (0 : EuclideanSpace ℝ (Fin N))
  let y : EuclideanSpace ℝ (Fin N) :=
    (max R 0 + 1) • EuclideanSpace.single ⟨0, NeZero.pos N⟩ (1 : ℝ)
  refine ⟨y, fun hy ↦ ?_⟩
  have hnorm : ‖y‖ = max R 0 + 1 := by
    simp only [y, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
    exact abs_of_pos (by linarith [le_max_right R 0])
  have hmem := Metric.mem_closedBall.mp (hR hy)
  rw [dist_zero_right, hnorm] at hmem
  linarith [le_max_left R 0]

private lemma exists_dist_collar {N : ℕ} [NeZero N]
    {Ω K : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hK : IsCompact K) (hKne : K.Nonempty) (hKΩ : K ⊆ Ω) :
    Ωᶜ.Nonempty ∧ ∃ dK : ℝ, 0 < dK ∧ ∀ y ∈ K, ∀ z ∈ Ωᶜ, dK ≤ dist y z := by
  have hΩc : Ωᶜ.Nonempty := compl_nonempty_of_isBounded hΩb
  obtain ⟨x₀, hx₀K, hx₀min⟩ :=
    hK.exists_isMinOn hKne (Metric.continuous_infDist_pt Ωᶜ).continuousOn
  obtain ⟨ρ, hρ, hBρ⟩ := Metric.isOpen_iff.mp hΩ x₀ (hKΩ hx₀K)
  have hd_pos : 0 < Metric.infDist x₀ Ωᶜ := by
    refine lt_of_lt_of_le hρ ((Metric.le_infDist hΩc).mpr fun z hz ↦ ?_)
    by_contra! hlt
    exact hz (hBρ (Metric.mem_ball_comm.mp hlt))
  exact ⟨hΩc, Metric.infDist x₀ Ωᶜ, hd_pos, fun y hy z hz ↦
    (hx₀min hy).trans (Metric.infDist_le_dist_of_mem hz)⟩

private lemma measurable_besselKernel_local {N : ℕ} (s : ℝ) :
    Measurable (TauCeti.besselKernel s : EuclideanSpace ℝ (Fin N) → ℝ) := by
  have h1 : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
      p.1 ^ (s / 2 - 1) * Real.exp (-p.1)) :=
    (measurable_fst.pow_const _).mul (Real.continuous_exp.measurable.comp measurable_fst.neg)
  have h2 : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
      TauCeti.heatKernel (p.1 / (2 * π) ^ 2) p.2) := by
    have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
          TauCeti.heatKernel (p.1 / (2 * π) ^ 2) p.2) =
        fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
          (4 * π * (p.1 / (2 * π) ^ 2)) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) / 2) *
            Real.exp (-‖p.2‖ ^ 2 / (4 * (p.1 / (2 * π) ^ 2))) := by
      ext p; exact TauCeti.heatKernel_apply _ _
    rw [heq]
    have ht : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ p.1 / (2 * π) ^ 2) :=
      measurable_fst.div_const _
    exact ((measurable_const.mul ht).pow_const _).mul
      (Real.continuous_exp.measurable.comp
        (((continuous_norm.measurable.comp measurable_snd).pow_const 2).neg.div
          (measurable_const.mul ht)))
  have hunc : Measurable (Function.uncurry fun (u : ℝ) (x : EuclideanSpace ℝ (Fin N)) ↦
      u ^ (s / 2 - 1) * Real.exp (-u) * TauCeti.heatKernel (u / (2 * π) ^ 2) x) :=
    h1.mul h2
  have heq : (TauCeti.besselKernel s : EuclideanSpace ℝ (Fin N) → ℝ) = fun x ↦
      (Real.Gamma (s / 2))⁻¹ *
        ∫ u in Ioi (0 : ℝ),
          Function.uncurry (fun (u : ℝ) (x : EuclideanSpace ℝ (Fin N)) ↦
            u ^ (s / 2 - 1) * Real.exp (-u) * TauCeti.heatKernel (u / (2 * π) ^ 2) x) (u, x) := by
    ext x; exact TauCeti.besselKernel_def s x
  rw [heq]
  exact measurable_const.mul hunc.stronglyMeasurable.integral_prod_left.measurable

private lemma measurable_ereal_toENNReal : Measurable EReal.toENNReal :=
  Monotone.measurable fun _ _ hab ↦ EReal.toENNReal_le_toENNReal hab

private lemma coe_ennreal_le_iff_le_toENNReal {a : ℝ≥0∞} {y : EReal}
    (h : (a : EReal) ≤ y) : a ≤ y.toENNReal := by
  cases y with
  | bot => exact absurd h (not_le.mpr (EReal.bot_lt_zero.trans_le (EReal.coe_ennreal_nonneg a)))
  | top => simp
  | coe r =>
    have hr : 0 ≤ r := EReal.coe_le_coe_iff.mp ((EReal.coe_ennreal_nonneg a).trans h)
    rw [EReal.real_coe_toENNReal]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mp
      (h.trans_eq (by rw [EReal.coe_ennreal_ofReal, max_eq_left hr]))

private lemma cube_measure_le_of_wolffLower {N : ℕ} [NeZero N] {p K₁ r₀ : ℝ}
    (hp1 : 1 < p) (hpN : p < (N : ℝ)) (hK₁ : 0 < K₁)
    {Ω U_K : Set (EuclideanSpace ℝ (Fin N))} (hUΩ : U_K ⊆ Ω)
    {ν₀ Λ : Measure (EuclideanSpace ℝ (Fin N))} (hΛν : Λ ≤ ν₀.restrict Ω)
    {u : EuclideanSpace ℝ (Fin N) → EReal}
    (hinf : ∀ x ∈ U_K, 2 * Real.sqrt N * r₀ ≤ Metric.infDist x Ωᶜ / 3)
    (hwolff : ∀ x ∈ Ω,
      ((ENNReal.ofReal K₁⁻¹ * TauCeti.truncatedWolffPotential (ν₀.restrict Ω) 1 p (N : ℝ)
        (Metric.infDist x Ωᶜ / 3) x : ℝ≥0∞) : EReal) ≤ essLiminfOn Ω u x) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (e : Fin N → Fin 3) (k : ℤ) (x : EuclideanSpace ℝ (Fin N)),
        (2 : ℝ) ^ k ≤ r₀ →
        shiftedDyadicCube e k (shiftedDyadicIndex e k x) ⊆ U_K →
        ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
            Λ (shiftedDyadicCube e k (shiftedDyadicIndex e k x)) ≤
          ENNReal.ofReal C₀ *
            U_K.indicator (fun z ↦ (essLiminfOn Ω u z).toENNReal ^ (p - 1)) x := by
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hNpos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  set c_geo : ℝ := (1 / 2 : ℝ) ^ (p - 1) * (2 * Real.sqrt N) ^ (p - (N : ℝ))
  have hc_geo : 0 < c_geo := by positivity
  set C₀ : ℝ := c_geo⁻¹ * K₁ ^ (p - 1)
  refine ⟨C₀, by positivity, fun e k x hk hQU ↦ ?_⟩
  set Q := shiftedDyadicCube e k (shiftedDyadicIndex e k x)
  have hxQ : x ∈ Q := mem_shiftedDyadicCube_self e k x
  have hxU : x ∈ U_K := hQU hxQ
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  set a : ℝ := Real.sqrt N * (2 : ℝ) ^ k
  set b : ℝ := 2 * Real.sqrt N * (2 : ℝ) ^ k
  have ha_pos : 0 < a := mul_pos hNpos h2k_pos
  have hb_inf : b ≤ Metric.infDist x Ωᶜ / 3 :=
    (mul_le_mul_of_nonneg_left hk (by positivity)).trans (hinf x hxU)
  have hwolff_lower :
      ENNReal.ofReal (b - a) *
          ((Λ Q * ENNReal.ofReal (b ^ (p - (N : ℝ)))) ^ (1 / (p - 1)) / ENNReal.ofReal b) ≤
        TauCeti.truncatedWolffPotential Λ 1 p (N : ℝ) (Metric.infDist x Ωᶜ / 3) x := by
    calc ENNReal.ofReal (b - a) *
            ((Λ Q * ENNReal.ofReal (b ^ (p - (N : ℝ)))) ^ (1 / (p - 1)) / ENNReal.ofReal b)
        = ∫⁻ _ in Ioo a b,
            (Λ Q * ENNReal.ofReal (b ^ (p - (N : ℝ)))) ^ (1 / (p - 1)) / ENNReal.ofReal b := by
          rw [setLIntegral_const, Real.volume_Ioo, mul_comm]
      _ ≤ ∫⁻ t in Ioo a b, TauCeti.wolffIntegrand Λ 1 p (N : ℝ) x t :=
          setLIntegral_mono' measurableSet_Ioo fun t ht ↦ by
            have ht_pos : 0 < t := ha_pos.trans ht.1
            rw [TauCeti.wolffIntegrand_def, one_mul]
            refine ENNReal.div_le_div (ENNReal.rpow_le_rpow (mul_le_mul'
              (measure_mono ((shiftedDyadicCube_subset_ball hxQ).trans
                (Metric.ball_subset_ball ht.1.le)))
              (ENNReal.ofReal_le_ofReal
                (Real.rpow_le_rpow_of_nonpos ht_pos ht.2.le (sub_nonpos.mpr hpN.le))))
              (by positivity)) (ENNReal.ofReal_le_ofReal ht.2.le)
      _ ≤ TauCeti.truncatedWolffPotential Λ 1 p (N : ℝ) (Metric.infDist x Ωᶜ / 3) x := by
          rw [TauCeti.truncatedWolffPotential_def]
          exact lintegral_mono_set fun t ht ↦ ⟨ha_pos.trans ht.1, ht.2.le.trans hb_inf⟩
  have hwolff_u :
      TauCeti.truncatedWolffPotential Λ 1 p (N : ℝ) (Metric.infDist x Ωᶜ / 3) x ≤
        ENNReal.ofReal K₁ * (essLiminfOn Ω u x).toENNReal := by
    refine (TauCeti.truncatedWolffPotential_mono hΛν 1 hp1 (N : ℝ)
      (Metric.infDist x Ωᶜ / 3) x).trans ?_
    have h2 := coe_ennreal_le_iff_le_toENNReal (hwolff x (hUΩ hxU))
    calc TauCeti.truncatedWolffPotential (ν₀.restrict Ω) 1 p (N : ℝ) (Metric.infDist x Ωᶜ / 3) x
        = ENNReal.ofReal K₁ * (ENNReal.ofReal K₁⁻¹ *
            TauCeti.truncatedWolffPotential (ν₀.restrict Ω) 1 p (N : ℝ)
              (Metric.infDist x Ωᶜ / 3) x) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hK₁.le, mul_inv_cancel₀ hK₁.ne',
            ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal K₁ * (essLiminfOn Ω u x).toENNReal := mul_le_mul_right h2 _
  have hba_div : ENNReal.ofReal (b - a) * (1 / ENNReal.ofReal b) = ENNReal.ofReal (1 / 2) := by
    have hba : b - a = a := by dsimp only [a, b]; ring
    have hb2 : b = 2 * a := by dsimp only [a, b]; ring
    rw [hba, hb2, one_div, ENNReal.ofReal_mul zero_le_two, ENNReal.mul_inv (Or.inl (by norm_num))
      (Or.inl (by norm_num)), ← mul_assoc, mul_comm (ENNReal.ofReal a) (ENNReal.ofReal 2)⁻¹,
      mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr ha_pos).ne' ENNReal.ofReal_ne_top,
      mul_one, ← ENNReal.ofReal_inv_of_pos zero_lt_two, one_div]
  have hb_pow : ENNReal.ofReal (b ^ (p - (N : ℝ))) =
      ENNReal.ofReal ((2 * Real.sqrt N) ^ (p - (N : ℝ))) *
        ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) := by
    dsimp only [b]
    rw [Real.mul_rpow (by positivity) h2k_pos.le,
      ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
  have hcomb :
      ENNReal.ofReal (1 / 2) *
          (Λ Q * (ENNReal.ofReal ((2 * Real.sqrt N) ^ (p - (N : ℝ))) *
            ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))))) ^ (1 / (p - 1)) ≤
        ENNReal.ofReal K₁ * (essLiminfOn Ω u x).toENNReal := by
    have h0 := hwolff_lower.trans hwolff_u
    rw [div_eq_mul_inv, ← one_div] at h0
    calc ENNReal.ofReal (1 / 2) *
            (Λ Q * (ENNReal.ofReal ((2 * Real.sqrt N) ^ (p - (N : ℝ))) *
              ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))))) ^ (1 / (p - 1))
        = (ENNReal.ofReal (b - a) * (1 / ENNReal.ofReal b)) *
            (Λ Q * ENNReal.ofReal (b ^ (p - (N : ℝ)))) ^ (1 / (p - 1)) := by
          rw [hba_div, hb_pow]
      _ = ENNReal.ofReal (b - a) *
            ((Λ Q * ENNReal.ofReal (b ^ (p - (N : ℝ)))) ^ (1 / (p - 1)) *
              (1 / ENNReal.ofReal b)) := by ring
      _ ≤ ENNReal.ofReal K₁ * (essLiminfOn Ω u x).toENNReal := h0
  have hrpow := ENNReal.rpow_le_rpow hcomb hp_sub.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp_sub.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp_sub.ne',
    ENNReal.rpow_one, ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    ENNReal.mul_rpow_of_nonneg _ _ hp_sub.le, ENNReal.ofReal_rpow_of_nonneg hK₁.le hp_sub.le]
    at hrpow
  have hlhs_eq :
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (p - 1)) *
          (Λ Q * (ENNReal.ofReal ((2 * Real.sqrt N) ^ (p - (N : ℝ))) *
            ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))))) =
        ENNReal.ofReal c_geo *
          (ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) * Λ Q) := by
    have heq1 : ENNReal.ofReal ((1 / 2 : ℝ) ^ (p - 1)) *
        ENNReal.ofReal ((2 * Real.sqrt N) ^ (p - (N : ℝ))) = ENNReal.ofReal c_geo := by
      rw [← ENNReal.ofReal_mul (by positivity)]
    rw [← heq1]; ring
  rw [hlhs_eq] at hrpow
  rw [indicator_of_mem hxU]
  calc ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) * Λ Q
      = ENNReal.ofReal c_geo⁻¹ *
          (ENNReal.ofReal c_geo * (ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) * Λ Q)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_geo.le),
          inv_mul_cancel₀ hc_geo.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal c_geo⁻¹ *
          (ENNReal.ofReal (K₁ ^ (p - 1)) * (essLiminfOn Ω u x).toENNReal ^ (p - 1)) :=
        mul_le_mul_right hrpow _
    _ = ENNReal.ofReal C₀ * (essLiminfOn Ω u x).toENNReal ^ (p - 1) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_geo.le)]

end Helpers

/-! ### 2. $L^{s'}(\Lambda) \to L^{s'}(dx)$ Boundedness of Bessel Kernel Convolution -/

section ConvolutionLp

private lemma rpow_two_add_le {θ : ℝ} (hθ : 0 < θ) (a b : ℝ≥0∞) :
    (a + b) ^ θ ≤ ENNReal.ofReal ((2 : ℝ) ^ θ) * (a ^ θ + b ^ θ) := by
  have h1 : a ≤ (a ^ θ + b ^ θ) ^ (1 / θ) := by
    calc a = (a ^ θ) ^ (1 / θ) := by
          rw [← ENNReal.rpow_mul, one_div, mul_inv_cancel₀ hθ.ne', ENNReal.rpow_one]
      _ ≤ (a ^ θ + b ^ θ) ^ (1 / θ) := ENNReal.rpow_le_rpow le_self_add (by positivity)
  have h2 : b ≤ (a ^ θ + b ^ θ) ^ (1 / θ) := by
    calc b = (b ^ θ) ^ (1 / θ) := by
          rw [← ENNReal.rpow_mul, one_div, mul_inv_cancel₀ hθ.ne', ENNReal.rpow_one]
      _ ≤ (a ^ θ + b ^ θ) ^ (1 / θ) := ENNReal.rpow_le_rpow le_add_self (by positivity)
  calc (a + b) ^ θ ≤ (2 * (a ^ θ + b ^ θ) ^ (1 / θ)) ^ θ :=
        ENNReal.rpow_le_rpow (by simpa [two_mul] using add_le_add h1 h2) hθ.le
    _ = (2 : ℝ≥0∞) ^ θ * ((a ^ θ + b ^ θ) ^ (1 / θ)) ^ θ :=
        ENNReal.mul_rpow_of_nonneg _ _ hθ.le
    _ = ENNReal.ofReal ((2 : ℝ) ^ θ) * (a ^ θ + b ^ θ) := by
        rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hθ.ne', ENNReal.rpow_one,
          ← ENNReal.ofReal_rpow_of_pos zero_lt_two]; norm_num

private lemma rpow_finsetSum_le_local {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞)
    {θ : ℝ} (hθ : 0 < θ) :
    (∑ i ∈ s, f i) ^ θ ≤ (s.card : ℝ≥0∞) ^ θ * ∑ i ∈ s, f i ^ θ := by
  have h1 : ∀ i ∈ s, f i ≤ (∑ j ∈ s, f j ^ θ) ^ (1 / θ) := fun i hi ↦ by
    calc f i = (f i ^ θ) ^ (1 / θ) := by
          rw [← ENNReal.rpow_mul, one_div, mul_inv_cancel₀ hθ.ne', ENNReal.rpow_one]
      _ ≤ _ := ENNReal.rpow_le_rpow
            (Finset.single_le_sum (f := fun j ↦ f j ^ θ) (fun _ _ ↦ zero_le) hi) (by positivity)
  calc (∑ i ∈ s, f i) ^ θ ≤ (∑ _i ∈ s, (∑ j ∈ s, f j ^ θ) ^ (1 / θ)) ^ θ :=
        ENNReal.rpow_le_rpow (Finset.sum_le_sum h1) hθ.le
    _ = ((s.card : ℝ≥0∞) * (∑ j ∈ s, f j ^ θ) ^ (1 / θ)) ^ θ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (s.card : ℝ≥0∞) ^ θ * ∑ j ∈ s, f j ^ θ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hθ.le, ← ENNReal.rpow_mul, one_div,
          inv_mul_cancel₀ hθ.ne', ENNReal.rpow_one]

private lemma lintegral_lt_top_of_rpow_lt_top {α : Type*} [MeasurableSpace α]
    (Λ : Measure α) [IsFiniteMeasure Λ] {s' : ℝ} (hs' : 1 < s') {g : α → ℝ≥0∞}
    (hg : Measurable g) (htop : ∫⁻ y, g y ^ s' ∂Λ ≠ ⊤) :
    ∫⁻ y, g y ∂Λ < ⊤ := by
  have hs0 : 0 < s' := zero_lt_one.trans hs'
  have hs1 : 0 < s' - 1 := sub_pos.mpr hs'
  set s : ℝ := s' / (s' - 1)
  have hs_conj : s'.HolderConjugate s := by
    rw [Real.holderConjugate_iff]
    refine ⟨hs', ?_⟩
    dsimp only [s]; field_simp [hs0.ne', hs1.ne']; ring
  have hhold : ∫⁻ y, g y * (1 : ℝ≥0∞) ∂Λ ≤
      (∫⁻ y, g y ^ s' ∂Λ) ^ (1 / s') * (∫⁻ _y, (1 : ℝ≥0∞) ^ s ∂Λ) ^ (1 / s) :=
    ENNReal.lintegral_mul_le_Lp_mul_Lq Λ hs_conj hg.aemeasurable aemeasurable_const
  simp only [mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at hhold
  exact hhold.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) htop)
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) (measure_ne_top Λ _)))

private lemma lintegral_dyadicFracMax_withDensity_le {N : ℕ} {p s' r₀ C₀ : ℝ}
    (hs' : 1 < s') (hr₀ : 0 < r₀) (hC₀ : 0 < C₀)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hKm : MeasurableSet K)
    {Λ : Measure (EuclideanSpace ℝ (Fin N))} [IsFiniteMeasure Λ]
    {V : EuclideanSpace ℝ (Fin N) → ℝ≥0∞} (hVm : Measurable V)
    (hVΛ : volume.withDensity (fun x ↦ V x ^ s') ≤ Λ)
    (hcube : ∀ (e : Fin N → Fin 3) (k : ℤ) (x : EuclideanSpace ℝ (Fin N)),
      (2 : ℝ) ^ k ≤ r₀ → (shiftedDyadicCube e k (shiftedDyadicIndex e k x) ∩ K).Nonempty →
      ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
          Λ (shiftedDyadicCube e k (shiftedDyadicIndex e k x)) ≤
        ENNReal.ofReal C₀ * V x)
    (e : Fin N → Fin 3) {g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, dyadicFracMax e p r₀ (Λ.withDensity (K.indicator g)) x ^ s' ∂volume ≤
      ENNReal.ofReal (C₀ ^ s' * (s' / (s' - 1)) ^ s') *
        ∫⁻ y, K.indicator g y ^ s' ∂Λ := by
  have hs0 : 0 < s' := zero_lt_one.trans hs'
  obtain ⟨k₀, hk₀⟩ := exists_mem_Ico_zpow hr₀ one_lt_two
  have hk_iff : ∀ k : ℤ, (2 : ℝ) ^ k ≤ r₀ → k ≤ k₀ := fun k hk ↦
    Int.lt_add_one_iff.mp ((zpow_lt_zpow_iff_right₀ one_lt_two).mp (hk.trans_lt hk₀.2))
  set gK := K.indicator g
  have hgK : Measurable gK := hg.indicator hKm
  have hpt : ∀ x, dyadicFracMax e p r₀ (Λ.withDensity gK) x ≤
      ENNReal.ofReal C₀ * V x * dyadicMartingaleMax e k₀ Λ gK x := fun x ↦ by
    rw [dyadicFracMax_def]
    refine iSup₂_le fun k hk ↦ ?_
    set Q := shiftedDyadicCube e k (shiftedDyadicIndex e k x)
    rw [withDensity_apply _ (measurableSet_shiftedDyadicCube e k _)]
    by_cases hQK : (Q ∩ K).Nonempty
    · have hle_mart : ∫⁻ y in Q, gK y ∂Λ ≤ Λ Q * dyadicMartingaleMax e k₀ Λ gK x :=
        le_mul_dyadicMartingaleMax e (hk_iff k hk) Λ gK (measure_ne_top Λ Q)
          (mem_shiftedDyadicCube_self e k x)
      calc ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) * ∫⁻ y in Q, gK y ∂Λ
          ≤ ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
              (Λ Q * dyadicMartingaleMax e k₀ Λ gK x) := mul_le_mul_right hle_mart _
        _ = (ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) * Λ Q) *
              dyadicMartingaleMax e k₀ Λ gK x := by ring
        _ ≤ (ENNReal.ofReal C₀ * V x) * dyadicMartingaleMax e k₀ Λ gK x :=
            mul_le_mul_left (hcube e k x hk hQK) _
    · have hzero : ∫⁻ y in Q, gK y ∂Λ = 0 := by
        rw [setLIntegral_eq_zero_iff' (measurableSet_shiftedDyadicCube e k _) hgK.aemeasurable]
        exact ae_of_all _ fun y hy ↦ by simp [gK, indicator_of_notMem fun h ↦ hQK ⟨y, hy, h⟩]
      change ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) * ∫⁻ y in Q, gK y ∂Λ ≤ _
      rw [hzero, mul_zero]; exact zero_le
  have hrpow : ∀ x, dyadicFracMax e p r₀ (Λ.withDensity gK) x ^ s' ≤
      ENNReal.ofReal (C₀ ^ s') * (V x ^ s' * dyadicMartingaleMax e k₀ Λ gK x ^ s') := fun x ↦ by
    calc dyadicFracMax e p r₀ (Λ.withDensity gK) x ^ s'
        ≤ (ENNReal.ofReal C₀ * (V x * dyadicMartingaleMax e k₀ Λ gK x)) ^ s' :=
          ENNReal.rpow_le_rpow (by simpa only [mul_assoc] using hpt x) hs0.le
      _ = ENNReal.ofReal (C₀ ^ s') * (V x ^ s' * dyadicMartingaleMax e k₀ Λ gK x ^ s') := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ENNReal.mul_rpow_of_nonneg _ _ hs0.le,
            ENNReal.ofReal_rpow_of_pos hC₀]
  have hmart_meas : Measurable (fun x ↦ dyadicMartingaleMax e k₀ Λ gK x ^ s') :=
    (measurable_dyadicMartingaleMax e k₀ Λ gK).pow_const s'
  calc ∫⁻ x, dyadicFracMax e p r₀ (Λ.withDensity gK) x ^ s' ∂volume
      ≤ ∫⁻ x, ENNReal.ofReal (C₀ ^ s') * (V x ^ s' * dyadicMartingaleMax e k₀ Λ gK x ^ s')
          ∂volume := lintegral_mono hrpow
    _ = ENNReal.ofReal (C₀ ^ s') *
          ∫⁻ x, V x ^ s' * dyadicMartingaleMax e k₀ Λ gK x ^ s' ∂volume :=
        lintegral_const_mul _ ((hVm.pow_const s').mul hmart_meas)
    _ = ENNReal.ofReal (C₀ ^ s') *
          ∫⁻ x, dyadicMartingaleMax e k₀ Λ gK x ^ s' ∂(volume.withDensity fun x ↦ V x ^ s') := by
        simpa [Pi.mul_apply] using congrArg (ENNReal.ofReal (C₀ ^ s') * ·)
          (lintegral_withDensity_eq_lintegral_mul _ (hVm.pow_const s') hmart_meas).symm
    _ ≤ ENNReal.ofReal (C₀ ^ s') * ∫⁻ x, dyadicMartingaleMax e k₀ Λ gK x ^ s' ∂Λ :=
        mul_le_mul_right (lintegral_mono' hVΛ le_rfl) _
    _ ≤ ENNReal.ofReal (C₀ ^ s') *
          (ENNReal.ofReal ((s' / (s' - 1)) ^ s') * ∫⁻ y, gK y ^ s' ∂Λ) :=
        mul_le_mul_right (dyadicMartingaleMax_lp_le e k₀ Λ hs' hgK) _
    _ = ENNReal.ofReal (C₀ ^ s' * (s' / (s' - 1)) ^ s') * ∫⁻ y, gK y ^ s' ∂Λ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hC₀.le _)]

private lemma lintegral_rieszPotentialTrunc_withDensity_le {N : ℕ} [NeZero N] {p s' r₀ C₀ : ℝ}
    (hp0 : 0 < p) (hpN : p < (N : ℝ)) (hs' : 1 < s') (hr₀ : 0 < r₀) (hC₀ : 0 < C₀)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hKm : MeasurableSet K)
    {Λ : Measure (EuclideanSpace ℝ (Fin N))} [IsFiniteMeasure Λ]
    {V : EuclideanSpace ℝ (Fin N) → ℝ≥0∞} (hVm : Measurable V)
    (hVΛ : volume.withDensity (fun x ↦ V x ^ s') ≤ Λ)
    (hcube : ∀ (e : Fin N → Fin 3) (k : ℤ) (x : EuclideanSpace ℝ (Fin N)),
      (2 : ℝ) ^ k ≤ r₀ → (shiftedDyadicCube e k (shiftedDyadicIndex e k x) ∩ K).Nonempty →
      ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
          Λ (shiftedDyadicCube e k (shiftedDyadicIndex e k x)) ≤
        ENNReal.ofReal C₀ * V x) :
    ∃ C_near : ℝ, 0 < C_near ∧ ∀ {g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞}, Measurable g →
      ∫⁻ x, rieszPotentialTrunc p (r₀ / 6) (Λ.withDensity (K.indicator g)) x ^ s' ∂volume ≤
        ENNReal.ofReal C_near * ∫⁻ y, K.indicator g y ^ s' ∂Λ := by
  have hs0 : 0 < s' := zero_lt_one.trans hs'
  obtain ⟨C_mw, hC_mw, hmw⟩ := rieszPotentialTrunc_lp_le_fracMax (N := N) hp0 hpN hs'
  set C_dyad : ℝ := C₀ ^ s' * (s' / (s' - 1)) ^ s'
  set C_frac : ℝ := (6 ^ ((N : ℝ) - p)) ^ s' * ((3 : ℕ) ^ N : ℝ) ^ s' * ((3 : ℕ) ^ N : ℝ) * C_dyad
  set C_near : ℝ := C_mw * C_frac
  have hC_dyad : 0 < C_dyad := by positivity
  have hC_frac : 0 < C_frac := by positivity
  have hC_near : 0 < C_near := by positivity
  refine ⟨C_near, hC_near, fun {g} hg ↦ ?_⟩
  set gK := K.indicator g
  have hgK : Measurable gK := hg.indicator hKm
  by_cases htop : ∫⁻ y, gK y ^ s' ∂Λ = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_near).ne']; exact le_top
  have hgK_int_lt := lintegral_lt_top_of_rpow_lt_top Λ hs' hgK htop
  set Λg : Measure (EuclideanSpace ℝ (Fin N)) := Λ.withDensity gK
  have : IsFiniteMeasure Λg :=
    ⟨by simpa [Λg, withDensity_apply _ MeasurableSet.univ] using hgK_int_lt⟩
  have hriesz := hmw (by positivity : 0 < r₀ / 6) Λg
  have hfrac_pt : ∀ x, fracMaxTrunc p (r₀ / 6) Λg x ^ s' ≤
      ENNReal.ofReal ((6 ^ ((N : ℝ) - p)) ^ s' * ((3 : ℕ) ^ N : ℝ) ^ s') *
        ∑ e : Fin N → Fin 3, dyadicFracMax e p r₀ Λg x ^ s' := fun x ↦ by
    have h1 := ENNReal.rpow_le_rpow
      (fracMaxTrunc_le_sum_dyadicFracMax hpN.le (by linarith : 6 * (r₀ / 6) ≤ r₀) Λg x) hs0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le,
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (by norm_num) _)] at h1
    refine h1.trans ?_
    have h2 := rpow_finsetSum_le_local (Finset.univ : Finset (Fin N → Fin 3))
      (fun e ↦ dyadicFracMax e p r₀ Λg x) hs0
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h2
    calc ENNReal.ofReal ((6 ^ ((N : ℝ) - p)) ^ s') * (∑ e, dyadicFracMax e p r₀ Λg x) ^ s'
        ≤ ENNReal.ofReal ((6 ^ ((N : ℝ) - p)) ^ s') *
            (((3 ^ N : ℕ) : ℝ≥0∞) ^ s' * ∑ e, dyadicFracMax e p r₀ Λg x ^ s') :=
          mul_le_mul_right h2 _
      _ = ENNReal.ofReal ((6 ^ ((N : ℝ) - p)) ^ s' * ((3 : ℕ) ^ N : ℝ) ^ s') *
            ∑ e, dyadicFracMax e p r₀ Λg x ^ s' := by
          rw [← mul_assoc, ← ENNReal.ofReal_natCast (3 ^ N),
            ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hs0.le,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.rpow_nonneg (by norm_num) _) _)]
          simp [Nat.cast_pow, Nat.cast_ofNat]
  have hfrac_int : ∫⁻ x, fracMaxTrunc p (r₀ / 6) Λg x ^ s' ∂volume ≤
      ENNReal.ofReal C_frac * ∫⁻ y, gK y ^ s' ∂Λ := by
    calc ∫⁻ x, fracMaxTrunc p (r₀ / 6) Λg x ^ s' ∂volume
        ≤ ∫⁻ x, ENNReal.ofReal ((6 ^ ((N : ℝ) - p)) ^ s' * ((3 : ℕ) ^ N : ℝ) ^ s') *
            ∑ e : Fin N → Fin 3, dyadicFracMax e p r₀ Λg x ^ s' ∂volume :=
          lintegral_mono hfrac_pt
      _ = ENNReal.ofReal ((6 ^ ((N : ℝ) - p)) ^ s' * ((3 : ℕ) ^ N : ℝ) ^ s') *
            ∑ e : Fin N → Fin 3, ∫⁻ x, dyadicFracMax e p r₀ Λg x ^ s' ∂volume := by
          rw [lintegral_const_mul _ (Finset.measurable_sum _ fun e _ ↦
              (measurable_dyadicFracMax e p r₀ Λg).pow_const s'),
            lintegral_finsetSum _ fun e _ ↦ (measurable_dyadicFracMax e p r₀ Λg).pow_const s']
      _ ≤ ENNReal.ofReal ((6 ^ ((N : ℝ) - p)) ^ s' * ((3 : ℕ) ^ N : ℝ) ^ s') *
            ∑ _e : Fin N → Fin 3, ENNReal.ofReal C_dyad * ∫⁻ y, gK y ^ s' ∂Λ := by
          gcongr with e
          exact lintegral_dyadicFracMax_withDensity_le hs' hr₀ hC₀ hKm hVm hVΛ hcube e hg
      _ = ENNReal.ofReal C_frac * ∫⁻ y, gK y ^ s' ∂Λ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast (3 ^ N)]
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2; dsimp only [C_frac]; push_cast; ring
  calc ∫⁻ x, rieszPotentialTrunc p (r₀ / 6) Λg x ^ s' ∂volume
      ≤ ENNReal.ofReal C_mw * (ENNReal.ofReal C_frac * ∫⁻ y, gK y ^ s' ∂Λ) :=
        hriesz.trans (mul_le_mul_right hfrac_int _)
    _ = ENNReal.ofReal C_near * ∫⁻ y, gK y ^ s' ∂Λ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hC_mw.le]

private lemma lintegral_besselKernel_far_withDensity_le {N : ℕ} {p s' δ₀ : ℝ}
    (hp : 0 < p) (hs' : 1 < s') (hδ₀ : 0 < δ₀)
    (Λ : Measure (EuclideanSpace ℝ (Fin N))) [IsFiniteMeasure Λ] :
    ∃ C_far : ℝ, 0 ≤ C_far ∧ ∀ {g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞}, Measurable g →
      ∫⁻ x, (∫⁻ y, (if δ₀ ≤ ‖x - y‖ then ENNReal.ofReal (TauCeti.besselKernel p (x - y)) else 0) *
          g y ∂Λ) ^ s' ∂volume ≤
        ENNReal.ofReal C_far * ∫⁻ y, g y ^ s' ∂Λ := by
  have hs0 : 0 < s' := zero_lt_one.trans hs'
  have hs1 : 0 < s' - 1 := sub_pos.mpr hs'
  set sE : ℝ≥0∞ := ENNReal.ofReal s'
  have hsE1 : 1 ≤ sE := ENNReal.one_le_ofReal.mpr hs'.le
  have hsE_top : sE ≠ ⊤ := ENNReal.ofReal_ne_top
  let Gfar : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦
    if δ₀ ≤ ‖z‖ then TauCeti.besselKernel p z else 0
  have hG_lp : MemLp Gfar sE volume := memLp_besselKernel_compl_ball hp hδ₀ hsE1 hsE_top
  have hG_meas : Measurable Gfar :=
    (measurable_besselKernel_local p).ite
      (isClosed_le continuous_const continuous_norm).measurableSet measurable_const
  have hG_nn : ∀ z, 0 ≤ Gfar z := fun z ↦ by
    dsimp only [Gfar]; split_ifs
    · exact TauCeti.besselKernel_nonneg hp z
    · exact le_rfl
  have hG_enorm : ∀ z, ‖Gfar z‖ₑ =
      if δ₀ ≤ ‖z‖ then ENNReal.ofReal (TauCeti.besselKernel p z) else 0 := fun z ↦ by
    rw [Real.eNorm_eq_ofReal (hG_nn z)]
    dsimp only [Gfar]; split_ifs <;> simp
  have hG_int_lt : ∫⁻ z, ‖Gfar z‖ₑ ^ s' ∂volume < ⊤ := by
    have h1 := hG_lp.eLpNorm_ne_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hs0).ne' hsE_top
      hG_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hs0.le] at h1
    exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hs0)).mp (lt_top_iff_ne_top.mpr h1)
  set C_ext : ℝ := (∫⁻ z, ‖Gfar z‖ₑ ^ s' ∂volume).toReal
  have hC_ext_eq : ENNReal.ofReal C_ext = ∫⁻ z, ‖Gfar z‖ₑ ^ s' ∂volume :=
    ENNReal.ofReal_toReal hG_int_lt.ne
  set s : ℝ := s' / (s' - 1)
  have hs_conj : s'.HolderConjugate s := by
    rw [Real.holderConjugate_iff]; refine ⟨hs', ?_⟩
    dsimp only [s]; field_simp [hs0.ne', hs1.ne']; ring
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  set Λtot : ℝ := (Λ Set.univ).toReal
  have hΛtot_eq : ENNReal.ofReal Λtot = Λ Set.univ := ENNReal.ofReal_toReal (measure_ne_top Λ _)
  set C_far : ℝ := C_ext * Λtot ^ (s' / s)
  refine ⟨C_far, mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _),
    fun {g} hg ↦ ?_⟩
  simp_rw [← hG_enorm]
  by_cases hL0 : Λ Set.univ = 0
  · have hΛ0 : Λ = 0 := Measure.measure_univ_eq_zero.mp hL0
    simp [hΛ0, ENNReal.zero_rpow_of_pos hs0]
  by_cases hCe0 : C_ext = 0
  · have hG0 : ∀ᵐ z ∂volume, ‖Gfar z‖ₑ ^ s' = 0 :=
      (lintegral_eq_zero_iff (hG_meas.eNorm.pow_const s')).mp (by rw [← hC_ext_eq, hCe0]; simp)
    have hG0' : ∀ᵐ z ∂volume, ‖Gfar z‖ₑ = 0 :=
      hG0.mono fun z hz ↦ (ENNReal.rpow_eq_zero_iff.mp hz).elim (fun h ↦ h.1)
        fun h ↦ absurd hs0 h.2.not_gt
    have hG_int0 : ∫⁻ z, ‖Gfar z‖ₑ ∂volume = 0 := (lintegral_eq_zero_iff hG_meas.eNorm).mpr hG0'
    have hprod_meas : Measurable (Function.uncurry fun x y : EuclideanSpace ℝ (Fin N) ↦
        ‖Gfar (x - y)‖ₑ * g y) :=
      ((hG_meas.comp (measurable_fst.sub measurable_snd)).eNorm).mul (hg.comp measurable_snd)
    have hswap0 : ∫⁻ x, (∫⁻ y, ‖Gfar (x - y)‖ₑ * g y ∂Λ) ∂volume = 0 := by
      rw [lintegral_lintegral_swap hprod_meas.aemeasurable]
      have hinner0 : ∀ y, ∫⁻ x, ‖Gfar (x - y)‖ₑ * g y ∂volume = 0 := fun y ↦ by
        have hf : Measurable fun x ↦ ‖Gfar (x - y)‖ₑ :=
          hG_meas.eNorm.comp (measurable_sub_const y)
        rw [lintegral_mul_const (g y) hf,
          lintegral_sub_right_eq_self (fun z ↦ ‖Gfar z‖ₑ) y, hG_int0, zero_mul]
      simp [hinner0]
    have hconv_meas : Measurable fun x ↦ ∫⁻ y, ‖Gfar (x - y)‖ₑ * g y ∂Λ :=
      hprod_meas.lintegral_prod_right'
    have hrpow0 : ∫⁻ x, (∫⁻ y, ‖Gfar (x - y)‖ₑ * g y ∂Λ) ^ s' ∂volume = 0 :=
      (lintegral_eq_zero_iff (hconv_meas.pow_const s')).mpr
        (((lintegral_eq_zero_iff hconv_meas).mp hswap0).mono fun x hx ↦
          by simp [hx, ENNReal.zero_rpow_of_pos hs0])
    simp [hrpow0]
  have hC_ext_pos : 0 < C_ext := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hCe0)
  have hLtot_pos : 0 < Λtot := ENNReal.toReal_pos hL0 (measure_ne_top Λ _)
  have hC_far_pos : 0 < C_far := mul_pos hC_ext_pos (Real.rpow_pos_of_pos hLtot_pos _)
  by_cases htop : ∫⁻ y, g y ^ s' ∂Λ = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_far_pos).ne']; exact le_top
  have hg_int_lt := lintegral_lt_top_of_rpow_lt_top Λ hs' hg htop
  set ν : Measure (EuclideanSpace ℝ (Fin N)) := Λ.withDensity g
  have : IsFiniteMeasure ν := ⟨by simpa [ν, withDensity_apply _ MeasurableSet.univ] using hg_int_lt⟩
  have hG_prod_meas : Measurable (Function.uncurry fun x y : EuclideanSpace ℝ (Fin N) ↦
      ‖Gfar (x - y)‖ₑ ^ s') :=
    (hG_meas.comp (measurable_fst.sub measurable_snd)).eNorm.pow_const s'
  have hpt : ∀ x, (∫⁻ y, ‖Gfar (x - y)‖ₑ * g y ∂Λ) ^ s' ≤
      (ν Set.univ) ^ (s' / s) * ∫⁻ y, ‖Gfar (x - y)‖ₑ ^ s' ∂ν := fun x ↦ by
    have hGx_meas : Measurable fun y ↦ ‖Gfar (x - y)‖ₑ :=
      hG_meas.eNorm.comp (measurable_const.sub measurable_id)
    have hrew : ∫⁻ y, ‖Gfar (x - y)‖ₑ * g y ∂Λ = ∫⁻ y, ‖Gfar (x - y)‖ₑ * (1 : ℝ≥0∞) ∂ν := by
      simp_rw [mul_one]
      have h1 := lintegral_withDensity_eq_lintegral_mul Λ hg hGx_meas
      exact (lintegral_congr fun y ↦ mul_comm _ _).trans h1.symm
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hs_conj hGx_meas.aemeasurable
      (aemeasurable_const (b := (1 : ℝ≥0∞)))
    simp only [ENNReal.one_rpow, lintegral_const, one_mul] at hhold
    calc (∫⁻ y, ‖Gfar (x - y)‖ₑ * g y ∂Λ) ^ s'
        = (∫⁻ y, ‖Gfar (x - y)‖ₑ * (1 : ℝ≥0∞) ∂ν) ^ s' := by rw [hrew]
      _ ≤ ((∫⁻ y, ‖Gfar (x - y)‖ₑ ^ s' ∂ν) ^ (1 / s') * ν Set.univ ^ (1 / s)) ^ s' :=
          ENNReal.rpow_le_rpow hhold hs0.le
      _ = (∫⁻ y, ‖Gfar (x - y)‖ₑ ^ s' ∂ν) * ν Set.univ ^ (s' / s) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            one_div, one_div, inv_mul_cancel₀ hs0.ne', ENNReal.rpow_one, mul_comm s⁻¹,
            div_eq_mul_inv]
      _ = (ν Set.univ) ^ (s' / s) * ∫⁻ y, ‖Gfar (x - y)‖ₑ ^ s' ∂ν := mul_comm _ _
  have hν_pow : ν Set.univ ^ s' ≤ (Λ Set.univ) ^ (s' / s) * ∫⁻ y, g y ^ s' ∂Λ := by
    have hhold : ∫⁻ y, g y * (1 : ℝ≥0∞) ∂Λ ≤
        (∫⁻ y, g y ^ s' ∂Λ) ^ (1 / s') * (∫⁻ _y, (1 : ℝ≥0∞) ^ s ∂Λ) ^ (1 / s) :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq Λ hs_conj hg.aemeasurable aemeasurable_const
    simp only [mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at hhold
    have hνu : ν Set.univ = ∫⁻ y, g y ∂Λ := by simp [ν, withDensity_apply _ MeasurableSet.univ]
    rw [hνu]
    calc (∫⁻ y, g y ∂Λ) ^ s'
        ≤ ((∫⁻ y, g y ^ s' ∂Λ) ^ (1 / s') * Λ Set.univ ^ (1 / s)) ^ s' :=
          ENNReal.rpow_le_rpow hhold hs0.le
      _ = (∫⁻ y, g y ^ s' ∂Λ) * Λ Set.univ ^ (s' / s) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            one_div, one_div, inv_mul_cancel₀ hs0.ne', ENNReal.rpow_one, mul_comm s⁻¹,
            div_eq_mul_inv]
      _ = (Λ Set.univ) ^ (s' / s) * ∫⁻ y, g y ^ s' ∂Λ := mul_comm _ _
  have hs_id : s' / s + 1 = s' := by
    dsimp only [s]; field_simp [hs0.ne', hs1.ne']; ring
  calc ∫⁻ x, (∫⁻ y, ‖Gfar (x - y)‖ₑ * g y ∂Λ) ^ s' ∂volume
      ≤ ∫⁻ x, (ν Set.univ) ^ (s' / s) * ∫⁻ y, ‖Gfar (x - y)‖ₑ ^ s' ∂ν ∂volume :=
        lintegral_mono hpt
    _ = (ν Set.univ) ^ (s' / s) * ∫⁻ x, ∫⁻ y, ‖Gfar (x - y)‖ₑ ^ s' ∂ν ∂volume :=
        lintegral_const_mul _ hG_prod_meas.lintegral_prod_right'
    _ = (ν Set.univ) ^ (s' / s) * ∫⁻ y, ∫⁻ x, ‖Gfar (x - y)‖ₑ ^ s' ∂volume ∂ν := by
        rw [lintegral_lintegral_swap hG_prod_meas.aemeasurable]
    _ = (ν Set.univ) ^ (s' / s) * (ENNReal.ofReal C_ext * ν Set.univ) := by
        have htr : ∀ y, ∫⁻ x, ‖Gfar (x - y)‖ₑ ^ s' ∂volume = ENNReal.ofReal C_ext := fun y ↦ by
          rw [lintegral_sub_right_eq_self (fun z ↦ ‖Gfar z‖ₑ ^ s') y, ← hC_ext_eq]
        simp_rw [htr, lintegral_const]
    _ = ENNReal.ofReal C_ext * (ν Set.univ ^ (s' / s) * ν Set.univ) := by ring
    _ = ENNReal.ofReal C_ext * ν Set.univ ^ s' := by
        rcases eq_or_ne (ν Set.univ) 0 with hν0 | hν0
        · simp [hν0, ENNReal.zero_rpow_of_pos hs0]
        · have hpow : ν Set.univ ^ (s' / s) * ν Set.univ = ν Set.univ ^ s' := by
            conv_lhs => rhs; rw [← ENNReal.rpow_one (ν Set.univ)]
            rw [← ENNReal.rpow_add _ _ hν0 (measure_ne_top ν _), hs_id]
          rw [hpow]
    _ ≤ ENNReal.ofReal C_ext * ((Λ Set.univ) ^ (s' / s) * ∫⁻ y, g y ^ s' ∂Λ) :=
        mul_le_mul_right hν_pow _
    _ = ENNReal.ofReal C_far * ∫⁻ y, g y ^ s' ∂Λ := by
        rw [← hΛtot_eq, ENNReal.ofReal_rpow_of_pos hLtot_pos, ← mul_assoc,
          ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]

private lemma lintegral_besselKernel_conv_withDensity_le {N : ℕ} [NeZero N] {p s' r₀ C₀ : ℝ}
    (hp1 : 1 < p) (hpN : p < (N : ℝ)) (hs' : 1 < s') (hr₀ : 0 < r₀) (hC₀ : 0 < C₀)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hKm : MeasurableSet K)
    {Λ : Measure (EuclideanSpace ℝ (Fin N))} [IsFiniteMeasure Λ]
    {V : EuclideanSpace ℝ (Fin N) → ℝ≥0∞} (hVm : Measurable V)
    (hVΛ : volume.withDensity (fun x ↦ V x ^ s') ≤ Λ)
    (hcube : ∀ (e : Fin N → Fin 3) (k : ℤ) (x : EuclideanSpace ℝ (Fin N)),
      (2 : ℝ) ^ k ≤ r₀ → (shiftedDyadicCube e k (shiftedDyadicIndex e k x) ∩ K).Nonempty →
      ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
          Λ (shiftedDyadicCube e k (shiftedDyadicIndex e k x)) ≤
        ENNReal.ofReal C₀ * V x) :
    ∃ C_conv : ℝ, 0 < C_conv ∧ ∀ {g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞}, Measurable g →
      ∫⁻ x, (∫⁻ y, ENNReal.ofReal (TauCeti.besselKernel p (x - y)) * K.indicator g y ∂Λ) ^ s'
          ∂volume ≤
        ENNReal.ofReal C_conv * ∫⁻ y, K.indicator g y ^ s' ∂Λ := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hs0 : 0 < s' := zero_lt_one.trans hs'
  have hfinrank : p < (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) := by
    simpa [finrank_euclideanSpace_fin] using hpN
  obtain ⟨C_K, hC_K, hK_bd⟩ :=
    ofReal_besselKernel_le_enorm_rpow (E := EuclideanSpace ℝ (Fin N)) hp0 hfinrank
  obtain ⟨C_near, hC_near, hnear⟩ :=
    lintegral_rieszPotentialTrunc_withDensity_le hp0 hpN hs' hr₀ hC₀ hKm hVm hVΛ hcube
  obtain ⟨C_far, hC_far, hfar⟩ :=
    lintegral_besselKernel_far_withDensity_le hp0 hs' (by positivity : 0 < r₀ / 6) Λ
  set C_conv : ℝ := (2 : ℝ) ^ s' * (C_K ^ s' * C_near + C_far)
  refine ⟨C_conv, by positivity, fun {g} hg ↦ ?_⟩
  set gK := K.indicator g
  have hgK : Measurable gK := hg.indicator hKm
  let nearFn : EuclideanSpace ℝ (Fin N) → ℝ≥0∞ := fun x ↦
    ∫⁻ y, (if ‖x - y‖ < r₀ / 6 then ENNReal.ofReal (TauCeti.besselKernel p (x - y)) else 0) *
      gK y ∂Λ
  let farFn : EuclideanSpace ℝ (Fin N) → ℝ≥0∞ := fun x ↦
    ∫⁻ y, (if r₀ / 6 ≤ ‖x - y‖ then ENNReal.ofReal (TauCeti.besselKernel p (x - y)) else 0) *
      gK y ∂Λ
  have hG_meas : Measurable (TauCeti.besselKernel p : EuclideanSpace ℝ (Fin N) → ℝ) :=
    measurable_besselKernel_local p
  have hnear_meas : Measurable nearFn :=
    ((ENNReal.measurable_ofReal.comp (hG_meas.comp (measurable_fst.sub measurable_snd))).ite
      (measurableSet_lt (continuous_norm.measurable.comp (measurable_fst.sub measurable_snd))
        measurable_const) measurable_const |>.mul (hgK.comp measurable_snd)).lintegral_prod_right'
  have hfar_meas : Measurable farFn :=
    ((ENNReal.measurable_ofReal.comp (hG_meas.comp (measurable_fst.sub measurable_snd))).ite
      (measurableSet_le measurable_const
        (continuous_norm.measurable.comp (measurable_fst.sub measurable_snd)))
      measurable_const |>.mul (hgK.comp measurable_snd)).lintegral_prod_right'
  have hsplit : ∀ x,
      ∫⁻ y, ENNReal.ofReal (TauCeti.besselKernel p (x - y)) * gK y ∂Λ ≤ nearFn x + farFn x :=
    fun x ↦ by
      rw [← lintegral_add_left]
      · refine lintegral_mono fun y ↦ ?_
        by_cases h : ‖x - y‖ < r₀ / 6
        · simp [h, not_le.mpr h]
        · simp [h, not_lt.mp h]
      · exact ((ENNReal.measurable_ofReal.comp (hG_meas.comp
          (measurable_const.sub measurable_id))).ite
          (measurableSet_lt (continuous_norm.measurable.comp (measurable_const.sub measurable_id))
            measurable_const) measurable_const).mul hgK
  have hnear_pt : ∀ x, nearFn x ≤
      ENNReal.ofReal C_K * rieszPotentialTrunc p (r₀ / 6) (Λ.withDensity gK) x := fun x ↦ by
    dsimp only [nearFn]
    rw [rieszPotentialTrunc_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hrew : ∫⁻ y,
          (if ‖x - y‖ < r₀ / 6 then ENNReal.ofReal (TauCeti.besselKernel p (x - y)) else 0) *
            gK y ∂Λ =
        ∫⁻ y in Metric.ball x (r₀ / 6),
          ENNReal.ofReal (TauCeti.besselKernel p (x - y)) * gK y ∂Λ := by
      rw [← lintegral_indicator measurableSet_ball]
      refine lintegral_congr fun y ↦ ?_
      have hmem : y ∈ Metric.ball x (r₀ / 6) ↔ ‖x - y‖ < r₀ / 6 := by
        rw [Metric.mem_ball, dist_comm, dist_eq_norm]
      by_cases h : ‖x - y‖ < r₀ / 6
      · simp [h, hmem.mpr h]
      · simp [h, mt hmem.mp h]
    have hwd : ∫⁻ y in Metric.ball x (r₀ / 6), ENNReal.ofReal C_K * ‖x - y‖ₑ ^ (p - (N : ℝ))
          ∂(Λ.withDensity gK) =
        ∫⁻ y in Metric.ball x (r₀ / 6),
          gK y * (ENNReal.ofReal C_K * ‖x - y‖ₑ ^ (p - (N : ℝ))) ∂Λ :=
      setLIntegral_withDensity_eq_setLIntegral_mul Λ hgK
        (measurable_const.mul
          (((continuous_const.sub continuous_id).measurable.eNorm).pow_const _))
        measurableSet_ball
    rw [hrew, hwd]
    refine setLIntegral_mono' measurableSet_ball fun y _ ↦ ?_
    have hk := hK_bd (x - y)
    simp only [finrank_euclideanSpace_fin] at hk
    calc ENNReal.ofReal (TauCeti.besselKernel p (x - y)) * gK y
        ≤ (ENNReal.ofReal C_K * ‖x - y‖ₑ ^ (p - (N : ℝ))) * gK y := mul_le_mul_left hk _
      _ = gK y * (ENNReal.ofReal C_K * ‖x - y‖ₑ ^ (p - (N : ℝ))) := mul_comm _ _
  have hnear_int : ∫⁻ x, nearFn x ^ s' ∂volume ≤
      ENNReal.ofReal (C_K ^ s' * C_near) * ∫⁻ y, gK y ^ s' ∂Λ := by
    calc ∫⁻ x, nearFn x ^ s' ∂volume
        ≤ ∫⁻ x, (ENNReal.ofReal C_K * rieszPotentialTrunc p (r₀ / 6) (Λ.withDensity gK) x) ^ s'
            ∂volume := lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hnear_pt x) hs0.le
      _ = ENNReal.ofReal (C_K ^ s') *
            ∫⁻ x, rieszPotentialTrunc p (r₀ / 6) (Λ.withDensity gK) x ^ s' ∂volume := by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ENNReal.ofReal_rpow_of_pos hC_K]
          exact lintegral_const_mul _ ((measurable_rieszPotentialTrunc p (r₀ / 6) _).pow_const s')
      _ ≤ ENNReal.ofReal (C_K ^ s') * (ENNReal.ofReal C_near * ∫⁻ y, gK y ^ s' ∂Λ) :=
          mul_le_mul_right (hnear hg) _
      _ = ENNReal.ofReal (C_K ^ s' * C_near) * ∫⁻ y, gK y ^ s' ∂Λ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hC_K.le _)]
  calc ∫⁻ x, (∫⁻ y, ENNReal.ofReal (TauCeti.besselKernel p (x - y)) * gK y ∂Λ) ^ s' ∂volume
      ≤ ∫⁻ x, (nearFn x + farFn x) ^ s' ∂volume :=
        lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hsplit x) hs0.le
    _ ≤ ∫⁻ x, ENNReal.ofReal ((2 : ℝ) ^ s') * (nearFn x ^ s' + farFn x ^ s') ∂volume :=
        lintegral_mono fun x ↦ rpow_two_add_le hs0 _ _
    _ = ENNReal.ofReal ((2 : ℝ) ^ s') *
          (∫⁻ x, nearFn x ^ s' ∂volume + ∫⁻ x, farFn x ^ s' ∂volume) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left (hnear_meas.pow_const s')]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ s') *
          (ENNReal.ofReal (C_K ^ s' * C_near) * ∫⁻ y, gK y ^ s' ∂Λ +
            ENNReal.ofReal C_far * ∫⁻ y, gK y ^ s' ∂Λ) :=
        mul_le_mul_right (add_le_add hnear_int (hfar hgK)) _
    _ = ENNReal.ofReal C_conv * ∫⁻ y, gK y ^ s' ∂Λ := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) hC_far, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]

end ConvolutionLp

/-! ### 3. Duality Argument and Main Phuc–Verbitsky `(1) → (2)` Theorem -/

section MainTheorem

private lemma measure_inter_compact_le_besselCapacity {N : ℕ} {p s s' C_conv : ℝ}
    (hp1 : 1 < p) (hs : 1 < s) (hs_conj : s.HolderConjugate s') (hC_conv : 0 < C_conv)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hKm : MeasurableSet K)
    (Λ : Measure (EuclideanSpace ℝ (Fin N))) [IsFiniteMeasure Λ]
    (hconv : ∀ {g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞}, Measurable g →
      ∫⁻ x, (∫⁻ y, ENNReal.ofReal (TauCeti.besselKernel p (x - y)) * K.indicator g y ∂Λ) ^ s'
          ∂volume ≤
        ENNReal.ofReal C_conv * ∫⁻ y, K.indicator g y ^ s' ∂Λ)
    {E : Set (EuclideanSpace ℝ (Fin N))} (hE : IsCompact E) :
    Λ (E ∩ K) ≤ ENNReal.ofReal (C_conv ^ (s / s')) * besselCapacity p s E := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hs'0 : 0 < s' := hs_conj.symm.pos
  have hs_sub : 0 < s - 1 := sub_pos.mpr hs
  have hs_mul_s' : (s - 1) * s' = s := by
    have h1 := hs_conj.inv_add_inv_eq_one
    field_simp [hs0.ne', hs'0.ne'] at h1 ⊢
    linarith
  set C_cap : ℝ := C_conv ^ (s / s')
  have hC_cap : 0 < C_cap := Real.rpow_pos_of_pos hC_conv _
  set sE : ℝ≥0∞ := ENNReal.ofReal s
  have : Fact (1 ≤ sE) := ⟨ENNReal.one_le_ofReal.mpr hs.le⟩
  have hsE_pos : 0 < sE := ENNReal.ofReal_pos.mpr hs0
  have hsE_top : sE ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [besselCapacity_def]
  simp only [hs.le, ↓reduceDIte, sInf_image,
    ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hC_cap).ne' ENNReal.ofReal_ne_top, le_iInf_iff]
  intro φ hφE
  set φC := φ.postcompCLM Complex.ofRealCLM
  set h : 𝓢(EuclideanSpace ℝ (Fin N), ℂ) :=
    SchwartzMap.fourierMultiplierCLM ℂ
      (fun ξ : EuclideanSpace ℝ (Fin N) ↦ (((1 + ‖ξ‖ ^ 2) ^ (p / 2) : ℝ) : ℂ)) φC
  have hG_meas : Measurable (TauCeti.besselKernel p : EuclideanSpace ℝ (Fin N) → ℝ) :=
    measurable_besselKernel_local p
  let H : EuclideanSpace ℝ (Fin N) → ℝ≥0∞ := fun x ↦
    ∫⁻ y, ENNReal.ofReal (TauCeti.besselKernel p (x - y)) * ‖h y‖ₑ ∂volume
  have hH_prod_meas : Measurable (Function.uncurry fun x y : EuclideanSpace ℝ (Fin N) ↦
      ENNReal.ofReal (TauCeti.besselKernel p (x - y)) * ‖h y‖ₑ) :=
    (ENNReal.measurable_ofReal.comp (hG_meas.comp (measurable_fst.sub measurable_snd))).mul
      (h.continuous.measurable.eNorm.comp measurable_snd)
  have hH_ge : ∀ x ∈ E, 1 ≤ H x := fun x hx ↦ by
    have h1 : (1 : ℝ≥0∞) ≤ ‖(φ x : ℂ)‖ₑ := by
      rw [← ENNReal.ofReal_one, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal ((hφE x hx).trans (le_abs_self (φ x)))
    refine h1.trans ?_
    rw [schwartz_eq_convolution_besselKernel hp0 φ x]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
    rw [eNorm_mul, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (TauCeti.besselKernel_nonneg hp0 (x - y))]
  let H₀ : EuclideanSpace ℝ (Fin N) → ℝ≥0∞ := fun x ↦ min (H x) 1
  have hH₀_meas : Measurable H₀ := hH_prod_meas.lintegral_prod_right'.min measurable_const
  let g₀ : EuclideanSpace ℝ (Fin N) → ℝ≥0∞ := K.indicator (fun x ↦ H₀ x ^ (s - 1))
  have hg₀_meas : Measurable g₀ := (hH₀_meas.pow_const _).indicator hKm
  set I₀ : ℝ≥0∞ := ∫⁻ x in K, H₀ x ^ s ∂Λ
  have hI₀_lt_top : I₀ < ⊤ := by
    calc I₀ ≤ ∫⁻ _x in K, (1 : ℝ≥0∞) ∂Λ :=
          setLIntegral_mono' hKm fun x _ ↦
            by simpa using ENNReal.rpow_le_rpow (min_le_right (H x) 1) hs0.le
      _ = Λ K := by simp
      _ < ⊤ := measure_lt_top Λ K
  have hEK_le_I₀ : Λ (E ∩ K) ≤ I₀ := by
    calc Λ (E ∩ K) = ∫⁻ _x in E ∩ K, (1 : ℝ≥0∞) ∂Λ := by simp
      _ ≤ ∫⁻ x in E ∩ K, H₀ x ^ s ∂Λ :=
          setLIntegral_mono' (hE.measurableSet.inter hKm) fun x hx ↦ by
            simpa using ENNReal.rpow_le_rpow (le_min (hH_ge x hx.1) le_rfl) hs0.le
      _ ≤ I₀ := lintegral_mono_set inter_subset_right
  have hg₀_norm : ∫⁻ x, g₀ x ^ s' ∂Λ = I₀ := by
    have heq : (fun x ↦ g₀ x ^ s') = K.indicator (fun x ↦ H₀ x ^ s) := by
      ext x; by_cases hx : x ∈ K
      · simp [g₀, hx, ← ENNReal.rpow_mul, hs_mul_s']
      · simp [g₀, hx, ENNReal.zero_rpow_of_pos hs'0]
    rw [heq, lintegral_indicator hKm]
  have hg₀_ind : K.indicator g₀ = g₀ := by ext x; by_cases hx : x ∈ K <;> simp [g₀, hx]
  have hswap_meas : Measurable (Function.uncurry fun x y : EuclideanSpace ℝ (Fin N) ↦
      g₀ x * (ENNReal.ofReal (TauCeti.besselKernel p (x - y)) * ‖h y‖ₑ)) :=
    (hg₀_meas.comp measurable_fst).mul hH_prod_meas
  have hconv_meas : Measurable fun y : EuclideanSpace ℝ (Fin N) ↦
      ∫⁻ x, ENNReal.ofReal (TauCeti.besselKernel p (y - x)) * g₀ x ∂Λ :=
    ((ENNReal.measurable_ofReal.comp
      (hG_meas.comp (measurable_fst.sub measurable_snd))).mul
      (hg₀_meas.comp measurable_snd)).lintegral_prod_right'
  have hI₀_le_duality : I₀ ≤
      (∫⁻ y, ‖h y‖ₑ ^ s ∂volume) ^ (1 / s) * (ENNReal.ofReal C_conv * I₀) ^ (1 / s') := by
    calc I₀ ≤ ∫⁻ x in K, H₀ x ^ (s - 1) * H x ∂Λ := by
          refine setLIntegral_mono' hKm fun x _ ↦ ?_
          have hpow : H₀ x ^ s = H₀ x ^ (s - 1) * H₀ x := by
            conv_lhs => rw [show s = (s - 1) + 1 by ring]
            rw [ENNReal.rpow_add_of_nonneg _ _ hs_sub.le zero_le_one, ENNReal.rpow_one]
          rw [hpow]; exact mul_le_mul_right (min_le_left _ _) _
      _ = ∫⁻ x, g₀ x * H x ∂Λ := by
          rw [← lintegral_indicator hKm]
          refine lintegral_congr fun x ↦ ?_
          by_cases hx : x ∈ K <;> simp [g₀, hx]
      _ = ∫⁻ x, ∫⁻ y, g₀ x * (ENNReal.ofReal (TauCeti.besselKernel p (x - y)) * ‖h y‖ₑ) ∂volume
            ∂Λ := by
          refine lintegral_congr fun x ↦ ?_
          exact (lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
            (hG_meas.comp (measurable_const.sub measurable_id)) |>.mul
            h.continuous.measurable.eNorm)).symm
      _ = ∫⁻ y, ∫⁻ x, g₀ x * (ENNReal.ofReal (TauCeti.besselKernel p (x - y)) * ‖h y‖ₑ) ∂Λ
            ∂volume := lintegral_lintegral_swap hswap_meas.aemeasurable
      _ = ∫⁻ y, ‖h y‖ₑ * ∫⁻ x, ENNReal.ofReal (TauCeti.besselKernel p (y - x)) * g₀ x ∂Λ
            ∂volume := by
          refine lintegral_congr fun y ↦ ?_
          have hcon : ∫⁻ x, g₀ x * (ENNReal.ofReal (TauCeti.besselKernel p (x - y)) * ‖h y‖ₑ) ∂Λ =
              ∫⁻ x, ‖h y‖ₑ * (ENNReal.ofReal (TauCeti.besselKernel p (y - x)) * g₀ x) ∂Λ := by
            refine lintegral_congr fun x ↦ ?_
            have hneg : TauCeti.besselKernel p (x - y) = TauCeti.besselKernel p (y - x) := by
              rw [← TauCeti.besselKernel_neg, neg_sub]
            rw [hneg]; ring
          rw [hcon, lintegral_const_mul' _ _ eNorm_ne_top]
      _ ≤ (∫⁻ y, ‖h y‖ₑ ^ s ∂volume) ^ (1 / s) *
            (∫⁻ y, (∫⁻ x, ENNReal.ofReal (TauCeti.besselKernel p (y - x)) * g₀ x ∂Λ) ^ s'
              ∂volume) ^ (1 / s') :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq volume hs_conj
            h.continuous.measurable.eNorm.aemeasurable hconv_meas.aemeasurable
      _ ≤ (∫⁻ y, ‖h y‖ₑ ^ s ∂volume) ^ (1 / s) * (ENNReal.ofReal C_conv * I₀) ^ (1 / s') := by
          gcongr
          have hc := hconv hg₀_meas
          rwa [hg₀_ind, hg₀_norm] at hc
  have hI₀_le_norm : I₀ ≤ ENNReal.ofReal C_cap * ∫⁻ y, ‖h y‖ₑ ^ s ∂volume := by
    rcases eq_or_ne I₀ 0 with h0 | h0
    · simp [h0]
    have hIs'_pos : 0 < I₀ ^ (1 / s') := ENNReal.rpow_pos (pos_iff_ne_zero.mpr h0) hI₀_lt_top.ne
    have hIs'_top : I₀ ^ (1 / s') ≠ ⊤ :=
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hI₀_lt_top.ne).ne
    have hI_split : I₀ ^ (1 / s) * I₀ ^ (1 / s') = I₀ := by
      rw [← ENNReal.rpow_add _ _ h0 hI₀_lt_top.ne, one_div, one_div,
        hs_conj.inv_add_inv_eq_one, ENNReal.rpow_one]
    have hself : I₀ ≤ ((∫⁻ y, ‖h y‖ₑ ^ s ∂volume) ^ (1 / s) * ENNReal.ofReal C_conv ^ (1 / s')) *
        I₀ ^ (1 / s') := by
      refine hI₀_le_duality.trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]; ring
    have hdiv : I₀ ^ (1 / s) ≤
        (∫⁻ y, ‖h y‖ₑ ^ s ∂volume) ^ (1 / s) * ENNReal.ofReal C_conv ^ (1 / s') := by
      calc I₀ ^ (1 / s) = (I₀ ^ (1 / s) * I₀ ^ (1 / s')) * (I₀ ^ (1 / s'))⁻¹ := by
            rw [mul_assoc, ENNReal.mul_inv_cancel hIs'_pos.ne' hIs'_top, mul_one]
        _ = I₀ * (I₀ ^ (1 / s'))⁻¹ := by rw [hI_split]
        _ ≤ (((∫⁻ y, ‖h y‖ₑ ^ s ∂volume) ^ (1 / s) * ENNReal.ofReal C_conv ^ (1 / s')) *
              I₀ ^ (1 / s')) * (I₀ ^ (1 / s'))⁻¹ := mul_le_mul_left hself _
        _ = (∫⁻ y, ‖h y‖ₑ ^ s ∂volume) ^ (1 / s) * ENNReal.ofReal C_conv ^ (1 / s') := by
            rw [mul_assoc, ENNReal.mul_inv_cancel hIs'_pos.ne' hIs'_top, mul_one]
    calc I₀ = (I₀ ^ (1 / s)) ^ s := by
          rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hs0.ne', ENNReal.rpow_one]
      _ ≤ ((∫⁻ y, ‖h y‖ₑ ^ s ∂volume) ^ (1 / s) * ENNReal.ofReal C_conv ^ (1 / s')) ^ s :=
          ENNReal.rpow_le_rpow hdiv hs0.le
      _ = (∫⁻ y, ‖h y‖ₑ ^ s ∂volume) * ENNReal.ofReal C_conv ^ (s / s') := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            one_div, one_div, inv_mul_cancel₀ hs0.ne', ENNReal.rpow_one,
            mul_comm (s'⁻¹), div_eq_mul_inv]
      _ = ENNReal.ofReal C_cap * ∫⁻ y, ‖h y‖ₑ ^ s ∂volume := by
          rw [← ENNReal.ofReal_rpow_of_pos hC_conv, mul_comm]
  have hnorm_eq : ∫⁻ y, ‖h y‖ₑ ^ s ∂volume =
      ‖SchwartzMap.toBesselPotentialSpaceCLM p sE φC‖ₑ ^ s := by
    rw [← eLpNorm_fourierMultiplier_eq_toBesselPotentialSpaceCLM (s := p) (q := sE) φ,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hsE_pos.ne' hsE_top
        h.continuous.aestronglyMeasurable,
      ENNReal.toReal_ofReal hs0.le, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hs0.ne',
      ENNReal.rpow_one]
  exact hEK_le_I₀.trans (hI₀_le_norm.trans_eq (by rw [hnorm_eq]))

/-- **Phuc–Verbitsky `(1) → (2)` in the supercritical regime `1 < p < N`**: if a finite Borel
measure `μ` supported in a compact subset `K ⊆ Ω` of a bounded open set `Ω ⊆ ℝ^N` admits a
power-source renormalized `p`-Laplace solution (`HasPowerSourceRenormalizedSol p q Ω μ`) with
`q > p - 1`, then `μ` satisfies the Bessel capacity domination condition
`SatisfiesBesselCapacityCond p q Ω μ`. -/
theorem satisfiesBesselCapacityCond_of_hasPowerSourceRenormalizedSol_supercritical
    {N : ℕ} [NeZero N] {p q : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    {K : Set (EuclideanSpace ℝ (Fin N))}
    (hp1 : 1 < p) (hpN : p < (N : ℝ)) (hq : p - 1 < q)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hμΩ : μ Ω < ⊤)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hsupp : μ (Ω \ K) = 0)
    (hsol : HasPowerSourceRenormalizedSol p q Ω μ) :
    SatisfiesBesselCapacityCond p q Ω μ := by
  by_cases hKne : K.Nonempty
  · rcases hasPowerSourceRenormalizedSol_iff.mp hsol with ⟨ε, u, hε, huq, hu_fin, hrel⟩
    set ν₀ : Measure (EuclideanSpace ℝ (Fin N)) :=
      (volume.withDensity fun x ↦ ENNReal.ofReal ((u x).toReal ^ q)).restrict Ω +
        ENNReal.ofReal ε • μ.restrict Ω
    have hν₀Ω : ν₀ Ω < ⊤ := by
      have huq_int : ∫⁻ x in Ω, ENNReal.ofReal ((u x).toReal ^ q) ∂volume < ⊤ := by
        have hle : ∫⁻ x in Ω, ENNReal.ofReal ((u x).toReal ^ q) ∂volume ≤
            ∫⁻ x in Ω, ‖(u x).toReal ^ q‖ₑ ∂volume :=
          setLIntegral_mono' hΩ.measurableSet fun x _ ↦
            by rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
        exact hle.trans_lt huq.2
      rw [add_apply, Measure.restrict_apply hΩ.measurableSet, inter_self,
        withDensity_apply _ hΩ.measurableSet, smul_apply, smul_eq_mul,
        Measure.restrict_apply hΩ.measurableSet, inter_self]
      exact ENNReal.add_lt_top.mpr ⟨huq_int, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμΩ⟩
    obtain ⟨hΩc, dK, hdK, hdK_le⟩ := exists_dist_collar hΩ hΩb hK hKne hKΩ
    have hNpos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
    set r₀ : ℝ := dK / (36 * Real.sqrt N)
    have hr₀ : 0 < r₀ := by positivity
    set U_K : Set (EuclideanSpace ℝ (Fin N)) := ⋃ y ∈ K, Metric.ball y (dK / 4)
    have hU_open : IsOpen U_K := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
    have hUΩ : U_K ⊆ Ω := fun x hx ↦ by
      rcases mem_iUnion₂.mp hx with ⟨y, hyK, hyx⟩
      by_contra hxΩ
      linarith [hdK_le y hyK x hxΩ, dist_comm x y ▸ Metric.mem_ball.mp hyx]
    have hinf_U : ∀ x ∈ U_K, 2 * Real.sqrt N * r₀ ≤ Metric.infDist x Ωᶜ / 3 := fun x hx ↦ by
      rcases mem_iUnion₂.mp hx with ⟨y, hyK, hyx⟩
      have h34 : (3 / 4 : ℝ) * dK ≤ Metric.infDist x Ωᶜ := by
        refine (Metric.le_infDist hΩc).mpr fun z hz ↦ ?_
        have h1 := hdK_le y hyK z hz
        have h2 := dist_triangle y x z
        have h3 : dist y x < dK / 4 := dist_comm x y ▸ Metric.mem_ball.mp hyx
        linarith
      have hr0_eq : 2 * Real.sqrt N * r₀ = dK / 18 := by
        dsimp only [r₀]; field_simp [hNpos.ne']; ring
      linarith
    have hQK_sub_U : ∀ (e : Fin N → Fin 3) (k : ℤ) (x : EuclideanSpace ℝ (Fin N)),
        (2 : ℝ) ^ k ≤ r₀ → (shiftedDyadicCube e k (shiftedDyadicIndex e k x) ∩ K).Nonempty →
        shiftedDyadicCube e k (shiftedDyadicIndex e k x) ⊆ U_K := by
      rintro e k x hk ⟨y, hyQ, hyK⟩ z hzQ
      refine mem_iUnion₂.mpr ⟨y, hyK, Metric.mem_ball.mpr ?_⟩
      have hdist := Metric.mem_closedBall.mp (shiftedDyadicCube_subset_closedBall hyQ hzQ)
      have hmul : Real.sqrt N * (2 : ℝ) ^ k ≤ Real.sqrt N * r₀ :=
        mul_le_mul_of_nonneg_left hk hNpos.le
      have hr_eq : Real.sqrt N * r₀ = dK / 36 := by
        dsimp only [r₀]; field_simp [hNpos.ne']
      linarith
    set Λ : Measure (EuclideanSpace ℝ (Fin N)) :=
      (volume.withDensity fun x ↦ ENNReal.ofReal ((u x).toReal ^ q)).restrict U_K +
        ENNReal.ofReal ε • μ.restrict K
    have hΛν : Λ ≤ ν₀.restrict Ω := Measure.le_iff.mpr fun A hAm ↦ by
      have hν_eq : (ν₀.restrict Ω) A = ν₀ A := by
        rw [Measure.restrict_apply hAm]
        dsimp only [ν₀]
        rw [add_apply, add_apply, Measure.restrict_apply (hAm.inter hΩ.measurableSet),
          Measure.restrict_apply hAm, inter_assoc, inter_self, smul_apply, smul_apply,
          smul_eq_mul, smul_eq_mul, Measure.restrict_apply (hAm.inter hΩ.measurableSet),
          Measure.restrict_apply hAm, inter_assoc, inter_self]
      rw [hν_eq]
      dsimp only [Λ, ν₀]
      rw [add_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
      exact add_le_add (Measure.restrict_mono hUΩ le_rfl A)
        (mul_le_mul_right (Measure.restrict_mono hKΩ le_rfl A) _)
    have hΛ_fin : IsFiniteMeasure Λ :=
      ⟨(hΛν Set.univ).trans_lt (by simpa [Measure.restrict_apply_univ] using hν₀Ω)⟩
    obtain ⟨K₁, hK₁, hbil⟩ := kilpelainenMaly_phucVerbitsky_wolffEstimate_proved (N := N) hp1 hpN.le
    obtain ⟨hu_ae, hwolff⟩ := hbil Ω hΩ hΩb ν₀ hν₀Ω u hrel
    obtain ⟨C₀, hC₀, hcube_U⟩ := cube_measure_le_of_wolffLower hp1 hpN hK₁ hUΩ hΛν hinf_U
      fun x hx ↦ (hwolff x hx).1
    have hcube : ∀ (e : Fin N → Fin 3) (k : ℤ) (x : EuclideanSpace ℝ (Fin N)),
        (2 : ℝ) ^ k ≤ r₀ → (shiftedDyadicCube e k (shiftedDyadicIndex e k x) ∩ K).Nonempty →
        ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
            Λ (shiftedDyadicCube e k (shiftedDyadicIndex e k x)) ≤
          ENNReal.ofReal C₀ *
            U_K.indicator (fun z ↦ (essLiminfOn Ω u z).toENNReal ^ (p - 1)) x :=
      fun e k x hk hQK ↦ hcube_U e k x hk (hQK_sub_U e k x hk hQK)
    set s : ℝ := q / (q - p + 1)
    set s' : ℝ := q / (p - 1)
    have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
    have hq_pos : 0 < q := hp_sub.trans hq
    have hqp1 : 0 < q - p + 1 := by linarith
    have hs : 1 < s := (one_lt_div hqp1).mpr (by linarith)
    have hs' : 1 < s' := (one_lt_div hp_sub).mpr hq
    have hs_conj : s.HolderConjugate s' := by
      rw [Real.holderConjugate_iff]; refine ⟨hs, ?_⟩
      dsimp only [s, s']; field_simp [hq_pos.ne', hqp1.ne', hp_sub.ne']; ring
    let V : EuclideanSpace ℝ (Fin N) → ℝ≥0∞ :=
      U_K.indicator fun z ↦ (essLiminfOn Ω u z).toENNReal ^ (p - 1)
    have hVm : Measurable V :=
      ((measurable_ereal_toENNReal.comp (measurable_essLiminfOn Ω u)).pow_const _).indicator
        hU_open.measurableSet
    have hVΛ : volume.withDensity (fun x ↦ V x ^ s') ≤ Λ := by
      have hae_U : ∀ᵐ x ∂(volume.restrict U_K),
          (essLiminfOn Ω u x).toENNReal ^ ((p - 1) * s') = ENNReal.ofReal ((u x).toReal ^ q) := by
        have hres : volume.restrict U_K ≤ volume.restrict Ω := Measure.restrict_mono hUΩ le_rfl
        filter_upwards [ae_mono hres hu_ae, ae_mono hres hu_fin] with x hx_eq hx_fin
        have hx_nn : 0 ≤ (u x).toReal := EReal.toReal_nonneg hx_fin.1
        have hu_coe : u x = ((u x).toReal : EReal) :=
          (EReal.coe_toReal hx_fin.2.ne (lt_of_lt_of_le EReal.bot_lt_zero hx_fin.1).ne').symm
        have hmul : (p - 1) * s' = q := by dsimp only [s']; field_simp [hp_sub.ne']
        rw [← hx_eq, hmul]
        conv_lhs => rw [hu_coe, EReal.real_coe_toENNReal]
        rw [ENNReal.ofReal_rpow_of_nonneg hx_nn hq_pos.le]
      refine Measure.le_iff.mpr fun A hAm ↦ ?_
      rw [withDensity_apply _ hAm]
      have hV_eq : (fun x ↦ V x ^ s') =
          U_K.indicator (fun x ↦ (essLiminfOn Ω u x).toENNReal ^ ((p - 1) * s')) := by
        ext x; by_cases hx : x ∈ U_K
        · simp [V, hx, ← ENNReal.rpow_mul]
        · simp [V, hx, ENNReal.zero_rpow_of_pos (zero_lt_one.trans hs')]
      rw [hV_eq, setLIntegral_indicator hU_open.measurableSet, inter_comm]
      have hae_AU : ∀ᵐ x ∂(volume.restrict (A ∩ U_K)),
          (essLiminfOn Ω u x).toENNReal ^ ((p - 1) * s') = ENNReal.ofReal ((u x).toReal ^ q) :=
        ae_mono (Measure.restrict_mono inter_subset_right le_rfl) hae_U
      rw [lintegral_congr_ae hae_AU]
      calc ∫⁻ x in A ∩ U_K, ENNReal.ofReal ((u x).toReal ^ q) ∂volume
          = ((volume.withDensity fun x ↦ ENNReal.ofReal ((u x).toReal ^ q)).restrict U_K) A := by
            rw [Measure.restrict_apply hAm, withDensity_apply _ (hAm.inter hU_open.measurableSet)]
        _ ≤ Λ A := Measure.le_add_right le_rfl A
    obtain ⟨C_conv, hC_conv, hconv⟩ := lintegral_besselKernel_conv_withDensity_le
      hp1 hpN hs' hr₀ hC₀ hK.measurableSet hVm hVΛ hcube
    refine satisfiesBesselCapacityCond_iff.mpr ⟨ε⁻¹ * C_conv ^ (s / s'), by positivity,
      fun E hE hEΩ ↦ ?_⟩
    have hμ_inter : μ E ≤ μ (E ∩ K) := by
      calc μ E ≤ μ (E ∩ K ∪ E \ K) := measure_mono fun x hx ↦ by
            by_cases hxK : x ∈ K
            · exact Or.inl ⟨hx, hxK⟩
            · exact Or.inr ⟨hx, hxK⟩
        _ ≤ μ (E ∩ K) + μ (E \ K) := measure_union_le _ _
        _ ≤ μ (E ∩ K) + μ (Ω \ K) :=
            add_le_add le_rfl (measure_mono (sdiff_subset_sdiff_left hEΩ))
        _ = μ (E ∩ K) := by rw [hsupp, add_zero]
    have hεμ_le_Λ : ENNReal.ofReal ε * μ (E ∩ K) ≤ Λ (E ∩ K) := by
      have h1 : (ENNReal.ofReal ε • μ.restrict K) (E ∩ K) ≤ Λ (E ∩ K) :=
        Measure.le_add_left le_rfl (E ∩ K)
      rwa [smul_apply, smul_eq_mul,
        Measure.restrict_apply (hE.measurableSet.inter hK.measurableSet),
        inter_assoc, inter_self] at h1
    have hΛ_cap := measure_inter_compact_le_besselCapacity hp1 hs hs_conj hC_conv hK.measurableSet Λ
      hconv hE
    calc μ E ≤ μ (E ∩ K) := hμ_inter
      _ = ENNReal.ofReal ε⁻¹ * (ENNReal.ofReal ε * μ (E ∩ K)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hε.le), inv_mul_cancel₀ hε.ne',
            ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal ε⁻¹ * Λ (E ∩ K) := mul_le_mul_right hεμ_le_Λ _
      _ ≤ ENNReal.ofReal ε⁻¹ * (ENNReal.ofReal (C_conv ^ (s / s')) * besselCapacity p s E) :=
          mul_le_mul_right hΛ_cap _
      _ = ENNReal.ofReal (ε⁻¹ * C_conv ^ (s / s')) * besselCapacity p s E := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hε.le)]
  · rw [not_nonempty_iff_eq_empty] at hKne
    subst hKne
    rw [sdiff_empty] at hsupp
    refine satisfiesBesselCapacityCond_iff.mpr ⟨0, le_rfl, fun E _ hEΩ ↦ ?_⟩
    simp [measure_mono_null hEΩ hsupp]

/-- Active non-vacuity witness on `EuclideanSpace ℝ (Fin 3)` (`p = 2 < 3`, `q = 3 > 1`): for
`Ω = Metric.ball 0 1`, `K = Metric.closedBall 0 (1 / 2) ⊆ Ω`, and `μ = volume.restrict K`,
we have `0 < μ Ω < ⊤`, `HasPowerSourceRenormalizedSol 2 3 Ω μ`, and (via
`satisfiesBesselCapacityCond_of_hasPowerSourceRenormalizedSol_supercritical`)
`SatisfiesBesselCapacityCond 2 3 Ω μ`. -/
theorem satisfiesBesselCapacityCond_of_hasPowerSourceRenormalizedSol_witness_fin3 :
    let E3 := EuclideanSpace ℝ (Fin 3)
    let Ω : Set E3 := Metric.ball 0 1
    let K : Set E3 := Metric.closedBall 0 (1 / 2)
    let μ : Measure E3 := volume.restrict K
    0 < μ Ω ∧ μ Ω < ⊤ ∧
      HasPowerSourceRenormalizedSol 2 3 Ω μ ∧
      SatisfiesBesselCapacityCond 2 3 Ω μ := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let Ω : Set E3 := Metric.ball 0 1
  let K : Set E3 := Metric.closedBall 0 (1 / 2)
  let μ : Measure E3 := volume.restrict K
  have hK_sub : K ⊆ Ω := Metric.closedBall_subset_ball (by norm_num)
  have hK_comp : IsCompact K := isCompact_closedBall 0 (1 / 2)
  have hμ_pos : 0 < μ Ω := by
    rw [Measure.restrict_apply measurableSet_ball, inter_eq_right.mpr hK_sub]
    exact (Metric.measure_ball_pos volume (0 : E3) (by norm_num : (0 : ℝ) < 1 / 2)).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  have hμ_lt : μ Ω < ⊤ :=
    (Measure.restrict_apply_le K Ω).trans_lt Metric.isBounded_ball.measure_lt_top
  have hsupp : μ (Ω \ K) = 0 := by
    rw [Measure.restrict_apply (measurableSet_ball.diff hK_comp.measurableSet),
      Set.sdiff_inter_self, measure_empty]
  let K₁ : ℝ := kilpelainenMalyWolffConstPure (N := 3) one_lt_two (by norm_num)
  have hK₁ : 0 < K₁ := kilpelainenMalyWolffConstPure_pos one_lt_two (by norm_num)
  let v₁ : ℝ := (volume (Metric.ball (0 : E3) 1)).toReal
  have hv₁_nn : 0 ≤ v₁ := ENNReal.toReal_nonneg
  let C_W : ℝ := v₁ / 2 * (2 * Metric.diam Ω) ^ 2
  have hC_W_nn : 0 ≤ C_W := by positivity
  let M₀ : ℝ := K₁ * C_W + 1
  have hM₀_ge : 1 ≤ M₀ := by dsimp only [M₀]; linarith [mul_nonneg hK₁.le hC_W_nn]
  have hM₀_pos : 0 < M₀ := by linarith
  let c : ℝ := (2 * M₀)⁻¹
  have hc_pos : 0 < c := by positivity
  have hc_le_one : c ≤ 1 := by
    dsimp only [c]
    rw [inv_le_one₀ (by linarith)]
    linarith
  let ε : ℝ := c / (2 * M₀)
  have hε : 0 < ε := by positivity
  let Φ : ℝ → ℝ := fun t ↦ min (max t 0) c ^ (3 : ℝ)
  have hΦ_cont : Continuous Φ :=
    ((continuous_id.max continuous_const).min continuous_const).rpow_const fun _ ↦
      Or.inr (by norm_num)
  have hΦ_nn : ∀ t, 0 ≤ t → 0 ≤ Φ t := fun t _ ↦
    Real.rpow_nonneg (le_min (le_max_of_le_left (by positivity)) hc_pos.le) 3
  have hΦ_mono : MonotoneOn Φ (Ici 0) := fun a _ b _ hab ↦
    Real.rpow_le_rpow (le_min (le_max_right _ _) hc_pos.le)
      (min_le_min (max_le_max_right 0 hab) le_rfl) (by norm_num)
  have hΦc_eq : Φ c = c ^ (3 : ℝ) := by
    dsimp only [Φ]
    rw [max_eq_left hc_pos.le, min_self]
  have hεμ_lt : (ENNReal.ofReal ε • μ) Ω < ⊤ := by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ_lt
  have hB_step : ∀ x ∈ Ω,
      ENNReal.ofReal K₁ * TauCeti.truncatedWolffPotential
        (((volume.withDensity fun _y ↦ ENNReal.ofReal (c ^ (3 : ℝ))).restrict Ω +
          ENNReal.ofReal ε • μ).restrict Ω) 1 2 ((3 : ℕ) : ℝ) (2 * Metric.diam Ω) x ≤
        ENNReal.ofReal c := fun x _ ↦ by
    let ν_bar : Measure E3 :=
      ((volume.withDensity fun _y ↦ ENNReal.ofReal (c ^ (3 : ℝ))).restrict Ω +
        ENNReal.ofReal ε • μ).restrict Ω
    have hdiam_pos : 0 < 2 * Metric.diam Ω := by
      let e₀ : E3 := EuclideanSpace.single 0 1
      have he₀_norm : ‖e₀‖ = 1 := by
        dsimp only [e₀]
        rw [PiLp.norm_single, norm_one]
      have h1 : (1 / 2 : ℝ) • e₀ ∈ Ω := by
        simp [Ω, Metric.mem_ball, dist_zero_right, norm_smul, he₀_norm]; norm_num
      have h0 : (0 : E3) ∈ Ω := Metric.mem_ball_self one_pos
      have hle := Metric.dist_le_diam_of_mem Metric.isBounded_ball h1 h0
      have hdist : dist ((1 / 2 : ℝ) • e₀) 0 = 1 / 2 := by
        simp [dist_zero_right, norm_smul, he₀_norm]
      linarith
    have hc3_nn : 0 ≤ c ^ (3 : ℝ) := Real.rpow_nonneg hc_pos.le 3
    have hν_le : ν_bar ≤ ENNReal.ofReal (c ^ (3 : ℝ) + ε) • volume :=
      Measure.le_iff.mpr fun S _ ↦ by
        dsimp only [ν_bar]
        refine (Measure.restrict_apply_le Ω S).trans ?_
        rw [add_apply, smul_apply, smul_eq_mul, smul_apply, smul_eq_mul,
          ENNReal.ofReal_add hc3_nn hε.le, add_mul]
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left (Measure.restrict_apply_le K S) zero_le)
        refine (Measure.restrict_apply_le Ω S).trans ?_
        rw [withDensity_const, smul_apply, smul_eq_mul]
    have hball : ∀ r ∈ Ioc (0 : ℝ) (2 * Metric.diam Ω),
        ν_bar (Metric.ball x r) ≤ ENNReal.ofReal ((c ^ (3 : ℝ) + ε) * v₁ * r ^ (3 : ℝ)) :=
      fun r ⟨hr0, _⟩ ↦ by
        refine (Measure.le_iff.mp hν_le (Metric.ball x r) measurableSet_ball).trans_eq ?_
        have hfin : volume (Metric.ball (0 : E3) 1) < ⊤ := measure_ball_lt_top
        have hd : Module.finrank ℝ E3 = 3 := by simp [E3]
        rw [smul_apply, smul_eq_mul, Measure.addHaar_ball volume x hr0.le, hd,
          ← ENNReal.ofReal_toReal hfin.ne,
          show r ^ (3 : ℝ) = r ^ (3 : ℕ) from Real.rpow_natCast r 3,
          ← ENNReal.ofReal_mul (pow_nonneg hr0.le 3),
          ← ENNReal.ofReal_mul (add_nonneg hc3_nn hε.le)]
        congr 1; ring
    have hW_le := TauCeti.truncatedWolffPotential_le_of_measure_ball_le (p := 2) (α := 1)
      (s := (3 : ℕ)) one_lt_two hdiam_pos (by norm_num : (3 : ℝ) - 1 * 2 < 3)
      (by positivity) hball
    have hW_le2 : TauCeti.truncatedWolffPotential ν_bar 1 2 ((3 : ℕ) : ℝ) (2 * Metric.diam Ω) x ≤
        ENNReal.ofReal ((c ^ (3 : ℝ) + ε) * C_W) := by
      refine hW_le.trans (ENNReal.ofReal_le_ofReal ?_)
      have hexp :
          ((c ^ (3 : ℝ) + ε) * v₁) ^ (1 / ((2 : ℝ) - 1)) *
              (((2 : ℝ) - 1) / ((3 : ℝ) - ((3 : ℝ) - 1 * 2))) *
              (2 * Metric.diam Ω) ^ (((3 : ℝ) - ((3 : ℝ) - 1 * 2)) / ((2 : ℝ) - 1)) =
            (c ^ (3 : ℝ) + ε) * C_W := by
        dsimp only [C_W]
        norm_num
        ring
      exact hexp.le
    refine (mul_le_mul_of_nonneg_left hW_le2 zero_le).trans ?_
    rw [← ENNReal.ofReal_mul hK₁.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hc3_real : c ^ (3 : ℝ) = c * c * c := by
      rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      ring
    have h1 : M₀ * c ^ (3 : ℝ) ≤ c / 2 := by
      rw [hc3_real]
      have hmul : M₀ * (c * c * c) ≤ M₀ * (c * (2 * M₀)⁻¹) := by
        have : c * c * c ≤ c * (2 * M₀)⁻¹ := by
          dsimp only [c]
          nlinarith [hc_pos, hc_le_one]
        exact mul_le_mul_of_nonneg_left this hM₀_pos.le
      refine hmul.trans_eq ?_
      field_simp [hM₀_pos.ne']
    have h2 : M₀ * ε = c / 2 := by
      dsimp only [ε]
      field_simp [hM₀_pos.ne']
    calc K₁ * ((c ^ (3 : ℝ) + ε) * C_W) = (K₁ * C_W) * (c ^ (3 : ℝ) + ε) := by ring
      _ ≤ M₀ * (c ^ (3 : ℝ) + ε) := by
          refine mul_le_mul_of_nonneg_right ?_ (add_nonneg hc3_nn hε.le)
          dsimp only [M₀]; linarith
      _ = M₀ * c ^ (3 : ℝ) + M₀ * ε := mul_add _ _ _
      _ ≤ c / 2 + c / 2 := add_le_add h1 h2.le
      _ = c := by ring
  obtain ⟨u, hu_sol, hu_nn, _, hu_ub⟩ := exists_pointwise_barrier_nonlinear_sol
    (N := 3) (p := 2) one_lt_two (by norm_num) Metric.isOpen_ball Metric.isBounded_ball hεμ_lt
    hΦ_cont hΦ_nn hΦ_mono (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)
    (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne)
    (Eventually.of_forall fun _ ↦ by rw [ENNReal.toReal_ofReal hc_pos.le, hΦc_eq])
    hB_step
  have hu_fin : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ u x ∧ u x < ⊤ :=
    ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦
      ⟨hu_nn x hx, (hu_ub x hx).trans_lt (by
        rw [EReal.coe_ennreal_ofReal, max_eq_left hc_pos.le]
        exact EReal.coe_lt_top c)⟩
  have hu_toReal_bd : ∀ x ∈ Ω, 0 ≤ (u x).toReal ∧ (u x).toReal ≤ c := fun x hx ↦ by
    refine ⟨EReal.toReal_nonneg (hu_nn x hx), ?_⟩
    have hub := hu_ub x hx
    rw [EReal.coe_ennreal_ofReal, max_eq_left hc_pos.le] at hub
    exact (EReal.toReal_le_toReal hub (lt_of_lt_of_le EReal.bot_lt_zero (hu_nn x hx)).ne'
      (EReal.coe_ne_top c)).trans_eq rfl
  have huq_int : IntegrableOn (fun x ↦ (u x).toReal ^ (3 : ℝ)) Ω volume := by
    rcases isRenormalizedPLaplaceSol_iff.mp hu_sol with ⟨_, _, _, _, _, hss⟩
    have hm : Measurable u := hss.1
    refine Integrable.mono' (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne
      (C := c ^ (3 : ℝ))) ((hm.ereal_toReal.pow_const _).aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦ ?_
    obtain ⟨h0, hle⟩ := hu_toReal_bd x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg h0 3)]
    exact Real.rpow_le_rpow h0 hle (by norm_num)
  have hμ_rest : μ.restrict Ω = μ := by
    dsimp only [μ]
    rw [Measure.restrict_restrict measurableSet_ball, inter_eq_right.mpr hK_sub]
  have hη_eq :
      ((volume.withDensity fun x ↦ ENNReal.ofReal (Φ (u x).toReal)).restrict Ω +
        ENNReal.ofReal ε • μ).restrict Ω =
      ((volume.withDensity fun x ↦ ENNReal.ofReal ((u x).toReal ^ (3 : ℝ))).restrict Ω +
        ENNReal.ofReal ε • μ.restrict Ω).restrict Ω := by
    rw [hμ_rest, Measure.restrict_add, Measure.restrict_add]
    congr 1
    rw [Measure.restrict_restrict measurableSet_ball,
      Measure.restrict_restrict measurableSet_ball, inter_self,
      restrict_withDensity measurableSet_ball, restrict_withDensity measurableSet_ball]
    refine withDensity_congr_ae ?_
    refine ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦ ?_
    obtain ⟨h0, hle⟩ := hu_toReal_bd x hx
    simp only [Φ, max_eq_left h0, min_eq_left hle]
  have hu_sol' : IsRenormalizedPLaplaceSol 2 Ω
      ((volume.withDensity fun x ↦ ENNReal.ofReal ((u x).toReal ^ (3 : ℝ))).restrict Ω +
        ENNReal.ofReal ε • μ.restrict Ω) u :=
    (isRenormalizedPLaplaceSol_congr_restrict hη_eq).mp hu_sol
  have hsol : HasPowerSourceRenormalizedSol 2 3 Ω μ :=
    hasPowerSourceRenormalizedSol_iff.mpr ⟨ε, u, hε, huq_int, hu_fin, hu_sol'⟩
  exact ⟨hμ_pos, hμ_lt, hsol,
    satisfiesBesselCapacityCond_of_hasPowerSourceRenormalizedSol_supercritical (K := K)
      one_lt_two (by norm_num) (by norm_num) Metric.isOpen_ball Metric.isBounded_ball hμ_lt
      hK_comp hK_sub hsupp hsol⟩

end MainTheorem

end TauCeti.PDE
