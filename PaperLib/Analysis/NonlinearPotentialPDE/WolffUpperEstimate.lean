/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.EssentialLiminf
public import PaperLib.Analysis.NonlinearPotentialPDE.WolffLowerEstimate
public import PaperLib.Analysis.NonlinearPotentialPDE.WolffUpperCaccioppoli

/-!
# Pointwise Upper Wolff Potential Estimate and Bilateral Kilpeläinen–Malý Theorem

This module proves the pointwise upper Wolff potential estimate
(`TauCeti.PDE.exists_wolffUpper_const`) by iterating `exists_km_step_const` from the
Boccardo–Gallouët base bound `exists_boccardoGallouet_const` and comparing the dyadic Wolff sum
against `TauCeti.truncatedWolffPotential` over pairwise disjoint intervals
`Ioc r_j ((3 / 2) * r_j) ⊆ Ioc 0 (2 * Metric.diam Ω)`. It then combines essential lower
semicontinuous representation with the lower and upper Wolff bounds to prove
`TauCeti.PDE.kilpelainenMaly_phucVerbitsky_wolffEstimate_proved`.

## Main declarations

* `TauCeti.PDE.exists_wolffUpper_const`: pointwise upper Wolff potential estimate
  `essLiminfOn Ω u x₀ ≤ K_up * W_{1, p, N}^{μ|_Ω, 2 diam Ω}(x₀)` for clean nonnegative renormalized
  `p`-Laplace solutions on bounded open sets `Ω`.
* `TauCeti.PDE.kilpelainenMaly_phucVerbitsky_wolffEstimate_proved`: complete proof in Lean with
  standard axioms of the
  bilateral Kilpeläinen–Malý / Phuc–Verbitsky pointwise Wolff potential estimate for renormalized
  `p`-Laplace solutions (`1 < p ≤ N`).
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

open PaperLib.Analysis.NonlinearPotentialPDE

/-! ### 1. Pointwise Upper Wolff Potential Estimate -/

section WolffUpper

variable {N : ℕ}

private theorem sum_half_pow_le_two (m : ℕ) :
    ∑ j ∈ Finset.range m, ((1 / 2 : ℝ) ^ j) ≤ 2 := by
  have h : ∀ k : ℕ, ∑ j ∈ Finset.range k, ((1 / 2 : ℝ) ^ j) = 2 - 2 * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h m]
  linarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) m]

/-- **Pointwise upper Wolff potential estimate**: for `N ≥ 1` and `1 < p ≤ N`, there exists
`K_up > 0` depending only on `N` and `p` such that for every bounded open `Ω`, Borel measure `μ`
with `μ Ω < ⊤`, clean nonnegative renormalized `p`-Laplace solution `u`, and every `x₀ ∈ Ω`,
`essLiminfOn Ω u x₀ ≤ K_up * W_{1, p, N}^{μ|_Ω, 2 diam Ω}(x₀)`. -/
theorem exists_wolffUpper_const [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    ∃ K_up : ℝ, 0 < K_up ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin N))}, IsOpen Ω → Bornology.IsBounded Ω →
        ∀ {μ μ₀ μs : Measure (EuclideanSpace ℝ (Fin N))}, μ Ω < ⊤ →
          ∀ {u : EuclideanSpace ℝ (Fin N) → EReal}
            {gradU : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
            {gradTrunc : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
            {lamPos : ℝ → Measure (EuclideanSpace ℝ (Fin N))},
            CleanRenormalizedSol p Ω μ μ₀ μs u gradU gradTrunc lamPos →
            ∀ {x₀ : EuclideanSpace ℝ (Fin N)}, x₀ ∈ Ω →
              essLiminfOn Ω u x₀ ≤
                ((ENNReal.ofReal K_up *
                  TauCeti.truncatedWolffPotential (μ.restrict Ω) 1 p (N : ℝ)
                    (2 * Metric.diam Ω) x₀ : ℝ≥0∞) : EReal) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  set δ : ℝ := kmDelta N p
  have hδ : 0 < δ := kmDelta_pos hp1 hpN
  set rem : ℝ := p - 1 - δ
  have hrem : 0 < rem := sub_one_sub_kmDelta_pos hp1 hpN
  set s : ℝ := kmExpS N p
  have hs : 0 < s := kmExpS_pos hp1 hpN
  have hp1_lt_s : p - 1 < s := sub_one_lt_kmExpS hp1 hpN
  set σ₁ : ℝ := (p - 1) / rem
  have hσ₁_gt1 : 1 < σ₁ := by dsimp only [σ₁, rem]; rw [one_lt_div hrem]; linarith
  have hσ₁_sub : 0 < σ₁ - 1 := sub_pos.mpr hσ₁_gt1
  obtain ⟨C_KM, hCKM, hstep⟩ := exists_km_step_const (N := N) hp1 hpN
  obtain ⟨C_BG, hCBG, hBG⟩ := exists_boccardoGallouet_const (N := N) hp1 hpN
  -- Contraction multiplier `M ≥ 1` so `(2 C_KM)^{1/rem} M^{1 - σ₁} ≤ 1/2`.
  set M : ℝ := max 1 ((2 * (2 * C_KM) ^ (1 / rem)) ^ (1 / (σ₁ - 1)))
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge1
  have hcontr_const : (2 * C_KM) ^ (1 / rem) * M ^ (1 - σ₁) ≤ 1 / 2 := by
    have hM_ge2 : (2 * (2 * C_KM) ^ (1 / rem)) ^ (1 / (σ₁ - 1)) ≤ M := le_max_right _ _
    have hpow : M ^ (1 - σ₁) ≤ ((2 * (2 * C_KM) ^ (1 / rem)) ^ (1 / (σ₁ - 1))) ^ (1 - σ₁) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hM_ge2 (by linarith)
    have hsimp : ((2 * (2 * C_KM) ^ (1 / rem)) ^ (1 / (σ₁ - 1))) ^ (1 - σ₁) =
        (2 * (2 * C_KM) ^ (1 / rem))⁻¹ := by
      rw [← Real.rpow_mul (by positivity),
        show 1 / (σ₁ - 1) * (1 - σ₁) = -1 by field_simp [hσ₁_sub.ne']; ring,
        Real.rpow_neg_one]
    rw [hsimp] at hpow
    calc (2 * C_KM) ^ (1 / rem) * M ^ (1 - σ₁)
        ≤ (2 * C_KM) ^ (1 / rem) * (2 * (2 * C_KM) ^ (1 / rem))⁻¹ :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 1 / 2 := by field_simp [(Real.rpow_pos_of_pos (by positivity) (1 / rem)).ne']
  -- Disjoint-interval Wolff comparison constant.
  have hlog32 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  set C_W : ℝ := (Real.log (3 / 2))⁻¹ * (3 / 2 : ℝ) ^ (((N : ℝ) - p) / (p - 1))
  have hCW : 0 < C_W := by positivity
  set K_up : ℝ := (2 * M + 1) * (C_BG + 1) * C_W
  have hKup : 0 < K_up := by positivity
  refine ⟨K_up, hKup, fun {Ω} hΩ hΩb {μ μ₀ μs} hμΩ {u gradU gradTrunc lamPos} hsol {x₀} hx₀ ↦ ?_⟩
  -- Short-circuit if the truncated Wolff potential is `⊤`.
  set W_tot : ℝ≥0∞ :=
    TauCeti.truncatedWolffPotential (μ.restrict Ω) 1 p (N : ℝ) (2 * Metric.diam Ω) x₀
  by_cases hW_top : W_tot = ⊤
  · rw [hW_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hKup).ne']
    exact le_top
  -- Since `Ω` is open, bounded, nonempty (`x₀ ∈ Ω`), and `N ≥ 1`, `0 < Metric.diam Ω`.
  have hdiam_pos : 0 < Metric.diam Ω := by
    obtain ⟨ρ, hρ, hBρ⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
    let e0 : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, NeZero.pos N⟩ 1
    have he0 : ‖e0‖ = 1 := by simp [e0]
    let y : EuclideanSpace ℝ (Fin N) := x₀ + (ρ / 2) • e0
    have hdist : dist y x₀ = ρ / 2 := by
      rw [dist_eq_norm]
      have : y - x₀ = (ρ / 2) • e0 := by simp [y]
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he0, mul_one]
    have hyΩ : y ∈ Ω := hBρ (Metric.mem_ball.mpr (by rw [hdist]; linarith))
    have hle : dist y x₀ ≤ Metric.diam Ω := Metric.dist_le_diam_of_mem hΩb hyΩ hx₀
    linarith
  set r₀ : ℝ := (4 / 3) * Metric.diam Ω
  have hr₀ : 0 < r₀ := by positivity
  have hΩB₀ : Ω ⊆ Metric.ball x₀ r₀ := fun y hy ↦ Metric.mem_ball.mpr (by
    have hle : dist y x₀ ≤ Metric.diam Ω := Metric.dist_le_diam_of_mem hΩb hy hx₀
    dsimp only [r₀]; linarith)
  -- Dyadic radii `r_j = r₀ / 2^j` and Wolff summands `W_j`.
  let rseq : ℕ → ℝ := fun j ↦ r₀ / (2 : ℝ) ^ j
  have hrseq_pos : ∀ j : ℕ, 0 < rseq j := fun j ↦ div_pos hr₀ (pow_pos two_pos j)
  let Wseq : ℕ → ℝ≥0∞ := fun j ↦
    ((μ.restrict Ω) (Metric.ball x₀ (rseq j)) *
      ENNReal.ofReal (rseq j ^ (p - (N : ℝ)))) ^ (1 / (p - 1))
  have hWseq_ne_top : ∀ j : ℕ, Wseq j ≠ ⊤ := fun j ↦ by
    refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
    have hμ_le : (μ.restrict Ω) (Metric.ball x₀ (rseq j)) ≤ μ Ω := by
      calc (μ.restrict Ω) (Metric.ball x₀ (rseq j))
          ≤ (μ.restrict Ω) univ := measure_mono (subset_univ _)
        _ = μ Ω := Measure.restrict_apply_univ _
    exact ENNReal.mul_ne_top (lt_of_le_of_lt hμ_le hμΩ).ne ENNReal.ofReal_ne_top
  -- Disjoint-interval comparison: `∑' j, Wseq j ≤ C_W * W_tot`.
  have htsum_W_le : (∑' j : ℕ, Wseq j) ≤ ENNReal.ofReal C_W * W_tot := by
    let Iseq : ℕ → Set ℝ := fun j ↦ Ioc (rseq j) ((3 / 2) * rseq j)
    have hI_meas : ∀ j : ℕ, MeasurableSet (Iseq j) := fun _ ↦ measurableSet_Ioc
    have hI_disj : Pairwise (Disjoint on Iseq) := by
      intro i j hij
      wlog hlt : i < j generalizing i j
      · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
      refine Set.disjoint_left.mpr fun t hti htj ↦ ?_
      have h1 : rseq j ≤ rseq i / 2 := by
        dsimp only [rseq]
        have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j :=
          pow_le_pow_right₀ one_le_two hlt
        rw [div_div, ← pow_succ]
        exact div_le_div_of_nonneg_left hr₀.le (pow_pos two_pos _) hpow
      have h2 : (3 / 2) * rseq j < rseq i := by linarith [hrseq_pos i]
      linarith [hti.1, htj.2]
    have hI_sub : ∀ j : ℕ, Iseq j ⊆ Ioc 0 (2 * Metric.diam Ω) := fun j t ht ↦ by
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ one_le_two
      have hrj_le : rseq j ≤ r₀ := div_le_self hr₀.le hpow
      refine ⟨(hrseq_pos j).trans ht.1, ht.2.trans ?_⟩
      dsimp only [r₀] at hrj_le; linarith
    have hterm_j : ∀ j : ℕ,
        ENNReal.ofReal (Real.log (3 / 2) * (3 / 2 : ℝ) ^ ((p - (N : ℝ)) / (p - 1))) * Wseq j ≤
          ∫⁻ t in Iseq j, TauCeti.wolffIntegrand (μ.restrict Ω) 1 p (N : ℝ) x₀ t ∂volume :=
      fun j ↦ by
        have hpw : ∀ t ∈ Iseq j,
            ENNReal.ofReal ((3 / 2 : ℝ) ^ ((p - (N : ℝ)) / (p - 1))) * Wseq j *
              (ENNReal.ofReal t)⁻¹ ≤
            TauCeti.wolffIntegrand (μ.restrict Ω) 1 p (N : ℝ) x₀ t := fun t ht ↦ by
          have ht0 : 0 < t := (hrseq_pos j).trans ht.1
          rw [TauCeti.wolffIntegrand_def, one_mul, ENNReal.div_eq_inv_mul,
            mul_comm (ENNReal.ofReal t)⁻¹]
          refine mul_le_mul' ?_ le_rfl
          have hμ_mono : (μ.restrict Ω) (Metric.ball x₀ (rseq j)) ≤
              (μ.restrict Ω) (Metric.ball x₀ t) :=
            measure_mono (Metric.ball_subset_ball ht.1.le)
          have ht_pow : (3 / 2 : ℝ) ^ (p - (N : ℝ)) * rseq j ^ (p - (N : ℝ)) ≤
              t ^ (p - (N : ℝ)) := by
            rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2) (hrseq_pos j).le]
            exact Real.rpow_le_rpow_of_nonpos ht0 ht.2 (by linarith)
          have hmul_le : ENNReal.ofReal ((3 / 2 : ℝ) ^ (p - (N : ℝ))) *
              ((μ.restrict Ω) (Metric.ball x₀ (rseq j)) *
                ENNReal.ofReal (rseq j ^ (p - (N : ℝ)))) ≤
              (μ.restrict Ω) (Metric.ball x₀ t) * ENNReal.ofReal (t ^ (p - (N : ℝ))) := by
            calc _ = (μ.restrict Ω) (Metric.ball x₀ (rseq j)) *
                      ENNReal.ofReal ((3 / 2 : ℝ) ^ (p - (N : ℝ)) * rseq j ^ (p - (N : ℝ))) := by
                    rw [ENNReal.ofReal_mul (by positivity)]; ring
              _ ≤ (μ.restrict Ω) (Metric.ball x₀ t) * ENNReal.ofReal (t ^ (p - (N : ℝ))) :=
                    mul_le_mul' hμ_mono (ENNReal.ofReal_le_ofReal ht_pow)
          have hrp := ENNReal.rpow_le_rpow hmul_le (one_div_nonneg.mpr hp_sub.le)
          rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_sub.le),
            ENNReal.ofReal_rpow_of_pos (by positivity),
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2), mul_one_div] at hrp
          exact hrp
        have hint_log : ∫⁻ t in Iseq j, (ENNReal.ofReal t)⁻¹ ∂volume =
            ENNReal.ofReal (Real.log (3 / 2)) := by
          dsimp only [Iseq]
          rw [setLIntegral_Ioc_inv_eq_log (hrseq_pos j) (by linarith [hrseq_pos j]),
            mul_div_cancel_right₀ _ (hrseq_pos j).ne']
        calc ENNReal.ofReal (Real.log (3 / 2) * (3 / 2 : ℝ) ^ ((p - (N : ℝ)) / (p - 1))) * Wseq j
            = (ENNReal.ofReal ((3 / 2 : ℝ) ^ ((p - (N : ℝ)) / (p - 1))) * Wseq j) *
                ∫⁻ t in Iseq j, (ENNReal.ofReal t)⁻¹ ∂volume := by
              rw [hint_log, ENNReal.ofReal_mul hlog32.le]; ring
          _ = ∫⁻ t in Iseq j, (ENNReal.ofReal ((3 / 2 : ℝ) ^ ((p - (N : ℝ)) / (p - 1))) *
                Wseq j) * (ENNReal.ofReal t)⁻¹ ∂volume :=
              (lintegral_const_mul' _ _
                (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hWseq_ne_top j))).symm
          _ ≤ ∫⁻ t in Iseq j, TauCeti.wolffIntegrand (μ.restrict Ω) 1 p (N : ℝ) x₀ t ∂volume :=
              setLIntegral_mono' (hI_meas j) hpw
    have hsum_le :
        ENNReal.ofReal (Real.log (3 / 2) * (3 / 2 : ℝ) ^ ((p - (N : ℝ)) / (p - 1))) *
          (∑' j : ℕ, Wseq j) ≤ W_tot := by
      calc _ = ∑' j : ℕ,
                ENNReal.ofReal (Real.log (3 / 2) * (3 / 2 : ℝ) ^ ((p - (N : ℝ)) / (p - 1))) *
                  Wseq j := ENNReal.tsum_mul_left.symm
        _ ≤ ∑' j : ℕ, ∫⁻ t in Iseq j,
              TauCeti.wolffIntegrand (μ.restrict Ω) 1 p (N : ℝ) x₀ t ∂volume :=
            tsum_le_tsum hterm_j
        _ = ∫⁻ t in ⋃ j : ℕ, Iseq j,
              TauCeti.wolffIntegrand (μ.restrict Ω) 1 p (N : ℝ) x₀ t ∂volume :=
            (lintegral_iUnion hI_meas hI_disj _).symm
        _ ≤ ∫⁻ t in Ioc 0 (2 * Metric.diam Ω),
              TauCeti.wolffIntegrand (μ.restrict Ω) 1 p (N : ℝ) x₀ t ∂volume :=
            lintegral_mono_set (iUnion_subset hI_sub)
        _ = W_tot := by
            dsimp only [W_tot]; rw [TauCeti.truncatedWolffPotential_def]
    have hprod_one : ENNReal.ofReal C_W *
        ENNReal.ofReal (Real.log (3 / 2) * (3 / 2 : ℝ) ^ ((p - (N : ℝ)) / (p - 1))) = 1 := by
      rw [← ENNReal.ofReal_mul hCW.le]
      have h1 : C_W * (Real.log (3 / 2) * (3 / 2 : ℝ) ^ ((p - (N : ℝ)) / (p - 1))) = 1 := by
        dsimp only [C_W]
        have hpow_one : (3 / 2 : ℝ) ^ (((N : ℝ) - p) / (p - 1)) *
            (3 / 2 : ℝ) ^ ((p - (N : ℝ)) / (p - 1)) = 1 := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3 / 2),
            show ((N : ℝ) - p) / (p - 1) + (p - (N : ℝ)) / (p - 1) = 0 by ring, Real.rpow_zero]
        calc (Real.log (3 / 2))⁻¹ * (3 / 2 : ℝ) ^ (((N : ℝ) - p) / (p - 1)) *
                (Real.log (3 / 2) * (3 / 2 : ℝ) ^ ((p - (N : ℝ)) / (p - 1)))
            = ((Real.log (3 / 2))⁻¹ * Real.log (3 / 2)) *
                ((3 / 2 : ℝ) ^ (((N : ℝ) - p) / (p - 1)) *
                  (3 / 2 : ℝ) ^ ((p - (N : ℝ)) / (p - 1))) := by ring
          _ = 1 * 1 := by rw [inv_mul_cancel₀ hlog32.ne', hpow_one]
          _ = 1 := one_mul 1
      rw [h1, ENNReal.ofReal_one]
    calc (∑' j : ℕ, Wseq j)
        = (ENNReal.ofReal C_W *
            ENNReal.ofReal (Real.log (3 / 2) * (3 / 2 : ℝ) ^ ((p - (N : ℝ)) / (p - 1)))) *
            (∑' j : ℕ, Wseq j) := by rw [hprod_one, one_mul]
      _ = ENNReal.ofReal C_W *
            (ENNReal.ofReal (Real.log (3 / 2) * (3 / 2 : ℝ) ^ ((p - (N : ℝ)) / (p - 1))) *
              (∑' j : ℕ, Wseq j)) := mul_assoc _ _ _
      _ ≤ ENNReal.ofReal C_W * W_tot := mul_le_mul' le_rfl hsum_le
  set S_W : ℝ≥0∞ := ∑' j : ℕ, Wseq j
  have hSW_ne_top : S_W ≠ ⊤ :=
    (lt_of_le_of_lt htsum_W_le
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hW_top))).ne
  -- Iteration for any positive slack `τ > 0`.
  let Afun : ℕ → ℝ → ℝ≥0∞ := fun j l ↦
    (⨍⁻ x in Metric.ball x₀ (rseq j),
      (u x - (l : EReal)).toENNReal ^ s ∂volume) ^ (1 / s)
  have hA0_le : Afun 0 0 ≤ ENNReal.ofReal C_BG * Wseq 0 := by
    have hbg := hBG hΩ hμΩ hsol hr₀ hΩB₀
    have hr0_eq : rseq 0 = r₀ := by simp [rseq]
    have hμ0_eq : (μ.restrict Ω) (Metric.ball x₀ r₀) = μ Ω := by
      rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet, inter_eq_right.mpr hΩB₀]
    dsimp only [Afun, Wseq]
    rw [hr0_eq, hμ0_eq]
    simpa [EReal.coe_zero, sub_zero] using hbg
  have hA0_ne_top : Afun 0 0 ≠ ⊤ :=
    (lt_of_le_of_lt hA0_le (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_top_iff_ne_top.mpr (hWseq_ne_top 0)))).ne
  have hbound_tau : ∀ τ : ℝ, 0 < τ →
      essLiminfOn Ω u x₀ ≤
        (((2 * M + 1) * ((C_BG + 1) * S_W.toReal + 2 * τ) : ℝ) : EReal) := fun τ hτ ↦ by
    -- Recursive threshold sequence `lseq : ℕ → ℝ`.
    let lseq : ℕ → ℝ := Nat.rec 0 fun j l ↦
      l + M * ((Wseq j).toReal + (Afun j l).toReal + τ * (1 / 2 : ℝ) ^ j)
    have hl_nn : ∀ j : ℕ, 0 ≤ lseq j := by
      intro j
      induction j with
      | zero => exact le_rfl
      | succ j ih =>
        change 0 ≤ lseq j + M * ((Wseq j).toReal + (Afun j (lseq j)).toReal + τ * (1 / 2 : ℝ) ^ j)
        have h1 : 0 ≤ (Wseq j).toReal := ENNReal.toReal_nonneg
        have h2 : 0 ≤ (Afun j (lseq j)).toReal := ENNReal.toReal_nonneg
        have h3 : 0 ≤ τ * (1 / 2 : ℝ) ^ j := by positivity
        linarith [mul_nonneg hM_pos.le (by linarith : 0 ≤ (Wseq j).toReal +
          (Afun j (lseq j)).toReal + τ * (1 / 2 : ℝ) ^ j)]
    -- Contraction step + finiteness of `Afun j (lseq j)` by induction.
    have hind : ∀ j : ℕ, Afun j (lseq j) ≠ ⊤ ∧
        (Afun (j + 1) (lseq (j + 1)) ≤
          ENNReal.ofReal ((1 / 2) * ((Wseq j).toReal + (Afun j (lseq j)).toReal +
            τ * (1 / 2 : ℝ) ^ j))) := by
      -- Prove the one-step implication first.
      have hone : ∀ j : ℕ, Afun j (lseq j) ≠ ⊤ →
          Afun (j + 1) (lseq (j + 1)) ≤
            ENNReal.ofReal ((1 / 2) * ((Wseq j).toReal + (Afun j (lseq j)).toReal +
              τ * (1 / 2 : ℝ) ^ j)) := fun j hAj_top ↦ by
        set dj : ℝ := M * ((Wseq j).toReal + (Afun j (lseq j)).toReal + τ * (1 / 2 : ℝ) ^ j)
        have hsum_pos : 0 < (Wseq j).toReal + (Afun j (lseq j)).toReal + τ * (1 / 2 : ℝ) ^ j := by
          have h1 : 0 ≤ (Wseq j).toReal := ENNReal.toReal_nonneg
          have h2 : 0 ≤ (Afun j (lseq j)).toReal := ENNReal.toReal_nonneg
          have h3 : 0 < τ * (1 / 2 : ℝ) ^ j := by positivity
          linarith
        have hdj : 0 < dj := mul_pos hM_pos hsum_pos
        have hr_next : rseq j / 2 = rseq (j + 1) := by
          dsimp only [rseq]; rw [pow_succ, div_div]
        have hl_next : lseq (j + 1) = lseq j + dj := rfl
        have hst := hstep hΩ hsol (x₀ := x₀) (hrseq_pos j) (hl_nn j) hdj
        rw [hr_next, ← hl_next] at hst
        -- Bound both terms on the RHS of `hst` by `M ^ (-(p - 1))`.
        have hW_div : ((μ.restrict Ω) (Metric.ball x₀ (rseq j)) *
              ENNReal.ofReal (rseq j ^ (p - (N : ℝ)))) / ENNReal.ofReal (dj ^ (p - 1)) ≤
            ENNReal.ofReal (M ^ (-(p - 1))) := by
          have hW_eq : (μ.restrict Ω) (Metric.ball x₀ (rseq j)) *
              ENNReal.ofReal (rseq j ^ (p - (N : ℝ))) = Wseq j ^ (p - 1) := by
            dsimp only [Wseq]
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_sub.ne', ENNReal.rpow_one]
          rw [hW_eq, ← ENNReal.ofReal_toReal (hWseq_ne_top j),
            ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp_sub.le,
            ← ENNReal.ofReal_div_of_pos (by positivity),
            ← Real.div_rpow ENNReal.toReal_nonneg hdj.le]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (Wseq j).toReal / dj ≤ M⁻¹ := by
            rw [div_le_iff₀ hdj, inv_mul_eq_div]
            have : dj / M = (Wseq j).toReal + (Afun j (lseq j)).toReal + τ * (1 / 2 : ℝ) ^ j := by
              dsimp only [dj]; field_simp [hM_pos.ne']
            rw [this]
            have : 0 ≤ (Afun j (lseq j)).toReal := ENNReal.toReal_nonneg
            have : 0 < τ * (1 / 2 : ℝ) ^ j := by positivity
            linarith
          calc ((Wseq j).toReal / dj) ^ (p - 1)
              ≤ (M⁻¹) ^ (p - 1) :=
                Real.rpow_le_rpow (div_nonneg ENNReal.toReal_nonneg hdj.le) h1 hp_sub.le
            _ = M ^ (-(p - 1)) := by rw [Real.inv_rpow hM_pos.le, Real.rpow_neg hM_pos.le]
        have hA_div : (Afun j (lseq j) / ENNReal.ofReal dj) ^ s ≤
            ENNReal.ofReal (M ^ (-(p - 1))) := by
          rw [← ENNReal.ofReal_toReal hAj_top, ← ENNReal.ofReal_div_of_pos hdj,
            ENNReal.ofReal_rpow_of_nonneg (div_nonneg ENNReal.toReal_nonneg hdj.le) hs.le]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (Afun j (lseq j)).toReal / dj ≤ M⁻¹ := by
            rw [div_le_iff₀ hdj, inv_mul_eq_div]
            have : dj / M = (Wseq j).toReal + (Afun j (lseq j)).toReal + τ * (1 / 2 : ℝ) ^ j := by
              dsimp only [dj]; field_simp [hM_pos.ne']
            rw [this]
            have : 0 ≤ (Wseq j).toReal := ENNReal.toReal_nonneg
            have : 0 < τ * (1 / 2 : ℝ) ^ j := by positivity
            linarith
          calc ((Afun j (lseq j)).toReal / dj) ^ s
              ≤ (M⁻¹) ^ s :=
                Real.rpow_le_rpow (div_nonneg ENNReal.toReal_nonneg hdj.le) h1 hs.le
            _ = M ^ (-s) := by rw [Real.inv_rpow hM_pos.le, Real.rpow_neg hM_pos.le]
            _ ≤ M ^ (-(p - 1)) := Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith)
        have hcomb : (Afun (j + 1) (lseq (j + 1)) / ENNReal.ofReal dj) ^ rem ≤
            ENNReal.ofReal (2 * C_KM * M ^ (-(p - 1))) := by
          calc (Afun (j + 1) (lseq (j + 1)) / ENNReal.ofReal dj) ^ rem
              ≤ ENNReal.ofReal C_KM *
                  (ENNReal.ofReal (M ^ (-(p - 1))) + ENNReal.ofReal (M ^ (-(p - 1)))) :=
                hst.trans (mul_le_mul' le_rfl (add_le_add hW_div hA_div))
            _ = ENNReal.ofReal (2 * C_KM * M ^ (-(p - 1))) := by
                rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                  ← ENNReal.ofReal_mul hCKM.le]
                congr 1; ring
        have hpow := ENNReal.rpow_le_rpow hcomb (one_div_nonneg.mpr hrem.le)
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hrem.ne', ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_pos (by positivity),
          ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hdj).ne' ENNReal.ofReal_ne_top,
          ← ENNReal.ofReal_mul (by positivity)] at hpow
        refine hpow.trans (ENNReal.ofReal_le_ofReal ?_)
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hM_pos.le]
        have hM_mul : M ^ (-(p - 1) * (1 / rem)) * M = M ^ (1 - σ₁) := by
          have hexp : -(p - 1) * (1 / rem) + 1 = 1 - σ₁ := by dsimp only [σ₁]; ring
          rw [← Real.rpow_add_one hM_pos.ne', hexp]
        calc (2 * C_KM) ^ (1 / rem) * M ^ (-(p - 1) * (1 / rem)) * dj
            = ((2 * C_KM) ^ (1 / rem) * (M ^ (-(p - 1) * (1 / rem)) * M)) *
                ((Wseq j).toReal + (Afun j (lseq j)).toReal + τ * (1 / 2 : ℝ) ^ j) := by
              dsimp only [dj]; ring
          _ = ((2 * C_KM) ^ (1 / rem) * M ^ (1 - σ₁)) *
                ((Wseq j).toReal + (Afun j (lseq j)).toReal + τ * (1 / 2 : ℝ) ^ j) := by
              rw [hM_mul]
          _ ≤ (1 / 2) * ((Wseq j).toReal + (Afun j (lseq j)).toReal + τ * (1 / 2 : ℝ) ^ j) :=
              mul_le_mul_of_nonneg_right hcontr_const hsum_pos.le
      intro j
      induction j with
      | zero => exact ⟨hA0_ne_top, hone 0 hA0_ne_top⟩
      | succ j ih =>
        have hne : Afun (j + 1) (lseq (j + 1)) ≠ ⊤ :=
          (lt_of_le_of_lt ih.2 ENNReal.ofReal_lt_top).ne
        exact ⟨hne, hone (j + 1) hne⟩
    have ha_rec : ∀ j : ℕ, (Afun (j + 1) (lseq (j + 1))).toReal ≤
        (1 / 2) * ((Wseq j).toReal + (Afun j (lseq j)).toReal + τ * (1 / 2 : ℝ) ^ j) := fun j ↦ by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hind j).2
      have hnn : 0 ≤ (1 / 2) * ((Wseq j).toReal + (Afun j (lseq j)).toReal +
          τ * (1 / 2 : ℝ) ^ j) := by
        have : 0 ≤ (Wseq j).toReal := ENNReal.toReal_nonneg
        have : 0 ≤ (Afun j (lseq j)).toReal := ENNReal.toReal_nonneg
        have : 0 ≤ τ * (1 / 2 : ℝ) ^ j := by positivity
        linarith
      rwa [ENNReal.toReal_ofReal hnn] at h1
    have hl_sum : ∀ m : ℕ, lseq m =
        M * ((∑ j ∈ Finset.range m, (Wseq j).toReal) +
          (∑ j ∈ Finset.range m, (Afun j (lseq j)).toReal) +
          (∑ j ∈ Finset.range m, τ * (1 / 2 : ℝ) ^ j)) := by
      intro m
      induction m with
      | zero => simp [lseq]
      | succ m ih =>
        change lseq m + M * ((Wseq m).toReal + (Afun m (lseq m)).toReal +
          τ * (1 / 2 : ℝ) ^ m) = _
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
        linarith [ih]
    have hsum_A : ∀ m : ℕ,
        (∑ j ∈ Finset.range m, (Afun j (lseq j)).toReal) + 2 * (Afun m (lseq m)).toReal ≤
          2 * (Afun 0 0).toReal + (∑ j ∈ Finset.range m, (Wseq j).toReal) +
          (∑ j ∈ Finset.range m, τ * (1 / 2 : ℝ) ^ j) := fun m ↦ by
      have htele : ∑ j ∈ Finset.range m, (Afun (j + 1) (lseq (j + 1))).toReal =
          (∑ j ∈ Finset.range m, (Afun j (lseq j)).toReal) - (Afun 0 0).toReal +
            (Afun m (lseq m)).toReal := by
        induction m with
        | zero => simp [lseq]
        | succ m ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring
      have hsum_step : ∑ j ∈ Finset.range m, (Afun (j + 1) (lseq (j + 1))).toReal ≤
          (1 / 2) * ((∑ j ∈ Finset.range m, (Wseq j).toReal) +
            (∑ j ∈ Finset.range m, (Afun j (lseq j)).toReal) +
            (∑ j ∈ Finset.range m, τ * (1 / 2 : ℝ) ^ j)) := by
        calc ∑ j ∈ Finset.range m, (Afun (j + 1) (lseq (j + 1))).toReal
            ≤ ∑ j ∈ Finset.range m, (1 / 2) *
                ((Wseq j).toReal + (Afun j (lseq j)).toReal + τ * (1 / 2 : ℝ) ^ j) :=
              Finset.sum_le_sum fun j _ ↦ ha_rec j
          _ = (1 / 2) * ∑ j ∈ Finset.range m,
                ((Wseq j).toReal + (Afun j (lseq j)).toReal + τ * (1 / 2 : ℝ) ^ j) := by
              rw [← Finset.mul_sum]
          _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      linarith
    have hsum_W_le : ∀ m : ℕ, (∑ j ∈ Finset.range m, (Wseq j).toReal) ≤ S_W.toReal := fun m ↦ by
      have h1 : ∑ j ∈ Finset.range m, Wseq j ≤ S_W := sum_le_tsum (Finset.range m)
      have h2 := ENNReal.toReal_mono hSW_ne_top h1
      rwa [ENNReal.toReal_sum fun j _ ↦ hWseq_ne_top j] at h2
    have hW0_le : (Wseq 0).toReal ≤ S_W.toReal := by
      simpa using hsum_W_le 1
    have hA0_real : (Afun 0 0).toReal ≤ C_BG * S_W.toReal := by
      have h1 := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hWseq_ne_top 0)) hA0_le
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCBG.le] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hW0_le hCBG.le)
    have hsum_tau : ∀ m : ℕ, (∑ j ∈ Finset.range m, τ * (1 / 2 : ℝ) ^ j) ≤ 2 * τ := fun m ↦ by
      rw [← Finset.mul_sum]
      nlinarith [sum_half_pow_le_two m]
    -- Bound `ballEssInf u x₀ (rseq m)` for every `m : ℕ`.
    have hball_m : ∀ m : ℕ,
        ballEssInf u x₀ (rseq m) ≤
          (((2 * M + 1) * ((C_BG + 1) * S_W.toReal + 2 * τ) : ℝ) : EReal) := fun m ↦ by
      have hsub_le : (ballEssInf u x₀ (rseq m) - (lseq m : EReal)).toENNReal ≤
          Afun m (lseq m) := by
        have hconst : (ballEssInf u x₀ (rseq m) - (lseq m : EReal)).toENNReal ^ s ≤
            ⨍⁻ x in Metric.ball x₀ (rseq m),
              (u x - (lseq m : EReal)).toENNReal ^ s ∂volume := by
          have h1 : (ballEssInf u x₀ (rseq m) - (lseq m : EReal)).toENNReal ^ s =
              ⨍⁻ _ in Metric.ball x₀ (rseq m),
                (ballEssInf u x₀ (rseq m) - (lseq m : EReal)).toENNReal ^ s ∂volume := by
            rw [setLAverage_eq, setLIntegral_const,
              ENNReal.mul_div_cancel_right (measure_ball_pos volume x₀ (hrseq_pos m)).ne'
                measure_ball_lt_top.ne]
          rw [h1, setLAverage_eq, setLAverage_eq]
          refine ENNReal.div_le_div_right (lintegral_mono_ae ?_) _
          exact (ballEssInf_ae_le u x₀ (rseq m)).mono fun x hx ↦
            ENNReal.rpow_le_rpow (toENNReal_sub_coe_mono hx) hs.le
        have hrp := ENNReal.rpow_le_rpow hconst (one_div_nonneg.mpr hs.le)
        rwa [← ENNReal.rpow_mul, mul_one_div_cancel hs.ne', ENNReal.rpow_one] at hrp
      have hlm_am : lseq m + (Afun m (lseq m)).toReal ≤
          (2 * M + 1) * ((C_BG + 1) * S_W.toReal + 2 * τ) := by
        have h1 := hl_sum m
        have h2 := hsum_A m
        have h3 := hsum_W_le m
        have h4 := hsum_tau m
        have hA_nn : 0 ≤ (Afun m (lseq m)).toReal := ENNReal.toReal_nonneg
        have hW_nn : 0 ≤ S_W.toReal := ENNReal.toReal_nonneg
        nlinarith
      cases hinf : ballEssInf u x₀ (rseq m) with
      | bot => exact bot_le
      | top =>
        rw [hinf, EReal.top_sub_coe, EReal.toENNReal_top] at hsub_le
        exact absurd (top_unique hsub_le) (hind m).1
      | coe b =>
        rw [hinf, ← EReal.coe_sub, EReal.real_coe_toENNReal] at hsub_le
        have hreal := ENNReal.toReal_mono (hind m).1 hsub_le
        have hb_le : b - lseq m ≤ (Afun m (lseq m)).toReal := by
          by_cases hbl : 0 ≤ b - lseq m
          · rwa [ENNReal.toReal_ofReal hbl] at hreal
          · exact le_trans (le_of_not_ge hbl) ENNReal.toReal_nonneg
        exact EReal.coe_le_coe_iff.mpr (by linarith)
    -- Pass from `ballEssInf u x₀ (rseq m)` to `essLiminfOn Ω u x₀`.
    obtain ⟨R, hR, hBΩ⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
    rw [← iSup_ballEssInf_eq_essLiminfOn hR hBΩ]
    refine iSup_le fun n ↦ ?_
    have hrn : 0 < R / (2 : ℝ) ^ n := div_pos hR (pow_pos two_pos n)
    obtain ⟨m, hm⟩ : ∃ m : ℕ, rseq m ≤ R / (2 : ℝ) ^ n := by
      obtain ⟨m, hm⟩ := exists_nat_gt (r₀ / (R / (2 : ℝ) ^ n))
      refine ⟨m, ?_⟩
      dsimp only [rseq]
      have hpow_ge : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
      rw [div_le_iff₀ (pow_pos two_pos m)]
      have : r₀ < (m : ℝ) * (R / (2 : ℝ) ^ n) := (div_lt_iff₀ hrn).mp hm
      nlinarith
    exact (ballEssInf_mono_radius hm).trans (hball_m m)
  -- Let `τ → 0⁺` to drop the slack term.
  have hno_tau : essLiminfOn Ω u x₀ ≤
      (((2 * M + 1) * (C_BG + 1) * S_W.toReal : ℝ) : EReal) := by
    cases hess : essLiminfOn Ω u x₀ with
    | bot => exact bot_le
    | top =>
      have h1 := hbound_tau 1 one_pos
      rw [hess] at h1
      exact absurd h1 (not_le.mpr (EReal.coe_lt_top _))
    | coe v =>
      refine EReal.coe_le_coe_iff.mpr (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      have hτ_pos : 0 < ε / (2 * (2 * M + 1)) := by positivity
      have h1 := hbound_tau (ε / (2 * (2 * M + 1))) hτ_pos
      rw [hess, EReal.coe_le_coe_iff] at h1
      have hsimp : (2 * M + 1) * ((C_BG + 1) * S_W.toReal + 2 * (ε / (2 * (2 * M + 1)))) =
          (2 * M + 1) * (C_BG + 1) * S_W.toReal + ε := by
        field_simp [show (2 * M + 1 : ℝ) ≠ 0 by positivity]
      linarith
  -- Convert `((2 M + 1)(C_BG + 1) S_W.toReal : EReal)` to `ENNReal` and apply `htsum_W_le`.
  have hcast : (((2 * M + 1) * (C_BG + 1) * S_W.toReal : ℝ) : EReal) =
      ((ENNReal.ofReal ((2 * M + 1) * (C_BG + 1)) * S_W : ℝ≥0∞) : EReal) := by
    have hnn : 0 ≤ (2 * M + 1) * (C_BG + 1) * S_W.toReal :=
      mul_nonneg (by positivity) ENNReal.toReal_nonneg
    conv_rhs =>
      rw [← ENNReal.ofReal_toReal hSW_ne_top, ← ENNReal.ofReal_mul (by positivity),
        EReal.coe_ennreal_ofReal, max_eq_left hnn]
  rw [hcast] at hno_tau
  refine hno_tau.trans (EReal.coe_ennreal_le_coe_ennreal_iff.mpr ?_)
  calc ENNReal.ofReal ((2 * M + 1) * (C_BG + 1)) * S_W
      ≤ ENNReal.ofReal ((2 * M + 1) * (C_BG + 1)) * (ENNReal.ofReal C_W * W_tot) :=
        mul_le_mul' le_rfl htsum_W_le
    _ = ENNReal.ofReal K_up * W_tot := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

end WolffUpper

/-! ### 2. Bilateral Kilpeläinen–Malý / Phuc–Verbitsky Pointwise Wolff Estimate -/

section MainAssembly

/-- **Bilateral Kilpeläinen–Malý / Phuc–Verbitsky pointwise Wolff potential estimate**: for
`N ≥ 1` and `1 < p ≤ N`, there exists `K₁ > 0` depending only on `N` and `p` such that every
renormalized `p`-Laplace solution `u` for a finite Borel measure `μ` (`μ Ω < ⊤`) on a bounded
open set `Ω` satisfies `u =ᵐ[volume.restrict Ω] essLiminfOn Ω u` together with the two-sided
pointwise Wolff potential bounds at every `x ∈ Ω`. -/
theorem kilpelainenMaly_phucVerbitsky_wolffEstimate_proved {N : ℕ} [NeZero N] {p : ℝ}
    (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    ∃ K₁ : ℝ, 0 < K₁ ∧
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin N))), IsOpen Ω → Bornology.IsBounded Ω →
        ∀ (μ : Measure (EuclideanSpace ℝ (Fin N))), μ Ω < ⊤ →
          ∀ (u : EuclideanSpace ℝ (Fin N) → EReal), IsRenormalizedPLaplaceSol p Ω μ u →
            u =ᵐ[volume.restrict Ω] essLiminfOn Ω u ∧
            ∀ x ∈ Ω,
              ((ENNReal.ofReal K₁⁻¹ * TauCeti.truncatedWolffPotential (μ.restrict Ω) 1 p (N : ℝ)
                (Metric.infDist x Ωᶜ / 3) x : ℝ≥0∞) : EReal) ≤ essLiminfOn Ω u x ∧
              essLiminfOn Ω u x ≤
                ((ENNReal.ofReal K₁ * TauCeti.truncatedWolffPotential (μ.restrict Ω) 1 p (N : ℝ)
                  (2 * Metric.diam Ω) x : ℝ≥0∞) : EReal) := by
  obtain ⟨K_lo, hKlo, hlo⟩ := exists_wolffLower_const (N := N) hp1 hpN
  obtain ⟨K_up, hKup, hup⟩ := exists_wolffUpper_const (N := N) hp1 hpN
  set K₁ : ℝ := max K_lo K_up
  have hK₁ : 0 < K₁ := lt_of_lt_of_le hKlo (le_max_left _ _)
  refine ⟨K₁, hK₁, fun Ω hΩ hΩb μ hμ u hsol ↦ ?_⟩
  obtain ⟨μ₀, μs, gradU, gradTrunc, lamPos, hclean⟩ :=
    exists_cleanRenormalizedSol hp1 hpN hΩ hΩb hsol
  refine ⟨ae_eq_essLiminfOn_of_cleanRenormalizedSol hp1 hpN hΩ hclean, fun x hx ↦ ⟨?_, ?_⟩⟩
  · have hinv : K₁⁻¹ ≤ K_lo⁻¹ := inv_anti₀ hKlo (le_max_left _ _)
    refine (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hinv) le_rfl)).trans ?_
    exact hlo hΩ hμ hclean x hx
  · refine (hup hΩ hΩb hμ hclean hx).trans ?_
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl)

end MainAssembly

end TauCeti.PDE
