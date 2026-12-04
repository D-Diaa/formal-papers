/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.WolffUpperTest

/-!
# Single-Step Kilpeläinen–Malý Caccioppoli–Sobolev Inequality

This module proves `TauCeti.PDE.exists_km_step_const`: the scale-invariant Kilpeläinen–Malý
Caccioppoli–Sobolev step on arbitrary balls `B(x₀, r)` (without requiring `B(x₀, r) ⊆ Ω`), obtained
by testing `hsol.trunc_eq` with `η^n * kmPsi(T_k(u))`, applying `sobolev_ball_mul_cutoff` to
`η^n * kmG(T_k(u))`, and sending `k → ∞` via `hsol.lamPos_narrow` and monotone convergence.

## Main declarations

* `TauCeti.PDE.exists_km_step_const`: scale-invariant single-step Kilpeläinen–Malý inequality
  relating `L^{kmExpS}` averages of `(u - (l + d))_+ / d` on `B(x₀, r / 2)` to the measure term
  `(μ|_Ω)(B(x₀, r)) r^{p - N} / d^{p - 1}` and `L^{kmExpS}` averages of `(u - l)_+ / d` on
  `B(x₀, r)`.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

/-! ### 1. Single-Step Kilpeläinen–Malý Caccioppoli-Sobolev Inequality -/

section KilpelainenMalyStep

variable {N : ℕ}

private theorem ae_ofReal_max_trunc_div_le {u : EuclideanSpace ℝ (Fin N) → EReal}
    (hu_nn : ∀ᵐ x ∂volume, (0 : EReal) ≤ u x) {k l d : ℝ} (hk : 0 < k) (hd : 0 < d) :
    ∀ᵐ x ∂volume, ENNReal.ofReal (max ((symmTruncEReal k (u x) - l) / d) 0) ≤
      (u x - (l : EReal)).toENNReal / ENNReal.ofReal d := by
  filter_upwards [hu_nn] with x hux
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hd).ne')
    (Or.inl ENNReal.ofReal_ne_top)]
  cases hx : u x with
  | bot => rw [hx] at hux; exact absurd hux (not_le.mpr (EReal.bot_lt_coe 0))
  | top => rw [EReal.top_sub_coe, EReal.toENNReal_top]; exact le_top
  | coe y =>
    rw [hx] at hux
    have hy0 : 0 ≤ y := EReal.coe_le_coe_iff.mp hux
    have hwy : symmTruncEReal k (y : EReal) ≤ y := by
      rw [symmTruncEReal_coe, symmTrunc_def]
      exact max_le (by linarith) (min_le_right k y)
    rw [← EReal.coe_sub, EReal.real_coe_toENNReal, ← ENNReal.ofReal_mul (le_max_right _ _),
      max_mul_of_nonneg _ _ hd.le, zero_mul, div_mul_cancel₀ _ hd.ne']
    by_cases hyl : y ≤ l
    · rw [max_eq_right (by linarith), ENNReal.ofReal_zero]; exact zero_le
    · exact ENNReal.ofReal_le_ofReal (max_le (by linarith) (by linarith))

private lemma two_le_ceil_of_one_lt {p : ℝ} (hp1 : 1 < p) : 2 ≤ Nat.ceil p := by
  have : 1 < Nat.ceil p := by exact_mod_cast (hp1.trans_le (Nat.le_ceil p))
  omega

private lemma gradient_pow_norm_le {n : ℕ} {B : ℝ}
    {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη_cd : ContDiff ℝ 1 η)
    (hη_01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hη_grad : ∀ x, ‖gradient η x‖ ≤ B)
    (x : EuclideanSpace ℝ (Fin N)) :
    ‖gradient (fun y ↦ η y ^ n) x‖ ≤ (n : ℝ) * B := by
  rw [gradient_pow_apply hη_cd n x, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (hη_01 x).1 _))]
  calc (n : ℝ) * η x ^ (n - 1) * ‖gradient η x‖
      ≤ (n : ℝ) * 1 * B :=
        mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_one₀ (hη_01 x).1 (hη_01 x).2) (Nat.cast_nonneg n))
          (hη_grad x) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg n) zero_le_one)
    _ = (n : ℝ) * B := by ring

private theorem km_step_caccioppoli_k [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ))
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {μ μ₀ μs : Measure (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → EReal}
    {gradU : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {gradTrunc : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {lamPos : ℝ → Measure (EuclideanSpace ℝ (Fin N))}
    (hsol : CleanRenormalizedSol p Ω μ μ₀ μs u gradU gradTrunc lamPos)
    {x₀ : EuclideanSpace ℝ (Fin N)} {r l d k C_cut : ℝ}
    (hr : 0 < r) (hl : 0 ≤ l) (hd : 0 < d) (hk : 0 < k) (hC_cut : 0 < C_cut)
    {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη_cd : ContDiff ℝ 1 η)
    (hη_01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hη_B : tsupport η ⊆ Metric.ball x₀ r)
    (hη_grad_r : ∀ x, ‖gradient η x‖ ≤ 2 * C_cut / r)
    (hu_nn_all : ∀ᵐ x ∂volume, (0 : EReal) ≤ u x) :
    let δ : ℝ := kmDelta N p
    let s : ℝ := kmExpS N p
    let n : ℕ := Nat.ceil p
    let Cψ : ℝ := max (δ / 2 ^ p) (δ ^ (1 - p)) * 2 ^ ((δ / 2 + 1) * (p - 1))
    let C_y : ℝ := 2 * (2 * (p - 1)) ^ (p - 1) * ((n : ℝ) / p) ^ p * Cψ * (2 * C_cut) ^ p
    ∫⁻ x in Ω, ENNReal.ofReal
        (η x ^ n * kmPsiDeriv l d δ (symmTruncEReal k (u x)) * ‖gradTrunc k x‖ ^ p) ∂volume ≤
      ENNReal.ofReal 2 * ENNReal.ofReal ((μ₀.restrict Ω).real (Metric.ball x₀ r) +
        ∫ x in Ω, η x ^ n ∂(lamPos k)) +
      ENNReal.ofReal (C_y * d ^ (p - 1) / r ^ p) *
        ∫⁻ x in Metric.ball x₀ r,
          ((u x - (l : EReal)).toENNReal / ENNReal.ofReal d) ^ s ∂volume := by
  intro δ s n Cψ C_y
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hδ : 0 < δ := kmDelta_pos hp1 hpN
  have hs : 0 < s := kmExpS_pos hp1 hpN
  have hnp : p ≤ (n : ℝ) := Nat.le_ceil p
  have hn2 : 2 ≤ n := two_le_ceil_of_one_lt hp1
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hCψ : 0 < Cψ := mul_pos (lt_of_lt_of_le (by positivity) (le_max_left _ _)) (by positivity)
  have hCy : 0 < C_y := by positivity
  have hΩm : MeasurableSet Ω := hΩ.measurableSet
  set ηn : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ η x ^ n
  have hηn_cd : ContDiff ℝ 1 ηn := hη_cd.pow n
  have hηn_B : tsupport ηn ⊆ Metric.ball x₀ r := (tsupport_pow_le hn0).trans hη_B
  have hηn_01 : ∀ x, 0 ≤ ηn x ∧ ηn x ≤ 1 := fun x ↦
    ⟨pow_nonneg (hη_01 x).1 n, pow_le_one₀ (hη_01 x).1 (hη_01 x).2⟩
  have hηn_grad : ∀ x, gradient ηn x = ((n : ℝ) * η x ^ (n - 1)) • gradient η x := fun x ↦
    gradient_pow_apply hη_cd n x
  have hηn_grad_le : ∀ x, ‖gradient ηn x‖ ≤ (n : ℝ) * (2 * C_cut / r) :=
    gradient_pow_norm_le hη_cd hη_01 hη_grad_r
  set wk : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ symmTruncEReal k (u x)
  set gk : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := gradTrunc k
  have hwk_wdg : HasWeakDirichletGrad p Ω wk gk := hsol.gradTrunc_wdg k hk
  -- (a) Caccioppoli inequality from `hsol.trunc_eq` tested with `ηn * kmPsi(wk)`.
  set ψw : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ kmPsi l d δ (wk x)
  set gψw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    Ω.indicator fun x ↦ deriv (kmPsi l d δ) (wk x) • gk x
  have hψw_wdg : HasWeakDirichletGrad p Ω ψw gψw :=
    hwk_wdg.comp_contDiff hp1.le hΩm (contDiff_kmPsi hd) (kmPsi_zero_of_nonneg hl)
      (by positivity) (abs_deriv_kmPsi_le hd hδ)
  set φ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ηn x * ψw x
  set gφ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    Ω.indicator fun x ↦ ηn x • gψw x + ψw x • gradient ηn x
  have hφ_wdg : HasWeakDirichletGrad p Ω φ gφ :=
    hψw_wdg.mul_contDiff hp1.le hΩm hηn_cd zero_le_one (by positivity)
      (fun x ↦ by rw [abs_of_nonneg (hηn_01 x).1]; exact (hηn_01 x).2) hηn_grad_le
  have hφ_bdd : ∃ M : ℝ, ∀ x, |φ x| ≤ M := ⟨1, fun x ↦ by
    dsimp only [φ, ψw]
    rw [abs_of_nonneg (mul_nonneg (hηn_01 x).1 (kmPsi_nonneg hδ _))]
    exact (mul_le_of_le_one_right (hηn_01 x).1 (kmPsi_le_one _)).trans (hηn_01 x).2⟩
  have hteq := hsol.trunc_eq k hk φ gφ hφ_wdg hφ_bdd
  -- Bound the RHS of `hteq` by `(μ₀.restrict Ω).real B_r + ∫_Ω ηn d(lamPos k)`.
  have : IsFiniteMeasure (μ₀.restrict Ω) := hsol.μ0_fin
  have : IsFiniteMeasure ((lamPos k).restrict Ω) := hsol.lamPos_fin k hk
  have hφ_meas : Measurable φ :=
    (hηn_cd.continuous.measurable).mul
      ((contDiff_kmPsi hd).continuous.measurable.comp
        ((continuous_symmTruncEReal hk.le).measurable.comp hsol.u_meas))
  have hμ0_le : ∫ x in {y | y ∈ Ω ∧ u y < (k : EReal)}, φ x ∂μ₀ ≤
      (μ₀.restrict Ω).real (Metric.ball x₀ r) := by
    set S_lt := {y : EuclideanSpace ℝ (Fin N) | y ∈ Ω ∧ u y < (k : EReal)}
    have hS_sub : S_lt ⊆ Ω := fun _ h ↦ h.1
    have hfin_S : IsFiniteMeasure (μ₀.restrict S_lt) :=
      isFiniteMeasure_of_le (μ₀.restrict Ω) (Measure.restrict_mono hS_sub le_rfl)
    have hφ_int : IntegrableOn φ S_lt μ₀ := by
      refine Integrable.of_bound hφ_meas.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hηn_01 x).1 (kmPsi_nonneg hδ _))]
      exact (mul_le_of_le_one_right (hηn_01 x).1 (kmPsi_le_one _)).trans (hηn_01 x).2
    have hμ0_ne_top : μ₀ Ω ≠ ⊤ := by
      simpa [Measure.restrict_apply_univ] using measure_ne_top (μ₀.restrict Ω) univ
    have hind_int_Ω : IntegrableOn ((Metric.ball x₀ r).indicator (fun _ ↦ (1 : ℝ))) Ω μ₀ :=
      (integrableOn_const (hs := hμ0_ne_top)).indicator Metric.isOpen_ball.measurableSet
    have hind_int_S : IntegrableOn ((Metric.ball x₀ r).indicator (fun _ ↦ (1 : ℝ))) S_lt μ₀ :=
      hind_int_Ω.mono_set hS_sub
    have hpw : ∀ x, φ x ≤ (Metric.ball x₀ r).indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
      by_cases hx : x ∈ Metric.ball x₀ r
      · rw [indicator_of_mem hx]
        exact (mul_le_of_le_one_right (hηn_01 x).1 (kmPsi_le_one _)).trans (hηn_01 x).2
      · rw [indicator_of_notMem hx]
        have h0 : ηn x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hηn_B h)
        simp [φ, h0]
    calc ∫ x in S_lt, φ x ∂μ₀
        ≤ ∫ x in S_lt, (Metric.ball x₀ r).indicator (fun _ ↦ (1 : ℝ)) x ∂μ₀ :=
          integral_mono hφ_int hind_int_S hpw
      _ ≤ ∫ x in Ω, (Metric.ball x₀ r).indicator (fun _ ↦ (1 : ℝ)) x ∂μ₀ :=
          setIntegral_mono_set hind_int_Ω (Eventually.of_forall fun x ↦
            indicator_nonneg (fun _ _ ↦ zero_le_one) x) (Eventually.of_forall hS_sub)
      _ = (μ₀.restrict Ω).real (Metric.ball x₀ r) := by
          rw [integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const,
            smul_eq_mul, mul_one]
  have hlam_le : ∫ x in Ω, φ x ∂(lamPos k) ≤ ∫ x in Ω, ηn x ∂(lamPos k) := by
    have hφ_int : IntegrableOn φ Ω (lamPos k) := by
      refine Integrable.of_bound hφ_meas.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hηn_01 x).1 (kmPsi_nonneg hδ _))]
      exact (mul_le_of_le_one_right (hηn_01 x).1 (kmPsi_le_one _)).trans (hηn_01 x).2
    have hηn_int : IntegrableOn ηn Ω (lamPos k) := by
      refine Integrable.of_bound hηn_cd.continuous.aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hηn_01 x).1]; exact (hηn_01 x).2
    exact integral_mono hφ_int hηn_int fun x ↦
      mul_le_of_le_one_right (hηn_01 x).1 (kmPsi_le_one _)
  -- Pointwise Young absorption on the LHS integrand of `hteq`.
  set term1 : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    ηn x * kmPsiDeriv l d δ (wk x) * ‖gk x‖ ^ p
  set term2 : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    (2 * (p - 1)) ^ (p - 1) * ((n : ℝ) / p) ^ p * Cψ * d ^ (p - 1) *
      max ((wk x - l) / d) 0 ^ s * ‖gradient η x‖ ^ p
  have hgk_lp := (hasWeakDirichletGrad_iff.mp hwk_wdg).2.2.1
  have hgk_int : IntegrableOn (fun x ↦ ‖gk x‖ ^ p) Ω volume := by
    change Integrable _ (volume.restrict Ω)
    simpa [ENNReal.toReal_ofReal hp0.le] using
      hgk_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have ht1_int : IntegrableOn term1 Ω volume := by
    have hwk_m : Measurable wk :=
      (continuous_symmTruncEReal hk.le).measurable.comp hsol.u_meas
    have hψ'_m : Measurable (fun x ↦ kmPsiDeriv l d δ (wk x)) := by
      have hcont : Continuous (deriv (kmPsi l d δ)) :=
        (contDiff_kmPsi hd).continuous_deriv (by simp)
      have heq : kmPsiDeriv l d δ = deriv (kmPsi l d δ) :=
        funext fun t ↦ (deriv_kmPsi hd t).symm
      rw [heq]
      exact hcont.measurable.comp hwk_m
    have hmeas : AEStronglyMeasurable term1 (volume.restrict Ω) :=
      ((hηn_cd.continuous.measurable.mul hψ'_m).aestronglyMeasurable).mul
        (((measurable_id.pow_const p).comp_aemeasurable
          hgk_lp.aestronglyMeasurable.norm.aemeasurable).aestronglyMeasurable)
    refine (hgk_int.const_mul (δ / d)).mono' hmeas (Eventually.of_forall fun x ↦ ?_)
    have hnn : 0 ≤ term1 x :=
      mul_nonneg (mul_nonneg (hηn_01 x).1 (kmPsiDeriv_nonneg hd hδ _))
        (Real.rpow_nonneg (norm_nonneg _) _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hderiv_le : kmPsiDeriv l d δ (wk x) ≤ δ / d := by
      have h1 := abs_deriv_kmPsi_le (l := l) hd hδ (wk x)
      rw [deriv_kmPsi hd, abs_of_nonneg (kmPsiDeriv_nonneg hd hδ _)] at h1
      exact h1
    calc ηn x * kmPsiDeriv l d δ (wk x) * ‖gk x‖ ^ p
        ≤ 1 * (δ / d) * ‖gk x‖ ^ p :=
          mul_le_mul_of_nonneg_right (mul_le_mul (hηn_01 x).2 hderiv_le
            (kmPsiDeriv_nonneg hd hδ _) zero_le_one) (Real.rpow_nonneg (norm_nonneg _) _)
      _ = (δ / d) * ‖gk x‖ ^ p := by ring
  have hgη_cont : Continuous (gradient η) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hη_cd.continuous_fderiv one_ne_zero)
  have ht2_int : IntegrableOn term2 Ω volume := by
    have hmeas : AEStronglyMeasurable term2 (volume.restrict Ω) := by
      have hwk_m : Measurable wk :=
        (continuous_symmTruncEReal hk.le).measurable.comp hsol.u_meas
      have hmax_m : Measurable (fun x ↦ max ((wk x - l) / d) 0 ^ s) :=
        (((hwk_m.sub measurable_const).div_const d).max measurable_const).pow_const s
      exact (((measurable_const.mul hmax_m).mul
        (hgη_cont.norm.measurable.pow_const p)).aestronglyMeasurable)
    set B_val : ℝ := (2 * (p - 1)) ^ (p - 1) * ((n : ℝ) / p) ^ p * Cψ * d ^ (p - 1) *
      max ((k - l) / d) 0 ^ s * (2 * C_cut / r) ^ p
    have hdom : IntegrableOn ((Metric.ball x₀ r).indicator (fun _ ↦ B_val)) Ω volume := by
      have h1 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin N) ↦ B_val)
          (Metric.ball x₀ r) volume :=
        integrableOn_const (hs := measure_ball_lt_top.ne)
      have h2 : Integrable ((Metric.ball x₀ r).indicator (fun _ ↦ B_val)) volume :=
        (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr h1
      exact h2.integrableOn
    refine hdom.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
    have hnn : 0 ≤ term2 x := by
      dsimp only [term2]
      have : 0 ≤ max ((wk x - l) / d) 0 := le_max_right _ _
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    by_cases hx : x ∈ Metric.ball x₀ r
    · rw [indicator_of_mem hx]
      dsimp only [term2, B_val]
      have hwk_le : wk x ≤ k := (le_abs_self _).trans (abs_symmTruncEReal_le hk.le (u x))
      have hmax_le : max ((wk x - l) / d) 0 ^ s ≤ max ((k - l) / d) 0 ^ s :=
        Real.rpow_le_rpow (le_max_right _ _)
          (max_le_max_right 0 (div_le_div_of_nonneg_right (by linarith) hd.le)) hs.le
      have hgr_le : ‖gradient η x‖ ^ p ≤ (2 * C_cut / r) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) (hη_grad_r x) hp0.le
      exact mul_le_mul (mul_le_mul_of_nonneg_left hmax_le (by positivity)) hgr_le
        (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
    · rw [indicator_of_notMem hx]
      have hg0 : gradient η x = 0 := by
        rw [gradient, image_eq_zero_of_notMem_tsupport fun h ↦
          hx (hη_B (tsupport_fderiv_subset ℝ h)), map_zero]
      simp [term2, hg0, Real.zero_rpow hp0.ne']
  have hinner_int : IntegrableOn (fun x ↦ ⟪pLaplaceVec p (gk x), gφ x⟫_ℝ) Ω volume :=
    integrableOn_inner_pLaplace_wdg hp1 hwk_wdg hφ_wdg
  have hpw_young : ∀ x ∈ Ω,
      (1 / 2) * term1 x - term2 x ≤ ⟪pLaplaceVec p (gk x), gφ x⟫_ℝ := fun x hxΩ ↦ by
    have hgφx : gφ x = (ηn x * kmPsiDeriv l d δ (wk x)) • gk x +
        (kmPsi l d δ (wk x) * ((n : ℝ) * η x ^ (n - 1))) • gradient η x := by
      dsimp only [gφ, gψw, ψw]
      rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ, deriv_kmPsi hd, hηn_grad x,
        smul_smul, smul_smul]
    rw [hgφx, inner_add_right, inner_smul_right, inner_smul_right, inner_pLaplaceVec_self hp1]
    have h1 : (ηn x * kmPsiDeriv l d δ (wk x)) * ‖gk x‖ ^ p = term1 x := rfl
    rw [h1]
    -- Bound `- kmPsi * (n * η^{n-1}) * ⟪pLaplaceVec p (gk x), ∇η x⟫` via Young absorption.
    have habs : |kmPsi l d δ (wk x) * ((n : ℝ) * η x ^ (n - 1)) *
        ⟪pLaplaceVec p (gk x), gradient η x⟫_ℝ| ≤ (1 / 2) * term1 x + term2 x := by
      by_cases hw : wk x ≤ l
      · have hψ0 : kmPsi l d δ (wk x) = 0 := kmPsi_eq_zero_of_le hw
        rw [hψ0, zero_mul, zero_mul, abs_zero]
        have ht1_nn : 0 ≤ term1 x :=
          mul_nonneg (mul_nonneg (hηn_01 x).1 (kmPsiDeriv_nonneg hd hδ _))
            (Real.rpow_nonneg (norm_nonneg _) _)
        have ht2_nn : 0 ≤ term2 x := by
          dsimp only [term2]; have : 0 ≤ max ((wk x - l) / d) 0 := le_max_right _ _; positivity
        linarith
      · have hw_gt : l < wk x := not_le.mp hw
        have hψ'_pos : 0 < kmPsiDeriv l d δ (wk x) := kmPsiDeriv_pos_of_gt hd hδ hw_gt
        set A : ℝ := η x ^ ((n : ℝ) / p) * kmPsiDeriv l d δ (wk x) ^ (1 / p) * ‖gk x‖
        set B : ℝ := ((n : ℝ) / p) *
          (kmPsi l d δ (wk x) / kmPsiDeriv l d δ (wk x) ^ ((p - 1) / p)) * ‖gradient η x‖
        have hA : 0 ≤ A := mul_nonneg (mul_nonneg (Real.rpow_nonneg (hη_01 x).1 _)
          (Real.rpow_nonneg hψ'_pos.le _)) (norm_nonneg _)
        have hB : 0 ≤ B := mul_nonneg (mul_nonneg (by positivity)
          (div_nonneg (kmPsi_nonneg hδ _) (Real.rpow_nonneg hψ'_pos.le _))) (norm_nonneg _)
        have hY := young_p_absorb hp1 hA hB one_pos
        have hAp : A ^ p = term1 x := by
          dsimp only [A, term1, ηn]
          rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (hη_01 x).1 _)
              (Real.rpow_nonneg hψ'_pos.le _)) (norm_nonneg _),
            Real.mul_rpow (Real.rpow_nonneg (hη_01 x).1 _) (Real.rpow_nonneg hψ'_pos.le _),
            ← Real.rpow_mul (hη_01 x).1, ← Real.rpow_mul hψ'_pos.le,
            div_mul_cancel₀ _ hp0.ne', one_div_mul_cancel hp0.ne',
            Real.rpow_natCast, Real.rpow_one]
        have hBp : (2 * (p - 1) / 1) ^ (p - 1) * B ^ p ≤ term2 x := by
          rw [div_one]
          dsimp only [B, term2]
          rw [Real.mul_rpow (mul_nonneg (by positivity)
              (div_nonneg (kmPsi_nonneg hδ _) (Real.rpow_nonneg hψ'_pos.le _))) (norm_nonneg _),
            Real.mul_rpow (by positivity)
              (div_nonneg (kmPsi_nonneg hδ _) (Real.rpow_nonneg hψ'_pos.le _)),
            Real.div_rpow (kmPsi_nonneg hδ _) (Real.rpow_nonneg hψ'_pos.le _),
            ← Real.rpow_mul hψ'_pos.le, div_mul_cancel₀ _ hp0.ne']
          have hψ_bd := kmPsi_rpow_le_kmPsiDeriv (N := N) (l := l) (d := d) hp1 hpN hd (wk x)
          have hdiv_le : kmPsi l d δ (wk x) ^ p / kmPsiDeriv l d δ (wk x) ^ (p - 1) ≤
              Cψ * d ^ (p - 1) * max ((wk x - l) / d) 0 ^ s :=
            (div_le_iff₀ (Real.rpow_pos_of_pos hψ'_pos _)).mpr hψ_bd
          calc (2 * (p - 1)) ^ (p - 1) * (((n : ℝ) / p) ^ p *
                  (kmPsi l d δ (wk x) ^ p / kmPsiDeriv l d δ (wk x) ^ (p - 1)) *
                  ‖gradient η x‖ ^ p)
              ≤ (2 * (p - 1)) ^ (p - 1) * (((n : ℝ) / p) ^ p *
                  (Cψ * d ^ (p - 1) * max ((wk x - l) / d) 0 ^ s) *
                  ‖gradient η x‖ ^ p) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hdiv_le (by positivity))
                  (Real.rpow_nonneg (norm_nonneg _) _)) (by positivity)
            _ = _ := by ring
        have hAB_ge : |kmPsi l d δ (wk x) * ((n : ℝ) * η x ^ (n - 1)) *
            ⟪pLaplaceVec p (gk x), gradient η x⟫_ℝ| ≤ p * A ^ (p - 1) * B := by
          have hη_pow := rpow_nat_pred_le_ceil_div hp1 (hη_01 x).1 (hη_01 x).2
          have hAp1 : A ^ (p - 1) = (η x ^ ((n : ℝ) / p)) ^ (p - 1) *
              kmPsiDeriv l d δ (wk x) ^ ((p - 1) / p) * ‖gk x‖ ^ (p - 1) := by
            dsimp only [A]
            rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (hη_01 x).1 _)
                (Real.rpow_nonneg hψ'_pos.le _)) (norm_nonneg _),
              Real.mul_rpow (Real.rpow_nonneg (hη_01 x).1 _) (Real.rpow_nonneg hψ'_pos.le _),
              ← Real.rpow_mul hψ'_pos.le, one_div_mul_eq_div]
          have hprod_eq : p * A ^ (p - 1) * B =
              kmPsi l d δ (wk x) * ((n : ℝ) * (η x ^ ((n : ℝ) / p)) ^ (p - 1)) *
                (‖gk x‖ ^ (p - 1) * ‖gradient η x‖) := by
            rw [hAp1]; dsimp only [B]
            field_simp [hp0.ne', (Real.rpow_pos_of_pos hψ'_pos ((p - 1) / p)).ne']
          rw [hprod_eq, abs_mul,
            abs_of_nonneg (mul_nonneg (kmPsi_nonneg hδ _)
              (mul_nonneg hn_pos.le (pow_nonneg (hη_01 x).1 _)))]
          calc kmPsi l d δ (wk x) * ((n : ℝ) * η x ^ (n - 1)) *
                  |⟪pLaplaceVec p (gk x), gradient η x⟫_ℝ|
              ≤ kmPsi l d δ (wk x) * ((n : ℝ) * (η x ^ ((n : ℝ) / p)) ^ (p - 1)) *
                  (‖pLaplaceVec p (gk x)‖ * ‖gradient η x‖) :=
                mul_le_mul (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hη_pow hn_pos.le) (kmPsi_nonneg hδ _))
                  (abs_real_inner_le_norm _ _) (abs_nonneg _)
                  (mul_nonneg (kmPsi_nonneg hδ _)
                    (mul_nonneg hn_pos.le (Real.rpow_nonneg (Real.rpow_nonneg (hη_01 x).1 _) _)))
            _ = _ := by rw [norm_pLaplaceVec hp1]
        linarith [hAB_ge.trans hY]
    linarith [(abs_le.mp habs).1]
  have hcacc_real : ∫ x in Ω, term1 x ∂volume ≤
      2 * ((μ₀.restrict Ω).real (Metric.ball x₀ r) + ∫ x in Ω, ηn x ∂(lamPos k)) +
      2 * ∫ x in Ω, term2 x ∂volume := by
    have hint_sub : ∫ x in Ω, ((1 / 2) * term1 x - term2 x) ∂volume ≤
        ∫ x in Ω, ⟪pLaplaceVec p (gk x), gφ x⟫_ℝ ∂volume :=
      setIntegral_mono_on ((ht1_int.const_mul (1 / 2)).sub ht2_int) hinner_int hΩm hpw_young
    rw [integral_sub (ht1_int.const_mul (1 / 2)) ht2_int, integral_const_mul, hteq] at hint_sub
    linarith
  -- Convert `∫_Ω term2` to an `ℝ≥0∞` average of `((u - l)_+ / d)^s` on `B(x₀, r)`.
  have hwk_sub_le : ∀ᵐ x ∂volume,
      ENNReal.ofReal (max ((wk x - l) / d) 0) ≤
        (u x - (l : EReal)).toENNReal / ENNReal.ofReal d :=
    ae_ofReal_max_trunc_div_le hu_nn_all hk hd
  have ht2_enn : ENNReal.ofReal (2 * ∫ x in Ω, term2 x ∂volume) ≤
      ENNReal.ofReal (C_y * d ^ (p - 1) / r ^ p) *
        ∫⁻ x in Metric.ball x₀ r,
          ((u x - (l : EReal)).toENNReal / ENNReal.ofReal d) ^ s ∂volume := by
    have ht2_nn : ∀ x, 0 ≤ term2 x := fun x ↦ by
      dsimp only [term2]; have : 0 ≤ max ((wk x - l) / d) 0 := le_max_right _ _; positivity
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ofReal_integral_eq_lintegral_ofReal ht2_int (Eventually.of_forall ht2_nn)]
    rw [← lintegral_const_mul' (ENNReal.ofReal 2) _ ENNReal.ofReal_ne_top]
    have hpw2 : ∀ᵐ x ∂volume,
        ENNReal.ofReal 2 * ENNReal.ofReal (term2 x) ≤
          (Metric.ball x₀ r).indicator (fun y ↦
            ENNReal.ofReal (C_y * d ^ (p - 1) / r ^ p) *
              ((u y - (l : EReal)).toENNReal / ENNReal.ofReal d) ^ s) x := by
      filter_upwards [hwk_sub_le] with x hle
      by_cases hx : x ∈ Metric.ball x₀ r
      · rw [indicator_of_mem hx, ← ENNReal.ofReal_mul (by norm_num)]
        have hgr_le : ‖gradient η x‖ ^ p ≤ (2 * C_cut / r) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) (hη_grad_r x) hp0.le
        have hreal : 2 * term2 x ≤
            (C_y * d ^ (p - 1) / r ^ p) * max ((wk x - l) / d) 0 ^ s := by
          dsimp only [term2, C_y]
          calc 2 * ((2 * (p - 1)) ^ (p - 1) * ((n : ℝ) / p) ^ p * Cψ * d ^ (p - 1) *
                  max ((wk x - l) / d) 0 ^ s * ‖gradient η x‖ ^ p)
              ≤ 2 * ((2 * (p - 1)) ^ (p - 1) * ((n : ℝ) / p) ^ p * Cψ * d ^ (p - 1) *
                  max ((wk x - l) / d) 0 ^ s * (2 * C_cut / r) ^ p) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgr_le (by
                  have : 0 ≤ max ((wk x - l) / d) 0 := le_max_right _ _; positivity))
                  (by norm_num)
            _ = _ := by
                rw [Real.div_rpow (by positivity) hr.le]; ring
        calc ENNReal.ofReal (2 * term2 x)
            ≤ ENNReal.ofReal ((C_y * d ^ (p - 1) / r ^ p) * max ((wk x - l) / d) 0 ^ s) :=
              ENNReal.ofReal_le_ofReal hreal
          _ = ENNReal.ofReal (C_y * d ^ (p - 1) / r ^ p) *
                ENNReal.ofReal (max ((wk x - l) / d) 0) ^ s := by
              rw [ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) hs.le]
          _ ≤ ENNReal.ofReal (C_y * d ^ (p - 1) / r ^ p) *
                ((u x - (l : EReal)).toENNReal / ENNReal.ofReal d) ^ s :=
              mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hle hs.le)
      · rw [indicator_of_notMem hx]
        have hg0 : gradient η x = 0 := by
          rw [gradient, image_eq_zero_of_notMem_tsupport fun h ↦
            hx (hη_B (tsupport_fderiv_subset ℝ h)), map_zero]
        simp [term2, hg0, Real.zero_rpow hp0.ne']
    calc ∫⁻ x in Ω, ENNReal.ofReal 2 * ENNReal.ofReal (term2 x) ∂volume
        ≤ ∫⁻ x, ENNReal.ofReal 2 * ENNReal.ofReal (term2 x) ∂volume :=
          setLIntegral_le_lintegral Ω _
      _ ≤ ∫⁻ x, (Metric.ball x₀ r).indicator (fun y ↦
            ENNReal.ofReal (C_y * d ^ (p - 1) / r ^ p) *
              ((u y - (l : EReal)).toENNReal / ENNReal.ofReal d) ^ s) x ∂volume :=
          lintegral_mono_ae hpw2
      _ = ∫⁻ x in Metric.ball x₀ r,
            ENNReal.ofReal (C_y * d ^ (p - 1) / r ^ p) *
              ((u x - (l : EReal)).toENNReal / ENNReal.ofReal d) ^ s ∂volume :=
          lintegral_indicator Metric.isOpen_ball.measurableSet _
      _ = ENNReal.ofReal (C_y * d ^ (p - 1) / r ^ p) *
            ∫⁻ x in Metric.ball x₀ r,
              ((u x - (l : EReal)).toENNReal / ENNReal.ofReal d) ^ s ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hcacc_enn : ∫⁻ x in Ω, ENNReal.ofReal (term1 x) ∂volume ≤
      ENNReal.ofReal 2 * ENNReal.ofReal ((μ₀.restrict Ω).real (Metric.ball x₀ r) +
        ∫ x in Ω, ηn x ∂(lamPos k)) +
      ENNReal.ofReal (C_y * d ^ (p - 1) / r ^ p) *
        ∫⁻ x in Metric.ball x₀ r,
          ((u x - (l : EReal)).toENNReal / ENNReal.ofReal d) ^ s ∂volume := by
    have ht1_nn : ∀ x, 0 ≤ term1 x := fun x ↦
      mul_nonneg (mul_nonneg (hηn_01 x).1 (kmPsiDeriv_nonneg hd hδ _))
        (Real.rpow_nonneg (norm_nonneg _) _)
    have hμ_nn : 0 ≤ (μ₀.restrict Ω).real (Metric.ball x₀ r) + ∫ x in Ω, ηn x ∂(lamPos k) :=
      add_nonneg ENNReal.toReal_nonneg (integral_nonneg fun x ↦ (hηn_01 x).1)
    have ht2_int_nn : 0 ≤ 2 * ∫ x in Ω, term2 x ∂volume :=
      mul_nonneg (by norm_num) (integral_nonneg fun x ↦ by
        dsimp only [term2]; have : 0 ≤ max ((wk x - l) / d) 0 := le_max_right _ _; positivity)
    rw [← ofReal_integral_eq_lintegral_ofReal ht1_int (Eventually.of_forall ht1_nn)]
    calc ENNReal.ofReal (∫ x in Ω, term1 x ∂volume)
        ≤ ENNReal.ofReal (2 * ((μ₀.restrict Ω).real (Metric.ball x₀ r) +
              ∫ x in Ω, ηn x ∂(lamPos k)) + 2 * ∫ x in Ω, term2 x ∂volume) :=
          ENNReal.ofReal_le_ofReal hcacc_real
      _ = ENNReal.ofReal 2 * ENNReal.ofReal ((μ₀.restrict Ω).real (Metric.ball x₀ r) +
            ∫ x in Ω, ηn x ∂(lamPos k)) +
          ENNReal.ofReal (2 * ∫ x in Ω, term2 x ∂volume) := by
          rw [ENNReal.ofReal_add (by positivity) ht2_int_nn, ENNReal.ofReal_mul (by norm_num)]
      _ ≤ _ := add_le_add le_rfl ht2_enn
  exact hcacc_enn

private theorem km_step_sobolev_k [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ))
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩm : MeasurableSet Ω)
    {μ μ₀ μs : Measure (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → EReal}
    {gradU : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {gradTrunc : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {lamPos : ℝ → Measure (EuclideanSpace ℝ (Fin N))}
    (hsol : CleanRenormalizedSol p Ω μ μ₀ μs u gradU gradTrunc lamPos)
    {x₀ : EuclideanSpace ℝ (Fin N)} {r l d k C_cut C_sob : ℝ}
    (hr : 0 < r) (hl : 0 ≤ l) (hd : 0 < d) (hk : 0 < k) (hC_cut : 0 < C_cut) (hC_sob : 0 < C_sob)
    (hsob : ∀ {Ω' : Set (EuclideanSpace ℝ (Fin N))}, MeasurableSet Ω' →
      ∀ {x₀' : EuclideanSpace ℝ (Fin N)} {r' : ℝ}, 0 < r' →
        ∀ {w : EuclideanSpace ℝ (Fin N) → ℝ}
          {gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)},
          HasWeakDirichletGrad p Ω' w gw →
          ∀ {η' : EuclideanSpace ℝ (Fin N) → ℝ}, ContDiff ℝ 1 η' → HasCompactSupport η' →
            tsupport η' ⊆ Metric.ball x₀' r' →
            (⨍⁻ x in Metric.ball x₀' r', ‖η' x * w x‖ₑ ^ (sobolevGain N p * p) ∂volume) ^
              (1 / (sobolevGain N p * p)) ≤
              ENNReal.ofReal (C_sob * r') *
                (⨍⁻ x in Metric.ball x₀' r',
                  ‖Ω'.indicator (fun x ↦ η' x • gw x + w x • gradient η' x) x‖ₑ ^ p ∂volume) ^
                  (1 / p))
    {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη_cd : ContDiff ℝ 1 η) (hη_c : HasCompactSupport η)
    (hη_01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hη_B : tsupport η ⊆ Metric.ball x₀ r)
    (hη_grad_r : ∀ x, ‖gradient η x‖ ≤ 2 * C_cut / r)
    (hu_nn_all : ∀ᵐ x ∂volume, (0 : EReal) ≤ u x)
    (hcacc_enn : ∫⁻ x in Ω, ENNReal.ofReal
        (η x ^ Nat.ceil p * kmPsiDeriv l d (kmDelta N p) (symmTruncEReal k (u x)) *
          ‖gradTrunc k x‖ ^ p) ∂volume ≤
      ENNReal.ofReal 2 * ENNReal.ofReal ((μ₀.restrict Ω).real (Metric.ball x₀ r) +
        ∫ x in Ω, η x ^ Nat.ceil p ∂(lamPos k)) +
      ENNReal.ofReal
        (2 * (2 * (p - 1)) ^ (p - 1) * ((Nat.ceil p : ℝ) / p) ^ p *
          (max (kmDelta N p / 2 ^ p) (kmDelta N p ^ (1 - p)) *
            2 ^ ((kmDelta N p / 2 + 1) * (p - 1))) *
          (2 * C_cut) ^ p * d ^ (p - 1) / r ^ p) *
        ∫⁻ x in Metric.ball x₀ r,
          ((u x - (l : EReal)).toENNReal / ENNReal.ofReal d) ^ (kmExpS N p) ∂volume) :
    let κ : ℝ := sobolevGain N p
    let δ : ℝ := kmDelta N p
    let s : ℝ := kmExpS N p
    let γ : ℝ := kmGamma N p
    let n : ℕ := Nat.ceil p
    let volU : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)
    let Cψ : ℝ := max (δ / 2 ^ p) (δ ^ (1 - p)) * 2 ^ ((δ / 2 + 1) * (p - 1))
    let Cg : ℝ := max ((γ / 2) ^ p) (2 ^ (γ * p / 2))
    let C_y : ℝ := 2 * (2 * (p - 1)) ^ (p - 1) * ((n : ℝ) / p) ^ p * Cψ * (2 * C_cut) ^ p
    let C_m1 : ℝ := (2 ^ p * C_sob ^ p) * (γ ^ p / δ) * (2 / volU)
    let C_s1 : ℝ := (2 ^ p * C_sob ^ p) *
      ((γ ^ p / δ) * C_y + Cg * ((n : ℝ) * (2 * C_cut)) ^ p)
    (⨍⁻ x in Metric.ball x₀ r,
        ‖η x ^ n * kmG l d γ (symmTruncEReal k (u x))‖ₑ ^ (κ * p) ∂volume) ^ (1 / κ) ≤
      ENNReal.ofReal (C_m1 * r ^ (p - (N : ℝ)) / d ^ (p - 1)) *
        ENNReal.ofReal ((μ₀.restrict Ω).real (Metric.ball x₀ r) +
          ∫ x in Ω, η x ^ n ∂(lamPos k)) +
      ENNReal.ofReal C_s1 *
        ⨍⁻ x in Metric.ball x₀ r,
          ((u x - (l : EReal)).toENNReal / ENNReal.ofReal d) ^ s ∂volume := by
  intro κ δ s γ n volU Cψ Cg C_y C_m1 C_s1
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hκ1 : 1 < κ := one_lt_sobolevGain hp1 hpN
  have hκ0 : 0 < κ := zero_lt_one.trans hκ1
  have hδ : 0 < δ := kmDelta_pos hp1 hpN
  have hs : 0 < s := kmExpS_pos hp1 hpN
  have hγ0 : 0 < γ := kmGamma_pos hp1 hpN
  have hγ1 : γ < 1 := kmGamma_lt_one hp1 hpN
  have hn2 : 2 ≤ n := two_le_ceil_of_one_lt hp1
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hvolU : 0 < volU :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hCψ : 0 < Cψ := mul_pos (lt_of_lt_of_le (by positivity) (le_max_left _ _)) (by positivity)
  have hCg : 0 < Cg := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hCy : 0 < C_y := by positivity
  set ηn : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ η x ^ n
  have hηn_cd : ContDiff ℝ 1 ηn := hη_cd.pow n
  have hηn_c : HasCompactSupport ηn := hasCompactSupport_pow_of_ne_zero hη_c hn0
  have hηn_B : tsupport ηn ⊆ Metric.ball x₀ r := (tsupport_pow_le hn0).trans hη_B
  have hηn_01 : ∀ x, 0 ≤ ηn x ∧ ηn x ≤ 1 := fun x ↦
    ⟨pow_nonneg (hη_01 x).1 n, pow_le_one₀ (hη_01 x).1 (hη_01 x).2⟩
  have hηn_grad_le : ∀ x, ‖gradient ηn x‖ ≤ (n : ℝ) * (2 * C_cut / r) :=
    gradient_pow_norm_le hη_cd hη_01 hη_grad_r
  set wk : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ symmTruncEReal k (u x)
  set gk : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := gradTrunc k
  have hwk_wdg : HasWeakDirichletGrad p Ω wk gk := hsol.gradTrunc_wdg k hk
  set term1 : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    ηn x * kmPsiDeriv l d δ (wk x) * ‖gk x‖ ^ p
  have hwk_sub_le : ∀ᵐ x ∂volume,
      ENNReal.ofReal (max ((wk x - l) / d) 0) ≤
        (u x - (l : EReal)).toENNReal / ENNReal.ofReal d :=
    ae_ofReal_max_trunc_div_le hu_nn_all hk hd
  -- (b) Apply `sobolev_ball_mul_cutoff` to `ηn * (kmG l d γ ∘ wk)`.
  set gw : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ kmG l d γ (wk x)
  set ggw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    Ω.indicator fun x ↦ deriv (kmG l d γ) (wk x) • gk x
  have hgw_wdg : HasWeakDirichletGrad p Ω gw ggw :=
    hwk_wdg.comp_contDiff hp1.le hΩm (contDiff_kmG hd) (kmG_zero_of_nonneg hl)
      (by positivity) (abs_deriv_kmG_le hd hγ0 hγ1)
  have hsob_bd := hsob hΩm hr hgw_wdg hηn_cd hηn_c hηn_B
  have hsob_p := ENNReal.rpow_le_rpow hsob_bd hp0.le
  rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_pos (by positivity)] at hsob_p
  have hexp_simpl : 1 / (κ * p) * p = 1 / κ := by field_simp [hκ0.ne', hp0.ne']
  rw [hexp_simpl] at hsob_p
  -- Bound the RHS gradient integral of `hsob_p` by the Caccioppoli term + `z^s` term.
  have hgrad_pw : ∀ᵐ x ∂volume,
      ‖Ω.indicator (fun y ↦ ηn y • ggw y + gw y • gradient ηn y) x‖ₑ ^ p ≤
        ENNReal.ofReal (2 ^ p * (γ ^ p / (δ * d ^ (p - 1)))) *
          Ω.indicator (fun y ↦ ENNReal.ofReal (term1 y)) x +
        ENNReal.ofReal (2 ^ p * Cg * ((n : ℝ) * (2 * C_cut / r)) ^ p) *
          ((u x - (l : EReal)).toENNReal / ENNReal.ofReal d) ^ s := by
    filter_upwards [hwk_sub_le] with x hle
    by_cases hxΩ : x ∈ Ω
    · rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ]
      have hggwx : ggw x = kmGDeriv l d γ (wk x) • gk x := by
        dsimp only [ggw]; rw [indicator_of_mem hxΩ, deriv_kmG hd]
      rw [hggwx, smul_smul]
      have hnorm_sum : ‖(ηn x * kmGDeriv l d γ (wk x)) • gk x + gw x • gradient ηn x‖ ^ p ≤
          2 ^ p * ((ηn x * |kmGDeriv l d γ (wk x)| * ‖gk x‖) ^ p +
            (gw x * ‖gradient ηn x‖) ^ p) := by
        have h1 : ‖(ηn x * kmGDeriv l d γ (wk x)) • gk x + gw x • gradient ηn x‖ ≤
            ηn x * |kmGDeriv l d γ (wk x)| * ‖gk x‖ + gw x * ‖gradient ηn x‖ := by
          calc _ ≤ ‖(ηn x * kmGDeriv l d γ (wk x)) • gk x‖ + ‖gw x • gradient ηn x‖ :=
                norm_add_le _ _
            _ = |ηn x * kmGDeriv l d γ (wk x)| * ‖gk x‖ + |gw x| * ‖gradient ηn x‖ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
            _ = ηn x * |kmGDeriv l d γ (wk x)| * ‖gk x‖ + gw x * ‖gradient ηn x‖ := by
                rw [abs_mul, abs_of_nonneg (hηn_01 x).1, abs_of_nonneg (kmG_nonneg hγ0 _)]
        calc ‖(ηn x * kmGDeriv l d γ (wk x)) • gk x + gw x • gradient ηn x‖ ^ p
            ≤ (ηn x * |kmGDeriv l d γ (wk x)| * ‖gk x‖ + gw x * ‖gradient ηn x‖) ^ p :=
              Real.rpow_le_rpow (norm_nonneg _) h1 hp0.le
          _ ≤ 2 ^ p * ((ηn x * |kmGDeriv l d γ (wk x)| * ‖gk x‖) ^ p +
                (gw x * ‖gradient ηn x‖) ^ p) :=
              rpow_add_le_two_rpow hp0.le
                (mul_nonneg (mul_nonneg (hηn_01 x).1 (abs_nonneg _)) (norm_nonneg _))
                (mul_nonneg (kmG_nonneg hγ0 _) (norm_nonneg _))
      have ht1_le : (ηn x * |kmGDeriv l d γ (wk x)| * ‖gk x‖) ^ p ≤
          (γ ^ p / (δ * d ^ (p - 1))) * term1 x := by
        rw [Real.mul_rpow (mul_nonneg (hηn_01 x).1 (abs_nonneg _)) (norm_nonneg _),
          Real.mul_rpow (hηn_01 x).1 (abs_nonneg _)]
        have hηp : ηn x ^ p ≤ ηn x :=
          Real.rpow_le_self_of_le_one (hηn_01 x).1 (hηn_01 x).2 hp1.le
        have hg'_le := kmGDeriv_rpow_le_kmPsiDeriv (N := N) (l := l) (d := d) hp1 hpN hd (wk x)
        dsimp only [term1]
        calc ηn x ^ p * |kmGDeriv l d γ (wk x)| ^ p * ‖gk x‖ ^ p
            ≤ ηn x * ((γ ^ p / (δ * d ^ (p - 1))) * kmPsiDeriv l d δ (wk x)) * ‖gk x‖ ^ p :=
              mul_le_mul_of_nonneg_right (mul_le_mul hηp hg'_le (by positivity) (hηn_01 x).1)
                (Real.rpow_nonneg (norm_nonneg _) _)
          _ = _ := by ring
      have ht2_le : (gw x * ‖gradient ηn x‖) ^ p ≤
          Cg * ((n : ℝ) * (2 * C_cut / r)) ^ p * max ((wk x - l) / d) 0 ^ s := by
        rw [Real.mul_rpow (kmG_nonneg hγ0 _) (norm_nonneg _)]
        have hgw_bd := kmG_rpow_le_max_rpow (N := N) (l := l) (d := d) hp1 hpN hd (wk x)
        have hgr_bd : ‖gradient ηn x‖ ^ p ≤ ((n : ℝ) * (2 * C_cut / r)) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) (hηn_grad_le x) hp0.le
        calc gw x ^ p * ‖gradient ηn x‖ ^ p
            ≤ (Cg * max ((wk x - l) / d) 0 ^ s) * ((n : ℝ) * (2 * C_cut / r)) ^ p :=
              mul_le_mul hgw_bd hgr_bd (Real.rpow_nonneg (norm_nonneg _) _)
                (by have : 0 ≤ max ((wk x - l) / d) 0 := le_max_right _ _; positivity)
          _ = _ := by ring
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
      have htot_real : ‖(ηn x * kmGDeriv l d γ (wk x)) • gk x + gw x • gradient ηn x‖ ^ p ≤
          (2 ^ p * (γ ^ p / (δ * d ^ (p - 1)))) * term1 x +
          (2 ^ p * Cg * ((n : ℝ) * (2 * C_cut / r)) ^ p) * max ((wk x - l) / d) 0 ^ s := by
        calc _ ≤ 2 ^ p * ((γ ^ p / (δ * d ^ (p - 1))) * term1 x +
                  Cg * ((n : ℝ) * (2 * C_cut / r)) ^ p * max ((wk x - l) / d) 0 ^ s) :=
              hnorm_sum.trans
                (mul_le_mul_of_nonneg_left (add_le_add ht1_le ht2_le) (by positivity))
          _ = _ := by ring
      have ht1_nn : 0 ≤ term1 x :=
        mul_nonneg (mul_nonneg (hηn_01 x).1 (kmPsiDeriv_nonneg hd hδ _))
          (Real.rpow_nonneg (norm_nonneg _) _)
      calc ENNReal.ofReal (‖(ηn x * kmGDeriv l d γ (wk x)) • gk x + gw x • gradient ηn x‖ ^ p)
          ≤ ENNReal.ofReal ((2 ^ p * (γ ^ p / (δ * d ^ (p - 1)))) * term1 x +
              (2 ^ p * Cg * ((n : ℝ) * (2 * C_cut / r)) ^ p) * max ((wk x - l) / d) 0 ^ s) :=
            ENNReal.ofReal_le_ofReal htot_real
        _ = ENNReal.ofReal (2 ^ p * (γ ^ p / (δ * d ^ (p - 1)))) * ENNReal.ofReal (term1 x) +
            ENNReal.ofReal (2 ^ p * Cg * ((n : ℝ) * (2 * C_cut / r)) ^ p) *
              ENNReal.ofReal (max ((wk x - l) / d) 0) ^ s := by
            rw [ENNReal.ofReal_add (by positivity) (by
                have : 0 ≤ max ((wk x - l) / d) 0 := le_max_right _ _; positivity)]
            congr 1
            · exact ENNReal.ofReal_mul (by positivity)
            · rw [ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) hs.le]
        _ ≤ _ := add_le_add le_rfl (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hle hs.le))
    · rw [indicator_of_notMem hxΩ, indicator_of_notMem hxΩ, eNorm_zero,
        ENNReal.zero_rpow_of_pos hp0]
      exact zero_le
  -- Integrate `hgrad_pw` over `B(x₀, r)` and combine with `hcacc_enn`.
  set I_s : ℝ≥0∞ := ∫⁻ x in Metric.ball x₀ r,
    ((u x - (l : EReal)).toENNReal / ENNReal.ofReal d) ^ s ∂volume
  set M_k : ℝ≥0∞ := ENNReal.ofReal ((μ₀.restrict Ω).real (Metric.ball x₀ r) +
    ∫ x in Ω, ηn x ∂(lamPos k))
  have hvol_eq : volume (Metric.ball x₀ r) = ENNReal.ofReal (volU * r ^ N) := by
    rw [volume_ball_eq_ofReal_pow x₀ hr, ENNReal.ofReal_mul hvolU.le]
    dsimp only [volU, Measure.real]
    rw [ENNReal.ofReal_toReal measure_ball_lt_top.ne, mul_comm]
  have hgrad_int : ∫⁻ x in Metric.ball x₀ r,
      ‖Ω.indicator (fun y ↦ ηn y • ggw y + gw y • gradient ηn y) x‖ₑ ^ p ∂volume ≤
      ENNReal.ofReal (2 ^ p * (γ ^ p / (δ * d ^ (p - 1))) * 2) * M_k +
      ENNReal.ofReal ((2 ^ p * (γ ^ p / δ) * C_y +
          2 ^ p * Cg * ((n : ℝ) * (2 * C_cut)) ^ p) / r ^ p) * I_s := by
    have h1 := lintegral_mono_ae (ae_restrict_of_ae (s := Metric.ball x₀ r) hgrad_pw)
    have hmeas2 : AEMeasurable
        (fun x ↦ ENNReal.ofReal (2 ^ p * Cg * ((n : ℝ) * (2 * C_cut / r)) ^ p) *
          ((u x - (l : EReal)).toENNReal / ENNReal.ofReal d) ^ s)
        (volume.restrict (Metric.ball x₀ r)) :=
      (((((hsol.u_meas.sub measurable_const).ereal_toENNReal).div_const _).pow_const
        s).const_mul _).aemeasurable
    rw [lintegral_add_right' _ hmeas2,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
    have h2 : ∫⁻ x in Metric.ball x₀ r, Ω.indicator (fun y ↦ ENNReal.ofReal (term1 y)) x ∂volume ≤
        ∫⁻ x in Ω, ENNReal.ofReal (term1 x) ∂volume := by
      calc ∫⁻ x in Metric.ball x₀ r, Ω.indicator (fun y ↦ ENNReal.ofReal (term1 y)) x ∂volume
          ≤ ∫⁻ x, Ω.indicator (fun y ↦ ENNReal.ofReal (term1 y)) x ∂volume :=
            setLIntegral_le_lintegral (Metric.ball x₀ r) _
        _ = ∫⁻ x in Ω, ENNReal.ofReal (term1 x) ∂volume := lintegral_indicator hΩm _
    have hcomb := h1.trans (add_le_add (mul_le_mul' le_rfl (h2.trans hcacc_enn)) le_rfl)
    refine hcomb.trans_eq ?_
    rw [mul_add, ← mul_assoc, ← mul_assoc, add_assoc, ← add_mul]
    congr 1
    · congr 1
      exact (ENNReal.ofReal_mul (by positivity)).symm
    · congr 1
      rw [← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      change 2 ^ p * (γ ^ p / (δ * d ^ (p - 1))) * (C_y * d ^ (p - 1) / r ^ p) +
        2 ^ p * Cg * ((n : ℝ) * (2 * C_cut / r)) ^ p = _
      have hdiv : ((n : ℝ) * (2 * C_cut / r)) ^ p =
          ((n : ℝ) * (2 * C_cut)) ^ p / r ^ p := by
        rw [← mul_div_assoc, Real.div_rpow (by positivity) hr.le]
      rw [hdiv]
      field_simp [hδ.ne', (Real.rpow_pos_of_pos hd (p - 1)).ne',
        (Real.rpow_pos_of_pos hr p).ne']
  -- Divide by `volume (B(x₀, r))` and multiply by `(C_sob * r)^p`.
  have hvol_pos : volume (Metric.ball x₀ r) ≠ 0 := (measure_ball_pos volume x₀ hr).ne'
  have hvol_top : volume (Metric.ball x₀ r) ≠ ⊤ := measure_ball_lt_top.ne
  have havg_bd : ENNReal.ofReal ((C_sob * r) ^ p) *
      (⨍⁻ x in Metric.ball x₀ r,
        ‖Ω.indicator (fun y ↦ ηn y • ggw y + gw y • gradient ηn y) x‖ₑ ^ p ∂volume) ≤
      ENNReal.ofReal (C_m1 * r ^ (p - (N : ℝ)) / d ^ (p - 1)) * M_k +
      ENNReal.ofReal C_s1 * (I_s / volume (Metric.ball x₀ r)) := by
    rw [setLAverage_eq]
    calc ENNReal.ofReal ((C_sob * r) ^ p) *
            ((∫⁻ x in Metric.ball x₀ r,
              ‖Ω.indicator (fun y ↦ ηn y • ggw y + gw y • gradient ηn y) x‖ₑ ^ p ∂volume) /
              volume (Metric.ball x₀ r))
        ≤ ENNReal.ofReal ((C_sob * r) ^ p) *
            ((ENNReal.ofReal (2 ^ p * (γ ^ p / (δ * d ^ (p - 1))) * 2) * M_k +
              ENNReal.ofReal ((2 ^ p * (γ ^ p / δ) * C_y +
                2 ^ p * Cg * ((n : ℝ) * (2 * C_cut)) ^ p) / r ^ p) * I_s) /
              volume (Metric.ball x₀ r)) :=
          mul_le_mul' le_rfl (ENNReal.div_le_div_right hgrad_int _)
      _ = (ENNReal.ofReal ((C_sob * r) ^ p) *
            ENNReal.ofReal (2 ^ p * (γ ^ p / (δ * d ^ (p - 1))) * 2) /
            volume (Metric.ball x₀ r)) * M_k +
          (ENNReal.ofReal ((C_sob * r) ^ p) *
            ENNReal.ofReal ((2 ^ p * (γ ^ p / δ) * C_y +
              2 ^ p * Cg * ((n : ℝ) * (2 * C_cut)) ^ p) / r ^ p)) *
            (I_s / volume (Metric.ball x₀ r)) := by
          rw [ENNReal.add_div, mul_add]
          congr 1 <;> simp only [ENNReal.div_eq_inv_mul] <;> ring
      _ = ENNReal.ofReal (C_m1 * r ^ (p - (N : ℝ)) / d ^ (p - 1)) * M_k +
          ENNReal.ofReal C_s1 * (I_s / volume (Metric.ball x₀ r)) := by
          congr 1
          · congr 1
            rw [hvol_eq, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_div_of_pos (by positivity)]
            congr 1
            rw [Real.mul_rpow hC_sob.le hr.le, Real.rpow_sub hr, Real.rpow_natCast]
            dsimp only [C_m1]
            field_simp [hvolU.ne', hδ.ne', (pow_pos hr N).ne',
              (Real.rpow_pos_of_pos hd (p - 1)).ne']
          · congr 1
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [Real.mul_rpow hC_sob.le hr.le]
            dsimp only [C_s1]
            field_simp [hδ.ne', (Real.rpow_pos_of_pos hr p).ne']
  have hIs_eq : I_s / volume (Metric.ball x₀ r) =
      ⨍⁻ x in Metric.ball x₀ r,
        ((u x - (l : EReal)).toENNReal / ENNReal.ofReal d) ^ s ∂volume :=
    (setLAverage_eq _ _ _).symm
  rw [hIs_eq] at havg_bd
  exact hsob_p.trans havg_bd

/-- **Single-step Kilpeläinen–Malý Caccioppoli–Sobolev inequality**: for `N ≥ 1` and `1 < p ≤ N`,
there exists `C_KM > 0` depending only on `N` and `p` such that for every open `Ω`, Borel measure
`μ`, clean nonnegative renormalized `p`-Laplace solution `u`, arbitrary ball
`B(x₀, r)` with `r > 0` (without requiring `B(x₀, r) ⊆ Ω`), `l ≥ 0`, and `d > 0`, the scaled
`L^{kmExpS}` excess of `u - (l + d)` on `B(x₀, r / 2)` raised to `p - 1 - kmDelta N p` is bounded
by `C_KM` times the sum of `(μ|_Ω)(B(x₀, r)) r^{p - N} / d^{p - 1}` and the `kmExpS`-th power of
the scaled `L^{kmExpS}` excess of `u - l` on `B(x₀, r)`. -/
theorem exists_km_step_const [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    ∃ C_KM : ℝ, 0 < C_KM ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin N))}, IsOpen Ω →
        ∀ {μ μ₀ μs : Measure (EuclideanSpace ℝ (Fin N))}
          {u : EuclideanSpace ℝ (Fin N) → EReal}
          {gradU : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
          {gradTrunc : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
          {lamPos : ℝ → Measure (EuclideanSpace ℝ (Fin N))},
          CleanRenormalizedSol p Ω μ μ₀ μs u gradU gradTrunc lamPos →
          ∀ {x₀ : EuclideanSpace ℝ (Fin N)} {r l d : ℝ},
            0 < r → 0 ≤ l → 0 < d →
              ((⨍⁻ x in Metric.ball x₀ (r / 2),
                    (u x - ((l + d : ℝ) : EReal)).toENNReal ^ kmExpS N p ∂volume) ^
                  (1 / kmExpS N p) / ENNReal.ofReal d) ^ (p - 1 - kmDelta N p) ≤
                ENNReal.ofReal C_KM *
                  ((((μ.restrict Ω) (Metric.ball x₀ r) *
                      ENNReal.ofReal (r ^ (p - (N : ℝ)))) /
                      ENNReal.ofReal (d ^ (p - 1))) +
                    ((⨍⁻ x in Metric.ball x₀ r,
                        (u x - (l : EReal)).toENNReal ^ kmExpS N p ∂volume) ^
                      (1 / kmExpS N p) / ENNReal.ofReal d) ^ kmExpS N p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  set κ : ℝ := sobolevGain N p
  have hκ1 : 1 < κ := one_lt_sobolevGain hp1 hpN
  have hκ0 : 0 < κ := zero_lt_one.trans hκ1
  set δ : ℝ := kmDelta N p
  have hδ : 0 < δ := kmDelta_pos hp1 hpN
  have hrem : 0 < p - 1 - δ := sub_one_sub_kmDelta_pos hp1 hpN
  set s : ℝ := kmExpS N p
  have hs : 0 < s := kmExpS_pos hp1 hpN
  set γ : ℝ := kmGamma N p
  have hγ0 : 0 < γ := kmGamma_pos hp1 hpN
  have hγ1 : γ < 1 := kmGamma_lt_one hp1 hpN
  have hγp : γ * p = p - 1 - δ := kmGamma_mul_eq N hp1
  set q : ℝ := kmExpQ N p
  have hq : 0 < q := kmExpQ_pos hp1 hpN
  have hsq : s < q := kmExpS_lt_kmExpQ hp1 hpN
  have hq_eq : q = κ * γ * p := by
    rw [show q = κ * (p - 1 - δ) from kmExpQ_def N p, mul_assoc, hγp]
  set n : ℕ := Nat.ceil p
  have hn0 : n ≠ 0 := by have := two_le_ceil_of_one_lt hp1; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  obtain ⟨C_cut, hC_cut, hcut⟩ := exists_smooth_radial_cutoff N
  obtain ⟨C_sob, hC_sob, hsob⟩ := sobolev_ball_mul_cutoff (N := N) hp1 hpN
  set volU : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hvolU : 0 < volU :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  set Cψ : ℝ := max (δ / 2 ^ p) (δ ^ (1 - p)) * 2 ^ ((δ / 2 + 1) * (p - 1))
  have hCψ : 0 < Cψ := mul_pos (lt_of_lt_of_le (by positivity) (le_max_left _ _)) (by positivity)
  set Cg : ℝ := max ((γ / 2) ^ p) (2 ^ (γ * p / 2))
  have hCg : 0 < Cg := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have h1m_pos : 0 < 1 - (2 : ℝ) ^ (-γ / 2) := by
    have : (2 : ℝ) ^ (-γ / 2) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    linarith
  -- Assemble all structural constants depending solely on `N` and `p`.
  set C_y : ℝ := 2 * (2 * (p - 1)) ^ (p - 1) * ((n : ℝ) / p) ^ p * Cψ * (2 * C_cut) ^ p
  have hCy : 0 < C_y := by positivity
  set C_m1 : ℝ := (2 ^ p * C_sob ^ p) * (γ ^ p / δ) * (2 / volU)
  set C_s1 : ℝ := (2 ^ p * C_sob ^ p) *
    ((γ ^ p / δ) * C_y + Cg * ((n : ℝ) * (2 * C_cut)) ^ p)
  have hCm1 : 0 < C_m1 := by positivity
  have hCs1 : 0 < C_s1 := by positivity
  set C_L : ℝ := (1 - (2 : ℝ) ^ (-γ / 2)) ^ (-p) * (2 : ℝ) ^ ((N : ℝ) / κ)
  have hCL : 0 < C_L := by positivity
  set C_KM : ℝ := C_L * max C_m1 C_s1
  have hCKM : 0 < C_KM := by positivity
  refine ⟨C_KM, hCKM, fun {Ω} hΩ {μ μ₀ μs} {u gradU gradTrunc lamPos} hsol {x₀ r l d}
      hr hl hd ↦ ?_⟩
  have hΩm : MeasurableSet Ω := hΩ.measurableSet
  -- Radial cutoff `η ∈ C^∞_c(B(x₀, r))` with `η = 1` on `closedBall x₀ (r / 2)`.
  obtain ⟨η, hη_sm, hη_c, hη_01, hη_one, hη_B, hη_grad⟩ :=
    hcut x₀ (by positivity : (0 : ℝ) ≤ r / 2) (by linarith : r / 2 < r)
  have hη_cd : ContDiff ℝ 1 η := hη_sm.of_le (by simp)
  have hη_grad_r : ∀ x, ‖gradient η x‖ ≤ 2 * C_cut / r := fun x ↦ by
    have h := hη_grad x
    have heq : r - r / 2 = r / 2 := by ring
    rw [heq, div_div_eq_mul_div, mul_comm C_cut 2] at h
    exact h
  set ηn : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ η x ^ n
  have hηn_cd : ContDiff ℝ 1 ηn := hη_cd.pow n
  have hηn_B : tsupport ηn ⊆ Metric.ball x₀ r := (tsupport_pow_le hn0).trans hη_B
  have hηn_01 : ∀ x, 0 ≤ ηn x ∧ ηn x ≤ 1 := fun x ↦
    ⟨pow_nonneg (hη_01 x).1 n, pow_le_one₀ (hη_01 x).1 (hη_01 x).2⟩
  -- Nonnegativity of `u` a.e. on all of `ℝ^N`.
  have hu_nn_all : ∀ᵐ x ∂volume, (0 : EReal) ≤ u x := by
    have h1 := hsol.u_nonneg_vol
    rw [ae_restrict_iff' hΩm] at h1
    filter_upwards [h1] with x hx
    by_cases hxΩ : x ∈ Ω
    · exact hx hxΩ
    · rw [hsol.u_compl x hxΩ]
  -- Fixed-`k` Sobolev + Caccioppoli bound for any `k > 0`.
  have hstep_k : ∀ k : ℝ, 0 < k →
      (⨍⁻ x in Metric.ball x₀ r,
          ‖ηn x * kmG l d γ (symmTruncEReal k (u x))‖ₑ ^ (κ * p) ∂volume) ^ (1 / κ) ≤
        ENNReal.ofReal (C_m1 * r ^ (p - (N : ℝ)) / d ^ (p - 1)) *
          ENNReal.ofReal ((μ₀.restrict Ω).real (Metric.ball x₀ r) +
            ∫ x in Ω, ηn x ∂(lamPos k)) +
        ENNReal.ofReal C_s1 *
          ⨍⁻ x in Metric.ball x₀ r,
            ((u x - (l : EReal)).toENNReal / ENNReal.ofReal d) ^ s ∂volume := fun k hk ↦
    km_step_sobolev_k hp1 hpN hΩm hsol hr hl hd hk hC_cut hC_sob hsob hη_cd hη_c hη_01 hη_B
      hη_grad_r hu_nn_all
      (km_step_caccioppoli_k hp1 hpN hΩ hsol hr hl hd hk hC_cut hη_cd hη_01 hη_B hη_grad_r
        hu_nn_all)
  -- Pass from `B(x₀, r)` to `B(x₀, r / 2)` and from `k_j = l + d + j + 1 → ∞`!
  set fseq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ≥0∞ := fun j x ↦
    ENNReal.ofReal (max (symmTruncEReal (l + d + (j : ℝ) + 1) (u x) - (l + d)) 0 / d) ^ q
  have hBall_sub : Metric.ball x₀ (r / 2) ⊆ Metric.ball x₀ r :=
    Metric.ball_subset_ball (by linarith)
  have hstep_j : ∀ j : ℕ,
      (⨍⁻ x in Metric.ball x₀ (r / 2), fseq j x ∂volume) ^ (1 / κ) ≤
        ENNReal.ofReal C_L *
          (ENNReal.ofReal (C_m1 * r ^ (p - (N : ℝ)) / d ^ (p - 1)) *
            ENNReal.ofReal ((μ₀.restrict Ω).real (Metric.ball x₀ r) +
              ∫ x in Ω, ηn x ∂(lamPos (l + d + (j : ℝ) + 1))) +
          ENNReal.ofReal C_s1 *
            ⨍⁻ x in Metric.ball x₀ r,
              ((u x - (l : EReal)).toENNReal / ENNReal.ofReal d) ^ s ∂volume) := fun j ↦ by
    set kj : ℝ := l + d + (j : ℝ) + 1
    have hkj : 0 < kj := by positivity
    have hpw_j : ∀ x ∈ Metric.ball x₀ (r / 2),
        fseq j x ≤ ENNReal.ofReal ((1 - (2 : ℝ) ^ (-γ / 2)) ^ (-(κ * p))) *
          ‖ηn x * kmG l d γ (symmTruncEReal kj (u x))‖ₑ ^ (κ * p) := fun x hx ↦ by
      have hη1 : ηn x = 1 := by
        dsimp only [ηn]; rw [hη_one x (Metric.ball_subset_closedBall hx), one_pow]
      rw [hη1, one_mul, Real.eNorm_eq_ofReal (kmG_nonneg hγ0 _),
        ENNReal.ofReal_rpow_of_nonneg (kmG_nonneg hγ0 _) (by positivity)]
      dsimp only [fseq]
      rw [hq_eq,
        ENNReal.ofReal_rpow_of_nonneg (div_nonneg (le_max_right _ _) hd.le) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h4 := max_sub_add_rpow_le_kmG (l := l) hd hγ0 (symmTruncEReal kj (u x))
      have h4p := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg (le_max_right _ _) hd.le) _)
        h4 (by positivity : 0 ≤ κ * p)
      rw [← Real.rpow_mul (div_nonneg (le_max_right _ _) hd.le),
        Real.mul_rpow (inv_nonneg.mpr h1m_pos.le) (kmG_nonneg hγ0 _),
        ← Real.rpow_neg_one, ← Real.rpow_mul h1m_pos.le] at h4p
      simpa [show γ * (κ * p) = κ * γ * p by ring, show (-1 : ℝ) * (κ * p) = -(κ * p) by ring]
        using h4p
    have hvol_rat : volume (Metric.ball x₀ r) / volume (Metric.ball x₀ (r / 2)) =
        ENNReal.ofReal ((2 : ℝ) ^ N) := by
      rw [volume_ball_eq_ofReal_pow x₀ hr, volume_ball_eq_ofReal_pow x₀ (by positivity)]
      have hdiv : r ^ N = (2 : ℝ) ^ N * (r / 2) ^ N := by rw [← mul_pow]; congr 1; ring
      rw [hdiv, ENNReal.ofReal_mul (by positivity), mul_assoc,
        ENNReal.mul_div_cancel_right (mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
          (Metric.measure_ball_pos volume 0 one_pos).ne')
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)]
    have havg_j : ⨍⁻ x in Metric.ball x₀ (r / 2), fseq j x ∂volume ≤
        ENNReal.ofReal ((1 - (2 : ℝ) ^ (-γ / 2)) ^ (-(κ * p)) * (2 : ℝ) ^ N) *
          ⨍⁻ x in Metric.ball x₀ r,
            ‖ηn x * kmG l d γ (symmTruncEReal kj (u x))‖ₑ ^ (κ * p) ∂volume := by
      have hint_j : ∫⁻ x in Metric.ball x₀ (r / 2), fseq j x ∂volume ≤
          ENNReal.ofReal ((1 - (2 : ℝ) ^ (-γ / 2)) ^ (-(κ * p))) *
            ∫⁻ x in Metric.ball x₀ r,
              ‖ηn x * kmG l d γ (symmTruncEReal kj (u x))‖ₑ ^ (κ * p) ∂volume := by
        calc ∫⁻ x in Metric.ball x₀ (r / 2), fseq j x ∂volume
            ≤ ∫⁻ x in Metric.ball x₀ (r / 2),
                ENNReal.ofReal ((1 - (2 : ℝ) ^ (-γ / 2)) ^ (-(κ * p))) *
                  ‖ηn x * kmG l d γ (symmTruncEReal kj (u x))‖ₑ ^ (κ * p) ∂volume :=
              setLIntegral_mono' Metric.isOpen_ball.measurableSet hpw_j
          _ = ENNReal.ofReal ((1 - (2 : ℝ) ^ (-γ / 2)) ^ (-(κ * p))) *
                ∫⁻ x in Metric.ball x₀ (r / 2),
                  ‖ηn x * kmG l d γ (symmTruncEReal kj (u x))‖ₑ ^ (κ * p) ∂volume :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal ((1 - (2 : ℝ) ^ (-γ / 2)) ^ (-(κ * p))) *
                ∫⁻ x in Metric.ball x₀ r,
                  ‖ηn x * kmG l d γ (symmTruncEReal kj (u x))‖ₑ ^ (κ * p) ∂volume :=
              mul_le_mul' le_rfl (lintegral_mono_set hBall_sub)
      rw [setLAverage_eq, setLAverage_eq]
      have hvr0 : volume (Metric.ball x₀ r) ≠ 0 := (measure_ball_pos volume x₀ hr).ne'
      have hvr_top : volume (Metric.ball x₀ r) ≠ ⊤ := measure_ball_lt_top.ne
      calc (∫⁻ x in Metric.ball x₀ (r / 2), fseq j x ∂volume) / volume (Metric.ball x₀ (r / 2))
          ≤ (ENNReal.ofReal ((1 - (2 : ℝ) ^ (-γ / 2)) ^ (-(κ * p))) *
              ∫⁻ x in Metric.ball x₀ r,
                ‖ηn x * kmG l d γ (symmTruncEReal kj (u x))‖ₑ ^ (κ * p) ∂volume) /
              volume (Metric.ball x₀ (r / 2)) :=
            ENNReal.div_le_div_right hint_j _
        _ = ENNReal.ofReal ((1 - (2 : ℝ) ^ (-γ / 2)) ^ (-(κ * p))) *
              (volume (Metric.ball x₀ r) / volume (Metric.ball x₀ (r / 2))) *
              ((∫⁻ x in Metric.ball x₀ r,
                ‖ηn x * kmG l d γ (symmTruncEReal kj (u x))‖ₑ ^ (κ * p) ∂volume) /
                volume (Metric.ball x₀ r)) := by
            simp only [ENNReal.div_eq_inv_mul]
            calc (volume (Metric.ball x₀ (r / 2)))⁻¹ *
                    (ENNReal.ofReal ((1 - (2 : ℝ) ^ (-γ / 2)) ^ (-(κ * p))) *
                      ∫⁻ x in Metric.ball x₀ r,
                        ‖ηn x * kmG l d γ (symmTruncEReal kj (u x))‖ₑ ^ (κ * p) ∂volume)
                = ENNReal.ofReal ((1 - (2 : ℝ) ^ (-γ / 2)) ^ (-(κ * p))) *
                    (volume (Metric.ball x₀ (r / 2)))⁻¹ *
                    (1 * ∫⁻ x in Metric.ball x₀ r,
                      ‖ηn x * kmG l d γ (symmTruncEReal kj (u x))‖ₑ ^ (κ * p) ∂volume) := by
                  rw [one_mul]; ring
              _ = ENNReal.ofReal ((1 - (2 : ℝ) ^ (-γ / 2)) ^ (-(κ * p))) *
                    ((volume (Metric.ball x₀ (r / 2)))⁻¹ * volume (Metric.ball x₀ r)) *
                    ((volume (Metric.ball x₀ r))⁻¹ *
                      ∫⁻ x in Metric.ball x₀ r,
                        ‖ηn x * kmG l d γ (symmTruncEReal kj (u x))‖ₑ ^ (κ * p) ∂volume) := by
                  rw [← ENNReal.mul_inv_cancel hvr0 hvr_top]; ring
        _ = ENNReal.ofReal ((1 - (2 : ℝ) ^ (-γ / 2)) ^ (-(κ * p)) * (2 : ℝ) ^ N) *
              ((∫⁻ x in Metric.ball x₀ r,
                ‖ηn x * kmG l d γ (symmTruncEReal kj (u x))‖ₑ ^ (κ * p) ∂volume) /
                volume (Metric.ball x₀ r)) := by
            rw [hvol_rat, ← ENNReal.ofReal_mul (by positivity)]
    have hpow := ENNReal.rpow_le_rpow havg_j (one_div_nonneg.mpr hκ0.le)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hκ0.le),
      ENNReal.ofReal_rpow_of_pos (by positivity)] at hpow
    have hCL_eq : ((1 - (2 : ℝ) ^ (-γ / 2)) ^ (-(κ * p)) * (2 : ℝ) ^ N) ^ (1 / κ) = C_L := by
      dsimp only [C_L]
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul h1m_pos.le, ← Real.rpow_natCast 2 N, ← Real.rpow_mul two_pos.le]
      congr 1
      · congr 1; field_simp [hκ0.ne']
      · congr 1; ring
    rw [hCL_eq] at hpow
    exact hpow.trans (mul_le_mul' le_rfl (hstep_k kj hkj))
  -- Send `j → ∞`: narrow convergence on RHS and monotone convergence (`lintegral_iSup'`) on LHS.
  have hRHS_lim : Tendsto (fun j : ℕ ↦
      ENNReal.ofReal C_L *
        (ENNReal.ofReal (C_m1 * r ^ (p - (N : ℝ)) / d ^ (p - 1)) *
          ENNReal.ofReal ((μ₀.restrict Ω).real (Metric.ball x₀ r) +
            ∫ x in Ω, ηn x ∂(lamPos (l + d + (j : ℝ) + 1))) +
        ENNReal.ofReal C_s1 *
          ⨍⁻ x in Metric.ball x₀ r,
            ((u x - (l : EReal)).toENNReal / ENNReal.ofReal d) ^ s ∂volume)) atTop
      (𝓝 (ENNReal.ofReal C_L *
        (ENNReal.ofReal (C_m1 * r ^ (p - (N : ℝ)) / d ^ (p - 1)) *
          ENNReal.ofReal ((μ₀.restrict Ω).real (Metric.ball x₀ r) +
            ∫ x in Ω, ηn x ∂μs) +
        ENNReal.ofReal C_s1 *
          ⨍⁻ x in Metric.ball x₀ r,
            ((u x - (l : EReal)).toENNReal / ENNReal.ofReal d) ^ s ∂volume))) := by
    have hnar : Tendsto (fun k : ℝ ↦ ∫ x in Ω, ηn x ∂(lamPos k)) atTop
        (𝓝 (∫ x in Ω, ηn x ∂μs)) :=
      (tendstoNarrowOn_iff.mp hsol.lamPos_narrow) ηn hηn_cd.continuous
        ⟨1, fun x ↦ by rw [abs_of_nonneg (hηn_01 x).1]; exact (hηn_01 x).2⟩
    have hkj_top : Tendsto (fun j : ℕ ↦ l + d + (j : ℝ) + 1) atTop atTop := by
      have h1 : Tendsto (fun j : ℕ ↦ (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      have h2 := tendsto_const_nhds (x := l + d) |>.add_atTop h1
      exact h2.atTop_add tendsto_const_nhds
    have h1 := (hnar.comp hkj_top).const_add ((μ₀.restrict Ω).real (Metric.ball x₀ r))
    have h2 := (ENNReal.continuous_ofReal.tendsto _).comp h1
    have h3 := ENNReal.Tendsto.const_mul
      (a := ENNReal.ofReal (C_m1 * r ^ (p - (N : ℝ)) / d ^ (p - 1))) h2
      (Or.inr ENNReal.ofReal_ne_top)
    exact ENNReal.Tendsto.const_mul (h3.add tendsto_const_nhds) (Or.inr ENNReal.ofReal_ne_top)
  have hμs_le : ∫ x in Ω, ηn x ∂μs ≤ (μs.restrict Ω).real (Metric.ball x₀ r) := by
    have : IsFiniteMeasure (μs.restrict Ω) := hsol.μs_fin
    have hηn_int : IntegrableOn ηn Ω μs := by
      refine Integrable.of_bound hηn_cd.continuous.aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hηn_01 x).1]; exact (hηn_01 x).2
    have hμs_ne_top : μs Ω ≠ ⊤ := by
      simpa [Measure.restrict_apply_univ] using measure_ne_top (μs.restrict Ω) univ
    have hind_int : IntegrableOn ((Metric.ball x₀ r).indicator (fun _ ↦ (1 : ℝ))) Ω μs :=
      (integrableOn_const (hs := hμs_ne_top)).indicator Metric.isOpen_ball.measurableSet
    calc ∫ x in Ω, ηn x ∂μs
        ≤ ∫ x in Ω, (Metric.ball x₀ r).indicator (fun _ ↦ (1 : ℝ)) x ∂μs :=
          integral_mono hηn_int hind_int fun x ↦ by
            by_cases hx : x ∈ Metric.ball x₀ r
            · rw [indicator_of_mem hx]; exact (hηn_01 x).2
            · rw [indicator_of_notMem hx,
                image_eq_zero_of_notMem_tsupport fun h ↦ hx (hηn_B h)]
      _ = (μs.restrict Ω).real (Metric.ball x₀ r) := by
          rw [integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const,
            smul_eq_mul, mul_one]
  have hμ_sum : ENNReal.ofReal ((μ₀.restrict Ω).real (Metric.ball x₀ r) +
        ∫ x in Ω, ηn x ∂μs) ≤ (μ.restrict Ω) (Metric.ball x₀ r) := by
    have : IsFiniteMeasure (μ₀.restrict Ω) := hsol.μ0_fin
    have : IsFiniteMeasure (μs.restrict Ω) := hsol.μs_fin
    calc ENNReal.ofReal ((μ₀.restrict Ω).real (Metric.ball x₀ r) + ∫ x in Ω, ηn x ∂μs)
        ≤ ENNReal.ofReal ((μ₀.restrict Ω).real (Metric.ball x₀ r) +
            (μs.restrict Ω).real (Metric.ball x₀ r)) :=
          ENNReal.ofReal_le_ofReal (add_le_add le_rfl hμs_le)
      _ = ENNReal.ofReal ((μ₀.restrict Ω).real (Metric.ball x₀ r)) +
            ENNReal.ofReal ((μs.restrict Ω).real (Metric.ball x₀ r)) :=
          ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      _ = (μ₀.restrict Ω) (Metric.ball x₀ r) + (μs.restrict Ω) (Metric.ball x₀ r) := by
          dsimp only [Measure.real]
          rw [ENNReal.ofReal_toReal (measure_ne_top (μ₀.restrict Ω) _),
            ENNReal.ofReal_toReal (measure_ne_top (μs.restrict Ω) _)]
      _ = (μ.restrict Ω) (Metric.ball x₀ r) := by
          rw [hsol.μ_decomp, add_apply]
  have hf_meas : ∀ j, Measurable (fseq j) := fun j ↦
    ((ENNReal.continuous_ofReal.measurable.comp
      ((((((continuous_symmTruncEReal (by positivity)).measurable.comp hsol.u_meas).sub
        measurable_const).max measurable_const).div_const d))).pow_const q)
  have hf_mono : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ (r / 2))),
      Monotone (fun j ↦ fseq j x) := by
    filter_upwards [ae_restrict_of_ae hu_nn_all] with x hux
    refine monotone_nat_of_le_succ fun j ↦ ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (max_le_max_right 0 (sub_le_sub_right ?_ _)) hd.le)) hq.le
    cases hx : u x with
    | bot => rw [hx] at hux; exact absurd hux (not_le.mpr (EReal.bot_lt_coe 0))
    | top => simp only [symmTruncEReal_top]; push_cast; linarith
    | coe y =>
      rw [hx] at hux
      have hy0 : 0 ≤ y := EReal.coe_le_coe_iff.mp hux
      simp only [symmTruncEReal_coe, symmTrunc_def]; push_cast
      have h1 : max (-(l + d + (j : ℝ) + 1)) (min (l + d + (j : ℝ) + 1) y) =
          min (l + d + (j : ℝ) + 1) y := max_eq_right (le_min (by linarith) (by linarith))
      have h2 : max (-(l + d + ((j : ℝ) + 1) + 1)) (min (l + d + ((j : ℝ) + 1) + 1) y) =
          min (l + d + ((j : ℝ) + 1) + 1) y := max_eq_right (le_min (by linarith) (by linarith))
      rw [h1, h2]; exact min_le_min_right y (by linarith)
  have hf_sup : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ (r / 2))),
      (⨆ j : ℕ, fseq j x) =
        ((u x - ((l + d : ℝ) : EReal)).toENNReal / ENNReal.ofReal d) ^ q := by
    filter_upwards [ae_restrict_of_ae hu_nn_all] with x hux
    cases hx : u x with
    | bot => rw [hx] at hux; exact absurd hux (not_le.mpr (EReal.bot_lt_coe 0))
    | top =>
      rw [EReal.top_sub_coe, EReal.toENNReal_top, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top,
        ENNReal.top_rpow_of_pos hq]
      refine eq_top_iff.mpr (le_of_forall_lt_imp_le_of_dense fun t ht ↦ ?_)
      obtain ⟨j, hj⟩ := exists_nat_gt (d * t.toReal ^ (1 / q))
      refine le_iSup_of_le j ?_
      dsimp only [fseq]
      rw [hx, symmTruncEReal_top]
      have hsub : l + d + (j : ℝ) + 1 - (l + d) = (j : ℝ) + 1 := by ring
      rw [hsub, max_eq_left (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1),
        ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_toReal ht.ne]
      refine ENNReal.ofReal_le_ofReal ?_
      calc t.toReal = (t.toReal ^ (1 / q)) ^ q := by
            rw [← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hq.ne', Real.rpow_one]
        _ ≤ (((j : ℝ) + 1) / d) ^ q :=
            Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _)
              ((le_div_iff₀ hd).mpr (by linarith)) hq.le
    | coe y =>
      rw [hx] at hux
      have hy0 : 0 ≤ y := EReal.coe_le_coe_iff.mp hux
      rw [← EReal.coe_sub, EReal.real_coe_toENNReal, ← ENNReal.ofReal_div_of_pos hd]
      refine le_antisymm ?_ ?_
      · refine iSup_le fun j ↦ ENNReal.rpow_le_rpow ?_ hq.le
        rw [hx, symmTruncEReal_coe, symmTrunc_def]
        have h1 : max (-(l + d + (j : ℝ) + 1)) (min (l + d + (j : ℝ) + 1) y) =
            min (l + d + (j : ℝ) + 1) y := max_eq_right (le_min (by linarith) (by linarith))
        rw [h1]
        by_cases hyl : y ≤ l + d
        · have hle0 : min (l + d + (j : ℝ) + 1) y - (l + d) ≤ 0 := by
            linarith [min_le_right (l + d + (j : ℝ) + 1) y]
          rw [max_eq_right hle0, zero_div, ENNReal.ofReal_zero]
          exact zero_le
        · refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hd.le)
          exact max_le (by linarith [min_le_right (l + d + (j : ℝ) + 1) y]) (by linarith)
      · obtain ⟨j, hj⟩ := exists_nat_gt y
        refine le_iSup_of_le j ?_
        dsimp only [fseq]
        rw [hx, symmTruncEReal_coe, symmTrunc_def,
          min_eq_right (by linarith : y ≤ l + d + (j : ℝ) + 1),
          max_eq_right (by linarith : -(l + d + (j : ℝ) + 1) ≤ y)]
        by_cases hyl : y - (l + d) ≤ 0
        · rw [max_eq_right hyl, zero_div, ENNReal.ofReal_zero,
            ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hyl hd.le)]
        · rw [max_eq_left (le_of_not_ge hyl)]
  -- Wait: use `ge_of_tendsto` on the `j`-sequence of `fseq` averages!
  have hlim_bd : (⨍⁻ x in Metric.ball x₀ (r / 2),
      ((u x - ((l + d : ℝ) : EReal)).toENNReal / ENNReal.ofReal d) ^ q ∂volume) ^ (1 / κ) ≤
      ENNReal.ofReal C_L *
        (ENNReal.ofReal (C_m1 * r ^ (p - (N : ℝ)) / d ^ (p - 1)) *
          (μ.restrict Ω) (Metric.ball x₀ r) +
        ENNReal.ofReal C_s1 *
          ⨍⁻ x in Metric.ball x₀ r,
            ((u x - (l : EReal)).toENNReal / ENNReal.ofReal d) ^ s ∂volume) := by
    set R_lim : ℝ≥0∞ := ENNReal.ofReal C_L *
      (ENNReal.ofReal (C_m1 * r ^ (p - (N : ℝ)) / d ^ (p - 1)) *
        ENNReal.ofReal ((μ₀.restrict Ω).real (Metric.ball x₀ r) + ∫ x in Ω, ηn x ∂μs) +
      ENNReal.ofReal C_s1 *
        ⨍⁻ x in Metric.ball x₀ r,
          ((u x - (l : EReal)).toENNReal / ENNReal.ofReal d) ^ s ∂volume)
    have hsup_j : ∀ j₀ : ℕ, (⨍⁻ x in Metric.ball x₀ (r / 2), fseq j₀ x ∂volume) ^ (1 / κ) ≤
        R_lim := fun j₀ ↦ by
      refine ge_of_tendsto hRHS_lim (eventually_atTop.mpr ⟨j₀, fun j hj ↦ ?_⟩)
      have hmono_int : (⨍⁻ x in Metric.ball x₀ (r / 2), fseq j₀ x ∂volume) ^ (1 / κ) ≤
          (⨍⁻ x in Metric.ball x₀ (r / 2), fseq j x ∂volume) ^ (1 / κ) := by
        refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hκ0.le)
        rw [setLAverage_eq, setLAverage_eq]
        exact ENNReal.div_le_div_right (lintegral_mono_ae (hf_mono.mono fun x hmx ↦ hmx hj)) _
      exact hmono_int.trans (hstep_j j)
    have hlint_sup : ∫⁻ x in Metric.ball x₀ (r / 2),
        ((u x - ((l + d : ℝ) : EReal)).toENNReal / ENNReal.ofReal d) ^ q ∂volume =
        ⨆ j : ℕ, ∫⁻ x in Metric.ball x₀ (r / 2), fseq j x ∂volume := by
      rw [← lintegral_congr_ae hf_sup]
      exact lintegral_iSup' (fun j ↦ (hf_meas j).aemeasurable) hf_mono
    have havg_sup : ⨍⁻ x in Metric.ball x₀ (r / 2),
        ((u x - ((l + d : ℝ) : EReal)).toENNReal / ENNReal.ofReal d) ^ q ∂volume ≤ R_lim ^ κ := by
      rw [setLAverage_eq, hlint_sup, ENNReal.div_le_iff
        (measure_ball_pos volume x₀ (by positivity)).ne' measure_ball_lt_top.ne]
      refine iSup_le fun j ↦ ?_
      have h1 := ENNReal.rpow_le_rpow (hsup_j j) hκ0.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hκ0.ne', ENNReal.rpow_one, setLAverage_eq,
        ENNReal.div_le_iff (measure_ball_pos volume x₀ (by positivity)).ne'
          measure_ball_lt_top.ne] at h1
      exact h1
    have hpow_lim := ENNReal.rpow_le_rpow havg_sup (one_div_nonneg.mpr hκ0.le)
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hκ0.ne', ENNReal.rpow_one] at hpow_lim
    exact hpow_lim.trans (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hμ_sum) le_rfl))
  -- Apply Jensen (`setLAverage_rpow_le_of_le`, since `s < q`) on the LHS and factor out `d`.
  have hLHS_le : ((⨍⁻ x in Metric.ball x₀ (r / 2),
        (u x - ((l + d : ℝ) : EReal)).toENNReal ^ s ∂volume) ^ (1 / s) / ENNReal.ofReal d) ^
        (p - 1 - δ) ≤
      (⨍⁻ x in Metric.ball x₀ (r / 2),
        ((u x - ((l + d : ℝ) : EReal)).toENNReal / ENNReal.ofReal d) ^ q ∂volume) ^ (1 / κ) := by
    have hf_aem : AEMeasurable (fun x ↦ (u x - ((l + d : ℝ) : EReal)).toENNReal / ENNReal.ofReal d)
        (volume.restrict (Metric.ball x₀ (r / 2))) :=
      (((hsol.u_meas.sub measurable_const).ereal_toENNReal).div_const _).aemeasurable
    have hjens := setLAverage_rpow_le_of_le (measure_ball_pos volume x₀ (by positivity)).ne'
      measure_ball_lt_top.ne hf_aem hs hsq.le
    have hdiv_pull : (⨍⁻ x in Metric.ball x₀ (r / 2),
          ((u x - ((l + d : ℝ) : EReal)).toENNReal / ENNReal.ofReal d) ^ s ∂volume) ^ (1 / s) =
        (⨍⁻ x in Metric.ball x₀ (r / 2),
          (u x - ((l + d : ℝ) : EReal)).toENNReal ^ s ∂volume) ^ (1 / s) / ENNReal.ofReal d := by
      simp_rw [ENNReal.div_rpow_of_nonneg _ _ hs.le, setLAverage_eq, ENNReal.div_eq_inv_mul]
      rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr
          (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hd) ENNReal.ofReal_ne_top).ne'),
        mul_left_comm, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hs.le),
        ENNReal.inv_rpow, ← ENNReal.rpow_mul, mul_one_div_cancel hs.ne', ENNReal.rpow_one]
    rw [hdiv_pull] at hjens
    have hpow := ENNReal.rpow_le_rpow hjens hrem.le
    have hexp_q : 1 / q * (p - 1 - δ) = 1 / κ := by
      rw [show q = κ * (p - 1 - δ) from kmExpQ_def N p]
      field_simp [hκ0.ne', hrem.ne']
    rwa [← ENNReal.rpow_mul, hexp_q] at hpow
  have hRHS_pull : ⨍⁻ x in Metric.ball x₀ r,
      ((u x - (l : EReal)).toENNReal / ENNReal.ofReal d) ^ s ∂volume =
      ((⨍⁻ x in Metric.ball x₀ r,
        (u x - (l : EReal)).toENNReal ^ s ∂volume) ^ (1 / s) / ENNReal.ofReal d) ^ s := by
    rw [ENNReal.div_rpow_of_nonneg _ _ hs.le, ← ENNReal.rpow_mul, one_div_mul_cancel hs.ne',
      ENNReal.rpow_one]
    simp_rw [ENNReal.div_rpow_of_nonneg _ _ hs.le, setLAverage_eq, ENNReal.div_eq_inv_mul]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hd) ENNReal.ofReal_ne_top).ne')]
    ring
  -- Final assembly of constants.
  calc ((⨍⁻ x in Metric.ball x₀ (r / 2),
          (u x - ((l + d : ℝ) : EReal)).toENNReal ^ s ∂volume) ^ (1 / s) / ENNReal.ofReal d) ^
          (p - 1 - δ)
      ≤ ENNReal.ofReal C_L *
          (ENNReal.ofReal (C_m1 * r ^ (p - (N : ℝ)) / d ^ (p - 1)) *
            (μ.restrict Ω) (Metric.ball x₀ r) +
          ENNReal.ofReal C_s1 *
            ((⨍⁻ x in Metric.ball x₀ r,
              (u x - (l : EReal)).toENNReal ^ s ∂volume) ^ (1 / s) / ENNReal.ofReal d) ^ s) := by
        rw [← hRHS_pull]; exact hLHS_le.trans hlim_bd
    _ ≤ ENNReal.ofReal C_L *
          (ENNReal.ofReal (max C_m1 C_s1) *
            (((μ.restrict Ω) (Metric.ball x₀ r) * ENNReal.ofReal (r ^ (p - (N : ℝ)))) /
              ENNReal.ofReal (d ^ (p - 1))) +
          ENNReal.ofReal (max C_m1 C_s1) *
            ((⨍⁻ x in Metric.ball x₀ r,
              (u x - (l : EReal)).toENNReal ^ s ∂volume) ^ (1 / s) / ENNReal.ofReal d) ^ s) := by
        refine mul_le_mul' le_rfl (add_le_add ?_
          (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl))
        have hrew : ENNReal.ofReal (C_m1 * r ^ (p - (N : ℝ)) / d ^ (p - 1)) *
              (μ.restrict Ω) (Metric.ball x₀ r) =
            ENNReal.ofReal C_m1 *
              (((μ.restrict Ω) (Metric.ball x₀ r) * ENNReal.ofReal (r ^ (p - (N : ℝ)))) /
                ENNReal.ofReal (d ^ (p - 1))) := by
          rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul hCm1.le]
          simp only [ENNReal.div_eq_inv_mul]; ring
        rw [hrew]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl
    _ = ENNReal.ofReal C_KM *
          ((((μ.restrict Ω) (Metric.ball x₀ r) * ENNReal.ofReal (r ^ (p - (N : ℝ)))) /
              ENNReal.ofReal (d ^ (p - 1))) +
            ((⨍⁻ x in Metric.ball x₀ r,
              (u x - (l : EReal)).toENNReal ^ s ∂volume) ^ (1 / s) / ENNReal.ofReal d) ^ s) := by
        rw [← mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hCL.le]

end KilpelainenMalyStep

end TauCeti.PDE
