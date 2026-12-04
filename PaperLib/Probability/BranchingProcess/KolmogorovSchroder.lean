/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.BranchingProcess.KolmogorovConstant

import Mathlib.Analysis.Convex.Deriv

/-!
# Differentiability and Second-Order Slope of the Kolmogorov–Schröder Limit

This module establishes interior and right-hand differentiability, convergence of scaled iterate
derivatives, and the second-order left-hand slope at the extinction probability
$q_{\mathrm{ext}}(\mu)$ for the Kolmogorov–Schröder limit function
`ProbabilityTheory.gwKolmogorovLimit`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Differentiability**: interior differentiability on $(0, q_{\mathrm{ext}}(\mu))$ and
   right-hand differentiability at $0$.
2. **Scaled iterate derivatives**: convergence of $\gamma(\mu)^{-n}\,(G_\mu^{\circ n})'(s)$ to
   $-K_\mu'(s)$ on $(0, q_{\mathrm{ext}}(\mu))$ and to
   $-(G_\mu'(0) / \gamma(\mu))\,K_\mu'(G_\mu(0))$ at $s = 0$.
3. **Second-order slope**: convergence of $(1 + K_\mu'(s)) / (q_{\mathrm{ext}}(\mu) - s)$ to
   $G_\mu''(q_{\mathrm{ext}}(\mu)) / (\gamma(\mu)(1 - \gamma(\mu)))$ as
   $s \to q_{\mathrm{ext}}(\mu)^-$.

## Main results

* `ProbabilityTheory.hasDerivAt_gwKolmogorovLimit`: interior differentiability of
  `gwKolmogorovLimit μ` on `(0, gwExtinctionProb μ)`.
* `ProbabilityTheory.hasDerivWithinAt_gwKolmogorovLimit_zero`: right-hand differentiability of
  `gwKolmogorovLimit μ` at `0`.
* `ProbabilityTheory.tendsto_deriv_iterate_pgf_div_pow`: convergence of scaled iterate
  derivatives on `(0, gwExtinctionProb μ)`.
* `ProbabilityTheory.tendsto_deriv_iterate_pgf_zero_div_pow`: convergence of scaled iterate
  derivatives at `0`.
* `ProbabilityTheory.tendsto_one_add_deriv_gwKolmogorovLimit_div`: second-order left-hand
  derivative asymptotic at `gwExtinctionProb μ`.

## References

* K. B. Athreya and P. E. Ney, *Branching Processes*, Springer, 1972,
  `doi:10.1007/978-3-642-65371-1`.
* F. M. Hoppe, *On a Schröder equation arising in branching processes*, Aequationes Mathematicae,
  1980, `doi:10.1007/bf02190491`.
* E. Seneta, *Functional equations and the Galton–Watson process*, Advances in Applied
  Probability, 1969, `doi:10.1017/s0001867800036880`.

## Tags

branching process, Galton-Watson, Kolmogorov limit, Schröder equation, differentiability
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Auxiliary bounds on the PGF and its derivatives -/

private lemma pgf_mem_Ioo_of_mem_Ioo (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h01 : μ.real {0} + μ.real {1} < 1) {x : ℝ} (hx : x ∈ Ioo 0 (gwExtinctionProb μ)) :
    TauCeti.Probability.pgf id μ x ∈ Ioo 0 (gwExtinctionProb μ) := by
  have hq1 : gwExtinctionProb μ ≤ 1 := (gwExtinctionProb_mem_Icc μ).2
  have h1 := iterate_pgf_mem_Ico μ h01 ⟨hx.1.le, hx.2⟩ 1
  have hgt : x < TauCeti.Probability.pgf id μ x := by
    by_contra! hle
    linarith [gwExtinctionProb_le_of_pgf_le μ ⟨hx.1.le, hx.2.le.trans hq1⟩ hle, hx.2]
  exact ⟨hx.1.trans hgt, by simpa only [Function.iterate_one] using h1.2⟩

private lemma pgf_zero_mem_Ioo (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : 0 < μ {0}) (h01 : μ.real {0} + μ.real {1} < 1) :
    TauCeti.Probability.pgf id μ 0 ∈ Ioo 0 (gwExtinctionProb μ) := by
  have hq0 : 0 < gwExtinctionProb μ := gwExtinctionProb_pos_of_singleton_zero_pos μ h0
  have hp0_pos : 0 < TauCeti.Probability.pgf id μ 0 := by
    rw [TauCeti.Probability.pgf_zero, measureReal_def]
    exact ENNReal.toReal_pos h0.ne' (measure_ne_top μ _)
  have hp0_lt : TauCeti.Probability.pgf id μ 0 < gwExtinctionProb μ := by
    simpa only [Function.iterate_one] using (iterate_pgf_mem_Ico μ h01 ⟨le_rfl, hq0⟩ 1).2
  exact ⟨hp0_pos, hp0_lt⟩

private lemma deriv_pgf_le_gwExtinctionSlope (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    {x : ℝ} (hx : x ∈ Ico 0 (gwExtinctionProb μ)) :
    deriv (TauCeti.Probability.pgf id μ) x ≤ gwExtinctionSlope μ :=
  le_of_mul_le_mul_right
    ((deriv_mul_le_gwResidual_one μ hx).trans (gwResidual_one_le_slope_mul μ hx))
    (sub_pos.mpr hx.2)

/-! ### Interior and right-hand differentiability of `gwKolmogorovLimit` -/

private lemma oneSidedDeriv_gwKolmogorovLimit_props (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (h0 : 0 < μ {0}) (h01 : μ.real {0} + μ.real {1} < 1) (hm : offspringMean μ ≠ 1)
    (hfin : gwExtinctionProb μ < 1 ∨ Integrable (fun k : ℕ ↦ (k.descFactorial 2 : ℝ)) μ) :
    let q := gwExtinctionProb μ
    let K := gwKolmogorovLimit μ
    let Dp : ℝ → ℝ := fun x ↦ derivWithin K (Ioi x) x
    let Dm : ℝ → ℝ := fun x ↦ derivWithin K (Iio x) x
    (∀ x ∈ Ioo 0 q, HasDerivWithinAt K (Dp x) (Ioi x) x) ∧
    (∀ x ∈ Ioo 0 q, HasDerivWithinAt K (Dm x) (Iio x) x) ∧
    (∀ x ∈ Ioo 0 q, Dp x ≤ Dm x) ∧
    Tendsto Dp (𝓝[<] q) (𝓝 (-1)) ∧
    Tendsto Dm (𝓝[<] q) (𝓝 (-1)) := by
  set q := gwExtinctionProb μ
  set K := gwKolmogorovLimit μ
  let Dp : ℝ → ℝ := fun x ↦ derivWithin K (Ioi x) x
  let Dm : ℝ → ℝ := fun x ↦ derivWithin K (Iio x) x
  have hq0 : 0 < q := gwExtinctionProb_pos_of_singleton_zero_pos μ h0
  have hconv : ConvexOn ℝ (Ico 0 q) (-K) := (concaveOn_gwKolmogorovLimit μ h0 h01).neg
  have hint_eq : interior (Ico (0 : ℝ) q) = Ioo 0 q := interior_Ico
  -- Step 1: Existence and ordering of right/left derivatives from convexity of `-K`.
  have hDp_eq : ∀ x ∈ Ioo 0 q, Dp x = -derivWithin (-K) (Ioi x) x := fun x hx ↦ by
    have hd := (hconv.hasDerivWithinAt_rightDeriv_of_mem_interior
      (by rwa [hint_eq])).neg.derivWithin (uniqueDiffWithinAt_Ioi x)
    simpa only [Dp, neg_neg] using hd
  have hDm_eq : ∀ x ∈ Ioo 0 q, Dm x = -derivWithin (-K) (Iio x) x := fun x hx ↦ by
    have hd := (hconv.hasDerivWithinAt_leftDeriv_of_mem_interior
      (by rwa [hint_eq])).neg.derivWithin (uniqueDiffWithinAt_Iio x)
    simpa only [Dm, neg_neg] using hd
  have hDp_has : ∀ x ∈ Ioo 0 q, HasDerivWithinAt K (Dp x) (Ioi x) x := fun x hx ↦ by
    rw [hDp_eq x hx]
    simpa only [neg_neg] using (hconv.hasDerivWithinAt_rightDeriv_of_mem_interior
      (by rwa [hint_eq])).neg
  have hDm_has : ∀ x ∈ Ioo 0 q, HasDerivWithinAt K (Dm x) (Iio x) x := fun x hx ↦ by
    rw [hDm_eq x hx]
    simpa only [neg_neg] using (hconv.hasDerivWithinAt_leftDeriv_of_mem_interior
      (by rwa [hint_eq])).neg
  have hDp_le_Dm : ∀ x ∈ Ioo 0 q, Dp x ≤ Dm x := fun x hx ↦ by
    have hle := hconv.leftDeriv_le_rightDeriv_of_mem_interior (by rwa [hint_eq])
    linarith [hDp_eq x hx, hDm_eq x hx]
  -- Step 2: Sandwich `Dp` and `Dm` between secant slopes tending to `-1` as `x → q⁻`.
  have hK_div := tendsto_gwKolmogorovLimit_div_sub μ h0 h01 hm hfin
  have h_low_tend : Tendsto (fun y : ℝ ↦ -K y / (q - y)) (𝓝[<] q) (𝓝 (-1)) := by
    simpa only [neg_div] using hK_div.neg
  have hDp_ge : ∀ x ∈ Ioo 0 q, -K x / (q - x) ≤ Dp x := fun x hx ↦ by
    have htend_K : Tendsto K (𝓝[<] q) (𝓝 0) := by
      have ht := hK_div.mul
        (((tendsto_const_nhds (x := q)).sub tendsto_id).mono_left nhdsWithin_le_nhds)
      have hcongr : (fun y : ℝ ↦ (K y / (q - y)) * (q - y)) =ᶠ[𝓝[<] q] K := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hy))
      simpa only [q, sub_self, mul_zero] using ht.congr' hcongr
    have hle_lim : (0 - K x) / (q - x) ≤ Dp x := by
      refine le_of_tendsto ((htend_K.sub tendsto_const_nhds).div
        ((tendsto_id.sub tendsto_const_nhds).mono_left nhdsWithin_le_nhds)
        (sub_ne_zero.mpr hx.2.ne')) ?_
      filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy
      have hle := hconv.le_slope_of_hasDerivWithinAt_Ioi ⟨hx.1.le, hx.2⟩
        ⟨hx.1.le.trans hy.1.le, hy.2⟩ hy.1 (hDp_has x hx).neg
      simp only [Pi.neg_apply, slope_def_field] at hle
      have hsub_eq : (-K y - -K x) / (y - x) = -((K y - K x) / (y - x)) := by ring
      change (K y - K x) / (y - x) ≤ Dp x
      linarith
    have h0q : (0 - K x) / (q - x) = -K x / (q - x) := by ring
    linarith
  have hDm_tend : Tendsto Dm (𝓝[<] q) (𝓝 (-1)) := by
    have h2y_lim : Tendsto (fun y : ℝ ↦ 2 * y - q) (𝓝[<] q) (𝓝 q) := by
      have h1 : Tendsto (fun y : ℝ ↦ 2 * y - q) (𝓝 q) (𝓝 (2 * q - q)) :=
        ((tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_id : Tendsto id (𝓝 q) (𝓝 q))).sub
          (tendsto_const_nhds (x := q))
      simpa only [two_mul, add_sub_cancel_right] using h1.mono_left nhdsWithin_le_nhds
    have h2y_tend : Tendsto (fun y : ℝ ↦ 2 * y - q) (𝓝[<] q) (𝓝[<] q) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h2y_lim
        (by
          filter_upwards [self_mem_nhdsWithin] with y hy
          change 2 * y - q < q
          linarith [show y < q from hy])
    have h_sec_tend : Tendsto (fun y : ℝ ↦ (K y - K (2 * y - q)) / (q - y)) (𝓝[<] q) (𝓝 (-1)) := by
      have heq : (fun y : ℝ ↦ K y / (q - y) - 2 * (K (2 * y - q) / (q - (2 * y - q)))) =ᶠ[𝓝[<] q]
          fun y ↦ (K y - K (2 * y - q)) / (q - y) := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        have hqy : q - y ≠ 0 := sub_ne_zero.mpr (ne_of_gt hy)
        have h2qy : q - (2 * y - q) = 2 * (q - y) := by ring
        rw [h2qy]; field_simp [hqy]
      have h12 : Tendsto (fun y : ℝ ↦ K y / (q - y) - 2 * (K (2 * y - q) / (q - (2 * y - q))))
          (𝓝[<] q) (𝓝 (1 - 2 * 1)) := hK_div.sub ((hK_div.comp h2y_tend).const_mul (2 : ℝ))
      have h12' := h12.congr' heq
      norm_num at h12'
      exact h12'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low_tend h_sec_tend
      (by filter_upwards [Ioo_mem_nhdsLT hq0] with y hy; exact (hDp_ge y hy).trans (hDp_le_Dm y hy))
      ?_
    filter_upwards [Ioo_mem_nhdsLT (by linarith : q / 2 < q)] with y hy
    have hy0 : 0 < y := by linarith [hy.1]
    have h2y0 : 0 ≤ 2 * y - q := by linarith [hy.1]
    have h2yq : 2 * y - q < q := by linarith [hy.2]
    have h2yy : 2 * y - q < y := by linarith [hy.2]
    have hle := hconv.slope_le_of_hasDerivWithinAt_Iio ⟨h2y0, h2yq⟩
      ⟨hy0.le, hy.2⟩ h2yy (hDm_has y ⟨hy0, hy.2⟩).neg
    simp only [Pi.neg_apply, slope_def_field] at hle
    have hdiff : y - (2 * y - q) = q - y := by ring
    rw [hdiff] at hle
    have hneg : (-K y - -K (2 * y - q)) / (q - y) = -((K y - K (2 * y - q)) / (q - y)) := by ring
    linarith
  have hDp_tend : Tendsto Dp (𝓝[<] q) (𝓝 (-1)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low_tend hDm_tend
      (by filter_upwards [Ioo_mem_nhdsLT hq0] with y hy; exact hDp_ge y hy)
      (by filter_upwards [Ioo_mem_nhdsLT hq0] with y hy; exact hDp_le_Dm y hy)
  exact ⟨hDp_has, hDm_has, hDp_le_Dm, hDp_tend, hDm_tend⟩

private lemma hasDerivAt_gwKolmogorovLimit_and_tendsto (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (h0 : 0 < μ {0}) (h01 : μ.real {0} + μ.real {1} < 1) (hm : offspringMean μ ≠ 1)
    (hfin : gwExtinctionProb μ < 1 ∨ Integrable (fun k : ℕ ↦ (k.descFactorial 2 : ℝ)) μ) :
    (∀ s ∈ Ioo 0 (gwExtinctionProb μ),
      HasDerivAt (gwKolmogorovLimit μ) (deriv (gwKolmogorovLimit μ) s) s) ∧
    Tendsto (deriv (gwKolmogorovLimit μ)) (𝓝[<] (gwExtinctionProb μ)) (𝓝 (-1)) := by
  set q := gwExtinctionProb μ
  set γ := gwExtinctionSlope μ
  set K := gwKolmogorovLimit μ
  let Dp : ℝ → ℝ := fun x ↦ derivWithin K (Ioi x) x
  let Dm : ℝ → ℝ := fun x ↦ derivWithin K (Iio x) x
  have hq0 : 0 < q := gwExtinctionProb_pos_of_singleton_zero_pos μ h0
  have hq1 : q ≤ 1 := (gwExtinctionProb_mem_Icc μ).2
  have hγ0 : 0 < γ := gwExtinctionSlope_pos μ h0 h01
  obtain ⟨hDp_has, hDm_has, hDp_le_Dm, hDp_tend, hDm_tend⟩ :=
    oneSidedDeriv_gwKolmogorovLimit_props μ h0 h01 hm hfin
  -- Step 1: Schröder's equation forces the derivative jump `Dm - Dp` to grow along `G`.
  have h_gap_step : ∀ x ∈ Ioo 0 q,
      Dm x - Dp x ≤ Dm (TauCeti.Probability.pgf id μ x) - Dp (TauCeti.Probability.pgf id μ x) := by
    intro x hx
    let gx := TauCeti.Probability.pgf id μ x
    have hgx_mem : gx ∈ Ioo 0 q := pgf_mem_Ioo_of_mem_Ioo μ h01 hx
    have hG_deriv := pgf_hasDerivAt (μ := μ) ⟨by linarith [hx.1], hx.2.trans_le hq1⟩
    have hdG_le : deriv (TauCeti.Probability.pgf id μ) x ≤ γ :=
      deriv_pgf_le_gwExtinctionSlope μ ⟨hx.1.le, hx.2⟩
    have hsupp := exists_two_le_singleton_ne_zero_of_add_lt_one μ h01
    have hmaps_p : MapsTo (TauCeti.Probability.pgf id μ) (Ioo x q) (Ioi gx) := fun t ht ↦
      strictMonoOn_pgf_Icc_unit μ hsupp
        ⟨hx.1.le, hx.2.le.trans hq1⟩ ⟨hx.1.le.trans ht.1.le, ht.2.le.trans hq1⟩ ht.1
    have hmaps_m : MapsTo (TauCeti.Probability.pgf id μ) (Ioo 0 x) (Iio gx) := fun t ht ↦
      strictMonoOn_pgf_Icc_unit μ hsupp
        ⟨ht.1.le, (ht.2.trans hx.2).le.trans hq1⟩ ⟨hx.1.le, hx.2.le.trans hq1⟩ ht.2
    have h_comp_p := ((hDp_has gx hgx_mem).comp x hG_deriv.hasDerivWithinAt hmaps_p
      ).mono_of_mem_nhdsWithin (Ioo_mem_nhdsGT hx.2)
    have h_comp_m := ((hDm_has gx hgx_mem).comp x hG_deriv.hasDerivWithinAt hmaps_m
      ).mono_of_mem_nhdsWithin (Ioo_mem_nhdsLT hx.1)
    have hsch_eq : ∀ᶠ t in 𝓝 x, K (TauCeti.Probability.pgf id μ t) = γ * K t := by
      filter_upwards [Ioo_mem_nhds hx.1 (hx.2.trans_le hq1)] with t ht
      exact gwKolmogorovLimit_pgf μ h0 h01 hm ⟨ht.1.le, ht.2⟩
    have h_rhs_p := ((hDp_has x hx).const_mul γ).congr_of_eventuallyEq
      (hsch_eq.filter_mono nhdsWithin_le_nhds)
      (gwKolmogorovLimit_pgf μ h0 h01 hm ⟨hx.1.le, hx.2.trans_le hq1⟩)
    have h_rhs_m := ((hDm_has x hx).const_mul γ).congr_of_eventuallyEq
      (hsch_eq.filter_mono nhdsWithin_le_nhds)
      (gwKolmogorovLimit_pgf μ h0 h01 hm ⟨hx.1.le, hx.2.trans_le hq1⟩)
    have heq_p : Dp gx * deriv (TauCeti.Probability.pgf id μ) x = γ * Dp x :=
      (h_comp_p.derivWithin (uniqueDiffWithinAt_Ioi x)).symm.trans
        (h_rhs_p.derivWithin (uniqueDiffWithinAt_Ioi x))
    have heq_m : Dm gx * deriv (TauCeti.Probability.pgf id μ) x = γ * Dm x :=
      (h_comp_m.derivWithin (uniqueDiffWithinAt_Iio x)).symm.trans
        (h_rhs_m.derivWithin (uniqueDiffWithinAt_Iio x))
    have hgap_nn : 0 ≤ Dm gx - Dp gx := sub_nonneg.mpr (hDp_le_Dm gx hgx_mem)
    nlinarith
  -- Step 2: Iterate along `G^[n] s → q⁻` to collapse `Dm s = Dp s`.
  have h_has : ∀ s ∈ Ioo 0 q, HasDerivAt K (Dp s) s := fun s hs ↦ by
    have h_gap_iter : ∀ n : ℕ,
        Dm s - Dp s ≤ Dm ((TauCeti.Probability.pgf id μ)^[n] s) -
          Dp ((TauCeti.Probability.pgf id μ)^[n] s) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        have hsn := iterate_pgf_mem_Ico μ h01 ⟨hs.1.le, hs.2⟩ n
        exact ih.trans (h_gap_step _ ⟨hs.1.trans_le
          (iterate_pgf_monotone_nat μ h01 ⟨hs.1.le, hs.2⟩ (Nat.zero_le n)), hsn.2⟩)
    have htend_sn : Tendsto (fun n : ℕ ↦ (TauCeti.Probability.pgf id μ)^[n] s) atTop (𝓝[<] q) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_iterate_pgf_of_mem_Ico μ h01 ⟨hs.1.le, hs.2.trans_le hq1⟩)
        (Eventually.of_forall fun n ↦ (iterate_pgf_mem_Ico μ h01 ⟨hs.1.le, hs.2⟩ n).2)
    have hgap_tend : Tendsto (fun n : ℕ ↦ Dm ((TauCeti.Probability.pgf id μ)^[n] s) -
        Dp ((TauCeti.Probability.pgf id μ)^[n] s)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, Dp, Dm, sub_self] using
        (hDm_tend.comp htend_sn).sub (hDp_tend.comp htend_sn)
    have hgap_eq : Dm s = Dp s :=
      le_antisymm (sub_nonpos.mp (ge_of_tendsto hgap_tend (Eventually.of_forall h_gap_iter)))
        (hDp_le_Dm s hs)
    have hIci := hasDerivWithinAt_Ioi_iff_Ici.mp (hDp_has s hs)
    have hIic := hasDerivWithinAt_Iio_iff_Iic.mp ((hDm_has s hs).congr_deriv hgap_eq)
    have huniv := hIci.union hIic
    rwa [Ici_union_Iic, hasDerivWithinAt_univ] at huniv
  refine ⟨fun s hs ↦ ?_, hDp_tend.congr' ?_⟩
  · have h := h_has s hs
    rwa [h.deriv]
  · filter_upwards [Ioo_mem_nhdsLT hq0] with s hs
    exact (h_has s hs).deriv.symm

/-- Interior differentiability of `gwKolmogorovLimit μ` on `Ioo 0 (gwExtinctionProb μ)`:
for every `s ∈ Ioo 0 (gwExtinctionProb μ)`,
`HasDerivAt (gwKolmogorovLimit μ) (deriv (gwKolmogorovLimit μ) s) s`. -/
theorem hasDerivAt_gwKolmogorovLimit (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (h0 : 0 < μ {0}) (h01 : μ.real {0} + μ.real {1} < 1) (hm : offspringMean μ ≠ 1)
    (hfin : gwExtinctionProb μ < 1 ∨ Integrable (fun k : ℕ ↦ (k.descFactorial 2 : ℝ)) μ)
    {s : ℝ} (hs : s ∈ Ioo 0 (gwExtinctionProb μ)) :
    HasDerivAt (gwKolmogorovLimit μ) (deriv (gwKolmogorovLimit μ) s) s :=
  (hasDerivAt_gwKolmogorovLimit_and_tendsto μ h0 h01 hm hfin).1 s hs

/-- Right-hand differentiability of `gwKolmogorovLimit μ` at `s = 0` via Schröder's equation and
interior differentiability at `TauCeti.Probability.pgf id μ 0 ∈ Ioo 0 (gwExtinctionProb μ)`. -/
theorem hasDerivWithinAt_gwKolmogorovLimit_zero (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (h0 : 0 < μ {0}) (h01 : μ.real {0} + μ.real {1} < 1) (hm : offspringMean μ ≠ 1)
    (hfin : gwExtinctionProb μ < 1 ∨ Integrable (fun k : ℕ ↦ (k.descFactorial 2 : ℝ)) μ) :
    HasDerivWithinAt (gwKolmogorovLimit μ)
      ((deriv (TauCeti.Probability.pgf id μ) 0 / gwExtinctionSlope μ) *
        deriv (gwKolmogorovLimit μ) (TauCeti.Probability.pgf id μ 0)) (Ici 0) 0 := by
  have hq0 : 0 < gwExtinctionProb μ := gwExtinctionProb_pos_of_singleton_zero_pos μ h0
  have hq1 : gwExtinctionProb μ ≤ 1 := (gwExtinctionProb_mem_Icc μ).2
  have hγ0 : 0 < gwExtinctionSlope μ := gwExtinctionSlope_pos μ h0 h01
  have hp0_mem := pgf_zero_mem_Ioo μ h0 h01
  have hcomp := (hasDerivAt_gwKolmogorovLimit μ h0 h01 hm hfin hp0_mem).comp 0
    (pgf_hasDerivAt (μ := μ) ⟨by norm_num, by norm_num⟩)
  have hsch_eq : (fun t ↦ gwKolmogorovLimit μ (TauCeti.Probability.pgf id μ t)) =ᶠ[𝓝[≥] 0]
      fun t ↦ gwExtinctionSlope μ * gwKolmogorovLimit μ t := by
    filter_upwards [Ico_mem_nhdsGE hq0] with t ht
    exact gwKolmogorovLimit_pgf μ h0 h01 hm ⟨ht.1, ht.2.trans_le hq1⟩
  have hmul_deriv := hcomp.hasDerivWithinAt.congr_of_eventuallyEq hsch_eq.symm
    (gwKolmogorovLimit_pgf μ h0 h01 hm ⟨le_rfl, hq0.trans_le hq1⟩).symm
  refine ((hmul_deriv.const_mul (gwExtinctionSlope μ)⁻¹).congr_deriv (by
    field_simp [hγ0.ne'])).congr (fun t _ ↦ ?_) ?_
  · simp [hγ0.ne']
  · simp [hγ0.ne']

/-! ### Convergence of scaled iterate derivatives -/

private lemma iterate_pgf_hasDerivAt (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h01 : μ.real {0} + μ.real {1} < 1) (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (TauCeti.Probability.pgf id μ)^[n] x ∈ Ioo (-1 : ℝ) 1 ∧
      DifferentiableAt ℝ ((TauCeti.Probability.pgf id μ)^[n]) x := by
  induction n with
  | zero => exact ⟨hx, differentiableAt_id⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hmem_abs : |TauCeti.Probability.pgf id μ ((TauCeti.Probability.pgf id μ)^[n] x)| < 1 := by
      set y := (TauCeti.Probability.pgf id μ)^[n] x
      have habs : |y| < 1 := abs_lt.mpr ih.1
      have h1 : HasSum (fun k : ℕ ↦ μ.real {k} * (1 : ℝ) ^ k) 1 := by
        simpa only [TauCeti.Probability.pgf_one, measureReal_def, measure_univ,
          ENNReal.toReal_one] using TauCeti.Probability.hasSum_pgf μ (t := 1) (by norm_num)
      obtain ⟨k₀, hk₀2, hk₀nz⟩ := exists_two_le_singleton_ne_zero_of_add_lt_one μ h01
      have hk₀_pos : 0 < μ.real {k₀} := by
        rw [measureReal_def]; exact ENNReal.toReal_pos hk₀nz (measure_ne_top μ _)
      have hsum_abs := TauCeti.Probability.hasSum_pgf μ (t := |y|) (by simpa using habs.le)
      have hlt_one : TauCeti.Probability.pgf id μ |y| < 1 := by
        rw [← hsum_abs.tsum_eq, ← h1.tsum_eq]
        refine hsum_abs.summable.tsum_lt_tsum (i := k₀) (fun k ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) habs.le k) measureReal_nonneg) ?_ h1.summable
        have hpow_lt : |y| ^ k₀ < (1 : ℝ) ^ k₀ := by
          simpa only [one_pow] using pow_lt_pow_left₀ habs (abs_nonneg y) (by omega : k₀ ≠ 0)
        exact mul_lt_mul_of_pos_left hpow_lt hk₀_pos
      have hle_abs : |TauCeti.Probability.pgf id μ y| ≤ TauCeti.Probability.pgf id μ |y| := by
        rw [TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_def]
        refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
          (Eventually.of_forall fun _ ↦ by positivity)
          (TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id
            (by simpa using habs.le))
          (Eventually.of_forall fun k ↦ by simp [abs_pow]))
      exact hle_abs.trans_lt hlt_one
    refine ⟨abs_lt.mp hmem_abs, ?_⟩
    have hG := (TauCeti.Probability.analyticOnNhd_pgf μ ((TauCeti.Probability.pgf id μ)^[n] x)
      ih.1).differentiableAt
    have hcomp : ((TauCeti.Probability.pgf id μ)^[n + 1]) =
        TauCeti.Probability.pgf id μ ∘ (TauCeti.Probability.pgf id μ)^[n] := by
      funext t; rw [Function.iterate_succ_apply', Function.comp_apply]
    rw [hcomp]
    exact hG.comp x ih.2

/-- Convergence of scaled iterate derivatives on `Ioo 0 (gwExtinctionProb μ)`:
`deriv ((TauCeti.Probability.pgf id μ)^[n]) s / (gwExtinctionSlope μ) ^ n →
- deriv (gwKolmogorovLimit μ) s`. -/
theorem tendsto_deriv_iterate_pgf_div_pow (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (h0 : 0 < μ {0}) (h01 : μ.real {0} + μ.real {1} < 1) (hm : offspringMean μ ≠ 1)
    (hfin : gwExtinctionProb μ < 1 ∨ Integrable (fun k : ℕ ↦ (k.descFactorial 2 : ℝ)) μ)
    {s : ℝ} (hs : s ∈ Ioo 0 (gwExtinctionProb μ)) :
    Tendsto (fun n : ℕ ↦ deriv ((TauCeti.Probability.pgf id μ)^[n]) s / (gwExtinctionSlope μ) ^ n)
      atTop (𝓝 (-deriv (gwKolmogorovLimit μ) s)) := by
  set q := gwExtinctionProb μ
  set γ := gwExtinctionSlope μ
  set K := gwKolmogorovLimit μ
  have hq1 : q ≤ 1 := (gwExtinctionProb_mem_Icc μ).2
  have hγ0 : 0 < γ := gwExtinctionSlope_pos μ h0 h01
  let f : ℕ → ℝ → ℝ := fun n x ↦ gwResidual μ n x / γ ^ n
  let f' : ℕ → ℝ → ℝ := fun n x ↦ -deriv ((TauCeti.Probability.pgf id μ)^[n]) x / γ ^ n
  -- Step 1: Each scaled residual `f n` is concave on `[0, q)` and differentiable on `(-1, 1)`.
  have hf_conc : ∀ n : ℕ, ConcaveOn ℝ (Ico 0 q) (f n) := fun n ↦ by
    refine ⟨convex_Ico 0 q, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hconv := (convexOn_iterate_pgf_Icc_unit μ n).2
      ⟨hx.1, hx.2.le.trans hq1⟩ ⟨hy.1, hy.2.le.trans hq1⟩ ha hb hab
    simp only [f, gwResidual_apply, smul_eq_mul] at hconv ⊢
    have hq_eq : q = a * q + b * q := by calc
      q = (a + b) * q := by rw [hab, one_mul]
      _ = a * q + b * q := add_mul a b q
    have hnum : a * (q - (TauCeti.Probability.pgf id μ)^[n] x) +
        b * (q - (TauCeti.Probability.pgf id μ)^[n] y) ≤
        q - (TauCeti.Probability.pgf id μ)^[n] (a * x + b * y) := by linarith
    have hdiv := div_le_div_of_nonneg_right hnum (pow_nonneg hγ0.le n)
    calc
      a * ((q - (TauCeti.Probability.pgf id μ)^[n] x) / γ ^ n) +
          b * ((q - (TauCeti.Probability.pgf id μ)^[n] y) / γ ^ n)
        = (a * (q - (TauCeti.Probability.pgf id μ)^[n] x) +
            b * (q - (TauCeti.Probability.pgf id μ)^[n] y)) / γ ^ n := by ring
      _ ≤ _ := hdiv
  have hf_diff : ∀ n : ℕ, ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt (f n) (f' n x) x := fun n x hx ↦ by
    have hdiff := (iterate_pgf_hasDerivAt μ h01 n hx).2
    have h1 : HasDerivAt (fun t ↦ q - (TauCeti.Probability.pgf id μ)^[n] t)
        (0 - deriv ((TauCeti.Probability.pgf id μ)^[n]) x) x :=
      (hasDerivAt_const x q).sub hdiff.hasDerivAt
    have h1' : HasDerivAt (fun t ↦ gwResidual μ n t)
        (-deriv ((TauCeti.Probability.pgf id μ)^[n]) x) x := by
      simpa only [gwResidual_apply, zero_sub] using h1
    exact (h1'.div_const (γ ^ n)).congr_deriv (by ring)
  -- Step 2: Sandwich `f' n s` between forward/backward difference quotients of `f n`.
  have hf'_tend : Tendsto (fun n : ℕ ↦ f' n s) atTop (𝓝 (deriv K s)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hK_has := hasDerivAt_gwKolmogorovLimit μ h0 h01 hm hfin hs
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (hasDerivAt_iff_tendsto_slope.mp hK_has) (ε / 2) (half_pos hε)
    let h := min (δ / 2) (min (s / 2) ((q - s) / 2))
    have hh0 : 0 < h := lt_min (half_pos hδ) (lt_min (half_pos hs.1) (half_pos (sub_pos.mpr hs.2)))
    have hle0 : h ≤ δ / 2 := min_le_left _ _
    have hle1 : h ≤ s / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hle2 : h ≤ (q - s) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hs_sub : s - h ∈ Ico 0 q := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hs_add : s + h ∈ Ico 0 q := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hK_add : deriv K s - ε / 2 < (K (s + h) - K s) / h := by
      have hd : dist (s + h) s < δ := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh0]; linarith
      have hb := hball (by simp [hh0.ne']) hd
      rw [Real.dist_eq, slope_def_field, add_sub_cancel_left, abs_lt] at hb
      linarith
    have hK_sub : (K s - K (s - h)) / h < deriv K s + ε / 2 := by
      have hd : dist (s - h) s < δ := by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hh0]; linarith
      have hb := hball (by simp [hh0.ne']) hd
      rw [Real.dist_eq, slope_def_field, abs_lt] at hb
      have heq : (K (s - h) - K s) / (s - h - s) = (K s - K (s - h)) / h := by ring
      linarith
    have ht_s := tendsto_gwResidual_div_pow_of_mem_Ico μ h0 h01 ⟨hs.1.le, hs.2⟩
    have ht_add := tendsto_gwResidual_div_pow_of_mem_Ico μ h0 h01 hs_add
    have ht_sub := tendsto_gwResidual_div_pow_of_mem_Ico μ h0 h01 hs_sub
    have hlim_add : Tendsto (fun n : ℕ ↦ (f n (s + h) - f n s) / h) atTop
        (𝓝 ((K (s + h) - K s) / h)) := (ht_add.sub ht_s).div_const h
    have hlim_sub : Tendsto (fun n : ℕ ↦ (f n s - f n (s - h)) / h) atTop
        (𝓝 ((K s - K (s - h)) / h)) := (ht_s.sub ht_sub).div_const h
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hlim_add.eventually (lt_mem_nhds hK_add))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hlim_sub.eventually (gt_mem_nhds hK_sub))
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hf_has_s := hf_diff n s ⟨by linarith [hs.1], hs.2.trans_le hq1⟩
    have hlo : (f n (s + h) - f n s) / h ≤ f' n s := by
      have := (hf_conc n).slope_le_of_hasDerivAt ⟨hs.1.le, hs.2⟩ hs_add (by linarith) hf_has_s
      simpa [slope_def_field] using this
    have hhi : f' n s ≤ (f n s - f n (s - h)) / h := by
      have := (hf_conc n).le_slope_of_hasDerivAt hs_sub ⟨hs.1.le, hs.2⟩ (by linarith) hf_has_s
      simpa [slope_def_field] using this
    have h1 := hN₁ n ((le_max_left _ _).trans hn)
    have h2 := hN₂ n ((le_max_right _ _).trans hn)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have heq : (fun n : ℕ ↦ deriv ((TauCeti.Probability.pgf id μ)^[n]) s / γ ^ n) =
      fun n ↦ -f' n s := by funext n; dsimp [f']; ring
  rw [heq]
  exact hf'_tend.neg

/-- Convergence of scaled iterate derivatives at `s = 0`:
`deriv ((TauCeti.Probability.pgf id μ)^[n]) 0 / (gwExtinctionSlope μ) ^ n →
-((deriv (TauCeti.Probability.pgf id μ) 0 / gwExtinctionSlope μ) *
  deriv (gwKolmogorovLimit μ) (TauCeti.Probability.pgf id μ 0))`. -/
theorem tendsto_deriv_iterate_pgf_zero_div_pow (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (h0 : 0 < μ {0}) (h01 : μ.real {0} + μ.real {1} < 1) (hm : offspringMean μ ≠ 1)
    (hfin : gwExtinctionProb μ < 1 ∨ Integrable (fun k : ℕ ↦ (k.descFactorial 2 : ℝ)) μ) :
    Tendsto (fun n : ℕ ↦ deriv ((TauCeti.Probability.pgf id μ)^[n]) 0 / (gwExtinctionSlope μ) ^ n)
      atTop (𝓝 (-((deriv (TauCeti.Probability.pgf id μ) 0 / gwExtinctionSlope μ) *
        deriv (gwKolmogorovLimit μ) (TauCeti.Probability.pgf id μ 0)))) := by
  have hγ0 : 0 < gwExtinctionSlope μ := gwExtinctionSlope_pos μ h0 h01
  have hp0_mem := pgf_zero_mem_Ioo μ h0 h01
  have ht := (tendsto_deriv_iterate_pgf_div_pow μ h0 h01 hm hfin hp0_mem).const_mul
    (deriv (TauCeti.Probability.pgf id μ) 0 / gwExtinctionSlope μ)
  have ht_eq : (fun n : ℕ ↦ (deriv (TauCeti.Probability.pgf id μ) 0 / gwExtinctionSlope μ) *
      (deriv ((TauCeti.Probability.pgf id μ)^[n]) (TauCeti.Probability.pgf id μ 0) /
        gwExtinctionSlope μ ^ n)) =
      fun n : ℕ ↦ deriv ((TauCeti.Probability.pgf id μ)^[n + 1]) 0 /
        gwExtinctionSlope μ ^ (n + 1) := by
    funext n
    have hcomp : ((TauCeti.Probability.pgf id μ)^[n + 1]) =
        ((TauCeti.Probability.pgf id μ)^[n]) ∘ (TauCeti.Probability.pgf id μ) := by
      funext x; rw [Function.iterate_succ_apply, Function.comp_apply]
    have hp0_unit : TauCeti.Probability.pgf id μ 0 ∈ Ioo (-1 : ℝ) 1 :=
      ⟨by linarith [hp0_mem.1], hp0_mem.2.trans_le (gwExtinctionProb_mem_Icc μ).2⟩
    have hdiff_n := (iterate_pgf_hasDerivAt μ h01 n hp0_unit).2
    have hdiff_0 := (pgf_hasDerivAt (μ := μ) (z := 0) ⟨by norm_num, by norm_num⟩).differentiableAt
    rw [hcomp, deriv_comp 0 hdiff_n hdiff_0, pow_succ']
    field_simp [hγ0.ne']
  rw [ht_eq] at ht
  have htend_res := (tendsto_add_atTop_iff_nat 1 (f := fun n : ℕ ↦
    deriv ((TauCeti.Probability.pgf id μ)^[n]) 0 / gwExtinctionSlope μ ^ n)).mp ht
  simpa only [mul_neg] using htend_res

/-! ### Second-order left-hand slope of `gwKolmogorovLimit` at `gwExtinctionProb μ` -/

private lemma sub_gwKolmogorovLimit_le_sq (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (h0 : 0 < μ {0}) (h01 : μ.real {0} + μ.real {1} < 1) (hm : offspringMean μ ≠ 1)
    (hfin : gwExtinctionProb μ < 1 ∨ Integrable (fun k : ℕ ↦ (k.descFactorial 2 : ℝ)) μ)
    {x : ℝ} (hx : x ∈ Ioo (gwExtinctionProb μ / 3) (gwExtinctionProb μ)) :
    (gwExtinctionProb μ - x) - gwKolmogorovLimit μ x ≤
      ((gwExtinctionSecondDeriv μ /
        (2 * deriv (TauCeti.Probability.pgf id μ) (gwExtinctionProb μ / 3))) /
        (1 - gwExtinctionSlope μ)) * (gwExtinctionProb μ - x) ^ 2 := by
  set q := gwExtinctionProb μ
  set γ := gwExtinctionSlope μ
  set K := gwKolmogorovLimit μ
  set s₀ := q / 3
  set C := (gwExtinctionSecondDeriv μ / (2 * deriv (TauCeti.Probability.pgf id μ) s₀)) / (1 - γ)
  have hq0 : 0 < q := gwExtinctionProb_pos_of_singleton_zero_pos μ h0
  have hq1 : q ≤ 1 := (gwExtinctionProb_mem_Icc μ).2
  have hγ0 : 0 < γ := gwExtinctionSlope_pos μ h0 h01
  have hγ1 : γ < 1 := gwExtinctionSlope_lt_one μ h01 hm
  have hs₀_mem : s₀ ∈ Ioo 0 q := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
  have hd_s₀ : 0 < deriv (TauCeti.Probability.pgf id μ) s₀ :=
    deriv_pgf_pos_of_pos μ h01 ⟨hs₀_mem.1, hs₀_mem.2.trans_le hq1⟩
  have hx_mem : x ∈ Ico 0 q := ⟨hs₀_mem.1.le.trans hx.1.le, hx.2⟩
  have hd_x := hd_s₀.trans_le (monotoneOn_deriv_pgf μ ⟨hs₀_mem.1.le, hs₀_mem.2.trans_le hq1⟩
    ⟨hx_mem.1, hx_mem.2.trans_le hq1⟩ hx.1.le)
  obtain ⟨hK_pos, _, hser_sum, _, hser_ub⟩ :=
    gwKolmogorovLimit_pos_and_bounds_of_deriv_pos μ h0 h01 hm hfin hx_mem hd_x
  have hser_le : gwUpperDeltaSeries μ x ≤ C := by
    have hgeom : Summable (fun n : ℕ ↦ γ ^ n *
        (gwExtinctionSecondDeriv μ / (2 * deriv (TauCeti.Probability.pgf id μ) s₀))) :=
      (summable_geometric_of_lt_one hγ0.le hγ1).mul_right _
    have hsum_val : ∑' n : ℕ, γ ^ n *
        (gwExtinctionSecondDeriv μ / (2 * deriv (TauCeti.Probability.pgf id μ) s₀)) = C := by
      rw [tsum_mul_right, tsum_geometric_of_lt_one hγ0.le hγ1, inv_eq_one_div]
      dsimp [C]; ring
    rw [← hsum_val]
    refine hser_sum.tsum_le_tsum (fun n ↦ ?_) hgeom
    have hsn := iterate_pgf_mem_Ico μ h01 hx_mem n
    have hdsn := monotoneOn_deriv_pgf μ ⟨hs₀_mem.1.le, hs₀_mem.2.trans_le hq1⟩
      ⟨hsn.1, hsn.2.trans_le hq1⟩
      (hx.1.le.trans (iterate_pgf_monotone_nat μ h01 hx_mem (Nat.zero_le n)))
    exact mul_le_mul_of_nonneg_left (gwUpperDelta_le_const μ h0 hfin hsn hd_s₀ hdsn)
      (pow_nonneg hγ0.le n)
  have hqx : 0 < q - x := sub_pos.mpr hx.2
  have hmul := mul_le_mul_of_nonneg_right (hser_ub.trans hser_le) (mul_pos hK_pos hqx).le
  have hid : (1 / K x - 1 / (q - x)) * (K x * (q - x)) = (q - x) - K x := by
    have hKx : K x ≠ 0 := hK_pos.ne'
    field_simp [hKx, hqx.ne']
  rw [hid] at hmul
  exact hmul.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (gwKolmogorovLimit_le_sub μ h0 h01 hx_mem) hqx.le)
    (div_nonneg (div_nonneg (gwExtinctionSecondDeriv_nonneg μ)
      (mul_pos two_pos hd_s₀).le) (sub_pos.mpr hγ1).le) |>.trans_eq (by ring))

private lemma one_add_deriv_gwKolmogorovLimit_div_bounds (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (h0 : 0 < μ {0}) (h01 : μ.real {0} + μ.real {1} < 1) (hm : offspringMean μ ≠ 1)
    (hfin : gwExtinctionProb μ < 1 ∨ Integrable (fun k : ℕ ↦ (k.descFactorial 2 : ℝ)) μ)
    {s : ℝ} (hs : s ∈ Ioo (2 * gwExtinctionProb μ / 3) (gwExtinctionProb μ)) :
    0 ≤ (1 + deriv (gwKolmogorovLimit μ) s) / (gwExtinctionProb μ - s) ∧
      (1 + deriv (gwKolmogorovLimit μ) s) / (gwExtinctionProb μ - s) ≤
        4 * ((gwExtinctionSecondDeriv μ /
          (2 * deriv (TauCeti.Probability.pgf id μ) (gwExtinctionProb μ / 3))) /
          (1 - gwExtinctionSlope μ)) := by
  set q := gwExtinctionProb μ
  set K := gwKolmogorovLimit μ
  set C := (gwExtinctionSecondDeriv μ /
    (2 * deriv (TauCeti.Probability.pgf id μ) (q / 3))) / (1 - gwExtinctionSlope μ)
  have hq0 : 0 < q := gwExtinctionProb_pos_of_singleton_zero_pos μ h0
  have hK_and_t := hasDerivAt_gwKolmogorovLimit_and_tendsto μ h0 h01 hm hfin
  have hconc : ConcaveOn ℝ (Ico 0 q) K := concaveOn_gwKolmogorovLimit μ h0 h01
  have hanti_dK : AntitoneOn (deriv K) (Ioo 0 q) :=
    (hconc.subset Ioo_subset_Ico_self (convex_Ioo 0 q)).antitoneOn_deriv
      fun x hx ↦ (hK_and_t.1 x hx).differentiableAt
  have hs_mem : s ∈ Ioo 0 q := ⟨by linarith [hs.1], hs.2⟩
  have hdK_ge : -1 ≤ deriv K s := by
    refine le_of_tendsto hK_and_t.2 ?_
    filter_upwards [Ioo_mem_nhdsLT hs.2] with y hy
    exact hanti_dK hs_mem ⟨hs_mem.1.trans hy.1, hy.2⟩ hy.1.le
  have hqx : 0 < q - s := sub_pos.mpr hs.2
  refine ⟨div_nonneg (by linarith) hqx.le, ?_⟩
  let x := 2 * s - q
  have hx_mem : x ∈ Ioo (q / 3) q := ⟨by dsimp [x]; linarith [hs.1], by dsimp [x]; linarith [hs.2]⟩
  have hconc_slope : deriv K s ≤ (K s - K x) / (s - x) := by
    have h := hconc.deriv_le_slope ⟨by linarith [hx_mem.1], hx_mem.2⟩
      ⟨hs_mem.1.le, hs_mem.2⟩ (by dsimp [x]; linarith [hs.2])
      (hK_and_t.1 s hs_mem).differentiableAt
    simpa [slope_def_field] using h
  have hsx : s - x = q - s := by dsimp [x]; ring
  have hqx2 : q - x = 2 * (q - s) := by dsimp [x]; ring
  have hKs_le := gwKolmogorovLimit_le_sub μ h0 h01 ⟨hs_mem.1.le, hs_mem.2⟩
  have h1d : 1 + deriv K s ≤ ((q - x) - K x) / (q - s) := by
    rw [hsx] at hconc_slope
    have h1 : 1 + (K s - K x) / (q - s) = (((q - x) - K x) - ((q - s) - K s)) / (q - s) := by
      field_simp [hqx.ne']; linarith [hqx2]
    have h2 : (((q - x) - K x) - ((q - s) - K s)) / (q - s) ≤ ((q - x) - K x) / (q - s) :=
      div_le_div_of_nonneg_right (by linarith) hqx.le
    linarith
  have hsub : (q - x) - K x ≤ C * (q - x) ^ 2 :=
    sub_gwKolmogorovLimit_le_sq μ h0 h01 hm hfin hx_mem
  rw [hqx2] at h1d hsub
  have h1d2 : 1 + deriv K s ≤ 4 * C * (q - s) := by
    refine h1d.trans ((div_le_div_of_nonneg_right hsub hqx.le).trans_eq ?_)
    field_simp [hqx.ne']; ring
  rwa [div_le_iff₀ hqx]

private lemma one_add_deriv_gwKolmogorovLimit_div_schroder_eq (μ : Measure ℕ)
    [HasFiniteOffspringMean μ] (h0 : 0 < μ {0}) (h01 : μ.real {0} + μ.real {1} < 1)
    (hm : offspringMean μ ≠ 1)
    (hfin : gwExtinctionProb μ < 1 ∨ Integrable (fun k : ℕ ↦ (k.descFactorial 2 : ℝ)) μ)
    {s : ℝ} (hs : s ∈ Ioo 0 (gwExtinctionProb μ)) :
    (1 + deriv (gwKolmogorovLimit μ) s) / (gwExtinctionProb μ - s) =
      ((deriv (TauCeti.Probability.pgf id μ) s / gwExtinctionSlope μ) *
        ((gwExtinctionProb μ - TauCeti.Probability.pgf id μ s) / (gwExtinctionProb μ - s))) *
        ((1 + deriv (gwKolmogorovLimit μ) (TauCeti.Probability.pgf id μ s)) /
          (gwExtinctionProb μ - TauCeti.Probability.pgf id μ s)) +
      (gwExtinctionSlope μ - deriv (TauCeti.Probability.pgf id μ) s) /
        (gwExtinctionSlope μ * (gwExtinctionProb μ - s)) := by
  set q := gwExtinctionProb μ
  set γ := gwExtinctionSlope μ
  set K := gwKolmogorovLimit μ
  set gs := TauCeti.Probability.pgf id μ s
  have hq1 : q ≤ 1 := (gwExtinctionProb_mem_Icc μ).2
  have hγ0 : 0 < γ := gwExtinctionSlope_pos μ h0 h01
  have hgs_mem : gs ∈ Ioo 0 q := pgf_mem_Ioo_of_mem_Ioo μ h01 hs
  have hcomp := (hasDerivAt_gwKolmogorovLimit μ h0 h01 hm hfin hgs_mem).comp s
    (pgf_hasDerivAt (μ := μ) ⟨by linarith [hs.1], hs.2.trans_le hq1⟩)
  have hsch_eq : (fun t ↦ K (TauCeti.Probability.pgf id μ t)) =ᶠ[𝓝 s] fun t ↦ γ * K t := by
    filter_upwards [Ioo_mem_nhds hs.1 (hs.2.trans_le hq1)] with t ht
    exact gwKolmogorovLimit_pgf μ h0 h01 hm ⟨ht.1.le, ht.2⟩
  have hrhs : HasDerivAt (fun t ↦ K (TauCeti.Probability.pgf id μ t)) (γ * deriv K s) s :=
    ((hasDerivAt_gwKolmogorovLimit μ h0 h01 hm hfin hs).const_mul γ).congr_of_eventuallyEq hsch_eq
  have hchain : deriv K gs * deriv (TauCeti.Probability.pgf id μ) s = γ * deriv K s :=
    hcomp.unique hrhs
  have hqx : q - s ≠ 0 := (sub_pos.mpr hs.2).ne'
  have hqgs : q - gs ≠ 0 := (sub_pos.mpr hgs_mem.2).ne'
  field_simp [hγ0.ne', hqx, hqgs]
  linarith

/-- Second-order derivative asymptotic at `gwExtinctionProb μ`:
`(1 + deriv (gwKolmogorovLimit μ) s) / (gwExtinctionProb μ - s) →
gwExtinctionSecondDeriv μ / (gwExtinctionSlope μ * (1 - gwExtinctionSlope μ))` as
`s → gwExtinctionProb μ` from below. -/
theorem tendsto_one_add_deriv_gwKolmogorovLimit_div (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (h0 : 0 < μ {0}) (h01 : μ.real {0} + μ.real {1} < 1) (hm : offspringMean μ ≠ 1)
    (hfin : gwExtinctionProb μ < 1 ∨ Integrable (fun k : ℕ ↦ (k.descFactorial 2 : ℝ)) μ) :
    Tendsto (fun s : ℝ ↦ (1 + deriv (gwKolmogorovLimit μ) s) / (gwExtinctionProb μ - s))
      (𝓝[<] (gwExtinctionProb μ))
      (𝓝 (gwExtinctionSecondDeriv μ / (gwExtinctionSlope μ * (1 - gwExtinctionSlope μ)))) := by
  set q := gwExtinctionProb μ
  set γ := gwExtinctionSlope μ
  set K := gwKolmogorovLimit μ
  have hq0 : 0 < q := gwExtinctionProb_pos_of_singleton_zero_pos μ h0
  have hq1 : q ≤ 1 := (gwExtinctionProb_mem_Icc μ).2
  have hγ0 : 0 < γ := gwExtinctionSlope_pos μ h0 h01
  have hγ1 : γ < 1 := gwExtinctionSlope_lt_one μ h01 hm
  let C : ℝ := (gwExtinctionSecondDeriv μ /
    (2 * deriv (TauCeti.Probability.pgf id μ) (q / 3))) / (1 - γ)
  let L : ℝ → ℝ := fun s ↦ (1 + deriv K s) / (q - s)
  let α : ℝ → ℝ := fun s ↦
    (deriv (TauCeti.Probability.pgf id μ) s / γ) * ((q - TauCeti.Probability.pgf id μ s) / (q - s))
  let β : ℝ → ℝ := fun s ↦ (γ - deriv (TauCeti.Probability.pgf id μ) s) / (γ * (q - s))
  -- Step 1: Bounds and left-hand limits of the affine Schröder coefficients `α` and `β`.
  have hα_bd : ∀ s ∈ Ioo 0 q, 0 ≤ α s ∧ α s ≤ γ := fun s hs ↦ by
    have hd_nn : 0 ≤ deriv (TauCeti.Probability.pgf id μ) s :=
      (deriv_pgf_pos_of_pos μ h01 ⟨hs.1, hs.2.trans_le hq1⟩).le
    have hd_le : deriv (TauCeti.Probability.pgf id μ) s ≤ γ :=
      deriv_pgf_le_gwExtinctionSlope μ ⟨hs.1.le, hs.2⟩
    have hgs_mem := iterate_pgf_mem_Ico μ h01 ⟨hs.1.le, hs.2⟩ 1
    have hgs_nn : 0 ≤ q - TauCeti.Probability.pgf id μ s :=
      sub_nonneg.mpr (by simpa only [Function.iterate_one] using hgs_mem.2.le)
    have hgs_le : (q - TauCeti.Probability.pgf id μ s) / (q - s) ≤ γ :=
      (div_le_iff₀ (sub_pos.mpr hs.2)).mpr (gwResidual_one_le_slope_mul μ ⟨hs.1.le, hs.2⟩)
    refine ⟨mul_nonneg (div_nonneg hd_nn hγ0.le) (div_nonneg hgs_nn (sub_pos.mpr hs.2).le), ?_⟩
    calc
      (deriv (TauCeti.Probability.pgf id μ) s / γ) *
          ((q - TauCeti.Probability.pgf id μ s) / (q - s))
        ≤ 1 * γ := mul_le_mul ((div_le_one hγ0).mpr hd_le) hgs_le
          (div_nonneg hgs_nn (sub_pos.mpr hs.2).le) zero_le_one
      _ = γ := one_mul γ
  have h_quot : Tendsto (fun s : ℝ ↦ (q - TauCeti.Probability.pgf id μ s) / (q - s))
      (𝓝[<] q) (𝓝 γ) := by
    have hlow : ∀ᶠ s in 𝓝[<] q, deriv (TauCeti.Probability.pgf id μ) s ≤
        (q - TauCeti.Probability.pgf id μ s) / (q - s) := by
      filter_upwards [Ioo_mem_nhdsLT hq0] with s hs
      exact (le_div_iff₀ (sub_pos.mpr hs.2)).mpr (deriv_mul_le_gwResidual_one μ ⟨hs.1.le, hs.2⟩)
    have hupp : ∀ᶠ s in 𝓝[<] q, (q - TauCeti.Probability.pgf id μ s) / (q - s) ≤ γ := by
      filter_upwards [Ioo_mem_nhdsLT hq0] with s hs
      exact (div_le_iff₀ (sub_pos.mpr hs.2)).mpr (gwResidual_one_le_slope_mul μ ⟨hs.1.le, hs.2⟩)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_deriv_pgf_nhdsLT_gwExtinctionProb μ) tendsto_const_nhds hlow hupp
  have hα_tend : Tendsto α (𝓝[<] q) (𝓝 γ) := by
    have h1 := ((tendsto_deriv_pgf_nhdsLT_gwExtinctionProb μ).div_const γ).mul h_quot
    change Tendsto α (𝓝[<] q) (𝓝 ((γ / γ) * γ)) at h1
    rwa [div_self hγ0.ne', one_mul] at h1
  have hβ_tend : Tendsto β (𝓝[<] q) (𝓝 (gwExtinctionSecondDeriv μ / γ)) := by
    have h_quot2 : Tendsto (fun s : ℝ ↦ (γ - deriv (TauCeti.Probability.pgf id μ) s) / (q - s))
        (𝓝[<] q) (𝓝 (gwExtinctionSecondDeriv μ)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (tendsto_iteratedDeriv_two_pgf_nhdsLT_gwExtinctionProb μ hfin) tendsto_const_nhds ?_ ?_
      · filter_upwards [Ioo_mem_nhdsLT hq0] with s hs
        exact (second_order_bounds_on_Ico μ hq0 hfin ⟨hs.1.le, hs.2⟩).1
      · filter_upwards [Ioo_mem_nhdsLT hq0] with s hs
        exact (second_order_bounds_on_Ico μ hq0 hfin ⟨hs.1.le, hs.2⟩).2
    simpa [β, div_div, mul_comm γ] using h_quot2.div_const γ
  -- Step 2: Set up the `ε`-`δ` affine contraction near `q⁻`.
  let Lstar : ℝ := gwExtinctionSecondDeriv μ / (γ * (1 - γ))
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have h_err_tend : Tendsto
      (fun s : ℝ ↦ |α s - γ| * |Lstar| + |β s - gwExtinctionSecondDeriv μ / γ|)
      (𝓝[<] q) (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ |α s - γ| * |Lstar| + |β s - gwExtinctionSecondDeriv μ / γ|)
        (𝓝[<] q) (𝓝 (|γ - γ| * |Lstar| +
          |gwExtinctionSecondDeriv μ / γ - gwExtinctionSecondDeriv μ / γ|)) :=
      (((hα_tend.sub tendsto_const_nhds).abs.mul_const |Lstar|).add
        (hβ_tend.sub tendsto_const_nhds).abs)
    simpa only [sub_self, abs_zero, zero_mul, add_zero] using h1
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp h_err_tend
    (ε * (1 - γ) / 2) (by positivity)
  let δ := min δ₁ (q / 3)
  have hδ : 0 < δ := lt_min hδ₁ (by linarith)
  have hd_s₀ : 0 < deriv (TauCeti.Probability.pgf id μ) (q / 3) :=
    deriv_pgf_pos_of_pos μ h01 ⟨by linarith, (by linarith : q / 3 < q).trans_le hq1⟩
  have hC0 : 0 ≤ C := div_nonneg (div_nonneg (gwExtinctionSecondDeriv_nonneg μ)
    (mul_pos two_pos hd_s₀).le) (sub_pos.mpr hγ1).le
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < ε / (2 * (4 * C + |Lstar| + 1)) by positivity) hγ1
  refine ⟨δ, hδ, fun {s} hs_lt hds ↦ ?_⟩
  have hs_mem_q : q - s < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt), neg_sub] at hds
    exact hds
  have hstep : ∀ t ∈ Ioo (q - δ) q,
      |L t - Lstar| ≤ γ * |L (TauCeti.Probability.pgf id μ t) - Lstar| + ε * (1 - γ) / 2 := by
    intro t ht
    have ht0 : t ∈ Ioo 0 q := ⟨by linarith [ht.1, min_le_right δ₁ (q / 3)], ht.2⟩
    have hLstar : Lstar = γ * Lstar + gwExtinctionSecondDeriv μ / γ := by
      dsimp [Lstar]; field_simp [hγ0.ne', (sub_pos.mpr hγ1).ne']; ring
    have hL_eq : L t = α t * L (TauCeti.Probability.pgf id μ t) + β t :=
      one_add_deriv_gwKolmogorovLimit_div_schroder_eq μ h0 h01 hm hfin ht0
    have hdiff : L t - Lstar = α t * (L (TauCeti.Probability.pgf id μ t) - Lstar) +
        ((α t - γ) * Lstar + (β t - gwExtinctionSecondDeriv μ / γ)) := by
      rw [hL_eq]
      conv_lhs => rhs; rw [hLstar]
      ring
    have htd : dist t q < δ₁ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2), neg_sub]
      linarith [ht.1, min_le_left δ₁ (q / 3)]
    have herr := hball₁ ht.2 htd
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at herr
    have htri1 : |L t - Lstar| ≤ |α t * (L (TauCeti.Probability.pgf id μ t) - Lstar)| +
        |(α t - γ) * Lstar + (β t - gwExtinctionSecondDeriv μ / γ)| := by
      rw [hdiff]; exact abs_add_le _ _
    have htri2 : |(α t - γ) * Lstar + (β t - gwExtinctionSecondDeriv μ / γ)| ≤
        |α t - γ| * |Lstar| + |β t - gwExtinctionSecondDeriv μ / γ| := by
      have h' := abs_add_le ((α t - γ) * Lstar) (β t - gwExtinctionSecondDeriv μ / γ)
      rwa [abs_mul] at h'
    calc
      |L t - Lstar| ≤ |α t * (L (TauCeti.Probability.pgf id μ t) - Lstar)| +
          |(α t - γ) * Lstar + (β t - gwExtinctionSecondDeriv μ / γ)| := htri1
      _ ≤ γ * |L (TauCeti.Probability.pgf id μ t) - Lstar| +
          (|α t - γ| * |Lstar| + |β t - gwExtinctionSecondDeriv μ / γ|) := by
          rw [abs_mul, abs_of_nonneg (hα_bd t ht0).1]
          exact add_le_add (mul_le_mul_of_nonneg_right (hα_bd t ht0).2 (abs_nonneg _)) htri2
      _ ≤ γ * |L (TauCeti.Probability.pgf id μ t) - Lstar| + ε * (1 - γ) / 2 := by linarith
  -- Step 3: Iterate `N` times and bound the tail using the uniform bound on `L`.
  have hiter : ∀ k : ℕ, (TauCeti.Probability.pgf id μ)^[k] s ∈ Ioo (q - δ) q ∧
      |L s - Lstar| ≤ γ ^ k * |L ((TauCeti.Probability.pgf id μ)^[k] s) - Lstar| +
        (ε * (1 - γ) / 2) * ∑ j ∈ Finset.range k, γ ^ j := by
    intro k
    induction k with
    | zero => simpa using ⟨by linarith, hs_lt⟩
    | succ k ih =>
      have hk := ih.1
      have hk0 : (TauCeti.Probability.pgf id μ)^[k] s ∈ Ico 0 q :=
        ⟨by linarith [hk.1, min_le_right δ₁ (q / 3)], hk.2⟩
      have hsucc_mem : (TauCeti.Probability.pgf id μ)^[k + 1] s ∈ Ioo (q - δ) q := by
        rw [Function.iterate_succ_apply']
        have h1 := iterate_pgf_mem_Ico μ h01 hk0 1
        have hmono := iterate_pgf_monotone_nat μ h01 hk0 (Nat.le_succ 0)
        simp only [Function.iterate_zero_apply, Function.iterate_one] at h1 hmono
        exact ⟨hk.1.trans_le hmono, h1.2⟩
      refine ⟨hsucc_mem, ?_⟩
      have hs1 := hstep ((TauCeti.Probability.pgf id μ)^[k] s) hk
      have hs1' : |L ((TauCeti.Probability.pgf id μ)^[k] s) - Lstar| ≤
          γ * |L ((TauCeti.Probability.pgf id μ)^[k + 1] s) - Lstar| + ε * (1 - γ) / 2 := by
        rw [Function.iterate_succ_apply']; exact hs1
      rw [Finset.sum_range_succ, mul_add, pow_succ']
      calc
        |L s - Lstar| ≤ γ ^ k * |L ((TauCeti.Probability.pgf id μ)^[k] s) - Lstar| +
            (ε * (1 - γ) / 2) * ∑ j ∈ Finset.range k, γ ^ j := ih.2
        _ ≤ γ ^ k * (γ * |L ((TauCeti.Probability.pgf id μ)^[k + 1] s) - Lstar| +
            ε * (1 - γ) / 2) + (ε * (1 - γ) / 2) * ∑ j ∈ Finset.range k, γ ^ j :=
          add_le_add (mul_le_mul_of_nonneg_left hs1' (pow_nonneg hγ0.le k)) le_rfl
        _ = _ := by ring
  obtain ⟨hN_mem, hN_le⟩ := hiter N
  have hN_23 : (TauCeti.Probability.pgf id μ)^[N] s ∈ Ioo (2 * q / 3) q :=
    ⟨by linarith [hN_mem.1, min_le_right δ₁ (q / 3)], hN_mem.2⟩
  have hL_bd := one_add_deriv_gwKolmogorovLimit_div_bounds μ h0 h01 hm hfin hN_23
  have habs_L : |L ((TauCeti.Probability.pgf id μ)^[N] s) - Lstar| ≤ 4 * C + |Lstar| + 1 := by
    have := abs_sub (L ((TauCeti.Probability.pgf id μ)^[N] s)) Lstar
    rw [abs_of_nonneg hL_bd.1] at this
    linarith [hL_bd.2]
  have hterm1 : γ ^ N * |L ((TauCeti.Probability.pgf id μ)^[N] s) - Lstar| < ε / 2 := by
    calc
      γ ^ N * |L ((TauCeti.Probability.pgf id μ)^[N] s) - Lstar|
        ≤ γ ^ N * (4 * C + |Lstar| + 1) := mul_le_mul_of_nonneg_left habs_L (pow_nonneg hγ0.le N)
      _ < (ε / (2 * (4 * C + |Lstar| + 1))) * (4 * C + |Lstar| + 1) :=
          mul_lt_mul_of_pos_right hN (by positivity)
      _ = ε / 2 := by field_simp [(by positivity : 4 * C + |Lstar| + 1 ≠ 0)]
  have hterm2 : (ε * (1 - γ) / 2) * ∑ j ∈ Finset.range N, γ ^ j ≤ ε / 2 := by
    have hsum_le : ∑ j ∈ Finset.range N, γ ^ j ≤ (1 - γ)⁻¹ :=
      ((summable_geometric_of_lt_one hγ0.le hγ1).sum_le_tsum (Finset.range N)
        (fun j _ ↦ pow_nonneg hγ0.le j)).trans_eq (tsum_geometric_of_lt_one hγ0.le hγ1)
    calc
      (ε * (1 - γ) / 2) * ∑ j ∈ Finset.range N, γ ^ j
        ≤ (ε * (1 - γ) / 2) * (1 - γ)⁻¹ := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ε / 2 := by field_simp [(sub_pos.mpr hγ1).ne']
  rw [Real.dist_eq]
  linarith

end ProbabilityTheory
