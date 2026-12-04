/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Stochastic.KernelDRO.Duality

import PaperLib.Topology.Semicontinuity.Envelope
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Dual Attainment, Measurable Strong Duality, and DR-CVaR Attainment for Kernel MMD-DRO

This module establishes positive-radius dual attainment, bounded measurable strong duality, and
exact distributionally robust conditional value-at-risk (DR-CVaR) equivalence for reproducing
kernel Hilbert space (RKHS) maximum mean discrepancy (MMD) ambiguity balls:

1. **Weak-$*$ dual attainment for `ε > 0`**: via Banach--Alaoglu compactness in `WeakDual ℝ
   hk.KolmogorovSpace` and Riesz representation (`InnerProductSpace.toDual`), both standard
   MMD-DRO dual problems and DR-CVaR dual problems attain their optimal values whenever `ε > 0`
   (without requiring separability of `hk.KolmogorovSpace` or `Ξ`).
2. **Strong duality and DR-CVaR minimax for bounded measurable losses**: on a compact metric Borel
   space `Ξ` with jointly continuous positive-semidefinite kernel `k`, upper semicontinuous
   envelope relaxation combined with finite measurable cover approximation inside `mmdAmbiguityBall
   hk μ₀ ε` yields strong duality, minimax interchange, and exact semi-infinite RKHS equivalence
   for arbitrary bounded measurable losses when `ε > 0`.
3. **Positive-radius indicator witnesses on `[0, 1]`**: concrete Gaussian RBF witnesses showing
   how positive radius `ε > 0` restores strong duality and attainment for the discontinuous
   indicator `1_{(0, 1]}` and its DR-CVaR counterpart.

## Main declarations

* `PaperLib.Optimization.exists_mmdDRODual_attained_of_pos_eps`: dual attainment for bounded-above
  measurable losses on arbitrary measurable spaces when `ε > 0`.
* `PaperLib.Optimization.exists_mmdDRCVaR_dual_attained_of_pos_eps`: infimal attainment in the
  semi-infinite RKHS DR-CVaR dual problem for bounded measurable losses when `ε > 0` and
  `α ∈ (0, 1)`.
* `PaperLib.Optimization.mmdDROPrimalVal_eq_mmdDRODualVal_of_bounded_measurable_of_pos_eps`:
  strong duality for arbitrary bounded measurable losses on compact metric Borel spaces when
  `ε > 0`.
* `PaperLib.Optimization.sup_inf_cvar_obj_eq_inf_sup_of_bounded_measurable_of_pos_eps`: stochastic
  minimax interchange for bounded measurable CVaR losses when `ε > 0` and `α ∈ (0, 1)`.
* `PaperLib.Optimization.sup_cvar_obj_nonpos_iff_exists_rkhs_of_bounded_measurable_of_pos_eps`:
  exact semi-infinite RKHS characterization of nonpositive worst-case CVaR when `ε > 0`.
* `PaperLib.Optimization.mmdDRO_dual_attained_indicator_Ioc` and
  `PaperLib.Optimization.mmdDRCVaR_attained_indicator_Ioc`: concrete Gaussian RBF witnesses
  on `[0, 1]`.

## References

* J.-J. Zhu, W. Jitkrittum, M. Diehl, and B. Schölkopf, *Kernel Distributionally Robust
  Optimization*, ICML (2021).
* M. Staib and S. Jegelka, *Distributionally Robust Optimization and Generalization in Kernel
  Methods*, NeurIPS (2019).
* K. Muandet, K. Fukumizu, B. Sriperumbudur, and B. Schölkopf, *Kernel Mean Embedding of
  Distributions: A Review and Beyond*, Foundations and Trends in Machine Learning 10 (2017),
  1–141. DOI: `10.1561/2200000060`.
* A. Gretton, K. M. Borgwardt, M. J. Rasch, B. Schölkopf, and A. Smola, *A kernel two-sample
  test*, Journal of Machine Learning Research 13 (2012), 723–773. DOI: `10.5555/2188385.2188410`.
* A. Berlinet and C. Thomas-Agnan, *Reproducing Kernel Hilbert Spaces in Probability and
  Statistics*, Springer, 2004. DOI: `10.1007/978-1-4419-9096-9`.
* A. Shapiro, D. Dentcheva, and A. Ruszczyński, *Lectures on Stochastic Programming*, SIAM, 2009.
  DOI: `10.1137/1.9780898718751`.
-/

public section

open MeasureTheory Set Filter ContinuousLinearMap PaperLib.Matrix.PosSemidef
open scoped InnerProductSpace NNReal ENNReal Topology

namespace PaperLib.Optimization

section WeakStarAttainment

variable {Ξ : Type*} {k : Ξ → Ξ → ℝ}

private noncomputable def toWeakDualRKHS (hk : Matrix.PosSemidef k)
    (g : hk.KolmogorovSpace) : WeakDual ℝ hk.KolmogorovSpace :=
  StrongDual.toWeakDual (InnerProductSpace.toDual ℝ hk.KolmogorovSpace g)

private noncomputable def ofWeakDualRKHS (hk : Matrix.PosSemidef k)
    (φ : WeakDual ℝ hk.KolmogorovSpace) : hk.KolmogorovSpace :=
  (InnerProductSpace.toDual ℝ hk.KolmogorovSpace).symm (WeakDual.toStrongDual φ)

private lemma toWeakDualRKHS_apply (hk : Matrix.PosSemidef k)
    (g u : hk.KolmogorovSpace) :
    toWeakDualRKHS hk g u = ⟪g, u⟫_ℝ := rfl

private lemma ofWeakDualRKHS_apply (hk : Matrix.PosSemidef k)
    (φ : WeakDual ℝ hk.KolmogorovSpace) (u : hk.KolmogorovSpace) :
    ⟪ofWeakDualRKHS hk φ, u⟫_ℝ = φ u := by
  rw [ofWeakDualRKHS, InnerProductSpace.toDual_symm_apply, WeakDual.toStrongDual_apply]

private lemma toWeakDualRKHS_mem_closedBall (hk : Matrix.PosSemidef k)
    {g : hk.KolmogorovSpace} {R : ℝ} (hg : ‖g‖ ≤ R) :
    toWeakDualRKHS hk g ∈
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ hk.KolmogorovSpace) R := by
  exact Set.mem_preimage.mpr (Metric.mem_closedBall.mpr (by
    change dist (InnerProductSpace.toDual ℝ hk.KolmogorovSpace g) 0 ≤ R
    rw [dist_zero_right, LinearIsometryEquiv.norm_map]
    exact hg))

private lemma norm_le_of_dualAffine_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {g m₀ : H} {ε r : ℝ} (hε : 0 < ε)
    (hinner : ∀ u : H, ‖u‖ ≤ 1 → ⟪g, m₀ + ε • u⟫_ℝ ≤ r) :
    ⟪g, m₀⟫_ℝ + ε * ‖g‖ ≤ r := by
  have hC : 0 ≤ (r - ⟪g, m₀⟫_ℝ) / ε := by
    have h0 := hinner 0 (by simp)
    simp only [smul_zero, add_zero] at h0
    exact div_nonneg (sub_nonneg.mpr h0) hε.le
  have hnorm_le : ‖g‖ ≤ (r - ⟪g, m₀⟫_ℝ) / ε := by
    by_cases hg0 : g = 0
    · simpa [hg0] using hC
    · have hpos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
      have h1 := hinner (‖g‖⁻¹ • g) (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne'])
      rw [inner_add_right] at h1
      simp only [real_inner_smul_right, real_inner_self_eq_norm_sq, sq] at h1
      have hsimp : ε * ‖g‖⁻¹ * (‖g‖ * ‖g‖) = ε * ‖g‖ := by field_simp [hpos.ne']
      exact (le_div_iff₀' hε).mpr (by linarith)
  have hmul := (le_div_iff₀' hε).mp hnorm_le
  linarith

private lemma eventually_one_div_add_le {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ≤ δ := by
  obtain ⟨N, hN⟩ :=
    ((tendsto_order.mp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).2 δ hδ).exists
  exact Filter.eventually_atTop.mpr ⟨N, fun n hn ↦
    (one_div_le_one_div_of_le (by positivity) (by
      have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith)).trans hN.le⟩

private lemma exists_rkhs_weakStar_clusterPt (hk : Matrix.PosSemidef k)
    {t_seq g₀_seq : ℕ → ℝ} {g_seq : ℕ → hk.KolmogorovSpace}
    {tmin tmax a b R : ℝ}
    (ht : ∀ n, t_seq n ∈ Set.Icc tmin tmax)
    (hg₀ : ∀ n, g₀_seq n ∈ Set.Icc a b)
    (hg : ∀ n, ‖g_seq n‖ ≤ R) :
    ∃ (tStar g₀Star : ℝ) (gStar : hk.KolmogorovSpace),
      (∀ (c₁ c₂ c₃ : ℝ) (w : hk.KolmogorovSpace) (L : ℝ),
        (∀ n, L ≤ c₁ * t_seq n + c₂ * g₀_seq n + c₃ * ⟪g_seq n, w⟫_ℝ) →
        L ≤ c₁ * tStar + c₂ * g₀Star + c₃ * ⟪gStar, w⟫_ℝ) ∧
      (∀ (c₁ c₂ c₃ : ℝ) (w : hk.KolmogorovSpace) (U : ℝ),
        (∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
          c₁ * t_seq n + c₂ * g₀_seq n + c₃ * ⟪g_seq n, w⟫_ℝ ≤ U + δ) →
        c₁ * tStar + c₂ * g₀Star + c₃ * ⟪gStar, w⟫_ℝ ≤ U) := by
  let K : Set ((ℝ × ℝ) × WeakDual ℝ hk.KolmogorovSpace) :=
    (Set.Icc tmin tmax ×ˢ Set.Icc a b) ×ˢ
      (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ hk.KolmogorovSpace) R)
  let Φseq : ℕ → (ℝ × ℝ) × WeakDual ℝ hk.KolmogorovSpace :=
    fun n ↦ ((t_seq n, g₀_seq n), toWeakDualRKHS hk (g_seq n))
  have hΦ_mem : Filter.map Φseq atTop ≤ Filter.principal K :=
    Filter.le_principal_iff.mpr (Filter.Eventually.of_forall (p := fun n ↦ Φseq n ∈ K)
      fun n ↦ ⟨⟨ht n, hg₀ n⟩, toWeakDualRKHS_mem_closedBall hk (hg n)⟩)
  obtain ⟨⟨⟨tStar, g₀Star⟩, φStar⟩, _, hcl⟩ :=
    ((isCompact_Icc.prod isCompact_Icc).prod (WeakDual.isCompact_closedBall 0 R) :
      IsCompact K).exists_clusterPt hΦ_mem
  set gStar : hk.KolmogorovSpace := ofWeakDualRKHS hk φStar
  have hcont : ∀ c₁ c₂ c₃ : ℝ, ∀ w : hk.KolmogorovSpace,
      Continuous fun p : (ℝ × ℝ) × WeakDual ℝ hk.KolmogorovSpace ↦
        c₁ * p.1.1 + c₂ * p.1.2 + c₃ * p.2 w := fun c₁ c₂ c₃ w ↦
    ((continuous_const.mul (continuous_fst.comp continuous_fst)).add
      (continuous_const.mul (continuous_snd.comp continuous_fst))).add
      (continuous_const.mul ((WeakDual.eval_continuous w).comp continuous_snd))
  refine ⟨tStar, g₀Star, gStar, fun c₁ c₂ c₃ w L hL ↦ ?_, fun c₁ c₂ c₃ w U hU ↦ ?_⟩
  · have hclF : ClusterPt (c₁ * tStar + c₂ * g₀Star + c₃ * φStar w)
        (Filter.map (fun p : (ℝ × ℝ) × WeakDual ℝ hk.KolmogorovSpace ↦
          c₁ * p.1.1 + c₂ * p.1.2 + c₃ * p.2 w) (Filter.map Φseq atTop)) :=
      hcl.map (hcont c₁ c₂ c₃ w).continuousAt tendsto_map
    have hev : (fun p : (ℝ × ℝ) × WeakDual ℝ hk.KolmogorovSpace ↦
        c₁ * p.1.1 + c₂ * p.1.2 + c₃ * p.2 w) ⁻¹' Set.Ici L ∈ Filter.map Φseq atTop :=
      Filter.eventually_map.mpr (Filter.Eventually.of_forall fun n ↦ by
        simpa only [Set.mem_preimage, Set.mem_Ici, Φseq, toWeakDualRKHS_apply] using hL n)
    have hmem := mem_closure_iff_clusterPt.mpr
      (hclF.mono (Filter.le_principal_iff.mpr (Filter.eventually_map.mpr hev)))
    change c₁ * tStar + c₂ * g₀Star + c₃ * φStar w ∈ closure (Set.Ici L) at hmem
    rw [isClosed_Ici.closure_eq, Set.mem_Ici] at hmem
    rwa [← ofWeakDualRKHS_apply hk φStar w] at hmem
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hclF : ClusterPt (c₁ * tStar + c₂ * g₀Star + c₃ * φStar w)
        (Filter.map (fun p : (ℝ × ℝ) × WeakDual ℝ hk.KolmogorovSpace ↦
          c₁ * p.1.1 + c₂ * p.1.2 + c₃ * p.2 w) (Filter.map Φseq atTop)) :=
      hcl.map (hcont c₁ c₂ c₃ w).continuousAt tendsto_map
    have hev : (fun p : (ℝ × ℝ) × WeakDual ℝ hk.KolmogorovSpace ↦
        c₁ * p.1.1 + c₂ * p.1.2 + c₃ * p.2 w) ⁻¹' Set.Iic (U + δ) ∈ Filter.map Φseq atTop :=
      Filter.eventually_map.mpr ((hU δ hδ).mono fun n hn ↦ by
        simpa only [Set.mem_preimage, Set.mem_Iic, Φseq, toWeakDualRKHS_apply] using hn)
    have hmem := mem_closure_iff_clusterPt.mpr
      (hclF.mono (Filter.le_principal_iff.mpr (Filter.eventually_map.mpr hev)))
    change c₁ * tStar + c₂ * g₀Star + c₃ * φStar w ∈ closure (Set.Iic (U + δ)) at hmem
    rw [isClosed_Iic.closure_eq, Set.mem_Iic] at hmem
    rwa [← ofWeakDualRKHS_apply hk φStar w] at hmem

/-- **Dual attainment for positive-radius MMD-DRO**: on any measurable space `Ξ` with a
positive-semidefinite kernel `k`, probability reference measure `μ₀` integrating
`hk.kolmogorovFeature`, strictly positive radius `0 < ε`, and `μ₀`-integrable bounded-above
loss `ℓ : Ξ → ℝ`, the dual infimum `mmdDRODualVal hk (hk.kernelMeanEmbedding μ₀) ε ℓ` is
attained by some pair `(g₀, g) ∈ ℝ × hk.KolmogorovSpace`. -/
theorem exists_mmdDRODual_attained_of_pos_eps [MeasurableSpace Ξ] {k : Ξ → Ξ → ℝ}
    (hk : Matrix.PosSemidef k) {μ₀ : Measure Ξ} [IsProbabilityMeasure μ₀]
    (hΦ : Integrable hk.kolmogorovFeature μ₀) {ε : ℝ} (hε : 0 < ε)
    {ℓ : Ξ → ℝ} (hℓ_int : Integrable ℓ μ₀) (hℓ_bdd : BddAbove (Set.range ℓ)) :
    let : RKHS ℝ hk.KolmogorovSpace Ξ ℝ := hk.rkhs
    ∃ (g₀ : ℝ) (g : hk.KolmogorovSpace),
      (∀ z : Ξ, ℓ z ≤ g₀ + g z) ∧
        mmdDRODualObj hk (hk.kernelMeanEmbedding μ₀) ε g₀ g =
          mmdDRODualVal hk (hk.kernelMeanEmbedding μ₀) ε ℓ := by
  let : RKHS ℝ hk.KolmogorovSpace Ξ ℝ := hk.rkhs
  set m₀ : hk.KolmogorovSpace := hk.kernelMeanEmbedding μ₀
  set I₀ : ℝ := ∫ z, ℓ z ∂μ₀
  set S : Set ℝ := {v : ℝ | ∃ (g₀ : ℝ) (g : hk.KolmogorovSpace),
    (∀ z : Ξ, ℓ z ≤ g₀ + g z) ∧ mmdDRODualObj hk m₀ ε g₀ g = v}
  set vStar : ℝ := mmdDRODualVal hk m₀ ε ℓ
  have hvStar_eq : vStar = sInf S := mmdDRODualVal_def hk m₀ ε ℓ
  obtain ⟨U, hU⟩ := hℓ_bdd
  have hS_ne : S.Nonempty := ⟨mmdDRODualObj hk m₀ ε U 0, U, 0, fun z ↦ by
    simpa [hk.rkhs_apply] using hU ⟨z, rfl⟩, rfl⟩
  have hfeas_bound : ∀ {g₀ : ℝ} {g : hk.KolmogorovSpace},
      (∀ z : Ξ, ℓ z ≤ g₀ + g z) →
        I₀ ≤ g₀ + ⟪g, m₀⟫_ℝ ∧ ε * ‖g‖ ≤ mmdDRODualObj hk m₀ ε g₀ g - I₀ := by
    intro g₀ g hdom
    have hint : I₀ ≤ g₀ + ⟪g, m₀⟫_ℝ :=
      (integral_mono hℓ_int ((integrable_const g₀).add (integrable_rkhs_apply hk hΦ g))
        hdom).trans_eq (by
          dsimp only [Pi.add_apply]
          rw [integral_add (integrable_const g₀) (integrable_rkhs_apply hk hΦ g),
            integral_const, probReal_univ, one_smul, integral_rkhs_apply_eq_inner hk hΦ g])
    have hobj := mmdDRODualObj_def hk m₀ ε g₀ g
    exact ⟨hint, by linarith⟩
  have hS_bdd : BddBelow S := ⟨I₀, by
    rintro v ⟨g₀, g, hdom, rfl⟩
    obtain ⟨_, h2⟩ := hfeas_bound hdom
    have hnorm : 0 ≤ ε * ‖g‖ := mul_nonneg hε.le (norm_nonneg g)
    linarith⟩
  have hseq : ∀ n : ℕ, ∃ p : ℝ × hk.KolmogorovSpace,
      (∀ z : Ξ, ℓ z ≤ p.1 + p.2 z) ∧
      mmdDRODualObj hk m₀ ε p.1 p.2 < vStar + 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨v, ⟨g₀, g, hdom, rfl⟩, hv⟩ := exists_lt_of_csInf_lt hS_ne
      (hvStar_eq ▸ lt_add_of_pos_right vStar (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    rw [← hvStar_eq] at hv
    exact ⟨(g₀, g), hdom, hv⟩
  choose seq hseq_dom hseq_lt using hseq
  set R : ℝ := (vStar + 1 - I₀) / ε
  have hseq_norm : ∀ n : ℕ, ‖(seq n).2‖ ≤ R := fun n ↦ by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    exact (le_div_iff₀' hε).mpr ((hfeas_bound (hseq_dom n)).2.trans (by linarith [hseq_lt n]))
  have hseq_fst : ∀ n : ℕ, (seq n).1 ∈ Set.Icc (I₀ - R * ‖m₀‖) (vStar + 1 + R * ‖m₀‖) :=
    fun n ↦ by
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hint := (hfeas_bound (hseq_dom n)).1
      have h0 := mmdDRODualObj_nonneg_eps hk m₀ hε.le (seq n).1 (seq n).2
      have hobj : (seq n).1 + ⟪(seq n).2, m₀⟫_ℝ ≤ vStar + 1 := by linarith [hseq_lt n]
      obtain ⟨hlow, hhigh⟩ := abs_le.mp ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hseq_norm n) (norm_nonneg m₀)))
      exact ⟨by linarith, by linarith⟩
  obtain ⟨_, g₀Star, gStar, hge_lim, hle_lim⟩ := exists_rkhs_weakStar_clusterPt hk
    (t_seq := fun _ ↦ 0) (tmin := 0) (tmax := 0) (fun _ ↦ ⟨le_rfl, le_rfl⟩) hseq_fst hseq_norm
  have hdomStar : ∀ z : Ξ, ℓ z ≤ g₀Star + gStar z := fun z ↦ by
    have h := hge_lim 0 1 1 (hk.kolmogorovFeature z) (ℓ z) fun n ↦ by
      have hdn := hseq_dom n z
      rw [hk.rkhs_apply, real_inner_comm] at hdn
      linarith
    rw [hk.rkhs_apply, real_inner_comm]
    linarith
  have hinnerStar : ∀ u : hk.KolmogorovSpace, ‖u‖ ≤ 1 →
      ⟪gStar, m₀ + ε • u⟫_ℝ ≤ vStar - g₀Star := fun u hu ↦ by
    have h := hle_lim 0 1 1 (m₀ + ε • u) vStar fun δ hδ ↦
      (eventually_one_div_add_le hδ).mono fun n h1 ↦ by
        have h2 : ⟪(seq n).2, u⟫_ℝ ≤ ‖(seq n).2‖ := (real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans_eq (mul_one _))
        have h3 := mul_le_mul_of_nonneg_left h2 hε.le
        have h4 := mmdDRODualObj_def hk m₀ ε (seq n).1 (seq n).2
        rw [inner_add_right, real_inner_smul_right]
        linarith [hseq_lt n]
    linarith
  have hobj_le : mmdDRODualObj hk m₀ ε g₀Star gStar ≤ vStar := by
    have h := norm_le_of_dualAffine_bound hε hinnerStar
    rw [mmdDRODualObj_def]; linarith
  exact ⟨g₀Star, gStar, hdomStar,
    le_antisymm hobj_le (hvStar_eq ▸ csInf_le hS_bdd ⟨g₀Star, gStar, hdomStar, rfl⟩)⟩

/-- **Infimal attainment for the semi-infinite RKHS DR-CVaR dual**: on any measurable space `Ξ`
with positive-semidefinite kernel `k`, probability reference measure `μ₀` integrating
`hk.kolmogorovFeature`, strictly positive radius `0 < ε`, quantile level `α ∈ (0, 1)`, and bounded
measurable loss `ζ : Ξ → ℝ`, if the semi-infinite RKHS dual value is bounded above by `r + η` for
every `η > 0`, then `r` is attained by some `(t, g₀, g) ∈ ℝ × ℝ × hk.KolmogorovSpace`. -/
theorem exists_mmdDRCVaR_dual_attained_of_pos_eps [MeasurableSpace Ξ] {k : Ξ → Ξ → ℝ}
    (hk : Matrix.PosSemidef k) {μ₀ : Measure Ξ} [IsProbabilityMeasure μ₀]
    (hΦ : Integrable hk.kolmogorovFeature μ₀) {ε : ℝ} (hε : 0 < ε)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {ζ : Ξ → ℝ} (_hζ_m : Measurable ζ) (hζ_bdd : ∃ B : ℝ, ∀ z : Ξ, |ζ z| ≤ B)
    {r : ℝ}
    (happrox : ∀ η : ℝ, 0 < η → ∃ (t g₀ : ℝ) (g : hk.KolmogorovSpace),
      (let : RKHS ℝ hk.KolmogorovSpace Ξ ℝ := hk.rkhs;
        ∀ z : Ξ, max (ζ z + t) 0 ≤ g₀ + g z) ∧
      mmdDRODualObj hk (hk.kernelMeanEmbedding μ₀) ε g₀ g - t * α ≤ r + η) :
    ∃ (t g₀ : ℝ) (g : hk.KolmogorovSpace),
      (let : RKHS ℝ hk.KolmogorovSpace Ξ ℝ := hk.rkhs;
        ∀ z : Ξ, max (ζ z + t) 0 ≤ g₀ + g z) ∧
      mmdDRODualObj hk (hk.kernelMeanEmbedding μ₀) ε g₀ g - t * α ≤ r := by
  let : RKHS ℝ hk.KolmogorovSpace Ξ ℝ := hk.rkhs
  set m₀ : hk.KolmogorovSpace := hk.kernelMeanEmbedding μ₀
  obtain ⟨B, hB⟩ := hζ_bdd
  have hseq : ∀ n : ℕ, ∃ q : (ℝ × ℝ) × hk.KolmogorovSpace,
      (∀ z : Ξ, max (ζ z + q.1.1) 0 ≤ q.1.2 + q.2 z) ∧
      mmdDRODualObj hk m₀ ε q.1.2 q.2 - q.1.1 * α ≤ r + 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨t, g₀, g, hdom, hobj⟩ := happrox (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨((t, g₀), g), hdom, hobj⟩
  choose seq hseq_dom hseq_le using hseq
  have hdom_bounds : ∀ {t g₀ : ℝ} {g : hk.KolmogorovSpace},
      (∀ z : Ξ, max (ζ z + t) 0 ≤ g₀ + g z) →
        0 ≤ g₀ + ⟪g, m₀⟫_ℝ ∧ -B + t ≤ g₀ + ⟪g, m₀⟫_ℝ := by
    intro t g₀ g hdom
    have hint_g : Integrable (fun z : Ξ ↦ g₀ + g z) μ₀ :=
      (integrable_const g₀).add (integrable_rkhs_apply hk hΦ g)
    have hint_g_eq : ∫ z : Ξ, (g₀ + g z) ∂μ₀ = g₀ + ⟪g, m₀⟫_ℝ := by
      rw [integral_add (integrable_const g₀) (integrable_rkhs_apply hk hΦ g),
        integral_const, probReal_univ, one_smul, integral_rkhs_apply_eq_inner hk hΦ g]
    have h0_le : 0 ≤ g₀ + ⟪g, m₀⟫_ℝ := by
      have hm := integral_mono (integrable_const (0 : ℝ)) hint_g fun z ↦
        (le_max_right (ζ z + t) 0).trans (hdom z)
      simpa only [integral_const, probReal_univ, one_smul, smul_zero, hint_g_eq] using hm
    have hBt_le : -B + t ≤ g₀ + ⟪g, m₀⟫_ℝ := by
      have hm := integral_mono (integrable_const (-B + t)) hint_g fun z ↦ by
        linarith [(abs_le.mp (hB z)).1, le_max_left (ζ z + t) 0, hdom z]
      change ∫ _ : Ξ, (-B + t) ∂μ₀ ≤ ∫ z : Ξ, (g₀ + g z) ∂μ₀ at hm
      rwa [integral_const, probReal_univ, one_smul, hint_g_eq] at hm
    exact ⟨h0_le, hBt_le⟩
  have h1ma_pos : 0 < 1 - α := sub_pos.mpr hα.2
  set tmax : ℝ := (r + 1 + B) / (1 - α)
  have hseq_obj1 : ∀ n : ℕ,
      (seq n).1.2 + ⟪(seq n).2, m₀⟫_ℝ + ε * ‖(seq n).2‖ - (seq n).1.1 * α ≤ r + 1 := fun n ↦ by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hdef := mmdDRODualObj_def hk m₀ ε (seq n).1.2 (seq n).2
    linarith [hseq_le n]
  have hseq_t : ∀ n : ℕ, (seq n).1.1 ∈ Set.Icc (-(r + 1) / α) tmax := fun n ↦ by
    obtain ⟨h0_le, hBt_le⟩ := hdom_bounds (hseq_dom n)
    have hobj_le := hseq_obj1 n
    have hnorm_nonneg : 0 ≤ ε * ‖(seq n).2‖ := mul_nonneg hε.le (norm_nonneg _)
    exact ⟨(div_le_iff₀ hα.1).mpr (by linarith), (le_div_iff₀ h1ma_pos).mpr (by linarith)⟩
  set R : ℝ := (r + 1 + tmax * α) / ε
  have hseq_norm : ∀ n : ℕ, ‖(seq n).2‖ ≤ R := fun n ↦ by
    obtain ⟨h0_le, _⟩ := hdom_bounds (hseq_dom n)
    have hobj_le := hseq_obj1 n
    have hta := mul_le_mul_of_nonneg_right (hseq_t n).2 hα.1.le
    exact (le_div_iff₀' hε).mpr (by linarith)
  have hseq_g0 : ∀ n : ℕ, (seq n).1.2 ∈ Set.Icc (-R * ‖m₀‖) (r + 1 + tmax * α + R * ‖m₀‖) :=
    fun n ↦ by
      obtain ⟨h0_le, _⟩ := hdom_bounds (hseq_dom n)
      have hobj_le := hseq_obj1 n
      have hnorm_nonneg : 0 ≤ ε * ‖(seq n).2‖ := mul_nonneg hε.le (norm_nonneg _)
      have hta := mul_le_mul_of_nonneg_right (hseq_t n).2 hα.1.le
      obtain ⟨hlow, hhigh⟩ := abs_le.mp ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hseq_norm n) (norm_nonneg m₀)))
      exact ⟨by linarith, by linarith⟩
  obtain ⟨tStar, g₀Star, gStar, hge_lim, hle_lim⟩ := exists_rkhs_weakStar_clusterPt hk
    (t_seq := fun n ↦ (seq n).1.1) (g₀_seq := fun n ↦ (seq n).1.2) (g_seq := fun n ↦ (seq n).2)
    hseq_t hseq_g0 hseq_norm
  have hdomStar : ∀ z : Ξ, max (ζ z + tStar) 0 ≤ g₀Star + gStar z := fun z ↦ by
    have h1 := hge_lim (-1) 1 1 (hk.kolmogorovFeature z) (ζ z) fun n ↦ by
      have hdn := (max_le_iff.mp (hseq_dom n z)).1
      rw [hk.rkhs_apply, real_inner_comm] at hdn
      linarith
    have h2 := hge_lim 0 1 1 (hk.kolmogorovFeature z) 0 fun n ↦ by
      have hdn := (max_le_iff.mp (hseq_dom n z)).2
      rw [hk.rkhs_apply, real_inner_comm] at hdn
      linarith
    rw [hk.rkhs_apply, real_inner_comm]
    exact max_le (by linarith) (by linarith)
  have hinnerStar : ∀ u : hk.KolmogorovSpace, ‖u‖ ≤ 1 →
      ⟪gStar, m₀ + ε • u⟫_ℝ ≤ r + tStar * α - g₀Star := fun u hu ↦ by
    have h := hle_lim (-α) 1 1 (m₀ + ε • u) r fun δ hδ ↦
      (eventually_one_div_add_le hδ).mono fun n h1 ↦ by
        have h2 : ⟪(seq n).2, u⟫_ℝ ≤ ‖(seq n).2‖ := (real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans_eq (mul_one _))
        have h3 := mul_le_mul_of_nonneg_left h2 hε.le
        have h4 := mmdDRODualObj_def hk m₀ ε (seq n).1.2 (seq n).2
        rw [inner_add_right, real_inner_smul_right]
        linarith [hseq_le n]
    linarith
  have hobj_le : mmdDRODualObj hk m₀ ε g₀Star gStar - tStar * α ≤ r := by
    have h := norm_le_of_dualAffine_bound hε hinnerStar
    rw [mmdDRODualObj_def]; linarith
  exact ⟨tStar, g₀Star, gStar, hdomStar, hobj_le⟩

end WeakStarAttainment

section MeasurableStrongDuality

variable {Ξ : Type*} {k : Ξ → Ξ → ℝ}

private lemma uscEnvelope_props [TopologicalSpace Ξ] {f : Ξ → ℝ}
    (hf_b : BddBelow (Set.range f)) (hf_a : BddAbove (Set.range f)) :
    UpperSemicontinuous (uscEnvelope Set.univ f) ∧
      BddBelow (Set.range (uscEnvelope Set.univ f)) ∧
      BddAbove (Set.range (uscEnvelope Set.univ f)) ∧
      ∀ z : Ξ, f z ≤ uscEnvelope Set.univ f z := by
  have hb' : BddBelow (f '' Set.univ) := by simpa only [Set.image_univ] using hf_b
  have ha' : BddAbove (f '' Set.univ) := by simpa only [Set.image_univ] using hf_a
  exact ⟨upperSemicontinuous_uscEnvelope_of_dense dense_univ hb' ha',
    bddBelow_range_uscEnvelope_of_dense dense_univ hb' ha',
    bddAbove_range_uscEnvelope_of_dense dense_univ hb' ha',
    fun z ↦ le_uscEnvelope (isLocallyBoundedOn_of_bddBelow_of_bddAbove hb' ha') (Set.mem_univ z)⟩

private lemma integrable_of_bounded_measurable [MeasurableSpace Ξ] {f : Ξ → ℝ} (hf_m : Measurable f)
    (hf_below : BddBelow (Set.range f)) (hf_above : BddAbove (Set.range f))
    (P : Measure Ξ) [IsFiniteMeasure P] : Integrable f P := by
  obtain ⟨m, hm⟩ := hf_below
  obtain ⟨M, hM⟩ := hf_above
  refine ⟨hf_m.aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C := max |m| |M|) (ae_of_all P fun z ↦ ?_)⟩
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hm ⟨z, rfl⟩, neg_abs_le m, le_max_left |m| |M|],
    (hM ⟨z, rfl⟩).trans ((le_abs_self M).trans (le_max_right |m| |M|))⟩

private lemma bddAbove_image_integral_of_bounded_measurable [MeasurableSpace Ξ]
    (hk : Matrix.PosSemidef k) (μ₀ : Measure Ξ) (ε : ℝ) {f : Ξ → ℝ} (hf_m : Measurable f)
    (hf_below : BddBelow (Set.range f)) (hf_above : BddAbove (Set.range f)) :
    BddAbove ((fun P : Measure Ξ ↦ ∫ z, f z ∂P) '' mmdAmbiguityBall hk μ₀ ε) := by
  obtain ⟨M, hM⟩ := hf_above
  refine ⟨M, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  have : IsProbabilityMeasure P := (mem_mmdAmbiguityBall_iff.mp hP).1
  exact (integral_mono (integrable_of_bounded_measurable hf_m hf_below ⟨M, hM⟩ P)
    (integrable_const M) fun z ↦ hM ⟨z, rfl⟩).trans_eq (by simp)

private lemma exists_perturbed_measure_mem_mmdAmbiguityBall
    [MetricSpace Ξ] [CompactSpace Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ]
    (hk : Matrix.PosSemidef k) (hkc : Continuous (Function.uncurry k))
    (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀] {ε : ℝ} (hε : 0 < ε)
    {P : Measure Ξ} (hP : P ∈ mmdAmbiguityBall hk μ₀ ε)
    {ζ : Ξ → ℝ} (hζ_below : BddBelow (Set.range ζ)) (hζ_above : BddAbove (Set.range ζ))
    {lam τ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hτ : 0 < τ) :
    ∃ Q ∈ mmdAmbiguityBall hk μ₀ ε, ∃ T : Ξ → Ξ, Measurable T ∧
      (∀ w : Ξ, uscEnvelope Set.univ ζ w - 2 * τ ≤ ζ (T w)) ∧
      (∀ (f : Ξ → ℝ), Measurable f → BddBelow (Set.range f) → BddAbove (Set.range f) →
        ∫ z, f z ∂Q = (1 - lam) * (∫ w, f (T w) ∂P) + lam * (∫ w, f (T w) ∂μ₀)) := by
  have hP_prob : IsProbabilityMeasure P := (mem_mmdAmbiguityBall_iff.mp hP).1
  set lamNN : ℝ≥0 := lam.toNNReal
  set omlNN : ℝ≥0 := (1 - lam).toNNReal
  have homl_pos : 0 < 1 - lam := sub_pos.mpr hlam1
  have hlamNN_coe : (lamNN : ℝ) = lam := Real.coe_toNNReal lam hlam0.le
  have homlNN_coe : (omlNN : ℝ) = 1 - lam := Real.coe_toNNReal (1 - lam) homl_pos.le
  have hsumNN : omlNN + lamNN = 1 := by
    ext; simp only [NNReal.coe_add, NNReal.coe_one, homlNN_coe, hlamNN_coe]; ring
  set P_lam : Measure Ξ := omlNN • P + lamNN • μ₀
  have hP_lam_prob : IsProbabilityMeasure P_lam := ⟨by
    simp only [P_lam, add_apply, Measure.coe_nnreal_smul_apply, measure_univ, mul_one,
      ← ENNReal.coe_add, hsumNN, ENNReal.coe_one]⟩
  have hP_lam_mmd : mmd hk P_lam μ₀ ≤ (1 - lam) * ε := by
    have hIntP := hk.integrable_kolmogorovFeature hkc P
    have hIntμ := hk.integrable_kolmogorovFeature hkc μ₀
    have hkme : hk.kernelMeanEmbedding P_lam =
        (1 - lam) • hk.kernelMeanEmbedding P + lam • hk.kernelMeanEmbedding μ₀ := by
      change hk.kernelMeanEmbedding ((omlNN : ℝ≥0∞) • P + (lamNN : ℝ≥0∞) • μ₀) = _
      rw [hk.kernelMeanEmbedding_add_measure (hIntP.smul_measure ENNReal.coe_ne_top)
        (hIntμ.smul_measure ENNReal.coe_ne_top), hk.kernelMeanEmbedding_smul_measure,
        hk.kernelMeanEmbedding_smul_measure, ENNReal.coe_toReal, ENNReal.coe_toReal,
        homlNN_coe, hlamNN_coe]
    have hdiff : hk.kernelMeanEmbedding P_lam - hk.kernelMeanEmbedding μ₀ =
        (1 - lam) • (hk.kernelMeanEmbedding P - hk.kernelMeanEmbedding μ₀) := by
      rw [hkme]; module
    rw [mmd_def, hdiff, norm_smul, Real.norm_of_nonneg homl_pos.le, ← mmd_def]
    exact mul_le_mul_of_nonneg_left (mem_mmdAmbiguityBall_iff.mp hP).2 homl_pos.le
  set δ : ℝ := lam * ε
  have hint_Plam : ∀ (g : Ξ → ℝ), Measurable g → BddBelow (Set.range g) →
      BddAbove (Set.range g) →
      ∫ w, g w ∂P_lam = (1 - lam) * (∫ w, g w ∂P) + lam * (∫ w, g w ∂μ₀) := by
    intro g hg_m hg_b hg_a
    change ∫ w, g w ∂((omlNN : ℝ≥0∞) • P + (lamNN : ℝ≥0∞) • μ₀) = _
    rw [integral_add_measure
        ((integrable_of_bounded_measurable hg_m hg_b hg_a P).smul_measure ENNReal.coe_ne_top)
        ((integrable_of_bounded_measurable hg_m hg_b hg_a μ₀).smul_measure ENNReal.coe_ne_top),
        integral_smul_measure, integral_smul_measure, ENNReal.coe_toReal, ENNReal.coe_toReal,
        homlNN_coe, hlamNN_coe]
    rfl
  by_cases hempty : IsEmpty Ξ
  · refine ⟨P_lam.map id, mem_mmdAmbiguityBall_iff.mpr ⟨⟨by
      rw [Measure.map_id]; exact measure_univ⟩, by
      rw [Measure.map_id]; exact hP_lam_mmd.trans (by nlinarith)⟩,
      id, measurable_id, fun w ↦ (hempty.false w).elim, fun f hf_m hf_b hf_a ↦ by
      rw [Measure.map_id]; exact hint_Plam f hf_m hf_b hf_a⟩
  · rw [not_isEmpty_iff] at hempty
    obtain ⟨r, hr_pos, hr_dist⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (hk.continuous_kolmogorovFeature hkc))
      δ (mul_pos hlam0 hε)
    set ζbar : Ξ → ℝ := uscEnvelope Set.univ ζ
    have hζ_a' : BddAbove (ζ '' Set.univ) := by simpa only [Set.image_univ] using hζ_above
    obtain ⟨hζbar_usc, -, -, -⟩ := uscEnvelope_props hζ_below hζ_above
    have hchoice : ∀ z : Ξ, ∃ u : Ξ, dist u z < r / 2 ∧ ζbar z - τ < ζ u := fun z ↦ by
      have hV_mem : Metric.ball z (r / 2) ∈ uscNbhdSet Set.univ ζ z := by
        rw [uscNbhdSet_eq_of_bddAbove hζ_a' z]
        exact ⟨Metric.isOpen_ball, Metric.mem_ball_self (half_pos hr_pos)⟩
      have hne_im : (ζ '' (Metric.ball z (r / 2) ∩ Set.univ)).Nonempty :=
        ⟨ζ z, z, ⟨Metric.mem_ball_self (half_pos hr_pos), Set.mem_univ z⟩, rfl⟩
      obtain ⟨y, ⟨u, ⟨hu_ball, _⟩, rfl⟩, hy_lt⟩ := exists_lt_of_lt_csSup hne_im
        ((sub_lt_self (ζbar z) hτ).trans_le (uscEnvelope_le_sSup (Set.mem_univ z) hV_mem))
      exact ⟨u, Metric.mem_ball.mp hu_ball, hy_lt⟩
    choose u hu_dist hu_val using hchoice
    let V : Ξ → Set Ξ := fun z ↦ Metric.ball z (r / 2) ∩ {w : Ξ | ζbar w < ζbar z + τ}
    have hV_open : ∀ z : Ξ, IsOpen (V z) := fun z ↦
      Metric.isOpen_ball.inter (upperSemicontinuous_iff_isOpen_preimage.mp hζbar_usc (ζbar z + τ))
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hV_open fun z _ ↦
      Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self (half_pos hr_pos),
        lt_add_of_pos_right (ζbar z) hτ⟩
    have ht_ne : t.Nonempty := by
      obtain ⟨z₀⟩ := hempty
      obtain ⟨z, hz, _⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ z₀))
      exact ⟨z, hz⟩
    let centers : Fin t.card → Ξ := fun j ↦ (t.equivFin.symm j).1
    have hcover_nat : ∀ w : Ξ, ∃ n : ℕ, ∃ hn : n < t.card, w ∈ V (centers ⟨n, hn⟩) := fun w ↦ by
      obtain ⟨z, hz, hwz⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ w))
      refine ⟨(t.equivFin ⟨z, hz⟩).1, (t.equivFin ⟨z, hz⟩).2, ?_⟩
      simpa only [centers, Fin.eta, Equiv.symm_apply_apply] using hwz
    classical
    let idx : Ξ → ℕ := fun w ↦ Nat.find (hcover_nat w)
    have hidx_lt : ∀ w : Ξ, idx w < t.card := fun w ↦ (Nat.find_spec (hcover_nat w)).1
    have hidx_mem : ∀ w : Ξ, w ∈ V (centers ⟨idx w, hidx_lt w⟩) :=
      fun w ↦ (Nat.find_spec (hcover_nat w)).2
    let T : Ξ → Ξ := fun w ↦ u (centers ⟨idx w, hidx_lt w⟩)
    have hT_meas : Measurable T := by
      have hidx_meas : Measurable idx := measurable_to_nat fun y ↦ by
        set n := idx y
        have hn : n < t.card := hidx_lt y
        have hpre : idx ⁻¹' {n} =
            V (centers ⟨n, hn⟩) ∩ ⋂ i : Fin n, (V (centers ⟨i.1, i.2.trans hn⟩))ᶜ := by
          ext w
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
            Set.mem_compl_iff]
          refine ⟨fun hwn ↦ ⟨by simpa [hwn] using hidx_mem w, fun i hi ↦
            Nat.find_min (hcover_nat w) (by change i.1 < idx w; rw [hwn]; exact i.2)
              ⟨i.2.trans hn, hi⟩⟩,
            fun ⟨hm, hmin⟩ ↦ ?_⟩
          refine le_antisymm (Nat.find_min' (hcover_nat w) ⟨hn, hm⟩) ?_
          by_contra! hlt
          exact hmin ⟨idx w, hlt⟩ (hidx_mem w)
        rw [hpre]
        exact (hV_open _).measurableSet.inter
          (MeasurableSet.iInter fun i ↦ (hV_open _).measurableSet.compl)
      let gFin : ℕ → Ξ := fun n ↦
        if hn : n < t.card then u (centers ⟨n, hn⟩) else u (centers ⟨0, ht_ne.card_pos⟩)
      have hT_eq : T = gFin ∘ idx := by
        ext w; simp only [Function.comp_def, gFin, dite_eq_left (hidx_lt w), T]
      exact hT_eq ▸ measurable_from_nat.comp hidx_meas
    have hT_good : ∀ w : Ξ, dist (T w) w < r ∧ ζbar w - 2 * τ ≤ ζ (T w) := fun w ↦ by
      set j : Fin t.card := ⟨idx w, hidx_lt w⟩
      have hwj : w ∈ V (centers j) := hidx_mem w
      have hdist : dist (T w) w < r :=
        (dist_triangle _ (centers j) _).trans_lt (by
          rw [dist_comm (centers j) w, ← add_halves r]
          exact add_lt_add (hu_dist (centers j)) (Metric.mem_ball.mp hwj.1))
      have h1 : ζbar w < ζbar (centers j) + τ := hwj.2
      have h2 : ζbar (centers j) - τ < ζ (u (centers j)) := hu_val (centers j)
      exact ⟨hdist, by change ζbar w - 2 * τ ≤ ζ (u (centers j)); linarith⟩
    set Q : Measure Ξ := P_lam.map T
    have hQ_prob : IsProbabilityMeasure Q := ⟨by
      rw [Measure.map_apply hT_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hQ_mmd : mmd hk Q μ₀ ≤ ε := by
      have hIntΦ_Plam := hk.integrable_kolmogorovFeature hkc P_lam
      have hΦT_aesm : AEStronglyMeasurable (fun w : Ξ ↦ hk.kolmogorovFeature (T w)) P_lam :=
        (hk.continuous_kolmogorovFeature hkc).aestronglyMeasurable.comp_aemeasurable
          hT_meas.aemeasurable
      have hIntΦ_T : Integrable (fun w : Ξ ↦ hk.kolmogorovFeature (T w)) P_lam := by
        obtain ⟨B_k, hB_k⟩ := isCompact_univ.bddAbove_image
          (hkc.comp (continuous_id.prodMk continuous_id)).continuousOn
        exact (integrable_const (Real.sqrt (max B_k 0))).mono' hΦT_aesm (ae_of_all P_lam fun w ↦
          norm_kolmogorovFeature_le_sqrt hk
            ((hB_k ⟨T w, Set.mem_univ _, rfl⟩).trans (le_max_left B_k 0)))
      have hkme_Q : hk.kernelMeanEmbedding Q = ∫ w : Ξ, hk.kolmogorovFeature (T w) ∂P_lam := by
        rw [hk.kernelMeanEmbedding_def, integral_map hT_meas.aemeasurable
          (hk.continuous_kolmogorovFeature hkc).aestronglyMeasurable]
      have hmmd_QP : mmd hk Q P_lam ≤ δ := by
        rw [mmd_def, hkme_Q, hk.kernelMeanEmbedding_def, ← integral_sub hIntΦ_T hIntΦ_Plam]
        refine (norm_integral_le_integral_norm _).trans
          ((integral_mono (hIntΦ_T.sub hIntΦ_Plam).norm (integrable_const δ) fun w ↦ by
            change ‖hk.kolmogorovFeature (T w) - hk.kolmogorovFeature w‖ ≤ δ
            rw [← dist_eq_norm]
            exact (hr_dist (hT_good w).1).le).trans_eq (by simp))
      exact (mmd_triangle hk Q P_lam μ₀).trans (by nlinarith)
    refine ⟨Q, mem_mmdAmbiguityBall_iff.mpr ⟨hQ_prob, hQ_mmd⟩, T, hT_meas,
      fun w ↦ (hT_good w).2, fun f hf_m hf_b hf_a ↦ ?_⟩
    rw [integral_map hT_meas.aemeasurable
      (integrable_of_bounded_measurable hf_m hf_b hf_a Q).aestronglyMeasurable]
    exact hint_Plam (f ∘ T) (hf_m.comp hT_meas) (hf_b.mono (Set.range_comp_subset_range T f))
      (hf_a.mono (Set.range_comp_subset_range T f))

private lemma convex_perturbation_step {I_P I_μ Q_val S_val η τ lam : ℝ}
    (hη : 0 < η) (hτ : τ = η / 4) (hlam0 : 0 < lam)
    (hlam_le : lam ≤ η / (2 * (|I_P - I_μ| + 1)))
    (hQ_ge : (1 - lam) * I_P + lam * I_μ - 2 * τ ≤ Q_val)
    (hQ_le : Q_val ≤ S_val) :
    I_P ≤ S_val + η := by
  have hlam_bound : lam * (I_P - I_μ) ≤ η / 2 := calc
    lam * (I_P - I_μ) ≤ lam * |I_P - I_μ| := mul_le_mul_of_nonneg_left (le_abs_self _) hlam0.le
    _ ≤ (η / (2 * (|I_P - I_μ| + 1))) * |I_P - I_μ| :=
      mul_le_mul_of_nonneg_right hlam_le (abs_nonneg _)
    _ ≤ (η / (2 * (|I_P - I_μ| + 1))) * (|I_P - I_μ| + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
    _ = η / 2 := by field_simp
  have harith : (1 - lam) * I_P + lam * I_μ - 2 * τ = I_P - lam * (I_P - I_μ) - 2 * τ := by ring
  rw [harith] at hQ_ge
  linarith

/-- **Strong MMD-DRO duality for arbitrary bounded measurable losses when `ε > 0`**: on a compact
metric Borel space `Ξ` with a jointly continuous positive-semidefinite kernel `k`, probability
reference measure `μ₀`, and strictly positive radius `0 < ε`, `mmdDROPrimalVal hk μ₀ ε ℓ =
mmdDRODualVal hk (hk.kernelMeanEmbedding μ₀) ε ℓ` for every bounded measurable loss `ℓ : Ξ → ℝ`.
-/
theorem mmdDROPrimalVal_eq_mmdDRODualVal_of_bounded_measurable_of_pos_eps
    [MetricSpace Ξ] [CompactSpace Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ]
    (hk : Matrix.PosSemidef k) (hkc : Continuous (Function.uncurry k)) (μ₀ : Measure Ξ)
    [IsProbabilityMeasure μ₀] {ε : ℝ} (hε : 0 < ε) {ℓ : Ξ → ℝ}
    (hℓ_m : Measurable ℓ) (hℓ_below : BddBelow (Set.range ℓ))
    (hℓ_above : BddAbove (Set.range ℓ)) :
    mmdDROPrimalVal hk μ₀ ε ℓ = mmdDRODualVal hk (hk.kernelMeanEmbedding μ₀) ε ℓ := by
  let : RKHS ℝ hk.KolmogorovSpace Ξ ℝ := hk.rkhs
  set m₀ : hk.KolmogorovSpace := hk.kernelMeanEmbedding μ₀
  set ℓbar : Ξ → ℝ := uscEnvelope Set.univ ℓ
  have hℓ_b' : BddBelow (ℓ '' Set.univ) := by simpa only [Set.image_univ] using hℓ_below
  obtain ⟨hℓbar_usc, hℓbar_below, hℓbar_above, hℓ_le_bar⟩ :=
    uscEnvelope_props hℓ_below hℓ_above
  have hdual_eq : mmdDRODualVal hk m₀ ε ℓ = mmdDRODualVal hk m₀ ε ℓbar := by
    rw [mmdDRODualVal_def, mmdDRODualVal_def]
    congr 1; ext v; constructor <;> rintro ⟨g₀, g, hdom, rfl⟩ <;> refine ⟨g₀, g, ?_, rfl⟩
    · have hcont : Continuous fun z : Ξ ↦ g₀ + g z := by
        rw [show (fun z ↦ g₀ + g z) = fun z ↦ g₀ + continuousMapOfRKHS hk hkc g z from
          funext fun z ↦ by simp [continuousMapOfRKHS_apply]]
        exact continuous_const.add (continuousMapOfRKHS hk hkc g).continuous
      exact fun z ↦ uscEnvelope_le_of_upperSemicontinuous_of_dense dense_univ hℓ_b'
        hcont.upperSemicontinuous (fun y _ ↦ hdom y) z
    · exact fun z ↦ (hℓ_le_bar z).trans (hdom z)
  have hball_ne : (mmdAmbiguityBall hk μ₀ ε).Nonempty :=
    ⟨μ₀, self_mem_mmdAmbiguityBall hk μ₀ hε.le⟩
  have hprimal_le : mmdDROPrimalVal hk μ₀ ε ℓ ≤ mmdDROPrimalVal hk μ₀ ε ℓbar := by
    rw [mmdDROPrimalVal_def, mmdDROPrimalVal_def]
    refine csSup_le (hball_ne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    have : IsProbabilityMeasure P := (mem_mmdAmbiguityBall_iff.mp hP).1
    exact (integral_mono (integrable_of_bounded_measurable hℓ_m hℓ_below hℓ_above P)
      (integrable_of_bounded_measurable hℓbar_usc.measurable hℓbar_below hℓbar_above P)
      hℓ_le_bar).trans
      (le_csSup (bddAbove_image_integral_of_bounded_measurable hk μ₀ ε hℓbar_usc.measurable
        hℓbar_below hℓbar_above) ⟨P, hP, rfl⟩)
  have hprimal_ge : mmdDROPrimalVal hk μ₀ ε ℓbar ≤ mmdDROPrimalVal hk μ₀ ε ℓ := by
    rw [mmdDROPrimalVal_def, mmdDROPrimalVal_def]
    refine csSup_le (hball_ne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    have : IsProbabilityMeasure P := (mem_mmdAmbiguityBall_iff.mp hP).1
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    set I_P : ℝ := ∫ w, ℓbar w ∂P
    set I_μ : ℝ := ∫ w, ℓbar w ∂μ₀
    set τ : ℝ := η / 4
    set lam : ℝ := min (1 / 2) (η / (2 * (|I_P - I_μ| + 1)))
    have hlam0 : 0 < lam := lt_min (by norm_num) (by positivity)
    have hlam1 : lam < 1 := (min_le_left _ _).trans_lt (by norm_num)
    obtain ⟨Q, hQ, T, hT_meas, hT_val, hQ_int⟩ :=
      exists_perturbed_measure_mem_mmdAmbiguityBall hk hkc μ₀ hε hP hℓ_below hℓ_above
        hlam0 hlam1 (by positivity : 0 < τ)
    have hle_T : ∀ (ν : Measure Ξ) [IsProbabilityMeasure ν],
        ∫ w, ℓbar w ∂ν - 2 * τ ≤ ∫ w, ℓ (T w) ∂ν := fun ν _ ↦ by
      have hν1 := integrable_of_bounded_measurable hℓbar_usc.measurable hℓbar_below hℓbar_above ν
      have hν2 := integrable_of_bounded_measurable (hℓ_m.comp hT_meas)
        (hℓ_below.mono (Set.range_comp_subset_range T ℓ))
        (hℓ_above.mono (Set.range_comp_subset_range T ℓ)) ν
      have hm := integral_mono (hν1.sub (integrable_const (2 * τ))) hν2 hT_val
      change ∫ w, (ℓbar w - 2 * τ) ∂ν ≤ _ at hm
      rwa [integral_sub hν1 (integrable_const (2 * τ)), integral_const, probReal_univ,
        one_smul] at hm
    have hQ_ge : (1 - lam) * I_P + lam * I_μ - 2 * τ ≤ ∫ z, ℓ z ∂Q := by
      have h1 := add_le_add (mul_le_mul_of_nonneg_left (hle_T P) (sub_nonneg.mpr hlam1.le))
        (mul_le_mul_of_nonneg_left (hle_T μ₀) hlam0.le)
      rw [← hQ_int ℓ hℓ_m hℓ_below hℓ_above] at h1
      linarith
    exact convex_perturbation_step hη rfl hlam0 (min_le_right _ _) hQ_ge
      (le_csSup (bddAbove_image_integral_of_bounded_measurable hk μ₀ ε hℓ_m hℓ_below hℓ_above)
        ⟨Q, hQ, rfl⟩)
  exact (le_antisymm hprimal_le hprimal_ge).trans
    ((mmdDROPrimalVal_eq_mmdDRODualVal_of_upperSemicontinuous
      hk hkc μ₀ hε.le hℓbar_usc hℓbar_below).trans hdual_eq.symm)

private lemma integrable_cvar_of_bounded_measurable [MeasurableSpace Ξ]
    {f : Ξ → ℝ} (hf_m : Measurable f) (hf_b : BddBelow (Set.range f))
    (hf_a : BddAbove (Set.range f)) (P : Measure Ξ) [IsProbabilityMeasure P] (t : ℝ) :
    Integrable (fun z : Ξ ↦ max (f z + t) 0) P :=
  ((integrable_of_bounded_measurable hf_m hf_b hf_a P).add (integrable_const t)).sup
    (integrable_const 0)

private lemma bddBelow_range_cvar_of_bounded_measurable [MeasurableSpace Ξ]
    {f : Ξ → ℝ} (hf_m : Measurable f) (hf_b : BddBelow (Set.range f))
    (hf_a : BddAbove (Set.range f)) (P : Measure Ξ) [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    BddBelow (Set.range fun t : ℝ ↦ (∫ z, max (f z + t) 0 ∂P) - t * α) := by
  have hfP := integrable_of_bounded_measurable hf_m hf_b hf_a P
  refine ⟨min 0 (∫ z, f z ∂P), ?_⟩
  rintro _ ⟨t, rfl⟩
  by_cases ht : t ≤ 0
  · have hint0 : (0 : ℝ) ≤ ∫ z, max (f z + t) 0 ∂P :=
      integral_nonneg (μ := P) (f := fun z ↦ max (f z + t) 0) fun _ ↦ le_max_right _ _
    exact (min_le_left _ _).trans (by linarith [mul_nonpos_of_nonpos_of_nonneg ht hα.1.le])
  · push Not at ht
    have hm := integral_mono (hfP.add (integrable_const t))
      ((hfP.add (integrable_const t)).sup (integrable_const 0)) fun _ ↦ le_max_left _ _
    simp only [Pi.add_apply, Pi.sup_apply] at hm
    rw [integral_add hfP (integrable_const t), integral_const, probReal_univ, one_smul] at hm
    exact (min_le_right _ _).trans (by linarith [mul_le_of_le_one_right ht.le hα.2.le])

private lemma bddAbove_image_cvar_t_of_bounded_measurable [MeasurableSpace Ξ]
    (hk : Matrix.PosSemidef k) (μ₀ : Measure Ξ) (ε : ℝ)
    {f : Ξ → ℝ} (hf_m : Measurable f) (hf_b : BddBelow (Set.range f))
    (hf_a : BddAbove (Set.range f)) (α t : ℝ) :
    BddAbove ((fun P : Measure Ξ ↦ (∫ z, max (f z + t) 0 ∂P) - t * α) ''
      mmdAmbiguityBall hk μ₀ ε) := by
  obtain ⟨M, hM⟩ := hf_a
  refine ⟨max (M + t) 0 - t * α, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  have : IsProbabilityMeasure P := (mem_mmdAmbiguityBall_iff.mp hP).1
  have hm : ∫ z, max (f z + t) 0 ∂P ≤ max (M + t) 0 :=
    (integral_mono (integrable_cvar_of_bounded_measurable hf_m hf_b ⟨M, hM⟩ P t)
      (integrable_const (max (M + t) 0)) fun z ↦
        max_le_max (add_le_add (hM ⟨z, rfl⟩) le_rfl) le_rfl).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  exact sub_le_sub_right hm (t * α)

private lemma bddAbove_image_cvar_sup_of_bounded_measurable [MeasurableSpace Ξ]
    (hk : Matrix.PosSemidef k) (μ₀ : Measure Ξ) (ε : ℝ)
    {f : Ξ → ℝ} (hf_m : Measurable f) (hf_b : BddBelow (Set.range f))
    (hf_a : BddAbove (Set.range f)) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    BddAbove ((fun P : Measure Ξ ↦
      sInf (Set.range fun t : ℝ ↦ (∫ z, max (f z + t) 0 ∂P) - t * α)) ''
        mmdAmbiguityBall hk μ₀ ε) := by
  obtain ⟨M, hM⟩ := hf_a
  refine ⟨max (M + 0) 0, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  have : IsProbabilityMeasure P := (mem_mmdAmbiguityBall_iff.mp hP).1
  have h0 := csInf_le (bddBelow_range_cvar_of_bounded_measurable hf_m hf_b ⟨M, hM⟩ P hα) ⟨0, rfl⟩
  have hm : ∫ z, max (f z + 0) 0 ∂P ≤ max (M + 0) 0 :=
    (integral_mono (integrable_cvar_of_bounded_measurable hf_m hf_b ⟨M, hM⟩ P 0)
      (integrable_const (max (M + 0) 0)) fun z ↦
        max_le_max (add_le_add (hM ⟨z, rfl⟩) le_rfl) le_rfl).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  linarith

private lemma exists_perturbed_cvar_ge
    [MetricSpace Ξ] [CompactSpace Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ]
    (hk : Matrix.PosSemidef k) (hkc : Continuous (Function.uncurry k)) (μ₀ : Measure Ξ)
    [IsProbabilityMeasure μ₀] {ε : ℝ} (hε : 0 < ε) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {ζ : Ξ → ℝ} (hζ_m : Measurable ζ) (hζ_below : BddBelow (Set.range ζ))
    (hζ_above : BddAbove (Set.range ζ))
    {P : Measure Ξ} (hP : P ∈ mmdAmbiguityBall hk μ₀ ε) {η : ℝ} (hη : 0 < η) :
    ∃ Q ∈ mmdAmbiguityBall hk μ₀ ε,
      sInf (Set.range fun t : ℝ ↦ (∫ z, max (uscEnvelope Set.univ ζ z + t) 0 ∂P) - t * α) ≤
        sInf (Set.range fun t : ℝ ↦ (∫ z, max (ζ z + t) 0 ∂Q) - t * α) + η := by
  have : IsProbabilityMeasure P := (mem_mmdAmbiguityBall_iff.mp hP).1
  set ζbar : Ξ → ℝ := uscEnvelope Set.univ ζ
  obtain ⟨hζbar_usc, hζbar_below, hζbar_above, -⟩ := uscEnvelope_props hζ_below hζ_above
  let cvarScaled : (Ξ → ℝ) → Measure Ξ → ℝ := fun f Q ↦
    sInf (Set.range fun t : ℝ ↦ (∫ z, max (f z + t) 0 ∂Q) - t * α)
  set I_P : ℝ := cvarScaled ζbar P
  set I_μ : ℝ := cvarScaled ζbar μ₀
  set τ : ℝ := η / 4
  set lam : ℝ := min (1 / 2) (η / (2 * (|I_P - I_μ| + 1)))
  have hlam0 : 0 < lam := lt_min (by norm_num) (by positivity)
  have hlam1 : lam < 1 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨Q, hQ, T, hT_meas, hT_val, hQ_int⟩ :=
    exists_perturbed_measure_mem_mmdAmbiguityBall hk hkc μ₀ hε hP hζ_below hζ_above
      hlam0 hlam1 (by positivity : 0 < τ)
  have : IsProbabilityMeasure Q := (mem_mmdAmbiguityBall_iff.mp hQ).1
  have h1mla_nonneg : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1.le
  obtain ⟨Mζ, hMζ⟩ := hζ_above
  have hcvar_Q_ge : (1 - lam) * I_P + lam * I_μ - 2 * τ ≤ cvarScaled ζ Q := by
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    have hf_m : Measurable fun z : Ξ ↦ max (ζ z + t) 0 :=
      (hζ_m.add measurable_const).max measurable_const
    have hf_b : BddBelow (Set.range fun z : Ξ ↦ max (ζ z + t) 0) :=
      ⟨0, by rintro _ ⟨z, rfl⟩; exact le_max_right _ _⟩
    have hf_a : BddAbove (Set.range fun z : Ξ ↦ max (ζ z + t) 0) :=
      ⟨max (Mζ + t) 0, by
        rintro _ ⟨z, rfl⟩; exact max_le_max (add_le_add (hMζ ⟨z, rfl⟩) le_rfl) le_rfl⟩
    have hle_T : ∀ (ν : Measure Ξ) [IsProbabilityMeasure ν],
        (∫ w, max (ζbar w + t) 0 ∂ν) - 2 * τ ≤ ∫ w, max (ζ (T w) + t) 0 ∂ν := fun ν _ ↦ by
      have hν1 :=
        integrable_cvar_of_bounded_measurable hζbar_usc.measurable hζbar_below hζbar_above ν t
      have hν2 := integrable_of_bounded_measurable (hf_m.comp hT_meas)
        (hf_b.mono (Set.range_comp_subset_range T _))
        (hf_a.mono (Set.range_comp_subset_range T _)) ν
      have hm := integral_mono (hν1.sub (integrable_const (2 * τ))) hν2 fun w ↦ by
        have hw := hT_val w
        change max (ζbar w + t) 0 - 2 * τ ≤ max (ζ (T w) + t) 0
        exact sub_le_iff_le_add.mpr (max_le
          (by linarith [le_max_left (ζ (T w) + t) 0])
          (by linarith [le_max_right (ζ (T w) + t) 0, (by positivity : 0 ≤ 2 * τ)]))
      change ∫ w, (max (ζbar w + t) 0 - 2 * τ) ∂ν ≤ _ at hm
      rwa [integral_sub hν1 (integrable_const (2 * τ)), integral_const, probReal_univ,
        one_smul] at hm
    have hIP_le := csInf_le (bddBelow_range_cvar_of_bounded_measurable
      hζbar_usc.measurable hζbar_below hζbar_above P hα) ⟨t, rfl⟩
    have hIμ_le := csInf_le (bddBelow_range_cvar_of_bounded_measurable
      hζbar_usc.measurable hζbar_below hζbar_above μ₀ hα) ⟨t, rfl⟩
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left (hle_T P) h1mla_nonneg)
      (mul_le_mul_of_nonneg_left (hle_T μ₀) hlam0.le)
    rw [← hQ_int (fun z : Ξ ↦ max (ζ z + t) 0) hf_m hf_b hf_a] at hcomb
    have hP1 : I_P + t * α ≤ ∫ w, max (ζbar w + t) 0 ∂P := by linarith
    have hμ1 : I_μ + t * α ≤ ∫ w, max (ζbar w + t) 0 ∂μ₀ := by linarith
    have hcomb2 : (1 - lam) * (I_P + t * α - 2 * τ) + lam * (I_μ + t * α - 2 * τ) ≤
        ∫ z, max (ζ z + t) 0 ∂Q :=
      (add_le_add (mul_le_mul_of_nonneg_left (by linarith [hP1]) h1mla_nonneg)
        (mul_le_mul_of_nonneg_left (by linarith [hμ1]) hlam0.le)).trans hcomb
    have harith : (1 - lam) * (I_P + t * α - 2 * τ) + lam * (I_μ + t * α - 2 * τ) - t * α =
        (1 - lam) * I_P + lam * I_μ - 2 * τ := by ring
    change (1 - lam) * I_P + lam * I_μ - 2 * τ ≤ (∫ z, max (ζ z + t) 0 ∂Q) - t * α
    linarith [hcomb2, harith]
  exact ⟨Q, hQ, convex_perturbation_step hη rfl hlam0 (min_le_right _ _) hcvar_Q_ge le_rfl⟩

/-- **Stochastic minimax interchange for bounded measurable CVaR losses when `ε > 0`**: on a
compact metric Borel space `Ξ` with a jointly continuous positive-semidefinite kernel `k`,
probability reference measure `μ₀`, strictly positive radius `0 < ε`, and quantile level
`α ∈ (0, 1)`, `sSup` over `mmdAmbiguityBall hk μ₀ ε` and `sInf` over `t : ℝ` commute for
`(∫ z, max (ζ z + t) 0 ∂P) - t * α` for every bounded measurable `ζ : Ξ → ℝ`. -/
theorem sup_inf_cvar_obj_eq_inf_sup_of_bounded_measurable_of_pos_eps
    [MetricSpace Ξ] [CompactSpace Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ]
    (hk : Matrix.PosSemidef k) (hkc : Continuous (Function.uncurry k)) (μ₀ : Measure Ξ)
    [IsProbabilityMeasure μ₀] {ε : ℝ} (hε : 0 < ε) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {ζ : Ξ → ℝ} (hζ_m : Measurable ζ) (hζ_below : BddBelow (Set.range ζ))
    (hζ_above : BddAbove (Set.range ζ)) :
    sSup ((fun P : Measure Ξ ↦
        sInf (Set.range fun t : ℝ ↦ (∫ z, max (ζ z + t) 0 ∂P) - t * α)) ''
          mmdAmbiguityBall hk μ₀ ε) =
      sInf (Set.range fun t : ℝ ↦
        sSup ((fun P : Measure Ξ ↦ (∫ z, max (ζ z + t) 0 ∂P) - t * α) ''
          mmdAmbiguityBall hk μ₀ ε)) := by
  let cvarScaled : (Ξ → ℝ) → Measure Ξ → ℝ := fun f P ↦
    sInf (Set.range fun t : ℝ ↦ (∫ z, max (f z + t) 0 ∂P) - t * α)
  set ζbar : Ξ → ℝ := uscEnvelope Set.univ ζ
  obtain ⟨hζbar_usc, hζbar_below, hζbar_above, hζ_le_bar⟩ :=
    uscEnvelope_props hζ_below hζ_above
  have hball_ne : (mmdAmbiguityBall hk μ₀ ε).Nonempty :=
    ⟨μ₀, self_mem_mmdAmbiguityBall hk μ₀ hε.le⟩
  have hweak : sSup (cvarScaled ζ '' mmdAmbiguityBall hk μ₀ ε) ≤
      sInf (Set.range fun t : ℝ ↦
        sSup ((fun P : Measure Ξ ↦ (∫ z, max (ζ z + t) 0 ∂P) - t * α) ''
          mmdAmbiguityBall hk μ₀ ε)) := by
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    refine csSup_le (hball_ne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    have : IsProbabilityMeasure P := (mem_mmdAmbiguityBall_iff.mp hP).1
    exact (csInf_le (bddBelow_range_cvar_of_bounded_measurable hζ_m hζ_below hζ_above P hα)
      ⟨t, rfl⟩).trans
      (le_csSup (bddAbove_image_cvar_t_of_bounded_measurable hk μ₀ ε hζ_m hζ_below hζ_above α t)
        ⟨P, hP, rfl⟩)
  have hrhs_mono : sInf (Set.range fun t : ℝ ↦
        sSup ((fun P : Measure Ξ ↦ (∫ z, max (ζ z + t) 0 ∂P) - t * α) ''
          mmdAmbiguityBall hk μ₀ ε)) ≤
      sInf (Set.range fun t : ℝ ↦
        sSup ((fun P : Measure Ξ ↦ (∫ z, max (ζbar z + t) 0 ∂P) - t * α) ''
          mmdAmbiguityBall hk μ₀ ε)) := by
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    have hbdd_inf : BddBelow (Set.range fun s : ℝ ↦
        sSup ((fun P : Measure Ξ ↦ (∫ z, max (ζ z + s) 0 ∂P) - s * α) ''
          mmdAmbiguityBall hk μ₀ ε)) := by
      obtain ⟨b₀, hb₀⟩ := bddBelow_range_cvar_of_bounded_measurable hζ_m hζ_below hζ_above μ₀ hα
      refine ⟨b₀, ?_⟩
      rintro _ ⟨s, rfl⟩
      exact (hb₀ ⟨s, rfl⟩).trans
        (le_csSup (bddAbove_image_cvar_t_of_bounded_measurable hk μ₀ ε hζ_m hζ_below hζ_above α s)
          ⟨μ₀, self_mem_mmdAmbiguityBall hk μ₀ hε.le, rfl⟩)
    refine (csInf_le hbdd_inf ⟨t, rfl⟩).trans (csSup_le (hball_ne.image _) ?_)
    rintro _ ⟨P, hP, rfl⟩
    have : IsProbabilityMeasure P := (mem_mmdAmbiguityBall_iff.mp hP).1
    have hint_mono : ∫ z, max (ζ z + t) 0 ∂P ≤ ∫ z, max (ζbar z + t) 0 ∂P :=
      integral_mono (integrable_cvar_of_bounded_measurable hζ_m hζ_below hζ_above P t)
        (integrable_cvar_of_bounded_measurable hζbar_usc.measurable hζbar_below hζbar_above P t)
        fun z ↦ max_le_max (add_le_add (hζ_le_bar z) le_rfl) le_rfl
    exact (sub_le_sub_right hint_mono (t * α)).trans
      (le_csSup (bddAbove_image_cvar_t_of_bounded_measurable hk μ₀ ε
        hζbar_usc.measurable hζbar_below hζbar_above α t) ⟨P, hP, rfl⟩)
  have hlhs_ge : sSup (cvarScaled ζbar '' mmdAmbiguityBall hk μ₀ ε) ≤
      sSup (cvarScaled ζ '' mmdAmbiguityBall hk μ₀ ε) := by
    refine csSup_le (hball_ne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨Q, hQ, hPQ⟩ :=
      exists_perturbed_cvar_ge hk hkc μ₀ hε hα hζ_m hζ_below hζ_above hP hη
    have hQ_le := le_csSup
      (bddAbove_image_cvar_sup_of_bounded_measurable hk μ₀ ε hζ_m hζ_below hζ_above hα)
      ⟨Q, hQ, rfl⟩
    change cvarScaled ζ Q ≤ sSup (cvarScaled ζ '' mmdAmbiguityBall hk μ₀ ε) at hQ_le
    linarith
  exact le_antisymm hweak (hrhs_mono.trans
    ((sup_inf_cvar_obj_eq_inf_sup_of_upperSemicontinuous
      hk hkc μ₀ hε.le hα hζbar_usc hζbar_below).symm.trans_le hlhs_ge))

/-- **Exact semi-infinite RKHS characterization of distributionally robust CVaR when `ε > 0`**:
on a compact metric Borel space `Ξ` with a jointly continuous positive-semidefinite kernel `k`,
probability reference measure `μ₀`, strictly positive radius `0 < ε`, and quantile level
`α ∈ (0, 1)`, for any bounded measurable `ζ : Ξ → ℝ`, the worst-case CVaR objective is nonpositive
across `mmdAmbiguityBall hk μ₀ ε` if and only if there exist `t, g₀ : ℝ` and
`g : hk.KolmogorovSpace` such that `max (ζ z + t) 0 ≤ g₀ + g z` for all `z : Ξ` and
`mmdDRODualObj hk (hk.kernelMeanEmbedding μ₀) ε g₀ g ≤ t * α`. -/
theorem sup_cvar_obj_nonpos_iff_exists_rkhs_of_bounded_measurable_of_pos_eps
    [MetricSpace Ξ] [CompactSpace Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ]
    (hk : Matrix.PosSemidef k) (hkc : Continuous (Function.uncurry k)) (μ₀ : Measure Ξ)
    [IsProbabilityMeasure μ₀] {ε : ℝ} (hε : 0 < ε) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {ζ : Ξ → ℝ} (hζ_m : Measurable ζ) (hζ_below : BddBelow (Set.range ζ))
    (hζ_above : BddAbove (Set.range ζ)) :
    (∀ P ∈ mmdAmbiguityBall hk μ₀ ε,
      sInf (Set.range fun t : ℝ ↦ (∫ z, max (ζ z + t) 0 ∂P) - t * α) ≤ 0) ↔
    ∃ (t g₀ : ℝ) (g : hk.KolmogorovSpace),
      (let : RKHS ℝ hk.KolmogorovSpace Ξ ℝ := hk.rkhs;
        ∀ z : Ξ, max (ζ z + t) 0 ≤ g₀ + g z) ∧
      mmdDRODualObj hk (hk.kernelMeanEmbedding μ₀) ε g₀ g ≤ t * α := by
  let : RKHS ℝ hk.KolmogorovSpace Ξ ℝ := hk.rkhs
  constructor
  · intro hall
    have hball_ne : (mmdAmbiguityBall hk μ₀ ε).Nonempty :=
      ⟨μ₀, self_mem_mmdAmbiguityBall hk μ₀ hε.le⟩
    have hsup_le : sSup ((fun P : Measure Ξ ↦
        sInf (Set.range fun t : ℝ ↦ (∫ z, max (ζ z + t) 0 ∂P) - t * α)) ''
          mmdAmbiguityBall hk μ₀ ε) ≤ 0 :=
      csSup_le (hball_ne.image _) (by rintro _ ⟨P, hP, rfl⟩; exact hall P hP)
    rw [sup_inf_cvar_obj_eq_inf_sup_of_bounded_measurable_of_pos_eps
      hk hkc μ₀ hε hα hζ_m hζ_below hζ_above] at hsup_le
    obtain ⟨mζ, hmζ⟩ := id hζ_below
    obtain ⟨Mζ, hMζ⟩ := id hζ_above
    have hζ_abs : ∃ B : ℝ, ∀ z : Ξ, |ζ z| ≤ B :=
      ⟨max |mζ| |Mζ|, fun z ↦ abs_le.mpr
        ⟨by linarith [hmζ ⟨z, rfl⟩, neg_abs_le mζ, le_max_left |mζ| |Mζ|],
         (hMζ ⟨z, rfl⟩).trans ((le_abs_self Mζ).trans (le_max_right |mζ| |Mζ|))⟩⟩
    obtain ⟨t, g₀, g, hdom, hobj⟩ := exists_mmdDRCVaR_dual_attained_of_pos_eps hk
      (hk.integrable_kolmogorovFeature hkc μ₀) hε hα hζ_m hζ_abs (r := 0) fun η hη ↦ by
      obtain ⟨_, ⟨t, rfl⟩, ht_lt⟩ :=
        exists_lt_of_csInf_lt (Set.range_nonempty _) (hsup_le.trans_lt (half_pos hη))
      dsimp only at ht_lt
      set f : Ξ → ℝ := fun z ↦ max (ζ z + t) 0
      have hf_m : Measurable f := (hζ_m.add measurable_const).max measurable_const
      have hf_b : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨z, rfl⟩; exact le_max_right _ _⟩
      have hf_a : BddAbove (Set.range f) :=
        ⟨max (Mζ + t) 0, by
          rintro _ ⟨z, rfl⟩
          exact max_le_max (add_le_add (hMζ ⟨z, rfl⟩) le_rfl) le_rfl⟩
      have hprim_le : mmdDROPrimalVal hk μ₀ ε f - t * α < η / 2 := by
        rw [mmdDROPrimalVal_def]
        have hsup_f_le : sSup ((fun P : Measure Ξ ↦ ∫ z, f z ∂P) '' mmdAmbiguityBall hk μ₀ ε) ≤
            sSup ((fun P : Measure Ξ ↦ (∫ z, f z ∂P) - t * α) ''
              mmdAmbiguityBall hk μ₀ ε) + t * α := by
          refine csSup_le (hball_ne.image _) ?_
          rintro _ ⟨P, hP, rfl⟩
          exact sub_le_iff_le_add.mp (le_csSup
            (bddAbove_image_cvar_t_of_bounded_measurable hk μ₀ ε hζ_m hζ_below hζ_above α t)
            ⟨P, hP, rfl⟩)
        linarith
      have hdual_lt : mmdDRODualVal hk (hk.kernelMeanEmbedding μ₀) ε f < t * α + η / 2 := by
        rw [← mmdDROPrimalVal_eq_mmdDRODualVal_of_bounded_measurable_of_pos_eps
          hk hkc μ₀ hε hf_m hf_b hf_a]
        linarith
      rw [mmdDRODualVal_def] at hdual_lt
      obtain ⟨_, ⟨g₀, g, hdom, rfl⟩, hv_lt⟩ := exists_lt_of_csInf_lt
        (⟨mmdDRODualObj hk (hk.kernelMeanEmbedding μ₀) ε (max (Mζ + t) 0) 0,
          max (Mζ + t) 0, 0, fun z ↦ by
            simp only [hk.rkhs_apply, inner_zero_right, add_zero]
            exact max_le_max (add_le_add (hMζ ⟨z, rfl⟩) le_rfl) le_rfl, rfl⟩ :
          {v : ℝ | ∃ (g₀ : ℝ) (g : hk.KolmogorovSpace),
            (let : RKHS ℝ hk.KolmogorovSpace Ξ ℝ := hk.rkhs; ∀ z, f z ≤ g₀ + g z) ∧
            mmdDRODualObj hk (hk.kernelMeanEmbedding μ₀) ε g₀ g = v}.Nonempty) hdual_lt
      exact ⟨t, g₀, g, hdom, by linarith⟩
    exact ⟨t, g₀, g, hdom, sub_nonpos.mp hobj⟩
  · rintro ⟨t, g₀, g, hdom, hobj⟩
    exact sup_cvar_obj_nonpos_of_exists_rkhs hk
      (fun P hP ↦ by
        have : IsProbabilityMeasure P := (mem_mmdAmbiguityBall_iff.mp hP).1
        exact hk.integrable_kolmogorovFeature hkc P)
      ⟨hα.1.le, hα.2.le⟩
      (fun P hP ↦ by
        have : IsProbabilityMeasure P := (mem_mmdAmbiguityBall_iff.mp hP).1
        exact integrable_of_bounded_measurable hζ_m hζ_below hζ_above P)
      hdom (sub_nonpos.mpr hobj)

end MeasurableStrongDuality

section PositiveRadiusWitnesses

/-- **Positive-radius dual attainment witness on `[0, 1]`**: under the Gaussian RBF kernel
`k(x, y) = exp(-(x - y)^2)`, centered at `δ₀` with radius `ε = 1 / 2`, the discontinuous loss
`ℓ = 1_{(0, 1]}` satisfies strong duality `1 = 1` and its dual infimum is attained by `(1, 0)`.
-/
theorem mmdDRO_dual_attained_indicator_Ioc :
    let I := Set.Icc (0 : ℝ) 1
    let kI : ↥I → ↥I → ℝ := fun x y ↦ Real.exp (-((x : ℝ) - (y : ℝ)) ^ 2)
    let hk : Matrix.PosSemidef kI := by
      convert Matrix.posSemidef_rexp_neg_mul_sq_norm_comp (Subtype.val : ↥I → ℝ) zero_le_one
        using 2 with x y
      simp [kI, Real.norm_eq_abs, sq_abs]
    let x₀ : ↥I := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    let μ₀ : Measure ↥I := Measure.dirac x₀
    let ℓ : ↥I → ℝ := Set.indicator {x : ↥I | (0 : ℝ) < x.1} (fun _ ↦ (1 : ℝ))
    mmdDROPrimalVal hk μ₀ (1 / 2) ℓ = 1 ∧
      mmdDRODualVal hk (hk.kernelMeanEmbedding μ₀) (1 / 2) ℓ = 1 ∧
      ∃ (g₀ : ℝ) (g : hk.KolmogorovSpace),
        (let : RKHS ℝ hk.KolmogorovSpace ↥I ℝ := hk.rkhs; ∀ x, ℓ x ≤ g₀ + g x) ∧
        mmdDRODualObj hk (hk.kernelMeanEmbedding μ₀) (1 / 2) g₀ g = 1 := by
  intro I kI hk x₀ μ₀ ℓ
  let : RKHS ℝ hk.KolmogorovSpace ↥I ℝ := hk.rkhs
  have hkc : Continuous (Function.uncurry kI) := by fun_prop
  have hε : (0 : ℝ) < 1 / 2 := by norm_num
  have hℓ_m : Measurable ℓ :=
    measurable_const.indicator (isOpen_lt continuous_const continuous_subtype_val).measurableSet
  have hℓ_below : BddBelow (Set.range ℓ) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; exact Set.indicator_apply_nonneg fun _ ↦ zero_le_one⟩
  have hℓ_above : BddAbove (Set.range ℓ) :=
    ⟨1, by rintro _ ⟨x, rfl⟩; exact Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)⟩
  have hfeas1 : ∀ x : ↥I, ℓ x ≤ (1 : ℝ) + (0 : hk.KolmogorovSpace) x := fun x ↦ by
    have hle : ℓ x ≤ 1 := Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
    simpa [hk.rkhs_apply] using hle
  have hobj1 : mmdDRODualObj hk (hk.kernelMeanEmbedding μ₀) (1 / 2) 1 0 = 1 := by
    simp [mmdDRODualObj_def]
  have hdual_le : mmdDRODualVal hk (hk.kernelMeanEmbedding μ₀) (1 / 2) ℓ ≤ 1 := by
    rw [mmdDRODualVal_def]
    refine csInf_le ⟨0, by
      rintro _ ⟨g₀, g, hdom, rfl⟩
      have hmmd0 : mmd hk μ₀ μ₀ ≤ 0 := by rw [mmd_def, sub_self, norm_zero]
      have h0 := integral_le_mmdDRODualObj hk hmmd0
        (hk.integrable_kolmogorovFeature hkc μ₀)
        (integrable_of_bounded_measurable hℓ_m hℓ_below hℓ_above μ₀) hdom
      have hmono := mmdDRODualObj_mono_eps hk (hk.kernelMeanEmbedding μ₀) hε.le g₀ g
      have hint0 : ∫ x, ℓ x ∂μ₀ = 0 := by
        rw [integral_dirac]; dsimp only [ℓ, x₀]
        exact Set.indicator_of_notMem (by change ¬ ((0 : ℝ) < (0 : ℝ)); norm_num) _
      linarith⟩ ⟨1, 0, hfeas1, hobj1⟩
  have hdual_ge : 1 ≤ mmdDRODualVal hk (hk.kernelMeanEmbedding μ₀) (1 / 2) ℓ := by
    rw [mmdDRODualVal_def]
    refine le_csInf ⟨1, 1, 0, hfeas1, hobj1⟩ ?_
    rintro v ⟨g₀, g, hdom, rfl⟩
    let xn : ℕ → ↥I := fun n ↦
      ⟨1 / ((n : ℝ) + 1), ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩⟩
    have hcont : Continuous fun x : ↥I ↦ g₀ + g x := by
      rw [show (fun x ↦ g₀ + g x) = fun x ↦ g₀ + continuousMapOfRKHS hk hkc g x from
        funext fun x ↦ by simp [continuousMapOfRKHS_apply]]
      exact continuous_const.add (continuousMapOfRKHS hk hkc g).continuous
    have hlim : Tendsto (fun n ↦ g₀ + g (xn n)) atTop (𝓝 (g₀ + g x₀)) :=
      (hcont.tendsto x₀).comp (tendsto_subtype_rng.mpr
        (by simpa [x₀] using tendsto_one_div_add_atTop_nhds_zero_nat))
    have h1_le : 1 ≤ g₀ + g x₀ := ge_of_tendsto' hlim fun n ↦ by
      have hpos : (0 : ℝ) < (xn n).1 := by dsimp only [xn]; positivity
      have hdom_n := hdom (xn n); dsimp only [ℓ] at hdom_n
      rwa [Set.indicator_of_mem hpos] at hdom_n
    rw [mmdDRODualObj_def, hk.kernelMeanEmbedding_dirac, real_inner_comm, ← hk.rkhs_apply]
    have hnorm : 0 ≤ (1 / 2 : ℝ) * ‖g‖ := mul_nonneg hε.le (norm_nonneg g)
    linarith
  have hdual_eq : mmdDRODualVal hk (hk.kernelMeanEmbedding μ₀) (1 / 2) ℓ = 1 :=
    le_antisymm hdual_le hdual_ge
  have hprim_eq : mmdDROPrimalVal hk μ₀ (1 / 2) ℓ = 1 :=
    (mmdDROPrimalVal_eq_mmdDRODualVal_of_bounded_measurable_of_pos_eps
      hk hkc μ₀ hε hℓ_m hℓ_below hℓ_above).trans hdual_eq
  exact ⟨hprim_eq, hdual_eq, 1, 0, hfeas1, hobj1⟩

/-- **Positive-radius DR-CVaR semi-infinite attainment witness on `[0, 1]`**: under the Gaussian
RBF kernel `k(x, y) = exp(-(x - y)^2)`, centered at `δ₀` with radius `ε = 1 / 2` and quantile
level `α = 1 / 2`, the discontinuous loss `ζ(x) = if 0 < x then 0 else -1` satisfies both sides
of `sup_cvar_obj_nonpos_iff_exists_rkhs_of_bounded_measurable_of_pos_eps`. -/
theorem mmdDRCVaR_attained_indicator_Ioc :
    let I := Set.Icc (0 : ℝ) 1
    let kI : ↥I → ↥I → ℝ := fun x y ↦ Real.exp (-((x : ℝ) - (y : ℝ)) ^ 2)
    let hk : Matrix.PosSemidef kI := by
      convert Matrix.posSemidef_rexp_neg_mul_sq_norm_comp (Subtype.val : ↥I → ℝ) zero_le_one
        using 2 with x y
      simp [kI, Real.norm_eq_abs, sq_abs]
    let x₀ : ↥I := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    let μ₀ : Measure ↥I := Measure.dirac x₀
    let ζ : ↥I → ℝ := fun x ↦ if (0 : ℝ) < x.1 then 0 else -1
    (∀ P ∈ mmdAmbiguityBall hk μ₀ (1 / 2),
      sInf (Set.range fun t : ℝ ↦ (∫ z, max (ζ z + t) 0 ∂P) - t * (1 / 2)) ≤ 0) ∧
      ∃ (t g₀ : ℝ) (g : hk.KolmogorovSpace),
        (let : RKHS ℝ hk.KolmogorovSpace ↥I ℝ := hk.rkhs;
          ∀ z : ↥I, max (ζ z + t) 0 ≤ g₀ + g z) ∧
        mmdDRODualObj hk (hk.kernelMeanEmbedding μ₀) (1 / 2) g₀ g ≤ t * (1 / 2) := by
  intro I kI hk x₀ μ₀ ζ
  let : RKHS ℝ hk.KolmogorovSpace ↥I ℝ := hk.rkhs
  have hkc : Continuous (Function.uncurry kI) := by fun_prop
  have hε : (0 : ℝ) < 1 / 2 := by norm_num
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hζ_m : Measurable ζ := Measurable.ite
    (isOpen_lt continuous_const continuous_subtype_val).measurableSet
    measurable_const measurable_const
  have hζ_below : BddBelow (Set.range ζ) := ⟨-1, by
    rintro _ ⟨x, rfl⟩; dsimp only [ζ]; split_ifs <;> norm_num⟩
  have hζ_above : BddAbove (Set.range ζ) := ⟨0, by
    rintro _ ⟨x, rfl⟩; dsimp only [ζ]; split_ifs <;> norm_num⟩
  have hrhs : ∃ (t g₀ : ℝ) (g : hk.KolmogorovSpace),
      (∀ z : ↥I, max (ζ z + t) 0 ≤ g₀ + g z) ∧
      mmdDRODualObj hk (hk.kernelMeanEmbedding μ₀) (1 / 2) g₀ g ≤ t * (1 / 2) := by
    refine ⟨0, 0, 0, fun z ↦ ?_, by simp [mmdDRODualObj_def]⟩
    simp only [hk.rkhs_apply, inner_zero_right, add_zero, ζ]
    split_ifs <;> norm_num
  have hlhs : ∀ P ∈ mmdAmbiguityBall hk μ₀ (1 / 2),
      sInf (Set.range fun t : ℝ ↦ (∫ z, max (ζ z + t) 0 ∂P) - t * (1 / 2)) ≤ 0 :=
    (sup_cvar_obj_nonpos_iff_exists_rkhs_of_bounded_measurable_of_pos_eps
      hk hkc μ₀ hε hα hζ_m hζ_below hζ_above).mpr hrhs
  exact ⟨hlhs, hrhs⟩

end PositiveRadiusWitnesses

end PaperLib.Optimization
