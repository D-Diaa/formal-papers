/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.BGOCapacityDecomp

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Quantitative Diffuse Divergence Representations and Smooth Mollification

This module develops two measure-approximation ingredients for nonlinear potential PDEs on a
bounded open domain $\Omega \subseteq \mathbb{R}^N$ ($N \ge 1$, $1 < p$):

* a quantitative countable series decomposition and small-flux divergence representation
  $\rho = f - \mathrm{div}\,g$ for finite $p$-capacity diffuse measures $\rho$ with
  $0 \le f \in L^1(\Omega)$, $\int_\Omega f\,dx \le (\rho(\Omega)).\mathrm{toReal}$, and
  $\lVert g\rVert_{L^{p/(p-1)}(\Omega)} \le 2^{-n}$;
* compactly supported nonnegative $C_c^\infty(\Omega)$ mollification of any finite Borel measure
  $\tau$ on $\Omega$ with nonincreasing total mass and narrow convergence
  $h_n\,dx|_\Omega \to \tau$ on $\Omega$.

## Main declarations

* `TauCeti.PDE.diffuse_series_sum_bounds`: bundled countable series decomposition of a finite
  $p$-capacity diffuse measure $\mu_0$ on $\Omega$ with summable $L^1$ density norms, summable
  $L^{p/(p-1)}$ flux norms bounded by $2$, and limit divergence representation
  $\mu_0 = (\sum_k f_k) - \mathrm{div}(\sum_k g_k)$.
* `TauCeti.PDE.exists_diffuse_divergenceRep_small_flux`: quantitative divergence representation
  $\rho = f - \mathrm{div}\,g$ with $0 \le f$,
  $\int_\Omega f\,dx \le (\rho(\Omega)).\mathrm{toReal}$, and
  $\lVert g\rVert_{L^{p/(p-1)}(\Omega)} \le 2^{-n}$.
* `TauCeti.PDE.exists_smooth_mollification_tendstoNarrowOn`: compactly supported nonnegative
  $C_c^\infty(\Omega)$ mollification of any finite Borel measure on a bounded open set $\Omega$
  converging narrowly on $\Omega$ with nonincreasing total mass.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

/-! ### Quantitative Diffuse Divergence Representation and Smooth Mollification -/

section ShortfallAndMollification

variable {N : ℕ}

private lemma integral_withDensity_ofReal_eq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {E ψ : α → ℝ}
    (hE_nn : ∀ x, 0 ≤ E x) (hE_m : AEMeasurable E μ) :
    ∫ x, ψ x ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (E x))) = ∫ x, E x * ψ x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hE_m.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (hE_nn x), smul_eq_mul]

private lemma tsum_inv_two_pow : ∑' k : ℕ, ((2 : ℝ≥0∞) ^ k)⁻¹ = 2 := by
  have hconv : (fun k : ℕ ↦ ((2 : ℝ≥0∞) ^ k)⁻¹) = fun k : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ k :=
    funext fun _ ↦ ENNReal.inv_pow
  rw [hconv, ENNReal.tsum_geometric ((2 : ℝ≥0∞)⁻¹)]
  have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by simp [← one_div, ENNReal.sub_half]
  rw [hsub, inv_inv]

/-- Countable series decomposition of a finite $p$-capacity diffuse measure $\mu_0$ on a bounded
open set $\Omega \subseteq \mathbb{R}^N$ ($N \ge 1$, $1 < p$) together with summable $L^1$ density
bounds, total $L^{p/(p-1)}$ flux sum at most $2$, and the summed divergence representation
$\mu_0 = (\sum_k f_k) - \mathrm{div}(\sum_k g_k)$. -/
theorem diffuse_series_sum_bounds [NeZero N] {p : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {μ₀ : Measure (EuclideanSpace ℝ (Fin N))}
    (hp : 1 < p) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hμ₀ : μ₀ Ω < ⊤) (hμ₀_diff : IsPCapDiffuseOn p Ω μ₀) :
    ∃ (νSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N)))
      (fSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
      (gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      μ₀.restrict Ω = Measure.sum νSeq ∧
      (∀ k, IsPCapDiffuseOn p Ω (νSeq k)) ∧
      (∀ k, HasDivergenceRepOn p Ω (νSeq k) (fSeq k) (gSeq k)) ∧
      (∀ k x, 0 ≤ fSeq k x) ∧
      (∀ k, IntegrableOn (fSeq k) Ω volume) ∧
      (∀ k, MemLp (fSeq k) (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)) ∧
      (∀ k, ∫ x in Ω, fSeq k x ∂volume ≤ (νSeq k Ω).toReal) ∧
      (∀ k, eLpNorm (gSeq k) (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) ≤
        ((2 : ℝ≥0∞) ^ k)⁻¹) ∧
      IntegrableOn (fun x ↦ ∑' k, fSeq k x) Ω volume ∧
      MemLp (fun x ↦ ∑' k, gSeq k x) (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) ∧
      HasDivergenceRepOn p Ω μ₀ (fun x ↦ ∑' k, fSeq k x) (fun x ↦ ∑' k, gSeq k x) ∧
      (∑' k, ∫⁻ x in Ω, ‖fSeq k x‖ₑ ∂volume < ⊤) ∧
      (∑' k, eLpNorm (gSeq k) (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) ≤ 2) := by
  obtain ⟨νSeq, fSeq, gSeq, hsum_eq, _, hν_diff, hrep_seq, hf_nn, hf_int, hf_lp, hf_mass,
    hg_norm⟩ := exists_diffuse_series_decomp hp hΩ hΩb hμ₀ hμ₀_diff
  have hsum_Ω_lt : (Measure.sum νSeq) Ω < ⊤ := by rwa [← hsum_eq, Measure.restrict_apply_self]
  have hν_sum : Summable (fun k ↦ (νSeq k Ω).toReal) :=
    ENNReal.summable_toReal (by rw [← Measure.sum_apply νSeq hΩ.measurableSet]; exact hsum_Ω_lt.ne)
  have hf_lint_le : ∀ k, ∫⁻ x in Ω, ‖fSeq k x‖ₑ ∂volume ≤ ENNReal.ofReal ((νSeq k Ω).toReal) :=
    fun k ↦ by
      have heq : ∫⁻ x in Ω, ‖fSeq k x‖ₑ ∂volume = ENNReal.ofReal (∫ x in Ω, fSeq k x ∂volume) := by
        rw [← ofReal_integral_norm_eq_lintegral_eNorm (hf_int k)]
        congr 1
        exact integral_congr_ae (Eventually.of_forall fun x ↦ Real.norm_of_nonneg (hf_nn k x))
      rw [heq]; exact ENNReal.ofReal_le_ofReal (hf_mass k)
  have hf_lint_sum : ∑' k, ∫⁻ x in Ω, ‖fSeq k x‖ₑ ∂volume < ⊤ :=
    (tsum_le_tsum hf_lint_le).trans_lt (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hν_sum]
      exact ENNReal.ofReal_lt_top)
  have hg_eLp_le2 :
      ∑' k, eLpNorm (gSeq k) (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) ≤ 2 :=
    (tsum_le_tsum hg_norm).trans_eq tsum_inv_two_pow
  obtain ⟨hF_int, hG_lp, hrep_sum⟩ := hasDivergenceRepOn_sum hp hΩ.measurableSet hΩb hrep_seq
    hf_lint_sum (hg_eLp_le2.trans_lt ENNReal.ofNat_lt_top) hsum_Ω_lt
  have hrep_μ₀ : HasDivergenceRepOn p Ω μ₀ (fun x ↦ ∑' k, fSeq k x) (fun x ↦ ∑' k, gSeq k x) := by
    refine hasDivergenceRepOn_iff.mpr ⟨hF_int, hG_lp, fun φ hφ1 hφ2 hφ3 ↦ ?_⟩
    have h0 := (hasDivergenceRepOn_iff.mp hrep_sum).2.2 φ hφ1 hφ2 hφ3
    rwa [← hsum_eq, Measure.restrict_restrict hΩ.measurableSet, inter_self] at h0
  exact ⟨νSeq, fSeq, gSeq, hsum_eq, hν_diff, hrep_seq, hf_nn, hf_int, hf_lp, hf_mass, hg_norm,
    hF_int, hG_lp, hrep_μ₀, hf_lint_sum, hg_eLp_le2⟩

/-- Quantitative divergence representation of any finite $p$-capacity diffuse measure $\rho$ on a
bounded open set $\Omega \subseteq \mathbb{R}^N$ ($N \ge 1$, $1 < p$) with nonnegative $L^1$ density
bounded by $(\rho(\Omega)).\mathrm{toReal}$ and residual flux norm at most $2^{-n}$. -/
theorem exists_diffuse_divergenceRep_small_flux [NeZero N] {p : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {ρ : Measure (EuclideanSpace ℝ (Fin N))}
    (hp : 1 < p) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hρ : ρ Ω < ⊤) (hρ_diff : IsPCapDiffuseOn p Ω ρ) (n : ℕ) :
    ∃ (f : EuclideanSpace ℝ (Fin N) → ℝ)
      (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      HasDivergenceRepOn p Ω ρ f g ∧
      (∀ x, 0 ≤ f x) ∧
      IntegrableOn f Ω volume ∧
      ∫ x in Ω, f x ∂volume ≤ (ρ Ω).toReal ∧
      eLpNorm g (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) ≤ ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  set c : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (n + 1)
  set C : ℝ := (2 : ℝ) ^ (n + 1)
  have hC_pos : 0 < C := by positivity
  have hc_eq : ENNReal.ofReal C = c := by
    dsimp only [C, c]; rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  have hc_ne_top : c ≠ ⊤ := hc_eq ▸ ENNReal.ofReal_ne_top
  have hc_toReal : c.toReal = C := by rw [← hc_eq, ENNReal.toReal_ofReal hC_pos.le]
  have hcρ_lt : (c • ρ) Ω < ⊤ := by
    rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc_ne_top.lt_top hρ
  have hcρ_diff : IsPCapDiffuseOn p Ω (c • ρ) := isPCapDiffuseOn_iff.mpr fun E hEm hEΩ hcap ↦ by
    rw [smul_apply, smul_eq_mul, isPCapDiffuseOn_iff.mp hρ_diff E hEm hEΩ hcap, mul_zero]
  obtain ⟨νSeq, fSeq, gSeq, hsum_eq, _, hrep_seq, hf_nn, hf_int, _, hf_mass, _, hF_int, hG_lp,
    hrep_cρ, _, hg_eLp_le2⟩ := diffuse_series_sum_bounds hp hΩ hΩb hcρ_lt hcρ_diff
  set q : ℝ≥0∞ := ENNReal.ofReal (p / (p - 1))
  have hq_gt1 : 1 < p / (p - 1) := by rw [one_lt_div (sub_pos.mpr hp)]; linarith
  have : Fact (1 ≤ q) := ⟨ENNReal.one_le_ofReal.mpr hq_gt1.le⟩
  let F : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ∑' k, fSeq k x
  let G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun x ↦ ∑' k, gSeq k x
  have hF_nn : ∀ x, 0 ≤ F x := fun x ↦ tsum_nonneg fun k ↦ hf_nn k x
  have hF_mass : ∫ x in Ω, F x ∂volume ≤ C * (ρ Ω).toReal := by
    have h1 : ENNReal.ofReal (∫ x in Ω, F x ∂volume) = ∫⁻ x in Ω, ‖F x‖ₑ ∂volume := by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm hF_int]
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun x ↦ (Real.norm_of_nonneg (hF_nn x)).symm)
    have h2 : ∫⁻ x in Ω, ‖F x‖ₑ ∂volume ≤ ∑' k, ∫⁻ x in Ω, ‖fSeq k x‖ₑ ∂volume := by
      have hle_pt : ∀ x, ‖F x‖ₑ ≤ ∑' k, ‖fSeq k x‖ₑ := fun x ↦ by
        rw [← ofReal_norm, Real.norm_of_nonneg (hF_nn x)]
        by_cases hsm : Summable (fun k ↦ fSeq k x)
        · rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hf_nn k x) hsm]
          exact tsum_le_tsum fun k ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (hf_nn k x)]
        · simp [F, tsum_eq_zero_of_not_summable hsm]
      calc ∫⁻ x in Ω, ‖F x‖ₑ ∂volume ≤ ∫⁻ x in Ω, (∑' k, ‖fSeq k x‖ₑ) ∂volume :=
            lintegral_mono hle_pt
        _ = ∑' k, ∫⁻ x in Ω, ‖fSeq k x‖ₑ ∂volume :=
            lintegral_tsum fun k ↦ (hf_int k).aestronglyMeasurable.eNorm
    have h3 : ∑' k, ∫⁻ x in Ω, ‖fSeq k x‖ₑ ∂volume ≤ c * ρ Ω := by
      have hfk : ∀ k, ∫⁻ x in Ω, ‖fSeq k x‖ₑ ∂volume ≤ νSeq k Ω := fun k ↦ by
        have heq : ∫⁻ x in Ω, ‖fSeq k x‖ₑ ∂volume =
            ENNReal.ofReal (∫ x in Ω, fSeq k x ∂volume) := by
          rw [← ofReal_integral_norm_eq_lintegral_eNorm (hf_int k)]
          congr 1
          exact integral_congr_ae (Eventually.of_forall fun x ↦ Real.norm_of_nonneg (hf_nn k x))
        rw [heq]; exact (ENNReal.ofReal_le_ofReal (hf_mass k)).trans ENNReal.ofReal_toReal_le
      calc ∑' k, ∫⁻ x in Ω, ‖fSeq k x‖ₑ ∂volume ≤ ∑' k, νSeq k Ω := tsum_le_tsum hfk
        _ = (Measure.sum νSeq) Ω := (Measure.sum_apply νSeq hΩ.measurableSet).symm
        _ = c * ρ Ω := by rw [← hsum_eq, Measure.restrict_apply_self, smul_apply, smul_eq_mul]
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top hc_ne_top hρ.ne) (h1 ▸ h2.trans h3)
    rwa [ENNReal.toReal_ofReal (integral_nonneg hF_nn), ENNReal.toReal_mul, hc_toReal] at hto
  have hG_norm : eLpNorm G q (volume.restrict Ω) ≤ 2 := by
    let GLp : ℕ → Lp (EuclideanSpace ℝ (Fin N)) q (volume.restrict Ω) :=
      fun k ↦ (hasDivergenceRepOn_iff.mp (hrep_seq k)).2.1.toLp (gSeq k)
    have hGLp_sum : ∑' k, ‖GLp k‖ₑ ≤ 2 := by
      have heq : ∀ k, ‖GLp k‖ₑ = eLpNorm (gSeq k) q (volume.restrict Ω) :=
        fun k ↦ Lp.eNorm_toLp (hasDivergenceRepOn_iff.mp (hrep_seq k)).2.1
      simpa only [heq] using hg_eLp_le2
    have hGLp_ae : ⇑(∑' k, GLp k) =ᵐ[volume.restrict Ω] G := by
      filter_upwards [Lp.coeFn_tsum (hGLp_sum.trans_lt ENNReal.ofNat_lt_top).ne,
        ae_all_iff.mpr fun k ↦ (hasDivergenceRepOn_iff.mp (hrep_seq k)).2.1.coeFn_toLp]
        with x hx1 hx2
      exact hx1.trans (tsum_congr fun k ↦ hx2 k)
    have hsumm : Summable (fun k ↦ ‖GLp k‖) := by
      simpa only [eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm] using
        ENNReal.summable_toReal (hGLp_sum.trans_lt ENNReal.ofNat_lt_top).ne
    have hle_norm : ‖∑' k, GLp k‖ₑ ≤ ∑' k, ‖GLp k‖ₑ := by
      rw [← ofReal_norm]
      calc ENNReal.ofReal ‖∑' k, GLp k‖ ≤ ENNReal.ofReal (∑' k, ‖GLp k‖) :=
            ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hsumm)
        _ = ∑' k, ENNReal.ofReal ‖GLp k‖ :=
            ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsumm
        _ = ∑' k, ‖GLp k‖ₑ := tsum_congr fun k ↦ ofReal_norm (GLp k)
    have heq_G : eLpNorm G q (volume.restrict Ω) = ‖∑' k, GLp k‖ₑ := by
      rw [← eLpNorm_congr_ae hGLp_ae, Lp.eNorm_def]
    exact heq_G ▸ hle_norm.trans hGLp_sum
  let f : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ C⁻¹ * F x
  let g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun x ↦ C⁻¹ • G x
  have hrep_ρ : HasDivergenceRepOn p Ω ρ f g := by
    refine hasDivergenceRepOn_iff.mpr ⟨hF_int.const_mul C⁻¹, hG_lp.const_smul C⁻¹,
      fun φ hφ_cd hφ_cs hφ_ts ↦ ?_⟩
    have h0 := (hasDivergenceRepOn_iff.mp hrep_cρ).2.2 φ hφ_cd hφ_cs hφ_ts
    rw [Measure.restrict_smul, integral_smul_measure, smul_eq_mul, hc_toReal] at h0
    have h1 : ∫ x in Ω, f x * φ x ∂volume = C⁻¹ * ∫ x in Ω, F x * φ x ∂volume := by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    have h2 : ∫ x in Ω, (fderiv ℝ φ x) (g x) ∂volume =
        C⁻¹ * ∫ x in Ω, (fderiv ℝ φ x) (G x) ∂volume := by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only [g]; rw [map_smul, smul_eq_mul])
    rw [h1, h2, ← mul_add, ← h0, inv_mul_cancel_left₀ hC_pos.ne']
  refine ⟨f, g, hrep_ρ, fun x ↦ mul_nonneg (inv_nonneg.mpr hC_pos.le) (hF_nn x),
    hF_int.const_mul C⁻¹, ?_, ?_⟩
  · calc ∫ x in Ω, f x ∂volume = C⁻¹ * ∫ x in Ω, F x ∂volume := integral_const_mul C⁻¹ F
      _ ≤ C⁻¹ * (C * (ρ Ω).toReal) := mul_le_mul_of_nonneg_left hF_mass (inv_nonneg.mpr hC_pos.le)
      _ = (ρ Ω).toReal := inv_mul_cancel_left₀ hC_pos.ne' _
  · have hg_eLp : eLpNorm g q (volume.restrict Ω) =
        ENNReal.ofReal C⁻¹ * eLpNorm G q (volume.restrict Ω) := by
      change eLpNorm (C⁻¹ • G) q (volume.restrict Ω) = _
      rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (inv_nonneg.mpr hC_pos.le)]
    rw [hg_eLp, ENNReal.ofReal_inv_of_pos hC_pos, hc_eq]
    calc ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ * eLpNorm G q (volume.restrict Ω)
        ≤ ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ * 2 := mul_le_mul_right hG_norm _
      _ = ((2 : ℝ≥0∞) ^ n)⁻¹ := by
          rw [pow_succ, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by simp)), mul_assoc,
            ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]

/-- Compactly supported nonnegative $C_c^\infty(\Omega)$ mollification of any finite Borel measure
$\tau$ on a bounded open domain $\Omega \subseteq \mathbb{R}^N$ ($N \ge 1$) with nonincreasing
total mass and narrow convergence $h_n\,dx|_\Omega \to \tau$ on $\Omega$. -/
theorem exists_smooth_mollification_tendstoNarrowOn [NeZero N]
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {τ : Measure (EuclideanSpace ℝ (Fin N))} (hτ : τ Ω < ⊤) :
    ∃ hSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (hSeq n)) ∧
      (∀ n, HasCompactSupport (hSeq n)) ∧
      (∀ n, tsupport (hSeq n) ⊆ Ω) ∧
      (∀ n x, 0 ≤ hSeq n x) ∧
      (∀ n, IntegrableOn (hSeq n) Ω volume) ∧
      (∀ n, ∫ x in Ω, hSeq n x ∂volume ≤ (τ Ω).toReal) ∧
      TendstoNarrowOn Ω atTop
        (fun n ↦ (volume.withDensity (fun x ↦ ENNReal.ofReal (hSeq n x))).restrict Ω) τ := by
  have hΩc_ne : Ωᶜ.Nonempty := by
    obtain ⟨R, hR⟩ := hΩb.subset_closedBall (0 : EuclideanSpace ℝ (Fin N))
    let i₀ : Fin N := ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩
    let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.basisFun (Fin N) ℝ i₀
    refine ⟨(max R 0 + 1) • e₀, fun hy ↦ ?_⟩
    have hle : ‖(max R 0 + 1) • e₀‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hy
    have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin N) ℝ).orthonormal.1 i₀
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ max R 0 + 1), he₀, mul_one] at hle
    linarith [le_max_left R 0]
  let r : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hr_pos : ∀ n, 0 < r n := fun n ↦ by dsimp only [r]; positivity
  let K : ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun n ↦ {x | 2 * r n ≤ Metric.infDist x Ωᶜ}
  have hK_sub : ∀ n, K n ⊆ Ω := fun n x hx ↦ by_contra fun hxΩ ↦ by
    have h0 : Metric.infDist x Ωᶜ = 0 := Metric.infDist_zero_of_mem hxΩ
    change 2 * r n ≤ Metric.infDist x Ωᶜ at hx; linarith [hr_pos n]
  have hK_closed : ∀ n, IsClosed (K n) := fun n ↦
    isClosed_le continuous_const (Metric.continuous_infDist_pt Ωᶜ)
  have hK_comp : ∀ n, IsCompact (K n) := fun n ↦
    Metric.isCompact_of_isClosed_isBounded (hK_closed n) (hΩb.subset (hK_sub n))
  have hK_ct_sub : ∀ n, cthickening (r n) (K n) ⊆ Ω := fun n x hx ↦ by_contra fun hxΩ ↦ by
    rcases (K n).eq_empty_or_nonempty with hKe | hKne
    · rw [hKe, cthickening_empty] at hx; exact hx
    · obtain ⟨y, hyK, hy_eq⟩ := (hK_comp n).exists_infDist_eq_dist hKne x
      have hdx : dist x y ≤ r n := by
        rw [← hy_eq, Metric.infDist]
        have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (Metric.mem_cthickening_iff.mp hx)
        rwa [ENNReal.toReal_ofReal (hr_pos n).le] at hle
      have hinf : 2 * r n ≤ dist y x :=
        (hyK : 2 * r n ≤ Metric.infDist y Ωᶜ).trans (Metric.infDist_le_dist_of_mem hxΩ)
      rw [dist_comm] at hinf; linarith [hr_pos n]
  have hK_exhaust : ∀ y ∈ Ω, ∀ᶠ n in atTop, y ∈ K n := fun y hy ↦ by
    have hpos : 0 < Metric.infDist y Ωᶜ :=
      (hΩ.isClosed_compl.notMem_iff_infDist_pos hΩc_ne).mp (by simpa using hy)
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (2 / Metric.infDist y Ωᶜ)
    refine eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
    have hn' : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hden : 0 < (n : ℝ) + 1 := by positivity
    change 2 * r n ≤ Metric.infDist y Ωᶜ; dsimp only [r]
    rw [show 2 * ((n : ℝ) + 1)⁻¹ = 2 / ((n : ℝ) + 1) by ring, div_le_iff₀ hden]
    exact (div_le_iff₀ hpos).mp (hN₀.trans (by linarith)) |>.trans_eq (mul_comm _ _)
  let ρ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) :=
    fun n ↦ ⟨r n / 2, r n, half_pos (hr_pos n), half_lt_self (hr_pos n)⟩
  let φ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun n ↦ (ρ n).normed volume
  let hSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun n x ↦ ∫ y in K n, φ n (x - y) ∂τ
  have hτK_lt : ∀ n, τ (K n) < ⊤ := fun n ↦ (measure_mono (hK_sub n)).trans_lt hτ
  have hcd : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (hSeq n) := fun n ↦
    ((ρ n).contDiff_normed.comp (contDiff_fst.sub contDiff_snd)).parametric_integral
      (hK_comp n) subset_rfl (hτK_lt n).ne
  have hφ_zero : ∀ n (z : EuclideanSpace ℝ (Fin N)), r n ≤ ‖z‖ → φ n z = 0 := fun n z hz ↦ by
    dsimp only [φ]
    rw [ContDiffBump.normed_def,
      (ρ n).zero_of_le_dist (by simpa only [dist_zero_right] using hz), zero_div]
  have hsupp : ∀ n, Function.support (hSeq n) ⊆ cthickening (r n) (K n) := fun n x hx ↦ by
    by_contra hnot
    refine hx (setIntegral_eq_zero_of_forall_eq_zero fun y hyK ↦ ?_)
    have hlt : ENNReal.ofReal (r n) < Metric.infEDist x (K n) :=
      not_le.mp fun hle ↦ hnot (Metric.mem_cthickening_iff.mpr hle)
    have hed : ENNReal.ofReal (r n) < ENNReal.ofReal (dist x y) := by
      rw [← edist_dist]; exact hlt.trans_le (Metric.infEDist_le_edist_of_mem hyK)
    have hd_pos : 0 < dist x y := lt_of_le_of_ne dist_nonneg fun h ↦ by
      rw [← h, ENNReal.ofReal_zero] at hed; exact not_lt_zero hed
    exact hφ_zero n (x - y)
      (by rw [← dist_eq_norm]; exact ((ENNReal.ofReal_lt_ofReal_iff hd_pos).mp hed).le)
  have hts : ∀ n, tsupport (hSeq n) ⊆ Ω := fun n ↦
    (isClosed_cthickening.closure_subset_iff.mpr (hsupp n)).trans (hK_ct_sub n)
  have hcs : ∀ n, HasCompactSupport (hSeq n) := fun n ↦
    ((hK_comp n).cthickening).of_isClosed_subset isClosed_closure
      (isClosed_cthickening.closure_subset_iff.mpr (hsupp n))
  have hnn : ∀ n x, 0 ≤ hSeq n x := fun n x ↦
    integral_nonneg fun y ↦ (ρ n).nonneg_normed (x - y)
  have hint : ∀ n, IntegrableOn (hSeq n) Ω volume := fun n ↦
    ((hcd n).continuous.integrable_of_hasCompactSupport (hcs n)).integrableOn
  have hfubini : ∀ (n : ℕ) (ψ : EuclideanSpace ℝ (Fin N) → ℝ), Continuous ψ →
      ∀ B : ℝ, 0 ≤ B → (∀ x, |ψ x| ≤ B) →
      ∫ x in Ω, hSeq n x * ψ x ∂volume =
        ∫ y in K n, (∫ z, φ n z * ψ (z + y) ∂volume) ∂τ := fun n ψ hψ B _ hψ_b ↦ by
    have : IsFiniteMeasure (τ.restrict (K n)) :=
      ⟨by simpa [Measure.restrict_apply_univ] using hτK_lt n⟩
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
        φ n (p.1 - p.2) * ψ p.1) :=
      (((ρ n).contDiff_normed (n := (0 : ℕ∞))).continuous.comp
        (continuous_fst.sub continuous_snd)).mul (hψ.comp continuous_fst)
    have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
        φ n (p.1 - p.2) * ψ p.1) (volume.prod (τ.restrict (K n))) := by
      refine (integrable_prod_iff' hcont.aestronglyMeasurable).mpr ⟨Eventually.of_forall fun y ↦ ?_,
        ?_⟩
      · refine (((ρ n).integrable_normed.comp_sub_right y).const_mul B).mono'
          (hcont.comp (continuous_id.prodMk continuous_const) |>.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            dsimp only
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((ρ n).nonneg_normed _), mul_comm B]
            exact mul_le_mul_of_nonneg_left (hψ_b x) ((ρ n).nonneg_normed _))
      · refine (integrable_const B).mono'
          hcont.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
          (Eventually.of_forall fun y ↦ ?_)
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        calc ∫ x, ‖φ n (x - y) * ψ x‖ ∂volume ≤ ∫ x, φ n (x - y) * B ∂volume :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
                (((ρ n).integrable_normed.comp_sub_right y).mul_const B)
                (Eventually.of_forall fun x ↦ by
                  dsimp only
                  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((ρ n).nonneg_normed _)]
                  exact mul_le_mul_of_nonneg_left (hψ_b x) ((ρ n).nonneg_normed _))
          _ = B := by
              rw [integral_mul_const, integral_sub_right_eq_self (φ n) y,
                (ρ n).integral_normed, one_mul]
    have hsupp_mul : Function.support (fun x ↦ hSeq n x * ψ x) ⊆ Ω :=
      (Function.support_mul_subset_left _ _).trans ((hsupp n).trans (hK_ct_sub n))
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      Function.notMem_support.mp fun hm ↦ hx (hsupp_mul hm)]
    have hpull : (fun x ↦ hSeq n x * ψ x) = fun x ↦ ∫ y in K n, φ n (x - y) * ψ x ∂τ :=
      funext fun x ↦ (integral_mul_const (ψ x) (fun y ↦ φ n (x - y))).symm
    rw [hpull, integral_integral_swap hprod_int]
    refine setIntegral_congr_fun (hK_closed n).measurableSet fun y _ ↦ ?_
    rw [← integral_sub_right_eq_self (fun z ↦ φ n z * ψ (z + y)) y]
    congr 1; ext x; rw [sub_add_cancel]
  have hmass : ∀ n, ∫ x in Ω, hSeq n x ∂volume ≤ (τ Ω).toReal := fun n ↦ by
    have h1 := hfubini n (fun _ ↦ (1 : ℝ)) continuous_const 1 zero_le_one (fun _ ↦ by norm_num)
    have hφ1 : ∫ z, φ n z ∂volume = 1 := (ρ n).integral_normed
    simp only [mul_one, hφ1, setIntegral_const, smul_eq_mul, Measure.real] at h1
    rw [h1]; exact ENNReal.toReal_mono hτ.ne (measure_mono (hK_sub n))
  have hnarrow : TendstoNarrowOn Ω atTop
      (fun n ↦ (volume.withDensity (fun x ↦ ENNReal.ofReal (hSeq n x))).restrict Ω) τ := by
    refine tendstoNarrowOn_iff.mpr fun ψ hψ ⟨B0, hψ_b0⟩ ↦ ?_
    set B := max B0 0
    have hB : 0 ≤ B := le_max_right _ _
    have hψ_b : ∀ x, |ψ x| ≤ B := fun x ↦ (hψ_b0 x).trans (le_max_left _ _)
    let Ψ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ :=
      fun n ↦ (K n).indicator fun y ↦ ∫ z, φ n z * ψ (z + y) ∂volume
    have hrew : ∀ n, ∫ x in Ω, ψ x ∂((volume.withDensity
        (fun x ↦ ENNReal.ofReal (hSeq n x))).restrict Ω) = ∫ y in Ω, Ψ n y ∂τ := fun n ↦ by
      rw [Measure.restrict_restrict hΩ.measurableSet, inter_self,
        restrict_withDensity hΩ.measurableSet,
        integral_withDensity_ofReal_eq (hnn n) (hint n).aestronglyMeasurable.aemeasurable,
        hfubini n ψ hψ B hB hψ_b, ← Measure.restrict_restrict_of_subset (hK_sub n),
        ← integral_indicator (hK_closed n).measurableSet]
    simp_rw [hrew]
    have : IsFiniteMeasure (τ.restrict Ω) := ⟨by simpa [Measure.restrict_apply_univ] using hτ⟩
    have hΨ_m : ∀ n, AEStronglyMeasurable (Ψ n) (τ.restrict Ω) := fun n ↦ by
      have hcont : Continuous (fun y ↦ ∫ z, φ n z * ψ (z + y) ∂volume) :=
        continuous_of_dominated
          (fun _ ↦ (((ρ n).contDiff_normed (n := (0 : ℕ∞))).continuous.mul
            (hψ.comp (continuous_id.add continuous_const))).aestronglyMeasurable)
          (fun _ ↦ Eventually.of_forall fun z ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((ρ n).nonneg_normed z)]
            exact mul_le_mul_of_nonneg_left (hψ_b _) ((ρ n).nonneg_normed z))
          ((ρ n).integrable_normed.mul_const B)
          (Eventually.of_forall fun z ↦
            continuous_const.mul (hψ.comp (continuous_const.add continuous_id)))
      exact (hcont.measurable.indicator (hK_closed n).measurableSet).aestronglyMeasurable
    refine tendsto_integral_of_dominated_convergence (F := Ψ) (f := ψ) (fun _ ↦ B) hΨ_m
      (integrable_const B) (fun n ↦ Eventually.of_forall fun y ↦ ?_) ?_
    · dsimp only [Ψ]
      by_cases hy : y ∈ K n
      · rw [indicator_of_mem hy]
        calc ‖∫ z, φ n z * ψ (z + y) ∂volume‖
            ≤ ∫ z, ‖φ n z * ψ (z + y)‖ ∂volume := norm_integral_le_integral_norm _
          _ ≤ ∫ z, φ n z * B ∂volume :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
                ((ρ n).integrable_normed.mul_const B) (Eventually.of_forall fun z ↦ by
                  dsimp only
                  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((ρ n).nonneg_normed z)]
                  exact mul_le_mul_of_nonneg_left (hψ_b _) ((ρ n).nonneg_normed z))
          _ = B := by rw [integral_mul_const, (ρ n).integral_normed, one_mul]
      · rw [indicator_of_notMem hy, norm_zero]; exact hB
    · filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hyΩ
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨δ, hδ, hδ_cont⟩ :=
        Metric.continuousAt_iff.mp (hψ.continuousAt (x := y)) (ε / 2) (half_pos hε)
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hK_exhaust y hyΩ)
      obtain ⟨N₂, hN₂⟩ := exists_nat_ge (1 / δ)
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have hr_lt : r n < δ := by
        have hge : 1 / δ ≤ (n : ℝ) := hN₂.trans (by exact_mod_cast (le_max_right N₁ N₂).trans hn)
        have hden : 0 < (n : ℝ) + 1 := by positivity
        dsimp only [r]; rw [inv_eq_one_div, div_lt_iff₀ hden]
        have h1 : 1 ≤ δ * (n : ℝ) := (div_le_iff₀ hδ).mp hge |>.trans_eq (mul_comm _ _)
        nlinarith
      dsimp only [Ψ]; rw [indicator_of_mem (hN₁ n ((le_max_left N₁ N₂).trans hn)), Real.dist_eq]
      have hsub : (∫ z, φ n z * ψ (z + y) ∂volume) - ψ y =
          ∫ z, φ n z * (ψ (z + y) - ψ y) ∂volume := by
        have hint1 : Integrable (fun z ↦ φ n z * ψ (z + y)) volume :=
          ((ρ n).integrable_normed.mul_const B).mono'
            ((((ρ n).contDiff_normed (n := (0 : ℕ∞))).continuous.mul
              (hψ.comp (continuous_id.add continuous_const))).aestronglyMeasurable)
            (Eventually.of_forall fun z ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((ρ n).nonneg_normed z)]
              exact mul_le_mul_of_nonneg_left (hψ_b _) ((ρ n).nonneg_normed z))
        have hψy_eq : ψ y = ∫ z, φ n z * ψ y ∂volume := by
          rw [integral_mul_const, (ρ n).integral_normed, one_mul]
        conv_lhs => rw [hψy_eq]
        rw [← integral_sub hint1 ((ρ n).integrable_normed.mul_const (ψ y))]
        exact integral_congr_ae (Eventually.of_forall fun z ↦ by dsimp only [φ]; ring)
      rw [hsub, ← Real.norm_eq_abs]
      have hle : ∀ z, ‖φ n z * (ψ (z + y) - ψ y)‖ ≤ φ n z * (ε / 2) := fun z ↦ by
        by_cases hz : ‖z‖ < r n
        · have hdz : dist (z + y) y < δ := by
            simpa only [dist_eq_norm, add_sub_cancel_right] using hz.trans hr_lt
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((ρ n).nonneg_normed z)]
          exact mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using (hδ_cont hdz).le)
            ((ρ n).nonneg_normed z)
        · rw [hφ_zero n z (not_lt.mp hz), zero_mul, norm_zero, zero_mul]
      calc ‖∫ z, φ n z * (ψ (z + y) - ψ y) ∂volume‖
          ≤ ∫ z, ‖φ n z * (ψ (z + y) - ψ y)‖ ∂volume := norm_integral_le_integral_norm _
        _ ≤ ∫ z, φ n z * (ε / 2) ∂volume :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              ((ρ n).integrable_normed.mul_const (ε / 2)) (Eventually.of_forall hle)
        _ = ε / 2 := by rw [integral_mul_const, (ρ n).integral_normed, one_mul]
        _ < ε := half_lt_self hε
  exact ⟨hSeq, hcd, hcs, hts, hnn, hint, hmass, hnarrow⟩

end ShortfallAndMollification

end TauCeti.PDE
