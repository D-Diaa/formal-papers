/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.SobolevSubsequence

import PaperLib.MeasureTheory.Function.VitaliConvergence

/-!
# Boccardo–Murat Almost-Everywhere Gradient Convergence and Flux Stability

This module proves Boccardo–Murat almost-everywhere gradient convergence, truncation compactness,
and strong $L^r$ / weak $L^{p'}$ flux stability for sequences of signed renormalized $p$-Laplace
solutions with uniformly bounded data on a bounded open set $\Omega \subseteq \mathbb{R}^N$,
building on `PaperLib.Analysis.NonlinearPotentialPDE.SobolevSubsequence`.

## Main declarations

* `TauCeti.PDE.GradConvLimit`: bundled limit structure carrying an extracted strictly increasing
  subsequence `φ`, an almost-everywhere finite Borel limit `uLim`, its generalized gradient
  `gradULim`, truncation representatives `(tLim k, gradTruncLim k)` for `k > 0`, weak `L^p`
  truncation-gradient convergence, weak `L^{p'}` truncation-flux convergence, and Vitali strong
  `L^r` (`1 ≤ r < N / (N - 1)`) full-flux convergence.
* `TauCeti.PDE.exists_gradConvLimit`: constructs a `GradConvLimit` via truncation compactness,
  the Boccardo–Murat test function `T_η(T_k(u_n) - tLim k)` at truncation height `k + 1`,
  Cantor diagonalization across integer heights, and Vitali convergence from uniform
  Boccardo–Gallouët bounds.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

open PaperLib.Analysis.NonlinearPotentialPDE PaperLib.MeasureTheory

/-! ### Boccardo–Murat Gradient Convergence and Flux Stability -/

section GradientConvergence

variable {N : ℕ}

/-- Bundled compactness and Boccardo–Murat gradient-convergence limit data for a sequence of
signed renormalized $p$-Laplace solutions, packaging almost-everywhere solution and gradient
limits, consistent truncation representatives, weak `L^p` truncation-gradient and weak `L^{p'}`
truncation-flux convergence, and Vitali strong `L^r` (`1 ≤ r < N / (N - 1)`) full-flux
convergence. -/
structure GradConvLimit (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N)))
    (fSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal)
    (huSeq : ∀ n, IsSignedRenormalizedPLaplaceSol p Ω (μ₀PosSeq n) (μ₀NegSeq n)
      (μsPosSeq n) (μsNegSeq n) (fSeq n) (gSeq n) (uSeq n))
    (M_data : ℝ) where
  /-- Extracted strictly increasing subsequence index map. -/
  φ : ℕ → ℕ
  /-- Strict monotonicity of `φ`. -/
  strictMono_φ : StrictMono φ
  /-- Candidate Borel-measurable `EReal`-valued limit `uLim`. -/
  uLim : EuclideanSpace ℝ (Fin N) → EReal
  /-- Generalized gradient `gradULim` of `uLim`. -/
  gradULim : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)
  /-- Quasi-continuous `W_0^{1,p}` representatives `tLim k` of `T_k(uLim)` for `k > 0`. -/
  tLim : ℝ → EuclideanSpace ℝ (Fin N) → ℝ
  /-- Weak Dirichlet gradients `gradTruncLim k` of `tLim k` for `k > 0`. -/
  gradTruncLim : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)
  /-- Borel measurability of `uLim`. -/
  meas_uLim : Measurable uLim
  /-- Zero boundary extension `uLim = 0` outside `Ω`. -/
  zero_compl_uLim : ∀ x ∈ Ωᶜ, uLim x = 0
  /-- Almost-everywhere finiteness of `uLim` on `Ω`. -/
  ae_finite_uLim : ∀ᵐ x ∂(volume.restrict Ω), uLim x ≠ ⊥ ∧ uLim x ≠ ⊤
  /-- Almost-everywhere convergence `uSeq (φ n) → uLim` on `Ω`. -/
  ae_tendsto_uLim : ∀ᵐ x ∂(volume.restrict Ω),
    Tendsto (fun n ↦ uSeq (φ n) x) atTop (𝓝 (uLim x))
  /-- Measurability of `gradULim`. -/
  aestronglyMeasurable_gradULim : AEStronglyMeasurable gradULim (volume.restrict Ω)
  /-- Almost-everywhere convergence `renormGradU (huSeq (φ n)) → gradULim` on `Ω`. -/
  ae_tendsto_gradULim : ∀ᵐ x ∂(volume.restrict Ω),
    Tendsto (fun n ↦ renormGradU (huSeq (φ n)) x) atTop (𝓝 (gradULim x))
  /-- Measurability of `tLim k`. -/
  meas_tLim : ∀ k : ℝ, 0 < k → Measurable (tLim k)
  /-- Pointwise bound `|tLim k x| ≤ k` everywhere. -/
  abs_tLim_le : ∀ {k : ℝ}, 0 < k → ∀ x, |tLim k x| ≤ k
  /-- `HasWeakDirichletGrad` for `(tLim k, gradTruncLim k)`. -/
  hasWeakDirichletGrad_tLim : ∀ k : ℝ, 0 < k →
    HasWeakDirichletGrad p Ω (tLim k) (gradTruncLim k)
  /-- `tLim k` agrees `volume`-a.e. on `Ω` with `T_k(uLim)`. -/
  tLim_ae : ∀ k : ℝ, 0 < k →
    tLim k =ᵐ[volume.restrict Ω] fun x ↦ symmTruncEReal k (uLim x)
  /-- Consistency `gradTruncLim k = 1_{-k ≤ uLim ≤ k} gradULim` a.e. on `Ω`. -/
  gradTruncLim_ae : ∀ k : ℝ, 0 < k →
    gradTruncLim k =ᵐ[volume.restrict Ω]
      fun x ↦ if ((-k : ℝ) : EReal) ≤ uLim x ∧ uLim x ≤ (k : EReal) then gradULim x else 0
  /-- Strict consistency `gradTruncLim k = 1_{-k < uLim < k} gradULim` a.e. on `Ω`. -/
  gradTruncLim_ae_strict : ∀ k : ℝ, 0 < k →
    gradTruncLim k =ᵐ[volume.restrict Ω]
      fun x ↦ if ((-k : ℝ) : EReal) < uLim x ∧ uLim x < (k : EReal) then gradULim x else 0
  /-- Linear energy bound `∫_Ω ‖gradTruncLim k‖^p ≤ k * (3 * M_data)`. -/
  energy_tLim_le : ∀ k : ℝ, 0 < k →
    ∫ x in Ω, ‖gradTruncLim k x‖ ^ p ∂volume ≤ k * (3 * M_data)
  /-- Strong `L^p(Ω)` convergence of truncations `T_k(uSeq (φ n)) → tLim k`. -/
  tendsto_trunc_Lp : ∀ k : ℝ, 0 < k →
    Tendsto (fun n ↦ eLpNorm (fun x ↦ symmTruncEReal k (uSeq (φ n) x) - tLim k x)
      (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0)
  /-- Almost-everywhere convergence `∇T_k(uSeq (φ n)) → gradTruncLim k`. -/
  ae_tendsto_gradTrunc : ∀ k : ℝ, 0 < k →
    ∀ᵐ x ∂(volume.restrict Ω),
      Tendsto (fun n ↦ renormGradTrunc (huSeq (φ n)) k x) atTop (𝓝 (gradTruncLim k x))
  /-- Weak `L^p` gradient convergence `∇T_k(uSeq (φ n)) ⇀ gradTruncLim k`. -/
  tendsto_weak_gradTrunc : ∀ k : ℝ, 0 < k →
    ∀ {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)},
      MemLp F (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) →
      Tendsto (fun n ↦ ∫ x in Ω, ⟪F x, renormGradTrunc (huSeq (φ n)) k x⟫_ℝ ∂volume) atTop
        (𝓝 (∫ x in Ω, ⟪F x, gradTruncLim k x⟫_ℝ ∂volume))
  /-- Weak `L^{p'}` flux convergence `J_p(∇T_k(uSeq (φ n))) ⇀ J_p(gradTruncLim k)`. -/
  tendsto_weak_fluxTrunc : ∀ k : ℝ, 0 < k →
    ∀ {Φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)},
      MemLp Φ (ENNReal.ofReal p) (volume.restrict Ω) →
      Tendsto (fun n ↦
          ∫ x in Ω, ⟪pLaplaceVec p (renormGradTrunc (huSeq (φ n)) k x), Φ x⟫_ℝ ∂volume)
        atTop (𝓝 (∫ x in Ω, ⟪pLaplaceVec p (gradTruncLim k x), Φ x⟫_ℝ ∂volume))
  /-- Boccardo–Gallouët `L^r` regularity `J_p(gradULim) ∈ L^r(Ω)` for `1 ≤ r < N/(N-1)`. -/
  memLp_fluxLim : ∀ {r : ℝ}, 1 ≤ r → r < (N : ℝ) / ((N : ℝ) - 1) →
    MemLp (fun x ↦ pLaplaceVec p (gradULim x)) (ENNReal.ofReal r) (volume.restrict Ω)
  /-- Strong `L^r(Ω)` convergence `J_p(gradU_n) → J_p(gradULim)` for `1 ≤ r < N / (N - 1)`. -/
  tendsto_flux_Lr : ∀ {r : ℝ}, 1 ≤ r → r < (N : ℝ) / ((N : ℝ) - 1) →
    Tendsto (fun n ↦ eLpNorm
      (fun x ↦ pLaplaceVec p (renormGradU (huSeq (φ n)) x) - pLaplaceVec p (gradULim x))
      (ENNReal.ofReal r) (volume.restrict Ω)) atTop (𝓝 0)

private lemma conj_conj_eq {p : ℝ} (hp1 : 1 < p) : (p / (p - 1)) / (p / (p - 1) - 1) = p := by
  have hp1_ne : p - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne'
  field_simp; ring

/-- Core Boccardo–Murat monotone-error estimate: for fixed `k > 0`, the square-root monotone
error `∫_Ω √⟪J_p(∇T_k(u_n)) - J_p(gK), ∇T_k(u_n) - gK⟫` converges to `0`. -/
private theorem tendsto_integral_sqrt_monotone_error {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {fSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    (huSeq : ∀ n, IsSignedRenormalizedPLaplaceSol p Ω (μ₀PosSeq n) (μ₀NegSeq n)
      (μsPosSeq n) (μsNegSeq n) (fSeq n) (gSeq n) (uSeq n))
    {M_data : ℝ} (hM_nn : 0 ≤ M_data)
    (hμsP : ∀ n, (μsPosSeq n Ω).toReal ≤ M_data)
    (hμsN : ∀ n, (μsNegSeq n Ω).toReal ≤ M_data)
    (hTV : ∀ n {ψ : EuclideanSpace ℝ (Fin N) → ℝ} {B : ℝ},
      Measurable ψ → 0 ≤ B → (∀ x, |ψ x| ≤ B) →
      |(∫ x in Ω, ψ x ∂(μ₀PosSeq n)) - (∫ x in Ω, ψ x ∂(μ₀NegSeq n))| ≤
        B * M_data)
    {uLim : EuclideanSpace ℝ (Fin N) → EReal}
    (hae_u : ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun n ↦ uSeq n x) atTop (𝓝 (uLim x)))
    {k : ℝ} (hk : 0 < k)
    {tK : EuclideanSpace ℝ (Fin N) → ℝ}
    {gK : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (htK_m : Measurable tK) (htK_hw : HasWeakDirichletGrad p Ω tK gK)
    (htK_ae : tK =ᵐ[volume.restrict Ω] fun x ↦ symmTruncEReal k (uLim x))
    (hgK_en : ∫ x in Ω, ‖gK x‖ ^ p ∂volume ≤ k * (3 * M_data))
    (hweak_gK : ∀ {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)},
      MemLp F (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) →
      Tendsto (fun n ↦ ∫ x in Ω, ⟪F x, renormGradTrunc (huSeq n) k x⟫_ℝ ∂volume) atTop
        (𝓝 (∫ x in Ω, ⟪F x, gK x⟫_ℝ ∂volume))) :
    Tendsto (fun n ↦ ∫ x in Ω,
      Real.sqrt ⟪pLaplaceVec p (renormGradTrunc (huSeq n) k x) - pLaplaceVec p (gK x),
        renormGradTrunc (huSeq n) k x - gK x⟫_ℝ ∂volume) atTop (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq1 : 1 < p / (p - 1) := (one_lt_div (sub_pos.mpr hp1)).mpr (by linarith)
  have hq0 : 0 < p / (p - 1) := zero_lt_one.trans hq1
  have hq_conj : (p / (p - 1)) / (p / (p - 1) - 1) = p := conj_conj_eq hp1
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hΩb.measure_lt_top⟩
  have hEn : ∀ (n : ℕ) {m : ℝ}, 0 < m →
      ∫ x in Ω, ‖renormGradTrunc (huSeq n) m x‖ ^ p ∂volume ≤ m * (3 * M_data) :=
    fun n {m} hm ↦
      (integral_norm_gradTrunc_rpow_le (huSeq n) hp1 hΩ hΩb (hTV n) hm).trans
        (mul_le_mul_of_nonneg_left (by linarith [hμsP n, hμsN n]) hm.le)
  have hgn_lp : ∀ n,
      MemLp (renormGradTrunc (huSeq n) k) (ENNReal.ofReal p) (volume.restrict Ω) :=
    fun n ↦ (hasWeakDirichletGrad_iff.mp (hasWeakDirichletGrad_renormGradTrunc (huSeq n) hk)).2.2.1
  have hgK_lp : MemLp gK (ENNReal.ofReal p) (volume.restrict Ω) :=
    (hasWeakDirichletGrad_iff.mp htK_hw).2.2.1
  have hsub_g : ∀ n, MemLp (fun x ↦ renormGradTrunc (huSeq n) k x - gK x)
      (ENNReal.ofReal p) (volume.restrict Ω) := fun n ↦ (hgn_lp n).sub hgK_lp
  have hJgn_lp : ∀ n, MemLp (fun x ↦ pLaplaceVec p (renormGradTrunc (huSeq n) k x))
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) :=
    fun n ↦ memLp_pLaplaceVec_of_memLp hp1 (hgn_lp n)
  have hJgK_lp : MemLp (fun x ↦ pLaplaceVec p (gK x))
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) :=
    memLp_pLaplaceVec_of_memLp hp1 hgK_lp
  have hsub_Jg : ∀ n, MemLp
      (fun x ↦ pLaplaceVec p (renormGradTrunc (huSeq n) k x) - pLaplaceVec p (gK x))
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) := fun n ↦ (hJgn_lp n).sub hJgK_lp
  let e : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun n x ↦
    ⟪pLaplaceVec p (renormGradTrunc (huSeq n) k x) - pLaplaceVec p (gK x),
      renormGradTrunc (huSeq n) k x - gK x⟫_ℝ
  have he_nn : ∀ n x, 0 ≤ e n x := fun n x ↦ inner_pLaplaceVec_sub_nonneg hp1 _ _
  have he_int : ∀ n, Integrable (e n) (volume.restrict Ω) := fun n ↦
    integrable_inner_of_memLp hq1 (hsub_Jg n) (hq_conj.symm ▸ hsub_g n)
  have hnorm_lp_le : ∀ {v : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {M : ℝ},
      0 ≤ M → MemLp v (ENNReal.ofReal p) (volume.restrict Ω) →
      ∫ x in Ω, ‖v x‖ ^ p ∂volume ≤ M →
      (eLpNorm v (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤ M ^ (1 / p) :=
    fun {v M} hM hv hle ↦ by
      have heq := eLpNorm_toReal_rpow_eq_integral hp0 hv
      have hpow := Real.rpow_le_rpow (by positivity) (heq ▸ hle) (by positivity : 0 ≤ 1 / p)
      rwa [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp0.ne',
        Real.rpow_one] at hpow
  have hJ_lp_le : ∀ {v : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {M : ℝ},
      0 ≤ M → MemLp v (ENNReal.ofReal p) (volume.restrict Ω) →
      ∫ x in Ω, ‖v x‖ ^ p ∂volume ≤ M →
      (eLpNorm (fun x ↦ pLaplaceVec p (v x)) (ENNReal.ofReal (p / (p - 1)))
        (volume.restrict Ω)).toReal ≤ M ^ ((p - 1) / p) := fun {v M} hM hv hle ↦ by
    have hJv := memLp_pLaplaceVec_of_memLp hp1 hv
    have heq := eLpNorm_toReal_rpow_eq_integral hq0 hJv
    have hint : ∫ x in Ω, ‖pLaplaceVec p (v x)‖ ^ (p / (p - 1)) ∂volume =
        ∫ x in Ω, ‖v x‖ ^ p ∂volume :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only
        rw [norm_pLaplaceVec hp1, ← Real.rpow_mul (norm_nonneg _),
          mul_div_cancel₀ _ (sub_ne_zero.mpr hp1.ne')])
    rw [hint] at heq
    have hpow := Real.rpow_le_rpow (by positivity) (heq ▸ hle) (by positivity : 0 ≤ (p - 1) / p)
    rwa [← Real.rpow_mul ENNReal.toReal_nonneg,
      div_mul_div_cancel₀ (sub_ne_zero.mpr hp1.ne'), div_self hp0.ne',
      Real.rpow_one] at hpow
  set M_k := k * (3 * M_data)
  have hMk_nn : 0 ≤ M_k := by positivity
  set C_e := 4 * M_k + 1
  have hCe_pos : 0 < C_e := by positivity
  have he_int_le : ∀ n, ∫ x in Ω, e n x ∂volume ≤ C_e := fun n ↦ by
    have h1 :
        (eLpNorm (fun x ↦ pLaplaceVec p (renormGradTrunc (huSeq n) k x) - pLaplaceVec p (gK x))
          (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)).toReal ≤
        2 * M_k ^ ((p - 1) / p) := by
      have hadd := eLpNorm_add_le (f := fun x ↦ pLaplaceVec p (renormGradTrunc (huSeq n) k x))
        (g := -(fun x ↦ pLaplaceVec p (gK x))) (p := ENNReal.ofReal (p / (p - 1)))
        (μ := volume.restrict Ω) (ENNReal.one_le_ofReal.mpr hq1.le)
      have heqf : ((fun x ↦ pLaplaceVec p (renormGradTrunc (huSeq n) k x)) +
          -(fun x ↦ pLaplaceVec p (gK x))) =
          fun x ↦ pLaplaceVec p (renormGradTrunc (huSeq n) k x) - pLaplaceVec p (gK x) :=
        funext fun x ↦ (sub_eq_add_neg _ _).symm
      rw [heqf, eLpNorm_neg] at hadd
      have htr := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨(hJgn_lp n).eLpNorm_lt_top.ne, hJgK_lp.eLpNorm_lt_top.ne⟩) hadd
      rw [ENNReal.toReal_add (hJgn_lp n).eLpNorm_lt_top.ne hJgK_lp.eLpNorm_lt_top.ne] at htr
      linarith [hJ_lp_le hMk_nn (hgn_lp n) (hEn n hk), hJ_lp_le hMk_nn hgK_lp hgK_en]
    have h2 : (eLpNorm (fun x ↦ renormGradTrunc (huSeq n) k x - gK x) (ENNReal.ofReal p)
        (volume.restrict Ω)).toReal ≤ 2 * M_k ^ (1 / p) := by
      have hadd := eLpNorm_add_le (f := renormGradTrunc (huSeq n) k) (g := -gK)
        (p := ENNReal.ofReal p) (μ := volume.restrict Ω) (ENNReal.one_le_ofReal.mpr hp1.le)
      have heqf : (renormGradTrunc (huSeq n) k + -gK) =
          fun x ↦ renormGradTrunc (huSeq n) k x - gK x :=
        funext fun x ↦ (sub_eq_add_neg _ _).symm
      rw [heqf, eLpNorm_neg] at hadd
      have htr := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨(hgn_lp n).eLpNorm_lt_top.ne, hgK_lp.eLpNorm_lt_top.ne⟩) hadd
      rw [ENNReal.toReal_add (hgn_lp n).eLpNorm_lt_top.ne hgK_lp.eLpNorm_lt_top.ne] at htr
      linarith [hnorm_lp_le hMk_nn (hgn_lp n) (hEn n hk), hnorm_lp_le hMk_nn hgK_lp hgK_en]
    have hcs_e := abs_integral_inner_le_eLpNorm_mul hq1 (hsub_Jg n)
      (by rw [hq_conj]; exact hsub_g n)
    rw [hq_conj] at hcs_e
    calc ∫ x in Ω, e n x ∂volume
        ≤ |∫ x in Ω, e n x ∂volume| := le_abs_self _
      _ ≤ (eLpNorm (fun x ↦ pLaplaceVec p (renormGradTrunc (huSeq n) k x) - pLaplaceVec p (gK x))
            (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)).toReal *
          (eLpNorm (fun x ↦ renormGradTrunc (huSeq n) k x - gK x) (ENNReal.ofReal p)
            (volume.restrict Ω)).toReal := hcs_e
      _ ≤ (2 * M_k ^ ((p - 1) / p)) * (2 * M_k ^ (1 / p)) :=
          mul_le_mul h1 h2 ENNReal.toReal_nonneg (by positivity)
      _ = 4 * (M_k ^ ((p - 1) / p) * M_k ^ (1 / p)) := by ring
      _ ≤ C_e := by
          rcases hMk_nn.eq_or_lt with h0 | hpos
          · rw [← h0, Real.zero_rpow (by positivity), zero_mul]; linarith
          · rw [← Real.rpow_add hpos, show (p - 1) / p + 1 / p = 1 by field_simp; ring,
              Real.rpow_one]; linarith
  have hsqrt_le : ∀ {S : Set (EuclideanSpace ℝ (Fin N))} (hSm : MeasurableSet S)
      (hSΩ : S ⊆ Ω) (n : ℕ),
      ∫ x in S, Real.sqrt (e n x) ∂volume ≤
        Real.sqrt (∫ x in S, e n x ∂volume) * Real.sqrt (volume S).toReal :=
    fun {S} _ hSΩ n ↦ by
      have he_S : Integrable (e n) (volume.restrict S) :=
        (he_int n).mono_measure (Measure.restrict_mono hSΩ le_rfl)
      have hsq_asm : AEStronglyMeasurable (fun x ↦ Real.sqrt (e n x)) (volume.restrict S) :=
        Real.continuous_sqrt.comp_aestronglyMeasurable he_S.aestronglyMeasurable
      have hsq_lp : MemLp (fun x ↦ Real.sqrt (e n x)) (ENNReal.ofReal 2) (volume.restrict S) := by
        rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal
          (ENNReal.ofReal_pos.mpr zero_lt_two).ne' ENNReal.ofReal_ne_top hsq_asm,
          ENNReal.toReal_ofReal zero_le_two]
        refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
        have hlin_eq : ∫⁻ x in S, ‖Real.sqrt (e n x)‖ₑ ^ (2 : ℝ) ∂volume =
            ∫⁻ x in S, ‖e n x‖ₑ ∂volume := by
          refine lintegral_congr fun x ↦ ?_
          rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.norm_of_nonneg (he_nn n x),
            ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) zero_le_two,
            Real.rpow_two, Real.sq_sqrt (he_nn n x)]
        rw [hlin_eq]
        exact he_S.2.ne
      have h1_lp : MemLp (fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℝ)) (ENNReal.ofReal 2)
          (volume.restrict S) := by
        have : IsFiniteMeasure (volume.restrict S) :=
          ⟨by simpa [Measure.restrict_apply_univ] using
            (measure_mono hSΩ).trans_lt hΩb.measure_lt_top⟩
        exact memLp_const 1
      have h2conj : (2 : ℝ) / (2 - 1) = 2 := by norm_num
      have hcs := (le_abs_self _).trans
        (abs_integral_mul_le_eLpNorm_mul one_lt_two hsq_lp (h2conj.symm ▸ h1_lp))
      rw [h2conj] at hcs
      simp only [mul_one] at hcs
      have hn1 : (eLpNorm (fun x ↦ Real.sqrt (e n x)) (ENNReal.ofReal 2)
          (volume.restrict S)).toReal = Real.sqrt (∫ x in S, e n x ∂volume) := by
        have heq := eLpNorm_toReal_rpow_eq_integral zero_lt_two hsq_lp
        have hint : ∫ x in S, ‖Real.sqrt (e n x)‖ ^ (2 : ℝ) ∂volume =
            ∫ x in S, e n x ∂volume :=
          integral_congr_ae (Eventually.of_forall fun x ↦ by
            dsimp only
            rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt (he_nn n x)])
        rw [hint, Real.rpow_two] at heq
        rw [← heq, Real.sqrt_sq ENNReal.toReal_nonneg]
      have hn2 : (eLpNorm (fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℝ)) (ENNReal.ofReal 2)
          (volume.restrict S)).toReal = Real.sqrt (volume S).toReal := by
        have heq := eLpNorm_toReal_rpow_eq_integral zero_lt_two h1_lp
        simp only [norm_one, Real.rpow_two, one_pow, setIntegral_const, smul_eq_mul, mul_one,
          Measure.real_def] at heq
        rw [← heq, Real.sqrt_sq ENNReal.toReal_nonneg]
      rwa [hn1, hn2] at hcs
  have hAn_bound : ∀ η : ℝ, 0 < η →
      ∀ᶠ n in atTop,
        ∫ x in {x | x ∈ Ω ∧ |symmTruncEReal k (uSeq n x) - tK x| ≤ η}, e n x ∂volume ≤
          (5 * M_data + 1) * η := fun η hη ↦ by
    let diff : ℕ → EuclideanSpace ℝ (Fin N) → ℝ :=
      fun n x ↦ symmTruncEReal k (uSeq n x) - tK x
    let An : ℕ → Set (EuclideanSpace ℝ (Fin N)) :=
      fun n ↦ {x | x ∈ Ω ∧ |diff n x| ≤ η}
    have hAn_m : ∀ n, MeasurableSet (An n) := fun n ↦
      hΩ.measurableSet.inter (measurableSet_le
        (continuous_abs.measurable.comp
          (((continuous_symmTruncEReal hk.le).measurable.comp (huSeq n).1).sub htK_m))
        measurable_const)
    let Sk : ℕ → Set (EuclideanSpace ℝ (Fin N)) :=
      fun n ↦ {x | x ∈ Ω ∧ ((-k : ℝ) : EReal) < uSeq n x ∧ uSeq n x < (k : EReal)}
    let Sk1 : ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun n ↦
      {x | x ∈ Ω ∧ ((-(k + 1) : ℝ) : EReal) < uSeq n x ∧
        uSeq n x < ((k + 1 : ℝ) : EReal)}
    have hSk_m : ∀ n, MeasurableSet (Sk n) := fun n ↦
      hΩ.measurableSet.inter ((measurableSet_lt measurable_const (huSeq n).1).inter
        (measurableSet_lt (huSeq n).1 measurable_const))
    have hSk1_m : ∀ n, MeasurableSet (Sk1 n) := fun n ↦
      hΩ.measurableSet.inter ((measurableSet_lt measurable_const (huSeq n).1).inter
        (measurableSet_lt (huSeq n).1 measurable_const))
    let Bn : ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun n ↦ Sk1 n \ Sk n
    have hBn_m : ∀ n, MeasurableSet (Bn n) := fun n ↦ (hSk1_m n).diff (hSk_m n)
    have hBn_tend :
        Tendsto (fun n ↦ ∫ x in Ω, ‖(Bn n).indicator gK x‖ ^ p ∂volume)
          atTop (𝓝 0) := by
      have hdom : Integrable (fun x ↦ ‖gK x‖ ^ p) (volume.restrict Ω) := by
        have hi := hgK_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne'
          ENNReal.ofReal_ne_top
        rwa [ENNReal.toReal_ofReal hp0.le] at hi
      have hlvP := gradient_ae_eq_zero_on_level_set_of_hasWeakDirichletGrad hp1 hΩ hΩb htK_hw k
      have hlvN := gradient_ae_eq_zero_on_level_set_of_hasWeakDirichletGrad hp1 hΩ hΩb htK_hw (-k)
      have hmeas_Bn : ∀ n, AEStronglyMeasurable (fun x ↦ ‖(Bn n).indicator gK x‖ ^ p)
          (volume.restrict Ω) := fun n ↦
        ((hgK_lp.aestronglyMeasurable.indicator (hBn_m n)).norm.aemeasurable.pow_const
          p).aestronglyMeasurable
      simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
        (f := fun _ ↦ (0 : ℝ)) (fun x ↦ ‖gK x‖ ^ p) hmeas_Bn hdom
        (fun n ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          by_cases hx : x ∈ Bn n
          · rw [indicator_of_mem hx]
          · rw [indicator_of_notMem hx, norm_zero, Real.zero_rpow hp0.ne']
            exact Real.rpow_nonneg (norm_nonneg _) _)
        (by
          filter_upwards [hae_u, htK_ae, hlvP, hlvN, ae_restrict_mem hΩ.measurableSet] with
            x hxu hxt hP hN hxΩ
          by_cases hst : ((-k : ℝ) : EReal) < uLim x ∧ uLim x < (k : EReal)
          · have hev := (hxu.eventually (Ioi_mem_nhds hst.1)).and
              (hxu.eventually (Iio_mem_nhds hst.2))
            refine tendsto_const_nhds.congr' (hev.mono fun n ⟨h1, h2⟩ ↦ ?_)
            have hnot : x ∉ Bn n := fun h ↦ h.2 ⟨hxΩ, h1, h2⟩
            dsimp only
            rw [indicator_of_notMem hnot, norm_zero, Real.zero_rpow hp0.ne']
          · have hg0 : gK x = 0 := by
              rcases le_or_gt (uLim x) ((-k : ℝ) : EReal) with hle | hgt
              · refine hN (hxt.trans ?_)
                cases hu : uLim x with
                | bot => rw [symmTruncEReal_bot]
                | top =>
                  rw [hu] at hle; exact absurd hle (not_le_of_gt (EReal.coe_lt_top (-k)))
                | coe t =>
                  rw [hu] at hle
                  have ht := EReal.coe_le_coe_iff.mp hle
                  rw [symmTruncEReal_coe, symmTrunc_def, min_eq_right (by linarith),
                    max_eq_left ht]
              · have hge : (k : EReal) ≤ uLim x := by
                  by_contra hlt; push Not at hlt; exact hst ⟨hgt, hlt⟩
                refine hP (hxt.trans ?_)
                cases hu : uLim x with
                | bot => rw [hu] at hge; exact absurd hge (not_le_of_gt (EReal.bot_lt_coe k))
                | top => rw [symmTruncEReal_top]
                | coe t =>
                  rw [hu] at hge
                  have ht := EReal.coe_le_coe_iff.mp hge
                  rw [symmTruncEReal_coe, symmTrunc_def, min_eq_left ht,
                    max_eq_right (by linarith)]
            refine tendsto_const_nhds.congr fun n ↦ ?_
            by_cases hx : x ∈ Bn n <;>
              simp [hx, hg0, Real.zero_rpow hp0.ne'])
    have hAc_tend : Tendsto (fun n ↦ ∫ x in Ω,
        ‖(Ω \ An n).indicator (fun y ↦ pLaplaceVec p (gK y)) x‖ ^ (p / (p - 1)) ∂volume)
        atTop (𝓝 0) := by
      have hdom : Integrable (fun x ↦ ‖pLaplaceVec p (gK x)‖ ^ (p / (p - 1)))
          (volume.restrict Ω) := by
        have hi := hJgK_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq0).ne'
          ENNReal.ofReal_ne_top
        rwa [ENNReal.toReal_ofReal hq0.le] at hi
      have hmeas_Ac : ∀ n, AEStronglyMeasurable
          (fun x ↦ ‖(Ω \ An n).indicator (fun y ↦ pLaplaceVec p (gK y)) x‖ ^ (p / (p - 1)))
          (volume.restrict Ω) := fun n ↦
        ((hJgK_lp.aestronglyMeasurable.indicator
          (hΩ.measurableSet.diff (hAn_m n))).norm.aemeasurable.pow_const
          (p / (p - 1))).aestronglyMeasurable
      simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
        (f := fun _ ↦ (0 : ℝ))
        (fun x ↦ ‖pLaplaceVec p (gK x)‖ ^ (p / (p - 1))) hmeas_Ac hdom
        (fun n ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          by_cases hx : x ∈ Ω \ An n
          · rw [indicator_of_mem hx]
          · rw [indicator_of_notMem hx, norm_zero, Real.zero_rpow hq0.ne']
            exact Real.rpow_nonneg (norm_nonneg _) _)
        (by
          filter_upwards [hae_u, htK_ae, ae_restrict_mem hΩ.measurableSet] with x hxu hxt hxΩ
          have hd : Tendsto (fun n ↦ |diff n x|) atTop (𝓝 0) := by
            have h1 := ((continuous_symmTruncEReal hk.le).tendsto _).comp hxu
            rw [← hxt] at h1
            have hsub : Tendsto (fun n ↦ diff n x) atTop (𝓝 0) := by
              simpa only [diff, sub_self, Function.comp_def] using
                h1.sub (tendsto_const_nhds (x := tK x))
            simpa only [abs_zero, Function.comp_def] using (continuous_abs.tendsto 0).comp hsub
          refine tendsto_const_nhds.congr' ((hd.eventually (gt_mem_nhds hη)).mono fun n hn ↦ ?_)
          have hnot : x ∉ Ω \ An n := fun h ↦ h.2 ⟨hxΩ, hn.le⟩
          dsimp only
          rw [indicator_of_notMem hnot, norm_zero, Real.zero_rpow hq0.ne'])
    have hweak0 : Tendsto (fun n ↦ ∫ x in Ω, ⟪pLaplaceVec p (gK x),
        renormGradTrunc (huSeq n) k x - gK x⟫_ℝ ∂volume) atTop (𝓝 0) := by
      have h := (hweak_gK hJgK_lp).sub
        (tendsto_const_nhds (x := ∫ x in Ω, ⟪pLaplaceVec p (gK x), gK x⟫_ℝ ∂volume))
      rw [sub_self] at h
      refine h.congr fun n ↦ ?_
      rw [← integral_sub (integrable_inner_of_memLp hq1 hJgK_lp (hq_conj.symm ▸ hgn_lp n))
        (integrable_inner_of_memLp hq1 hJgK_lp (hq_conj.symm ▸ hgK_lp))]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ (inner_sub_right _ _ _).symm)
    set C1 : ℝ := ((k + 1) * (3 * M_data)) ^ ((p - 1) / p) + 1
    set C2 : ℝ := 2 * M_k ^ (1 / p) + 1
    have hB_ev : ∀ᶠ n in atTop,
        C1 * (∫ x in Ω, ‖(Bn n).indicator gK x‖ ^ p ∂volume) ^ (1 / p) < η / 3 := by
      have ht : Tendsto
          (fun n ↦ C1 * (∫ x in Ω, ‖(Bn n).indicator gK x‖ ^ p ∂volume) ^ (1 / p))
          atTop (𝓝 0) := by
        simpa only [Real.zero_rpow (one_div_ne_zero hp0.ne'), mul_zero, Function.comp_def] using
          (((Real.continuous_rpow_const (by positivity : 0 ≤ 1 / p)).tendsto 0).comp
            hBn_tend).const_mul C1
      exact ht.eventually (gt_mem_nhds (by positivity))
    have hAc_ev : ∀ᶠ n in atTop,
        (∫ x in Ω, ‖(Ω \ An n).indicator (fun y ↦ pLaplaceVec p (gK y)) x‖ ^ (p / (p - 1))
          ∂volume) ^ ((p - 1) / p) * C2 < η / 3 := by
      have ht : Tendsto (fun n ↦
          (∫ x in Ω, ‖(Ω \ An n).indicator
              (fun y ↦ pLaplaceVec p (gK y)) x‖ ^ (p / (p - 1)) ∂volume) ^
            ((p - 1) / p) * C2) atTop (𝓝 0) := by
        simpa only [Real.zero_rpow (div_ne_zero (sub_ne_zero.mpr hp1.ne') hp0.ne'), zero_mul,
          Function.comp_def] using
          (((Real.continuous_rpow_const (by positivity : 0 ≤ (p - 1) / p)).tendsto 0).comp
            hAc_tend).mul_const C2
      exact ht.eventually (gt_mem_nhds (by positivity))
    have hw_ev : ∀ᶠ n in atTop,
        |∫ x in Ω, ⟪pLaplaceVec p (gK x), renormGradTrunc (huSeq n) k x - gK x⟫_ℝ ∂volume| <
          η / 3 := by
      have ht := (continuous_abs.tendsto 0).comp hweak0
      rw [abs_zero] at ht
      exact ht.eventually (gt_mem_nhds (by positivity))
    filter_upwards [hB_ev, hAc_ev, hw_ev] with n hBn_lt hAc_lt hw_lt
    let φn : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ symmTrunc η (diff n x)
    let gφn : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
      Ω.indicator fun x ↦ if -η ≤ diff n x ∧ diff n x ≤ η then
        Ω.indicator (renormGradTrunc (huSeq n) k - gK) x else 0
    have hφn_hw : HasWeakDirichletGrad p Ω φn gφn :=
      ((hasWeakDirichletGrad_renormGradTrunc (huSeq n) hk).sub hp1 hΩ htK_hw).comp_symmTrunc
        hp1 hΩ hΩb hη.le
    have hφn_bdd : ∀ x, |φn x| ≤ η := fun x ↦ abs_symmTrunc_le hη.le (diff n x)
    have hφm : Measurable φn := (continuous_symmTrunc η).measurable.comp
      (((continuous_symmTruncEReal hk.le).measurable.comp (huSeq n).1).sub htK_m)
    have hreq := renorm_eq_of_isSignedRenormalizedPLaplaceSol (huSeq n) (k := k + 1) (by linarith)
      hφn_hw ⟨η, hφn_bdd⟩
    have hlam_le : ∀ {ν : Measure (EuclideanSpace ℝ (Fin N))},
        IsFiniteMeasure (ν.restrict Ω) → (ν Ω).toReal ≤ 2 * M_data →
        |∫ x in Ω, φn x ∂ν| ≤ η * (2 * M_data) := fun {ν} _ hmass ↦ by
      calc |∫ x in Ω, φn x ∂ν|
          = ‖∫ x in Ω, φn x ∂ν‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ x in Ω, ‖φn x‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Ω, η ∂ν := by
            refine integral_mono ?_ (integrable_const η) fun x ↦ by
              rw [Real.norm_eq_abs]; exact hφn_bdd x
            exact (integrable_const η).mono hφm.aestronglyMeasurable.norm
              (Eventually.of_forall fun x ↦ by
                rw [Real.norm_eq_abs, abs_norm, Real.norm_of_nonneg hη.le]; exact hφn_bdd x)
        _ = (ν Ω).toReal * η := by rw [setIntegral_const, smul_eq_mul, Measure.real_def]
        _ ≤ (2 * M_data) * η := mul_le_mul_of_nonneg_right hmass hη.le
        _ = η * (2 * M_data) := mul_comm _ _
    have hlamP_le : |∫ x in Ω, φn x ∂(renormLamPos (huSeq n) (k + 1))| ≤ η * (2 * M_data) :=
      hlam_le (isFiniteMeasure_renormLamPos (huSeq n) (by linarith))
        ((renormLamPos_mass_le (huSeq n) hp1 hΩ hΩb (hTV n) (by linarith)).trans
          (by linarith [hμsP n]))
    have hlamN_le : |∫ x in Ω, φn x ∂(renormLamNeg (huSeq n) (k + 1))| ≤ η * (2 * M_data) :=
      hlam_le (isFiniteMeasure_renormLamNeg (huSeq n) (by linarith))
        ((renormLamNeg_mass_le (huSeq n) hp1 hΩ hΩb (hTV n) (by linarith)).trans
          (by linarith [hμsN n]))
    have hRHS_le :
        |(∫ x in Sk1 n, φn x ∂(μ₀PosSeq n)) -
            (∫ x in Sk1 n, φn x ∂(μ₀NegSeq n))| ≤ η * M_data := by
      have hSk1_sub : Sk1 n ⊆ Ω := fun _ hx ↦ hx.1
      have hrew :
          (∫ x in Sk1 n, φn x ∂(μ₀PosSeq n)) - (∫ x in Sk1 n, φn x ∂(μ₀NegSeq n)) =
            (∫ x in Ω, (Sk1 n).indicator φn x ∂(μ₀PosSeq n)) -
              (∫ x in Ω, (Sk1 n).indicator φn x ∂(μ₀NegSeq n)) := by
        congr 1 <;> rw [setIntegral_indicator (hSk1_m n), inter_eq_right.mpr hSk1_sub]
      rw [hrew]
      refine hTV n (hφm.indicator (hSk1_m n)) hη.le fun x ↦ ?_
      by_cases hx : x ∈ Sk1 n
      · rw [indicator_of_mem hx]; exact hφn_bdd x
      · rw [indicator_of_notMem hx, abs_zero]; exact hη.le
    have hSk1_le : ∫ x in Sk1 n, ⟪pLaplaceVec p (renormGradU (huSeq n) x), gφn x⟫_ℝ ∂volume ≤
        5 * M_data * η := by
      rw [abs_le] at hlamP_le hlamN_le hRHS_le
      linarith
    have hgn1_lp :
        MemLp (renormGradTrunc (huSeq n) (k + 1)) (ENNReal.ofReal p) (volume.restrict Ω) :=
      (hasWeakDirichletGrad_iff.mp
        (hasWeakDirichletGrad_renormGradTrunc (huSeq n) (by linarith))).2.2.1
    have hJgn1_lp : MemLp (fun x ↦ pLaplaceVec p (renormGradTrunc (huSeq n) (k + 1) x))
        (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) :=
      memLp_pLaplaceVec_of_memLp hp1 hgn1_lp
    have hgφn_lp : MemLp gφn (ENNReal.ofReal p) (volume.restrict Ω) :=
      (hasWeakDirichletGrad_iff.mp hφn_hw).2.2.1
    have hSk_sub_Sk1 : Sk n ⊆ Sk1 n := fun x ⟨hxΩ, h1, h2⟩ ↦
      ⟨hxΩ, (EReal.coe_lt_coe_iff.mpr (by linarith)).trans h1,
        h2.trans (EReal.coe_lt_coe_iff.mpr (by linarith))⟩
    have hSk1_int :
        IntegrableOn (fun x ↦ ⟪pLaplaceVec p (renormGradU (huSeq n) x), gφn x⟫_ℝ)
          (Sk1 n) volume := by
      have hae_Sk1 : ∀ᵐ x ∂(volume.restrict (Sk1 n)),
          renormGradU (huSeq n) x = renormGradTrunc (huSeq n) (k + 1) x := by
        filter_upwards [ae_mono (Measure.restrict_mono (fun _ hx ↦ hx.1 : Sk1 n ⊆ Ω) le_rfl)
          (gradTrunc_ae_strict (huSeq n) hp1 hΩ hΩb (by linarith : 0 < k + 1)),
          ae_restrict_mem (hSk1_m n)] with x hgt hx
        rw [hgt]
        simp only [hx.2, and_self, ↓reduceIte]
      have hgφn_Sk1 :
          MemLp gφn (ENNReal.ofReal ((p / (p - 1)) / (p / (p - 1) - 1)))
            (volume.restrict (Sk1 n)) := by
        rw [hq_conj]
        exact hgφn_lp.mono_measure
          (Measure.restrict_mono (fun _ hx ↦ hx.1 : Sk1 n ⊆ Ω) le_rfl)
      refine (integrable_inner_of_memLp hq1
        (hJgn1_lp.mono_measure (Measure.restrict_mono (fun _ hx ↦ hx.1 : Sk1 n ⊆ Ω) le_rfl))
        hgφn_Sk1).congr ?_
      filter_upwards [hae_Sk1] with x hx; rw [hx]
    have hSk1_split : ∫ x in Sk1 n, ⟪pLaplaceVec p (renormGradU (huSeq n) x), gφn x⟫_ℝ ∂volume =
        (∫ x in Sk n, ⟪pLaplaceVec p (renormGradU (huSeq n) x), gφn x⟫_ℝ ∂volume) +
          ∫ x in Bn n, ⟪pLaplaceVec p (renormGradU (huSeq n) x), gφn x⟫_ℝ ∂volume := by
      have hun : Sk n ∪ Bn n = Sk1 n := union_sdiff_cancel hSk_sub_Sk1
      rw [← hun]
      exact setIntegral_union disjoint_sdiff_self_right (hBn_m n)
        (hSk1_int.mono_set hSk_sub_Sk1) (hSk1_int.mono_set sdiff_subset)
    have hSk_eq_An : ∫ x in Sk n, ⟪pLaplaceVec p (renormGradU (huSeq n) x), gφn x⟫_ℝ ∂volume =
        ∫ x in An n, ⟪pLaplaceVec p (renormGradTrunc (huSeq n) k x),
          renormGradTrunc (huSeq n) k x - gK x⟫_ℝ ∂volume := by
      rw [← inter_eq_right.mpr (show Sk n ⊆ Ω from fun _ hx ↦ hx.1),
        ← setIntegral_indicator (hSk_m n),
        ← inter_eq_right.mpr (show An n ⊆ Ω from fun _ hx ↦ hx.1),
        ← setIntegral_indicator (hAn_m n)]
      refine integral_congr_ae ?_
      filter_upwards [gradTrunc_ae_strict (huSeq n) hp1 hΩ hΩb hk,
        ae_restrict_mem hΩ.measurableSet] with x hgt hxΩ
      by_cases hxSk : x ∈ Sk n
      · have hgt_eq : renormGradTrunc (huSeq n) k x = renormGradU (huSeq n) x := by
          simp only [hgt, hxSk.2, and_self, ↓reduceIte]
        by_cases hxAn : x ∈ An n
        · have hle : -η ≤ diff n x ∧ diff n x ≤ η := abs_le.mp hxAn.2
          rw [indicator_of_mem hxSk, indicator_of_mem hxAn]
          simp only [gφn, indicator_of_mem hxΩ, hle, and_self, ↓reduceIte, Pi.sub_apply, hgt_eq]
        · have hnot : ¬(-η ≤ diff n x ∧ diff n x ≤ η) :=
            fun h ↦ hxAn ⟨hxΩ, abs_le.mpr h⟩
          rw [indicator_of_mem hxSk, indicator_of_notMem hxAn]
          simp only [gφn, indicator_of_mem hxΩ, hnot, ↓reduceIte, inner_zero_right]
      · have hnot : ¬(((-k : ℝ) : EReal) < uSeq n x ∧ uSeq n x < (k : EReal)) :=
          fun h ↦ hxSk ⟨hxΩ, h⟩
        have hgt0 : renormGradTrunc (huSeq n) k x = 0 := by simp only [hgt, hnot, ↓reduceIte]
        rw [indicator_of_notMem hxSk]
        by_cases hxAn : x ∈ An n
        · rw [indicator_of_mem hxAn, hgt0, pLaplaceVec_zero, inner_zero_left]
        · rw [indicator_of_notMem hxAn]
    have hBn_abs_le :
        |∫ x in Bn n, ⟪pLaplaceVec p (renormGradU (huSeq n) x), gφn x⟫_ℝ ∂volume| < η / 3 := by
      have hBn_eq : ∫ x in Bn n, ⟪pLaplaceVec p (renormGradU (huSeq n) x), gφn x⟫_ℝ ∂volume =
          -∫ x in Ω, ⟪pLaplaceVec p (renormGradTrunc (huSeq n) (k + 1) x),
            (Bn n ∩ An n).indicator gK x⟫_ℝ ∂volume := by
        have hB_ind :
            ∫ x in Bn n, ⟪pLaplaceVec p (renormGradU (huSeq n) x), gφn x⟫_ℝ ∂volume =
              ∫ x in Ω, (Bn n).indicator
                (fun y ↦ ⟪pLaplaceVec p (renormGradU (huSeq n) y), gφn y⟫_ℝ) x ∂volume := by
          rw [setIntegral_indicator (hBn_m n),
            inter_eq_right.mpr (show Bn n ⊆ Ω from sdiff_subset.trans fun _ hx ↦ hx.1)]
        rw [hB_ind, ← integral_neg]
        refine integral_congr_ae ?_
        filter_upwards [gradTrunc_ae_strict (huSeq n) hp1 hΩ hΩb hk,
          gradTrunc_ae_strict (huSeq n) hp1 hΩ hΩb (by linarith : 0 < k + 1),
          ae_restrict_mem hΩ.measurableSet] with x hgtk hgtk1 hxΩ
        by_cases hxBn : x ∈ Bn n
        · have hnotk : ¬(((-k : ℝ) : EReal) < uSeq n x ∧ uSeq n x < (k : EReal)) :=
            fun h ↦ hxBn.2 ⟨hxΩ, h⟩
          have hgt0 : renormGradTrunc (huSeq n) k x = 0 := by simp only [hgtk, hnotk, ↓reduceIte]
          have hgt1 : renormGradTrunc (huSeq n) (k + 1) x = renormGradU (huSeq n) x := by
            simp only [hgtk1, hxBn.1.2, and_self, ↓reduceIte]
          rw [indicator_of_mem hxBn, hgt1]
          by_cases hxAn : x ∈ An n
          · have hle : -η ≤ diff n x ∧ diff n x ≤ η := abs_le.mp hxAn.2
            rw [indicator_of_mem (s := Bn n ∩ An n) ⟨hxBn, hxAn⟩]
            simp only [gφn, indicator_of_mem hxΩ, hle, and_self, ↓reduceIte, Pi.sub_apply, hgt0,
              zero_sub, inner_neg_right]
          · have hnotA : ¬(-η ≤ diff n x ∧ diff n x ≤ η) :=
              fun h ↦ hxAn ⟨hxΩ, abs_le.mpr h⟩
            rw [indicator_of_notMem (s := Bn n ∩ An n) (fun h ↦ hxAn h.2)]
            simp only [gφn, indicator_of_mem hxΩ, hnotA, ↓reduceIte, inner_zero_right, neg_zero]
        · rw [indicator_of_notMem hxBn,
            indicator_of_notMem (s := Bn n ∩ An n) (fun h ↦ hxBn h.1),
            inner_zero_right, neg_zero]
      rw [hBn_eq, abs_neg]
      have hind_lp : MemLp ((Bn n ∩ An n).indicator gK) (ENNReal.ofReal p) (volume.restrict Ω) :=
        hgK_lp.indicator ((hBn_m n).inter (hAn_m n)).nullMeasurableSet
      have hcs := abs_integral_inner_le_eLpNorm_mul hq1 hJgn1_lp (by rw [hq_conj]; exact hind_lp)
      rw [hq_conj] at hcs
      have hJ_le : (eLpNorm (fun x ↦ pLaplaceVec p (renormGradTrunc (huSeq n) (k + 1) x))
          (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)).toReal ≤ C1 :=
        (hJ_lp_le (by positivity) hgn1_lp (hEn n (by linarith))).trans
          (by dsimp only [C1]; linarith)
      have hB_norm : (eLpNorm ((Bn n ∩ An n).indicator gK) (ENNReal.ofReal p)
          (volume.restrict Ω)).toReal ≤
          (∫ x in Ω, ‖(Bn n).indicator gK x‖ ^ p ∂volume) ^ (1 / p) := by
        have hBn_lp : MemLp ((Bn n).indicator gK) (ENNReal.ofReal p) (volume.restrict Ω) :=
          hgK_lp.indicator (hBn_m n).nullMeasurableSet
        have hmono :
            eLpNorm ((Bn n ∩ An n).indicator gK) (ENNReal.ofReal p) (volume.restrict Ω) ≤
              eLpNorm ((Bn n).indicator gK) (ENNReal.ofReal p) (volume.restrict Ω) :=
          eLpNorm_mono hind_lp.aestronglyMeasurable fun x ↦ by
            by_cases hx : x ∈ Bn n ∩ An n
            · rw [indicator_of_mem hx, indicator_of_mem hx.1]
            · rw [indicator_of_notMem hx, norm_zero]; exact norm_nonneg _
        have htr := ENNReal.toReal_mono hBn_lp.eLpNorm_lt_top.ne hmono
        have heq := eLpNorm_toReal_rpow_eq_integral hp0 hBn_lp
        have hpow := Real.rpow_le_rpow ENNReal.toReal_nonneg htr hp0.le
        rw [heq] at hpow
        have hinv := Real.rpow_le_rpow (by positivity) hpow (by positivity : 0 ≤ 1 / p)
        rwa [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp0.ne',
          Real.rpow_one] at hinv
      exact hcs.trans_lt ((mul_le_mul hJ_le hB_norm ENNReal.toReal_nonneg (by positivity)).trans_lt
        hBn_lt)
    have hAc_abs_le : |∫ x in Ω \ An n, ⟪pLaplaceVec p (gK x),
        renormGradTrunc (huSeq n) k x - gK x⟫_ℝ ∂volume| < η / 3 := by
      rw [← inter_eq_right.mpr (show Ω \ An n ⊆ Ω from sdiff_subset),
        ← setIntegral_indicator (hΩ.measurableSet.diff (hAn_m n))]
      have hrew : (fun x ↦ (Ω \ An n).indicator
          (fun y ↦ ⟪pLaplaceVec p (gK y), renormGradTrunc (huSeq n) k y - gK y⟫_ℝ) x) =
          fun x ↦ ⟪(Ω \ An n).indicator (fun y ↦ pLaplaceVec p (gK y)) x,
            renormGradTrunc (huSeq n) k x - gK x⟫_ℝ := funext fun x ↦ by
        by_cases hx : x ∈ Ω \ An n <;> simp [hx]
      rw [hrew]
      have hind_lp := hJgK_lp.indicator (hΩ.measurableSet.diff (hAn_m n)).nullMeasurableSet
      have hcs := abs_integral_inner_le_eLpNorm_mul hq1 hind_lp (by rw [hq_conj]; exact hsub_g n)
      rw [hq_conj] at hcs
      have h1 : (eLpNorm ((Ω \ An n).indicator (fun y ↦ pLaplaceVec p (gK y)))
          (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)).toReal =
          (∫ x in Ω,
            ‖(Ω \ An n).indicator (fun y ↦ pLaplaceVec p (gK y)) x‖ ^ (p / (p - 1))
              ∂volume) ^ ((p - 1) / p) := by
        have heq := eLpNorm_toReal_rpow_eq_integral hq0 hind_lp
        have hpow := congrArg (fun t : ℝ ↦ t ^ ((p - 1) / p)) heq
        rwa [← Real.rpow_mul ENNReal.toReal_nonneg,
          div_mul_div_cancel₀ (sub_ne_zero.mpr hp1.ne'), div_self hp0.ne',
          Real.rpow_one] at hpow
      have h2 : (eLpNorm (fun x ↦ renormGradTrunc (huSeq n) k x - gK x) (ENNReal.ofReal p)
          (volume.restrict Ω)).toReal ≤ C2 := by
        have hadd := eLpNorm_add_le (f := renormGradTrunc (huSeq n) k) (g := -gK)
          (p := ENNReal.ofReal p) (μ := volume.restrict Ω) (ENNReal.one_le_ofReal.mpr hp1.le)
        have heqf : (renormGradTrunc (huSeq n) k + -gK) =
            fun x ↦ renormGradTrunc (huSeq n) k x - gK x :=
          funext fun x ↦ (sub_eq_add_neg _ _).symm
        rw [heqf, eLpNorm_neg] at hadd
        have htr := ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨(hgn_lp n).eLpNorm_lt_top.ne, hgK_lp.eLpNorm_lt_top.ne⟩) hadd
        rw [ENNReal.toReal_add (hgn_lp n).eLpNorm_lt_top.ne hgK_lp.eLpNorm_lt_top.ne] at htr
        linarith [hnorm_lp_le hMk_nn (hgn_lp n) (hEn n hk), hnorm_lp_le hMk_nn hgK_lp hgK_en]
      rw [h1] at hcs
      exact hcs.trans_lt ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_lt hAc_lt)
    have he_An_eq : ∫ x in An n, e n x ∂volume =
        (∫ x in An n, ⟪pLaplaceVec p (renormGradTrunc (huSeq n) k x),
          renormGradTrunc (huSeq n) k x - gK x⟫_ℝ ∂volume) -
        ((∫ x in Ω, ⟪pLaplaceVec p (gK x), renormGradTrunc (huSeq n) k x - gK x⟫_ℝ ∂volume) -
          ∫ x in Ω \ An n, ⟪pLaplaceVec p (gK x),
            renormGradTrunc (huSeq n) k x - gK x⟫_ℝ ∂volume) := by
      have hsub_g_conj :
          MemLp (fun x ↦ renormGradTrunc (huSeq n) k x - gK x)
            (ENNReal.ofReal ((p / (p - 1)) / (p / (p - 1) - 1))) (volume.restrict Ω) := by
        rw [hq_conj]; exact hsub_g n
      have hsub : ∫ x in An n, e n x ∂volume =
          (∫ x in An n, ⟪pLaplaceVec p (renormGradTrunc (huSeq n) k x),
            renormGradTrunc (huSeq n) k x - gK x⟫_ℝ ∂volume) -
          ∫ x in An n, ⟪pLaplaceVec p (gK x),
            renormGradTrunc (huSeq n) k x - gK x⟫_ℝ ∂volume := by
        rw [← integral_sub
          (integrable_inner_of_memLp hq1 (hJgn_lp n) hsub_g_conj
            |>.mono_measure (Measure.restrict_mono (fun _ hx ↦ hx.1 : An n ⊆ Ω) le_rfl))
          (integrable_inner_of_memLp hq1 hJgK_lp hsub_g_conj
            |>.mono_measure (Measure.restrict_mono (fun _ hx ↦ hx.1 : An n ⊆ Ω) le_rfl))]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ inner_sub_left _ _ _)
      have hΩ_split :
          ∫ x in Ω, ⟪pLaplaceVec p (gK x), renormGradTrunc (huSeq n) k x - gK x⟫_ℝ ∂volume =
            (∫ x in An n,
              ⟪pLaplaceVec p (gK x), renormGradTrunc (huSeq n) k x - gK x⟫_ℝ ∂volume) +
            ∫ x in Ω \ An n, ⟪pLaplaceVec p (gK x),
              renormGradTrunc (huSeq n) k x - gK x⟫_ℝ ∂volume := by
        have hint_all := integrable_inner_of_memLp hq1 hJgK_lp hsub_g_conj
        have hset := setIntegral_union disjoint_sdiff_self_right
          (hΩ.measurableSet.diff (hAn_m n))
          (hint_all.mono_measure (Measure.restrict_mono (fun _ hx ↦ hx.1 : An n ⊆ Ω) le_rfl))
          (hint_all.mono_measure (Measure.restrict_mono sdiff_subset le_rfl))
        rwa [union_sdiff_cancel (show An n ⊆ Ω from fun _ hx ↦ hx.1)] at hset
      linarith
    rw [hSk1_split, hSk_eq_An] at hSk1_le
    rw [abs_lt] at hBn_abs_le hAc_abs_le hw_lt
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := (ε / (2 * (Real.sqrt (volume Ω).toReal + 1))) ^ 2 / (5 * M_data + 1)
  have hη_pos : 0 < η := by positivity
  let An : ℕ → Set (EuclideanSpace ℝ (Fin N)) :=
    fun n ↦ {x | x ∈ Ω ∧ |symmTruncEReal k (uSeq n x) - tK x| ≤ η}
  have hAn_m : ∀ n, MeasurableSet (An n) := fun n ↦
    hΩ.measurableSet.inter (measurableSet_le
      (continuous_abs.measurable.comp
        (((continuous_symmTruncEReal hk.le).measurable.comp (huSeq n).1).sub htK_m))
      measurable_const)
  have hvol_Ac_tend : Tendsto (fun n ↦ (volume (Ω \ An n)).toReal) atTop (𝓝 0) := by
    have ht :
        Tendsto (fun n ↦ ∫ x in Ω, (Ω \ An n).indicator (fun _ ↦ (1 : ℝ)) x ∂volume)
          atTop (𝓝 0) := by
      simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
        (f := fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ))
        (fun n ↦ (aestronglyMeasurable_const.indicator (hΩ.measurableSet.diff (hAn_m n))))
        (integrable_const 1)
        (fun n ↦ Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ Ω \ An n <;> simp [hx])
        (by
          filter_upwards [hae_u, htK_ae, ae_restrict_mem hΩ.measurableSet] with x hxu hxt hxΩ
          have hd : Tendsto (fun n ↦ |symmTruncEReal k (uSeq n x) - tK x|) atTop (𝓝 0) := by
            have h1 := ((continuous_symmTruncEReal hk.le).tendsto _).comp hxu
            rw [← hxt] at h1
            have hsub : Tendsto (fun n ↦ symmTruncEReal k (uSeq n x) - tK x) atTop (𝓝 0) := by
              simpa only [sub_self, Function.comp_def] using
                h1.sub (tendsto_const_nhds (x := tK x))
            simpa only [abs_zero, Function.comp_def] using (continuous_abs.tendsto 0).comp hsub
          refine tendsto_const_nhds.congr'
            ((hd.eventually (gt_mem_nhds hη_pos)).mono fun n hn ↦ ?_)
          have hnot : x ∉ Ω \ An n := fun h ↦ h.2 ⟨hxΩ, hn.le⟩
          dsimp only
          rw [indicator_of_notMem hnot])
    refine ht.congr fun n ↦ ?_
    rw [setIntegral_indicator (hΩ.measurableSet.diff (hAn_m n)),
      inter_eq_right.mpr sdiff_subset,
      setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
  have hAc_ev : ∀ᶠ n in atTop,
      Real.sqrt C_e * Real.sqrt (volume (Ω \ An n)).toReal < ε / 2 := by
    have ht := ((Real.continuous_sqrt.tendsto 0).comp hvol_Ac_tend).const_mul (Real.sqrt C_e)
    rw [Real.sqrt_zero, mul_zero] at ht
    exact ht.eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((hAn_bound η hη_pos).and hAc_ev)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rcases hN₀ n hn with ⟨hAn_le, hAc_lt⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ Real.sqrt_nonneg _)]
  have hsq_int : Integrable (fun x ↦ Real.sqrt (e n x)) (volume.restrict Ω) :=
    ((he_int n).add (integrable_const 1)).mono'
      (Real.continuous_sqrt.comp_aestronglyMeasurable (he_int n).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        dsimp only [Pi.add_apply]
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        by_cases h1 : e n x ≤ 1
        · exact (Real.sqrt_le_one.mpr h1).trans (by linarith [he_nn n x])
        · push Not at h1
          have hsq : Real.sqrt (e n x) ≤ e n x := by
            nlinarith [Real.sq_sqrt (he_nn n x), Real.sqrt_nonneg (e n x)]
          linarith)
  have hsplit : ∫ x in Ω, Real.sqrt (e n x) ∂volume =
      (∫ x in An n, Real.sqrt (e n x) ∂volume) +
        ∫ x in Ω \ An n, Real.sqrt (e n x) ∂volume := by
    have hset := setIntegral_union disjoint_sdiff_self_right (hΩ.measurableSet.diff (hAn_m n))
      (hsq_int.mono_measure (Measure.restrict_mono (fun _ hx ↦ hx.1 : An n ⊆ Ω) le_rfl))
      (hsq_int.mono_measure (Measure.restrict_mono sdiff_subset le_rfl))
    rwa [union_sdiff_cancel (show An n ⊆ Ω from fun _ hx ↦ hx.1)] at hset
  have h1 : ∫ x in An n, Real.sqrt (e n x) ∂volume < ε / 2 := by
    calc ∫ x in An n, Real.sqrt (e n x) ∂volume
        ≤ Real.sqrt (∫ x in An n, e n x ∂volume) * Real.sqrt (volume (An n)).toReal :=
          hsqrt_le (hAn_m n) (fun _ hx ↦ hx.1) n
      _ ≤ Real.sqrt ((5 * M_data + 1) * η) * Real.sqrt (volume Ω).toReal :=
          mul_le_mul (Real.sqrt_le_sqrt hAn_le)
            (Real.sqrt_le_sqrt (ENNReal.toReal_mono hΩb.measure_lt_top.ne
              (measure_mono (fun _ hx ↦ hx.1))))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ < Real.sqrt ((5 * M_data + 1) * η) * (Real.sqrt (volume Ω).toReal + 1) := by
          have hpos_s : 0 < Real.sqrt ((5 * M_data + 1) * η) := Real.sqrt_pos.mpr (by positivity)
          linarith
      _ = ε / 2 := by
          have h5 : (5 * M_data + 1 : ℝ) ≠ 0 := by positivity
          have hv : (Real.sqrt (volume Ω).toReal + 1 : ℝ) ≠ 0 := by positivity
          have hprod : (5 * M_data + 1) * η =
              (ε / (2 * (Real.sqrt (volume Ω).toReal + 1))) ^ 2 := by
            dsimp only [η]; field_simp
          rw [hprod, Real.sqrt_sq (by positivity)]; field_simp
  have h2 : ∫ x in Ω \ An n, Real.sqrt (e n x) ∂volume < ε / 2 := by
    have hle_Ce : ∫ x in Ω \ An n, e n x ∂volume ≤ C_e :=
      (setIntegral_mono_set (he_int n) (Eventually.of_forall fun x ↦ he_nn n x)
        (Eventually.of_forall (sdiff_subset : Ω \ An n ⊆ Ω))).trans (he_int_le n)
    calc ∫ x in Ω \ An n, Real.sqrt (e n x) ∂volume
        ≤ Real.sqrt (∫ x in Ω \ An n, e n x ∂volume) *
            Real.sqrt (volume (Ω \ An n)).toReal :=
          hsqrt_le (hΩ.measurableSet.diff (hAn_m n)) sdiff_subset n
      _ ≤ Real.sqrt C_e * Real.sqrt (volume (Ω \ An n)).toReal :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle_Ce) (Real.sqrt_nonneg _)
      _ < ε / 2 := hAc_lt
  linarith

/-- Single-level Boccardo–Murat subsequence extraction: given
`tendsto_integral_sqrt_monotone_error` at level `k > 0`, extracts a strictly monotone subsequence
along which `gradTrunc k` converges pointwise a.e. to `gK`. -/
private theorem exists_gradTrunc_ae_subseq {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {fSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    (huSeq : ∀ n, IsSignedRenormalizedPLaplaceSol p Ω (μ₀PosSeq n) (μ₀NegSeq n)
      (μsPosSeq n) (μsNegSeq n) (fSeq n) (gSeq n) (uSeq n))
    {M_data : ℝ} (hM_nn : 0 ≤ M_data)
    (hμsP : ∀ n, (μsPosSeq n Ω).toReal ≤ M_data)
    (hμsN : ∀ n, (μsNegSeq n Ω).toReal ≤ M_data)
    (hTV : ∀ n {ψ : EuclideanSpace ℝ (Fin N) → ℝ} {B : ℝ},
      Measurable ψ → 0 ≤ B → (∀ x, |ψ x| ≤ B) →
      |(∫ x in Ω, ψ x ∂(μ₀PosSeq n)) - (∫ x in Ω, ψ x ∂(μ₀NegSeq n))| ≤
        B * M_data)
    {uLim : EuclideanSpace ℝ (Fin N) → EReal}
    (hae_u : ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun n ↦ uSeq n x) atTop (𝓝 (uLim x)))
    {k : ℝ} (hk : 0 < k)
    {tK : EuclideanSpace ℝ (Fin N) → ℝ}
    {gK : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (htK_m : Measurable tK) (htK_hw : HasWeakDirichletGrad p Ω tK gK)
    (htK_ae : tK =ᵐ[volume.restrict Ω] fun x ↦ symmTruncEReal k (uLim x))
    (hgK_en : ∫ x in Ω, ‖gK x‖ ^ p ∂volume ≤ k * (3 * M_data))
    (hweak_gK : ∀ {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)},
      MemLp F (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) →
      Tendsto (fun n ↦ ∫ x in Ω, ⟪F x, renormGradTrunc (huSeq n) k x⟫_ℝ ∂volume)
        atTop (𝓝 (∫ x in Ω, ⟪F x, gK x⟫_ℝ ∂volume))) :
    ∃ η : ℕ → ℕ, StrictMono η ∧
      ∀ᵐ x ∂(volume.restrict Ω),
        Tendsto (fun n ↦ renormGradTrunc (huSeq (η n)) k x) atTop (𝓝 (gK x)) := by
  have hq1 : 1 < p / (p - 1) := (one_lt_div (sub_pos.mpr hp1)).mpr (by linarith)
  have hq_conj : (p / (p - 1)) / (p / (p - 1) - 1) = p := conj_conj_eq hp1
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hΩb.measure_lt_top⟩
  have hsqrt_tend := tendsto_integral_sqrt_monotone_error hp1 hΩ hΩb huSeq hM_nn
    hμsP hμsN hTV hae_u hk htK_m htK_hw htK_ae hgK_en hweak_gK
  let f_err : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun n x ↦
    Real.sqrt ⟪pLaplaceVec p (renormGradTrunc (huSeq n) k x) - pLaplaceVec p (gK x),
      renormGradTrunc (huSeq n) k x - gK x⟫_ℝ
  have heLp1 : Tendsto (fun n ↦ eLpNorm (f_err n - 0) 1 (volume.restrict Ω)) atTop (𝓝 0) := by
    have ht_enn : Tendsto
        (fun n ↦ ENNReal.ofReal (∫ x in Ω, f_err n x ∂volume)) atTop (𝓝 0) :=
      ((ENNReal.continuous_ofReal.tendsto 0).comp hsqrt_tend).trans (by rw [ENNReal.ofReal_zero])
    refine ht_enn.congr fun n ↦ ?_
    rw [sub_zero]
    have hf_nn : ∀ x, 0 ≤ f_err n x := fun x ↦ Real.sqrt_nonneg _
    have hf_int : Integrable (f_err n) (volume.restrict Ω) := by
      have hgn :=
        (hasWeakDirichletGrad_iff.mp (hasWeakDirichletGrad_renormGradTrunc (huSeq n) hk)).2.2.1
      have hgk := (hasWeakDirichletGrad_iff.mp htK_hw).2.2.1
      have hsub_g : MemLp (fun x ↦ renormGradTrunc (huSeq n) k x - gK x)
          (ENNReal.ofReal p) (volume.restrict Ω) := hgn.sub hgk
      have hsub_Jg :
          MemLp (fun x ↦ pLaplaceVec p (renormGradTrunc (huSeq n) k x) - pLaplaceVec p (gK x))
            (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) :=
        (memLp_pLaplaceVec_of_memLp hp1 hgn).sub (memLp_pLaplaceVec_of_memLp hp1 hgk)
      have he_int := integrable_inner_of_memLp hq1 hsub_Jg (by rw [hq_conj]; exact hsub_g)
      refine (he_int.add (integrable_const 1)).mono'
        (Real.continuous_sqrt.comp_aestronglyMeasurable he_int.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (hf_nn x)]
      set d : ℝ := ⟪pLaplaceVec p (renormGradTrunc (huSeq n) k x) - pLaplaceVec p (gK x),
        renormGradTrunc (huSeq n) k x - gK x⟫_ℝ
      have henn : 0 ≤ d := inner_pLaplaceVec_sub_nonneg hp1 _ _
      change Real.sqrt d ≤ d + 1
      by_cases h1 : d ≤ 1
      · exact (Real.sqrt_le_one.mpr h1).trans (by linarith)
      · push Not at h1
        have hsq : Real.sqrt d ≤ d := by nlinarith [Real.sq_sqrt henn, Real.sqrt_nonneg d]
        linarith
    rw [eLpNorm_one_eq_lintegral_eNorm hf_int.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hf_int]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun x ↦ (Real.norm_of_nonneg (hf_nn x)).symm)
  obtain ⟨η, hη, hη_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (f := f_err) (g := 0) one_ne_zero
      heLp1).exists_seq_tendsto_ae
  refine ⟨η, hη, hη_ae.mono fun x hx ↦ ?_⟩
  have hsq0 : Tendsto (fun n ↦ (f_err (η n) x) ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow two_ne_zero, Function.comp_def] using
      ((continuous_pow 2).tendsto 0).comp hx
  have he0 : Tendsto (fun n ↦
      ⟪pLaplaceVec p (renormGradTrunc (huSeq (η n)) k x) - pLaplaceVec p (gK x),
        renormGradTrunc (huSeq (η n)) k x - gK x⟫_ℝ) atTop (𝓝 0) :=
    hsq0.congr fun n ↦ Real.sq_sqrt (inner_pLaplaceVec_sub_nonneg hp1 _ _)
  exact tendsto_of_inner_pLaplaceVec_sub_tendsto_zero hp1 he0

/-- Consistency of weak truncation gradients across levels `0 < k ≤ M`. -/
private theorem trunc_grad_consistency_ae {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {uLim : EuclideanSpace ℝ (Fin N) → EReal}
    {tLim : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    {gradTruncLim : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (ht_hw : ∀ k : ℝ, 0 < k → HasWeakDirichletGrad p Ω (tLim k) (gradTruncLim k))
    (ht_ae : ∀ k : ℝ, 0 < k →
      tLim k =ᵐ[volume.restrict Ω] fun x ↦ symmTruncEReal k (uLim x))
    {k M : ℝ} (hk : 0 < k) (hkM : k ≤ M) :
    gradTruncLim k =ᵐ[volume.restrict Ω]
      fun x ↦ if ((-k : ℝ) : EReal) < uLim x ∧ uLim x < (k : EReal)
        then gradTruncLim M x else 0 := by
  have hM : 0 < M := hk.trans_le hkM
  have hwk := ht_hw k hk
  have hwM := ht_hw M hM
  have haek := ht_ae k hk
  have haeM := ht_ae M hM
  have hcomp := hwM.comp_symmTrunc hp1 hΩ hΩb hk.le
  have hval_eq : (fun x ↦ symmTrunc k (tLim M x)) =ᵐ[volume.restrict Ω] tLim k := by
    filter_upwards [haeM, haek] with x h1 h2
    rw [h1, h2]
    cases hu : uLim x with
    | bot =>
      rw [symmTruncEReal_bot, symmTruncEReal_bot, symmTrunc_def,
        min_eq_right (by linarith), max_eq_left (by linarith)]
    | top =>
      rw [symmTruncEReal_top, symmTruncEReal_top, symmTrunc_def,
        min_eq_left hkM, max_eq_right (by linarith)]
    | coe t =>
      rw [symmTruncEReal_coe, symmTruncEReal_coe, symmTrunc_def, symmTrunc_def, symmTrunc_def]
      simp only [max_def, min_def]; split_ifs <;> linarith
  have hgeq := (ae_eq_of_ae_eq hp1 hΩ hΩb hcomp hwk hval_eq).1
  have hlvP := gradient_ae_eq_zero_on_level_set_of_hasWeakDirichletGrad hp1 hΩ hΩb hwM k
  have hlvN := gradient_ae_eq_zero_on_level_set_of_hasWeakDirichletGrad hp1 hΩ hΩb hwM (-k)
  filter_upwards [hgeq, haeM, hlvP, hlvN, ae_restrict_mem hΩ.measurableSet] with
    x hg hM_ae hP hN hxΩ
  rw [← hg, indicator_of_mem hxΩ, hM_ae]
  by_cases hst : ((-k : ℝ) : EReal) < uLim x ∧ uLim x < (k : EReal)
  · have habs : -k ≤ symmTruncEReal M (uLim x) ∧ symmTruncEReal M (uLim x) ≤ k := by
      cases hu : uLim x with
      | bot => rw [hu] at hst; exact absurd hst.1 (not_lt_of_ge bot_le)
      | top => rw [hu] at hst; exact absurd hst.2 (not_lt_of_ge le_top)
      | coe t =>
        rw [hu] at hst
        have h1 := EReal.coe_lt_coe_iff.mp hst.1
        have h2 := EReal.coe_lt_coe_iff.mp hst.2
        rw [symmTruncEReal_coe, symmTrunc_def, min_eq_right (by linarith),
          max_eq_right (by linarith)]
        exact ⟨h1.le, h2.le⟩
    simp only [hst, habs, and_self, ↓reduceIte]
  · simp only [hst, ↓reduceIte]
    split_ifs with habs
    · rcases le_or_gt (uLim x) ((-k : ℝ) : EReal) with hle | hgt
      · refine hN (hM_ae.trans ?_)
        cases hu : uLim x with
        | bot =>
          rw [hu, symmTruncEReal_bot] at habs
          rw [symmTruncEReal_bot]; linarith
        | top => rw [hu] at hle; exact absurd hle (not_le_of_gt (EReal.coe_lt_top (-k)))
        | coe t =>
          rw [hu] at hle habs
          have ht := EReal.coe_le_coe_iff.mp hle
          rw [symmTruncEReal_coe, symmTrunc_def] at habs ⊢
          simp only [max_def, min_def] at habs ⊢; split_ifs at habs ⊢ <;> linarith
      · have hge : (k : EReal) ≤ uLim x := by
          by_contra hlt; push Not at hlt; exact hst ⟨hgt, hlt⟩
        refine hP (hM_ae.trans ?_)
        cases hu : uLim x with
        | bot => rw [hu] at hge; exact absurd hge (not_le_of_gt (EReal.bot_lt_coe k))
        | top =>
          rw [hu, symmTruncEReal_top] at habs
          rw [symmTruncEReal_top]; linarith
        | coe t =>
          rw [hu] at hge habs
          have ht := EReal.coe_le_coe_iff.mp hge
          rw [symmTruncEReal_coe, symmTrunc_def] at habs ⊢
          simp only [max_def, min_def] at habs ⊢; split_ifs at habs ⊢ <;> linarith
    · rfl

/-- Patches the consistent family `gradTruncLim k` (`k > 0`) into a single measurable generalized
gradient `gradULim` of `uLim`, establishing both strict and non-strict level-set identities. -/
private theorem exists_gradULim_of_truncLim {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {uLim : EuclideanSpace ℝ (Fin N) → EReal}
    (huLim_fin : ∀ᵐ x ∂(volume.restrict Ω), uLim x ≠ ⊥ ∧ uLim x ≠ ⊤)
    {tLim : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    {gradTruncLim : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (ht_hw : ∀ k : ℝ, 0 < k → HasWeakDirichletGrad p Ω (tLim k) (gradTruncLim k))
    (ht_ae : ∀ k : ℝ, 0 < k →
      tLim k =ᵐ[volume.restrict Ω] fun x ↦ symmTruncEReal k (uLim x)) :
    ∃ gradULim : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N),
      AEStronglyMeasurable gradULim (volume.restrict Ω) ∧
      (∀ m : ℕ, ∀ᵐ x ∂(volume.restrict Ω),
        ((-((m + 1 : ℕ) : ℝ) : EReal) < uLim x ∧ uLim x < (((m + 1 : ℕ) : ℝ) : EReal)) →
          gradTruncLim ((m + 1 : ℕ) : ℝ) x = gradULim x) ∧
      (∀ k : ℝ, 0 < k → gradTruncLim k =ᵐ[volume.restrict Ω]
        fun x ↦ if ((-k : ℝ) : EReal) < uLim x ∧ uLim x < (k : EReal)
          then gradULim x else 0) ∧
      (∀ k : ℝ, 0 < k → gradTruncLim k =ᵐ[volume.restrict Ω]
        fun x ↦ if ((-k : ℝ) : EReal) ≤ uLim x ∧ uLim x ≤ (k : EReal)
          then gradULim x else 0) := by
  let gradULim : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun x ↦
    limUnder atTop (fun m : ℕ ↦ gradTruncLim ((m + 1 : ℕ) : ℝ) x)
  have hae_cons_nat : ∀ᵐ x ∂(volume.restrict Ω), ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ →
      gradTruncLim ((m₁ + 1 : ℕ) : ℝ) x =
        if ((-((m₁ + 1 : ℕ) : ℝ) : EReal) < uLim x ∧
            uLim x < (((m₁ + 1 : ℕ) : ℝ) : EReal))
          then gradTruncLim ((m₂ + 1 : ℕ) : ℝ) x else 0 := by
    rw [ae_all_iff]; intro m₁
    rw [ae_all_iff]; intro m₂
    by_cases hle : m₁ ≤ m₂
    · exact (trunc_grad_consistency_ae hp1 hΩ hΩb ht_hw ht_ae (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hle 1)).mono fun x hx _ ↦ hx
    · exact Eventually.of_forall fun _ h ↦ absurd h hle
  have hgradULim_eq_nat : ∀ m : ℕ, ∀ᵐ x ∂(volume.restrict Ω),
      ((-((m + 1 : ℕ) : ℝ) : EReal) < uLim x ∧ uLim x < (((m + 1 : ℕ) : ℝ) : EReal)) →
        gradTruncLim ((m + 1 : ℕ) : ℝ) x = gradULim x := fun m ↦ by
    filter_upwards [hae_cons_nat] with x hcons hxAm
    have ht : Tendsto (fun j : ℕ ↦ gradTruncLim ((j + 1 : ℕ) : ℝ) x) atTop
        (𝓝 (gradTruncLim ((m + 1 : ℕ) : ℝ) x)) := by
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨m, fun j hj ↦ ?_⟩)
      have h1 := hcons m j hj
      simp only [hxAm, and_self, ↓reduceIte] at h1
      exact h1
    exact ht.limUnder_eq.symm
  have hgradULim_ae_tend_nat : ∀ᵐ x ∂(volume.restrict Ω),
      Tendsto (fun m : ℕ ↦ gradTruncLim ((m + 1 : ℕ) : ℝ) x) atTop (𝓝 (gradULim x)) := by
    filter_upwards [huLim_fin, ae_all_iff.mpr hgradULim_eq_nat] with x ⟨hbot, htop⟩ heq
    cases hu : uLim x with
    | bot => exact absurd hu hbot
    | top => exact absurd hu htop
    | coe t =>
      obtain ⟨m₀, hm₀⟩ := exists_nat_gt |t|
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨m₀, fun m hm ↦ ?_⟩)
      have ht_lt : |t| < ((m + 1 : ℕ) : ℝ) :=
        hm₀.trans_le (by exact_mod_cast Nat.le_succ_of_le hm)
      have hxAm : ((-((m + 1 : ℕ) : ℝ) : EReal) < uLim x ∧
          uLim x < (((m + 1 : ℕ) : ℝ) : EReal)) := by
        rw [hu]
        exact ⟨EReal.coe_lt_coe_iff.mpr (abs_lt.mp ht_lt).1,
          EReal.coe_lt_coe_iff.mpr (abs_lt.mp ht_lt).2⟩
      exact (heq m hxAm).symm
  have hgradULim_asm : AEStronglyMeasurable gradULim (volume.restrict Ω) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun m ↦ (hasWeakDirichletGrad_iff.mp (ht_hw _ (by positivity))).2.2.1.aestronglyMeasurable)
      hgradULim_ae_tend_nat
  have hstrict : ∀ k : ℝ, 0 < k → gradTruncLim k =ᵐ[volume.restrict Ω]
      fun x ↦ if ((-k : ℝ) : EReal) < uLim x ∧ uLim x < (k : EReal)
        then gradULim x else 0 := fun k hk ↦ by
    obtain ⟨m, hm⟩ := exists_nat_gt k
    have hkM_lt : k < ((m + 1 : ℕ) : ℝ) := hm.trans_le (by exact_mod_cast Nat.le_succ m)
    filter_upwards [trunc_grad_consistency_ae hp1 hΩ hΩb ht_hw ht_ae hk hkM_lt.le,
      hgradULim_eq_nat m] with x hc heq
    rw [hc]
    split_ifs with hst
    · exact heq ⟨(EReal.coe_lt_coe_iff.mpr (by linarith)).trans hst.1,
        hst.2.trans (EReal.coe_lt_coe_iff.mpr hkM_lt)⟩
    · rfl
  have hnon_strict : ∀ k : ℝ, 0 < k → gradTruncLim k =ᵐ[volume.restrict Ω]
      fun x ↦ if ((-k : ℝ) : EReal) ≤ uLim x ∧ uLim x ≤ (k : EReal)
        then gradULim x else 0 := fun k hk ↦ by
    obtain ⟨m, hm⟩ := exists_nat_gt k
    have hkM : k < ((m + 1 : ℕ) : ℝ) := hm.trans_le (by exact_mod_cast Nat.le_succ m)
    have hwM := ht_hw _ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))
    have haeM := ht_ae _ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))
    have hlvP := gradient_ae_eq_zero_on_level_set_of_hasWeakDirichletGrad hp1 hΩ hΩb hwM k
    have hlvN := gradient_ae_eq_zero_on_level_set_of_hasWeakDirichletGrad hp1 hΩ hΩb hwM (-k)
    filter_upwards [hstrict k hk, hgradULim_eq_nat m, haeM, hlvP, hlvN] with
      x hst heq hM_ae hP hN
    rw [hst]
    by_cases h1 : ((-k : ℝ) : EReal) < uLim x ∧ uLim x < (k : EReal)
    · simp only [h1, h1.1.le, h1.2.le, and_self, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
      split_ifs with h2
      · rw [← heq ⟨(EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le h2.1,
          h2.2.trans_lt (EReal.coe_lt_coe_iff.mpr hkM)⟩]
        rcases h2.1.eq_or_lt with hL | hL
        · exact (hN (hM_ae.trans (by
            rw [← hL, symmTruncEReal_coe, symmTrunc_def, min_eq_right (by linarith),
              max_eq_right (by linarith)]))).symm
        · rcases h2.2.eq_or_lt with hR | hR
          · exact (hP (hM_ae.trans (by
              rw [hR, symmTruncEReal_coe, symmTrunc_def, min_eq_right (by linarith),
                max_eq_right (by linarith)]))).symm
          · exact absurd ⟨hL, hR⟩ h1
      · rfl
  exact ⟨gradULim, hgradULim_asm, hgradULim_eq_nat, hstrict, hnon_strict⟩

/-- **Boccardo–Murat gradient convergence and flux stability**: given a sequence of
`IsSignedRenormalizedPLaplaceSol` solutions with uniform data bounds `M_data`, extracts a
`GradConvLimit` subsequence with almost-everywhere solution convergence, Boccardo–Murat
almost-everywhere gradient convergence, weak `L^p` truncation-gradient and weak `L^{p'}`
truncation-flux convergence, and Vitali strong `L^r` (`1 ≤ r < N / (N - 1)`) full-flux
convergence. -/
theorem exists_gradConvLimit [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ))
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {fSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    (huSeq : ∀ n, IsSignedRenormalizedPLaplaceSol p Ω (μ₀PosSeq n) (μ₀NegSeq n)
      (μsPosSeq n) (μsNegSeq n) (fSeq n) (gSeq n) (uSeq n))
    {M_data : ℝ} (hM_nn : 0 ≤ M_data)
    (hμsP : ∀ n, (μsPosSeq n Ω).toReal ≤ M_data)
    (hμsN : ∀ n, (μsNegSeq n Ω).toReal ≤ M_data)
    (hTV : ∀ n {ψ : EuclideanSpace ℝ (Fin N) → ℝ} {B : ℝ},
      Measurable ψ → 0 ≤ B → (∀ x, |ψ x| ≤ B) →
      |(∫ x in Ω, ψ x ∂(μ₀PosSeq n)) - (∫ x in Ω, ψ x ∂(μ₀NegSeq n))| ≤
        B * M_data) :
    Nonempty (GradConvLimit p Ω μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq
      fSeq gSeq uSeq huSeq M_data) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < p / (p - 1) := div_pos hp0 (sub_pos.mpr hp1)
  have hq1 : 1 < p / (p - 1) := (one_lt_div (sub_pos.mpr hp1)).mpr (by linarith)
  have hq_conj : (p / (p - 1)) / (p / (p - 1) - 1) = p := conj_conj_eq hp1
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hΩb.measure_lt_top⟩
  obtain ⟨φ₀, uLim, tLim, gradTruncLim, hφ₀, huLim_m, huLim_c, huLim_fin,
      hae_u₀, htLim_spec⟩ :=
    exists_subseq_trunc_weak_compact hp1 hΩ hΩb huSeq hM_nn hμsP hμsN hTV
  let P : ℕ → (ℕ → ℕ) → Prop := fun m ψ ↦
    ∀ᵐ x ∂(volume.restrict Ω),
      Tendsto (fun n ↦ renormGradTrunc (huSeq (φ₀ (ψ n))) ((m + 1 : ℕ) : ℝ) x) atTop
        (𝓝 (gradTruncLim ((m + 1 : ℕ) : ℝ) x))
  have hP_step : ∀ m (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ η, StrictMono η ∧ P m (ψ ∘ η) := fun m ψ hψ ↦ by
    have hk : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    rcases htLim_spec _ hk with ⟨ht_m, _, ht_hw, ht_ae, hg_en, _, hwk_g⟩
    exact exists_gradTrunc_ae_subseq hp1 hΩ hΩb (fun n ↦ huSeq (φ₀ (ψ n))) hM_nn
      (fun n ↦ hμsP (φ₀ (ψ n))) (fun n ↦ hμsN (φ₀ (ψ n)))
      (fun n ↦ hTV (φ₀ (ψ n)))
      (hae_u₀.mono fun x hx ↦ hx.comp hψ.tendsto_atTop) hk ht_m ht_hw ht_ae hg_en
      (fun {F} hF ↦ (hwk_g hF).comp hψ.tendsto_atTop)
  obtain ⟨ψ, hψ, hPψ⟩ := exists_diag_subseq hP_step
    (fun _ {_ _} _ hη hP ↦ hP.mono fun x hx ↦ hx.comp hη.tendsto_atTop)
    (fun m {_} _ hP ↦ hP.mono fun x hx ↦ (tendsto_add_atTop_iff_nat m).mp hx)
  let φ : ℕ → ℕ := φ₀ ∘ ψ
  have hφ : StrictMono φ := hφ₀.comp hψ
  have hae_u : ∀ᵐ x ∂(volume.restrict Ω),
      Tendsto (fun n ↦ uSeq (φ n) x) atTop (𝓝 (uLim x)) :=
    hae_u₀.mono fun x hx ↦ hx.comp hψ.tendsto_atTop
  obtain ⟨gradULim, hgradULim_asm, hgradULim_eq_nat, hgradTruncLim_strict,
      hgradTruncLim_non_strict⟩ :=
    exists_gradULim_of_truncLim hp1 hΩ hΩb huLim_fin
      (fun k hk ↦ (htLim_spec k hk).2.2.1) (fun k hk ↦ (htLim_spec k hk).2.2.2.1)
  have hae_gradU : ∀ᵐ x ∂(volume.restrict Ω),
      Tendsto (fun n ↦ renormGradU (huSeq (φ n)) x) atTop (𝓝 (gradULim x)) := by
    have hgt_all : ∀ᵐ x ∂(volume.restrict Ω), ∀ n m : ℕ,
        renormGradTrunc (huSeq (φ n)) ((m + 1 : ℕ) : ℝ) x =
          if ((-((m + 1 : ℕ) : ℝ) : EReal) < uSeq (φ n) x ∧
              uSeq (φ n) x < (((m + 1 : ℕ) : ℝ) : EReal))
            then renormGradU (huSeq (φ n)) x else 0 :=
      ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun m ↦
        gradTrunc_ae_strict (huSeq (φ n)) hp1 hΩ hΩb (by positivity)
    filter_upwards [huLim_fin, hae_u, ae_all_iff.mpr hPψ,
      ae_all_iff.mpr hgradULim_eq_nat, hgt_all] with x ⟨hbot, htop⟩ hxu hP_x heq_x hgt_x
    cases hu : uLim x with
    | bot => exact absurd hu hbot
    | top => exact absurd hu htop
    | coe t =>
      obtain ⟨m, hm⟩ := exists_nat_gt |t|
      have ht_lt : |t| < ((m + 1 : ℕ) : ℝ) := hm.trans_le (by exact_mod_cast Nat.le_succ m)
      have hxAm : ((-((m + 1 : ℕ) : ℝ) : EReal) < uLim x ∧
          uLim x < (((m + 1 : ℕ) : ℝ) : EReal)) := by
        rw [hu]
        exact ⟨EReal.coe_lt_coe_iff.mpr (abs_lt.mp ht_lt).1,
          EReal.coe_lt_coe_iff.mpr (abs_lt.mp ht_lt).2⟩
      have hev := (hxu.eventually (Ioi_mem_nhds hxAm.1)).and (hxu.eventually (Iio_mem_nhds hxAm.2))
      rw [← heq_x m hxAm]
      refine (hP_x m).congr' (hev.mono fun n ⟨h1, h2⟩ ↦ ?_)
      change renormGradTrunc (huSeq (φ n)) ((m + 1 : ℕ) : ℝ) x = renormGradU (huSeq (φ n)) x
      simp only [hgt_x n m, h1, h2, and_self, ↓reduceIte]
  have hae_gradTrunc : ∀ k : ℝ, 0 < k → ∀ᵐ x ∂(volume.restrict Ω),
      Tendsto (fun n ↦ renormGradTrunc (huSeq (φ n)) k x) atTop (𝓝 (gradTruncLim k x)) :=
    fun k hk ↦ by
      have hgt_n : ∀ᵐ x ∂(volume.restrict Ω), ∀ n : ℕ,
          renormGradTrunc (huSeq (φ n)) k x =
            if ((-k : ℝ) : EReal) < uSeq (φ n) x ∧ uSeq (φ n) x < (k : EReal)
              then renormGradU (huSeq (φ n)) x else 0 :=
        ae_all_iff.mpr fun n ↦ gradTrunc_ae_strict (huSeq (φ n)) hp1 hΩ hΩb hk
      filter_upwards [hae_u, hae_gradU, hgradTruncLim_strict k hk,
        hgradTruncLim_non_strict k hk, hgt_n] with x hxu hxg hst hns hgt
      rw [hst]
      by_cases h1 : ((-k : ℝ) : EReal) < uLim x ∧ uLim x < (k : EReal)
      · simp only [h1, and_self, ↓reduceIte]
        have hev :=
          (hxu.eventually (Ioi_mem_nhds h1.1)).and (hxu.eventually (Iio_mem_nhds h1.2))
        exact hxg.congr' (hev.mono fun n ⟨hL, hR⟩ ↦ by
          simp only [hgt n, hL, hR, and_self, ↓reduceIte])
      · simp only [h1, ↓reduceIte]
        by_cases h2 : ((-k : ℝ) : EReal) ≤ uLim x ∧ uLim x ≤ (k : EReal)
        · have hg0 : gradULim x = 0 := by
            have := hst.symm.trans hns
            simp only [h1, h2, and_self, ↓reduceIte] at this
            exact this.symm
          rw [hg0] at hxg
          rw [tendsto_zero_iff_norm_tendsto_zero] at hxg ⊢
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hxg
            (fun _ ↦ norm_nonneg _) fun n ↦ ?_
          rw [hgt n]; split_ifs <;> simp [norm_nonneg]
        · have hor : uLim x < ((-k : ℝ) : EReal) ∨ (k : EReal) < uLim x := by
            by_contra h
            push Not at h
            exact h2 h
          have hev : ∀ᶠ n in atTop,
              ¬(((-k : ℝ) : EReal) < uSeq (φ n) x ∧ uSeq (φ n) x < (k : EReal)) := by
            rcases hor with hL | hR
            · exact (hxu.eventually (Iio_mem_nhds hL)).mono fun n hn h ↦ not_lt_of_gt hn h.1
            · exact (hxu.eventually (Ioi_mem_nhds hR)).mono fun n hn h ↦ not_lt_of_gt hn h.2
          exact tendsto_const_nhds.congr'
            (hev.mono fun n hn ↦ by simp only [hgt n, hn, ↓reduceIte])
  have hweak_flux : ∀ k : ℝ, 0 < k →
      ∀ {Φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)},
        MemLp Φ (ENNReal.ofReal p) (volume.restrict Ω) →
        Tendsto (fun n ↦
            ∫ x in Ω, ⟪pLaplaceVec p (renormGradTrunc (huSeq (φ n)) k x), Φ x⟫_ℝ ∂volume)
          atTop (𝓝 (∫ x in Ω, ⟪pLaplaceVec p (gradTruncLim k x), Φ x⟫_ℝ ∂volume)) :=
    fun k hk {Φ} hΦ ↦ by
      have hJp_n : ∀ n, MemLp (fun x ↦ pLaplaceVec p (renormGradTrunc (huSeq (φ n)) k x))
          (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) := fun n ↦
        memLp_pLaplaceVec_of_memLp hp1
          (hasWeakDirichletGrad_iff.mp
            (hasWeakDirichletGrad_renormGradTrunc (huSeq (φ n)) hk)).2.2.1
      have hJp_lim : MemLp (fun x ↦ pLaplaceVec p (gradTruncLim k x))
          (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) :=
        memLp_pLaplaceVec_of_memLp hp1
          (hasWeakDirichletGrad_iff.mp (htLim_spec k hk).2.2.1).2.2.1
      have hJp_bdd : ∀ n, (eLpNorm (fun x ↦ pLaplaceVec p (renormGradTrunc (huSeq (φ n)) k x))
          (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)).toReal ≤
          (k * (3 * M_data)) ^ ((p - 1) / p) := fun n ↦ by
        have heq := eLpNorm_toReal_rpow_eq_integral hq0 (hJp_n n)
        have hint :
            ∫ x in Ω,
                ‖pLaplaceVec p (renormGradTrunc (huSeq (φ n)) k x)‖ ^ (p / (p - 1)) ∂volume =
              ∫ x in Ω, ‖renormGradTrunc (huSeq (φ n)) k x‖ ^ p ∂volume :=
          integral_congr_ae (Eventually.of_forall fun x ↦ by
            dsimp only
            rw [norm_pLaplaceVec hp1, ← Real.rpow_mul (norm_nonneg _),
              mul_div_cancel₀ _ (sub_ne_zero.mpr hp1.ne')])
        have hEn :
            ∫ x in Ω, ‖renormGradTrunc (huSeq (φ n)) k x‖ ^ p ∂volume ≤ k * (3 * M_data) :=
          (integral_norm_gradTrunc_rpow_le (huSeq (φ n)) hp1 hΩ hΩb (hTV (φ n)) hk).trans
            (mul_le_mul_of_nonneg_left (by linarith [hμsP (φ n), hμsN (φ n)]) hk.le)
        rw [hint] at heq
        have hpow := Real.rpow_le_rpow (by positivity) (heq ▸ hEn)
          (by positivity : 0 ≤ (p - 1) / p)
        rwa [← Real.rpow_mul ENNReal.toReal_nonneg,
          div_mul_div_cancel₀ (sub_ne_zero.mpr hp1.ne'), div_self hp0.ne',
          Real.rpow_one] at hpow
      exact tendsto_integral_inner_of_ae_of_bounded_eLpNorm hq1 hJp_n hJp_lim (by positivity)
        hJp_bdd ((hae_gradTrunc k hk).mono fun x hx ↦
          ((continuous_pLaplaceVec hp1).tendsto _).comp hx) (by rw [hq_conj]; exact hΦ)
  have hflux_Lr : ∀ {r : ℝ}, 1 ≤ r → r < (N : ℝ) / ((N : ℝ) - 1) →
      MemLp (fun x ↦ pLaplaceVec p (gradULim x)) (ENNReal.ofReal r) (volume.restrict Ω) ∧
      Tendsto (fun n ↦ eLpNorm
        (fun x ↦ pLaplaceVec p (renormGradU (huSeq (φ n)) x) - pLaplaceVec p (gradULim x))
        (ENNReal.ofReal r) (volume.restrict Ω)) atTop (𝓝 0) := fun {r} hr1 hrN ↦ by
    set r' := (r + (N : ℝ) / ((N : ℝ) - 1)) / 2
    have hrr' : r < r' := by dsimp only [r']; linarith
    have hr'1 : 1 < r' := hr1.trans_lt hrr'
    have hr'N : r' < (N : ℝ) / ((N : ℝ) - 1) := by dsimp only [r']; linarith
    obtain ⟨C_BG, hCBG_nn, hBG⟩ := exists_pLaplaceVec_Lp_bound_of_trunc_bound hp1 hpN hΩ hΩb
      hr'1 hr'N (M := 3 * M_data) (by positivity)
    have hlin_bdd : ∀ n,
        ∫⁻ x in Ω, ‖pLaplaceVec p (renormGradU (huSeq (φ n)) x)‖ₑ ^ r' ∂volume ≤
        ENNReal.ofReal C_BG := fun n ↦ by
      have hEn : ∀ k : ℝ, 0 < k →
          ∫ x in Ω, ‖renormGradTrunc (huSeq (φ n)) k x‖ ^ p ∂volume ≤ k * (3 * M_data) :=
        fun k hk ↦
          (integral_norm_gradTrunc_rpow_le (huSeq (φ n)) hp1 hΩ hΩb (hTV (φ n)) hk).trans
            (mul_le_mul_of_nonneg_left (by linarith [hμsP (φ n), hμsN (φ n)]) hk.le)
      obtain ⟨hmlp, hint⟩ := hBG (huSeq (φ n)).1 (huSeq (φ n)).2.2.2.1
        (aestronglyMeasurable_renormGradU (huSeq (φ n)))
        (fun k hk ↦ ⟨hasWeakDirichletGrad_renormGradTrunc (huSeq (φ n)) hk,
          renormGradTrunc_ae (huSeq (φ n)) hk⟩)
        hEn
      rw [lintegral_enorm_rpow_eq_ofReal_integral (zero_lt_one.trans hr'1) hmlp]
      exact ENNReal.ofReal_le_ofReal hint
    obtain ⟨hmlp_r', ht_r⟩ := tendsto_eLpNorm_of_ae_of_bounded_rpow hr1 hrr'
      (fun n ↦ (continuous_pLaplaceVec hp1).comp_aestronglyMeasurable
        (aestronglyMeasurable_renormGradU (huSeq (φ n))))
      hCBG_nn hlin_bdd
      (hae_gradU.mono fun x hx ↦ ((continuous_pLaplaceVec hp1).tendsto _).comp hx)
    exact ⟨hmlp_r'.mono_exponent (ENNReal.ofReal_le_ofReal hrr'.le), ht_r⟩
  exact ⟨{
    φ := φ
    strictMono_φ := hφ
    uLim := uLim
    gradULim := gradULim
    tLim := tLim
    gradTruncLim := gradTruncLim
    meas_uLim := huLim_m
    zero_compl_uLim := huLim_c
    ae_finite_uLim := huLim_fin
    ae_tendsto_uLim := hae_u
    aestronglyMeasurable_gradULim := hgradULim_asm
    ae_tendsto_gradULim := hae_gradU
    meas_tLim := fun k hk ↦ (htLim_spec k hk).1
    abs_tLim_le := fun {k} hk ↦ (htLim_spec k hk).2.1
    hasWeakDirichletGrad_tLim := fun k hk ↦ (htLim_spec k hk).2.2.1
    tLim_ae := fun k hk ↦ (htLim_spec k hk).2.2.2.1
    gradTruncLim_ae := hgradTruncLim_non_strict
    gradTruncLim_ae_strict := hgradTruncLim_strict
    energy_tLim_le := fun k hk ↦ (htLim_spec k hk).2.2.2.2.1
    tendsto_trunc_Lp := fun k hk ↦ (htLim_spec k hk).2.2.2.2.2.1.comp hψ.tendsto_atTop
    ae_tendsto_gradTrunc := hae_gradTrunc
    tendsto_weak_gradTrunc := fun k hk {F} hF ↦
      ((htLim_spec k hk).2.2.2.2.2.2 hF).comp hψ.tendsto_atTop
    tendsto_weak_fluxTrunc := hweak_flux
    memLp_fluxLim := fun hr1 hrN ↦ (hflux_Lr hr1 hrN).1
    tendsto_flux_Lr := fun hr1 hrN ↦ (hflux_Lr hr1 hrN).2
  }⟩

end GradientConvergence

end TauCeti.PDE
