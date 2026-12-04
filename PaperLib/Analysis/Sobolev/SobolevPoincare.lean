/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Whole-Space Sobolev, Weighted Ball Poincaré, and Periodic Poincaré Inequalities

This module establishes three foundational families of $L^q$ analytic inequalities under standard
Lean axioms:

1. **Frobenius operator-norm bounds and whole-space Sobolev inequalities**:
   operator-norm bounds for Fréchet derivatives on finite-dimensional Euclidean spaces, together
   with first-order ($1 \le q < n$) and iterated second-order ($1 \le q$, $2q < n$) whole-space
   Gagliardo--Nirenberg--Sobolev inequalities on arbitrary finite-dimensional real normed spaces
   equipped with an additive Haar measure.
2. **Weighted ball Poincaré inequalities**:
   $L^q(B_R(x_0), \mu)$ Poincaré inequalities for $C^1$ Banach-valued maps on arbitrary
   finite-dimensional real normed spaces ($1 \le q$) against any bounded measurable probability
   density supported in $B_{r_0}(x_0)$, with right-hand side on $B_{\max(R, r_0)}(x_0)$, together
   with specializations to smooth bump weights and rescaled weights supported inside $B_R(x_0)$
   itself.
3. **Sharp one-dimensional periodic Poincaré inequalities**:
   $L^\infty$ and $L^q$ ($1 \le q$) periodic Poincaré inequalities on $\mathbb{T}_T =
   \mathbb{R}/T\mathbb{Z}$ for arbitrary period $T > 0$ with sharp constant $T / 2$.

## Main declarations

* `PaperLib.Analysis.Sobolev.opNorm_fderiv_le_sqrt_sum_sq`,
  `PaperLib.Analysis.Sobolev.opNorm_fderiv_scalar_le`,
  `PaperLib.Analysis.Sobolev.opNorm_fderiv_euclideanSpace_le`:
  Frobenius operator-norm bounds for Fréchet derivatives on `EuclideanSpace ℝ ι`.
* `PaperLib.Analysis.Sobolev.exists_wholeSpace_sobolev_bound`,
  `PaperLib.Analysis.Sobolev.exists_wholeSpace_sobolev_second_order_bound`,
  `PaperLib.Analysis.Sobolev.exists_wholeSpace_sobolev_fderiv_second_order_bound`:
  first- and second-order whole-space Sobolev inequalities on finite-dimensional real normed spaces.
* `PaperLib.Analysis.Sobolev.exists_ball_poincare_weighted`,
  `PaperLib.Analysis.Sobolev.exists_ball_poincare_weighted_of_le`,
  `PaperLib.Analysis.Sobolev.exists_ball_poincare_contDiffBump`,
  `PaperLib.Analysis.Sobolev.exists_ball_poincare_rescaled_bump`:
  weighted ball Poincaré inequalities on finite-dimensional real normed spaces.
* `PaperLib.Analysis.Sobolev.periodic_deriv`,
  `PaperLib.Analysis.Sobolev.norm_sub_haarIntegral_le_of_periodic`,
  `PaperLib.Analysis.Sobolev.lpNorm_sub_haarIntegral_le_of_periodic`:
  derivative periodicity and sharp $L^\infty$ / $L^q$ periodic Poincaré inequalities on
  `AddCircle T`.
-/

namespace PaperLib.Analysis.Sobolev

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

/-! ### Section 1: Euclidean Operator-Norm Bounds and Whole-Space Sobolev Inequalities -/

section WholeSpaceSobolev

private lemma piLp_finset_sum_apply {α ι 𝕜 : Type*} [RCLike 𝕜]
    (s : Finset α) (g : α → EuclideanSpace 𝕜 ι) (j : ι) :
    (∑ k ∈ s, g k) j = ∑ k ∈ s, g k j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]

private lemma euclideanSpace_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : EuclideanSpace ℝ ι) :
    h = ∑ k : ι, h k • EuclideanSpace.single k (1 : ℝ) := by
  ext i
  rw [piLp_finset_sum_apply]
  simp [EuclideanSpace.single, PiLp.smul_apply]

/-- Frobenius operator-norm bound for a Fréchet derivative on `EuclideanSpace ℝ ι`:
$\|Df(x)\| \le \bigl(\sum_{k \in \iota} \|Df(x)(e_k)\|^2\bigr)^{1/2}$. -/
public theorem opNorm_fderiv_le_sqrt_sum_sq {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : EuclideanSpace ℝ ι → F)
    (x : EuclideanSpace ℝ ι) :
    ‖fderiv ℝ f x‖ ≤
      Real.sqrt (∑ k : ι, ‖fderiv ℝ f x (EuclideanSpace.single k (1 : ℝ))‖ ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun h ↦ ?_
  have hsum_nn : 0 ≤ ∑ k : ι, ‖fderiv ℝ f x (EuclideanSpace.single k (1 : ℝ))‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hval : fderiv ℝ f x h =
      ∑ k : ι, h k • fderiv ℝ f x (EuclideanSpace.single k (1 : ℝ)) := by
    conv_lhs => rw [euclideanSpace_eq_sum_single h]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ map_smul _ _ _
  have hcs : (∑ k : ι, ‖h k‖ * ‖fderiv ℝ f x (EuclideanSpace.single k (1 : ℝ))‖) ^ 2 ≤
      (∑ k : ι, ‖h k‖ ^ 2) *
        ∑ k : ι, ‖fderiv ℝ f x (EuclideanSpace.single k (1 : ℝ))‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun k ↦ ‖h k‖) (fun k ↦ ‖fderiv ℝ f x (EuclideanSpace.single k (1 : ℝ))‖)
  rw [hval, ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg h)),
    mul_pow, Real.sq_sqrt hsum_nn, mul_comm _ (‖h‖ ^ 2), EuclideanSpace.norm_sq_eq]
  calc ‖∑ k : ι, h k • fderiv ℝ f x (EuclideanSpace.single k (1 : ℝ))‖ ^ 2
      ≤ (∑ k : ι, ‖h k • fderiv ℝ f x (EuclideanSpace.single k (1 : ℝ))‖) ^ 2 := by
        gcongr; exact norm_sum_le Finset.univ _
    _ = (∑ k : ι, ‖h k‖ * ‖fderiv ℝ f x (EuclideanSpace.single k (1 : ℝ))‖) ^ 2 := by
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ norm_smul _ _
    _ ≤ (∑ k : ι, ‖h k‖ ^ 2) *
          ∑ k : ι, ‖fderiv ℝ f x (EuclideanSpace.single k (1 : ℝ))‖ ^ 2 := hcs

/-- Operator-norm bound $\|Dp(x)\| \le \|g\|$ for a scalar field
$p : \mathbb{R}^\iota \to \mathbb{K}$ ($\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$) whose
directional derivatives along the standard Euclidean basis equal the entries of
$g \in \mathbb{K}^\iota$. -/
public theorem opNorm_fderiv_scalar_le {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {p : EuclideanSpace ℝ ι → 𝕜} {x : EuclideanSpace ℝ ι} {g : EuclideanSpace 𝕜 ι}
    (hg : ∀ k : ι, fderiv ℝ p x (EuclideanSpace.single k (1 : ℝ)) = g k) :
    ‖fderiv ℝ p x‖ ≤ ‖g‖ := by
  refine (opNorm_fderiv_le_sqrt_sum_sq p x).trans_eq ?_
  have heq : ∑ k : ι, ‖fderiv ℝ p x (EuclideanSpace.single k (1 : ℝ))‖ ^ 2 = ‖g‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [hg k]
  rw [heq, Real.sqrt_sq (norm_nonneg g)]

/-- Operator-norm bound $\|Du(x)\| \le \|A\|$ for a Euclidean-valued field
$u : \mathbb{R}^\iota \to \mathbb{K}^\kappa$ ($\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$) whose
directional derivative coordinates match a reindexed tensor $A \in \mathbb{K}^\tau$ via a bijection
$e : \kappa \times \iota \simeq \tau$. -/
public theorem opNorm_fderiv_euclideanSpace_le {𝕜 : Type*} [RCLike 𝕜]
    {ι κ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype τ] (e : κ × ι ≃ τ)
    {u : EuclideanSpace ℝ ι → EuclideanSpace 𝕜 κ} {x : EuclideanSpace ℝ ι}
    {A : EuclideanSpace 𝕜 τ}
    (hA : ∀ j k, fderiv ℝ u x (EuclideanSpace.single k (1 : ℝ)) j = A (e (j, k))) :
    ‖fderiv ℝ u x‖ ≤ ‖A‖ := by
  refine (opNorm_fderiv_le_sqrt_sum_sq u x).trans_eq ?_
  have heq : ∑ k : ι, ‖fderiv ℝ u x (EuclideanSpace.single k (1 : ℝ))‖ ^ 2 = ‖A‖ ^ 2 := by
    calc ∑ k : ι, ‖fderiv ℝ u x (EuclideanSpace.single k (1 : ℝ))‖ ^ 2
        = ∑ k : ι, ∑ j : κ, ‖A (e (j, k))‖ ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun j _ ↦ by rw [hA j k]
      _ = ∑ j : κ, ∑ k : ι, ‖A (e (j, k))‖ ^ 2 := Finset.sum_comm
      _ = ∑ p : κ × ι, ‖A (e p)‖ ^ 2 :=
          (Fintype.sum_prod_type (fun p : κ × ι ↦ ‖A (e p)‖ ^ 2)).symm
      _ = ∑ t : τ, ‖A t‖ ^ 2 :=
          Fintype.sum_equiv e (fun p ↦ ‖A (e p)‖ ^ 2) (fun t ↦ ‖A t‖ ^ 2) fun _ ↦ rfl
      _ = ‖A‖ ^ 2 := (EuclideanSpace.norm_sq_eq A).symm
  rw [heq, Real.sqrt_sq (norm_nonneg A)]

/-- **Whole-space Gagliardo--Nirenberg--Sobolev inequality** on an arbitrary finite-dimensional
real normed space $E$ of dimension $n = \dim_{\mathbb{R}} E$ with additive Haar measure $\mu$ and
finite-dimensional real Banach codomain $F$: for $1 \le q < n$,
$\|u\|_{L^{nq/(n-q)}(\mu)} \le C \|Du\|_{L^q(\mu)}$. -/
public theorem exists_wholeSpace_sobolev_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {q : ℝ} (hq1 : 1 ≤ q) (hqn : q < Module.finrank ℝ E) :
    let n : ℝ := Module.finrank ℝ E
    ∃ C : ℝ, 0 < C ∧
      ∀ u : E → F, ContDiff ℝ 1 u →
        MemLp u (ENNReal.ofReal q) μ →
        MemLp (fderiv ℝ u) (ENNReal.ofReal q) μ →
        MemLp u (ENNReal.ofReal (n * q / (n - q))) μ ∧
        lpNorm u (ENNReal.ofReal (n * q / (n - q))) μ ≤
          C * lpNorm (fderiv ℝ u) (ENNReal.ofReal q) μ := by
  dsimp only
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hq0 : 0 < q := by linarith
  have hnq : 0 < n - q := by linarith
  have hn0 : 0 < n := by linarith
  let p : ℝ≥0 := Real.toNNReal q
  let p' : ℝ≥0 := Real.toNNReal (n * q / (n - q))
  have hp_val : (p : ℝ) = q := Real.coe_toNNReal q hq0.le
  have hp'_val : (p' : ℝ) = n * q / (n - q) :=
    Real.coe_toNNReal _ (div_nonneg (by positivity) hnq.le)
  have hp_coe : ENNReal.ofReal q = (p : ℝ≥0∞) := rfl
  have hp'_coe : ENNReal.ofReal (n * q / (n - q)) = (p' : ℝ≥0∞) := rfl
  have hp1 : (1 : ℝ≥0) ≤ p := by exact_mod_cast (by rwa [hp_val] : (1 : ℝ) ≤ p)
  have hnp : (p : ℝ) < Module.finrank ℝ E := by rw [hp_val]; exact hqn
  have hp'eq : (p' : ℝ)⁻¹ = (p : ℝ)⁻¹ - (Module.finrank ℝ E : ℝ)⁻¹ := by
    rw [hp_val, hp'_val]
    change (n * q / (n - q))⁻¹ = q⁻¹ - n⁻¹
    field_simp [hq0.ne', hnq.ne', hn0.ne']
  let C : ℝ := max 1 (SNormLESNormFDerivOfEqConst F μ p)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, fun u hu hmem hdmem ↦ ?_⟩
  rw [hp_coe] at hmem hdmem
  have hmem' : MemLp u p' μ :=
    memLp_of_contDiff_of_memLp_fderiv μ hu hmem hdmem hp1 hnp hp'eq
  have hle := eLpNorm_le_eLpNorm_fderiv_of_eq_of_memLp μ hu hmem hp1 hnp hp'eq
  refine ⟨by rwa [hp'_coe], ?_⟩
  rw [hp'_coe, hp_coe]
  have hfin_rhs :
      (SNormLESNormFDerivOfEqConst F μ p : ℝ≥0∞) * eLpNorm (fderiv ℝ u) p μ < ⊤ :=
    ENNReal.mul_lt_top ENNReal.coe_lt_top hdmem.eLpNorm_lt_top
  have htr := ENNReal.toReal_mono hfin_rhs.ne hle
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at htr
  exact htr.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg)

/-- **Iterated second-order whole-space Sobolev inequality** on an arbitrary finite-dimensional real
normed space $E$ of dimension $n = \dim_{\mathbb{R}} E$ with additive Haar measure $\mu$: for
$1 \le q$ and $2q < n$, any $C^1$ fields $u : E \to F$, $Du : E \to G$ with dominating field
$D^2 u : E \to H$ satisfy $\|u\|_{L^{nq/(n-2q)}(\mu)} \le C \|D^2 u\|_{L^q(\mu)}$. -/
public theorem exists_wholeSpace_sobolev_second_order_bound
    {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup H]
    {q : ℝ} (hq1 : 1 ≤ q) (hqn : 2 * q < Module.finrank ℝ E) :
    let n : ℝ := Module.finrank ℝ E
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : E → F) (Du : E → G) (D2u : E → H),
        ContDiff ℝ 1 u → ContDiff ℝ 1 Du →
        (∀ x, ‖fderiv ℝ u x‖ ≤ ‖Du x‖) →
        (∀ x, ‖fderiv ℝ Du x‖ ≤ ‖D2u x‖) →
        MemLp u (ENNReal.ofReal q) μ →
        MemLp Du (ENNReal.ofReal q) μ →
        MemLp D2u (ENNReal.ofReal q) μ →
        MemLp u (ENNReal.ofReal (n * q / (n - 2 * q))) μ ∧
        lpNorm u (ENNReal.ofReal (n * q / (n - 2 * q))) μ ≤
          C * lpNorm D2u (ENNReal.ofReal q) μ := by
  dsimp only
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hqn1 : q < Module.finrank ℝ E := by linarith
  have hnq : 0 < n - q := by linarith
  have hn2q : 0 < n - 2 * q := by linarith
  set q₁ : ℝ := n * q / (n - q)
  have hq₁1 : 1 ≤ q₁ := by
    rw [le_div_iff₀ hnq]
    nlinarith
  have hq₁n : q₁ < Module.finrank ℝ E := by
    change n * q / (n - q) < n
    rw [div_lt_iff₀ hnq]
    nlinarith
  have hq₂ : n * q₁ / (n - q₁) = n * q / (n - 2 * q) := by
    have h1 : n - q₁ ≠ 0 := by linarith [hq₁n]
    dsimp only [q₁]
    field_simp [hnq.ne', hn2q.ne', h1]
    ring
  obtain ⟨C1, hC1, hsob_u1⟩ := exists_wholeSpace_sobolev_bound (F := F) μ hq1 hqn1
  obtain ⟨C2, hC2, hsob_du1⟩ := exists_wholeSpace_sobolev_bound (F := G) μ hq1 hqn1
  obtain ⟨C3, hC3, hsob_u2⟩ := exists_wholeSpace_sobolev_bound (F := F) μ hq₁1 hq₁n
  refine ⟨C3 * C2, mul_pos hC3 hC2, fun u Du D2u hu hDu hfu hfDu hmu hmDu hmD2u ↦ ?_⟩
  have hcont_fu : Continuous (fderiv ℝ u) := (contDiff_one_iff_fderiv.1 hu).2
  have hcont_fDu : Continuous (fderiv ℝ Du) := (contDiff_one_iff_fderiv.1 hDu).2
  have hmfu_q : MemLp (fderiv ℝ u) (ENNReal.ofReal q) μ :=
    hmDu.mono hcont_fu.aestronglyMeasurable (Eventually.of_forall hfu)
  have hmfDu_q : MemLp (fderiv ℝ Du) (ENNReal.ofReal q) μ :=
    hmD2u.mono hcont_fDu.aestronglyMeasurable (Eventually.of_forall hfDu)
  have hmu1 : MemLp u (ENNReal.ofReal q₁) μ := (hsob_u1 u hu hmu hmfu_q).1
  have ⟨hmDu1, hDu1_le⟩ := hsob_du1 Du hDu hmDu hmfDu_q
  have hmfu1 : MemLp (fderiv ℝ u) (ENNReal.ofReal q₁) μ :=
    hmDu1.mono hcont_fu.aestronglyMeasurable (Eventually.of_forall hfu)
  have ⟨hmu2, hu2_le⟩ := hsob_u2 u hu hmu1 hmfu1
  rw [hq₂] at hmu2 hu2_le
  refine ⟨hmu2, ?_⟩
  have hfu1_le : lpNorm (fderiv ℝ u) (ENNReal.ofReal q₁) μ ≤ lpNorm Du (ENNReal.ofReal q₁) μ :=
    ENNReal.toReal_mono hmDu1.eLpNorm_lt_top.ne
      (eLpNorm_mono hcont_fu.aestronglyMeasurable fun x ↦ hfu x)
  have hfDu_le : lpNorm (fderiv ℝ Du) (ENNReal.ofReal q) μ ≤ lpNorm D2u (ENNReal.ofReal q) μ :=
    ENNReal.toReal_mono hmD2u.eLpNorm_lt_top.ne
      (eLpNorm_mono hcont_fDu.aestronglyMeasurable fun x ↦ hfDu x)
  calc lpNorm u (ENNReal.ofReal (n * q / (n - 2 * q))) μ
      ≤ C3 * lpNorm (fderiv ℝ u) (ENNReal.ofReal q₁) μ := hu2_le
    _ ≤ C3 * lpNorm Du (ENNReal.ofReal q₁) μ := mul_le_mul_of_nonneg_left hfu1_le hC3.le
    _ ≤ C3 * (C2 * lpNorm (fderiv ℝ Du) (ENNReal.ofReal q) μ) :=
        mul_le_mul_of_nonneg_left hDu1_le hC3.le
    _ ≤ C3 * (C2 * lpNorm D2u (ENNReal.ofReal q) μ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfDu_le hC2.le) hC3.le
    _ = (C3 * C2) * lpNorm D2u (ENNReal.ofReal q) μ := by ring

/-- **Second-order whole-space Sobolev inequality for $C^2$ maps**: for $1 \le q$ and
$2q < \dim_{\mathbb{R}} E$, $\|u\|_{L^{nq/(n-2q)}(\mu)} \le C \|D^2 u\|_{L^q(\mu)}$ where
$D^2 u = D(Du)$. -/
public theorem exists_wholeSpace_sobolev_fderiv_second_order_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {q : ℝ} (hq1 : 1 ≤ q) (hqn : 2 * q < Module.finrank ℝ E) :
    let n : ℝ := Module.finrank ℝ E
    ∃ C : ℝ, 0 < C ∧
      ∀ u : E → F, ContDiff ℝ 2 u →
        MemLp u (ENNReal.ofReal q) μ →
        MemLp (fderiv ℝ u) (ENNReal.ofReal q) μ →
        MemLp (fderiv ℝ (fderiv ℝ u)) (ENNReal.ofReal q) μ →
        MemLp u (ENNReal.ofReal (n * q / (n - 2 * q))) μ ∧
        lpNorm u (ENNReal.ofReal (n * q / (n - 2 * q))) μ ≤
          C * lpNorm (fderiv ℝ (fderiv ℝ u)) (ENNReal.ofReal q) μ := by
  dsimp only
  obtain ⟨C, hC_pos, hbound⟩ :=
    exists_wholeSpace_sobolev_second_order_bound
      (F := F) (G := E →L[ℝ] F) (H := E →L[ℝ] E →L[ℝ] F) μ hq1 hqn
  refine ⟨C, hC_pos, fun u hu hmu hmdu hmd2u ↦ ?_⟩
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hdu1 : ContDiff ℝ 1 (fderiv ℝ u) := (contDiff_succ_iff_fderiv (n := 1)).1 hu |>.2.2
  exact hbound u (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u)) hu1 hdu1
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hmu hmdu hmd2u

end WholeSpaceSobolev

/-! ### Section 2: Weighted Ball Poincaré Inequalities -/

section WeightedBallPoincare

private lemma lintegral_comp_smul_add_haar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (g : E → ℝ≥0∞) (hg : Measurable g) {c : ℝ} (hc : 0 < c) (a : E) :
    ∫⁻ x : E, g (c • x + a) ∂μ =
      ENNReal.ofReal (c ^ Module.finrank ℝ E)⁻¹ * ∫⁻ z : E, g z ∂μ := by
  let e : E ≃ᵐ E := (Homeomorph.smul (Units.mk0 c hc.ne')).toMeasurableEquiv
  have h1 : ∫⁻ x : E, g (c • x + a) ∂μ = ∫⁻ y : E, g (y + a) ∂Measure.map e μ :=
    (lintegral_map (hg.comp (measurable_id.add_const a)) e.measurable).symm
  have hmap : Measure.map e μ = ENNReal.ofReal |(c ^ Module.finrank ℝ E)⁻¹| • μ :=
    Measure.map_addHaar_smul μ hc.ne'
  rw [h1, hmap, abs_of_nonneg (inv_nonneg.2 (pow_nonneg hc.le _)),
    lintegral_smul_measure, lintegral_add_right_eq_self g a]
  rfl

/-- **Weighted ball Poincaré inequality** on an arbitrary finite-dimensional real normed space $E$
with additive Haar measure $\mu$ ($1 \le q$, $r_0 > 0$, $R > 0$): subtracting the weighted average
$c = \int_E \eta(y) w(y)\,d\mu(y)$ against any bounded measurable probability density $\eta$
supported in $B_{r_0}(x_0)$ gives an $L^q(B_R(x_0), \mu)$ bound in terms of
$\|Dw\|_{L^q(B_{\max(R, r_0)}(x_0), \mu)}$. -/
public theorem exists_ball_poincare_weighted
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {x₀ : E} {r₀ R M q : ℝ} (hr₀ : 0 < r₀) (hR : 0 < R) (hq : 1 ≤ q)
    {η : E → ℝ} (hη_meas : Measurable η) (hη_nn : ∀ y, 0 ≤ η y)
    (hη_supp : ∀ y, y ∉ Metric.ball x₀ r₀ → η y = 0)
    (hη_le : ∀ y, η y ≤ M) (hη_int : ∫ y, η y ∂μ = 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ w : E → F, ContDiff ℝ 1 w →
        let c : F := ∫ y : E, η y • w y ∂μ
        lpNorm (fun x ↦ w x - c) (ENNReal.ofReal q) (μ.restrict (Metric.ball x₀ R)) ≤
          C * lpNorm (fderiv ℝ w) (ENNReal.ofReal q)
            (μ.restrict (Metric.ball x₀ (max R r₀))) := by
  have hq0 : 0 < q := by linarith
  have hM_nn : 0 ≤ M := (hη_nn x₀).trans (hη_le x₀)
  set n : ℕ := Module.finrank ℝ E
  set R' : ℝ := max R r₀
  set μ₁ : Measure E := μ.restrict (Metric.ball x₀ r₀)
  set μI : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  set μ₀ : Measure (E × ℝ) := μ₁.prod μI
  have hvolr_lt : μ (Metric.ball x₀ r₀) < ⊤ := measure_ball_lt_top
  have hvolR_lt : μ (Metric.ball x₀ R) < ⊤ := measure_ball_lt_top
  have hvolR'_lt : μ (Metric.ball x₀ R') < ⊤ := measure_ball_lt_top
  have hμ₀_univ : μ₀ Set.univ = μ (Metric.ball x₀ r₀) := by
    rw [← Set.univ_prod_univ, Measure.prod_prod]
    simp [μ₁, μI]
  set Vr : ℝ := (μ (Metric.ball x₀ r₀)).toReal
  set VR : ℝ := (μ (Metric.ball x₀ R)).toReal
  have hVr_nn : 0 ≤ Vr := ENNReal.toReal_nonneg
  have hVR_nn : 0 ≤ VR := ENNReal.toReal_nonneg
  have hη_integrable : Integrable η μ := by
    refine ⟨hη_meas.aestronglyMeasurable, ?_⟩
    have hle : ∫⁻ y, ‖η y‖ₑ ∂μ ≤ ENNReal.ofReal M * μ (Metric.ball x₀ r₀) := by
      calc ∫⁻ y, ‖η y‖ₑ ∂μ
          = ∫⁻ y in Metric.ball x₀ r₀, ‖η y‖ₑ ∂μ := by
            rw [← lintegral_indicator measurableSet_ball]
            refine lintegral_congr fun y ↦ ?_
            by_cases hy : y ∈ Metric.ball x₀ r₀
            · rw [Set.indicator_of_mem hy]
            · rw [Set.indicator_of_notMem hy, hη_supp y hy, eNorm_zero]
        _ ≤ ∫⁻ _ in Metric.ball x₀ r₀, ENNReal.ofReal M ∂μ :=
            setLIntegral_mono_ae' measurableSet_ball (Eventually.of_forall fun y _ ↦ by
              rw [Real.eNorm_of_nonneg (hη_nn y)]
              exact ENNReal.ofReal_le_ofReal (hη_le y))
        _ = ENNReal.ofReal M * μ (Metric.ball x₀ r₀) := by rw [setLIntegral_const]
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvolr_lt)
  let K : ℝ := M * (R + r₀) * (Vr ^ (1 - 1 / q)) * (((2 : ℝ) ^ n / 2) * (VR + Vr)) ^ (1 / q)
  let C : ℝ := max 1 K
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, fun w hw ↦ ?_⟩
  dsimp only
  set c : F := ∫ y : E, η y • w y ∂μ
  have hw_cont : Continuous w := hw.continuous
  have hdw_cont : Continuous (fderiv ℝ w) := (contDiff_one_iff_fderiv.1 hw).2
  have hdiff_int : Integrable (fun y : E ↦ η y • w y) μ := by
    obtain ⟨Bw, hBw⟩ :=
      (isCompact_closedBall x₀ r₀).exists_bound_of_continuousOn hw_cont.continuousOn
    refine ⟨hη_meas.aestronglyMeasurable.smul hw_cont.aestronglyMeasurable, ?_⟩
    have hle : ∫⁻ y, ‖η y • w y‖ₑ ∂μ ≤
        ENNReal.ofReal (M * max 0 Bw) * μ (Metric.ball x₀ r₀) := by
      calc ∫⁻ y, ‖η y • w y‖ₑ ∂μ
          = ∫⁻ y in Metric.ball x₀ r₀, ‖η y • w y‖ₑ ∂μ := by
            rw [← lintegral_indicator measurableSet_ball]
            refine lintegral_congr fun y ↦ ?_
            by_cases hy : y ∈ Metric.ball x₀ r₀
            · rw [Set.indicator_of_mem hy]
            · rw [Set.indicator_of_notMem hy, hη_supp y hy, zero_smul, eNorm_zero]
        _ ≤ ∫⁻ _ in Metric.ball x₀ r₀, ENNReal.ofReal (M * max 0 Bw) ∂μ :=
            setLIntegral_mono_ae' measurableSet_ball (Eventually.of_forall fun y hy ↦ by
              rw [eNorm_smul, Real.eNorm_of_nonneg (hη_nn y), ← ofReal_norm,
                ENNReal.ofReal_mul hM_nn]
              exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hη_le y))
                (ENNReal.ofReal_le_ofReal ((hBw y (Metric.ball_subset_closedBall hy)).trans
                  (le_max_right 0 Bw))))
        _ = ENNReal.ofReal (M * max 0 Bw) * μ (Metric.ball x₀ r₀) := by rw [setLIntegral_const]
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvolr_lt)
  -- Step 1: pointwise FTC estimate on `B_R(x₀)`
  let g : E → ℝ≥0∞ := Set.indicator (Metric.ball x₀ R') (fun z ↦ ‖fderiv ℝ w z‖ₑ)
  have hg_meas : Measurable g := hdw_cont.eNorm.measurable.indicator measurableSet_ball
  have hpt_enorm : ∀ x ∈ Metric.ball x₀ R,
      ‖w x - c‖ₑ ≤ ENNReal.ofReal (M * (R + r₀)) *
        ∫⁻ p : E × ℝ, g ((1 - p.2) • p.1 + p.2 • x) ∂μ₀ := by
    intro x hx
    have hx_norm : ‖x - x₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hsub_eq : w x - c = ∫ y : E, η y • (w x - w y) ∂μ := by
      have h1 : (∫ y : E, η y • w x ∂μ) = w x := by
        rw [integral_smul_const, hη_int, one_smul]
      conv_lhs => rw [← h1]
      have h2 := integral_sub (hη_integrable.smul_const (w x)) hdiff_int
      rw [← h2]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [smul_sub]
    have hnorm_diff : ∀ y ∈ Metric.ball x₀ r₀,
        ‖w x - w y‖ ≤
          (R + r₀) * ∫ s in Set.Ioc (0 : ℝ) 1, ‖fderiv ℝ w ((1 - s) • y + s • x)‖ := by
      intro y hy
      have hy_norm : ‖y - x₀‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      let γ : ℝ → E := fun s ↦ (1 - s) • y + s • x
      have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (x - y) s := fun s ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) • y) ((-1 : ℝ) • y) s :=
          ((hasDerivAt_id s).const_sub 1).smul_const y
        have h2 : HasDerivAt (fun t : ℝ ↦ t • x) ((1 : ℝ) • x) s :=
          (hasDerivAt_id s).smul_const x
        convert h1.add h2 using 1
        rw [neg_one_smul, one_smul, add_comm, sub_eq_add_neg]
      have hcomp_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (w ∘ γ) (fderiv ℝ w (γ s) (x - y)) s := fun s _ ↦
        (hw.differentiable one_ne_zero (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)
      have hcont_seg : Continuous (fun s : ℝ ↦ fderiv ℝ w (γ s) (x - y)) :=
        (hdw_cont.comp (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))).clm_apply continuous_const
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp_deriv
        (hcont_seg.intervalIntegrable 0 1)
      have hγ0 : (w ∘ γ) 0 = w y := by simp [γ]
      have hγ1 : (w ∘ γ) 1 = w x := by simp [γ]
      rw [hγ1, hγ0, intervalIntegral.integral_of_le zero_le_one] at hftc
      rw [← hftc]
      calc ‖∫ s in Set.Ioc (0 : ℝ) 1, fderiv ℝ w (γ s) (x - y)‖
          ≤ ∫ s in Set.Ioc (0 : ℝ) 1, ‖fderiv ℝ w (γ s) (x - y)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ s in Set.Ioc (0 : ℝ) 1, (R + r₀) * ‖fderiv ℝ w (γ s)‖ := by
            refine setIntegral_mono_on hcont_seg.norm.integrableOn_Ioc
              (continuous_const.mul (hdw_cont.norm.comp
                (((continuous_const.sub continuous_id).smul continuous_const).add
                  (continuous_id.smul continuous_const)))).integrableOn_Ioc
              measurableSet_Ioc fun s _ ↦ ?_
            calc ‖fderiv ℝ w (γ s) (x - y)‖
                ≤ ‖fderiv ℝ w (γ s)‖ * ‖x - y‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ ‖fderiv ℝ w (γ s)‖ * (R + r₀) := by
                  gcongr
                  calc ‖x - y‖ = ‖(x - x₀) - (y - x₀)‖ := by abel_nf
                    _ ≤ ‖x - x₀‖ + ‖y - x₀‖ := norm_sub_le _ _
                    _ ≤ R + r₀ := by linarith
              _ = (R + r₀) * ‖fderiv ℝ w (γ s)‖ := mul_comm _ _
        _ = (R + r₀) * ∫ s in Set.Ioc (0 : ℝ) 1, ‖fderiv ℝ w (γ s)‖ :=
            integral_const_mul _ _
    have hnorm_w : ‖w x - c‖ₑ ≤ ∫⁻ y : E, ‖η y • (w x - w y)‖ₑ ∂μ := by
      rw [hsub_eq]
      exact eNorm_integral_le_lintegral_eNorm _
    refine hnorm_w.trans ?_
    have hsupp : ∫⁻ y : E, ‖η y • (w x - w y)‖ₑ ∂μ =
        ∫⁻ y in Metric.ball x₀ r₀, ‖η y • (w x - w y)‖ₑ ∂μ := by
      rw [← lintegral_indicator measurableSet_ball]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ Metric.ball x₀ r₀
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy, hη_supp y hy, zero_smul, eNorm_zero]
    have hmg_p : Measurable (fun p : E × ℝ ↦ g ((1 - p.2) • p.1 + p.2 • x)) :=
      hg_meas.comp (((measurable_const.sub measurable_snd).smul measurable_fst).add
        (measurable_snd.smul measurable_const))
    have hmul_p : Measurable (fun p : E × ℝ ↦
        ENNReal.ofReal (M * (R + r₀)) * g ((1 - p.2) • p.1 + p.2 • x)) :=
      measurable_const.mul hmg_p
    rw [hsupp, ← lintegral_const_mul _ hmg_p, lintegral_prod _ hmul_p.aemeasurable]
    refine setLIntegral_mono_ae' measurableSet_ball (Eventually.of_forall fun y hy ↦ ?_)
    have hy_norm : ‖y - x₀‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hseg_mem : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
        (1 - s) • y + s • x ∈ Metric.ball x₀ R' := by
      intro s hs
      rw [Metric.mem_ball, dist_eq_norm]
      have h1s : 0 ≤ 1 - s := sub_nonneg.2 hs.2
      have hdiff_eq : (1 - s) • y + s • x - x₀ = (1 - s) • (y - x₀) + s • (x - x₀) := by
        rw [smul_sub, smul_sub]
        have hsum : (1 - s) • x₀ + s • x₀ = x₀ := by
          rw [← add_smul, sub_add_cancel, one_smul]
        calc (1 - s) • y + s • x - x₀
            = (1 - s) • y + s • x - ((1 - s) • x₀ + s • x₀) := by rw [hsum]
          _ = ((1 - s) • y - (1 - s) • x₀) + (s • x - s • x₀) := by abel
      calc ‖(1 - s) • y + s • x - x₀‖
          = ‖(1 - s) • (y - x₀) + s • (x - x₀)‖ := by rw [hdiff_eq]
        _ ≤ ‖(1 - s) • (y - x₀)‖ + ‖s • (x - x₀)‖ := norm_add_le _ _
        _ = (1 - s) * ‖y - x₀‖ + s * ‖x - x₀‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg h1s, Real.norm_of_nonneg hs.1.le]
        _ < (1 - s) * r₀ + s * R := by
            have h1 : (1 - s) * ‖y - x₀‖ ≤ (1 - s) * r₀ :=
              mul_le_mul_of_nonneg_left hy_norm.le h1s
            have h2 : s * ‖x - x₀‖ < s * R := mul_lt_mul_of_pos_left hx_norm hs.1
            linarith
        _ ≤ (1 - s) * R' + s * R' := by
            have h1 : (1 - s) * r₀ ≤ (1 - s) * R' :=
              mul_le_mul_of_nonneg_left (le_max_right R r₀) h1s
            have h2 : s * R ≤ s * R' :=
              mul_le_mul_of_nonneg_left (le_max_left R r₀) hs.1.le
            linarith
        _ = R' := by ring
    have hcont_s : Continuous (fun s : ℝ ↦ ‖fderiv ℝ w ((1 - s) • y + s • x)‖) :=
      hdw_cont.norm.comp (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
    have hint_eq : ENNReal.ofReal (∫ s in Set.Ioc (0 : ℝ) 1,
        ‖fderiv ℝ w ((1 - s) • y + s • x)‖) =
        ∫⁻ s : ℝ, g ((1 - s) • y + s • x) ∂μI := by
      rw [ofReal_integral_eq_lintegral_ofReal hcont_s.integrableOn_Ioc
        (Eventually.of_forall fun s ↦ norm_nonneg _)]
      refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      dsimp only [g]
      rw [ofReal_norm, Set.indicator_of_mem (hseg_mem s hs)]
    have hmg_s : Measurable (fun s : ℝ ↦ g ((1 - s) • y + s • x)) :=
      hg_meas.comp (((measurable_const.sub measurable_id).smul measurable_const).add
        (measurable_id.smul measurable_const))
    rw [eNorm_smul, Real.eNorm_of_nonneg (hη_nn y),
      lintegral_const_mul _ hmg_s, ENNReal.ofReal_mul hM_nn, mul_assoc]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (hη_le y)) ?_
    rw [← hint_eq, ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hnorm_diff y hy)
  -- Step 2: Hölder on `μ₀` for each `x ∈ B_R(x₀)` (covering both `q = 1` and `1 < q`)
  have hpt_pow : ∀ x ∈ Metric.ball x₀ R,
      ‖w x - c‖ₑ ^ q ≤ ENNReal.ofReal ((M * (R + r₀)) ^ q) *
        (μ (Metric.ball x₀ r₀)) ^ (q - 1) *
        ∫⁻ p : E × ℝ, (g ((1 - p.2) • p.1 + p.2 • x)) ^ q ∂μ₀ := by
    intro x hx
    rcases eq_or_lt_of_le hq with rfl | hq1_lt
    · simpa only [Real.rpow_one, sub_self, ENNReal.rpow_zero, mul_one, ENNReal.rpow_one] using
        hpt_enorm x hx
    · have hq' : q.HolderConjugate (q / (q - 1)) := by
        refine Real.holderConjugate_iff.2 ⟨hq1_lt, ?_⟩
        field_simp [hq0.ne', (show q - 1 ≠ 0 by linarith)]
        ring
      have hgm : Measurable (fun p : E × ℝ ↦ g ((1 - p.2) • p.1 + p.2 • x)) :=
        hg_meas.comp (((measurable_const.sub measurable_snd).smul measurable_fst).add
          (measurable_snd.smul measurable_const))
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ₀ hq' hgm.aemeasurable
        (aemeasurable_const (b := (1 : ℝ≥0∞)))
      simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul,
        hμ₀_univ] at hhold
      have hq_exp : (1 / (q / (q - 1))) * q = q - 1 := by
        field_simp [hq0.ne', (show q - 1 ≠ 0 by linarith)]
      calc ‖w x - c‖ₑ ^ q
          ≤ (ENNReal.ofReal (M * (R + r₀)) *
              ∫⁻ p : E × ℝ, g ((1 - p.2) • p.1 + p.2 • x) ∂μ₀) ^ q :=
            ENNReal.rpow_le_rpow (hpt_enorm x hx) hq0.le
        _ = ENNReal.ofReal ((M * (R + r₀)) ^ q) *
              (∫⁻ p : E × ℝ, g ((1 - p.2) • p.1 + p.2 • x) ∂μ₀) ^ q := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
              ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le]
        _ ≤ ENNReal.ofReal ((M * (R + r₀)) ^ q) *
              ((∫⁻ p : E × ℝ, g ((1 - p.2) • p.1 + p.2 • x) ^ q ∂μ₀) ^ (1 / q) *
                μ (Metric.ball x₀ r₀) ^ (1 / (q / (q - 1)))) ^ q :=
            mul_le_mul_right (ENNReal.rpow_le_rpow hhold hq0.le) _
        _ = ENNReal.ofReal ((M * (R + r₀)) ^ q) *
              (μ (Metric.ball x₀ r₀)) ^ (q - 1) *
              ∫⁻ p : E × ℝ, (g ((1 - p.2) • p.1 + p.2 • x)) ^ q ∂μ₀ := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
              one_div_mul_cancel hq0.ne', ENNReal.rpow_one, hq_exp]
            ring
  -- Step 3: Integrate over `x ∈ B_R(x₀)`, split `s ∈ (0, 1/2]` vs `(1/2, 1]`, change variables
  let gq : E → ℝ≥0∞ := fun z ↦ (g z) ^ q
  have hgq_meas : Measurable gq := hg_meas.pow_const q
  have htriple : ∫⁻ x in Metric.ball x₀ R,
        ∫⁻ p : E × ℝ, gq ((1 - p.2) • p.1 + p.2 • x) ∂μ₀ ∂μ ≤
      ENNReal.ofReal (((2 : ℝ) ^ n / 2) * (VR + Vr)) * ∫⁻ z : E, gq z ∂μ := by
    have hswap1 : ∫⁻ x in Metric.ball x₀ R,
          ∫⁻ p : E × ℝ, gq ((1 - p.2) • p.1 + p.2 • x) ∂μ₀ ∂μ =
        ∫⁻ s in Set.Ioc (0 : ℝ) 1, ∫⁻ x in Metric.ball x₀ R,
          ∫⁻ y in Metric.ball x₀ r₀, gq ((1 - s) • y + s • x) ∂μ ∂μ := by
      have h1 : ∀ x : E,
          ∫⁻ p : E × ℝ, gq ((1 - p.2) • p.1 + p.2 • x) ∂μ₀ =
            ∫⁻ s in Set.Ioc (0 : ℝ) 1, ∫⁻ y in Metric.ball x₀ r₀,
              gq ((1 - s) • y + s • x) ∂μ := fun x ↦
        lintegral_prod_symm _ (hgq_meas.comp (((measurable_const.sub measurable_snd).smul
          measurable_fst).add (measurable_snd.smul measurable_const))).aemeasurable
      simp_rw [h1]
      have hm_xs : Measurable (Function.uncurry fun (x : E) (s : ℝ) ↦
          ∫⁻ y in Metric.ball x₀ r₀, gq ((1 - s) • y + s • x) ∂μ) := by
        have hm3 : Measurable (fun p : (E × ℝ) × E ↦
            gq ((1 - p.1.2) • p.2 + p.1.2 • p.1.1)) :=
          hgq_meas.comp (((measurable_const.sub (measurable_snd.comp measurable_fst)).smul
            measurable_snd).add ((measurable_snd.comp measurable_fst).smul
            (measurable_fst.comp measurable_fst)))
        exact hm3.lintegral_prod_right'
      exact lintegral_lintegral_swap hm_xs.aemeasurable
    rw [hswap1]
    have hsplit :
        Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) (1 / 2) ∪ Set.Ioc (1 / 2 : ℝ) 1 := by
      ext s; simp only [Set.mem_Ioc, Set.mem_union]
      constructor
      · intro ⟨h0, h1⟩
        by_cases h : s ≤ 1 / 2
        · exact Or.inl ⟨h0, h⟩
        · exact Or.inr ⟨lt_of_not_ge h, h1⟩
      · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> constructor <;> linarith
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) (1 / 2)) (Set.Ioc (1 / 2 : ℝ) 1) :=
      Set.disjoint_left.2 fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
    rw [hsplit, lintegral_union measurableSet_Ioc hdisj]
    have hinv_half : ∀ {t : ℝ}, (1 / 2 : ℝ) ≤ t → (t ^ n)⁻¹ ≤ (2 : ℝ) ^ n := fun {t} ht ↦ by
      have hpow : ((2 : ℝ) ^ n)⁻¹ ≤ t ^ n := by
        calc ((2 : ℝ) ^ n)⁻¹ = (1 / 2 : ℝ) ^ n := by rw [one_div, inv_pow]
          _ ≤ t ^ n := pow_le_pow_left₀ (by norm_num) ht n
      have hpos : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := by positivity
      simpa only [inv_inv] using inv_anti₀ hpos hpow
    have hpart1 : ∫⁻ s in Set.Ioc (0 : ℝ) (1 / 2),
          ∫⁻ x in Metric.ball x₀ R,
            ∫⁻ y in Metric.ball x₀ r₀, gq ((1 - s) • y + s • x) ∂μ ∂μ ≤
        ENNReal.ofReal (((2 : ℝ) ^ n / 2) * VR) * ∫⁻ z : E, gq z ∂μ := by
      have hinner : ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 2),
          ∫⁻ x in Metric.ball x₀ R,
            ∫⁻ y in Metric.ball x₀ r₀, gq ((1 - s) • y + s • x) ∂μ ∂μ ≤
          ENNReal.ofReal ((2 : ℝ) ^ n) * μ (Metric.ball x₀ R) * ∫⁻ z : E, gq z ∂μ := by
        intro s hs
        have h1s : (1 / 2 : ℝ) ≤ 1 - s := by linarith [hs.2]
        have h1s_pos : 0 < 1 - s := by linarith
        calc ∫⁻ x in Metric.ball x₀ R,
              ∫⁻ y in Metric.ball x₀ r₀, gq ((1 - s) • y + s • x) ∂μ ∂μ
            ≤ ∫⁻ x in Metric.ball x₀ R,
                ∫⁻ y : E, gq ((1 - s) • y + s • x) ∂μ ∂μ :=
              setLIntegral_mono_ae' measurableSet_ball
                (Eventually.of_forall fun x _ ↦ setLIntegral_le_lintegral _ _)
          _ = ∫⁻ x in Metric.ball x₀ R,
                ENNReal.ofReal ((1 - s) ^ n)⁻¹ * ∫⁻ z : E, gq z ∂μ ∂μ := by
              refine setLIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
              exact lintegral_comp_smul_add_haar μ gq hgq_meas h1s_pos (s • x)
          _ ≤ ∫⁻ _ in Metric.ball x₀ R,
                ENNReal.ofReal ((2 : ℝ) ^ n) * ∫⁻ z : E, gq z ∂μ ∂μ :=
              setLIntegral_mono_ae' measurableSet_ball
                (Eventually.of_forall fun _ _ ↦
                  mul_le_mul_left (ENNReal.ofReal_le_ofReal (hinv_half h1s)) _)
          _ = ENNReal.ofReal ((2 : ℝ) ^ n) * μ (Metric.ball x₀ R) * ∫⁻ z : E, gq z ∂μ := by
              rw [setLIntegral_const]; ring
      calc ∫⁻ s in Set.Ioc (0 : ℝ) (1 / 2),
              ∫⁻ x in Metric.ball x₀ R,
                ∫⁻ y in Metric.ball x₀ r₀, gq ((1 - s) • y + s • x) ∂μ ∂μ
          ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) (1 / 2),
              ENNReal.ofReal ((2 : ℝ) ^ n) * μ (Metric.ball x₀ R) * ∫⁻ z : E, gq z ∂μ :=
            setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall hinner)
        _ = ENNReal.ofReal (((2 : ℝ) ^ n / 2) * VR) * ∫⁻ z : E, gq z ∂μ := by
            rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
              ← ENNReal.ofReal_toReal hvolR_lt.ne]
            rw [show ENNReal.ofReal ((2 : ℝ) ^ n) * ENNReal.ofReal VR * (∫⁻ z : E, gq z ∂μ) *
                  ENNReal.ofReal (1 / 2) =
                (ENNReal.ofReal ((2 : ℝ) ^ n) * ENNReal.ofReal (1 / 2) * ENNReal.ofReal VR) *
                  ∫⁻ z : E, gq z ∂μ by ring,
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 2; ring
    have hpart2 : ∫⁻ s in Set.Ioc (1 / 2 : ℝ) 1,
          ∫⁻ x in Metric.ball x₀ R,
            ∫⁻ y in Metric.ball x₀ r₀, gq ((1 - s) • y + s • x) ∂μ ∂μ ≤
        ENNReal.ofReal (((2 : ℝ) ^ n / 2) * Vr) * ∫⁻ z : E, gq z ∂μ := by
      have hinner : ∀ s ∈ Set.Ioc (1 / 2 : ℝ) 1,
          ∫⁻ x in Metric.ball x₀ R,
            ∫⁻ y in Metric.ball x₀ r₀, gq ((1 - s) • y + s • x) ∂μ ∂μ ≤
          ENNReal.ofReal ((2 : ℝ) ^ n) * μ (Metric.ball x₀ r₀) * ∫⁻ z : E, gq z ∂μ := by
        intro s hs
        have hs_ge : (1 / 2 : ℝ) ≤ s := hs.1.le
        have hs_pos : 0 < s := by linarith
        have hm_xy : Measurable (Function.uncurry fun x y : E ↦ gq ((1 - s) • y + s • x)) :=
          hgq_meas.comp ((measurable_snd.const_smul (1 - s)).add (measurable_fst.const_smul s))
        rw [lintegral_lintegral_swap hm_xy.aemeasurable]
        calc ∫⁻ y in Metric.ball x₀ r₀,
              ∫⁻ x in Metric.ball x₀ R, gq ((1 - s) • y + s • x) ∂μ ∂μ
            ≤ ∫⁻ y in Metric.ball x₀ r₀,
                ∫⁻ x : E, gq (s • x + (1 - s) • y) ∂μ ∂μ :=
              setLIntegral_mono_ae' measurableSet_ball (Eventually.of_forall fun y _ ↦ by
                simp_rw [add_comm ((1 - s) • y) (s • _)]
                exact setLIntegral_le_lintegral _ _)
          _ = ∫⁻ y in Metric.ball x₀ r₀,
                ENNReal.ofReal (s ^ n)⁻¹ * ∫⁻ z : E, gq z ∂μ ∂μ := by
              refine setLIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
              exact lintegral_comp_smul_add_haar μ gq hgq_meas hs_pos ((1 - s) • y)
          _ ≤ ∫⁻ _ in Metric.ball x₀ r₀,
                ENNReal.ofReal ((2 : ℝ) ^ n) * ∫⁻ z : E, gq z ∂μ ∂μ :=
              setLIntegral_mono_ae' measurableSet_ball
                (Eventually.of_forall fun _ _ ↦
                  mul_le_mul_left (ENNReal.ofReal_le_ofReal (hinv_half hs_ge)) _)
          _ = ENNReal.ofReal ((2 : ℝ) ^ n) * μ (Metric.ball x₀ r₀) * ∫⁻ z : E, gq z ∂μ := by
              rw [setLIntegral_const]; ring
      calc ∫⁻ s in Set.Ioc (1 / 2 : ℝ) 1,
              ∫⁻ x in Metric.ball x₀ R,
                ∫⁻ y in Metric.ball x₀ r₀, gq ((1 - s) • y + s • x) ∂μ ∂μ
          ≤ ∫⁻ _ in Set.Ioc (1 / 2 : ℝ) 1,
              ENNReal.ofReal ((2 : ℝ) ^ n) * μ (Metric.ball x₀ r₀) * ∫⁻ z : E, gq z ∂μ :=
            setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall hinner)
        _ = ENNReal.ofReal (((2 : ℝ) ^ n / 2) * Vr) * ∫⁻ z : E, gq z ∂μ := by
            rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_toReal hvolr_lt.ne]
            have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
            rw [hhalf, show ENNReal.ofReal ((2 : ℝ) ^ n) * ENNReal.ofReal Vr *
                  (∫⁻ z : E, gq z ∂μ) * ENNReal.ofReal (1 / 2) =
                (ENNReal.ofReal ((2 : ℝ) ^ n) * ENNReal.ofReal (1 / 2) * ENNReal.ofReal Vr) *
                  ∫⁻ z : E, gq z ∂μ by ring,
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 2; ring
    calc (∫⁻ s in Set.Ioc (0 : ℝ) (1 / 2), ∫⁻ x in Metric.ball x₀ R,
            ∫⁻ y in Metric.ball x₀ r₀, gq ((1 - s) • y + s • x) ∂μ ∂μ) +
          (∫⁻ s in Set.Ioc (1 / 2 : ℝ) 1, ∫⁻ x in Metric.ball x₀ R,
            ∫⁻ y in Metric.ball x₀ r₀, gq ((1 - s) • y + s • x) ∂μ ∂μ)
        ≤ ENNReal.ofReal (((2 : ℝ) ^ n / 2) * VR) * (∫⁻ z : E, gq z ∂μ) +
            ENNReal.ofReal (((2 : ℝ) ^ n / 2) * Vr) * ∫⁻ z : E, gq z ∂μ :=
          add_le_add hpart1 hpart2
      _ = ENNReal.ofReal (((2 : ℝ) ^ n / 2) * (VR + Vr)) * ∫⁻ z : E, gq z ∂μ := by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2; ring
  -- Step 4: Conclude the `lpNorm` inequality
  have hgz_eq : ∫⁻ z : E, gq z ∂μ =
      ∫⁻ z in Metric.ball x₀ R', ‖fderiv ℝ w z‖ₑ ^ q ∂μ := by
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ Metric.ball x₀ R'
    · simp [gq, g, hz]
    · simp [gq, g, hz, ENNReal.zero_rpow_of_pos hq0]
  have hlint_le : (∫⁻ x in Metric.ball x₀ R, ‖w x - c‖ₑ ^ q ∂μ) ^ (1 / q) ≤
      ENNReal.ofReal K *
        (∫⁻ z in Metric.ball x₀ R', ‖fderiv ℝ w z‖ₑ ^ q ∂μ) ^ (1 / q) := by
    let coeff : ℝ≥0∞ :=
      ENNReal.ofReal ((M * (R + r₀)) ^ q) * (μ (Metric.ball x₀ r₀)) ^ (q - 1)
    have h1 : ∫⁻ x in Metric.ball x₀ R, ‖w x - c‖ₑ ^ q ∂μ ≤
        coeff * (ENNReal.ofReal (((2 : ℝ) ^ n / 2) * (VR + Vr)) *
          ∫⁻ z in Metric.ball x₀ R', ‖fderiv ℝ w z‖ₑ ^ q ∂μ) := by
      calc ∫⁻ x in Metric.ball x₀ R, ‖w x - c‖ₑ ^ q ∂μ
          ≤ ∫⁻ x in Metric.ball x₀ R,
              coeff * ∫⁻ p : E × ℝ, gq ((1 - p.2) • p.1 + p.2 • x) ∂μ₀ ∂μ :=
            setLIntegral_mono_ae' measurableSet_ball (Eventually.of_forall hpt_pow)
        _ = coeff * ∫⁻ x in Metric.ball x₀ R,
              ∫⁻ p : E × ℝ, gq ((1 - p.2) • p.1 + p.2 • x) ∂μ₀ ∂μ :=
            lintegral_const_mul _ (Measurable.lintegral_prod_right'
              (hgq_meas.comp (((measurable_const.sub (measurable_snd.comp measurable_snd)).smul
                (measurable_fst.comp measurable_snd)).add
                ((measurable_snd.comp measurable_snd).smul measurable_fst))))
        _ ≤ coeff * (ENNReal.ofReal (((2 : ℝ) ^ n / 2) * (VR + Vr)) *
              ∫⁻ z in Metric.ball x₀ R', ‖fderiv ℝ w z‖ₑ ^ q ∂μ) := by
            rw [← hgz_eq]
            exact mul_le_mul_right htriple _
    have hK_eq : (coeff * ENNReal.ofReal (((2 : ℝ) ^ n / 2) * (VR + Vr))) ^ (1 / q) =
        ENNReal.ofReal K := by
      dsimp only [coeff]
      have hVr_rpow : (μ (Metric.ball x₀ r₀)) ^ (q - 1) = ENNReal.ofReal (Vr ^ (q - 1)) := by
        rw [← ENNReal.ofReal_toReal hvolr_lt.ne]
        exact ENNReal.ofReal_rpow_of_nonneg hVr_nn (show 0 ≤ q - 1 by linarith)
      rw [hVr_rpow, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
      congr 1
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul hVr_nn,
        mul_one_div_cancel hq0.ne', Real.rpow_one]
      have hexp : (q - 1) * (1 / q) = 1 - 1 / q := by field_simp [hq0.ne']
      rw [hexp]
    calc (∫⁻ x in Metric.ball x₀ R, ‖w x - c‖ₑ ^ q ∂μ) ^ (1 / q)
        ≤ (coeff * ENNReal.ofReal (((2 : ℝ) ^ n / 2) * (VR + Vr)) *
            ∫⁻ z in Metric.ball x₀ R', ‖fderiv ℝ w z‖ₑ ^ q ∂μ) ^ (1 / q) := by
          refine ENNReal.rpow_le_rpow (h1.trans_eq ?_) (by positivity)
          ring
      _ = ENNReal.ofReal K *
            (∫⁻ z in Metric.ball x₀ R', ‖fderiv ℝ w z‖ₑ ^ q ∂μ) ^ (1 / q) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hK_eq]
  have hmem_rhs : MemLp (fderiv ℝ w) (ENNReal.ofReal q) (μ.restrict (Metric.ball x₀ R')) := by
    obtain ⟨B, hB⟩ :=
      (isCompact_closedBall x₀ R').exists_bound_of_continuousOn hdw_cont.continuousOn
    have hle_B : eLpNorm (fderiv ℝ w) (ENNReal.ofReal q) (μ.restrict (Metric.ball x₀ R')) ≤
        eLpNorm (fun _ : E ↦ max 0 B) (ENNReal.ofReal q) (μ.restrict (Metric.ball x₀ R')) :=
      eLpNorm_mono_ae hdw_cont.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦
          (hB z (Metric.ball_subset_closedBall hz)).trans
            ((le_max_right 0 B).trans (le_abs_self _)))
    refine memLp_iff.2 (hle_B.trans_lt ?_)
    rw [eLpNorm_const' (max 0 B) (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top,
      Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top (by simp)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hvolR'_lt.ne)
  have heLp_le : eLpNorm (fun x ↦ w x - c) (ENNReal.ofReal q) (μ.restrict (Metric.ball x₀ R)) ≤
      ENNReal.ofReal K * eLpNorm (fderiv ℝ w) (ENNReal.ofReal q)
        (μ.restrict (Metric.ball x₀ R')) := by
    have hwc_meas : AEStronglyMeasurable (fun x ↦ w x - c) (μ.restrict (Metric.ball x₀ R)) :=
      (hw_cont.sub continuous_const).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
        ENNReal.ofReal_ne_top hwc_meas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
        ENNReal.ofReal_ne_top hdw_cont.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le]
    exact hlint_le
  have hfin : ENNReal.ofReal K *
      eLpNorm (fderiv ℝ w) (ENNReal.ofReal q) (μ.restrict (Metric.ball x₀ R')) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmem_rhs.eLpNorm_lt_top
  have htr := ENNReal.toReal_mono hfin.ne heLp_le
  have hK_nn : 0 ≤ K := by positivity
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK_nn] at htr
  exact htr.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg)

/-- **Weighted ball Poincaré inequality without radius enlargement**: when the weight support
radius satisfies $r_0 \le R$, the gradient $L^q$ norm is taken over $B_R(x_0)$ itself. -/
public theorem exists_ball_poincare_weighted_of_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {x₀ : E} {r₀ R M q : ℝ} (hr₀ : 0 < r₀) (hR : r₀ ≤ R) (hq : 1 ≤ q)
    {η : E → ℝ} (hη_meas : Measurable η) (hη_nn : ∀ y, 0 ≤ η y)
    (hη_supp : ∀ y, y ∉ Metric.ball x₀ r₀ → η y = 0)
    (hη_le : ∀ y, η y ≤ M) (hη_int : ∫ y, η y ∂μ = 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ w : E → F, ContDiff ℝ 1 w →
        let c : F := ∫ y : E, η y • w y ∂μ
        lpNorm (fun x ↦ w x - c) (ENNReal.ofReal q) (μ.restrict (Metric.ball x₀ R)) ≤
          C * lpNorm (fderiv ℝ w) (ENNReal.ofReal q) (μ.restrict (Metric.ball x₀ R)) := by
  simpa only [max_eq_left hR] using
    exists_ball_poincare_weighted (F := F) μ hr₀ (hr₀.trans_le hR) hq hη_meas hη_nn hη_supp
      hη_le hη_int

/-- **Weighted ball Poincaré inequality for a normalized smooth bump weight** `b.normed μ`
associated with any `b : ContDiffBump x₀`. -/
public theorem exists_ball_poincare_contDiffBump
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] [HasContDiffBump E] (μ : Measure E) [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {x₀ : E} (b : ContDiffBump x₀) {R q : ℝ} (hR : 0 < R) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ w : E → F, ContDiff ℝ 1 w →
        let c : F := ∫ y : E, b.normed μ y • w y ∂μ
        lpNorm (fun x ↦ w x - c) (ENNReal.ofReal q) (μ.restrict (Metric.ball x₀ R)) ≤
          C * lpNorm (fderiv ℝ w) (ENNReal.ofReal q)
            (μ.restrict (Metric.ball x₀ (max R b.rOut))) := by
  obtain ⟨M, hM⟩ :=
    (b.hasCompactSupport_normed (μ := μ)).exists_bound_of_continuous
      (b.contDiff_normed (μ := μ) (n := (⊤ : ℕ∞))).continuous
  refine exists_ball_poincare_weighted (F := F) μ b.rOut_pos hR hq
    (b.contDiff_normed (μ := μ) (n := (⊤ : ℕ∞))).continuous.measurable (b.nonneg_normed (μ := μ))
    (fun y hy ↦ Function.notMem_support.1 (by rwa [b.support_normed_eq (μ := μ)]))
    (fun y ↦ by simpa only [Real.norm_of_nonneg (b.nonneg_normed (μ := μ) y)] using hM y)
    (b.integral_normed (μ := μ))

/-- **Rescaled smooth-bump ball Poincaré inequality on $B_R(x_0)$**: choosing a smooth bump
supported in $B_R(x_0)$ itself yields an $L^q(B_R(x_0), \mu)$ Poincaré inequality whose right-hand
side is integrated solely over $B_R(x_0)$. -/
public theorem exists_ball_poincare_rescaled_bump
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] [HasContDiffBump E] (μ : Measure E) [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (x₀ : E) {R q : ℝ} (hR : 0 < R) (hq : 1 ≤ q) :
    let b : ContDiffBump x₀ := ⟨R / 2, R, by linarith, by linarith⟩
    ∃ C : ℝ, 0 < C ∧
      ∀ w : E → F, ContDiff ℝ 1 w →
        let c : F := ∫ y : E, b.normed μ y • w y ∂μ
        lpNorm (fun x ↦ w x - c) (ENNReal.ofReal q) (μ.restrict (Metric.ball x₀ R)) ≤
          C * lpNorm (fderiv ℝ w) (ENNReal.ofReal q) (μ.restrict (Metric.ball x₀ R)) := by
  simpa only [max_self] using
    exists_ball_poincare_contDiffBump (F := F) μ
      (⟨R / 2, R, by linarith, by linarith⟩ : ContDiffBump x₀) hR hq

end WeightedBallPoincare

/-! ### Section 3: One-Dimensional Periodic Poincaré Inequalities on $\mathbb{T}_T$ -/

section PeriodicPoincare1D

/-- Periodicity of `deriv φ` for a $T$-periodic function `φ : ℝ → F`. -/
public lemma periodic_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} {φ : ℝ → F} (hper : Function.Periodic φ T) : Function.Periodic (deriv φ) T := by
  intro x
  have hcomp : deriv (fun y ↦ φ (y + T)) x = deriv φ (x + T) := deriv_comp_add_const φ T x
  have heq : (fun y ↦ φ (y + T)) = φ := funext hper
  rw [← hcomp, heq]

/-- **Sharp 1D $L^\infty$ periodic Poincaré inequality on $\mathbb{T}_T$**: for any $T > 0$ and
$T$-periodic $C^1$ curve $\varphi : \mathbb{R} \to F$ with lifted profile $\bar{\varphi}$ and
lifted derivative $\bar{\varphi}'$, subtracting the normalized Haar mean gives
$\|\bar{\varphi}(t) - m\| \le \frac{T}{2} \int_{\mathbb{T}_T} \|\bar{\varphi}'\|$. -/
public theorem norm_sub_haarIntegral_le_of_periodic {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {T : ℝ} [Fact (0 < T)] {φ : ℝ → F}
    (hφ : ContDiff ℝ 1 φ) (hper : Function.Periodic φ T) (t : AddCircle T) :
    ‖hper.lift t -
        ∫ s : AddCircle T, hper.lift s ∂(@AddCircle.haarAddCircle T _)‖ ≤
      (T / 2) * ∫ s : AddCircle T,
        ‖(periodic_deriv hper).lift s‖ ∂(@AddCircle.haarAddCircle T _) := by
  have hT : 0 < T := Fact.out
  have hd_cont : Continuous (deriv φ) := (contDiff_one_iff_deriv.1 hφ).2
  have hper_norm : Function.Periodic (fun s : ℝ ↦ ‖deriv φ s‖) T :=
    fun s ↦ by dsimp only; rw [periodic_deriv hper s]
  obtain ⟨a, ha_mem, rfl⟩ := AddCircle.eq_coe_Ico (p := T) t
  have ha0 : 0 ≤ a := ha_mem.1
  have haT : a ≤ T := ha_mem.2.le
  have hint_eq : ∫ s : AddCircle T, hper.lift s ∂(@AddCircle.haarAddCircle T _) =
      T⁻¹ • ∫ b in (0 : ℝ)..T, φ b := by
    rw [AddCircle.integral_haarAddCircle,
      ← AddCircle.intervalIntegral_preimage T 0 hper.lift]
    simp only [zero_add]
    congr 1
  have hderiv_int_eq :
      ∫ s : AddCircle T, ‖(periodic_deriv hper).lift s‖ ∂(@AddCircle.haarAddCircle T _) =
        T⁻¹ * ∫ s in (0 : ℝ)..T, ‖deriv φ s‖ := by
    rw [AddCircle.integral_haarAddCircle,
      ← AddCircle.intervalIntegral_preimage T 0
        (fun s ↦ ‖(periodic_deriv hper).lift s‖)]
    simp only [zero_add, smul_eq_mul]
    congr 1
  rw [hper.lift_coe a, hint_eq, hderiv_int_eq]
  have hconst : φ a = T⁻¹ • ∫ _ in (0 : ℝ)..T, φ a := by
    rw [intervalIntegral.integral_const, sub_zero, inv_smul_smul₀ hT.ne']
  have hsub : φ a - T⁻¹ • ∫ b in (0 : ℝ)..T, φ b =
      T⁻¹ • ∫ b in (0 : ℝ)..T, (φ a - φ b) := by
    conv_lhs => rw [hconst]
    rw [← smul_sub, ← intervalIntegral.integral_sub intervalIntegrable_const
      (hφ.continuous.intervalIntegrable 0 T)]
  rw [hsub]
  have hftc_le : ∀ {u v : ℝ}, u ≤ v → ‖φ v - φ u‖ ≤ ∫ s in u..v, ‖deriv φ s‖ :=
    fun {u v} huv ↦ by
      have hftc := intervalIntegral.integral_deriv_eq_sub
        (fun s _ ↦ hφ.differentiable one_ne_zero s) (hd_cont.intervalIntegrable u v)
      rw [← hftc]
      exact intervalIntegral.norm_integral_le_integral_norm huv
  have hdiff_le : ∀ b ∈ Set.Icc (0 : ℝ) T,
      ‖φ a - φ b‖ ≤ (1 / 2) * ∫ s in (0 : ℝ)..T, ‖deriv φ s‖ := by
    intro b hb
    rcases le_total b a with hba | hab
    · have h1 : ‖φ a - φ b‖ ≤ ∫ s in b..a, ‖deriv φ s‖ := hftc_le hba
      have h2 : ‖φ a - φ b‖ ≤ ∫ s in a..(b + T), ‖deriv φ s‖ := by
        rw [norm_sub_rev, ← hper b]
        exact hftc_le (by linarith [hb.1, haT])
      have hsum : (∫ s in b..a, ‖deriv φ s‖) + (∫ s in a..(b + T), ‖deriv φ s‖) =
          ∫ s in (0 : ℝ)..T, ‖deriv φ s‖ := by
        rw [intervalIntegral.integral_add_adjacent_intervals
          (hd_cont.norm.intervalIntegrable b a)
          (hd_cont.norm.intervalIntegrable a (b + T)),
          hper_norm.intervalIntegral_add_eq b 0, zero_add]
      linarith
    · have h1 : ‖φ a - φ b‖ ≤ ∫ s in a..b, ‖deriv φ s‖ := by
        rw [norm_sub_rev]; exact hftc_le hab
      have h2 : ‖φ a - φ b‖ ≤ ∫ s in b..(a + T), ‖deriv φ s‖ := by
        rw [← hper a]; exact hftc_le (by linarith [ha0, hb.2])
      have hsum : (∫ s in a..b, ‖deriv φ s‖) + (∫ s in b..(a + T), ‖deriv φ s‖) =
          ∫ s in (0 : ℝ)..T, ‖deriv φ s‖ := by
        rw [intervalIntegral.integral_add_adjacent_intervals
          (hd_cont.norm.intervalIntegrable a b)
          (hd_cont.norm.intervalIntegrable b (a + T)),
          hper_norm.intervalIntegral_add_eq a 0, zero_add]
      linarith
  calc ‖T⁻¹ • ∫ b in (0 : ℝ)..T, (φ a - φ b)‖
      = T⁻¹ * ‖∫ b in (0 : ℝ)..T, (φ a - φ b)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hT.le)]
    _ ≤ T⁻¹ * ∫ b in (0 : ℝ)..T, ‖φ a - φ b‖ :=
        mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm hT.le)
          (inv_nonneg.2 hT.le)
    _ ≤ T⁻¹ * ∫ _ in (0 : ℝ)..T, ((1 / 2) * ∫ s in (0 : ℝ)..T, ‖deriv φ s‖) :=
        mul_le_mul_of_nonneg_left
          (intervalIntegral.integral_mono_on hT.le
            ((continuous_const.sub hφ.continuous).norm.intervalIntegrable 0 T)
            intervalIntegrable_const hdiff_le)
          (inv_nonneg.2 hT.le)
    _ = (T / 2) * (T⁻¹ * ∫ s in (0 : ℝ)..T, ‖deriv φ s‖) := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        field_simp [hT.ne']

private lemma continuous_periodic_lift {F : Type*} [TopologicalSpace F]
    {T : ℝ} {φ : ℝ → F} (hper : Function.Periodic φ T) (hφ : Continuous φ) :
    Continuous hper.lift := by
  refine (QuotientAddGroup.isOpenMap_coe.isQuotientMap continuous_quotient_mk'
    QuotientAddGroup.mk_surjective).continuous_iff.2 ?_
  have heq : hper.lift ∘ ((↑) : ℝ → AddCircle T) = φ := funext hper.lift_coe
  rwa [heq]

/-- **Sharp $L^q(\mathbb{T}_T)$ periodic Poincaré inequality** for any $T > 0$ and $1 \le q$:
$\|\bar{\varphi} - m\|_{L^q(\mathbb{T}_T)} \le \frac{T}{2} \|\bar{\varphi}'\|_{L^q(\mathbb{T}_T)}$.
-/
public theorem lpNorm_sub_haarIntegral_le_of_periodic {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {T q : ℝ} [Fact (0 < T)] (hq : 1 ≤ q) {φ : ℝ → F}
    (hφ : ContDiff ℝ 1 φ) (hper : Function.Periodic φ T) :
    lpNorm (fun t : AddCircle T ↦
        hper.lift t - ∫ s : AddCircle T, hper.lift s ∂(@AddCircle.haarAddCircle T _))
      (ENNReal.ofReal q) (@AddCircle.haarAddCircle T _) ≤
      (T / 2) * lpNorm (periodic_deriv hper).lift (ENNReal.ofReal q)
        (@AddCircle.haarAddCircle T _) := by
  have hT : 0 < T := Fact.out
  have hq0 : 0 < q := by linarith
  have hcont_lift : Continuous hper.lift := continuous_periodic_lift hper hφ.continuous
  have hd_cont : Continuous (periodic_deriv hper).lift :=
    continuous_periodic_lift (periodic_deriv hper) (contDiff_one_iff_deriv.1 hφ).2
  set m : F := ∫ s : AddCircle T, hper.lift s ∂(@AddCircle.haarAddCircle T _)
  set I : ℝ := ∫ s : AddCircle T, ‖(periodic_deriv hper).lift s‖ ∂(@AddCircle.haarAddCircle T _)
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
  have hK_nn : 0 ≤ (T / 2) * I := by positivity
  have h1 : eLpNorm (fun t : AddCircle T ↦ hper.lift t - m)
      (ENNReal.ofReal q) (@AddCircle.haarAddCircle T _) ≤ ENNReal.ofReal ((T / 2) * I) := by
    have hsub_meas : AEStronglyMeasurable (fun t : AddCircle T ↦ hper.lift t - m)
        (@AddCircle.haarAddCircle T _) :=
      (hcont_lift.sub continuous_const).aestronglyMeasurable
    calc eLpNorm (fun t : AddCircle T ↦ hper.lift t - m)
          (ENNReal.ofReal q) (@AddCircle.haarAddCircle T _)
        ≤ eLpNorm (fun _ : AddCircle T ↦ (T / 2) * I) (ENNReal.ofReal q)
            (@AddCircle.haarAddCircle T _) :=
          eLpNorm_mono hsub_meas fun t ↦
            (norm_sub_haarIntegral_le_of_periodic hφ hper t).trans (le_abs_self _)
      _ = ENNReal.ofReal ((T / 2) * I) := by
          rw [eLpNorm_const' ((T / 2) * I) (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top]
          simp [Real.eNorm_of_nonneg hK_nn]
  have hI_le : I ≤
      lpNorm (periodic_deriv hper).lift (ENNReal.ofReal q) (@AddCircle.haarAddCircle T _) := by
    have h1_le_q : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
    have hmem : MemLp (periodic_deriv hper).lift (ENNReal.ofReal q)
        (@AddCircle.haarAddCircle T _) := by
      obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hd_cont.continuousOn
      exact MemLp.of_bound hd_cont.aestronglyMeasurable B
        (Eventually.of_forall fun s ↦ hB s trivial)
    have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (μ := @AddCircle.haarAddCircle T _) h1_le_q hd_cont.aestronglyMeasurable
    simp only [measure_univ, ENNReal.one_rpow, mul_one] at hcomp
    have hL1 : ENNReal.ofReal I =
        eLpNorm (periodic_deriv hper).lift 1 (@AddCircle.haarAddCircle T _) := by
      rw [eLpNorm_one_eq_lintegral_eNorm hd_cont.aestronglyMeasurable,
        ofReal_integral_eq_lintegral_ofReal
          (hd_cont.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      refine lintegral_congr fun s ↦ ?_
      rw [ofReal_norm]
    rw [← hL1] at hcomp
    have htr := ENNReal.toReal_mono hmem.eLpNorm_lt_top.ne hcomp
    rwa [ENNReal.toReal_ofReal hI_nn] at htr
  have htr1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_ofReal hK_nn] at htr1
  exact htr1.trans (mul_le_mul_of_nonneg_left hI_le (by positivity))

end PeriodicPoincare1D

end PaperLib.Analysis.Sobolev
