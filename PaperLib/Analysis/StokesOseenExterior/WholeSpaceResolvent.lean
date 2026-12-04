/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.Distribution.Sobolev
public import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.MihlinHormander
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Whole-Space Divergence-Form Elliptic Resolvent and $W^{1,t} \to W^{1,t_1}$ Bootstrap

This module provides the whole-space $L^t \to L^{t_1}$ regularity bootstrap on $\mathbb{R}^n$
for small-perturbation divergence-form elliptic equations
$$
  -\mathrm{div}\big((I + E(x))\,\nabla u\big) + u = -\mathrm{div} F + h
  \qquad \text{on } \mathbb{R}^n,
$$
where $1 < t < n$, $t \le t_1 \le \frac{n t}{n - t}$, $u, \nabla u, h \in L^t(\mathbb{R}^n)$,
$F \in L^t(\mathbb{R}^n) \cap L^{t_1}(\mathbb{R}^n)$, and $\|E(x)\| \le \delta$ almost everywhere
for a sufficiently small $\delta = \delta(n, t, t_1) > 0$.

## Main declarations

* `PaperLib.Analysis.StokesOseenExterior.hasWeakFDerivOn_of_basis_lineDeriv`: assembles
  `HasWeakFDerivOn` on $\mathbb{R}^n$ from coordinatewise weak directional derivatives along the
  standard orthonormal basis.
* `PaperLib.Analysis.StokesOseenExterior.memLp_of_memSobolev_one`: Sobolev embedding
  $H^{1,t}(\mathbb{R}^n; \mathbb{C}) \hookrightarrow L^{t_1}(\mathbb{R}^n; \mathbb{C})$ for
  $1 < t < n$ and $t \le t_1 \le \frac{n t}{n - t}$.
* `PaperLib.Analysis.StokesOseenExterior.exists_delta_wholeSpace_div_bootstrap`: whole-space
  small-perturbation divergence-form $W^{1,t} \to W^{1,t_1}$ bootstrap on $\mathbb{R}^n$.

## Proof outline

1. Write the shifted Laplacian as the Bessel potential $J^2 = I - (2\pi)^{-2} \Delta$ via
   `TemperedDistribution.besselPotential_two_eq_sub_laplacian`.
2. Verify Mihlin bounds of order $N = \lfloor n/2 \rfloor + 1$ ($2N > n$) for the order-$\le 0$
   symbols of $J^{-2}$, $\partial_j J^{-2}$, and $\partial_k J^{-2} \partial_j$ using
   `TauCeti`'s Japanese-bracket derivative bounds, yielding bounded $L^p$ multipliers for all
   $1 < p < \infty$.
3. Lift $J^{-2} \tilde{h}$ and $\partial_k J^{-2} \tilde{h}$ from $H^{1,t}(\mathbb{R}^n)$ to
   $L^{t_1}(\mathbb{R}^n)$ via `TauCeti.W1p.sobolevEmbeddingTopL` and $L^t \cap L^{t^*} \subseteq
   L^{t_1}$ interpolation.
4. Run simultaneous Picard iterations in $L^t$ and $L^{t_1}$ for $\nabla u$ with contraction
   factor $\le 1/2$, matching the limits in $\mathcal{S}'(\mathbb{R}^n, \mathbb{C})$.
-/

public section

noncomputable section

open Filter _root_.MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Laplacian LineDeriv NNReal
  Real SchwartzMap Topology

namespace PaperLib.Analysis.StokesOseenExterior

/-! ### 1. Standard Basis, Resolvent Symbols, and Mihlin Bounds -/

section ResolventSymbols

/-- Standard basis vector $e_j \in \mathbb{R}^n$. -/
private def stdE {n : ℕ} (j : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single j 1

private lemma stdE_eq_basisFun {n : ℕ} (j : Fin n) :
    stdE j = EuclideanSpace.basisFun (Fin n) ℝ j := by
  simp [stdE]

private lemma norm_stdE {n : ℕ} (j : Fin n) : ‖stdE j‖ = 1 := by
  simp [stdE]

private lemma inner_stdE_right {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    inner ℝ x (stdE j) = x j := by
  simp [stdE, EuclideanSpace.inner_single_right]

private lemma sum_coord_smul_stdE {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin n, x j • stdE j = x := by
  simpa [stdE_eq_basisFun] using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x

/-- Order-$-2$ Bessel symbol $(1 + \|\xi\|^2)^{-1}$ of $J^{-2}$ on $\mathbb{R}^n$. -/
private def resSym0 {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (((1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ)

/-- Order-$-1$ symbol $2\pi i \xi_j (1 + \|\xi\|^2)^{-1}$ of $\partial_j J^{-2}$ on
$\mathbb{R}^n$. -/
private def resSym1 {n : ℕ} (j : Fin n) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((2 * π : ℂ) * Complex.I) *
    (((inner ℝ ξ (stdE j) * (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ)) : ℝ) : ℂ)

/-- Order-$0$ symbol $-(2\pi)^2 \xi_k \xi_j (1 + \|\xi\|^2)^{-1}$ of
$\partial_k J^{-2} \partial_j$ on $\mathbb{R}^n$. -/
private def resSym2 {n : ℕ} (k j : Fin n) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((-(2 * π) ^ 2 : ℝ) : ℂ) *
    (((inner ℝ ξ (stdE k) * inner ℝ ξ (stdE j) * (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ)) : ℝ) : ℂ)

private lemma hasTemperateGrowth_resSym0 {n : ℕ} :
    (resSym0 (n := n)).HasTemperateGrowth := by
  have h1 := Function.hasTemperateGrowth_one_add_norm_sq_rpow (EuclideanSpace ℝ (Fin n)) (-1)
  unfold resSym0
  exact Complex.ofRealCLM.hasTemperateGrowth.comp h1

private lemma hasTemperateGrowth_resSym1 {n : ℕ} (j : Fin n) :
    (resSym1 j).HasTemperateGrowth := by
  have hbr := Function.hasTemperateGrowth_one_add_norm_sq_rpow (EuclideanSpace ℝ (Fin n)) (-1)
  have hlin : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ inner ℝ ξ (stdE j)).HasTemperateGrowth := by
    have heq : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ inner ℝ ξ (stdE j)) =
        fun ξ ↦ innerSL ℝ (stdE j) ξ := by
      ext ξ
      exact real_inner_comm _ _
    rw [heq]
    exact (innerSL ℝ (stdE j)).hasTemperateGrowth
  have hreal : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      inner ℝ ξ (stdE j) * (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ)).HasTemperateGrowth := hlin.mul hbr
  have hC := Complex.ofRealCLM.hasTemperateGrowth.comp hreal
  unfold resSym1
  fun_prop

private lemma hasTemperateGrowth_resSym2 {n : ℕ} (k j : Fin n) :
    (resSym2 k j).HasTemperateGrowth := by
  have hbr := Function.hasTemperateGrowth_one_add_norm_sq_rpow (EuclideanSpace ℝ (Fin n)) (-1)
  have hlin : ∀ i : Fin n,
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦ inner ℝ ξ (stdE i)).HasTemperateGrowth := fun i ↦ by
    have heq : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ inner ℝ ξ (stdE i)) =
        fun ξ ↦ innerSL ℝ (stdE i) ξ := by
      ext ξ
      exact real_inner_comm _ _
    rw [heq]
    exact (innerSL ℝ (stdE i)).hasTemperateGrowth
  have hreal : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      inner ℝ ξ (stdE k) * inner ℝ ξ (stdE j) * (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ)).HasTemperateGrowth :=
    ((hlin k).mul (hlin j)).mul hbr
  have hC := Complex.ofRealCLM.hasTemperateGrowth.comp hreal
  unfold resSym2
  fun_prop

/-- Convert a Japanese-bracket derivative bound of order `≤ 0` on a real smooth function `g`
into an order-`N` Mihlin bound on `ξ ↦ c * (g ξ : ℂ)`. -/
private lemma exists_mihlin_bound_of_bracket {n : ℕ} (N : ℕ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ ∞ g) (c : ℂ)
    (hgk : ∀ k ≤ N, ∃ C : ℝ, ∀ ξ : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ k g ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2)) :
    ∃ A : ℝ≥0, ∀ k ≤ N, ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k (fun x ↦ c * (g x : ℂ)) ξ‖ ≤ (A : ℝ) / ‖ξ‖ ^ k := by
  choose! C hC using hgk
  let S : ℝ≥0 := ‖c‖₊ * ∑ i ∈ Finset.range (N + 1), ‖C i‖₊
  refine ⟨S, fun k hk ξ hξ ↦ ?_⟩
  have hsmul : (fun x : EuclideanSpace ℝ (Fin n) ↦ c * (g x : ℂ)) =
      fun x ↦ c • (Complex.ofRealLI (g x)) := rfl
  have hcomp_smooth : ContDiffAt ℝ k (fun x ↦ Complex.ofRealLI (g x)) ξ :=
    (Complex.ofRealLI.contDiff.comp hg).contDiffAt.of_le (mod_cast le_top)
  rw [hsmul, iteratedFDeriv_const_smul_apply' hcomp_smooth, norm_smul]
  change ‖c‖ * ‖iteratedFDeriv ℝ k (⇑Complex.ofRealLI ∘ g) ξ‖ ≤ _
  rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left hg.contDiffAt (mod_cast le_top)]
  have hCk : ‖C k‖ ≤ ∑ i ∈ Finset.range (N + 1), (‖C i‖₊ : ℝ) := by
    have h0 : ‖C k‖₊ ≤ ∑ i ∈ Finset.range (N + 1), ‖C i‖₊ :=
      Finset.single_le_sum (f := fun i ↦ ‖C i‖₊) (fun _ _ ↦ bot_le)
        (Finset.mem_range.mpr (by omega))
    exact_mod_cast h0
  have hbr : (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) ≤ 1 / ‖ξ‖ ^ k :=
    Real.one_add_sq_rpow_neg_le (norm_pos_iff.mpr hξ) k
  calc ‖c‖ * ‖iteratedFDeriv ℝ k g ξ‖
      ≤ ‖c‖ * (C k * (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (hC k hk ξ) (norm_nonneg c)
    _ ≤ ‖c‖ * (‖C k‖ * (1 / ‖ξ‖ ^ k)) := by
        gcongr
        · exact Real.le_norm_self (C k)
    _ ≤ (S : ℝ) * (1 / ‖ξ‖ ^ k) := by
        have hS_eq : (S : ℝ) = ‖c‖ * ∑ i ∈ Finset.range (N + 1), (‖C i‖₊ : ℝ) := by
          simp [S]
        rw [hS_eq, mul_assoc]
        gcongr
    _ = (S : ℝ) / ‖ξ‖ ^ k := by ring

private lemma exists_mihlin_resSym0 {n : ℕ} (N : ℕ) :
    ∃ A : ℝ≥0, ∀ k ≤ N, ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k (resSym0 (n := n)) ξ‖ ≤ (A : ℝ) / ‖ξ‖ ^ k := by
  have hg : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ)) :=
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow (EuclideanSpace ℝ (Fin n)) (-1)).1
  have hmul : (resSym0 (n := n)) =
      fun ξ ↦ (1 : ℂ) * (((1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ) := by
    ext ξ; simp [resSym0]
  rw [hmul]
  refine exists_mihlin_bound_of_bracket N hg 1 fun k _ ↦ ?_
  obtain ⟨C, hC⟩ :=
    TauCeti.exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le
      (E := EuclideanSpace ℝ (Fin n)) (-1) k
  refine ⟨|C|, fun ξ ↦ (hC ξ).trans ?_⟩
  calc C * (1 + ‖ξ‖ ^ 2) ^ ((-1 : ℝ) - k / 2)
      ≤ |C| * (1 + ‖ξ‖ ^ 2) ^ ((-1 : ℝ) - k / 2) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| * (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) := by
        gcongr
        · nlinarith [sq_nonneg ‖ξ‖]
        · linarith

private lemma exists_mihlin_resSym1 {n : ℕ} (N : ℕ) (j : Fin n) :
    ∃ A : ℝ≥0, ∀ k ≤ N, ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k (resSym1 j) ξ‖ ≤ (A : ℝ) / ‖ξ‖ ^ k := by
  have hlin : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin n) ↦ inner ℝ ξ (stdE j)) := by
    convert (innerSL ℝ (stdE j)).contDiff using 1
    ext ξ; exact real_inner_comm _ _
  have hg : ContDiff ℝ ∞
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦ inner ℝ ξ (stdE j) * (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ)) :=
    hlin.mul (Function.hasTemperateGrowth_one_add_norm_sq_rpow (EuclideanSpace ℝ (Fin n)) (-1)).1
  refine exists_mihlin_bound_of_bracket N hg ((2 * π : ℂ) * Complex.I) fun k _ ↦ ?_
  obtain ⟨C, hC⟩ :=
    TauCeti.exists_norm_iteratedFDeriv_inner_mul_one_add_norm_sq_rpow_le (stdE j) (-1) k
  refine ⟨|C|, fun ξ ↦ (hC ξ).trans ?_⟩
  calc C * (1 + ‖ξ‖ ^ 2) ^ ((-1 : ℝ) + 1 / 2 - k / 2)
      ≤ |C| * (1 + ‖ξ‖ ^ 2) ^ ((-1 : ℝ) + 1 / 2 - k / 2) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| * (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) := by
        gcongr
        · nlinarith [sq_nonneg ‖ξ‖]
        · linarith

private lemma exists_mihlin_resSym2 {n : ℕ} (N : ℕ) (k j : Fin n) :
    ∃ A : ℝ≥0, ∀ m ≤ N, ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 →
      ‖iteratedFDeriv ℝ m (resSym2 k j) ξ‖ ≤ (A : ℝ) / ‖ξ‖ ^ m := by
  let g1 : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun ξ ↦ inner ℝ ξ (stdE j) * (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ)
  have hlin : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin n) ↦ inner ℝ ξ (stdE j)) := by
    convert (innerSL ℝ (stdE j)).contDiff using 1
    ext ξ; exact real_inner_comm _ _
  have hg1 : ContDiff ℝ ∞ g1 :=
    hlin.mul (Function.hasTemperateGrowth_one_add_norm_sq_rpow (EuclideanSpace ℝ (Fin n)) (-1)).1
  have hfun : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      inner ℝ ξ (stdE k) * inner ℝ ξ (stdE j) * (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ)) =
      fun ξ ↦ g1 ξ • innerSL ℝ (stdE k) ξ := by
    ext ξ
    simp only [g1, innerSL_apply_apply, real_inner_comm, smul_eq_mul]
    ring
  have hg2 : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      inner ℝ ξ (stdE k) * inner ℝ ξ (stdE j) * (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ)) := by
    rw [hfun]
    exact hg1.smul (innerSL ℝ (stdE k)).contDiff
  refine exists_mihlin_bound_of_bracket N hg2 ((-(2 * π) ^ 2 : ℝ) : ℂ) fun m _ ↦ ?_
  rw [hfun]
  obtain ⟨C, hC⟩ :=
    (innerSL ℝ (stdE k)).exists_norm_iteratedFDeriv_smul_le_one_add_norm_sq_rpow
      (k := m) (ρ := -1 / 2) (hg1.of_le (mod_cast le_top)) (fun i _ ↦ by
        obtain ⟨Ci, hCi⟩ :=
          TauCeti.exists_norm_iteratedFDeriv_inner_mul_one_add_norm_sq_rpow_le (stdE j) (-1) i
        exact ⟨Ci, fun ξ ↦ (hCi ξ).trans_eq (by congr 1; ring_nf)⟩)
  refine ⟨C, fun ξ ↦ (hC ξ).trans_eq ?_⟩
  congr 1
  ring_nf

/-! ### 2. Distributional Identities and $L^p$ Multiplier Bounds -/

private lemma besselPotential_neg_two_eq {n : ℕ}
    (f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :
    TemperedDistribution.besselPotential (EuclideanSpace ℝ (Fin n)) ℂ (-2) f =
      TemperedDistribution.fourierMultiplierCLM ℂ (resSym0 (n := n)) f := by
  have hsym :
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (((1 + ‖ξ‖ ^ 2) ^ ((-2 : ℝ) / 2) : ℝ) : ℂ)) =
        resSym0 := by
    ext ξ
    simp only [resSym0]
    norm_num
  simp only [TemperedDistribution.besselPotential, hsym]

private lemma lineDeriv_besselPotential_neg_two_eq {n : ℕ} (j : Fin n)
    (f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∂_{stdE j} (TemperedDistribution.besselPotential (EuclideanSpace ℝ (Fin n)) ℂ (-2) f) =
      TemperedDistribution.fourierMultiplierCLM ℂ (resSym1 j) f := by
  rw [besselPotential_neg_two_eq, TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      hasTemperateGrowth_resSym0 (by fun_prop),
    ← smul_apply,
    ← TemperedDistribution.fourierMultiplierCLM_smul]
  · congr 2
    ext ξ
    simp [resSym0, resSym1, Pi.mul_apply, mul_comm, mul_assoc]
  · exact hasTemperateGrowth_resSym0.mul (by fun_prop)

private lemma besselPotential_neg_two_lineDeriv_eq {n : ℕ} (j : Fin n)
    (f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :
    TemperedDistribution.besselPotential (EuclideanSpace ℝ (Fin n)) ℂ (-2) (∂_{stdE j} f) =
      TemperedDistribution.fourierMultiplierCLM ℂ (resSym1 j) f := by
  rw [besselPotential_neg_two_eq, TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM,
    map_smul,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (by fun_prop) hasTemperateGrowth_resSym0,
    ← smul_apply,
    ← TemperedDistribution.fourierMultiplierCLM_smul]
  · congr 2
    ext ξ
    simp [resSym0, resSym1, Pi.mul_apply, mul_comm, mul_assoc]
  · exact Function.HasTemperateGrowth.mul (by fun_prop) hasTemperateGrowth_resSym0

private lemma lineDeriv_besselPotential_neg_two_lineDeriv_eq {n : ℕ} (k j : Fin n)
    (f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∂_{stdE k} (TemperedDistribution.besselPotential (EuclideanSpace ℝ (Fin n)) ℂ (-2)
        (∂_{stdE j} f)) =
      TemperedDistribution.fourierMultiplierCLM ℂ (resSym2 k j) f := by
  rw [besselPotential_neg_two_lineDeriv_eq, TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (hasTemperateGrowth_resSym1 j) (by fun_prop),
    ← smul_apply,
    ← TemperedDistribution.fourierMultiplierCLM_smul]
  · congr 2
    ext ξ
    simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, resSym1, resSym2, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination
      (4 * (π : ℂ) ^ 2 * (inner ℝ ξ (stdE k) : ℂ) * (inner ℝ ξ (stdE j) : ℂ) *
        (((1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ)) * hI2
  · exact (hasTemperateGrowth_resSym1 j).mul (by fun_prop)

private lemma exists_lp_resolvent_bounds {n : ℕ} [NeZero n] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ M : ℝ, 0 < M ∧
      (∀ f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n))),
        ∃ g : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n))),
          TemperedDistribution.fourierMultiplierCLM ℂ (resSym0 (n := n))
            (f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) = g ∧
          ‖g‖ ≤ M * ‖f‖) ∧
      (∀ j : Fin n, ∀ f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n))),
        ∃ g : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n))),
          TemperedDistribution.fourierMultiplierCLM ℂ (resSym1 j)
            (f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) = g ∧
          ‖g‖ ≤ M * ‖f‖) ∧
      (∀ k j : Fin n, ∀ f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n))),
        ∃ g : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n))),
          TemperedDistribution.fourierMultiplierCLM ℂ (resSym2 k j)
            (f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) = g ∧
          ‖g‖ ≤ M * ‖f‖) := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  let N : ℕ := n / 2 + 1
  have hN : finrank ℝ (EuclideanSpace ℝ (Fin n)) < 2 * N := by
    rw [finrank_euclideanSpace_fin]
    omega
  obtain ⟨C, hC⟩ :=
    TauCeti.exists_fourierMultiplierCLM_eq_and_norm_le_of_norm_iteratedFDeriv_le
      (V := EuclideanSpace ℝ (Fin n)) (F := ℂ) hN hp hp_top
  obtain ⟨A0, hA0⟩ := exists_mihlin_resSym0 (n := n) N
  choose A1 hA1 using exists_mihlin_resSym1 (n := n) N
  choose A2 hA2 using exists_mihlin_resSym2 (n := n) N
  let Amax : ℝ := 1 + (A0 : ℝ) + ∑ j : Fin n, (A1 j : ℝ) +
    ∑ k : Fin n, ∑ j : Fin n, (A2 k j : ℝ)
  let M : ℝ := ((C : ℝ) + 1) * Amax
  have hMpos : 0 < M := by positivity
  refine ⟨M, hMpos, ?_, ?_, ?_⟩
  · intro f
    obtain ⟨g, hg, hgn⟩ := hC hasTemperateGrowth_resSym0 hA0 f
    refine ⟨g, hg, hgn.trans ?_⟩
    have hA0_le : (A0 : ℝ) ≤ Amax := by
      dsimp only [Amax]
      have h1 : 0 ≤ ∑ j : Fin n, (A1 j : ℝ) := Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _
      have h2 : 0 ≤ ∑ k : Fin n, ∑ j : Fin n, (A2 k j : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _
      linarith
    have hCM : (C : ℝ) * (A0 : ℝ) ≤ M := by
      dsimp only [M]
      nlinarith [NNReal.coe_nonneg C, NNReal.coe_nonneg A0]
    exact mul_le_mul_of_nonneg_right hCM (norm_nonneg f)
  · intro j f
    obtain ⟨g, hg, hgn⟩ := hC (hasTemperateGrowth_resSym1 j) (hA1 j) f
    refine ⟨g, hg, hgn.trans ?_⟩
    have hA1_le : (A1 j : ℝ) ≤ Amax := by
      dsimp only [Amax]
      have h1 : (A1 j : ℝ) ≤ ∑ i : Fin n, (A1 i : ℝ) :=
        Finset.single_le_sum (fun i _ ↦ NNReal.coe_nonneg (A1 i)) (Finset.mem_univ j)
      have h2 : 0 ≤ ∑ k : Fin n, ∑ i : Fin n, (A2 k i : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _
      linarith [NNReal.coe_nonneg A0]
    have hCM : (C : ℝ) * (A1 j : ℝ) ≤ M := by
      dsimp only [M]
      nlinarith [NNReal.coe_nonneg C, NNReal.coe_nonneg (A1 j)]
    exact mul_le_mul_of_nonneg_right hCM (norm_nonneg f)
  · intro k j f
    obtain ⟨g, hg, hgn⟩ := hC (hasTemperateGrowth_resSym2 k j) (hA2 k j) f
    refine ⟨g, hg, hgn.trans ?_⟩
    have hA2_le : (A2 k j : ℝ) ≤ Amax := by
      dsimp only [Amax]
      have h1 : 0 ≤ ∑ i : Fin n, (A1 i : ℝ) := Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _
      have hinner : (A2 k j : ℝ) ≤ ∑ i : Fin n, (A2 k i : ℝ) :=
        Finset.single_le_sum (fun i _ ↦ NNReal.coe_nonneg (A2 k i)) (Finset.mem_univ j)
      have h2 : ∑ i : Fin n, (A2 k i : ℝ) ≤ ∑ l : Fin n, ∑ i : Fin n, (A2 l i : ℝ) :=
        Finset.single_le_sum (fun l _ ↦ Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _)
          (Finset.mem_univ k)
      linarith [NNReal.coe_nonneg A0]
    have hCM : (C : ℝ) * (A2 k j : ℝ) ≤ M := by
      dsimp only [M]
      nlinarith [NNReal.coe_nonneg C, NNReal.coe_nonneg (A2 k j)]
    exact mul_le_mul_of_nonneg_right hCM (norm_nonneg f)

end ResolventSymbols

/-! ### 3. Whole-Space Sobolev Gain for $H^{1,t}(\mathbb{R}^n)$ -/

section SobolevGain

/-- Coordinate projection of a `MemLp` vector field on $\mathbb{R}^n$. -/
private lemma memLp_coord {n : ℕ} {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : MemLp f p volume) (j : Fin n) :
    MemLp (fun x ↦ f x j) p volume := by
  simpa [Function.comp_def] using (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hf

/-- Assemble `MemLp` of a vector field on $\mathbb{R}^n$ from its coordinates. -/
private lemma memLp_euclidean_of_coords {n : ℕ} {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ∀ j : Fin n, MemLp (fun x ↦ f x j) p volume) :
    MemLp f p volume := by
  have heq : f = fun x ↦ ∑ j : Fin n, f x j • stdE j :=
    funext fun x ↦ (sum_coord_smul_stdE (f x)).symm
  rw [heq]
  refine memLp_finsetSum Finset.univ fun j _ ↦ ?_
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (stdE j)
  simpa [L, Function.comp_def] using L.comp_memLp' (hf j)

/-- Pointwise $L^t \cap L^s \subseteq L^{t_1}$ interpolation for $0 < t \le t_1 \le s$. -/
private lemma memLp_of_memLp_le_of_memLp_ge {α : Type*} [MeasurableSpace α]
    {F : Type*} [NormedAddCommGroup F]
    {μ : Measure α} {f : α → F} {t t₁ s : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ t₁) (ht₁_le : t₁ ≤ s)
    (hft : MemLp f (ENNReal.ofReal t) μ) (hfs : MemLp f (ENNReal.ofReal s) μ) :
    MemLp f (ENNReal.ofReal t₁) μ := by
  have ht₁0 : 0 < t₁ := lt_of_lt_of_le ht0 ht_le
  have hs0 : 0 < s := lt_of_lt_of_le ht₁0 ht₁_le
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [ht₁0]) ENNReal.ofReal_ne_top
    hft.aestronglyMeasurable, ENNReal.toReal_ofReal ht₁0.le]
  have hpt : ∀ x, ‖f x‖ₑ ^ t₁ ≤ ‖f x‖ₑ ^ t + ‖f x‖ₑ ^ s := fun x ↦ by
    rcases le_or_gt ‖f x‖ₑ 1 with hle | hgt
    · exact (ENNReal.rpow_le_rpow_of_exponent_ge hle ht_le).trans le_self_add
    · exact (ENNReal.rpow_le_rpow_of_exponent_le hgt.le ht₁_le).trans le_add_self
  have hlt_t : ∫⁻ x, ‖f x‖ₑ ^ t ∂μ < (∞ : ℝ≥0∞) := by
    have h := hft.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [ht0]) ENNReal.ofReal_ne_top
      hft.aestronglyMeasurable, ENNReal.toReal_ofReal ht0.le] at h
    exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.2 ht0)).1 h
  have hlt_s : ∫⁻ x, ‖f x‖ₑ ^ s ∂μ < (∞ : ℝ≥0∞) := by
    have h := hfs.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hs0]) ENNReal.ofReal_ne_top
      hfs.aestronglyMeasurable, ENNReal.toReal_ofReal hs0.le] at h
    exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.2 hs0)).1 h
  have hlt_t₁ : ∫⁻ x, ‖f x‖ₑ ^ t₁ ∂μ < (∞ : ℝ≥0∞) := by
    calc ∫⁻ x, ‖f x‖ₑ ^ t₁ ∂μ
        ≤ ∫⁻ x, (‖f x‖ₑ ^ t + ‖f x‖ₑ ^ s) ∂μ := lintegral_mono hpt
      _ = (∫⁻ x, ‖f x‖ₑ ^ t ∂μ) + (∫⁻ x, ‖f x‖ₑ ^ s ∂μ) :=
          lintegral_add_left' (hft.aestronglyMeasurable.eNorm.pow_const t) _
      _ < (∞ : ℝ≥0∞) := ENNReal.add_lt_top.2 ⟨hlt_t, hlt_s⟩
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt_t₁.ne

/-- Assemble `HasWeakFDerivOn volume ⊤ u (fun x ↦ innerSL ℝ (g x))` on $\mathbb{R}^n$ from
coordinatewise weak directional derivatives along the standard orthonormal basis vectors
`EuclideanSpace.single j 1`. -/
theorem hasWeakFDerivOn_of_basis_lineDeriv {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : LocallyIntegrableOn u (⊤ : Opens (EuclideanSpace ℝ (Fin n))) volume)
    (hg : ∀ j : Fin n, HasWeakLineDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) u
      (fun x ↦ g x j) (EuclideanSpace.single j 1)) :
    HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) u
      (fun x ↦ innerSL ℝ (g x)) := by
  rw [hasWeakFDerivOn_iff]
  intro v
  have hgv_loc : LocallyIntegrableOn (fun x ↦ innerSL ℝ (g x) v)
      (⊤ : Opens (EuclideanSpace ℝ (Fin n))) volume := by
    have hfun : (fun x ↦ innerSL ℝ (g x) v) = fun x ↦ ∑ j : Fin n, v j * g x j := by
      ext x
      conv_lhs => rw [innerSL_apply_apply, ← sum_coord_smul_stdE v, inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_right, inner_stdE_right, mul_comm]
    rw [hfun, Opens.coe_top, locallyIntegrableOn_univ]
    exact locallyIntegrable_finsetSum Finset.univ fun j _ ↦ by
      have h0 := (hg j).locallyIntegrableOn_deriv.smul (v j)
      rwa [Opens.coe_top, locallyIntegrableOn_univ] at h0
  rw [hasWeakLineDerivOn_iff hu hgv_loc]
  intro φ hφ hφc hφs
  have hline : ∀ x, lineDeriv ℝ φ x v = ∑ j : Fin n, v j * lineDeriv ℝ φ x (stdE j) := fun x ↦ by
    have hdiff : DifferentiableAt ℝ φ x := hφ.differentiable (by simp) x
    conv_lhs => rw [hdiff.lineDeriv_eq_fderiv, ← sum_coord_smul_stdE v, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, hdiff.lineDeriv_eq_fderiv]
  have hinner : ∀ x, innerSL ℝ (g x) v = ∑ j : Fin n, v j * g x j := fun x ↦ by
    conv_lhs => rw [innerSL_apply_apply, ← sum_coord_smul_stdE v, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_right, inner_stdE_right, mul_comm]
  have hu_loc : LocallyIntegrable u volume := by
    rwa [Opens.coe_top, locallyIntegrableOn_univ] at hu
  have hintL : ∀ j : Fin n,
      Integrable (fun x ↦ (v j * lineDeriv ℝ φ x (stdE j)) • u x) volume := fun j ↦ by
    have hψc : HasCompactSupport (fun x ↦ v j * lineDeriv ℝ φ x (stdE j)) :=
      (hφc.fderiv ℝ).mono fun x hx ↦ by
        simp only [Function.mem_support, ne_eq] at hx ⊢
        intro h0
        apply hx
        rw [(hφ.differentiable (by simp) x).lineDeriv_eq_fderiv, h0, zero_apply, mul_zero]
    have hψcont : Continuous (fun x ↦ v j * lineDeriv ℝ φ x (stdE j)) := by
      have heq : (fun x ↦ v j * lineDeriv ℝ φ x (stdE j)) =
          fun x ↦ v j * fderiv ℝ φ x (stdE j) := funext fun x ↦ by
        rw [(hφ.differentiable (by simp) x).lineDeriv_eq_fderiv]
      rw [heq]
      exact continuous_const.mul
        ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
    exact hu_loc.integrable_smul_left_of_hasCompactSupport hψcont hψc
  have hintR : ∀ j : Fin n, Integrable (fun x ↦ φ x • (v j * g x j)) volume := fun j ↦ by
    have hgj : LocallyIntegrable (fun x ↦ g x j) volume := by
      have h0 := (hg j).locallyIntegrableOn_deriv
      rwa [Opens.coe_top, locallyIntegrableOn_univ] at h0
    have hcont : Continuous (fun x ↦ φ x * v j) := hφ.continuous.mul continuous_const
    have hsupp : HasCompactSupport (fun x ↦ φ x * v j) := hφc.mul_right
    have heq : (fun x ↦ φ x • (v j * g x j)) = fun x ↦ (φ x * v j) • g x j := by
      ext x; simp [smul_eq_mul]; ring
    rw [heq]
    exact hgj.integrable_smul_left_of_hasCompactSupport hcont hsupp
  calc ∫ x, lineDeriv ℝ φ x v • u x
      = ∫ x, ∑ j : Fin n, (v j * lineDeriv ℝ φ x (stdE j)) • u x := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [hline x, Finset.sum_smul]
    _ = ∑ j : Fin n, ∫ x, (v j * lineDeriv ℝ φ x (stdE j)) • u x :=
          integral_finsetSum Finset.univ fun j _ ↦ hintL j
    _ = ∑ j : Fin n, v j * ∫ x, lineDeriv ℝ φ x (stdE j) • u x := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          simp [smul_eq_mul, mul_assoc]
    _ = ∑ j : Fin n, v j * (-∫ x, φ x • g x j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [stdE]
          rw [(hasWeakLineDerivOn_iff hu (hg j).locallyIntegrableOn_deriv).1 (hg j) φ hφ hφc hφs]
    _ = -∑ j : Fin n, ∫ x, φ x • (v j * g x j) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_neg, ← integral_const_mul]
          congr 1
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          simp [smul_eq_mul]; ring
    _ = -∫ x, ∑ j : Fin n, φ x • (v j * g x j) := by
          rw [integral_finsetSum Finset.univ fun j _ ↦ hintR j]
    _ = -∫ x, φ x • innerSL ℝ (g x) v := by
          congr 1
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [hinner x, Finset.smul_sum]

/-- Any $v \in L^t(\mathbb{R}^n; \mathbb{C})$ ($1 < t < n$) lying in the Bessel-potential space
$H^{1,t}(\mathbb{R}^n)$ belongs to $L^{t_1}(\mathbb{R}^n; \mathbb{C})$ for every
$t \le t_1 \le \frac{n t}{n - t}$. -/
theorem memLp_of_memSobolev_one {n : ℕ} {t t₁ : ℝ} [Fact (1 ≤ ENNReal.ofReal t)]
    (ht1 : 1 < t) (htn : t < (n : ℝ)) (ht_le : t ≤ t₁)
    (ht₁_le : t₁ ≤ (n : ℝ) * t / ((n : ℝ) - t))
    (v : Lp ℂ (ENNReal.ofReal t) (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hv : TemperedDistribution.MemSobolev 1 (ENNReal.ofReal t)
      (v : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) :
    MemLp (v : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal t₁) volume := by
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hn_pos : (0 : ℝ) < n := ht0.trans htn
  have htstar_pos : 0 < (n : ℝ) * t / ((n : ℝ) - t) :=
    div_pos (mul_pos hn_pos ht0) (sub_pos.2 htn)
  let pt : ℝ≥0∞ := ENNReal.ofReal t
  let ptstar : ℝ≥0∞ := ENNReal.ofReal ((n : ℝ) * t / ((n : ℝ) - t))
  have hpt1 : 1 < pt := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
    exact (ENNReal.ofReal_lt_ofReal_iff ht0).2 ht1
  have hpt_top : pt ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hptstar_top : ptstar ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hexp : ptstar⁻¹ + (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0∞)⁻¹ = pt⁻¹ := by
    rw [finrank_euclideanSpace_fin]
    have hn_cast : (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) := by simp
    rw [hn_cast, ← ENNReal.ofReal_inv_of_pos htstar_pos,
      ← ENNReal.ofReal_inv_of_pos hn_pos,
      ← ENNReal.ofReal_inv_of_pos ht0,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    have hnt_ne : (n : ℝ) - t ≠ 0 := (sub_pos.2 htn).ne'
    field_simp
    ring
  have _ : Fact (1 ≤ ptstar) := ⟨one_le_of_inv_add_eq_inv hexp⟩
  -- Extract `L^t` directional derivatives `w j` along the standard basis.
  have hderiv : ∀ j : Fin n, ∃ w : Lp ℂ pt (volume : Measure (EuclideanSpace ℝ (Fin n))),
      ∂_{stdE j} (v : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
        (w : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := fun j ↦ by
    have h0 := (TemperedDistribution.memSobolev_add_one_iff hpt1 hpt_top (s := 0)).1
      (by simpa using hv)
    exact TemperedDistribution.memSobolev_zero_iff.1 (h0.2 (stdE j))
  choose w hw using hderiv
  have hw_line : ∀ j : Fin n,
      HasWeakLineDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) v (w j) (stdE j) :=
    fun j ↦ (hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_eq v (w j) (stdE j)).2 (hw j)
  -- Real-part and imaginary-part Sobolev gain via whole-space `W1p.sobolevEmbeddingTopL`.
  have hpart : ∀ (L : ℂ →L[ℝ] ℝ),
      MemLp (fun x ↦ L (v x)) (ENNReal.ofReal t₁) volume := fun L ↦ by
    let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ L (v x)
    let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun x ↦ WithLp.toLp 2 fun j : Fin n ↦ L (w j x)
    have hu_mem : MemLp u pt volume := L.comp_memLp' (Lp.memLp v)
    have hg_mem : MemLp g pt volume :=
      memLp_euclidean_of_coords fun j ↦ L.comp_memLp' (Lp.memLp (w j))
    have hu_loc : LocallyIntegrableOn u (⊤ : Opens (EuclideanSpace ℝ (Fin n))) volume :=
      (hu_mem.locallyIntegrable Fact.out).locallyIntegrableOn _
    have hweak : HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) u
        (fun x ↦ innerSL ℝ (g x)) :=
      hasWeakFDerivOn_of_basis_lineDeriv hu_loc fun j ↦ (hw_line j).clm_comp L
    have hu_mem_top :
        MemLp u pt (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)) := by
      simpa [Opens.coe_top] using hu_mem
    have hg_mem_top :
        MemLp g pt (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)) := by
      simpa [Opens.coe_top] using hg_mem
    let uW : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) pt :=
      W1p.mk (hu_mem_top.toLp u) (hg_mem_top.toLp g)
        ((hweak.congr_ae hu_mem_top.coeFn_toLp.symm).congr_ae_deriv
          (hg_mem_top.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx]))
    let uEmb := W1p.sobolevEmbeddingTopL hptstar_top hexp uW
    have hu_ae : (uEmb : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] u := by
      have h1 : (uEmb : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
          (W1p.value uW : EuclideanSpace ℝ (Fin n) → ℝ) := by
        simpa [Opens.coe_top, Measure.restrict_univ] using
          W1p.coeFn_sobolevEmbeddingTopL hptstar_top hexp uW
      have h2 : (W1p.value uW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] u := by
        have hv_eq : W1p.value uW = hu_mem_top.toLp u := W1p.value_mk _ _ _
        rw [hv_eq]
        simpa [Opens.coe_top, Measure.restrict_univ] using hu_mem_top.coeFn_toLp
      exact h1.trans h2
    have huEmb_mem : MemLp (uEmb : EuclideanSpace ℝ (Fin n) → ℝ) ptstar volume := by
      simpa [Opens.coe_top] using Lp.memLp uEmb
    have hu_star : MemLp u ptstar volume := huEmb_mem.ae_eq hu_ae
    exact memLp_of_memLp_le_of_memLp_ge ht0 ht_le ht₁_le hu_mem hu_star
  have hre := Complex.ofRealCLM.comp_memLp' (hpart Complex.reCLM)
  have him := (Complex.I • Complex.ofRealCLM).comp_memLp' (hpart Complex.imCLM)
  refine (hre.add him).ae_eq (ae_of_all _ fun x ↦ ?_)
  change ((v x).re : ℂ) + Complex.I * ((v x).im : ℂ) = v x
  rw [mul_comm Complex.I, Complex.re_add_im]

end SobolevGain

/-! ### 4. Small-Perturbation Whole-Space Divergence-Form Bootstrap -/

section Bootstrap

/-- Helper: if `E` is bounded a.e. by `δ` and `g ∈ L^p`, then `x ↦ E x (g x)` lies in `L^p`. -/
private lemma memLp_clm_apply_of_ae_bound {n : ℕ} {p : ℝ≥0∞} {δ : ℝ} (hδ : 0 ≤ δ)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE_meas : AEStronglyMeasurable E volume)
    (hE_bd : ∀ᵐ x ∂volume, ‖E x‖ ≤ δ)
    (hg : MemLp g p volume) :
    MemLp (fun x ↦ E x (g x)) p volume := by
  have hmeas : AEStronglyMeasurable (fun x ↦ E x (g x)) volume :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hE_meas.prodMk hg.aestronglyMeasurable)
  refine (hg.const_smul δ).mono hmeas (hE_bd.mono fun x hx ↦ ?_)
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hδ]
  exact ((E x).le_opNorm (g x)).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

/-- Simultaneous Banach contraction transfer between `L^{pt}` and `L^{pt₁}` via `𝓢'`. -/
private lemma picard_transfer_memLp {n : ℕ} {pt pt₁ : ℝ≥0∞} [Fact (1 ≤ pt)] [Fact (1 ≤ pt₁)]
    (Φt : (Fin n → Lp ℂ pt (volume : Measure (EuclideanSpace ℝ (Fin n)))) →
      (Fin n → Lp ℂ pt (volume : Measure (EuclideanSpace ℝ (Fin n)))))
    (Φt₁ : (Fin n → Lp ℂ pt₁ (volume : Measure (EuclideanSpace ℝ (Fin n)))) →
      (Fin n → Lp ℂ pt₁ (volume : Measure (EuclideanSpace ℝ (Fin n)))))
    (gC : Fin n → Lp ℂ pt (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hΦt_lip : ∀ G₁ G₂, ‖Φt G₁ - Φt G₂‖ ≤ (1 / 2 : ℝ) * ‖G₁ - G₂‖)
    (hΦt₁_lip : ∀ G₁ G₂, ‖Φt₁ G₁ - Φt₁ G₂‖ ≤ (1 / 2 : ℝ) * ‖G₁ - G₂‖)
    (hgC_fixed : Φt gC = gC)
    (hstep_S : ∀ (Gt : Fin n → Lp ℂ pt (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (Gt₁ : Fin n → Lp ℂ pt₁ (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      (∀ k : Fin n, Lp.toTemperedDistribution (Gt k) = Lp.toTemperedDistribution (Gt₁ k)) →
      ∀ k : Fin n,
        Lp.toTemperedDistribution (Φt Gt k) = Lp.toTemperedDistribution (Φt₁ Gt₁ k)) :
    ∃ Gstar : Fin n → Lp ℂ pt₁ (volume : Measure (EuclideanSpace ℝ (Fin n))),
      ∀ k : Fin n, Lp.toTemperedDistribution (gC k) = Lp.toTemperedDistribution (Gstar k) := by
  let Gt : ℕ → (Fin n → Lp ℂ pt (volume : Measure (EuclideanSpace ℝ (Fin n)))) :=
    fun m ↦ Φt^[m] 0
  let Gt₁ : ℕ → (Fin n → Lp ℂ pt₁ (volume : Measure (EuclideanSpace ℝ (Fin n)))) :=
    fun m ↦ Φt₁^[m] 0
  have hGt_eq_S : ∀ m (k : Fin n),
      Lp.toTemperedDistribution (Gt m k) = Lp.toTemperedDistribution (Gt₁ m k) := by
    intro m
    induction m with
    | zero => intro k; simp [Gt, Gt₁]
    | succ m ih =>
      intro k
      simpa only [Gt, Gt₁, Function.iterate_succ_apply'] using hstep_S (Gt m) (Gt₁ m) ih k
  have hGt_dist : ∀ m, ‖Gt m - gC‖ ≤ (1 / 2 : ℝ) ^ m * ‖gC‖ := by
    intro m
    induction m with
    | zero => simp [Gt]
    | succ m ih =>
      have h1 : Gt (m + 1) - gC = Φt (Gt m) - Φt gC := by
        rw [hgC_fixed]; simp [Gt, Function.iterate_succ_apply']
      rw [h1, pow_succ', mul_assoc]
      exact (hΦt_lip (Gt m) gC).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have hGt_tendsto : Tendsto Gt atTop (𝓝 gC) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hGt_dist ?_
    have h0 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m * ‖gC‖) atTop (𝓝 (0 * ‖gC‖)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
    simpa using h0
  have hGt₁_step : ∀ m, dist (Gt₁ m) (Gt₁ (m + 1)) ≤ ‖Φt₁ 0‖ * (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero =>
      change dist 0 (Φt₁ 0) ≤ ‖Φt₁ 0‖ * (1 / 2 : ℝ) ^ 0
      rw [dist_zero_left, pow_zero, mul_one]
    | succ m ih =>
      rw [dist_eq_norm] at ih ⊢
      have h1 : Gt₁ (m + 1) - Gt₁ (m + 2) = Φt₁ (Gt₁ m) - Φt₁ (Gt₁ (m + 1)) := by
        simp [Gt₁, Function.iterate_succ_apply']
      rw [h1, pow_succ]
      calc ‖Φt₁ (Gt₁ m) - Φt₁ (Gt₁ (m + 1))‖
          ≤ (1 / 2 : ℝ) * ‖Gt₁ m - Gt₁ (m + 1)‖ := hΦt₁_lip _ _
        _ ≤ (1 / 2 : ℝ) * (‖Φt₁ 0‖ * (1 / 2 : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = ‖Φt₁ 0‖ * ((1 / 2 : ℝ) ^ m * (1 / 2)) := by ring
  have hGt₁_cauchy : CauchySeq Gt₁ :=
    cauchySeq_of_le_geometric (1 / 2) ‖Φt₁ 0‖ (by norm_num) fun m ↦ by
      simpa [mul_comm] using hGt₁_step m
  obtain ⟨Gstar, hGstar⟩ := cauchySeq_tendsto_of_complete hGt₁_cauchy
  refine ⟨Gstar, fun k ↦ ?_⟩
  have h1 : Tendsto (fun m ↦ Lp.toTemperedDistribution (Gt m k)) atTop
      (𝓝 (Lp.toTemperedDistribution (gC k))) :=
    (Lp.toTemperedDistributionCLM ℂ volume pt).continuous.continuousAt.tendsto.comp
      ((continuous_apply k).continuousAt.tendsto.comp hGt_tendsto)
  have h2 : Tendsto (fun m ↦ Lp.toTemperedDistribution (Gt₁ m k)) atTop
      (𝓝 (Lp.toTemperedDistribution (Gstar k))) :=
    (Lp.toTemperedDistributionCLM ℂ volume pt₁).continuous.continuousAt.tendsto.comp
      ((continuous_apply k).continuousAt.tendsto.comp hGstar)
  have h1' : Tendsto (fun m ↦ Lp.toTemperedDistribution (Gt₁ m k)) atTop
      (𝓝 (Lp.toTemperedDistribution (gC k))) := by
    simpa only [hGt_eq_S] using h1
  exact tendsto_nhds_unique h1' h2

/-- Convert the divergence-form weak formulation on $\mathbb{R}^n$ into Bessel-potential
fixed-point identities for `u` and `∇ u` in `𝓢'(EuclideanSpace ℝ (Fin n), ℂ)`. -/
private lemma wholeSpace_div_resolvent_eq {n : ℕ} {pt : ℝ≥0∞} [Fact (1 ≤ pt)] {δ : ℝ}
    (hδ_pos : 0 < δ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_wfd : HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) u
      (fun x ↦ innerSL ℝ (g x)))
    (hu_mem : MemLp u pt volume) (hg_mem : MemLp g pt volume)
    (hE_meas : AEStronglyMeasurable E volume) (hE_bd : ∀ᵐ x ∂volume, ‖E x‖ ≤ δ)
    (hFt : MemLp F pt volume) (hh_mem : MemLp h pt volume)
    (hweak : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
      ∫ x, (⟪g x + E x (g x), ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ + u x * φ x) =
        (∫ x, ⟪F x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ) + ∫ x, h x * φ x)
    (hEgF_mem : MemLp (fun x ↦ E x (g x) - F x) pt volume)
    (hhtilde_mem : MemLp (fun x ↦ ((2 * π) ^ 2)⁻¹ * h x + (1 - ((2 * π) ^ 2)⁻¹) * u x)
      pt volume) :
    let cπ : ℝ := ((2 * π) ^ 2)⁻¹
    let uC : Lp ℂ pt volume := Complex.ofRealCLM.compLp (hu_mem.toLp u)
    let gC : Fin n → Lp ℂ pt volume :=
      fun j ↦ Complex.ofRealCLM.compLp ((memLp_coord hg_mem j).toLp (fun x ↦ g x j))
    let EgFC : Fin n → Lp ℂ pt volume :=
      fun j ↦ Complex.ofRealCLM.compLp ((memLp_coord hEgF_mem j).toLp (fun x ↦ (E x (g x) - F x) j))
    let htildeC : Lp ℂ pt volume := Complex.ofRealCLM.compLp (hhtilde_mem.toLp _)
    (uC : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
      (cπ : ℂ) • (∑ j : Fin n, TemperedDistribution.fourierMultiplierCLM ℂ (resSym1 j)
        (EgFC j : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) +
      TemperedDistribution.fourierMultiplierCLM ℂ (resSym0 (n := n))
        (htildeC : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) ∧
    ∀ k : Fin n, (gC k : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
      (cπ : ℂ) • (∑ j : Fin n, TemperedDistribution.fourierMultiplierCLM ℂ (resSym2 k j)
        (EgFC j : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) +
      TemperedDistribution.fourierMultiplierCLM ℂ (resSym1 k)
        (htildeC : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
  let cπ : ℝ := ((2 * π) ^ 2)⁻¹
  let uLp : Lp ℝ pt volume := hu_mem.toLp u
  let uC : Lp ℂ pt volume := Complex.ofRealCLM.compLp uLp
  let gLp : Fin n → Lp ℝ pt volume := fun j ↦ (memLp_coord hg_mem j).toLp (fun x ↦ g x j)
  let gC : Fin n → Lp ℂ pt volume := fun j ↦ Complex.ofRealCLM.compLp (gLp j)
  have hEg_mem : MemLp (fun x ↦ E x (g x)) pt volume :=
    memLp_clm_apply_of_ae_bound hδ_pos.le hE_meas hE_bd hg_mem
  let EgF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ E x (g x) - F x
  let EgFLp : Fin n → Lp ℝ pt volume := fun j ↦ (memLp_coord hEgF_mem j).toLp (fun x ↦ EgF x j)
  let EgFC : Fin n → Lp ℂ pt volume := fun j ↦ Complex.ofRealCLM.compLp (EgFLp j)
  let htilde : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ cπ * h x + (1 - cπ) * u x
  let htildeLp : Lp ℝ pt volume := hhtilde_mem.toLp htilde
  let htildeC : Lp ℂ pt volume := Complex.ofRealCLM.compLp htildeLp
  -- Coordinatewise weak derivatives of `u` match `gC j` as tempered distributions.
  have hduC : ∀ j : Fin n,
      ∂_{stdE j} (uC : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
        (gC j : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := fun j ↦ by
    refine (hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_ofReal_eq
      uLp (gLp j) (stdE j)).1 ?_
    have h1 : HasWeakLineDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) u
        (fun x ↦ g x j) (stdE j) := by
      have h0 := hu_wfd.hasWeakLineDerivOn (stdE j)
      exact h0.congr_ae_deriv (ae_of_all _ fun x ↦ by
        simp [innerSL_apply_apply, inner_stdE_right])
    refine (h1.congr_ae ?_).congr_ae_deriv ?_
    · rw [Opens.coe_top, Measure.restrict_univ]
      exact hu_mem.coeFn_toLp.symm
    · rw [Opens.coe_top, Measure.restrict_univ]
      exact (memLp_coord hg_mem j).coeFn_toLp.symm
  -- Prove `J² uC = cπ • ∑ j, ∂_{e_j} (EgFC j) + htildeC` in `𝓢'(ℝⁿ, ℂ)`.
  have hJ2_eq :
      TemperedDistribution.besselPotential (EuclideanSpace ℝ (Fin n)) ℂ 2
          (uC : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
        (cπ : ℂ) • (∑ j : Fin n, ∂_{stdE j} (EgFC j : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) +
          (htildeC : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
    apply TemperedDistribution.ext_real
    intro φ hφc
    let φC : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := φ.postcompCLM Complex.ofRealCLM
    let φD : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) :=
      TestFunction.mk φ (φ.smooth ⊤) hφc (subset_univ _)
    have hgrad_coord : ∀ (j : Fin n) (x : EuclideanSpace ℝ (Fin n)),
        (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) j =
          lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (stdE j) := fun j x ↦ by
      rw [← inner_stdE_right (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) j, inner_gradient_left,
        (φ.smooth ⊤ |>.differentiable (by simp) x).lineDeriv_eq_fderiv]
    have hline_φC : ∀ (j : Fin n) (x : EuclideanSpace ℝ (Fin n)),
        (∂_{stdE j} φC) x =
          Complex.ofReal (lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (stdE j)) :=
      fun j x ↦ by
        simp [φC, TauCeti.lineDerivOp_postcompCLM, SchwartzMap.lineDerivOp_apply]
    have heval_deriv : ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : MemLp f pt volume) (j : Fin n),
        (∂_{stdE j} ((Complex.ofRealCLM.compLp (hf.toLp f) : Lp ℂ pt volume) :
            𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) φC =
          -(((∫ x, (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) j * f x : ℝ) : ℂ)) := fun f hf j ↦ by
      rw [TemperedDistribution.lineDerivOp_apply_apply, map_neg,
        Lp.toTemperedDistribution_ofRealCLM_compLp_apply]
      have heq_int : ∫ x, (∂_{stdE j} φC) x * ((hf.toLp f x : ℝ) : ℂ) =
          ((∫ x, (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) j * f x : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        refine integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ ?_)
        dsimp only
        rw [hline_φC j x, hgrad_coord j x, hx, Complex.ofReal_mul]
      rw [heq_int]
    -- Helper: integrability of `φ * f` and `⟪v, ∇φ⟫` against `L^t` functions.
    have hint_φ : ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ}, MemLp f pt volume →
        Integrable (fun x ↦ f x * φ x) volume := fun {f} hf ↦ by
      have hf_loc : LocallyIntegrable f volume := hf.locallyIntegrable Fact.out
      have h1 : Integrable (fun x ↦ φ x • f x) volume :=
        hf_loc.integrable_smul_left_of_hasCompactSupport φ.continuous hφc
      exact h1.congr (ae_of_all _ fun x ↦ by simp [smul_eq_mul, mul_comm])
    have hint_grad_coord :
        ∀ {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}, MemLp v pt volume →
          ∀ j : Fin n,
            Integrable (fun x ↦ (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) j * v x j) volume :=
      fun {v} hv j ↦ by
        have hloc : LocallyIntegrable (fun x ↦ v x j) volume :=
          (memLp_coord hv j).locallyIntegrable Fact.out
        have hcont : Continuous (fun x ↦ (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) j) := by
          have heq : (fun x ↦ (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) j) =
              fun x ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (stdE j) := funext fun x ↦ by
            rw [hgrad_coord j x, (φ.smooth ⊤ |>.differentiable (by simp) x).lineDeriv_eq_fderiv]
          rw [heq]
          exact ((φ.smooth ⊤).continuous_fderiv (by simp)).clm_apply continuous_const
        have hsupp : HasCompactSupport (fun x ↦ (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) j) :=
          (hφc.fderiv ℝ).mono fun x hx ↦ by
            simp only [Function.mem_support, ne_eq] at hx ⊢
            intro h0
            apply hx
            rw [hgrad_coord j x, (φ.smooth ⊤ |>.differentiable (by simp) x).lineDeriv_eq_fderiv,
              h0, zero_apply]
        simpa [smul_eq_mul] using
          hloc.integrable_smul_left_of_hasCompactSupport hcont hsupp
    have hsum_inner :
        ∀ {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}, MemLp v pt volume →
          ∑ j : Fin n, ∫ x, (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) j * v x j =
            ∫ x, ⟪v x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ := fun {v} hv ↦ by
      rw [← integral_finsetSum Finset.univ fun j _ ↦ hint_grad_coord hv j]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct]
    -- Compute LHS on `φC`.
    have hΔuC : Δ (uC : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
        ∑ j : Fin n, ∂_{stdE j} (gC j : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
      rw [TemperedDistribution.laplacian_eq_sum (EuclideanSpace.basisFun (Fin n) ℝ)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← stdE_eq_basisFun j, hduC j]
    have hLHS : (TemperedDistribution.besselPotential (EuclideanSpace ℝ (Fin n)) ℂ 2
          (uC : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) φC =
        (((∫ x, u x * φ x) +
          cπ * (∫ x, ⟪g x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ) : ℝ) : ℂ) := by
      rw [TemperedDistribution.besselPotential_two_eq_sub_laplacian, hΔuC]
      simp only [sub_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, Complex.real_smul]
      rw [Lp.toTemperedDistribution_ofRealCLM_compLp_apply_postcompCLM]
      have hu_int : ∫ x, φ x * uLp x = ∫ x, u x * φ x :=
        integral_congr_ae (hu_mem.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx, mul_comm])
      rw [hu_int]
      have hsum_g : ∑ j : Fin n,
            (∂_{stdE j} (gC j : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) φC =
          -((∫ x, ⟪g x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ : ℝ) : ℂ) := by
        have h1 : ∑ j : Fin n, (∂_{stdE j} (gC j : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) φC =
            ∑ j : Fin n, -(((∫ x, (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) j * g x j : ℝ) : ℂ)) :=
          Finset.sum_congr rfl fun j _ ↦ heval_deriv (fun x ↦ g x j) (memLp_coord hg_mem j) j
        rw [h1, Finset.sum_neg_distrib, ← Complex.ofReal_sum, hsum_inner hg_mem]
      rw [hsum_g]
      push_cast [cπ]
      ring
    -- Compute RHS on `φC`.
    have hRHS :
        (((cπ : ℂ) • (∑ j : Fin n, ∂_{stdE j} (EgFC j : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) +
          (htildeC : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) :
          𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) φC =
        ((-cπ * (∫ x, ⟪EgF x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ) +
          (∫ x, htilde x * φ x) : ℝ) : ℂ) := by
      simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
      rw [Lp.toTemperedDistribution_ofRealCLM_compLp_apply_postcompCLM]
      have hh_int : ∫ x, φ x * htildeLp x = ∫ x, htilde x * φ x :=
        integral_congr_ae (hhtilde_mem.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx, mul_comm])
      rw [hh_int]
      have hsum_EgF : ∑ j : Fin n,
            (∂_{stdE j} (EgFC j : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) φC =
          -((∫ x, ⟪EgF x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ : ℝ) : ℂ) := by
        have h1 : ∑ j : Fin n, (∂_{stdE j} (EgFC j : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) φC =
            ∑ j : Fin n,
              -(((∫ x, (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) j * EgF x j : ℝ) : ℂ)) :=
          Finset.sum_congr rfl fun j _ ↦ heval_deriv (fun x ↦ EgF x j) (memLp_coord hEgF_mem j) j
        rw [h1, Finset.sum_neg_distrib, ← Complex.ofReal_sum, hsum_inner hEgF_mem]
      rw [hsum_EgF]
      push_cast
      ring
    rw [hLHS, hRHS]
    congr 1
    -- Match the real integrals via `hweak φD`.
    have hweak_φ := hweak φD
    have hint_inner : ∀ {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)},
        MemLp v pt volume →
        Integrable (fun x ↦ ⟪v x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ) volume :=
      fun {v} hv ↦ by
        have heq : (fun x ↦ ⟪v x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ) =
            fun x ↦ ∑ j : Fin n, (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) j * v x j :=
          funext fun x ↦ by
            rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct]
        rw [heq]; exact integrable_finsetSum Finset.univ fun j _ ↦ hint_grad_coord hv j
    have hint_g := hint_inner hg_mem
    have hint_Eg := hint_inner hEg_mem
    have hint_F := hint_inner hFt
    have h1 : ∫ x, (⟪g x + E x (g x), ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ + u x * φ x) =
        (∫ x, ⟪g x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ) +
          (∫ x, ⟪E x (g x), ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ) + ∫ x, u x * φ x := by
      have heq1 :
          (fun x ↦ ⟪g x + E x (g x), ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ + u x * φ x) =
          fun x ↦ (⟪g x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ +
            ⟪E x (g x), ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ) +
            u x * φ x := funext fun x ↦ by rw [inner_add_left]
      have h12 : Integrable
          (fun x ↦ ⟪g x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ +
            ⟪E x (g x), ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ) volume :=
        hint_g.add hint_Eg
      rw [heq1, integral_add h12 (hint_φ hu_mem), integral_add hint_g hint_Eg]
    have h2 : ∫ x, ⟪EgF x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ =
        (∫ x, ⟪E x (g x), ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ) -
          ∫ x, ⟪F x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ := by
      have heq2 : (fun x ↦ ⟪EgF x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ) =
          fun x ↦ ⟪E x (g x), ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ -
            ⟪F x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ :=
        funext fun x ↦ inner_sub_left _ _ _
      rw [heq2, integral_sub hint_Eg hint_F]
    have h3 : ∫ x, htilde x * φ x =
        cπ * (∫ x, h x * φ x) + (1 - cπ) * (∫ x, u x * φ x) := by
      have heq3 : (fun x ↦ htilde x * φ x) =
          fun x ↦ cπ * (h x * φ x) + (1 - cπ) * (u x * φ x) := funext fun x ↦ by
        dsimp only [htilde]; ring
      rw [heq3, integral_add ((hint_φ hh_mem).const_mul cπ) ((hint_φ hu_mem).const_mul (1 - cπ)),
        integral_const_mul, integral_const_mul]
    change ∫ x, (⟪g x + E x (g x), ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ + u x * φ x) =
      (∫ x, ⟪F x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ) + ∫ x, h x * φ x at hweak_φ
    rw [h1] at hweak_φ
    rw [h2, h3]
    linear_combination cπ * hweak_φ
  -- Invert `J²` with `J⁻²` to obtain fixed-point equations for `uC` and `gC`.
  have huC_eq : (uC : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
      (cπ : ℂ) • (∑ j : Fin n, TemperedDistribution.fourierMultiplierCLM ℂ (resSym1 j)
        (EgFC j : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) +
      TemperedDistribution.fourierMultiplierCLM ℂ (resSym0 (n := n))
        (htildeC : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
    have h := congrArg
      (TemperedDistribution.besselPotential (EuclideanSpace ℝ (Fin n)) ℂ (-2)) hJ2_eq
    rw [TemperedDistribution.besselPotential_besselPotential_apply,
      show (2 : ℝ) + -2 = 0 by norm_num, TemperedDistribution.besselPotential_zero,
      ContinuousLinearMap.id_apply, map_add, map_smul, map_sum,
      besselPotential_neg_two_eq] at h
    rw [h]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ besselPotential_neg_two_lineDeriv_eq j _
  have hgC_eq : ∀ k : Fin n, (gC k : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
      (cπ : ℂ) • (∑ j : Fin n, TemperedDistribution.fourierMultiplierCLM ℂ (resSym2 k j)
        (EgFC j : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) +
      TemperedDistribution.fourierMultiplierCLM ℂ (resSym1 k)
        (htildeC : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :=
    fun k ↦ by
      rw [← hduC k, huC_eq, LineDeriv.lineDerivOp_add, LineDeriv.lineDerivOp_smul]
      congr 1
      · congr 1
        have hsum_deriv : ∀ s : Finset (Fin n),
            ∂_{stdE k} (∑ j ∈ s, TemperedDistribution.fourierMultiplierCLM ℂ (resSym1 j)
              (EgFC j : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) =
            ∑ j ∈ s, ∂_{stdE k} (TemperedDistribution.fourierMultiplierCLM ℂ (resSym1 j)
              (EgFC j : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) := fun s ↦ by
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, LineDeriv.lineDerivOp_add, ih, Finset.sum_insert ha]
        rw [hsum_deriv Finset.univ]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← besselPotential_neg_two_lineDeriv_eq,
          lineDeriv_besselPotential_neg_two_lineDeriv_eq k]
      · rw [← besselPotential_neg_two_eq, lineDeriv_besselPotential_neg_two_eq k]
  exact ⟨huC_eq, hgC_eq⟩

/-- **Whole-space small-perturbation divergence-form $W^{1,t} \to W^{1,t_1}$ bootstrap.**
Given $1 < t < n$ and $t \le t_1 \le \frac{n t}{n - t}$, there exists $\delta > 0$ such that any
weak solution $(u, g) \in W^{1,t}(\mathbb{R}^n)$ of
$$
  \int_{\mathbb{R}^n} \big(\langle g + E g, \nabla \varphi \rangle + u\,\varphi\big)
  = \int_{\mathbb{R}^n} \langle F, \nabla \varphi \rangle + \int_{\mathbb{R}^n} h\,\varphi
  \qquad (\forall \varphi \in C_c^\infty(\mathbb{R}^n; \mathbb{R}))
$$
with $\|E(x)\| \le \delta$ a.e., $F \in L^t \cap L^{t_1}$, and $h \in L^t$ satisfies
$u \in L^{t_1}(\mathbb{R}^n)$ and $g \in L^{t_1}(\mathbb{R}^n)$. -/
theorem exists_delta_wholeSpace_div_bootstrap {n : ℕ} {t t₁ : ℝ}
    (ht1 : 1 < t) (htn : t < (n : ℝ)) (ht_le : t ≤ t₁)
    (ht₁_le : t₁ ≤ (n : ℝ) * t / ((n : ℝ) - t)) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
        (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (E : EuclideanSpace ℝ (Fin n) →
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
        (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (h : EuclideanSpace ℝ (Fin n) → ℝ),
        HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) u
          (fun x ↦ innerSL ℝ (g x)) →
        MemLp u (ENNReal.ofReal t) volume →
        MemLp g (ENNReal.ofReal t) volume →
        AEStronglyMeasurable E volume →
        (∀ᵐ x ∂volume, ‖E x‖ ≤ δ) →
        MemLp F (ENNReal.ofReal t) volume →
        MemLp F (ENNReal.ofReal t₁) volume →
        MemLp h (ENNReal.ofReal t) volume →
        (∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
          ∫ x, (⟪g x + E x (g x), ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ + u x * φ x) =
            (∫ x, ⟪F x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ) + ∫ x, h x * φ x) →
        MemLp u (ENNReal.ofReal t₁) volume ∧ MemLp g (ENNReal.ofReal t₁) volume := by
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hn1 : 1 < n := by
    have : (1 : ℝ) < (n : ℝ) := ht1.trans htn
    exact_mod_cast this
  have : NeZero n := ⟨by omega⟩
  have ht₁1 : 1 < t₁ := lt_of_lt_of_le ht1 ht_le
  have ht₁0 : 0 < t₁ := zero_lt_one.trans ht₁1
  let pt : ℝ≥0∞ := ENNReal.ofReal t
  let pt₁ : ℝ≥0∞ := ENNReal.ofReal t₁
  have _ : Fact (1 ≤ pt) := ⟨by simpa [pt] using ENNReal.ofReal_le_ofReal ht1.le⟩
  have _ : Fact (1 ≤ pt₁) := ⟨by simpa [pt₁] using ENNReal.ofReal_le_ofReal ht₁1.le⟩
  have hpt1 : 1 < pt := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
    exact (ENNReal.ofReal_lt_ofReal_iff ht0).2 ht1
  have hpt₁1 : 1 < pt₁ := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
    exact (ENNReal.ofReal_lt_ofReal_iff ht₁0).2 ht₁1
  have hpt_top : pt ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hpt₁_top : pt₁ ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  -- Obtain uniform Mihlin multiplier bounds for both `pt` and `pt₁`.
  obtain ⟨Mt, hMt_pos, hM0t, hM1t, hM2t⟩ := exists_lp_resolvent_bounds (n := n) hpt1 hpt_top
  obtain ⟨Mt₁, hMt₁_pos, _, hM1t₁, hM2t₁⟩ := exists_lp_resolvent_bounds (n := n) hpt₁1 hpt₁_top
  let cπ : ℝ := ((2 * π) ^ 2)⁻¹
  have hcπ_pos : 0 < cπ := by positivity
  let Mmax : ℝ := max Mt Mt₁
  have hMmax_pos : 0 < Mmax := lt_of_lt_of_le hMt_pos (le_max_left _ _)
  let δ : ℝ := (2 * (1 + (n : ℝ) ^ 2 * cπ * Mmax))⁻¹
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun u g E F h hu_wfd hu_mem hg_mem hE_meas hE_bd hFt hFt₁ hh_mem hweak ↦ ?_⟩
  let uLp : Lp ℝ pt volume := hu_mem.toLp u
  let uC : Lp ℂ pt volume := Complex.ofRealCLM.compLp uLp
  let gLp : Fin n → Lp ℝ pt volume := fun j ↦ (memLp_coord hg_mem j).toLp (fun x ↦ g x j)
  let gC : Fin n → Lp ℂ pt volume := fun j ↦ Complex.ofRealCLM.compLp (gLp j)
  have hEg_mem : MemLp (fun x ↦ E x (g x)) pt volume :=
    memLp_clm_apply_of_ae_bound hδ_pos.le hE_meas hE_bd hg_mem
  let EgF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ E x (g x) - F x
  have hEgF_mem : MemLp EgF pt volume := hEg_mem.sub hFt
  let EgFLp : Fin n → Lp ℝ pt volume := fun j ↦ (memLp_coord hEgF_mem j).toLp (fun x ↦ EgF x j)
  let EgFC : Fin n → Lp ℂ pt volume := fun j ↦ Complex.ofRealCLM.compLp (EgFLp j)
  let htilde : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ cπ * h x + (1 - cπ) * u x
  have hhtilde_mem : MemLp htilde pt volume :=
    (hh_mem.const_mul cπ).add (hu_mem.const_mul (1 - cπ))
  let htildeLp : Lp ℝ pt volume := hhtilde_mem.toLp htilde
  let htildeC : Lp ℂ pt volume := Complex.ofRealCLM.compLp htildeLp
  obtain ⟨huC_eq, hgC_eq⟩ := wholeSpace_div_resolvent_eq hδ_pos hu_wfd hu_mem hg_mem hE_meas hE_bd
    hFt hh_mem hweak hEgF_mem hhtilde_mem
  -- Lift `J⁻² htildeC` and `∂_k J⁻² htildeC` to `L^{t₁}`.
  have hhtilde_S0 : TemperedDistribution.MemSobolev 0 pt
      (htildeC : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :=
    TemperedDistribution.memSobolev_zero_iff.2 ⟨htildeC, rfl⟩
  have hJneg2_h_S2 : TemperedDistribution.MemSobolev 2 pt
      (TemperedDistribution.besselPotential (EuclideanSpace ℝ (Fin n)) ℂ (-2)
        (htildeC : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) := by
    rw [TemperedDistribution.memSobolev_besselPotential_iff]
    simpa using hhtilde_S0
  obtain ⟨wh0_t, hwh0_t, _⟩ := hM0t htildeC
  have hwh0_t₁_mem : MemLp (wh0_t : EuclideanSpace ℝ (Fin n) → ℂ) pt₁ volume := by
    refine memLp_of_memSobolev_one ht1 htn ht_le ht₁_le wh0_t ?_
    rw [← hwh0_t, ← besselPotential_neg_two_eq]
    exact hJneg2_h_S2.mono_of_one_lt hpt1 hpt_top (by norm_num)
  let wh0_t₁ : Lp ℂ pt₁ volume := hwh0_t₁_mem.toLp wh0_t
  have hwh0_eq_S : (wh0_t₁ : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
      TemperedDistribution.fourierMultiplierCLM ℂ (resSym0 (n := n))
        (htildeC : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
    rw [hwh0_t]
    ext ψ
    rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hwh0_t₁_mem.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  have hwh1_ex : ∀ k : Fin n, ∃ (wt : Lp ℂ pt volume) (wt₁ : Lp ℂ pt₁ volume),
      Lp.toTemperedDistribution wt =
        TemperedDistribution.fourierMultiplierCLM ℂ (resSym1 k)
          (htildeC : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) ∧
      Lp.toTemperedDistribution wt₁ =
        TemperedDistribution.fourierMultiplierCLM ℂ (resSym1 k)
          (htildeC : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :=
    fun k ↦ by
      obtain ⟨wt, hwt, _⟩ := hM1t k htildeC
      have hwt_S1 : TemperedDistribution.MemSobolev 1 pt
          (wt : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
        rw [← hwt, ← lineDeriv_besselPotential_neg_two_eq k, show (1 : ℝ) = 2 - 1 by norm_num]
        exact hJneg2_h_S2.lineDerivOp_of_one_lt hpt1 hpt_top (m := stdE k)
      have hwt_t₁_mem : MemLp (wt : EuclideanSpace ℝ (Fin n) → ℂ) pt₁ volume :=
        memLp_of_memSobolev_one ht1 htn ht_le ht₁_le wt hwt_S1
      refine ⟨wt, hwt_t₁_mem.toLp wt, ?_, ?_⟩
      · exact hwt.symm
      · rw [hwt]
        ext ψ
        rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
        exact integral_congr_ae (hwt_t₁_mem.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  choose wh1_t wh1_t₁ hwh1_t hwh1_t₁ using hwh1_ex
  -- Build the `L^p` multiplier choices and contraction operator `Φ_p`.
  let FCt : Fin n → Lp ℂ pt volume :=
    fun j ↦ Complex.ofRealCLM.compLp ((memLp_coord hFt j).toLp (fun x ↦ F x j))
  let FCt₁ : Fin n → Lp ℂ pt₁ volume :=
    fun j ↦ Complex.ofRealCLM.compLp ((memLp_coord hFt₁ j).toLp (fun x ↦ F x j))
  have hFC_eq_S : ∀ j : Fin n,
      (FCt j : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
        (FCt₁ j : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := fun j ↦ by
    ext ψ
    rw [Lp.toTemperedDistribution_ofRealCLM_compLp_apply,
      Lp.toTemperedDistribution_ofRealCLM_compLp_apply]
    refine integral_congr_ae (((memLp_coord hFt j).coeFn_toLp.and
      (memLp_coord hFt₁ j).coeFn_toLp).mono fun x ⟨h1, h2⟩ ↦ by dsimp only; rw [h1, h2])
  -- Helper: apply matrix entries `E x (e l) j` to a vector `G : Fin n → Lp ℂ p volume`.
  have hE_entry_meas : ∀ l j : Fin n,
      AEStronglyMeasurable (fun x ↦ (((E x (stdE l)) j : ℝ) : ℂ)) volume := fun l j ↦ by
    let proj_lj : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp ((EuclideanSpace.proj j).comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) (stdE l)))
    exact proj_lj.continuous.comp_aestronglyMeasurable hE_meas
  have hE_entry_bd : ∀ l j : Fin n, ∀ᵐ x ∂volume,
      ‖(((E x (stdE l)) j : ℝ) : ℂ)‖ ≤ δ := fun l j ↦
    hE_bd.mono fun x hx ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      calc |(E x (stdE l)) j| ≤ ‖E x (stdE l)‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (E x (stdE l)) j
        _ ≤ ‖E x‖ * ‖stdE l‖ := (E x).le_opNorm (stdE l)
        _ = ‖E x‖ := by rw [norm_stdE, mul_one]
        _ ≤ δ := hx
  have happlyE_mem : ∀ {p : ℝ≥0∞} (G : Fin n → Lp ℂ p volume) (j : Fin n),
      MemLp (fun x ↦ ∑ l : Fin n, (((E x (stdE l)) j : ℝ) : ℂ) * G l x) p volume :=
    fun {p} G j ↦ by
      refine memLp_finsetSum Finset.univ fun l _ ↦ ?_
      refine ((Lp.memLp (G l)).const_mul (δ : ℂ)).mono
        ((hE_entry_meas l j).mul (Lp.memLp (G l)).aestronglyMeasurable)
        ((hE_entry_bd l j).mono fun x hx ↦ ?_)
      rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rwa [Complex.norm_real δ, Real.norm_of_nonneg hδ_pos.le]
  have happlyE_norm : ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (G : Fin n → Lp ℂ p volume) (j : Fin n),
      ‖(happlyE_mem G j).toLp _‖ ≤ (n : ℝ) * δ * ‖G‖ := fun {p} _ G j ↦ by
    have hpt_bd : ∀ᵐ x ∂volume,
        ‖((happlyE_mem G j).toLp _ : EuclideanSpace ℝ (Fin n) → ℂ) x‖ ≤
          ∑ l : Fin n, δ * ‖(G l : EuclideanSpace ℝ (Fin n) → ℂ) x‖ := by
      filter_upwards [(happlyE_mem G j).coeFn_toLp, ae_all_iff.2 fun l ↦ hE_entry_bd l j]
        with x hx hl
      rw [hx]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hl l) (norm_nonneg _)
    have he1 : eLpNorm ((happlyE_mem G j).toLp _ : EuclideanSpace ℝ (Fin n) → ℂ) p volume ≤
        ∑ l : Fin n, ENNReal.ofReal δ *
          eLpNorm (G l : EuclideanSpace ℝ (Fin n) → ℂ) p volume := by
      have hsum_fn : (fun x ↦ ∑ l : Fin n, δ * ‖(G l : EuclideanSpace ℝ (Fin n) → ℂ) x‖) =
          ∑ l : Fin n, fun x ↦ δ * ‖(G l : EuclideanSpace ℝ (Fin n) → ℂ) x‖ := by
        ext x; simp
      calc eLpNorm ((happlyE_mem G j).toLp _ : EuclideanSpace ℝ (Fin n) → ℂ) p volume
          ≤ eLpNorm (fun x ↦ ∑ l : Fin n, δ * ‖(G l : EuclideanSpace ℝ (Fin n) → ℂ) x‖) p
              volume :=
            eLpNorm_mono_ae (Lp.aestronglyMeasurable _) (hpt_bd.mono fun x hx ↦ by
              rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)])
        _ ≤ ∑ l : Fin n,
              eLpNorm (fun x ↦ δ * ‖(G l : EuclideanSpace ℝ (Fin n) → ℂ) x‖) p volume := by
            rw [hsum_fn]
            exact eLpNorm_sum_le Fact.out
        _ = ∑ l : Fin n, ENNReal.ofReal δ *
              eLpNorm (G l : EuclideanSpace ℝ (Fin n) → ℂ) p volume := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            have hsm : (fun x ↦ δ * ‖(G l : EuclideanSpace ℝ (Fin n) → ℂ) x‖) =
                δ • fun x ↦ ‖(G l : EuclideanSpace ℝ (Fin n) → ℂ) x‖ := rfl
            rw [hsm, eLpNorm_const_smul, Real.eNorm_eq_ofReal hδ_pos.le,
              eLpNorm_norm _ (Lp.aestronglyMeasurable _)]
    have hfin : ∑ l : Fin n, ENNReal.ofReal δ *
          eLpNorm (G l : EuclideanSpace ℝ (Fin n) → ℂ) p volume ≠ (∞ : ℝ≥0∞) :=
      ENNReal.sum_ne_top.2 fun l _ ↦
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp (G l)).eLpNorm_ne_top
    rw [Lp.norm_def]
    calc (eLpNorm ((happlyE_mem G j).toLp _ : EuclideanSpace ℝ (Fin n) → ℂ) p volume).toReal
        ≤ (∑ l : Fin n, ENNReal.ofReal δ *
            eLpNorm (G l : EuclideanSpace ℝ (Fin n) → ℂ) p volume).toReal :=
          ENNReal.toReal_mono hfin he1
      _ = ∑ l : Fin n, δ * ‖G l‖ := by
          rw [ENNReal.toReal_sum (fun l _ ↦
            ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp (G l)).eLpNorm_ne_top)]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ_pos.le, ← Lp.norm_def]
      _ ≤ ∑ _l : Fin n, δ * ‖G‖ :=
          Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (norm_le_pi_norm G l) hδ_pos.le
      _ = (n : ℝ) * δ * ‖G‖ := by simp; ring
  -- Choose canonical multiplier maps on `Lp ℂ pt` and `Lp ℂ pt₁`.
  choose opM2t hopM2t_S hopM2t_bd using hM2t
  choose opM2t₁ hopM2t₁_S hopM2t₁_bd using hM2t₁
  -- Linearity of `opM2` via injectivity of `toTemperedDistributionCLM`.
  have hLp_eq_of_S : ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)]
      (a b : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      Lp.toTemperedDistribution a = Lp.toTemperedDistribution b → a = b := by
    intro p _ a b h
    refine Lp.ext (Lp.ae_eq_of_toTemperedDistribution_apply_eq a (g := b)
      ((Lp.memLp b).locallyIntegrable Fact.out) fun ψ ↦ ?_)
    rw [h, Lp.toTemperedDistribution_apply]
  have hopM2t_sub : ∀ k j f₁ f₂, opM2t k j (f₁ - f₂) = opM2t k j f₁ - opM2t k j f₂ :=
    fun k j f₁ f₂ ↦ hLp_eq_of_S _ _ (by
      rw [Lp.toTemperedDistribution_sub, ← hopM2t_S, ← hopM2t_S, ← hopM2t_S,
        Lp.toTemperedDistribution_sub, map_sub])
  have hopM2t₁_sub : ∀ k j f₁ f₂, opM2t₁ k j (f₁ - f₂) = opM2t₁ k j f₁ - opM2t₁ k j f₂ :=
    fun k j f₁ f₂ ↦ hLp_eq_of_S _ _ (by
      rw [Lp.toTemperedDistribution_sub, ← hopM2t₁_S, ← hopM2t₁_S, ← hopM2t₁_S,
        Lp.toTemperedDistribution_sub, map_sub])
  -- Define the affine contraction maps `Φt` on `Fin n → Lp ℂ pt` and `Φt₁` on `Fin n → Lp ℂ pt₁`.
  let bt : Fin n → Lp ℂ pt volume := fun k ↦
    -((cπ : ℂ) • ∑ j : Fin n, opM2t k j (FCt j)) + wh1_t k
  let bt₁ : Fin n → Lp ℂ pt₁ volume := fun k ↦
    -((cπ : ℂ) • ∑ j : Fin n, opM2t₁ k j (FCt₁ j)) + wh1_t₁ k
  let Tt : (Fin n → Lp ℂ pt volume) → (Fin n → Lp ℂ pt volume) := fun G k ↦
    (cπ : ℂ) • ∑ j : Fin n, opM2t k j ((happlyE_mem G j).toLp _)
  let Tt₁ : (Fin n → Lp ℂ pt₁ volume) → (Fin n → Lp ℂ pt₁ volume) := fun G k ↦
    (cπ : ℂ) • ∑ j : Fin n, opM2t₁ k j ((happlyE_mem G j).toLp _)
  let Φt : (Fin n → Lp ℂ pt volume) → (Fin n → Lp ℂ pt volume) := fun G ↦ Tt G + bt
  let Φt₁ : (Fin n → Lp ℂ pt₁ volume) → (Fin n → Lp ℂ pt₁ volume) := fun G ↦ Tt₁ G + bt₁
  -- Check `applyE` linearity for differences.
  have happlyE_sub : ∀ {p : ℝ≥0∞} (G₁ G₂ : Fin n → Lp ℂ p volume) (j : Fin n),
      (happlyE_mem (G₁ - G₂) j).toLp _ =
        (happlyE_mem G₁ j).toLp _ - (happlyE_mem G₂ j).toLp _ := fun {p} G₁ G₂ j ↦ by
    refine Lp.ext ?_
    filter_upwards [(happlyE_mem (G₁ - G₂) j).coeFn_toLp,
      Lp.coeFn_sub ((happlyE_mem G₁ j).toLp _) ((happlyE_mem G₂ j).toLp _),
      (happlyE_mem G₁ j).coeFn_toLp, (happlyE_mem G₂ j).coeFn_toLp,
      ae_all_iff.2 fun l ↦ Lp.coeFn_sub (G₁ l) (G₂ l)]
      with x hx hsub hx1 hx2 hsl
    rw [hx, hsub, Pi.sub_apply, hx1, hx2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hEq : ((G₁ - G₂) l : EuclideanSpace ℝ (Fin n) → ℂ) x =
        (G₁ l : EuclideanSpace ℝ (Fin n) → ℂ) x - (G₂ l : EuclideanSpace ℝ (Fin n) → ℂ) x := by
      change ((G₁ l - G₂ l : Lp ℂ p volume) : EuclideanSpace ℝ (Fin n) → ℂ) x = _
      simpa [Pi.sub_apply] using hsl l
    rw [hEq, mul_sub]
  -- Contraction factor `1/2` for both `Φt` and `Φt₁`.
  have hfac_of_le : ∀ {Mp : ℝ}, Mp ≤ Mmax → (n : ℝ) ^ 2 * cπ * Mp * δ ≤ 1 / 2 :=
    fun {Mp} hle ↦ by
      have hnn : 0 ≤ (n : ℝ) ^ 2 * cπ := by positivity
      have h1 : (n : ℝ) ^ 2 * cπ * Mp ≤ 1 + (n : ℝ) ^ 2 * cπ * Mmax := by nlinarith
      dsimp only [δ]
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
  have hΦ_lip : ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {Mp : ℝ} (hMp : 0 < Mp) (hMp_le : Mp ≤ Mmax)
      (opM2 : Fin n → Fin n →
        Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n))) →
        Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (hop_sub : ∀ k j f₁ f₂, opM2 k j (f₁ - f₂) = opM2 k j f₁ - opM2 k j f₂)
      (hop_bd : ∀ k j f, ‖opM2 k j f‖ ≤ Mp * ‖f‖)
      (b : Fin n → Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (G₁ G₂ : Fin n → Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      ‖(fun k ↦ (cπ : ℂ) • ∑ j : Fin n, opM2 k j ((happlyE_mem G₁ j).toLp _) + b k) -
        (fun k ↦ (cπ : ℂ) • ∑ j : Fin n, opM2 k j ((happlyE_mem G₂ j).toLp _) + b k)‖ ≤
        (1 / 2 : ℝ) * ‖G₁ - G₂‖ := by
    intro p _ Mp hMp hMp_le opM2 hop_sub hop_bd b G₁ G₂
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k ↦ ?_
    have hdiff :
        ((cπ : ℂ) • ∑ j : Fin n, opM2 k j ((happlyE_mem G₁ j).toLp _) + b k) -
          ((cπ : ℂ) • ∑ j : Fin n, opM2 k j ((happlyE_mem G₂ j).toLp _) + b k) =
        (cπ : ℂ) • ∑ j : Fin n, opM2 k j ((happlyE_mem (G₁ - G₂) j).toLp _) := by
      rw [add_sub_add_right_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by rw [happlyE_sub G₁ G₂ j, hop_sub]
    change ‖((cπ : ℂ) • ∑ j : Fin n, opM2 k j ((happlyE_mem G₁ j).toLp _) + b k) -
      ((cπ : ℂ) • ∑ j : Fin n, opM2 k j ((happlyE_mem G₂ j).toLp _) + b k)‖ ≤ _
    rw [hdiff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hcπ_pos.le]
    calc cπ * ‖∑ j : Fin n, opM2 k j ((happlyE_mem (G₁ - G₂) j).toLp _)‖
        ≤ cπ * ∑ j : Fin n, ‖opM2 k j ((happlyE_mem (G₁ - G₂) j).toLp _)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) hcπ_pos.le
      _ ≤ cπ * ∑ j : Fin n, Mp * ((n : ℝ) * δ * ‖G₁ - G₂‖) := by
          gcongr with j
          exact (hop_bd k j _).trans
            (mul_le_mul_of_nonneg_left (happlyE_norm (G₁ - G₂) j) hMp.le)
      _ = ((n : ℝ) ^ 2 * cπ * Mp * δ) * ‖G₁ - G₂‖ := by simp; ring
      _ ≤ (1 / 2 : ℝ) * ‖G₁ - G₂‖ :=
          mul_le_mul_of_nonneg_right (hfac_of_le hMp_le) (norm_nonneg _)
  have hΦt_lip : ∀ G₁ G₂, ‖Φt G₁ - Φt G₂‖ ≤ (1 / 2 : ℝ) * ‖G₁ - G₂‖ :=
    hΦ_lip hMt_pos (le_max_left _ _) opM2t hopM2t_sub hopM2t_bd bt
  have hΦt₁_lip : ∀ G₁ G₂, ‖Φt₁ G₁ - Φt₁ G₂‖ ≤ (1 / 2 : ℝ) * ‖G₁ - G₂‖ :=
    hΦ_lip hMt₁_pos (le_max_right _ _) opM2t₁ hopM2t₁_sub hopM2t₁_bd bt₁
  -- Verify `Φt gC = gC`.
  have happlyE_gC : ∀ j : Fin n,
      ((happlyE_mem gC j).toLp _ : Lp ℂ pt volume) - FCt j = EgFC j := fun j ↦ by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub ((happlyE_mem gC j).toLp _) (FCt j),
      (happlyE_mem gC j).coeFn_toLp,
      Complex.ofRealCLM.coeFn_compLp ((memLp_coord hFt j).toLp (fun x ↦ F x j)),
      (memLp_coord hFt j).coeFn_toLp,
      Complex.ofRealCLM.coeFn_compLp (EgFLp j),
      (memLp_coord hEgF_mem j).coeFn_toLp,
      ae_all_iff.2 fun l ↦ Complex.ofRealCLM.coeFn_compLp (gLp l),
      ae_all_iff.2 fun l ↦ (memLp_coord hg_mem l).coeFn_toLp]
      with x hsub hEapp hF1 hF2 hEF1 hEF2 hga hgb
    rw [hsub, Pi.sub_apply, hEapp, hF1, Complex.ofRealCLM_apply, hF2, hEF1,
      Complex.ofRealCLM_apply, hEF2]
    have hsum : ∑ l : Fin n, (((E x (stdE l)) j : ℝ) : ℂ) *
          (gC l : EuclideanSpace ℝ (Fin n) → ℂ) x =
        (((E x (g x)) j : ℝ) : ℂ) := by
      have hcoord : ∀ l : Fin n,
          (gC l : EuclideanSpace ℝ (Fin n) → ℂ) x = ((g x l : ℝ) : ℂ) := fun l ↦ by
        change (Complex.ofRealCLM.compLp (gLp l) : EuclideanSpace ℝ (Fin n) → ℂ) x =
          ((g x l : ℝ) : ℂ)
        rw [hga l, Complex.ofRealCLM_apply, hgb l]
      simp_rw [hcoord, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
      congr 1
      conv_rhs => rw [← sum_coord_smul_stdE (g x), map_sum]
      simp [Finset.sum_apply, mul_comm]
    rw [hsum, ← Complex.ofReal_sub]
    rfl
  have hgC_fixed : Φt gC = gC := by
    ext1 k
    refine hLp_eq_of_S (Φt gC k) (gC k) ?_
    have hTt_S : Lp.toTemperedDistribution (Tt gC k) =
        (cπ : ℂ) • ∑ j : Fin n,
          Lp.toTemperedDistribution (opM2t k j ((happlyE_mem gC j).toLp _)) := by
      dsimp only [Tt]
      rw [Lp.toTemperedDistribution_smul, Lp.toTemperedDistribution_sum]
    have hbt_S : Lp.toTemperedDistribution (bt k) =
        -((cπ : ℂ) • ∑ j : Fin n, Lp.toTemperedDistribution (opM2t k j (FCt j))) +
          TemperedDistribution.fourierMultiplierCLM ℂ (resSym1 k)
            (htildeC : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
      dsimp only [bt]
      rw [Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_neg,
        Lp.toTemperedDistribution_smul, Lp.toTemperedDistribution_sum, hwh1_t k]
    have hcomb : ∀ j : Fin n,
        Lp.toTemperedDistribution (opM2t k j ((happlyE_mem gC j).toLp _)) -
          Lp.toTemperedDistribution (opM2t k j (FCt j)) =
        TemperedDistribution.fourierMultiplierCLM ℂ (resSym2 k j)
          (EgFC j : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :=
      fun j ↦ by
        rw [← hopM2t_S, ← hopM2t_S, ← map_sub, ← Lp.toTemperedDistribution_sub, happlyE_gC j]
    change Lp.toTemperedDistribution (Tt gC k + bt k) = Lp.toTemperedDistribution (gC k)
    rw [Lp.toTemperedDistribution_add, hTt_S, hbt_S, hgC_eq k, ← add_assoc, ← sub_eq_add_neg,
      ← smul_sub, ← Finset.sum_sub_distrib]
    simp_rw [hcomb]
    rfl
  -- Simultaneous Picard transfer from `L^t` to `L^{t₁}`.
  obtain ⟨Gstar, hgC_eq_Gstar_S⟩ :=
    picard_transfer_memLp Φt Φt₁ gC hΦt_lip hΦt₁_lip hgC_fixed fun Gt Gt₁ ih k ↦ by
      have hae_n : ∀ l : Fin n,
          (Gt l : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
            (Gt₁ l : EuclideanSpace ℝ (Fin n) → ℂ) :=
        fun l ↦ Lp.ae_eq_of_toTemperedDistribution_apply_eq (Gt l)
          ((Lp.memLp (Gt₁ l)).locallyIntegrable Fact.out) fun ψ ↦ by
            rw [ih l, Lp.toTemperedDistribution_apply]
      have hE_eq_S : ∀ j : Fin n,
          Lp.toTemperedDistribution ((happlyE_mem Gt j).toLp _) =
            Lp.toTemperedDistribution ((happlyE_mem Gt₁ j).toLp _) := fun j ↦ by
        ext ψ
        rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
        refine integral_congr_ae ?_
        filter_upwards [(happlyE_mem Gt j).coeFn_toLp, (happlyE_mem Gt₁ j).coeFn_toLp,
          ae_all_iff.2 hae_n] with x h1 h2 ha
        rw [h1, h2]
        congr 1
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp [ha l]
      have hT_eq : Lp.toTemperedDistribution (Tt Gt k) =
          Lp.toTemperedDistribution (Tt₁ Gt₁ k) := by
        dsimp only [Tt, Tt₁]
        rw [Lp.toTemperedDistribution_smul, Lp.toTemperedDistribution_smul,
          Lp.toTemperedDistribution_sum, Lp.toTemperedDistribution_sum]
        refine congrArg ((cπ : ℂ) • ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
        rw [← hopM2t_S, ← hopM2t₁_S, hE_eq_S j]
      have hb_eq : Lp.toTemperedDistribution (bt k) = Lp.toTemperedDistribution (bt₁ k) := by
        dsimp only [bt, bt₁]
        rw [Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_add,
          Lp.toTemperedDistribution_neg, Lp.toTemperedDistribution_neg,
          Lp.toTemperedDistribution_smul, Lp.toTemperedDistribution_smul,
          Lp.toTemperedDistribution_sum, Lp.toTemperedDistribution_sum,
          hwh1_t k, hwh1_t₁ k]
        refine congrArg (· + _) (congrArg (- ·) (congrArg ((cπ : ℂ) • ·)
          (Finset.sum_congr rfl fun j _ ↦ ?_)))
        rw [← hopM2t_S, ← hopM2t₁_S, hFC_eq_S j]
      calc Lp.toTemperedDistribution (Φt Gt k)
          = Lp.toTemperedDistribution (Tt Gt k) + Lp.toTemperedDistribution (bt k) := by
            change Lp.toTemperedDistribution (Tt Gt k + bt k) = _
            rw [Lp.toTemperedDistribution_add]
        _ = Lp.toTemperedDistribution (Tt₁ Gt₁ k) + Lp.toTemperedDistribution (bt₁ k) := by
            rw [hT_eq, hb_eq]
        _ = Lp.toTemperedDistribution (Φt₁ Gt₁ k) :=
            (Lp.toTemperedDistribution_add (Tt₁ Gt₁ k) (bt₁ k)).symm
  -- Conclude `g ∈ L^{t₁}`, then `u ∈ L^{t₁}`.
  have hg_mem_t₁ : MemLp g pt₁ volume := by
    refine memLp_euclidean_of_coords fun k ↦ ?_
    have hae : (gC k : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
        (Gstar k : EuclideanSpace ℝ (Fin n) → ℂ) :=
      Lp.ae_eq_of_toTemperedDistribution_apply_eq (gC k)
        ((Lp.memLp (Gstar k)).locallyIntegrable Fact.out) fun ψ ↦ by
          rw [hgC_eq_Gstar_S k, Lp.toTemperedDistribution_apply]
    refine (Complex.reCLM.comp_memLp' (Lp.memLp (Gstar k))).ae_eq ?_
    filter_upwards [hae, Complex.ofRealCLM.coeFn_compLp (gLp k),
      (memLp_coord hg_mem k).coeFn_toLp] with x h1 h2 h3
    dsimp only [Function.comp_def]
    rw [← h1, h2, Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.ofReal_re, h3]
  -- Deduce `u ∈ L^{t₁}` from `huC_eq` since `EgF ∈ L^{t₁}` and `J⁻² htildeC ∈ L^{t₁}`.
  have hEgF_mem_t₁ : MemLp EgF pt₁ volume :=
    (memLp_clm_apply_of_ae_bound hδ_pos.le hE_meas hE_bd hg_mem_t₁).sub hFt₁
  let EgFCt₁ : Fin n → Lp ℂ pt₁ volume :=
    fun j ↦ Complex.ofRealCLM.compLp ((memLp_coord hEgF_mem_t₁ j).toLp (fun x ↦ EgF x j))
  have hEgFC_eq_S : ∀ j : Fin n,
      (EgFC j : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
        (EgFCt₁ j : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :=
    fun j ↦ by
      ext ψ
      rw [Lp.toTemperedDistribution_ofRealCLM_compLp_apply,
        Lp.toTemperedDistribution_ofRealCLM_compLp_apply]
      refine integral_congr_ae (((memLp_coord hEgF_mem j).coeFn_toLp.and
        (memLp_coord hEgF_mem_t₁ j).coeFn_toLp).mono fun x ⟨h1, h2⟩ ↦ by dsimp only; rw [h1, h2])
  choose opM1t₁ hopM1t₁_S _ using hM1t₁
  let ustar : Lp ℂ pt₁ volume := (cπ : ℂ) • (∑ j : Fin n, opM1t₁ j (EgFCt₁ j)) + wh0_t₁
  have huC_eq_ustar_S : (uC : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
      (ustar : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
    have hustar_S : Lp.toTemperedDistribution ustar =
        (cπ : ℂ) • ∑ j : Fin n,
          TemperedDistribution.fourierMultiplierCLM ℂ (resSym1 j)
            (Lp.toTemperedDistribution (EgFC j)) +
        TemperedDistribution.fourierMultiplierCLM ℂ (resSym0 (n := n))
          (Lp.toTemperedDistribution htildeC) := by
      dsimp only [ustar]
      rw [Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_smul,
        Lp.toTemperedDistribution_sum, hwh0_eq_S]
      refine congrArg (· + _) (congrArg ((cπ : ℂ) • ·) (Finset.sum_congr rfl fun j _ ↦ ?_))
      rw [← hopM1t₁_S, hEgFC_eq_S j]
    exact huC_eq.trans hustar_S.symm
  have hu_mem_t₁ : MemLp u pt₁ volume := by
    have hae : (uC : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
        (ustar : EuclideanSpace ℝ (Fin n) → ℂ) :=
      Lp.ae_eq_of_toTemperedDistribution_apply_eq uC
        ((Lp.memLp ustar).locallyIntegrable Fact.out) fun ψ ↦ by
          rw [huC_eq_ustar_S, Lp.toTemperedDistribution_apply]
    refine (Complex.reCLM.comp_memLp' (Lp.memLp ustar)).ae_eq ?_
    filter_upwards [hae, Complex.ofRealCLM.coeFn_compLp uLp, hu_mem.coeFn_toLp] with x h1 h2 h3
    dsimp only [Function.comp_def]
    rw [← h1, h2, Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.ofReal_re, h3]
  exact ⟨hu_mem_t₁, hg_mem_t₁⟩

end Bootstrap

end PaperLib.Analysis.StokesOseenExterior
