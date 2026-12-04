/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.SpectralHessian.Comparison
public import PaperLib.Meta.Megatheorem

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Viscosity Alexandrov Twice Differentiability for the Four-Dimensional $\sigma_2$ Equation

Canonical external PDE pillar for almost-everywhere Alexandrov second-order Taylor
differentiability of Lipschitz viscosity solutions to the four-dimensional $\sigma_2$ Hessian
equation $F_{\Gamma_2, \sigma_2^{1/2}}(D^2 u) - c = 0$ ($c > 0$), following Shankar–Yuan
(*Hessian estimates for the sigma-2 equation in dimension four*, Ann. of Math. **201**, 2025,
489–513, Theorem 1.1) combined with Caffarelli–Nirenberg–Spruck (1985) classical Dirichlet
solvability on Euclidean balls, viscosity comparison, and Evans–Krylov interior regularity:

* `PaperLib.PDE.isConcaveHomogeneousSpectralOp_sigmaTwoSqrt` (proved under standard Lean axioms):
  for every $n \ge 2$, the open $2$-Hessian Gårding cone
  $\Gamma_2 = \{\lambda \in \mathbb{R}^n : \sum_i \lambda_i > 0 \wedge \sigma_2(\lambda) > 0\}$
  paired with $\sigma_2^{1/2}(\lambda) = \sqrt{\sigma_2(\lambda)}$ satisfies
  `IsConcaveHomogeneousSpectralOp`.
* `PaperLib.PDE.shankar_yuan_spectral_alexandrov` (`megatheorem`): every $L$-Lipschitz viscosity
  solution of $F_{\Gamma_2, \sigma_2^{1/2}}(D^2 u) - c = 0$ ($c > 0$) on an open set
  $\Omega \subseteq \mathbb{R}^4$ is Alexandrov twice differentiable almost everywhere on $\Omega$.
  Notice that the positive-orthant $\Gamma_n$ case holds unconditionally under standard Lean axioms
  via `PaperLib.PDE.isAlexandrovTwiceDiffAE_posOrthant_subsolution`, and nonexistence for $c < 0$
  is proved constructively in
  `PaperLib.PDE.not_exists_continuousOn_viscositySupersolution_of_neg`.
* `PaperLib.PDE.isAlexandrovTwiceDiffAE_spectralMatrixOp_pow` (`@[megatheorem_corollary]`):
  monotone power postcomposition invariance for
  $F_{\Gamma_2, \sigma_2^{1/2}}(D^2 u)^m - c = 0$ ($m \ge 1$, $c > 0$) on $\Omega \subseteq
  \mathbb{R}^4$, including the canonical $\sigma_2(D^2 u) = c$ equation at $m = 2$.
* `PaperLib.PDE.exists_mem_ball_spectralMatrixOp_pow_taylor` (`@[megatheorem_corollary]`):
  existence of an interior Taylor point $(p, M)$ on any open ball $B_r(x_0) \subseteq \Omega
  \subseteq \mathbb{R}^4$ satisfying $M \in \mathcal{K}_{\Gamma_2}$ and
  $F_{\Gamma_2, \sigma_2^{1/2}}(M)^m = c$.

## Main results

* `PaperLib.PDE.isConcaveHomogeneousSpectralOp_sigmaTwoSqrt`
* `PaperLib.PDE.shankar_yuan_spectral_alexandrov`
* `PaperLib.PDE.isAlexandrovTwiceDiffAE_spectralMatrixOp_pow`
* `PaperLib.PDE.exists_mem_ball_spectralMatrixOp_pow_taylor`

## References

* R. Shankar and Y. Yuan, *Hessian estimates for the sigma-2 equation in dimension four*,
  Ann. of Math. **201** (2025), 489–513, Theorem 1.1, `doi:10.4007/annals.2025.201.2.4`.
* L. Caffarelli, L. Nirenberg, and J. Spruck, *The Dirichlet problem for nonlinear second-order
  elliptic equations. III. Functions of the eigenvalues of the Hessian*, Acta Math. **155** (1985),
  261–301, Theorem 1, `doi:10.1007/bf02392544`.
* L. Caffarelli and X. Cabré, *Fully Nonlinear Elliptic Equations*, AMS Colloquium Publications
  **43** (1995), `doi:10.1090/coll/043`.
-/

public section

noncomputable section

open Metric Set
open scoped NNReal

namespace PaperLib.PDE

section AlexandrovRegularity

variable {n : ℕ}

private lemma two_mul_powersetCard_two_eq (lam : Fin n → ℝ) :
    2 * (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, ∏ i ∈ s, lam i) =
      (∑ i : Fin n, lam i) ^ 2 - ∑ i : Fin n, lam i ^ 2 := by
  have hsq : (∑ i : Fin n, lam i) ^ 2 =
      (∑ i : Fin n, lam i ^ 2) +
        ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, lam p.1 * lam p.2 := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.diag_union_offDiag,
      Finset.sum_union (Finset.disjoint_diag_offDiag Finset.univ)]
    congr 1
    rw [Finset.sum_diag]
    exact Finset.sum_congr rfl fun i _ ↦ (sq (lam i)).symm
  have hoff : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, lam p.1 * lam p.2 =
      2 * ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag.filter (fun p ↦ p.1 < p.2),
        lam p.1 * lam p.2 := by
    have hsplit : (Finset.univ : Finset (Fin n)).offDiag =
        (Finset.univ : Finset (Fin n)).offDiag.filter (fun p ↦ p.1 < p.2) ∪
          (Finset.univ : Finset (Fin n)).offDiag.filter (fun p ↦ p.2 < p.1) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ,
        true_and]
      exact ⟨fun hij ↦ (lt_or_gt_of_ne hij).imp (fun h ↦ ⟨hij, h⟩) (fun h ↦ ⟨hij, h⟩),
        fun h ↦ h.elim (fun h ↦ h.1) (fun h ↦ h.1)⟩
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin n)).offDiag.filter (fun p ↦ p.1 < p.2))
        ((Finset.univ : Finset (Fin n)).offDiag.filter (fun p ↦ p.2 < p.1)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact lt_asymm (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
    have hswap : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag.filter (fun p ↦ p.2 < p.1),
        lam p.1 * lam p.2 =
        ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag.filter (fun p ↦ p.1 < p.2),
          lam p.1 * lam p.2 := by
      refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp.1.symm, hp.2⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro q hq
        refine ⟨(q.2, q.1), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and] at hq ⊢
        exact ⟨hq.1.symm, hq.2⟩
      · intro p _; exact mul_comm _ _
    conv_lhs => rw [hsplit]
    rw [Finset.sum_union hdisj, hswap, two_mul]
  have hbij : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag.filter (fun p ↦ p.1 < p.2),
      lam p.1 * lam p.2 =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, ∏ i ∈ s, lam i := by
    refine Finset.sum_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin n))) ?_ ?_ ?_ ?_
    · intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair hlt.ne⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
      have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
      have hmem1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
      have hmem2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
      rcases hmem1 with h11 | h12 <;> rcases hmem2 with h21 | h22
      · exact absurd (h11.trans h21.symm) h1.ne
      · exact Prod.ext h11 h22
      · exfalso; exact lt_asymm h1 (h12 ▸ h21 ▸ h2)
      · exact absurd (h12.trans h22.symm) h1.ne
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), Finset.mem_filter.mpr
          ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hab⟩, hlt⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.mpr
          ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hab.symm⟩, hgt⟩,
          Finset.pair_comm b a⟩
    · intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      exact (Finset.prod_pair hlt.ne).symm
  linarith

private lemma powersetCard_two_smul (t : ℝ) (lam : Fin n → ℝ) :
    (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, ∏ i ∈ s, (t • lam) i) =
      t ^ 2 * ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, ∏ i ∈ s, lam i := by
  have h1 := two_mul_powersetCard_two_eq (t • lam)
  have h2 := two_mul_powersetCard_two_eq lam
  have hs : ∑ i : Fin n, (t • lam) i = t * ∑ i : Fin n, lam i := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  have hsq : ∑ i : Fin n, (t • lam) i ^ 2 = t ^ 2 * ∑ i : Fin n, lam i ^ 2 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [hs, hsq] at h1
  nlinarith

private lemma powersetCard_two_perm (σ : Equiv.Perm (Fin n)) (lam : Fin n → ℝ) :
    (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, ∏ i ∈ s, (lam ∘ σ) i) =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, ∏ i ∈ s, lam i := by
  have h1 := two_mul_powersetCard_two_eq (lam ∘ σ)
  have h2 := two_mul_powersetCard_two_eq lam
  have hs : ∑ i : Fin n, (lam ∘ σ) i = ∑ i : Fin n, lam i :=
    Equiv.sum_comp σ lam
  have hsq : ∑ i : Fin n, (lam ∘ σ) i ^ 2 = ∑ i : Fin n, lam i ^ 2 :=
    Equiv.sum_comp σ (fun i ↦ lam i ^ 2)
  rw [hs, hsq] at h1
  linarith

private lemma sqrt_powersetCard_two_superadd {lam mu : Fin n → ℝ}
    (hlam₁ : 0 < ∑ i : Fin n, lam i)
    (hlam₂ : 0 < ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, ∏ i ∈ s, lam i)
    (hmu₁ : 0 < ∑ i : Fin n, mu i)
    (hmu₂ : 0 < ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, ∏ i ∈ s, mu i) :
    0 < ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, ∏ i ∈ s, (lam + mu) i ∧
      Real.sqrt (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, ∏ i ∈ s, lam i) +
        Real.sqrt (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, ∏ i ∈ s, mu i) ≤
      Real.sqrt (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, ∏ i ∈ s, (lam + mu) i) := by
  set s₁ : ℝ := ∑ i : Fin n, lam i
  set s₂ : ℝ := ∑ i : Fin n, mu i
  set q₁ : ℝ := ∑ i : Fin n, lam i ^ 2
  set q₂ : ℝ := ∑ i : Fin n, mu i ^ 2
  set q₁₂ : ℝ := ∑ i : Fin n, (lam i + mu i) ^ 2
  set r₁ : ℝ := Real.sqrt q₁
  set r₂ : ℝ := Real.sqrt q₂
  set a₁ : ℝ := Real.sqrt (2 * ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, ∏ i ∈ s, lam i)
  set a₂ : ℝ := Real.sqrt (2 * ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, ∏ i ∈ s, mu i)
  have hq₁_nn : 0 ≤ q₁ := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hq₂_nn : 0 ≤ q₂ := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have ha₁_sq : a₁ ^ 2 = s₁ ^ 2 - q₁ := by
    rw [Real.sq_sqrt (by linarith), two_mul_powersetCard_two_eq]
  have ha₂_sq : a₂ ^ 2 = s₂ ^ 2 - q₂ := by
    rw [Real.sq_sqrt (by linarith), two_mul_powersetCard_two_eq]
  have hr₁_sq : r₁ ^ 2 = q₁ := Real.sq_sqrt hq₁_nn
  have hr₂_sq : r₂ ^ 2 = q₂ := Real.sq_sqrt hq₂_nn
  have hcs : (∑ i : Fin n, lam i * mu i) ^ 2 ≤ q₁ * q₂ :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ lam mu
  have hdot_le : ∑ i : Fin n, lam i * mu i ≤ r₁ * r₂ := by
    have hmul : (r₁ * r₂) ^ 2 = q₁ * q₂ := by rw [mul_pow, hr₁_sq, hr₂_sq]
    have hle : (∑ i : Fin n, lam i * mu i) ^ 2 ≤ (r₁ * r₂) ^ 2 := by linarith
    exact le_of_sq_le_sq hle (mul_nonneg (Real.sqrt_nonneg q₁) (Real.sqrt_nonneg q₂))
  have hq₁₂_le : q₁₂ ≤ (r₁ + r₂) ^ 2 := by
    have hexp : q₁₂ = q₁ + 2 * (∑ i : Fin n, lam i * mu i) + q₂ := by
      simp only [q₁₂, q₁, q₂, add_sq, Finset.sum_add_distrib]
      have : ∑ i : Fin n, 2 * lam i * mu i = 2 * ∑ i : Fin n, lam i * mu i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    nlinarith [hr₁_sq, hr₂_sq, hdot_le]
  have hlorentz : a₁ * a₂ + r₁ * r₂ ≤ s₁ * s₂ := by
    have hsq_diff : (s₁ * s₂) ^ 2 - (a₁ * a₂ + r₁ * r₂) ^ 2 = (a₁ * r₂ - a₂ * r₁) ^ 2 := by
      have hs₁_sq : s₁ ^ 2 = a₁ ^ 2 + r₁ ^ 2 := by linarith
      have hs₂_sq : s₂ ^ 2 = a₂ ^ 2 + r₂ ^ 2 := by linarith
      calc (s₁ * s₂) ^ 2 - (a₁ * a₂ + r₁ * r₂) ^ 2
          = s₁ ^ 2 * s₂ ^ 2 - (a₁ * a₂ + r₁ * r₂) ^ 2 := by ring
        _ = (a₁ ^ 2 + r₁ ^ 2) * (a₂ ^ 2 + r₂ ^ 2) - (a₁ * a₂ + r₁ * r₂) ^ 2 := by
            rw [hs₁_sq, hs₂_sq]
        _ = (a₁ * r₂ - a₂ * r₁) ^ 2 := by ring
    have hle : (a₁ * a₂ + r₁ * r₂) ^ 2 ≤ (s₁ * s₂) ^ 2 := by
      linarith [sq_nonneg (a₁ * r₂ - a₂ * r₁)]
    exact le_of_sq_le_sq hle (mul_nonneg hlam₁.le hmu₁.le)
  have hsum_add : ∑ i : Fin n, (lam + mu) i = s₁ + s₂ := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, s₁, s₂]
  have hsq_add : ∑ i : Fin n, (lam + mu) i ^ 2 = q₁₂ := rfl
  have hmain : (a₁ + a₂) ^ 2 ≤
      2 * ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, ∏ i ∈ s, (lam + mu) i := by
    rw [two_mul_powersetCard_two_eq, hsum_add, hsq_add]
    nlinarith [ha₁_sq, ha₂_sq, hr₁_sq, hr₂_sq, hq₁₂_le, hlorentz]
  have ha₁_pos : 0 < a₁ := Real.sqrt_pos.mpr (by linarith)
  have ha₂_pos : 0 < a₂ := Real.sqrt_pos.mpr (by linarith)
  have hpos_add : 0 < ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
      ∏ i ∈ s, (lam + mu) i := by nlinarith
  refine ⟨hpos_add, ?_⟩
  have hsqrt2 : a₁ + a₂ ≤
      Real.sqrt (2 * ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
        ∏ i ∈ s, (lam + mu) i) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ a₁ + a₂)]
    exact Real.sqrt_le_sqrt hmain
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at hsqrt2
  have ha₁_eq : a₁ = Real.sqrt 2 *
      Real.sqrt (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, ∏ i ∈ s, lam i) :=
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) _
  have ha₂_eq : a₂ = Real.sqrt 2 *
      Real.sqrt (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, ∏ i ∈ s, mu i) :=
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) _
  rw [ha₁_eq, ha₂_eq, ← mul_add] at hsqrt2
  exact le_of_mul_le_mul_left hsqrt2 (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))

private lemma hasDerivAt_powersetCard_two_line (lam : Fin n → ℝ) (i : Fin n) :
    HasDerivAt
      (fun t : ℝ ↦ ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
        ∏ j ∈ s, (lam + t • (Pi.single i (1 : ℝ) : Fin n → ℝ)) j)
      ((∑ j : Fin n, lam j) - lam i) 0 := by
  have hfun : (fun t : ℝ ↦ ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
      ∏ j ∈ s, (lam + t • (Pi.single i (1 : ℝ) : Fin n → ℝ)) j) =
      fun t : ℝ ↦ (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, ∏ j ∈ s, lam j) +
        t * ((∑ j : Fin n, lam j) - lam i) := by
    funext t
    have h1 := two_mul_powersetCard_two_eq (lam + t • (Pi.single i (1 : ℝ) : Fin n → ℝ))
    have h2 := two_mul_powersetCard_two_eq lam
    have hs : ∑ j : Fin n, (lam + t • (Pi.single i (1 : ℝ) : Fin n → ℝ)) j =
        (∑ j : Fin n, lam j) + t := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hsq : ∑ j : Fin n, (lam + t • (Pi.single i (1 : ℝ) : Fin n → ℝ)) j ^ 2 =
        (∑ j : Fin n, lam j ^ 2) + 2 * t * lam i + t ^ 2 := by
      have hterm : ∀ j : Fin n, (lam + t • (Pi.single i (1 : ℝ) : Fin n → ℝ)) j ^ 2 =
          lam j ^ 2 + if j = i then 2 * t * lam i + t ^ 2 else 0 := fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
            mul_one, ↓reduceIte]; ring
        · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hji, smul_eq_mul, mul_zero,
            add_zero, hji, ↓reduceIte]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    rw [hs, hsq] at h1
    linarith
  rw [hfun]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ((∑ j : Fin n, lam j) - lam i)).const_add
    (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, ∏ j ∈ s, lam j)

/-- For every dimension $n \ge 2$, the open $2$-Hessian Gårding cone
$\Gamma_2 = \{\lambda \in \mathbb{R}^n : \sum_i \lambda_i > 0 \wedge \sigma_2(\lambda) > 0\}$
paired with $\sigma_2^{1/2}(\lambda) = \sqrt{\sigma_2(\lambda)}$ is a concave positively
$1$-homogeneous spectral operator (`\label{prop:shp-alex-sigma2-op}`). -/
theorem isConcaveHomogeneousSpectralOp_sigmaTwoSqrt (hn : 2 ≤ n) :
    IsConcaveHomogeneousSpectralOp
      {lam : Fin n → ℝ |
        0 < ∑ i : Fin n, lam i ∧
          0 < ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, ∏ i ∈ s, lam i}
      (fun lam ↦
        Real.sqrt (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, ∏ i ∈ s, lam i)) := by
  let σ₂ : (Fin n → ℝ) → ℝ :=
    fun lam ↦ ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, ∏ i ∈ s, lam i
  let Γ₂ : Set (Fin n → ℝ) := {lam : Fin n → ℝ | 0 < ∑ i : Fin n, lam i ∧ 0 < σ₂ lam}
  let f : (Fin n → ℝ) → ℝ := fun lam ↦ Real.sqrt (σ₂ lam)
  have hsum_cont : Continuous (fun lam : Fin n → ℝ ↦ ∑ i : Fin n, lam i) := by fun_prop
  have hσ₂_cont : Continuous σ₂ := by fun_prop
  have hσ₂_cd : ContDiff ℝ 2 σ₂ := by fun_prop
  have hΓ₂_open : IsOpen Γ₂ :=
    (isOpen_lt continuous_const hsum_cont).inter (isOpen_lt continuous_const hσ₂_cont)
  have hΓ₂_smul : ∀ {t : ℝ}, 0 < t → ∀ {lam : Fin n → ℝ}, lam ∈ Γ₂ → t • lam ∈ Γ₂ := by
    intro t ht lam hlam
    refine ⟨?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact mul_pos ht hlam.1
    · rw [show σ₂ (t • lam) = t ^ 2 * σ₂ lam from powersetCard_two_smul t lam]
      exact mul_pos (sq_pos_of_pos ht) hlam.2
  have hΓ₂_cone : IsSymmetricOpenConvexCone Γ₂ := by
    refine ⟨hΓ₂_open, ?_, ?_, hΓ₂_smul, ?_, ?_⟩
    · intro lam hlam mu hmu a b ha hb hab
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · obtain rfl : b = 1 := by linarith
        simpa using hmu
      rcases eq_or_lt_of_le hb with rfl | hb_pos
      · obtain rfl : a = 1 := by linarith
        simpa using hlam
      have ha_mem := hΓ₂_smul ha_pos hlam
      have hb_mem := hΓ₂_smul hb_pos hmu
      exact ⟨by simp only [Pi.add_apply, Finset.sum_add_distrib]; linarith [ha_mem.1, hb_mem.1],
        (sqrt_powersetCard_two_superadd ha_mem.1 ha_mem.2 hb_mem.1 hb_mem.2).1⟩
    · intro h0
      have := h0.1
      simp at this
    · intro σ lam hlam
      exact ⟨by simpa [Equiv.sum_comp σ lam] using hlam.1,
        by simpa [σ₂, powersetCard_two_perm σ lam] using hlam.2⟩
    · intro lam hpos
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      refine ⟨Finset.sum_pos (fun i _ ↦ hpos i) Finset.univ_nonempty, ?_⟩
      have hne : ((Finset.univ : Finset (Fin n)).powersetCard 2).Nonempty := by
        refine ⟨({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)), ?_⟩
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, Finset.card_pair (by intro h; simp [Fin.ext_iff] at h)⟩
      exact Finset.sum_pos (fun s _ ↦ Finset.prod_pos fun i _ ↦ hpos i) hne
  have hf_eq_rpow : f = fun lam ↦ (σ₂ lam) ^ (1 / 2 : ℝ) := by
    funext lam; exact Real.sqrt_eq_rpow (σ₂ lam)
  have hf_cont : ContinuousOn f (closure Γ₂) := (Real.continuous_sqrt.comp hσ₂_cont).continuousOn
  have hf_cd : ContDiffOn ℝ 2 f Γ₂ := by
    rw [hf_eq_rpow]
    intro lam hlam
    exact ((Real.contDiffAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hlam.2.ne')).comp lam
      hσ₂_cd.contDiffAt).contDiffWithinAt
  have hf_symm : ∀ (σ : Equiv.Perm (Fin n)), ∀ lam ∈ closure Γ₂, f (lam ∘ σ) = f lam :=
    fun σ lam _ ↦ by simp only [f, σ₂, powersetCard_two_perm]
  have hf_pos : ∀ lam ∈ Γ₂, 0 < f lam := fun lam hlam ↦ Real.sqrt_pos.mpr hlam.2
  have hf_fr : ∀ lam ∈ frontier Γ₂, f lam = 0 := by
    intro lam hfr
    have hcl : lam ∈ closure Γ₂ := hfr.1
    have hnot : lam ∉ Γ₂ := by
      have hnot_int : lam ∉ interior Γ₂ := hfr.2
      rwa [hΓ₂_open.interior_eq] at hnot_int
    have hsum_nn : 0 ≤ ∑ i : Fin n, lam i := by
      have hsub : Γ₂ ⊆ {μ : Fin n → ℝ | 0 ≤ ∑ i : Fin n, μ i} := fun μ hμ ↦ hμ.1.le
      have hclosed : IsClosed {μ : Fin n → ℝ | 0 ≤ ∑ i : Fin n, μ i} :=
        isClosed_le continuous_const hsum_cont
      exact closure_minimal hsub hclosed hcl
    have hσ₂_nn : 0 ≤ σ₂ lam := by
      have hsub : Γ₂ ⊆ {μ : Fin n → ℝ | 0 ≤ σ₂ μ} := fun μ hμ ↦ hμ.2.le
      have hclosed : IsClosed {μ : Fin n → ℝ | 0 ≤ σ₂ μ} := isClosed_le continuous_const hσ₂_cont
      exact closure_minimal hsub hclosed hcl
    have hσ₂_eq : σ₂ lam = 0 := by
      rcases eq_or_lt_of_le hσ₂_nn with h0 | hpos
      · exact h0.symm
      · exfalso
        have hsq_nn : 0 ≤ ∑ i : Fin n, lam i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
        have h2 := two_mul_powersetCard_two_eq lam
        have hsum_pos : 0 < ∑ i : Fin n, lam i := by
          rcases eq_or_lt_of_le hsum_nn with h0 | hp
          · exfalso; rw [← h0] at h2; nlinarith
          · exact hp
        exact hnot ⟨hsum_pos, hpos⟩
    simp [f, hσ₂_eq]
  have hf_ell : ∀ lam ∈ Γ₂, ∀ i : Fin n, 0 < vecPartial f lam i := by
    intro lam hlam i
    have hline : HasDerivAt (fun t : ℝ ↦ f (lam + t • (Pi.single i (1 : ℝ) : Fin n → ℝ)))
        ((1 / 2 : ℝ) * (σ₂ lam) ^ ((1 / 2 : ℝ) - 1) * ((∑ j : Fin n, lam j) - lam i)) 0 := by
      have h1 := hasDerivAt_powersetCard_two_line lam i
      have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ (1 / 2 : ℝ))
          ((1 / 2 : ℝ) * (σ₂ lam) ^ ((1 / 2 : ℝ) - 1))
          (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
            ∏ j ∈ s, (lam + (0 : ℝ) • (Pi.single i (1 : ℝ) : Fin n → ℝ)) j) := by
        simpa [σ₂] using Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hlam.2.ne')
      have h2 := hrpow.comp (0 : ℝ) h1
      simpa only [hf_eq_rpow, Function.comp_def, σ₂] using h2
    have hdiff_at : DifferentiableAt ℝ f lam :=
      (hf_cd.differentiableOn (by decide)).differentiableAt (hΓ₂_open.mem_nhds hlam)
    have hline_vec : HasDerivAt (fun t : ℝ ↦ f (lam + t • (Pi.single i (1 : ℝ) : Fin n → ℝ)))
        (vecPartial f lam i) 0 := by
      have haff : HasDerivAt (fun t : ℝ ↦ lam + t • (Pi.single i (1 : ℝ) : Fin n → ℝ))
          (Pi.single i (1 : ℝ) : Fin n → ℝ) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (Pi.single i (1 : ℝ) : Fin n → ℝ)).const_add lam
      have hdiff_at' : HasFDerivAt f (fderiv ℝ f lam)
          (lam + (0 : ℝ) • (Pi.single i (1 : ℝ) : Fin n → ℝ)) := by
        simpa using hdiff_at.hasFDerivAt
      exact hdiff_at'.comp_hasDerivAt (0 : ℝ) haff
    have hvp : vecPartial f lam i =
        (1 / 2 : ℝ) * (σ₂ lam) ^ ((1 / 2 : ℝ) - 1) * ((∑ j : Fin n, lam j) - lam i) :=
      hline_vec.unique hline
    rw [hvp]
    have hnum_pos : 0 < (∑ j : Fin n, lam j) - lam i := by
      have h2 := two_mul_powersetCard_two_eq lam
      have hle_sq : lam i ^ 2 ≤ ∑ j : Fin n, lam j ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (lam j)) (Finset.mem_univ i)
      have hprod : 0 < ((∑ j : Fin n, lam j) - lam i) * ((∑ j : Fin n, lam j) + lam i) := by
        nlinarith [hlam.2]
      by_contra hle
      push Not at hle
      have hadd_pos : 0 < (∑ j : Fin n, lam j) + lam i := by linarith [hlam.1]
      nlinarith
    exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hlam.2 _)) hnum_pos
  have hf_hom : ∀ {t : ℝ}, 0 < t → ∀ lam ∈ Γ₂, f (t • lam) = t * f lam := by
    intro t ht lam _
    simp only [f, σ₂, powersetCard_two_smul, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  have hf_conc : ConcaveOn ℝ Γ₂ f := by
    refine ⟨hΓ₂_cone.2.1, fun lam hlam mu hmu a b ha hb hab ↦ ?_⟩
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · obtain rfl : b = 1 := by linarith
      simp
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · obtain rfl : a = 1 := by linarith
      simp
    have ha_mem := hΓ₂_smul ha_pos hlam
    have hb_mem := hΓ₂_smul hb_pos hmu
    have hsup := (sqrt_powersetCard_two_superadd ha_mem.1 ha_mem.2 hb_mem.1 hb_mem.2).2
    have hfa := hf_hom ha_pos lam hlam
    have hfb := hf_hom hb_pos mu hmu
    simpa only [smul_eq_mul, f, σ₂, hfa, hfb] using hsup
  exact ⟨hΓ₂_cone, hf_cont, hf_cd, hf_symm, ⟨hf_pos, hf_fr⟩, hf_ell, hf_conc, hf_hom⟩

/-- Almost-everywhere Alexandrov twice differentiability for the four-dimensional $\sigma_2$
Hessian equation (Shankar–Yuan 2025, *Ann. of Math.* **201**, 489–513, Theorem 1.1, combined with
Caffarelli–Nirenberg–Spruck 1985 ball Dirichlet solvability, viscosity comparison, and
Evans–Krylov regularity): if $\Omega \subseteq \mathbb{R}^4$ is open, $c > 0$, and
$u : \mathbb{R}^4 \to \mathbb{R}$ is $L$-Lipschitz on $\Omega$ and a viscosity solution of
$F_{\Gamma_2, \sigma_2^{1/2}}(D^2 u) - c = 0$ on $\Omega$, then $u$ admits a second-order Taylor
expansion at Lebesgue-almost every point of $\Omega$ (`\label{thm:shp-alex-shankar-yuan}`). -/
megatheorem shankar_yuan_spectral_alexandrov
    {Ω : Set (EuclideanSpace ℝ (Fin 4))} (hΩ : IsOpen Ω) {c : ℝ} (hc : 0 < c)
    {u : EuclideanSpace ℝ (Fin 4) → ℝ} (hu_lip : ∃ L : ℝ≥0, LipschitzOnWith L u Ω)
    (hvisc : IsMatrixViscositySolution
      (fun M ↦ spectralMatrixOp
        {lam : Fin 4 → ℝ |
          0 < ∑ i : Fin 4, lam i ∧
            0 < ∑ s ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, ∏ i ∈ s, lam i}
        (fun lam ↦
          Real.sqrt (∑ s ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, ∏ i ∈ s, lam i))
        M - c)
      Ω u) :
    IsAlexandrovTwiceDiffAE Ω u

/-- Standard-Lean-axioms non-vacuity and base-case check for `shankar_yuan_spectral_alexandrov`:
on the unit ball $B_1(0) \subset \mathbb{R}^4$ with $c = \sqrt{6} > 0$, the quadratic function
$u(x) = \frac{1}{2}\|x\|^2$ is $1$-Lipschitz, solves $F_{\Gamma_2, \sigma_2^{1/2}}(D^2 u) -
\sqrt{6} = 0$ in the viscosity sense, and is Alexandrov twice differentiable almost everywhere
without invoking any external pillar. -/
private example :
    let Γ₂ : Set (Fin 4 → ℝ) :=
      {lam : Fin 4 → ℝ |
        0 < ∑ i : Fin 4, lam i ∧
          0 < ∑ s ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, ∏ i ∈ s, lam i}
    let f : (Fin 4 → ℝ) → ℝ :=
      fun lam ↦ Real.sqrt (∑ s ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, ∏ i ∈ s, lam i)
    let Ω : Set (EuclideanSpace ℝ (Fin 4)) := Metric.ball 0 1
    let c : ℝ := Real.sqrt 6
    let u : EuclideanSpace ℝ (Fin 4) → ℝ := matQuadPoly 0 0 (1 : Matrix (Fin 4) (Fin 4) ℝ) 0
    IsOpen Ω ∧ 0 < c ∧ (∃ L : ℝ≥0, LipschitzOnWith L u Ω) ∧
      IsMatrixViscositySolution (fun M ↦ spectralMatrixOp Γ₂ f M - c) Ω u ∧
      IsAlexandrovTwiceDiffAE Ω u := by
  intro Γ₂ f Ω c u
  have hΓf : IsConcaveHomogeneousSpectralOp Γ₂ f :=
    isConcaveHomogeneousSpectralOp_sigmaTwoSqrt (n := 4) (by decide)
  have hu_eq : ∀ x : EuclideanSpace ℝ (Fin 4), u x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := fun x ↦ by
    simp only [u, matQuadPoly_def, sub_zero, inner_zero_left, zero_add, Matrix.one_apply, ite_mul,
      one_mul, zero_mul, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [sq]
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by norm_num)
  have hu_lip : ∃ L : ℝ≥0, LipschitzOnWith L u Ω := by
    refine ⟨1, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    rw [NNReal.coe_one, one_mul, Real.dist_eq, hu_eq x, hu_eq y]
    have hx1 : ‖x‖ < 1 := by simpa [Ω, Metric.mem_ball, dist_zero_right] using hx
    have hy1 : ‖y‖ < 1 := by simpa [Ω, Metric.mem_ball, dist_zero_right] using hy
    have hdiff : |(1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * ‖y‖ ^ 2| =
        (1 / 2 : ℝ) * |‖x‖ + ‖y‖| * |‖x‖ - ‖y‖| := by
      rw [show (1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * ‖y‖ ^ 2 =
          (1 / 2 : ℝ) * ((‖x‖ + ‖y‖) * (‖x‖ - ‖y‖)) by ring,
        abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_assoc]
    rw [hdiff, abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))]
    have hsum : (1 / 2 : ℝ) * (‖x‖ + ‖y‖) ≤ 1 := by linarith
    have htri : |‖x‖ - ‖y‖| ≤ dist x y := by
      rw [dist_eq_norm]; exact abs_norm_sub_norm_le x y
    exact (mul_le_mul_of_nonneg_right hsum (abs_nonneg _)).trans (by simpa using htri)
  have hf_one : spectralMatrixOp Γ₂ f (1 : Matrix (Fin 4) (Fin 4) ℝ) = c := by
    rw [spectralMatrixOp_one_eq hΓf.1]
    simp only [f, c, Finset.prod_const_one, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hch : Nat.choose 4 2 = 6 := by decide
    rw [hch]
    norm_num
  have hu_visc : IsMatrixViscositySolution (fun M ↦ spectralMatrixOp Γ₂ f M - c) Ω u := by
    have hF_ell : IsSymmDegenerateElliptic (fun M ↦ spectralMatrixOp Γ₂ f M - c) := by
      rw [isSymmDegenerateElliptic_def]
      intro M hM N hN
      exact sub_le_sub_right (isSymmDegenerateElliptic_spectralMatrixOp hΓf M hM N hN) c
    have hu_cd2 : ContDiffOn ℝ 2 u Ω := (contDiff_matQuadPoly 2 0 0 1 0).contDiffOn
    refine isMatrixViscositySolution_of_contDiffOn hF_ell Metric.isOpen_ball hu_cd2 fun x _ ↦ ?_
    rw [hessianMatrix_matQuadPoly 0 0 Matrix.isHermitian_one 0 x, hf_one, sub_self]
  have hu_conv : ConvexOn ℝ Ω u := by
    refine ⟨convex_ball 0 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, hu_eq]
    have h1 : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
      calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg ha, abs_of_nonneg hb]
    have h2 : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
      have : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
          a * b * (‖x‖ - ‖y‖) ^ 2 := by
        calc a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2
            = (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - (a * ‖x‖ + b * ‖y‖) ^ 2 := by
                rw [hab, one_mul]
          _ = a * b * (‖x‖ - ‖y‖) ^ 2 := by ring
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))]
    have h3 : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 := by
      nlinarith [norm_nonneg (a • x + b • y)]
    linarith
  exact ⟨Metric.isOpen_ball, hc_pos, hu_lip, hu_visc,
    isAlexandrovTwiceDiffAE_of_convexOn measurableSet_ball hu_conv⟩

/-- Almost-everywhere Alexandrov twice differentiability for monotone power equations
$F_{\Gamma_2, \sigma_2^{1/2}}(D^2 u)^m - c = 0$ ($m \ge 1$, $c > 0$) on $\Omega \subseteq
\mathbb{R}^4$, including $\sigma_2(D^2 u) - c = 0$ at $m = 2$
(`\label{cor:shp-alex-monotone-comp}`). -/
@[megatheorem_corollary]
theorem isAlexandrovTwiceDiffAE_spectralMatrixOp_pow
    {Ω : Set (EuclideanSpace ℝ (Fin 4))} (hΩ : IsOpen Ω) {m : ℕ} (hm : 1 ≤ m)
    {c : ℝ} (hc : 0 < c) {u : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hu_lip : ∃ L : ℝ≥0, LipschitzOnWith L u Ω)
    (hvisc : IsMatrixViscositySolution
      (fun M ↦ spectralMatrixOp
        {lam : Fin 4 → ℝ |
          0 < ∑ i : Fin 4, lam i ∧
            0 < ∑ s ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, ∏ i ∈ s, lam i}
        (fun lam ↦
          Real.sqrt (∑ s ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, ∏ i ∈ s, lam i))
        M ^ m - c)
      Ω u) :
    IsAlexandrovTwiceDiffAE Ω u := by
  have hΓf := isConcaveHomogeneousSpectralOp_sigmaTwoSqrt (n := 4) (by decide)
  have hvisc' := (isMatrixViscositySolution_spectralMatrixOp_pow_eq_iff hΓf hc hm).mp hvisc
  exact shankar_yuan_spectral_alexandrov hΩ (Real.rpow_pos_of_pos hc _) hu_lip hvisc'

/-- Pointwise interior second-order Taylor point $(p, M)$ inside any open ball
$B_r(x_0) \subseteq \Omega \subseteq \mathbb{R}^4$ for a Lipschitz viscosity solution of
$F_{\Gamma_2, \sigma_2^{1/2}}(D^2 u)^m - c = 0$ (`\label{cor:shp-alex-monotone-comp}`). -/
@[megatheorem_corollary]
theorem exists_mem_ball_spectralMatrixOp_pow_taylor
    {Ω : Set (EuclideanSpace ℝ (Fin 4))} (hΩ : IsOpen Ω) {m : ℕ} (hm : 1 ≤ m)
    {c : ℝ} (hc : 0 < c) {u : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hu_lip : ∃ L : ℝ≥0, LipschitzOnWith L u Ω)
    (hvisc : IsMatrixViscositySolution
      (fun M ↦ spectralMatrixOp
        {lam : Fin 4 → ℝ |
          0 < ∑ i : Fin 4, lam i ∧
            0 < ∑ s ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, ∏ i ∈ s, lam i}
        (fun lam ↦
          Real.sqrt (∑ s ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, ∏ i ∈ s, lam i))
        M ^ m - c)
      Ω u)
    {x₀ : EuclideanSpace ℝ (Fin 4)} {r : ℝ} (hr : 0 < r) (hsub : Metric.ball x₀ r ⊆ Ω) :
    ∃ y ∈ Metric.ball x₀ r, ∃ (p : EuclideanSpace ℝ (Fin 4)) (M : Matrix (Fin 4) (Fin 4) ℝ),
      HasSecondOrderTaylorAt u y p M ∧
        M ∈ spectralMatrixCone
          {lam : Fin 4 → ℝ |
            0 < ∑ i : Fin 4, lam i ∧
              0 < ∑ s ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, ∏ i ∈ s, lam i} ∧
        spectralMatrixOp
          {lam : Fin 4 → ℝ |
            0 < ∑ i : Fin 4, lam i ∧
              0 < ∑ s ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, ∏ i ∈ s, lam i}
          (fun lam ↦
            Real.sqrt (∑ s ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, ∏ i ∈ s, lam i))
          M ^ m = c := by
  have hΓf := isConcaveHomogeneousSpectralOp_sigmaTwoSqrt (n := 4) (by decide)
  have hae := (isAlexandrovTwiceDiffAE_spectralMatrixOp_pow hΩ hm hc hu_lip hvisc).mono hsub
  obtain ⟨y, hy, p, M, hT⟩ := exists_mem_ball_isAlexandrovTwiceDiffAt hr hae
  have hF_cont : ContinuousOn
      (fun A ↦ spectralMatrixOp
        {lam : Fin 4 → ℝ |
          0 < ∑ i : Fin 4, lam i ∧
            0 < ∑ s ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, ∏ i ∈ s, lam i}
        (fun lam ↦
          Real.sqrt (∑ s ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, ∏ i ∈ s, lam i))
        A ^ m - c)
      {A | A.IsHermitian} :=
    ((continuousOn_spectralMatrixOp hΓf).pow m).sub continuousOn_const
  have hpow_eq : spectralMatrixOp
      {lam : Fin 4 → ℝ |
        0 < ∑ i : Fin 4, lam i ∧
          0 < ∑ s ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, ∏ i ∈ s, lam i}
      (fun lam ↦
        Real.sqrt (∑ s ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, ∏ i ∈ s, lam i))
      M ^ m = c := sub_eq_zero.mp
    (eq_zero_of_isMatrixViscositySolution_of_hasSecondOrderTaylorAt hF_cont hvisc (hsub hy) hT)
  have hMK : M ∈ spectralMatrixCone
      {lam : Fin 4 → ℝ |
        0 < ∑ i : Fin 4, lam i ∧
          0 < ∑ s ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, ∏ i ∈ s, lam i} := by
    by_contra hnot
    have hnot_eig : (isHermitian_spectralSymmPart M).eigenvalues ∉
        {lam : Fin 4 → ℝ |
          0 < ∑ i : Fin 4, lam i ∧
            0 < ∑ s ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, ∏ i ∈ s, lam i} :=
      fun h ↦ hnot ⟨hT.1, h⟩
    rw [spectralMatrixOp_of_notMem hnot_eig, zero_pow (by omega)] at hpow_eq
    linarith
  exact ⟨y, hy, p, M, hT, hMK, hpow_eq⟩

end AlexandrovRegularity

end PaperLib.PDE
