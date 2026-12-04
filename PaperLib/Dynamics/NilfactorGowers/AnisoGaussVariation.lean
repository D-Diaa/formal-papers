/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.NilfactorGowers.AnisoGaussKernel

import PaperLib.Dynamics.NilfactorGowers.AnisoGaussSquare
import PaperLib.Dynamics.NilfactorGowers.MartingaleVariation

/-!
# Anisotropic Gaussian Oscillation and $\lambda$-Jump Inequalities

This module proves uniform $L^p(\mathbb{R}^d)$ ($1 < p < \infty$) oscillation, $\lambda$-jump,
and maximal inequalities for `(anisoGaussAvg d k)_{k \in \mathbb{N}}` unconditionally under
standard Lean axioms for every dimension $d \in \mathbb{N}$ by combining:
1. The anisotropic dyadic martingale oscillation, $\lambda$-jump, and maximal inequalities in
   $L^p(\mathbb{R}^d)$ ($1 < p < \infty$,
   `MartingaleVariation.exists_anisoDyadicAvg_oscillation_jump_le`).
2. The full $L^p(\mathbb{R}^d)$ ($1 < p < \infty$) anisotropic Gaussian–dyadic square function
   bound (`AnisoGaussSquare.exists_eLpNorm_anisoGaussDyadicSq_le`).
3. Elementary pointwise $\ell^2$ comparison bounds for oscillation, $2$-variation, $\lambda$-jumps,
   and maximal operators.

## Main results
- `oscillationOperator_le_two_mul_l2`:
  $\mathcal{O}_J(\mathbb{N}, \mathrm{seq}, c) \le 2 \left(\sum_{k=0}^\infty |c_k|^2\right)^{1/2}$.
- `mul_jumpCountingFunction_rpow_half_le_two_mul_l2`:
  $\lambda \cdot N_\lambda(\mathbb{N}, c)^{1/2} \le 2 \left(\sum_{k=0}^\infty |c_k|^2\right)^{1/2}$.
- `exists_anisoGaussAvg_oscillation_jump_le`: uniform $L^p$ oscillation, $\lambda$-jump, and
  maximal bounds for `anisoGaussAvg d` for all $d \in \mathbb{N}$ and $1 < p < \infty$.

## References
- R. L. Jones, A. Seeger, and J. Wright, *Strong variational and jump inequalities in harmonic
  analysis*, Trans. Amer. Math. Soc. (2008), doi:10.1090/s0002-9947-08-04538-8.
- M. Mirek, E. M. Stein, and B. Trojan, *$\ell^p(\mathbb{Z}^d)$-estimates for discrete operators
  of Radon type: Variational estimates*, Invent. Math. (2017), doi:10.1007/s00222-017-0718-4.
- M. Mirek, E. M. Stein, and P. Zorin-Kranich, *A bootstrapping approach to jump inequalities
  and their applications*, Anal. PDE (2020), doi:10.2140/apde.2020.13.527.
-/

open MeasureTheory MeasureTheory.ContinuousPolyVar
open scoped ENNReal NNReal BigOperators

namespace PaperLib.Dynamics.NilfactorGowers

public section

/-! ### 1. Pointwise $\ell^2$ Comparison Bounds for Oscillation, Jumps, and Maximal -/

section PointwiseBounds

private lemma ofReal_norm_sub_rpow_two_le (u v : ℂ) :
    ENNReal.ofReal ‖u - v‖ ^ (2 : ℝ) ≤ 2 * ‖u‖ₑ ^ (2 : ℝ) + 2 * ‖v‖ₑ ^ (2 : ℝ) := by
  have hreal : ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    have htri : ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le _ _
    nlinarith [sq_nonneg (‖u‖ - ‖v‖), norm_nonneg (u - v)]
  calc ENNReal.ofReal ‖u - v‖ ^ (2 : ℝ)
      = ENNReal.ofReal (‖u - v‖ ^ 2) := by rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _)]
    _ ≤ ENNReal.ofReal (2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2) := ENNReal.ofReal_le_ofReal hreal
    _ = 2 * ‖u‖ₑ ^ (2 : ℝ) + 2 * ‖v‖ₑ ^ (2 : ℝ) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_ofNat, ENNReal.ofReal_pow (norm_nonneg _),
          ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm,
          ENNReal.rpow_two, ENNReal.rpow_two]

/-- For any strictly increasing sequence `seq : Fin (J + 1) → ℕ` and any
$c : \mathbb{N} \to \mathbb{C}$, the oscillation $\mathcal{O}_J(\mathbb{N}, \mathrm{seq}, c)$ is
bounded by $2 \left(\sum_{k=0}^\infty \|c_k\|^2\right)^{1/2}$. -/
theorem oscillationOperator_le_two_mul_l2 (J : ℕ) (seq : Fin (J + 1) → ℕ)
    (hseq : StrictMono seq) (c : ℕ → ℂ) :
    oscillationOperator Set.univ J seq c ≤
      2 * (∑' k : ℕ, ‖c k‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  classical
  have hterm : ∀ j : Fin J,
      (⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ (Set.univ : Set ℕ)),
        ENNReal.ofReal ‖c N - c (seq j.castSucc)‖ ^ (2 : ℝ)) ≤
      4 * ∑ k ∈ Finset.Ico (seq j.castSucc) (seq j.succ), ‖c k‖ₑ ^ (2 : ℝ) := by
    intro j
    refine iSup_le fun N ↦ iSup_le fun hN ↦ ?_
    have hN_mem : N ∈ Finset.Ico (seq j.castSucc) (seq j.succ) :=
      Finset.mem_Ico.mpr ⟨hN.1, hN.2.1⟩
    have hstart_mem : seq j.castSucc ∈ Finset.Ico (seq j.castSucc) (seq j.succ) :=
      Finset.mem_Ico.mpr ⟨le_rfl, hseq j.castSucc_lt_succ⟩
    have h1 : ‖c N‖ₑ ^ (2 : ℝ) ≤
        ∑ k ∈ Finset.Ico (seq j.castSucc) (seq j.succ), ‖c k‖ₑ ^ (2 : ℝ) :=
      Finset.single_le_sum (f := fun k ↦ ‖c k‖ₑ ^ (2 : ℝ)) (fun _ _ ↦ bot_le) hN_mem
    have h2 : ‖c (seq j.castSucc)‖ₑ ^ (2 : ℝ) ≤
        ∑ k ∈ Finset.Ico (seq j.castSucc) (seq j.succ), ‖c k‖ₑ ^ (2 : ℝ) :=
      Finset.single_le_sum (f := fun k ↦ ‖c k‖ₑ ^ (2 : ℝ)) (fun _ _ ↦ bot_le) hstart_mem
    calc ENNReal.ofReal ‖c N - c (seq j.castSucc)‖ ^ (2 : ℝ)
        ≤ 2 * ‖c N‖ₑ ^ (2 : ℝ) + 2 * ‖c (seq j.castSucc)‖ₑ ^ (2 : ℝ) :=
          ofReal_norm_sub_rpow_two_le _ _
      _ ≤ 2 * (∑ k ∈ Finset.Ico (seq j.castSucc) (seq j.succ), ‖c k‖ₑ ^ (2 : ℝ)) +
            2 * (∑ k ∈ Finset.Ico (seq j.castSucc) (seq j.succ), ‖c k‖ₑ ^ (2 : ℝ)) :=
          add_le_add (mul_le_mul_right h1 _) (mul_le_mul_right h2 _)
      _ = 4 * ∑ k ∈ Finset.Ico (seq j.castSucc) (seq j.succ), ‖c k‖ₑ ^ (2 : ℝ) := by ring
  have hdisj : ((Finset.univ : Finset (Fin J)) : Set (Fin J)).PairwiseDisjoint
      (fun j : Fin J ↦ Finset.Ico (seq j.castSucc) (seq j.succ)) := by
    intro j₁ _ j₂ _ hne
    change Disjoint (Finset.Ico (seq j₁.castSucc) (seq j₁.succ))
      (Finset.Ico (seq j₂.castSucc) (seq j₂.succ))
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    rw [Finset.mem_Ico] at hk₁ hk₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle : seq j₁.succ ≤ seq j₂.castSucc :=
        hseq.monotone (by rw [Fin.le_def]; change j₁.1 + 1 ≤ j₂.1; exact hlt)
      omega
    · have hle : seq j₂.succ ≤ seq j₁.castSucc :=
        hseq.monotone (by rw [Fin.le_def]; change j₂.1 + 1 ≤ j₁.1; exact hlt)
      omega
  have hsum_le : (∑ j : Fin J,
      ∑ k ∈ Finset.Ico (seq j.castSucc) (seq j.succ), ‖c k‖ₑ ^ (2 : ℝ)) ≤
      ∑' k : ℕ, ‖c k‖ₑ ^ (2 : ℝ) := by
    rw [← Finset.sum_biUnion hdisj]
    exact sum_le_tsum _
  rw [oscillationOperator_def]
  calc (∑ j : Fin J,
        ⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ (Set.univ : Set ℕ)),
          ENNReal.ofReal ‖c N - c (seq j.castSucc)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      ≤ (∑ j : Fin J,
          4 * ∑ k ∈ Finset.Ico (seq j.castSucc) (seq j.succ), ‖c k‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (Finset.sum_le_sum fun j _ ↦ hterm j) (by norm_num)
    _ = (4 * ∑ j : Fin J,
          ∑ k ∈ Finset.Ico (seq j.castSucc) (seq j.succ), ‖c k‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ (4 * ∑' k : ℕ, ‖c k‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (mul_le_mul_right hsum_le _) (by norm_num)
    _ = 2 * (∑' k : ℕ, ‖c k‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        congr 1
        rw [show (4 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (2 : ℝ) by norm_num, ← ENNReal.rpow_mul]
        norm_num

/-- Pointwise $2$-variation bound by the $\ell^2$ norm:
$\mathcal{V}^2(\mathbb{N}, c) \le 2 \left(\sum_{k=0}^\infty \|c_k\|^2\right)^{1/2}$. -/
private lemma rVariationSeminorm_two_le_two_mul_l2 (c : ℕ → ℂ) :
    rVariationSeminorm Set.univ 2 c ≤
      2 * (∑' k : ℕ, ‖c k‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  classical
  rw [rVariationSeminorm_def]
  refine iSup_le fun K ↦ iSup_le fun _ ↦ iSup_le fun s ↦ iSup_le fun hs ↦ iSup_le fun _ ↦ ?_
  have hsum_succ : (∑ j : Fin K, ‖c (s j.succ)‖ₑ ^ (2 : ℝ)) ≤ ∑' k : ℕ, ‖c k‖ₑ ^ (2 : ℝ) := by
    rw [← Finset.sum_image (f := fun k ↦ ‖c k‖ₑ ^ (2 : ℝ)) (g := fun j : Fin K ↦ s j.succ)
      (fun i _ j _ h ↦ Fin.succ_injective K (hs.injective h))]
    exact sum_le_tsum _
  have hsum_cast : (∑ j : Fin K, ‖c (s j.castSucc)‖ₑ ^ (2 : ℝ)) ≤ ∑' k : ℕ, ‖c k‖ₑ ^ (2 : ℝ) := by
    rw [← Finset.sum_image (f := fun k ↦ ‖c k‖ₑ ^ (2 : ℝ)) (g := fun j : Fin K ↦ s j.castSucc)
      (fun i _ j _ h ↦ Fin.castSucc_injective K (hs.injective h))]
    exact sum_le_tsum _
  have hsum_le : (∑ j : Fin K, ENNReal.ofReal ‖c (s j.succ) - c (s j.castSucc)‖ ^ (2 : ℝ)) ≤
      4 * ∑' k : ℕ, ‖c k‖ₑ ^ (2 : ℝ) := by
    calc ∑ j : Fin K, ENNReal.ofReal ‖c (s j.succ) - c (s j.castSucc)‖ ^ (2 : ℝ)
        ≤ ∑ j : Fin K, (2 * ‖c (s j.succ)‖ₑ ^ (2 : ℝ) + 2 * ‖c (s j.castSucc)‖ₑ ^ (2 : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ ofReal_norm_sub_rpow_two_le _ _
      _ = 2 * (∑ j : Fin K, ‖c (s j.succ)‖ₑ ^ (2 : ℝ)) +
            2 * (∑ j : Fin K, ‖c (s j.castSucc)‖ₑ ^ (2 : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * (∑' k : ℕ, ‖c k‖ₑ ^ (2 : ℝ)) + 2 * (∑' k : ℕ, ‖c k‖ₑ ^ (2 : ℝ)) :=
          add_le_add (mul_le_mul_right hsum_succ _) (mul_le_mul_right hsum_cast _)
      _ = 4 * ∑' k : ℕ, ‖c k‖ₑ ^ (2 : ℝ) := by ring
  calc (∑ j : Fin K, ENNReal.ofReal ‖c (s j.succ) - c (s j.castSucc)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      ≤ (4 * ∑' k : ℕ, ‖c k‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hsum_le (by norm_num)
    _ = 2 * (∑' k : ℕ, ‖c k‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        congr 1
        rw [show (4 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (2 : ℝ) by norm_num, ← ENNReal.rpow_mul]
        norm_num

/-- For any $\lambda > 0$ and any $c : \mathbb{N} \to \mathbb{C}$,
$\lambda \cdot N_\lambda(\mathbb{N}, c)^{1/2} \le
  2 \left(\sum_{k=0}^\infty \|c_k\|^2\right)^{1/2}$. -/
theorem mul_jumpCountingFunction_rpow_half_le_two_mul_l2 {lam : ℝ} (hlam : 0 < lam)
    (c : ℕ → ℂ) :
    ENNReal.ofReal lam *
        ((jumpCountingFunction Set.univ lam c).toENNReal) ^ (1 / 2 : ℝ) ≤
      2 * (∑' k : ℕ, ‖c k‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have h1 := rpow_mul_jumpCountingFunction_le_rVariationSeminorm_rpow Set.univ
    (r := 2) zero_lt_two hlam c
  calc ENNReal.ofReal lam * ((jumpCountingFunction Set.univ lam c).toENNReal) ^ (1 / 2 : ℝ)
      = (ENNReal.ofReal (lam ^ (2 : ℝ)) * (jumpCountingFunction Set.univ lam c).toENNReal) ^
          (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        congr 1
        rw [← ENNReal.ofReal_rpow_of_pos hlam, ← ENNReal.rpow_mul]
        norm_num
    _ ≤ (rVariationSeminorm Set.univ 2 c ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow h1 (by norm_num)
    _ = rVariationSeminorm Set.univ 2 c := by rw [← ENNReal.rpow_mul]; norm_num
    _ ≤ 2 * (∑' k : ℕ, ‖c k‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        rVariationSeminorm_two_le_two_mul_l2 c

private lemma maximalSupSeminorm_add_le_l2 (a b : ℕ → ℂ) :
    maximalSupSeminorm Set.univ a ≤
      maximalSupSeminorm Set.univ b + (∑' k : ℕ, ‖a k - b k‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [maximalSupSeminorm_def]
  refine iSup_le fun k ↦ iSup_le fun _ ↦ ?_
  have h1 : ‖a k‖ₑ ≤ ‖b k‖ₑ + ‖a k - b k‖ₑ := by
    simpa [sub_add_cancel] using eNorm_add_le (b k) (a k - b k)
  have h2 : ‖b k‖ₑ ≤ maximalSupSeminorm Set.univ b := by
    rw [maximalSupSeminorm_def]
    exact le_iSup_of_le k (le_iSup_of_le trivial (by rw [ofReal_norm]))
  have h3 : ‖a k - b k‖ₑ ≤ (∑' n : ℕ, ‖a n - b n‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    have hle : ‖a k - b k‖ₑ ^ (2 : ℝ) ≤ ∑' n : ℕ, ‖a n - b n‖ₑ ^ (2 : ℝ) := by
      have := sum_le_tsum (f := fun n ↦ ‖a n - b n‖ₑ ^ (2 : ℝ)) {k}
      simpa using this
    calc ‖a k - b k‖ₑ = (‖a k - b k‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [← ENNReal.rpow_mul]; norm_num
      _ ≤ (∑' n : ℕ, ‖a n - b n‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hle (by norm_num)
  rw [ofReal_norm]
  exact h1.trans (add_le_add h2 h3)

private lemma eLpNorm_add_ennreal_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤) {u v : X → ℝ≥0∞}
    (hu : Measurable u) (hv : Measurable v) :
    eLpNorm (fun x ↦ u x + v x) p μ ≤ eLpNorm u p μ + eLpNorm v p μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hpr1 : 1 ≤ p.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hpt).mpr hp1
  have huv : Measurable (fun x ↦ u x + v x) := hu.add hv
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt huv.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hu.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hv.aestronglyMeasurable]
  simpa only [eNorm_eq_self, Pi.add_apply] using
    ENNReal.lintegral_Lp_add_le hu.aemeasurable hv.aemeasurable hpr1

private lemma eLpNorm_const_mul_ennreal {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤) (c : ℝ≥0∞) {u : X → ℝ≥0∞} (hu : Measurable u) :
    eLpNorm (fun x ↦ c * u x) p μ = c * eLpNorm u p μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hpr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hcu : Measurable (fun x ↦ c * u x) := measurable_const.mul hu
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hcu.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hu.aestronglyMeasurable]
  simp only [eNorm_eq_self]
  have hrew : (fun x ↦ (c * u x) ^ p.toReal) = fun x ↦ c ^ p.toReal * u x ^ p.toReal := by
    ext x; exact ENNReal.mul_rpow_of_nonneg c (u x) hpr0.le
  rw [hrew, lintegral_const_mul _ (hu.pow_const p.toReal),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hpr0.ne', ENNReal.rpow_one]

end PointwiseBounds

/-! ### 2. Main Anisotropic Gaussian Variation Theorem -/

section MainTheorem

/-- Pointwise invariance of `anisoGaussAvg d k` under a.e.-equal modifications of `F`. -/
private lemma anisoGaussAvg_eq_of_ae_eq {d : ℕ} {F F' : (Fin d → ℝ) → ℂ} (h : F =ᵐ[volume] F')
    (k : ℕ) (x : Fin d → ℝ) :
    anisoGaussAvg d k F x = anisoGaussAvg d k F' x := by
  rw [anisoGaussAvg_def, anisoGaussAvg_def]
  have hshift : (fun y : Fin d → ℝ ↦ F (x + y)) =ᵐ[volume] fun y ↦ F' (x + y) :=
    (measurePreserving_add_left volume x).quasiMeasurePreserving.ae_eq_comp h
  exact integral_congr_ae (hshift.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy])

/-- Uniform $L^p(\mathbb{R}^d)$ oscillation, $\lambda$-jump, and maximal inequalities for the
anisotropic Gaussian averaging operators `(anisoGaussAvg d k)_{k \in \mathbb{N}}`, for every
dimension $d \in \mathbb{N}$, every $1 < p < \infty$, and every $F \in L^p(\mathbb{R}^d)$. -/
theorem exists_anisoGaussAvg_oscillation_jump_le
    (d : ℕ) {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) :
    ∃ B : ℝ≥0, ∀ F : (Fin d → ℝ) → ℂ, MemLp F p volume →
      (∀ (J : ℕ) (seq : Fin (J + 1) → ℕ), StrictMono seq →
        eLpNorm (oscillationFunctional Set.univ J seq (fun k ↦ anisoGaussAvg d k F)) p volume ≤
          (B : ℝ≥0∞) * eLpNorm F p volume) ∧
      (∀ lam : ℝ, 0 < lam →
        eLpNorm (fun x ↦ ENNReal.ofReal lam *
          ((jumpCountingFunctional Set.univ lam
            (fun k ↦ anisoGaussAvg d k F) x).toENNReal) ^ (1 / 2 : ℝ)) p volume ≤
          (B : ℝ≥0∞) * eLpNorm F p volume) ∧
      eLpNorm (maximalSupFunctional Set.univ (fun k ↦ anisoGaussAvg d k F)) p volume ≤
        (B : ℝ≥0∞) * eLpNorm F p volume := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, fun F hF ↦ ?_⟩
    let F' : (Fin 0 → ℝ) → ℂ := hF.aestronglyMeasurable.mk F
    have hF'_meas : Measurable F' := hF.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hF_ae : F =ᵐ[volume] F' := hF.aestronglyMeasurable.ae_eq_mk
    have hG_eq : (fun k ↦ anisoGaussAvg 0 k F) = fun k ↦ anisoGaussAvg 0 k F' := by
      ext k x; exact anisoGaussAvg_eq_of_ae_eq hF_ae k x
    have hconst : ∀ (k : ℕ) (x : Fin 0 → ℝ), anisoGaussAvg 0 k F' x = anisoGaussAvg 0 0 F' x := by
      intro k x
      rw [anisoGaussAvg_eq_anisoGaussAvgZ, anisoGaussAvg_eq_anisoGaussAvgZ,
        anisoGaussAvgZ_def, anisoGaussAvgZ_def]
      congr 1
    rw [hG_eq, show eLpNorm F p volume = eLpNorm F' p volume from eLpNorm_congr_ae hF_ae]
    refine ⟨fun J seq _ ↦ ?_, fun lam hlam ↦ ?_, ?_⟩
    · have h0 : oscillationFunctional Set.univ J seq (fun k ↦ anisoGaussAvg 0 k F') = 0 := by
        ext x
        rw [oscillationFunctional_apply,
          show (fun k ↦ anisoGaussAvg 0 k F' x) = fun _ ↦ anisoGaussAvg 0 0 F' x from
            funext fun k ↦ hconst k x,
          oscillationOperator_const]
        rfl
      rw [h0, eLpNorm_zero]; exact zero_le
    · have h0 : (fun x ↦ ENNReal.ofReal lam *
          ((jumpCountingFunctional Set.univ lam
            (fun k ↦ anisoGaussAvg 0 k F') x).toENNReal) ^ (1 / 2 : ℝ)) = 0 := by
        ext x
        rw [jumpCountingFunctional_apply,
          show (fun k ↦ anisoGaussAvg 0 k F' x) = fun _ ↦ anisoGaussAvg 0 0 F' x from
            funext fun k ↦ hconst k x,
          jumpCountingFunction_const_of_nonneg Set.univ hlam.le]
        simp
      rw [h0, eLpNorm_zero]; exact zero_le
    · have hmax : maximalSupFunctional Set.univ (fun k ↦ anisoGaussAvg 0 k F') =
          fun x ↦ ‖anisoGaussAvgZ 0 0 F' x‖ₑ := by
        ext x
        rw [maximalSupFunctional_apply, maximalSupSeminorm_def]
        have hrew : ∀ k : ℕ, ENNReal.ofReal ‖anisoGaussAvg 0 k F' x‖ =
            ‖anisoGaussAvgZ 0 0 F' x‖ₑ := fun k ↦ by
          rw [hconst k x, anisoGaussAvg_eq_anisoGaussAvgZ, Nat.cast_zero, ofReal_norm]
        simp_rw [hrew]
        simp
      rw [hmax, ENNReal.coe_one, one_mul]
      have hle := eLpNorm_anisoGaussAvgZ_le 0 0 hp.le hpt hF'_meas
      have heq : eLpNorm (fun x ↦ ‖anisoGaussAvgZ 0 0 F' x‖ₑ) p volume =
          eLpNorm (anisoGaussAvgZ 0 0 F') p volume := by
        have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
        have hm0 : Measurable (anisoGaussAvgZ 0 0 F') := by
          have : anisoGaussAvgZ 0 0 F' = anisoGaussAvg 0 0 F' :=
            funext fun x ↦ by rw [anisoGaussAvg_eq_anisoGaussAvgZ, Nat.cast_zero]
          rw [this]; exact measurable_anisoGaussAvg 0 0 hF'_meas
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hm0.eNorm.aestronglyMeasurable,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hm0.aestronglyMeasurable]
        simp only [eNorm_eq_self]
      rw [heq]; exact hle
  obtain ⟨C₁, hC₁⟩ := exists_anisoDyadicAvg_oscillation_jump_le hp hpt hd
  obtain ⟨C₂, hC₂⟩ := exists_eLpNorm_anisoGaussDyadicSq_le d hp hpt
  refine ⟨2 * C₁ + 4 * C₂, fun F hF ↦ ?_⟩
  let F' : (Fin d → ℝ) → ℂ := hF.aestronglyMeasurable.mk F
  have hF'_meas : Measurable F' := hF.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hF_ae : F =ᵐ[volume] F' := hF.aestronglyMeasurable.ae_eq_mk
  have hF'_mem : MemLp F' p volume := hF.ae_eq hF_ae
  have hG_eq : (fun k ↦ anisoGaussAvg d k F) = fun k ↦ anisoGaussAvg d k F' := by
    ext k x; exact anisoGaussAvg_eq_of_ae_eq hF_ae k x
  rw [hG_eq, show eLpNorm F p volume = eLpNorm F' p volume from eLpNorm_congr_ae hF_ae]
  obtain ⟨hE_osc, hE_jump, hE_max⟩ := hC₁ F' hF'_meas hF'_mem
  have hS_bd := hC₂ hF'_meas hF'_mem
  have hS_meas : Measurable (anisoGaussDyadicSq d F') := measurable_anisoGaussDyadicSq d hF'_meas
  have hG_meas : ∀ k, Measurable (anisoGaussAvg d k F') :=
    fun k ↦ measurable_anisoGaussAvg d k hF'_meas
  have hE_meas : ∀ k, Measurable (anisoDyadicAvg d k F') :=
    fun k ↦ measurable_anisoDyadicAvg d k F'
  refine ⟨fun J seq hseq ↦ ?_, fun lam hlam ↦ ?_, ?_⟩
  · -- Oscillation bound: `O_J(G F') ≤ O_J(E F') + 2 * S_GD F'`.
    have hpw : ∀ x, oscillationFunctional Set.univ J seq (fun k ↦ anisoGaussAvg d k F') x ≤
        oscillationFunctional Set.univ J seq (fun k ↦ anisoDyadicAvg d k F') x +
          2 * anisoGaussDyadicSq d F' x := fun x ↦ by
      rw [oscillationFunctional_apply, oscillationFunctional_apply]
      have hsplit : (fun k ↦ anisoGaussAvg d k F' x) =
          (fun k ↦ anisoDyadicAvg d k F' x) +
            fun k ↦ anisoGaussAvg d k F' x - anisoDyadicAvg d k F' x := by
        ext k; simp
      rw [hsplit]
      calc oscillationOperator Set.univ J seq
              ((fun k ↦ anisoDyadicAvg d k F' x) +
                fun k ↦ anisoGaussAvg d k F' x - anisoDyadicAvg d k F' x)
          ≤ oscillationOperator Set.univ J seq (fun k ↦ anisoDyadicAvg d k F' x) +
              oscillationOperator Set.univ J seq
                (fun k ↦ anisoGaussAvg d k F' x - anisoDyadicAvg d k F' x) :=
            oscillationOperator_add_le Set.univ J seq _ _
        _ ≤ oscillationOperator Set.univ J seq (fun k ↦ anisoDyadicAvg d k F' x) +
              2 * anisoGaussDyadicSq d F' x :=
            add_le_add le_rfl (oscillationOperator_le_two_mul_l2 J seq hseq _)
    have hGo_meas : Measurable (oscillationFunctional Set.univ J seq
        (fun k ↦ anisoGaussAvg d k F')) :=
      measurable_oscillationFunctional Set.univ J seq hG_meas
    have hEo_meas : Measurable (oscillationFunctional Set.univ J seq
        (fun k ↦ anisoDyadicAvg d k F')) :=
      measurable_oscillationFunctional Set.univ J seq hE_meas
    have h1 := eLpNorm_mono_eNorm (p := p) (μ := volume)
      (g := fun x ↦ oscillationFunctional Set.univ J seq (fun k ↦ anisoDyadicAvg d k F') x +
        2 * anisoGaussDyadicSq d F' x)
      hGo_meas.aestronglyMeasurable fun x ↦ by simpa only [eNorm_eq_self] using hpw x
    have h2S : Measurable (fun x ↦ (2 : ℝ≥0∞) * anisoGaussDyadicSq d F' x) :=
      measurable_const.mul hS_meas
    have h2 := eLpNorm_add_ennreal_le (μ := volume) hp.le hpt hEo_meas h2S
    rw [eLpNorm_const_mul_ennreal hp.le hpt 2 hS_meas] at h2
    calc eLpNorm (oscillationFunctional Set.univ J seq (fun k ↦ anisoGaussAvg d k F')) p volume
        ≤ eLpNorm (oscillationFunctional Set.univ J seq (fun k ↦ anisoDyadicAvg d k F')) p volume +
            2 * eLpNorm (anisoGaussDyadicSq d F') p volume := h1.trans h2
      _ ≤ (C₁ : ℝ≥0∞) * eLpNorm F' p volume + 2 * ((C₂ : ℝ≥0∞) * eLpNorm F' p volume) :=
          add_le_add (hE_osc J seq hseq) (mul_le_mul_right hS_bd _)
      _ ≤ ((2 * C₁ + 4 * C₂ : ℝ≥0) : ℝ≥0∞) * eLpNorm F' p volume := by
          rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_ofNat,
            ENNReal.coe_ofNat, add_mul, mul_assoc, mul_assoc]
          exact add_le_add (le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 2))
            (mul_le_mul_left (by norm_num : (2 : ℝ≥0∞) ≤ 4) _)
  · -- λ-jump bound: `lam * N_lam(G F')^{1/2} ≤ 2 * (lam/2 * N_{lam/2}(E F')^{1/2}) + 4 * S_GD F'`.
    have hpw : ∀ x, ENNReal.ofReal lam *
          ((jumpCountingFunctional Set.univ lam
            (fun k ↦ anisoGaussAvg d k F') x).toENNReal) ^ (1 / 2 : ℝ) ≤
        2 * (ENNReal.ofReal (lam / 2) *
          ((jumpCountingFunctional Set.univ (lam / 2)
            (fun k ↦ anisoDyadicAvg d k F') x).toENNReal) ^ (1 / 2 : ℝ)) +
          4 * anisoGaussDyadicSq d F' x := fun x ↦ by
      have hsplit : (fun k ↦ anisoGaussAvg d k F' x) =
          (fun k ↦ anisoDyadicAvg d k F' x) +
            fun k ↦ anisoGaussAvg d k F' x - anisoDyadicAvg d k F' x := by
        ext k; simp
      have hN := jumpCountingFunction_two_mul_add_le Set.univ (lam / 2)
        (fun k ↦ anisoDyadicAvg d k F' x)
        (fun k ↦ anisoGaussAvg d k F' x - anisoDyadicAvg d k F' x)
      rw [show 2 * (lam / 2) = lam by ring, ← hsplit] at hN
      have hsqrt_add : ∀ a b : ℝ≥0∞, (a + b) ^ (1 / 2 : ℝ) ≤ a ^ (1 / 2 : ℝ) + b ^ (1 / 2 : ℝ) :=
        fun a b ↦ by
          have hsq : a + b ≤ (a ^ (1 / 2 : ℝ) + b ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
            rw [ENNReal.rpow_two, add_sq', ← ENNReal.rpow_two, ← ENNReal.rpow_two,
              ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
            have h12 : (1 / 2 : ℝ) * 2 = 1 := by norm_num
            rw [h12, ENNReal.rpow_one, ENNReal.rpow_one]
            exact le_self_add
          calc (a + b) ^ (1 / 2 : ℝ)
              ≤ ((a ^ (1 / 2 : ℝ) + b ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
                ENNReal.rpow_le_rpow hsq (by norm_num)
            _ = a ^ (1 / 2 : ℝ) + b ^ (1 / 2 : ℝ) := by rw [← ENNReal.rpow_mul]; norm_num
      have hlam_eq : ENNReal.ofReal lam = 2 * ENNReal.ofReal (lam / 2) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
        congr 1; ring
      rw [jumpCountingFunctional_apply, jumpCountingFunctional_apply, hlam_eq]
      calc 2 * ENNReal.ofReal (lam / 2) *
              ((jumpCountingFunction Set.univ lam (fun k ↦ anisoGaussAvg d k F' x)).toENNReal) ^
                (1 / 2 : ℝ)
          ≤ 2 * ENNReal.ofReal (lam / 2) *
              ((jumpCountingFunction Set.univ (lam / 2)
                  (fun k ↦ anisoDyadicAvg d k F' x)).toENNReal +
                (jumpCountingFunction Set.univ (lam / 2)
                  (fun k ↦ anisoGaussAvg d k F' x - anisoDyadicAvg d k F' x)).toENNReal) ^
                (1 / 2 : ℝ) := by
            gcongr; rw [← ENat.toENNReal_add]; exact ENat.toENNReal_mono hN
        _ ≤ 2 * ENNReal.ofReal (lam / 2) *
              (((jumpCountingFunction Set.univ (lam / 2)
                  (fun k ↦ anisoDyadicAvg d k F' x)).toENNReal) ^ (1 / 2 : ℝ) +
                ((jumpCountingFunction Set.univ (lam / 2)
                  (fun k ↦ anisoGaussAvg d k F' x - anisoDyadicAvg d k F' x)).toENNReal) ^
                  (1 / 2 : ℝ)) :=
            mul_le_mul_right (hsqrt_add _ _) _
        _ = 2 * (ENNReal.ofReal (lam / 2) *
              ((jumpCountingFunction Set.univ (lam / 2)
                (fun k ↦ anisoDyadicAvg d k F' x)).toENNReal) ^ (1 / 2 : ℝ)) +
            2 * (ENNReal.ofReal (lam / 2) *
              ((jumpCountingFunction Set.univ (lam / 2)
                (fun k ↦ anisoGaussAvg d k F' x - anisoDyadicAvg d k F' x)).toENNReal) ^
                (1 / 2 : ℝ)) := by ring
        _ ≤ 2 * (ENNReal.ofReal (lam / 2) *
              ((jumpCountingFunction Set.univ (lam / 2)
                (fun k ↦ anisoDyadicAvg d k F' x)).toENNReal) ^ (1 / 2 : ℝ)) +
            2 * (2 * anisoGaussDyadicSq d F' x) :=
            add_le_add le_rfl (mul_le_mul_right
              (mul_jumpCountingFunction_rpow_half_le_two_mul_l2 (half_pos hlam) _) _)
        _ = 2 * (ENNReal.ofReal (lam / 2) *
              ((jumpCountingFunction Set.univ (lam / 2)
                (fun k ↦ anisoDyadicAvg d k F' x)).toENNReal) ^ (1 / 2 : ℝ)) +
            4 * anisoGaussDyadicSq d F' x := by ring
    have hGj_meas : Measurable (fun x ↦ ENNReal.ofReal lam *
        ((jumpCountingFunctional Set.univ lam
          (fun k ↦ anisoGaussAvg d k F') x).toENNReal) ^ (1 / 2 : ℝ)) := by
      have hm1 : Measurable (fun x ↦ (jumpCountingFunctional Set.univ lam
          (fun k ↦ anisoGaussAvg d k F') x).toENNReal) :=
        measurable_from_top.comp
          (measurable_jumpCountingFunctional Set.univ lam (fun k _ ↦ hG_meas k))
      exact measurable_const.mul (hm1.pow_const (1 / 2 : ℝ))
    have hEj_meas : Measurable (fun x ↦ ENNReal.ofReal (lam / 2) *
        ((jumpCountingFunctional Set.univ (lam / 2)
          (fun k ↦ anisoDyadicAvg d k F') x).toENNReal) ^ (1 / 2 : ℝ)) := by
      have hm1 : Measurable (fun x ↦ (jumpCountingFunctional Set.univ (lam / 2)
          (fun k ↦ anisoDyadicAvg d k F') x).toENNReal) :=
        measurable_from_top.comp
          (measurable_jumpCountingFunctional Set.univ (lam / 2) (fun k _ ↦ hE_meas k))
      exact measurable_const.mul (hm1.pow_const (1 / 2 : ℝ))
    have h1 := eLpNorm_mono_eNorm (p := p) (μ := volume)
      (g := fun x ↦ 2 * (ENNReal.ofReal (lam / 2) *
          ((jumpCountingFunctional Set.univ (lam / 2)
            (fun k ↦ anisoDyadicAvg d k F') x).toENNReal) ^ (1 / 2 : ℝ)) +
          4 * anisoGaussDyadicSq d F' x)
      hGj_meas.aestronglyMeasurable fun x ↦ by simpa only [eNorm_eq_self] using hpw x
    have h2Ej : Measurable (fun x ↦ (2 : ℝ≥0∞) * (ENNReal.ofReal (lam / 2) *
        ((jumpCountingFunctional Set.univ (lam / 2)
          (fun k ↦ anisoDyadicAvg d k F') x).toENNReal) ^ (1 / 2 : ℝ))) :=
      measurable_const.mul hEj_meas
    have h4S : Measurable (fun x ↦ (4 : ℝ≥0∞) * anisoGaussDyadicSq d F' x) :=
      measurable_const.mul hS_meas
    have h2 := eLpNorm_add_ennreal_le (μ := volume) hp.le hpt h2Ej h4S
    rw [eLpNorm_const_mul_ennreal hp.le hpt 2 hEj_meas,
      eLpNorm_const_mul_ennreal hp.le hpt 4 hS_meas] at h2
    calc eLpNorm (fun x ↦ ENNReal.ofReal lam *
            ((jumpCountingFunctional Set.univ lam
              (fun k ↦ anisoGaussAvg d k F') x).toENNReal) ^ (1 / 2 : ℝ)) p volume
        ≤ 2 * eLpNorm (fun x ↦ ENNReal.ofReal (lam / 2) *
            ((jumpCountingFunctional Set.univ (lam / 2)
              (fun k ↦ anisoDyadicAvg d k F') x).toENNReal) ^ (1 / 2 : ℝ)) p volume +
          4 * eLpNorm (anisoGaussDyadicSq d F') p volume := h1.trans h2
      _ ≤ 2 * ((C₁ : ℝ≥0∞) * eLpNorm F' p volume) + 4 * ((C₂ : ℝ≥0∞) * eLpNorm F' p volume) :=
          add_le_add (mul_le_mul_right (hE_jump (lam / 2) (half_pos hlam)) _)
            (mul_le_mul_right hS_bd _)
      _ = ((2 * C₁ + 4 * C₂ : ℝ≥0) : ℝ≥0∞) * eLpNorm F' p volume := by
          rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_ofNat,
            ENNReal.coe_ofNat, add_mul, mul_assoc, mul_assoc]
  · -- Maximal bound: `M(G F') ≤ M(E F') + S_GD F'`.
    have hpw : ∀ x, maximalSupFunctional Set.univ (fun k ↦ anisoGaussAvg d k F') x ≤
        maximalSupFunctional Set.univ (fun k ↦ anisoDyadicAvg d k F') x +
          anisoGaussDyadicSq d F' x := fun x ↦
      maximalSupSeminorm_add_le_l2 (fun k ↦ anisoGaussAvg d k F' x)
        (fun k ↦ anisoDyadicAvg d k F' x)
    have hGm_meas : Measurable (maximalSupFunctional Set.univ (fun k ↦ anisoGaussAvg d k F')) :=
      measurable_maximalSupFunctional Set.univ (fun k _ ↦ hG_meas k)
    have hEm_meas : Measurable (maximalSupFunctional Set.univ (fun k ↦ anisoDyadicAvg d k F')) :=
      measurable_maximalSupFunctional Set.univ (fun k _ ↦ hE_meas k)
    have h1 := eLpNorm_mono_eNorm (p := p) (μ := volume)
      (g := fun x ↦ maximalSupFunctional Set.univ (fun k ↦ anisoDyadicAvg d k F') x +
        anisoGaussDyadicSq d F' x)
      hGm_meas.aestronglyMeasurable fun x ↦ by simpa only [eNorm_eq_self] using hpw x
    have h2 := eLpNorm_add_ennreal_le (μ := volume) hp.le hpt hEm_meas hS_meas
    calc eLpNorm (maximalSupFunctional Set.univ (fun k ↦ anisoGaussAvg d k F')) p volume
        ≤ eLpNorm (maximalSupFunctional Set.univ (fun k ↦ anisoDyadicAvg d k F')) p volume +
            eLpNorm (anisoGaussDyadicSq d F') p volume := h1.trans h2
      _ ≤ (C₁ : ℝ≥0∞) * eLpNorm F' p volume + (C₂ : ℝ≥0∞) * eLpNorm F' p volume :=
          add_le_add hE_max hS_bd
      _ ≤ ((2 * C₁ + 4 * C₂ : ℝ≥0) : ℝ≥0∞) * eLpNorm F' p volume := by
          rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_ofNat,
            ENNReal.coe_ofNat, add_mul, mul_assoc, mul_assoc]
          exact add_le_add (le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 2))
            (le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 4))

end MainTheorem

end

end PaperLib.Dynamics.NilfactorGowers
