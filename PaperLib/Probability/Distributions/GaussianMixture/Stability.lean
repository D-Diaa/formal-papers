/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Probability.Distributions.GaussianMixture.Basic

import PaperLib.Probability.Moments.Cantelli

/-!
# Schur Monotonicity and Quantitative Schur Stability for Gaussian Scale Mixtures

This module proves the two-variable stability lemma for non-Dirac scale mixtures, the
Eskenazis–Nayar–Tkocz Schur monotonicity theorem for $L^p$ moments of linear combinations of i.i.d.
Gaussian scale mixtures, its quantitative Schur stability refinement for non-Gaussian mixtures
across all exponents $p \in (0, 2) \cup (2, \infty)$, and concrete non-vacuity and sharpness
witnesses.

## Main declarations

- `ProbabilityTheory.gaussianMixture_twoVar_stability`: two-variable quantitative stability bound
  for $C^2$ convex functions with monotone or antitone second derivative on $(0, \infty)$.
- `ProbabilityTheory.eskenazis_nayar_tkocz_schur_le_two`,
  `ProbabilityTheory.eskenazis_nayar_tkocz_schur_two_le`: Schur monotonicity of $L^p$ moments of
  linear combinations of i.i.d. Gaussian mixtures (`0 < p ≤ 2` and `2 ≤ p`).
- `ProbabilityTheory.exists_gaussianMixture_schur_stability_lt_two`,
  `ProbabilityTheory.exists_gaussianMixture_schur_stability_two_lt`: quantitative Schur stability
  for non-Gaussian mixtures with constants depending only on the law and $p$.
- `ProbabilityTheory.twoPointScaleMeasure`, `ProbabilityTheory.isGaussianMixture_twoPointScale`,
  `ProbabilityTheory.not_isGaussian_twoPointScale`,
  `ProbabilityTheory.not_isGaussianMixture_dirac_zero`,
  `ProbabilityTheory.gaussianReal_schur_gap_eq_zero`: non-vacuity and sharpness witnesses.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Real Topology

namespace ProbabilityTheory

/-! ### 1. Two-variable stability lemma -/

section TwoVarStability

private lemma monotoneOn_Ioi_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hderiv : ∀ x > 0, HasDerivAt f (f' x) x) (hnn : ∀ x > 0, 0 ≤ f' x) :
    MonotoneOn f (Ioi 0) :=
  monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [(hderiv x (interior_subset hx)).deriv]; exact hnn x (interior_subset hx))

private lemma monotoneOn_Icc_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hnn : ∀ x ∈ Icc a b, 0 ≤ f' x) :
    MonotoneOn f (Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [(hderiv x (interior_subset hx)).deriv]; exact hnn x (interior_subset hx))

private lemma rpow_abs_le_one_add_rpow_abs {q p : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) (t : ℝ) :
    |t| ^ q ≤ 1 + |t| ^ p := by
  by_cases h1 : |t| ≤ 1
  · calc |t| ^ q ≤ 1 ^ q := Real.rpow_le_rpow (abs_nonneg t) h1 hq
      _ = 1 := Real.one_rpow q
      _ ≤ 1 + |t| ^ p := le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg t) p)
  · have hge : 1 ≤ |t| := (not_le.mp h1).le
    calc |t| ^ q ≤ |t| ^ p := Real.rpow_le_rpow_of_exponent_le hge hqp
      _ ≤ 1 + |t| ^ p := le_add_of_nonneg_left zero_le_one

private lemma twoVar_symm_arg_pos {s σ2 y₁ y₂ u : ℝ} (hs : 0 ≤ s) (hσ : 0 < σ2)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hu1 : u ≤ 1 / 2) :
    0 < s + σ2 * ((y₁ ^ 2 + y₂ ^ 2) / 2) - σ2 * |y₁ ^ 2 - y₂ ^ 2| * u := by
  have hmin : 0 < min (y₁ ^ 2) (y₂ ^ 2) := lt_min (sq_pos_of_pos hy₁) (sq_pos_of_pos hy₂)
  have hdiff : min (y₁ ^ 2) (y₂ ^ 2) ≤ (y₁ ^ 2 + y₂ ^ 2) / 2 - |y₁ ^ 2 - y₂ ^ 2| * u := by
    have h1 := mul_le_mul_of_nonneg_left hu1 (abs_nonneg (y₁ ^ 2 - y₂ ^ 2))
    rcases le_total (y₁ ^ 2) (y₂ ^ 2) with h | h
    · rw [min_eq_left h]; rw [abs_of_nonpos (sub_nonpos.mpr h)] at h1 ⊢; linarith
    · rw [min_eq_right h]; rw [abs_of_nonneg (sub_nonneg.mpr h)] at h1 ⊢; linarith
  have h2 := mul_le_mul_of_nonneg_left hdiff hσ.le
  nlinarith [mul_pos hσ hmin]

private lemma hasDerivAt_symm_avg {φ φ' : ℝ → ℝ} {s σ2 R d u : ℝ}
    (hφ' : ∀ x > 0, HasDerivAt φ (φ' x) x)
    (hpos_plus : 0 < s + σ2 * R + σ2 * d * u) (hpos_minus : 0 < s + σ2 * R - σ2 * d * u) :
    HasDerivAt (fun t ↦ (φ (s + σ2 * R + σ2 * d * t) + φ (s + σ2 * R - σ2 * d * t)) / 2)
      (σ2 * d * (φ' (s + σ2 * R + σ2 * d * u) - φ' (s + σ2 * R - σ2 * d * u)) / 2) u := by
  have h1 : HasDerivAt (fun t ↦ s + σ2 * R + σ2 * d * t) (σ2 * d) u := by
    simpa using ((hasDerivAt_id u).const_mul (σ2 * d)).const_add (s + σ2 * R)
  have h2 : HasDerivAt (fun t ↦ s + σ2 * R - σ2 * d * t) (-(σ2 * d)) u := by
    simpa using (((hasDerivAt_id u).const_mul (σ2 * d)).const_sub (s + σ2 * R))
  have h3 := (((hφ' _ hpos_plus).comp u h1).add ((hφ' _ hpos_minus).comp u h2)).div_const 2
  exact (h3.congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by simp [Function.comp_def])).congr_deriv (by ring)

private lemma twoVar_symm_pointwise_nonneg {φ φ' φ'' : ℝ → ℝ}
    (hφ' : ∀ x > 0, HasDerivAt φ (φ' x) x) (hφ'' : ∀ x > 0, HasDerivAt φ' (φ'' x) x)
    (hφ''_nn : ∀ x > 0, 0 ≤ φ'' x)
    {s σ2 y₁ y₂ α β : ℝ} (hs : 0 ≤ s) (hσ : 0 < σ2) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1 / 2) :
    let R := (y₁ ^ 2 + y₂ ^ 2) / 2
    let d := |y₁ ^ 2 - y₂ ^ 2|
    (φ (s + σ2 * R + σ2 * d * α) + φ (s + σ2 * R - σ2 * d * α)) / 2 ≤
      (φ (s + σ2 * R + σ2 * d * β) + φ (s + σ2 * R - σ2 * d * β)) / 2 := by
  intro R d
  have hφ'_mono := monotoneOn_Ioi_of_hasDerivAt_nonneg hφ'' hφ''_nn
  have hmono : MonotoneOn
      (fun t ↦ (φ (s + σ2 * R + σ2 * d * t) + φ (s + σ2 * R - σ2 * d * t)) / 2) (Icc α β) := by
    refine monotoneOn_Icc_of_hasDerivAt_nonneg
      (f' := fun u ↦ σ2 * d * (φ' (s + σ2 * R + σ2 * d * u) - φ' (s + σ2 * R - σ2 * d * u)) / 2)
      (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · have hminus : 0 < s + σ2 * R - σ2 * d * u :=
        twoVar_symm_arg_pos hs hσ hy₁ hy₂ (hu.2.trans hβ)
      have hdu : 0 ≤ σ2 * d * u := mul_nonneg (mul_nonneg hσ.le (abs_nonneg _)) (hα0.trans hu.1)
      exact hasDerivAt_symm_avg hφ' (by linarith) hminus
    · have hminus : 0 < s + σ2 * R - σ2 * d * u :=
        twoVar_symm_arg_pos hs hσ hy₁ hy₂ (hu.2.trans hβ)
      have hdu : 0 ≤ σ2 * d * u := mul_nonneg (mul_nonneg hσ.le (abs_nonneg _)) (hα0.trans hu.1)
      have hle := hφ'_mono hminus (show 0 < s + σ2 * R + σ2 * d * u by linarith) (by linarith)
      nlinarith [mul_nonneg hσ.le (abs_nonneg (y₁ ^ 2 - y₂ ^ 2))]
  exact hmono ⟨le_rfl, hαβ⟩ ⟨hαβ, le_rfl⟩ hαβ

private lemma twoVar_symm_pointwise_ge {φ φ' φ'' : ℝ → ℝ}
    (hφ' : ∀ x > 0, HasDerivAt φ (φ' x) x) (hφ'' : ∀ x > 0, HasDerivAt φ' (φ'' x) x)
    (hφ''_nn : ∀ x > 0, 0 ≤ φ'' x)
    (hφ''_mono : AntitoneOn φ'' (Ioi 0) ∨ MonotoneOn φ'' (Ioi 0))
    {s σ2 y₁ y₂ α β : ℝ} (hs : 0 ≤ s) (hσ : 0 < σ2) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1 / 2) :
    let R := (y₁ ^ 2 + y₂ ^ 2) / 2
    let d := |y₁ ^ 2 - y₂ ^ 2|
    σ2 ^ 2 * d ^ 2 * φ'' (s + σ2 * R) * (β ^ 2 - α ^ 2) / 4 ≤
      (φ (s + σ2 * R + σ2 * d * β) + φ (s + σ2 * R - σ2 * d * β)) / 2 -
        (φ (s + σ2 * R + σ2 * d * α) + φ (s + σ2 * R - σ2 * d * α)) / 2 := by
  intro R d
  have hφ'_mono := monotoneOn_Ioi_of_hasDerivAt_nonneg hφ'' hφ''_nn
  have hR_pos : 0 < s + σ2 * R := by
    have : 0 < R := by positivity
    nlinarith
  have hd_nn : 0 ≤ σ2 * d := mul_nonneg hσ.le (abs_nonneg _)
  have hdiff_deriv : ∀ u ∈ Icc α β,
      σ2 * d * φ'' (s + σ2 * R) * u ≤
        φ' (s + σ2 * R + σ2 * d * u) - φ' (s + σ2 * R - σ2 * d * u) := by
    intro u hu
    have hu0 : 0 ≤ u := hα0.trans hu.1
    have hdu : 0 ≤ σ2 * d * u := mul_nonneg hd_nn hu0
    rcases hφ''_mono with hanti | hmono
    · have hK : MonotoneOn
          (fun t ↦ -φ' (s + σ2 * R - σ2 * d * t) - σ2 * d * φ'' (s + σ2 * R) * t) (Icc 0 u) := by
        refine monotoneOn_Icc_of_hasDerivAt_nonneg
          (f' := fun t ↦ σ2 * d * (φ'' (s + σ2 * R - σ2 * d * t) - φ'' (s + σ2 * R)))
          (fun t ht ↦ ?_) (fun t ht ↦ ?_)
        · have hpos := twoVar_symm_arg_pos hs hσ hy₁ hy₂ (ht.2.trans (hu.2.trans hβ))
          have hlin : HasDerivAt (fun t ↦ s + σ2 * R - σ2 * d * t) (-(σ2 * d)) t := by
            simpa using (((hasDerivAt_id t).const_mul (σ2 * d)).const_sub (s + σ2 * R))
          exact ((((hφ'' _ hpos).comp t hlin).neg.sub
            ((hasDerivAt_id t).const_mul (σ2 * d * φ'' (s + σ2 * R)))).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ by simp [Function.comp_def])).congr_deriv (by ring)
        · have hpos : 0 < s + σ2 * R - σ2 * d * t :=
            twoVar_symm_arg_pos hs hσ hy₁ hy₂ (ht.2.trans (hu.2.trans hβ))
          have hge := hanti hpos hR_pos (by nlinarith [ht.1])
          nlinarith
      have hK0u := hK ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
      have htop := hφ'_mono hR_pos (show 0 < s + σ2 * R + σ2 * d * u by linarith) (by linarith)
      dsimp only at hK0u; simp only [mul_zero, sub_zero] at hK0u; linarith
    · have hK : MonotoneOn
          (fun t ↦ φ' (s + σ2 * R + σ2 * d * t) - σ2 * d * φ'' (s + σ2 * R) * t) (Icc 0 u) := by
        refine monotoneOn_Icc_of_hasDerivAt_nonneg
          (f' := fun t ↦ σ2 * d * (φ'' (s + σ2 * R + σ2 * d * t) - φ'' (s + σ2 * R)))
          (fun t ht ↦ ?_) (fun t ht ↦ ?_)
        · have hpos : 0 < s + σ2 * R + σ2 * d * t := by nlinarith [ht.1]
          have hlin : HasDerivAt (fun t ↦ s + σ2 * R + σ2 * d * t) (σ2 * d) t := by
            simpa using ((hasDerivAt_id t).const_mul (σ2 * d)).const_add (s + σ2 * R)
          exact ((((hφ'' _ hpos).comp t hlin).sub
            ((hasDerivAt_id t).const_mul (σ2 * d * φ'' (s + σ2 * R)))).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ by simp [Function.comp_def])).congr_deriv (by ring)
        · have hge := hmono hR_pos (show 0 < s + σ2 * R + σ2 * d * t by nlinarith [ht.1])
            (by nlinarith [ht.1])
          nlinarith
      have hK0u := hK ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
      have hminus : 0 < s + σ2 * R - σ2 * d * u :=
        twoVar_symm_arg_pos hs hσ hy₁ hy₂ (hu.2.trans hβ)
      have hbot := hφ'_mono hminus hR_pos (by linarith)
      dsimp only at hK0u; simp only [mul_zero, add_zero, sub_zero] at hK0u; linarith
  have hH : MonotoneOn
      (fun t ↦ (φ (s + σ2 * R + σ2 * d * t) + φ (s + σ2 * R - σ2 * d * t)) / 2 -
        σ2 ^ 2 * d ^ 2 * φ'' (s + σ2 * R) * t ^ 2 / 4) (Icc α β) := by
    refine monotoneOn_Icc_of_hasDerivAt_nonneg
      (f' := fun u ↦ σ2 * d * (φ' (s + σ2 * R + σ2 * d * u) - φ' (s + σ2 * R - σ2 * d * u)) / 2 -
        σ2 ^ 2 * d ^ 2 * φ'' (s + σ2 * R) * u / 2)
      (fun u hu ↦ ?_) (fun u hu ↦ by have := hdiff_deriv u hu; nlinarith)
    have hminus := twoVar_symm_arg_pos hs hσ hy₁ hy₂ (hu.2.trans hβ)
    exact (hasDerivAt_symm_avg hφ' (by nlinarith [hα0.trans hu.1]) hminus).sub
      ((((hasDerivAt_pow 2 u).const_mul (σ2 ^ 2 * d ^ 2 * φ'' (s + σ2 * R))).div_const
        4).congr_deriv (by ring))
  have hHαβ := hH ⟨le_rfl, hαβ⟩ ⟨hαβ, le_rfl⟩ hαβ
  dsimp only at hHαβ; linarith

private lemma symm_avg_eq_weights (φ : ℝ → ℝ) {s u₁ u₂ σ2 y₁ y₂ : ℝ}
    (hsum : u₁ + u₂ = σ2) (hσ : 0 < σ2) :
    let R := (y₁ ^ 2 + y₂ ^ 2) / 2
    let d := |y₁ ^ 2 - y₂ ^ 2|
    let β := (u₁ - u₂) / (2 * σ2)
    (φ (s + σ2 * R + σ2 * d * β) + φ (s + σ2 * R - σ2 * d * β)) / 2 =
      (φ (u₁ * y₁ ^ 2 + u₂ * y₂ ^ 2 + s) + φ (u₂ * y₁ ^ 2 + u₁ * y₂ ^ 2 + s)) / 2 := by
  intro R d β
  have hplus : s + σ2 * R + σ2 * (y₁ ^ 2 - y₂ ^ 2) * β = u₁ * y₁ ^ 2 + u₂ * y₂ ^ 2 + s := by
    simp only [R, β]; field_simp [hσ.ne']; nlinarith
  have hminus : s + σ2 * R - σ2 * (y₁ ^ 2 - y₂ ^ 2) * β = u₂ * y₁ ^ 2 + u₁ * y₂ ^ 2 + s := by
    simp only [R, β]; field_simp [hσ.ne']; nlinarith
  rcases le_total (y₂ ^ 2) (y₁ ^ 2) with h | h
  · simp only [d, abs_of_nonneg (sub_nonneg.mpr h), hplus, hminus]
  · simp only [d, abs_of_nonpos (sub_nonpos.mpr h), mul_neg, neg_mul, sub_neg_eq_add,
      ← sub_eq_add_neg, hplus, hminus, add_comm]

private lemma exists_pos_measure_diff_sq_ge_and_avg_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hpos : ν (Iic 0) = 0) (hnd : ¬ ∃ c : ℝ, ν = Measure.dirac c) :
    ∃ (δ η : ℝ), 0 < δ ∧ 0 < η ∧
      0 < (ν.prod ν).real
        {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ δ ≤ |p.1 ^ 2 - p.2 ^ 2| ∧
          (p.1 ^ 2 + p.2 ^ 2) / 2 ≤ η} := by
  have hne_diag : (ν.prod ν) {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ≠ p.2} ≠ 0 := by
    intro h0
    have hdiag0 : (ν.prod ν) {p : ℝ × ℝ | p.1 ≠ p.2} = 0 := by
      have hsub : {p : ℝ × ℝ | p.1 ≠ p.2} ⊆
          {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ≠ p.2} ∪
            (Iic 0 ×ˢ univ) ∪ (univ ×ˢ Iic 0) := fun p hp ↦ by
        by_cases h1 : 0 < p.1
        · by_cases h2 : 0 < p.2
          · exact Or.inl (Or.inl ⟨h1, h2, hp⟩)
          · exact Or.inr ⟨trivial, not_lt.mp h2⟩
        · exact Or.inl (Or.inr ⟨not_lt.mp h1, trivial⟩)
      refine measure_mono_null hsub ?_
      rw [measure_union_null_iff, measure_union_null_iff]
      exact ⟨⟨h0, by rw [Measure.prod_prod, hpos, zero_mul]⟩,
        by rw [Measure.prod_prod, hpos, mul_zero]⟩
    have hae_eq : ∀ᵐ p : ℝ × ℝ ∂(ν.prod ν), p.1 = p.2 := by
      rw [ae_iff]; simpa using hdiag0
    have hae_cur : ∀ᵐ x : ℝ ∂ν, ∀ᵐ y : ℝ ∂ν, x = y := Measure.ae_ae_of_ae_prod hae_eq
    obtain ⟨c, hc⟩ := Filter.Eventually.exists hae_cur
    apply hnd
    refine ⟨c, ?_⟩
    ext s hs
    have hcompl : ν ({c}ᶜ) = 0 := by
      rw [show ({c}ᶜ : Set ℝ) = {y : ℝ | ¬ c = y} by ext y; simp [eq_comm]]
      exact ae_iff.mp hc
    have hs_eq : ν s = ν (s ∩ {c}) := by
      have hdiff_null : ν (s \ {c}) = 0 := measure_mono_null (fun _ hx ↦ hx.2) hcompl
      calc ν s = ν ((s ∩ {c}) ∪ (s \ {c})) := by rw [inter_union_sdiff]
        _ = ν (s ∩ {c}) :=
          le_antisymm ((measure_union_le _ _).trans (by rw [hdiff_null, add_zero]))
            (measure_mono subset_union_left)
    rw [hs_eq, Measure.dirac_apply' c hs]
    by_cases hcs : c ∈ s
    · rw [inter_eq_right.mpr (singleton_subset_iff.mpr hcs), indicator_of_mem hcs, Pi.one_apply]
      have := measure_add_measure_compl (μ := ν) (measurableSet_singleton c)
      rw [hcompl, add_zero, measure_univ] at this; exact this
    · rw [inter_singleton_eq_empty.mpr hcs, measure_empty, indicator_of_notMem hcs]
  have hcov : {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ≠ p.2} ⊆
      ⋃ n : ℕ, {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ 1 / ((n : ℝ) + 1) ≤ |p.1 ^ 2 - p.2 ^ 2| ∧
        (p.1 ^ 2 + p.2 ^ 2) / 2 ≤ (n : ℝ) + 1} := by
    intro p ⟨hp1, hp2, hne⟩
    have hdiff_pos : 0 < |p.1 ^ 2 - p.2 ^ 2| := by
      rw [abs_pos, sub_ne_zero]
      intro hsq
      exact hne ((sq_eq_sq₀ hp1.le hp2.le).mp hsq)
    obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt hdiff_pos
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt ((p.1 ^ 2 + p.2 ^ 2) / 2)
    refine mem_iUnion.mpr ⟨max n₁ n₂, hp1, hp2, ?_, ?_⟩
    · calc 1 / ((max n₁ n₂ : ℕ) + 1 : ℝ) ≤ 1 / ((n₁ : ℝ) + 1) := by
            gcongr; exact Nat.le_max_left n₁ n₂
        _ ≤ |p.1 ^ 2 - p.2 ^ 2| := hn₁.le
    · have h2 : (n₂ : ℝ) ≤ (max n₁ n₂ : ℕ) := by exact_mod_cast Nat.le_max_right n₁ n₂
      linarith
  have hnot_all : ¬ ∀ n : ℕ, (ν.prod ν)
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ 1 / ((n : ℝ) + 1) ≤ |p.1 ^ 2 - p.2 ^ 2| ∧
        (p.1 ^ 2 + p.2 ^ 2) / 2 ≤ (n : ℝ) + 1} = 0 := fun hall ↦
    hne_diag (measure_mono_null hcov (measure_iUnion_null hall))
  push Not at hnot_all
  obtain ⟨n, hn⟩ := hnot_all
  refine ⟨1 / ((n : ℝ) + 1), (n : ℝ) + 1, by positivity, by positivity, ?_⟩
  rw [Measure.real, ENNReal.toReal_pos_iff]
  exact ⟨pos_iff_ne_zero.mpr hn, measure_lt_top _ _⟩

private lemma twoVar_symm_diff_props {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hpos : ν (Iic 0) = 0)
    {φ φ' φ'' : ℝ → ℝ} (hφ' : ∀ x > 0, HasDerivAt φ (φ' x) x)
    (hφ'' : ∀ x > 0, HasDerivAt φ' (φ'' x) x) (hφ''_nn : ∀ x > 0, 0 ≤ φ'' x)
    {s u₁ u₂ v₁ v₂ σ2 : ℝ} (hs : 0 ≤ s) (hσ : 0 < σ2)
    (hu : u₁ + u₂ = σ2) (hv : v₁ + v₂ = σ2) (hu₂ : 0 ≤ u₂) (huv₂ : u₂ ≤ v₂) (hv₁₂ : v₂ ≤ v₁)
    (hint_u : Integrable (fun p : ℝ × ℝ ↦ φ (u₁ * p.1 ^ 2 + u₂ * p.2 ^ 2 + s)) (ν.prod ν))
    (hint_v : Integrable (fun p : ℝ × ℝ ↦ φ (v₁ * p.1 ^ 2 + v₂ * p.2 ^ 2 + s)) (ν.prod ν)) :
    let fΔ : ℝ × ℝ → ℝ := fun p ↦
      (φ (u₁ * p.1 ^ 2 + u₂ * p.2 ^ 2 + s) + φ (u₂ * p.1 ^ 2 + u₁ * p.2 ^ 2 + s)) / 2 -
      (φ (v₁ * p.1 ^ 2 + v₂ * p.2 ^ 2 + s) + φ (v₂ * p.1 ^ 2 + v₁ * p.2 ^ 2 + s)) / 2
    Integrable fΔ (ν.prod ν) ∧
    ∫ p, fΔ p ∂(ν.prod ν) =
      (∫ p : ℝ × ℝ, φ (u₁ * p.1 ^ 2 + u₂ * p.2 ^ 2 + s) ∂(ν.prod ν)) -
        (∫ p : ℝ × ℝ, φ (v₁ * p.1 ^ 2 + v₂ * p.2 ^ 2 + s) ∂(ν.prod ν)) ∧
    ∀ᵐ p : ℝ × ℝ ∂(ν.prod ν), 0 ≤ fΔ p := by
  intro fΔ
  have hswap := Measure.measurePreserving_swap (μ := ν) (ν := ν)
  have hint_u' : Integrable (fun p : ℝ × ℝ ↦ φ (u₂ * p.1 ^ 2 + u₁ * p.2 ^ 2 + s)) (ν.prod ν) := by
    have h := (hswap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr hint_u
    simpa [Function.comp_def, add_comm, add_left_comm, add_assoc] using h
  have hint_v' : Integrable (fun p : ℝ × ℝ ↦ φ (v₂ * p.1 ^ 2 + v₁ * p.2 ^ 2 + s)) (ν.prod ν) := by
    have h := (hswap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr hint_v
    simpa [Function.comp_def, add_comm, add_left_comm, add_assoc] using h
  have hswap_u : ∫ p : ℝ × ℝ, φ (u₂ * p.1 ^ 2 + u₁ * p.2 ^ 2 + s) ∂(ν.prod ν) =
      ∫ p : ℝ × ℝ, φ (u₁ * p.1 ^ 2 + u₂ * p.2 ^ 2 + s) ∂(ν.prod ν) := by
    have := hswap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding
      (fun p : ℝ × ℝ ↦ φ (u₁ * p.1 ^ 2 + u₂ * p.2 ^ 2 + s))
    simpa [Function.comp_def, add_comm, add_left_comm, add_assoc] using this
  have hswap_v : ∫ p : ℝ × ℝ, φ (v₂ * p.1 ^ 2 + v₁ * p.2 ^ 2 + s) ∂(ν.prod ν) =
      ∫ p : ℝ × ℝ, φ (v₁ * p.1 ^ 2 + v₂ * p.2 ^ 2 + s) ∂(ν.prod ν) := by
    have := hswap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding
      (fun p : ℝ × ℝ ↦ φ (v₁ * p.1 ^ 2 + v₂ * p.2 ^ 2 + s))
    simpa [Function.comp_def, add_comm, add_left_comm, add_assoc] using this
  let fU : ℝ × ℝ → ℝ := fun p ↦
    (φ (u₁ * p.1 ^ 2 + u₂ * p.2 ^ 2 + s) + φ (u₂ * p.1 ^ 2 + u₁ * p.2 ^ 2 + s)) / 2
  let fV : ℝ × ℝ → ℝ := fun p ↦
    (φ (v₁ * p.1 ^ 2 + v₂ * p.2 ^ 2 + s) + φ (v₂ * p.1 ^ 2 + v₁ * p.2 ^ 2 + s)) / 2
  have hfU_int : Integrable fU (ν.prod ν) := (hint_u.add hint_u').div_const 2
  have hfV_int : Integrable fV (ν.prod ν) := (hint_v.add hint_v').div_const 2
  refine ⟨hfU_int.sub hfV_int, ?_, ?_⟩
  · change ∫ p, (fU p - fV p) ∂(ν.prod ν) = _
    rw [integral_sub hfU_int hfV_int]
    simp only [fU, fV, integral_div, integral_add hint_u hint_u', integral_add hint_v hint_v',
      hswap_u, hswap_v]; ring
  · set β : ℝ := (u₁ - u₂) / (2 * σ2)
    set α : ℝ := (v₁ - v₂) / (2 * σ2)
    have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hv₁₂) (by positivity)
    have hαβ : α ≤ β := div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hβ : β ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
    have hae_pos : ∀ᵐ p : ℝ × ℝ ∂(ν.prod ν), 0 < p.1 ∧ 0 < p.2 := by
      have h1 : ∀ᵐ x : ℝ ∂ν, 0 < x := by rw [ae_iff]; convert hpos using 2; ext x; simp
      exact (Measure.ae_prod_iff_ae_ae ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_const measurable_snd))).mpr
        (h1.mono fun x hx ↦ h1.mono fun y hy ↦ ⟨hx, hy⟩)
    exact hae_pos.mono fun p ⟨hp1, hp2⟩ ↦ by
      dsimp only [fΔ]
      rw [← symm_avg_eq_weights φ hu hσ, ← symm_avg_eq_weights φ hv hσ]
      exact sub_nonneg.mpr (twoVar_symm_pointwise_nonneg hφ' hφ'' hφ''_nn hs hσ hp1 hp2 hα0 hαβ hβ)

private lemma twoVar_stability_weights_aux {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hpos : ν (Iic 0) = 0)
    {φ φ' φ'' : ℝ → ℝ} (hφ' : ∀ x > 0, HasDerivAt φ (φ' x) x)
    (hφ'' : ∀ x > 0, HasDerivAt φ' (φ'' x) x) (hφ''_nn : ∀ x > 0, 0 ≤ φ'' x)
    (hφ''_mono : AntitoneOn φ'' (Ioi 0) ∨ MonotoneOn φ'' (Ioi 0))
    {δ η₀ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hA_bound : ∀ {s σ2 y₁ y₂ : ℝ}, 0 ≤ s → 0 < σ2 → 0 < y₁ → 0 < y₂ →
      δ ≤ |y₁ ^ 2 - y₂ ^ 2| → (y₁ ^ 2 + y₂ ^ 2) / 2 ≤ η₀ →
      φ'' (s + η * σ2) ≤ φ'' (s + σ2 * ((y₁ ^ 2 + y₂ ^ 2) / 2)))
    {s u₁ u₂ v₁ v₂ σ2 : ℝ} (hs : 0 ≤ s) (hσ : 0 < σ2)
    (hu : u₁ + u₂ = σ2) (hv : v₁ + v₂ = σ2) (hu₂ : 0 ≤ u₂) (huv₂ : u₂ ≤ v₂) (hv₁₂ : v₂ ≤ v₁)
    (hint_u : Integrable (fun p : ℝ × ℝ ↦ φ (u₁ * p.1 ^ 2 + u₂ * p.2 ^ 2 + s)) (ν.prod ν))
    (hint_v : Integrable (fun p : ℝ × ℝ ↦ φ (v₁ * p.1 ^ 2 + v₂ * p.2 ^ 2 + s)) (ν.prod ν)) :
    (ν.prod ν).real
        {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ δ ≤ |p.1 ^ 2 - p.2 ^ 2| ∧ (p.1 ^ 2 + p.2 ^ 2) / 2 ≤ η₀} *
        (δ ^ 2 / 8) * φ'' (s + η * σ2) * (u₁ ^ 2 + u₂ ^ 2 - v₁ ^ 2 - v₂ ^ 2) ≤
      (∫ p : ℝ × ℝ, φ (u₁ * p.1 ^ 2 + u₂ * p.2 ^ 2 + s) ∂(ν.prod ν)) -
        (∫ p : ℝ × ℝ, φ (v₁ * p.1 ^ 2 + v₂ * p.2 ^ 2 + s) ∂(ν.prod ν)) := by
  set A : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ δ ≤ |p.1 ^ 2 - p.2 ^ 2| ∧ (p.1 ^ 2 + p.2 ^ 2) / 2 ≤ η₀}
  have hA_meas : MeasurableSet A := by
    have h3 : Measurable (fun p : ℝ × ℝ ↦ |p.1 ^ 2 - p.2 ^ 2|) := by fun_prop
    have h4 : Measurable (fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2) / 2) := by fun_prop
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        ((measurableSet_le measurable_const h3).inter (measurableSet_le h4 measurable_const)))
  obtain ⟨hΔ_int, hΔ_eq, hΔ_nn⟩ :=
    twoVar_symm_diff_props hpos hφ' hφ'' hφ''_nn hs hσ hu hv hu₂ huv₂ hv₁₂ hint_u hint_v
  set β : ℝ := (u₁ - u₂) / (2 * σ2)
  set α : ℝ := (v₁ - v₂) / (2 * σ2)
  have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hv₁₂) (by positivity)
  have hαβ : α ≤ β := div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hβ : β ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
  have hquad : σ2 ^ 2 * (β ^ 2 - α ^ 2) / 4 = (u₁ ^ 2 + u₂ ^ 2 - v₁ ^ 2 - v₂ ^ 2) / 8 := by
    simp only [β, α]; field_simp [hσ.ne']; nlinarith
  have hquad_nn : 0 ≤ σ2 ^ 2 * (β ^ 2 - α ^ 2) / 4 :=
    div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (by nlinarith))) (by norm_num)
  have hΔ_on_A : ∀ p ∈ A,
      δ ^ 2 / 8 * φ'' (s + η * σ2) * (u₁ ^ 2 + u₂ ^ 2 - v₁ ^ 2 - v₂ ^ 2) ≤
        (φ (u₁ * p.1 ^ 2 + u₂ * p.2 ^ 2 + s) + φ (u₂ * p.1 ^ 2 + u₁ * p.2 ^ 2 + s)) / 2 -
        (φ (v₁ * p.1 ^ 2 + v₂ * p.2 ^ 2 + s) + φ (v₂ * p.1 ^ 2 + v₁ * p.2 ^ 2 + s)) / 2 := by
    intro p ⟨hp1, hp2, hdp, hRp⟩
    rw [← symm_avg_eq_weights φ hu hσ, ← symm_avg_eq_weights φ hv hσ]
    have hpt := twoVar_symm_pointwise_ge hφ' hφ'' hφ''_nn hφ''_mono hs hσ hp1 hp2 hα0 hαβ hβ
    dsimp only at hpt
    have h1 : δ ^ 2 * φ'' (s + η * σ2) ≤
        |p.1 ^ 2 - p.2 ^ 2| ^ 2 * φ'' (s + σ2 * ((p.1 ^ 2 + p.2 ^ 2) / 2)) :=
      mul_le_mul (pow_le_pow_left₀ hδ.le hdp 2) (hA_bound hs hσ hp1 hp2 hdp hRp)
        (hφ''_nn _ (by positivity)) (sq_nonneg _)
    calc δ ^ 2 / 8 * φ'' (s + η * σ2) * (u₁ ^ 2 + u₂ ^ 2 - v₁ ^ 2 - v₂ ^ 2)
        = (δ ^ 2 * φ'' (s + η * σ2)) * (σ2 ^ 2 * (β ^ 2 - α ^ 2) / 4) := by rw [hquad]; ring
      _ ≤ (|p.1 ^ 2 - p.2 ^ 2| ^ 2 * φ'' (s + σ2 * ((p.1 ^ 2 + p.2 ^ 2) / 2))) *
            (σ2 ^ 2 * (β ^ 2 - α ^ 2) / 4) := mul_le_mul_of_nonneg_right h1 hquad_nn
      _ = σ2 ^ 2 * |p.1 ^ 2 - p.2 ^ 2| ^ 2 * φ'' (s + σ2 * ((p.1 ^ 2 + p.2 ^ 2) / 2)) *
            (β ^ 2 - α ^ 2) / 4 := by ring
      _ ≤ _ := hpt
  rw [← hΔ_eq]
  have h1 := setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
    hΔ_int.integrableOn hA_meas hΔ_on_A
  have h2 := setIntegral_le_integral (s := A) hΔ_int hΔ_nn
  rw [setIntegral_const, smul_eq_mul] at h1
  have h3 : (ν.prod ν).real A * (δ ^ 2 / 8) * φ'' (s + η * σ2) *
      (u₁ ^ 2 + u₂ ^ 2 - v₁ ^ 2 - v₂ ^ 2) =
      (ν.prod ν).real A * (δ ^ 2 / 8 * φ'' (s + η * σ2) *
      (u₁ ^ 2 + u₂ ^ 2 - v₁ ^ 2 - v₂ ^ 2)) := by ring
  linarith

private lemma twoVar_stability_weights {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hpos : ν (Iic 0) = 0) (hnd : ¬ ∃ c : ℝ, ν = Measure.dirac c)
    {φ φ' φ'' : ℝ → ℝ} (hφ' : ∀ x > 0, HasDerivAt φ (φ' x) x)
    (hφ'' : ∀ x > 0, HasDerivAt φ' (φ'' x) x) (hφ''_nn : ∀ x > 0, 0 ≤ φ'' x)
    (hφ''_mono : AntitoneOn φ'' (Ioi 0) ∨ MonotoneOn φ'' (Ioi 0)) :
    ∃ (c η : ℝ), 0 < c ∧ 0 < η ∧
      ∀ {s u₁ u₂ v₁ v₂ σ2 : ℝ}, 0 ≤ s → 0 < σ2 →
        u₁ + u₂ = σ2 → v₁ + v₂ = σ2 → 0 ≤ u₂ → u₂ ≤ v₂ → v₂ ≤ v₁ →
        Integrable (fun p : ℝ × ℝ ↦ φ (u₁ * p.1 ^ 2 + u₂ * p.2 ^ 2 + s)) (ν.prod ν) →
        Integrable (fun p : ℝ × ℝ ↦ φ (v₁ * p.1 ^ 2 + v₂ * p.2 ^ 2 + s)) (ν.prod ν) →
        c * φ'' (s + η * σ2) * (u₁ ^ 2 + u₂ ^ 2 - v₁ ^ 2 - v₂ ^ 2) ≤
          (∫ p : ℝ × ℝ, φ (u₁ * p.1 ^ 2 + u₂ * p.2 ^ 2 + s) ∂(ν.prod ν)) -
            (∫ p : ℝ × ℝ, φ (v₁ * p.1 ^ 2 + v₂ * p.2 ^ 2 + s) ∂(ν.prod ν)) := by
  obtain ⟨δ, η₀, hδ, hη₀, hApos⟩ := exists_pos_measure_diff_sq_ge_and_avg_le hpos hnd
  rcases hφ''_mono with hanti | hmono
  · refine ⟨(ν.prod ν).real
        {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ δ ≤ |p.1 ^ 2 - p.2 ^ 2| ∧ (p.1 ^ 2 + p.2 ^ 2) / 2 ≤ η₀} *
        (δ ^ 2 / 8), η₀, by positivity, hη₀, fun hs hσ hu hv hu₂ huv₂ hv₁₂ hint_u hint_v ↦ ?_⟩
    exact twoVar_stability_weights_aux hpos hφ' hφ'' hφ''_nn (Or.inl hanti) hδ hη₀
      (fun {s' σ2' y₁ y₂} hs' hσ' hy₁ hy₂ _ hR ↦
        hanti (show 0 < s' + σ2' * ((y₁ ^ 2 + y₂ ^ 2) / 2) by positivity)
          (show 0 < s' + η₀ * σ2' by positivity) (by nlinarith))
      hs hσ hu hv hu₂ huv₂ hv₁₂ hint_u hint_v
  · refine ⟨(ν.prod ν).real
        {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ δ ≤ |p.1 ^ 2 - p.2 ^ 2| ∧ (p.1 ^ 2 + p.2 ^ 2) / 2 ≤ η₀} *
        (δ ^ 2 / 8), δ / 2, by positivity, by positivity,
        fun hs hσ hu hv hu₂ huv₂ hv₁₂ hint_u hint_v ↦ ?_⟩
    exact twoVar_stability_weights_aux hpos hφ' hφ'' hφ''_nn (Or.inr hmono) hδ (by positivity)
      (fun {s' σ2' y₁ y₂} hs' hσ' hy₁ hy₂ hd _ ↦ by
        have hR_ge : δ / 2 ≤ (y₁ ^ 2 + y₂ ^ 2) / 2 := by
          have : |y₁ ^ 2 - y₂ ^ 2| ≤ y₁ ^ 2 + y₂ ^ 2 := by
            rcases le_total (y₂ ^ 2) (y₁ ^ 2) with h | h
            · rw [abs_of_nonneg (sub_nonneg.mpr h)]; nlinarith
            · rw [abs_of_nonpos (sub_nonpos.mpr h)]; nlinarith
          linarith
        exact hmono (show 0 < s' + δ / 2 * σ2' by positivity)
          (show 0 < s' + σ2' * ((y₁ ^ 2 + y₂ ^ 2) / 2) by positivity) (by nlinarith))
      hs hσ hu hv hu₂ huv₂ hv₁₂ hint_u hint_v

/-- **Two-variable stability lemma for Gaussian scale mixtures** (`lem:gmix-two-var-stability`):
for a non-Dirac mixing law `ν` supported on `(0, ∞)` and a $C^2$ convex function `φ` on `(0, ∞)`
whose second derivative `φ'' ≥ 0` is either antitone or monotone on `(0, ∞)`, there exist constants
`c > 0` and `η > 0` (independent of `s, a₁, a₂, b₁, b₂`) such that for all `s ≥ 0` and
`a₁, a₂, b₁, b₂` with `a₁^2 + a₂^2 = b₁^2 + b₂^2 = σ^2 > 0` and `a₂^2 ≤ b₂^2 ≤ b₁^2`
(hence `b₁^2 ≤ a₁^2`),
`c * φ'' (s + η * σ^2) * (a₁^4 + a₂^4 - b₁^4 - b₂^4) ≤ E[φ(a₁^2 Y₁^2 + a₂^2 Y₂^2 + s)] -
E[φ(b₁^2 Y₁^2 + b₂^2 Y₂^2 + s)]`. -/
theorem gaussianMixture_twoVar_stability {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hpos : ν (Iic 0) = 0) (hnd : ¬ ∃ c : ℝ, ν = Measure.dirac c)
    {φ φ' φ'' : ℝ → ℝ} (hφ' : ∀ x > 0, HasDerivAt φ (φ' x) x)
    (hφ'' : ∀ x > 0, HasDerivAt φ' (φ'' x) x) (hφ''_nn : ∀ x > 0, 0 ≤ φ'' x)
    (hφ''_mono : AntitoneOn φ'' (Ioi 0) ∨ MonotoneOn φ'' (Ioi 0)) :
    ∃ (c η : ℝ), 0 < c ∧ 0 < η ∧
      ∀ {s a₁ a₂ b₁ b₂ σ2 : ℝ}, 0 ≤ s → 0 < σ2 →
        a₁ ^ 2 + a₂ ^ 2 = σ2 → b₁ ^ 2 + b₂ ^ 2 = σ2 →
        a₂ ^ 2 ≤ b₂ ^ 2 → b₂ ^ 2 ≤ b₁ ^ 2 →
        Integrable (fun p : ℝ × ℝ ↦ φ (a₁ ^ 2 * p.1 ^ 2 + a₂ ^ 2 * p.2 ^ 2 + s)) (ν.prod ν) →
        Integrable (fun p : ℝ × ℝ ↦ φ (b₁ ^ 2 * p.1 ^ 2 + b₂ ^ 2 * p.2 ^ 2 + s)) (ν.prod ν) →
        c * φ'' (s + η * σ2) * (a₁ ^ 4 + a₂ ^ 4 - b₁ ^ 4 - b₂ ^ 4) ≤
          (∫ p : ℝ × ℝ, φ (a₁ ^ 2 * p.1 ^ 2 + a₂ ^ 2 * p.2 ^ 2 + s) ∂(ν.prod ν)) -
            (∫ p : ℝ × ℝ, φ (b₁ ^ 2 * p.1 ^ 2 + b₂ ^ 2 * p.2 ^ 2 + s) ∂(ν.prod ν)) := by
  obtain ⟨c, η, hc, hη, h⟩ := twoVar_stability_weights hpos hnd hφ' hφ'' hφ''_nn hφ''_mono
  refine ⟨c, η, hc, hη, fun {s a₁ a₂ b₁ b₂ σ2} hs hσ ha hb hab₂ hb₁₂ hint_a hint_b ↦ ?_⟩
  have := h hs hσ ha hb (sq_nonneg a₂) hab₂ hb₁₂ hint_a hint_b
  convert this using 2; ring

end TwoVarStability

/-! ### 2. Product-measure coordinate splitting, integrability, and Robin Hood transfer -/

section PiSplitAndTransfer

private lemma rpow_sq_eq_abs_rpow (x p : ℝ) : (x ^ 2) ^ (p / 2) = |x| ^ p := by
  rw [← sq_abs x, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]; congr 1; ring

private lemma integrable_rpow_abs_of_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {q p : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) (hνp : Integrable (fun t : ℝ ↦ |t| ^ p) ν) :
    Integrable (fun t : ℝ ↦ |t| ^ q) ν :=
  ((integrable_const (1 : ℝ)).add hνp).mono' (by fun_prop) (ae_of_all _ fun t ↦ by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg t) q)]
    exact rpow_abs_le_one_add_rpow_abs hq hqp t)

private lemma integrable_even_pow_of_rpow {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {k : ℕ} {p : ℝ} (hkp : (2 * k : ℝ) ≤ p) (hνp : Integrable (fun t : ℝ ↦ |t| ^ p) ν) :
    Integrable (fun t : ℝ ↦ t ^ (2 * k)) ν := by
  have h := integrable_rpow_abs_of_le (by positivity : (0 : ℝ) ≤ 2 * k) hkp hνp
  refine h.congr (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [show (2 * k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast,
    pow_mul, sq_abs, ← pow_mul]

private lemma integral_even_pow_pos_of_Iic_zero {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hpos : ν (Iic 0) = 0) {k : ℕ} (hνk : Integrable (fun t : ℝ ↦ t ^ (2 * k)) ν) :
    0 < ∫ t, t ^ (2 * k) ∂ν := by
  have hnn_pt : ∀ t : ℝ, 0 ≤ t ^ (2 * k) := fun t ↦ by rw [pow_mul]; positivity
  refine lt_of_le_of_ne (integral_nonneg hnn_pt) fun h0 ↦ ?_
  have hae0 : (fun t : ℝ ↦ t ^ (2 * k)) =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg hnn_pt hνk).mp h0.symm
  have hae_pos : ∀ᵐ t : ℝ ∂ν, 0 < t := by rw [ae_iff]; convert hpos using 2; ext t; simp
  have hae_false : ∀ᵐ t : ℝ ∂ν, False :=
    (hae_pos.and hae0).mono fun t ⟨ht, hk⟩ ↦ (pow_pos ht (2 * k)).ne' hk
  exact (ae_iff.mp hae_false) |> fun h ↦ by simp at h

private lemma integrable_rpow_sum_sq_pi {n : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {p : ℝ} (hp : 0 ≤ p) (hνp : Integrable (fun t : ℝ ↦ |t| ^ p) ν)
    (u : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i) :
    Integrable (fun y : Fin n → ℝ ↦ (∑ i, u i * y i ^ 2) ^ (p / 2))
      (Measure.pi fun _ : Fin n ↦ ν) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]; exact integrable_const _
  · have hcoord : ∀ i : Fin n,
        Integrable (fun y : Fin n → ℝ ↦ u i ^ (p / 2) * |y i| ^ p)
          (Measure.pi fun _ : Fin n ↦ ν) := fun i ↦
      ((measurePreserving_eval (fun _ : Fin n ↦ ν) i).integrable_comp_of_integrable hνp).const_mul _
    have hdom : Integrable
        (fun y : Fin n → ℝ ↦ (n : ℝ) ^ (p / 2) * ∑ i : Fin n, u i ^ (p / 2) * |y i| ^ p)
        (Measure.pi fun _ : Fin n ↦ ν) :=
      (integrable_finsetSum _ fun i _ ↦ hcoord i).const_mul _
    have hmeas : Measurable (fun y : Fin n → ℝ ↦ (∑ i : Fin n, u i * y i ^ 2) ^ (p / 2)) :=
      (Finset.measurable_sum _ fun i _ ↦
        measurable_const.mul ((measurable_pi_apply i).pow_const 2)).pow_const _
    refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    have hsum_nn : 0 ≤ ∑ i : Fin n, u i * y i ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hu i) (sq_nonneg _)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hsum_nn _)]
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ u i * y i ^ 2)
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hsum_le : ∑ i : Fin n, u i * y i ^ 2 ≤ (n : ℝ) * (u i₀ * y i₀ ^ 2) := by
      calc ∑ i : Fin n, u i * y i ^ 2 ≤ ∑ _ : Fin n, u i₀ * y i₀ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hi₀ i (Finset.mem_univ i)
        _ = (n : ℝ) * (u i₀ * y i₀ ^ 2) := by simp
    have h1 := Real.rpow_le_rpow hsum_nn hsum_le (by positivity : (0 : ℝ) ≤ p / 2)
    rw [Real.mul_rpow (Nat.cast_nonneg n) (mul_nonneg (hu i₀) (sq_nonneg _)),
      Real.mul_rpow (hu i₀) (sq_nonneg _), rpow_sq_eq_abs_rpow] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    exact Finset.single_le_sum (fun i _ ↦ mul_nonneg (Real.rpow_nonneg (hu i) _)
      (Real.rpow_nonneg (abs_nonneg _) _)) (Finset.mem_univ i₀)

private lemma integrable_rpow_twoVar_add {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {p : ℝ} (hp : 0 ≤ p) (hνp : Integrable (fun t : ℝ ↦ |t| ^ p) ν)
    {u₁ u₂ s : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hs : 0 ≤ s) :
    Integrable (fun q : ℝ × ℝ ↦ (u₁ * q.1 ^ 2 + u₂ * q.2 ^ 2 + s) ^ (p / 2)) (ν.prod ν) := by
  have h1 : Integrable (fun q : ℝ × ℝ ↦ u₁ ^ (p / 2) * |q.1| ^ p) (ν.prod ν) :=
    (hνp.comp_fst (ν := ν)).const_mul _
  have h2 : Integrable (fun q : ℝ × ℝ ↦ u₂ ^ (p / 2) * |q.2| ^ p) (ν.prod ν) :=
    (hνp.comp_snd (μ := ν)).const_mul _
  have hdom : Integrable (fun q : ℝ × ℝ ↦
      (3 : ℝ) ^ (p / 2) * (u₁ ^ (p / 2) * |q.1| ^ p + u₂ ^ (p / 2) * |q.2| ^ p + s ^ (p / 2)))
      (ν.prod ν) := ((h1.add h2).add (integrable_const _)).const_mul _
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun q ↦ ?_)
  have hnn : 0 ≤ u₁ * q.1 ^ 2 + u₂ * q.2 ^ 2 + s := by
    linarith [mul_nonneg hu₁ (sq_nonneg q.1), mul_nonneg hu₂ (sq_nonneg q.2)]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn _)]
  set M := max (max (u₁ * q.1 ^ 2) (u₂ * q.2 ^ 2)) s
  have hM_nn : 0 ≤ M := hs.trans (le_max_right _ _)
  have hle3 : u₁ * q.1 ^ 2 + u₂ * q.2 ^ 2 + s ≤ 3 * M := by
    linarith [(le_max_left (u₁ * q.1 ^ 2) (u₂ * q.2 ^ 2)).trans (le_max_left _ s),
      (le_max_right (u₁ * q.1 ^ 2) (u₂ * q.2 ^ 2)).trans (le_max_left _ s),
      le_max_right (max (u₁ * q.1 ^ 2) (u₂ * q.2 ^ 2)) s]
  have hpow := Real.rpow_le_rpow hnn hle3 (by positivity : (0 : ℝ) ≤ p / 2)
  rw [Real.mul_rpow (by norm_num) hM_nn] at hpow
  refine hpow.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _))
  have hta : 0 ≤ u₁ ^ (p / 2) * |q.1| ^ p :=
    mul_nonneg (Real.rpow_nonneg hu₁ _) (Real.rpow_nonneg (abs_nonneg _) _)
  have htb : 0 ≤ u₂ ^ (p / 2) * |q.2| ^ p :=
    mul_nonneg (Real.rpow_nonneg hu₂ _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hts : 0 ≤ s ^ (p / 2) := Real.rpow_nonneg hs _
  rcases le_total (max (u₁ * q.1 ^ 2) (u₂ * q.2 ^ 2)) s with hms | hsm
  · simp only [M, max_eq_right hms]; linarith
  · simp only [M, max_eq_left hsm]
    rcases le_total (u₁ * q.1 ^ 2) (u₂ * q.2 ^ 2) with hab | hba
    · rw [max_eq_right hab, Real.mul_rpow hu₂ (sq_nonneg _), rpow_sq_eq_abs_rpow]; linarith
    · rw [max_eq_left hba, Real.mul_rpow hu₁ (sq_nonneg _), rpow_sq_eq_abs_rpow]; linarith

private lemma integral_pi_sum_sq_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (φ : ℝ → ℝ) (u : ι → ℝ) (e : ι' ≃ ι) :
    ∫ y : ι' → ℝ, φ (∑ j, u (e j) * y j ^ 2) ∂(Measure.pi fun _ : ι' ↦ ν) =
      ∫ x : ι → ℝ, φ (∑ i, u i * x i ^ 2) ∂(Measure.pi fun _ : ι ↦ ν) := by
  have hmp := measurePreserving_piCongrLeft (fun _ : ι ↦ ν) e
  rw [← hmp.integral_comp' (g := fun x : ι → ℝ ↦ φ (∑ i, u i * x i ^ 2))]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only [Function.comp_apply]
  congr 1
  rw [← e.sum_comp (fun i ↦ u i * (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e y i) ^ 2)]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [MeasurableEquiv.piCongrLeft]

private lemma integrable_pi_sum_sq_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {φ : ℝ → ℝ} {u : ι → ℝ} (e : ι' ≃ ι)
    (hint : Integrable (fun x : ι → ℝ ↦ φ (∑ i, u i * x i ^ 2)) (Measure.pi fun _ : ι ↦ ν)) :
    Integrable (fun y : ι' → ℝ ↦ φ (∑ j, u (e j) * y j ^ 2)) (Measure.pi fun _ : ι' ↦ ν) := by
  have h := ((measurePreserving_piCongrLeft (fun _ : ι ↦ ν) e).integrable_comp_emb
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e).measurableEmbedding).mpr hint
  refine h.congr (ae_of_all _ fun y ↦ ?_)
  simp only [Function.comp_apply]
  congr 1
  rw [← e.sum_comp (fun i ↦ u i * (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e y i) ^ 2)]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [MeasurableEquiv.piCongrLeft]

private def piFinAddTwoEquiv (m : ℕ) : (Fin (m + 2) → ℝ) ≃ᵐ (Fin m → ℝ) × (ℝ × ℝ) :=
  (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0))).trans
    MeasurableEquiv.prodAssoc.symm).trans MeasurableEquiv.prodComm

private lemma measurePreserving_piFinAddTwoEquiv (m : ℕ) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] :
    MeasurePreserving (piFinAddTwoEquiv m) (Measure.pi fun _ : Fin (m + 2) ↦ ν)
      ((Measure.pi fun _ : Fin m ↦ ν).prod (ν.prod ν)) :=
  (Measure.measurePreserving_swap (μ := ν.prod ν) (ν := Measure.pi fun _ : Fin m ↦ ν)).comp <|
    (measurePreserving_prodAssoc ν ν (Measure.pi fun _ : Fin m ↦ ν)).symm.comp <|
      ((MeasurePreserving.id ν).prod
        (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ν) 0)).comp
        (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) ↦ ν) 0)

private lemma sum_sq_piFinAddTwoEquiv_symm {m : ℕ} (u : Fin (m + 2) → ℝ)
    (z : Fin m → ℝ) (p : ℝ × ℝ) :
    ∑ k : Fin (m + 2), u k * ((piFinAddTwoEquiv m).symm (z, p) k) ^ 2 =
      u 0 * p.1 ^ 2 + u 1 * p.2 ^ 2 + ∑ k : Fin m, u k.succ.succ * z k ^ 2 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hsymm : (piFinAddTwoEquiv m).symm (z, p) = Fin.cons p.1 (Fin.cons p.2 z) := by
    ext j
    simp [piFinAddTwoEquiv, MeasurableEquiv.piFinSuccAbove_symm_apply,
      MeasurableEquiv.prodCongr, MeasurableEquiv.prodAssoc, MeasurableEquiv.prodComm]
  rw [hsymm]
  simp only [Fin.cons_zero, Fin.cons_succ]
  simp only [Fin.succ_zero_eq_one]
  ring

private lemma integral_pi_fin_add_two {m : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {φ : ℝ → ℝ} {u : Fin (m + 2) → ℝ}
    (hint : Integrable (fun y : Fin (m + 2) → ℝ ↦ φ (∑ k, u k * y k ^ 2))
      (Measure.pi fun _ : Fin (m + 2) ↦ ν)) :
    Integrable (fun z : Fin m → ℝ ↦
      ∫ p : ℝ × ℝ, φ (u 0 * p.1 ^ 2 + u 1 * p.2 ^ 2 + ∑ k : Fin m, u k.succ.succ * z k ^ 2)
        ∂(ν.prod ν)) (Measure.pi fun _ : Fin m ↦ ν) ∧
    ∫ y : Fin (m + 2) → ℝ, φ (∑ k, u k * y k ^ 2) ∂(Measure.pi fun _ : Fin (m + 2) ↦ ν) =
      ∫ z : Fin m → ℝ,
        ∫ p : ℝ × ℝ, φ (u 0 * p.1 ^ 2 + u 1 * p.2 ^ 2 + ∑ k : Fin m, u k.succ.succ * z k ^ 2)
          ∂(ν.prod ν) ∂(Measure.pi fun _ : Fin m ↦ ν) := by
  have hmp := measurePreserving_piFinAddTwoEquiv m ν
  have hint_prod : Integrable (fun zp : (Fin m → ℝ) × (ℝ × ℝ) ↦
      φ (u 0 * zp.2.1 ^ 2 + u 1 * zp.2.2 ^ 2 + ∑ k : Fin m, u k.succ.succ * zp.1 k ^ 2))
      ((Measure.pi fun _ : Fin m ↦ ν).prod (ν.prod ν)) :=
    ((hmp.symm.integrable_comp_emb (piFinAddTwoEquiv m).symm.measurableEmbedding).mpr hint).congr
      (ae_of_all _ fun ⟨z, p⟩ ↦ by simp only [Function.comp_apply, sum_sq_piFinAddTwoEquiv_symm])
  refine ⟨hint_prod.integral_prod_left, ?_⟩
  rw [← hmp.symm.integral_comp' (g := fun y : Fin (m + 2) → ℝ ↦ φ (∑ k, u k * y k ^ 2))]
  have heq : (fun zp : (Fin m → ℝ) × (ℝ × ℝ) ↦
      φ (∑ k, u k * ((piFinAddTwoEquiv m).symm zp k) ^ 2)) =
      fun zp ↦ φ (u 0 * zp.2.1 ^ 2 + u 1 * zp.2.2 ^ 2 +
        ∑ k : Fin m, u k.succ.succ * zp.1 k ^ 2) := by
    ext ⟨z, p⟩; exact congrArg φ (sum_sq_piFinAddTwoEquiv_symm u z p)
  rw [heq, integral_prod _ hint_prod]

private lemma exists_perm_zero_one {m : ℕ} {i j : Fin (m + 2)} (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin (m + 2)), σ 0 = i ∧ σ 1 = j := by
  let σ₁ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 i
  let j' : Fin (m + 2) := σ₁.symm j
  have hj'0 : j' ≠ 0 := fun h0 ↦
    hij ((show j = σ₁ 0 by rw [← h0]; simp [j']).trans (Equiv.swap_apply_left 0 i)).symm
  let σ₂ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 1 j'
  refine ⟨σ₂.trans σ₁, ?_, by simp [σ₂, j']⟩
  have h01 : (0 : Fin (m + 2)) ≠ 1 := Fin.zero_ne_one
  simp only [Equiv.trans_apply, σ₂, Equiv.swap_apply_of_ne_of_ne h01 hj'0.symm, σ₁,
    Equiv.swap_apply_left]

private lemma telescope_fin_chain {α : Type*} :
    ∀ {m : ℕ} (w : Fin (m + 1) → α) (F G : α → ℝ),
      (∀ k : Fin m, G (w k.castSucc) - G (w k.succ) ≤ F (w k.castSucc) - F (w k.succ)) →
      G (w 0) - G (w (Fin.last m)) ≤ F (w 0) - F (w (Fin.last m))
  | 0, _, _, _, _ => by simp [Fin.last]
  | m + 1, w, F, G, hstep => by
    have hih := telescope_fin_chain (fun k : Fin (m + 1) ↦ w k.castSucc) F G
      (fun k ↦ hstep k.castSucc)
    have hlast := hstep (Fin.last m)
    have h0 : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
    have hl : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
    rw [h0] at hih; rw [hl] at hlast; linarith

private lemma hasDerivAt_rpow_half (p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t ^ (p / 2)) ((p / 2) * x ^ (p / 2 - 1)) x :=
  Real.hasDerivAt_rpow_const (Or.inl hx.ne')

private lemma hasDerivAt_rpow_half_deriv (p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ (p / 2) * t ^ (p / 2 - 1))
      ((p / 2 * (p / 2 - 1)) * x ^ (p / 2 - 2)) x := by
  have h := (Real.hasDerivAt_rpow_const (p := p / 2 - 1) (Or.inl hx.ne')).const_mul (p / 2)
  refine h.congr_deriv ?_
  rw [show p / 2 - 1 - 1 = p / 2 - 2 by ring]; ring

private lemma hasDerivAt_neg_rpow_half (p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ -(t ^ (p / 2))) (-((p / 2) * x ^ (p / 2 - 1))) x :=
  (hasDerivAt_rpow_half p hx).neg

private lemma hasDerivAt_neg_rpow_half_deriv (p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ -((p / 2) * t ^ (p / 2 - 1)))
      ((p / 2 * (1 - p / 2)) * x ^ (p / 2 - 2)) x :=
  (hasDerivAt_rpow_half_deriv p hx).neg.congr_deriv (by ring)

private lemma antitoneOn_const_mul_rpow_Ioi {c r : ℝ} (hc : 0 ≤ c) (hr : r ≤ 0) :
    AntitoneOn (fun x : ℝ ↦ c * x ^ r) (Ioi 0) := fun _ hx _ _ hxy ↦
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx hxy hr) hc

private lemma monotoneOn_const_mul_rpow_Ioi {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) :
    MonotoneOn (fun x : ℝ ↦ c * x ^ r) (Ioi 0) := fun _ hx _ _ hxy ↦
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_of_lt hx) hxy hr) hc

private lemma integral_eval_pow_pi {n : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (i : Fin n) (k : ℕ) :
    ∫ y : Fin n → ℝ, y i ^ k ∂(Measure.pi fun _ : Fin n ↦ ν) = ∫ t : ℝ, t ^ k ∂ν := by
  have hmap : ∫ t : ℝ, t ^ k ∂(Measure.pi fun _ : Fin n ↦ ν).map (Function.eval i) =
      ∫ y : Fin n → ℝ, y i ^ k ∂(Measure.pi fun _ : Fin n ↦ ν) :=
    integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)
  rw [← hmap, (measurePreserving_eval (fun _ : Fin n ↦ ν) i).map_eq]

private lemma integral_sum_sq_pi {n : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν2 : Integrable (fun t : ℝ ↦ t ^ 2) ν) (u : Fin n → ℝ) :
    ∫ y : Fin n → ℝ, ∑ i, u i * y i ^ 2 ∂(Measure.pi fun _ : Fin n ↦ ν) =
      (∑ i, u i) * ∫ t, t ^ 2 ∂ν := by
  have hsum : ∫ y : Fin n → ℝ, ∑ i, u i * y i ^ 2 ∂(Measure.pi fun _ : Fin n ↦ ν) =
      ∑ i, ∫ y : Fin n → ℝ, u i * y i ^ 2 ∂(Measure.pi fun _ : Fin n ↦ ν) :=
    integral_finsetSum _ fun i _ ↦
      ((measurePreserving_eval (fun _ : Fin n ↦ ν) i).integrable_comp_of_integrable hν2).const_mul _
  rw [hsum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, integral_eval_pow_pi i 2]

/-- Unified Robin Hood step bound on `Measure.pi`: covers both monotonicity (`c = 0`) and
quantitative stability (`c > 0`) for any `φ` satisfying a two-variable bound with lower-bounded
weight `ψ`. -/
private lemma schur_step_pi {n : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {φ ψ : ℝ → ℝ} {c η B : ℝ} {u₀ : Fin n → ℝ} (hc : 0 ≤ c)
    (htwo : ∀ {s u₁ u₂ v₁ v₂ σ2 : ℝ}, 0 ≤ s → 0 < σ2 →
      u₁ + u₂ = σ2 → v₁ + v₂ = σ2 → 0 ≤ u₂ → u₂ ≤ v₂ → v₂ ≤ v₁ →
      Integrable (fun p : ℝ × ℝ ↦ φ (u₁ * p.1 ^ 2 + u₂ * p.2 ^ 2 + s)) (ν.prod ν) →
      Integrable (fun p : ℝ × ℝ ↦ φ (v₁ * p.1 ^ 2 + v₂ * p.2 ^ 2 + s)) (ν.prod ν) →
      c * ψ (s + η * σ2) * (u₁ ^ 2 + u₂ ^ 2 - v₁ ^ 2 - v₂ ^ 2) ≤
        (∫ p : ℝ × ℝ, φ (u₁ * p.1 ^ 2 + u₂ * p.2 ^ 2 + s) ∂(ν.prod ν)) -
          (∫ p : ℝ × ℝ, φ (v₁ * p.1 ^ 2 + v₂ * p.2 ^ 2 + s) ∂(ν.prod ν)))
    (hφ_pi : ∀ u : Fin n → ℝ, (∀ k, 0 ≤ u k) →
      Integrable (fun y : Fin n → ℝ ↦ φ (∑ k, u k * y k ^ 2)) (Measure.pi fun _ : Fin n ↦ ν))
    (hφ_two : ∀ {u₁ u₂ s : ℝ}, 0 ≤ u₁ → 0 ≤ u₂ → 0 ≤ s →
      Integrable (fun q : ℝ × ℝ ↦ φ (u₁ * q.1 ^ 2 + u₂ * q.2 ^ 2 + s)) (ν.prod ν))
    (hψ_lb : ∀ {m : ℕ} (w : Fin m → ℝ) {σ2 : ℝ},
      (∀ k, 0 ≤ w k) → 0 < σ2 → (∑ k, w k) + σ2 = ∑ k, u₀ k →
      Integrable (fun z : Fin m → ℝ ↦ ψ ((∑ k, w k * z k ^ 2) + η * σ2))
        (Measure.pi fun _ : Fin m ↦ ν) ∧
      B ≤ ∫ z : Fin m → ℝ, ψ ((∑ k, w k * z k ^ 2) + η * σ2) ∂(Measure.pi fun _ : Fin m ↦ ν))
    {u v : Fin n → ℝ} (hu_nn : ∀ k, 0 ≤ u k) (hv_nn : ∀ k, 0 ≤ v k)
    (hsum : ∑ k, u k = ∑ k, u₀ k) (hstep : TauCeti.IsAntitoneRobinHoodStep u v) :
    (c * B) * (∑ k, u k ^ 2 - ∑ k, v k ^ 2) ≤
      (∫ y : Fin n → ℝ, φ (∑ k, u k * y k ^ 2) ∂(Measure.pi fun _ : Fin n ↦ ν)) -
        (∫ y : Fin n → ℝ, φ (∑ k, v k * y k ^ 2) ∂(Measure.pi fun _ : Fin n ↦ ν)) := by
  rcases TauCeti.isAntitoneRobinHoodStep_iff.mp hstep with
    ⟨_, hv_anti, i, j, δ, hij, hδ0, hδle, rfl⟩
  have hn2 : 2 ≤ n := by have := i.isLt; have := j.isLt; have := Fin.lt_def.mp hij; omega
  set m : ℕ := n - 2
  have hm : m + 2 = n := by omega
  let ec : Fin (m + 2) ≃ Fin n := finCongr hm
  obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_zero_one (ec.symm.injective.ne hij.ne)
  let e : Fin (m + 2) ≃ Fin n := σ.trans ec
  have he0 : e 0 = i := by simp [e, hσ0]
  have he1 : e 1 = j := by simp [e, hσ1]
  rw [← integral_pi_sum_sq_comp_equiv φ u e,
    ← integral_pi_sum_sq_comp_equiv φ (TauCeti.robinHood u i j δ) e]
  set u' : Fin (m + 2) → ℝ := fun k ↦ u (e k)
  set v' : Fin (m + 2) → ℝ := fun k ↦ TauCeti.robinHood u i j δ (e k)
  have hu'_nn : ∀ k, 0 ≤ u' k := fun k ↦ hu_nn (e k)
  have hv'_nn : ∀ k, 0 ≤ v' k := fun k ↦ hv_nn (e k)
  have htail : ∀ k : Fin m, v' k.succ.succ = u' k.succ.succ := fun k ↦
    TauCeti.robinHood_apply_of_ne u
      (by rw [← he0]; exact e.injective.ne (Fin.succ_ne_zero _))
      (by rw [← he1]; exact e.injective.ne fun h ↦ by have := congrArg Fin.val h; simp at this) δ
  have hv'0 : v' 0 = u' 0 - δ := by
    simp only [v', u', he0]; exact TauCeti.robinHood_apply_left u hij.ne δ
  have hv'1 : v' 1 = u' 1 + δ := by
    simp only [v', u', he1]; exact TauCeti.robinHood_apply_right u hij.ne δ
  have hsq_diff : ∑ k : Fin n, u k ^ 2 - ∑ k : Fin n, TauCeti.robinHood u i j δ k ^ 2 =
      u' 0 ^ 2 + u' 1 ^ 2 - v' 0 ^ 2 - v' 1 ^ 2 := by
    rw [← e.sum_comp (fun k ↦ u k ^ 2), ← e.sum_comp (fun k ↦ TauCeti.robinHood u i j δ k ^ 2)]
    change (∑ k : Fin (m + 2), u' k ^ 2) - (∑ k : Fin (m + 2), v' k ^ 2) = _
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.succ_zero_eq_one]
    have hts : ∑ k : Fin m, v' k.succ.succ ^ 2 = ∑ k : Fin m, u' k.succ.succ ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by rw [htail k]
    linarith
  rw [hsq_diff]
  rcases (add_nonneg (hu'_nn 0) (hu'_nn 1)).eq_or_lt with hσ0' | hσpos
  · have hδeq : δ = 0 := le_antisymm (by
      have hu'0 : u' 0 = 0 := le_antisymm (by linarith [hu'_nn 1]) (hu'_nn 0)
      have hu'1 : u' 1 = 0 := le_antisymm (by linarith [hu'_nn 0]) (hu'_nn 1)
      have : δ ≤ u' 0 - u' 1 := by simpa [u', he0, he1] using hδle
      linarith) hδ0
    have heqv : v' = u' := by
      ext k
      refine Fin.cases ?_ (fun k' ↦ Fin.cases ?_ (fun k'' ↦ htail k'') k') k
      · simp [hv'0, hδeq]
      · simp [Fin.succ_zero_eq_one, hv'1, hδeq]
    change (c * B) * (u' 0 ^ 2 + u' 1 ^ 2 - v' 0 ^ 2 - v' 1 ^ 2) ≤
      (∫ y : Fin (m + 2) → ℝ, φ (∑ k, u' k * y k ^ 2) ∂(Measure.pi fun _ ↦ ν)) -
        (∫ y : Fin (m + 2) → ℝ, φ (∑ k, v' k * y k ^ 2) ∂(Measure.pi fun _ ↦ ν))
    rw [heqv]; ring_nf; exact le_rfl
  · obtain ⟨hint_u_out, heq_u⟩ :=
      integral_pi_fin_add_two (integrable_pi_sum_sq_comp_equiv e (hφ_pi u hu_nn))
    obtain ⟨hint_v_out, heq_v⟩ :=
      integral_pi_fin_add_two (integrable_pi_sum_sq_comp_equiv e (hφ_pi _ hv_nn))
    rw [heq_u, heq_v, ← integral_sub hint_u_out hint_v_out]
    set σ2 : ℝ := u' 0 + u' 1
    set w : Fin m → ℝ := fun k ↦ u' k.succ.succ
    have hsum_w : (∑ k : Fin m, w k) + σ2 = ∑ k, u₀ k := by
      have h1 : ∑ k : Fin (m + 2), u' k = ∑ k, u₀ k := by
        simpa only [u'] using (e.sum_comp u).trans hsum
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h1
      simp only [Fin.succ_zero_eq_one] at h1; linarith
    obtain ⟨hψ_int, hψ_ge⟩ := hψ_lb w (fun k ↦ hu'_nn k.succ.succ) hσpos hsum_w
    have hv12 : v' 1 ≤ v' 0 := by simpa only [v', he0, he1] using hv_anti hij.le
    have hdiff_nn : 0 ≤ u' 0 ^ 2 + u' 1 ^ 2 - v' 0 ^ 2 - v' 1 ^ 2 := by
      rw [show u' 0 ^ 2 + u' 1 ^ 2 - v' 0 ^ 2 - v' 1 ^ 2 = 2 * δ * (v' 0 - v' 1 + δ) by
        rw [hv'0, hv'1]; ring]
      exact mul_nonneg (mul_nonneg zero_le_two hδ0) (by linarith)
    have hpt : ∀ z : Fin m → ℝ,
        (c * (u' 0 ^ 2 + u' 1 ^ 2 - v' 0 ^ 2 - v' 1 ^ 2)) *
          ψ ((∑ k, w k * z k ^ 2) + η * σ2) ≤
          (∫ p : ℝ × ℝ, φ (u' 0 * p.1 ^ 2 + u' 1 * p.2 ^ 2 +
              ∑ k : Fin m, u' k.succ.succ * z k ^ 2) ∂(ν.prod ν)) -
            (∫ p : ℝ × ℝ, φ (v' 0 * p.1 ^ 2 + v' 1 * p.2 ^ 2 +
              ∑ k : Fin m, v' k.succ.succ * z k ^ 2) ∂(ν.prod ν)) := fun z ↦ by
      rw [show ∑ k : Fin m, v' k.succ.succ * z k ^ 2 = ∑ k : Fin m, w k * z k ^ 2 from
        Finset.sum_congr rfl fun k _ ↦ by rw [htail k]]
      set s := ∑ k : Fin m, w k * z k ^ 2
      have hs : 0 ≤ s := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hu'_nn _) (sq_nonneg _)
      have h2 := htwo hs hσpos rfl (by linarith [hv'0, hv'1]) (hu'_nn 1) (by linarith [hv'1]) hv12
        (hφ_two (hu'_nn 0) (hu'_nn 1) hs) (hφ_two (hv'_nn 0) (hv'_nn 1) hs)
      linarith
    have hmono := integral_mono (hψ_int.const_mul _) (hint_u_out.sub hint_v_out) hpt
    rw [integral_const_mul] at hmono
    have hmul := mul_le_mul_of_nonneg_left hψ_ge (mul_nonneg hc hdiff_nn)
    rw [show c * B * (u' 0 ^ 2 + u' 1 ^ 2 - v' 0 ^ 2 - v' 1 ^ 2) =
      c * (u' 0 ^ 2 + u' 1 ^ 2 - v' 0 ^ 2 - v' 1 ^ 2) * B by ring]
    simpa only [Pi.sub_apply] using hmul.trans hmono

private lemma schur_chain_pi {n : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {φ ψ : ℝ → ℝ} {c η B : ℝ} (hc : 0 ≤ c)
    (htwo : ∀ {s u₁ u₂ v₁ v₂ σ2 : ℝ}, 0 ≤ s → 0 < σ2 →
      u₁ + u₂ = σ2 → v₁ + v₂ = σ2 → 0 ≤ u₂ → u₂ ≤ v₂ → v₂ ≤ v₁ →
      Integrable (fun p : ℝ × ℝ ↦ φ (u₁ * p.1 ^ 2 + u₂ * p.2 ^ 2 + s)) (ν.prod ν) →
      Integrable (fun p : ℝ × ℝ ↦ φ (v₁ * p.1 ^ 2 + v₂ * p.2 ^ 2 + s)) (ν.prod ν) →
      c * ψ (s + η * σ2) * (u₁ ^ 2 + u₂ ^ 2 - v₁ ^ 2 - v₂ ^ 2) ≤
        (∫ p : ℝ × ℝ, φ (u₁ * p.1 ^ 2 + u₂ * p.2 ^ 2 + s) ∂(ν.prod ν)) -
          (∫ p : ℝ × ℝ, φ (v₁ * p.1 ^ 2 + v₂ * p.2 ^ 2 + s) ∂(ν.prod ν)))
    (hφ_pi : ∀ u : Fin n → ℝ, (∀ k, 0 ≤ u k) →
      Integrable (fun y : Fin n → ℝ ↦ φ (∑ k, u k * y k ^ 2)) (Measure.pi fun _ : Fin n ↦ ν))
    (hφ_two : ∀ {u₁ u₂ s : ℝ}, 0 ≤ u₁ → 0 ≤ u₂ → 0 ≤ s →
      Integrable (fun q : ℝ × ℝ ↦ φ (u₁ * q.1 ^ 2 + u₂ * q.2 ^ 2 + s)) (ν.prod ν))
    {u v : Fin n → ℝ} (hu_nn : ∀ k, 0 ≤ u k) (hmaj : TauCeti.MajorizedBy v u)
    (hψ_lb : ∀ {m : ℕ} (w : Fin m → ℝ) {σ2 : ℝ},
      (∀ k, 0 ≤ w k) → 0 < σ2 → (∑ k, w k) + σ2 = ∑ k, u k →
      Integrable (fun z : Fin m → ℝ ↦ ψ ((∑ k, w k * z k ^ 2) + η * σ2))
        (Measure.pi fun _ : Fin m ↦ ν) ∧
      B ≤ ∫ z : Fin m → ℝ, ψ ((∑ k, w k * z k ^ 2) + η * σ2) ∂(Measure.pi fun _ : Fin m ↦ ν)) :
    (c * B) * (∑ k, u k ^ 2 - ∑ k, v k ^ 2) ≤
      (∫ y : Fin n → ℝ, φ (∑ k, u k * y k ^ 2) ∂(Measure.pi fun _ : Fin n ↦ ν)) -
        (∫ y : Fin n → ℝ, φ (∑ k, v k * y k ^ 2) ∂(Measure.pi fun _ : Fin n ↦ ν)) := by
  obtain ⟨σu, hσu⟩ := TauCeti.exists_perm_decSort u
  obtain ⟨σv, hσv⟩ := TauCeti.exists_perm_decSort v
  have hdec_u : ∫ y : Fin n → ℝ, φ (∑ k, TauCeti.decSort u k * y k ^ 2)
      ∂(Measure.pi fun _ : Fin n ↦ ν) =
      ∫ y : Fin n → ℝ, φ (∑ k, u k * y k ^ 2) ∂(Measure.pi fun _ : Fin n ↦ ν) := by
    simpa only [hσu, Function.comp_apply] using integral_pi_sum_sq_comp_equiv (ν := ν) φ u σu
  have hdec_v : ∫ y : Fin n → ℝ, φ (∑ k, TauCeti.decSort v k * y k ^ 2)
      ∂(Measure.pi fun _ : Fin n ↦ ν) =
      ∫ y : Fin n → ℝ, φ (∑ k, v k * y k ^ 2) ∂(Measure.pi fun _ : Fin n ↦ ν) := by
    simpa only [hσv, Function.comp_apply] using integral_pi_sum_sq_comp_equiv (ν := ν) φ v σv
  have hsq_u : ∑ k, TauCeti.decSort u k ^ 2 = ∑ k, u k ^ 2 := by
    simpa only [hσu, Function.comp_apply] using Equiv.sum_comp σu (fun k ↦ u k ^ 2)
  have hsq_v : ∑ k, TauCeti.decSort v k ^ 2 = ∑ k, v k ^ 2 := by
    simpa only [hσv, Function.comp_apply] using Equiv.sum_comp σv (fun k ↦ v k ^ 2)
  rw [← hdec_u, ← hdec_v, ← hsq_u, ← hsq_v]
  have hmaj_dec : TauCeti.MajorizedBy (TauCeti.decSort v) (TauCeti.decSort u) := by
    rw [hσu, hσv]; exact (hmaj.comp_perm_left σv).comp_perm_right σu
  obtain ⟨m, w, _, _, hw0, hwlast, _, hwstep⟩ :=
    TauCeti.exists_antitone_robinHood_chain_of_majorizedBy
      (TauCeti.decSort_antitone v) (TauCeti.decSort_antitone u) hmaj_dec
  have hw_nn : ∀ k : Fin (m + 1), ∀ i : Fin n, 0 ≤ w k i := by
    intro k
    induction k using Fin.induction with
    | zero => intro i; rw [hw0, hσu]; exact hu_nn (σu i)
    | succ k ih => exact fun i ↦ (hwstep k).majorizedBy.mem_of_convex (convex_Ici (0 : ℝ)) ih i
  have hw_sum : ∀ k : Fin (m + 1), ∑ i, w k i = ∑ i, u i := by
    intro k
    induction k using Fin.induction with
    | zero => rw [hw0, TauCeti.sum_decSort]
    | succ k ih => rw [(hwstep k).majorizedBy.sum_eq, ih]
  have htel := telescope_fin_chain w
    (fun z ↦ ∫ y : Fin n → ℝ, φ (∑ k, z k * y k ^ 2) ∂(Measure.pi fun _ : Fin n ↦ ν))
    (fun z ↦ (c * B) * ∑ k, z k ^ 2)
    (fun k ↦ by
      rw [← mul_sub]
      exact schur_step_pi (u₀ := u) hc htwo hφ_pi hφ_two hψ_lb
        (hw_nn k.castSucc) (hw_nn k.succ) (hw_sum k.castSucc) (hwstep k))
  rw [hw0, hwlast, ← mul_sub] at htel
  exact htel

end PiSplitAndTransfer

/-! ### 3. Eskenazis–Nayar–Tkocz Schur monotonicity -/

section SchurMonotonicity

private lemma twoVar_mono_weights {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hpos : ν (Iic 0) = 0)
    {φ φ' φ'' : ℝ → ℝ} (hφ' : ∀ x > 0, HasDerivAt φ (φ' x) x)
    (hφ'' : ∀ x > 0, HasDerivAt φ' (φ'' x) x) (hφ''_nn : ∀ x > 0, 0 ≤ φ'' x)
    {s u₁ u₂ v₁ v₂ σ2 : ℝ} (hs : 0 ≤ s) (hσ : 0 < σ2)
    (hu : u₁ + u₂ = σ2) (hv : v₁ + v₂ = σ2) (hu₂ : 0 ≤ u₂) (huv₂ : u₂ ≤ v₂) (hv₁₂ : v₂ ≤ v₁)
    (hint_u : Integrable (fun p : ℝ × ℝ ↦ φ (u₁ * p.1 ^ 2 + u₂ * p.2 ^ 2 + s)) (ν.prod ν))
    (hint_v : Integrable (fun p : ℝ × ℝ ↦ φ (v₁ * p.1 ^ 2 + v₂ * p.2 ^ 2 + s)) (ν.prod ν)) :
    0 ≤ (∫ p : ℝ × ℝ, φ (u₁ * p.1 ^ 2 + u₂ * p.2 ^ 2 + s) ∂(ν.prod ν)) -
      (∫ p : ℝ × ℝ, φ (v₁ * p.1 ^ 2 + v₂ * p.2 ^ 2 + s) ∂(ν.prod ν)) := by
  obtain ⟨_, hΔ_eq, hΔ_nn⟩ :=
    twoVar_symm_diff_props hpos hφ' hφ'' hφ''_nn hs hσ hu hv hu₂ huv₂ hv₁₂ hint_u hint_v
  rw [← hΔ_eq]
  exact integral_nonneg_of_ae hΔ_nn

private lemma integral_rpow_sum_sq_pi_two_eq {n : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν2 : Integrable (fun t : ℝ ↦ |t| ^ (2 : ℝ)) ν) {a b : Fin n → ℝ}
    (hsum : ∑ i, b i ^ 2 = ∑ i, a i ^ 2) :
    ∫ y : Fin n → ℝ, (∑ i, a i ^ 2 * y i ^ 2) ^ ((2 : ℝ) / 2) ∂(Measure.pi fun _ : Fin n ↦ ν) =
      ∫ y : Fin n → ℝ, (∑ i, b i ^ 2 * y i ^ 2) ^ ((2 : ℝ) / 2)
        ∂(Measure.pi fun _ : Fin n ↦ ν) := by
  have hν2' : Integrable (fun t : ℝ ↦ t ^ 2) ν := by simpa [Real.rpow_two, sq_abs] using hν2
  simp only [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, integral_sum_sq_pi hν2', hsum]

/-- **Eskenazis–Nayar–Tkocz Schur monotonicity (`0 < p ≤ 2`)** (`thm:gmix-schur-monotonicity`):
for i.i.d. Gaussian scale mixtures `X₁, ..., Xₙ ∼ μ` with finite `p`-th absolute moment and
`0 < p ≤ 2`, `(a₁^2, ..., aₙ^2) ↦ E |∑ aᵢ Xᵢ|^p` is Schur-concave (order-reversing in the Schur
majorization order). -/
theorem eskenazis_nayar_tkocz_schur_le_two {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} (hμ : IsGaussianMixture μ)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    {p : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2) (hp_int : Integrable (fun x : ℝ ↦ |x| ^ p) μ)
    {a b : Fin n → ℝ} (hmaj : TauCeti.MajorizedBy (fun i ↦ b i ^ 2) (fun i ↦ a i ^ 2)) :
    ∫ ω, |∑ i, a i * X i ω| ^ p ∂P ≤ ∫ ω, |∑ i, b i * X i ω| ^ p ∂P := by
  obtain ⟨ν, hprob, hpos, rfl⟩ := hμ
  rw [integral_rpow_abs_sum_mul_gaussianScaleMixture hindep hlaw a hp0.le,
    integral_rpow_abs_sum_mul_gaussianScaleMixture hindep hlaw b hp0.le]
  refine mul_le_mul_of_nonneg_left ?_ (stdGaussianAbsMoment_pos hp0.le).le
  have hνp : Integrable (fun t : ℝ ↦ |t| ^ p) ν :=
    (integrable_rpow_abs_gaussianScaleMixture_iff hp0.le).mp hp_int
  rcases hp2.eq_or_lt with rfl | hp2'
  · exact (integral_rpow_sum_sq_pi_two_eq hνp hmaj.sum_eq).le
  · have hmono := schur_chain_pi (ν := ν) (φ := fun x ↦ -(x ^ (p / 2))) (ψ := fun _ ↦ 0)
      (c := 0) (η := 1) (B := 0) le_rfl
      (fun hs hσ hu hv hu₂ huv₂ hv₁₂ hint_u hint_v ↦ by
        simp only [zero_mul]
        exact twoVar_mono_weights hpos
          (fun _ hx ↦ hasDerivAt_neg_rpow_half p hx)
          (fun _ hx ↦ hasDerivAt_neg_rpow_half_deriv p hx)
          (fun _ hx ↦ mul_nonneg (by nlinarith) (Real.rpow_nonneg hx.le _))
          hs hσ hu hv hu₂ huv₂ hv₁₂ hint_u hint_v)
      (fun u hu ↦ (integrable_rpow_sum_sq_pi hp0.le hνp u hu).neg)
      (fun hu₁ hu₂ hs ↦ (integrable_rpow_twoVar_add hp0.le hνp hu₁ hu₂ hs).neg)
      (fun i ↦ sq_nonneg (a i)) hmaj (fun _ _ _ _ _ ↦ ⟨integrable_const 0, by simp⟩)
    simp only [zero_mul, integral_neg] at hmono; linarith

/-- **Eskenazis–Nayar–Tkocz Schur monotonicity (`2 ≤ p`)** (`thm:gmix-schur-monotonicity`):
for i.i.d. Gaussian scale mixtures `X₁, ..., Xₙ ∼ μ` with finite `p`-th absolute moment and
`2 ≤ p`, `(a₁^2, ..., aₙ^2) ↦ E |∑ aᵢ Xᵢ|^p` is Schur-convex (order-preserving in the Schur
majorization order). -/
theorem eskenazis_nayar_tkocz_schur_two_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} (hμ : IsGaussianMixture μ)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    {p : ℝ} (hp2 : 2 ≤ p) (hp_int : Integrable (fun x : ℝ ↦ |x| ^ p) μ)
    {a b : Fin n → ℝ} (hmaj : TauCeti.MajorizedBy (fun i ↦ b i ^ 2) (fun i ↦ a i ^ 2)) :
    ∫ ω, |∑ i, b i * X i ω| ^ p ∂P ≤ ∫ ω, |∑ i, a i * X i ω| ^ p ∂P := by
  obtain ⟨ν, hprob, hpos, rfl⟩ := hμ
  have hp0 : 0 ≤ p := by linarith
  rw [integral_rpow_abs_sum_mul_gaussianScaleMixture hindep hlaw a hp0,
    integral_rpow_abs_sum_mul_gaussianScaleMixture hindep hlaw b hp0]
  refine mul_le_mul_of_nonneg_left ?_ (stdGaussianAbsMoment_pos hp0).le
  have hνp : Integrable (fun t : ℝ ↦ |t| ^ p) ν :=
    (integrable_rpow_abs_gaussianScaleMixture_iff hp0).mp hp_int
  rcases hp2.eq_or_lt with rfl | hp2'
  · exact (integral_rpow_sum_sq_pi_two_eq hνp hmaj.sum_eq).symm.le
  · have hmono := schur_chain_pi (ν := ν) (φ := fun x ↦ x ^ (p / 2)) (ψ := fun _ ↦ 0)
      (c := 0) (η := 1) (B := 0) le_rfl
      (fun hs hσ hu hv hu₂ huv₂ hv₁₂ hint_u hint_v ↦ by
        simp only [zero_mul]
        exact twoVar_mono_weights hpos
          (fun _ hx ↦ hasDerivAt_rpow_half p hx)
          (fun _ hx ↦ hasDerivAt_rpow_half_deriv p hx)
          (fun _ hx ↦ mul_nonneg (by nlinarith) (Real.rpow_nonneg hx.le _))
          hs hσ hu hv hu₂ huv₂ hv₁₂ hint_u hint_v)
      (fun u hu ↦ integrable_rpow_sum_sq_pi hp0 hνp u hu)
      (fun hu₁ hu₂ hs ↦ integrable_rpow_twoVar_add hp0 hνp hu₁ hu₂ hs)
      (fun i ↦ sq_nonneg (a i)) hmaj (fun _ _ _ _ _ ↦ ⟨integrable_const 0, by simp⟩)
    simp only [zero_mul] at hmono; linarith

end SchurMonotonicity

/-! ### 4. Quantitative Schur stability for non-Gaussian mixtures -/

section SchurStability

private lemma lower_bound_rpow_nonpos {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hpos : ν (Iic 0) = 0) (hν2 : Integrable (fun t : ℝ ↦ t ^ 2) ν)
    {η r : ℝ} (hη : 0 < η) (hr : r ≤ 0) {m : ℕ} (w : Fin m → ℝ) {σ2 : ℝ}
    (hw : ∀ k, 0 ≤ w k) (hσ : 0 < σ2) (hsum : (∑ k, w k) + σ2 = 1) :
    let m₂ := ∫ t, t ^ 2 ∂ν
    Integrable (fun z : Fin m → ℝ ↦ ((∑ k, w k * z k ^ 2) + η * σ2) ^ r)
      (Measure.pi fun _ : Fin m ↦ ν) ∧
    (1 / 2 : ℝ) * (2 * m₂ + η) ^ r ≤
      ∫ z : Fin m → ℝ, ((∑ k, w k * z k ^ 2) + η * σ2) ^ r ∂(Measure.pi fun _ : Fin m ↦ ν) := by
  intro m₂
  have hm₂ : 0 < m₂ := integral_even_pow_pos_of_Iic_zero hpos (k := 1) hν2
  set μm : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ ν
  set S : (Fin m → ℝ) → ℝ := fun z ↦ ∑ k, w k * z k ^ 2
  have hS_meas : Measurable S :=
    Finset.measurable_sum _ fun k _ ↦ measurable_const.mul ((measurable_pi_apply k).pow_const 2)
  have hS_nn : ∀ z, 0 ≤ S z := fun z ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (sq_nonneg _)
  have hS_int : Integrable S μm :=
    integrable_finsetSum _ fun k _ ↦
      ((measurePreserving_eval (fun _ : Fin m ↦ ν) k).integrable_comp_of_integrable hν2).const_mul _
  have hint : Integrable (fun z ↦ (S z + η * σ2) ^ r) μm := by
    refine (integrable_const ((η * σ2) ^ r)).mono'
      ((hS_meas.add_const _).pow_const r).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    have hpos_z : 0 < S z + η * σ2 := by linarith [hS_nn z, mul_pos hη hσ]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos_z.le r)]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hη hσ) (by linarith [hS_nn z]) hr
  refine ⟨hint, ?_⟩
  set E : Set (Fin m → ℝ) := {z | S z < 2 * m₂}
  have hE_meas : MeasurableSet E := measurableSet_lt hS_meas measurable_const
  have hmarkov : (2 * m₂) * μm.real {z | 2 * m₂ ≤ S z} ≤ ∫ z, S z ∂μm :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hS_nn) hS_int (2 * m₂)
  have hmean_le : ∫ z, S z ∂μm ≤ m₂ := by
    rw [integral_sum_sq_pi hν2 w]; nlinarith
  have hEc_le : μm.real Eᶜ ≤ 1 / 2 := by
    rw [show Eᶜ = {z | 2 * m₂ ≤ S z} by ext z; simp [E]]; nlinarith
  have hE_ge : (1 / 2 : ℝ) ≤ μm.real E := by
    have htot := measureReal_add_measureReal_compl hE_meas (μ := μm)
    rw [probReal_univ] at htot; linarith
  have hσ_le : σ2 ≤ 1 := by linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ hw k]
  have hmono_on : ∀ z ∈ E, (2 * m₂ + η) ^ r ≤ (S z + η * σ2) ^ r := fun z hz ↦
    Real.rpow_le_rpow_of_nonpos (by linarith [hS_nn z, mul_pos hη hσ])
      (by nlinarith [show S z < 2 * m₂ from hz]) hr
  have h1 := setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
    hint.integrableOn hE_meas hmono_on
  have h2 := setIntegral_le_integral (s := E) hint
    (ae_of_all _ fun z ↦ Real.rpow_nonneg (by linarith [hS_nn z, mul_pos hη hσ]) r)
  rw [setIntegral_const, smul_eq_mul] at h1
  exact (mul_le_mul_of_nonneg_right hE_ge (Real.rpow_nonneg (by positivity) r)).trans (h1.trans h2)

private lemma lower_bound_rpow_pos {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hpos : ν (Iic 0) = 0) {p : ℝ} (hp4 : 4 < p)
    (hνp : Integrable (fun t : ℝ ↦ |t| ^ p) ν)
    {η : ℝ} (hη : 0 < η) {m : ℕ} (w : Fin m → ℝ) {σ2 : ℝ}
    (hw : ∀ k, 0 ≤ w k) (hσ : 0 < σ2) (hsum : (∑ k, w k) + σ2 = 1) :
    let m₂ := ∫ t, t ^ 2 ∂ν
    let m₄ := ∫ t, t ^ 4 ∂ν
    let r := p / 2 - 2
    Integrable (fun z : Fin m → ℝ ↦ ((∑ k, w k * z k ^ 2) + η * σ2) ^ r)
      (Measure.pi fun _ : Fin m ↦ ν) ∧
    min ((η / 2) ^ r) ((m₂ ^ 2 / (4 * m₄)) * (m₂ / 4) ^ r) ≤
      ∫ z : Fin m → ℝ, ((∑ k, w k * z k ^ 2) + η * σ2) ^ r ∂(Measure.pi fun _ : Fin m ↦ ν) := by
  intro m₂ m₄ r
  have hr_pos : 0 < r := by simp only [r]; linarith
  have hν2 : Integrable (fun t : ℝ ↦ t ^ 2) ν :=
    integrable_even_pow_of_rpow (k := 1) (by push_cast; linarith) hνp
  have hν4 : Integrable (fun t : ℝ ↦ t ^ 4) ν :=
    integrable_even_pow_of_rpow (k := 2) (by push_cast; linarith) hνp
  have hm₂ : 0 < m₂ := integral_even_pow_pos_of_Iic_zero hpos (k := 1) hν2
  have hm₄ : 0 < m₄ := integral_even_pow_pos_of_Iic_zero hpos (k := 2) hν4
  set μm : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ ν
  set S : (Fin m → ℝ) → ℝ := fun z ↦ ∑ k, w k * z k ^ 2
  have hS_meas : Measurable S :=
    Finset.measurable_sum _ fun k _ ↦ measurable_const.mul ((measurable_pi_apply k).pow_const 2)
  have hS_nn : ∀ z, 0 ≤ S z := fun z ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (sq_nonneg _)
  have hint_Sp : Integrable (fun z ↦ S z ^ (p / 2)) μm :=
    integrable_rpow_sum_sq_pi (by linarith) hνp w hw
  have hint : Integrable (fun z ↦ (S z + η * σ2) ^ r) μm := by
    have hdom : Integrable (fun z ↦ (2 : ℝ) ^ r * (1 + S z ^ (p / 2) + (η * σ2) ^ r)) μm :=
      (((integrable_const (1 : ℝ)).add hint_Sp).add (integrable_const _)).const_mul _
    refine hdom.mono' ((hS_meas.add_const _).pow_const r).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    have hnn : 0 ≤ S z + η * σ2 := by linarith [hS_nn z, mul_pos hη hσ]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn r)]
    set M := max (S z) (η * σ2)
    have hpow := Real.rpow_le_rpow hnn
      (by linarith [le_max_left (S z) (η * σ2), le_max_right (S z) (η * σ2)] :
        S z + η * σ2 ≤ 2 * M) hr_pos.le
    rw [Real.mul_rpow zero_le_two ((hS_nn z).trans (le_max_left _ _))] at hpow
    refine hpow.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two r))
    rcases le_total (S z) (η * σ2) with hle | hle
    · simp only [max_eq_right hle]; linarith [Real.rpow_nonneg (hS_nn z) (p / 2)]
    · simp only [max_eq_left hle]
      have hSr : S z ^ r ≤ 1 + S z ^ (p / 2) := by
        simpa only [abs_of_nonneg (hS_nn z)] using
          rpow_abs_le_one_add_rpow_abs hr_pos.le (by simp only [r]; linarith) (S z)
      linarith [Real.rpow_nonneg (mul_pos hη hσ).le r]
  refine ⟨hint, ?_⟩
  by_cases hσhalf : 1 / 2 ≤ σ2
  · refine (min_le_left _ _).trans ?_
    rw [← show ∫ _ : Fin m → ℝ, (η / 2) ^ r ∂μm = (η / 2) ^ r by simp]
    exact integral_mono (integrable_const _) hint fun z ↦
      Real.rpow_le_rpow (by positivity) (by nlinarith [hS_nn z]) hr_pos.le
  · refine (min_le_right _ _).trans ?_
    have hsum_w : ∑ k, w k = 1 - σ2 := by linarith
    have hS_mean : ∫ z, S z ∂μm = (1 - σ2) * m₂ := by rw [integral_sum_sq_pi hν2 w, hsum_w]
    have hcoord4 : ∀ k : Fin m, Integrable (fun z : Fin m → ℝ ↦ z k ^ 4) μm := fun k ↦
      (measurePreserving_eval (fun _ : Fin m ↦ ν) k).integrable_comp_of_integrable hν4
    have hterm_int (k l : Fin m) :
        Integrable (fun z : Fin m → ℝ ↦ (w k * w l) * ((z k ^ 4 + z l ^ 4) / 2)) μm :=
      (((hcoord4 k).add (hcoord4 l)).div_const 2).const_mul _
    have hg_int : Integrable (fun z : Fin m → ℝ ↦
        ∑ k : Fin m, ∑ l : Fin m, (w k * w l) * ((z k ^ 4 + z l ^ 4) / 2)) μm :=
      integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hterm_int k l
    have hS2_le_g : ∀ z : Fin m → ℝ, S z ^ 2 ≤
        ∑ k : Fin m, ∑ l : Fin m, (w k * w l) * ((z k ^ 4 + z l ^ 4) / 2) := fun z ↦ by
      have hexp : S z ^ 2 = ∑ k : Fin m, ∑ l : Fin m, (w k * w l) * (z k ^ 2 * z l ^ 2) := by
        simp only [S, sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hexp]
      refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (z k ^ 2 - z l ^ 2)])
          (mul_nonneg (hw k) (hw l))
    have hS2_int : Integrable (fun z ↦ S z ^ 2) μm :=
      hg_int.mono' (hS_meas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hS2_le_g z)
    have hS2_ub : ∫ z, S z ^ 2 ∂μm ≤ (1 - σ2) ^ 2 * m₄ := by
      have h1 := integral_mono hS2_int hg_int hS2_le_g
      have houter : ∫ z, ∑ k : Fin m, ∑ l : Fin m, (w k * w l) * ((z k ^ 4 + z l ^ 4) / 2) ∂μm =
          ∑ k : Fin m, ∫ z, ∑ l : Fin m, (w k * w l) * ((z k ^ 4 + z l ^ 4) / 2) ∂μm :=
        integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hterm_int k l
      have hinner (k : Fin m) :
          ∫ z, ∑ l : Fin m, (w k * w l) * ((z k ^ 4 + z l ^ 4) / 2) ∂μm =
            w k * (∑ l : Fin m, w l) * m₄ := by
        have hlin : ∫ z, ∑ l : Fin m, (w k * w l) * ((z k ^ 4 + z l ^ 4) / 2) ∂μm =
            ∑ l : Fin m, ∫ z, (w k * w l) * ((z k ^ 4 + z l ^ 4) / 2) ∂μm :=
          integral_finsetSum _ fun l _ ↦ hterm_int k l
        rw [hlin]
        have hkl (l : Fin m) :
            ∫ z, (w k * w l) * ((z k ^ 4 + z l ^ 4) / 2) ∂μm = (w k * w l) * m₄ := by
          rw [integral_const_mul, integral_div, integral_add (hcoord4 k) (hcoord4 l),
            integral_eval_pow_pi k 4, integral_eval_pow_pi l 4]; ring
        simp_rw [hkl, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [houter] at h1; simp_rw [hinner, ← Finset.sum_mul, hsum_w] at h1; linarith
    have hS_Lp : MemLp S (ENNReal.ofReal 2) μm := by
      rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num]
      exact (memLp_two_iff_integrable_sq hS_meas.aestronglyMeasurable).mpr hS2_int
    have hpz := rpow_one_sub_mul_integral_le_measureReal_ge_rpow_mul_integral_rpow
      (μ := μm) one_lt_two hS_meas (ae_of_all _ hS_nn) hS_Lp
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) ≤ 1 by norm_num)
    simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, hS_mean] at hpz
    set E : Set (Fin m → ℝ) := {z | (1 / 2) * ((1 - σ2) * m₂) ≤ S z}
    have hE_meas : MeasurableSet E := measurableSet_le measurable_const hS_meas
    have hE_prob : m₂ ^ 2 / (4 * m₄) ≤ μm.real E := by
      have h1 : (1 / 4 : ℝ) * ((1 - σ2) * m₂) ^ 2 ≤ μm.real E * ((1 - σ2) ^ 2 * m₄) := by
        have := mul_le_mul_of_nonneg_left hS2_ub (measureReal_nonneg (μ := μm) (s := E))
        linarith
      rw [div_le_iff₀ (by positivity)]
      have hpos_sq : 0 < (1 - σ2) ^ 2 := sq_pos_of_pos (by linarith)
      have hfac : (1 - σ2) ^ 2 * m₂ ^ 2 ≤ (1 - σ2) ^ 2 * (μm.real E * (4 * m₄)) := by linarith
      exact le_of_mul_le_mul_left hfac hpos_sq
    have hmono_on : ∀ z ∈ E, (m₂ / 4) ^ r ≤ (S z + η * σ2) ^ r := fun z hz ↦
      Real.rpow_le_rpow (by positivity)
        (by nlinarith [show (1 / 2) * ((1 - σ2) * m₂) ≤ S z from hz, mul_pos hη hσ]) hr_pos.le
    have h1 := setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
      hint.integrableOn hE_meas hmono_on
    have h2 := setIntegral_le_integral (s := E) hint
      (ae_of_all _ fun z ↦ Real.rpow_nonneg (by linarith [hS_nn z, mul_pos hη hσ]) r)
    rw [setIntegral_const, smul_eq_mul] at h1
    exact (mul_le_mul_of_nonneg_right hE_prob (Real.rpow_nonneg (by positivity) r)).trans
      (h1.trans h2)

/-- **Quantitative Schur stability for non-Gaussian scale mixtures (`0 < p < 2`)**
(`thm:gmix-schur-stability`): for any non-Gaussian square-integrable Gaussian scale mixture `μ`
and any `0 < p < 2`, there exists `κ > 0` depending only on `μ` and `p` such that for all `n`,
all i.i.d. `X₁, ..., Xₙ ∼ μ`, and all `a, b : Fin n → ℝ` with `∑ aᵢ^2 = 1` and
`(b₁^2, ..., bₙ^2) ≺ (a₁^2, ..., aₙ^2)`,
`κ * (∑ aᵢ^4 - ∑ bᵢ^4) ≤ E |∑ bᵢ Xᵢ|^p - E |∑ aᵢ Xᵢ|^p`. -/
theorem exists_gaussianMixture_schur_stability_lt_two {μ : Measure ℝ}
    (hμ : IsGaussianMixture μ)
    (hng : ¬ ∃ (m : ℝ) (v : ℝ≥0), μ = gaussianReal m v)
    (hsq : Integrable (fun x : ℝ ↦ x ^ 2) μ)
    {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) :
    ∃ κ > 0, ∀ {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {X : Fin n → Ω → ℝ},
      iIndepFun X P → (∀ i, HasLaw (X i) μ P) →
      ∀ {a b : Fin n → ℝ},
        ∑ i, a i ^ 2 = 1 →
        TauCeti.MajorizedBy (fun i ↦ b i ^ 2) (fun i ↦ a i ^ 2) →
        κ * (∑ i, a i ^ 4 - ∑ i, b i ^ 4) ≤
          (∫ ω, |∑ i, b i * X i ω| ^ p ∂P) - (∫ ω, |∑ i, a i * X i ω| ^ p ∂P) := by
  obtain ⟨ν, hprob, hpos, rfl⟩ := hμ
  have hnd : ¬ ∃ c : ℝ, ν = Measure.dirac c := fun h ↦
    hng ((gaussianScaleMixture_eq_gaussianReal_iff hpos).mpr h)
  have hν2_abs : Integrable (fun t : ℝ ↦ |t| ^ (2 : ℝ)) ν :=
    (integrable_rpow_abs_gaussianScaleMixture_iff zero_le_two).mp
      (by simpa [Real.rpow_two, sq_abs] using hsq)
  have hν2 : Integrable (fun t : ℝ ↦ t ^ 2) ν := by simpa [Real.rpow_two, sq_abs] using hν2_abs
  have hνp : Integrable (fun t : ℝ ↦ |t| ^ p) ν :=
    integrable_rpow_abs_of_le hp0.le hp2.le hν2_abs
  set C₂ : ℝ := p / 2 * (1 - p / 2)
  have hC₂ : 0 < C₂ := by simp only [C₂]; nlinarith
  have hφ''_nn : ∀ x > 0, 0 ≤ C₂ * x ^ (p / 2 - 2) := fun _ hx ↦
    mul_nonneg hC₂.le (Real.rpow_nonneg hx.le _)
  obtain ⟨c, η, hc, hη, htwo⟩ := twoVar_stability_weights hpos hnd
    (φ := fun x ↦ -(x ^ (p / 2)))
    (φ' := fun x ↦ -((p / 2) * x ^ (p / 2 - 1)))
    (φ'' := fun x ↦ C₂ * x ^ (p / 2 - 2))
    (fun _ hx ↦ hasDerivAt_neg_rpow_half p hx)
    (fun _ hx ↦ hasDerivAt_neg_rpow_half_deriv p hx)
    hφ''_nn (Or.inl (antitoneOn_const_mul_rpow_Ioi hC₂.le (by linarith)))
  set m₂ : ℝ := ∫ t, t ^ 2 ∂ν
  have hm₂ : 0 < m₂ := integral_even_pow_pos_of_Iic_zero hpos (k := 1) hν2
  set B : ℝ := C₂ * ((1 / 2 : ℝ) * (2 * m₂ + η) ^ (p / 2 - 2))
  have hB : 0 < B := mul_pos hC₂ (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) _))
  refine ⟨stdGaussianAbsMoment p * (c * B),
    mul_pos (stdGaussianAbsMoment_pos hp0.le) (mul_pos hc hB),
    fun {n Ω _ P _ X} hindep hlaw {a b} ha hmaj ↦ ?_⟩
  rw [integral_rpow_abs_sum_mul_gaussianScaleMixture hindep hlaw a hp0.le,
    integral_rpow_abs_sum_mul_gaussianScaleMixture hindep hlaw b hp0.le, ← mul_sub, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (stdGaussianAbsMoment_pos hp0.le).le
  have hstab := schur_chain_pi (ν := ν) (φ := fun x ↦ -(x ^ (p / 2)))
    (ψ := fun x ↦ C₂ * x ^ (p / 2 - 2)) (c := c) (η := η) (B := B) hc.le htwo
    (fun u hu ↦ (integrable_rpow_sum_sq_pi hp0.le hνp u hu).neg)
    (fun hu₁ hu₂ hs ↦ (integrable_rpow_twoVar_add hp0.le hνp hu₁ hu₂ hs).neg)
    (fun i ↦ sq_nonneg (a i)) hmaj
    (fun {m} w {σ2} hw hσ hsum ↦ by
      obtain ⟨hint_r, hlb_r⟩ := lower_bound_rpow_nonpos hpos hν2 hη (by linarith : p / 2 - 2 ≤ 0)
        w hw hσ (hsum.trans ha)
      exact ⟨hint_r.const_mul C₂, by
        rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hlb_r hC₂.le⟩)
  simp only [integral_neg, show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 by intro x; ring] at hstab
  linarith

/-- **Quantitative Schur stability for non-Gaussian scale mixtures (`2 < p < ∞`)**
(`thm:gmix-schur-stability`): for any non-Gaussian scale mixture `μ` with finite `p`-th absolute
moment (`2 < p`), there exists `κ > 0` depending only on `μ` and `p` such that for all `n`, all
i.i.d. `X₁, ..., Xₙ ∼ μ`, and all `a, b : Fin n → ℝ` with `∑ aᵢ^2 = 1` and
`(b₁^2, ..., bₙ^2) ≺ (a₁^2, ..., aₙ^2)`,
`κ * (∑ aᵢ^4 - ∑ bᵢ^4) ≤ E |∑ aᵢ Xᵢ|^p - E |∑ bᵢ Xᵢ|^p`. -/
theorem exists_gaussianMixture_schur_stability_two_lt {μ : Measure ℝ}
    (hμ : IsGaussianMixture μ)
    (hng : ¬ ∃ (m : ℝ) (v : ℝ≥0), μ = gaussianReal m v)
    {p : ℝ} (hp2 : 2 < p) (hp_int : Integrable (fun x : ℝ ↦ |x| ^ p) μ) :
    ∃ κ > 0, ∀ {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {X : Fin n → Ω → ℝ},
      iIndepFun X P → (∀ i, HasLaw (X i) μ P) →
      ∀ {a b : Fin n → ℝ},
        ∑ i, a i ^ 2 = 1 →
        TauCeti.MajorizedBy (fun i ↦ b i ^ 2) (fun i ↦ a i ^ 2) →
        κ * (∑ i, a i ^ 4 - ∑ i, b i ^ 4) ≤
          (∫ ω, |∑ i, a i * X i ω| ^ p ∂P) - (∫ ω, |∑ i, b i * X i ω| ^ p ∂P) := by
  obtain ⟨ν, hprob, hpos, rfl⟩ := hμ
  have hp0 : 0 < p := by linarith
  have hnd : ¬ ∃ c : ℝ, ν = Measure.dirac c := fun h ↦
    hng ((gaussianScaleMixture_eq_gaussianReal_iff hpos).mpr h)
  have hνp : Integrable (fun t : ℝ ↦ |t| ^ p) ν :=
    (integrable_rpow_abs_gaussianScaleMixture_iff hp0.le).mp hp_int
  have hν2 : Integrable (fun t : ℝ ↦ t ^ 2) ν :=
    integrable_even_pow_of_rpow (k := 1) (by push_cast; linarith) hνp
  set C₂ : ℝ := p / 2 * (p / 2 - 1)
  have hC₂ : 0 < C₂ := by simp only [C₂]; nlinarith
  have hφ''_nn : ∀ x > 0, 0 ≤ C₂ * x ^ (p / 2 - 2) := fun _ hx ↦
    mul_nonneg hC₂.le (Real.rpow_nonneg hx.le _)
  have hφ''_mono : AntitoneOn (fun x : ℝ ↦ C₂ * x ^ (p / 2 - 2)) (Ioi 0) ∨
      MonotoneOn (fun x : ℝ ↦ C₂ * x ^ (p / 2 - 2)) (Ioi 0) := by
    rcases le_or_gt p 4 with hp4 | hp4
    · exact Or.inl (antitoneOn_const_mul_rpow_Ioi hC₂.le (by linarith))
    · exact Or.inr (monotoneOn_const_mul_rpow_Ioi hC₂.le (by linarith))
  obtain ⟨c, η, hc, hη, htwo⟩ := twoVar_stability_weights hpos hnd
    (φ := fun x ↦ x ^ (p / 2))
    (φ' := fun x ↦ (p / 2) * x ^ (p / 2 - 1))
    (φ'' := fun x ↦ C₂ * x ^ (p / 2 - 2))
    (fun _ hx ↦ hasDerivAt_rpow_half p hx)
    (fun _ hx ↦ hasDerivAt_rpow_half_deriv p hx)
    hφ''_nn hφ''_mono
  have hexists_B : ∃ B > 0, ∀ {m : ℕ} (w : Fin m → ℝ) {σ2 : ℝ},
      (∀ k, 0 ≤ w k) → 0 < σ2 → (∑ k, w k) + σ2 = 1 →
      Integrable (fun z : Fin m → ℝ ↦ C₂ * ((∑ k, w k * z k ^ 2) + η * σ2) ^ (p / 2 - 2))
        (Measure.pi fun _ : Fin m ↦ ν) ∧
      B ≤ ∫ z : Fin m → ℝ, C₂ * ((∑ k, w k * z k ^ 2) + η * σ2) ^ (p / 2 - 2)
        ∂(Measure.pi fun _ : Fin m ↦ ν) := by
    rcases le_or_gt p 4 with hp4 | hp4
    · set m₂ : ℝ := ∫ t, t ^ 2 ∂ν
      have hm₂ : 0 < m₂ := integral_even_pow_pos_of_Iic_zero hpos (k := 1) hν2
      refine ⟨C₂ * ((1 / 2 : ℝ) * (2 * m₂ + η) ^ (p / 2 - 2)),
        mul_pos hC₂ (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)),
        fun {m} w {σ2} hw hσ hsum ↦ ?_⟩
      obtain ⟨hint_r, hlb_r⟩ :=
        lower_bound_rpow_nonpos hpos hν2 hη (by linarith : p / 2 - 2 ≤ 0) w hw hσ hsum
      exact ⟨hint_r.const_mul C₂, by
        rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hlb_r hC₂.le⟩
    · set m₂ : ℝ := ∫ t, t ^ 2 ∂ν
      set m₄ : ℝ := ∫ t, t ^ 4 ∂ν
      have hm₂ : 0 < m₂ := integral_even_pow_pos_of_Iic_zero hpos (k := 1) hν2
      have hm₄ : 0 < m₄ := integral_even_pow_pos_of_Iic_zero hpos (k := 2)
        (integrable_even_pow_of_rpow (k := 2) (by push_cast; linarith) hνp)
      refine ⟨C₂ * min ((η / 2) ^ (p / 2 - 2)) ((m₂ ^ 2 / (4 * m₄)) * (m₂ / 4) ^ (p / 2 - 2)),
        mul_pos hC₂ (lt_min (Real.rpow_pos_of_pos (by positivity) _)
          (mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _))),
        fun {m} w {σ2} hw hσ hsum ↦ ?_⟩
      obtain ⟨hint_r, hlb_r⟩ := lower_bound_rpow_pos hpos hp4 hνp hη w hw hσ hsum
      exact ⟨hint_r.const_mul C₂, by
        rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hlb_r hC₂.le⟩
  obtain ⟨B, hB, hφ''_lb⟩ := hexists_B
  refine ⟨stdGaussianAbsMoment p * (c * B),
    mul_pos (stdGaussianAbsMoment_pos hp0.le) (mul_pos hc hB),
    fun {n Ω _ P _ X} hindep hlaw {a b} ha hmaj ↦ ?_⟩
  rw [integral_rpow_abs_sum_mul_gaussianScaleMixture hindep hlaw a hp0.le,
    integral_rpow_abs_sum_mul_gaussianScaleMixture hindep hlaw b hp0.le, ← mul_sub, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (stdGaussianAbsMoment_pos hp0.le).le
  have hstab := schur_chain_pi (ν := ν) (φ := fun x ↦ x ^ (p / 2))
    (ψ := fun x ↦ C₂ * x ^ (p / 2 - 2)) (c := c) (η := η) (B := B) hc.le htwo
    (fun u hu ↦ integrable_rpow_sum_sq_pi hp0.le hνp u hu)
    (fun hu₁ hu₂ hs ↦ integrable_rpow_twoVar_add hp0.le hνp hu₁ hu₂ hs)
    (fun i ↦ sq_nonneg (a i)) hmaj (fun {m} w {σ2} hw hσ hsum ↦ hφ''_lb w hw hσ (hsum.trans ha))
  simpa only [show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 by intro x; ring] using hstab

end SchurStability

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete two-point scale probability measure `½ δ₁ + ½ δ₂` supported on `{1, 2} ⊂ (0, ∞)`. -/
noncomputable def twoPointScaleMeasure : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (2 : ℝ)

lemma twoPointScaleMeasure_def :
    twoPointScaleMeasure =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (2 : ℝ) := rfl

instance isProbabilityMeasure_twoPointScaleMeasure : IsProbabilityMeasure twoPointScaleMeasure where
  measure_univ := by rw [twoPointScaleMeasure_def]; simp [ENNReal.inv_two_add_inv_two]

@[simp]
lemma twoPointScaleMeasure_Iic_zero : twoPointScaleMeasure (Iic 0) = 0 := by
  rw [twoPointScaleMeasure_def]; simp [Measure.dirac_apply' _ measurableSet_Iic]

/-- Positive non-vacuity witness: `gaussianScaleMixture twoPointScaleMeasure` is a Gaussian scale
mixture. -/
theorem isGaussianMixture_twoPointScale :
    IsGaussianMixture (gaussianScaleMixture twoPointScaleMeasure) :=
  ⟨twoPointScaleMeasure, inferInstance, twoPointScaleMeasure_Iic_zero, rfl⟩

/-- Non-Gaussianity witness: `gaussianScaleMixture twoPointScaleMeasure` is not a Gaussian
distribution, providing an active concrete witness for quantitative Schur stability. -/
theorem not_isGaussian_twoPointScale :
    ¬ ∃ (m : ℝ) (v : ℝ≥0), gaussianScaleMixture twoPointScaleMeasure = gaussianReal m v := by
  rw [gaussianScaleMixture_eq_gaussianReal_iff twoPointScaleMeasure_Iic_zero]
  rintro ⟨c, hc⟩
  have h1 : twoPointScaleMeasure {(1 : ℝ)} = 2⁻¹ := by rw [twoPointScaleMeasure_def]; simp
  have h2 : twoPointScaleMeasure {(2 : ℝ)} = 2⁻¹ := by rw [twoPointScaleMeasure_def]; simp
  have hc1 : c = 1 := by
    by_contra hne
    rw [hc, Measure.dirac_apply' c (measurableSet_singleton 1)] at h1
    simp [Set.indicator_of_notMem (show c ∉ ({(1 : ℝ)} : Set ℝ) from hne)] at h1
    exact absurd h1.symm (by norm_num)
  have hc2 : c = 2 := by
    by_contra hne
    rw [hc, Measure.dirac_apply' c (measurableSet_singleton 2)] at h2
    simp [Set.indicator_of_notMem (show c ∉ ({(2 : ℝ)} : Set ℝ) from hne)] at h2
    exact absurd h2.symm (by norm_num)
  linarith

/-- Negative non-vacuity witness: the Dirac point mass at `0` is not a Gaussian scale mixture
because every Gaussian scale mixture is atomless. -/
theorem not_isGaussianMixture_dirac_zero : ¬ IsGaussianMixture (Measure.dirac (0 : ℝ)) := by
  intro h
  have hnull : NullSingletonClass (Measure.dirac (0 : ℝ)) :=
    nullSingletonClass_of_isGaussianMixture h
  have h0 : Measure.dirac (0 : ℝ) {(0 : ℝ)} = 0 := hnull.measure_singleton 0
  rw [Measure.dirac_apply' _ (measurableSet_singleton 0), Set.indicator_of_mem rfl] at h0
  exact one_ne_zero h0

private lemma pi_dirac_eq_dirac {n : ℕ} (c : ℝ) :
    (Measure.pi fun _ : Fin n ↦ Measure.dirac c) = Measure.dirac (fun _ : Fin n ↦ c) := by
  refine Measure.pi_eq (μ := fun _ : Fin n ↦ Measure.dirac c) fun s hs ↦ ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  by_cases hmem : (fun _ : Fin n ↦ c) ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem hmem, Pi.one_apply]
    refine (Finset.prod_eq_one fun i _ ↦ ?_).symm
    rw [Measure.dirac_apply' c (hs i), Set.indicator_of_mem (hmem i (Set.mem_univ i)), Pi.one_apply]
  · rw [Set.indicator_of_notMem hmem]
    simp only [Set.mem_univ_pi, not_forall] at hmem
    obtain ⟨i, hi⟩ := hmem
    refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
    rw [Measure.dirac_apply' c (hs i), Set.indicator_of_notMem hi]

/-- Sharpness witness for the non-Gaussianity hypothesis: for i.i.d. centered Gaussians
`X₁, ..., Xₙ ∼ N(0, v)`, any two weight vectors `a, b` with equal Euclidean norm have identically
zero Schur gap `E |∑ aᵢ Xᵢ|^p - E |∑ bᵢ Xᵢ|^p = 0`, even when `∑ aᵢ^4 > ∑ bᵢ^4`. -/
theorem gaussianReal_schur_gap_eq_zero {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {v : ℝ≥0} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 v) P)
    {p : ℝ} (hp : 0 ≤ p) {a b : Fin n → ℝ} (hsum : ∑ i, a i ^ 2 = ∑ i, b i ^ 2) :
    (∫ ω, |∑ i, a i * X i ω| ^ p ∂P) - (∫ ω, |∑ i, b i * X i ω| ^ p ∂P) = 0 := by
  have hmix : gaussianReal 0 v = gaussianScaleMixture (Measure.dirac (Real.sqrt (v : ℝ))) := by
    rw [gaussianScaleMixture_dirac]
    congr 1; ext; simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
  have hlaw' : ∀ i, HasLaw (X i) (gaussianScaleMixture (Measure.dirac (Real.sqrt (v : ℝ)))) P :=
    fun i ↦ hmix ▸ hlaw i
  rw [integral_rpow_abs_sum_mul_gaussianScaleMixture hindep hlaw' a hp,
    integral_rpow_abs_sum_mul_gaussianScaleMixture hindep hlaw' b hp,
    pi_dirac_eq_dirac, integral_dirac, integral_dirac]
  have hfact (c : Fin n → ℝ) :
      ∑ i, c i ^ 2 * (Real.sqrt (v : ℝ)) ^ 2 = (∑ i, c i ^ 2) * (v : ℝ) := by
    rw [Real.sq_sqrt (NNReal.coe_nonneg v), Finset.sum_mul]
  rw [hfact a, hfact b, hsum, sub_self]

end Witnesses

end ProbabilityTheory
