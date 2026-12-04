/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import PaperLib.Dynamics.DifferenceEquation.Stability

import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Jury–Cheng Quadratic Root Classification and Planar Discrete Linear Stability

This module develops the Jury–Cheng unit-circle root classification for real monic quadratic
polynomials $F(\lambda) = \lambda^2 + B\lambda + C$, the eigenvalue-modulus stability
classification for $2 \times 2$ real matrices, and local asymptotic stability of attracting
hyperbolic fixed points of Fréchet differentiable planar maps $\mathbb{R}^2 \to \mathbb{R}^2$
using the canonical stability predicates from `PaperLib.Dynamics.DifferenceEquation.Stability`.
All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `Dynamics.IsRealQuadRoots`: Vieta characterization of a complex root pair of a real monic
  quadratic polynomial $\lambda^2 + B\lambda + C$.
* `Dynamics.IsMatrixAttracting`, `Dynamics.IsMatrixRepelling`, `Dynamics.IsMatrixSaddle`,
  `Dynamics.IsMatrixNonhyperbolic`: eigenvalue-modulus stability classes for $2 \times 2$ real
  matrices.
* `Dynamics.finTwoMatrixCLM`: continuous linear map on `ℝ × ℝ` induced by a $2 \times 2$ real
  matrix.

## Main results

* `Dynamics.exists_isRealQuadRoots`, `Dynamics.isRealQuadRoots_iff_factor`,
  `Dynamics.IsRealQuadRoots.one_sub_mul_one_sub`, `Dynamics.IsRealQuadRoots.one_add_mul_one_add`:
  existence, factorization, and boundary evaluations at $\pm 1$.
* `Dynamics.isRealQuadRoots_norm_lt_one_iff`, `Dynamics.isRealQuadRoots_eq_neg_one_and_ne_iff`,
  `Dynamics.isRealQuadRoots_saddle_iff`, `Dynamics.isRealQuadRoots_one_lt_norm_iff`,
  `Dynamics.isRealQuadRoots_conj_norm_one_iff`, `Dynamics.isRealQuadRoots_both_neg_one_iff`,
  `Dynamics.isRealQuadRoots_root_one_other`, `Dynamics.isRealQuadRoots_norm_snd_lt_one_iff`,
  `Dynamics.isRealQuadRoots_norm_snd_eq_one_iff`, `Dynamics.isRealQuadRoots_one_lt_norm_snd_iff`,
  `Dynamics.isRealQuadRoots_of_eval_one_neg`: complete Jury–Cheng unit-circle root
  classification.
* `Dynamics.isMatrixAttracting_iff`, `Dynamics.isMatrixRepelling_iff`,
  `Dynamics.isMatrixSaddle_iff`, `Dynamics.isMatrixNonhyperbolic_iff`,
  `Dynamics.isMatrix_classification_exhaustive`, `Dynamics.isRealQuadRoots_iff_aeval_charpoly`:
  trace–determinant criteria, exhaustive pairwise-disjoint classification, and characteristic
  polynomial bridge.
* `Dynamics.isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_isMatrixAttracting`,
  `Dynamics.isDiscreteLocallyAsymptoticallyStable_finTwoMatrixCLM_of_isMatrixAttracting`:
  linearized local asymptotic stability of attracting planar fixed points.

## References

* E. I. Jury, *Theory and Application of the z-Transform Method*, John Wiley & Sons, New York,
  1964.
* Y. A. Kuznetsov, *Elements of Applied Bifurcation Theory*, 3rd ed., Applied Mathematical
  Sciences, vol. 112, Springer, New York, 2004, `doi:10.1007/978-1-4757-3978-7` (Chapter 4).
* S. Elaydi, *An Introduction to Difference Equations*, 3rd ed., Undergraduate Texts in
  Mathematics, Springer, New York, 2005 (Chapter 4).
-/

public section

open Filter Matrix Polynomial Topology
open scoped ComplexConjugate

namespace Dynamics

/-! ### 1. Real Monic Quadratic Root Pairs and Vieta Relations -/

section QuadRoots

/-- The pair `(lam₁, lam₂) : ℂ × ℂ` forms the complex roots of the real monic quadratic
polynomial $\lambda^2 + B\lambda + C$, characterized by Vieta's formulas
$\lambda_1 + \lambda_2 = -B$ and $\lambda_1 \lambda_2 = C$. -/
@[expose] def IsRealQuadRoots (B C : ℝ) (lam₁ lam₂ : ℂ) : Prop :=
  lam₁ + lam₂ = -(B : ℂ) ∧ lam₁ * lam₂ = (C : ℂ)

/-- Definitional expansion of `Dynamics.IsRealQuadRoots`. -/
theorem isRealQuadRoots_def (B C : ℝ) (lam₁ lam₂ : ℂ) :
    IsRealQuadRoots B C lam₁ lam₂ = (lam₁ + lam₂ = -(B : ℂ) ∧ lam₁ * lam₂ = (C : ℂ)) := rfl

/-- Equational characterization of `Dynamics.IsRealQuadRoots`. -/
@[simp, grind =]
theorem isRealQuadRoots_iff {B C : ℝ} {lam₁ lam₂ : ℂ} :
    IsRealQuadRoots B C lam₁ lam₂ ↔ lam₁ + lam₂ = -(B : ℂ) ∧ lam₁ * lam₂ = (C : ℂ) := Iff.rfl

/-- Symmetry of the root pair in `Dynamics.IsRealQuadRoots`. -/
theorem isRealQuadRoots_symm {B C : ℝ} {lam₁ lam₂ : ℂ} (h : IsRealQuadRoots B C lam₁ lam₂) :
    IsRealQuadRoots B C lam₂ lam₁ :=
  ⟨add_comm lam₁ lam₂ ▸ h.1, mul_comm lam₁ lam₂ ▸ h.2⟩

/-- Commutativity equivalence for `Dynamics.IsRealQuadRoots`. -/
theorem isRealQuadRoots_comm {B C : ℝ} {lam₁ lam₂ : ℂ} :
    IsRealQuadRoots B C lam₁ lam₂ ↔ IsRealQuadRoots B C lam₂ lam₁ :=
  ⟨isRealQuadRoots_symm, isRealQuadRoots_symm⟩

/-- `IsRealQuadRoots B C lam₁ lam₂` holds if and only if
$z^2 + Bz + C = (z - \lambda_1)(z - \lambda_2)$ for all $z \in \mathbb{C}$. -/
theorem isRealQuadRoots_iff_factor {B C : ℝ} {lam₁ lam₂ : ℂ} :
    IsRealQuadRoots B C lam₁ lam₂ ↔
      ∀ z : ℂ, z ^ 2 + (B : ℂ) * z + (C : ℂ) = (z - lam₁) * (z - lam₂) := by
  constructor
  · rintro ⟨hsum, hprod⟩ z
    linear_combination z * hsum - hprod
  · intro hfac
    have h0 := hfac 0; have h1 := hfac 1
    exact ⟨by linear_combination h1 - h0, by linear_combination -h0⟩

/-- If `IsRealQuadRoots B C lam₁ lam₂`, then the roots of $z^2 + Bz + C = 0$ are exactly `lam₁`
and `lam₂`. -/
theorem IsRealQuadRoots.eval_eq_zero_iff {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsRealQuadRoots B C lam₁ lam₂) (z : ℂ) :
    z ^ 2 + (B : ℂ) * z + (C : ℂ) = 0 ↔ z = lam₁ ∨ z = lam₂ := by
  rw [isRealQuadRoots_iff_factor.mp h, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Any two pairs of roots of the same real monic quadratic agree up to permutation. -/
theorem IsRealQuadRoots.eq_or_eq_of_isRealQuadRoots {B C : ℝ} {lam₁ lam₂ μ₁ μ₂ : ℂ}
    (h : IsRealQuadRoots B C lam₁ lam₂) (h' : IsRealQuadRoots B C μ₁ μ₂) :
    (μ₁ = lam₁ ∧ μ₂ = lam₂) ∨ (μ₁ = lam₂ ∧ μ₂ = lam₁) := by
  have hmem : μ₁ = lam₁ ∨ μ₁ = lam₂ := by
    rw [← h.eval_eq_zero_iff, isRealQuadRoots_iff_factor.mp h' μ₁]; simp
  rcases hmem with rfl | rfl
  · exact Or.inl ⟨rfl, by linear_combination h'.1 - h.1⟩
  · exact Or.inr ⟨rfl, by linear_combination h'.1 - h.1⟩

/-- Every real monic quadratic polynomial $\lambda^2 + B\lambda + C$ admits a pair of complex
roots. -/
theorem exists_isRealQuadRoots (B C : ℝ) :
    ∃ lam₁ lam₂ : ℂ, IsRealQuadRoots B C lam₁ lam₂ := by
  by_cases hdisc : 0 ≤ B ^ 2 - 4 * C
  · set s : ℝ := Real.sqrt (B ^ 2 - 4 * C)
    have hs : (s : ℂ) ^ 2 = (B : ℂ) ^ 2 - 4 * C := by exact_mod_cast Real.sq_sqrt hdisc
    refine ⟨((-B + s) / 2 : ℝ), ((-B - s) / 2 : ℝ), ?_⟩
    rw [isRealQuadRoots_iff]; constructor <;> push_cast
    · ring
    · linear_combination -(1 / 4 : ℂ) * hs
  · have hneg : 0 < 4 * C - B ^ 2 := by linarith
    set y : ℝ := Real.sqrt (4 * C - B ^ 2) / 2
    have hy : y ^ 2 = C - B ^ 2 / 4 := by dsimp only [y]; rw [div_pow, Real.sq_sqrt hneg.le]; ring
    refine ⟨⟨-B / 2, y⟩, ⟨-B / 2, -y⟩, ?_⟩
    rw [isRealQuadRoots_iff]
    constructor <;> apply Complex.ext <;> [simp; simp; simp; simp] <;> linarith

/-- Vieta evaluation of $(1 - \lambda_1)(1 - \lambda_2) = 1 + B + C$. -/
theorem IsRealQuadRoots.one_sub_mul_one_sub {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsRealQuadRoots B C lam₁ lam₂) :
    (1 - lam₁) * (1 - lam₂) = ((1 + B + C : ℝ) : ℂ) := by
  push_cast; linear_combination -h.1 + h.2

/-- Vieta evaluation of $(1 + \lambda_1)(1 + \lambda_2) = 1 - B + C$. -/
theorem IsRealQuadRoots.one_add_mul_one_add {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsRealQuadRoots B C lam₁ lam₂) :
    (1 + lam₁) * (1 + lam₂) = ((1 - B + C : ℝ) : ℂ) := by
  push_cast; linear_combination h.1 + h.2

/-- If a root `lam₁` of a real monic quadratic is non-real, then `lam₂` is its complex conjugate
`starRingEnd ℂ lam₁`. -/
theorem IsRealQuadRoots.conj_snd_of_im_ne_zero {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsRealQuadRoots B C lam₁ lam₂) (him : lam₁.im ≠ 0) :
    lam₂ = starRingEnd ℂ lam₁ := by
  have hconj_eval : (starRingEnd ℂ lam₁) ^ 2 + (B : ℂ) * starRingEnd ℂ lam₁ + (C : ℂ) = 0 := by
    have h1 := (h.eval_eq_zero_iff lam₁).mpr (Or.inl rfl)
    simpa [map_add, map_mul, map_pow, Complex.conj_ofReal] using congrArg (starRingEnd ℂ) h1
  rcases (h.eval_eq_zero_iff (starRingEnd ℂ lam₁)).mp hconj_eval with hsame | hother
  · exfalso; have him_eq := congrArg Complex.im hsame; simp at him_eq; exact him (by linarith)
  · exact hother.symm

/-- For roots of a real monic quadratic, one root is real if and only if the other is. -/
theorem IsRealQuadRoots.im_eq_zero_iff {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsRealQuadRoots B C lam₁ lam₂) :
    lam₁.im = 0 ↔ lam₂.im = 0 := by
  have him := congrArg Complex.im h.1
  simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, neg_zero] at him
  constructor <;> intro h0 <;> linarith

end QuadRoots

/-! ### 2. Jury–Cheng Unit-Circle Root Classification -/

section JuryCheng

private lemma isRealQuadRoots_nonreal_relations {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsRealQuadRoots B C lam₁ lam₂) (him : lam₁.im ≠ 0) :
    lam₂ = starRingEnd ℂ lam₁ ∧ ‖lam₁‖ = ‖lam₂‖ ∧ ‖lam₁‖ ^ 2 = C ∧ B = -2 * lam₁.re ∧
    0 < 1 + B + C ∧ 0 < 1 - B + C := by
  have hconj := h.conj_snd_of_im_ne_zero him
  have hnorm_eq : ‖lam₂‖ = ‖lam₁‖ := by rw [hconj, Complex.norm_conj]
  have hprod_re : ‖lam₁‖ ^ 2 = C := by
    have h2 := congrArg Complex.re h.2
    rw [hconj, Complex.mul_conj] at h2
    simp only [Complex.ofReal_re, Complex.normSq_eq_norm_sq] at h2
    exact h2
  have hsum_re : B = -2 * lam₁.re := by
    have h1 := congrArg Complex.re h.1
    rw [hconj] at h1; simp at h1; linarith
  have hF1 : 0 < 1 + B + C := by
    have hne : (1 - lam₁) ≠ 0 := fun hz ↦ him (by
      have := congrArg Complex.im hz; simp at this; linarith)
    have hre := congrArg Complex.re h.one_sub_mul_one_sub
    rw [hconj, show (1 - starRingEnd ℂ lam₁) = starRingEnd ℂ (1 - lam₁) by simp,
      Complex.mul_conj] at hre
    simp only [Complex.ofReal_re, Complex.normSq_eq_norm_sq] at hre
    have hsq : 0 < ‖1 - lam₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    linarith
  have hFm1 : 0 < 1 - B + C := by
    have hne : (1 + lam₁) ≠ 0 := fun hz ↦ him (by
      have := congrArg Complex.im hz; simp at this; linarith)
    have hre := congrArg Complex.re h.one_add_mul_one_add
    rw [hconj, show (1 + starRingEnd ℂ lam₁) = starRingEnd ℂ (1 + lam₁) by simp,
      Complex.mul_conj] at hre
    simp only [Complex.ofReal_re, Complex.normSq_eq_norm_sq] at hre
    have hsq : 0 < ‖1 + lam₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    linarith
  exact ⟨hconj, hnorm_eq.symm, hprod_re, hsum_re, hF1, hFm1⟩

private lemma isRealQuadRoots_real_relations {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsRealQuadRoots B C lam₁ lam₂) (him : lam₁.im = 0) :
    lam₁ = (lam₁.re : ℂ) ∧ lam₂ = (lam₂.re : ℂ) ∧ ‖lam₁‖ = |lam₁.re| ∧ ‖lam₂‖ = |lam₂.re| ∧
    lam₁.re + lam₂.re = -B ∧ lam₁.re * lam₂.re = C ∧
    (1 - lam₁.re) * (1 - lam₂.re) = 1 + B + C ∧
    (1 + lam₁.re) * (1 + lam₂.re) = 1 - B + C := by
  have him2 : lam₂.im = 0 := h.im_eq_zero_iff.mp him
  have hc1 : lam₁ = (lam₁.re : ℂ) := Complex.ext rfl (by simp [him])
  have hc2 : lam₂ = (lam₂.re : ℂ) := Complex.ext rfl (by simp [him2])
  have hn1 : ‖lam₁‖ = |lam₁.re| := by
    conv_lhs => rw [hc1]
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hn2 : ‖lam₂‖ = |lam₂.re| := by
    conv_lhs => rw [hc2]
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hsum : lam₁.re + lam₂.re = -B := by simpa using congrArg Complex.re h.1
  have hprod : lam₁.re * lam₂.re = C := by
    simpa [him, him2] using congrArg Complex.re h.2
  refine ⟨hc1, hc2, hn1, hn2, hsum, hprod, ?_, ?_⟩ <;> linarith

/-- **Jury–Cheng criterion (i.1)**: assuming $1 + B + C > 0$, both roots lie strictly inside the
open unit disk if and only if $1 - B + C > 0$ and $C < 1$. -/
theorem isRealQuadRoots_norm_lt_one_iff {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsRealQuadRoots B C lam₁ lam₂) (hpos : 0 < 1 + B + C) :
    ‖lam₁‖ < 1 ∧ ‖lam₂‖ < 1 ↔ 0 < 1 - B + C ∧ C < 1 := by
  by_cases him : lam₁.im = 0
  · obtain ⟨_, _, hn1, hn2, _, hprod, hF1, hFm1⟩ := isRealQuadRoots_real_relations h him
    rw [hn1, hn2]
    constructor
    · rintro ⟨hr1, hr2⟩
      rw [abs_lt] at hr1 hr2
      refine ⟨hFm1 ▸ mul_pos (by linarith) (by linarith), ?_⟩
      rw [← hprod]; nlinarith
    · rintro ⟨hneg1, hC⟩
      have hlt1 : lam₁.re < 1 ∧ lam₂.re < 1 := by
        rcases mul_pos_iff.mp (hF1.symm ▸ hpos) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨by linarith, by linarith⟩
        · exfalso; have : 1 < lam₁.re * lam₂.re := by nlinarith
          linarith [hprod]
      have hgt1 : -1 < lam₁.re ∧ -1 < lam₂.re := by
        rcases mul_pos_iff.mp (hFm1.symm ▸ hneg1) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨by linarith, by linarith⟩
        · exfalso; have : 1 < lam₁.re * lam₂.re := by nlinarith
          linarith [hprod]
      exact ⟨abs_lt.mpr ⟨hgt1.1, hlt1.1⟩, abs_lt.mpr ⟨hgt1.2, hlt1.2⟩⟩
  · obtain ⟨_, hnorm_eq, hC_eq, _, _, hFm1⟩ := isRealQuadRoots_nonreal_relations h him
    rw [← hnorm_eq]
    refine ⟨fun ⟨hn1, _⟩ ↦ ⟨hFm1, by rw [← hC_eq]; nlinarith [norm_nonneg lam₁]⟩, fun ⟨_, hsq⟩ ↦ ?_⟩
    have hn1 : ‖lam₁‖ < 1 := by rw [← hC_eq] at hsq; nlinarith [norm_nonneg lam₁]
    exact ⟨hn1, hn1⟩

/-- **Jury–Cheng criterion (i.2)**: one root equals `-1` and the other is distinct from `-1` if
and only if $1 - B + C = 0$ and $B \neq 2$ (holds unconditionally without $1 + B + C > 0$). -/
theorem isRealQuadRoots_eq_neg_one_and_ne_iff {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsRealQuadRoots B C lam₁ lam₂) :
    (lam₁ = -1 ∧ lam₂ ≠ -1 ∨ lam₂ = -1 ∧ lam₁ ≠ -1) ↔ 1 - B + C = 0 ∧ B ≠ 2 := by
  constructor
  · intro hcases
    have hprod : (1 + lam₁) * (1 + lam₂) = 0 := by
      rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    rw [h.one_add_mul_one_add] at hprod
    refine ⟨by exact_mod_cast hprod, fun hB2 ↦ ?_⟩
    have hsum : lam₁ + lam₂ = -2 := by rw [h.1, hB2]; norm_num
    rcases hcases with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · exact h2 (by linear_combination hsum - h1)
    · exact h1 (by linear_combination hsum - h2)
  · rintro ⟨hFm1, hB2⟩
    have hprod : (1 + lam₁) * (1 + lam₂) = 0 := by
      rw [h.one_add_mul_one_add, hFm1]; norm_num
    have hB_ne : -(B : ℂ) ≠ -2 := fun heq ↦ hB2 (by simpa using congrArg Complex.re heq)
    rcases mul_eq_zero.mp hprod with h1 | h2
    · have hl : lam₁ = -1 := eq_neg_of_add_eq_zero_right h1
      exact Or.inl ⟨hl, fun hl2 ↦ hB_ne (by linear_combination -h.1 + hl + hl2)⟩
    · have hl : lam₂ = -1 := eq_neg_of_add_eq_zero_right h2
      exact Or.inr ⟨hl, fun hl1 ↦ hB_ne (by linear_combination -h.1 + hl1 + hl)⟩

/-- **Jury–Cheng criterion (i.3)**: assuming $1 + B + C > 0$, one root lies strictly inside the
unit circle and the other lies strictly outside if and only if $1 - B + C < 0$. -/
theorem isRealQuadRoots_saddle_iff {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsRealQuadRoots B C lam₁ lam₂) (hpos : 0 < 1 + B + C) :
    (‖lam₁‖ < 1 ∧ 1 < ‖lam₂‖ ∨ ‖lam₂‖ < 1 ∧ 1 < ‖lam₁‖) ↔ 1 - B + C < 0 := by
  by_cases him : lam₁.im = 0
  · obtain ⟨_, _, hn1, hn2, _, _, hF1, hFm1⟩ := isRealQuadRoots_real_relations h him
    rw [hn1, hn2]
    have haux : ∀ a b : ℝ, (1 - a) * (1 - b) = 1 + B + C → (1 + a) * (1 + b) = 1 - B + C →
        |a| < 1 → 1 < |b| → 1 - B + C < 0 := by
      intro a b h1 hm1 ha hb
      rw [abs_lt] at ha
      have hb1 : 0 < 1 - b := by nlinarith [hpos, h1]
      have hb_neg : b < -1 := by rcases lt_abs.mp hb with _ | _ <;> linarith
      rw [← hm1]; exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    constructor
    · rintro (⟨ha, hb⟩ | ⟨hb, ha⟩)
      · exact haux _ _ hF1 hFm1 ha hb
      · exact haux _ _ (by linarith [hF1]) (by linarith [hFm1]) hb ha
    · intro hneg1
      rcases mul_neg_iff.mp (hFm1.symm ▸ hneg1) with ⟨h1p, h2n⟩ | ⟨h1n, h2p⟩
      · have : 0 < 1 - lam₂.re := by linarith
        exact Or.inl ⟨abs_lt.mpr ⟨by linarith, by nlinarith [hF1, hpos]⟩,
          lt_abs.mpr (Or.inr (by linarith))⟩
      · have : 0 < 1 - lam₁.re := by linarith
        exact Or.inr ⟨abs_lt.mpr ⟨by linarith, by nlinarith [hF1, hpos]⟩,
          lt_abs.mpr (Or.inr (by linarith))⟩
  · obtain ⟨_, hnorm_eq, _, _, _, hFm1⟩ := isRealQuadRoots_nonreal_relations h him
    rw [← hnorm_eq]
    exact ⟨fun hc ↦ by rcases hc with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith, fun hneg1 ↦ by linarith⟩

/-- **Jury–Cheng criterion (i.4)**: assuming $1 + B + C > 0$, both roots lie strictly outside the
closed unit disk if and only if $1 - B + C > 0$ and $1 < C$. -/
theorem isRealQuadRoots_one_lt_norm_iff {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsRealQuadRoots B C lam₁ lam₂) (hpos : 0 < 1 + B + C) :
    1 < ‖lam₁‖ ∧ 1 < ‖lam₂‖ ↔ 0 < 1 - B + C ∧ 1 < C := by
  by_cases him : lam₁.im = 0
  · obtain ⟨_, _, hn1, hn2, _, hprod, hF1, hFm1⟩ := isRealQuadRoots_real_relations h him
    rw [hn1, hn2]
    constructor
    · rintro ⟨hr1, hr2⟩
      have hsame : (1 < lam₁.re ∧ 1 < lam₂.re) ∨ (lam₁.re < -1 ∧ lam₂.re < -1) := by
        rcases mul_pos_iff.mp (hF1.symm ▸ hpos) with ⟨_, _⟩ | ⟨_, _⟩
        · right
          rcases lt_abs.mp hr1 with _ | _ <;> [linarith;
            rcases lt_abs.mp hr2 with _ | _ <;> [linarith; exact ⟨by linarith, by linarith⟩]]
        · left; exact ⟨by linarith, by linarith⟩
      rcases hsame with ⟨_, _⟩ | ⟨_, _⟩
      · exact ⟨hFm1 ▸ mul_pos (by linarith) (by linarith), hprod ▸ by nlinarith⟩
      · exact ⟨hFm1 ▸ mul_pos_of_neg_of_neg (by linarith) (by linarith), hprod ▸ by nlinarith⟩
    · rintro ⟨hneg1, hC⟩
      rcases mul_pos_iff.mp (hF1.symm ▸ hpos) with ⟨_, _⟩ | ⟨_, _⟩
      · rcases mul_pos_iff.mp (hFm1.symm ▸ hneg1) with ⟨_, _⟩ | ⟨_, _⟩
        · exfalso; have hlt : lam₁.re * lam₂.re < 1 := by nlinarith
          linarith [hprod]
        · exact ⟨lt_abs.mpr (Or.inr (by linarith)), lt_abs.mpr (Or.inr (by linarith))⟩
      · exact ⟨lt_abs.mpr (Or.inl (by linarith)), lt_abs.mpr (Or.inl (by linarith))⟩
  · obtain ⟨_, hnorm_eq, hC_eq, _, _, hFm1⟩ := isRealQuadRoots_nonreal_relations h him
    rw [← hnorm_eq]
    refine ⟨fun ⟨hn1, _⟩ ↦ ⟨hFm1, by rw [← hC_eq]; nlinarith [norm_nonneg lam₁]⟩, fun ⟨_, hsq⟩ ↦ ?_⟩
    have hn1 : 1 < ‖lam₁‖ := by rw [← hC_eq] at hsq; nlinarith [norm_nonneg lam₁]
    exact ⟨hn1, hn1⟩

/-- **Jury–Cheng criterion (i.5)**: the roots form a non-real complex conjugate pair on the unit
circle if and only if $-2 < B < 2$ and $C = 1$ (holds unconditionally without $1 + B + C > 0$). -/
theorem isRealQuadRoots_conj_norm_one_iff {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsRealQuadRoots B C lam₁ lam₂) :
    (lam₁.im ≠ 0 ∧ lam₂ = starRingEnd ℂ lam₁ ∧ ‖lam₁‖ = 1 ∧ ‖lam₂‖ = 1) ↔
      -2 < B ∧ B < 2 ∧ C = 1 := by
  constructor
  · rintro ⟨him, _, hn1, _⟩
    obtain ⟨_, _, hC_eq, hB_eq, _, _⟩ := isRealQuadRoots_nonreal_relations h him
    have hnormsq : lam₁.re ^ 2 + lam₁.im ^ 2 = 1 := by
      have hsq := Complex.normSq_eq_norm_sq lam₁
      rw [Complex.normSq_apply, hn1, one_pow] at hsq
      linarith
    have himsq : 0 < lam₁.im ^ 2 := sq_pos_iff.mpr him
    have hre_sq : lam₁.re ^ 2 < 1 := by linarith
    exact ⟨by nlinarith, by nlinarith, hC_eq.symm.trans (by rw [hn1, one_pow])⟩
  · rintro ⟨hB_gt, hB_lt, hC1⟩
    have him : lam₁.im ≠ 0 := by
      intro him0
      obtain ⟨_, _, _, _, hsum, hprod, _, _⟩ := isRealQuadRoots_real_relations h him0
      have hquad : lam₁.re ^ 2 + B * lam₁.re + C = 0 := by
        rw [← hprod, show B = -(lam₁.re + lam₂.re) by linarith]; ring
      have hsq : (2 * lam₁.re + B) ^ 2 = B ^ 2 - 4 * C := by linear_combination 4 * hquad
      have hneg : B ^ 2 - 4 * C < 0 := by nlinarith
      linarith [sq_nonneg (2 * lam₁.re + B)]
    obtain ⟨hconj, hnorm_eq, hC_eq, _, _, _⟩ := isRealQuadRoots_nonreal_relations h him
    have hn1 : ‖lam₁‖ = 1 := by nlinarith [norm_nonneg lam₁]
    exact ⟨him, hconj, hn1, hnorm_eq ▸ hn1⟩

/-- **Jury–Cheng criterion (i.6)**: both roots equal `-1` if and only if $1 - B + C = 0$ and
$B = 2$ (holds unconditionally without $1 + B + C > 0$). -/
theorem isRealQuadRoots_both_neg_one_iff {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsRealQuadRoots B C lam₁ lam₂) :
    (lam₁ = -1 ∧ lam₂ = -1) ↔ 1 - B + C = 0 ∧ B = 2 := by
  constructor
  · rintro ⟨rfl, rfl⟩
    have h1 := congrArg Complex.re h.1
    have h2 := congrArg Complex.re h.2
    simp at h1 h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hFm1, rfl⟩
    have hsum : lam₁ + lam₂ = -2 := by simpa using h.1
    have hprod : (1 + lam₁) * (1 + lam₂) = 0 := by
      rw [h.one_add_mul_one_add, hFm1]; norm_num
    rcases mul_eq_zero.mp hprod with h1 | h2
    · have hl : lam₁ = -1 := eq_neg_of_add_eq_zero_right h1
      exact ⟨hl, by linear_combination hsum - hl⟩
    · have hl : lam₂ = -1 := eq_neg_of_add_eq_zero_right h2
      exact ⟨by linear_combination hsum - hl, hl⟩

/-- **Jury–Cheng criterion (ii)**: if $1 + B + C = 0$, then one root equals `1` and the other
equals `(C : ℂ)`. -/
theorem isRealQuadRoots_root_one_other {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsRealQuadRoots B C lam₁ lam₂) (hzero : 1 + B + C = 0) :
    (lam₁ = 1 ∧ lam₂ = (C : ℂ)) ∨ (lam₂ = 1 ∧ lam₁ = (C : ℂ)) := by
  have hprod : (1 - lam₁) * (1 - lam₂) = 0 := by rw [h.one_sub_mul_one_sub, hzero]; norm_num
  rcases mul_eq_zero.mp hprod with h1 | h2
  · have hl : lam₁ = 1 := (sub_eq_zero.mp h1).symm
    exact Or.inl ⟨hl, by simpa [hl] using h.2⟩
  · have hl : lam₂ = 1 := (sub_eq_zero.mp h2).symm
    exact Or.inr ⟨hl, by simpa [hl] using h.2⟩

/-- **Jury–Cheng criterion (ii.1)**: when `lam₁ = 1`, the second root satisfies `‖lam₂‖ < 1` if and
only if $|C| < 1$. -/
theorem isRealQuadRoots_norm_snd_lt_one_iff {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsRealQuadRoots B C lam₁ lam₂) (h₁ : lam₁ = 1) :
    ‖lam₂‖ < 1 ↔ |C| < 1 := by
  have h2 : lam₂ = (C : ℂ) := by simpa [h₁] using h.2
  rw [h2, Complex.norm_real, Real.norm_eq_abs]

/-- **Jury–Cheng criterion (ii.2)**: when `lam₁ = 1`, the second root satisfies `‖lam₂‖ = 1` if and
only if $|C| = 1$. -/
theorem isRealQuadRoots_norm_snd_eq_one_iff {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsRealQuadRoots B C lam₁ lam₂) (h₁ : lam₁ = 1) :
    ‖lam₂‖ = 1 ↔ |C| = 1 := by
  have h2 : lam₂ = (C : ℂ) := by simpa [h₁] using h.2
  rw [h2, Complex.norm_real, Real.norm_eq_abs]

/-- **Jury–Cheng criterion (ii.3)**: when `lam₁ = 1`, the second root satisfies `1 < ‖lam₂‖` if and
only if $1 < |C|$. -/
theorem isRealQuadRoots_one_lt_norm_snd_iff {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsRealQuadRoots B C lam₁ lam₂) (h₁ : lam₁ = 1) :
    1 < ‖lam₂‖ ↔ 1 < |C| := by
  have h2 : lam₂ = (C : ℂ) := by simpa [h₁] using h.2
  rw [h2, Complex.norm_real, Real.norm_eq_abs]

/-- **Jury–Cheng criterion (iii)**: if $1 + B + C < 0$, then both roots are real, one root `r₂`
satisfies $1 < r_2$, and the other root `r₁` satisfies $r_1 < 1$ with position relative to $-1$
determined by the sign of $1 - B + C$. -/
theorem isRealQuadRoots_of_eval_one_neg {B C : ℝ} {lam₁ lam₂ : ℂ}
    (h : IsRealQuadRoots B C lam₁ lam₂) (hneg : 1 + B + C < 0) :
    ∃ r₁ r₂ : ℝ, ((lam₁ = r₁ ∧ lam₂ = r₂) ∨ (lam₁ = r₂ ∧ lam₂ = r₁)) ∧
      1 < r₂ ∧ r₁ < 1 ∧ (r₁ ≤ -1 ↔ 1 - B + C ≤ 0) ∧
      (-1 < r₁ ∧ r₁ < 1 ↔ 0 < 1 - B + C) ∧ (r₁ = -1 ↔ 1 - B + C = 0) ∧
      (r₁ < -1 ↔ 1 - B + C < 0) := by
  have him : lam₁.im = 0 := by
    by_contra him_ne
    obtain ⟨_, _, _, _, hpos, _⟩ := isRealQuadRoots_nonreal_relations h him_ne
    linarith
  obtain ⟨hc1, hc2, _, _, _, _, hF1, hFm1⟩ := isRealQuadRoots_real_relations h him
  let r₁ : ℝ := min lam₁.re lam₂.re
  let r₂ : ℝ := max lam₁.re lam₂.re
  have hr_pair : (lam₁ = r₁ ∧ lam₂ = r₂) ∨ (lam₁ = r₂ ∧ lam₂ = r₁) := by
    rcases le_total lam₁.re lam₂.re with hle | hle
    · exact Or.inl ⟨by dsimp only [r₁]; rw [min_eq_left hle]; exact hc1,
        by dsimp only [r₂]; rw [max_eq_right hle]; exact hc2⟩
    · exact Or.inr ⟨by dsimp only [r₂]; rw [max_eq_left hle]; exact hc1,
        by dsimp only [r₁]; rw [min_eq_right hle]; exact hc2⟩
  have hprod_F1 : (1 - r₁) * (1 - r₂) = 1 + B + C := by
    rcases le_total lam₁.re lam₂.re with hle | hle
    · dsimp only [r₁, r₂]; rw [min_eq_left hle, max_eq_right hle]; exact hF1
    · dsimp only [r₁, r₂]; rw [min_eq_right hle, max_eq_left hle]; linarith [hF1]
  have hprod_Fm1 : (1 + r₁) * (1 + r₂) = 1 - B + C := by
    rcases le_total lam₁.re lam₂.re with hle | hle
    · dsimp only [r₁, r₂]; rw [min_eq_left hle, max_eq_right hle]; exact hFm1
    · dsimp only [r₁, r₂]; rw [min_eq_right hle, max_eq_left hle]; linarith [hFm1]
  have hr_le : r₁ ≤ r₂ := min_le_max
  have hr_F1_neg : (1 - r₁) * (1 - r₂) < 0 := hprod_F1.symm ▸ hneg
  have hr2_gt : 1 < r₂ := by rcases mul_neg_iff.mp hr_F1_neg with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  have hr1_lt : r₁ < 1 := by rcases mul_neg_iff.mp hr_F1_neg with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  have hr2_add_pos : 0 < 1 + r₂ := by linarith
  refine ⟨r₁, r₂, hr_pair, hr2_gt, hr1_lt, ?_, ?_, ?_, ?_⟩ <;> rw [← hprod_Fm1]
  · exact ⟨fun hle ↦ mul_nonpos_of_nonpos_of_nonneg (by linarith) hr2_add_pos.le,
      fun hmul ↦ by rcases mul_nonpos_iff.mp hmul with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith⟩
  · refine ⟨fun ⟨_, _⟩ ↦ mul_pos (by linarith) hr2_add_pos, fun hmul ↦ ?_⟩
    rcases mul_pos_iff.mp hmul with ⟨_, _⟩ | ⟨_, _⟩
    · exact ⟨by linarith, hr1_lt⟩
    · linarith
  · rw [mul_eq_zero]
    exact ⟨fun heq ↦ Or.inl (by linarith), fun h0 ↦ by rcases h0 with _ | _ <;> linarith⟩
  · exact ⟨fun hlt ↦ mul_neg_of_neg_of_pos (by linarith) hr2_add_pos,
      fun hmul ↦ by rcases mul_neg_iff.mp hmul with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith⟩

end JuryCheng

/-! ### 3. Planar Matrix Stability Classification and `finTwoMatrixCLM` -/

section PlanarMatrixStability

/-- A $2 \times 2$ real matrix `A` is **attracting** (a discrete-time sink) if all characteristic
roots `lam₁, lam₂` satisfy `‖lam₁‖ < 1` and `‖lam₂‖ < 1`. -/
@[expose] def IsMatrixAttracting (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ lam₁ lam₂, IsRealQuadRoots (-A.trace) A.det lam₁ lam₂ → ‖lam₁‖ < 1 ∧ ‖lam₂‖ < 1

/-- Definitional expansion of `Dynamics.IsMatrixAttracting`. -/
theorem isMatrixAttracting_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsMatrixAttracting A =
      (∀ lam₁ lam₂, IsRealQuadRoots (-A.trace) A.det lam₁ lam₂ → ‖lam₁‖ < 1 ∧ ‖lam₂‖ < 1) := rfl

/-- Existential formulation of `Dynamics.IsMatrixAttracting`. -/
theorem isMatrixAttracting_iff_exists {A : Matrix (Fin 2) (Fin 2) ℝ} :
    IsMatrixAttracting A ↔
      ∃ lam₁ lam₂, IsRealQuadRoots (-A.trace) A.det lam₁ lam₂ ∧ ‖lam₁‖ < 1 ∧ ‖lam₂‖ < 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨l₁, l₂, hr, h1, h2⟩ μ₁ μ₂ hr' ↦ ?_⟩
  · obtain ⟨l₁, l₂, hr⟩ := exists_isRealQuadRoots (-A.trace) A.det
    exact ⟨l₁, l₂, hr, h l₁ l₂ hr⟩
  · rcases hr.eq_or_eq_of_isRealQuadRoots hr' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨‹_›, ‹_›⟩

/-- Trace–determinant characterization of `Dynamics.IsMatrixAttracting` via Jury–Cheng. -/
@[simp, grind =]
theorem isMatrixAttracting_iff {A : Matrix (Fin 2) (Fin 2) ℝ} :
    IsMatrixAttracting A ↔
      0 < 1 - A.trace + A.det ∧ 0 < 1 + A.trace + A.det ∧ A.det < 1 := by
  obtain ⟨lam₁, lam₂, hroots⟩ := exists_isRealQuadRoots (-A.trace) A.det
  constructor
  · intro h
    obtain ⟨hn1, hn2⟩ := h lam₁ lam₂ hroots
    have hpos : 0 < 1 + (-A.trace) + A.det := by
      rcases lt_trichotomy (1 + (-A.trace) + A.det) 0 with hneg | hzero | hpos
      · obtain ⟨_, r₂, hpair, hr2, _, _⟩ := isRealQuadRoots_of_eval_one_neg hroots hneg
        exfalso
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [Complex.norm_real, Real.norm_eq_abs] at hn2; linarith [le_abs_self r₂]
        · simp [Complex.norm_real, Real.norm_eq_abs] at hn1; linarith [le_abs_self r₂]
      · exfalso
        rcases isRealQuadRoots_root_one_other hroots hzero with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
          simp at hn1 hn2
      · exact hpos
    have hc := (isRealQuadRoots_norm_lt_one_iff hroots hpos).mp ⟨hn1, hn2⟩
    exact ⟨by linarith, by linarith, hc.2⟩
  · rintro ⟨h1, h2, h3⟩
    have hc := (isRealQuadRoots_norm_lt_one_iff hroots (by linarith)).mpr ⟨by linarith, h3⟩
    exact isMatrixAttracting_iff_exists.mpr ⟨lam₁, lam₂, hroots, hc.1, hc.2⟩

/-- A $2 \times 2$ real matrix `A` is **repelling** (a discrete-time source) if all characteristic
roots `lam₁, lam₂` satisfy `1 < ‖lam₁‖` and `1 < ‖lam₂‖`. -/
@[expose] def IsMatrixRepelling (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ lam₁ lam₂, IsRealQuadRoots (-A.trace) A.det lam₁ lam₂ → 1 < ‖lam₁‖ ∧ 1 < ‖lam₂‖

/-- Definitional expansion of `Dynamics.IsMatrixRepelling`. -/
theorem isMatrixRepelling_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsMatrixRepelling A =
      (∀ lam₁ lam₂, IsRealQuadRoots (-A.trace) A.det lam₁ lam₂ → 1 < ‖lam₁‖ ∧ 1 < ‖lam₂‖) := rfl

/-- Existential formulation of `Dynamics.IsMatrixRepelling`. -/
theorem isMatrixRepelling_iff_exists {A : Matrix (Fin 2) (Fin 2) ℝ} :
    IsMatrixRepelling A ↔
      ∃ lam₁ lam₂, IsRealQuadRoots (-A.trace) A.det lam₁ lam₂ ∧ 1 < ‖lam₁‖ ∧ 1 < ‖lam₂‖ := by
  refine ⟨fun h ↦ ?_, fun ⟨l₁, l₂, hr, h1, h2⟩ μ₁ μ₂ hr' ↦ ?_⟩
  · obtain ⟨l₁, l₂, hr⟩ := exists_isRealQuadRoots (-A.trace) A.det
    exact ⟨l₁, l₂, hr, h l₁ l₂ hr⟩
  · rcases hr.eq_or_eq_of_isRealQuadRoots hr' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨‹_›, ‹_›⟩

/-- Trace–determinant characterization of `Dynamics.IsMatrixRepelling` via Jury–Cheng. -/
@[simp, grind =]
theorem isMatrixRepelling_iff {A : Matrix (Fin 2) (Fin 2) ℝ} :
    IsMatrixRepelling A ↔
      (0 < 1 - A.trace + A.det ∧ 0 < 1 + A.trace + A.det ∧ 1 < A.det) ∨
        (1 - A.trace + A.det < 0 ∧ 1 + A.trace + A.det < 0) := by
  obtain ⟨lam₁, lam₂, hroots⟩ := exists_isRealQuadRoots (-A.trace) A.det
  constructor
  · intro h
    obtain ⟨hn1, hn2⟩ := h lam₁ lam₂ hroots
    rcases lt_trichotomy (1 + (-A.trace) + A.det) 0 with hneg | hzero | hpos
    · right
      obtain ⟨r₁, _, hpair, _, hr1, _, _, _, hr1_neg⟩ :=
        isRealQuadRoots_of_eval_one_neg hroots hneg
      have hr1_norm : 1 < |r₁| := by
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simpa [Complex.norm_real, Real.norm_eq_abs] using (‹1 < ‖(r₁ : ℂ)‖›)
      have hr1_lt : r₁ < -1 := by rcases lt_abs.mp hr1_norm with _ | _ <;> linarith
      exact ⟨by linarith, by linarith [hr1_neg.mp hr1_lt]⟩
    · exfalso
      rcases isRealQuadRoots_root_one_other hroots hzero with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        simp at hn1 hn2
    · left
      have hc := (isRealQuadRoots_one_lt_norm_iff hroots hpos).mp ⟨hn1, hn2⟩
      exact ⟨by linarith, by linarith, hc.2⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
    · have hc := (isRealQuadRoots_one_lt_norm_iff hroots (by linarith)).mpr ⟨by linarith, h3⟩
      exact isMatrixRepelling_iff_exists.mpr ⟨lam₁, lam₂, hroots, hc.1, hc.2⟩
    · obtain ⟨r₁, r₂, hpair, hr2, _, _, _, _, hr1_neg⟩ :=
        isRealQuadRoots_of_eval_one_neg hroots (by linarith)
      have hr1_lt : r₁ < -1 := hr1_neg.mpr (by linarith)
      have hn_r1 : 1 < ‖(r₁ : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact lt_abs.mpr (Or.inr (by linarith))
      have hn_r2 : 1 < ‖(r₂ : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact lt_abs.mpr (Or.inl hr2)
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact isMatrixRepelling_iff_exists.mpr ⟨r₁, r₂, hroots, hn_r1, hn_r2⟩
      · exact isMatrixRepelling_iff_exists.mpr ⟨r₂, r₁, hroots, hn_r2, hn_r1⟩

/-- A $2 \times 2$ real matrix `A` is a **saddle** if one characteristic root lies strictly inside
the open unit disk and the other lies strictly outside the closed unit disk. -/
@[expose] def IsMatrixSaddle (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ lam₁ lam₂, IsRealQuadRoots (-A.trace) A.det lam₁ lam₂ →
    (‖lam₁‖ < 1 ∧ 1 < ‖lam₂‖) ∨ (‖lam₂‖ < 1 ∧ 1 < ‖lam₁‖)

/-- Definitional expansion of `Dynamics.IsMatrixSaddle`. -/
theorem isMatrixSaddle_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsMatrixSaddle A =
      (∀ lam₁ lam₂, IsRealQuadRoots (-A.trace) A.det lam₁ lam₂ →
        (‖lam₁‖ < 1 ∧ 1 < ‖lam₂‖) ∨ (‖lam₂‖ < 1 ∧ 1 < ‖lam₁‖)) := rfl

/-- Existential formulation of `Dynamics.IsMatrixSaddle`. -/
theorem isMatrixSaddle_iff_exists {A : Matrix (Fin 2) (Fin 2) ℝ} :
    IsMatrixSaddle A ↔
      ∃ lam₁ lam₂, IsRealQuadRoots (-A.trace) A.det lam₁ lam₂ ∧
        ((‖lam₁‖ < 1 ∧ 1 < ‖lam₂‖) ∨ (‖lam₂‖ < 1 ∧ 1 < ‖lam₁‖)) := by
  refine ⟨fun h ↦ ?_, fun ⟨l₁, l₂, hr, hs⟩ μ₁ μ₂ hr' ↦ ?_⟩
  · obtain ⟨l₁, l₂, hr⟩ := exists_isRealQuadRoots (-A.trace) A.det
    exact ⟨l₁, l₂, hr, h l₁ l₂ hr⟩
  · rcases hr.eq_or_eq_of_isRealQuadRoots hr' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hs
    · exact hs.symm

/-- Opposite-sign characterization of `Dynamics.IsMatrixSaddle` at $\pm 1$. -/
theorem isMatrixSaddle_iff_or {A : Matrix (Fin 2) (Fin 2) ℝ} :
    IsMatrixSaddle A ↔
      (0 < 1 - A.trace + A.det ∧ 1 + A.trace + A.det < 0) ∨
        (1 - A.trace + A.det < 0 ∧ 0 < 1 + A.trace + A.det) := by
  obtain ⟨lam₁, lam₂, hroots⟩ := exists_isRealQuadRoots (-A.trace) A.det
  constructor
  · intro h
    have hs := h lam₁ lam₂ hroots
    rcases lt_trichotomy (1 + (-A.trace) + A.det) 0 with hneg | hzero | hpos
    · right
      obtain ⟨r₁, r₂, hpair, hr2, _, _, hr1_in, _, _⟩ :=
        isRealQuadRoots_of_eval_one_neg hroots hneg
      have hr1_abs : |r₁| < 1 := by
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hs with ⟨h1, _⟩ | ⟨h2, _⟩
          · simpa [Complex.norm_real, Real.norm_eq_abs] using h1
          · exfalso; simp [Complex.norm_real, Real.norm_eq_abs] at h2; linarith [le_abs_self r₂]
        · rcases hs with ⟨h2, _⟩ | ⟨h1, _⟩
          · exfalso; simp [Complex.norm_real, Real.norm_eq_abs] at h2; linarith [le_abs_self r₂]
          · simpa [Complex.norm_real, Real.norm_eq_abs] using h1
      exact ⟨by linarith, by linarith [hr1_in.mp (abs_lt.mp hr1_abs)]⟩
    · exfalso
      rcases isRealQuadRoots_root_one_other hroots hzero with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
    · left
      have hc := (isRealQuadRoots_saddle_iff hroots hpos).mp hs
      exact ⟨by linarith, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact isMatrixSaddle_iff_exists.mpr
        ⟨lam₁, lam₂, hroots, (isRealQuadRoots_saddle_iff hroots (by linarith)).mpr (by linarith)⟩
    · obtain ⟨r₁, r₂, hpair, hr2, _, _, hr1_in, _, _⟩ :=
        isRealQuadRoots_of_eval_one_neg hroots (by linarith)
      have hn_r1 : ‖(r₁ : ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.mpr (hr1_in.mpr (by linarith))
      have hn_r2 : 1 < ‖(r₂ : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact lt_abs.mpr (Or.inl hr2)
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact isMatrixSaddle_iff_exists.mpr ⟨r₁, r₂, hroots, Or.inl ⟨hn_r1, hn_r2⟩⟩
      · exact isMatrixSaddle_iff_exists.mpr ⟨r₂, r₁, hroots, Or.inr ⟨hn_r1, hn_r2⟩⟩

/-- Product characterization of `Dynamics.IsMatrixSaddle` via Jury–Cheng. -/
@[simp, grind =]
theorem isMatrixSaddle_iff {A : Matrix (Fin 2) (Fin 2) ℝ} :
    IsMatrixSaddle A ↔ (1 - A.trace + A.det) * (1 + A.trace + A.det) < 0 := by
  rw [isMatrixSaddle_iff_or, mul_neg_iff]

/-- A $2 \times 2$ real matrix `A` is **nonhyperbolic** if at least one characteristic root lies on
the unit circle (`‖lam₁‖ = 1 ∨ ‖lam₂‖ = 1`). -/
@[expose] def IsMatrixNonhyperbolic (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ lam₁ lam₂, IsRealQuadRoots (-A.trace) A.det lam₁ lam₂ → ‖lam₁‖ = 1 ∨ ‖lam₂‖ = 1

/-- Definitional expansion of `Dynamics.IsMatrixNonhyperbolic`. -/
theorem isMatrixNonhyperbolic_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsMatrixNonhyperbolic A =
      (∀ lam₁ lam₂, IsRealQuadRoots (-A.trace) A.det lam₁ lam₂ → ‖lam₁‖ = 1 ∨ ‖lam₂‖ = 1) := rfl

/-- Existential formulation of `Dynamics.IsMatrixNonhyperbolic`. -/
theorem isMatrixNonhyperbolic_iff_exists {A : Matrix (Fin 2) (Fin 2) ℝ} :
    IsMatrixNonhyperbolic A ↔
      ∃ lam₁ lam₂, IsRealQuadRoots (-A.trace) A.det lam₁ lam₂ ∧ (‖lam₁‖ = 1 ∨ ‖lam₂‖ = 1) := by
  refine ⟨fun h ↦ ?_, fun ⟨l₁, l₂, hr, hnh⟩ μ₁ μ₂ hr' ↦ ?_⟩
  · obtain ⟨l₁, l₂, hr⟩ := exists_isRealQuadRoots (-A.trace) A.det
    exact ⟨l₁, l₂, hr, h l₁ l₂ hr⟩
  · rcases hr.eq_or_eq_of_isRealQuadRoots hr' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnh
    · exact hnh.symm

/-- Trace–determinant characterization of `Dynamics.IsMatrixNonhyperbolic` via Jury–Cheng. -/
@[simp, grind =]
theorem isMatrixNonhyperbolic_iff {A : Matrix (Fin 2) (Fin 2) ℝ} :
    IsMatrixNonhyperbolic A ↔
      1 - A.trace + A.det = 0 ∨ 1 + A.trace + A.det = 0 ∨
        (-2 < A.trace ∧ A.trace < 2 ∧ A.det = 1) := by
  obtain ⟨lam₁, lam₂, hroots⟩ := exists_isRealQuadRoots (-A.trace) A.det
  have h_one : ∀ μ₁ μ₂, IsRealQuadRoots (-A.trace) A.det μ₁ μ₂ → ‖μ₁‖ = 1 →
      1 - A.trace + A.det = 0 ∨ 1 + A.trace + A.det = 0 ∨
        (-2 < A.trace ∧ A.trace < 2 ∧ A.det = 1) := by
    intro μ₁ μ₂ hr hn
    by_cases him : μ₁.im = 0
    · obtain ⟨_, _, hn1, _, _, _, hF1, hFm1⟩ := isRealQuadRoots_real_relations hr him
      rw [hn1] at hn
      rcases (abs_eq zero_le_one).mp hn with h1 | hm1
      · rw [h1, sub_self, zero_mul] at hF1
        exact Or.inl (by linarith)
      · rw [hm1, show (1 + (-1 : ℝ)) = 0 by norm_num, zero_mul] at hFm1
        exact Or.inr (Or.inl (by linarith))
    · obtain ⟨hconj, hnorm_eq, _, _, _, _⟩ := isRealQuadRoots_nonreal_relations hr him
      have hc := (isRealQuadRoots_conj_norm_one_iff hr).mp ⟨him, hconj, hn, hnorm_eq.symm.trans hn⟩
      exact Or.inr (Or.inr ⟨by linarith, by linarith, hc.2.2⟩)
  constructor
  · intro h
    rcases h lam₁ lam₂ hroots with hn | hn
    · exact h_one lam₁ lam₂ hroots hn
    · exact h_one lam₂ lam₁ (isRealQuadRoots_symm hroots) hn
  · rintro (hF1 | hFm1 | ⟨ht1, ht2, hdet⟩)
    · rcases isRealQuadRoots_root_one_other hroots (by linarith) with ⟨h1, _⟩ | ⟨h2, _⟩
      · have hn : ‖lam₁‖ = 1 := by rw [h1, norm_one]
        exact isMatrixNonhyperbolic_iff_exists.mpr ⟨lam₁, lam₂, hroots, Or.inl hn⟩
      · have hn : ‖lam₂‖ = 1 := by rw [h2, norm_one]
        exact isMatrixNonhyperbolic_iff_exists.mpr ⟨lam₁, lam₂, hroots, Or.inr hn⟩
    · have hprod : (1 + lam₁) * (1 + lam₂) = 0 := by
        rw [hroots.one_add_mul_one_add, show 1 - (-A.trace) + A.det = 0 by linarith]; norm_num
      rcases mul_eq_zero.mp hprod with h1 | h2
      · have hn : ‖lam₁‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h1, norm_neg, norm_one]
        exact isMatrixNonhyperbolic_iff_exists.mpr ⟨lam₁, lam₂, hroots, Or.inl hn⟩
      · have hn : ‖lam₂‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h2, norm_neg, norm_one]
        exact isMatrixNonhyperbolic_iff_exists.mpr ⟨lam₁, lam₂, hroots, Or.inr hn⟩
    · have hc := (isRealQuadRoots_conj_norm_one_iff hroots).mpr ⟨by linarith, by linarith, hdet⟩
      exact isMatrixNonhyperbolic_iff_exists.mpr ⟨lam₁, lam₂, hroots, Or.inl hc.2.2.1⟩

/-- Every $2 \times 2$ real matrix is either attracting, repelling, a saddle, or nonhyperbolic. -/
theorem isMatrix_classification_exhaustive (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsMatrixAttracting A ∨ IsMatrixRepelling A ∨ IsMatrixSaddle A ∨ IsMatrixNonhyperbolic A := by
  obtain ⟨lam₁, lam₂, hroots⟩ := exists_isRealQuadRoots (-A.trace) A.det
  rcases lt_trichotomy ‖lam₁‖ 1 with h1_lt | h1_eq | h1_gt
  · rcases lt_trichotomy ‖lam₂‖ 1 with h2_lt | h2_eq | h2_gt
    · exact Or.inl (isMatrixAttracting_iff_exists.mpr ⟨lam₁, lam₂, hroots, h1_lt, h2_lt⟩)
    · exact Or.inr (Or.inr (Or.inr (isMatrixNonhyperbolic_iff_exists.mpr
        ⟨lam₁, lam₂, hroots, Or.inr h2_eq⟩)))
    · exact Or.inr (Or.inr (Or.inl (isMatrixSaddle_iff_exists.mpr
        ⟨lam₁, lam₂, hroots, Or.inl ⟨h1_lt, h2_gt⟩⟩)))
  · exact Or.inr (Or.inr (Or.inr (isMatrixNonhyperbolic_iff_exists.mpr
      ⟨lam₁, lam₂, hroots, Or.inl h1_eq⟩)))
  · rcases lt_trichotomy ‖lam₂‖ 1 with h2_lt | h2_eq | h2_gt
    · exact Or.inr (Or.inr (Or.inl (isMatrixSaddle_iff_exists.mpr
        ⟨lam₁, lam₂, hroots, Or.inr ⟨h2_lt, h1_gt⟩⟩)))
    · exact Or.inr (Or.inr (Or.inr (isMatrixNonhyperbolic_iff_exists.mpr
        ⟨lam₁, lam₂, hroots, Or.inr h2_eq⟩)))
    · exact Or.inr (Or.inl (isMatrixRepelling_iff_exists.mpr ⟨lam₁, lam₂, hroots, h1_gt, h2_gt⟩))

/-- An attracting matrix cannot be repelling. -/
theorem IsMatrixAttracting.not_isMatrixRepelling {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h : IsMatrixAttracting A) : ¬ IsMatrixRepelling A := fun hr ↦
  let ⟨l₁, l₂, hroots⟩ := exists_isRealQuadRoots (-A.trace) A.det
  by linarith [(h l₁ l₂ hroots).1, (hr l₁ l₂ hroots).1]

/-- An attracting matrix cannot be a saddle. -/
theorem IsMatrixAttracting.not_isMatrixSaddle {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h : IsMatrixAttracting A) : ¬ IsMatrixSaddle A := fun hs ↦
  let ⟨l₁, l₂, hroots⟩ := exists_isRealQuadRoots (-A.trace) A.det
  by rcases hs l₁ l₂ hroots with ⟨_, _⟩ | ⟨_, _⟩ <;>
    linarith [(h l₁ l₂ hroots).1, (h l₁ l₂ hroots).2]

/-- An attracting matrix cannot be nonhyperbolic. -/
theorem IsMatrixAttracting.not_isMatrixNonhyperbolic {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h : IsMatrixAttracting A) : ¬ IsMatrixNonhyperbolic A := fun hnh ↦
  let ⟨l₁, l₂, hroots⟩ := exists_isRealQuadRoots (-A.trace) A.det
  by rcases hnh l₁ l₂ hroots with _ | _ <;> linarith [(h l₁ l₂ hroots).1, (h l₁ l₂ hroots).2]

/-- A repelling matrix cannot be a saddle. -/
theorem IsMatrixRepelling.not_isMatrixSaddle {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h : IsMatrixRepelling A) : ¬ IsMatrixSaddle A := fun hs ↦
  let ⟨l₁, l₂, hroots⟩ := exists_isRealQuadRoots (-A.trace) A.det
  by rcases hs l₁ l₂ hroots with ⟨_, _⟩ | ⟨_, _⟩ <;>
    linarith [(h l₁ l₂ hroots).1, (h l₁ l₂ hroots).2]

/-- A repelling matrix cannot be nonhyperbolic. -/
theorem IsMatrixRepelling.not_isMatrixNonhyperbolic {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h : IsMatrixRepelling A) : ¬ IsMatrixNonhyperbolic A := fun hnh ↦
  let ⟨l₁, l₂, hroots⟩ := exists_isRealQuadRoots (-A.trace) A.det
  by rcases hnh l₁ l₂ hroots with _ | _ <;> linarith [(h l₁ l₂ hroots).1, (h l₁ l₂ hroots).2]

/-- A saddle matrix cannot be nonhyperbolic. -/
theorem IsMatrixSaddle.not_isMatrixNonhyperbolic {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h : IsMatrixSaddle A) : ¬ IsMatrixNonhyperbolic A := fun hnh ↦
  let ⟨l₁, l₂, hroots⟩ := exists_isRealQuadRoots (-A.trace) A.det
  by rcases h l₁ l₂ hroots with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases hnh l₁ l₂ hroots with _ | _ <;> linarith

/-- Characteristic polynomial root bridge: `(lam₁, lam₂)` are the real quadratic roots of
`(-A.trace, A.det)` if and only if `A.charpoly` evaluates as `(z - lam₁) * (z - lam₂)` over `ℂ`. -/
theorem isRealQuadRoots_iff_aeval_charpoly {A : Matrix (Fin 2) (Fin 2) ℝ} {lam₁ lam₂ : ℂ} :
    IsRealQuadRoots (-A.trace) A.det lam₁ lam₂ ↔
      ∀ z : ℂ, Polynomial.aeval z A.charpoly = (z - lam₁) * (z - lam₂) := by
  rw [isRealQuadRoots_iff_factor, Matrix.charpoly_fin_two]
  simp only [map_add, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap, Complex.ofReal_neg,
    neg_mul, sub_eq_add_neg]
  exact ⟨fun h z ↦ by simpa [add_assoc] using h z, fun h z ↦ by simpa [add_assoc] using h z⟩

/-- Factorization of the complexified characteristic polynomial of a $2 \times 2$ real matrix
`A`. -/
theorem isRealQuadRoots_iff_map_charpoly {A : Matrix (Fin 2) (Fin 2) ℝ} {lam₁ lam₂ : ℂ} :
    IsRealQuadRoots (-A.trace) A.det lam₁ lam₂ ↔
      Polynomial.map (algebraMap ℝ ℂ) A.charpoly =
        (Polynomial.X - Polynomial.C lam₁) * (Polynomial.X - Polynomial.C lam₂) := by
  rw [Matrix.charpoly_fin_two, isRealQuadRoots_iff]
  constructor
  · rintro ⟨hsum, hprod⟩
    have htr : (A.trace : ℂ) = lam₁ + lam₂ := by simpa using hsum.symm
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_C, Complex.coe_algebraMap]
    rw [htr, ← hprod, map_add, map_mul]; ring
  · intro heq
    have h0 := congrArg (Polynomial.eval 0) heq
    have h1 := congrArg (Polynomial.eval 1) heq
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_C, Complex.coe_algebraMap, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_C, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero, zero_add, zero_sub, one_pow, mul_one] at h0 h1
    rw [Complex.ofReal_neg, neg_neg]
    exact ⟨by linear_combination h1 - h0, by linear_combination -h0⟩

/-- A complex number `z` is a root of `A.charpoly` if and only if `z = lam₁ ∨ z = lam₂`. -/
theorem IsRealQuadRoots.aeval_charpoly_eq_zero_iff {A : Matrix (Fin 2) (Fin 2) ℝ} {lam₁ lam₂ : ℂ}
    (h : IsRealQuadRoots (-A.trace) A.det lam₁ lam₂) (z : ℂ) :
    Polynomial.aeval z A.charpoly = 0 ↔ z = lam₁ ∨ z = lam₂ := by
  rw [isRealQuadRoots_iff_aeval_charpoly.mp h z, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Two-dimensional Cayley–Hamilton identity: `A ^ 2 = A.trace • A - A.det • 1`. -/
theorem matrix_finTwo_sq_eq_trace_smul_sub_det_smul (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A ^ 2 = A.trace • A - A.det • 1 := by
  have hch := Matrix.aeval_self_charpoly A
  rw [Matrix.charpoly_fin_two] at hch
  simp only [map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at hch
  calc
    A ^ 2 = (A ^ 2 - A.trace • A + A.det • 1) + (A.trace • A - A.det • 1) := by abel
    _ = A.trace • A - A.det • 1 := by rw [hch, zero_add]

/-- Continuous linear map on `ℝ × ℝ` induced by a $2 \times 2$ real matrix `A`, mapping
`(p.1, p.2) ↦ (A 0 0 * p.1 + A 0 1 * p.2, A 1 0 * p.1 + A 1 1 * p.2)`. -/
@[expose] def finTwoMatrixCLM (A : Matrix (Fin 2) (Fin 2) ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (A 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + A 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (A 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + A 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Definitional expansion of `Dynamics.finTwoMatrixCLM`. -/
theorem finTwoMatrixCLM_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    finTwoMatrixCLM A =
      (A 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + A 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (A 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + A 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ) := rfl

/-- Pointwise evaluation of `Dynamics.finTwoMatrixCLM`. -/
@[simp, grind =]
theorem finTwoMatrixCLM_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) :
    finTwoMatrixCLM A p = (A 0 0 * p.1 + A 0 1 * p.2, A 1 0 * p.1 + A 1 1 * p.2) := rfl

/-- `Dynamics.finTwoMatrixCLM` sends the zero matrix to `0`. -/
@[simp, grind =]
theorem finTwoMatrixCLM_zero : finTwoMatrixCLM 0 = 0 :=
  ContinuousLinearMap.ext fun _ ↦ by simp

/-- `Dynamics.finTwoMatrixCLM` sends the identity matrix to `1`. -/
@[simp, grind =]
theorem finTwoMatrixCLM_one : finTwoMatrixCLM 1 = 1 :=
  ContinuousLinearMap.ext fun _ ↦ by simp

/-- `Dynamics.finTwoMatrixCLM` preserves matrix addition. -/
@[simp, grind =]
theorem finTwoMatrixCLM_add (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    finTwoMatrixCLM (A + B) = finTwoMatrixCLM A + finTwoMatrixCLM B :=
  ContinuousLinearMap.ext fun _ ↦ by ext <;> simp <;> ring

/-- `Dynamics.finTwoMatrixCLM` preserves matrix subtraction. -/
@[simp, grind =]
theorem finTwoMatrixCLM_sub (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    finTwoMatrixCLM (A - B) = finTwoMatrixCLM A - finTwoMatrixCLM B :=
  ContinuousLinearMap.ext fun _ ↦ by ext <;> simp <;> ring

/-- `Dynamics.finTwoMatrixCLM` preserves scalar multiplication. -/
@[simp, grind =]
theorem finTwoMatrixCLM_smul (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    finTwoMatrixCLM (c • A) = c • finTwoMatrixCLM A :=
  ContinuousLinearMap.ext fun _ ↦ by ext <;> simp <;> ring

/-- `Dynamics.finTwoMatrixCLM` sends matrix multiplication to operator composition and
multiplication. -/
@[simp, grind =]
theorem finTwoMatrixCLM_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    finTwoMatrixCLM (A * B) = finTwoMatrixCLM A * finTwoMatrixCLM B :=
  ContinuousLinearMap.ext fun p ↦ by
    change _ = finTwoMatrixCLM A (finTwoMatrixCLM B p)
    ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- `Dynamics.finTwoMatrixCLM` commutes with natural-number powers. -/
@[simp, grind =]
theorem finTwoMatrixCLM_pow (A : Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ) :
    finTwoMatrixCLM (A ^ k) = (finTwoMatrixCLM A) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, finTwoMatrixCLM_mul, ih]

end PlanarMatrixStability

/-! ### 4. Linear Asymptotic Stability from Matrix Attraction -/

section DiscreteStability

private lemma pow_matrix_finTwo_eq_recurrence (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ c : ℕ → ℝ, c 0 = 0 ∧ c 1 = 1 ∧
      (∀ k, c (k + 2) = A.trace * c (k + 1) - A.det * c k) ∧
      (∀ k, A ^ (k + 1) = c (k + 1) • A - (A.det * c k) • 1) := by
  let recSeq : ℕ → ℝ × ℝ := Nat.rec (0, 1) (fun _ p ↦ (p.2, A.trace * p.2 - A.det * p.1))
  let c : ℕ → ℝ := fun k ↦ (recSeq k).1
  refine ⟨c, rfl, rfl, fun _ ↦ rfl, fun k ↦ ?_⟩
  induction k with
  | zero => simp [c, recSeq]
  | succ k ih =>
    rw [pow_succ, ih, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, ← pow_two,
      matrix_finTwo_sq_eq_trace_smul_sub_det_smul, smul_sub,
      show c (k + 2) = A.trace * c (k + 1) - A.det * c k from rfl]
    simp only [smul_smul, sub_smul, mul_comm (c (k + 1))]
    abel

private lemma exists_norm_finTwoMatrixCLM_pow_le {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hattr : IsMatrixAttracting A) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ k : ℕ, ‖(finTwoMatrixCLM A) ^ k‖ ≤ C * ρ ^ k := by
  -- Step 1: express the Cayley–Hamilton recurrence coefficients via the characteristic roots.
  obtain ⟨lam₁, lam₂, hroots⟩ := exists_isRealQuadRoots (-A.trace) A.det
  obtain ⟨hn1, hn2⟩ := hattr lam₁ lam₂ hroots
  obtain ⟨c, hc0, hc1, hrec, hpow⟩ := pow_matrix_finTwo_eq_recurrence A
  let S : ℕ → ℂ := Nat.rec 0 (fun k sk ↦ lam₁ * sk + lam₂ ^ k)
  have hSrec : ∀ k, S (k + 2) = (A.trace : ℂ) * S (k + 1) - (A.det : ℂ) * S k := fun k ↦ by
    have hsum : lam₁ + lam₂ = (A.trace : ℂ) := by simpa using hroots.1
    have h1 : S (k + 1) = lam₁ * S k + lam₂ ^ k := rfl
    have h2 : S (k + 2) = lam₁ * S (k + 1) + lam₂ ^ (k + 1) := rfl
    rw [h2, ← hsum, ← hroots.2]; linear_combination -lam₂ * h1
  have hc_eq_S : ∀ k : ℕ, (c k : ℂ) = S k := fun k ↦ by
    have hpair : ∀ n : ℕ, (c n : ℂ) = S n ∧ (c (n + 1) : ℂ) = S (n + 1) := fun n ↦ by
      induction n with
      | zero => simp [hc0, hc1, S]
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        rw [hrec n, hSrec n]; push_cast; rw [ih.1, ih.2]
    exact (hpair k).1
  -- Step 2: dominate `|c k|` geometrically at rate `ρ ∈ (m₀, 1)` via Bernoulli's inequality.
  let m₀ : ℝ := max (max ‖lam₁‖ ‖lam₂‖) (1 / 2)
  have hm₀_pos : 0 < m₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hm₀_lt : m₀ < 1 := max_lt (max_lt hn1 hn2) (by norm_num)
  have hm1 : ‖lam₁‖ ≤ m₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hm2 : ‖lam₂‖ ≤ m₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hS_bound : ∀ k : ℕ, ‖S (k + 1)‖ ≤ ((k + 1 : ℕ) : ℝ) * m₀ ^ k := fun k ↦ by
    induction k with
    | zero => simp [S]
    | succ k ih =>
      have hstep : S (k + 2) = lam₁ * S (k + 1) + lam₂ ^ (k + 1) := rfl
      rw [hstep]
      calc ‖lam₁ * S (k + 1) + lam₂ ^ (k + 1)‖
          ≤ ‖lam₁‖ * ‖S (k + 1)‖ + ‖lam₂‖ ^ (k + 1) :=
            (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_pow_le _ _))
        _ ≤ m₀ * (((k + 1 : ℕ) : ℝ) * m₀ ^ k) + m₀ ^ (k + 1) :=
            add_le_add (mul_le_mul hm1 ih (norm_nonneg _) hm₀_pos.le)
              (pow_le_pow_left₀ (norm_nonneg _) hm2 _)
        _ = ((k + 2 : ℕ) : ℝ) * m₀ ^ (k + 1) := by push_cast; ring
  let ρ : ℝ := (m₀ + 1) / 2
  have hρ_gt : m₀ < ρ := by dsimp only [ρ]; linarith
  have hρ_pos : 0 < ρ := hm₀_pos.trans hρ_gt
  have hρ_lt : ρ < 1 := by dsimp only [ρ]; linarith
  let α : ℝ := ρ / m₀ - 1
  have hα_pos : 0 < α := sub_pos.mpr ((one_lt_div hm₀_pos).mpr hρ_gt)
  have hρ_eq : (1 + α) * m₀ = ρ := by dsimp only [α]; field_simp [hm₀_pos.ne']; ring
  let K : ℝ := (1 + 1 / α) / ρ
  have hc_bound : ∀ k : ℕ, |c k| ≤ K * ρ ^ k := fun k ↦ by
    cases k with
    | zero => rw [hc0, abs_zero, pow_zero, mul_one]; positivity
    | succ k =>
      have hbern : 1 + (k : ℝ) * α ≤ (1 + α) ^ k := one_add_mul_le_pow (by linarith) k
      have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (1 + 1 / α) * (1 + α) ^ k := by
        have hmul : ((k + 1 : ℕ) : ℝ) ≤ (1 + 1 / α) * (1 + (k : ℝ) * α) := by
          have h1 : (1 + 1 / α) * (1 + (k : ℝ) * α) = 1 + (k : ℝ) * α + 1 / α + (k : ℝ) := by
            field_simp [hα_pos.ne']; ring
          push_cast; linarith [mul_nonneg (Nat.cast_nonneg k) hα_pos.le, div_pos one_pos hα_pos]
        exact hmul.trans (mul_le_mul_of_nonneg_left hbern (by positivity))
      calc |c (k + 1)| = ‖(c (k + 1) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
        _ = ‖S (k + 1)‖ := by rw [hc_eq_S]
        _ ≤ ((k + 1 : ℕ) : ℝ) * m₀ ^ k := hS_bound k
        _ ≤ ((1 + 1 / α) * (1 + α) ^ k) * m₀ ^ k :=
            mul_le_mul_of_nonneg_right hk1_le (pow_nonneg hm₀_pos.le k)
        _ = (1 + 1 / α) * ρ ^ k := by rw [mul_assoc, ← mul_pow, hρ_eq]
        _ = K * ρ ^ (k + 1) := by dsimp only [K]; rw [pow_succ']; field_simp [hρ_pos.ne']
  -- Step 3: transfer the scalar recurrence bound to operator norms of `(finTwoMatrixCLM A) ^ k`.
  let C : ℝ := max 1 (K * ‖finTwoMatrixCLM A‖ + |A.det| * K / ρ)
  refine ⟨ρ, hρ_pos, hρ_lt, C, zero_le_one.trans (le_max_left _ _), fun k ↦ ?_⟩
  cases k with
  | zero =>
    rw [pow_zero, pow_zero, mul_one]
    exact ContinuousLinearMap.norm_id_le.trans (le_max_left _ _)
  | succ k =>
    rw [← finTwoMatrixCLM_pow, hpow k, finTwoMatrixCLM_sub, finTwoMatrixCLM_smul,
      finTwoMatrixCLM_smul, finTwoMatrixCLM_one]
    have h2 : ‖c (k + 1) • finTwoMatrixCLM A‖ ≤ (K * ρ ^ (k + 1)) * ‖finTwoMatrixCLM A‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hc_bound (k + 1)) (norm_nonneg _)
    have h3 : ‖(A.det * c k) • (1 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ ≤ |A.det| * (K * ρ ^ k) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hc_bound k) (abs_nonneg _))
        ContinuousLinearMap.norm_id_le (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
    have h4 : (K * ρ ^ (k + 1)) * ‖finTwoMatrixCLM A‖ + |A.det| * (K * ρ ^ k) =
        (K * ‖finTwoMatrixCLM A‖ + |A.det| * K / ρ) * ρ ^ (k + 1) := by
      rw [pow_succ']; field_simp [hρ_pos.ne']
    exact ((norm_sub_le _ _).trans (add_le_add h2 h3)).trans
      (h4.le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ_pos.le _)))

private lemma isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_pow_bound
    {T : ℝ × ℝ → ℝ × ℝ} {L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {x₀ : ℝ × ℝ}
    (hfix : T x₀ = x₀) (hfderiv : HasFDerivAt T L x₀)
    {ρ C : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
    (hpow : ∀ k : ℕ, ‖L ^ k‖ ≤ C * ρ ^ k) :
    IsDiscreteLocallyAsymptoticallyStable T x₀ := by
  -- Step 1: build an adapted finite-sum norm `N` on `ℝ × ℝ` contracted by `L` with factor `r < 1`.
  let r : ℝ := (ρ + 1) / 2
  have hr_gt : ρ < r := by dsimp only [r]; linarith
  have hr_pos : 0 < r := hρ_pos.trans hr_gt
  have hr_lt : r < 1 := by dsimp only [r]; linarith
  have hlim : Tendsto (fun m : ℕ ↦ C * (ρ / r) ^ m) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg hρ_pos.le hr_pos.le) ((div_lt_one hr_pos).mpr hr_gt)).const_mul C
  obtain ⟨m₀, hm₀⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists_forall_of_atTop
  let m : ℕ := max m₀ 1
  have hm_ge1 : 1 ≤ m := le_max_right m₀ 1
  have hm_bound : C * (ρ / r) ^ m ≤ 1 := (hm₀ m (le_max_left m₀ 1)).le
  let N : (ℝ × ℝ) → ℝ := fun v ↦ ∑ k ∈ Finset.range m, (r⁻¹) ^ k * ‖(L ^ k) v‖
  have hN_nonneg : ∀ v, 0 ≤ N v := fun v ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg (inv_nonneg.mpr hr_pos.le) k) (norm_nonneg _)
  have hN_add : ∀ u v, N (u + v) ≤ N u + N v := fun u v ↦ by
    dsimp only [N]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [map_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (inv_nonneg.mpr hr_pos.le) k)
  have hN_lower : ∀ v, ‖v‖ ≤ N v := fun v ↦ by
    have h0 := Finset.single_le_sum (f := fun k ↦ (r⁻¹) ^ k * ‖(L ^ k) v‖)
      (fun k _ ↦ mul_nonneg (pow_nonneg (inv_nonneg.mpr hr_pos.le) k) (norm_nonneg _))
      (Finset.mem_range.mpr hm_ge1)
    exact (by simpa only [pow_zero, one_mul] using h0 : ‖(1 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) v‖ ≤ N v)
  let M : ℝ := max 1 (∑ k ∈ Finset.range m, (r⁻¹) ^ k * ‖L ^ k‖)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hN_upper : ∀ v, N v ≤ M * ‖v‖ := fun v ↦ by
    have hsum : N v ≤ (∑ k ∈ Finset.range m, (r⁻¹) ^ k * ‖L ^ k‖) * ‖v‖ := by
      dsimp only [N]; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((L ^ k).le_opNorm v)
        (pow_nonneg (inv_nonneg.mpr hr_pos.le) k)
    exact hsum.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v))
  have hN_contract : ∀ v, N (L v) ≤ r * N v := fun v ↦ by
    let f : ℕ → ℝ := fun j ↦ (r⁻¹) ^ j * ‖(L ^ j) v‖
    have hf_shift : ∑ k ∈ Finset.range m, f (k + 1) = N v - f 0 + f m := by
      have h1 := Finset.sum_range_succ' f m; have h2 := Finset.sum_range_succ f m
      have hN_eq : N v = ∑ k ∈ Finset.range m, f k := rfl
      linarith
    have hNL : N (L v) = r * ∑ k ∈ Finset.range m, f (k + 1) := by
      dsimp only [N]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hL : (L ^ k) (L v) = (L ^ (k + 1)) v := by rw [pow_succ]; rfl
      have hrk : r * (r⁻¹) ^ (k + 1) = (r⁻¹) ^ k := by
        rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
      dsimp only [f]; rw [hL, ← mul_assoc, hrk]
    have hfm_le : f m ≤ f 0 := by
      have h0_eq : f 0 = ‖v‖ := by simp [f]
      have hpowm : ‖(L ^ m) v‖ ≤ (C * ρ ^ m) * ‖v‖ :=
        ((L ^ m).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hpow m) (norm_nonneg v))
      calc f m = (r⁻¹) ^ m * ‖(L ^ m) v‖ := rfl
        _ ≤ (r⁻¹) ^ m * ((C * ρ ^ m) * ‖v‖) :=
            mul_le_mul_of_nonneg_left hpowm (pow_nonneg (inv_nonneg.mpr hr_pos.le) m)
        _ = (C * (ρ / r) ^ m) * ‖v‖ := by rw [div_pow, inv_pow]; ring
        _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hm_bound (norm_nonneg v)
        _ = f 0 := by rw [one_mul, h0_eq]
    rw [hNL, hf_shift]; exact mul_le_mul_of_nonneg_left (by linarith) hr_pos.le
  -- Step 2: absorb the Fréchet remainder into a local contraction factor `q ∈ (r, 1)`.
  let q : ℝ := (r + 1) / 2
  have hq_pos : 0 < q := by dsimp only [q]; linarith
  have hq_lt : q < 1 := by dsimp only [q]; linarith
  let η : ℝ := (1 - r) / (2 * M)
  have hη_pos : 0 < η := div_pos (sub_pos.mpr hr_lt) (by positivity)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
    Metric.eventually_nhds_iff.mp ((Asymptotics.isLittleO_iff.mp hfderiv.isLittleO) hη_pos)
  have hstep : ∀ x : ℝ × ℝ, N (x - x₀) < δ₀ → N (T x - x₀) ≤ q * N (x - x₀) := fun x hxN ↦ by
    have hx_norm : dist x x₀ < δ₀ := by rw [dist_eq_norm]; exact (hN_lower (x - x₀)).trans_lt hxN
    have hrem : ‖T x - x₀ - L (x - x₀)‖ ≤ η * ‖x - x₀‖ := by simpa only [hfix] using hδ₀ hx_norm
    have hsplit : T x - x₀ = L (x - x₀) + (T x - x₀ - L (x - x₀)) := by abel
    have hMη : M * η = (1 - r) / 2 := by dsimp only [η]; field_simp [hM_pos.ne']
    calc N (T x - x₀) = N (L (x - x₀) + (T x - x₀ - L (x - x₀))) := by conv_lhs => rw [hsplit]
      _ ≤ N (L (x - x₀)) + N (T x - x₀ - L (x - x₀)) := hN_add _ _
      _ ≤ r * N (x - x₀) + M * ‖T x - x₀ - L (x - x₀)‖ :=
          add_le_add (hN_contract (x - x₀)) (hN_upper _)
      _ ≤ r * N (x - x₀) + M * (η * ‖x - x₀‖) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hrem hM_pos.le)
      _ ≤ r * N (x - x₀) + ((1 - r) / 2) * N (x - x₀) := by
          rw [← mul_assoc, hMη]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hN_lower _) (by linarith))
      _ = q * N (x - x₀) := by dsimp only [q]; ring
  -- Step 3: iterate the contraction to deduce Lyapunov stability and local attraction.
  have horbit : ∀ x : ℝ × ℝ, N (x - x₀) < δ₀ →
      ∀ n : ℕ, N (T^[n] x - x₀) ≤ q ^ n * N (x - x₀) ∧ N (T^[n] x - x₀) < δ₀ := fun x hxN n ↦ by
    induction n with
    | zero => simpa using hxN
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hbound : N (T (T^[n] x) - x₀) ≤ q ^ (n + 1) * N (x - x₀) :=
        (hstep _ ih.2).trans ((mul_le_mul_of_nonneg_left ih.1 hq_pos.le).trans_eq
          (by rw [pow_succ', mul_assoc]))
      have hlt_d : q ^ (n + 1) * N (x - x₀) < δ₀ :=
        (mul_le_of_le_one_left (hN_nonneg _) (pow_le_one₀ hq_pos.le hq_lt.le)).trans_lt hxN
      exact ⟨hbound, hbound.trans_lt hlt_d⟩
  rw [isDiscreteLocallyAsymptoticallyStable_iff_dist]
  refine ⟨fun ε hε ↦ ?_, ⟨δ₀ / M, div_pos hδ₀_pos hM_pos, fun x hx ↦ ?_⟩⟩
  · refine ⟨min ε δ₀ / M, div_pos (lt_min hε hδ₀_pos) hM_pos, fun x hx n ↦ ?_⟩
    have hxN : N (x - x₀) < min ε δ₀ := by
      have hMδ : M * (min ε δ₀ / M) = min ε δ₀ := by field_simp [hM_pos.ne']
      exact (hN_upper (x - x₀)).trans_lt
        ((mul_lt_mul_of_pos_left (dist_eq_norm x x₀ ▸ hx) hM_pos).trans_eq hMδ)
    have hle1 : q ^ n * N (x - x₀) ≤ N (x - x₀) :=
      mul_le_of_le_one_left (hN_nonneg (x - x₀)) (pow_le_one₀ hq_pos.le hq_lt.le)
    rw [dist_eq_norm]
    exact (((hN_lower _).trans (horbit x (hxN.trans_le (min_le_right _ _)) n).1).trans
      hle1).trans_lt (hxN.trans_le (min_le_left _ _))
  · have hxN : N (x - x₀) < δ₀ := by
      have hMδ : M * (δ₀ / M) = δ₀ := by field_simp [hM_pos.ne']
      exact (hN_upper (x - x₀)).trans_lt
        ((mul_lt_mul_of_pos_left (dist_eq_norm x x₀ ▸ hx) hM_pos).trans_eq hMδ)
    have hlim_q : Tendsto (fun n : ℕ ↦ q ^ n * N (x - x₀)) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt).mul_const (N (x - x₀))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_q
      (fun _ ↦ dist_nonneg) (fun n ↦ by
        rw [dist_eq_norm]
        exact (hN_lower _).trans (horbit x hxN n).1)

/-- **Planar Linear Asymptotic Stability Theorem**: if `T : ℝ × ℝ → ℝ × ℝ` fixes `x₀`, has
Fréchet derivative `finTwoMatrixCLM A` at `x₀`, and `A` is attracting (`IsMatrixAttracting A`),
then `x₀` is locally asymptotically stable for `T`. -/
theorem isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_isMatrixAttracting
    {T : ℝ × ℝ → ℝ × ℝ} {A : Matrix (Fin 2) (Fin 2) ℝ} {x₀ : ℝ × ℝ}
    (hfix : T x₀ = x₀) (hfderiv : HasFDerivAt T (finTwoMatrixCLM A) x₀)
    (hattr : IsMatrixAttracting A) :
    IsDiscreteLocallyAsymptoticallyStable T x₀ := by
  obtain ⟨ρ, hρ_pos, hρ_lt, C, _, hpow⟩ := exists_norm_finTwoMatrixCLM_pow_le hattr
  exact isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_pow_bound
    hfix hfderiv hρ_pos hρ_lt hpow

/-- Linear specialization of
`Dynamics.isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_isMatrixAttracting`:
an attracting `2 × 2` real matrix induces an asymptotically stable linear map at `0`. -/
theorem isDiscreteLocallyAsymptoticallyStable_finTwoMatrixCLM_of_isMatrixAttracting
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hattr : IsMatrixAttracting A) :
    IsDiscreteLocallyAsymptoticallyStable (finTwoMatrixCLM A) 0 :=
  isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_isMatrixAttracting (map_zero _)
    (finTwoMatrixCLM A).hasFDerivAt hattr

end DiscreteStability

/-! ### 5. Concrete Positive and Negative Stability Witnesses -/

section Witnesses

/-- Positive witness: `finTwoMatrixCLM ((1 / 2 : ℝ) • 1)` has an attracting matrix and is locally
asymptotically stable at `0`. -/
theorem isDiscreteLocallyAsymptoticallyStable_half_id :
    IsMatrixAttracting ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      IsDiscreteLocallyAsymptoticallyStable
        (finTwoMatrixCLM ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) 0 := by
  have hattr : IsMatrixAttracting ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [isMatrixAttracting_iff, Matrix.trace_smul, Matrix.trace_one, Matrix.det_smul,
      Matrix.det_one]
    norm_num
  exact ⟨hattr, isDiscreteLocallyAsymptoticallyStable_finTwoMatrixCLM_of_isMatrixAttracting hattr⟩

/-- Negative witness: the planar doubling map `x ↦ (2 * x.1, 2 * x.2)` is not Lyapunov stable at
`0` (and hence not asymptotically stable at `0`). -/
theorem not_isDiscreteLyapunovStable_double_map :
    ¬ IsDiscreteLyapunovStable (fun x : ℝ × ℝ ↦ (2 * x.1, 2 * x.2)) 0 ∧
      ¬ IsDiscreteLocallyAsymptoticallyStable (fun x : ℝ × ℝ ↦ (2 * x.1, 2 * x.2)) 0 := by
  have hnot : ¬ IsDiscreteLyapunovStable (fun x : ℝ × ℝ ↦ (2 * x.1, 2 * x.2)) 0 := by
    intro hstab
    rw [isDiscreteLyapunovStable_iff_dist] at hstab
    obtain ⟨δ, hδ_pos, hδ⟩ := hstab 1 zero_lt_one
    let T : ℝ × ℝ → ℝ × ℝ := fun x ↦ (2 * x.1, 2 * x.2)
    have hpow : ∀ n : ℕ, ∀ r : ℝ, T^[n] (r, 0) = (2 ^ n * r, 0) := by
      intro n r
      induction n with
      | zero => simp [T]
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih]
        ext
        · simp [T, pow_succ']; ring
        · simp [T]
    have hlim : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n * (δ / 2))) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const (half_pos hδ_pos)
    obtain ⟨n, hn⟩ := (hlim.eventually (eventually_gt_atTop 1)).exists
    have hdist : dist (δ / 2, (0 : ℝ)) 0 < δ := by
      rw [dist_zero_right]
      change max |δ / 2| |(0 : ℝ)| < δ
      rw [abs_of_pos (half_pos hδ_pos), abs_zero, max_eq_left (half_pos hδ_pos).le]
      linarith
    have hle := hδ (δ / 2, 0) hdist n
    rw [hpow n (δ / 2), dist_zero_right] at hle
    have hfst : 2 ^ n * (δ / 2) ≤ ‖((2 ^ n * (δ / 2), (0 : ℝ)))‖ :=
      (le_abs_self _).trans (le_max_left _ _)
    linarith
  exact ⟨hnot, fun hasym ↦ hnot hasym.isDiscreteLyapunovStable⟩

/-- Non-vacuity witnesses for all four `2 × 2` matrix stability classes (`IsMatrixAttracting`,
`IsMatrixRepelling`, `IsMatrixSaddle`, and `IsMatrixNonhyperbolic`). -/
theorem planar_matrix_stability_witnesses :
    IsMatrixAttracting ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    IsMatrixRepelling ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    IsMatrixSaddle (Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then 2 else 1 / 2) else 0) ∧
    IsMatrixNonhyperbolic (Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 0 else -1) else (if j = 0 then 1 else 0)) := by
  refine ⟨isDiscreteLocallyAsymptoticallyStable_half_id.1, ?_, ?_, ?_⟩
  · rw [isMatrixRepelling_iff, Matrix.trace_smul, Matrix.trace_one, Matrix.det_smul, Matrix.det_one]
    norm_num
  · rw [isMatrixSaddle_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
    norm_num
  · rw [isMatrixNonhyperbolic_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
    norm_num

end Witnesses

end Dynamics

end
