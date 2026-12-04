/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.MeasureTheory.Measure.Real

/-!
# Large-Margin Halfspaces, Replicable PAC Learning, and Running-Time Complexity

This module formalizes the threshold sign convention $\mathrm{sgn}(t)$, unit-vector normalization
with fallback, canonical standard basis vectors in $\mathbb{R}^d$, distributions with linear
margin $\tau$, population misclassification and margin error functionals, distribution-family
algorithmic replicability, PAC and replicable PAC learning of $\tau$-margin halfspaces, and
explicit elementary real arithmetic operation counts and polynomial running-time complexity
predicates.

## Main definitions

* `PaperLib.LargeMarginHalfspace.halfspaceSign`: threshold sign $\mathrm{sgn}(t) = 1$ ($t > 0$)
  or $-1$ ($t \le 0$).
* `PaperLib.LargeMarginHalfspace.normalizeOrUnit`,
  `PaperLib.LargeMarginHalfspace.canonicalUnitVec`,
  `PaperLib.LargeMarginHalfspace.stdUnitVecOne`: unit-norm normalization with fallback $u_0$, and
  canonical first standard basis vectors $e^{(d)}_0 \in \mathbb{R}^d$ and $e_0 \in \mathbb{R}^1$.
* `PaperLib.LargeMarginHalfspace.IsLinearMarginSeparator`,
  `PaperLib.LargeMarginHalfspace.HasLinearMargin`,
  `PaperLib.LargeMarginHalfspace.HasLinearMargin.separator`: linear $\tau$-margin separators and
  distributions on $E \times \mathbb{R}$.
* `PaperLib.LargeMarginHalfspace.classifierError`,
  `PaperLib.LargeMarginHalfspace.misclassificationError`,
  `PaperLib.LargeMarginHalfspace.nonposMarginError`,
  `PaperLib.LargeMarginHalfspace.marginError`: population error functionals for classifiers and
  halfspace normal vectors.
* `PaperLib.LargeMarginHalfspace.sampleMeasure`,
  `PaperLib.LargeMarginHalfspace.IsReplicableFor`,
  `PaperLib.LargeMarginHalfspace.IsMeasureReplicable`,
  `PaperLib.LargeMarginHalfspace.IsReplicableOn`,
  `PaperLib.LargeMarginHalfspace.IsPACLearnerMarginHalfspaces`,
  `PaperLib.LargeMarginHalfspace.IsReplicablePACLearnerMarginHalfspaces`,
  `PaperLib.LargeMarginHalfspace.IsProperPACLearnerMarginHalfspaces`,
  `PaperLib.LargeMarginHalfspace.IsProperReplicablePACLearner`: $n$-sample product measure,
  algorithmic replicability, and improper/proper PAC and replicable PAC learning of $\tau$-margin
  halfspaces.
* `PaperLib.LargeMarginHalfspace.innerProdOps`, `PaperLib.LargeMarginHalfspace.vecLinearOps`,
  `PaperLib.LargeMarginHalfspace.matVecOps`, `PaperLib.LargeMarginHalfspace.akRoundOps`,
  `PaperLib.LargeMarginHalfspace.projectAndRoundOps`,
  `PaperLib.LargeMarginHalfspace.batchAverageOps`,
  `PaperLib.LargeMarginHalfspace.IsBoundedByPoly`,
  `PaperLib.LargeMarginHalfspace.IsPolyBounded`: elementary arithmetic operation counts and
  polynomial running-time complexity predicates.

## Main results

* `PaperLib.LargeMarginHalfspace.halfspaceSign_mul_pos`,
  `PaperLib.LargeMarginHalfspace.halfspaceSign_ne_iff_mul_nonpos_of_ne_zero`: positive scale
  invariance and margin-sign equivalence for `halfspaceSign`.
* `PaperLib.LargeMarginHalfspace.norm_normalizeOrUnit`,
  `PaperLib.LargeMarginHalfspace.halfspaceSign_inner_normalizeOrUnit`,
  `PaperLib.LargeMarginHalfspace.norm_normalizeOrUnit_canonicalUnitVec`: unit-norm preservation
  and classifier invariance under normalization.
* `PaperLib.LargeMarginHalfspace.margin_le_one_of_norm_eq_one`,
  `PaperLib.LargeMarginHalfspace.HasLinearMargin.pos_dim`,
  `PaperLib.LargeMarginHalfspace.HasLinearMargin.le_one`: Cauchy--Schwarz margin ceiling,
  positive-dimension consequence, and $\tau \le 1$ bound for nonzero measures.
* `PaperLib.LargeMarginHalfspace.misclassificationError_le_nonposMarginError`,
  `PaperLib.LargeMarginHalfspace.misclassificationError_eq_nonposMarginError`,
  `PaperLib.LargeMarginHalfspace.misclassificationError_le_marginError`,
  `PaperLib.LargeMarginHalfspace.IsLinearMarginSeparator.misclassificationError_eq_zero`:
  population error comparison hierarchy and zero-error realizability of linear margin separators.
* `PaperLib.LargeMarginHalfspace.IsReplicableOn.comp_postprocess`,
  `PaperLib.LargeMarginHalfspace.IsProperPACLearnerMarginHalfspaces.toPACLearner`,
  `PaperLib.LargeMarginHalfspace.IsProperReplicablePACLearner.toReplicablePACLearner`,
  `PaperLib.LargeMarginHalfspace.IsReplicablePACLearnerMarginHalfspaces.mono`: post-processing
  closure, proper-to-improper reductions, and parameter monotonicity for replicable PAC learners.
* `PaperLib.LargeMarginHalfspace.IsBoundedByPoly.add`,
  `PaperLib.LargeMarginHalfspace.IsBoundedByPoly.mul`,
  `PaperLib.LargeMarginHalfspace.isPolyBounded_projectAndRoundOps`,
  `PaperLib.LargeMarginHalfspace.isPolyBounded_batchAverageOps`: algebraic closure and quadratic
  complexity bounds for project-and-round and batch averaging operations.

## References

* R. Impagliazzo, R. Lei, T. Pitassi, and J. Sorrell, *Reproducibility in Learning* (2022),
  Proceedings of the 54th Annual ACM SIGACT Symposium on Theory of Computing (STOC 2022).
* N. Alon and B. Klartag, *Optimal compression of approximate inner products and Euclidean
  distance* (2017), Proceedings of the 58th Annual IEEE Symposium on Foundations of Computer Science
  (FOCS 2017).
* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*
  (2014), Cambridge University Press.
* [R. Vershynin, *High-dimensional probability: An introduction with applications in data
  science*][vershynin2018high] (2018), Cambridge University Press, ISBN 9781108415194.
* [V. I. Bogachev, *Measure Theory. Vol. I, II*][bogachev2007] (2007), Springer-Verlag, Berlin,
  ISBN 978-3-540-34513-8, doi:10.1007/978-3-540-34514-5.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), 3rd ed.,
  Probability Theory and Stochastic Modelling 99, Springer Nature Switzerland,
  ISBN 978-3-030-61870-4, doi:10.1007/978-3-030-61871-1.

## Tags

halfspace, large margin, replicability, PAC learning, polynomial complexity
-/

public section

namespace PaperLib.LargeMarginHalfspace

section HalfspaceSign

/-- Threshold sign $\mathrm{sgn}(t) = 1$ on $(0, \infty)$ and $-1$ on $(-\infty, 0]$. -/
noncomputable def halfspaceSign (t : ℝ) : ℝ := if 0 < t then 1 else -1

/-- Definitional equation for `halfspaceSign`. -/
lemma halfspaceSign_def (t : ℝ) : halfspaceSign t = if 0 < t then 1 else -1 := by rfl

/-- On strictly positive inputs, `halfspaceSign` evaluates to $1$. -/
@[simp, grind =]
lemma halfspaceSign_of_pos {t : ℝ} (ht : 0 < t) : halfspaceSign t = 1 := by
  simp [halfspaceSign, ht]

/-- On non-positive inputs, `halfspaceSign` evaluates to $-1$. -/
@[simp, grind =]
lemma halfspaceSign_of_nonpos {t : ℝ} (ht : t ≤ 0) : halfspaceSign t = -1 := by
  simp [halfspaceSign, not_lt.mpr ht]

/-- At $0$, `halfspaceSign` evaluates to $-1$. -/
lemma halfspaceSign_zero : halfspaceSign 0 = -1 := by
  simp

/-- For every $t \in \mathbb{R}$, `halfspaceSign t` is either $1$ or $-1$. -/
lemma halfspaceSign_mem_pair (t : ℝ) : halfspaceSign t = 1 ∨ halfspaceSign t = -1 :=
  if ht : 0 < t then Or.inl (halfspaceSign_of_pos ht)
  else Or.inr (halfspaceSign_of_nonpos (not_lt.mp ht))

/-- The absolute value of `halfspaceSign t` is always $1$. -/
@[simp, grind =]
lemma abs_halfspaceSign (t : ℝ) : |halfspaceSign t| = 1 := by
  rcases halfspaceSign_mem_pair t with h | h <;> simp [h]

/-- `halfspaceSign t` is never zero. -/
lemma halfspaceSign_ne_zero (t : ℝ) : halfspaceSign t ≠ 0 := by
  rcases halfspaceSign_mem_pair t with h | h <;> simp [h]

/-- Scaling by a positive constant preserves `halfspaceSign`. -/
lemma halfspaceSign_mul_pos {c : ℝ} (hc : 0 < c) (t : ℝ) :
    halfspaceSign (c * t) = halfspaceSign t := by
  by_cases ht : 0 < t
  · rw [halfspaceSign_of_pos (mul_pos hc ht), halfspaceSign_of_pos ht]
  · have ht' : t ≤ 0 := not_lt.mp ht
    rw [halfspaceSign_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc) ht'),
      halfspaceSign_of_nonpos ht']

/-- If $y \in \{1, -1\}$ and $\mathrm{sgn}(t) \neq y$, then $y t \le 0$. -/
lemma mul_nonpos_of_halfspaceSign_ne {t y : ℝ} (hy : y = 1 ∨ y = -1)
    (hne : halfspaceSign t ≠ y) : y * t ≤ 0 := by
  rcases hy with rfl | rfl
  · by_contra! hpos
    rw [one_mul] at hpos
    exact hne (halfspaceSign_of_pos hpos)
  · by_contra! hpos
    exact hne (halfspaceSign_of_nonpos (by linarith))

/-- If $y \in \{1, -1\}$ and $y t > 0$, then $\mathrm{sgn}(t) = y$. -/
lemma halfspaceSign_eq_of_mul_pos {t y : ℝ} (hy : y = 1 ∨ y = -1) (hpos : 0 < y * t) :
    halfspaceSign t = y := by
  by_contra hne
  linarith [mul_nonpos_of_halfspaceSign_ne hy hne]

/-- If $y \in \{1, -1\}$ and $y t < 0$, then $\mathrm{sgn}(t) \neq y$. -/
lemma halfspaceSign_ne_of_mul_neg {t y : ℝ} (hy : y = 1 ∨ y = -1) (hneg : y * t < 0) :
    halfspaceSign t ≠ y := by
  rcases hy with rfl | rfl
  · rw [one_mul] at hneg
    rw [halfspaceSign_of_nonpos (le_of_lt hneg)]
    norm_num
  · rw [halfspaceSign_of_pos (by linarith)]
    norm_num

/-- When $y \in \{1, -1\}$ and $t \neq 0$, $\mathrm{sgn}(t) \neq y$ is equivalent to
$y t \le 0$. -/
lemma halfspaceSign_ne_iff_mul_nonpos_of_ne_zero {t y : ℝ} (hy : y = 1 ∨ y = -1) (ht : t ≠ 0) :
    halfspaceSign t ≠ y ↔ y * t ≤ 0 := by
  refine ⟨mul_nonpos_of_halfspaceSign_ne hy, fun hle ↦ ?_⟩
  have hy_ne : y ≠ 0 := by rcases hy with rfl | rfl <;> norm_num
  exact halfspaceSign_ne_of_mul_neg hy (lt_of_le_of_ne hle (mul_ne_zero hy_ne ht))

end HalfspaceSign

section NormalizeOrUnit

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radial normalization $w \mapsto \|w\|^{-1} w$ for $w \neq 0$, with fallback $u_0$ at $w = 0$. -/
noncomputable def normalizeOrUnit (w u₀ : E) : E := by
  classical exact if w = 0 then u₀ else ‖w‖⁻¹ • w

/-- Definitional equation for `normalizeOrUnit`. -/
lemma normalizeOrUnit_def (w u₀ : E) :
    normalizeOrUnit w u₀ = by classical exact if w = 0 then u₀ else ‖w‖⁻¹ • w := by rfl

/-- At $w = 0$, `normalizeOrUnit` returns the fallback vector $u_0$. -/
@[simp, grind =]
lemma normalizeOrUnit_zero (u₀ : E) : normalizeOrUnit (0 : E) u₀ = u₀ := by
  simp [normalizeOrUnit]

/-- For $w \neq 0$, `normalizeOrUnit w u₀` equals $\|w\|^{-1} w$. -/
lemma normalizeOrUnit_of_ne_zero {w : E} (hw : w ≠ 0) (u₀ : E) :
    normalizeOrUnit w u₀ = ‖w‖⁻¹ • w := by
  simp [normalizeOrUnit, hw]

/-- If $\|u_0\| = 1$, then `normalizeOrUnit w u₀` has unit norm for every $w \in E$. -/
lemma norm_normalizeOrUnit {w u₀ : E} (hu₀ : ‖u₀‖ = 1) : ‖normalizeOrUnit w u₀‖ = 1 := by
  by_cases hw : w = 0
  · simp [hw, hu₀]
  · rw [normalizeOrUnit_of_ne_zero hw, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]

/-- If $\|w\| = 1$, then `normalizeOrUnit w u₀ = w`. -/
lemma normalizeOrUnit_of_norm_eq_one {w : E} (hw : ‖w‖ = 1) (u₀ : E) :
    normalizeOrUnit w u₀ = w := by
  have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
  rw [normalizeOrUnit_of_ne_zero hw0, hw, inv_one, one_smul]

/-- For $w \neq 0$, inner product with `normalizeOrUnit w u₀` scales by $\|w\|^{-1}$. -/
lemma inner_normalizeOrUnit_left {w u₀ x : E} (hw : w ≠ 0) :
    ⟪normalizeOrUnit w u₀, x⟫ = ‖w‖⁻¹ * ⟪w, x⟫ := by
  rw [normalizeOrUnit_of_ne_zero hw, real_inner_smul_left]

/-- For $w \neq 0$, `normalizeOrUnit w u₀` defines the same halfspace classifier as $w$. -/
lemma halfspaceSign_inner_normalizeOrUnit {w u₀ x : E} (hw : w ≠ 0) :
    halfspaceSign ⟪normalizeOrUnit w u₀, x⟫ = halfspaceSign ⟪w, x⟫ := by
  rw [inner_normalizeOrUnit_left hw]
  exact halfspaceSign_mul_pos (inv_pos.mpr (norm_pos_iff.mpr hw)) ⟪w, x⟫

/-- For $w \neq 0$, $y \langle w, x \rangle > 0$ is invariant under `normalizeOrUnit`. -/
lemma mul_inner_normalizeOrUnit_pos_iff {w u₀ x : E} (hw : w ≠ 0) (y : ℝ) :
    0 < y * ⟪normalizeOrUnit w u₀, x⟫ ↔ 0 < y * ⟪w, x⟫ := by
  rw [inner_normalizeOrUnit_left hw, mul_left_comm y ‖w‖⁻¹ ⟪w, x⟫]
  exact mul_pos_iff_of_pos_left (inv_pos.mpr (norm_pos_iff.mpr hw))

/-- For $w \neq 0$, $y \langle w, x \rangle \le 0$ is invariant under `normalizeOrUnit`. -/
lemma mul_inner_normalizeOrUnit_nonpos_iff {w u₀ x : E} (hw : w ≠ 0) (y : ℝ) :
    y * ⟪normalizeOrUnit w u₀, x⟫ ≤ 0 ↔ y * ⟪w, x⟫ ≤ 0 := by
  rw [← not_lt, ← not_lt, mul_inner_normalizeOrUnit_pos_iff hw]

/-- Canonical fallback unit vector $e^{(d)}_0 \in \mathbb{R}^d$ ($e_0$ for $d > 0$, $0$ at $0$). -/
noncomputable def canonicalUnitVec (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  if h : 0 < d then EuclideanSpace.single ⟨0, h⟩ 1 else 0

/-- Definitional equation for `canonicalUnitVec`. -/
lemma canonicalUnitVec_def (d : ℕ) :
    canonicalUnitVec d = if h : 0 < d then EuclideanSpace.single ⟨0, h⟩ 1 else 0 := by rfl

/-- When $d > 0$, `canonicalUnitVec d` is `EuclideanSpace.single ⟨0, hd⟩ 1`. -/
lemma canonicalUnitVec_of_pos {d : ℕ} (hd : 0 < d) :
    canonicalUnitVec d = EuclideanSpace.single ⟨0, hd⟩ 1 := by
  simp [canonicalUnitVec, hd]

/-- In dimension $d = 0$, `canonicalUnitVec 0` is $0$. -/
@[simp, grind =]
lemma canonicalUnitVec_zero : canonicalUnitVec 0 = 0 := by
  simp [canonicalUnitVec]

/-- For every positive dimension $d > 0$, `canonicalUnitVec d` has unit norm. -/
@[simp, grind =]
lemma norm_canonicalUnitVec {d : ℕ} (hd : 0 < d) : ‖canonicalUnitVec d‖ = 1 := by
  simp [canonicalUnitVec, hd]

/-- For every positive dimension $d > 0$, $\langle e^{(d)}_0, e^{(d)}_0 \rangle = 1$. -/
lemma inner_canonicalUnitVec_self {d : ℕ} (hd : 0 < d) :
    ⟪canonicalUnitVec d, canonicalUnitVec d⟫ = 1 := by
  rw [real_inner_self_eq_norm_mul_norm, norm_canonicalUnitVec hd, mul_one]

/-- For every positive dimension $d > 0$, `canonicalUnitVec d` is nonzero. -/
lemma canonicalUnitVec_ne_zero {d : ℕ} (hd : 0 < d) : canonicalUnitVec d ≠ 0 := by
  intro h0
  have hNorm : ‖canonicalUnitVec d‖ = 0 := by simp [h0]
  linarith [norm_canonicalUnitVec hd]

/-- Normalizing $w \in \mathbb{R}^d$ ($d > 0$) with `canonicalUnitVec d` yields unit norm. -/
lemma norm_normalizeOrUnit_canonicalUnitVec {d : ℕ} (hd : 0 < d)
    (w : EuclideanSpace ℝ (Fin d)) : ‖normalizeOrUnit w (canonicalUnitVec d)‖ = 1 :=
  norm_normalizeOrUnit (norm_canonicalUnitVec hd)

end NormalizeOrUnit

section LinearMargin

open MeasureTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cauchy--Schwarz margin bound: $y (\langle w, x \rangle / \|x\|) \le 1$ for $\|w\| = 1$ and
$y \in \{1, -1\}$. -/
lemma margin_le_one_of_norm_eq_one {w x : E} (hw : ‖w‖ = 1) {y : ℝ} (hy : y = 1 ∨ y = -1) :
    y * (⟪w, x⟫ / ‖x‖) ≤ 1 := by
  have hy_abs : |y| = 1 := by rcases hy with rfl | rfl <;> simp
  calc
    y * (⟪w, x⟫ / ‖x‖) ≤ |y * (⟪w, x⟫ / ‖x‖)| := le_abs_self _
    _ = |⟪w, x⟫| / ‖x‖ := by rw [abs_mul, abs_div, abs_norm, hy_abs, one_mul]
    _ ≤ (‖w‖ * ‖x‖) / ‖x‖ :=
      div_le_div_of_nonneg_right (abs_real_inner_le_norm w x) (norm_nonneg x)
    _ ≤ 1 := by
      rw [hw, one_mul]
      exact div_self_le_one ‖x‖

variable [MeasurableSpace E]

/-- Linear $\tau$-margin separator predicate for $w \in E$ with respect to $\mu_D$ on
$E \times \mathbb{R}$. -/
def IsLinearMarginSeparator (μD : Measure (E × ℝ)) (w : E) (τ : ℝ) : Prop :=
  ‖w‖ = 1 ∧ ∀ᵐ p ∂μD, p.1 ≠ 0 ∧ (p.2 = 1 ∨ p.2 = -1) ∧ τ ≤ p.2 * (⟪w, p.1⟫ / ‖p.1‖)

/-- Existence of a unit linear $\tau$-margin separator for $\mu_D$ on $E \times \mathbb{R}$. -/
def HasLinearMargin (μD : Measure (E × ℝ)) (τ : ℝ) : Prop :=
  ∃ w : E, IsLinearMarginSeparator μD w τ

/-- Characterization of `IsLinearMarginSeparator μD w τ`. -/
lemma isLinearMarginSeparator_iff (μD : Measure (E × ℝ)) (w : E) (τ : ℝ) :
    IsLinearMarginSeparator μD w τ ↔
      ‖w‖ = 1 ∧ ∀ᵐ p ∂μD, p.1 ≠ 0 ∧ (p.2 = 1 ∨ p.2 = -1) ∧ τ ≤ p.2 * (⟪w, p.1⟫ / ‖p.1‖) :=
  Iff.rfl

/-- Characterization of `HasLinearMargin μD τ`. -/
lemma hasLinearMargin_iff (μD : Measure (E × ℝ)) (τ : ℝ) :
    HasLinearMargin μD τ ↔ ∃ w : E, IsLinearMarginSeparator μD w τ := Iff.rfl

/-- A linear margin separator has unit norm. -/
lemma IsLinearMarginSeparator.norm_eq_one {μD : Measure (E × ℝ)} {w : E} {τ : ℝ}
    (h : IsLinearMarginSeparator μD w τ) : ‖w‖ = 1 := h.1

/-- A linear margin separator is nonzero. -/
lemma IsLinearMarginSeparator.ne_zero {μD : Measure (E × ℝ)} {w : E} {τ : ℝ}
    (h : IsLinearMarginSeparator μD w τ) : w ≠ 0 :=
  fun hw ↦ by simpa [hw] using h.norm_eq_one

/-- Almost-everywhere margin condition of a linear margin separator. -/
lemma IsLinearMarginSeparator.ae_margin {μD : Measure (E × ℝ)} {w : E} {τ : ℝ}
    (h : IsLinearMarginSeparator μD w τ) :
    ∀ᵐ p ∂μD, p.1 ≠ 0 ∧ (p.2 = 1 ∨ p.2 = -1) ∧ τ ≤ p.2 * (⟪w, p.1⟫ / ‖p.1‖) := h.2

/-- Under a linear margin separator, almost every feature vector is nonzero. -/
lemma IsLinearMarginSeparator.ae_fst_ne_zero {μD : Measure (E × ℝ)} {w : E} {τ : ℝ}
    (h : IsLinearMarginSeparator μD w τ) : ∀ᵐ p ∂μD, p.1 ≠ 0 :=
  h.ae_margin.mono fun _ hp ↦ hp.1

/-- Under a linear margin separator, almost every label lies in $\{1, -1\}$. -/
lemma IsLinearMarginSeparator.ae_snd_mem_pair {μD : Measure (E × ℝ)} {w : E} {τ : ℝ}
    (h : IsLinearMarginSeparator μD w τ) : ∀ᵐ p ∂μD, p.2 = 1 ∨ p.2 = -1 :=
  h.ae_margin.mono fun _ hp ↦ hp.2.1

/-- Any linear $\tau$-margin separator witnesses `HasLinearMargin μD τ`. -/
lemma IsLinearMarginSeparator.hasLinearMargin {μD : Measure (E × ℝ)} {w : E} {τ : ℝ}
    (h : IsLinearMarginSeparator μD w τ) : HasLinearMargin μD τ := ⟨w, h⟩

/-- Monotonicity of `IsLinearMarginSeparator` in $\tau$. -/
lemma IsLinearMarginSeparator.mono {μD : Measure (E × ℝ)} {w : E} {τ₁ τ₂ : ℝ}
    (h : IsLinearMarginSeparator μD w τ₂) (hτ : τ₁ ≤ τ₂) : IsLinearMarginSeparator μD w τ₁ :=
  ⟨h.norm_eq_one, h.ae_margin.mono fun _ hp ↦ ⟨hp.1, hp.2.1, le_trans hτ hp.2.2⟩⟩

/-- Constructing `IsLinearMarginSeparator` from a full-measure set $S$ ($\mu_D(S^c) = 0$). -/
lemma isLinearMarginSeparator_of_forall_mem {μD : Measure (E × ℝ)} {w : E} {τ : ℝ}
    {S : Set (E × ℝ)} (hw : ‖w‖ = 1) (hS : μD Sᶜ = 0)
    (hp : ∀ p ∈ S, p.1 ≠ 0 ∧ (p.2 = 1 ∨ p.2 = -1) ∧ τ ≤ p.2 * (⟪w, p.1⟫ / ‖p.1‖)) :
    IsLinearMarginSeparator μD w τ := by
  refine ⟨hw, ?_⟩
  rw [ae_iff]
  exact measure_mono_null (fun p hNot ↦ fun hpS ↦ hNot (hp p hpS)) hS

/-- Chosen unit separator vector $w^*(\mu_D, \tau)$ extracted from `HasLinearMargin μD τ`. -/
noncomputable def HasLinearMargin.separator {μD : Measure (E × ℝ)} {τ : ℝ}
    (h : HasLinearMargin μD τ) : E := h.choose

/-- `h.separator` is a linear $\tau$-margin separator for $\mu_D$. -/
lemma HasLinearMargin.separator_spec {μD : Measure (E × ℝ)} {τ : ℝ}
    (h : HasLinearMargin μD τ) : IsLinearMarginSeparator μD h.separator τ := h.choose_spec

/-- `h.separator` has unit norm. -/
@[simp, grind =]
lemma HasLinearMargin.norm_separator {μD : Measure (E × ℝ)} {τ : ℝ}
    (h : HasLinearMargin μD τ) : ‖h.separator‖ = 1 := h.separator_spec.norm_eq_one

/-- `h.separator` is nonzero. -/
lemma HasLinearMargin.separator_ne_zero {μD : Measure (E × ℝ)} {τ : ℝ}
    (h : HasLinearMargin μD τ) : h.separator ≠ 0 := h.separator_spec.ne_zero

/-- `h.separator` satisfies the margin inequality almost everywhere. -/
lemma HasLinearMargin.ae_margin_separator {μD : Measure (E × ℝ)} {τ : ℝ}
    (h : HasLinearMargin μD τ) :
    ∀ᵐ p ∂μD, p.1 ≠ 0 ∧ (p.2 = 1 ∨ p.2 = -1) ∧ τ ≤ p.2 * (⟪h.separator, p.1⟫ / ‖p.1‖) :=
  h.separator_spec.ae_margin

/-- Under `HasLinearMargin μD τ`, almost every feature vector is nonzero. -/
lemma HasLinearMargin.ae_fst_ne_zero {μD : Measure (E × ℝ)} {τ : ℝ}
    (h : HasLinearMargin μD τ) : ∀ᵐ p ∂μD, p.1 ≠ 0 := h.separator_spec.ae_fst_ne_zero

/-- Under `HasLinearMargin μD τ`, almost every label lies in $\{1, -1\}$. -/
lemma HasLinearMargin.ae_snd_mem_pair {μD : Measure (E × ℝ)} {τ : ℝ}
    (h : HasLinearMargin μD τ) : ∀ᵐ p ∂μD, p.2 = 1 ∨ p.2 = -1 := h.separator_spec.ae_snd_mem_pair

/-- Monotonicity of `HasLinearMargin` in $\tau$. -/
lemma HasLinearMargin.mono {μD : Measure (E × ℝ)} {τ₁ τ₂ : ℝ}
    (h : HasLinearMargin μD τ₂) (hτ : τ₁ ≤ τ₂) : HasLinearMargin μD τ₁ :=
  (h.separator_spec.mono hτ).hasLinearMargin

/-- Any space $E$ admitting a linear margin distribution is nontrivial. -/
lemma HasLinearMargin.nontrivial {μD : Measure (E × ℝ)} {τ : ℝ}
    (h : HasLinearMargin μD τ) : Nontrivial E := ⟨⟨h.separator, 0, h.separator_ne_zero⟩⟩

/-- If a measure on $\mathbb{R}^d \times \mathbb{R}$ has linear margin $\tau$, then $d > 0$. -/
lemma HasLinearMargin.pos_dim {d : ℕ} {μD : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {τ : ℝ}
    (h : HasLinearMargin μD τ) : 0 < d := by
  by_contra! hd
  obtain rfl := Nat.le_zero.mp hd
  exact h.separator_ne_zero (Subsingleton.elim _ _)

/-- Under `HasLinearMargin` on $\mathbb{R}^d \times \mathbb{R}$, `Fin d` is nonempty. -/
lemma HasLinearMargin.nonempty_fin {d : ℕ} {μD : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {τ : ℝ}
    (h : HasLinearMargin μD τ) : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp h.pos_dim

/-- Under `HasLinearMargin` on $\mathbb{R}^d \times \mathbb{R}$, `‖canonicalUnitVec d‖ = 1`. -/
lemma HasLinearMargin.norm_canonicalUnitVec {d : ℕ}
    {μD : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {τ : ℝ}
    (hMar : HasLinearMargin μD τ) : ‖canonicalUnitVec d‖ = 1 :=
  LargeMarginHalfspace.norm_canonicalUnitVec hMar.pos_dim

/-- Under `HasLinearMargin` on $\mathbb{R}^d \times \mathbb{R}$, normalizing with
`canonicalUnitVec d` yields unit norm. -/
lemma HasLinearMargin.norm_normalizeOrUnit_canonicalUnitVec {d : ℕ}
    {μD : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {τ : ℝ}
    (hMar : HasLinearMargin μD τ) (w : EuclideanSpace ℝ (Fin d)) :
    ‖normalizeOrUnit w (canonicalUnitVec d)‖ = 1 :=
  norm_normalizeOrUnit hMar.norm_canonicalUnitVec

/-- If a nonzero measure $\mu_D$ admits a linear $\tau$-margin separator, then $\tau \le 1$. -/
lemma IsLinearMarginSeparator.le_one {μD : Measure (E × ℝ)} [NeZero μD] {w : E} {τ : ℝ}
    (h : IsLinearMarginSeparator μD w τ) : τ ≤ 1 := by
  obtain ⟨p, hp⟩ := h.ae_margin.exists
  exact le_trans hp.2.2 (margin_le_one_of_norm_eq_one h.norm_eq_one hp.2.1)

/-- If a nonzero measure $\mu_D$ has linear margin $\tau$, then $\tau \le 1$. -/
lemma HasLinearMargin.le_one {μD : Measure (E × ℝ)} [NeZero μD] {τ : ℝ}
    (h : HasLinearMargin μD τ) : τ ≤ 1 := h.separator_spec.le_one

end LinearMargin

section MarginAndMisclassificationError

open MeasureTheory
open scoped RealInnerProductSpace

variable {E : Type*} [MeasurableSpace E]

/-- Population classification error $(\mu_D)_{\mathbb{R}}(\{(x, y) \mid h(x) \neq y\})$. -/
noncomputable def classifierError (μD : Measure (E × ℝ)) (h : E → ℝ) : ℝ :=
  μD.real {p | h p.1 ≠ p.2}

/-- Definitional equation for `classifierError`. -/
lemma classifierError_def (μD : Measure (E × ℝ)) :
    classifierError μD = fun h ↦ μD.real {p | h p.1 ≠ p.2} := by rfl

/-- Evaluation of `classifierError μD h`. -/
@[grind =]
lemma classifierError_eq (μD : Measure (E × ℝ)) (h : E → ℝ) :
    classifierError μD h = μD.real {p | h p.1 ≠ p.2} := by rfl

/-- Non-negativity of `classifierError`. -/
lemma classifierError_nonneg (μD : Measure (E × ℝ)) (h : E → ℝ) :
    0 ≤ classifierError μD h := measureReal_nonneg

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Halfspace misclassification error
$(\mu_D)_{\mathbb{R}}(\{(x, y) \mid \mathrm{sgn}(\langle w, x \rangle) \neq y\})$. -/
noncomputable def misclassificationError (μD : Measure (E × ℝ)) (w : E) : ℝ :=
  μD.real {p | halfspaceSign ⟪w, p.1⟫ ≠ p.2}

/-- Non-positive margin error
$(\mu_D)_{\mathbb{R}}(\{(x, y) \mid y \langle w, x \rangle \le 0\})$. -/
noncomputable def nonposMarginError (μD : Measure (E × ℝ)) (w : E) : ℝ :=
  μD.real {p | p.2 * ⟪w, p.1⟫ ≤ 0}

/-- Normalized $\gamma$-margin error
$(\mu_D)_{\mathbb{R}}(\{(x, y) \mid y (\langle w, x \rangle / \|x\|) < \gamma\})$. -/
noncomputable def marginError (μD : Measure (E × ℝ)) (w : E) (γ : ℝ) : ℝ :=
  μD.real {p | p.2 * (⟪w, p.1⟫ / ‖p.1‖) < γ}

/-- Definitional equation for `misclassificationError`. -/
lemma misclassificationError_def (μD : Measure (E × ℝ)) :
    misclassificationError μD = fun w ↦ μD.real {p | halfspaceSign ⟪w, p.1⟫ ≠ p.2} := by rfl

/-- Evaluation of `misclassificationError μD w`. -/
@[grind =]
lemma misclassificationError_eq (μD : Measure (E × ℝ)) (w : E) :
    misclassificationError μD w = μD.real {p | halfspaceSign ⟪w, p.1⟫ ≠ p.2} := by rfl

/-- Definitional equation for `nonposMarginError`. -/
lemma nonposMarginError_def (μD : Measure (E × ℝ)) :
    nonposMarginError μD = fun w ↦ μD.real {p | p.2 * ⟪w, p.1⟫ ≤ 0} := by rfl

/-- Evaluation of `nonposMarginError μD w`. -/
@[grind =]
lemma nonposMarginError_eq (μD : Measure (E × ℝ)) (w : E) :
    nonposMarginError μD w = μD.real {p | p.2 * ⟪w, p.1⟫ ≤ 0} := by rfl

/-- Definitional equation for `marginError`. -/
lemma marginError_def (μD : Measure (E × ℝ)) (w : E) :
    marginError μD w = fun γ ↦ μD.real {p | p.2 * (⟪w, p.1⟫ / ‖p.1‖) < γ} := by rfl

/-- Evaluation of `marginError μD w γ`. -/
@[grind =]
lemma marginError_eq (μD : Measure (E × ℝ)) (w : E) (γ : ℝ) :
    marginError μD w γ = μD.real {p | p.2 * (⟪w, p.1⟫ / ‖p.1‖) < γ} := by rfl

/-- `misclassificationError μD w` equals `classifierError` of `x ↦ halfspaceSign ⟪w, x⟫`. -/
lemma misclassificationError_eq_classifierError (μD : Measure (E × ℝ)) (w : E) :
    misclassificationError μD w = classifierError μD (fun x ↦ halfspaceSign ⟪w, x⟫) := by rfl

/-- Non-negativity of `misclassificationError`. -/
lemma misclassificationError_nonneg (μD : Measure (E × ℝ)) (w : E) :
    0 ≤ misclassificationError μD w := measureReal_nonneg

/-- Non-negativity of `nonposMarginError`. -/
lemma nonposMarginError_nonneg (μD : Measure (E × ℝ)) (w : E) :
    0 ≤ nonposMarginError μD w := measureReal_nonneg

/-- Non-negativity of `marginError`. -/
lemma marginError_nonneg (μD : Measure (E × ℝ)) (w : E) (γ : ℝ) :
    0 ≤ marginError μD w γ := measureReal_nonneg

/-- Invariance of `misclassificationError` under `normalizeOrUnit` for $w \neq 0$. -/
lemma misclassificationError_normalizeOrUnit (μD : Measure (E × ℝ)) {w : E} (hw : w ≠ 0)
    (u₀ : E) : misclassificationError μD (normalizeOrUnit w u₀) = misclassificationError μD w := by
  simp only [misclassificationError_eq, halfspaceSign_inner_normalizeOrUnit hw]

/-- Invariance of `nonposMarginError` under `normalizeOrUnit` for $w \neq 0$. -/
lemma nonposMarginError_normalizeOrUnit (μD : Measure (E × ℝ)) {w : E} (hw : w ≠ 0) (u₀ : E) :
    nonposMarginError μD (normalizeOrUnit w u₀) = nonposMarginError μD w := by
  simp only [nonposMarginError_eq, mul_inner_normalizeOrUnit_nonpos_iff hw]

/-- Monotonicity of `marginError` in $\gamma$ under a finite measure. -/
@[gcongr]
lemma marginError_mono (μD : Measure (E × ℝ)) [IsFiniteMeasure μD] (w : E) {γ₁ γ₂ : ℝ}
    (hγ : γ₁ ≤ γ₂) : marginError μD w γ₁ ≤ marginError μD w γ₂ :=
  measureReal_mono fun _ hp ↦ lt_of_lt_of_le hp hγ

/-- For $\gamma > 0$ under a finite measure, `nonposMarginError ≤ marginError`. -/
lemma nonposMarginError_le_marginError (μD : Measure (E × ℝ)) [IsFiniteMeasure μD] (w : E)
    {γ : ℝ} (hγ : 0 < γ) : nonposMarginError μD w ≤ marginError μD w γ := by
  refine measureReal_mono fun p hp ↦ ?_
  rw [Set.mem_ofPred_eq] at hp ⊢
  rw [← mul_div_assoc]
  exact lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg hp (norm_nonneg p.1)) hγ

/-- Under binary labels $y \in \{1, -1\}$ a.e. and finite measure, `misclassificationError ≤
nonposMarginError`. -/
lemma misclassificationError_le_nonposMarginError {μD : Measure (E × ℝ)} [IsFiniteMeasure μD]
    (w : E) (hY : ∀ᵐ p ∂μD, p.2 = 1 ∨ p.2 = -1) :
    misclassificationError μD w ≤ nonposMarginError μD w := by
  rw [misclassificationError_eq, nonposMarginError_eq, Measure.real, Measure.real]
  refine (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr
    (measure_mono_ae ?_)
  filter_upwards [hY] with p hp hMis using mul_nonpos_of_halfspaceSign_ne hp hMis

/-- When $y \in \{1, -1\}$ and $\langle w, x \rangle \neq 0$ a.e., `misclassificationError` and
`nonposMarginError` coincide. -/
lemma misclassificationError_eq_nonposMarginError {μD : Measure (E × ℝ)} (w : E)
    (hY : ∀ᵐ p ∂μD, (p.2 = 1 ∨ p.2 = -1) ∧ ⟪w, p.1⟫ ≠ 0) :
    misclassificationError μD w = nonposMarginError μD w := by
  rw [misclassificationError_eq, nonposMarginError_eq, Measure.real, Measure.real]
  congr 1
  refine measure_congr ?_
  filter_upwards [hY] with p hp using halfspaceSign_ne_iff_mul_nonpos_of_ne_zero hp.1 hp.2

/-- Under binary labels $y \in \{1, -1\}$ a.e., finite measure, and $\gamma > 0$,
`misclassificationError ≤ marginError`. -/
lemma misclassificationError_le_marginError {μD : Measure (E × ℝ)} [IsFiniteMeasure μD] (w : E)
    {γ : ℝ} (hγ : 0 < γ) (hY : ∀ᵐ p ∂μD, p.2 = 1 ∨ p.2 = -1) :
    misclassificationError μD w ≤ marginError μD w γ :=
  le_trans (misclassificationError_le_nonposMarginError w hY)
    (nonposMarginError_le_marginError μD w hγ)

/-- A linear $\tau$-margin separator has zero `marginError` at threshold $\tau$. -/
lemma IsLinearMarginSeparator.marginError_eq_zero {μD : Measure (E × ℝ)} {w : E} {τ : ℝ}
    (h : IsLinearMarginSeparator μD w τ) : marginError μD w τ = 0 := by
  rw [marginError_eq, Measure.real]
  have hAe := ae_iff.mp h.ae_margin
  have hZero : μD {p | p.2 * (⟪w, p.1⟫ / ‖p.1‖) < τ} = 0 := by
    rw [← nonpos_iff_eq_zero]
    exact le_trans (measure_mono fun _ hp ↦ fun hAll ↦ not_lt.mpr hAll.2.2 hp) (le_of_eq hAe)
  simp [hZero]

/-- Under a finite measure, a linear $\tau$-margin separator with $\tau > 0$ has zero
`nonposMarginError`. -/
lemma IsLinearMarginSeparator.nonposMarginError_eq_zero {μD : Measure (E × ℝ)}
    [IsFiniteMeasure μD] {w : E} {τ : ℝ} (h : IsLinearMarginSeparator μD w τ) (hτ : 0 < τ) :
    nonposMarginError μD w = 0 :=
  le_antisymm (h.marginError_eq_zero ▸ nonposMarginError_le_marginError μD w hτ)
    (nonposMarginError_nonneg μD w)

/-- Under a finite measure, a linear $\tau$-margin separator with $\tau > 0$ has zero
`misclassificationError`. -/
lemma IsLinearMarginSeparator.misclassificationError_eq_zero {μD : Measure (E × ℝ)}
    [IsFiniteMeasure μD] {w : E} {τ : ℝ} (h : IsLinearMarginSeparator μD w τ) (hτ : 0 < τ) :
    misclassificationError μD w = 0 :=
  le_antisymm (h.marginError_eq_zero ▸ misclassificationError_le_marginError w hτ h.ae_snd_mem_pair)
    (misclassificationError_nonneg μD w)

end MarginAndMisclassificationError

section PACLearning

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {X E R H H' : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [MeasurableSpace R] {n : ℕ}

/-- The $n$-sample product measure $\mu^n$ on $\mathrm{Fin}\,n \to X$. -/
noncomputable def sampleMeasure (μ : Measure X) (n : ℕ) : Measure (Fin n → X) :=
  Measure.pi fun _ ↦ μ

/-- Definitional equation for `sampleMeasure`. -/
lemma sampleMeasure_def (μ : Measure X) (n : ℕ) : sampleMeasure μ n = Measure.pi fun _ ↦ μ := by
  rfl

/-- If $\mu$ is a probability measure, `sampleMeasure μ n` is a probability measure. -/
instance instIsProbabilityMeasureSampleMeasure (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (sampleMeasure μ n) := by
  rw [sampleMeasure_def]
  infer_instance

/-- If $\mu$ is a finite measure, `sampleMeasure μ n` is a finite measure. -/
instance instIsFiniteMeasureSampleMeasure (μ : Measure X) [IsFiniteMeasure μ] (n : ℕ) :
    IsFiniteMeasure (sampleMeasure μ n) := by
  rw [sampleMeasure_def]
  infer_instance

/-- Real measure of a singleton tuple $S : \mathrm{Fin}\,n \to X$ under `sampleMeasure μ n`
for $\sigma$-finite $\mu$. -/
lemma sampleMeasure_real_singleton_pi (μ : Measure X)
    [SigmaFinite μ] (S : Fin n → X) :
    (sampleMeasure μ n).real {S} = ∏ i : Fin n, μ.real {S i} := by
  simp only [sampleMeasure_def, Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]

/-- Real measure of a constant singleton tuple `fun _ ↦ x` under `sampleMeasure μ n`. -/
lemma sampleMeasure_real_singleton (μ : Measure X)
    [SigmaFinite μ] (x : X) : (sampleMeasure μ n).real {fun _ : Fin n ↦ x} = (μ.real {x}) ^ n := by
  simp [sampleMeasure_real_singleton_pi]

/-- Fixed-distribution $\rho$-replicability under data measure $\mu_D$ and seed measure $\mu_R$. -/
def IsReplicableFor (A : (Fin n → X) → R → H) (μD : Measure X) (μR : Measure R) (ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ (((sampleMeasure μD n).prod (sampleMeasure μD n)).prod μR).real
    {p | A p.1.1 p.2 ≠ A p.1.2 p.2} ≤ ρ

/-- Characterization of `IsReplicableFor A μD μR ρ`. -/
@[grind =]
lemma isReplicableFor_iff (A : (Fin n → X) → R → H) (μD : Measure X) (μR : Measure R) (ρ : ℝ) :
    IsReplicableFor A μD μR ρ ↔
      0 ≤ ρ ∧ (((sampleMeasure μD n).prod (sampleMeasure μD n)).prod μR).real
        {p | A p.1.1 p.2 ≠ A p.1.2 p.2} ≤ ρ := Iff.rfl

/-- Universal distribution-free $\rho$-replicability across all probability measures $\mu_D$. -/
def IsMeasureReplicable (A : (Fin n → X) → R → H) (μR : Measure R) (ρ : ℝ) : Prop :=
  ∀ μD : Measure X, IsProbabilityMeasure μD → IsReplicableFor A μD μR ρ

/-- Characterization of `IsMeasureReplicable A μR ρ`. -/
lemma isMeasureReplicable_iff (A : (Fin n → X) → R → H) (μR : Measure R) (ρ : ℝ) :
    IsMeasureReplicable A μR ρ ↔
      ∀ μD : Measure X, IsProbabilityMeasure μD → IsReplicableFor A μD μR ρ := Iff.rfl

/-- Distribution-family $\rho$-replicability across all probability measures satisfying $P$. -/
def IsReplicableOn (A : (Fin n → X) → R → H) (P : Measure X → Prop) (μR : Measure R)
    (ρ : ℝ) : Prop := ∀ μD : Measure X, IsProbabilityMeasure μD → P μD → IsReplicableFor A μD μR ρ

/-- Characterization of `IsReplicableOn A P μR ρ`. -/
lemma isReplicableOn_iff (A : (Fin n → X) → R → H) (P : Measure X → Prop)
    (μR : Measure R) (ρ : ℝ) : IsReplicableOn A P μR ρ ↔
      ∀ μD : Measure X, IsProbabilityMeasure μD → P μD → IsReplicableFor A μD μR ρ := Iff.rfl

/-- Every universally $\rho$-replicable rule is $\rho$-replicable on any family $P$. -/
lemma IsMeasureReplicable.isReplicableOn {A : (Fin n → X) → R → H} {μR : Measure R} {ρ : ℝ}
    (h : IsMeasureReplicable A μR ρ) (P : Measure X → Prop) : IsReplicableOn A P μR ρ :=
  fun μD hProb _ ↦ h μD hProb

/-- Monotonicity of `IsReplicableOn` in $\rho$. -/
lemma IsReplicableOn.mono {A : (Fin n → X) → R → H} {P : Measure X → Prop} {μR : Measure R}
    {ρ₁ ρ₂ : ℝ} (h : IsReplicableOn A P μR ρ₁) (hρ : ρ₁ ≤ ρ₂) : IsReplicableOn A P μR ρ₂ :=
  fun μD hμD hP ↦ ⟨le_trans (h μD hμD hP).1 hρ, le_trans (h μD hμD hP).2 hρ⟩

/-- Contravariance of `IsReplicableOn` in the distribution family $P$. -/
lemma IsReplicableOn.mono_family {A : (Fin n → X) → R → H} {P Q : Measure X → Prop}
    {μR : Measure R} {ρ : ℝ} (h : IsReplicableOn A Q μR ρ) (hPQ : ∀ μD, P μD → Q μD) :
    IsReplicableOn A P μR ρ := fun μD hμD hP ↦ h μD hμD (hPQ μD hP)

/-- Sample-independent rules `(S, r) ↦ f r` are $0$-replicable on any family $P$. -/
lemma isReplicableOn_const_sample (f : R → H) (P : Measure X → Prop) (μR : Measure R) :
    IsReplicableOn (fun (_ : Fin n → X) r ↦ f r) P μR 0 :=
  fun _ _ _ ↦ ⟨le_rfl, by simp⟩

/-- Post-processing closure of `IsReplicableOn` under a finite seed measure $\mu_R$. -/
lemma IsReplicableOn.comp_postprocess {A : (Fin n → X) → R → H} {P : Measure X → Prop}
    {μR : Measure R} [IsFiniteMeasure μR] {ρ : ℝ} (h : IsReplicableOn A P μR ρ)
    (g : H → R → H') : IsReplicableOn (fun S r ↦ g (A S r) r) P μR ρ := by
  intro μD hμD hP
  refine ⟨(h μD hμD hP).1, le_trans (measureReal_mono ?_) (h μD hμD hP).2⟩
  exact fun p hp hEq ↦ hp (congrArg (fun x ↦ g x p.2) hEq)

/-- Improper PAC learner predicate for $\tau$-margin halfspaces in $E$. -/
def IsPACLearnerMarginHalfspaces (A : (Fin n → E × ℝ) → R → (E → ℝ)) (μR : Measure R)
    (τ ε δ : ℝ) : Prop := ∀ μD : Measure (E × ℝ), IsProbabilityMeasure μD → HasLinearMargin μD τ →
    ((sampleMeasure μD n).prod μR).real {p | ε < classifierError μD (A p.1 p.2)} ≤ δ

/-- Improper replicable PAC learner predicate for $\tau$-margin halfspaces in $E$. -/
def IsReplicablePACLearnerMarginHalfspaces (A : (Fin n → E × ℝ) → R → (E → ℝ)) (μR : Measure R)
    (τ ε ρ δ : ℝ) : Prop := IsPACLearnerMarginHalfspaces A μR τ ε δ ∧
    IsReplicableOn A (fun μD ↦ HasLinearMargin μD τ) μR ρ

/-- Proper PAC learner predicate for $\tau$-margin halfspaces in $E$ outputting unit vectors. -/
def IsProperPACLearnerMarginHalfspaces (A : (Fin n → E × ℝ) → R → E) (μR : Measure R)
    (τ ε δ : ℝ) : Prop := (∀ S r, ‖A S r‖ = 1) ∧ ∀ μD : Measure (E × ℝ), IsProbabilityMeasure μD →
    HasLinearMargin μD τ →
      ((sampleMeasure μD n).prod μR).real {p | ε < misclassificationError μD (A p.1 p.2)} ≤ δ

/-- Proper replicable PAC learner predicate for $\tau$-margin halfspaces in $E$. -/
def IsProperReplicablePACLearner (A : (Fin n → E × ℝ) → R → E) (μR : Measure R)
    (τ ε ρ δ : ℝ) : Prop := IsProperPACLearnerMarginHalfspaces A μR τ ε δ ∧
    IsReplicableOn A (fun μD ↦ HasLinearMargin μD τ) μR ρ

/-- Characterization of `IsPACLearnerMarginHalfspaces`. -/
lemma isPACLearnerMarginHalfspaces_iff (A : (Fin n → E × ℝ) → R → (E → ℝ))
    (μR : Measure R) (τ ε δ : ℝ) : IsPACLearnerMarginHalfspaces A μR τ ε δ ↔
      ∀ μD : Measure (E × ℝ), IsProbabilityMeasure μD → HasLinearMargin μD τ →
        ((sampleMeasure μD n).prod μR).real {p | ε < classifierError μD (A p.1 p.2)} ≤ δ :=
  Iff.rfl

/-- Characterization of `IsReplicablePACLearnerMarginHalfspaces`. -/
@[grind =]
lemma isReplicablePACLearnerMarginHalfspaces_iff
    (A : (Fin n → E × ℝ) → R → (E → ℝ)) (μR : Measure R) (τ ε ρ δ : ℝ) :
    IsReplicablePACLearnerMarginHalfspaces A μR τ ε ρ δ ↔ IsPACLearnerMarginHalfspaces A μR τ ε δ ∧
        IsReplicableOn A (fun μD ↦ HasLinearMargin μD τ) μR ρ := Iff.rfl

/-- Characterization of `IsProperPACLearnerMarginHalfspaces`. -/
lemma isProperPACLearnerMarginHalfspaces_iff (A : (Fin n → E × ℝ) → R → E)
    (μR : Measure R) (τ ε δ : ℝ) : IsProperPACLearnerMarginHalfspaces A μR τ ε δ ↔
      (∀ S r, ‖A S r‖ = 1) ∧ ∀ μD : Measure (E × ℝ), IsProbabilityMeasure μD →
        HasLinearMargin μD τ →
          ((sampleMeasure μD n).prod μR).real {p | ε < misclassificationError μD (A p.1 p.2)} ≤ δ :=
  Iff.rfl

/-- Characterization of `IsProperReplicablePACLearner`. -/
@[grind =]
lemma isProperReplicablePACLearner_iff (A : (Fin n → E × ℝ) → R → E)
    (μR : Measure R) (τ ε ρ δ : ℝ) : IsProperReplicablePACLearner A μR τ ε ρ δ ↔
      IsProperPACLearnerMarginHalfspaces A μR τ ε δ ∧
        IsReplicableOn A (fun μD ↦ HasLinearMargin μD τ) μR ρ := Iff.rfl

/-- Proper-to-improper reduction for PAC learners of $\tau$-margin halfspaces. -/
lemma IsProperPACLearnerMarginHalfspaces.toPACLearner {A : (Fin n → E × ℝ) → R → E}
    {μR : Measure R} {τ ε δ : ℝ} (h : IsProperPACLearnerMarginHalfspaces A μR τ ε δ) :
    IsPACLearnerMarginHalfspaces (fun S r x ↦ halfspaceSign ⟪A S r, x⟫) μR τ ε δ :=
  fun μD hP hM ↦ by
    simpa only [← misclassificationError_eq_classifierError] using h.2 μD hP hM

/-- Proper-to-improper reduction for replicable PAC learners under a finite seed measure. -/
lemma IsProperReplicablePACLearner.toReplicablePACLearner {A : (Fin n → E × ℝ) → R → E}
    {μR : Measure R} [IsFiniteMeasure μR] {τ ε ρ δ : ℝ}
    (h : IsProperReplicablePACLearner A μR τ ε ρ δ) :
    IsReplicablePACLearnerMarginHalfspaces (fun S r x ↦ halfspaceSign ⟪A S r, x⟫) μR τ ε ρ δ :=
  ⟨h.1.toPACLearner, h.2.comp_postprocess (fun w _ x ↦ halfspaceSign ⟪w, x⟫)⟩

/-- Parameter monotonicity for `IsPACLearnerMarginHalfspaces` under a finite seed measure. -/
lemma IsPACLearnerMarginHalfspaces.mono {A : (Fin n → E × ℝ) → R → (E → ℝ)} {μR : Measure R}
    [IsFiniteMeasure μR] {τ₁ τ₂ ε₁ ε₂ δ₁ δ₂ : ℝ} (h : IsPACLearnerMarginHalfspaces A μR τ₁ ε₁ δ₁)
    (hτ : τ₁ ≤ τ₂) (hε : ε₁ ≤ ε₂) (hδ : δ₁ ≤ δ₂) :
    IsPACLearnerMarginHalfspaces A μR τ₂ ε₂ δ₂ := fun μD hProb hMar ↦
  le_trans (measureReal_mono fun _ hp ↦ lt_of_le_of_lt hε hp)
    (le_trans (h μD hProb (hMar.mono hτ)) hδ)

/-- Parameter monotonicity for `IsReplicablePACLearnerMarginHalfspaces`. -/
lemma IsReplicablePACLearnerMarginHalfspaces.mono {A : (Fin n → E × ℝ) → R → (E → ℝ)}
    {μR : Measure R} [IsFiniteMeasure μR] {τ₁ τ₂ ε₁ ε₂ ρ₁ ρ₂ δ₁ δ₂ : ℝ}
    (h : IsReplicablePACLearnerMarginHalfspaces A μR τ₁ ε₁ ρ₁ δ₁)
    (hτ : τ₁ ≤ τ₂) (hε : ε₁ ≤ ε₂) (hρ : ρ₁ ≤ ρ₂) (hδ : δ₁ ≤ δ₂) :
    IsReplicablePACLearnerMarginHalfspaces A μR τ₂ ε₂ ρ₂ δ₂ :=
  ⟨h.1.mono hτ hε hδ, (h.2.mono_family (fun _ hM ↦ hM.mono hτ)).mono hρ⟩

/-- Parameter monotonicity for `IsProperPACLearnerMarginHalfspaces` under a finite seed measure. -/
lemma IsProperPACLearnerMarginHalfspaces.mono {A : (Fin n → E × ℝ) → R → E} {μR : Measure R}
    [IsFiniteMeasure μR] {τ₁ τ₂ ε₁ ε₂ δ₁ δ₂ : ℝ}
    (h : IsProperPACLearnerMarginHalfspaces A μR τ₁ ε₁ δ₁)
    (hτ : τ₁ ≤ τ₂) (hε : ε₁ ≤ ε₂) (hδ : δ₁ ≤ δ₂) :
    IsProperPACLearnerMarginHalfspaces A μR τ₂ ε₂ δ₂ :=
  ⟨h.1, fun μD hProb hMar ↦ le_trans (measureReal_mono fun _ hp ↦ lt_of_le_of_lt hε hp)
    (le_trans (h.2 μD hProb (hMar.mono hτ)) hδ)⟩

/-- Parameter monotonicity for `IsProperReplicablePACLearner` under a finite seed measure. -/
lemma IsProperReplicablePACLearner.mono {A : (Fin n → E × ℝ) → R → E} {μR : Measure R}
    [IsFiniteMeasure μR] {τ₁ τ₂ ε₁ ε₂ ρ₁ ρ₂ δ₁ δ₂ : ℝ}
    (h : IsProperReplicablePACLearner A μR τ₁ ε₁ ρ₁ δ₁)
    (hτ : τ₁ ≤ τ₂) (hε : ε₁ ≤ ε₂) (hρ : ρ₁ ≤ ρ₂) (hδ : δ₁ ≤ δ₂) :
    IsProperReplicablePACLearner A μR τ₂ ε₂ ρ₂ δ₂ :=
  ⟨h.1.mono hτ hε hδ, (h.2.mono_family (fun _ hM ↦ hM.mono hτ)).mono hρ⟩

end PACLearning

section RunningTimeComplexity

/-- Elementary real arithmetic operations ($2d$) for an inner product in $\mathbb{R}^d$. -/
@[expose] def innerProdOps (d : ℕ) : ℕ := 2 * d

/-- Elementary real arithmetic operations ($2d$) for a vector linear step in $\mathbb{R}^d$. -/
@[expose] def vecLinearOps (d : ℕ) : ℕ := 2 * d

/-- Elementary real arithmetic operations ($2kd$) for a $k \times d$ matrix-vector product. -/
@[expose] def matVecOps (k d : ℕ) : ℕ := 2 * k * d

/-- Elementary real arithmetic operations ($4k$) for Alon--Klartag rounding in $\mathbb{R}^k$. -/
@[expose] def akRoundOps (k : ℕ) : ℕ := 4 * k

/-- Total elementary real arithmetic operations for a $k \times d$ project-and-round step. -/
@[expose] def projectAndRoundOps (k d : ℕ) : ℕ :=
  matVecOps k d + akRoundOps k + matVecOps k d + 2 * d

/-- Elementary real arithmetic operations ($2Bd$) for averaging $B$ vectors in $\mathbb{R}^d$. -/
@[expose] def batchAverageOps (B d : ℕ) : ℕ := B * vecLinearOps d

/-- Definitional equation for `innerProdOps`. -/
lemma innerProdOps_def : innerProdOps = fun d ↦ 2 * d := by rfl

/-- Evaluation of `innerProdOps d`. -/
@[grind =]
lemma innerProdOps_eq (d : ℕ) : innerProdOps d = 2 * d := by rfl

/-- Definitional equation for `vecLinearOps`. -/
lemma vecLinearOps_def : vecLinearOps = fun d ↦ 2 * d := by rfl

/-- Evaluation of `vecLinearOps d`. -/
@[grind =]
lemma vecLinearOps_eq (d : ℕ) : vecLinearOps d = 2 * d := by rfl

/-- Definitional equation for `matVecOps`. -/
lemma matVecOps_def : matVecOps = fun k d ↦ 2 * k * d := by rfl

/-- Evaluation of `matVecOps k d`. -/
@[grind =]
lemma matVecOps_eq (k d : ℕ) : matVecOps k d = 2 * k * d := by rfl

/-- Definitional equation for `akRoundOps`. -/
lemma akRoundOps_def : akRoundOps = fun k ↦ 4 * k := by rfl

/-- Evaluation of `akRoundOps k`. -/
@[grind =]
lemma akRoundOps_eq (k : ℕ) : akRoundOps k = 4 * k := by rfl

/-- Definitional equation for `projectAndRoundOps`. -/
lemma projectAndRoundOps_def :
    projectAndRoundOps = fun k d ↦ matVecOps k d + akRoundOps k + matVecOps k d + 2 * d := by rfl

/-- Evaluation of `projectAndRoundOps k d`. -/
@[grind =]
lemma projectAndRoundOps_eq (k d : ℕ) :
    projectAndRoundOps k d = matVecOps k d + akRoundOps k + matVecOps k d + 2 * d := by rfl

/-- Definitional equation for `batchAverageOps`. -/
lemma batchAverageOps_def (B d : ℕ) : batchAverageOps B d = B * vecLinearOps d := by rfl

/-- Evaluation of `batchAverageOps B d`. -/
@[grind =]
lemma batchAverageOps_eq (B d : ℕ) : batchAverageOps B d = B * (2 * d) := by rfl

/-- Explicit expansion `projectAndRoundOps k d = 4 * k * d + 4 * k + 2 * d`. -/
lemma projectAndRoundOps_eq_linear (k d : ℕ) :
    projectAndRoundOps k d = 4 * k * d + 4 * k + 2 * d := by
  simp only [projectAndRoundOps_eq, matVecOps_eq, akRoundOps_eq]
  ring

/-- Upper bound `projectAndRoundOps k d ≤ 10 * (k + 1) * (d + 1)`. -/
lemma projectAndRoundOps_le_ten_mul (k d : ℕ) :
    projectAndRoundOps k d ≤ 10 * (k + 1) * (d + 1) := by
  rw [projectAndRoundOps_eq_linear]
  nlinarith

/-- Pointwise polynomial complexity bound: `0 ≤ cost ≤ C * (max 1 scale) ^ deg`. -/
def IsBoundedByPoly (cost scale : ℝ) (C deg : ℕ) : Prop :=
  0 ≤ cost ∧ cost ≤ (C : ℝ) * (max 1 scale) ^ deg

/-- Characterization of `IsBoundedByPoly cost scale C deg`. -/
@[grind =]
lemma isBoundedByPoly_iff (cost scale : ℝ) (C deg : ℕ) :
    IsBoundedByPoly cost scale C deg ↔ 0 ≤ cost ∧ cost ≤ (C : ℝ) * (max 1 scale) ^ deg := Iff.rfl

/-- `1 ≤ max 1 scale`. -/
lemma one_le_max_one_scale (scale : ℝ) : 1 ≤ max 1 scale := le_max_left 1 scale

/-- `1 ≤ (max 1 scale) ^ deg`. -/
lemma one_le_max_one_scale_pow (scale : ℝ) (deg : ℕ) : 1 ≤ (max 1 scale) ^ deg :=
  one_le_pow₀ (one_le_max_one_scale scale)

/-- Monotonicity of `IsBoundedByPoly` in a non-negative cost argument. -/
lemma IsBoundedByPoly.mono_cost {cost₁ cost₂ scale : ℝ} {C deg : ℕ}
    (h : IsBoundedByPoly cost₂ scale C deg) (h0 : 0 ≤ cost₁) (hle : cost₁ ≤ cost₂) :
    IsBoundedByPoly cost₁ scale C deg := ⟨h0, le_trans hle h.2⟩

/-- Monotonicity of `IsBoundedByPoly` in the scale parameter. -/
lemma IsBoundedByPoly.mono_scale {cost scale₁ scale₂ : ℝ} {C deg : ℕ}
    (h : IsBoundedByPoly cost scale₁ C deg) (hs : scale₁ ≤ scale₂) :
    IsBoundedByPoly cost scale₂ C deg :=
  ⟨h.1, le_trans h.2 <| mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_trans zero_le_one (one_le_max_one_scale scale₁))
      (max_le_max le_rfl hs) deg) (Nat.cast_nonneg C)⟩

/-- Monotonicity of `IsBoundedByPoly` in the constant $C$. -/
lemma IsBoundedByPoly.mono_const {cost scale : ℝ} {C₁ C₂ deg : ℕ}
    (h : IsBoundedByPoly cost scale C₁ deg) (hC : C₁ ≤ C₂) : IsBoundedByPoly cost scale C₂ deg :=
  ⟨h.1, le_trans h.2 <| mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hC)
    (pow_nonneg (le_trans zero_le_one (one_le_max_one_scale scale)) deg)⟩

/-- Monotonicity of `IsBoundedByPoly` in the degree `deg`. -/
lemma IsBoundedByPoly.mono_deg {cost scale : ℝ} {C deg₁ deg₂ : ℕ}
    (h : IsBoundedByPoly cost scale C deg₁) (hdeg : deg₁ ≤ deg₂) :
    IsBoundedByPoly cost scale C deg₂ :=
  ⟨h.1, le_trans h.2 <| mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (one_le_max_one_scale scale) hdeg) (Nat.cast_nonneg C)⟩

/-- Additive closure of `IsBoundedByPoly` at a shared scale. -/
lemma IsBoundedByPoly.add {cost₁ cost₂ scale : ℝ} {C₁ C₂ deg₁ deg₂ : ℕ}
    (h₁ : IsBoundedByPoly cost₁ scale C₁ deg₁) (h₂ : IsBoundedByPoly cost₂ scale C₂ deg₂) :
    IsBoundedByPoly (cost₁ + cost₂) scale (C₁ + C₂) (max deg₁ deg₂) := by
  have h₁' := h₁.mono_deg (le_max_left deg₁ deg₂)
  have h₂' := h₂.mono_deg (le_max_right deg₁ deg₂)
  refine ⟨add_nonneg h₁.1 h₂.1, ?_⟩
  push_cast
  linarith [h₁'.2, h₂'.2]

/-- Multiplicative closure of `IsBoundedByPoly` at a shared scale. -/
lemma IsBoundedByPoly.mul {cost₁ cost₂ scale : ℝ} {C₁ C₂ deg₁ deg₂ : ℕ}
    (h₁ : IsBoundedByPoly cost₁ scale C₁ deg₁) (h₂ : IsBoundedByPoly cost₂ scale C₂ deg₂) :
    IsBoundedByPoly (cost₁ * cost₂) scale (C₁ * C₂) (deg₁ + deg₂) := by
  refine ⟨mul_nonneg h₁.1 h₂.1, ?_⟩
  refine le_trans (mul_le_mul h₁.2 h₂.2 h₂.1 (by positivity)) ?_
  rw [Nat.cast_mul, pow_add]
  linarith

/-- Degree-$0$ polynomial bound for natural numbers $T \le C$. -/
lemma isBoundedByPoly_natCast_const {T C : ℕ} (h : T ≤ C) (scale : ℝ) :
    IsBoundedByPoly (T : ℝ) scale C 0 := by
  refine ⟨Nat.cast_nonneg T, ?_⟩
  simp only [pow_zero, mul_one]
  exact Nat.cast_le.mpr h

/-- Degree-$1$ polynomial bound for natural numbers satisfying $(T : \mathbb{R}) \le C \cdot M$. -/
lemma isBoundedByPoly_natCast_linear {T C : ℕ} {scale : ℝ} (h : (T : ℝ) ≤ (C : ℝ) * scale) :
    IsBoundedByPoly (T : ℝ) scale C 1 := by
  refine ⟨Nat.cast_nonneg T, ?_⟩
  rw [pow_one]
  exact le_trans h (mul_le_mul_of_nonneg_left (le_max_right 1 scale) (Nat.cast_nonneg C))

/-- Linear bound for `innerProdOps d`. -/
lemma isBoundedByPoly_innerProdOps (d : ℕ) : IsBoundedByPoly ↑(innerProdOps d) ↑d 2 1 :=
  isBoundedByPoly_natCast_linear (by simp [innerProdOps_eq])

/-- Linear bound for `vecLinearOps d`. -/
lemma isBoundedByPoly_vecLinearOps (d : ℕ) : IsBoundedByPoly ↑(vecLinearOps d) ↑d 2 1 :=
  isBoundedByPoly_natCast_linear (by simp [vecLinearOps_eq])

/-- Linear bound for `akRoundOps k`. -/
lemma isBoundedByPoly_akRoundOps (k : ℕ) : IsBoundedByPoly ↑(akRoundOps k) ↑k 4 1 :=
  isBoundedByPoly_natCast_linear (by simp [akRoundOps_eq])

/-- Quadratic bound for `matVecOps k d` at scale $k + d$. -/
lemma isBoundedByPoly_matVecOps (k d : ℕ) :
    IsBoundedByPoly (matVecOps k d : ℝ) ((k : ℝ) + (d : ℝ)) 2 2 := by
  refine ⟨Nat.cast_nonneg _, ?_⟩
  have hk : (k : ℝ) ≤ max 1 ((k : ℝ) + (d : ℝ)) :=
    le_trans (by linarith [Nat.cast_nonneg (α := ℝ) d]) (le_max_right 1 _)
  have hd : (d : ℝ) ≤ max 1 ((k : ℝ) + (d : ℝ)) :=
    le_trans (by linarith [Nat.cast_nonneg (α := ℝ) k]) (le_max_right 1 _)
  have hmul : (k : ℝ) * (d : ℝ) ≤ (max 1 ((k : ℝ) + (d : ℝ))) ^ 2 := by
    rw [sq]
    exact mul_le_mul hk hd (Nat.cast_nonneg d) (by positivity)
  simp only [matVecOps_eq, Nat.cast_mul, Nat.cast_ofNat]
  linarith

/-- Quadratic bound for `projectAndRoundOps k d` at scale $k + d$. -/
lemma isBoundedByPoly_projectAndRoundOps (k d : ℕ) :
    IsBoundedByPoly (projectAndRoundOps k d : ℝ) ((k : ℝ) + (d : ℝ)) 10 2 := by
  have hmk := isBoundedByPoly_matVecOps k d
  have hak : IsBoundedByPoly (akRoundOps k : ℝ) ((k : ℝ) + (d : ℝ)) 4 2 :=
    ((isBoundedByPoly_akRoundOps k).mono_scale
      (by linarith [Nat.cast_nonneg (α := ℝ) d])).mono_deg (by norm_num)
  have hd : IsBoundedByPoly ((2 * d : ℕ) : ℝ) ((k : ℝ) + (d : ℝ)) 2 2 :=
    ((isBoundedByPoly_vecLinearOps d).mono_scale
      (by linarith [Nat.cast_nonneg (α := ℝ) k])).mono_deg (by norm_num)
  simpa [projectAndRoundOps_eq] using ((hmk.add hak).add hmk).add hd

/-- Quadratic bound for `batchAverageOps B d` at scale $B + d$. -/
lemma isBoundedByPoly_batchAverageOps (B d : ℕ) :
    IsBoundedByPoly (batchAverageOps B d : ℝ) ((B : ℝ) + (d : ℝ)) 2 2 := by
  have hB : IsBoundedByPoly (B : ℝ) ((B : ℝ) + (d : ℝ)) 1 1 :=
    isBoundedByPoly_natCast_linear (by simp [Nat.cast_nonneg d])
  have hd : IsBoundedByPoly (vecLinearOps d : ℝ) ((B : ℝ) + (d : ℝ)) 2 1 :=
    (isBoundedByPoly_vecLinearOps d).mono_scale (by linarith [Nat.cast_nonneg (α := ℝ) B])
  simpa [batchAverageOps_def] using hB.mul hd

/-- Uniform polynomial complexity bound for $f : \alpha \to \mathbb{N}$ in $\mathrm{scale}$. -/
def IsPolyBounded {α : Type*} (f : α → ℕ) (scale : α → ℝ) : Prop :=
  ∃ C deg : ℕ, 0 < C ∧ ∀ x : α, IsBoundedByPoly (f x : ℝ) (scale x) C deg

/-- Characterization of `IsPolyBounded f scale`. -/
lemma isPolyBounded_iff {α : Type*} (f : α → ℕ) (scale : α → ℝ) :
    IsPolyBounded f scale ↔
      ∃ C deg : ℕ, 0 < C ∧ ∀ x : α, IsBoundedByPoly (f x : ℝ) (scale x) C deg := Iff.rfl

/-- Constant operation counts are polynomially bounded in any scale function. -/
lemma IsPolyBounded.const {α : Type*} (c : ℕ) (scale : α → ℝ) :
    IsPolyBounded (fun _ ↦ c) scale :=
  ⟨c + 1, 0, Nat.succ_pos c, fun x ↦ isBoundedByPoly_natCast_const (Nat.le_succ c) (scale x)⟩

/-- Pointwise domination preserves `IsPolyBounded`. -/
lemma IsPolyBounded.mono_le {α : Type*} {f g : α → ℕ} {scale : α → ℝ}
    (hg : IsPolyBounded g scale) (hle : ∀ x, f x ≤ g x) : IsPolyBounded f scale := by
  rcases hg with ⟨C, deg, hC, hB⟩
  exact ⟨C, deg, hC, fun x ↦ (hB x).mono_cost (Nat.cast_nonneg _) (Nat.cast_le.mpr (hle x))⟩

/-- Scale monotonicity for `IsPolyBounded`. -/
lemma IsPolyBounded.mono_scale {α : Type*} {f : α → ℕ} {scale₁ scale₂ : α → ℝ}
    (hf : IsPolyBounded f scale₁) (hs : ∀ x, scale₁ x ≤ scale₂ x) : IsPolyBounded f scale₂ := by
  rcases hf with ⟨C, deg, hC, hB⟩
  exact ⟨C, deg, hC, fun x ↦ (hB x).mono_scale (hs x)⟩

/-- Pointwise additive closure of `IsPolyBounded`. -/
lemma IsPolyBounded.add {α : Type*} {f g : α → ℕ} {scale : α → ℝ}
    (hf : IsPolyBounded f scale) (hg : IsPolyBounded g scale) :
    IsPolyBounded (fun x ↦ f x + g x) scale := by
  rcases hf with ⟨C₁, deg₁, hC₁, hB₁⟩
  rcases hg with ⟨C₂, deg₂, hC₂, hB₂⟩
  exact ⟨C₁ + C₂, max deg₁ deg₂, add_pos hC₁ hC₂, fun x ↦ by
    simpa only [Nat.cast_add] using (hB₁ x).add (hB₂ x)⟩

/-- Pointwise multiplicative closure of `IsPolyBounded`. -/
lemma IsPolyBounded.mul {α : Type*} {f g : α → ℕ} {scale : α → ℝ}
    (hf : IsPolyBounded f scale) (hg : IsPolyBounded g scale) :
    IsPolyBounded (fun x ↦ f x * g x) scale := by
  rcases hf with ⟨C₁, deg₁, hC₁, hB₁⟩
  rcases hg with ⟨C₂, deg₂, hC₂, hB₂⟩
  exact ⟨C₁ * C₂, deg₁ + deg₂, mul_pos hC₁ hC₂, fun x ↦ by
    simpa only [Nat.cast_mul] using (hB₁ x).mul (hB₂ x)⟩

/-- `projectAndRoundOps` is polynomially bounded in $(k, d) \mapsto k + d$. -/
lemma isPolyBounded_projectAndRoundOps :
    IsPolyBounded (fun p : ℕ × ℕ ↦ projectAndRoundOps p.1 p.2)
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) + (p.2 : ℝ)) :=
  ⟨10, 2, by norm_num, fun p ↦ isBoundedByPoly_projectAndRoundOps p.1 p.2⟩

/-- `batchAverageOps` is polynomially bounded in $(B, d) \mapsto B + d$. -/
lemma isPolyBounded_batchAverageOps :
    IsPolyBounded (fun p : ℕ × ℕ ↦ batchAverageOps p.1 p.2)
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) + (p.2 : ℝ)) :=
  ⟨2, 2, by norm_num, fun p ↦ isBoundedByPoly_batchAverageOps p.1 p.2⟩

/-- Positive witness for `IsBoundedByPoly`. -/
lemma exists_isBoundedByPoly (scale : ℝ) : ∃ cost : ℝ, IsBoundedByPoly cost scale 1 1 :=
  ⟨1, zero_le_one, by simp⟩

/-- Negative witness for `IsBoundedByPoly`: $-1$ never satisfies `IsBoundedByPoly`. -/
lemma not_isBoundedByPoly_neg_one (scale : ℝ) (C deg : ℕ) :
    ¬ IsBoundedByPoly (-1) scale C deg :=
  fun h ↦ by linarith [h.1]

/-- Positive witness for `IsPolyBounded` on $\mathbb{N}$. -/
lemma exists_isPolyBounded : ∃ f : ℕ → ℕ, IsPolyBounded f (fun d : ℕ ↦ ↑d) :=
  ⟨innerProdOps, 2, 1, by norm_num, isBoundedByPoly_innerProdOps⟩

/-- Negative witness for `IsPolyBounded`: $n \mapsto n$ is not bounded at constant scale $1$. -/
lemma not_isPolyBounded_id_const_one : ¬ IsPolyBounded (fun n : ℕ ↦ n) (fun _ : ℕ ↦ 1) := by
  rintro ⟨C, deg, _, hB⟩
  have hC := (hB (C + 1)).2
  simp only [max_self, one_pow, mul_one, Nat.cast_add, Nat.cast_one] at hC
  linarith

end RunningTimeComplexity

section NonVacuity

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

/-- Standard unit vector $e_0 := e^{(1)}_0$ in $\mathbb{R}^1$. -/
noncomputable def stdUnitVecOne : EuclideanSpace ℝ (Fin 1) := canonicalUnitVec 1

/-- Definitional equation for `stdUnitVecOne`. -/
lemma stdUnitVecOne_def : stdUnitVecOne = canonicalUnitVec 1 := by rfl

/-- `‖stdUnitVecOne‖ = 1`. -/
@[simp, grind =]
lemma norm_stdUnitVecOne : ‖stdUnitVecOne‖ = 1 := norm_canonicalUnitVec (by decide)

/-- `⟪stdUnitVecOne, stdUnitVecOne⟫ = 1`. -/
lemma inner_stdUnitVecOne_self : ⟪stdUnitVecOne, stdUnitVecOne⟫ = 1 :=
  inner_canonicalUnitVec_self (by decide)

/-- `stdUnitVecOne ≠ 0`. -/
lemma stdUnitVecOne_ne_zero : stdUnitVecOne ≠ 0 := canonicalUnitVec_ne_zero (by decide)

/-- For $d > 0$ and $\tau \le 1$, $\delta_{(e^{(d)}_0, 1)}$ admits $e^{(d)}_0$ as a
$\tau$-separator. -/
lemma isLinearMarginSeparator_dirac_canonicalUnitVec {d : ℕ} (hd : 0 < d) {τ : ℝ} (hτ : τ ≤ 1) :
    IsLinearMarginSeparator (Measure.dirac (canonicalUnitVec d, (1 : ℝ)))
      (canonicalUnitVec d) τ := by
  refine isLinearMarginSeparator_of_forall_mem (S := {(canonicalUnitVec d, (1 : ℝ))})
    (norm_canonicalUnitVec hd) (by simp) ?_
  intro p hp
  rw [Set.mem_singleton_iff] at hp
  subst hp
  exact ⟨canonicalUnitVec_ne_zero hd, Or.inl rfl,
    by simpa [inner_canonicalUnitVec_self hd, norm_canonicalUnitVec hd] using hτ⟩

/-- Specializing to $d = 1$: $\delta_{(e_0, 1)}$ admits `stdUnitVecOne` as a $\tau$-separator. -/
lemma isLinearMarginSeparator_dirac_stdUnitVecOne {τ : ℝ} (hτ : τ ≤ 1) :
    IsLinearMarginSeparator (Measure.dirac (stdUnitVecOne, (1 : ℝ))) stdUnitVecOne τ :=
  isLinearMarginSeparator_dirac_canonicalUnitVec (by decide) hτ

/-- Nontrivial witness on `EuclideanSpace ℝ (Fin 2)` for `IsLinearMarginSeparator`. -/
lemma isLinearMarginSeparator_dirac_two {τ : ℝ} (hτ : τ ≤ 1) :
    IsLinearMarginSeparator (Measure.dirac (canonicalUnitVec 2, (1 : ℝ))) (canonicalUnitVec 2) τ :=
  isLinearMarginSeparator_dirac_canonicalUnitVec (by decide) hτ

/-- For $d > 0$ and $\tau \le 1$, there exists a probability measure on $\mathbb{R}^d \times
\mathbb{R}$ with linear margin $\tau$. -/
lemma exists_hasLinearMargin_of_le_one_of_pos {d : ℕ} (hd : 0 < d) {τ : ℝ} (hτ : τ ≤ 1) :
    ∃ μD : Measure (EuclideanSpace ℝ (Fin d) × ℝ), IsProbabilityMeasure μD ∧ HasLinearMargin μD τ :=
  ⟨Measure.dirac (canonicalUnitVec d, (1 : ℝ)), inferInstance,
    (isLinearMarginSeparator_dirac_canonicalUnitVec hd hτ).hasLinearMargin⟩

/-- On $\mathbb{R}^1 \times \mathbb{R}$, there exists a probability measure with margin
$\tau \le 1$. -/
lemma exists_hasLinearMargin_of_le_one {τ : ℝ} (hτ : τ ≤ 1) :
    ∃ μD : Measure (EuclideanSpace ℝ (Fin 1) × ℝ), IsProbabilityMeasure μD ∧ HasLinearMargin μD τ :=
  exists_hasLinearMargin_of_le_one_of_pos (by decide) hτ

/-- Nontrivial witness on `EuclideanSpace ℝ (Fin 2)` for `HasLinearMargin`. -/
lemma exists_hasLinearMargin_two {τ : ℝ} (hτ : τ ≤ 1) :
    ∃ μD : Measure (EuclideanSpace ℝ (Fin 2) × ℝ), IsProbabilityMeasure μD ∧ HasLinearMargin μD τ :=
  exists_hasLinearMargin_of_le_one_of_pos (by decide) hτ

/-- For $d > 0$ and $\tau > 0$, $-e^{(d)}_0$ is not a $\tau$-separator for
$\delta_{(e^{(d)}_0, 1)}$. -/
lemma not_isLinearMarginSeparator_neg_canonicalUnitVec {d : ℕ} (hd : 0 < d) {τ : ℝ} (hτ : 0 < τ) :
    ¬ IsLinearMarginSeparator (Measure.dirac (canonicalUnitVec d, (1 : ℝ)))
        (-canonicalUnitVec d) τ := by
  intro hSep
  have hAe := hSep.ae_margin
  simp only [ae_dirac_eq, Filter.eventually_pure] at hAe
  have hIneq := hAe.2.2
  simp only [inner_neg_left, inner_canonicalUnitVec_self hd, norm_canonicalUnitVec hd, div_one,
    mul_neg, mul_one] at hIneq
  linarith

/-- For $\tau > 0$, `-stdUnitVecOne` is not a $\tau$-separator for $\delta_{(e_0, 1)}$. -/
lemma not_isLinearMarginSeparator_neg_stdUnitVecOne {τ : ℝ} (hτ : 0 < τ) :
    ¬ IsLinearMarginSeparator (Measure.dirac (stdUnitVecOne, (1 : ℝ))) (-stdUnitVecOne) τ :=
  not_isLinearMarginSeparator_neg_canonicalUnitVec (by decide) hτ

/-- Nontrivial negative witness on `EuclideanSpace ℝ (Fin 2)` for `IsLinearMarginSeparator`. -/
lemma not_isLinearMarginSeparator_neg_two {τ : ℝ} (hτ : 0 < τ) :
    ¬ IsLinearMarginSeparator (Measure.dirac (canonicalUnitVec 2, (1 : ℝ)))
        (-canonicalUnitVec 2) τ :=
  not_isLinearMarginSeparator_neg_canonicalUnitVec (by decide) hτ

/-- For $\tau > 1$, no probability measure on $E \times \mathbb{R}$ has linear margin $\tau$. -/
lemma not_hasLinearMargin_of_one_lt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μD : Measure (E × ℝ)) [IsProbabilityMeasure μD] {τ : ℝ} (hτ : 1 < τ) :
    ¬ HasLinearMargin μD τ :=
  fun hMar ↦ not_le.mpr hτ hMar.le_one

/-- For $d > 0$, $\rho \ge 0$, and $\delta \ge 1$, the constant `canonicalUnitVec d` learner is a
proper replicable PAC learner. -/
lemma isProperReplicablePACLearner_const_of_one_le {d n : ℕ} (hd : 0 < d) {R : Type*}
    [MeasurableSpace R] (μR : Measure R) [IsProbabilityMeasure μR] (τ ε : ℝ) {ρ δ : ℝ}
    (hρ : 0 ≤ ρ) (hδ : 1 ≤ δ) : IsProperReplicablePACLearner
      (fun (_ : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (_ : R) ↦ canonicalUnitVec d) μR τ ε ρ δ :=
  ⟨⟨fun _ _ ↦ norm_canonicalUnitVec hd, fun _ _ _ ↦ le_trans measureReal_le_one hδ⟩,
    (isReplicableOn_const_sample (fun _ : R ↦ canonicalUnitVec d)
      (fun μD ↦ HasLinearMargin μD τ) μR).mono hρ⟩

/-- Nontrivial positive witness on `EuclideanSpace ℝ (Fin 2)` for `IsProperReplicablePACLearner`. -/
lemma exists_isProperReplicablePACLearner_two :
    ∃ A : (Fin 2 → EuclideanSpace ℝ (Fin 2) × ℝ) → Bool → EuclideanSpace ℝ (Fin 2),
      IsProperReplicablePACLearner A (Measure.dirac true) 1 (1 / 2) (1 / 2) 1 :=
  ⟨fun _ _ ↦ canonicalUnitVec 2,
    isProperReplicablePACLearner_const_of_one_le (by decide) (Measure.dirac true) 1 (1 / 2)
      (by norm_num) le_rfl⟩

/-- Nontrivial positive witness on `EuclideanSpace ℝ (Fin 2)` for
`IsReplicablePACLearnerMarginHalfspaces`. -/
lemma exists_isReplicablePACLearner_two :
    ∃ A : (Fin 2 → EuclideanSpace ℝ (Fin 2) × ℝ) → Bool → (EuclideanSpace ℝ (Fin 2) → ℝ),
      IsReplicablePACLearnerMarginHalfspaces A (Measure.dirac true) 1 (1 / 2) (1 / 2) 2 :=
  ⟨fun _ _ x ↦ halfspaceSign ⟪canonicalUnitVec 2, x⟫,
    ((isProperReplicablePACLearner_const_of_one_le (d := 2) (n := 2) (by decide)
      (Measure.dirac true) (1 / 2) (1 / 4) le_rfl le_rfl).mono
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).toReplicablePACLearner⟩

/-- When $d > 0$, $\tau \le 1$, $\varepsilon < 0$, and $\delta < 1$, no algorithm under a
probability seed measure is a PAC learner for $\tau$-margin halfspaces. -/
lemma not_isPACLearnerMarginHalfspaces_of_neg_eps {d n : ℕ} (hd : 0 < d) {R : Type*}
    [MeasurableSpace R] (A : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → R →
      (EuclideanSpace ℝ (Fin d) → ℝ)) (μR : Measure R) [IsProbabilityMeasure μR] {τ ε δ : ℝ}
    (hτ : τ ≤ 1) (hε : ε < 0) (hδ : δ < 1) : ¬ IsPACLearnerMarginHalfspaces A μR τ ε δ := by
  intro hPAC
  obtain ⟨μD, hProb, hMar⟩ := exists_hasLinearMargin_of_le_one_of_pos hd hτ
  have hBound := hPAC μD hProb hMar
  have hUniv : {p : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × R |
      ε < classifierError μD (A p.1 p.2)} = Set.univ :=
    Set.eq_univ_of_forall fun p ↦ lt_of_lt_of_le hε (classifierError_nonneg μD (A p.1 p.2))
  rw [hUniv, probReal_univ] at hBound
  linarith

/-- On any nonempty seed space $R$, the constant-zero vector algorithm is never a proper PAC
learner. -/
lemma not_isProperPACLearnerMarginHalfspaces_zero {E R : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [MeasurableSpace R] [Nonempty R] {n : ℕ}
    (μR : Measure R) (τ ε δ : ℝ) :
    ¬ IsProperPACLearnerMarginHalfspaces (fun (_ : Fin n → E × ℝ) (_ : R) ↦ (0 : E)) μR τ ε δ := by
  intro hProp
  obtain ⟨r₀⟩ := ‹Nonempty R›
  have hNorm := hProp.1 (fun _ ↦ (0, 0)) r₀
  simp at hNorm

/-- Sample-independent rules `(S, r) ↦ f r` are $0$-replicable for any fixed data measure $\mu_D$
and seed measure $\mu_R$. -/
lemma isReplicableFor_const_sample {X R H : Type*} [MeasurableSpace X] [MeasurableSpace R] {n : ℕ}
    (f : R → H) (μD : Measure X) (μR : Measure R) :
    IsReplicableFor (fun (_ : Fin n → X) r ↦ f r) μD μR 0 :=
  ⟨le_rfl, by simp⟩

private lemma isProbabilityMeasure_uniformBool :
    IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)) :=
  ⟨by simp [ENNReal.inv_two_add_inv_two]⟩

/-- On `Bool` under the uniform distribution with $n = 2$ samples and probability seed $\mu_R$,
`(S, r) ↦ S 0` is not $0$-replicable. -/
lemma not_isReplicableFor_eval_zero {R : Type*} [MeasurableSpace R] (μR : Measure R)
    [IsProbabilityMeasure μR] :
    ¬ IsReplicableFor (fun (S : Fin 2 → Bool) (_ : R) ↦ S 0)
        ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)) μR 0 := by
  intro hFor
  -- Step 1: Equip the uniform Boolean law as a probability measure.
  let μD : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)
  have hProb : IsProbabilityMeasure μD := isProbabilityMeasure_uniformBool
  -- Step 2: Isolate the constant `(true, true) × (false, false)` disagreement event.
  have hSub : ((({fun _ : Fin 2 ↦ true} : Set (Fin 2 → Bool)) ×ˢ
      ({fun _ : Fin 2 ↦ false} : Set (Fin 2 → Bool))) ×ˢ (Set.univ : Set R)) ⊆
      {p | p.1.1 0 ≠ p.1.2 0} := by
    rintro ⟨⟨S, S'⟩, _⟩ ⟨⟨hS, hS'⟩, _⟩
    rw [Set.mem_singleton_iff] at hS hS'
    subst hS hS'
    simp
  have hSing (b : Bool) : (sampleMeasure μD 2).real {fun _ : Fin 2 ↦ b} = (4 : ℝ)⁻¹ := by
    rw [sampleMeasure_real_singleton]
    cases b <;> simp [μD, Measure.real] <;> norm_num
  -- Step 3: Show the disagreement event has positive probability, contradicting `ρ = 0`.
  have hMeasSub : 0 < (((sampleMeasure μD 2).prod (sampleMeasure μD 2)).prod μR).real
      ((({fun _ : Fin 2 ↦ true} : Set (Fin 2 → Bool)) ×ˢ
        ({fun _ : Fin 2 ↦ false} : Set (Fin 2 → Bool))) ×ˢ Set.univ) := by
    rw [measureReal_prod_prod, measureReal_prod_prod, hSing true, hSing false, probReal_univ]
    positivity
  have hLe := measureReal_mono (μ := ((sampleMeasure μD 2).prod (sampleMeasure μD 2)).prod μR) hSub
  linarith [hFor.2]

/-- Sample-independent rules `(S, r) ↦ f r` are universally $0$-replicable under any seed measure
$\mu_R$. -/
lemma isMeasureReplicable_const_sample {X R H : Type*} [MeasurableSpace X] [MeasurableSpace R]
    {n : ℕ} (f : R → H) (μR : Measure R) :
    IsMeasureReplicable (fun (_ : Fin n → X) r ↦ f r) μR 0 :=
  fun μD _ ↦ isReplicableFor_const_sample f μD μR

/-- On `Bool` with $n = 2$ samples and probability seed $\mu_R$, `(S, r) ↦ S 0` is not
universally $0$-replicable. -/
lemma not_isMeasureReplicable_eval_zero {R : Type*} [MeasurableSpace R] (μR : Measure R)
    [IsProbabilityMeasure μR] :
    ¬ IsMeasureReplicable (fun (S : Fin 2 → Bool) (_ : R) ↦ S 0) μR 0 :=
  fun hRep ↦ not_isReplicableFor_eval_zero μR (hRep _ isProbabilityMeasure_uniformBool)

/-- On `Bool` with $n = 2$ samples and probability seed $\mu_R$, `(S, r) ↦ S 0` is not
$0$-replicable on all probability distributions. -/
lemma not_isReplicableOn_eval_zero {R : Type*} [MeasurableSpace R] (μR : Measure R)
    [IsProbabilityMeasure μR] :
    ¬ IsReplicableOn (fun (S : Fin 2 → Bool) (_ : R) ↦ S 0) (fun _ ↦ True) μR 0 :=
  fun hRep ↦ not_isReplicableFor_eval_zero μR (hRep _ isProbabilityMeasure_uniformBool trivial)

/-- On $\mathbb{R}^2$, $\delta_{(e^{(2)}_0, 1)}$ has zero `misclassificationError` under
`canonicalUnitVec 2`. -/
lemma misclassificationError_dirac_two_eq_zero :
    misclassificationError (Measure.dirac (canonicalUnitVec 2, (1 : ℝ))) (canonicalUnitVec 2) = 0 :=
  (isLinearMarginSeparator_dirac_two le_rfl).misclassificationError_eq_zero zero_lt_one

/-- On $\mathbb{R}^2$, $\delta_{(e^{(2)}_0, 1)}$ has zero `nonposMarginError` under
`canonicalUnitVec 2`. -/
lemma nonposMarginError_dirac_two_eq_zero :
    nonposMarginError (Measure.dirac (canonicalUnitVec 2, (1 : ℝ))) (canonicalUnitVec 2) = 0 :=
  (isLinearMarginSeparator_dirac_two le_rfl).nonposMarginError_eq_zero zero_lt_one

/-- Combined operation count `projectAndRoundOps + batchAverageOps` is polynomially bounded in
$(k, d) \mapsto k + d$. -/
lemma isPolyBounded_projectAndRound_add_batchAverage :
    IsPolyBounded (fun p : ℕ × ℕ ↦ projectAndRoundOps p.1 p.2 + batchAverageOps p.1 p.2)
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) + (p.2 : ℝ)) :=
  isPolyBounded_projectAndRoundOps.add isPolyBounded_batchAverageOps

end NonVacuity

end PaperLib.LargeMarginHalfspace
