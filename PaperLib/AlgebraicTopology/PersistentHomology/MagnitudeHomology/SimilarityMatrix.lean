module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef

import TauCeti.Analysis.Matrix.Normed

/-!
# Leinster's Similarity Matrix, Weightings, Positive Spaces, and Neumann-Series Magnitude

This module develops Leinster's similarity matrix $Z_q(x, y) = q^{d(x, y)}$, its off-diagonal part
$A_q = Z_q - I$, weightings $Z_q w = \mathbf{1}$, positive pseudo-metric spaces (in the sense of
Leinster and Meckes), Leinster's metric magnitude $\mathrm{Mag}(X; q)$, strict diagonal-dominance
scales, explicit two-point and four-point witnesses, and Neumann-series invertibility of $Z_q$.

## Main definitions

* `PaperLib.MagnitudeHomology.similarityMatrix`: Leinster's $X \times X$ real similarity matrix
  $Z_q(x, y) = q^{d(x, y)}$ of a pseudo-metric space $X$ at scale $q \in \mathbb{R}$.
* `PaperLib.MagnitudeHomology.offDiagSimilarityMatrix`: strictly off-diagonal part $A_q = Z_q - I$.
* `PaperLib.MagnitudeHomology.IsWeightingVector`: weighting predicate $Z_q w = \mathbf{1}$ on a
  finite pseudo-metric space.
* `PaperLib.MagnitudeHomology.IsPositiveMetricSpace`: Leinster--Meckes positivity ($Z_q$ positive
  definite for all $q \in (0, 1)$).
* `PaperLib.MagnitudeHomology.metricMagnitude`: Leinster's magnitude
  $\mathrm{Mag}(X; q) = \sum_{x, y \in X} (Z_q^{-1})_{x, y}$.
* `PaperLib.MagnitudeHomology.IsStrictlyDiagDominantScale`: strict diagonal-dominance regime
  ($0 < q < 1$ and $\sum_{y \in X} A_q(x, y) < 1$ for all $x \in X$).
* `PaperLib.MagnitudeHomology.TwoPointInt`, `PaperLib.MagnitudeHomology.FirstCoordIntPair`:
  explicit nontrivial two-point unit-distance metric witness and four-point pseudo-metric witness.

## Main results

* `PaperLib.MagnitudeHomology.similarityMatrix_eq_one_add_offDiag`,
  `PaperLib.MagnitudeHomology.IsWeightingVector.sum_eq_sum`,
  `PaperLib.MagnitudeHomology.IsPositiveMetricSpace.isUnit_similarityMatrix`,
  `PaperLib.MagnitudeHomology.metricMagnitude_eq_sum_of_isWeightingVector`: weighting invariance,
  invertibility on positive spaces, and weighting formula for magnitude.
* `PaperLib.MagnitudeHomology.exists_pos_isStrictlyDiagDominantScale`,
  `PaperLib.MagnitudeHomology.IsStrictlyDiagDominantScale.isUnit_similarityMatrix`,
  `PaperLib.MagnitudeHomology.similarityMatrix_inv_apply_eq_tsum_pow`: existence of strict
  diagonal-dominance scales and Neumann-series inversion of $Z_q$.

## References

* T. Leinster, *The magnitude of metric spaces*, Documenta Mathematica 18 (2013), 857--905,
  DOI `10.4171/dm/415`.
* M. W. Meckes, *Positive definite metric spaces*, Positivity 17 (2013), 733--757,
  DOI `10.1007/s11117-012-0202-8`.
-/

public section

namespace PaperLib.MagnitudeHomology

/-! ### Similarity matrix, off-diagonal part, weightings, positivity, and magnitude -/

/-- Leinster's similarity matrix $Z_q(x, y) := q^{d(x, y)}$ of a pseudo-metric space $X$ at scale
parameter $q \in \mathbb{R}$. -/
@[expose] noncomputable def similarityMatrix (X : Type*) [PseudoMetricSpace X] (q : ℝ) :
    Matrix X X ℝ :=
  Matrix.of fun x y ↦ q ^ dist x y

/-- Definitional unfolding of `PaperLib.MagnitudeHomology.similarityMatrix`. -/
lemma similarityMatrix_def (X : Type*) [PseudoMetricSpace X] (q : ℝ) :
    similarityMatrix X q = Matrix.of fun x y ↦ q ^ dist x y := by rfl

/-- Entrywise evaluation of `PaperLib.MagnitudeHomology.similarityMatrix`. -/
@[simp, grind =]
lemma similarityMatrix_apply (X : Type*) [PseudoMetricSpace X] (q : ℝ) (x y : X) :
    similarityMatrix X q x y = q ^ dist x y := by rfl

/-- Every diagonal entry of Leinster's similarity matrix $Z_q$ equals $q^{d(x, x)} = 1$, so its
diagonal vector `Matrix.diag` is the constant function `1`. -/
@[simp]
theorem similarityMatrix_diag (X : Type*) [PseudoMetricSpace X] (q : ℝ) :
    (similarityMatrix X q).diag = 1 := by
  ext x; simp

/-- Leinster's similarity matrix $Z_q$ of any pseudo-metric space $X$ is symmetric because
$d(y, x) = d(x, y)$. -/
theorem isSymm_similarityMatrix (X : Type*) [PseudoMetricSpace X] (q : ℝ) :
    (similarityMatrix X q).IsSymm := by
  ext x y; simp [Matrix.transpose_apply, dist_comm]

/-- The transpose of `PaperLib.MagnitudeHomology.similarityMatrix X q` is itself. -/
@[simp]
lemma transpose_similarityMatrix (X : Type*) [PseudoMetricSpace X] (q : ℝ) :
    (similarityMatrix X q).transpose = similarityMatrix X q :=
  (isSymm_similarityMatrix X q).eq

/-- The strictly off-diagonal similarity matrix $A_q = Z_q - I$ of a pseudo-metric space $X$ at
scale $q \in \mathbb{R}$, with entries $q^{d(x, y)}$ for $x \neq y$ and $0$ on the diagonal. -/
noncomputable def offDiagSimilarityMatrix (X : Type*) [PseudoMetricSpace X] [DecidableEq X]
    (q : ℝ) : Matrix X X ℝ :=
  Matrix.of fun x y ↦ if x = y then 0 else q ^ dist x y

/-- Definitional unfolding of `PaperLib.MagnitudeHomology.offDiagSimilarityMatrix`. -/
lemma offDiagSimilarityMatrix_def (X : Type*) [PseudoMetricSpace X] [DecidableEq X] (q : ℝ) :
    offDiagSimilarityMatrix X q =
      Matrix.of fun x y ↦ if x = y then 0 else q ^ dist x y := by rfl

/-- Entrywise evaluation of `PaperLib.MagnitudeHomology.offDiagSimilarityMatrix`. -/
@[simp, grind =]
lemma offDiagSimilarityMatrix_apply (X : Type*) [PseudoMetricSpace X] [DecidableEq X]
    (q : ℝ) (x y : X) :
    offDiagSimilarityMatrix X q x y = if x = y then 0 else q ^ dist x y := by rfl

/-- Every diagonal entry of `PaperLib.MagnitudeHomology.offDiagSimilarityMatrix X q` vanishes. -/
@[simp]
lemma offDiagSimilarityMatrix_diag (X : Type*) [PseudoMetricSpace X] [DecidableEq X] (q : ℝ) :
    (offDiagSimilarityMatrix X q).diag = 0 := by
  ext x; simp

/-- The off-diagonal similarity matrix $A_q$ of any pseudo-metric space $X$ is symmetric. -/
theorem isSymm_offDiagSimilarityMatrix (X : Type*) [PseudoMetricSpace X] [DecidableEq X]
    (q : ℝ) : (offDiagSimilarityMatrix X q).IsSymm := by
  ext x y
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [Matrix.transpose_apply, hxy, Ne.symm hxy, dist_comm]

/-- For any pseudo-metric space $X$ and nonnegative scale $q \ge 0$, every entry of the
off-diagonal similarity matrix $A_q$ is nonnegative. -/
lemma offDiagSimilarityMatrix_nonneg {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    {q : ℝ} (hq : 0 ≤ q) (x y : X) : 0 ≤ offDiagSimilarityMatrix X q x y := by
  by_cases hxy : x = y <;> simp [hxy, Real.rpow_nonneg hq]

/-- For any pseudo-metric space $X$ with decidable equality and scale $q \in \mathbb{R}$,
Leinster's similarity matrix $Z_q$ decomposes as $Z_q = I + A_q$, where $A_q$ is the off-diagonal
similarity matrix. -/
theorem similarityMatrix_eq_one_add_offDiag (X : Type*) [PseudoMetricSpace X] [DecidableEq X]
    (q : ℝ) : similarityMatrix X q = 1 + offDiagSimilarityMatrix X q := by
  ext x y
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy]

/-- Equivalently, the off-diagonal similarity matrix satisfies $A_q = Z_q - I$. -/
theorem offDiagSimilarityMatrix_eq_sub_one (X : Type*) [PseudoMetricSpace X] [DecidableEq X]
    (q : ℝ) : offDiagSimilarityMatrix X q = similarityMatrix X q - 1 := by
  rw [similarityMatrix_eq_one_add_offDiag, add_sub_cancel_left]

/-- A vector $w : X \to \mathbb{R}$ is a *weighting* on a finite pseudo-metric space $X$ at scale
$q \in \mathbb{R}$ if $Z_q w = \mathbf{1}$ (`(similarityMatrix X q).mulVec w = 1`). -/
def IsWeightingVector {X : Type*} [PseudoMetricSpace X] [Fintype X] (q : ℝ)
    (w : X → ℝ) : Prop :=
  (similarityMatrix X q).mulVec w = 1

/-- Definitional characterization of `PaperLib.MagnitudeHomology.IsWeightingVector`. -/
@[simp, grind =]
lemma isWeightingVector_iff {X : Type*} [PseudoMetricSpace X] [Fintype X] {q : ℝ}
    {w : X → ℝ} :
    IsWeightingVector q w ↔ (similarityMatrix X q).mulVec w = 1 := Iff.rfl

/-- Entrywise characterization of weightings: $w : X \to \mathbb{R}$ is a weighting on $X$ at
scale $q$ if and only if $\sum_{y \in X} q^{d(x, y)} w(y) = 1$ for every $x \in X$. -/
theorem isWeightingVector_iff_sum {X : Type*} [PseudoMetricSpace X] [Fintype X]
    {q : ℝ} {w : X → ℝ} :
    IsWeightingVector q w ↔ ∀ x : X, ∑ y : X, q ^ dist x y * w y = 1 := by
  rw [isWeightingVector_iff, funext_iff]
  simp [Matrix.mulVec, dotProduct]

/-- A pseudo-metric space $X$ is *positive* (in the sense of Leinster--Meckes) if its similarity
matrix $Z_q$ is positive definite (`Matrix.PosDef`) for every scale $q \in (0, 1)$. -/
@[expose] def IsPositiveMetricSpace (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ q : ℝ, 0 < q → q < 1 → (similarityMatrix X q).PosDef

/-- Definitional characterization of `PaperLib.MagnitudeHomology.IsPositiveMetricSpace`. -/
@[grind =]
lemma isPositiveMetricSpace_iff {X : Type*} [PseudoMetricSpace X] :
    IsPositiveMetricSpace X ↔
      ∀ q : ℝ, 0 < q → q < 1 → (similarityMatrix X q).PosDef := Iff.rfl

/-- Leinster's magnitude $\mathrm{Mag}(X; q) := \sum_{x \in X} \sum_{y \in X} (Z_q^{-1})_{x, y}$
of a finite pseudo-metric space $X$ at scale $q \in \mathbb{R}$ (meaningful whenever $Z_q$ is
invertible). -/
noncomputable def metricMagnitude (X : Type*) [PseudoMetricSpace X] [Fintype X] [DecidableEq X]
    (q : ℝ) : ℝ :=
  ∑ x : X, ∑ y : X, (similarityMatrix X q)⁻¹ x y

/-- Definitional unfolding of `PaperLib.MagnitudeHomology.metricMagnitude`. -/
lemma metricMagnitude_def (X : Type*) [PseudoMetricSpace X] [Fintype X] [DecidableEq X] (q : ℝ) :
    metricMagnitude X q = ∑ x : X, ∑ y : X, (similarityMatrix X q)⁻¹ x y := by rfl

/-- Strict diagonal-dominance regime for Leinster's similarity matrix $Z_q = I + A_q$ on a finite
pseudo-metric space $X$: $0 < q < 1$ and $\sum_{y \in X} A_q(x, y) < 1$ for every $x \in X$. -/
def IsStrictlyDiagDominantScale (X : Type*) [PseudoMetricSpace X] [Fintype X] [DecidableEq X]
    (q : ℝ) : Prop :=
  0 < q ∧ q < 1 ∧ ∀ x : X, ∑ y : X, offDiagSimilarityMatrix X q x y < 1

/-- Definitional characterization of `PaperLib.MagnitudeHomology.IsStrictlyDiagDominantScale`. -/
@[grind =]
lemma isStrictlyDiagDominantScale_iff {X : Type*} [PseudoMetricSpace X] [Fintype X]
    [DecidableEq X] {q : ℝ} :
    IsStrictlyDiagDominantScale X q ↔
      0 < q ∧ q < 1 ∧ ∀ x : X, ∑ y : X, offDiagSimilarityMatrix X q x y < 1 := Iff.rfl

/-- Scale positivity $0 < q$ extracted from `IsStrictlyDiagDominantScale X q`. -/
theorem IsStrictlyDiagDominantScale.pos {X : Type*} [PseudoMetricSpace X] [Fintype X]
    [DecidableEq X] {q : ℝ} (hq : IsStrictlyDiagDominantScale X q) : 0 < q := hq.1

/-- Upper bound $q < 1$ extracted from `IsStrictlyDiagDominantScale X q`. -/
theorem IsStrictlyDiagDominantScale.lt_one {X : Type*} [PseudoMetricSpace X] [Fintype X]
    [DecidableEq X] {q : ℝ} (hq : IsStrictlyDiagDominantScale X q) : q < 1 := hq.2.1

/-- Off-diagonal row-sum bound $\sum_{y \in X} A_q(x, y) < 1$ from
`IsStrictlyDiagDominantScale X q`. -/
theorem IsStrictlyDiagDominantScale.sum_offDiag_lt_one {X : Type*} [PseudoMetricSpace X]
    [Fintype X] [DecidableEq X] {q : ℝ} (hq : IsStrictlyDiagDominantScale X q) (x : X) :
    ∑ y : X, offDiagSimilarityMatrix X q x y < 1 := hq.2.2 x

/-! ### Weighting invariance, invertibility on positive spaces, and magnitude via weightings -/

/-- Any two weightings $w_1, w_2$ on a finite pseudo-metric space $X$ at the same scale $q$ have
equal total weight $\sum_{x \in X} w_1(x) = \sum_{x \in X} w_2(x)$, even when $Z_q$ is singular. -/
theorem IsWeightingVector.sum_eq_sum {X : Type*} [PseudoMetricSpace X] [Fintype X] {q : ℝ}
    {w₁ w₂ : X → ℝ} (hw₁ : IsWeightingVector q w₁) (hw₂ : IsWeightingVector q w₂) :
    ∑ x : X, w₁ x = ∑ x : X, w₂ x := by
  calc
    ∑ x : X, w₁ x = ∑ x : X, (∑ y : X, q ^ dist x y * w₂ y) * w₁ x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [isWeightingVector_iff_sum.mp hw₂ x, one_mul]
    _ = ∑ y : X, (∑ x : X, q ^ dist y x * w₁ x) * w₂ y := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      rw [dist_comm]; ring
    _ = ∑ y : X, w₂ y := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [isWeightingVector_iff_sum.mp hw₁ y, one_mul]

/-- Every positive finite pseudo-metric space $X$ has invertible similarity matrix $Z_q$ for all
scales $q \in (0, 1)$. -/
theorem IsPositiveMetricSpace.isUnit_similarityMatrix {X : Type*} [PseudoMetricSpace X]
    [Fintype X] [DecidableEq X] (hpos : IsPositiveMetricSpace X) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) : IsUnit (similarityMatrix X q) :=
  (hpos q hq0 hq1).isUnit

/-- When $Z_q$ is invertible on a finite pseudo-metric space $X$, the vector $Z_q^{-1} \mathbf{1}$
is a weighting at scale $q$. -/
theorem isWeightingVector_inv_mulVec_one {X : Type*} [PseudoMetricSpace X] [Fintype X]
    [DecidableEq X] {q : ℝ} (hu : IsUnit (similarityMatrix X q)) :
    IsWeightingVector q ((similarityMatrix X q)⁻¹.mulVec 1) := by
  have hdet : IsUnit (similarityMatrix X q).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  rw [isWeightingVector_iff, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec]

/-- When $Z_q$ is invertible on a finite pseudo-metric space $X$, every weighting $w$ at scale $q$
equals $Z_q^{-1} \mathbf{1}$. -/
theorem IsWeightingVector.eq_inv_mulVec_one {X : Type*} [PseudoMetricSpace X] [Fintype X]
    [DecidableEq X] {q : ℝ} {w : X → ℝ} (hw : IsWeightingVector q w)
    (hu : IsUnit (similarityMatrix X q)) :
    w = (similarityMatrix X q)⁻¹.mulVec 1 := by
  have hdet : IsUnit (similarityMatrix X q).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have h := congrArg (similarityMatrix X q)⁻¹.mulVec (isWeightingVector_iff.mp hw)
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at h

/-- When the similarity matrix $Z_q$ of a finite pseudo-metric space $X$ is invertible and $w$ is a
weighting at scale $q$, the magnitude $\mathrm{Mag}(X; q)$ equals $\sum_{x \in X} w(x)$. -/
theorem metricMagnitude_eq_sum_of_isWeightingVector {X : Type*} [PseudoMetricSpace X] [Fintype X]
    [DecidableEq X] {q : ℝ} (hu : IsUnit (similarityMatrix X q)) {w : X → ℝ}
    (hw : IsWeightingVector q w) :
    metricMagnitude X q = ∑ x : X, w x := by
  rw [hw.eq_inv_mulVec_one hu, metricMagnitude_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [Matrix.mulVec, dotProduct]

/-! ### Explicit two-point and four-point witnesses -/

/-- The two-point integer metric subspace $\{0, 1\} \subset \mathbb{Z}$ of unit diameter
$d(0, 1) = 1$. -/
abbrev TwoPointInt : Type := ↥(Finset.Icc (0 : ℤ) 1)

namespace TwoPointInt

/-- `TwoPointInt` has two distinct points $0$ and $1$. -/
instance instNontrivial : Nontrivial TwoPointInt :=
  ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩

end TwoPointInt

private lemma twoPointInt_cases (x : TwoPointInt) :
    x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ := by
  rcases x with ⟨n, hn⟩
  rw [Finset.mem_Icc] at hn
  have : n = 0 ∨ n = 1 := by omega
  rcases this with rfl | rfl <;> simp

private lemma sum_twoPointInt (f : TwoPointInt → ℝ) :
    (∑ x : TwoPointInt, f x) = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  have huniv : (Finset.univ : Finset TwoPointInt) = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
    decide
  rw [huniv, Finset.sum_pair (by decide)]

private lemma dist_twoPointInt_zero_one :
    dist (⟨0, by decide⟩ : TwoPointInt) ⟨1, by decide⟩ = 1 := by
  simp [Subtype.dist_eq]

/-- Non-vacuity witness: on `TwoPointInt`, the constant vector $(1 + q)^{-1}$ is a weighting at
every scale $q \neq -1$. -/
theorem isWeightingVector_twoPointInt {q : ℝ} (hq : q ≠ -1) :
    IsWeightingVector (X := TwoPointInt) q (fun _ ↦ (1 + q)⁻¹) := by
  rw [isWeightingVector_iff_sum]
  have h1q : 1 + q ≠ 0 := by intro h; exact hq (by linarith)
  intro x
  rw [sum_twoPointInt]
  rcases twoPointInt_cases x with rfl | rfl
  · rw [dist_self, Real.rpow_zero, dist_twoPointInt_zero_one, Real.rpow_one]
    field_simp [h1q]
  · rw [dist_comm, dist_twoPointInt_zero_one, Real.rpow_one, dist_self, Real.rpow_zero]
    field_simp [h1q]; ring

/-- Non-tautology witness: on any nonempty finite pseudo-metric space $X$, the zero vector is not a
weighting at any scale $q \in \mathbb{R}$. -/
theorem not_isWeightingVector_zero (X : Type*) [PseudoMetricSpace X] [Fintype X] [Nonempty X]
    (q : ℝ) : ¬ IsWeightingVector (X := X) q 0 := by
  rw [isWeightingVector_iff, Matrix.mulVec_zero]
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  have hx := congrFun h x
  norm_num at hx

/-- Non-vacuity witness: the two-point unit-distance subspace `TwoPointInt` is a positive metric
space. -/
theorem isPositiveMetricSpace_twoPointInt : IsPositiveMetricSpace TwoPointInt := by
  intro q hq0 hq1
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · ext i j; simp [Matrix.conjTranspose_apply, dist_comm]
  · let p0 : TwoPointInt := ⟨0, by decide⟩
    let p1 : TwoPointInt := ⟨1, by decide⟩
    have hne : v p0 ≠ 0 ∨ v p1 ≠ 0 := by
      by_contra h
      refine hv (funext fun x ↦ ?_)
      rcases twoPointInt_cases x with rfl | rfl <;> tauto
    have hsq : 0 < v p0 ^ 2 + v p1 ^ 2 := by
      rcases hne with h0 | h1
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
    have hquad : star v ⬝ᵥ (similarityMatrix TwoPointInt q).mulVec v =
        (1 - q) * (v p0 ^ 2 + v p1 ^ 2) + q * (v p0 + v p1) ^ 2 := by
      change ∑ a : TwoPointInt, v a * (∑ b : TwoPointInt, q ^ dist a b * v b) = _
      rw [sum_twoPointInt]
      simp only [sum_twoPointInt, p0, p1, dist_self, Real.rpow_zero, dist_comm p1 p0,
        dist_twoPointInt_zero_one, Real.rpow_one]
      ring
    rw [hquad]
    exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hsq)
      (mul_nonneg hq0.le (sq_nonneg _))

/-- Explicit magnitude of the two-point unit-distance space `TwoPointInt`: for every
$q \in \mathbb{R} \setminus \{-1, 1\}$, $\mathrm{Mag}(\{0, 1\}; q) = \frac{2}{1 + q}$. -/
theorem metricMagnitude_twoPointInt {q : ℝ} (hqneg : q ≠ -1) (hq1 : q ≠ 1) :
    metricMagnitude TwoPointInt q = 2 / (1 + q) := by
  have h1q2 : 1 - q ^ 2 ≠ 0 := by
    intro h
    rcases sq_eq_one_iff.mp (by linarith : q ^ 2 = 1) with rfl | rfl <;> contradiction
  have hu : IsUnit (similarityMatrix TwoPointInt q) := by
    let B : Matrix TwoPointInt TwoPointInt ℝ :=
      Matrix.of fun x y ↦ if x = y then (1 - q ^ 2)⁻¹ else -q * (1 - q ^ 2)⁻¹
    have hmul : similarityMatrix TwoPointInt q * B = 1 := by
      ext x y
      rw [Matrix.mul_apply, sum_twoPointInt]
      rcases twoPointInt_cases x with rfl | rfl <;> rcases twoPointInt_cases y with rfl | rfl <;>
        · simp only [B, similarityMatrix_apply, Matrix.of_apply, Matrix.one_apply, dist_self,
            dist_comm (⟨1, by decide⟩ : TwoPointInt) ⟨0, by decide⟩,
            dist_twoPointInt_zero_one, Real.rpow_zero, Real.rpow_one, ↓reduceIte,
            Subtype.mk.injEq, zero_ne_one, one_ne_zero]
          field_simp [h1q2]
          ring
    exact ⟨⟨similarityMatrix TwoPointInt q, B, hmul, mul_eq_one_comm.mp hmul⟩, rfl⟩
  rw [metricMagnitude_eq_sum_of_isWeightingVector hu (isWeightingVector_twoPointInt hqneg),
    sum_twoPointInt]
  ring

/-- The four-point integer grid $\{0, 1\}^2$ equipped with the first-coordinate pseudo-metric
$d((a_1, b_1), (a_2, b_2)) = |a_1 - a_2|$, in which $(0, 0)$ and $(0, 1)$ have distance $0$. -/
@[ext]
structure FirstCoordIntPair where
  /-- First grid coordinate determining the pseudo-metric distance. -/
  fst : TwoPointInt
  /-- Second grid coordinate along zero-distance fibers. -/
  snd : TwoPointInt
  deriving Fintype

namespace FirstCoordIntPair

/-- Transparent decidable equality on `FirstCoordIntPair` so `decide` reduces across modules. -/
instance instDecidableEq : DecidableEq FirstCoordIntPair
  | ⟨a₁, b₁⟩, ⟨a₂, b₂⟩ =>
    if h₁ : a₁ = a₂ then
      if h₂ : b₁ = b₂ then isTrue (by subst h₁; subst h₂; rfl)
      else isFalse fun h ↦ h₂ (by cases h; rfl)
    else isFalse fun h ↦ h₁ (by cases h; rfl)

end FirstCoordIntPair

private def firstCoordZeroZero : FirstCoordIntPair := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩

private def firstCoordZeroOne : FirstCoordIntPair := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩

private lemma firstCoordZeroZero_ne_zeroOne : firstCoordZeroZero ≠ firstCoordZeroOne := by decide

namespace FirstCoordIntPair

/-- `FirstCoordIntPair` is nontrivial since $(0, 0) \neq (0, 1)$. -/
instance instNontrivial : Nontrivial FirstCoordIntPair :=
  ⟨firstCoordZeroZero, firstCoordZeroOne, firstCoordZeroZero_ne_zeroOne⟩

/-- First-coordinate pullback pseudo-metric space structure on `FirstCoordIntPair`. -/
instance instPseudoMetricSpace : PseudoMetricSpace FirstCoordIntPair :=
  PseudoMetricSpace.induced FirstCoordIntPair.fst inferInstance

end FirstCoordIntPair

/-- Non-tautology witness: `FirstCoordIntPair` is not a positive pseudo-metric space because
distinct points at distance $0$ yield a nontrivial kernel vector of $Z_{1 / 2}$. -/
theorem not_isPositiveMetricSpace_firstCoordIntPair :
    ¬ IsPositiveMetricSpace FirstCoordIntPair := by
  intro hpos
  have hpd := (Matrix.posDef_iff_dotProduct_mulVec.mp
    (hpos (1 / 2) (by norm_num) (by norm_num))).2
  let v : FirstCoordIntPair → ℝ := fun p ↦
    if p = firstCoordZeroZero then 1 else if p = firstCoordZeroOne then -1 else 0
  have hv : v ≠ 0 := fun h ↦ by have ha := congrFun h firstCoordZeroZero; simp [v] at ha
  have hlt := hpd hv
  have hmv : (similarityMatrix FirstCoordIntPair (1 / 2)).mulVec v = 0 := by
    ext p
    have hsum : ∀ r : FirstCoordIntPair,
        r ∉ ({firstCoordZeroZero, firstCoordZeroOne} : Finset FirstCoordIntPair) →
        similarityMatrix FirstCoordIntPair (1 / 2) p r * v r = 0 := by
      intro r hr
      have hra : r ≠ firstCoordZeroZero := fun h ↦ hr (by simp [h])
      have hrb : r ≠ firstCoordZeroOne := fun h ↦ hr (by simp [h])
      simp [v, hra, hrb]
    change ∑ r : FirstCoordIntPair, similarityMatrix FirstCoordIntPair (1 / 2) p r * v r = 0
    rw [← Finset.sum_subset (Finset.subset_univ {firstCoordZeroZero, firstCoordZeroOne})
        (fun r _ hr ↦ hsum r hr),
      Finset.sum_pair firstCoordZeroZero_ne_zeroOne]
    have hd : dist p firstCoordZeroZero = dist p firstCoordZeroOne := rfl
    simp [v, firstCoordZeroZero_ne_zeroOne.symm, hd]
  rw [hmv, dotProduct_zero] at hlt
  exact lt_irrefl 0 hlt

/-! ### Strict diagonal dominance and Neumann-series invertibility -/

/-- Non-vacuity witness: $q = 1 / 2$ satisfies strict diagonal dominance on `TwoPointInt`. -/
theorem isStrictlyDiagDominantScale_twoPointInt :
    IsStrictlyDiagDominantScale TwoPointInt (1 / 2) := by
  rw [isStrictlyDiagDominantScale_iff]
  refine ⟨by norm_num, by norm_num, fun x ↦ ?_⟩
  rw [sum_twoPointInt]
  rcases twoPointInt_cases x with rfl | rfl <;>
    · simp only [offDiagSimilarityMatrix_apply, Subtype.mk.injEq, Subtype.dist_eq, Int.dist_eq]
      norm_num

/-- Non-tautology witness: $q = 2$ fails `IsStrictlyDiagDominantScale` on every finite
pseudo-metric space. -/
theorem not_isStrictlyDiagDominantScale_two (X : Type*) [PseudoMetricSpace X] [Fintype X]
    [DecidableEq X] : ¬ IsStrictlyDiagDominantScale X 2 := by
  rw [isStrictlyDiagDominantScale_iff]; norm_num

/-- Sharpness witness for metric separation: on the finite pseudo-metric space `FirstCoordIntPair`,
no real scale $q \in \mathbb{R}$ satisfies `IsStrictlyDiagDominantScale`. -/
theorem not_isStrictlyDiagDominantScale_firstCoordIntPair (q : ℝ) :
    ¬ IsStrictlyDiagDominantScale FirstCoordIntPair q := by
  intro hq
  rcases isStrictlyDiagDominantScale_iff.mp hq with ⟨hq0, _, hdom⟩
  have hle : offDiagSimilarityMatrix FirstCoordIntPair q firstCoordZeroZero firstCoordZeroOne ≤
      ∑ y : FirstCoordIntPair, offDiagSimilarityMatrix FirstCoordIntPair q firstCoordZeroZero y :=
    Finset.single_le_sum
      (fun y _ ↦ offDiagSimilarityMatrix_nonneg hq0.le firstCoordZeroZero y)
      (Finset.mem_univ firstCoordZeroOne)
  have hd : dist firstCoordZeroZero firstCoordZeroOne = 0 := dist_self firstCoordZeroZero.fst
  have hab_val :
      offDiagSimilarityMatrix FirstCoordIntPair q firstCoordZeroZero firstCoordZeroOne = 1 := by
    simp [firstCoordZeroZero_ne_zeroOne, hd]
  linarith [hdom firstCoordZeroZero]

/-- Every finite metric space $X$ admits a threshold $q_0 \in (0, 1]$ such that every scale
$q \in (0, q_0)$ satisfies `IsStrictlyDiagDominantScale X q`. -/
theorem exists_pos_isStrictlyDiagDominantScale (X : Type*) [MetricSpace X] [Fintype X]
    [DecidableEq X] :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ ≤ 1 ∧
      ∀ q : ℝ, 0 < q → q < q₀ → IsStrictlyDiagDominantScale X q := by
  by_cases hsub : Subsingleton X
  · refine ⟨1, zero_lt_one, le_rfl, fun q hq0 hq1 ↦ ⟨hq0, hq1, fun x ↦ ?_⟩⟩
    have hzero : ∑ y : X, offDiagSimilarityMatrix X q x y = 0 :=
      Finset.sum_eq_zero fun y _ ↦ by simp [hsub.elim x y]
    linarith
  · have : Nontrivial X := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨x₀, y₀, hxy₀⟩ := exists_pair_ne X
    let S : Finset (X × X) := Finset.univ.filter fun p : X × X ↦ p.1 ≠ p.2
    have hS : S.Nonempty :=
      ⟨(x₀, y₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy₀⟩⟩
    let distPair : X × X → ℝ := fun p ↦ dist p.1 p.2
    let m : ℝ := S.inf' hS distPair
    have hm_pos : 0 < m :=
      (Finset.lt_inf'_iff hS).mpr fun p hp ↦ dist_pos.mpr (Finset.mem_filter.mp hp).2
    have hcard_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
    let b : ℝ := (2 * (Fintype.card X : ℝ))⁻¹ ^ m⁻¹
    have hb_pos : 0 < b := Real.rpow_pos_of_pos (inv_pos.mpr (by positivity)) _
    let q₀ : ℝ := min (1 / 2) b
    refine ⟨q₀, lt_min (by norm_num) hb_pos, (min_le_left _ _).trans (by norm_num),
      fun q hq0 hq_lt ↦ ⟨hq0, hq_lt.trans_le ((min_le_left _ _).trans (by norm_num)),
        fun x ↦ ?_⟩⟩
    have hq1 : q < 1 := hq_lt.trans_le ((min_le_left _ _).trans (by norm_num))
    have hqb : q < b := hq_lt.trans_le (min_le_right _ _)
    have hqm : q ^ m < (2 * (Fintype.card X : ℝ))⁻¹ := by
      calc
        q ^ m < b ^ m := Real.rpow_lt_rpow hq0.le hqb hm_pos
        _ = (2 * (Fintype.card X : ℝ))⁻¹ := by
          dsimp [b]
          rw [← Real.rpow_mul (inv_nonneg.mpr (by positivity)), inv_mul_cancel₀ hm_pos.ne',
            Real.rpow_one]
    calc
      ∑ y : X, offDiagSimilarityMatrix X q x y ≤
          ∑ _ : X, (2 * (Fintype.card X : ℝ))⁻¹ := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          by_cases hxy : x = y
          · subst hxy; simp
          · simp only [offDiagSimilarityMatrix_apply, hxy, ↓reduceIte]
            have hmem : (x, y) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ (x, y), hxy⟩
            exact (Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le
              (Finset.inf'_le distPair hmem)).trans hqm.le
      _ = 1 / 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp [hcard_pos.ne']
      _ < 1 := by norm_num

/-- For any finite pseudo-metric space $X$ and nonnegative scale $q \ge 0$, every entry of every
power $A_q^k$ ($k \in \mathbb{N}$) of the off-diagonal similarity matrix is nonnegative. -/
theorem offDiagSimilarityMatrix_pow_nonneg {X : Type*} [PseudoMetricSpace X] [Fintype X]
    [DecidableEq X] {q : ℝ} (hq : 0 ≤ q) (k : ℕ) (x y : X) :
    0 ≤ (offDiagSimilarityMatrix X q ^ k) x y := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero]
    by_cases hxy : x = y <;> simp [Matrix.one_apply, hxy]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (offDiagSimilarityMatrix_nonneg hq x z) (ih z)

section NeumannSeries

open scoped Matrix.Norms.Operator

private lemma norm_offDiagSimilarityMatrix_lt_one {X : Type*} [PseudoMetricSpace X] [Fintype X]
    [DecidableEq X] {q : ℝ} (hq : IsStrictlyDiagDominantScale X q) :
    ‖offDiagSimilarityMatrix X q‖ < 1 := by
  rw [Matrix.linfty_opNorm_def, ← NNReal.coe_one, NNReal.coe_lt_coe,
    Finset.sup_lt_iff zero_lt_one]
  intro x _
  rw [← NNReal.coe_lt_coe, NNReal.coe_sum, NNReal.coe_one]
  have hsum : ∑ y : X, (‖offDiagSimilarityMatrix X q x y‖₊ : ℝ) =
      ∑ y : X, offDiagSimilarityMatrix X q x y :=
    Finset.sum_congr rfl fun y _ ↦ by
      rw [coe_nnNorm, Real.norm_of_nonneg (offDiagSimilarityMatrix_nonneg hq.pos.le x y)]
  rw [hsum]
  exact hq.sum_offDiag_lt_one x

private def matrixEntryAddMonoidHom {X : Type*} (x y : X) : Matrix X X ℝ →+ ℝ where
  toFun M := M x y
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma continuous_matrixEntryAddMonoidHom {X : Type*} [Fintype X] (x y : X) :
    @Continuous (Matrix X X ℝ) ℝ (Matrix.linftyOpTopologicalSpace X X ℝ) _
      (matrixEntryAddMonoidHom x y) :=
  Matrix.linftyOpTopologicalSpace_eq X X ℝ ▸ (continuous_apply y).comp (continuous_apply x)

/-- Under strict diagonal dominance (`IsStrictlyDiagDominantScale X q`) on a finite pseudo-metric
space $X$, the matrix-power entries $k \mapsto (A_q^k)(x, y)$ form a summable series for every
$x, y \in X$. -/
theorem summable_offDiagSimilarityMatrix_pow {X : Type*} [PseudoMetricSpace X] [Fintype X]
    [DecidableEq X] {q : ℝ} (hq : IsStrictlyDiagDominantScale X q) (x y : X) :
    Summable fun k : ℕ ↦ (offDiagSimilarityMatrix X q ^ k) x y :=
  (summable_geometric_of_norm_lt_one (norm_offDiagSimilarityMatrix_lt_one hq)).map
    (matrixEntryAddMonoidHom x y) (continuous_matrixEntryAddMonoidHom x y)

private lemma hasSum_neg_one_pow_mul_offDiagSimilarityMatrix_pow {X : Type*}
    [PseudoMetricSpace X] [Fintype X] [DecidableEq X] {q : ℝ}
    (hq : IsStrictlyDiagDominantScale X q) (x y : X) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * (offDiagSimilarityMatrix X q ^ k) x y)
      ((similarityMatrix X q)⁻¹ x y) := by
  have hneg : ‖-offDiagSimilarityMatrix X q‖ < 1 := by
    simpa using norm_offDiagSimilarityMatrix_lt_one hq
  have hsum := (hasSum_geom_series_inverse (-offDiagSimilarityMatrix X q) hneg).map
    (matrixEntryAddMonoidHom x y) (continuous_matrixEntryAddMonoidHom x y)
  have hsub : 1 - (-offDiagSimilarityMatrix X q) = similarityMatrix X q := by
    rw [sub_neg_eq_add, similarityMatrix_eq_one_add_offDiag]
  rw [hsub, ← Matrix.nonsing_inv_eq_ringInverse] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  change _ = ((-offDiagSimilarityMatrix X q) ^ k) x y
  rw [← neg_one_smul ℝ (offDiagSimilarityMatrix X q), smul_pow, Matrix.smul_apply, smul_eq_mul]

/-- Under strict diagonal dominance (`IsStrictlyDiagDominantScale X q`) on a finite pseudo-metric
space $X$, the alternating Neumann series $k \mapsto (-1)^k (A_q^k)(x, y)$ is summable for all
$x, y \in X$. -/
theorem summable_neg_one_pow_mul_offDiagSimilarityMatrix_pow {X : Type*} [PseudoMetricSpace X]
    [Fintype X] [DecidableEq X] {q : ℝ} (hq : IsStrictlyDiagDominantScale X q) (x y : X) :
    Summable fun k : ℕ ↦ (-1 : ℝ) ^ k * (offDiagSimilarityMatrix X q ^ k) x y :=
  (hasSum_neg_one_pow_mul_offDiagSimilarityMatrix_pow hq x y).summable

/-- Under strict diagonal dominance (`IsStrictlyDiagDominantScale X q`) on a finite pseudo-metric
space $X$, Leinster's similarity matrix $Z_q$ is invertible. -/
theorem IsStrictlyDiagDominantScale.isUnit_similarityMatrix {X : Type*} [PseudoMetricSpace X]
    [Fintype X] [DecidableEq X] {q : ℝ} (hq : IsStrictlyDiagDominantScale X q) :
    IsUnit (similarityMatrix X q) := by
  rw [similarityMatrix_eq_one_add_offDiag, ← sub_neg_eq_add]
  exact isUnit_one_sub_of_norm_lt_one (by simpa using norm_offDiagSimilarityMatrix_lt_one hq)

/-- Entrywise Neumann-series formula for $Z_q^{-1}$: under `IsStrictlyDiagDominantScale X q` on a
finite pseudo-metric space $X$,
$(Z_q^{-1})(x, y) = \sum'_{k \in \mathbb{N}} (-1)^k (A_q^k)(x, y)$. -/
theorem similarityMatrix_inv_apply_eq_tsum_pow {X : Type*} [PseudoMetricSpace X] [Fintype X]
    [DecidableEq X] {q : ℝ} (hq : IsStrictlyDiagDominantScale X q) (x y : X) :
    (similarityMatrix X q)⁻¹ x y =
      ∑' k : ℕ, (-1 : ℝ) ^ k * (offDiagSimilarityMatrix X q ^ k) x y :=
  (hasSum_neg_one_pow_mul_offDiagSimilarityMatrix_pow hq x y).tsum_eq.symm

end NeumannSeries

end PaperLib.MagnitudeHomology
