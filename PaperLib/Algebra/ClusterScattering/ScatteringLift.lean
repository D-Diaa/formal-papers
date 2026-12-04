module

public import PaperLib.Algebra.ClusterScattering.TropicalSeed

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unimodular Lifts, Weighted Pairings, and Linear Mutation Maps

This module establishes the integer and rational lattice scaffolding needed to construct cluster
scattering diagrams and prove Gross–Hacking–Keel–Kontsevich (GHKK) $c$-vector sign coherence:

1. **Unimodular skew-symmetrizable lift**: embeds any skew-symmetrizable square integer matrix
   `B₀ : Matrix I I ℤ` with symmetrizer `d : I → ℤ` into the unimodular skew-symmetrizable block
   matrix `unimodularLiftMatrix B₀ = fromBlocks B₀ (-1) 1 0` on `I ⊕ I`, proving that sign
   coherence of `unimodularLiftMatrix B₀` implies `HasSignCoherentYSeedPattern B₀`.
2. **Dual-lattice divisibility and symplectic invariance**: proves unconditionally that the
   rescaled $c$-matrix rows span an invariant $\mathbb{Z}$-lattice (yielding `d j = d k` whenever
   a $c$-vector equals `± Pi.single k 1`), and that the $c$-matrix at any word `u` pulls back the
   initial skew form `scSkewForm B₀ d` to `scSkewForm (matrixAtWord B₀ u) d`.
3. **Weighted pairings, `pStar`, and Poisson brackets**: introduces `weightedDot`, `weightedDotQ`,
   `scSkewForm`, `pStar`, `pStarInv`, and `poissonPairing` for unimodular skew-symmetrizable
   matrices.
4. **Piecewise-linear mutation maps**: defines the involutive lattice maps `mutDualNeg`,
   `mutDualPos` (and their rational extensions) together with their `weightedDot`-adjoints
   `mutPrimalNeg`, `mutPrimalPos`, proves they preserve `scSkewForm` and intertwine `pStar`, and
   deduces `(squareMatrixMutation B k).det = B.det`.

## Main declarations

- `TauCeti.unimodularLiftMatrix`, `TauCeti.unimodularLiftSymmetrizer`, `TauCeti.unimodularLiftInv`,
  `TauCeti.unimodularLiftMatrix_mul_inv`, `TauCeti.isUnit_det_unimodularLiftMatrix`,
  `TauCeti.isSkewSymmetrizer_unimodularLiftMatrix`,
  `TauCeti.hasSignCoherentYSeedPattern_of_unimodularLift`
- `TauCeti.cVector_symmetrizer_eq`, `TauCeti.scSkewForm_cMatrix`
- `TauCeti.weightedDot`, `TauCeti.weightedDotQ`, `TauCeti.scSkewForm`, `TauCeti.pStar`,
  `TauCeti.pStarQ`, `TauCeti.pStarInv`, `TauCeti.poissonPairing`, `TauCeti.scSkewForm_skew`,
  `TauCeti.weightedDot_pStar_eq_scSkewForm`, `TauCeti.poissonPairing_skew`
- `TauCeti.mutDualNeg`, `TauCeti.mutDualPos`, `TauCeti.mutDualNegQ`, `TauCeti.mutDualPosQ`,
  `TauCeti.mutPrimalNeg`, `TauCeti.mutPrimalPos`, `TauCeti.mutDualNeg_sub_mutDualPos`,
  `TauCeti.weightedDot_mutPrimalNeg`, `TauCeti.weightedDot_mutPrimalPos`,
  `TauCeti.scSkewForm_mutPrimalNeg`, `TauCeti.scSkewForm_mutPrimalPos`,
  `TauCeti.mutDualNeg_pStar_mutPrimalNeg`, `TauCeti.mutDualPos_pStar_mutPrimalPos`,
  `TauCeti.det_squareMatrixMutation`, `TauCeti.isUnit_det_squareMatrixMutation`,
  `TauCeti.poissonPairing_mutDualNeg`, `TauCeti.poissonPairing_mutDualPos`
-/

@[expose] public section

open Matrix
open scoped Matrix BigOperators

namespace TauCeti

/-! ### 1. Unimodular Skew-Symmetrizable Lift -/

section UnimodularLift

/-- The duplicated skew-symmetrizer `Sum.elim d d` on `I ⊕ I`. -/
def unimodularLiftSymmetrizer {I : Type*} (d : I → ℤ) : I ⊕ I → ℤ :=
  Sum.elim d d

@[simp] theorem unimodularLiftSymmetrizer_inl {I : Type*} (d : I → ℤ) (i : I) :
    unimodularLiftSymmetrizer d (Sum.inl i) = d i := rfl

@[simp] theorem unimodularLiftSymmetrizer_inr {I : Type*} (d : I → ℤ) (i : I) :
    unimodularLiftSymmetrizer d (Sum.inr i) = d i := rfl

section UnimodularLiftDec

variable {I : Type*} [DecidableEq I]

/-- The unimodular skew-symmetrizable block lift `[[B₀, -1], [1, 0]]` on `I ⊕ I`. -/
def unimodularLiftMatrix (B₀ : Matrix I I ℤ) : Matrix (I ⊕ I) (I ⊕ I) ℤ :=
  Matrix.fromBlocks B₀ (-1) 1 0

/-- The explicit integer inverse `[[0, 1], [-1, B₀]]` of `unimodularLiftMatrix B₀`. -/
def unimodularLiftInv (B₀ : Matrix I I ℤ) : Matrix (I ⊕ I) (I ⊕ I) ℤ :=
  Matrix.fromBlocks 0 1 (-1) B₀

@[simp] theorem unimodularLiftMatrix_inl_inl (B₀ : Matrix I I ℤ) (i j : I) :
    unimodularLiftMatrix B₀ (Sum.inl i) (Sum.inl j) = B₀ i j := rfl

@[simp] theorem unimodularLiftMatrix_inl_inr (B₀ : Matrix I I ℤ) (i j : I) :
    unimodularLiftMatrix B₀ (Sum.inl i) (Sum.inr j) = -(1 : Matrix I I ℤ) i j := rfl

@[simp] theorem unimodularLiftMatrix_inr_inl (B₀ : Matrix I I ℤ) (i j : I) :
    unimodularLiftMatrix B₀ (Sum.inr i) (Sum.inl j) = (1 : Matrix I I ℤ) i j := rfl

@[simp] theorem unimodularLiftMatrix_inr_inr (B₀ : Matrix I I ℤ) (i j : I) :
    unimodularLiftMatrix B₀ (Sum.inr i) (Sum.inr j) = 0 := rfl

/-- `unimodularLiftInv B₀` is a right inverse of `unimodularLiftMatrix B₀`. -/
theorem unimodularLiftMatrix_mul_inv [Fintype I] (B₀ : Matrix I I ℤ) :
    unimodularLiftMatrix B₀ * unimodularLiftInv B₀ = 1 := by
  change Matrix.fromBlocks B₀ (-1) 1 0 * Matrix.fromBlocks 0 1 (-1) B₀ = 1
  rw [Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]

/-- `unimodularLiftMatrix B₀` is unimodular over `ℤ`. -/
theorem isUnit_det_unimodularLiftMatrix [Fintype I] (B₀ : Matrix I I ℤ) :
    IsUnit (unimodularLiftMatrix B₀).det := by
  rw [isUnit_iff_exists_inv]
  refine ⟨(unimodularLiftInv B₀).det, ?_⟩
  rw [← Matrix.det_mul, unimodularLiftMatrix_mul_inv, Matrix.det_one]

/-- `unimodularLiftMatrix B₀` is skew-symmetrizable with symmetrizer `Sum.elim d d`. -/
theorem isSkewSymmetrizer_unimodularLiftMatrix {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) :
    (unimodularLiftMatrix B₀).IsSkewSymmetrizer (unimodularLiftSymmetrizer d) where
  pos := by rintro (i | i) <;> exact hB₀.pos i
  mul_apply := by
    rintro (i | i) (j | j)
    · simpa using hB₀.mul_apply i j
    · by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    · by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    · simp

end UnimodularLiftDec

private theorem cVectorSign_inl_of_inr_zero {I : Type*} [Fintype I] {c : I ⊕ I → ℤ}
    (hr : ∀ j : I, c (Sum.inr j) = 0) :
    cVectorSign c = cVectorSign (fun j : I ↦ c (Sum.inl j)) := by
  by_cases h : ∃ j : I, 0 < c (Sum.inl j)
  · rw [cVectorSign_eq_one_iff.mpr h, cVectorSign_eq_one_iff]
    obtain ⟨j, hj⟩ := h
    exact ⟨Sum.inl j, hj⟩
  · have hle : ∀ j : I, c (Sum.inl j) ≤ 0 := fun j ↦ not_lt.mp fun hj ↦ h ⟨j, hj⟩
    rw [cVectorSign_eq_neg_one_iff.mpr hle, cVectorSign_eq_neg_one_iff]
    rintro (j | j)
    · exact hle j
    · simp [hr j]

private theorem ySeedAtWord_unimodularLift_map_inl {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (w : List I) :
    (∀ i j : I, (ySeedAtWord (unimodularLiftMatrix B₀) (w.map Sum.inl)).exchange
        (Sum.inl i) (Sum.inl j) = (ySeedAtWord B₀ w).exchange i j) ∧
    (∀ i j : I, (ySeedAtWord (unimodularLiftMatrix B₀) (w.map Sum.inl)).cMatrix
        (Sum.inl i) (Sum.inl j) = (ySeedAtWord B₀ w).cMatrix i j) ∧
    (∀ i j : I, (ySeedAtWord (unimodularLiftMatrix B₀) (w.map Sum.inl)).cMatrix
        (Sum.inl i) (Sum.inr j) = 0) := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨fun i j ↦ rfl, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · simp [Matrix.one_apply]
    · simp
  | append_singleton u k ih =>
    rcases ih with ⟨hB, hC, hC0⟩
    rw [List.map_append, List.map_singleton, ySeedAtWord_append_singleton,
      ySeedAtWord_append_singleton]
    have hsign : cVectorSign ((ySeedAtWord (unimodularLiftMatrix B₀) (u.map Sum.inl)).cMatrix
        (Sum.inl k)) = cVectorSign ((ySeedAtWord B₀ u).cMatrix k) := by
      rw [cVectorSign_inl_of_inr_zero (fun j ↦ hC0 k j)]
      congr 1; ext j; exact hC k j
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · simp only [TropicalYSeed.mutate_exchange]
      by_cases hi : i = k
      · subst hi
        rw [squareMatrixMutation_apply_row, squareMatrixMutation_apply_row, hB]
      · by_cases hj : j = k
        · subst hj
          rw [squareMatrixMutation_apply_col, squareMatrixMutation_apply_col, hB]
        · have hi' : (Sum.inl i : I ⊕ I) ≠ Sum.inl k := fun h ↦ hi (Sum.inl.inj h)
          have hj' : (Sum.inl j : I ⊕ I) ≠ Sum.inl k := fun h ↦ hj (Sum.inl.inj h)
          rw [squareMatrixMutation_apply_of_ne hi' hj', squareMatrixMutation_apply_of_ne hi hj,
            hB i j, hB i k, hB k j]
    · simp only [TropicalYSeed.mutate_cMatrix, cMatrixMutation_apply]
      by_cases hi : i = k
      · subst hi; simp [hC]
      · have hi' : (Sum.inl i : I ⊕ I) ≠ Sum.inl k := fun h ↦ hi (Sum.inl.inj h)
        simp only [hi, hi', ↓reduceIte, hsign, hB k i, hC i j, hC k j]
    · simp only [TropicalYSeed.mutate_cMatrix, cMatrixMutation_apply]
      by_cases hi : i = k
      · subst hi; simp [hC0]
      · have hi' : (Sum.inl i : I ⊕ I) ≠ Sum.inl k := fun h ↦ hi (Sum.inl.inj h)
        simp only [hi', ↓reduceIte, hC0 i j, hC0 k j, mul_zero, add_zero]

/-- Sign coherence of the unimodular lift `unimodularLiftMatrix B₀` implies sign coherence of
`B₀`. -/
theorem hasSignCoherentYSeedPattern_of_unimodularLift {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} (h : HasSignCoherentYSeedPattern (unimodularLiftMatrix B₀)) :
    HasSignCoherentYSeedPattern B₀ := by
  rw [hasSignCoherentYSeedPattern_iff_forall_word] at h ⊢
  intro w i
  have hlift := h (w.map Sum.inl) (Sum.inl i)
  have hC := (ySeedAtWord_unimodularLift_map_inl B₀ w).2.1
  rcases isSignCoherentVec_iff.mp hlift with hpos | hneg
  · exact Or.inl fun j ↦ by rw [← hC i j]; exact hpos (Sum.inl j)
  · exact Or.inr fun j ↦ by rw [← hC i j]; exact hneg (Sum.inl j)

end UnimodularLift

/-! ### 2. Weighted Pairing, Skew Form, `pStar`, and Poisson Bracket -/

section LatticePairing

variable {I : Type*} [Fintype I]

/-- The `d`-weighted integer pairing `⟨x, m⟩_d = ∑ i, d i * x i * m i`. -/
def weightedDot (d : I → ℤ) (x m : I → ℤ) : ℤ :=
  ∑ i : I, d i * x i * m i

/-- The `d`-weighted rational pairing `⟨x, m⟩_d = ∑ i, (d i : ℚ) * x i * m i`. -/
def weightedDotQ (d : I → ℤ) (x m : I → ℚ) : ℚ :=
  ∑ i : I, (d i : ℚ) * x i * m i

/-- The skew-symmetric bilinear form `ω_{B,d}(x, y) = ∑ i, ∑ j, x i * (d i * B i j) * y j`. -/
def scSkewForm (B : Matrix I I ℤ) (d : I → ℤ) (x y : I → ℤ) : ℤ :=
  ∑ i : I, ∑ j : I, x i * (d i * B i j) * y j

/-- The integer map `p^*(n)_j = - ∑ i, B j i * n i`. -/
def pStar (B : Matrix I I ℤ) (n : I → ℤ) : I → ℤ :=
  fun j ↦ - ∑ i : I, B j i * n i

/-- The rational map `p^*(n)_j = - ∑ i, (B j i : ℚ) * n i`. -/
def pStarQ (B : Matrix I I ℤ) (n : I → ℚ) : I → ℚ :=
  fun j ↦ - ∑ i : I, (B j i : ℚ) * n i

/-- The inverse map `(p^*)⁻¹(m)_i = - ∑ j, B⁻¹ i j * m j` (valid when `IsUnit B.det`). -/
noncomputable def pStarInv [DecidableEq I] (B : Matrix I I ℤ) (m : I → ℤ) : I → ℤ :=
  fun i ↦ - ∑ j : I, B⁻¹ i j * m j

/-- The Poisson pairing `{m₁, m₂}_M = ⟨(p^*)⁻¹(m₁), m₂⟩_d` on `I → ℤ`. -/
noncomputable def poissonPairing [DecidableEq I] (B : Matrix I I ℤ) (d : I → ℤ)
    (m₁ m₂ : I → ℤ) : ℤ :=
  weightedDot d (pStarInv B m₁) m₂

/-- Definitional expansion of `weightedDot`. -/
theorem weightedDot_def (d : I → ℤ) (x m : I → ℤ) :
    weightedDot d x m = ∑ i : I, d i * x i * m i := rfl

/-- Definitional expansion of `weightedDotQ`. -/
theorem weightedDotQ_def (d : I → ℤ) (x m : I → ℚ) :
    weightedDotQ d x m = ∑ i : I, (d i : ℚ) * x i * m i := rfl

/-- Definitional expansion of `scSkewForm`. -/
theorem scSkewForm_def (B : Matrix I I ℤ) (d : I → ℤ) (x y : I → ℤ) :
    scSkewForm B d x y = ∑ i : I, ∑ j : I, x i * (d i * B i j) * y j := rfl

/-- Coordinate evaluation of `pStar`. -/
theorem pStar_apply (B : Matrix I I ℤ) (n : I → ℤ) (j : I) :
    pStar B n j = - ∑ i : I, B j i * n i := rfl

/-- Coordinate evaluation of `pStarQ`. -/
theorem pStarQ_apply (B : Matrix I I ℤ) (n : I → ℚ) (j : I) :
    pStarQ B n j = - ∑ i : I, (B j i : ℚ) * n i := rfl

/-- Coordinate evaluation of `pStarInv`. -/
theorem pStarInv_apply [DecidableEq I] (B : Matrix I I ℤ) (m : I → ℤ) (i : I) :
    pStarInv B m i = - ∑ j : I, B⁻¹ i j * m j := rfl

/-- Definitional expansion of `poissonPairing`. -/
theorem poissonPairing_def [DecidableEq I] (B : Matrix I I ℤ) (d : I → ℤ) (m₁ m₂ : I → ℤ) :
    poissonPairing B d m₁ m₂ = weightedDot d (pStarInv B m₁) m₂ := rfl

@[simp] theorem weightedDot_zero_left (d : I → ℤ) (m : I → ℤ) : weightedDot d 0 m = 0 := by
  simp [weightedDot_def]

@[simp] theorem weightedDot_zero_right (d : I → ℤ) (x : I → ℤ) : weightedDot d x 0 = 0 := by
  simp [weightedDot_def]

@[simp] theorem weightedDot_add_left (d : I → ℤ) (x y m : I → ℤ) :
    weightedDot d (x + y) m = weightedDot d x m + weightedDot d y m := by
  simp only [weightedDot_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

@[simp] theorem weightedDot_add_right (d : I → ℤ) (x m₁ m₂ : I → ℤ) :
    weightedDot d x (m₁ + m₂) = weightedDot d x m₁ + weightedDot d x m₂ := by
  simp only [weightedDot_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

@[simp] theorem weightedDot_neg_left (d : I → ℤ) (x m : I → ℤ) :
    weightedDot d (-x) m = -weightedDot d x m := by
  simp only [weightedDot_def, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

@[simp] theorem weightedDot_neg_right (d : I → ℤ) (x m : I → ℤ) :
    weightedDot d x (-m) = -weightedDot d x m := by
  simp only [weightedDot_def, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Left `ℤ`-linearity of `weightedDot d` under scalar multiplication. -/
theorem weightedDot_smul_left (d : I → ℤ) (c : ℤ) (x m : I → ℤ) :
    weightedDot d (c • x) m = c * weightedDot d x m := by
  simp only [weightedDot_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Right `ℤ`-linearity of `weightedDot d` under scalar multiplication. -/
theorem weightedDot_smul_right (d : I → ℤ) (c : ℤ) (x m : I → ℤ) :
    weightedDot d x (c • m) = c * weightedDot d x m := by
  simp only [weightedDot_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

@[simp] theorem weightedDot_single_left [DecidableEq I] (d : I → ℤ) (k : I) (a : ℤ) (m : I → ℤ) :
    weightedDot d (Pi.single k a) m = d k * a * m k := by
  simp [weightedDot_def, Pi.single_apply]

@[simp] theorem weightedDot_single_right [DecidableEq I] (d : I → ℤ) (x : I → ℤ) (k : I) (a : ℤ) :
    weightedDot d x (Pi.single k a) = d k * x k * a := by
  simp [weightedDot_def, Pi.single_apply]

@[simp] theorem weightedDotQ_zero_left (d : I → ℤ) (m : I → ℚ) : weightedDotQ d 0 m = 0 := by
  simp [weightedDotQ_def]

@[simp] theorem weightedDotQ_zero_right (d : I → ℤ) (x : I → ℚ) : weightedDotQ d x 0 = 0 := by
  simp [weightedDotQ_def]

@[simp] theorem weightedDotQ_add_left (d : I → ℤ) (x y m : I → ℚ) :
    weightedDotQ d (x + y) m = weightedDotQ d x m + weightedDotQ d y m := by
  simp only [weightedDotQ_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

@[simp] theorem weightedDotQ_add_right (d : I → ℤ) (x m₁ m₂ : I → ℚ) :
    weightedDotQ d x (m₁ + m₂) = weightedDotQ d x m₁ + weightedDotQ d x m₂ := by
  simp only [weightedDotQ_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

@[simp] theorem weightedDotQ_neg_left (d : I → ℤ) (x m : I → ℚ) :
    weightedDotQ d (-x) m = -weightedDotQ d x m := by
  simp only [weightedDotQ_def, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

@[simp] theorem weightedDotQ_neg_right (d : I → ℤ) (x m : I → ℚ) :
    weightedDotQ d x (-m) = -weightedDotQ d x m := by
  simp only [weightedDotQ_def, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

@[simp] theorem weightedDotQ_smul_left (d : I → ℤ) (c : ℚ) (x m : I → ℚ) :
    weightedDotQ d (c • x) m = c * weightedDotQ d x m := by
  simp only [weightedDotQ_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

@[simp] theorem weightedDotQ_smul_right (d : I → ℤ) (c : ℚ) (x m : I → ℚ) :
    weightedDotQ d x (c • m) = c * weightedDotQ d x m := by
  simp only [weightedDotQ_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

@[simp] theorem weightedDotQ_single_left [DecidableEq I] (d : I → ℤ) (k : I) (a : ℚ) (m : I → ℚ) :
    weightedDotQ d (Pi.single k a) m = (d k : ℚ) * a * m k := by
  simp [weightedDotQ_def, Pi.single_apply]

@[simp] theorem weightedDotQ_single_right [DecidableEq I] (d : I → ℤ) (x : I → ℚ) (k : I) (a : ℚ) :
    weightedDotQ d x (Pi.single k a) = (d k : ℚ) * x k * a := by
  simp [weightedDotQ_def, Pi.single_apply]

/-- Compatibility of `weightedDotQ` with integer-to-rational coercion. -/
theorem weightedDotQ_intCast (d : I → ℤ) (x m : I → ℤ) :
    weightedDotQ d (fun i ↦ (x i : ℚ)) (fun i ↦ (m i : ℚ)) = (weightedDot d x m : ℚ) := by
  simp [weightedDotQ_def, weightedDot_def]

@[simp] theorem pStar_zero (B : Matrix I I ℤ) : pStar B 0 = 0 := by
  ext j; simp [pStar_apply]

@[simp] theorem pStar_add (B : Matrix I I ℤ) (x y : I → ℤ) :
    pStar B (x + y) = pStar B x + pStar B y := by
  ext j; simp only [pStar_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib, neg_add]

@[simp] theorem pStar_neg (B : Matrix I I ℤ) (x : I → ℤ) : pStar B (-x) = -pStar B x := by
  ext j; simp [pStar_apply]

/-- `ℤ`-homogeneity of `pStar B` under scalar multiplication. -/
theorem pStar_smul (B : Matrix I I ℤ) (c : ℤ) (x : I → ℤ) :
    pStar B (c • x) = c • pStar B x := by
  ext j
  simp only [pStar_apply, Pi.smul_apply, smul_eq_mul, mul_neg]
  rw [Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring

@[simp] theorem pStar_single [DecidableEq I] (B : Matrix I I ℤ) (k : I) (a : ℤ) (j : I) :
    pStar B (Pi.single k a) j = -(B j k * a) := by
  simp [pStar_apply, Pi.single_apply]

/-- Compatibility of `pStarQ` with integer-to-rational coercion. -/
theorem pStarQ_intCast (B : Matrix I I ℤ) (n : I → ℤ) :
    pStarQ B (fun i ↦ (n i : ℚ)) = fun j ↦ (pStar B n j : ℚ) := by
  ext j; simp [pStarQ_apply, pStar_apply]

@[simp] theorem pStarInv_zero [DecidableEq I] (B : Matrix I I ℤ) : pStarInv B 0 = 0 := by
  ext i; simp [pStarInv_apply]

@[simp] theorem pStarInv_add [DecidableEq I] (B : Matrix I I ℤ) (m₁ m₂ : I → ℤ) :
    pStarInv B (m₁ + m₂) = pStarInv B m₁ + pStarInv B m₂ := by
  ext i; simp only [pStarInv_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib, neg_add]

@[simp] theorem pStarInv_neg [DecidableEq I] (B : Matrix I I ℤ) (m : I → ℤ) :
    pStarInv B (-m) = -pStarInv B m := by
  ext i; simp [pStarInv_apply]

@[simp] theorem pStarInv_pStar [DecidableEq I] {B : Matrix I I ℤ} (hU : IsUnit B.det) (n : I → ℤ) :
    pStarInv B (pStar B n) = n := by
  ext i
  have hmul : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hU
  calc pStarInv B (pStar B n) i
      = - ∑ j : I, B⁻¹ i j * (- ∑ r : I, B j r * n r) := rfl
    _ = ∑ r : I, (∑ j : I, B⁻¹ i j * B j r) * n r := by
        simp only [mul_neg, Finset.sum_neg_distrib, neg_neg, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ r : I, (1 : Matrix I I ℤ) i r * n r := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have := congr_fun (congr_fun hmul i) r
        simpa [Matrix.mul_apply] using congrArg (· * n r) this
    _ = n i := by simp [Matrix.one_apply]

@[simp] theorem pStar_pStarInv [DecidableEq I] {B : Matrix I I ℤ} (hU : IsUnit B.det) (m : I → ℤ) :
    pStar B (pStarInv B m) = m := by
  ext j
  have hmul : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hU
  calc pStar B (pStarInv B m) j
      = - ∑ i : I, B j i * (- ∑ r : I, B⁻¹ i r * m r) := rfl
    _ = ∑ r : I, (∑ i : I, B j i * B⁻¹ i r) * m r := by
        simp only [mul_neg, Finset.sum_neg_distrib, neg_neg, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ r : I, (1 : Matrix I I ℤ) j r * m r := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have := congr_fun (congr_fun hmul j) r
        simpa [Matrix.mul_apply] using congrArg (· * m r) this
    _ = m j := by simp [Matrix.one_apply]

@[simp] theorem scSkewForm_single [DecidableEq I] (B : Matrix I I ℤ) (d : I → ℤ) (a b : I) :
    scSkewForm B d (Pi.single a 1) (Pi.single b 1) = d a * B a b := by
  simp [scSkewForm_def, Pi.single_apply]

@[simp] theorem scSkewForm_add_left (B : Matrix I I ℤ) (d : I → ℤ) (x₁ x₂ y : I → ℤ) :
    scSkewForm B d (x₁ + x₂) y = scSkewForm B d x₁ y + scSkewForm B d x₂ y := by
  simp only [scSkewForm_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

@[simp] theorem scSkewForm_add_right (B : Matrix I I ℤ) (d : I → ℤ) (x y₁ y₂ : I → ℤ) :
    scSkewForm B d x (y₁ + y₂) = scSkewForm B d x y₁ + scSkewForm B d x y₂ := by
  simp only [scSkewForm_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

@[simp] theorem scSkewForm_neg_left (B : Matrix I I ℤ) (d : I → ℤ) (x y : I → ℤ) :
    scSkewForm B d (-x) y = -scSkewForm B d x y := by
  simp only [scSkewForm_def, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

@[simp] theorem scSkewForm_neg_right (B : Matrix I I ℤ) (d : I → ℤ) (x y : I → ℤ) :
    scSkewForm B d x (-y) = -scSkewForm B d x y := by
  simp only [scSkewForm_def, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Left `ℤ`-linearity of `scSkewForm B d` under scalar multiplication. -/
theorem scSkewForm_smul_left (B : Matrix I I ℤ) (d : I → ℤ) (c : ℤ) (x y : I → ℤ) :
    scSkewForm B d (c • x) y = c * scSkewForm B d x y := by
  simp only [scSkewForm_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Right `ℤ`-linearity of `scSkewForm B d` under scalar multiplication. -/
theorem scSkewForm_smul_right (B : Matrix I I ℤ) (d : I → ℤ) (c : ℤ) (x y : I → ℤ) :
    scSkewForm B d x (c • y) = c * scSkewForm B d x y := by
  simp only [scSkewForm_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- `scSkewForm B d` is skew-symmetric when `B.IsSkewSymmetrizer d`. -/
theorem scSkewForm_skew {B : Matrix I I ℤ} {d : I → ℤ} (hB : B.IsSkewSymmetrizer d) (x y : I → ℤ) :
    scSkewForm B d x y = -scSkewForm B d y x := by
  simp only [scSkewForm_def, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  calc x i * (d i * B i j) * y j
      = x i * (-(d j * B j i)) * y j := by rw [hB.mul_apply i j]
    _ = -(y j * (d j * B j i) * x i) := by ring

/-- `scSkewForm B d x x = 0` when `B.IsSkewSymmetrizer d`. -/
theorem scSkewForm_self {B : Matrix I I ℤ} {d : I → ℤ} (hB : B.IsSkewSymmetrizer d) (x : I → ℤ) :
    scSkewForm B d x x = 0 := by
  have h := scSkewForm_skew hB x x; omega

/-- Fundamental pairing identity: `⟨x, p^*(y)⟩_d = ω_{B,d}(y, x)`. -/
theorem weightedDot_pStar_eq_scSkewForm {B : Matrix I I ℤ} {d : I → ℤ} (hB : B.IsSkewSymmetrizer d)
    (x y : I → ℤ) :
    weightedDot d x (pStar B y) = scSkewForm B d y x := by
  simp only [weightedDot_def, pStar_apply, scSkewForm_def, mul_neg, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have h := hB.mul_apply i j
  calc -(d j * x j * (B j i * y i))
      = y i * (-(d j * B j i)) * x j := by ring
    _ = y i * (d i * B i j) * x j := by rw [← h]

/-- Rational version of `⟨x, p^*(y)⟩_d = -⟨y, p^*(x)⟩_d`. -/
theorem weightedDotQ_pStarQ_skew {B : Matrix I I ℤ} {d : I → ℤ} (hB : B.IsSkewSymmetrizer d)
    (x y : I → ℚ) :
    weightedDotQ d x (pStarQ B y) = -weightedDotQ d y (pStarQ B x) := by
  simp only [weightedDotQ_def, pStarQ_apply, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have h : (d i : ℚ) * (B i j : ℚ) = -((d j : ℚ) * (B j i : ℚ)) := by
    exact_mod_cast hB.mul_apply i j
  calc -((d j : ℚ) * x j * ((B j i : ℚ) * y i))
      = -((d j : ℚ) * (B j i : ℚ)) * (x j * y i) := by ring
    _ = ((d i : ℚ) * (B i j : ℚ)) * (x j * y i) := by rw [← h]
    _ = - -((d i : ℚ) * y i * ((B i j : ℚ) * x j)) := by ring

/-- Rational alternating property `⟨x, p^*(x)⟩_d = 0` when `B.IsSkewSymmetrizer d`. -/
theorem weightedDotQ_pStarQ_self {B : Matrix I I ℤ} {d : I → ℤ} (hB : B.IsSkewSymmetrizer d)
    (x : I → ℚ) :
    weightedDotQ d x (pStarQ B x) = 0 := by
  have h := weightedDotQ_pStarQ_skew hB x x; linarith

section PoissonDec

variable [DecidableEq I]

@[simp] theorem poissonPairing_pStar_left {B : Matrix I I ℤ} (hU : IsUnit B.det) (d : I → ℤ)
    (n m : I → ℤ) :
    poissonPairing B d (pStar B n) m = weightedDot d n m := by
  simp [poissonPairing_def, pStarInv_pStar hU]

@[simp] theorem poissonPairing_add_left (B : Matrix I I ℤ) (d : I → ℤ) (m₁ m₂ m₃ : I → ℤ) :
    poissonPairing B d (m₁ + m₂) m₃ = poissonPairing B d m₁ m₃ + poissonPairing B d m₂ m₃ := by
  simp [poissonPairing_def]

@[simp] theorem poissonPairing_add_right (B : Matrix I I ℤ) (d : I → ℤ) (m₁ m₂ m₃ : I → ℤ) :
    poissonPairing B d m₁ (m₂ + m₃) = poissonPairing B d m₁ m₂ + poissonPairing B d m₁ m₃ := by
  simp [poissonPairing_def]

@[simp] theorem poissonPairing_zero_left (B : Matrix I I ℤ) (d : I → ℤ) (m : I → ℤ) :
    poissonPairing B d 0 m = 0 := by
  simp [poissonPairing_def]

@[simp] theorem poissonPairing_zero_right (B : Matrix I I ℤ) (d : I → ℤ) (m : I → ℤ) :
    poissonPairing B d m 0 = 0 := by
  simp [poissonPairing_def]

/-- `poissonPairing B d` is skew-symmetric when `B` is skew-symmetrizable and unimodular. -/
theorem poissonPairing_skew {B : Matrix I I ℤ} {d : I → ℤ} (hB : B.IsSkewSymmetrizer d)
    (hU : IsUnit B.det) (m₁ m₂ : I → ℤ) :
    poissonPairing B d m₁ m₂ = -poissonPairing B d m₂ m₁ := by
  have h1 : poissonPairing B d m₁ m₂ = weightedDot d (pStarInv B m₁) (pStar B (pStarInv B m₂)) := by
    rw [poissonPairing_def, pStar_pStarInv hU]
  have h2 : poissonPairing B d m₂ m₁ = weightedDot d (pStarInv B m₂) (pStar B (pStarInv B m₁)) := by
    rw [poissonPairing_def, pStar_pStarInv hU]
  rw [h1, h2, weightedDot_pStar_eq_scSkewForm hB, weightedDot_pStar_eq_scSkewForm hB,
    scSkewForm_skew hB]

@[simp] theorem poissonPairing_pStar_right {B : Matrix I I ℤ} {d : I → ℤ}
    (hB : B.IsSkewSymmetrizer d) (hU : IsUnit B.det) (m n : I → ℤ) :
    poissonPairing B d m (pStar B n) = -weightedDot d n m := by
  rw [poissonPairing_skew hB hU, poissonPairing_pStar_left hU]

end PoissonDec

end LatticePairing

/-! ### 3. Unconditional Dual-Lattice Divisibility and Symplectic Invariance of $c$-Matrices -/

section CMatrixInvariants

private theorem mul_posPart_div_symm {I : Type*} {B : Matrix I I ℤ} {d : I → ℤ}
    (hB : B.IsSkewSymmetrizer d) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (k i : I) :
    d k * (ε * B k i)⁺ = d i * (-ε * B i k)⁺ := by
  rcases hε with rfl | rfl
  · simpa [negPart_def] using hB.mul_posPart k i
  · simpa [negPart_def] using hB.mul_negPart k i

private theorem exists_rescaledCMatrix {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (u : List I) :
    ∃ T : Matrix I I ℤ, IsUnit T.det ∧
      ∀ i r : I, T i r * d i = (ySeedAtWord B₀ u).cMatrix i r * d r := by
  induction u using List.reverseRecOn with
  | nil =>
    refine ⟨1, by simp, fun i r ↦ ?_⟩
    by_cases h : i = r <;> simp [h, Matrix.one_apply]
  | append_singleton w k ih =>
    obtain ⟨T, hTU, hT⟩ := ih
    set S := ySeedAtWord B₀ w
    have hBS : S.exchange.IsSkewSymmetrizer d := by
      simpa [S] using hB₀.matrixAtWord w
    set b : I → ℤ := fun i ↦ (-cVectorSign (S.cMatrix k) * S.exchange i k)⁺
    set E : Matrix I I ℤ := rowTransvectionNegMatrix k b
    refine ⟨E * T, ?_, fun i r ↦ ?_⟩
    · rw [Matrix.det_mul, det_rowTransvectionNegMatrix]
      exact isUnit_neg_one.mul hTU
    · rw [ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix, cMatrixMutation_apply]
      have hET : (E * T) i r = if i = k then -T k r else T i r + b i * T k r := by
        rw [Matrix.mul_apply]
        by_cases hi : i = k
        · subst hi
          have hrow : ∀ j, E i j = if j = i then -1 else 0 := fun j ↦ by
            by_cases hj : j = i
            · subst hj; simp [E, rowTransvectionNegMatrix_apply]
            · simp [E, rowTransvectionNegMatrix_apply, hj, Ne.symm hj]
          simp [hrow]
        · have hrow : ∀ j, E i j = (if i = j then 1 else 0) + (if j = k then b i else 0) :=
            fun j ↦ by
              by_cases hj : j = k
              · subst hj; simp [E, rowTransvectionNegMatrix_apply, hi]
              · simp [E, rowTransvectionNegMatrix_apply, Matrix.one_apply, hj]
          simp only [hi, ↓reduceIte, hrow, add_mul, Finset.sum_add_distrib]
          have hs1 : ∑ x : I, (if i = x then (1 : ℤ) else 0) * T x r = T i r := by simp
          have hs2 : ∑ x : I, (if x = k then b i else 0) * T x r = b i * T k r := by simp
          rw [hs1, hs2]
      rw [hET]
      by_cases hi : i = k
      · subst hi
        simp only [↓reduceIte, neg_mul]
        exact congrArg Neg.neg (hT i r)
      · simp only [hi, ↓reduceIte]
        have hpos := mul_posPart_div_symm hBS (cVectorSign (S.cMatrix k))
          (cVectorSign_eq_one_or_neg_one _) k i
        have h1 := hT i r
        have h2 := hT k r
        have hdk : d k ≠ 0 := (hB₀.pos k).ne'
        apply mul_right_cancel₀ hdk
        calc (T i r + b i * T k r) * d i * d k
            = (T i r * d i) * d k + (d i * b i) * (T k r * d k) := by ring
          _ = (S.cMatrix i r * d r) * d k + (d k * (cVectorSign (S.cMatrix k) * S.exchange k i)⁺) *
                (S.cMatrix k r * d r) := by rw [h1, h2, ← hpos]
          _ = (S.cMatrix i r + (cVectorSign (S.cMatrix k) * S.exchange k i)⁺ * S.cMatrix k r) *
                d r * d k := by ring

/-- Unconditional dual-lattice invariant: if the `j`-th $c$-vector at word `u` equals
`± Pi.single k 1`, then `d j = d k`. -/
theorem cVector_symmetrizer_eq {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (u : List I) {j k : I}
    (h : (ySeedAtWord B₀ u).cMatrix j = Pi.single k 1 ∨
      (ySeedAtWord B₀ u).cMatrix j = -Pi.single k 1) :
    d j = d k := by
  obtain ⟨T, hTU, hT⟩ := exists_rescaledCMatrix hB₀ u
  have hrow0 : ∀ r : I, r ≠ k → T j r = 0 := by
    intro r hr
    have htr := hT j r
    have hcr : (ySeedAtWord B₀ u).cMatrix j r = 0 := by
      rcases h with h1 | h2
      · simp [h1, hr]
      · simp [h2, hr]
    rw [hcr, zero_mul] at htr
    exact (mul_eq_zero.mp htr).resolve_right (hB₀.pos j).ne'
  have hmul := congr_fun (congr_fun (Matrix.mul_nonsing_inv T hTU) j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hmul
  have hsum : ∑ r : I, T j r * T⁻¹ r j = T j k * T⁻¹ k j := by
    rw [Finset.sum_eq_single k]
    · intro r _ hr; simp [hrow0 r hr]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hsum] at hmul
  have hTjk : T j k = 1 ∨ T j k = -1 := Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨_, hmul⟩)
  have hjk := hT j k
  have hcjk : (ySeedAtWord B₀ u).cMatrix j k = 1 ∨ (ySeedAtWord B₀ u).cMatrix j k = -1 := by
    rcases h with h1 | h2
    · exact Or.inl (by simp [h1])
    · exact Or.inr (by simp [h2])
  have hdj := hB₀.pos j
  have hdk := hB₀.pos k
  rcases hTjk with h1 | h1 <;> rcases hcjk with h2 | h2 <;> rw [h1, h2] at hjk <;> omega

private theorem scSkewForm_cMatrix_step {I : Type*} [Fintype I] [DecidableEq I] {B : Matrix I I ℤ}
    {d : I → ℤ} (hB : B.IsSkewSymmetrizer d) (k : I) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (a b : I) :
    let v : I → I → ℤ := fun i ↦
      if i = k then -Pi.single k 1 else Pi.single i 1 + (ε * B k i)⁺ • Pi.single k 1
    scSkewForm B d (v a) (v b) = d a * squareMatrixMutation B k a b := by
  intro v
  have h_pos_neg : ∀ x : ℤ, x⁺ - x⁻ = x := fun x ↦ posPart_sub_negPart x
  by_cases ha : a = k
  · subst ha
    by_cases hb : b = a
    · subst hb
      simp [v, hB.apply_self b]
    · simp only [v, ↓reduceIte, hb, scSkewForm_neg_left, scSkewForm_add_right,
        scSkewForm_smul_right,
        scSkewForm_single, hB.apply_self a, mul_zero, squareMatrixMutation_apply_row]
      ring
  · by_cases hb : b = k
    · subst hb
      simp only [v, ha, ↓reduceIte, scSkewForm_neg_right, scSkewForm_add_left, scSkewForm_smul_left,
        scSkewForm_single, hB.apply_self b, mul_zero, add_zero, squareMatrixMutation_apply_col]
      ring
    · simp only [v, ha, hb, ↓reduceIte, scSkewForm_add_left, scSkewForm_add_right,
        scSkewForm_smul_left,
        scSkewForm_smul_right, scSkewForm_single, hB.apply_self k, mul_zero, add_zero,
        squareMatrixMutation_apply_of_ne ha hb]
      have hpa := mul_posPart_div_symm hB ε hε k a
      rcases hε with rfl | rfl
      · have hBk : B k b = (B k b)⁺ - (B k b)⁻ := (h_pos_neg _).symm
        have hBa : B a k = (B a k)⁺ - (B a k)⁻ := (h_pos_neg _).symm
        have h1 : (1 * B k a)⁺ * (d k * B k b) = d a * (B a k)⁻ * ((B k b)⁺ - (B k b)⁻) := by
          have : d k * (1 * B k a)⁺ = d a * (B a k)⁻ := by simpa [negPart_def] using hpa
          calc (1 * B k a)⁺ * (d k * B k b) = (d k * (1 * B k a)⁺) * B k b := by ring
            _ = d a * (B a k)⁻ * ((B k b)⁺ - (B k b)⁻) := by rw [this, ← hBk]
        have h2 : (1 * B k b)⁺ * (d a * B a k) = d a * (B k b)⁺ * ((B a k)⁺ - (B a k)⁻) := by
          rw [one_mul, ← hBa]; ring
        linarith
      · have hBk : B k b = (B k b)⁺ - (B k b)⁻ := (h_pos_neg _).symm
        have hBa : B a k = (B a k)⁺ - (B a k)⁻ := (h_pos_neg _).symm
        have h1 : (-1 * B k a)⁺ * (d k * B k b) = d a * (B a k)⁺ * ((B k b)⁺ - (B k b)⁻) := by
          have : d k * (-1 * B k a)⁺ = d a * (B a k)⁺ := by simpa using hpa
          calc (-1 * B k a)⁺ * (d k * B k b) = (d k * (-1 * B k a)⁺) * B k b := by ring
            _ = d a * (B a k)⁺ * ((B k b)⁺ - (B k b)⁻) := by rw [this, ← hBk]
        have h2 : (-1 * B k b)⁺ * (d a * B a k) = d a * (B k b)⁻ * ((B a k)⁺ - (B a k)⁻) := by
          have : (-1 * B k b)⁺ = (B k b)⁻ := by simp [negPart_def]
          rw [this, ← hBa]; ring
        linarith

private theorem scSkewForm_linear_pullback {I : Type*} [Fintype I] {B B' : Matrix I I ℤ}
    {d : I → ℤ} {C : Matrix I I ℤ}
    (hC : ∀ a b : I, scSkewForm B d (C a) (C b) = d a * B' a b) (x y : I → ℤ) :
    scSkewForm B d (fun r ↦ ∑ i, x i * C i r) (fun s ↦ ∑ j, y j * C j s) = scSkewForm B' d x y := by
  simp only [scSkewForm_def]
  have h1 : ∑ r : I, ∑ s : I, (∑ i : I, x i * C i r) * (d r * B r s) * (∑ j : I, y j * C j s) =
      ∑ r : I, ∑ s : I, ∑ i : I, ∑ j : I, x i * (C i r * (d r * B r s) * C j s) * y j := by
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ r : I, ∑ s : I, ∑ i : I, ∑ j : I, x i * (C i r * (d r * B r s) * C j s) * y j =
      ∑ i : I, ∑ j : I, ∑ r : I, ∑ s : I, x i * (C i r * (d r * B r s) * C j s) * y j := by
    calc ∑ r : I, ∑ s : I, ∑ i : I, ∑ j : I, x i * (C i r * (d r * B r s) * C j s) * y j
        = ∑ r : I, ∑ i : I, ∑ s : I, ∑ j : I, x i * (C i r * (d r * B r s) * C j s) * y j := by
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
      _ = ∑ i : I, ∑ r : I, ∑ s : I, ∑ j : I, x i * (C i r * (d r * B r s) * C j s) * y j :=
          Finset.sum_comm
      _ = ∑ i : I, ∑ r : I, ∑ j : I, ∑ s : I, x i * (C i r * (d r * B r s) * C j s) * y j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
      _ = ∑ i : I, ∑ j : I, ∑ r : I, ∑ s : I, x i * (C i r * (d r * B r s) * C j s) * y j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  rw [h1, h2]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have h := hC i j
  simp only [scSkewForm_def] at h
  rw [← h, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]

/-- Unconditional symplectic invariance of $c$-matrices: the rows of `(ySeedAtWord B₀ u).cMatrix`
pull back `scSkewForm B₀ d` to `d a * (matrixAtWord B₀ u) a b`. -/
theorem scSkewForm_cMatrix {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (u : List I) (a b : I) :
    scSkewForm B₀ d ((ySeedAtWord B₀ u).cMatrix a) ((ySeedAtWord B₀ u).cMatrix b) =
      d a * matrixAtWord B₀ u a b := by
  induction u using List.reverseRecOn generalizing a b with
  | nil =>
    have h1 : (ySeedAtWord B₀ []).cMatrix a = Pi.single a 1 := by
      ext j; by_cases h : j = a <;> simp [Matrix.one_apply, Pi.single_apply, eq_comm, h]
    have h2 : (ySeedAtWord B₀ []).cMatrix b = Pi.single b 1 := by
      ext j; by_cases h : j = b <;> simp [Matrix.one_apply, Pi.single_apply, eq_comm, h]
    rw [h1, h2, scSkewForm_single, matrixAtWord_nil]
  | append_singleton w k ih =>
    set S := ySeedAtWord B₀ w
    set ε := cVectorSign (S.cMatrix k)
    set B := matrixAtWord B₀ w
    have hB : B.IsSkewSymmetrizer d := hB₀.matrixAtWord w
    set v : I → I → ℤ := fun i ↦
      if i = k then -Pi.single k 1 else Pi.single i 1 + (ε * B k i)⁺ • Pi.single k 1
    have hrow : ∀ i, (ySeedAtWord B₀ (w ++ [k])).cMatrix i =
        fun r ↦ ∑ t : I, v i t * S.cMatrix t r := by
      intro i; ext r
      rw [ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix, cMatrixMutation_apply]
      by_cases hi : i = k
      · subst hi
        simp [v, S, Pi.single_apply]
      · simp only [hi, ↓reduceIte, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
          add_mul, Finset.sum_add_distrib]
        have hs1 : ∑ t : I, (if t = i then (1 : ℤ) else 0) * S.cMatrix t r = S.cMatrix i r := by
          simp
        have hs2 : ∑ t : I, (ε * B k i)⁺ * (if t = k then (1 : ℤ) else 0) * S.cMatrix t r =
            (ε * B k i)⁺ * S.cMatrix k r := by
          simp
        rw [hs1, hs2]
        simp [S, B, ε]
    rw [hrow a, hrow b, scSkewForm_linear_pullback ih, matrixAtWord_append, matrixAtWord_singleton]
    exact scSkewForm_cMatrix_step hB k ε (cVectorSign_eq_one_or_neg_one _) a b

end CMatrixInvariants

/-! ### 4. Piecewise-Linear Mutation Maps and Their Adjoints -/

section MutationLinear

section MutationDual

variable {I : Type*} [DecidableEq I]

/-- The dual mutation linear map `T_{k,-}` on `M = I → ℤ` (active on `{m k ≤ 0}`). -/
def mutDualNeg (B : Matrix I I ℤ) (k : I) (m : I → ℤ) : I → ℤ :=
  fun j ↦ if j = k then -m k else m j + (-B j k)⁺ * m k

/-- The dual mutation linear map `T_{k,+}` on `M = I → ℤ` (active on `{m k ≥ 0}`). -/
def mutDualPos (B : Matrix I I ℤ) (k : I) (m : I → ℤ) : I → ℤ :=
  fun j ↦ if j = k then -m k else m j + (B j k)⁺ * m k

/-- The rational dual mutation linear map `T_{k,-}` on `M_ℚ = I → ℚ`. -/
def mutDualNegQ (B : Matrix I I ℤ) (k : I) (m : I → ℚ) : I → ℚ :=
  fun j ↦ if j = k then -m k else m j + ((-B j k)⁺ : ℤ) * m k

/-- The rational dual mutation linear map `T_{k,+}` on `M_ℚ = I → ℚ`. -/
def mutDualPosQ (B : Matrix I I ℤ) (k : I) (m : I → ℚ) : I → ℚ :=
  fun j ↦ if j = k then -m k else m j + ((B j k)⁺ : ℤ) * m k

@[simp] theorem mutDualNeg_apply (B : Matrix I I ℤ) (k : I) (m : I → ℤ) (j : I) :
    mutDualNeg B k m j = if j = k then -m k else m j + (-B j k)⁺ * m k := rfl

@[simp] theorem mutDualPos_apply (B : Matrix I I ℤ) (k : I) (m : I → ℤ) (j : I) :
    mutDualPos B k m j = if j = k then -m k else m j + (B j k)⁺ * m k := rfl

@[simp] theorem mutDualNegQ_apply (B : Matrix I I ℤ) (k : I) (m : I → ℚ) (j : I) :
    mutDualNegQ B k m j = if j = k then -m k else m j + ((-B j k)⁺ : ℤ) * m k := rfl

@[simp] theorem mutDualPosQ_apply (B : Matrix I I ℤ) (k : I) (m : I → ℚ) (j : I) :
    mutDualPosQ B k m j = if j = k then -m k else m j + ((B j k)⁺ : ℤ) * m k := rfl

@[simp] theorem mutDualNeg_squareMatrixMutation (B : Matrix I I ℤ) (k : I) :
    mutDualNeg (squareMatrixMutation B k) k = mutDualPos B k := by
  ext m j; by_cases hj : j = k <;> simp [hj]

@[simp] theorem mutDualPos_squareMatrixMutation (B : Matrix I I ℤ) (k : I) :
    mutDualPos (squareMatrixMutation B k) k = mutDualNeg B k := by
  ext m j; by_cases hj : j = k <;> simp [hj]

@[simp] theorem mutDualNegQ_squareMatrixMutation (B : Matrix I I ℤ) (k : I) :
    mutDualNegQ (squareMatrixMutation B k) k = mutDualPosQ B k := by
  ext m j; by_cases hj : j = k <;> simp [hj]

@[simp] theorem mutDualPosQ_squareMatrixMutation (B : Matrix I I ℤ) (k : I) :
    mutDualPosQ (squareMatrixMutation B k) k = mutDualNegQ B k := by
  ext m j; by_cases hj : j = k <;> simp [hj]

@[simp] theorem mutDualNeg_involutive (B : Matrix I I ℤ) (k : I) (m : I → ℤ) :
    mutDualNeg B k (mutDualNeg B k m) = m := by
  ext j; by_cases hj : j = k <;> simp [hj]

@[simp] theorem mutDualPos_involutive (B : Matrix I I ℤ) (k : I) (m : I → ℤ) :
    mutDualPos B k (mutDualPos B k m) = m := by
  ext j; by_cases hj : j = k <;> simp [hj]

@[simp] theorem mutDualNegQ_involutive (B : Matrix I I ℤ) (k : I) (m : I → ℚ) :
    mutDualNegQ B k (mutDualNegQ B k m) = m := by
  ext j; by_cases hj : j = k <;> simp [hj]

@[simp] theorem mutDualPosQ_involutive (B : Matrix I I ℤ) (k : I) (m : I → ℚ) :
    mutDualPosQ B k (mutDualPosQ B k m) = m := by
  ext j; by_cases hj : j = k <;> simp [hj]

@[simp] theorem mutDualNeg_add (B : Matrix I I ℤ) (k : I) (m₁ m₂ : I → ℤ) :
    mutDualNeg B k (m₁ + m₂) = mutDualNeg B k m₁ + mutDualNeg B k m₂ := by
  ext j; by_cases hj : j = k <;> simp [hj] <;> ring

@[simp] theorem mutDualPos_add (B : Matrix I I ℤ) (k : I) (m₁ m₂ : I → ℤ) :
    mutDualPos B k (m₁ + m₂) = mutDualPos B k m₁ + mutDualPos B k m₂ := by
  ext j; by_cases hj : j = k <;> simp [hj] <;> ring

@[simp] theorem mutDualNegQ_add (B : Matrix I I ℤ) (k : I) (m₁ m₂ : I → ℚ) :
    mutDualNegQ B k (m₁ + m₂) = mutDualNegQ B k m₁ + mutDualNegQ B k m₂ := by
  ext j; by_cases hj : j = k <;> simp [hj] <;> ring

@[simp] theorem mutDualPosQ_add (B : Matrix I I ℤ) (k : I) (m₁ m₂ : I → ℚ) :
    mutDualPosQ B k (m₁ + m₂) = mutDualPosQ B k m₁ + mutDualPosQ B k m₂ := by
  ext j; by_cases hj : j = k <;> simp [hj] <;> ring

@[simp] theorem mutDualNegQ_smul (B : Matrix I I ℤ) (k : I) (c : ℚ) (m : I → ℚ) :
    mutDualNegQ B k (c • m) = c • mutDualNegQ B k m := by
  ext j; by_cases hj : j = k
  · simp [hj]
  · simp [hj]; ring

@[simp] theorem mutDualPosQ_smul (B : Matrix I I ℤ) (k : I) (c : ℚ) (m : I → ℚ) :
    mutDualPosQ B k (c • m) = c • mutDualPosQ B k m := by
  ext j; by_cases hj : j = k
  · simp [hj]
  · simp [hj]; ring

/-- Compatibility of `mutDualNegQ` with integer-to-rational coercion. -/
theorem mutDualNegQ_intCast (B : Matrix I I ℤ) (k : I) (m : I → ℤ) :
    mutDualNegQ B k (fun i ↦ (m i : ℚ)) = fun j ↦ (mutDualNeg B k m j : ℚ) := by
  ext j; by_cases hj : j = k <;> simp [hj]

/-- Compatibility of `mutDualPosQ` with integer-to-rational coercion. -/
theorem mutDualPosQ_intCast (B : Matrix I I ℤ) (k : I) (m : I → ℤ) :
    mutDualPosQ B k (fun i ↦ (m i : ℚ)) = fun j ↦ (mutDualPos B k m j : ℚ) := by
  ext j; by_cases hj : j = k <;> simp [hj]

end MutationDual

section MutationPrimal

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The primal mutation linear map `L_-` on `N = I → ℤ` (`weightedDot`-adjoint to `mutDualNeg`). -/
def mutPrimalNeg (B : Matrix I I ℤ) (k : I) (n : I → ℤ) : I → ℤ :=
  fun i ↦ if i = k then -n k + ∑ j : I, (B k j)⁺ * n j else n i

/-- The primal mutation linear map `L_+` on `N = I → ℤ` (`weightedDot`-adjoint to `mutDualPos`). -/
def mutPrimalPos (B : Matrix I I ℤ) (k : I) (n : I → ℤ) : I → ℤ :=
  fun i ↦ if i = k then -n k + ∑ j : I, (B k j)⁻ * n j else n i

@[simp] theorem mutPrimalNeg_apply (B : Matrix I I ℤ) (k : I) (n : I → ℤ) (i : I) :
    mutPrimalNeg B k n i = if i = k then -n k + ∑ j : I, (B k j)⁺ * n j else n i := rfl

@[simp] theorem mutPrimalPos_apply (B : Matrix I I ℤ) (k : I) (n : I → ℤ) (i : I) :
    mutPrimalPos B k n i = if i = k then -n k + ∑ j : I, (B k j)⁻ * n j else n i := rfl

@[simp] theorem mutPrimalNeg_squareMatrixMutation (B : Matrix I I ℤ) (k : I) :
    mutPrimalNeg (squareMatrixMutation B k) k = mutPrimalPos B k := by
  ext n i; by_cases hi : i = k <;> simp [hi, posPart_neg]

@[simp] theorem mutPrimalPos_squareMatrixMutation (B : Matrix I I ℤ) (k : I) :
    mutPrimalPos (squareMatrixMutation B k) k = mutPrimalNeg B k := by
  ext n i; by_cases hi : i = k <;> simp [hi, negPart_neg]

@[simp] theorem mutPrimalNeg_involutive {B : Matrix I I ℤ} {k : I} (hkk : B k k = 0) (n : I → ℤ) :
    mutPrimalNeg B k (mutPrimalNeg B k n) = n := by
  ext i
  by_cases hi : i = k
  · subst hi
    simp only [mutPrimalNeg_apply, ↓reduceIte]
    have hsum : ∑ j : I, (B i j)⁺ * (if j = i then -n i + ∑ r : I, (B i r)⁺ * n r else n j) =
        ∑ j : I, (B i j)⁺ * n j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j = i
      · subst hj; simp [hkk]
      · simp [hj]
    rw [hsum]; ring
  · simp [hi]

@[simp] theorem mutPrimalPos_involutive {B : Matrix I I ℤ} {k : I} (hkk : B k k = 0) (n : I → ℤ) :
    mutPrimalPos B k (mutPrimalPos B k n) = n := by
  ext i
  by_cases hi : i = k
  · subst hi
    simp only [mutPrimalPos_apply, ↓reduceIte]
    have hsum : ∑ j : I, (B i j)⁻ * (if j = i then -n i + ∑ r : I, (B i r)⁻ * n r else n j) =
        ∑ j : I, (B i j)⁻ * n j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j = i
      · subst hj; simp [hkk]
      · simp [hj]
    rw [hsum]; ring
  · simp [hi]

@[simp] theorem mutPrimalNeg_add (B : Matrix I I ℤ) (k : I) (n₁ n₂ : I → ℤ) :
    mutPrimalNeg B k (n₁ + n₂) = mutPrimalNeg B k n₁ + mutPrimalNeg B k n₂ := by
  ext i; by_cases hi : i = k
  · simp [hi, mul_add, Finset.sum_add_distrib]; ring
  · simp [hi]

@[simp] theorem mutPrimalPos_add (B : Matrix I I ℤ) (k : I) (n₁ n₂ : I → ℤ) :
    mutPrimalPos B k (n₁ + n₂) = mutPrimalPos B k n₁ + mutPrimalPos B k n₂ := by
  ext i; by_cases hi : i = k
  · simp [hi, mul_add, Finset.sum_add_distrib]; ring
  · simp [hi]

@[simp] theorem mutPrimalNeg_zero (B : Matrix I I ℤ) (k : I) : mutPrimalNeg B k 0 = 0 := by
  ext i; by_cases hi : i = k <;> simp [hi]

@[simp] theorem mutPrimalPos_zero (B : Matrix I I ℤ) (k : I) : mutPrimalPos B k 0 = 0 := by
  ext i; by_cases hi : i = k <;> simp [hi]

@[simp] theorem mutPrimalNeg_neg (B : Matrix I I ℤ) (k : I) (n : I → ℤ) :
    mutPrimalNeg B k (-n) = -mutPrimalNeg B k n := by
  ext i; by_cases hi : i = k <;> simp [hi]; ring

@[simp] theorem mutPrimalPos_neg (B : Matrix I I ℤ) (k : I) (n : I → ℤ) :
    mutPrimalPos B k (-n) = -mutPrimalPos B k n := by
  ext i; by_cases hi : i = k <;> simp [hi]; ring

/-- `ℤ`-homogeneity of `mutPrimalNeg B k` under scalar multiplication. -/
theorem mutPrimalNeg_smul (B : Matrix I I ℤ) (k : I) (c : ℤ) (n : I → ℤ) :
    mutPrimalNeg B k (c • n) = c • mutPrimalNeg B k n := by
  ext i; by_cases hi : i = k
  · simp only [mutPrimalNeg_apply, hi, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
    rw [mul_add, Finset.mul_sum]
    have hsum : ∑ j : I, (B k j)⁺ * (c * n j) = ∑ j : I, c * ((B k j)⁺ * n j) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]; ring
  · simp [hi]

/-- `ℤ`-homogeneity of `mutPrimalPos B k` under scalar multiplication. -/
theorem mutPrimalPos_smul (B : Matrix I I ℤ) (k : I) (c : ℤ) (n : I → ℤ) :
    mutPrimalPos B k (c • n) = c • mutPrimalPos B k n := by
  ext i; by_cases hi : i = k
  · simp only [mutPrimalPos_apply, hi, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
    rw [mul_add, Finset.mul_sum]
    have hsum : ∑ j : I, (B k j)⁻ * (c * n j) = ∑ j : I, c * ((B k j)⁻ * n j) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]; ring
  · simp [hi]

/-- Difference of the two dual mutation branches:
`mutDualNeg B k m - mutDualPos B k m = m k • pStar B (Pi.single k 1)`. -/
theorem mutDualNeg_sub_mutDualPos {B : Matrix I I ℤ} {k : I} (hkk : B k k = 0) (m : I → ℤ) :
    mutDualNeg B k m - mutDualPos B k m = m k • pStar B (Pi.single k 1) := by
  ext j
  by_cases hj : j = k
  · subst hj; simp [hkk]
  · simp only [Pi.sub_apply, mutDualNeg_apply, mutDualPos_apply, hj, ↓reduceIte, Pi.smul_apply,
      smul_eq_mul, pStar_single, mul_one]
    have h := posPart_sub_negPart (B j k)
    have h' : (-B j k)⁺ = (B j k)⁻ := posPart_neg (B j k)
    rw [h']
    calc m j + (B j k)⁻ * m k - (m j + (B j k)⁺ * m k)
        = m k * -((B j k)⁺ - (B j k)⁻) := by ring
      _ = m k * -B j k := by rw [h]

/-- Adjointness of `mutPrimalNeg` and `mutDualNeg` with respect to `weightedDot d`. -/
theorem weightedDot_mutPrimalNeg {B : Matrix I I ℤ} {d : I → ℤ} (hB : B.IsSkewSymmetrizer d)
    (k : I) (n m : I → ℤ) :
    weightedDot d (mutPrimalNeg B k n) m = weightedDot d n (mutDualNeg B k m) := by
  simp only [weightedDot_def, mutPrimalNeg_apply, mutDualNeg_apply]
  have hL : ∑ i : I, d i * (if i = k then -n k + ∑ j : I, (B k j)⁺ * n j else n i) * m i =
      d k * (-n k + ∑ j : I, (B k j)⁺ * n j) * m k +
        ∑ i ∈ Finset.univ.erase k, d i * n i * m i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    simp only [↓reduceIte]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [(Finset.mem_erase.mp hi).1]
  have hR : ∑ i : I, d i * n i * (if i = k then -m k else m i + (-B i k)⁺ * m k) =
      d k * n k * (-m k) +
        ∑ i ∈ Finset.univ.erase k, d i * n i * (m i + (-B i k)⁺ * m k) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    simp only [↓reduceIte]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [(Finset.mem_erase.mp hi).1]
  rw [hL, hR]
  have hsum : d k * (∑ j : I, (B k j)⁺ * n j) * m k =
      ∑ j ∈ Finset.univ.erase k, d j * n j * ((-B j k)⁺ * m k) := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    simp only [hB.apply_self k, posPart_zero, zero_mul, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmp : d k * (B k j)⁺ = d j * (-B j k)⁺ := by simpa [posPart_neg] using hB.mul_posPart k j
    calc d k * ((B k j)⁺ * n j) * m k = (d k * (B k j)⁺) * n j * m k := by ring
      _ = (d j * (-B j k)⁺) * n j * m k := by rw [hmp]
      _ = d j * n j * ((-B j k)⁺ * m k) := by ring
  have hR2 : ∑ i ∈ Finset.univ.erase k, d i * n i * (m i + (-B i k)⁺ * m k) =
      ∑ i ∈ Finset.univ.erase k, d i * n i * m i +
        ∑ i ∈ Finset.univ.erase k, d i * n i * ((-B i k)⁺ * m k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hR2, ← hsum]; ring

/-- Adjointness of `mutPrimalPos` and `mutDualPos` with respect to `weightedDot d`. -/
theorem weightedDot_mutPrimalPos {B : Matrix I I ℤ} {d : I → ℤ} (hB : B.IsSkewSymmetrizer d)
    (k : I) (n m : I → ℤ) :
    weightedDot d (mutPrimalPos B k n) m = weightedDot d n (mutDualPos B k m) := by
  have h := weightedDot_mutPrimalNeg (hB.squareMatrixMutation k) k n m
  simpa using h

/-- Rational adjointness of `mutPrimalNeg` and `mutDualNegQ`. -/
theorem weightedDotQ_mutPrimalNeg {B : Matrix I I ℤ} {d : I → ℤ} (hB : B.IsSkewSymmetrizer d)
    (k : I) (n : I → ℤ) (m : I → ℚ) :
    weightedDotQ d (fun i ↦ (mutPrimalNeg B k n i : ℚ)) m =
      weightedDotQ d (fun i ↦ (n i : ℚ)) (mutDualNegQ B k m) := by
  simp only [weightedDotQ_def, mutPrimalNeg_apply, mutDualNegQ_apply]
  have hL : ∑ i : I, (d i : ℚ) *
        ((if i = k then -n k + ∑ j : I, (B k j)⁺ * n j else n i : ℤ) : ℚ) * m i =
      (d k : ℚ) * (-(n k : ℚ) + ∑ j : I, (((B k j)⁺ : ℤ) : ℚ) * (n j : ℚ)) * m k +
        ∑ i ∈ Finset.univ.erase k, (d i : ℚ) * (n i : ℚ) * m i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    simp only [↓reduceIte, Int.cast_add, Int.cast_neg, Int.cast_sum, Int.cast_mul]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [(Finset.mem_erase.mp hi).1]
  have hR : ∑ i : I, (d i : ℚ) * (n i : ℚ) *
        (if i = k then -m k else m i + (((-B i k)⁺ : ℤ) : ℚ) * m k) =
      (d k : ℚ) * (n k : ℚ) * (-m k) +
        ∑ i ∈ Finset.univ.erase k, (d i : ℚ) * (n i : ℚ) * (m i + (((-B i k)⁺ : ℤ) : ℚ) * m k) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    simp only [↓reduceIte]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [(Finset.mem_erase.mp hi).1]
  rw [hL, hR]
  have hsum : (d k : ℚ) * (∑ j : I, (((B k j)⁺ : ℤ) : ℚ) * (n j : ℚ)) * m k =
      ∑ j ∈ Finset.univ.erase k, (d j : ℚ) * (n j : ℚ) * ((((-B j k)⁺ : ℤ) : ℚ) * m k) := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    simp only [hB.apply_self k, posPart_zero, Int.cast_zero, zero_mul, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmpZ : d k * (B k j)⁺ = d j * (-B j k)⁺ := by simpa [posPart_neg] using hB.mul_posPart k j
    have hmp : (d k : ℚ) * (((B k j)⁺ : ℤ) : ℚ) = (d j : ℚ) * (((-B j k)⁺ : ℤ) : ℚ) := by
      exact_mod_cast hmpZ
    calc (d k : ℚ) * ((((B k j)⁺ : ℤ) : ℚ) * (n j : ℚ)) * m k
        = ((d k : ℚ) * (((B k j)⁺ : ℤ) : ℚ)) * (n j : ℚ) * m k := by ring
      _ = ((d j : ℚ) * (((-B j k)⁺ : ℤ) : ℚ)) * (n j : ℚ) * m k := by rw [hmp]
      _ = (d j : ℚ) * (n j : ℚ) * ((((-B j k)⁺ : ℤ) : ℚ) * m k) := by ring
  have hR2 : ∑ i ∈ Finset.univ.erase k,
        (d i : ℚ) * (n i : ℚ) * (m i + (((-B i k)⁺ : ℤ) : ℚ) * m k) =
      ∑ i ∈ Finset.univ.erase k, (d i : ℚ) * (n i : ℚ) * m i +
        ∑ i ∈ Finset.univ.erase k, (d i : ℚ) * (n i : ℚ) * ((((-B i k)⁺ : ℤ) : ℚ) * m k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hR2, ← hsum]; ring

/-- Rational adjointness of `mutPrimalPos` and `mutDualPosQ`. -/
theorem weightedDotQ_mutPrimalPos {B : Matrix I I ℤ} {d : I → ℤ} (hB : B.IsSkewSymmetrizer d)
    (k : I) (n : I → ℤ) (m : I → ℚ) :
    weightedDotQ d (fun i ↦ (mutPrimalPos B k n i : ℚ)) m =
      weightedDotQ d (fun i ↦ (n i : ℚ)) (mutDualPosQ B k m) := by
  have h := weightedDotQ_mutPrimalNeg (hB.squareMatrixMutation k) k n m
  simpa using h

/-- `mutPrimalNeg B k` preserves `scSkewForm` from `squareMatrixMutation B k` to `B`. -/
theorem scSkewForm_mutPrimalNeg {B : Matrix I I ℤ} {d : I → ℤ} (hB : B.IsSkewSymmetrizer d)
    (k : I) (x y : I → ℤ) :
    scSkewForm B d (mutPrimalNeg B k x) (mutPrimalNeg B k y) =
      scSkewForm (squareMatrixMutation B k) d x y := by
  set C : Matrix I I ℤ := Matrix.of fun i ↦
    if i = k then -Pi.single k 1 else Pi.single i 1 + (B k i)⁺ • Pi.single k 1
  have hpull : ∀ z : I → ℤ, mutPrimalNeg B k z = fun r ↦ ∑ i : I, z i * C i r := by
    intro z; ext r
    by_cases hr : r = k
    · subst hr
      simp only [mutPrimalNeg_apply, ↓reduceIte]
      symm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      have hdiag : z r * C r r = -z r := by simp [C]
      have htail : ∑ i ∈ Finset.univ.erase r, z i * C i r = ∑ i : I, (B r i)⁺ * z i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
        simp only [hB.apply_self r, posPart_zero, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i ≠ r := (Finset.mem_erase.mp hi).1
        simp [C, hne, mul_comm]
      rw [hdiag, htail]
    · simp only [mutPrimalNeg_apply, hr, ↓reduceIte]
      rw [Finset.sum_eq_single r]
      · simp [C, hr]
      · intro i _ hir
        by_cases hik : i = k
        · subst hik; simp [C, hr]
        · simp [C, hik, hr, hir.symm]
      · intro h; exact absurd (Finset.mem_univ r) h
  rw [hpull x, hpull y]
  refine scSkewForm_linear_pullback (fun a b ↦ ?_) x y
  have hC : ∀ i, C i = if i = k then -Pi.single k 1 else Pi.single i 1 + (B k i)⁺ • Pi.single k 1 :=
    fun _ ↦ rfl
  rw [hC a, hC b]
  simpa using scSkewForm_cMatrix_step hB k 1 (Or.inl rfl) a b

/-- `mutPrimalPos B k` preserves `scSkewForm` from `squareMatrixMutation B k` to `B`. -/
theorem scSkewForm_mutPrimalPos {B : Matrix I I ℤ} {d : I → ℤ} (hB : B.IsSkewSymmetrizer d)
    (k : I) (x y : I → ℤ) :
    scSkewForm B d (mutPrimalPos B k x) (mutPrimalPos B k y) =
      scSkewForm (squareMatrixMutation B k) d x y := by
  have h := scSkewForm_mutPrimalNeg (hB.squareMatrixMutation k) k
    (mutPrimalPos B k x) (mutPrimalPos B k y)
  rw [mutPrimalNeg_squareMatrixMutation, mutPrimalPos_involutive (hB.apply_self k),
    mutPrimalPos_involutive (hB.apply_self k), squareMatrixMutation_squareMatrixMutation] at h
  exact h.symm

/-- `mutDualNeg` intertwines `pStar` via `mutPrimalNeg`. -/
theorem mutDualNeg_pStar_mutPrimalNeg {B : Matrix I I ℤ} {d : I → ℤ} (hB : B.IsSkewSymmetrizer d)
    (k : I) (y : I → ℤ) :
    mutDualNeg B k (pStar B (mutPrimalNeg B k y)) = pStar (squareMatrixMutation B k) y := by
  ext j
  have hdot := weightedDot_mutPrimalNeg hB k (Pi.single j 1) (pStar B (mutPrimalNeg B k y))
  rw [weightedDot_pStar_eq_scSkewForm hB, scSkewForm_mutPrimalNeg hB,
    ← weightedDot_pStar_eq_scSkewForm (hB.squareMatrixMutation k)] at hdot
  simp only [weightedDot_single_left, mul_one] at hdot
  exact mul_left_cancel₀ (hB.pos j).ne' hdot.symm

/-- `mutDualPos` intertwines `pStar` via `mutPrimalPos`. -/
theorem mutDualPos_pStar_mutPrimalPos {B : Matrix I I ℤ} {d : I → ℤ} (hB : B.IsSkewSymmetrizer d)
    (k : I) (y : I → ℤ) :
    mutDualPos B k (pStar B (mutPrimalPos B k y)) = pStar (squareMatrixMutation B k) y := by
  have h := mutDualNeg_pStar_mutPrimalNeg (hB.squareMatrixMutation k) k (mutPrimalPos B k y)
  rw [mutDualNeg_squareMatrixMutation, mutPrimalNeg_squareMatrixMutation,
    mutPrimalPos_involutive (hB.apply_self k), squareMatrixMutation_squareMatrixMutation] at h
  have h2 := congrArg (mutDualPos B k) h
  simpa using h2.symm

/-- Rational intertwining of `pStarQ` by `mutDualNegQ`. -/
theorem mutDualNegQ_pStarQ_mutPrimalNeg {B : Matrix I I ℤ} {d : I → ℤ} (hB : B.IsSkewSymmetrizer d)
    (k : I) (y : I → ℤ) :
    mutDualNegQ B k (pStarQ B (fun i ↦ (mutPrimalNeg B k y i : ℚ))) =
      pStarQ (squareMatrixMutation B k) (fun i ↦ (y i : ℚ)) := by
  rw [pStarQ_intCast, pStarQ_intCast, mutDualNegQ_intCast, mutDualNeg_pStar_mutPrimalNeg hB]

/-- Rational intertwining of `pStarQ` by `mutDualPosQ`. -/
theorem mutDualPosQ_pStarQ_mutPrimalPos {B : Matrix I I ℤ} {d : I → ℤ} (hB : B.IsSkewSymmetrizer d)
    (k : I) (y : I → ℤ) :
    mutDualPosQ B k (pStarQ B (fun i ↦ (mutPrimalPos B k y i : ℚ))) =
      pStarQ (squareMatrixMutation B k) (fun i ↦ (y i : ℚ)) := by
  rw [pStarQ_intCast, pStarQ_intCast, mutDualPosQ_intCast, mutDualPos_pStar_mutPrimalPos hB]

/-- Square matrix mutation preserves the determinant of a skew-symmetrizable matrix. -/
theorem det_squareMatrixMutation {B : Matrix I I ℤ} {d : I → ℤ} (hB : B.IsSkewSymmetrizer d)
    (k : I) :
    (squareMatrixMutation B k).det = B.det := by
  set P : Matrix I I ℤ := rowTransvectionNegMatrix k (fun i ↦ (B k i)⁺)
  set Q : Matrix I I ℤ := rowTransvectionNegMatrix k (fun j ↦ (-B j k)⁺)
  have hQ : ∀ m : I → ℤ, Q *ᵥ m = mutDualNeg B k m := by
    intro m; ext j
    rw [Matrix.mulVec, dotProduct]
    by_cases hj : j = k
    · subst hj
      rw [Finset.sum_eq_single j]
      · simp [Q, rowTransvectionNegMatrix_apply]
      · intro r _ hrj
        simp [Q, rowTransvectionNegMatrix_apply, hrj, Ne.symm hrj]
      · intro h; exact absurd (Finset.mem_univ j) h
    · simp only [mutDualNeg_apply, hj, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hk : Q j k * m k = (-B j k)⁺ * m k := by
        simp [Q, rowTransvectionNegMatrix_apply, hj]
      have hrest : ∑ r ∈ Finset.univ.erase k, Q j r * m r = m j := by
        rw [Finset.sum_eq_single j]
        · simp [Q, rowTransvectionNegMatrix_apply, hj]
        · intro r hr hrj
          have hrk : r ≠ k := (Finset.mem_erase.mp hr).1
          simp [Q, rowTransvectionNegMatrix_apply, hrk, Ne.symm hrj]
        · intro h; exact absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) h
      rw [hk, hrest]; ring
  have hP : ∀ y : I → ℤ, Pᵀ *ᵥ y = mutPrimalNeg B k y := by
    intro y; ext i
    rw [Matrix.mulVec, dotProduct]
    by_cases hi : i = k
    · subst hi
      simp only [mutPrimalNeg_apply, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hk : Pᵀ i i * y i = -y i := by
        simp [P, rowTransvectionNegMatrix_apply]
      have hrest : ∑ r ∈ Finset.univ.erase i, Pᵀ i r * y r = ∑ r : I, (B i r)⁺ * y r := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [hB.apply_self i, posPart_zero, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hri : r ≠ i := (Finset.mem_erase.mp hr).1
        simp [P, rowTransvectionNegMatrix_apply, hri]
      rw [hk, hrest]
    · simp only [mutPrimalNeg_apply, hi, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp [P, rowTransvectionNegMatrix_apply, hi]
      · intro r _ hri
        by_cases hrk : r = k
        · subst hrk
          simp [P, rowTransvectionNegMatrix_apply, hi, Ne.symm hi]
        · simp [P, rowTransvectionNegMatrix_apply, hi, hri]
      · intro h; exact absurd (Finset.mem_univ i) h
  have hmat : Q * B * Pᵀ = squareMatrixMutation B k := by
    ext j r
    have hmul := congr_fun (mutDualNeg_pStar_mutPrimalNeg hB k (Pi.single r 1)) j
    have hp1 : ∀ (M : Matrix I I ℤ) (v : I → ℤ), pStar M v = -(M *ᵥ v) := fun M v ↦ by
      ext t; simp [pStar_apply, Matrix.mulVec, dotProduct]
    rw [hp1, hp1, ← hQ, ← hP, Matrix.mulVec_neg] at hmul
    simp only [Pi.neg_apply, neg_inj] at hmul
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hmul
    simpa [Matrix.mulVec_single, mul_one] using hmul
  rw [← hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_rowTransvectionNegMatrix, det_rowTransvectionNegMatrix]
  ring

/-- Square matrix mutation preserves unimodularity of a skew-symmetrizable matrix. -/
theorem isUnit_det_squareMatrixMutation {B : Matrix I I ℤ} {d : I → ℤ}
    (hB : B.IsSkewSymmetrizer d) (hU : IsUnit B.det) (k : I) :
    IsUnit (squareMatrixMutation B k).det := by
  rw [det_squareMatrixMutation hB k]; exact hU

/-- `mutDualNeg` preserves `poissonPairing` from `B` to `squareMatrixMutation B k`. -/
theorem poissonPairing_mutDualNeg {B : Matrix I I ℤ} {d : I → ℤ} (hB : B.IsSkewSymmetrizer d)
    (hU : IsUnit B.det) (k : I) (m₁ m₂ : I → ℤ) :
    poissonPairing (squareMatrixMutation B k) d (mutDualNeg B k m₁) (mutDualNeg B k m₂) =
      poissonPairing B d m₁ m₂ := by
  have hU' := isUnit_det_squareMatrixMutation hB hU k
  set n₁ := pStarInv B m₁
  have hm₁ : m₁ = pStar B n₁ := (pStar_pStarInv hU m₁).symm
  have h1 : mutDualNeg B k m₁ = pStar (squareMatrixMutation B k) (mutPrimalNeg B k n₁) := by
    rw [hm₁, ← mutDualNeg_pStar_mutPrimalNeg hB k (mutPrimalNeg B k n₁),
      mutPrimalNeg_involutive (hB.apply_self k)]
  rw [h1, poissonPairing_pStar_left hU', ← weightedDot_mutPrimalNeg hB,
    mutPrimalNeg_involutive (hB.apply_self k), hm₁, poissonPairing_pStar_left hU]

/-- `mutDualPos` preserves `poissonPairing` from `B` to `squareMatrixMutation B k`. -/
theorem poissonPairing_mutDualPos {B : Matrix I I ℤ} {d : I → ℤ} (hB : B.IsSkewSymmetrizer d)
    (hU : IsUnit B.det) (k : I) (m₁ m₂ : I → ℤ) :
    poissonPairing (squareMatrixMutation B k) d (mutDualPos B k m₁) (mutDualPos B k m₂) =
      poissonPairing B d m₁ m₂ := by
  have hU' := isUnit_det_squareMatrixMutation hB hU k
  have h := poissonPairing_mutDualNeg (hB.squareMatrixMutation k) hU' k
    (mutDualPos B k m₁) (mutDualPos B k m₂)
  simpa using h.symm

end MutationPrimal

end MutationLinear

end TauCeti
