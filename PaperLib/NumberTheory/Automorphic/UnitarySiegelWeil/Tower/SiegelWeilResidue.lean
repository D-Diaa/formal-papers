/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Second-Term Regularized Siegel-Weil Residues on Unitary Witt Towers

This module develops an algebraic and complex-analytic framework for the second-term regularized
Siegel-Weil residue mechanism on unitary Witt towers, relating the residue of a Siegel-Eisenstein
series at the critical point `s₀ = (m - n) / 2` in the complementary range `n < m ≤ 2n` to the
regularized theta integral on the lower Witt-tower space `V'` of dimension `m' = 2n - m`, together
with the logarithmic-derivative shift linking the `z`-regularized upper theta integral
`upperRegTheta` to the second Laurent term `ctE`. The analytic theorems capture the abstract
meromorphic regularizer-cancellation calculus motivated by Kudla-Rallis (1994), Ichino (2004), and
Gan-Qiu-Takeda (2014).

## Main components

* **Section 1 (Witt-tower Hermitian geometry)**: `hyperbolicPlaneGram`, `wittStepEquiv`,
  `wittTowerGram`, `hermitianPairing`, `wittStepEmbed`, `wittTowerEmbedAdd`, `wittTowerEmbed`,
  `wittStepIsotropicFrame`, with Hermitian symmetry, determinant `(-1)^r * det J₀`, isometric
  embeddings, and split isotropic frames along `V_r = V₀ ⊕ ℍ^r`.
* **Section 2 (Regime arithmetic)**: `wittSpaceDim`, `siegelCriticalPoint`, `siegelCriticalPointC`,
  `complementaryDim`, `siegelWeilKappa`, `InSecondTermRange`, `HasLowerWittSpace`, `lowerWittIndex`.
* **Section 3 (Laurent and Capelli calculus)**: `HasSimplePoleAt`, `hasSimplePoleAt_mul_hasDerivAt`,
  `capelliPoly`, `capelliLogDeriv`, `krBoundaryRoots`, `harmonicSumC`.
* **Section 4 (Second-term residue and shift identities)**: `SecondTermSiegelWeilBundle` /
  `SecondTermSiegelWeilDatum`, `InComplementaryWittTower`, `IsAdmissibleRegularizer`,
  `HasRegularizedTowerResidue`, `HasRegularizedSecondTermMatch`,
  `secondTerm_siegelEisenstein_residue_eq_lowerTheta`,
  `secondTerm_regularized_laurent_decomposition`, `secondTerm_regularizer_shift_comparison`,
  `secondTerm_holomorphic_of_lowerTheta_zero`,
  `secondTerm_upperRegTheta_eq_ctE_of_lowerTheta_zero`, `secondTerm_capelli_harmonic_shift`.
* **Section 5 (Ground witnesses and drop-one sharpness)**: closed zero-binder realizations and five
  counterexamples verifying necessity of key hypotheses.

## References

* S. S. Kudla and S. Rallis, Ann. of Math. (2) **140** (1994), no. 1, 1-80, MR1289491.
* A. Ichino, Math. Z. **247** (2004), no. 2, 241-277, MR2064052.
* W. T. Gan, Y. Qiu, and S. Takeda, Invent. Math. **198** (2014), no. 3, 739-831, MR3279536.

## Tags

Siegel-Weil formula, Witt tower, Hermitian space, Eisenstein series, residue, regularizer
-/

public section

namespace PaperLib.UnitaryWeil

open Filter Matrix Finset
open scoped Topology BigOperators

/-! ## Section 1: Hermitian Witt Towers and Isometric Descent -/

section WittTowerGeometry

universe u

/-- Standard split hyperbolic plane Gram matrix `H = [[0, 1], [1, 0]]` over a commutative ring. -/
@[expose] def hyperbolicPlaneGram (R : Type u) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  !![0, 1; 1, 0]

/-- The standard hyperbolic plane Gram matrix is Hermitian for any ring involution. -/
theorem isHermitian_hyperbolicPlaneGram (R : Type u) [CommRing R] [StarRing R] :
    (hyperbolicPlaneGram R).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hyperbolicPlaneGram]

/-- The standard hyperbolic plane Gram matrix has determinant `-1`. -/
@[simp] theorem det_hyperbolicPlaneGram (R : Type u) [CommRing R] :
    (hyperbolicPlaneGram R).det = -1 := by
  simp [hyperbolicPlaneGram, Matrix.det_fin_two]

/-- Equivalence splitting `Fin (m₀ + 2 * (r + 1))` into the lower tower indices and the newly
adjoined hyperbolic plane `Fin 2`. -/
@[expose] def wittStepEquiv (m₀ r : ℕ) : Fin (m₀ + 2 * r) ⊕ Fin 2 ≃ Fin (m₀ + 2 * (r + 1)) :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- Iterated Hermitian Gram matrix `J₀ ⊕ ℍ^r` at level `r` of the Witt tower above `J₀`. -/
@[expose] def wittTowerGram {R : Type u} [CommRing R] {m₀ : ℕ}
    (J₀ : Matrix (Fin m₀) (Fin m₀) R) :
    (r : ℕ) → Matrix (Fin (m₀ + 2 * r)) (Fin (m₀ + 2 * r)) R
  | 0 => J₀
  | r + 1 =>
    (Matrix.fromBlocks (wittTowerGram J₀ r) 0 0 (hyperbolicPlaneGram R)).reindex
      (wittStepEquiv m₀ r) (wittStepEquiv m₀ r)

/-- Every Gram matrix in the Witt tower above a Hermitian kernel `J₀` is Hermitian. -/
theorem isHermitian_wittTowerGram {R : Type u} [CommRing R] [StarRing R] {m₀ : ℕ}
    {J₀ : Matrix (Fin m₀) (Fin m₀) R} (hJ₀ : J₀.IsHermitian) (r : ℕ) :
    (wittTowerGram J₀ r).IsHermitian := by
  induction r with
  | zero => exact hJ₀
  | succ r ih =>
    change ((Matrix.fromBlocks (wittTowerGram J₀ r) 0 0 (hyperbolicPlaneGram R)).reindex
      (wittStepEquiv m₀ r) (wittStepEquiv m₀ r)).IsHermitian
    have hblk : (Matrix.fromBlocks (wittTowerGram J₀ r) 0 0 (hyperbolicPlaneGram R)).IsHermitian :=
      Matrix.isHermitian_fromBlocks_iff.mpr
        ⟨ih, by simp, by simp, isHermitian_hyperbolicPlaneGram R⟩
    rw [Matrix.IsHermitian, Matrix.conjTranspose_reindex]
    exact congrArg (Matrix.reindex (wittStepEquiv m₀ r) (wittStepEquiv m₀ r)) hblk

/-- The determinant of the level-`r` Witt-tower Gram matrix equals `(-1)^r * det J₀`. -/
@[simp] theorem det_wittTowerGram {R : Type u} [CommRing R] {m₀ : ℕ}
    (J₀ : Matrix (Fin m₀) (Fin m₀) R) (r : ℕ) :
    (wittTowerGram J₀ r).det = (-1 : R) ^ r * J₀.det := by
  induction r with
  | zero => simp [wittTowerGram]
  | succ r ih =>
    change ((Matrix.fromBlocks (wittTowerGram J₀ r) 0 0 (hyperbolicPlaneGram R)).reindex
      (wittStepEquiv m₀ r) (wittStepEquiv m₀ r)).det = (-1 : R) ^ (r + 1) * J₀.det
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, ih, det_hyperbolicPlaneGram]
    ring

/-- The level-`r` Witt-tower Gram matrix is nondegenerate iff the anisotropic kernel `J₀` is. -/
theorem isUnit_det_wittTowerGram_iff {R : Type u} [CommRing R] {m₀ : ℕ}
    (J₀ : Matrix (Fin m₀) (Fin m₀) R) (r : ℕ) :
    IsUnit (wittTowerGram J₀ r).det ↔ IsUnit J₀.det := by
  rw [det_wittTowerGram]
  have hunit : IsUnit ((-1 : R) ^ r) := (isUnit_one.neg).pow r
  exact ⟨fun h ↦ (IsUnit.mul_iff.mp h).2, fun h ↦ hunit.mul h⟩

/-- Sesquilinear Hermitian pairing `⟨u, v⟩_J = uᴴ J v` associated to a Gram matrix `J`. -/
@[expose] def hermitianPairing {R : Type u} [CommRing R] [StarRing R] {m : ℕ}
    (J : Matrix (Fin m) (Fin m) R) (u v : Fin m → R) : R :=
  dotProduct (star u) (J.mulVec v)

/-- One-step isometric inclusion `V_r ↪ V_{r + 1} = V_r ⊕ ℍ` padding the hyperbolic plane by `0`. -/
@[expose] def wittStepEmbed {R : Type u} [Zero R] {m₀ : ℕ} (r : ℕ)
    (v : Fin (m₀ + 2 * r) → R) : Fin (m₀ + 2 * (r + 1)) → R :=
  Sum.elim v 0 ∘ (wittStepEquiv m₀ r).symm

/-- Block-orthogonal pairing split on `V_{r + 1} = V_r ⊕ ℍ`. -/
private theorem hermitianPairing_wittStepSplit {R : Type u} [CommRing R] [StarRing R] {m₀ : ℕ}
    (J₀ : Matrix (Fin m₀) (Fin m₀) R) (r : ℕ)
    (x₁ y₁ : Fin (m₀ + 2 * r) → R) (x₂ y₂ : Fin 2 → R) :
    hermitianPairing (wittTowerGram J₀ (r + 1))
      (Sum.elim x₁ x₂ ∘ (wittStepEquiv m₀ r).symm)
      (Sum.elim y₁ y₂ ∘ (wittStepEquiv m₀ r).symm) =
    hermitianPairing (wittTowerGram J₀ r) x₁ y₁ +
      hermitianPairing (hyperbolicPlaneGram R) x₂ y₂ := by
  let e := wittStepEquiv m₀ r
  have hgram : wittTowerGram J₀ (r + 1) =
      (Matrix.fromBlocks (wittTowerGram J₀ r) 0 0 (hyperbolicPlaneGram R)).reindex e e := rfl
  unfold hermitianPairing
  rw [hgram]
  have hmv :
      ((Matrix.fromBlocks (wittTowerGram J₀ r) 0 0 (hyperbolicPlaneGram R)).reindex e e).mulVec
        (Sum.elim y₁ y₂ ∘ e.symm) =
      Sum.elim ((wittTowerGram J₀ r).mulVec y₁) ((hyperbolicPlaneGram R).mulVec y₂) ∘ e.symm := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Function.comp_apply]
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type]
    cases e.symm i with
    | inl a =>
      simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.mulVec, dotProduct]
    | inr b =>
      simp [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mulVec, dotProduct]
  change dotProduct (star (Sum.elim x₁ x₂ ∘ e.symm))
      (((Matrix.fromBlocks (wittTowerGram J₀ r) 0 0 (hyperbolicPlaneGram R)).reindex e e).mulVec
        (Sum.elim y₁ y₂ ∘ e.symm)) = _
  rw [hmv]
  simp only [dotProduct]
  rw [← e.sum_comp]
  simp [Fintype.sum_sum_type]

/-- `wittStepEmbed` preserves the Hermitian pairing along `V_r ↪ V_{r + 1}`. -/
@[simp] theorem hermitianPairing_wittStepEmbed {R : Type u} [CommRing R] [StarRing R] {m₀ : ℕ}
    (J₀ : Matrix (Fin m₀) (Fin m₀) R) (r : ℕ) (u v : Fin (m₀ + 2 * r) → R) :
    hermitianPairing (wittTowerGram J₀ (r + 1)) (wittStepEmbed r u) (wittStepEmbed r v) =
      hermitianPairing (wittTowerGram J₀ r) u v := by
  simpa [wittStepEmbed, hermitianPairing] using
    hermitianPairing_wittStepSplit J₀ r u v 0 0

/-- Iterated Witt-tower inclusion `V_r ↪ V_{r + d}` obtained by `d` hyperbolic-plane steps. -/
@[expose] def wittTowerEmbedAdd {R : Type u} [Zero R] {m₀ r : ℕ} :
    (d : ℕ) → (Fin (m₀ + 2 * r) → R) → (Fin (m₀ + 2 * (r + d)) → R)
  | 0, v => v
  | d + 1, v => wittStepEmbed (r + d) (wittTowerEmbedAdd d v)

/-- `wittTowerEmbedAdd` is a Hermitian isometry for every nonnegative step count `d`. -/
private theorem hermitianPairing_wittTowerEmbedAdd {R : Type u} [CommRing R] [StarRing R] {m₀ r : ℕ}
    (J₀ : Matrix (Fin m₀) (Fin m₀) R) (d : ℕ) (u v : Fin (m₀ + 2 * r) → R) :
    hermitianPairing (wittTowerGram J₀ (r + d))
      (wittTowerEmbedAdd d u) (wittTowerEmbedAdd d v) =
      hermitianPairing (wittTowerGram J₀ r) u v := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change hermitianPairing (wittTowerGram J₀ ((r + d) + 1))
      (wittStepEmbed (r + d) (wittTowerEmbedAdd d u))
      (wittStepEmbed (r + d) (wittTowerEmbedAdd d v)) =
      hermitianPairing (wittTowerGram J₀ r) u v
    rw [hermitianPairing_wittStepEmbed, ih]

/-- Iterated Witt-tower inclusion `V_{r₁} ↪ V_{r₂}` for `r₁ ≤ r₂`. -/
@[expose] def wittTowerEmbed {R : Type u} [Zero R] {m₀ r₁ r₂ : ℕ} (h : r₁ ≤ r₂)
    (v : Fin (m₀ + 2 * r₁) → R) : Fin (m₀ + 2 * r₂) → R :=
  wittTowerEmbedAdd (r₂ - r₁) v ∘ Fin.cast (by omega)

/-- Transport lemma identifying `wittTowerEmbedAdd` across equal step counts. -/
private theorem wittTowerEmbedAdd_cast {R : Type u} [Zero R] {m₀ r₁ d₁ d₂ : ℕ}
    (hd : d₁ = d₂) (w : Fin (m₀ + 2 * r₁) → R) :
    wittTowerEmbedAdd d₁ w ∘ Fin.cast (by rw [hd]) = wittTowerEmbedAdd d₂ w := by
  subst hd
  rfl

/-- The iterated Witt-tower embedding `V_{r₁} ↪ V_{r₂}` is a Hermitian isometry. -/
@[simp] theorem hermitianPairing_wittTowerEmbed {R : Type u} [CommRing R] [StarRing R] {m₀ : ℕ}
    (J₀ : Matrix (Fin m₀) (Fin m₀) R) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂)
    (u v : Fin (m₀ + 2 * r₁) → R) :
    hermitianPairing (wittTowerGram J₀ r₂) (wittTowerEmbed h u) (wittTowerEmbed h v) =
      hermitianPairing (wittTowerGram J₀ r₁) u v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have hcast : ∀ w : Fin (m₀ + 2 * r₁) → R,
      wittTowerEmbed (m₀ := m₀) h w = wittTowerEmbedAdd d w := fun w ↦
    wittTowerEmbedAdd_cast (Nat.add_sub_cancel_left r₁ d) w
  rw [hcast u, hcast v, hermitianPairing_wittTowerEmbedAdd]

/-- Canonical dual isotropic basis `(e, f)` of the newly split hyperbolic plane inside
`V_{r + 1} = V_r ⊕ ℍ`. -/
@[expose] def wittStepIsotropicFrame {R : Type u} [CommRing R] {m₀ : ℕ} (r : ℕ) :
    (Fin (m₀ + 2 * (r + 1)) → R) × (Fin (m₀ + 2 * (r + 1)) → R) :=
  (Sum.elim 0 (fun j : Fin 2 ↦ if j = 0 then (1 : R) else 0) ∘ (wittStepEquiv m₀ r).symm,
   Sum.elim 0 (fun j : Fin 2 ↦ if j = 1 then (1 : R) else 0) ∘ (wittStepEquiv m₀ r).symm)

/-- The split frame `(e, f)` of `V_{r + 1} = V_r ⊕ ℍ` is isotropic, dual (`⟨e, f⟩ = 1`), and
orthogonal to the embedded lower space `V_r`. -/
theorem wittStepIsotropicFrame_pairing {R : Type u} [CommRing R] [StarRing R] {m₀ : ℕ}
    (J₀ : Matrix (Fin m₀) (Fin m₀) R) (r : ℕ) (v : Fin (m₀ + 2 * r) → R) :
    let ef := wittStepIsotropicFrame (R := R) (m₀ := m₀) r
    hermitianPairing (wittTowerGram J₀ (r + 1)) ef.1 ef.1 = 0 ∧
      hermitianPairing (wittTowerGram J₀ (r + 1)) ef.2 ef.2 = 0 ∧
      hermitianPairing (wittTowerGram J₀ (r + 1)) ef.1 ef.2 = 1 ∧
      hermitianPairing (wittTowerGram J₀ (r + 1)) ef.1 (wittStepEmbed r v) = 0 ∧
      hermitianPairing (wittTowerGram J₀ (r + 1)) ef.2 (wittStepEmbed r v) = 0 := by
  intro ef
  let b₁ : Fin 2 → R := fun j ↦ if j = 0 then 1 else 0
  let b₂ : Fin 2 → R := fun j ↦ if j = 1 then 1 else 0
  have hb11 : hermitianPairing (hyperbolicPlaneGram R) b₁ b₁ = 0 := by
    simp [hermitianPairing, hyperbolicPlaneGram, b₁, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hb22 : hermitianPairing (hyperbolicPlaneGram R) b₂ b₂ = 0 := by
    simp [hermitianPairing, hyperbolicPlaneGram, b₂, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hb12 : hermitianPairing (hyperbolicPlaneGram R) b₁ b₂ = 1 := by
    simp [hermitianPairing, hyperbolicPlaneGram, b₁, b₂, dotProduct, Matrix.mulVec,
      Fin.sum_univ_two]
  have hzeroL : ∀ y : Fin (m₀ + 2 * r) → R,
      hermitianPairing (wittTowerGram J₀ r) 0 y = 0 := fun y ↦ by
    simp [hermitianPairing]
  have hzeroR : ∀ x : Fin 2 → R, hermitianPairing (hyperbolicPlaneGram R) x 0 = 0 := fun x ↦ by
    simp [hermitianPairing]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [ef, wittStepIsotropicFrame, b₁, hzeroL, hb11] using
      hermitianPairing_wittStepSplit J₀ r 0 0 b₁ b₁
  · simpa [ef, wittStepIsotropicFrame, b₂, hzeroL, hb22] using
      hermitianPairing_wittStepSplit J₀ r 0 0 b₂ b₂
  · simpa [ef, wittStepIsotropicFrame, b₁, b₂, hzeroL, hb12] using
      hermitianPairing_wittStepSplit J₀ r 0 0 b₁ b₂
  · simpa [ef, wittStepIsotropicFrame, wittStepEmbed, b₁, hzeroL, hzeroR] using
      hermitianPairing_wittStepSplit J₀ r 0 v b₁ 0
  · simpa [ef, wittStepIsotropicFrame, wittStepEmbed, b₂, hzeroL, hzeroR] using
      hermitianPairing_wittStepSplit J₀ r 0 v b₂ 0

end WittTowerGeometry

/-! ## Section 2: Witt-Tower Regime Arithmetic and Complementary Lower Spaces -/

section RegimeArithmetic

/-- Hermitian dimension `m = m₀ + 2r` of the space `V_r = V₀ ⊕ ℍ^r` in a Witt tower. -/
@[expose] def wittSpaceDim (m₀ r : ℕ) : ℕ := m₀ + 2 * r

/-- Kudla-Rallis critical point `s₀(m, n) = (m - n) / 2` in `ℚ` for `(U(V), U(n, n))`. -/
@[expose] def siegelCriticalPoint (m n : ℕ) : ℚ := ((m : ℚ) - (n : ℚ)) / 2

/-- Kudla-Rallis critical point `s₀(m, n) = (m - n) / 2` in `ℂ` for `(U(V), U(n, n))`. -/
@[expose] noncomputable def siegelCriticalPointC (m n : ℕ) : ℂ := ((m : ℂ) - (n : ℂ)) / 2

/-- Complementary lower Witt-tower dimension `m' = 2n - m` in the second-term range. -/
@[expose] def complementaryDim (m n : ℕ) : ℕ := 2 * n - m

/-- Canonical Siegel-Weil calibration constant `κ(m, n)`: `2` at the boundary `m = 2n` and `1`
for `m < 2n`. -/
@[expose] def siegelWeilKappa (m n : ℕ) : ℚ := if m = 2 * n then 2 else 1

/-- The second-term (complementary) dimension range `n < m ≤ 2n` for `(U(V), U(n, n))`. -/
@[expose] def InSecondTermRange (m n : ℕ) : Prop := n < m ∧ m ≤ 2 * n

/-- Exact arithmetic criterion for a Witt-tower space `V_r = V₀ ⊕ ℍ^r` to lie in the second-term
range and admit a complementary lower space `V_{r'}` of dimension `2n - m` in the same Witt tower:
`n < m₀ + 2r` and `m₀ + r ≤ n`. -/
@[expose] def HasLowerWittSpace (m₀ r n : ℕ) : Prop := n < wittSpaceDim m₀ r ∧ m₀ + r ≤ n

/-- Witt index `r' = n - m₀ - r` of the complementary lower Witt-tower space `V'`. -/
@[expose] def lowerWittIndex (m₀ r n : ℕ) : ℕ := n - m₀ - r

/-- Explicit formula `wittSpaceDim m₀ r = m₀ + 2 * r`. -/
theorem wittSpaceDim_eq (m₀ r : ℕ) : wittSpaceDim m₀ r = m₀ + 2 * r := rfl

/-- Explicit formula `siegelCriticalPoint m n = (m - n) / 2`. -/
theorem siegelCriticalPoint_eq (m n : ℕ) :
    siegelCriticalPoint m n = ((m : ℚ) - (n : ℚ)) / 2 := rfl

/-- Explicit formula `complementaryDim m n = 2 * n - m`. -/
theorem complementaryDim_eq (m n : ℕ) : complementaryDim m n = 2 * n - m := rfl

/-- Constructor lemma for `InSecondTermRange m n` from `n < m` and `m ≤ 2 * n`. -/
theorem inSecondTermRange_of_lt_le {m n : ℕ} (hgt : n < m) (hle : m ≤ 2 * n) :
    InSecondTermRange m n :=
  ⟨hgt, hle⟩

/-- Existence of a complementary lower Witt-tower space implies `m = m₀ + 2r` lies in the
second-term range `n < m ≤ 2n`. -/
theorem hasLowerWittSpace_inSecondTermRange {m₀ r n : ℕ} (h : HasLowerWittSpace m₀ r n) :
    InSecondTermRange (wittSpaceDim m₀ r) n := by
  rcases h with ⟨hgt, hle⟩
  exact ⟨hgt, by unfold wittSpaceDim; omega⟩

/-- The complementary space `V_{r'}` has dimension `m₀ + 2r' = 2n - m`. -/
theorem lowerWittSpace_dim_eq_complementaryDim {m₀ r n : ℕ} (h : HasLowerWittSpace m₀ r n) :
    wittSpaceDim m₀ (lowerWittIndex m₀ r n) = complementaryDim (wittSpaceDim m₀ r) n := by
  rcases h with ⟨hgt, hle⟩
  unfold wittSpaceDim lowerWittIndex complementaryDim at *
  omega

/-- The complementary Witt index satisfies `r' < r` with exact Witt descent step `r - r' = m - n`.
-/
theorem lowerWittIndex_lt_and_step {m₀ r n : ℕ} (h : HasLowerWittSpace m₀ r n) :
    lowerWittIndex m₀ r n < r ∧ r - lowerWittIndex m₀ r n = wittSpaceDim m₀ r - n := by
  rcases h with ⟨hgt, hle⟩
  unfold wittSpaceDim lowerWittIndex at *
  omega

/-- The Siegel-Weil critical points of `V` and its complementary lower space `V'` are negatives of
each other: `s₀(2n - m, n) = -s₀(m, n)`. -/
theorem siegelCriticalPoint_complementary_eq_neg {m n : ℕ} (h : InSecondTermRange m n) :
    siegelCriticalPoint (complementaryDim m n) n = -siegelCriticalPoint m n := by
  rcases h with ⟨_, hle⟩
  unfold siegelCriticalPoint complementaryDim
  have hcast : ((2 * n - m : ℕ) : ℚ) = 2 * (n : ℚ) - (m : ℚ) := by
    rw [Nat.cast_sub hle]
    push_cast
    ring
  rw [hcast]
  ring

/-- In the second-term range `n < m ≤ 2n`, the critical point satisfies `0 < s₀(m, n) ≤ n / 2`. -/
theorem siegelCriticalPoint_pos_of_inSecondTermRange {m n : ℕ} (h : InSecondTermRange m n) :
    0 < siegelCriticalPoint m n ∧ siegelCriticalPoint m n ≤ (n : ℚ) / 2 := by
  rcases h with ⟨hgt, hle⟩
  have hgtQ : (n : ℚ) < (m : ℚ) := Nat.cast_lt.mpr hgt
  have hleQ : (m : ℚ) ≤ 2 * (n : ℚ) := by exact_mod_cast hle
  unfold siegelCriticalPoint
  constructor <;> linarith

/-- When the anisotropic kernel dimension `m₀` exceeds `2n - m`, no space in the Witt tower
`V₀ ⊕ ℍ^{r'}` has the complementary dimension `2n - m` (Ichino-Yamana holomorphy regime). -/
theorem no_lowerWittSpace_of_anisoDim_gt {m₀ r n : ℕ}
    (h : complementaryDim (wittSpaceDim m₀ r) n < m₀) :
    ¬ ∃ r' : ℕ, wittSpaceDim m₀ r' = complementaryDim (wittSpaceDim m₀ r) n := by
  rintro ⟨r', hr'⟩
  unfold wittSpaceDim complementaryDim at *
  omega

/-- Within `HasLowerWittSpace m₀ r n`, the upper boundary `m = 2n` occurs iff the space is split
hyperbolic of rank `2n` (`m₀ = 0` and `r = n`). -/
theorem boundary_split_case_iff {m₀ r n : ℕ} (h : HasLowerWittSpace m₀ r n) :
    wittSpaceDim m₀ r = 2 * n ↔ m₀ = 0 ∧ r = n := by
  rcases h with ⟨hgt, hle⟩
  unfold wittSpaceDim at *
  omega

end RegimeArithmetic

/-! ## Section 3: Complex Simple-Pole Laurent Calculus and Capelli Regularizers -/

section LaurentCalculus

/-- `f : ℂ → ℂ` has a simple-pole Laurent expansion around `s₀` with residue `resVal` and constant
term `ctVal`: `f(s) - resVal / (s - s₀) → ctVal` as `s → s₀` in `{s₀}ᶜ`. -/
@[expose] def HasSimplePoleAt (f : ℂ → ℂ) (s₀ resVal ctVal : ℂ) : Prop :=
  Tendsto (fun s ↦ f s - resVal / (s - s₀)) (𝓝[≠] s₀) (𝓝 ctVal)

/-- In `ℂ`, the punctured neighborhood filter `𝓝[≠] s₀` is nontrivial (`NeBot`). -/
private theorem nhdsWithin_compl_neBot (s₀ : ℂ) : (𝓝[≠] s₀).NeBot := by
  rw [nhdsWithin_neBot]
  intro U hU
  rcases Metric.mem_nhds_iff.mp hU with ⟨ε, hε, hball⟩
  refine ⟨s₀ + ((ε / 2 : ℝ) : ℂ), hball ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    linarith
  · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left, Complex.ofReal_eq_zero]
    linarith

/-- If `f` has simple-pole Laurent data `(r, c)` at `s₀`, then `(s - s₀) * f(s) → r` as
`s → s₀` in `{s₀}ᶜ`. -/
theorem hasSimplePoleAt_tendsto_residue {f : ℂ → ℂ} {s₀ r c : ℂ}
    (hf : HasSimplePoleAt f s₀ r c) :
    Tendsto (fun s ↦ (s - s₀) * f s) (𝓝[≠] s₀) (𝓝 r) := by
  have hsub : Tendsto (fun s : ℂ ↦ s - s₀) (𝓝[≠] s₀) (𝓝 (s₀ - s₀)) :=
    (continuousAt_id.sub continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
  rw [sub_self] at hsub
  have hprod : Tendsto (fun s ↦ (s - s₀) * (f s - r / (s - s₀)) + r) (𝓝[≠] s₀) (𝓝 (0 * c + r)) :=
    (hsub.mul hf).add tendsto_const_nhds
  rw [zero_mul, zero_add] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hne : s - s₀ ≠ 0 := sub_ne_zero.mpr hs
  field_simp [hne]
  ring

/-- The residue and constant term of a simple-pole Laurent expansion at `s₀` are unique. -/
theorem hasSimplePoleAt_unique {f : ℂ → ℂ} {s₀ r₁ c₁ r₂ c₂ : ℂ}
    (h₁ : HasSimplePoleAt f s₀ r₁ c₁) (h₂ : HasSimplePoleAt f s₀ r₂ c₂) :
    r₁ = r₂ ∧ c₁ = c₂ := by
  have : (𝓝[≠] s₀).NeBot := nhdsWithin_compl_neBot s₀
  have hr : r₁ = r₂ :=
    tendsto_nhds_unique (hasSimplePoleAt_tendsto_residue h₁) (hasSimplePoleAt_tendsto_residue h₂)
  subst hr
  exact ⟨rfl, tendsto_nhds_unique h₁ h₂⟩

/-- A function with finite punctured limit `c` at `s₀` has simple-pole data `(0, c)`. -/
theorem hasSimplePoleAt_of_tendsto {f : ℂ → ℂ} {s₀ c : ℂ}
    (hf : Tendsto f (𝓝[≠] s₀) (𝓝 c)) : HasSimplePoleAt f s₀ 0 c := by
  simpa [HasSimplePoleAt] using hf

/-- Having simple-pole data `(0, c)` at `s₀` is equivalent to having punctured limit `c`. -/
theorem hasSimplePoleAt_zero_res_iff_tendsto {f : ℂ → ℂ} {s₀ c : ℂ} :
    HasSimplePoleAt f s₀ 0 c ↔ Tendsto f (𝓝[≠] s₀) (𝓝 c) := by
  simp [HasSimplePoleAt]

/-- Additivity of simple-pole Laurent expansions. -/
theorem hasSimplePoleAt_add {f g : ℂ → ℂ} {s₀ r₁ c₁ r₂ c₂ : ℂ}
    (hf : HasSimplePoleAt f s₀ r₁ c₁) (hg : HasSimplePoleAt g s₀ r₂ c₂) :
    HasSimplePoleAt (fun s ↦ f s + g s) s₀ (r₁ + r₂) (c₁ + c₂) := by
  have hsum := hf.add hg
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  ring

/-- Scalar linearity of simple-pole Laurent expansions. -/
theorem hasSimplePoleAt_const_mul {f : ℂ → ℂ} {s₀ r c a : ℂ}
    (hf : HasSimplePoleAt f s₀ r c) :
    HasSimplePoleAt (fun s ↦ a * f s) s₀ (a * r) (a * c) := by
  have hmul := tendsto_const_nhds (x := a) |>.mul hf
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  ring

/-- Congruence of simple-pole Laurent expansions for functions equal on a punctured neighborhood. -/
theorem hasSimplePoleAt_congr_eventually {f g : ℂ → ℂ} {s₀ r c : ℂ}
    (hfg : f =ᶠ[𝓝[≠] s₀] g) (hf : HasSimplePoleAt f s₀ r c) :
    HasSimplePoleAt g s₀ r c := by
  refine hf.congr' ?_
  filter_upwards [hfg] with s hs
  rw [hs]

/-- Multiplication of a simple-pole function `f` by a differentiable regularizer eigenvalue `φ`
scales the residue by `φ(s₀)` and shifts the constant term by `φ'(s₀) * r`. -/
theorem hasSimplePoleAt_mul_hasDerivAt {φ f : ℂ → ℂ} {s₀ φ' r c : ℂ}
    (hφ : HasDerivAt φ φ' s₀) (hf : HasSimplePoleAt f s₀ r c) :
    HasSimplePoleAt (fun s ↦ φ s * f s) s₀ (φ s₀ * r) (φ s₀ * c + φ' * r) := by
  have hcont : Tendsto φ (𝓝[≠] s₀) (𝓝 (φ s₀)) :=
    hφ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hslope : Tendsto (fun s ↦ (φ s - φ s₀) / (s - s₀)) (𝓝[≠] s₀) (𝓝 φ') := by
    have hs := hφ.tendsto_slope
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    simp only [slope_def_field]
  have hcomb :
      Tendsto (fun s ↦ φ s * (f s - r / (s - s₀)) + ((φ s - φ s₀) / (s - s₀)) * r)
        (𝓝[≠] s₀) (𝓝 (φ s₀ * c + φ' * r)) :=
    (hcont.mul hf).add (hslope.mul tendsto_const_nhds)
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hne : s - s₀ ≠ 0 := sub_ne_zero.mpr hs
  field_simp [hne]
  ring

/-- Monic Capelli / Kudla-Rallis regularizing polynomial `∏_{j : Fin d} (s - roots j)`. -/
@[expose] def capelliPoly {d : ℕ} (roots : Fin d → ℂ) (s : ℂ) : ℂ :=
  ∏ j : Fin d, (s - roots j)

/-- A monic Capelli polynomial is nonzero at `s₀` iff `s₀` avoids every boundary root. -/
theorem capelliPoly_ne_zero_iff {d : ℕ} (roots : Fin d → ℂ) (s₀ : ℂ) :
    capelliPoly roots s₀ ≠ 0 ↔ ∀ j : Fin d, s₀ ≠ roots j := by
  simp [capelliPoly, Finset.prod_ne_zero_iff, sub_ne_zero]

/-- Logarithmic derivative `∑_{j : Fin d} (s - roots j)⁻¹` of `capelliPoly roots`. -/
@[expose] noncomputable def capelliLogDeriv {d : ℕ} (roots : Fin d → ℂ) (s : ℂ) : ℂ :=
  ∑ j : Fin d, (s - roots j)⁻¹

/-- Derivative of a finite monic product over any finite set. -/
private theorem hasDerivAt_finset_prod_sub {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (roots : ι → ℂ) (s₀ : ℂ) :
    HasDerivAt (fun s ↦ ∏ j ∈ S, (s - roots j))
      (∑ j ∈ S, ∏ k ∈ S.erase j, (s₀ - roots k)) s₀ := by
  induction S using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const s₀ (1 : ℂ)
  | @insert a S ha ih =>
    have hlin : HasDerivAt (fun s : ℂ ↦ s - roots a) 1 s₀ :=
      (hasDerivAt_id s₀).sub_const (roots a)
    have hmul := hlin.mul ih
    have hfun : (fun s ↦ ∏ j ∈ insert a S, (s - roots j)) =
        fun s ↦ (s - roots a) * ∏ j ∈ S, (s - roots j) := by
      ext s
      rw [Finset.prod_insert ha]
    rw [hfun]
    convert hmul using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : j ≠ a := fun h ↦ ha (h ▸ hj)
    rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (by simp [ha])]

/-- Exact derivative formula for `capelliPoly roots` at `s₀`. -/
theorem hasDerivAt_capelliPoly {d : ℕ} (roots : Fin d → ℂ) (s₀ : ℂ) :
    HasDerivAt (capelliPoly roots)
      (∑ j : Fin d, ∏ k ∈ Finset.univ.erase j, (s₀ - roots k)) s₀ :=
  hasDerivAt_finset_prod_sub Finset.univ roots s₀

/-- Whenever `s₀` avoids all roots, the derivative divided by the value of `capelliPoly` equals
`capelliLogDeriv`. -/
theorem capelliPoly_deriv_div_eq_logDeriv {d : ℕ} (roots : Fin d → ℂ) {s₀ : ℂ}
    (havoid : ∀ j : Fin d, s₀ ≠ roots j) :
    (∑ j : Fin d, ∏ k ∈ Finset.univ.erase j, (s₀ - roots k)) / capelliPoly roots s₀ =
      capelliLogDeriv roots s₀ := by
  unfold capelliLogDeriv
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm : capelliPoly roots s₀ =
      (s₀ - roots j) * ∏ k ∈ Finset.univ.erase j, (s₀ - roots k) := by
    unfold capelliPoly
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ s₀ - roots k) (Finset.mem_univ j)]
  have hjne : s₀ - roots j ≠ 0 := sub_ne_zero.mpr (havoid j)
  have hprod_ne : (∏ k ∈ Finset.univ.erase j, (s₀ - roots k)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro k _
    exact sub_ne_zero.mpr (havoid k)
  rw [hterm]
  field_simp [hjne, hprod_ne]

/-- Canonical Kudla-Rallis boundary root tuple `s₀ - 1, s₀ - 2, ..., s₀ - d`. -/
@[expose] def krBoundaryRoots (s₀ : ℂ) (d : ℕ) : Fin d → ℂ :=
  fun j ↦ s₀ - ((j.1 + 1 : ℕ) : ℂ)

/-- Evaluating the canonical Kudla-Rallis Capelli polynomial at `s₀` yields `d!`. -/
@[simp] theorem capelliPoly_krBoundaryRoots_eval (s₀ : ℂ) (d : ℕ) :
    capelliPoly (krBoundaryRoots s₀ d) s₀ = (Nat.factorial d : ℂ) := by
  induction d with
  | zero => simp [capelliPoly]
  | succ d ih =>
    unfold capelliPoly krBoundaryRoots at *
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, sub_sub_cancel] at *
    rw [ih, Nat.factorial_succ]
    push_cast
    ring

/-- The canonical Kudla-Rallis Capelli polynomial never vanishes at `s₀`. -/
theorem capelliPoly_krBoundaryRoots_ne_zero (s₀ : ℂ) (d : ℕ) :
    capelliPoly (krBoundaryRoots s₀ d) s₀ ≠ 0 := by
  rw [capelliPoly_krBoundaryRoots_eval]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)

/-- Complex harmonic sum `H_d = ∑_{j = 1}^d 1 / j`. -/
@[expose] noncomputable def harmonicSumC (d : ℕ) : ℂ :=
  ∑ j : Fin d, (((j.1 + 1 : ℕ) : ℂ))⁻¹

/-- The logarithmic derivative of the canonical Kudla-Rallis Capelli polynomial at `s₀` equals the
harmonic sum `H_d`. -/
@[simp] theorem capelliLogDeriv_krBoundaryRoots_eq_harmonic (s₀ : ℂ) (d : ℕ) :
    capelliLogDeriv (krBoundaryRoots s₀ d) s₀ = harmonicSumC d := by
  unfold capelliLogDeriv krBoundaryRoots harmonicSumC
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [sub_sub_cancel]

end LaurentCalculus

/-! ## Section 4: Second-Term Regularized Siegel-Weil Residue Identity -/

section SecondTermIdentity

universe u v w

/-- Pure data bundle for a second-term regularized Siegel-Weil configuration on a unitary Witt
tower `V_r = V₀ ⊕ ℍ^r` paired with quasi-split `U(n, n)`. Contains strictly mathematical data with
zero propositional fields; all analytic and Witt-tower hypotheses are stated as standalone
predicates. -/
structure SecondTermSiegelWeilBundle (G : Type u) (ΦSpace : Type v) (LowerSpace : Type w) where
  /-- Dimension `m₀` of the anisotropic Hermitian kernel `V₀`. -/
  anisoDim : ℕ
  /-- Witt index `r` of the upper Hermitian space `V = V₀ ⊕ ℍ^r`. -/
  upperWitt : ℕ
  /-- Siegel genus `n` of the quasi-split unitary group `U(n, n)`. -/
  siegelGenus : ℕ
  /-- Calibration constant `κ` relating the Siegel-Eisenstein residue to the lower theta integral.
  -/
  kappa : ℂ
  /-- Siegel-Eisenstein series `E(g, s; φ)` as a function of `s : ℂ`. -/
  eisenstein : G → ΦSpace → ℂ → ℂ
  /-- Regularizer-normalized theta integral `I_reg^z(g; φ)` on the upper space `V`. -/
  upperRegTheta : G → ΦSpace → ℂ
  /-- Regularized theta integral `I_reg^{V'}(g; ψ)` on the lower Witt-tower space `V'`. -/
  lowerTheta : G → LowerSpace → ℂ
  /-- Intertwining descent map `ΦSpace → LowerSpace` from `V` to the lower Witt-tower space `V'`.
  -/
  intertwiner : ΦSpace → LowerSpace
  /-- Regularizing operator `ω(z)` acting on `ΦSpace`. -/
  regularizerOp : ΦSpace → ΦSpace
  /-- Eigenvalue function `c_z(s)` of the regularizer `z` on the degenerate principal series. -/
  regularizerEigen : ℂ → ℂ
  /-- Value `c_z'(s₀)` of the derivative of `c_z` at the critical point `s₀`. -/
  regularizerEigenDeriv : ℂ

/-- Public interface alias for `SecondTermSiegelWeilBundle`. -/
abbrev SecondTermSiegelWeilDatum (G : Type u) (ΦSpace : Type v) (LowerSpace : Type w) :=
  SecondTermSiegelWeilBundle G ΦSpace LowerSpace

namespace SecondTermSiegelWeilBundle

variable {G : Type u} {ΦSpace : Type v} {LowerSpace : Type w}
  (D : SecondTermSiegelWeilBundle G ΦSpace LowerSpace)

/-- Dimension `m = m₀ + 2r` of the upper Hermitian space `V`. -/
@[expose] def upperDim : ℕ := wittSpaceDim D.anisoDim D.upperWitt

/-- Witt index `r' = n - m₀ - r` of the complementary lower Witt-tower space `V'`. -/
@[expose] def lowerWitt : ℕ := lowerWittIndex D.anisoDim D.upperWitt D.siegelGenus

/-- Explicit formula `D.lowerWitt = lowerWittIndex D.anisoDim D.upperWitt D.siegelGenus`. -/
theorem lowerWitt_eq :
    D.lowerWitt = lowerWittIndex D.anisoDim D.upperWitt D.siegelGenus := rfl

/-- Dimension `m' = m₀ + 2r'` of the complementary lower Witt-tower space `V'`. -/
@[expose] def lowerDim : ℕ := wittSpaceDim D.anisoDim D.lowerWitt

/-- Critical evaluation point `s₀ = (m - n) / 2` in `ℂ`. -/
@[expose] noncomputable def criticalPoint : ℂ := siegelCriticalPointC D.upperDim D.siegelGenus

/-- Critical evaluation point `s₀' = (m' - n) / 2` of the lower Witt-tower space `V'`. -/
@[expose] noncomputable def lowerCriticalPoint : ℂ := siegelCriticalPointC D.lowerDim D.siegelGenus

/-- Number `r - r'` of hyperbolic planes stripped in descending from `V` to `V'`. -/
@[expose] def wittDescentStep : ℕ := D.upperWitt - D.lowerWitt

/-- Regularized Siegel-Eisenstein series `E(g, s; ω(z) φ)`. -/
@[expose] def regularizedEisenstein (g : G) (φ : ΦSpace) (s : ℂ) : ℂ :=
  D.eisenstein g (D.regularizerOp φ) s

/-- Logarithmic-derivative-corrected second-term constant term extracted from a regularized
constant term `ctReg` and residue `resVal`. -/
@[expose] noncomputable def correctedSecondTerm (ctReg resVal : ℂ) : ℂ :=
  ctReg / D.regularizerEigen D.criticalPoint -
    (D.regularizerEigenDeriv / D.regularizerEigen D.criticalPoint) * resVal

end SecondTermSiegelWeilBundle

variable {G : Type u} {ΦSpace : Type v} {LowerSpace : Type w}

/-- The Witt-tower parameters of `D` lie in the complementary second-term range with an existing
lower Witt-tower space `V'`. -/
@[expose] def InComplementaryWittTower (D : SecondTermSiegelWeilDatum G ΦSpace LowerSpace) :
    Prop :=
  HasLowerWittSpace D.anisoDim D.upperWitt D.siegelGenus

/-- Admissibility of the regularizer `z` in `D`: `c_z` is complex-differentiable at `s₀` with
nonvanishing value `c_z(s₀) ≠ 0`, and `ω(z)` acts on `E(g, s; φ)` by multiplication by `c_z(s)` on
a punctured neighborhood of `s₀`. -/
@[expose] def IsAdmissibleRegularizer (D : SecondTermSiegelWeilDatum G ΦSpace LowerSpace) : Prop :=
  HasDerivAt D.regularizerEigen D.regularizerEigenDeriv D.criticalPoint ∧
    D.regularizerEigen D.criticalPoint ≠ 0 ∧
    ∀ (g : G) (φ : ΦSpace),
      D.regularizedEisenstein g φ =ᶠ[𝓝[≠] D.criticalPoint]
        fun s ↦ D.regularizerEigen s * D.eisenstein g φ s

/-- Regularized tower-unfolding residue identity at `(g, φ)`: the regularized Eisenstein series
`E(g, s; ω(z) φ)` has residue `c_z(s₀) * κ * lowerTheta g (intertwiner φ)` at `s₀`. -/
@[expose] def HasRegularizedTowerResidue (D : SecondTermSiegelWeilDatum G ΦSpace LowerSpace)
    (g : G) (φ : ΦSpace) : Prop :=
  Tendsto (fun s ↦ (s - D.criticalPoint) * D.regularizedEisenstein g φ s)
    (𝓝[≠] D.criticalPoint)
    (𝓝 (D.regularizerEigen D.criticalPoint * (D.kappa * D.lowerTheta g (D.intertwiner φ))))

/-- Regularized two-term theta-Eisenstein Laurent matching at `(g, φ)`: `E(g, s; ω(z) φ)` has
residue `c_z(s₀) * κ * lowerTheta g (intertwiner φ)` and constant term
`c_z(s₀) * upperRegTheta g φ`, tying `upperRegTheta g φ` to the `z`-regularized upper-space theta
integral. -/
@[expose] def HasRegularizedSecondTermMatch (D : SecondTermSiegelWeilDatum G ΦSpace LowerSpace)
    (g : G) (φ : ΦSpace) : Prop :=
  HasSimplePoleAt (D.regularizedEisenstein g φ) D.criticalPoint
    (D.regularizerEigen D.criticalPoint * (D.kappa * D.lowerTheta g (D.intertwiner φ)))
    (D.regularizerEigen D.criticalPoint * D.upperRegTheta g φ)

/-- Two-term regularized Laurent matching implies the regularized tower residue limit. -/
theorem hasRegularizedTowerResidue_of_secondTermMatch
    (D : SecondTermSiegelWeilDatum G ΦSpace LowerSpace) (g : G) (φ : ΦSpace)
    (hmatch : HasRegularizedSecondTermMatch D g φ) :
    HasRegularizedTowerResidue D g φ :=
  hasSimplePoleAt_tendsto_residue hmatch

/-- Transport of a simple-pole Laurent expansion from `D.eisenstein g φ` to
`D.regularizedEisenstein g φ` under `IsAdmissibleRegularizer D`. -/
private theorem regularizedEisenstein_hasSimplePoleAt
    (D : SecondTermSiegelWeilDatum G ΦSpace LowerSpace)
    (g : G) (φ : ΦSpace) {resE ctE : ℂ}
    (hadm : IsAdmissibleRegularizer D)
    (hpole : HasSimplePoleAt (D.eisenstein g φ) D.criticalPoint resE ctE) :
    HasSimplePoleAt (D.regularizedEisenstein g φ) D.criticalPoint
      (D.regularizerEigen D.criticalPoint * resE)
      (D.regularizerEigen D.criticalPoint * ctE + D.regularizerEigenDeriv * resE) :=
  hasSimplePoleAt_congr_eventually (hadm.2.2 g φ).symm
    (hasSimplePoleAt_mul_hasDerivAt hadm.1 hpole)

/-- **Second-Term Regularized Siegel-Weil Residue Identity** (abstract meromorphic cancellation
mechanism following Kudla-Rallis 1994, Ichino 2004, and Gan-Qiu-Takeda 2014): under an admissible
regularizer `z` with `c_z(s₀) ≠ 0`, simple-pole meromorphy of `E(g, s; φ)` at `s₀`, and the
regularized tower residue limit for `E(g, s; ω(z) φ)`, the unregularized residue of `E(g, s; φ)`
at `s₀` equals `κ * I_reg^{V'}(g; ℐ(φ))`. -/
theorem secondTerm_siegelEisenstein_residue_eq_lowerTheta
    (D : SecondTermSiegelWeilDatum G ΦSpace LowerSpace)
    (g : G) (φ : ΦSpace) {resE ctE : ℂ}
    (hadm : IsAdmissibleRegularizer D)
    (hpole : HasSimplePoleAt (D.eisenstein g φ) D.criticalPoint resE ctE)
    (htower : HasRegularizedTowerResidue D g φ) :
    resE = D.kappa * D.lowerTheta g (D.intertwiner φ) ∧
      Tendsto (fun s ↦ (s - D.criticalPoint) * D.eisenstein g φ s)
        (𝓝[≠] D.criticalPoint)
        (𝓝 (D.kappa * D.lowerTheta g (D.intertwiner φ))) := by
  have hresLim :=
    hasSimplePoleAt_tendsto_residue (regularizedEisenstein_hasSimplePoleAt D g φ hadm hpole)
  have : (𝓝[≠] D.criticalPoint).NeBot := nhdsWithin_compl_neBot D.criticalPoint
  have hmulEq :
      D.regularizerEigen D.criticalPoint * resE =
        D.regularizerEigen D.criticalPoint * (D.kappa * D.lowerTheta g (D.intertwiner φ)) :=
    tendsto_nhds_unique hresLim htower
  have hresEq : resE = D.kappa * D.lowerTheta g (D.intertwiner φ) :=
    mul_left_cancel₀ hadm.2.1 hmulEq
  exact ⟨hresEq, hresEq ▸ hasSimplePoleAt_tendsto_residue hpole⟩

/-- **Second-Term Upper-Theta Laurent Shift Identity**: under an admissible regularizer and
`HasRegularizedSecondTermMatch`, the `z`-regularized upper theta integral `D.upperRegTheta g φ`
equals the Eisenstein constant term `ctE` shifted by `(c_z'(s₀) / c_z(s₀)) * κ * lowerTheta`, and
`ctE` is recovered exactly by `D.correctedSecondTerm`. -/
theorem secondTerm_regularized_laurent_decomposition
    (D : SecondTermSiegelWeilDatum G ΦSpace LowerSpace)
    (g : G) (φ : ΦSpace) {resE ctE : ℂ}
    (hadm : IsAdmissibleRegularizer D)
    (hpole : HasSimplePoleAt (D.eisenstein g φ) D.criticalPoint resE ctE)
    (hmatch : HasRegularizedSecondTermMatch D g φ) :
    let lowerVal := D.kappa * D.lowerTheta g (D.intertwiner φ)
    resE = lowerVal ∧
      D.upperRegTheta g φ =
        ctE + (D.regularizerEigenDeriv / D.regularizerEigen D.criticalPoint) * lowerVal ∧
      ctE = D.correctedSecondTerm
        (D.regularizerEigen D.criticalPoint * D.upperRegTheta g φ) lowerVal := by
  have htower := hasRegularizedTowerResidue_of_secondTermMatch D g φ hmatch
  have hresEq := (secondTerm_siegelEisenstein_residue_eq_lowerTheta D g φ hadm hpole htower).1
  have hne : D.regularizerEigen D.criticalPoint ≠ 0 := hadm.2.1
  have hmulPole := regularizedEisenstein_hasSimplePoleAt D g φ hadm hpole
  have hctEq :
      D.regularizerEigen D.criticalPoint * D.upperRegTheta g φ =
        D.regularizerEigen D.criticalPoint * ctE +
          D.regularizerEigenDeriv * (D.kappa * D.lowerTheta g (D.intertwiner φ)) := by
    have h := (hasSimplePoleAt_unique hmatch hmulPole).2
    rwa [hresEq] at h
  have hupper :
      D.upperRegTheta g φ =
        ctE + (D.regularizerEigenDeriv / D.regularizerEigen D.criticalPoint) *
          (D.kappa * D.lowerTheta g (D.intertwiner φ)) := by
    apply mul_left_cancel₀ hne
    rw [hctEq]
    field_simp [hne]
  refine ⟨hresEq, hupper, ?_⟩
  unfold SecondTermSiegelWeilBundle.correctedSecondTerm
  rw [hctEq]
  field_simp [hne]
  ring

/-- **Two-Regularizer Shift Comparison Modulo Lower Theta**: for two admissible regularizers acting
on the same Siegel-Eisenstein series `E(g, s; φ)` at the same critical point and both satisfying
`HasRegularizedSecondTermMatch`, their lower-tower residue values necessarily coincide, their
regularized upper theta integrals differ by `(c₁'/c₁(s₀) - c₂'/c₂(s₀)) * lowerVal`, and both
logarithmic-derivative-corrected second terms equal `ctE`. -/
theorem secondTerm_regularizer_shift_comparison
    (D₁ D₂ : SecondTermSiegelWeilDatum G ΦSpace LowerSpace)
    (g : G) (φ : ΦSpace) {resE ctE : ℂ}
    (hs₀ : D₁.criticalPoint = D₂.criticalPoint)
    (hE : D₁.eisenstein g φ = D₂.eisenstein g φ)
    (hadm₁ : IsAdmissibleRegularizer D₁) (hadm₂ : IsAdmissibleRegularizer D₂)
    (hpole₁ : HasSimplePoleAt (D₁.eisenstein g φ) D₁.criticalPoint resE ctE)
    (hmatch₁ : HasRegularizedSecondTermMatch D₁ g φ)
    (hmatch₂ : HasRegularizedSecondTermMatch D₂ g φ) :
    let lowerVal := D₁.kappa * D₁.lowerTheta g (D₁.intertwiner φ)
    D₁.kappa * D₁.lowerTheta g (D₁.intertwiner φ) =
        D₂.kappa * D₂.lowerTheta g (D₂.intertwiner φ) ∧
      D₁.upperRegTheta g φ - D₂.upperRegTheta g φ =
        (D₁.regularizerEigenDeriv / D₁.regularizerEigen D₁.criticalPoint -
          D₂.regularizerEigenDeriv / D₂.regularizerEigen D₂.criticalPoint) * lowerVal ∧
      D₁.correctedSecondTerm
        (D₁.regularizerEigen D₁.criticalPoint * D₁.upperRegTheta g φ) lowerVal = ctE ∧
      D₂.correctedSecondTerm
        (D₂.regularizerEigen D₂.criticalPoint * D₂.upperRegTheta g φ) lowerVal = ctE := by
  have hpole₂ : HasSimplePoleAt (D₂.eisenstein g φ) D₂.criticalPoint resE ctE := by
    rw [← hs₀, ← hE]
    exact hpole₁
  have hdec₁ := secondTerm_regularized_laurent_decomposition D₁ g φ hadm₁ hpole₁ hmatch₁
  have hdec₂ := secondTerm_regularized_laurent_decomposition D₂ g φ hadm₂ hpole₂ hmatch₂
  have hlow : D₁.kappa * D₁.lowerTheta g (D₁.intertwiner φ) =
      D₂.kappa * D₂.lowerTheta g (D₂.intertwiner φ) :=
    hdec₁.1.symm.trans hdec₂.1
  dsimp only
  refine ⟨hlow, ?_, hdec₁.2.2.symm, ?_⟩
  · rw [hdec₁.2.1, hdec₂.2.1, ← hlow]
    ring
  · rw [hlow]
    exact hdec₂.2.2.symm

/-- **Holomorphy Dichotomy on the Lower-Tower Vanishing Locus**: when the lower Witt-tower theta
integral vanishes (`lowerTheta g (intertwiner φ) = 0`), any simple-pole Laurent pair
`(resReg, ctReg)` for `D.regularizedEisenstein g φ` has derived zero residue `resReg = 0` alongside
`resE = 0`; both `D.eisenstein g φ` and `D.regularizedEisenstein g φ` have removable singularities
at `s₀`, and `ctReg / c_z(s₀) = ctE` with zero regularizer shift. -/
theorem secondTerm_holomorphic_of_lowerTheta_zero
    (D : SecondTermSiegelWeilDatum G ΦSpace LowerSpace)
    (g : G) (φ : ΦSpace) {resE ctE resReg ctReg : ℂ}
    (hadm : IsAdmissibleRegularizer D)
    (hpole : HasSimplePoleAt (D.eisenstein g φ) D.criticalPoint resE ctE)
    (htower : HasRegularizedTowerResidue D g φ)
    (hzero : D.lowerTheta g (D.intertwiner φ) = 0)
    (hregPole : HasSimplePoleAt (D.regularizedEisenstein g φ) D.criticalPoint resReg ctReg) :
    resE = 0 ∧
      resReg = 0 ∧
      Tendsto (D.eisenstein g φ) (𝓝[≠] D.criticalPoint) (𝓝 ctE) ∧
      Tendsto (D.regularizedEisenstein g φ) (𝓝[≠] D.criticalPoint) (𝓝 ctReg) ∧
      ctReg / D.regularizerEigen D.criticalPoint = ctE := by
  have hres := (secondTerm_siegelEisenstein_residue_eq_lowerTheta D g φ hadm hpole htower).1
  have hres0 : resE = 0 := by rw [hres, hzero, mul_zero]
  have hmulPole :
      HasSimplePoleAt (D.regularizedEisenstein g φ) D.criticalPoint
        0 (D.regularizerEigen D.criticalPoint * ctE) := by
    simpa [hres0] using regularizedEisenstein_hasSimplePoleAt D g φ hadm hpole
  have huniq := hasSimplePoleAt_unique hregPole hmulPole
  have hresReg0 : resReg = 0 := huniq.1
  have hctEq : ctReg = D.regularizerEigen D.criticalPoint * ctE := huniq.2
  refine ⟨hres0, hresReg0,
    hasSimplePoleAt_zero_res_iff_tendsto.mp (hres0 ▸ hpole),
    hasSimplePoleAt_zero_res_iff_tendsto.mp (hresReg0 ▸ hregPole), ?_⟩
  rw [hctEq, mul_div_cancel_left₀ ctE hadm.2.1]

/-- Under an admissible regularizer and `HasRegularizedSecondTermMatch`, vanishing of
`lowerTheta g (intertwiner φ)` forces exact equality `D.upperRegTheta g φ = ctE` between the
regularized upper theta integral and the holomorphic value of `D.eisenstein g φ` at `s₀`. -/
theorem secondTerm_upperRegTheta_eq_ctE_of_lowerTheta_zero
    (D : SecondTermSiegelWeilDatum G ΦSpace LowerSpace)
    (g : G) (φ : ΦSpace) {resE ctE : ℂ}
    (hadm : IsAdmissibleRegularizer D)
    (hpole : HasSimplePoleAt (D.eisenstein g φ) D.criticalPoint resE ctE)
    (hmatch : HasRegularizedSecondTermMatch D g φ)
    (hzero : D.lowerTheta g (D.intertwiner φ) = 0) :
    resE = 0 ∧
      Tendsto (D.eisenstein g φ) (𝓝[≠] D.criticalPoint) (𝓝 ctE) ∧
      D.upperRegTheta g φ = ctE := by
  have hdec := secondTerm_regularized_laurent_decomposition D g φ hadm hpole hmatch
  have hres0 : resE = 0 := by simpa [hzero] using hdec.1
  have hup : D.upperRegTheta g φ = ctE := by simpa [hzero] using hdec.2.1
  exact ⟨hres0, hasSimplePoleAt_zero_res_iff_tendsto.mp (hres0 ▸ hpole), hup⟩

/-- **Harmonic-Number Capelli Shift Law**: in the complementary Witt-tower regime, when the
regularizer eigenvalue is the canonical Kudla-Rallis boundary polynomial
`capelliPoly (krBoundaryRoots s₀ d)` of degree `d = D.wittDescentStep = m - n`, any simple-pole
Laurent expansion `(resReg, ctReg)` of `D.regularizedEisenstein g φ` at `s₀` satisfies
`resReg = d! * κ * lowerTheta`, `ctReg / c_z(s₀) = ctE + H_d * κ * lowerTheta`, and
`D.correctedSecondTerm ctReg lowerVal = ctE`. -/
theorem secondTerm_capelli_harmonic_shift
    (D : SecondTermSiegelWeilDatum G ΦSpace LowerSpace)
    (g : G) (φ : ΦSpace) {resE ctE resReg ctReg : ℂ}
    (hreg : InComplementaryWittTower D)
    (hpoly : D.regularizerEigen = capelliPoly (krBoundaryRoots D.criticalPoint D.wittDescentStep))
    (hpolyDeriv : D.regularizerEigenDeriv =
      ∑ j : Fin D.wittDescentStep,
        ∏ k ∈ Finset.univ.erase j,
          (D.criticalPoint - krBoundaryRoots D.criticalPoint D.wittDescentStep k))
    (heigen : ∀ (g' : G) (φ' : ΦSpace),
      D.regularizedEisenstein g' φ' =ᶠ[𝓝[≠] D.criticalPoint]
        fun s ↦ D.regularizerEigen s * D.eisenstein g' φ' s)
    (hpole : HasSimplePoleAt (D.eisenstein g φ) D.criticalPoint resE ctE)
    (htower : HasRegularizedTowerResidue D g φ)
    (hregPole : HasSimplePoleAt (D.regularizedEisenstein g φ) D.criticalPoint resReg ctReg) :
    let lowerVal := D.kappa * D.lowerTheta g (D.intertwiner φ)
    D.wittDescentStep = D.upperDim - D.siegelGenus ∧
      resReg = (Nat.factorial D.wittDescentStep : ℂ) * lowerVal ∧
      ctReg / D.regularizerEigen D.criticalPoint =
        ctE + harmonicSumC D.wittDescentStep * lowerVal ∧
      D.correctedSecondTerm ctReg lowerVal = ctE := by
  have havoid : ∀ j : Fin D.wittDescentStep,
      D.criticalPoint ≠ krBoundaryRoots D.criticalPoint D.wittDescentStep j := by
    intro j heq
    unfold krBoundaryRoots at heq
    have h0 : ((j.1 + 1 : ℕ) : ℂ) = 0 := sub_eq_self.mp heq.symm
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j.1) h0
  have heval : D.regularizerEigen D.criticalPoint = (Nat.factorial D.wittDescentStep : ℂ) := by
    rw [hpoly, capelliPoly_krBoundaryRoots_eval]
  have hne : D.regularizerEigen D.criticalPoint ≠ 0 := by
    rw [hpoly]
    exact capelliPoly_krBoundaryRoots_ne_zero D.criticalPoint D.wittDescentStep
  have hlog : D.regularizerEigenDeriv / D.regularizerEigen D.criticalPoint =
      harmonicSumC D.wittDescentStep := by
    rw [hpoly, hpolyDeriv, capelliPoly_deriv_div_eq_logDeriv _ havoid,
      capelliLogDeriv_krBoundaryRoots_eq_harmonic]
  have hderiv : HasDerivAt D.regularizerEigen D.regularizerEigenDeriv D.criticalPoint := by
    rw [hpoly, hpolyDeriv]
    exact hasDerivAt_capelliPoly (krBoundaryRoots D.criticalPoint D.wittDescentStep)
      D.criticalPoint
  have hadm : IsAdmissibleRegularizer D := ⟨hderiv, hne, heigen⟩
  have hresEq := (secondTerm_siegelEisenstein_residue_eq_lowerTheta D g φ hadm hpole htower).1
  have huniq :=
    hasSimplePoleAt_unique hregPole (regularizedEisenstein_hasSimplePoleAt D g φ hadm hpole)
  have hresReg : resReg = (Nat.factorial D.wittDescentStep : ℂ) *
      (D.kappa * D.lowerTheta g (D.intertwiner φ)) := by
    rw [huniq.1, heval, hresEq]
  have hctEq : ctReg = D.regularizerEigen D.criticalPoint * ctE +
      D.regularizerEigenDeriv * (D.kappa * D.lowerTheta g (D.intertwiner φ)) := by
    have h := huniq.2
    rwa [hresEq] at h
  have hstep : D.wittDescentStep = D.upperDim - D.siegelGenus :=
    (lowerWittIndex_lt_and_step hreg).2
  dsimp only
  refine ⟨hstep, hresReg, ?_, ?_⟩
  · rw [hctEq, add_div, mul_div_cancel_left₀ ctE hne, mul_div_right_comm, hlog]
  · unfold SecondTermSiegelWeilBundle.correctedSecondTerm
    rw [hctEq]
    field_simp [hne]
    ring

end SecondTermIdentity

/-! ## Section 5: Closed Ground Realizations and Drop-One Sharpness Counterexamples -/

section GroundAndSharpness

/-- Closed zero-binder ground realization of the boundary split pair `(m₀, r, n) = (0, 2, 2)`
(`m = 4 = 2n`, `s₀ = 1`, `κ = 2`, `m' = 0`): verifies the `4 × 4` Hermitian Witt-tower Gram matrix
has determinant `1`, the Kudla-Rallis Capelli polynomial of degree `d = 2` evaluates to `2` with
harmonic shift `3 / 2`, `IsAdmissibleRegularizer` and `HasRegularizedTowerResidue` hold, the
residue identity yields `2`, and the naive vs. corrected second terms are `8` and `5`. -/
theorem ground_rankTwoFour_secondTerm_residue_eval :
    let J₀ : Matrix (Fin 0) (Fin 0) ℤ := Matrix.of fun i _ ↦ Fin.elim0 i
    let E : ℂ → ℂ := fun s ↦ 2 / (s - 1) + 5 + (s - 1)
    let cPoly : ℂ → ℂ := capelliPoly (krBoundaryRoots (1 : ℂ) 2)
    let D : SecondTermSiegelWeilDatum Unit ℕ Unit := {
      anisoDim := 0, upperWitt := 2, siegelGenus := 2, kappa := 2
      eisenstein := fun _ k s ↦ cPoly s ^ k * E s, upperRegTheta := fun _ _ ↦ 8
      lowerTheta := fun _ _ ↦ 1, intertwiner := fun _ ↦ (), regularizerOp := fun k ↦ k + 1
      regularizerEigen := cPoly, regularizerEigenDeriv := 3
    }
    (wittTowerGram J₀ 2).IsHermitian ∧
      (wittTowerGram J₀ 2).det = 1 ∧
      D.upperDim = 4 ∧ D.lowerDim = 0 ∧ D.criticalPoint = 1 ∧
      cPoly 1 = 2 ∧ harmonicSumC 2 = 3 / 2 ∧
      InComplementaryWittTower D ∧
      IsAdmissibleRegularizer D ∧
      HasRegularizedSecondTermMatch D () 0 ∧
      D.correctedSecondTerm (D.regularizerEigen D.criticalPoint * D.upperRegTheta () 0) 2 = 5 ∧
      D.upperRegTheta () 0 = 5 + harmonicSumC 2 * 2 ∧
      (∀ resE ctE : ℂ,
        HasSimplePoleAt (D.eisenstein () 0) D.criticalPoint resE ctE →
        resE = 2 ∧ ctE = 5) := by
  intro J₀ E cPoly D
  have hJ₀ : J₀.IsHermitian := by ext i; exact Fin.elim0 i
  have hJ₀det : J₀.det = 1 := by simp [Matrix.det_isEmpty]
  have hcrit : D.criticalPoint = 1 := by
    change (((0 + 2 * 2 : ℕ) : ℂ) - (2 : ℂ)) / 2 = 1; norm_num
  have hcPolyEq : cPoly = fun s : ℂ ↦ s * (s + 1) := by
    ext s
    simp only [cPoly, capelliPoly, krBoundaryRoots, Fin.prod_univ_two, Fin.val_zero, Fin.val_one]
    ring
  have hcPoly1 : cPoly 1 = 2 := by rw [hcPolyEq]; norm_num
  have hH2 : harmonicSumC 2 = 3 / 2 := by
    simp only [harmonicSumC, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]; norm_num
  have hpole : HasSimplePoleAt E 1 2 5 := by
    have hlim : Tendsto (fun s : ℂ ↦ 5 + (s - 1)) (𝓝[≠] 1) (𝓝 (5 + (1 - 1))) :=
      tendsto_const_nhds.add
        ((continuousAt_id.sub continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds)
    rw [sub_self, add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _; simp only [E]; ring
  have hderiv : HasDerivAt cPoly 3 1 := by
    rw [hcPolyEq]
    have h1 : HasDerivAt (fun s : ℂ ↦ s) 1 1 := hasDerivAt_id 1
    have h2 : HasDerivAt (fun s : ℂ ↦ s + 1) 1 1 := (hasDerivAt_id 1).add_const 1
    convert h1.mul h2 using 1; norm_num
  have hreg : InComplementaryWittTower D := ⟨by simp [D, wittSpaceDim], by simp [D]⟩
  have hadm : IsAdmissibleRegularizer D := by
    refine ⟨by rw [hcrit]; exact hderiv, by rw [hcrit]; change cPoly 1 ≠ 0; rw [hcPoly1]; norm_num,
      fun _ k ↦ ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s _
    simp only [SecondTermSiegelWeilBundle.regularizedEisenstein, D, pow_succ']; ring
  have hE0pole : HasSimplePoleAt (D.eisenstein () 0) D.criticalPoint 2 5 := by
    rw [hcrit]; simpa [D] using hpole
  have hmatch : HasRegularizedSecondTermMatch D () 0 := by
    unfold HasRegularizedSecondTermMatch
    have hregPole := regularizedEisenstein_hasSimplePoleAt D () 0 hadm hE0pole
    have hval : D.regularizerEigen D.criticalPoint = 2 := by rw [hcrit]; exact hcPoly1
    have hct : D.regularizerEigen D.criticalPoint * 5 + D.regularizerEigenDeriv * 2 =
        D.regularizerEigen D.criticalPoint * D.upperRegTheta () 0 := by
      rw [hval]; simp only [D]; norm_num
    rw [hct] at hregPole
    simpa [D] using hregPole
  have hdec := secondTerm_regularized_laurent_decomposition D () 0 hadm hE0pole hmatch
  have hmain : ∀ resE ctE : ℂ,
      HasSimplePoleAt (D.eisenstein () 0) D.criticalPoint resE ctE → resE = 2 ∧ ctE = 5 := by
    intro resE ctE hP
    have hres := (secondTerm_regularized_laurent_decomposition D () 0 hadm hP hmatch).1
    have huniq := hasSimplePoleAt_unique hP hE0pole
    exact ⟨by simpa [D] using hres, huniq.2⟩
  refine ⟨isHermitian_wittTowerGram hJ₀ 2, ?_, rfl, rfl, hcrit, hcPoly1, hH2, hreg, hadm, hmatch,
    by simpa [D] using hdec.2.2.symm, by rw [hH2]; simp only [D]; norm_num, hmain⟩
  rw [det_wittTowerGram, hJ₀det]; norm_num

/-- Closed zero-binder ground realization of the non-boundary anisotropic-kernel pair
`(m₀, r, n) = (1, 2, 3)` (`m = 5`, `m' = 1`, `r' = 0`, `s₀ = 1`, `κ = 1`): verifies the `5 × 5`
Witt-tower Gram matrix, isometric descent `V₀ ↪ V₂`, `siegelCriticalPoint_complementary_eq_neg`,
`IsAdmissibleRegularizer`, `HasRegularizedTowerResidue`, and
`secondTerm_siegelEisenstein_residue_eq_lowerTheta`. -/
theorem ground_rankThreeFive_anisoKernel_eval :
    let J₀ : Matrix (Fin 1) (Fin 1) ℤ := !![1]
    let E : ℂ → ℂ := fun s ↦ 7 / (s - 1) + 11
    let cReg : ℂ → ℂ := fun s ↦ s + 2
    let D : SecondTermSiegelWeilDatum Unit ℕ Unit := {
      anisoDim := 1, upperWitt := 2, siegelGenus := 3, kappa := 1
      eisenstein := fun _ k s ↦ cReg s ^ k * E s, upperRegTheta := fun _ _ ↦ 40 / 3
      lowerTheta := fun _ _ ↦ 7, intertwiner := fun _ ↦ (), regularizerOp := fun k ↦ k + 1
      regularizerEigen := cReg, regularizerEigenDeriv := 1
    }
    (wittTowerGram J₀ 2).IsHermitian ∧
      (wittTowerGram J₀ 2).det = 1 ∧
      hermitianPairing (wittTowerGram J₀ 2)
        (wittTowerEmbed (m₀ := 1) (Nat.zero_le 2) (fun _ ↦ (3 : ℤ)))
        (wittTowerEmbed (m₀ := 1) (Nat.zero_le 2) (fun _ ↦ (3 : ℤ))) = 9 ∧
      InComplementaryWittTower D ∧
      IsAdmissibleRegularizer D ∧
      HasRegularizedSecondTermMatch D () 0 ∧
      D.lowerDim = 1 ∧
      siegelCriticalPoint D.lowerDim D.siegelGenus =
        -siegelCriticalPoint D.upperDim D.siegelGenus ∧
      (∀ resE ctE : ℂ,
        HasSimplePoleAt (D.eisenstein () 0) D.criticalPoint resE ctE →
        resE = D.kappa * D.lowerTheta () (D.intertwiner 0) ∧ resE = 7 ∧
        D.upperRegTheta () 0 = ctE + (1 / 3 : ℂ) * 7) := by
  intro J₀ E cReg D
  have hJ₀ : J₀.IsHermitian := by
    ext i j
    fin_cases i
    fin_cases j
    simp [J₀]
  have hJ₀det : J₀.det = 1 := by simp [J₀]
  have hreg : InComplementaryWittTower D := by
    refine ⟨?_, ?_⟩ <;> simp [D, wittSpaceDim]
  have hcrit : D.criticalPoint = 1 := by
    change (((1 + 2 * 2 : ℕ) : ℂ) - (3 : ℂ)) / 2 = 1
    norm_num
  have hpair :
      hermitianPairing (wittTowerGram J₀ 2)
        (wittTowerEmbed (m₀ := 1) (Nat.zero_le 2) (fun _ ↦ (3 : ℤ)))
        (wittTowerEmbed (m₀ := 1) (Nat.zero_le 2) (fun _ ↦ (3 : ℤ))) = 9 := by
    rw [hermitianPairing_wittTowerEmbed]
    simp [hermitianPairing, wittTowerGram, J₀, dotProduct, Matrix.mulVec]
  have hsym :
      siegelCriticalPoint D.lowerDim D.siegelGenus =
        -siegelCriticalPoint D.upperDim D.siegelGenus := by
    have hld : D.lowerDim = complementaryDim D.upperDim D.siegelGenus :=
      lowerWittSpace_dim_eq_complementaryDim hreg
    rw [hld]
    exact siegelCriticalPoint_complementary_eq_neg (hasLowerWittSpace_inSecondTermRange hreg)
  have hadm : IsAdmissibleRegularizer D := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hcrit]
      exact (hasDerivAt_id (1 : ℂ)).add_const (2 : ℂ)
    · rw [hcrit]
      change (1 : ℂ) + 2 ≠ 0
      norm_num
    · intro _ k
      filter_upwards [self_mem_nhdsWithin] with s _
      simp only [SecondTermSiegelWeilBundle.regularizedEisenstein, D, pow_succ']
      ring
  have hE0 : HasSimplePoleAt (D.eisenstein () 0) D.criticalPoint 7 11 := by
    rw [hcrit]
    have hlim : Tendsto (fun _ : ℂ ↦ (11 : ℂ)) (𝓝[≠] 1) (𝓝 11) := tendsto_const_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    simp only [D, E, pow_zero, one_mul]
    ring
  have hmatch : HasRegularizedSecondTermMatch D () 0 := by
    unfold HasRegularizedSecondTermMatch
    have hregPole := regularizedEisenstein_hasSimplePoleAt D () 0 hadm hE0
    have hval : D.regularizerEigen D.criticalPoint = 3 := by
      rw [hcrit]; change (1 : ℂ) + 2 = 3; norm_num
    have hct : D.regularizerEigen D.criticalPoint * 11 + D.regularizerEigenDeriv * 7 =
        D.regularizerEigen D.criticalPoint * D.upperRegTheta () 0 := by
      rw [hval]; simp only [D]; norm_num
    rw [hct] at hregPole
    simpa [D] using hregPole
  have hmain :
      ∀ resE ctE : ℂ,
        HasSimplePoleAt (D.eisenstein () 0) D.criticalPoint resE ctE →
        resE = D.kappa * D.lowerTheta () (D.intertwiner 0) ∧ resE = 7 ∧
        D.upperRegTheta () 0 = ctE + (1 / 3 : ℂ) * 7 := by
    intro resE ctE hpole
    have hdec := secondTerm_regularized_laurent_decomposition D () 0 hadm hpole hmatch
    have hval : D.regularizerEigen D.criticalPoint = 3 := by
      rw [hcrit]; change (1 : ℂ) + 2 = 3; norm_num
    refine ⟨hdec.1, by simpa [D] using hdec.1, ?_⟩
    have hu := hdec.2.1; rw [hval] at hu; simpa [D] using hu
  refine ⟨isHermitian_wittTowerGram hJ₀ 2, ?_, hpair, hreg, hadm, hmatch, rfl, hsym, hmain⟩
  rw [det_wittTowerGram, hJ₀det]; norm_num

/-- **Drop-one sharpness (vanishing regularizer `c_z(s₀) = 0`)**: dropping the nonvanishing
hypothesis `D.regularizerEigen D.criticalPoint ≠ 0` breaks
`secondTerm_siegelEisenstein_residue_eq_lowerTheta`: with `c_z(s) = s - 1` and
`E(s) = 1 / (s - 1)`, the regularized tower residue identity holds with `lowerTheta = 0`, yet the
true residue is `1 ≠ 0`. -/
theorem sharpness_vanishing_regularizer_breaks_residue :
    ∃ (D : SecondTermSiegelWeilDatum Unit ℕ Unit) (resE ctE : ℂ),
      InComplementaryWittTower D ∧
      HasDerivAt D.regularizerEigen D.regularizerEigenDeriv D.criticalPoint ∧
      D.regularizerEigen D.criticalPoint = 0 ∧
      (∀ (g : Unit) (φ : ℕ),
        D.regularizedEisenstein g φ =ᶠ[𝓝[≠] D.criticalPoint]
          fun s ↦ D.regularizerEigen s * D.eisenstein g φ s) ∧
      HasSimplePoleAt (D.eisenstein () 0) D.criticalPoint resE ctE ∧
      HasRegularizedTowerResidue D () 0 ∧
      resE ≠ D.kappa * D.lowerTheta () (D.intertwiner 0) := by
  let E : ℂ → ℂ := fun s ↦ 1 / (s - 1)
  let cVan : ℂ → ℂ := fun s ↦ s - 1
  let D : SecondTermSiegelWeilDatum Unit ℕ Unit := {
    anisoDim := 0, upperWitt := 2, siegelGenus := 2, kappa := 2
    eisenstein := fun _ k s ↦ cVan s ^ k * E s, upperRegTheta := fun _ _ ↦ 0
    lowerTheta := fun _ _ ↦ 0, intertwiner := fun _ ↦ (), regularizerOp := fun k ↦ k + 1
    regularizerEigen := cVan, regularizerEigenDeriv := 1
  }
  have hcrit : D.criticalPoint = 1 := by
    change (((0 + 2 * 2 : ℕ) : ℂ) - (2 : ℂ)) / 2 = 1; norm_num
  have hreg : InComplementaryWittTower D := ⟨by simp [D, wittSpaceDim], by simp [D]⟩
  have hderiv : HasDerivAt D.regularizerEigen D.regularizerEigenDeriv D.criticalPoint := by
    rw [hcrit]; exact (hasDerivAt_id (1 : ℂ)).sub_const (1 : ℂ)
  have hc0 : D.regularizerEigen D.criticalPoint = 0 := by rw [hcrit]; simp [D, cVan]
  have hpole : HasSimplePoleAt (D.eisenstein () 0) D.criticalPoint 1 0 := by
    rw [hcrit]
    refine (tendsto_const_nhds (x := (0 : ℂ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _; simp [D, E]
  have heigen : ∀ (g : Unit) (φ : ℕ),
      D.regularizedEisenstein g φ =ᶠ[𝓝[≠] D.criticalPoint]
        fun s ↦ D.regularizerEigen s * D.eisenstein g φ s := fun _ _ ↦ by
    filter_upwards [self_mem_nhdsWithin] with s _
    simp only [SecondTermSiegelWeilBundle.regularizedEisenstein, D, pow_succ']; ring
  have htower : HasRegularizedTowerResidue D () 0 := by
    unfold HasRegularizedTowerResidue
    rw [hcrit]
    simp only [SecondTermSiegelWeilBundle.regularizedEisenstein, D, cVan, E,
      sub_self, zero_mul]
    have hlim : Tendsto (fun s : ℂ ↦ s - 1) (𝓝[≠] 1) (𝓝 (1 - 1)) :=
      (continuousAt_id.sub continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
    rw [sub_self] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    field_simp [hne]
    ring
  refine ⟨D, 1, 0, hreg, hderiv, hc0, heigen, hpole, htower, ?_⟩
  simp [D]

/-- **Drop-one sharpness (double pole)**: the function `f(s) = (s - 1)⁻²` has no simple-pole
Laurent expansion at `s₀ = 1`, showing that simple-pole regularity cannot be dropped. -/
theorem sharpness_doublePole_fails_simplePole :
    ¬ ∃ r c : ℂ, HasSimplePoleAt (fun s : ℂ ↦ ((s - 1) ^ 2)⁻¹) 1 r c := by
  rintro ⟨r, c, h⟩
  have hlim : Tendsto (fun s : ℂ ↦ (s - 1) * ((s - 1) ^ 2)⁻¹) (𝓝[≠] 1) (𝓝 r) :=
    hasSimplePoleAt_tendsto_residue h
  have hmul : Tendsto (fun s : ℂ ↦ (s - 1) * ((s - 1) * ((s - 1) ^ 2)⁻¹))
      (𝓝[≠] 1) (𝓝 ((1 - 1) * r)) :=
    ((continuousAt_id.sub continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds).mul hlim
  rw [sub_self, zero_mul] at hmul
  have hone : Tendsto (fun _ : ℂ ↦ (1 : ℂ)) (𝓝[≠] 1) (𝓝 1) := tendsto_const_nhds
  have heq : Tendsto (fun _ : ℂ ↦ (1 : ℂ)) (𝓝[≠] 1) (𝓝 0) := by
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    field_simp [hne]
  have : (𝓝[≠] (1 : ℂ)).NeBot := nhdsWithin_compl_neBot 1
  exact one_ne_zero (tendsto_nhds_unique hone heq)

/-- **Drop-one sharpness (logarithmic-derivative shift in the second term)**: on
`E(s) = 2 / (s - 1) + 5` at `s₀ = 1`, the two admissible regularizers `c₁(s) = 1` and `c₂(s) = s`
produce distinct naive constant terms `5 ≠ 7`, proving the logarithmic-derivative correction is
necessary for regularizer independence of the second term. -/
theorem sharpness_naive_secondTerm_depends_on_regularizer :
    let E : ℂ → ℂ := fun s ↦ 2 / (s - 1) + 5
    HasSimplePoleAt (fun s ↦ (1 : ℂ) * E s) 1 2 5 ∧
      HasSimplePoleAt (fun s ↦ s * E s) 1 2 7 ∧
      (5 : ℂ) / 1 ≠ (7 : ℂ) / 1 ∧
      (5 : ℂ) / 1 - ((0 : ℂ) / 1) * 2 = (7 : ℂ) / 1 - ((1 : ℂ) / 1) * 2 := by
  intro E
  have hE : HasSimplePoleAt E 1 2 5 := by
    have hlim : Tendsto (fun _ : ℂ ↦ (5 : ℂ)) (𝓝[≠] 1) (𝓝 5) := tendsto_const_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    simp only [E]
    ring
  have h1 : HasSimplePoleAt (fun s ↦ (1 : ℂ) * E s) 1 2 5 := by
    simpa using hasSimplePoleAt_mul_hasDerivAt (hasDerivAt_const (1 : ℂ) (1 : ℂ)) hE
  have h2 : HasSimplePoleAt (fun s ↦ s * E s) 1 2 7 := by
    have hm := hasSimplePoleAt_mul_hasDerivAt (hasDerivAt_id (1 : ℂ)) hE
    norm_num at hm
    exact hm
  refine ⟨h1, h2, by norm_num, by norm_num⟩

/-- **Drop-one sharpness (anisotropic kernel exceeds complementary dimension)**: for
`(m₀, r, n) = (3, 1, 3)`, the dimension `m = 5` lies in `InSecondTermRange 5 3` (`3 < 5 ≤ 6`),
yet `m₀ = 3 > 1 = 2n - m`, so `HasLowerWittSpace 3 1 3` fails and no lower Witt-tower space of
dimension `complementaryDim 5 3` exists in the Witt tower of `V₀`. -/
theorem sharpness_anisoDim_exceeds_complementary_no_lowerWitt :
    InSecondTermRange (wittSpaceDim 3 1) 3 ∧
      ¬ HasLowerWittSpace 3 1 3 ∧
      ¬ ∃ r' : ℕ, wittSpaceDim 3 r' = complementaryDim (wittSpaceDim 3 1) 3 := by
  refine ⟨⟨by simp [wittSpaceDim], by simp [wittSpaceDim]⟩, ?_, ?_⟩
  · intro h
    have := h.2
    omega
  · exact no_lowerWittSpace_of_anisoDim_gt (by simp [wittSpaceDim, complementaryDim])

/-- **Drop-one sharpness (drop `InComplementaryWittTower` in `secondTerm_capelli_harmonic_shift`)**:
dropping `InComplementaryWittTower D` while keeping the canonical Kudla-Rallis Capelli polynomial,
its derivative, eventual multiplication, simple-pole expansions, and regularized tower residue
limit breaks `D.wittDescentStep = D.upperDim - D.siegelGenus`. -/
theorem sharpness_drop_complementaryWittTower_breaks_capelli_step :
    ∃ (D : SecondTermSiegelWeilDatum Unit ℕ Unit) (resE ctE resReg ctReg : ℂ),
      ¬ InComplementaryWittTower D ∧
      D.regularizerEigen = capelliPoly (krBoundaryRoots D.criticalPoint D.wittDescentStep) ∧
      D.regularizerEigenDeriv =
        ∑ j : Fin D.wittDescentStep,
          ∏ k ∈ Finset.univ.erase j,
            (D.criticalPoint - krBoundaryRoots D.criticalPoint D.wittDescentStep k) ∧
      (∀ (g' : Unit) (φ' : ℕ),
        D.regularizedEisenstein g' φ' =ᶠ[𝓝[≠] D.criticalPoint]
          fun s ↦ D.regularizerEigen s * D.eisenstein g' φ' s) ∧
      HasSimplePoleAt (D.eisenstein () 0) D.criticalPoint resE ctE ∧
      HasRegularizedTowerResidue D () 0 ∧
      HasSimplePoleAt (D.regularizedEisenstein () 0) D.criticalPoint resReg ctReg ∧
      D.wittDescentStep ≠ D.upperDim - D.siegelGenus := by
  let cPoly : ℂ → ℂ := capelliPoly (krBoundaryRoots (1 : ℂ) 1)
  let E : ℂ → ℂ := fun s ↦ 1 / (s - 1)
  let D : SecondTermSiegelWeilDatum Unit ℕ Unit := {
    anisoDim := 3, upperWitt := 1, siegelGenus := 3, kappa := 1
    eisenstein := fun _ k s ↦ cPoly s ^ k * E s, upperRegTheta := fun _ _ ↦ 1
    lowerTheta := fun _ _ ↦ 1, intertwiner := fun _ ↦ (), regularizerOp := fun k ↦ k + 1
    regularizerEigen := cPoly, regularizerEigenDeriv := 1
  }
  have hcrit : D.criticalPoint = 1 := by change (((3 + 2 * 1 : ℕ) : ℂ) - (3 : ℂ)) / 2 = 1; norm_num
  have hstep : D.wittDescentStep = 1 := rfl
  have hcEq : cPoly = fun s : ℂ ↦ s := by
    ext s; simp [cPoly, capelliPoly, krBoundaryRoots]
  have hE : HasSimplePoleAt (D.eisenstein () 0) D.criticalPoint 1 0 := by
    rw [hcrit]
    refine (tendsto_const_nhds (x := (0 : ℂ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _; simp [D, E]
  have heigen : ∀ (g' : Unit) (φ' : ℕ),
      D.regularizedEisenstein g' φ' =ᶠ[𝓝[≠] D.criticalPoint]
        fun s ↦ D.regularizerEigen s * D.eisenstein g' φ' s := fun _ _ ↦ by
    filter_upwards [self_mem_nhdsWithin] with s _
    simp only [SecondTermSiegelWeilBundle.regularizedEisenstein, D, pow_succ']; ring
  have hregPole : HasSimplePoleAt (D.regularizedEisenstein () 0) D.criticalPoint 1 1 := by
    have hderiv : HasDerivAt D.regularizerEigen 1 D.criticalPoint := by
      rw [hcrit]; change HasDerivAt cPoly 1 1; rw [hcEq]; exact hasDerivAt_id 1
    have hm := hasSimplePoleAt_congr_eventually (heigen () 0).symm
      (hasSimplePoleAt_mul_hasDerivAt hderiv hE)
    have hc1 : D.regularizerEigen D.criticalPoint = 1 := by
      rw [hcrit]; change cPoly 1 = 1; rw [hcEq]
    simpa [hc1] using hm
  have htower : HasRegularizedTowerResidue D () 0 := by
    have hc1 : D.regularizerEigen D.criticalPoint = 1 := by
      rw [hcrit]; change cPoly 1 = 1; rw [hcEq]
    unfold HasRegularizedTowerResidue; rw [hc1]
    simpa [D] using hasSimplePoleAt_tendsto_residue hregPole
  refine ⟨D, 1, 0, 1, 1, ?_, by rw [hcrit, hstep], ?_, heigen, hE, htower, hregPole, by decide⟩
  · intro h; have := h.2; simp [D] at this
  · rw [hcrit, hstep]; simp [D]

end GroundAndSharpness

end PaperLib.UnitaryWeil

end
