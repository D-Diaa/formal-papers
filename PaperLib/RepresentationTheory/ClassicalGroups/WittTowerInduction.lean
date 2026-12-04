module

public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finsupp.SMulWithZero
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rallis's Unitary Witt-Tower Persistence and First-Occurrence Index

This module develops the algebraic geometry of skew-Hermitian Witt towers over rings with
involution, the Kudla-Rallis mixed Schroedinger zero-evaluation surjection across Witt steps, and
Rallis's Witt-tower persistence and finite first-occurrence theory (Rallis 1984, Theorem II.1.1):

1. **Skew-Hermitian Witt towers, determinant invariance, and isotropic polarizations**:
   - Concrete skew-Hermitian sesquilinear pairings `skewHermitianPairing`, hyperbolic plane Gram
     matrix `hyperbolicSkewGram`, pure hyperbolic towers `hyperbolicSumGram`, and anisotropic-kernel
     Witt-tower Gram matrices `wittTowerGram J₀ r` on `Fin (d₀ + 2 * r)`.
   - Conjugate-transpose anti-symmetry, normalized discriminant preservation
     `(wittTowerGram J₀ r).det = J₀.det`, nondegeneracy equivalence, isometric single-step and
     multi-step Witt embeddings `wittStepEmbed` and `wittTowerEmbed`, separation between relative
     split rank `r` and ambient dimension `d₀ + 2 * r`, and rank-`k` totally isotropic
     polarizations `isotropicPolarizationEmbed` orthogonal to the embedded lower Witt space.
   - Ground anisotropic skew-Hermitian towers over `GaussianInt` at source ranks `m = 2`
     (`unitaryTowerRankTwo`) and `m = 3` (`unitaryTowerRankThree`).
2. **Kudla-Rallis mixed-model zero-evaluation surjection and Rallis persistence**:
   - Single-fiber zero evaluation `zeroFiberEval` and finitely supported multi-step Schroedinger
     mixed representations `mixedWeilRep` on `SchrodingerMixedStep V M₀ r = (Fin r → V) →₀ M₀`.
   - Equivariant surjective tower projections `mixedStepZeroEval` and `mixedTowerProj` with explicit
     right-inverse zero-extension sections `mixedStepZeroSection` and `mixedTowerSection`.
   - Rallis's Witt-tower persistence theorem `rallis_wittTower_persistence`, first-occurrence Witt
     index `firstOccurrenceIndex` and target dimension `firstOccurrenceDim`, exact threshold
     equivalences, parity preservation, stable-range determinant occurrence, rank-`1` first
     occurrence (`r₀ = 1` with vanishing at `r = 0`), and sharpness of surjectivity.

## Main declarations

* `IsSkewHermitian`,
  `skewHermitianPairing`,
  `hyperbolicSkewGram`,
  `wittTowerGram`,
  `wittTowerEmbed`,
  `isotropicPolarizationEmbed`,
  `SkewWittTower`.
* `SchrodingerMixedStep`,
  `mixedWeilRep`,
  `mixedStepZeroEval`,
  `mixedTowerProj`.
* `HasNonzeroThetaLift`,
  `rallis_wittTower_persistence`,
  `firstOccurrenceIndex`,
  `firstOccurrenceDim`.
* `unitaryTowerRankTwo`,
  `unitaryTowerRankThree`,
  `firstOccIndex_stdUnitaryRep_eq_one`,
  `persistence_fails_no_surjectivity`.
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace RepresentationTheory.ClassicalGroups.WittTowerInduction

/-! ### Skew-Hermitian Gram matrices and sesquilinear pairings -/

/-- A square matrix `J` over a ring with involution is skew-Hermitian when `Jᴴ = -J`. -/
def IsSkewHermitian {E n : Type*} [Neg E] [Star E] (J : Matrix n n E) : Prop :=
  J.conjTranspose = -J

/-- Unfolding characterization of `IsSkewHermitian`. -/
@[scoped simp] theorem isSkewHermitian_iff {E n : Type*} [Neg E] [Star E] (J : Matrix n n E) :
    IsSkewHermitian J ↔ J.conjTranspose = -J := Iff.rfl

/-- The zero matrix is skew-Hermitian. -/
theorem isSkewHermitian_zero (E n : Type*) [AddGroup E] [StarAddMonoid E] :
    IsSkewHermitian (0 : Matrix n n E) := by
  rw [isSkewHermitian_iff, conjTranspose_zero, neg_zero]

/-- Negation preserves skew-Hermitian matrices. -/
theorem IsSkewHermitian.neg {E n : Type*} [AddGroup E] [StarAddMonoid E]
    {J : Matrix n n E} (hJ : IsSkewHermitian J) : IsSkewHermitian (-J) := by
  rw [isSkewHermitian_iff, conjTranspose_neg, hJ, neg_neg]

/-- Addition preserves skew-Hermitian matrices. -/
theorem IsSkewHermitian.add {E n : Type*} [AddCommGroup E] [StarAddMonoid E]
    {J₁ J₂ : Matrix n n E} (h₁ : IsSkewHermitian J₁) (h₂ : IsSkewHermitian J₂) :
    IsSkewHermitian (J₁ + J₂) := by
  rw [isSkewHermitian_iff, conjTranspose_add, h₁, h₂, neg_add]

/-- Congruence `Aᴴ * J * A` preserves skew-Hermitian symmetry. -/
theorem IsSkewHermitian.conjTrans_mul_self {E m n : Type*} [Fintype n]
    [NonUnitalRing E] [StarRing E] {J : Matrix n n E} (hJ : IsSkewHermitian J)
    (A : Matrix n m E) : IsSkewHermitian (A.conjTranspose * J * A) := by
  rw [isSkewHermitian_iff, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    conjTranspose_conjTranspose, hJ]
  simp [Matrix.mul_assoc]

/-- Reindexing along an equivalence preserves skew-Hermitian symmetry. -/
theorem IsSkewHermitian.reindex {E m n : Type*} [Neg E] [Star E]
    {J : Matrix m m E} (hJ : IsSkewHermitian J) (e : m ≃ n) :
    IsSkewHermitian (Matrix.reindex e e J) := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply,
    Matrix.neg_apply]
  have hij := congr_fun (congr_fun hJ (e.symm i)) (e.symm j)
  simpa only [Matrix.conjTranspose_apply, Matrix.neg_apply] using hij

/-- Orthogonal block sum of two skew-Hermitian matrices is skew-Hermitian. -/
theorem IsSkewHermitian.fromBlocks {E m n : Type*} [AddGroup E] [StarAddMonoid E]
    {J₁ : Matrix m m E} {J₂ : Matrix n n E}
    (h₁ : IsSkewHermitian J₁) (h₂ : IsSkewHermitian J₂) :
    IsSkewHermitian (Matrix.fromBlocks J₁ 0 0 J₂) := by
  ext (i₁ | i₂) (j₁ | j₂)
  · simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun h₁ i₁) j₁
  · simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply]
  · simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun h₂ i₂) j₂

/-- The sesquilinear pairing `⟨u, v⟩_J = u^* J v` associated to a Gram matrix `J`. -/
def skewHermitianPairing {E n : Type*} [Fintype n] [NonUnitalNonAssocSemiring E] [Star E]
    (J : Matrix n n E) (u v : n → E) : E := star u ⬝ᵥ J.mulVec v

/-- Definitional evaluation formula for `skewHermitianPairing`. -/
@[scoped simp] theorem skewHermitianPairing_apply {E n : Type*} [Fintype n]
    [NonUnitalNonAssocSemiring E] [Star E] (J : Matrix n n E) (u v : n → E) :
    skewHermitianPairing J u v = star u ⬝ᵥ J.mulVec v := rfl

/-- `skewHermitianPairing` vanishes when the left vector is zero. -/
@[scoped simp] theorem skewHermitianPairing_zero_left {E n : Type*} [Fintype n]
    [NonUnitalNonAssocSemiring E] [StarAddMonoid E] (J : Matrix n n E) (v : n → E) :
    skewHermitianPairing J 0 v = 0 := by simp [skewHermitianPairing]

/-- `skewHermitianPairing` vanishes when the right vector is zero. -/
@[scoped simp] theorem skewHermitianPairing_zero_right {E n : Type*} [Fintype n]
    [NonUnitalNonAssocSemiring E] [Star E] (J : Matrix n n E) (u : n → E) :
    skewHermitianPairing J u 0 = 0 := by simp [skewHermitianPairing]

/-- Right additivity of `skewHermitianPairing`. -/
theorem skewHermitianPairing_add_right {E n : Type*} [Fintype n] [NonUnitalNonAssocSemiring E]
    [Star E] (J : Matrix n n E) (u v₁ v₂ : n → E) :
    skewHermitianPairing J u (v₁ + v₂) =
      skewHermitianPairing J u v₁ + skewHermitianPairing J u v₂ := by
  simp only [skewHermitianPairing_apply, mulVec_add, dotProduct_add]

/-- Right `E`-linearity of `skewHermitianPairing`. -/
theorem skewHermitianPairing_smul_right {E n : Type*} [Fintype n] [CommSemiring E] [Star E]
    (J : Matrix n n E) (c : E) (u v : n → E) :
    skewHermitianPairing J u (c • v) = c * skewHermitianPairing J u v := by
  simp only [skewHermitianPairing_apply, mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- Conjugate anti-symmetry `star ⟨u, v⟩_J = -⟨v, u⟩_J` for skew-Hermitian `J`. -/
theorem star_skewPairing_of_isSkewHermitian {E n : Type*} [Fintype n]
    [CommRing E] [StarRing E] {J : Matrix n n E} (hJ : IsSkewHermitian J) (u v : n → E) :
    star (skewHermitianPairing J u v) = -skewHermitianPairing J v u := by
  calc
    star (skewHermitianPairing J u v)
        = ∑ i, star (J.mulVec v i) * u i := by
          simp [skewHermitianPairing_apply, dotProduct, mul_comm]
    _ = (vecMul (star v) J.conjTranspose) ⬝ᵥ u := by
          change star (J.mulVec v) ⬝ᵥ u = _
          rw [star_mulVec]
    _ = (vecMul (star v) (-J)) ⬝ᵥ u := by rw [hJ]
    _ = -skewHermitianPairing J v u := by
          rw [vecMul_neg, neg_dotProduct, ← dotProduct_mulVec]
          rfl

private theorem skewHermitianPairing_reindex_sum {E m n : Type*} [Fintype m] [Fintype n]
    [NonUnitalSemiring E] [StarAddMonoid E]
    (J₁ : Matrix m m E) (J₂ : Matrix n n E) {k : Type*} [Fintype k]
    (e : m ⊕ n ≃ k) (u₁ v₁ : m → E) (u₂ v₂ : n → E) :
    skewHermitianPairing (Matrix.reindex e e (Matrix.fromBlocks J₁ 0 0 J₂))
        (Sum.elim u₁ u₂ ∘ e.symm) (Sum.elim v₁ v₂ ∘ e.symm) =
      skewHermitianPairing J₁ u₁ v₁ + skewHermitianPairing J₂ u₂ v₂ := by
  unfold skewHermitianPairing
  have hmul :
      (Matrix.reindex e e (Matrix.fromBlocks J₁ 0 0 J₂)).mulVec (Sum.elim v₁ v₂ ∘ e.symm) =
        Sum.elim (J₁.mulVec v₁) (J₂.mulVec v₂) ∘ e.symm := by
    ext x
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct]
    rw [← e.sum_comp]
    cases h : e.symm x with
    | inl a =>
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, h, Fintype.sum_sum_type,
        Matrix.mulVec, dotProduct]
    | inr b =>
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, h, Fintype.sum_sum_type,
        Matrix.mulVec, dotProduct]
  rw [hmul]
  simp only [dotProduct]
  rw [← e.sum_comp]
  simp [Fintype.sum_sum_type]

/-! ### Hyperbolic skew-Hermitian planes, Witt-tower Gram matrices, and embeddings -/

/-- Standard skew-Hermitian hyperbolic plane Gram matrix `[[0, 1], [-1, 0]]`. -/
def hyperbolicSkewGram (E : Type*) [Zero E] [One E] [Neg E] : Matrix (Fin 2) (Fin 2) E :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1
    else if i = 1 ∧ j = 0 then -1
    else 0

/-- `(0, 0)`-entry of `hyperbolicSkewGram`. -/
@[scoped simp] theorem hyperbolicSkewGram_zero_zero (E : Type*) [Zero E] [One E] [Neg E] :
    hyperbolicSkewGram E 0 0 = 0 := rfl

/-- `(0, 1)`-entry of `hyperbolicSkewGram`. -/
@[scoped simp] theorem hyperbolicSkewGram_zero_one (E : Type*) [Zero E] [One E] [Neg E] :
    hyperbolicSkewGram E 0 1 = 1 := rfl

/-- `(1, 0)`-entry of `hyperbolicSkewGram`. -/
@[scoped simp] theorem hyperbolicSkewGram_one_zero (E : Type*) [Zero E] [One E] [Neg E] :
    hyperbolicSkewGram E 1 0 = -1 := rfl

/-- `(1, 1)`-entry of `hyperbolicSkewGram`. -/
@[scoped simp] theorem hyperbolicSkewGram_one_one (E : Type*) [Zero E] [One E] [Neg E] :
    hyperbolicSkewGram E 1 1 = 0 := rfl

/-- `hyperbolicSkewGram E` is skew-Hermitian over every ring with involution. -/
theorem isSkewHermitian_hyperbolicSkewGram (E : Type*) [Ring E] [StarRing E] :
    IsSkewHermitian (hyperbolicSkewGram E) := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i
  · fin_cases j
    · simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply]
  · fin_cases j
    · simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply]

/-- Closed rank-`2` ground witness of `IsSkewHermitian` over `ℤ`. -/
theorem isSkewHermitian_hyperbolic_int : IsSkewHermitian (hyperbolicSkewGram ℤ) :=
  isSkewHermitian_hyperbolicSkewGram ℤ

/-- The skew-Hermitian hyperbolic plane has determinant `1`. -/
@[scoped simp] theorem det_hyperbolicSkewGram (E : Type*) [CommRing E] :
    (hyperbolicSkewGram E).det = 1 := by simp [Matrix.det_fin_two]

/-- The determinant of `hyperbolicSkewGram E` is a unit. -/
theorem isUnit_det_hyperbolicSkewGram (E : Type*) [CommRing E] :
    IsUnit (hyperbolicSkewGram E).det := by simp

/-- First-coordinate isotropic vectors `(a, 0)` pair to `0` under `hyperbolicSkewGram`. -/
@[scoped simp] theorem skewPairing_hyperbolicSkewGram_first (E : Type*)
    [CommRing E] [StarRing E] (a b : E) :
    skewHermitianPairing (hyperbolicSkewGram E) ![a, 0] ![b, 0] = 0 := by
  simp [skewHermitianPairing_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Single Witt-tower step `J ⊕ hyperbolicSkewGram E` reindexed onto `Fin (n + 2)`. -/
def wittTowerStepGram {E : Type*} [Zero E] [One E] [Neg E] {n : ℕ}
    (J : Matrix (Fin n) (Fin n) E) : Matrix (Fin (n + 2)) (Fin (n + 2)) E :=
  Matrix.reindex (finSumFinEquiv (m := n) (n := 2)) (finSumFinEquiv (m := n) (n := 2))
    (Matrix.fromBlocks J 0 0 (hyperbolicSkewGram E))

/-- `wittTowerStepGram` preserves skew-Hermitian symmetry. -/
theorem isSkewHermitian_wittTowerStepGram {E : Type*} [Ring E] [StarRing E] {n : ℕ}
    {J : Matrix (Fin n) (Fin n) E} (hJ : IsSkewHermitian J) :
    IsSkewHermitian (wittTowerStepGram J) :=
  (hJ.fromBlocks (isSkewHermitian_hyperbolicSkewGram E)).reindex
    (finSumFinEquiv (m := n) (n := 2))

/-- Adding a hyperbolic plane preserves the Gram determinant. -/
@[scoped simp] theorem det_wittTowerStepGram {E : Type*} [CommRing E] {n : ℕ}
    (J : Matrix (Fin n) (Fin n) E) : (wittTowerStepGram J).det = J.det := by
  unfold wittTowerStepGram
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, det_hyperbolicSkewGram, mul_one]

/-- Pure `r`-fold hyperbolic skew-Hermitian Gram matrix on `Fin (2 * r)`. -/
def hyperbolicSumGram (E : Type*) [Zero E] [One E] [Neg E] :
    (r : ℕ) → Matrix (Fin (2 * r)) (Fin (2 * r)) E
  | 0 => 0
  | r + 1 => wittTowerStepGram (hyperbolicSumGram E r)

/-- Base case `r = 0` of `hyperbolicSumGram`. -/
@[scoped simp] theorem hyperbolicSumGram_zero (E : Type*) [Zero E] [One E] [Neg E] :
    hyperbolicSumGram E 0 = 0 := rfl

/-- Inductive step `r + 1` of `hyperbolicSumGram`. -/
@[scoped simp] theorem hyperbolicSumGram_succ (E : Type*) [Zero E] [One E] [Neg E] (r : ℕ) :
    hyperbolicSumGram E (r + 1) = wittTowerStepGram (hyperbolicSumGram E r) := rfl

/-- `hyperbolicSumGram E r` is skew-Hermitian for every `r : ℕ`. -/
theorem isSkewHermitian_hyperbolicSumGram (E : Type*) [Ring E] [StarRing E] (r : ℕ) :
    IsSkewHermitian (hyperbolicSumGram E r) := by
  induction r with
  | zero => exact isSkewHermitian_zero E _
  | succ r ih => exact isSkewHermitian_wittTowerStepGram ih

/-- The `r`-fold hyperbolic skew-Hermitian Gram matrix has determinant `1` for every `r : ℕ`. -/
@[scoped simp] theorem det_hyperbolicSumGram (E : Type*) [CommRing E] (r : ℕ) :
    (hyperbolicSumGram E r).det = 1 := by
  induction r with
  | zero => simp
  | succ r ih => rw [hyperbolicSumGram_succ, det_wittTowerStepGram, ih]

/-- Anisotropic-kernel Witt-tower Gram matrix `W_r = W_0 ⊕ H^r` on `Fin (d₀ + 2 * r)`. -/
def wittTowerGram {E : Type*} [Zero E] [One E] [Neg E] {d₀ : ℕ}
    (J₀ : Matrix (Fin d₀) (Fin d₀) E) : (r : ℕ) → Matrix (Fin (d₀ + 2 * r)) (Fin (d₀ + 2 * r)) E
  | 0 => J₀
  | r + 1 => wittTowerStepGram (wittTowerGram J₀ r)

/-- Base level `r = 0` of `wittTowerGram` recovers the kernel Gram matrix `J₀`. -/
@[scoped simp] theorem wittTowerGram_zero {E : Type*} [Zero E] [One E] [Neg E] {d₀ : ℕ}
    (J₀ : Matrix (Fin d₀) (Fin d₀) E) : wittTowerGram J₀ 0 = J₀ := rfl

/-- Step `r + 1` of `wittTowerGram` appends one hyperbolic plane via `wittTowerStepGram`. -/
@[scoped simp] theorem wittTowerGram_succ {E : Type*} [Zero E] [One E] [Neg E] {d₀ : ℕ}
    (J₀ : Matrix (Fin d₀) (Fin d₀) E) (r : ℕ) :
    wittTowerGram J₀ (r + 1) = wittTowerStepGram (wittTowerGram J₀ r) := rfl

/-- Every level of `wittTowerGram J₀ r` is skew-Hermitian when `J₀` is skew-Hermitian. -/
theorem isSkewHermitian_wittTowerGram {E : Type*} [Ring E] [StarRing E] {d₀ : ℕ}
    {J₀ : Matrix (Fin d₀) (Fin d₀) E} (hJ₀ : IsSkewHermitian J₀) (r : ℕ) :
    IsSkewHermitian (wittTowerGram J₀ r) := by
  induction r with
  | zero => exact hJ₀
  | succ r ih => exact isSkewHermitian_wittTowerStepGram ih

/-- Determinant invariance across the Witt tower: `det(W_r) = det(W_0)` for all `r : ℕ`. -/
@[scoped simp] theorem det_wittTowerGram {E : Type*} [CommRing E] {d₀ : ℕ}
    (J₀ : Matrix (Fin d₀) (Fin d₀) E) (r : ℕ) : (wittTowerGram J₀ r).det = J₀.det := by
  induction r with
  | zero => rfl
  | succ r ih => rw [wittTowerGram_succ, det_wittTowerStepGram, ih]

/-- Nondegeneracy (`IsUnit det`) is preserved across all levels of `wittTowerGram`. -/
@[scoped simp] theorem isUnit_det_wittTowerGram_iff {E : Type*} [CommRing E] {d₀ : ℕ}
    (J₀ : Matrix (Fin d₀) (Fin d₀) E) (r : ℕ) :
    IsUnit (wittTowerGram J₀ r).det ↔ IsUnit J₀.det := by rw [det_wittTowerGram]

/-- Single-step linear embedding `(Fin n → E) →ₗ[E] (Fin (n + 2) → E)` padding by `(0, 0)`. -/
def wittStepEmbed (n : ℕ) (E : Type*) [Semiring E] :
    (Fin n → E) →ₗ[E] (Fin (n + 2) → E) where
  toFun u := Sum.elim u 0 ∘ (finSumFinEquiv (m := n) (n := 2)).symm
  map_add' u v := by
    ext i
    simp only [Function.comp_apply, Pi.add_apply]
    cases (finSumFinEquiv (m := n) (n := 2)).symm i with
    | inl a => simp
    | inr b => simp
  map_smul' c u := by
    ext i
    simp only [Function.comp_apply, Pi.smul_apply, RingHom.id_apply]
    cases (finSumFinEquiv (m := n) (n := 2)).symm i with
    | inl a => simp
    | inr b => simp

/-- Coordinate formula for `wittStepEmbed`. -/
theorem wittStepEmbed_apply {n : ℕ} {E : Type*} [Semiring E] (u : Fin n → E) (i : Fin (n + 2)) :
    wittStepEmbed n E u i = if h : (i : ℕ) < n then u ⟨i, h⟩ else 0 := by
  change (Sum.elim u 0 ((finSumFinEquiv (m := n) (n := 2)).symm i)) = _
  obtain ⟨s, rfl⟩ := (finSumFinEquiv (m := n) (n := 2)).surjective i
  rw [(finSumFinEquiv (m := n) (n := 2)).symm_apply_apply]
  cases s with
  | inl a => simp [a.isLt]
  | inr b => simp

/-- `wittStepEmbed` is injective. -/
theorem wittStepEmbed_injective (n : ℕ) (E : Type*) [Semiring E] :
    Function.Injective (wittStepEmbed n E) := by
  intro u v huv
  ext a
  have ha := congr_fun huv ((finSumFinEquiv (m := n) (n := 2)) (Sum.inl a))
  simpa [wittStepEmbed] using ha

/-- `wittStepEmbed` is an isometric embedding for `wittTowerStepGram`. -/
@[scoped simp]
theorem skewHermitianPairing_wittStepEmbed {E : Type*} [CommRing E] [StarRing E] {n : ℕ}
    (J : Matrix (Fin n) (Fin n) E) (u v : Fin n → E) :
    skewHermitianPairing (wittTowerStepGram J) (wittStepEmbed n E u) (wittStepEmbed n E v) =
      skewHermitianPairing J u v := by
  unfold wittTowerStepGram wittStepEmbed
  change skewHermitianPairing _
    (Sum.elim u 0 ∘ (finSumFinEquiv (m := n) (n := 2)).symm)
    (Sum.elim v 0 ∘ (finSumFinEquiv (m := n) (n := 2)).symm) = _
  rw [skewHermitianPairing_reindex_sum, skewHermitianPairing_zero_left, add_zero]

/-- Multi-step Witt-tower linear embedding `W_{r₀} ↪ W_r` padding trailing coordinates by `0`. -/
def wittTowerEmbed {d₀ : ℕ} (E : Type*) [Semiring E] (r₀ r : ℕ) :
    (Fin (d₀ + 2 * r₀) → E) →ₗ[E] (Fin (d₀ + 2 * r) → E) where
  toFun u i := if h : (i : ℕ) < d₀ + 2 * r₀ then u ⟨i, h⟩ else 0
  map_add' u v := funext fun i ↦ by
    by_cases h : (i : ℕ) < d₀ + 2 * r₀
    · simp [h]
    · simp [h]
  map_smul' c u := funext fun i ↦ by
    by_cases h : (i : ℕ) < d₀ + 2 * r₀
    · simp [h]
    · simp [h]

/-- Coordinate formula for `wittTowerEmbed`. -/
theorem wittTowerEmbed_apply {d₀ : ℕ} {E : Type*} [Semiring E] (r₀ r : ℕ)
    (u : Fin (d₀ + 2 * r₀) → E) (i : Fin (d₀ + 2 * r)) :
    wittTowerEmbed E r₀ r u i = if h : (i : ℕ) < d₀ + 2 * r₀ then u ⟨i, h⟩ else 0 := rfl

/-- At equal Witt indices `r₀ = r`, `wittTowerEmbed` is the identity linear map. -/
@[scoped simp] theorem wittTowerEmbed_self {d₀ : ℕ} (E : Type*) [Semiring E] (r : ℕ) :
    wittTowerEmbed (d₀ := d₀) E r r = LinearMap.id :=
  LinearMap.ext fun u ↦ funext fun i ↦ by simp [wittTowerEmbed_apply, i.isLt]

/-- Functorial composition of `wittTowerEmbed` when `r₀ ≤ r₁` for any target index `r₂`. -/
theorem wittTowerEmbed_comp {d₀ : ℕ} (E : Type*) [Semiring E] {r₀ r₁ r₂ : ℕ} (h₁ : r₀ ≤ r₁) :
    (wittTowerEmbed (d₀ := d₀) E r₁ r₂).comp (wittTowerEmbed (d₀ := d₀) E r₀ r₁) =
      wittTowerEmbed (d₀ := d₀) E r₀ r₂ := by
  ext u i
  simp only [LinearMap.comp_apply, wittTowerEmbed_apply]
  by_cases hi : (i : ℕ) < d₀ + 2 * r₀
  · simp [hi, show (i : ℕ) < d₀ + 2 * r₁ by omega]
  · by_cases hi₁ : (i : ℕ) < d₀ + 2 * r₁
    · simp [hi, hi₁]
    · simp [hi, hi₁]

/-- Compatibility between `wittStepEmbed` and `wittTowerEmbed` at `r + 1`. -/
theorem wittStepEmbed_comp_wittTowerEmbed {d₀ : ℕ} (E : Type*) [Semiring E] {r₀ r : ℕ}
    (hr : r₀ ≤ r) (u : Fin (d₀ + 2 * r₀) → E) :
    wittStepEmbed (d₀ + 2 * r) E (wittTowerEmbed E r₀ r u) =
      wittTowerEmbed E r₀ (r + 1) u := by
  ext i
  rw [wittStepEmbed_apply, wittTowerEmbed_apply]
  by_cases hi : (i : ℕ) < d₀ + 2 * r₀
  · simp [hi, show (i : ℕ) < d₀ + 2 * r by omega, wittTowerEmbed_apply]
  · by_cases hi' : (i : ℕ) < d₀ + 2 * r
    · simp [hi, hi', wittTowerEmbed_apply]
    · simp [hi, hi']

/-- `wittTowerEmbed` is injective for every `r₀ ≤ r`. -/
theorem wittTowerEmbed_injective {d₀ : ℕ} (E : Type*) [Semiring E] {r₀ r : ℕ} (hr : r₀ ≤ r) :
    Function.Injective (wittTowerEmbed (d₀ := d₀) E r₀ r) := fun u v huv ↦
  funext fun j ↦ by
    simpa [wittTowerEmbed_apply, j.isLt] using congr_fun huv ⟨j, by omega⟩

/-- `wittTowerEmbed` is isometric across all Witt levels `r₀ ≤ r`. -/
@[scoped simp] theorem skewHermitianPairing_wittTowerEmbed {E : Type*} [CommRing E] [StarRing E]
    {d₀ : ℕ} (J₀ : Matrix (Fin d₀) (Fin d₀) E) {r₀ r : ℕ} (hr : r₀ ≤ r)
    (u v : Fin (d₀ + 2 * r₀) → E) :
    skewHermitianPairing (wittTowerGram J₀ r)
        (wittTowerEmbed E r₀ r u) (wittTowerEmbed E r₀ r v) =
      skewHermitianPairing (wittTowerGram J₀ r₀) u v := by
  induction r with
  | zero =>
    obtain rfl : r₀ = 0 := Nat.eq_zero_of_le_zero hr
    simp
  | succ r ih =>
    rcases Nat.of_le_succ hr with hle | rfl
    · rw [← wittStepEmbed_comp_wittTowerEmbed E hle u,
        ← wittStepEmbed_comp_wittTowerEmbed E hle v, wittTowerGram_succ,
        skewHermitianPairing_wittStepEmbed, ih hle]
    · simp

/-! ### Totally isotropic rank-`k` polarizations and Witt-index vs ambient dimension -/

/-- A submodule `U ≤ (n → E)` is totally isotropic for `J` when `⟨u, v⟩_J = 0` on `U`. -/
def IsTotallyIsotropicSubmodule {E n : Type*} [Fintype n] [CommRing E] [StarRing E]
    (J : Matrix n n E) (U : Submodule E (n → E)) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, skewHermitianPairing J u v = 0

/-- Rank-`k` isotropic polarization embedding `(Fin k → E) →ₗ[E] (Fin (d₀ + 2 * (r + k)) → E)`
picking the first isotropic basis vector in each of the last `k` hyperbolic planes. -/
def isotropicPolarizationEmbed {d₀ : ℕ} (E : Type*) [Semiring E] (r : ℕ) :
    (k : ℕ) → (Fin k → E) →ₗ[E] (Fin (d₀ + 2 * (r + k)) → E)
  | 0 => 0
  | k + 1 =>
    { toFun := fun x ↦
        Sum.elim (isotropicPolarizationEmbed E r k (Fin.init x)) ![x (Fin.last k), 0] ∘
          (finSumFinEquiv (m := d₀ + 2 * (r + k)) (n := 2)).symm
      map_add' := fun x y ↦ by
        ext i
        simp only [Function.comp_apply, Pi.add_apply]
        cases (finSumFinEquiv (m := d₀ + 2 * (r + k)) (n := 2)).symm i with
        | inl a =>
          have hinit : Fin.init (x + y) = Fin.init x + Fin.init y := rfl
          simp [hinit, map_add]
        | inr b =>
          fin_cases b
          · simp
          · simp
      map_smul' := fun c x ↦ by
        ext i
        simp only [Function.comp_apply, Pi.smul_apply, RingHom.id_apply]
        cases (finSumFinEquiv (m := d₀ + 2 * (r + k)) (n := 2)).symm i with
        | inl a =>
          have hinit : Fin.init (c • x) = c • Fin.init x := rfl
          simp [hinit, map_smul]
        | inr b =>
          fin_cases b
          · simp
          · simp }

/-- `isotropicPolarizationEmbed` is injective for every `(r, k)`, realizing a free rank-`k`
polarization subspace inside `W_{r + k}`. -/
theorem isotropicPolarizationEmbed_injective {d₀ : ℕ} (E : Type*) [Semiring E] (r k : ℕ) :
    Function.Injective (isotropicPolarizationEmbed (d₀ := d₀) E r k) := by
  induction k with
  | zero => exact Function.injective_of_subsingleton (isotropicPolarizationEmbed (d₀ := d₀) E r 0)
  | succ k ih =>
    intro x y hxy
    have hinit_eq : Fin.init x = Fin.init y := by
      apply ih
      ext a
      have ha := congr_fun hxy ((finSumFinEquiv (m := d₀ + 2 * (r + k)) (n := 2)) (Sum.inl a))
      simpa [isotropicPolarizationEmbed] using ha
    have hlast_eq : x (Fin.last k) = y (Fin.last k) := by
      have hb := congr_fun hxy ((finSumFinEquiv (m := d₀ + 2 * (r + k)) (n := 2)) (Sum.inr 0))
      simpa [isotropicPolarizationEmbed] using hb
    ext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact congr_fun hinit_eq j
    · exact hlast_eq

/-- Vectors in the rank-`k` isotropic polarization pair to `0` under `wittTowerGram`. -/
@[scoped simp] theorem skewPairing_isotropicPolarizeEmbed {E : Type*} [CommRing E]
    [StarRing E] {d₀ : ℕ} (J₀ : Matrix (Fin d₀) (Fin d₀) E) (r k : ℕ) (x y : Fin k → E) :
    skewHermitianPairing (wittTowerGram J₀ (r + k))
        (isotropicPolarizationEmbed E r k x) (isotropicPolarizationEmbed E r k y) = 0 := by
  induction k with
  | zero => exact skewHermitianPairing_zero_left (wittTowerGram J₀ (r + 0)) 0
  | succ k ih =>
    change skewHermitianPairing (wittTowerStepGram (wittTowerGram J₀ (r + k)))
      (Sum.elim (isotropicPolarizationEmbed E r k (Fin.init x)) ![x (Fin.last k), 0] ∘
        (finSumFinEquiv (m := d₀ + 2 * (r + k)) (n := 2)).symm)
      (Sum.elim (isotropicPolarizationEmbed E r k (Fin.init y)) ![y (Fin.last k), 0] ∘
        (finSumFinEquiv (m := d₀ + 2 * (r + k)) (n := 2)).symm) = 0
    rw [wittTowerStepGram, skewHermitianPairing_reindex_sum, ih,
      skewPairing_hyperbolicSkewGram_first, add_zero]

/-- The image of `isotropicPolarizationEmbed` is a totally isotropic submodule of `W_{r + k}`. -/
theorem isTotallyIsotropic_polarizationEmbed {E : Type*}
    [CommRing E] [StarRing E] {d₀ : ℕ} (J₀ : Matrix (Fin d₀) (Fin d₀) E) (r k : ℕ) :
    IsTotallyIsotropicSubmodule (wittTowerGram J₀ (r + k))
      (LinearMap.range (isotropicPolarizationEmbed E r k)) := by
  rintro u ⟨x, rfl⟩ v ⟨y, rfl⟩
  exact skewPairing_isotropicPolarizeEmbed J₀ r k x y

/-- The rank-`k` isotropic polarization in `W_{r + k}` is orthogonal to the embedded `W_r`. -/
@[scoped simp] theorem skewPairing_wittEmbed_polarizeEmbed
    {E : Type*} [CommRing E] [StarRing E] {d₀ : ℕ} (J₀ : Matrix (Fin d₀) (Fin d₀) E)
    (r k : ℕ) (u : Fin (d₀ + 2 * r) → E) (x : Fin k → E) :
    skewHermitianPairing (wittTowerGram J₀ (r + k))
        (wittTowerEmbed E r (r + k) u)
        (isotropicPolarizationEmbed E r k x) = 0 := by
  induction k with
  | zero => exact skewHermitianPairing_zero_right (wittTowerGram J₀ (r + 0)) _
  | succ k ih =>
    change skewHermitianPairing (wittTowerGram J₀ (r + k + 1))
      (wittTowerEmbed E r (r + k + 1) u)
      (isotropicPolarizationEmbed E r (k + 1) x) = 0
    rw [← wittStepEmbed_comp_wittTowerEmbed E (Nat.le_add_right r k) u]
    change skewHermitianPairing (wittTowerStepGram (wittTowerGram J₀ (r + k)))
      (Sum.elim (wittTowerEmbed E r (r + k) u) 0 ∘
        (finSumFinEquiv (m := d₀ + 2 * (r + k)) (n := 2)).symm)
      (Sum.elim (isotropicPolarizationEmbed E r k (Fin.init x)) ![x (Fin.last k), 0] ∘
        (finSumFinEquiv (m := d₀ + 2 * (r + k)) (n := 2)).symm) = 0
    rw [wittTowerStepGram, skewHermitianPairing_reindex_sum, ih,
      skewHermitianPairing_zero_left, add_zero]

/-! ### Anisotropic kernels, relative split rank vs ambient dimension, and ground towers -/

/-- A Gram matrix `J` is anisotropic when `⟨v, v⟩_J = 0` forces `v = 0`. -/
def IsAnisotropicForm {E n : Type*} [Fintype n] [NonUnitalNonAssocSemiring E] [Star E]
    (J : Matrix n n E) : Prop :=
  ∀ v : n → E, skewHermitianPairing J v v = 0 → v = 0

/-- Over any nontrivial ring with involution, `hyperbolicSkewGram E` is not anisotropic. -/
theorem not_isAnisotropic_hyperbolicSkewGram (E : Type*) [CommRing E] [StarRing E]
    [Nontrivial E] : ¬ IsAnisotropicForm (hyperbolicSkewGram E) := by
  intro haniso
  have hzero := haniso ![1, 0] (skewPairing_hyperbolicSkewGram_first E 1 1)
  exact one_ne_zero (congr_fun hzero 0)

/-- Algebraic parameters of a unitary skew-Hermitian Witt tower over `E`: anisotropic kernel
dimension `kernelDim`, dual-pair source dimension `sourceDim`, and kernel Gram matrix
`kernelGram`. -/
structure SkewWittTower (E : Type*) where
  /-- Dimension `d₀` of the base anisotropic skew-Hermitian kernel `W_0`. -/
  kernelDim : ℕ
  /-- Dimension `m = dim_E V` of the source Hermitian space `V` in `(U(V), U(W_r))`. -/
  sourceDim : ℕ
  /-- Gram matrix `J₀` of the base skew-Hermitian space `W_0`. -/
  kernelGram : Matrix (Fin kernelDim) (Fin kernelDim) E

/-- Extensionality for `SkewWittTower`. -/
@[scoped ext]
theorem SkewWittTower.ext {E : Type*} {T₁ T₂ : SkewWittTower E}
    (hk : T₁.kernelDim = T₂.kernelDim) (hs : T₁.sourceDim = T₂.sourceDim)
    (hG : HEq T₁.kernelGram T₂.kernelGram) : T₁ = T₂ := by
  cases T₁
  cases T₂
  cases hk
  cases hs
  cases hG
  rfl

/-- Ambient dimension `d₀ + 2 * r` of `W_r` (`r` is the relative split rank / Witt index). -/
def SkewWittTower.ambientDim {E : Type*} (T : SkewWittTower E) (r : ℕ) : ℕ :=
  T.kernelDim + 2 * r

/-- Simp unfolding of `SkewWittTower.ambientDim`. -/
@[scoped simp] theorem SkewWittTower.ambientDim_def {E : Type*} (T : SkewWittTower E) (r : ℕ) :
    T.ambientDim r = T.kernelDim + 2 * r := rfl

/-- Gram matrix of the `r`-th space `W_r` in a `SkewWittTower`. -/
def SkewWittTower.gramAt {E : Type*} [Zero E] [One E] [Neg E] (T : SkewWittTower E) (r : ℕ) :
    Matrix (Fin (T.ambientDim r)) (Fin (T.ambientDim r)) E :=
  wittTowerGram T.kernelGram r

/-- Simp unfolding of `SkewWittTower.gramAt`. -/
@[scoped simp] theorem SkewWittTower.gramAt_def {E : Type*} [Zero E] [One E] [Neg E]
    (T : SkewWittTower E) (r : ℕ) : T.gramAt r = wittTowerGram T.kernelGram r := rfl

/-- Relative split rank `r` is strictly smaller than ambient dimension `d₀ + 2 * r` whenever
`0 < d₀` or `0 < r`. -/
theorem SkewWittTower.relRank_lt_ambientDim {E : Type*} (T : SkewWittTower E) (r : ℕ)
    (hpos : 0 < T.kernelDim ∨ 0 < r) : r < T.ambientDim r := by
  rw [SkewWittTower.ambientDim_def]
  rcases hpos with hd | hr
  · omega
  · omega

/-- Anisotropic kernel dimension `n % 2` of a quasi-split unitary group `U(n)`. -/
def quasiSplitKernelDim (n : ℕ) : ℕ := n % 2

/-- Relative split rank (Witt index) `n / 2` of a quasi-split unitary group `U(n)`. -/
def quasiSplitRelativeRank (n : ℕ) : ℕ := n / 2

/-- Witt decomposition identity `(n % 2) + 2 * (n / 2) = n` for quasi-split `U(n)`. -/
@[scoped simp] theorem quasiSplitDim_add_two_mul_relRank (n : ℕ) :
    quasiSplitKernelDim n + 2 * quasiSplitRelativeRank n = n := by
  unfold quasiSplitKernelDim quasiSplitRelativeRank
  omega

/-- For every `n ≥ 1`, the relative split rank `n / 2` of quasi-split `U(n)` is strictly
smaller than the ambient dimension `n`. -/
theorem quasiSplitRelativeRank_lt_self {n : ℕ} (hn : 1 ≤ n) :
    quasiSplitRelativeRank n < n := by
  unfold quasiSplitRelativeRank
  omega

/-- Structural well-formedness predicate for an anisotropic-kernel skew-Hermitian Witt tower
with source rank `m ≥ 2`. -/
def IsWellFormedWittTower {E : Type*} [CommRing E] [StarRing E] (T : SkewWittTower E) : Prop :=
  2 ≤ T.sourceDim ∧ IsSkewHermitian T.kernelGram ∧
    IsUnit T.kernelGram.det ∧ IsAnisotropicForm T.kernelGram

/-- Imaginary unit `i = ⟨0, 1⟩` in the Gaussian integers `ℤ[i]`. -/
def gaussianI : GaussianInt := ⟨0, 1⟩

/-- Conjugation sends `gaussianI` to `-gaussianI`. -/
@[scoped simp] theorem star_gaussianI : star gaussianI = -gaussianI := Zsqrtd.ext rfl rfl

/-- In `GaussianInt`, `gaussianI * gaussianI = -1`. -/
@[scoped simp] theorem gaussianI_mul_self : gaussianI * gaussianI = -1 := by decide

/-- `gaussianI` is a unit in `GaussianInt` since `i * (-i) = 1`. -/
theorem isUnit_gaussianI : IsUnit gaussianI :=
  ⟨⟨gaussianI, -gaussianI, by decide, by decide⟩, rfl⟩

/-- Diagonal `gaussianI` Gram matrix of size `d₀` over `GaussianInt` is skew-Hermitian. -/
theorem isSkewHermitian_diagonal_gaussianI (d₀ : ℕ) :
    IsSkewHermitian (Matrix.diagonal (Function.const (Fin d₀) gaussianI)) := by
  refine Matrix.ext fun a b ↦ ?_
  by_cases hab : a = b
  · subst hab
    simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, hab, Ne.symm hab]

/-- Diagonal `gaussianI` Gram matrix of size `d₀` over `GaussianInt` has unit determinant. -/
theorem isUnit_det_diagonal_gaussianI (d₀ : ℕ) :
    IsUnit (Matrix.diagonal (Function.const (Fin d₀) gaussianI)).det := by
  simp only [Matrix.det_diagonal, Function.const_apply, Finset.prod_const, Finset.card_fin]
  exact isUnit_gaussianI.pow d₀

private theorem im_sum_gaussianInt {n : Type*} (s : Finset n) (f : n → GaussianInt) :
    (∑ j ∈ s, f j).im = ∑ j ∈ s, (f j).im := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg ((f a).im + ·) ih

/-- Diagonal `gaussianI` Gram matrix over `GaussianInt` is strictly anisotropic:
`⟨v, v⟩ = i ∑ (re(v_j)^2 + im(v_j)^2) = 0` forces `v = 0`. -/
theorem isAnisotropicForm_diagonal_gaussianI (d₀ : ℕ) :
    IsAnisotropicForm (Matrix.diagonal (Function.const (Fin d₀) gaussianI)) := by
  intro v hv
  have him : (skewHermitianPairing
      (Matrix.diagonal (Function.const (Fin d₀) gaussianI)) v v).im = 0 := by
    rw [hv]
    rfl
  have hdiag : (Matrix.diagonal (Function.const (Fin d₀) gaussianI)).mulVec v =
      fun j ↦ gaussianI * v j :=
    funext fun j ↦ by simp [Matrix.mulVec, dotProduct, Matrix.diagonal]
  have hsum : (skewHermitianPairing
      (Matrix.diagonal (Function.const (Fin d₀) gaussianI)) v v).im =
        ∑ j : Fin d₀, ((v j).re * (v j).re + (v j).im * (v j).im) := by
    rw [skewHermitianPairing_apply, hdiag]
    simp only [dotProduct, Pi.star_apply]
    rw [im_sum_gaussianInt]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ((star (v j)) * (gaussianI * v j)).im = (v j).re * (v j).re + (v j).im * (v j).im
    dsimp [gaussianI, star]
    ring
  rw [hsum] at him
  have hall : ∀ j ∈ (Finset.univ : Finset (Fin d₀)),
      (v j).re * (v j).re + (v j).im * (v j).im = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      add_nonneg (mul_self_nonneg (v j).re) (mul_self_nonneg (v j).im)).mp him
  funext j
  have hj := hall j (Finset.mem_univ j)
  have hre_sq : (v j).re * (v j).re = 0 := by
    nlinarith [mul_self_nonneg (v j).re, mul_self_nonneg (v j).im]
  have him_sq : (v j).im * (v j).im = 0 := by
    nlinarith [mul_self_nonneg (v j).re, mul_self_nonneg (v j).im]
  exact Zsqrtd.ext (mul_self_eq_zero.mp hre_sq) (mul_self_eq_zero.mp him_sq)

/-- Closed rank-`2` ground skew-Hermitian Witt tower over `GaussianInt` (`d₀ = 2, m = 2`). -/
def unitaryTowerRankTwo : SkewWittTower GaussianInt where
  kernelDim := 2
  sourceDim := 2
  kernelGram := Matrix.diagonal (Function.const (Fin 2) gaussianI)

/-- Closed rank-`3` ground skew-Hermitian Witt tower over `GaussianInt` (`d₀ = 3, m = 3`). -/
def unitaryTowerRankThree : SkewWittTower GaussianInt where
  kernelDim := 3
  sourceDim := 3
  kernelGram := Matrix.diagonal (Function.const (Fin 3) gaussianI)

/-- Closed rank-`3` ground witness of `IsSkewHermitian` over `GaussianInt`. -/
theorem isSkewHermitian_unitaryTowerRankThree :
    IsSkewHermitian unitaryTowerRankThree.kernelGram := isSkewHermitian_diagonal_gaussianI 3
/-- Closed rank-`2` ground witness of `IsAnisotropicForm` over `GaussianInt`. -/
theorem isAnisotropicForm_unitaryTowerRankTwo :
    IsAnisotropicForm unitaryTowerRankTwo.kernelGram := isAnisotropicForm_diagonal_gaussianI 2
/-- Closed rank-`3` ground witness of `IsAnisotropicForm` over `GaussianInt`. -/
theorem isAnisotropic_unitaryTowerRankThree :
    IsAnisotropicForm unitaryTowerRankThree.kernelGram := isAnisotropicForm_diagonal_gaussianI 3
/-- Closed rank-`2` ground witness of `IsTotallyIsotropicSubmodule` over `GaussianInt`. -/
theorem isTotallyIsotropic_rankTwo_gaussian :
    IsTotallyIsotropicSubmodule (wittTowerGram unitaryTowerRankTwo.kernelGram 2)
      (LinearMap.range (isotropicPolarizationEmbed GaussianInt 0 2)) :=
  isTotallyIsotropic_polarizationEmbed unitaryTowerRankTwo.kernelGram 0 2
/-- Closed rank-`3` ground witness of `IsTotallyIsotropicSubmodule` over `GaussianInt`. -/
theorem isTotallyIsotropic_rankThree_gaussian :
    IsTotallyIsotropicSubmodule (wittTowerGram unitaryTowerRankThree.kernelGram 3)
      (LinearMap.range (isotropicPolarizationEmbed GaussianInt 0 3)) :=
  isTotallyIsotropic_polarizationEmbed unitaryTowerRankThree.kernelGram 0 3
/-- `unitaryTowerRankTwo` satisfies `IsWellFormedWittTower`. -/
theorem isWellFormedTower_unitaryRankTwo : IsWellFormedWittTower unitaryTowerRankTwo :=
  ⟨le_rfl, isSkewHermitian_diagonal_gaussianI 2,
    isUnit_det_diagonal_gaussianI 2, isAnisotropicForm_diagonal_gaussianI 2⟩
/-- `unitaryTowerRankThree` satisfies `IsWellFormedWittTower`. -/
theorem isWellFormedTower_unitaryRankThree :
    IsWellFormedWittTower unitaryTowerRankThree :=
  ⟨Nat.le_succ 2, isSkewHermitian_diagonal_gaussianI 3,
    isUnit_det_diagonal_gaussianI 3, isAnisotropicForm_diagonal_gaussianI 3⟩

/-! ### Kudla-Rallis mixed-model zero-evaluation surjection -/

/-- Single-step zero-fiber evaluation `ev₀(Φ) = Φ(0)` on functions `(Fin m → A) → M`. -/
def zeroFiberEval (R A M : Type*) [Zero A] [Semiring R] [AddCommMonoid M] [Module R M]
    (m : ℕ) : ((Fin m → A) → M) →ₗ[R] M := LinearMap.proj (0 : Fin m → A)
/-- Evaluation formula for `zeroFiberEval`. -/
@[scoped simp] theorem zeroFiberEval_apply {R A M : Type*} [Zero A] [Semiring R]
    [AddCommMonoid M] [Module R M] {m : ℕ} (Φ : (Fin m → A) → M) :
    zeroFiberEval R A M m Φ = Φ 0 := rfl
/-- Indicator right-inverse section `δ₀ : M →ₗ[R] ((Fin m → A) → M)` supported at `0`. -/
noncomputable def zeroFiberSection (R A M : Type*) [Zero A] [Semiring R]
    [AddCommMonoid M] [Module R M] (m : ℕ) : M →ₗ[R] ((Fin m → A) → M) where
  toFun v x := @ite _ (x = 0) (Classical.propDecidable (x = 0)) v 0
  map_add' u v := funext fun x ↦ by
    by_cases hx : x = 0
    · simp [hx]
    · simp [hx]
  map_smul' c v := funext fun x ↦ by
    by_cases hx : x = 0
    · simp [hx]
    · simp [hx]

/-- `zeroFiberSection` is a right inverse to `zeroFiberEval`. -/
@[scoped simp] theorem zeroFiberEval_comp_zeroFiberSection (R A M : Type*) [Zero A] [Semiring R]
    [AddCommMonoid M] [Module R M] (m : ℕ) :
    (zeroFiberEval R A M m).comp (zeroFiberSection R A M m) = LinearMap.id :=
  LinearMap.ext fun v ↦ by simp [zeroFiberEval, zeroFiberSection]

/-- `zeroFiberEval` is surjective for every `m : ℕ`. -/
theorem zeroFiberEval_surjective (R A M : Type*) [Zero A] [Semiring R]
    [AddCommMonoid M] [Module R M] (m : ℕ) :
    Function.Surjective (zeroFiberEval R A M m) := fun v ↦
  ⟨zeroFiberSection R A M m v,
    LinearMap.congr_fun (zeroFiberEval_comp_zeroFiberSection R A M m) v⟩

/-- Equivariance of `zeroFiberEval` for any linear monoid action on `Fin m → A`. -/
theorem zeroFiberEval_equivariant {G R A M : Type*} [Monoid G] [Semiring R]
    [AddCommMonoid A] [Module R A] [AddCommMonoid M] [Module R M] {m : ℕ}
    (α : G →* ((Fin m → A) →ₗ[R] (Fin m → A))) (ρ : G →* (M →ₗ[R] M))
    (g h : G) (Φ : (Fin m → A) → M) :
    zeroFiberEval R A M m (fun x ↦ ρ g (Φ ((α h) x))) =
      ρ g (zeroFiberEval R A M m Φ) := by simp [zeroFiberEval]

/-- Finitely supported `r`-step Kudla-Rallis Schroedinger mixed space `(Fin r → V) →₀ M₀`
for a dual pair `(U(V), U(W_r))` relative to a rank-`r` isotropic polarization. -/
def SchrodingerMixedStep (V M₀ : Type*) [Zero M₀] (r : ℕ) : Type _ := (Fin r → V) →₀ M₀
/-- Additive commutative monoid structure on `SchrodingerMixedStep V M₀ r`. -/
noncomputable scoped instance instAddCommMonoidSchrodingerMixedStep (V M₀ : Type*)
    [AddCommMonoid M₀] (r : ℕ) : AddCommMonoid (SchrodingerMixedStep V M₀ r) :=
  Finsupp.instAddCommMonoid
/-- `R`-module structure on `SchrodingerMixedStep V M₀ r`. -/
noncomputable scoped instance instModuleSchrodingerMixedStep (R V M₀ : Type*) [Semiring R]
    [AddCommMonoid M₀] [Module R M₀] (r : ℕ) : Module R (SchrodingerMixedStep V M₀ r) :=
  Finsupp.module (Fin r → V) M₀
/-- Point-mass Schroedinger state `δ_X ⊗ v` in `SchrodingerMixedStep V M₀ r`. -/
noncomputable def mixedSingle {V M₀ : Type*} [Zero M₀] {r : ℕ} (X : Fin r → V) (v : M₀) :
    SchrodingerMixedStep V M₀ r := Finsupp.single X v
/-- Vanishing criterion for point-mass states `mixedSingle X v`. -/
@[scoped simp] theorem mixedSingle_eq_zero_iff {V M₀ : Type*} [AddCommMonoid M₀] {r : ℕ}
    (X : Fin r → V) (v : M₀) : mixedSingle X v = 0 ↔ v = 0 := by
  dsimp [SchrodingerMixedStep, instAddCommMonoidSchrodingerMixedStep, mixedSingle]
  exact Finsupp.single_eq_zero
/-- Scalar multiplication compatibility on point-mass states `mixedSingle X v`. -/
@[scoped simp] theorem smul_mixedSingle {R V M₀ : Type*} [Semiring R] [AddCommMonoid M₀]
    [Module R M₀] {r : ℕ} (c : R) (X : Fin r → V) (v : M₀) :
    c • mixedSingle X v = mixedSingle X (c • v) := Finsupp.smul_single c X v
/-- Linear extension of a family `(Fin r → V) → (M₀ →ₗ[R] N)` to `SchrodingerMixedStep V M₀ r`. -/
noncomputable def mixedLSum {R V M₀ N : Type*} [Semiring R] [AddCommMonoid M₀] [Module R M₀]
    [AddCommMonoid N] [Module R N] {r : ℕ} (f : (Fin r → V) → M₀ →ₗ[R] N) :
    SchrodingerMixedStep V M₀ r →ₗ[R] N :=
  (LinearMap.mk ⟨fun Φ : (Fin r → V) →₀ M₀ ↦ Φ.sum fun X v ↦ f X v,
      fun _ _ ↦ Finsupp.sum_add_index' (fun _ ↦ map_zero _) (fun _ ↦ map_add _)⟩
    fun c Φ ↦ by
      dsimp only
      rw [Finsupp.sum_smul_index' (fun _ ↦ map_zero _), Finsupp.smul_sum]
      exact Finset.sum_congr rfl fun X _ ↦ map_smul (f X) c (Φ X) :
    ((Fin r → V) →₀ M₀) →ₗ[R] N)
/-- Evaluation of `mixedLSum f` on a point-mass state `mixedSingle X v`. -/
@[scoped simp] theorem mixedLSum_single {R V M₀ N : Type*} [Semiring R] [AddCommMonoid M₀]
    [Module R M₀] [AddCommMonoid N] [Module R N] {r : ℕ} (f : (Fin r → V) → M₀ →ₗ[R] N)
    (X : Fin r → V) (v : M₀) : mixedLSum f (mixedSingle X v) = f X v := by
  change Finsupp.sum (Finsupp.single X v) (fun Y w ↦ f Y w) = f X v
  exact Finsupp.sum_single_index (map_zero (f X))
/-- Extensionality of linear maps out of `SchrodingerMixedStep V M₀ r` on point-mass states. -/
theorem mixedHom_ext {R V M₀ N : Type*} [Semiring R] [AddCommMonoid M₀] [Module R M₀]
    [AddCommMonoid N] [Module R N] {r : ℕ} {f g : SchrodingerMixedStep V M₀ r →ₗ[R] N}
    (h : ∀ (X : Fin r → V) (v : M₀), f (mixedSingle X v) = g (mixedSingle X v)) : f = g := by
  dsimp [SchrodingerMixedStep, instAddCommMonoidSchrodingerMixedStep,
    instModuleSchrodingerMixedStep, mixedSingle] at *
  exact Finsupp.lhom_ext' fun X ↦ LinearMap.ext fun v ↦ h X v
/-- Diagonal `G`-action on `r`-tuples of polarization vectors `Fin r → V`. -/
def configAct {G R V : Type*} [Monoid G] [Semiring R] [AddCommMonoid V] [Module R V]
    (α : G →* (V →ₗ[R] V)) (r : ℕ) (g : G) (X : Fin r → V) : Fin r → V := fun j ↦ α g (X j)
/-- Coordinate evaluation of `configAct`. -/
@[scoped simp] theorem configAct_apply {G R V : Type*} [Monoid G] [Semiring R]
    [AddCommMonoid V] [Module R V] (α : G →* (V →ₗ[R] V)) (r : ℕ) (g : G)
    (X : Fin r → V) (j : Fin r) : configAct α r g X j = α g (X j) := rfl
/-- Identity law for `configAct`. -/
@[scoped simp] theorem configAct_one {G R V : Type*} [Monoid G] [Semiring R]
    [AddCommMonoid V] [Module R V] (α : G →* (V →ₗ[R] V)) (r : ℕ) (X : Fin r → V) :
    configAct α r 1 X = X := funext fun j ↦ by simp [configAct]
/-- Composition law for `configAct`. -/
@[scoped simp] theorem configAct_mul {G R V : Type*} [Monoid G] [Semiring R]
    [AddCommMonoid V] [Module R V] (α : G →* (V →ₗ[R] V)) (r : ℕ) (g₁ g₂ : G) (X : Fin r → V) :
    configAct α r (g₁ * g₂) X = configAct α r g₁ (configAct α r g₂ X) :=
  funext fun j ↦ by simp [configAct]
/-- `configAct` preserves the zero configuration `0 : Fin r → V`. -/
@[scoped simp] theorem configAct_zero {G R V : Type*} [Monoid G] [Semiring R]
    [AddCommMonoid V] [Module R V] (α : G →* (V →ₗ[R] V)) (r : ℕ) (g : G) :
    configAct α r g 0 = 0 := funext fun j ↦ by simp [configAct]
/-- `configAct α r g` is injective for every `g : G`. -/
theorem configAct_injective {G R V : Type*} [Group G] [Semiring R] [AddCommMonoid V] [Module R V]
    (α : G →* (V →ₗ[R] V)) (r : ℕ) (g : G) :
    Function.Injective (configAct α r g) := fun X Y hXY ↦ by
  simpa [← configAct_mul] using congrArg (configAct α r g⁻¹) hXY

/-- Linear `G`-action on `SchrodingerMixedStep V M₀ r` induced by `α` on `V` and `ρ₀` on `M₀`. -/
noncomputable def mixedWeilRep {G R V M₀ : Type*} [Group G] [Semiring R]
    [AddCommMonoid V] [Module R V] [AddCommMonoid M₀] [Module R M₀]
    (α : G →* (V →ₗ[R] V)) (ρ₀ : G →* (M₀ →ₗ[R] M₀)) (r : ℕ) :
    G →* (SchrodingerMixedStep V M₀ r →ₗ[R] SchrodingerMixedStep V M₀ r) where
  toFun g := (Finsupp.lmapDomain M₀ R (configAct α r g)).comp (Finsupp.mapRange.linearMap (ρ₀ g))
  map_one' := Finsupp.lhom_ext' fun X ↦ LinearMap.ext fun v ↦ by
    change Finsupp.mapDomain (configAct α r 1) (Finsupp.mapRange (ρ₀ 1) (map_zero _)
      (Finsupp.single X v)) = Finsupp.single X v
    rw [Finsupp.mapRange_single, Finsupp.mapDomain_single, configAct_one, map_one]
    rfl
  map_mul' g₁ g₂ := Finsupp.lhom_ext' fun X ↦ LinearMap.ext fun v ↦ by
    change Finsupp.mapDomain (configAct α r (g₁ * g₂))
        (Finsupp.mapRange (ρ₀ (g₁ * g₂)) (map_zero _) (Finsupp.single X v)) =
      Finsupp.mapDomain (configAct α r g₁) (Finsupp.mapRange (ρ₀ g₁) (map_zero _)
        (Finsupp.mapDomain (configAct α r g₂) (Finsupp.mapRange (ρ₀ g₂) (map_zero _)
          (Finsupp.single X v))))
    rw [Finsupp.mapRange_single, Finsupp.mapDomain_single, Finsupp.mapRange_single,
      Finsupp.mapDomain_single, Finsupp.mapRange_single, Finsupp.mapDomain_single,
      configAct_mul, map_mul]
    rfl

/-- Action of `mixedWeilRep` on a point-mass state `mixedSingle X v`. -/
@[scoped simp] theorem mixedWeilRep_single {G R V M₀ : Type*} [Group G] [Semiring R]
    [AddCommMonoid V] [Module R V] [AddCommMonoid M₀] [Module R M₀]
    (α : G →* (V →ₗ[R] V)) (ρ₀ : G →* (M₀ →ₗ[R] M₀)) (r : ℕ)
    (g : G) (X : Fin r → V) (v : M₀) :
    mixedWeilRep α ρ₀ r g (mixedSingle X v) =
      mixedSingle (configAct α r g X) (ρ₀ g v) := by
  change Finsupp.mapDomain (configAct α r g)
      (Finsupp.mapRange (ρ₀ g) (map_zero _) (Finsupp.single X v)) =
    Finsupp.single (configAct α r g X) (ρ₀ g v)
  rw [Finsupp.mapRange_single, Finsupp.mapDomain_single]
/-- Zero-padded configuration embedding `(Fin r₀ → V) → (Fin r → V)`. -/
def padConfig {V : Type*} [Zero V] (r₀ r : ℕ) (X : Fin r₀ → V) : Fin r → V :=
  fun i ↦ if h : (i : ℕ) < r₀ then X ⟨i, h⟩ else 0
/-- At `r₀ = r`, `padConfig` is the identity. -/
@[scoped simp] theorem padConfig_self {V : Type*} [Zero V] (r : ℕ) (X : Fin r → V) :
    padConfig r r X = X := funext fun i ↦ by simp [padConfig, i.isLt]
/-- `padConfig` composes transitively when `r₀ ≤ r₁` for any target index `r₂`. -/
theorem padConfig_comp {V : Type*} [Zero V] {r₀ r₁ r₂ : ℕ} (h₁ : r₀ ≤ r₁) (X : Fin r₀ → V) :
    padConfig r₁ r₂ (padConfig r₀ r₁ X) = padConfig r₀ r₂ X := by
  ext i
  simp only [padConfig]
  by_cases hi : (i : ℕ) < r₀
  · simp [hi, show (i : ℕ) < r₁ by omega]
  · by_cases hi₁ : (i : ℕ) < r₁
    · simp [hi, hi₁]
    · simp [hi, hi₁]
/-- `padConfig r₀ r` is injective whenever `r₀ ≤ r`. -/
theorem padConfig_injective {V : Type*} [Zero V] {r₀ r : ℕ} (hr : r₀ ≤ r) :
    Function.Injective (padConfig (V := V) r₀ r) := by
  intro X Y hXY
  ext j
  have hj : (j : ℕ) < r := by omega
  simpa [padConfig, j.isLt] using congr_fun hXY ⟨j, hj⟩
/-- `padConfig r₀ r` commutes with the diagonal `G`-action `configAct` because `α g 0 = 0`. -/
theorem configAct_padConfig {G R V : Type*} [Monoid G] [Semiring R]
    [AddCommMonoid V] [Module R V] (α : G →* (V →ₗ[R] V)) (r₀ r : ℕ) (g : G)
    (X : Fin r₀ → V) :
    configAct α r g (padConfig r₀ r X) = padConfig r₀ r (configAct α r₀ g X) := by
  ext i
  simp only [configAct, padConfig]
  split_ifs with hi
  · rfl
  · exact map_zero (α g)
section MixedTowerProj
variable (R V M₀ : Type*) [Semiring R] [Zero V] [AddCommMonoid M₀] [Module R M₀]
/-- Multi-step Kudla-Rallis zero-evaluation projection `Ω_r →ₗ[R] Ω_{r₀}` (`r₀ ≤ r`)
restricting Schroedinger states to the zero fiber `X_j = 0` for `r₀ ≤ j < r`. -/
noncomputable def mixedTowerProj {r₀ r : ℕ} (hr : r₀ ≤ r) :
    SchrodingerMixedStep V M₀ r →ₗ[R] SchrodingerMixedStep V M₀ r₀ :=
  Finsupp.lcomapDomain (padConfig r₀ r) (padConfig_injective hr)
/-- Multi-step zero-extension right-inverse section `Ω_{r₀} →ₗ[R] Ω_r`. -/
noncomputable def mixedTowerSection (r₀ r : ℕ) :
    SchrodingerMixedStep V M₀ r₀ →ₗ[R] SchrodingerMixedStep V M₀ r :=
  Finsupp.lmapDomain M₀ R (padConfig r₀ r)
/-- Single-step zero-evaluation homomorphism `Ω_{r + 1} →ₗ[R] Ω_r`. -/
noncomputable def mixedStepZeroEval (r : ℕ) :
    SchrodingerMixedStep V M₀ (r + 1) →ₗ[R] SchrodingerMixedStep V M₀ r :=
  mixedTowerProj R V M₀ (Nat.le_succ r)
/-- Single-step zero-extension section `Ω_r →ₗ[R] Ω_{r + 1}`. -/
noncomputable def mixedStepZeroSection (r : ℕ) :
    SchrodingerMixedStep V M₀ r →ₗ[R] SchrodingerMixedStep V M₀ (r + 1) :=
  mixedTowerSection R V M₀ r (r + 1)
end MixedTowerProj
/-- Evaluating `mixedTowerSection` on a point-mass state pads its configuration by zeros. -/
@[scoped simp] theorem mixedTowerSection_single {R V M₀ : Type*} [Semiring R] [Zero V]
    [AddCommMonoid M₀] [Module R M₀] (r₀ r : ℕ) (X : Fin r₀ → V) (v : M₀) :
    mixedTowerSection R V M₀ r₀ r (mixedSingle X v) = mixedSingle (padConfig r₀ r X) v := by
  change Finsupp.mapDomain (padConfig r₀ r) (Finsupp.single X v) =
    Finsupp.single (padConfig r₀ r X) v
  exact Finsupp.mapDomain_single
/-- Evaluating `mixedTowerProj hr` on a zero-padded point-mass state recovers `mixedSingle X v`. -/
@[scoped simp] theorem mixedTowerProj_single_padConfig {R V M₀ : Type*} [Semiring R] [Zero V]
    [AddCommMonoid M₀] [Module R M₀] {r₀ r : ℕ} (hr : r₀ ≤ r) (X : Fin r₀ → V) (v : M₀) :
    mixedTowerProj R V M₀ hr (mixedSingle (padConfig r₀ r X) v) = mixedSingle X v := by
  change (Finsupp.lcomapDomain (padConfig r₀ r) (padConfig_injective hr))
      (Finsupp.single (padConfig r₀ r X) v) = Finsupp.single X v
  ext Z
  rw [Finsupp.lcomapDomain_apply, Finsupp.comapDomain_apply]
  by_cases hXZ : X = Z
  · subst hXZ
    simp
  · have hpad : padConfig r₀ r X ≠ padConfig r₀ r Z := fun h ↦ hXZ (padConfig_injective hr h)
    simp [hXZ, hpad]
/-- `mixedTowerProj hr` vanishes on any point-mass state outside `Set.range (padConfig r₀ r)`. -/
theorem mixedTowerProj_single_of_not_mem {R V M₀ : Type*} [Semiring R] [Zero V]
    [AddCommMonoid M₀] [Module R M₀] {r₀ r : ℕ} (hr : r₀ ≤ r) {Y : Fin r → V}
    (hY : Y ∉ Set.range (padConfig r₀ r)) (v : M₀) :
    mixedTowerProj R V M₀ hr (mixedSingle Y v) = 0 := by
  change (Finsupp.lcomapDomain (padConfig r₀ r) (padConfig_injective hr))
      (Finsupp.single Y v) = (0 : (Fin r₀ → V) →₀ M₀)
  ext X
  rw [Finsupp.lcomapDomain_apply, Finsupp.comapDomain_apply, Finsupp.coe_zero, Pi.zero_apply]
  exact Finsupp.single_eq_of_ne fun h ↦ hY ⟨X, h⟩
section MixedTowerProjLaws
variable (R V M₀ : Type*) [Semiring R] [Zero V] [AddCommMonoid M₀] [Module R M₀]
/-- At `r₀ = r`, `mixedTowerProj` is the identity linear map. -/
@[scoped simp] theorem mixedTowerProj_self {r : ℕ} (hr : r ≤ r) :
    mixedTowerProj R V M₀ hr = LinearMap.id := by
  refine mixedHom_ext fun X v ↦ ?_
  simp only [LinearMap.id_apply]
  have hX : X = padConfig r r X := (padConfig_self r X).symm
  conv_lhs => rw [hX]
  exact mixedTowerProj_single_padConfig hr X v
/-- Functorial composition of `mixedTowerProj` across `r₀ ≤ r₁ ≤ r₂`. -/
theorem mixedTowerProj_comp {r₀ r₁ r₂ : ℕ} (h₁ : r₀ ≤ r₁) (h₂ : r₁ ≤ r₂) :
    (mixedTowerProj R V M₀ h₁).comp (mixedTowerProj R V M₀ h₂) =
      mixedTowerProj R V M₀ (h₁.trans h₂) := by
  refine LinearMap.ext fun (Φ : (Fin r₂ → V) →₀ M₀) ↦ ?_
  change Finsupp.comapDomain (padConfig r₀ r₁)
      (Finsupp.comapDomain (padConfig r₁ r₂) Φ (padConfig_injective h₂).injOn)
      (padConfig_injective h₁).injOn =
    Finsupp.comapDomain (padConfig r₀ r₂) Φ (padConfig_injective (h₁.trans h₂)).injOn
  ext X
  simp [padConfig_comp h₁]
/-- `mixedTowerSection r₀ r` is an exact right inverse to `mixedTowerProj hr`. -/
@[scoped simp] theorem mixedTowerProj_comp_mixedTowerSection {r₀ r : ℕ} (hr : r₀ ≤ r) :
    (mixedTowerProj R V M₀ hr).comp (mixedTowerSection R V M₀ r₀ r) = LinearMap.id :=
  mixedHom_ext fun X v ↦ by simp
/-- `mixedStepZeroSection r` is a right inverse to `mixedStepZeroEval r`. -/
@[scoped simp] theorem mixedStepZeroEval_comp_zeroSection (r : ℕ) :
    (mixedStepZeroEval R V M₀ r).comp (mixedStepZeroSection R V M₀ r) = LinearMap.id :=
  mixedTowerProj_comp_mixedTowerSection R V M₀ (Nat.le_succ r)
/-- Surjectivity of `mixedTowerProj hr : Ω_r ↠ Ω_{r₀}` for all `r₀ ≤ r`. -/
theorem mixedTowerProj_surjective {r₀ r : ℕ} (hr : r₀ ≤ r) :
    Function.Surjective (mixedTowerProj R V M₀ hr) := fun Ψ ↦
  ⟨mixedTowerSection R V M₀ r₀ r Ψ,
    LinearMap.congr_fun (mixedTowerProj_comp_mixedTowerSection R V M₀ hr) Ψ⟩
/-- Surjectivity of the single-step zero-evaluation map `mixedStepZeroEval r : Ω_{r+1} ↠ Ω_r`. -/
theorem mixedStepZeroEval_surjective (r : ℕ) :
    Function.Surjective (mixedStepZeroEval R V M₀ r) :=
  mixedTowerProj_surjective R V M₀ (Nat.le_succ r)
end MixedTowerProjLaws
/-- `G`-equivariance of `mixedTowerProj hr : Ω_r →ₗ[R] Ω_{r₀}` for every `r₀ ≤ r`. -/
theorem mixedTowerProj_intertwines {G R V M₀ : Type*} [Group G] [Semiring R]
    [AddCommMonoid V] [Module R V] [AddCommMonoid M₀] [Module R M₀]
    (α : G →* (V →ₗ[R] V)) (ρ₀ : G →* (M₀ →ₗ[R] M₀)) {r₀ r : ℕ} (hr : r₀ ≤ r) (g : G) :
    (mixedTowerProj R V M₀ hr).comp (mixedWeilRep α ρ₀ r g) =
      (mixedWeilRep α ρ₀ r₀ g).comp (mixedTowerProj R V M₀ hr) := by
  refine mixedHom_ext fun Y v ↦ ?_
  simp only [LinearMap.comp_apply, mixedWeilRep_single]
  by_cases hY : Y ∈ Set.range (padConfig r₀ r)
  · rcases hY with ⟨X, rfl⟩
    rw [configAct_padConfig, mixedTowerProj_single_padConfig,
      mixedTowerProj_single_padConfig, mixedWeilRep_single]
  · have hgY : configAct α r g Y ∉ Set.range (padConfig r₀ r) := by
      rintro ⟨Z, hZ⟩
      refine hY ⟨configAct α r₀ g⁻¹ Z, ?_⟩
      calc
        padConfig r₀ r (configAct α r₀ g⁻¹ Z)
            = configAct α r g⁻¹ (padConfig r₀ r Z) := (configAct_padConfig α r₀ r g⁻¹ Z).symm
        _ = configAct α r g⁻¹ (configAct α r g Y) := by rw [hZ]
        _ = Y := by rw [← configAct_mul, inv_mul_cancel, configAct_one]
    rw [mixedTowerProj_single_of_not_mem hr hgY,
      mixedTowerProj_single_of_not_mem hr hY, map_zero]

/-- `G`-equivariance of the single-step zero-evaluation map `mixedStepZeroEval r`. -/
theorem mixedStepZeroEval_intertwines {G R V M₀ : Type*} [Group G] [Semiring R]
    [AddCommMonoid V] [Module R V] [AddCommMonoid M₀] [Module R M₀]
    (α : G →* (V →ₗ[R] V)) (ρ₀ : G →* (M₀ →ₗ[R] M₀)) (r : ℕ) (g : G) :
    (mixedStepZeroEval R V M₀ r).comp (mixedWeilRep α ρ₀ (r + 1) g) =
      (mixedWeilRep α ρ₀ r g).comp (mixedStepZeroEval R V M₀ r) :=
  mixedTowerProj_intertwines α ρ₀ (Nat.le_succ r) g

/-! ### Rallis's Witt-tower persistence theorem and first-occurrence index -/

/-- `T : M →ₗ[R] N` is a `G`-equivariant intertwiner from `σ` to `π`. -/
def IsGroupIntertwiner {G R M N : Type*} [Monoid G] [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (σ : G →* (M →ₗ[R] M)) (π : G →* (N →ₗ[R] N)) (T : M →ₗ[R] N) : Prop :=
  ∀ g : G, T.comp (σ g) = (π g).comp T

/-- Simp unfolding of `IsGroupIntertwiner`. -/
@[scoped simp]
theorem isGroupIntertwiner_iff {G R M N : Type*} [Monoid G] [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (σ : G →* (M →ₗ[R] M)) (π : G →* (N →ₗ[R] N)) (T : M →ₗ[R] N) :
    IsGroupIntertwiner σ π T ↔ ∀ g : G, T.comp (σ g) = (π g).comp T := Iff.rfl

/-- Composition of `G`-intertwiners is a `G`-intertwiner. -/
theorem IsGroupIntertwiner.comp {G R M₁ M₂ M₃ : Type*} [Monoid G] [Semiring R]
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    [AddCommMonoid M₃] [Module R M₃]
    {σ₁ : G →* (M₁ →ₗ[R] M₁)} {σ₂ : G →* (M₂ →ₗ[R] M₂)} {σ₃ : G →* (M₃ →ₗ[R] M₃)}
    {T : M₂ →ₗ[R] M₃} {p : M₁ →ₗ[R] M₂}
    (hT : IsGroupIntertwiner σ₂ σ₃ T) (hp : IsGroupIntertwiner σ₁ σ₂ p) :
    IsGroupIntertwiner σ₁ σ₃ (T.comp p) := by
  intro g
  rw [LinearMap.comp_assoc, hp g, ← LinearMap.comp_assoc, hT g, LinearMap.comp_assoc]

/-- Existence of a nonzero `G`-equivariant intertwiner `M →ₗ[R] N`. -/
def HasNonzeroIntertwiner {G R M N : Type*} [Monoid G] [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (σ : G →* (M →ₗ[R] M)) (π : G →* (N →ₗ[R] N)) : Prop :=
  ∃ T : M →ₗ[R] N, IsGroupIntertwiner σ π T ∧ T ≠ 0

/-- Precomposing with a surjective linear map preserves nonvanishing and injects `Hom`. -/
theorem pullback_surjective_injective {R M₁ M₂ N : Type*} [Semiring R]
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    [AddCommMonoid N] [Module R N] {p : M₁ →ₗ[R] M₂} (hp : Function.Surjective p) :
    Function.Injective (fun T : M₂ →ₗ[R] N ↦ T.comp p) := by
  intro T₁ T₂ hcomp
  ext y
  obtain ⟨x, rfl⟩ := hp y
  exact LinearMap.congr_fun hcomp x

/-- Any surjective `G`-intertwiner `p : M₁ ↠ M₂` transfers nonzero intertwiners from `M₂` to
`M₁`. -/
theorem HasNonzeroIntertwiner.of_surjective {G R M₁ M₂ N : Type*}
    [Monoid G] [Semiring R]
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    [AddCommMonoid N] [Module R N]
    {σ₁ : G →* (M₁ →ₗ[R] M₁)} {σ₂ : G →* (M₂ →ₗ[R] M₂)} {π : G →* (N →ₗ[R] N)}
    {p : M₁ →ₗ[R] M₂} (hp_int : IsGroupIntertwiner σ₁ σ₂ p) (hp_surj : Function.Surjective p)
    (h : HasNonzeroIntertwiner σ₂ π) : HasNonzeroIntertwiner σ₁ π := by
  rcases h with ⟨T, hT_int, hT_ne⟩
  refine ⟨T.comp p, hT_int.comp hp_int, fun hzero ↦ hT_ne ?_⟩
  exact pullback_surjective_injective hp_surj (hzero.trans (LinearMap.zero_comp p).symm)

/-- Pullback along `mixedTowerProj hr` injects `G`-intertwiners `Ω_{r₀} →ₗ[R] N` into
`Ω_r →ₗ[R] N` for all `r₀ ≤ r`. -/
theorem pullback_mixedTowerProj_injective {R V M₀ N : Type*} [Semiring R]
    [Zero V] [AddCommMonoid M₀] [Module R M₀] [AddCommMonoid N] [Module R N]
    {r₀ r : ℕ} (hr : r₀ ≤ r) :
    Function.Injective
      (fun T : SchrodingerMixedStep V M₀ r₀ →ₗ[R] N ↦ T.comp (mixedTowerProj R V M₀ hr)) :=
  pullback_surjective_injective (mixedTowerProj_surjective R V M₀ hr)

section RallisPersistence

variable {G R V M₀ N : Type*} [Group G] [Semiring R] [AddCommMonoid V] [Module R V]
  [AddCommMonoid M₀] [Module R M₀] [AddCommMonoid N] [Module R N]

/-- Nonzero full theta lift predicate at Witt index `r`: `Hom_G(Ω_r, π) ≠ 0`. -/
def HasNonzeroThetaLift (α : G →* (V →ₗ[R] V)) (ρ₀ : G →* (M₀ →ₗ[R] M₀))
    (π : G →* (N →ₗ[R] N)) (r : ℕ) : Prop :=
  HasNonzeroIntertwiner (mixedWeilRep α ρ₀ r) π

/-- Simp unfolding of `HasNonzeroThetaLift`. -/
@[scoped simp] theorem hasNonzeroThetaLift_iff (α : G →* (V →ₗ[R] V))
    (ρ₀ : G →* (M₀ →ₗ[R] M₀)) (π : G →* (N →ₗ[R] N)) (r : ℕ) :
    HasNonzeroThetaLift α ρ₀ π r ↔ HasNonzeroIntertwiner (mixedWeilRep α ρ₀ r) π := Iff.rfl

/-- **Rallis's Witt-Tower Persistence Theorem** (Rallis 1984, Theorem II.1.1):
if `π` has a nonzero theta lift at Witt index `r₀`, then `π` has a nonzero theta lift at
every higher Witt index `r ≥ r₀`. -/
theorem rallis_wittTower_persistence (α : G →* (V →ₗ[R] V)) (ρ₀ : G →* (M₀ →ₗ[R] M₀))
    (π : G →* (N →ₗ[R] N)) {r₀ r : ℕ} (hr : r₀ ≤ r)
    (h_lift : HasNonzeroThetaLift α ρ₀ π r₀) : HasNonzeroThetaLift α ρ₀ π r :=
  HasNonzeroIntertwiner.of_surjective
    (mixedTowerProj_intertwines α ρ₀ hr) (mixedTowerProj_surjective R V M₀ hr) h_lift

/-- **First-occurrence Witt index** `r₀(π)` of a representation `π` having a nonzero theta
lift somewhere in the Witt tower (`h_occ : ∃ r, HasNonzeroThetaLift α ρ₀ π r`). -/
noncomputable def firstOccurrenceIndex (α : G →* (V →ₗ[R] V)) (ρ₀ : G →* (M₀ →ₗ[R] M₀))
    (π : G →* (N →ₗ[R] N)) (h_occ : ∃ r, HasNonzeroThetaLift α ρ₀ π r) : ℕ :=
  @Nat.find (fun r ↦ HasNonzeroThetaLift α ρ₀ π r)
    (fun r ↦ Classical.propDecidable (HasNonzeroThetaLift α ρ₀ π r)) h_occ

/-- **First-occurrence target dimension** `m(π, W₀) = d₀ + 2 * r₀(π)` in a Witt tower whose
anisotropic kernel has dimension `d₀`. -/
noncomputable def firstOccurrenceDim (d₀ : ℕ) (α : G →* (V →ₗ[R] V))
    (ρ₀ : G →* (M₀ →ₗ[R] M₀)) (π : G →* (N →ₗ[R] N))
    (h_occ : ∃ r, HasNonzeroThetaLift α ρ₀ π r) : ℕ :=
  d₀ + 2 * firstOccurrenceIndex α ρ₀ π h_occ

/-- Simp unfolding of `firstOccurrenceDim`. -/
@[scoped simp] theorem firstOccurrenceDim_def (d₀ : ℕ) (α : G →* (V →ₗ[R] V))
    (ρ₀ : G →* (M₀ →ₗ[R] M₀)) (π : G →* (N →ₗ[R] N))
    (h_occ : ∃ r, HasNonzeroThetaLift α ρ₀ π r) :
    firstOccurrenceDim d₀ α ρ₀ π h_occ = d₀ + 2 * firstOccurrenceIndex α ρ₀ π h_occ := rfl

/-- The theta lift is nonzero at `firstOccurrenceIndex`. -/
theorem hasThetaLift_firstOccurrenceIndex (α : G →* (V →ₗ[R] V))
    (ρ₀ : G →* (M₀ →ₗ[R] M₀)) (π : G →* (N →ₗ[R] N))
    (h_occ : ∃ r, HasNonzeroThetaLift α ρ₀ π r) :
    HasNonzeroThetaLift α ρ₀ π (firstOccurrenceIndex α ρ₀ π h_occ) :=
  @Nat.find_spec (fun r ↦ HasNonzeroThetaLift α ρ₀ π r)
    (fun r ↦ Classical.propDecidable (HasNonzeroThetaLift α ρ₀ π r)) h_occ

/-- Minimality of `firstOccurrenceIndex`: any nonzero lift index `r` satisfies
`firstOccurrenceIndex ≤ r`. -/
theorem firstOccIndex_le_of_hasThetaLift (α : G →* (V →ₗ[R] V))
    (ρ₀ : G →* (M₀ →ₗ[R] M₀)) (π : G →* (N →ₗ[R] N))
    (h_occ : ∃ r, HasNonzeroThetaLift α ρ₀ π r) {r : ℕ} (hr : HasNonzeroThetaLift α ρ₀ π r) :
    firstOccurrenceIndex α ρ₀ π h_occ ≤ r :=
  @Nat.find_min' (fun n ↦ HasNonzeroThetaLift α ρ₀ π n)
    (fun n ↦ Classical.propDecidable (HasNonzeroThetaLift α ρ₀ π n)) h_occ r hr

/-- **Exact Witt-tower threshold equivalence**: by Rallis persistence, `firstOccurrenceIndex ≤ r`
if and only if `HasNonzeroThetaLift α ρ₀ π r`. -/
theorem firstOccurrenceIndex_le_iff (α : G →* (V →ₗ[R] V)) (ρ₀ : G →* (M₀ →ₗ[R] M₀))
    (π : G →* (N →ₗ[R] N)) (h_occ : ∃ r, HasNonzeroThetaLift α ρ₀ π r) (r : ℕ) :
    firstOccurrenceIndex α ρ₀ π h_occ ≤ r ↔ HasNonzeroThetaLift α ρ₀ π r :=
  ⟨fun hle ↦ rallis_wittTower_persistence α ρ₀ π hle
    (hasThetaLift_firstOccurrenceIndex α ρ₀ π h_occ),
   firstOccIndex_le_of_hasThetaLift α ρ₀ π h_occ⟩

/-- Below `firstOccurrenceIndex`, every theta lift in the tower vanishes. -/
theorem lt_firstOccurrenceIndex_iff (α : G →* (V →ₗ[R] V)) (ρ₀ : G →* (M₀ →ₗ[R] M₀))
    (π : G →* (N →ₗ[R] N)) (h_occ : ∃ r, HasNonzeroThetaLift α ρ₀ π r) (r : ℕ) :
    r < firstOccurrenceIndex α ρ₀ π h_occ ↔ ¬ HasNonzeroThetaLift α ρ₀ π r := by
  rw [← not_le, firstOccurrenceIndex_le_iff]

/-- Unique characterization of `firstOccurrenceIndex = r₀` by nonvanishing at `r₀` and
vanishing for all `r < r₀`. -/
theorem firstOccurrenceIndex_eq_iff (α : G →* (V →ₗ[R] V)) (ρ₀ : G →* (M₀ →ₗ[R] M₀))
    (π : G →* (N →ₗ[R] N)) (h_occ : ∃ r, HasNonzeroThetaLift α ρ₀ π r) (r₀ : ℕ) :
    firstOccurrenceIndex α ρ₀ π h_occ = r₀ ↔
      HasNonzeroThetaLift α ρ₀ π r₀ ∧ ∀ r < r₀, ¬ HasNonzeroThetaLift α ρ₀ π r := by
  constructor
  · rintro rfl
    exact ⟨hasThetaLift_firstOccurrenceIndex α ρ₀ π h_occ,
      fun r hr ↦ (lt_firstOccurrenceIndex_iff α ρ₀ π h_occ r).mp hr⟩
  · rintro ⟨hr₀, hlt⟩
    apply le_antisymm (firstOccIndex_le_of_hasThetaLift α ρ₀ π h_occ hr₀)
    by_contra hnot
    exact hlt (firstOccurrenceIndex α ρ₀ π h_occ) (Nat.lt_of_not_ge hnot)
      (hasThetaLift_firstOccurrenceIndex α ρ₀ π h_occ)

/-- `firstOccurrenceDim` preserves the parity `d₀ % 2` of the anisotropic kernel. -/
@[scoped simp] theorem firstOccurrenceDim_mod_two (d₀ : ℕ) (α : G →* (V →ₗ[R] V))
    (ρ₀ : G →* (M₀ →ₗ[R] M₀)) (π : G →* (N →ₗ[R] N))
    (h_occ : ∃ r, HasNonzeroThetaLift α ρ₀ π r) :
    firstOccurrenceDim d₀ α ρ₀ π h_occ % 2 = d₀ % 2 := by
  rw [firstOccurrenceDim_def]
  omega

/-- Stable-range bound: any lift witness at index `m` bounds `firstOccurrenceDim ≤ d₀ + 2 * m`. -/
theorem firstOccurrenceDim_le_of_lift_at (d₀ : ℕ) (α : G →* (V →ₗ[R] V))
    (ρ₀ : G →* (M₀ →ₗ[R] M₀)) (π : G →* (N →ₗ[R] N))
    (h_occ : ∃ r, HasNonzeroThetaLift α ρ₀ π r) {m : ℕ}
    (hm_lift : HasNonzeroThetaLift α ρ₀ π m) :
    firstOccurrenceDim d₀ α ρ₀ π h_occ ≤ d₀ + 2 * m := by
  have hle := firstOccIndex_le_of_hasThetaLift α ρ₀ π h_occ hm_lift
  rw [firstOccurrenceDim_def]
  omega

end RallisPersistence

/-! ### Unitary group actions, stable-range determinant lift, and sharpness counterexamples -/

/-- Trivial linear representation of `G` on an `R`-module `M`. -/
def trivialLinearRep (G R M : Type*) [Monoid G] [Semiring R] [AddCommMonoid M] [Module R M] :
    G →* (M →ₗ[R] M) := 1

/-- Simp evaluation of `trivialLinearRep`. -/
@[scoped simp] theorem trivialLinearRep_apply {G R M : Type*} [Monoid G] [Semiring R]
    [AddCommMonoid M] [Module R M] (g : G) :
    trivialLinearRep G R M g = LinearMap.id := rfl

/-- Standard `K`-linear representation of `Matrix.unitaryGroup (Fin m) K` on `Fin m → K`. -/
def stdUnitaryRep (m : ℕ) (K : Type*) [CommRing K] [StarRing K] :
    Matrix.unitaryGroup (Fin m) K →* ((Fin m → K) →ₗ[K] (Fin m → K)) where
  toFun g := Matrix.mulVecLin g.1
  map_one' := LinearMap.ext fun v ↦ by simp
  map_mul' g₁ g₂ := LinearMap.ext fun v ↦ by
    change (g₁.1 * g₂.1).mulVec v = g₁.1.mulVec (g₂.1.mulVec v)
    rw [Matrix.mulVec_mulVec]

/-- Simp evaluation of `stdUnitaryRep`. -/
@[scoped simp] theorem stdUnitaryRep_apply {m : ℕ} {K : Type*} [CommRing K] [StarRing K]
    (g : Matrix.unitaryGroup (Fin m) K) :
    stdUnitaryRep m K g = Matrix.mulVecLin g.1 := rfl

/-- Determinant `1`-dimensional representation of `Matrix.unitaryGroup (Fin m) K` on `K`. -/
def detUnitaryRep (m : ℕ) (K : Type*) [CommRing K] [StarRing K] :
    Matrix.unitaryGroup (Fin m) K →* (K →ₗ[K] K) where
  toFun g := LinearMap.mulLeft K g.1.det
  map_one' := LinearMap.ext fun x ↦ by simp
  map_mul' g₁ g₂ := LinearMap.ext fun x ↦ by
    change (g₁.1 * g₂.1).det * x = g₁.1.det * (g₂.1.det * x)
    rw [Matrix.det_mul, mul_assoc]

/-- Simp evaluation of `detUnitaryRep`. -/
@[scoped simp] theorem detUnitaryRep_apply {m : ℕ} {K : Type*} [CommRing K] [StarRing K]
    (g : Matrix.unitaryGroup (Fin m) K) (x : K) :
    detUnitaryRep m K g x = g.1.det * x := rfl

/-- The trivial representation on `R` occurs at `r = 0` over any `[Semiring R] [Nontrivial R]`. -/
theorem hasThetaLift_trivialLinearRep_zero {G R V : Type*} [Group G] [Semiring R]
    [Nontrivial R] [AddCommMonoid V] [Module R V] (α : G →* (V →ₗ[R] V)) :
    HasNonzeroThetaLift α (trivialLinearRep G R R) (trivialLinearRep G R R) 0 := by
  refine ⟨mixedLSum fun _ ↦ LinearMap.id,
    fun g ↦ mixedHom_ext fun X c ↦ by simp, fun hzero ↦ ?_⟩
  have hval := LinearMap.congr_fun hzero (mixedSingle 0 (1 : R))
  simp at hval
/-- Hence `firstOccurrenceIndex = 0` for the trivial representation. -/
theorem firstOccIndex_trivialLinearRep_zero {G R V : Type*} [Group G] [Semiring R]
    [Nontrivial R] [AddCommMonoid V] [Module R V] (α : G →* (V →ₗ[R] V)) :
    firstOccurrenceIndex α (trivialLinearRep G R R) (trivialLinearRep G R R)
      ⟨0, hasThetaLift_trivialLinearRep_zero α⟩ = 0 := by
  rw [firstOccurrenceIndex_eq_iff]
  exact ⟨hasThetaLift_trivialLinearRep_zero α, fun r hr ↦ by omega⟩
/-- Stable-range witness at `r = m`: `detUnitaryRep m K` has a nonzero theta lift at `r = m`
via the `m × m` frame determinant functional. -/
theorem hasThetaLift_detUnitaryRep_at_rank (m : ℕ) (K : Type*) [CommRing K]
    [StarRing K] [Nontrivial K] :
    HasNonzeroThetaLift (stdUnitaryRep m K)
      (trivialLinearRep (Matrix.unitaryGroup (Fin m) K) K K) (detUnitaryRep m K) m := by
  let frameMat (X : Fin m → Fin m → K) : Matrix (Fin m) (Fin m) K := Matrix.of fun i j ↦ X j i
  let T : SchrodingerMixedStep (Fin m → K) K m →ₗ[K] K :=
    mixedLSum fun X ↦ LinearMap.mulRight K (frameMat X).det
  refine ⟨T, fun g ↦ mixedHom_ext fun X c ↦ ?_, fun hzero ↦ ?_⟩
  · have hmat : frameMat (configAct (stdUnitaryRep m K) m g X) = g.1 * frameMat X :=
      Matrix.ext fun i j ↦ by
        simp [frameMat, configAct, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    simp [T, detUnitaryRep, hmat, Matrix.det_mul, mul_assoc, mul_left_comm]
  · let stdFrame : Fin m → Fin m → K := fun j i ↦ (1 : Matrix (Fin m) (Fin m) K) i j
    have hmat_id : frameMat stdFrame = 1 := Matrix.ext fun i j ↦ rfl
    have hval := LinearMap.congr_fun hzero (mixedSingle stdFrame (1 : K))
    simp [T, hmat_id] at hval
/-- For `Invertible (2 : K)`, the standard representation `stdUnitaryRep m K` has NO nonzero
theta lift at `r = 0` because `-I_m ∈ U(m, K)` acts trivially on `Ω_0` and by `-1` on `K^m`. -/
theorem not_hasThetaLift_stdUnitaryRep_zero (m : ℕ) (K : Type*)
    [CommRing K] [StarRing K] [Invertible (2 : K)] :
    ¬ HasNonzeroThetaLift (stdUnitaryRep m K)
        (trivialLinearRep (Matrix.unitaryGroup (Fin m) K) K K) (stdUnitaryRep m K) 0 := by
  rintro ⟨T, hT_int, hT_ne⟩
  apply hT_ne
  have hneg_mem : (-1 : Matrix (Fin m) (Fin m) K) ∈ Matrix.unitaryGroup (Fin m) K := by
    rw [Matrix.mem_unitaryGroup_iff]
    simp
  let negOneU : Matrix.unitaryGroup (Fin m) K := ⟨-1, hneg_mem⟩
  refine mixedHom_ext fun X c ↦ ?_
  have hX : configAct (stdUnitaryRep m K) 0 negOneU X = X := Subsingleton.elim _ _
  have heq := LinearMap.congr_fun (hT_int negOneU) (mixedSingle X c)
  simp only [LinearMap.comp_apply, mixedWeilRep_single, trivialLinearRep_apply,
    LinearMap.id_apply, hX, stdUnitaryRep_apply] at heq
  have hneg_vec : Matrix.mulVecLin (-1 : Matrix (Fin m) (Fin m) K) (T (mixedSingle X c)) =
      -T (mixedSingle X c) := funext fun j ↦ by simp
  rw [hneg_vec] at heq
  ext i
  have hi : T (mixedSingle X c) i = -T (mixedSingle X c) i := congr_fun heq i
  have htwo : (2 : K) * T (mixedSingle X c) i = 0 :=
    (two_mul (T (mixedSingle X c) i)).trans
      ((congrArg (· + T (mixedSingle X c) i) hi).trans (neg_add_cancel _))
  simpa [← mul_assoc] using congrArg ((⅟(2 : K)) * ·) htwo
/-- For `m ≥ 2` and `[Nontrivial K]`, `stdUnitaryRep m K` has a nonzero theta lift at `r = 1`. -/
theorem hasNonzeroThetaLift_stdUnitaryRep_one {m : ℕ} (hm : 2 ≤ m) (K : Type*)
    [CommRing K] [StarRing K] [Nontrivial K] :
    HasNonzeroThetaLift (stdUnitaryRep m K)
      (trivialLinearRep (Matrix.unitaryGroup (Fin m) K) K K) (stdUnitaryRep m K) 1 := by
  let T : SchrodingerMixedStep (Fin m → K) K 1 →ₗ[K] (Fin m → K) :=
    mixedLSum fun X ↦ LinearMap.toSpanSingleton K (Fin m → K) (X 0)
  refine ⟨T, fun g ↦ mixedHom_ext fun X c ↦ ?_, fun hzero ↦ ?_⟩
  · ext i
    simp [T, configAct]
  · let e0 : Fin m := ⟨0, by omega⟩
    let v0 : Fin m → K := fun idx ↦ if idx = e0 then 1 else 0
    have hval := LinearMap.congr_fun hzero (mixedSingle (fun _ ↦ v0) (1 : K))
    have hcoord := congr_fun hval e0
    simp [T, v0] at hcoord
/-- Sharpness at `r = 0` vs `r = 1`: for every `m ≥ 2` over `[CommRing K] [StarRing K]
[Nontrivial K] [Invertible (2 : K)]`, `stdUnitaryRep m K` has `firstOccurrenceIndex = 1`. -/
theorem firstOccIndex_stdUnitaryRep_eq_one {m : ℕ} (hm : 2 ≤ m) (K : Type*)
    [CommRing K] [StarRing K] [Nontrivial K] [Invertible (2 : K)] :
    firstOccurrenceIndex (stdUnitaryRep m K)
      (trivialLinearRep (Matrix.unitaryGroup (Fin m) K) K K) (stdUnitaryRep m K)
      ⟨1, hasNonzeroThetaLift_stdUnitaryRep_one hm K⟩ = 1 := by
  rw [firstOccurrenceIndex_eq_iff]
  refine ⟨hasNonzeroThetaLift_stdUnitaryRep_one hm K, fun r hr ↦ ?_⟩
  obtain rfl : r = 0 := by omega
  exact not_hasThetaLift_stdUnitaryRep_zero m K
/-- Closed rank-`2` ground witness of `IsGroupIntertwiner` via `mixedStepZeroEval` over `ℚ`. -/
theorem isGroupIntertwiner_mixedStep_rat_two :
    IsGroupIntertwiner
      (mixedWeilRep (stdUnitaryRep 2 ℚ) (trivialLinearRep (Matrix.unitaryGroup (Fin 2) ℚ) ℚ ℚ) 2)
      (mixedWeilRep (stdUnitaryRep 2 ℚ) (trivialLinearRep (Matrix.unitaryGroup (Fin 2) ℚ) ℚ ℚ) 1)
      (mixedStepZeroEval ℚ (Fin 2 → ℚ) ℚ 1) :=
  mixedStepZeroEval_intertwines (stdUnitaryRep 2 ℚ)
    (trivialLinearRep (Matrix.unitaryGroup (Fin 2) ℚ) ℚ ℚ) 1
/-- Closed rank-`3` ground witness of `IsGroupIntertwiner` via `mixedStepZeroEval` over `ℚ`. -/
theorem isGroupIntertwiner_mixedStep_rat3 :
    IsGroupIntertwiner
      (mixedWeilRep (stdUnitaryRep 3 ℚ) (trivialLinearRep (Matrix.unitaryGroup (Fin 3) ℚ) ℚ ℚ) 3)
      (mixedWeilRep (stdUnitaryRep 3 ℚ) (trivialLinearRep (Matrix.unitaryGroup (Fin 3) ℚ) ℚ ℚ) 2)
      (mixedStepZeroEval ℚ (Fin 3 → ℚ) ℚ 2) :=
  mixedStepZeroEval_intertwines (stdUnitaryRep 3 ℚ)
    (trivialLinearRep (Matrix.unitaryGroup (Fin 3) ℚ) ℚ ℚ) 2
/-- Closed rank-`2` ground witness of `HasNonzeroThetaLift` and `HasNonzeroIntertwiner` over `ℚ`. -/
theorem hasThetaLift_stdUnitaryRep_rat_two :
    HasNonzeroThetaLift (stdUnitaryRep 2 ℚ)
        (trivialLinearRep (Matrix.unitaryGroup (Fin 2) ℚ) ℚ ℚ) (stdUnitaryRep 2 ℚ) 1 ∧
      HasNonzeroIntertwiner
        (mixedWeilRep (stdUnitaryRep 2 ℚ) (trivialLinearRep (Matrix.unitaryGroup (Fin 2) ℚ) ℚ ℚ) 2)
        (mixedWeilRep (stdUnitaryRep 2 ℚ)
          (trivialLinearRep (Matrix.unitaryGroup (Fin 2) ℚ) ℚ ℚ) 1) := by
  refine ⟨hasNonzeroThetaLift_stdUnitaryRep_one le_rfl ℚ,
    mixedStepZeroEval ℚ (Fin 2 → ℚ) ℚ 1, isGroupIntertwiner_mixedStep_rat_two, fun h ↦ ?_⟩
  obtain ⟨x, hx⟩ := mixedStepZeroEval_surjective ℚ (Fin 2 → ℚ) ℚ 1 (mixedSingle 0 (1 : ℚ))
  have h0 := hx.symm.trans (by rw [h, LinearMap.zero_apply])
  exact one_ne_zero ((mixedSingle_eq_zero_iff _ (1 : ℚ)).mp h0)
/-- Closed rank-`3` ground witness of `HasNonzeroThetaLift` and `HasNonzeroIntertwiner` over `ℚ`. -/
theorem hasThetaLift_stdUnitaryRep_rat3 :
    HasNonzeroThetaLift (stdUnitaryRep 3 ℚ)
        (trivialLinearRep (Matrix.unitaryGroup (Fin 3) ℚ) ℚ ℚ) (stdUnitaryRep 3 ℚ) 1 ∧
      HasNonzeroIntertwiner
        (mixedWeilRep (stdUnitaryRep 3 ℚ) (trivialLinearRep (Matrix.unitaryGroup (Fin 3) ℚ) ℚ ℚ) 3)
        (mixedWeilRep (stdUnitaryRep 3 ℚ)
          (trivialLinearRep (Matrix.unitaryGroup (Fin 3) ℚ) ℚ ℚ) 2) := by
  refine ⟨hasNonzeroThetaLift_stdUnitaryRep_one (Nat.le_succ 2) ℚ,
    mixedStepZeroEval ℚ (Fin 3 → ℚ) ℚ 2, isGroupIntertwiner_mixedStep_rat3, fun h ↦ ?_⟩
  obtain ⟨x, hx⟩ := mixedStepZeroEval_surjective ℚ (Fin 3 → ℚ) ℚ 2
    (mixedSingle (0 : Fin 2 → Fin 3 → ℚ) (1 : ℚ))
  have h0 : mixedSingle (0 : Fin 2 → Fin 3 → ℚ) (1 : ℚ) = 0 :=
    hx.symm.trans (by rw [h, LinearMap.zero_apply])
  exact one_ne_zero (mixedSingle_eq_zero_iff (0 : Fin 2 → Fin 3 → ℚ) (1 : ℚ) |>.mp h0)

/-- **Sharpness of `G`-equivariant surjectivity**: without surjectivity of `p : M₁ →ₗ[K] M₀`,
persistence of `HasNonzeroIntertwiner` fails even when `M₁`, `M₀`, and `N` are nonzero. -/
theorem persistence_fails_no_surjectivity :
    ∃ p : (Fin 2 → ℚ) →ₗ[ℚ] ℚ,
      IsGroupIntertwiner (stdUnitaryRep 2 ℚ)
        (trivialLinearRep (Matrix.unitaryGroup (Fin 2) ℚ) ℚ ℚ) p ∧
      ¬ Function.Surjective p ∧
      HasNonzeroIntertwiner (trivialLinearRep (Matrix.unitaryGroup (Fin 2) ℚ) ℚ ℚ)
        (trivialLinearRep (Matrix.unitaryGroup (Fin 2) ℚ) ℚ ℚ) ∧
      ¬ HasNonzeroIntertwiner (stdUnitaryRep 2 ℚ)
        (trivialLinearRep (Matrix.unitaryGroup (Fin 2) ℚ) ℚ ℚ) := by
  refine ⟨0, fun g ↦ LinearMap.ext fun v ↦ by simp, ?_,
    ⟨LinearMap.id, fun g ↦ LinearMap.ext fun c ↦ by simp,
      fun hid ↦ one_ne_zero (LinearMap.congr_fun hid 1)⟩, ?_⟩
  · intro hsurj
    rcases hsurj 1 with ⟨v, hv⟩
    exact zero_ne_one hv
  · rintro ⟨T, hT_int, hT_ne⟩
    apply hT_ne
    have hneg_mem : (-1 : Matrix (Fin 2) (Fin 2) ℚ) ∈ Matrix.unitaryGroup (Fin 2) ℚ := by
      simp [Matrix.mem_unitaryGroup_iff]
    let negOneU : Matrix.unitaryGroup (Fin 2) ℚ := ⟨-1, hneg_mem⟩
    refine LinearMap.ext fun v ↦ ?_
    have heq := LinearMap.congr_fun (hT_int negOneU) v
    simp only [LinearMap.comp_apply, stdUnitaryRep_apply, trivialLinearRep_apply,
      LinearMap.id_apply] at heq
    have hmv : Matrix.mulVecLin (-1 : Matrix (Fin 2) (Fin 2) ℚ) v = -v := funext fun j ↦ by simp
    rw [hmv, map_neg] at heq
    change T v = 0
    linarith

end RepresentationTheory.ClassicalGroups.WittTowerInduction
