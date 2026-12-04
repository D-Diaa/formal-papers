module

public import PaperLib.RepresentationTheory.ClassicalGroups.WittTowerInduction
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Algebra.Order.Star.Rat

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Sun-Zhu Unitary Conservation Relation and Middle-Dimension Dichotomy

This module develops complementary unitary Witt-tower geometry, the doubled-space discriminant
obstruction and Witt-index seesaw lower bound, strict exclusive middle-dimension dichotomy,
unitary Householder reflections and Kudla determinant-twist duality, and exact unconditional
conservation relations across Howe ranks `0, 1, m - 1, m` (B. Sun and C.-B. Zhu 2015,
J. Amer. Math. Soc. 28, 939-983, Theorem A, Section 7):

1. **Complementary unitary Witt towers**: coherent kernel dimensions `(0, 2)` (even `m`) and
   `(1, 1)` (odd `m`), `ComplementaryWittPair`, normalized discriminant sign
   `HasNormalizedDiscSign` linking `(ε⁺, ε⁻)` to `(J₀⁺, J₀⁻)`, well-formed anisotropic
   `IsComplementaryWittPair` and `HasCoherentParity`, and canonical `GaussianInt` pairs
   `oddRankThreeWittPair` and `evenRankTwoWittPair`.
2. **Doubled-space discriminant obstruction and Witt-index seesaw lower bound**: `doubledWittGram`,
   `doubledDiscSign P = -1 ≠ 1`, multiplicative discriminant sign
   `hasNormalizedDiscSign_doubledWittGram`, totally isotropic `doubledPolarizationEmbed`, Witt-index
   bound `finrank_le_doubledWittIndex_of_isTotallyIsotropic`, and seesaw lower bound
   `sunZhu_lower_bound`.
3. **Middle-dimension dichotomy and exact conservation families**: `middle_dim_exclusive_dichotomy`,
   `sunZhu_middle_dichotomy`, `householderMat`, `det_householderMat_eq`,
   `hasThetaLift_minusBaseRep_iff`, unconditional conservation
   `sunZhu_conservation_{triv,std,detStd,det}`, `m = 2, 3` realizations over `ℚ`, and
   opposite-parity sharpness `opposite_parity_dichotomy_sharpness`.
-/

public section

open Matrix RepresentationTheory.ClassicalGroups.WittTowerInduction
open scoped BigOperators RepresentationTheory.ClassicalGroups.WittTowerInduction

namespace PaperLib.RepresentationTheory.ClassicalGroups.ThetaConservationSum

/-! ### Complementary unitary Witt towers and coherent equal-parity kernels -/

/-- Anisotropic kernel dimension `d₀⁺ = m % 2` of the positive Witt tower for source rank `m`. -/
@[expose] def coherentPlusKernelDim (m : ℕ) : ℕ := m % 2

/-- Anisotropic kernel dimension `d₀⁻` of the complementary negative Witt tower (`2` when `m` is
even, `1` when `m` is odd). -/
@[expose] def coherentMinusKernelDim (m : ℕ) : ℕ := if m % 2 = 0 then 2 else 1

/-- For even `m`, the coherent kernel dimensions are `(0, 2)`. -/
theorem coherentKernelDims_of_even {m : ℕ} (hm : m % 2 = 0) :
    coherentPlusKernelDim m = 0 ∧ coherentMinusKernelDim m = 2 := by
  simp [coherentPlusKernelDim, coherentMinusKernelDim, hm]

/-- For odd `m`, the coherent kernel dimensions are `(1, 1)`. -/
theorem coherentKernelDims_of_odd {m : ℕ} (hm : m % 2 = 1) :
    coherentPlusKernelDim m = 1 ∧ coherentMinusKernelDim m = 1 := by
  simp [coherentPlusKernelDim, coherentMinusKernelDim, hm]

/-- Sum of coherent complementary kernel dimensions is always `2`. -/
@[scoped simp] theorem coherentPlusKernelDim_add_minus (m : ℕ) :
    coherentPlusKernelDim m + coherentMinusKernelDim m = 2 := by
  unfold coherentPlusKernelDim coherentMinusKernelDim; split_ifs <;> omega

/-- Parity of `coherentPlusKernelDim m` matches `m % 2`. -/
@[scoped simp] theorem coherentPlusKernelDim_mod_two (m : ℕ) :
    coherentPlusKernelDim m % 2 = m % 2 := by
  unfold coherentPlusKernelDim; omega

/-- Parity of `coherentMinusKernelDim m` matches `m % 2`. -/
@[scoped simp] theorem coherentMinusKernelDim_mod_two (m : ℕ) :
    coherentMinusKernelDim m % 2 = m % 2 := by
  unfold coherentMinusKernelDim; split_ifs <;> omega

/-- Complementary pair of skew-Hermitian Witt towers `(W⁺, W⁻)` for a unitary dual pair of source
dimension `sourceDim` with Hasse-discriminant signs `(plusSign, minusSign)` in `ℤˣ`. -/
structure ComplementaryWittPair (E : Type*) where
  /-- Source Hermitian dimension `m = dim_E V`. -/
  sourceDim : ℕ
  /-- Positive-tower anisotropic kernel dimension `d₀⁺`. -/
  plusKernelDim : ℕ
  /-- Negative-tower anisotropic kernel dimension `d₀⁻`. -/
  minusKernelDim : ℕ
  /-- Normalized discriminant sign `ε(W⁺) ∈ ℤˣ`. -/
  plusSign : ℤˣ
  /-- Normalized discriminant sign `ε(W⁻) ∈ ℤˣ`. -/
  minusSign : ℤˣ
  /-- Base skew-Hermitian Gram matrix `J₀⁺` of `W₀⁺`. -/
  plusKernelGram : Matrix (Fin plusKernelDim) (Fin plusKernelDim) E
  /-- Base skew-Hermitian Gram matrix `J₀⁻` of `W₀⁻`. -/
  minusKernelGram : Matrix (Fin minusKernelDim) (Fin minusKernelDim) E

/-- Extensionality for `ComplementaryWittPair`. -/
@[scoped ext] theorem ComplementaryWittPair.ext {E : Type*} {P₁ P₂ : ComplementaryWittPair E}
    (hm : P₁.sourceDim = P₂.sourceDim) (hkp : P₁.plusKernelDim = P₂.plusKernelDim)
    (hkm : P₁.minusKernelDim = P₂.minusKernelDim) (hsp : P₁.plusSign = P₂.plusSign)
    (hsm : P₁.minusSign = P₂.minusSign) (hGp : HEq P₁.plusKernelGram P₂.plusKernelGram)
    (hGm : HEq P₁.minusKernelGram P₂.minusKernelGram) : P₁ = P₂ := by
  rcases P₁ with ⟨m₁, kp₁, km₁, sp₁, sm₁, Gp₁, Gm₁⟩
  rcases P₂ with ⟨m₂, kp₂, km₂, sp₂, sm₂, Gp₂, Gm₂⟩
  dsimp only at hm hkp hkm hsp hsm hGp hGm
  subst hm hkp hkm hsp hsm hGp hGm; rfl

/-- Positive `SkewWittTower` extracted from a `ComplementaryWittPair`. -/
@[expose] def ComplementaryWittPair.plusTower {E : Type*} (P : ComplementaryWittPair E) :
    SkewWittTower E where
  kernelDim := P.plusKernelDim
  sourceDim := P.sourceDim
  kernelGram := P.plusKernelGram

/-- Negative `SkewWittTower` extracted from a `ComplementaryWittPair`. -/
@[expose] def ComplementaryWittPair.minusTower {E : Type*} (P : ComplementaryWittPair E) :
    SkewWittTower E where
  kernelDim := P.minusKernelDim
  sourceDim := P.sourceDim
  kernelGram := P.minusKernelGram

/-- Ambient dimension `d₀⁺ + 2 * rPlus` at index `rPlus` in `W⁺`. -/
@[expose] def ComplementaryWittPair.plusAmbDim {E : Type*} (P : ComplementaryWittPair E)
    (rPlus : ℕ) : ℕ :=
  (ComplementaryWittPair.plusTower P).kernelDim + 2 * rPlus

/-- Unfolding formula for `ComplementaryWittPair.plusAmbDim`. -/
theorem ComplementaryWittPair.plusAmb_def {E : Type*}
    (P : ComplementaryWittPair E) (rPlus : ℕ) :
    P.plusAmbDim rPlus = P.plusKernelDim + 2 * rPlus := rfl

/-- Ambient dimension `d₀⁻ + 2 * rMinus` at index `rMinus` in `W⁻`. -/
@[expose] def ComplementaryWittPair.minusAmbDim {E : Type*} (P : ComplementaryWittPair E)
    (rMinus : ℕ) : ℕ :=
  (ComplementaryWittPair.minusTower P).kernelDim + 2 * rMinus

/-- Unfolding formula for `ComplementaryWittPair.minusAmbDim`. -/
theorem ComplementaryWittPair.minusAmb_def {E : Type*}
    (P : ComplementaryWittPair E) (rMinus : ℕ) :
    P.minusAmbDim rMinus = P.minusKernelDim + 2 * rMinus := rfl

/-- Ambient dimension of the doubled space `W_{r⁺}⁺ ⊕ (-W_{r⁻}⁻)`. -/
@[expose] def ComplementaryWittPair.doubledAmbDim {E : Type*} (P : ComplementaryWittPair E)
    (rPlus rMinus : ℕ) : ℕ :=
  P.plusAmbDim rPlus + P.minusAmbDim rMinus

/-- Doubled orthogonal-sum Gram matrix `W_{r⁺}⁺ ⊕ (-W_{r⁻}⁻)`. -/
@[expose] def doubledWittGram {E : Type*} [Zero E] [One E] [Neg E] (P : ComplementaryWittPair E)
    (rPlus rMinus : ℕ) :
    Matrix (Fin (P.plusKernelDim + 2 * rPlus) ⊕ Fin (P.minusKernelDim + 2 * rMinus))
      (Fin (P.plusKernelDim + 2 * rPlus) ⊕ Fin (P.minusKernelDim + 2 * rMinus)) E :=
  Matrix.fromBlocks (wittTowerGram P.plusKernelGram rPlus) 0 0
    (-wittTowerGram P.minusKernelGram rMinus)

/-- Doubled anisotropic-kernel Gram matrix `W₀⁺ ⊕ (-W₀⁻)` at `r⁺ = r⁻ = 0`. -/
@[expose] def doubledKernelGram {E : Type*} [Zero E] [Neg E] (P : ComplementaryWittPair E) :
    Matrix (Fin P.plusKernelDim ⊕ Fin P.minusKernelDim)
      (Fin P.plusKernelDim ⊕ Fin P.minusKernelDim) E :=
  Matrix.fromBlocks P.plusKernelGram 0 0 (-P.minusKernelGram)

/-- Normalized discriminant sign `ε(W⁺) * ε(W⁻) ∈ ℤˣ` of the doubled Witt tower. -/
@[expose] def doubledDiscSign {E : Type*} (P : ComplementaryWittPair E) : ℤˣ :=
  P.plusSign * P.minusSign

/-- Normalized discriminant sign `ε ∈ ℤˣ` of a skew-Hermitian Gram matrix `J` relative to a
skew-Hermitian unit `δ` (`star δ = -δ`, `IsUnit δ`): `det J` equals `(u * star u) * ε` (multiplied
by `δ` when the rank is odd) for some unit `u : E`. -/
@[expose] def HasNormalizedDiscSign {E n : Type*} [Fintype n] [DecidableEq n]
    [CommRing E] [StarRing E] (δ : E) (J : Matrix n n E) (ε : ℤˣ) : Prop :=
  star δ = -δ ∧ IsUnit δ ∧
    ∃ u : E, IsUnit u ∧
      J.det = (u * star u) * ((ε : ℤ) : E) * (if Fintype.card n % 2 = 0 then 1 else δ)

/-- Opposite discriminant signs `ε⁺ = +1`, `ε⁻ = -1` realized by the skew-Hermitian kernel Gram
matrices `plusKernelGram` and `minusKernelGram` relative to a common skew-Hermitian unit `δ`. -/
@[expose] def HasComplementarySigns {E : Type*} [CommRing E] [StarRing E]
    (P : ComplementaryWittPair E) : Prop :=
  P.plusSign = 1 ∧ P.minusSign = -1 ∧
    IsSkewHermitian P.plusKernelGram ∧ IsSkewHermitian P.minusKernelGram ∧
    ∃ δ : E, HasNormalizedDiscSign δ P.plusKernelGram P.plusSign ∧
      HasNormalizedDiscSign δ P.minusKernelGram P.minusSign

/-- Structural invariants of a complementary unitary Witt-tower pair: `m ≥ 2`, `d₀⁺ + d₀⁻ = 2`,
well-formed (nondegenerate, anisotropic, skew-Hermitian) component towers `plusTower` and
`minusTower`, anisotropic `2`-dimensional doubled kernel `W₀⁺ ⊕ (-W₀⁻)`, and complementary
Hasse-discriminant signs `ε⁺ = +1`, `ε⁻ = -1` linked to the kernel Gram matrices. -/
@[expose] def IsComplementaryWittPair {E : Type*} [CommRing E] [StarRing E]
    (P : ComplementaryWittPair E) : Prop :=
  2 ≤ P.sourceDim ∧ P.plusKernelDim + P.minusKernelDim = 2 ∧
    IsWellFormedWittTower P.plusTower ∧ IsWellFormedWittTower P.minusTower ∧
    IsAnisotropicForm (doubledKernelGram P) ∧ HasComplementarySigns P

/-- Coherent equal-parity invariant `d₀⁺ ≡ m (mod 2)` and `d₀⁻ ≡ m (mod 2)` for unitary dual
pairs `(U(V), U(W±))` sharing compatible Kudla splitting characters. -/
@[expose] def HasCoherentParity {E : Type*} (P : ComplementaryWittPair E) : Prop :=
  P.plusKernelDim % 2 = P.sourceDim % 2 ∧ P.minusKernelDim % 2 = P.sourceDim % 2

/-- Any tower pair whose kernel dimensions equal `(coherentPlusKernelDim m,
coherentMinusKernelDim m)` automatically has kernel sum `2` and coherent parity. -/
theorem hasCoherentParity_of_coherentDims {E : Type*} {P : ComplementaryWittPair E}
    (hPlus : P.plusKernelDim = coherentPlusKernelDim P.sourceDim)
    (hMinus : P.minusKernelDim = coherentMinusKernelDim P.sourceDim) :
    P.plusKernelDim + P.minusKernelDim = 2 ∧ HasCoherentParity P := by
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · rw [hPlus, hMinus, coherentPlusKernelDim_add_minus]
  · rw [hPlus, coherentPlusKernelDim_mod_two]
  · rw [hMinus, coherentMinusKernelDim_mod_two]

/-- Canonical rank-`3` odd complementary Witt pair over `GaussianInt` (`d₀⁺ = 1, d₀⁻ = 1, m = 3`).
-/
@[expose] def oddRankThreeWittPair : ComplementaryWittPair GaussianInt where
  sourceDim := 3
  plusKernelDim := 1
  minusKernelDim := 1
  plusSign := 1
  minusSign := -1
  plusKernelGram := Matrix.diagonal fun _ ↦ gaussianI
  minusKernelGram := Matrix.diagonal fun _ ↦ -gaussianI

/-- Canonical rank-`2` even coherent complementary Witt pair over `GaussianInt` (`d₀⁺ = 0,
d₀⁻ = 2, m = 2`). -/
@[expose] def evenRankTwoWittPair : ComplementaryWittPair GaussianInt where
  sourceDim := 2
  plusKernelDim := 0
  minusKernelDim := 2
  plusSign := 1
  minusSign := -1
  plusKernelGram := 0
  minusKernelGram := Matrix.diagonal (Function.const (Fin 2) (-gaussianI))

private theorem diagonal_neg_gaussianI_eq (d₀ : ℕ) :
    Matrix.diagonal (Function.const (Fin d₀) (-gaussianI)) =
      -Matrix.diagonal (Function.const (Fin d₀) gaussianI) := by
  refine Matrix.ext fun a b ↦ ?_
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

private theorem isSkewHermitian_diagonal_neg_gaussianI (d₀ : ℕ) :
    IsSkewHermitian (Matrix.diagonal (Function.const (Fin d₀) (-gaussianI))) := by
  rw [diagonal_neg_gaussianI_eq]; exact (isSkewHermitian_diagonal_gaussianI d₀).neg

private theorem isAnisotropicForm_neg {E n : Type*} [Fintype n] [Ring E] [StarRing E]
    {J : Matrix n n E} (hJ : IsAnisotropicForm J) : IsAnisotropicForm (-J) := fun v hv ↦ by
  apply hJ v
  rw [skewHermitianPairing_apply] at hv ⊢
  rwa [Matrix.neg_mulVec, dotProduct_neg, neg_eq_zero] at hv

private theorem isAnisotropicForm_diagonal_neg_gaussianI (d₀ : ℕ) :
    IsAnisotropicForm (Matrix.diagonal (Function.const (Fin d₀) (-gaussianI))) := by
  rw [diagonal_neg_gaussianI_eq]
  exact isAnisotropicForm_neg (isAnisotropicForm_diagonal_gaussianI d₀)

private theorem isUnit_det_diagonal_neg_gaussianI (d₀ : ℕ) :
    IsUnit (Matrix.diagonal (Function.const (Fin d₀) (-gaussianI))).det := by
  rw [Matrix.det_diagonal]
  simp only [Function.const_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact isUnit_gaussianI.neg.pow d₀

private theorem skewHermitianPairing_fromBlocks_neg {E m n : Type*} [Fintype m] [Fintype n]
    [CommRing E] [StarRing E] (A : Matrix m m E) (B : Matrix n n E)
    (u₁ v₁ : m → E) (u₂ v₂ : n → E) :
    skewHermitianPairing (Matrix.fromBlocks A 0 0 (-B))
        (Sum.elim u₁ u₂) (Sum.elim v₁ v₂) =
      skewHermitianPairing A u₁ v₁ - skewHermitianPairing B u₂ v₂ := by
  rw [skewHermitianPairing_apply, skewHermitianPairing_apply, skewHermitianPairing_apply]
  have hmv : (Matrix.fromBlocks A 0 0 (-B)).mulVec (Sum.elim v₁ v₂) =
      Sum.elim (A.mulVec v₁) ((-B).mulVec v₂) := funext fun s ↦ by
    rcases s with i | j <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rw [hmv, Matrix.neg_mulVec]
  simp [dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]

private theorem skewHermitianPairing_reindex {E m n : Type*} [Fintype m] [Fintype n]
    [CommRing E] [StarRing E] (e : m ≃ n) (J : Matrix m m E) (u v : n → E) :
    skewHermitianPairing (Matrix.reindex e e J) u v =
      skewHermitianPairing J (u ∘ e) (v ∘ e) := by
  rw [skewHermitianPairing_apply, skewHermitianPairing_apply]
  simp only [Matrix.mulVec, dotProduct]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Pi.star_apply, Function.comp_apply]
  congr 1
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun b _ ↦ by simp [Matrix.reindex_apply, Matrix.submatrix_apply]

private theorem isAnisotropicForm_doubledKernel_oddThree :
    IsAnisotropicForm (doubledKernelGram oddRankThreeWittPair) := by
  let e : Fin oddRankThreeWittPair.plusKernelDim ⊕ Fin oddRankThreeWittPair.minusKernelDim ≃
      Fin 2 := finSumFinEquiv
  have hmat : doubledKernelGram oddRankThreeWittPair =
      Matrix.reindex e.symm e.symm (Matrix.diagonal (Function.const (Fin 2) gaussianI)) := by
    refine Matrix.ext fun i j ↦ ?_
    rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;> decide
  intro v hv; rw [hmat, skewHermitianPairing_reindex] at hv
  have hw0 := isAnisotropicForm_diagonal_gaussianI 2 (v ∘ e.symm) hv
  funext s; simpa using congr_fun hw0 (e s)

private theorem isAnisotropicForm_doubledKernel_evenTwo :
    IsAnisotropicForm (Matrix.fromBlocks (0 : Matrix (Fin 0) (Fin 0) GaussianInt) 0 0
      (-Matrix.diagonal (Function.const (Fin 2) (-gaussianI)))) := by
  intro v hv
  have hv_eq : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := funext fun s ↦ by cases s <;> rfl
  rw [hv_eq, skewHermitianPairing_fromBlocks_neg] at hv
  have h0 : skewHermitianPairing (0 : Matrix (Fin 0) (Fin 0) GaussianInt)
      (v ∘ Sum.inl) (v ∘ Sum.inl) = 0 := by simp [skewHermitianPairing_apply]
  rw [h0, zero_sub, neg_eq_zero] at hv
  have hr : v ∘ Sum.inr = 0 := isAnisotropicForm_diagonal_neg_gaussianI 2 (v ∘ Sum.inr) hv
  funext s; rcases s with a | b
  · exact Fin.elim0 a
  · exact congr_fun hr b

private theorem isComplementaryWittPair_evenKernel (m : ℕ) (hm : 2 ≤ m) :
    IsComplementaryWittPair
      ({ sourceDim := m, plusKernelDim := 0, minusKernelDim := 2, plusSign := 1, minusSign := -1,
         plusKernelGram := 0,
         minusKernelGram := Matrix.diagonal (Function.const (Fin 2) (-gaussianI)) } :
        ComplementaryWittPair GaussianInt) :=
  ⟨hm, rfl,
    ⟨hm, isSkewHermitian_zero GaussianInt _,
      by change IsUnit (0 : Matrix (Fin 0) (Fin 0) GaussianInt).det
         rw [Matrix.det_isEmpty]; exact isUnit_one,
      fun v _ ↦ funext fun i ↦ Fin.elim0 i⟩,
    ⟨hm, isSkewHermitian_diagonal_neg_gaussianI 2,
      isUnit_det_diagonal_neg_gaussianI 2, isAnisotropicForm_diagonal_neg_gaussianI 2⟩,
    isAnisotropicForm_doubledKernel_evenTwo,
    ⟨rfl, rfl, isSkewHermitian_zero GaussianInt _,
      isSkewHermitian_diagonal_neg_gaussianI 2, gaussianI,
      ⟨star_gaussianI, isUnit_gaussianI, 1, isUnit_one, by
        change (0 : Matrix (Fin 0) (Fin 0) GaussianInt).det = _; rw [Matrix.det_isEmpty]; simp⟩,
      ⟨star_gaussianI, isUnit_gaussianI, 1, isUnit_one, by
        change (Matrix.diagonal (Function.const (Fin 2) (-gaussianI))).det = _
        simp only [Matrix.det_diagonal, Function.const_apply, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]; decide⟩⟩⟩

/-- `oddRankThreeWittPair` satisfies `IsComplementaryWittPair`. -/
theorem isComplementaryPair_oddRankThree :
    IsComplementaryWittPair oddRankThreeWittPair :=
  ⟨Nat.le_succ 2, rfl,
    ⟨Nat.le_succ 2, isSkewHermitian_diagonal_gaussianI 1,
      isUnit_det_diagonal_gaussianI 1, isAnisotropicForm_diagonal_gaussianI 1⟩,
    ⟨Nat.le_succ 2, isSkewHermitian_diagonal_neg_gaussianI 1,
      isUnit_det_diagonal_neg_gaussianI 1, isAnisotropicForm_diagonal_neg_gaussianI 1⟩,
    isAnisotropicForm_doubledKernel_oddThree,
    ⟨rfl, rfl, isSkewHermitian_diagonal_gaussianI 1,
      isSkewHermitian_diagonal_neg_gaussianI 1, gaussianI,
      ⟨star_gaussianI, isUnit_gaussianI, 1, isUnit_one, by decide⟩,
      ⟨star_gaussianI, isUnit_gaussianI, 1, isUnit_one, by decide⟩⟩⟩

/-- `oddRankThreeWittPair` satisfies `HasCoherentParity`. -/
theorem hasCoherentParity_oddRankThree : HasCoherentParity oddRankThreeWittPair := ⟨rfl, rfl⟩

/-- `evenRankTwoWittPair` satisfies `HasCoherentParity`. -/
theorem hasCoherentParity_evenRankTwo : HasCoherentParity evenRankTwoWittPair := ⟨rfl, rfl⟩

/-- `evenRankTwoWittPair` satisfies `IsComplementaryWittPair` and `HasCoherentParity`. -/
theorem isComplementaryWittPair_evenRankTwo :
    IsComplementaryWittPair evenRankTwoWittPair ∧ HasCoherentParity evenRankTwoWittPair :=
  ⟨isComplementaryWittPair_evenKernel 2 le_rfl, hasCoherentParity_evenRankTwo⟩

/-! ### Doubled-space discriminant obstruction and Witt-index seesaw lower bound -/

/-- Ambient dimension of `W_{r⁺}⁺ ⊕ (-W_{r⁻}⁻)` equals `2 + 2 * (rPlus + rMinus)`. -/
theorem doubledAmbientDim_eq {E : Type*} [CommRing E] [StarRing E] {P : ComplementaryWittPair E}
    (hP : IsComplementaryWittPair P) (rPlus rMinus : ℕ) :
    P.doubledAmbDim rPlus rMinus = 2 + 2 * (rPlus + rMinus) := by
  have hsum := hP.2.1; unfold ComplementaryWittPair.doubledAmbDim
  rw [ComplementaryWittPair.plusAmb_def, ComplementaryWittPair.minusAmb_def]; omega

/-- `doubledWittGram` is skew-Hermitian whenever `P` is a complementary Witt pair. -/
theorem isSkewHermitian_doubledWittGram {E : Type*} [CommRing E] [StarRing E]
    {P : ComplementaryWittPair E} (hP : IsComplementaryWittPair P) (rPlus rMinus : ℕ) :
    IsSkewHermitian (doubledWittGram P rPlus rMinus) :=
  (isSkewHermitian_wittTowerGram hP.2.2.1.2.1 rPlus).fromBlocks
    (isSkewHermitian_wittTowerGram hP.2.2.2.1.2.1 rMinus).neg

/-- Determinant of `doubledWittGram P rPlus rMinus` is independent of `(rPlus, rMinus)` and equals
`det(J₀⁺) * (-1)^(d₀⁻) * det(J₀⁻)`. -/
theorem det_doubledWittGram {E : Type*} [CommRing E] (P : ComplementaryWittPair E)
    (rPlus rMinus : ℕ) :
    (doubledWittGram P rPlus rMinus).det =
      P.plusKernelGram.det * ((-1 : E) ^ P.minusKernelDim * P.minusKernelGram.det) := by
  unfold doubledWittGram
  rw [Matrix.det_fromBlocks_zero₂₁, det_wittTowerGram, Matrix.det_neg, Fintype.card_fin,
    det_wittTowerGram]
  have hpow : (-1 : E) ^ (P.minusKernelDim + 2 * rMinus) = (-1 : E) ^ P.minusKernelDim := by
    rw [pow_add, pow_mul]; simp
  rw [hpow]

/-- `doubledWittGram P rPlus rMinus` is nondegenerate (`IsUnit det`) for every complementary Witt
pair `P` and all Witt indices `(rPlus, rMinus)`. -/
theorem isUnit_det_doubledWittGram {E : Type*} [CommRing E] [StarRing E]
    {P : ComplementaryWittPair E} (hP : IsComplementaryWittPair P) (rPlus rMinus : ℕ) :
    IsUnit (doubledWittGram P rPlus rMinus).det := by
  rw [det_doubledWittGram]
  exact hP.2.2.1.2.2.1.mul ((isUnit_one.neg.pow P.minusKernelDim).mul hP.2.2.2.1.2.2.1)

/-- Opposite-sign obstruction: `doubledDiscSign P = -1`, strictly distinct from split sign `+1`. -/
theorem doubledDiscSign_eq_neg_one {E : Type*} [CommRing E] [StarRing E]
    {P : ComplementaryWittPair E} (hP : IsComplementaryWittPair P) :
    doubledDiscSign P = -1 ∧ doubledDiscSign P ≠ 1 := by
  rcases hP.2.2.2.2.2 with ⟨hplus, hminus, _⟩
  unfold doubledDiscSign; rw [hplus, hminus]; exact ⟨by decide, by decide⟩

/-- Multiplicativity of `HasNormalizedDiscSign` on the doubled Witt space: for every
complementary Witt pair `P`, `doubledWittGram P rPlus rMinus` realizes the opposite doubled
discriminant sign `doubledDiscSign P = -1`. -/
theorem hasNormalizedDiscSign_doubledWittGram {E : Type*} [CommRing E] [StarRing E]
    {P : ComplementaryWittPair E} (hP : IsComplementaryWittPair P) (rPlus rMinus : ℕ) :
    ∃ δ : E, HasNormalizedDiscSign δ (doubledWittGram P rPlus rMinus) (doubledDiscSign P) := by
  have hsum : P.plusKernelDim + P.minusKernelDim = 2 := hP.2.1
  rcases hP.2.2.2.2.2 with ⟨_, _, _, _, δ, ⟨hstarδ, hunitδ, u₁, hu₁, hdet₁⟩,
    ⟨_, _, u₂, hu₂, hdet₂⟩⟩
  refine ⟨δ, hstarδ, hunitδ, ?_⟩
  have hcard : Fintype.card
      (Fin (P.plusKernelDim + 2 * rPlus) ⊕ Fin (P.minusKernelDim + 2 * rMinus)) % 2 = 0 := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  simp only [Fintype.card_fin] at hdet₁ hdet₂
  rw [det_doubledWittGram, hdet₁, hdet₂]; simp only [hcard, ↓reduceIte]
  have hcast : ((doubledDiscSign P : ℤ) : E) =
      ((P.plusSign : ℤ) : E) * ((P.minusSign : ℤ) : E) := by
    unfold doubledDiscSign; push_cast; rfl
  rw [hcast]
  by_cases hp : P.plusKernelDim % 2 = 0
  · have hm : P.minusKernelDim % 2 = 0 := by omega
    refine ⟨u₁ * u₂, hu₁.mul hu₂, ?_⟩
    simp only [hp, hm, ↓reduceIte, (Nat.even_iff.mpr hm).neg_one_pow, star_mul]; ring
  · have hm1 : P.minusKernelDim % 2 = 1 := by omega
    have hodd : Odd P.minusKernelDim := Nat.odd_iff.mpr hm1
    refine ⟨u₁ * u₂ * δ, (hu₁.mul hu₂).mul hunitδ, ?_⟩
    simp only [hp, hm1, ↓reduceIte, hodd.neg_one_pow, star_mul, hstarδ]; norm_num; ring

/-- For `oddRankThreeWittPair`, the doubled space has determinant `-1 ≠ 1` (never split
hyperbolic) and its `2`-dimensional kernel `W₀⁺ ⊕ (-W₀⁻)` is strictly anisotropic. -/
theorem doubledKernel_oddThree_anisotropic (rPlus rMinus : ℕ) :
    (doubledWittGram oddRankThreeWittPair rPlus rMinus).det = -1 ∧
      (doubledWittGram oddRankThreeWittPair rPlus rMinus).det ≠
        (hyperbolicSumGram GaussianInt (rPlus + rMinus + 1)).det ∧
      IsAnisotropicForm (doubledKernelGram oddRankThreeWittPair) := by
  have hdet : oddRankThreeWittPair.plusKernelGram.det *
      ((-1 : GaussianInt) ^ oddRankThreeWittPair.minusKernelDim *
        oddRankThreeWittPair.minusKernelGram.det) = -1 := by decide
  refine ⟨by rw [det_doubledWittGram, hdet], ?_, isAnisotropicForm_doubledKernel_oddThree⟩
  rw [det_doubledWittGram, det_hyperbolicSumGram, hdet]; decide

/-- Witt index `rPlus + rMinus` of the doubled space `W_{r⁺}⁺ ⊕ (-W_{r⁻}⁻)`. -/
@[expose] def doubledWittIndex (rPlus rMinus : ℕ) : ℕ := rPlus + rMinus

/-- Unfolding formula for `doubledWittIndex`. -/
theorem doubledWittIndex_def (rPlus rMinus : ℕ) :
    doubledWittIndex rPlus rMinus = rPlus + rMinus := rfl

/-- Rank-`(rPlus + rMinus)` totally isotropic polarization inside `doubledWittGram P rPlus rMinus`
combining the `rPlus` positive hyperbolic planes and `rMinus` negative hyperbolic planes. -/
@[expose] def doubledPolarizationEmbed {E : Type*} [Semiring E] (P : ComplementaryWittPair E)
    (rPlus rMinus : ℕ) :
    (Fin rPlus ⊕ Fin rMinus → E) →ₗ[E]
      (Fin (P.plusKernelDim + 2 * rPlus) ⊕ Fin (P.minusKernelDim + 2 * rMinus) → E) where
  toFun x := Sum.elim
    (isotropicPolarizationEmbed (d₀ := P.plusKernelDim) E 0 rPlus (fun i ↦ x (Sum.inl i)) ∘
      finCongr (congrArg (fun k ↦ P.plusKernelDim + 2 * k) (Nat.zero_add rPlus).symm))
    (isotropicPolarizationEmbed (d₀ := P.minusKernelDim) E 0 rMinus (fun j ↦ x (Sum.inr j)) ∘
      finCongr (congrArg (fun k ↦ P.minusKernelDim + 2 * k) (Nat.zero_add rMinus).symm))
  map_add' x y := funext fun s ↦ by
    rcases s with a | b
    · exact congr_fun (map_add (isotropicPolarizationEmbed (d₀ := P.plusKernelDim) E 0 rPlus)
        (fun i ↦ x (Sum.inl i)) (fun i ↦ y (Sum.inl i))) _
    · exact congr_fun (map_add (isotropicPolarizationEmbed (d₀ := P.minusKernelDim) E 0 rMinus)
        (fun j ↦ x (Sum.inr j)) (fun j ↦ y (Sum.inr j))) _
  map_smul' c x := funext fun s ↦ by
    rcases s with a | b
    · exact congr_fun (map_smul (isotropicPolarizationEmbed (d₀ := P.plusKernelDim) E 0 rPlus)
        c (fun i ↦ x (Sum.inl i))) _
    · exact congr_fun (map_smul (isotropicPolarizationEmbed (d₀ := P.minusKernelDim) E 0 rMinus)
        c (fun j ↦ x (Sum.inr j))) _

/-- `doubledPolarizationEmbed` is injective, realizing `rPlus + rMinus` independent isotropic
directions in the doubled space. -/
theorem doubledPolarizationEmbed_injective {E : Type*} [Semiring E]
    (P : ComplementaryWittPair E) (rPlus rMinus : ℕ) :
    Function.Injective (doubledPolarizationEmbed P rPlus rMinus) := by
  intro x y hxy
  have hL : (fun i ↦ x (Sum.inl i)) = fun i ↦ y (Sum.inl i) :=
    isotropicPolarizationEmbed_injective (d₀ := P.plusKernelDim) E 0 rPlus (funext fun a ↦ by
      let e := finCongr (congrArg (fun k ↦ P.plusKernelDim + 2 * k) (Nat.zero_add rPlus).symm)
      simpa [doubledPolarizationEmbed, e] using congr_fun hxy (Sum.inl (e.symm a)))
  have hR : (fun j ↦ x (Sum.inr j)) = fun j ↦ y (Sum.inr j) :=
    isotropicPolarizationEmbed_injective (d₀ := P.minusKernelDim) E 0 rMinus (funext fun b ↦ by
      let e := finCongr (congrArg (fun k ↦ P.minusKernelDim + 2 * k) (Nat.zero_add rMinus).symm)
      simpa [doubledPolarizationEmbed, e] using congr_fun hxy (Sum.inr (e.symm b)))
  ext (i | j)
  · exact congr_fun hL i
  · exact congr_fun hR j

private theorem skewHermitianPairing_wittTower_congr {E : Type*} [CommRing E] [StarRing E]
    {d₀ a b : ℕ} (J₀ : Matrix (Fin d₀) (Fin d₀) E) (hab : a = b)
    (h : d₀ + 2 * a = d₀ + 2 * b) (u v : Fin (d₀ + 2 * b) → E) :
    skewHermitianPairing (wittTowerGram J₀ a) (u ∘ finCongr h) (v ∘ finCongr h) =
      skewHermitianPairing (wittTowerGram J₀ b) u v := by subst hab; rfl

/-- The image of `doubledPolarizationEmbed` is a totally isotropic submodule for
`doubledWittGram P rPlus rMinus`. -/
theorem isTotallyIsotropic_doubledPolarize {E : Type*} [CommRing E] [StarRing E]
    (P : ComplementaryWittPair E) (rPlus rMinus : ℕ) :
    IsTotallyIsotropicSubmodule (doubledWittGram P rPlus rMinus)
      (LinearMap.range (doubledPolarizationEmbed P rPlus rMinus)) := by
  rintro u ⟨x, rfl⟩ v ⟨y, rfl⟩; unfold doubledWittGram doubledPolarizationEmbed
  change skewHermitianPairing
      (Matrix.fromBlocks (wittTowerGram P.plusKernelGram rPlus) 0 0
        (-wittTowerGram P.minusKernelGram rMinus))
      (Sum.elim _ _) (Sum.elim _ _) = 0
  rw [skewHermitianPairing_fromBlocks_neg,
    skewHermitianPairing_wittTower_congr P.plusKernelGram (Nat.zero_add rPlus).symm,
    skewHermitianPairing_wittTower_congr P.minusKernelGram (Nat.zero_add rMinus).symm,
    skewPairing_isotropicPolarizeEmbed, skewPairing_isotropicPolarizeEmbed, sub_self]

private theorem finrank_range_add_ker {E M N : Type*} [Field E] [AddCommGroup M] [Module E M]
    [Module.Finite E M] [AddCommGroup N] [Module E N] (f : M →ₗ[E] N) :
    Module.finrank E (LinearMap.range f) + Module.finrank E (LinearMap.ker f) =
      Module.finrank E M := by
  rw [← (LinearMap.quotKerEquivRange f).finrank_eq, Submodule.finrank_quotient_add_finrank]

private theorem finrank_le_of_isTotallyIsotropic_reindex {E m n : Type*} [Fintype m] [Fintype n]
    [Field E] [StarRing E] (e : m ≃ n) (J : Matrix m m E) {k : ℕ}
    (hk : ∀ U' : Submodule E (m → E), IsTotallyIsotropicSubmodule J U' → Module.finrank E U' ≤ k)
    (U : Submodule E (n → E)) (hU : IsTotallyIsotropicSubmodule (Matrix.reindex e e J) U) :
    Module.finrank E U ≤ k := by
  let L : (n → E) ≃ₗ[E] (m → E) := LinearEquiv.funCongrLeft E E e
  have hmap : IsTotallyIsotropicSubmodule J (U.map L.toLinearMap) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    exact (skewHermitianPairing_reindex e J u v).symm ▸ hU u hu v hv
  simpa [LinearEquiv.finrank_map_eq] using hk (U.map L.toLinearMap) hmap

private theorem finrank_le_succ_of_fromBlocks_hyperbolic {E n : Type*} [Fintype n]
    [Field E] [StarRing E] (J : Matrix n n E) {c : E} (hc : c ≠ 0) {k : ℕ}
    (hk : ∀ U' : Submodule E (n → E), IsTotallyIsotropicSubmodule J U' → Module.finrank E U' ≤ k)
    (U : Submodule E (n ⊕ Fin 2 → E))
    (hU : IsTotallyIsotropicSubmodule
      (Matrix.fromBlocks J 0 0 (c • hyperbolicSkewGram E)) U) :
    Module.finrank E U ≤ k + 1 := by
  have hpair : ∀ u v : n ⊕ Fin 2 → E,
      skewHermitianPairing (Matrix.fromBlocks J 0 0 (c • hyperbolicSkewGram E)) u v =
        skewHermitianPairing J (u ∘ Sum.inl) (v ∘ Sum.inl) +
          (star (u (Sum.inr 0)) * (c * v (Sum.inr 1)) +
            star (u (Sum.inr 1)) * (-(c * v (Sum.inr 0)))) := by
    intro u v; rw [skewHermitianPairing_apply, skewHermitianPairing_apply]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.star_apply,
      Function.comp_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add]
    congr 1
    simp only [Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, hyperbolicSkewGram_zero_zero,
      hyperbolicSkewGram_zero_one, hyperbolicSkewGram_one_zero, hyperbolicSkewGram_one_one]; ring
  let projR1 : U →ₗ[E] E :=
    { toFun := fun u ↦ u.1 (Sum.inr 1), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let K : Submodule E U := LinearMap.ker projR1
  let projL : K →ₗ[E] (n → E) :=
    { toFun := fun u a ↦ u.1.1 (Sum.inl a), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hrangeL_le : Module.finrank E (LinearMap.range projL) ≤ k := by
    apply hk (LinearMap.range projL); rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    have hu1 : u.1.1 (Sum.inr 1) = 0 := u.2
    have hv1 : v.1.1 (Sum.inr 1) = 0 := v.2
    have h0 := hU u.1.1 u.1.2 v.1.1 v.1.2
    rw [hpair, hu1, hv1] at h0
    simp only [mul_zero, star_zero, zero_mul, add_zero] at h0
    exact h0
  have hrn1 := finrank_range_add_ker projR1
  have hrn2 := finrank_range_add_ker projL
  by_cases hR : LinearMap.range projR1 = ⊥
  · have hr1_zero : Module.finrank E (LinearMap.range projR1) = 0 := by rw [hR, finrank_bot]
    let projR0 : LinearMap.ker projL →ₗ[E] E :=
      { toFun := fun u ↦ u.1.1.1 (Sum.inr 0)
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hprojR0_inj : Function.Injective projR0 := fun u v huv ↦ by
      ext s; rcases s with a | b
      · have hua : u.1.1.1 (Sum.inl a) = 0 := congr_fun u.2 a
        have hva : v.1.1.1 (Sum.inl a) = 0 := congr_fun v.2 a
        rw [hua, hva]
      · fin_cases b
        · exact huv
        · exact (u.1.2 : u.1.1.1 (Sum.inr 1) = 0).trans (v.1.2 : v.1.1.1 (Sum.inr 1) = 0).symm
    have hkerL_le : Module.finrank E (LinearMap.ker projL) ≤ 1 := by
      simpa [Module.finrank_self] using LinearMap.finrank_le_finrank_of_injective hprojR0_inj
    change Module.finrank E (LinearMap.range projR1) + Module.finrank E K =
      Module.finrank E U at hrn1
    omega
  · have hr1_le : Module.finrank E (LinearMap.range projR1) ≤ 1 := by
      simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range projR1)
    obtain ⟨_, ⟨u₀, rfl⟩, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hR
    have hkerL_bot : LinearMap.ker projL = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro u hu
      have huL : u.1.1 ∘ Sum.inl = 0 := hu
      have hu1 : u.1.1 (Sum.inr 1) = 0 := u.2
      have h0 := hU u₀.1 u₀.2 u.1.1 u.1.2
      rw [hpair, huL, skewHermitianPairing_zero_right, hu1, mul_zero, mul_zero,
        zero_add, zero_add] at h0
      have hu0 : u.1.1 (Sum.inr 0) = 0 := (mul_eq_zero.mp (neg_eq_zero.mp
        ((mul_eq_zero.mp h0).resolve_left (star_ne_zero.mpr hy_ne)))).resolve_left hc
      ext s; rcases s with a | b
      · exact congr_fun huL a
      · fin_cases b
        · exact hu0
        · exact hu1
    have hkerL_zero : Module.finrank E (LinearMap.ker projL) = 0 := by rw [hkerL_bot, finrank_bot]
    change Module.finrank E (LinearMap.range projR1) + Module.finrank E K =
      Module.finrank E U at hrn1
    omega

private theorem wittTowerStepGram_apply {E : Type*} [Zero E] [One E] [Neg E] {n : ℕ}
    (J : Matrix (Fin n) (Fin n) E) (i j : Fin (n + 2)) :
    wittTowerStepGram J i j =
      Matrix.fromBlocks J 0 0 (hyperbolicSkewGram E)
        ((finSumFinEquiv (m := n) (n := 2)).symm i)
        ((finSumFinEquiv (m := n) (n := 2)).symm j) := rfl

private theorem doubledWittGram_succ_left {E : Type*} [CommRing E]
    (P : ComplementaryWittPair E) (rPlus rMinus : ℕ) :
    ∃ e : (Fin (P.plusKernelDim + 2 * rPlus) ⊕ Fin (P.minusKernelDim + 2 * rMinus)) ⊕ Fin 2 ≃
        Fin (P.plusKernelDim + 2 * (rPlus + 1)) ⊕ Fin (P.minusKernelDim + 2 * rMinus),
      doubledWittGram P (rPlus + 1) rMinus =
        Matrix.reindex e e
          (Matrix.fromBlocks (doubledWittGram P rPlus rMinus) 0 0
            ((1 : E) • hyperbolicSkewGram E)) := by
  let e₁ : (Fin (P.plusKernelDim + 2 * rPlus) ⊕ Fin (P.minusKernelDim + 2 * rMinus)) ⊕ Fin 2 ≃
      (Fin (P.plusKernelDim + 2 * rPlus) ⊕ Fin 2) ⊕ Fin (P.minusKernelDim + 2 * rMinus) :=
    { toFun := fun | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
                   | Sum.inl (Sum.inr b) => Sum.inr b | Sum.inr c => Sum.inl (Sum.inr c)
      invFun := fun | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
                    | Sum.inl (Sum.inr c) => Sum.inr c | Sum.inr b => Sum.inl (Sum.inr b)
      left_inv := fun s ↦ by rcases s with (a | b) | c <;> rfl
      right_inv := fun s ↦ by rcases s with (a | c) | b <;> rfl }
  let e := e₁.trans (Equiv.sumCongr finSumFinEquiv (Equiv.refl _))
  refine ⟨e, Matrix.ext fun i j ↦ ?_⟩
  let eqv := finSumFinEquiv (m := P.plusKernelDim + 2 * rPlus) (n := 2)
  rcases i with a | b <;> rcases j with a' | b'
  · rcases eqv.surjective a with ⟨sa, rfl⟩; rcases eqv.surjective a' with ⟨sa', rfl⟩
    rcases sa with x | y <;> rcases sa' with x' | y' <;>
      simp [e, e₁, eqv, doubledWittGram, wittTowerStepGram_apply]
  · rcases eqv.surjective a with ⟨sa, rfl⟩
    rcases sa with x | y <;> simp [e, e₁, eqv, doubledWittGram]
  · rcases eqv.surjective a' with ⟨sa', rfl⟩
    rcases sa' with x' | y' <;> simp [e, e₁, eqv, doubledWittGram]
  · simp [e, e₁, doubledWittGram]

private theorem doubledWittGram_succ_right {E : Type*} [CommRing E]
    (P : ComplementaryWittPair E) (rPlus rMinus : ℕ) :
    ∃ e : (Fin (P.plusKernelDim + 2 * rPlus) ⊕ Fin (P.minusKernelDim + 2 * rMinus)) ⊕ Fin 2 ≃
        Fin (P.plusKernelDim + 2 * rPlus) ⊕ Fin (P.minusKernelDim + 2 * (rMinus + 1)),
      doubledWittGram P rPlus (rMinus + 1) =
        Matrix.reindex e e
          (Matrix.fromBlocks (doubledWittGram P rPlus rMinus) 0 0
            ((-1 : E) • hyperbolicSkewGram E)) := by
  let e : (Fin (P.plusKernelDim + 2 * rPlus) ⊕ Fin (P.minusKernelDim + 2 * rMinus)) ⊕ Fin 2 ≃
      Fin (P.plusKernelDim + 2 * rPlus) ⊕ Fin (P.minusKernelDim + 2 * (rMinus + 1)) :=
    (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv)
  refine ⟨e, Matrix.ext fun i j ↦ ?_⟩
  let eqv := finSumFinEquiv (m := P.minusKernelDim + 2 * rMinus) (n := 2)
  rcases i with a | b <;> rcases j with a' | b'
  · simp [e, doubledWittGram]
  · rcases eqv.surjective b' with ⟨sb', rfl⟩
    rcases sb' with x' | y' <;> simp [e, eqv, doubledWittGram]
  · rcases eqv.surjective b with ⟨sb, rfl⟩
    rcases sb with x | y <;> simp [e, eqv, doubledWittGram]
  · rcases eqv.surjective b with ⟨sb, rfl⟩; rcases eqv.surjective b' with ⟨sb', rfl⟩
    rcases sb with x | y <;> rcases sb' with x' | y' <;>
      simp [e, eqv, doubledWittGram, wittTowerStepGram_apply]

/-- **Doubled-Space Witt-Index Upper Bound**: over any field `E` with involution, when `P` is a
complementary Witt pair (so the `2`-dimensional doubled kernel `W₀⁺ ⊕ (-W₀⁻)` is anisotropic),
every totally isotropic submodule `U` of `doubledWittGram P rPlus rMinus` has dimension at most
`doubledWittIndex rPlus rMinus = rPlus + rMinus`. -/
theorem finrank_le_doubledWittIndex_of_isTotallyIsotropic {E : Type*} [Field E] [StarRing E]
    {P : ComplementaryWittPair E} (hP : IsComplementaryWittPair P) (rPlus rMinus : ℕ)
    (U : Submodule E
      (Fin (P.plusKernelDim + 2 * rPlus) ⊕ Fin (P.minusKernelDim + 2 * rMinus) → E))
    (hU : IsTotallyIsotropicSubmodule (doubledWittGram P rPlus rMinus) U) :
    Module.finrank E U ≤ doubledWittIndex rPlus rMinus := by
  rw [doubledWittIndex_def]
  induction rPlus generalizing rMinus with
  | zero =>
    induction rMinus with
    | zero =>
      have hbot : U = ⊥ := by
        rw [Submodule.eq_bot_iff]; exact fun u hu ↦ hP.2.2.2.2.1 u (hU u hu u hu)
      simp [hbot]
    | succ rMinus ih =>
      obtain ⟨e, he⟩ := doubledWittGram_succ_right P 0 rMinus
      rw [he] at hU
      have hle := finrank_le_of_isTotallyIsotropic_reindex e _
        (fun U' hU' ↦ finrank_le_succ_of_fromBlocks_hyperbolic (doubledWittGram P 0 rMinus)
          (neg_ne_zero.mpr (one_ne_zero (α := E))) ih U' hU') U hU
      omega
  | succ rPlus ih =>
    obtain ⟨e, he⟩ := doubledWittGram_succ_left P rPlus rMinus
    rw [he] at hU
    have hle := finrank_le_of_isTotallyIsotropic_reindex e _
      (fun U' hU' ↦ finrank_le_succ_of_fromBlocks_hyperbolic (doubledWittGram P rPlus rMinus)
        (one_ne_zero (α := E)) (ih rMinus) U' hU') U hU
    omega

/-- **Kudla-Rallis Doubled-Space Seesaw Lower Bound** (Sun-Zhu 2015, Section 7): for any
complementary Witt pair `P` over a field `E` with involution, an injective linear embedding
`ι : V ↪ W_{r⁺}⁺ ⊕ (-W_{r⁻}⁻)` of an `m`-dimensional `E`-vector space `V` onto a totally
isotropic subspace for `doubledWittGram P rPlus rMinus` forces `m ≤ r⁺ + r⁻` and
`2 * m + 2 ≤ P.plusAmbDim rPlus + P.minusAmbDim rMinus`. -/
theorem sunZhu_lower_bound {E V : Type*} [Field E] [StarRing E] [AddCommGroup V] [Module E V]
    {P : ComplementaryWittPair E} (hP : IsComplementaryWittPair P)
    (hdim : Module.finrank E V = P.sourceDim) {rPlus rMinus : ℕ}
    (ι : V →ₗ[E]
      (Fin (P.plusKernelDim + 2 * rPlus) ⊕ Fin (P.minusKernelDim + 2 * rMinus) → E))
    (hι_inj : Function.Injective ι)
    (hι_iso : IsTotallyIsotropicSubmodule (doubledWittGram P rPlus rMinus)
      (LinearMap.range ι)) :
    P.sourceDim ≤ rPlus + rMinus ∧
      2 * P.sourceDim + 2 ≤ P.plusAmbDim rPlus + P.minusAmbDim rMinus := by
  have hle_range : Module.finrank E (LinearMap.range ι) ≤ rPlus + rMinus := by
    have h := finrank_le_doubledWittIndex_of_isTotallyIsotropic hP rPlus rMinus
      (LinearMap.range ι) hι_iso
    rwa [doubledWittIndex_def] at h
  have hrange_eq : Module.finrank E (LinearMap.range ι) = P.sourceDim := by
    rw [LinearMap.finrank_range_of_inj hι_inj, hdim]
  have hker := hP.2.1
  rw [ComplementaryWittPair.plusAmb_def, ComplementaryWittPair.minusAmb_def]
  exact ⟨by omega, by omega⟩

/-! ### Conservation arithmetic and strict exclusive middle-dimension dichotomy -/

/-- **Strict Exclusive Middle-Dimension Dichotomy** (arithmetic form): whenever
`mPlus + mMinus = 2 * m + 2` and `mPlus ≡ m (mod 2)`, one and only one of `(mPlus, mMinus)` lies
at or below `m`, while the other is at least `m + 2`. -/
theorem middle_dim_exclusive_dichotomy {m mPlus mMinus : ℕ}
    (hsum : mPlus + mMinus = 2 * m + 2) (hpar : mPlus % 2 = m % 2) :
    (mPlus ≤ m ∧ m + 2 ≤ mMinus) ∨ (mMinus ≤ m ∧ m + 2 ≤ mPlus) := by
  by_cases hle : mPlus ≤ m
  · exact Or.inl ⟨hle, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

/-- At least one of the two coherent first-occurrence dimensions is at most `m`. -/
theorem middle_dimension_or {m mPlus mMinus : ℕ}
    (hsum : mPlus + mMinus = 2 * m + 2) (hpar : mPlus % 2 = m % 2) :
    mPlus ≤ m ∨ mMinus ≤ m :=
  (middle_dim_exclusive_dichotomy hsum hpar).elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)

/-- Never can both first-occurrence dimensions be at most `m` when `mPlus + mMinus = 2 * m + 2`. -/
theorem middle_dimension_not_both {m mPlus mMinus : ℕ}
    (hsum : mPlus + mMinus = 2 * m + 2) :
    ¬ (mPlus ≤ m ∧ mMinus ≤ m) := fun ⟨h1, h2⟩ ↦ by omega

/-- Equal-rank `U(m) → U(m)` lift criterion: `mPlus = m` iff `mMinus = m + 2`, and symmetrically
`mMinus = m` iff `mPlus = m + 2`. -/
theorem equal_rank_lift_iff {m mPlus mMinus : ℕ} (hsum : mPlus + mMinus = 2 * m + 2) :
    (mPlus = m ↔ mMinus = m + 2) ∧ (mMinus = m ↔ mPlus = m + 2) :=
  ⟨⟨fun _ ↦ by omega, fun _ ↦ by omega⟩, ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩⟩

/-- Translating exact first-occurrence index conservation `r⁺(π) + r⁻(π) = m` into target
dimension conservation `m(π, W⁺) + m(π, W⁻) = 2 * m + 2` for any complementary Witt pair `P`. -/
theorem firstOccurrenceDim_sum_of_index_sum {E G R V MPlus MMinus N : Type*}
    [CommRing E] [StarRing E] [Group G] [Semiring R] [AddCommMonoid V] [Module R V]
    [AddCommMonoid MPlus] [Module R MPlus] [AddCommMonoid MMinus] [Module R MMinus]
    [AddCommMonoid N] [Module R N] {P : ComplementaryWittPair E}
    (hP : IsComplementaryWittPair P) (α : G →* (V →ₗ[R] V))
    (ρPlus : G →* (MPlus →ₗ[R] MPlus)) (ρMinus : G →* (MMinus →ₗ[R] MMinus))
    (π : G →* (N →ₗ[R] N)) (hPlus : ∃ r, HasNonzeroThetaLift α ρPlus π r)
    (hMinus : ∃ r, HasNonzeroThetaLift α ρMinus π r)
    (hsum : firstOccurrenceIndex α ρPlus π hPlus + firstOccurrenceIndex α ρMinus π hMinus =
      P.sourceDim) :
    firstOccurrenceDim P.plusKernelDim α ρPlus π hPlus +
        firstOccurrenceDim P.minusKernelDim α ρMinus π hMinus =
      2 * P.sourceDim + 2 := by
  have hker := hP.2.1
  rw [firstOccurrenceDim_def, firstOccurrenceDim_def]; omega

/-- **Sun-Zhu Middle-Dimension Dichotomy** for coherent complementary Witt towers:
given exact first-occurrence index conservation `r⁺(π) + r⁻(π) = m` and `HasCoherentParity P`,
one tower lifts `π` at dimension `≤ m` and the complementary tower first lifts `π` at dimension
`≥ m + 2`. -/
theorem sunZhu_middle_dichotomy {E G R V MPlus MMinus N : Type*} [CommRing E] [StarRing E]
    [Group G] [Semiring R] [AddCommMonoid V] [Module R V]
    [AddCommMonoid MPlus] [Module R MPlus] [AddCommMonoid MMinus] [Module R MMinus]
    [AddCommMonoid N] [Module R N] {P : ComplementaryWittPair E}
    (hP : IsComplementaryWittPair P) (hCoh : HasCoherentParity P)
    (α : G →* (V →ₗ[R] V)) (ρPlus : G →* (MPlus →ₗ[R] MPlus))
    (ρMinus : G →* (MMinus →ₗ[R] MMinus)) (π : G →* (N →ₗ[R] N))
    (hPlus : ∃ r, HasNonzeroThetaLift α ρPlus π r)
    (hMinus : ∃ r, HasNonzeroThetaLift α ρMinus π r)
    (hsum : firstOccurrenceIndex α ρPlus π hPlus + firstOccurrenceIndex α ρMinus π hMinus =
      P.sourceDim) :
    (firstOccurrenceDim P.plusKernelDim α ρPlus π hPlus ≤ P.sourceDim ∧
        P.sourceDim + 2 ≤ firstOccurrenceDim P.minusKernelDim α ρMinus π hMinus) ∨
      (firstOccurrenceDim P.minusKernelDim α ρMinus π hMinus ≤ P.sourceDim ∧
        P.sourceDim + 2 ≤ firstOccurrenceDim P.plusKernelDim α ρPlus π hPlus) :=
  middle_dim_exclusive_dichotomy
    (firstOccurrenceDim_sum_of_index_sum hP α ρPlus ρMinus π hPlus hMinus hsum)
    (by rw [firstOccurrenceDim_mod_two, hCoh.1])

/-- Exclusive middle-boundary corollary for `firstOccurrenceDim`: one and only one of the two
equal-parity complementary Witt towers lifts `π` at or below dimension `m`. -/
theorem sunZhu_exclusive_below_middle {E G R V MPlus MMinus N : Type*} [CommRing E] [StarRing E]
    [Group G] [Semiring R] [AddCommMonoid V] [Module R V]
    [AddCommMonoid MPlus] [Module R MPlus] [AddCommMonoid MMinus] [Module R MMinus]
    [AddCommMonoid N] [Module R N] {P : ComplementaryWittPair E}
    (hP : IsComplementaryWittPair P) (hCoh : HasCoherentParity P)
    (α : G →* (V →ₗ[R] V)) (ρPlus : G →* (MPlus →ₗ[R] MPlus))
    (ρMinus : G →* (MMinus →ₗ[R] MMinus)) (π : G →* (N →ₗ[R] N))
    (hPlus : ∃ r, HasNonzeroThetaLift α ρPlus π r)
    (hMinus : ∃ r, HasNonzeroThetaLift α ρMinus π r)
    (hsum : firstOccurrenceIndex α ρPlus π hPlus + firstOccurrenceIndex α ρMinus π hMinus =
      P.sourceDim) :
    (firstOccurrenceDim P.plusKernelDim α ρPlus π hPlus ≤ P.sourceDim ∨
        firstOccurrenceDim P.minusKernelDim α ρMinus π hMinus ≤ P.sourceDim) ∧
      ¬ (firstOccurrenceDim P.plusKernelDim α ρPlus π hPlus ≤ P.sourceDim ∧
          firstOccurrenceDim P.minusKernelDim α ρMinus π hMinus ≤ P.sourceDim) := by
  have hcons := firstOccurrenceDim_sum_of_index_sum hP α ρPlus ρMinus π hPlus hMinus hsum
  exact ⟨middle_dimension_or hcons (by rw [firstOccurrenceDim_mod_two, hCoh.1]),
    middle_dimension_not_both hcons⟩

/-! ### Unitary Householder reflections and Kudla's determinant-twist duality -/

/-- Algebraic rank-one perturbation `I_m - s • (v ⊗ vᵀ)` representing a Householder reflection
when `s * (v ⬝ᵥ v) = 2`. -/
@[expose] def householderMat {m : ℕ} {R : Type*} [CommRing R] (v : Fin m → R) (s : R) :
    Matrix (Fin m) (Fin m) R :=
  1 - s • Matrix.vecMulVec v v

/-- Action of `householderMat v s` on any vector `w : Fin m → R`. -/
theorem householderMat_mulVec {m : ℕ} {R : Type*} [CommRing R] (v w : Fin m → R) (s : R) :
    (householderMat v s).mulVec w = w - (s * (v ⬝ᵥ w)) • v := by
  unfold householderMat; rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]; ext i
  simp only [Pi.sub_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
    smul_eq_mul]
  have hsum : ∑ j : Fin m, v i * v j * w j = v i * ∑ j : Fin m, v j * w j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]; ring

/-- `householderMat v s` fixes every vector `w` orthogonal to `v` (`v ⬝ᵥ w = 0`). -/
theorem householderMat_mulVec_of_ortho {m : ℕ} {R : Type*} [CommRing R]
    {v w : Fin m → R} (s : R) (hw : v ⬝ᵥ w = 0) :
    (householderMat v s).mulVec w = w := by
  rw [householderMat_mulVec, hw, mul_zero, zero_smul, sub_zero]

/-- When `s * (v ⬝ᵥ v) = 2`, `householderMat v s` negates `v`. -/
theorem householderMat_mulVec_self {m : ℕ} {R : Type*} [CommRing R]
    {v : Fin m → R} {s : R} (hs : s * (v ⬝ᵥ v) = 2) :
    (householderMat v s).mulVec v = -v := by
  rw [householderMat_mulVec, hs]
  ext i; simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring

/-- `householderMat v s` is symmetric (`(householderMat v s)ᵀ = householderMat v s`). -/
@[scoped simp] theorem householderMat_transpose {m : ℕ} {R : Type*} [CommRing R]
    (v : Fin m → R) (s : R) :
    (householderMat v s).transpose = householderMat v s := by
  ext i j; simp [householderMat, Matrix.one_apply, Matrix.vecMulVec_apply, mul_comm, eq_comm]

/-- When `s * (v ⬝ᵥ v) = 2`, `householderMat v s` is an involution (`H * H = 1`). -/
theorem householderMat_mul_self {m : ℕ} {R : Type*} [CommRing R]
    {v : Fin m → R} {s : R} (hs : s * (v ⬝ᵥ v) = 2) :
    householderMat v s * householderMat v s = 1 := by
  ext i k
  simp only [householderMat, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hvv : (Matrix.vecMulVec v v * Matrix.vecMulVec v v) i k =
      (v ⬝ᵥ v) * Matrix.vecMulVec v v i k := by
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hvv]
  calc (1 : Matrix (Fin m) (Fin m) R) i k - s * Matrix.vecMulVec v v i k -
        s * (Matrix.vecMulVec v v i k - s * ((v ⬝ᵥ v) * Matrix.vecMulVec v v i k))
      = (1 : Matrix (Fin m) (Fin m) R) i k +
          s * ((s * (v ⬝ᵥ v) - 2) * Matrix.vecMulVec v v i k) := by ring
    _ = (1 : Matrix (Fin m) (Fin m) R) i k := by rw [hs]; ring

/-- Under `[TrivialStar R]`, `householderMat v s` belongs to `Matrix.unitaryGroup (Fin m) R`
whenever `s * (v ⬝ᵥ v) = 2`. -/
theorem householderMat_mem_unitaryGroup {m : ℕ} {R : Type*} [CommRing R]
    [StarRing R] [TrivialStar R] {v : Fin m → R} {s : R} (hs : s * (v ⬝ᵥ v) = 2) :
    householderMat v s ∈ Matrix.unitaryGroup (Fin m) R := by
  have hct : star (householderMat v s) = householderMat v s := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      householderMat_transpose]
  rw [Matrix.mem_unitaryGroup_iff, hct]; exact householderMat_mul_self hs

/-- **Sylvester / Weinstein-Aronszajn Determinant Formula** for `householderMat`:
over every commutative ring `R`, `(householderMat v s).det = 1 - s * (v ⬝ᵥ v)`. -/
theorem det_householderMat_eq {m : ℕ} {R : Type*} [CommRing R] (v : Fin m → R) (s : R) :
    (householderMat v s).det = 1 - s * (v ⬝ᵥ v) := by
  let B : Matrix (Fin m) (Fin 2) R := Matrix.of fun i j ↦ if (j : ℕ) = 0 then s * v i else 0
  let C : Matrix (Fin 2) (Fin m) R := Matrix.of fun j i ↦ if (j : ℕ) = 0 then v i else 0
  have hBC : (1 : Matrix (Fin m) (Fin m) R) - B * C = householderMat v s := Matrix.ext fun i j ↦ by
    simp [B, C, householderMat, Matrix.mul_apply, Matrix.vecMulVec_apply, mul_assoc]
  have hprod₁ : Matrix.fromBlocks (1 - B * C) B 0 (1 : Matrix (Fin 2) (Fin 2) R) *
      Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) R) 0 C 1 = Matrix.fromBlocks 1 B C 1 := by
    simp [Matrix.fromBlocks_multiply]
  have hprod₂ : Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) R) 0 C 1 *
      Matrix.fromBlocks 1 B 0 ((1 : Matrix (Fin 2) (Fin 2) R) - C * B) =
        Matrix.fromBlocks 1 B C 1 := by simp [Matrix.fromBlocks_multiply]
  have hdet₁ : (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) R) B C 1).det =
      (householderMat v s).det := by
    rw [← hprod₁, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
      hBC, Matrix.det_one, Matrix.det_one]; ring
  have hdet₂ :
      (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) R) B C 1).det = 1 - s * (v ⬝ᵥ v) := by
    have hsum : ∑ j : Fin m, v j * (s * v j) = s * ∑ j : Fin m, v j * v j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [← hprod₂, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, Matrix.det_one, one_mul, Matrix.det_fin_two]
    simp [Matrix.mul_apply, C, B, dotProduct, hsum]
  exact hdet₁.symm.trans hdet₂

/-- When `s * (v ⬝ᵥ v) = 2`, `(householderMat v s).det = -1`. -/
theorem det_householderMat_of_mul_eq_two {m : ℕ} {R : Type*} [CommRing R]
    {v : Fin m → R} {s : R} (hs : s * (v ⬝ᵥ v) = 2) :
    (householderMat v s).det = -1 := by rw [det_householderMat_eq, hs]; ring

/-- Over a linearly ordered field `F` with trivial star, whenever `r < m`, every `r`-tuple of
vectors `X : Fin r → (Fin m → F)` is pointwise fixed by some unitary reflection `U ∈ U(m, F)`
with `U.1.det = -1`. -/
theorem exists_unitary_fix_det_neg_one {m r : ℕ} {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [StarRing F] [TrivialStar F] (hr : r < m)
    (X : Fin r → (Fin m → F)) :
    ∃ U : Matrix.unitaryGroup (Fin m) F,
      configAct (stdUnitaryRep m F) r U X = X ∧ U.1.det = -1 := by
  let cfgDot : (Fin m → F) →ₗ[F] (Fin r → F) :=
    { toFun := fun w j ↦ X j ⬝ᵥ w
      map_add' := fun u w ↦ funext fun j ↦ dotProduct_add (X j) u w
      map_smul' := fun c w ↦ funext fun j ↦ by simp [dotProduct_smul] }
  have hker_ne : LinearMap.ker cfgDot ≠ ⊥ := fun hbot ↦ by
    have hfr := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
    rw [Module.finrank_fin_fun F, Module.finrank_fin_fun F] at hfr; omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
  have hpos : 0 < v ⬝ᵥ v := Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j))
    ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  let s : F := 2 * (v ⬝ᵥ v)⁻¹
  have hs : s * (v ⬝ᵥ v) = 2 := by
    dsimp [s]; rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), mul_one]
  refine ⟨⟨householderMat v s, householderMat_mem_unitaryGroup hs⟩, ?_,
    det_householderMat_of_mul_eq_two hs⟩
  ext j k
  exact congr_fun (householderMat_mulVec_of_ortho s (by
    rw [dotProduct_comm]; exact congr_fun hv_mem j)) k

/-- Under `[TrivialStar R]`, every `g ∈ Matrix.unitaryGroup (Fin m) R` has
`g.1.det * g.1.det = 1`. -/
@[scoped simp] theorem unitary_det_mul_self {m : ℕ} {R : Type*} [CommRing R]
    [StarRing R] [TrivialStar R] (g : Matrix.unitaryGroup (Fin m) R) :
    g.1.det * g.1.det = 1 := by
  have hmem := Matrix.mem_unitaryGroup_iff'.mp g.2
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hmem
  calc g.1.det * g.1.det = (g.1.transpose * g.1).det := by rw [Matrix.det_mul, Matrix.det_transpose]
    _ = 1 := by rw [hmem, Matrix.det_one]

/-- Under `[TrivialStar R]`, `Matrix.unitaryGroup (Fin m) R` preserves `u ⬝ᵥ w`. -/
theorem unitary_mulVec_dotProduct {m : ℕ} {R : Type*} [CommRing R]
    [StarRing R] [TrivialStar R] (g : Matrix.unitaryGroup (Fin m) R) (u w : Fin m → R) :
    (g.1.mulVec u) ⬝ᵥ (g.1.mulVec w) = u ⬝ᵥ w := by
  have hmem := Matrix.mem_unitaryGroup_iff'.mp g.2
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hmem
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.mulVec_transpose,
    hmem, Matrix.transpose_one, Matrix.one_mulVec]

/-- Untwisted `1`-dimensional base module of `U(m, K)` for the positive Witt tower `W⁺`. -/
@[expose] def plusBaseRep (m : ℕ) (K : Type*) [CommRing K] [StarRing K] :
    Matrix.unitaryGroup (Fin m) K →* (K →ₗ[K] K) :=
  trivialLinearRep (Matrix.unitaryGroup (Fin m) K) K K

/-- Kudla's determinant-twisted `1`-dimensional base module of `U(m, K)` for the complementary
negative Witt tower `W⁻`. -/
@[expose] def minusBaseRep (m : ℕ) (K : Type*) [CommRing K] [StarRing K] :
    Matrix.unitaryGroup (Fin m) K →* (K →ₗ[K] K) :=
  detUnitaryRep m K

/-- Twisting any `K`-linear representation `π` of `U(m, K)` by `g ↦ g.1.det`. -/
@[expose] def detTwistRep {m : ℕ} {K N : Type*} [CommRing K] [StarRing K]
    [AddCommMonoid N] [Module K N]
    (π : Matrix.unitaryGroup (Fin m) K →* (N →ₗ[K] N)) :
    Matrix.unitaryGroup (Fin m) K →* (N →ₗ[K] N) where
  toFun g := g.1.det • π g
  map_one' := by simp
  map_mul' g₁ g₂ := LinearMap.ext fun x ↦ by
    change (g₁.1 * g₂.1).det • (π (g₁ * g₂)) x = g₁.1.det • (π g₁) (g₂.1.det • (π g₂) x)
    rw [Matrix.det_mul, π.map_mul]; change (g₁.1.det * g₂.1.det) • (π g₁) ((π g₂) x) = _
    rw [mul_smul, map_smul]

/-- Determinant-twisted standard representation `det ⊗ std` of `U(m, K)` (Howe rank `m - 1`). -/
@[expose] def detStdUnitaryRep (m : ℕ) (K : Type*) [CommRing K] [StarRing K] :
    Matrix.unitaryGroup (Fin m) K →* ((Fin m → K) →ₗ[K] (Fin m → K)) :=
  detTwistRep (stdUnitaryRep m K)

/-- Under `[TrivialStar K]`, `detTwistRep` is an involution (`det² = 1`). -/
@[scoped simp] theorem detTwistRep_detTwistRep {m : ℕ} {K N : Type*} [CommRing K]
    [StarRing K] [TrivialStar K] [AddCommMonoid N] [Module K N]
    (π : Matrix.unitaryGroup (Fin m) K →* (N →ₗ[K] N)) :
    detTwistRep (detTwistRep π) = π :=
  MonoidHom.ext fun g ↦ LinearMap.ext fun x ↦ by
    dsimp [detTwistRep]; rw [← mul_smul, unitary_det_mul_self g, one_smul]

/-- **Kudla's Splitting-Character Twist Duality**: under `[TrivialStar K]`, a linear map `T`
intertwines the negative-tower mixed representation (`minusBaseRep`) with `π` iff `T` intertwines
the positive-tower mixed representation (`plusBaseRep`) with `detTwistRep π`. -/
theorem hasThetaLift_minusBaseRep_iff {m : ℕ} {K N : Type*} [CommRing K]
    [StarRing K] [TrivialStar K] [AddCommMonoid N] [Module K N]
    (π : Matrix.unitaryGroup (Fin m) K →* (N →ₗ[K] N)) (r : ℕ) :
    HasNonzeroThetaLift (stdUnitaryRep m K) (minusBaseRep m K) π r ↔
      HasNonzeroThetaLift (stdUnitaryRep m K) (plusBaseRep m K) (detTwistRep π) r := by
  rw [hasNonzeroThetaLift_iff, hasNonzeroThetaLift_iff]
  refine ⟨fun ⟨T, hT, hne⟩ ↦ ⟨T, fun g ↦ mixedHom_ext fun X c ↦ ?_, hne⟩,
    fun ⟨T, hT, hne⟩ ↦ ⟨T, fun g ↦ mixedHom_ext fun X c ↦ ?_, hne⟩⟩
  · have heq := LinearMap.congr_fun (hT g) (mixedSingle X (g.1.det * c))
    simp only [LinearMap.comp_apply, mixedWeilRep_single, minusBaseRep, detUnitaryRep_apply,
      ← mul_assoc, unitary_det_mul_self g, one_mul] at heq
    change T (mixedWeilRep (stdUnitaryRep m K) (plusBaseRep m K) r g (mixedSingle X c)) =
      g.1.det • π g (T (mixedSingle X c))
    rw [mixedWeilRep_single, plusBaseRep, trivialLinearRep_apply, LinearMap.id_apply, heq,
      ← smul_eq_mul, ← smul_mixedSingle, map_smul, map_smul]
  · have heq := LinearMap.congr_fun (hT g) (mixedSingle X c)
    change T (mixedWeilRep (stdUnitaryRep m K) (plusBaseRep m K) r g (mixedSingle X c)) =
      g.1.det • π g (T (mixedSingle X c)) at heq
    rw [mixedWeilRep_single, plusBaseRep, trivialLinearRep_apply, LinearMap.id_apply] at heq
    change T (mixedWeilRep (stdUnitaryRep m K) (minusBaseRep m K) r g (mixedSingle X c)) =
      π g (T (mixedSingle X c))
    rw [mixedWeilRep_single, minusBaseRep, detUnitaryRep_apply, ← smul_eq_mul, ← smul_mixedSingle,
      map_smul, heq, ← mul_smul, unitary_det_mul_self g, one_smul]

/-! ### Exact complementary first-occurrence indices for Howe ranks `0, 1, m - 1, m` -/

/-- Over a linearly ordered field `F` with `[TrivialStar F]`, below `r = m`, `detUnitaryRep m F`
has NO nonzero theta lift in the positive tower `W⁺`. -/
theorem not_hasThetaLift_det_plus_of_lt {m r : ℕ} {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [StarRing F] [TrivialStar F] (hr : r < m) :
    ¬ HasNonzeroThetaLift (stdUnitaryRep m F) (plusBaseRep m F) (detUnitaryRep m F) r := by
  rintro ⟨T, hT, hne⟩; apply hne; refine mixedHom_ext fun X c ↦ ?_
  obtain ⟨U, hUX, hUdet⟩ := exists_unitary_fix_det_neg_one hr X
  have heq := LinearMap.congr_fun (hT U) (mixedSingle X c)
  change T (mixedWeilRep (stdUnitaryRep m F) (plusBaseRep m F) r U (mixedSingle X c)) =
    detUnitaryRep m F U (T (mixedSingle X c)) at heq
  rw [mixedWeilRep_single, plusBaseRep, trivialLinearRep_apply, LinearMap.id_apply, hUX,
    detUnitaryRep_apply, hUdet, neg_one_mul] at heq
  change T (mixedSingle X c) = 0; linarith

/-- Exact positive-tower first-occurrence index `r⁺(det) = m` for `detUnitaryRep m F` over a
linearly ordered field `F` with `[TrivialStar F]`. -/
theorem firstOccurrenceIndex_det_plus {m : ℕ} (F : Type*) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [StarRing F] [TrivialStar F] :
    firstOccurrenceIndex (stdUnitaryRep m F) (plusBaseRep m F) (detUnitaryRep m F)
      ⟨m, hasThetaLift_detUnitaryRep_at_rank m F⟩ = m :=
  (firstOccurrenceIndex_eq_iff _ _ _ _ _).mpr
    ⟨hasThetaLift_detUnitaryRep_at_rank m F, fun _ hr ↦ not_hasThetaLift_det_plus_of_lt hr⟩

/-- Under `[TrivialStar F] [Nontrivial F]`, `plusBaseRep m F` has a nonzero theta lift at `r = m`
in the negative tower `W⁻`. -/
theorem hasThetaLift_triv_minus_at_rank (m : ℕ) (F : Type*) [CommRing F]
    [StarRing F] [TrivialStar F] [Nontrivial F] :
    HasNonzeroThetaLift (stdUnitaryRep m F) (minusBaseRep m F) (plusBaseRep m F) m := by
  have htw : detTwistRep (plusBaseRep m F) = detUnitaryRep m F :=
    MonoidHom.ext fun g ↦ LinearMap.ext fun x ↦ by simp [detTwistRep, plusBaseRep]
  rw [hasThetaLift_minusBaseRep_iff, htw]; exact hasThetaLift_detUnitaryRep_at_rank m F

/-- Exact negative-tower first-occurrence index `r⁻(triv) = m` for `plusBaseRep m F` over a
linearly ordered field `F` with `[TrivialStar F]`. -/
theorem firstOccurrenceIndex_triv_minus {m : ℕ} (F : Type*) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [StarRing F] [TrivialStar F] :
    firstOccurrenceIndex (stdUnitaryRep m F) (minusBaseRep m F) (plusBaseRep m F)
      ⟨m, hasThetaLift_triv_minus_at_rank m F⟩ = m := by
  have htw : detTwistRep (plusBaseRep m F) = detUnitaryRep m F :=
    MonoidHom.ext fun g ↦ LinearMap.ext fun x ↦ by simp [detTwistRep, plusBaseRep]
  rw [firstOccurrenceIndex_eq_iff]
  refine ⟨hasThetaLift_triv_minus_at_rank m F, fun r hr ↦ ?_⟩
  rw [hasThetaLift_minusBaseRep_iff, htw]; exact not_hasThetaLift_det_plus_of_lt hr

/-- Under `[TrivialStar F] [Nontrivial F]`, `detUnitaryRep m F` has a nonzero theta lift at `r = 0`
in the negative tower `W⁻`. -/
theorem hasNonzeroThetaLift_det_minus_zero (m : ℕ) (F : Type*) [CommRing F]
    [StarRing F] [TrivialStar F] [Nontrivial F] :
    HasNonzeroThetaLift (stdUnitaryRep m F) (minusBaseRep m F) (detUnitaryRep m F) 0 := by
  have htw : detTwistRep (detUnitaryRep m F) = plusBaseRep m F :=
    MonoidHom.ext fun g ↦ LinearMap.ext fun x ↦ by
      change g.1.det * (g.1.det * x) = x; rw [← mul_assoc, unitary_det_mul_self g, one_mul]
  rw [hasThetaLift_minusBaseRep_iff, htw]
  exact hasThetaLift_trivialLinearRep_zero (stdUnitaryRep m F)

/-- Exact negative-tower first-occurrence index `r⁻(det) = 0` for `detUnitaryRep m F` under
`[TrivialStar F] [Nontrivial F]`. -/
theorem firstOccurrenceIndex_det_minus {m : ℕ} (F : Type*) [CommRing F]
    [StarRing F] [TrivialStar F] [Nontrivial F] :
    firstOccurrenceIndex (stdUnitaryRep m F) (minusBaseRep m F) (detUnitaryRep m F)
      ⟨0, hasNonzeroThetaLift_det_minus_zero m F⟩ = 0 :=
  (firstOccurrenceIndex_eq_iff _ _ _ _ _).mpr
    ⟨hasNonzeroThetaLift_det_minus_zero m F, fun _ hr ↦ by omega⟩

/-- Over a linearly ordered field `F` with `[TrivialStar F]`, below `r = l` (`1 + l = m`),
`stdUnitaryRep m F` has NO nonzero theta lift in `W⁻`. -/
theorem not_hasThetaLift_std_minus_of_lt {m l r : ℕ} {F : Type*} [Field F]
    [LinearOrder F] [IsStrictOrderedRing F] [StarRing F] [TrivialStar F]
    (hl : 1 + l = m) (hr : r < l) :
    ¬ HasNonzeroThetaLift (stdUnitaryRep m F) (minusBaseRep m F) (stdUnitaryRep m F) r := by
  rintro ⟨T, hT, hne⟩; apply hne; refine mixedHom_ext fun X c ↦ funext fun i ↦ ?_
  let X' : Fin (r + 1) → (Fin m → F) := Fin.snoc X (Pi.single i 1)
  obtain ⟨U, hUX', hUdet⟩ := exists_unitary_fix_det_neg_one (show r + 1 < m by omega) X'
  have hUX : configAct (stdUnitaryRep m F) r U X = X := funext fun j ↦ funext fun k ↦ by
    simpa [X', configAct_apply] using congr_fun (congr_fun hUX' (Fin.castSucc j)) k
  have hUi : U.1.mulVec (Pi.single i 1) = Pi.single i 1 := by
    simpa [X', configAct_apply] using congr_fun hUX' (Fin.last r)
  let w : Fin m → F := T (mixedSingle X c)
  have hfix_i : (U.1.mulVec w) i = w i := by
    have hdot := unitary_mulVec_dotProduct U w (Pi.single i 1)
    rwa [hUi, dotProduct_single, mul_one, dotProduct_single, mul_one] at hdot
  have heq := LinearMap.congr_fun (hT U) (mixedSingle X c)
  simp only [LinearMap.comp_apply, mixedWeilRep_single, minusBaseRep, detUnitaryRep_apply,
    hUdet, neg_one_mul, hUX, stdUnitaryRep_apply, Matrix.mulVecLin_apply] at heq
  have hlin : T (mixedSingle X (-c)) = -w := by
    dsimp [w]; rw [← neg_one_smul F c, ← smul_mixedSingle, map_smul, neg_one_smul]
  rw [hlin] at heq
  have hi_neg : -w i = (U.1.mulVec w) i := congr_fun heq i
  rw [hfix_i] at hi_neg; change w i = 0; linarith

/-- Under `[TrivialStar F] [Nontrivial F]`, at `r = l` (`1 + l = m`), `stdUnitaryRep m F` has a
nonzero theta lift in `W⁻` via the `(l + 1) × (l + 1)` cofactor determinant functional. -/
theorem hasThetaLift_std_minus_at_compl {m l : ℕ} {F : Type*} [CommRing F]
    [StarRing F] [TrivialStar F] [Nontrivial F] (hl : 1 + l = m) :
    HasNonzeroThetaLift (stdUnitaryRep m F) (minusBaseRep m F) (stdUnitaryRep m F) l := by
  have hl' : l + 1 = m := by omega
  let rowExt (Y : Fin l → (Fin m → F)) (w : Fin m → F) : Matrix (Fin m) (Fin m) F :=
    fun b ↦ Fin.snoc (α := fun _ ↦ Fin m → F) Y w (Fin.cast hl'.symm b)
  let cofac (Y : Fin l → (Fin m → F)) : Fin m → F := fun i ↦ (rowExt Y (Pi.single i 1)).det
  have hrow_update : ∀ (Y : Fin l → (Fin m → F)) (w : Fin m → F),
      rowExt Y w = (rowExt Y 0).updateRow (Fin.cast hl' (Fin.last l)) w := by
    intro Y w; ext b a
    by_cases hb : b = Fin.cast hl' (Fin.last l)
    · subst hb; rw [Matrix.updateRow_self]; dsimp [rowExt]; rw [Fin.snoc_last]
    · rw [Matrix.updateRow_ne hb]; dsimp [rowExt]
      have hb' : Fin.cast hl'.symm b ≠ Fin.last l :=
        fun h ↦ hb (by simpa using congrArg (Fin.cast hl') h)
      rcases Fin.eq_castSucc_or_eq_last (Fin.cast hl'.symm b) with ⟨j, hj⟩ | hlast
      · rw [hj, Fin.snoc_castSucc, Fin.snoc_castSucc]
      · exact False.elim (hb' hlast)
  have hcofac_dot : ∀ (Y : Fin l → (Fin m → F)) (w : Fin m → F),
      cofac Y ⬝ᵥ w = (rowExt Y w).det := by
    intro Y w
    let fY : (Fin m → F) →ₗ[F] F :=
      { toFun := fun u ↦ (rowExt Y u).det
        map_add' := fun u₁ u₂ ↦ by
          rw [hrow_update Y (u₁ + u₂), hrow_update Y u₁, hrow_update Y u₂, Matrix.det_updateRow_add]
        map_smul' := fun c u ↦ by
          rw [hrow_update Y (c • u), hrow_update Y u, Matrix.det_updateRow_smul]; rfl }
    have hw_sum : w = ∑ i : Fin m, w i • Pi.single i (1 : F) :=
      funext fun i ↦ by simp [Finset.sum_apply, Pi.single_apply]
    calc cofac Y ⬝ᵥ w = ∑ i : Fin m, w i * fY (Pi.single i 1) := by
          simp [cofac, fY, dotProduct, mul_comm]
      _ = fY (∑ i : Fin m, w i • Pi.single i 1) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ (fY.map_smul (w i) (Pi.single i 1)).symm
      _ = (rowExt Y w).det := congrArg fY hw_sum.symm
  have hrow_act : ∀ (g : Matrix.unitaryGroup (Fin m) F) (Y : Fin l → (Fin m → F)) (w : Fin m → F),
      (rowExt (configAct (stdUnitaryRep m F) l g Y) (g.1.mulVec w)).transpose =
        g.1 * (rowExt Y w).transpose := by
    intro g Y w; ext a b; rw [Matrix.transpose_apply, Matrix.mul_apply]; dsimp [rowExt]
    rcases Fin.eq_castSucc_or_eq_last (Fin.cast hl'.symm b) with ⟨j, hj⟩ | hlast
    · rw [hj, Fin.snoc_castSucc, configAct_apply, stdUnitaryRep_apply, Matrix.mulVecLin_apply]
      dsimp only [Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      change g.1 a x * Y j x =
        g.1 a x * (Fin.snoc (α := fun _ ↦ Fin m → F) Y w (Fin.cast hl'.symm b) x)
      rw [hj, Fin.snoc_castSucc]
    · rw [hlast, Fin.snoc_last]; dsimp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change g.1 a x * w x =
        g.1 a x * (Fin.snoc (α := fun _ ↦ Fin m → F) Y w (Fin.cast hl'.symm b) x)
      rw [hlast, Fin.snoc_last]
  have hcofac_equiv : ∀ (g : Matrix.unitaryGroup (Fin m) F) (Y : Fin l → (Fin m → F)),
      cofac (configAct (stdUnitaryRep m F) l g Y) = g.1.det • g.1.mulVec (cofac Y) := by
    intro g Y; ext i
    let w : Fin m → F := (star g.1).mulVec (Pi.single i 1)
    have hgw : g.1.mulVec w = Pi.single i 1 := by
      dsimp [w]; rw [Matrix.mulVec_mulVec, Matrix.mem_unitaryGroup_iff.mp g.2, Matrix.one_mulVec]
    have hL : cofac (configAct (stdUnitaryRep m F) l g Y) i = g.1.det * (rowExt Y w).det := by
      calc cofac (configAct (stdUnitaryRep m F) l g Y) i
            = cofac (configAct (stdUnitaryRep m F) l g Y) ⬝ᵥ (g.1.mulVec w) := by
                rw [hgw, dotProduct_single, mul_one]
        _ = (rowExt (configAct (stdUnitaryRep m F) l g Y) (g.1.mulVec w)).transpose.det := by
              rw [hcofac_dot, Matrix.det_transpose]
        _ = g.1.det * (rowExt Y w).det := by rw [hrow_act, Matrix.det_mul, Matrix.det_transpose]
    have hR : (g.1.det • g.1.mulVec (cofac Y)) i = g.1.det * (rowExt Y w).det := by
      calc (g.1.det • g.1.mulVec (cofac Y)) i
            = g.1.det * ((g.1.mulVec (cofac Y)) ⬝ᵥ (g.1.mulVec w)) := by
                rw [hgw, dotProduct_single, mul_one, Pi.smul_apply, smul_eq_mul]
        _ = g.1.det * (rowExt Y w).det := by
              rw [unitary_mulVec_dotProduct g (cofac Y) w, hcofac_dot]
    exact hL.trans hR.symm
  let T : SchrodingerMixedStep (Fin m → F) F l →ₗ[F] (Fin m → F) :=
    mixedLSum fun Y : Fin l → (Fin m → F) ↦ LinearMap.toSpanSingleton F (Fin m → F) (cofac Y)
  refine ⟨T, fun g ↦ mixedHom_ext fun Y c ↦ ?_, fun hzero ↦ ?_⟩
  · change T (mixedWeilRep (stdUnitaryRep m F) (minusBaseRep m F) l g (mixedSingle Y c)) =
      stdUnitaryRep m F g (T (mixedSingle Y c))
    simp only [T, mixedWeilRep_single, minusBaseRep, detUnitaryRep_apply, mixedLSum_single,
      LinearMap.toSpanSingleton_apply, hcofac_equiv, stdUnitaryRep_apply,
      Matrix.mulVecLin_apply, Matrix.mulVec_smul]
    rw [← mul_smul, mul_right_comm, unitary_det_mul_self g, one_mul]
  · let Y₀ : Fin l → (Fin m → F) := fun j ↦ Pi.single (Fin.cast hl' (Fin.castSucc j)) 1
    let i₀ : Fin m := Fin.cast hl' (Fin.last l)
    have hid : rowExt Y₀ (Pi.single i₀ 1) = 1 := by
      ext b a; dsimp [rowExt, Y₀, i₀]
      rcases Fin.eq_castSucc_or_eq_last (Fin.cast hl'.symm b) with ⟨j, hj⟩ | hlast
      · rw [hj, Fin.snoc_castSucc, show Fin.cast hl' (Fin.castSucc j) = b by
          simpa using congrArg (Fin.cast hl') hj.symm]
        simp [Pi.single_apply, Matrix.one_apply, eq_comm]
      · rw [hlast, Fin.snoc_last, show Fin.cast hl' (Fin.last l) = b by
          simpa using congrArg (Fin.cast hl') hlast.symm]
        simp [Pi.single_apply, Matrix.one_apply, eq_comm]
    have hval := congr_fun (LinearMap.congr_fun hzero (mixedSingle Y₀ (1 : F))) i₀
    simp [T, cofac, hid] at hval

/-- Exact negative-tower first-occurrence index `r⁻(std) = l` (`1 + l = m`) for
`stdUnitaryRep m F` over a linearly ordered field `F` with `[TrivialStar F]`. -/
theorem firstOccurrenceIndex_std_minus {m l : ℕ} (F : Type*) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [StarRing F] [TrivialStar F] (hl : 1 + l = m) :
    firstOccurrenceIndex (stdUnitaryRep m F) (minusBaseRep m F) (stdUnitaryRep m F)
      ⟨l, hasThetaLift_std_minus_at_compl hl⟩ = l :=
  (firstOccurrenceIndex_eq_iff _ _ _ _ _).mpr
    ⟨hasThetaLift_std_minus_at_compl hl, fun _ hr ↦ not_hasThetaLift_std_minus_of_lt hl hr⟩

/-- Under `[TrivialStar F] [Nontrivial F]`, `detStdUnitaryRep m F` has nonzero theta lifts at
`r⁺ = l` and `r⁻ = 1` (`1 + l = m`, `m ≥ 2`). -/
theorem hasNonzeroThetaLift_detStd_pair {m l : ℕ} (F : Type*) [CommRing F]
    [StarRing F] [TrivialStar F] [Nontrivial F] (hm : 2 ≤ m) (hl : 1 + l = m) :
    HasNonzeroThetaLift (stdUnitaryRep m F) (plusBaseRep m F) (detStdUnitaryRep m F) l ∧
      HasNonzeroThetaLift (stdUnitaryRep m F) (minusBaseRep m F) (detStdUnitaryRep m F) 1 := by
  refine ⟨?_, ?_⟩
  · rw [detStdUnitaryRep, ← hasThetaLift_minusBaseRep_iff]; exact hasThetaLift_std_minus_at_compl hl
  · rw [hasThetaLift_minusBaseRep_iff, detStdUnitaryRep, detTwistRep_detTwistRep]
    exact hasNonzeroThetaLift_stdUnitaryRep_one hm F

/-- Exact complementary first-occurrence indices `(l, 1)` (`1 + l = m`, `m ≥ 2`) for
`detStdUnitaryRep m F` over a linearly ordered field `F` with `[TrivialStar F]`. -/
theorem firstOccurrenceIndex_detStd_pair {m l : ℕ} (F : Type*) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [StarRing F] [TrivialStar F] (hm : 2 ≤ m) (hl : 1 + l = m)
    (hPlus : ∃ r, HasNonzeroThetaLift (stdUnitaryRep m F) (plusBaseRep m F)
      (detStdUnitaryRep m F) r)
    (hMinus : ∃ r, HasNonzeroThetaLift (stdUnitaryRep m F) (minusBaseRep m F)
      (detStdUnitaryRep m F) r) :
    firstOccurrenceIndex (stdUnitaryRep m F) (plusBaseRep m F) (detStdUnitaryRep m F) hPlus = l ∧
      firstOccurrenceIndex (stdUnitaryRep m F) (minusBaseRep m F) (detStdUnitaryRep m F)
        hMinus = 1 := by
  have invTwo : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  have hPair := hasNonzeroThetaLift_detStd_pair F hm hl
  refine ⟨(firstOccurrenceIndex_eq_iff _ _ _ _ _).mpr ⟨hPair.1, fun r hr ↦ ?_⟩,
    (firstOccurrenceIndex_eq_iff _ _ _ _ _).mpr ⟨hPair.2, fun r hr ↦ ?_⟩⟩
  · rw [detStdUnitaryRep, ← hasThetaLift_minusBaseRep_iff]
    exact not_hasThetaLift_std_minus_of_lt hl hr
  · obtain rfl : r = 0 := by omega
    rw [hasThetaLift_minusBaseRep_iff, detStdUnitaryRep, detTwistRep_detTwistRep]
    exact @not_hasThetaLift_stdUnitaryRep_zero m F _ _ invTwo

/-! ### Unconditional Sun-Zhu conservation for Howe-rank families and ground realizations -/

private theorem index_and_dim_sum {E G R V MPlus MMinus N : Type*}
    [CommRing E] [StarRing E] [Group G] [Semiring R] [AddCommMonoid V] [Module R V]
    [AddCommMonoid MPlus] [Module R MPlus] [AddCommMonoid MMinus] [Module R MMinus]
    [AddCommMonoid N] [Module R N] {P : ComplementaryWittPair E}
    (hP : IsComplementaryWittPair P) {α : G →* (V →ₗ[R] V)}
    {ρPlus : G →* (MPlus →ₗ[R] MPlus)} {ρMinus : G →* (MMinus →ₗ[R] MMinus)}
    {π : G →* (N →ₗ[R] N)} {hPlus : ∃ r, HasNonzeroThetaLift α ρPlus π r}
    {hMinus : ∃ r, HasNonzeroThetaLift α ρMinus π r}
    (hsum : firstOccurrenceIndex α ρPlus π hPlus + firstOccurrenceIndex α ρMinus π hMinus =
      P.sourceDim) :
    firstOccurrenceIndex α ρPlus π hPlus + firstOccurrenceIndex α ρMinus π hMinus = P.sourceDim ∧
      firstOccurrenceDim P.plusKernelDim α ρPlus π hPlus +
        firstOccurrenceDim P.minusKernelDim α ρMinus π hMinus = 2 * P.sourceDim + 2 :=
  ⟨hsum, firstOccurrenceDim_sum_of_index_sum hP α ρPlus ρMinus π hPlus hMinus hsum⟩

/-- **Unconditional Sun-Zhu Conservation (Howe rank `0`)**: for any complementary Witt pair `P`
and any linearly ordered field `F` with `[TrivialStar F]`, `plusBaseRep P.sourceDim F` satisfies
`r⁺ + r⁻ = m` and `m⁺ + m⁻ = 2 * m + 2`. -/
theorem sunZhu_conservation_triv {E : Type*} [CommRing E] [StarRing E]
    (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] [StarRing F] [TrivialStar F]
    {P : ComplementaryWittPair E} (hP : IsComplementaryWittPair P) :
    firstOccurrenceIndex (stdUnitaryRep P.sourceDim F) (plusBaseRep P.sourceDim F)
          (plusBaseRep P.sourceDim F) ⟨0, hasThetaLift_trivialLinearRep_zero _⟩ +
        firstOccurrenceIndex (stdUnitaryRep P.sourceDim F) (minusBaseRep P.sourceDim F)
          (plusBaseRep P.sourceDim F) ⟨P.sourceDim, hasThetaLift_triv_minus_at_rank P.sourceDim F⟩ =
        P.sourceDim ∧
      firstOccurrenceDim P.plusKernelDim (stdUnitaryRep P.sourceDim F) (plusBaseRep P.sourceDim F)
          (plusBaseRep P.sourceDim F) ⟨0, hasThetaLift_trivialLinearRep_zero _⟩ +
        firstOccurrenceDim P.minusKernelDim (stdUnitaryRep P.sourceDim F)
          (minusBaseRep P.sourceDim F) (plusBaseRep P.sourceDim F)
          ⟨P.sourceDim, hasThetaLift_triv_minus_at_rank P.sourceDim F⟩ =
        2 * P.sourceDim + 2 :=
  index_and_dim_sum hP (by
    have h0 : firstOccurrenceIndex (stdUnitaryRep P.sourceDim F) (plusBaseRep P.sourceDim F)
        (plusBaseRep P.sourceDim F) ⟨0, hasThetaLift_trivialLinearRep_zero _⟩ = 0 :=
      firstOccIndex_trivialLinearRep_zero _
    rw [firstOccurrenceIndex_triv_minus F, h0, zero_add])

/-- **Unconditional Sun-Zhu Conservation (Howe rank `1`)**: for any complementary Witt pair `P`
and any linearly ordered field `F` with `[TrivialStar F]`, `stdUnitaryRep P.sourceDim F` satisfies
`r⁺ + r⁻ = m` and `m⁺ + m⁻ = 2 * m + 2`. -/
theorem sunZhu_conservation_std {E : Type*} [CommRing E] [StarRing E]
    (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] [StarRing F] [TrivialStar F]
    {P : ComplementaryWittPair E} (hP : IsComplementaryWittPair P) {l : ℕ}
    (hl : 1 + l = P.sourceDim) :
    firstOccurrenceIndex (stdUnitaryRep P.sourceDim F) (plusBaseRep P.sourceDim F)
          (stdUnitaryRep P.sourceDim F) ⟨1, hasNonzeroThetaLift_stdUnitaryRep_one hP.1 F⟩ +
        firstOccurrenceIndex (stdUnitaryRep P.sourceDim F) (minusBaseRep P.sourceDim F)
          (stdUnitaryRep P.sourceDim F) ⟨l, hasThetaLift_std_minus_at_compl hl⟩ =
        P.sourceDim ∧
      firstOccurrenceDim P.plusKernelDim (stdUnitaryRep P.sourceDim F) (plusBaseRep P.sourceDim F)
          (stdUnitaryRep P.sourceDim F) ⟨1, hasNonzeroThetaLift_stdUnitaryRep_one hP.1 F⟩ +
        firstOccurrenceDim P.minusKernelDim (stdUnitaryRep P.sourceDim F)
          (minusBaseRep P.sourceDim F) (stdUnitaryRep P.sourceDim F)
          ⟨l, hasThetaLift_std_minus_at_compl hl⟩ =
        2 * P.sourceDim + 2 :=
  index_and_dim_sum hP (by
    have invTwo : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
    have h1 : firstOccurrenceIndex (stdUnitaryRep P.sourceDim F) (plusBaseRep P.sourceDim F)
        (stdUnitaryRep P.sourceDim F) ⟨1, hasNonzeroThetaLift_stdUnitaryRep_one hP.1 F⟩ = 1 :=
      @firstOccIndex_stdUnitaryRep_eq_one P.sourceDim hP.1 F _ _ _ invTwo
    rw [h1, firstOccurrenceIndex_std_minus F hl, hl])

/-- **Unconditional Sun-Zhu Conservation (Howe rank `m - 1`)**: for any complementary Witt pair `P`
and any linearly ordered field `F` with `[TrivialStar F]`, `detStdUnitaryRep P.sourceDim F`
satisfies `r⁺ + r⁻ = m` and `m⁺ + m⁻ = 2 * m + 2`. -/
theorem sunZhu_conservation_detStd {E : Type*} [CommRing E] [StarRing E]
    (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] [StarRing F] [TrivialStar F]
    {P : ComplementaryWittPair E} (hP : IsComplementaryWittPair P) {l : ℕ}
    (hl : 1 + l = P.sourceDim) :
    firstOccurrenceIndex (stdUnitaryRep P.sourceDim F) (plusBaseRep P.sourceDim F)
          (detStdUnitaryRep P.sourceDim F) ⟨l, (hasNonzeroThetaLift_detStd_pair F hP.1 hl).1⟩ +
        firstOccurrenceIndex (stdUnitaryRep P.sourceDim F) (minusBaseRep P.sourceDim F)
          (detStdUnitaryRep P.sourceDim F) ⟨1, (hasNonzeroThetaLift_detStd_pair F hP.1 hl).2⟩ =
        P.sourceDim ∧
      firstOccurrenceDim P.plusKernelDim (stdUnitaryRep P.sourceDim F) (plusBaseRep P.sourceDim F)
          (detStdUnitaryRep P.sourceDim F) ⟨l, (hasNonzeroThetaLift_detStd_pair F hP.1 hl).1⟩ +
        firstOccurrenceDim P.minusKernelDim (stdUnitaryRep P.sourceDim F)
          (minusBaseRep P.sourceDim F) (detStdUnitaryRep P.sourceDim F)
          ⟨1, (hasNonzeroThetaLift_detStd_pair F hP.1 hl).2⟩ =
        2 * P.sourceDim + 2 :=
  index_and_dim_sum hP (by
    have hpair := firstOccurrenceIndex_detStd_pair F hP.1 hl
      ⟨l, (hasNonzeroThetaLift_detStd_pair F hP.1 hl).1⟩
      ⟨1, (hasNonzeroThetaLift_detStd_pair F hP.1 hl).2⟩
    rw [hpair.1, hpair.2]; omega)

/-- **Unconditional Sun-Zhu Conservation (Howe rank `m`)**: for any complementary Witt pair `P`
and any linearly ordered field `F` with `[TrivialStar F]`, `detUnitaryRep P.sourceDim F`
satisfies `r⁺ + r⁻ = m` and `m⁺ + m⁻ = 2 * m + 2`. -/
theorem sunZhu_conservation_det {E : Type*} [CommRing E] [StarRing E]
    (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] [StarRing F] [TrivialStar F]
    {P : ComplementaryWittPair E} (hP : IsComplementaryWittPair P) :
    firstOccurrenceIndex (stdUnitaryRep P.sourceDim F) (plusBaseRep P.sourceDim F)
          (detUnitaryRep P.sourceDim F) ⟨P.sourceDim, hasThetaLift_detUnitaryRep_at_rank _ F⟩ +
        firstOccurrenceIndex (stdUnitaryRep P.sourceDim F) (minusBaseRep P.sourceDim F)
          (detUnitaryRep P.sourceDim F) ⟨0, hasNonzeroThetaLift_det_minus_zero _ F⟩ =
        P.sourceDim ∧
      firstOccurrenceDim P.plusKernelDim (stdUnitaryRep P.sourceDim F) (plusBaseRep P.sourceDim F)
          (detUnitaryRep P.sourceDim F) ⟨P.sourceDim, hasThetaLift_detUnitaryRep_at_rank _ F⟩ +
        firstOccurrenceDim P.minusKernelDim (stdUnitaryRep P.sourceDim F)
          (minusBaseRep P.sourceDim F) (detUnitaryRep P.sourceDim F)
          ⟨0, hasNonzeroThetaLift_det_minus_zero _ F⟩ =
        2 * P.sourceDim + 2 :=
  index_and_dim_sum hP (by
    rw [firstOccurrenceIndex_det_plus F, firstOccurrenceIndex_det_minus F, add_zero])

/-- End-to-end specialization of `sunZhu_middle_dichotomy` to `oddRankThreeWittPair` and
`stdUnitaryRep 3 ℚ`. -/
theorem sunZhu_dichotomy_oddRankThree_std :
    (firstOccurrenceDim oddRankThreeWittPair.plusKernelDim (stdUnitaryRep 3 ℚ) (plusBaseRep 3 ℚ)
          (stdUnitaryRep 3 ℚ) ⟨1, hasNonzeroThetaLift_stdUnitaryRep_one (Nat.le_succ 2) ℚ⟩ ≤
        oddRankThreeWittPair.sourceDim ∧
      oddRankThreeWittPair.sourceDim + 2 ≤
        firstOccurrenceDim oddRankThreeWittPair.minusKernelDim (stdUnitaryRep 3 ℚ)
          (minusBaseRep 3 ℚ) (stdUnitaryRep 3 ℚ)
          ⟨2, hasThetaLift_std_minus_at_compl (m := 3) (l := 2) rfl⟩) ∨
    (firstOccurrenceDim oddRankThreeWittPair.minusKernelDim (stdUnitaryRep 3 ℚ)
          (minusBaseRep 3 ℚ) (stdUnitaryRep 3 ℚ)
          ⟨2, hasThetaLift_std_minus_at_compl (m := 3) (l := 2) rfl⟩ ≤
        oddRankThreeWittPair.sourceDim ∧
      oddRankThreeWittPair.sourceDim + 2 ≤
        firstOccurrenceDim oddRankThreeWittPair.plusKernelDim (stdUnitaryRep 3 ℚ) (plusBaseRep 3 ℚ)
          (stdUnitaryRep 3 ℚ) ⟨1, hasNonzeroThetaLift_stdUnitaryRep_one (Nat.le_succ 2) ℚ⟩) :=
  sunZhu_middle_dichotomy isComplementaryPair_oddRankThree hasCoherentParity_oddRankThree
    (stdUnitaryRep 3 ℚ) (plusBaseRep 3 ℚ) (minusBaseRep 3 ℚ) (stdUnitaryRep 3 ℚ)
    ⟨1, hasNonzeroThetaLift_stdUnitaryRep_one (Nat.le_succ 2) ℚ⟩
    ⟨2, hasThetaLift_std_minus_at_compl (m := 3) (l := 2) rfl⟩
    (sunZhu_conservation_std ℚ isComplementaryPair_oddRankThree (l := 2) rfl).1

/-- At `m = 2` (`evenRankTwoWittPair`, kernels `(0, 2)`), the trivial, standard, and determinant
representations of `U(2, ℚ)` achieve exact first-occurrence target dimension pairs `(0, 6)`,
`(2, 4)`, and `(4, 2)` summing to `2 * 2 + 2 = 6`. -/
theorem rankTwo_conservation_triad :
    (firstOccurrenceDim evenRankTwoWittPair.plusKernelDim (stdUnitaryRep 2 ℚ) (plusBaseRep 2 ℚ)
        (plusBaseRep 2 ℚ) ⟨0, hasThetaLift_trivialLinearRep_zero _⟩,
      firstOccurrenceDim evenRankTwoWittPair.minusKernelDim (stdUnitaryRep 2 ℚ) (minusBaseRep 2 ℚ)
        (plusBaseRep 2 ℚ) ⟨2, hasThetaLift_triv_minus_at_rank 2 ℚ⟩) = (0, 6) ∧
    (firstOccurrenceDim evenRankTwoWittPair.plusKernelDim (stdUnitaryRep 2 ℚ) (plusBaseRep 2 ℚ)
        (stdUnitaryRep 2 ℚ) ⟨1, hasNonzeroThetaLift_stdUnitaryRep_one le_rfl ℚ⟩,
      firstOccurrenceDim evenRankTwoWittPair.minusKernelDim (stdUnitaryRep 2 ℚ) (minusBaseRep 2 ℚ)
        (stdUnitaryRep 2 ℚ) ⟨1, hasThetaLift_std_minus_at_compl (m := 2) (l := 1) rfl⟩) = (2, 4) ∧
    (firstOccurrenceDim evenRankTwoWittPair.plusKernelDim (stdUnitaryRep 2 ℚ) (plusBaseRep 2 ℚ)
        (detUnitaryRep 2 ℚ) ⟨2, hasThetaLift_detUnitaryRep_at_rank 2 ℚ⟩,
      firstOccurrenceDim evenRankTwoWittPair.minusKernelDim (stdUnitaryRep 2 ℚ) (minusBaseRep 2 ℚ)
        (detUnitaryRep 2 ℚ) ⟨0, hasNonzeroThetaLift_det_minus_zero 2 ℚ⟩) = (4, 2) := by
  have invTwo : Invertible (2 : ℚ) := invertibleOfNonzero (by decide)
  have h1 : firstOccurrenceIndex (stdUnitaryRep 2 ℚ) (plusBaseRep 2 ℚ) (stdUnitaryRep 2 ℚ)
      ⟨1, hasNonzeroThetaLift_stdUnitaryRep_one le_rfl ℚ⟩ = 1 :=
    @firstOccIndex_stdUnitaryRep_eq_one 2 le_rfl ℚ _ _ _ invTwo
  have h0 : firstOccurrenceIndex (stdUnitaryRep 2 ℚ) (plusBaseRep 2 ℚ) (plusBaseRep 2 ℚ)
      ⟨0, hasThetaLift_trivialLinearRep_zero _⟩ = 0 := firstOccIndex_trivialLinearRep_zero _
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
  · dsimp only; rw [firstOccurrenceDim_def, h0]; rfl
  · dsimp only; rw [firstOccurrenceDim_def, firstOccurrenceIndex_triv_minus ℚ]; rfl
  · dsimp only; rw [firstOccurrenceDim_def, h1]; rfl
  · dsimp only
    rw [firstOccurrenceDim_def, firstOccurrenceIndex_std_minus ℚ (m := 2) (l := 1) rfl]; rfl
  · dsimp only; rw [firstOccurrenceDim_def, firstOccurrenceIndex_det_plus ℚ]; rfl
  · dsimp only; rw [firstOccurrenceDim_def, firstOccurrenceIndex_det_minus ℚ]; rfl

/-- At `m = 3` (`oddRankThreeWittPair`, kernels `(1, 1)`), the trivial (`k = 0`), standard
(`k = 1`), determinant-twisted standard (`k = 2`), and determinant (`k = 3`) representations of
`U(3, ℚ)` achieve exact target dimension pairs `(1, 7)`, `(3, 5)`, `(5, 3)`, and `(7, 1)` summing
to `2 * 3 + 2 = 8`. -/
theorem rankThree_conservation_quartet :
    (firstOccurrenceDim oddRankThreeWittPair.plusKernelDim (stdUnitaryRep 3 ℚ) (plusBaseRep 3 ℚ)
        (plusBaseRep 3 ℚ) ⟨0, hasThetaLift_trivialLinearRep_zero _⟩,
      firstOccurrenceDim oddRankThreeWittPair.minusKernelDim (stdUnitaryRep 3 ℚ) (minusBaseRep 3 ℚ)
        (plusBaseRep 3 ℚ) ⟨3, hasThetaLift_triv_minus_at_rank 3 ℚ⟩) = (1, 7) ∧
    (firstOccurrenceDim oddRankThreeWittPair.plusKernelDim (stdUnitaryRep 3 ℚ) (plusBaseRep 3 ℚ)
        (stdUnitaryRep 3 ℚ) ⟨1, hasNonzeroThetaLift_stdUnitaryRep_one (Nat.le_succ 2) ℚ⟩,
      firstOccurrenceDim oddRankThreeWittPair.minusKernelDim (stdUnitaryRep 3 ℚ) (minusBaseRep 3 ℚ)
        (stdUnitaryRep 3 ℚ) ⟨2, hasThetaLift_std_minus_at_compl (m := 3) (l := 2) rfl⟩) = (3, 5) ∧
    (firstOccurrenceDim oddRankThreeWittPair.plusKernelDim (stdUnitaryRep 3 ℚ) (plusBaseRep 3 ℚ)
        (detStdUnitaryRep 3 ℚ)
        ⟨2, (hasNonzeroThetaLift_detStd_pair ℚ (m := 3) (l := 2) (Nat.le_succ 2) rfl).1⟩,
      firstOccurrenceDim oddRankThreeWittPair.minusKernelDim (stdUnitaryRep 3 ℚ) (minusBaseRep 3 ℚ)
        (detStdUnitaryRep 3 ℚ)
        ⟨1, (hasNonzeroThetaLift_detStd_pair ℚ (m := 3) (l := 2) (Nat.le_succ 2) rfl).2⟩) =
      (5, 3) ∧
    (firstOccurrenceDim oddRankThreeWittPair.plusKernelDim (stdUnitaryRep 3 ℚ) (plusBaseRep 3 ℚ)
        (detUnitaryRep 3 ℚ) ⟨3, hasThetaLift_detUnitaryRep_at_rank 3 ℚ⟩,
      firstOccurrenceDim oddRankThreeWittPair.minusKernelDim (stdUnitaryRep 3 ℚ) (minusBaseRep 3 ℚ)
        (detUnitaryRep 3 ℚ) ⟨0, hasNonzeroThetaLift_det_minus_zero 3 ℚ⟩) = (7, 1) := by
  have invTwo : Invertible (2 : ℚ) := invertibleOfNonzero (by decide)
  have h0 : firstOccurrenceIndex (stdUnitaryRep 3 ℚ) (plusBaseRep 3 ℚ) (plusBaseRep 3 ℚ)
      ⟨0, hasThetaLift_trivialLinearRep_zero _⟩ = 0 := firstOccIndex_trivialLinearRep_zero _
  have h1 : firstOccurrenceIndex (stdUnitaryRep 3 ℚ) (plusBaseRep 3 ℚ) (stdUnitaryRep 3 ℚ)
      ⟨1, hasNonzeroThetaLift_stdUnitaryRep_one (Nat.le_succ 2) ℚ⟩ = 1 :=
    @firstOccIndex_stdUnitaryRep_eq_one 3 (Nat.le_succ 2) ℚ _ _ _ invTwo
  have hdetStd := firstOccurrenceIndex_detStd_pair ℚ (m := 3) (l := 2) (Nat.le_succ 2) rfl
    ⟨2, (hasNonzeroThetaLift_detStd_pair ℚ (m := 3) (l := 2) (Nat.le_succ 2) rfl).1⟩
    ⟨1, (hasNonzeroThetaLift_detStd_pair ℚ (m := 3) (l := 2) (Nat.le_succ 2) rfl).2⟩
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_, Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
  · dsimp only; rw [firstOccurrenceDim_def, h0]; rfl
  · dsimp only; rw [firstOccurrenceDim_def, firstOccurrenceIndex_triv_minus ℚ]; rfl
  · dsimp only; rw [firstOccurrenceDim_def, h1]; rfl
  · dsimp only
    rw [firstOccurrenceDim_def, firstOccurrenceIndex_std_minus ℚ (m := 3) (l := 2) rfl]; rfl
  · dsimp only; rw [firstOccurrenceDim_def, hdetStd.1]; rfl
  · dsimp only; rw [firstOccurrenceDim_def, hdetStd.2]; rfl
  · dsimp only; rw [firstOccurrenceDim_def, firstOccurrenceIndex_det_plus ℚ]; rfl
  · dsimp only; rw [firstOccurrenceDim_def, firstOccurrenceIndex_det_minus ℚ]; rfl

/-- **Sharpness of Coherent Parity (`HasCoherentParity`)**: there exists a complementary
`GaussianInt` Witt pair `P` of source rank `3` (with opposite-parity even kernels `(0, 2)`) for
which `detStdUnitaryRep 3 ℚ` satisfies the exact Sun-Zhu conservation sum `m⁺ + m⁻ = 4 + 4 = 8 =
2 * 3 + 2`, yet BOTH `m⁺ = 4 > 3` and `m⁻ = 4 > 3`, so middle-dimension dichotomy fails without
`HasCoherentParity`. -/
theorem opposite_parity_dichotomy_sharpness :
    ∃ P : ComplementaryWittPair GaussianInt,
      IsComplementaryWittPair P ∧ ¬ HasCoherentParity P ∧ P.sourceDim = 3 ∧
      (firstOccurrenceDim P.plusKernelDim (stdUnitaryRep 3 ℚ)
          (plusBaseRep 3 ℚ) (detStdUnitaryRep 3 ℚ)
          ⟨2, (hasNonzeroThetaLift_detStd_pair ℚ (m := 3) (l := 2) (Nat.le_succ 2) rfl).1⟩,
        firstOccurrenceDim P.minusKernelDim (stdUnitaryRep 3 ℚ)
          (minusBaseRep 3 ℚ) (detStdUnitaryRep 3 ℚ)
          ⟨1, (hasNonzeroThetaLift_detStd_pair ℚ (m := 3) (l := 2) (Nat.le_succ 2) rfl).2⟩) =
        (4, 4) := by
  let P : ComplementaryWittPair GaussianInt :=
    { sourceDim := 3, plusKernelDim := 0, minusKernelDim := 2, plusSign := 1, minusSign := -1,
      plusKernelGram := 0,
      minusKernelGram := Matrix.diagonal (Function.const (Fin 2) (-gaussianI)) }
  have hNotCoh : ¬ HasCoherentParity P := fun ⟨hplus, _⟩ ↦ by dsimp [P] at hplus; omega
  have hIdx := firstOccurrenceIndex_detStd_pair ℚ (m := 3) (l := 2) (Nat.le_succ 2) rfl
    ⟨2, (hasNonzeroThetaLift_detStd_pair ℚ (m := 3) (l := 2) (Nat.le_succ 2) rfl).1⟩
    ⟨1, (hasNonzeroThetaLift_detStd_pair ℚ (m := 3) (l := 2) (Nat.le_succ 2) rfl).2⟩
  refine ⟨P, isComplementaryWittPair_evenKernel 3 (Nat.le_succ 2), hNotCoh, rfl, Prod.ext ?_ ?_⟩
  · dsimp only; rw [firstOccurrenceDim_def, hIdx.1]
  · dsimp only; rw [firstOccurrenceDim_def, hIdx.2]

end PaperLib.RepresentationTheory.ClassicalGroups.ThetaConservationSum
