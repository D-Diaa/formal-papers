/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.Imprimitivity
public import PaperLib.Analysis.CStarAlgebra.TwistedGroupoid.PathIndependence
public import PaperLib.LinearAlgebra.Determinant.PfaffianPath
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Fourier.PoissonSummation

/-!
# Rieffel–Li Heisenberg Bimodules: Symplectic Frames and Weyl Actions

Part 1 of the Rieffel–Li Heisenberg pre-imprimitivity bimodule construction on
$\mathcal{S}(\mathbb{R}^p \times \mathbb{Z}^q, \mathbb{C})$:
symplectic coordinate projections `projReal`, `projDualReal`, `projDisc`, `projDualDisc`, the
pairing identity `v · J' w = ⟪P'_ℝ v, P''_ℝ w⟫ + ∑_j (P'_ℤ v)_j (P''_ℤ w)_j`, the rapidly decaying
Schwartz space `RieffelHeisenberg.Space p q` (as `Fin q → ℤ`-indexed Schwartz functions on
$\mathbb{R}^p$ with rapid decay in the discrete coordinate), the unitary Weyl actions
`rightWeyl` (`f · U_l`) and `leftWeyl` (`V_l · f`), their commutation and
twisted group laws, and the rapid-decay matrix coefficients `rightInnerCoeff` and
`leftInnerCoeff`.

## Main declarations

- `CStarAlgebra.RieffelHeisenberg.projReal`, `projDualReal`, `projDisc`, `projDualDisc`,
  `dotProduct_liSymplecticJPos_mulVec`, `dotProduct_liSymplecticJ_mulVec`, `upperTriPart`.
- `CStarAlgebra.RieffelHeisenberg.SymplecticFrame`: bundled symplectic embedding data `(T₁₁, T₃₁,
  T₃₂)`
  for an alternating matrix `γ` with invertible `2p × 2p` upper-left block `γ₁₁`.
- `CStarAlgebra.RieffelHeisenberg.Space`: Schwartz functions on
  $M = \mathbb{R}^p \times \mathbb{Z}^q$.
- `CStarAlgebra.RieffelHeisenberg.heisenbergOp`: unitary projective representation $W(v)$ on
  $\mathcal{S}(\mathbb{R}^p \times \mathbb{Z}^q)$ for
  $v \in \mathbb{R}^{2p} \times \mathbb{Z}^q \times \mathbb{R}^q$.
- `CStarAlgebra.RieffelHeisenberg.rightWeyl`, `leftWeyl`: the explicit Weyl actions of
  $U_l^\theta$ and $V_l^\theta$ with twisted multiplication laws and
  bimodule commutativity.
- `CStarAlgebra.RieffelHeisenberg.rightInnerCoeff`, `leftInnerCoeff`: the explicit
  $\mathcal{A}^\infty$- and $\mathcal{B}^\infty$-valued inner product coefficients
  together with their adjoint, equivariance, and trace identities.
-/

@[expose] public section

open Complex MeasureTheory MulOpposite
open scoped CStarAlgebra ComplexOrder FourierTransform InnerProductSpace Matrix Real SchwartzMap
  Topology

namespace CStarAlgebra

namespace RieffelHeisenberg

/-! ### Section 1: Symplectic Projections and Pairing Identities -/

section SymplecticData

/-- Real coordinate projection `P'_ℝ v ∈ ℝ^p` (entries `0, ..., p - 1`). -/
noncomputable def projReal {p q : ℕ} (v : Fin (2 * p) ⊕ Fin q ⊕ Fin q → ℝ) :
    EuclideanSpace ℝ (Fin p) :=
  (EuclideanSpace.equiv (Fin p) ℝ).symm fun i ↦ v (Sum.inl ⟨i.1, by omega⟩)

/-- Dual real coordinate projection `P''_ℝ v ∈ ℝ^p` (entries `p, ..., 2p - 1`). -/
noncomputable def projDualReal {p q : ℕ} (v : Fin (2 * p) ⊕ Fin q ⊕ Fin q → ℝ) :
    EuclideanSpace ℝ (Fin p) :=
  (EuclideanSpace.equiv (Fin p) ℝ).symm fun i ↦ v (Sum.inl ⟨p + i.1, by omega⟩)

/-- Discrete coordinate projection `P'_ℤ v ∈ ℝ^q`. -/
def projDisc {p q : ℕ} (v : Fin (2 * p) ⊕ Fin q ⊕ Fin q → ℝ) : Fin q → ℝ :=
  fun j ↦ v (Sum.inr (Sum.inl j))

/-- Dual torus coordinate projection `P''_ℤ v ∈ ℝ^q`. -/
def projDualDisc {p q : ℕ} (v : Fin (2 * p) ⊕ Fin q ⊕ Fin q → ℝ) : Fin q → ℝ :=
  fun j ↦ v (Sum.inr (Sum.inr j))

@[simp] lemma projReal_apply {p q : ℕ} (v : Fin (2 * p) ⊕ Fin q ⊕ Fin q → ℝ) (i : Fin p) :
    projReal v i = v (Sum.inl ⟨i.1, by omega⟩) := rfl
@[simp] lemma projDualReal_apply {p q : ℕ} (v : Fin (2 * p) ⊕ Fin q ⊕ Fin q → ℝ) (i : Fin p) :
    projDualReal v i = v (Sum.inl ⟨p + i.1, by omega⟩) := rfl
@[simp] lemma projDisc_apply {p q : ℕ} (v : Fin (2 * p) ⊕ Fin q ⊕ Fin q → ℝ) (j : Fin q) :
    projDisc v j = v (Sum.inr (Sum.inl j)) := rfl
@[simp] lemma projDualDisc_apply {p q : ℕ} (v : Fin (2 * p) ⊕ Fin q ⊕ Fin q → ℝ) (j : Fin q) :
    projDualDisc v j = v (Sum.inr (Sum.inr j)) := rfl

@[simp] lemma projReal_add {p q : ℕ} (v w : Fin (2 * p) ⊕ Fin q ⊕ Fin q → ℝ) :
    projReal (v + w) = projReal v + projReal w := by ext i; rfl
@[simp] lemma projDualReal_add {p q : ℕ} (v w : Fin (2 * p) ⊕ Fin q ⊕ Fin q → ℝ) :
    projDualReal (v + w) = projDualReal v + projDualReal w := by ext i; rfl
@[simp] lemma projDisc_add {p q : ℕ} (v w : Fin (2 * p) ⊕ Fin q ⊕ Fin q → ℝ) :
    projDisc (v + w) = projDisc v + projDisc w := rfl
@[simp] lemma projDualDisc_add {p q : ℕ} (v w : Fin (2 * p) ⊕ Fin q ⊕ Fin q → ℝ) :
    projDualDisc (v + w) = projDualDisc v + projDualDisc w := rfl

@[simp] lemma projReal_neg {p q : ℕ} (v : Fin (2 * p) ⊕ Fin q ⊕ Fin q → ℝ) :
    projReal (-v) = -projReal v := by ext i; rfl
@[simp] lemma projDualReal_neg {p q : ℕ} (v : Fin (2 * p) ⊕ Fin q ⊕ Fin q → ℝ) :
    projDualReal (-v) = -projDualReal v := by ext i; rfl
@[simp] lemma projDisc_neg {p q : ℕ} (v : Fin (2 * p) ⊕ Fin q ⊕ Fin q → ℝ) :
    projDisc (-v) = -projDisc v := rfl
@[simp] lemma projDualDisc_neg {p q : ℕ} (v : Fin (2 * p) ⊕ Fin q ⊕ Fin q → ℝ) :
    projDualDisc (-v) = -projDualDisc v := rfl

/-- The positive half `J'` of the symplectic form evaluates to the canonical pairing
`v · J' w = ⟪P'_ℝ v, P''_ℝ w⟫ + ∑ j, (P'_ℤ v)_j (P''_ℤ w)_j`. -/
lemma dotProduct_liSymplecticJPos_mulVec {p q : ℕ}
    (v w : Fin (2 * p) ⊕ Fin q ⊕ Fin q → ℝ) :
    dotProduct v (PaperLib.Matrix.blockSymplecticJPos ℝ p q *ᵥ w) =
      ⟪projReal v, projDualReal w⟫_ℝ + ∑ j : Fin q, projDisc v j * projDualDisc w j := by
  rw [PaperLib.Matrix.blockSymplecticJPos_def]
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  congr 1
  · rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    have hsplit : ∀ k : Fin (2 * p),
        (∑ l : Fin (2 * p),
          (if k.1 + p = l.1 then (1 : ℝ) else 0) * w (Sum.inl l)) =
        if hk : k.1 < p then w (Sum.inl ⟨p + k.1, by omega⟩) else 0 := fun k ↦ by
      by_cases hk : k.1 < p
      · simp only [hk, dite_true]
        rw [Finset.sum_eq_single ⟨p + k.1, by omega⟩]
        · have hEq : k.1 + p = p + k.1 := by omega
          simp [hEq]
        · intro l _ hl
          have hne : k.1 + p ≠ l.1 := fun h ↦ hl (Fin.ext (by dsimp only; omega))
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hk, dite_false]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        have hne : k.1 + p ≠ l.1 := by omega
        simp [hne]
    simp only [Matrix.of_apply]
    simp_rw [hsplit]
    let e : Fin p ⊕ Fin p ≃ Fin (2 * p) :=
      { toFun := Sum.elim (fun i ↦ ⟨i.1, by omega⟩) (fun i ↦ ⟨p + i.1, by omega⟩)
        invFun := fun k ↦ if hk : k.1 < p then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨k.1 - p, by omega⟩
        left_inv := fun x ↦ by
          rcases x with i | i
          · simp
          · simp [show ¬ p + i.1 < p by omega]
        right_inv := fun k ↦ by
          by_cases hk : k.1 < p <;> simp [hk, Fin.ext_iff]; omega }
    rw [← e.sum_comp, Fintype.sum_sum_type]
    have hR : ∑ i : Fin p,
        v (Sum.inl (e (Sum.inr i))) *
          (if h : (e (Sum.inr i)).1 < p then w (Sum.inl ⟨p + (e (Sum.inr i)).1, by omega⟩) else 0) =
        0 := Finset.sum_eq_zero fun i _ ↦ by
      have hnot : ¬ (e (Sum.inr i)).1 < p := by dsimp [e]; omega
      simp [hnot]
    rw [hR, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dite_eq_left (show (e (Sum.inl i)).1 < p from i.isLt)]
    simp only [e, Equiv.coe_fn_mk, Sum.elim_inl, projReal_apply, projDualReal_apply]
    exact mul_comm _ _
  · simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero, projDisc_apply, projDualDisc_apply]

/-- Symplectic form `v · J w = (v · J' w) - (w · J' v)` from `J' - J'ᵀ = J`. -/
lemma dotProduct_liSymplecticJ_mulVec {p q : ℕ}
    (v w : Fin (2 * p) ⊕ Fin q ⊕ Fin q → ℝ) :
    dotProduct v (PaperLib.Matrix.blockSymplecticJ ℝ p q *ᵥ w) =
      dotProduct v (PaperLib.Matrix.blockSymplecticJPos ℝ p q *ᵥ w) -
        dotProduct w (PaperLib.Matrix.blockSymplecticJPos ℝ p q *ᵥ v) := by
  rw [← PaperLib.Matrix.blockSymplecticJPos_sub_transpose ℝ p q, Matrix.sub_mulVec,
    dotProduct_sub]
  congr 1
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

/-- Canonical `Fin (2 * p) ⊕ Fin q ≃ Fin n` equivalence when `2 * p + q = n`. -/
def blockFinEquiv {p q n : ℕ} (h : 2 * p + q = n) : Fin (2 * p) ⊕ Fin q ≃ Fin n :=
  finSumFinEquiv.trans (finCongr h)

/-- Upper-triangular decomposition `T₃₂` of an alternating matrix `A` with `T₃₂ - T₃₂ᵀ = A`. -/
def upperTriPart {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun i j ↦ if i < j then A i j else 0

lemma upperTriPart_sub_transpose {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ} (hA : A.IsAlternating) :
    upperTriPart A - (upperTriPart A)ᵀ = A := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.transpose_apply, upperTriPart, Matrix.of_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, not_lt.mpr hij.le]
  · simp [hA.diag_eq_zero i]
  · simp [hji, not_lt.mpr hji.le, hA.apply_symm j i]

lemma continuous_upperTriPart {X : Type*} [TopologicalSpace X] {q : ℕ}
    {A : X → Matrix (Fin q) (Fin q) ℝ} (hA : Continuous A) :
    Continuous fun x ↦ upperTriPart (A x) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ by
    change Continuous fun x ↦ if i < j then A x i j else 0
    by_cases h : i < j
    · simp only [h, ↓reduceIte]
      exact (continuous_apply j).comp ((continuous_apply i).comp hA)
    · simp only [h, ↓reduceIte]; exact continuous_const

/-- Symplectic embedding data `(γ, T₁₁)` for a single fiber of Rieffel–Li's bimodule:
an alternating block matrix `γ` on `Fin (2 * p) ⊕ Fin q` together with an invertible matrix
`T₁₁` satisfying `T₁₁ᵀ J₀ T₁₁ = γ₁₁`. -/
structure SymplecticFrame (p q : ℕ) where
  /-- Alternating block matrix `γ` on `Fin (2 * p) ⊕ Fin q`. -/
  γ : Matrix (Fin (2 * p) ⊕ Fin q) (Fin (2 * p) ⊕ Fin q) ℝ
  /-- Alternating hypothesis on `γ`. -/
  isAlt : γ.IsAlternating
  /-- Invertible symplectic factor `T₁₁` with `T₁₁ᵀ J₀ T₁₁ = γ₁₁`. -/
  T₁₁ : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ
  /-- Invertibility of `T₁₁`. -/
  det_ne_zero : T₁₁.det ≠ 0
  /-- Congruence factorization `T₁₁ᵀ J₀ T₁₁ = γ₁₁`. -/
  factor : T₁₁ᵀ * PaperLib.Matrix.symplecticSplit ℝ p * T₁₁ = γ.toBlocks₁₁

namespace SymplecticFrame

variable {p q : ℕ} (D : SymplecticFrame p q)

/-- Primal Li symplectic embedding matrix
`T = symplecticPrimalEmbed T₁₁ γ₂₁ (upperTriPart γ₂₂)`. -/
def embedT : Matrix (Fin (2 * p) ⊕ Fin q ⊕ Fin q) (Fin (2 * p) ⊕ Fin q) ℝ :=
  PaperLib.Matrix.symplecticPrimalEmbed D.T₁₁ D.γ.toBlocks₂₁ (upperTriPart D.γ.toBlocks₂₂)

lemma embedT_def :
    D.embedT =
      PaperLib.Matrix.symplecticPrimalEmbed D.T₁₁ D.γ.toBlocks₂₁
        (upperTriPart D.γ.toBlocks₂₂) := rfl

/-- Sign-repaired dual Li symplectic embedding matrix
`S = symplecticDualEmbed T₁₁ γ₂₁ (upperTriPart γ₂₂)`. -/
noncomputable def embedS : Matrix (Fin (2 * p) ⊕ Fin q ⊕ Fin q) (Fin (2 * p) ⊕ Fin q) ℝ :=
  PaperLib.Matrix.symplecticDualEmbed D.T₁₁ D.γ.toBlocks₂₁ (upperTriPart D.γ.toBlocks₂₂)

lemma embedS_def :
    D.embedS =
      PaperLib.Matrix.symplecticDualEmbed D.T₁₁ D.γ.toBlocks₂₁
        (upperTriPart D.γ.toBlocks₂₂) := rfl

/-- Dual alternating Schur complement matrix `γ' = altSchurDual γ`. -/
noncomputable def γDual : Matrix (Fin (2 * p) ⊕ Fin q) (Fin (2 * p) ⊕ Fin q) ℝ :=
  PaperLib.Matrix.altSchurDual D.γ

lemma isAlt_γDual : D.γDual.IsAlternating := by
  have hdet : IsUnit D.γ.toBlocks₁₁.det := by
    rw [← D.factor, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      PaperLib.Matrix.det_symplecticSplit, mul_one]
    exact (isUnit_iff_ne_zero.mpr D.det_ne_zero).mul (isUnit_iff_ne_zero.mpr D.det_ne_zero)
  exact PaperLib.Matrix.isAlternating_altSchurDual D.isAlt hdet

lemma embedT_gram : D.embedTᵀ * PaperLib.Matrix.blockSymplecticJ ℝ p q * D.embedT = D.γ :=
  PaperLib.Matrix.symplecticPrimalEmbed_transpose_mul_blockSymplecticJ_mul D.isAlt D.factor rfl
    (upperTriPart_sub_transpose (D.isAlt.submatrix Sum.inr))

lemma embedS_gram : D.embedSᵀ * PaperLib.Matrix.blockSymplecticJ ℝ p q * D.embedS = -D.γDual :=
  PaperLib.Matrix.symplecticDualEmbed_transpose_mul_blockSymplecticJ_mul D.isAlt
    (isUnit_iff_ne_zero.mpr D.det_ne_zero) D.factor rfl
    (upperTriPart_sub_transpose (D.isAlt.submatrix Sum.inr))

lemma embedT_embedS_cross :
    D.embedTᵀ * PaperLib.Matrix.blockSymplecticJ ℝ p q * D.embedS =
      Matrix.fromBlocks (1 : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ) 0 0 0 :=
  PaperLib.Matrix.symplecticPrimalEmbed_transpose_mul_blockSymplecticJ_mul_symplecticDualEmbed
    D.γ.toBlocks₂₁ (upperTriPart D.γ.toBlocks₂₂) (isUnit_iff_ne_zero.mpr D.det_ne_zero)

/-- Real cast of a lattice vector `l : Fin (2 * p) ⊕ Fin q → ℤ`. -/
def castLat (l : Fin (2 * p) ⊕ Fin q → ℤ) : Fin (2 * p) ⊕ Fin q → ℝ :=
  fun i ↦ (l i : ℝ)

@[simp] lemma castLat_apply (l : Fin (2 * p) ⊕ Fin q → ℤ) (i : Fin (2 * p) ⊕ Fin q) :
    castLat l i = (l i : ℝ) := rfl

@[simp] lemma castLat_neg (l : Fin (2 * p) ⊕ Fin q → ℤ) :
    castLat (-l) = -castLat l := by
  ext i; simp [castLat_apply]

lemma projDisc_embedT (l : Fin (2 * p) ⊕ Fin q → ℤ) (j : Fin q) :
    projDisc (D.embedT *ᵥ castLat l) j = (l (Sum.inr j) : ℝ) := by
  simp only [projDisc_apply, embedT, PaperLib.Matrix.symplecticPrimalEmbed_def, Matrix.mulVec,
    dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.fromRows_apply_inl, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
    Matrix.one_apply, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, castLat]

lemma projDisc_embedS (l : Fin (2 * p) ⊕ Fin q → ℤ) (j : Fin q) :
    projDisc (D.embedS *ᵥ castLat l) j = (l (Sum.inr j) : ℝ) := by
  simp only [projDisc_apply, embedS, PaperLib.Matrix.symplecticDualEmbed_def, Matrix.mulVec,
    dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.fromRows_apply_inl, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
    Matrix.one_apply, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, castLat]

private lemma dotProduct_mulVec_quad {m k : Type*} [Fintype m] [Fintype k]
    (A : Matrix m k ℝ) (B : Matrix m m ℝ) (C : Matrix m k ℝ) (x y : k → ℝ) :
    dotProduct (A *ᵥ x) (B *ᵥ (C *ᵥ y)) = dotProduct x ((Aᵀ * B * C) *ᵥ y) := by
  calc dotProduct (A *ᵥ x) (B *ᵥ (C *ᵥ y))
      = dotProduct (x ᵥ* Aᵀ) ((B * C) *ᵥ y) := by
        rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
    _ = dotProduct x (Aᵀ *ᵥ ((B * C) *ᵥ y)) := (Matrix.dotProduct_mulVec x Aᵀ _).symm
    _ = dotProduct x ((Aᵀ * B * C) *ᵥ y) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Primal symplectic pairing on lattice vectors: `T l₁ · J (T l₂) = l₁ · γ l₂`. -/
lemma dotProduct_embedT_J (l₁ l₂ : Fin (2 * p) ⊕ Fin q → ℤ) :
    dotProduct (D.embedT *ᵥ castLat l₁)
        (PaperLib.Matrix.blockSymplecticJ ℝ p q *ᵥ (D.embedT *ᵥ castLat l₂)) =
      dotProduct (castLat l₁) (D.γ *ᵥ castLat l₂) := by
  rw [dotProduct_mulVec_quad, D.embedT_gram]

/-- Dual symplectic pairing on lattice vectors: `S l₁ · J (S l₂) = -(l₁ · γ' l₂)`. -/
lemma dotProduct_embedS_J (l₁ l₂ : Fin (2 * p) ⊕ Fin q → ℤ) :
    dotProduct (D.embedS *ᵥ castLat l₁)
        (PaperLib.Matrix.blockSymplecticJ ℝ p q *ᵥ (D.embedS *ᵥ castLat l₂)) =
      -dotProduct (castLat l₁) (D.γDual *ᵥ castLat l₂) := by
  rw [dotProduct_mulVec_quad, D.embedS_gram, Matrix.neg_mulVec, dotProduct_neg]

/-- Cross symplectic pairing on lattice vectors: `T l₁ · J (S l₂) ∈ ℤ` (specifically,
`∑ i : Fin (2p), l₁(inl i) * l₂(inl i)`). -/
lemma dotProduct_embedT_J_embedS (l₁ l₂ : Fin (2 * p) ⊕ Fin q → ℤ) :
    dotProduct (D.embedT *ᵥ castLat l₁)
        (PaperLib.Matrix.blockSymplecticJ ℝ p q *ᵥ (D.embedS *ᵥ castLat l₂)) =
      ((∑ i : Fin (2 * p), l₁ (Sum.inl i) * l₂ (Sum.inl i) : ℤ) : ℝ) := by
  rw [dotProduct_mulVec_quad, D.embedT_embedS_cross]
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.one_apply, Matrix.zero_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero, mul_zero, castLat]
  push_cast
  rfl

/-- Exact covolume formula: `|det T₁₁| = |pf(γ₁₁)|`, and when `pf(γ₁₁) > 0` and `det T₁₁ > 0`,
`det T₁₁ = pf(γ₁₁)`. -/
lemma abs_det_T₁₁_eq_abs_pfaffian :
    |D.T₁₁.det| = |(D.isAlt.submatrix Sum.inl).pfaffian| := by
  have hpf : (D.isAlt.submatrix Sum.inl).pfaffian ^ 2 = D.γ.toBlocks₁₁.det :=
    (D.isAlt.submatrix Sum.inl).pfaffian_sq_eq_det
  have hdet : D.γ.toBlocks₁₁.det = D.T₁₁.det ^ 2 := by
    rw [← D.factor, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      PaperLib.Matrix.det_symplecticSplit, mul_one, sq]
  rw [hdet] at hpf
  have hsq : |D.T₁₁.det| ^ 2 = |(D.isAlt.submatrix Sum.inl).pfaffian| ^ 2 := by
    rw [sq_abs, sq_abs, hpf]
  exact (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp hsq

end SymplecticFrame

end SymplecticData

/-! ### Section 2: Unitary Heisenberg Operators and Weyl Actions on `𝓢(ℝ^p, ℂ)` -/

section SchwartzHeisenberg

/-- Canonical Euclidean space `ℝ^p`. -/
abbrev RealSpace (p : ℕ) : Type := EuclideanSpace ℝ (Fin p)

/-- Canonical discrete lattice `ℤ^q`. -/
abbrev DiscSpace (q : ℕ) : Type := Fin q → ℤ

/-- Rapidly decaying Schwartz space $\mathcal{S}(\mathbb{R}^p \times \mathbb{Z}^q, \mathbb{C})$,
represented as `Fin q → ℤ`-indexed Schwartz functions on `EuclideanSpace ℝ (Fin p)` with
rapid decay in `k : Fin q → ℤ` in every Schwartz seminorm. -/
structure Space (p q : ℕ) where
  /-- Slice `x ↦ f(x, k)` as a Schwartz function on `ℝ^p` for each `k : ℤ^q`. -/
  slice : DiscSpace q → 𝓢(RealSpace p, ℂ)
  /-- Rapid decay in `k` for every Schwartz seminorm `(a, b)` and every polynomial weight `d`. -/
  rapid : ∀ (d a b : ℕ), ∃ C : ℝ, ∀ k : DiscSpace q,
    (1 + (latLen k : ℝ)) ^ d * SchwartzMap.seminorm ℝ a b (slice k) ≤ C

namespace Space

variable {p q : ℕ}

/-- Pointwise evaluation `f (x, k)` for `f : Space p q`, `x : ℝ^p`, `k : ℤ^q`. -/
def eval (f : Space p q) (x : RealSpace p) (k : DiscSpace q) : ℂ :=
  f.slice k x

lemma eval_def (f : Space p q) (x : RealSpace p) (k : DiscSpace q) :
    f.eval x k = f.slice k x := rfl

@[ext] lemma ext {f g : Space p q} (h : ∀ k, f.slice k = g.slice k) : f = g := by
  cases f; cases g; congr; funext k; exact h k

/-- Every finitely supported family of Schwartz functions belongs to `Space p q`. -/
noncomputable def ofSingle (k₀ : DiscSpace q) (φ : 𝓢(RealSpace p, ℂ)) : Space p q where
  slice k := by classical exact if k = k₀ then φ else 0
  rapid d a b := by
    classical
    refine ⟨(1 + (latLen k₀ : ℝ)) ^ d * SchwartzMap.seminorm ℝ a b φ, fun k ↦ ?_⟩
    by_cases hk : k = k₀
    · subst hk; simp
    · simp only [hk, ↓reduceIte, map_zero, mul_zero]; positivity

/-- Zero element of `Space p q`. -/
noncomputable instance : Zero (Space p q) where
  zero := ⟨fun _ ↦ 0, fun _ _ _ ↦ ⟨0, fun _ ↦ by simp⟩⟩

/-- Addition on `Space p q`. -/
noncomputable instance : Add (Space p q) where
  add f g :=
    ⟨fun k ↦ f.slice k + g.slice k, fun d a b ↦ by
      obtain ⟨C₁, hC₁⟩ := f.rapid d a b
      obtain ⟨C₂, hC₂⟩ := g.rapid d a b
      refine ⟨C₁ + C₂, fun k ↦ ?_⟩
      have htri := map_add_le_add (SchwartzMap.seminorm ℝ a b) (f.slice k) (g.slice k)
      have hw : 0 ≤ (1 + (latLen k : ℝ)) ^ d := by positivity
      calc (1 + (latLen k : ℝ)) ^ d * SchwartzMap.seminorm ℝ a b (f.slice k + g.slice k)
          ≤ (1 + (latLen k : ℝ)) ^ d *
              (SchwartzMap.seminorm ℝ a b (f.slice k) + SchwartzMap.seminorm ℝ a b (g.slice k)) :=
            mul_le_mul_of_nonneg_left htri hw
        _ = (1 + (latLen k : ℝ)) ^ d * SchwartzMap.seminorm ℝ a b (f.slice k) +
              (1 + (latLen k : ℝ)) ^ d * SchwartzMap.seminorm ℝ a b (g.slice k) := mul_add ..
        _ ≤ C₁ + C₂ := add_le_add (hC₁ k) (hC₂ k)⟩

/-- Negation on `Space p q`. -/
noncomputable instance : Neg (Space p q) where
  neg f := ⟨fun k ↦ -f.slice k, fun d a b ↦ by
    obtain ⟨C, hC⟩ := f.rapid d a b
    exact ⟨C, fun k ↦ by simpa only [map_neg_eq_map] using hC k⟩⟩

private lemma seminorm_complex_smul (a b : ℕ) (c : ℂ) (φ : 𝓢(RealSpace p, ℂ)) :
    SchwartzMap.seminorm ℝ a b (c • φ) ≤ ‖c‖ * SchwartzMap.seminorm ℝ a b φ := by
  refine SchwartzMap.seminorm_le_bound ℝ a b _ (by positivity) fun x ↦ ?_
  have h1 : iteratedFDeriv ℝ b (⇑(c • φ)) x = c • iteratedFDeriv ℝ b (⇑φ) x := by
    have hfun : (⇑(c • φ) : RealSpace p → ℂ) = fun y ↦ c • φ y := rfl
    rw [hfun]
    exact iteratedFDeriv_const_smul_apply (R := ℂ) (φ.smooth b).contDiffAt
  rw [h1, norm_smul, ← mul_assoc, mul_comm (‖x‖ ^ a), mul_assoc]
  exact mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℝ a b φ x) (norm_nonneg c)

/-- Complex scalar multiplication on `Space p q`. -/
noncomputable instance : SMul ℂ (Space p q) where
  smul c f := ⟨fun k ↦ c • f.slice k, fun d a b ↦ by
    obtain ⟨C, hC⟩ := f.rapid d a b
    refine ⟨‖c‖ * max C 0, fun k ↦ ?_⟩
    calc (1 + (latLen k : ℝ)) ^ d * SchwartzMap.seminorm ℝ a b (c • f.slice k)
        ≤ (1 + (latLen k : ℝ)) ^ d * (‖c‖ * SchwartzMap.seminorm ℝ a b (f.slice k)) :=
          mul_le_mul_of_nonneg_left (seminorm_complex_smul a b c (f.slice k)) (by positivity)
      _ = ‖c‖ * ((1 + (latLen k : ℝ)) ^ d * SchwartzMap.seminorm ℝ a b (f.slice k)) := by ring
      _ ≤ ‖c‖ * max C 0 :=
          mul_le_mul_of_nonneg_left ((hC k).trans (le_max_left C 0)) (norm_nonneg c)⟩

/-- `AddCommGroup` structure on `Space p q`. -/
noncomputable instance : AddCommGroup (Space p q) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc ..
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := ext fun _ ↦ add_comm ..
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- `Module ℂ` structure on `Space p q`. -/
noncomputable instance : Module ℂ (Space p q) where
  one_smul _ := ext fun _ ↦ one_smul ℂ _
  mul_smul _ _ _ := ext fun _ ↦ mul_smul ..
  smul_zero _ := ext fun _ ↦ smul_zero _
  smul_add _ _ _ := ext fun _ ↦ smul_add ..
  add_smul _ _ _ := ext fun _ ↦ add_smul ..
  zero_smul _ := ext fun _ ↦ zero_smul ℂ _

@[simp] lemma slice_zero (k : DiscSpace q) : (0 : Space p q).slice k = 0 := rfl
@[simp] lemma slice_add (f g : Space p q) (k : DiscSpace q) :
    (f + g).slice k = f.slice k + g.slice k := rfl
@[simp] lemma slice_neg (f : Space p q) (k : DiscSpace q) : (-f).slice k = -f.slice k := rfl
@[simp] lemma slice_smul (c : ℂ) (f : Space p q) (k : DiscSpace q) :
    (c • f).slice k = c • f.slice k := rfl

end Space

/-! ### Section 3: Translation & Modulation Operators on `𝓢(ℝ^p, ℂ)` -/

/-- The exponential phase `e(t) = exp(2π i t)` used throughout Rieffel–Li. -/
noncomputable def ePhase (t : ℝ) : ℂ := torusPhase t

lemma ePhase_eq_exp (t : ℝ) : ePhase t = Complex.exp (2 * Real.pi * Complex.I * t) := rfl

@[simp] lemma ePhase_zero : ePhase 0 = 1 := torusPhase_zero
lemma ePhase_add (r s : ℝ) : ePhase (r + s) = ePhase r * ePhase s := torusPhase_add r s
lemma ePhase_neg (r : ℝ) : ePhase (-r) = star (ePhase r) := torusPhase_neg r
lemma ePhase_int (m : ℤ) : ePhase (m : ℝ) = 1 := torusPhase_int m
@[simp] lemma norm_ePhase (r : ℝ) : ‖ePhase r‖ = 1 := norm_torusPhase r

/-- Tempered growth of the affine translation `x ↦ x - a`. -/
lemma hasTemperateGrowth_sub_const {p : ℕ} (a : RealSpace p) :
    Function.HasTemperateGrowth (fun x : RealSpace p ↦ x - a) := by
  refine ⟨(contDiff_id.sub contDiff_const).of_le le_top, fun n ↦ ?_⟩
  cases n with
  | zero =>
    refine ⟨1, 1 + ‖a‖, fun x ↦ ?_⟩
    rw [norm_iteratedFDeriv_zero, pow_one]
    have h1 : ‖x - a‖ ≤ ‖x‖ + ‖a‖ := norm_sub_le x a
    have h2 : ‖x‖ + ‖a‖ ≤ (1 + ‖a‖) * (1 + ‖x‖) := by
      nlinarith [norm_nonneg x, norm_nonneg a]
    exact h1.trans h2
  | succ m =>
    refine ⟨0, 1, fun x ↦ ?_⟩
    rw [pow_zero, mul_one]
    cases m with
    | zero =>
      have hfd : fderiv ℝ (fun y : RealSpace p ↦ y - a) x = ContinuousLinearMap.id ℝ _ := by
        simpa using (hasFDerivAt_id x).sub_const a |>.fderiv
      rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_zero_eq_comp]
      simp only [Function.comp_apply, LinearIsometryEquiv.norm_map, hfd]
      exact ContinuousLinearMap.norm_id_le
    | succ k =>
      have hfd : (fun y : RealSpace p ↦ fderiv ℝ (fun z : RealSpace p ↦ z - a) y) =
          fun _ ↦ ContinuousLinearMap.id ℝ (RealSpace p) :=
        funext fun y ↦ by simpa using (hasFDerivAt_id y).sub_const a |>.fderiv
      rw [iteratedFDeriv_succ_eq_comp_right]
      simp only [Function.comp_apply, LinearIsometryEquiv.norm_map]
      rw [hfd, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
      simp

/-- Complex-valued Schwartz translation `(translateSchwartz a φ)(x) = φ(x - a)`. -/
noncomputable def translateSchwartz {p : ℕ} (a : RealSpace p) :
    𝓢(RealSpace p, ℂ) →L[ℂ] 𝓢(RealSpace p, ℂ) :=
  SchwartzMap.compCLM (𝕜 := ℂ) (g := fun x : RealSpace p ↦ x - a)
    (hasTemperateGrowth_sub_const a)
    (by
      refine ⟨1, 1 + ‖a‖, fun x ↦ ?_⟩
      have h1 : ‖x‖ ≤ ‖x - a‖ + ‖a‖ := by
        calc ‖x‖ = ‖(x - a) + a‖ := by rw [sub_add_cancel]
          _ ≤ ‖x - a‖ + ‖a‖ := norm_add_le _ _
      have h2 : ‖x - a‖ + ‖a‖ ≤ (1 + ‖a‖) * (1 + ‖x - a‖) ^ 1 := by
        rw [pow_one]; nlinarith [norm_nonneg (x - a), norm_nonneg a]
      exact h1.trans h2)

@[simp] lemma translateSchwartz_apply {p : ℕ} (a : RealSpace p) (φ : 𝓢(RealSpace p, ℂ))
    (x : RealSpace p) : translateSchwartz a φ x = φ (x - a) := rfl

/-- Explicit seminorm bound for `translateSchwartz a`: polynomial growth in `‖a‖`. -/
lemma seminorm_translateSchwartz_le {p : ℕ} (a : RealSpace p) (k n : ℕ) (φ : 𝓢(RealSpace p, ℂ)) :
    SchwartzMap.seminorm ℝ k n (translateSchwartz a φ) ≤
      (2 : ℝ) ^ k * (1 + ‖a‖) ^ k *
        (SchwartzMap.seminorm ℝ k n φ + SchwartzMap.seminorm ℝ 0 n φ) := by
  refine SchwartzMap.seminorm_le_bound ℝ k n _ (by positivity) fun x ↦ ?_
  have hderiv : iteratedFDeriv ℝ n (translateSchwartz a φ) x =
      iteratedFDeriv ℝ n φ (x - a) := by
    have hcomp : (translateSchwartz a φ : RealSpace p → ℂ) =
        fun y ↦ φ (y + (-a)) := funext fun y ↦ by simp [sub_eq_add_neg]
    rw [hcomp, iteratedFDeriv_comp_add_right n (-a) x, sub_eq_add_neg]
  rw [hderiv]
  have hnx : ‖x‖ ≤ ‖x - a‖ + ‖a‖ := by
    calc ‖x‖ = ‖(x - a) + a‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - a‖ + ‖a‖ := norm_add_le _ _
  have hpow : ‖x‖ ^ k ≤ (2 : ℝ) ^ k * (‖x - a‖ ^ k + ‖a‖ ^ k) := by
    have hm : ‖x - a‖ + ‖a‖ ≤ 2 * max ‖x - a‖ ‖a‖ := by
      have := le_max_left ‖x - a‖ ‖a‖; have := le_max_right ‖x - a‖ ‖a‖; linarith
    calc ‖x‖ ^ k ≤ (‖x - a‖ + ‖a‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) hnx k
      _ ≤ (2 * max ‖x - a‖ ‖a‖) ^ k := pow_le_pow_left₀ (by positivity) hm k
      _ = 2 ^ k * (max ‖x - a‖ ‖a‖) ^ k := mul_pow ..
      _ ≤ 2 ^ k * (‖x - a‖ ^ k + ‖a‖ ^ k) := by
          gcongr
          rcases le_total ‖x - a‖ ‖a‖ with h | h
          · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
          · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
  have hb1 : ‖x - a‖ ^ k * ‖iteratedFDeriv ℝ n φ (x - a)‖ ≤ SchwartzMap.seminorm ℝ k n φ :=
    SchwartzMap.le_seminorm ℝ k n φ (x - a)
  have hb0 : ‖iteratedFDeriv ℝ n φ (x - a)‖ ≤ SchwartzMap.seminorm ℝ 0 n φ := by
    simpa using SchwartzMap.le_seminorm ℝ 0 n φ (x - a)
  have ha1 : (1 : ℝ) ≤ (1 + ‖a‖) ^ k := one_le_pow₀ (by linarith [norm_nonneg a])
  have hak : ‖a‖ ^ k ≤ (1 + ‖a‖) ^ k := pow_le_pow_left₀ (norm_nonneg a) (by linarith) k
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n φ (x - a)‖
      ≤ 2 ^ k * (‖x - a‖ ^ k + ‖a‖ ^ k) * ‖iteratedFDeriv ℝ n φ (x - a)‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = 2 ^ k * (‖x - a‖ ^ k * ‖iteratedFDeriv ℝ n φ (x - a)‖ +
          ‖a‖ ^ k * ‖iteratedFDeriv ℝ n φ (x - a)‖) := by ring
    _ ≤ 2 ^ k * (SchwartzMap.seminorm ℝ k n φ +
          (1 + ‖a‖) ^ k * SchwartzMap.seminorm ℝ 0 n φ) := by gcongr
    _ ≤ 2 ^ k * ((1 + ‖a‖) ^ k * SchwartzMap.seminorm ℝ k n φ +
          (1 + ‖a‖) ^ k * SchwartzMap.seminorm ℝ 0 n φ) := by
        gcongr; exact le_mul_of_one_le_left (apply_nonneg _ _) ha1
    _ = 2 ^ k * (1 + ‖a‖) ^ k *
          (SchwartzMap.seminorm ℝ k n φ + SchwartzMap.seminorm ℝ 0 n φ) := by ring

private lemma norm_iteratedFDeriv_ePhase_inner_le {p : ℕ} (ξ : RealSpace p) (m : ℕ)
    (y : RealSpace p) :
    ‖iteratedFDeriv ℝ m (fun z : RealSpace p ↦ ePhase ⟪z, ξ⟫_ℝ) y‖ ≤
      (2 * Real.pi * ‖ξ‖) ^ m := by
  let L : RealSpace p →L[ℝ] ℂ :=
    (Complex.ofRealCLM.smulRight (2 * Real.pi * Complex.I)).comp (innerSL ℝ ξ)
  have hLnorm : ‖L‖ ≤ 2 * Real.pi * ‖ξ‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      Complex.ofRealCLM_apply, innerSL_apply_apply, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      abs_of_pos Real.pi_pos]
    calc |⟪ξ, v⟫_ℝ| * (2 * Real.pi) ≤ (‖ξ‖ * ‖v‖) * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm ξ v) (by positivity)
      _ = 2 * Real.pi * ‖ξ‖ * ‖v‖ := by ring
  have hfun : (fun z : RealSpace p ↦ ePhase ⟪z, ξ⟫_ℝ) = fun z ↦ Complex.exp (L z) :=
    funext fun z ↦ by
      simp only [ePhase_eq_exp, L, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, Complex.ofRealCLM_apply, innerSL_apply_apply,
        real_inner_comm ξ z, smul_eq_mul]
      ring_nf
  rw [hfun]
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun z : RealSpace p ↦ Complex.exp (L z)) :=
    ((Complex.contDiff_exp (𝕜 := ℂ) (n := (⊤ : ℕ∞))).restrict_scalars ℝ).comp L.contDiff
  have hnorm : ∀ r : ℕ, ∀ z : RealSpace p,
      ‖iteratedFDeriv ℝ r (fun w : RealSpace p ↦ Complex.exp (L w)) z‖ ≤ ‖L‖ ^ r := by
    intro r
    induction r with
    | zero =>
      intro z
      rw [norm_iteratedFDeriv_zero, pow_zero]
      have hre : (L z).re = 0 := by simp [L]
      rw [Complex.norm_exp, hre, Real.exp_zero]
    | succ k ih =>
      intro z
      rw [iteratedFDeriv_succ_eq_comp_right]
      simp only [Function.comp_apply]
      have hfd : ∀ w : RealSpace p,
          fderiv ℝ (fun u : RealSpace p ↦ Complex.exp (L u)) w = Complex.exp (L w) • L :=
        fun w ↦ by
          have h1 := (Complex.hasDerivAt_exp (L w)).hasFDerivAt
          have h2 := (h1.restrictScalars ℝ).comp w L.hasFDerivAt
          have h3 : ((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (L w))).restrictScalars
              ℝ).comp L = Complex.exp (L w) • L := by
            ext v; simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
          rw [h3] at h2
          exact h2.fderiv
      let B : ℂ →L[ℝ] (RealSpace p →L[ℝ] ℂ) :=
        { toFun := fun c ↦ c • L
          map_add' := fun _ _ ↦ add_smul _ _ _
          map_smul' := fun r c ↦ by
            ext v; simp only [FunLike.coe_smul, Pi.smul_apply, smul_assoc, RingHom.id_apply]
          cont := continuous_id.smul continuous_const }
      have hcomp_eq : (fun w : RealSpace p ↦
          fderiv ℝ (fun u : RealSpace p ↦ Complex.exp (L u)) w) =
          B ∘ (fun w : RealSpace p ↦ Complex.exp (L w)) := funext fun w ↦ by
        simp [B, hfd w]
      have hnormB : ‖B‖ ≤ ‖L‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun c ↦ ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        change ‖c • L v‖ ≤ ‖L‖ * ‖c‖ * ‖v‖
        rw [norm_smul]
        calc ‖c‖ * ‖L v‖ ≤ ‖c‖ * (‖L‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left (L.le_opNorm v) (norm_nonneg c)
          _ = ‖L‖ * ‖c‖ * ‖v‖ := by ring
      have hBcomp : iteratedFDeriv ℝ k (B ∘ fun w : RealSpace p ↦ Complex.exp (L w)) z =
          B.compContinuousMultilinearMap
            (iteratedFDeriv ℝ k (fun w : RealSpace p ↦ Complex.exp (L w)) z) :=
        B.iteratedFDeriv_comp_left hsmooth.contDiffAt (by simp)
      rw [hcomp_eq, hBcomp, LinearIsometryEquiv.norm_map]
      calc ‖B.compContinuousMultilinearMap
              (iteratedFDeriv ℝ k (fun w ↦ Complex.exp (L w)) z)‖
          ≤ ‖B‖ * ‖iteratedFDeriv ℝ k (fun w ↦ Complex.exp (L w)) z‖ :=
            B.norm_compContinuousMultilinearMap_le _
        _ ≤ ‖L‖ * ‖L‖ ^ k := mul_le_mul hnormB (ih z) (norm_nonneg _) (norm_nonneg L)
        _ = ‖L‖ ^ (k + 1) := by rw [pow_succ']
  exact (hnorm m y).trans (pow_le_pow_left₀ (norm_nonneg L) hLnorm m)

/-- Smoothness and tempered growth of the plane wave `x ↦ e(⟪x, ξ⟫)`. -/
lemma hasTemperateGrowth_ePhase_inner {p : ℕ} (ξ : RealSpace p) :
    Function.HasTemperateGrowth (fun x : RealSpace p ↦ ePhase ⟪x, ξ⟫_ℝ) := by
  let L : RealSpace p →L[ℝ] ℂ :=
    (Complex.ofRealCLM.smulRight (2 * Real.pi * Complex.I)).comp (innerSL ℝ ξ)
  have hfun : (fun x : RealSpace p ↦ ePhase ⟪x, ξ⟫_ℝ) = fun x ↦ Complex.exp (L x) :=
    funext fun x ↦ by
      simp only [ePhase_eq_exp, L, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, Complex.ofRealCLM_apply, innerSL_apply_apply,
        real_inner_comm ξ x, smul_eq_mul]
      ring_nf
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun x : RealSpace p ↦ ePhase ⟪x, ξ⟫_ℝ) := by
    rw [hfun]
    exact ((Complex.contDiff_exp (𝕜 := ℂ) (n := (⊤ : ℕ∞))).restrict_scalars ℝ).comp L.contDiff
  refine ⟨hsmooth, fun n ↦ ⟨0, (2 * Real.pi * ‖ξ‖) ^ n, fun x ↦ ?_⟩⟩
  rw [pow_zero, mul_one]
  exact norm_iteratedFDeriv_ePhase_inner_le ξ n x

/-- Complex-valued Schwartz modulation `(modulateSchwartz ξ φ)(x) = e(⟪x, ξ⟫) * φ(x)`. -/
noncomputable def modulateSchwartz {p : ℕ} (ξ : RealSpace p) :
    𝓢(RealSpace p, ℂ) →L[ℂ] 𝓢(RealSpace p, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : RealSpace p ↦ ePhase ⟪x, ξ⟫_ℝ)

@[simp] lemma modulateSchwartz_apply {p : ℕ} (ξ : RealSpace p) (φ : 𝓢(RealSpace p, ℂ))
    (x : RealSpace p) : modulateSchwartz ξ φ x = ePhase ⟪x, ξ⟫_ℝ * φ x := by
  change SchwartzMap.smulLeftCLM ℂ (fun y : RealSpace p ↦ ePhase ⟪y, ξ⟫_ℝ) φ x = _
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_ePhase_inner ξ), smul_eq_mul]

/-- Explicit Leibniz seminorm bound for `modulateSchwartz ξ`: polynomial growth in `‖ξ‖`. -/
lemma seminorm_modulateSchwartz_le {p : ℕ} (ξ : RealSpace p) (k n : ℕ) (φ : 𝓢(RealSpace p, ℂ)) :
    SchwartzMap.seminorm ℝ k n (modulateSchwartz ξ φ) ≤
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * (2 * Real.pi * ‖ξ‖) ^ j * SchwartzMap.seminorm ℝ k (n - j) φ := by
  have hnonneg : 0 ≤ ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) * (2 * Real.pi * ‖ξ‖) ^ j * SchwartzMap.seminorm ℝ k (n - j) φ :=
    Finset.sum_nonneg fun j _ ↦ by positivity
  refine SchwartzMap.seminorm_le_bound ℝ k n _ hnonneg fun x ↦ ?_
  have hfun : (modulateSchwartz ξ φ : RealSpace p → ℂ) =
      fun y ↦ (fun z ↦ ePhase ⟪z, ξ⟫_ℝ) y • (φ : RealSpace p → ℂ) y :=
    funext fun y ↦ by rw [modulateSchwartz_apply, smul_eq_mul]
  have hleib := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (n := n)
    (hasTemperateGrowth_ePhase_inner ξ).1 (φ.smooth ⊤) x (by simp)
  rw [hfun]
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y ↦ ePhase ⟪y, ξ⟫_ℝ • φ y) x‖
      ≤ ‖x‖ ^ k * ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * ‖iteratedFDeriv ℝ j (fun z ↦ ePhase ⟪z, ξ⟫_ℝ) x‖ *
            ‖iteratedFDeriv ℝ (n - j) φ x‖ :=
        mul_le_mul_of_nonneg_left hleib (by positivity)
    _ = ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * ‖iteratedFDeriv ℝ j (fun z ↦ ePhase ⟪z, ξ⟫_ℝ) x‖ *
            (‖x‖ ^ k * ‖iteratedFDeriv ℝ (n - j) φ x‖) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * (2 * Real.pi * ‖ξ‖) ^ j * SchwartzMap.seminorm ℝ k (n - j) φ :=
        Finset.sum_le_sum fun j _ ↦ by
          gcongr
          · exact norm_iteratedFDeriv_ePhase_inner_le ξ j x
          · exact SchwartzMap.le_seminorm ℝ k (n - j) φ x

/-- The $L^2$-inner product on `Space p q`, defined as the sum over $k \in \mathbb{Z}^q$ of
$\int_{\mathbb{R}^p} \overline{f(x, k)} g(x, k)\,dx$. -/
noncomputable def l2Inner {p q : ℕ} (f g : Space p q) : ℂ :=
  ∑' k : DiscSpace q, ∫ x : RealSpace p, star (f.slice k x) * g.slice k x

lemma l2Inner_def {p q : ℕ} (f g : Space p q) :
    l2Inner f g = ∑' k : DiscSpace q, ∫ x : RealSpace p, star (f.slice k x) * g.slice k x := rfl

/-! ### Section 4: Unitary Heisenberg Operators and Weyl Actions -/

/-- Auxiliary scalar seminorm bound for complex multiplication on `𝓢(ℝ^p, ℂ)`. -/
lemma seminorm_complex_smul_le {p : ℕ} (a b : ℕ) (c : ℂ) (φ : 𝓢(RealSpace p, ℂ)) :
    SchwartzMap.seminorm ℝ a b (c • φ) ≤ ‖c‖ * SchwartzMap.seminorm ℝ a b φ := by
  refine SchwartzMap.seminorm_le_bound ℝ a b _ (by positivity) fun x ↦ ?_
  have h1 : iteratedFDeriv ℝ b (⇑(c • φ)) x = c • iteratedFDeriv ℝ b (⇑φ) x := by
    have hfun : (⇑(c • φ) : RealSpace p → ℂ) = fun y ↦ c • φ y := rfl
    rw [hfun]
    exact iteratedFDeriv_const_smul_apply (R := ℂ) (φ.smooth b).contDiffAt
  rw [h1, norm_smul, ← mul_assoc, mul_comm (‖x‖ ^ a), mul_assoc]
  exact mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℝ a b φ x) (norm_nonneg c)

/-- Shift bound `1 + latLen k ≤ (1 + latLen (k - m)) * (1 + latLen m)`. -/
lemma one_add_latLen_le_mul_sub {q : ℕ} (k m : DiscSpace q) :
    (1 + (latLen k : ℝ)) ≤ (1 + (latLen (k - m) : ℝ)) * (1 + (latLen m : ℝ)) := by
  have htri : latLen k ≤ latLen (k - m) + latLen m := by
    have h := latLen_add_le (k - m) m
    simpa only [sub_add_cancel] using h
  have hcast : (latLen k : ℝ) ≤ (latLen (k - m) : ℝ) + (latLen m : ℝ) := by exact_mod_cast htri
  have h1 : (0 : ℝ) ≤ (latLen (k - m) : ℝ) := by positivity
  have h2 : (0 : ℝ) ≤ (latLen m : ℝ) := by positivity
  nlinarith

/-- For any alternating matrix `A`, `x · A y = -(y · A x)`. -/
lemma dotProduct_mulVec_comm_of_isAlternating {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.IsAlternating) (x y : ι → ℝ) :
    dotProduct x (A *ᵥ y) = -dotProduct y (A *ᵥ x) := by
  calc dotProduct x (A *ᵥ y)
      = dotProduct (x ᵥ* A) y := Matrix.dotProduct_mulVec x A y
    _ = dotProduct (Aᵀ *ᵥ x) y := by rw [Matrix.mulVec_transpose]
    _ = dotProduct ((-A) *ᵥ x) y := by rw [hA.transpose_eq_neg]
    _ = -dotProduct y (A *ᵥ x) := by rw [Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]

/-- For any alternating matrix `A`, `x · A x = 0`. -/
lemma dotProduct_mulVec_self_of_isAlternating {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.IsAlternating) (x : ι → ℝ) :
    dotProduct x (A *ᵥ x) = 0 := by
  have h := dotProduct_mulVec_comm_of_isAlternating hA x x
  linarith

/-- The projective Heisenberg unitary operator `W(a, ξ, m, η)` on `Space p q`, given by
`(heisenbergOp a ξ m η f)(x, k) = e(⟪x, ξ⟫ + k · η) * f(x - a, k - m)`. -/
noncomputable def heisenbergOp {p q : ℕ} (a ξ : RealSpace p) (m : DiscSpace q) (η : Fin q → ℝ)
    (f : Space p q) : Space p q where
  slice k :=
    ePhase (∑ j : Fin q, (k j : ℝ) * η j) •
      modulateSchwartz ξ (translateSchwartz a (f.slice (k - m)))
  rapid d a' b' := by
    let M := ∑ j ∈ Finset.range (b' + 1),
      (b'.choose j : ℝ) * (2 * Real.pi * ‖ξ‖) ^ j * ((2 : ℝ) ^ a' * (1 + ‖a‖) ^ a')
    have hM : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ by positivity
    have hC : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : DiscSpace q,
        (1 + (latLen k : ℝ)) ^ d *
          (SchwartzMap.seminorm ℝ a' (b' - j) (f.slice k) +
            SchwartzMap.seminorm ℝ 0 (b' - j) (f.slice k)) ≤ C := fun j ↦ by
      obtain ⟨C₁, hC₁⟩ := f.rapid d a' (b' - j)
      obtain ⟨C₂, hC₂⟩ := f.rapid d 0 (b' - j)
      refine ⟨max C₁ 0 + max C₂ 0, by positivity, fun k ↦ ?_⟩
      rw [mul_add]
      exact add_le_add ((hC₁ k).trans (le_max_left _ _)) ((hC₂ k).trans (le_max_left _ _))
    choose C hC0 hCbd using hC
    let Cmax : ℝ := ∑ j ∈ Finset.range (b' + 1), C j
    refine ⟨(1 + (latLen m : ℝ)) ^ d * M * Cmax, fun k ↦ ?_⟩
    have hphase : ‖ePhase (∑ j : Fin q, (k j : ℝ) * η j)‖ = 1 := norm_ePhase _
    have hsmul : SchwartzMap.seminorm ℝ a' b'
        (ePhase (∑ j : Fin q, (k j : ℝ) * η j) •
          modulateSchwartz ξ (translateSchwartz a (f.slice (k - m)))) ≤
        SchwartzMap.seminorm ℝ a' b'
          (modulateSchwartz ξ (translateSchwartz a (f.slice (k - m)))) := by
      simpa [hphase] using
        seminorm_complex_smul_le a' b' (ePhase (∑ j : Fin q, (k j : ℝ) * η j)) _
    have hmod := seminorm_modulateSchwartz_le ξ a' b' (translateSchwartz a (f.slice (k - m)))
    have hw : (1 + (latLen k : ℝ)) ^ d ≤
        (1 + (latLen m : ℝ)) ^ d * (1 + (latLen (k - m) : ℝ)) ^ d := by
      rw [← mul_pow, mul_comm (1 + (latLen m : ℝ))]
      exact pow_le_pow_left₀ (by positivity) (one_add_latLen_le_mul_sub k m) d
    have hstep : (1 + (latLen (k - m) : ℝ)) ^ d *
        SchwartzMap.seminorm ℝ a' b'
          (modulateSchwartz ξ (translateSchwartz a (f.slice (k - m)))) ≤
        M * Cmax := by
      have h1 : (1 + (latLen (k - m) : ℝ)) ^ d *
          SchwartzMap.seminorm ℝ a' b'
            (modulateSchwartz ξ (translateSchwartz a (f.slice (k - m)))) ≤
          ∑ j ∈ Finset.range (b' + 1),
            (b'.choose j : ℝ) * (2 * Real.pi * ‖ξ‖) ^ j * ((2 : ℝ) ^ a' * (1 + ‖a‖) ^ a') *
              ((1 + (latLen (k - m) : ℝ)) ^ d *
                (SchwartzMap.seminorm ℝ a' (b' - j) (f.slice (k - m)) +
                  SchwartzMap.seminorm ℝ 0 (b' - j) (f.slice (k - m)))) := by
        calc (1 + (latLen (k - m) : ℝ)) ^ d *
              SchwartzMap.seminorm ℝ a' b'
                (modulateSchwartz ξ (translateSchwartz a (f.slice (k - m))))
            ≤ (1 + (latLen (k - m) : ℝ)) ^ d *
                ∑ j ∈ Finset.range (b' + 1),
                  (b'.choose j : ℝ) * (2 * Real.pi * ‖ξ‖) ^ j *
                    SchwartzMap.seminorm ℝ a' (b' - j) (translateSchwartz a (f.slice (k - m))) :=
              mul_le_mul_of_nonneg_left hmod (by positivity)
          _ = ∑ j ∈ Finset.range (b' + 1),
                (b'.choose j : ℝ) * (2 * Real.pi * ‖ξ‖) ^ j *
                  ((1 + (latLen (k - m) : ℝ)) ^ d *
                    SchwartzMap.seminorm ℝ a' (b' - j)
                      (translateSchwartz a (f.slice (k - m)))) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ ≤ ∑ j ∈ Finset.range (b' + 1),
                (b'.choose j : ℝ) * (2 * Real.pi * ‖ξ‖) ^ j *
                  ((1 + (latLen (k - m) : ℝ)) ^ d *
                    ((2 : ℝ) ^ a' * (1 + ‖a‖) ^ a' *
                      (SchwartzMap.seminorm ℝ a' (b' - j) (f.slice (k - m)) +
                        SchwartzMap.seminorm ℝ 0 (b' - j) (f.slice (k - m))))) :=
              Finset.sum_le_sum fun j _ ↦ by
                gcongr; exact seminorm_translateSchwartz_le a a' (b' - j) (f.slice (k - m))
          _ = _ := Finset.sum_congr rfl fun j _ ↦ by ring
      have h2 : ∑ j ∈ Finset.range (b' + 1),
            (b'.choose j : ℝ) * (2 * Real.pi * ‖ξ‖) ^ j * ((2 : ℝ) ^ a' * (1 + ‖a‖) ^ a') *
              ((1 + (latLen (k - m) : ℝ)) ^ d *
                (SchwartzMap.seminorm ℝ a' (b' - j) (f.slice (k - m)) +
                  SchwartzMap.seminorm ℝ 0 (b' - j) (f.slice (k - m)))) ≤
          M * Cmax := by
        have hCmax_ge : ∀ j ∈ Finset.range (b' + 1), C j ≤ Cmax := fun j hj ↦
          Finset.single_le_sum (fun i _ ↦ hC0 i) hj
        calc _ ≤ ∑ j ∈ Finset.range (b' + 1),
              (b'.choose j : ℝ) * (2 * Real.pi * ‖ξ‖) ^ j * ((2 : ℝ) ^ a' * (1 + ‖a‖) ^ a') *
                Cmax :=
            Finset.sum_le_sum fun j hj ↦
              mul_le_mul_of_nonneg_left ((hCbd j (k - m)).trans (hCmax_ge j hj)) (by positivity)
          _ = M * Cmax := (Finset.sum_mul ..).symm
      exact h1.trans h2
    calc (1 + (latLen k : ℝ)) ^ d *
          SchwartzMap.seminorm ℝ a' b'
            (ePhase (∑ j : Fin q, (k j : ℝ) * η j) •
              modulateSchwartz ξ (translateSchwartz a (f.slice (k - m))))
        ≤ (1 + (latLen k : ℝ)) ^ d *
            SchwartzMap.seminorm ℝ a' b'
              (modulateSchwartz ξ (translateSchwartz a (f.slice (k - m)))) :=
          mul_le_mul_of_nonneg_left hsmul (by positivity)
      _ ≤ (1 + (latLen m : ℝ)) ^ d * (1 + (latLen (k - m) : ℝ)) ^ d *
            SchwartzMap.seminorm ℝ a' b'
              (modulateSchwartz ξ (translateSchwartz a (f.slice (k - m)))) :=
          mul_le_mul_of_nonneg_right hw (apply_nonneg _ _)
      _ = (1 + (latLen m : ℝ)) ^ d *
            ((1 + (latLen (k - m) : ℝ)) ^ d *
              SchwartzMap.seminorm ℝ a' b'
                (modulateSchwartz ξ (translateSchwartz a (f.slice (k - m))))) := by ring
      _ ≤ (1 + (latLen m : ℝ)) ^ d * (M * Cmax) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = (1 + (latLen m : ℝ)) ^ d * M * Cmax := by ring

@[simp] lemma heisenbergOp_eval {p q : ℕ} (a ξ : RealSpace p) (m : DiscSpace q) (η : Fin q → ℝ)
    (f : Space p q) (x : RealSpace p) (k : DiscSpace q) :
    (heisenbergOp a ξ m η f).eval x k =
      ePhase (⟪x, ξ⟫_ℝ + ∑ j : Fin q, (k j : ℝ) * η j) * f.eval (x - a) (k - m) := by
  simp only [Space.eval, heisenbergOp, smul_apply, modulateSchwartz_apply,
    translateSchwartz_apply, smul_eq_mul, ePhase_add]
  ring

@[simp] lemma heisenbergOp_zero_args {p q : ℕ} (f : Space p q) :
    heisenbergOp (0 : RealSpace p) 0 (0 : DiscSpace q) 0 f = f := by
  ext k x
  change (heisenbergOp 0 0 0 0 f).eval x k = f.eval x k
  simp [heisenbergOp_eval]

lemma heisenbergOp_add {p q : ℕ} (a ξ : RealSpace p) (m : DiscSpace q) (η : Fin q → ℝ)
    (f g : Space p q) :
    heisenbergOp a ξ m η (f + g) = heisenbergOp a ξ m η f + heisenbergOp a ξ m η g := by
  ext k x
  change (heisenbergOp a ξ m η (f + g)).eval x k =
    (heisenbergOp a ξ m η f).eval x k + (heisenbergOp a ξ m η g).eval x k
  rw [heisenbergOp_eval, heisenbergOp_eval, heisenbergOp_eval]
  change _ * (f.slice (k - m) (x - a) + g.slice (k - m) (x - a)) = _
  rw [mul_add]; rfl

lemma heisenbergOp_smul {p q : ℕ} (a ξ : RealSpace p) (m : DiscSpace q) (η : Fin q → ℝ)
    (c : ℂ) (f : Space p q) :
    heisenbergOp a ξ m η (c • f) = c • heisenbergOp a ξ m η f := by
  ext k x
  change (heisenbergOp a ξ m η (c • f)).eval x k = c * (heisenbergOp a ξ m η f).eval x k
  rw [heisenbergOp_eval, heisenbergOp_eval]
  change _ * (c * f.slice (k - m) (x - a)) = c * (_ * f.slice (k - m) (x - a))
  ring

/-- Composition law of the Heisenberg operators:
`W(a₁, ξ₁, m₁, η₁) (W(a₂, ξ₂, m₂, η₂) f) = e(-⟪a₁, ξ₂⟫ - m₁ · η₂) • W(...) f`. -/
lemma heisenbergOp_comp {p q : ℕ} (a₁ ξ₁ a₂ ξ₂ : RealSpace p) (m₁ m₂ : DiscSpace q)
    (η₁ η₂ : Fin q → ℝ) (f : Space p q) :
    heisenbergOp a₁ ξ₁ m₁ η₁ (heisenbergOp a₂ ξ₂ m₂ η₂ f) =
      ePhase (-(⟪a₁, ξ₂⟫_ℝ + ∑ j : Fin q, (m₁ j : ℝ) * η₂ j)) •
        heisenbergOp (a₁ + a₂) (ξ₁ + ξ₂) (m₁ + m₂) (η₁ + η₂) f := by
  ext k x
  change (heisenbergOp a₁ ξ₁ m₁ η₁ (heisenbergOp a₂ ξ₂ m₂ η₂ f)).eval x k =
    ePhase (-(⟪a₁, ξ₂⟫_ℝ + ∑ j : Fin q, (m₁ j : ℝ) * η₂ j)) *
      (heisenbergOp (a₁ + a₂) (ξ₁ + ξ₂) (m₁ + m₂) (η₁ + η₂) f).eval x k
  simp only [heisenbergOp_eval]
  rw [← mul_assoc, ← mul_assoc, ← ePhase_add, ← ePhase_add, sub_sub, sub_sub]
  congr 2
  rw [inner_sub_left, inner_add_right]
  have hsum : ∑ j : Fin q, ((k - m₁) j : ℝ) * η₂ j =
      (∑ j : Fin q, (k j : ℝ) * η₂ j) - ∑ j : Fin q, (m₁ j : ℝ) * η₂ j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.sub_apply, Int.cast_sub]; ring
  have hsum2 : ∑ j : Fin q, (k j : ℝ) * (η₁ + η₂) j =
      (∑ j : Fin q, (k j : ℝ) * η₁ j) + ∑ j : Fin q, (k j : ℝ) * η₂ j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.add_apply]; ring
  rw [hsum, hsum2]; ring

/-- Right Weyl action of the generator `U_l` on `Space p q`:
`(rightWeyl D l f)(x, k) = e(-(T l · J' T l)/2) * e(⟪x, P''_ℝ(T l)⟫ + k · P''_ℤ(T l)) *
f(x - P'_ℝ(T l), k - l₂)`. -/
noncomputable def rightWeyl {p q : ℕ} (D : SymplecticFrame p q) (l : Fin (2 * p) ⊕ Fin q → ℤ)
    (f : Space p q) : Space p q :=
  let v := D.embedT *ᵥ SymplecticFrame.castLat l
  ePhase (-dotProduct v (PaperLib.Matrix.blockSymplecticJPos ℝ p q *ᵥ v) / 2) •
    heisenbergOp (projReal v) (projDualReal v) (fun j ↦ l (Sum.inr j)) (projDualDisc v) f

lemma rightWeyl_def {p q : ℕ} (D : SymplecticFrame p q) (l : Fin (2 * p) ⊕ Fin q → ℤ)
    (f : Space p q) :
    rightWeyl D l f =
      let v := D.embedT *ᵥ SymplecticFrame.castLat l
      ePhase (-dotProduct v (PaperLib.Matrix.blockSymplecticJPos ℝ p q *ᵥ v) / 2) •
        heisenbergOp (projReal v) (projDualReal v) (fun j ↦ l (Sum.inr j)) (projDualDisc v) f := rfl

/-- Left Weyl action of the generator `V_l` on `Space p q`:
`(leftWeyl D l f)(x, k) = e(-(S l · J' S l)/2) * e(⟪x, -P''_ℝ(S l)⟫ + k · (-P''_ℤ(S l))) *
f(x + P'_ℝ(S l), k + l₂)`. -/
noncomputable def leftWeyl {p q : ℕ} (D : SymplecticFrame p q) (l : Fin (2 * p) ⊕ Fin q → ℤ)
    (f : Space p q) : Space p q :=
  let w := D.embedS *ᵥ SymplecticFrame.castLat l
  ePhase (-dotProduct w (PaperLib.Matrix.blockSymplecticJPos ℝ p q *ᵥ w) / 2) •
    heisenbergOp (-projReal w) (-projDualReal w) (fun j ↦ -l (Sum.inr j)) (-projDualDisc w) f

lemma leftWeyl_def {p q : ℕ} (D : SymplecticFrame p q) (l : Fin (2 * p) ⊕ Fin q → ℤ)
    (f : Space p q) :
    leftWeyl D l f =
      let w := D.embedS *ᵥ SymplecticFrame.castLat l
      ePhase (-dotProduct w (PaperLib.Matrix.blockSymplecticJPos ℝ p q *ᵥ w) / 2) •
        heisenbergOp (-projReal w) (-projDualReal w) (fun j ↦ -l (Sum.inr j)) (-projDualDisc w)
          f := rfl

@[simp] lemma rightWeyl_zero {p q : ℕ} (D : SymplecticFrame p q) (f : Space p q) :
    rightWeyl D 0 f = f := by
  have hcast : SymplecticFrame.castLat (0 : Fin (2 * p) ⊕ Fin q → ℤ) = 0 := funext fun _ ↦ by
    simp [SymplecticFrame.castLat]
  simp only [rightWeyl, hcast, Matrix.mulVec_zero, dotProduct_zero, neg_zero, zero_div, ePhase_zero,
    one_smul, Pi.zero_apply]
  have h1 : projReal (0 : Fin (2 * p) ⊕ Fin q ⊕ Fin q → ℝ) = 0 := by ext i; rfl
  have h2 : projDualReal (0 : Fin (2 * p) ⊕ Fin q ⊕ Fin q → ℝ) = 0 := by ext i; rfl
  have h3 : projDualDisc (0 : Fin (2 * p) ⊕ Fin q ⊕ Fin q → ℝ) = 0 := rfl
  rw [h1, h2, h3]
  exact heisenbergOp_zero_args f

@[simp] lemma leftWeyl_zero {p q : ℕ} (D : SymplecticFrame p q) (f : Space p q) :
    leftWeyl D 0 f = f := by
  have hcast : SymplecticFrame.castLat (0 : Fin (2 * p) ⊕ Fin q → ℤ) = 0 := funext fun _ ↦ by
    simp [SymplecticFrame.castLat]
  simp only [leftWeyl, hcast, Matrix.mulVec_zero, dotProduct_zero, neg_zero, zero_div, ePhase_zero,
    one_smul, Pi.zero_apply, neg_zero]
  have h1 : projReal (0 : Fin (2 * p) ⊕ Fin q ⊕ Fin q → ℝ) = 0 := by ext i; rfl
  have h2 : projDualReal (0 : Fin (2 * p) ⊕ Fin q ⊕ Fin q → ℝ) = 0 := by ext i; rfl
  have h3 : projDualDisc (0 : Fin (2 * p) ⊕ Fin q ⊕ Fin q → ℝ) = 0 := rfl
  rw [h1, h2, h3, neg_zero, neg_zero]
  exact heisenbergOp_zero_args f

lemma rightWeyl_add {p q : ℕ} (D : SymplecticFrame p q) (l : Fin (2 *
  p) ⊕ Fin q → ℤ) (f g : Space p q) :
    rightWeyl D l (f + g) = rightWeyl D l f + rightWeyl D l g := by
  dsimp only [rightWeyl]; rw [heisenbergOp_add, smul_add]

lemma rightWeyl_smul {p q : ℕ} (D : SymplecticFrame p q) (l : Fin (2 * p) ⊕ Fin q → ℤ) (c : ℂ)
    (f : Space p q) : rightWeyl D l (c • f) = c • rightWeyl D l f := by
  dsimp only [rightWeyl]; rw [heisenbergOp_smul, smul_comm]

lemma leftWeyl_add {p q : ℕ} (D : SymplecticFrame p q) (l : Fin (2 *
  p) ⊕ Fin q → ℤ) (f g : Space p q) :
    leftWeyl D l (f + g) = leftWeyl D l f + leftWeyl D l g := by
  dsimp only [leftWeyl]; rw [heisenbergOp_add, smul_add]

lemma leftWeyl_smul {p q : ℕ} (D : SymplecticFrame p q) (l : Fin (2 * p) ⊕ Fin q → ℤ) (c : ℂ)
    (f : Space p q) : leftWeyl D l (c • f) = c • leftWeyl D l f := by
  dsimp only [leftWeyl]; rw [heisenbergOp_smul, smul_comm]

/-- Quadratic bilinear expansion `(v + w) · A (v + w) = v·Av + v·Aw + w·Av + w·Aw`. -/
private lemma dotProduct_add_mulVec_add {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (v w : ι → ℝ) :
    dotProduct (v + w) (A *ᵥ (v + w)) =
      dotProduct v (A *ᵥ v) + dotProduct v (A *ᵥ w) +
        dotProduct w (A *ᵥ v) + dotProduct w (A *ᵥ w) := by
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]; ring

private lemma castLat_add {p q : ℕ} (l₁ l₂ : Fin (2 * p) ⊕ Fin q → ℤ) :
    SymplecticFrame.castLat (l₁ + l₂) = SymplecticFrame.castLat l₁ + SymplecticFrame.castLat l₂ :=
  funext fun i ↦ by simp [SymplecticFrame.castLat]

private lemma castLat_neg {p q : ℕ} (l : Fin (2 * p) ⊕ Fin q → ℤ) :
    SymplecticFrame.castLat (-l) = -SymplecticFrame.castLat l :=
  funext fun i ↦ by simp [SymplecticFrame.castLat]

/-- **Right Weyl twisted group law**:
`rightWeyl D l₂ (rightWeyl D l₁ f) = e((l₁ · γ l₂)/2) • rightWeyl D (l₁ + l₂) f`,
corresponding to `(f · U_{l₁}) · U_{l₂} = f · (U_{l₁} U_{l₂}) = ω_γ(l₁, l₂) (f · U_{l₁+l₂})`. -/
theorem rightWeyl_comp {p q : ℕ} (D : SymplecticFrame p q) (l₁ l₂ : Fin (2 * p) ⊕ Fin q → ℤ)
    (f : Space p q) :
    rightWeyl D l₂ (rightWeyl D l₁ f) =
      ePhase (dotProduct (SymplecticFrame.castLat l₁) (D.γ *ᵥ SymplecticFrame.castLat l₂) / 2) •
        rightWeyl D (l₁ + l₂) f := by
  set v₁ := D.embedT *ᵥ SymplecticFrame.castLat l₁
  set v₂ := D.embedT *ᵥ SymplecticFrame.castLat l₂
  set J' := PaperLib.Matrix.blockSymplecticJPos ℝ p q
  have hv12 : D.embedT *ᵥ SymplecticFrame.castLat (l₁ + l₂) = v₁ + v₂ := by
    rw [castLat_add, Matrix.mulVec_add]
  change ePhase (-dotProduct v₂ (J' *ᵥ v₂) / 2) •
      heisenbergOp (projReal v₂) (projDualReal v₂) (fun j ↦ l₂ (Sum.inr j)) (projDualDisc v₂)
        (ePhase (-dotProduct v₁ (J' *ᵥ v₁) / 2) •
          heisenbergOp (projReal v₁) (projDualReal v₁) (fun j ↦ l₁ (Sum.inr j))
            (projDualDisc v₁) f) = _
  rw [heisenbergOp_smul, smul_smul, heisenbergOp_comp, smul_smul]
  have hsum_disc : (fun j : Fin q ↦ l₂ (Sum.inr j)) + (fun j : Fin q ↦ l₁ (Sum.inr j)) =
      fun j : Fin q ↦ (l₁ + l₂) (Sum.inr j) := funext fun j ↦ by
    simp only [Pi.add_apply]; ring
  have hpr : projReal v₂ + projReal v₁ = projReal (v₁ + v₂) := by
    rw [add_comm, projReal_add]
  have hpdr : projDualReal v₂ + projDualReal v₁ = projDualReal (v₁ + v₂) := by
    rw [add_comm, projDualReal_add]
  have hpdd : projDualDisc v₂ + projDualDisc v₁ = projDualDisc (v₁ + v₂) := by
    rw [add_comm, projDualDisc_add]
  rw [hpr, hpdr, hsum_disc, hpdd]
  change _ = ePhase (dotProduct (SymplecticFrame.castLat l₁)
    (D.γ *ᵥ SymplecticFrame.castLat l₂) / 2) •
      (ePhase (-dotProduct (D.embedT *ᵥ SymplecticFrame.castLat (l₁ + l₂))
        (J' *ᵥ (D.embedT *ᵥ SymplecticFrame.castLat (l₁ + l₂))) / 2) •
      heisenbergOp (projReal (D.embedT *ᵥ SymplecticFrame.castLat (l₁ + l₂)))
        (projDualReal (D.embedT *ᵥ SymplecticFrame.castLat (l₁ + l₂)))
        (fun j ↦ (l₁ + l₂) (Sum.inr j))
        (projDualDisc (D.embedT *ᵥ SymplecticFrame.castLat (l₁ + l₂))) f)
  rw [hv12, smul_smul]
  congr 1
  rw [← ePhase_add, ← ePhase_add, ← ePhase_add]
  congr 1
  have hpair : ⟪projReal v₂, projDualReal v₁⟫_ℝ +
      ∑ j : Fin q, (l₂ (Sum.inr j) : ℝ) * projDualDisc v₁ j =
      dotProduct v₂ (J' *ᵥ v₁) := by
    rw [dotProduct_liSymplecticJPos_mulVec]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ by rw [D.projDisc_embedT l₂ j]
  have hJ : dotProduct (SymplecticFrame.castLat l₁) (D.γ *ᵥ SymplecticFrame.castLat l₂) =
      dotProduct v₁ (J' *ᵥ v₂) - dotProduct v₂ (J' *ᵥ v₁) := by
    rw [← D.dotProduct_embedT_J l₁ l₂, dotProduct_liSymplecticJ_mulVec]
  rw [hpair, hJ, dotProduct_add_mulVec_add]; ring

/-- **Left Weyl twisted group law**:
`leftWeyl D l₁ (leftWeyl D l₂ f) = e((l₁ · γ' l₂)/2) • leftWeyl D (l₁ + l₂) f`,
corresponding to `V_{l₁} · (V_{l₂} · f) = (V_{l₁} V_{l₂}) · f = ω_{γ'}(l₁, l₂) (V_{l₁+l₂} · f)`
(note `Ω⁻¹(l₁, l₂) = e((γ' l₁ · l₂)/2) = e(-(l₁ · γ' l₂)/2)`, while `V_{l₁} V_{l₂}` carries
`e((l₁ · γ' l₂)/2) = e((l₂ · (-γ') l₁)/2)`). -/
theorem leftWeyl_comp {p q : ℕ} (D : SymplecticFrame p q) (l₁ l₂ : Fin (2 * p) ⊕ Fin q → ℤ)
    (f : Space p q) :
    leftWeyl D l₁ (leftWeyl D l₂ f) =
      ePhase (dotProduct (SymplecticFrame.castLat l₁) (D.γDual *ᵥ SymplecticFrame.castLat l₂) / 2) •
        leftWeyl D (l₁ + l₂) f := by
  set w₁ := D.embedS *ᵥ SymplecticFrame.castLat l₁
  set w₂ := D.embedS *ᵥ SymplecticFrame.castLat l₂
  set J' := PaperLib.Matrix.blockSymplecticJPos ℝ p q
  have hw12 : D.embedS *ᵥ SymplecticFrame.castLat (l₁ + l₂) = w₁ + w₂ := by
    rw [castLat_add, Matrix.mulVec_add]
  change ePhase (-dotProduct w₁ (J' *ᵥ w₁) / 2) •
      heisenbergOp (-projReal w₁) (-projDualReal w₁) (fun j ↦ -l₁ (Sum.inr j)) (-projDualDisc w₁)
        (ePhase (-dotProduct w₂ (J' *ᵥ w₂) / 2) •
          heisenbergOp (-projReal w₂) (-projDualReal w₂) (fun j ↦ -l₂ (Sum.inr j))
            (-projDualDisc w₂) f) = _
  rw [heisenbergOp_smul, smul_smul, heisenbergOp_comp, smul_smul]
  have hsum_disc : (fun j : Fin q ↦ -l₁ (Sum.inr j)) + (fun j : Fin q ↦ -l₂ (Sum.inr j)) =
      fun j : Fin q ↦ -(l₁ + l₂) (Sum.inr j) := funext fun j ↦ by
    simp only [Pi.add_apply]; ring
  have hpr : -projReal w₁ + -projReal w₂ = -projReal (w₁ + w₂) := by
    rw [projReal_add, neg_add]
  have hpdr : -projDualReal w₁ + -projDualReal w₂ = -projDualReal (w₁ + w₂) := by
    rw [projDualReal_add, neg_add]
  have hpdd : -projDualDisc w₁ + -projDualDisc w₂ = -projDualDisc (w₁ + w₂) := by
    rw [projDualDisc_add, neg_add]
  rw [hpr, hpdr, hsum_disc, hpdd]
  change _ = ePhase (dotProduct (SymplecticFrame.castLat l₁)
    (D.γDual *ᵥ SymplecticFrame.castLat l₂) / 2) •
      (ePhase (-dotProduct (D.embedS *ᵥ SymplecticFrame.castLat (l₁ + l₂))
        (J' *ᵥ (D.embedS *ᵥ SymplecticFrame.castLat (l₁ + l₂))) / 2) •
      heisenbergOp (-projReal (D.embedS *ᵥ SymplecticFrame.castLat (l₁ + l₂)))
        (-projDualReal (D.embedS *ᵥ SymplecticFrame.castLat (l₁ + l₂)))
        (fun j ↦ -(l₁ + l₂) (Sum.inr j))
        (-projDualDisc (D.embedS *ᵥ SymplecticFrame.castLat (l₁ + l₂))) f)
  rw [hw12, smul_smul]
  congr 1
  rw [← ePhase_add, ← ePhase_add, ← ePhase_add]
  congr 1
  have hpair : ⟪-projReal w₁, -projDualReal w₂⟫_ℝ +
      ∑ j : Fin q, ((-l₁ (Sum.inr j) : ℤ) : ℝ) * (-projDualDisc w₂) j =
      dotProduct w₁ (J' *ᵥ w₂) := by
    rw [inner_neg_left, inner_neg_right, neg_neg, dotProduct_liSymplecticJPos_mulVec]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Int.cast_neg, Pi.neg_apply, neg_mul_neg]
    rw [← D.projDisc_embedS l₁ j]
  have hJ : dotProduct (SymplecticFrame.castLat l₁) (D.γDual *ᵥ SymplecticFrame.castLat l₂) =
      dotProduct w₂ (J' *ᵥ w₁) - dotProduct w₁ (J' *ᵥ w₂) := by
    have h1 := D.dotProduct_embedS_J l₁ l₂
    rw [dotProduct_liSymplecticJ_mulVec] at h1
    linarith
  rw [hpair, hJ, dotProduct_add_mulVec_add]; ring

/-- **Bimodule commutativity**: the left and right Weyl actions commute on the nose:
`leftWeyl D l₂ (rightWeyl D l₁ f) = rightWeyl D l₁ (leftWeyl D l₂ f)`. -/
theorem leftWeyl_rightWeyl_comm {p q : ℕ} (D : SymplecticFrame p q)
    (l₁ l₂ : Fin (2 * p) ⊕ Fin q → ℤ) (f : Space p q) :
    leftWeyl D l₂ (rightWeyl D l₁ f) = rightWeyl D l₁ (leftWeyl D l₂ f) := by
  set v := D.embedT *ᵥ SymplecticFrame.castLat l₁
  set w := D.embedS *ᵥ SymplecticFrame.castLat l₂
  set J' := PaperLib.Matrix.blockSymplecticJPos ℝ p q
  change ePhase (-dotProduct w (J' *ᵥ w) / 2) •
      heisenbergOp (-projReal w) (-projDualReal w) (fun j ↦ -l₂ (Sum.inr j)) (-projDualDisc w)
        (ePhase (-dotProduct v (J' *ᵥ v) / 2) •
          heisenbergOp (projReal v) (projDualReal v) (fun j ↦ l₁ (Sum.inr j)) (projDualDisc v) f) =
    ePhase (-dotProduct v (J' *ᵥ v) / 2) •
      heisenbergOp (projReal v) (projDualReal v) (fun j ↦ l₁ (Sum.inr j)) (projDualDisc v)
        (ePhase (-dotProduct w (J' *ᵥ w) / 2) •
          heisenbergOp (-projReal w) (-projDualReal w) (fun j ↦ -l₂ (Sum.inr j))
            (-projDualDisc w) f)
  rw [heisenbergOp_smul, heisenbergOp_smul, smul_smul, smul_smul, heisenbergOp_comp,
    heisenbergOp_comp, smul_smul, smul_smul]
  have h1 : -projReal w + projReal v = projReal v + -projReal w := add_comm _ _
  have h2 : -projDualReal w + projDualReal v = projDualReal v + -projDualReal w := add_comm _ _
  have h3 : (fun j : Fin q ↦ -l₂ (Sum.inr j)) + (fun j : Fin q ↦ l₁ (Sum.inr j)) =
      (fun j : Fin q ↦ l₁ (Sum.inr j)) + (fun j : Fin q ↦ -l₂ (Sum.inr j)) := add_comm _ _
  have h4 : -projDualDisc w + projDualDisc v = projDualDisc v + -projDualDisc w := add_comm _ _
  rw [h1, h2, h3, h4]
  congr 1
  have hp1 : -(⟪-projReal w, projDualReal v⟫_ℝ +
      ∑ j : Fin q, ((-l₂ (Sum.inr j) : ℤ) : ℝ) * projDualDisc v j) =
      dotProduct w (J' *ᵥ v) := by
    rw [inner_neg_left, dotProduct_liSymplecticJPos_mulVec]
    have hs : ∑ j : Fin q, ((-l₂ (Sum.inr j) : ℤ) : ℝ) * projDualDisc v j =
        -(∑ j : Fin q, projDisc w j * projDualDisc v j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Int.cast_neg, neg_mul]
      rw [← D.projDisc_embedS l₂ j]
    rw [hs]; ring
  have hp2 : -(⟪projReal v, -projDualReal w⟫_ℝ +
      ∑ j : Fin q, (l₁ (Sum.inr j) : ℝ) * (-projDualDisc w) j) =
      dotProduct v (J' *ᵥ w) := by
    rw [inner_neg_right, dotProduct_liSymplecticJPos_mulVec]
    have hs : ∑ j : Fin q, (l₁ (Sum.inr j) : ℝ) * (-projDualDisc w) j =
        -(∑ j : Fin q, projDisc v j * projDualDisc w j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Pi.neg_apply, mul_neg]
      rw [← D.projDisc_embedT l₁ j]
    rw [hs]; ring
  rw [hp1, hp2]
  simp_rw [← ePhase_add]
  have hdiff : dotProduct v (J' *ᵥ w) - dotProduct w (J' *ᵥ v) =
      ((∑ i : Fin (2 * p), l₁ (Sum.inl i) * l₂ (Sum.inl i) : ℤ) : ℝ) := by
    rw [← dotProduct_liSymplecticJ_mulVec, D.dotProduct_embedT_J_embedS l₁ l₂]
  have harg : -dotProduct v (J' *ᵥ v) / 2 + -dotProduct w (J' *ᵥ w) / 2 +
        dotProduct v (J' *ᵥ w) =
      (-dotProduct w (J' *ᵥ w) / 2 + -dotProduct v (J' *ᵥ v) / 2 +
        dotProduct w (J' *ᵥ v)) +
        ((∑ i : Fin (2 * p), l₁ (Sum.inl i) * l₂ (Sum.inl i) : ℤ) : ℝ) := by
    linarith
  rw [harg]
  exact ((ePhase_add _ ((∑ i : Fin (2 * p), l₁ (Sum.inl i) * l₂ (Sum.inl i) : ℤ) : ℝ)).trans
    (by rw [ePhase_int, mul_one])).symm

/-- Exact inversion formula for `rightWeyl`: `rightWeyl D (-l) (rightWeyl D l f) = f`. -/
lemma rightWeyl_neg_comp {p q : ℕ} (D : SymplecticFrame p q) (l : Fin (2 *
  p) ⊕ Fin q → ℤ) (f : Space p q) :
    rightWeyl D (-l) (rightWeyl D l f) = f := by
  rw [rightWeyl_comp, add_neg_cancel, rightWeyl_zero, castLat_neg, Matrix.mulVec_neg,
    dotProduct_neg, dotProduct_mulVec_self_of_isAlternating D.isAlt, neg_zero, zero_div,
    ePhase_zero, one_smul]

/-- Exact inversion formula for `leftWeyl`: `leftWeyl D (-l) (leftWeyl D l f) = f`. -/
lemma leftWeyl_neg_comp {p q : ℕ} (D : SymplecticFrame p q) (l : Fin (2 *
  p) ⊕ Fin q → ℤ) (f : Space p q) :
    leftWeyl D (-l) (leftWeyl D l f) = f := by
  rw [leftWeyl_comp, neg_add_cancel, leftWeyl_zero, castLat_neg, neg_dotProduct,
    dotProduct_mulVec_self_of_isAlternating D.isAlt_γDual, neg_zero, zero_div,
    ePhase_zero, one_smul]

/-! ### Section 5: $L^2$-Inner Product Identities & Inner Product Coefficients -/

/-- `heisenbergOp` preserves the $L^2$-inner product:
`l2Inner (heisenbergOp a ξ m η f) (heisenbergOp a ξ m η g) = l2Inner f g`. -/
lemma l2Inner_heisenbergOp {p q : ℕ} (a ξ : RealSpace p) (m : DiscSpace q) (η : Fin q → ℝ)
    (f g : Space p q) :
    l2Inner (heisenbergOp a ξ m η f) (heisenbergOp a ξ m η g) = l2Inner f g := by
  unfold l2Inner
  have hterm : ∀ k : DiscSpace q,
      ∫ x : RealSpace p,
          star ((heisenbergOp a ξ m η f).slice k x) * (heisenbergOp a ξ m η g).slice k x =
        ∫ x : RealSpace p, star (f.slice (k - m) x) * g.slice (k - m) x := fun k ↦ by
    have hfun : (fun x : RealSpace p ↦
        star ((heisenbergOp a ξ m η f).slice k x) * (heisenbergOp a ξ m η g).slice k x) =
        fun x ↦ star (f.slice (k - m) (x - a)) * g.slice (k - m) (x - a) := funext fun x ↦ by
      change star ((heisenbergOp a ξ m η f).eval x k) * (heisenbergOp a ξ m η g).eval x k = _
      rw [heisenbergOp_eval, heisenbergOp_eval, star_mul']
      have hphase : star (ePhase (⟪x, ξ⟫_ℝ + ∑ j : Fin q, (k j : ℝ) * η j)) *
          ePhase (⟪x, ξ⟫_ℝ + ∑ j : Fin q, (k j : ℝ) * η j) = 1 :=
        star_mul_torusPhase _
      calc star (ePhase (⟪x, ξ⟫_ℝ + ∑ j : Fin q, (k j : ℝ) * η j)) *
              star (f.eval (x - a) (k - m)) *
            (ePhase (⟪x, ξ⟫_ℝ + ∑ j : Fin q, (k j : ℝ) * η j) * g.eval (x - a) (k - m))
          = star (f.eval (x - a) (k - m)) *
              (star (ePhase (⟪x, ξ⟫_ℝ + ∑ j : Fin q, (k j : ℝ) * η j)) *
                ePhase (⟪x, ξ⟫_ℝ + ∑ j : Fin q, (k j : ℝ) * η j)) * g.eval (x - a) (k - m) := by
              ring
        _ = star (f.slice (k - m) (x - a)) * g.slice (k - m) (x - a) := by
              rw [hphase, mul_one]; rfl
    rw [hfun]
    exact MeasureTheory.integral_sub_right_eq_self
      (fun x ↦ star (f.slice (k - m) x) * g.slice (k - m) x) a
  simp_rw [hterm]
  exact (Equiv.subRight m).tsum_eq fun k ↦ ∫ x : RealSpace p, star (f.slice k x) * g.slice k x

/-- `l2Inner` is right-linear in complex scalars. -/
lemma l2Inner_smul_right {p q : ℕ} (c : ℂ) (f g : Space p q) :
    l2Inner f (c • g) = c * l2Inner f g := by
  unfold l2Inner
  rw [← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change star (f.slice k x) * (c * g.slice k x) = c * (star (f.slice k x) * g.slice k x)
  ring

/-- `l2Inner` is conjugate-linear in the left complex scalar. -/
lemma l2Inner_smul_left {p q : ℕ} (c : ℂ) (f g : Space p q) :
    l2Inner (c • f) g = star c * l2Inner f g := by
  unfold l2Inner
  rw [← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change star (c * f.slice k x) * g.slice k x = star c * (star (f.slice k x) * g.slice k x)
  rw [star_mul']; ring

/-- Adjoint of `rightWeyl D l` with respect to `l2Inner` is `rightWeyl D (-l)`. -/
lemma l2Inner_rightWeyl_left {p q : ℕ} (D : SymplecticFrame p q) (l : Fin (2 * p) ⊕ Fin q → ℤ)
    (f g : Space p q) :
    l2Inner (rightWeyl D l f) g = l2Inner f (rightWeyl D (-l) g) := by
  have hunit : ∀ u v : Space p q, l2Inner (rightWeyl D l u) (rightWeyl D l v) = l2Inner u v := by
    intro u v
    unfold rightWeyl
    rw [l2Inner_smul_left, l2Inner_smul_right, ← mul_assoc,
      show star (ePhase _) * ePhase _ = 1 from star_mul_torusPhase _, one_mul]
    exact l2Inner_heisenbergOp ..
  have h := hunit f (rightWeyl D (-l) g)
  have hinv : rightWeyl D l (rightWeyl D (-l) g) = g := by
    simpa [neg_neg] using rightWeyl_neg_comp D (-l) g
  rwa [hinv] at h

/-- Adjoint of `leftWeyl D l` with respect to `l2Inner` is `leftWeyl D (-l)`. -/
lemma l2Inner_leftWeyl_left {p q : ℕ} (D : SymplecticFrame p q) (l : Fin (2 * p) ⊕ Fin q → ℤ)
    (f g : Space p q) :
    l2Inner (leftWeyl D l f) g = l2Inner f (leftWeyl D (-l) g) := by
  have hunit : ∀ u v : Space p q, l2Inner (leftWeyl D l u) (leftWeyl D l v) = l2Inner u v := by
    intro u v
    unfold leftWeyl
    rw [l2Inner_smul_left, l2Inner_smul_right, ← mul_assoc,
      show star (ePhase _) * ePhase _ = 1 from star_mul_torusPhase _, one_mul]
    exact l2Inner_heisenbergOp ..
  have h := hunit f (leftWeyl D (-l) g)
  have hinv : leftWeyl D l (leftWeyl D (-l) g) = g := by
    simpa [neg_neg] using leftWeyl_neg_comp D (-l) g
  rwa [hinv] at h

/-- Explicit right inner product coefficient `⟨f, g⟩_{A^∞}(l)`. -/
noncomputable def rightInnerCoeff {p q : ℕ} (D : SymplecticFrame p q) (f g : Space p q)
    (l : Fin (2 * p) ⊕ Fin q → ℤ) : ℂ := l2Inner f (rightWeyl D (-l) g)

lemma rightInnerCoeff_def {p q : ℕ} (D : SymplecticFrame p q) (f g : Space p q)
    (l : Fin (2 * p) ⊕ Fin q → ℤ) : rightInnerCoeff D f g l = l2Inner f (rightWeyl D (-l) g) := rfl

/-- Left inner product coefficient `{}_{B^∞}⟨f, g⟩(l)` with covolume factor `|det T₁₁|⁻¹`. -/
noncomputable def leftInnerCoeff {p q : ℕ} (D : SymplecticFrame p q) (f g : Space p q)
    (l : Fin (2 * p) ⊕ Fin q → ℤ) : ℂ := (|D.T₁₁.det|⁻¹ : ℝ) • l2Inner g (leftWeyl D (-l) f)

lemma leftInnerCoeff_def {p q : ℕ} (D : SymplecticFrame p q) (f g : Space p q)
    (l : Fin (2 * p) ⊕ Fin q → ℤ) :
    leftInnerCoeff D f g l = (|D.T₁₁.det|⁻¹ : ℝ) • l2Inner g (leftWeyl D (-l) f) := rfl

/-- `rightInnerCoeff` at `l = 0` equals `l2Inner f g`. -/
@[simp] lemma rightInnerCoeff_zero {p q : ℕ} (D : SymplecticFrame p q) (f g : Space p q) :
    rightInnerCoeff D f g 0 = l2Inner f g := by
  simp [rightInnerCoeff]

/-- `leftInnerCoeff` at `l = 0` equals `|det T₁₁|⁻¹ * l2Inner g f`. -/
@[simp] lemma leftInnerCoeff_zero {p q : ℕ} (D : SymplecticFrame p q) (f g : Space p q) :
    leftInnerCoeff D f g 0 = (|D.T₁₁.det|⁻¹ : ℝ) • l2Inner g f := by
  simp [leftInnerCoeff]

/-- **Rieffel trace-scaling coefficient identity**: at `l = 0`,
`rightInnerCoeff D f f 0 = |det T₁₁| * leftInnerCoeff D f f 0`. -/
theorem rightInnerCoeff_zero_eq_det_mul_leftInnerCoeff_zero {p q : ℕ} (D : SymplecticFrame p q)
    (f : Space p q) :
    rightInnerCoeff D f f 0 = ((|D.T₁₁.det| : ℝ) : ℂ) * leftInnerCoeff D f f 0 := by
  rw [rightInnerCoeff_zero, leftInnerCoeff_zero, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, mul_inv_cancel₀ (abs_ne_zero.mpr D.det_ne_zero),
    Complex.ofReal_one, one_mul]

/-- Explicit Haar integral-series formula for `rightInnerCoeff` over
$M = \mathbb{R}^p \times \mathbb{Z}^q$. -/
theorem rightInnerCoeff_eq_tsum_integral {p q : ℕ} (D : SymplecticFrame p q) (f g : Space p q)
    (l : Fin (2 * p) ⊕ Fin q → ℤ) :
    rightInnerCoeff D f g l =
      ePhase (-dotProduct (D.embedT *ᵥ SymplecticFrame.castLat l)
          (PaperLib.Matrix.blockSymplecticJPos ℝ p q *ᵥ
            (D.embedT *ᵥ SymplecticFrame.castLat l)) / 2) *
        ∑' k : DiscSpace q, ∫ x : RealSpace p,
          ePhase (-(⟪x, projDualReal (D.embedT *ᵥ SymplecticFrame.castLat l)⟫_ℝ +
              ∑ j : Fin q, (k j : ℝ) * projDualDisc (D.embedT *ᵥ SymplecticFrame.castLat l) j)) *
            g.eval (x + projReal (D.embedT *ᵥ SymplecticFrame.castLat l)) (k +
              fun j ↦ l (Sum.inr j)) *
            star (f.eval x k) := by
  set v := D.embedT *ᵥ SymplecticFrame.castLat l
  set J' := PaperLib.Matrix.blockSymplecticJPos ℝ p q
  have hneg : D.embedT *ᵥ SymplecticFrame.castLat (-l) = -v := by
    rw [castLat_neg, Matrix.mulVec_neg]
  have hquad : dotProduct (-v) (J' *ᵥ (-v)) = dotProduct v (J' *ᵥ v) := by
    rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
  unfold rightInnerCoeff
  change l2Inner f (ePhase (-dotProduct (D.embedT *ᵥ SymplecticFrame.castLat (-l))
      (J' *ᵥ (D.embedT *ᵥ SymplecticFrame.castLat (-l))) / 2) •
    heisenbergOp (projReal (D.embedT *ᵥ SymplecticFrame.castLat (-l)))
      (projDualReal (D.embedT *ᵥ SymplecticFrame.castLat (-l)))
      (fun j ↦ (-l) (Sum.inr j))
      (projDualDisc (D.embedT *ᵥ SymplecticFrame.castLat (-l))) g) = _
  rw [hneg, hquad, l2Inner_smul_right]
  congr 1
  unfold l2Inner
  refine tsum_congr fun k ↦ ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change star (f.eval x k) * (heisenbergOp (projReal (-v)) (projDualReal (-v))
    (fun j ↦ (-l) (Sum.inr j)) (projDualDisc (-v)) g).eval x k = _
  rw [heisenbergOp_eval, projReal_neg, projDualReal_neg, projDualDisc_neg]
  have harg : ⟪x, -projDualReal v⟫_ℝ + ∑ j : Fin q, (k j : ℝ) * (-projDualDisc v) j =
      -(⟪x, projDualReal v⟫_ℝ + ∑ j : Fin q, (k j : ℝ) * projDualDisc v j) := by
    have hs : ∑ j : Fin q, (k j : ℝ) * (-projDualDisc v) j =
        -(∑ j : Fin q, (k j : ℝ) * projDualDisc v j) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.neg_apply, mul_neg]
    rw [inner_neg_right, hs]; ring
  have hsub1 : x - -projReal v = x + projReal v := sub_neg_eq_add _ _
  have hsub2 : k - (fun j ↦ (-l) (Sum.inr j)) = k + fun j ↦ l (Sum.inr j) := funext fun j ↦ by
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, sub_neg_eq_add]
  rw [harg, hsub1, hsub2]; ring

/-- Explicit Haar integral-series formula for `leftInnerCoeff` over
$M = \mathbb{R}^p \times \mathbb{Z}^q$ (with covolume factor $|\det T_{11}|^{-1}$). -/
theorem leftInnerCoeff_eq_tsum_integral {p q : ℕ} (D : SymplecticFrame p q) (f g : Space p q)
    (l : Fin (2 * p) ⊕ Fin q → ℤ) :
    leftInnerCoeff D f g l =
      (|D.T₁₁.det|⁻¹ : ℝ) •
        (ePhase (dotProduct (D.embedS *ᵥ SymplecticFrame.castLat l)
            (PaperLib.Matrix.blockSymplecticJPos ℝ p q *ᵥ
              (D.embedS *ᵥ SymplecticFrame.castLat l)) / 2) *
          ∑' k : DiscSpace q, ∫ x : RealSpace p,
            ePhase (⟪x, projDualReal (D.embedS *ᵥ SymplecticFrame.castLat l)⟫_ℝ +
                ∑ j : Fin q, (k j : ℝ) * projDualDisc (D.embedS *ᵥ SymplecticFrame.castLat l) j) *
              star (g.eval (x + projReal (D.embedS *ᵥ SymplecticFrame.castLat l))
                (k + fun j ↦ l (Sum.inr j))) *
              f.eval x k) := by
  set w := D.embedS *ᵥ SymplecticFrame.castLat l
  set J' := PaperLib.Matrix.blockSymplecticJPos ℝ p q
  have h1 : l2Inner g (leftWeyl D (-l) f) = l2Inner (leftWeyl D l g) f :=
    (l2Inner_leftWeyl_left D l g f).symm
  unfold leftInnerCoeff
  rw [h1]
  congr 1
  change l2Inner (ePhase (-dotProduct w (J' *ᵥ w) / 2) •
    heisenbergOp (-projReal w) (-projDualReal w) (fun j ↦ -l (Sum.inr j))
      (-projDualDisc w) g) f = _
  rw [l2Inner_smul_left, ← ePhase_neg, show -(-dotProduct w (J' *ᵥ w) / 2) =
    dotProduct w (J' *ᵥ w) / 2 by ring]
  congr 1
  unfold l2Inner
  refine tsum_congr fun k ↦ ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change star ((heisenbergOp (-projReal w) (-projDualReal w) (fun j ↦ -l (Sum.inr j))
    (-projDualDisc w) g).eval x k) * f.eval x k = _
  rw [heisenbergOp_eval, star_mul', ← ePhase_neg]
  have harg2 : -(⟪x, -projDualReal w⟫_ℝ + ∑ j : Fin q, (k j : ℝ) * (-projDualDisc w) j) =
      ⟪x, projDualReal w⟫_ℝ + ∑ j : Fin q, (k j : ℝ) * projDualDisc w j := by
    have hs : ∑ j : Fin q, (k j : ℝ) * (-projDualDisc w) j =
        -(∑ j : Fin q, (k j : ℝ) * projDualDisc w j) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.neg_apply, mul_neg]
    rw [inner_neg_right, hs]; ring
  have hsub1 : x - -projReal w = x + projReal w := sub_neg_eq_add _ _
  have hsub2 : k - (fun j ↦ -l (Sum.inr j)) = k + fun j ↦ l (Sum.inr j) := funext fun j ↦ by
    simp only [Pi.sub_apply, Pi.add_apply, sub_neg_eq_add]
  rw [harg2, hsub1, hsub2]

/-- Conjugate symmetry of `l2Inner`: `star (l2Inner f g) = l2Inner g f`. -/
lemma star_l2Inner {p q : ℕ} (f g : Space p q) :
    star (l2Inner f g) = l2Inner g f := by
  unfold l2Inner
  rw [Complex.star_def, ← Complex.conjCLE_apply, ContinuousLinearEquiv.map_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [Complex.conjCLE_apply, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [mul_comm]

/-- Adjoint symmetry of `rightInnerCoeff`:
`star (rightInnerCoeff D f g l) = rightInnerCoeff D g f (-l)`. -/
lemma star_rightInnerCoeff {p q : ℕ} (D : SymplecticFrame p q) (f g : Space p q)
    (l : Fin (2 * p) ⊕ Fin q → ℤ) :
    star (rightInnerCoeff D f g l) = rightInnerCoeff D g f (-l) := by
  unfold rightInnerCoeff
  rw [star_l2Inner, l2Inner_rightWeyl_left, neg_neg]

/-- Adjoint symmetry of `leftInnerCoeff`:
`star (leftInnerCoeff D f g l) = leftInnerCoeff D g f (-l)`. -/
lemma star_leftInnerCoeff {p q : ℕ} (D : SymplecticFrame p q) (f g : Space p q)
    (l : Fin (2 * p) ⊕ Fin q → ℤ) :
    star (leftInnerCoeff D f g l) = leftInnerCoeff D g f (-l) := by
  unfold leftInnerCoeff
  rw [star_smul, star_trivial, star_l2Inner, l2Inner_leftWeyl_left, neg_neg]

/-- Right equivariance of `rightInnerCoeff` under `rightWeyl D m`:
`rightInnerCoeff D f (rightWeyl D m g) l = e((m · γ (-l))/2) * rightInnerCoeff D f g (l - m)`. -/
lemma rightInnerCoeff_rightWeyl {p q : ℕ} (D : SymplecticFrame p q) (f g : Space p q)
    (m l : Fin (2 * p) ⊕ Fin q → ℤ) :
    rightInnerCoeff D f (rightWeyl D m g) l =
      ePhase (dotProduct (SymplecticFrame.castLat m) (D.γ *ᵥ SymplecticFrame.castLat (-l)) / 2) *
        rightInnerCoeff D f g (l - m) := by
  unfold rightInnerCoeff
  rw [rightWeyl_comp, show m + -l = -(l - m) by ext i; simp; ring, l2Inner_smul_right]

/-- Left equivariance of `leftInnerCoeff` under `leftWeyl D m`:
`leftInnerCoeff D (leftWeyl D m f) g l = e((m · γ' (l - m))/2) * leftInnerCoeff D f g (l - m)`. -/
lemma leftInnerCoeff_leftWeyl {p q : ℕ} (D : SymplecticFrame p q) (f g : Space p q)
    (m l : Fin (2 * p) ⊕ Fin q → ℤ) :
    leftInnerCoeff D (leftWeyl D m f) g l =
      ePhase (dotProduct (SymplecticFrame.castLat m) (D.γDual *ᵥ SymplecticFrame.castLat
        (l - m)) / 2) *
        leftInnerCoeff D f g (l - m) := by
  unfold leftInnerCoeff
  rw [leftWeyl_comp, show -l + m = -(l - m) by ext i; simp; ring, l2Inner_smul_right,
    Complex.real_smul, Complex.real_smul, ← mul_assoc, mul_comm ((|D.T₁₁.det|⁻¹ : ℝ) : ℂ),
    mul_assoc]
  have h1 : dotProduct (SymplecticFrame.castLat (-l)) (D.γDual *ᵥ SymplecticFrame.castLat m) =
      -dotProduct (SymplecticFrame.castLat l) (D.γDual *ᵥ SymplecticFrame.castLat m) := by
    rw [castLat_neg, neg_dotProduct]
  have h2 : dotProduct (SymplecticFrame.castLat l) (D.γDual *ᵥ SymplecticFrame.castLat m) =
      -dotProduct (SymplecticFrame.castLat m) (D.γDual *ᵥ SymplecticFrame.castLat l) :=
    dotProduct_mulVec_comm_of_isAlternating D.isAlt_γDual _ _
  have h3 : dotProduct (SymplecticFrame.castLat m) (D.γDual *ᵥ SymplecticFrame.castLat (l - m)) =
      dotProduct (SymplecticFrame.castLat m) (D.γDual *ᵥ SymplecticFrame.castLat l) -
        dotProduct (SymplecticFrame.castLat m) (D.γDual *ᵥ SymplecticFrame.castLat m) := by
    have hc : SymplecticFrame.castLat (l - m) =
      SymplecticFrame.castLat l - SymplecticFrame.castLat m :=
      funext fun i ↦ by simp [SymplecticFrame.castLat]
    rw [hc, Matrix.mulVec_sub, dotProduct_sub]
  rw [dotProduct_mulVec_self_of_isAlternating D.isAlt_γDual, sub_zero] at h3
  have harg : dotProduct (SymplecticFrame.castLat (-l)) (D.γDual *ᵥ SymplecticFrame.castLat m) / 2 =
      dotProduct (SymplecticFrame.castLat m) (D.γDual *ᵥ SymplecticFrame.castLat (l - m)) / 2 := by
    rw [h1, h2, h3]; ring
  rw [harg]

end SchwartzHeisenberg

end RieffelHeisenberg

end CStarAlgebra
