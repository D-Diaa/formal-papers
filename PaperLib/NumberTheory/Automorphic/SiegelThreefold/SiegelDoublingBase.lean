/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.SymplecticGroup

import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Siegel Upper Half-Space, Diagonal Embedding, and Symplectic Doubling Automorphy Cocycle

Develops the complex-analytic and symplectic-group foundation underlying the Böcherer--Garrett
genus-$4$ doubling embedding $\mathrm{Sp}_4 \times \mathrm{Sp}_4 \hookrightarrow \mathrm{Sp}_8$
and $\iota_{\mathrm{diag}} : \mathbb{H}_2 \times \mathbb{H}_2 \hookrightarrow \mathbb{H}_4$:

1. **Siegel Upper Half-Space $\mathbb{H}_g$ and Diagonal Embedding**:
   defines `dblIm`, `dblRe`, `IsSiegelUpperHalf`, and `SiegelUpperHalfSpace g` (symmetric complex
   $g \times g$ matrices with strictly positive-definite imaginary part), constructs the
   block-diagonal embeddings `blockDiagSum`, `blockDiag4`, and `diagEmbed4`,
   proving preservation of symmetry, positive-definiteness of imaginary part, and injectivity.
2. **Symplectic Doubling Homomorphism $\mathrm{Sp}_4 \times \mathrm{Sp}_4 \hookrightarrow
   \mathrm{Sp}_8$**:
   constructs `doublingMatEmbedSum`, `doublingMatEmbed4`, and the injective group homomorphism
   `doublingSp4Embed : Sp_4(R) × Sp_4(R) →* Sp_8(R)` over any commutative ring $R$.
3. **Automorphy Factor, Fractional Linear Action, and Determinant Cocycle**:
   defines `siegelAutomorphyFactor g Z = C Z + D`, `siegelDetCocycle g Z = det(C Z + D)`, and
   `dblSiegel g Z = (A Z + B)(C Z + D)⁻¹`, proves unconditional invertibility
   `IsUnit (det(C Z + D))` for all $g \in \mathrm{Sp}_{2n}(\mathbb{R})$ and $Z \in \mathbb{H}_n$,
   proves preservation of $\mathbb{H}_n$ under `dblSiegel`, establishes exact compatibility with
   `doublingSp4Embed` and `diagEmbed4`, and proves exact determinant cocycle factorization
   $\det(C_1 Z_1 + D_1) \det(C_2 Z_2 + D_2) =
   \det(\mathrm{blockDiag}(C_1, C_2)\,\mathrm{blockDiag}(Z_1, Z_2) + \mathrm{blockDiag}(D_1, D_2))$
   as well as the multiplicative cocycle law $j(g_1 g_2, Z) = j(g_1, g_2 \cdot Z)\, j(g_2, Z)$.

## Main definitions

* `dblIm`, `dblRe`, `IsSiegelUpperHalf`, `SiegelUpperHalfSpace`: genus-$g$ Siegel upper half-space.
* `fin2SumFin2Equiv`, `blockDiagSum`, `blockDiag4`, `diagEmbed4`: diagonal embedding
  $\mathbb{H}_2 \times \mathbb{H}_2 \hookrightarrow \mathbb{H}_4$.
* `doublingMatEmbedSum`, `doublingIdxEquiv4`, `doublingMatEmbed4`, `doublingSp4Embed`:
  block-diagonal symplectic embedding $\mathrm{Sp}_4 \times \mathrm{Sp}_4 \hookrightarrow
  \mathrm{Sp}_8$.
* `siegelAutomorphyFactor`, `siegelDetCocycle`, `dblSiegel`, `scalarImagPt2`,
  `lowerUnipotentSp4`: automorphy factor, determinant cocycle, fractional linear action, and
  standard points/matrices.

## Main results

* `isSiegelUpperHalf_blockDiagSum`, `isSiegelUpperHalf_blockDiag4`, `diagEmbed4_injective`:
  well-definedness and injectivity of $\iota_{\mathrm{diag}} : \mathbb{H}_2 \times \mathbb{H}_2
  \hookrightarrow \mathbb{H}_4$.
* `doublingMatEmbedSum_mem_symplecticGroup`, `doublingSp4Embed_injective`: injective symplectic
  doubling homomorphism.
* `siegelDetCocycle_doublingMatEmbedSum`, `siegelDetCocycle_doublingSp4Embed`,
  `isUnit_det_siegelAutomorphyFactor`, `isSiegelUpperHalf_siegelAct`,
  `siegelAct_doublingMatEmbedSum`, `siegelAct_doublingSp4Embed`, `siegelAutomorphyFactor_mul`:
  unconditional automorphy invertibility, $\mathbb{H}_n$-preservation, doubling compatibility,
  and cocycle laws.

## References

* S. Böcherer, *Über die Funktionalgleichung automorpher $L$-Funktionen zur Siegelschen
  Modulgruppe*, J. Reine Angew. Math. **362** (1985), 146--168.
* P. B. Garrett, *Pullbacks of Eisenstein series; applications*, in *Automorphic Forms of Several
  Variables*, Birkhäuser, Boston, 1984, 114--137.
* E. Freitag, *Siegelsche Modulfunktionen*, Grundlehren Math. Wiss. **254**, Springer, Berlin,
  1983.
-/

public section

noncomputable section

open Matrix
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelDoublingBase

/-! ### 1. Siegel Upper Half-Space and Diagonal Embedding -/

section SiegelUpperHalf

/-- Entrywise imaginary part of a complex square matrix. -/
@[expose]
def dblIm {ι : Type*} (Z : Matrix ι ι ℂ) : Matrix ι ι ℝ :=
  Z.map Complex.im

/-- Entrywise real part of a complex square matrix. -/
@[expose]
def dblRe {ι : Type*} (Z : Matrix ι ι ℂ) : Matrix ι ι ℝ :=
  Z.map Complex.re

/-- Predicate characterizing points of the Siegel upper half-space $\mathbb{H}_\iota$:
symmetric complex matrices $Z^{\mathsf{T}} = Z$ whose imaginary part $\mathrm{Im}(Z)$ is strictly
positive-definite over $\mathbb{R}$. -/
@[expose]
def IsSiegelUpperHalf {ι : Type*} (Z : Matrix ι ι ℂ) : Prop :=
  Zᵀ = Z ∧ (dblIm Z).PosDef

/-- The genus-$g$ Siegel upper half-space $\mathbb{H}_g = \{Z \in M_g(\mathbb{C}) \mid
Z^{\mathsf{T}} = Z,\; \mathrm{Im}(Z) > 0\}$. -/
abbrev SiegelUpperHalfSpace (g : ℕ) : Type :=
  { Z : Matrix (Fin g) (Fin g) ℂ // IsSiegelUpperHalf Z }

/-- Explicit bijection `Fin 2 ⊕ Fin 2 ≃ Fin 4` identifying block coordinates with `Fin 4`. -/
@[expose]
def fin2SumFin2Equiv : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun
    | Sum.inl i => ⟨i.1, by omega⟩
    | Sum.inr j => ⟨j.1 + 2, by omega⟩
  invFun k :=
    if h : k.1 < 2 then Sum.inl ⟨k.1, h⟩ else Sum.inr ⟨k.1 - 2, by omega⟩
  left_inv x := by
    rcases x with ⟨i, hi⟩ | ⟨j, hj⟩
    · simp [hi]
    · have hnot : ¬ (j + 2 < 2) := by omega
      simp [hnot]
  right_inv k := by
    rcases k with ⟨n, hn⟩
    by_cases h : n < 2
    · simp [h]
    · simp only [h, ↓reduceDIte, Fin.mk.injEq]
      omega

/-- Block-diagonal sum `diag(A, B)` of square matrices on `ι₁ ⊕ ι₂`. -/
@[expose]
def blockDiagSum {ι₁ ι₂ R : Type*} [Zero R]
    (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₂ R) :
    Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R :=
  Matrix.fromBlocks A 0 0 B

/-- Concrete $4 \times 4$ block-diagonal matrix `blockDiag(A, B)` on `Fin 4`. -/
@[expose]
def blockDiag4 {R : Type*} [Zero R] (A B : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 4) (Fin 4) R :=
  (blockDiagSum A B).submatrix fin2SumFin2Equiv.symm fin2SumFin2Equiv.symm

/-- Imaginary part of `blockDiagSum Z₁ Z₂` is `blockDiagSum (dblIm Z₁) (dblIm Z₂)`. -/
@[simp]
theorem matIm_blockDiagSum {ι₁ ι₂ : Type*}
    (Z₁ : Matrix ι₁ ι₁ ℂ) (Z₂ : Matrix ι₂ ι₂ ℂ) :
    dblIm (blockDiagSum Z₁ Z₂) = blockDiagSum (dblIm Z₁) (dblIm Z₂) := by
  ext x y
  rcases x with i | i <;> rcases y with j | j <;> simp [dblIm, blockDiagSum]

/-- Block-diagonal sum of real positive-definite matrices is positive-definite. -/
theorem posDef_blockDiagSum {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₂ ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (blockDiagSum A B).PosDef := by
  let _ : Fintype ι₁ := Fintype.ofFinite ι₁
  let _ : Fintype ι₂ := Fintype.ofFinite ι₂
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.IsHermitian, blockDiagSum, Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_zero, Matrix.conjTranspose_zero, hA.1, hB.1]
  · set x₁ : ι₁ → ℝ := fun i ↦ x (Sum.inl i)
    set x₂ : ι₂ → ℝ := fun j ↦ x (Sum.inr j)
    have hquad : star x ⬝ᵥ (blockDiagSum A B *ᵥ x) =
        star x₁ ⬝ᵥ (A *ᵥ x₁) + star x₂ ⬝ᵥ (B *ᵥ x₂) := by
      simp only [dotProduct, mulVec, Fintype.sum_sum_type, Pi.star_apply, star_trivial,
        blockDiagSum, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero, zero_add, x₁, x₂]
    rw [hquad]
    have hnn1 : 0 ≤ star x₁ ⬝ᵥ (A *ᵥ x₁) := hA.posSemidef.dotProduct_mulVec_nonneg x₁
    have hnn2 : 0 ≤ star x₂ ⬝ᵥ (B *ᵥ x₂) := hB.posSemidef.dotProduct_mulVec_nonneg x₂
    by_cases hx1 : x₁ = 0
    · have hx2 : x₂ ≠ 0 := by
        intro h2
        apply hx
        funext t
        rcases t with i | j
        · exact congrFun hx1 i
        · exact congrFun h2 j
      linarith [hB.dotProduct_mulVec_pos hx2]
    · linarith [hA.dotProduct_mulVec_pos hx1]

/-- `blockDiagSum` preserves the Siegel upper half-space predicate (symmetry and positive-definite
imaginary part). -/
theorem isSiegelUpperHalf_blockDiagSum {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {Z₁ : Matrix ι₁ ι₁ ℂ} {Z₂ : Matrix ι₂ ι₂ ℂ}
    (hZ₁ : IsSiegelUpperHalf Z₁) (hZ₂ : IsSiegelUpperHalf Z₂) :
    IsSiegelUpperHalf (blockDiagSum Z₁ Z₂) := by
  refine ⟨?_, ?_⟩
  · rw [blockDiagSum, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_zero,
      hZ₁.1, hZ₂.1]
  · rw [matIm_blockDiagSum]
    exact posDef_blockDiagSum hZ₁.2 hZ₂.2

/-- `blockDiag4` preserves `IsSiegelUpperHalf` on `Fin 4`. -/
theorem isSiegelUpperHalf_blockDiag4 {Z₁ Z₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (hZ₁ : IsSiegelUpperHalf Z₁) (hZ₂ : IsSiegelUpperHalf Z₂) :
    IsSiegelUpperHalf (blockDiag4 Z₁ Z₂) := by
  have hsum := isSiegelUpperHalf_blockDiagSum hZ₁ hZ₂
  refine ⟨?_, ?_⟩
  · dsimp only [blockDiag4]
    rw [Matrix.transpose_submatrix, hsum.1]
  · have him : dblIm (blockDiag4 Z₁ Z₂) =
        (dblIm (blockDiagSum Z₁ Z₂)).submatrix
          fin2SumFin2Equiv.symm fin2SumFin2Equiv.symm := rfl
    rw [him]
    exact hsum.2.submatrix fin2SumFin2Equiv.symm.injective

/-- Canonical diagonal embedding `ι_diag : ℍ_2 × ℍ_2 → ℍ_4`,
`(Z₁, Z₂) ↦ blockDiag(Z₁, Z₂)`. -/
@[expose]
def diagEmbed4 (p : SiegelUpperHalfSpace 2 × SiegelUpperHalfSpace 2) : SiegelUpperHalfSpace 4 :=
  ⟨blockDiag4 p.1.1 p.2.1, isSiegelUpperHalf_blockDiag4 p.1.2 p.2.2⟩

/-- Underlying matrix of `diagEmbed4 (Z₁, Z₂)` is `blockDiag4 Z₁.1 Z₂.1`. -/
@[simp]
theorem diagEmbed4_val (p : SiegelUpperHalfSpace 2 × SiegelUpperHalfSpace 2) :
    (diagEmbed4 p).1 = blockDiag4 p.1.1 p.2.1 := rfl

/-- `diagEmbed4 : ℍ_2 × ℍ_2 → ℍ_4` is injective. -/
theorem diagEmbed4_injective : Function.Injective diagEmbed4 := by
  intro ⟨⟨Z₁, _⟩, ⟨Z₂, _⟩⟩ ⟨⟨W₁, _⟩, ⟨W₂, _⟩⟩ h
  have hmat : blockDiag4 Z₁ Z₂ = blockDiag4 W₁ W₂ := congrArg Subtype.val h
  have hsum : blockDiagSum Z₁ Z₂ = blockDiagSum W₁ W₂ := by
    ext x y
    have hxy := congrFun (congrFun hmat (fin2SumFin2Equiv x)) (fin2SumFin2Equiv y)
    simpa [blockDiag4] using hxy
  have hZ1 : Z₁ = W₁ := by
    ext i j
    simpa [blockDiagSum] using congrFun (congrFun hsum (Sum.inl i)) (Sum.inl j)
  have hZ2 : Z₂ = W₂ := by
    ext i j
    simpa [blockDiagSum] using congrFun (congrFun hsum (Sum.inr i)) (Sum.inr j)
  exact Prod.ext (Subtype.ext hZ1) (Subtype.ext hZ2)

/-- Standard upper-half-space point `t i • I₂ ∈ ℍ_2` for any positive real `t > 0`. -/
@[expose]
def scalarImagPt2 {t : ℝ} (ht : 0 < t) : SiegelUpperHalfSpace 2 :=
  ⟨((t : ℂ) * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ), by
    refine ⟨by simp [Matrix.transpose_smul], ?_⟩
    have him : dblIm (((t : ℂ) * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        t • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      by_cases hij : i = j <;> simp [dblIm, hij]
    rw [him]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
        Matrix.conjTranspose_one])
      fun x hx ↦ ?_
    have hq : star x ⬝ᵥ ((t • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x) =
        t * (x 0 ^ 2 + x 1 ^ 2) := by
      simp [dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [hq]
    have hsq_pos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      by_contra hle
      have hx0 : x 0 ^ 2 = 0 := by linarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have hx1 : x 1 ^ 2 = 0 := by linarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      apply hx
      funext i
      fin_cases i
      · exact sq_eq_zero_iff.mp hx0
      · exact sq_eq_zero_iff.mp hx1
    exact mul_pos ht hsq_pos⟩

end SiegelUpperHalf

/-! ### 2. Symplectic Doubling Embedding, Fractional Linear Action, and Determinant Cocycle -/

section SymplecticDoublingAction

/-- Block-diagonal symplectic doubling matrix embedding
`(M₁, M₂) ↦ [[diag(A₁, A₂), diag(B₁, B₂)], [diag(C₁, C₂), diag(D₁, D₂)]]`
on `(ι₁ ⊕ ι₂) ⊕ (ι₁ ⊕ ι₂)`. -/
@[expose]
def doublingMatEmbedSum {ι₁ ι₂ R : Type*} [Zero R]
    (M₁ : Matrix (ι₁ ⊕ ι₁) (ι₁ ⊕ ι₁) R)
    (M₂ : Matrix (ι₂ ⊕ ι₂) (ι₂ ⊕ ι₂) R) :
    Matrix ((ι₁ ⊕ ι₂) ⊕ (ι₁ ⊕ ι₂)) ((ι₁ ⊕ ι₂) ⊕ (ι₁ ⊕ ι₂)) R :=
  Matrix.fromBlocks
    (blockDiagSum M₁.toBlocks₁₁ M₂.toBlocks₁₁)
    (blockDiagSum M₁.toBlocks₁₂ M₂.toBlocks₁₂)
    (blockDiagSum M₁.toBlocks₂₁ M₂.toBlocks₂₁)
    (blockDiagSum M₁.toBlocks₂₂ M₂.toBlocks₂₂)

/-- `doublingMatEmbedSum` sends `(1, 1)` to `1`. -/
@[simp]
theorem doublingMatEmbedSum_one {ι₁ ι₂ R : Type*}
    [DecidableEq ι₁] [DecidableEq ι₂] [Zero R] [One R] :
    doublingMatEmbedSum (1 : Matrix (ι₁ ⊕ ι₁) (ι₁ ⊕ ι₁) R)
      (1 : Matrix (ι₂ ⊕ ι₂) (ι₂ ⊕ ι₂) R) = 1 := by
  ext x y
  rcases x with (i | i) | (i | i) <;> rcases y with (j | j) | (j | j) <;>
    simp [doublingMatEmbedSum, blockDiagSum, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.one_apply]

/-- `doublingMatEmbedSum` preserves matrix multiplication. -/
theorem doublingMatEmbedSum_mul {ι₁ ι₂ R : Type*} [Fintype ι₁] [Fintype ι₂] [Semiring R]
    (M₁ N₁ : Matrix (ι₁ ⊕ ι₁) (ι₁ ⊕ ι₁) R)
    (M₂ N₂ : Matrix (ι₂ ⊕ ι₂) (ι₂ ⊕ ι₂) R) :
    doublingMatEmbedSum (M₁ * N₁) (M₂ * N₂) =
      doublingMatEmbedSum M₁ M₂ * doublingMatEmbedSum N₁ N₂ := by
  have h1 : M₁ * N₁ = Matrix.fromBlocks
      (M₁.toBlocks₁₁ * N₁.toBlocks₁₁ + M₁.toBlocks₁₂ * N₁.toBlocks₂₁)
      (M₁.toBlocks₁₁ * N₁.toBlocks₁₂ + M₁.toBlocks₁₂ * N₁.toBlocks₂₂)
      (M₁.toBlocks₂₁ * N₁.toBlocks₁₁ + M₁.toBlocks₂₂ * N₁.toBlocks₂₁)
      (M₁.toBlocks₂₁ * N₁.toBlocks₁₂ + M₁.toBlocks₂₂ * N₁.toBlocks₂₂) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks M₁, ← Matrix.fromBlocks_toBlocks N₁]
    rw [Matrix.fromBlocks_multiply]
  have h2 : M₂ * N₂ = Matrix.fromBlocks
      (M₂.toBlocks₁₁ * N₂.toBlocks₁₁ + M₂.toBlocks₁₂ * N₂.toBlocks₂₁)
      (M₂.toBlocks₁₁ * N₂.toBlocks₁₂ + M₂.toBlocks₁₂ * N₂.toBlocks₂₂)
      (M₂.toBlocks₂₁ * N₂.toBlocks₁₁ + M₂.toBlocks₂₂ * N₂.toBlocks₂₁)
      (M₂.toBlocks₂₁ * N₂.toBlocks₁₂ + M₂.toBlocks₂₂ * N₂.toBlocks₂₂) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks M₂, ← Matrix.fromBlocks_toBlocks N₂]
    rw [Matrix.fromBlocks_multiply]
  dsimp only [doublingMatEmbedSum]
  rw [Matrix.fromBlocks_multiply, h1, h2]
  simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂, blockDiagSum,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add]

/-- `doublingMatEmbedSum` commutes with transpose. -/
@[simp]
theorem doublingMatEmbedSum_transpose {ι₁ ι₂ R : Type*} [Zero R]
    (M₁ : Matrix (ι₁ ⊕ ι₁) (ι₁ ⊕ ι₁) R)
    (M₂ : Matrix (ι₂ ⊕ ι₂) (ι₂ ⊕ ι₂) R) :
    (doublingMatEmbedSum M₁ M₂)ᵀ = doublingMatEmbedSum M₁ᵀ M₂ᵀ := by
  ext x y
  rcases x with (i | i) | (i | i) <;> rcases y with (j | j) | (j | j) <;>
    simp [doublingMatEmbedSum, blockDiagSum, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]

/-- `doublingMatEmbedSum` maps `(J₁, J₂)` to the genus-$(g_1 + g_2)$ symplectic form `J`. -/
@[simp]
theorem doublingMatEmbedSum_J {ι₁ ι₂ R : Type*}
    [DecidableEq ι₁] [DecidableEq ι₂] [CommRing R] :
    doublingMatEmbedSum (Matrix.J ι₁ R) (Matrix.J ι₂ R) = Matrix.J (ι₁ ⊕ ι₂) R := by
  ext x y
  rcases x with (i | i) | (i | i) <;> rcases y with (j | j) | (j | j) <;>
    simp [doublingMatEmbedSum, blockDiagSum, Matrix.J, Matrix.one_apply]

/-- `doublingMatEmbedSum` sends `symplecticGroup ι₁ R × symplecticGroup ι₂ R` into
`symplecticGroup (ι₁ ⊕ ι₂) R`. -/
theorem doublingMatEmbedSum_mem_symplecticGroup {ι₁ ι₂ R : Type*} [DecidableEq ι₁]
    [DecidableEq ι₂] [Fintype ι₁] [Fintype ι₂] [CommRing R]
    {M₁ : Matrix (ι₁ ⊕ ι₁) (ι₁ ⊕ ι₁) R}
    {M₂ : Matrix (ι₂ ⊕ ι₂) (ι₂ ⊕ ι₂) R}
    (h₁ : M₁ ∈ symplecticGroup ι₁ R) (h₂ : M₂ ∈ symplecticGroup ι₂ R) :
    doublingMatEmbedSum M₁ M₂ ∈ symplecticGroup (ι₁ ⊕ ι₂) R := by
  rw [SymplecticGroup.mem_iff] at h₁ h₂ ⊢
  rw [← doublingMatEmbedSum_J, doublingMatEmbedSum_transpose, ← doublingMatEmbedSum_mul,
    ← doublingMatEmbedSum_mul, h₁, h₂]

/-- Equivalence `(Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2) ≃ Fin 4 ⊕ Fin 4` transporting block
doubling matrices into `Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) R`. -/
@[expose]
def doublingIdxEquiv4 : (Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2) ≃ Fin 4 ⊕ Fin 4 :=
  Equiv.sumCongr fin2SumFin2Equiv fin2SumFin2Equiv

/-- Concrete $8 \times 8$ symplectic doubling matrix embedding on `Fin 4 ⊕ Fin 4`. -/
@[expose]
def doublingMatEmbed4 {R : Type*} [Zero R]
    (M₁ M₂ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) :
    Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) R :=
  (doublingMatEmbedSum M₁ M₂).submatrix doublingIdxEquiv4.symm doublingIdxEquiv4.symm

/-- Canonical injective group homomorphism
`Sp_4(R) × Sp_4(R) →* Sp_8(R)` realizing the Böcherer--Garrett block-diagonal embedding. -/
@[expose]
def doublingSp4Embed {R : Type*} [CommRing R] :
    symplecticGroup (Fin 2) R × symplecticGroup (Fin 2) R →* symplecticGroup (Fin 4) R where
  toFun p :=
    ⟨doublingMatEmbed4 p.1.1 p.2.1, by
      have hmem := doublingMatEmbedSum_mem_symplecticGroup p.1.2 p.2.2
      rw [SymplecticGroup.mem_iff] at hmem ⊢
      have hJ : (Matrix.J (Fin 2 ⊕ Fin 2) R).submatrix
          doublingIdxEquiv4.symm doublingIdxEquiv4.symm = Matrix.J (Fin 4) R := by
        ext x y
        rcases x with i | i <;> rcases y with j | j <;>
          simp [Matrix.J, doublingIdxEquiv4, Matrix.one_apply]
      dsimp only [doublingMatEmbed4]
      rw [← hJ, Matrix.transpose_submatrix,
        Matrix.submatrix_mul_equiv _ _ _ doublingIdxEquiv4.symm,
        Matrix.submatrix_mul_equiv _ _ _ doublingIdxEquiv4.symm, hmem]⟩
  map_one' := Subtype.ext <| by
    change doublingMatEmbed4 1 1 = 1
    dsimp only [doublingMatEmbed4]
    rw [doublingMatEmbedSum_one]
    ext x y
    simp [Matrix.one_apply]
  map_mul' p q := Subtype.ext <| by
    change doublingMatEmbed4 (p.1.1 * q.1.1) (p.2.1 * q.2.1) =
      doublingMatEmbed4 p.1.1 p.2.1 * doublingMatEmbed4 q.1.1 q.2.1
    dsimp only [doublingMatEmbed4]
    rw [doublingMatEmbedSum_mul, Matrix.submatrix_mul_equiv _ _ _ doublingIdxEquiv4.symm]

/-- `doublingSp4Embed : Sp_4(R) × Sp_4(R) →* Sp_8(R)` is injective. -/
theorem doublingSp4Embed_injective {R : Type*} [CommRing R] :
    Function.Injective (doublingSp4Embed (R := R)) := by
  intro ⟨⟨M₁, _⟩, ⟨M₂, _⟩⟩ ⟨⟨N₁, _⟩, ⟨N₂, _⟩⟩ h
  have hmat : doublingMatEmbed4 M₁ M₂ = doublingMatEmbed4 N₁ N₂ := congrArg Subtype.val h
  have hsum : doublingMatEmbedSum M₁ M₂ = doublingMatEmbedSum N₁ N₂ := by
    ext x y
    have hxy := congrFun (congrFun hmat (doublingIdxEquiv4 x)) (doublingIdxEquiv4 y)
    simpa [doublingMatEmbed4] using hxy
  have h1 : M₁ = N₁ := by
    ext x y
    have hxy := congrFun (congrFun hsum (Sum.map Sum.inl Sum.inl x)) (Sum.map Sum.inl Sum.inl y)
    rcases x with i | i <;> rcases y with j | j <;>
      simpa [doublingMatEmbedSum, blockDiagSum, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
        Matrix.toBlocks₂₁, Matrix.toBlocks₂₂] using hxy
  have h2 : M₂ = N₂ := by
    ext x y
    have hxy := congrFun (congrFun hsum (Sum.map Sum.inr Sum.inr x)) (Sum.map Sum.inr Sum.inr y)
    rcases x with i | i <;> rcases y with j | j <;>
      simpa [doublingMatEmbedSum, blockDiagSum, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
        Matrix.toBlocks₂₁, Matrix.toBlocks₂₂] using hxy
  exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

/-- Lower-unipotent symplectic matrix `[[I₂, 0], [I₂, I₂]] ∈ Sp_4(ℝ)`. -/
@[expose]
def lowerUnipotentSp4 : symplecticGroup (Fin 2) ℝ :=
  ⟨Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 1, by
    rw [SymplecticGroup.mem_iff, Matrix.J, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp⟩

/-- Siegel automorphy factor `j(g, Z) = C Z + D` for `g = [[A, B], [C, D]]`. -/
@[expose]
def siegelAutomorphyFactor {ι R : Type*} [Fintype ι] [Semiring R]
    (g : Matrix (ι ⊕ ι) (ι ⊕ ι) R) (Z : Matrix ι ι R) : Matrix ι ι R :=
  g.toBlocks₂₁ * Z + g.toBlocks₂₂

/-- Siegel determinant cocycle `det(C Z + D)`. -/
@[expose]
def siegelDetCocycle {ι R : Type*} [DecidableEq ι] [Fintype ι] [CommRing R]
    (g : Matrix (ι ⊕ ι) (ι ⊕ ι) R) (Z : Matrix ι ι R) : R :=
  (siegelAutomorphyFactor g Z).det

/-- Exact block-diagonal compatibility of the automorphy factor under `doublingMatEmbedSum`. -/
@[simp]
theorem siegelAutomorphyFactor_doublingMatEmbedSum {ι₁ ι₂ R : Type*}
    [Fintype ι₁] [Fintype ι₂] [Semiring R]
    (g₁ : Matrix (ι₁ ⊕ ι₁) (ι₁ ⊕ ι₁) R)
    (g₂ : Matrix (ι₂ ⊕ ι₂) (ι₂ ⊕ ι₂) R)
    (Z₁ : Matrix ι₁ ι₁ R) (Z₂ : Matrix ι₂ ι₂ R) :
    siegelAutomorphyFactor (doublingMatEmbedSum g₁ g₂) (blockDiagSum Z₁ Z₂) =
      blockDiagSum (siegelAutomorphyFactor g₁ Z₁) (siegelAutomorphyFactor g₂ Z₂) := by
  dsimp only [siegelAutomorphyFactor, doublingMatEmbedSum, blockDiagSum]
  simp only [Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add]

/-- **Exact Determinant Cocycle Factorization (Block-Sum Form)**:
`det(blockDiag(C₁, C₂) * blockDiag(Z₁, Z₂) + blockDiag(D₁, D₂)) =
det(C₁ Z₁ + D₁) * det(C₂ Z₂ + D₂)`. -/
@[simp]
theorem siegelDetCocycle_doublingMatEmbedSum {ι₁ ι₂ R : Type*}
    [DecidableEq ι₁] [DecidableEq ι₂] [Fintype ι₁] [Fintype ι₂] [CommRing R]
    (g₁ : Matrix (ι₁ ⊕ ι₁) (ι₁ ⊕ ι₁) R)
    (g₂ : Matrix (ι₂ ⊕ ι₂) (ι₂ ⊕ ι₂) R)
    (Z₁ : Matrix ι₁ ι₁ R) (Z₂ : Matrix ι₂ ι₂ R) :
    siegelDetCocycle (doublingMatEmbedSum g₁ g₂) (blockDiagSum Z₁ Z₂) =
      siegelDetCocycle g₁ Z₁ * siegelDetCocycle g₂ Z₂ := by
  dsimp only [siegelDetCocycle]
  rw [siegelAutomorphyFactor_doublingMatEmbedSum, blockDiagSum, Matrix.det_fromBlocks_zero₂₁]

/-- **Exact Determinant Cocycle Factorization on `Sp_4 × Sp_4 ↪ Sp_8`**:
`det(C₁ Z₁ + D₁) * det(C₂ Z₂ + D₂) =
det(blockDiag(C₁, C₂) * blockDiag(Z₁, Z₂) + blockDiag(D₁, D₂))` on `Fin 4`. -/
theorem siegelDetCocycle_doublingSp4Embed {R : Type*} [CommRing R]
    (g₁ g₂ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R)
    (Z₁ Z₂ : Matrix (Fin 2) (Fin 2) R) :
    siegelDetCocycle g₁ Z₁ * siegelDetCocycle g₂ Z₂ =
      siegelDetCocycle (doublingMatEmbed4 g₁ g₂) (blockDiag4 Z₁ Z₂) := by
  have hfac : siegelAutomorphyFactor (doublingMatEmbed4 g₁ g₂) (blockDiag4 Z₁ Z₂) =
      (siegelAutomorphyFactor (doublingMatEmbedSum g₁ g₂) (blockDiagSum Z₁ Z₂)).submatrix
        fin2SumFin2Equiv.symm fin2SumFin2Equiv.symm := by
    have hC : (doublingMatEmbed4 g₁ g₂).toBlocks₂₁ =
        (doublingMatEmbedSum g₁ g₂).toBlocks₂₁.submatrix
          fin2SumFin2Equiv.symm fin2SumFin2Equiv.symm := rfl
    have hD : (doublingMatEmbed4 g₁ g₂).toBlocks₂₂ =
        (doublingMatEmbedSum g₁ g₂).toBlocks₂₂.submatrix
          fin2SumFin2Equiv.symm fin2SumFin2Equiv.symm := rfl
    dsimp only [siegelAutomorphyFactor, blockDiag4]
    rw [hC, hD, Matrix.submatrix_mul_equiv _ _ _ fin2SumFin2Equiv.symm]
    rfl
  symm
  dsimp only [siegelDetCocycle]
  rw [hfac, Matrix.det_submatrix_equiv_self fin2SumFin2Equiv.symm]
  exact siegelDetCocycle_doublingMatEmbedSum g₁ g₂ Z₁ Z₂

private theorem map_ofReal_mul {ι : Type*} [Fintype ι] (P Q : Matrix ι ι ℝ) :
    (P * Q).map Complex.ofReal = P.map Complex.ofReal * Q.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

private theorem symplectic_block_relations {ι R : Type*} [DecidableEq ι] [Fintype ι] [CommRing R]
    {g : Matrix (ι ⊕ ι) (ι ⊕ ι) R} (hg : g ∈ symplecticGroup ι R) :
    let A := g.toBlocks₁₁
    let B := g.toBlocks₁₂
    let C := g.toBlocks₂₁
    let D := g.toBlocks₂₂
    Cᵀ * A = Aᵀ * C ∧ Dᵀ * B = Bᵀ * D ∧
      Dᵀ * A - Bᵀ * C = 1 ∧ Aᵀ * D - Cᵀ * B = 1 := by
  have h1 : gᵀ * Matrix.J ι R * g = Matrix.J ι R := SymplecticGroup.mem_iff'.mp hg
  rw [← Matrix.fromBlocks_toBlocks g] at h1
  simp only [Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, add_zero, zero_add] at h1
  have h1_11 :
      g.toBlocks₂₁ᵀ * g.toBlocks₁₁ - g.toBlocks₁₁ᵀ * g.toBlocks₂₁ = 0 := by
    have := congrArg Matrix.toBlocks₁₁ h1
    simpa [sub_eq_add_neg, add_comm] using this
  have h1_12 :
      g.toBlocks₂₁ᵀ * g.toBlocks₁₂ - g.toBlocks₁₁ᵀ * g.toBlocks₂₂ = -1 := by
    have := congrArg Matrix.toBlocks₁₂ h1
    simpa [sub_eq_add_neg, add_comm] using this
  have h1_21 :
      g.toBlocks₂₂ᵀ * g.toBlocks₁₁ - g.toBlocks₁₂ᵀ * g.toBlocks₂₁ = 1 := by
    have := congrArg Matrix.toBlocks₂₁ h1
    simpa [sub_eq_add_neg, add_comm] using this
  have h1_22 :
      g.toBlocks₂₂ᵀ * g.toBlocks₁₂ - g.toBlocks₁₂ᵀ * g.toBlocks₂₂ = 0 := by
    have := congrArg Matrix.toBlocks₂₂ h1
    simpa [sub_eq_add_neg, add_comm] using this
  refine ⟨sub_eq_zero.mp h1_11, sub_eq_zero.mp h1_22, h1_21, ?_⟩
  have := congrArg Neg.neg h1_12
  simpa [neg_sub] using this

private theorem complex_symplectic_imag_identity {ι : Type*} [DecidableEq ι] [Fintype ι]
    {g : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} (hg : g ∈ symplecticGroup ι ℝ)
    {Z : Matrix ι ι ℂ} (hZsym : Zᵀ = Z) :
    let gC := g.map Complex.ofReal
    let M :=
      (gC.toBlocks₂₁ * Z + gC.toBlocks₂₂)ᴴ * (gC.toBlocks₁₁ * Z + gC.toBlocks₁₂)
    M - Mᴴ = (2 * Complex.I) • (dblIm Z).map Complex.ofReal := by
  have hrel := symplectic_block_relations hg
  set A : Matrix ι ι ℂ := g.toBlocks₁₁.map Complex.ofReal
  set B : Matrix ι ι ℂ := g.toBlocks₁₂.map Complex.ofReal
  set C : Matrix ι ι ℂ := g.toBlocks₂₁.map Complex.ofReal
  set D : Matrix ι ι ℂ := g.toBlocks₂₂.map Complex.ofReal
  have hmap_conj :
      ∀ P : Matrix ι ι ℝ, (P.map Complex.ofReal)ᴴ = Pᵀ.map Complex.ofReal := by
    intro P; ext i j; simp [Matrix.conjTranspose_apply]
  have hCA : Cᴴ * A = Aᴴ * C := by
    rw [hmap_conj, hmap_conj, ← map_ofReal_mul, ← map_ofReal_mul, hrel.1]
  have hDB : Dᴴ * B = Bᴴ * D := by
    rw [hmap_conj, hmap_conj, ← map_ofReal_mul, ← map_ofReal_mul, hrel.2.1]
  have hDA : Dᴴ * A - Bᴴ * C = 1 := by
    rw [hmap_conj, hmap_conj, ← map_ofReal_mul, ← map_ofReal_mul]
    simpa [Matrix.map_sub, Matrix.map_one] using
      congrArg (Matrix.map · Complex.ofReal) hrel.2.2.1
  have hAD : Aᴴ * D - Cᴴ * B = 1 := by
    rw [hmap_conj, hmap_conj, ← map_ofReal_mul, ← map_ofReal_mul]
    simpa [Matrix.map_sub, Matrix.map_one] using
      congrArg (Matrix.map · Complex.ofReal) hrel.2.2.2
  have hZdiff : Z - Zᴴ = (2 * Complex.I) • (dblIm Z).map Complex.ofReal := by
    ext i j
    have hsym_ij : Z j i = Z i j := congrFun (congrFun hZsym i) j
    simp only [Matrix.sub_apply, Matrix.conjTranspose_apply, hsym_ij, Matrix.smul_apply,
      Matrix.map_apply, dblIm, smul_eq_mul, RCLike.star_def]
    apply Complex.ext
    · simp
    · simp; ring
  have hblocks :
      (g.map Complex.ofReal).toBlocks₁₁ = A ∧
      (g.map Complex.ofReal).toBlocks₁₂ = B ∧
      (g.map Complex.ofReal).toBlocks₂₁ = C ∧
      (g.map Complex.ofReal).toBlocks₂₂ = D := ⟨rfl, rfl, rfl, rfl⟩
  dsimp only
  rw [hblocks.1, hblocks.2.1, hblocks.2.2.1, hblocks.2.2.2]
  have hM : (C * Z + D)ᴴ * (A * Z + B) =
      Zᴴ * (Cᴴ * A) * Z + Zᴴ * (Cᴴ * B) + (Dᴴ * A) * Z + Dᴴ * B := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add]
    simp only [Matrix.mul_assoc]
    abel
  have hMh : ((C * Z + D)ᴴ * (A * Z + B))ᴴ =
      Zᴴ * (Aᴴ * C) * Z + Zᴴ * (Aᴴ * D) + (Bᴴ * C) * Z + Bᴴ * D := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_add,
      Matrix.conjTranspose_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [Matrix.mul_assoc]
    abel
  rw [hMh, hM, hCA, hDB]
  calc
    (Zᴴ * (Aᴴ * C) * Z + Zᴴ * (Cᴴ * B) + (Dᴴ * A) * Z + Bᴴ * D) -
        (Zᴴ * (Aᴴ * C) * Z + Zᴴ * (Aᴴ * D) + (Bᴴ * C) * Z + Bᴴ * D)
      = (Dᴴ * A - Bᴴ * C) * Z - Zᴴ * (Aᴴ * D - Cᴴ * B) := by
          rw [Matrix.sub_mul, Matrix.mul_sub]; abel
    _ = 1 * Z - Zᴴ * 1 := by rw [hDA, hAD]
    _ = Z - Zᴴ := by rw [Matrix.one_mul, Matrix.mul_one]
    _ = (2 * Complex.I) • (dblIm Z).map Complex.ofReal := hZdiff

private theorem complex_quad_im_pos_of_posDef {ι : Type*} [Fintype ι] {Y : Matrix ι ι ℝ}
    (hY : Y.PosDef) {v : ι → ℂ} (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ (Y.map Complex.ofReal *ᵥ v)).re := by
  set u : ι → ℝ := fun i ↦ (v i).re
  set w : ι → ℝ := fun i ↦ (v i).im
  have hre : (star v ⬝ᵥ (Y.map Complex.ofReal *ᵥ v)).re =
      star u ⬝ᵥ (Y *ᵥ u) + star w ⬝ᵥ (Y *ᵥ w) := by
    simp only [dotProduct, mulVec, Complex.re_sum, Finset.mul_sum, Pi.star_apply, RCLike.star_def,
      Matrix.map_apply, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, neg_mul,
      sub_neg_eq_add, star_trivial, u, w]
    simp_rw [Finset.sum_add_distrib]
  rw [hre]
  have hnn1 : 0 ≤ star u ⬝ᵥ (Y *ᵥ u) := hY.posSemidef.dotProduct_mulVec_nonneg u
  have hnn2 : 0 ≤ star w ⬝ᵥ (Y *ᵥ w) := hY.posSemidef.dotProduct_mulVec_nonneg w
  by_cases hu : u = 0
  · have hw : w ≠ 0 := by
      intro hw0
      apply hv
      funext i
      exact Complex.ext (congrFun hu i) (congrFun hw0 i)
    linarith [hY.dotProduct_mulVec_pos hw]
  · linarith [hY.dotProduct_mulVec_pos hu]

/-- **Unconditional Invertibility of the Siegel Automorphy Factor**: for every real symplectic
matrix `g ∈ Sp_{2n}(ℝ)` and every point `Z ∈ ℍ_n`, `det(C Z + D) ≠ 0` (equivalently
`IsUnit (C Z + D)`). -/
theorem isUnit_det_siegelAutomorphyFactor {ι : Type*} [DecidableEq ι] [Fintype ι]
    {g : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} (hg : g ∈ symplecticGroup ι ℝ)
    {Z : Matrix ι ι ℂ} (hZ : IsSiegelUpperHalf Z) :
    IsUnit (siegelAutomorphyFactor (g.map Complex.ofReal) Z).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro v₁ v₂ hEq
  set v := v₁ - v₂
  have hv0 : siegelAutomorphyFactor (g.map Complex.ofReal) Z *ᵥ v = 0 := by
    rw [Matrix.mulVec_sub, hEq, sub_self]
  by_contra hne
  have hvne : v ≠ 0 := sub_ne_zero.mpr hne
  have hid := complex_symplectic_imag_identity hg hZ.1
  set gC := g.map Complex.ofReal
  set M :=
    (gC.toBlocks₂₁ * Z + gC.toBlocks₂₂)ᴴ * (gC.toBlocks₁₁ * Z + gC.toBlocks₁₂)
  have hM0 : star v ⬝ᵥ (M *ᵥ v) = 0 := by
    dsimp only [M]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    have hcz : (gC.toBlocks₂₁ * Z + gC.toBlocks₂₂) *ᵥ v = 0 := hv0
    rw [hcz, star_zero, zero_dotProduct]
  have hMh0 : star v ⬝ᵥ (Mᴴ *ᵥ v) = 0 := by
    have hstar : star (star v ⬝ᵥ (M *ᵥ v)) = star v ⬝ᵥ (Mᴴ *ᵥ v) := by
      rw [Matrix.star_dotProduct, star_star, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
    rw [← hstar, hM0, star_zero]
  have hdiff0 : star v ⬝ᵥ ((M - Mᴴ) *ᵥ v) = 0 := by
    rw [Matrix.sub_mulVec, dotProduct_sub, hM0, hMh0, sub_zero]
  rw [hid, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hdiff0
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hquad0 : star v ⬝ᵥ ((dblIm Z).map Complex.ofReal *ᵥ v) = 0 :=
    (mul_eq_zero.mp hdiff0).resolve_left h2I
  have hpos := complex_quad_im_pos_of_posDef hZ.2 hvne
  rw [hquad0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Siegel fractional linear action `g • Z = (A Z + B) * (C Z + D)⁻¹` for complex symplectic
matrices. -/
@[expose]
def dblSiegel {ι : Type*} [DecidableEq ι] [Fintype ι]
    (g : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (Z : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (g.toBlocks₁₁ * Z + g.toBlocks₁₂) * (siegelAutomorphyFactor g Z)⁻¹

/-- `Sp_{2n}(ℝ)` preserves the Siegel upper half-space `IsSiegelUpperHalf`: both symmetry
`(g • Z)ᵀ = g • Z` and positive-definiteness `Im(g • Z) > 0` hold unconditionally. -/
theorem isSiegelUpperHalf_siegelAct {ι : Type*} [DecidableEq ι] [Fintype ι]
    {g : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} (hg : g ∈ symplecticGroup ι ℝ)
    {Z : Matrix ι ι ℂ} (hZ : IsSiegelUpperHalf Z) :
    IsSiegelUpperHalf (dblSiegel (g.map Complex.ofReal) Z) := by
  have hu := isUnit_det_siegelAutomorphyFactor hg hZ
  have hrel := symplectic_block_relations hg
  set gC := g.map Complex.ofReal
  set A := gC.toBlocks₁₁
  set B := gC.toBlocks₁₂
  set C := gC.toBlocks₂₁
  set D := gC.toBlocks₂₂
  set JZ := siegelAutomorphyFactor gC Z
  have hJZ_mul : JZ * JZ⁻¹ = 1 := Matrix.mul_nonsing_inv JZ hu
  have hJZ_mul' : JZ⁻¹ * JZ = 1 := Matrix.nonsing_inv_mul JZ hu
  have hsym : (dblSiegel gC Z)ᵀ = dblSiegel gC Z := by
    have hmapT : ∀ P : Matrix ι ι ℝ,
        (P.map Complex.ofReal)ᵀ = Pᵀ.map Complex.ofReal := fun _ ↦ rfl
    have hCA : Cᵀ * A = Aᵀ * C := by
      change (g.toBlocks₂₁.map Complex.ofReal)ᵀ * g.toBlocks₁₁.map Complex.ofReal =
        (g.toBlocks₁₁.map Complex.ofReal)ᵀ * g.toBlocks₂₁.map Complex.ofReal
      rw [hmapT, hmapT, ← map_ofReal_mul, ← map_ofReal_mul, hrel.1]
    have hDB : Dᵀ * B = Bᵀ * D := by
      change (g.toBlocks₂₂.map Complex.ofReal)ᵀ * g.toBlocks₁₂.map Complex.ofReal =
        (g.toBlocks₁₂.map Complex.ofReal)ᵀ * g.toBlocks₂₂.map Complex.ofReal
      rw [hmapT, hmapT, ← map_ofReal_mul, ← map_ofReal_mul, hrel.2.1]
    have hDA : Dᵀ * A - Bᵀ * C = 1 := by
      change (g.toBlocks₂₂.map Complex.ofReal)ᵀ * g.toBlocks₁₁.map Complex.ofReal -
        (g.toBlocks₁₂.map Complex.ofReal)ᵀ * g.toBlocks₂₁.map Complex.ofReal = 1
      rw [hmapT, hmapT, ← map_ofReal_mul, ← map_ofReal_mul]
      simpa [Matrix.map_sub, Matrix.map_one] using
        congrArg (Matrix.map · Complex.ofReal) hrel.2.2.1
    have hAD' : Aᵀ * D - Cᵀ * B = 1 := by
      change (g.toBlocks₁₁.map Complex.ofReal)ᵀ * g.toBlocks₂₂.map Complex.ofReal -
        (g.toBlocks₂₁.map Complex.ofReal)ᵀ * g.toBlocks₁₂.map Complex.ofReal = 1
      rw [hmapT, hmapT, ← map_ofReal_mul, ← map_ofReal_mul]
      simpa [Matrix.map_sub, Matrix.map_one] using
        congrArg (Matrix.map · Complex.ofReal) hrel.2.2.2
    have hmid : JZᵀ * (A * Z + B) = (A * Z + B)ᵀ * JZ := by
      have hJZ_def : JZ = C * Z + D := rfl
      rw [hJZ_def]
      simp only [Matrix.transpose_add, Matrix.transpose_mul, hZ.1, Matrix.add_mul,
        Matrix.mul_add]
      have hBC : Bᵀ * C = Dᵀ * A - 1 := by rw [← hDA]; abel
      have hCB : Cᵀ * B = Aᵀ * D - 1 := by rw [← hAD']; abel
      have hcross : Z * (Cᵀ * B) + Dᵀ * (A * Z) = Z * (Aᵀ * D) + Bᵀ * (C * Z) := by
        rw [← Matrix.mul_assoc Dᵀ A Z, ← Matrix.mul_assoc Bᵀ C Z, hCB, hBC,
          Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
        abel
      have hlead : Z * Cᵀ * (A * Z) = Z * Aᵀ * (C * Z) := by
        calc
          Z * Cᵀ * (A * Z) = Z * (Cᵀ * A) * Z := by simp only [Matrix.mul_assoc]
          _ = Z * (Aᵀ * C) * Z := by rw [hCA]
          _ = Z * Aᵀ * (C * Z) := by simp only [Matrix.mul_assoc]
      have h_eq :
          Z * Cᵀ * (A * Z) + (Z * (Cᵀ * B) + Dᵀ * (A * Z)) + Dᵀ * B =
            Z * Aᵀ * (C * Z) + (Z * (Aᵀ * D) + Bᵀ * (C * Z)) + Bᵀ * D := by
        rw [hlead, hcross, hDB]
      simpa only [Matrix.mul_assoc, add_assoc, add_left_comm, add_comm] using h_eq
    dsimp only [dblSiegel]
    rw [Matrix.transpose_mul]
    have hJZ_t : JZ⁻¹ᵀ * JZᵀ = 1 := by
      rw [← Matrix.transpose_mul, hJZ_mul, Matrix.transpose_one]
    calc
      JZ⁻¹ᵀ * (A * Z + B)ᵀ = JZ⁻¹ᵀ * ((A * Z + B)ᵀ * JZ) * JZ⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hJZ_mul, Matrix.mul_one]
      _ = JZ⁻¹ᵀ * (JZᵀ * (A * Z + B)) * JZ⁻¹ := by rw [hmid]
      _ = (JZ⁻¹ᵀ * JZᵀ) * (A * Z + B) * JZ⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (A * Z + B) * JZ⁻¹ := by rw [hJZ_t, Matrix.one_mul]
  refine ⟨hsym, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_⟩
  · ext i j
    have h := congrFun (congrFun hsym i) j
    simpa [Matrix.conjTranspose_apply, dblIm] using congrArg Complex.im h
  · set W := dblSiegel gC Z
    have hWdiff : W - Wᴴ = (2 * Complex.I) • (dblIm W).map Complex.ofReal := by
      ext i j
      have hsym_ij : W j i = W i j := congrFun (congrFun hsym i) j
      simp only [Matrix.sub_apply, Matrix.conjTranspose_apply, hsym_ij, Matrix.smul_apply,
        Matrix.map_apply, dblIm, smul_eq_mul, RCLike.star_def]
      apply Complex.ext
      · simp
      · simp; ring
    have hcong :
        W - Wᴴ = JZ⁻¹ᴴ * ((2 * Complex.I) • (dblIm Z).map Complex.ofReal) * JZ⁻¹ := by
      have hid : JZᴴ * (A * Z + B) - (JZᴴ * (A * Z + B))ᴴ =
          (2 * Complex.I) • (dblIm Z).map Complex.ofReal :=
        complex_symplectic_imag_identity hg hZ.1
      have hW_mul : JZᴴ * (W - Wᴴ) * JZ =
          JZᴴ * (A * Z + B) - (JZᴴ * (A * Z + B))ᴴ := by
        dsimp only [W, dblSiegel]
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc,
          Matrix.mul_assoc, hJZ_mul', Matrix.mul_one, ← Matrix.mul_assoc JZᴴ JZ⁻¹ᴴ,
          ← Matrix.conjTranspose_mul, hJZ_mul', Matrix.conjTranspose_one, Matrix.one_mul,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      have hJZ_h : JZ⁻¹ᴴ * JZᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul, hJZ_mul, Matrix.conjTranspose_one]
      calc
        W - Wᴴ = (JZ⁻¹ᴴ * JZᴴ) * (W - Wᴴ) * (JZ * JZ⁻¹) := by
          rw [hJZ_h, hJZ_mul, Matrix.one_mul, Matrix.mul_one]
        _ = JZ⁻¹ᴴ * (JZᴴ * (W - Wᴴ) * JZ) * JZ⁻¹ := by simp only [Matrix.mul_assoc]
        _ = JZ⁻¹ᴴ * ((2 * Complex.I) • (dblIm Z).map Complex.ofReal) * JZ⁻¹ := by
            rw [hW_mul, hid]
    have hIm_eq : (dblIm W).map Complex.ofReal =
        JZ⁻¹ᴴ * (dblIm Z).map Complex.ofReal * JZ⁻¹ := by
      rw [hWdiff, Matrix.mul_smul, Matrix.smul_mul] at hcong
      exact smul_right_injective _ (mul_ne_zero two_ne_zero Complex.I_ne_zero) hcong
    set xC : ι → ℂ := fun i ↦ (x i : ℂ)
    set v : ι → ℂ := JZ⁻¹ *ᵥ xC
    have hvne : v ≠ 0 := by
      intro hv0
      have hxC0 : xC = 0 := by
        have := congrArg (JZ *ᵥ ·) hv0
        rw [Matrix.mulVec_mulVec, hJZ_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact this
      apply hx
      funext i
      exact Complex.ofReal_eq_zero.mp (congrFun hxC0 i)
    have hquad_eq : ((star x ⬝ᵥ (dblIm W *ᵥ x) : ℝ) : ℂ) =
        star v ⬝ᵥ ((dblIm Z).map Complex.ofReal *ᵥ v) := by
      have hlhs : ((star x ⬝ᵥ (dblIm W *ᵥ x) : ℝ) : ℂ) =
          star xC ⬝ᵥ ((dblIm W).map Complex.ofReal *ᵥ xC) := by
        simp [dotProduct, mulVec, xC, Complex.ofReal_sum, Complex.ofReal_mul]
      rw [hlhs, hIm_eq]
      dsimp only [v]
      simp only [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec,
        Matrix.vecMul_vecMul]
    have hpos := complex_quad_im_pos_of_posDef hZ.2 hvne
    rw [← hquad_eq, Complex.ofReal_re] at hpos
    exact hpos

/-- Compatibility of the Siegel fractional linear action with `doublingMatEmbedSum` and
`blockDiagSum`: `doublingMatEmbedSum g₁ g₂ • blockDiagSum Z₁ Z₂ =
blockDiagSum (g₁ • Z₁) (g₂ • Z₂)`. -/
theorem siegelAct_doublingMatEmbedSum {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    [Fintype ι₁] [Fintype ι₂]
    {g₁ : Matrix (ι₁ ⊕ ι₁) (ι₁ ⊕ ι₁) ℂ}
    {g₂ : Matrix (ι₂ ⊕ ι₂) (ι₂ ⊕ ι₂) ℂ}
    {Z₁ : Matrix ι₁ ι₁ ℂ} {Z₂ : Matrix ι₂ ι₂ ℂ}
    (hu₁ : IsUnit (siegelAutomorphyFactor g₁ Z₁).det)
    (hu₂ : IsUnit (siegelAutomorphyFactor g₂ Z₂).det) :
    dblSiegel (doublingMatEmbedSum g₁ g₂) (blockDiagSum Z₁ Z₂) =
      blockDiagSum (dblSiegel g₁ Z₁) (dblSiegel g₂ Z₂) := by
  have hinv :
      (blockDiagSum (siegelAutomorphyFactor g₁ Z₁) (siegelAutomorphyFactor g₂ Z₂))⁻¹ =
      blockDiagSum
        (siegelAutomorphyFactor g₁ Z₁)⁻¹ (siegelAutomorphyFactor g₂ Z₂)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp only [blockDiagSum]
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.mul_nonsing_inv _ hu₁, Matrix.mul_nonsing_inv _ hu₂, Matrix.fromBlocks_one]
  dsimp only [dblSiegel]
  rw [siegelAutomorphyFactor_doublingMatEmbedSum, hinv]
  dsimp only [doublingMatEmbedSum, blockDiagSum]
  simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add]

/-- Concrete `Sp_4(ℝ) × Sp_4(ℝ) ↪ Sp_8(ℝ)` action compatibility on
`ℍ_2 × ℍ_2 ↪ ℍ_4`. -/
theorem siegelAct_doublingSp4Embed (g₁ g₂ : symplecticGroup (Fin 2) ℝ)
    (Z₁ Z₂ : SiegelUpperHalfSpace 2) :
    dblSiegel ((doublingSp4Embed (g₁, g₂)).1.map Complex.ofReal) (diagEmbed4 (Z₁, Z₂)).1 =
      blockDiag4 (dblSiegel (g₁.1.map Complex.ofReal) Z₁.1)
        (dblSiegel (g₂.1.map Complex.ofReal) Z₂.1) := by
  have hu₁ := isUnit_det_siegelAutomorphyFactor g₁.2 Z₁.2
  have hu₂ := isUnit_det_siegelAutomorphyFactor g₂.2 Z₂.2
  have hsum := siegelAct_doublingMatEmbedSum hu₁ hu₂
  set gS := doublingMatEmbedSum (g₁.1.map Complex.ofReal) (g₂.1.map Complex.ofReal)
  have hgmap : (doublingSp4Embed (g₁, g₂)).1.map Complex.ofReal =
      gS.submatrix doublingIdxEquiv4.symm doublingIdxEquiv4.symm := by
    ext x y
    rcases x with i | i <;> rcases y with j | j <;>
      cases h1 : fin2SumFin2Equiv.symm i <;> cases h2 : fin2SumFin2Equiv.symm j <;>
      simp [gS, doublingSp4Embed, doublingMatEmbed4, doublingMatEmbedSum, blockDiagSum,
        doublingIdxEquiv4, h1, h2, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
        Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]
  have hblk11 : (gS.submatrix doublingIdxEquiv4.symm doublingIdxEquiv4.symm).toBlocks₁₁ =
      gS.toBlocks₁₁.submatrix fin2SumFin2Equiv.symm fin2SumFin2Equiv.symm := rfl
  have hblk12 : (gS.submatrix doublingIdxEquiv4.symm doublingIdxEquiv4.symm).toBlocks₁₂ =
      gS.toBlocks₁₂.submatrix fin2SumFin2Equiv.symm fin2SumFin2Equiv.symm := rfl
  have hblk21 : (gS.submatrix doublingIdxEquiv4.symm doublingIdxEquiv4.symm).toBlocks₂₁ =
      gS.toBlocks₂₁.submatrix fin2SumFin2Equiv.symm fin2SumFin2Equiv.symm := rfl
  have hblk22 : (gS.submatrix doublingIdxEquiv4.symm doublingIdxEquiv4.symm).toBlocks₂₂ =
      gS.toBlocks₂₂.submatrix fin2SumFin2Equiv.symm fin2SumFin2Equiv.symm := rfl
  have hnum :
      (((doublingSp4Embed (g₁, g₂)).1.map Complex.ofReal).toBlocks₁₁ *
          (diagEmbed4 (Z₁, Z₂)).1 +
        ((doublingSp4Embed (g₁, g₂)).1.map Complex.ofReal).toBlocks₁₂) =
      (gS.toBlocks₁₁ * blockDiagSum Z₁.1 Z₂.1 + gS.toBlocks₁₂).submatrix
        fin2SumFin2Equiv.symm fin2SumFin2Equiv.symm := by
    rw [hgmap, hblk11, hblk12]
    dsimp only [diagEmbed4, blockDiag4]
    rw [Matrix.submatrix_mul_equiv _ _ _ fin2SumFin2Equiv.symm]
    rfl
  have hden :
      siegelAutomorphyFactor ((doublingSp4Embed (g₁, g₂)).1.map Complex.ofReal)
        (diagEmbed4 (Z₁, Z₂)).1 =
      (siegelAutomorphyFactor gS (blockDiagSum Z₁.1 Z₂.1)).submatrix
        fin2SumFin2Equiv.symm fin2SumFin2Equiv.symm := by
    rw [hgmap]
    dsimp only [siegelAutomorphyFactor, diagEmbed4, blockDiag4]
    rw [hblk21, hblk22, Matrix.submatrix_mul_equiv _ _ _ fin2SumFin2Equiv.symm]
    rfl
  have hden_inv :
      (siegelAutomorphyFactor ((doublingSp4Embed (g₁, g₂)).1.map Complex.ofReal)
        (diagEmbed4 (Z₁, Z₂)).1)⁻¹ =
      (siegelAutomorphyFactor gS (blockDiagSum Z₁.1 Z₂.1))⁻¹.submatrix
        fin2SumFin2Equiv.symm fin2SumFin2Equiv.symm := by
    have hu_sum : IsUnit (siegelAutomorphyFactor gS (blockDiagSum Z₁.1 Z₂.1)).det := by
      change IsUnit (siegelDetCocycle gS (blockDiagSum Z₁.1 Z₂.1))
      rw [siegelDetCocycle_doublingMatEmbedSum]
      exact hu₁.mul hu₂
    refine Matrix.inv_eq_right_inv ?_
    rw [hden, Matrix.submatrix_mul_equiv _ _ _ fin2SumFin2Equiv.symm,
      Matrix.mul_nonsing_inv _ hu_sum]
    ext i j
    simp [Matrix.one_apply]
  dsimp only [dblSiegel, blockDiag4]
  rw [hnum, hden_inv, Matrix.submatrix_mul_equiv _ _ _ fin2SumFin2Equiv.symm]
  exact congrArg (fun M ↦ M.submatrix fin2SumFin2Equiv.symm fin2SumFin2Equiv.symm) hsum

/-- Exact Siegel automorphy cocycle law `j(g₁ g₂, Z) = j(g₁, g₂ • Z) * j(g₂, Z)` and
determinant cocycle law `det(j(g₁ g₂, Z)) = det(j(g₁, g₂ • Z)) * det(j(g₂, Z))`. -/
theorem siegelAutomorphyFactor_mul {ι : Type*} [DecidableEq ι] [Fintype ι]
    (g₁ g₂ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (Z : Matrix ι ι ℂ)
    (hu₂ : IsUnit (siegelAutomorphyFactor g₂ Z).det) :
    siegelAutomorphyFactor (g₁ * g₂) Z =
      siegelAutomorphyFactor g₁ (dblSiegel g₂ Z) * siegelAutomorphyFactor g₂ Z ∧
      siegelDetCocycle (g₁ * g₂) Z =
        siegelDetCocycle g₁ (dblSiegel g₂ Z) * siegelDetCocycle g₂ Z := by
  have hfac : siegelAutomorphyFactor (g₁ * g₂) Z =
      siegelAutomorphyFactor g₁ (dblSiegel g₂ Z) * siegelAutomorphyFactor g₂ Z := by
    have hmul : g₁ * g₂ = Matrix.fromBlocks
        (g₁.toBlocks₁₁ * g₂.toBlocks₁₁ + g₁.toBlocks₁₂ * g₂.toBlocks₂₁)
        (g₁.toBlocks₁₁ * g₂.toBlocks₁₂ + g₁.toBlocks₁₂ * g₂.toBlocks₂₂)
        (g₁.toBlocks₂₁ * g₂.toBlocks₁₁ + g₁.toBlocks₂₂ * g₂.toBlocks₂₁)
        (g₁.toBlocks₂₁ * g₂.toBlocks₁₂ +
          g₁.toBlocks₂₂ * g₂.toBlocks₂₂) := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks g₁, ← Matrix.fromBlocks_toBlocks g₂]
      rw [Matrix.fromBlocks_multiply]
    have hcancel :
        (g₂.toBlocks₂₁ * Z + g₂.toBlocks₂₂)⁻¹ *
          (g₂.toBlocks₂₁ * Z + g₂.toBlocks₂₂) =
        1 := Matrix.nonsing_inv_mul _ hu₂
    dsimp only [siegelAutomorphyFactor, dblSiegel]
    rw [hmul, Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂]
    conv_rhs =>
      rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hcancel, Matrix.mul_one]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  exact ⟨hfac, by dsimp only [siegelDetCocycle]; rw [hfac, Matrix.det_mul]⟩

/-- Complexification commutes with the symplectic doubling embedding `doublingSp4Embed`. -/
theorem doublingSp4Embed_map_ofReal (g₁ g₂ : symplecticGroup (Fin 2) ℝ) :
    (doublingSp4Embed (g₁, g₂)).1.map Complex.ofReal =
      doublingMatEmbed4 (g₁.1.map Complex.ofReal) (g₂.1.map Complex.ofReal) := by
  ext x y
  rcases x with i | i <;> rcases y with j | j <;>
    cases h1 : fin2SumFin2Equiv.symm i <;> cases h2 : fin2SumFin2Equiv.symm j <;>
    simp [doublingSp4Embed, doublingMatEmbed4, doublingMatEmbedSum, blockDiagSum,
      doublingIdxEquiv4, h1, h2, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]

/-- Closed-form determinant cocycle for `J₂ ∈ Sp_4(ℝ)` at `t i • I₂ ∈ ℍ_2`. -/
theorem siegelDetCocycle_symJ_scalarImagPt2 {t : ℝ} (ht : 0 < t) :
    siegelDetCocycle ((SymplecticGroup.symJ (Fin 2) ℝ).1.map Complex.ofReal)
      (scalarImagPt2 ht).1 = -((t : ℂ) ^ 2) := by
  have hfac : siegelAutomorphyFactor ((SymplecticGroup.symJ (Fin 2) ℝ).1.map Complex.ofReal)
      (scalarImagPt2 ht).1 =
      ((t : ℂ) * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [siegelAutomorphyFactor, SymplecticGroup.symJ, Matrix.J, scalarImagPt2,
        Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]
  dsimp only [siegelDetCocycle]
  rw [hfac, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, mul_pow, Complex.I_sq]
  ring

/-- Closed-form determinant cocycle for `lowerUnipotentSp4 ∈ Sp_4(ℝ)` at `t i • I₂ ∈ ℍ_2`. -/
theorem siegelDetCocycle_lowerUnipotent_scalarImagPt2 {t : ℝ} (ht : 0 < t) :
    siegelDetCocycle (lowerUnipotentSp4.1.map Complex.ofReal) (scalarImagPt2 ht).1 =
      (1 + (t : ℂ) * Complex.I) ^ 2 := by
  have hfac : siegelAutomorphyFactor (lowerUnipotentSp4.1.map Complex.ofReal)
      (scalarImagPt2 ht).1 =
      (1 + (t : ℂ) * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [siegelAutomorphyFactor, lowerUnipotentSp4, scalarImagPt2,
        Matrix.toBlocks₂₁, Matrix.toBlocks₂₂] <;> ring
  dsimp only [siegelDetCocycle]
  rw [hfac, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]

end SymplecticDoublingAction

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelDoublingBase

end
