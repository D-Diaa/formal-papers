module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Order.Filter.Extr

import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.QuaternionBasis
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases

/-!
# Garden Algebras, Clifford Block Realizations, and Optimization Varieties

Foundations of $(N, d)$ Garden algebras (also denoted $\mathrm{GR}(d, N)$ in supersymmetric
representation theory), their $2d \times 2d$ Clifford block realizations, negative-definite
Clifford reductions and Radon--Hurwitz divisibility over $\mathbb{R}$, continuous symmetries, and
the Frobenius-squared optimization variety:

1. **Core Garden algebras & automatic right-equation redundancy**:
   `PaperLib.GardenAlgebra.IsGardenAlgebra` defines the paired anticommutator relations
   $L_i R_j + L_j R_i = 2 \delta_{ij} I_d$ and $R_i L_j + R_j L_i = 2 \delta_{ij} I_d$ over a ring
   $R$. Over a field $R$ with $2 \ne 0$, `PaperLib.GardenAlgebra.IsGardenAlgebra.mul_right_eq_one`
   and
   `PaperLib.GardenAlgebra.IsGardenAlgebra.right_eq_inv` establish $L_i R_i = R_i L_i = I_d$ and
   $R_i = L_i^{-1}$, and `PaperLib.GardenAlgebra.isGardenAlgebra_iff_left_mul_right` shows that the
   second
   anticommutator system follows automatically from the first.
2. **Equal bosonic--fermionic dimension theorem**:
   `PaperLib.GardenAlgebra.eq_dim_of_rectangular_garden` proves $d_B = d_F$ for any rectangular
   $(N, d_B, d_F)$ Garden algebra with $N > 0$ over a field $R$ with $2 \ne 0$.
3. **$2d \times 2d$ Clifford block realization**:
   `PaperLib.GardenAlgebra.cliffordBlock` packages $L_i, R_i$ into off-diagonal $2d \times 2d$ block
   matrices $\Gamma_i$, `PaperLib.GardenAlgebra.isGardenAlgebra_iff_cliffordBlock` equates the
   Garden
   algebra relations to Euclidean Clifford anticommutators
   $\Gamma_i \Gamma_j + \Gamma_j \Gamma_i = 2 \delta_{ij} I_{2d}$, and
   `PaperLib.GardenAlgebra.cliffordAlgebraHom` constructs the induced algebra homomorphism from
   `CliffordAlgebra (diagonalQuadraticForm R N)` into $M_{2d}(R)$.
4. **Negative-definite Clifford reduction & Radon--Hurwitz divisibility over $\mathbb{R}$**:
   `PaperLib.GardenAlgebra.negCliffordGen` defines $E_k = L_{k+1} L_0^{-1}$ ($0 \le k < N - 1$),
   proving
   $E_k^2 = -I_d$ (`PaperLib.GardenAlgebra.negCliffordGen_sq`) and pairwise anticommutation
   (`PaperLib.GardenAlgebra.negCliffordGen_anticomm`). Induced $\mathbb{C}$- and $\mathbb{H}$-module
   structures yield `PaperLib.GardenAlgebra.even_dim_of_isGardenAlgebra` ($2 \mid d$ for $N \ge 2$)
   and
   `PaperLib.GardenAlgebra.four_dvd_dim_of_isGardenAlgebra` ($4 \mid d$ for $N \ge 3$), complemented
   by
   explicit realizations in dimensions $(1, 1)$, $(2, 2)$, and $(4, 4)$ (via left multiplication on
   `Quaternion ℝ`) and non-existence proofs for $(2, 1)$ and $(4, 2)$.
5. **Symmetries & optimization variety over $\mathbb{R}$**:
   `PaperLib.GardenAlgebra.IsGardenAlgebra.conj` and
   `PaperLib.GardenAlgebra.IsGardenAlgebra.orthTransform`
   establish invariance under $\mathrm{GL}_d \times \mathrm{GL}_d$ basis changes and
   $\mathrm{O}(N)$ supercharge rotations. `PaperLib.GardenAlgebra.gardenCost` defines the
   Frobenius-squared
   residual, proving nonnegativity (`PaperLib.GardenAlgebra.gardenCost_nonneg`), zero-locus
   equivalence
   (`PaperLib.GardenAlgebra.gardenCost_eq_zero_iff`), and global-minimum equivalence
   (`PaperLib.GardenAlgebra.isGardenAlgebra_iff_isMinOn_gardenCost`) on
   `PaperLib.GardenAlgebra.gardenVariety`.

## Main declarations

- `PaperLib.GardenAlgebra.IsGardenAlgebra`,
  `PaperLib.GardenAlgebra.isGardenAlgebra_iff`,
  `PaperLib.GardenAlgebra.IsGardenAlgebra.left_mul_right`,
  `PaperLib.GardenAlgebra.IsGardenAlgebra.right_mul_left`,
  `PaperLib.GardenAlgebra.IsGardenAlgebra.left_mul_right_self`,
  `PaperLib.GardenAlgebra.IsGardenAlgebra.right_mul_left_self`,
  `PaperLib.GardenAlgebra.IsGardenAlgebra.mul_right_eq_one`,
  `PaperLib.GardenAlgebra.IsGardenAlgebra.right_eq_inv`,
  `PaperLib.GardenAlgebra.isGardenAlgebra_iff_left_mul_right`.
- `PaperLib.GardenAlgebra.eq_dim_of_rectangular_garden`.
- `PaperLib.GardenAlgebra.cliffordBlock`,
  `PaperLib.GardenAlgebra.cliffordBlock_inl_inl`, `PaperLib.GardenAlgebra.cliffordBlock_inl_inr`,
  `PaperLib.GardenAlgebra.cliffordBlock_inr_inl`, `PaperLib.GardenAlgebra.cliffordBlock_inr_inr`,
  `PaperLib.GardenAlgebra.isGardenAlgebra_iff_cliffordBlock`,
  `PaperLib.GardenAlgebra.diagonalQuadraticForm`,
  `PaperLib.GardenAlgebra.cliffordAlgebraHomOfTwoCancel`,
  `PaperLib.GardenAlgebra.cliffordAlgebraHom`,
  `PaperLib.GardenAlgebra.cliffordAlgebraHom_ι`,
  `PaperLib.GardenAlgebra.cliffordAlgebraHom_ι_single`.
- `PaperLib.GardenAlgebra.negCliffordGen`,
  `PaperLib.GardenAlgebra.negCliffordGen_sq`, `PaperLib.GardenAlgebra.negCliffordGen_anticomm`,
  `PaperLib.GardenAlgebra.even_dim_of_isGardenAlgebra`,
  `PaperLib.GardenAlgebra.four_dvd_dim_of_isGardenAlgebra`,
  `PaperLib.GardenAlgebra.exists_isGardenAlgebra_one_one`,
  `PaperLib.GardenAlgebra.exists_isGardenAlgebra_two_two`,
  `PaperLib.GardenAlgebra.exists_isGardenAlgebra_four_four`,
  `PaperLib.GardenAlgebra.not_exists_isGardenAlgebra_two_one`,
  `PaperLib.GardenAlgebra.not_exists_isGardenAlgebra_four_two`.
- `PaperLib.GardenAlgebra.IsGardenAlgebra.conj`,
  `PaperLib.GardenAlgebra.IsGardenAlgebra.orthTransform`,
  `PaperLib.GardenAlgebra.frobeniusSq`, `PaperLib.GardenAlgebra.gardenCost`,
  `PaperLib.GardenAlgebra.gardenCost_nonneg`, `PaperLib.GardenAlgebra.gardenCost_eq_zero_iff`,
  `PaperLib.GardenAlgebra.isGardenAlgebra_iff_isMinOn_gardenCost`,
  `PaperLib.GardenAlgebra.isGardenAlgebra_four_four_iff_isMinOn_gardenCost`,
  `PaperLib.GardenAlgebra.gardenVariety`, `PaperLib.GardenAlgebra.mem_gardenVariety_iff`.

## References

- Michael Faux and S. James Gates, Jr., *Adinkras: A graphical technology for supersymmetric
  representation theory*, Phys. Rev. D **71** (2005), 065002,
  DOI `10.1103/physrevd.71.065002`.
- Charles F. Doran, Michael G. Faux, S. James Gates, Jr., Tristan Hübsch, Kevin M. Iga, and
  Gregory D. Landweber, *Relating doubly-even error-correcting codes, graphs, and irreducible
  representations of $N$-extended supersymmetry*, Discrete and Computational Mathematics, 2008,
  DOI `10.48550/arxiv.0806.0051`.
- H. Blaine Lawson, Jr. and Marie-Louise Michelsohn, *Spin Geometry*, Princeton Mathematical Series
  **38**, Princeton University Press, 1989, ISBN `0-691-08542-0`.
- Tsit-Yuen Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics **189**,
  Springer, 1999, DOI `10.1007/978-1-4612-0525-8`.
-/

public section

namespace PaperLib.GardenAlgebra

open Matrix

/-! ### 1. Core Garden Algebras and Automatic Right-Equation Redundancy -/

/-- An $(N, d)$ Garden algebra over a ring `R` consists of two families
`L Rmat : Fin N → Matrix (Fin d) (Fin d) R` satisfying the paired anticommutator identities
$L_i R_j + L_j R_i = 2 \delta_{ij} I_d$ and $R_i L_j + R_j L_i = 2 \delta_{ij} I_d$. -/
def IsGardenAlgebra {R : Type*} [Ring R] (N d : ℕ)
    (L Rmat : Fin N → Matrix (Fin d) (Fin d) R) : Prop :=
  (∀ i j : Fin N, L i * Rmat j + L j * Rmat i =
    (if i = j then (2 : R) else 0) • (1 : Matrix (Fin d) (Fin d) R)) ∧
  (∀ i j : Fin N, Rmat i * L j + Rmat j * L i =
    (if i = j then (2 : R) else 0) • (1 : Matrix (Fin d) (Fin d) R))

/-- Characterization of `PaperLib.GardenAlgebra.IsGardenAlgebra` by its two anticommutator systems.
-/
@[grind =]
theorem isGardenAlgebra_iff {R : Type*} [Ring R] (N d : ℕ)
    (L Rmat : Fin N → Matrix (Fin d) (Fin d) R) :
    IsGardenAlgebra N d L Rmat ↔
      (∀ i j : Fin N, L i * Rmat j + L j * Rmat i =
        (if i = j then (2 : R) else 0) • (1 : Matrix (Fin d) (Fin d) R)) ∧
      (∀ i j : Fin N, Rmat i * L j + Rmat j * L i =
        (if i = j then (2 : R) else 0) • (1 : Matrix (Fin d) (Fin d) R)) :=
  Iff.rfl

/-- First Garden algebra anticommutator identity: $L_i R_j + L_j R_i = 2 \delta_{ij} I_d$. -/
theorem IsGardenAlgebra.left_mul_right {R : Type*} [Ring R] {N d : ℕ}
    {L Rmat : Fin N → Matrix (Fin d) (Fin d) R}
    (h : IsGardenAlgebra N d L Rmat) (i j : Fin N) :
    L i * Rmat j + L j * Rmat i =
      (if i = j then (2 : R) else 0) • (1 : Matrix (Fin d) (Fin d) R) :=
  h.1 i j

/-- Second Garden algebra anticommutator identity: $R_i L_j + R_j L_i = 2 \delta_{ij} I_d$. -/
theorem IsGardenAlgebra.right_mul_left {R : Type*} [Ring R] {N d : ℕ}
    {L Rmat : Fin N → Matrix (Fin d) (Fin d) R}
    (h : IsGardenAlgebra N d L Rmat) (i j : Fin N) :
    Rmat i * L j + Rmat j * L i =
      (if i = j then (2 : R) else 0) • (1 : Matrix (Fin d) (Fin d) R) :=
  h.2 i j

/-- Diagonal case $i = j$ of the first Garden algebra relation:
$L_i R_i + L_i R_i = 2 I_d$. -/
theorem IsGardenAlgebra.left_mul_right_self {R : Type*} [Ring R] {N d : ℕ}
    {L Rmat : Fin N → Matrix (Fin d) (Fin d) R}
    (h : IsGardenAlgebra N d L Rmat) (i : Fin N) :
    L i * Rmat i + L i * Rmat i = (2 : R) • (1 : Matrix (Fin d) (Fin d) R) := by
  simpa using h.left_mul_right i i

/-- Diagonal case $i = j$ of the second Garden algebra relation:
$R_i L_i + R_i L_i = 2 I_d$. -/
theorem IsGardenAlgebra.right_mul_left_self {R : Type*} [Ring R] {N d : ℕ}
    {L Rmat : Fin N → Matrix (Fin d) (Fin d) R}
    (h : IsGardenAlgebra N d L Rmat) (i : Fin N) :
    Rmat i * L i + Rmat i * L i = (2 : R) • (1 : Matrix (Fin d) (Fin d) R) := by
  simpa using h.right_mul_left i i

/-- Off-diagonal anticommutation $L_i R_j + L_j R_i = 0$ for $i \ne j$. -/
theorem IsGardenAlgebra.left_mul_right_anticomm {R : Type*} [Ring R] {N d : ℕ}
    {L Rmat : Fin N → Matrix (Fin d) (Fin d) R}
    (h : IsGardenAlgebra N d L Rmat) {i j : Fin N} (hij : i ≠ j) :
    L i * Rmat j + L j * Rmat i = 0 := by
  simpa [hij] using h.left_mul_right i j

/-- Off-diagonal anticommutation $R_i L_j + R_j L_i = 0$ for $i \ne j$. -/
theorem IsGardenAlgebra.right_mul_left_anticomm {R : Type*} [Ring R] {N d : ℕ}
    {L Rmat : Fin N → Matrix (Fin d) (Fin d) R}
    (h : IsGardenAlgebra N d L Rmat) {i j : Fin N} (hij : i ≠ j) :
    Rmat i * L j + Rmat j * L i = 0 := by
  simpa [hij] using h.right_mul_left i j

private theorem rect_mul_eq_one_of_add_self {R : Type*} [Field R] (h2 : (2 : R) ≠ 0)
    {m n : ℕ} {A : Matrix (Fin m) (Fin n) R} {B : Matrix (Fin n) (Fin m) R}
    (h : A * B + A * B = (2 : R) • (1 : Matrix (Fin m) (Fin m) R)) :
    A * B = 1 := by
  ext r c
  have hrc := congrArg (fun M : Matrix (Fin m) (Fin m) R ↦ M r c) h
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← two_mul] at hrc
  exact mul_left_cancel₀ h2 hrc

/-- Over a field `R` with `(2 : R) ≠ 0`, each pair $(L_i, R_i)$ in a Garden algebra satisfies
$L_i R_i = I_d$ and $R_i L_i = I_d$. -/
theorem IsGardenAlgebra.mul_right_eq_one {R : Type*} [Field R] {N d : ℕ}
    {L Rmat : Fin N → Matrix (Fin d) (Fin d) R}
    (h : IsGardenAlgebra N d L Rmat) (h2 : (2 : R) ≠ 0) (i : Fin N) :
    L i * Rmat i = 1 ∧ Rmat i * L i = 1 :=
  ⟨rect_mul_eq_one_of_add_self h2 (h.left_mul_right_self i),
   rect_mul_eq_one_of_add_self h2 (h.right_mul_left_self i)⟩

/-- Over a field `R` with `(2 : R) ≠ 0`, $L_i R_i = I_d$ for every $i$. -/
theorem IsGardenAlgebra.left_mul_right_eq_one {R : Type*} [Field R] {N d : ℕ}
    {L Rmat : Fin N → Matrix (Fin d) (Fin d) R}
    (h : IsGardenAlgebra N d L Rmat) (h2 : (2 : R) ≠ 0) (i : Fin N) :
    L i * Rmat i = 1 :=
  (h.mul_right_eq_one h2 i).1

/-- Over a field `R` with `(2 : R) ≠ 0`, $R_i L_i = I_d$ for every $i$. -/
theorem IsGardenAlgebra.right_mul_left_eq_one {R : Type*} [Field R] {N d : ℕ}
    {L Rmat : Fin N → Matrix (Fin d) (Fin d) R}
    (h : IsGardenAlgebra N d L Rmat) (h2 : (2 : R) ≠ 0) (i : Fin N) :
    Rmat i * L i = 1 :=
  (h.mul_right_eq_one h2 i).2

/-- Over a field `R` with `(2 : R) ≠ 0`, each $L_i$ is invertible (`IsUnit (L i)`) and
$R_i = L_i^{-1}$. -/
theorem IsGardenAlgebra.right_eq_inv {R : Type*} [Field R] {N d : ℕ}
    {L Rmat : Fin N → Matrix (Fin d) (Fin d) R}
    (h : IsGardenAlgebra N d L Rmat) (h2 : (2 : R) ≠ 0) (i : Fin N) :
    Rmat i = (L i)⁻¹ ∧ IsUnit (L i) := by
  obtain ⟨hLR, hRL⟩ := h.mul_right_eq_one h2 i
  exact ⟨(Matrix.inv_eq_right_inv hLR).symm, ⟨⟨L i, Rmat i, hLR, hRL⟩, rfl⟩⟩

/-- Over a field `R` with `(2 : R) ≠ 0`, the second Garden algebra anticommutator system
$R_i L_j + R_j L_i = 2 \delta_{ij} I_d$ is redundant: `IsGardenAlgebra N d L Rmat` holds if and
only if $L_i R_j + L_j R_i = 2 \delta_{ij} I_d$ for all $i, j$. -/
theorem isGardenAlgebra_iff_left_mul_right {R : Type*} [Field R] (h2 : (2 : R) ≠ 0)
    (N d : ℕ) (L Rmat : Fin N → Matrix (Fin d) (Fin d) R) :
    IsGardenAlgebra N d L Rmat ↔
      ∀ i j : Fin N, L i * Rmat j + L j * Rmat i =
        (if i = j then (2 : R) else 0) • (1 : Matrix (Fin d) (Fin d) R) := by
  refine ⟨fun h ↦ h.left_mul_right, fun hL ↦ ⟨hL, fun i j ↦ ?_⟩⟩
  have hLRi : L i * Rmat i = 1 := by
    have hii := hL i i
    simp only [↓reduceIte] at hii
    exact rect_mul_eq_one_of_add_self h2 hii
  have hdet_mul : (L i).det * (Rmat i).det = 1 := by
    rw [← Matrix.det_mul, hLRi, Matrix.det_one]
  have hdet : IsUnit (L i).det :=
    ⟨⟨(L i).det, (Rmat i).det, hdet_mul, mul_comm (L i).det (Rmat i).det ▸ hdet_mul⟩, rfl⟩
  have hRLi : Rmat i * L i = 1 := by
    rw [← Matrix.inv_eq_right_inv hLRi, Matrix.nonsing_inv_mul (L i) hdet]
  calc
    Rmat i * L j + Rmat j * L i
      = (Rmat i * L i) * (Rmat j * L i) + (Rmat i * L j) * (Rmat i * L i) := by
          rw [hRLi, one_mul, mul_one, add_comm]
    _ = Rmat i * (L i * Rmat j + L j * Rmat i) * L i := by
          simp only [mul_add, add_mul, mul_assoc]
    _ = Rmat i * ((if i = j then (2 : R) else 0) •
          (1 : Matrix (Fin d) (Fin d) R)) * L i := by
          rw [hL i j]
    _ = (if i = j then (2 : R) else 0) • (1 : Matrix (Fin d) (Fin d) R) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, mul_one, hRLi]

/-! ### 2. Equal Bosonic--Fermionic Dimension Theorem -/

/-- **Equal bosonic--fermionic dimension theorem**: if rectangular matrix families
`L : Fin N → Matrix (Fin dB) (Fin dF) R` and `Rmat : Fin N → Matrix (Fin dF) (Fin dB) R` with
`0 < N` satisfy the Garden algebra relations over a field `R` with `(2 : R) ≠ 0`, then
`dB = dF`. -/
theorem eq_dim_of_rectangular_garden {R : Type*} [Field R] (h2 : (2 : R) ≠ 0)
    {N dB dF : ℕ} (hN : 0 < N)
    (L : Fin N → Matrix (Fin dB) (Fin dF) R)
    (Rmat : Fin N → Matrix (Fin dF) (Fin dB) R)
    (hL : ∀ i j, L i * Rmat j + L j * Rmat i = (if i = j then (2 : R) else 0) • 1)
    (hR : ∀ i j, Rmat i * L j + Rmat j * L i = (if i = j then (2 : R) else 0) • 1) :
    dB = dF := by
  let i₀ : Fin N := ⟨0, hN⟩
  have hLR0 : L i₀ * Rmat i₀ = 1 := by
    have h0 := hL i₀ i₀
    simp only [↓reduceIte] at h0
    exact rect_mul_eq_one_of_add_self h2 h0
  have hRL0 : Rmat i₀ * L i₀ = 1 := by
    have h0 := hR i₀ i₀
    simp only [↓reduceIte] at h0
    exact rect_mul_eq_one_of_add_self h2 h0
  have hcomp1 : (Matrix.mulVecLin (L i₀)).comp (Matrix.mulVecLin (Rmat i₀)) = LinearMap.id := by
    rw [← Matrix.mulVecLin_mul, hLR0, Matrix.mulVecLin_one]
  have hcomp2 : (Matrix.mulVecLin (Rmat i₀)).comp (Matrix.mulVecLin (L i₀)) = LinearMap.id := by
    rw [← Matrix.mulVecLin_mul, hRL0, Matrix.mulVecLin_one]
  let e : (Fin dF → R) ≃ₗ[R] (Fin dB → R) :=
    LinearEquiv.ofLinearMap (Matrix.mulVecLin (L i₀)) (Matrix.mulVecLin (Rmat i₀)) hcomp1 hcomp2
  have hfin := e.finrank_eq
  simp only [Module.finrank_pi, Fintype.card_fin] at hfin
  exact hfin.symm

/-! ### 3. 2d × 2d Clifford Block Realization -/

/-- The $2d \times 2d$ off-diagonal Clifford block matrix associated to `L i` and `Rmat i`:
$$\Gamma_i = \begin{pmatrix} 0 & L_i \\ R_i & 0 \end{pmatrix}.$$ -/
def cliffordBlock {R : Type*} [Zero R] {N d : ℕ}
    (L Rmat : Fin N → Matrix (Fin d) (Fin d) R) (i : Fin N) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) R :=
  Matrix.fromBlocks 0 (L i) (Rmat i) 0

/-- Top-left block entry of `PaperLib.GardenAlgebra.cliffordBlock` is `0`. -/
@[simp, grind =]
theorem cliffordBlock_inl_inl {R : Type*} [Zero R] {N d : ℕ}
    (L Rmat : Fin N → Matrix (Fin d) (Fin d) R) (i : Fin N) (r c : Fin d) :
    cliffordBlock L Rmat i (Sum.inl r) (Sum.inl c) = 0 := by
  rfl

/-- Top-right block entry of `PaperLib.GardenAlgebra.cliffordBlock` is `L i r c`. -/
@[simp, grind =]
theorem cliffordBlock_inl_inr {R : Type*} [Zero R] {N d : ℕ}
    (L Rmat : Fin N → Matrix (Fin d) (Fin d) R) (i : Fin N) (r c : Fin d) :
    cliffordBlock L Rmat i (Sum.inl r) (Sum.inr c) = L i r c := by
  rfl

/-- Bottom-left block entry of `PaperLib.GardenAlgebra.cliffordBlock` is `Rmat i r c`. -/
@[simp, grind =]
theorem cliffordBlock_inr_inl {R : Type*} [Zero R] {N d : ℕ}
    (L Rmat : Fin N → Matrix (Fin d) (Fin d) R) (i : Fin N) (r c : Fin d) :
    cliffordBlock L Rmat i (Sum.inr r) (Sum.inl c) = Rmat i r c := by
  rfl

/-- Bottom-right block entry of `PaperLib.GardenAlgebra.cliffordBlock` is `0`. -/
@[simp, grind =]
theorem cliffordBlock_inr_inr {R : Type*} [Zero R] {N d : ℕ}
    (L Rmat : Fin N → Matrix (Fin d) (Fin d) R) (i : Fin N) (r c : Fin d) :
    cliffordBlock L Rmat i (Sum.inr r) (Sum.inr c) = 0 := by
  rfl

/-- Block product formula for `PaperLib.GardenAlgebra.cliffordBlock`:
$\Gamma_i \Gamma_j = \mathrm{diag}(L_i R_j, R_i L_j)$. -/
theorem cliffordBlock_mul {R : Type*} [NonUnitalNonAssocSemiring R] {N d : ℕ}
    (L Rmat : Fin N → Matrix (Fin d) (Fin d) R) (i j : Fin N) :
    cliffordBlock L Rmat i * cliffordBlock L Rmat j =
      Matrix.fromBlocks (L i * Rmat j) 0 0 (Rmat i * L j) := by
  unfold cliffordBlock
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]

/-- Block anticommutator formula for `PaperLib.GardenAlgebra.cliffordBlock`:
$\Gamma_i \Gamma_j + \Gamma_j \Gamma_i = \mathrm{diag}(L_i R_j + L_j R_i, R_i L_j + R_j L_i)$. -/
theorem cliffordBlock_anticomm {R : Type*} [NonUnitalNonAssocSemiring R] {N d : ℕ}
    (L Rmat : Fin N → Matrix (Fin d) (Fin d) R) (i j : Fin N) :
    cliffordBlock L Rmat i * cliffordBlock L Rmat j +
        cliffordBlock L Rmat j * cliffordBlock L Rmat i =
      Matrix.fromBlocks (L i * Rmat j + L j * Rmat i) 0 0 (Rmat i * L j + Rmat j * L i) := by
  rw [cliffordBlock_mul, cliffordBlock_mul, Matrix.fromBlocks_add, add_zero]

/-- `(L, Rmat)` satisfies `IsGardenAlgebra N d L Rmat` if and only if the $2d \times 2d$ block
matrices `cliffordBlock L Rmat i` satisfy the Clifford anticommutation relations
$\Gamma_i \Gamma_j + \Gamma_j \Gamma_i = 2 \delta_{ij} I_{2d}$. -/
theorem isGardenAlgebra_iff_cliffordBlock {R : Type*} [Ring R] (N d : ℕ)
    (L Rmat : Fin N → Matrix (Fin d) (Fin d) R) :
    IsGardenAlgebra N d L Rmat ↔
      ∀ i j : Fin N,
        cliffordBlock L Rmat i * cliffordBlock L Rmat j +
          cliffordBlock L Rmat j * cliffordBlock L Rmat i =
        (if i = j then (2 : R) else 0) •
          (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) R) := by
  rw [isGardenAlgebra_iff, ← forall_and]
  refine forall_congr' fun i ↦ ?_
  rw [← forall_and]
  refine forall_congr' fun j ↦ ?_
  rw [cliffordBlock_anticomm, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
  · intro hblk
    refine ⟨?_, ?_⟩
    · ext r c
      have hrc := congrArg (fun M ↦ M (Sum.inl r) (Sum.inl c)) hblk
      simpa only [Matrix.fromBlocks_apply₁₁] using hrc
    · ext r c
      have hrc := congrArg (fun M ↦ M (Sum.inr r) (Sum.inr c)) hblk
      simpa only [Matrix.fromBlocks_apply₂₂] using hrc

/-- The standard Euclidean diagonal quadratic form $Q(x) = \sum_{i=0}^{N-1} x_i^2$ on
`Fin N → R`. -/
def diagonalQuadraticForm (R : Type*) [CommRing R] (N : ℕ) :
    QuadraticForm R (Fin N → R) :=
  QuadraticMap.weightedSumSquares R (fun _ ↦ 1)

/-- Evaluation of `PaperLib.GardenAlgebra.diagonalQuadraticForm` on `x : Fin N → R`:
$Q(x) = \sum_{i=0}^{N-1} x_i^2$. -/
theorem diagonalQuadraticForm_apply {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) :
    diagonalQuadraticForm R N x = ∑ i : Fin N, x i * x i := by
  unfold diagonalQuadraticForm
  simp

/-- Linear map sending `x : Fin N → R` to the linear combination
$\sum_{i=0}^{N-1} x_i \Gamma_i$ of $2d \times 2d$ Clifford block matrices. -/
def cliffordBlockLinearMap {R : Type*} [CommRing R] {N d : ℕ}
    (L Rmat : Fin N → Matrix (Fin d) (Fin d) R) :
    (Fin N → R) →ₗ[R] Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) R where
  toFun x := ∑ i : Fin N, x i • cliffordBlock L Rmat i
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, ← smul_assoc, Finset.smul_sum]

/-- Evaluation of `PaperLib.GardenAlgebra.cliffordBlockLinearMap` on `x : Fin N → R`. -/
theorem cliffordBlockLinearMap_apply {R : Type*} [CommRing R] {N d : ℕ}
    (L Rmat : Fin N → Matrix (Fin d) (Fin d) R) (x : Fin N → R) :
    cliffordBlockLinearMap L Rmat x = ∑ i : Fin N, x i • cliffordBlock L Rmat i := by
  rfl

private theorem sum_smul_mul_sum_smul {R : Type*} [CommRing R] {N : ℕ} {m : Type*} [Fintype m]
    (a b : Fin N → R) (A B : Fin N → Matrix m m R) :
    (∑ k : Fin N, a k • A k) * (∑ l : Fin N, b l • B l) =
      ∑ k : Fin N, ∑ l : Fin N, (a k * b l) • (A k * B l) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

private theorem sum_anticomm_pair {R : Type*} [CommRing R] {N : ℕ} {m : Type*} [Fintype m]
    [DecidableEq m] (a b : Fin N → R) (A B : Fin N → Matrix m m R)
    (hAB : ∀ k l : Fin N, A k * B l + A l * B k =
      (if k = l then (2 : R) else 0) • (1 : Matrix m m R)) :
    (∑ k : Fin N, a k • A k) * (∑ l : Fin N, b l • B l) +
        (∑ k : Fin N, b k • A k) * (∑ l : Fin N, a l • B l) =
      (∑ k : Fin N, a k * b k) • ((2 : R) • (1 : Matrix m m R)) := by
  calc
    (∑ k : Fin N, a k • A k) * (∑ l : Fin N, b l • B l) +
        (∑ k : Fin N, b k • A k) * (∑ l : Fin N, a l • B l)
      = (∑ k : Fin N, ∑ l : Fin N, (a k * b l) • (A k * B l)) +
        (∑ k : Fin N, ∑ l : Fin N, (b l * a k) • (A l * B k)) := by
          rw [sum_smul_mul_sum_smul a b A B, sum_smul_mul_sum_smul b a A B]
          congr 1
          exact (Finset.sum_comm (f := fun k l ↦ (b l * a k) • (A l * B k))).symm
    _ = ∑ k : Fin N, ∑ l : Fin N, (a k * b l) • (A k * B l + A l * B k) := by
          simp_rw [← Finset.sum_add_distrib, mul_comm (b _) (a _), ← smul_add]
    _ = ∑ k : Fin N, ∑ l : Fin N,
          (a k * b l) • ((if k = l then (2 : R) else 0) • (1 : Matrix m m R)) := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hAB k l]
    _ = ∑ k : Fin N, (a k * b k) • ((2 : R) • (1 : Matrix m m R)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_eq_single k]
          · simp
          · intro l _ hlk
            simp [hlk.symm]
          · intro hk
            exact False.elim (hk (Finset.mem_univ k))
    _ = (∑ k : Fin N, a k * b k) • ((2 : R) • (1 : Matrix m m R)) := by
          rw [Finset.sum_smul]

/-- Quadratic relation $(\sum_i x_i \Gamma_i)^2 = (\sum_i x_i^2) I_{2d}$ for a Garden algebra
over a commutative ring `R` in which multiplication by `2` is injective. -/
theorem cliffordBlockLinearMap_sq {R : Type*} [CommRing R]
    (h2 : ∀ a b : R, (2 : R) * a = (2 : R) * b → a = b)
    {N d : ℕ} {L Rmat : Fin N → Matrix (Fin d) (Fin d) R}
    (h : IsGardenAlgebra N d L Rmat) (x : Fin N → R) :
    cliffordBlockLinearMap L Rmat x * cliffordBlockLinearMap L Rmat x =
      algebraMap R (Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) R)
        (diagonalQuadraticForm R N x) := by
  have hblk := (isGardenAlgebra_iff_cliffordBlock N d L Rmat).mp h
  have hdouble := sum_anticomm_pair x x (cliffordBlock L Rmat) (cliffordBlock L Rmat) hblk
  rw [← cliffordBlockLinearMap_apply, ← diagonalQuadraticForm_apply, smul_comm] at hdouble
  rw [Algebra.algebraMap_eq_smul_one]
  ext r c
  have hrc := congrArg (fun M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) R ↦ M r c) hdouble
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← two_mul] at hrc
  exact h2 _ _ hrc

/-- Algebra homomorphism `CliffordAlgebra (diagonalQuadraticForm R N) →ₐ[R] M_{2d}(R)`
induced by a Garden algebra `(L, Rmat)` over a commutative ring `R` in which multiplication by
`2` is injective (such as `ℤ` or any ring with `Invertible (2 : R)`). -/
def cliffordAlgebraHomOfTwoCancel {R : Type*} [CommRing R]
    (h2 : ∀ a b : R, (2 : R) * a = (2 : R) * b → a = b)
    {N d : ℕ} {L Rmat : Fin N → Matrix (Fin d) (Fin d) R}
    (h : IsGardenAlgebra N d L Rmat) :
    CliffordAlgebra (diagonalQuadraticForm R N) →ₐ[R]
      Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) R :=
  CliffordAlgebra.lift (diagonalQuadraticForm R N)
    ⟨cliffordBlockLinearMap L Rmat, cliffordBlockLinearMap_sq h2 h⟩

/-- Action of `PaperLib.GardenAlgebra.cliffordAlgebraHomOfTwoCancel` on `CliffordAlgebra.ι _ x`. -/
@[simp, grind =]
theorem cliffordAlgebraHomOfTwoCancel_ι {R : Type*} [CommRing R]
    (h2 : ∀ a b : R, (2 : R) * a = (2 : R) * b → a = b)
    {N d : ℕ} {L Rmat : Fin N → Matrix (Fin d) (Fin d) R}
    (h : IsGardenAlgebra N d L Rmat) (x : Fin N → R) :
    cliffordAlgebraHomOfTwoCancel h2 h (CliffordAlgebra.ι (diagonalQuadraticForm R N) x) =
      ∑ i : Fin N, x i • cliffordBlock L Rmat i :=
  CliffordAlgebra.lift_ι_apply (cliffordBlockLinearMap L Rmat) (cliffordBlockLinearMap_sq h2 h) x

/-- Action of `PaperLib.GardenAlgebra.cliffordAlgebraHomOfTwoCancel` on the $i$-th basis generator
`Pi.single i 1`, yielding `cliffordBlock L Rmat i`. -/
theorem cliffordAlgebraHomOfTwoCancel_ι_single {R : Type*} [CommRing R]
    (h2 : ∀ a b : R, (2 : R) * a = (2 : R) * b → a = b)
    {N d : ℕ} {L Rmat : Fin N → Matrix (Fin d) (Fin d) R}
    (h : IsGardenAlgebra N d L Rmat) (i : Fin N) :
    cliffordAlgebraHomOfTwoCancel h2 h
        (CliffordAlgebra.ι (diagonalQuadraticForm R N) (Pi.single i (1 : R))) =
      cliffordBlock L Rmat i := by
  rw [cliffordAlgebraHomOfTwoCancel_ι, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Algebra homomorphism `CliffordAlgebra (diagonalQuadraticForm R N) →ₐ[R] M_{2d}(R)`
induced by a Garden algebra `(L, Rmat)` over a commutative ring `R` with `[Invertible (2 : R)]`,
sending `ι (Pi.single i 1)` to `cliffordBlock L Rmat i`. -/
def cliffordAlgebraHom {R : Type*} [CommRing R] [Invertible (2 : R)] {N d : ℕ}
    {L Rmat : Fin N → Matrix (Fin d) (Fin d) R}
    (h : IsGardenAlgebra N d L Rmat) :
    CliffordAlgebra (diagonalQuadraticForm R N) →ₐ[R]
      Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) R :=
  cliffordAlgebraHomOfTwoCancel
    (fun a b hab ↦ by simpa using congrArg (fun r ↦ ⅟(2 : R) * r) hab) h

/-- Action of `PaperLib.GardenAlgebra.cliffordAlgebraHom` on `CliffordAlgebra.ι _ x`. -/
@[simp, grind =]
theorem cliffordAlgebraHom_ι {R : Type*} [CommRing R] [Invertible (2 : R)] {N d : ℕ}
    {L Rmat : Fin N → Matrix (Fin d) (Fin d) R}
    (h : IsGardenAlgebra N d L Rmat) (x : Fin N → R) :
    cliffordAlgebraHom h (CliffordAlgebra.ι (diagonalQuadraticForm R N) x) =
      ∑ i : Fin N, x i • cliffordBlock L Rmat i :=
  cliffordAlgebraHomOfTwoCancel_ι _ h x

/-- Action of `PaperLib.GardenAlgebra.cliffordAlgebraHom` on the $i$-th basis generator `Pi.single i
1`,
yielding `cliffordBlock L Rmat i`. -/
theorem cliffordAlgebraHom_ι_single {R : Type*} [CommRing R] [Invertible (2 : R)] {N d : ℕ}
    {L Rmat : Fin N → Matrix (Fin d) (Fin d) R}
    (h : IsGardenAlgebra N d L Rmat) (i : Fin N) :
    cliffordAlgebraHom h
        (CliffordAlgebra.ι (diagonalQuadraticForm R N) (Pi.single i (1 : R))) =
      cliffordBlock L Rmat i :=
  cliffordAlgebraHomOfTwoCancel_ι_single _ h i

/-! ### 4. Negative-Definite Clifford Reduction and Radon--Hurwitz Divisibility over ℝ -/

/-- The $(N - 1)$ negative-definite Clifford generators $E_k = L_{k+1} L_0^{-1}$ for
`k : Fin (N - 1)` associated to a real matrix family `L : Fin N → Matrix (Fin d) (Fin d) ℝ`. -/
noncomputable def negCliffordGen {N d : ℕ} (L : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (k : Fin (N - 1)) : Matrix (Fin d) (Fin d) ℝ :=
  L ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ *
    (L ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le (k.val + 1)) (Nat.add_lt_of_lt_sub k.isLt)⟩)⁻¹

/-- Evaluation formula for `PaperLib.GardenAlgebra.negCliffordGen`. -/
theorem negCliffordGen_apply {N d : ℕ} (L : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (k : Fin (N - 1)) (r c : Fin d) :
    negCliffordGen L k r c =
      (L ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ *
        (L ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le (k.val + 1)) (Nat.add_lt_of_lt_sub k.isLt)⟩)⁻¹)
        r c := by
  rfl

private theorem negCliffordGen_eq {N d : ℕ} (L : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (k : Fin (N - 1)) (i₀ ik : Fin N) (hi₀ : i₀.val = 0) (hik : ik.val = k.val + 1) :
    negCliffordGen L k = L ik * (L i₀)⁻¹ := by
  have h0 : (⟨0, Nat.lt_of_le_of_lt (Nat.zero_le (k.val + 1)) (Nat.add_lt_of_lt_sub k.isLt)⟩ :
      Fin N) = i₀ := Fin.ext hi₀.symm
  have hk : (⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ : Fin N) = ik := Fin.ext hik.symm
  unfold negCliffordGen
  rw [h0, hk]

/-- Each negative-definite Clifford generator $E_k = L_{k+1} L_0^{-1}$ squares to $-I_d$. -/
theorem negCliffordGen_sq {N d : ℕ} {L Rmat : Fin N → Matrix (Fin d) (Fin d) ℝ}
    (h : IsGardenAlgebra N d L Rmat) (k : Fin (N - 1)) :
    negCliffordGen L k * negCliffordGen L k = -1 := by
  let i₀ : Fin N :=
    ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le (k.val + 1)) (Nat.add_lt_of_lt_sub k.isLt)⟩
  let ik : Fin N := ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩
  have hik0 : ik ≠ i₀ := by
    intro heq
    have hval : k.val + 1 = 0 := congrArg Fin.val heq
    omega
  have hinv0 : Rmat i₀ = (L i₀)⁻¹ := (h.right_eq_inv two_ne_zero i₀).1
  have hLR0 : L i₀ * Rmat i₀ = 1 := h.left_mul_right_eq_one two_ne_zero i₀
  have hLRk : L ik * Rmat ik = 1 := h.left_mul_right_eq_one two_ne_zero ik
  have hswap : Rmat i₀ * L ik = -(Rmat ik * L i₀) :=
    eq_neg_of_add_eq_zero_right (h.right_mul_left_anticomm hik0)
  calc
    negCliffordGen L k * negCliffordGen L k
      = (L ik * Rmat i₀) * (L ik * Rmat i₀) := by
          rw [negCliffordGen_eq L k i₀ ik rfl rfl, ← hinv0]
    _ = L ik * (Rmat i₀ * L ik) * Rmat i₀ := by simp only [mul_assoc]
    _ = L ik * (-(Rmat ik * L i₀)) * Rmat i₀ := by rw [hswap]
    _ = -((L ik * Rmat ik) * (L i₀ * Rmat i₀)) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, mul_assoc]
    _ = -1 := by rw [hLRk, hLR0, one_mul]

/-- Distinct negative-definite Clifford generators $E_j, E_k$ ($j \ne k$) anticommute:
$E_j E_k + E_k E_j = 0$. -/
theorem negCliffordGen_anticomm {N d : ℕ} {L Rmat : Fin N → Matrix (Fin d) (Fin d) ℝ}
    (h : IsGardenAlgebra N d L Rmat) {j k : Fin (N - 1)} (hjk : j ≠ k) :
    negCliffordGen L j * negCliffordGen L k + negCliffordGen L k * negCliffordGen L j = 0 := by
  let i₀ : Fin N :=
    ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le (j.val + 1)) (Nat.add_lt_of_lt_sub j.isLt)⟩
  let ij : Fin N := ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩
  let ik : Fin N := ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩
  have hij0 : ij ≠ i₀ := by
    intro heq
    have hval : j.val + 1 = 0 := congrArg Fin.val heq
    omega
  have hik0 : ik ≠ i₀ := by
    intro heq
    have hval : k.val + 1 = 0 := congrArg Fin.val heq
    omega
  have hijk : ij ≠ ik := by
    intro heq
    apply hjk
    ext
    have hval : j.val + 1 = k.val + 1 := congrArg Fin.val heq
    omega
  have hinv0 : Rmat i₀ = (L i₀)⁻¹ := (h.right_eq_inv two_ne_zero i₀).1
  have hswapj : Rmat i₀ * L ij = -(Rmat ij * L i₀) :=
    eq_neg_of_add_eq_zero_right (h.right_mul_left_anticomm hij0)
  have hswapk : Rmat i₀ * L ik = -(Rmat ik * L i₀) :=
    eq_neg_of_add_eq_zero_right (h.right_mul_left_anticomm hik0)
  have hantiLR : L ij * Rmat ik + L ik * Rmat ij = 0 := h.left_mul_right_anticomm hijk
  calc
    negCliffordGen L j * negCliffordGen L k + negCliffordGen L k * negCliffordGen L j
      = (L ij * Rmat i₀) * (L ik * Rmat i₀) + (L ik * Rmat i₀) * (L ij * Rmat i₀) := by
          rw [negCliffordGen_eq L j i₀ ij rfl rfl, negCliffordGen_eq L k i₀ ik rfl rfl, ← hinv0]
    _ = L ij * (Rmat i₀ * L ik) * Rmat i₀ + L ik * (Rmat i₀ * L ij) * Rmat i₀ := by
          simp only [mul_assoc]
    _ = L ij * (-(Rmat ik * L i₀)) * Rmat i₀ + L ik * (-(Rmat ij * L i₀)) * Rmat i₀ := by
          rw [hswapk, hswapj]
    _ = -((L ij * Rmat ik + L ik * Rmat ij) * (L i₀ * Rmat i₀)) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, add_mul, mul_assoc, neg_add]
    _ = 0 := by rw [hantiLR, Matrix.zero_mul, neg_zero]

@[ext]
private structure AlgMatrixCarrier {K : Type*} [Ring K] [Algebra ℝ K] {d : ℕ}
    (_φ : K →ₐ[ℝ] Matrix (Fin d) (Fin d) ℝ) where
  toVec : Fin d → ℝ

private instance {K : Type*} [Ring K] [Algebra ℝ K] {d : ℕ}
    {φ : K →ₐ[ℝ] Matrix (Fin d) (Fin d) ℝ} : Zero (AlgMatrixCarrier φ) := ⟨⟨0⟩⟩

private instance {K : Type*} [Ring K] [Algebra ℝ K] {d : ℕ}
    {φ : K →ₐ[ℝ] Matrix (Fin d) (Fin d) ℝ} : Add (AlgMatrixCarrier φ) :=
  ⟨fun v w ↦ ⟨v.toVec + w.toVec⟩⟩

private instance {K : Type*} [Ring K] [Algebra ℝ K] {d : ℕ}
    {φ : K →ₐ[ℝ] Matrix (Fin d) (Fin d) ℝ} : Neg (AlgMatrixCarrier φ) :=
  ⟨fun v ↦ ⟨-v.toVec⟩⟩

private instance {K : Type*} [Ring K] [Algebra ℝ K] {d : ℕ}
    {φ : K →ₐ[ℝ] Matrix (Fin d) (Fin d) ℝ} : Sub (AlgMatrixCarrier φ) :=
  ⟨fun v w ↦ ⟨v.toVec - w.toVec⟩⟩

private instance {K : Type*} [Ring K] [Algebra ℝ K] {d : ℕ}
    {φ : K →ₐ[ℝ] Matrix (Fin d) (Fin d) ℝ} : SMul ℕ (AlgMatrixCarrier φ) :=
  ⟨fun n v ↦ ⟨n • v.toVec⟩⟩

private instance {K : Type*} [Ring K] [Algebra ℝ K] {d : ℕ}
    {φ : K →ₐ[ℝ] Matrix (Fin d) (Fin d) ℝ} : SMul ℤ (AlgMatrixCarrier φ) :=
  ⟨fun z v ↦ ⟨z • v.toVec⟩⟩

private instance {K : Type*} [Ring K] [Algebra ℝ K] {d : ℕ}
    {φ : K →ₐ[ℝ] Matrix (Fin d) (Fin d) ℝ} : SMul ℝ (AlgMatrixCarrier φ) :=
  ⟨fun r v ↦ ⟨r • v.toVec⟩⟩

private instance {K : Type*} [Ring K] [Algebra ℝ K] {d : ℕ}
    {φ : K →ₐ[ℝ] Matrix (Fin d) (Fin d) ℝ} :
    AddCommGroup (AlgMatrixCarrier φ) :=
  Function.Injective.addCommGroup AlgMatrixCarrier.toVec (fun _ _ h ↦ AlgMatrixCarrier.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private instance {K : Type*} [Ring K] [Algebra ℝ K] {d : ℕ}
    {φ : K →ₐ[ℝ] Matrix (Fin d) (Fin d) ℝ} :
    Module ℝ (AlgMatrixCarrier φ) :=
  Function.Injective.module ℝ ⟨⟨AlgMatrixCarrier.toVec, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ AlgMatrixCarrier.ext h) (fun _ _ ↦ rfl)

private def algMatrixSMul {K : Type*} [Ring K] [Algebra ℝ K] {d : ℕ}
    (φ : K →ₐ[ℝ] Matrix (Fin d) (Fin d) ℝ) (k : K) (v : AlgMatrixCarrier φ) :
    AlgMatrixCarrier φ :=
  ⟨φ k *ᵥ v.toVec⟩

@[instance_reducible]
private def algMatrixCarrierModule {K : Type*} [Ring K] [Algebra ℝ K] {d : ℕ}
    (φ : K →ₐ[ℝ] Matrix (Fin d) (Fin d) ℝ) :
    Module K (AlgMatrixCarrier φ) where
  smul := algMatrixSMul φ
  one_smul v := by
    ext i
    change (φ 1 *ᵥ v.toVec) i = v.toVec i
    rw [map_one, Matrix.one_mulVec]
  mul_smul k₁ k₂ v := by
    ext i
    change (φ (k₁ * k₂) *ᵥ v.toVec) i = (φ k₁ *ᵥ (φ k₂ *ᵥ v.toVec)) i
    rw [map_mul, Matrix.mulVec_mulVec]
  smul_zero k := by
    ext i
    change (φ k *ᵥ 0) i = 0
    simp
  smul_add k v w := by
    ext i
    change (φ k *ᵥ (v.toVec + w.toVec)) i = (φ k *ᵥ v.toVec) i + (φ k *ᵥ w.toVec) i
    rw [Matrix.mulVec_add, Pi.add_apply]
  add_smul k₁ k₂ v := by
    ext i
    change (φ (k₁ + k₂) *ᵥ v.toVec) i = (φ k₁ *ᵥ v.toVec) i + (φ k₂ *ᵥ v.toVec) i
    rw [map_add, Matrix.add_mulVec, Pi.add_apply]
  zero_smul v := by
    ext i
    change (φ 0 *ᵥ v.toVec) i = 0
    rw [map_zero, Matrix.zero_mulVec, Pi.zero_apply]

private def algMatrixCarrierLinearEquiv {K : Type*} [Ring K] [Algebra ℝ K] {d : ℕ}
    (φ : K →ₐ[ℝ] Matrix (Fin d) (Fin d) ℝ) :
    AlgMatrixCarrier φ ≃ₗ[ℝ] (Fin d → ℝ) where
  toFun v := v.toVec
  invFun v := ⟨v⟩
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

private theorem finrank_dvd_of_algHom {K : Type*} [DivisionRing K] [Algebra ℝ K] {d : ℕ}
    (φ : K →ₐ[ℝ] Matrix (Fin d) (Fin d) ℝ) :
    Module.finrank ℝ K ∣ d := by
  let modK : Module K (AlgMatrixCarrier φ) := algMatrixCarrierModule φ
  have htowerInst : IsScalarTower ℝ K (AlgMatrixCarrier φ) :=
    { smul_assoc := fun r k v ↦ by
        ext i
        change (φ (r • k) *ᵥ v.toVec) i = r • (φ k *ᵥ v.toVec) i
        rw [map_smul, Matrix.smul_mulVec]
        rfl }
  have htower : Module.finrank ℝ K * Module.finrank K (AlgMatrixCarrier φ) =
      Module.finrank ℝ (AlgMatrixCarrier φ) :=
    Module.finrank_mul_finrank ℝ K (AlgMatrixCarrier φ)
  have hreal : Module.finrank ℝ (AlgMatrixCarrier φ) = d := by
    rw [(algMatrixCarrierLinearEquiv φ).finrank_eq, Module.finrank_pi, Fintype.card_fin]
  rw [hreal] at htower
  exact Dvd.intro (Module.finrank K (AlgMatrixCarrier φ)) htower

private def complexMatrixHom {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) (hJ : J * J = -1) :
    ℂ →ₐ[ℝ] Matrix (Fin d) (Fin d) ℝ where
  toFun z := z.re • (1 : Matrix (Fin d) (Fin d) ℝ) + z.im • J
  map_one' := by simp
  map_mul' z w := by
    rw [Complex.mul_re, Complex.mul_im]
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul, mul_one,
      hJ, smul_neg, sub_smul, add_smul, mul_comm w.re, mul_comm w.im]
    abel
  map_zero' := by simp
  map_add' z w := by
    simp only [Complex.add_re, Complex.add_im, add_smul]
    abel
  commutes' r := by simp [Algebra.algebraMap_eq_smul_one]

/-- For `2 ≤ N`, every real $(N, d)$ Garden algebra satisfies `2 ∣ d`, via the complex module
structure on `Fin d → ℝ` induced by `negCliffordGen L ⟨0, _⟩`. -/
theorem even_dim_of_isGardenAlgebra {N d : ℕ} (hN : 2 ≤ N)
    {L Rmat : Fin N → Matrix (Fin d) (Fin d) ℝ}
    (h : IsGardenAlgebra N d L Rmat) : 2 ∣ d := by
  let k₀ : Fin (N - 1) := ⟨0, by omega⟩
  have hdvd :=
    finrank_dvd_of_algHom (complexMatrixHom (negCliffordGen L k₀) (negCliffordGen_sq h k₀))
  rwa [Complex.finrank_real_complex] at hdvd

private noncomputable def quatMatrixBasis {N d : ℕ} (hN : 3 ≤ N)
    {L Rmat : Fin N → Matrix (Fin d) (Fin d) ℝ}
    (h : IsGardenAlgebra N d L Rmat) :
    QuaternionAlgebra.Basis (Matrix (Fin d) (Fin d) ℝ) (-1 : ℝ) 0 (-1) where
  i := negCliffordGen L ⟨0, by omega⟩
  j := negCliffordGen L ⟨1, by omega⟩
  k := negCliffordGen L ⟨0, by omega⟩ * negCliffordGen L ⟨1, by omega⟩
  i_mul_i := by
    rw [negCliffordGen_sq h ⟨0, by omega⟩]
    simp
  j_mul_j := by
    rw [negCliffordGen_sq h ⟨1, by omega⟩]
    simp
  i_mul_j := by rfl
  j_mul_i := by
    have hne : (⟨0, by omega⟩ : Fin (N - 1)) ≠ ⟨1, by omega⟩ := by
      intro heq
      have hval : (0 : ℕ) = 1 := congrArg Fin.val heq
      omega
    rw [zero_smul, zero_sub]
    exact eq_neg_of_add_eq_zero_right (negCliffordGen_anticomm h hne)

private def quaternionLinearEquivTuple : Quaternion ℝ ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun q := ![q.re, q.imI, q.imJ, q.imK]
  invFun v := ⟨v 0, v 1, v 2, v 3⟩
  left_inv q := by ext <;> rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl
  map_add' q₁ q₂ := by
    ext i
    fin_cases i <;> simp
  map_smul' r q := by
    ext i
    fin_cases i <;> simp

/-- For `3 ≤ N` (in particular `N = 4`), every real $(N, d)$ Garden algebra satisfies `4 ∣ d`,
via the left `Quaternion ℝ`-module structure on `Fin d → ℝ` induced by `negCliffordGen L ⟨0, _⟩`
and `negCliffordGen L ⟨1, _⟩`. -/
theorem four_dvd_dim_of_isGardenAlgebra {N d : ℕ} (hN : 3 ≤ N)
    {L Rmat : Fin N → Matrix (Fin d) (Fin d) ℝ}
    (h : IsGardenAlgebra N d L Rmat) : 4 ∣ d := by
  have hdvd := finrank_dvd_of_algHom (quatMatrixBasis hN h).liftHom
  have hquat : Module.finrank ℝ (Quaternion ℝ) = 4 := by
    rw [quaternionLinearEquivTuple.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  rwa [hquat] at hdvd

/-- Minimal $(1, 1)$ Garden algebra realization over `ℝ`. -/
theorem exists_isGardenAlgebra_one_one :
    ∃ L Rmat : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ, IsGardenAlgebra 1 1 L Rmat := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, (isGardenAlgebra_iff_left_mul_right two_ne_zero 1 1 _ _).mpr
    fun i j ↦ ?_⟩
  obtain rfl : i = j := Subsingleton.elim i j
  simp [two_smul]

/-- Minimal $(2, 2)$ Garden algebra realization over `ℝ`. -/
theorem exists_isGardenAlgebra_two_two :
    ∃ L Rmat : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ, IsGardenAlgebra 2 2 L Rmat := by
  let L : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![1, !![0, -1; 1, 0]]
  let Rmat : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![1, !![0, 1; -1, 0]]
  refine ⟨L, Rmat, (isGardenAlgebra_iff_left_mul_right two_ne_zero 2 2 L Rmat).mpr fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [L, Rmat] <;> norm_num

private noncomputable def quatLeftMulAlgHom :
    Quaternion ℝ →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ :=
  (LinearMap.toMatrixAlgEquiv' (R := ℝ) (n := Fin 4)).toAlgHom.comp
    ((quaternionLinearEquivTuple.conjAlgEquiv ℝ).toAlgHom.comp
      (Algebra.lmul ℝ (Quaternion ℝ)))

/-- Minimal $(4, 4)$ Garden algebra realization over `ℝ`, constructed via left multiplication by
the standard basis $(1, i, j, k)$ of `Quaternion ℝ` and their conjugates. -/
theorem exists_isGardenAlgebra_four_four :
    ∃ L Rmat : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ, IsGardenAlgebra 4 4 L Rmat := by
  let q : Fin 4 → Quaternion ℝ := ![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]
  let qConj : Fin 4 → Quaternion ℝ := ![1, -⟨0, 1, 0, 0⟩, -⟨0, 0, 1, 0⟩, -⟨0, 0, 0, 1⟩]
  let L : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ := fun i ↦ quatLeftMulAlgHom (q i)
  let Rmat : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ := fun i ↦ quatLeftMulAlgHom (qConj i)
  refine ⟨L, Rmat, (isGardenAlgebra_iff_left_mul_right two_ne_zero 4 4 L Rmat).mpr fun i j ↦ ?_⟩
  have hq : q i * qConj j + q j * qConj i =
      (if i = j then (2 : ℝ) else 0) • (1 : Quaternion ℝ) := by
    fin_cases i <;> fin_cases j <;> ext <;> simp [q, qConj] <;> norm_num
  calc
    L i * Rmat j + L j * Rmat i
      = quatLeftMulAlgHom (q i * qConj j + q j * qConj i) := by
          simp only [L, Rmat, map_add, map_mul]
    _ = quatLeftMulAlgHom ((if i = j then (2 : ℝ) else 0) • (1 : Quaternion ℝ)) := by
          rw [hq]
    _ = (if i = j then (2 : ℝ) else 0) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
          rw [map_smul, map_one]

/-- No $(2, 1)$ Garden algebra exists over `ℝ`, since $2 \nmid 1$. -/
theorem not_exists_isGardenAlgebra_two_one :
    ¬ ∃ L Rmat : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ, IsGardenAlgebra 2 1 L Rmat := by
  rintro ⟨L, Rmat, h⟩
  have hdvd : 2 ∣ 1 := even_dim_of_isGardenAlgebra (by omega) h
  omega

/-- No $(4, 2)$ Garden algebra exists over `ℝ`, since $4 \nmid 2$. -/
theorem not_exists_isGardenAlgebra_four_two :
    ¬ ∃ L Rmat : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ, IsGardenAlgebra 4 2 L Rmat := by
  rintro ⟨L, Rmat, h⟩
  have hdvd : 4 ∣ 2 := four_dvd_dim_of_isGardenAlgebra (by omega) h
  omega

/-! ### 5. Continuous Symmetries and the Frobenius-Squared Optimization Variety over ℝ -/

/-- Basis-change invariance of `PaperLib.GardenAlgebra.IsGardenAlgebra`: for any invertible matrices
`U V : Matrix (Fin d) (Fin d) R`, the conjugated pair
`(fun i ↦ U * L i * V⁻¹)` and `(fun i ↦ V * Rmat i * U⁻¹)` is again a Garden algebra. -/
theorem IsGardenAlgebra.conj {R : Type*} [CommRing R] {N d : ℕ}
    {L Rmat : Fin N → Matrix (Fin d) (Fin d) R}
    (h : IsGardenAlgebra N d L Rmat) {U V : Matrix (Fin d) (Fin d) R}
    (hU : IsUnit U) (hV : IsUnit V) :
    IsGardenAlgebra N d (fun i ↦ U * L i * V⁻¹) (fun i ↦ V * Rmat i * U⁻¹) := by
  have hUdet : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hVdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  have hUU : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hUdet
  have hUiU : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hUdet
  have hVV : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V hVdet
  have hViV : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hVdet
  rw [isGardenAlgebra_iff]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · calc
      (U * L i * V⁻¹) * (V * Rmat j * U⁻¹) + (U * L j * V⁻¹) * (V * Rmat i * U⁻¹)
        = U * L i * (V⁻¹ * V) * Rmat j * U⁻¹ + U * L j * (V⁻¹ * V) * Rmat i * U⁻¹ := by
            simp only [mul_assoc]
      _ = U * (L i * Rmat j + L j * Rmat i) * U⁻¹ := by
            rw [hViV]
            simp only [mul_one, mul_add, add_mul, mul_assoc]
      _ = U * ((if i = j then (2 : R) else 0) • (1 : Matrix (Fin d) (Fin d) R)) * U⁻¹ := by
            rw [h.left_mul_right i j]
      _ = (if i = j then (2 : R) else 0) • (1 : Matrix (Fin d) (Fin d) R) := by
            rw [Matrix.mul_smul, Matrix.smul_mul, mul_one, hUU]
  · calc
      (V * Rmat i * U⁻¹) * (U * L j * V⁻¹) + (V * Rmat j * U⁻¹) * (U * L i * V⁻¹)
        = V * Rmat i * (U⁻¹ * U) * L j * V⁻¹ + V * Rmat j * (U⁻¹ * U) * L i * V⁻¹ := by
            simp only [mul_assoc]
      _ = V * (Rmat i * L j + Rmat j * L i) * V⁻¹ := by
            rw [hUiU]
            simp only [mul_one, mul_add, add_mul, mul_assoc]
      _ = V * ((if i = j then (2 : R) else 0) • (1 : Matrix (Fin d) (Fin d) R)) * V⁻¹ := by
            rw [h.right_mul_left i j]
      _ = (if i = j then (2 : R) else 0) • (1 : Matrix (Fin d) (Fin d) R) := by
            rw [Matrix.mul_smul, Matrix.smul_mul, mul_one, hVV]

private theorem orthTransform_entry {R : Type*} [CommRing R] {N d : ℕ}
    {A B : Fin N → Matrix (Fin d) (Fin d) R}
    (hAB : ∀ k l : Fin N, A k * B l + A l * B k =
      (if k = l then (2 : R) else 0) • (1 : Matrix (Fin d) (Fin d) R))
    {O : Matrix (Fin N) (Fin N) R} (hO : O * Oᵀ = 1) (i j : Fin N) :
    (∑ k : Fin N, O i k • A k) * (∑ l : Fin N, O j l • B l) +
        (∑ k : Fin N, O j k • A k) * (∑ l : Fin N, O i l • B l) =
      (if i = j then (2 : R) else 0) • (1 : Matrix (Fin d) (Fin d) R) := by
  have hO_entry : (∑ k : Fin N, O i k * O j k) = if i = j then (1 : R) else 0 := by
    have hij := congrArg (fun M : Matrix (Fin N) (Fin N) R ↦ M i j) hO
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hij
  rw [sum_anticomm_pair (O i) (O j) A B hAB, hO_entry]
  split_ifs <;> simp

/-- Orthogonal supercharge-rotation invariance of `PaperLib.GardenAlgebra.IsGardenAlgebra`: for any
matrix
`O : Matrix (Fin N) (Fin N) R` with `O * Oᵀ = 1`, the rotated families
`(fun i ↦ ∑ k, O i k • L k)` and `(fun i ↦ ∑ k, O i k • Rmat k)` form a Garden algebra. -/
theorem IsGardenAlgebra.orthTransform {R : Type*} [CommRing R] {N d : ℕ}
    {L Rmat : Fin N → Matrix (Fin d) (Fin d) R}
    (h : IsGardenAlgebra N d L Rmat) {O : Matrix (Fin N) (Fin N) R}
    (hO : O * Oᵀ = 1) :
    IsGardenAlgebra N d (fun i ↦ ∑ k, O i k • L k) (fun i ↦ ∑ k, O i k • Rmat k) :=
  ⟨orthTransform_entry h.left_mul_right hO, orthTransform_entry h.right_mul_left hO⟩

/-- Squared Frobenius norm $\sum_{r, c} A_{rc}^2$ of a real $d \times d$ matrix `A`. -/
def frobeniusSq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ r : Fin d, ∑ c : Fin d, (A r c) ^ 2

/-- `PaperLib.GardenAlgebra.frobeniusSq` vanishes at the zero matrix. -/
@[simp, grind =]
theorem frobeniusSq_zero (d : ℕ) :
    frobeniusSq (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  unfold frobeniusSq
  simp

/-- `PaperLib.GardenAlgebra.frobeniusSq` is invariant under negation. -/
@[simp, grind =]
theorem frobeniusSq_neg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusSq (-A) = frobeniusSq A := by
  unfold frobeniusSq
  simp

/-- Nonnegativity of `PaperLib.GardenAlgebra.frobeniusSq`. -/
theorem frobeniusSq_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ frobeniusSq A := by
  unfold frobeniusSq
  exact Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun c _ ↦ sq_nonneg (A r c)

/-- `frobeniusSq A = 0` if and only if `A = 0`. -/
theorem frobeniusSq_eq_zero_iff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusSq A = 0 ↔ A = 0 := by
  unfold frobeniusSq
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun r _ ↦ Finset.sum_nonneg fun c _ ↦ sq_nonneg (A r c))]
  simp only [Finset.sum_eq_zero_iff_of_nonneg (fun c _ ↦ sq_nonneg (A _ c)), sq_eq_zero_iff,
    Finset.mem_univ, forall_true_left]
  exact ⟨fun h ↦ Matrix.ext h, fun h r c ↦ by rw [h, Matrix.zero_apply]⟩

/-- Frobenius-squared optimization cost function for $(N, d)$ real Garden algebras:
$$\mathcal{C}(L, R) = \sum_{i, j} \|L_i R_j + L_j R_i - 2 \delta_{ij} I_d\|_F^2
  + \sum_{i, j} \|R_i L_j + R_j L_i - 2 \delta_{ij} I_d\|_F^2.$$ -/
def gardenCost (N d : ℕ) (L Rmat : Fin N → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (∑ i : Fin N, ∑ j : Fin N,
    frobeniusSq (L i * Rmat j + L j * Rmat i -
      (if i = j then (2 : ℝ) else 0) • (1 : Matrix (Fin d) (Fin d) ℝ))) +
  (∑ i : Fin N, ∑ j : Fin N,
    frobeniusSq (Rmat i * L j + Rmat j * L i -
      (if i = j then (2 : ℝ) else 0) • (1 : Matrix (Fin d) (Fin d) ℝ)))

/-- Nonnegativity of `PaperLib.GardenAlgebra.gardenCost`: `0 ≤ gardenCost N d L Rmat`. -/
theorem gardenCost_nonneg (N d : ℕ) (L Rmat : Fin N → Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ gardenCost N d L Rmat := by
  unfold gardenCost
  refine add_nonneg ?_ ?_ <;>
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ frobeniusSq_nonneg _

/-- Zero-locus characterization: `gardenCost N d L Rmat = 0` if and only if
`IsGardenAlgebra N d L Rmat`. -/
theorem gardenCost_eq_zero_iff (N d : ℕ) (L Rmat : Fin N → Matrix (Fin d) (Fin d) ℝ) :
    gardenCost N d L Rmat = 0 ↔ IsGardenAlgebra N d L Rmat := by
  unfold gardenCost
  rw [isGardenAlgebra_iff, add_eq_zero_iff_of_nonneg
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ frobeniusSq_nonneg _)
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ frobeniusSq_nonneg _)]
  simp_rw [Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ frobeniusSq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ frobeniusSq_nonneg _),
    frobeniusSq_eq_zero_iff, sub_eq_zero, Finset.mem_univ, forall_true_left]

/-- Simplification of `PaperLib.GardenAlgebra.gardenCost` on a Garden algebra realization. -/
theorem gardenCost_eq_zero_of_isGardenAlgebra {N d : ℕ}
    {L Rmat : Fin N → Matrix (Fin d) (Fin d) ℝ}
    (h : IsGardenAlgebra N d L Rmat) :
    gardenCost N d L Rmat = 0 :=
  (gardenCost_eq_zero_iff N d L Rmat).mpr h

/-- Global-minimum characterization: whenever at least one $(N, d)$ real Garden algebra exists,
`(L, Rmat)` satisfies `IsGardenAlgebra N d L Rmat` if and only if it is a global minimizer of
`gardenCost N d` on `Set.univ`. -/
theorem isGardenAlgebra_iff_isMinOn_gardenCost {N d : ℕ}
    (hne : ∃ L₀ R₀ : Fin N → Matrix (Fin d) (Fin d) ℝ, IsGardenAlgebra N d L₀ R₀)
    (L Rmat : Fin N → Matrix (Fin d) (Fin d) ℝ) :
    IsGardenAlgebra N d L Rmat ↔
      IsMinOn (fun p : (Fin N → Matrix (Fin d) (Fin d) ℝ) ×
        (Fin N → Matrix (Fin d) (Fin d) ℝ) ↦ gardenCost N d p.1 p.2)
        Set.univ (L, Rmat) := by
  constructor
  · intro h
    rw [isMinOn_univ_iff]
    intro p
    rw [gardenCost_eq_zero_of_isGardenAlgebra h]
    exact gardenCost_nonneg N d p.1 p.2
  · intro hmin
    obtain ⟨L₀, R₀, h₀⟩ := hne
    have hle : gardenCost N d L Rmat ≤ gardenCost N d L₀ R₀ :=
      isMinOn_univ_iff.mp hmin (L₀, R₀)
    rw [gardenCost_eq_zero_of_isGardenAlgebra h₀] at hle
    exact (gardenCost_eq_zero_iff N d L Rmat).mp
      (le_antisymm hle (gardenCost_nonneg N d L Rmat))

/-- Specialization of `PaperLib.GardenAlgebra.isGardenAlgebra_iff_isMinOn_gardenCost` to $(N, d) =
(4, 4)$,
where realizations unconditionally exist. -/
theorem isGardenAlgebra_four_four_iff_isMinOn_gardenCost
    (L Rmat : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) :
    IsGardenAlgebra 4 4 L Rmat ↔
      IsMinOn (fun p : (Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) ×
        (Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) ↦ gardenCost 4 4 p.1 p.2)
        Set.univ (L, Rmat) :=
  isGardenAlgebra_iff_isMinOn_gardenCost exists_isGardenAlgebra_four_four L Rmat

/-- The Garden algebra variety $\mathcal{V}_{N, d}(R)$ of all matrix pairs $(L, R)$ satisfying
`IsGardenAlgebra N d L R`. -/
def gardenVariety (R : Type*) [Ring R] (N d : ℕ) :
    Set ((Fin N → Matrix (Fin d) (Fin d) R) × (Fin N → Matrix (Fin d) (Fin d) R)) :=
  { p | IsGardenAlgebra N d p.1 p.2 }

/-- Membership characterization for `PaperLib.GardenAlgebra.gardenVariety`. -/
@[simp, grind =]
theorem mem_gardenVariety_iff {R : Type*} [Ring R] {N d : ℕ}
    (p : (Fin N → Matrix (Fin d) (Fin d) R) × (Fin N → Matrix (Fin d) (Fin d) R)) :
    p ∈ gardenVariety R N d ↔ IsGardenAlgebra N d p.1 p.2 :=
  Iff.rfl

/-- Membership in `gardenVariety ℝ N d` is equivalent to vanishing of `gardenCost N d`. -/
theorem mem_gardenVariety_iff_gardenCost_eq_zero {N d : ℕ}
    (p : (Fin N → Matrix (Fin d) (Fin d) ℝ) × (Fin N → Matrix (Fin d) (Fin d) ℝ)) :
    p ∈ gardenVariety ℝ N d ↔ gardenCost N d p.1 p.2 = 0 := by
  rw [mem_gardenVariety_iff, gardenCost_eq_zero_iff]

/-- Whenever `gardenVariety ℝ N d` is nonempty, membership in `gardenVariety ℝ N d` is equivalent
to globally minimizing `gardenCost N d`. -/
theorem mem_gardenVariety_iff_isMinOn_gardenCost {N d : ℕ}
    (hne : (gardenVariety ℝ N d).Nonempty)
    (p : (Fin N → Matrix (Fin d) (Fin d) ℝ) × (Fin N → Matrix (Fin d) (Fin d) ℝ)) :
    p ∈ gardenVariety ℝ N d ↔
      IsMinOn (fun q : (Fin N → Matrix (Fin d) (Fin d) ℝ) ×
        (Fin N → Matrix (Fin d) (Fin d) ℝ) ↦ gardenCost N d q.1 q.2)
        Set.univ p := by
  obtain ⟨⟨L₀, R₀⟩, h₀⟩ := hne
  exact isGardenAlgebra_iff_isMinOn_gardenCost ⟨L₀, R₀, h₀⟩ p.1 p.2

/-- Nonemptiness of the $(4, 4)$ real Garden algebra variety. -/
theorem gardenVariety_nonempty_four_four : (gardenVariety ℝ 4 4).Nonempty := by
  obtain ⟨L, Rmat, h⟩ := exists_isGardenAlgebra_four_four
  exact ⟨(L, Rmat), h⟩

/-- Emptiness of the $(2, 1)$ real Garden algebra variety. -/
theorem gardenVariety_eq_empty_two_one : gardenVariety ℝ 2 1 = ∅ := by
  ext ⟨L, Rmat⟩
  simp only [mem_gardenVariety_iff, Set.mem_empty_iff_false, iff_false]
  intro h
  exact not_exists_isGardenAlgebra_two_one ⟨L, Rmat, h⟩

/-- Emptiness of the $(4, 2)$ real Garden algebra variety. -/
theorem gardenVariety_eq_empty_four_two : gardenVariety ℝ 4 2 = ∅ := by
  ext ⟨L, Rmat⟩
  simp only [mem_gardenVariety_iff, Set.mem_empty_iff_false, iff_false]
  intro h
  exact not_exists_isGardenAlgebra_four_two ⟨L, Rmat, h⟩

end PaperLib.GardenAlgebra
