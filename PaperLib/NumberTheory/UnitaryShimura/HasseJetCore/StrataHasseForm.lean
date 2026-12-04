module

public import PaperLib.NumberTheory.UnitaryShimura.HasseJetCore.JacobiDifferential
public import PaperLib.NumberTheory.UnitaryShimura.VerschiebungRankCore.SemilinearMatrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# Block Schur Complements, Strata Hasse Series, and Semilinear Gauge Covariance

Algebraic and formal power-series theory of block Schur-complement Hasse invariants along
partial-rank Verschiebung strata of PEL and unitary Barsotti--Tate deformation spaces
(J.-P. Serre and J. Tate 1968, *Ann. of Math.* (2) 88, pp. 492--517, N. M. Katz 1973, Springer
Lecture Notes in Mathematics 350, pp. 69--190, W. Goldring and J.-S. Koskivirta 2019,
*Invent. Math.* 217, pp. 887--984):

1. **Block Schur complements and LDU determinant factorization** (`schurComplement`,
   `lowerSchurElim`, `upperSchurElim`, `det_fromBlocks_eq_mul_schurComplement`,
   `det_fromBlocks_of_isUnit_det`, `schurComplement_unipotent_invariance`,
   `map_nonsing_inv_of_isUnit_det`, `map_schurComplement_of_isUnit_det`): unconditional block
   elimination over arbitrary commutative rings whenever `IsUnit A.det`, proving
   `(Matrix.fromBlocks A B C D).det = A.det * (D - C * A⁻¹ * B).det`, invariance under unipotent
   block shearings, and naturality under ring homomorphisms.
2. **Formal Serre--Tate block deformations and strata Hasse series**
   (`isUnit_iff_isUnit_originEval`, `isUnit_det_iff_isUnit_det_originEvalMatrix`,
   `originEvalMatrix_inv_of_isUnit_originEval`, `strataSchurMatrix`, `strataHasseSeries`,
   `IsAnchoredStrataBlock`, `det_fromBlocks_eq_mul_strataHasseSeries`): lifting anchor
   invertibility from the special fiber $X = 0$ via `MvPowerSeries.isUnit_iff_constantCoeff`,
   defining the strata Schur matrix and strata Hasse series along partial-rank loci where
   `originEvalMatrix (strataSchurMatrix A B C D) = 0`.
3. **Characteristic-$p$ Frobenius-semilinear Levi and parabolic gauge covariance**
   (`instCharPMvPowerSeries`, `leviFrobGauge`, `schurComplement_leviFrobGauge`,
   `strataSchurMatrix_leviFrobGauge`, `strataHasseSeries_leviFrobGauge`,
   `strataHasseSeries_verschiebungConj_levi`, `originEval_serreTateDeriv_strataHasseSeries_levi`,
   `strataHasseSeries_verschiebungConj_upperParabolic`): transformation of `strataSchurMatrix` and
   `strataHasseSeries` by exact determinant characters $(\det P_2)^p (\det Q_2)^{-1}$ and
   $(\det P_2)^{p - 1}$ under Frobenius-twisted block-Levi and block-parabolic gauges, establishing
   gauge covariance of the vanishing ideal and first-order Serre--Tate jet on the stratum.
4. **First-order Serre--Tate Schur differential and corank-$1$ Katz--Goldring--Koskivirta formula**
   (`serreTateMatrixDeriv_inv_of_isUnit_originEval`, `serreTateMatrixJet_strataSchurMatrix`,
   `originEval_serreTateDeriv_det_fromBlocks_of_strata`,
   `originEval_serreTateDeriv_det_fromBlocks_unique`,
   `originEval_serreTateDeriv_det_fromBlocks_unit`,
   `originEval_serreTateDeriv_det_fromBlocks_fin_one`): explicit origin jet of $D - C A^{-1} B$
   and corank-$1$ expansion of $\mathrm{ev}_0(D_i(\det(\mathrm{fromBlocks}\,A\,B\,C\,D)))$.
5. **Unconditional partial-rank strata witnesses** (`unitNondiagStrataWitness_anchored`,
   `sig21PicardStrataWitness_anchored`): concrete non-diagonal unitary Serre--Tate block families
   over $\mathbb{Z}/p\mathbb{Z}$ inhabiting `IsAnchoredStrataBlock` with unit linear Hasse jet.

## Main declarations

* `NumberTheory.UnitaryShimura.HasseJetTransversality.schurComplement`,
  `NumberTheory.UnitaryShimura.HasseJetTransversality.det_fromBlocks_eq_mul_schurComplement`,
  `NumberTheory.UnitaryShimura.HasseJetTransversality.det_fromBlocks_of_isUnit_det`
* `NumberTheory.UnitaryShimura.HasseJetTransversality.strataSchurMatrix`,
  `NumberTheory.UnitaryShimura.HasseJetTransversality.strataHasseSeries`,
  `NumberTheory.UnitaryShimura.HasseJetTransversality.IsAnchoredStrataBlock`,
  `NumberTheory.UnitaryShimura.HasseJetTransversality.det_fromBlocks_eq_mul_strataHasseSeries`
* `NumberTheory.UnitaryShimura.HasseJetTransversality.leviFrobGauge`,
  `NumberTheory.UnitaryShimura.HasseJetTransversality.strataSchurMatrix_leviFrobGauge`,
  `NumberTheory.UnitaryShimura.HasseJetTransversality.strataHasseSeries_leviFrobGauge`
* `NumberTheory.UnitaryShimura.HasseJetTransversality.serreTateMatrixJet_strataSchurMatrix`,
  `NumberTheory.UnitaryShimura.HasseJetTransversality.originEval_serreTateDeriv_det_fromBlocks_unit`
-/

@[expose] public section

namespace NumberTheory.UnitaryShimura.HasseJetTransversality

open Finset Finsupp Matrix MvPowerSeries
open NumberTheory.UnitaryShimura.VerschiebungRankLocus

/-! ### Part 1: Block Schur Complements, LDU Elimination, and Nonsingular Inverse Naturality -/

section BlockSchurComplement

/-- The lower-right algebraic Schur complement $D - C A^{-1} B \in M_k(R)$ associated to blocks
$A \in M_m(R)$, $B \in M_{m \times k}(R)$, $C \in M_{k \times m}(R)$, and $D \in M_k(R)$ over a
commutative ring $R$. -/
noncomputable def schurComplement {m k R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (A : Matrix m m R) (B : Matrix m k R) (C : Matrix k m R) (D : Matrix k k R) :
    Matrix k k R :=
  D - C * A⁻¹ * B

/-- Definitional expansion of `schurComplement A B C D` as `D - C * A⁻¹ * B`. -/
theorem schurComplement_def {m k R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (A : Matrix m m R) (B : Matrix m k R) (C : Matrix k m R) (D : Matrix k k R) :
    schurComplement A B C D = D - C * A⁻¹ * B := rfl

/-- Entrywise expansion of `schurComplement A B C D`. -/
theorem schurComplement_apply {m k R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (A : Matrix m m R) (B : Matrix m k R) (C : Matrix k m R) (D : Matrix k k R) (a b : k) :
    schurComplement A B C D a b = D a b - (C * A⁻¹ * B) a b := by
  rw [schurComplement_def, Matrix.sub_apply]

@[scoped simp]
theorem schurComplement_zero_right {m k R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (A : Matrix m m R) (C : Matrix k m R) (D : Matrix k k R) :
    schurComplement A 0 C D = D := by
  rw [schurComplement_def, Matrix.mul_zero, sub_zero]

@[scoped simp]
theorem schurComplement_zero_left {m k R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (A : Matrix m m R) (B : Matrix m k R) (D : Matrix k k R) :
    schurComplement A B 0 D = D := by
  rw [schurComplement_def, Matrix.zero_mul, Matrix.zero_mul, sub_zero]

@[scoped simp]
theorem schurComplement_one_anchor {m k R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (B : Matrix m k R) (C : Matrix k m R) (D : Matrix k k R) :
    schurComplement (1 : Matrix m m R) B C D = D - C * B := by
  rw [schurComplement_def, inv_one, Matrix.mul_one]

/-- Transposition swaps the off-diagonal blocks of `schurComplement`:
$(D - C A^{-1} B)^T = D^T - B^T (A^T)^{-1} C^T$. -/
theorem transpose_schurComplement {m k R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (A : Matrix m m R) (B : Matrix m k R) (C : Matrix k m R) (D : Matrix k k R) :
    (schurComplement A B C D)ᵀ = schurComplement Aᵀ Cᵀ Bᵀ Dᵀ := by
  rw [schurComplement_def, schurComplement_def, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.mul_assoc]

/-- Lower block-unitriangular Gaussian eliminator
$\begin{pmatrix} I_m & 0 \\ -C A^{-1} & I_k \end{pmatrix}$ annihilating the lower-left block $C$
upon left multiplication. -/
noncomputable def lowerSchurElim {m k R : Type*} [Fintype m] [DecidableEq m] [DecidableEq k]
    [CommRing R] (A : Matrix m m R) (C : Matrix k m R) : Matrix (m ⊕ k) (m ⊕ k) R :=
  Matrix.fromBlocks 1 0 (-C * A⁻¹) 1

/-- Two-sided inverse $\begin{pmatrix} I_m & 0 \\ C A^{-1} & I_k \end{pmatrix}$ of
`lowerSchurElim A C`. -/
noncomputable def lowerSchurElimInv {m k R : Type*} [Fintype m] [DecidableEq m] [DecidableEq k]
    [CommRing R] (A : Matrix m m R) (C : Matrix k m R) : Matrix (m ⊕ k) (m ⊕ k) R :=
  Matrix.fromBlocks 1 0 (C * A⁻¹) 1

/-- Upper block-unitriangular Gaussian eliminator
$\begin{pmatrix} I_m & -A^{-1} B \\ 0 & I_k \end{pmatrix}$ annihilating the upper-right block $B$
upon right multiplication. -/
noncomputable def upperSchurElim {m k R : Type*} [Fintype m] [DecidableEq m] [DecidableEq k]
    [CommRing R] (A : Matrix m m R) (B : Matrix m k R) : Matrix (m ⊕ k) (m ⊕ k) R :=
  Matrix.fromBlocks 1 (-A⁻¹ * B) 0 1

/-- Two-sided inverse $\begin{pmatrix} I_m & A^{-1} B \\ 0 & I_k \end{pmatrix}$ of
`upperSchurElim A B`. -/
noncomputable def upperSchurElimInv {m k R : Type*} [Fintype m] [DecidableEq m] [DecidableEq k]
    [CommRing R] (A : Matrix m m R) (B : Matrix m k R) : Matrix (m ⊕ k) (m ⊕ k) R :=
  Matrix.fromBlocks 1 (A⁻¹ * B) 0 1

@[scoped simp] theorem lowerSchurElim_mul_inv {m k R : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] [CommRing R] (A : Matrix m m R) (C : Matrix k m R) :
    lowerSchurElim A C * lowerSchurElimInv A C = 1 := by
  simp [lowerSchurElim, lowerSchurElimInv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

@[scoped simp] theorem inv_mul_lowerSchurElim {m k R : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] [CommRing R] (A : Matrix m m R) (C : Matrix k m R) :
    lowerSchurElimInv A C * lowerSchurElim A C = 1 := by
  simp [lowerSchurElim, lowerSchurElimInv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

@[scoped simp] theorem upperSchurElim_mul_inv {m k R : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] [CommRing R] (A : Matrix m m R) (B : Matrix m k R) :
    upperSchurElim A B * upperSchurElimInv A B = 1 := by
  simp [upperSchurElim, upperSchurElimInv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

@[scoped simp] theorem inv_mul_upperSchurElim {m k R : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] [CommRing R] (A : Matrix m m R) (B : Matrix m k R) :
    upperSchurElimInv A B * upperSchurElim A B = 1 := by
  simp [upperSchurElim, upperSchurElimInv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

/-- Both Gaussian block eliminators have unit determinant equal to $1$. -/
@[scoped simp] theorem det_lowerSchurElim {m k R : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] [CommRing R] (A : Matrix m m R) (C : Matrix k m R) :
    (lowerSchurElim A C).det = 1 := by
  rw [lowerSchurElim, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]

@[scoped simp] theorem det_lowerSchurElimInv {m k R : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] [CommRing R] (A : Matrix m m R) (C : Matrix k m R) :
    (lowerSchurElimInv A C).det = 1 := by
  rw [lowerSchurElimInv, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]

@[scoped simp] theorem det_upperSchurElim {m k R : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] [CommRing R] (A : Matrix m m R) (B : Matrix m k R) :
    (upperSchurElim A B).det = 1 := by
  rw [upperSchurElim, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]

@[scoped simp] theorem det_upperSchurElimInv {m k R : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] [CommRing R] (A : Matrix m m R) (B : Matrix m k R) :
    (upperSchurElimInv A B).det = 1 := by
  rw [upperSchurElimInv, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]

theorem lowerSchurElim_def {m k R : Type*} [Fintype m] [DecidableEq m] [DecidableEq k]
    [CommRing R] (A : Matrix m m R) (C : Matrix k m R) :
    lowerSchurElim A C = Matrix.fromBlocks 1 0 (-C * A⁻¹) 1 := rfl

theorem upperSchurElim_def {m k R : Type*} [Fintype m] [DecidableEq m] [DecidableEq k]
    [CommRing R] (A : Matrix m m R) (B : Matrix m k R) :
    upperSchurElim A B = Matrix.fromBlocks 1 (-A⁻¹ * B) 0 1 := rfl

/-- Left multiplication by `lowerSchurElim A C` clears the lower-left block and produces
`schurComplement A B C D` in the lower-right block whenever `IsUnit A.det`. -/
theorem lowerSchurElim_mul_fromBlocks {m k R : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] [CommRing R]
    {A : Matrix m m R} (hA : IsUnit A.det)
    (B : Matrix m k R) (C : Matrix k m R) (D : Matrix k k R) :
    lowerSchurElim A C * Matrix.fromBlocks A B C D =
      Matrix.fromBlocks A B 0 (schurComplement A B C D) := by
  have hCA : (-C * A⁻¹) * A + C = 0 := by
    rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul A hA,
      Matrix.mul_one, neg_add_cancel]
  have hCD : (-C * A⁻¹) * B + D = schurComplement A B C D := by
    rw [Matrix.neg_mul, Matrix.neg_mul, add_comm, ← sub_eq_add_neg, schurComplement_def]
  rw [lowerSchurElim_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, hCA, hCD]

/-- Two-sided Gaussian elimination diagonalizes `Matrix.fromBlocks A B C D` to
`Matrix.fromBlocks A 0 0 (schurComplement A B C D)` whenever `IsUnit A.det`. -/
theorem lowerSchurElim_mul_fromBlocks_mul_upperSchurElim {m k R : Type*}
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] [CommRing R]
    {A : Matrix m m R} (hA : IsUnit A.det)
    (B : Matrix m k R) (C : Matrix k m R) (D : Matrix k k R) :
    lowerSchurElim A C * Matrix.fromBlocks A B C D * upperSchurElim A B =
      Matrix.fromBlocks A 0 0 (schurComplement A B C D) := by
  have hAB : A * (-A⁻¹ * B) + B = 0 := by
    rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA,
      Matrix.one_mul, neg_add_cancel]
  rw [lowerSchurElim_mul_fromBlocks hA B C D, upperSchurElim_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hAB]

/-- **Block LDU Factorization over Commutative Rings**: whenever `IsUnit A.det`,
`Matrix.fromBlocks A B C D` factors into unitriangular block matrices around
`Matrix.fromBlocks A 0 0 (schurComplement A B C D)`. -/
theorem fromBlocks_eq_ldu_schurComplement {m k R : Type*}
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] [CommRing R]
    {A : Matrix m m R} (hA : IsUnit A.det)
    (B : Matrix m k R) (C : Matrix k m R) (D : Matrix k k R) :
    Matrix.fromBlocks A B C D =
      lowerSchurElimInv A C * Matrix.fromBlocks A 0 0 (schurComplement A B C D) *
        upperSchurElimInv A B := by
  calc
    Matrix.fromBlocks A B C D =
        (lowerSchurElimInv A C * lowerSchurElim A C) * Matrix.fromBlocks A B C D *
          (upperSchurElim A B * upperSchurElimInv A B) := by
      rw [inv_mul_lowerSchurElim, upperSchurElim_mul_inv, Matrix.one_mul, Matrix.mul_one]
    _ = lowerSchurElimInv A C *
          (lowerSchurElim A C * Matrix.fromBlocks A B C D * upperSchurElim A B) *
          upperSchurElimInv A B := by
      simp only [Matrix.mul_assoc]
    _ = lowerSchurElimInv A C * Matrix.fromBlocks A 0 0 (schurComplement A B C D) *
          upperSchurElimInv A B := by
      rw [lowerSchurElim_mul_fromBlocks_mul_upperSchurElim hA B C D]

/-- **Block Schur-Complement Determinant Identity**: over any commutative ring $R$, if
$\det A \in R^\times$, then
$\det(\mathrm{fromBlocks}\,A\,B\,C\,D) = \det A \cdot \det(\mathrm{schurComplement}\,A\,B\,C\,D)$.
-/
theorem det_fromBlocks_eq_mul_schurComplement {m k R : Type*}
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] [CommRing R]
    {A : Matrix m m R} (hA : IsUnit A.det)
    (B : Matrix m k R) (C : Matrix k m R) (D : Matrix k k R) :
    (Matrix.fromBlocks A B C D).det = A.det * (schurComplement A B C D).det := by
  have hmul := congrArg Matrix.det (lowerSchurElim_mul_fromBlocks hA B C D)
  rw [Matrix.det_mul, det_lowerSchurElim, one_mul, Matrix.det_fromBlocks_zero₂₁] at hmul
  exact hmul

/-- Expanded form of the Schur-complement determinant identity:
`(Matrix.fromBlocks A B C D).det = A.det * (D - C * A⁻¹ * B).det` whenever `IsUnit A.det`. -/
theorem det_fromBlocks_of_isUnit_det {m k R : Type*}
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] [CommRing R]
    {A : Matrix m m R} (hA : IsUnit A.det)
    (B : Matrix m k R) (C : Matrix k m R) (D : Matrix k k R) :
    (Matrix.fromBlocks A B C D).det = A.det * (D - C * A⁻¹ * B).det :=
  det_fromBlocks_eq_mul_schurComplement hA B C D

/-- When `IsUnit A.det`, the block matrix `Matrix.fromBlocks A B C D` has unit determinant if and
only if its Schur complement has unit determinant. -/
theorem isUnit_det_fromBlocks_iff_schurComplement {m k R : Type*}
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] [CommRing R]
    {A : Matrix m m R} (hA : IsUnit A.det)
    (B : Matrix m k R) (C : Matrix k m R) (D : Matrix k k R) :
    IsUnit (Matrix.fromBlocks A B C D).det ↔ IsUnit (schurComplement A B C D).det := by
  rw [det_fromBlocks_eq_mul_schurComplement hA B C D, IsUnit.mul_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hA, h⟩⟩

/-- When `IsUnit A.det`, the determinant of `Matrix.fromBlocks A B C D` vanishes in $R$ if and only
if the determinant of `schurComplement A B C D` vanishes. -/
theorem det_fromBlocks_eq_zero_iff_schurComplement {m k R : Type*}
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] [CommRing R]
    {A : Matrix m m R} (hA : IsUnit A.det)
    (B : Matrix m k R) (C : Matrix k m R) (D : Matrix k k R) :
    (Matrix.fromBlocks A B C D).det = 0 ↔ (schurComplement A B C D).det = 0 := by
  rw [det_fromBlocks_eq_mul_schurComplement hA B C D]
  exact hA.mul_right_eq_zero

/-- **Exact Unipotent Block-Shearing Invariance of `schurComplement`**: left multiplication by
$\begin{pmatrix} I_m & 0 \\ Y & I_k \end{pmatrix}$ and right multiplication by
$\begin{pmatrix} I_m & Z \\ 0 & I_k \end{pmatrix}$ leave the Schur complement strictly unchanged
whenever `IsUnit A.det`. -/
theorem schurComplement_unipotent_invariance {m k R : Type*}
    [Fintype m] [DecidableEq m] [CommRing R]
    {A : Matrix m m R} (hA : IsUnit A.det)
    (B : Matrix m k R) (C : Matrix k m R) (D : Matrix k k R)
    (Y : Matrix k m R) (Z : Matrix m k R) :
    schurComplement A (A * Z + B) (Y * A + C) (Y * A * Z + Y * B + C * Z + D) =
      schurComplement A B C D := by
  rw [schurComplement_def, schurComplement_def]
  have hexpand :
      (Y * A + C) * A⁻¹ * (A * Z + B) =
        ((Y * A * A⁻¹) * (A * Z) + (Y * A * A⁻¹) * B) +
          (C * (A⁻¹ * (A * Z)) + C * (A⁻¹ * B)) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  have hYA : Y * A * A⁻¹ = Y := Matrix.mul_nonsing_inv_cancel_right A Y hA
  have hAZ : A⁻¹ * (A * Z) = Z := Matrix.nonsing_inv_mul_cancel_left A Z hA
  rw [hexpand, hYA, hAZ]
  simp only [Matrix.mul_assoc]
  abel

/-- Ring homomorphisms commute with `Matrix.inv` (`A⁻¹`) whenever `IsUnit A.det`. -/
theorem map_nonsing_inv_of_isUnit_det {m R S : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] [CommRing S] (φ : R →+* S) {A : Matrix m m R} (hA : IsUnit A.det) :
    (A.map φ)⁻¹ = A⁻¹.map φ := by
  apply Matrix.inv_eq_right_inv
  have hmap : A.map φ * A⁻¹.map φ = (A * A⁻¹).map φ := by
    ext i j
    simp [Matrix.mul_apply]
  rw [hmap, Matrix.mul_nonsing_inv A hA]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Matrix.one_apply_ne hij]

/-- Naturality of `schurComplement` along any ring homomorphism $\varphi : R \to+* S$ whenever
`IsUnit A.det`. -/
theorem map_schurComplement_of_isUnit_det {m k R S : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] [CommRing S] (φ : R →+* S)
    {A : Matrix m m R} (hA : IsUnit A.det)
    (B : Matrix m k R) (C : Matrix k m R) (D : Matrix k k R) :
    (schurComplement A B C D).map φ =
      schurComplement (A.map φ) (B.map φ) (C.map φ) (D.map φ) := by
  have hinv := map_nonsing_inv_of_isUnit_det φ hA
  ext a b
  simp [schurComplement_def, Matrix.mul_apply, hinv]

end BlockSchurComplement

/-! ### Part 2: Formal Serre--Tate Block Deformations & Strata Hasse Series -/

section FormalStrataHasseSeries

/-- Invertibility in $R[\![ X_\sigma ]\!]$ is equivalent to invertibility of the
special-fiber value `originEval f` in $R$. -/
theorem isUnit_iff_isUnit_originEval {σ R : Type*} [CommRing R] (f : MvPowerSeries σ R) :
    IsUnit f ↔ IsUnit (originEval f) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, originEval_apply]

/-- Origin evaluation of the inverse of a formal power-series unit satisfies
`originEval ↑u⁻¹ * originEval ↑u = 1`. -/
theorem originEval_units_inv_mul {σ R : Type*} [CommRing R] (u : (MvPowerSeries σ R)ˣ) :
    originEval (↑u⁻¹ : MvPowerSeries σ R) * originEval (u : MvPowerSeries σ R) = 1 := by
  rw [← map_mul, Units.inv_mul, map_one]

/-- A formal square matrix $A \in M_m(R[\![ X_\sigma ]\!])$ has unit determinant in
$R[\![ X_\sigma ]\!]$ if and only if its special fiber `originEvalMatrix A` has unit
determinant in $R$. -/
theorem isUnit_det_iff_isUnit_det_originEvalMatrix {σ R m : Type*} [CommRing R]
    [Fintype m] [DecidableEq m] (A : Matrix m m (MvPowerSeries σ R)) :
    IsUnit A.det ↔ IsUnit (originEvalMatrix A).det := by
  rw [isUnit_iff_isUnit_originEval, det_originEvalMatrix]

/-- Canonical lift of a formal matrix $A \in M_m(R[\![ X_\sigma ]\!])$ with unit
special-fiber determinant `IsUnit (originEvalMatrix A).det` to
$\mathrm{GL}_m(R[\![ X_\sigma ]\!])$. -/
noncomputable def anchorGLOfOriginUnit {σ R m : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    {A : Matrix m m (MvPowerSeries σ R)} (hA₀ : IsUnit (originEvalMatrix A).det) :
    Matrix.GeneralLinearGroup m (MvPowerSeries σ R) where
  val := A
  inv := A⁻¹
  val_inv := Matrix.mul_nonsing_inv A ((isUnit_det_iff_isUnit_det_originEvalMatrix A).mpr hA₀)
  inv_val := Matrix.nonsing_inv_mul A ((isUnit_det_iff_isUnit_det_originEvalMatrix A).mpr hA₀)

@[scoped simp] theorem anchorGLOfOriginUnit_val {σ R m : Type*} [CommRing R] [Fintype m]
    [DecidableEq m] {A : Matrix m m (MvPowerSeries σ R)} (hA₀ : IsUnit (originEvalMatrix A).det) :
    (anchorGLOfOriginUnit hA₀).val = A := rfl

@[scoped simp] theorem anchorGLOfOriginUnit_inv {σ R m : Type*} [CommRing R] [Fintype m]
    [DecidableEq m] {A : Matrix m m (MvPowerSeries σ R)} (hA₀ : IsUnit (originEvalMatrix A).det) :
    (↑(anchorGLOfOriginUnit hA₀)⁻¹ : Matrix m m (MvPowerSeries σ R)) = A⁻¹ := rfl

/-- Special-fiber evaluation commutes with `Matrix.inv` whenever the special-fiber determinant is
a unit in $R$. -/
theorem originEvalMatrix_inv_of_isUnit_originEval {σ R m : Type*} [CommRing R]
    [Fintype m] [DecidableEq m] {A : Matrix m m (MvPowerSeries σ R)}
    (hA₀ : IsUnit (originEvalMatrix A).det) :
    originEvalMatrix A⁻¹ = (originEvalMatrix A)⁻¹ := by
  have hA : IsUnit A.det := (isUnit_det_iff_isUnit_det_originEvalMatrix A).mpr hA₀
  rw [originEvalMatrix_def, originEvalMatrix_def]
  exact (map_nonsing_inv_of_isUnit_det (originEval (σ := σ) (R := R)).toRingHom hA).symm

/-- `originEvalMatrix` distributes blockwise over `Matrix.fromBlocks`. -/
@[scoped simp] theorem originEvalMatrix_fromBlocks {σ R m₁ m₂ n₁ n₂ : Type*} [CommRing R]
    (A : Matrix m₁ n₁ (MvPowerSeries σ R)) (B : Matrix m₁ n₂ (MvPowerSeries σ R))
    (C : Matrix m₂ n₁ (MvPowerSeries σ R)) (D : Matrix m₂ n₂ (MvPowerSeries σ R)) :
    originEvalMatrix (Matrix.fromBlocks A B C D) =
      Matrix.fromBlocks (originEvalMatrix A) (originEvalMatrix B)
        (originEvalMatrix C) (originEvalMatrix D) := by
  ext i j
  cases i with
  | inl _ =>
    cases j with
    | inl _ => rfl
    | inr _ => rfl
  | inr _ =>
    cases j with
    | inl _ => rfl
    | inr _ => rfl

/-- Entrywise derivations distribute blockwise over `Matrix.fromBlocks`. -/
@[scoped simp] theorem mapMatrix_fromBlocks {R A m₁ m₂ n₁ n₂ : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (δ : Derivation R A A)
    (M₁₁ : Matrix m₁ n₁ A) (M₁₂ : Matrix m₁ n₂ A)
    (M₂₁ : Matrix m₂ n₁ A) (M₂₂ : Matrix m₂ n₂ A) :
    mapMatrix δ (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂) =
      Matrix.fromBlocks (mapMatrix δ M₁₁) (mapMatrix δ M₁₂)
        (mapMatrix δ M₂₁) (mapMatrix δ M₂₂) := by
  ext i j
  cases i with
  | inl _ =>
    cases j with
    | inl _ => rfl
    | inr _ => rfl
  | inr _ =>
    cases j with
    | inl _ => rfl
    | inr _ => rfl

/-- `serreTateMatrixDeriv` distributes blockwise over `Matrix.fromBlocks`. -/
@[scoped simp] theorem serreTateMatrixDeriv_fromBlocks {σ R m₁ m₂ n₁ n₂ : Type*} [CommRing R]
    (i : σ) (A : Matrix m₁ n₁ (MvPowerSeries σ R)) (B : Matrix m₁ n₂ (MvPowerSeries σ R))
    (C : Matrix m₂ n₁ (MvPowerSeries σ R)) (D : Matrix m₂ n₂ (MvPowerSeries σ R)) :
    serreTateMatrixDeriv i (Matrix.fromBlocks A B C D) =
      Matrix.fromBlocks (serreTateMatrixDeriv i A) (serreTateMatrixDeriv i B)
        (serreTateMatrixDeriv i C) (serreTateMatrixDeriv i D) := by
  rw [serreTateMatrixDeriv_def, mapMatrix_fromBlocks]
  rfl

/-- `serreTateMatrixJet` distributes blockwise over `Matrix.fromBlocks`. -/
@[scoped simp] theorem serreTateMatrixJet_fromBlocks {σ R m₁ m₂ n₁ n₂ : Type*} [CommRing R]
    (i : σ) (A : Matrix m₁ n₁ (MvPowerSeries σ R)) (B : Matrix m₁ n₂ (MvPowerSeries σ R))
    (C : Matrix m₂ n₁ (MvPowerSeries σ R)) (D : Matrix m₂ n₂ (MvPowerSeries σ R)) :
    serreTateMatrixJet i (Matrix.fromBlocks A B C D) =
      Matrix.fromBlocks (serreTateMatrixJet i A) (serreTateMatrixJet i B)
        (serreTateMatrixJet i C) (serreTateMatrixJet i D) := by
  rw [serreTateMatrixJet_def, serreTateMatrixDeriv_fromBlocks, originEvalMatrix_fromBlocks]
  rfl

/-- The **formal strata Schur matrix** $S(X) = D(X) - C(X) A(X)^{-1} B(X) \in
M_k(R[\![ X_\sigma ]\!])$ cutting out the partial-rank-$m$ locus inside a formal
Serre--Tate block deformation `Matrix.fromBlocks A B C D`. -/
noncomputable def strataSchurMatrix {σ R m k : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    (A : Matrix m m (MvPowerSeries σ R)) (B : Matrix m k (MvPowerSeries σ R))
    (C : Matrix k m (MvPowerSeries σ R)) (D : Matrix k k (MvPowerSeries σ R)) :
    Matrix k k (MvPowerSeries σ R) :=
  schurComplement A B C D

/-- Definitional unfolding of `strataSchurMatrix` as `schurComplement A B C D`. -/
theorem strataSchurMatrix_def {σ R m k : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    (A : Matrix m m (MvPowerSeries σ R)) (B : Matrix m k (MvPowerSeries σ R))
    (C : Matrix k m (MvPowerSeries σ R)) (D : Matrix k k (MvPowerSeries σ R)) :
    strataSchurMatrix A B C D = schurComplement A B C D := rfl

/-- Explicit difference expansion `strataSchurMatrix A B C D = D - C * A⁻¹ * B`. -/
theorem strataSchurMatrix_eq_sub {σ R m k : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    (A : Matrix m m (MvPowerSeries σ R)) (B : Matrix m k (MvPowerSeries σ R))
    (C : Matrix k m (MvPowerSeries σ R)) (D : Matrix k k (MvPowerSeries σ R)) :
    strataSchurMatrix A B C D = D - C * A⁻¹ * B := rfl

/-- The **formal strata Hasse series** $\det(D - C A^{-1} B) \in R[\![ X_\sigma ]\!]$
representing the determinant of the Schur-complement Verschiebung operator along a partial-rank
stratum (Goldring--Koskivirta 2019). -/
noncomputable def strataHasseSeries {σ R m k : Type*} [CommRing R]
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (A : Matrix m m (MvPowerSeries σ R)) (B : Matrix m k (MvPowerSeries σ R))
    (C : Matrix k m (MvPowerSeries σ R)) (D : Matrix k k (MvPowerSeries σ R)) :
    MvPowerSeries σ R :=
  (strataSchurMatrix A B C D).det

/-- Definitional unfolding of `strataHasseSeries` as `(strataSchurMatrix A B C D).det`. -/
theorem strataHasseSeries_def {σ R m k : Type*} [CommRing R]
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (A : Matrix m m (MvPowerSeries σ R)) (B : Matrix m k (MvPowerSeries σ R))
    (C : Matrix k m (MvPowerSeries σ R)) (D : Matrix k k (MvPowerSeries σ R)) :
    strataHasseSeries A B C D = (strataSchurMatrix A B C D).det := rfl

/-- **Formal Serre--Tate Schur--Hasse Factorization**: whenever the special-fiber anchor block
`originEvalMatrix A` has unit determinant in $R$, the full Hasse--Witt determinant series factors
in $R[\![ X_\sigma ]\!]$ as `A.det * strataHasseSeries A B C D`. -/
theorem det_fromBlocks_eq_mul_strataHasseSeries {σ R m k : Type*} [CommRing R]
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    {A : Matrix m m (MvPowerSeries σ R)} (hA₀ : IsUnit (originEvalMatrix A).det)
    (B : Matrix m k (MvPowerSeries σ R)) (C : Matrix k m (MvPowerSeries σ R))
    (D : Matrix k k (MvPowerSeries σ R)) :
    (Matrix.fromBlocks A B C D).det = A.det * strataHasseSeries A B C D := by
  have hA : IsUnit A.det := (isUnit_det_iff_isUnit_det_originEvalMatrix A).mpr hA₀
  exact det_fromBlocks_eq_mul_schurComplement hA B C D

/-- Special-fiber commutation for `strataSchurMatrix` when `IsUnit (originEvalMatrix A).det`. -/
theorem originEvalMatrix_strataSchurMatrix {σ R m k : Type*} [CommRing R]
    [Fintype m] [DecidableEq m]
    {A : Matrix m m (MvPowerSeries σ R)} (hA₀ : IsUnit (originEvalMatrix A).det)
    (B : Matrix m k (MvPowerSeries σ R)) (C : Matrix k m (MvPowerSeries σ R))
    (D : Matrix k k (MvPowerSeries σ R)) :
    originEvalMatrix (strataSchurMatrix A B C D) =
      schurComplement (originEvalMatrix A) (originEvalMatrix B)
        (originEvalMatrix C) (originEvalMatrix D) := by
  have hA : IsUnit A.det := (isUnit_det_iff_isUnit_det_originEvalMatrix A).mpr hA₀
  rw [strataSchurMatrix_def, originEvalMatrix_def]
  exact map_schurComplement_of_isUnit_det (originEval (σ := σ) (R := R)).toRingHom hA B C D

/-- Special-fiber commutation for `strataHasseSeries` when `IsUnit (originEvalMatrix A).det`. -/
theorem originEval_strataHasseSeries {σ R m k : Type*} [CommRing R]
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    {A : Matrix m m (MvPowerSeries σ R)} (hA₀ : IsUnit (originEvalMatrix A).det)
    (B : Matrix m k (MvPowerSeries σ R)) (C : Matrix k m (MvPowerSeries σ R))
    (D : Matrix k k (MvPowerSeries σ R)) :
    originEval (strataHasseSeries A B C D) =
      (schurComplement (originEvalMatrix A) (originEvalMatrix B)
        (originEvalMatrix C) (originEvalMatrix D)).det := by
  rw [strataHasseSeries_def, ← det_originEvalMatrix, originEvalMatrix_strataSchurMatrix hA₀]

/-- Predicate characterizing a formal block deformation centered at a special-fiber point of exact
anchor rank $m$ and vanishing $k \times k$ Schur complement: `(originEvalMatrix A).det` is a unit
in $R$ and `originEvalMatrix (strataSchurMatrix A B C D) = 0`. -/
def IsAnchoredStrataBlock {σ R m k : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    (A : Matrix m m (MvPowerSeries σ R)) (B : Matrix m k (MvPowerSeries σ R))
    (C : Matrix k m (MvPowerSeries σ R)) (D : Matrix k k (MvPowerSeries σ R)) : Prop :=
  IsUnit (originEvalMatrix A).det ∧ originEvalMatrix (strataSchurMatrix A B C D) = 0

/-- Unfolding equivalence for `IsAnchoredStrataBlock`. -/
theorem isAnchoredStrataBlock_iff {σ R m k : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    (A : Matrix m m (MvPowerSeries σ R)) (B : Matrix m k (MvPowerSeries σ R))
    (C : Matrix k m (MvPowerSeries σ R)) (D : Matrix k k (MvPowerSeries σ R)) :
    IsAnchoredStrataBlock A B C D ↔
      IsUnit (originEvalMatrix A).det ∧ originEvalMatrix (strataSchurMatrix A B C D) = 0 :=
  Iff.rfl

theorem IsAnchoredStrataBlock.isUnit_originEval_det {σ R m k : Type*} [CommRing R]
    [Fintype m] [DecidableEq m]
    {A : Matrix m m (MvPowerSeries σ R)} {B : Matrix m k (MvPowerSeries σ R)}
    {C : Matrix k m (MvPowerSeries σ R)} {D : Matrix k k (MvPowerSeries σ R)}
    (h : IsAnchoredStrataBlock A B C D) :
    IsUnit (originEvalMatrix A).det :=
  h.1

theorem IsAnchoredStrataBlock.isUnit_det {σ R m k : Type*} [CommRing R]
    [Fintype m] [DecidableEq m]
    {A : Matrix m m (MvPowerSeries σ R)} {B : Matrix m k (MvPowerSeries σ R)}
    {C : Matrix k m (MvPowerSeries σ R)} {D : Matrix k k (MvPowerSeries σ R)}
    (h : IsAnchoredStrataBlock A B C D) :
    IsUnit A.det :=
  (isUnit_det_iff_isUnit_det_originEvalMatrix A).mpr h.1

theorem IsAnchoredStrataBlock.originEvalMatrix_strataSchurMatrix_eq_zero {σ R m k : Type*}
    [CommRing R] [Fintype m] [DecidableEq m]
    {A : Matrix m m (MvPowerSeries σ R)} {B : Matrix m k (MvPowerSeries σ R)}
    {C : Matrix k m (MvPowerSeries σ R)} {D : Matrix k k (MvPowerSeries σ R)}
    (h : IsAnchoredStrataBlock A B C D) :
    originEvalMatrix (strataSchurMatrix A B C D) = 0 :=
  h.2

/-- Over any nonempty corank index set $k$, `IsAnchoredStrataBlock` implies vanishing of both
`strataHasseSeries` and the full determinant `(Matrix.fromBlocks A B C D).det` at the origin. -/
theorem IsAnchoredStrataBlock.originEval_strataHasseSeries_eq_zero {σ R m k : Type*}
    [CommRing R] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] [Nonempty k]
    {A : Matrix m m (MvPowerSeries σ R)} {B : Matrix m k (MvPowerSeries σ R)}
    {C : Matrix k m (MvPowerSeries σ R)} {D : Matrix k k (MvPowerSeries σ R)}
    (h : IsAnchoredStrataBlock A B C D) :
    originEval (strataHasseSeries A B C D) = 0 := by
  rw [strataHasseSeries_def, ← det_originEvalMatrix, h.2, Matrix.det_zero]

theorem IsAnchoredStrataBlock.originEval_det_fromBlocks_eq_zero {σ R m k : Type*}
    [CommRing R] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] [Nonempty k]
    {A : Matrix m m (MvPowerSeries σ R)} {B : Matrix m k (MvPowerSeries σ R)}
    {C : Matrix k m (MvPowerSeries σ R)} {D : Matrix k k (MvPowerSeries σ R)}
    (h : IsAnchoredStrataBlock A B C D) :
    originEval (Matrix.fromBlocks A B C D).det = 0 := by
  rw [det_fromBlocks_eq_mul_strataHasseSeries h.1 B C D, map_mul,
    h.originEval_strataHasseSeries_eq_zero, mul_zero]

end FormalStrataHasseSeries

/-! ### Part 3: Characteristic-$p$ Frobenius-Semilinear Block-Levi & Parabolic Gauge Covariance -/

section LeviAndParabolicGauge

/-- Local characteristic-$p$ instance on $R[\![ X_\sigma ]\!]$ inherited from $R$. -/
local instance instCharPMvPowerSeries {σ R : Type*} [CommRing R] (p : ℕ) [CharP R p] :
    CharP (MvPowerSeries σ R) p := by
  refine ⟨fun n ↦ ?_⟩
  have hcast : (n : MvPowerSeries σ R) = MvPowerSeries.C (n : R) := by
    rw [MvPowerSeries.c_eq_algebraMap, map_natCast]
  rw [hcast, ← map_zero MvPowerSeries.C, MvPowerSeries.C_inj]
  exact CharP.cast_eq_zero_iff R p n

/-- Origin evaluation commutes with entrywise $p$-th power `frobMatrix p` in characteristic $p$. -/
theorem originEvalMatrix_frobMatrix {σ R m n : Type*} [CommRing R] (p : ℕ) [CharP R p]
    [Fact p.Prime] (M : Matrix m n (MvPowerSeries σ R)) :
    originEvalMatrix (frobMatrix p M) = frobMatrix p (originEvalMatrix M) := by
  rw [originEvalMatrix_def, originEvalMatrix_def]
  exact map_frobMatrix p (originEval (σ := σ) (R := R)).toRingHom M

/-- Every Katz--Serre--Tate matrix derivation annihilates `frobMatrix p M` in characteristic $p$. -/
@[scoped simp] theorem serreTateMatrixDeriv_frobMatrix_eq_zero {σ R m n : Type*} [CommRing R]
    (p : ℕ) [CharP R p] [Fact p.Prime] (i : σ) (M : Matrix m n (MvPowerSeries σ R)) :
    serreTateMatrixDeriv i (frobMatrix p M) = 0 := by
  ext r c
  rw [serreTateMatrixDeriv_apply, frobMatrix_apply_pow, serreTateDeriv_pow_charP p i (M r c),
    Matrix.zero_apply]

/-- Two-sided Frobenius-semilinear block-Levi gauge transformation
$(P_1^{(p)}, P_2^{(p)}) \cdot M \cdot (Q_1^{-1}, Q_2^{-1})$ on $(m \oplus k) \times (m \oplus k)$
matrices in characteristic $p$. -/
def leviFrobGauge (p : ℕ) {m k T : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    [CommRing T] [CharP T p] [Fact p.Prime]
    (P₁ Q₁ : Matrix.GeneralLinearGroup m T) (P₂ Q₂ : Matrix.GeneralLinearGroup k T)
    (M : Matrix (m ⊕ k) (m ⊕ k) T) : Matrix (m ⊕ k) (m ⊕ k) T :=
  Matrix.fromBlocks (frobMatrix p P₁.val) 0 0 (frobMatrix p P₂.val) * M *
    Matrix.fromBlocks Q₁.inv 0 0 Q₂.inv

/-- Definitional expansion of `leviFrobGauge`. -/
theorem leviFrobGauge_def (p : ℕ) {m k T : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] [CommRing T] [CharP T p] [Fact p.Prime]
    (P₁ Q₁ : Matrix.GeneralLinearGroup m T) (P₂ Q₂ : Matrix.GeneralLinearGroup k T)
    (M : Matrix (m ⊕ k) (m ⊕ k) T) :
    leviFrobGauge p P₁ Q₁ P₂ Q₂ M =
      Matrix.fromBlocks (frobMatrix p P₁.val) 0 0 (frobMatrix p P₂.val) * M *
        Matrix.fromBlocks Q₁.inv 0 0 Q₂.inv := rfl

/-- Blockwise action of `leviFrobGauge`:
$A \mapsto P_1^{(p)} A Q_1^{-1}$, $B \mapsto P_1^{(p)} B Q_2^{-1}$,
$C \mapsto P_2^{(p)} C Q_1^{-1}$, $D \mapsto P_2^{(p)} D Q_2^{-1}$. -/
theorem leviFrobGauge_fromBlocks (p : ℕ) {m k T : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] [CommRing T] [CharP T p] [Fact p.Prime]
    (P₁ Q₁ : Matrix.GeneralLinearGroup m T) (P₂ Q₂ : Matrix.GeneralLinearGroup k T)
    (A : Matrix m m T) (B : Matrix m k T) (C : Matrix k m T) (D : Matrix k k T) :
    leviFrobGauge p P₁ Q₁ P₂ Q₂ (Matrix.fromBlocks A B C D) =
      Matrix.fromBlocks (frobMatrix p P₁.val * A * Q₁.inv) (frobMatrix p P₁.val * B * Q₂.inv)
        (frobMatrix p P₂.val * C * Q₁.inv) (frobMatrix p P₂.val * D * Q₂.inv) := by
  rw [leviFrobGauge_def]
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

/-- When $Q_1 = P_1$ and $Q_2 = P_2$, `leviFrobGauge` specializes to contragredient Verschiebung
conjugation `verschiebungConj p (fromBlocksGL P₁ P₂)`. -/
theorem leviFrobGauge_self_eq_verschiebungConj (p : ℕ) {m k T : Type*}
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    [CommRing T] [CharP T p] [Fact p.Prime]
    (P₁ : Matrix.GeneralLinearGroup m T) (P₂ : Matrix.GeneralLinearGroup k T)
    (M : Matrix (m ⊕ k) (m ⊕ k) T) :
    leviFrobGauge p P₁ P₁ P₂ P₂ M = verschiebungConj p (fromBlocksGL P₁ P₂) M := by
  simp only [leviFrobGauge_def, verschiebungConj_def, fromBlocksGL_val, fromBlocksGL_inv,
    frobMatrix_fromBlocks, frobMatrix_zero]

/-- Determinant law for a Frobenius-semilinear two-sided gauge $P^{(p)} A Q^{-1}$:
$\det(P^{(p)} A Q^{-1}) = (\det P)^p \cdot \det A \cdot \det(Q^{-1})$. -/
theorem det_frob_mul_gl (p : ℕ) {m T : Type*} [Fintype m] [DecidableEq m]
    [CommRing T] [CharP T p] [Fact p.Prime]
    (P Q : Matrix.GeneralLinearGroup m T) (A : Matrix m m T) :
    (frobMatrix p P.val * A * Q.inv).det = P.val.det ^ p * A.det * Q.inv.det := by
  rw [Matrix.det_mul, Matrix.det_mul, frobMatrix_det]

/-- Unit-determinant invariance under $A \mapsto P^{(p)} A Q^{-1}$. -/
theorem isUnit_det_frob_mul_gl_iff (p : ℕ) {m T : Type*} [Fintype m] [DecidableEq m]
    [CommRing T] [CharP T p] [Fact p.Prime]
    (P Q : Matrix.GeneralLinearGroup m T) (A : Matrix m m T) :
    IsUnit (frobMatrix p P.val * A * Q.inv).det ↔ IsUnit A.det := by
  have hP : IsUnit (P.val.det ^ p) :=
    IsUnit.pow p ((Matrix.isUnit_iff_isUnit_det P.val).mp P.isUnit)
  have hQ : IsUnit Q.inv.det :=
    (Matrix.isUnit_iff_isUnit_det Q.inv).mp (Q⁻¹).isUnit
  rw [det_frob_mul_gl, mul_right_comm, IsUnit.mul_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hP.mul hQ, h⟩⟩

/-- Explicit nonsingular inverse formula $(P^{(p)} A Q^{-1})^{-1} = Q A^{-1} (P^{-1})^{(p)}$
whenever `IsUnit A.det`. -/
theorem nonsing_inv_frob_mul_gl (p : ℕ) {m T : Type*} [Fintype m] [DecidableEq m]
    [CommRing T] [CharP T p] [Fact p.Prime]
    (P Q : Matrix.GeneralLinearGroup m T) {A : Matrix m m T} (hA : IsUnit A.det) :
    (frobMatrix p P.val * A * Q.inv)⁻¹ = Q.val * A⁻¹ * frobMatrix p P.inv := by
  apply Matrix.inv_eq_right_inv
  have hPfrob : frobMatrix p P.val * frobMatrix p P.inv = 1 := by
    rw [← frobMatrix_mul, P.val_inv, frobMatrix_one]
  calc
    (frobMatrix p P.val * A * Q.inv) * (Q.val * A⁻¹ * frobMatrix p P.inv) =
        frobMatrix p P.val * A * (Q.inv * Q.val) * A⁻¹ * frobMatrix p P.inv := by
      simp only [Matrix.mul_assoc]
    _ = frobMatrix p P.val * (A * A⁻¹) * frobMatrix p P.inv := by
      rw [Q.inv_val, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [Matrix.mul_nonsing_inv A hA, Matrix.mul_one, hPfrob]

/-- **Frobenius-Semilinear Block-Levi Covariance of `schurComplement`**: under
$A \mapsto P_1^{(p)} A Q_1^{-1}$, $B \mapsto P_1^{(p)} B Q_2^{-1}$,
$C \mapsto P_2^{(p)} C Q_1^{-1}$, $D \mapsto P_2^{(p)} D Q_2^{-1}$ with `IsUnit A.det`, the anchor
gauges $(P_1, Q_1)$ cancel completely and the Schur complement transforms purely by
$S \mapsto P_2^{(p)} S Q_2^{-1}$. -/
theorem schurComplement_leviFrobGauge (p : ℕ) {m k T : Type*}
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    [CommRing T] [CharP T p] [Fact p.Prime]
    (P₁ Q₁ : Matrix.GeneralLinearGroup m T) (P₂ Q₂ : Matrix.GeneralLinearGroup k T)
    {A : Matrix m m T} (hA : IsUnit A.det)
    (B : Matrix m k T) (C : Matrix k m T) (D : Matrix k k T) :
    schurComplement (frobMatrix p P₁.val * A * Q₁.inv) (frobMatrix p P₁.val * B * Q₂.inv)
        (frobMatrix p P₂.val * C * Q₁.inv) (frobMatrix p P₂.val * D * Q₂.inv) =
      frobMatrix p P₂.val * schurComplement A B C D * Q₂.inv := by
  have hP1 : frobMatrix p P₁.inv * frobMatrix p P₁.val = 1 := by
    rw [← frobMatrix_mul, P₁.inv_val, frobMatrix_one]
  rw [schurComplement_def, schurComplement_def, nonsing_inv_frob_mul_gl p P₁ Q₁ hA]
  have hmid :
      (frobMatrix p P₂.val * C * Q₁.inv) * (Q₁.val * A⁻¹ * frobMatrix p P₁.inv) *
          (frobMatrix p P₁.val * B * Q₂.inv) =
        frobMatrix p P₂.val * (C * A⁻¹ * B) * Q₂.inv := by
    calc
      (frobMatrix p P₂.val * C * Q₁.inv) * (Q₁.val * A⁻¹ * frobMatrix p P₁.inv) *
          (frobMatrix p P₁.val * B * Q₂.inv) =
          frobMatrix p P₂.val * C * (Q₁.inv * Q₁.val) * A⁻¹ *
            (frobMatrix p P₁.inv * frobMatrix p P₁.val) * B * Q₂.inv := by
        simp only [Matrix.mul_assoc]
      _ = frobMatrix p P₂.val * (C * A⁻¹ * B) * Q₂.inv := by
        rw [Q₁.inv_val, hP1, Matrix.mul_one, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
  rw [hmid, ← Matrix.sub_mul, ← Matrix.mul_sub]

/-- Formal Serre--Tate specialization of `schurComplement_leviFrobGauge` to `strataSchurMatrix`. -/
theorem strataSchurMatrix_leviFrobGauge {σ R m k : Type*} [CommRing R] (p : ℕ) [CharP R p]
    [Fact p.Prime] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (P₁ Q₁ : Matrix.GeneralLinearGroup m (MvPowerSeries σ R))
    (P₂ Q₂ : Matrix.GeneralLinearGroup k (MvPowerSeries σ R))
    {A : Matrix m m (MvPowerSeries σ R)} (hA₀ : IsUnit (originEvalMatrix A).det)
    (B : Matrix m k (MvPowerSeries σ R)) (C : Matrix k m (MvPowerSeries σ R))
    (D : Matrix k k (MvPowerSeries σ R)) :
    strataSchurMatrix (frobMatrix p P₁.val * A * Q₁.inv) (frobMatrix p P₁.val * B * Q₂.inv)
        (frobMatrix p P₂.val * C * Q₁.inv) (frobMatrix p P₂.val * D * Q₂.inv) =
      frobMatrix p P₂.val * strataSchurMatrix A B C D * Q₂.inv := by
  have hA : IsUnit A.det := (isUnit_det_iff_isUnit_det_originEvalMatrix A).mpr hA₀
  exact schurComplement_leviFrobGauge p P₁ Q₁ P₂ Q₂ hA B C D

/-- **Strata Hasse Series Transformation Law under Two-Sided Frobenius-Levi Gauge**:
`strataHasseSeries` transforms by the exact determinant character
$(\det P_2)^p \cdot \mathrm{strataHasseSeries} \cdot \det(Q_2^{-1})$. -/
theorem strataHasseSeries_leviFrobGauge {σ R m k : Type*} [CommRing R] (p : ℕ) [CharP R p]
    [Fact p.Prime] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (P₁ Q₁ : Matrix.GeneralLinearGroup m (MvPowerSeries σ R))
    (P₂ Q₂ : Matrix.GeneralLinearGroup k (MvPowerSeries σ R))
    {A : Matrix m m (MvPowerSeries σ R)} (hA₀ : IsUnit (originEvalMatrix A).det)
    (B : Matrix m k (MvPowerSeries σ R)) (C : Matrix k m (MvPowerSeries σ R))
    (D : Matrix k k (MvPowerSeries σ R)) :
    strataHasseSeries (frobMatrix p P₁.val * A * Q₁.inv) (frobMatrix p P₁.val * B * Q₂.inv)
        (frobMatrix p P₂.val * C * Q₁.inv) (frobMatrix p P₂.val * D * Q₂.inv) =
      P₂.val.det ^ p * strataHasseSeries A B C D * Q₂.inv.det := by
  rw [strataHasseSeries_def, strataSchurMatrix_leviFrobGauge p P₁ Q₁ P₂ Q₂ hA₀,
    det_frob_mul_gl, strataHasseSeries_def]

/-- **Goldring--Koskivirta Weight-$(p - 1)$ Strata Levi Law**: under contragredient Verschiebung
Levi gauge $(P_1, P_2) \in \mathrm{GL}_m \times \mathrm{GL}_k$, `strataHasseSeries` transforms by
the pure corank-Levi character $(\det P_2)^{p - 1}$. -/
theorem strataHasseSeries_verschiebungConj_levi {σ R m k : Type*} [CommRing R] (p : ℕ)
    [CharP R p] [Fact p.Prime] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (P₁ : Matrix.GeneralLinearGroup m (MvPowerSeries σ R))
    (P₂ : Matrix.GeneralLinearGroup k (MvPowerSeries σ R))
    {A : Matrix m m (MvPowerSeries σ R)} (hA₀ : IsUnit (originEvalMatrix A).det)
    (B : Matrix m k (MvPowerSeries σ R)) (C : Matrix k m (MvPowerSeries σ R))
    (D : Matrix k k (MvPowerSeries σ R)) :
    strataHasseSeries (verschiebungConj p P₁ A) (frobMatrix p P₁.val * B * P₂.inv)
        (frobMatrix p P₂.val * C * P₁.inv) (verschiebungConj p P₂ D) =
      P₂.val.det ^ (p - 1) * strataHasseSeries A B C D := by
  rw [verschiebungConj_def, verschiebungConj_def, strataHasseSeries_def,
    strataSchurMatrix_leviFrobGauge p P₁ P₁ P₂ P₂ hA₀, ← verschiebungConj_def,
    verschiebungConj_det, strataHasseSeries_def]

/-- Exact invariance of the partial-rank stratum condition `IsAnchoredStrataBlock` under any formal
two-sided Frobenius-Levi gauge transformation. -/
theorem isAnchoredStrataBlock_leviFrobGauge_iff {σ R m k : Type*} [CommRing R] (p : ℕ)
    [CharP R p] [Fact p.Prime] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (P₁ Q₁ : Matrix.GeneralLinearGroup m (MvPowerSeries σ R))
    (P₂ Q₂ : Matrix.GeneralLinearGroup k (MvPowerSeries σ R))
    (A : Matrix m m (MvPowerSeries σ R)) (B : Matrix m k (MvPowerSeries σ R))
    (C : Matrix k m (MvPowerSeries σ R)) (D : Matrix k k (MvPowerSeries σ R)) :
    IsAnchoredStrataBlock (frobMatrix p P₁.val * A * Q₁.inv) (frobMatrix p P₁.val * B * Q₂.inv)
        (frobMatrix p P₂.val * C * Q₁.inv) (frobMatrix p P₂.val * D * Q₂.inv) ↔
      IsAnchoredStrataBlock A B C D := by
  have hdet_iff :
      IsUnit (originEvalMatrix (frobMatrix p P₁.val * A * Q₁.inv)).det ↔
        IsUnit (originEvalMatrix A).det := by
    rw [← isUnit_det_iff_isUnit_det_originEvalMatrix, isUnit_det_frob_mul_gl_iff,
      isUnit_det_iff_isUnit_det_originEvalMatrix]
  constructor
  · rintro ⟨hA', hS'⟩
    have hA₀ : IsUnit (originEvalMatrix A).det := hdet_iff.mp hA'
    refine ⟨hA₀, ?_⟩
    rw [strataSchurMatrix_leviFrobGauge p P₁ Q₁ P₂ Q₂ hA₀, originEvalMatrix_mul,
      originEvalMatrix_mul, originEvalMatrix_frobMatrix] at hS'
    have hPinv : frobMatrix p (originEvalMatrix P₂.inv) *
        frobMatrix p (originEvalMatrix P₂.val) = 1 := by
      rw [← frobMatrix_mul, ← originEvalMatrix_mul, P₂.inv_val, originEvalMatrix_one,
        frobMatrix_one]
    have hQinv : originEvalMatrix Q₂.inv * originEvalMatrix Q₂.val = 1 := by
      rw [← originEvalMatrix_mul, Q₂.inv_val, originEvalMatrix_one]
    calc
      originEvalMatrix (strataSchurMatrix A B C D) =
          (frobMatrix p (originEvalMatrix P₂.inv) * frobMatrix p (originEvalMatrix P₂.val)) *
            originEvalMatrix (strataSchurMatrix A B C D) *
            (originEvalMatrix Q₂.inv * originEvalMatrix Q₂.val) := by
        rw [hPinv, hQinv, Matrix.one_mul, Matrix.mul_one]
      _ = frobMatrix p (originEvalMatrix P₂.inv) *
            (frobMatrix p (originEvalMatrix P₂.val) *
              originEvalMatrix (strataSchurMatrix A B C D) * originEvalMatrix Q₂.inv) *
            originEvalMatrix Q₂.val := by
        simp only [Matrix.mul_assoc]
      _ = 0 := by
        rw [hS', Matrix.mul_zero, Matrix.zero_mul]
  · rintro ⟨hA₀, hS₀⟩
    refine ⟨hdet_iff.mpr hA₀, ?_⟩
    rw [strataSchurMatrix_leviFrobGauge p P₁ Q₁ P₂ Q₂ hA₀, originEvalMatrix_mul,
      originEvalMatrix_mul, hS₀, Matrix.mul_zero, Matrix.zero_mul]

/-- **First-Order Serre--Tate Jet Covariance of `strataSchurMatrix` on the Stratum**: when
`IsAnchoredStrataBlock A B C D`, every first-order Serre--Tate tangent matrix transforms at $X = 0$
by $(\mathrm{ev}_0 P_2)^{(p)} \cdot \mathrm{ev}_0(D_i S) \cdot \mathrm{ev}_0(Q_2^{-1})$. -/
theorem serreTateMatrixJet_strataSchurMatrix_leviFrobGauge {σ R m k : Type*} [CommRing R]
    (p : ℕ) [CharP R p] [Fact p.Prime] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (P₁ Q₁ : Matrix.GeneralLinearGroup m (MvPowerSeries σ R))
    (P₂ Q₂ : Matrix.GeneralLinearGroup k (MvPowerSeries σ R)) (i : σ)
    {A : Matrix m m (MvPowerSeries σ R)} {B : Matrix m k (MvPowerSeries σ R)}
    {C : Matrix k m (MvPowerSeries σ R)} {D : Matrix k k (MvPowerSeries σ R)}
    (h : IsAnchoredStrataBlock A B C D) :
    serreTateMatrixJet i
        (strataSchurMatrix (frobMatrix p P₁.val * A * Q₁.inv) (frobMatrix p P₁.val * B * Q₂.inv)
          (frobMatrix p P₂.val * C * Q₁.inv) (frobMatrix p P₂.val * D * Q₂.inv)) =
      frobMatrix p (originEvalMatrix P₂.val) *
        serreTateMatrixJet i (strataSchurMatrix A B C D) * originEvalMatrix Q₂.inv := by
  rw [serreTateMatrixJet_def, strataSchurMatrix_leviFrobGauge p P₁ Q₁ P₂ Q₂ h.1,
    serreTateMatrixDeriv_mul, serreTateMatrixDeriv_mul,
    serreTateMatrixDeriv_frobMatrix_eq_zero p i P₂.val, Matrix.zero_mul, zero_add,
    originEvalMatrix_add, originEvalMatrix_mul, originEvalMatrix_mul, originEvalMatrix_mul,
    originEvalMatrix_mul, h.2, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    originEvalMatrix_frobMatrix, serreTateMatrixJet_def]

/-- **First-Order Serre--Tate Jet Covariance of `strataHasseSeries` under Two-Sided Levi Gauge**:
when `originEval (strataHasseSeries A B C D) = 0`, the first-order Serre--Tate jet transforms by
the unit scalar $\det(\mathrm{ev}_0 P_2)^p \cdot \det(\mathrm{ev}_0 Q_2^{-1})$. -/
theorem originEval_serreTateDeriv_strataHasseSeries_levi {σ R m k : Type*} [CommRing R]
    (p : ℕ) [CharP R p] [Fact p.Prime] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (P₁ Q₁ : Matrix.GeneralLinearGroup m (MvPowerSeries σ R))
    (P₂ Q₂ : Matrix.GeneralLinearGroup k (MvPowerSeries σ R)) (i : σ)
    {A : Matrix m m (MvPowerSeries σ R)} (hA₀ : IsUnit (originEvalMatrix A).det)
    {B : Matrix m k (MvPowerSeries σ R)} {C : Matrix k m (MvPowerSeries σ R)}
    {D : Matrix k k (MvPowerSeries σ R)}
    (hH₀ : originEval (strataHasseSeries A B C D) = 0) :
    originEval (serreTateDeriv i
        (strataHasseSeries (frobMatrix p P₁.val * A * Q₁.inv) (frobMatrix p P₁.val * B * Q₂.inv)
          (frobMatrix p P₂.val * C * Q₁.inv) (frobMatrix p P₂.val * D * Q₂.inv))) =
      (originEvalMatrix P₂.val).det ^ p *
        originEval (serreTateDeriv i (strataHasseSeries A B C D)) *
        (originEvalMatrix Q₂.inv).det := by
  rw [strataHasseSeries_leviFrobGauge p P₁ Q₁ P₂ Q₂ hA₀, mul_assoc,
    serreTateDeriv_pow_charP_mul p i P₂.val.det, serreTateDeriv_mul,
    map_mul, map_add, map_mul, map_mul, hH₀, zero_mul, add_zero, map_pow,
    det_originEvalMatrix, det_originEvalMatrix, ← mul_assoc]

/-- Gauge invariance of first-order Serre--Tate nonvanishing of `strataHasseSeries` under
two-sided Frobenius-Levi transformations along the stratum. -/
theorem originEval_serreTateDeriv_strataHasseSeries_levi_eq_zero_iff {σ R m k : Type*}
    [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (P₁ Q₁ : Matrix.GeneralLinearGroup m (MvPowerSeries σ R))
    (P₂ Q₂ : Matrix.GeneralLinearGroup k (MvPowerSeries σ R)) (i : σ)
    {A : Matrix m m (MvPowerSeries σ R)} (hA₀ : IsUnit (originEvalMatrix A).det)
    {B : Matrix m k (MvPowerSeries σ R)} {C : Matrix k m (MvPowerSeries σ R)}
    {D : Matrix k k (MvPowerSeries σ R)}
    (hH₀ : originEval (strataHasseSeries A B C D) = 0) :
    originEval (serreTateDeriv i
        (strataHasseSeries (frobMatrix p P₁.val * A * Q₁.inv) (frobMatrix p P₁.val * B * Q₂.inv)
          (frobMatrix p P₂.val * C * Q₁.inv) (frobMatrix p P₂.val * D * Q₂.inv))) = 0 ↔
      originEval (serreTateDeriv i (strataHasseSeries A B C D)) = 0 := by
  have hP : IsUnit ((originEvalMatrix P₂.val).det ^ p) := by
    apply IsUnit.pow p
    rw [← isUnit_det_iff_isUnit_det_originEvalMatrix]
    exact (Matrix.isUnit_iff_isUnit_det P₂.val).mp P₂.isUnit
  have hQ : IsUnit (originEvalMatrix Q₂.inv).det := by
    rw [← isUnit_det_iff_isUnit_det_originEvalMatrix]
    exact (Matrix.isUnit_iff_isUnit_det Q₂.inv).mp (Q₂⁻¹).isUnit
  rw [originEval_serreTateDeriv_strataHasseSeries_levi p P₁ Q₁ P₂ Q₂ i hA₀ hH₀,
    mul_right_comm, (hP.mul hQ).mul_right_eq_zero]

/-- **Upper Block-Parabolic Verschiebung Covariance on Adapted Partial-Rank Strata**:
for any formal upper-parabolic gauge $g = \mathrm{fromBlocksUpperGL}\,P_1\,N\,P_2 \in
\mathrm{GL}_{m \oplus k}(R[\![ X_\sigma ]\!])$ acting on a formal block deformation
with `IsUnit (originEvalMatrix A).det` and `originEvalMatrix C = 0`, the transformed blocks
`(g ·_V M)` retain an invertible $(1, 1)$ anchor block and their `strataHasseSeries` differs from
`strataHasseSeries A B C D` by a formal unit $u$ with origin value
`originEval u = (originEvalMatrix P₂.val).det ^ (p - 1)`. -/
theorem strataHasseSeries_verschiebungConj_upperParabolic {σ R m k : Type*} [CommRing R]
    (p : ℕ) [CharP R p] [Fact p.Prime]
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (P₁ : Matrix.GeneralLinearGroup m (MvPowerSeries σ R))
    (N : Matrix m k (MvPowerSeries σ R))
    (P₂ : Matrix.GeneralLinearGroup k (MvPowerSeries σ R))
    {A : Matrix m m (MvPowerSeries σ R)} (hA₀ : IsUnit (originEvalMatrix A).det)
    (B : Matrix m k (MvPowerSeries σ R))
    {C : Matrix k m (MvPowerSeries σ R)} (hC₀ : originEvalMatrix C = 0)
    (D : Matrix k k (MvPowerSeries σ R)) :
    let M' := verschiebungConj p (fromBlocksUpperGL P₁ N P₂) (Matrix.fromBlocks A B C D)
    IsUnit (originEvalMatrix M'.toBlocks₁₁).det ∧
      ∃ u : (MvPowerSeries σ R)ˣ,
        originEval (u : MvPowerSeries σ R) = (originEvalMatrix P₂.val).det ^ (p - 1) ∧
          strataHasseSeries M'.toBlocks₁₁ M'.toBlocks₁₂ M'.toBlocks₂₁ M'.toBlocks₂₂ =
            (u : MvPowerSeries σ R) * strataHasseSeries A B C D := by
  intro M'
  have hM'_blocks :
      M' = Matrix.fromBlocks
        ((frobMatrix p P₁.val * A + frobMatrix p N * C) * P₁.inv)
        ((frobMatrix p P₁.val * A + frobMatrix p N * C) * (-(P₁.inv * N * P₂.inv)) +
          (frobMatrix p P₁.val * B + frobMatrix p N * D) * P₂.inv)
        (frobMatrix p P₂.val * C * P₁.inv)
        (frobMatrix p P₂.val * C * (-(P₁.inv * N * P₂.inv)) +
          frobMatrix p P₂.val * D * P₂.inv) := by
    change frobMatrix p (Matrix.fromBlocks P₁.val N 0 P₂.val) * Matrix.fromBlocks A B C D *
        Matrix.fromBlocks P₁.inv (-(P₁.inv * N * P₂.inv)) 0 P₂.inv = _
    rw [frobMatrix_fromBlocks, frobMatrix_zero]
    simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
  have h11_ev :
      originEvalMatrix M'.toBlocks₁₁ =
        frobMatrix p (originEvalMatrix P₁.val) * originEvalMatrix A * originEvalMatrix P₁.inv := by
    rw [hM'_blocks]
    change originEvalMatrix ((frobMatrix p P₁.val * A + frobMatrix p N * C) * P₁.inv) = _
    rw [originEvalMatrix_mul, originEvalMatrix_add, originEvalMatrix_mul, originEvalMatrix_mul,
      hC₀, Matrix.mul_zero, add_zero, originEvalMatrix_frobMatrix]
  have hP1_det_inv : (originEvalMatrix P₁.val).det * (originEvalMatrix P₁.inv).det = 1 := by
    rw [← Matrix.det_mul, ← originEvalMatrix_mul, P₁.val_inv, originEvalMatrix_one, Matrix.det_one]
  have hp : p = p - 1 + 1 := (Nat.sub_add_cancel (Fact.out : p.Prime).one_le).symm
  have h11_det_ev :
      (originEvalMatrix M'.toBlocks₁₁).det =
        (originEvalMatrix P₁.val).det ^ (p - 1) * (originEvalMatrix A).det := by
    rw [h11_ev, Matrix.det_mul, Matrix.det_mul, frobMatrix_det]
    calc
      (originEvalMatrix P₁.val).det ^ p * (originEvalMatrix A).det *
          (originEvalMatrix P₁.inv).det =
          (originEvalMatrix P₁.val).det ^ (p - 1) *
            ((originEvalMatrix P₁.val).det * (originEvalMatrix P₁.inv).det) *
            (originEvalMatrix A).det := by
        conv_lhs => rw [hp, pow_succ]
        ring
      _ = (originEvalMatrix P₁.val).det ^ (p - 1) * (originEvalMatrix A).det := by
        rw [hP1_det_inv, mul_one]
  have hP1_unit : IsUnit ((originEvalMatrix P₁.val).det ^ (p - 1)) := by
    apply IsUnit.pow (p - 1)
    rw [← isUnit_det_iff_isUnit_det_originEvalMatrix]
    exact (Matrix.isUnit_iff_isUnit_det P₁.val).mp P₁.isUnit
  have h11_unit_0 : IsUnit (originEvalMatrix M'.toBlocks₁₁).det := by
    rw [h11_det_ev]
    exact hP1_unit.mul hA₀
  refine ⟨h11_unit_0, ?_⟩
  have h11_unit : IsUnit M'.toBlocks₁₁.det :=
    (isUnit_det_iff_isUnit_det_originEvalMatrix M'.toBlocks₁₁).mpr h11_unit_0
  have hA_unit : IsUnit A.det := (isUnit_det_iff_isUnit_det_originEvalMatrix A).mpr hA₀
  have hg_det : (fromBlocksUpperGL P₁ N P₂).val.det = P₁.val.det * P₂.val.det := by
    change (Matrix.fromBlocks P₁.val N 0 P₂.val).det = _
    exact Matrix.det_fromBlocks_zero₂₁ P₁.val N P₂.val
  have hP1_series_unit : IsUnit (P₁.val.det ^ (p - 1)) :=
    IsUnit.pow (p - 1) ((Matrix.isUnit_iff_isUnit_det P₁.val).mp P₁.isUnit)
  have hP2_series_unit : IsUnit (P₂.val.det ^ (p - 1)) :=
    IsUnit.pow (p - 1) ((Matrix.isUnit_iff_isUnit_det P₂.val).mp P₂.isUnit)
  let u1 := h11_unit.unit
  let uNum := (hP1_series_unit.mul (hP2_series_unit.mul hA_unit)).unit
  let u : (MvPowerSeries σ R)ˣ := u1⁻¹ * uNum
  refine ⟨u, ?_, ?_⟩
  · have hu_mul :
        originEval (u1 : MvPowerSeries σ R) * originEval (u : MvPowerSeries σ R) =
          originEval (uNum : MvPowerSeries σ R) := by
      rw [← map_mul]
      congr 1
      change (u1 : MvPowerSeries σ R) * ((u1⁻¹ * uNum : (MvPowerSeries σ R)ˣ) :
        MvPowerSeries σ R) = _
      rw [Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul]
    have hu1_ev :
        originEval (u1 : MvPowerSeries σ R) =
          (originEvalMatrix P₁.val).det ^ (p - 1) * (originEvalMatrix A).det := by
      change originEval M'.toBlocks₁₁.det = _
      rw [← det_originEvalMatrix, h11_det_ev]
    have huNum_ev :
        originEval (uNum : MvPowerSeries σ R) =
          ((originEvalMatrix P₁.val).det ^ (p - 1) * (originEvalMatrix A).det) *
            (originEvalMatrix P₂.val).det ^ (p - 1) := by
      change originEval (P₁.val.det ^ (p - 1) * (P₂.val.det ^ (p - 1) * A.det)) = _
      rw [map_mul, map_mul, map_pow, map_pow, det_originEvalMatrix, det_originEvalMatrix,
        det_originEvalMatrix]
      ring
    rw [hu1_ev, huNum_ev] at hu_mul
    exact (hP1_unit.mul hA₀).mul_left_cancel hu_mul
  · have hM'_eta : Matrix.fromBlocks M'.toBlocks₁₁ M'.toBlocks₁₂ M'.toBlocks₂₁ M'.toBlocks₂₂ = M' :=
      Matrix.fromBlocks_toBlocks M'
    have hdet_lhs :
        M'.det = M'.toBlocks₁₁.det *
          strataHasseSeries M'.toBlocks₁₁ M'.toBlocks₁₂ M'.toBlocks₂₁ M'.toBlocks₂₂ := by
      rw [← det_fromBlocks_eq_mul_strataHasseSeries h11_unit_0, hM'_eta]
    have hdet_rhs :
        M'.det = (uNum : MvPowerSeries σ R) * strataHasseSeries A B C D := by
      change (verschiebungConj p (fromBlocksUpperGL P₁ N P₂) (Matrix.fromBlocks A B C D)).det = _
      rw [verschiebungConj_det, hg_det, mul_pow, det_fromBlocks_eq_mul_strataHasseSeries hA₀]
      change P₁.val.det ^ (p - 1) * P₂.val.det ^ (p - 1) *
          (A.det * strataHasseSeries A B C D) =
        (P₁.val.det ^ (p - 1) * (P₂.val.det ^ (p - 1) * A.det)) * strataHasseSeries A B C D
      ring
    have hmul_eq :
        M'.toBlocks₁₁.det *
            strataHasseSeries M'.toBlocks₁₁ M'.toBlocks₁₂ M'.toBlocks₂₁ M'.toBlocks₂₂ =
          M'.toBlocks₁₁.det * ((u : MvPowerSeries σ R) * strataHasseSeries A B C D) := by
      rw [← hdet_lhs, hdet_rhs]
      change (uNum : MvPowerSeries σ R) * strataHasseSeries A B C D =
        (u1 : MvPowerSeries σ R) *
          (((u1⁻¹ * uNum : (MvPowerSeries σ R)ˣ) : MvPowerSeries σ R) *
            strataHasseSeries A B C D)
      rw [Units.val_mul, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
    exact h11_unit.mul_left_cancel hmul_eq

end LeviAndParabolicGauge

/-! ### Part 4: First-Order Serre--Tate Differential & Corank-1 Katz--Goldring--Koskivirta Law -/

section CorankOneDifferential

/-- Entrywise Serre--Tate derivative of the nonsingular matrix inverse $A^{-1}$ whenever
`IsUnit (originEvalMatrix A).det`:
$D_i(A^{-1}) = -A^{-1}\,D_i(A)\,A^{-1}$. -/
theorem serreTateMatrixDeriv_inv_of_isUnit_originEval {σ R m : Type*} [CommRing R]
    [Fintype m] [DecidableEq m] (i : σ) {A : Matrix m m (MvPowerSeries σ R)}
    (hA₀ : IsUnit (originEvalMatrix A).det) :
    serreTateMatrixDeriv i A⁻¹ = -A⁻¹ * serreTateMatrixDeriv i A * A⁻¹ := by
  have hgl := mapMatrix_gl_inv (serreTateDeriv i) (anchorGLOfOriginUnit hA₀)
  simpa only [serreTateMatrixDeriv_def, anchorGLOfOriginUnit_val, anchorGLOfOriginUnit_inv]
    using hgl

/-- First-order Serre--Tate tangent matrix of $A^{-1}$ at the origin:
$\mathrm{ev}_0(D_i(A^{-1})) = -A_0^{-1}\,\mathrm{ev}_0(D_i A)\,A_0^{-1}$. -/
theorem serreTateMatrixJet_inv_of_isUnit_originEval {σ R m : Type*} [CommRing R]
    [Fintype m] [DecidableEq m] (i : σ) {A : Matrix m m (MvPowerSeries σ R)}
    (hA₀ : IsUnit (originEvalMatrix A).det) :
    serreTateMatrixJet i A⁻¹ =
      -(originEvalMatrix A)⁻¹ * serreTateMatrixJet i A * (originEvalMatrix A)⁻¹ := by
  have hneg : originEvalMatrix (-A⁻¹) = -originEvalMatrix A⁻¹ := by
    ext r c
    exact map_neg originEval (A⁻¹ r c)
  rw [serreTateMatrixJet_def, serreTateMatrixDeriv_inv_of_isUnit_originEval i hA₀,
    originEvalMatrix_mul, originEvalMatrix_mul, hneg,
    originEvalMatrix_inv_of_isUnit_originEval hA₀, serreTateMatrixJet_def]

/-- Exact Serre--Tate matrix derivative of `strataSchurMatrix A B C D` across the formal torus
whenever `IsUnit (originEvalMatrix A).det`. -/
theorem serreTateMatrixDeriv_strataSchurMatrix {σ R m k : Type*} [CommRing R]
    [Fintype m] [DecidableEq m] (i : σ)
    {A : Matrix m m (MvPowerSeries σ R)} (hA₀ : IsUnit (originEvalMatrix A).det)
    (B : Matrix m k (MvPowerSeries σ R)) (C : Matrix k m (MvPowerSeries σ R))
    (D : Matrix k k (MvPowerSeries σ R)) :
    serreTateMatrixDeriv i (strataSchurMatrix A B C D) =
      serreTateMatrixDeriv i D -
        serreTateMatrixDeriv i C * A⁻¹ * B +
        C * A⁻¹ * serreTateMatrixDeriv i A * A⁻¹ * B -
        C * A⁻¹ * serreTateMatrixDeriv i B := by
  rw [strataSchurMatrix_eq_sub, serreTateMatrixDeriv_def, mapMatrix_sub, mapMatrix_mul,
    mapMatrix_mul, ← serreTateMatrixDeriv_def, ← serreTateMatrixDeriv_def,
    ← serreTateMatrixDeriv_def, ← serreTateMatrixDeriv_def,
    serreTateMatrixDeriv_inv_of_isUnit_originEval i hA₀]
  simp only [Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  abel

/-- **First-Order Serre--Tate Tangent Matrix of `strataSchurMatrix` at the Origin**:
for $A_0 = \mathrm{ev}_0(A)$ invertible, $\mathrm{ev}_0(D_i(D - C A^{-1} B))$ expands explicitly as
$D'_i - C'_i A_0^{-1} B_0 + C_0 A_0^{-1} A'_i A_0^{-1} B_0 - C_0 A_0^{-1} B'_i$. -/
theorem serreTateMatrixJet_strataSchurMatrix {σ R m k : Type*} [CommRing R]
    [Fintype m] [DecidableEq m] (i : σ)
    {A : Matrix m m (MvPowerSeries σ R)} (hA₀ : IsUnit (originEvalMatrix A).det)
    (B : Matrix m k (MvPowerSeries σ R)) (C : Matrix k m (MvPowerSeries σ R))
    (D : Matrix k k (MvPowerSeries σ R)) :
    serreTateMatrixJet i (strataSchurMatrix A B C D) =
      serreTateMatrixJet i D -
        serreTateMatrixJet i C * (originEvalMatrix A)⁻¹ * originEvalMatrix B +
        originEvalMatrix C * (originEvalMatrix A)⁻¹ * serreTateMatrixJet i A *
          (originEvalMatrix A)⁻¹ * originEvalMatrix B -
        originEvalMatrix C * (originEvalMatrix A)⁻¹ * serreTateMatrixJet i B := by
  have hsub : ∀ X Y : Matrix k k (MvPowerSeries σ R),
      originEvalMatrix (X - Y) = originEvalMatrix X - originEvalMatrix Y := by
    intro X Y
    ext r c
    exact map_sub originEval (X r c) (Y r c)
  rw [serreTateMatrixJet_def, serreTateMatrixDeriv_strataSchurMatrix i hA₀ B C D,
    hsub, originEvalMatrix_add, hsub]
  simp only [originEvalMatrix_mul, originEvalMatrix_inv_of_isUnit_originEval hA₀,
    serreTateMatrixJet_def]

/-- Simplified origin jet of `strataSchurMatrix` when `originEvalMatrix B = 0`. -/
theorem serreTateMatrixJet_strataSchurMatrix_of_B_zero {σ R m k : Type*} [CommRing R]
    [Fintype m] [DecidableEq m] (i : σ)
    {A : Matrix m m (MvPowerSeries σ R)} (hA₀ : IsUnit (originEvalMatrix A).det)
    {B : Matrix m k (MvPowerSeries σ R)} (hB₀ : originEvalMatrix B = 0)
    (C : Matrix k m (MvPowerSeries σ R)) (D : Matrix k k (MvPowerSeries σ R)) :
    serreTateMatrixJet i (strataSchurMatrix A B C D) =
      serreTateMatrixJet i D -
        originEvalMatrix C * (originEvalMatrix A)⁻¹ * serreTateMatrixJet i B := by
  rw [serreTateMatrixJet_strataSchurMatrix i hA₀ B C D, hB₀]
  simp only [Matrix.mul_zero, sub_zero, add_zero]

/-- Simplified origin jet of `strataSchurMatrix` when `originEvalMatrix C = 0`. -/
theorem serreTateMatrixJet_strataSchurMatrix_of_C_zero {σ R m k : Type*} [CommRing R]
    [Fintype m] [DecidableEq m] (i : σ)
    {A : Matrix m m (MvPowerSeries σ R)} (hA₀ : IsUnit (originEvalMatrix A).det)
    (B : Matrix m k (MvPowerSeries σ R))
    {C : Matrix k m (MvPowerSeries σ R)} (hC₀ : originEvalMatrix C = 0)
    (D : Matrix k k (MvPowerSeries σ R)) :
    serreTateMatrixJet i (strataSchurMatrix A B C D) =
      serreTateMatrixJet i D -
        serreTateMatrixJet i C * (originEvalMatrix A)⁻¹ * originEvalMatrix B := by
  rw [serreTateMatrixJet_strataSchurMatrix i hA₀ B C D, hC₀]
  simp only [Matrix.zero_mul, add_zero, sub_zero]

/-- On an anchored partial-rank stratum (`IsAnchoredStrataBlock A B C D`, nonempty $k$), the
first-order Serre--Tate derivative of `(Matrix.fromBlocks A B C D).det` at the origin equals
`(originEvalMatrix A).det * originEval (serreTateDeriv i (strataHasseSeries A B C D))`. -/
theorem originEval_serreTateDeriv_det_fromBlocks_of_strata {σ R m k : Type*} [CommRing R]
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] [Nonempty k] (i : σ)
    {A : Matrix m m (MvPowerSeries σ R)} {B : Matrix m k (MvPowerSeries σ R)}
    {C : Matrix k m (MvPowerSeries σ R)} {D : Matrix k k (MvPowerSeries σ R)}
    (h : IsAnchoredStrataBlock A B C D) :
    originEval (serreTateDeriv i (Matrix.fromBlocks A B C D).det) =
      (originEvalMatrix A).det *
        originEval (serreTateDeriv i (strataHasseSeries A B C D)) := by
  rw [det_fromBlocks_eq_mul_strataHasseSeries h.1 B C D, serreTateDeriv_mul, map_add,
    map_mul, map_mul, h.originEval_strataHasseSeries_eq_zero, mul_zero, zero_add,
    det_originEvalMatrix]

/-- In corank $1$ (`[Unique k]`), `strataHasseSeries` coincides with the single entry of
`strataSchurMatrix` at `(default, default)`. -/
theorem strataHasseSeries_unique {σ R m k : Type*} [CommRing R]
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] [Unique k]
    (A : Matrix m m (MvPowerSeries σ R)) (B : Matrix m k (MvPowerSeries σ R))
    (C : Matrix k m (MvPowerSeries σ R)) (D : Matrix k k (MvPowerSeries σ R)) :
    strataHasseSeries A B C D = strataSchurMatrix A B C D default default := by
  rw [strataHasseSeries_def, Matrix.det_unique]

/-- **Corank-$1$ Katz--Goldring--Koskivirta First-Order Differential Formula (`Unique k`)**:
when `IsAnchoredStrataBlock A B C D` holds on a $1 \times 1$ Schur complement (`[Unique k]`),
$\mathrm{ev}_0(D_i(\det(\mathrm{fromBlocks}\,A\,B\,C\,D)))$ equals $\det(\mathrm{ev}_0 A)$ times
the explicit scalar Schur tangent jet at `(default, default)`. -/
theorem originEval_serreTateDeriv_det_fromBlocks_unique {σ R m k : Type*} [CommRing R]
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] [Unique k] (i : σ)
    {A : Matrix m m (MvPowerSeries σ R)} {B : Matrix m k (MvPowerSeries σ R)}
    {C : Matrix k m (MvPowerSeries σ R)} {D : Matrix k k (MvPowerSeries σ R)}
    (h : IsAnchoredStrataBlock A B C D) :
    originEval (serreTateDeriv i (Matrix.fromBlocks A B C D).det) =
      (originEvalMatrix A).det *
        (originEval (serreTateDeriv i (D default default)) -
          (serreTateMatrixJet i C * (originEvalMatrix A)⁻¹ * originEvalMatrix B)
            default default +
          (originEvalMatrix C * (originEvalMatrix A)⁻¹ * serreTateMatrixJet i A *
              (originEvalMatrix A)⁻¹ * originEvalMatrix B)
            default default -
          (originEvalMatrix C * (originEvalMatrix A)⁻¹ * serreTateMatrixJet i B)
            default default) := by
  rw [originEval_serreTateDeriv_det_fromBlocks_of_strata i h, strataHasseSeries_unique]
  congr 1
  change serreTateMatrixJet i (strataSchurMatrix A B C D) default default = _
  rw [serreTateMatrixJet_strataSchurMatrix i h.1 B C D]
  simp only [Matrix.sub_apply, Matrix.add_apply]
  rw [serreTateMatrixJet_def, originEvalMatrix_apply, serreTateMatrixDeriv_apply]

/-- **Corank-$1$ Katz--Goldring--Koskivirta Differential Formula (`k = Unit`)**:
explicit expansion of `originEval (serreTateDeriv i (Matrix.fromBlocks A B C D).det)` in terms of
`originEval (serreTateDeriv i (D () ()))` and the off-diagonal coupling jets. -/
theorem originEval_serreTateDeriv_det_fromBlocks_unit {σ R m : Type*} [CommRing R]
    [Fintype m] [DecidableEq m] (i : σ)
    {A : Matrix m m (MvPowerSeries σ R)} {B : Matrix m Unit (MvPowerSeries σ R)}
    {C : Matrix Unit m (MvPowerSeries σ R)} {D : Matrix Unit Unit (MvPowerSeries σ R)}
    (h : IsAnchoredStrataBlock A B C D) :
    originEval (serreTateDeriv i (Matrix.fromBlocks A B C D).det) =
      (originEvalMatrix A).det *
        (originEval (serreTateDeriv i (D () ())) -
          (serreTateMatrixJet i C * (originEvalMatrix A)⁻¹ * originEvalMatrix B) () () +
          (originEvalMatrix C * (originEvalMatrix A)⁻¹ * serreTateMatrixJet i A *
              (originEvalMatrix A)⁻¹ * originEvalMatrix B) () () -
          (originEvalMatrix C * (originEvalMatrix A)⁻¹ * serreTateMatrixJet i B) () ()) :=
  originEval_serreTateDeriv_det_fromBlocks_unique i h

/-- **Corank-$1$ Katz--Goldring--Koskivirta Differential Formula (`k = Fin 1`)**:
explicit expansion of `originEval (serreTateDeriv i (Matrix.fromBlocks A B C D).det)` in terms of
`originEval (serreTateDeriv i (D 0 0))`. -/
theorem originEval_serreTateDeriv_det_fromBlocks_fin_one {σ R m : Type*} [CommRing R]
    [Fintype m] [DecidableEq m] (i : σ)
    {A : Matrix m m (MvPowerSeries σ R)} {B : Matrix m (Fin 1) (MvPowerSeries σ R)}
    {C : Matrix (Fin 1) m (MvPowerSeries σ R)} {D : Matrix (Fin 1) (Fin 1) (MvPowerSeries σ R)}
    (h : IsAnchoredStrataBlock A B C D) :
    originEval (serreTateDeriv i (Matrix.fromBlocks A B C D).det) =
      (originEvalMatrix A).det *
        (originEval (serreTateDeriv i (D 0 0)) -
          (serreTateMatrixJet i C * (originEvalMatrix A)⁻¹ * originEvalMatrix B) 0 0 +
          (originEvalMatrix C * (originEvalMatrix A)⁻¹ * serreTateMatrixJet i A *
              (originEvalMatrix A)⁻¹ * originEvalMatrix B) 0 0 -
          (originEvalMatrix C * (originEvalMatrix A)⁻¹ * serreTateMatrixJet i B) 0 0) :=
  originEval_serreTateDeriv_det_fromBlocks_unique i h

/-- When the special fiber is block-diagonal (`originEvalMatrix B = 0` and
`originEvalMatrix C = 0`), the corank-$1$ Hasse--Witt differential reduces to
`(originEvalMatrix A).det * originEval (serreTateDeriv i (D () ()))`. -/
theorem originEval_serreTateDeriv_det_fromBlocks_unit_of_diag_origin {σ R m : Type*} [CommRing R]
    [Fintype m] [DecidableEq m] (i : σ)
    {A : Matrix m m (MvPowerSeries σ R)} {B : Matrix m Unit (MvPowerSeries σ R)}
    {C : Matrix Unit m (MvPowerSeries σ R)} {D : Matrix Unit Unit (MvPowerSeries σ R)}
    (h : IsAnchoredStrataBlock A B C D)
    (hB₀ : originEvalMatrix B = 0) (hC₀ : originEvalMatrix C = 0) :
    originEval (serreTateDeriv i (Matrix.fromBlocks A B C D).det) =
      (originEvalMatrix A).det * originEval (serreTateDeriv i (D () ())) := by
  rw [originEval_serreTateDeriv_det_fromBlocks_unit i h, hB₀, hC₀]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply, sub_zero, add_zero]

end CorankOneDifferential

/-! ### Part 5: Unconditional Partial-Rank Strata Witnesses -/

section AnchoredStrataWitnesses

/-- Non-diagonal signature-$(1, 1)$ corank-$1$ block witness over $\mathbb{Z}/p\mathbb{Z}$ with
$A = 1$, $B = 1$, $C = 1$, and $D = q_{0,0} = 1 + X_{(0,0)}$, so $M_0 = \begin{pmatrix} 1 & 1 \\
1 & 1 \end{pmatrix}$ has nonzero off-diagonal coupling and exact Schur complement $X_{(0,0)}$. -/
noncomputable def unitNondiagStrataAnchor (p : ℕ) :
    Matrix Unit Unit (MvPowerSeries (UnitarySerreTateIdx 1 1) (ZMod p)) :=
  1

/-- Lower-right formal torus block $D = (q_{0,0})$ for the signature-$(1, 1)$ non-diagonal
corank-$1$ strata witness. -/
noncomputable def unitNondiagStrataLowerRight (p : ℕ) :
    Matrix Unit Unit (MvPowerSeries (UnitarySerreTateIdx 1 1) (ZMod p)) :=
  Matrix.of fun _ _ ↦ unitaryTorusParam 1 1 0 0

/-- Unconditional producer 1 for `IsAnchoredStrataBlock`: the non-diagonal signature-$(1, 1)$
corank-$1$ family over $\mathbb{Z}/p\mathbb{Z}$ satisfies `IsAnchoredStrataBlock` with
`strataHasseSeries = X_{(0,0)}` and unit Katz--Goldring--Koskivirta differential $= 1$. -/
theorem unitNondiagStrataWitness_anchored (p : ℕ) [Fact p.Prime] :
    IsAnchoredStrataBlock (unitNondiagStrataAnchor p) 1 1 (unitNondiagStrataLowerRight p) ∧
      strataHasseSeries (unitNondiagStrataAnchor p) 1 1 (unitNondiagStrataLowerRight p) =
        MvPowerSeries.X ((0 : Fin 1), (0 : Fin 1)) ∧
      originEval (serreTateDeriv ((0 : Fin 1), (0 : Fin 1))
        (Matrix.fromBlocks (unitNondiagStrataAnchor p) 1 1
          (unitNondiagStrataLowerRight p)).det) = 1 := by
  have hA₀ : IsUnit (originEvalMatrix (unitNondiagStrataAnchor p)).det := by
    rw [unitNondiagStrataAnchor, originEvalMatrix_one, Matrix.det_one]
    exact isUnit_one
  have hS :
      strataSchurMatrix (unitNondiagStrataAnchor p) 1 1 (unitNondiagStrataLowerRight p) =
        Matrix.of fun _ _ ↦ MvPowerSeries.X ((0 : Fin 1), (0 : Fin 1)) := by
    rw [strataSchurMatrix_def, unitNondiagStrataAnchor, schurComplement_one_anchor, Matrix.mul_one]
    ext a b
    cases a
    cases b
    rw [Matrix.sub_apply, unitNondiagStrataLowerRight, Matrix.of_apply, Matrix.one_apply_eq,
      unitaryTorusParam_def, serreTateTorusParam_def, add_sub_cancel_left, Matrix.of_apply]
  have hanch :
      IsAnchoredStrataBlock (unitNondiagStrataAnchor p) 1 1 (unitNondiagStrataLowerRight p) := by
    refine ⟨hA₀, ?_⟩
    rw [hS]
    ext a b
    rw [originEvalMatrix_apply, Matrix.of_apply, originEval_X, Matrix.zero_apply]
  have hH :
      strataHasseSeries (unitNondiagStrataAnchor p) 1 1 (unitNondiagStrataLowerRight p) =
        MvPowerSeries.X ((0 : Fin 1), (0 : Fin 1)) := by
    rw [strataHasseSeries_unique, hS, Matrix.of_apply]
  have hAdet : (originEvalMatrix (unitNondiagStrataAnchor p)).det = 1 := by
    rw [unitNondiagStrataAnchor, originEvalMatrix_one, Matrix.det_one]
  have hjet :
      originEval (serreTateDeriv ((0 : Fin 1), (0 : Fin 1))
        (Matrix.fromBlocks (unitNondiagStrataAnchor p) 1 1
          (unitNondiagStrataLowerRight p)).det) = 1 := by
    rw [originEval_serreTateDeriv_det_fromBlocks_of_strata ((0 : Fin 1), (0 : Fin 1)) hanch,
      hAdet, one_mul, hH, serreTateDeriv_X_self, originEval_torusParam]
  exact ⟨hanch, hH, hjet⟩

/-- Picard signature-$(2, 1)$ $2 \times 2$ formal torus anchor block
$\mathrm{diag}(q_{0,0}, q_{1,0})$ over $\mathbb{Z}/p\mathbb{Z}$. -/
noncomputable def sig21PicardStrataAnchor (p : ℕ) :
    Matrix (Fin 2) (Fin 2) (MvPowerSeries (UnitarySerreTateIdx 2 1) (ZMod p)) :=
  Matrix.diagonal ![unitaryTorusParam 2 1 0 0, unitaryTorusParam 2 1 1 0]

/-- Picard signature-$(2, 1)$ $1 \times 1$ lower-right perturbation
$X_{(0,0)} + 2 X_{(1,0)}$ over $\mathbb{Z}/p\mathbb{Z}$. -/
noncomputable def sig21PicardStrataLowerRight (p : ℕ) :
    Matrix Unit Unit (MvPowerSeries (UnitarySerreTateIdx 2 1) (ZMod p)) :=
  Matrix.of fun _ _ ↦
    MvPowerSeries.X ((0 : Fin 2), (0 : Fin 1)) +
      MvPowerSeries.C (2 : ZMod p) * MvPowerSeries.X ((1 : Fin 2), (0 : Fin 1))

/-- Unconditional producer 2 for `IsAnchoredStrataBlock`: the Picard signature-$(2, 1)$ rank-$2$,
corank-$1$ block family over $\mathbb{Z}/p\mathbb{Z}$ satisfies `IsAnchoredStrataBlock` with
directional Hasse jets $1$ along $(0, 0)$ and $2$ along $(1, 0)$. -/
theorem sig21PicardStrataWitness_anchored (p : ℕ) [Fact p.Prime] :
    IsAnchoredStrataBlock (sig21PicardStrataAnchor p) 0 0 (sig21PicardStrataLowerRight p) ∧
      originEval (serreTateDeriv ((0 : Fin 2), (0 : Fin 1))
        (Matrix.fromBlocks (sig21PicardStrataAnchor p) 0 0
          (sig21PicardStrataLowerRight p)).det) = 1 ∧
      originEval (serreTateDeriv ((1 : Fin 2), (0 : Fin 1))
        (Matrix.fromBlocks (sig21PicardStrataAnchor p) 0 0
          (sig21PicardStrataLowerRight p)).det) = 2 := by
  have hA₀_eq : originEvalMatrix (sig21PicardStrataAnchor p) = 1 := by
    ext i j
    fin_cases i
    · fin_cases j
      · simp [sig21PicardStrataAnchor, unitaryTorusParam_def]
      · simp [sig21PicardStrataAnchor]
    · fin_cases j
      · simp [sig21PicardStrataAnchor]
      · simp [sig21PicardStrataAnchor, unitaryTorusParam_def]
  have hA₀ : IsUnit (originEvalMatrix (sig21PicardStrataAnchor p)).det := by
    rw [hA₀_eq, Matrix.det_one]
    exact isUnit_one
  have hS :
      strataSchurMatrix (sig21PicardStrataAnchor p) 0 0 (sig21PicardStrataLowerRight p) =
        sig21PicardStrataLowerRight p := by
    rw [strataSchurMatrix_def, schurComplement_zero_right]
  have hanch :
      IsAnchoredStrataBlock (sig21PicardStrataAnchor p) 0 0 (sig21PicardStrataLowerRight p) := by
    refine ⟨hA₀, ?_⟩
    rw [hS]
    ext a b
    rw [originEvalMatrix_apply, sig21PicardStrataLowerRight, Matrix.of_apply, map_add, map_mul,
      originEval_X, originEval_X, mul_zero, add_zero, Matrix.zero_apply]
  have hne : ((1 : Fin 2), (0 : Fin 1)) ≠ ((0 : Fin 2), (0 : Fin 1)) := by decide
  have hjet0 :
      originEval (serreTateDeriv ((0 : Fin 2), (0 : Fin 1))
        (Matrix.fromBlocks (sig21PicardStrataAnchor p) 0 0
          (sig21PicardStrataLowerRight p)).det) = 1 := by
    rw [originEval_serreTateDeriv_det_fromBlocks_unit_of_diag_origin ((0 : Fin 2), (0 : Fin 1))
        hanch originEvalMatrix_zero originEvalMatrix_zero,
      hA₀_eq, Matrix.det_one, one_mul, sig21PicardStrataLowerRight, Matrix.of_apply,
      serreTateDeriv_add, serreTateDeriv_X_self, serreTateDeriv_C_mul,
      serreTateDeriv_X_of_ne hne, mul_zero, add_zero, originEval_torusParam]
  have hjet1 :
      originEval (serreTateDeriv ((1 : Fin 2), (0 : Fin 1))
        (Matrix.fromBlocks (sig21PicardStrataAnchor p) 0 0
          (sig21PicardStrataLowerRight p)).det) = 2 := by
    rw [originEval_serreTateDeriv_det_fromBlocks_unit_of_diag_origin ((1 : Fin 2), (0 : Fin 1))
        hanch originEvalMatrix_zero originEvalMatrix_zero,
      hA₀_eq, Matrix.det_one, one_mul, sig21PicardStrataLowerRight, Matrix.of_apply,
      serreTateDeriv_add, serreTateDeriv_X_of_ne hne.symm, zero_add, serreTateDeriv_C_mul,
      serreTateDeriv_X_self, map_mul, originEval_C, originEval_torusParam, mul_one]
  exact ⟨hanch, hjet0, hjet1⟩

end AnchoredStrataWitnesses

end NumberTheory.UnitaryShimura.HasseJetTransversality
