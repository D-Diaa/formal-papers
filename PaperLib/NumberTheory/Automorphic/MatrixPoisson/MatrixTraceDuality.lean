module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.NumberTheory.NumberField.ProductFormula

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Adelic Matrix Trace Self-Duality, Determinant Product Formula, and Finite-Level Fourier Analysis

Algebraic, adelic, and finite-congruence harmonic-analytic foundations for the matrix Poisson
summation method of R. Godement and H. Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes
in Mathematics, Vol. 260, Springer, 1972, Chapter I, §§1.1–1.2 and §12.1:

1. **Reduced trace self-duality on $M_n(R)$**: Over any commutative ring $R$, `tracePairing`
   is symmetric, $R$-bilinear, two-sided non-degenerate, transpose- and $\mathrm{GL}_n(R)$
   contragredient-invariant, inducing `tracePairingDualEquiv : M_n(R) ≃ₗ[R] Dual R (M_n(R))`.
2. **Adelic matrix ring and determinant product formula**: Over any number field $K$,
   `diagonalMatrixAdele` embeds $M_n(K)$ into `Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)`,
   characterizes units via `X.det ≠ 0`, and proves $|\det(\iota(X))|_{\mathbb{A}_K} \in \{0, 1\}$.
3. **Finite-congruence matrix Fourier and Poisson summation**: On `Matrix (Fin n) (Fin n) (ZMod q)`
   (`[NeZero q]`), `modMatrixChar` and `modMatrixFourier` satisfy character orthogonality,
   inversion, Plancherel, $\mathrm{GL}_n$-equivariance, biduality, and subgroup Poisson summation.
4. **Rank-$2$ non-abelian, division-subalgebra, and sharpness witnesses**: Non-commuting shear and
   quarter-turn matrices, $\mathbb{Q}[i] \hookrightarrow M_2(\mathbb{Q})$ (`imagQuadSubring`), and
   nilpotent $E_{0, 1}$ (`nilpotentUnitMatrix`) proving sharpness of $\det(X) \neq 0$.

## Main declarations

- `Automorphic.AdelicMatrixZeta.tracePairing`, `Automorphic.AdelicMatrixZeta.tracePairingBilin`,
  `Automorphic.AdelicMatrixZeta.tracePairingDualEquiv`,
  `Automorphic.AdelicMatrixZeta.tracePairing_eq_zero_forall_right_iff`,
  `Automorphic.AdelicMatrixZeta.tracePairing_glContragredient`
- `Automorphic.AdelicMatrixZeta.diagonalMatrixAdele`,
  `Automorphic.AdelicMatrixZeta.diagonalGLnAdele`,
  `Automorphic.AdelicMatrixZeta.norm_det_diagonalMatrixAdele_eq_one`,
  `Automorphic.AdelicMatrixZeta.norm_det_diagonalMatrixAdele_eq_zero_of_det_eq_zero`
- `Automorphic.AdelicMatrixZeta.modMatrixChar`, `Automorphic.AdelicMatrixZeta.modMatrixFourier`,
  `Automorphic.AdelicMatrixZeta.modMatrixFourier_inversion`,
  `Automorphic.AdelicMatrixZeta.modMatrixFourier_plancherel`,
  `Automorphic.AdelicMatrixZeta.modMatrixDualSubgroup`,
  `Automorphic.AdelicMatrixZeta.modMatrixFourier_poisson_addSubgroup`
- `Automorphic.AdelicMatrixZeta.upperShearGL`, `Automorphic.AdelicMatrixZeta.quarterTurnGL`,
  `Automorphic.AdelicMatrixZeta.imagQuadMatrix`, `Automorphic.AdelicMatrixZeta.imagQuadSubring`,
  `Automorphic.AdelicMatrixZeta.nilpotentUnitMatrix`
-/

@[expose] public section

open Matrix NumberField
open scoped Real

namespace Automorphic.AdelicMatrixZeta

/-! ### 1. Reduced trace bilinear pairing and self-duality on $M_n(R)$ -/
/-- Reduced trace bilinear pairing $(X, Y) \mapsto \mathrm{Tr}(X Y)$ on $M_n(R)$. -/
def tracePairing {n : ℕ} {R : Type*} [CommRing R] (X Y : Matrix (Fin n) (Fin n) R) : R :=
  (X * Y).trace

/-- Definitional unfolding of `tracePairing`. -/
theorem tracePairing_def {n : ℕ} {R : Type*} [CommRing R] (X Y : Matrix (Fin n) (Fin n) R) :
    tracePairing X Y = (X * Y).trace := rfl

/-- Symmetry of the reduced trace pairing: $\mathrm{Tr}(X Y) = \mathrm{Tr}(Y X)$. -/
theorem tracePairing_symm {n : ℕ} {R : Type*} [CommRing R] (X Y : Matrix (Fin n) (Fin n) R) :
    tracePairing X Y = tracePairing Y X := Matrix.trace_mul_comm X Y

/-- Left evaluation of `tracePairing` at the zero matrix vanishes. -/
@[scoped simp] theorem tracePairing_zero_left {n : ℕ} {R : Type*} [CommRing R]
    (Y : Matrix (Fin n) (Fin n) R) : tracePairing 0 Y = 0 := by
  rw [tracePairing_def, Matrix.zero_mul, Matrix.trace_zero]

/-- Right evaluation of `tracePairing` at the zero matrix vanishes. -/
@[scoped simp] theorem tracePairing_zero_right {n : ℕ} {R : Type*} [CommRing R]
    (X : Matrix (Fin n) (Fin n) R) : tracePairing X 0 = 0 := by
  rw [tracePairing_def, Matrix.mul_zero, Matrix.trace_zero]

/-- Left additivity of `tracePairing`. -/
theorem tracePairing_add_left {n : ℕ} {R : Type*} [CommRing R]
    (X₁ X₂ Y : Matrix (Fin n) (Fin n) R) :
    tracePairing (X₁ + X₂) Y = tracePairing X₁ Y + tracePairing X₂ Y := by
  simp only [tracePairing_def, Matrix.add_mul, Matrix.trace_add]

/-- Right additivity of `tracePairing`. -/
theorem tracePairing_add_right {n : ℕ} {R : Type*} [CommRing R]
    (X Y₁ Y₂ : Matrix (Fin n) (Fin n) R) :
    tracePairing X (Y₁ + Y₂) = tracePairing X Y₁ + tracePairing X Y₂ := by
  simp only [tracePairing_def, Matrix.mul_add, Matrix.trace_add]

/-- Left negation invariance of `tracePairing`. -/
theorem tracePairing_neg_left {n : ℕ} {R : Type*} [CommRing R] (X Y : Matrix (Fin n) (Fin n) R) :
    tracePairing (-X) Y = -tracePairing X Y := by
  simp only [tracePairing_def, Matrix.neg_mul, Matrix.trace_neg]

/-- Right negation invariance of `tracePairing`. -/
theorem tracePairing_neg_right {n : ℕ} {R : Type*} [CommRing R] (X Y : Matrix (Fin n) (Fin n) R) :
    tracePairing X (-Y) = -tracePairing X Y := by
  simp only [tracePairing_def, Matrix.mul_neg, Matrix.trace_neg]

/-- Left subtraction linearity of `tracePairing`. -/
theorem tracePairing_sub_left {n : ℕ} {R : Type*} [CommRing R]
    (X₁ X₂ Y : Matrix (Fin n) (Fin n) R) :
    tracePairing (X₁ - X₂) Y = tracePairing X₁ Y - tracePairing X₂ Y := by
  rw [sub_eq_add_neg, tracePairing_add_left, tracePairing_neg_left, ← sub_eq_add_neg]

/-- Right subtraction linearity of `tracePairing`. -/
theorem tracePairing_sub_right {n : ℕ} {R : Type*} [CommRing R]
    (X Y₁ Y₂ : Matrix (Fin n) (Fin n) R) :
    tracePairing X (Y₁ - Y₂) = tracePairing X Y₁ - tracePairing X Y₂ := by
  rw [sub_eq_add_neg, tracePairing_add_right, tracePairing_neg_right, ← sub_eq_add_neg]

/-- Left $R$-scalar linearity of `tracePairing`. -/
theorem tracePairing_smul_left {n : ℕ} {R : Type*} [CommRing R]
    (r : R) (X Y : Matrix (Fin n) (Fin n) R) : tracePairing (r • X) Y = r * tracePairing X Y := by
  simp only [tracePairing_def, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-- Right $R$-scalar linearity of `tracePairing`. -/
theorem tracePairing_smul_right {n : ℕ} {R : Type*} [CommRing R]
    (r : R) (X Y : Matrix (Fin n) (Fin n) R) : tracePairing X (r • Y) = r * tracePairing X Y := by
  simp only [tracePairing_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- Pairing with the identity matrix on the left recovers `Matrix.trace`. -/
@[scoped simp] theorem tracePairing_one_left {n : ℕ} {R : Type*} [CommRing R]
    (Y : Matrix (Fin n) (Fin n) R) : tracePairing 1 Y = Y.trace := by
  rw [tracePairing_def, Matrix.one_mul]

/-- Pairing with the identity matrix on the right recovers `Matrix.trace`. -/
@[scoped simp] theorem tracePairing_one_right {n : ℕ} {R : Type*} [CommRing R]
    (X : Matrix (Fin n) (Fin n) R) : tracePairing X 1 = X.trace := by
  rw [tracePairing_def, Matrix.mul_one]

/-- Pairing `X` on the right with the matrix unit $E_{j, i}$ extracts $X_{i, j}$. -/
@[scoped simp] theorem tracePairing_single_right {n : ℕ} {R : Type*} [CommRing R]
    (X : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    tracePairing X (Matrix.single j i 1) = X i j := by
  rw [tracePairing_symm, tracePairing_def, Matrix.trace_single_mul, one_smul]

/-- Pairing the matrix unit $E_{i, j}$ on the left with `Y` extracts $Y_{j, i}$. -/
@[scoped simp] theorem tracePairing_single_left {n : ℕ} {R : Type*} [CommRing R]
    (Y : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    tracePairing (Matrix.single i j 1) Y = Y j i := by
  rw [tracePairing_def, Matrix.trace_single_mul, one_smul]

/-- Dual-basis pairing formula between scaled matrix units $a E_{i, j}$ and $b E_{k, l}$. -/
theorem tracePairing_single_single {n : ℕ} {R : Type*} [CommRing R] (i j k l : Fin n) (a b : R) :
    tracePairing (Matrix.single i j a) (Matrix.single k l b) =
      if j = k ∧ i = l then a * b else 0 := by
  rw [tracePairing_def, Matrix.trace_single_mul, smul_eq_mul, Matrix.single_apply]
  simp only [eq_comm (a := k), eq_comm (a := l), mul_ite, mul_zero]

/-- Right non-degeneracy of `tracePairing` over any commutative ring $R$. -/
theorem tracePairing_eq_zero_forall_right_iff {n : ℕ} {R : Type*} [CommRing R]
    {X : Matrix (Fin n) (Fin n) R} :
    (∀ Y : Matrix (Fin n) (Fin n) R, tracePairing X Y = 0) ↔ X = 0 :=
  ⟨fun h ↦ Matrix.ext fun i j ↦ by rw [← tracePairing_single_right X i j, h, Matrix.zero_apply],
   fun h Y ↦ by rw [h, tracePairing_zero_left]⟩

/-- Left non-degeneracy of `tracePairing` over any commutative ring $R$. -/
theorem tracePairing_eq_zero_forall_left_iff {n : ℕ} {R : Type*} [CommRing R]
    {Y : Matrix (Fin n) (Fin n) R} :
    (∀ X : Matrix (Fin n) (Fin n) R, tracePairing X Y = 0) ↔ Y = 0 :=
  ⟨fun h ↦ tracePairing_eq_zero_forall_right_iff.mp fun X ↦ by rw [tracePairing_symm, h],
   fun h X ↦ by rw [h, tracePairing_zero_right]⟩

/-- Extensionality of matrices in the first slot of `tracePairing`. -/
theorem tracePairing_ext_left {n : ℕ} {R : Type*} [CommRing R] {X₁ X₂ : Matrix (Fin n) (Fin n) R} :
    (∀ Y : Matrix (Fin n) (Fin n) R, tracePairing X₁ Y = tracePairing X₂ Y) ↔ X₁ = X₂ :=
  ⟨fun h ↦ sub_eq_zero.mp (tracePairing_eq_zero_forall_right_iff.mp fun Y ↦ by
      rw [tracePairing_sub_left, h Y, sub_self]),
   fun h _ ↦ h ▸ rfl⟩

/-- Extensionality of matrices in the second slot of `tracePairing`. -/
theorem tracePairing_ext_right {n : ℕ} {R : Type*} [CommRing R] {Y₁ Y₂ : Matrix (Fin n) (Fin n) R} :
    (∀ X : Matrix (Fin n) (Fin n) R, tracePairing X Y₁ = tracePairing X Y₂) ↔ Y₁ = Y₂ :=
  ⟨fun h ↦ sub_eq_zero.mp (tracePairing_eq_zero_forall_left_iff.mp fun X ↦ by
      rw [tracePairing_sub_right, h X, sub_self]),
   fun h _ ↦ h ▸ rfl⟩

/-- Transpose invariance of `tracePairing`: $\mathrm{Tr}(X^\top Y^\top) = \mathrm{Tr}(X Y)$. -/
@[scoped simp] theorem tracePairing_transpose {n : ℕ} {R : Type*} [CommRing R]
    (X Y : Matrix (Fin n) (Fin n) R) : tracePairing Xᵀ Yᵀ = tracePairing X Y :=
  Matrix.trace_transpose_mul X Y

/-- Associativity invariance (Frobenius property) of `tracePairing`. -/
theorem tracePairing_mul_assoc {n : ℕ} {R : Type*} [CommRing R]
    (X Y Z : Matrix (Fin n) (Fin n) R) : tracePairing (X * Y) Z = tracePairing X (Y * Z) := by
  rw [tracePairing_def, tracePairing_def, Matrix.mul_assoc]

/-- Functoriality of `tracePairing` under any ring homomorphism $f : R \to S$. -/
theorem map_tracePairing {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (X Y : Matrix (Fin n) (Fin n) R) :
    f (tracePairing X Y) = tracePairing (f.mapMatrix X) (f.mapMatrix Y) := by
  rw [tracePairing_def, tracePairing_def, ← map_mul f.mapMatrix, RingHom.mapMatrix_apply]
  exact AddMonoidHom.map_trace f (X * Y)

/-- Two-sided contragredient $\mathrm{GL}_n(R) \times \mathrm{GL}_n(R)$ invariance of the reduced
trace pairing: $\mathrm{Tr}((g X h^{-1})(h Y g^{-1})) = \mathrm{Tr}(X Y)$. -/
theorem tracePairing_glContragredient {n : ℕ} {R : Type*} [CommRing R]
    (g h : GL (Fin n) R) (X Y : Matrix (Fin n) (Fin n) R) :
    tracePairing (g.1 * X * h.1⁻¹) (h.1 * Y * g.1⁻¹) = tracePairing X Y := by
  rw [tracePairing_def, tracePairing_def, ← Matrix.coe_units_inv h, ← Matrix.coe_units_inv g]
  have hmid : g.1 * X * (h⁻¹).1 * (h.1 * Y * (g⁻¹).1) = g.1 * (X * Y) * (g⁻¹).1 := by
    calc
      g.1 * X * (h⁻¹).1 * (h.1 * Y * (g⁻¹).1) =
          g.1 * (X * ((h⁻¹).1 * h.1) * Y) * (g⁻¹).1 := by simp only [Matrix.mul_assoc]
      _ = g.1 * (X * Y) * (g⁻¹).1 := by rw [Units.inv_mul, Matrix.mul_one]
  rw [hmid]
  exact Matrix.trace_units_conj g (X * Y)

/-- Conjugation invariance of `tracePairing` under $g \in \mathrm{GL}_n(R)$. -/
theorem tracePairing_conj {n : ℕ} {R : Type*} [CommRing R]
    (g : GL (Fin n) R) (X Y : Matrix (Fin n) (Fin n) R) :
    tracePairing (g.1 * X * g.1⁻¹) (g.1 * Y * g.1⁻¹) = tracePairing X Y :=
  tracePairing_glContragredient g g X Y

/-- The reduced trace pairing bundled as an $R$-bilinear form on `Matrix (Fin n) (Fin n) R`. -/
def tracePairingBilin (n : ℕ) (R : Type*) [CommRing R] :
    LinearMap.BilinForm R (Matrix (Fin n) (Fin n) R) :=
  LinearMap.mk₂ R tracePairing
    tracePairing_add_left tracePairing_smul_left tracePairing_add_right tracePairing_smul_right

/-- Evaluation of `tracePairingBilin` agrees with `tracePairing`. -/
@[scoped simp] theorem tracePairingBilin_apply {n : ℕ} {R : Type*} [CommRing R]
    (X Y : Matrix (Fin n) (Fin n) R) : tracePairingBilin n R X Y = tracePairing X Y := rfl

/-- `tracePairingBilin` is a symmetric bilinear form over any commutative ring $R$. -/
theorem isSymm_tracePairingBilin (n : ℕ) (R : Type*) [CommRing R] :
    (tracePairingBilin n R).IsSymm := ⟨fun X Y ↦ tracePairing_symm X Y⟩

/-- `tracePairingBilin` is non-degenerate (left- and right-separating) over any `CommRing R`. -/
theorem nondegenerate_tracePairingBilin (n : ℕ) (R : Type*) [CommRing R] :
    (tracePairingBilin n R).Nondegenerate :=
  ⟨fun _ hX ↦ tracePairing_eq_zero_forall_right_iff.mp hX,
   fun _ hY ↦ tracePairing_eq_zero_forall_left_iff.mp hY⟩

/-- Explicit $R$-linear self-duality isomorphism
$M_n(R) \xrightarrow{\sim} \mathrm{Hom}_R(M_n(R), R)$ over any commutative ring $R$, sending $X$ to
$Y \mapsto \mathrm{Tr}(X Y)$ with inverse $\varphi \mapsto (\varphi(E_{j, i}))_{i, j}$. -/
def tracePairingDualEquiv (n : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin n) (Fin n) R ≃ₗ[R] Module.Dual R (Matrix (Fin n) (Fin n) R) where
  toLinearMap := tracePairingBilin n R
  invFun φ := Matrix.of fun i j ↦ φ (Matrix.single j i 1)
  left_inv X := by
    ext i j
    change tracePairing X (Matrix.single j i 1) = X i j
    exact tracePairing_single_right X i j
  right_inv φ := by
    ext Y
    change tracePairing (Matrix.of fun i j ↦ φ (Matrix.single j i 1)) Y = φ Y
    conv_rhs => rw [Matrix.matrix_eq_sum_single Y]
    rw [map_sum]
    simp_rw [map_sum]
    rw [tracePairing_def, Matrix.trace]
    simp_rw [Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsingle : Matrix.single k j (Y k j) = Y k j • Matrix.single k j (1 : R) := by
      ext a b
      simp only [Matrix.single_apply, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Matrix.of_apply, hsingle, map_smul, smul_eq_mul, mul_comm]

/-- Forward evaluation of `tracePairingDualEquiv` computes `tracePairing`. -/
@[scoped simp] theorem tracePairingDualEquiv_apply {n : ℕ} {R : Type*} [CommRing R]
    (X Y : Matrix (Fin n) (Fin n) R) : tracePairingDualEquiv n R X Y = tracePairing X Y := rfl

/-- Inverse evaluation of `tracePairingDualEquiv` reconstructs entries on matrix units. -/
@[scoped simp] theorem tracePairingDualEquiv_symm_apply {n : ℕ} {R : Type*} [CommRing R]
    (φ : Module.Dual R (Matrix (Fin n) (Fin n) R)) (i j : Fin n) :
    (tracePairingDualEquiv n R).symm φ i j = φ (Matrix.single j i 1) := rfl

/-! ### 2. Adelic matrix ring embedding and global determinant product formula -/
/-- Principal diagonal ring embedding $M_n(K) \hookrightarrow M_n(\mathbb{A}_K)$ over a number
field $K$ into `NumberField.AdeleRing (𝓞 K) K` (Godement–Jacquet §1.1 & §12.1). -/
noncomputable def diagonalMatrixAdele (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    Matrix (Fin n) (Fin n) K →+* Matrix (Fin n) (Fin n) (NumberField.AdeleRing (𝓞 K) K) :=
  (algebraMap K (NumberField.AdeleRing (𝓞 K) K)).mapMatrix

/-- Entrywise formula for `diagonalMatrixAdele`. -/
@[scoped simp] theorem diagonalMatrixAdele_apply {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (X : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    diagonalMatrixAdele n K X i j = algebraMap K (NumberField.AdeleRing (𝓞 K) K) (X i j) := rfl

/-- The principal diagonal embedding $M_n(K) \hookrightarrow M_n(\mathbb{A}_K)$ is injective. -/
theorem diagonalMatrixAdele_injective (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    Function.Injective (diagonalMatrixAdele n K) := fun _ _ hXY ↦
  Matrix.ext fun i j ↦
    NumberField.AdeleRing.algebraMap_injective (𝓞 K) K (congr_fun₂ hXY i j)

/-- Compatibility of `diagonalMatrixAdele` with `Matrix.trace`. -/
@[scoped simp] theorem trace_diagonalMatrixAdele {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (X : Matrix (Fin n) (Fin n) K) :
    (diagonalMatrixAdele n K X).trace = algebraMap K (NumberField.AdeleRing (𝓞 K) K) X.trace :=
  (AddMonoidHom.map_trace (algebraMap K (NumberField.AdeleRing (𝓞 K) K)) X).symm

/-- Compatibility of `diagonalMatrixAdele` with the reduced trace pairing `tracePairing`. -/
@[scoped simp]
theorem tracePairing_diagonalMatrixAdele {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (X Y : Matrix (Fin n) (Fin n) K) :
    tracePairing (diagonalMatrixAdele n K X) (diagonalMatrixAdele n K Y) =
      algebraMap K (NumberField.AdeleRing (𝓞 K) K) (tracePairing X Y) :=
  (map_tracePairing (algebraMap K (NumberField.AdeleRing (𝓞 K) K)) X Y).symm

/-- Compatibility of `diagonalMatrixAdele` with matrix transpose. -/
@[scoped simp] theorem transpose_diagonalMatrixAdele {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (X : Matrix (Fin n) (Fin n) K) :
    (diagonalMatrixAdele n K X)ᵀ = diagonalMatrixAdele n K Xᵀ := by
  ext i j
  rfl

/-- Compatibility of `diagonalMatrixAdele` with `Matrix.det`. -/
@[scoped simp] theorem det_diagonalMatrixAdele {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (X : Matrix (Fin n) (Fin n) K) :
    (diagonalMatrixAdele n K X).det = algebraMap K (NumberField.AdeleRing (𝓞 K) K) X.det :=
  ((algebraMap K (NumberField.AdeleRing (𝓞 K) K)).map_det X).symm

/-- Principal diagonal group homomorphism $\mathrm{GL}_n(K) \to \mathrm{GL}_n(\mathbb{A}_K)$
induced on matrix units by `diagonalMatrixAdele`. -/
noncomputable def diagonalGLnAdele (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    GL (Fin n) K →* GL (Fin n) (NumberField.AdeleRing (𝓞 K) K) :=
  Units.map (diagonalMatrixAdele n K).toMonoidHom

/-- Underlying matrix of `diagonalGLnAdele n K g`. -/
@[scoped simp] theorem coe_diagonalGLnAdele {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (g : GL (Fin n) K) :
    (diagonalGLnAdele n K g : Matrix (Fin n) (Fin n) (NumberField.AdeleRing (𝓞 K) K)) =
      diagonalMatrixAdele n K g.1 := rfl

/-- Injectivity of $\mathrm{GL}_n(K) \hookrightarrow \mathrm{GL}_n(\mathbb{A}_K)$. -/
theorem diagonalGLnAdele_injective (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    Function.Injective (diagonalGLnAdele n K) :=
  Units.map_injective (diagonalMatrixAdele_injective n K)

/-- Determinant compatibility for `diagonalGLnAdele`. -/
theorem det_diagonalGLnAdele {n : ℕ} {K : Type*} [Field K] [NumberField K] (g : GL (Fin n) K) :
    (diagonalGLnAdele n K g : Matrix (Fin n) (Fin n) (NumberField.AdeleRing (𝓞 K) K)).det =
      algebraMap K (NumberField.AdeleRing (𝓞 K) K) g.1.det := det_diagonalMatrixAdele g.1

private lemma nontrivial_adeleRing (K : Type*) [Field K] [NumberField K] :
    Nontrivial (NumberField.AdeleRing (𝓞 K) K) :=
  ⟨⟨algebraMap K (NumberField.AdeleRing (𝓞 K) K) 0,
    algebraMap K (NumberField.AdeleRing (𝓞 K) K) 1,
    fun h ↦ zero_ne_one (NumberField.AdeleRing.algebraMap_injective (𝓞 K) K h)⟩⟩

/-- Global-to-adelic invertibility criterion: $X \in M_n(K)$ becomes a unit in $M_n(\mathbb{A}_K)$
if and only if $\det(X) \neq 0$ in $K$. -/
theorem isUnit_diagonalMatrixAdele_iff {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (X : Matrix (Fin n) (Fin n) K) : IsUnit (diagonalMatrixAdele n K X) ↔ X.det ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, det_diagonalMatrixAdele]
  constructor
  · intro h hdet
    rw [hdet, map_zero] at h
    exact @not_isUnit_zero (NumberField.AdeleRing (𝓞 K) K) _ (nontrivial_adeleRing K) h
  · exact fun hdet ↦ (IsUnit.mk0 X.det hdet).map (algebraMap K (NumberField.AdeleRing (𝓞 K) K))

/-- **Godement–Jacquet Adelic Matrix Determinant Product Formula** (§12.1): for every nonsingular
global matrix $X \in M_n(K)$ ($\det(X) \neq 0$), the adelic norm of $\det(\iota(X))$ equals $1$. -/
theorem norm_det_diagonalMatrixAdele_eq_one {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {X : Matrix (Fin n) (Fin n) K} (hX : X.det ≠ 0) :
    ‖(diagonalMatrixAdele n K X).det‖ = 1 := by
  rw [det_diagonalMatrixAdele]
  exact NumberField.AdeleRing.norm_algebraMap_eq_one_of_ne_zero hX

/-- Every principal global element $g \in \mathrm{GL}_n(K)$ is unimodular in
$\mathrm{GL}_n(\mathbb{A}_K)$: $|\det(\iota(g))|_{\mathbb{A}_K} = 1$. -/
theorem norm_det_diagonalGLnAdele_eq_one {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (g : GL (Fin n) K) :
    ‖(diagonalGLnAdele n K g : Matrix (Fin n) (Fin n) (NumberField.AdeleRing (𝓞 K) K)).det‖ = 1 :=
  norm_det_diagonalMatrixAdele_eq_one (Matrix.isUnits_det_units g).ne_zero

/-- For any singular global matrix $X \in M_n(K)$ ($\det(X) = 0$), the adelic norm of
$\det(\iota(X))$ vanishes. -/
theorem norm_det_diagonalMatrixAdele_eq_zero_of_det_eq_zero
    {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {X : Matrix (Fin n) (Fin n) K} (hX : X.det = 0) :
    ‖(diagonalMatrixAdele n K X).det‖ = 0 := by
  rw [det_diagonalMatrixAdele, hX, map_zero]
  exact NumberField.AdeleRing.norm_eq_zero_of_not_isUnit
    (@not_isUnit_zero (NumberField.AdeleRing (𝓞 K) K) _ (nontrivial_adeleRing K))

/-- Complete global determinant modulus dichotomy on $M_n(K)$: either $\det(X) = 0$ with adelic
determinant norm $0$, or $\det(X) \neq 0$ with adelic determinant norm $1$. -/
theorem norm_det_diagonalMatrixAdele_dichotomy {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (X : Matrix (Fin n) (Fin n) K) : (X.det = 0 ∧ ‖(diagonalMatrixAdele n K X).det‖ = 0) ∨
      (X.det ≠ 0 ∧ ‖(diagonalMatrixAdele n K X).det‖ = 1) := by
  by_cases hX : X.det = 0
  · exact Or.inl ⟨hX, norm_det_diagonalMatrixAdele_eq_zero_of_det_eq_zero hX⟩
  · exact Or.inr ⟨hX, norm_det_diagonalMatrixAdele_eq_one hX⟩

/-- Place-by-place archimedean and non-archimedean product formula for $\det(X)$ of any nonsingular
matrix $X \in M_n(K)$. -/
theorem prod_abs_det_eq_one {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {X : Matrix (Fin n) (Fin n) K} (hX : X.det ≠ 0) :
    (∏ w : NumberField.InfinitePlace K, w X.det ^ w.mult) *
      ∏ᶠ w : NumberField.FinitePlace K, w X.det = 1 := NumberField.prod_abs_eq_one hX

/-! ### 3. Finite-congruence matrix characters, Fourier transform, Plancherel, and Poisson sum -/
/-- Standard additive trace character on `Matrix (Fin n) (Fin n) (ZMod q)`, mapping $X$ to
$\exp(2 \pi i \, \mathrm{val}(\mathrm{Tr}(X)) / q)$ (Godement–Jacquet §1.2 at finite level $q$). -/
noncomputable def modMatrixChar (n q : ℕ) (X : Matrix (Fin n) (Fin n) (ZMod q)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((X.trace.val : ℂ) / (q : ℂ)))

/-- Definitional unfolding of `modMatrixChar`. -/
theorem modMatrixChar_def (n q : ℕ) (X : Matrix (Fin n) (Fin n) (ZMod q)) : modMatrixChar n q X =
      Complex.exp (2 * Real.pi * Complex.I * ((X.trace.val : ℂ) / (q : ℂ))) := rfl

/-- Identification of `modMatrixChar` with `ZMod.stdAddChar ∘ Matrix.trace` when `[NeZero q]`. -/
theorem modMatrixChar_eq_stdAddChar (n q : ℕ) [NeZero q] (X : Matrix (Fin n) (Fin n) (ZMod q)) :
    modMatrixChar n q X = ZMod.stdAddChar X.trace := by
  rw [modMatrixChar_def, ZMod.stdAddChar_apply, ZMod.toCircle_apply, mul_div_assoc]

/-- `modMatrixChar` maps the zero matrix to $1$. -/
@[scoped simp] theorem modMatrixChar_zero (n q : ℕ) : modMatrixChar n q 0 = 1 := by
  rw [modMatrixChar_def, Matrix.trace_zero, ZMod.val_zero, Nat.cast_zero, zero_div, mul_zero,
    Complex.exp_zero]

/-- `modMatrixChar` converts matrix addition into complex multiplication for nonzero modulus $q$. -/
theorem modMatrixChar_add (n q : ℕ) [NeZero q] (X Y : Matrix (Fin n) (Fin n) (ZMod q)) :
    modMatrixChar n q (X + Y) = modMatrixChar n q X * modMatrixChar n q Y := by
  rw [modMatrixChar_eq_stdAddChar, modMatrixChar_eq_stdAddChar, modMatrixChar_eq_stdAddChar,
    Matrix.trace_add, AddChar.map_add_eq_mul]

/-- Bundled `AddChar` structure for `modMatrixChar` on `Matrix (Fin n) (Fin n) (ZMod q)`. -/
noncomputable def modMatrixAddChar (n q : ℕ) [NeZero q] :
    AddChar (Matrix (Fin n) (Fin n) (ZMod q)) ℂ where
  toFun := modMatrixChar n q
  map_zero_eq_one' := modMatrixChar_zero n q
  map_add_eq_mul' := modMatrixChar_add n q

/-- Evaluation of `modMatrixAddChar` agrees with `modMatrixChar`. -/
@[scoped simp] theorem modMatrixAddChar_apply (n q : ℕ) [NeZero q]
    (X : Matrix (Fin n) (Fin n) (ZMod q)) : modMatrixAddChar n q X = modMatrixChar n q X := rfl

/-- Every value of `modMatrixChar` lies on the complex unit circle: $|\psi_q(X)| = 1$. -/
@[scoped simp] theorem norm_modMatrixChar_eq_one (n q : ℕ) (X : Matrix (Fin n) (Fin n) (ZMod q)) :
    ‖modMatrixChar n q X‖ = 1 := by
  rw [modMatrixChar_def]
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I * ((X.trace.val : ℂ) / (q : ℂ)) =
        (((2 * Real.pi * ((X.trace.val : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hexp]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * ((X.trace.val : ℝ) / (q : ℝ)))

/-- Negation inverts `modMatrixChar`: $\psi_q(-X) = \psi_q(X)^{-1}$. -/
theorem modMatrixChar_neg (n q : ℕ) [NeZero q] (X : Matrix (Fin n) (Fin n) (ZMod q)) :
    modMatrixChar n q (-X) = (modMatrixChar n q X)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← modMatrixChar_add, add_neg_cancel, modMatrixChar_zero]

/-- Subtraction rule for `modMatrixChar`: $\psi_q(X - Y) = \psi_q(X) \psi_q(-Y)$. -/
theorem modMatrixChar_sub (n q : ℕ) [NeZero q] (X Y : Matrix (Fin n) (Fin n) (ZMod q)) :
    modMatrixChar n q (X - Y) = modMatrixChar n q X * modMatrixChar n q (-Y) := by
  rw [sub_eq_add_neg, modMatrixChar_add]

/-- Complex conjugation of `modMatrixChar` negates the matrix argument:
$\overline{\psi_q(X)} = \psi_q(-X)$. -/
theorem conj_modMatrixChar (n q : ℕ) [NeZero q] (X : Matrix (Fin n) (Fin n) (ZMod q)) :
    starRingEnd ℂ (modMatrixChar n q X) = modMatrixChar n q (-X) := by
  have hne : modMatrixChar n q X ≠ 0 := by
    intro h0
    have h1 : ‖modMatrixChar n q X‖ = 1 := norm_modMatrixChar_eq_one n q X
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  refine mul_left_cancel₀ hne ?_
  rw [Complex.mul_conj', norm_modMatrixChar_eq_one, Complex.ofReal_one, one_pow,
    ← modMatrixChar_add, add_neg_cancel, modMatrixChar_zero]

/-- Kernel characterization of `modMatrixChar`: $\psi_q(X) = 1 \iff \mathrm{Tr}(X) = 0$. -/
theorem modMatrixChar_eq_one_iff (n q : ℕ) [NeZero q] (X : Matrix (Fin n) (Fin n) (ZMod q)) :
    modMatrixChar n q X = 1 ↔ X.trace = 0 := by
  rw [modMatrixChar_eq_stdAddChar, ← (ZMod.stdAddChar (N := q)).map_zero_eq_one,
    ZMod.injective_stdAddChar.eq_iff]

/-- Cyclic product symmetry for `modMatrixChar`: $\psi_q(X Y) = \psi_q(Y X)$. -/
theorem modMatrixChar_mul_comm (n q : ℕ) (X Y : Matrix (Fin n) (Fin n) (ZMod q)) :
    modMatrixChar n q (X * Y) = modMatrixChar n q (Y * X) := by
  rw [modMatrixChar_def, modMatrixChar_def, Matrix.trace_mul_comm]

/-- Transpose invariance of `modMatrixChar`: $\psi_q(X^\top) = \psi_q(X)$. -/
@[scoped simp] theorem modMatrixChar_transpose (n q : ℕ) (X : Matrix (Fin n) (Fin n) (ZMod q)) :
    modMatrixChar n q Xᵀ = modMatrixChar n q X := by
  rw [modMatrixChar_def, Matrix.trace_transpose]
  rfl

/-- Two-sided contragredient $\mathrm{GL}_n(\mathbb{Z}/q\mathbb{Z})$ invariance of
`modMatrixChar`. -/
theorem modMatrixChar_glContragredient (n q : ℕ)
    (g h : GL (Fin n) (ZMod q)) (X Y : Matrix (Fin n) (Fin n) (ZMod q)) :
    modMatrixChar n q (g.1 * X * h.1⁻¹ * (h.1 * Y * g.1⁻¹)) = modMatrixChar n q (X * Y) := by
  have htr : (g.1 * X * h.1⁻¹ * (h.1 * Y * g.1⁻¹)).trace = (X * Y).trace :=
    tracePairing_glContragredient g h X Y
  rw [modMatrixChar_def, modMatrixChar_def, htr]

/-- Cardinality of $M_n(\mathbb{Z}/q\mathbb{Z})$ equals $q^{n^2}$. -/
theorem card_matrix_zmod (n q : ℕ) [NeZero q] :
    Fintype.card (Matrix (Fin n) (Fin n) (ZMod q)) = q ^ (n ^ 2) := by
  change Fintype.card (Fin n → Fin n → ZMod q) = q ^ (n ^ 2)
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul, mul_comm, ← sq]

private noncomputable def shiftMatrixAddChar (n q : ℕ) [NeZero q]
    (X : Matrix (Fin n) (Fin n) (ZMod q)) : AddChar (Matrix (Fin n) (Fin n) (ZMod q)) ℂ where
  toFun Y := modMatrixChar n q (X * Y)
  map_zero_eq_one' := by rw [Matrix.mul_zero, modMatrixChar_zero]
  map_add_eq_mul' Y₁ Y₂ := by rw [Matrix.mul_add, modMatrixChar_add]

/-- **Character orthogonality on $M_n(\mathbb{Z}/q\mathbb{Z})$** (right variable):
$\sum_Y \psi_q(X Y) = q^{n^2}$ if $X = 0$, and $0$ otherwise. -/
theorem sum_modMatrixChar_mul (n q : ℕ) [NeZero q] (X : Matrix (Fin n) (Fin n) (ZMod q)) :
    (∑ Y : Matrix (Fin n) (Fin n) (ZMod q), modMatrixChar n q (X * Y)) =
      if X = 0 then (q : ℂ) ^ (n ^ 2) else 0 := by
  split_ifs with hX
  · subst hX
    simp only [Matrix.zero_mul, modMatrixChar_zero, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, card_matrix_zmod, Nat.cast_pow]
  · have hne : shiftMatrixAddChar n q X ≠ 1 := by
      intro htriv
      refine hX (tracePairing_eq_zero_forall_right_iff.mp fun Y ↦ ?_)
      have hval : modMatrixChar n q (X * Y) = 1 := congr_fun (congr_arg DFunLike.coe htriv) Y
      exact (modMatrixChar_eq_one_iff n q (X * Y)).mp hval
    exact AddChar.sum_eq_zero_of_ne_one hne

/-- Character orthogonality on $M_n(\mathbb{Z}/q\mathbb{Z})$ in the left variable. -/
theorem sum_modMatrixChar_mul_left (n q : ℕ) [NeZero q] (Y : Matrix (Fin n) (Fin n) (ZMod q)) :
    (∑ X : Matrix (Fin n) (Fin n) (ZMod q), modMatrixChar n q (X * Y)) =
      if Y = 0 then (q : ℂ) ^ (n ^ 2) else 0 := by
  simp_rw [modMatrixChar_mul_comm n q _ Y]
  exact sum_modMatrixChar_mul n q Y

/-- Shifted character orthogonality on $M_n(\mathbb{Z}/q\mathbb{Z})$:
$\sum_Y \psi_q((X_1 - X_2) Y) = q^{n^2} \delta_{X_1, X_2}$. -/
theorem sum_modMatrixChar_sub_mul (n q : ℕ) [NeZero q] (X₁ X₂ : Matrix (Fin n) (Fin n) (ZMod q)) :
    (∑ Y : Matrix (Fin n) (Fin n) (ZMod q), modMatrixChar n q ((X₁ - X₂) * Y)) =
      if X₁ = X₂ then (q : ℂ) ^ (n ^ 2) else 0 := by simp only [sum_modMatrixChar_mul, sub_eq_zero]

/-- Finite-congruence matrix Fourier transform on `Matrix (Fin n) (Fin n) (ZMod q)`:
$(\mathcal{F}_q \Phi)(Y) = \sum_X \Phi(X) \psi_q(X Y)$. -/
noncomputable def modMatrixFourier (n q : ℕ) [NeZero q]
    (Φ : Matrix (Fin n) (Fin n) (ZMod q) → ℂ) (Y : Matrix (Fin n) (Fin n) (ZMod q)) : ℂ :=
  ∑ X : Matrix (Fin n) (Fin n) (ZMod q), Φ X * modMatrixChar n q (X * Y)

/-- Definitional unfolding of `modMatrixFourier`. -/
theorem modMatrixFourier_def (n q : ℕ) [NeZero q]
    (Φ : Matrix (Fin n) (Fin n) (ZMod q) → ℂ) (Y : Matrix (Fin n) (Fin n) (ZMod q)) :
    modMatrixFourier n q Φ Y =
      ∑ X : Matrix (Fin n) (Fin n) (ZMod q), Φ X * modMatrixChar n q (X * Y) := rfl

/-- `modMatrixFourier` maps the zero function to zero. -/
@[scoped simp] theorem modMatrixFourier_zero (n q : ℕ) [NeZero q]
    (Y : Matrix (Fin n) (Fin n) (ZMod q)) : modMatrixFourier n q 0 Y = 0 := by
  simp only [modMatrixFourier_def, Pi.zero_apply, zero_mul, Finset.sum_const_zero]

/-- Additivity of `modMatrixFourier`. -/
theorem modMatrixFourier_add (n q : ℕ) [NeZero q]
    (Φ₁ Φ₂ : Matrix (Fin n) (Fin n) (ZMod q) → ℂ) (Y : Matrix (Fin n) (Fin n) (ZMod q)) :
    modMatrixFourier n q (Φ₁ + Φ₂) Y =
      modMatrixFourier n q Φ₁ Y + modMatrixFourier n q Φ₂ Y := by
  simp only [modMatrixFourier_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Complex scalar linearity of `modMatrixFourier`. -/
theorem modMatrixFourier_smul (n q : ℕ) [NeZero q] (c : ℂ)
    (Φ : Matrix (Fin n) (Fin n) (ZMod q) → ℂ) (Y : Matrix (Fin n) (Fin n) (ZMod q)) :
    modMatrixFourier n q (c • Φ) Y = c * modMatrixFourier n q Φ Y := by
  simp only [modMatrixFourier_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- `modMatrixFourier` bundled as a $\mathbb{C}$-linear endomorphism. -/
noncomputable def modMatrixFourierLinearMap (n q : ℕ) [NeZero q] :
    (Matrix (Fin n) (Fin n) (ZMod q) → ℂ) →ₗ[ℂ] (Matrix (Fin n) (Fin n) (ZMod q) → ℂ) where
  toFun := modMatrixFourier n q
  map_add' Φ₁ Φ₂ := funext (modMatrixFourier_add n q Φ₁ Φ₂)
  map_smul' c Φ := funext (modMatrixFourier_smul n q c Φ)

/-- Evaluation of `modMatrixFourierLinearMap`. -/
@[scoped simp] theorem modMatrixFourierLinearMap_apply (n q : ℕ) [NeZero q]
    (Φ : Matrix (Fin n) (Fin n) (ZMod q) → ℂ) (Y : Matrix (Fin n) (Fin n) (ZMod q)) :
    modMatrixFourierLinearMap n q Φ Y = modMatrixFourier n q Φ Y := rfl

/-- Additive matrix convolution on `Matrix (Fin n) (Fin n) (ZMod q)`:
$(\Phi_1 \star \Phi_2)(Z) = \sum_X \Phi_1(X) \Phi_2(Z - X)$. -/
noncomputable def modMatrixConv (n q : ℕ) [NeZero q]
    (Φ₁ Φ₂ : Matrix (Fin n) (Fin n) (ZMod q) → ℂ) (Z : Matrix (Fin n) (Fin n) (ZMod q)) : ℂ :=
  ∑ X : Matrix (Fin n) (Fin n) (ZMod q), Φ₁ X * Φ₂ (Z - X)

/-- Definitional unfolding of `modMatrixConv`. -/
theorem modMatrixConv_def (n q : ℕ) [NeZero q]
    (Φ₁ Φ₂ : Matrix (Fin n) (Fin n) (ZMod q) → ℂ) (Z : Matrix (Fin n) (Fin n) (ZMod q)) :
    modMatrixConv n q Φ₁ Φ₂ Z =
      ∑ X : Matrix (Fin n) (Fin n) (ZMod q), Φ₁ X * Φ₂ (Z - X) := rfl

/-- Convolution-to-multiplication theorem for `modMatrixFourier`:
$\widehat{\Phi_1 \star \Phi_2}(Y) = \widehat{\Phi_1}(Y) \widehat{\Phi_2}(Y)$. -/
theorem modMatrixFourier_conv (n q : ℕ) [NeZero q]
    (Φ₁ Φ₂ : Matrix (Fin n) (Fin n) (ZMod q) → ℂ) (Y : Matrix (Fin n) (Fin n) (ZMod q)) :
    modMatrixFourier n q (modMatrixConv n q Φ₁ Φ₂) Y =
      modMatrixFourier n q Φ₁ Y * modMatrixFourier n q Φ₂ Y := by
  simp only [modMatrixFourier_def, modMatrixConv_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [Finset.mul_sum]
  have hbij :
      (∑ Z : Matrix (Fin n) (Fin n) (ZMod q),
          Φ₁ X * Φ₂ (Z - X) * modMatrixChar n q (Z * Y)) =
        ∑ W : Matrix (Fin n) (Fin n) (ZMod q),
          Φ₁ X * Φ₂ W * modMatrixChar n q ((W + X) * Y) :=
    Fintype.sum_equiv (Equiv.subRight X) _ _ fun Z ↦ by
      change Φ₁ X * Φ₂ (Z - X) * modMatrixChar n q (Z * Y) =
        Φ₁ X * Φ₂ (Z - X) * modMatrixChar n q ((Z - X + X) * Y)
      rw [sub_add_cancel]
  rw [hbij]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  rw [Matrix.add_mul, modMatrixChar_add]
  ring

/-- **Exact Matrix Fourier Inversion** on `Matrix (Fin n) (Fin n) (ZMod q)`:
$\mathcal{F}_q(\mathcal{F}_q \Phi)(X) = q^{n^2} \Phi(-X)$. -/
theorem modMatrixFourier_inversion (n q : ℕ) [NeZero q]
    (Φ : Matrix (Fin n) (Fin n) (ZMod q) → ℂ) (X : Matrix (Fin n) (Fin n) (ZMod q)) :
    modMatrixFourier n q (modMatrixFourier n q Φ) X = (q : ℂ) ^ (n ^ 2) * Φ (-X) := by
  simp only [modMatrixFourier_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ Z : Matrix (Fin n) (Fin n) (ZMod q),
      (∑ Y : Matrix (Fin n) (Fin n) (ZMod q),
          Φ Z * modMatrixChar n q (Z * Y) * modMatrixChar n q (Y * X)) =
        Φ Z * ∑ Y : Matrix (Fin n) (Fin n) (ZMod q), modMatrixChar n q ((Z + X) * Y) := by
    intro Z
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    rw [modMatrixChar_mul_comm n q Y X, mul_assoc, ← modMatrixChar_add, ← Matrix.add_mul]
  simp_rw [hinner, sum_modMatrixChar_mul]
  have hcond : ∀ Z : Matrix (Fin n) (Fin n) (ZMod q),
      Φ Z * (if Z + X = 0 then (q : ℂ) ^ (n ^ 2) else 0) =
        if Z = -X then (q : ℂ) ^ (n ^ 2) * Φ (-X) else 0 := fun Z ↦ by
    by_cases hZ : Z = -X
    · subst hZ
      simp only [neg_add_cancel, ↓reduceIte, mul_comm]
    · have hZ' : Z + X ≠ 0 := fun h0 ↦ hZ (add_eq_zero_iff_eq_neg.mp h0)
      simp only [hZ, hZ', ↓reduceIte, mul_zero]
  simp_rw [hcond]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Bijectivity of the matrix Fourier transform `modMatrixFourier n q` for `[NeZero q]`. -/
theorem modMatrixFourier_bijective (n q : ℕ) [NeZero q] :
    Function.Bijective (modMatrixFourier n q) := by
  have hq : (q : ℂ) ^ (n ^ 2) ≠ 0 := pow_ne_zero (n ^ 2) (Nat.cast_ne_zero.mpr (NeZero.ne q))
  refine Function.bijective_iff_has_inverse.mpr ?_
  refine ⟨fun Ψ X ↦ ((q : ℂ) ^ (n ^ 2))⁻¹ * modMatrixFourier n q Ψ (-X), ?_, ?_⟩
  · intro Φ
    ext X
    dsimp only
    rw [modMatrixFourier_inversion, neg_neg, inv_mul_cancel_left₀ hq]
  · intro Ψ
    ext Y
    dsimp only
    let gΨ : Matrix (Fin n) (Fin n) (ZMod q) → ℂ := fun X ↦ modMatrixFourier n q Ψ (-X)
    have hinv :
        modMatrixFourier n q (fun X ↦ ((q : ℂ) ^ (n ^ 2))⁻¹ * gΨ X) Y =
          ((q : ℂ) ^ (n ^ 2))⁻¹ * modMatrixFourier n q gΨ Y :=
      modMatrixFourier_smul n q ((q : ℂ) ^ (n ^ 2))⁻¹ gΨ Y
    rw [hinv]
    have hrefl :
        modMatrixFourier n q gΨ Y = modMatrixFourier n q (modMatrixFourier n q Ψ) (-Y) := by
      rw [modMatrixFourier_def, modMatrixFourier_def]
      refine Fintype.sum_equiv (Equiv.neg (Matrix (Fin n) (Fin n) (ZMod q))) _ _ fun Z ↦ ?_
      change modMatrixFourier n q Ψ (-Z) * modMatrixChar n q (Z * Y) =
        modMatrixFourier n q Ψ (-Z) * modMatrixChar n q ((-Z) * (-Y))
      rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [hrefl, modMatrixFourier_inversion, neg_neg, inv_mul_cancel_left₀ hq]

/-- **Plancherel / Parseval Identity** for `modMatrixFourier`:
$\sum_Y \widehat{\Phi_1}(Y) \overline{\widehat{\Phi_2}(Y)}
= q^{n^2} \sum_X \Phi_1(X) \overline{\Phi_2(X)}$. -/
theorem modMatrixFourier_plancherel (n q : ℕ) [NeZero q]
    (Φ₁ Φ₂ : Matrix (Fin n) (Fin n) (ZMod q) → ℂ) : (∑ Y : Matrix (Fin n) (Fin n) (ZMod q),
        modMatrixFourier n q Φ₁ Y * starRingEnd ℂ (modMatrixFourier n q Φ₂ Y)) =
      (q : ℂ) ^ (n ^ 2) *
        ∑ X : Matrix (Fin n) (Fin n) (ZMod q), Φ₁ X * starRingEnd ℂ (Φ₂ X) := by
  simp only [modMatrixFourier_def, map_sum, map_mul, conj_modMatrixChar]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap : ∀ X₁ : Matrix (Fin n) (Fin n) (ZMod q),
      (∑ Y : Matrix (Fin n) (Fin n) (ZMod q), ∑ X₂ : Matrix (Fin n) (Fin n) (ZMod q),
          Φ₁ X₁ * modMatrixChar n q (X₁ * Y) *
            (starRingEnd ℂ (Φ₂ X₂) * modMatrixChar n q (-(X₂ * Y)))) =
        (q : ℂ) ^ (n ^ 2) * (Φ₁ X₁ * starRingEnd ℂ (Φ₂ X₁)) := by
    intro X₁
    rw [Finset.sum_comm]
    have hterm : ∀ X₂ : Matrix (Fin n) (Fin n) (ZMod q),
        (∑ Y : Matrix (Fin n) (Fin n) (ZMod q),
            Φ₁ X₁ * modMatrixChar n q (X₁ * Y) *
              (starRingEnd ℂ (Φ₂ X₂) * modMatrixChar n q (-(X₂ * Y)))) =
          (Φ₁ X₁ * starRingEnd ℂ (Φ₂ X₂)) *
            ∑ Y : Matrix (Fin n) (Fin n) (ZMod q), modMatrixChar n q ((X₁ - X₂) * Y) := by
      intro X₂
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Y _ ↦ ?_
      have hchar :
          modMatrixChar n q (X₁ * Y) * modMatrixChar n q (-(X₂ * Y)) =
            modMatrixChar n q ((X₁ - X₂) * Y) := by
        rw [Matrix.sub_mul, modMatrixChar_sub]
      calc
        Φ₁ X₁ * modMatrixChar n q (X₁ * Y) *
            (starRingEnd ℂ (Φ₂ X₂) * modMatrixChar n q (-(X₂ * Y))) =
            (Φ₁ X₁ * starRingEnd ℂ (Φ₂ X₂)) *
              (modMatrixChar n q (X₁ * Y) * modMatrixChar n q (-(X₂ * Y))) := by ring
        _ = (Φ₁ X₁ * starRingEnd ℂ (Φ₂ X₂)) *
              modMatrixChar n q ((X₁ - X₂) * Y) := by rw [hchar]
    simp_rw [hterm, sum_modMatrixChar_sub_mul]
    have hite : ∀ X₂ : Matrix (Fin n) (Fin n) (ZMod q),
        Φ₁ X₁ * starRingEnd ℂ (Φ₂ X₂) * (if X₁ = X₂ then (q : ℂ) ^ (n ^ 2) else 0) =
          if X₂ = X₁ then (q : ℂ) ^ (n ^ 2) * (Φ₁ X₁ * starRingEnd ℂ (Φ₂ X₁)) else 0 := fun X₂ ↦ by
      by_cases hX : X₂ = X₁
      · subst hX
        simp only [↓reduceIte, mul_comm]
      · have hX' : X₁ ≠ X₂ := Ne.symm hX
        simp only [hX, hX', ↓reduceIte, mul_zero]
    simp_rw [hite]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hswap]

/-- Self-Parseval $\ell^2$ norm identity for `modMatrixFourier`:
$\sum_Y |\widehat{\Phi}(Y)|^2 = q^{n^2} \sum_X |\Phi(X)|^2$. -/
theorem modMatrixFourier_parseval_norm_sq (n q : ℕ) [NeZero q]
    (Φ : Matrix (Fin n) (Fin n) (ZMod q) → ℂ) :
    (∑ Y : Matrix (Fin n) (Fin n) (ZMod q), ‖modMatrixFourier n q Φ Y‖ ^ 2) =
      (q : ℝ) ^ (n ^ 2) * ∑ X : Matrix (Fin n) (Fin n) (ZMod q), ‖Φ X‖ ^ 2 := by
  have hplan := congr_arg Complex.re (modMatrixFourier_plancherel n q Φ Φ)
  have hre : ∀ z : ℂ, (z * starRingEnd ℂ z).re = ‖z‖ ^ 2 := fun z ↦ by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  simp only [Complex.re_sum, hre] at hplan
  have hrhs :
      ((q : ℂ) ^ (n ^ 2) *
          ∑ X : Matrix (Fin n) (Fin n) (ZMod q), Φ X * starRingEnd ℂ (Φ X)).re =
        (q : ℝ) ^ (n ^ 2) * ∑ X : Matrix (Fin n) (Fin n) (ZMod q), ‖Φ X‖ ^ 2 := by
    have hqcast : ((q : ℂ) ^ (n ^ 2)) = (((q : ℝ) ^ (n ^ 2) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hqcast, Complex.re_ofReal_mul, Complex.re_sum]
    simp only [hre]
  exact hplan.trans hrhs

private noncomputable def twoSidedMulEquiv {n : ℕ} {R : Type*} [CommRing R] (g h : GL (Fin n) R) :
    Matrix (Fin n) (Fin n) R ≃ Matrix (Fin n) (Fin n) R where
  toFun X := g.1 * X * h.1⁻¹
  invFun Z := g.1⁻¹ * Z * h.1
  left_inv X := by
    rw [← Matrix.coe_units_inv g, ← Matrix.coe_units_inv h]
    calc
      (g⁻¹).1 * (g.1 * X * (h⁻¹).1) * h.1 =
          ((g⁻¹).1 * g.1) * X * ((h⁻¹).1 * h.1) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [Units.inv_mul, Units.inv_mul, Matrix.one_mul, Matrix.mul_one]
  right_inv Z := by
    rw [← Matrix.coe_units_inv g, ← Matrix.coe_units_inv h]
    calc
      g.1 * ((g⁻¹).1 * Z * h.1) * (h⁻¹).1 =
          (g.1 * (g⁻¹).1) * Z * (h.1 * (h⁻¹).1) := by simp only [Matrix.mul_assoc]
      _ = Z := by rw [Units.mul_inv, Units.mul_inv, Matrix.one_mul, Matrix.mul_one]

/-- **Contragredient $\mathrm{GL}_n(\mathbb{Z}/q\mathbb{Z}) \times
\mathrm{GL}_n(\mathbb{Z}/q\mathbb{Z})$ Equivariance** of `modMatrixFourier`:
$\mathcal{F}_q(X \mapsto \Phi(g X h^{-1}))(Y) = (\mathcal{F}_q \Phi)(h Y g^{-1})$. -/
theorem modMatrixFourier_glEquivariance (n q : ℕ) [NeZero q]
    (g h : GL (Fin n) (ZMod q)) (Φ : Matrix (Fin n) (Fin n) (ZMod q) → ℂ)
    (Y : Matrix (Fin n) (Fin n) (ZMod q)) : modMatrixFourier n q (fun X ↦ Φ (g.1 * X * h.1⁻¹)) Y =
      modMatrixFourier n q Φ (h.1 * Y * g.1⁻¹) := by
  simp only [modMatrixFourier_def]
  refine Fintype.sum_equiv (twoSidedMulEquiv g h) _ _ fun X ↦ ?_
  change Φ (g.1 * X * h.1⁻¹) * modMatrixChar n q (X * Y) =
    Φ (g.1 * X * h.1⁻¹) * modMatrixChar n q (g.1 * X * h.1⁻¹ * (h.1 * Y * g.1⁻¹))
  rw [modMatrixChar_glContragredient]

/-- Contragredient equivariance of `modMatrixFourier` for the left action
$((g, h) \cdot \Phi)(X) = \Phi(g^{-1} X h)$. -/
theorem modMatrixFourier_glEquivariance_inv (n q : ℕ) [NeZero q]
    (g h : GL (Fin n) (ZMod q)) (Φ : Matrix (Fin n) (Fin n) (ZMod q) → ℂ)
    (Y : Matrix (Fin n) (Fin n) (ZMod q)) : modMatrixFourier n q (fun X ↦ Φ (g.1⁻¹ * X * h.1)) Y =
      modMatrixFourier n q Φ (h.1⁻¹ * Y * g.1) := by
  have h1 := modMatrixFourier_glEquivariance n q g⁻¹ h⁻¹ Φ Y
  have hinv_inv_g : ((g⁻¹).1)⁻¹ = g.1 := by rw [← Matrix.coe_units_inv g⁻¹, inv_inv]
  have hinv_inv_h : ((h⁻¹).1)⁻¹ = h.1 := by rw [← Matrix.coe_units_inv h⁻¹, inv_inv]
  rw [hinv_inv_g, hinv_inv_h, Matrix.coe_units_inv g, Matrix.coe_units_inv h] at h1
  exact h1

/-- Conjugation equivariance of `modMatrixFourier` under
$g \in \mathrm{GL}_n(\mathbb{Z}/q\mathbb{Z})$. -/
theorem modMatrixFourier_conj (n q : ℕ) [NeZero q]
    (g : GL (Fin n) (ZMod q)) (Φ : Matrix (Fin n) (Fin n) (ZMod q) → ℂ)
    (Y : Matrix (Fin n) (Fin n) (ZMod q)) : modMatrixFourier n q (fun X ↦ Φ (g.1 * X * g.1⁻¹)) Y =
      modMatrixFourier n q Φ (g.1 * Y * g.1⁻¹) := modMatrixFourier_glEquivariance n q g g Φ Y

/-- Trace-dual (annihilator) additive subgroup $L^\perp \le M_n(\mathbb{Z}/q\mathbb{Z})$ of an
additive subgroup $L \le M_n(\mathbb{Z}/q\mathbb{Z})$. -/
def modMatrixDualSubgroup (n q : ℕ) [NeZero q]
    (L : AddSubgroup (Matrix (Fin n) (Fin n) (ZMod q))) :
    AddSubgroup (Matrix (Fin n) (Fin n) (ZMod q)) where
  carrier := {Y | ∀ X ∈ L, modMatrixChar n q (X * Y) = 1}
  zero_mem' X _ := by rw [Matrix.mul_zero, modMatrixChar_zero]
  add_mem' {Y₁ Y₂} h₁ h₂ X hX := by
    rw [Matrix.mul_add, modMatrixChar_add, h₁ X hX, h₂ X hX, mul_one]
  neg_mem' {Y} hY X hX := by
    rw [Matrix.mul_neg, ← Matrix.neg_mul]
    exact hY (-X) (L.neg_mem hX)

/-- Membership in `modMatrixDualSubgroup n q L`. -/
@[scoped simp] theorem mem_modMatrixDualSubgroup_iff (n q : ℕ) [NeZero q]
    (L : AddSubgroup (Matrix (Fin n) (Fin n) (ZMod q))) (Y : Matrix (Fin n) (Fin n) (ZMod q)) :
    Y ∈ modMatrixDualSubgroup n q L ↔ ∀ X ∈ L, modMatrixChar n q (X * Y) = 1 := Iff.rfl

/-- Algebraic characterization of `modMatrixDualSubgroup` via `tracePairing`. -/
theorem mem_modMatrixDualSubgroup_iff_tracePairing (n q : ℕ) [NeZero q]
    (L : AddSubgroup (Matrix (Fin n) (Fin n) (ZMod q))) (Y : Matrix (Fin n) (Fin n) (ZMod q)) :
    Y ∈ modMatrixDualSubgroup n q L ↔ ∀ X ∈ L, tracePairing X Y = 0 := by
  simp_rw [mem_modMatrixDualSubgroup_iff, modMatrixChar_eq_one_iff, tracePairing_def]

/-- The dual of the trivial subgroup $\bot$ is the full matrix group $\top$. -/
@[scoped simp] theorem modMatrixDualSubgroup_bot (n q : ℕ) [NeZero q] :
    modMatrixDualSubgroup n q ⊥ = ⊤ := by
  ext Y
  simp only [mem_modMatrixDualSubgroup_iff, AddSubgroup.mem_bot, forall_eq, Matrix.zero_mul,
    modMatrixChar_zero, AddSubgroup.mem_top]

/-- The dual of the full matrix group $\top$ is the trivial subgroup $\bot$. -/
@[scoped simp] theorem modMatrixDualSubgroup_top (n q : ℕ) [NeZero q] :
    modMatrixDualSubgroup n q ⊤ = ⊥ := by
  ext Y
  simp only [mem_modMatrixDualSubgroup_iff_tracePairing, AddSubgroup.mem_top, forall_true_left,
    tracePairing_eq_zero_forall_left_iff, AddSubgroup.mem_bot]

/-- Inclusion-reversing monotonicity of `modMatrixDualSubgroup`. -/
theorem modMatrixDualSubgroup_antitone (n q : ℕ) [NeZero q]
    {L₁ L₂ : AddSubgroup (Matrix (Fin n) (Fin n) (ZMod q))} (hL : L₁ ≤ L₂) :
    modMatrixDualSubgroup n q L₂ ≤ modMatrixDualSubgroup n q L₁ := fun _ hY X hX ↦ hY X (hL hX)

/-- Character sum over an additive subgroup $L$ when $Y \in L^\perp$ equals $|L|$. -/
theorem sum_modMatrixChar_addSubgroup_of_mem (n q : ℕ) [NeZero q]
    (L : AddSubgroup (Matrix (Fin n) (Fin n) (ZMod q))) [Fintype L]
    {Y : Matrix (Fin n) (Fin n) (ZMod q)} (hY : Y ∈ modMatrixDualSubgroup n q L) :
    (∑ x : L, modMatrixChar n q (x.1 * Y)) = (Fintype.card L : ℂ) := by
  have htriv : ∀ x : L, modMatrixChar n q (x.1 * Y) = 1 := fun x ↦ hY x.1 x.2
  simp only [htriv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Character sum over an additive subgroup $L$ when $Y \notin L^\perp$ vanishes. -/
theorem sum_modMatrixChar_addSubgroup_of_not_mem (n q : ℕ) [NeZero q]
    (L : AddSubgroup (Matrix (Fin n) (Fin n) (ZMod q))) [Fintype L]
    {Y : Matrix (Fin n) (Fin n) (ZMod q)} (hY : Y ∉ modMatrixDualSubgroup n q L) :
    (∑ x : L, modMatrixChar n q (x.1 * Y)) = 0 := by
  rw [mem_modMatrixDualSubgroup_iff] at hY
  push Not at hY
  rcases hY with ⟨X₀, hX₀, hne⟩
  let x₀ : L := ⟨X₀, hX₀⟩
  have hshift :
      (∑ x : L, modMatrixChar n q ((x₀ + x).1 * Y)) = ∑ x : L, modMatrixChar n q (x.1 * Y) :=
    Fintype.sum_equiv (Equiv.addLeft x₀) _ _ fun _ ↦ rfl
  have hmul : ∀ x : L,
      modMatrixChar n q ((x₀ + x).1 * Y) =
        modMatrixChar n q (X₀ * Y) * modMatrixChar n q (x.1 * Y) := fun x ↦ by
    rw [AddSubgroup.coe_add, Matrix.add_mul, modMatrixChar_add]
  simp_rw [hmul, ← Finset.mul_sum] at hshift
  have hzero : (modMatrixChar n q (X₀ * Y) - 1) * ∑ x : L, modMatrixChar n q (x.1 * Y) = 0 := by
    rw [sub_mul, one_mul, hshift, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)

/-- **Finite Matrix Subgroup Poisson Summation Formula**: for every additive subgroup
$L \le M_n(\mathbb{Z}/q\mathbb{Z})$ and $\Phi : M_n(\mathbb{Z}/q\mathbb{Z}) \to \mathbb{C}$,
$|L| \sum_{Y \in L^\perp} \widehat{\Phi}(Y) = q^{n^2} \sum_{X \in L} \Phi(X)$. -/
theorem modMatrixFourier_poisson_addSubgroup (n q : ℕ) [NeZero q]
    (L : AddSubgroup (Matrix (Fin n) (Fin n) (ZMod q)))
    [Fintype L] [Fintype (modMatrixDualSubgroup n q L)]
    (Φ : Matrix (Fin n) (Fin n) (ZMod q) → ℂ) : (Fintype.card L : ℂ) *
        (∑ y : modMatrixDualSubgroup n q L, modMatrixFourier n q Φ y.1) =
      (q : ℂ) ^ (n ^ 2) * ∑ x : L, Φ x.1 := by
  classical
  have hsub_sum : ∀ Y : Matrix (Fin n) (Fin n) (ZMod q),
      (if Y ∈ modMatrixDualSubgroup n q L then (Fintype.card L : ℂ) else 0) =
        ∑ x : L, modMatrixChar n q (x.1 * Y) := fun Y ↦ by
    split_ifs with hY
    · exact (sum_modMatrixChar_addSubgroup_of_mem n q L hY).symm
    · exact (sum_modMatrixChar_addSubgroup_of_not_mem n q L hY).symm
  have hlhs :
      (Fintype.card L : ℂ) *
          (∑ y : modMatrixDualSubgroup n q L, modMatrixFourier n q Φ y.1) =
        ∑ Y : Matrix (Fin n) (Fin n) (ZMod q),
          modMatrixFourier n q Φ Y * ∑ x : L, modMatrixChar n q (x.1 * Y) := by
    rw [Finset.mul_sum]
    have hsub :
        (∑ y : modMatrixDualSubgroup n q L,
            (Fintype.card L : ℂ) * modMatrixFourier n q Φ y.1) =
          ∑ Y ∈ Finset.univ.filter (· ∈ modMatrixDualSubgroup n q L),
            (Fintype.card L : ℂ) * modMatrixFourier n q Φ Y :=
      (Finset.sum_subtype _ (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
        (fun Y ↦ (Fintype.card L : ℂ) * modMatrixFourier n q Φ Y)).symm
    rw [hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    rw [← hsub_sum Y]
    split_ifs
    · exact mul_comm _ _
    · exact (mul_zero _).symm
  rw [hlhs]
  simp_rw [modMatrixFourier_def, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hmid : ∀ X : Matrix (Fin n) (Fin n) (ZMod q),
      (∑ Y : Matrix (Fin n) (Fin n) (ZMod q),
        ∑ x : L, Φ X * modMatrixChar n q (X * Y) * modMatrixChar n q (x.1 * Y)) =
        ∑ x : L, Φ X * ∑ Y : Matrix (Fin n) (Fin n) (ZMod q),
          modMatrixChar n q ((X + x.1) * Y) := by
    intro X
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    rw [mul_assoc, ← modMatrixChar_add, ← Matrix.add_mul]
  simp_rw [hmid, sum_modMatrixChar_mul]
  rw [Finset.sum_comm]
  have hrhs :
      (∑ x : L, ∑ X : Matrix (Fin n) (Fin n) (ZMod q),
          Φ X * (if X + x.1 = 0 then (q : ℂ) ^ (n ^ 2) else 0)) =
        ∑ x : L, (q : ℂ) ^ (n ^ 2) * Φ (-x.1) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hcond : ∀ X : Matrix (Fin n) (Fin n) (ZMod q),
        Φ X * (if X + x.1 = 0 then (q : ℂ) ^ (n ^ 2) else 0) =
          if X = -x.1 then (q : ℂ) ^ (n ^ 2) * Φ (-x.1) else 0 := fun X ↦ by
      by_cases hX : X = -x.1
      · subst hX
        simp only [neg_add_cancel, ↓reduceIte, mul_comm]
      · have hX' : X + x.1 ≠ 0 := fun h0 ↦ hX (add_eq_zero_iff_eq_neg.mp h0)
        simp only [hX, hX', ↓reduceIte, mul_zero]
    simp_rw [hcond]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hrhs]
  exact Fintype.sum_equiv (Equiv.neg L) _ _ fun x ↦ rfl

/-- **Coset-Shifted Matrix Poisson Summation Formula**: for any additive subgroup
$L \le M_n(\mathbb{Z}/q\mathbb{Z})$ and shift $A \in M_n(\mathbb{Z}/q\mathbb{Z})$,
$|L| \sum_{Y \in L^\perp} \psi_q(-A Y) \widehat{\Phi}(Y) = q^{n^2} \sum_{X \in L} \Phi(X + A)$. -/
theorem modMatrixFourier_coset_poisson (n q : ℕ) [NeZero q]
    (L : AddSubgroup (Matrix (Fin n) (Fin n) (ZMod q)))
    [Fintype L] [Fintype (modMatrixDualSubgroup n q L)]
    (A : Matrix (Fin n) (Fin n) (ZMod q)) (Φ : Matrix (Fin n) (Fin n) (ZMod q) → ℂ) :
    (Fintype.card L : ℂ) * (∑ y : modMatrixDualSubgroup n q L,
          modMatrixChar n q (-(A * y.1)) * modMatrixFourier n q Φ y.1) =
      (q : ℂ) ^ (n ^ 2) * ∑ x : L, Φ (x.1 + A) := by
  have hshift : ∀ Y : Matrix (Fin n) (Fin n) (ZMod q),
      modMatrixFourier n q (fun X ↦ Φ (X + A)) Y =
        modMatrixChar n q (-(A * Y)) * modMatrixFourier n q Φ Y := by
    intro Y
    simp only [modMatrixFourier_def, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight A) _ _ fun X ↦ ?_
    simp only [Equiv.coe_addRight]
    have hmat : -(A * Y) + (X + A) * Y = X * Y := by
      rw [Matrix.add_mul, add_comm (X * Y) (A * Y), neg_add_cancel_left]
    calc
      Φ (X + A) * modMatrixChar n q (X * Y) =
          Φ (X + A) * (modMatrixChar n q (-(A * Y)) * modMatrixChar n q ((X + A) * Y)) := by
        rw [← modMatrixChar_add, hmat]
      _ = modMatrixChar n q (-(A * Y)) * (Φ (X + A) * modMatrixChar n q ((X + A) * Y)) := by
        ring
  have hpois := modMatrixFourier_poisson_addSubgroup n q L (fun X ↦ Φ (X + A))
  simp_rw [hshift] at hpois
  exact hpois

/-- Exact order-duality product formula $|L| \cdot |L^\perp| = q^{n^2}$ (`Fintype.card` form). -/
theorem card_mul_card_modMatrixDualSubgroup (n q : ℕ) [NeZero q]
    (L : AddSubgroup (Matrix (Fin n) (Fin n) (ZMod q)))
    [Fintype L] [Fintype (modMatrixDualSubgroup n q L)] :
    Fintype.card L * Fintype.card (modMatrixDualSubgroup n q L) = q ^ (n ^ 2) := by
  let δ₀ : Matrix (Fin n) (Fin n) (ZMod q) → ℂ := fun X ↦ if X = 0 then 1 else 0
  have hF : ∀ Y : Matrix (Fin n) (Fin n) (ZMod q), modMatrixFourier n q δ₀ Y = 1 := by
    intro Y
    simp only [modMatrixFourier_def, δ₀, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    exact modMatrixChar_zero n q
  have hL : (∑ x : L, δ₀ x.1) = 1 := by
    have hzero : ∀ x : L, (x.1 = 0 ↔ x = 0) :=
      fun x ↦ ⟨fun h ↦ Subtype.ext h, fun h ↦ by rw [h, AddSubgroup.coe_zero]⟩
    simp only [δ₀, hzero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hpois := modMatrixFourier_poisson_addSubgroup n q L δ₀
  simp only [hF, hL, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hpois
  exact_mod_cast hpois

/-- Exact order-duality product formula
$\mathrm{Nat.card}(L) \cdot \mathrm{Nat.card}(L^\perp) = q^{n^2}$. -/
theorem natCard_mul_natCard_modMatrixDualSubgroup (n q : ℕ) [NeZero q]
    (L : AddSubgroup (Matrix (Fin n) (Fin n) (ZMod q))) :
    Nat.card L * Nat.card (modMatrixDualSubgroup n q L) = q ^ (n ^ 2) := by
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact card_mul_card_modMatrixDualSubgroup n q L

/-- **Pontryagin Trace Biduality** on $M_n(\mathbb{Z}/q\mathbb{Z})$:
$(L^\perp)^\perp = L$ for every additive subgroup $L \le M_n(\mathbb{Z}/q\mathbb{Z})$. -/
@[scoped simp] theorem modMatrixDualSubgroup_bidual (n q : ℕ) [NeZero q]
    (L : AddSubgroup (Matrix (Fin n) (Fin n) (ZMod q))) :
    modMatrixDualSubgroup n q (modMatrixDualSubgroup n q L) = L := by
  classical
  have hle : L ≤ modMatrixDualSubgroup n q (modMatrixDualSubgroup n q L) := by
    intro X hX Y hY
    rw [modMatrixChar_mul_comm]
    exact hY X hX
  have hc1 := card_mul_card_modMatrixDualSubgroup n q L
  have hc2 := card_mul_card_modMatrixDualSubgroup n q (modMatrixDualSubgroup n q L)
  have hqpos : 0 < q ^ (n ^ 2) := pow_pos (NeZero.pos q) (n ^ 2)
  have hd_ne : Fintype.card (modMatrixDualSubgroup n q L) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hc1
    exact hqpos.ne hc1
  have hcard_le :
      Fintype.card (modMatrixDualSubgroup n q (modMatrixDualSubgroup n q L)) ≤
        Fintype.card L := by
    refine le_of_eq (Nat.mul_left_cancel (Nat.pos_of_ne_zero hd_ne) ?_)
    rw [hc2, mul_comm, hc1]
  have hfin :
      (L : Set (Matrix (Fin n) (Fin n) (ZMod q))).toFinset =
        (modMatrixDualSubgroup n q (modMatrixDualSubgroup n q L) :
          Set (Matrix (Fin n) (Fin n) (ZMod q))).toFinset := by
    refine Finset.eq_of_subset_of_card_le (Set.toFinset_subset_toFinset.mpr hle) ?_
    rw [Set.toFinset_card, Set.toFinset_card]
    exact hcard_le
  exact SetLike.ext' (Set.toFinset_inj.mp hfin).symm

/-- Strictly upper-triangular unipotent additive subgroup
$\mathfrak{n}(\mathbb{Z}/q\mathbb{Z}) \le M_2(\mathbb{Z}/q\mathbb{Z})$. -/
def strictUpperSubgroup (q : ℕ) : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod q)) where
  carrier := {X | X 0 0 = 0 ∧ X 1 0 = 0 ∧ X 1 1 = 0}
  zero_mem' := ⟨rfl, rfl, rfl⟩
  add_mem' := by
    rintro X Y ⟨hX00, hX10, hX11⟩ ⟨hY00, hY10, hY11⟩
    exact ⟨by simp only [Matrix.add_apply, hX00, hY00, add_zero],
      by simp only [Matrix.add_apply, hX10, hY10, add_zero],
      by simp only [Matrix.add_apply, hX11, hY11, add_zero]⟩
  neg_mem' := by
    rintro X ⟨hX00, hX10, hX11⟩
    exact ⟨by simp only [Matrix.neg_apply, hX00, neg_zero],
      by simp only [Matrix.neg_apply, hX10, neg_zero],
      by simp only [Matrix.neg_apply, hX11, neg_zero]⟩

/-- Upper-triangular Borel subgroup `{Y | Y 1 0 = 0}` in `Matrix (Fin 2) (Fin 2) (ZMod q)`. -/
def upperBorelSubgroup (q : ℕ) : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod q)) where
  carrier := {Y | Y 1 0 = 0}
  zero_mem' := rfl
  add_mem' {Y₁ Y₂} h₁ h₂ := by
    change (Y₁ + Y₂) 1 0 = 0
    have h₁' : Y₁ 1 0 = 0 := h₁
    have h₂' : Y₂ 1 0 = 0 := h₂
    rw [Matrix.add_apply, h₁', h₂', add_zero]
  neg_mem' {Y} hY := by
    change (-Y) 1 0 = 0
    have hY' : Y 1 0 = 0 := hY
    rw [Matrix.neg_apply, hY', neg_zero]

/-- Parabolic unipotent-to-Borel trace duality in rank $2$: the trace-dual subgroup of the unipotent
radical $\mathfrak{n}(\mathbb{Z}/q\mathbb{Z})$ is $\mathfrak{b}(\mathbb{Z}/q\mathbb{Z})$. -/
theorem modMatrixDualSubgroup_strictUpperSubgroup (q : ℕ) [NeZero q] :
    modMatrixDualSubgroup 2 q (strictUpperSubgroup q) = upperBorelSubgroup q := by
  ext Y
  rw [mem_modMatrixDualSubgroup_iff_tracePairing]
  constructor
  · intro hY
    have hE01 : Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ZMod q) ∈ strictUpperSubgroup q :=
      ⟨by simp, by simp, by simp⟩
    have hval := hY (Matrix.single 0 1 1) hE01
    rwa [tracePairing_single_left] at hval
  · intro hY X hX
    rcases hX with ⟨hX00, hX10, hX11⟩
    have hY10 : Y 1 0 = 0 := hY
    rw [tracePairing_def, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, hX00, hX10, hX11, hY10]
    ring

/-! ### 4. Concrete $n = 2$ non-abelian, division-subalgebra, and sharpness witnesses -/
/-- Upper-triangular shear matrix $g_1 = \begin{psmallmatrix} 1 & 1 \\ 0 & 1 \end{psmallmatrix}$
in $M_2(R)$. -/
def upperShearMatrix (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![1, 1], ![0, 1]]

/-- Inverse shear matrix $g_1^{-1} = \begin{psmallmatrix} 1 & -1 \\ 0 & 1 \end{psmallmatrix}$
in $M_2(R)$. -/
def upperShearInvMatrix (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![1, -1], ![0, 1]]

/-- Quarter-turn matrix $g_2 = \begin{psmallmatrix} 0 & -1 \\ 1 & 0 \end{psmallmatrix}$
in $M_2(R)$. -/
def quarterTurnMatrix (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![0, -1], ![1, 0]]

/-- Inverse quarter-turn matrix $g_2^{-1} = \begin{psmallmatrix} 0 & 1 \\ -1 & 0 \end{psmallmatrix}$
in $M_2(R)$. -/
def quarterTurnInvMatrix (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![0, 1], ![-1, 0]]

/-- Determinant of `upperShearMatrix R` equals $1$. -/
@[scoped simp] theorem det_upperShearMatrix (R : Type*) [CommRing R] :
    (upperShearMatrix R).det = 1 := by
  rw [upperShearMatrix, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_one, mul_zero, sub_zero]

/-- Determinant of `quarterTurnMatrix R` equals $1$. -/
@[scoped simp] theorem det_quarterTurnMatrix (R : Type*) [CommRing R] :
    (quarterTurnMatrix R).det = 1 := by
  rw [quarterTurnMatrix, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_zero, neg_mul, one_mul, zero_sub, neg_neg]

private lemma ext_fin2 {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

/-- Right inverse identity for `upperShearMatrix R`. -/
theorem upperShearMatrix_mul_inv (R : Type*) [CommRing R] :
    upperShearMatrix R * upperShearInvMatrix R = 1 :=
  ext_fin2
    (by simp [upperShearMatrix, upperShearInvMatrix, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [upperShearMatrix, upperShearInvMatrix, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [upperShearMatrix, upperShearInvMatrix, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [upperShearMatrix, upperShearInvMatrix, Matrix.mul_apply, Fin.sum_univ_two])

/-- Left inverse identity for `upperShearMatrix R`. -/
theorem inv_mul_upperShearMatrix (R : Type*) [CommRing R] :
    upperShearInvMatrix R * upperShearMatrix R = 1 :=
  ext_fin2
    (by simp [upperShearMatrix, upperShearInvMatrix, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [upperShearMatrix, upperShearInvMatrix, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [upperShearMatrix, upperShearInvMatrix, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [upperShearMatrix, upperShearInvMatrix, Matrix.mul_apply, Fin.sum_univ_two])

/-- Right inverse identity for `quarterTurnMatrix R`. -/
theorem quarterTurnMatrix_mul_inv (R : Type*) [CommRing R] :
    quarterTurnMatrix R * quarterTurnInvMatrix R = 1 :=
  ext_fin2
    (by simp [quarterTurnMatrix, quarterTurnInvMatrix, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [quarterTurnMatrix, quarterTurnInvMatrix, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [quarterTurnMatrix, quarterTurnInvMatrix, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [quarterTurnMatrix, quarterTurnInvMatrix, Matrix.mul_apply, Fin.sum_univ_two])

/-- Left inverse identity for `quarterTurnMatrix R`. -/
theorem inv_mul_quarterTurnMatrix (R : Type*) [CommRing R] :
    quarterTurnInvMatrix R * quarterTurnMatrix R = 1 :=
  ext_fin2
    (by simp [quarterTurnMatrix, quarterTurnInvMatrix, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [quarterTurnMatrix, quarterTurnInvMatrix, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [quarterTurnMatrix, quarterTurnInvMatrix, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [quarterTurnMatrix, quarterTurnInvMatrix, Matrix.mul_apply, Fin.sum_univ_two])

/-- `upperShearMatrix R` bundled as an element of $\mathrm{GL}_2(R)$. -/
def upperShearGL (R : Type*) [CommRing R] : GL (Fin 2) R :=
  ⟨upperShearMatrix R, upperShearInvMatrix R,
    upperShearMatrix_mul_inv R, inv_mul_upperShearMatrix R⟩

/-- `quarterTurnMatrix R` bundled as an element of $\mathrm{GL}_2(R)$. -/
def quarterTurnGL (R : Type*) [CommRing R] : GL (Fin 2) R :=
  ⟨quarterTurnMatrix R, quarterTurnInvMatrix R,
    quarterTurnMatrix_mul_inv R, inv_mul_quarterTurnMatrix R⟩

/-- Underlying matrix of `upperShearGL R`. -/
@[scoped simp] theorem coe_upperShearGL (R : Type*) [CommRing R] :
    (upperShearGL R : Matrix (Fin 2) (Fin 2) R) = upperShearMatrix R := rfl

/-- Underlying matrix of `quarterTurnGL R`. -/
@[scoped simp] theorem coe_quarterTurnGL (R : Type*) [CommRing R] :
    (quarterTurnGL R : Matrix (Fin 2) (Fin 2) R) = quarterTurnMatrix R := rfl

/-- Non-commutativity of `upperShearMatrix R` and `quarterTurnMatrix R` over any nontrivial
commutative ring $R$: $g_1 g_2 \neq g_2 g_1$. -/
theorem upperShearMatrix_mul_quarterTurnMatrix_ne_comm (R : Type*) [CommRing R] [Nontrivial R] :
    upperShearMatrix R * quarterTurnMatrix R ≠ quarterTurnMatrix R * upperShearMatrix R := by
  intro hcomm
  have h00 := congr_fun₂ hcomm 0 0
  simp only [upperShearMatrix, quarterTurnMatrix, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    one_mul, mul_zero, zero_mul, add_zero, zero_add] at h00
  exact one_ne_zero h00

/-- Non-commutativity of `upperShearGL R` and `quarterTurnGL R` in $\mathrm{GL}_2(R)$. -/
theorem upperShearGL_mul_quarterTurnGL_ne_comm (R : Type*) [CommRing R] [Nontrivial R] :
    upperShearGL R * quarterTurnGL R ≠ quarterTurnGL R * upperShearGL R :=
  fun hcomm ↦ upperShearMatrix_mul_quarterTurnMatrix_ne_comm R (congr_arg Units.val hcomm)

/-- Non-commutativity of the principal adelic images of `upperShearGL ℚ` and `quarterTurnGL ℚ` in
$\mathrm{GL}_2(\mathbb{A}_\mathbb{Q})$. -/
theorem adelic_upperShearGL_mul_quarterTurnGL_ne_comm :
    diagonalGLnAdele 2 ℚ (upperShearGL ℚ) * diagonalGLnAdele 2 ℚ (quarterTurnGL ℚ) ≠
      diagonalGLnAdele 2 ℚ (quarterTurnGL ℚ) * diagonalGLnAdele 2 ℚ (upperShearGL ℚ) := by
  rw [← map_mul, ← map_mul]
  exact (diagonalGLnAdele_injective 2 ℚ).ne (upperShearGL_mul_quarterTurnGL_ne_comm ℚ)

/-- Adelic determinant product formula verified on $g_1 \in \mathrm{GL}_2(\mathbb{Q})$. -/
theorem norm_det_diagonalMatrixAdele_upperShear :
    ‖(diagonalMatrixAdele 2 ℚ (upperShearMatrix ℚ)).det‖ = 1 :=
  norm_det_diagonalMatrixAdele_eq_one (by
    rw [det_upperShearMatrix]
    exact one_ne_zero)

/-- Adelic determinant product formula verified on $g_2 \in \mathrm{GL}_2(\mathbb{Q})$. -/
theorem norm_det_diagonalMatrixAdele_quarterTurn :
    ‖(diagonalMatrixAdele 2 ℚ (quarterTurnMatrix ℚ)).det‖ = 1 :=
  norm_det_diagonalMatrixAdele_eq_one (by
    rw [det_quarterTurnMatrix]
    exact one_ne_zero)

/-- Explicit two-sided non-abelian contragredient Fourier equivariance on
`Matrix (Fin 2) (Fin 2) (ZMod 3)` for $(g_1, g_2)$. -/
theorem modMatrixFourier_upperShear_quarterTurn_zmod3
    (Φ : Matrix (Fin 2) (Fin 2) (ZMod 3) → ℂ) (Y : Matrix (Fin 2) (Fin 2) (ZMod 3)) :
    modMatrixFourier 2 3
        (fun X ↦ Φ ((upperShearGL (ZMod 3)).1 * X * (quarterTurnGL (ZMod 3)).1⁻¹)) Y =
      modMatrixFourier 2 3 Φ ((quarterTurnGL (ZMod 3)).1 * Y * (upperShearGL (ZMod 3)).1⁻¹) :=
  modMatrixFourier_glEquivariance 2 3 (upperShearGL (ZMod 3)) (quarterTurnGL (ZMod 3)) Φ Y

/-- Inverse-action contragredient Fourier equivariance on `Matrix (Fin 2) (Fin 2) (ZMod 3)` for the
non-commuting pair $(g_1, g_2)$. -/
theorem modMatrixFourier_upperShear_quarterTurn_inv_zmod3
    (Φ : Matrix (Fin 2) (Fin 2) (ZMod 3) → ℂ) (Y : Matrix (Fin 2) (Fin 2) (ZMod 3)) :
    modMatrixFourier 2 3
        (fun X ↦ Φ ((upperShearGL (ZMod 3)).1⁻¹ * X * (quarterTurnGL (ZMod 3)).1)) Y =
      modMatrixFourier 2 3 Φ ((quarterTurnGL (ZMod 3)).1⁻¹ * Y * (upperShearGL (ZMod 3)).1) :=
  modMatrixFourier_glEquivariance_inv 2 3 (upperShearGL (ZMod 3)) (quarterTurnGL (ZMod 3)) Φ Y

/-- Matrix realization $\begin{psmallmatrix} a & -b \\ b & a \end{psmallmatrix} \in M_2(\mathbb{Q})$
of the imaginary quadratic division algebra $\mathbb{Q}[i] \hookrightarrow M_2(\mathbb{Q})$. -/
def imagQuadMatrix (a b : ℚ) : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![a, -b], ![b, a]]

/-- Zero preservation for `imagQuadMatrix`. -/
@[scoped simp] theorem imagQuadMatrix_zero : imagQuadMatrix 0 0 = 0 :=
  ext_fin2 rfl (by simp [imagQuadMatrix]) rfl rfl

/-- Identity preservation for `imagQuadMatrix`: $1 + 0 i \mapsto I_2$. -/
@[scoped simp] theorem imagQuadMatrix_one : imagQuadMatrix 1 0 = 1 :=
  ext_fin2 rfl (by simp [imagQuadMatrix]) rfl rfl

/-- Additivity of `imagQuadMatrix`. -/
theorem imagQuadMatrix_add (a₁ b₁ a₂ b₂ : ℚ) :
    imagQuadMatrix (a₁ + a₂) (b₁ + b₂) = imagQuadMatrix a₁ b₁ + imagQuadMatrix a₂ b₂ :=
  ext_fin2 rfl (by
    simp only [imagQuadMatrix, Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring) rfl rfl

/-- Negation compatibility of `imagQuadMatrix`. -/
theorem imagQuadMatrix_neg (a b : ℚ) : imagQuadMatrix (-a) (-b) = -imagQuadMatrix a b :=
  ext_fin2 rfl (by simp [imagQuadMatrix]) rfl rfl

/-- Multiplicativity of `imagQuadMatrix` matching Gaussian rational multiplication
$(a_1 + b_1 i)(a_2 + b_2 i) = (a_1 a_2 - b_1 b_2) + (a_1 b_2 + b_1 a_2) i$. -/
theorem imagQuadMatrix_mul (a₁ b₁ a₂ b₂ : ℚ) :
    imagQuadMatrix (a₁ * a₂ - b₁ * b₂) (a₁ * b₂ + b₁ * a₂) =
      imagQuadMatrix a₁ b₁ * imagQuadMatrix a₂ b₂ :=
  ext_fin2
    (by
      simp [imagQuadMatrix, Matrix.mul_apply, Fin.sum_univ_two]
      ring)
    (by
      simp [imagQuadMatrix, Matrix.mul_apply, Fin.sum_univ_two]
      ring)
    (by
      simp [imagQuadMatrix, Matrix.mul_apply, Fin.sum_univ_two]
      ring)
    (by
      simp [imagQuadMatrix, Matrix.mul_apply, Fin.sum_univ_two]
      ring)

/-- Commutativity of multiplication on `imagQuadMatrix` images. -/
theorem imagQuadMatrix_mul_comm (a₁ b₁ a₂ b₂ : ℚ) :
    imagQuadMatrix a₁ b₁ * imagQuadMatrix a₂ b₂ = imagQuadMatrix a₂ b₂ * imagQuadMatrix a₁ b₁ := by
  rw [← imagQuadMatrix_mul, ← imagQuadMatrix_mul]
  congr 1
  · ring
  · ring

/-- Transpose of `imagQuadMatrix a b` realizes Galois conjugation $a + b i \mapsto a - b i$. -/
@[scoped simp] theorem imagQuadMatrix_transpose (a b : ℚ) :
    (imagQuadMatrix a b)ᵀ = imagQuadMatrix a (-b) :=
  ext_fin2 rfl (by simp [imagQuadMatrix]) rfl rfl

/-- Reduced trace of `imagQuadMatrix a b` equals $2 a$. -/
@[scoped simp] theorem trace_imagQuadMatrix (a b : ℚ) : (imagQuadMatrix a b).trace = 2 * a := by
  rw [imagQuadMatrix, Matrix.trace_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Restriction of `tracePairing` to `imagQuadMatrix` equals $2 (a_1 a_2 - b_1 b_2)$. -/
theorem tracePairing_imagQuadMatrix (a₁ b₁ a₂ b₂ : ℚ) :
    tracePairing (imagQuadMatrix a₁ b₁) (imagQuadMatrix a₂ b₂) = 2 * (a₁ * a₂ - b₁ * b₂) := by
  rw [tracePairing_def, ← imagQuadMatrix_mul, trace_imagQuadMatrix]

/-- Determinant of `imagQuadMatrix a b` equals the norm form $a^2 + b^2$. -/
@[scoped simp] theorem det_imagQuadMatrix (a b : ℚ) :
    (imagQuadMatrix a b).det = a ^ 2 + b ^ 2 := by
  rw [imagQuadMatrix, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Vanishing criterion for `imagQuadMatrix`: `imagQuadMatrix a b = 0` iff $a = 0$ and $b = 0$. -/
theorem imagQuadMatrix_eq_zero_iff (a b : ℚ) : imagQuadMatrix a b = 0 ↔ a = 0 ∧ b = 0 :=
  ⟨fun h0 ↦ ⟨congr_fun₂ h0 0 0, congr_fun₂ h0 1 0⟩, fun ⟨ha, hb⟩ ↦ ha ▸ hb ▸ imagQuadMatrix_zero⟩

/-- Anisotropy of $a^2 + b^2$ over $\mathbb{Q}$: every nonzero element of
$\mathbb{Q}[i] \hookrightarrow M_2(\mathbb{Q})$ has nonzero determinant. -/
theorem det_imagQuadMatrix_ne_zero {a b : ℚ} (h : a ≠ 0 ∨ b ≠ 0) :
    (imagQuadMatrix a b).det ≠ 0 := by
  rw [det_imagQuadMatrix]
  rcases h with ha | hb
  · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b)).ne'
  · exact (add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hb)).ne'

/-- Division-algebra property of `imagQuadMatrix`: `imagQuadMatrix a b` is a unit in
$M_2(\mathbb{Q})$ if and only if `imagQuadMatrix a b ≠ 0`. -/
theorem isUnit_imagQuadMatrix_iff (a b : ℚ) :
    IsUnit (imagQuadMatrix a b) ↔ imagQuadMatrix a b ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  constructor
  · intro hdet h0
    rw [h0, Matrix.det_zero] at hdet
    exact hdet rfl
  · intro hne
    rw [Ne, imagQuadMatrix_eq_zero_iff, not_and_or] at hne
    exact det_imagQuadMatrix_ne_zero hne

/-- Embedded division subring $\mathbb{Q}[i] \subseteq M_2(\mathbb{Q})$ of `imagQuadMatrix`
images. -/
def imagQuadSubring : Subring (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := {X | ∃ a b : ℚ, imagQuadMatrix a b = X}
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    exact ⟨a₁ * a₂ - b₁ * b₂, a₁ * b₂ + b₁ * a₂, imagQuadMatrix_mul a₁ b₁ a₂ b₂⟩
  one_mem' := ⟨1, 0, imagQuadMatrix_one⟩
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    exact ⟨a₁ + a₂, b₁ + b₂, imagQuadMatrix_add a₁ b₁ a₂ b₂⟩
  zero_mem' := ⟨0, 0, imagQuadMatrix_zero⟩
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨-a, -b, imagQuadMatrix_neg a b⟩

/-- Membership characterization for `imagQuadSubring`. -/
@[scoped simp] theorem mem_imagQuadSubring_iff (X : Matrix (Fin 2) (Fin 2) ℚ) :
    X ∈ imagQuadSubring ↔ ∃ a b : ℚ, imagQuadMatrix a b = X := Iff.rfl

/-- Every nonzero matrix in `imagQuadSubring` is invertible in $M_2(\mathbb{Q})$. -/
theorem isUnit_of_mem_imagQuadSubring_ne_zero {X : Matrix (Fin 2) (Fin 2) ℚ}
    (hmem : X ∈ imagQuadSubring) (hne : X ≠ 0) : IsUnit X := by
  rcases hmem with ⟨a, b, rfl⟩
  exact (isUnit_imagQuadMatrix_iff a b).mpr hne

/-- Adelic determinant product formula across all nonzero elements of
$\mathbb{Q}[i] \hookrightarrow M_2(\mathbb{Q})$. -/
theorem norm_det_diagonalMatrixAdele_imagQuadMatrix {a b : ℚ} (h : a ≠ 0 ∨ b ≠ 0) :
    ‖(diagonalMatrixAdele 2 ℚ (imagQuadMatrix a b)).det‖ = 1 :=
  norm_det_diagonalMatrixAdele_eq_one (det_imagQuadMatrix_ne_zero h)

/-- Nonzero nilpotent matrix $E_{0, 1} = \begin{psmallmatrix} 0 & 1 \\ 0 & 0 \end{psmallmatrix}$
in $M_2(\mathbb{Q})$, witnessing singular boundary orbits in split $M_2(\mathbb{Q})$. -/
def nilpotentUnitMatrix : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, 1], ![0, 0]]

/-- `nilpotentUnitMatrix` is nonzero ($E_{0, 1} \neq 0$). -/
theorem nilpotentUnitMatrix_ne_zero : nilpotentUnitMatrix ≠ 0 :=
  fun h0 ↦ one_ne_zero (congr_fun₂ h0 0 1)

/-- `nilpotentUnitMatrix` squares to zero ($E_{0, 1}^2 = 0$). -/
@[scoped simp] theorem nilpotentUnitMatrix_mul_self :
    nilpotentUnitMatrix * nilpotentUnitMatrix = 0 :=
  ext_fin2
    (by simp [nilpotentUnitMatrix, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [nilpotentUnitMatrix, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [nilpotentUnitMatrix, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [nilpotentUnitMatrix, Matrix.mul_apply, Fin.sum_univ_two])

/-- `nilpotentUnitMatrix` has determinant $0$. -/
@[scoped simp] theorem det_nilpotentUnitMatrix : nilpotentUnitMatrix.det = 0 := by
  rw [nilpotentUnitMatrix, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_zero, sub_zero]

/-- `nilpotentUnitMatrix` is not a unit in $M_2(\mathbb{Q})$, contrasting with `imagQuadSubring`. -/
theorem not_isUnit_nilpotentUnitMatrix : ¬IsUnit nilpotentUnitMatrix := by
  rw [Matrix.isUnit_iff_isUnit_det, det_nilpotentUnitMatrix]
  exact not_isUnit_zero

/-- `nilpotentUnitMatrix` does not belong to the division subring `imagQuadSubring`. -/
theorem nilpotentUnitMatrix_not_mem_imagQuadSubring : nilpotentUnitMatrix ∉ imagQuadSubring :=
  fun hmem ↦ not_isUnit_nilpotentUnitMatrix
    (isUnit_of_mem_imagQuadSubring_ne_zero hmem nilpotentUnitMatrix_ne_zero)

/-- Principal adelic image of `nilpotentUnitMatrix` is nonzero in $M_2(\mathbb{A}_\mathbb{Q})$. -/
theorem diagonalMatrixAdele_nilpotentUnitMatrix_ne_zero :
    diagonalMatrixAdele 2 ℚ nilpotentUnitMatrix ≠ 0 := by
  rw [← map_zero (diagonalMatrixAdele 2 ℚ)]
  exact (diagonalMatrixAdele_injective 2 ℚ).ne nilpotentUnitMatrix_ne_zero

/-- **Sharpness of $\det(X) \neq 0$ in the Adelic Determinant Product Formula**: the nonzero matrix
`nilpotentUnitMatrix` satisfies $|\det(\iota(E_{0, 1}))|_{\mathbb{A}_\mathbb{Q}} = 0 \neq 1$. -/
@[scoped simp] theorem norm_det_diagonalMatrixAdele_nilpotentUnitMatrix :
    ‖(diagonalMatrixAdele 2 ℚ nilpotentUnitMatrix).det‖ = 0 :=
  norm_det_diagonalMatrixAdele_eq_zero_of_det_eq_zero det_nilpotentUnitMatrix

/-- Existence of a nonzero global matrix $X \in M_2(\mathbb{Q})$ whose adelic determinant norm is
not equal to $1$, proving `X.det ≠ 0` in `norm_det_diagonalMatrixAdele_eq_one` is sharp. -/
theorem exists_ne_zero_norm_det_diagonalMatrixAdele_ne_one :
    ∃ X : Matrix (Fin 2) (Fin 2) ℚ, X ≠ 0 ∧ ‖(diagonalMatrixAdele 2 ℚ X).det‖ ≠ 1 :=
  ⟨nilpotentUnitMatrix, nilpotentUnitMatrix_ne_zero, by
    rw [norm_det_diagonalMatrixAdele_nilpotentUnitMatrix]
    exact zero_ne_one⟩

end Automorphic.AdelicMatrixZeta
