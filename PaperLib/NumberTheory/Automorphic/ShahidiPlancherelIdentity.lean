module

public import PaperLib.NumberTheory.LFunctions.ComplexGammaFactor
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Shahidi Multiplicative Local Coefficients, Rankin–Selberg Factors, and Plancherel Measures

Algebraic, analytic, and representation-theoretic foundations of the Langlands–Shahidi method on
maximal parabolic subgroups of $\mathrm{GL}_{n+m}$ for all ranks $n, m \in \mathbb{N}$ under
standard Lean axioms, following Shahidi (1981, Theorem 3.1) and Shahidi (1990, Theorem 3.5):

1. **Maximal parabolic Levi subgroups, opposite unipotent radicals, and Weyl reflections**:
   block-diagonal embeddings $\mathrm{GL}_n(R) \times \mathrm{GL}_m(R) \hookrightarrow
   \mathrm{GL}_{n+m}(R)$, upper and lower block-unipotent radicals, determinant multiplicativity,
   adjoint Levi conjugation, and sum-swap and skew-symplectic Weyl involutions.
2. **All-rank upper-unitriangular subgroups and generic Whittaker characters**:
   nilpotent geometric-series inversion in $U_N(R)$, superdiagonal trace additivity
   $\sigma_N(U_1 U_2) = \sigma_N(U_1) + \sigma_N(U_2)$, group homomorphicity and non-degeneracy of
   $\psi_N : U_N(R) \to \mathbb{C}^\times$, and interface restriction
   $\sigma_{n+m}(u_{n,m}(X)) = X_{n-1, 0}$ on the maximal parabolic unipotent radical.
3. **All-rank non-archimedean and complex archimedean Rankin–Selberg local factors**:
   half-plane and unit-line nonvanishing and complex differentiability under tempered and
   Jacquet–Shalika bounds, isobaric block-sum multiplicativity, functional involution
   $\gamma(s)\gamma^\vee(1 - s) = 1$, unitary reflection symmetry $\gamma^\vee(-i t) =
   \overline{\gamma(i t)}$, critical-line unitarity, and Gindikin–Karpelevich Gamma evaluation.
4. **Shahidi's generic local coefficient and Harish-Chandra Plancherel proportionality**:
   uniqueness from Whittaker non-degeneracy, parabolic stage multiplicativity and $r$-stage tower
   factorization, Harish-Chandra Plancherel proportionality $\gamma_0^2 \mu(s) = C_1(s) C_2(-s)$,
   unitary-axis positivity $\gamma_0^2 \mu(t) = |C_1(i t)|^2 \ge 0$, concrete higher-rank
   non-archimedean and complex archimedean producers on $\mathbb{C}^{n+m}$, and sharpness witnesses.

## Main declarations

- `maximalLeviHom`, `upperRadicalHom`, `lowerRadicalHom`, `maximalLeviHom_conj_upperRadicalHom`
- `upperUnitriangularSubgroup`, `whittakerCharHom`, `superdiagSum_mul_of_isUpperUnitriangular`,
  `superdiagSum_reindex_upperRadicalMatrix`
- `localInvEulerFactor`, `localLFactor`, `rankinSelbergGamma`, `rankinSelbergGamma_mul_one_sub`,
  `rankinSelbergGamma_neg_mul_I_eq_star`
- `LocalWhittakerIntertwiner`, `LocalWhittakerIntertwiner.localCoeff_unique`,
  `LocalWhittakerIntertwiner.comp`, `towerIntertwiner_localCoeff_eq_prod`
- `plancherel_mul_eq_localCoeff_mul_dual`, `plancherel_unitary_eq_normSq`,
  `nonarchPrincipalIntertwiner`, `archPrincipalIntertwiner`
-/

@[expose] public section

open Complex Finset Matrix

namespace Automorphic.ShahidiPlancherel

/-! ### 1. Maximal Parabolic Levi Subgroups, Unipotent Radicals, and Block Weyl Reflections -/

/-- The block-diagonal maximal Levi matrix `diag(A, D)` in `M_{Fin n ⊕ Fin m}(R)`. -/
def maximalLeviMatrix (n m : ℕ) {R : Type*} [Zero R]
    (A : Matrix (Fin n) (Fin n) R) (D : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) R := Matrix.fromBlocks A 0 0 D
/-- Identity normalization `diag(1, 1) = 1` for maximal Levi block matrices. -/
lemma maximalLeviMatrix_one (n m : ℕ) (R : Type*) [Zero R] [One R] :
    maximalLeviMatrix n m (1 : Matrix (Fin n) (Fin n) R) (1 : Matrix (Fin m) (Fin m) R) = 1 :=
  Matrix.fromBlocks_one
/-- Block multiplication law `diag(A₁, D₁) * diag(A₂, D₂) = diag(A₁ * A₂, D₁ * D₂)`. -/
lemma maximalLeviMatrix_mul (n m : ℕ) {R : Type*} [Semiring R]
    (A₁ A₂ : Matrix (Fin n) (Fin n) R) (D₁ D₂ : Matrix (Fin m) (Fin m) R) :
    maximalLeviMatrix n m A₁ D₁ * maximalLeviMatrix n m A₂ D₂ =
      maximalLeviMatrix n m (A₁ * A₂) (D₁ * D₂) := by
  simp [maximalLeviMatrix, Matrix.fromBlocks_multiply]
/-- Determinant multiplicativity `det(diag(A, D)) = det A * det D` across all ranks `(n, m)`. -/
lemma det_maximalLeviMatrix (n m : ℕ) {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (D : Matrix (Fin m) (Fin m) R) :
    (maximalLeviMatrix n m A D).det = A.det * D.det := Matrix.det_fromBlocks_zero₂₁ A 0 D
/-- Injectivity of the block-diagonal Levi matrix embedding on pairs `(A, D)`. -/
lemma maximalLeviMatrix_injective (n m : ℕ) (R : Type*) [Zero R] :
    Function.Injective (fun p : Matrix (Fin n) (Fin n) R × Matrix (Fin m) (Fin m) R =>
      maximalLeviMatrix n m p.1 p.2) := by
  intro p₁ p₂ h
  ext i j
  · exact congr_fun (congr_fun h (Sum.inl i)) (Sum.inl j)
  · exact congr_fun (congr_fun h (Sum.inr i)) (Sum.inr j)
/-- Group homomorphism embedding `GL_n(R) × GL_m(R)` into `GL_{Fin n ⊕ Fin m}(R)`. -/
def maximalLeviHom (n m : ℕ) (R : Type*) [CommRing R] :
    Matrix.GeneralLinearGroup (Fin n) R × Matrix.GeneralLinearGroup (Fin m) R →*
      Matrix.GeneralLinearGroup (Fin n ⊕ Fin m) R where
  toFun g :=
    { val := maximalLeviMatrix n m g.1.1 g.2.1
      inv := maximalLeviMatrix n m (g.1⁻¹).1 (g.2⁻¹).1
      val_inv := by
        rw [maximalLeviMatrix_mul, Units.mul_inv, Units.mul_inv, maximalLeviMatrix_one]
      inv_val := by
        rw [maximalLeviMatrix_mul, Units.inv_mul, Units.inv_mul, maximalLeviMatrix_one] }
  map_one' := Units.ext (maximalLeviMatrix_one n m R)
  map_mul' g₁ g₂ := Units.ext (maximalLeviMatrix_mul n m g₁.1.1 g₂.1.1 g₁.2.1 g₂.2.1).symm
/-- Underlying matrix of `maximalLeviHom n m R g`. -/
lemma val_maximalLeviHom (n m : ℕ) {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) R × Matrix.GeneralLinearGroup (Fin m) R) :
    (maximalLeviHom n m R g).1 = maximalLeviMatrix n m g.1.1 g.2.1 := rfl
/-- Underlying matrix of `(maximalLeviHom n m R g)⁻¹`. -/
lemma val_inv_maximalLeviHom (n m : ℕ) {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) R × Matrix.GeneralLinearGroup (Fin m) R) :
    ((maximalLeviHom n m R g)⁻¹).1 = maximalLeviMatrix n m (g.1⁻¹).1 (g.2⁻¹).1 := rfl
/-- The maximal Levi group homomorphism `maximalLeviHom n m R` is injective. -/
theorem maximalLeviHom_injective (n m : ℕ) (R : Type*) [CommRing R] :
    Function.Injective (maximalLeviHom n m R) := by
  intro g₁ g₂ h
  have hmat : (fun p : Matrix (Fin n) (Fin n) R × Matrix (Fin m) (Fin m) R =>
      maximalLeviMatrix n m p.1 p.2) (g₁.1.1, g₁.2.1) =
    (fun p => maximalLeviMatrix n m p.1 p.2) (g₂.1.1, g₂.2.1) := congr_arg Units.val h
  have hp := maximalLeviMatrix_injective n m R hmat
  exact Prod.ext (Units.ext (congr_arg Prod.fst hp)) (Units.ext (congr_arg Prod.snd hp))
/-- Determinant compatibility `det (maximalLeviHom (g₁, g₂)) = det g₁ * det g₂` in `Rˣ`. -/
theorem det_maximalLeviHom (n m : ℕ) {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) R × Matrix.GeneralLinearGroup (Fin m) R) :
    Matrix.GeneralLinearGroup.det (maximalLeviHom n m R g) =
      Matrix.GeneralLinearGroup.det g.1 * Matrix.GeneralLinearGroup.det g.2 :=
  Units.ext (det_maximalLeviMatrix n m g.1.1 g.2.1)
/-- Block-scalar central torus embedding `Rˣ × Rˣ →* GL_{Fin n ⊕ Fin m}(R)`. -/
def leviScalarHom (n m : ℕ) (R : Type*) [CommRing R] :
    Rˣ × Rˣ →* Matrix.GeneralLinearGroup (Fin n ⊕ Fin m) R :=
  (maximalLeviHom n m R).comp (MonoidHom.prodMap
    (Units.map (Matrix.scalar (Fin n)).toMonoidHom)
    (Units.map (Matrix.scalar (Fin m)).toMonoidHom))
/-- Every block-scalar torus element `leviScalarHom n m R z` centralizes `maximalLeviHom`. -/
theorem leviScalarHom_commutes_maximalLeviHom (n m : ℕ) {R : Type*} [CommRing R] (z : Rˣ × Rˣ)
    (g : Matrix.GeneralLinearGroup (Fin n) R × Matrix.GeneralLinearGroup (Fin m) R) :
    leviScalarHom n m R z * maximalLeviHom n m R g =
      maximalLeviHom n m R g * leviScalarHom n m R z := by
  apply Units.ext
  change maximalLeviMatrix n m (Matrix.scalar (Fin n) z.1.1) (Matrix.scalar (Fin m) z.2.1) *
      maximalLeviMatrix n m g.1.1 g.2.1 =
    maximalLeviMatrix n m g.1.1 g.2.1 *
      maximalLeviMatrix n m (Matrix.scalar (Fin n) z.1.1) (Matrix.scalar (Fin m) z.2.1)
  have hc₁ := Matrix.scalar_commute z.1.1 (fun r => mul_comm z.1.1 r) g.1.1
  have hc₂ := Matrix.scalar_commute z.2.1 (fun r => mul_comm z.2.1 r) g.2.1
  rw [maximalLeviMatrix_mul, maximalLeviMatrix_mul, hc₁, hc₂]
/-- Upper parabolic unipotent radical matrix `[[1, X], [0, 1]]` in `M_{Fin n ⊕ Fin m}(R)`. -/
def upperRadicalMatrix (n m : ℕ) {R : Type*} [Zero R] [One R] (X : Matrix (Fin n) (Fin m) R) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) R := Matrix.fromBlocks 1 X 0 1
/-- Lower parabolic unipotent radical matrix `[[1, 0], [Y, 1]]` in `M_{Fin n ⊕ Fin m}(R)`. -/
def lowerRadicalMatrix (n m : ℕ) {R : Type*} [Zero R] [One R] (Y : Matrix (Fin m) (Fin n) R) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) R := Matrix.fromBlocks 1 0 Y 1
/-- At `X = 0`, `upperRadicalMatrix` reduces to the identity matrix. -/
lemma upperRadicalMatrix_zero (n m : ℕ) (R : Type*) [Zero R] [One R] :
    upperRadicalMatrix n m (0 : Matrix (Fin n) (Fin m) R) = 1 := Matrix.fromBlocks_one
/-- Additive-to-multiplicative law `u(X₁ + X₂) = u(X₁) * u(X₂)` on the upper radical. -/
lemma upperRadicalMatrix_add (n m : ℕ) {R : Type*} [Semiring R] (X₁ X₂ : Matrix (Fin n) (Fin m) R) :
    upperRadicalMatrix n m (X₁ + X₂) = upperRadicalMatrix n m X₁ * upperRadicalMatrix n m X₂ := by
  simp [upperRadicalMatrix, Matrix.fromBlocks_multiply, add_comm]
/-- Every upper parabolic unipotent radical matrix has determinant `1`. -/
lemma det_upperRadicalMatrix (n m : ℕ) {R : Type*} [CommRing R] (X : Matrix (Fin n) (Fin m) R) :
    (upperRadicalMatrix n m X).det = 1 := by
  simp [upperRadicalMatrix, Matrix.det_fromBlocks_zero₂₁]
/-- At `Y = 0`, `lowerRadicalMatrix` reduces to the identity matrix. -/
lemma lowerRadicalMatrix_zero (n m : ℕ) (R : Type*) [Zero R] [One R] :
    lowerRadicalMatrix n m (0 : Matrix (Fin m) (Fin n) R) = 1 := Matrix.fromBlocks_one
/-- Additive-to-multiplicative law `ū(Y₁ + Y₂) = ū(Y₁) * ū(Y₂)` on the lower radical. -/
lemma lowerRadicalMatrix_add (n m : ℕ) {R : Type*} [Semiring R] (Y₁ Y₂ : Matrix (Fin m) (Fin n) R) :
    lowerRadicalMatrix n m (Y₁ + Y₂) = lowerRadicalMatrix n m Y₁ * lowerRadicalMatrix n m Y₂ := by
  simp [lowerRadicalMatrix, Matrix.fromBlocks_multiply, add_comm]
/-- Every lower parabolic unipotent radical matrix has determinant `1`. -/
lemma det_lowerRadicalMatrix (n m : ℕ) {R : Type*} [CommRing R] (Y : Matrix (Fin m) (Fin n) R) :
    (lowerRadicalMatrix n m Y).det = 1 := by
  simp [lowerRadicalMatrix, Matrix.det_fromBlocks_zero₁₂]
/-- Group homomorphism embedding `M_{n × m}(R)` as the upper radical in `GL_{Fin n ⊕ Fin m}(R)`. -/
def upperRadicalHom (n m : ℕ) (R : Type*) [CommRing R] :
    Multiplicative (Matrix (Fin n) (Fin m) R) →*
      Matrix.GeneralLinearGroup (Fin n ⊕ Fin m) R where
  toFun X :=
    { val := upperRadicalMatrix n m (Multiplicative.toAdd X)
      inv := upperRadicalMatrix n m (-Multiplicative.toAdd X)
      val_inv := by rw [← upperRadicalMatrix_add, add_neg_cancel, upperRadicalMatrix_zero]
      inv_val := by rw [← upperRadicalMatrix_add, neg_add_cancel, upperRadicalMatrix_zero] }
  map_one' := Units.ext (upperRadicalMatrix_zero n m R)
  map_mul' X₁ X₂ := Units.ext
    (upperRadicalMatrix_add n m (Multiplicative.toAdd X₁) (Multiplicative.toAdd X₂))
/-- Underlying matrix of `upperRadicalHom n m R X`. -/
lemma val_upperRadicalHom (n m : ℕ) {R : Type*} [CommRing R]
    (X : Multiplicative (Matrix (Fin n) (Fin m) R)) :
    (upperRadicalHom n m R X).1 = upperRadicalMatrix n m (Multiplicative.toAdd X) := rfl
/-- Underlying matrix of `(upperRadicalHom n m R X)⁻¹`. -/
lemma val_inv_upperRadicalHom (n m : ℕ) {R : Type*} [CommRing R]
    (X : Multiplicative (Matrix (Fin n) (Fin m) R)) :
    ((upperRadicalHom n m R X)⁻¹).1 = upperRadicalMatrix n m (-Multiplicative.toAdd X) := rfl
/-- The upper unipotent radical embedding `upperRadicalHom n m R` is injective. -/
theorem upperRadicalHom_injective (n m : ℕ) (R : Type*) [CommRing R] :
    Function.Injective (upperRadicalHom n m R) := fun _ _ h =>
  Multiplicative.toAdd.injective (Matrix.ext fun i j =>
    congr_fun (congr_fun (congr_arg (fun g : Matrix.GeneralLinearGroup (Fin n ⊕ Fin m) R =>
      (g : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) R)) h) (Sum.inl i)) (Sum.inr j))
/-- Determinant of `upperRadicalHom n m R X` equals `1` in `Rˣ`. -/
theorem det_upperRadicalHom (n m : ℕ) {R : Type*} [CommRing R]
    (X : Multiplicative (Matrix (Fin n) (Fin m) R)) :
    Matrix.GeneralLinearGroup.det (upperRadicalHom n m R X) = 1 :=
  Units.ext (det_upperRadicalMatrix n m (Multiplicative.toAdd X))
/-- Group homomorphism embedding `M_{m × n}(R)` as the lower radical in `GL_{Fin n ⊕ Fin m}(R)`. -/
def lowerRadicalHom (n m : ℕ) (R : Type*) [CommRing R] :
    Multiplicative (Matrix (Fin m) (Fin n) R) →*
      Matrix.GeneralLinearGroup (Fin n ⊕ Fin m) R where
  toFun Y :=
    { val := lowerRadicalMatrix n m (Multiplicative.toAdd Y)
      inv := lowerRadicalMatrix n m (-Multiplicative.toAdd Y)
      val_inv := by rw [← lowerRadicalMatrix_add, add_neg_cancel, lowerRadicalMatrix_zero]
      inv_val := by rw [← lowerRadicalMatrix_add, neg_add_cancel, lowerRadicalMatrix_zero] }
  map_one' := Units.ext (lowerRadicalMatrix_zero n m R)
  map_mul' Y₁ Y₂ := Units.ext
    (lowerRadicalMatrix_add n m (Multiplicative.toAdd Y₁) (Multiplicative.toAdd Y₂))
/-- Underlying matrix of `lowerRadicalHom n m R Y`. -/
lemma val_lowerRadicalHom (n m : ℕ) {R : Type*} [CommRing R]
    (Y : Multiplicative (Matrix (Fin m) (Fin n) R)) :
    (lowerRadicalHom n m R Y).1 = lowerRadicalMatrix n m (Multiplicative.toAdd Y) := rfl
/-- Underlying matrix of `(lowerRadicalHom n m R Y)⁻¹`. -/
lemma val_inv_lowerRadicalHom (n m : ℕ) {R : Type*} [CommRing R]
    (Y : Multiplicative (Matrix (Fin m) (Fin n) R)) :
    ((lowerRadicalHom n m R Y)⁻¹).1 = lowerRadicalMatrix n m (-Multiplicative.toAdd Y) := rfl
/-- The lower unipotent radical embedding `lowerRadicalHom n m R` is injective. -/
theorem lowerRadicalHom_injective (n m : ℕ) (R : Type*) [CommRing R] :
    Function.Injective (lowerRadicalHom n m R) := fun _ _ h =>
  Multiplicative.toAdd.injective (Matrix.ext fun i j =>
    congr_fun (congr_fun (congr_arg (fun g : Matrix.GeneralLinearGroup (Fin n ⊕ Fin m) R =>
      (g : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) R)) h) (Sum.inr i)) (Sum.inl j))
/-- Determinant of `lowerRadicalHom n m R Y` equals `1` in `Rˣ`. -/
theorem det_lowerRadicalHom (n m : ℕ) {R : Type*} [CommRing R]
    (Y : Multiplicative (Matrix (Fin m) (Fin n) R)) :
    Matrix.GeneralLinearGroup.det (lowerRadicalHom n m R Y) = 1 :=
  Units.ext (det_lowerRadicalMatrix n m (Multiplicative.toAdd Y))
/-- Adjoint Levi conjugation `diag(g₁, g₂) * u(X) * diag(g₁, g₂)⁻¹ = u(g₁ X g₂⁻¹)`. -/
theorem maximalLeviHom_conj_upperRadicalHom (n m : ℕ) {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) R × Matrix.GeneralLinearGroup (Fin m) R)
    (X : Multiplicative (Matrix (Fin n) (Fin m) R)) :
    maximalLeviHom n m R g * upperRadicalHom n m R X * (maximalLeviHom n m R g)⁻¹ =
      upperRadicalHom n m R
        (Multiplicative.ofAdd (g.1.1 * Multiplicative.toAdd X * (g.2⁻¹).1)) := by
  apply Units.ext
  change maximalLeviMatrix n m g.1.1 g.2.1 * upperRadicalMatrix n m (Multiplicative.toAdd X) *
      maximalLeviMatrix n m (g.1⁻¹).1 (g.2⁻¹).1 =
    upperRadicalMatrix n m (g.1.1 * Multiplicative.toAdd X * (g.2⁻¹).1)
  simp [maximalLeviMatrix, upperRadicalMatrix, Matrix.fromBlocks_multiply, Matrix.mul_assoc]
/-- Adjoint Levi conjugation `diag(g₁, g₂) * ū(Y) * diag(g₁, g₂)⁻¹ = ū(g₂ Y g₁⁻¹)`. -/
theorem maximalLeviHom_conj_lowerRadicalHom (n m : ℕ) {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) R × Matrix.GeneralLinearGroup (Fin m) R)
    (Y : Multiplicative (Matrix (Fin m) (Fin n) R)) :
    maximalLeviHom n m R g * lowerRadicalHom n m R Y * (maximalLeviHom n m R g)⁻¹ =
      lowerRadicalHom n m R
        (Multiplicative.ofAdd (g.2.1 * Multiplicative.toAdd Y * (g.1⁻¹).1)) := by
  apply Units.ext
  change maximalLeviMatrix n m g.1.1 g.2.1 * lowerRadicalMatrix n m (Multiplicative.toAdd Y) *
      maximalLeviMatrix n m (g.1⁻¹).1 (g.2⁻¹).1 =
    lowerRadicalMatrix n m (g.2.1 * Multiplicative.toAdd Y * (g.1⁻¹).1)
  simp [maximalLeviMatrix, lowerRadicalMatrix, Matrix.fromBlocks_multiply, Matrix.mul_assoc]
/-- The block-commutation equivalence `Fin n ⊕ Fin m ≃ Fin m ⊕ Fin n` representing $w_{n,m}$. -/
def blockSwapEquiv (n m : ℕ) : Fin n ⊕ Fin m ≃ Fin m ⊕ Fin n := Equiv.sumComm (Fin n) (Fin m)
/-- Group isomorphism `GL_{Fin n ⊕ Fin m}(R) ≃* GL_{Fin m ⊕ Fin n}(R)` via `blockSwapEquiv`. -/
def blockSwapGL (n m : ℕ) (R : Type*) [CommRing R] :
    Matrix.GeneralLinearGroup (Fin n ⊕ Fin m) R ≃*
      Matrix.GeneralLinearGroup (Fin m ⊕ Fin n) R :=
  Units.mapEquiv (Matrix.reindexAlgEquiv R R (blockSwapEquiv n m)).toMulEquiv
/-- Reindexing along `blockSwapGL n m R` swaps the two factors of `maximalLeviHom`. -/
theorem blockSwapGL_maximalLeviHom (n m : ℕ) {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) R × Matrix.GeneralLinearGroup (Fin m) R) :
    blockSwapGL n m R (maximalLeviHom n m R g) = maximalLeviHom m n R (g.2, g.1) :=
  Units.ext (Matrix.ext fun i j => match i, j with
    | .inl _, .inl _ => rfl
    | .inl _, .inr _ => rfl
    | .inr _, .inl _ => rfl
    | .inr _, .inr _ => rfl)
/-- Reindexing along `blockSwapGL n m R` sends `upperRadicalHom` onto `lowerRadicalHom`. -/
theorem blockSwapGL_upperRadicalHom (n m : ℕ) {R : Type*} [CommRing R]
    (X : Multiplicative (Matrix (Fin n) (Fin m) R)) :
    blockSwapGL n m R (upperRadicalHom n m R X) = lowerRadicalHom m n R X :=
  Units.ext (Matrix.ext fun i j => match i, j with
    | .inl _, .inl _ => rfl
    | .inl _, .inr _ => rfl
    | .inr _, .inl _ => rfl
    | .inr _, .inr _ => rfl)
/-- Reindexing along `blockSwapGL n m R` sends `lowerRadicalHom` onto `upperRadicalHom`. -/
theorem blockSwapGL_lowerRadicalHom (n m : ℕ) {R : Type*} [CommRing R]
    (Y : Multiplicative (Matrix (Fin m) (Fin n) R)) :
    blockSwapGL n m R (lowerRadicalHom n m R Y) = upperRadicalHom m n R Y :=
  Units.ext (Matrix.ext fun i j => match i, j with
    | .inl _, .inl _ => rfl
    | .inl _, .inr _ => rfl
    | .inr _, .inl _ => rfl
    | .inr _, .inr _ => rfl)
/-- Skew-block Weyl element `J_n = [[0, -1], [1, 0]]` in equal rank `GL_{Fin n ⊕ Fin n}(R)`. -/
def symplecticWeylGL (n : ℕ) (R : Type*) [CommRing R] :
    Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) R where
  val := Matrix.fromBlocks 0 (-1) 1 0
  inv := Matrix.fromBlocks 0 1 (-1) 0
  val_inv := by simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  inv_val := by simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
/-- Conjugation by `symplecticWeylGL n R` swaps the two `GL_n(R)` blocks of `maximalLeviHom`. -/
theorem symplecticWeylGL_conj_maximalLeviHom (n : ℕ) {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) R × Matrix.GeneralLinearGroup (Fin n) R) :
    symplecticWeylGL n R * maximalLeviHom n n R g * (symplecticWeylGL n R)⁻¹ =
      maximalLeviHom n n R (g.2, g.1) := by
  apply Units.ext
  change Matrix.fromBlocks 0 (-1) 1 0 * maximalLeviMatrix n n g.1.1 g.2.1 *
      Matrix.fromBlocks 0 1 (-1) 0 = maximalLeviMatrix n n g.2.1 g.1.1
  simp [maximalLeviMatrix, Matrix.fromBlocks_multiply]
/-- Conjugation by `symplecticWeylGL n R` maps `upperRadicalHom X` to `lowerRadicalHom (-X)`. -/
theorem symplecticWeylGL_conj_upperRadicalHom (n : ℕ) {R : Type*} [CommRing R]
    (X : Multiplicative (Matrix (Fin n) (Fin n) R)) :
    symplecticWeylGL n R * upperRadicalHom n n R X * (symplecticWeylGL n R)⁻¹ =
      lowerRadicalHom n n R (Multiplicative.ofAdd (-Multiplicative.toAdd X)) := by
  apply Units.ext
  change Matrix.fromBlocks 0 (-1) 1 0 * upperRadicalMatrix n n (Multiplicative.toAdd X) *
      Matrix.fromBlocks 0 1 (-1) 0 = lowerRadicalMatrix n n (-Multiplicative.toAdd X)
  simp [upperRadicalMatrix, lowerRadicalMatrix, Matrix.fromBlocks_multiply]

/-! ### 2. All-Rank Upper-Unitriangular Subgroup and Generic Whittaker Characters -/

/-- Upper-unitriangular predicate on `M_N(R)`: unit diagonal and zeros strictly below diagonal. -/
def IsUpperUnitriangular {N : ℕ} {R : Type*} [Zero R] [One R]
    (U : Matrix (Fin N) (Fin N) R) : Prop :=
  (∀ i : Fin N, U i i = 1) ∧ ∀ i j : Fin N, j < i → U i j = 0
/-- The identity matrix `1 : M_N(R)` is upper unitriangular. -/
lemma isUpperUnitriangular_one (N : ℕ) (R : Type*) [Zero R] [One R] :
    IsUpperUnitriangular (1 : Matrix (Fin N) (Fin N) R) :=
  ⟨fun i => Matrix.one_apply_eq i, fun _ _ hij => Matrix.one_apply_ne hij.ne'⟩
/-- Upper-unitriangular matrices are closed under matrix multiplication. -/
lemma IsUpperUnitriangular.mul {N : ℕ} {R : Type*} [Semiring R]
    {U₁ U₂ : Matrix (Fin N) (Fin N) R}
    (h₁ : IsUpperUnitriangular U₁) (h₂ : IsUpperUnitriangular U₂) :
    IsUpperUnitriangular (U₁ * U₂) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [h₁.1 i, h₂.1 i, one_mul]
    · intro l _ hli
      rcases lt_or_gt_of_ne hli with hlt | hgt
      · rw [h₁.2 i l hlt, zero_mul]
      · rw [h₂.2 l i hgt, mul_zero]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  · rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    rcases lt_or_ge l i with hli | hil
    · rw [h₁.2 i l hli, zero_mul]
    · rw [h₂.2 l j (lt_of_lt_of_le hij hil), mul_zero]
/-- Every upper-unitriangular matrix over a commutative ring has determinant `1`. -/
lemma det_of_isUpperUnitriangular {N : ℕ} {R : Type*} [CommRing R]
    {U : Matrix (Fin N) (Fin N) R} (hU : IsUpperUnitriangular U) : U.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (fun i j hij => hU.2 i j hij)]
  simp [hU.1]
private lemma strictlyUpper_pow_apply_eq_zero {N : ℕ} {R : Type*} [Ring R]
    {M : Matrix (Fin N) (Fin N) R} (hM : ∀ i j : Fin N, j ≤ i → M i j = 0) :
    ∀ (d : ℕ) (i j : Fin N), j.1 < i.1 + d → (M ^ d) i j = 0
  | 0, i, j, hij => Matrix.one_apply_ne fun heq => by
      rw [heq] at hij
      omega
  | d + 1, i, j, hij => by
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hld : l.1 < i.1 + d
    · rw [strictlyUpper_pow_apply_eq_zero hM d i l hld, zero_mul]
    · have hjl : j ≤ l := by
        change j.1 ≤ l.1
        omega
      rw [hM l j hjl, mul_zero]
/-- The inverse in `GL_N(R)` of an upper-unitriangular matrix is upper unitriangular. -/
lemma IsUpperUnitriangular.inv_gl {N : ℕ} {R : Type*} [CommRing R]
    {g : Matrix.GeneralLinearGroup (Fin N) R} (hg : IsUpperUnitriangular g.1) :
    IsUpperUnitriangular (g⁻¹).1 := by
  let M : Matrix (Fin N) (Fin N) R := 1 - g.1
  have hM : ∀ i j : Fin N, j ≤ i → M i j = 0 := fun i j hij => by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · simp [M, hg.1 j]
    · simp [M, Matrix.one_apply_ne hlt.ne', hg.2 i j hlt]
  have hMN : M ^ N = 0 := Matrix.ext fun i j => strictlyUpper_pow_apply_eq_zero hM N i j (by omega)
  let S : Matrix (Fin N) (Fin N) R := ∑ d ∈ Finset.range N, M ^ d
  have hmul : S * g.1 = 1 := by
    have hgeom : S * (1 - M) = 1 - M ^ N := by simpa [S] using (geom_sum_mul_neg M N)
    rw [← sub_sub_cancel 1 g.1, hgeom, hMN, sub_zero]
  have hinv_eq : (g⁻¹).1 = S := by
    rw [← Matrix.one_mul (g⁻¹).1, ← hmul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [hinv_eq]
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · simp only [S, Matrix.sum_apply]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro d _ hd0
      have hpos : 0 < d := Nat.pos_of_ne_zero hd0
      exact strictlyUpper_pow_apply_eq_zero hM d i i (by omega)
    · intro h0
      rcases Nat.eq_zero_or_pos N with rfl | hNpos
      · exact Fin.elim0 i
      · exact False.elim (h0 (Finset.mem_range.mpr hNpos))
  · simp only [S, Matrix.sum_apply]
    exact Finset.sum_eq_zero fun d _ => strictlyUpper_pow_apply_eq_zero hM d i j (by omega)
/-- Subgroup `U_N(R) ≤ GL_N(R)` consisting of all upper-unitriangular matrices. -/
def upperUnitriangularSubgroup (N : ℕ) (R : Type*) [CommRing R] :
    Subgroup (Matrix.GeneralLinearGroup (Fin N) R) where
  carrier := {g | IsUpperUnitriangular g.1}
  one_mem' := isUpperUnitriangular_one N R
  mul_mem' h₁ h₂ := h₁.mul h₂
  inv_mem' hg := hg.inv_gl
/-- Superdiagonal trace functional `σ_N(U) = ∑_{k < N - 1} U_{k, k + 1}` on `M_N(R)`. -/
def superdiagSum (N : ℕ) {R : Type*} [AddCommMonoid R] (U : Matrix (Fin N) (Fin N) R) : R :=
  ∑ k : Fin (N - 1), U ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
/-- The superdiagonal trace functional vanishes on `1 : M_N(R)`. -/
lemma superdiagSum_one (N : ℕ) (R : Type*) [AddCommMonoidWithOne R] :
    superdiagSum N (1 : Matrix (Fin N) (Fin N) R) = 0 := by
  unfold superdiagSum
  refine Finset.sum_eq_zero fun k _ => Matrix.one_apply_ne fun h => ?_
  have hv : k.1 = k.1 + 1 := congr_arg Fin.val h
  omega
/-- Superdiagonal additivity `σ_N(U₁ * U₂) = σ_N(U₁) + σ_N(U₂)` on `U_N(R)` for all `N : ℕ`. -/
theorem superdiagSum_mul_of_isUpperUnitriangular {N : ℕ} {R : Type*} [Semiring R]
    {U₁ U₂ : Matrix (Fin N) (Fin N) R}
    (h₁ : IsUpperUnitriangular U₁) (h₂ : IsUpperUnitriangular U₂) :
    superdiagSum N (U₁ * U₂) = superdiagSum N U₁ + superdiagSum N U₂ := by
  unfold superdiagSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  let i : Fin N := ⟨k.1, by omega⟩
  let j : Fin N := ⟨k.1 + 1, by omega⟩
  have hij_ne : i ≠ j := fun h => by
    have hv : k.1 = k.1 + 1 := congr_arg Fin.val h
    omega
  change (U₁ * U₂) i j = U₁ i j + U₂ i j
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hj_mem : j ∈ (Finset.univ : Finset (Fin N)).erase i :=
    Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase _ _ hj_mem]
  have hrest : ∑ l ∈ ((Finset.univ : Finset (Fin N)).erase i).erase j, U₁ i l * U₂ l j = 0 := by
    apply Finset.sum_eq_zero
    intro l hl
    have hlj : l.1 ≠ k.1 + 1 := fun hv => (Finset.mem_erase.mp hl).1 (Fin.ext hv)
    have hli : l.1 ≠ k.1 := fun hv =>
      (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1 (Fin.ext hv)
    by_cases hlt : l.1 < k.1
    · rw [h₁.2 i l hlt, zero_mul]
    · have hgt : j < l := by
        change k.1 + 1 < l.1
        omega
      rw [h₂.2 l j hgt, mul_zero]
  rw [hrest, add_zero, h₁.1 i, h₂.1 j, one_mul, mul_one, add_comm]
/-- Generic Whittaker group character `ψ_N : U_N(R) →* ℂˣ` attached to `ψ : R → ℂˣ`. -/
def whittakerCharHom (N : ℕ) {R : Type*} [CommRing R] (ψ : Multiplicative R →* ℂˣ) :
    upperUnitriangularSubgroup N R →* ℂˣ where
  toFun u := ψ (Multiplicative.ofAdd (superdiagSum N u.1.1))
  map_one' := by
    change ψ (Multiplicative.ofAdd (superdiagSum N (1 : Matrix (Fin N) (Fin N) R))) = 1
    rw [superdiagSum_one, ofAdd_zero, map_one]
  map_mul' u₁ u₂ := by
    change ψ (Multiplicative.ofAdd (superdiagSum N (u₁.1.1 * u₂.1.1))) =
      ψ (Multiplicative.ofAdd (superdiagSum N u₁.1.1)) *
        ψ (Multiplicative.ofAdd (superdiagSum N u₂.1.1))
    rw [superdiagSum_mul_of_isUpperUnitriangular u₁.2 u₂.2, ofAdd_add, map_mul]
/-- Pointwise evaluation formula for `whittakerCharHom`. -/
lemma whittakerCharHom_apply (N : ℕ) {R : Type*} [CommRing R]
    (ψ : Multiplicative R →* ℂˣ) (u : upperUnitriangularSubgroup N R) :
    whittakerCharHom N ψ u = ψ (Multiplicative.ofAdd (superdiagSum N u.1.1)) := rfl
/-- Sharpness collapse at `ψ = 1`: the trivial additive character yields `whittakerCharHom = 1`. -/
lemma whittakerCharHom_eq_one_of_trivial (N : ℕ) (R : Type*) [CommRing R] :
    whittakerCharHom N (1 : Multiplicative R →* ℂˣ) = 1 := by
  ext
  rfl
/-- Elementary superdiagonal unitriangular matrix `I_N + r E_{0, 1}` for rank `N ≥ 2`. -/
def elementarySuperdiagMatrix (N : ℕ) (hN : 2 ≤ N) {R : Type*} [AddZeroClass R] [One R]
    (r : R) : Matrix (Fin N) (Fin N) R := 1 + Matrix.single ⟨0, by omega⟩ ⟨1, by omega⟩ r
/-- `elementarySuperdiagMatrix N hN r` is upper unitriangular. -/
lemma isUpperUnitriangular_elementarySuperdiagMatrix (N : ℕ) (hN : 2 ≤ N)
    {R : Type*} [Semiring R] (r : R) :
    IsUpperUnitriangular (elementarySuperdiagMatrix N hN r) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · have hs0 : Matrix.single (⟨0, by omega⟩ : Fin N) ⟨1, by omega⟩ r i i = 0 := by
      apply Matrix.single_apply_of_ne
      rintro ⟨h0, h1⟩
      have hv : (0 : ℕ) = 1 := (congr_arg Fin.val h0).trans (congr_arg Fin.val h1).symm
      omega
    simp [elementarySuperdiagMatrix, hs0]
  · have hs0 : Matrix.single (⟨0, by omega⟩ : Fin N) ⟨1, by omega⟩ r i j = 0 := by
      apply Matrix.single_apply_of_ne
      rintro ⟨h0, h1⟩
      have hi0 : i.1 = 0 := (congr_arg Fin.val h0).symm
      have hj1 : j.1 = 1 := (congr_arg Fin.val h1).symm
      have hlt : j.1 < i.1 := hij
      omega
    simp [elementarySuperdiagMatrix, Matrix.one_apply_ne hij.ne', hs0]
/-- The superdiagonal trace of `elementarySuperdiagMatrix N hN r` equals `r`. -/
lemma superdiagSum_elementarySuperdiagMatrix (N : ℕ) (hN : 2 ≤ N)
    {R : Type*} [Semiring R] (r : R) :
    superdiagSum N (elementarySuperdiagMatrix N hN r) = r := by
  unfold superdiagSum
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · simp [elementarySuperdiagMatrix]
  · intro k _ hk0
    have hk_val : k.1 ≠ 0 := fun hv => hk0 (Fin.ext hv)
    have h1_ne : (⟨k.1, by omega⟩ : Fin N) ≠ ⟨k.1 + 1, by omega⟩ := fun h => by
      have hv : k.1 = k.1 + 1 := congr_arg Fin.val h
      omega
    have hs0 : Matrix.single (⟨0, by omega⟩ : Fin N) (⟨1, by omega⟩ : Fin N) r
        (⟨k.1, by omega⟩ : Fin N) (⟨k.1 + 1, by omega⟩ : Fin N) = 0 := by
      apply Matrix.single_apply_of_ne
      rintro ⟨h0, _⟩
      exact hk_val (congr_arg Fin.val h0).symm
    simp [elementarySuperdiagMatrix, Matrix.one_apply_ne h1_ne, hs0]
  · exact fun hmem => False.elim (hmem (Finset.mem_univ _))
/-- For `N ≥ 2`, `whittakerCharHom N ψ` is nontrivial iff `ψ` is nontrivial. -/
theorem whittakerCharHom_nontrivial_iff {N : ℕ} (hN : 2 ≤ N) {R : Type*} [CommRing R]
    (ψ : Multiplicative R →* ℂˣ) : whittakerCharHom N ψ ≠ 1 ↔ ψ ≠ 1 := by
  refine ⟨fun h hψ => h (hψ ▸ whittakerCharHom_eq_one_of_trivial N R), fun hψ h => hψ ?_⟩
  apply MonoidHom.ext
  intro x
  let r : R := Multiplicative.toAdd x
  let E : Matrix (Fin N) (Fin N) R := elementarySuperdiagMatrix N hN r
  have hE : IsUpperUnitriangular E := isUpperUnitriangular_elementarySuperdiagMatrix N hN r
  have hdet : IsUnit E.det := (det_of_isUpperUnitriangular hE).symm ▸ isUnit_one
  let u : upperUnitriangularSubgroup N R := ⟨Matrix.GeneralLinearGroup.mk'' E hdet, hE⟩
  have hu : whittakerCharHom N ψ u = 1 := by
    rw [h]
    rfl
  change ψ (Multiplicative.ofAdd (superdiagSum N E)) = 1 at hu
  rw [superdiagSum_elementarySuperdiagMatrix N hN r] at hu
  simpa [r] using hu
private lemma finSumFinEquiv_symm_lt (n m a : ℕ) (ha : a < n) (hnm : a < n + m) :
    finSumFinEquiv.symm (⟨a, hnm⟩ : Fin (n + m)) = Sum.inl ⟨a, ha⟩ := by
  apply finSumFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  ext
  simp
private lemma finSumFinEquiv_symm_ge (n m a : ℕ) (ha : n ≤ a) (hnm : a < n + m) :
    finSumFinEquiv.symm (⟨a, hnm⟩ : Fin (n + m)) = Sum.inr ⟨a - n, by omega⟩ := by
  apply finSumFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  ext
  simp
  omega
/-- On `u_{n,m}(X)` (`n, m ≥ 1`), transporting along `finSumFinEquiv` restricts `σ_{n+m}` to the
single Levi-interface entry `X_{n - 1, 0}`. -/
theorem superdiagSum_reindex_upperRadicalMatrix (n m : ℕ) [NeZero n] [NeZero m]
    {R : Type*} [Semiring R] (X : Matrix (Fin n) (Fin m) R) :
    superdiagSum (n + m)
      (Matrix.reindex finSumFinEquiv finSumFinEquiv (upperRadicalMatrix n m X)) =
        X ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero NeZero.out) Nat.one_pos⟩
          ⟨0, Nat.pos_of_ne_zero NeZero.out⟩ := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero NeZero.out
  have hm : 1 ≤ m := Nat.pos_of_ne_zero NeZero.out
  unfold superdiagSum
  let k₀ : Fin (n + m - 1) := ⟨n - 1, by omega⟩
  rw [Finset.sum_eq_single k₀]
  · have hr := finSumFinEquiv_symm_lt n m (n - 1) (by omega) (by omega)
    have hc := finSumFinEquiv_symm_ge n m (n - 1 + 1) (by omega) (by omega)
    have hsub : n - 1 + 1 - n = 0 := by omega
    simp [Matrix.reindex_apply, upperRadicalMatrix, hr, hc, hsub, k₀]
  · intro k _ hk
    have hk_ne : k.1 ≠ n - 1 := fun hv => hk (Fin.ext hv)
    by_cases hlt : k.1 < n - 1
    · have hr := finSumFinEquiv_symm_lt n m k.1 (by omega) (by omega)
      have hc := finSumFinEquiv_symm_lt n m (k.1 + 1) (by omega) (by omega)
      have hne_in : (⟨k.1, by omega⟩ : Fin n) ≠ ⟨k.1 + 1, by omega⟩ := fun h => by
        have hv : k.1 = k.1 + 1 := congr_arg Fin.val h
        omega
      simp [Matrix.reindex_apply, upperRadicalMatrix, hr, hc, Matrix.one_apply_ne hne_in]
    · have hr := finSumFinEquiv_symm_ge n m k.1 (by omega) (by omega)
      have hc := finSumFinEquiv_symm_ge n m (k.1 + 1) (by omega) (by omega)
      have hne_in : (⟨k.1 - n, by omega⟩ : Fin m) ≠ ⟨k.1 + 1 - n, by omega⟩ := fun h => by
        have hv : k.1 - n = k.1 + 1 - n := congr_arg Fin.val h
        omega
      simp [Matrix.reindex_apply, upperRadicalMatrix, hr, hc, Matrix.one_apply_ne hne_in]
  · exact fun hmem => False.elim (hmem (Finset.mem_univ k₀))
/-- Sharpness of unitriangularity: upper-triangular `2 × 2` integer matrices `A, B` with non-unit
diagonal satisfy `σ₂(A * B) ≠ σ₂(A) + σ₂(B)`. -/
theorem not_superdiagSum_add_of_diagonal_not_one :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ,
      (∀ i j : Fin 2, j < i → A i j = 0) ∧
      (∀ i j : Fin 2, j < i → B i j = 0) ∧
      superdiagSum 2 (A * B) ≠ superdiagSum 2 A + superdiagSum 2 B := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, 1], ![0, 1]]
  let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 1], ![0, 2]]
  have htri : ∀ M : Matrix (Fin 2) (Fin 2) ℤ, M 1 0 = 0 → ∀ i j : Fin 2, j < i → M i j = 0 := by
    intro M h10 i j hij
    fin_cases i
    · exact False.elim (Nat.not_lt_zero j.1 hij)
    · fin_cases j
      · exact h10
      · exact False.elim ((lt_self_iff_false _).mp hij)
  refine ⟨A, B, htri A rfl, htri B rfl, ?_⟩
  have hAB : superdiagSum 2 (A * B) = 4 := by
    simp [superdiagSum, A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hA : superdiagSum 2 A = 1 := by simp [superdiagSum, A]
  have hB : superdiagSum 2 B = 1 := by simp [superdiagSum, B]
  rw [hAB, hA, hB]
  omega

/-! ### 3. All-Rank Non-Archimedean and Archimedean Rankin–Selberg Local Factors -/

/-- Tempered Satake parameter condition `∀ i, ‖α i‖ = 1` on `Fin n → ℂ`. -/
def IsTemperedSatake {n : ℕ} (α : Fin n → ℂ) : Prop := ∀ i : Fin n, ‖α i‖ = 1
/-- Non-archimedean inverse Euler polynomial `∏ i, ∏ j, (1 - α i * β j * q ^ (-s))`. -/
noncomputable def localInvEulerFactor (q : ℝ) {n m : ℕ}
    (α : Fin n → ℂ) (β : Fin m → ℂ) (s : ℂ) : ℂ :=
  ∏ i : Fin n, ∏ j : Fin m, (1 - α i * β j * (q : ℂ) ^ (-s))
/-- Non-archimedean local Rankin–Selberg $L$-factor `(localInvEulerFactor q α β s)⁻¹`. -/
noncomputable def localLFactor (q : ℝ) {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (s : ℂ) : ℂ :=
  (localInvEulerFactor q α β s)⁻¹
/-- Local root-number and conductor $\varepsilon$-factor `ε₀ * q ^ (f * (1 / 2 - s))`. -/
noncomputable def localEpsilonFactor (q : ℝ) (ε₀ : ℂ) (f : ℤ) (s : ℂ) : ℂ :=
  ε₀ * (q : ℂ) ^ ((f : ℂ) * (1 / 2 - s))
/-- Non-archimedean Rankin–Selberg $\gamma$-factor of rank `n × m`. -/
noncomputable def rankinSelbergGamma (q : ℝ) (ε₀ : ℂ) (f : ℤ) {n m : ℕ}
    (α αDual : Fin n → ℂ) (β βDual : Fin m → ℂ) (s : ℂ) : ℂ := localEpsilonFactor q ε₀ f s *
    (localInvEulerFactor q α β s / localInvEulerFactor q αDual βDual (1 - s))
/-- Complex archimedean Rankin–Selberg $L$-factor `∏ i, ∏ j, artinLFactor (μ i - ν j) ... s`. -/
noncomputable def archimedeanComplexLFactor {n m : ℕ}
    (μ : Fin n → ℂ) (ν : Fin m → ℂ) (k₁ : Fin n → ℤ) (k₂ : Fin m → ℤ) (s : ℂ) : ℂ :=
  ∏ i : Fin n, ∏ j : Fin m, Complex.artinLFactor (μ i - ν j) (k₁ i - k₂ j) s
/-- Complex Gindikin–Karpelevich intertwining quotient `∏ i, ∏ j, L_ℂ(s) / L_ℂ(s + 1)`. -/
noncomputable def archimedeanGindikinRatio {n m : ℕ}
    (μ : Fin n → ℂ) (ν : Fin m → ℂ) (k₁ : Fin n → ℤ) (k₂ : Fin m → ℤ) (s : ℂ) : ℂ :=
  ∏ i : Fin n, ∏ j : Fin m,
    (Complex.artinLFactor (μ i - ν j) (k₁ i - k₂ j) s /
      Complex.artinLFactor (μ i - ν j) (k₁ i - k₂ j) (s + 1))
/-- Complex archimedean Shahidi local coefficient `∏ i, ∏ j, (s + μ i - ν j + |Δk| / 2) / (2π)`. -/
noncomputable def archimedeanLocalCoeff {n m : ℕ}
    (μ : Fin n → ℂ) (ν : Fin m → ℂ) (k₁ : Fin n → ℤ) (k₂ : Fin m → ℤ) (s : ℂ) : ℂ :=
  ∏ i : Fin n, ∏ j : Fin m,
    ((s + (μ i - ν j) + ((|k₁ i - k₂ j| : ℤ) : ℂ) / 2) / (2 * (Real.pi : ℂ)))
/-- Norm of `(q : ℂ) ^ (-s)` for `0 < q` equals `q ^ (-s.re)`. -/
lemma norm_ofReal_cpow_neg {q : ℝ} (hq : 0 < q) (s : ℂ) : ‖(q : ℂ) ^ (-s)‖ = q ^ (-s.re) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hq, Complex.neg_re]
/-- Complex conjugation commutes with positive real base exponentiation `(q : ℂ) ^ z`. -/
lemma star_ofReal_cpow {q : ℝ} (hq : 0 < q) (z : ℂ) : star ((q : ℂ) ^ z) = (q : ℂ) ^ (star z) := by
  have harg : (q : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hq.le]
    exact Real.pi_ne_zero.symm
  simpa using (Complex.cpow_conj (x := (q : ℂ)) (n := z) harg).symm
private lemma differentiableAt_finset_prod {ι : Type*} (s : Finset ι)
    {f : ι → ℂ → ℂ} {z : ℂ} (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) z) :
    DifferentiableAt ℂ (fun w => ∏ i ∈ s, f i w) z := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    have hmul := (hf a (Finset.mem_cons_self a t)).mul
      (ih (fun i hi => hf i (Finset.mem_cons_of_mem hi)))
    have heq : (fun w => ∏ i ∈ Finset.cons a t hat, f i w) =
        fun w => f a w * ∏ i ∈ t, f i w := funext fun _ => Finset.prod_cons hat
    exact heq ▸ hmul
/-- Nonvanishing of `localInvEulerFactor` whenever every pairwise term has norm `< 1`. -/
theorem localInvEulerFactor_ne_zero_of_norm_lt {q : ℝ} {n m : ℕ}
    {α : Fin n → ℂ} {β : Fin m → ℂ} {s : ℂ}
    (h : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * (q : ℂ) ^ (-s)‖ < 1) :
    localInvEulerFactor q α β s ≠ 0 := by
  unfold localInvEulerFactor
  rw [Finset.prod_ne_zero_iff]
  intro i _
  rw [Finset.prod_ne_zero_iff]
  intro j _ hsub
  have heq : α i * β j * (q : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp hsub).symm
  exact (h i j).ne (heq ▸ norm_one)
/-- `localLFactor` is nonzero whenever `localInvEulerFactor` is nonzero. -/
lemma localLFactor_ne_zero {q : ℝ} {n m : ℕ} {α : Fin n → ℂ} {β : Fin m → ℂ} {s : ℂ}
    (h : localInvEulerFactor q α β s ≠ 0) : localLFactor q α β s ≠ 0 := inv_ne_zero h
/-- Reciprocal identity `localLFactor * localInvEulerFactor = 1` away from Euler poles. -/
lemma localLFactor_mul_localInvEulerFactor {q : ℝ} {n m : ℕ}
    {α : Fin n → ℂ} {β : Fin m → ℂ} {s : ℂ} (h : localInvEulerFactor q α β s ≠ 0) :
    localLFactor q α β s * localInvEulerFactor q α β s = 1 := inv_mul_cancel₀ h
/-- For `0 < q`, `localInvEulerFactor q α β` is complex-differentiable at every `s ∈ ℂ`. -/
theorem differentiableAt_localInvEulerFactor {q : ℝ} (hq : 0 < q) {n m : ℕ}
    (α : Fin n → ℂ) (β : Fin m → ℂ) (s : ℂ) :
    DifferentiableAt ℂ (localInvEulerFactor q α β) s := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  unfold localInvEulerFactor
  apply differentiableAt_finset_prod Finset.univ
  intro i _
  apply differentiableAt_finset_prod Finset.univ
  intro j _
  exact (differentiableAt_const (1 : ℂ)).sub
    ((differentiableAt_id.neg.const_cpow (Or.inl hq0)).const_mul (α i * β j))
/-- Complex differentiability of `localLFactor q α β` wherever `‖α i * β j * q ^ (-s)‖ < 1`. -/
theorem differentiableAt_localLFactor_of_norm_lt {q : ℝ} (hq : 0 < q) {n m : ℕ}
    {α : Fin n → ℂ} {β : Fin m → ℂ} {s : ℂ}
    (h : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * (q : ℂ) ^ (-s)‖ < 1) :
    DifferentiableAt ℂ (localLFactor q α β) s :=
  (differentiableAt_localInvEulerFactor hq α β s).inv (localInvEulerFactor_ne_zero_of_norm_lt h)
/-- Under tempered Satake parameters and `1 < q`, `localInvEulerFactor ≠ 0` on `0 < s.re`. -/
theorem localInvEulerFactor_ne_zero_of_tempered {q : ℝ} (hq : 1 < q) {n m : ℕ}
    {α : Fin n → ℂ} {β : Fin m → ℂ} (hα : IsTemperedSatake α) (hβ : IsTemperedSatake β)
    {s : ℂ} (hs : 0 < s.re) : localInvEulerFactor q α β s ≠ 0 := by
  apply localInvEulerFactor_ne_zero_of_norm_lt
  intro i j
  rw [norm_mul, norm_mul, hα i, hβ j, one_mul, one_mul,
    norm_ofReal_cpow_neg (lt_trans zero_lt_one hq)]
  exact Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hs)
/-- Under tempered Satake parameters and `1 < q`, `localLFactor ≠ 0` on `0 < s.re`. -/
theorem localLFactor_ne_zero_of_tempered {q : ℝ} (hq : 1 < q) {n m : ℕ}
    {α : Fin n → ℂ} {β : Fin m → ℂ} (hα : IsTemperedSatake α) (hβ : IsTemperedSatake β)
    {s : ℂ} (hs : 0 < s.re) : localLFactor q α β s ≠ 0 :=
  localLFactor_ne_zero (localInvEulerFactor_ne_zero_of_tempered hq hα hβ hs)
/-- Under `‖α i * β j‖ < q` (`1 < q`), `localInvEulerFactor` is nonzero on `1 + I * t`. -/
theorem localInvEulerFactor_one_add_mul_I_ne_zero {q : ℝ} (hq : 1 < q) {n m : ℕ}
    {α : Fin n → ℂ} {β : Fin m → ℂ} (hb : ∀ (i : Fin n) (j : Fin m), ‖α i * β j‖ < q) (t : ℝ) :
    localInvEulerFactor q α β (1 + Complex.I * (t : ℂ)) ≠ 0 := by
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  apply localInvEulerFactor_ne_zero_of_norm_lt
  intro i j
  have hre : (1 + Complex.I * (t : ℂ)).re = 1 := by simp
  rw [norm_mul, norm_ofReal_cpow_neg hq_pos, hre, Real.rpow_neg_one]
  exact (mul_inv_lt_iff₀ hq_pos).mpr (by simpa using hb i j)
/-- Under `‖α i * β j‖ < q` (`1 < q`), `localLFactor` is nonzero at `1 + I * t` for all `t : ℝ`. -/
theorem localLFactor_one_add_mul_I_ne_zero {q : ℝ} (hq : 1 < q) {n m : ℕ}
    {α : Fin n → ℂ} {β : Fin m → ℂ} (hb : ∀ (i : Fin n) (j : Fin m), ‖α i * β j‖ < q) (t : ℝ) :
    localLFactor q α β (1 + Complex.I * (t : ℂ)) ≠ 0 :=
  localLFactor_ne_zero (localInvEulerFactor_one_add_mul_I_ne_zero hq hb t)
/-- Under `‖α i * β j‖ < q` (`1 < q`), `localLFactor` is complex-differentiable at `1 + I * t`. -/
theorem differentiableAt_localLFactor_one_add_mul_I {q : ℝ} (hq : 1 < q) {n m : ℕ}
    {α : Fin n → ℂ} {β : Fin m → ℂ} (hb : ∀ (i : Fin n) (j : Fin m), ‖α i * β j‖ < q) (t : ℝ) :
    DifferentiableAt ℂ (localLFactor q α β) (1 + Complex.I * (t : ℂ)) :=
  (differentiableAt_localInvEulerFactor (lt_trans zero_lt_one hq) α β _).inv
    (localInvEulerFactor_one_add_mul_I_ne_zero hq hb t)
/-- Left isobaric block-sum multiplicativity of `localInvEulerFactor` across `Fin (n₁ + n₂)`. -/
theorem localInvEulerFactor_append_left (q : ℝ) {n₁ n₂ m : ℕ}
    (α₁ : Fin n₁ → ℂ) (α₂ : Fin n₂ → ℂ) (β : Fin m → ℂ) (s : ℂ) :
    localInvEulerFactor q (Fin.append α₁ α₂) β s =
      localInvEulerFactor q α₁ β s * localInvEulerFactor q α₂ β s := by
  unfold localInvEulerFactor
  rw [← finSumFinEquiv.prod_comp, Fintype.prod_sum_type]
  congr 1
  · exact Finset.prod_congr rfl fun i _ => by simp [finSumFinEquiv, Fin.append_left]
  · exact Finset.prod_congr rfl fun i _ => by simp [finSumFinEquiv, Fin.append_right]
/-- Right isobaric block-sum multiplicativity of `localInvEulerFactor` across `Fin (m₁ + m₂)`. -/
theorem localInvEulerFactor_append_right (q : ℝ) {n m₁ m₂ : ℕ}
    (α : Fin n → ℂ) (β₁ : Fin m₁ → ℂ) (β₂ : Fin m₂ → ℂ) (s : ℂ) :
    localInvEulerFactor q α (Fin.append β₁ β₂) s =
      localInvEulerFactor q α β₁ s * localInvEulerFactor q α β₂ s := by
  unfold localInvEulerFactor
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← finSumFinEquiv.prod_comp, Fintype.prod_sum_type]
  congr 1
  · exact Finset.prod_congr rfl fun j _ => by simp [finSumFinEquiv, Fin.append_left]
  · exact Finset.prod_congr rfl fun j _ => by simp [finSumFinEquiv, Fin.append_right]
/-- Left isobaric block-sum multiplicativity of `localLFactor` across `Fin (n₁ + n₂)`. -/
theorem localLFactor_append_left (q : ℝ) {n₁ n₂ m : ℕ}
    (α₁ : Fin n₁ → ℂ) (α₂ : Fin n₂ → ℂ) (β : Fin m → ℂ) (s : ℂ) :
    localLFactor q (Fin.append α₁ α₂) β s = localLFactor q α₁ β s * localLFactor q α₂ β s := by
  unfold localLFactor
  rw [localInvEulerFactor_append_left, mul_inv]
/-- Right isobaric block-sum multiplicativity of `localLFactor` across `Fin (m₁ + m₂)`. -/
theorem localLFactor_append_right (q : ℝ) {n m₁ m₂ : ℕ}
    (α : Fin n → ℂ) (β₁ : Fin m₁ → ℂ) (β₂ : Fin m₂ → ℂ) (s : ℂ) :
    localLFactor q α (Fin.append β₁ β₂) s = localLFactor q α β₁ s * localLFactor q α β₂ s := by
  unfold localLFactor
  rw [localInvEulerFactor_append_right, mul_inv]
/-- The local $\varepsilon$-factor is everywhere nonzero when `0 < q` and `ε₀ ≠ 0`. -/
lemma localEpsilonFactor_ne_zero {q : ℝ} (hq : 0 < q) {ε₀ : ℂ} (hε : ε₀ ≠ 0) (f : ℤ) (s : ℂ) :
    localEpsilonFactor q ε₀ f s ≠ 0 :=
  mul_ne_zero hε (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hq.ne')))
/-- Functional involution `ε(s) * εDual(1 - s) = 1` when `ε₀ * ε₀Dual = 1` and `0 < q`. -/
theorem localEpsilonFactor_mul_one_sub {q : ℝ} (hq : 0 < q) {ε₀ ε₀Dual : ℂ}
    (hε : ε₀ * ε₀Dual = 1) (f : ℤ) (s : ℂ) :
    localEpsilonFactor q ε₀ f s * localEpsilonFactor q ε₀Dual f (1 - s) = 1 := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  unfold localEpsilonFactor
  have hexp : (f : ℂ) * (1 / 2 - (1 - s)) = -((f : ℂ) * (1 / 2 - s)) := by ring
  rw [hexp, Complex.cpow_neg]
  have hpow_ne : (q : ℂ) ^ ((f : ℂ) * (1 / 2 - s)) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)
  calc
    ε₀ * (q : ℂ) ^ ((f : ℂ) * (1 / 2 - s)) *
        (ε₀Dual * ((q : ℂ) ^ ((f : ℂ) * (1 / 2 - s)))⁻¹)
      = (ε₀ * ε₀Dual) * ((q : ℂ) ^ ((f : ℂ) * (1 / 2 - s)) *
          ((q : ℂ) ^ ((f : ℂ) * (1 / 2 - s)))⁻¹) := by ring
    _ = 1 * 1 := by rw [hε, mul_inv_cancel₀ hpow_ne]
    _ = 1 := mul_one 1
/-- Away from Euler poles, `rankinSelbergGamma = ε_q(s) * (L_q(1 - s) / L_q(s))`. -/
theorem rankinSelbergGamma_eq_mul_localLFactor_div {q : ℝ} (ε₀ : ℂ) (f : ℤ) {n m : ℕ}
    {α αDual : Fin n → ℂ} {β βDual : Fin m → ℂ} {s : ℂ}
    (h₁ : localInvEulerFactor q α β s ≠ 0) (h₂ : localInvEulerFactor q αDual βDual (1 - s) ≠ 0) :
    rankinSelbergGamma q ε₀ f α αDual β βDual s =
      localEpsilonFactor q ε₀ f s *
        (localLFactor q αDual βDual (1 - s) / localLFactor q α β s) := by
  unfold rankinSelbergGamma localLFactor
  field_simp [h₁, h₂]
private lemma ofReal_cpow_add_of_pos {q : ℝ} (hq : 0 < q) (z₁ z₂ : ℂ) :
    (q : ℂ) ^ (z₁ + z₂) = (q : ℂ) ^ z₁ * (q : ℂ) ^ z₂ := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  rw [Complex.cpow_def_of_ne_zero hq0, Complex.cpow_def_of_ne_zero hq0,
    Complex.cpow_def_of_ne_zero hq0, ← Complex.exp_add, mul_add]
/-- Left isobaric block-sum multiplicativity of `rankinSelbergGamma` across `Fin (n₁ + n₂)`. -/
theorem rankinSelbergGamma_append_left {q : ℝ} (hq : 0 < q) (ε₁ ε₂ : ℂ) (f₁ f₂ : ℤ)
    {n₁ n₂ m : ℕ} (α₁ α₁Dual : Fin n₁ → ℂ) (α₂ α₂Dual : Fin n₂ → ℂ)
    (β βDual : Fin m → ℂ) (s : ℂ) :
    rankinSelbergGamma q (ε₁ * ε₂) (f₁ + f₂)
      (Fin.append α₁ α₂) (Fin.append α₁Dual α₂Dual) β βDual s =
      rankinSelbergGamma q ε₁ f₁ α₁ α₁Dual β βDual s *
        rankinSelbergGamma q ε₂ f₂ α₂ α₂Dual β βDual s := by
  unfold rankinSelbergGamma localEpsilonFactor
  rw [localInvEulerFactor_append_left, localInvEulerFactor_append_left]
  have hf : ((f₁ + f₂ : ℤ) : ℂ) * (1 / 2 - s) =
      (f₁ : ℂ) * (1 / 2 - s) + (f₂ : ℂ) * (1 / 2 - s) := by
    push_cast
    ring
  rw [hf, ofReal_cpow_add_of_pos hq]
  ring
/-- Right isobaric block-sum multiplicativity of `rankinSelbergGamma` across `Fin (m₁ + m₂)`. -/
theorem rankinSelbergGamma_append_right {q : ℝ} (hq : 0 < q) (ε₁ ε₂ : ℂ) (f₁ f₂ : ℤ)
    {n m₁ m₂ : ℕ} (α αDual : Fin n → ℂ)
    (β₁ β₁Dual : Fin m₁ → ℂ) (β₂ β₂Dual : Fin m₂ → ℂ) (s : ℂ) :
    rankinSelbergGamma q (ε₁ * ε₂) (f₁ + f₂)
      α αDual (Fin.append β₁ β₂) (Fin.append β₁Dual β₂Dual) s =
      rankinSelbergGamma q ε₁ f₁ α αDual β₁ β₁Dual s *
        rankinSelbergGamma q ε₂ f₂ α αDual β₂ β₂Dual s := by
  unfold rankinSelbergGamma localEpsilonFactor
  rw [localInvEulerFactor_append_right, localInvEulerFactor_append_right]
  have hf : ((f₁ + f₂ : ℤ) : ℂ) * (1 / 2 - s) =
      (f₁ : ℂ) * (1 / 2 - s) + (f₂ : ℂ) * (1 / 2 - s) := by
    push_cast
    ring
  rw [hf, ofReal_cpow_add_of_pos hq]
  ring
/-- All-rank functional involution `γ(s) * γDual(1 - s) = 1` away from Euler zeros. -/
theorem rankinSelbergGamma_mul_one_sub {q : ℝ} (hq : 0 < q) {ε₀ ε₀Dual : ℂ}
    (hε : ε₀ * ε₀Dual = 1) (f : ℤ) {n m : ℕ}
    {α αDual : Fin n → ℂ} {β βDual : Fin m → ℂ} {s : ℂ}
    (h₁ : localInvEulerFactor q α β s ≠ 0) (h₂ : localInvEulerFactor q αDual βDual (1 - s) ≠ 0) :
    rankinSelbergGamma q ε₀ f α αDual β βDual s *
      rankinSelbergGamma q ε₀Dual f αDual α βDual β (1 - s) = 1 := by
  unfold rankinSelbergGamma
  rw [sub_sub_cancel 1 s]
  calc
    localEpsilonFactor q ε₀ f s *
        (localInvEulerFactor q α β s / localInvEulerFactor q αDual βDual (1 - s)) *
        (localEpsilonFactor q ε₀Dual f (1 - s) *
          (localInvEulerFactor q αDual βDual (1 - s) / localInvEulerFactor q α β s))
      = (localEpsilonFactor q ε₀ f s * localEpsilonFactor q ε₀Dual f (1 - s)) *
          ((localInvEulerFactor q α β s * localInvEulerFactor q αDual βDual (1 - s)) /
            (localInvEulerFactor q αDual βDual (1 - s) * localInvEulerFactor q α β s)) := by ring
    _ = 1 * 1 := by
        rw [localEpsilonFactor_mul_one_sub hq hε f s, mul_comm (localInvEulerFactor q α β s),
          div_self (mul_ne_zero h₂ h₁)]
    _ = 1 := mul_one 1
private lemma star_fin_prod : ∀ {k : ℕ} (g : Fin k → ℂ),
    star (∏ i : Fin k, g i) = ∏ i : Fin k, star (g i)
  | 0, _ => by simp
  | _ + 1, g => by rw [Fin.prod_univ_succ, Fin.prod_univ_succ, star_mul', star_fin_prod]
/-- Unitary conjugate-reflection symmetry on the imaginary axis: for all `t : ℝ` and `0 < q`,
`γ(star ε₀, f, star ∘ α, α, star ∘ β, β; -I * t)` equals `star (γ(...; I * t))`. -/
theorem rankinSelbergGamma_neg_mul_I_eq_star {q : ℝ} (hq : 0 < q) (ε₀ : ℂ) (f : ℤ)
    {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (t : ℝ) :
    rankinSelbergGamma q (star ε₀) f (star ∘ α) α (star ∘ β) β (-(Complex.I * (t : ℂ))) =
      star (rankinSelbergGamma q ε₀ f α (star ∘ α) β (star ∘ β) (Complex.I * (t : ℂ))) := by
  unfold rankinSelbergGamma localEpsilonFactor localInvEulerFactor
  simp only [star_mul', star_div₀]
  congr 1
  · congr 1
    rw [star_ofReal_cpow hq]
    congr 1
    simp
  · congr 1
    · rw [star_fin_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [star_fin_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Function.comp_apply, Function.comp_apply, star_sub, star_one, star_mul', star_mul',
        star_ofReal_cpow hq]
      congr 2
      simp
    · rw [star_fin_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [star_fin_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [star_sub, star_one, star_mul', star_mul', Function.comp_apply, Function.comp_apply,
        star_star, star_star, star_ofReal_cpow hq]
      congr 3
      have hexp : -(1 - -(Complex.I * (t : ℂ))) = star (-(1 - Complex.I * (t : ℂ))) := by
        simp [sub_eq_add_neg]
      exact hexp
/-- On `s = 1 / 2 + I * t`, tempered parameters and `‖ε₀‖ = 1` yield `‖rankinSelbergGamma‖ = 1`. -/
theorem rankinSelbergGamma_half_add_mul_I_norm {q : ℝ} (hq : 1 < q) {ε₀ : ℂ} (hε : ‖ε₀‖ = 1)
    (f : ℤ) {n m : ℕ} {α : Fin n → ℂ} {β : Fin m → ℂ}
    (hα : IsTemperedSatake α) (hβ : IsTemperedSatake β) (t : ℝ) :
    ‖rankinSelbergGamma q ε₀ f α (star ∘ α) β (star ∘ β) (1 / 2 + Complex.I * (t : ℂ))‖ = 1 := by
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  let s : ℂ := 1 / 2 + Complex.I * (t : ℂ)
  have hnum_ne : localInvEulerFactor q α β s ≠ 0 :=
    localInvEulerFactor_ne_zero_of_tempered hq hα hβ (by simp [s])
  have h1s : 1 - s = star s := by
    simp [s, Complex.ext_iff]
    ring
  have hden_eq : localInvEulerFactor q (star ∘ α) (star ∘ β) (1 - s) =
      star (localInvEulerFactor q α β s) := by
    rw [h1s]
    unfold localInvEulerFactor
    rw [star_fin_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [star_fin_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Function.comp_apply, Function.comp_apply, star_sub, star_one, star_mul', star_mul',
      star_ofReal_cpow hq_pos, star_neg]
  have heps_norm : ‖localEpsilonFactor q ε₀ f s‖ = 1 := by
    unfold localEpsilonFactor
    rw [norm_mul, hε, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hq_pos]
    have hre0 : ((f : ℂ) * (1 / 2 - s)).re = 0 := by simp [s]
    rw [hre0, Real.rpow_zero]
  change ‖rankinSelbergGamma q ε₀ f α (star ∘ α) β (star ∘ β) s‖ = 1
  unfold rankinSelbergGamma
  rw [hden_eq, norm_mul, heps_norm, one_mul, norm_div, Complex.star_def, RCLike.norm_conj,
    div_self (norm_ne_zero_iff.mpr hnum_ne)]
private lemma arch_shift_ne_neg_nat {δ : ℂ} {k : ℤ}
    (hre : -1 < δ.re + ((|k| : ℤ) : ℝ) / 2) (t : ℝ) (r : ℕ) :
    (1 + Complex.I * (t : ℂ)) + δ + ((|k| : ℤ) : ℂ) / 2 ≠ -(r : ℂ) := by
  intro hr
  have hpos : 0 < ((1 + Complex.I * (t : ℂ)) + δ + ((|k| : ℤ) : ℂ) / 2).re := by
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, one_mul, Complex.ofReal_im, sub_zero, add_zero, Complex.div_ofNat_re,
      Complex.intCast_re]
    linarith
  rw [hr] at hpos
  simp at hpos
  linarith
/-- Nonvanishing of `archimedeanComplexLFactor` on `1 + I * t` when
`-1 < (μ i - ν j).re + |k₁ i - k₂ j| / 2`. -/
theorem archimedeanComplexLFactor_ne_zero_one_add_mul_I {n m : ℕ}
    {μ : Fin n → ℂ} {ν : Fin m → ℂ} {k₁ : Fin n → ℤ} {k₂ : Fin m → ℤ}
    (hre : ∀ (i : Fin n) (j : Fin m), -1 < (μ i - ν j).re + ((|k₁ i - k₂ j| : ℤ) : ℝ) / 2)
    (t : ℝ) : archimedeanComplexLFactor μ ν k₁ k₂ (1 + Complex.I * (t : ℂ)) ≠ 0 := by
  unfold archimedeanComplexLFactor
  rw [Finset.prod_ne_zero_iff]
  intro i _
  rw [Finset.prod_ne_zero_iff]
  intro j _
  rw [Complex.artinLFactor_def]
  exact Complex.Gammaℂ_ne_zero_of_not_nonpos_int (arch_shift_ne_neg_nat (hre i j) t)
/-- Differentiability of `archimedeanComplexLFactor` at `1 + I * t` under
`-1 < (μ i - ν j).re + |k₁ i - k₂ j| / 2`. -/
theorem differentiableAt_archimedeanComplexLFactor_one_add_mul_I {n m : ℕ}
    {μ : Fin n → ℂ} {ν : Fin m → ℂ} {k₁ : Fin n → ℤ} {k₂ : Fin m → ℤ}
    (hre : ∀ (i : Fin n) (j : Fin m), -1 < (μ i - ν j).re + ((|k₁ i - k₂ j| : ℤ) : ℝ) / 2)
    (t : ℝ) :
    DifferentiableAt ℂ (archimedeanComplexLFactor μ ν k₁ k₂) (1 + Complex.I * (t : ℂ)) := by
  unfold archimedeanComplexLFactor
  apply differentiableAt_finset_prod Finset.univ
  intro i _
  apply differentiableAt_finset_prod Finset.univ
  intro j _
  have harg : DifferentiableAt ℂ
      (fun z : ℂ => z + (μ i - ν j) + ((|k₁ i - k₂ j| : ℤ) : ℂ) / 2)
      (1 + Complex.I * (t : ℂ)) :=
    (differentiableAt_id.add (differentiableAt_const _)).add (differentiableAt_const _)
  have hG : DifferentiableAt ℂ Complex.Gammaℂ
      ((1 + Complex.I * (t : ℂ)) + (μ i - ν j) + ((|k₁ i - k₂ j| : ℤ) : ℂ) / 2) :=
    Complex.differentiableAt_Gammaℂ_iff.mpr (arch_shift_ne_neg_nat (hre i j) t)
  have hfun : Complex.artinLFactor (μ i - ν j) (k₁ i - k₂ j) =
      Complex.Gammaℂ ∘ fun z : ℂ => z + (μ i - ν j) + ((|k₁ i - k₂ j| : ℤ) : ℂ) / 2 :=
    funext (Complex.artinLFactor_def (μ i - ν j) (k₁ i - k₂ j))
  rw [hfun]
  exact DifferentiableAt.comp (1 + Complex.I * (t : ℂ)) hG harg
/-- Gindikin–Karpelevich inversion `archimedeanGindikinRatio = (archimedeanLocalCoeff)⁻¹`. -/
theorem archimedeanGindikinRatio_eq_prod {n m : ℕ}
    (μ : Fin n → ℂ) (ν : Fin m → ℂ) (k₁ : Fin n → ℤ) (k₂ : Fin m → ℤ) {s : ℂ}
    (hpole : ∀ (i : Fin n) (j : Fin m) (r : ℕ),
      s + (μ i - ν j) + ((|k₁ i - k₂ j| : ℤ) : ℂ) / 2 ≠ -(r : ℂ)) :
    archimedeanGindikinRatio μ ν k₁ k₂ s = (archimedeanLocalCoeff μ ν k₁ k₂ s)⁻¹ := by
  unfold archimedeanGindikinRatio archimedeanLocalCoeff
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Complex.artinLFactor_def, Complex.artinLFactor_def,
    show s + 1 + (μ i - ν j) + ((|k₁ i - k₂ j| : ℤ) : ℂ) / 2 =
      (s + (μ i - ν j) + ((|k₁ i - k₂ j| : ℤ) : ℂ) / 2) + 1 by ring,
    Complex.Gammaℂ_div_Gammaℂ_add_one (hpole i j), inv_div]
/-- Unitary reflection symmetry of `archimedeanLocalCoeff` along `s = I * t` for purely imaginary
spectral parameters `star (μ i) = -μ i`, `star (ν j) = -ν j`. -/
theorem archimedeanLocalCoeff_neg_mul_I_eq_star {n m : ℕ}
    {μ : Fin n → ℂ} {ν : Fin m → ℂ}
    (hμ : ∀ i : Fin n, star (μ i) = -μ i) (hν : ∀ j : Fin m, star (ν j) = -ν j)
    (k₁ : Fin n → ℤ) (k₂ : Fin m → ℤ) (t : ℝ) :
    archimedeanLocalCoeff (-μ) (-ν) (-k₁) (-k₂) (-(Complex.I * (t : ℂ))) =
      star (archimedeanLocalCoeff μ ν k₁ k₂ (Complex.I * (t : ℂ))) := by
  unfold archimedeanLocalCoeff
  rw [star_fin_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [star_fin_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  have habs : |-k₁ i - -k₂ j| = |k₁ i - k₂ j| := by
    rw [show -k₁ i - -k₂ j = -(k₁ i - k₂ j) by ring, abs_neg]
  have hI : star (Complex.I * (t : ℂ)) = -(Complex.I * (t : ℂ)) := by simp
  have hrat : star (((|k₁ i - k₂ j| : ℤ) : ℂ) / 2) = ((|k₁ i - k₂ j| : ℤ) : ℂ) / 2 := by simp
  have hpi : star (2 * (Real.pi : ℂ)) = 2 * (Real.pi : ℂ) := by simp
  rw [Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, habs,
    star_div₀, star_add, star_add, star_sub, hI, hrat, hpi, hμ i, hν j]

/-! ### 4. Shahidi's Generic Local Coefficient and Parabolic Stage Multiplicativity -/

/-- A local Whittaker intertwiner `(Ω, A, λ₁, λ₂, C)` between complex representation spaces `V₁`
and `V₂`, encoding `C(s) * λ₂(A(s) v) = λ₁(v)` on `s ∈ regSet` with non-degenerate `λ₁`. -/
structure LocalWhittakerIntertwiner (V₁ V₂ : Type*)
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂] where
  /-- Regular complex locus where `intertwiner s` is invertible on the Whittaker line. -/
  regSet : Set ℂ
  /-- Family of `ℂ`-linear intertwining operators `A(s) : V₁ →ₗ[ℂ] V₂`. -/
  intertwiner : ℂ → (V₁ →ₗ[ℂ] V₂)
  /-- Source Whittaker linear functional `λ₁ : V₁ →ₗ[ℂ] ℂ`. -/
  sourceWhittaker : V₁ →ₗ[ℂ] ℂ
  /-- Target Whittaker linear functional `λ₂ : V₂ →ₗ[ℂ] ℂ`. -/
  targetWhittaker : V₂ →ₗ[ℂ] ℂ
  /-- Non-degeneracy of the source Whittaker functional `λ₁`. -/
  sourceWhittaker_ne_zero : ∃ v : V₁, sourceWhittaker v ≠ 0
  /-- Shahidi's generic local coefficient `C(s)`. -/
  localCoeff : ℂ → ℂ
  /-- Defining Whittaker intertwining relation `C(s) * λ₂(A(s) v) = λ₁(v)` for `s ∈ regSet`. -/
  whittaker_intertwining :
    ∀ s ∈ regSet, ∀ v : V₁, localCoeff s * targetWhittaker (intertwiner s v) = sourceWhittaker v

section Intertwiner
variable {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup V₃] [Module ℂ V₃]
/-- At every `s ∈ I.regSet`, Shahidi's local coefficient `I.localCoeff s` is strictly nonzero. -/
theorem LocalWhittakerIntertwiner.localCoeff_ne_zero
    (I : LocalWhittakerIntertwiner V₁ V₂) {s : ℂ} (hs : s ∈ I.regSet) : I.localCoeff s ≠ 0 := by
  obtain ⟨v₀, hv₀⟩ := I.sourceWhittaker_ne_zero
  exact left_ne_zero_of_mul ((I.whittaker_intertwining s hs v₀).symm ▸ hv₀)
/-- At every `s ∈ I.regSet`, some `v : V₁` satisfies `I.targetWhittaker (I.intertwiner s v) ≠ 0`. -/
theorem LocalWhittakerIntertwiner.exists_targetWhittaker_ne_zero
    (I : LocalWhittakerIntertwiner V₁ V₂) {s : ℂ} (hs : s ∈ I.regSet) :
    ∃ v : V₁, I.targetWhittaker (I.intertwiner s v) ≠ 0 := by
  obtain ⟨v₀, hv₀⟩ := I.sourceWhittaker_ne_zero
  exact ⟨v₀, right_ne_zero_of_mul ((I.whittaker_intertwining s hs v₀).symm ▸ hv₀)⟩
/-- At every `s ∈ I.regSet`, the intertwining operator `I.intertwiner s` is nonzero. -/
theorem LocalWhittakerIntertwiner.intertwiner_ne_zero
    (I : LocalWhittakerIntertwiner V₁ V₂) {s : ℂ} (hs : s ∈ I.regSet) : I.intertwiner s ≠ 0 := by
  obtain ⟨v₀, hv₀⟩ := I.exists_targetWhittaker_ne_zero hs
  intro hzero
  rw [hzero, LinearMap.zero_apply, map_zero] at hv₀
  exact hv₀ rfl
/-- Explicit quotient formula `C(s) = λ₁(v) / λ₂(A(s) v)` for `s ∈ regSet` and `λ₁(v) ≠ 0`. -/
theorem LocalWhittakerIntertwiner.localCoeff_eq_div
    (I : LocalWhittakerIntertwiner V₁ V₂) {s : ℂ} (hs : s ∈ I.regSet)
    {v : V₁} (hv : I.sourceWhittaker v ≠ 0) :
    I.targetWhittaker (I.intertwiner s v) ≠ 0 ∧
      I.localCoeff s = I.sourceWhittaker v / I.targetWhittaker (I.intertwiner s v) := by
  have heq := I.whittaker_intertwining s hs v
  have htar : I.targetWhittaker (I.intertwiner s v) ≠ 0 := right_ne_zero_of_mul (heq.symm ▸ hv)
  exact ⟨htar, eq_div_of_mul_eq htar heq⟩
/-- Uniqueness of Shahidi's generic local coefficient at every `s ∈ I.regSet`. -/
theorem LocalWhittakerIntertwiner.localCoeff_unique
    (I : LocalWhittakerIntertwiner V₁ V₂) {s : ℂ} (hs : s ∈ I.regSet)
    {c : ℂ} (hc : ∀ v : V₁, c * I.targetWhittaker (I.intertwiner s v) = I.sourceWhittaker v) :
    c = I.localCoeff s := by
  obtain ⟨v₀, hv₀⟩ := I.exists_targetWhittaker_ne_zero hs
  exact mul_right_cancel₀ hv₀ ((hc v₀).trans (I.whittaker_intertwining s hs v₀).symm)
/-- Parabolic stage composition of `I₁₂` and `I₂₃` under matching middle Whittaker functional. -/
def LocalWhittakerIntertwiner.comp
    (I₁₂ : LocalWhittakerIntertwiner V₁ V₂) (I₂₃ : LocalWhittakerIntertwiner V₂ V₃)
    (hmatch : I₁₂.targetWhittaker = I₂₃.sourceWhittaker) :
    LocalWhittakerIntertwiner V₁ V₃ where
  regSet := I₁₂.regSet ∩ I₂₃.regSet
  intertwiner s := (I₂₃.intertwiner s).comp (I₁₂.intertwiner s)
  sourceWhittaker := I₁₂.sourceWhittaker
  targetWhittaker := I₂₃.targetWhittaker
  sourceWhittaker_ne_zero := I₁₂.sourceWhittaker_ne_zero
  localCoeff s := I₁₂.localCoeff s * I₂₃.localCoeff s
  whittaker_intertwining s hs v := by
    calc
      (I₁₂.localCoeff s * I₂₃.localCoeff s) *
          I₂₃.targetWhittaker ((I₂₃.intertwiner s).comp (I₁₂.intertwiner s) v)
        = I₁₂.localCoeff s *
            (I₂₃.localCoeff s * I₂₃.targetWhittaker (I₂₃.intertwiner s (I₁₂.intertwiner s v))) := by
          simp [LinearMap.comp_apply, mul_assoc]
      _ = I₁₂.localCoeff s * I₁₂.targetWhittaker (I₁₂.intertwiner s v) := by
          rw [I₂₃.whittaker_intertwining s hs.2, ← hmatch]
      _ = I₁₂.sourceWhittaker v := I₁₂.whittaker_intertwining s hs.1 v
/-- Multiplicativity formula for `(I₁₂.comp I₂₃ hmatch).localCoeff s`. -/
lemma LocalWhittakerIntertwiner.comp_localCoeff
    (I₁₂ : LocalWhittakerIntertwiner V₁ V₂) (I₂₃ : LocalWhittakerIntertwiner V₂ V₃)
    (hmatch : I₁₂.targetWhittaker = I₂₃.sourceWhittaker) (s : ℂ) :
    (I₁₂.comp I₂₃ hmatch).localCoeff s = I₁₂.localCoeff s * I₂₃.localCoeff s := rfl
/-- Stage multiplicativity + uniqueness (Shahidi 1981, Theorem 3.1): any scalar `c` intertwining
`A₂₃(s) ∘ A₁₂(s)` at `s ∈ Ω₁₂ ∩ Ω₂₃` equals `C₁₂(s) * C₂₃(s)`. -/
theorem LocalWhittakerIntertwiner.comp_localCoeff_unique
    (I₁₂ : LocalWhittakerIntertwiner V₁ V₂) (I₂₃ : LocalWhittakerIntertwiner V₂ V₃)
    (hmatch : I₁₂.targetWhittaker = I₂₃.sourceWhittaker)
    {s : ℂ} (hs₁ : s ∈ I₁₂.regSet) (hs₂ : s ∈ I₂₃.regSet) {c : ℂ}
    (hc : ∀ v : V₁,
      c * I₂₃.targetWhittaker (I₂₃.intertwiner s (I₁₂.intertwiner s v)) =
        I₁₂.sourceWhittaker v) :
    c = I₁₂.localCoeff s * I₂₃.localCoeff s := (I₁₂.comp I₂₃ hmatch).localCoeff_unique ⟨hs₁, hs₂⟩ hc
/-- Finite `r`-stage parabolic tower induction: an ordered composite of `r` intertwining steps acts
on a Whittaker functional `λ` with exact local coefficient `∏ k : Fin r, C k`. -/
theorem towerIntertwiner_localCoeff_eq_prod
    {V : Type*} [AddCommGroup V] [Module ℂ V] (lam : V →ₗ[ℂ] ℂ) :
    ∀ (r : ℕ) (A : Fin r → (V →ₗ[ℂ] V)) (C : Fin r → ℂ),
      (∀ (k : Fin r) (v : V), C k * lam (A k v) = lam v) →
      ∀ v : V, (∏ k : Fin r, C k) * lam ((List.ofFn A).foldr LinearMap.comp LinearMap.id v) = lam v
  | 0, _, _, _, v => by simp
  | r + 1, A, C, hstage, v => by
    rw [Fin.prod_univ_succ, List.ofFn_succ, List.foldr_cons, LinearMap.comp_apply]
    let w : V := (List.ofFn (fun i : Fin r => A i.succ)).foldr LinearMap.comp LinearMap.id v
    calc
      (C 0 * ∏ i : Fin r, C i.succ) * lam (A 0 w)
        = (∏ i : Fin r, C i.succ) * (C 0 * lam (A 0 w)) := by ring
      _ = (∏ i : Fin r, C i.succ) * lam w := by rw [hstage 0 w]
      _ = lam v := towerIntertwiner_localCoeff_eq_prod lam r (fun i => A i.succ)
          (fun i => C i.succ) (fun i u => hstage i.succ u) v

/-! ### 5. Harish-Chandra Plancherel Measure Proportionality and Unitary Positivity -/

/-- Shahidi–Plancherel proportionality identity (Shahidi 1990, Theorem 3.5): when
`(γ₀ ^ 2 * μ) • A₂(-s)(A₁(s) v) = v`, one has `γ₀ ^ 2 * μ = C₁(s) * C₂(-s)`. -/
theorem plancherel_mul_eq_localCoeff_mul_dual
    (I₁ : LocalWhittakerIntertwiner V₁ V₂) (I₂ : LocalWhittakerIntertwiner V₂ V₁)
    (hmatch₁ : I₁.targetWhittaker = I₂.sourceWhittaker)
    (hmatch₂ : I₂.targetWhittaker = I₁.sourceWhittaker)
    {s γ₀ μ : ℂ} (hs₁ : s ∈ I₁.regSet) (hs₂ : -s ∈ I₂.regSet)
    (hcomp : ∀ v : V₁, (γ₀ ^ 2 * μ) • I₂.intertwiner (-s) (I₁.intertwiner s v) = v) :
    γ₀ ^ 2 * μ = I₁.localCoeff s * I₂.localCoeff (-s) := by
  obtain ⟨v₀, hv₀⟩ := I₁.sourceWhittaker_ne_zero
  have hkey : (γ₀ ^ 2 * μ) * I₁.sourceWhittaker v₀ =
      (I₁.localCoeff s * I₂.localCoeff (-s)) * I₁.sourceWhittaker v₀ := by
    calc
      (γ₀ ^ 2 * μ) * I₁.sourceWhittaker v₀
        = (γ₀ ^ 2 * μ) * (I₁.localCoeff s * I₂.sourceWhittaker (I₁.intertwiner s v₀)) := by
          rw [← hmatch₁, I₁.whittaker_intertwining s hs₁ v₀]
      _ = (γ₀ ^ 2 * μ) * (I₁.localCoeff s *
            (I₂.localCoeff (-s) *
              I₂.targetWhittaker (I₂.intertwiner (-s) (I₁.intertwiner s v₀)))) := by
          rw [I₂.whittaker_intertwining (-s) hs₂ (I₁.intertwiner s v₀)]
      _ = (I₁.localCoeff s * I₂.localCoeff (-s)) *
            I₁.sourceWhittaker ((γ₀ ^ 2 * μ) • I₂.intertwiner (-s) (I₁.intertwiner s v₀)) := by
          rw [hmatch₂, map_smul, smul_eq_mul]
          ring
      _ = (I₁.localCoeff s * I₂.localCoeff (-s)) * I₁.sourceWhittaker v₀ := by rw [hcomp v₀]
  exact mul_right_cancel₀ hv₀ hkey
/-- Explicit Plancherel density formula `μ = (C₁(s) * C₂(-s)) / γ₀ ^ 2` when `γ₀ ≠ 0`. -/
theorem plancherel_eq_localCoeff_mul_dual_div
    (I₁ : LocalWhittakerIntertwiner V₁ V₂) (I₂ : LocalWhittakerIntertwiner V₂ V₁)
    (hmatch₁ : I₁.targetWhittaker = I₂.sourceWhittaker)
    (hmatch₂ : I₂.targetWhittaker = I₁.sourceWhittaker)
    {s γ₀ μ : ℂ} (hγ₀ : γ₀ ≠ 0) (hs₁ : s ∈ I₁.regSet) (hs₂ : -s ∈ I₂.regSet)
    (hcomp : ∀ v : V₁, (γ₀ ^ 2 * μ) • I₂.intertwiner (-s) (I₁.intertwiner s v) = v) :
    μ = (I₁.localCoeff s * I₂.localCoeff (-s)) / γ₀ ^ 2 := by
  have hmul := plancherel_mul_eq_localCoeff_mul_dual I₁ I₂ hmatch₁ hmatch₂ hs₁ hs₂ hcomp
  exact eq_div_of_mul_eq (pow_ne_zero 2 hγ₀) (by linear_combination hmul)
/-- Unitary-axis norm-square Plancherel identity `γ₀ ^ 2 * μ(t) = ‖C₁(I * t)‖²` and `0 < μ(t)`. -/
theorem plancherel_unitary_eq_normSq
    (I₁ : LocalWhittakerIntertwiner V₁ V₂) (I₂ : LocalWhittakerIntertwiner V₂ V₁)
    (hmatch₁ : I₁.targetWhittaker = I₂.sourceWhittaker)
    (hmatch₂ : I₂.targetWhittaker = I₁.sourceWhittaker)
    {γ₀ : ℝ} (hγ₀ : γ₀ ≠ 0) {μ : ℝ → ℝ} {t : ℝ}
    (hs₁ : Complex.I * (t : ℂ) ∈ I₁.regSet) (hs₂ : -(Complex.I * (t : ℂ)) ∈ I₂.regSet)
    (hunit : I₂.localCoeff (-(Complex.I * (t : ℂ))) = star (I₁.localCoeff (Complex.I * (t : ℂ))))
    (hcomp : ∀ v : V₁,
      (((γ₀ : ℂ) ^ 2 * (μ t : ℂ)) •
        I₂.intertwiner (-(Complex.I * (t : ℂ))) (I₁.intertwiner (Complex.I * (t : ℂ)) v)) = v) :
    γ₀ ^ 2 * μ t = Complex.normSq (I₁.localCoeff (Complex.I * (t : ℂ))) ∧ 0 < μ t := by
  have hc := plancherel_mul_eq_localCoeff_mul_dual I₁ I₂ hmatch₁ hmatch₂ hs₁ hs₂ hcomp
  rw [hunit, Complex.star_def, Complex.mul_conj] at hc
  have hreal : γ₀ ^ 2 * μ t = Complex.normSq (I₁.localCoeff (Complex.I * (t : ℂ))) := by
    exact_mod_cast hc
  have hnsq_pos : 0 < Complex.normSq (I₁.localCoeff (Complex.I * (t : ℂ))) :=
    Complex.normSq_pos.mpr (I₁.localCoeff_ne_zero hs₁)
  exact ⟨hreal, (pos_iff_pos_of_mul_pos (hreal.symm ▸ hnsq_pos)).mp (sq_pos_of_ne_zero hγ₀)⟩
/-- Non-negativity `0 ≤ μ(t)` whenever `γ₀ ^ 2 * μ(t) = Complex.normSq (C(I * t))` and `γ₀ ≠ 0`. -/
lemma plancherel_unitary_nonneg {γ₀ : ℝ} (hγ₀ : γ₀ ≠ 0) {μ : ℝ → ℝ} {C : ℂ → ℂ} {t : ℝ}
    (h : γ₀ ^ 2 * μ t = Complex.normSq (C (Complex.I * (t : ℂ)))) : 0 ≤ μ t :=
  nonneg_of_mul_nonneg_right (h.symm ▸ Complex.normSq_nonneg _) (sq_pos_of_ne_zero hγ₀)
/-- Strict positivity equivalence `0 < μ(t) ↔ C(I * t) ≠ 0` along the unitary axis. -/
theorem plancherel_unitary_pos_iff {γ₀ : ℝ} (hγ₀ : γ₀ ≠ 0) {μ : ℝ → ℝ} {C : ℂ → ℂ} {t : ℝ}
    (h : γ₀ ^ 2 * μ t = Complex.normSq (C (Complex.I * (t : ℂ)))) :
    0 < μ t ↔ C (Complex.I * (t : ℂ)) ≠ 0 := by
  rw [← Complex.normSq_pos, ← h, mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hγ₀)]
/-- Rankin–Selberg Plancherel formula `γ₀ ^ 2 * μ(t) = Complex.normSq (rankinSelbergGamma(I*t))`. -/
theorem plancherel_rankinSelberg_unitary_eq_normSq
    (I₁ : LocalWhittakerIntertwiner V₁ V₂) (I₂ : LocalWhittakerIntertwiner V₂ V₁)
    (hmatch₁ : I₁.targetWhittaker = I₂.sourceWhittaker)
    (hmatch₂ : I₂.targetWhittaker = I₁.sourceWhittaker)
    {q : ℝ} (hq : 0 < q) (ε₀ : ℂ) (f : ℤ) {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ)
    (hC₁ : I₁.localCoeff = rankinSelbergGamma q ε₀ f α (star ∘ α) β (star ∘ β))
    (hC₂ : I₂.localCoeff = rankinSelbergGamma q (star ε₀) f (star ∘ α) α (star ∘ β) β)
    {γ₀ : ℝ} (hγ₀ : γ₀ ≠ 0) {μ : ℝ → ℝ} {t : ℝ}
    (hs₁ : Complex.I * (t : ℂ) ∈ I₁.regSet) (hs₂ : -(Complex.I * (t : ℂ)) ∈ I₂.regSet)
    (hcomp : ∀ v : V₁,
      (((γ₀ : ℂ) ^ 2 * (μ t : ℂ)) •
        I₂.intertwiner (-(Complex.I * (t : ℂ))) (I₁.intertwiner (Complex.I * (t : ℂ)) v)) = v) :
    γ₀ ^ 2 * μ t =
      Complex.normSq
        (rankinSelbergGamma q ε₀ f α (star ∘ α) β (star ∘ β) (Complex.I * (t : ℂ))) := by
  have hunit : I₂.localCoeff (-(Complex.I * (t : ℂ))) =
      star (I₁.localCoeff (Complex.I * (t : ℂ))) := by
    rw [hC₁, hC₂]
    exact rankinSelbergGamma_neg_mul_I_eq_star hq ε₀ f α β t
  simpa [hC₁] using
    (plancherel_unitary_eq_normSq I₁ I₂ hmatch₁ hmatch₂ hγ₀ hs₁ hs₂ hunit hcomp).1

end Intertwiner

/-! ### 6. Higher-Rank Non-Archimedean & Archimedean Ground Producers and Sharpness -/

/-- All-rank unitary phase Satake parameter producer `i ↦ exp(I * θ i)`. -/
noncomputable def unitaryPhaseSatake (n : ℕ) (θ : Fin n → ℝ) : Fin n → ℂ :=
  fun i => Complex.exp (Complex.I * (θ i : ℂ))
/-- Every `unitaryPhaseSatake n θ` tuple is tempered (`‖α i‖ = 1` for all `i : Fin n`). -/
theorem isTemperedSatake_unitaryPhaseSatake (n : ℕ) (θ : Fin n → ℝ) :
    IsTemperedSatake (unitaryPhaseSatake n θ) := fun i => by
  unfold unitaryPhaseSatake
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I (θ i)
/-- Explicit rank-`2` distinct real-sign Satake tuple `(1, -1)` on `GL_2`. -/
def gl2SignSatake : Fin 2 → ℂ := ![1, -1]
/-- Explicit rank-`2` distinct imaginary Satake tuple `(I, -I)` on `GL_2`. -/
noncomputable def gl2ImagSatake : Fin 2 → ℂ := ![Complex.I, -Complex.I]
/-- `gl2SignSatake` is tempered. -/
lemma isTemperedSatake_gl2SignSatake : IsTemperedSatake gl2SignSatake := fun i => by
  fin_cases i
  · simp [gl2SignSatake]
  · simp [gl2SignSatake]
/-- `gl2ImagSatake` is tempered. -/
lemma isTemperedSatake_gl2ImagSatake : IsTemperedSatake gl2ImagSatake := fun i => by
  fin_cases i
  · simp [gl2ImagSatake]
  · simp [gl2ImagSatake]
/-- Coordinate-sum Whittaker functional `v ↦ ∑ r : Fin (n + m), v r` on `ℂ^{n + m}`. -/
def coordWhittaker (n m : ℕ) : (Fin (n + m) → ℂ) →ₗ[ℂ] ℂ where
  toFun v := ∑ r : Fin (n + m), v r
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := by simp [Finset.mul_sum]
/-- Evaluation formula for `coordWhittaker`. -/
@[scoped simp] lemma coordWhittaker_apply (n m : ℕ) (v : Fin (n + m) → ℂ) :
    coordWhittaker n m v = ∑ r : Fin (n + m), v r := rfl
/-- Coordinate-reversing Weyl involution `τ(v)_r = v_{r.rev}` on `ℂ^{n + m}`. -/
def blockFlipLinearMap (n m : ℕ) : (Fin (n + m) → ℂ) →ₗ[ℂ] (Fin (n + m) → ℂ) where
  toFun v r := v r.rev
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
private lemma coordWhittaker_blockFlip (n m : ℕ) (v : Fin (n + m) → ℂ) :
    coordWhittaker n m (blockFlipLinearMap n m v) = coordWhittaker n m v :=
  Fintype.sum_equiv Fin.revPerm (fun r => v r.rev) v (fun _ => rfl)
/-- All-rank non-archimedean principal-series `LocalWhittakerIntertwiner` on `ℂ^{n + m}`. -/
noncomputable def nonarchPrincipalIntertwiner (n m : ℕ) [NeZero n]
    (q : ℝ) (hq : 0 < q) (ε₀ : ℂ) (hε : ε₀ ≠ 0) (f : ℤ) (α : Fin n → ℂ) (β : Fin m → ℂ) :
    LocalWhittakerIntertwiner (Fin (n + m) → ℂ) (Fin (n + m) → ℂ) where
  regSet := {s : ℂ | localInvEulerFactor q α β s ≠ 0 ∧
    localInvEulerFactor q (star ∘ α) (star ∘ β) (1 - s) ≠ 0}
  intertwiner s :=
    (rankinSelbergGamma q ε₀ f α (star ∘ α) β (star ∘ β) s)⁻¹ • blockFlipLinearMap n m
  sourceWhittaker := coordWhittaker n m
  targetWhittaker := coordWhittaker n m
  sourceWhittaker_ne_zero := ⟨fun _ => 1, by
    have hpos : 0 < n + m := Nat.add_pos_left (Nat.pos_of_ne_zero NeZero.out) m
    have hsum : coordWhittaker n m (fun _ => 1) = ((n + m : ℕ) : ℂ) := by simp
    exact hsum ▸ Nat.cast_ne_zero.mpr hpos.ne'⟩
  localCoeff := rankinSelbergGamma q ε₀ f α (star ∘ α) β (star ∘ β)
  whittaker_intertwining s hs v := by
    have hgam_ne : rankinSelbergGamma q ε₀ f α (star ∘ α) β (star ∘ β) s ≠ 0 :=
      mul_ne_zero (localEpsilonFactor_ne_zero hq hε f s) (div_ne_zero hs.1 hs.2)
    rw [LinearMap.smul_apply, map_smul, coordWhittaker_blockFlip, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hgam_ne, one_mul]
/-- Concrete rank-`(2, 2)` non-archimedean ground producer on `GL_2 × GL_2` (`ℂ^4`) at `q = 2`. -/
noncomputable def gl2RankTwoSignImagIntertwiner :
    LocalWhittakerIntertwiner (Fin 4 → ℂ) (Fin 4 → ℂ) :=
  nonarchPrincipalIntertwiner 2 2 2 zero_lt_two 1 one_ne_zero 0 gl2SignSatake gl2ImagSatake
/-- At rank `(2, 2)` with `(1, -1)` and `(I, -I)` and `q = 2`, `0` lies in `regSet`. -/
theorem gl2RankTwoSignImag_zero_mem_regSet :
    (0 : ℂ) ∈ gl2RankTwoSignImagIntertwiner.regSet := by
  refine ⟨?_, ?_⟩
  · unfold localInvEulerFactor
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro j _ h0
    have him := congr_arg Complex.im (by simpa using (sub_eq_zero.mp h0).symm :
      gl2SignSatake i * gl2ImagSatake j = 1)
    fin_cases i
    · fin_cases j
      · simp [gl2SignSatake, gl2ImagSatake] at him
      · simp [gl2SignSatake, gl2ImagSatake] at him
    · fin_cases j
      · simp [gl2SignSatake, gl2ImagSatake] at him
      · simp [gl2SignSatake, gl2ImagSatake] at him
  · rw [show (1 - (0 : ℂ)) = 1 + Complex.I * ((0 : ℝ) : ℂ) by simp]
    apply localInvEulerFactor_one_add_mul_I_ne_zero one_lt_two
    intro i j
    simp only [Function.comp_apply, norm_mul, Complex.star_def, RCLike.norm_conj,
      isTemperedSatake_gl2SignSatake i, isTemperedSatake_gl2ImagSatake j]
    norm_num
/-- Shahidi's local coefficient for `gl2RankTwoSignImagIntertwiner` is nonzero at `s = 0`. -/
theorem gl2RankTwoSignImag_localCoeff_zero_ne_zero :
    gl2RankTwoSignImagIntertwiner.localCoeff 0 ≠ 0 :=
  gl2RankTwoSignImagIntertwiner.localCoeff_ne_zero gl2RankTwoSignImag_zero_mem_regSet
/-- All-rank complex archimedean principal-series `LocalWhittakerIntertwiner` on `ℂ^{n+m}`. -/
noncomputable def archPrincipalIntertwiner (n m : ℕ) [NeZero n]
    (μ : Fin n → ℂ) (ν : Fin m → ℂ) (k₁ : Fin n → ℤ) (k₂ : Fin m → ℤ) :
    LocalWhittakerIntertwiner (Fin (n + m) → ℂ) (Fin (n + m) → ℂ) where
  regSet := {s : ℂ | archimedeanLocalCoeff μ ν k₁ k₂ s ≠ 0}
  intertwiner s := (archimedeanLocalCoeff μ ν k₁ k₂ s)⁻¹ • blockFlipLinearMap n m
  sourceWhittaker := coordWhittaker n m
  targetWhittaker := coordWhittaker n m
  sourceWhittaker_ne_zero := ⟨fun _ => 1, by
    have hpos : 0 < n + m := Nat.add_pos_left (Nat.pos_of_ne_zero NeZero.out) m
    have hsum : coordWhittaker n m (fun _ => 1) = ((n + m : ℕ) : ℂ) := by simp
    exact hsum ▸ Nat.cast_ne_zero.mpr hpos.ne'⟩
  localCoeff := archimedeanLocalCoeff μ ν k₁ k₂
  whittaker_intertwining s hs v := by
    rw [LinearMap.smul_apply, map_smul, coordWhittaker_blockFlip, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hs, one_mul]
/-- Concrete rank-`(2, 2)` complex archimedean producer on `GL_2(ℂ) × GL_2(ℂ)` (`ℂ^4`). -/
noncomputable def gl2ComplexPrincipalIntertwiner :
    LocalWhittakerIntertwiner (Fin 4 → ℂ) (Fin 4 → ℂ) :=
  archPrincipalIntertwiner 2 2 0 0 (fun _ => 1) (fun _ => 0)
/-- Every point `I * t` (`t : ℝ`) belongs to `gl2ComplexPrincipalIntertwiner.regSet`. -/
theorem gl2ComplexPrincipal_imaginary_mem_regSet (t : ℝ) :
    Complex.I * (t : ℂ) ∈ gl2ComplexPrincipalIntertwiner.regSet := by
  change archimedeanLocalCoeff (0 : Fin 2 → ℂ) (0 : Fin 2 → ℂ)
      (fun _ => 1) (fun _ => 0) (Complex.I * (t : ℂ)) ≠ 0
  unfold archimedeanLocalCoeff
  rw [Finset.prod_ne_zero_iff]
  intro i _
  rw [Finset.prod_ne_zero_iff]
  intro j _
  refine div_ne_zero (fun h0 => ?_)
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hre := congr_arg Complex.re h0
  simp at hre
/-- Harish-Chandra Plancherel fourth-power polynomial density on `GL_2(ℂ) × GL_2(ℂ)`:
`Complex.normSq (C(I * t)) = ((t ^ 2 + 1 / 4) / (4 * π ^ 2)) ^ 4 > 0`. -/
theorem gl2ComplexPrincipal_plancherel_formula (t : ℝ) :
    Complex.normSq (gl2ComplexPrincipalIntertwiner.localCoeff (Complex.I * (t : ℂ))) =
      ((t ^ 2 + 1 / 4) / (4 * Real.pi ^ 2)) ^ 4 ∧
      0 < Complex.normSq (gl2ComplexPrincipalIntertwiner.localCoeff (Complex.I * (t : ℂ))) := by
  have hval : gl2ComplexPrincipalIntertwiner.localCoeff (Complex.I * (t : ℂ)) =
      (((Complex.I * (t : ℂ) + 1 / 2) / (2 * (Real.pi : ℂ))) ^ 4) := by
    change archimedeanLocalCoeff (0 : Fin 2 → ℂ) (0 : Fin 2 → ℂ)
        (fun _ => 1) (fun _ => 0) (Complex.I * (t : ℂ)) = _
    unfold archimedeanLocalCoeff
    simp
    ring
  have hsingle : Complex.normSq ((Complex.I * (t : ℂ) + 1 / 2) / (2 * (Real.pi : ℂ))) =
      (t ^ 2 + 1 / 4) / (4 * Real.pi ^ 2) := by
    rw [map_div₀, Complex.normSq_apply, Complex.normSq_apply]
    simp
    ring
  have hpow : Complex.normSq (gl2ComplexPrincipalIntertwiner.localCoeff (Complex.I * (t : ℂ))) =
      ((t ^ 2 + 1 / 4) / (4 * Real.pi ^ 2)) ^ 4 := by rw [hval, map_pow, hsingle]
  refine ⟨hpow, ?_⟩
  rw [hpow]
  exact pow_pos (div_pos (by nlinarith [sq_nonneg t]) (by positivity)) 4
/-- Sharpness of Whittaker non-degeneracy: when `λ₁ = 0`, distinct `c₁ ≠ c₂` satisfy the law. -/
theorem degenerate_whittaker_nonunique_localCoeff
    (V : Type*) [AddCommGroup V] [Module ℂ V] :
    ∃ (lam : V →ₗ[ℂ] ℂ) (A : V →ₗ[ℂ] V) (c₁ c₂ : ℂ),
      c₁ ≠ c₂ ∧ (∀ v : V, c₁ * lam (A v) = lam v) ∧ (∀ v : V, c₂ * lam (A v) = lam v) := by
  refine ⟨0, 0, 1, 2, by norm_num, ?_, ?_⟩
  · intro _
    simp
  · intro _
    simp
/-- Sharpness at unramified self-dual and reducible complementary-series points (`n, m ≥ 1`,
`1 < q`): `P_q(1, 1; 1) ≠ 0`, `γ_q(1, 1; 0) = 0`, and `P_q(1, 1; 1 - 1) = 0`. -/
theorem reducible_point_euler_vanishing_sharpness (n m : ℕ) [NeZero n] [NeZero m]
    {q : ℝ} (hq : 1 < q) :
    localInvEulerFactor q (fun _ : Fin n => 1) (fun _ : Fin m => 1) 1 ≠ 0 ∧
      rankinSelbergGamma q 1 0 (fun _ : Fin n => 1) (fun _ : Fin n => 1)
        (fun _ : Fin m => 1) (fun _ : Fin m => 1) 0 = 0 ∧
      localInvEulerFactor q (fun _ : Fin n => 1) (fun _ : Fin m => 1) (1 - 1) = 0 := by
  have heuler1 : localInvEulerFactor q (fun _ : Fin n => 1) (fun _ : Fin m => 1) 1 ≠ 0 :=
    localInvEulerFactor_ne_zero_of_tempered hq (fun _ => by simp) (fun _ => by simp) (by simp)
  have heuler0 : localInvEulerFactor q (fun _ : Fin n => 1) (fun _ : Fin m => 1) 0 = 0 := by
    unfold localInvEulerFactor
    apply Finset.prod_eq_zero (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero NeZero.out⟩)
    apply Finset.prod_eq_zero (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero NeZero.out⟩)
    simp
  refine ⟨heuler1, ?_, by simpa using heuler0⟩
  unfold rankinSelbergGamma
  rw [heuler0, zero_div, mul_zero]

end Automorphic.ShahidiPlancherel
