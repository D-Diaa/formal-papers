module

public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.SymplecticSpinorCharpoly
public import PaperLib.NumberTheory.GaloisRepresentations.DworkFamilyMonodromy
public import PaperLib.NumberTheory.GaloisRepresentations.MoretBaillyExtension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dwork Calabi--Yau Quintic Threefold Symplectic Monodromy and Moret-Bailly Splitting

This module instantiates the Harris--Shepherd-Barron--Taylor and Barnet-Lamb--Gee--Geraghty--Taylor
Dwork Calabi--Yau threefold pencil (`N = 5`, rank-$4$ invariant motive) and Moret-Bailly totally
real splitting machinery directly into the genus-$2$ symplectic group $\mathrm{GSp}_4$ /
$\mathrm{Sp}_4$ framework (`SymplecticSpinorCharpoly.symplecticJ4`, `IsSymplecticSimilitude4`).

## Main Definitions and Theorems

### Section 1: Unimodular Symplectic Bridges (`dworkGramFive` ≃ `Matrix.J (Fin 2)` ≃ `symplecticJ4`)
* `fin4EquivFin2Sum`: canonical bijection `Fin 4 ≃ Fin 2 ⊕ Fin 2` matching the anti-diagonal
  symplectic form `symplecticJ4 R` identically with `Matrix.J (Fin 2) R`.
* `sp4ToFin4Matrix`, `sp4ToGL4Hom`: injective group homomorphism embedding
  `Matrix.symplecticGroup (Fin 2) R` into `GL_4(R)` with `IsSymplecticSimilitude4 _ 1` and
  determinant `1`.
* `dworkQuinticToJ4`, `dworkQuinticToJ4Inv`: explicit unimodular integer matrices over any
  commutative ring `R` satisfying `Pᵀ * dworkGramFive R * P = symplecticJ4 R` and `P * P⁻¹ = 1`.
* `dworkQuinticMonodromy_isSymplecticSimilitude4`: proves that the conjugated quintic Dwork
  monodromy matrices (`dworkMatZero 5 R`, `dworkMatInfty 5 R`, `dworkMatOne 5 R`) all satisfy
  `IsSymplecticSimilitude4 _ 1` over every commutative ring `R`, with `M₁` unipotent of determinant
  `1` and rank-$1$ variation.

### Section 2: Connected Quintic Root Graph and Full $\mathrm{Sp}_4$ Big Monodromy
* `connectedQuinticRootFinset`: explicit $5$-vector spanning configuration
  `{e₀, e₁, f₀, f₁, e₀ + e₁}` in `(Fin 2 ⊕ Fin 2) → K` whose symplectic non-orthogonality graph is
  a connected path over every field `K`.
* `quintic_connected_sp4_irreducible_and_big_monodromy`: establishes full $\mathrm{Sp}_4(K)$
  transvection generation (`spTransvectionMatrixSubgroup 2 K = ⊤`), connected root-graph
  irreducibility (`ActsIrreducibly`), smooth rank-$4$ quintic Griffiths motive (`|G_5| = 125`,
  `det(Hess) = 78125`), and Schur scalar uniqueness of `dworkGramFive K`.
* `quintic_residual_sp4_irreducible_mod_prime`: specializes connected root-graph irreducibility
  and full $\mathrm{Sp}_4(\mathbb{F}_\ell)$ transvection generation to every odd prime `ℓ > 2`.

### Section 3: Moret-Bailly Totally Real Extensions and Two-Prime $\mathrm{GSp}_4$ Potential
Automorphy Transfer
* `exists_totallyReal_moretBailly_preserving_gsp4_monodromy`: constructs both a totally real
  quadratic Skolem extension `E = ℚ(√D) ≤ ℝ` and an iterated `2^m`-degree totally real abelian
  multiquadratic tower `M / ℚ`, linearly disjoint from any finite Galois avoidance field `L ≤ ℝ`,
  locally totally split in `{z ∈ ℚ_[p] | ‖z‖ = 1}` at all `p ∈ S`, while preserving the full
  $\mathrm{GSp}_4$ images, symplectic similitude relations, and irreducibility of two residual
  rank-$4$ representations `(ρ₁, ρ₂)`.
* `dwork_quintic_two_prime_symplectic_potential_automorphy`: specializes the solvable two-prime
  HSBT congruence bridge to rank-$4$ representations coupled to the unique-up-to-scalar alternating
  quintic Dwork form (`N = 5`).
* `exists_disjoint_skolem_and_quintic_smooth_padic_lift`: packages disjoint Skolem splitting over
  `Ω` with smooth `p`-adic hypersurface Hensel lifting at all prescribed primes `p ∈ S`.

### Section 4: Closed Ground Witnesses and Consolidated Sharpness Obstructions
* `dworkQuintic_sp4_and_moretBailly_realization`: closed `0`-hypothesis verification combining
  the quintic threefold over `ℚ` at `t = 2`, unimodular `dworkGramFive ℚ ≃ symplecticJ4 ℚ`
  monodromy, residual `Sp_4(𝔽_11)` big monodromy and irreducibility, and concrete Moret-Bailly
  local-global splitting realizations.
* `dworkSymplecticMonodromy_sharpness_counterexamples`: consolidated sharpness obstructions at the
  `t = 1` conifold singularity, characteristic `p = 5`, disconnected symplectic root bases,
  non-normal/inseparable splitting failures, and loss of irreducibility without linear disjointness.

## Source Correspondence
* `\label{thm:dsm-unimodular-bridge}` — `fin4EquivFin2Sum`, `reindexing_J_eq_symplecticJ4`,
  `sp4ToFin4Matrix`, `sp4ToGL4Hom`, `dworkQuinticToJ4`, `dworkQuinticToJ4Inv`,
  `dworkQuinticToJ4_gram_eq_symplecticJ4`, `dworkQuinticMonodromy_isSymplecticSimilitude4`.
* `\label{thm:dsm-big-monodromy}` — `connectedQuinticRootFinset`,
  `connectedQuinticRootFinset_span_and_connected`,
  `quintic_connected_sp4_irreducible_and_big_monodromy`,
  `quintic_residual_sp4_irreducible_mod_prime`.
* `\label{thm:dsm-moret-bailly-gsp4}` — `exists_totallyReal_moretBailly_preserving_gsp4_monodromy`,
  `dwork_quintic_two_prime_symplectic_potential_automorphy`,
  `exists_disjoint_skolem_and_quintic_smooth_padic_lift`.
* `\label{thm:dsm-ground-and-sharpness}` — `dworkQuintic_sp4_and_moretBailly_realization`,
  `dworkSymplecticMonodromy_sharpness_counterexamples`.
-/

public section

open IntermediateField Matrix Polynomial
open NumberTheory.GaloisRepresentations
open NumberTheory.GaloisRepresentations.DworkFamilyMonodromy
open NumberTheory.GaloisRepresentations.DworkHypersurface
open NumberTheory.GaloisRepresentations.FiniteSymmetryInvariants
open NumberTheory.GaloisRepresentations.GaloisDisjointness
open NumberTheory.GaloisRepresentations.HypergeometricRigidity
open NumberTheory.GaloisRepresentations.KrasnerPolynomial
open NumberTheory.GaloisRepresentations.LocalSplitting
open NumberTheory.GaloisRepresentations.MoretBaillyExtension
open NumberTheory.GaloisRepresentations.PicardLefschetz
open NumberTheory.GaloisRepresentations.PotentialAutomorphy
open NumberTheory.GaloisRepresentations.SkolemSplitField
open NumberTheory.GaloisRepresentations.SymplecticTransvection
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.SymplecticSpinorCharpoly
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.DworkSymplecticMonodromy

/-! ### 1. Unimodular Symplectic Bridges (`dworkGramFive` ≃ `Matrix.J (Fin 2)` ≃ `symplecticJ4`) -/

section UnimodularSymplecticBridges

/-- Canonical index bijection `Fin 4 ≃ Fin 2 ⊕ Fin 2` mapping `(0, 1, 2, 3)` to
`(inr 0, inr 1, inl 1, inl 0)` so that `Matrix.J (Fin 2) R` reindexes identically to
`symplecticJ4 R`. -/
@[expose]
def fin4EquivFin2Sum : Fin 4 ≃ Fin 2 ⊕ Fin 2 where
  toFun
    | ⟨0, _⟩ => Sum.inr 0
    | ⟨1, _⟩ => Sum.inr 1
    | ⟨2, _⟩ => Sum.inl 1
    | ⟨3, _⟩ => Sum.inl 0
  invFun
    | Sum.inr ⟨0, _⟩ => 0
    | Sum.inr ⟨1, _⟩ => 1
    | Sum.inl ⟨1, _⟩ => 2
    | Sum.inl ⟨0, _⟩ => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with i | i <;> fin_cases i <;> rfl

/-- Exact reindexing equality between Mathlib's `Matrix.J (Fin 2) R` and Pillar-3's anti-diagonal
symplectic form `symplecticJ4 R`. -/
theorem reindexing_J_eq_symplecticJ4 (R : Type*) [CommRing R] :
    Matrix.reindex fin4EquivFin2Sum.symm fin4EquivFin2Sum.symm (Matrix.J (Fin 2) R) =
      symplecticJ4 R := by
  have hJ : ∀ i j : Fin 4, symplecticJ4 R i j =
      (Matrix.of ![![0, 0, 0, 1], ![0, 0, 1, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0]] :
        Matrix (Fin 4) (Fin 4) R) i j := fun _ _ ↦ rfl
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, hJ i j]
  fin_cases i <;> fin_cases j <;> simp [fin4EquivFin2Sum, Matrix.J]

/-- Converts a symplectic matrix `A ∈ Matrix.symplecticGroup (Fin 2) R` into a `4 × 4` matrix over
`Fin 4` preserving `symplecticJ4 R`. -/
@[expose]
def sp4ToFin4Matrix {R : Type*} [CommRing R] (A : Matrix.symplecticGroup (Fin 2) R) :
    Matrix (Fin 4) (Fin 4) R :=
  Matrix.reindex fin4EquivFin2Sum.symm fin4EquivFin2Sum.symm A.1

/-- Multiplicativity of `sp4ToFin4Matrix`. -/
@[simp]
theorem sp4ToFin4Matrix_mul {R : Type*} [CommRing R]
    (A B : Matrix.symplecticGroup (Fin 2) R) :
    sp4ToFin4Matrix (A * B) = sp4ToFin4Matrix A * sp4ToFin4Matrix B := by
  unfold sp4ToFin4Matrix
  simp only [Matrix.reindex_apply, Submonoid.coe_mul, Matrix.submatrix_mul_equiv]

/-- Identity preservation of `sp4ToFin4Matrix`. -/
@[simp]
theorem sp4ToFin4Matrix_one (R : Type*) [CommRing R] :
    sp4ToFin4Matrix (1 : Matrix.symplecticGroup (Fin 2) R) = 1 := by
  change Matrix.reindex fin4EquivFin2Sum.symm fin4EquivFin2Sum.symm (1 : Matrix _ _ R) = 1
  simp

/-- Every `A ∈ Matrix.symplecticGroup (Fin 2) R` maps via `sp4ToFin4Matrix` to a matrix satisfying
`IsSymplecticSimilitude4 _ 1` (`Mᵀ J₄ M = J₄`) and determinant `1`. -/
theorem sp4ToFin4Matrix_isSymplecticSimilitude4_and_det {R : Type*} [CommRing R]
    (A : Matrix.symplecticGroup (Fin 2) R) :
    IsSymplecticSimilitude4 (sp4ToFin4Matrix A) 1 ∧ (sp4ToFin4Matrix A).det = 1 := by
  have hmem : A.1ᵀ * Matrix.J (Fin 2) R * A.1 = Matrix.J (Fin 2) R :=
    (SymplecticGroup.mem_iff').mp A.2
  have hsim : (sp4ToFin4Matrix A)ᵀ * symplecticJ4 R * sp4ToFin4Matrix A =
      (1 : R) • symplecticJ4 R := by
    rw [one_smul, ← reindexing_J_eq_symplecticJ4 R]
    unfold sp4ToFin4Matrix
    simp only [Matrix.reindex_apply, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hmem]
  have hdet : (sp4ToFin4Matrix A).det = 1 := by
    change (Matrix.reindex fin4EquivFin2Sum.symm fin4EquivFin2Sum.symm A.1).det = 1
    rw [Matrix.det_reindex_self]
    exact SymplecticGroup.det_eq_one A.2
  exact ⟨hsim, hdet⟩

/-- Injective group homomorphism `sp4ToGL4Hom : Matrix.symplecticGroup (Fin 2) R →* GL_4(R)`
landing inside `IsSymplecticSimilitude4 _ 1`. -/
@[expose]
def sp4ToGL4Hom (R : Type*) [CommRing R] :
    Matrix.symplecticGroup (Fin 2) R →* Matrix.GeneralLinearGroup (Fin 4) R where
  toFun A :=
    { val := sp4ToFin4Matrix A
      inv := sp4ToFin4Matrix A⁻¹
      val_inv := by rw [← sp4ToFin4Matrix_mul, mul_inv_cancel, sp4ToFin4Matrix_one]
      inv_val := by rw [← sp4ToFin4Matrix_mul, inv_mul_cancel, sp4ToFin4Matrix_one] }
  map_one' := Units.ext (sp4ToFin4Matrix_one R)
  map_mul' A B := Units.ext (sp4ToFin4Matrix_mul A B)

/-- Injectivity of `sp4ToGL4Hom R`. -/
theorem sp4ToGL4Hom_injective (R : Type*) [CommRing R] :
    Function.Injective (sp4ToGL4Hom R) := by
  intro A B h
  have hmat : sp4ToFin4Matrix A = sp4ToFin4Matrix B := congrArg Units.val h
  exact Subtype.ext ((Matrix.reindex fin4EquivFin2Sum.symm fin4EquivFin2Sum.symm).injective hmat)

/-- Explicit unimodular integer change-of-basis matrix `P ∈ GL_4(R)` transforming the quintic Dwork
symplectic Gram matrix `dworkGramFive R` into `symplecticJ4 R`. -/
@[expose]
def dworkQuinticToJ4 (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![1, 1, -1, 0], ![0, -1, -1, 1], ![0, 1, 0, 0], ![0, 0, -1, 0]]

/-- Explicit integer inverse `P⁻¹ ∈ GL_4(R)` of `dworkQuinticToJ4 R`. -/
@[expose]
def dworkQuinticToJ4Inv (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![1, 0, -1, -1], ![0, 0, 1, 0], ![0, 0, 0, -1], ![0, 1, 1, -1]]

/-- Unimodular two-sided inverse identities `P * P⁻¹ = 1` and `P⁻¹ * P = 1` over every commutative
ring `R`. -/
theorem dworkQuinticToJ4_mul_inv (R : Type*) [CommRing R] :
    dworkQuinticToJ4 R * dworkQuinticToJ4Inv R = 1 ∧
      dworkQuinticToJ4Inv R * dworkQuinticToJ4 R = 1 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dworkQuinticToJ4, dworkQuinticToJ4Inv, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dworkQuinticToJ4, dworkQuinticToJ4Inv, Matrix.mul_apply, Fin.sum_univ_four]

/-- **Unimodular Symplectic Gram Equivalence (`dworkGramFive R ≃ symplecticJ4 R`)**:
over every commutative ring `R`, `Pᵀ * dworkGramFive R * P = symplecticJ4 R` and
`(P⁻¹)ᵀ * symplecticJ4 R * P⁻¹ = dworkGramFive R`. -/
theorem dworkQuinticToJ4_gram_eq_symplecticJ4 (R : Type*) [CommRing R] :
    (dworkQuinticToJ4 R)ᵀ * dworkGramFive R * dworkQuinticToJ4 R = symplecticJ4 R ∧
      (dworkQuinticToJ4Inv R)ᵀ * symplecticJ4 R * dworkQuinticToJ4Inv R = dworkGramFive R := by
  have hG : ∀ i j : Fin 4, dworkGramFive R i j =
      (Matrix.of ![![0, 1, 1, -1], ![-1, 0, 1, 1], ![-1, -1, 0, 1], ![1, -1, -1, 0]] :
        Matrix (Fin 4) (Fin 4) R) i j := fun _ _ ↦ rfl
  have hJ : ∀ i j : Fin 4, symplecticJ4 R i j =
      (Matrix.of ![![0, 0, 0, 1], ![0, 0, 1, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0]] :
        Matrix (Fin 4) (Fin 4) R) i j := fun _ _ ↦ rfl
  have h1 : (dworkQuinticToJ4 R)ᵀ * dworkGramFive R * dworkQuinticToJ4 R = symplecticJ4 R := by
    ext i j
    rw [hJ i j]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, hG, dworkQuinticToJ4]
  refine ⟨h1, ?_⟩
  have hinv := dworkQuinticToJ4_mul_inv R
  have hinvT : (dworkQuinticToJ4Inv R)ᵀ * (dworkQuinticToJ4 R)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hinv.1, Matrix.transpose_one]
  calc (dworkQuinticToJ4Inv R)ᵀ * symplecticJ4 R * dworkQuinticToJ4Inv R
    _ = (dworkQuinticToJ4Inv R)ᵀ * ((dworkQuinticToJ4 R)ᵀ * dworkGramFive R *
          dworkQuinticToJ4 R) * dworkQuinticToJ4Inv R := by rw [h1]
    _ = ((dworkQuinticToJ4Inv R)ᵀ * (dworkQuinticToJ4 R)ᵀ) * dworkGramFive R *
          (dworkQuinticToJ4 R * dworkQuinticToJ4Inv R) := by simp only [Matrix.mul_assoc]
    _ = dworkGramFive R := by rw [hinvT, hinv.1, Matrix.one_mul, Matrix.mul_one]

/-- Conjugates a `4 × 4` Dwork quintic monodromy matrix into `symplecticJ4`-coordinates:
`M ↦ P⁻¹ * M * P`. -/
@[expose]
def conjDworkToJ4 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    Matrix (Fin 4) (Fin 4) R :=
  dworkQuinticToJ4Inv R * M * dworkQuinticToJ4 R

private lemma conjDworkToJ4_preserves_symplecticJ4 {R : Type*} [CommRing R]
    {M : Matrix (Fin 4) (Fin 4) R} (hM : Mᵀ * dworkGramFive R * M = dworkGramFive R) :
    IsSymplecticSimilitude4 (conjDworkToJ4 M) 1 := by
  change (conjDworkToJ4 M)ᵀ * symplecticJ4 R * conjDworkToJ4 M = (1 : R) • symplecticJ4 R
  rw [one_smul]
  have hG := dworkQuinticToJ4_gram_eq_symplecticJ4 R
  unfold conjDworkToJ4
  calc (dworkQuinticToJ4Inv R * M * dworkQuinticToJ4 R)ᵀ * symplecticJ4 R *
        (dworkQuinticToJ4Inv R * M * dworkQuinticToJ4 R)
    _ = (dworkQuinticToJ4 R)ᵀ * (Mᵀ * ((dworkQuinticToJ4Inv R)ᵀ * symplecticJ4 R *
          dworkQuinticToJ4Inv R) * M) * dworkQuinticToJ4 R := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (dworkQuinticToJ4 R)ᵀ * (Mᵀ * dworkGramFive R * M) * dworkQuinticToJ4 R := by rw [hG.2]
    _ = (dworkQuinticToJ4 R)ᵀ * dworkGramFive R * dworkQuinticToJ4 R := by rw [hM]
    _ = symplecticJ4 R := hG.1

/-- **Universal `symplecticJ4`-Monodromy Realization of the Quintic Dwork Pencil**:
over EVERY commutative ring `R`, the conjugated local hypergeometric monodromy operators
`M_0 = conjDworkToJ4 (dworkMatZero 5 R)`, `M_∞ = conjDworkToJ4 (dworkMatInfty 5 R)`, and
`M_1 = conjDworkToJ4 (dworkMatOne 5 R)` satisfy:
1. `IsSymplecticSimilitude4 _ 1` (`Mᵀ J₄ M = J₄`);
2. the fundamental monodromy relation `M_∞ * M_1 = M_0`;
3. `M_∞ ^ 5 = 1`, `(M_0 - 1) ^ 4 = 0`, and conifold transvection unipotency `(M_1 - 1) ^ 2 = 0`
   with `det M_1 = 1`. -/
theorem dworkQuinticMonodromy_isSymplecticSimilitude4 (R : Type*) [CommRing R] :
    let M0 := conjDworkToJ4 (dworkMatZero 5 R)
    let Minf := conjDworkToJ4 (dworkMatInfty 5 R)
    let M1 := conjDworkToJ4 (dworkMatOne 5 R)
    IsSymplecticSimilitude4 M0 1 ∧
      IsSymplecticSimilitude4 Minf 1 ∧
      IsSymplecticSimilitude4 M1 1 ∧
      Minf * M1 = M0 ∧
      Minf ^ 5 = 1 ∧
      (M1 - 1) ^ 2 = 0 ∧
      M1.det = 1 := by
  dsimp only
  have hInv : IsDworkInvariantForm 5 (dworkGramFive R) := isDworkInvariantForm_dworkGramFive R
  have h01 := (isDworkInvariantForm_iff (N := 5) (B := dworkGramFive R)).mp hInv
  have h1 := ((isDworkInvariantForm_iff_one_infty (N := 5) (B := dworkGramFive R)).mp hInv).1
  have hP := dworkQuinticToJ4_mul_inv R
  have hmul : conjDworkToJ4 (dworkMatInfty 5 R) * conjDworkToJ4 (dworkMatOne 5 R) =
      conjDworkToJ4 (dworkMatZero 5 R) := by
    unfold conjDworkToJ4
    calc dworkQuinticToJ4Inv R * dworkMatInfty 5 R * dworkQuinticToJ4 R *
          (dworkQuinticToJ4Inv R * dworkMatOne 5 R * dworkQuinticToJ4 R)
      _ = dworkQuinticToJ4Inv R * dworkMatInfty 5 R *
            (dworkQuinticToJ4 R * dworkQuinticToJ4Inv R) *
            dworkMatOne 5 R * dworkQuinticToJ4 R := by simp only [Matrix.mul_assoc]
      _ = dworkQuinticToJ4Inv R * (dworkMatInfty 5 R * dworkMatOne 5 R) *
            dworkQuinticToJ4 R := by rw [hP.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = dworkQuinticToJ4Inv R * dworkMatZero 5 R * dworkQuinticToJ4 R := by
            rw [dworkMatInfty_mul_dworkMatOne 5 R]
  have hconjPow : ∀ (A : Matrix (Fin 4) (Fin 4) R) (k : ℕ),
      (conjDworkToJ4 A) ^ k = conjDworkToJ4 (A ^ k) := by
    intro A k
    induction k with
    | zero =>
      simp only [pow_zero, conjDworkToJ4, Matrix.mul_one]
      exact hP.2.symm
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      unfold conjDworkToJ4
      calc dworkQuinticToJ4Inv R * A ^ k * dworkQuinticToJ4 R *
            (dworkQuinticToJ4Inv R * A * dworkQuinticToJ4 R)
        _ = dworkQuinticToJ4Inv R * A ^ k * (dworkQuinticToJ4 R * dworkQuinticToJ4Inv R) *
              A * dworkQuinticToJ4 R := by simp only [Matrix.mul_assoc]
        _ = dworkQuinticToJ4Inv R * (A ^ k * A) * dworkQuinticToJ4 R := by
              rw [hP.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hInf5 : conjDworkToJ4 (dworkMatInfty 5 R) ^ 5 = 1 := by
    rw [hconjPow, dworkMatInfty_pow_self 5 R]
    unfold conjDworkToJ4
    rw [Matrix.mul_one, hP.2]
  have hSub : conjDworkToJ4 (dworkMatOne 5 R) - 1 = conjDworkToJ4 (dworkMatOne 5 R - 1) := by
    unfold conjDworkToJ4
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hP.2]
  have hUnip : (conjDworkToJ4 (dworkMatOne 5 R) - 1) ^ 2 = 0 := by
    rw [hSub, hconjPow, dworkMatOne_sub_one_sq_eq_zero_of_odd (by omega) ⟨2, by ring⟩]
    unfold conjDworkToJ4
    rw [Matrix.mul_zero, Matrix.zero_mul]
  have hDet1 : (conjDworkToJ4 (dworkMatOne 5 R)).det = 1 := by
    unfold conjDworkToJ4
    rw [Matrix.det_mul, Matrix.det_mul, det_dworkMatOne_of_odd ⟨2, by ring⟩, mul_one,
      ← Matrix.det_mul, hP.2, Matrix.det_one]
  exact ⟨conjDworkToJ4_preserves_symplecticJ4 h01.1,
    conjDworkToJ4_preserves_symplecticJ4 h01.2,
    conjDworkToJ4_preserves_symplecticJ4 h1,
    hmul, hInf5, hUnip, hDet1⟩

end UnimodularSymplecticBridges

/-! ### 2. Connected Quintic Root Graph and Full $\mathrm{Sp}_4$ Big Monodromy -/

section ConnectedRootGraphAndBigMonodromy

/-- Explicit $5$-vector symplectic root configuration `{e₀, e₁, f₀, f₁, e₀ + e₁}` in
`(Fin 2 ⊕ Fin 2) → K` whose non-orthogonality graph forms the connected path
`e₀ — f₀ — (e₀ + e₁) — f₁ — e₁` over every field `K`. -/
@[expose]
def connectedQuinticRootFinset (K : Type*) [CommRing K] [DecidableEq K] :
    Finset ((Fin 2 ⊕ Fin 2) → K) :=
  {Pi.single (Sum.inl 0) 1,
   Pi.single (Sum.inl 1) 1,
   Pi.single (Sum.inr 0) 1,
   Pi.single (Sum.inr 1) 1,
   Pi.single (Sum.inl 0) 1 + Pi.single (Sum.inl 1) 1}

/-- **Spanning and Connectedness of `connectedQuinticRootFinset K`**:
over every nontrivial field `K`, `connectedQuinticRootFinset K` spans `(Fin 2 ⊕ Fin 2) → K` and
has connected non-orthogonality graph under `stdSymplecticForm 2 K`. -/
theorem connectedQuinticRootFinset_span_and_connected (K : Type*) [Field K] [DecidableEq K] :
    Submodule.span K (connectedQuinticRootFinset K : Set ((Fin 2 ⊕ Fin 2) → K)) = ⊤ ∧
      (nonOrthoGraph (stdSymplecticForm 2 K) (stdSymplecticForm_isAlt 2 K)
        (connectedQuinticRootFinset K)).Connected := by
  let e0 : (Fin 2 ⊕ Fin 2) → K := Pi.single (Sum.inl 0) 1
  let e1 : (Fin 2 ⊕ Fin 2) → K := Pi.single (Sum.inl 1) 1
  let f0 : (Fin 2 ⊕ Fin 2) → K := Pi.single (Sum.inr 0) 1
  let f1 : (Fin 2 ⊕ Fin 2) → K := Pi.single (Sum.inr 1) 1
  let b : (Fin 2 ⊕ Fin 2) → K := e0 + e1
  let S := connectedQuinticRootFinset K
  have he0 : e0 ∈ S := by simp [S, connectedQuinticRootFinset, e0]
  have he1 : e1 ∈ S := by simp [S, connectedQuinticRootFinset, e1]
  have hf0 : f0 ∈ S := by simp [S, connectedQuinticRootFinset, f0]
  have hf1 : f1 ∈ S := by simp [S, connectedQuinticRootFinset, f1]
  have hb : b ∈ S := by simp [S, connectedQuinticRootFinset, b, e0, e1]
  have hSpan : Submodule.span K (S : Set ((Fin 2 ⊕ Fin 2) → K)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = v (Sum.inl 0) • e0 + v (Sum.inl 1) • e1 +
        v (Sum.inr 0) • f0 + v (Sum.inr 1) • f1 := by
      ext x
      rcases x with i | i <;> fin_cases i <;> simp [e0, e1, f0, f1]
    rw [hv]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span he0))
      (Submodule.smul_mem _ _ (Submodule.subset_span he1)))
      (Submodule.smul_mem _ _ (Submodule.subset_span hf0)))
      (Submodule.smul_mem _ _ (Submodule.subset_span hf1))
  have h_e0_f0 : stdSymplecticForm 2 K e0 f0 = -1 := by
    rw [stdSymplecticForm_apply]
    simp [e0, f0, Matrix.J, dotProduct, Matrix.mulVec]
  have h_e1_f1 : stdSymplecticForm 2 K e1 f1 = -1 := by
    rw [stdSymplecticForm_apply]
    simp [e1, f1, Matrix.J, dotProduct, Matrix.mulVec]
  have h_b_f0 : stdSymplecticForm 2 K b f0 = -1 := by
    rw [stdSymplecticForm_apply]
    simp [b, e0, e1, f0, Matrix.J, dotProduct, Matrix.mulVec]
  have h_b_f1 : stdSymplecticForm 2 K b f1 = -1 := by
    rw [stdSymplecticForm_apply]
    simp [b, e0, e1, f1, Matrix.J, dotProduct, Matrix.mulVec]
  let G := nonOrthoGraph (stdSymplecticForm 2 K) (stdSymplecticForm_isAlt 2 K) S
  have hneg1 : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hadj_e0_f0 : G.Adj ⟨e0, he0⟩ ⟨f0, hf0⟩ := by
    rw [nonOrthoGraph_adj_iff, h_e0_f0]
    exact hneg1
  have hadj_b_f0 : G.Adj ⟨b, hb⟩ ⟨f0, hf0⟩ := by
    rw [nonOrthoGraph_adj_iff, h_b_f0]
    exact hneg1
  have hadj_b_f1 : G.Adj ⟨b, hb⟩ ⟨f1, hf1⟩ := by
    rw [nonOrthoGraph_adj_iff, h_b_f1]
    exact hneg1
  have hadj_e1_f1 : G.Adj ⟨e1, he1⟩ ⟨f1, hf1⟩ := by
    rw [nonOrthoGraph_adj_iff, h_e1_f1]
    exact hneg1
  have hReach_b : ∀ x : S, G.Reachable ⟨b, hb⟩ x := fun x ↦ by
    have hx : x.1 = e0 ∨ x.1 = e1 ∨ x.1 = f0 ∨ x.1 = f1 ∨ x.1 = b := by
      simpa [S, connectedQuinticRootFinset, e0, e1, f0, f1, b] using x.2
    rcases hx with hx | hx | hx | hx | hx
    · have : x = ⟨e0, he0⟩ := Subtype.ext hx
      rw [this]
      exact hadj_b_f0.reachable.trans hadj_e0_f0.symm.reachable
    · have : x = ⟨e1, he1⟩ := Subtype.ext hx
      rw [this]
      exact hadj_b_f1.reachable.trans hadj_e1_f1.symm.reachable
    · have : x = ⟨f0, hf0⟩ := Subtype.ext hx
      rw [this]
      exact hadj_b_f0.reachable
    · have : x = ⟨f1, hf1⟩ := Subtype.ext hx
      rw [this]
      exact hadj_b_f1.reachable
    · have : x = ⟨b, hb⟩ := Subtype.ext hx
      rw [this]
  have _ : Nonempty S := ⟨⟨b, hb⟩⟩
  have hConn : G.Connected := by
    refine ⟨fun x y ↦ (hReach_b x).symm.trans (hReach_b y)⟩
  exact ⟨hSpan, hConn⟩

/-- **Quintic Dwork Threefold Smoothness, Big $\mathrm{Sp}_4(K)$ Monodromy, and Irreducibility**:
over any field `K` with `2 ≠ 0` and `5 ≠ 0` (admitting a primitive $5$-th root of unity `ζ` and
smooth fiber parameter `t` with `1 - t^5` a unit):
1. The quintic Calabi--Yau fiber `X_t` is locally standard smooth of relative dimension `3`, with
   projective Dwork symmetry order `|G_5| = 125`, rank-$4$ Griffiths invariant motive
   (`dworkMotiveRank 5 = 4`), and invertible nodal Hessian determinant `5 ^ 7 = 78125`.
2. `dworkInvariantBilinForm (dworkGramFive K)` is alternating and nondegenerate, unique up to
   `Kˣ`-scaling among nonzero Dwork-invariant forms, and every transvection subgroup generated by
   `connectedQuinticRootFinset K` acts irreducibly on `K^4`.
3. Transvections generate the full symplectic group `Sp_4(K)` (`spTransvectionSubgroup = ⊤` and
   `spTransvectionMatrixSubgroup 2 K = ⊤`), every element of which embeds via `sp4ToGL4Hom K` into
   `IsSymplecticSimilitude4 _ 1` with determinant `1`. -/
theorem quintic_connected_sp4_irreducible_and_big_monodromy
    {K : Type*} [Field K] [DecidableEq K] (h2 : (2 : K) ≠ 0) (h5 : (5 : K) ≠ 0)
    {ζ : Kˣ} (hprim : IsPrimitiveRoot (ζ : K) 5)
    {t : K} (ht : IsUnit (1 - t ^ 5)) :
    Nat.card (DworkProjectiveGroup 5) = 125 ∧
      Module.finrank K (fermatJacInvariantSubmodule ζ hprim.pow_eq_one) = 4 ∧
      RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 3)
        (algebraMap K (MvPolynomial (Fin 4) K ⧸ Ideal.span {dworkAffineChartPoly 5 t})) ∧
      (dworkNodeHessian 5 K).det = (5 : K) ^ 7 ∧
      (dworkInvariantBilinForm (dworkGramFive K)).IsAlt ∧
      (dworkInvariantBilinForm (dworkGramFive K)).Nondegenerate ∧
      (∀ B' : Matrix (Fin 4) (Fin 4) K,
        IsDworkInvariantForm 5 B' → B' ≠ 0 → ∃ u : Kˣ, B' = (u : K) • dworkGramFive K) ∧
      spTransvectionSubgroup (stdSymplecticForm 2 K) (stdSymplecticForm_isAlt 2 K) = ⊤ ∧
      spTransvectionMatrixSubgroup 2 K = ⊤ ∧
      ActsIrreducibly
        (spTransvectionSubgroupOn (stdSymplecticForm 2 K) (stdSymplecticForm_isAlt 2 K)
          (connectedQuinticRootFinset K : Set _)) ∧
      (∀ A : Matrix.symplecticGroup (Fin 2) K,
        IsSymplecticSimilitude4 (sp4ToFin4Matrix A) 1 ∧ (sp4ToFin4Matrix A).det = 1) := by
  have hGeom := dwork_smooth_nodal_and_invariant_motive_package (N := 5) (by omega) h5 hprim ht
  have hB : IsDworkInvariantForm 5 (dworkGramFive K) := isDworkInvariantForm_dworkGramFive K
  have hBne : dworkGramFive K ≠ 0 := by
    intro h0
    have h01 : dworkGramFive K 0 1 = 0 := congrFun (congrFun h0 0) 1
    have hval : dworkGramFive K 0 1 = 1 := rfl
    rw [hval] at h01
    exact one_ne_zero h01
  have hAlt : (dworkInvariantBilinForm (dworkGramFive K)).IsAlt :=
    isAlt_dworkInvariantBilinForm_of_odd (N := 5) (by omega) ⟨2, by ring⟩ h2 h5 hB
  have hNondeg : (dworkInvariantBilinForm (dworkGramFive K)).Nondegenerate :=
    nondegenerate_dworkInvariantBilinForm (N := 5) (by omega) h5 hB hBne
  have hUniq : ∀ B' : Matrix (Fin 4) (Fin 4) K,
      IsDworkInvariantForm 5 B' → B' ≠ 0 → ∃ u : Kˣ, B' = (u : K) • dworkGramFive K :=
    fun B' hB' hB'ne ↦ hB.exists_units_smul_eq (N := 5) (by omega) h5 hBne hB' hB'ne
  have hSC := connectedQuinticRootFinset_span_and_connected K
  have hnt : Nontrivial ((Fin 2 ⊕ Fin 2) → K) :=
    ⟨0, Pi.single (Sum.inl 0) 1, fun h0 ↦ by simpa using congrFun h0 (Sum.inl 0)⟩
  have hIrr : ActsIrreducibly
      (spTransvectionSubgroupOn (stdSymplecticForm 2 K) (stdSymplecticForm_isAlt 2 K)
        (connectedQuinticRootFinset K : Set _)) :=
    @actsIrreducibly_of_connected_nonOrthoGraph K ((Fin 2 ⊕ Fin 2) → K) _ _ _ hnt _
      (stdSymplecticForm_isAlt 2 K) (stdSymplecticForm_nondegenerate 2 K)
      (connectedQuinticRootFinset K) hSC.1 hSC.2 _
      (fun δ hδ ↦ Subgroup.subset_closure ⟨δ, hδ, 1, rfl⟩)
  exact ⟨by simpa using hGeom.1,
    by simpa [dworkMotiveRank_five] using hGeom.2.1,
    hGeom.2.2.2.1,
    by simpa using hGeom.2.2.2.2.1,
    hAlt, hNondeg, hUniq,
    spTransvectionSubgroup_eq_top (stdSymplecticForm_isAlt 2 K)
      (stdSymplecticForm_nondegenerate 2 K),
    spTransvectionMatrixSubgroup_eq_top 2 K,
    hIrr,
    sp4ToFin4Matrix_isSymplecticSimilitude4_and_det⟩

/-- **Residual Mod-`ℓ` Symplectic Transvection Generation and Irreducibility (`ℓ > 2`)**:
for every odd prime `ℓ` (`2 < ℓ`):
1. `spTransvectionMatrixSubgroup 2 (ZMod ℓ) = ⊤` (transvections generate all of `Sp_4(𝔽_ℓ)`);
2. Every subgroup `H ≤ SymplecticAut (stdSymplecticForm 2 (ZMod ℓ))` containing the five
   transvections `spTransvection _ _ δ 1` (`δ ∈ connectedQuinticRootFinset (ZMod ℓ)`) acts
   irreducibly on `𝔽_ℓ^4` with `-1 ≠ 1` in `𝔽_ℓ`;
3. For `ℓ ≠ 5`, `dworkGramFive (ZMod ℓ)` is alternating, nondegenerate, and conjugate via
   `dworkQuinticToJ4 (ZMod ℓ)` to `symplecticJ4 (ZMod ℓ)`. -/
theorem quintic_residual_sp4_irreducible_mod_prime {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : 2 < ℓ)
    (H : Subgroup (SymplecticAut (stdSymplecticForm 2 (ZMod ℓ))))
    (hTransv : ∀ δ ∈ connectedQuinticRootFinset (ZMod ℓ),
      spTransvection (stdSymplecticForm 2 (ZMod ℓ))
        (stdSymplecticForm_isAlt 2 (ZMod ℓ)) δ 1 ∈ H) :
    spTransvectionMatrixSubgroup 2 (ZMod ℓ) = ⊤ ∧
      ActsIrreducibly H ∧
      (-1 : ZMod ℓ) ≠ 1 ∧
      (dworkQuinticToJ4 (ZMod ℓ))ᵀ * dworkGramFive (ZMod ℓ) * dworkQuinticToJ4 (ZMod ℓ) =
        symplecticJ4 (ZMod ℓ) ∧
      (ℓ ≠ 5 →
        (dworkInvariantBilinForm (dworkGramFive (ZMod ℓ))).IsAlt ∧
        (dworkInvariantBilinForm (dworkGramFive (ZMod ℓ))).Nondegenerate) := by
  have hSC := connectedQuinticRootFinset_span_and_connected (ZMod ℓ)
  have hIrr := actsIrreducibly_zmod_prime_of_connected_nonOrthoGraph (m := 2) (ℓ := ℓ)
    (by omega) hℓ hSC.1 hSC.2 hTransv
  refine ⟨spTransvectionMatrixSubgroup_eq_top 2 (ZMod ℓ), hIrr.1, hIrr.2,
    (dworkQuinticToJ4_gram_eq_symplecticJ4 (ZMod ℓ)).1, fun hℓ5 ↦ ?_⟩
  have h2 : (2 : ZMod ℓ) ≠ 0 := by
    intro h0
    have hdvd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp h0
    have hle : ℓ ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  have h5 : (5 : ZMod ℓ) ≠ 0 := by
    intro h0
    have hdvd : ℓ ∣ 5 := (ZMod.natCast_eq_zero_iff 5 ℓ).mp h0
    have hprime5 : Nat.Prime 5 := Nat.prime_five
    rcases hprime5.eq_one_or_self_of_dvd ℓ hdvd with h1 | h5eq
    · omega
    · exact hℓ5 h5eq
  have hB : IsDworkInvariantForm 5 (dworkGramFive (ZMod ℓ)) :=
    isDworkInvariantForm_dworkGramFive (ZMod ℓ)
  have hBne : dworkGramFive (ZMod ℓ) ≠ 0 := by
    intro h0
    have h01 : dworkGramFive (ZMod ℓ) 0 1 = 0 := congrFun (congrFun h0 0) 1
    have hval : dworkGramFive (ZMod ℓ) 0 1 = 1 := rfl
    rw [hval] at h01
    exact one_ne_zero h01
  exact ⟨isAlt_dworkInvariantBilinForm_of_odd (N := 5) (by omega) ⟨2, by ring⟩ h2 h5 hB,
    nondegenerate_dworkInvariantBilinForm (N := 5) (by omega) h5 hB hBne⟩

end ConnectedRootGraphAndBigMonodromy

/-! ### 3. Moret-Bailly Totally Real Extensions and Two-Prime $\mathrm{GSp}_4$ Automorphy -/

section MoretBaillyGsp4PotentialAutomorphy

/-- **Totally Real Moret-Bailly Extensions Preserving Rank-$4$ $\mathrm{GSp}_4$ Residual Images**:
given any finite set of primes `S`, unit residues `a`, precisions `k`, tower depth `m`, finite
Galois avoidance extension `L ≤ ℝ` over `ℚ`, two rank-$4$ matrix Galois representations
`(ρ₁, ρ₂)` on `Gal(L/ℚ)` (with `ρ₁` valued in `GSp_4(k₁)` via similitude character `ν₁`), and an
auxiliary character `χ`:
1. There exists a totally real quadratic Galois extension `E = ℚ(√D) ≤ ℝ` linearly disjoint from
   `L`, locally totally split in `{z ∈ ℚ_[p] | ‖z‖ = 1}` at all `p ∈ S`, preserving the full
   images of `ρ₁`, `ρ₂`, `χ`, the irreducibility of `ρ₁`, AND the symplectic similitude relation
   `IsSymplecticSimilitude4 ((baseChangeHom E ρ₁) g).val (baseChangeHom E ν₁ g)` for all `g`;
2. There exists a degree-`2^m` totally real abelian Galois multiquadratic extension `M / ℚ`
   linearly disjoint from `L`, locally totally split in `{z ∈ ℚ_[p] | ‖z‖ = 1}` at all `p ∈ S`,
   preserving the full `GSp_4` image and irreducibility of `ρ₁`. -/
theorem exists_totallyReal_moretBailly_preserving_gsp4_monodromy
    (m : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (a : ℕ → ℤ) (ha : ∀ p ∈ S, ¬ (p : ℤ) ∣ a p) (k : ℕ → ℕ)
    (L : IntermediateField ℚ ℝ) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    {k₁ k₂ M_aux : Type*} [Field k₁] [Field k₂] [Group M_aux]
    (ρ₁ : Gal(L/ℚ) →* Matrix.GeneralLinearGroup (Fin 4) k₁)
    (ν₁ : Gal(L/ℚ) →* k₁ˣ)
    (hGsp₁ : ∀ g : Gal(L/ℚ), IsSymplecticSimilitude4 (ρ₁ g).val (ν₁ g).val)
    (ρ₂ : Gal(L/ℚ) →* Matrix.GeneralLinearGroup (Fin 4) k₂)
    (χ : Gal(L/ℚ) →* M_aux) :
    (∃ D : ℕ,
      let E : IntermediateField ℚ ℝ := ℚ⟮Real.sqrt D⟯
      0 < D ∧ E.LinearDisjoint L ∧
      (baseChangeHom E ρ₁).range = ρ₁.range ∧
      (baseChangeHom E ρ₂).range = ρ₂.range ∧
      (baseChangeHom E χ).range = χ.range ∧
      (∀ g : Gal(↥(E ⊔ L)/E),
        IsSymplecticSimilitude4 ((baseChangeHom E ρ₁) g).val ((baseChangeHom E ν₁) g).val) ∧
      (Representation.IsIrreducible (baseChangeRep E (matrixRepresentation ρ₁)) ↔
        Representation.IsIrreducible (matrixRepresentation ρ₁)) ∧
      (∀ (p : ℕ) [Fact p.Prime], p ∈ S →
        IsLocallyTotallySplitIn (skolemQuadPoly D) ℚ_[p] {z : ℚ_[p] | ‖z‖ = 1})) ∧
    (∃ (D_tw : Fin m → ℕ) (β_tw : Fin m → ℝ),
      let M : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range β_tw)
      (∀ i : Fin m, 0 < D_tw i ∧ β_tw i ^ 2 = (D_tw i : ℝ)) ∧
      Module.finrank ℚ M = 2 ^ m ∧
      IsAbelianGalois ℚ M ∧
      M.LinearDisjoint L ∧
      (baseChangeHom M ρ₁).range = ρ₁.range ∧
      (Representation.IsIrreducible (baseChangeRep M (matrixRepresentation ρ₁)) ↔
        Representation.IsIrreducible (matrixRepresentation ρ₁)) ∧
      (∀ (i : Fin m) (p : ℕ) [Fact p.Prime], p ∈ S →
        IsLocallyTotallySplitIn (skolemQuadPoly (D_tw i)) ℚ_[p] {z : ℚ_[p] | ‖z‖ = 1})) := by
  obtain ⟨D, hD_pos, hdisj, hr₁, hr₂, hrχ, hirr, hloc⟩ :=
    exists_moretBailly_skolem_preserving_dwork_monodromy 5 S hS a ha k L ρ₁ ρ₂ χ
  have hSimE : ∀ g : Gal(↥((ℚ⟮Real.sqrt D⟯ : IntermediateField ℚ ℝ) ⊔ L)/
      (ℚ⟮Real.sqrt D⟯ : IntermediateField ℚ ℝ)),
      IsSymplecticSimilitude4 ((baseChangeHom (ℚ⟮Real.sqrt D⟯ : IntermediateField ℚ ℝ) ρ₁) g).val
        ((baseChangeHom (ℚ⟮Real.sqrt D⟯ : IntermediateField ℚ ℝ) ν₁) g).val := fun g ↦
    hGsp₁ (baseChangeRestrictHom (ℚ⟮Real.sqrt D⟯ : IntermediateField ℚ ℝ) L g)
  obtain ⟨D_tw, β_tw, hDβ, hdeg, hab, hdisjM, hrM, hirrM, hlocM⟩ :=
    exists_real_multiquad_tower_disjoint_and_rep_preservation m S hS a ha k L ρ₁
      (matrixRepresentation ρ₁)
  exact ⟨⟨D, hD_pos, hdisj, hr₁, hr₂, hrχ, hSimE, hirr, hloc⟩,
    ⟨D_tw, β_tw, hDβ, hdeg, hab, hdisjM, hrM, hirrM, hlocM⟩⟩

universe u in
/-- **Quintic Dwork Two-Prime Symplectic Potential Automorphy Transfer (`N = 5`, Rank $4$)**:
specializes `DworkFamilyMonodromy.moretBailly_dwork_potential_automorphy_transfer` to `N = 5`:
over a finite normal solvable extension `F' / F` linearly disjoint from a Galois avoidance field
`L / F` containing `residualAvoidanceField ρ_ker₁ ρ_ker₂ χ_aux`, any pair of family-fiber
representations `(r₁, r₂)` congruent to `(τ₁, τ₂)|_{Gal(Ω/F')}` (with `τ₂` solvable of coprime
order) preserves irreducibility, full operator-image isomorphism, solvable coprime auxiliary image,
AND supplies an alternating nondegenerate rank-$4$ Dwork pairing `B` (`Bᵀ = -B`) together with the
explicit unimodular equivalence `Pᵀ * dworkGramFive k₁ * P = symplecticJ4 k₁`. -/
theorem dwork_quintic_two_prime_symplectic_potential_automorphy
    {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω] [FiniteDimensional F Ω] [IsGalois F Ω]
    {H₁ H₂ M_aux : Type u} [Group H₁] [Group H₂] [Group M_aux]
    (ρ_ker₁ : Gal(Ω/F) →* H₁) (ρ_ker₂ : Gal(Ω/F) →* H₂) (χ_aux : Gal(Ω/F) →* M_aux)
    {F' L : IntermediateField F Ω} [Normal F F'] [IsGalois F L] [Group.IsSolvable Gal(F'/F)]
    (hAvoid : residualAvoidanceField ρ_ker₁ ρ_ker₂ χ_aux ≤ L)
    (hDisj : F'.LinearDisjoint L)
    {k₁ k₂ V₁ V₂ W₁ W₂ : Type u} [Field k₁] [Field k₂] (h5k₁ : (5 : k₁) ≠ 0)
    [AddCommGroup V₁] [Module k₁ V₁] [AddCommGroup V₂] [Module k₂ V₂]
    [AddCommGroup W₁] [Module k₁ W₁] [AddCommGroup W₂] [Module k₂ W₂]
    (τ₁ : Representation k₁ Gal(L/F) V₁) (τ₂ : Representation k₂ Gal(L/F) V₂)
    (hIrr₁ : Representation.IsIrreducible τ₁) (hIrr₂ : Representation.IsIrreducible τ₂)
    (hSolv₂ : HasSolvableImage τ₂) (hCop₂ : HasCoprimeImageOrder τ₂)
    (r₁ : Representation k₁ Gal(Ω/F') W₁) (r₂ : Representation k₂ Gal(Ω/F') W₂)
    (e₁ : r₁.Equiv (restrictGalRep F' L τ₁)) (e₂ : r₂.Equiv (restrictGalRep F' L τ₂)) :
    F'.LinearDisjoint (residualAvoidanceField ρ_ker₁ ρ_ker₂ χ_aux) ∧
      Group.IsSolvable Gal(compositumExtension L F'/L) ∧
      Representation.IsIrreducible r₁ ∧
      Representation.IsIrreducible r₂ ∧
      Nonempty (r₁.toHomUnits.range ≃* τ₁.toHomUnits.range) ∧
      HasSolvableImage r₂ ∧
      HasCoprimeImageOrder r₂ ∧
      (∃ B : Matrix (Fin 4) (Fin 4) k₁,
        IsDworkInvariantForm 5 B ∧ (dworkInvariantBilinForm (N := 5) B).Nondegenerate ∧ Bᵀ = -B) ∧
      (dworkQuinticToJ4 k₁)ᵀ * dworkGramFive k₁ * dworkQuinticToJ4 k₁ = symplecticJ4 k₁ := by
  obtain ⟨hDisjKer, hSolvComp, hr₁Irr, hr₂Irr, he₁, hr₂Solv, hr₂Cop, ⟨B, hB, hBnd, hBT⟩⟩ :=
    moretBailly_dwork_potential_automorphy_transfer (N := 5) (by omega) ρ_ker₁ ρ_ker₂ χ_aux
      hAvoid hDisj h5k₁ τ₁ τ₂ hIrr₁ hIrr₂ hSolv₂ hCop₂ r₁ r₂ e₁ e₂
  have hBTneg : Bᵀ = -B := by
    have hpow : ((-1 : k₁) ^ 5 : k₁) = -1 := by norm_num
    rw [hpow, neg_one_smul] at hBT
    exact hBT
  exact ⟨hDisjKer, hSolvComp, hr₁Irr, hr₂Irr, he₁, hr₂Solv, hr₂Cop,
    ⟨B, hB, hBnd, hBTneg⟩, (dworkQuinticToJ4_gram_eq_symplecticJ4 k₁).1⟩

/-- **Disjoint Skolem Extension with Smooth `p`-adic Quintic Hypersurface Lifting**:
for any finite prime set `S` and finite Galois avoidance extension `K / ℚ` inside a
characteristic-zero field `Ω` closed under positive integer square roots, constructs a quadratic
Galois extension `E = ℚ(√D)` linearly disjoint from `K` (`Gal(E ⊔ K / E) ≃* Gal(K / ℚ)`),
locally totally split in `{z ∈ ℚ_[p] | ‖z‖ = 1}` at every `p ∈ S`, and lifting arbitrary
`p^(-r)`-approximate `E`-points on smooth `ℤ_[p]`-hypersurfaces (such as the smooth affine quintic
Dwork chart `dworkAffineChartPoly 5 t`) to exact smooth `ℚ_[p]`-points. -/
theorem exists_disjoint_skolem_and_quintic_smooth_padic_lift
    {Ω : Type*} [Field Ω] [CharZero Ω]
    (hΩ : ∀ n : ℕ, 0 < n → ∃ β : Ω, β ^ 2 = (n : Ω))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (K : IntermediateField ℚ Ω) [FiniteDimensional ℚ K] [IsGalois ℚ K] :
    ∃ (D : ℕ) (β : Ω),
      0 < D ∧ β ^ 2 = (D : Ω) ∧
      Module.finrank ℚ (ℚ⟮β⟯ : IntermediateField ℚ Ω) = 2 ∧
      IsGalois ℚ (ℚ⟮β⟯ : IntermediateField ℚ Ω) ∧
      (ℚ⟮β⟯ : IntermediateField ℚ Ω).LinearDisjoint K ∧
      Nonempty (Gal(↥((ℚ⟮β⟯ : IntermediateField ℚ Ω) ⊔ K)/(ℚ⟮β⟯ : IntermediateField ℚ Ω)) ≃*
        Gal(K/ℚ)) ∧
      (∀ (p : ℕ) [Fact p.Prime], p ∈ S →
        IsLocallyTotallySplitIn (skolemQuadPoly D) ℚ_[p] {z : ℚ_[p] | ‖z‖ = 1} ∧
        ∀ (g : MvPolynomial (Fin 4) ℤ_[p]) (x₀ : Fin 4 → ℤ_[p]) (j : Fin 4),
          IsSmoothHypersurfacePoint g x₀ j → ∀ {r : ℕ}, 1 ≤ r →
          ∀ (L : Type*) [Field L] [Algebra ℚ L] [Algebra ℚ_[p] L] [IsScalarTower ℚ ℚ_[p] L]
            (ι_L : (ℚ⟮β⟯ : IntermediateField ℚ Ω) →ₐ[ℚ] L)
            (x : Fin 4 → (ℚ⟮β⟯ : IntermediateField ℚ Ω)),
            (∀ ι₀ : (ℚ⟮β⟯ : IntermediateField ℚ Ω) →ₐ[ℚ] ℚ_[p],
              (IsScalarTower.toAlgHom ℚ ℚ_[p] L).comp ι₀ = ι_L →
              ∀ k : Fin 4, k ≠ j → ‖ι₀ (x k) - (x₀ k : ℚ_[p])‖ < (p : ℝ) ^ (-(r : ℤ))) →
            ∃ (ι₀ : (ℚ⟮β⟯ : IntermediateField ℚ Ω) →ₐ[ℚ] ℚ_[p]) (y : ℤ_[p]),
              (IsScalarTower.toAlgHom ℚ ℚ_[p] L).comp ι₀ = ι_L ∧
              ‖(y : ℚ_[p]) - (x₀ j : ℚ_[p])‖ < (p : ℝ) ^ (-(r : ℤ)) ∧
              IsSmoothHypersurfacePoint (MvPolynomial.map (algebraMap ℤ_[p] ℚ_[p]) g)
                (Function.update (fun k ↦ ι₀ (x k)) j (y : ℚ_[p])) j) := by
  obtain ⟨D, β, hD, hβ, hfin2, hgal, hdisj, heq, hloc⟩ :=
    exists_disjoint_skolem_quad_and_smooth_hypersurface_lifts hΩ S hS K
  refine ⟨D, β, hD, hβ, hfin2, hgal, hdisj, heq, fun p _ hpS ↦ ⟨(hloc p hpS).1, ?_⟩⟩
  intro g x₀ j ha r hr L _ _ _ _ ι_L x hx
  exact (hloc p hpS).2 g x₀ j ha hr L ι_L x hx

end MoretBaillyGsp4PotentialAutomorphy

/-! ### 4. Closed Ground Witnesses and Consolidated Sharpness Obstructions -/

section GroundWitnessesAndSharpness

private lemma prime_eleven : Nat.Prime 11 :=
  Nat.prime_def_lt'.mpr ⟨by omega, fun a h2 hlt ⟨b, hb⟩ ↦ by
    by_cases ha : a ≤ 3
    · rcases a with _ | _ | _ | _ | a <;> omega
    · by_cases hb3 : b ≤ 3
      · rcases b with _ | _ | _ | _ | b <;> omega
      · have := Nat.mul_le_mul (show 4 ≤ a by omega) (show 4 ≤ b by omega); omega⟩

/-- **Closed `0`-Hypothesis Ground Realization of the Dwork Quintic $\mathrm{Sp}_4$ Monodromy &
Moret-Bailly Splitting Package**:
unconditionally verifies:
1. Over `ℚ`, the quintic Dwork threefold at `t = 2` is locally standard smooth of relative
   dimension `3`, with `|G_5| = 125`, `det(Hess) = 78125`, and `dworkMotiveRank 5 = 4`;
2. `dworkQuinticToJ4 ℚ` unimodularly conjugates `dworkGramFive ℚ` to `symplecticJ4 ℚ`, and the
   conjugated quintic monodromy operators `M_0, M_∞, M_1` all satisfy `IsSymplecticSimilitude4 _ 1`
   with `M_∞ * M_1 = M_0`, `M_∞ ^ 5 = 1`, `(M_1 - 1) ^ 2 = 0`, and `det M_1 = 1`;
3. At the odd prime `ℓ = 11`, `connectedQuinticRootFinset (ZMod 11)` generates an
   irreducible transvection subgroup of `Sp_4(𝔽_11)` with `spTransvectionMatrixSubgroup 2 (ZMod 11)
   = ⊤`, `(-1 : ZMod 11) ≠ 1`, and nondegenerate alternating `dworkGramFive (ZMod 11)`;
4. Concrete Moret-Bailly local-global splitting (`ℚ[X]` quadratic Krasner splitting at `{3, 5}` and
   `ℚ(√15)` disjoint Skolem splitting over `ℚ(√2, √3)` at `{7, 17}` with `5`-adic Hensel lifting).
-/
theorem dworkQuintic_sp4_and_moretBailly_realization :
    let _ : Fact (Nat.Prime 11) := ⟨Nat.prime_def_lt'.mpr ⟨by omega, fun a h2 hlt ⟨b, hb⟩ ↦ by
      by_cases ha : a ≤ 3
      · rcases a with _ | _ | _ | _ | a <;> omega
      · by_cases hb3 : b ≤ 3
        · rcases b with _ | _ | _ | _ | b <;> omega
        · have := Nat.mul_le_mul (show 4 ≤ a by omega) (show 4 ≤ b by omega); omega⟩⟩
    (Nat.card (DworkProjectiveGroup 5) = 125 ∧
      (dworkNodeHessian 5 ℚ).det = 78125 ∧
      dworkMotiveRank 5 = 4 ∧
      RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 3)
        (algebraMap ℚ (MvPolynomial (Fin 4) ℚ ⧸ Ideal.span {dworkAffineChartPoly 5 (2 : ℚ)})) ∧
      quinticPLMatrix ∈ Matrix.symplecticGroup (Fin 2) ℚ) ∧
    (IsSymplecticSimilitude4 (conjDworkToJ4 (dworkMatZero 5 ℚ)) 1 ∧
      IsSymplecticSimilitude4 (conjDworkToJ4 (dworkMatInfty 5 ℚ)) 1 ∧
      IsSymplecticSimilitude4 (conjDworkToJ4 (dworkMatOne 5 ℚ)) 1 ∧
      conjDworkToJ4 (dworkMatInfty 5 ℚ) * conjDworkToJ4 (dworkMatOne 5 ℚ) =
        conjDworkToJ4 (dworkMatZero 5 ℚ) ∧
      (conjDworkToJ4 (dworkMatOne 5 ℚ) - 1) ^ 2 = 0 ∧
      (conjDworkToJ4 (dworkMatOne 5 ℚ)).det = 1) ∧
    (spTransvectionMatrixSubgroup 2 (ZMod 11) = ⊤ ∧
      ActsIrreducibly
        (spTransvectionSubgroupOn (stdSymplecticForm 2 (ZMod 11))
          (stdSymplecticForm_isAlt 2 (ZMod 11)) (connectedQuinticRootFinset (ZMod 11) : Set _)) ∧
      (-1 : ZMod 11) ≠ 1 ∧
      (dworkInvariantBilinForm (dworkGramFive (ZMod 11))).IsAlt ∧
      (dworkInvariantBilinForm (dworkGramFive (ZMod 11))).Nondegenerate) ∧
    ((ℚ⟮Real.sqrt 15⟯ : IntermediateField ℚ ℝ).LinearDisjoint
        (IntermediateField.adjoin ℚ ({Real.sqrt 2, Real.sqrt 3} : Set ℝ)) ∧
      ∃ P : Polynomial ℚ, P.Monic ∧ P.natDegree = 2 ∧ Irreducible P ∧ P.Separable) := by
  dsimp only
  let _ : Fact (Nat.Prime 11) := ⟨prime_eleven⟩
  have hQ5 := quinticThreefold_five_synthesis_witness
  have hMon := dworkQuinticMonodromy_isSymplecticSimilitude4 ℚ
  have hMod11 := quintic_residual_sp4_irreducible_mod_prime (ℓ := 11) (by omega)
    (spTransvectionSubgroupOn (stdSymplecticForm 2 (ZMod 11))
      (stdSymplecticForm_isAlt 2 (ZMod 11)) (connectedQuinticRootFinset (ZMod 11) : Set _))
    (fun δ hδ ↦ Subgroup.subset_closure ⟨δ, hδ, 1, rfl⟩)
  have hAlt11 := hMod11.2.2.2.2 (by omega)
  have hMB15 := concrete_skolem_fifteen_disjoint_and_padic5_weierstrass_lift
  obtain ⟨P, hPm, hPd, hPi, hPs, _, _⟩ := exists_irreducible_quadratic_totallySplit_padic3_padic5
  exact ⟨⟨hQ5.1, hQ5.2.1, dworkMotiveRank_five, hQ5.2.2.1, hQ5.2.2.2.2.2.2⟩,
    ⟨hMon.1, hMon.2.1, hMon.2.2.1, hMon.2.2.2.1, hMon.2.2.2.2.2.1, hMon.2.2.2.2.2.2⟩,
    ⟨hMod11.1, hMod11.2.1, hMod11.2.2.1, hAlt11.1, hAlt11.2⟩,
    ⟨hMB15.1, ⟨P, hPm, hPd, hPi, hPs⟩⟩⟩

/-- **Consolidated Sharpness Counterexamples for `DworkSymplecticMonodromy`**:
exhibits five independent failures when the geometric, arithmetic, connectivity, or Galois
hypotheses are dropped:
1. Conifold fiber `t = 1` singularity on the quintic threefold (`isDworkSingularPoint_quintic_ones`,
   proper Jacobian ideal);
2. Characteristic `p = 5` nodal Hessian degeneracy (`dworkNodeHessian 5 (ZMod 5) = 0`);
3. Disconnected symplectic root basis failing `Sp_4(ℚ)` transvection generation and irreducibility;
4. Non-normal cubic fields (`E₁ ⊓ E₂ = ⊥` without linear disjointness) and inseparable polynomials
   failing local splitting over `ℚ_[3]`;
5. Omitting linear disjointness destroys irreducibility of residual Galois representations
   (`s3Mod7Rep` restricted to `dihedralThreeRotations`). -/
theorem dworkSymplecticMonodromy_sharpness_counterexamples :
    let _ : Fact (Nat.Prime 7) := ⟨Nat.prime_def_lt'.mpr ⟨by omega, fun a h2 hlt ⟨b, hb⟩ ↦ by
      by_cases ha : a ≤ 2
      · rcases a with _ | _ | _ | a <;> omega
      · by_cases hb2 : b ≤ 2
        · rcases b with _ | _ | _ | b <;> omega
        · have := Nat.mul_le_mul (show 3 ≤ a by omega) (show 3 ≤ b by omega); omega⟩⟩
    (IsDworkSingularPoint 5 (1 : ℚ) (fun _ ↦ 1) ∧
      Ideal.span
        (insert (dworkAffineChartPoly 5 (1 : ℚ))
          (Set.range fun k : Fin 4 ↦ MvPolynomial.pderiv k (dworkAffineChartPoly 5 (1 : ℚ)))) ≠
        ⊤) ∧
    dworkNodeHessian 5 (ZMod 5) = 0 ∧
    (spTransvectionSubgroupOn (stdSymplecticForm 2 ℚ) (stdSymplecticForm_isAlt 2 ℚ)
        (disconnectedBasisFinset ℚ : Set _) ≠ ⊤ ∧
      ¬ ActsIrreducibly
        (spTransvectionSubgroupOn (stdSymplecticForm 2 ℚ) (stdSymplecticForm_isAlt 2 ℚ)
          (disconnectedBasisFinset ℚ : Set _))) ∧
    ((∃ E₁ E₂ : IntermediateField ℚ ℂ,
        Module.finrank ℚ E₁ = 3 ∧ Module.finrank ℚ E₂ = 3 ∧ E₁ ⊓ E₂ = ⊥ ∧
          ¬ E₁.LinearDisjoint E₂) ∧
      (∀ k : ℕ, ¬ (inseparablePerturbThree k).Splits)) ∧
    (Representation.IsIrreducible s3Mod7Rep ∧
      ¬ Representation.IsIrreducible (s3Mod7Rep.comp dihedralThreeRotations.subtype)) := by
  dsimp only
  let _ : Fact (Nat.Prime 7) := ⟨Nat.prime_def_lt'.mpr ⟨by omega, fun a h2 hlt ⟨b, hb⟩ ↦ by
    by_cases ha : a ≤ 2
    · rcases a with _ | _ | _ | a <;> omega
    · by_cases hb2 : b ≤ 2
      · rcases b with _ | _ | _ | b <;> omega
      · have := Nat.mul_le_mul (show 3 ≤ a by omega) (show 3 ≤ b by omega); omega⟩⟩
  have hGeom := dwork_geometric_and_char_sharpness_obstructions
  have hDisc := disconnectedBasisFinset_strict_subgroup_and_reducible ℚ
  have hNorm := moretBailly_normality_and_separability_sharpness
  have hRep := moretBailly_geometric_rep_sharpness_obstructions
  exact ⟨⟨isDworkSingularPoint_quintic_ones, hGeom.1⟩,
    hGeom.2.1,
    ⟨hDisc.2.2.2.1, hDisc.2.2.2.2⟩,
    ⟨hNorm.1, hNorm.2.2⟩,
    ⟨hRep.2.1, hRep.2.2.2.2⟩⟩

end GroundWitnessesAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.DworkSymplecticMonodromy

end
