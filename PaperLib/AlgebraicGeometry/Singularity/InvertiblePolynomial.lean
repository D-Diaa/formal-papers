module

public import PaperLib.AlgebraicGeometry.SingularityTheory.SebastianiThom
public import Mathlib.Algebra.Module.CharacterModule

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.LinearAlgebra.Quotient.Pi
import TauCeti.Algebra.Module.CharacterModule
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Diagonal

/-!
# Invertible Polynomials, Quasi-Homogeneous Weights, and Krawitz Symmetries

Algebraic and combinatorial singularity theory of invertible polynomials
$W_A(X) = \sum_{i \in \iota} \prod_{j \in \iota} X_j^{A_{i, j}}$ attached to square non-negative
integer exponent matrices $A \in M_\iota(\mathbb{N})$. These potentials and their matrix transposes
$A \mapsto A^{\mathsf{T}}$ underpin Berglund--Hübsch--Krawitz Landau--Ginzburg mirror symmetry:
transposition preserves the rational singularity central charge and Calabi--Yau weight sums while
exchanging the maximal diagonal symmetry groups $G_A$ and $G_{A^{\mathsf{T}}}$ under a canonical
Pontryagin duality pairing.

## Main definitions

- `MvPolynomial.invertiblePoly`: the invertible polynomial $W_A \in R[X_\iota]$ of
  $A \in M_\iota(\mathbb{N})$ over any commutative semiring $R$.
- `MvPolynomial.milnorEquivTjurinaInvertiblePoly`: canonical $R$-algebra isomorphism
  $M(W_A) \simeq_R \mathcal{T}(W_A)$ whenever $\det(A_{\mathbb{Z}}) \in R^\times$.
- `Matrix.IsNonsingularExponent`, `Matrix.rationalWeight`, `Matrix.dualRationalWeight`,
  `Matrix.HasPositiveRationalWeights`: non-singularity ($\det(A_{\mathbb{Z}}) \neq 0$), rational
  variable weights $q_A = A_{\mathbb{Q}}^{-1} \mathbf{1}$, dual weights
  $q_A^\vee = q_{A^{\mathsf{T}}}$, and strict weight positivity.
- `Matrix.clearedWeightDegree`, `Matrix.clearedWeight`: cleared integer total degree $d_A > 0$ and
  integer variable weights $(w_A)_j$.
- `Matrix.IsStrictCalabiYauExponent`, `Matrix.IsIntegralCalabiYauExponent`,
  `Matrix.singularityCentralCharge`: strict ($\sum_j (q_A)_j = 1$) and integral
  ($\sum_j (q_A)_j \in \mathbb{Z}$) Calabi--Yau conditions and rational singularity central charge
  $\hat{c}(A) = \sum_j (1 - 2(q_A)_j)$.
- `Matrix.expSymmetryGroup`, `Matrix.expSymmetryMk`, `Matrix.gorensteinGradingElem`: maximal
  diagonal symmetry cokernel $G_A = \mathbb{Z}^\iota / A_{\mathbb{Z}}(\mathbb{Z}^\iota)$, canonical
  quotient projection, and Gorenstein grading element $j_A = [\mathbf{1}] \in G_A$.
- `Matrix.rationalPhase`, `Matrix.expPhaseChar`, `Matrix.krawitzPairing`, `Matrix.krawitzDualEquiv`:
  rational phase vectors $\phi_A(v) = A_{\mathbb{Q}}^{-1} v$, coordinate phase characters
  $\chi_{A, k} : G_A \to+ \mathbb{Q}/\mathbb{Z}$, the Krawitz bilinear phase pairing, and the
  Krawitz Pontryagin duality isomorphism
  $G_{A^{\mathsf{T}}} \simeq_+ \mathrm{Hom}_{\mathbb{Z}}(G_A, \mathbb{Q}/\mathbb{Z})$.
- `Matrix.gorensteinAge`, `Matrix.fixedCoordFinset`: Gorenstein age
  $\mathrm{age}_A(g) = \sum_k \{\phi_A(v)_k\}$ and fixed-coordinate finset
  $\mathrm{Fix}_A(g) = \{k \in \iota : \chi_{A, k}(g) = 0\}$.
- `Matrix.brieskorn23Matrix`, `Matrix.fermatCubicMatrix3`: concrete diagonal witnesses.

## Main results

- `MvPolynomial.invertiblePoly_diagonal`, `MvPolynomial.invertiblePoly_fromBlocks`: specialization
  to Brieskorn--Pham polynomials and Thom--Sebastiani block-diagonal joins.
- `MvPolynomial.sum_adjugate_smul_X_mul_pderiv_invertiblePoly`,
  `MvPolynomial.det_smul_invertiblePoly_mem_jacobianIdeal`,
  `MvPolynomial.tjurinaNumber_invertiblePoly_eq_milnorNumber`: universal adjugate logarithmic Euler
  identity, Jacobian ideal membership, and Milnor--Tjurina equality over any field where
  $(\det A_{\mathbb{Z}})_K \neq 0$.
- `Matrix.HasPositiveRationalWeights.gcd_clearedWeight_eq_one`,
  `Matrix.HasPositiveRationalWeights.isWeightedHomogeneous_invertiblePoly`: coprimality of cleared
  integer weights (for `[Nonempty ι]`) and weighted homogeneity of $W_A$ of degree $d_A$.
- `Matrix.singularityCentralCharge_transpose`, `Matrix.singularityCentralCharge_fromBlocks`:
  Berglund--Hübsch transpose invariance and block-diagonal additivity of $\hat{c}(A)$.
- `Matrix.IsNonsingularExponent.finite_expSymmetryGroup`,
  `Matrix.IsNonsingularExponent.card_expSymmetryGroup`, `Matrix.krawitzDualEquiv`: finiteness and
  exact order $|G_A| = |\det(A_{\mathbb{Z}})|$ via Smith normal form, and Krawitz Pontryagin
  duality.
- `Matrix.isInt_gorensteinAge_iff_sum_expPhaseChar_eq_zero`,
  `Matrix.gorensteinAge_add_gorensteinAge_neg`: special-linear integrality criterion and reciprocal
  age identity $\mathrm{age}_A(g) + \mathrm{age}_A(-g) = |\iota| - |\mathrm{Fix}_A(g)|$.

## Notation

Throughout, $A_{\mathbb{Z}}$ and $A_{\mathbb{Q}}$ denote `A.map (Nat.cast : ℕ → ℤ)` and
`A.map (Nat.cast : ℕ → ℚ)`, $q_A$ denotes `Matrix.rationalWeight A`, $G_A$ denotes
`Matrix.expSymmetryGroup A`, and $\mathbb{Q}/\mathbb{Z}$ is represented by `AddCircle (1 : ℚ)`.

## Implementation notes

- All results are proved under standard Lean axioms and are universe-polymorphic in the index type
  `ι` and coefficient ring `R`.
- `Matrix.expSymmetryGroup` is an `abbrev` for the quotient module so downstream users inherit the
  additive group and $\mathbb{Z}$-module instances directly, while other definitions are kept opaque
  behind `_def`, `_apply`, and `_iff` API lemmas.
- Finiteness and cardinality of $G_A$ use integer Smith normal form diagonalization, while
  surjectivity of Krawitz duality combines injectivity with finite character-group cardinality.

## References

- P. Berglund and T. Hübsch, *A generalized construction of mirror manifolds*, Nuclear Physics B
  **393** (1993), 377–391.
- M. Krawitz, *FJRW rings and Landau–Ginzburg mirror symmetry*, PhD thesis, University of Michigan,
  2010.
- A. Chiodo and Y. Ruan, *LG/CY correspondence: the state space isomorphism*, Advances in
  Mathematics **227** (2011), 2157–2188.
-/

public section

namespace MvPolynomial

section InvertiblePolySemiring

variable {ι R : Type*} [Fintype ι] [CommSemiring R]

variable (R) in
/-- The invertible polynomial $W_A(X) = \sum_{i \in \iota} \prod_{j \in \iota} X_j^{A_{i, j}} \in
R[X_\iota]$ of $A \in M_\iota(\mathbb{N})$. -/
noncomputable def invertiblePoly (A : Matrix ι ι ℕ) : MvPolynomial ι R :=
  ∑ i : ι, ∏ j : ι, (X j : MvPolynomial ι R) ^ A i j

/-- Definitional formula for `MvPolynomial.invertiblePoly`. -/
theorem invertiblePoly_def (A : Matrix ι ι ℕ) :
    invertiblePoly R A = ∑ i : ι, ∏ j : ι, (X j : MvPolynomial ι R) ^ A i j := by rfl

/-- Evaluating `MvPolynomial.invertiblePoly R A` under `aeval x` yields
$\sum_i \prod_j x_j^{A_{i, j}}$. -/
@[simp, grind =] theorem aeval_invertiblePoly {K : Type*} [CommSemiring K] [Algebra R K]
    (A : Matrix ι ι ℕ) (x : ι → K) :
    aeval x (invertiblePoly R A) = ∑ i : ι, ∏ j : ι, x j ^ A i j := by simp [invertiblePoly]

/-- Evaluating `MvPolynomial.invertiblePoly R A` at $x : \iota \to R$ yields
$\sum_i \prod_j x_j^{A_{i, j}}$. -/
@[simp, grind =] theorem eval_invertiblePoly (A : Matrix ι ι ℕ) (x : ι → R) :
    eval x (invertiblePoly R A) = ∑ i : ι, ∏ j : ι, x j ^ A i j := by simp [invertiblePoly]

/-- Coefficient ring homomorphisms commute with `MvPolynomial.invertiblePoly`. -/
@[simp, grind =] theorem map_invertiblePoly {S : Type*} [CommSemiring S] (f : R →+* S)
    (A : Matrix ι ι ℕ) : map f (invertiblePoly R A) = invertiblePoly S A := by simp [invertiblePoly]

/-- Permuting rows of $A$ on the left leaves `MvPolynomial.invertiblePoly` invariant. -/
@[simp, grind =] theorem invertiblePoly_submatrix_left (σ : ι ≃ ι) (A : Matrix ι ι ℕ) :
    invertiblePoly R (A.submatrix σ id) = invertiblePoly R A := by
  simp only [invertiblePoly, Matrix.submatrix_apply, id_eq]
  exact Equiv.sum_comp σ fun i ↦ ∏ j : ι, (X j : MvPolynomial ι R) ^ A i j

/-- Simultaneous row and column reindexing of $A$ renames variables in `invertiblePoly`. -/
@[simp, grind =] theorem rename_invertiblePoly {ι' : Type*} [Fintype ι'] (e : ι ≃ ι')
    (A : Matrix ι ι ℕ) :
    rename e (invertiblePoly R A) = invertiblePoly R (A.submatrix e.symm e.symm) := by
  simp only [invertiblePoly, map_sum, map_prod, map_pow, rename_X, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp e.symm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Equiv.prod_comp e.symm]; simp

/-- Reindexing $A$ by `Matrix.reindex e e` renames variables in `MvPolynomial.invertiblePoly`. -/
theorem invertiblePoly_reindex {ι' : Type*} [Fintype ι'] (e : ι ≃ ι') (A : Matrix ι ι ℕ) :
    invertiblePoly R (Matrix.reindex e e A) = rename e (invertiblePoly R A) :=
  (rename_invertiblePoly e A).symm

private lemma prod_X_pow_eq_monomial_inv (a : ι → ℕ) :
    (∏ j : ι, (X j : MvPolynomial ι R) ^ a j) = monomial (Finsupp.equivFunOnFinite.symm a) 1 := by
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_of_support_subset _
    (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [Finsupp.equivFunOnFinite_symm_apply_apply]

/-- Logarithmic partial derivative identity
$X_k \partial_{X_k} W_A = \sum_i A_{i, k} \prod_j X_j^{A_{i, j}}$. -/
theorem X_mul_pderiv_invertiblePoly (A : Matrix ι ι ℕ) (k : ι) :
    X k * pderiv k (invertiblePoly R A) =
      ∑ i : ι, C (A i k : R) * ∏ j : ι, (X j : MvPolynomial ι R) ^ A i j := by
  simp only [invertiblePoly, prod_X_pow_eq_monomial_inv (fun j ↦ A _ j), map_sum, Finset.mul_sum,
    X_mul_pderiv_monomial, Finsupp.equivFunOnFinite_symm_apply_apply, C_mul_monomial, mul_one,
    smul_monomial, nsmul_eq_mul]

/-- Explicit partial derivative of `MvPolynomial.invertiblePoly` with respect to $X_k$. -/
theorem pderiv_invertiblePoly [DecidableEq ι] (A : Matrix ι ι ℕ) (k : ι) :
    pderiv k (invertiblePoly R A) =
      ∑ i : ι, C (A i k : R) * ((X k : MvPolynomial ι R) ^ (A i k - 1) *
        ∏ j ∈ Finset.univ.erase k, (X j : MvPolynomial ι R) ^ A i j) := by
  have hp0 : ∀ (s : Finset ι) (a : ι → ℕ), k ∉ s →
      pderiv k (∏ j ∈ s, (X j : MvPolynomial ι R) ^ a j) = 0 := fun s a hks ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons j s _ ih =>
      rw [Finset.prod_cons, Derivation.leibniz, ih fun h ↦ hks (Finset.mem_cons_of_mem h),
        Derivation.leibniz_pow, pderiv_X_of_ne (fun h : j = k ↦ hks (h ▸ Finset.mem_cons_self j s))]
      simp
  simp only [invertiblePoly, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Derivation.leibniz,
    Derivation.leibniz_pow, pderiv_X_self, hp0 _ _ (Finset.notMem_erase k Finset.univ)]
  simp [smul_eq_mul, nsmul_eq_mul, mul_assoc, mul_comm]

/-- Specialization of `invertiblePoly` to a diagonal matrix recovers `brieskornPham`. -/
@[simp, grind =] theorem invertiblePoly_diagonal [DecidableEq ι] (a : ι → ℕ) :
    invertiblePoly R (Matrix.diagonal a) = brieskornPham a := by
  rw [invertiblePoly_def, brieskornPham_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_eq_single i (fun j _ hji ↦ by simp [Matrix.diagonal_apply_ne _ hji.symm])
    (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]; simp

/-- Block-diagonal Thom--Sebastiani sum identity bridging `Matrix.fromBlocks` to
`MvPolynomial.sebastianiThomJoin`. -/
@[simp, grind =] theorem invertiblePoly_fromBlocks {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A₁ : Matrix ι₁ ι₁ ℕ) (A₂ : Matrix ι₂ ι₂ ℕ) :
    invertiblePoly R (Matrix.fromBlocks A₁ 0 0 A₂) =
      sebastianiThomJoin (invertiblePoly R A₁) (invertiblePoly R A₂) := by
  simp only [invertiblePoly, sebastianiThomJoin_def, Fintype.sum_sum_type, Fintype.prod_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, pow_zero, Finset.prod_const_one, mul_one,
    one_mul, map_sum, map_prod, map_pow, rename_X]

end InvertiblePolySemiring

section AdjugateEulerAndTjurinaMilnor

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- **Universal adjugate Euler identity**: the row sums of $\mathrm{adj}(A_{\mathbb{Z}})$ express
$\det(A_{\mathbb{Z}}) \cdot W_A$ as an $R$-linear combination of $X_k \partial_{X_k} W_A$. -/
theorem sum_adjugate_smul_X_mul_pderiv_invertiblePoly (A : Matrix ι ι ℕ) :
    ∑ k : ι, ((∑ m : ι, (A.map (Nat.cast : ℕ → ℤ)).adjugate k m : ℤ) : R) •
        (X k * pderiv k (invertiblePoly R A)) =
      ((A.map (Nat.cast : ℕ → ℤ)).det : R) • invertiblePoly R A := by
  let M : Matrix ι ι ℤ := A.map (Nat.cast : ℕ → ℤ)
  have hsmul : ∀ (c : R) (p : MvPolynomial ι R), c • p = C c * p := fun c p ↦ by
    rw [Algebra.smul_def, algebraMap_eq]
  simp_rw [hsmul, X_mul_pderiv_invertiblePoly, Finset.mul_sum]
  rw [Finset.sum_comm, invertiblePoly_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hZ : (∑ k : ι, (∑ m : ι, M.adjugate k m) * M i k) = M.det := by
    have h1 : (∑ k : ι, (∑ m : ι, M.adjugate k m) * M i k) = ∑ m : ι, (M * M.adjugate) i m := by
      simp_rw [Finset.sum_mul, Matrix.mul_apply]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [h1, Matrix.mul_adjugate, Finset.sum_eq_single i
      (fun m _ hmi ↦ by simp [Matrix.one_apply_ne hmi.symm])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]; simp
  have hsum : (∑ k : ι, ((∑ m : ι, M.adjugate k m : ℤ) : R) * (A i k : R)) = (M.det : R) := by
    simpa [M] using congrArg (Int.cast : ℤ → R) hZ
  rw [← hsum, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_mul, mul_assoc]

/-- Universal Jacobian ideal membership of $\det(A_{\mathbb{Z}}) \cdot W_A$. -/
theorem det_smul_invertiblePoly_mem_jacobianIdeal (A : Matrix ι ι ℕ) :
    (A.map (Nat.cast : ℕ → ℤ)).det • invertiblePoly R A ∈ jacobianIdeal (invertiblePoly R A) := by
  rw [← Int.cast_smul_eq_zsmul R, ← sum_adjugate_smul_X_mul_pderiv_invertiblePoly]
  refine Ideal.sum_mem _ fun k _ ↦ ?_; rw [Algebra.smul_def, ← mul_assoc]
  exact Ideal.mul_mem_left _ _ (RingTheory.derivation_mem_jacobianIdeal _ _ k)

/-- Whenever $\det(A_{\mathbb{Z}})$ maps to a unit in $R$, $W_A \in J(W_A)$. -/
theorem invertiblePoly_mem_jacobianIdeal_of_isUnit_det {A : Matrix ι ι ℕ}
    (hdet : IsUnit ((A.map (Nat.cast : ℕ → ℤ)).det : R)) :
    invertiblePoly R A ∈ jacobianIdeal (invertiblePoly R A) :=
  RingTheory.mem_jacobianIdeal_of_euler (s := Finset.univ)
    (c := fun k ↦ C ((∑ m : ι, (A.map (Nat.cast : ℕ → ℤ)).adjugate k m : ℤ) : R) * X k)
    (hdet.map C) (by simpa [Algebra.smul_def, algebraMap_eq, mul_assoc] using
      sum_adjugate_smul_X_mul_pderiv_invertiblePoly (R := R) A)

/-- Whenever $\det(A_{\mathbb{Z}})$ maps to a unit in $R$, $T(W_A) = J(W_A)$. -/
theorem tjurinaIdeal_invertiblePoly_eq_jacobianIdeal_of_isUnit_det {A : Matrix ι ι ℕ}
    (hdet : IsUnit ((A.map (Nat.cast : ℕ → ℤ)).det : R)) :
    tjurinaIdeal (invertiblePoly R A) = jacobianIdeal (invertiblePoly R A) :=
  RingTheory.tjurinaIdeal_eq_jacobianIdeal_iff.mpr
    (invertiblePoly_mem_jacobianIdeal_of_isUnit_det hdet)

/-- Canonical $R$-algebra isomorphism $M(W_A) \simeq_R T(W_A)$ when $\det(A_{\mathbb{Z}}) \in
R^\times$. -/
noncomputable def milnorEquivTjurinaInvertiblePoly {A : Matrix ι ι ℕ}
    (hdet : IsUnit ((A.map (Nat.cast : ℕ → ℤ)).det : R)) :
    MilnorAlgebra (invertiblePoly R A) ≃ₐ[R] TjurinaAlgebra (invertiblePoly R A) :=
  RingTheory.milnorEquivTjurinaOfEuler (s := Finset.univ)
    (c := fun k ↦ C ((∑ m : ι, (A.map (Nat.cast : ℕ → ℤ)).adjugate k m : ℤ) : R) * X k)
    (hdet.map C) (by simpa [Algebra.smul_def, algebraMap_eq, mul_assoc] using
      sum_adjugate_smul_X_mul_pderiv_invertiblePoly (R := R) A)

/-- Underlying action of `MvPolynomial.milnorEquivTjurinaInvertiblePoly` is the canonical
quotient map `milnorToTjurina`. -/
@[simp, grind =] theorem milnorEquivTjurinaInvertiblePoly_apply {A : Matrix ι ι ℕ}
    (hdet : IsUnit ((A.map (Nat.cast : ℕ → ℤ)).det : R))
    (x : MilnorAlgebra (invertiblePoly R A)) :
    milnorEquivTjurinaInvertiblePoly hdet x = milnorToTjurina (invertiblePoly R A) x :=
  RingTheory.milnorEquivTjurinaOfEuler_apply _ _ x

/-- Inverse action of `MvPolynomial.milnorEquivTjurinaInvertiblePoly` on residue classes
`mkTjurina (invertiblePoly R A) f`. -/
@[simp] theorem milnorEquivTjurinaInvertiblePoly_symm_mkTjurina {A : Matrix ι ι ℕ}
    (hdet : IsUnit ((A.map (Nat.cast : ℕ → ℤ)).det : R)) (f : MvPolynomial ι R) :
    (milnorEquivTjurinaInvertiblePoly hdet).symm (mkTjurina (invertiblePoly R A) f) =
      mkMilnor (invertiblePoly R A) f :=
  RingTheory.milnorEquivTjurinaOfEuler_symm_mkTjurina _ _ f

/-- Over a field $K$ where $(\det A_{\mathbb{Z}})_K \neq 0$, $\tau(W_A) = \mu(W_A)$ in
$\mathbb{N}_\infty$. -/
theorem tjurinaNumber_invertiblePoly_eq_milnorNumber {K : Type*} [Field K] {A : Matrix ι ι ℕ}
    (hdet : ((A.map (Nat.cast : ℕ → ℤ)).det : K) ≠ 0) :
    tjurinaNumber (invertiblePoly K A) = milnorNumber (invertiblePoly K A) :=
  RingTheory.tjurinaNumber_eq_milnorNumber_of_euler (s := Finset.univ)
    (c := fun k ↦ C ((∑ m : ι, (A.map (Nat.cast : ℕ → ℤ)).adjugate k m : ℤ) : K) * X k)
    (hdet.isUnit.map C) (by simpa [Algebra.smul_def, algebraMap_eq, mul_assoc] using
      sum_adjugate_smul_X_mul_pderiv_invertiblePoly (R := K) A)

end AdjugateEulerAndTjurinaMilnor

end MvPolynomial

namespace Matrix

section WeightsAndCentralCharge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A square exponent matrix $A \in M_\iota(\mathbb{N})$ is non-singular if
$\det(A_{\mathbb{Z}}) \neq 0$. -/
def IsNonsingularExponent (A : Matrix ι ι ℕ) : Prop := (A.map (Nat.cast : ℕ → ℤ)).det ≠ 0

/-- Unfolding characterization of `Matrix.IsNonsingularExponent`:
$\det(A_{\mathbb{Z}}) \neq 0$. -/
@[simp, grind =] theorem isNonsingularExponent_iff (A : Matrix ι ι ℕ) :
    IsNonsingularExponent A ↔ (A.map (Nat.cast : ℕ → ℤ)).det ≠ 0 := by rfl

/-- Non-singularity of $A \in M_\iota(\mathbb{N})$ is equivalent to $\det(A_{\mathbb{Q}}) \neq 0$.
-/
theorem isNonsingularExponent_iff_rat_det_ne_zero (A : Matrix ι ι ℕ) :
    IsNonsingularExponent A ↔ (A.map (Nat.cast : ℕ → ℚ)).det ≠ 0 := by
  have hm : A.map (Nat.cast : ℕ → ℚ) = (Int.castRingHom ℚ).mapMatrix (A.map (Nat.cast : ℕ → ℤ)) :=
    by ext i j; simp
  rw [isNonsingularExponent_iff, hm, ← RingHom.map_det, Int.coe_castRingHom, Int.cast_ne_zero]

/-- Transpose invariance of `Matrix.IsNonsingularExponent`. -/
theorem isNonsingularExponent_transpose_iff (A : Matrix ι ι ℕ) :
    IsNonsingularExponent Aᵀ ↔ IsNonsingularExponent A := by
  have hm : Aᵀ.map (Nat.cast : ℕ → ℤ) = (A.map (Nat.cast : ℕ → ℤ))ᵀ := rfl
  rw [isNonsingularExponent_iff, isNonsingularExponent_iff, hm, det_transpose]

/-- Reindexing invariance of `Matrix.IsNonsingularExponent`. -/
theorem isNonsingularExponent_reindex_iff {ι' : Type*} [Fintype ι']
    [DecidableEq ι'] (e : ι ≃ ι') (A : Matrix ι ι ℕ) :
    IsNonsingularExponent (reindex e e A) ↔ IsNonsingularExponent A := by
  have hm : (reindex e e A).map (Nat.cast : ℕ → ℤ) = reindex e e (A.map (Nat.cast : ℕ → ℤ)) := by
    ext i j; simp
  rw [isNonsingularExponent_iff, isNonsingularExponent_iff, hm, det_reindex_self]

/-- A diagonal matrix is a non-singular exponent matrix iff all diagonal entries are nonzero. -/
theorem isNonsingularExponent_diagonal_iff (a : ι → ℕ) :
    IsNonsingularExponent (diagonal a) ↔ ∀ i : ι, a i ≠ 0 := by
  have hm : (diagonal a).map (Nat.cast : ℕ → ℤ) = diagonal fun i ↦ (a i : ℤ) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [isNonsingularExponent_iff, hm, det_diagonal, Finset.prod_ne_zero_iff]; simp

/-- Multiplicativity of integer determinants across a block-diagonal sum `fromBlocks A₁ 0 0 A₂`. -/
theorem det_intCast_fromBlocks {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [DecidableEq ι₂] (A₁ : Matrix ι₁ ι₁ ℕ) (A₂ : Matrix ι₂ ι₂ ℕ) :
    ((fromBlocks A₁ 0 0 A₂).map (Nat.cast : ℕ → ℤ)).det =
      (A₁.map (Nat.cast : ℕ → ℤ)).det * (A₂.map (Nat.cast : ℕ → ℤ)).det := by
  have hm : (fromBlocks A₁ 0 0 A₂).map (Nat.cast : ℕ → ℤ) =
      fromBlocks (A₁.map (Nat.cast : ℕ → ℤ)) 0 0 (A₂.map (Nat.cast : ℕ → ℤ)) := by
    ext i j; cases i <;> cases j <;> simp
  rw [hm, det_fromBlocks_zero₂₁]

/-- Block-diagonal decomposition of `Matrix.IsNonsingularExponent`. -/
theorem isNonsingularExponent_fromBlocks_iff {ι₁ ι₂ : Type*} [Fintype ι₁]
    [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (A₁ : Matrix ι₁ ι₁ ℕ) (A₂ : Matrix ι₂ ι₂ ℕ) :
    IsNonsingularExponent (fromBlocks A₁ 0 0 A₂) ↔
      IsNonsingularExponent A₁ ∧ IsNonsingularExponent A₂ := by
  rw [isNonsingularExponent_iff, isNonsingularExponent_iff, isNonsingularExponent_iff,
    det_intCast_fromBlocks, mul_ne_zero_iff]

/-- Rational variable weight vector $q_A = A_{\mathbb{Q}}^{-1} \mathbf{1} : \iota \to \mathbb{Q}$.
-/
noncomputable def rationalWeight (A : Matrix ι ι ℕ) : ι → ℚ := (A.map (Nat.cast : ℕ → ℚ))⁻¹ *ᵥ 1

/-- Definitional matrix-vector formula for `Matrix.rationalWeight`:
$q_A = A_{\mathbb{Q}}^{-1} \mathbf{1}$. -/
theorem rationalWeight_def (A : Matrix ι ι ℕ) :
    rationalWeight A = (A.map (Nat.cast : ℕ → ℚ))⁻¹ *ᵥ 1 := by rfl

/-- Coordinate formula for `Matrix.rationalWeight`:
$(q_A)_j = \sum_{i \in \iota} (A_{\mathbb{Q}}^{-1})_{j, i}$. -/
@[simp, grind =] theorem rationalWeight_apply (A : Matrix ι ι ℕ) (j : ι) :
    rationalWeight A j = ∑ i : ι, (A.map (Nat.cast : ℕ → ℚ))⁻¹ j i := by
  simp [rationalWeight, mulVec, dotProduct]

/-- Dual rational weight vector $q_A^\vee = q_{A^{\mathsf{T}}} : \iota \to \mathbb{Q}$. -/
noncomputable def dualRationalWeight (A : Matrix ι ι ℕ) : ι → ℚ := rationalWeight Aᵀ

/-- Definitional unfolding of `Matrix.dualRationalWeight`: $q_A^\vee = q_{A^{\mathsf{T}}}$. -/
theorem dualRationalWeight_def (A : Matrix ι ι ℕ) : dualRationalWeight A = rationalWeight Aᵀ := by
  rfl

/-- Coordinate formula for `Matrix.dualRationalWeight`:
$(q_A^\vee)_i = \sum_{j \in \iota} (A_{\mathbb{Q}}^{-1})_{j, i}$. -/
@[simp, grind =] theorem dualRationalWeight_apply (A : Matrix ι ι ℕ) (i : ι) :
    dualRationalWeight A i = ∑ j : ι, (A.map (Nat.cast : ℕ → ℚ))⁻¹ j i := by
  have hm : Aᵀ.map (Nat.cast : ℕ → ℚ) = (A.map (Nat.cast : ℕ → ℚ))ᵀ := rfl
  rw [dualRationalWeight, rationalWeight_apply, hm, ← transpose_nonsing_inv]; rfl

/-- For a non-singular exponent matrix $A$, each monomial row $i$ has total rational weight $1$. -/
theorem IsNonsingularExponent.sum_mul_rationalWeight {A : Matrix ι ι ℕ}
    (hA : IsNonsingularExponent A) (i : ι) : ∑ j : ι, (A i j : ℚ) * rationalWeight A j = 1 := by
  have hu := ((isNonsingularExponent_iff_rat_det_ne_zero A).mp hA).isUnit
  change ((A.map (Nat.cast : ℕ → ℚ)) *ᵥ rationalWeight A) i = 1
  rw [rationalWeight, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec, Pi.one_apply]

/-- Uniqueness of `Matrix.rationalWeight`: for non-singular $A$, $A_{\mathbb{Q}} q = \mathbf{1}$
forces $q = q_A$. -/
theorem IsNonsingularExponent.eq_rationalWeight_of_sum_mul_eq_one {A : Matrix ι ι ℕ}
    (hA : IsNonsingularExponent A) {q : ι → ℚ} (hq : ∀ i : ι, ∑ j : ι, (A i j : ℚ) * q j = 1) :
    q = rationalWeight A := by
  have hu := ((isNonsingularExponent_iff_rat_det_ne_zero A).mp hA).isUnit
  have hmv : (A.map (Nat.cast : ℕ → ℚ)) *ᵥ q = 1 :=
    funext fun i ↦ by simpa [mulVec, dotProduct] using hq i
  have hinv := congrArg ((A.map (Nat.cast : ℕ → ℚ))⁻¹ *ᵥ ·) hmv
  rwa [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec] at hinv

/-- Rational weights of a diagonal matrix with nonzero diagonal entries $a_k \neq 0$. -/
theorem rationalWeight_diagonal {a : ι → ℕ} (ha : ∀ k : ι, a k ≠ 0) (j : ι) :
    rationalWeight (diagonal a) j = (a j : ℚ)⁻¹ := by
  have hA : IsNonsingularExponent (diagonal a) := (isNonsingularExponent_diagonal_iff a).mpr ha
  refine (congrFun (hA.eq_rationalWeight_of_sum_mul_eq_one
    (q := fun k ↦ (a k : ℚ)⁻¹) fun i ↦ ?_) j).symm
  rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [diagonal_apply_ne _ hki.symm])
    (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
  simp [mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℚ).mpr (ha i))]

/-- Simultaneous row and column reindexing permutes `Matrix.rationalWeight` for non-singular $A$. -/
theorem IsNonsingularExponent.rationalWeight_reindex {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (e : ι ≃ ι') {A : Matrix ι ι ℕ} (hA : IsNonsingularExponent A) (j : ι) :
    rationalWeight (reindex e e A) (e j) = rationalWeight A j := by
  have hAre := (isNonsingularExponent_reindex_iff e A).mpr hA
  have hq : rationalWeight (reindex e e A) = fun k ↦ rationalWeight A (e.symm k) := by
    refine (hAre.eq_rationalWeight_of_sum_mul_eq_one
      (q := fun k ↦ rationalWeight A (e.symm k)) fun i' ↦ ?_).symm
    rw [← Equiv.sum_comp e]; simpa [reindex_apply] using hA.sum_mul_rationalWeight (e.symm i')
  rw [hq]; exact congrArg (rationalWeight A) (e.symm_apply_apply j)

private lemma rationalWeight_fromBlocks_eq_sumElim {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {A₁ : Matrix ι₁ ι₁ ℕ} {A₂ : Matrix ι₂ ι₂ ℕ}
    (h₁ : IsNonsingularExponent A₁) (h₂ : IsNonsingularExponent A₂) :
    rationalWeight (fromBlocks A₁ 0 0 A₂) = Sum.elim (rationalWeight A₁) (rationalWeight A₂) := by
  have h12 := (isNonsingularExponent_fromBlocks_iff A₁ A₂).mpr ⟨h₁, h₂⟩
  refine (h12.eq_rationalWeight_of_sum_mul_eq_one
    (q := Sum.elim (rationalWeight A₁) (rationalWeight A₂)) fun i ↦ ?_).symm
  rcases i with i₁ | i₂ <;> rw [Fintype.sum_sum_type]
  · simpa using h₁.sum_mul_rationalWeight i₁
  · simpa using h₂.sum_mul_rationalWeight i₂

/-- Left-block component of `Matrix.rationalWeight` on a non-singular block-diagonal matrix. -/
theorem rationalWeight_fromBlocks_inl {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [DecidableEq ι₂] {A₁ : Matrix ι₁ ι₁ ℕ} {A₂ : Matrix ι₂ ι₂ ℕ}
    (h₁ : IsNonsingularExponent A₁) (h₂ : IsNonsingularExponent A₂) (j₁ : ι₁) :
    rationalWeight (fromBlocks A₁ 0 0 A₂) (Sum.inl j₁) = rationalWeight A₁ j₁ :=
  congrFun (rationalWeight_fromBlocks_eq_sumElim h₁ h₂) (Sum.inl j₁)

/-- Right-block component of `Matrix.rationalWeight` on a non-singular block-diagonal matrix. -/
theorem rationalWeight_fromBlocks_inr {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [DecidableEq ι₂] {A₁ : Matrix ι₁ ι₁ ℕ} {A₂ : Matrix ι₂ ι₂ ℕ}
    (h₁ : IsNonsingularExponent A₁) (h₂ : IsNonsingularExponent A₂) (j₂ : ι₂) :
    rationalWeight (fromBlocks A₁ 0 0 A₂) (Sum.inr j₂) = rationalWeight A₂ j₂ :=
  congrFun (rationalWeight_fromBlocks_eq_sumElim h₁ h₂) (Sum.inr j₂)

/-- Predicate asserting that $A$ is non-singular and every $(q_A)_j > 0$. -/
def HasPositiveRationalWeights (A : Matrix ι ι ℕ) : Prop :=
  IsNonsingularExponent A ∧ ∀ j : ι, 0 < rationalWeight A j

/-- Unfolding characterization of `Matrix.HasPositiveRationalWeights`. -/
@[grind =] theorem hasPositiveRationalWeights_iff (A : Matrix ι ι ℕ) :
    HasPositiveRationalWeights A ↔ IsNonsingularExponent A ∧ ∀ j : ι, 0 < rationalWeight A j := by
  rfl

/-- Every matrix with positive rational weights is non-singular. -/
theorem HasPositiveRationalWeights.isNonsingularExponent {A : Matrix ι ι ℕ}
    (hA : HasPositiveRationalWeights A) : IsNonsingularExponent A := hA.1

/-- Reindexing invariance of `Matrix.HasPositiveRationalWeights`. -/
theorem hasPositiveRationalWeights_reindex_iff {ι' : Type*} [Fintype ι']
    [DecidableEq ι'] (e : ι ≃ ι') (A : Matrix ι ι ℕ) :
    HasPositiveRationalWeights (reindex e e A) ↔ HasPositiveRationalWeights A := by
  rw [hasPositiveRationalWeights_iff, hasPositiveRationalWeights_iff,
    isNonsingularExponent_reindex_iff e A]
  refine and_congr_right fun hA ↦ ⟨fun h j ↦ ?_, fun h j' ↦ ?_⟩
  · rw [← hA.rationalWeight_reindex e j]; exact h (e j)
  · obtain ⟨j, rfl⟩ := e.surjective j'; rw [hA.rationalWeight_reindex e j]; exact h j

/-- Block-diagonal decomposition of `Matrix.HasPositiveRationalWeights`. -/
theorem hasPositiveRationalWeights_fromBlocks_iff {ι₁ ι₂ : Type*} [Fintype ι₁]
    [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (A₁ : Matrix ι₁ ι₁ ℕ) (A₂ : Matrix ι₂ ι₂ ℕ) :
    HasPositiveRationalWeights (fromBlocks A₁ 0 0 A₂) ↔
      HasPositiveRationalWeights A₁ ∧ HasPositiveRationalWeights A₂ := by
  refine ⟨fun ⟨hns, hpos⟩ ↦ ?_, fun ⟨⟨h₁, hp₁⟩, ⟨h₂, hp₂⟩⟩ ↦ ?_⟩
  · rcases (isNonsingularExponent_fromBlocks_iff A₁ A₂).mp hns with ⟨h₁, h₂⟩
    exact ⟨⟨h₁, fun j₁ ↦ rationalWeight_fromBlocks_inl h₁ h₂ j₁ ▸ hpos (Sum.inl j₁)⟩,
      ⟨h₂, fun j₂ ↦ rationalWeight_fromBlocks_inr h₁ h₂ j₂ ▸ hpos (Sum.inr j₂)⟩⟩
  · refine ⟨(isNonsingularExponent_fromBlocks_iff A₁ A₂).mpr ⟨h₁, h₂⟩, fun j ↦ ?_⟩
    rcases j with j₁ | j₂
    · rw [rationalWeight_fromBlocks_inl h₁ h₂ j₁]; exact hp₁ j₁
    · rw [rationalWeight_fromBlocks_inr h₁ h₂ j₂]; exact hp₂ j₂

/-- Cleared integer degree $d_A = \mathrm{lcm}_{j \in \iota} \mathrm{den}((q_A)_j) > 0$. -/
noncomputable def clearedWeightDegree (A : Matrix ι ι ℕ) : ℕ :=
  Finset.univ.lcm fun j : ι ↦ (rationalWeight A j).den

/-- Definitional formula for `Matrix.clearedWeightDegree`. -/
theorem clearedWeightDegree_def (A : Matrix ι ι ℕ) :
    clearedWeightDegree A = Finset.univ.lcm fun j : ι ↦ (rationalWeight A j).den := by rfl

/-- Positivity of the cleared integer total degree $d_A > 0$ for every $A \in M_\iota(\mathbb{N})$.
-/
theorem clearedWeightDegree_pos (A : Matrix ι ι ℕ) : 0 < clearedWeightDegree A :=
  Nat.pos_of_ne_zero fun h0 ↦
    let ⟨j, _, hj⟩ := Finset.lcm_eq_zero_iff.mp h0
    (rationalWeight A j).den_nz hj

/-- Cleared integer variable weight $(w_A)_j = (d_A (q_A)_j).\mathrm{num}.\mathrm{toNat}$. -/
noncomputable def clearedWeight (A : Matrix ι ι ℕ) (j : ι) : ℕ :=
  ((clearedWeightDegree A : ℚ) * rationalWeight A j).num.toNat

/-- Definitional formula for `Matrix.clearedWeight`. -/
theorem clearedWeight_def (A : Matrix ι ι ℕ) (j : ι) :
    clearedWeight A j = ((clearedWeightDegree A : ℚ) * rationalWeight A j).num.toNat := by rfl

/-- When $(q_A)_j \ge 0$, the rational cast of $(w_A)_j$ equals $d_A (q_A)_j$. -/
theorem clearedWeight_cast_eq {A : Matrix ι ι ℕ} {j : ι} (hq : 0 ≤ rationalWeight A j) :
    (clearedWeight A j : ℚ) = (clearedWeightDegree A : ℚ) * rationalWeight A j := by
  obtain ⟨m, hm⟩ : (rationalWeight A j).den ∣ clearedWeightDegree A :=
    Finset.dvd_lcm (Finset.mem_univ j)
  have hden : ((rationalWeight A j).den : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (rationalWeight A j).den_nz
  have hz : (clearedWeightDegree A : ℚ) * rationalWeight A j =
      ((m : ℤ) * (rationalWeight A j).num : ℤ) := by
    conv_lhs => rw [← (rationalWeight A j).num_div_den, hm]
    push_cast; field_simp [hden]
  have hz_nn : 0 ≤ (m : ℤ) * (rationalWeight A j).num := by
    exact_mod_cast hz ▸ mul_nonneg (Nat.cast_nonneg _) hq
  rw [clearedWeight, hz, Rat.num_intCast, ← Int.cast_natCast, Int.toNat_of_nonneg hz_nn]

/-- Under `HasPositiveRationalWeights`, every cleared integer weight $(w_A)_j$ is strictly positive.
-/
theorem HasPositiveRationalWeights.clearedWeight_pos {A : Matrix ι ι ℕ}
    (hA : HasPositiveRationalWeights A) (j : ι) : 0 < clearedWeight A j := by
  have hcast : (0 : ℚ) < (clearedWeight A j : ℚ) := by
    rw [clearedWeight_cast_eq (hA.2 j).le]
    exact mul_pos (Nat.cast_pos.mpr (clearedWeightDegree_pos A)) (hA.2 j)
  exact_mod_cast hcast

/-- Under `HasPositiveRationalWeights`, every row of $A$ has cleared weighted degree $d_A$. -/
theorem HasPositiveRationalWeights.sum_mul_clearedWeight {A : Matrix ι ι ℕ}
    (hA : HasPositiveRationalWeights A) (i : ι) :
    ∑ j : ι, A i j * clearedWeight A j = clearedWeightDegree A := by
  have hrat : ((∑ j : ι, A i j * clearedWeight A j : ℕ) : ℚ) = (clearedWeightDegree A : ℚ) := by
    push_cast
    simp_rw [clearedWeight_cast_eq (hA.2 _).le, ← mul_left_comm (clearedWeightDegree A : ℚ),
      ← Finset.mul_sum, hA.1.sum_mul_rationalWeight i, mul_one]
  exact_mod_cast hrat

/-- Coprimality of cleared integer weights on a nonempty index set $\iota$: $\gcd_j (w_A)_j = 1$. -/
theorem HasPositiveRationalWeights.gcd_clearedWeight_eq_one [Nonempty ι] {A : Matrix ι ι ℕ}
    (hA : HasPositiveRationalWeights A) : Finset.univ.gcd (clearedWeight A) = 1 := by
  let g : ℕ := Finset.univ.gcd (clearedWeight A)
  inhabit ι
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun hg0 ↦
    (hA.clearedWeight_pos default).ne'
      (Nat.eq_zero_of_zero_dvd (hg0 ▸ Finset.gcd_dvd (Finset.mem_univ default)))
  have hg_dvd_d : g ∣ clearedWeightDegree A := by
    rw [← hA.sum_mul_clearedWeight default]
    exact Finset.dvd_sum fun j _ ↦
      dvd_mul_of_dvd_right (Finset.gcd_dvd (Finset.mem_univ j)) (A default j)
  have hdvd_div : ∀ j : ι, (rationalWeight A j).den ∣ clearedWeightDegree A / g := fun j ↦ by
    obtain ⟨m, hm⟩ := hg_dvd_d
    obtain ⟨k, hk⟩ := (Finset.gcd_dvd (Finset.mem_univ j) : g ∣ clearedWeight A j)
    have hq_eq : (m : ℚ) * rationalWeight A j = (k : ℚ) := by
      have hcast := clearedWeight_cast_eq (hA.2 j).le
      rw [hm, hk, Nat.cast_mul, Nat.cast_mul, mul_assoc] at hcast
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hg_pos.ne') hcast.symm
    have hden_ne : ((rationalWeight A j).den : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (rationalWeight A j).den_nz
    have hnum_pos : 0 < (rationalWeight A j).num := Rat.num_pos.mpr (hA.2 j)
    have hmul_eq : m * (rationalWeight A j).num.natAbs = k * (rationalWeight A j).den := by
      rw [← (rationalWeight A j).num_div_den, mul_div_assoc', div_eq_iff hden_ne] at hq_eq
      have hint : (m : ℤ) * (rationalWeight A j).num = (k : ℤ) * (rationalWeight A j).den := by
        exact_mod_cast hq_eq
      rw [← Int.natAbs_of_nonneg hnum_pos.le] at hint; exact_mod_cast hint
    have hdvd_m : (rationalWeight A j).den ∣ m :=
      (rationalWeight A j).reduced.symm.dvd_of_dvd_mul_right ⟨k, by linarith⟩
    rwa [hm, Nat.mul_div_cancel_left _ hg_pos]
  have hle : clearedWeightDegree A ≤ clearedWeightDegree A / g :=
    Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (clearedWeightDegree_pos A) hg_dvd_d) hg_pos)
      (Finset.lcm_dvd fun j _ ↦ hdvd_div j)
  by_contra hg1
  exact not_lt_of_ge hle
    (Nat.div_lt_self (clearedWeightDegree_pos A) (lt_of_le_of_ne hg_pos (Ne.symm hg1)))

/-- Under `HasPositiveRationalWeights`, `invertiblePoly` is weighted homogeneous of degree
`clearedWeightDegree` with respect to `clearedWeight`. -/
theorem HasPositiveRationalWeights.isWeightedHomogeneous_invertiblePoly (R : Type*)
    [CommSemiring R] {A : Matrix ι ι ℕ} (hA : HasPositiveRationalWeights A) :
    (MvPolynomial.invertiblePoly R A).IsWeightedHomogeneous
      (clearedWeight A) (clearedWeightDegree A) := by
  rw [MvPolynomial.invertiblePoly_def]
  refine Submodule.sum_mem (MvPolynomial.weightedHomogeneousSubmodule R (clearedWeight A)
    (clearedWeightDegree A)) fun i _ ↦ ?_
  have hmon : (∏ j : ι, (MvPolynomial.X j : MvPolynomial ι R) ^ A i j) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (A i)) 1 := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_of_support_subset _
      (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [Finsupp.equivFunOnFinite_symm_apply_apply]
  rw [hmon]; refine MvPolynomial.isWeightedHomogeneous_monomial (clearedWeight A) _ (1 : R) ?_
  rw [Finsupp.weight_apply, Finsupp.sum,
    Finset.sum_subset (Finset.subset_univ _) (fun j _ hj ↦ by
      rw [Finsupp.notMem_support_iff.mp hj, zero_smul])]
  simpa [smul_eq_mul] using hA.sum_mul_clearedWeight i

/-- Equality of total rational variable weights under matrix transposition. -/
theorem sum_rationalWeight_transpose (A : Matrix ι ι ℕ) :
    ∑ j : ι, rationalWeight Aᵀ j = ∑ j : ι, rationalWeight A j := by
  simp_rw [← dualRationalWeight_def, dualRationalWeight_apply, rationalWeight_apply]
  exact Finset.sum_comm

/-- Strict Calabi--Yau condition: $A$ is non-singular and $\sum_{j \in \iota} (q_A)_j = 1$. -/
def IsStrictCalabiYauExponent (A : Matrix ι ι ℕ) : Prop :=
  IsNonsingularExponent A ∧ ∑ j : ι, rationalWeight A j = 1

/-- Unfolding characterization of `Matrix.IsStrictCalabiYauExponent`. -/
@[grind =] theorem isStrictCalabiYauExponent_iff (A : Matrix ι ι ℕ) :
    IsStrictCalabiYauExponent A ↔ IsNonsingularExponent A ∧ ∑ j : ι, rationalWeight A j = 1 := by
  rfl

/-- Integral Calabi--Yau condition: $A$ is non-singular and $\sum_{j \in \iota} (q_A)_j \in
\mathbb{Z}$. -/
def IsIntegralCalabiYauExponent (A : Matrix ι ι ℕ) : Prop :=
  IsNonsingularExponent A ∧ ∃ k : ℤ, ∑ j : ι, rationalWeight A j = (k : ℚ)

/-- Unfolding characterization of `Matrix.IsIntegralCalabiYauExponent`. -/
@[grind =] theorem isIntegralCalabiYauExponent_iff (A : Matrix ι ι ℕ) :
    IsIntegralCalabiYauExponent A ↔
      IsNonsingularExponent A ∧ ∃ k : ℤ, ∑ j : ι, rationalWeight A j = (k : ℚ) := by rfl

/-- Transpose invariance of `Matrix.IsStrictCalabiYauExponent`. -/
theorem isStrictCalabiYauExponent_transpose_iff (A : Matrix ι ι ℕ) :
    IsStrictCalabiYauExponent Aᵀ ↔ IsStrictCalabiYauExponent A := by
  rw [isStrictCalabiYauExponent_iff, isStrictCalabiYauExponent_iff,
    isNonsingularExponent_transpose_iff, sum_rationalWeight_transpose]

/-- Transpose invariance of `Matrix.IsIntegralCalabiYauExponent`. -/
theorem isIntegralCalabiYauExponent_transpose_iff (A : Matrix ι ι ℕ) :
    IsIntegralCalabiYauExponent Aᵀ ↔ IsIntegralCalabiYauExponent A := by
  rw [isIntegralCalabiYauExponent_iff, isIntegralCalabiYauExponent_iff,
    isNonsingularExponent_transpose_iff, sum_rationalWeight_transpose]

/-- Every strict Calabi--Yau exponent matrix is integral Calabi--Yau ($k = 1$). -/
theorem IsStrictCalabiYauExponent.isIntegralCalabiYauExponent {A : Matrix ι ι ℕ}
    (hA : IsStrictCalabiYauExponent A) : IsIntegralCalabiYauExponent A :=
  ⟨hA.1, 1, by simpa using hA.2⟩

/-- Rational singularity central charge $\hat{c}(A) = \sum_{j \in \iota} (1 - 2 (q_A)_j) \in
\mathbb{Q}$. -/
noncomputable def singularityCentralCharge (A : Matrix ι ι ℕ) : ℚ :=
  ∑ j : ι, (1 - 2 * rationalWeight A j)

/-- Definitional sum formula for `Matrix.singularityCentralCharge`. -/
theorem singularityCentralCharge_def (A : Matrix ι ι ℕ) :
    singularityCentralCharge A = ∑ j : ι, (1 - 2 * rationalWeight A j) := by rfl

/-- Berglund--Hübsch transpose invariance: $\hat{c}(A^{\mathsf{T}}) = \hat{c}(A)$. -/
@[simp, grind =] theorem singularityCentralCharge_transpose (A : Matrix ι ι ℕ) :
    singularityCentralCharge Aᵀ = singularityCentralCharge A := by
  have h (B : Matrix ι ι ℕ) :
      singularityCentralCharge B = (Fintype.card ι : ℚ) - 2 * ∑ j : ι, rationalWeight B j := by
    rw [singularityCentralCharge, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  rw [h, h, sum_rationalWeight_transpose]

/-- Block-diagonal additivity: $\hat{c}(A_1 \oplus A_2) = \hat{c}(A_1) + \hat{c}(A_2)$ when
$A_1, A_2$ are non-singular. -/
theorem singularityCentralCharge_fromBlocks {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {A₁ : Matrix ι₁ ι₁ ℕ} {A₂ : Matrix ι₂ ι₂ ℕ}
    (h₁ : IsNonsingularExponent A₁) (h₂ : IsNonsingularExponent A₂) :
    singularityCentralCharge (fromBlocks A₁ 0 0 A₂) =
      singularityCentralCharge A₁ + singularityCentralCharge A₂ := by
  rw [singularityCentralCharge, Fintype.sum_sum_type]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun j₁ _ ↦ by rw [rationalWeight_fromBlocks_inl h₁ h₂ j₁])
    (Finset.sum_congr rfl fun j₂ _ ↦ by rw [rationalWeight_fromBlocks_inr h₁ h₂ j₂])

end WeightsAndCentralCharge

section KrawitzSymmetryBasic

variable {ι : Type*} [Fintype ι]

/-- Maximal diagonal symmetry lattice cokernel $G_A = \mathbb{Z}^\iota /
A_{\mathbb{Z}}(\mathbb{Z}^\iota)$. -/
abbrev expSymmetryGroup (A : Matrix ι ι ℕ) : Type _ :=
  (ι → ℤ) ⧸ LinearMap.range (A.map (Nat.cast : ℕ → ℤ)).mulVecLin

/-- Canonical $\mathbb{Z}$-linear quotient projection $\mathbb{Z}^\iota \twoheadrightarrow G_A$. -/
def expSymmetryMk (A : Matrix ι ι ℕ) : (ι → ℤ) →ₗ[ℤ] expSymmetryGroup A :=
  Submodule.mkQ (LinearMap.range (A.map (Nat.cast : ℕ → ℤ)).mulVecLin)

/-- Definitional formula for the quotient projection `Matrix.expSymmetryMk`. -/
theorem expSymmetryMk_def (A : Matrix ι ι ℕ) :
    expSymmetryMk A = Submodule.mkQ (LinearMap.range (A.map (Nat.cast : ℕ → ℤ)).mulVecLin) := by
  rfl

/-- Surjectivity of the quotient map $\mathbb{Z}^\iota \twoheadrightarrow G_A$. -/
theorem expSymmetryMk_surjective (A : Matrix ι ι ℕ) : Function.Surjective (expSymmetryMk A) :=
  Submodule.mkQ_surjective _

/-- Kernel characterization of `Matrix.expSymmetryMk`: $[v] = 0$ iff
$v \in A_{\mathbb{Z}}(\mathbb{Z}^\iota)$. -/
@[simp, grind =] theorem expSymmetryMk_eq_zero_iff (A : Matrix ι ι ℕ) (v : ι → ℤ) :
    expSymmetryMk A v = 0 ↔ v ∈ LinearMap.range (A.map (Nat.cast : ℕ → ℤ)).mulVecLin :=
  Submodule.Quotient.mk_eq_zero _

/-- The distinguished Gorenstein grading element $j_A = [\mathbf{1}] \in G_A$. -/
def gorensteinGradingElem (A : Matrix ι ι ℕ) : expSymmetryGroup A := expSymmetryMk A 1

/-- Definitional unfolding of `Matrix.gorensteinGradingElem`: $j_A = [\mathbf{1}] \in G_A$. -/
theorem gorensteinGradingElem_def (A : Matrix ι ι ℕ) :
    gorensteinGradingElem A = expSymmetryMk A 1 := by rfl

end KrawitzSymmetryBasic

section KrawitzSymmetryAndDuality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem exists_cokerEquivPiZMod (M : Matrix ι ι ℤ) :
    ∃ d : ι → ℤ, M.det.natAbs = ∏ i, (d i).natAbs ∧
      Nonempty (((ι → ℤ) ⧸ LinearMap.range M.mulVecLin) ≃+ ∀ i, ZMod (d i).natAbs) := by
  obtain ⟨L, Q, d, hL, hQ, hdiag⟩ := M.exists_mul_mul_eq_diagonal
  let e : (ι → ℤ) ≃ₗ[ℤ] (ι → ℤ) := LinearEquiv.ofBijective L.mulVecLin
    ⟨mulVec_injective_of_isUnit (L.isUnit_iff_isUnit_det.mpr hL),
      mulVec_surjective_iff_isUnit.mpr (L.isUnit_iff_isUnit_det.mpr hL)⟩
  have hrange : (LinearMap.range M.mulVecLin).map e.toLinearMap =
      Submodule.pi Set.univ (fun i ↦ Ideal.span ({d i} : Set ℤ)) := by
    have h1 : (LinearMap.range M.mulVecLin).map e.toLinearMap =
        LinearMap.range (diagonal d).mulVecLin := by
      rw [← hdiag, mulVecLin_mul, mulVecLin_mul,
        LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
          (mulVec_surjective_iff_isUnit.mpr (Q.isUnit_iff_isUnit_det.mpr hQ))),
        LinearMap.range_comp]; rfl
    rw [h1]; ext x
    simp only [LinearMap.mem_range, Submodule.mem_pi, Set.mem_univ, forall_const,
      Ideal.mem_span_singleton]
    refine ⟨fun ⟨y, hy⟩ i ↦ ⟨y i, by simpa [mulVec_diagonal] using (congrFun hy i).symm⟩,
      fun hx ↦ ?_⟩
    choose y hy using hx; exact ⟨y, funext fun i ↦ by simpa [mulVec_diagonal] using (hy i).symm⟩
  have hdet : M.det.natAbs = ∏ i, (d i).natAbs := by
    have hmul : (L.det * M.det * Q.det).natAbs = (∏ i, d i).natAbs :=
      congrArg Int.natAbs (by simpa only [det_mul, det_diagonal] using congrArg det hdiag)
    rwa [Int.natAbs_mul, Int.natAbs_mul, Int.isUnit_iff_natAbs_eq.mp hL,
      Int.isUnit_iff_natAbs_eq.mp hQ, one_mul, mul_one, Int.natAbs_prod] at hmul
  exact ⟨d, hdet, ⟨(((Submodule.Quotient.equiv _ _ e hrange).toAddEquiv.trans
    (Submodule.quotientPi (fun i ↦ Ideal.span ({d i} : Set ℤ))).toAddEquiv).trans
    (AddEquiv.piCongrRight fun i ↦ (Int.quotientSpanEquivZMod (d i)).toAddEquiv))⟩⟩

/-- For any non-singular exponent matrix $A$, its symmetry group $G_A$ is finite. -/
theorem IsNonsingularExponent.finite_expSymmetryGroup {A : Matrix ι ι ℕ}
    (hA : IsNonsingularExponent A) : Finite (expSymmetryGroup A) := by
  obtain ⟨d, hdet, ⟨eqv⟩⟩ := exists_cokerEquivPiZMod (A.map (Nat.cast : ℕ → ℤ))
  have hprod : ∏ i, (d i).natAbs ≠ 0 := hdet ▸ Int.natAbs_ne_zero.mpr hA
  have : ∀ i, NeZero (d i).natAbs :=
    fun i ↦ ⟨Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)⟩
  exact Finite.of_equiv _ eqv.symm.toEquiv

/-- For any non-singular exponent matrix $A$, $|G_A| = |\det(A_{\mathbb{Z}})|$. -/
theorem IsNonsingularExponent.card_expSymmetryGroup {A : Matrix ι ι ℕ}
    (hA : IsNonsingularExponent A) :
    Nat.card (expSymmetryGroup A) = (A.map (Nat.cast : ℕ → ℤ)).det.natAbs := by
  obtain ⟨d, hdet, ⟨eqv⟩⟩ := exists_cokerEquivPiZMod (A.map (Nat.cast : ℕ → ℤ))
  have hprod : ∏ i, (d i).natAbs ≠ 0 := hdet ▸ Int.natAbs_ne_zero.mpr hA
  have : ∀ i, NeZero (d i).natAbs :=
    fun i ↦ ⟨Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)⟩
  rw [Nat.card_congr eqv.toEquiv, Nat.card_pi, hdet]
  exact Finset.prod_congr rfl fun i _ ↦ Nat.card_zmod (d i).natAbs

/-- Every element of $G_A$ is annihilated by $\det(A_{\mathbb{Z}})$. -/
theorem det_smul_expSymmetryGroup_eq_zero (A : Matrix ι ι ℕ) (g : expSymmetryGroup A) :
    (A.map (Nat.cast : ℕ → ℤ)).det • g = 0 := by
  obtain ⟨v, rfl⟩ := expSymmetryMk_surjective A g
  rw [← map_zsmul, expSymmetryMk_eq_zero_iff]
  exact ⟨(A.map (Nat.cast : ℕ → ℤ)).adjugate *ᵥ v, by
    rw [mulVecLin_apply, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]⟩

/-- Rational phase vector $\phi_A(v) = A_{\mathbb{Q}}^{-1} v \in \mathbb{Q}^\iota$. -/
noncomputable def rationalPhase (A : Matrix ι ι ℕ) (v : ι → ℤ) : ι → ℚ :=
  (A.map (Nat.cast : ℕ → ℚ))⁻¹ *ᵥ (Int.cast ∘ v)

/-- Definitional matrix-vector formula for `Matrix.rationalPhase`. -/
theorem rationalPhase_def (A : Matrix ι ι ℕ) (v : ι → ℤ) :
    rationalPhase A v = (A.map (Nat.cast : ℕ → ℚ))⁻¹ *ᵥ (Int.cast ∘ v) := by rfl

/-- Coordinate formula for `Matrix.rationalPhase`:
$\phi_A(v)_k = \sum_{j \in \iota} (A_{\mathbb{Q}}^{-1})_{k, j} v_j$. -/
@[simp, grind =] theorem rationalPhase_apply (A : Matrix ι ι ℕ) (v : ι → ℤ) (k : ι) :
    rationalPhase A v k = ∑ j : ι, (A.map (Nat.cast : ℕ → ℚ))⁻¹ k j * (v j : ℚ) := by
  simp [rationalPhase, mulVec, dotProduct]

/-- `Matrix.rationalPhase` vanishes on the zero vector. -/
@[simp, grind =] theorem rationalPhase_zero (A : Matrix ι ι ℕ) : rationalPhase A 0 = 0 := by
  ext k; simp

/-- Additivity of `Matrix.rationalPhase`: $\phi_A(u + v) = \phi_A(u) + \phi_A(v)$. -/
@[simp, grind =] theorem rationalPhase_add (A : Matrix ι ι ℕ) (u v : ι → ℤ) :
    rationalPhase A (u + v) = rationalPhase A u + rationalPhase A v := by
  ext k; simp [mul_add, Finset.sum_add_distrib]

/-- Negation compatibility of `Matrix.rationalPhase`: $\phi_A(-v) = -\phi_A(v)$. -/
@[simp, grind =] theorem rationalPhase_neg (A : Matrix ι ι ℕ) (v : ι → ℤ) :
    rationalPhase A (-v) = -rationalPhase A v := by ext k; simp [Finset.sum_neg_distrib]

/-- Subtraction compatibility of `Matrix.rationalPhase`:
$\phi_A(u - v) = \phi_A(u) - \phi_A(v)$. -/
@[simp, grind =] theorem rationalPhase_sub (A : Matrix ι ι ℕ) (u v : ι → ℤ) :
    rationalPhase A (u - v) = rationalPhase A u - rationalPhase A v := by
  ext k; simp [mul_sub, Finset.sum_sub_distrib]

/-- On the all-ones vector $\mathbf{1}$, `Matrix.rationalPhase` equals `Matrix.rationalWeight`. -/
@[simp, grind =] theorem rationalPhase_one (A : Matrix ι ι ℕ) :
    rationalPhase A 1 = rationalWeight A := by
  ext k; simp [rationalPhase_apply, rationalWeight_apply]

private lemma rationalPhase_of_not_isNonsingularExponent {A : Matrix ι ι ℕ}
    (hA : ¬ IsNonsingularExponent A) (v : ι → ℤ) : rationalPhase A v = 0 := by
  have hdet0 : (A.map (Nat.cast : ℕ → ℚ)).det = 0 :=
    not_not.mp ((isNonsingularExponent_iff_rat_det_ne_zero A).not.mp hA)
  have hinv0 : (A.map (Nat.cast : ℕ → ℚ))⁻¹ = 0 :=
    nonsing_inv_apply_not_isUnit _ (by rw [hdet0]; exact not_isUnit_zero)
  simp [rationalPhase, hinv0]

/-- For non-singular $A$, $\phi_A(A_{\mathbb{Z}} w) = w$ in $\mathbb{Q}^\iota$. -/
theorem IsNonsingularExponent.rationalPhase_mulVec {A : Matrix ι ι ℕ}
    (hA : IsNonsingularExponent A) (w : ι → ℤ) :
    rationalPhase A ((A.map (Nat.cast : ℕ → ℤ)).mulVecLin w) = Int.cast ∘ w := by
  have hu := ((isNonsingularExponent_iff_rat_det_ne_zero A).mp hA).isUnit
  have h1 : (Int.cast ∘ (A.map (Nat.cast : ℕ → ℤ)).mulVecLin w : ι → ℚ) =
      (A.map (Nat.cast : ℕ → ℚ)) *ᵥ (Int.cast ∘ w) := by ext j; simp [mulVec, dotProduct]
  rw [rationalPhase, h1, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]

private lemma rationalPhase_transpose_pairing (A : Matrix ι ι ℕ) (w v : ι → ℤ) :
    ∑ k : ι, (w k : ℚ) * rationalPhase A v k = ∑ j : ι, rationalPhase Aᵀ w j * (v j : ℚ) := by
  simp only [rationalPhase_apply, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hm : Aᵀ.map (Nat.cast : ℕ → ℚ) = (A.map (Nat.cast : ℕ → ℚ))ᵀ := rfl
  rw [hm, ← transpose_nonsing_inv, transpose_apply]; ring

/-- Integrality of $w^{\mathsf{T}} A_{\mathbb{Q}}^{-1} v$ when
$v \in A_{\mathbb{Z}}(\mathbb{Z}^\iota)$ or $w \in A_{\mathbb{Z}}^{\mathsf{T}}(\mathbb{Z}^\iota)$
($A$ non-singular). -/
theorem IsNonsingularExponent.exists_int_sum_mul_rationalPhase {A : Matrix ι ι ℕ}
    (hA : IsNonsingularExponent A) {v w : ι → ℤ}
    (hvw : v ∈ LinearMap.range (A.map (Nat.cast : ℕ → ℤ)).mulVecLin ∨
      w ∈ LinearMap.range (Aᵀ.map (Nat.cast : ℕ → ℤ)).mulVecLin) :
    ∃ m : ℤ, ∑ k : ι, (w k : ℚ) * rationalPhase A v k = m := by
  rcases hvw with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · exact ⟨∑ k : ι, w k * u k, by rw [hA.rationalPhase_mulVec u]; simp⟩
  · have hAt : IsNonsingularExponent Aᵀ := (isNonsingularExponent_transpose_iff A).mpr hA
    exact ⟨∑ j : ι, u j * v j, by
      rw [rationalPhase_transpose_pairing, hAt.rationalPhase_mulVec u]; simp⟩

private noncomputable def expPhaseLinear (A : Matrix ι ι ℕ) (k : ι) :
    (ι → ℤ) →ₗ[ℤ] AddCircle (1 : ℚ) where
  toFun v := QuotientAddGroup.mk (rationalPhase A v k)
  map_add' u v := by rw [rationalPhase_add, Pi.add_apply, QuotientAddGroup.mk_add]
  map_smul' c v := by
    have hz : rationalPhase A (c • v) k = c • rationalPhase A v k := by
      simp [zsmul_eq_mul, mul_left_comm, Finset.mul_sum]
    rw [hz, RingHom.id_apply, QuotientAddGroup.mk_zsmul]

private lemma range_mulVecLin_le_ker_expPhaseLinear (A : Matrix ι ι ℕ) (k : ι) :
    LinearMap.range (A.map (Nat.cast : ℕ → ℤ)).mulVecLin ≤ LinearMap.ker (expPhaseLinear A k) := by
  by_cases hA : IsNonsingularExponent A
  · rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker, expPhaseLinear, LinearMap.coe_mk, AddHom.coe_mk,
      hA.rationalPhase_mulVec w, Function.comp_apply, AddCircle.coe_eq_zero_iff]
    exact ⟨w k, by simp⟩
  · rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker, expPhaseLinear, LinearMap.coe_mk, AddHom.coe_mk,
      rationalPhase_of_not_isNonsingularExponent hA]; simp

/-- The $k$-th coordinate phase character $\chi_{A, k} : G_A \to+ \mathbb{Q}/\mathbb{Z}$. -/
noncomputable def expPhaseChar (A : Matrix ι ι ℕ) (k : ι) :
    expSymmetryGroup A →+ AddCircle (1 : ℚ) :=
  (Submodule.liftQ (LinearMap.range (A.map (Nat.cast : ℕ → ℤ)).mulVecLin) (expPhaseLinear A k)
    (range_mulVecLin_le_ker_expPhaseLinear A k)).toAddMonoidHom

/-- Value of the coordinate phase character `Matrix.expPhaseChar` on a coset $[v] \in G_A$. -/
@[simp, grind =] theorem expPhaseChar_mk (A : Matrix ι ι ℕ) (k : ι) (v : ι → ℤ) :
    expPhaseChar A k (expSymmetryMk A v) = QuotientAddGroup.mk (rationalPhase A v k) := by rfl

/-- Value of `Matrix.expPhaseChar` on the Gorenstein grading class $j_A = [\mathbf{1}]$. -/
@[simp, grind =] theorem expPhaseChar_gorensteinGradingElem (A : Matrix ι ι ℕ) (k : ι) :
    expPhaseChar A k (gorensteinGradingElem A) = QuotientAddGroup.mk (rationalWeight A k) := by
  rw [gorensteinGradingElem_def, expPhaseChar_mk, rationalPhase_one]

/-- Monomial invariance of coordinate phase characters for a non-singular exponent matrix $A$. -/
theorem IsNonsingularExponent.sum_mul_expPhaseChar {A : Matrix ι ι ℕ}
    (hA : IsNonsingularExponent A) (i : ι) (g : expSymmetryGroup A) :
    ∑ j : ι, A i j • expPhaseChar A j g = 0 := by
  obtain ⟨v, rfl⟩ := expSymmetryMk_surjective A g
  have hu := ((isNonsingularExponent_iff_rat_det_ne_zero A).mp hA).isUnit
  have hrow : ∑ j : ι, (A i j : ℚ) * rationalPhase A v j = v i := by
    change ((A.map (Nat.cast : ℕ → ℚ)) *ᵥ rationalPhase A v) i = v i
    rw [rationalPhase, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec, Function.comp_apply]
  have hterm : ∀ j : ι, A i j • expPhaseChar A j (expSymmetryMk A v) =
      QuotientAddGroup.mk ((A i j : ℚ) * rationalPhase A v j) := fun j ↦ by
    rw [expPhaseChar_mk, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
  simp_rw [hterm, ← QuotientAddGroup.mk_sum, hrow, AddCircle.coe_eq_zero_iff]
  exact ⟨v i, by simp⟩

private noncomputable def dualToSymmetryHom (A : Matrix ι ι ℕ) :
    (ι → ℤ) →+ (expSymmetryGroup A →+ AddCircle (1 : ℚ)) where
  toFun w := ∑ k : ι, w k • expPhaseChar A k
  map_zero' := by ext g; simp
  map_add' u v := by ext g; simp [add_smul, Finset.sum_add_distrib]

private lemma dualToSymmetryHom_apply_mk (A : Matrix ι ι ℕ) (w v : ι → ℤ) :
    dualToSymmetryHom A w (expSymmetryMk A v) =
      QuotientAddGroup.mk (∑ k : ι, (w k : ℚ) * rationalPhase A v k) := by
  change (∑ k : ι, w k • expPhaseChar A k) (expSymmetryMk A v) = _
  have hsum : ∀ s : Finset ι,
      (∑ k ∈ s, w k • expPhaseChar A k) (expSymmetryMk A v) =
        ∑ k ∈ s, (w k • expPhaseChar A k) (expSymmetryMk A v) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons _ _ _ ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl
  rw [hsum]
  have hterm : ∀ k : ι, (w k • expPhaseChar A k) (expSymmetryMk A v) =
      QuotientAddGroup.mk ((w k : ℚ) * rationalPhase A v k) := fun k ↦ by
    rw [AddMonoidHom.zsmul_apply, expPhaseChar_mk, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
  simp_rw [hterm, ← QuotientAddGroup.mk_sum]

private lemma range_transpose_le_ker_dualToSymmetryHom (A : Matrix ι ι ℕ) :
    (LinearMap.range (Aᵀ.map (Nat.cast : ℕ → ℤ)).mulVecLin).toAddSubgroup ≤
      (dualToSymmetryHom A).ker := by
  rintro _ ⟨u, rfl⟩
  rw [AddMonoidHom.mem_ker]; ext x; obtain ⟨v, rfl⟩ := expSymmetryMk_surjective A x
  change dualToSymmetryHom A ((Aᵀ.map (Nat.cast : ℕ → ℤ)).mulVecLin u) (expSymmetryMk A v) = 0
  by_cases hA : IsNonsingularExponent A
  · obtain ⟨m, hm⟩ := hA.exists_int_sum_mul_rationalPhase (v := v) (Or.inr ⟨u, rfl⟩)
    rw [dualToSymmetryHom_apply_mk, hm, AddCircle.coe_eq_zero_iff]; exact ⟨m, by simp⟩
  · rw [dualToSymmetryHom_apply_mk, rationalPhase_of_not_isNonsingularExponent hA]; simp

/-- The **Krawitz bilinear phase pairing**
$\langle [v], [w] \rangle_A = (w^{\mathsf{T}} A_{\mathbb{Q}}^{-1} v \bmod \mathbb{Z}) \in
\mathbb{Q}/\mathbb{Z}$. -/
noncomputable def krawitzPairing (A : Matrix ι ι ℕ) :
    expSymmetryGroup A →+ expSymmetryGroup Aᵀ →+ AddCircle (1 : ℚ) :=
  (QuotientAddGroup.lift (LinearMap.range (Aᵀ.map (Nat.cast : ℕ → ℤ)).mulVecLin).toAddSubgroup
    (dualToSymmetryHom A) (range_transpose_le_ker_dualToSymmetryHom A)).flip

/-- Value of `Matrix.krawitzPairing` on cosets $[v] \in G_A$ and $[w] \in G_{A^{\mathsf{T}}}$. -/
@[simp, grind =] theorem krawitzPairing_mk (A : Matrix ι ι ℕ) (v w : ι → ℤ) :
    krawitzPairing A (expSymmetryMk A v) (expSymmetryMk Aᵀ w) =
      QuotientAddGroup.mk (∑ k : ι, (w k : ℚ) * rationalPhase A v k) :=
  dualToSymmetryHom_apply_mk A w v

/-- Transpose symmetry: $\langle \gamma, g \rangle_{A^{\mathsf{T}}} = \langle g, \gamma \rangle_A$.
-/
theorem krawitzPairing_transpose (A : Matrix ι ι ℕ) (g : expSymmetryGroup A)
    (γ : expSymmetryGroup Aᵀ) :
    krawitzPairing Aᵀ γ g = krawitzPairing A g γ := by
  obtain ⟨v, rfl⟩ := expSymmetryMk_surjective A g
  obtain ⟨w, rfl⟩ := expSymmetryMk_surjective Aᵀ γ
  refine (krawitzPairing_mk Aᵀ w v).trans (Eq.trans ?_ (krawitzPairing_mk A v w).symm)
  congr 1; exact (rationalPhase_transpose_pairing Aᵀ v w).trans (by simp [mul_comm])

private lemma bijective_krawitzPairing_flip {A : Matrix ι ι ℕ} (hA : IsNonsingularExponent A) :
    Function.Bijective (krawitzPairing A).flip := by
  have hAt : IsNonsingularExponent Aᵀ := (isNonsingularExponent_transpose_iff A).mpr hA
  have hunitAt := ((isNonsingularExponent_iff_rat_det_ne_zero Aᵀ).mp hAt).isUnit
  have : Finite (expSymmetryGroup A) := hA.finite_expSymmetryGroup
  have : Finite (expSymmetryGroup Aᵀ) := hAt.finite_expSymmetryGroup
  have hker : (dualToSymmetryHom A).ker =
      (LinearMap.range (Aᵀ.map (Nat.cast : ℕ → ℤ)).mulVecLin).toAddSubgroup := by
    refine le_antisymm (fun w hw ↦ ?_) (range_transpose_le_ker_dualToSymmetryHom A)
    rw [AddMonoidHom.mem_ker] at hw
    have hj : ∀ j : ι, ∃ u : ℤ, (u : ℚ) = rationalPhase Aᵀ w j := fun j ↦ by
      have hval : dualToSymmetryHom A w (expSymmetryMk A (Pi.single j 1)) = 0 :=
        DFunLike.congr_fun hw (expSymmetryMk A (Pi.single j 1))
      rw [dualToSymmetryHom_apply_mk, rationalPhase_transpose_pairing,
        AddCircle.coe_eq_zero_iff] at hval
      obtain ⟨u, hu⟩ := hval; exact ⟨u, by simpa [Pi.single_apply] using hu⟩
    choose u hu using hj
    refine ⟨u, funext fun i ↦ ?_⟩
    have hmul : ((Aᵀ.map (Nat.cast : ℕ → ℚ)) *ᵥ rationalPhase Aᵀ w) i = w i := by
      rw [rationalPhase, mulVec_mulVec, mul_nonsing_inv _ hunitAt, one_mulVec, Function.comp_apply]
    have hcast : (((Aᵀ.map (Nat.cast : ℕ → ℤ)).mulVecLin u i : ℤ) : ℚ) = (w i : ℚ) := by
      rw [← hmul]
      simp only [mulVecLin_apply, mulVec, dotProduct, transpose_apply, map_apply, Int.cast_sum,
        Int.cast_mul, Int.cast_natCast]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hu j]
    exact_mod_cast hcast
  have hinj : Function.Injective (krawitzPairing A).flip := by
    rw [← AddMonoidHom.ker_eq_bot_iff]; ext γ
    obtain ⟨w, rfl⟩ := expSymmetryMk_surjective Aᵀ γ
    change dualToSymmetryHom A w = 0 ↔ expSymmetryMk Aᵀ w = 0
    rw [← AddMonoidHom.mem_ker, hker, Submodule.mem_toAddSubgroup, expSymmetryMk_eq_zero_iff]
  have hm : Aᵀ.map (Nat.cast : ℕ → ℤ) = (A.map (Nat.cast : ℕ → ℤ))ᵀ := rfl
  have hcard : Nat.card (expSymmetryGroup Aᵀ) =
      Nat.card (expSymmetryGroup A →+ AddCircle (1 : ℚ)) := by
    rw [hAt.card_expSymmetryGroup, hm, det_transpose, ← hA.card_expSymmetryGroup]
    exact (TauCeti.natCard_characterModule (expSymmetryGroup A)).symm
  have : Finite (expSymmetryGroup A →+ AddCircle (1 : ℚ)) :=
    inferInstanceAs (Finite (CharacterModule (expSymmetryGroup A)))
  exact (Nat.bijective_iff_injective_and_card (krawitzPairing A).flip).mpr ⟨hinj, hcard⟩

/-- **Krawitz Pontryagin duality isomorphism**:
$G_{A^{\mathsf{T}}} \simeq_+ \mathrm{Hom}_{\mathbb{Z}}(G_A, \mathbb{Q}/\mathbb{Z})$. -/
noncomputable def krawitzDualEquiv {A : Matrix ι ι ℕ} (hA : IsNonsingularExponent A) :
    expSymmetryGroup Aᵀ ≃+ (expSymmetryGroup A →+ AddCircle (1 : ℚ)) :=
  AddEquiv.ofBijective (krawitzPairing A).flip (bijective_krawitzPairing_flip hA)

/-- Evaluation of `Matrix.krawitzDualEquiv` recovers `Matrix.krawitzPairing` with swapped
arguments. -/
@[simp, grind =] theorem krawitzDualEquiv_apply {A : Matrix ι ι ℕ} (hA : IsNonsingularExponent A)
    (γ : expSymmetryGroup Aᵀ) (g : expSymmetryGroup A) :
    krawitzDualEquiv hA γ g = krawitzPairing A g γ := by rfl

/-- Pairing against `(Matrix.krawitzDualEquiv hA).symm ψ` evaluates the character $\psi$. -/
@[simp, grind =] theorem krawitzPairing_krawitzDualEquiv_symm {A : Matrix ι ι ℕ}
    (hA : IsNonsingularExponent A) (ψ : expSymmetryGroup A →+ AddCircle (1 : ℚ))
    (g : expSymmetryGroup A) : krawitzPairing A g ((krawitzDualEquiv hA).symm ψ) = ψ g :=
  DFunLike.congr_fun ((krawitzDualEquiv hA).apply_symm_apply ψ) g

/-- The **Gorenstein age** $\mathrm{age}_A(g) = \sum_{k \in \iota} \{\phi_A(v)_k\} \in \mathbb{Q}$
of $g = [v] \in G_A$. -/
noncomputable def gorensteinAge (A : Matrix ι ι ℕ) (g : expSymmetryGroup A) : ℚ :=
  ∑ k : ι, Int.fract (rationalPhase A (Function.surjInv (expSymmetryMk_surjective A) g) k)

/-- Definitional formula for `Matrix.gorensteinAge` via a chosen coset representative. -/
theorem gorensteinAge_def (A : Matrix ι ι ℕ) (g : expSymmetryGroup A) : gorensteinAge A g =
      ∑ k : ι, Int.fract (rationalPhase A (Function.surjInv (expSymmetryMk_surjective A) g) k) :=
  by rfl

/-- Representative-independent formula for `Matrix.gorensteinAge` on $[v] \in G_A$ when $A$ is
non-singular. -/
theorem IsNonsingularExponent.gorensteinAge_mk {A : Matrix ι ι ℕ}
    (hA : IsNonsingularExponent A) (v : ι → ℤ) :
    gorensteinAge A (expSymmetryMk A v) = ∑ k : ι, Int.fract (rationalPhase A v k) := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have heq := Function.surjInv_eq (expSymmetryMk_surjective A) (expSymmetryMk A v)
  rw [← sub_eq_zero, ← map_sub, expSymmetryMk_eq_zero_iff] at heq
  obtain ⟨w, hw⟩ := heq
  have h2 : rationalPhase A
      (Function.surjInv (expSymmetryMk_surjective A) (expSymmetryMk A v) - v) k = (w k : ℚ) := by
    rw [← hw, hA.rationalPhase_mulVec, Function.comp_apply]
  have hsub : rationalPhase A (Function.surjInv (expSymmetryMk_surjective A) (expSymmetryMk A v)) k
      = (w k : ℚ) + rationalPhase A v k := by
    rw [← h2, rationalPhase_sub, Pi.sub_apply, sub_add_cancel]
  rw [hsub, Int.fract_intCast_add]

/-- The Gorenstein age of the identity element $0 \in G_A$ is $0$. -/
@[simp, grind =] theorem gorensteinAge_zero (A : Matrix ι ι ℕ) : gorensteinAge A 0 = 0 := by
  by_cases hA : IsNonsingularExponent A
  · rw [← map_zero (expSymmetryMk A), hA.gorensteinAge_mk]; simp
  · rw [gorensteinAge, rationalPhase_of_not_isNonsingularExponent hA]; simp

/-- Non-negativity of the Gorenstein age: $0 \le \mathrm{age}_A(g)$. -/
theorem gorensteinAge_nonneg (A : Matrix ι ι ℕ) (g : expSymmetryGroup A) :
    0 ≤ gorensteinAge A g := Finset.sum_nonneg fun _ _ ↦ Int.fract_nonneg _

/-- Unconditional upper bound $\mathrm{age}_A(g) \le |\iota|$ for any finite index set $\iota$. -/
theorem gorensteinAge_le_card (A : Matrix ι ι ℕ) (g : expSymmetryGroup A) :
    gorensteinAge A g ≤ Fintype.card ι := by
  simpa [gorensteinAge] using Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun k _ ↦
    (Int.fract_lt_one
      (rationalPhase A (Function.surjInv (expSymmetryMk_surjective A) g) k)).le

/-- Strict upper bound $\mathrm{age}_A(g) < |\iota|$ on any nonempty finite index set $\iota$. -/
theorem gorensteinAge_lt_card [Nonempty ι] (A : Matrix ι ι ℕ) (g : expSymmetryGroup A) :
    gorensteinAge A g < Fintype.card ι := by
  simpa [gorensteinAge] using Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦
    Int.fract_lt_one (rationalPhase A (Function.surjInv (expSymmetryMk_surjective A) g) k)

/-- **SL integrality criterion**: for non-singular $A$, $\mathrm{age}_A(g) \in \mathbb{Z}$ iff
$\sum_{k \in \iota} \chi_{A, k}(g) = 0$ in $\mathbb{Q}/\mathbb{Z}$. -/
theorem isInt_gorensteinAge_iff_sum_expPhaseChar_eq_zero {A : Matrix ι ι ℕ}
    (hA : IsNonsingularExponent A) (g : expSymmetryGroup A) :
    (∃ m : ℤ, gorensteinAge A g = m) ↔ ∑ k : ι, expPhaseChar A k g = 0 := by
  obtain ⟨v, rfl⟩ := expSymmetryMk_surjective A g
  rw [hA.gorensteinAge_mk]
  simp only [expPhaseChar_mk, ← QuotientAddGroup.mk_sum, AddCircle.coe_eq_zero_iff, zsmul_one]
  have hdiff : (∑ k : ι, rationalPhase A v k) - ∑ k : ι, Int.fract (rationalPhase A v k) =
      ∑ k : ι, (⌊rationalPhase A v k⌋ : ℚ) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by rw [Int.fract]; ring
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨m + ∑ k : ι, ⌊rationalPhase A v k⌋, ?_⟩,
    fun ⟨n, hn⟩ ↦ ⟨n - ∑ k : ι, ⌊rationalPhase A v k⌋, ?_⟩⟩
  · rw [Int.cast_add, Int.cast_sum]; linarith
  · rw [Int.cast_sub, Int.cast_sum]; linarith

/-- The fixed-coordinate finset $\mathrm{Fix}_A(g) = \{k \in \iota : \chi_{A, k}(g) = 0\}$. -/
noncomputable def fixedCoordFinset (A : Matrix ι ι ℕ) (g : expSymmetryGroup A) : Finset ι := by
  classical exact Finset.univ.filter fun k ↦ expPhaseChar A k g = 0

/-- Membership characterization of `Matrix.fixedCoordFinset`: $k \in \mathrm{Fix}_A(g)$ iff
$\chi_{A, k}(g) = 0$. -/
@[simp, grind =] theorem mem_fixedCoordFinset_iff (A : Matrix ι ι ℕ) (g : expSymmetryGroup A)
    (k : ι) : k ∈ fixedCoordFinset A g ↔ expPhaseChar A k g = 0 := by
  classical simp [fixedCoordFinset]

/-- Every coordinate is fixed by the identity element $0 \in G_A$: $\mathrm{Fix}_A(0) = \iota$. -/
@[simp, grind =] theorem fixedCoordFinset_zero (A : Matrix ι ι ℕ) :
    fixedCoordFinset A 0 = Finset.univ := by ext k; simp

/-- **Reciprocal age identity**: for non-singular $A$,
$\mathrm{age}_A(g) + \mathrm{age}_A(-g) = |\iota| - |\mathrm{Fix}_A(g)|$. -/
theorem gorensteinAge_add_gorensteinAge_neg {A : Matrix ι ι ℕ}
    (hA : IsNonsingularExponent A) (g : expSymmetryGroup A) :
    gorensteinAge A g + gorensteinAge A (-g) =
      (Fintype.card ι : ℚ) - ((fixedCoordFinset A g).card : ℚ) := by
  obtain ⟨v, rfl⟩ := expSymmetryMk_surjective A g
  rw [← map_neg, hA.gorensteinAge_mk, hA.gorensteinAge_mk, ← Finset.sum_add_distrib]
  let F := fixedCoordFinset A (expSymmetryMk A v)
  have hmem : ∀ k : ι, k ∈ F ↔ Int.fract (rationalPhase A v k) = 0 := fun k ↦ by
    rw [mem_fixedCoordFinset_iff, expPhaseChar_mk, AddCircle.coe_eq_zero_iff, Int.fract_eq_zero_iff]
    simp
  have hterm : ∀ k : ι, Int.fract (rationalPhase A v k) + Int.fract (rationalPhase A (-v) k) =
      if k ∈ F then 0 else 1 := fun k ↦ by
    rw [rationalPhase_neg, Pi.neg_apply]; split_ifs with hk
    · obtain ⟨n, hn⟩ := Int.fract_eq_zero_iff.mp ((hmem k).mp hk); rw [← hn]; simp
    · rw [Int.fract_neg fun h ↦ hk ((hmem k).mpr h)]; ring
  simp_rw [hterm]
  have hpart : (∑ k : ι, (if k ∈ F then (0 : ℚ) else 1)) + (F.card : ℚ) = Fintype.card ι := by
    have h1 : (F.card : ℚ) = ∑ k : ι, if k ∈ F then (1 : ℚ) else 0 := by
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [h1, ← Finset.sum_add_distrib]
    have h2 : ∀ k : ι, (if k ∈ F then (0 : ℚ) else 1) + (if k ∈ F then 1 else 0) = 1 :=
      fun _ ↦ by split_ifs <;> ring
    simp_rw [h2]; simp
  linarith

end KrawitzSymmetryAndDuality

section ConcreteWitnesses

/-- The $2 \times 2$ Brieskorn--Pham cusp exponent matrix $\mathrm{diag}(2, 3)$
($W = X_0^2 + X_1^3$). -/
def brieskorn23Matrix : Matrix (Fin 2) (Fin 2) ℕ := diagonal fun i ↦ if i = 0 then 2 else 3

/-- Definitional formula for `Matrix.brieskorn23Matrix`. -/
theorem brieskorn23Matrix_def :
    brieskorn23Matrix = diagonal fun i : Fin 2 ↦ if i = 0 then 2 else 3 := by rfl

/-- The $3 \times 3$ Fermat cubic exponent matrix $3 I_3$ ($W = X_0^3 + X_1^3 + X_2^3$). -/
def fermatCubicMatrix3 : Matrix (Fin 3) (Fin 3) ℕ := diagonal fun _ ↦ 3

/-- Definitional formula for `Matrix.fermatCubicMatrix3`. -/
theorem fermatCubicMatrix3_def :
    fermatCubicMatrix3 = diagonal fun _ : Fin 3 ↦ 3 := by rfl

/-- Positive witness: `Matrix.fermatCubicMatrix3` is strict Calabi--Yau (hence integral
Calabi--Yau) with positive rational weights and central charge $1$. -/
theorem isStrictCalabiYau_fermatCubicMatrix3 : IsStrictCalabiYauExponent fermatCubicMatrix3 ∧
      IsIntegralCalabiYauExponent fermatCubicMatrix3 ∧
      HasPositiveRationalWeights fermatCubicMatrix3 ∧
      singularityCentralCharge fermatCubicMatrix3 = 1 := by
  have ha : ∀ _ : Fin 3, (3 : ℕ) ≠ 0 := fun _ ↦ by decide
  have hns : IsNonsingularExponent fermatCubicMatrix3 :=
    (isNonsingularExponent_diagonal_iff _).mpr ha
  have hcy : IsStrictCalabiYauExponent fermatCubicMatrix3 :=
    ⟨hns, by simp_rw [fermatCubicMatrix3, rationalWeight_diagonal ha]; norm_num⟩
  refine ⟨hcy, hcy.isIntegralCalabiYauExponent, ⟨hns, fun j ↦ ?_⟩, ?_⟩
  · rw [fermatCubicMatrix3, rationalWeight_diagonal ha]; norm_num
  · simp_rw [fermatCubicMatrix3, singularityCentralCharge_def, rationalWeight_diagonal ha]; norm_num

/-- Non-vacuity and non-tautology witnesses on `Matrix (Fin 2) (Fin 2) ℕ`: `brieskorn23Matrix` is
non-singular with positive rational weights, $|G_A| = 6$, $\hat{c}(A) = 1/3$,
$\mathrm{age}_A(j_A) = 5/6$, and $\tau(W_A) = \mu(W_A)$ over $\mathbb{Q}$, while failing both
strict and integral Calabi--Yau, whereas `0` fails non-singularity and
$\begin{pmatrix} 1 & 2 \\ 0 & 1 \end{pmatrix}$ is non-singular without positive rational weights. -/
theorem brieskorn23_and_negative_exponent_witnesses : HasPositiveRationalWeights brieskorn23Matrix ∧
      ¬ IsIntegralCalabiYauExponent brieskorn23Matrix ∧
      ¬ IsStrictCalabiYauExponent brieskorn23Matrix ∧
      Nat.card (expSymmetryGroup brieskorn23Matrix) = 6 ∧
      singularityCentralCharge brieskorn23Matrix = 1 / 3 ∧
      gorensteinAge brieskorn23Matrix (gorensteinGradingElem brieskorn23Matrix) = 5 / 6 ∧
      MvPolynomial.tjurinaNumber (MvPolynomial.invertiblePoly ℚ brieskorn23Matrix) =
        MvPolynomial.milnorNumber (MvPolynomial.invertiblePoly ℚ brieskorn23Matrix) ∧
      ¬ IsNonsingularExponent (0 : Matrix (Fin 2) (Fin 2) ℕ) ∧
      ¬ HasPositiveRationalWeights (0 : Matrix (Fin 2) (Fin 2) ℕ) ∧
      (∃ B : Matrix (Fin 2) (Fin 2) ℕ,
        IsNonsingularExponent B ∧ ¬ HasPositiveRationalWeights B) := by
  have ha : ∀ i : Fin 2, (if i = 0 then 2 else 3) ≠ 0 := fun i ↦ by fin_cases i <;> decide
  have hns : IsNonsingularExponent brieskorn23Matrix :=
    (isNonsingularExponent_diagonal_iff _).mpr ha
  have hpos : HasPositiveRationalWeights brieskorn23Matrix := ⟨hns, fun j ↦ by
    rw [brieskorn23Matrix, rationalWeight_diagonal ha]; fin_cases j <;> norm_num⟩
  have hnot_int : ¬ IsIntegralCalabiYauExponent brieskorn23Matrix := by
    rintro ⟨_, k, hk⟩
    simp_rw [brieskorn23Matrix, rationalWeight_diagonal ha, Fin.sum_univ_two] at hk
    have hk6 : (5 : ℤ) = 6 * k := by exact_mod_cast (by norm_num at hk; linarith : (5 : ℚ) = 6 * k)
    omega
  let B : Matrix (Fin 2) (Fin 2) ℕ :=
    of fun i j ↦ if i = 0 then (if j = 0 then 1 else 2) else (if j = 0 then 0 else 1)
  have hBns : IsNonsingularExponent B := by rw [isNonsingularExponent_iff]; decide
  have hBq : rationalWeight B = fun j ↦ if j = 0 then -1 else 1 :=
    (hBns.eq_rationalWeight_of_sum_mul_eq_one (q := fun j ↦ if j = 0 then -1 else 1) fun i ↦ by
      fin_cases i <;> norm_num [B, Fin.sum_univ_two]).symm
  refine ⟨hpos, hnot_int, fun h ↦ hnot_int h.isIntegralCalabiYauExponent,
    by rw [hns.card_expSymmetryGroup]; decide, ?_, ?_,
    MvPolynomial.tjurinaNumber_invertiblePoly_eq_milnorNumber (by decide),
    by rw [isNonsingularExponent_iff]; decide,
    fun h ↦ (by rw [isNonsingularExponent_iff]; decide :
      ¬ IsNonsingularExponent (0 : Matrix (Fin 2) (Fin 2) ℕ)) h.1,
    ⟨B, hBns, fun hBp ↦ by have h0 := hBp.2 0; rw [hBq] at h0; norm_num at h0⟩⟩
  · simp_rw [brieskorn23Matrix, singularityCentralCharge_def, rationalWeight_diagonal ha,
      Fin.sum_univ_two]; norm_num
  · rw [gorensteinGradingElem_def, hns.gorensteinAge_mk, rationalPhase_one]
    simp_rw [brieskorn23Matrix, rationalWeight_diagonal ha, Fin.sum_univ_two]; norm_num

/-- Empty-index-set boundary witness on `Fin 0`: `HasPositiveRationalWeights` holds vacuously while
`gorensteinAge = 0 = Fintype.card (Fin 0)` and `Finset.univ.gcd (clearedWeight 0) = 0 ≠ 1`. -/
theorem empty_index_age_and_gcd_boundary :
    HasPositiveRationalWeights (0 : Matrix (Fin 0) (Fin 0) ℕ) ∧
      ¬ gorensteinAge (0 : Matrix (Fin 0) (Fin 0) ℕ) 0 < Fintype.card (Fin 0) ∧
      (Finset.univ : Finset (Fin 0)).gcd (clearedWeight (0 : Matrix (Fin 0) (Fin 0) ℕ)) = 0 :=
  ⟨⟨by rw [isNonsingularExponent_iff]; simp [det_isEmpty], fun j ↦ Fin.elim0 j⟩, by simp, by simp⟩

end ConcreteWitnesses

end Matrix
