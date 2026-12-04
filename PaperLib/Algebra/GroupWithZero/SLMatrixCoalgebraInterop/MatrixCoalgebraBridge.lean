module

public import PaperLib.Algebra.Coalgebra.MatrixDividedPower
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Borel.Basic

/-!
# Bridge Between Matrix Coalgebras, Divided Power Coalgebras, and `SLₙ` Coordinate Hopf Algebras

This module builds the canonical coalgebraic and convolution-dual bridges connecting the matrix
coalgebra `Coalgebra.MatrixCoalgebra (Fin n) R` and divided power coalgebra
`Coalgebra.DividedPower R` with the coordinate Hopf algebras of `GLₙ`, `SLₙ`, the upper-triangular
subgroup of `SLₙ`, and the standard Borel subgroup `B₂ ⊂ SL₂`. All results hold under standard
Lean axioms.

## Main declarations

1. **Coalgebra morphisms into coordinate Hopf algebras**:
   - `Algebra.SLHopfBicrossedInterop.matrixCoalgebraToGLCoordinate`:
     canonical coalgebra homomorphism `M_n^c(R) →ₗc[R] O(GLₙ)` sending $e_{i, j} \mapsto X_{i, j}$.
   - `Algebra.SLHopfBicrossedInterop.matrixCoalgebraToSLCoordinate`:
     canonical coalgebra homomorphism `M_n^c(R) →ₗc[R] O(SLₙ)`, with
     `matrixCoalgebra_toSLCoordinate_counit_simp` identifying its counit with `Matrix.trace`.
   - `Algebra.SLHopfBicrossedInterop.matrixCoalgebraToSLUpperTriangularCoordinate` and
     `Algebra.SLHopfBicrossedInterop.matrixCoalgebraToSLBorelCoordinate`:
     canonical coalgebra homomorphisms into the upper-triangular and `SL₂` Borel coordinate Hopf
     algebras, annihilating strictly lower-triangular matrix units.
2. **Convolution-dual matrix pairings and the `SLₙ` determinant identity**:
   - `Algebra.SLHopfBicrossedInterop.slPointToMatrixConvDual` and
     `Algebra.SLHopfBicrossedInterop.slMatrixCoalgebraGroupToConvDual`:
     multiplicative monoid homomorphisms from `O(SLₙ)`-points and `SL(n, R)` into
     `TauCeti.ConvolutionDual R (MatrixCoalgebra (Fin n) R)`, compatible with
     `Coalgebra.MatrixCoalgebra.convDualAlgEquiv` and `TauCeti.SpecialLinear.pointsMulEquiv`.
   - `Algebra.SLHopfBicrossedInterop.matrixCoalgebra_stdBasis_slCoordinate_det` and
     `Algebra.SLHopfBicrossedInterop.matrixCoalgebra_stdBasis_slDetPairing`:
     the determinant-one identity both in `O(SLₙ)` and on arbitrary `A`-points.
   - `Algebra.SLHopfBicrossedInterop.slBorelPointToMatrixConvDual`:
     Borel convolution-dual pairing with vanishing `(1, 0)`-entry and determinant `1`.
3. **Upper-triangular subcoalgebra and matrix-to-divided-power bridge**:
   - `Algebra.SLHopfBicrossedInterop.upperTriangularSubcoalgebraCarrier` and
     `Algebra.SLHopfBicrossedInterop.upperTriangularSubcoalgebraCarrier_not_comul_closed`:
     the upper-triangular submodule of `M_n^c(R)` together with the proof that for `n ≥ 2` and
     nontrivial `R` it is not closed under comultiplication in `M_n^c(R)`.
   - `Algebra.SLHopfBicrossedInterop.matrixCoalgebraStrictlyLowerCoideal`:
     the strictly lower-triangular coideal of `M_n^c(R)` annihilated by both the upper-triangular
     coordinate map and the divided-power map.
   - `Algebra.SLHopfBicrossedInterop.upperTriangularSubcoalgebra`:
     the genuine upper-triangular subcoalgebra inside the coordinate Hopf algebra of the
     upper-triangular subgroup of `SLₙ` (in particular inside `O(B₂)` for `n = 2`), with exact
     comultiplication $\Delta(u_{i, j}) = \sum_{i \le k \le j} u_{i, k} \otimes u_{k, j}$,
     together with injectivity of `matrixCoalgebraToSLBorelCoordinate` on the upper-triangular
     submodule over any commutative ring `R`.
   - `Algebra.SLHopfBicrossedInterop.matrixCoalgebraToDividedPower` and
     `Algebra.SLHopfBicrossedInterop.dividedPowerToToeplitzAlgHom`:
     the Toeplitz coalgebra homomorphism `M_n^c(R) →ₗc[R] Γ_R(x)` onto `truncSubcoalgebra R (n - 1)`
     whose convolution dual maps a power series $F \in R[[X]]$ to the upper-triangular Toeplitz
     matrix $(i, j) \mapsto [i \le j]\, \mathrm{coeff}_{j - i}(F)$, matching unipotent transvections
     in `SL2Borel` on $1 + b X$ (in particular $1 + X \mapsto \begin{pmatrix} 1 & 1 \\ 0 & 1
     \end{pmatrix} \in B_2(\mathbb{Z})$).
-/

public section

open scoped TensorProduct
open Coalgebra

namespace Algebra.SLHopfBicrossedInterop

universe u w

/-! ### Section 1: Canonical Coalgebra Morphisms into `O(GLₙ)`, `O(SLₙ)`, and `O(B₂)` -/

section CoordinateMorphisms

variable (R : Type u) [CommRing R]

private lemma genericMatrix_counit (n : ℕ) (i j : Fin n) :
    Coalgebra.counit (R := R) (A := TauCeti.GeneralLinear.coordinateHopfAlgebra R n)
      (TauCeti.GeneralLinear.genericMatrix R n i j) = if i = j then 1 else 0 := by
  rw [TauCeti.GeneralLinear.genericMatrix_apply,
    TauCeti.GeneralLinear.coordinateHopfAlgebra_counit_X]

private lemma genericMatrix_comul (n : ℕ) (i j : Fin n) :
    Coalgebra.comul (R := R) (A := TauCeti.GeneralLinear.coordinateHopfAlgebra R n)
      (TauCeti.GeneralLinear.genericMatrix R n i j) =
      ∑ k : Fin n,
        TauCeti.GeneralLinear.genericMatrix R n i k ⊗ₜ[R]
          TauCeti.GeneralLinear.genericMatrix R n k j := by
  rw [TauCeti.GeneralLinear.genericMatrix_apply,
    TauCeti.GeneralLinear.coordinateHopfAlgebra_comul_X]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [TauCeti.GeneralLinear.genericMatrix_apply, TauCeti.GeneralLinear.genericMatrix_apply]

private lemma sum_stdBasis_genericMatrix (n : ℕ) (i j : Fin n) :
    (∑ i' : Fin n, ∑ j' : Fin n,
      (MatrixCoalgebra.stdBasis R i j).toMatrix i' j' •
        TauCeti.GeneralLinear.genericMatrix R n i' j') =
      TauCeti.GeneralLinear.genericMatrix R n i j := by
  simp only [MatrixCoalgebra.toMatrix_stdBasis, Matrix.single_apply, ite_smul, one_smul,
    zero_smul]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j] <;>
      [simp; (intro j' _ hj'; simp [hj'.symm]); (intro hj; exact absurd (Finset.mem_univ j) hj)]
  · intro i' _ hi'
    exact Finset.sum_eq_zero fun j' _ ↦ by simp [hi'.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Canonical `R`-coalgebra homomorphism from the matrix coalgebra `MatrixCoalgebra (Fin n) R` into
the coordinate Hopf algebra `O(GLₙ)` sending $A \mapsto \sum_{i, j} A_{i, j} X_{i, j}$. -/
noncomputable def matrixCoalgebraToGLCoordinate (n : ℕ) :
    MatrixCoalgebra (Fin n) R →ₗc[R] TauCeti.GeneralLinear.coordinateHopfAlgebra R n where
  toLinearMap :=
    { toFun := fun A ↦ ∑ i : Fin n, ∑ j : Fin n,
        A.toMatrix i j • TauCeti.GeneralLinear.genericMatrix R n i j
      map_add' := fun A B ↦ by
        simp only [MatrixCoalgebra.add_toMatrix, Matrix.add_apply, add_smul,
          Finset.sum_add_distrib]
      map_smul' := fun r A ↦ by
        simp only [MatrixCoalgebra.smul_toMatrix, Matrix.smul_apply, smul_eq_mul, mul_smul,
          RingHom.id_apply, Finset.smul_sum] }
  counit_comp := MatrixCoalgebra.linearMap_ext fun i j ↦ by
    change Coalgebra.counit (R := R) (A := TauCeti.GeneralLinear.coordinateHopfAlgebra R n)
      (∑ i' : Fin n, ∑ j' : Fin n,
        (MatrixCoalgebra.stdBasis R i j).toMatrix i' j' •
          TauCeti.GeneralLinear.genericMatrix R n i' j') =
      Coalgebra.counit (R := R) (MatrixCoalgebra.stdBasis R i j)
    rw [sum_stdBasis_genericMatrix, genericMatrix_counit, MatrixCoalgebra.counit_stdBasis]
  map_comp_comul := MatrixCoalgebra.linearMap_ext fun i j ↦ by
    change _root_.TensorProduct.map _ _
      (Coalgebra.comul (R := R) (MatrixCoalgebra.stdBasis R i j)) =
      Coalgebra.comul (R := R) (A := TauCeti.GeneralLinear.coordinateHopfAlgebra R n)
        (∑ i' : Fin n, ∑ j' : Fin n,
          (MatrixCoalgebra.stdBasis R i j).toMatrix i' j' •
            TauCeti.GeneralLinear.genericMatrix R n i' j')
    rw [sum_stdBasis_genericMatrix, genericMatrix_comul, MatrixCoalgebra.comul_stdBasis, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [_root_.TensorProduct.map_tmul]
    change (∑ i' : Fin n, ∑ j' : Fin n,
        (MatrixCoalgebra.stdBasis R i k).toMatrix i' j' •
          TauCeti.GeneralLinear.genericMatrix R n i' j') ⊗ₜ[R]
      (∑ i' : Fin n, ∑ j' : Fin n,
        (MatrixCoalgebra.stdBasis R k j).toMatrix i' j' •
          TauCeti.GeneralLinear.genericMatrix R n i' j') = _
    rw [sum_stdBasis_genericMatrix, sum_stdBasis_genericMatrix]

/-- Definitional formula for `matrixCoalgebraToGLCoordinate`. -/
theorem matrixCoalgebraToGLCoordinate_def (n : ℕ) (A : MatrixCoalgebra (Fin n) R) :
    matrixCoalgebraToGLCoordinate R n A =
      ∑ i : Fin n, ∑ j : Fin n,
        A.toMatrix i j • TauCeti.GeneralLinear.genericMatrix R n i j := (rfl)

/-- `matrixCoalgebraToGLCoordinate` sends the matrix unit `stdBasis R i j` to `genericMatrix`. -/
@[simp]
theorem matrixCoalgebraToGLCoordinate_stdBasis (n : ℕ) (i j : Fin n) :
    matrixCoalgebraToGLCoordinate R n (MatrixCoalgebra.stdBasis R i j) =
      TauCeti.GeneralLinear.genericMatrix R n i j :=
  sum_stdBasis_genericMatrix R n i j

/-- `matrixCoalgebraToGLCoordinate` sends `ofMatrix (Fin n) R M` to the `M`-weighted sum of
generic matrix entries. -/
theorem matrixCoalgebraToGLCoordinate_ofMatrix (n : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    matrixCoalgebraToGLCoordinate R n (MatrixCoalgebra.ofMatrix (Fin n) R M) =
      ∑ i : Fin n, ∑ j : Fin n, M i j • TauCeti.GeneralLinear.genericMatrix R n i j := by
  rw [matrixCoalgebraToGLCoordinate_def]
  simp only [MatrixCoalgebra.toMatrix_ofMatrix]

/-- `matrixCoalgebraToGLCoordinate` evaluates on the standard basis pair `p = (i, j)` to
`genericMatrix R n p.1 p.2`. -/
theorem matrixCoalgebraToGLCoordinate_basis (n : ℕ) (p : Fin n × Fin n) :
    matrixCoalgebraToGLCoordinate R n (MatrixCoalgebra.basis (Fin n) R p) =
      TauCeti.GeneralLinear.genericMatrix R n p.1 p.2 := by
  rw [MatrixCoalgebra.basis_apply, matrixCoalgebraToGLCoordinate_stdBasis]

/-- Applying the counit of `O(GLₙ)` after `matrixCoalgebraToGLCoordinate` recovers the matrix
trace. -/
theorem matrixCoalgebraToGLCoordinate_counit (n : ℕ) (A : MatrixCoalgebra (Fin n) R) :
    Coalgebra.counit (R := R) (matrixCoalgebraToGLCoordinate R n A) = Matrix.trace A.toMatrix := by
  rw [← MatrixCoalgebra.counit_apply]
  exact LinearMap.congr_fun (matrixCoalgebraToGLCoordinate R n).counit_comp A

/-- Comultiplication of the image of a matrix unit under `matrixCoalgebraToGLCoordinate`. -/
theorem matrixCoalgebraToGLCoordinate_comul_stdBasis (n : ℕ) (i j : Fin n) :
    Coalgebra.comul (R := R)
      (matrixCoalgebraToGLCoordinate R n (MatrixCoalgebra.stdBasis R i j)) =
      ∑ k : Fin n,
        matrixCoalgebraToGLCoordinate R n (MatrixCoalgebra.stdBasis R i k) ⊗ₜ[R]
          matrixCoalgebraToGLCoordinate R n (MatrixCoalgebra.stdBasis R k j) := by
  simp only [matrixCoalgebraToGLCoordinate_stdBasis, genericMatrix_comul]

/-- Comultiplication of the image of `ofMatrix (Fin n) R M` under
`matrixCoalgebraToGLCoordinate`. -/
theorem matrixCoalgebraToGLCoordinate_comul_ofMatrix (n : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    Coalgebra.comul (R := R)
      (matrixCoalgebraToGLCoordinate R n (MatrixCoalgebra.ofMatrix (Fin n) R M)) =
      ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
        M i j •
          (matrixCoalgebraToGLCoordinate R n (MatrixCoalgebra.stdBasis R i k) ⊗ₜ[R]
            matrixCoalgebraToGLCoordinate R n (MatrixCoalgebra.stdBasis R k j)) := by
  have h :
      _root_.TensorProduct.map (matrixCoalgebraToGLCoordinate R n).toLinearMap
        (matrixCoalgebraToGLCoordinate R n).toLinearMap
        (Coalgebra.comul (R := R) (MatrixCoalgebra.ofMatrix (Fin n) R M)) =
      Coalgebra.comul (R := R)
        (matrixCoalgebraToGLCoordinate R n (MatrixCoalgebra.ofMatrix (Fin n) R M)) :=
    LinearMap.congr_fun (matrixCoalgebraToGLCoordinate R n).map_comp_comul
      (MatrixCoalgebra.ofMatrix (Fin n) R M)
  rw [← h, MatrixCoalgebra.comul_ofMatrix]
  simp only [map_sum, map_smul, _root_.TensorProduct.map_tmul]
  rfl

/-- Canonical `R`-coalgebra homomorphism from `MatrixCoalgebra (Fin n) R` into the special-linear
coordinate Hopf algebra `O(SLₙ)`. -/
noncomputable def matrixCoalgebraToSLCoordinate (n : ℕ) :
    MatrixCoalgebra (Fin n) R →ₗc[R] TauCeti.SpecialLinear.coordinateHopfAlgebra R n :=
  (TauCeti.SpecialLinear.coordinateMap R n).hom.toCoalgHom.comp
    (matrixCoalgebraToGLCoordinate R n)

/-- Definitional factorization of `matrixCoalgebraToSLCoordinate`. -/
theorem matrixCoalgebraToSLCoordinate_def (n : ℕ) :
    matrixCoalgebraToSLCoordinate R n =
      (TauCeti.SpecialLinear.coordinateMap R n).hom.toCoalgHom.comp
        (matrixCoalgebraToGLCoordinate R n) := (rfl)

/-- Pointwise evaluation formula for `matrixCoalgebraToSLCoordinate`. -/
theorem matrixCoalgebraToSLCoordinate_apply (n : ℕ) (A : MatrixCoalgebra (Fin n) R) :
    matrixCoalgebraToSLCoordinate R n A =
      (TauCeti.SpecialLinear.coordinateMap R n).hom (matrixCoalgebraToGLCoordinate R n A) := (rfl)

/-- `matrixCoalgebraToSLCoordinate` sends the matrix unit `stdBasis R i j` to the `(i, j)`-entry of
the generic determinant-one matrix in `O(SLₙ)`. -/
@[simp]
theorem matrixCoalgebraToSLCoordinate_stdBasis (n : ℕ) (i j : Fin n) :
    matrixCoalgebraToSLCoordinate R n (MatrixCoalgebra.stdBasis R i j) =
      (TauCeti.SpecialLinear.coordinateMap R n).hom
        (TauCeti.GeneralLinear.genericMatrix R n i j) := by
  rw [matrixCoalgebraToSLCoordinate_apply, matrixCoalgebraToGLCoordinate_stdBasis]

/-- `matrixCoalgebraToSLCoordinate` evaluates on `ofMatrix (Fin n) R M` as the `M`-weighted sum of
generic `SLₙ` coordinate entries. -/
theorem matrixCoalgebraToSLCoordinate_ofMatrix (n : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    matrixCoalgebraToSLCoordinate R n (MatrixCoalgebra.ofMatrix (Fin n) R M) =
      ∑ i : Fin n, ∑ j : Fin n,
        M i j •
          (TauCeti.SpecialLinear.coordinateMap R n).hom
            (TauCeti.GeneralLinear.genericMatrix R n i j) := by
  rw [matrixCoalgebraToSLCoordinate_apply, matrixCoalgebraToGLCoordinate_ofMatrix, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul]

/-- `matrixCoalgebraToSLCoordinate` evaluates on the standard basis pair `p = (i, j)`. -/
theorem matrixCoalgebraToSLCoordinate_basis (n : ℕ) (p : Fin n × Fin n) :
    matrixCoalgebraToSLCoordinate R n (MatrixCoalgebra.basis (Fin n) R p) =
      (TauCeti.SpecialLinear.coordinateMap R n).hom
        (TauCeti.GeneralLinear.genericMatrix R n p.1 p.2) := by
  rw [MatrixCoalgebra.basis_apply, matrixCoalgebraToSLCoordinate_stdBasis]

/-- Applying the counit of `O(SLₙ)` to `matrixCoalgebraToSLCoordinate R n A` yields the matrix
trace `Matrix.trace A.toMatrix`. -/
theorem matrixCoalgebra_toSLCoordinate_counit_simp (n : ℕ) (A : MatrixCoalgebra (Fin n) R) :
    Coalgebra.counit (R := R) (matrixCoalgebraToSLCoordinate R n A) = Matrix.trace A.toMatrix := by
  rw [← MatrixCoalgebra.counit_apply]
  exact LinearMap.congr_fun (matrixCoalgebraToSLCoordinate R n).counit_comp A

/-- Counit of the image of a matrix unit under `matrixCoalgebraToSLCoordinate`. -/
theorem matrixCoalgebra_toSLCoordinate_counit_stdBasis (n : ℕ) (i j : Fin n) :
    Coalgebra.counit (R := R)
      (matrixCoalgebraToSLCoordinate R n (MatrixCoalgebra.stdBasis R i j)) =
      if i = j then 1 else 0 := by
  rw [matrixCoalgebra_toSLCoordinate_counit_simp, ← MatrixCoalgebra.counit_apply,
    MatrixCoalgebra.counit_stdBasis]

/-- Counit of the image of `ofMatrix (Fin n) R M` under `matrixCoalgebraToSLCoordinate`. -/
theorem matrixCoalgebra_toSLCoordinate_counit_ofMatrix (n : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    Coalgebra.counit (R := R)
      (matrixCoalgebraToSLCoordinate R n (MatrixCoalgebra.ofMatrix (Fin n) R M)) =
      Matrix.trace M := by
  rw [matrixCoalgebra_toSLCoordinate_counit_simp, MatrixCoalgebra.toMatrix_ofMatrix]

/-- Comultiplication of the image of a matrix unit under `matrixCoalgebraToSLCoordinate`. -/
theorem matrixCoalgebraToSLCoordinate_comul_stdBasis (n : ℕ) (i j : Fin n) :
    Coalgebra.comul (R := R)
      (matrixCoalgebraToSLCoordinate R n (MatrixCoalgebra.stdBasis R i j)) =
      ∑ k : Fin n,
        matrixCoalgebraToSLCoordinate R n (MatrixCoalgebra.stdBasis R i k) ⊗ₜ[R]
          matrixCoalgebraToSLCoordinate R n (MatrixCoalgebra.stdBasis R k j) := by
  have h :
      _root_.TensorProduct.map (matrixCoalgebraToSLCoordinate R n).toLinearMap
        (matrixCoalgebraToSLCoordinate R n).toLinearMap
        (Coalgebra.comul (R := R) (MatrixCoalgebra.stdBasis R i j)) =
      Coalgebra.comul (R := R)
        (matrixCoalgebraToSLCoordinate R n (MatrixCoalgebra.stdBasis R i j)) :=
    LinearMap.congr_fun (matrixCoalgebraToSLCoordinate R n).map_comp_comul
      (MatrixCoalgebra.stdBasis R i j)
  rw [← h, MatrixCoalgebra.comul_stdBasis, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [_root_.TensorProduct.map_tmul]
  rfl

/-- Comultiplication of the image of `ofMatrix (Fin n) R M` under
`matrixCoalgebraToSLCoordinate`. -/
theorem matrixCoalgebraToSLCoordinate_comul_ofMatrix (n : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    Coalgebra.comul (R := R)
      (matrixCoalgebraToSLCoordinate R n (MatrixCoalgebra.ofMatrix (Fin n) R M)) =
      ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
        M i j •
          (matrixCoalgebraToSLCoordinate R n (MatrixCoalgebra.stdBasis R i k) ⊗ₜ[R]
            matrixCoalgebraToSLCoordinate R n (MatrixCoalgebra.stdBasis R k j)) := by
  have h :
      _root_.TensorProduct.map (matrixCoalgebraToSLCoordinate R n).toLinearMap
        (matrixCoalgebraToSLCoordinate R n).toLinearMap
        (Coalgebra.comul (R := R) (MatrixCoalgebra.ofMatrix (Fin n) R M)) =
      Coalgebra.comul (R := R)
        (matrixCoalgebraToSLCoordinate R n (MatrixCoalgebra.ofMatrix (Fin n) R M)) :=
    LinearMap.congr_fun (matrixCoalgebraToSLCoordinate R n).map_comp_comul
      (MatrixCoalgebra.ofMatrix (Fin n) R M)
  rw [← h, MatrixCoalgebra.comul_ofMatrix]
  simp only [map_sum, map_smul, _root_.TensorProduct.map_tmul]
  rfl

/-- Canonical `R`-coalgebra homomorphism from `MatrixCoalgebra (Fin n) R` into the coordinate Hopf
algebra of the upper-triangular closed subgroup of `SLₙ`. -/
noncomputable def matrixCoalgebraToSLUpperTriangularCoordinate (n : ℕ) :
    MatrixCoalgebra (Fin n) R →ₗc[R]
      TauCeti.SpecialLinear.UpperTriangular.coordinateHopfAlgebra R n :=
  (TauCeti.SpecialLinear.UpperTriangular.coordinateMap R n).hom.toCoalgHom.comp
    (matrixCoalgebraToSLCoordinate R n)

/-- Definitional factorization of `matrixCoalgebraToSLUpperTriangularCoordinate`. -/
theorem matrixCoalgebraToSLUpperTriangularCoordinate_def (n : ℕ) :
    matrixCoalgebraToSLUpperTriangularCoordinate R n =
      (TauCeti.SpecialLinear.UpperTriangular.coordinateMap R n).hom.toCoalgHom.comp
        (matrixCoalgebraToSLCoordinate R n) := (rfl)

/-- Pointwise evaluation formula for `matrixCoalgebraToSLUpperTriangularCoordinate`. -/
theorem matrixCoalgebraToSLUpperTriangularCoordinate_apply (n : ℕ)
    (A : MatrixCoalgebra (Fin n) R) :
    matrixCoalgebraToSLUpperTriangularCoordinate R n A =
      (TauCeti.SpecialLinear.UpperTriangular.coordinateMap R n).hom
        (matrixCoalgebraToSLCoordinate R n A) := (rfl)

/-- Evaluation of `matrixCoalgebraToSLUpperTriangularCoordinate` on a matrix unit `stdBasis`. -/
theorem matrixCoalgebraToSLUpperTriangularCoordinate_stdBasis (n : ℕ) (i j : Fin n) :
    matrixCoalgebraToSLUpperTriangularCoordinate R n (MatrixCoalgebra.stdBasis R i j) =
      (TauCeti.SpecialLinear.UpperTriangular.coordinateMap R n).hom
        ((TauCeti.SpecialLinear.coordinateMap R n).hom
          (TauCeti.GeneralLinear.genericMatrix R n i j)) := by
  rw [matrixCoalgebraToSLUpperTriangularCoordinate_apply, matrixCoalgebraToSLCoordinate_stdBasis]

/-- Every strictly lower-triangular matrix unit is annihilated by
`matrixCoalgebraToSLUpperTriangularCoordinate`. -/
theorem matrixCoalgebraToSLUpperTriangularCoordinate_stdBasis_of_lt {n : ℕ} {i j : Fin n}
    (hij : j < i) :
    matrixCoalgebraToSLUpperTriangularCoordinate R n (MatrixCoalgebra.stdBasis R i j) = 0 := by
  rw [matrixCoalgebraToSLUpperTriangularCoordinate_stdBasis]
  exact
    TauCeti.SpecialLinear.UpperTriangular.coordinateMap_coordinateMap_genericMatrix_eq_zero_of_lt
      hij

/-- Canonical `R`-coalgebra homomorphism from `MatrixCoalgebra (Fin 2) R` into the `SL₂` Borel
coordinate Hopf algebra `O(B₂)`. -/
noncomputable def matrixCoalgebraToSLBorelCoordinate :
    MatrixCoalgebra (Fin 2) R →ₗc[R] TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R :=
  (TauCeti.SpecialLinear.Borel.coordinateMap R).hom.toCoalgHom.comp
    (matrixCoalgebraToSLCoordinate R 2)

/-- Definitional factorization of `matrixCoalgebraToSLBorelCoordinate`. -/
theorem matrixCoalgebraToSLBorelCoordinate_def :
    matrixCoalgebraToSLBorelCoordinate R =
      (TauCeti.SpecialLinear.Borel.coordinateMap R).hom.toCoalgHom.comp
        (matrixCoalgebraToSLCoordinate R 2) := (rfl)

/-- Pointwise evaluation formula for `matrixCoalgebraToSLBorelCoordinate`. -/
theorem matrixCoalgebraToSLBorelCoordinate_apply (A : MatrixCoalgebra (Fin 2) R) :
    matrixCoalgebraToSLBorelCoordinate R A =
      (TauCeti.SpecialLinear.Borel.coordinateMap R).hom
        (matrixCoalgebraToSLCoordinate R 2 A) := (rfl)

/-- Evaluation of `matrixCoalgebraToSLBorelCoordinate` on a `2 × 2` matrix unit. -/
theorem matrixCoalgebraToSLBorelCoordinate_stdBasis (i j : Fin 2) :
    matrixCoalgebraToSLBorelCoordinate R (MatrixCoalgebra.stdBasis R i j) =
      (TauCeti.SpecialLinear.Borel.coordinateMap R).hom
        ((TauCeti.SpecialLinear.coordinateMap R 2).hom
          (TauCeti.GeneralLinear.genericMatrix R 2 i j)) := by
  rw [matrixCoalgebraToSLBorelCoordinate_apply, matrixCoalgebraToSLCoordinate_stdBasis]

/-- Evaluation of `matrixCoalgebraToSLBorelCoordinate` on `ofMatrix (Fin 2) R M`. -/
theorem matrixCoalgebraToSLBorelCoordinate_ofMatrix (M : Matrix (Fin 2) (Fin 2) R) :
    matrixCoalgebraToSLBorelCoordinate R (MatrixCoalgebra.ofMatrix (Fin 2) R M) =
      ∑ i : Fin 2, ∑ j : Fin 2,
        M i j •
          (TauCeti.SpecialLinear.Borel.coordinateMap R).hom
            ((TauCeti.SpecialLinear.coordinateMap R 2).hom
              (TauCeti.GeneralLinear.genericMatrix R 2 i j)) := by
  rw [matrixCoalgebraToSLBorelCoordinate_apply, matrixCoalgebraToSLCoordinate_ofMatrix, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul]

/-- Evaluation of `matrixCoalgebraToSLBorelCoordinate` on `basis (Fin 2) R p`. -/
theorem matrixCoalgebraToSLBorelCoordinate_basis (p : Fin 2 × Fin 2) :
    matrixCoalgebraToSLBorelCoordinate R (MatrixCoalgebra.basis (Fin 2) R p) =
      (TauCeti.SpecialLinear.Borel.coordinateMap R).hom
        ((TauCeti.SpecialLinear.coordinateMap R 2).hom
          (TauCeti.GeneralLinear.genericMatrix R 2 p.1 p.2)) := by
  rw [MatrixCoalgebra.basis_apply, matrixCoalgebraToSLBorelCoordinate_stdBasis]

/-- Applying the counit of `O(B₂)` after `matrixCoalgebraToSLBorelCoordinate` recovers the trace.
-/
theorem matrixCoalgebraToSLBorelCoordinate_counit (A : MatrixCoalgebra (Fin 2) R) :
    Coalgebra.counit (R := R) (matrixCoalgebraToSLBorelCoordinate R A) =
      Matrix.trace A.toMatrix := by
  rw [← MatrixCoalgebra.counit_apply]
  exact LinearMap.congr_fun (matrixCoalgebraToSLBorelCoordinate R).counit_comp A

/-- Comultiplication of a matrix unit image in `O(B₂)`. -/
theorem matrixCoalgebraToSLBorelCoordinate_comul_stdBasis (i j : Fin 2) :
    Coalgebra.comul (R := R)
      (matrixCoalgebraToSLBorelCoordinate R (MatrixCoalgebra.stdBasis R i j)) =
      ∑ k : Fin 2,
        matrixCoalgebraToSLBorelCoordinate R (MatrixCoalgebra.stdBasis R i k) ⊗ₜ[R]
          matrixCoalgebraToSLBorelCoordinate R (MatrixCoalgebra.stdBasis R k j) := by
  have h :
      _root_.TensorProduct.map (matrixCoalgebraToSLBorelCoordinate R).toLinearMap
        (matrixCoalgebraToSLBorelCoordinate R).toLinearMap
        (Coalgebra.comul (R := R) (MatrixCoalgebra.stdBasis R i j)) =
      Coalgebra.comul (R := R)
        (matrixCoalgebraToSLBorelCoordinate R (MatrixCoalgebra.stdBasis R i j)) :=
    LinearMap.congr_fun (matrixCoalgebraToSLBorelCoordinate R).map_comp_comul
      (MatrixCoalgebra.stdBasis R i j)
  rw [← h, MatrixCoalgebra.comul_stdBasis, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [_root_.TensorProduct.map_tmul]
  rfl

/-- The lower-left matrix unit `stdBasis R 1 0` vanishes in the `SL₂` Borel coordinate Hopf
algebra. -/
@[simp]
theorem matrixCoalgebraToSLBorelCoordinate_stdBasis_one_zero :
    matrixCoalgebraToSLBorelCoordinate R (MatrixCoalgebra.stdBasis R 1 0) = 0 := by
  rw [matrixCoalgebraToSLBorelCoordinate_stdBasis, TauCeti.GeneralLinear.genericMatrix_apply,
    ← TauCeti.GeneralLinear.Borel.lowerLeftCoordinate_def,
    ← TauCeti.SpecialLinear.Borel.lowerLeftCoordinate_def,
    TauCeti.SpecialLinear.Borel.coordinateMap_lowerLeftCoordinate]

end CoordinateMorphisms

/-! ### Section 2: Convolution Dual Matrix Pairing & `SLₙ` Determinant Identity -/

section ConvolutionPairing

variable (R : Type u) [CommRing R]

private noncomputable def algPointToConvDual {H : Type u} [CommRing H] [HopfAlgebra R H] :
    TauCeti.HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R) →*
      TauCeti.ConvolutionDual R H where
  toFun f := WithConv.toConv f.ofConv.toLinearMap
  map_one' := WithConv.ofConv_injective <| LinearMap.ext fun h ↦ by
    change ((1 : WithConv (H →ₐ[R] R)).ofConv : H →ₐ[R] R) h =
      (1 : TauCeti.ConvolutionDual R H).ofConv h
    rw [AlgHom.convOne_apply, LinearMap.convOne_apply]
  map_mul' f g := WithConv.ofConv_injective <| LinearMap.ext fun h ↦ by
    change ((f * g).ofConv : H →ₐ[R] R) h =
      (WithConv.toConv f.ofConv.toLinearMap * WithConv.toConv g.ofConv.toLinearMap).ofConv h
    rw [AlgHom.convMul_apply, LinearMap.convMul_apply]
    induction Coalgebra.comul (R := R) h using TensorProduct.inductionOn with
    | tmul a b => simp
    | add x y hx hy => simp [map_add, hx, hy]

/-- Multiplicative monoid homomorphism pulling an `R`-point of `O(SLₙ)` back along
`matrixCoalgebraToSLCoordinate R n` to the convolution dual of `MatrixCoalgebra (Fin n) R`. -/
noncomputable def slPointToMatrixConvDual (n : ℕ) :
    TauCeti.HopfAlgebra.points (R := R) (H := TauCeti.SpecialLinear.coordinateHopfAlgebra R n)
      (CommAlgCat.of R R) →*
      TauCeti.ConvolutionDual R (MatrixCoalgebra (Fin n) R) :=
  (matrixCoalgebraToSLCoordinate R n).convPrecomp.toMonoidHom.comp (algPointToConvDual R)

/-- Definitional formula for `slPointToMatrixConvDual`. -/
theorem slPointToMatrixConvDual_def (n : ℕ)
    (f : TauCeti.HopfAlgebra.points (R := R)
      (H := TauCeti.SpecialLinear.coordinateHopfAlgebra R n) (CommAlgCat.of R R)) :
    slPointToMatrixConvDual R n f =
      (matrixCoalgebraToSLCoordinate R n).convPrecomp (WithConv.toConv f.ofConv.toLinearMap) :=
  (rfl)

/-- Evaluating `slPointToMatrixConvDual R n f` on `A : MatrixCoalgebra (Fin n) R` applies `f` to
`matrixCoalgebraToSLCoordinate R n A`. -/
@[simp]
theorem slPointToMatrixConvDual_apply (n : ℕ)
    (f : TauCeti.HopfAlgebra.points (R := R)
      (H := TauCeti.SpecialLinear.coordinateHopfAlgebra R n) (CommAlgCat.of R R))
    (A : MatrixCoalgebra (Fin n) R) :
    (slPointToMatrixConvDual R n f).ofConv A =
      f.ofConv (matrixCoalgebraToSLCoordinate R n A) := (rfl)

/-- Under `MatrixCoalgebra.convDualAlgEquiv`, `slPointToMatrixConvDual R n f` matches the
`SL(n, R)` matrix attached to `f` by `TauCeti.SpecialLinear.pointsMulEquiv`. -/
theorem slPointToMatrixConvDual_convDualAlgEquiv (n : ℕ)
    (f : TauCeti.HopfAlgebra.points (R := R)
      (H := TauCeti.SpecialLinear.coordinateHopfAlgebra R n) (CommAlgCat.of R R)) :
    MatrixCoalgebra.convDualAlgEquiv (Fin n) R (slPointToMatrixConvDual R n f) =
      (TauCeti.SpecialLinear.pointsMulEquiv (R := R) (A := R) n f : Matrix (Fin n) (Fin n) R) := by
  ext i j
  rw [MatrixCoalgebra.convDualAlgEquiv_apply, slPointToMatrixConvDual_apply,
    matrixCoalgebraToSLCoordinate_stdBasis, TauCeti.SpecialLinear.coe_pointsMulEquiv_apply,
    Matrix.map_apply]

/-- `slPointToMatrixConvDual R n` is injective on `R`-points of `O(SLₙ)`. -/
theorem slPointToMatrixConvDual_injective (n : ℕ) :
    Function.Injective (slPointToMatrixConvDual R n) := by
  intro f g hfg
  have hmat := congrArg (MatrixCoalgebra.convDualAlgEquiv (Fin n) R) hfg
  rw [slPointToMatrixConvDual_convDualAlgEquiv, slPointToMatrixConvDual_convDualAlgEquiv] at hmat
  exact (TauCeti.SpecialLinear.pointsMulEquiv (R := R) (A := R) n).injective (Subtype.ext hmat)

/-- Multiplicative monoid homomorphism embedding `SL(n, R)` into the convolution dual of
`MatrixCoalgebra (Fin n) R` via `O(SLₙ)`. -/
noncomputable def slMatrixCoalgebraGroupToConvDual (n : ℕ) :
    Matrix.SpecialLinearGroup (Fin n) R →*
      TauCeti.ConvolutionDual R (MatrixCoalgebra (Fin n) R) :=
  (slPointToMatrixConvDual R n).comp
    (TauCeti.SpecialLinear.pointsMulEquiv (R := R) (A := R) n).symm.toMonoidHom

/-- Definitional factorization of `slMatrixCoalgebraGroupToConvDual`. -/
theorem slMatrixCoalgebraGroupToConvDual_def (n : ℕ)
    (g : Matrix.SpecialLinearGroup (Fin n) R) :
    slMatrixCoalgebraGroupToConvDual R n g =
      slPointToMatrixConvDual R n
        ((TauCeti.SpecialLinear.pointsMulEquiv (R := R) (A := R) n).symm g) := (rfl)

/-- Under `MatrixCoalgebra.convDualAlgEquiv`, `slMatrixCoalgebraGroupToConvDual R n g` recovers the
underlying `n × n` matrix of `g ∈ SL(n, R)`. -/
@[simp]
theorem slMatrixCoalgebraGroupToConvDual_convDualAlgEquiv (n : ℕ)
    (g : Matrix.SpecialLinearGroup (Fin n) R) :
    MatrixCoalgebra.convDualAlgEquiv (Fin n) R (slMatrixCoalgebraGroupToConvDual R n g) =
      (g : Matrix (Fin n) (Fin n) R) := by
  rw [slMatrixCoalgebraGroupToConvDual_def, slPointToMatrixConvDual_convDualAlgEquiv,
    MulEquiv.apply_symm_apply]

/-- Evaluating `slMatrixCoalgebraGroupToConvDual R n g` on `stdBasis R i j` recovers `g i j`. -/
@[simp]
theorem slMatrixCoalgebraGroupToConvDual_apply_stdBasis (n : ℕ)
    (g : Matrix.SpecialLinearGroup (Fin n) R) (i j : Fin n) :
    (slMatrixCoalgebraGroupToConvDual R n g).ofConv (MatrixCoalgebra.stdBasis R i j) = g i j := by
  rw [← MatrixCoalgebra.convDualAlgEquiv_apply,
    slMatrixCoalgebraGroupToConvDual_convDualAlgEquiv]

/-- `slMatrixCoalgebraGroupToConvDual R n` is an injective monoid homomorphism from `SL(n, R)`. -/
theorem slMatrixCoalgebraGroupToConvDual_injective (n : ℕ) :
    Function.Injective (slMatrixCoalgebraGroupToConvDual R n) :=
  (slPointToMatrixConvDual_injective R n).comp
    (TauCeti.SpecialLinear.pointsMulEquiv (R := R) (A := R) n).symm.injective

/-- Determinant identity in `O(SLₙ)`: the matrix of `matrixCoalgebraToSLCoordinate R n` evaluated
on the standard matrix-unit basis has determinant `1`. -/
theorem matrixCoalgebra_stdBasis_slCoordinate_det (n : ℕ) :
    (Matrix.of fun i j : Fin n ↦
      matrixCoalgebraToSLCoordinate R n (MatrixCoalgebra.stdBasis R i j)).det = 1 := by
  have hmat :
      (Matrix.of fun i j : Fin n ↦
        matrixCoalgebraToSLCoordinate R n (MatrixCoalgebra.stdBasis R i j)) =
      (TauCeti.GeneralLinear.genericMatrix R n).map
        (TauCeti.SpecialLinear.coordinateMap R n).hom := by
    ext i j
    rw [Matrix.of_apply, matrixCoalgebraToSLCoordinate_stdBasis, Matrix.map_apply]
  rw [hmat]
  exact TauCeti.SpecialLinear.det_map_genericMatrix_coordinateMap R n

/-- Determinant pairing identity on arbitrary `A`-points of `O(SLₙ)`: pairing any algebra-valued
point `f` with the matrix of standard matrix-unit images yields a determinant-one matrix. -/
theorem matrixCoalgebra_stdBasis_slDetPairing {A : Type w} [CommRing A] [Algebra R A] (n : ℕ)
    (f : TauCeti.HopfAlgebra.points (R := R)
      (H := TauCeti.SpecialLinear.coordinateHopfAlgebra R n) (CommAlgCat.of R A)) :
    (Matrix.of fun i j : Fin n ↦
      f.ofConv (matrixCoalgebraToSLCoordinate R n (MatrixCoalgebra.stdBasis R i j))).det = 1 := by
  have hmap :
      (Matrix.of fun i j : Fin n ↦
        f.ofConv (matrixCoalgebraToSLCoordinate R n (MatrixCoalgebra.stdBasis R i j))) =
      f.ofConv.toRingHom.mapMatrix
        (Matrix.of fun i j : Fin n ↦
          matrixCoalgebraToSLCoordinate R n (MatrixCoalgebra.stdBasis R i j)) := by
    ext i j
    rfl
  rw [hmap, ← RingHom.map_det, matrixCoalgebra_stdBasis_slCoordinate_det, map_one]

/-- The matrix paired with `slPointToMatrixConvDual R n f` under `convDualAlgEquiv` has
determinant `1`. -/
theorem slPointToMatrixConvDual_det (n : ℕ)
    (f : TauCeti.HopfAlgebra.points (R := R)
      (H := TauCeti.SpecialLinear.coordinateHopfAlgebra R n) (CommAlgCat.of R R)) :
    (MatrixCoalgebra.convDualAlgEquiv (Fin n) R (slPointToMatrixConvDual R n f)).det = 1 := by
  rw [MatrixCoalgebra.convDualAlgEquiv_def]
  exact matrixCoalgebra_stdBasis_slDetPairing R n f

/-- Multiplicative monoid homomorphism pulling an `R`-point of the `SL₂` Borel coordinate Hopf
algebra `O(B₂)` back to `TauCeti.ConvolutionDual R (MatrixCoalgebra (Fin 2) R)`. -/
noncomputable def slBorelPointToMatrixConvDual :
    TauCeti.HopfAlgebra.points (R := R) (H := TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R)
      (CommAlgCat.of R R) →*
      TauCeti.ConvolutionDual R (MatrixCoalgebra (Fin 2) R) :=
  (matrixCoalgebraToSLBorelCoordinate R).convPrecomp.toMonoidHom.comp (algPointToConvDual R)

/-- Definitional formula for `slBorelPointToMatrixConvDual`. -/
theorem slBorelPointToMatrixConvDual_def
    (f : TauCeti.HopfAlgebra.points (R := R)
      (H := TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R) (CommAlgCat.of R R)) :
    slBorelPointToMatrixConvDual R f =
      (matrixCoalgebraToSLBorelCoordinate R).convPrecomp (WithConv.toConv f.ofConv.toLinearMap) :=
  (rfl)

/-- Evaluating `slBorelPointToMatrixConvDual R f` on `A : MatrixCoalgebra (Fin 2) R` applies `f`
to `matrixCoalgebraToSLBorelCoordinate R A`. -/
@[simp]
theorem slBorelPointToMatrixConvDual_apply
    (f : TauCeti.HopfAlgebra.points (R := R)
      (H := TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R) (CommAlgCat.of R R))
    (A : MatrixCoalgebra (Fin 2) R) :
    (slBorelPointToMatrixConvDual R f).ofConv A =
      f.ofConv (matrixCoalgebraToSLBorelCoordinate R A) := (rfl)

/-- Under `MatrixCoalgebra.convDualAlgEquiv`, `slBorelPointToMatrixConvDual R f` recovers the
underlying `2 × 2` matrix of the Borel element `TauCeti.SpecialLinear.Borel.pointsMulEquiv f`. -/
theorem slBorelPointToMatrixConvDual_convDualAlgEquiv
    (f : TauCeti.HopfAlgebra.points (R := R)
      (H := TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R) (CommAlgCat.of R R)) :
    MatrixCoalgebra.convDualAlgEquiv (Fin 2) R (slBorelPointToMatrixConvDual R f) =
      ((TauCeti.SpecialLinear.Borel.pointsMulEquiv (R := R) (A := R) f :
        Matrix.SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  rw [MatrixCoalgebra.convDualAlgEquiv_apply, slBorelPointToMatrixConvDual_apply,
    matrixCoalgebraToSLBorelCoordinate_apply, ← TauCeti.SpecialLinear.Borel.pointsMulEquiv_coe,
    TauCeti.SpecialLinear.coe_pointsMulEquiv_apply, Matrix.map_apply,
    matrixCoalgebraToSLCoordinate_stdBasis, TauCeti.CommHopfAlgCat.quotientPointsHom_apply,
    WithConv.ofConv_toConv, AlgHom.comp_apply]
  rfl

/-- The `(1, 0)`-entry of the matrix paired with an `R`-point of `O(B₂)` vanishes. -/
theorem slBorelPointToMatrixConvDual_one_zero
    (f : TauCeti.HopfAlgebra.points (R := R)
      (H := TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R) (CommAlgCat.of R R)) :
    MatrixCoalgebra.convDualAlgEquiv (Fin 2) R (slBorelPointToMatrixConvDual R f) 1 0 = 0 := by
  rw [MatrixCoalgebra.convDualAlgEquiv_apply, slBorelPointToMatrixConvDual_apply,
    matrixCoalgebraToSLBorelCoordinate_stdBasis_one_zero, map_zero]

/-- The matrix paired with an `R`-point of `O(B₂)` has determinant `1`. -/
theorem slBorelPointToMatrixConvDual_det
    (f : TauCeti.HopfAlgebra.points (R := R)
      (H := TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R) (CommAlgCat.of R R)) :
    (MatrixCoalgebra.convDualAlgEquiv (Fin 2) R (slBorelPointToMatrixConvDual R f)).det = 1 := by
  rw [slBorelPointToMatrixConvDual_convDualAlgEquiv]
  exact (TauCeti.SpecialLinear.Borel.pointsMulEquiv (R := R) (A := R) f :
    Matrix.SpecialLinearGroup (Fin 2) R).prop

/-- Combined Borel pairing theorem: for every `R`-point `f` of `O(B₂)`, the paired matrix has
vanishing `(1, 0)`-entry and determinant `1`. -/
theorem slBorelPointToMatrixConvDual_pair_one_zero_and_det
    (f : TauCeti.HopfAlgebra.points (R := R)
      (H := TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R) (CommAlgCat.of R R)) :
    MatrixCoalgebra.convDualAlgEquiv (Fin 2) R (slBorelPointToMatrixConvDual R f) 1 0 = 0 ∧
      (MatrixCoalgebra.convDualAlgEquiv (Fin 2) R (slBorelPointToMatrixConvDual R f)).det = 1 :=
  ⟨slBorelPointToMatrixConvDual_one_zero R f, slBorelPointToMatrixConvDual_det R f⟩

/-- `slBorelPointToMatrixConvDual R` is injective on `R`-points of `O(B₂)`. -/
theorem slBorelPointToMatrixConvDual_injective :
    Function.Injective (slBorelPointToMatrixConvDual R) := by
  intro f g hfg
  have hmat := congrArg (MatrixCoalgebra.convDualAlgEquiv (Fin 2) R) hfg
  rw [slBorelPointToMatrixConvDual_convDualAlgEquiv,
    slBorelPointToMatrixConvDual_convDualAlgEquiv] at hmat
  exact (TauCeti.SpecialLinear.Borel.pointsMulEquiv (R := R) (A := R)).injective
    (Subtype.ext (Subtype.ext hmat))

end ConvolutionPairing

/-! ### Section 3: Upper-Triangular Subcoalgebra & Matrix-to-Divided-Power Bridge -/

section UpperTriangularAndDividedPower

/-- The `R`-submodule of upper-triangular elements in `MatrixCoalgebra (Fin n) R`, consisting of
matrices whose strictly lower-triangular entries vanish. -/
def upperTriangularSubcoalgebraCarrier (n : ℕ) (R : Type*) [CommSemiring R] :
    Submodule R (MatrixCoalgebra (Fin n) R) where
  carrier := {A | ∀ i j : Fin n, j < i → A.toMatrix i j = 0}
  add_mem' {A B} hA hB i j hij := by
    simp only [MatrixCoalgebra.add_toMatrix, Matrix.add_apply, hA i j hij, hB i j hij, add_zero]
  zero_mem' i j _ := by simp
  smul_mem' r A hA i j hij := by
    simp only [MatrixCoalgebra.smul_toMatrix, Matrix.smul_apply, hA i j hij, smul_zero]

/-- Membership characterization for `upperTriangularSubcoalgebraCarrier`. -/
@[simp]
theorem upperTriangularSubcoalgebraCarrier_mem_iff {n : ℕ} {R : Type*} [CommSemiring R]
    {A : MatrixCoalgebra (Fin n) R} :
    A ∈ upperTriangularSubcoalgebraCarrier n R ↔ ∀ i j : Fin n, j < i → A.toMatrix i j = 0 :=
  Iff.rfl

/-- An upper-triangular matrix unit `stdBasis R i j` (`i ≤ j`) belongs to
`upperTriangularSubcoalgebraCarrier n R`. -/
theorem upperTriangularSubcoalgebraCarrier_stdBasis_mem_of_le {n : ℕ} {R : Type*} [CommSemiring R]
    {i j : Fin n} (hij : i ≤ j) :
    MatrixCoalgebra.stdBasis R i j ∈ upperTriangularSubcoalgebraCarrier n R := by
  intro i' j' hlt
  rw [MatrixCoalgebra.toMatrix_stdBasis, Matrix.single_apply]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    exact absurd hij (not_le.mpr hlt)
  · rfl

/-- Over a nontrivial commutative semiring `R`, `stdBasis R i j` lies in
`upperTriangularSubcoalgebraCarrier n R` if and only if `i ≤ j`. -/
theorem upperTriangularSubcoalgebraCarrier_stdBasis_mem_iff {n : ℕ} {R : Type*} [CommSemiring R]
    [Nontrivial R] (i j : Fin n) :
    MatrixCoalgebra.stdBasis R i j ∈ upperTriangularSubcoalgebraCarrier n R ↔ i ≤ j := by
  refine ⟨fun h ↦ ?_, upperTriangularSubcoalgebraCarrier_stdBasis_mem_of_le⟩
  by_contra hnot
  have h0 := h i j (lt_of_not_ge hnot)
  simp only [MatrixCoalgebra.toMatrix_stdBasis, Matrix.single_apply, and_self, ↓reduceIte] at h0
  exact one_ne_zero h0

/-- Obstruction theorem: for `n ≥ 2` and nontrivial `R`, `upperTriangularSubcoalgebraCarrier n R`
is NOT closed under the matrix comultiplication of `MatrixCoalgebra (Fin n) R` (since
`Δ(e_{0, 0})` contains the strictly lower-triangular factor `e_{1, 0}`). -/
theorem upperTriangularSubcoalgebraCarrier_not_comul_closed {n : ℕ} (hn : 2 ≤ n)
    {R : Type*} [CommSemiring R] [Nontrivial R] :
    Coalgebra.comul (R := R) (MatrixCoalgebra.stdBasis R ⟨0, by omega⟩ ⟨0, by omega⟩) ∉
      LinearMap.range
        (_root_.TensorProduct.map
          (upperTriangularSubcoalgebraCarrier n R).subtype
          (upperTriangularSubcoalgebraCarrier n R).subtype) := by
  rintro ⟨t, ht⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hlt : i0 < i1 := by simp [i0, i1]
  let b := MatrixCoalgebra.basis (Fin n) R
  let f : MatrixCoalgebra (Fin n) R →ₗ[R] R :=
    (Finsupp.lapply (i0, i1)).comp b.repr.toLinearMap
  let g : MatrixCoalgebra (Fin n) R →ₗ[R] R :=
    (Finsupp.lapply (i1, i0)).comp b.repr.toLinearMap
  let ψ : MatrixCoalgebra (Fin n) R ⊗[R] MatrixCoalgebra (Fin n) R →ₗ[R] R :=
    LinearMap.mul' R R ∘ₗ _root_.TensorProduct.map f g
  have hzero_all : ∀ s, ψ (_root_.TensorProduct.map
      (upperTriangularSubcoalgebraCarrier n R).subtype
      (upperTriangularSubcoalgebraCarrier n R).subtype s) = 0 := fun s ↦ by
    induction s using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [ψ, LinearMap.comp_apply, _root_.TensorProduct.map_tmul, Submodule.coe_subtype,
        LinearMap.mul'_apply]
      have hy : g y.1 = 0 := by
        simpa [g, b] using y.2 i1 i0 hlt
      rw [hy, mul_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  have hzero := hzero_all t
  rw [ht] at hzero
  have hone : ψ (Coalgebra.comul (R := R) (MatrixCoalgebra.stdBasis R i0 i0)) = 1 := by
    rw [MatrixCoalgebra.comul_stdBasis, map_sum, Finset.sum_eq_single i1]
    · simp only [ψ, LinearMap.comp_apply, _root_.TensorProduct.map_tmul, LinearMap.mul'_apply,
        f, g, b, Finsupp.lapply_apply, LinearEquiv.coe_coe, MatrixCoalgebra.basis_repr_apply,
        MatrixCoalgebra.toMatrix_stdBasis, Matrix.single_apply, and_self, ↓reduceIte, mul_one]
    · intro k _ hki1
      simp only [ψ, LinearMap.comp_apply, _root_.TensorProduct.map_tmul, LinearMap.mul'_apply,
        f, g, b, Finsupp.lapply_apply, LinearEquiv.coe_coe, MatrixCoalgebra.basis_repr_apply,
        MatrixCoalgebra.toMatrix_stdBasis, Matrix.single_apply, hki1, and_false, ↓reduceIte,
        zero_mul]
    · intro hi1; exact absurd (Finset.mem_univ i1) hi1
  rw [hone] at hzero
  exact one_ne_zero hzero

/-- The strictly lower-triangular `R`-submodule of `MatrixCoalgebra (Fin n) R`, which forms the
coideal dual to the subalgebra of upper-triangular matrices. -/
def matrixCoalgebraStrictlyLowerCoideal (n : ℕ) (R : Type*) [CommSemiring R] :
    Submodule R (MatrixCoalgebra (Fin n) R) where
  carrier := {A | ∀ i j : Fin n, i ≤ j → A.toMatrix i j = 0}
  add_mem' {A B} hA hB i j hij := by
    simp only [MatrixCoalgebra.add_toMatrix, Matrix.add_apply, hA i j hij, hB i j hij, add_zero]
  zero_mem' i j _ := by simp
  smul_mem' r A hA i j hij := by
    simp only [MatrixCoalgebra.smul_toMatrix, Matrix.smul_apply, hA i j hij, smul_zero]

/-- Membership characterization for `matrixCoalgebraStrictlyLowerCoideal`. -/
@[simp]
theorem matrixCoalgebraStrictlyLowerCoideal_mem_iff {n : ℕ} {R : Type*} [CommSemiring R]
    {A : MatrixCoalgebra (Fin n) R} :
    A ∈ matrixCoalgebraStrictlyLowerCoideal n R ↔ ∀ i j : Fin n, i ≤ j → A.toMatrix i j = 0 :=
  Iff.rfl

/-- The counit of `MatrixCoalgebra (Fin n) R` vanishes on `matrixCoalgebraStrictlyLowerCoideal`. -/
theorem matrixCoalgebraStrictlyLowerCoideal_counit_eq_zero {n : ℕ} {R : Type*} [CommSemiring R]
    {A : MatrixCoalgebra (Fin n) R} (hA : A ∈ matrixCoalgebraStrictlyLowerCoideal n R) :
    Coalgebra.counit (R := R) A = 0 := by
  rw [MatrixCoalgebra.counit_apply, Matrix.trace]
  exact Finset.sum_eq_zero fun i _ ↦ hA i i le_rfl

/-- Comultiplication maps `matrixCoalgebraStrictlyLowerCoideal n R` into
`J ⊗ M_n^c(R) + M_n^c(R) ⊗ J` (the coideal property). -/
theorem matrixCoalgebraStrictlyLowerCoideal_comul_mem {n : ℕ} {R : Type*} [CommSemiring R]
    {A : MatrixCoalgebra (Fin n) R} (hA : A ∈ matrixCoalgebraStrictlyLowerCoideal n R) :
    Coalgebra.comul (R := R) A ∈
      LinearMap.range ((matrixCoalgebraStrictlyLowerCoideal n R).subtype.rTensor
          (MatrixCoalgebra (Fin n) R)) ⊔
        LinearMap.range ((matrixCoalgebraStrictlyLowerCoideal n R).subtype.lTensor
          (MatrixCoalgebra (Fin n) R)) := by
  rw [MatrixCoalgebra.comul_apply]
  refine sum_mem fun i _ ↦ sum_mem fun k _ ↦ sum_mem fun j _ ↦ ?_
  by_cases hij : i ≤ j
  · rw [hA i j hij, zero_smul]
    exact zero_mem _
  · refine Submodule.smul_mem _ _ ?_
    by_cases hik : k < i
    · refine Submodule.mem_sup_left ⟨⟨MatrixCoalgebra.stdBasis R i k, ?_⟩ ⊗ₜ[R]
        MatrixCoalgebra.stdBasis R k j, rfl⟩
      intro i' j' hle
      rw [MatrixCoalgebra.toMatrix_stdBasis, Matrix.single_apply]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        exact absurd hle (not_le.mpr hik)
      · rfl
    · have hkj : j < k := lt_of_lt_of_le (lt_of_not_ge hij) (le_of_not_gt hik)
      refine Submodule.mem_sup_right ⟨MatrixCoalgebra.stdBasis R i k ⊗ₜ[R]
        ⟨MatrixCoalgebra.stdBasis R k j, ?_⟩, rfl⟩
      intro i' j' hle
      rw [MatrixCoalgebra.toMatrix_stdBasis, Matrix.single_apply]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        exact absurd hle (not_le.mpr hkj)
      · rfl

/-- The strictly lower-triangular coideal lies in the kernel of
`matrixCoalgebraToSLUpperTriangularCoordinate R n`. -/
theorem matrixCoalgebraToSLUpperTriangularCoordinate_eq_zero_of_mem_strictlyLower {R : Type u}
    [CommRing R] {n : ℕ} {A : MatrixCoalgebra (Fin n) R}
    (hA : A ∈ matrixCoalgebraStrictlyLowerCoideal n R) :
    matrixCoalgebraToSLUpperTriangularCoordinate R n A = 0 := by
  rw [← MatrixCoalgebra.sum_smul_stdBasis A, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [map_smul]
  by_cases hij : i ≤ j
  · rw [hA i j hij, zero_smul]
  · rw [matrixCoalgebraToSLUpperTriangularCoordinate_stdBasis_of_lt R (lt_of_not_ge hij),
      smul_zero]

/-- Comultiplication of a coordinate entry in the upper-triangular `SLₙ` coordinate Hopf algebra
splits strictly over intermediate indices `i ≤ k ≤ j` (and vanishes for `j < i`). -/
theorem upperTriangularSubcoalgebra_comul_stdBasis {R : Type u} [CommRing R] {n : ℕ}
    (i j : Fin n) :
    Coalgebra.comul (R := R)
      (matrixCoalgebraToSLUpperTriangularCoordinate R n (MatrixCoalgebra.stdBasis R i j)) =
      ∑ k ∈ Finset.Icc i j,
        matrixCoalgebraToSLUpperTriangularCoordinate R n (MatrixCoalgebra.stdBasis R i k) ⊗ₜ[R]
          matrixCoalgebraToSLUpperTriangularCoordinate R n (MatrixCoalgebra.stdBasis R k j) := by
  have h :
      _root_.TensorProduct.map (matrixCoalgebraToSLUpperTriangularCoordinate R n).toLinearMap
        (matrixCoalgebraToSLUpperTriangularCoordinate R n).toLinearMap
        (Coalgebra.comul (R := R) (MatrixCoalgebra.stdBasis R i j)) =
      Coalgebra.comul (R := R)
        (matrixCoalgebraToSLUpperTriangularCoordinate R n (MatrixCoalgebra.stdBasis R i j)) :=
    LinearMap.congr_fun (matrixCoalgebraToSLUpperTriangularCoordinate R n).map_comp_comul
      (MatrixCoalgebra.stdBasis R i j)
  rw [← h, MatrixCoalgebra.comul_stdBasis, map_sum]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
  simp only [Finset.mem_Icc, not_and_or, not_le] at hk
  rcases hk with hki | hjk
  · rw [matrixCoalgebraToSLUpperTriangularCoordinate_stdBasis_of_lt R hki,
      TensorProduct.zero_tmul]
  · rw [matrixCoalgebraToSLUpperTriangularCoordinate_stdBasis_of_lt R hjk,
      TensorProduct.tmul_zero]

/-- The genuine upper-triangular subcoalgebra inside the coordinate Hopf algebra of the
upper-triangular closed subgroup of `SLₙ` (in particular inside `O(B₂)` when `n = 2`), generated by
the upper-triangular matrix coordinate entries with comultiplication
$\Delta(u_{i, j}) = \sum_{i \le k \le j} u_{i, k} \otimes u_{k, j}$. -/
noncomputable def upperTriangularSubcoalgebra (R : Type u) [CommRing R] (n : ℕ) :
    TauCeti.Subcoalgebra R (TauCeti.SpecialLinear.UpperTriangular.coordinateHopfAlgebra R n) :=
  let D : Submodule R (TauCeti.SpecialLinear.UpperTriangular.coordinateHopfAlgebra R n) :=
    LinearMap.range (matrixCoalgebraToSLUpperTriangularCoordinate R n).toLinearMap
  TauCeti.Subcoalgebra.ofSubmodule D fun x hx ↦ by
    rcases hx with ⟨A, rfl⟩
    change Coalgebra.comul (R := R) (matrixCoalgebraToSLUpperTriangularCoordinate R n A) ∈
      LinearMap.range (_root_.TensorProduct.map D.subtype D.subtype)
    rw [← MatrixCoalgebra.sum_smul_stdBasis A, map_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_sum, map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [map_smul, map_smul]
    refine Submodule.smul_mem _ _ ?_
    rw [upperTriangularSubcoalgebra_comul_stdBasis i j]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    exact ⟨⟨matrixCoalgebraToSLUpperTriangularCoordinate R n (MatrixCoalgebra.stdBasis R i k),
        ⟨MatrixCoalgebra.stdBasis R i k, rfl⟩⟩ ⊗ₜ[R]
      ⟨matrixCoalgebraToSLUpperTriangularCoordinate R n (MatrixCoalgebra.stdBasis R k j),
        ⟨MatrixCoalgebra.stdBasis R k j, rfl⟩⟩, rfl⟩

/-- Underlying submodule of `upperTriangularSubcoalgebra R n` is the range of
`matrixCoalgebraToSLUpperTriangularCoordinate R n`. -/
theorem upperTriangularSubcoalgebra_toSubmodule (R : Type u) [CommRing R] (n : ℕ) :
    (upperTriangularSubcoalgebra R n).toSubmodule =
      LinearMap.range (matrixCoalgebraToSLUpperTriangularCoordinate R n).toLinearMap := (rfl)

/-- Membership in `upperTriangularSubcoalgebra R n` is equivalent to lying in the image of
`upperTriangularSubcoalgebraCarrier n R` under `matrixCoalgebraToSLUpperTriangularCoordinate`. -/
theorem upperTriangularSubcoalgebra_mem_iff {R : Type u} [CommRing R] {n : ℕ}
    {x : TauCeti.SpecialLinear.UpperTriangular.coordinateHopfAlgebra R n} :
    x ∈ upperTriangularSubcoalgebra R n ↔
      ∃ A ∈ upperTriangularSubcoalgebraCarrier n R,
        matrixCoalgebraToSLUpperTriangularCoordinate R n A = x := by
  change x ∈ LinearMap.range (matrixCoalgebraToSLUpperTriangularCoordinate R n).toLinearMap ↔ _
  constructor
  · rintro ⟨A, rfl⟩
    let B : MatrixCoalgebra (Fin n) R :=
      MatrixCoalgebra.ofMatrix (Fin n) R (Matrix.of fun i j ↦ if i ≤ j then A.toMatrix i j else 0)
    refine ⟨B, fun i j hij ↦ ?_, ?_⟩
    · simp [B, not_le.mpr hij]
    · have hsub : A - B ∈ matrixCoalgebraStrictlyLowerCoideal n R := by
        intro i j hij
        simp [B, hij]
      have h0 := matrixCoalgebraToSLUpperTriangularCoordinate_eq_zero_of_mem_strictlyLower hsub
      rw [map_sub, sub_eq_zero] at h0
      exact h0.symm
  · rintro ⟨A, _, rfl⟩
    exact ⟨A, rfl⟩

/-- Exact kernel characterization of `matrixCoalgebraToSLBorelCoordinate R` over ANY commutative
ring `R`: an element `A : MatrixCoalgebra (Fin 2) R` maps to `0` in `O(B₂)` if and only if its
upper-triangular entries vanish. -/
theorem matrixCoalgebraToSLBorelCoordinate_eq_zero_iff {R : Type u} [CommRing R]
    (A : MatrixCoalgebra (Fin 2) R) :
    matrixCoalgebraToSLBorelCoordinate R A = 0 ↔
      A.toMatrix 0 0 = 0 ∧ A.toMatrix 0 1 = 0 ∧ A.toMatrix 1 1 = 0 := by
  constructor
  · intro hA
    let L := AddMonoidAlgebra R ℤ
    let t : L := AddMonoidAlgebra.single (1 : ℤ) (1 : R)
    let tinv : L := AddMonoidAlgebra.single (-1 : ℤ) (1 : R)
    have ht_mul : t * tinv = 1 := by
      rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one, AddMonoidAlgebra.one_def]
    have htinv_mul : tinv * t = 1 := by
      rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one, AddMonoidAlgebra.one_def]
    let u : Lˣ := ⟨t, tinv, ht_mul, htinv_mul⟩
    let g : TauCeti.SL2Borel L := TauCeti.SL2Borel.mk u (1 : L)
    let f := (TauCeti.SpecialLinear.Borel.pointsMulEquiv (R := R) (A := L)).symm g
    have hfg : ∀ i j : Fin 2,
        f.ofConv (matrixCoalgebraToSLBorelCoordinate R (MatrixCoalgebra.stdBasis R i j)) =
          (g : Matrix (Fin 2) (Fin 2) L) i j := by
      intro i j
      rw [matrixCoalgebraToSLBorelCoordinate_apply]
      have hq : f.ofConv ((TauCeti.SpecialLinear.Borel.coordinateMap R).hom
          (matrixCoalgebraToSLCoordinate R 2 (MatrixCoalgebra.stdBasis R i j))) =
          ((TauCeti.SpecialLinear.pointsMulEquiv (R := R) (A := L) 2).symm g.1).ofConv
            (matrixCoalgebraToSLCoordinate R 2 (MatrixCoalgebra.stdBasis R i j)) := by
        have hq' := congrArg
          (fun p ↦ p.ofConv (matrixCoalgebraToSLCoordinate R 2 (MatrixCoalgebra.stdBasis R i j)))
          (TauCeti.SpecialLinear.Borel.quotientPointsHom_pointsMulEquiv_symm R g)
        rw [TauCeti.CommHopfAlgCat.quotientPointsHom_apply, WithConv.ofConv_toConv,
          AlgHom.comp_apply] at hq'
        exact hq'
      rw [hq, matrixCoalgebraToSLCoordinate_stdBasis]
      simpa [Matrix.map_apply] using
        TauCeti.SpecialLinear.ofConv_pointsMulEquiv_symm_genericMatrix R 2 g.1 i j
    have heval : f.ofConv (matrixCoalgebraToSLBorelCoordinate R A) = 0 := by
      rw [hA, map_zero]
    rw [← MatrixCoalgebra.sum_smul_stdBasis A] at heval
    simp only [Fin.sum_univ_two, map_add, map_smul, hfg, g, TauCeti.SL2Borel.coe_mk,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_zero, zero_add] at heval
    have hval : (u : L) = AddMonoidAlgebra.single (1 : ℤ) (1 : R) := rfl
    have hinv : ((u⁻¹ : Lˣ) : L) = AddMonoidAlgebra.single (-1 : ℤ) (1 : R) := rfl
    rw [hval, hinv, AddMonoidAlgebra.one_def] at heval
    have hcoeff : ∀ z : ℤ,
        A.toMatrix 0 0 * Finsupp.single (1 : ℤ) (1 : R) z +
          A.toMatrix 0 1 * Finsupp.single (0 : ℤ) (1 : R) z +
          A.toMatrix 1 1 * Finsupp.single (-1 : ℤ) (1 : R) z = 0 := by
      intro z
      have hz := congrArg (fun p : L ↦ p.coeff z) heval
      rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_smul,
        AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single,
        AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.add_apply,
        Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, AddMonoidAlgebra.coeff_zero,
        Finsupp.zero_apply] at hz
      exact hz
    have h00 : A.toMatrix 0 0 = 0 := by simpa [Finsupp.single_apply] using hcoeff 1
    have h01 : A.toMatrix 0 1 = 0 := by simpa [Finsupp.single_apply] using hcoeff 0
    have h11 : A.toMatrix 1 1 = 0 := by simpa [Finsupp.single_apply] using hcoeff (-1)
    exact ⟨h00, h01, h11⟩
  · rintro ⟨h00, h01, h11⟩
    rw [← MatrixCoalgebra.sum_smul_stdBasis A]
    simp only [Fin.sum_univ_two, h00, h01, h11, zero_smul, zero_add, add_zero, map_smul]
    rw [matrixCoalgebraToSLBorelCoordinate_stdBasis_one_zero, smul_zero]

/-- Over ANY commutative ring `R`, `matrixCoalgebraToSLBorelCoordinate R` is injective on the
upper-triangular submodule `upperTriangularSubcoalgebraCarrier 2 R`. -/
theorem upperTriangularSubcoalgebra_injective_toSLBorelCoordinate (R : Type u) [CommRing R] :
    Set.InjOn (matrixCoalgebraToSLBorelCoordinate R)
      (upperTriangularSubcoalgebraCarrier 2 R : Set (MatrixCoalgebra (Fin 2) R)) := by
  intro A hA B hB hEq
  have hsub : matrixCoalgebraToSLBorelCoordinate R (A - B) = 0 := by
    rw [map_sub, hEq, sub_self]
  obtain ⟨h00, h01, h11⟩ := (matrixCoalgebraToSLBorelCoordinate_eq_zero_iff (A - B)).mp hsub
  have h10 : (A - B).toMatrix 1 0 = 0 := by
    simp [hA 1 0 (by decide), hB 1 0 (by decide)]
  apply sub_eq_zero.mp
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

private lemma sum_stdBasis_dp {n : ℕ} {R : Type*} [CommSemiring R] (i j : Fin n) :
    (∑ i' : Fin n, ∑ j' : Fin n,
      (MatrixCoalgebra.stdBasis R i j).toMatrix i' j' •
        (if i' ≤ j' then DividedPower.dpBasis R (j'.1 - i'.1) else 0)) =
      if i ≤ j then DividedPower.dpBasis R (j.1 - i.1) else 0 := by
  simp only [MatrixCoalgebra.toMatrix_stdBasis, Matrix.single_apply, ite_smul, one_smul,
    zero_smul]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j] <;>
      [simp; (intro j' _ hj'; simp [hj'.symm]); (intro hj; exact absurd (Finset.mem_univ j) hj)]
  · intro i' _ hi'
    exact Finset.sum_eq_zero fun j' _ ↦ by simp [hi'.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private noncomputable def matrixCoalgebraToDividedPowerLinear (n : ℕ) (R : Type*)
    [CommSemiring R] : MatrixCoalgebra (Fin n) R →ₗ[R] DividedPower R where
  toFun A := ∑ i : Fin n, ∑ j : Fin n,
    A.toMatrix i j • (if i ≤ j then DividedPower.dpBasis R (j.1 - i.1) else 0)
  map_add' A B := by
    simp only [MatrixCoalgebra.add_toMatrix, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r A := by
    simp only [MatrixCoalgebra.smul_toMatrix, Matrix.smul_apply, smul_eq_mul, mul_smul,
      RingHom.id_apply, Finset.smul_sum]

/-- Exact Toeplitz / Jordan-block `R`-coalgebra homomorphism from `MatrixCoalgebra (Fin n) R` into
the divided power coalgebra `DividedPower R`, sending
$e_{i, j} \mapsto x^{(j - i)}$ for $i \le j$ and $0$ for $j < i$. -/
noncomputable def matrixCoalgebraToDividedPower (n : ℕ) (R : Type*) [CommSemiring R] :
    MatrixCoalgebra (Fin n) R →ₗc[R] DividedPower R where
  toLinearMap := matrixCoalgebraToDividedPowerLinear n R
  counit_comp := MatrixCoalgebra.linearMap_ext fun i j ↦ by
    change Coalgebra.counit (R := R) (A := DividedPower R)
      (matrixCoalgebraToDividedPowerLinear n R (MatrixCoalgebra.stdBasis R i j)) =
      Coalgebra.counit (R := R) (MatrixCoalgebra.stdBasis R i j)
    rw [MatrixCoalgebra.counit_stdBasis]
    have hval : matrixCoalgebraToDividedPowerLinear n R (MatrixCoalgebra.stdBasis R i j) =
        if i ≤ j then DividedPower.dpBasis R (j.1 - i.1) else 0 := sum_stdBasis_dp i j
    rw [hval]
    by_cases hij : i ≤ j
    · simp only [hij, ↓reduceIte, DividedPower.counit_dpBasis]
      by_cases h : i = j
      · subst h; simp
      · have hne : j.1 - i.1 ≠ 0 := by
          intro h0
          exact h (Fin.ext (by omega))
        simp [h, hne]
    · simp only [hij, ↓reduceIte, map_zero]
      have hne : i ≠ j := fun h ↦ hij (le_of_eq h)
      simp [hne]
  map_comp_comul := MatrixCoalgebra.linearMap_ext fun i j ↦ by
    change _root_.TensorProduct.map (matrixCoalgebraToDividedPowerLinear n R)
        (matrixCoalgebraToDividedPowerLinear n R)
      (Coalgebra.comul (R := R) (MatrixCoalgebra.stdBasis R i j)) =
      Coalgebra.comul (R := R) (A := DividedPower R)
        (matrixCoalgebraToDividedPowerLinear n R (MatrixCoalgebra.stdBasis R i j))
    have hval : ∀ a b : Fin n,
        matrixCoalgebraToDividedPowerLinear n R (MatrixCoalgebra.stdBasis R a b) =
          if a ≤ b then DividedPower.dpBasis R (b.1 - a.1) else 0 := sum_stdBasis_dp
    rw [hval i j, MatrixCoalgebra.comul_stdBasis, map_sum]
    have hlhs :
        (∑ k : Fin n,
          _root_.TensorProduct.map (matrixCoalgebraToDividedPowerLinear n R)
            (matrixCoalgebraToDividedPowerLinear n R)
            (MatrixCoalgebra.stdBasis R i k ⊗ₜ[R] MatrixCoalgebra.stdBasis R k j)) =
        ∑ k : Fin n,
          (if i ≤ k then DividedPower.dpBasis R (k.1 - i.1) else 0) ⊗ₜ[R]
            (if k ≤ j then DividedPower.dpBasis R (j.1 - k.1) else 0) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [_root_.TensorProduct.map_tmul, hval i k, hval k j]
    rw [hlhs]
    by_cases hij : i ≤ j
    · simp only [hij, ↓reduceIte, DividedPower.comul_dpBasis]
      have hsub :
          (∑ k : Fin n,
            (if i ≤ k then DividedPower.dpBasis R (k.1 - i.1) else 0) ⊗ₜ[R]
              (if k ≤ j then DividedPower.dpBasis R (j.1 - k.1) else 0)) =
          ∑ k ∈ Finset.Icc i j,
            DividedPower.dpBasis R (k.1 - i.1) ⊗ₜ[R] DividedPower.dpBasis R (j.1 - k.1) := by
        symm
        calc ∑ k ∈ Finset.Icc i j,
              DividedPower.dpBasis R (k.1 - i.1) ⊗ₜ[R] DividedPower.dpBasis R (j.1 - k.1)
            = ∑ k ∈ Finset.Icc i j,
                (if i ≤ k then DividedPower.dpBasis R (k.1 - i.1) else 0) ⊗ₜ[R]
                  (if k ≤ j then DividedPower.dpBasis R (j.1 - k.1) else 0) := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              rw [Finset.mem_Icc] at hk
              simp [hk.1, hk.2]
          _ = ∑ k : Fin n,
                (if i ≤ k then DividedPower.dpBasis R (k.1 - i.1) else 0) ⊗ₜ[R]
                  (if k ≤ j then DividedPower.dpBasis R (j.1 - k.1) else 0) := by
              refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
              simp only [Finset.mem_Icc, not_and_or] at hk
              rcases hk with hki | hjk
              · simp [hki]
              · simp [hjk]
      rw [hsub]
      refine Finset.sum_bij (fun k _ ↦ k.1 - i.1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_range]
        have h1 : i.1 ≤ k.1 := hk.1
        have h2 : k.1 ≤ j.1 := hk.2
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_Icc] at hk₁ hk₂
        have h1 : i.1 ≤ k₁.1 := hk₁.1
        have h2 : i.1 ≤ k₂.1 := hk₂.1
        exact Fin.ext (by omega)
      · intro r hr
        rw [Finset.mem_range] at hr
        have hij' : i.1 ≤ j.1 := hij
        refine ⟨⟨i.1 + r, by omega⟩, ?_, by simp⟩
        rw [Finset.mem_Icc]
        exact ⟨Nat.le_add_right _ _, by change i.1 + r ≤ j.1; omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have h1 : i.1 ≤ k.1 := hk.1
        have h2 : k.1 ≤ j.1 := hk.2
        have hsub' : j.1 - k.1 = j.1 - i.1 - (k.1 - i.1) := by omega
        rw [hsub']
    · simp only [hij, ↓reduceIte, map_zero]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hik : i ≤ k
      · have hkj : ¬ k ≤ j := fun h ↦ hij (le_trans hik h)
        simp [hkj]
      · simp [hik]

/-- Definitional formula for `matrixCoalgebraToDividedPower`. -/
theorem matrixCoalgebraToDividedPower_def (n : ℕ) (R : Type*) [CommSemiring R]
    (A : MatrixCoalgebra (Fin n) R) :
    matrixCoalgebraToDividedPower n R A =
      ∑ i : Fin n, ∑ j : Fin n,
        A.toMatrix i j • (if i ≤ j then DividedPower.dpBasis R (j.1 - i.1) else 0) := (rfl)

/-- `matrixCoalgebraToDividedPower` sends `stdBasis R i j` to `dpBasis R (j.1 - i.1)` when
`i ≤ j` and to `0` otherwise. -/
@[simp]
theorem matrixCoalgebraToDividedPower_stdBasis (n : ℕ) (R : Type*) [CommSemiring R]
    (i j : Fin n) :
    matrixCoalgebraToDividedPower n R (MatrixCoalgebra.stdBasis R i j) =
      if i ≤ j then DividedPower.dpBasis R (j.1 - i.1) else 0 :=
  sum_stdBasis_dp i j

/-- `matrixCoalgebraToDividedPower` annihilates `matrixCoalgebraStrictlyLowerCoideal n R`. -/
theorem matrixCoalgebraToDividedPower_eq_zero_of_mem_strictlyLower {n : ℕ} {R : Type*}
    [CommSemiring R] {A : MatrixCoalgebra (Fin n) R}
    (hA : A ∈ matrixCoalgebraStrictlyLowerCoideal n R) :
    matrixCoalgebraToDividedPower n R A = 0 := by
  rw [matrixCoalgebraToDividedPower_def]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hij : i ≤ j
  · rw [hA i j hij, zero_smul]
  · simp [hij]

/-- For `n ≥ 1`, the image of `matrixCoalgebraToDividedPower n R` lands in the degree-`(n - 1)`
truncation subcoalgebra `DividedPower.truncSubcoalgebra R (n - 1)`. -/
theorem matrixCoalgebraToDividedPower_mem_truncSubcoalgebra {n : ℕ} (hn : 1 ≤ n)
    (R : Type*) [CommSemiring R] (A : MatrixCoalgebra (Fin n) R) :
    matrixCoalgebraToDividedPower n R A ∈ DividedPower.truncSubcoalgebra R (n - 1) := by
  rw [← TauCeti.Subcoalgebra.mem_toSubmodule, matrixCoalgebraToDividedPower_def]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
  rw [TauCeti.Subcoalgebra.mem_toSubmodule]
  by_cases hij : i ≤ j
  · simp only [hij, ↓reduceIte, DividedPower.mem_truncSubcoalgebra]
    intro m hm
    rw [DividedPower.coeff_dpBasis, ite_eq_right_iff]
    intro heq
    omega
  · simp only [hij, ↓reduceIte]
    exact zero_mem _

/-- For every `k < n`, `matrixCoalgebraToDividedPower n R` hits `dpBasis R k` on
`stdBasis R ⟨0, _⟩ ⟨k, hk⟩`. -/
theorem matrixCoalgebraToDividedPower_hits_dpBasis {n : ℕ} (R : Type*) [CommSemiring R]
    {k : ℕ} (hk : k < n) :
    matrixCoalgebraToDividedPower n R
      (MatrixCoalgebra.stdBasis R ⟨0, by omega⟩ ⟨k, hk⟩) =
      DividedPower.dpBasis R k := by
  rw [matrixCoalgebraToDividedPower_stdBasis]
  have hle : (⟨0, by omega⟩ : Fin n) ≤ ⟨k, hk⟩ := Nat.zero_le k
  simp [hle]

/-- For `n ≥ 1`, the linear range of `matrixCoalgebraToDividedPower n R` is exactly the
truncation subcoalgebra `DividedPower.truncSubcoalgebra R (n - 1)`. -/
theorem matrixCoalgebraToDividedPower_range_eq_truncSubcoalgebra {n : ℕ} (hn : 1 ≤ n)
    (R : Type*) [CommSemiring R] :
    LinearMap.range (matrixCoalgebraToDividedPower n R).toLinearMap =
      (DividedPower.truncSubcoalgebra R (n - 1)).toSubmodule := by
  apply le_antisymm
  · rintro _ ⟨A, rfl⟩
    exact matrixCoalgebraToDividedPower_mem_truncSubcoalgebra hn R A
  · rw [DividedPower.truncSubcoalgebra_toSubmodule, Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    rw [Finset.mem_coe, Finset.mem_Iic] at hk
    exact ⟨MatrixCoalgebra.stdBasis R ⟨0, by omega⟩ ⟨k, by omega⟩,
      matrixCoalgebraToDividedPower_hits_dpBasis R (by omega)⟩

/-- Dual `R`-algebra homomorphism `PowerSeries R →ₐ[R] Matrix (Fin n) (Fin n) R` induced by
`matrixCoalgebraToDividedPower n R` via `DividedPower.convDualAlgEquiv` and
`MatrixCoalgebra.convDualAlgEquiv`. -/
noncomputable def dividedPowerToToeplitzAlgHom (n : ℕ) (R : Type*) [CommSemiring R] :
    PowerSeries R →ₐ[R] Matrix (Fin n) (Fin n) R :=
  ((MatrixCoalgebra.convDualAlgEquiv (Fin n) R).toAlgHom.comp
    (matrixCoalgebraToDividedPower n R).convPrecomp).comp
    (DividedPower.convDualAlgEquiv R).symm.toAlgHom

/-- Definitional factorization of `dividedPowerToToeplitzAlgHom`. -/
theorem dividedPowerToToeplitzAlgHom_def (n : ℕ) (R : Type*) [CommSemiring R] :
    dividedPowerToToeplitzAlgHom n R =
      ((MatrixCoalgebra.convDualAlgEquiv (Fin n) R).toAlgHom.comp
        (matrixCoalgebraToDividedPower n R).convPrecomp).comp
        (DividedPower.convDualAlgEquiv R).symm.toAlgHom := (rfl)

/-- Pulling back a formal power series `F : PowerSeries R` along `matrixCoalgebraToDividedPower`
yields the upper-triangular Toeplitz matrix `(i, j) ↦ if i ≤ j then coeff (j - i) F else 0`. -/
@[simp]
theorem dividedPowerToToeplitzAlgHom_apply (n : ℕ) (R : Type*) [CommSemiring R]
    (F : PowerSeries R) (i j : Fin n) :
    dividedPowerToToeplitzAlgHom n R F i j =
      if i ≤ j then PowerSeries.coeff (j.1 - i.1) F else 0 := by
  rw [dividedPowerToToeplitzAlgHom_def]
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, MatrixCoalgebra.convDualAlgEquiv_apply]
  change ((DividedPower.convDualAlgEquiv R).symm F).ofConv
    (matrixCoalgebraToDividedPower n R (MatrixCoalgebra.stdBasis R i j)) = _
  rw [matrixCoalgebraToDividedPower_stdBasis]
  by_cases hij : i ≤ j
  · simp only [hij, ↓reduceIte]
    exact DividedPower.convDualAlgEquiv_symm_apply_dpBasis F (j.1 - i.1)
  · simp [hij]

/-- Explicit `2 × 2` unipotent transvection formula: pulling back `1 + C b * X` along
`matrixCoalgebraToDividedPower 2 R` gives the upper-triangular transvection `!![1, b; 0, 1]`,
matching `SL2Borel.mk 1 b`. -/
theorem dividedPowerToToeplitzAlgHom_two_unipotent (R : Type u) [CommRing R] (b : R) :
    dividedPowerToToeplitzAlgHom 2 R (1 + PowerSeries.C b * PowerSeries.X) =
      (TauCeti.SL2Borel.mk (1 : Rˣ) b : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  rw [dividedPowerToToeplitzAlgHom_apply, TauCeti.SL2Borel.coe_mk]
  fin_cases i <;> fin_cases j <;> simp

/-- For `n = 2`, the convolution-dual pullback of `1 + C b * X` along
`matrixCoalgebraToDividedPower 2 R` agrees with the Borel point pullback of `SL2Borel.mk 1 b`. -/
theorem dividedPower_convPrecomp_unipotent_eq_slBorelPoint (R : Type u) [CommRing R] (b : R) :
    (matrixCoalgebraToDividedPower 2 R).convPrecomp
      ((DividedPower.convDualAlgEquiv R).symm (1 + PowerSeries.C b * PowerSeries.X)) =
      slBorelPointToMatrixConvDual R
        ((TauCeti.SpecialLinear.Borel.pointsMulEquiv (R := R) (A := R)).symm
          (TauCeti.SL2Borel.mk (1 : Rˣ) b)) := by
  apply (MatrixCoalgebra.convDualAlgEquiv (Fin 2) R).injective
  rw [slBorelPointToMatrixConvDual_convDualAlgEquiv, MulEquiv.apply_symm_apply]
  exact dividedPowerToToeplitzAlgHom_two_unipotent R b

/-- Concrete non-vacuity witness over `ℤ`: pulling back `1 + PowerSeries.X` along
`matrixCoalgebraToDividedPower 2 ℤ` yields the integral unipotent transvection
`!![1, 1; 0, 1] ∈ SL2Borel ℤ` with `(1, 0)`-entry `0` and determinant `1`. -/
theorem dividedPowerToToeplitzAlgHom_two_int_witness :
    dividedPowerToToeplitzAlgHom 2 ℤ (1 + PowerSeries.X) = !![(1 : ℤ), 1; 0, 1] ∧
      dividedPowerToToeplitzAlgHom 2 ℤ (1 + PowerSeries.X) =
        (TauCeti.SL2Borel.mk (1 : ℤˣ) (1 : ℤ) : Matrix (Fin 2) (Fin 2) ℤ) ∧
      (dividedPowerToToeplitzAlgHom 2 ℤ (1 + PowerSeries.X)) 1 0 = 0 ∧
      (dividedPowerToToeplitzAlgHom 2 ℤ (1 + PowerSeries.X)).det = 1 := by
  have h1 : (1 + PowerSeries.X : PowerSeries ℤ) = 1 + PowerSeries.C (1 : ℤ) * PowerSeries.X := by
    simp
  have hBorel :
      dividedPowerToToeplitzAlgHom 2 ℤ (1 + PowerSeries.X) =
        (TauCeti.SL2Borel.mk (1 : ℤˣ) (1 : ℤ) : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [h1]
    exact dividedPowerToToeplitzAlgHom_two_unipotent ℤ 1
  refine ⟨?_, hBorel, ?_, ?_⟩
  · rw [hBorel, TauCeti.SL2Borel.coe_mk]
    simp
  · rw [hBorel]
    exact TauCeti.SL2Borel.apply_one_zero (TauCeti.SL2Borel.mk (1 : ℤˣ) (1 : ℤ))
  · rw [hBorel]
    exact (TauCeti.SL2Borel.mk (1 : ℤˣ) (1 : ℤ) : Matrix.SpecialLinearGroup (Fin 2) ℤ).prop

end UpperTriangularAndDividedPower

end Algebra.SLHopfBicrossedInterop
