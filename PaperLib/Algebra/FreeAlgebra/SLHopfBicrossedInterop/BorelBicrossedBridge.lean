module

public import Mathlib.RingTheory.Coalgebra.Primitive
public import PaperLib.Algebra.HopfAlgebra.BicrossedFactorization
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Borel.Basic

import PaperLib.RingTheory.TensorProduct.FiniteType
import Mathlib.Algebra.Polynomial.AlgebraMap
import TauCeti.Algebra.Bialgebra.GroupLike.Evaluation
import TauCeti.Algebra.HopfAlgebra.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.Basic

/-!
# Special Linear and Borel Coordinate Hopf Algebras and Bicrossed Products

This module develops the coordinate-generator calculus, Hopf-ideal quotient factorization,
bicrossed lifting, and finite-type product witnesses bridging `SpecialLinear`,
`SpecialLinear.Borel`, and `Bialgebra.BicrossedProduct` over an arbitrary commutative ring `R`:

1. **`SL_n` and `SL_2` Borel coordinate generators and Hopf-ideal factorization**:
   defines `slCoordinateEntry`, `slGenericMatrix`, and `slBorelCoordinateEntry` with explicit
   counit, comultiplication, determinant, adjugate antipode, group-like, skew-primitive, and
   point-evaluation laws, together with the universal factorization
   `slBorelQuotient_coordinateMap_factor` and the composite `GL_2 -> SL_2 -> B_2` diagram.
2. **Bicrossed universal lifting and `SL_2` Borel factorization**:
   proves general commutativity and postcomposition naturality criteria for `IsBicrossedPair`,
   `lift`, and `bialgLift`, establishes `slBorel_bicrossedLift_compat`, constructs the torus
   bialgebra homomorphism `slBorelTorusBialgHom` and unipotent polynomial lifts (including the
   weight-`-2` comultiplication of `x_{11} x_{01}`), and identifies `O(B_2)` as an algebra with
   `R[Z] ⊗_R R[X]` and a trivial bicrossed product via evaluation on `SL2Borel`.
3. **Finite-type `SL_n` coordinate Hopf algebras and separation witnesses**:
   connects `SpecialLinear.finiteTypeCoordinateHopfAlgebra` with `trivialBialgEquiv` in
   `finiteTypeSLCoordinate_bicrossedTrivial_witness` and provides concrete separation witnesses
   over `ℤ` and `ℚ`.
-/

public section

open CategoryTheory WithConv
open scoped Coalgebra TensorProduct MatrixGroups

namespace Algebra.SLHopfBicrossedInterop

universe u v w uB uC

/-! ### Section 1: `SL_n` and `SL_2` Borel Coordinate Generators and Hopf-Ideal Factorization -/

section SLGenerators

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The `(i, j)` coordinate generator of `SpecialLinear.coordinateHopfAlgebra R n`, obtained as
the quotient image of the localized general-linear coordinate `GeneralLinear.genericMatrix`. -/
noncomputable def slCoordinateEntry (i j : Fin n) :
    TauCeti.SpecialLinear.coordinateHopfAlgebra R n :=
  (TauCeti.SpecialLinear.coordinateMap R n).hom (TauCeti.GeneralLinear.genericMatrix R n i j)

/-- Unfolding equation for `slCoordinateEntry`. -/
theorem slCoordinateEntry_def (i j : Fin n) :
    slCoordinateEntry R n i j =
      (TauCeti.SpecialLinear.coordinateMap R n).hom
        (TauCeti.GeneralLinear.genericMatrix R n i j) := by
  rw [slCoordinateEntry]

/-- The generic `n × n` matrix of coordinate entries in `O(SL_n)`. -/
noncomputable def slGenericMatrix :
    Matrix (Fin n) (Fin n) (TauCeti.SpecialLinear.coordinateHopfAlgebra R n) :=
  Matrix.of (slCoordinateEntry R n)

/-- Unfolding equation for `slGenericMatrix`. -/
theorem slGenericMatrix_def :
    slGenericMatrix R n =
      (TauCeti.GeneralLinear.genericMatrix R n).map
        (TauCeti.SpecialLinear.coordinateMap R n).hom := by
  ext i j
  rw [slGenericMatrix, Matrix.of_apply, Matrix.map_apply, slCoordinateEntry_def]

/-- Entrywise evaluation of `slGenericMatrix`. -/
@[simp, grind =]
theorem slGenericMatrix_apply (i j : Fin n) :
    slGenericMatrix R n i j = slCoordinateEntry R n i j := by
  rw [slGenericMatrix, Matrix.of_apply]

/-- The generic matrix of `O(SL_n)` has determinant `1`. -/
@[simp]
theorem slGenericMatrix_det : (slGenericMatrix R n).det = 1 := by
  rw [slGenericMatrix_def]
  exact TauCeti.SpecialLinear.det_map_genericMatrix_coordinateMap R n

/-- The counit of `O(SL_n)` evaluates `slCoordinateEntry R n i j` to the Kronecker delta. -/
@[simp]
theorem slCoordinateEntry_counit (i j : Fin n) :
    Coalgebra.counit (R := R) (slCoordinateEntry R n i j) = if i = j then 1 else 0 := by
  rw [slCoordinateEntry_def]
  have hc : Coalgebra.counit (R := R) ((TauCeti.SpecialLinear.coordinateMap R n).hom
        (TauCeti.GeneralLinear.genericMatrix R n i j)) =
      Coalgebra.counit (R := R) (TauCeti.GeneralLinear.genericMatrix R n i j) :=
    LinearMap.congr_fun
      (TauCeti.SpecialLinear.coordinateMap R n).hom.toCoalgHom.counit_comp _
  rw [hc, TauCeti.GeneralLinear.genericMatrix_apply,
    TauCeti.GeneralLinear.coordinateHopfAlgebra_counit_X]

/-- Comultiplication on `O(SL_n)` sends `slCoordinateEntry R n i j` to
`∑ k, x_{ik} ⊗ₜ x_{kj}`. -/
@[simp]
theorem slCoordinateEntry_comul (i j : Fin n) :
    Coalgebra.comul (R := R) (slCoordinateEntry R n i j) =
      ∑ k : Fin n, slCoordinateEntry R n i k ⊗ₜ[R] slCoordinateEntry R n k j := by
  rw [slCoordinateEntry_def]
  have hcomul : Coalgebra.comul (R := R) ((TauCeti.SpecialLinear.coordinateMap R n).hom
        (TauCeti.GeneralLinear.genericMatrix R n i j)) =
      _root_.TensorProduct.map (TauCeti.SpecialLinear.coordinateMap R n).hom.toLinearMap
        (TauCeti.SpecialLinear.coordinateMap R n).hom.toLinearMap
        (Coalgebra.comul (R := R) (TauCeti.GeneralLinear.genericMatrix R n i j)) :=
    (LinearMap.congr_fun
      (TauCeti.SpecialLinear.coordinateMap R n).hom.toCoalgHom.map_comp_comul _).symm
  rw [hcomul, TauCeti.GeneralLinear.genericMatrix_apply,
    TauCeti.GeneralLinear.coordinateHopfAlgebra_comul_X, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [_root_.TensorProduct.map_tmul]
  simp only [← TauCeti.GeneralLinear.genericMatrix_apply]; rfl

/-- The antipode on `O(SL_n)` sends `slCoordinateEntry R n i j` to the `(i, j)` entry of the
adjugate of `slGenericMatrix R n`. -/
@[simp]
theorem slCoordinateEntry_antipode (i j : Fin n) :
    HopfAlgebra.antipode R (slCoordinateEntry R n i j) = (slGenericMatrix R n).adjugate i j := by
  rw [slCoordinateEntry_def, ← BialgHomClass.map_antipode]
  have hmat := congrFun (congrFun (TauCeti.GeneralLinear.map_antipode_genericMatrix R n) i) j
  rw [Matrix.map_apply, HopfAlgebra.antipodeAlgHom_apply] at hmat
  rw [hmat]
  change ((TauCeti.GeneralLinear.genericMatrix R n)⁻¹).map
      (TauCeti.SpecialLinear.coordinateMap R n).hom.toAlgHom i j = _
  rw [TauCeti.GeneralLinear.map_inv_genericMatrix, BialgHom.coe_toAlgHom,
    ← slGenericMatrix_def, Matrix.inv_def, slGenericMatrix_det, Ring.inverse_one, one_smul]

/-- The counit algebra homomorphism sends `slGenericMatrix R n` to the identity matrix. -/
@[simp]
theorem slGenericMatrix_map_counit :
    (slGenericMatrix R n).map (Bialgebra.counitAlgHom R _) = 1 := by
  ext i j
  rw [Matrix.map_apply, slGenericMatrix_apply, Bialgebra.counitAlgHom_apply,
    slCoordinateEntry_counit, Matrix.one_apply]

/-- The comultiplication algebra homomorphism sends `slGenericMatrix R n` to the matrix product
of its left and right tensor inclusions. -/
@[simp]
theorem slGenericMatrix_map_comul :
    (slGenericMatrix R n).map (Bialgebra.comulAlgHom R _) =
      (slGenericMatrix R n).map (Algebra.TensorProduct.includeLeft (R := R) (S := R)) *
        (slGenericMatrix R n).map (Algebra.TensorProduct.includeRight (R := R)) := by
  ext i j
  rw [Matrix.map_apply, slGenericMatrix_apply, Bialgebra.comulAlgHom_apply,
    slCoordinateEntry_comul, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul]

/-- The antipode algebra homomorphism sends `slGenericMatrix R n` to its adjugate. -/
@[simp]
theorem slGenericMatrix_map_antipode :
    (slGenericMatrix R n).map (HopfAlgebra.antipodeAlgHom (R := R)
      (A := TauCeti.SpecialLinear.coordinateHopfAlgebra R n)) = (slGenericMatrix R n).adjugate := by
  ext i j
  rw [Matrix.map_apply, slGenericMatrix_apply, HopfAlgebra.antipodeAlgHom_apply,
    slCoordinateEntry_antipode]

/-- The entries `slCoordinateEntry R n i j` generate `SpecialLinear.coordinateHopfAlgebra R n`
as an `R`-algebra. -/
theorem slCoordinateEntry_adjoin_eq_top :
    Algebra.adjoin R (Set.range fun ij : Fin n × Fin n ↦ slCoordinateEntry R n ij.1 ij.2) = ⊤ := by
  have hr :
      (Set.range fun ij : Fin n × Fin n ↦ slCoordinateEntry R n ij.1 ij.2) =
        Set.range fun ij : Fin n × Fin n ↦
          (TauCeti.GeneralLinear.genericMatrix R n).map
            (TauCeti.SpecialLinear.coordinateMap R n).hom ij.1 ij.2 := by
    simp only [slCoordinateEntry_def, Matrix.map_apply]
  rw [hr]
  exact TauCeti.SpecialLinear.adjoin_range_map_genericMatrix R n

/-- For `n = 2`, the `(1, 0)` coordinate entry is `SpecialLinear.Borel.lowerLeftCoordinate R`. -/
theorem slCoordinateEntry_one_zero_eq_lowerLeftCoordinate :
    slCoordinateEntry R 2 1 0 = TauCeti.SpecialLinear.Borel.lowerLeftCoordinate R := by
  rw [slCoordinateEntry_def, TauCeti.SpecialLinear.Borel.lowerLeftCoordinate_def,
    TauCeti.GeneralLinear.Borel.lowerLeftCoordinate_def, TauCeti.GeneralLinear.genericMatrix_apply]

section SLPoints

variable {A : Type w} [CommRing A] [Algebra R A]

/-- Evaluating the `SL_n` point attached to `M : SL(n, A)` on `slCoordinateEntry R n i j` returns
`M i j`. -/
@[simp]
theorem slCoordinateEntry_pointsMulEquiv_symm
    (M : Matrix.SpecialLinearGroup (Fin n) A) (i j : Fin n) :
    ((TauCeti.SpecialLinear.pointsMulEquiv (R := R) (A := A) n).symm M).ofConv
        (slCoordinateEntry R n i j) = M i j := by
  rw [slCoordinateEntry_def]
  exact TauCeti.SpecialLinear.ofConv_pointsMulEquiv_symm_genericMatrix R n M i j

/-- Evaluating an `SL_n(A)` point `g` on `slCoordinateEntry R n i j` gives the `(i, j)` matrix
entry of `SpecialLinear.pointsMulEquiv n g`. -/
@[simp]
theorem slCoordinateEntry_pointsMulEquiv_eval
    (g : TauCeti.HopfAlgebra.points (R := R)
      (H := TauCeti.SpecialLinear.coordinateHopfAlgebra R n) (CommAlgCat.of R A))
    (i j : Fin n) :
    g.ofConv (slCoordinateEntry R n i j) = (TauCeti.SpecialLinear.pointsMulEquiv
      (R := R) (A := A) n g : Matrix (Fin n) (Fin n) A) i j := by
  rw [slCoordinateEntry_def]
  exact (TauCeti.SpecialLinear.coe_pointsMulEquiv_apply R n g i j).symm

/-- Entrywise application of the `SL_n` point attached to `M` recovers `M` from
`slGenericMatrix`. -/
@[simp]
theorem slGenericMatrix_map_pointsMulEquiv_symm (M : Matrix.SpecialLinearGroup (Fin n) A) :
    (slGenericMatrix R n).map
        ((TauCeti.SpecialLinear.pointsMulEquiv (R := R) (A := A) n).symm M).ofConv =
      (M : Matrix (Fin n) (Fin n) A) := by
  ext i j
  rw [Matrix.map_apply, slGenericMatrix_apply, slCoordinateEntry_pointsMulEquiv_symm]

end SLPoints

end SLGenerators

section SL2BorelGenerators

variable (R : Type u) [CommRing R]

/-- The `(i, j)` matrix coordinate entry in the `SL_2` Borel coordinate Hopf algebra
`SpecialLinear.Borel.coordinateHopfAlgebra R`. -/
noncomputable def slBorelCoordinateEntry (i j : Fin 2) :
    TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R :=
  (TauCeti.SpecialLinear.Borel.coordinateMap R).hom (slCoordinateEntry R 2 i j)

/-- Unfolding equation for `slBorelCoordinateEntry`. -/
theorem slBorelCoordinateEntry_def (i j : Fin 2) :
    slBorelCoordinateEntry R i j =
      (TauCeti.SpecialLinear.Borel.coordinateMap R).hom (slCoordinateEntry R 2 i j) := by
  rw [slBorelCoordinateEntry]

/-- The lower-left coordinate entry vanishes in `O(B_2)`. -/
@[simp]
theorem slBorelCoordinateEntry_one_zero : slBorelCoordinateEntry R 1 0 = 0 := by
  rw [slBorelCoordinateEntry_def, slCoordinateEntry_one_zero_eq_lowerLeftCoordinate,
    TauCeti.SpecialLinear.Borel.coordinateMap_lowerLeftCoordinate]

/-- Determinant-one relation in `O(B_2)`: `x_{00} * x_{11} = 1`. -/
@[simp]
theorem slBorelCoordinateEntry_zero_zero_mul_one_one :
    slBorelCoordinateEntry R 0 0 * slBorelCoordinateEntry R 1 1 = 1 := by
  have hdet := congrArg (TauCeti.SpecialLinear.Borel.coordinateMap R).hom
    (slGenericMatrix_det R 2)
  rw [map_one, Matrix.det_fin_two, map_sub, map_mul, map_mul] at hdet
  simp only [slGenericMatrix_apply] at hdet
  change slBorelCoordinateEntry R 0 0 * slBorelCoordinateEntry R 1 1 -
      slBorelCoordinateEntry R 0 1 * slBorelCoordinateEntry R 1 0 = 1 at hdet
  rw [slBorelCoordinateEntry_one_zero, mul_zero, sub_zero] at hdet
  exact hdet

/-- Determinant-one relation in `O(B_2)`: `x_{11} * x_{00} = 1`. -/
@[simp]
theorem slBorelCoordinateEntry_one_one_mul_zero_zero :
    slBorelCoordinateEntry R 1 1 * slBorelCoordinateEntry R 0 0 = 1 := by
  rw [mul_comm, slBorelCoordinateEntry_zero_zero_mul_one_one]

/-- Counit evaluation on `slBorelCoordinateEntry`. -/
@[simp]
theorem slBorelCoordinateEntry_counit (i j : Fin 2) :
    Coalgebra.counit (R := R) (slBorelCoordinateEntry R i j) = if i = j then 1 else 0 := by
  rw [slBorelCoordinateEntry_def]
  have hc := LinearMap.congr_fun
    (TauCeti.SpecialLinear.Borel.coordinateMap R).hom.toCoalgHom.counit_comp
    (slCoordinateEntry R 2 i j)
  change Coalgebra.counit (R := R) ((TauCeti.SpecialLinear.Borel.coordinateMap R).hom
    (slCoordinateEntry R 2 i j)) = Coalgebra.counit (R := R) (slCoordinateEntry R 2 i j) at hc
  rw [hc, slCoordinateEntry_counit]

private lemma slBorel_comul_entry (i j : Fin 2) :
    Coalgebra.comul (R := R) (slBorelCoordinateEntry R i j) =
      ∑ k : Fin 2, slBorelCoordinateEntry R i k ⊗ₜ[R] slBorelCoordinateEntry R k j := by
  rw [slBorelCoordinateEntry_def]
  have hcomul : Coalgebra.comul (R := R)
        ((TauCeti.SpecialLinear.Borel.coordinateMap R).hom (slCoordinateEntry R 2 i j)) =
      _root_.TensorProduct.map
        (TauCeti.SpecialLinear.Borel.coordinateMap R).hom.toLinearMap
        (TauCeti.SpecialLinear.Borel.coordinateMap R).hom.toLinearMap
        (Coalgebra.comul (R := R) (slCoordinateEntry R 2 i j)) :=
    (LinearMap.congr_fun
      (TauCeti.SpecialLinear.Borel.coordinateMap R).hom.toCoalgHom.map_comp_comul _).symm
  rw [hcomul, slCoordinateEntry_comul, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [_root_.TensorProduct.map_tmul]; rfl

/-- Comultiplication of `x_{00}` in `O(B_2)`. -/
@[simp]
theorem slBorelCoordinateEntry_zero_zero_comul :
    Coalgebra.comul (R := R) (slBorelCoordinateEntry R 0 0) =
      slBorelCoordinateEntry R 0 0 ⊗ₜ[R] slBorelCoordinateEntry R 0 0 := by
  rw [slBorel_comul_entry, Fin.sum_univ_two, slBorelCoordinateEntry_one_zero,
    _root_.TensorProduct.tmul_zero, add_zero]

/-- Comultiplication of `x_{11}` in `O(B_2)`. -/
@[simp]
theorem slBorelCoordinateEntry_one_one_comul :
    Coalgebra.comul (R := R) (slBorelCoordinateEntry R 1 1) =
      slBorelCoordinateEntry R 1 1 ⊗ₜ[R] slBorelCoordinateEntry R 1 1 := by
  rw [slBorel_comul_entry, Fin.sum_univ_two, slBorelCoordinateEntry_one_zero,
    _root_.TensorProduct.zero_tmul, zero_add]

/-- Comultiplication of `x_{01}` in `O(B_2)`. -/
@[simp]
theorem slBorelCoordinateEntry_zero_one_comul :
    Coalgebra.comul (R := R) (slBorelCoordinateEntry R 0 1) =
      slBorelCoordinateEntry R 0 0 ⊗ₜ[R] slBorelCoordinateEntry R 0 1 +
        slBorelCoordinateEntry R 0 1 ⊗ₜ[R] slBorelCoordinateEntry R 1 1 := by
  rw [slBorel_comul_entry, Fin.sum_univ_two]

/-- The upper-left coordinate `x_{00}` is group-like in `O(B_2)`. -/
theorem isGroupLikeElem_slBorelCoordinateEntry_zero_zero :
    IsGroupLikeElem R (slBorelCoordinateEntry R 0 0) where
  counit_eq_one := by rw [slBorelCoordinateEntry_counit]; simp
  comul_eq_tmul_self := slBorelCoordinateEntry_zero_zero_comul R

/-- The lower-right coordinate `x_{11}` is group-like in `O(B_2)`. -/
theorem isGroupLikeElem_slBorelCoordinateEntry_one_one :
    IsGroupLikeElem R (slBorelCoordinateEntry R 1 1) where
  counit_eq_one := by rw [slBorelCoordinateEntry_counit]; simp
  comul_eq_tmul_self := slBorelCoordinateEntry_one_one_comul R

/-- The upper-right coordinate `x_{01}` is `(x_{00}, x_{11})`-skew-primitive in `O(B_2)`. -/
theorem isSkewPrimitiveElem_slBorelCoordinateEntry_zero_one :
    Coalgebra.IsSkewPrimitiveElem R
      (slBorelCoordinateEntry R 0 0) (slBorelCoordinateEntry R 1 1)
      (slBorelCoordinateEntry R 0 1) where
  counit_eq_zero := by rw [slBorelCoordinateEntry_counit]; simp
  comul_eq_tmul_add_tmul := slBorelCoordinateEntry_zero_one_comul R

/-- Explicit antipode on `x_{00}` in `O(B_2)`: `S(x_{00}) = x_{11}`. -/
@[simp]
theorem slBorelCoordinateEntry_antipode_zero_zero :
    HopfAlgebra.antipode R (slBorelCoordinateEntry R 0 0) = slBorelCoordinateEntry R 1 1 := by
  rw [slBorelCoordinateEntry_def, ← BialgHomClass.map_antipode,
    slCoordinateEntry_antipode, Matrix.adjugate_fin_two]
  simp [slBorelCoordinateEntry_def]

/-- Explicit antipode on `x_{11}` in `O(B_2)`: `S(x_{11}) = x_{00}`. -/
@[simp]
theorem slBorelCoordinateEntry_antipode_one_one :
    HopfAlgebra.antipode R (slBorelCoordinateEntry R 1 1) = slBorelCoordinateEntry R 0 0 := by
  rw [slBorelCoordinateEntry_def, ← BialgHomClass.map_antipode,
    slCoordinateEntry_antipode, Matrix.adjugate_fin_two]
  simp [slBorelCoordinateEntry_def]

/-- Explicit antipode on `x_{01}` in `O(B_2)`: `S(x_{01}) = -x_{01}`. -/
@[simp]
theorem slBorelCoordinateEntry_antipode_zero_one :
    HopfAlgebra.antipode R (slBorelCoordinateEntry R 0 1) = -slBorelCoordinateEntry R 0 1 := by
  rw [slBorelCoordinateEntry_def, ← BialgHomClass.map_antipode,
    slCoordinateEntry_antipode, Matrix.adjugate_fin_two]
  change (TauCeti.SpecialLinear.Borel.coordinateMap R).hom (-slGenericMatrix R 2 0 1) =
    -slBorelCoordinateEntry R 0 1
  rw [map_neg, slGenericMatrix_apply, ← slBorelCoordinateEntry_def]

/-- Explicit antipode on `x_{10}` in `O(B_2)`: `S(x_{10}) = 0`. -/
theorem slBorelCoordinateEntry_antipode_one_zero :
    HopfAlgebra.antipode R (slBorelCoordinateEntry R 1 0) = 0 := by
  rw [slBorelCoordinateEntry_one_zero, map_zero]

/-- The three entries `x_{00}`, `x_{11}`, and `x_{01}` generate `O(B_2)` as an `R`-algebra. -/
theorem slBorelCoordinateEntry_adjoin_eq_top :
    Algebra.adjoin R
      ({slBorelCoordinateEntry R 0 0, slBorelCoordinateEntry R 1 1,
        slBorelCoordinateEntry R 0 1} :
        Set (TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R)) = ⊤ := by
  let q := (TauCeti.SpecialLinear.Borel.coordinateMap R).hom.toAlgHom
  have hq : Function.Surjective q := CommHopfAlgCat.mkQuotient_surjective _ _
  have himage := congrArg (Subalgebra.map q) (slCoordinateEntry_adjoin_eq_top R 2)
  rw [Algebra.map_top, (AlgHom.range_eq_top q).mpr hq, ← Algebra.adjoin_image] at himage
  rw [← top_le_iff, ← himage, Algebra.adjoin_le_iff]
  rintro _ ⟨_, ⟨⟨i, j⟩, rfl⟩, rfl⟩
  change slBorelCoordinateEntry R i j ∈ _
  fin_cases i <;> fin_cases j
  · exact Algebra.subset_adjoin (by simp)
  · exact Algebra.subset_adjoin (by simp)
  · change slBorelCoordinateEntry R 1 0 ∈ _
    rw [slBorelCoordinateEntry_one_zero]; exact Subalgebra.zero_mem _
  · exact Algebra.subset_adjoin (by simp)

section SL2BorelPoints

variable {A : Type w} [CommRing A] [Algebra R A]

/-- Evaluating the `B_2` point attached to `g : SL2Borel A` on `slBorelCoordinateEntry R i j`
returns `(g : Matrix (Fin 2) (Fin 2) A) i j`. -/
@[simp]
theorem slBorelCoordinateEntry_pointsMulEquiv_symm (g : TauCeti.SL2Borel A) (i j : Fin 2) :
    ((TauCeti.SpecialLinear.Borel.pointsMulEquiv (R := R) (A := A)).symm g).ofConv
        (slBorelCoordinateEntry R i j) = (g : Matrix (Fin 2) (Fin 2) A) i j := by
  have hq := (TauCeti.CommHopfAlgCat.quotientPointsHom_apply_apply
    (TauCeti.SpecialLinear.coordinateHopfAlgebra R 2)
    (TauCeti.SpecialLinear.Borel.definingHopfIdeal R) (CommAlgCat.of R A)
    ((TauCeti.SpecialLinear.Borel.pointsMulEquiv (R := R) (A := A)).symm g)
    (slCoordinateEntry R 2 i j)).symm
  change ((TauCeti.SpecialLinear.Borel.pointsMulEquiv (R := R) (A := A)).symm g).ofConv
      (slBorelCoordinateEntry R i j) = _ at hq
  rw [hq, TauCeti.SpecialLinear.Borel.quotientPointsHom_pointsMulEquiv_symm,
    slCoordinateEntry_pointsMulEquiv_symm]

/-- Evaluating the `B_2` point attached to `SL2Borel.mk t u` on `slBorelCoordinateEntry`. -/
@[simp]
theorem slBorelCoordinateEntry_pointsMulEquiv_symm_mk (t : Aˣ) (u : A) (i j : Fin 2) :
    ((TauCeti.SpecialLinear.Borel.pointsMulEquiv (R := R) (A := A)).symm
        (TauCeti.SL2Borel.mk t u)).ofConv (slBorelCoordinateEntry R i j) =
      (!![(t : A), u; 0, ((t⁻¹ : Aˣ) : A)] : Matrix (Fin 2) (Fin 2) A) i j := by
  rw [slBorelCoordinateEntry_pointsMulEquiv_symm, TauCeti.SL2Borel.coe_mk]

/-- Evaluating an arbitrary `B_2(A)` point `f` on `slBorelCoordinateEntry R i j` returns the
`(i, j)` matrix entry of `SpecialLinear.Borel.pointsMulEquiv f`. -/
@[simp]
theorem slBorelCoordinateEntry_pointsMulEquiv_eval
    (f : TauCeti.HopfAlgebra.points (R := R)
      (H := TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R) (CommAlgCat.of R A))
    (i j : Fin 2) :
    f.ofConv (slBorelCoordinateEntry R i j) =
      ((TauCeti.SpecialLinear.Borel.pointsMulEquiv (R := R) (A := A) f :
        Matrix.SpecialLinearGroup (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) i j := by
  conv_lhs =>
    rw [← (TauCeti.SpecialLinear.Borel.pointsMulEquiv (R := R) (A := A)).symm_apply_apply f]
  rw [slBorelCoordinateEntry_pointsMulEquiv_symm]

end SL2BorelPoints

end SL2BorelGenerators

section HopfIdealFactorization

section ImplicitR

variable {R : Type u} [CommRing R]

/-- A ring homomorphism out of `O(SL_2)` kills the Borel defining Hopf ideal iff it kills
`SpecialLinear.Borel.lowerLeftCoordinate R`. -/
theorem slBorelQuotient_definingHopfIdeal_le_ker_iff {S : Type*} [Ring S]
    (f : TauCeti.SpecialLinear.coordinateHopfAlgebra R 2 →+* S) :
    (TauCeti.SpecialLinear.Borel.definingHopfIdeal R).toIdeal ≤ RingHom.ker f ↔
      f (TauCeti.SpecialLinear.Borel.lowerLeftCoordinate R) = 0 := by
  rw [TauCeti.SpecialLinear.Borel.definingHopfIdeal_toIdeal,
    Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]

/-- Universal Hopf-algebra lift out of `O(B_2)` induced by a morphism
`f : SpecialLinear.coordinateHopfAlgebra R 2 ⟶ K` killing `lowerLeftCoordinate R`. -/
noncomputable def slBorelQuotientLift {K : _root_.CommHopfAlgCat.{u} R}
    (f : TauCeti.SpecialLinear.coordinateHopfAlgebra R 2 ⟶ K)
    (hf : f.hom (TauCeti.SpecialLinear.Borel.lowerLeftCoordinate R) = 0) :
    TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R ⟶ K :=
  TauCeti.CommHopfAlgCat.liftQuotient (TauCeti.SpecialLinear.Borel.definingHopfIdeal R) f
    ((slBorelQuotient_definingHopfIdeal_le_ker_iff f.hom.toAlgHom.toRingHom).mpr hf)

/-- The universal lift `slBorelQuotientLift` factors `f` through `Borel.coordinateMap R`. -/
@[simp]
theorem slBorelQuotient_coordinateMap_comp_lift {K : _root_.CommHopfAlgCat.{u} R}
    (f : TauCeti.SpecialLinear.coordinateHopfAlgebra R 2 ⟶ K)
    (hf : f.hom (TauCeti.SpecialLinear.Borel.lowerLeftCoordinate R) = 0) :
    TauCeti.SpecialLinear.Borel.coordinateMap R ≫ slBorelQuotientLift f hf = f :=
  CommHopfAlgCat.mkQuotient_comp_liftQuotient _ _ _

/-- Uniqueness of the Hopf-algebra morphism out of `O(B_2)` factoring `f`. -/
theorem slBorelQuotient_lift_unique {K : _root_.CommHopfAlgCat.{u} R}
    (f : TauCeti.SpecialLinear.coordinateHopfAlgebra R 2 ⟶ K)
    (hf : f.hom (TauCeti.SpecialLinear.Borel.lowerLeftCoordinate R) = 0)
    (g : TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R ⟶ K)
    (hg : TauCeti.SpecialLinear.Borel.coordinateMap R ≫ g = f) :
    g = slBorelQuotientLift f hf :=
  TauCeti.CommHopfAlgCat.liftQuotient_unique _ f _ g hg

/-- **Universal Hopf-ideal factorization of `SpecialLinear.Borel.coordinateMap R`**: any morphism
`f : SpecialLinear.coordinateHopfAlgebra R 2 ⟶ K` killing `lowerLeftCoordinate R` factors uniquely
through `SpecialLinear.Borel.coordinateMap R`. -/
theorem slBorelQuotient_coordinateMap_factor {K : _root_.CommHopfAlgCat.{u} R}
    (f : TauCeti.SpecialLinear.coordinateHopfAlgebra R 2 ⟶ K)
    (hf : f.hom (TauCeti.SpecialLinear.Borel.lowerLeftCoordinate R) = 0) :
    ∃! g : TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R ⟶ K,
      TauCeti.SpecialLinear.Borel.coordinateMap R ≫ g = f :=
  ⟨slBorelQuotientLift f hf, slBorelQuotient_coordinateMap_comp_lift f hf,
    fun g hg ↦ slBorelQuotient_lift_unique f hf g hg⟩

/-- If `f` is surjective, then its induced factorization `slBorelQuotientLift f hf` out of
`O(B_2)` is also surjective. -/
theorem slBorelQuotient_lift_surjective {K : _root_.CommHopfAlgCat.{u} R}
    (f : TauCeti.SpecialLinear.coordinateHopfAlgebra R 2 ⟶ K)
    (hf : f.hom (TauCeti.SpecialLinear.Borel.lowerLeftCoordinate R) = 0)
    (hsurj : Function.Surjective f.hom) :
    Function.Surjective (slBorelQuotientLift f hf).hom :=
  TauCeti.CommHopfAlgCat.liftQuotient_surjective_of_surjective _ f _ hsurj

/-- Universal factorization for the composite `GL_2 -> SL_2 -> B_2`: any morphism out of `O(GL_2)`
sending `determinantGroupLike` to `1` and `GeneralLinear.Borel.lowerLeftCoordinate` to `0`
factors uniquely through `SpecialLinear.coordinateMap R 2 ≫ SpecialLinear.Borel.coordinateMap R`. -/
theorem slBorelQuotient_glComposite_factor {K : _root_.CommHopfAlgCat.{u} R}
    (f : TauCeti.GeneralLinear.coordinateHopfAlgebra R 2 ⟶ K)
    (hdet : f.hom (TauCeti.GeneralLinear.determinantGroupLike R 2) = 1)
    (hlower : f.hom (TauCeti.GeneralLinear.Borel.lowerLeftCoordinate R) = 0) :
    ∃! g : TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R ⟶ K,
      (TauCeti.SpecialLinear.coordinateMap R 2 ≫
        TauCeti.SpecialLinear.Borel.coordinateMap R) ≫ g = f := by
  have hsl : (TauCeti.SpecialLinear.definingHopfIdeal R 2).toIdeal ≤
      RingHom.ker f.hom.toAlgHom.toRingHom :=
    (TauCeti.SpecialLinear.definingHopfIdeal_toIdeal_le_ker_iff R 2
      f.hom.toAlgHom.toRingHom).mpr hdet
  let fSL := TauCeti.CommHopfAlgCat.liftQuotient (TauCeti.SpecialLinear.definingHopfIdeal R 2)
    f hsl
  have hfSL : TauCeti.SpecialLinear.coordinateMap R 2 ≫ fSL = f :=
    CommHopfAlgCat.mkQuotient_comp_liftQuotient _ _ _
  have hlowerSL : fSL.hom (TauCeti.SpecialLinear.Borel.lowerLeftCoordinate R) = 0 := by
    rw [TauCeti.SpecialLinear.Borel.lowerLeftCoordinate_def]
    have hcomp := congrArg (fun h : TauCeti.GeneralLinear.coordinateHopfAlgebra R 2 ⟶ K ↦
      h.hom (TauCeti.GeneralLinear.Borel.lowerLeftCoordinate R)) hfSL
    rw [CommHopfAlgCat.hom_comp, BialgHom.comp_apply] at hcomp
    exact hcomp.trans hlower
  refine ⟨slBorelQuotientLift fSL hlowerSL, ?_, ?_⟩
  · dsimp only; rw [Category.assoc, slBorelQuotient_coordinateMap_comp_lift, hfSL]
  · intro g hg
    apply slBorelQuotient_lift_unique fSL hlowerSL g
    apply CommHopfAlgCat.mkQuotient_hom_ext; rw [← Category.assoc, hfSL]; exact hg

end ImplicitR

section ExplicitR

variable (R : Type u) [CommRing R]

/-- Surjectivity of `SpecialLinear.Borel.coordinateMap R`. -/
theorem slBorelQuotient_coordinateMap_surjective :
    Function.Surjective (TauCeti.SpecialLinear.Borel.coordinateMap R).hom :=
  CommHopfAlgCat.mkQuotient_surjective _ _

/-- Canonical quotient morphism `O(B(GL_2)) ⟶ O(B(SL_2))` induced by `GL_2 -> SL_2 -> B_2`. -/
noncomputable def slBorelQuotientGlBorelToSLBorel :
    TauCeti.GeneralLinear.Borel.coordinateHopfAlgebra R ⟶
      TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R :=
  TauCeti.CommHopfAlgCat.liftQuotient (TauCeti.GeneralLinear.Borel.definingHopfIdeal R)
    (TauCeti.SpecialLinear.coordinateMap R 2 ≫ TauCeti.SpecialLinear.Borel.coordinateMap R)
    (by
      rw [TauCeti.GeneralLinear.Borel.definingHopfIdeal_toIdeal,
        Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, CommHopfAlgCat.hom_comp]
      change (TauCeti.SpecialLinear.Borel.coordinateMap R).hom
          ((TauCeti.SpecialLinear.coordinateMap R 2).hom
            (TauCeti.GeneralLinear.Borel.lowerLeftCoordinate R)) = 0
      rw [← TauCeti.SpecialLinear.Borel.lowerLeftCoordinate_def,
        TauCeti.SpecialLinear.Borel.coordinateMap_lowerLeftCoordinate])

/-- Commutativity of the `GL_2 -> SL_2 -> B_2(SL_2)` and `GL_2 -> B_2(GL_2) -> B_2(SL_2)` square
in `CommHopfAlgCat`. -/
@[simp]
theorem slBorelQuotient_glToSLToBorel_comm :
    TauCeti.GeneralLinear.UpperTriangular.coordinateMap R 2 ≫
        slBorelQuotientGlBorelToSLBorel R =
      TauCeti.SpecialLinear.coordinateMap R 2 ≫ TauCeti.SpecialLinear.Borel.coordinateMap R := by
  rw [TauCeti.GeneralLinear.UpperTriangular.coordinateMap_def]
  exact CommHopfAlgCat.mkQuotient_comp_liftQuotient _ _ _

/-- `slBorelQuotientGlBorelToSLBorel` is surjective. -/
theorem slBorelQuotient_glBorelToSLBorel_surjective :
    Function.Surjective (slBorelQuotientGlBorelToSLBorel R).hom := by
  refine TauCeti.CommHopfAlgCat.liftQuotient_surjective_of_surjective _ _ _ ?_
  rw [CommHopfAlgCat.hom_comp, BialgHom.coe_comp]
  exact (slBorelQuotient_coordinateMap_surjective R).comp
    (CommHopfAlgCat.mkQuotient_surjective _ _)

end ExplicitR

end HopfIdealFactorization

/-! ### Section 2: Bicrossed Universal Lifting and `SL_2` Borel Factorization -/

section BicrossedGeneral

open Bialgebra Bialgebra.BicrossedProduct

private lemma sum_right_counit_smul_aux {R : Type u} {C : Type v} {ι : Type*}
    [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
    {x : C} (r : Coalgebra.Repr R x ι) :
    ∑ i ∈ r.index, Coalgebra.counit (R := R) (r.right i) • r.left i = x := by
  simpa only [map_sum, _root_.TensorProduct.rid_tmul, one_smul] using
    congrArg (_root_.TensorProduct.rid R C) (Coalgebra.sum_tmul_counit_eq (R := R) r)

section TrivialCriteria

variable {R : Type u} {A : Type v} {H : Type w}
  [CommSemiring R] [Semiring A] [Bialgebra R A] [Semiring H] [Bialgebra R H]

/-- Any pair of `R`-algebra morphisms `f : A →ₐ[R] B` and `g : H →ₐ[R] B` with pointwise
commuting images forms a compatible bicrossed pair for `MatchedPair.trivial R A H`. -/
theorem isBicrossedPair_trivial_of_commute {B : Type uB} [Semiring B] [Algebra R B]
    (f : A →ₐ[R] B) (g : H →ₐ[R] B) (hcomm : ∀ (a : A) (u : H), Commute (f a) (g u)) :
    IsBicrossedPair (MatchedPair.trivial R A H) f g := by
  intro u a
  let ru := Coalgebra.Repr.arbitrary R u
  let ra := Coalgebra.Repr.arbitrary R a
  rw [crossEval_eq_sum _ _ _ ru ra]
  simp only [MatchedPair.trivial_leftAct, MatchedPair.trivial_rightAct, map_smul]
  have h1 : ∀ i ∈ ru.index, ∑ j ∈ ra.index,
      (Coalgebra.counit (R := R) (ru.left i) • f (ra.left j)) *
        (Coalgebra.counit (R := R) (ra.right j) • g (ru.right i)) =
      Coalgebra.counit (R := R) (ru.left i) • (f a * g (ru.right i)) := fun i _ ↦ by
    have ha : ∑ j ∈ ra.index, Coalgebra.counit (R := R) (ra.right j) • ra.left j = a :=
      sum_right_counit_smul_aux ra
    conv_rhs => rw [← ha, map_sum, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_comm]
  rw [Finset.sum_congr rfl h1]
  have hu : ∑ i ∈ ru.index,
      Coalgebra.counit (R := R) (ru.left i) • (f a * g (ru.right i)) = f a * g u := by
    conv_rhs => rw [← Coalgebra.sum_counit_smul ru, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Algebra.mul_smul_comm]
  exact (hcomm a u).symm.eq.trans hu.symm

/-- Any pair of `R`-algebra morphisms into a commutative `R`-algebra `B` unconditionally forms
a compatible bicrossed pair for `MatchedPair.trivial R A H`. -/
theorem isBicrossedPair_trivial_of_commSemiring {B : Type uB} [CommSemiring B] [Algebra R B]
    (f : A →ₐ[R] B) (g : H →ₐ[R] B) :
    IsBicrossedPair (MatchedPair.trivial R A H) f g :=
  isBicrossedPair_trivial_of_commute f g fun _ _ ↦ Commute.all _ _

end TrivialCriteria

section PostcompNaturality

variable {R : Type u} {A : Type v} {H : Type w} {B : Type uB} {C : Type uC}
  [CommSemiring R] [Semiring A] [Bialgebra R A] [Semiring H] [Bialgebra R H]
  [Semiring B] [Algebra R B] [Semiring C] [Algebra R C]

/-- Postcomposition by an `R`-algebra homomorphism commutes with `crossEval`. -/
theorem bicrossed_crossEval_comp (mp : MatchedPair R A H)
    (f : A →ₐ[R] B) (g : H →ₐ[R] B) (φ : B →ₐ[R] C) (u : H) (a : A) :
    crossEval mp (φ.comp f) (φ.comp g) u a = φ (crossEval mp f g u a) := by
  let ru := Coalgebra.Repr.arbitrary R u
  let ra := Coalgebra.Repr.arbitrary R a
  rw [crossEval_eq_sum _ _ _ ru ra, crossEval_eq_sum _ _ _ ru ra, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- Postcomposition by an `R`-algebra homomorphism preserves `IsBicrossedPair`. -/
theorem isBicrossedPair_comp {mp : MatchedPair R A H} {f : A →ₐ[R] B} {g : H →ₐ[R] B}
    (φ : B →ₐ[R] C) (h : IsBicrossedPair mp f g) :
    IsBicrossedPair mp (φ.comp f) (φ.comp g) := by
  intro u a
  rw [AlgHom.comp_apply, AlgHom.comp_apply, ← map_mul, h u a, bicrossed_crossEval_comp]

/-- Naturality of `BicrossedProduct.lift` under postcomposition by an `R`-algebra homomorphism. -/
theorem bicrossed_lift_comp {mp : MatchedPair R A H} {f : A →ₐ[R] B} {g : H →ₐ[R] B}
    (φ : B →ₐ[R] C) (h : IsBicrossedPair mp f g) :
    φ.comp (lift mp f g h) = lift mp (φ.comp f) (φ.comp g) (isBicrossedPair_comp φ h) := by
  apply algHom_ext
  · rw [AlgHom.comp_assoc, lift_comp_includeLeft, lift_comp_includeLeft]
  · rw [AlgHom.comp_assoc, lift_comp_includeRight, lift_comp_includeRight]

/-- Pointwise evaluation of `φ.comp (lift mp f g h)` on `bowtie a u`. -/
theorem bicrossed_comp_lift_bowtie {mp : MatchedPair R A H} {f : A →ₐ[R] B} {g : H →ₐ[R] B}
    (φ : B →ₐ[R] C) (h : IsBicrossedPair mp f g) (a : A) (u : H) :
    φ (lift mp f g h (bowtie a u)) = φ (f a) * φ (g u) := by
  rw [lift_bowtie, map_mul]

/-- Naturality of `BicrossedProduct.bialgLift` under postcomposition by an `R`-bialgebra
homomorphism. -/
theorem bicrossed_bialgLift_comp {B' : Type uB} {C' : Type uC}
    [Semiring B'] [Bialgebra R B'] [Semiring C'] [Bialgebra R C']
    {mp : MatchedPair R A H} {f : A →ₐc[R] B'} {g : H →ₐc[R] B'}
    (φ : B' →ₐc[R] C') (h : IsBicrossedPair mp f.toAlgHom g.toAlgHom) :
    φ.comp (bialgLift mp f g h) =
      bialgLift mp (φ.comp f) (φ.comp g) (isBicrossedPair_comp φ.toAlgHom h) := by
  apply bialgHom_ext
  · rw [BialgHom.comp_assoc, bialgLift_comp_includeLeft]
    exact (bialgLift_comp_includeLeft mp (φ.comp f) (φ.comp g) _).symm
  · rw [BialgHom.comp_assoc, bialgLift_comp_includeRight]
    exact (bialgLift_comp_includeRight mp (φ.comp f) (φ.comp g) _).symm

/-- Pointwise evaluation of `φ (bialgLift mp f g h (bowtie a u))`. -/
theorem bicrossed_comp_bialgLift_bowtie {B' : Type uB}
    [Semiring B'] [Bialgebra R B']
    {mp : MatchedPair R A H} {f : A →ₐc[R] B'} {g : H →ₐc[R] B'}
    (φ : B' →ₐ[R] C) (h : IsBicrossedPair mp f.toAlgHom g.toAlgHom) (a : A) (u : H) :
    φ (bialgLift mp f g h (bowtie a u)) = φ (f a) * φ (g u) := by
  rw [bialgLift_apply, lift_bowtie, map_mul, BialgHom.coe_toAlgHom, BialgHom.coe_toAlgHom]

end PostcompNaturality

end BicrossedGeneral

section SLBorelBicrossedCompat

open Bialgebra Bialgebra.BicrossedProduct

variable {R : Type u} {A : Type v} {H : Type w}
  [CommRing R] [Semiring A] [Bialgebra R A] [Semiring H] [Bialgebra R H]

/-- Postcomposing a compatible pair into `O(SL_2)` with `SpecialLinear.Borel.coordinateMap R`
preserves `IsBicrossedPair`. -/
theorem slBorel_isBicrossedPair_comp (mp : MatchedPair R A H)
    {f : A →ₐ[R] TauCeti.SpecialLinear.coordinateHopfAlgebra R 2}
    {g : H →ₐ[R] TauCeti.SpecialLinear.coordinateHopfAlgebra R 2}
    (h : IsBicrossedPair mp f g) :
    IsBicrossedPair mp
      ((TauCeti.SpecialLinear.Borel.coordinateMap R).hom.toAlgHom.comp f)
      ((TauCeti.SpecialLinear.Borel.coordinateMap R).hom.toAlgHom.comp g) :=
  isBicrossedPair_comp (TauCeti.SpecialLinear.Borel.coordinateMap R).hom.toAlgHom h

/-- **Bicrossed lifting compatibility along `O(SL_2) ↠ O(B_2)`**: postcomposing a compatible
pair of bialgebra morphisms into `O(SL_2)` with `(SpecialLinear.Borel.coordinateMap R).hom`
preserves `IsBicrossedPair` and commutes with `Bialgebra.BicrossedProduct.bialgLift`. -/
theorem slBorel_bicrossedLift_compat (mp : MatchedPair R A H)
    (f : A →ₐc[R] TauCeti.SpecialLinear.coordinateHopfAlgebra R 2)
    (g : H →ₐc[R] TauCeti.SpecialLinear.coordinateHopfAlgebra R 2)
    (h : IsBicrossedPair mp f.toAlgHom g.toAlgHom) :
    IsBicrossedPair mp
        ((TauCeti.SpecialLinear.Borel.coordinateMap R).hom.comp f).toAlgHom
        ((TauCeti.SpecialLinear.Borel.coordinateMap R).hom.comp g).toAlgHom ∧
      (TauCeti.SpecialLinear.Borel.coordinateMap R).hom.comp (bialgLift mp f g h) =
        bialgLift mp
          ((TauCeti.SpecialLinear.Borel.coordinateMap R).hom.comp f)
          ((TauCeti.SpecialLinear.Borel.coordinateMap R).hom.comp g)
          (isBicrossedPair_comp (TauCeti.SpecialLinear.Borel.coordinateMap R).hom.toAlgHom h) :=
  ⟨isBicrossedPair_comp (TauCeti.SpecialLinear.Borel.coordinateMap R).hom.toAlgHom h,
    bicrossed_bialgLift_comp (TauCeti.SpecialLinear.Borel.coordinateMap R).hom h⟩

/-- Algebra-level bicrossed lifting compatibility along `SpecialLinear.Borel.coordinateMap R`. -/
theorem slBorel_lift_compat (mp : MatchedPair R A H)
    (f : A →ₐ[R] TauCeti.SpecialLinear.coordinateHopfAlgebra R 2)
    (g : H →ₐ[R] TauCeti.SpecialLinear.coordinateHopfAlgebra R 2)
    (h : IsBicrossedPair mp f g) :
    (TauCeti.SpecialLinear.Borel.coordinateMap R).hom.toAlgHom.comp (lift mp f g h) =
      lift mp
        ((TauCeti.SpecialLinear.Borel.coordinateMap R).hom.toAlgHom.comp f)
        ((TauCeti.SpecialLinear.Borel.coordinateMap R).hom.toAlgHom.comp g)
        (slBorel_isBicrossedPair_comp mp h) :=
  bicrossed_lift_comp (TauCeti.SpecialLinear.Borel.coordinateMap R).hom.toAlgHom h

/-- Pure-tensor evaluation of `(Borel.coordinateMap R).hom ∘ bialgLift`. -/
theorem slBorel_coordinateMap_bialgLift_bowtie (mp : MatchedPair R A H)
    (f : A →ₐc[R] TauCeti.SpecialLinear.coordinateHopfAlgebra R 2)
    (g : H →ₐc[R] TauCeti.SpecialLinear.coordinateHopfAlgebra R 2)
    (h : IsBicrossedPair mp f.toAlgHom g.toAlgHom) (a : A) (u : H) :
    (TauCeti.SpecialLinear.Borel.coordinateMap R).hom (bialgLift mp f g h (bowtie a u)) =
      (TauCeti.SpecialLinear.Borel.coordinateMap R).hom (f a) *
        (TauCeti.SpecialLinear.Borel.coordinateMap R).hom (g u) :=
  bicrossed_comp_bialgLift_bowtie
    (TauCeti.SpecialLinear.Borel.coordinateMap R).hom.toAlgHom h a u

/-- Pure-tensor evaluation of `(Borel.coordinateMap R).hom ∘ lift`. -/
theorem slBorel_coordinateMap_lift_bowtie (mp : MatchedPair R A H)
    (f : A →ₐ[R] TauCeti.SpecialLinear.coordinateHopfAlgebra R 2)
    (g : H →ₐ[R] TauCeti.SpecialLinear.coordinateHopfAlgebra R 2)
    (h : IsBicrossedPair mp f g) (a : A) (u : H) :
    (TauCeti.SpecialLinear.Borel.coordinateMap R).hom (lift mp f g h (bowtie a u)) =
      (TauCeti.SpecialLinear.Borel.coordinateMap R).hom (f a) *
        (TauCeti.SpecialLinear.Borel.coordinateMap R).hom (g u) :=
  bicrossed_comp_lift_bowtie
    (TauCeti.SpecialLinear.Borel.coordinateMap R).hom.toAlgHom h a u

end SLBorelBicrossedCompat

section TorusAndUnipotentLifts

open Bialgebra Bialgebra.BicrossedProduct

variable (R : Type u) [CommRing R]

/-- The fundamental torus group-like element `x_{00}` in `O(B_2)`. -/
noncomputable def slBorelTorusGen :
    GroupLike R (TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R) :=
  ⟨slBorelCoordinateEntry R 0 0, isGroupLikeElem_slBorelCoordinateEntry_zero_zero R⟩

/-- The underlying coordinate element of `slBorelTorusGen R` is `x_{00}`. -/
@[simp]
theorem slBorelTorusGen_val :
    (slBorelTorusGen R : TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R) =
      slBorelCoordinateEntry R 0 0 := by
  rw [slBorelTorusGen]

/-- The inverse of `slBorelTorusGen R` in `GroupLike R O(B_2)` has underlying element `x_{11}`. -/
theorem slBorelTorusGen_inv_val :
    ((slBorelTorusGen R)⁻¹ :
      GroupLike R (TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R)) =
      slBorelCoordinateEntry R 1 1 := by
  rw [GroupLike.val_inv, slBorelTorusGen_val, slBorelCoordinateEntry_antipode_zero_zero]

/-- Multiplicative character `Multiplicative ℤ →* GroupLike R O(B_2)` sending the generator
`ofAdd 1` to `x_{00}`. -/
noncomputable def slBorelTorusMonoidHom :
    Multiplicative ℤ →* GroupLike R (TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R) where
  toFun m := slBorelTorusGen R ^ m.toAdd
  map_one' := by simp
  map_mul' m₁ m₂ := by simp [zpow_add]

/-- Explicit torus bialgebra homomorphism
`MonoidAlgebra R (Multiplicative ℤ) →ₐc[R] SpecialLinear.Borel.coordinateHopfAlgebra R`
sending `single (ofAdd 1) 1 ↦ x_{00}` and `single (ofAdd (-1)) 1 ↦ x_{11}`. -/
noncomputable def slBorelTorusBialgHom :
    MonoidAlgebra R (Multiplicative ℤ) →ₐc[R]
      TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R :=
  MonoidAlgebra.liftGroupLikeBialgHom.comp
    (MonoidAlgebra.mapDomainBialgHom R (slBorelTorusMonoidHom R))

/-- `slBorelTorusBialgHom` sends `single (ofAdd m) r` to `r • (slBorelTorusGen R ^ m)`. -/
@[simp]
theorem slBorelTorusBialgHom_single (m : ℤ) (r : R) :
    slBorelTorusBialgHom R (MonoidAlgebra.single (Multiplicative.ofAdd m) r) =
      r • ((slBorelTorusGen R ^ m :
        GroupLike R (TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R)) :
        TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R) := by
  rw [slBorelTorusBialgHom, BialgHom.comp_apply, MonoidAlgebra.mapDomainBialgHom_single,
    MonoidAlgebra.liftGroupLikeBialgHom_single]
  rfl

/-- `slBorelTorusBialgHom` sends the positive generator `single (ofAdd 1) 1` to `x_{00}`. -/
@[simp]
theorem slBorelTorusBialgHom_single_one_pos :
    slBorelTorusBialgHom R (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1) =
      slBorelCoordinateEntry R 0 0 := by
  rw [slBorelTorusBialgHom_single, one_smul, zpow_one, slBorelTorusGen_val]

/-- `slBorelTorusBialgHom` sends the negative generator `single (ofAdd (-1)) 1` to `x_{11}`. -/
theorem slBorelTorusBialgHom_single_neg_one :
    slBorelTorusBialgHom R (MonoidAlgebra.single (Multiplicative.ofAdd (-1 : ℤ)) 1) =
      slBorelCoordinateEntry R 1 1 := by
  rw [slBorelTorusBialgHom_single, one_smul, zpow_neg_one, slBorelTorusGen_inv_val]

/-- Point evaluation of `slBorelTorusBialgHom` on `SL2Borel.mk t u` returns `t^m`. -/
@[simp]
theorem slBorelTorusBialgHom_points_eval {A : Type w} [CommRing A] [Algebra R A]
    (t : Aˣ) (u : A) (m : ℤ) :
    ((TauCeti.SpecialLinear.Borel.pointsMulEquiv (R := R) (A := A)).symm
        (TauCeti.SL2Borel.mk t u)).ofConv
      (slBorelTorusBialgHom R (MonoidAlgebra.single (Multiplicative.ofAdd m) 1)) =
      ((t ^ m : Aˣ) : A) := by
  rw [slBorelTorusBialgHom_single, one_smul]
  let φ := ((TauCeti.SpecialLinear.Borel.pointsMulEquiv (R := R) (A := A)).symm
    (TauCeti.SL2Borel.mk t u)).ofConv
  have hunit : Units.map φ.toRingHom.toMonoidHom (GroupLike.toUnits R (slBorelTorusGen R)) = t := by
    apply Units.ext
    change φ (slBorelTorusGen R : _) = (t : A)
    rw [slBorelTorusGen_val]
    dsimp only [φ]
    rw [slBorelCoordinateEntry_pointsMulEquiv_symm_mk]; rfl
  have hz := congrArg (fun x : Aˣ ↦ ((x ^ m : Aˣ) : A)) hunit
  rw [← map_zpow (Units.map φ.toRingHom.toMonoidHom),
    ← map_zpow (GroupLike.toUnits R
      (A := TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R))] at hz
  exact hz

/-- Unipotent-generator `R`-algebra lift
`Polynomial R →ₐ[R] SpecialLinear.Borel.coordinateHopfAlgebra R` sending `X ↦ x_{01}`. -/
noncomputable def slBorelUnipotentAlgHom :
    Polynomial R →ₐ[R] TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R :=
  Polynomial.aeval (slBorelCoordinateEntry R 0 1)

/-- `slBorelUnipotentAlgHom` evaluates `X` to `x_{01}`. -/
@[simp]
theorem slBorel_unipotentAlgHom_X :
    slBorelUnipotentAlgHom R Polynomial.X = slBorelCoordinateEntry R 0 1 := by
  rw [slBorelUnipotentAlgHom, Polynomial.aeval_X]

/-- Weight-`-2` unipotent coordinate `x_{11} * x_{01}` in `O(B_2)`. -/
noncomputable def slBorelWeightedUnipotentCoord :
    TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R :=
  slBorelCoordinateEntry R 1 1 * slBorelCoordinateEntry R 0 1

/-- The weight-`-2` comultiplication formula
`Δ(x_{11} x_{01}) = 1 ⊗ (x_{11} x_{01}) + (x_{11} x_{01}) ⊗ x_{11}^2`. -/
theorem slBorel_comul_one_one_mul_zero_one :
    Coalgebra.comul (R := R) (slBorelCoordinateEntry R 1 1 * slBorelCoordinateEntry R 0 1) =
      1 ⊗ₜ[R] (slBorelCoordinateEntry R 1 1 * slBorelCoordinateEntry R 0 1) +
        (slBorelCoordinateEntry R 1 1 * slBorelCoordinateEntry R 0 1) ⊗ₜ[R]
          (slBorelCoordinateEntry R 1 1 ^ 2) := by
  rw [Bialgebra.comul_mul, slBorelCoordinateEntry_one_one_comul,
    slBorelCoordinateEntry_zero_one_comul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, slBorelCoordinateEntry_one_one_mul_zero_zero,
    ← sq]

/-- The counit of `x_{11} * x_{01}` is `0`. -/
theorem slBorel_counit_one_one_mul_zero_one :
    Coalgebra.counit (R := R)
      (slBorelCoordinateEntry R 1 1 * slBorelCoordinateEntry R 0 1) = 0 := by
  rw [Bialgebra.counit_mul, slBorelCoordinateEntry_counit, slBorelCoordinateEntry_counit]
  simp

/-- The antipode of `x_{11} * x_{01}` is `-(x_{00} * x_{01})`. -/
@[simp]
theorem slBorel_antipode_one_one_mul_zero_one :
    HopfAlgebra.antipode R (slBorelCoordinateEntry R 1 1 * slBorelCoordinateEntry R 0 1) =
      -(slBorelCoordinateEntry R 0 0 * slBorelCoordinateEntry R 0 1) := by
  rw [HopfAlgebra.antipode_mul_distrib, slBorelCoordinateEntry_antipode_zero_one,
    slBorelCoordinateEntry_antipode_one_one, mul_neg]

/-- `x_{11} * x_{01}` is `(1, x_{11}^2)`-skew-primitive in `O(B_2)`. -/
theorem slBorel_isSkewPrimitiveElem_weightedUnipotent :
    Coalgebra.IsSkewPrimitiveElem R 1 (slBorelCoordinateEntry R 1 1 ^ 2)
      (slBorelCoordinateEntry R 1 1 * slBorelCoordinateEntry R 0 1) where
  counit_eq_zero := slBorel_counit_one_one_mul_zero_one R
  comul_eq_tmul_add_tmul := slBorel_comul_one_one_mul_zero_one R

/-- Unipotent-generator `R`-algebra lift sending `X ↦ x_{11} * x_{01}`. -/
noncomputable def slBorelWeightedUnipotentAlgHom :
    Polynomial R →ₐ[R] TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R :=
  Polynomial.aeval (slBorelWeightedUnipotentCoord R)

/-- `slBorelWeightedUnipotentAlgHom` evaluates `X` to `x_{11} * x_{01}`. -/
@[simp]
theorem slBorel_weightedUnipotentAlgHom_X :
    slBorelWeightedUnipotentAlgHom R Polynomial.X =
      slBorelCoordinateEntry R 1 1 * slBorelCoordinateEntry R 0 1 := by
  rw [slBorelWeightedUnipotentAlgHom, Polynomial.aeval_X, slBorelWeightedUnipotentCoord]

/-- Canonical $R$-algebra isomorphism `Polynomial R ≃ₐ[R] SymmetricAlgebra R R`. -/
noncomputable def slBorelPolySymmAlgEquiv : Polynomial R ≃ₐ[R] SymmetricAlgebra R R :=
  AlgEquiv.ofAlgHom
    (Polynomial.aeval (SymmetricAlgebra.ι R R 1))
    (SymmetricAlgebra.lift (LinearMap.id.smulRight (Polynomial.X : Polynomial R)))
    (by apply SymmetricAlgebra.hom_ext; ext; simp)
    (by apply Polynomial.algHom_ext; simp)

/-- `slBorelPolySymmAlgEquiv` sends `X` to `SymmetricAlgebra.ι R R 1`. -/
@[simp]
theorem slBorel_polySymmAlgEquiv_X :
    slBorelPolySymmAlgEquiv R Polynomial.X = SymmetricAlgebra.ι R R 1 := by
  rw [slBorelPolySymmAlgEquiv]; simp

/-- `(slBorelPolySymmAlgEquiv R).symm` sends `SymmetricAlgebra.ι R R 1` to `X`. -/
@[simp]
theorem slBorel_polySymmAlgEquiv_symm_iota_one :
    (slBorelPolySymmAlgEquiv R).symm (SymmetricAlgebra.ι R R 1) = Polynomial.X := by
  rw [slBorelPolySymmAlgEquiv]; simp

/-- Unipotent `R`-algebra lift `SymmetricAlgebra R R →ₐ[R] O(B_2)` sending
`SymmetricAlgebra.ι R R 1 ↦ x_{01}`. -/
noncomputable def slBorelUnipotentSymmAlgHom :
    SymmetricAlgebra R R →ₐ[R] TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R :=
  (slBorelUnipotentAlgHom R).comp (slBorelPolySymmAlgEquiv R).symm.toAlgHom

/-- `slBorelUnipotentSymmAlgHom` sends `SymmetricAlgebra.ι R R 1` to `x_{01}`. -/
@[simp]
theorem slBorel_unipotentSymmAlgHom_iota_one :
    slBorelUnipotentSymmAlgHom R (SymmetricAlgebra.ι R R 1) = slBorelCoordinateEntry R 0 1 := by
  rw [slBorelUnipotentSymmAlgHom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    slBorel_polySymmAlgEquiv_symm_iota_one, slBorel_unipotentAlgHom_X]

/-- `slBorelTorusBialgHom` and `slBorelUnipotentSymmAlgHom` form a compatible bicrossed pair
for `MatchedPair.trivial R (MonoidAlgebra R (Multiplicative ℤ)) (SymmetricAlgebra R R)`. -/
theorem isBicrossedPair_slBorel_torus_unipotent :
    IsBicrossedPair
      (MatchedPair.trivial R (MonoidAlgebra R (Multiplicative ℤ)) (SymmetricAlgebra R R))
      (slBorelTorusBialgHom R).toAlgHom
      (slBorelUnipotentSymmAlgHom R) :=
  isBicrossedPair_trivial_of_commSemiring _ _

/-- Universal bicrossed algebra lift
`BicrossedProduct (MatchedPair.trivial R R[ℤ] (SymmetricAlgebra R R)) →ₐ[R] O(B_2)`
induced by `(slBorelTorusBialgHom R, slBorelUnipotentSymmAlgHom R)`. -/
noncomputable def slBorelBicrossedLift :
    BicrossedProduct
        (MatchedPair.trivial R (MonoidAlgebra R (Multiplicative ℤ)) (SymmetricAlgebra R R)) →ₐ[R]
      TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R :=
  lift _ (slBorelTorusBialgHom R).toAlgHom (slBorelUnipotentSymmAlgHom R)
    (isBicrossedPair_slBorel_torus_unipotent R)

/-- Pure-tensor evaluation of `slBorelBicrossedLift`. -/
@[simp]
theorem slBorel_bicrossedLift_bowtie
    (a : MonoidAlgebra R (Multiplicative ℤ)) (u : SymmetricAlgebra R R) :
    slBorelBicrossedLift R (bowtie a u) =
      slBorelTorusBialgHom R a * slBorelUnipotentSymmAlgHom R u := by
  rw [slBorelBicrossedLift, lift_bowtie, BialgHom.coe_toAlgHom]

/-- `slBorelBicrossedLift` is surjective onto `O(B_2)`. -/
theorem slBorel_bicrossedLift_surjective :
    Function.Surjective (slBorelBicrossedLift R) := by
  rw [← AlgHom.range_eq_top, ← top_le_iff, ← slBorelCoordinateEntry_adjoin_eq_top R,
    Algebra.adjoin_le_iff]
  rintro x (rfl | rfl | rfl)
  · refine ⟨bowtie (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1) 1, ?_⟩
    change slBorelBicrossedLift R _ = _
    rw [slBorel_bicrossedLift_bowtie, slBorelTorusBialgHom_single_one_pos, map_one, mul_one]
  · refine ⟨bowtie (MonoidAlgebra.single (Multiplicative.ofAdd (-1 : ℤ)) 1) 1, ?_⟩
    change slBorelBicrossedLift R _ = _
    rw [slBorel_bicrossedLift_bowtie, slBorelTorusBialgHom_single_neg_one, map_one, mul_one]
  · refine ⟨bowtie 1 (SymmetricAlgebra.ι R R 1), ?_⟩
    change slBorelBicrossedLift R _ = _
    rw [slBorel_bicrossedLift_bowtie, map_one, one_mul, slBorel_unipotentSymmAlgHom_iota_one]

private noncomputable def slBorelTensorPolyForward :
    MonoidAlgebra R (Multiplicative ℤ) ⊗[R] Polynomial R →ₐ[R]
      TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R :=
  Algebra.TensorProduct.lift (slBorelTorusBialgHom R).toAlgHom (slBorelUnipotentAlgHom R)
    fun _ _ ↦ Commute.all _ _

private noncomputable def slBorelTensorPolyDiagUnit :
    (MonoidAlgebra R (Multiplicative ℤ) ⊗[R] Polynomial R)ˣ where
  val := MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : R) ⊗ₜ[R] 1
  inv := MonoidAlgebra.single (Multiplicative.ofAdd (-1 : ℤ)) (1 : R) ⊗ₜ[R] 1
  val_inv := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.single_mul_single, one_mul, mul_one,
      ← ofAdd_add, add_neg_cancel, ofAdd_zero]; rfl
  inv_val := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.single_mul_single, one_mul, mul_one,
      ← ofAdd_add, neg_add_cancel, ofAdd_zero]; rfl

private noncomputable def slBorelTensorPolyInverse :
    TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R →ₐ[R]
      MonoidAlgebra R (Multiplicative ℤ) ⊗[R] Polynomial R :=
  ((TauCeti.SpecialLinear.Borel.pointsMulEquiv
      (R := R) (A := MonoidAlgebra R (Multiplicative ℤ) ⊗[R] Polynomial R)).symm
    (TauCeti.SL2Borel.mk (slBorelTensorPolyDiagUnit R) (1 ⊗ₜ[R] Polynomial.X))).ofConv

private lemma slBorelTensorPoly_roundtrip_single (k : ℤ) :
    slBorelTensorPolyInverse R (slBorelTensorPolyForward R
        (MonoidAlgebra.single (Multiplicative.ofAdd k) 1 ⊗ₜ[R] 1)) =
      MonoidAlgebra.single (Multiplicative.ofAdd k) 1 ⊗ₜ[R] 1 := by
  have hstep : ∀ m : ℤ, m = 1 ∨ m = -1 →
      slBorelTensorPolyInverse R (slBorelTensorPolyForward R
          (MonoidAlgebra.single (Multiplicative.ofAdd m) 1 ⊗ₜ[R] 1)) =
        MonoidAlgebra.single (Multiplicative.ofAdd m) 1 ⊗ₜ[R] 1 := by
    rintro m (rfl | rfl)
    · rw [slBorelTensorPolyForward, Algebra.TensorProduct.lift_tmul, BialgHom.coe_toAlgHom,
        slBorelTorusBialgHom_single_one_pos, map_one, mul_one, slBorelTensorPolyInverse,
        slBorelCoordinateEntry_pointsMulEquiv_symm_mk]; rfl
    · rw [slBorelTensorPolyForward, Algebra.TensorProduct.lift_tmul, BialgHom.coe_toAlgHom,
        slBorelTorusBialgHom_single_neg_one, map_one, mul_one, slBorelTensorPolyInverse,
        slBorelCoordinateEntry_pointsMulEquiv_symm_mk]; rfl
  have hadd : ∀ a b : ℤ,
      (MonoidAlgebra.single (Multiplicative.ofAdd (a + b)) (1 : R) ⊗ₜ[R] (1 : Polynomial R)) =
        (MonoidAlgebra.single (Multiplicative.ofAdd a) 1 ⊗ₜ[R] 1) *
          (MonoidAlgebra.single (Multiplicative.ofAdd b) 1 ⊗ₜ[R] 1) := fun a b ↦ by
    rw [Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.single_mul_single, one_mul, mul_one,
      ← ofAdd_add]
  induction k using Int.induction_on with
  | zero =>
    rw [ofAdd_zero]
    change slBorelTensorPolyInverse R (slBorelTensorPolyForward R 1) = 1
    rw [map_one, map_one]
  | succ n hn => rw [hadd (n : ℤ) 1, map_mul, map_mul, hn, hstep 1 (Or.inl rfl)]
  | pred n hn =>
    rw [sub_eq_add_neg, hadd (-(n : ℤ)) (-1), map_mul, map_mul, hn, hstep (-1) (Or.inr rfl)]

/-- Explicit $R$-algebra isomorphism
`MonoidAlgebra R (Multiplicative ℤ) ⊗[R] Polynomial R ≃ₐ[R] O(B_2)` constructed via evaluation
on `SL2Borel`. -/
noncomputable def slBorelTensorPolyAlgEquiv :
    MonoidAlgebra R (Multiplicative ℤ) ⊗[R] Polynomial R ≃ₐ[R]
      TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R :=
  AlgEquiv.ofAlgHom (slBorelTensorPolyForward R) (slBorelTensorPolyInverse R)
    (by
      apply AlgHom.ext_of_adjoin_eq_top (slBorelCoordinateEntry_adjoin_eq_top R)
      rintro x (rfl | rfl | rfl) <;>
        rw [AlgHom.comp_apply, AlgHom.id_apply, slBorelTensorPolyInverse,
          slBorelCoordinateEntry_pointsMulEquiv_symm_mk]
      · change slBorelTensorPolyForward R
          (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1 ⊗ₜ[R] 1) = _
        rw [slBorelTensorPolyForward, Algebra.TensorProduct.lift_tmul, BialgHom.coe_toAlgHom,
          slBorelTorusBialgHom_single_one_pos, map_one, mul_one]
      · change slBorelTensorPolyForward R
          (MonoidAlgebra.single (Multiplicative.ofAdd (-1 : ℤ)) 1 ⊗ₜ[R] 1) = _
        rw [slBorelTensorPolyForward, Algebra.TensorProduct.lift_tmul, BialgHom.coe_toAlgHom,
          slBorelTorusBialgHom_single_neg_one, map_one, mul_one]
      · change slBorelTensorPolyForward R (1 ⊗ₜ[R] Polynomial.X) = _
        rw [slBorelTensorPolyForward, Algebra.TensorProduct.lift_tmul, map_one, one_mul,
          slBorel_unipotentAlgHom_X])
    (by
      apply Algebra.TensorProduct.ext
      · apply MonoidAlgebra.algHom_ext'
        · apply MonoidHom.ext; intro m
          obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective m
          exact slBorelTensorPoly_roundtrip_single R k
        · apply AlgHom.ext; intro r
          have h1 : (MonoidAlgebra.single (1 : Multiplicative ℤ) r ⊗ₜ[R] (1 : Polynomial R)) =
              algebraMap R (MonoidAlgebra R (Multiplicative ℤ) ⊗[R] Polynomial R) r := by
            rw [Algebra.TensorProduct.algebraMap_apply]; rfl
          simp only [AlgHom.comp_apply, MonoidAlgebra.singleOneAlgHom_apply,
            Algebra.TensorProduct.includeLeft_apply, h1, AlgHom.commutes]
      · apply Polynomial.algHom_ext
        change slBorelTensorPolyInverse R (slBorelTensorPolyForward R (1 ⊗ₜ[R] Polynomial.X)) = _
        rw [slBorelTensorPolyForward, Algebra.TensorProduct.lift_tmul, map_one, one_mul,
          slBorel_unipotentAlgHom_X, slBorelTensorPolyInverse,
          slBorelCoordinateEntry_pointsMulEquiv_symm_mk]; rfl)

/-- Pure-tensor evaluation of `slBorelTensorPolyAlgEquiv`. -/
@[simp]
theorem slBorel_tensorPolyAlgEquiv_tmul
    (a : MonoidAlgebra R (Multiplicative ℤ)) (p : Polynomial R) :
    slBorelTensorPolyAlgEquiv R (a ⊗ₜ[R] p) =
      slBorelTorusBialgHom R a * slBorelUnipotentAlgHom R p := by
  rw [slBorelTensorPolyAlgEquiv, AlgEquiv.ofAlgHom_apply, slBorelTensorPolyForward,
    Algebra.TensorProduct.lift_tmul, BialgHom.coe_toAlgHom]

/-- Explicit $R$-algebra isomorphism identifying the trivial bicrossed product
`BicrossedProduct (MatchedPair.trivial R R[ℤ] (SymmetricAlgebra R R))` with `O(B_2)`. -/
noncomputable def slBorelBicrossedAlgEquiv :
    BicrossedProduct
        (MatchedPair.trivial R (MonoidAlgebra R (Multiplicative ℤ)) (SymmetricAlgebra R R)) ≃ₐ[R]
      TauCeti.SpecialLinear.Borel.coordinateHopfAlgebra R :=
  ((trivialBialgEquiv R (MonoidAlgebra R (Multiplicative ℤ))
    (SymmetricAlgebra R R)).toAlgEquiv.trans
    (Algebra.TensorProduct.congr AlgEquiv.refl (slBorelPolySymmAlgEquiv R).symm)).trans
    (slBorelTensorPolyAlgEquiv R)

/-- `slBorelBicrossedAlgEquiv` restricts on `bowtie a u` to `slBorelBicrossedLift`. -/
@[simp]
theorem slBorel_bicrossedAlgEquiv_bowtie
    (a : MonoidAlgebra R (Multiplicative ℤ)) (u : SymmetricAlgebra R R) :
    slBorelBicrossedAlgEquiv R (bowtie a u) = slBorelBicrossedLift R (bowtie a u) := by
  rw [slBorelBicrossedAlgEquiv, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    BialgEquiv.coe_toAlgEquiv, trivialBialgEquiv_bowtie, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom]
  change slBorelTensorPolyAlgEquiv R (a ⊗ₜ[R] (slBorelPolySymmAlgEquiv R).symm u) =
    slBorelBicrossedLift R (bowtie a u)
  rw [slBorel_tensorPolyAlgEquiv_tmul, slBorel_bicrossedLift_bowtie]
  rfl

/-- `slBorelBicrossedAlgEquiv.toAlgHom` equals `slBorelBicrossedLift`. -/
theorem slBorel_bicrossedAlgEquiv_toAlgHom :
    (slBorelBicrossedAlgEquiv R).toAlgHom = slBorelBicrossedLift R := by
  apply algHom_ext
  · apply AlgHom.ext; intro a; exact slBorel_bicrossedAlgEquiv_bowtie R a 1
  · apply AlgHom.ext; intro u; exact slBorel_bicrossedAlgEquiv_bowtie R 1 u

/-- `slBorelBicrossedLift` is bijective onto `O(B_2)`. -/
theorem slBorel_bicrossedLift_bijective : Function.Bijective (slBorelBicrossedLift R) := by
  rw [← slBorel_bicrossedAlgEquiv_toAlgHom]
  exact (slBorelBicrossedAlgEquiv R).bijective

end TorusAndUnipotentLifts

/-! ### Section 3: Finite-Type `SL_n` Coordinate Hopf Algebras and Separation Witnesses -/

section FiniteTypeWitness

open Bialgebra Bialgebra.BicrossedProduct
open scoped PaperLib.Algebra.FiniteType

/-- Canonical $R$-bialgebra isomorphism identifying the trivial bicrossed product of two
finite-type `SL` coordinate Hopf algebras with their tensor product bialgebra. -/
noncomputable def finiteTypeSLCoordinateBicrossedTrivialEquiv
    (R : Type u) [CommRing R] (n m : ℕ) :
    BicrossedProduct
        (MatchedPair.trivial R
          (TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra R n).obj
          (TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra R m).obj) ≃ₐc[R]
      (TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra R n).obj ⊗[R]
        (TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra R m).obj :=
  trivialBialgEquiv R
    (TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra R n).obj
    (TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra R m).obj

/-- Pure-tensor evaluation of `finiteTypeSLCoordinateBicrossedTrivialEquiv`. -/
@[simp]
theorem finiteTypeSLCoordinate_bicrossedTrivial_bowtie
    (R : Type u) [CommRing R] (n m : ℕ)
    (a : (TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra R n).obj)
    (u : (TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra R m).obj) :
    finiteTypeSLCoordinateBicrossedTrivialEquiv R n m (bowtie a u) = a ⊗ₜ[R] u := by
  rw [finiteTypeSLCoordinateBicrossedTrivialEquiv]
  exact trivialBialgEquiv_bowtie R _ _ a u

/-- Compatibility of `finiteTypeSLCoordinateBicrossedTrivialEquiv` with `includeLeft`. -/
theorem finiteTypeSLCoordinate_bicrossedTrivial_includeLeft
    (R : Type u) [CommRing R] (n m : ℕ) :
    (finiteTypeSLCoordinateBicrossedTrivialEquiv R n m).toBialgHom.comp (includeLeft _) =
      TauCeti.Bialgebra.TensorProduct.includeLeft := by
  ext a; simp [TauCeti.Bialgebra.TensorProduct.includeLeft_apply]

/-- Compatibility of `finiteTypeSLCoordinateBicrossedTrivialEquiv` with `includeRight`. -/
theorem finiteTypeSLCoordinate_bicrossedTrivial_includeRight
    (R : Type u) [CommRing R] (n m : ℕ) :
    (finiteTypeSLCoordinateBicrossedTrivialEquiv R n m).toBialgHom.comp (includeRight _) =
      TauCeti.Bialgebra.TensorProduct.includeRight := by
  ext u; simp [TauCeti.Bialgebra.TensorProduct.includeRight_apply]

/-- Compatibility of `finiteTypeSLCoordinateBicrossedTrivialEquiv` with `counitRetractLeft`. -/
theorem finiteTypeSLCoordinate_bicrossedTrivial_counitRetractLeft
    (R : Type u) [CommRing R] (n m : ℕ) :
    TauCeti.Bialgebra.TensorProduct.projectLeft.toCoalgHom.comp
        (finiteTypeSLCoordinateBicrossedTrivialEquiv R n m).toBialgHom.toCoalgHom =
      counitRetractLeft _ := by
  apply CoalgHom.linearMapOfClass_injective; apply linearMap_ext
  intro a u; simp [BialgHom.toCoalgHom_apply]

/-- Compatibility of `finiteTypeSLCoordinateBicrossedTrivialEquiv` with `counitRetractRight`. -/
theorem finiteTypeSLCoordinate_bicrossedTrivial_counitRetractRight
    (R : Type u) [CommRing R] (n m : ℕ) :
    TauCeti.Bialgebra.TensorProduct.projectRight.toCoalgHom.comp
        (finiteTypeSLCoordinateBicrossedTrivialEquiv R n m).toBialgHom.toCoalgHom =
      counitRetractRight _ := by
  apply CoalgHom.linearMapOfClass_injective; apply linearMap_ext
  intro a u; simp [BialgHom.toCoalgHom_apply]

/-- The tensor product of two finite-type `SL` coordinate Hopf algebras is of finite type. -/
theorem finiteTypeSLCoordinate_bicrossedTrivial_tensor_finiteType
    (R : Type u) [CommRing R] (n m : ℕ) :
    Algebra.FiniteType R
      ((TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra R n).obj ⊗[R]
        (TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra R m).obj) :=
  inferInstance

/-- The trivial bicrossed product of two finite-type `SL` coordinate Hopf algebras is of finite
type over `R`. -/
theorem finiteTypeSLCoordinate_bicrossedTrivial_finiteType
    (R : Type u) [CommRing R] (n m : ℕ) :
    Algebra.FiniteType R
      (BicrossedProduct
        (MatchedPair.trivial R
          (TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra R n).obj
          (TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra R m).obj)) :=
  Algebra.FiniteType.equiv (finiteTypeSLCoordinate_bicrossedTrivial_tensor_finiteType R n m)
    (finiteTypeSLCoordinateBicrossedTrivialEquiv R n m).symm.toAlgEquiv

/-- **Finite-type `SL_n` bicrossed trivialization witness**: links
`SpecialLinear.finiteTypeCoordinateHopfAlgebra` to `trivialBialgEquiv`, verifies finite-type
preservation, and proves compatibility with the canonical inclusions and counit retractions. -/
theorem finiteTypeSLCoordinate_bicrossedTrivial_witness
    (R : Type u) [CommRing R] (n m : ℕ) :
    ((TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra R n).obj =
        TauCeti.SpecialLinear.coordinateHopfAlgebra R n) ∧
      ((TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra R m).obj =
        TauCeti.SpecialLinear.coordinateHopfAlgebra R m) ∧
      Algebra.FiniteType R
        (BicrossedProduct
          (MatchedPair.trivial R
            (TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra R n).obj
            (TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra R m).obj)) ∧
      ((trivialBialgEquiv R
          (TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra R n).obj
          (TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra R m).obj).toBialgHom.comp
          (includeLeft _) =
        TauCeti.Bialgebra.TensorProduct.includeLeft) ∧
      ((trivialBialgEquiv R
          (TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra R n).obj
          (TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra R m).obj).toBialgHom.comp
          (includeRight _) =
        TauCeti.Bialgebra.TensorProduct.includeRight) ∧
      (TauCeti.Bialgebra.TensorProduct.projectLeft.toCoalgHom.comp
          (trivialBialgEquiv R
            (TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra R n).obj
            (TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra R m).obj).toBialgHom.toCoalgHom =
        counitRetractLeft _) ∧
      (TauCeti.Bialgebra.TensorProduct.projectRight.toCoalgHom.comp
          (trivialBialgEquiv R
            (TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra R n).obj
            (TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra R m).obj).toBialgHom.toCoalgHom =
        counitRetractRight _) :=
  ⟨TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra_obj R n,
    TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra_obj R m,
    finiteTypeSLCoordinate_bicrossedTrivial_finiteType R n m,
    finiteTypeSLCoordinate_bicrossedTrivial_includeLeft R n m,
    finiteTypeSLCoordinate_bicrossedTrivial_includeRight R n m,
    finiteTypeSLCoordinate_bicrossedTrivial_counitRetractLeft R n m,
    finiteTypeSLCoordinate_bicrossedTrivial_counitRetractRight R n m⟩

end FiniteTypeWitness

section IntegralSeparationWitnesses

open Bialgebra Bialgebra.BicrossedProduct

/-- Over `ℤ`, `slCoordinateEntry ℤ 2 0 1` of `O(SL_2)` is nonzero, witnessed by
`SL2Borel.mk 1 1`. -/
theorem slCoordinateEntry_int_zero_one_ne_zero : slCoordinateEntry ℤ 2 0 1 ≠ 0 := fun h ↦ by
  have hev := congrArg (((TauCeti.SpecialLinear.pointsMulEquiv (R := ℤ) (A := ℤ) 2).symm
    (TauCeti.SL2Borel.mk 1 1).1).ofConv) h
  rw [slCoordinateEntry_pointsMulEquiv_symm, map_zero] at hev; simp at hev

/-- Over `ℤ`, `slCoordinateEntry ℤ 2 1 0` of `O(SL_2)` is nonzero, witnessed by
`[[0, -1], [1, 0]]`. -/
theorem slCoordinateEntry_int_one_zero_ne_zero : slCoordinateEntry ℤ 2 1 0 ≠ 0 := fun h ↦ by
  let s : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![0, -1; 1, 0], by decide⟩
  have hev := congrArg
    (((TauCeti.SpecialLinear.pointsMulEquiv (R := ℤ) (A := ℤ) 2).symm s).ofConv) h
  rw [slCoordinateEntry_pointsMulEquiv_symm, map_zero] at hev; simp [s] at hev

/-- Over `ℤ`, `slBorelCoordinateEntry ℤ 0 1` is nonzero, witnessed by `SL2Borel.mk 1 1`. -/
theorem slBorelCoordinateEntry_int_zero_one_ne_zero : slBorelCoordinateEntry ℤ 0 1 ≠ 0 :=
  fun h ↦ by
    have hev := congrArg (((TauCeti.SpecialLinear.Borel.pointsMulEquiv (R := ℤ) (A := ℤ)).symm
      (TauCeti.SL2Borel.mk 1 1)).ofConv) h
    rw [slBorelCoordinateEntry_pointsMulEquiv_symm_mk, map_zero] at hev; simp at hev

/-- Over `ℤ`, `slBorelCoordinateEntry ℤ 1 0 = 0`, separating `O(B_2)` from `O(SL_2)`. -/
theorem slBorelCoordinateEntry_int_one_zero_eq_zero : slBorelCoordinateEntry ℤ 1 0 = 0 :=
  slBorelCoordinateEntry_one_zero ℤ

/-- Over `ℤ`, `slBorelCoordinateEntry ℤ 0 0 ≠ 1`, witnessed by `SL2Borel.mk (-1) 0`. -/
theorem slBorelCoordinateEntry_int_zero_zero_ne_one : slBorelCoordinateEntry ℤ 0 0 ≠ 1 :=
  fun h ↦ by
    have hev := congrArg (((TauCeti.SpecialLinear.Borel.pointsMulEquiv (R := ℤ) (A := ℤ)).symm
      (TauCeti.SL2Borel.mk (-1) 0)).ofConv) h
    rw [slBorelCoordinateEntry_pointsMulEquiv_symm_mk, map_one] at hev; simp at hev

/-- Over `ℤ`, `slBorelCoordinateEntry ℤ 1 1 ≠ 1`, witnessed by `SL2Borel.mk (-1) 0`. -/
theorem slBorelCoordinateEntry_int_one_one_ne_one : slBorelCoordinateEntry ℤ 1 1 ≠ 1 :=
  fun h ↦ by
    have hev := congrArg (((TauCeti.SpecialLinear.Borel.pointsMulEquiv (R := ℤ) (A := ℤ)).symm
      (TauCeti.SL2Borel.mk (-1) 0)).ofConv) h
    rw [slBorelCoordinateEntry_pointsMulEquiv_symm_mk, map_one] at hev; simp at hev

/-- Over any commutative ring `R` with `(2 : R) ≠ 0`, `slBorelCoordinateEntry R 0 1` is genuinely
skew-primitive rather than primitive: `Δ(x_{01}) ≠ x_{01} ⊗ 1 + 1 ⊗ x_{01}`. -/
theorem slBorelCoordinateEntry_zero_one_not_primitive
    (R : Type u) [CommRing R] (h2 : (2 : R) ≠ 0) :
    Coalgebra.comul (R := R) (slBorelCoordinateEntry R 0 1) ≠
      slBorelCoordinateEntry R 0 1 ⊗ₜ[R] 1 + 1 ⊗ₜ[R] slBorelCoordinateEntry R 0 1 := by
  intro h
  let pt (t : Rˣ) (u : R) := ((TauCeti.SpecialLinear.Borel.pointsMulEquiv (R := R) (A := R)).symm
    (TauCeti.SL2Borel.mk t u)).ofConv
  have hev := congrArg
    (Algebra.TensorProduct.lift (pt (-1) 0) (pt 1 1) fun _ _ ↦ Commute.all _ _) h
  rw [slBorelCoordinateEntry_zero_one_comul] at hev
  dsimp only [pt] at hev
  rw [map_add, map_add, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul,
    Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul, map_one, map_one,
    slBorelCoordinateEntry_pointsMulEquiv_symm_mk, slBorelCoordinateEntry_pointsMulEquiv_symm_mk,
    slBorelCoordinateEntry_pointsMulEquiv_symm_mk,
    slBorelCoordinateEntry_pointsMulEquiv_symm_mk] at hev
  have h1 : ((-1 : R) * (1 : R) + 0 * 1) = (0 * 1 + 1 * 1 : R) := by
    simpa only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Units.val_neg, Units.val_one, inv_one] using hev
  have h2' : (2 : R) = 0 := by
    calc (2 : R) = 1 + 1 := one_add_one_eq_two.symm
      _ = (0 * 1 + 1 * 1) - ((-1 : R) * 1 + 0 * 1) := by ring
      _ = 0 := sub_eq_zero.mpr h1.symm
  exact h2 h2'

/-- Concrete `ℚ` specialization showing `slBorelCoordinateEntry ℚ 0 1` is not primitive. -/
theorem slBorelCoordinateEntry_rat_zero_one_not_primitive :
    Coalgebra.comul (R := ℚ) (slBorelCoordinateEntry ℚ 0 1) ≠
      slBorelCoordinateEntry ℚ 0 1 ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] slBorelCoordinateEntry ℚ 0 1 :=
  slBorelCoordinateEntry_zero_one_not_primitive ℚ (by norm_num)

/-- Transported `(0, 1)` coordinate entry inside `(finiteTypeCoordinateHopfAlgebra ℤ 2).obj`. -/
noncomputable def finiteTypeSLCoordinateIntEntryZeroOne :
    (TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra ℤ 2).obj :=
  (eqToIso (TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra_obj ℤ 2)).inv.hom
    (slCoordinateEntry ℤ 2 0 1)

/-- Over `ℤ`, the pure tensor `x_{01} ⋈ x_{01}` in the trivial bicrossed product
`O(SL_2) ⋈ O(SL_2)` is nonzero. -/
theorem finiteTypeSLCoordinate_int_bowtie_ne_zero :
    bowtie (mp := MatchedPair.trivial ℤ
      (TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra ℤ 2).obj
      (TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra ℤ 2).obj)
      finiteTypeSLCoordinateIntEntryZeroOne finiteTypeSLCoordinateIntEntryZeroOne ≠ 0 := by
  intro h
  let iso := eqToIso (TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra_obj ℤ 2)
  let φ0 := ((TauCeti.SpecialLinear.pointsMulEquiv (R := ℤ) (A := ℤ) 2).symm
    (TauCeti.SL2Borel.mk 1 1).1).ofConv
  let φ := φ0.comp iso.hom.hom.toAlgHom
  have hev := congrArg (lift _ φ φ (isBicrossedPair_trivial_of_commSemiring φ φ)) h
  rw [lift_bowtie, map_zero] at hev
  have him : φ finiteTypeSLCoordinateIntEntryZeroOne = 1 := by
    rw [finiteTypeSLCoordinateIntEntryZeroOne]
    change φ0 (iso.hom.hom (iso.inv.hom (slCoordinateEntry ℤ 2 0 1))) = 1
    rw [← BialgHom.comp_apply, ← CommHopfAlgCat.hom_comp, iso.inv_hom_id,
      TauCeti.CommHopfAlgCat.hom_id_eq_bialgHom_id, BialgHom.id_apply]
    dsimp only [φ0]
    rw [slCoordinateEntry_pointsMulEquiv_symm, TauCeti.SL2Borel.coe_mk]; simp
  rw [him, mul_one] at hev; norm_num at hev

/-- Over `ℤ`, the trivial bicrossed product of two finite-type `O(SL_2)` coordinate Hopf algebras
is nontrivial. -/
theorem finiteTypeSLCoordinate_int_bicrossed_nontrivial :
    Nontrivial
      (BicrossedProduct
        (MatchedPair.trivial ℤ
          (TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra ℤ 2).obj
          (TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra ℤ 2).obj)) :=
  ⟨⟨_, 0, finiteTypeSLCoordinate_int_bowtie_ne_zero⟩⟩

end IntegralSeparationWitnesses

end Algebra.SLHopfBicrossedInterop

end
