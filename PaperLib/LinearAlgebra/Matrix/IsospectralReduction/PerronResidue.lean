/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.Analysis.Contour.Residue.Basic
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.LaurentSeries
import TauCeti.FieldTheory.RatFunc.Mobius

/-!
# Rational Matrix Resolvents, Simple-Pole Residues, and Perron–Frobenius Centrality Invariance

Rational and scalar matrix resolvents `(X • 1 - A)⁻¹` and `(ζ • 1 - A)⁻¹`, power-submatrix
commutation equivalences via Laurent expansion at infinity, Cramer's diagonal resolvent formula
and symmetric two-vertex cospectrality, rank-one resolvent residues at simple eigenvalues
(punctured limits and `TauCeti.Contour.residue`), and Perron–Frobenius eigenvector centrality
invariance under latent restricted-resolvent symmetries.

## Main definitions

* `PaperLib.Matrix.ratResolvent`, `PaperLib.Matrix.scalarResolvent`: rational and scalar matrix
  resolvents.

## Main results

* `PaperLib.Matrix.map_C_mul_submatrix_ratResolvent_comm_iff`,
  `PaperLib.Matrix.ratResolvent_diag_eq_div_charpoly`,
  `PaperLib.Matrix.IsSymm.swap_permMatrix_comm_submatrix_ratResolvent_iff_pow_diag_eq`:
  power-submatrix commutation, diagonal Cramer formula, and symmetric two-vertex cospectrality.
* `PaperLib.Matrix.scalarResolvent_eq_add_of_simple_eigenspace`,
  `PaperLib.Matrix.tendsto_sub_smul_submatrix_scalarResolvent_of_simple_eigenspace`,
  `PaperLib.Matrix.residue_submatrix_scalarResolvent_of_simple_eigenspace`: simple-pole
  decomposition, punctured limit, and complex contour residue.
* `PaperLib.Matrix.IsIrreducible.exists_perron_eigenvectors`,
  `PaperLib.Matrix.IsIrreducible.tendsto_sub_smul_submatrix_scalarResolvent`,
  `PaperLib.Matrix.IsIrreducible.residue_submatrix_scalarResolvent_ofReal`,
  `PaperLib.Matrix.IsIrreducible.perron_eigenvector_invariant_of_comm_submatrix_ratResolvent`,
  `PaperLib.Matrix.IsIrreducible.left_perron_eigenvector_invariant_of_comm_submatrix_ratResolvent`:
  Perron residue and centrality invariance under latent symmetries.

## References

* L. Bunimovich and B. Webb, *Isospectral Transformations: A New Approach to Analyzing
  Multidimensional Systems and Networks*, Springer Monographs in Mathematics, Springer, 2014,
  DOI `10.1007/978-1-4939-1375-6`.
* M. Kempton, J. Sinkovic, D. Smith, and B. Z. Webb, *Characterizing cospectral vertices via
  isospectral reduction*, Linear Algebra and its Applications (2020),
  DOI `10.1016/j.laa.2020.02.020`.
* T. Kato, *Perturbation Theory for Linear Operators*, Classics in Mathematics, Springer, 1995,
  DOI `10.1007/978-3-642-66282-9`.
* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, SIAM, 1994,
  DOI `10.1137/1.9781611971262`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  DOI `10.1017/cbo9781139020411`.
-/

public section

open Filter Topology Polynomial
open scoped Matrix

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Rational and scalar matrix resolvents -/

section ResolventDefs

variable {ι K R : Type*} [Fintype ι] [DecidableEq ι]

/-- The **rational matrix resolvent** `(X • 1 - A)⁻¹` of a square matrix `A` over `RatFunc K`. -/
noncomputable def ratResolvent [CommRing K] [IsDomain K] (A : Matrix ι ι K) :
    Matrix ι ι (RatFunc K) :=
  ((RatFunc.X : RatFunc K) • (1 : Matrix ι ι (RatFunc K)) - A.map RatFunc.C)⁻¹

/-- The defining equation of `PaperLib.Matrix.ratResolvent`. -/
theorem ratResolvent_def [CommRing K] [IsDomain K] (A : Matrix ι ι K) :
    ratResolvent A =
      ((RatFunc.X : RatFunc K) • (1 : Matrix ι ι (RatFunc K)) - A.map RatFunc.C)⁻¹ := by
  unfold ratResolvent; rfl

/-- The **scalar matrix resolvent** `(ζ • 1 - A)⁻¹` of a square matrix `A` at `ζ : R`. -/
noncomputable def scalarResolvent [CommRing R] (A : Matrix ι ι R) (ζ : R) : Matrix ι ι R :=
  (ζ • (1 : Matrix ι ι R) - A)⁻¹

/-- The defining equation of `PaperLib.Matrix.scalarResolvent`. -/
theorem scalarResolvent_def [CommRing R] (A : Matrix ι ι R) (ζ : R) :
    scalarResolvent A ζ = (ζ • (1 : Matrix ι ι R) - A)⁻¹ := by
  unfold scalarResolvent; rfl

@[simp, grind =]
theorem ratResolvent_transpose [CommRing K] [IsDomain K] (A : Matrix ι ι K) :
    ratResolvent (Aᵀ) = (ratResolvent A)ᵀ := by
  simp only [ratResolvent_def, transpose_nonsing_inv, transpose_sub, transpose_smul, transpose_one,
    transpose_map]

@[simp, grind =]
theorem scalarResolvent_transpose [CommRing R] (A : Matrix ι ι R) (ζ : R) :
    scalarResolvent (Aᵀ) ζ = (scalarResolvent A ζ)ᵀ := by
  simp only [scalarResolvent_def, transpose_nonsing_inv, transpose_sub, transpose_smul,
    transpose_one]

/-- Field homomorphisms commute with `PaperLib.Matrix.scalarResolvent`. -/
theorem scalarResolvent_map_of_fieldHom {L : Type*} [Field K] [Field L]
    (φ : K →+* L) (A : Matrix ι ι K) (ζ : K) :
    scalarResolvent (A.map φ) (φ ζ) = (scalarResolvent A ζ).map φ := by
  rw [scalarResolvent_def, scalarResolvent_def, inv_def, inv_def,
    show φ ζ • (1 : Matrix ι ι L) - A.map φ = φ.mapMatrix (ζ • (1 : Matrix ι ι K) - A) by
      ext i j; by_cases hij : i = j <;> simp [hij], ← RingHom.map_det, ← RingHom.map_adjugate]
  ext i j; simp [Ring.inverse_eq_inv']

@[simp, grind =]
theorem scalarResolvent_map_ofReal (A : Matrix ι ι ℝ) (ζ : ℝ) :
    scalarResolvent (A.map Complex.ofReal) (ζ : ℂ) = (scalarResolvent A ζ).map Complex.ofReal :=
  scalarResolvent_map_of_fieldHom Complex.ofRealHom A ζ

/-- The pencil `X • 1 - A` is the image of `A.charmatrix` under `algebraMap K[X] (RatFunc K)`. -/
theorem map_charmatrix_ratFunc [CommRing K] [IsDomain K] (A : Matrix ι ι K) :
    A.charmatrix.map (algebraMap K[X] (RatFunc K)) =
      (RatFunc.X : RatFunc K) • (1 : Matrix ι ι (RatFunc K)) - A.map RatFunc.C := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [charmatrix_apply_eq, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  · simp [hij, RatFunc.algebraMap_C]

@[simp, grind =]
theorem det_X_smul_one_sub_map_C [CommRing K] [IsDomain K] (A : Matrix ι ι K) :
    ((RatFunc.X : RatFunc K) • (1 : Matrix ι ι (RatFunc K)) - A.map RatFunc.C).det =
      algebraMap K[X] (RatFunc K) A.charpoly := by
  rw [← map_charmatrix_ratFunc, ← RingHom.mapMatrix_apply, ← RingHom.map_det, charpoly]

private lemma map_charmatrix_ratFunc_det_ne_zero [CommRing K] [IsDomain K] (A : Matrix ι ι K) :
    algebraMap K[X] (RatFunc K) A.charpoly ≠ 0 :=
  (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr A.charpoly_monic.ne_zero

/-- Over an integral domain `K`, `X • 1 - A` is invertible in `Matrix ι ι (RatFunc K)`. -/
theorem isUnit_X_smul_one_sub_map_C [CommRing K] [IsDomain K] (A : Matrix ι ι K) :
    IsUnit ((RatFunc.X : RatFunc K) • (1 : Matrix ι ι (RatFunc K)) - A.map RatFunc.C) := by
  rw [isUnit_iff_isUnit_det, det_X_smul_one_sub_map_C, isUnit_iff_ne_zero]
  exact map_charmatrix_ratFunc_det_ne_zero A

/-- Right-inverse identity `(X • 1 - A) * ratResolvent A = 1`. -/
@[simp, grind =]
theorem X_smul_one_sub_mul_ratResolvent [CommRing K] [IsDomain K] (A : Matrix ι ι K) :
    ((RatFunc.X : RatFunc K) • (1 : Matrix ι ι (RatFunc K)) - A.map RatFunc.C) *
      ratResolvent A = 1 :=
  mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (isUnit_X_smul_one_sub_map_C A))

/-- Left-inverse identity `ratResolvent A * (X • 1 - A) = 1`. -/
@[simp, grind =]
theorem ratResolvent_mul_X_smul_one_sub [CommRing K] [IsDomain K] (A : Matrix ι ι K) :
    ratResolvent A *
      ((RatFunc.X : RatFunc K) • (1 : Matrix ι ι (RatFunc K)) - A.map RatFunc.C) = 1 :=
  nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (isUnit_X_smul_one_sub_map_C A))

@[simp, grind =]
theorem ratResolvent_zero [CommRing K] [IsDomain K] :
    ratResolvent (0 : Matrix ι ι K) =
      (RatFunc.X : RatFunc K)⁻¹ • (1 : Matrix ι ι (RatFunc K)) :=
  inv_eq_right_inv <| by
    have hX : (RatFunc.X : RatFunc K) ≠ 0 := by
      rw [← RatFunc.algebraMap_X]
      exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr Polynomial.X_ne_zero
    simp [smul_smul, inv_mul_cancel₀ hX]

/-- **Cramer's adjugate identity**: clearing `A.charpoly` recovers `A.charmatrix.adjugate`. -/
theorem algebraMap_charpoly_smul_ratResolvent [CommRing K] [IsDomain K] (A : Matrix ι ι K) :
    algebraMap K[X] (RatFunc K) A.charpoly • ratResolvent A =
      A.charmatrix.adjugate.map (algebraMap K[X] (RatFunc K)) := by
  rw [ratResolvent_def, inv_def, det_X_smul_one_sub_map_C, smul_smul, Ring.inverse_eq_inv',
    mul_inv_cancel₀ (map_charmatrix_ratFunc_det_ne_zero A), one_smul, ← map_charmatrix_ratFunc,
    ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate, RingHom.mapMatrix_apply]

/-- Entrywise Cramer formula for `PaperLib.Matrix.ratResolvent`. -/
theorem ratResolvent_apply_eq_div [CommRing K] [IsDomain K] (A : Matrix ι ι K) (i j : ι) :
    ratResolvent A i j =
      algebraMap K[X] (RatFunc K) (A.charmatrix.adjugate i j) /
        algebraMap K[X] (RatFunc K) A.charpoly :=
  eq_div_of_mul_eq (map_charmatrix_ratFunc_det_ne_zero A)
    (by rw [mul_comm]; exact congr_fun (congr_fun (algebraMap_charpoly_smul_ratResolvent A) i) j)

/-- Commutation with a restricted rational resolvent implies commutation with the restricted
scalar resolvent at every `ζ : K`. -/
theorem comm_submatrix_scalarResolvent_of_comm_ratResolvent {κ : Type*} [Fintype κ] [Field K]
    {A : Matrix ι ι K} {f : κ → ι} {Q : Matrix κ κ K}
    (hcomm : Q.map RatFunc.C * (ratResolvent A).submatrix f f =
      (ratResolvent A).submatrix f f * Q.map RatFunc.C) (ζ : K) :
    Q * (scalarResolvent A ζ).submatrix f f = (scalarResolvent A ζ).submatrix f f * Q := by
  have hrat : Q.map RatFunc.C *
      (A.charmatrix.adjugate.map (algebraMap K[X] (RatFunc K))).submatrix f f =
      (A.charmatrix.adjugate.map (algebraMap K[X] (RatFunc K))).submatrix f f *
        Q.map RatFunc.C := by
    have hsmul := congrArg (algebraMap K[X] (RatFunc K) A.charpoly • ·) hcomm
    rw [← Matrix.mul_smul, ← Matrix.smul_mul] at hsmul
    rwa [show algebraMap K[X] (RatFunc K) A.charpoly • (ratResolvent A).submatrix f f =
      (A.charmatrix.adjugate.map (algebraMap K[X] (RatFunc K))).submatrix f f from by
        rw [← algebraMap_charpoly_smul_ratResolvent]; rfl] at hsmul
  have hpoly : Q.map Polynomial.C * A.charmatrix.adjugate.submatrix f f =
      A.charmatrix.adjugate.submatrix f f * Q.map Polynomial.C :=
    Matrix.ext fun u v ↦ RatFunc.algebraMap_injective K <| by
      simpa [Matrix.mul_apply, map_sum, map_mul, RatFunc.algebraMap_C] using
        congr_fun (congr_fun hrat u) v
  have hadj : (Polynomial.evalRingHom ζ).mapMatrix A.charmatrix.adjugate =
      (ζ • (1 : Matrix ι ι K) - A).adjugate := by
    rw [RingHom.map_adjugate]; congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
  have heval : Q * ((ζ • (1 : Matrix ι ι K) - A).adjugate).submatrix f f =
      ((ζ • (1 : Matrix ι ι K) - A).adjugate).submatrix f f * Q :=
    Matrix.ext fun u v ↦ by
      have h' (i j : ι) : Polynomial.evalRingHom ζ (A.charmatrix.adjugate i j) =
          (ζ • (1 : Matrix ι ι K) - A).adjugate i j := congr_fun (congr_fun hadj i) j
      simpa [Matrix.mul_apply, map_sum, map_mul, h'] using
        congrArg (Polynomial.evalRingHom ζ) (congr_fun (congr_fun hpoly u) v)
  rw [show (scalarResolvent A ζ).submatrix f f =
      Ring.inverse (ζ • (1 : Matrix ι ι K) - A).det •
        ((ζ • (1 : Matrix ι ι K) - A).adjugate).submatrix f f from by
      rw [scalarResolvent_def, inv_def]; rfl,
    Matrix.mul_smul, Matrix.smul_mul, heval]

end ResolventDefs

/-! ### Power-submatrix commutation and symmetric two-vertex cospectrality -/

section PowerSubmatrixEquivalence

variable {ι κ K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

private noncomputable def ratFuncToLaurentAtInf : RatFunc K →+* LaurentSeries K :=
  (IsFractionRing.lift (FaithfulSMul.algebraMap_injective K[X] (LaurentSeries K))).comp
    (RatFunc.branchPointAut K (Equiv.swap 0 2)).toRingHom

private lemma ratFuncToLaurentAtInf_apply (x : RatFunc K) :
    ratFuncToLaurentAtInf x =
      IsFractionRing.lift (FaithfulSMul.algebraMap_injective K[X] (LaurentSeries K))
        (RatFunc.branchPointAut K (Equiv.swap 0 2) x) := rfl

private lemma ratFuncToLaurentAtInf_C (c : K) :
    ratFuncToLaurentAtInf (RatFunc.C c) = HahnSeries.C c := by
  rw [ratFuncToLaurentAtInf_apply, ← RatFunc.algebraMap_eq_C, AlgEquiv.commutes,
    RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, IsFractionRing.lift_algebraMap]
  change (HahnSeries.ofPowerSeries ℤ K) ((Polynomial.C c : K[X]) : PowerSeries K) = _
  simp [HahnSeries.ofPowerSeries_C]

private lemma ratFuncToLaurentAtInf_X :
    ratFuncToLaurentAtInf (RatFunc.X : RatFunc K) = HahnSeries.single (-1 : ℤ) 1 := by
  rw [ratFuncToLaurentAtInf_apply, RatFunc.branchPointAut_swap_zero_two_X, map_inv₀,
    ← RatFunc.algebraMap_X, IsFractionRing.lift_algebraMap,
    show algebraMap K[X] (LaurentSeries K) Polynomial.X = HahnSeries.single (1 : ℤ) 1 from by
      change (HahnSeries.ofPowerSeries ℤ K) ((Polynomial.X : K[X]) : PowerSeries K) = _
      simp [HahnSeries.ofPowerSeries_X],
    HahnSeries.inv_single, inv_one]

private noncomputable def powPowerSeriesMatrix (A : Matrix ι ι K) : Matrix ι ι (PowerSeries K) :=
  Matrix.of fun i j ↦ PowerSeries.mk fun n ↦ (A ^ n) i j

private lemma one_sub_X_smul_mul_powPowerSeriesMatrix (A : Matrix ι ι K) :
    ((1 : Matrix ι ι (PowerSeries K)) -
      (PowerSeries.X : PowerSeries K) • A.map PowerSeries.C) *
      powPowerSeriesMatrix A = (1 : Matrix ι ι (PowerSeries K)) := by
  refine Matrix.ext fun i j ↦ PowerSeries.ext fun n ↦ ?_
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply,
    map_sub, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum, map_sum]
  cases n with
  | zero => simp [powPowerSeriesMatrix, Matrix.one_apply]
  | succ k =>
    rw [show PowerSeries.coeff (k + 1) ((1 : Matrix ι ι (PowerSeries K)) i j) = 0 by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij], sub_eq_zero, powPowerSeriesMatrix,
      Matrix.of_apply, PowerSeries.coeff_mk, pow_succ', Matrix.mul_apply]
    exact (Finset.sum_congr rfl fun l _ ↦ by
      rw [PowerSeries.coeff_succ_X_mul]; simp [PowerSeries.coeff_C_mul]).symm

private lemma ratResolvent_map_laurentAtInf (A : Matrix ι ι K) :
    (ratResolvent A).map (ratFuncToLaurentAtInf (K := K)) =
      HahnSeries.single (1 : ℤ) (1 : K) •
        (powPowerSeriesMatrix A).map (HahnSeries.ofPowerSeries ℤ K) := by
  set φ := ratFuncToLaurentAtInf (K := K)
  set P := (RatFunc.X : RatFunc K) • (1 : Matrix ι ι (RatFunc K)) - A.map RatFunc.C
  have hfactor : P.map φ * (HahnSeries.single (1 : ℤ) (1 : K) • 1) =
      ((1 : Matrix ι ι (PowerSeries K)) -
        (PowerSeries.X : PowerSeries K) • A.map PowerSeries.C).map
        (HahnSeries.ofPowerSeries ℤ K) := Matrix.ext fun i j ↦ by
    simp only [P, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, Matrix.map_apply,
      Matrix.sub_apply, smul_eq_mul, map_sub, map_mul]
    by_cases hij : i = j <;> [subst hij; skip] <;>
      simp [*, φ, ratFuncToLaurentAtInf_X, ratFuncToLaurentAtInf_C, mul_sub,
        HahnSeries.single_mul_single, HahnSeries.ofPowerSeries_X, HahnSeries.ofPowerSeries_C,
        HahnSeries.C_apply]
  have hM : P.map φ * (HahnSeries.single (1 : ℤ) (1 : K) •
      (powPowerSeriesMatrix A).map (HahnSeries.ofPowerSeries ℤ K)) = 1 := by
    rw [show HahnSeries.single (1 : ℤ) (1 : K) •
        (powPowerSeriesMatrix A).map (HahnSeries.ofPowerSeries ℤ K) =
      (HahnSeries.single (1 : ℤ) (1 : K) • (1 : Matrix ι ι (LaurentSeries K))) *
        (powPowerSeriesMatrix A).map (HahnSeries.ofPowerSeries ℤ K) by simp,
      ← Matrix.mul_assoc, hfactor]
    simpa [RingHom.mapMatrix_apply] using
      congrArg (HahnSeries.ofPowerSeries ℤ K).mapMatrix
        (one_sub_X_smul_mul_powPowerSeriesMatrix A)
  rw [← Matrix.mul_one ((ratResolvent A).map φ), ← hM, ← Matrix.mul_assoc,
    show (ratResolvent A).map φ * P.map φ = 1 by
      rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul,
        ratResolvent_mul_X_smul_one_sub, map_one], Matrix.one_mul]

private lemma ratResolvent_laurentAtInf_coeff_succ (A : Matrix ι ι K) (i j : ι) (n : ℕ) :
    (ratFuncToLaurentAtInf (ratResolvent A i j)).coeff (n + 1 : ℤ) = (A ^ n) i j := by
  have h := congr_fun (congr_fun (ratResolvent_map_laurentAtInf A) i) j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h
  rw [h, show (n + 1 : ℤ) = (n : ℤ) + 1 by omega, HahnSeries.coeff_single_mul_add, one_mul,
    PowerSeries.coeff_coe]; simp [powPowerSeriesMatrix]

private lemma ratResolvent_laurentAtInf_coeff_nonpos (A : Matrix ι ι K) (i j : ι)
    {m : ℤ} (hm : m ≤ 0) : (ratFuncToLaurentAtInf (ratResolvent A i j)).coeff m = 0 := by
  have h := congr_fun (congr_fun (ratResolvent_map_laurentAtInf A) i) j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h
  rw [h, show m = (m - 1) + 1 by omega, HahnSeries.coeff_single_mul_add, one_mul,
    PowerSeries.coeff_coe, ite_eq_left (by omega)]

/-- **Power-submatrix equivalence for restricted rational resolvents.** Over any field `K`, a
constant matrix `Q : Matrix κ κ K` commutes with `(ratResolvent A).submatrix f f` iff `Q` commutes
with `(A ^ n).submatrix f f` for every `n : ℕ`. -/
theorem map_C_mul_submatrix_ratResolvent_comm_iff [Fintype κ]
    (A : Matrix ι ι K) (f : κ → ι) (Q : Matrix κ κ K) :
    Q.map RatFunc.C * (ratResolvent A).submatrix f f =
        (ratResolvent A).submatrix f f * Q.map RatFunc.C ↔
      ∀ n : ℕ, Q * (A ^ n).submatrix f f = (A ^ n).submatrix f f * Q := by
  set φ := ratFuncToLaurentAtInf (K := K)
  have hCmul (c : K) (x : LaurentSeries K) (m : ℤ) : (HahnSeries.C c * x).coeff m = c * x.coeff m :=
    by rw [HahnSeries.C_apply, show m = m + 0 by omega, HahnSeries.coeff_single_mul_add, add_zero]
  have hcoeff (u v : κ) (m : ℤ) :
      (φ ((Q.map RatFunc.C * (ratResolvent A).submatrix f f) u v)).coeff m =
        ∑ w : κ, Q u w * (φ (ratResolvent A (f w) (f v))).coeff m ∧
      (φ (((ratResolvent A).submatrix f f * Q.map RatFunc.C) u v)).coeff m =
        ∑ w : κ, (φ (ratResolvent A (f u) (f w))).coeff m * Q w v := by
    refine ⟨?_, ?_⟩ <;> rw [Matrix.mul_apply, map_sum, HahnSeries.coeff_sum]
    · exact Finset.sum_congr rfl fun w _ ↦ by simp [map_mul, φ, ratFuncToLaurentAtInf_C]
    · exact Finset.sum_congr rfl fun w _ ↦ by
        simp only [Matrix.map_apply, submatrix_apply, map_mul, φ, ratFuncToLaurentAtInf_C]
        rw [mul_comm, hCmul, mul_comm]
  constructor
  · intro h n; refine Matrix.ext fun u v ↦ ?_
    have hm := congrArg (fun x : RatFunc K ↦ (φ x).coeff (n + 1 : ℤ)) (congr_fun (congr_fun h u) v)
    rw [(hcoeff u v (n + 1 : ℤ)).1, (hcoeff u v (n + 1 : ℤ)).2] at hm
    simp only [φ, ratResolvent_laurentAtInf_coeff_succ] at hm
    simpa only [Matrix.mul_apply, submatrix_apply] using hm
  · intro h; refine Matrix.ext fun u v ↦ φ.injective (HahnSeries.ext_iff.mpr (funext fun m ↦ ?_))
    rw [(hcoeff u v m).1, (hcoeff u v m).2]
    rcases le_or_gt m 0 with hm | hm
    · simp only [φ, ratResolvent_laurentAtInf_coeff_nonpos A _ _ hm, mul_zero, zero_mul]
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = (n + 1 : ℤ) := ⟨(m - 1).toNat, by omega⟩
      simp only [φ, ratResolvent_laurentAtInf_coeff_succ]
      simpa only [Matrix.mul_apply, submatrix_apply] using congr_fun (congr_fun (h n) u) v

/-- Specialization of `PaperLib.Matrix.map_C_mul_submatrix_ratResolvent_comm_iff` to a permutation
matrix `σ.permMatrix K`. -/
theorem permMatrix_mul_submatrix_ratResolvent_comm_iff [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι K) (f : κ → ι) (σ : Equiv.Perm κ) :
    (σ.permMatrix K).map RatFunc.C * (ratResolvent A).submatrix f f =
        (ratResolvent A).submatrix f f * (σ.permMatrix K).map RatFunc.C ↔
      ∀ n : ℕ, σ.permMatrix K * (A ^ n).submatrix f f =
        (A ^ n).submatrix f f * σ.permMatrix K :=
  map_C_mul_submatrix_ratResolvent_comm_iff A f (σ.permMatrix K)

/-- Specialization of `PaperLib.Matrix.permMatrix_mul_submatrix_ratResolvent_comm_iff` to
`S : Set ι`. -/
theorem permMatrix_mul_submatrix_val_ratResolvent_comm_iff (A : Matrix ι ι K)
    (S : Set ι) [Fintype S] (σ : Equiv.Perm S) :
    (σ.permMatrix K).map RatFunc.C * (ratResolvent A).submatrix Subtype.val Subtype.val =
        (ratResolvent A).submatrix Subtype.val Subtype.val * (σ.permMatrix K).map RatFunc.C ↔
      ∀ n : ℕ, σ.permMatrix K * (A ^ n).submatrix Subtype.val Subtype.val =
        (A ^ n).submatrix Subtype.val Subtype.val * σ.permMatrix K :=
  map_C_mul_submatrix_ratResolvent_comm_iff A Subtype.val (σ.permMatrix K)

/-- Two entries of `ratResolvent A` coincide iff the corresponding entries of all `A ^ n` agree. -/
theorem ratResolvent_apply_eq_iff_pow_apply_eq (A : Matrix ι ι K) (a b c d : ι) :
    ratResolvent A a b = ratResolvent A c d ↔ ∀ n : ℕ, (A ^ n) a b = (A ^ n) c d := by
  constructor
  · intro h n
    have hm := congrArg (fun x : RatFunc K ↦ (ratFuncToLaurentAtInf x).coeff (n + 1 : ℤ)) h
    rwa [ratResolvent_laurentAtInf_coeff_succ, ratResolvent_laurentAtInf_coeff_succ] at hm
  · intro h
    refine (ratFuncToLaurentAtInf (K := K)).injective (HahnSeries.ext_iff.mpr (funext fun m ↦ ?_))
    rcases le_or_gt m 0 with hm | hm
    · rw [ratResolvent_laurentAtInf_coeff_nonpos A a b hm,
        ratResolvent_laurentAtInf_coeff_nonpos A c d hm]
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = (n + 1 : ℤ) := ⟨(m - 1).toNat, by omega⟩
      rw [ratResolvent_laurentAtInf_coeff_succ, ratResolvent_laurentAtInf_coeff_succ, h n]

/-- Diagonal entry of the adjugate equals the principal minor deleting row and column `u`. -/
theorem adjugate_diag_eq_det_submatrix {R : Type*} [CommRing R] (M : Matrix ι ι R) (u : ι) :
    M.adjugate u u = (M.submatrix (Subtype.val : {v : ι // v ≠ u} → ι) Subtype.val).det := by
  let e : Unit ⊕ {v : ι // v ≠ u} ≃ ι :=
    { toFun := Sum.elim (fun _ ↦ u) Subtype.val
      invFun := fun v ↦ if h : v = u then Sum.inl () else Sum.inr ⟨v, h⟩
      left_inv := fun x ↦ by cases x with | inl x => cases x; simp | inr v => simp [v.2]
      right_inv := fun v ↦ by by_cases h : v = u <;> simp [h] }
  rw [adjugate_apply, ← det_submatrix_equiv_self e,
    show (M.updateRow u (Pi.single u 1)).submatrix e e =
      fromBlocks (1 : Matrix Unit Unit R) 0 (of fun v _ ↦ M v.1 u)
        (M.submatrix (Subtype.val : {v : ι // v ≠ u} → ι) Subtype.val) by
      ext x y; cases x with
      | inl x => cases y with | inl y => cases x; cases y; simp [e] | inr y => simp [e, y.2]
      | inr x => cases y with | inl y => simp [e, x.2] | inr y => simp [e, x.2],
    det_fromBlocks_zero₁₂, det_one, one_mul]

/-- **Cramer's diagonal resolvent formula**: `ratResolvent A u u` is the ratio of the
characteristic polynomial of the vertex-deleted submatrix at `u` to `A.charpoly`. -/
theorem ratResolvent_diag_eq_div_charpoly (A : Matrix ι ι K) (u : ι) :
    ratResolvent A u u =
      algebraMap K[X] (RatFunc K)
          (A.submatrix (Subtype.val : {v : ι // v ≠ u} → ι) Subtype.val).charpoly /
        algebraMap K[X] (RatFunc K) A.charpoly := by
  rw [ratResolvent_apply_eq_div, adjugate_diag_eq_det_submatrix,
    show A.charmatrix.submatrix (Subtype.val : {v : ι // v ≠ u} → ι) Subtype.val =
      (A.submatrix (Subtype.val : {v : ι // v ≠ u} → ι) Subtype.val).charmatrix by
      ext ⟨i, hi⟩ ⟨j, hj⟩; by_cases hij : i = j
      · subst hij; simp [charmatrix_apply_eq]
      · simp [charmatrix_apply_ne _ _ _ hij,
          charmatrix_apply_ne _ _ _ (show (⟨i, hi⟩ : {v : ι // v ≠ u}) ≠ ⟨j, hj⟩ from
            fun h ↦ hij (congrArg Subtype.val h))]]
  rfl

/-- Two diagonal entries of `ratResolvent A` coincide iff the vertex-deleted submatrices have
equal characteristic polynomials. -/
theorem ratResolvent_diag_eq_iff_charpoly_submatrix_eq (A : Matrix ι ι K) (a b : ι) :
    ratResolvent A a a = ratResolvent A b b ↔
      (A.submatrix (Subtype.val : {v : ι // v ≠ a} → ι) Subtype.val).charpoly =
        (A.submatrix (Subtype.val : {v : ι // v ≠ b} → ι) Subtype.val).charpoly := by
  have hdet := map_charmatrix_ratFunc_det_ne_zero A
  rw [ratResolvent_diag_eq_div_charpoly A a, ratResolvent_diag_eq_div_charpoly A b,
    div_eq_div_iff hdet hdet, mul_left_inj' hdet, (RatFunc.algebraMap_injective K).eq_iff]

/-- For a symmetric matrix `A`, the swap matrix commutes with the `2 × 2` restricted rational
resolvent at `![a, b]` iff `ratResolvent A a a = ratResolvent A b b`. -/
theorem IsSymm.swap_permMatrix_comm_submatrix_ratResolvent_iff_ratResolvent_diag_eq
    {A : Matrix ι ι K} (hA : A.IsSymm) (a b : ι) :
    ((Equiv.swap (0 : Fin 2) 1).permMatrix K).map RatFunc.C *
          (ratResolvent A).submatrix ![a, b] ![a, b] =
        (ratResolvent A).submatrix ![a, b] ![a, b] *
          ((Equiv.swap (0 : Fin 2) 1).permMatrix K).map RatFunc.C ↔
      ratResolvent A a a = ratResolvent A b b := by
  have hsymm : ratResolvent A a b = ratResolvent A b a := by
    simpa using congr_fun (congr_fun (by rw [← ratResolvent_transpose, hA.eq] :
      (ratResolvent A)ᵀ = ratResolvent A) b) a
  constructor
  · intro h; have h01 := congr_fun (congr_fun h 0) 1
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h01
    simpa [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply] using h01.symm
  · intro hdiag; refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [hsymm, hdiag]

/-- For a symmetric matrix `A`, the swap matrix commutes with the `2 × 2` restricted rational
resolvent at `![a, b]` iff `(A ^ n) a a = (A ^ n) b b` for all `n : ℕ`. -/
theorem IsSymm.swap_permMatrix_comm_submatrix_ratResolvent_iff_pow_diag_eq
    {A : Matrix ι ι K} (hA : A.IsSymm) (a b : ι) :
    ((Equiv.swap (0 : Fin 2) 1).permMatrix K).map RatFunc.C *
          (ratResolvent A).submatrix ![a, b] ![a, b] =
        (ratResolvent A).submatrix ![a, b] ![a, b] *
          ((Equiv.swap (0 : Fin 2) 1).permMatrix K).map RatFunc.C ↔
      ∀ n : ℕ, (A ^ n) a a = (A ^ n) b b := by
  rw [IsSymm.swap_permMatrix_comm_submatrix_ratResolvent_iff_ratResolvent_diag_eq hA,
    ratResolvent_apply_eq_iff_pow_apply_eq]

end PowerSubmatrixEquivalence

/-! ### Simple-eigenvalue resolvent decomposition, punctured limit, and contour residue -/

section VecMulVecHelpers

variable {ι K : Type*} [Fintype ι] [Field K]

private lemma vecMulVec_mulVec_eq (r s v : ι → K) : vecMulVec r s *ᵥ v = (s ⬝ᵥ v) • r := by
  ext i; simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma spectralProj_mul_self {r s : ι → K} (hsr : s ⬝ᵥ r ≠ 0) :
    ((s ⬝ᵥ r)⁻¹ • vecMulVec r s) * ((s ⬝ᵥ r)⁻¹ • vecMulVec r s) = (s ⬝ᵥ r)⁻¹ • vecMulVec r s := by
  rw [Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec]
  ext i j; simp only [Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hsr]

private lemma spectralProj_mul_eq {A : Matrix ι ι K} {ρ : K} {r s : ι → K} (hs : s ᵥ* A = ρ • s) :
    ((s ⬝ᵥ r)⁻¹ • vecMulVec r s) * A = ρ • ((s ⬝ᵥ r)⁻¹ • vecMulVec r s) := by
  rw [Matrix.smul_mul]; ext i j
  simp only [Matrix.smul_apply, Matrix.mul_apply, vecMulVec_apply, smul_eq_mul]
  rw [show ∑ k : ι, r i * s k * A k j = r i * (s ᵥ* A) j by
    simp only [vecMul, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    congr_fun hs j, Pi.smul_apply, smul_eq_mul]; ring

private lemma mul_spectralProj_eq {A : Matrix ι ι K} {ρ : K} {r s : ι → K} (hr : A *ᵥ r = ρ • r) :
    A * ((s ⬝ᵥ r)⁻¹ • vecMulVec r s) = ρ • ((s ⬝ᵥ r)⁻¹ • vecMulVec r s) := by
  rw [Matrix.mul_smul]; ext i j
  simp only [Matrix.smul_apply, Matrix.mul_apply, vecMulVec_apply, smul_eq_mul]
  rw [show ∑ k : ι, A i k * (r k * s j) = (A *ᵥ r) i * s j by
    simp only [mulVec, dotProduct, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    congr_fun hr i, Pi.smul_apply, smul_eq_mul]; ring

end VecMulVecHelpers

section Algebraic

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- Invertibility of `P + (ρ • 1 - A) * (1 - P)` at a simple eigenvalue `ρ`. -/
theorem isUnit_spectralProj_add_pencil_mul_compl {A : Matrix ι ι K} {ρ : K} {r s : ι → K}
    (hs : s ᵥ* A = ρ • s) (hsr : s ⬝ᵥ r ≠ 0)
    (hsimple : ∀ v : ι → K, A *ᵥ v = ρ • v → ∃ c : K, v = c • r) :
    let P : Matrix ι ι K := (s ⬝ᵥ r)⁻¹ • vecMulVec r s
    IsUnit (P + (ρ • (1 : Matrix ι ι K) - A) * (1 - P)) := by
  intro P; have hP_mul_P : P * P = P := spectralProj_mul_self hsr
  have hP_pen : P * (ρ • (1 : Matrix ι ι K) - A) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, spectralProj_mul_eq hs, sub_self]
  have hP_r : P *ᵥ r = r := by
    simp only [P, smul_mulVec, vecMulVec_mulVec_eq, smul_smul, inv_mul_cancel₀ hsr, one_smul]
  rw [← mulVec_injective_iff_isUnit]; intro v w hvw; set x := v - w
  have hker : (P + (ρ • (1 : Matrix ι ι K) - A) * (1 - P)) *ᵥ x = 0 := by
    rw [mulVec_sub, hvw, sub_self]
  have hPx : P *ᵥ x = 0 := by
    simpa [mulVec_zero, add_mulVec, mulVec_add, mulVec_mulVec, hP_mul_P, ← Matrix.mul_assoc,
      hP_pen] using congrArg (P *ᵥ ·) hker
  have hAx : A *ᵥ x = ρ • x := by
    rw [add_mulVec, hPx, zero_add, Matrix.mul_sub, Matrix.mul_one, sub_mulVec,
      ← mulVec_mulVec, hPx, mulVec_zero, sub_zero, sub_mulVec, smul_mulVec, one_mulVec,
      sub_eq_zero] at hker; exact hker.symm
  obtain ⟨c, hc⟩ := hsimple x hAx
  exact sub_eq_zero.mp (show x = 0 by rw [hc, ← hP_r, ← mulVec_smul, ← hc, hPx])

/-- **Exact rank-one resolvent decomposition at a simple eigenvalue**: whenever `ζ ≠ ρ` and
`U ζ = P + (ζ • 1 - A) * (1 - P)` is invertible, `scalarResolvent A ζ = (ζ - ρ)⁻¹ • P +
(1 - P) * (U ζ)⁻¹`. -/
theorem scalarResolvent_eq_add_of_simple_eigenspace {A : Matrix ι ι K} {ρ : K} {r s : ι → K}
    (hr : A *ᵥ r = ρ • r) (hs : s ᵥ* A = ρ • s) (hsr : s ⬝ᵥ r ≠ 0)
    {ζ : K} (hζ : ζ ≠ ρ)
    (hU : IsUnit ((s ⬝ᵥ r)⁻¹ • vecMulVec r s +
      (ζ • (1 : Matrix ι ι K) - A) * (1 - (s ⬝ᵥ r)⁻¹ • vecMulVec r s))) :
    let P : Matrix ι ι K := (s ⬝ᵥ r)⁻¹ • vecMulVec r s
    scalarResolvent A ζ =
      (ζ - ρ)⁻¹ • P + (1 - P) * (P + (ζ • (1 : Matrix ι ι K) - A) * (1 - P))⁻¹ := by
  intro P; set U : Matrix ι ι K := P + (ζ • (1 : Matrix ι ι K) - A) * (1 - P)
  have hP_mul_P : P * P = P := spectralProj_mul_self hsr
  have hP_mul_U : P * U = P := by
    rw [Matrix.mul_add, hP_mul_P, ← Matrix.mul_assoc,
      show P * (ζ • (1 : Matrix ι ι K) - A) = (ζ - ρ) • P by
        rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, spectralProj_mul_eq hs, sub_smul],
      Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one, hP_mul_P, sub_self, smul_zero, add_zero]
  have hdet : IsUnit U.det := (isUnit_iff_isUnit_det U).mp hU
  have hP_mul_Uinv : P * U⁻¹ = P := by
    conv_lhs => rw [← hP_mul_U]
    rw [Matrix.mul_assoc, mul_nonsing_inv U hdet, Matrix.mul_one]
  refine inv_eq_right_inv ?_
  rw [Matrix.mul_add,
    show (ζ • (1 : Matrix ι ι K) - A) * ((ζ - ρ)⁻¹ • P) = P by
      rw [Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, mul_spectralProj_eq hr,
        ← sub_smul, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hζ), one_smul],
    show (ζ • (1 : Matrix ι ι K) - A) * ((1 - P) * U⁻¹) = 1 - P by
      rw [← Matrix.mul_assoc, show (ζ • (1 : Matrix ι ι K) - A) * (1 - P) = U - P by simp [U],
        Matrix.sub_mul, mul_nonsing_inv U hdet, hP_mul_Uinv],
    add_sub_cancel]

end Algebraic

section TopologicalAndComplex

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

private lemma continuous_pencil_proj {𝕜 : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalRing 𝕜] (A P : Matrix ι ι 𝕜) :
    Continuous (fun ζ : 𝕜 ↦ P + (ζ • (1 : Matrix ι ι 𝕜) - A) * (1 - P)) :=
  continuous_const.add
    (((continuous_id.smul continuous_const).sub continuous_const).matrix_mul continuous_const)

private lemma eventually_isUnit_pencil_proj {𝕜 : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalRing 𝕜] [T1Space 𝕜] (A P : Matrix ι ι 𝕜) {ρ : 𝕜}
    (hUρ : IsUnit (P + (ρ • (1 : Matrix ι ι 𝕜) - A) * (1 - P))) :
    ∀ᶠ ζ in 𝓝[≠] ρ, IsUnit (P + (ζ • (1 : Matrix ι ι 𝕜) - A) * (1 - P)) :=
  eventually_nhdsWithin_of_eventually_nhds <|
    ((continuous_pencil_proj A P).matrix_det.continuousAt.eventually_ne
      (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hUρ))).mono fun _ hζ ↦
      (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hζ)

/-- **Punctured simple-pole resolvent limit over any `T1` topological division ring** (covering
both `ℝ` and `ℂ`): `(ζ - ρ) • (scalarResolvent A ζ).submatrix f f` tends to
`(s ⬝ᵥ r)⁻¹ • vecMulVec (r ∘ f) (s ∘ f)` along `𝓝[≠] ρ`. -/
theorem tendsto_sub_smul_submatrix_scalarResolvent_of_simple_eigenspace
    {𝕜 : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalDivisionRing 𝕜] [T1Space 𝕜]
    {A : Matrix ι ι 𝕜} {ρ : 𝕜} {r s : ι → 𝕜} (f : κ → ι)
    (hr : A *ᵥ r = ρ • r) (hs : s ᵥ* A = ρ • s) (hsr : s ⬝ᵥ r ≠ 0)
    (hsimple : ∀ v : ι → 𝕜, A *ᵥ v = ρ • v → ∃ c : 𝕜, v = c • r) :
    Tendsto (fun ζ : 𝕜 ↦ (ζ - ρ) • (scalarResolvent A ζ).submatrix f f) (𝓝[≠] ρ)
      (𝓝 ((s ⬝ᵥ r)⁻¹ • vecMulVec (r ∘ f) (s ∘ f))) := by
  set P : Matrix ι ι 𝕜 := (s ⬝ᵥ r)⁻¹ • vecMulVec r s
  have hUρ := isUnit_spectralProj_add_pencil_mul_compl hs hsr hsimple
  have hev_eq : (fun ζ : 𝕜 ↦ (ζ - ρ) • (scalarResolvent A ζ).submatrix f f) =ᶠ[𝓝[≠] ρ]
      fun ζ : 𝕜 ↦ P.submatrix f f +
        (ζ - ρ) • ((1 - P) * (P + (ζ • (1 : Matrix ι ι 𝕜) - A) * (1 - P))⁻¹).submatrix f f := by
    filter_upwards [eventually_isUnit_pencil_proj A P hUρ, self_mem_nhdsWithin] with ζ hUζ hζ
    have hdecomp := scalarResolvent_eq_add_of_simple_eigenspace hr hs hsr hζ hUζ
    dsimp only at hdecomp; rw [hdecomp]; ext u v
    simp [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, mul_add, ← mul_assoc,
      mul_inv_cancel₀ (sub_ne_zero.mpr hζ), P]
  rw [show (s ⬝ᵥ r)⁻¹ • vecMulVec (r ∘ f) (s ∘ f) = P.submatrix f f by
    ext u v; simp [P, vecMulVec_apply]]
  refine Tendsto.congr' hev_eq.symm ?_
  have hcontU := continuous_pencil_proj A P
  have hcontInv : ContinuousAt (fun ζ : 𝕜 ↦ (P + (ζ • (1 : Matrix ι ι 𝕜) - A) * (1 - P))⁻¹) ρ := by
    rw [show (fun ζ : 𝕜 ↦ (P + (ζ • (1 : Matrix ι ι 𝕜) - A) * (1 - P))⁻¹) =
      fun ζ ↦ ((P + (ζ • 1 - A) * (1 - P)).det)⁻¹ • (P + (ζ • 1 - A) * (1 - P)).adjugate from
      funext fun ζ ↦ by rw [inv_def, Ring.inverse_eq_inv']]
    exact (hcontU.matrix_det.continuousAt.inv₀
      (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hUρ))).smul
      hcontU.matrix_adjugate.continuousAt
  have hlim := (tendsto_const_nhds (x := P.submatrix f f)).add
    ((tendsto_id.sub (tendsto_const_nhds (x := ρ))).smul
      ((((continuous_const (y := 1 - P)).matrix_mul continuous_id).matrix_submatrix f f)
        |>.continuousAt.comp hcontInv).tendsto)
  rw [sub_self, zero_smul, add_zero] at hlim; exact hlim.mono_left nhdsWithin_le_nhds

private lemma analyticAt_entry_inv_pencil_proj (A P : Matrix ι ι ℂ) {ρ : ℂ}
    (hU : IsUnit (P + (ρ • (1 : Matrix ι ι ℂ) - A) * (1 - P))) (i j : ι) :
    AnalyticAt ℂ (fun z : ℂ ↦ (P + (z • (1 : Matrix ι ι ℂ) - A) * (1 - P))⁻¹ i j) ρ := by
  have hEntry (a b : ι) :
      AnalyticAt ℂ (fun z : ℂ ↦ (P + (z • (1 : Matrix ι ι ℂ) - A) * (1 - P)) a b) ρ := by
    simpa [Matrix.add_apply, Matrix.mul_apply] using analyticAt_const.fun_add
      (Finset.analyticAt_fun_sum _ fun k _ ↦ by
        by_cases hak : a = k
        · subst hak; simpa [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply] using
            ((analyticAt_id.fun_sub analyticAt_const).fun_mul analyticAt_const)
        · simpa [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hak] using
            (analyticAt_const (𝕜 := ℂ) (v := (-A a k) * (1 - P) k b)))
  have hDet : AnalyticAt ℂ (fun z : ℂ ↦ (P + (z • (1 : Matrix ι ι ℂ) - A) * (1 - P)).det) ρ := by
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    exact Finset.analyticAt_fun_sum _ fun σ _ ↦
      analyticAt_const.fun_mul (Finset.analyticAt_fun_prod _ fun k _ ↦ hEntry (σ k) k)
  have hAdj : AnalyticAt ℂ
      (fun z : ℂ ↦ (P + (z • (1 : Matrix ι ι ℂ) - A) * (1 - P)).adjugate i j) ρ := by
    simp only [Matrix.adjugate_apply, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    refine Finset.analyticAt_fun_sum _ fun σ _ ↦
      analyticAt_const.fun_mul (Finset.analyticAt_fun_prod _ fun k _ ↦ ?_)
    by_cases hkj : σ k = j <;> simp only [Matrix.updateRow_apply, hkj, ↓reduceIte]
    · exact analyticAt_const
    · exact hEntry (σ k) k
  rw [show (fun z : ℂ ↦ (P + (z • (1 : Matrix ι ι ℂ) - A) * (1 - P))⁻¹ i j) = fun z ↦
    ((P + (z • 1 - A) * (1 - P)).det)⁻¹ * (P + (z • 1 - A) * (1 - P)).adjugate i j from
    funext fun z ↦ by rw [inv_def]; simp [Ring.inverse_eq_inv']]
  exact (hDet.inv (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hU))).fun_mul hAdj

/-- **Complex contour residue of a restricted matrix resolvent at a simple eigenvalue.** Under
`Matrix.Norms.Elementwise`, `TauCeti.Contour.residue` of
`z ↦ (scalarResolvent A z).submatrix f f` at a simple eigenvalue `ρ : ℂ` equals
`(s ⬝ᵥ r)⁻¹ • vecMulVec (r ∘ f) (s ∘ f)`. -/
theorem residue_submatrix_scalarResolvent_of_simple_eigenspace [Fintype κ]
    {A : Matrix ι ι ℂ} {ρ : ℂ} {r s : ι → ℂ} (f : κ → ι)
    (hr : A *ᵥ r = ρ • r) (hs : s ᵥ* A = ρ • s) (hsr : s ⬝ᵥ r ≠ 0)
    (hsimple : ∀ v : ι → ℂ, A *ᵥ v = ρ • v → ∃ c : ℂ, v = c • r) :
    open scoped Matrix.Norms.Elementwise in
    TauCeti.Contour.residue (fun z : ℂ ↦ (scalarResolvent A z).submatrix f f) ρ =
      (s ⬝ᵥ r)⁻¹ • vecMulVec (r ∘ f) (s ∘ f) := by
  open scoped Matrix.Norms.Elementwise in
  set P : Matrix ι ι ℂ := (s ⬝ᵥ r)⁻¹ • vecMulVec r s
  have hUρ := isUnit_spectralProj_add_pencil_mul_compl hs hsr hsimple
  let g : ℂ → Matrix κ κ ℂ := fun z ↦ P.submatrix f f +
    (z - ρ) • ((1 - P) * (P + (z • (1 : Matrix ι ι ℂ) - A) * (1 - P))⁻¹).submatrix f f
  have hg : AnalyticAt ℂ g ρ := AnalyticAt.pi fun u ↦ AnalyticAt.pi fun v ↦ by
    simpa [g, Matrix.add_apply, Matrix.smul_apply, Matrix.submatrix_apply, Matrix.mul_apply] using
      analyticAt_const.fun_add ((analyticAt_id.fun_sub analyticAt_const).fun_mul
        (Finset.analyticAt_fun_sum _ fun k _ ↦
          analyticAt_const.fun_mul (analyticAt_entry_inv_pencil_proj A P hUρ k (f v))))
  have hev : (fun z : ℂ ↦ (scalarResolvent A z).submatrix f f) =ᶠ[𝓝[≠] ρ]
      fun z : ℂ ↦ (z - ρ) ^ (-1 : ℤ) • g z := by
    filter_upwards [eventually_isUnit_pencil_proj A P hUρ, self_mem_nhdsWithin] with z hUz hz
    have hdecomp := scalarResolvent_eq_add_of_simple_eigenspace hr hs hsr hz hUz
    dsimp only at hdecomp; rw [hdecomp]; ext u v
    simp [g, P, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
      mul_add, ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hz)]
  simpa [g, show P.submatrix f f = (s ⬝ᵥ r)⁻¹ • vecMulVec (r ∘ f) (s ∘ f) by
    ext u v; simp [P, vecMulVec_apply]] using
    TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul (n := -1) (by decide) hg hev

end TopologicalAndComplex

/-! ### Perron–Frobenius resolvent residue and latent symmetry centrality invariance -/

section PerronExistence

variable {ι : Type*} [Fintype ι]

/-- An irreducible real matrix on a nonempty index set with strictly positive right eigenvector `r`
for `ρ` admits a strictly positive left eigenvector `s` for `ρ` with `0 < s ⬝ᵥ r`. -/
theorem IsIrreducible.exists_vecMul_eq_smul_of_mulVec_eq_smul [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) {ρ : ℝ} {r : ι → ℝ} (hr : ∀ i, 0 < r i) (hAr : A *ᵥ r = ρ • r) :
    ∃ s : ι → ℝ, (∀ i, 0 < s i) ∧ s ᵥ* A = ρ • s ∧ 0 < s ⬝ᵥ r := by
  obtain ⟨σ, -, s, hs, hAs⟩ := hA.transpose.exists_mulVec_eq_smul
  rw [mulVec_transpose] at hAs
  have hsr : 0 < s ⬝ᵥ r := Finset.sum_pos (fun i _ ↦ mul_pos (hs i) (hr i)) Finset.univ_nonempty
  have hpair := dotProduct_mulVec s A r
  rw [hAs, hAr, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hpair
  exact ⟨s, hs, (mul_right_cancel₀ hsr.ne' hpair.symm) ▸ hAs, hsr⟩

/-- **Existence of right and left Perron eigenvectors** for an irreducible real matrix. -/
theorem IsIrreducible.exists_perron_eigenvectors [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ r s : ι → ℝ,
      (∀ i, 0 < r i) ∧ A *ᵥ r = ρ • r ∧ (∀ i, 0 < s i) ∧ s ᵥ* A = ρ • s ∧ 0 < s ⬝ᵥ r := by
  obtain ⟨ρ, hρ, r, hr, hAr⟩ := hA.exists_mulVec_eq_smul
  obtain ⟨s, hs, hsA, hsr⟩ := IsIrreducible.exists_vecMul_eq_smul_of_mulVec_eq_smul hA hr hAr
  exact ⟨ρ, hρ, r, s, hr, hAr, hs, hsA, hsr⟩

private lemma IsIrreducible.exists_complex_eq_smul_of_mulVec_eq_smul {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) {ρ : ℝ} {r : ι → ℝ} (hr : ∀ i, 0 < r i) (hAr : A *ᵥ r = ρ • r)
    {v : ι → ℂ} (hv : (A.map Complex.ofReal) *ᵥ v = (ρ : ℂ) • v) :
    ∃ c : ℂ, v = c • (Complex.ofReal ∘ r) := by
  obtain ⟨a, ha⟩ := hA.exists_eq_smul_of_mulVec_eq_smul hr hAr
    (show A *ᵥ (fun i ↦ (v i).re) = ρ • (fun i ↦ (v i).re) by
      ext i; simpa [mulVec, dotProduct] using congrArg Complex.re (congr_fun hv i))
  obtain ⟨b, hb⟩ := hA.exists_eq_smul_of_mulVec_eq_smul hr hAr
    (show A *ᵥ (fun i ↦ (v i).im) = ρ • (fun i ↦ (v i).im) by
      ext i; simpa [mulVec, dotProduct] using congrArg Complex.im (congr_fun hv i))
  exact ⟨(a : ℂ) + (b : ℂ) * Complex.I, funext fun i ↦ Complex.ext
    (by simpa [Pi.smul_apply] using congr_fun ha i)
    (by simpa [Pi.smul_apply] using congr_fun hb i)⟩

end PerronExistence

section PerronResidueAndSymmetry

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- **Real punctured limit of the restricted resolvent at the Perron root.** -/
theorem IsIrreducible.tendsto_sub_smul_submatrix_scalarResolvent {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) {ρ : ℝ} {r s : ι → ℝ} (f : κ → ι)
    (hr : ∀ i, 0 < r i) (hAr : A *ᵥ r = ρ • r) (hsA : s ᵥ* A = ρ • s) (hsr : s ⬝ᵥ r ≠ 0) :
    Tendsto (fun ζ : ℝ ↦ (ζ - ρ) • (scalarResolvent A ζ).submatrix f f) (𝓝[≠] ρ)
      (𝓝 ((s ⬝ᵥ r)⁻¹ • vecMulVec (r ∘ f) (s ∘ f))) :=
  tendsto_sub_smul_submatrix_scalarResolvent_of_simple_eigenspace f hAr hsA hsr
    (fun _ hv ↦ hA.exists_eq_smul_of_mulVec_eq_smul hr hAr hv)

/-- **Complex contour residue of the restricted resolvent of an irreducible real matrix at its
Perron root.** -/
theorem IsIrreducible.residue_submatrix_scalarResolvent_ofReal [Fintype κ] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) {ρ : ℝ} {r s : ι → ℝ} (f : κ → ι)
    (hr : ∀ i, 0 < r i) (hAr : A *ᵥ r = ρ • r) (hsA : s ᵥ* A = ρ • s) (hsr : s ⬝ᵥ r ≠ 0) :
    open scoped Matrix.Norms.Elementwise in
    TauCeti.Contour.residue
        (fun z : ℂ ↦ (scalarResolvent (A.map Complex.ofReal) z).submatrix f f) (ρ : ℂ) =
      (((s ⬝ᵥ r)⁻¹ • vecMulVec (r ∘ f) (s ∘ f)).map Complex.ofReal) := by
  open scoped Matrix.Norms.Elementwise in
  have hsrC : (Complex.ofReal ∘ s) ⬝ᵥ (Complex.ofReal ∘ r) = ((s ⬝ᵥ r : ℝ) : ℂ) := by
    simp [dotProduct]
  have hres := residue_submatrix_scalarResolvent_of_simple_eigenspace f
    (show (A.map Complex.ofReal) *ᵥ (Complex.ofReal ∘ r) = (ρ : ℂ) • (Complex.ofReal ∘ r) by
      ext i; simpa [mulVec, dotProduct] using congrArg Complex.ofReal (congr_fun hAr i))
    (show (Complex.ofReal ∘ s) ᵥ* (A.map Complex.ofReal) = (ρ : ℂ) • (Complex.ofReal ∘ s) by
      ext j; simpa [vecMul, dotProduct] using congrArg Complex.ofReal (congr_fun hsA j))
    (hsrC ▸ Complex.ofReal_ne_zero.mpr hsr)
    (fun _ hv ↦ IsIrreducible.exists_complex_eq_smul_of_mulVec_eq_smul hA hr hAr hv)
  rw [hres, hsrC]; ext u v; simp [vecMulVec_apply]

/-- Passing restricted-resolvent commutation to the punctured limit at the Perron root shows `Q`
commutes with the rank-one Perron residue `(s ⬝ᵥ r)⁻¹ • vecMulVec (r ∘ f) (s ∘ f)`. -/
theorem IsIrreducible.comm_vecMulVec_of_comm_submatrix_ratResolvent [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) {ρ : ℝ} {r s : ι → ℝ} (f : κ → ι)
    (hr : ∀ i, 0 < r i) (hAr : A *ᵥ r = ρ • r) (hsA : s ᵥ* A = ρ • s) (hsr : s ⬝ᵥ r ≠ 0)
    {Q : Matrix κ κ ℝ}
    (hcomm : Q.map RatFunc.C * (ratResolvent A).submatrix f f =
      (ratResolvent A).submatrix f f * Q.map RatFunc.C) :
    Q * ((s ⬝ᵥ r)⁻¹ • vecMulVec (r ∘ f) (s ∘ f)) =
      ((s ⬝ᵥ r)⁻¹ • vecMulVec (r ∘ f) (s ∘ f)) * Q := by
  have hlim := IsIrreducible.tendsto_sub_smul_submatrix_scalarResolvent hA f hr hAr hsA hsr
  exact tendsto_nhds_unique
    ((((continuous_const (y := Q)).matrix_mul continuous_id).continuousAt.tendsto.comp hlim).congr
      fun ζ ↦ by
        dsimp only [Function.comp_apply, id_eq]
        rw [Matrix.mul_smul, Matrix.smul_mul,
          comm_submatrix_scalarResolvent_of_comm_ratResolvent hcomm ζ])
    ((continuous_id.matrix_mul (continuous_const (y := Q))).continuousAt.tendsto.comp hlim)

/-- Positive-eigenvalue image preservation for a permutation matrix commuting with the restricted
rational resolvent of an irreducible real matrix. -/
theorem IsIrreducible.exists_pos_smul_permMatrix_mulVec_of_comm_submatrix_ratResolvent
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) {ρ : ℝ} {r : ι → ℝ}
    (f : κ → ι) (hr : ∀ i, 0 < r i) (hAr : A *ᵥ r = ρ • r) (σ : Equiv.Perm κ)
    (hcomm : (σ.permMatrix ℝ).map RatFunc.C * (ratResolvent A).submatrix f f =
      (ratResolvent A).submatrix f f * (σ.permMatrix ℝ).map RatFunc.C) :
    ∃ c : ℝ, 0 < c ∧ σ.permMatrix ℝ *ᵥ (r ∘ f) = c • (r ∘ f) := by
  rcases isEmpty_or_nonempty κ with _ | ⟨⟨u₀⟩⟩
  · exact ⟨1, one_pos, Subsingleton.elim _ _⟩
  have : Nonempty ι := ⟨f u₀⟩
  obtain ⟨s, hs, hsA, hsr⟩ :=
    IsIrreducible.exists_vecMul_eq_smul_of_mulVec_eq_smul hA hr hAr
  have hvec := congrArg (· *ᵥ (r ∘ f)) (show σ.permMatrix ℝ * vecMulVec (r ∘ f) (s ∘ f) =
      vecMulVec (r ∘ f) (s ∘ f) * σ.permMatrix ℝ by
    simpa only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hsr.ne', one_smul]
      using congrArg ((s ⬝ᵥ r) • ·)
        (IsIrreducible.comm_vecMulVec_of_comm_submatrix_ratResolvent hA f hr hAr hsA hsr.ne'
          hcomm))
  simp only [← mulVec_mulVec, vecMulVec_mulVec_eq, mulVec_smul] at hvec
  have hd1 : 0 < (s ∘ f) ⬝ᵥ (r ∘ f) :=
    Finset.sum_pos (fun u _ ↦ mul_pos (hs (f u)) (hr (f u))) ⟨u₀, Finset.mem_univ u₀⟩
  have hd2 : 0 < (s ∘ f) ⬝ᵥ (σ.permMatrix ℝ *ᵥ (r ∘ f)) := by
    rw [Matrix.permMatrix_mulVec]
    exact Finset.sum_pos (fun u _ ↦ mul_pos (hs (f u)) (hr (f (σ u)))) ⟨u₀, Finset.mem_univ u₀⟩
  refine ⟨((s ∘ f) ⬝ᵥ (σ.permMatrix ℝ *ᵥ (r ∘ f))) / ((s ∘ f) ⬝ᵥ (r ∘ f)), div_pos hd2 hd1, ?_⟩
  rw [div_eq_inv_mul, ← smul_smul, ← hvec, smul_smul, inv_mul_cancel₀ hd1.ne', one_smul]

/-- **Perron eigenvector invariance (vector form)**: `σ.permMatrix ℝ *ᵥ (r ∘ f) = r ∘ f`. -/
theorem IsIrreducible.permMatrix_mulVec_comp_eq_of_comm_submatrix_ratResolvent
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) {ρ : ℝ} {r : ι → ℝ}
    (f : κ → ι) (hr : ∀ i, 0 < r i) (hAr : A *ᵥ r = ρ • r) (σ : Equiv.Perm κ)
    (hcomm : (σ.permMatrix ℝ).map RatFunc.C * (ratResolvent A).submatrix f f =
      (ratResolvent A).submatrix f f * (σ.permMatrix ℝ).map RatFunc.C) :
    σ.permMatrix ℝ *ᵥ (r ∘ f) = r ∘ f := by
  rcases isEmpty_or_nonempty κ with _ | ⟨⟨u₀⟩⟩
  · exact Subsingleton.elim _ _
  obtain ⟨c, -, hc⟩ :=
    IsIrreducible.exists_pos_smul_permMatrix_mulVec_of_comm_submatrix_ratResolvent hA f hr hAr
      σ hcomm
  have hsum : ∑ u : κ, r (f (σ u)) = c * ∑ u : κ, r (f u) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by simpa [Matrix.permMatrix_mulVec] using congr_fun hc u
  rw [Equiv.sum_comp σ (fun u ↦ r (f u))] at hsum
  have hpos : 0 < ∑ u : κ, r (f u) := Finset.sum_pos (fun u _ ↦ hr (f u)) ⟨u₀, Finset.mem_univ u₀⟩
  rw [hc, mul_right_cancel₀ hpos.ne' (by linarith : c * ∑ u, r (f u) = 1 * ∑ u, r (f u)), one_smul]

/-- **Perron eigenvector centrality invariance under latent restricted-resolvent symmetries**:
if `σ.permMatrix ℝ` commutes with `(ratResolvent A).submatrix f f` for an irreducible real matrix
`A` with strictly positive Perron eigenvector `r`, then `r (f (σ u)) = r (f u)` for all `u : κ`. -/
theorem IsIrreducible.perron_eigenvector_invariant_of_comm_submatrix_ratResolvent
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) {ρ : ℝ} {r : ι → ℝ}
    (f : κ → ι) (hr : ∀ i, 0 < r i) (hAr : A *ᵥ r = ρ • r) (σ : Equiv.Perm κ)
    (hcomm : (σ.permMatrix ℝ).map RatFunc.C * (ratResolvent A).submatrix f f =
      (ratResolvent A).submatrix f f * (σ.permMatrix ℝ).map RatFunc.C) (u : κ) :
    r (f (σ u)) = r (f u) := by
  simpa [Matrix.permMatrix_mulVec] using
    congr_fun
      (IsIrreducible.permMatrix_mulVec_comp_eq_of_comm_submatrix_ratResolvent hA f hr hAr σ hcomm) u

/-- **Perron eigenvector centrality invariance under power-submatrix permutation symmetries**. -/
theorem IsIrreducible.perron_eigenvector_invariant_of_comm_submatrix_pow
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) {ρ : ℝ} {r : ι → ℝ}
    (f : κ → ι) (hr : ∀ i, 0 < r i) (hAr : A *ᵥ r = ρ • r) (σ : Equiv.Perm κ)
    (hcomm : ∀ n : ℕ, σ.permMatrix ℝ * (A ^ n).submatrix f f =
      (A ^ n).submatrix f f * σ.permMatrix ℝ) (u : κ) :
    r (f (σ u)) = r (f u) :=
  IsIrreducible.perron_eigenvector_invariant_of_comm_submatrix_ratResolvent hA f hr hAr σ
    ((permMatrix_mul_submatrix_ratResolvent_comm_iff A f σ).mpr hcomm) u

/-- **Left Perron eigenvector invariance (covector form)**: `(s ∘ f) ᵥ* σ.permMatrix ℝ = s ∘ f`. -/
theorem IsIrreducible.vecMul_permMatrix_comp_eq_of_comm_submatrix_ratResolvent
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) {ρ : ℝ} {s : ι → ℝ}
    (f : κ → ι) (hs : ∀ i, 0 < s i) (hsA : s ᵥ* A = ρ • s) (σ : Equiv.Perm κ)
    (hcomm : (σ.permMatrix ℝ).map RatFunc.C * (ratResolvent A).submatrix f f =
      (ratResolvent A).submatrix f f * (σ.permMatrix ℝ).map RatFunc.C) :
    (s ∘ f) ᵥ* σ.permMatrix ℝ = s ∘ f := by
  have hcommT : (σ⁻¹.permMatrix ℝ).map RatFunc.C * (ratResolvent (Aᵀ)).submatrix f f =
      (ratResolvent (Aᵀ)).submatrix f f * (σ⁻¹.permMatrix ℝ).map RatFunc.C := by
    simpa only [transpose_mul, transpose_submatrix, ratResolvent_transpose, ← transpose_map,
      transpose_permMatrix] using (congrArg Matrix.transpose hcomm).symm
  rw [← mulVec_transpose, transpose_permMatrix]
  exact IsIrreducible.permMatrix_mulVec_comp_eq_of_comm_submatrix_ratResolvent hA.transpose f hs
    (by rwa [mulVec_transpose]) σ⁻¹ hcommT

/-- **Left Perron eigenvector centrality invariance under latent restricted-resolvent symmetries**:
if `σ.permMatrix ℝ` commutes with `(ratResolvent A).submatrix f f` for an irreducible real matrix
`A` with strictly positive left Perron eigenvector `s`, then `s (f (σ u)) = s (f u)` for all
`u : κ`. -/
theorem IsIrreducible.left_perron_eigenvector_invariant_of_comm_submatrix_ratResolvent
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) {ρ : ℝ} {s : ι → ℝ}
    (f : κ → ι) (hs : ∀ i, 0 < s i) (hsA : s ᵥ* A = ρ • s) (σ : Equiv.Perm κ)
    (hcomm : (σ.permMatrix ℝ).map RatFunc.C * (ratResolvent A).submatrix f f =
      (ratResolvent A).submatrix f f * (σ.permMatrix ℝ).map RatFunc.C) (u : κ) :
    s (f (σ u)) = s (f u) := by
  simpa [Matrix.vecMul_permMatrix] using
    (congr_fun
      (IsIrreducible.vecMul_permMatrix_comp_eq_of_comm_submatrix_ratResolvent hA f hs hsA σ hcomm)
      (σ u)).symm

end PerronResidueAndSymmetry

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma pow_submatrix_equiv_eq_self {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {A : Matrix ι ι R} {e : Equiv.Perm ι} (hA : A.submatrix e e = A) (n : ℕ) :
    (A ^ n).submatrix e e = A ^ n := by
  induction n with
  | zero => ext i j; by_cases hij : i = j <;> simp [hij, e.injective.eq_iff]
  | succ k ih =>
    ext i j; simp only [pow_succ, submatrix_apply, Matrix.mul_apply]
    rw [(Equiv.sum_comp e fun l ↦ (A ^ k) (e i) l * A l (e j)).symm]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [show (A ^ k) (e i) (e l) = (A ^ k) i l from congr_fun (congr_fun ih i) l,
        show A (e l) (e j) = A l j from congr_fun (congr_fun hA l) j]

private def fin3WitnessMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
    then 1 else 0

private lemma fin3WitnessMatrix_props :
    fin3WitnessMatrix.IsIrreducible ∧ fin3WitnessMatrix.IsSymm ∧
      (∀ i, 0 < (![1, 2, 1] : Fin 3 → ℝ) i) ∧
      fin3WitnessMatrix *ᵥ ![1, 2, 1] = (2 : ℝ) • ![1, 2, 1] :=
  ⟨(isIrreducible_iff_exists_pow_pos fun i j ↦ by
      fin_cases i <;> fin_cases j <;> norm_num [fin3WitnessMatrix]).mpr fun i j ↦ ⟨2, by decide, by
      rw [sq, Matrix.mul_apply]
      fin_cases i <;> fin_cases j <;> norm_num [fin3WitnessMatrix, Fin.sum_univ_three]⟩,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [fin3WitnessMatrix],
    fun i ↦ by fin_cases i <;> norm_num,
    by ext i; fin_cases i <;> norm_num [fin3WitnessMatrix, mulVec, dotProduct, Fin.sum_univ_three]⟩

/-- Concrete `Fin 3` irreducible witness verifying `ratResolvent` commutation on `{0, 2}`,
complex contour residue `(1/6) • vecMulVec ![1, 1] ![1, 1]` at the Perron root `ρ = 2`, and Perron
centrality invariance `r 2 = r 0`. -/
private theorem exists_isIrreducible_perron_residue_fin3_witness :
    open scoped Matrix.Norms.Elementwise in
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (r : Fin 3 → ℝ),
      A.IsIrreducible ∧ A.IsSymm ∧ (∀ i, 0 < r i) ∧ A *ᵥ r = (2 : ℝ) • r ∧
      ((Equiv.swap (0 : Fin 2) 1).permMatrix ℝ).map RatFunc.C *
          (ratResolvent A).submatrix ![0, 2] ![0, 2] =
        (ratResolvent A).submatrix ![0, 2] ![0, 2] *
          ((Equiv.swap (0 : Fin 2) 1).permMatrix ℝ).map RatFunc.C ∧
      TauCeti.Contour.residue
          (fun z : ℂ ↦ (scalarResolvent (A.map Complex.ofReal) z).submatrix ![0, 2] ![0, 2])
          (2 : ℂ) =
        (((6 : ℝ)⁻¹ • vecMulVec (![1, 1] : Fin 2 → ℝ) ![1, 1]).map Complex.ofReal) ∧
      r 2 = r 0 := by
  open scoped Matrix.Norms.Elementwise in
  obtain ⟨hirr, hsymm, hr, hAr⟩ := fin3WitnessMatrix_props
  let r : Fin 3 → ℝ := ![1, 2, 1]
  have hrr : r ⬝ᵥ r = 6 := by norm_num [r, dotProduct, Fin.sum_univ_three]
  have htau : fin3WitnessMatrix.submatrix (Equiv.swap (0 : Fin 3) 2) (Equiv.swap (0 : Fin 3) 2) =
      fin3WitnessMatrix := by
    have h1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
    ext i j; fin_cases i <;> fin_cases j <;> simp [fin3WitnessMatrix, h1]
  have hcomm :=
    (IsSymm.swap_permMatrix_comm_submatrix_ratResolvent_iff_pow_diag_eq hsymm 0 2).mpr
      fun n ↦ by simpa using (congr_fun (congr_fun (pow_submatrix_equiv_eq_self htau n) 0) 0).symm
  have hres := IsIrreducible.residue_submatrix_scalarResolvent_ofReal hirr ![0, 2] hr hAr
    (by rw [← mulVec_transpose, hsymm.eq, hAr]) (by rw [hrr]; norm_num)
  rw [hrr, show r ∘ ![0, 2] = ![1, 1] by ext i; fin_cases i <;> rfl] at hres
  have hinv := IsIrreducible.perron_eigenvector_invariant_of_comm_submatrix_ratResolvent hirr
    ![0, 2] hr hAr (Equiv.swap 0 1) hcomm 0
  rw [Equiv.swap_apply_left] at hinv
  exact ⟨fin3WitnessMatrix, r, hirr, hsymm, hr, hAr, hcomm, hres, hinv⟩

/-- Negative witness on the same irreducible `Fin 3` matrix: the swap matrix does not commute with
the restricted rational resolvent on `{0, 1}`, because `r 0 = 1 ≠ 2 = r 1`. -/
private theorem exists_isIrreducible_noncommuting_fin3_witness :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A.IsIrreducible ∧
      ((Equiv.swap (0 : Fin 2) 1).permMatrix ℝ).map RatFunc.C *
          (ratResolvent A).submatrix ![0, 1] ![0, 1] ≠
        (ratResolvent A).submatrix ![0, 1] ![0, 1] *
          ((Equiv.swap (0 : Fin 2) 1).permMatrix ℝ).map RatFunc.C := by
  obtain ⟨hirr, -, hr, hAr⟩ := fin3WitnessMatrix_props
  refine ⟨fin3WitnessMatrix, hirr, fun hcomm ↦ ?_⟩
  have hinv := IsIrreducible.perron_eigenvector_invariant_of_comm_submatrix_ratResolvent hirr
    ![0, 1] hr hAr (Equiv.swap 0 1) hcomm 0
  norm_num at hinv

end Witnesses

end PaperLib.Matrix
