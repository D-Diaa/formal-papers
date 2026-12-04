module

public import PaperLib.Algebra.Polynomial.ConjugateReciprocal
public import PaperLib.GroupTheory.SingerCycle.UnitaryHermitian
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Isometry
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

/-!
# Characteristic Polynomials of Matrix and Linear Form Isometries

This module proves that the characteristic polynomial of every invertible matrix inverse equals
the monic normalized reversal of the original characteristic polynomial, and deduces that every
matrix or linear isometry of a left-separating bilinear, quadratic (in all characteristics,
including characteristic `2`), Hermitian, or general involutive `σ`-sesquilinear form over a field
has `σ`-conjugate-reciprocal characteristic polynomial. It also provides sharpness and
non-vacuity witnesses in characteristic `0` and characteristic `2`.

## Main declarations

* `Matrix.charpoly_inv_eq_monicRev`,
  `Matrix.isSigmaConjReciprocal_charpoly_of_map_transpose_conj`,
  `Matrix.isSigmaConjReciprocal_charpoly_of_transpose_conj_map`,
  `Matrix.isSigmaConjReciprocal_charpoly_of_transpose_conj`: characteristic polynomial inversion
  and conjugate-reciprocity for matrix isometries.
* `LinearMap.isSigmaConjReciprocal_charpoly_of_sesquilinear`,
  `LinearMap.isSigmaConjReciprocal_charpoly_of_sesquilinear_equiv`: conjugate-reciprocity for
  endomorphisms and linear equivalences preserving a left-separating `σ`-sesquilinear form.
* `LinearMap.BilinForm.isSigmaConjReciprocal_charpoly_of_isIsometry`,
  `LinearMap.BilinForm.isSigmaConjReciprocal_charpoly_of_mem_isometryGroup`,
  `LinearMap.BilinForm.isSigmaConjReciprocal_charpoly_of_nondegenerate`: conjugate-reciprocity
  for isometries of left-separating and nondegenerate bilinear forms.
* `QuadraticMap.isSigmaConjReciprocal_charpoly_of_mem_orthogonalGroup`,
  `QuadraticMap.isSigmaConjReciprocal_charpoly_of_nondegenerate_polar`: conjugate-reciprocity
  for orthogonal automorphisms of quadratic forms with left-separating or nondegenerate polar
  bilinear form (valid in all characteristics, including characteristic `2`).
* `SingerCycle.isSigmaConjReciprocal_charpoly_of_hermitianUnitary`: conjugate-reciprocity for
  elements of `SingerCycle.hermitianUnitarySubgroup`.
* `Polynomial.not_isSigmaConjReciprocal_charpoly_two_smul_rat`,
  `Polynomial.charpoly_swap_hyperbolic_zmod2`: sharpness and characteristic-`2` non-vacuity
  witnesses.
-/

public section

/-! ### 1. Characteristic Polynomials of Matrix Isometries -/

namespace Matrix

open Polynomial
open scoped Matrix

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- Over a field `K`, the characteristic polynomial of the inverse of an invertible matrix `A`
equals `A.charpoly.monicRev`. -/
theorem charpoly_inv_eq_monicRev (A : Matrix n n K) (hA : IsUnit A) :
    A⁻¹.charpoly = A.charpoly.monicRev := by
  have hc0 : A.charpoly.coeff 0 = (-1) ^ Fintype.card n * A.det := by
    have h := congrArg ((-1 : K) ^ Fintype.card n * ·) (det_eq_sign_charpoly_coeff A)
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at h
    exact h.symm
  have hsign : ((-1 : K) ^ Fintype.card n)⁻¹ = (-1 : K) ^ Fintype.card n := by
    rw [← inv_pow, inv_neg, inv_one]
  rw [charpoly_inv A hA, Ring.inverse_eq_inv, ← reverse_charpoly A,
    monicRev_apply, hc0, mul_inv, hsign, C_mul, map_pow, map_neg, map_one]

/-- If a matrix `A : Matrix n n K` satisfies `(A.map σ)ᵀ * J * A = J` for an invertible matrix
`J` and an involutive field endomorphism `σ : K →+* K`, then `A.charpoly` is
`σ`-conjugate-reciprocal. -/
theorem isSigmaConjReciprocal_charpoly_of_map_transpose_conj
    {σ : K →+* K} (hσ : Function.Involutive σ) {A J : Matrix n n K} (hJ : IsUnit J)
    (hA : (A.map σ)ᵀ * J * A = J) : A.charpoly.IsSigmaConjReciprocal σ := by
  have hJdet : IsUnit J.det := (isUnit_iff_isUnit_det J).mp hJ
  have hdet_eq : σ A.det * J.det * A.det = J.det := by
    have hd := congrArg det hA
    rwa [det_mul, det_mul, det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hd
  have hdet_mul : σ A.det * A.det = 1 := by
    have hmul : (σ A.det * A.det) * J.det = 1 * J.det := by linear_combination hdet_eq
    exact hJdet.mul_left_injective hmul
  have hAdet_ne : A.det ≠ 0 := right_ne_zero_of_mul_eq_one hdet_mul
  have hA_unit : IsUnit A :=
    (isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hAdet_ne)
  have hconj : J⁻¹ * (A.map σ)ᵀ * J = A⁻¹ := by
    have h1 : (J⁻¹ * (A.map σ)ᵀ * J) * A = 1 := by
      calc (J⁻¹ * (A.map σ)ᵀ * J) * A
          = J⁻¹ * ((A.map σ)ᵀ * J * A) := by simp only [Matrix.mul_assoc]
        _ = J⁻¹ * J := by rw [hA]
        _ = 1 := nonsing_inv_mul J hJdet
    calc J⁻¹ * (A.map σ)ᵀ * J
        = (J⁻¹ * (A.map σ)ᵀ * J) * (A * A⁻¹) := by
          rw [mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hAdet_ne), Matrix.mul_one]
      _ = ((J⁻¹ * (A.map σ)ᵀ * J) * A) * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ := by rw [h1, Matrix.one_mul]
  have hmap_rev : A.charpoly.map σ = A.charpoly.monicRev := by
    have hcp := congrArg charpoly hconj
    rw [charpoly_inv_eq_monicRev A hA_unit] at hcp
    calc A.charpoly.map σ
        = (A.map σ).charpoly := (charpoly_map A σ).symm
      _ = (A.map σ)ᵀ.charpoly := (charpoly_transpose _).symm
      _ = (J⁻¹ * (A.map σ)ᵀ * J).charpoly := by
          let U := nonsingInvUnit J hJdet
          have hU : U.val = J := rfl
          rw [← hU]
          exact (charpoly_units_conj' U _).symm
      _ = A.charpoly.monicRev := hcp
  have hc0 : A.charpoly.coeff 0 ≠ 0 := by
    have hd := det_eq_sign_charpoly_coeff A
    intro h0
    rw [h0, mul_zero] at hd
    exact hAdet_ne hd
  have hσ_comp : σ.comp σ = RingHom.id K := RingHom.ext hσ
  have hrec : A.charpoly.sigmaMonicRev σ = A.charpoly := by
    rw [sigmaMonicRev_apply, ← hmap_rev, Polynomial.map_map, hσ_comp, Polynomial.map_id]
  exact isSigmaConjReciprocal_iff.mpr ⟨charpoly_monic A, hc0, hrec⟩

/-- If a matrix `A : Matrix n n K` satisfies `Aᵀ * J * A.map σ = J` for an invertible matrix
`J` and an involutive field endomorphism `σ : K →+* K`, then `A.charpoly` is
`σ`-conjugate-reciprocal. -/
theorem isSigmaConjReciprocal_charpoly_of_transpose_conj_map
    {σ : K →+* K} (hσ : Function.Involutive σ) {A J : Matrix n n K} (hJ : IsUnit J)
    (hA : Aᵀ * J * A.map σ = J) : A.charpoly.IsSigmaConjReciprocal σ := by
  have hJσ : IsUnit (J.map σ) := by
    have hdet : J.det ≠ 0 := ((isUnit_iff_isUnit_det J).mp hJ).ne_zero
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det]
    exact (_root_.map_ne_zero σ).mpr hdet
  have hAσ : (A.map σ)ᵀ * (J.map σ) * A = J.map σ := by
    have hm := congrArg (Matrix.map · σ) hA
    have hAA : (A.map σ).map σ = A := by
      ext i j
      exact hσ (A i j)
    rwa [Matrix.map_mul, Matrix.map_mul, transpose_map, hAA] at hm
  exact isSigmaConjReciprocal_charpoly_of_map_transpose_conj hσ hJσ hAσ

/-- If a matrix `A : Matrix n n K` satisfies `Aᵀ * J * A = J` for an invertible matrix `J`, then
`A.charpoly` is `(RingHom.id K)`-conjugate-reciprocal. -/
theorem isSigmaConjReciprocal_charpoly_of_transpose_conj
    {A J : Matrix n n K} (hJ : IsUnit J) (hA : Aᵀ * J * A = J) :
    A.charpoly.IsSigmaConjReciprocal (RingHom.id K) :=
  isSigmaConjReciprocal_charpoly_of_map_transpose_conj (fun _ ↦ rfl) hJ (by simpa using hA)

end Matrix

/-! ### 2. Characteristic Polynomials of Linear, Bilinear, Quadratic, and Hermitian Isometries -/

namespace LinearMap

open Polynomial
open scoped Matrix

/-- Any endomorphism `f : V →ₗ[E] V` of a finite-dimensional space preserving a left-separating
`σ`-sesquilinear form `Φ : V →ₗ[E] V →ₛₗ[σ] E` (with `σ` involutive) has
`σ`-conjugate-reciprocal characteristic polynomial. -/
theorem isSigmaConjReciprocal_charpoly_of_sesquilinear {E V : Type*} [Field E] [AddCommGroup V]
    [Module E V] [FiniteDimensional E V] {σ : E →+* E} (hσ : Function.Involutive σ)
    {Φ : V →ₗ[E] V →ₛₗ[σ] E} (hΦ : Φ.SeparatingLeft) {f : V →ₗ[E] V}
    (hf : ∀ u v, Φ (f u) (f v) = Φ u v) :
    f.charpoly.IsSigmaConjReciprocal σ := by
  let b := Module.finBasis E V
  let A := LinearMap.toMatrix b b f
  let J := LinearMap.toMatrix₂ b b Φ
  have hJ : IsUnit J := by
    have hinj : Function.Injective (Matrix.toLin' Jᵀ) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      rw [mem_ker, Matrix.toLin'_apply] at hv
      have hzero : ∀ y : V, Φ (∑ i, v i • b i) y = 0 := fun y ↦ by
        rw [← b.sum_repr y, map_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [LinearMap.map_smulₛₗ, map_sum]
        simp_rw [LinearMap.map_smul]
        rw [LinearMap.sum_apply]
        have hvj := congrFun hv j
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hvj
        have hsum : (∑ i, (v i • Φ (b i)) (b j)) = 0 := by
          simpa [J, LinearMap.toMatrix₂_apply, smul_eq_mul, mul_comm] using hvj
        rw [hsum, smul_zero]
      have hx0 : ∑ i, v i • b i = 0 := hΦ _ hzero
      ext i
      exact linearIndependent_iff'.mp b.linearIndependent Finset.univ v hx0 i (Finset.mem_univ i)
    have hbij : Function.Bijective (Matrix.toLin' Jᵀ) :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    have hunit_lin : IsUnit (Matrix.toLin' Jᵀ) := (Module.End.isUnit_iff _).mpr hbij
    have hunit_Jt : IsUnit Jᵀ := by
      have heq : Jᵀ = LinearMap.toMatrix' (Matrix.toLin' Jᵀ) :=
        (LinearMap.toMatrix'_toLin' _).symm
      rw [heq]
      exact hunit_lin.map (LinearMap.toMatrixAlgEquiv' (n := Fin (Module.finrank E V))
        (R := E)).toRingHom
    rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det Jᵀ).mp hunit_Jt
  have hAJ : Aᵀ * J * A.map σ = J := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, J,
      LinearMap.toMatrix₂_apply]
    have hbij := hf (b i) (b j)
    rw [← b.sum_repr (f (b i)), ← b.sum_repr (f (b j))] at hbij
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      LinearMap.map_smulₛₗ, smul_eq_mul] at hbij
    have hrep (k l : Fin (Module.finrank E V)) :
        b.repr (f (b l)) k = A k l :=
      (LinearMap.toMatrix_apply b b f k l).symm
    simp_rw [hrep] at hbij
    exact (Finset.sum_congr rfl fun l _ ↦
      mul_comm (∑ k, A k i * Φ (b k) (b l)) (σ (A l j))).trans hbij
  rw [← LinearMap.charpoly_toMatrix f b]
  exact Matrix.isSigmaConjReciprocal_charpoly_of_transpose_conj_map hσ hJ hAJ

/-- Any linear equivalence `g : V ≃ₗ[E] V` of a finite-dimensional space preserving a
left-separating `σ`-sesquilinear form `Φ` (with `σ` involutive) has `σ`-conjugate-reciprocal
characteristic polynomial. -/
theorem isSigmaConjReciprocal_charpoly_of_sesquilinear_equiv {E V : Type*} [Field E]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] {σ : E →+* E}
    (hσ : Function.Involutive σ) {Φ : V →ₗ[E] V →ₛₗ[σ] E} (hΦ : Φ.SeparatingLeft)
    {g : V ≃ₗ[E] V} (hg : ∀ u v, Φ (g u) (g v) = Φ u v) :
    g.toLinearMap.charpoly.IsSigmaConjReciprocal σ :=
  isSigmaConjReciprocal_charpoly_of_sesquilinear hσ hΦ (f := g.toLinearMap) hg

end LinearMap

namespace LinearMap.BilinForm

open Polynomial
open LinearMap (BilinForm)

/-- Every isometry `f : V →ₗ[K] V` of a left-separating bilinear form `B` on a
finite-dimensional vector space has `(RingHom.id K)`-conjugate-reciprocal characteristic
polynomial. -/
theorem isSigmaConjReciprocal_charpoly_of_isIsometry {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {B : BilinForm K V} (hB : B.SeparatingLeft)
    {f : V →ₗ[K] V} (hf : TauCeti.BilinForm.IsIsometry B f) :
    f.charpoly.IsSigmaConjReciprocal (RingHom.id K) :=
  LinearMap.isSigmaConjReciprocal_charpoly_of_sesquilinear (fun _ ↦ rfl) hB hf.apply

/-- Every element `g : B.isometryGroup` for a left-separating bilinear form `B` on a
finite-dimensional vector space has `(RingHom.id K)`-conjugate-reciprocal characteristic
polynomial. -/
theorem isSigmaConjReciprocal_charpoly_of_mem_isometryGroup {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {B : BilinForm K V}
    (hB : B.SeparatingLeft) (g : B.isometryGroup) :
    (g : V ≃ₗ[K] V).toLinearMap.charpoly.IsSigmaConjReciprocal (RingHom.id K) :=
  isSigmaConjReciprocal_charpoly_of_isIsometry hB (mem_isometryGroup.mp g.2)

/-- Every element `g : B.isometryGroup` for a nondegenerate bilinear form `B` on a
finite-dimensional vector space has `(RingHom.id K)`-conjugate-reciprocal characteristic
polynomial. -/
theorem isSigmaConjReciprocal_charpoly_of_nondegenerate {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {B : BilinForm K V} (hB : B.Nondegenerate)
    (g : B.isometryGroup) :
    (g : V ≃ₗ[K] V).toLinearMap.charpoly.IsSigmaConjReciprocal (RingHom.id K) :=
  isSigmaConjReciprocal_charpoly_of_mem_isometryGroup hB.1 g

end LinearMap.BilinForm

namespace QuadraticMap

open Polynomial

/-- Over any field `K` (including characteristic `2`), every orthogonal automorphism
`g ∈ TauCeti.QuadraticMap.orthogonalGroup Q` of a quadratic form whose polar bilinear form is
left-separating on a finite-dimensional space has `(RingHom.id K)`-conjugate-reciprocal
characteristic polynomial. -/
theorem isSigmaConjReciprocal_charpoly_of_mem_orthogonalGroup {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.SeparatingLeft) (g : TauCeti.QuadraticMap.orthogonalGroup Q) :
    (g : V ≃ₗ[K] V).toLinearMap.charpoly.IsSigmaConjReciprocal (RingHom.id K) :=
  LinearMap.BilinForm.isSigmaConjReciprocal_charpoly_of_isIsometry hQ
    (TauCeti.BilinForm.isIsometry_iff.mpr fun x y ↦
      TauCeti.QuadraticMap.polar_apply_of_mem_orthogonalGroup g.2 x y)

/-- Over any field `K` (including characteristic `2`), every orthogonal automorphism
`g ∈ TauCeti.QuadraticMap.orthogonalGroup Q` of a quadratic form with nondegenerate polar
bilinear form on a finite-dimensional space has `(RingHom.id K)`-conjugate-reciprocal
characteristic polynomial. -/
theorem isSigmaConjReciprocal_charpoly_of_nondegenerate_polar {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) (g : TauCeti.QuadraticMap.orthogonalGroup Q) :
    (g : V ≃ₗ[K] V).toLinearMap.charpoly.IsSigmaConjReciprocal (RingHom.id K) :=
  isSigmaConjReciprocal_charpoly_of_mem_orthogonalGroup hQ.1 g

end QuadraticMap

namespace SingerCycle

open Polynomial

/-- Every element `g : hermitianUnitarySubgroup Φ` preserving a left-separating sesquilinear form
`Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E` on a finite-dimensional space over a `StarRing` field `E`
has `(starRingEnd E)`-conjugate-reciprocal characteristic polynomial. -/
theorem isSigmaConjReciprocal_charpoly_of_hermitianUnitary {E V : Type*} [Field E] [StarRing E]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E}
    (hΦ : Φ.SeparatingLeft) (g : hermitianUnitarySubgroup Φ) :
    (g : V ≃ₗ[E] V).toLinearMap.charpoly.IsSigmaConjReciprocal (starRingEnd E) :=
  LinearMap.isSigmaConjReciprocal_charpoly_of_sesquilinear_equiv star_involutive hΦ
    (mem_hermitianUnitarySubgroup_iff.mp g.2)

end SingerCycle

/-! ### 3. Sharpness and Non-Vacuity Witnesses -/

namespace Polynomial

section Witnesses

/-- Non-tautology witness over `ℚ`: `2 • LinearMap.id` preserves the degenerate zero bilinear form
on `ℚ`, and its characteristic polynomial `X - C 2` is not conjugate-reciprocal, showing
left-separation is essential. -/
theorem not_isSigmaConjReciprocal_charpoly_two_smul_rat :
    ¬ ((2 : ℚ) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ)).charpoly.IsSigmaConjReciprocal (RingHom.id ℚ) := by
  have hcp : ((2 : ℚ) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ)).charpoly = X - C (2 : ℚ) := by
    let b := Module.Basis.singleton Unit ℚ
    have hm : LinearMap.toMatrix b b ((2 : ℚ) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) =
        Matrix.diagonal (fun _ : Unit ↦ (2 : ℚ)) := by
      ext i j
      simp [LinearMap.toMatrix_apply, b]
    rw [← LinearMap.charpoly_toMatrix _ b, hm, Matrix.charpoly_diagonal]
    simp
  rw [hcp]
  intro h
  have hmul := h.coeff_zero_mul_sigma
  simp only [RingHom.id_apply, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub] at hmul
  norm_num at hmul

/-- Non-vacuity witness in characteristic `2`: on `Fin 2 → ZMod 2` equipped with the hyperbolic
quadratic form `Q x = x 0 * x 1`, `Q.polarBilin` is nondegenerate, and the coordinate swap lies in
`TauCeti.QuadraticMap.orthogonalGroup Q` with `(RingHom.id (ZMod 2))`-conjugate-reciprocal
characteristic polynomial. -/
theorem charpoly_swap_hyperbolic_zmod2 :
    let Q : QuadraticForm (ZMod 2) (Fin 2 → ZMod 2) :=
      QuadraticMap.linMulLin (LinearMap.proj 0) (LinearMap.proj 1)
    ∃ g : TauCeti.QuadraticMap.orthogonalGroup Q,
      Q.polarBilin.Nondegenerate ∧
      ((g : (Fin 2 → ZMod 2) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2)).toLinearMap.charpoly
        ).IsSigmaConjReciprocal (RingHom.id (ZMod 2)) := by
  dsimp only
  let Q : QuadraticForm (ZMod 2) (Fin 2 → ZMod 2) :=
    QuadraticMap.linMulLin (LinearMap.proj 0) (LinearMap.proj 1)
  have hQ_apply (x : Fin 2 → ZMod 2) : Q x = x 0 * x 1 := rfl
  have hpol_apply (x y : Fin 2 → ZMod 2) :
      Q.polarBilin x y = x 0 * y 1 + x 1 * y 0 := by
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, hQ_apply, Pi.add_apply]
    ring
  have hND : Q.polarBilin.Nondegenerate := by
    rw [LinearMap.nondegenerate_iff_det_ne_zero (Pi.basisFun (ZMod 2) (Fin 2))]
    have hm :
        LinearMap.toMatrix₂ (Pi.basisFun (ZMod 2) (Fin 2)) (Pi.basisFun (ZMod 2) (Fin 2))
          Q.polarBilin =
        Matrix.of (fun i j : Fin 2 ↦ if i = j then (0 : ZMod 2) else 1) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [LinearMap.toMatrix₂_apply, Pi.basisFun_apply, hpol_apply]
    rw [hm, Matrix.det_fin_two]
    decide
  let swap : (Fin 2 → ZMod 2) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Equiv.swap (0 : Fin 2) 1)
  have hg : swap ∈ TauCeti.QuadraticMap.orthogonalGroup Q := by
    rw [TauCeti.QuadraticMap.mem_orthogonalGroup_iff]
    intro x
    simp only [swap, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, hQ_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right, mul_comm]
  exact ⟨⟨swap, hg⟩, hND,
    QuadraticMap.isSigmaConjReciprocal_charpoly_of_nondegenerate_polar hND ⟨swap, hg⟩⟩

end Witnesses

end Polynomial
