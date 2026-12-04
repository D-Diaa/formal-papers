module

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import TauCeti.Algebra.Lie.Sl2.Basic

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Adjoint Representation of $\mathrm{SL}_2(R)$

This module develops the explicit Chevalley-basis realization of the $3$-dimensional adjoint
representation of $\mathrm{SL}_2(R)$ on $\mathfrak{sl}_2(R)$:

1. **Chevalley parameterization and `TauCeti.slFinTwoEquivFun` bridge**: the Chevalley coordinate
   map `sl2OfVec` and the linear equivalence
   `sl2LieEquiv : (Fin 3 → R) ≃ₗ[R] LieAlgebra.SpecialLinear.sl (Fin 2) R`, bridged directly
   to `TauCeti.slFinTwoEquivFun R` via coordinate permutation.
2. **Adjoint representation $\mathrm{SL}_2(R) \to^* \mathrm{SL}_3(R)$**: `adjointSL2`,
   `adjointSL2Hom`, intertwining of matrix conjugation on $\mathfrak{sl}_2(R)$ with
   $\mathrm{Ad}(V)$, the characteristic polynomial factorization
   $\det(I_3 - X\,\mathrm{Ad}(V)) = (1 - X)(1 - ((\mathrm{tr}\,V)^2 - 2)X + X^2)$ over any
   commutative ring, and the Chebyshev determinant formula
   $\det \bigl(\sum_{i=0}^l \mathrm{Ad}(V)^i\bigr) = (l + 1) S_l(\mathrm{tr}\,V)^2$ over any
   algebraically closed field $F$.

## Main declarations

* `LieAlgebra.SpecialLinear.sl2OfVec`, `LieAlgebra.SpecialLinear.sl2LieEquiv`,
  `LieAlgebra.SpecialLinear.sl2LieEquiv_eq_slFinTwoEquivFun_symm`: Chevalley-basis
  parameterization of $\mathfrak{sl}_2(R)$ and bridge to `TauCeti.slFinTwoEquivFun`.
* `LieAlgebra.SpecialLinear.adjointSL2`, `LieAlgebra.SpecialLinear.adjointSL2Hom`: the
  $3 \times 3$ adjoint representation $\mathrm{SL}_2(R) \to^* \mathrm{SL}_3(R)$.
* `LieAlgebra.SpecialLinear.adjointSL2_conj_sl2`, `LieAlgebra.SpecialLinear.adjointSL2_conj_sl`:
  intertwining of matrix conjugation on $\mathfrak{sl}_2(R)$ with $\mathrm{Ad}(V)$.
* `LieAlgebra.SpecialLinear.det_one_sub_C_smul_adjointSL2`: characteristic polynomial
  factorization of $\mathrm{Ad}(V)$ over any commutative ring.
* `LieAlgebra.SpecialLinear.det_geomSum_adjointSL2`: determinant of
  $\sum_{i=0}^l \mathrm{Ad}(V)^i$ over any algebraically closed field $F$ in terms of
  second-kind Chebyshev polynomials.
-/

public section

open Polynomial Matrix
open scoped MatrixGroups

namespace LieAlgebra.SpecialLinear

/-! ### 1. Adjoint Representation of $\mathrm{SL}_2(R)$ on $\mathfrak{sl}_2(R)$ -/

section AdjointSL2

section CommRing

section ImplicitR

variable {R : Type*} [CommRing R]

/-- Traceless $2 \times 2$ matrix in $\mathfrak{sl}_2(R)$ with coordinates $(x_0, x_1, x_2)$
in the Chevalley basis
$\left\{\begin{psmallmatrix} 0 & 1 \\ 0 & 0 \end{psmallmatrix},
\begin{psmallmatrix} 1 & 0 \\ 0 & -1 \end{psmallmatrix},
\begin{psmallmatrix} 0 & 0 \\ 1 & 0 \end{psmallmatrix}\right\}$. -/
@[expose] def sl2OfVec (x : Fin 3 → R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![x 1, x 0], ![x 2, -x 1]]

/-- Definitional unfolding of `sl2OfVec`. -/
theorem sl2OfVec_def (x : Fin 3 → R) :
    sl2OfVec x = Matrix.of ![![x 1, x 0], ![x 2, -x 1]] := rfl

/-- Every matrix `sl2OfVec x` is traceless. -/
@[simp]
theorem trace_sl2OfVec (x : Fin 3 → R) : (sl2OfVec x).trace = 0 := by
  simp [sl2OfVec, Matrix.trace_fin_two]

/-- The Chevalley coordinate map `sl2OfVec : (Fin 3 → R) → Matrix (Fin 2) (Fin 2) R` is
injective over any commutative ring $R$. -/
theorem sl2OfVec_inj : Function.Injective (sl2OfVec (R := R)) := by
  intro x y h
  ext i
  fin_cases i
  · exact congr_fun (congr_fun h 0) 1
  · exact congr_fun (congr_fun h 0) 0
  · exact congr_fun (congr_fun h 1) 0

end ImplicitR

private def chevalleyCoordEquiv (R : Type*) [CommRing R] : (Fin 3 → R) ≃ₗ[R] (Fin 3 → R) where
  toFun x := ![x 0, x 2, x 1]
  invFun v := ![v 0, v 2, v 1]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl

/-- Linear equivalence $(R^3) \simeqₗ[R] \mathfrak{sl}_2(R)$ identifying $x = (x_0, x_1, x_2)$
with `sl2OfVec x` inside Mathlib's canonical `LieAlgebra.SpecialLinear.sl (Fin 2) R`,
obtained by composing coordinate permutation with `(TauCeti.slFinTwoEquivFun R).symm`. -/
def sl2LieEquiv (R : Type*) [CommRing R] : (Fin 3 → R) ≃ₗ[R] sl (Fin 2) R :=
  (chevalleyCoordEquiv R).trans (TauCeti.slFinTwoEquivFun R).symm

/-- Bridge relating `sl2LieEquiv` to `TauCeti.slFinTwoEquivFun`. -/
theorem sl2LieEquiv_eq_slFinTwoEquivFun_symm (R : Type*) [CommRing R] (x : Fin 3 → R) :
    sl2LieEquiv R x = (TauCeti.slFinTwoEquivFun R).symm ![x 0, x 2, x 1] := by rfl

theorem coe_sl2LieEquiv (R : Type*) [CommRing R] (x : Fin 3 → R) :
    (sl2LieEquiv R x : Matrix (Fin 2) (Fin 2) R) = sl2OfVec x := by
  rw [sl2LieEquiv_eq_slFinTwoEquivFun_symm, TauCeti.slFinTwoEquivFun_symm_apply]
  rfl

@[simp]
theorem sl2LieEquiv_apply (R : Type*) [CommRing R] (x : Fin 3 → R) :
    sl2LieEquiv R x = ⟨sl2OfVec x, trace_sl2OfVec x⟩ :=
  Subtype.ext (coe_sl2LieEquiv R x)

@[simp]
theorem sl2LieEquiv_symm_apply (R : Type*) [CommRing R] (A : sl (Fin 2) R) :
    (sl2LieEquiv R).symm A = ![A.1 0 1, A.1 0 0, A.1 1 0] := by
  change (chevalleyCoordEquiv R).symm (TauCeti.slFinTwoEquivFun R A) = _
  rw [TauCeti.slFinTwoEquivFun_apply]
  ext i
  fin_cases i <;> rfl

section ImplicitAdjoint

variable {R : Type*} [CommRing R]

/-- The $3 \times 3$ adjoint representation $\mathrm{Ad} : \mathrm{SL}_2(R) \to \mathrm{SL}_3(R)$
in the Chevalley basis of $\mathfrak{sl}_2(R)$. -/
@[expose] def adjointSL2 (V : SL(2, R)) : SL(3, R) :=
  let e := (V : Matrix (Fin 2) (Fin 2) R) 0 0
  let f := (V : Matrix (Fin 2) (Fin 2) R) 0 1
  let g := (V : Matrix (Fin 2) (Fin 2) R) 1 0
  let h := (V : Matrix (Fin 2) (Fin 2) R) 1 1
  ⟨Matrix.of ![![e ^ 2, -2 * e * f, -f ^ 2],
      ![-e * g, e * h + f * g, f * h],
      ![-g ^ 2, 2 * g * h, h ^ 2]], by
    have hdet := V.2
    rw [Matrix.det_fin_two] at hdet
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hcub : (e * h - f * g) ^ 3 = 1 := by rw [hdet, one_pow]
    linear_combination hcub⟩

/-- Explicit $3 \times 3$ matrix entries of `adjointSL2 V`. -/
@[simp]
theorem coe_adjointSL2 (V : SL(2, R)) :
    (adjointSL2 V : Matrix (Fin 3) (Fin 3) R) =
      let e := (V : Matrix (Fin 2) (Fin 2) R) 0 0
      let f := (V : Matrix (Fin 2) (Fin 2) R) 0 1
      let g := (V : Matrix (Fin 2) (Fin 2) R) 1 0
      let h := (V : Matrix (Fin 2) (Fin 2) R) 1 1
      Matrix.of ![![e ^ 2, -2 * e * f, -f ^ 2],
        ![-e * g, e * h + f * g, f * h],
        ![-g ^ 2, 2 * g * h, h ^ 2]] := rfl

@[simp]
theorem adjointSL2_one : adjointSL2 (1 : SL(2, R)) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem adjointSL2_mul (U V : SL(2, R)) :
    adjointSL2 (U * V) = adjointSL2 U * adjointSL2 V := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.SpecialLinearGroup.coe_mul,
      coe_adjointSL2, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;> ring

@[simp]
theorem adjointSL2_inv (V : SL(2, R)) : adjointSL2 V⁻¹ = (adjointSL2 V : SL(3, R))⁻¹ := by
  refine eq_inv_of_mul_eq_one_right (a := adjointSL2 V) (b := adjointSL2 V⁻¹) ?_
  rw [← adjointSL2_mul, mul_inv_cancel, adjointSL2_one]

/-- Adjoint representation intertwines conjugation in $\mathrm{SL}_2(R)$ with conjugation in
$\mathrm{SL}_3(R)$. -/
theorem adjointSL2_conj (P A : SL(2, R)) :
    adjointSL2 (P * A * P⁻¹) = adjointSL2 P * adjointSL2 A * (adjointSL2 P)⁻¹ := by
  rw [adjointSL2_mul, adjointSL2_mul, adjointSL2_inv]

/-- Matrix-cast conjugation identity for `adjointSL2`. -/
theorem coe_adjointSL2_conj (P A : SL(2, R)) :
    (adjointSL2 (P * A * P⁻¹) : Matrix (Fin 3) (Fin 3) R) =
      (adjointSL2 P : Matrix (Fin 3) (Fin 3) R) *
        (adjointSL2 A : Matrix (Fin 3) (Fin 3) R) *
        (((adjointSL2 P)⁻¹ : SL(3, R)) : Matrix (Fin 3) (Fin 3) R) := by
  rw [adjointSL2_conj, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]

end ImplicitAdjoint

/-- The adjoint representation as a group homomorphism $\mathrm{SL}_2(R) \to^* \mathrm{SL}_3(R)$. -/
@[expose] def adjointSL2Hom (R : Type*) [CommRing R] : SL(2, R) →* SL(3, R) where
  toFun := adjointSL2
  map_one' := adjointSL2_one
  map_mul' := adjointSL2_mul

@[simp]
theorem adjointSL2Hom_apply (R : Type*) [CommRing R] (V : SL(2, R)) :
    adjointSL2Hom R V = adjointSL2 V := rfl

section ImplicitProps

variable {R : Type*} [CommRing R]

@[simp]
theorem adjointSL2_zpow (V : SL(2, R)) (z : ℤ) : adjointSL2 (V ^ z) = adjointSL2 V ^ z :=
  map_zpow (adjointSL2Hom R) V z

@[simp]
theorem adjointSL2_pow_eq (V : SL(2, R)) (k : ℕ) : adjointSL2 (V ^ k) = adjointSL2 V ^ k :=
  map_pow (adjointSL2Hom R) V k

/-- Base-change compatibility of `adjointSL2` along ring homomorphisms. -/
theorem adjointSL2_map {S : Type*} [CommRing S] (f : R →+* S) (V : SL(2, R)) :
    (adjointSL2 (V.map f) : Matrix (Fin 3) (Fin 3) S) =
      (adjointSL2 V : Matrix (Fin 3) (Fin 3) R).map f := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply, map_ofNat]

/-- Conjugation action on $\mathfrak{sl}_2(R)$ in Chevalley coordinates: for
$V \in \mathrm{SL}_2(R)$ and $x \in R^3$,
$V \cdot \mathrm{sl2OfVec}(x) \cdot V^{-1} = \mathrm{sl2OfVec}(\mathrm{Ad}(V)\,x)$. -/
theorem adjointSL2_conj_sl2 (V : SL(2, R)) (x : Fin 3 → R) :
    (V : Matrix (Fin 2) (Fin 2) R) * sl2OfVec x *
        ((V⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      sl2OfVec ((adjointSL2 V : Matrix (Fin 3) (Fin 3) R) *ᵥ x) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two,
      sl2OfVec, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      coe_adjointSL2] <;> ring

/-- Conjugation action of $V \in \mathrm{SL}_2(R)$ on `sl2LieEquiv R x` inside
`LieAlgebra.SpecialLinear.sl (Fin 2) R` equals `sl2LieEquiv R (Ad(V) x)`. -/
theorem adjointSL2_conj_sl (V : SL(2, R)) (x : Fin 3 → R) :
    (V : Matrix (Fin 2) (Fin 2) R) * (sl2LieEquiv R x : Matrix (Fin 2) (Fin 2) R) *
        ((V⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      (sl2LieEquiv R ((adjointSL2 V : Matrix (Fin 3) (Fin 3) R) *ᵥ x) :
        Matrix (Fin 2) (Fin 2) R) := by
  simp only [coe_sl2LieEquiv]
  exact adjointSL2_conj_sl2 V x

/-- Characteristic polynomial factorization of $\mathrm{Ad}(V)$ over any commutative ring $R$:
$\det(I_3 - X\,\mathrm{Ad}(V)) = (1 - X)(1 - ((\mathrm{tr}\,V)^2 - 2)X + X^2)$. -/
theorem det_one_sub_C_smul_adjointSL2 (V : SL(2, R)) :
    ((1 : Matrix (Fin 3) (Fin 3) R[X]) -
        (Polynomial.X : R[X]) •
          (adjointSL2 V : Matrix (Fin 3) (Fin 3) R).map Polynomial.C).det =
      (1 - (Polynomial.X : R[X])) *
        (1 - Polynomial.C ((V : Matrix (Fin 2) (Fin 2) R).trace ^ 2 - 2) *
            (Polynomial.X : R[X]) +
          (Polynomial.X : R[X]) ^ 2) := by
  set e : R := (V : Matrix (Fin 2) (Fin 2) R) 0 0
  set f : R := (V : Matrix (Fin 2) (Fin 2) R) 0 1
  set g : R := (V : Matrix (Fin 2) (Fin 2) R) 1 0
  set h : R := (V : Matrix (Fin 2) (Fin 2) R) 1 1
  have hdet : e * h - f * g = 1 := by
    have hd := V.2
    rwa [Matrix.det_fin_two] at hd
  rw [Matrix.trace_fin_two, Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
    coe_adjointSL2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul,
    Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte, map_sub, map_pow, map_add, map_mul,
    map_neg, map_ofNat]
  norm_num only [Fin.reduceEq, ↓reduceIte]
  have heh : C ((V : Matrix (Fin 2) (Fin 2) R) 0 0) * C ((V : Matrix (Fin 2) (Fin 2) R) 1 1) -
      C ((V : Matrix (Fin 2) (Fin 2) R) 0 1) * C ((V : Matrix (Fin 2) (Fin 2) R) 1 0) = 1 := by
    have h1 : (C (e * h - f * g) : R[X]) = C 1 := congr_arg C hdet
    simpa only [map_sub, map_mul, map_one] using h1
  set E : R[X] := C ((V : Matrix (Fin 2) (Fin 2) R) 0 0)
  set F : R[X] := C ((V : Matrix (Fin 2) (Fin 2) R) 0 1)
  set G : R[X] := C ((V : Matrix (Fin 2) (Fin 2) R) 1 0)
  set H : R[X] := C ((V : Matrix (Fin 2) (Fin 2) R) 1 1)
  change (1 - X * E ^ 2) * (1 - X * (E * H + F * G)) * (1 - X * H ^ 2) -
        (1 - X * E ^ 2) * (0 - X * (F * H)) * (0 - X * (2 * G * H)) -
        (0 - X * (-2 * E * F)) * (0 - X * (-E * G)) * (1 - X * H ^ 2) +
        (0 - X * (-2 * E * F)) * (0 - X * (F * H)) * (0 - X * -G ^ 2) +
        (0 - X * -F ^ 2) * (0 - X * (-E * G)) * (0 - X * (2 * G * H)) -
        (0 - X * -F ^ 2) * (1 - X * (E * H + F * G)) * (0 - X * -G ^ 2) =
      (1 - X) * (1 - ((E + H) ^ 2 - 2) * X + X ^ 2)
  linear_combination (-E ^ 2 * H ^ 2 * X ^ 3 + E ^ 2 * X ^ 2 +
    2 * E * F * G * H * X ^ 3 - E * H * X ^ 3 + E * H * X ^ 2 -
    F ^ 2 * G ^ 2 * X ^ 3 + F * G * X ^ 3 + F * G * X ^ 2 +
    H ^ 2 * X ^ 2 - X ^ 3 - X ^ 2 + X) * heh

end ImplicitProps

end CommRing

section AlgClosedDet

private lemma exists_upper_triangular_conj_sl2 {F : Type*} [Field F] [IsAlgClosed F]
    (V : SL(2, F)) :
    ∃ (P : SL(2, F)) (s c : F), s ≠ 0 ∧
      ((P⁻¹ * V * P : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) =
        Matrix.of ![![s, c], ![0, s⁻¹]] := by
  let e := (V : Matrix (Fin 2) (Fin 2) F) 0 0
  let f := (V : Matrix (Fin 2) (Fin 2) F) 0 1
  let g := (V : Matrix (Fin 2) (Fin 2) F) 1 0
  let h := (V : Matrix (Fin 2) (Fin 2) F) 1 1
  have hdet : e * h - f * g = 1 := by
    have hd := V.2
    rwa [Matrix.det_fin_two] at hd
  let charPoly : F[X] := X ^ 2 - C (e + h) * X + 1
  have hdeg : charPoly.degree ≠ 0 := by
    have h2 : charPoly.degree = 2 := by
      dsimp only [charPoly]
      compute_degree!
    rw [h2]
    decide
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root charPoly hdeg
  have hs_eq : s ^ 2 - (e + h) * s + 1 = 0 := by
    simpa [charPoly] using hs
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0] at hs_eq
    simp at hs_eq
  obtain ⟨v0, v1, hv_ne, hv0_eq, hv1_eq⟩ :
      ∃ v0 v1 : F, (v0 ≠ 0 ∨ v1 ≠ 0) ∧ e * v0 + f * v1 = s * v0 ∧ g * v0 + h * v1 = s * v1 := by
    by_cases hf : f = 0
    · by_cases hsh : s = h
      · exact ⟨0, 1, Or.inr one_ne_zero, by simp [hf], by simp [hsh]⟩
      · have hse : s = e := by
          have hfac : (s - e) * (s - h) = 0 := by
            have heh : e * h = 1 := by
              have hdet' := hdet
              rw [hf, zero_mul, sub_zero] at hdet'
              exact hdet'
            dsimp only [e, h] at hs_eq heh ⊢
            linear_combination hs_eq + heh
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr hsh))
        refine ⟨e - h, g, Or.inl (by rw [← hse]; exact sub_ne_zero.mpr hsh), ?_, ?_⟩
        · rw [hf, hse]; ring
        · rw [hse]; ring
    · refine ⟨f, s - e, Or.inl hf, by ring, ?_⟩
      dsimp only [e, f, g, h] at hdet hs_eq ⊢
      linear_combination -hdet - hs_eq
  obtain ⟨P, hP00, hP10⟩ :
      ∃ P : SL(2, F),
        (P : Matrix (Fin 2) (Fin 2) F) 0 0 = v0 ∧
        (P : Matrix (Fin 2) (Fin 2) F) 1 0 = v1 := by
    by_cases hv0 : v0 = 0
    · have hv1 : v1 ≠ 0 := hv_ne.resolve_left (not_not.mpr hv0)
      refine ⟨⟨Matrix.of ![![0, -v1⁻¹], ![v1, 0]], ?_⟩, hv0.symm, rfl⟩
      rw [Matrix.det_fin_two_of]
      simp [inv_mul_cancel₀ hv1]
    · refine ⟨⟨Matrix.of ![![v0, 0], ![v1, v0⁻¹]], ?_⟩, rfl, rfl⟩
      rw [Matrix.det_fin_two_of]
      simp [mul_inv_cancel₀ hv0]
  let U : SL(2, F) := P⁻¹ * V * P
  have hPU : (P : Matrix (Fin 2) (Fin 2) F) * (U : Matrix (Fin 2) (Fin 2) F) =
      (V : Matrix (Fin 2) (Fin 2) F) * (P : Matrix (Fin 2) (Fin 2) F) := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul]
    congr 1
    dsimp only [U]
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) F ↦ M 0 0) hPU
  have h10 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) F ↦ M 1 0) hPU
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hP00, hP10] at h00 h10
  change v0 * (U : Matrix (Fin 2) (Fin 2) F) 0 0 +
      (P : Matrix (Fin 2) (Fin 2) F) 0 1 * (U : Matrix (Fin 2) (Fin 2) F) 1 0 =
    e * v0 + f * v1 at h00
  change v1 * (U : Matrix (Fin 2) (Fin 2) F) 0 0 +
      (P : Matrix (Fin 2) (Fin 2) F) 1 1 * (U : Matrix (Fin 2) (Fin 2) F) 1 0 =
    g * v0 + h * v1 at h10
  rw [hv0_eq] at h00
  rw [hv1_eq] at h10
  have hPdet : (P : Matrix (Fin 2) (Fin 2) F) 0 0 * (P : Matrix (Fin 2) (Fin 2) F) 1 1 -
      (P : Matrix (Fin 2) (Fin 2) F) 0 1 * (P : Matrix (Fin 2) (Fin 2) F) 1 0 = 1 := by
    have hd := P.2
    rwa [Matrix.det_fin_two] at hd
  rw [hP00, hP10] at hPdet
  have hU10 : (U : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
    linear_combination v0 * h10 - v1 * h00 - (U : Matrix (Fin 2) (Fin 2) F) 1 0 * hPdet
  have hU00 : (U : Matrix (Fin 2) (Fin 2) F) 0 0 = s := by
    linear_combination (P : Matrix (Fin 2) (Fin 2) F) 1 1 * h00 -
      (P : Matrix (Fin 2) (Fin 2) F) 0 1 * h10 -
      ((U : Matrix (Fin 2) (Fin 2) F) 0 0 - s) * hPdet
  have hUdet : (U : Matrix (Fin 2) (Fin 2) F) 0 0 * (U : Matrix (Fin 2) (Fin 2) F) 1 1 -
      (U : Matrix (Fin 2) (Fin 2) F) 0 1 * (U : Matrix (Fin 2) (Fin 2) F) 1 0 = 1 := by
    have hd := U.2
    rwa [Matrix.det_fin_two] at hd
  rw [hU00, hU10, mul_zero, sub_zero] at hUdet
  have hU11 : (U : Matrix (Fin 2) (Fin 2) F) 1 1 = s⁻¹ :=
    eq_inv_of_mul_eq_one_right hUdet
  refine ⟨P, s, (U : Matrix (Fin 2) (Fin 2) F) 0 1, hs0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U, hU00, hU10, hU11]

section FieldHelpers

variable {F : Type*} [Field F]

private def IsUpperTri3 (M : Matrix (Fin 3) (Fin 3) F) : Prop :=
  M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0

private lemma isUpperTri3_one : IsUpperTri3 (1 : Matrix (Fin 3) (Fin 3) F) := by
  simp [IsUpperTri3]

private lemma isUpperTri3_add {A B : Matrix (Fin 3) (Fin 3) F}
    (hA : IsUpperTri3 A) (hB : IsUpperTri3 B) : IsUpperTri3 (A + B) := by
  rcases hA with ⟨hA10, hA20, hA21⟩
  rcases hB with ⟨hB10, hB20, hB21⟩
  simp [IsUpperTri3, hA10, hA20, hA21, hB10, hB20, hB21]

private lemma isUpperTri3_mul {A B : Matrix (Fin 3) (Fin 3) F}
    (hA : IsUpperTri3 A) (hB : IsUpperTri3 B) : IsUpperTri3 (A * B) := by
  rcases hA with ⟨hA10, hA20, hA21⟩
  rcases hB with ⟨hB10, hB20, hB21⟩
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, hA10, hA20, hA21, hB10, hB20, hB21]

private lemma upperTri3_mul_diag {A B : Matrix (Fin 3) (Fin 3) F}
    (hA : IsUpperTri3 A) (hB : IsUpperTri3 B) :
    (A * B) 0 0 = A 0 0 * B 0 0 ∧
      (A * B) 1 1 = A 1 1 * B 1 1 ∧
      (A * B) 2 2 = A 2 2 * B 2 2 := by
  rcases hA with ⟨hA10, hA20, hA21⟩
  rcases hB with ⟨hB10, hB20, hB21⟩
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, hA10, hA20, hA21, hB10, hB20, hB21]

private lemma det_of_isUpperTri3 {M : Matrix (Fin 3) (Fin 3) F} (hM : IsUpperTri3 M) :
    M.det = M 0 0 * M 1 1 * M 2 2 := by
  rcases hM with ⟨h10, h20, h21⟩
  rw [Matrix.det_fin_three]
  simp [h10, h20, h21]

private lemma isUpperTri3_pow {A : Matrix (Fin 3) (Fin 3) F} (hA : IsUpperTri3 A) (i : ℕ) :
    IsUpperTri3 (A ^ i) ∧
      (A ^ i) 0 0 = (A 0 0) ^ i ∧
      (A ^ i) 1 1 = (A 1 1) ^ i ∧
      (A ^ i) 2 2 = (A 2 2) ^ i := by
  induction i with
  | zero => exact ⟨isUpperTri3_one, by simp, by simp, by simp⟩
  | succ i ih =>
    rcases ih with ⟨htri, hd0, hd1, hd2⟩
    obtain ⟨hm0, hm1, hm2⟩ := upperTri3_mul_diag htri hA
    rw [pow_succ]
    refine ⟨isUpperTri3_mul htri hA, ?_, ?_, ?_⟩
    · rw [hm0, hd0, pow_succ]
    · rw [hm1, hd1, pow_succ]
    · rw [hm2, hd2, pow_succ]

private lemma isUpperTri3_geomSum {A : Matrix (Fin 3) (Fin 3) F}
    (hA : IsUpperTri3 A) (l : ℕ) :
    IsUpperTri3 (∑ i ∈ Finset.range (l + 1), A ^ i) ∧
      (∑ i ∈ Finset.range (l + 1), A ^ i) 0 0 = ∑ i ∈ Finset.range (l + 1), (A 0 0) ^ i ∧
      (∑ i ∈ Finset.range (l + 1), A ^ i) 1 1 = ∑ i ∈ Finset.range (l + 1), (A 1 1) ^ i ∧
      (∑ i ∈ Finset.range (l + 1), A ^ i) 2 2 = ∑ i ∈ Finset.range (l + 1), (A 2 2) ^ i := by
  induction l with
  | zero => simp [isUpperTri3_one]
  | succ l ih =>
    rcases ih with ⟨htri, hd0, hd1, hd2⟩
    rcases isUpperTri3_pow hA (l + 1) with ⟨hp, hp0, hp1, hp2⟩
    rw [Finset.sum_range_succ]
    refine ⟨isUpperTri3_add htri hp, ?_, ?_, ?_⟩
    · rw [Matrix.add_apply, hd0, hp0, ← Finset.sum_range_succ]
    · rw [Matrix.add_apply, hd1, hp1, ← Finset.sum_range_succ]
    · rw [Matrix.add_apply, hd2, hp2, ← Finset.sum_range_succ]

private lemma inv_pow_mul_geomSum {R : Type*} [Ring R] {u v : R} (hvu : v * u = 1) (l : ℕ) :
    v ^ l * ∑ i ∈ Finset.range (l + 1), u ^ i = ∑ i ∈ Finset.range (l + 1), v ^ i := by
  have hvu_i : ∀ m : ℕ, v ^ m * u ^ m = 1 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ', ← mul_assoc, mul_assoc (v ^ m), hvu, mul_one, ih]
  have hpow : ∀ i ≤ l, v ^ l * u ^ i = v ^ (l - i) := fun i hi ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [add_comm, pow_add, mul_assoc, hvu_i i, mul_one, Nat.add_sub_cancel]
  rw [Finset.mul_sum]
  have hcongr : ∑ x ∈ Finset.range (l + 1), v ^ l * u ^ x =
      ∑ x ∈ Finset.range (l + 1), v ^ (l - x) :=
    Finset.sum_congr rfl fun i hi ↦ hpow i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [hcongr]
  exact Finset.sum_range_reflect (fun i ↦ v ^ i) (l + 1)

private lemma chebyshevS_eval_add_inv {a : F} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (han1 : a ≠ -1)
    (l : ℤ) :
    (Polynomial.Chebyshev.S F l).eval (a + a⁻¹) = (a ^ (l + 1) - a ^ (-l - 1)) / (a - a⁻¹) := by
  have hsq_ne : -1 + a ^ 2 ≠ 0 := by
    intro h
    rcases sq_eq_one_iff.mp (by linear_combination h : a ^ 2 = 1) with rfl | rfl
    · exact ha1 rfl
    · exact han1 rfl
  have hsub : a - a⁻¹ ≠ 0 := by
    intro h
    have hm := congr_arg (· * a) h
    simp only [sub_mul, inv_mul_cancel₀ ha0, zero_mul] at hm
    exact hsq_ne (by linear_combination hm)
  induction l using Polynomial.Chebyshev.induct with
  | zero =>
    have h01 : (0 : ℤ) + 1 = 1 := rfl
    have hm1 : -(0 : ℤ) - 1 = -1 := rfl
    rw [Polynomial.Chebyshev.S_zero, eval_one, h01, hm1, zpow_one, _root_.zpow_neg_one,
      div_self hsub]
  | one =>
    have h11 : (1 : ℤ) + 1 = 2 := rfl
    have hm2 : -(1 : ℤ) - 1 = -2 := rfl
    have hsq_ne' : a ^ 2 - 1 ≠ 0 := fun h ↦ hsq_ne (by linear_combination h)
    rw [Polynomial.Chebyshev.S_one, eval_X, h11, hm2, zpow_two, _root_.zpow_neg, zpow_two, ← sq,
      inv_eq_one_div, inv_eq_one_div]
    field_simp [ha0, hsq_ne']
    ring
  | add_two n ih1 ih2 =>
    have hrec := congr_arg (fun p : F[X] ↦ p.eval (a + a⁻¹))
      (Polynomial.Chebyshev.S_add_two F (n : ℤ))
    simp only [eval_sub, eval_mul, eval_X] at hrec
    rw [hrec, ih1, ih2]
    have he1 : a ^ ((n : ℤ) + 2 + 1) = a ^ ((n : ℤ) + 1 + 1) * a := by
      rw [← zpow_add_one₀ ha0]; ring_nf
    have he2 : a ^ (-((n : ℤ) + 2) - 1) = a ^ (-((n : ℤ) + 1) - 1) * a⁻¹ := by
      rw [← zpow_sub_one₀ ha0]; ring_nf
    have he3 : a ^ ((n : ℤ) + 1) = a ^ ((n : ℤ) + 1 + 1) * a⁻¹ := by
      rw [← zpow_sub_one₀ ha0]; ring_nf
    have he4 : a ^ (-(n : ℤ) - 1) = a ^ (-((n : ℤ) + 1) - 1) * a := by
      rw [← zpow_add_one₀ ha0]; ring_nf
    rw [he1, he2, he3, he4]
    field_simp [hsub]
    ring
  | neg_add_one n ih1 ih2 =>
    have hrec := congr_arg (fun p : F[X] ↦ p.eval (a + a⁻¹))
      (Polynomial.Chebyshev.S_sub_one F (-(n : ℤ)))
    simp only [eval_sub, eval_mul, eval_X] at hrec
    rw [hrec, ih1, ih2]
    have he1 : a ^ (-(n : ℤ) - 1 + 1) = a ^ (-(n : ℤ) + 1) * a⁻¹ := by
      rw [← zpow_sub_one₀ ha0]; ring_nf
    have he2 : a ^ (-(-(n : ℤ) - 1) - 1) = a ^ (-(-(n : ℤ)) - 1) * a := by
      rw [← zpow_add_one₀ ha0]; ring_nf
    have he3 : a ^ (-(n : ℤ) + 1 + 1) = a ^ (-(n : ℤ) + 1) * a :=
      zpow_add_one₀ ha0 _
    have he4 : a ^ (-(-(n : ℤ) + 1) - 1) = a ^ (-(-(n : ℤ)) - 1) * a⁻¹ := by
      rw [← zpow_sub_one₀ ha0]; ring_nf
    rw [he1, he2, he3, he4]
    field_simp [hsub]
    ring

private lemma geomSum_sq_mul_geomSum_inv_sq {s : F} (hs : s ≠ 0) (l : ℕ) :
    (∑ i ∈ Finset.range (l + 1), (s ^ 2) ^ i) * (∑ i ∈ Finset.range (l + 1), ((s⁻¹) ^ 2) ^ i) =
      ((Polynomial.Chebyshev.S F (l : ℤ)).eval (s + s⁻¹)) ^ 2 := by
  by_cases hs1 : s = 1
  · subst hs1
    have hadd : (1 : F) + (1 : F)⁻¹ = 2 := by norm_num
    rw [hadd, Polynomial.Chebyshev.S_eval_two]
    simp
    ring
  by_cases hsn1 : s = -1
  · subst hsn1
    have h1 : ((-1 : F) ^ 2) = 1 := by norm_num
    have h2 : (((-1 : F)⁻¹) ^ 2) = 1 := by norm_num
    have hadd : (-1 : F) + (-1 : F)⁻¹ = -2 := by norm_num
    rw [h1, h2, hadd, Polynomial.Chebyshev.S_eval_neg_two]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Nat.cast_add, Nat.cast_one]
    have hZ : (((l : ℤ).negOnePow : ℤ)) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, sq, ← Int.negOnePow_add, ← two_mul,
        Int.negOnePow_two_mul, Units.val_one]
    have hneg : (((l : ℤ).negOnePow : F)) ^ 2 = 1 := by
      rw [← Int.cast_pow, hZ, Int.cast_one]
    calc
      ((l : F) + 1) * ((l : F) + 1) = 1 * ((l : F) + 1) ^ 2 := by ring
      _ = (((l : ℤ).negOnePow : F) ^ 2) * ((l : F) + 1) ^ 2 := by rw [hneg]
      _ = (((l : ℤ).negOnePow : F) * (((l : ℤ) : F) + 1)) ^ 2 := by
        rw [Int.cast_natCast]; ring
  have hsub : s - s⁻¹ ≠ 0 := by
    intro h
    have hm := congr_arg (· * s) h
    simp only [sub_mul, inv_mul_cancel₀ hs, zero_mul] at hm
    rcases sq_eq_one_iff.mp (by linear_combination hm : s ^ 2 = 1) with rfl | rfl
    · exact hs1 rfl
    · exact hsn1 rfl
  have hgeom1 : (s - s⁻¹) * (s ^ (-(l : ℤ)) * ∑ i ∈ Finset.range (l + 1), (s ^ 2) ^ i) =
      s ^ ((l : ℤ) + 1) - s ^ (-(l : ℤ) - 1) := by
    have h1 : (1 - s ^ 2) * ∑ i ∈ Finset.range (l + 1), (s ^ 2) ^ i = 1 - (s ^ 2) ^ (l + 1) :=
      mul_neg_geom_sum (s ^ 2) (l + 1)
    have hsub_eq : s - s⁻¹ = -(s⁻¹ * (1 - s ^ 2)) := by
      field_simp [hs]
      ring
    rw [hsub_eq]
    have hassoc :
        -(s⁻¹ * (1 - s ^ 2)) * (s ^ (-(l : ℤ)) * ∑ i ∈ Finset.range (l + 1), (s ^ 2) ^ i) =
          -(s⁻¹ * s ^ (-(l : ℤ)) *
            ((1 - s ^ 2) * ∑ i ∈ Finset.range (l + 1), (s ^ 2) ^ i)) := by ring
    rw [hassoc, h1]
    have he1 : s⁻¹ * s ^ (-(l : ℤ)) = s ^ (-(l : ℤ) - 1) := by
      rw [← _root_.zpow_neg_one, ← zpow_add₀ hs]; ring_nf
    have he2 : s ^ (-(l : ℤ) - 1) * ((s ^ 2) ^ (l + 1)) = s ^ ((l : ℤ) + 1) := by
      rw [← pow_mul, ← zpow_natCast]
      push_cast
      rw [← zpow_add₀ hs]
      ring_nf
    rw [he1]
    calc
      -(s ^ (-(l : ℤ) - 1) * (1 - (s ^ 2) ^ (l + 1)))
        = s ^ (-(l : ℤ) - 1) * ((s ^ 2) ^ (l + 1)) - s ^ (-(l : ℤ) - 1) := by ring
      _ = s ^ ((l : ℤ) + 1) - s ^ (-(l : ℤ) - 1) := by rw [he2]
  have hgeom2 : s ^ (l : ℤ) * ∑ i ∈ Finset.range (l + 1), ((s⁻¹) ^ 2) ^ i =
      s ^ (-(l : ℤ)) * ∑ i ∈ Finset.range (l + 1), (s ^ 2) ^ i := by
    have hinv_id :
        ((s⁻¹) ^ 2) ^ l * ∑ i ∈ Finset.range (l + 1), (s ^ 2) ^ i =
          ∑ i ∈ Finset.range (l + 1), ((s⁻¹) ^ 2) ^ i :=
      inv_pow_mul_geomSum (by field_simp [hs]) l
    rw [← hinv_id]
    have hpow_eq : s ^ (l : ℤ) * ((s⁻¹) ^ 2) ^ l = s ^ (-(l : ℤ)) := by
      rw [zpow_natCast, _root_.zpow_neg, zpow_natCast, ← pow_mul, inv_pow,
        mul_comm 2 l, pow_mul, sq, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero l hs), one_mul]
    rw [← mul_assoc, hpow_eq]
  have hS1 : (Polynomial.Chebyshev.S F (l : ℤ)).eval (s + s⁻¹) =
      s ^ (-(l : ℤ)) * ∑ i ∈ Finset.range (l + 1), (s ^ 2) ^ i := by
    rw [chebyshevS_eval_add_inv hs hs1 hsn1 (l : ℤ), div_eq_iff hsub, mul_comm, hgeom1]
  have hS2 : (Polynomial.Chebyshev.S F (l : ℤ)).eval (s + s⁻¹) =
      s ^ (l : ℤ) * ∑ i ∈ Finset.range (l + 1), ((s⁻¹) ^ 2) ^ i := by
    rw [hS1, hgeom2]
  have hzz : s ^ (-(l : ℤ)) * s ^ (l : ℤ) = 1 := by
    rw [← zpow_add₀ hs, neg_add_cancel, zpow_zero]
  calc
    (∑ i ∈ Finset.range (l + 1), (s ^ 2) ^ i) * (∑ i ∈ Finset.range (l + 1), ((s⁻¹) ^ 2) ^ i)
      = (s ^ (-(l : ℤ)) * s ^ (l : ℤ)) *
          ((∑ i ∈ Finset.range (l + 1), (s ^ 2) ^ i) *
            (∑ i ∈ Finset.range (l + 1), ((s⁻¹) ^ 2) ^ i)) := by rw [hzz, one_mul]
    _ = (s ^ (-(l : ℤ)) * ∑ i ∈ Finset.range (l + 1), (s ^ 2) ^ i) *
          (s ^ (l : ℤ) * ∑ i ∈ Finset.range (l + 1), ((s⁻¹) ^ 2) ^ i) := by ring
    _ = ((Polynomial.Chebyshev.S F (l : ℤ)).eval (s + s⁻¹)) ^ 2 := by rw [← hS1, ← hS2, sq]

end FieldHelpers

/-- Over any algebraically closed field $F$, for $V \in \mathrm{SL}_2(F)$ and $l \in \mathbb{N}$,
$\det \bigl(\sum_{i=0}^l \mathrm{Ad}(V)^i\bigr) = (l + 1) S_l(\mathrm{tr}\,V)^2$. -/
theorem det_geomSum_adjointSL2 {F : Type*} [Field F] [IsAlgClosed F]
    (V : SL(2, F)) (l : ℕ) :
    (∑ i ∈ Finset.range (l + 1), (adjointSL2 V : Matrix (Fin 3) (Fin 3) F) ^ i).det =
      ((l : F) + 1) *
        ((Polynomial.Chebyshev.S F (l : ℤ)).eval
          (V : Matrix (Fin 2) (Fin 2) F).trace) ^ 2 := by
  obtain ⟨P, s, c, hs0, hU⟩ := exists_upper_triangular_conj_sl2 V
  let U : SL(2, F) := P⁻¹ * V * P
  have hV_conj : V = P * U * P⁻¹ := by
    dsimp only [U]
    group
  have htr : (V : Matrix (Fin 2) (Fin 2) F).trace = s + s⁻¹ := by
    have htrU : (U : Matrix (Fin 2) (Fin 2) F).trace = s + s⁻¹ := by
      rw [hU, Matrix.trace_fin_two]
      simp
    rw [← htrU]
    dsimp only [U]
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, one_mul]
  let AdP : Matrix (Fin 3) (Fin 3) F := (adjointSL2 P : Matrix (Fin 3) (Fin 3) F)
  let AdPinv : Matrix (Fin 3) (Fin 3) F :=
    (((adjointSL2 P)⁻¹ : SL(3, F)) : Matrix (Fin 3) (Fin 3) F)
  let AdU : Matrix (Fin 3) (Fin 3) F := (adjointSL2 U : Matrix (Fin 3) (Fin 3) F)
  have hAdV : (adjointSL2 V : Matrix (Fin 3) (Fin 3) F) = AdP * AdU * AdPinv := by
    rw [hV_conj, adjointSL2_mul, adjointSL2_mul, adjointSL2_inv,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  have hPPinv : AdP * AdPinv = 1 := by
    dsimp only [AdP, AdPinv]
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hPinvP : AdPinv * AdP = 1 := by
    dsimp only [AdP, AdPinv]
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hpow_conj : ∀ i : ℕ, (AdP * AdU * AdPinv) ^ i = AdP * AdU ^ i * AdPinv := by
    intro i
    induction i with
    | zero => simp [hPPinv]
    | succ i ih =>
      rw [pow_succ, ih, pow_succ]
      calc
        AdP * AdU ^ i * AdPinv * (AdP * AdU * AdPinv)
          = AdP * AdU ^ i * (AdPinv * AdP) * AdU * AdPinv := by simp only [mul_assoc]
        _ = AdP * (AdU ^ i * AdU) * AdPinv := by rw [hPinvP, mul_one]; simp only [mul_assoc]
  have hsum_conj : ∑ i ∈ Finset.range (l + 1), (AdP * AdU * AdPinv) ^ i =
      AdP * (∑ i ∈ Finset.range (l + 1), AdU ^ i) * AdPinv := by
    simp only [hpow_conj, Finset.mul_sum, Finset.sum_mul]
  have hdet_conj :
      (∑ i ∈ Finset.range (l + 1), (adjointSL2 V : Matrix (Fin 3) (Fin 3) F) ^ i).det =
        (∑ i ∈ Finset.range (l + 1), AdU ^ i).det := by
    rw [hAdV, hsum_conj, Matrix.det_mul, Matrix.det_mul,
      mul_comm (AdP.det * (∑ i ∈ Finset.range (l + 1), AdU ^ i).det),
      ← mul_assoc, ← Matrix.det_mul, hPinvP, Matrix.det_one, one_mul]
  have hAdU_tri : IsUpperTri3 AdU := by
    dsimp only [AdU]
    rw [coe_adjointSL2, hU]
    simp [IsUpperTri3]
  have hAdU_diag : AdU 0 0 = s ^ 2 ∧ AdU 1 1 = 1 ∧ AdU 2 2 = (s⁻¹) ^ 2 := by
    dsimp only [AdU]
    rw [coe_adjointSL2, hU]
    simp [mul_inv_cancel₀ hs0]
  obtain ⟨htri_sum, hd0, hd1, hd2⟩ := isUpperTri3_geomSum hAdU_tri l
  rw [hdet_conj, det_of_isUpperTri3 htri_sum, hd0, hd1, hd2,
    hAdU_diag.1, hAdU_diag.2.1, hAdU_diag.2.2, htr]
  have hd1_val : ∑ i ∈ Finset.range (l + 1), (1 : F) ^ i = (l : F) + 1 := by
    simp
  rw [hd1_val]
  calc
    (∑ i ∈ Finset.range (l + 1), (s ^ 2) ^ i) * ((l : F) + 1) *
        (∑ i ∈ Finset.range (l + 1), ((s⁻¹) ^ 2) ^ i)
      = ((l : F) + 1) * ((∑ i ∈ Finset.range (l + 1), (s ^ 2) ^ i) *
          (∑ i ∈ Finset.range (l + 1), ((s⁻¹) ^ 2) ^ i)) := by ring
    _ = ((l : F) + 1) * ((Polynomial.Chebyshev.S F (l : ℤ)).eval (s + s⁻¹)) ^ 2 := by
      rw [geomSum_sq_mul_geomSum_inv_sq hs0 l]

end AlgClosedDet

end AdjointSL2

end LieAlgebra.SpecialLinear
