module

public import PaperLib.LinearAlgebra.Matrix.TriangularSubring
public import PaperLib.RingTheory.Idempotents.CentralBoolean
public import PaperLib.RingTheory.Polynomial.Armendariz
public import TauCeti.Algebra.OreExtension.Basic

/-!
# Noncommutative Trivial Extensions, Upper-Toeplitz Rings, and Skew (Nagata) Extensions

This module develops two closely linked areas in noncommutative ring theory, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Noncommutative trivial square-zero extensions `TrivSqZeroExt R R` and upper-Toeplitz rings
   `V_n(R)`**:
   * Canonical noncommutative ring homomorphisms `PaperLib.TrivSqZeroExt.fstRingHom` and
     `PaperLib.TrivSqZeroExt.inlRingHom`, the matrix identification
     `PaperLib.TrivSqZeroExt.ringEquivConstDiagTwo : TrivSqZeroExt R R ≃+* D_2(R)`, and the
     polynomial ring isomorphism `PaperLib.TrivSqZeroExt.polynomialRingEquiv :
     (TrivSqZeroExt R R)[X] ≃+* TrivSqZeroExt R[X] R[X]`.
   * Complete characterization of idempotents of `TrivSqZeroExt R R` over abelian rings
     (`PaperLib.TrivSqZeroExt.isIdempotentElem_iff_of_isIdempotentCentral`), preservation of the
     abelian property (`PaperLib.TrivSqZeroExt.isIdempotentCentral_iff`), and preservation of the
     trivial-idempotent condition
     (`PaperLib.TrivSqZeroExt.idempotent_eq_zero_or_one_of_idempotent_eq_zero_or_one`).
   * Reduced-base transfer theorems: `TrivSqZeroExt R R` is reversible and Armendariz whenever `R`
     is reduced (`PaperLib.TrivSqZeroExt.isReversible_of_isReduced`,
     `PaperLib.TrivSqZeroExt.isArmendariz_of_isReduced`), and the upper-Toeplitz subring
     `Matrix.upperToeplitzSubring n R` together with the truncated polynomial quotient
     `R[X] ⧸ TwoSidedIdeal.span {X ^ n}` is reversible for every `n : ℕ` whenever `R` is reduced
     (`PaperLib.Matrix.isReversible_upperToeplitzSubring_of_isReduced`,
     `PaperLib.Polynomial.isReversible_quotient_X_pow_of_isReduced`).

2. **Skew trivial (Nagata) extensions `PaperLib.SkewTrivSqZeroExt σ M`**:
   * Given a commutative ring `R`, a ring endomorphism `σ : R →+* R`, and an `R`-module `M`, the
     skew trivial extension `PaperLib.SkewTrivSqZeroExt σ M` equips `R × M` with multiplication
     `(r₁, m₁) * (r₂, m₂) = (r₁ * r₂, σ r₁ • m₂ + r₂ • m₁)`.
   * Full coordinate, embedding, and projection API, canonical identification
     `PaperLib.SkewTrivSqZeroExt.ringEquivTrivSqZeroExt` with `TrivSqZeroExt R M` when
     `σ = RingHom.id R`, right-skew-polynomial quotient presentation
     `PaperLib.SkewTrivSqZeroExt.oreOpQuotientEquiv` identifying
     `(OreExtension σ.toIntAlgHom 0)ᵐᵒᵖ ⧸ (op (X ^ 2)) ≃+* SkewTrivSqZeroExt σ R`, and a concrete
     nontrivial noncommutative and non-reversible witness over `ℤ × ℤ` twisted by coordinate swap.

## Main definitions

* `PaperLib.TrivSqZeroExt.fstRingHom`, `PaperLib.TrivSqZeroExt.inlRingHom`,
  `PaperLib.TrivSqZeroExt.ringEquivConstDiagTwo`, `PaperLib.TrivSqZeroExt.polynomialRingEquiv`:
  canonical noncommutative homomorphisms and matrix/polynomial ring equivalences for
  `TrivSqZeroExt R R`.
* `PaperLib.SkewTrivSqZeroExt`, `PaperLib.SkewTrivSqZeroExt.inl`,
  `PaperLib.SkewTrivSqZeroExt.inr`, `PaperLib.SkewTrivSqZeroExt.instNontrivialOfLeft`,
  `PaperLib.SkewTrivSqZeroExt.instNontrivialOfRight`,
  `PaperLib.SkewTrivSqZeroExt.instAddCommGroup`, `PaperLib.SkewTrivSqZeroExt.instRing`,
  `PaperLib.SkewTrivSqZeroExt.inlRingHom`, `PaperLib.SkewTrivSqZeroExt.fstRingHom`,
  `PaperLib.SkewTrivSqZeroExt.ringEquivTrivSqZeroExt`: skew trivial (Nagata) extension ring and
  its untwisted equivalence with `TrivSqZeroExt`.
* `PaperLib.SkewTrivSqZeroExt.ofOreOpRingHom`, `PaperLib.SkewTrivSqZeroExt.oreOpQuotientEquiv`:
  right-skew-polynomial quotient map and isomorphism via
  `(TauCeti.OreExtension σ.toIntAlgHom 0)ᵐᵒᵖ`.
* `PaperLib.SkewTrivSqZeroExt.swapIntProdRingHom`: coordinate-swap automorphism on `ℤ × ℤ`.

## Main results

* `PaperLib.TrivSqZeroExt.isIdempotentElem_iff_of_isIdempotentCentral`,
  `PaperLib.TrivSqZeroExt.isIdempotentCentral_iff`,
  `PaperLib.TrivSqZeroExt.idempotent_eq_zero_or_one_of_idempotent_eq_zero_or_one`: idempotent
  characterizations of `TrivSqZeroExt R R` over abelian and trivial-idempotent rings.
* `PaperLib.Polynomial.isReduced_of_isReduced`,
  `PaperLib.TrivSqZeroExt.mul_eq_zero_iff_of_isReduced`,
  `PaperLib.TrivSqZeroExt.isReversible_of_isReduced`,
  `PaperLib.TrivSqZeroExt.isArmendariz_of_isReduced`,
  `PaperLib.Matrix.isReversible_upperToeplitzSubring_of_isReduced`,
  `PaperLib.Polynomial.isReversible_quotient_X_pow_of_isReduced`: reduced-base reversibility and
  Armendariz theorems for `TrivSqZeroExt R R`, `V_n(R)`, and `R[X] ⧸ (X ^ n)`.
* `PaperLib.SkewTrivSqZeroExt.ofOreOpRingHom_surjective`,
  `PaperLib.SkewTrivSqZeroExt.ker_ofOreOpRingHom`: surjectivity and two-sided kernel of the
  opposite Ore-extension quotient map.
* `PaperLib.SkewTrivSqZeroExt.exists_mul_ne_mul_swapIntProd`,
  `PaperLib.SkewTrivSqZeroExt.not_isReversible_swapIntProd`: nontrivial noncommutativity and
  non-reversibility witness over `ℤ × ℤ`.

## References

* D. D. Anderson and M. Winders, *Idealization of a Module*, Journal of Commutative Algebra (2009),
  `doi:10.1216/jca-2009-1-1-3`.
* N. Jacobson, *Structure of Rings*, American Mathematical Society, Providence, RI, 1956.
* T. Y. Lam, *A First Course in Noncommutative Rings*, Springer, New York, 2001,
  `doi:10.1007/978-1-4419-8616-0`.

## Tags

trivial square-zero extension, skew trivial extension, Nagata extension, upper-Toeplitz matrix,
Armendariz ring, reversible ring, Ore extension
-/

public section

namespace PaperLib

open scoped _root_.Polynomial

/-! ### Part A: Noncommutative `TrivSqZeroExt R R` and Upper-Toeplitz Rings `V_n(R)` -/

namespace TrivSqZeroExt

open _root_.TrivSqZeroExt

section NoncommHom

variable {R : Type*} [Semiring R]

/-- The canonical projection `TrivSqZeroExt R R →+* R` sending `(r, m)` to `r`, valid over an
arbitrary (possibly noncommutative) semiring `R`. -/
@[expose] def fstRingHom : _root_.TrivSqZeroExt R R →+* R where
  toFun := fst; map_one' := fst_one; map_mul' := fst_mul; map_zero' := fst_zero; map_add' := fst_add

/-- Definitional characterization of `TrivSqZeroExt.fstRingHom`. -/
theorem fstRingHom_def : ⇑(fstRingHom (R := R)) = fst := rfl

@[simp, grind =] theorem fstRingHom_apply (x : _root_.TrivSqZeroExt R R) :
    fstRingHom x = x.fst := rfl

/-- The canonical projection `TrivSqZeroExt.fstRingHom` is surjective. -/
theorem fstRingHom_surjective : Function.Surjective (fstRingHom (R := R)) := fst_surjective

/-- The canonical inclusion `R →+* TrivSqZeroExt R R` sending `r` to `(r, 0)`, valid over an
arbitrary (possibly noncommutative) semiring `R`. -/
@[expose] def inlRingHom : R →+* _root_.TrivSqZeroExt R R := inlHom R R

/-- Definitional characterization of `TrivSqZeroExt.inlRingHom`. -/
theorem inlRingHom_def : ⇑(inlRingHom (R := R)) = inl := rfl

@[simp, grind =] theorem inlRingHom_apply (r : R) : inlRingHom r = inl r := rfl

/-- The canonical inclusion `TrivSqZeroExt.inlRingHom` is injective. -/
theorem inlRingHom_injective : Function.Injective (inlRingHom (R := R)) := inl_injective

@[simp, grind =] theorem fstRingHom_comp_inlRingHom :
    (fstRingHom (R := R)).comp inlRingHom = RingHom.id R := RingHom.ext fun _ ↦ rfl

private lemma snd_mul_self (x y : _root_.TrivSqZeroExt R R) :
    (x * y).snd = x.fst * y.snd + x.snd * y.fst := by
  rw [snd_mul, smul_eq_mul, op_smul_eq_mul]

private lemma inl_mul_inr_one (r : R) : (inl r : _root_.TrivSqZeroExt R R) * inr 1 = inr r := by
  ext
  · rw [fst_mul, fst_inl, fst_inr, fst_inr, mul_zero]
  · rw [snd_mul_self, fst_inl, snd_inr, snd_inl, fst_inr, mul_one, mul_zero, add_zero, snd_inr]

private lemma commute_inr_one (x : _root_.TrivSqZeroExt R R) : Commute x (inr (1 : R)) := by
  rw [Commute, SemiconjBy]; ext <;> simp

end NoncommHom

section MatrixAndPolyEquiv

/-- Canonical ring isomorphism identifying the trivial square-zero extension `TrivSqZeroExt R R`
with the constant-diagonal `2 × 2` upper-triangular matrix subring
`Matrix.constDiagUpperTriangularSubring 2 R`, sending `(r, m)` to `[[r, m], [0, r]]`. -/
@[expose] def ringEquivConstDiagTwo (R : Type*) [Ring R] :
    _root_.TrivSqZeroExt R R ≃+* _root_.Matrix.constDiagUpperTriangularSubring 2 R where
  toFun x :=
    ⟨_root_.Matrix.of fun i j ↦ if i = j then x.fst else if i = 0 then x.snd else 0, by
      rw [_root_.Matrix.mem_constDiagUpperTriangularSubring]
      refine ⟨fun i j hij ↦ ?_, fun i j ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> simp_all
      · fin_cases i <;> fin_cases j <;> simp⟩
  invFun A := (A.1 0 0, A.1 0 1)
  left_inv x := by ext <;> simp
  right_inv A := by
    ext i j
    have hmem := _root_.Matrix.mem_constDiagUpperTriangularSubring.mp A.2
    have h10 : A.1 1 0 = 0 := hmem.1 (by decide : (0 : Fin 2) < 1)
    have h00 : A.1 0 0 = A.1 1 1 := hmem.2 0 1
    fin_cases i <;> fin_cases j <;> simp [h10, h00]
  map_mul' x y := by
    ext i j
    change (_root_.Matrix.of fun a b : Fin 2 ↦
        if a = b then (x * y).fst else if a = 0 then (x * y).snd else 0) i j =
      ((_root_.Matrix.of fun a b : Fin 2 ↦
          if a = b then x.fst else if a = 0 then x.snd else 0) *
        (_root_.Matrix.of fun a b : Fin 2 ↦
          if a = b then y.fst else if a = 0 then y.snd else 0)) i j
    rw [_root_.Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- Definitional entry formula for `TrivSqZeroExt.ringEquivConstDiagTwo`. -/
theorem ringEquivConstDiagTwo_def (R : Type*) [Ring R] (x : _root_.TrivSqZeroExt R R) :
    (ringEquivConstDiagTwo R x : _root_.Matrix (Fin 2) (Fin 2) R) =
      _root_.Matrix.of fun i j ↦ if i = j then x.fst else if i = 0 then x.snd else 0 := rfl

@[simp, grind =]
theorem coe_ringEquivConstDiagTwo_apply {R : Type*} [Ring R] (x : _root_.TrivSqZeroExt R R)
    (i j : Fin 2) :
    (ringEquivConstDiagTwo R x : _root_.Matrix (Fin 2) (Fin 2) R) i j =
      if i = j then x.fst else if i = 0 then x.snd else 0 := rfl

@[simp, grind =]
theorem ringEquivConstDiagTwo_symm_apply {R : Type*} [Ring R]
    (A : _root_.Matrix.constDiagUpperTriangularSubring 2 R) :
    (ringEquivConstDiagTwo R).symm A = (A.1 0 0, A.1 0 1) := rfl

private lemma coeff_ofFinsupp_snd {R : Type*} [Semiring R]
    (p : (_root_.TrivSqZeroExt R R)[X]) (n : ℕ) :
    (AddMonoidAlgebra.ofCoeff (p.coeff.mapRange snd snd_zero) : R[X]).coeff n =
      (p.coeff n).snd := by
  rw [AddMonoidAlgebra.coeff_ofCoeff, Finsupp.mapRange_apply]

private lemma commute_C_inr_one {R : Type*} [Semiring R] (p : (_root_.TrivSqZeroExt R R)[X]) :
    Commute p (_root_.Polynomial.C (inr (1 : R))) := by
  rw [Commute, SemiconjBy]
  refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
  rw [_root_.Polynomial.coeff_mul_C, _root_.Polynomial.coeff_C_mul,
    (commute_inr_one (p.coeff n)).eq]

private lemma C_inr_one_mul_C_inr_one {R : Type*} [Semiring R] :
    (_root_.Polynomial.C (inr (1 : R)) : (_root_.TrivSqZeroExt R R)[X]) *
      _root_.Polynomial.C (inr 1) = 0 := by
  rw [← _root_.Polynomial.C_mul, inr_mul_inr, _root_.Polynomial.C_0]

/-- Canonical ring isomorphism `(TrivSqZeroExt R R)[X] ≃+* TrivSqZeroExt R[X] R[X]` over any
(possibly noncommutative) semiring `R`, splitting each polynomial into the polynomials formed by
its first and second coordinates. -/
@[expose] noncomputable def polynomialRingEquiv (R : Type*) [Semiring R] :
    (_root_.TrivSqZeroExt R R)[X] ≃+* _root_.TrivSqZeroExt R[X] R[X] :=
  RingEquiv.symm
    { toFun := fun q ↦
        q.fst.map inlRingHom + q.snd.map inlRingHom * _root_.Polynomial.C (inr 1)
      invFun := fun p ↦
        (p.map fstRingHom, .ofCoeff (p.coeff.mapRange snd snd_zero))
      left_inv := fun q ↦ by
        ext n
        · rw [fst_mk, _root_.Polynomial.coeff_map, _root_.Polynomial.coeff_add,
            _root_.Polynomial.coeff_map, _root_.Polynomial.coeff_mul_C,
            _root_.Polynomial.coeff_map, map_add, map_mul, fstRingHom_apply, inlRingHom_apply,
            fst_inl, fstRingHom_apply, inlRingHom_apply, fst_inl, fstRingHom_apply, fst_inr,
            mul_zero, add_zero]
        · rw [snd_mk, coeff_ofFinsupp_snd, _root_.Polynomial.coeff_add,
            _root_.Polynomial.coeff_map, _root_.Polynomial.coeff_mul_C,
            _root_.Polynomial.coeff_map, inlRingHom_apply, inlRingHom_apply, inl_mul_inr_one,
            snd_add, snd_inl, snd_inr, zero_add]
      right_inv := fun p ↦ by
        ext n
        · rw [_root_.Polynomial.coeff_add, _root_.Polynomial.coeff_map,
            _root_.Polynomial.coeff_mul_C, _root_.Polynomial.coeff_map, fst_mk, snd_mk,
            _root_.Polynomial.coeff_map, coeff_ofFinsupp_snd, inlRingHom_apply, inlRingHom_apply,
            fstRingHom_apply, inl_mul_inr_one, fst_add, fst_inl, fst_inr, add_zero]
        · rw [_root_.Polynomial.coeff_add, _root_.Polynomial.coeff_map,
            _root_.Polynomial.coeff_mul_C, _root_.Polynomial.coeff_map, fst_mk, snd_mk,
            _root_.Polynomial.coeff_map, coeff_ofFinsupp_snd, inlRingHom_apply, inlRingHom_apply,
            fstRingHom_apply, inl_mul_inr_one, snd_add, snd_inl, snd_inr, zero_add]
      map_mul' := fun q₁ q₂ ↦ by
        have hcomm :
            _root_.Polynomial.C (inr (1 : R)) * q₂.fst.map inlRingHom =
              q₂.fst.map inlRingHom * _root_.Polynomial.C (inr 1) :=
          (commute_C_inr_one (q₂.fst.map inlRingHom)).symm.eq
        have hsq :
            (q₁.snd.map inlRingHom * _root_.Polynomial.C (inr 1)) *
              (q₂.snd.map inlRingHom * _root_.Polynomial.C (inr 1)) = 0 := by
          calc
            (q₁.snd.map inlRingHom * _root_.Polynomial.C (inr 1)) *
                (q₂.snd.map inlRingHom * _root_.Polynomial.C (inr 1))
              = q₁.snd.map inlRingHom *
                  (_root_.Polynomial.C (inr 1) * q₂.snd.map inlRingHom) *
                  _root_.Polynomial.C (inr 1) := by
                simp only [mul_assoc]
            _ = q₁.snd.map inlRingHom * q₂.snd.map inlRingHom *
                  (_root_.Polynomial.C (inr 1) * _root_.Polynomial.C (inr 1)) := by
                rw [(commute_C_inr_one (q₂.snd.map inlRingHom)).symm.eq]
                simp only [mul_assoc]
            _ = 0 := by rw [C_inr_one_mul_C_inr_one, mul_zero]
        simp only [fst_mul, snd_mul_self, _root_.Polynomial.map_mul, _root_.Polynomial.map_add,
          add_mul, mul_add]
        rw [hsq, add_zero, mul_assoc (q₁.snd.map inlRingHom) (_root_.Polynomial.C (inr 1)), hcomm,
          ← mul_assoc (q₁.snd.map inlRingHom), mul_assoc (q₁.fst.map inlRingHom), add_assoc,
          add_comm (q₁.snd.map inlRingHom * q₂.fst.map inlRingHom * _root_.Polynomial.C (inr 1))]
      map_add' := fun q₁ q₂ ↦ by
        simp only [fst_add, snd_add, _root_.Polynomial.map_add, add_mul]
        abel }

/-- Definitional formula for `TrivSqZeroExt.polynomialRingEquiv`. -/
theorem polynomialRingEquiv_def {R : Type*} [Semiring R] (p : (_root_.TrivSqZeroExt R R)[X]) :
    polynomialRingEquiv R p =
      (p.map fstRingHom, .ofCoeff (p.coeff.mapRange snd snd_zero)) := rfl

@[simp, grind =] theorem fst_polynomialRingEquiv_coeff {R : Type*} [Semiring R]
    (p : (_root_.TrivSqZeroExt R R)[X]) (n : ℕ) :
    (polynomialRingEquiv R p).fst.coeff n = (p.coeff n).fst := by
  change (p.map fstRingHom).coeff n = (p.coeff n).fst
  rw [_root_.Polynomial.coeff_map, fstRingHom_apply]

@[simp, grind =] theorem snd_polynomialRingEquiv_coeff {R : Type*} [Semiring R]
    (p : (_root_.TrivSqZeroExt R R)[X]) (n : ℕ) :
    (polynomialRingEquiv R p).snd.coeff n = (p.coeff n).snd := coeff_ofFinsupp_snd p n

@[simp, grind =] theorem fst_coeff_polynomialRingEquiv_symm {R : Type*} [Semiring R]
    (q : _root_.TrivSqZeroExt R[X] R[X]) (n : ℕ) :
    (((polynomialRingEquiv R).symm q).coeff n).fst = q.fst.coeff n := by
  have h := fst_polynomialRingEquiv_coeff ((polynomialRingEquiv R).symm q) n
  simpa only [RingEquiv.apply_symm_apply] using h.symm

@[simp, grind =] theorem snd_coeff_polynomialRingEquiv_symm {R : Type*} [Semiring R]
    (q : _root_.TrivSqZeroExt R[X] R[X]) (n : ℕ) :
    (((polynomialRingEquiv R).symm q).coeff n).snd = q.snd.coeff n := by
  have h := snd_polynomialRingEquiv_coeff ((polynomialRingEquiv R).symm q) n
  simpa only [RingEquiv.apply_symm_apply] using h.symm

end MatrixAndPolyEquiv

/-! ### Idempotents of `TrivSqZeroExt R R` over Abelian Rings -/

section Idempotents

variable {R : Type*} [Ring R]

/-- Over an abelian (idempotent-central) ring `R`, an element `x : TrivSqZeroExt R R` is idempotent
if and only if `x.fst` is idempotent in `R` and `x.snd = 0`. -/
theorem isIdempotentElem_iff_of_isIdempotentCentral [Ring.IsIdempotentCentral R]
    {x : _root_.TrivSqZeroExt R R} :
    IsIdempotentElem x ↔ IsIdempotentElem x.fst ∧ x.snd = 0 := by
  refine ⟨fun hx ↦ ?_, fun ⟨he, h0⟩ ↦ ?_⟩
  · have he : IsIdempotentElem x.fst := congrArg fst hx.eq
    have hs : x.fst * x.snd + x.snd * x.fst = x.snd := by
      simpa only [snd_mul_self] using congrArg snd hx.eq
    have hcomm : x.fst * x.snd = x.snd * x.fst :=
      (Ring.IsIdempotentCentral.commute_of_isIdempotentElem he x.snd).eq
    let u : R := x.fst + x.fst - 1
    have hu_snd : u * x.snd = 0 := by
      calc u * x.snd = x.fst * x.snd + x.fst * x.snd - x.snd := by
            simp only [u, sub_mul, add_mul, one_mul]
        _ = x.fst * x.snd + x.snd * x.fst - x.snd := by rw [hcomm]
        _ = 0 := by rw [hs, sub_self]
    have hu_sq : u * u = 1 := by
      have h1 : (x.fst + x.fst) * (x.fst + x.fst) = x.fst + x.fst + (x.fst + x.fst) := by
        rw [add_mul, mul_add, he.eq]
      calc u * u = (x.fst + x.fst) * (x.fst + x.fst) - (x.fst + x.fst) - (x.fst + x.fst) + 1 := by
            simp only [u, sub_mul, mul_sub, mul_one, one_mul]
            abel
        _ = 1 := by rw [h1]; abel
    refine ⟨he, ?_⟩
    calc x.snd = 1 * x.snd := (one_mul _).symm
      _ = (u * u) * x.snd := by rw [hu_sq]
      _ = u * (u * x.snd) := mul_assoc _ _ _
      _ = 0 := by rw [hu_snd, mul_zero]
  · rw [IsIdempotentElem]
    ext
    · rw [fst_mul, he.eq]
    · rw [snd_mul_self, h0, mul_zero, zero_mul, add_zero]

/-- `TrivSqZeroExt R R` is abelian (idempotent-central) if and only if `R` is abelian. -/
theorem isIdempotentCentral_iff :
    Ring.IsIdempotentCentral (_root_.TrivSqZeroExt R R) ↔ Ring.IsIdempotentCentral R := by
  refine ⟨fun h ↦ ⟨fun {e} he ↦ Subsemiring.mem_center_iff.mpr fun r ↦ ?_⟩,
    fun h ↦ ⟨fun {x} hx ↦ Subsemiring.mem_center_iff.mpr fun y ↦ ?_⟩⟩
  · have hinl : IsIdempotentElem (inl e : _root_.TrivSqZeroExt R R) := by
      rw [IsIdempotentElem, ← inl_mul, he.eq]
    have hcomm :=
      Subsemiring.mem_center_iff.mp (h.mem_center_of_isIdempotentElem hinl) (inl r)
    simpa only [fst_mul, fst_inl] using congrArg fst hcomm
  · have : Ring.IsIdempotentCentral R := h
    obtain ⟨he, h0⟩ := isIdempotentElem_iff_of_isIdempotentCentral.mp hx
    ext
    · rw [fst_mul, fst_mul]
      exact (Ring.IsIdempotentCentral.commute_of_isIdempotentElem he y.fst).symm.eq
    · rw [snd_mul_self, snd_mul_self, h0, mul_zero, zero_mul, zero_add, add_zero]
      exact (Ring.IsIdempotentCentral.commute_of_isIdempotentElem he y.snd).symm.eq

/-- If `0` and `1` are the only idempotents of a ring `R`, then `0` and `1` are also the only
idempotents of `TrivSqZeroExt R R`. -/
theorem idempotent_eq_zero_or_one_of_idempotent_eq_zero_or_one
    (h : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) :
    ∀ x : _root_.TrivSqZeroExt R R, IsIdempotentElem x → x = 0 ∨ x = 1 := by
  intro x hx
  have he : IsIdempotentElem x.fst := congrArg fst hx.eq
  have hs : x.fst * x.snd + x.snd * x.fst = x.snd := by
    simpa only [snd_mul_self] using congrArg snd hx.eq
  rcases h x.fst he with h0 | h1
  · left
    rw [h0, zero_mul, mul_zero, add_zero] at hs
    exact _root_.TrivSqZeroExt.ext h0 hs.symm
  · right
    rw [h1, one_mul, mul_one] at hs
    exact _root_.TrivSqZeroExt.ext h1 (add_eq_right.mp hs)

end Idempotents

end TrivSqZeroExt

/-! ### Reversibility and Armendariz Property Over Reduced Base Rings -/

section ReducedTransfer

/-- Over any reduced (possibly noncommutative) semiring `R`, the polynomial semiring `R[X]` is
reduced. -/
theorem Polynomial.isReduced_of_isReduced {R : Type*} [Semiring R] [IsReduced R] :
    IsReduced R[X] := by
  rw [isReduced_iff_pow_one_lt 2 one_lt_two]
  intro f hf
  rw [sq] at hf
  ext n
  rw [_root_.Polynomial.coeff_zero]
  exact IsReduced.eq_zero _ ⟨2, by rw [sq]; exact Ring.IsArmendariz.coeff_mul_eq_zero hf n n⟩

namespace TrivSqZeroExt

open _root_.TrivSqZeroExt

/-- Over a reduced semiring `R`, a product `x * y` vanishes in `TrivSqZeroExt R R` if and only if
`x.fst * y.fst = 0`, `x.fst * y.snd = 0`, and `x.snd * y.fst = 0`. -/
theorem mul_eq_zero_iff_of_isReduced {R : Type*} [Semiring R] [IsReduced R]
    {x y : _root_.TrivSqZeroExt R R} :
    x * y = 0 ↔ x.fst * y.fst = 0 ∧ x.fst * y.snd = 0 ∧ x.snd * y.fst = 0 := by
  refine ⟨fun hxy ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  · have h1 : x.fst * y.fst = 0 := by
      simpa only [fst_mul, fst_zero] using congrArg fst hxy
    have hs : x.fst * y.snd + x.snd * y.fst = 0 := by
      simpa only [snd_mul_self, snd_zero] using congrArg snd hxy
    have hca : y.fst * x.fst = 0 := Ring.IsReversible.mul_zero_comm h1
    have hada : x.fst * y.snd * x.fst = 0 := by
      have hmul : (x.fst * y.snd + x.snd * y.fst) * x.fst = 0 := by rw [hs, zero_mul]
      rw [add_mul, mul_assoc x.snd, hca, mul_zero, add_zero] at hmul
      exact hmul
    have h2 : x.fst * y.snd = 0 :=
      IsReduced.eq_zero _ ⟨2, by rw [sq, ← mul_assoc, hada, zero_mul]⟩
    have h3 : x.snd * y.fst = 0 := by simpa only [h2, zero_add] using hs
    exact ⟨h1, h2, h3⟩
  · ext
    · rw [fst_mul, fst_zero, h1]
    · rw [snd_mul_self, snd_zero, h2, h3, add_zero]

/-- For every reduced (possibly noncommutative) semiring `R`, the trivial square-zero extension
`TrivSqZeroExt R R` is reversible. -/
theorem isReversible_of_isReduced {R : Type*} [Semiring R] [IsReduced R] :
    Ring.IsReversible (_root_.TrivSqZeroExt R R) where
  mul_zero_comm {x y} hxy := by
    obtain ⟨h1, h2, h3⟩ := mul_eq_zero_iff_of_isReduced.mp hxy
    exact mul_eq_zero_iff_of_isReduced.mpr
      ⟨Ring.IsReversible.mul_zero_comm h1,
       Ring.IsReversible.mul_zero_comm h3,
       Ring.IsReversible.mul_zero_comm h2⟩

/-- For every reduced (possibly noncommutative) semiring `R`, the trivial square-zero extension
`TrivSqZeroExt R R` is Armendariz. -/
theorem isArmendariz_of_isReduced {R : Type*} [Semiring R] [IsReduced R] :
    Ring.IsArmendariz (_root_.TrivSqZeroExt R R) where
  coeff_mul_eq_zero {f g} hfg i j := by
    have : IsReduced R[X] := Polynomial.isReduced_of_isReduced
    let e := polynomialRingEquiv R
    have hefg : e f * e g = 0 := by rw [← map_mul, hfg, map_zero]
    obtain ⟨hAB, hAV, hUB⟩ := mul_eq_zero_iff_of_isReduced.mp hefg
    refine mul_eq_zero_iff_of_isReduced.mpr ⟨?_, ?_, ?_⟩
    · simpa only [e, fst_polynomialRingEquiv_coeff] using
        Ring.IsArmendariz.coeff_mul_eq_zero hAB i j
    · simpa only [e, fst_polynomialRingEquiv_coeff, snd_polynomialRingEquiv_coeff] using
        Ring.IsArmendariz.coeff_mul_eq_zero hAV i j
    · simpa only [e, fst_polynomialRingEquiv_coeff, snd_polynomialRingEquiv_coeff] using
        Ring.IsArmendariz.coeff_mul_eq_zero hUB i j

end TrivSqZeroExt

private lemma coeff_mul_eq_zero_of_forall_lt_of_isReduced {R : Type*} [Semiring R] [IsReduced R]
    {f g : R[X]} {n : ℕ} (h : ∀ k < n, (f * g).coeff k = 0) :
    ∀ i j : ℕ, i + j < n → f.coeff i * g.coeff j = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ihi =>
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ihj =>
      intro hij
      have hcoeff : ∑ x ∈ Finset.antidiagonal (i + j), f.coeff x.1 * g.coeff x.2 = 0 := by
        simpa only [_root_.Polynomial.coeff_mul] using h (i + j) hij
      have hmul :
          (∑ x ∈ Finset.antidiagonal (i + j), f.coeff x.1 * g.coeff x.2) * f.coeff i = 0 := by
        rw [hcoeff, zero_mul]
      rw [Finset.sum_mul, Finset.sum_eq_single (i, j)] at hmul
      · exact IsReduced.eq_zero _ ⟨2, by rw [sq, ← mul_assoc, hmul, zero_mul]⟩
      · intro x hx hne
        have hsum : x.1 + x.2 = i + j := Finset.mem_antidiagonal.mp hx
        rcases lt_trichotomy x.1 i with hlt | heq | hgt
        · rw [ihi x.1 hlt x.2 (by omega), zero_mul]
        · exfalso; apply hne; ext <;> omega
        · have hba : g.coeff x.2 * f.coeff i = 0 :=
            Ring.IsReversible.mul_zero_comm (ihj x.2 (by omega) (by omega))
          rw [mul_assoc, hba, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_antidiagonal.mpr (rfl : (i, j).1 + (i, j).2 = i + j)) hmem

/-- For every reduced ring `R` and every `n : ℕ`, the upper-Toeplitz matrix subring
`Matrix.upperToeplitzSubring n R` is reversible. -/
theorem Matrix.isReversible_upperToeplitzSubring_of_isReduced {R : Type*} [Ring R] [IsReduced R]
    (n : ℕ) : Ring.IsReversible (_root_.Matrix.upperToeplitzSubring n R) where
  mul_zero_comm {A B} hAB := by
    obtain ⟨f, rfl⟩ := _root_.Matrix.polyToUpperToeplitzRingHom_surjective n R A
    obtain ⟨g, rfl⟩ := _root_.Matrix.polyToUpperToeplitzRingHom_surjective n R B
    have hfg : ∀ k < n, (f * g).coeff k = 0 := fun k hk ↦ by
      have hle : (⟨0, Nat.zero_lt_of_lt hk⟩ : Fin n) ≤ ⟨k, hk⟩ :=
        Fin.mk_le_mk.mpr (Nat.zero_le k)
      have h0 :
          (_root_.Matrix.polyToUpperToeplitzRingHom n R (f * g) :
              _root_.Matrix (Fin n) (Fin n) R)
            ⟨0, Nat.zero_lt_of_lt hk⟩ ⟨k, hk⟩ = 0 := by
        rw [map_mul, hAB]
        rfl
      simpa only [_root_.Matrix.polyToUpperToeplitzRingHom_apply, hle, ↓reduceIte,
        Nat.sub_zero] using h0
    have hij : ∀ i j : ℕ, i + j < n → f.coeff i * g.coeff j = 0 :=
      coeff_mul_eq_zero_of_forall_lt_of_isReduced hfg
    rw [← map_mul]
    ext i j
    change
      (_root_.Matrix.polyToUpperToeplitzRingHom n R (g * f) :
          _root_.Matrix (Fin n) (Fin n) R) i j = 0
    rw [_root_.Matrix.polyToUpperToeplitzRingHom_apply]
    split_ifs with hle
    · rw [_root_.Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hxsum : x.1 + x.2 = j.1 - i.1 := Finset.mem_antidiagonal.mp hx
      have hlt : x.2 + x.1 < n := by have := j.isLt; omega
      exact Ring.IsReversible.mul_zero_comm (hij x.2 x.1 hlt)
    · rfl

/-- For every reduced ring `R` and every `n : ℕ`, the truncated polynomial quotient ring
`R[X] ⧸ TwoSidedIdeal.span {X ^ n}` is reversible. -/
theorem Polynomial.isReversible_quotient_X_pow_of_isReduced {R : Type*} [Ring R] [IsReduced R]
    (n : ℕ) :
    Ring.IsReversible
      (R[X] ⧸ TwoSidedIdeal.span ({_root_.Polynomial.X ^ n} : Set R[X])) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have := _root_.Polynomial.subsingleton_quotient_span_X_pow_zero R
    exact ⟨fun {_ _} _ ↦ Subsingleton.elim _ _⟩
  · have : NeZero n := ⟨hn⟩
    exact (_root_.Matrix.upperToeplitzQuotientEquiv n R).isReversible_iff.mp
      (Matrix.isReversible_upperToeplitzSubring_of_isReduced n)

end ReducedTransfer

/-! ### Part B: Skew Trivial (Nagata) Extensions `SkewTrivSqZeroExt σ M` -/

/-- The skew trivial (Nagata) square-zero extension of a commutative ring `R` by an `R`-module `M`
twisted by a ring endomorphism `σ : R →+* R`, with multiplication
`(r₁, m₁) * (r₂, m₂) = (r₁ * r₂, σ r₁ • m₂ + r₂ • m₁)`. -/
@[ext]
structure SkewTrivSqZeroExt {R : Type*} [CommRing R] (σ : R →+* R) (M : Type*) where
  /-- The base ring coordinate of an element of `SkewTrivSqZeroExt σ M`. -/
  fst : R
  /-- The square-zero module coordinate of an element of `SkewTrivSqZeroExt σ M`. -/
  snd : M

namespace SkewTrivSqZeroExt

section Basic

variable {R : Type*} [CommRing R] {σ : R →+* R} {M : Type*}

/-- Canonical base-ring inclusion `R → SkewTrivSqZeroExt σ M`, sending `r` to `(r, 0)`. -/
@[expose] def inl [Zero M] (r : R) : SkewTrivSqZeroExt σ M := ⟨r, 0⟩

/-- Canonical module inclusion `M → SkewTrivSqZeroExt σ M`, sending `m` to `(0, m)`. -/
@[expose] def inr (m : M) : SkewTrivSqZeroExt σ M := ⟨0, m⟩

@[simp, grind =] theorem fst_inl [Zero M] (r : R) : (inl (σ := σ) (M := M) r).fst = r := rfl

@[simp, grind =] theorem snd_inl [Zero M] (r : R) : (inl (σ := σ) (M := M) r).snd = 0 := rfl

@[simp, grind =] theorem fst_inr (m : M) : (inr (σ := σ) m).fst = 0 := rfl

@[simp, grind =] theorem snd_inr (m : M) : (inr (σ := σ) m).snd = m := rfl

/-- The canonical base-ring inclusion `SkewTrivSqZeroExt.inl` is injective. -/
theorem inl_injective [Zero M] : Function.Injective (inl (σ := σ) (M := M)) :=
  fun _ _ h ↦ congrArg fst h

/-- The canonical module inclusion `SkewTrivSqZeroExt.inr` is injective. -/
theorem inr_injective : Function.Injective (inr (σ := σ) (M := M)) :=
  fun _ _ h ↦ congrArg snd h

/-- `SkewTrivSqZeroExt σ M` is nontrivial whenever `R` is nontrivial and `M` is nonempty. -/
@[expose] instance instNontrivialOfLeft [Nontrivial R] [Nonempty M] :
    Nontrivial (SkewTrivSqZeroExt σ M) := by
  obtain ⟨r₁, r₂, hne⟩ := exists_pair_ne R
  obtain ⟨m⟩ := ‹Nonempty M›
  exact ⟨⟨⟨r₁, m⟩, ⟨r₂, m⟩, fun h ↦ hne (congrArg fst h)⟩⟩

/-- `SkewTrivSqZeroExt σ M` is nontrivial whenever `M` is nontrivial. -/
@[expose] instance instNontrivialOfRight [Nontrivial M] : Nontrivial (SkewTrivSqZeroExt σ M) := by
  obtain ⟨m₁, m₂, hne⟩ := exists_pair_ne M
  exact ⟨⟨inr m₁, inr m₂, fun h ↦ hne (congrArg snd h)⟩⟩

end Basic

section Additive

variable {R : Type*} [CommRing R] {σ : R →+* R} {M : Type*} [AddCommGroup M]

/-- Coordinatewise additive commutative group structure on `SkewTrivSqZeroExt σ M`. -/
instance instAddCommGroup : AddCommGroup (SkewTrivSqZeroExt σ M) where
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  zero := ⟨0, 0⟩
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul z x := ⟨z • x.fst, z • x.snd⟩
  add_assoc _ _ _ := SkewTrivSqZeroExt.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := SkewTrivSqZeroExt.ext (zero_add _) (zero_add _)
  add_zero _ := SkewTrivSqZeroExt.ext (add_zero _) (add_zero _)
  add_comm _ _ := SkewTrivSqZeroExt.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := SkewTrivSqZeroExt.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  neg_add_cancel _ := SkewTrivSqZeroExt.ext (neg_add_cancel _) (neg_add_cancel _)
  nsmul_zero _ := SkewTrivSqZeroExt.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := SkewTrivSqZeroExt.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := SkewTrivSqZeroExt.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := SkewTrivSqZeroExt.ext (SubNegMonoid.zsmul_succ' _ _)
    (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := SkewTrivSqZeroExt.ext (SubNegMonoid.zsmul_neg' _ _)
    (SubNegMonoid.zsmul_neg' _ _)

@[simp, grind =] theorem fst_zero : (0 : SkewTrivSqZeroExt σ M).fst = 0 := rfl

@[simp, grind =] theorem snd_zero : (0 : SkewTrivSqZeroExt σ M).snd = 0 := rfl

@[simp, grind =] theorem fst_add (x y : SkewTrivSqZeroExt σ M) : (x + y).fst = x.fst + y.fst := rfl

@[simp, grind =] theorem snd_add (x y : SkewTrivSqZeroExt σ M) : (x + y).snd = x.snd + y.snd := rfl

@[simp, grind =] theorem fst_neg (x : SkewTrivSqZeroExt σ M) : (-x).fst = -x.fst := rfl

@[simp, grind =] theorem snd_neg (x : SkewTrivSqZeroExt σ M) : (-x).snd = -x.snd := rfl

@[simp, grind =] theorem fst_sub (x y : SkewTrivSqZeroExt σ M) : (x - y).fst = x.fst - y.fst := rfl

@[simp, grind =] theorem snd_sub (x y : SkewTrivSqZeroExt σ M) : (x - y).snd = x.snd - y.snd := rfl

@[simp, grind =] theorem inl_zero : (inl 0 : SkewTrivSqZeroExt σ M) = 0 := rfl

@[simp, grind =] theorem inr_zero : (inr 0 : SkewTrivSqZeroExt σ M) = 0 := rfl

@[simp, grind =] theorem inl_add (r₁ r₂ : R) :
    (inl (r₁ + r₂) : SkewTrivSqZeroExt σ M) = inl r₁ + inl r₂ :=
  SkewTrivSqZeroExt.ext rfl (add_zero 0).symm

@[simp, grind =] theorem inr_add (m₁ m₂ : M) :
    (inr (m₁ + m₂) : SkewTrivSqZeroExt σ M) = inr m₁ + inr m₂ :=
  SkewTrivSqZeroExt.ext (add_zero 0).symm rfl

@[simp, grind =] theorem inl_fst_add_inr_snd_eq (x : SkewTrivSqZeroExt σ M) :
    inl x.fst + inr x.snd = x := SkewTrivSqZeroExt.ext (add_zero x.fst) (zero_add x.snd)

end Additive

section RingStructure

variable {R : Type*} [CommRing R] {σ : R →+* R} {M : Type*} [AddCommGroup M] [Module R M]

/-- Canonical associative unital ring structure on the skew trivial extension
`SkewTrivSqZeroExt σ M`, with `1 = ⟨1, 0⟩` and
`x * y = ⟨x.fst * y.fst, σ x.fst • y.snd + y.fst • x.snd⟩`. -/
instance instRing : Ring (SkewTrivSqZeroExt σ M) where
  one := ⟨1, 0⟩
  mul x y := ⟨x.fst * y.fst, σ x.fst • y.snd + y.fst • x.snd⟩
  natCast n := ⟨n, 0⟩
  intCast z := ⟨z, 0⟩
  mul_assoc x y z := by
    refine SkewTrivSqZeroExt.ext (mul_assoc x.fst y.fst z.fst) ?_
    change σ (x.fst * y.fst) • z.snd + z.fst • (σ x.fst • y.snd + y.fst • x.snd) =
      σ x.fst • (σ y.fst • z.snd + z.fst • y.snd) + (y.fst * z.fst) • x.snd
    rw [map_mul, mul_smul, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      mul_comm z.fst (σ x.fst), mul_comm z.fst y.fst, add_assoc]
  one_mul x := by
    refine SkewTrivSqZeroExt.ext (one_mul x.fst) ?_
    change σ 1 • x.snd + x.fst • (0 : M) = x.snd
    rw [map_one, one_smul, smul_zero, add_zero]
  mul_one x := by
    refine SkewTrivSqZeroExt.ext (mul_one x.fst) ?_
    change σ x.fst • (0 : M) + (1 : R) • x.snd = x.snd
    rw [smul_zero, one_smul, zero_add]
  zero_mul x := by
    refine SkewTrivSqZeroExt.ext (zero_mul x.fst) ?_
    change σ 0 • x.snd + x.fst • (0 : M) = 0
    rw [map_zero, zero_smul, smul_zero, add_zero]
  mul_zero x := by
    refine SkewTrivSqZeroExt.ext (mul_zero x.fst) ?_
    change σ x.fst • (0 : M) + (0 : R) • x.snd = 0
    rw [smul_zero, zero_smul, add_zero]
  left_distrib x y z := by
    refine SkewTrivSqZeroExt.ext (mul_add x.fst y.fst z.fst) ?_
    change σ x.fst • (y.snd + z.snd) + (y.fst + z.fst) • x.snd =
      (σ x.fst • y.snd + y.fst • x.snd) + (σ x.fst • z.snd + z.fst • x.snd)
    rw [smul_add, add_smul, add_add_add_comm]
  right_distrib x y z := by
    refine SkewTrivSqZeroExt.ext (add_mul x.fst y.fst z.fst) ?_
    change σ (x.fst + y.fst) • z.snd + z.fst • (x.snd + y.snd) =
      (σ x.fst • z.snd + z.fst • x.snd) + (σ y.fst • z.snd + z.fst • y.snd)
    rw [map_add, add_smul, smul_add, add_add_add_comm]
  natCast_zero := SkewTrivSqZeroExt.ext Nat.cast_zero rfl
  natCast_succ n := SkewTrivSqZeroExt.ext (Nat.cast_succ n) (add_zero 0).symm
  intCast_ofNat n := SkewTrivSqZeroExt.ext (Int.cast_natCast n) rfl
  intCast_negSucc n := SkewTrivSqZeroExt.ext (Int.cast_negSucc n) neg_zero.symm

@[simp, grind =] theorem fst_one : (1 : SkewTrivSqZeroExt σ M).fst = 1 := rfl

@[simp, grind =] theorem snd_one : (1 : SkewTrivSqZeroExt σ M).snd = 0 := rfl

@[simp, grind =] theorem fst_mul (x y : SkewTrivSqZeroExt σ M) : (x * y).fst = x.fst * y.fst := rfl

@[simp, grind =] theorem snd_mul (x y : SkewTrivSqZeroExt σ M) :
    (x * y).snd = σ x.fst • y.snd + y.fst • x.snd := rfl

@[simp, grind =] theorem fst_natCast (n : ℕ) : (n : SkewTrivSqZeroExt σ M).fst = n := rfl

@[simp, grind =] theorem snd_natCast (n : ℕ) : (n : SkewTrivSqZeroExt σ M).snd = 0 := rfl

@[simp, grind =] theorem fst_intCast (z : ℤ) : (z : SkewTrivSqZeroExt σ M).fst = z := rfl

@[simp, grind =] theorem snd_intCast (z : ℤ) : (z : SkewTrivSqZeroExt σ M).snd = 0 := rfl

@[simp, grind =] theorem inl_one : (inl 1 : SkewTrivSqZeroExt σ M) = 1 := rfl

@[simp, grind =] theorem inl_mul (r₁ r₂ : R) :
    (inl (r₁ * r₂) : SkewTrivSqZeroExt σ M) = inl r₁ * inl r₂ := by ext <;> simp

@[simp, grind =] theorem inr_mul_inr (m₁ m₂ : M) :
    (inr m₁ * inr m₂ : SkewTrivSqZeroExt σ M) = 0 := by ext <;> simp

@[simp, grind =] theorem inl_mul_inr (r : R) (m : M) :
    (inl r * inr m : SkewTrivSqZeroExt σ M) = inr (σ r • m) := by ext <;> simp

@[simp, grind =] theorem inr_mul_inl (m : M) (r : R) :
    (inr m * inl r : SkewTrivSqZeroExt σ M) = inr (r • m) := by ext <;> simp

variable (σ M) in
/-- Canonical ring inclusion `R →+* SkewTrivSqZeroExt σ M` sending `r` to `inl r`. -/
@[expose] def inlRingHom : R →+* SkewTrivSqZeroExt σ M where
  toFun := inl; map_one' := inl_one; map_mul' := inl_mul; map_zero' := inl_zero; map_add' := inl_add

variable (σ M) in
/-- Definitional characterization of `SkewTrivSqZeroExt.inlRingHom`. -/
theorem inlRingHom_def : ⇑(inlRingHom σ M) = inl := rfl

@[simp, grind =] theorem inlRingHom_apply (r : R) : inlRingHom σ M r = inl r := rfl

variable (σ M) in
/-- Canonical ring projection `SkewTrivSqZeroExt σ M →+* R` sending `x` to `x.fst`. -/
@[expose] def fstRingHom : SkewTrivSqZeroExt σ M →+* R where
  toFun := fst; map_one' := fst_one; map_mul' := fst_mul; map_zero' := fst_zero; map_add' := fst_add

variable (σ M) in
/-- Definitional characterization of `SkewTrivSqZeroExt.fstRingHom`. -/
theorem fstRingHom_def : ⇑(fstRingHom σ M) = fst := rfl

@[simp, grind =] theorem fstRingHom_apply (x : SkewTrivSqZeroExt σ M) :
    fstRingHom σ M x = x.fst := rfl

@[simp, grind =] theorem fstRingHom_comp_inlRingHom :
    (fstRingHom σ M).comp (inlRingHom σ M) = RingHom.id R := RingHom.ext fun _ ↦ rfl

end RingStructure

section UntwistedEquiv

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
  [IsCentralScalar R M]

variable (R M) in
/-- When `σ = RingHom.id R`, the skew trivial extension `SkewTrivSqZeroExt (RingHom.id R) M` is
canonically ring-isomorphic to `TrivSqZeroExt R M`. -/
@[expose] def ringEquivTrivSqZeroExt :
    SkewTrivSqZeroExt (RingHom.id R) M ≃+* _root_.TrivSqZeroExt R M where
  toFun x := (x.fst, x.snd)
  invFun y := ⟨y.fst, y.snd⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by
    apply _root_.TrivSqZeroExt.ext
    · rfl
    · change (x * y).snd = x.fst • y.snd + MulOpposite.op y.fst • x.snd
      rw [snd_mul, RingHom.id_apply, op_smul_eq_smul]
  map_add' _ _ := rfl

variable (R M) in
/-- Definitional formula for `SkewTrivSqZeroExt.ringEquivTrivSqZeroExt`. -/
theorem ringEquivTrivSqZeroExt_def (x : SkewTrivSqZeroExt (RingHom.id R) M) :
    ringEquivTrivSqZeroExt R M x = (x.fst, x.snd) := rfl

@[simp, grind =] theorem fst_ringEquivTrivSqZeroExt_apply (x : SkewTrivSqZeroExt (RingHom.id R) M) :
    (ringEquivTrivSqZeroExt R M x).fst = x.fst := rfl

@[simp, grind =] theorem snd_ringEquivTrivSqZeroExt_apply (x : SkewTrivSqZeroExt (RingHom.id R) M) :
    (ringEquivTrivSqZeroExt R M x).snd = x.snd := rfl

@[simp, grind =] theorem fst_ringEquivTrivSqZeroExt_symm_apply
    (y : _root_.TrivSqZeroExt R M) :
    ((ringEquivTrivSqZeroExt R M).symm y).fst = y.fst := rfl

@[simp, grind =] theorem snd_ringEquivTrivSqZeroExt_symm_apply
    (y : _root_.TrivSqZeroExt R M) :
    ((ringEquivTrivSqZeroExt R M).symm y).snd = y.snd := rfl

end UntwistedEquiv

/-! ### Right-Skew-Polynomial Quotient Presentation -/

section OreQuotient

open TauCeti (OreExtension SigmaDerivation)

variable {R : Type*} [CommRing R] (σ : R →+* R)

private def inlOpRingHom : R →+* (SkewTrivSqZeroExt σ R)ᵐᵒᵖ where
  toFun r := MulOpposite.op (inl r)
  map_one' := rfl
  map_mul' a b := by rw [mul_comm a b, inl_mul, MulOpposite.op_mul]
  map_zero' := rfl
  map_add' a b := by rw [inl_add, MulOpposite.op_add]

private noncomputable def oreToSkewOp :
    OreExtension σ.toIntAlgHom (0 : SigmaDerivation σ.toIntAlgHom) →+*
      (SkewTrivSqZeroExt σ R)ᵐᵒᵖ :=
  OreExtension.lift (inlOpRingHom σ) (MulOpposite.op (inr (1 : R))) fun a ↦ by
    change MulOpposite.op (inr (1 : R)) * MulOpposite.op (inl a) =
      MulOpposite.op (inl (σ a)) * MulOpposite.op (inr (1 : R)) +
        MulOpposite.op (inl (0 : R))
    rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, inl_zero, MulOpposite.op_zero, add_zero,
      inl_mul_inr, inr_mul_inl]

private lemma inr_one_pow_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    (inr (1 : R) : SkewTrivSqZeroExt σ R) ^ n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [pow_add, sq, inr_mul_inr, mul_zero]

private lemma unop_oreToSkewOp
    (p : OreExtension σ.toIntAlgHom (0 : SigmaDerivation σ.toIntAlgHom)) :
    MulOpposite.unop (oreToSkewOp σ p) = ⟨p.coeff 0, p.coeff 1⟩ := by
  induction p using OreExtension.induction_on with
  | zero =>
    rw [map_zero, MulOpposite.unop_zero]
    ext <;> simp
  | add n a p _ _ ih =>
    rw [map_add, MulOpposite.unop_add, ih]
    have hmon : MulOpposite.unop (oreToSkewOp σ (OreExtension.monomial n a)) =
        ⟨(OreExtension.monomial (σ := σ.toIntAlgHom)
          (δ := (0 : SigmaDerivation σ.toIntAlgHom)) n a).coeff 0,
         (OreExtension.monomial (σ := σ.toIntAlgHom)
          (δ := (0 : SigmaDerivation σ.toIntAlgHom)) n a).coeff 1⟩ := by
      rw [oreToSkewOp, OreExtension.lift_apply, OreExtension.eval₂_monomial]
      change MulOpposite.unop (MulOpposite.op (inl a) * (MulOpposite.op (inr (1 : R))) ^ n) = _
      rw [← MulOpposite.op_pow, ← MulOpposite.op_mul, MulOpposite.unop_op]
      match n with
      | 0 => rw [pow_zero, one_mul]; ext <;> simp
      | 1 => rw [pow_one, inr_mul_inl, smul_eq_mul, mul_one]; ext <;> simp
      | k + 2 => rw [inr_one_pow_eq_zero σ (Nat.le_add_left 2 k), zero_mul]; ext <;> simp
    rw [hmon]
    ext <;> simp

/-- Canonical surjective ring homomorphism from the opposite Ore extension
`(TauCeti.OreExtension σ.toIntAlgHom 0)ᵐᵒᵖ` onto `SkewTrivSqZeroExt σ R`, sending
`MulOpposite.op p` to `⟨p.coeff 0, p.coeff 1⟩`. -/
@[expose] noncomputable def ofOreOpRingHom :
    (OreExtension σ.toIntAlgHom (0 : SigmaDerivation σ.toIntAlgHom))ᵐᵒᵖ →+*
      SkewTrivSqZeroExt σ R where
  toFun y := ⟨(MulOpposite.unop y).coeff 0, (MulOpposite.unop y).coeff 1⟩
  map_one' := by rw [← unop_oreToSkewOp σ, MulOpposite.unop_one, map_one, MulOpposite.unop_one]
  map_mul' x y := by
    rw [← unop_oreToSkewOp σ, ← unop_oreToSkewOp σ, ← unop_oreToSkewOp σ,
      MulOpposite.unop_mul, map_mul, MulOpposite.unop_mul]
  map_zero' := by rw [← unop_oreToSkewOp σ, MulOpposite.unop_zero, map_zero, MulOpposite.unop_zero]
  map_add' x y := by
    rw [← unop_oreToSkewOp σ, ← unop_oreToSkewOp σ, ← unop_oreToSkewOp σ,
      MulOpposite.unop_add, map_add, MulOpposite.unop_add]

/-- Definitional formula for `SkewTrivSqZeroExt.ofOreOpRingHom`. -/
theorem ofOreOpRingHom_def
    (y : (OreExtension σ.toIntAlgHom (0 : SigmaDerivation σ.toIntAlgHom))ᵐᵒᵖ) :
    ofOreOpRingHom σ y = ⟨(MulOpposite.unop y).coeff 0, (MulOpposite.unop y).coeff 1⟩ := rfl

@[simp, grind =]
theorem ofOreOpRingHom_apply
    (p : OreExtension σ.toIntAlgHom (0 : SigmaDerivation σ.toIntAlgHom)) :
    ofOreOpRingHom σ (MulOpposite.op p) = ⟨p.coeff 0, p.coeff 1⟩ := rfl

/-- The homomorphism `SkewTrivSqZeroExt.ofOreOpRingHom σ` is surjective. -/
theorem ofOreOpRingHom_surjective : Function.Surjective (ofOreOpRingHom σ) := by
  intro x
  refine ⟨MulOpposite.op (OreExtension.C x.fst + OreExtension.C x.snd * OreExtension.X), ?_⟩
  rw [ofOreOpRingHom_apply]
  ext <;> simp [OreExtension.X_eq_monomial]

private lemma mem_span_op_X_sq_of_coeff_zero_one
    (p : OreExtension σ.toIntAlgHom (0 : SigmaDerivation σ.toIntAlgHom))
    (h0 : p.coeff 0 = 0) (h1 : p.coeff 1 = 0) :
    MulOpposite.op p ∈
      TwoSidedIdeal.span
        ({(MulOpposite.op
            (OreExtension.X (σ := σ.toIntAlgHom)
              (δ := (0 : SigmaDerivation σ.toIntAlgHom)))) ^ 2} :
          Set (OreExtension σ.toIntAlgHom (0 : SigmaDerivation σ.toIntAlgHom))ᵐᵒᵖ) := by
  let q : OreExtension σ.toIntAlgHom (0 : SigmaDerivation σ.toIntAlgHom) :=
    ∑ n ∈ p.toFinsupp.support, OreExtension.monomial (n - 2) (p.coeff n)
  have hmul : q * OreExtension.X ^ 2 = p := by
    rw [Finset.sum_mul]
    calc
      ∑ n ∈ p.toFinsupp.support, OreExtension.monomial (n - 2) (p.coeff n) * OreExtension.X ^ 2
        = ∑ n ∈ p.toFinsupp.support, OreExtension.monomial n (p.coeff n) := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have h2n : 2 ≤ n := by
            by_contra hlt
            have hne : p.coeff n ≠ 0 := by
              simpa only [Finsupp.mem_support_iff, OreExtension.coeff_def] using hn
            interval_cases n
            · exact hne h0
            · exact hne h1
          rw [← OreExtension.C_mul_X_pow_eq_monomial, mul_assoc, ← pow_add,
            Nat.sub_add_cancel h2n, OreExtension.C_mul_X_pow_eq_monomial]
      _ = p := OreExtension.sum_monomial_eq p
  have hop : MulOpposite.op p = (MulOpposite.op OreExtension.X) ^ 2 * MulOpposite.op q := by
    rw [← MulOpposite.op_pow, ← MulOpposite.op_mul, hmul]
  rw [hop]
  exact TwoSidedIdeal.mul_mem_right _ _ (MulOpposite.op q)
    (TwoSidedIdeal.subset_span (Set.mem_singleton _))

/-- The two-sided kernel of `SkewTrivSqZeroExt.ofOreOpRingHom σ` is the principal two-sided ideal
generated by `(MulOpposite.op TauCeti.OreExtension.X) ^ 2`. -/
theorem ker_ofOreOpRingHom :
    TwoSidedIdeal.ker (ofOreOpRingHom σ).toNonUnitalRingHom =
      TwoSidedIdeal.span
        ({(MulOpposite.op
            (OreExtension.X (σ := σ.toIntAlgHom)
              (δ := (0 : SigmaDerivation σ.toIntAlgHom)))) ^ 2} :
          Set (OreExtension σ.toIntAlgHom (0 : SigmaDerivation σ.toIntAlgHom))ᵐᵒᵖ) := by
  refine le_antisymm ?_ (TwoSidedIdeal.span_le.mpr ?_)
  · intro y hy
    rw [TwoSidedIdeal.mem_ker] at hy
    obtain ⟨p, rfl⟩ := MulOpposite.op_surjective y
    change ofOreOpRingHom σ (MulOpposite.op p) = 0 at hy
    rw [ofOreOpRingHom_apply] at hy
    exact mem_span_op_X_sq_of_coeff_zero_one σ p (congrArg fst hy) (congrArg snd hy)
  · rintro _ rfl
    change (MulOpposite.op OreExtension.X) ^ 2 ∈
      TwoSidedIdeal.ker (ofOreOpRingHom σ).toNonUnitalRingHom
    rw [TwoSidedIdeal.mem_ker]
    change ofOreOpRingHom σ ((MulOpposite.op OreExtension.X) ^ 2) = 0
    rw [← MulOpposite.op_pow, ofOreOpRingHom_apply, OreExtension.X_pow_eq_monomial]
    ext <;> simp

/-- **Right-Skew-Polynomial Quotient Presentation**: for any commutative ring `R` and ring
endomorphism `σ : R →+* R`, the quotient of the opposite Ore extension
`(TauCeti.OreExtension σ.toIntAlgHom 0)ᵐᵒᵖ` by the two-sided ideal generated by
`(MulOpposite.op X) ^ 2` is canonically ring-isomorphic to `SkewTrivSqZeroExt σ R`. -/
@[expose] noncomputable def oreOpQuotientEquiv :
    ((OreExtension σ.toIntAlgHom (0 : SigmaDerivation σ.toIntAlgHom))ᵐᵒᵖ ⧸
        TwoSidedIdeal.span
          ({(MulOpposite.op
              (OreExtension.X (σ := σ.toIntAlgHom)
                (δ := (0 : SigmaDerivation σ.toIntAlgHom)))) ^ 2} :
            Set (OreExtension σ.toIntAlgHom (0 : SigmaDerivation σ.toIntAlgHom))ᵐᵒᵖ)) ≃+*
      SkewTrivSqZeroExt σ R where
  toFun :=
    TwoSidedIdeal.Quotient.lift _ (ofOreOpRingHom σ).toNonUnitalRingHom fun y hy ↦ by
      rw [← ker_ofOreOpRingHom σ, TwoSidedIdeal.mem_ker] at hy
      exact hy
  invFun x :=
    TwoSidedIdeal.Quotient.mk _
      (MulOpposite.op (OreExtension.C x.fst + OreExtension.C x.snd * OreExtension.X))
  left_inv := TwoSidedIdeal.Quotient.forall.mpr fun y ↦ by
    obtain ⟨p, rfl⟩ := MulOpposite.op_surjective y
    rw [TwoSidedIdeal.Quotient.lift_mk]
    have hval : (ofOreOpRingHom σ).toNonUnitalRingHom (MulOpposite.op p) =
        ⟨p.coeff 0, p.coeff 1⟩ := rfl
    rw [hval]
    change TwoSidedIdeal.Quotient.mk _ _ = TwoSidedIdeal.Quotient.mk _ (MulOpposite.op p)
    rw [TwoSidedIdeal.Quotient.eq, ← ker_ofOreOpRingHom σ, TwoSidedIdeal.mem_ker]
    change ofOreOpRingHom σ _ = 0
    rw [map_sub, ofOreOpRingHom_apply, ofOreOpRingHom_apply]
    ext <;> simp
  right_inv x := by
    rw [TwoSidedIdeal.Quotient.lift_mk]
    change ofOreOpRingHom σ _ = x
    rw [ofOreOpRingHom_apply]
    ext <;> simp [OreExtension.X_eq_monomial]
  map_mul' := map_mul (TwoSidedIdeal.Quotient.lift _ (ofOreOpRingHom σ).toNonUnitalRingHom
    fun y hy ↦ by rw [← ker_ofOreOpRingHom σ, TwoSidedIdeal.mem_ker] at hy; exact hy)
  map_add' := map_add (TwoSidedIdeal.Quotient.lift _ (ofOreOpRingHom σ).toNonUnitalRingHom
    fun y hy ↦ by rw [← ker_ofOreOpRingHom σ, TwoSidedIdeal.mem_ker] at hy; exact hy)

/-- Definitional formula for `SkewTrivSqZeroExt.oreOpQuotientEquiv` on quotient classes. -/
theorem oreOpQuotientEquiv_def
    (y : (OreExtension σ.toIntAlgHom (0 : SigmaDerivation σ.toIntAlgHom))ᵐᵒᵖ) :
    oreOpQuotientEquiv σ (TwoSidedIdeal.Quotient.mk _ y) = ofOreOpRingHom σ y := by
  change TwoSidedIdeal.Quotient.lift _ (ofOreOpRingHom σ).toNonUnitalRingHom _
    (TwoSidedIdeal.Quotient.mk _ y) = _
  rw [TwoSidedIdeal.Quotient.lift_mk]; rfl

@[simp, grind =] theorem oreOpQuotientEquiv_mk
    (p : OreExtension σ.toIntAlgHom (0 : SigmaDerivation σ.toIntAlgHom)) :
    oreOpQuotientEquiv σ (TwoSidedIdeal.Quotient.mk _ (MulOpposite.op p)) =
      ⟨p.coeff 0, p.coeff 1⟩ := by
  rw [oreOpQuotientEquiv_def, ofOreOpRingHom_apply]

@[simp, grind =] theorem oreOpQuotientEquiv_symm_apply (x : SkewTrivSqZeroExt σ R) :
    (oreOpQuotientEquiv σ).symm x =
      TwoSidedIdeal.Quotient.mk _
        (MulOpposite.op (OreExtension.C x.fst + OreExtension.C x.snd * OreExtension.X)) := rfl

end OreQuotient

/-! ### Concrete Noncommutativity and Non-Reversibility Witness over `ℤ × ℤ` -/

section NoncommWitness

/-- The coordinate-swap ring automorphism `(a, b) ↦ (b, a)` of `ℤ × ℤ`. -/
@[expose] def swapIntProdRingHom : ℤ × ℤ →+* ℤ × ℤ :=
  (RingEquiv.prodComm : ℤ × ℤ ≃+* ℤ × ℤ).toRingHom

/-- Definitional formula for `SkewTrivSqZeroExt.swapIntProdRingHom`. -/
theorem swapIntProdRingHom_def (p : ℤ × ℤ) : swapIntProdRingHom p = (p.2, p.1) := rfl

@[simp, grind =] theorem swapIntProdRingHom_apply (p : ℤ × ℤ) :
    swapIntProdRingHom p = (p.2, p.1) := rfl

/-- Over the nontrivial commutative ring `ℤ × ℤ` with the coordinate-swap automorphism
`SkewTrivSqZeroExt.swapIntProdRingHom`, the skew trivial extension
`SkewTrivSqZeroExt swapIntProdRingHom (ℤ × ℤ)` is noncommutative. -/
theorem exists_mul_ne_mul_swapIntProd :
    ∃ x y : SkewTrivSqZeroExt swapIntProdRingHom (ℤ × ℤ), x * y ≠ y * x := by
  refine ⟨inl (1, 0), inr (1, 0), fun h ↦ ?_⟩
  have hsnd := congrArg snd h
  simp only [inl_mul_inr, inr_mul_inl, snd_inr, swapIntProdRingHom_apply, smul_eq_mul,
    Prod.mk_mul_mk, mul_zero, mul_one] at hsnd
  exact zero_ne_one (congrArg Prod.fst hsnd)

/-- Even though `ℤ × ℤ` is commutative and reduced, twisting by the coordinate-swap automorphism
destroys reversibility: `SkewTrivSqZeroExt swapIntProdRingHom (ℤ × ℤ)` is not reversible. -/
theorem not_isReversible_swapIntProd :
    ¬ Ring.IsReversible (SkewTrivSqZeroExt swapIntProdRingHom (ℤ × ℤ)) := fun h ↦ by
  have hxy : (inl (1, 0) : SkewTrivSqZeroExt swapIntProdRingHom (ℤ × ℤ)) * inr (1, 0) = 0 := by
    rw [inl_mul_inr, swapIntProdRingHom_apply, smul_eq_mul, Prod.mk_mul_mk, zero_mul, mul_zero]
    exact inr_zero
  have hyx := h.mul_zero_comm hxy
  have hsnd := congrArg snd hyx
  simp only [inr_mul_inl, snd_inr, snd_zero, smul_eq_mul, Prod.mk_mul_mk, mul_one, mul_zero] at hsnd
  exact one_ne_zero (congrArg Prod.fst hsnd)

end NoncommWitness

end SkewTrivSqZeroExt

end PaperLib
