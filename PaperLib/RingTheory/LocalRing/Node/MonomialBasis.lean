/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.IntegralClosure.Seminormal
public import PaperLib.RingTheory.RingHom.UniversallyInjective
public import TauCeti.RingTheory.Node.BaseChange
public import TauCeti.RingTheory.Node.Jacobian.Locus

import Mathlib.RingTheory.Polynomial.IsIntegral
import TauCeti.RingTheory.Localization.Reduced

/-!
# Monomial `ℤ`-Basis, Internal `ℤ`-Grading, Laurent Charts, and Permanence of `NodeAlgebra`

For a commutative ring `R` and parameter `a : R`, this module develops the signed coordinate
monomial basis, constant-term retraction, internal `ℤ`-grading, branch-swap and torus automorphisms,
Laurent chart equivalences, and ring-theoretic permanence dichotomies of `TauCeti.NodeAlgebra R a`.

## Main declarations

* `PaperLib.NodeAlgebra.signedMonomial`, `PaperLib.NodeAlgebra.signedMonomial_mul`,
  `PaperLib.NodeAlgebra.finsuppEquiv`, `PaperLib.NodeAlgebra.monomialBasis`,
  `PaperLib.NodeAlgebra.constantTerm`, `PaperLib.NodeAlgebra.universallyInjective_algebraMap`,
  `PaperLib.NodeAlgebra.algebraMap_injective`, `PaperLib.NodeAlgebra.weightSubmodule`,
  `PaperLib.NodeAlgebra.gradedAlgebra`, `PaperLib.NodeAlgebra.swapEquiv`,
  `PaperLib.NodeAlgebra.torusEquiv`, `PaperLib.NodeAlgebra.torusAutHom`.
* `PaperLib.NodeAlgebra.awayCoordZeroLaurentEquiv`,
  `PaperLib.NodeAlgebra.awayCoordOneLaurentEquiv`, `PaperLib.NodeAlgebra.laurentEquivOfIsUnit`,
  `PaperLib.NodeAlgebra.map_injective_of_injective`, `PaperLib.NodeAlgebra.isReduced_iff`,
  `PaperLib.NodeAlgebra.isDomain_iff`, `PaperLib.NodeAlgebra.quotientSpanCoordZeroEquiv`,
  `PaperLib.NodeAlgebra.quotientSpanCoordOneEquiv`, `PaperLib.NodeAlgebra.minimalPrimes_eq`,
  `PaperLib.NodeAlgebra.isSeminormal_of_nodeAlgebra`,
  `PaperLib.NodeAlgebra.isSeminormalIn_branchMap`,
  `PaperLib.NodeAlgebra.isSeminormal_of_polynomial`,
  `PaperLib.NodeAlgebra.isSeminormal_of_isIntegrallyClosed_of_finite_minimalPrimes`,
  `PaperLib.NodeAlgebra.isSeminormal_of_isIntegrallyClosed`,
  `PaperLib.NodeAlgebra.cuspidalTailSubring`.
-/

public section
noncomputable section
open Polynomial Filter
open scoped DirectSum LaurentPolynomial nonZeroDivisors

namespace PaperLib.NodeAlgebra
open TauCeti (NodeAlgebra)
open TauCeti.NodeAlgebra

/-! ### Signed coordinate monomials, `ℤ`-basis, grading, and automorphisms -/

section Structure
variable {R : Type*} [CommRing R]

/-- The `ℤ`-indexed signed coordinate monomials on `NodeAlgebra R a`. -/
def signedMonomial (a : R) : ℤ → NodeAlgebra R a
  | Int.ofNat n => coord a 0 ^ n | Int.negSucc n => coord a 1 ^ (n + 1)

/-- Definitional case formula for `signedMonomial`. -/
theorem signedMonomial_def (a : R) (k : ℤ) : signedMonomial a k =
    match k with | Int.ofNat n => coord a 0 ^ n | Int.negSucc n => coord a 1 ^ (n + 1) := by rfl

/-- The degree-`0` signed coordinate monomial equals `1`. -/
@[simp, grind =] theorem signedMonomial_zero (a : R) : signedMonomial a 0 = 1 := pow_zero _

/-- For a natural number `n`, `signedMonomial a n` equals `coord a 0 ^ n`. -/
@[simp, grind =] theorem signedMonomial_natCast (a : R) (n : ℕ) :
    signedMonomial a (n : ℤ) = coord a 0 ^ n := by rfl

/-- For a natural number `n`, `signedMonomial a (-n)` equals `coord a 1 ^ n`. -/
@[simp, grind =] theorem signedMonomial_neg_natCast (a : R) (n : ℕ) :
    signedMonomial a (-(n : ℤ)) = coord a 1 ^ n := by cases n <;> [simp; rfl]

/-- The degree-`1` signed coordinate monomial equals `coord a 0`. -/
@[simp, grind =] theorem signedMonomial_one (a : R) : signedMonomial a 1 = coord a 0 := pow_one _

/-- The degree-`-1` signed coordinate monomial equals `coord a 1`. -/
@[simp, grind =] theorem signedMonomial_neg_one (a : R) : signedMonomial a (-1) = coord a 1 :=
  pow_one _

/-- Cancellation law `x^n y^m = a^m x^{n - m}` for `m ≤ n` in `NodeAlgebra R a`. -/
theorem coord_zero_pow_mul_coord_one_pow_of_ge (a : R) {n m : ℕ} (h : m ≤ n) : coord a 0 ^ n *
    coord a 1 ^ m = algebraMap R (NodeAlgebra R a) (a ^ m) * coord a 0 ^ (n - m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; rw [Nat.add_sub_cancel_left, add_comm m d, pow_add,
    mul_assoc, ← mul_pow, coord_zero_mul_coord_one, map_pow, mul_comm]

/-- Cancellation law `x^m y^n = a^m y^{n - m}` for `m ≤ n` in `NodeAlgebra R a`. -/
theorem coord_zero_pow_mul_coord_one_pow_of_le (a : R) {n m : ℕ} (h : m ≤ n) : coord a 0 ^ m *
    coord a 1 ^ n = algebraMap R (NodeAlgebra R a) (a ^ m) * coord a 1 ^ (n - m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_add, ← mul_assoc, ← mul_pow, coord_zero_mul_coord_one, map_pow]

private lemma signedMonomial_nat_mul_neg (a : R) (n m : ℕ) : signedMonomial a (n : ℤ) *
    signedMonomial a (-(m : ℤ)) = algebraMap R (NodeAlgebra R a) (a ^ min n m) *
      signedMonomial a ((n : ℤ) - (m : ℤ)) := by
  by_cases h : m ≤ n
  · rw [show (n : ℤ) - (m : ℤ) = ((n - m : ℕ) : ℤ) by omega, Nat.min_eq_right h,
      signedMonomial_natCast, signedMonomial_neg_natCast, signedMonomial_natCast]
    exact coord_zero_pow_mul_coord_one_pow_of_ge a h
  · push Not at h; rw [show (n : ℤ) - (m : ℤ) = -((m - n : ℕ) : ℤ) by omega, Nat.min_eq_left h.le,
      signedMonomial_natCast, signedMonomial_neg_natCast, signedMonomial_neg_natCast]
    exact coord_zero_pow_mul_coord_one_pow_of_le a h.le

/-- Closed-form multiplication law for signed coordinate monomials in `NodeAlgebra R a`. -/
theorem signedMonomial_mul (a : R) (k l : ℤ) : signedMonomial a k * signedMonomial a l =
    algebraMap R (NodeAlgebra R a)
      (a ^ (min (Int.toNat k) (Int.toNat (-l)) + min (Int.toNat (-k)) (Int.toNat l))) *
      signedMonomial a (k + l) := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩ <;> rcases Int.eq_nat_or_neg l with ⟨m, rfl | rfl⟩
  · rw [← Nat.cast_add, show min (Int.toNat (n : ℤ)) (Int.toNat (-(m : ℤ))) = 0 by simp,
      show min (Int.toNat (-(n : ℤ))) (Int.toNat (m : ℤ)) = 0 by simp, add_zero, pow_zero,
      map_one, one_mul, signedMonomial_natCast, signedMonomial_natCast, signedMonomial_natCast,
      pow_add]
  · rw [show min (Int.toNat (n : ℤ)) (Int.toNat (- -(m : ℤ))) = min n m by simp,
      show min (Int.toNat (-(n : ℤ))) (Int.toNat (-(m : ℤ))) = 0 by simp, add_zero,
      ← sub_eq_add_neg]; exact signedMonomial_nat_mul_neg a n m
  · rw [mul_comm, signedMonomial_nat_mul_neg,
      show min (Int.toNat (-(n : ℤ))) (Int.toNat (-(m : ℤ))) = 0 by simp,
      show min (Int.toNat (- -(n : ℤ))) (Int.toNat (m : ℤ)) = min m n by simp [Nat.min_comm],
      zero_add, add_comm (-(n : ℤ)) (m : ℤ), sub_eq_add_neg]
  · rw [show -(n : ℤ) + -(m : ℤ) = -((n + m : ℕ) : ℤ) by omega,
      show min (Int.toNat (-(n : ℤ))) (Int.toNat (- -(m : ℤ))) = 0 by simp,
      show min (Int.toNat (- -(n : ℤ))) (Int.toNat (-(m : ℤ))) = 0 by simp, add_zero, pow_zero,
      map_one, one_mul, signedMonomial_neg_natCast, signedMonomial_neg_natCast,
      signedMonomial_neg_natCast, pow_add]

private def polyToFinsupp (a : R) : MvPolynomial (Fin 2) R →ₗ[R] (ℤ →₀ R) :=
  (MvPolynomial.basisMonomials (Fin 2) R).constr R fun d ↦
    Finsupp.single ((d 0 : ℤ) - (d 1 : ℤ)) (a ^ min (d 0) (d 1))

private lemma polyToFinsupp_monomial (a : R) (d : Fin 2 →₀ ℕ) (r : R) :
    polyToFinsupp a (MvPolynomial.monomial d r) =
      Finsupp.single ((d 0 : ℤ) - (d 1 : ℤ)) (r * a ^ min (d 0) (d 1)) := by
  rw [show MvPolynomial.monomial d r = r • MvPolynomial.basisMonomials (Fin 2) R d by
    rw [MvPolynomial.coe_basisMonomials, MvPolynomial.smul_monomial, smul_eq_mul, mul_one],
    map_smul, polyToFinsupp, Module.Basis.constr_basis, Finsupp.smul_single, smul_eq_mul]

private lemma ker_mk_le_ker_polyToFinsupp (a : R) :
    LinearMap.ker (mk a).toLinearMap ≤ LinearMap.ker (polyToFinsupp a) := fun p hp ↦ by
  have hp' : p ∈ Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C a} := by
    rw [← ker_mk a, RingHom.mem_ker]; exact hp
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp'; clear hp hp'; rw [LinearMap.mem_ker]
  induction q using MvPolynomial.induction_on' with
  | add f g hf hg => rw [mul_add, map_add, hf, hg, add_zero]
  | monomial d r =>
    rw [sub_mul, map_sub, sub_eq_zero]
    have hX (i : Fin 2) : (MvPolynomial.X i : MvPolynomial (Fin 2) R) =
        MvPolynomial.monomial (Finsupp.single i 1) 1 := by
      rw [← pow_one (MvPolynomial.X i), MvPolynomial.X_pow_eq_monomial]
    rw [hX 0, hX 1, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.C_mul_monomial, one_mul, one_mul, polyToFinsupp_monomial, polyToFinsupp_monomial]
    let d' : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + d
    change Finsupp.single ((d' 0 : ℤ) - (d' 1 : ℤ)) (r * a ^ min (d' 0) (d' 1)) = _
    rw [show d' 0 = d 0 + 1 by simp [d', add_comm], show d' 1 = d 1 + 1 by simp [d', add_comm],
      show min (d 0 + 1) (d 1 + 1) = min (d 0) (d 1) + 1 by omega]
    congr 1; · push_cast; ring
    · rw [pow_succ]; ring

private def toFinsuppHom (a : R) : NodeAlgebra R a →ₗ[R] (ℤ →₀ R) :=
  ((LinearMap.ker (mk a).toLinearMap).liftQ (polyToFinsupp a) (ker_mk_le_ker_polyToFinsupp a)).comp
    (LinearMap.quotKerEquivOfSurjective (mk a).toLinearMap (mk_surjective a)).symm.toLinearMap

private lemma toFinsuppHom_mk (a : R) (p : MvPolynomial (Fin 2) R) :
    toFinsuppHom a (mk a p) = polyToFinsupp a p := by
  let eqv := LinearMap.quotKerEquivOfSurjective (mk a).toLinearMap (mk_surjective a)
  have hsymm : eqv.symm (mk a p) = Submodule.Quotient.mk p :=
    eqv.injective (by rw [LinearEquiv.apply_symm_apply]; rfl)
  change (LinearMap.ker (mk a).toLinearMap).liftQ (polyToFinsupp a)
    (ker_mk_le_ker_polyToFinsupp a) (eqv.symm (mk a p)) = _; rw [hsymm, Submodule.liftQ_apply]

private lemma toFinsuppHom_signedMonomial (a : R) (k : ℤ) :
    toFinsuppHom a (signedMonomial a k) = Finsupp.single k 1 := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · rw [signedMonomial_natCast, show coord a 0 ^ n = mk a (MvPolynomial.monomial
      (Finsupp.single 0 n) 1) by rw [← MvPolynomial.X_pow_eq_monomial, map_pow, mk_X],
      toFinsuppHom_mk, polyToFinsupp_monomial]; simp
  · rw [signedMonomial_neg_natCast, show coord a 1 ^ n = mk a (MvPolynomial.monomial
      (Finsupp.single 1 n) 1) by rw [← MvPolynomial.X_pow_eq_monomial, map_pow, mk_X],
      toFinsuppHom_mk, polyToFinsupp_monomial]; simp

/-- Canonical `R`-linear coordinate isomorphism `NodeAlgebra R a ≃ₗ[R] (ℤ →₀ R)`. -/
def finsuppEquiv (a : R) : NodeAlgebra R a ≃ₗ[R] (ℤ →₀ R) :=
  LinearEquiv.ofLinearMap (toFinsuppHom a) (Finsupp.linearCombination R (signedMonomial a))
    (LinearMap.ext fun f ↦ by induction f using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at hf hg ⊢
        rw [map_add, map_add, hf, hg]
      | single k r => simp [Finsupp.linearCombination_single, toFinsuppHom_signedMonomial])
    (LinearMap.ext fun z ↦ by obtain ⟨p, rfl⟩ := mk_surjective a z; induction p using
        MvPolynomial.induction_on' with
      | monomial d r =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply]
        rw [toFinsuppHom_mk, polyToFinsupp_monomial, Finsupp.linearCombination_single,
          show mk a (MvPolynomial.monomial d r) = r • (coord a 0 ^ d 0 * coord a 1 ^ d 1) by
            rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
              Algebra.smul_def, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
                (fun _ _ ↦ pow_zero _), Fin.prod_univ_two, map_mul, map_pow, map_pow, mk_X, mk_X],
          ← signedMonomial_natCast, ← signedMonomial_neg_natCast, signedMonomial_nat_mul_neg,
          Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
      | add p q hp hq =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at hp hq ⊢
        rw [map_add, map_add, map_add, hp, hq])

/-- `finsuppEquiv a` maps `signedMonomial a k` to the standard unit vector `Finsupp.single k 1`. -/
@[simp] theorem finsuppEquiv_signedMonomial (a : R) (k : ℤ) :
    finsuppEquiv a (signedMonomial a k) = Finsupp.single k 1 := toFinsuppHom_signedMonomial a k

/-- The inverse `(finsuppEquiv a).symm` maps `Finsupp.single k r` to `r • signedMonomial a k`. -/
@[simp] theorem finsuppEquiv_symm_single (a : R) (k : ℤ) (r : R) :
    (finsuppEquiv a).symm (Finsupp.single k r) = r • signedMonomial a k := by simp [finsuppEquiv]

/-- The `ℤ`-indexed `R`-module basis `(signedMonomial a k)_{k : ℤ}` of `NodeAlgebra R a`. -/
def monomialBasis (a : R) : Module.Basis ℤ R (NodeAlgebra R a) := .ofRepr (finsuppEquiv a)

/-- Coercion of `monomialBasis a` to a function coincides with `signedMonomial a`. -/
@[simp] theorem coe_monomialBasis (a : R) : ⇑(monomialBasis a) = signedMonomial a := by
  ext k; simp [monomialBasis]

/-- Evaluation of `monomialBasis a` at index `k : ℤ`. -/
theorem monomialBasis_apply (a : R) (k : ℤ) : monomialBasis a k = signedMonomial a k :=
  congrFun (coe_monomialBasis a) k

/-- The representation equivalence of `monomialBasis a` is `finsuppEquiv a`. -/
@[simp] theorem monomialBasis_repr_eq (a : R) : (monomialBasis a).repr = finsuppEquiv a := by rfl

/-- The `R`-linear constant-term retraction `NodeAlgebra R a →ₗ[R] R` (`0`-th coordinate). -/
def constantTerm (a : R) : NodeAlgebra R a →ₗ[R] R := (monomialBasis a).coord 0

/-- Definitional formula for `constantTerm` as the `0`-th coordinate of `monomialBasis`. -/
theorem constantTerm_def (a : R) : constantTerm a = (monomialBasis a).coord 0 := by rfl

/-- `constantTerm a` sends `signedMonomial a k` to `1` if `k = 0` and `0` otherwise. -/
@[simp, grind =] theorem constantTerm_signedMonomial (a : R) (k : ℤ) :
    constantTerm a (signedMonomial a k) = if k = 0 then 1 else 0 := by
  rw [constantTerm_def, Module.Basis.coord_apply, monomialBasis_repr_eq,
    finsuppEquiv_signedMonomial, Finsupp.single_apply]

/-- The constant term of `1 : NodeAlgebra R a` equals `1`. -/
@[simp, grind =] theorem constantTerm_one (a : R) : constantTerm a 1 = 1 := by
  simpa using constantTerm_signedMonomial a 0

/-- `constantTerm a` is a left inverse to `algebraMap R (NodeAlgebra R a)`. -/
@[simp, grind =] theorem constantTerm_algebraMap (a : R) (r : R) :
    constantTerm a (algebraMap R (NodeAlgebra R a) r) = r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, constantTerm_one, smul_eq_mul, mul_one]

/-- Every positive power of `coord a i` has constant term `0`. -/
@[simp, grind =] theorem constantTerm_coord_pow_succ (a : R) (i : Fin 2) (n : ℕ) :
    constantTerm a (coord a i ^ (n + 1)) = 0 := by
  fin_cases i <;> [change constantTerm a (coord a 0 ^ (n + 1)) = 0;
    change constantTerm a (coord a 1 ^ (n + 1)) = 0]
  · rw [← signedMonomial_natCast, constantTerm_signedMonomial, ite_eq_right_iff.mpr (by omega)]
  · rw [← signedMonomial_neg_natCast, constantTerm_signedMonomial, ite_eq_right_iff.mpr (by omega)]

/-- The structure homomorphism `algebraMap R (NodeAlgebra R a)` is universally injective. -/
theorem universallyInjective_algebraMap (a : R) :
    (algebraMap R (NodeAlgebra R a)).UniversallyInjective :=
  RingHom.universallyInjective_algebraMap.mpr
    (Algebra.UniversallyInjective.of_linearMap_apply_one (constantTerm a) (constantTerm_one a))

/-- The structure homomorphism `algebraMap R (NodeAlgebra R a)` is injective. -/
theorem algebraMap_injective (a : R) : Function.Injective (algebraMap R (NodeAlgebra R a)) :=
  (universallyInjective_algebraMap a).injective

/-- The `k`-th homogeneous weight `R`-submodule `R ∙ signedMonomial a k` of `NodeAlgebra R a`. -/
def weightSubmodule (a : R) (k : ℤ) : Submodule R (NodeAlgebra R a) := .span R {signedMonomial a k}

/-- Definitional formula for `weightSubmodule`. -/
theorem weightSubmodule_def (a : R) (k : ℤ) :
    weightSubmodule a k = Submodule.span R {signedMonomial a k} := by rfl

/-- The generator `signedMonomial a k` lies in `weightSubmodule a k`. -/
@[simp] theorem signedMonomial_mem_weightSubmodule (a : R) (k : ℤ) :
    signedMonomial a k ∈ weightSubmodule a k := Submodule.subset_span rfl

/-- The identity `1 : NodeAlgebra R a` lies in `weightSubmodule a 0`. -/
theorem one_mem_weightSubmodule_zero (a : R) : (1 : NodeAlgebra R a) ∈ weightSubmodule a 0 :=
  (signedMonomial_zero a).symm ▸ signedMonomial_mem_weightSubmodule a 0

/-- The first coordinate `coord a 0` has homogeneous weight `1`. -/
theorem coord_zero_mem_weightSubmodule_one (a : R) : coord a 0 ∈ weightSubmodule a 1 :=
  (signedMonomial_one a).symm ▸ signedMonomial_mem_weightSubmodule a 1

/-- The second coordinate `coord a 1` has homogeneous weight `-1`. -/
theorem coord_one_mem_weightSubmodule_neg_one (a : R) : coord a 1 ∈ weightSubmodule a (-1) :=
  (signedMonomial_neg_one a).symm ▸ signedMonomial_mem_weightSubmodule a (-1)

/-- `weightSubmodule a 0` coincides with the scalar range of `Algebra.linearMap R _`. -/
theorem weightSubmodule_zero_eq_range (a : R) :
    weightSubmodule a 0 = LinearMap.range (Algebra.linearMap R (NodeAlgebra R a)) := by
  ext z; rw [weightSubmodule_def, Submodule.mem_span_singleton, signedMonomial_zero,
    LinearMap.mem_range]; simp [Algebra.algebraMap_eq_smul_one]

/-- The weight submodules `weightSubmodule a` form a multiplicative `ℤ`-graded monoid. -/
instance instGradedMonoidWeightSubmodule (a : R) : SetLike.GradedMonoid (weightSubmodule a) where
  one_mem := one_mem_weightSubmodule_zero a
  mul_mem k l _ _ hx hy := by
    rw [weightSubmodule_def, Submodule.mem_span_singleton] at hx hy ⊢
    rcases hx with ⟨rx, rfl⟩; rcases hy with ⟨ry, rfl⟩
    exact ⟨rx * ry * a ^ (min (Int.toNat k) (Int.toNat (-l)) + min (Int.toNat (-k)) (Int.toNat l)),
      by rw [smul_mul_smul_comm, signedMonomial_mul, ← Algebra.smul_def, smul_smul]⟩

private def decomposeWeight (a : R) : NodeAlgebra R a →ₗ[R] ⨁ k : ℤ, weightSubmodule a k :=
  (monomialBasis a).constr R fun k ↦ DirectSum.lof R ℤ (fun i ↦ weightSubmodule a i) k
    ⟨signedMonomial a k, signedMonomial_mem_weightSubmodule a k⟩

private lemma decomposeWeight_signedMonomial (a : R) (k : ℤ) :
    decomposeWeight a (signedMonomial a k) = DirectSum.lof R ℤ (fun i ↦ weightSubmodule a i) k
      ⟨signedMonomial a k, signedMonomial_mem_weightSubmodule a k⟩ := by
  conv_lhs => rw [← monomialBasis_apply a k, decomposeWeight, Module.Basis.constr_basis]

private lemma coe_decomposeWeight (a : R) :
    (DirectSum.coeLinearMap (weightSubmodule a)).comp (decomposeWeight a) = LinearMap.id :=
  (monomialBasis a).ext fun k ↦ by rw [LinearMap.comp_apply, monomialBasis_apply,
    decomposeWeight_signedMonomial, DirectSum.lof_eq_of, DirectSum.coeLinearMap_of,
    LinearMap.id_apply]

private lemma decomposeWeight_coe (a : R) :
    (decomposeWeight a).comp (DirectSum.coeLinearMap (weightSubmodule a)) = LinearMap.id := by
  ext k ⟨x, hx⟩ : 2; obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
  have hlof := (DirectSum.lof R ℤ (fun i ↦ weightSubmodule a i) k).map_smul r
    ⟨signedMonomial a k, signedMonomial_mem_weightSubmodule a k⟩; rw [DirectSum.lof_eq_of] at hlof
  simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.lof_eq_of,
    DirectSum.coeLinearMap_of, map_smul, decomposeWeight_signedMonomial]; exact hlof.symm

/-- Internal `ℤ`-graded `R`-algebra structure on `NodeAlgebra R a` via `weightSubmodule a`. -/
@[instance_reducible] def gradedAlgebra (a : R) : GradedAlgebra (weightSubmodule a) :=
  { decompose' := decomposeWeight a, left_inv := DFunLike.congr_fun (coe_decomposeWeight a),
    right_inv := DFunLike.congr_fun (decomposeWeight_coe a) }

/-- The involutive branch-swap `R`-algebra automorphism of `NodeAlgebra R a`. -/
def swapEquiv (a : R) : NodeAlgebra R a ≃ₐ[R] NodeAlgebra R a :=
  let f := lift a (coord a 1) (coord a 0) ((mul_comm _ _).trans (coord_zero_mul_coord_one a))
  AlgEquiv.ofAlgHom f f (by ext <;> simp [f]) (by ext <;> simp [f])

/-- `swapEquiv a` sends `coord a 0` to `coord a 1`. -/
@[simp, grind =] theorem swapEquiv_coord_zero (a : R) :
    swapEquiv a (coord a 0) = coord a 1 := by simp [swapEquiv]

/-- `swapEquiv a` sends `coord a 1` to `coord a 0`. -/
@[simp, grind =] theorem swapEquiv_coord_one (a : R) :
    swapEquiv a (coord a 1) = coord a 0 := by simp [swapEquiv]

/-- `swapEquiv a` is its own inverse. -/
@[simp] theorem swapEquiv_symm (a : R) : (swapEquiv a).symm = swapEquiv a :=
  AlgEquiv.coe_toAlgHom_injective (by ext <;> simp [swapEquiv])

/-- Applying `swapEquiv a` twice is the identity on `NodeAlgebra R a`. -/
@[simp] theorem swapEquiv_apply_swapEquiv (a : R) (z : NodeAlgebra R a) :
    swapEquiv a (swapEquiv a z) = z := by
  simpa only [swapEquiv_symm] using (swapEquiv a).symm_apply_apply z

/-- `swapEquiv a` sends `signedMonomial a k` to `signedMonomial a (-k)`. -/
@[simp, grind =] theorem swapEquiv_signedMonomial (a : R) (k : ℤ) :
    swapEquiv a (signedMonomial a k) = signedMonomial a (-k) := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩ <;> [simp;
    rw [neg_neg, signedMonomial_neg_natCast, map_pow, swapEquiv_coord_one, signedMonomial_natCast]]

/-- `swapEquiv a` maps `weightSubmodule a k` onto `weightSubmodule a (-k)`. -/
@[simp] theorem map_weightSubmodule_swapEquiv (a : R) (k : ℤ) :
    Submodule.map (swapEquiv a).toLinearMap (weightSubmodule a k) = weightSubmodule a (-k) := by
  rw [weightSubmodule_def, weightSubmodule_def, Submodule.map_span, Set.image_singleton]; simp

/-- `swapEquiv a` preserves `jacobianIdeal a`. -/
@[simp] theorem map_jacobianIdeal_swapEquiv (a : R) :
    Ideal.map (swapEquiv a) (jacobianIdeal a) = jacobianIdeal a := by
  rw [jacobianIdeal_def, Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
    swapEquiv_coord_zero, swapEquiv_coord_one, Set.pair_comm]

/-- On the split node `a = 0`, `branchMap R` intertwines `swapEquiv 0` with `Prod.swap`. -/
@[simp] theorem branchMap_swapEquiv (z : NodeAlgebra R 0) :
    branchMap R (swapEquiv (0 : R) z) = (branchMap R z).swap := by
  let swapAlg : R[X] × R[X] →ₐ[R] R[X] × R[X] :=
    (AlgHom.snd R R[X] R[X]).prod (AlgHom.fst R R[X] R[X])
  exact AlgHom.congr_fun (by ext <;> simp [swapAlg] :
    (branchMap R).comp (swapEquiv (0 : R)).toAlgHom = swapAlg.comp (branchMap R)) z

/-- The torus-scaling `R`-algebra automorphism of `NodeAlgebra R a` attached to `u : Rˣ`. -/
def torusEquiv (a : R) (u : Rˣ) : NodeAlgebra R a ≃ₐ[R] NodeAlgebra R a := by
  have hrel : ∀ v : Rˣ, ((v : R) • coord a 0) * ((↑v⁻¹ : R) • coord a 1) =
      algebraMap R (NodeAlgebra R a) a := fun v ↦ by
    rw [smul_mul_smul_comm, Units.mul_inv, one_smul, coord_zero_mul_coord_one]
  exact AlgEquiv.ofAlgHom (lift a ((u : R) • coord a 0) ((↑u⁻¹ : R) • coord a 1) (hrel u))
    (lift a ((↑u⁻¹ : R) • coord a 0) ((u : R) • coord a 1) (by simpa using hrel u⁻¹))
    (by ext <;> simp [smul_smul]) (by ext <;> simp [smul_smul])

/-- `torusEquiv a u` scales `coord a 0` by `u`. -/
@[simp, grind =] theorem torusEquiv_coord_zero (a : R) (u : Rˣ) :
    torusEquiv a u (coord a 0) = u • coord a 0 := by simp [torusEquiv, Units.smul_def]

/-- `torusEquiv a u` scales `coord a 1` by `u⁻¹`. -/
@[simp, grind =] theorem torusEquiv_coord_one (a : R) (u : Rˣ) :
    torusEquiv a u (coord a 1) = u⁻¹ • coord a 1 := by simp [torusEquiv, Units.smul_def]

/-- Scaling by `1 : Rˣ` gives the identity automorphism `AlgEquiv.refl`. -/
@[simp] theorem torusEquiv_one (a : R) : torusEquiv a 1 = AlgEquiv.refl :=
  AlgEquiv.coe_toAlgHom_injective (by ext <;> simp)

/-- `torusEquiv a` turns multiplication in `Rˣ` into composition of automorphisms. -/
@[simp] theorem torusEquiv_mul (a : R) (u v : Rˣ) :
    torusEquiv a (u * v) = (torusEquiv a v).trans (torusEquiv a u) := by
  apply AlgEquiv.coe_toAlgHom_injective; ext
  · simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, torusEquiv_coord_zero, Units.smul_def,
      map_smul, Units.val_mul, smul_smul, mul_comm]
  · simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, torusEquiv_coord_one, mul_inv_rev,
      Units.smul_def, map_smul, Units.val_mul, smul_smul, mul_comm]

/-- The inverse of `torusEquiv a u` is `torusEquiv a u⁻¹`. -/
@[simp] theorem torusEquiv_symm (a : R) (u : Rˣ) : (torusEquiv a u).symm = torusEquiv a u⁻¹ :=
  AlgEquiv.coe_toAlgHom_injective (by ext <;> simp [torusEquiv])

/-- `torusEquiv a u` scales `signedMonomial a k` by `u ^ k`. -/
@[simp, grind =] theorem torusEquiv_signedMonomial (a : R) (u : Rˣ) (k : ℤ) :
    torusEquiv a u (signedMonomial a k) = (u ^ k : Rˣ) • signedMonomial a k := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · rw [signedMonomial_natCast, map_pow, torusEquiv_coord_zero, zpow_natCast,
      Units.smul_def, Units.smul_def, Units.val_pow_eq_pow_val, smul_pow]
  · rw [signedMonomial_neg_natCast, map_pow, torusEquiv_coord_one, zpow_neg, zpow_natCast,
      ← inv_pow, Units.smul_def, Units.smul_def, Units.val_pow_eq_pow_val, smul_pow]

private lemma map_weightSubmodule_torusEquiv_le (a : R) (u : Rˣ) (k : ℤ) :
    Submodule.map (torusEquiv a u).toLinearMap (weightSubmodule a k) ≤ weightSubmodule a k := by
  rw [Submodule.map_le_iff_le_comap, weightSubmodule_def, Submodule.span_le,
    Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_comap]
  change torusEquiv a u (signedMonomial a k) ∈ weightSubmodule a k
  rw [torusEquiv_signedMonomial, Units.smul_def]
  exact Submodule.smul_mem _ _ (signedMonomial_mem_weightSubmodule a k)

/-- `torusEquiv a u` stabilizes each homogeneous weight submodule `weightSubmodule a k`. -/
@[simp] theorem map_weightSubmodule_torusEquiv (a : R) (u : Rˣ) (k : ℤ) :
    Submodule.map (torusEquiv a u).toLinearMap (weightSubmodule a k) = weightSubmodule a k := by
  refine le_antisymm (map_weightSubmodule_torusEquiv_le a u k) fun x hx ↦
    ⟨torusEquiv a u⁻¹ x, map_weightSubmodule_torusEquiv_le a u⁻¹ k (Submodule.mem_map_of_mem hx),
      ?_⟩
  change torusEquiv a u (torusEquiv a u⁻¹ x) = x; rw [← torusEquiv_symm, AlgEquiv.apply_symm_apply]

/-- `torusEquiv a u` preserves `jacobianIdeal a`. -/
@[simp] theorem map_jacobianIdeal_torusEquiv (a : R) (u : Rˣ) :
    Ideal.map (torusEquiv a u) (jacobianIdeal a) = jacobianIdeal a := by
  rw [jacobianIdeal_def, Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
    torusEquiv_coord_zero, torusEquiv_coord_one, Units.smul_def, Units.smul_def,
    Algebra.smul_def, Algebra.smul_def, Ideal.span_insert, Ideal.span_insert,
    Ideal.span_singleton_mul_left_unit (u.isUnit.map (algebraMap R (NodeAlgebra R a))),
    Ideal.span_singleton_mul_left_unit (u⁻¹.isUnit.map (algebraMap R (NodeAlgebra R a)))]

/-- Group homomorphism `Rˣ →* (NodeAlgebra R a ≃ₐ[R] NodeAlgebra R a)` via `torusEquiv a`. -/
def torusAutHom (a : R) : Rˣ →* (NodeAlgebra R a ≃ₐ[R] NodeAlgebra R a) where
  toFun := torusEquiv a
  map_one' := torusEquiv_one a
  map_mul' u v := AlgEquiv.ext fun z ↦ by
    change torusEquiv a (u * v) z = torusEquiv a u (torusEquiv a v z)
    rw [torusEquiv_mul, AlgEquiv.trans_apply]

/-- Evaluation of `torusAutHom a` at `u : Rˣ` returns `torusEquiv a u`. -/
@[simp] theorem torusAutHom_apply (a : R) (u : Rˣ) : torusAutHom a u = torusEquiv a u := by rfl
end Structure

/-! ### Laurent polynomial chart equivalences and permanence dichotomies -/

section LaurentAndPermanence
variable {R : Type*} [CommRing R]

private def toLaurentCoordZero (a : R) : NodeAlgebra R a →ₐ[R] R[T;T⁻¹] :=
  lift a (LaurentPolynomial.T 1) (LaurentPolynomial.C a * LaurentPolynomial.T (-1)) (by
    rw [mul_left_comm, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
      mul_one, LaurentPolynomial.C_eq_algebraMap])

private def toLaurentCoordOne (a : R) : NodeAlgebra R a →ₐ[R] R[T;T⁻¹] :=
  (toLaurentCoordZero a).comp (swapEquiv a).toAlgHom

private def laurentEvalAlgHom {S : Type*} [CommRing S] [Algebra R S] (u : Sˣ) : R[T;T⁻¹] →ₐ[R] S :=
  { toRingHom := LaurentPolynomial.eval₂ (algebraMap R S) u
    commutes' := fun r ↦ LaurentPolynomial.eval₂_C _ _ r }

private lemma laurentEvalAlgHom_comp_lift_eq {S : Type*} [CommRing S] [Algebra R S] (u : Sˣ)
    (f : S →ₐ[R] R[T;T⁻¹]) (hfu : f u = LaurentPolynomial.T 1) :
    f.comp (laurentEvalAlgHom u) = AlgHom.id R R[T;T⁻¹] := by
  have hfu_inv : f (↑u⁻¹ : S) = LaurentPolynomial.T (-1) := by
    have hmul : f (↑u⁻¹ : S) * LaurentPolynomial.T 1 = 1 := by
      rw [← hfu, ← map_mul, Units.inv_mul, map_one]
    simpa [LaurentPolynomial.mul_T_assoc] using congrArg (· * LaurentPolynomial.T (-1)) hmul
  apply AlgHom.ext; intro p; induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [AlgHom.comp_apply, AlgHom.id_apply] at hp hq ⊢; rw [map_add, map_add, hp, hq]
  | C_mul_T n r =>
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    change f (LaurentPolynomial.eval₂ (algebraMap R S) u
      (LaurentPolynomial.C r * LaurentPolynomial.T n)) = _
    rw [LaurentPolynomial.eval₂_C_mul_T, map_mul, f.commutes, ← LaurentPolynomial.C_eq_algebraMap]
    congr 1; rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · rw [zpow_natCast, Units.val_pow_eq_pow_val, map_pow, hfu, LaurentPolynomial.T_pow, mul_one]
    · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, map_pow, hfu_inv,
        LaurentPolynomial.T_pow, mul_neg_one]

private def awayLaurentEquivAux {a : R} (c : NodeAlgebra R a)
    (φ : NodeAlgebra R a →ₐ[R] R[T;T⁻¹]) (hφc : φ c = LaurentPolynomial.T 1)
    (S : Type*) [CommRing S] [Algebra R S] [Algebra (NodeAlgebra R a) S]
    [IsScalarTower R (NodeAlgebra R a) S] [IsLocalization.Away c S]
    (hback : (laurentEvalAlgHom (R := R)
      (IsLocalization.Away.algebraMap_isUnit c (S := S)).unit).comp φ =
      IsScalarTower.toAlgHom R (NodeAlgebra R a) S) : S ≃ₐ[R] R[T;T⁻¹] :=
  have hu : ∀ m : Submonoid.powers c, IsUnit (φ m) := by
    rintro ⟨_, n, rfl⟩; rw [map_pow, hφc, LaurentPolynomial.T_pow, mul_one]
    exact LaurentPolynomial.isUnit_T n
  let fwd : S →ₐ[R] R[T;T⁻¹] :=
    { toRingHom := IsLocalization.lift hu
      commutes' := fun r ↦ by
        rw [IsScalarTower.algebraMap_apply R (NodeAlgebra R a) S r]
        exact (IsLocalization.lift_eq hu _).trans (φ.commutes r) }
  let u : Sˣ := (IsLocalization.Away.algebraMap_isUnit c (S := S)).unit
  AlgEquiv.ofAlgHom fwd (laurentEvalAlgHom u)
    (laurentEvalAlgHom_comp_lift_eq u fwd ((IsLocalization.lift_eq hu c).trans hφc)) (by
      apply AlgHom.toRingHom_injective; apply IsLocalization.ringHom_ext (Submonoid.powers c); ext z
      change laurentEvalAlgHom u (IsLocalization.lift hu (algebraMap (NodeAlgebra R a) S z)) = _
      rw [IsLocalization.lift_eq]; exact AlgHom.congr_fun hback z)

/-- Canonical `R`-algebra isomorphism `S ≃ₐ[R] R[T;T⁻¹]` for any localization `S` of
`NodeAlgebra R a` away from `coord a 0`. -/
def awayCoordZeroLaurentEquiv (a : R) (S : Type*) [CommRing S] [Algebra R S]
    [Algebra (NodeAlgebra R a) S] [IsScalarTower R (NodeAlgebra R a) S]
    [IsLocalization.Away (coord a 0) S] : S ≃ₐ[R] R[T;T⁻¹] :=
  awayLaurentEquivAux (coord a 0) (toLaurentCoordZero a) (lift_coord_zero _ _ _ _) S (by
    let u : Sˣ := (IsLocalization.Away.algebraMap_isUnit (coord a 0) (S := S)).unit
    have hu_val : (u : S) = algebraMap (NodeAlgebra R a) S (coord a 0) := rfl; ext
    · change LaurentPolynomial.eval₂ (algebraMap R S) u (toLaurentCoordZero a (coord a 0)) = _
      rw [toLaurentCoordZero, lift_coord_zero, LaurentPolynomial.eval₂_T, zpow_one, hu_val]; rfl
    · change LaurentPolynomial.eval₂ (algebraMap R S) u (toLaurentCoordZero a (coord a 1)) = _
      rw [toLaurentCoordZero, lift_coord_one, LaurentPolynomial.eval₂_C_mul_T, zpow_neg_one]
      refine u.mul_left_inj.mp ?_
      rw [mul_assoc, Units.inv_mul, mul_one, IsScalarTower.algebraMap_apply R (NodeAlgebra R a) S a,
        ← coord_zero_mul_coord_one, mul_comm (coord a 0), map_mul, hu_val]; rfl)

/-- `awayCoordZeroLaurentEquiv a S` sends the image of `coord a 0` to `T`. -/
@[simp] theorem awayCoordZeroLaurentEquiv_algebraMap_coord_zero (a : R) (S : Type*) [CommRing S]
    [Algebra R S] [Algebra (NodeAlgebra R a) S] [IsScalarTower R (NodeAlgebra R a) S]
    [IsLocalization.Away (coord a 0) S] : awayCoordZeroLaurentEquiv a S
      (algebraMap (NodeAlgebra R a) S (coord a 0)) = LaurentPolynomial.T 1 :=
  (IsLocalization.lift_eq _ (coord a 0)).trans (lift_coord_zero _ _ _ _)

/-- `awayCoordZeroLaurentEquiv a S` sends the image of `coord a 1` to `C a * T⁻¹`. -/
@[simp] theorem awayCoordZeroLaurentEquiv_algebraMap_coord_one (a : R) (S : Type*) [CommRing S]
    [Algebra R S] [Algebra (NodeAlgebra R a) S] [IsScalarTower R (NodeAlgebra R a) S]
    [IsLocalization.Away (coord a 0) S] : awayCoordZeroLaurentEquiv a S
      (algebraMap (NodeAlgebra R a) S (coord a 1)) =
      LaurentPolynomial.C a * LaurentPolynomial.T (-1) :=
  (IsLocalization.lift_eq _ (coord a 1)).trans (lift_coord_one _ _ _ _)

/-- The inverse `(awayCoordZeroLaurentEquiv a S).symm` sends `T^k` to the `k`-th power of the unit
image of `coord a 0`. -/
@[simp] theorem awayCoordZeroLaurentEquiv_symm_T (a : R) (S : Type*) [CommRing S]
    [Algebra R S] [Algebra (NodeAlgebra R a) S] [IsScalarTower R (NodeAlgebra R a) S]
    [IsLocalization.Away (coord a 0) S] (k : ℤ) :
    (awayCoordZeroLaurentEquiv a S).symm (LaurentPolynomial.T k) =
      (((IsLocalization.Away.algebraMap_isUnit (coord a 0) (S := S)).unit ^ k : Sˣ) : S) :=
  LaurentPolynomial.eval₂_T _ _ k

/-- Canonical `R`-algebra isomorphism `S ≃ₐ[R] R[T;T⁻¹]` for any localization `S` of
`NodeAlgebra R a` away from `coord a 1`. -/
def awayCoordOneLaurentEquiv (a : R) (S : Type*) [CommRing S] [Algebra R S]
    [Algebra (NodeAlgebra R a) S] [IsScalarTower R (NodeAlgebra R a) S]
    [IsLocalization.Away (coord a 1) S] : S ≃ₐ[R] R[T;T⁻¹] :=
  awayLaurentEquivAux (coord a 1) (toLaurentCoordOne a)
    (by simp [toLaurentCoordOne, toLaurentCoordZero]) S (by
      let u : Sˣ := (IsLocalization.Away.algebraMap_isUnit (coord a 1) (S := S)).unit
      have hu_val : (u : S) = algebraMap (NodeAlgebra R a) S (coord a 1) := rfl; ext
      · change LaurentPolynomial.eval₂ (algebraMap R S) u (toLaurentCoordOne a (coord a 0)) = _
        simp only [toLaurentCoordOne, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
          swapEquiv_coord_zero, toLaurentCoordZero, lift_coord_one, LaurentPolynomial.eval₂_C_mul_T,
          zpow_neg_one]
        refine u.mul_left_inj.mp ?_
        rw [mul_assoc, Units.inv_mul, mul_one,
          IsScalarTower.algebraMap_apply R (NodeAlgebra R a) S a, ← coord_zero_mul_coord_one,
          map_mul, hu_val]; rfl
      · change LaurentPolynomial.eval₂ (algebraMap R S) u (toLaurentCoordOne a (coord a 1)) = _
        simp only [toLaurentCoordOne, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, swapEquiv_coord_one,
          toLaurentCoordZero, lift_coord_zero, LaurentPolynomial.eval₂_T, zpow_one, hu_val]; rfl)

/-- `awayCoordOneLaurentEquiv a S` sends the image of `coord a 0` to `C a * T⁻¹`. -/
@[simp] theorem awayCoordOneLaurentEquiv_algebraMap_coord_zero (a : R) (S : Type*) [CommRing S]
    [Algebra R S] [Algebra (NodeAlgebra R a) S] [IsScalarTower R (NodeAlgebra R a) S]
    [IsLocalization.Away (coord a 1) S] : awayCoordOneLaurentEquiv a S
      (algebraMap (NodeAlgebra R a) S (coord a 0)) =
      LaurentPolynomial.C a * LaurentPolynomial.T (-1) :=
  (IsLocalization.lift_eq _ (coord a 0)).trans (by simp [toLaurentCoordOne, toLaurentCoordZero])

/-- `awayCoordOneLaurentEquiv a S` sends the image of `coord a 1` to `T`. -/
@[simp] theorem awayCoordOneLaurentEquiv_algebraMap_coord_one (a : R) (S : Type*) [CommRing S]
    [Algebra R S] [Algebra (NodeAlgebra R a) S] [IsScalarTower R (NodeAlgebra R a) S]
    [IsLocalization.Away (coord a 1) S] : awayCoordOneLaurentEquiv a S
      (algebraMap (NodeAlgebra R a) S (coord a 1)) = LaurentPolynomial.T 1 :=
  (IsLocalization.lift_eq _ (coord a 1)).trans (by simp [toLaurentCoordOne, toLaurentCoordZero])

/-- The inverse `(awayCoordOneLaurentEquiv a S).symm` sends `T^k` to the `k`-th power of the unit
image of `coord a 1`. -/
@[simp] theorem awayCoordOneLaurentEquiv_symm_T (a : R) (S : Type*) [CommRing S]
    [Algebra R S] [Algebra (NodeAlgebra R a) S] [IsScalarTower R (NodeAlgebra R a) S]
    [IsLocalization.Away (coord a 1) S] (k : ℤ) :
    (awayCoordOneLaurentEquiv a S).symm (LaurentPolynomial.T k) =
      (((IsLocalization.Away.algebraMap_isUnit (coord a 1) (S := S)).unit ^ k : Sˣ) : S) :=
  LaurentPolynomial.eval₂_T _ _ k

/-- When `a : R` is a unit, `coord a 0` is a unit in `NodeAlgebra R a`. -/
theorem isUnit_coord_zero_of_isUnit {a : R} (ha : IsUnit a) : IsUnit (coord a 0) :=
  isUnit_of_mul_isUnit_left ((coord_zero_mul_coord_one a).symm ▸ ha.map (algebraMap R _))

private lemma isLoc_away_of_isUnit {a : R} (ha : IsUnit a) :
    IsLocalization.Away (coord a 0) (NodeAlgebra R a) :=
  IsLocalization.away_of_isUnit_of_bijective _ (isUnit_coord_zero_of_isUnit ha)
    Function.bijective_id

/-- Global `R`-algebra isomorphism `NodeAlgebra R a ≃ₐ[R] R[T;T⁻¹]` when `a` is a unit of `R`. -/
def laurentEquivOfIsUnit {a : R} (ha : IsUnit a) : NodeAlgebra R a ≃ₐ[R] R[T;T⁻¹] :=
  let _ := isLoc_away_of_isUnit ha; awayCoordZeroLaurentEquiv a (NodeAlgebra R a)

/-- `laurentEquivOfIsUnit ha` sends `coord a 0` to `T`. -/
@[simp] theorem laurentEquivOfIsUnit_coord_zero {a : R} (ha : IsUnit a) :
    laurentEquivOfIsUnit ha (coord a 0) = LaurentPolynomial.T 1 := by
  let _ := isLoc_away_of_isUnit ha
  simpa only [laurentEquivOfIsUnit, Algebra.algebraMap_self, RingHom.id_apply] using
    awayCoordZeroLaurentEquiv_algebraMap_coord_zero a (NodeAlgebra R a)

/-- `laurentEquivOfIsUnit ha` sends `coord a 1` to `C a * T⁻¹`. -/
@[simp] theorem laurentEquivOfIsUnit_coord_one {a : R} (ha : IsUnit a) :
    laurentEquivOfIsUnit ha (coord a 1) = LaurentPolynomial.C a * LaurentPolynomial.T (-1) := by
  let _ := isLoc_away_of_isUnit ha
  simpa only [laurentEquivOfIsUnit, Algebra.algebraMap_self, RingHom.id_apply] using
    awayCoordZeroLaurentEquiv_algebraMap_coord_one a (NodeAlgebra R a)

/-- The inverse of `laurentEquivOfIsUnit ha` sends `T` to `coord a 0`. -/
theorem laurentEquivOfIsUnit_symm_T_one {a : R} (ha : IsUnit a) :
    (laurentEquivOfIsUnit ha).symm (LaurentPolynomial.T 1) = coord a 0 :=
  (laurentEquivOfIsUnit ha).injective (by simp)

/-- The inverse `(laurentEquivOfIsUnit ha).symm` sends `T^k` to the `k`-th power of the unit
`coord a 0`. -/
@[simp] theorem laurentEquivOfIsUnit_symm_T {a : R} (ha : IsUnit a) (k : ℤ) :
    (laurentEquivOfIsUnit ha).symm (LaurentPolynomial.T k) =
      (((isUnit_coord_zero_of_isUnit ha).unit ^ k : (NodeAlgebra R a)ˣ) : NodeAlgebra R a) := by
  let _ := isLoc_away_of_isUnit ha
  have hu : (IsLocalization.Away.algebraMap_isUnit (coord a 0) (S := NodeAlgebra R a)).unit =
      (isUnit_coord_zero_of_isUnit ha).unit := by ext; rfl
  simpa only [laurentEquivOfIsUnit, hu] using awayCoordZeroLaurentEquiv_symm_T a (NodeAlgebra R a) k

/-- Base-change `NodeAlgebra.map a` sends `signedMonomial a k` to
`signedMonomial (algebraMap R S a) k`. -/
@[simp] theorem map_signedMonomial {S : Type*} [CommRing S] [Algebra R S] (a : R) (k : ℤ) :
    TauCeti.NodeAlgebra.map a (signedMonomial a k) = signedMonomial (algebraMap R S a) k := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩ <;> simp

private lemma finsuppEquiv_map {S : Type*} [CommRing S] [Algebra R S] (a : R)
    (z : NodeAlgebra R a) : finsuppEquiv (algebraMap R S a)
      (TauCeti.NodeAlgebra.map (S := S) a z) =
      (finsuppEquiv a z).mapRange (algebraMap R S) (map_zero _) := by
  conv_lhs => rw [← (monomialBasis a).linearCombination_repr z]
  rw [monomialBasis_repr_eq]; induction (finsuppEquiv a z) using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg, Finsupp.mapRange_add (map_add _)]
  | single k r =>
    rw [Finsupp.linearCombination_single, coe_monomialBasis, Algebra.smul_def, map_mul,
      map_algebraMap, map_signedMonomial, ← Algebra.smul_def, map_smul,
      finsuppEquiv_signedMonomial, Finsupp.mapRange_single, Finsupp.smul_single, smul_eq_mul,
      mul_one]

/-- Base-change injectivity: if `algebraMap R S` is injective, then `NodeAlgebra.map a` is
injective. -/
theorem map_injective_of_injective {S : Type*} [CommRing S] [Algebra R S] (a : R)
    (hRS : Function.Injective (algebraMap R S)) :
    Function.Injective (TauCeti.NodeAlgebra.map (S := S) a) := by
  rw [injective_iff_map_eq_zero]; intro z hz; apply (finsuppEquiv a).injective; rw [map_zero]; ext k
  rw [Finsupp.zero_apply]; apply hRS; rw [map_zero]
  have hk := congrArg (fun f : ℤ →₀ S ↦ f k) (finsuppEquiv_map (S := S) a z)
  rwa [hz, map_zero, Finsupp.zero_apply, Finsupp.mapRange_apply, eq_comm] at hk

private lemma isReduced_polynomial {A : Type*} [CommRing A] [IsReduced A] : IsReduced A[X] :=
  (isReduced_iff_pow_one_lt 2 one_lt_two).mpr fun f hf ↦ by
    ext n; rw [coeff_zero]; refine (Ideal.mem_bot (R := A)).mp ?_
    rw [← Ideal.zero_eq_bot, ← nilradical_eq_zero (R := A), nilradical_eq_sInf]
    refine Ideal.mem_sInf.mpr fun P hP ↦ ?_; have : P.IsPrime := hP
    have hzero : f.map (Ideal.Quotient.mk P) = 0 :=
      IsNilpotent.eq_zero ⟨2, by rw [← Polynomial.map_pow, hf, Polynomial.map_zero]⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using congrArg (fun g ↦ g.coeff n) hzero)

private lemma isReduced_of_field {F : Type*} [Field F] (c : F) : IsReduced (NodeAlgebra F c) := by
  by_cases hc : c = 0; · subst hc; exact isReduced_of_injective _ (branchMap_injective F)
  exact isReduced_of_injective _ (laurentEquivOfIsUnit (IsUnit.mk0 c hc)).injective

/-- Over any reduced commutative ring `R`, `NodeAlgebra R a` is reduced for every `a : R`. -/
scoped instance instIsReduced [IsReduced R] (a : R) : IsReduced (NodeAlgebra R a) :=
  (isReduced_iff_pow_one_lt 2 one_lt_two).mpr fun z hz ↦ (finsuppEquiv a).injective <| by
    rw [map_zero]; ext k; rw [Finsupp.zero_apply]; refine (Ideal.mem_bot (R := R)).mp ?_
    rw [← Ideal.zero_eq_bot, ← nilradical_eq_zero (R := R), nilradical_eq_sInf]
    refine Ideal.mem_sInf.mpr fun P hP ↦ ?_; have : P.IsPrime := hP
    let K := FractionRing (R ⧸ P); let π := (algebraMap (R ⧸ P) K).comp (Ideal.Quotient.mk P)
    let _ : Algebra R K := π.toAlgebra
    have : IsReduced (NodeAlgebra K (algebraMap R K a)) := isReduced_of_field _
    have hmap0 : map (S := K) a z = 0 := IsNilpotent.eq_zero ⟨2, by rw [← map_pow, hz, map_zero]⟩
    have hk := congrArg (fun f : ℤ →₀ K ↦ f k) (finsuppEquiv_map (S := K) a z)
    rw [hmap0, map_zero, Finsupp.zero_apply, Finsupp.mapRange_apply] at hk
    have hπ : π (finsuppEquiv a z k) = 0 := hk.symm
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      (IsFractionRing.injective (R ⧸ P) K (hπ.trans (map_zero _).symm))

/-- `NodeAlgebra R a` is reduced if and only if `R` is reduced. -/
theorem isReduced_iff (a : R) : IsReduced (NodeAlgebra R a) ↔ IsReduced R :=
  ⟨fun _ ↦ isReduced_of_injective (algebraMap R (NodeAlgebra R a)) (algebraMap_injective a),
    fun _ ↦ inferInstance⟩

/-- `NodeAlgebra R a` is an integral domain if and only if `R` is an integral domain and `a ≠ 0`. -/
theorem isDomain_iff (a : R) : IsDomain (NodeAlgebra R a) ↔ IsDomain R ∧ a ≠ 0 := by
  refine ⟨fun hD ↦ ?_, fun ⟨hR, ha⟩ ↦ ?_⟩
  · have hR : IsDomain R := Function.Injective.isDomain (algebraMap R _) (algebraMap_injective a)
    refine ⟨hR, fun ha0 ↦ ?_⟩; subst ha0
    have hmul : coord (0 : R) 0 * coord (0 : R) 1 = 0 := by rw [coord_zero_mul_coord_one, map_zero]
    have hne (k : ℤ) : signedMonomial (0 : R) k ≠ 0 := fun hc ↦ (zero_ne_one (α := R)) <| by
      have h1 := congrArg (fun f : ℤ →₀ R ↦ f k) (finsuppEquiv_signedMonomial (0 : R) k)
      rwa [hc, map_zero, Finsupp.zero_apply, Finsupp.single_eq_same] at h1
    exact (mul_eq_zero.mp hmul).elim (by simpa using hne 1) (by simpa using hne (-1))
  · let K := FractionRing R
    have haK : algebraMap R K a ≠ 0 :=
      fun h0 ↦ ha (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
    have : IsDomain (NodeAlgebra K (algebraMap R K a)) :=
      Function.Injective.isDomain (laurentEquivOfIsUnit (IsUnit.mk0 _ haK)).toRingHom
        (laurentEquivOfIsUnit (IsUnit.mk0 _ haK)).injective
    exact Function.Injective.isDomain (map (S := K) a)
      (map_injective_of_injective a (IsFractionRing.injective R K))
end LaurentAndPermanence

/-! ### Split-node branch quotients, minimal primes, and seminormality -/

section SplitNode
variable {R : Type*} [CommRing R]

private def fstBranchHom : NodeAlgebra R 0 →ₐ[R] R[X] := (AlgHom.fst R R[X] R[X]).comp (branchMap R)

private def sndBranchHom : NodeAlgebra R 0 →ₐ[R] R[X] := (AlgHom.snd R R[X] R[X]).comp (branchMap R)

private lemma fstBranchHom_aeval (p : R[X]) :
    fstBranchHom (Polynomial.aeval (coord (0 : R) 0) p) = p := AlgHom.congr_fun
  (by ext; simp [fstBranchHom] :
    (fstBranchHom (R := R)).comp (Polynomial.aeval (coord (0 : R) 0)) = AlgHom.id R R[X]) p

private lemma fstBranchHom_surjective : Function.Surjective (fstBranchHom (R := R)) :=
  fun p ↦ ⟨_, fstBranchHom_aeval p⟩

private lemma sndBranchHom_surjective : Function.Surjective (sndBranchHom (R := R)) := fun p ↦
  ⟨Polynomial.aeval (coord (0 : R) 1) p, AlgHom.congr_fun (by ext; simp [sndBranchHom] :
    (sndBranchHom (R := R)).comp (Polynomial.aeval (coord (0 : R) 1)) = AlgHom.id R R[X]) p⟩

private lemma ker_sndBranchHom :
    RingHom.ker (sndBranchHom (R := R)).toRingHom = Ideal.span {coord (0 : R) 0} := by
  apply le_antisymm
  · intro z hz; rw [RingHom.mem_ker] at hz; let p : R[X] := fstBranchHom z
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr
      (show p.coeff 0 = 0 by simpa using (mem_range_branchMap_iff R (p, 0)).mp ⟨z, Prod.ext rfl hz⟩)
    have hzeq : z = Polynomial.aeval (coord (0 : R) 0) q * coord (0 : R) 0 :=
      branchMap_injective R <| Prod.ext
        (by have haev : (branchMap R (Polynomial.aeval (coord (0 : R) 0) q)).1 = q :=
              fstBranchHom_aeval q
            rw [map_mul, Prod.fst_mul, haev, branchMap_coord_zero]; exact hq.trans (mul_comm _ _))
        (by rw [map_mul, Prod.snd_mul, branchMap_coord_zero]; exact hz.trans (mul_zero _).symm)
    exact hzeq ▸ Ideal.mem_span_singleton.mpr ⟨Polynomial.aeval (coord (0 : R) 0) q, mul_comm _ _⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    simp [sndBranchHom]

private lemma ker_fstBranchHom :
    RingHom.ker (fstBranchHom (R := R)).toRingHom = Ideal.span {coord (0 : R) 1} := by
  ext z; have hz : (fstBranchHom (R := R)).toRingHom z =
      (sndBranchHom (R := R)).toRingHom (swapEquiv (0 : R) z) := by
    change (branchMap R z).1 = (branchMap R (swapEquiv (0 : R) z)).2; rw [branchMap_swapEquiv]; rfl
  rw [RingHom.mem_ker, hz, ← RingHom.mem_ker, ker_sndBranchHom, Ideal.mem_span_singleton,
    Ideal.mem_span_singleton]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨swapEquiv (0 : R) w, (swapEquiv (0 : R)).injective
      (by rw [map_mul, swapEquiv_coord_one, swapEquiv_apply_swapEquiv, hw])⟩,
    fun ⟨w, hw⟩ ↦ ⟨swapEquiv (0 : R) w, by rw [hw, map_mul, swapEquiv_coord_one]⟩⟩

/-- Canonical `R`-algebra isomorphism `(NodeAlgebra R 0 ⧸ Ideal.span {coord 0 0}) ≃ₐ[R] R[X]`. -/
def quotientSpanCoordZeroEquiv : (NodeAlgebra R 0 ⧸ Ideal.span {coord (0 : R) 0}) ≃ₐ[R] R[X] :=
  (Ideal.quotientEquivAlgOfEq R ker_sndBranchHom.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective sndBranchHom_surjective)

/-- `quotientSpanCoordZeroEquiv` sends the class of `coord 0 1` to `X`. -/
@[simp] theorem quotientSpanCoordZeroEquiv_mk_coord_one : quotientSpanCoordZeroEquiv
    (Ideal.Quotient.mk (Ideal.span {coord (0 : R) 0}) (coord (0 : R) 1)) = X := by
  change sndBranchHom (coord (0 : R) 1) = X; simp [sndBranchHom]

/-- The inverse `quotientSpanCoordZeroEquiv.symm` sends `X` to the class of `coord 0 1`. -/
@[simp] theorem quotientSpanCoordZeroEquiv_symm_X : (quotientSpanCoordZeroEquiv (R := R)).symm X =
    Ideal.Quotient.mk (Ideal.span {coord (0 : R) 0}) (coord (0 : R) 1) :=
  quotientSpanCoordZeroEquiv.injective (by simp)

/-- Canonical `R`-algebra isomorphism `(NodeAlgebra R 0 ⧸ Ideal.span {coord 0 1}) ≃ₐ[R] R[X]`. -/
def quotientSpanCoordOneEquiv : (NodeAlgebra R 0 ⧸ Ideal.span {coord (0 : R) 1}) ≃ₐ[R] R[X] :=
  (Ideal.quotientEquivAlgOfEq R ker_fstBranchHom.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective fstBranchHom_surjective)

/-- `quotientSpanCoordOneEquiv` sends the class of `coord 0 0` to `X`. -/
@[simp] theorem quotientSpanCoordOneEquiv_mk_coord_zero : quotientSpanCoordOneEquiv
    (Ideal.Quotient.mk (Ideal.span {coord (0 : R) 1}) (coord (0 : R) 0)) = X := by
  change fstBranchHom (coord (0 : R) 0) = X; simp [fstBranchHom]

/-- The inverse `quotientSpanCoordOneEquiv.symm` sends `X` to the class of `coord 0 0`. -/
@[simp] theorem quotientSpanCoordOneEquiv_symm_X : (quotientSpanCoordOneEquiv (R := R)).symm X =
    Ideal.Quotient.mk (Ideal.span {coord (0 : R) 1}) (coord (0 : R) 0) :=
  quotientSpanCoordOneEquiv.injective (by simp)

/-- In `NodeAlgebra R 0`, `(x) ⊓ (y) = ⊥`. -/
@[simp] theorem span_coord_zero_inf_span_coord_one :
    Ideal.span {coord (0 : R) 0} ⊓ Ideal.span {coord (0 : R) 1} = ⊥ := by
  rw [← ker_sndBranchHom, ← ker_fstBranchHom]; ext z
  simp only [Ideal.mem_inf, RingHom.mem_ker, Ideal.mem_bot]
  exact ⟨fun ⟨h2, h1⟩ ↦ branchMap_injective R (by rw [map_zero]; exact Prod.ext h1 h2),
    fun h ↦ by simp [h]⟩

/-- In `NodeAlgebra R 0`, `(x) ⊔ (y) = jacobianIdeal 0`. -/
@[simp] theorem span_coord_zero_sup_span_coord_one :
    Ideal.span {coord (0 : R) 0} ⊔ Ideal.span {coord (0 : R) 1} = jacobianIdeal (0 : R) := by
  rw [jacobianIdeal_def, Ideal.span_insert]

section SplitNodeDomain
variable [IsDomain R]
/-- Over an integral domain `R`, each `(coord 0 i)` in `NodeAlgebra R 0` is prime. -/
theorem isPrime_span_coord (i : Fin 2) : (Ideal.span {coord (0 : R) i}).IsPrime := by
  fin_cases i
  · change (Ideal.span {coord (0 : R) 0}).IsPrime; rw [← Ideal.Quotient.isDomain_iff_prime]
    exact Function.Injective.isDomain quotientSpanCoordZeroEquiv.toRingHom
      quotientSpanCoordZeroEquiv.injective
  · change (Ideal.span {coord (0 : R) 1}).IsPrime; rw [← Ideal.Quotient.isDomain_iff_prime]
    exact Function.Injective.isDomain quotientSpanCoordOneEquiv.toRingHom
      quotientSpanCoordOneEquiv.injective

private lemma span_coord_not_le_zero :
    ¬ Ideal.span {coord (0 : R) 1} ≤ Ideal.span {coord (0 : R) 0} := fun hle ↦
  (Polynomial.X_ne_zero (R := R))
    (by simpa [← ker_sndBranchHom, sndBranchHom] using hle (Ideal.subset_span rfl))

private lemma span_coord_not_le_one :
    ¬ Ideal.span {coord (0 : R) 0} ≤ Ideal.span {coord (0 : R) 1} := fun hle ↦
  (Polynomial.X_ne_zero (R := R))
    (by simpa [← ker_fstBranchHom, fstBranchHom] using hle (Ideal.subset_span rfl))

/-- Over an integral domain `R`, `(coord 0 0) ≠ (coord 0 1)` in `NodeAlgebra R 0`. -/
theorem span_coord_zero_ne_span_coord_one :
    Ideal.span {coord (0 : R) 0} ≠ Ideal.span {coord (0 : R) 1} :=
  fun heq ↦ span_coord_not_le_one heq.le

/-- Over an integral domain `R`, `minimalPrimes (NodeAlgebra R 0) = {(x), (y)}`. -/
theorem minimalPrimes_eq : minimalPrimes (NodeAlgebra R 0) =
    {Ideal.span {coord (0 : R) 0}, Ideal.span {coord (0 : R) 1}} := by
  have hle_or : ∀ p : Ideal (NodeAlgebra R 0), p.IsPrime →
      Ideal.span {coord (0 : R) 0} ≤ p ∨ Ideal.span {coord (0 : R) 1} ≤ p := fun p hp ↦ by
    have hxy : coord (0 : R) 0 * coord (0 : R) 1 ∈ p := by
      rw [coord_zero_mul_coord_one, map_zero]; exact p.zero_mem
    exact (hp.mem_or_mem hxy).imp (fun hx ↦ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))
      (fun hy ↦ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hy))
  ext p; simp only [minimalPrimes, Set.mem_ofPred_eq, IsMinimalPrime, Ideal.IsMinimalPrime,
    Minimal, bot_le, and_true, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hp, hmin⟩ ↦ (hle_or p hp).imp
      (fun h0 ↦ le_antisymm (hmin (isPrime_span_coord 0) h0) h0)
      (fun h1 ↦ le_antisymm (hmin (isPrime_span_coord 1) h1) h1), fun h ↦ ?_⟩
  rcases h with rfl | rfl
  · exact ⟨isPrime_span_coord 0, fun q hq hq0 ↦
      (hle_or q hq).resolve_right fun h1 ↦ span_coord_not_le_zero (h1.trans hq0)⟩
  · exact ⟨isPrime_span_coord 1, fun q hq hq1 ↦
      (hle_or q hq).resolve_left fun h0 ↦ span_coord_not_le_one (h0.trans hq1)⟩
end SplitNodeDomain

/-- If `NodeAlgebra R 0` is intrinsically seminormal, then `R` is intrinsically seminormal. -/
theorem isSeminormal_of_nodeAlgebra (h : IsSeminormal (NodeAlgebra R 0)) : IsSeminormal R := by
  have : IsReduced (NodeAlgebra R 0) := h.toIsReduced
  have : IsReduced R := (isReduced_iff (0 : R)).mp inferInstance
  refine ⟨fun {b c} hbc ↦ ?_⟩; obtain ⟨z, hz2, hz3⟩ := h.exists_sq_eq_and_cube_eq
    (show (algebraMap R (NodeAlgebra R 0) b) ^ 3 = (algebraMap R (NodeAlgebra R 0) c) ^ 2 by
      rw [← map_pow, ← map_pow, hbc])
  exact ⟨nodeValue R z, by simpa [map_pow] using congrArg (nodeValue R) hz2,
    by simpa [map_pow] using congrArg (nodeValue R) hz3⟩

/-- Over any reduced commutative ring `R`, `NodeAlgebra R 0` is seminormal in `R[X] × R[X]` along
`branchMap R`. -/
theorem isSeminormalIn_branchMap [IsReduced R] :
    let _ : Algebra (NodeAlgebra R 0) (R[X] × R[X]) := (branchMap R).toRingHom.toAlgebra
    IsSeminormalIn (NodeAlgebra R 0) (R[X] × R[X]) := by
  let _ : Algebra (NodeAlgebra R 0) (R[X] × R[X]) := (branchMap R).toRingHom.toAlgebra
  refine ⟨branchMap_injective R, fun {w} ⟨b, hb⟩ ⟨c, hc⟩ ↦ ?_⟩
  have hw2 : (w.1.coeff 0) ^ 2 = (w.2.coeff 0) ^ 2 := by
    simpa only [Prod.pow_fst, Prod.pow_snd, coeff_zero_eq_eval_zero, eval_pow] using
      (mem_range_branchMap_iff R (w ^ 2)).mp ⟨b, hb⟩
  have hw3 : (w.1.coeff 0) ^ 3 = (w.2.coeff 0) ^ 3 := by
    simpa only [Prod.pow_fst, Prod.pow_snd, coeff_zero_eq_eval_zero, eval_pow] using
      (mem_range_branchMap_iff R (w ^ 3)).mp ⟨c, hc⟩
  exact (mem_range_branchMap_iff R w).mpr (eq_of_sq_eq_of_cube_eq hw2 hw3)

/-- Whenever `R[X]` is intrinsically seminormal, `NodeAlgebra R 0` is intrinsically seminormal. -/
theorem isSeminormal_of_polynomial (h : IsSeminormal R[X]) : IsSeminormal (NodeAlgebra R 0) := by
  have : IsReduced R[X] := h.toIsReduced
  have : IsReduced R := isReduced_of_injective Polynomial.C Polynomial.C_injective
  have hprod : IsSeminormal (R[X] × R[X]) := isSeminormal_prod_iff.mpr ⟨h, h⟩
  let _ : Algebra (NodeAlgebra R 0) (R[X] × R[X]) := (branchMap R).toRingHom.toAlgebra
  have hrel : IsSeminormalIn (NodeAlgebra R 0) (R[X] × R[X]) := isSeminormalIn_branchMap
  refine ⟨fun {u v} huv ↦ ?_⟩; obtain ⟨w, hw2, hw3⟩ := hprod.exists_sq_eq_and_cube_eq
    (show (branchMap R u) ^ 3 = (branchMap R v) ^ 2 by rw [← map_pow, ← map_pow, huv])
  obtain ⟨z, hz⟩ := hrel.mem_range_of_sq_mem_of_cube_mem ⟨u, hw2.symm⟩ ⟨v, hw3.symm⟩
  have hz' : branchMap R z = w := hz
  exact ⟨z, branchMap_injective R (by rw [map_pow, hz', hw2]),
    branchMap_injective R (by rw [map_pow, hz', hw3])⟩

private theorem isSeminormal_polynomial_of_finite_minimalPrimes [IsReduced R]
    [IsIntegrallyClosed R] (hfin : (minimalPrimes R).Finite) : IsSeminormal R[X] := by
  classical have : IsReduced R[X] := isReduced_polynomial
  let K := FractionRing R; have hRK : Function.Injective (algebraMap R K) :=
    IsFractionRing.injective R K
  have : IsReduced K := IsLocalization.isReduced R⁰ K
  have hmap_min := IsLocalization.minimalPrimes_map R⁰ K (⊥ : Ideal R)
  rw [Ideal.map_bot] at hmap_min
  have hminK : ∀ (P : Ideal K) [P.IsPrime], P ∈ minimalPrimes K := fun P _ ↦
    (Set.ext_iff.mp hmap_min P).mpr <|
      (Ideal.mem_minimalPrimes_iff_disjoint_nonZeroDivisors hfin).mpr
        ((IsLocalization.isPrime_iff_isPrime_disjoint R⁰ K P).mp ‹_›).2.symm
  have hmaxK : ∀ P ∈ minimalPrimes K, P.IsMaximal := fun P hP ↦ by
    have : P.IsPrime := hP.isPrime; obtain ⟨M, hM, hPM⟩ := P.exists_le_maximal ‹P.IsPrime›.ne_top
    have : M.IsPrime := hM.isPrime; rwa [le_antisymm hPM ((hminK M).2 ⟨‹P.IsPrime›, bot_le⟩ hPM)]
  have hfinK : (minimalPrimes K).Finite := Set.Finite.of_injOn (f := Ideal.comap (algebraMap R K))
    (fun P hP ↦ (Set.ext_iff.mp hmap_min P).mp hP)
    (fun P hP Q hQ heq ↦ congrArg Subtype.val <| (IsLocalization.orderIsoOfPrime R⁰ K).injective
      (a₁ := ⟨P, hP.isPrime⟩) (a₂ := ⟨Q, hQ.isPrime⟩) (Subtype.ext heq)) hfin
  let S := hfinK.toFinset
  have hcop : Pairwise fun (P Q : S) ↦ IsCoprime P.1 Q.1 := fun P Q hPQ ↦
    Ideal.isCoprime_iff_sup_eq.mpr <| Ideal.IsMaximal.coprime_of_ne
      (hmaxK P.1 (hfinK.mem_toFinset.mp P.2)) (hmaxK Q.1 (hfinK.mem_toFinset.mp Q.2))
      (Subtype.coe_ne_coe.mpr hPQ)
  have hinf : (⨅ P : S, P.1) = (⊥ : Ideal K) := by
    ext x; simp only [Ideal.mem_iInf]
    refine ⟨fun hx ↦ ?_, fun hx P ↦ (Ideal.mem_bot.mp hx) ▸ P.1.zero_mem⟩
    rw [← Ideal.zero_eq_bot, ← nilradical_eq_zero (R := K), nilradical, ← Ideal.sInf_minimalPrimes]
    exact Ideal.mem_sInf.mpr fun P hP ↦ hx ⟨P, hfinK.mem_toFinset.mpr hP⟩
  let eK : K ≃+* (∀ P : S, K ⧸ P.1) := (RingEquiv.quotientBot K).symm.trans
    ((Ideal.quotEquivOfEq hinf.symm).trans (Ideal.quotientInfRingEquivPiQuotient _ hcop))
  refine ⟨fun {b c} hbc ↦ ?_⟩
  let πK (P : S) : K →+* K ⧸ P.1 := (Pi.evalRingHom (fun I : S ↦ K ⧸ I.1) P).comp eK.toRingHom
  have hexP : ∀ P : S, ∃ q : (K ⧸ P.1)[X], q ^ 2 = b.map ((πK P).comp (algebraMap R K)) ∧
      q ^ 3 = c.map ((πK P).comp (algebraMap R K)) := fun P ↦ by
    have : P.1.IsMaximal := hmaxK P.1 (hfinK.mem_toFinset.mp P.2)
    let _ : Field (K ⧸ P.1) := Ideal.Quotient.field P.1
    exact IsIntegrallyClosed.isSeminormal.exists_sq_eq_and_cube_eq
      (by rw [← Polynomial.map_pow, ← Polynomial.map_pow, hbc])
  choose q hq2 hq3 using hexP
  have hq_deg : ∀ (P : S) (n : ℕ), b.natDegree < n → (q P).coeff n = 0 := fun P n hn ↦ by
    have : P.1.IsMaximal := hmaxK P.1 (hfinK.mem_toFinset.mp P.2)
    let _ : Field (K ⧸ P.1) := Ideal.Quotient.field P.1
    by_cases hq0 : q P = 0; · simp [hq0]
    refine coeff_eq_zero_of_natDegree_lt ?_
    have h2 : 2 * (q P).natDegree = (q P ^ 2).natDegree :=
      (natDegree_pow' (by simpa using hq0)).symm
    have hle : (q P ^ 2).natDegree ≤ b.natDegree := hq2 P ▸ natDegree_map_le; omega
  let Q : K[X] := ∑ n ∈ Finset.range (b.natDegree + 1),
    Polynomial.monomial n (eK.symm (fun P ↦ (q P).coeff n))
  have hQ_map : ∀ P : S, Q.map (πK P) = q P := fun P ↦ by
    ext n; rw [coeff_map, ← lcoeff_apply, map_sum]
    simp only [lcoeff_apply, coeff_monomial, Finsupp.single_apply]
    by_cases hn : n ≤ b.natDegree
    · rw [Finset.sum_eq_single n (fun _ _ hin ↦ by simp [hin])
        (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) h)]; simp [πK]
    · have h0 : ∀ i ∈ Finset.range (b.natDegree + 1),
          (if i = n then eK.symm (fun P ↦ (q P).coeff i) else 0) = 0 := fun i hi ↦ by
        simp [show i ≠ n by have := Finset.mem_range.mp hi; omega]
      rw [Finset.sum_eq_zero h0, map_zero, hq_deg P n (Nat.lt_of_not_ge hn)]
  have hQ_pow : ∀ {k : ℕ} {p : R[X]}, (∀ P : S, q P ^ k = p.map ((πK P).comp (algebraMap R K))) →
      Q ^ k = p.map (algebraMap R K) := fun {k p} hp ↦ by
    ext n; refine eK.injective (_root_.funext fun P ↦ ?_); have h := congrArg (·.coeff n) (hp P)
    change πK P ((Q ^ k).coeff n) = πK P ((p.map (algebraMap R K)).coeff n)
    rwa [← coeff_map, Polynomial.map_pow, hQ_map P, ← coeff_map, Polynomial.map_map]
  have hQ2 := hQ_pow hq2; have hQ3 := hQ_pow hq3
  let _ : Algebra R[X] K[X] := (Polynomial.mapRingHom (algebraMap R K)).toAlgebra
  have hQ_int : IsIntegral R[X] Q := ⟨X ^ 2 - C b, monic_X_pow_sub_C b (by norm_num), by
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C]
    change Q ^ 2 - b.map (algebraMap R K) = 0; rw [hQ2, sub_self]⟩
  obtain ⟨a, ha⟩ := (Q.lifts_iff_coeff_lifts (f := algebraMap R K)).mpr fun n ↦
    (isIntegrallyClosed_iff K).mp inferInstance (IsIntegral.coeff hQ_int n)
  have ha' : a.map (algebraMap R K) = Q := ha
  exact ⟨a, Polynomial.map_injective _ hRK (by rw [Polynomial.map_pow, ha', hQ2]),
    Polynomial.map_injective _ hRK (by rw [Polynomial.map_pow, ha', hQ3])⟩

/-- Over any reduced integrally closed ring `R` with `(minimalPrimes R).Finite`, `NodeAlgebra R 0`
is intrinsically seminormal. -/
theorem isSeminormal_of_isIntegrallyClosed_of_finite_minimalPrimes [IsReduced R]
    [IsIntegrallyClosed R] (hfin : (minimalPrimes R).Finite) : IsSeminormal (NodeAlgebra R 0) :=
  isSeminormal_of_polynomial (isSeminormal_polynomial_of_finite_minimalPrimes hfin)

/-- Over any reduced Noetherian integrally closed ring `R`, `NodeAlgebra R 0` is seminormal. -/
theorem isSeminormal_of_isIntegrallyClosed [IsNoetherianRing R] [IsReduced R]
    [IsIntegrallyClosed R] : IsSeminormal (NodeAlgebra R 0) :=
  isSeminormal_of_isIntegrallyClosed_of_finite_minimalPrimes
    (minimalPrimes.finite_of_isNoetherianRing R)

/-- Over any integrally closed integral domain `R`, `NodeAlgebra R 0` is seminormal. -/
theorem isSeminormal_of_domain_isIntegrallyClosed [IsDomain R] [IsIntegrallyClosed R] :
    IsSeminormal (NodeAlgebra R 0) := isSeminormal_of_polynomial IsIntegrallyClosed.isSeminormal
end SplitNode

/-! ### Non-vacuity, separation, and counterexample witnesses -/

section Witnesses
/-- `NodeAlgebra ℤ 1` is an integral domain (`1 : ℤ` is a unit). -/
theorem isDomain_nodeAlgebra_int_one : IsDomain (NodeAlgebra ℤ 1) :=
  (isDomain_iff (1 : ℤ)).mpr ⟨inferInstance, one_ne_zero⟩

/-- `NodeAlgebra ℤ 2` is an integral domain with non-unit smoothing parameter `¬ IsUnit (2 : ℤ)`. -/
theorem isDomain_nodeAlgebra_int_two : IsDomain (NodeAlgebra ℤ 2) ∧ ¬ IsUnit (2 : ℤ) :=
  ⟨(isDomain_iff (2 : ℤ)).mpr ⟨inferInstance, by decide⟩,
    fun ⟨u, hu⟩ ↦ by rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num at hu⟩

/-- `NodeAlgebra ℚ 0` is reduced and nontrivial, yet is not an integral domain. -/
theorem not_isDomain_nodeAlgebra_rat_zero :
    IsReduced (NodeAlgebra ℚ 0) ∧ Nontrivial (NodeAlgebra ℚ 0) ∧ ¬ IsDomain (NodeAlgebra ℚ 0) :=
  ⟨inferInstance, inferInstance, fun h ↦ ((isDomain_iff (0 : ℚ)).mp h).2 rfl⟩

/-- `NodeAlgebra (ZMod 4) 0` is nontrivial and not reduced. -/
theorem not_isReduced_nodeAlgebra_zmod_four_zero :
    Nontrivial (NodeAlgebra (ZMod 4) 0) ∧ ¬ IsReduced (NodeAlgebra (ZMod 4) 0) :=
  have : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  ⟨inferInstance, fun h ↦ not_isReduced_zmod_four ((isReduced_iff (0 : ZMod 4)).mp h)⟩

/-- Non-Noetherian reduced commutative subring of `ℚ[X] × (ℕ → ℚ)` witnessing that integral
closedness in `FractionRing` without finiteness of minimal primes does not imply seminormality. -/
def cuspidalTailSubring : Subring (ℚ[X] × (ℕ → ℚ)) where
  carrier := {z | z.1 ∈ cuspidalRatSubalgebra ∧ ∀ᶠ k in cofinite, z.2 k = z.1.eval 0}
  mul_mem' := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦
    ⟨mul_mem ha1 hb1, by filter_upwards [ha2, hb2] with _ h1 h2; simp [h1, h2]⟩
  one_mem' := ⟨one_mem _, by simp⟩
  add_mem' := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦
    ⟨add_mem ha1 hb1, by filter_upwards [ha2, hb2] with _ h1 h2; simp [h1, h2]⟩
  zero_mem' := ⟨zero_mem _, by simp⟩
  neg_mem' := fun ⟨ha1, ha2⟩ ↦ ⟨neg_mem ha1, by filter_upwards [ha2] with _ h; simp [h]⟩

/-- `cuspidalTailSubring` is reduced. -/
instance instIsReducedCuspidalTailSubring : IsReduced cuspidalTailSubring :=
  isReduced_of_injective cuspidalTailSubring.subtype Subtype.val_injective

private lemma isIntegral_div_of_hom {A B K : Type*} [CommRing A] [CommRing B] [Field K]
    [Algebra B K] (f : A →+* B) {a d : A} (hd : algebraMap B K (f d) ≠ 0) {P : A[X]}
    (hPm : P.Monic)
    (hrel : ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * d ^ (P.natDegree - i) * a ^ i = 0) :
    IsIntegral B (algebraMap B K (f a) / algebraMap B K (f d)) := by
  let q : K := algebraMap B K (f a) / algebraMap B K (f d)
  have hqd : q * algebraMap B K (f d) = algebraMap B K (f a) := div_mul_cancel₀ _ hd
  refine ⟨P.map f, hPm.map f, mul_right_cancel₀ (pow_ne_zero P.natDegree hd) ?_⟩
  rw [zero_mul, eval₂_map, eval₂_eq_sum_range, Finset.sum_mul]
  have h0 := congrArg (algebraMap B K ∘ f) hrel
  simp only [Function.comp_apply, map_sum, map_mul, map_pow, map_zero] at h0
  rw [← h0]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : (algebraMap B K (f d)) ^ P.natDegree =
      (algebraMap B K (f d)) ^ i * (algebraMap B K (f d)) ^ (P.natDegree - i) := by
    rw [← pow_add, Nat.add_sub_of_le him]
  have hqpow : q ^ i * (algebraMap B K (f d)) ^ i = (algebraMap B K (f a)) ^ i := by
    rw [← mul_pow, hqd]
  rw [hpow]; linear_combination (algebraMap B K (f (P.coeff i))) *
    (algebraMap B K (f d)) ^ (P.natDegree - i) * hqpow

/-- `cuspidalTailSubring` is integrally closed in `FractionRing cuspidalTailSubring`. -/
theorem isIntegrallyClosed_cuspidalTailSubring : IsIntegrallyClosed cuspidalTailSubring := by
  rw [isIntegrallyClosed_iff (FractionRing cuspidalTailSubring)]; intro q ⟨P, hPm, hPq⟩
  obtain ⟨⟨x, d⟩, hxd⟩ := IsLocalization.surj (cuspidalTailSubring)⁰ q; dsimp only at hxd
  have hd2 : ∀ k, d.1.1.2 k ≠ 0 := fun k hk0 ↦ one_ne_zero (α := ℚ) <| by
    let e : cuspidalTailSubring := ⟨(0, Pi.single k 1), zero_mem _, eventually_cofinite.mpr <|
      (Set.finite_singleton k).subset fun m hm ↦ by
        by_contra hmk; exact hm (by simp [Pi.single_eq_of_ne hmk])⟩
    have hed : e * d.1 = 0 := Subtype.ext <| Prod.ext (by simp [e]) (_root_.funext fun m ↦ by
      by_cases h : m = k <;> [simp [e, h, hk0]; simp [e, Pi.single_eq_of_ne h]])
    simpa [e] using congrFun (congrArg (·.1.2) (mem_nonZeroDivisors_iff_right.mp d.2 e hed)) k
  obtain ⟨k₀, hk₀⟩ := Filter.Eventually.exists d.1.2.2
  have hd0 : d.1.1.1.eval 0 ≠ 0 := fun h0 ↦ hd2 k₀ (hk₀.trans h0)
  let fstHom : cuspidalTailSubring →+* ℚ[X] := (RingHom.fst _ _).comp cuspidalTailSubring.subtype
  have hd1 : algebraMap ℚ[X] (FractionRing ℚ[X]) (fstHom d.1) ≠ 0 := fun h0 ↦ hd0 <| by
    have := IsFractionRing.injective ℚ[X] (FractionRing ℚ[X]) (h0.trans (map_zero _).symm)
    change d.1.1.1 = 0 at this; rw [this, eval_zero]
  let m := P.natDegree
  have hrel : ∑ i ∈ Finset.range (m + 1), P.coeff i * (d.1) ^ (m - i) * x ^ i = 0 :=
    IsFractionRing.injective cuspidalTailSubring (FractionRing cuspidalTailSubring) <| by
      rw [map_sum, map_zero, ← zero_mul ((algebraMap cuspidalTailSubring
        (FractionRing cuspidalTailSubring) d.1) ^ m), ← hPq, eval₂_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      let ι := algebraMap cuspidalTailSubring (FractionRing cuspidalTailSubring)
      have hpow : (ι d.1) ^ m = (ι d.1) ^ i * (ι d.1) ^ (m - i) := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
      have hqx : q ^ i * (ι d.1) ^ i = (ι x) ^ i := by rw [← mul_pow, hxd]
      rw [map_mul, map_mul, map_pow, map_pow]; change ι (P.coeff i) * (ι d.1) ^ (m - i) * (ι x) ^ i
        = ι (P.coeff i) * q ^ i * (ι d.1) ^ m; rw [hpow]
      linear_combination ι (P.coeff i) * (ι d.1) ^ (m - i) * hqx.symm
  obtain ⟨g, hg⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (isIntegral_div_of_hom fstHom hd1 hPm hrel)
  have hxg : x.1.1 = g * d.1.1.1 := IsFractionRing.injective ℚ[X] (FractionRing ℚ[X]) <| by
    change algebraMap ℚ[X] (FractionRing ℚ[X]) (fstHom x) =
      algebraMap ℚ[X] (FractionRing ℚ[X]) (g * fstHom d.1)
    rw [map_mul, hg, div_mul_cancel₀ _ hd1]
  have hg_mem : g ∈ cuspidalRatSubalgebra := by
    rw [mem_cuspidalRatSubalgebra_iff]
    have hc1 : x.1.1.coeff 1 = 0 := mem_cuspidalRatSubalgebra_iff.mp x.2.1
    rw [hxg, coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, mem_cuspidalRatSubalgebra_iff.mp d.1.2.1, mul_zero, zero_add] at hc1
    exact (mul_eq_zero.mp hc1).resolve_right (by rwa [← coeff_zero_eq_eval_zero] at hd0)
  let y : cuspidalTailSubring := ⟨(g, fun k ↦ x.1.2 k / d.1.1.2 k), hg_mem, by
    filter_upwards [x.2.2, d.1.2.2] with k hkx hkd
    rw [div_eq_iff (hd2 k), hkx, hkd, hxg, eval_mul]⟩
  have hyd : y * d.1 = x := Subtype.ext <| Prod.ext hxg.symm
    (_root_.funext fun k ↦ div_mul_cancel₀ _ (hd2 k))
  exact ⟨y, (IsLocalization.map_units (FractionRing cuspidalTailSubring) d).mul_left_inj.mp
    (by rw [hxd, ← map_mul, hyd])⟩

/-- `cuspidalTailSubring` is not intrinsically seminormal. -/
theorem not_isSeminormal_cuspidalTailSubring : ¬ IsSeminormal cuspidalTailSubring := fun hsn ↦ by
  let b : cuspidalTailSubring := ⟨(X ^ 2, 0), by simp [coeff_X_pow], by simp⟩
  let c : cuspidalTailSubring := ⟨(X ^ 3, 0), by simp [coeff_X_pow], by simp⟩
  have hbc : b ^ 3 = c ^ 2 :=
    Subtype.ext <| Prod.ext (by simp [b, c, ← pow_mul]) (by simp [b, c])
  obtain ⟨a, ha2, ha3⟩ := hsn.exists_sq_eq_and_cube_eq hbc
  have hX : a.1.1 = X := eq_of_sq_eq_of_cube_eq (congrArg (·.1.1) ha2) (congrArg (·.1.1) ha3)
  have hc1 := mem_cuspidalRatSubalgebra_iff.mp a.2.1
  rw [hX, coeff_X_one] at hc1; exact one_ne_zero hc1

/-- Counterexample witness showing that finiteness of minimal primes cannot be dropped from
seminormality permanence: `cuspidalTailSubring` is a nontrivial reduced integrally closed ring whose
split node algebra `NodeAlgebra cuspidalTailSubring 0` is not seminormal. -/
theorem not_isSeminormal_nodeAlgebra_cuspidalTailSubring :
    Nontrivial cuspidalTailSubring ∧ IsReduced cuspidalTailSubring ∧
      IsIntegrallyClosed cuspidalTailSubring ∧
      ¬ IsSeminormal (NodeAlgebra cuspidalTailSubring 0) :=
  ⟨inferInstance, inferInstance, isIntegrallyClosed_cuspidalTailSubring,
    fun h ↦ not_isSeminormal_cuspidalTailSubring (isSeminormal_of_nodeAlgebra h)⟩
end Witnesses
end PaperLib.NodeAlgebra
end
