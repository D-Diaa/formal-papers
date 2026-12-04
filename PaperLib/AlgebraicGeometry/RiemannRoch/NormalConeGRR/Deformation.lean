/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Localization.Away.Basic
public import PaperLib.AlgebraicGeometry.Blowup.NormalCone
public import PaperLib.AlgebraicGeometry.Blowup.StrictTransform.Basic
public import PaperLib.AlgebraicGeometry.Morphisms.Projective
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine

import Mathlib.RingTheory.TensorProduct.Basic
import PaperLib.AlgebraicGeometry.LineBundle.SerreGrothendieck
import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.StratifiedLefschetz
import PaperLib.AlgebraicGeometry.ProjectiveSpace.Segre
import TauCeti.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
import TauCeti.LinearAlgebra.SymmetricAlgebra.BaseChange

/-!
# Fulton–MacPherson Deformation to the Normal Cone

This module formalizes Fulton–MacPherson's deformation to the normal cone in both the affine
algebraic setting (via the extended Rees algebra over any commutative ring `R`) and the global
scheme-theoretic setting (via the blowup `M_{X/Y} = Bl_{X × {0}}(Y ×_K ℙ¹_K)` over any field
`K`), unconditionally under standard Lean axioms.

1. **Extended Rees algebra and affine deformation space**:
   For an ideal `I : Ideal R`, `extendedReesAlgebra I` is the `R`-subalgebra of
   `LaurentPolynomial R` consisting of Laurent polynomials `f` with `f.coeff (n : ℤ) ∈ I ^ n`
   for all `n : ℕ`. The deformation parameter `deformationParam I = T (-1)` induces
   `extendedReesAlgebraHomPoly I : R[X] →ₐ[R] extendedReesAlgebra I`, is a nonzerodivisor
   (`isSMulRegular_deformationParam`), yields the general fiber isomorphism
   `extendedReesAwayEquiv I : Localization.Away (deformationParam I) ≃ₐ[R] LaurentPolynomial R`
   over `𝔾_m`, and yields the special fiber isomorphism `extendedReesQuotParamEquiv I :
   (extendedReesAlgebra I ⧸ Ideal.span {deformationParam I}) ≃ₐ[R] I.AssociatedGraded` at
   `t = 0`. Moreover, `extendedReesToQuotientPoly I : extendedReesAlgebra I →ₐ[R] (R ⧸ I)[X]`
   is surjective (giving the closed immersion `X × 𝔸¹ ↪ M°_{X/Y}`), and when `[I.IsLinearType]`,
   `I.AssociatedGraded` and `I.projectiveNormalCone` identify with the symmetric algebra and
   projective bundle `Proj (Sym_{R ⧸ I} ((R ⧸ I) ⊗[R] I))`.
2. **Global Fulton–MacPherson deformation space**:
   Over a field `K`, we construct the closed rational point `projectiveLineZeroPoint K :
   Spec (.of K) ⟶ projectiveLine K`, the ambient product `deformationAmbient K Y = Y ×_K ℙ¹_K`,
   the closed center `deformationCenterMap K i : X ⟶ deformationAmbient K Y` with kernel ideal
   sheaf `deformationCenterIdeal K i`, the deformation space `deformationSpace K i =
   (deformationCenterIdeal K i).blowup`, the projections `deformationBlowupMap`, `deformationToP1`,
   and `deformationToTarget`, the effective Cartier exceptional divisor
   `deformationExceptionalIdeal`, and the strict transform `deformationStrictTransformY0` of
   `Y × {0}`. We prove projectivity, properness over `Spec K` and `ℙ¹_K`, isomorphism away from
   the center support, and integrality.

## Main definitions

* `extendedReesAlgebra`, `deformationParam`, `extendedReesAlgebraHomPoly`,
  `extendedReesAwayEquiv`, `extendedReesToAssociatedGraded`, `extendedReesQuotParamEquiv`,
  `associatedGradedEquivSymmetricOfIsLinearType`,
  `projectiveNormalConeIsoProjSymmetricOfIsLinearType`, `extendedReesToQuotientPoly`.
* `projectiveLineZeroPoint`, `deformationAmbient`, `deformationCenterMap`,
  `deformationCenterIdeal`, `deformationSpace`, `deformationBlowupMap`, `deformationToP1`,
  `deformationToTarget`, `deformationExceptionalIdeal`, `deformationFiberZeroMap`,
  `deformationStrictTransformY0Ideal`, `deformationStrictTransformY0`,
  `deformationStrictTransformY0ι`.

## Main results

* `isSMulRegular_deformationParam`, `extendedReesToAssociatedGraded_surjective`,
  `ker_extendedReesToAssociatedGraded`, `extendedReesToQuotientPoly_surjective`,
  `isClosedImmersion_spec_extendedReesToQuotientPoly`.
* `isClosedImmersion_projectiveLineZeroPoint`, `isClosedImmersion_deformationCenterMap`,
  `isEffectiveCartier_deformationExceptionalIdeal`,
  `isProjective_deformationSpace`, `isProper_deformationSpace`, `isProper_deformationToP1`,
  `isIso_deformationBlowupMap_compl`, `isIntegral_deformationAmbient`,
  `isIntegral_deformationSpace`.

## References

* W. Fulton, *Intersection Theory* (1998), 2nd ed., Springer-Verlag, Chapter 5,
  ISBN 978-0-387-98549-7.
* R. Hartshorne, *Algebraic Geometry* (1977), Graduate Texts in Mathematics 52,
  Springer-Verlag, Chapter II, Section 7, ISBN 0-387-90244-9.

## Tags

deformation to the normal cone, extended Rees algebra, associated graded ring, normal cone,
blowup, Fulton-MacPherson, Grothendieck-Riemann-Roch
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Polynomial LaurentPolynomial DirectSum
open scoped TensorProduct

namespace PaperLib.AlgebraicGeometry.RiemannRoch.NormalConeGRR

universe u

/-! ### 1. Extended Rees Algebra and Affine Deformation Space -/

section ExtendedRees

variable {R : Type*} [CommRing R] (I : Ideal R)

/-- The **extended Rees algebra** $R[I t, t^{-1}] = \bigoplus_{n \in \mathbb{Z}} I^n t^n$
(with $I^n = R$ for $n \le 0$) as an `R`-subalgebra of `LaurentPolynomial R`. -/
@[expose] noncomputable def extendedReesAlgebra (I : Ideal R) :
    Subalgebra R (LaurentPolynomial R) where
  carrier := { f | ∀ n : ℕ, f.coeff (n : ℤ) ∈ I ^ n }
  mul_mem' {f g} hf hg n := by
    rw [AddMonoidAlgebra.coeff_mul]
    refine Ideal.sum_mem _ fun i _ ↦ Ideal.sum_mem _ fun j _ ↦ ?_
    dsimp only
    split_ifs with h
    · by_cases hi : 0 ≤ i
      · lift i to ℕ using hi with a
        by_cases hj : 0 ≤ j
        · lift j to ℕ using hj with b
          have hab : a + b = n := by omega
          subst hab
          rw [pow_add]
          exact Ideal.mul_mem_mul (hf a) (hg b)
        · exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (by omega) (hf a))
      · have hj0 : 0 ≤ j := by omega
        lift j to ℕ using hj0 with b
        exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega) (hg b))
    · exact Ideal.zero_mem _
  add_mem' {f g} hf hg n := by
    change (f + g).coeff (n : ℤ) ∈ I ^ n
    rw [AddMonoidAlgebra.coeff_add]
    exact (I ^ n).add_mem (hf n) (hg n)
  algebraMap_mem' r n := by
    rw [← LaurentPolynomial.C_eq_algebraMap, LaurentPolynomial.C_apply]
    split_ifs with h
    · have hn0 : n = 0 := by omega
      subst hn0
      simp
    · exact Ideal.zero_mem _

/-- Membership characterization for `extendedReesAlgebra I`. -/
@[grind =]
theorem mem_extendedReesAlgebra_iff {f : LaurentPolynomial R} :
    f ∈ extendedReesAlgebra I ↔ ∀ n : ℕ, f.coeff (n : ℤ) ∈ I ^ n :=
  Iff.rfl

/-- The deformation parameter $t^{-1} \in R[I t, t^{-1}]$. -/
@[expose] noncomputable def deformationParam : extendedReesAlgebra I :=
  ⟨LaurentPolynomial.T (-1), fun n ↦ by
    change (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R).coeff (n : ℤ) ∈ I ^ n
    rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single]
    simp⟩

/-- Underlying Laurent polynomial of `deformationParam I`. -/
@[simp, grind =]
theorem coe_deformationParam :
    (deformationParam I : LaurentPolynomial R) = LaurentPolynomial.T (-1) := rfl

/-- The canonical `R`-algebra homomorphism `R[X] →ₐ[R] extendedReesAlgebra I` sending `X` to
`deformationParam I`. -/
@[expose] noncomputable def extendedReesAlgebraHomPoly : R[X] →ₐ[R] extendedReesAlgebra I :=
  Polynomial.aeval (deformationParam I)

/-- `extendedReesAlgebraHomPoly I` sends `Polynomial.X` to `deformationParam I`. -/
@[simp, grind =]
theorem extendedReesAlgebraHomPoly_X :
    extendedReesAlgebraHomPoly I Polynomial.X = deformationParam I :=
  Polynomial.aeval_X (deformationParam I)

/-- **Flatness / torsion-freeness over `𝔸¹`**: the deformation parameter `t⁻¹` is a
nonzerodivisor in `extendedReesAlgebra I`. -/
theorem isSMulRegular_deformationParam :
    IsSMulRegular (extendedReesAlgebra I) (deformationParam I) := by
  intro a b hab
  ext1
  have hval : (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) * a.1 =
      LaurentPolynomial.T (-1 : ℤ) * b.1 := congrArg Subtype.val hab
  have hmul := congrArg (LaurentPolynomial.T (1 : ℤ) * ·) hval
  simpa only [← mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel,
    LaurentPolynomial.T_zero, one_mul] using hmul

private lemma deformationParam_isUnit_laurent :
    IsUnit ((extendedReesAlgebra I).val (deformationParam I)) :=
  ⟨⟨LaurentPolynomial.T (-1), LaurentPolynomial.T 1,
    by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero],
    by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]⟩, rfl⟩

private lemma T_nat_eq_T_one_pow (n : ℕ) :
    (LaurentPolynomial.T (n : ℤ) : LaurentPolynomial R) = (LaurentPolynomial.T 1) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← ih, ← LaurentPolynomial.T_add, Nat.cast_add, Nat.cast_one]

private lemma T_neg_nat_eq_T_neg_one_pow (n : ℕ) :
    (LaurentPolynomial.T (-(n : ℤ)) : LaurentPolynomial R) = (LaurentPolynomial.T (-1)) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← ih, ← LaurentPolynomial.T_add, Nat.cast_add, Nat.cast_one]
    congr 1
    omega

/-- **General fiber over `𝔾_m`**: inverting `deformationParam I` identifies
`extendedReesAlgebra I` with `LaurentPolynomial R = R[T, T⁻¹]`. -/
noncomputable def extendedReesAwayEquiv :
    Localization.Away (deformationParam I) ≃ₐ[R] LaurentPolynomial R := by
  let φ : Localization.Away (deformationParam I) →ₐ[R] LaurentPolynomial R :=
    IsLocalization.liftAlgHom (S := Localization.Away (deformationParam I))
      (f := (extendedReesAlgebra I).val)
      (fun y ↦ by
        obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff y.1 (deformationParam I)).mp y.2
        rw [← hk, map_pow]
        exact (deformationParam_isUnit_laurent I).pow k)
  refine AlgEquiv.ofBijective φ ⟨fun x y hxy ↦ ?_, fun p ↦ ?_⟩
  · have hsub : φ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    suffices h0 : x - y = 0 from sub_eq_zero.mp h0
    induction h : x - y using Localization.induction_on with | H z =>
    obtain ⟨a, s⟩ := z
    have hmul : algebraMap (extendedReesAlgebra I) (Localization.Away (deformationParam I)) a =
        algebraMap (extendedReesAlgebra I) (Localization.Away (deformationParam I)) s.1 *
          Localization.mk a s := by
      rw [Localization.mk_eq_mk',
        IsLocalization.mk'_spec' (S := Localization.Away (deformationParam I)) a s]
    have ha : (extendedReesAlgebra I).val a = 0 := by
      have h1 := congrArg φ hmul
      rw [map_mul] at h1
      change φ (algebraMap _ _ a) = φ (algebraMap _ _ s.1) * φ (Localization.mk a s) at h1
      rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq,
        IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq, ← h, hsub, mul_zero] at h1
      exact h1
    have ha0 : a = 0 := Subtype.ext ha
    rw [ha0, Localization.mk_zero]
  · induction p using LaurentPolynomial.induction_on with
    | h_C r => exact ⟨algebraMap R _ r, AlgHom.commutes φ r⟩
    | h_add hp hq =>
      obtain ⟨xp, rfl⟩ := hp
      obtain ⟨xq, rfl⟩ := hq
      exact ⟨xp + xq, map_add φ xp xq⟩
    | h_C_mul_T n a h_ih =>
      let tInv := IsLocalization.Away.invSelf (S := Localization.Away (deformationParam I))
        (deformationParam I)
      have h1 : φ tInv * LaurentPolynomial.T (-1) = 1 := by
        have hmul := congrArg φ (IsLocalization.Away.mul_invSelf
          (S := Localization.Away (deformationParam I)) (deformationParam I))
        rw [map_mul, map_one] at hmul
        change φ (algebraMap (extendedReesAlgebra I) _ (deformationParam I)) * φ tInv = 1 at hmul
        rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq] at hmul
        change (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) * φ tInv = 1 at hmul
        rwa [mul_comm] at hmul
      have ht : φ tInv = LaurentPolynomial.T 1 := by
        have h2 := congrArg (· * LaurentPolynomial.T 1) h1
        rw [mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero,
          mul_one, one_mul] at h2
        exact h2
      refine ⟨algebraMap R _ a * tInv ^ (n + 1), ?_⟩
      rw [map_mul, map_pow, AlgHom.commutes, ht, ← LaurentPolynomial.C_eq_algebraMap,
        ← T_nat_eq_T_one_pow, Nat.cast_add, Nat.cast_one]
    | h_C_mul_T_Z n a h_ih =>
      have hmem : LaurentPolynomial.C a * LaurentPolynomial.T (-↑n - 1) ∈
          extendedReesAlgebra I := by
        rw [show (-↑n - 1 : ℤ) = -((n + 1 : ℕ) : ℤ) by omega, T_neg_nat_eq_T_neg_one_pow,
          LaurentPolynomial.C_eq_algebraMap]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a)
          (Subalgebra.pow_mem _ (deformationParam I).2 (n + 1))
      refine ⟨algebraMap (extendedReesAlgebra I) _ ⟨_, hmem⟩, ?_⟩
      rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
      rfl

/-- `extendedReesAwayEquiv I` extends the canonical subalgebra inclusion into
`LaurentPolynomial R`. -/
@[simp]
theorem extendedReesAwayEquiv_algebraMap (f : extendedReesAlgebra I) :
    extendedReesAwayEquiv I (algebraMap (extendedReesAlgebra I) _ f) = f.1 := by
  change (IsLocalization.liftAlgHom (S := Localization.Away (deformationParam I))
    (f := (extendedReesAlgebra I).val)
    (fun y ↦ by
      obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff y.1 (deformationParam I)).mp y.2
      rw [← hk, map_pow]
      exact (deformationParam_isUnit_laurent I).pow k)) (algebraMap _ _ f) = f.1
  rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

private lemma coeff_T_mul (k : ℤ) (f : LaurentPolynomial R) (m : ℤ) :
    (LaurentPolynomial.T k * f).coeff m = f.coeff (m - k) := by
  rw [AddMonoidAlgebra.coeff_mul, LaurentPolynomial.T, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp)]
  classical
  rw [Finsupp.sum]
  by_cases hmk : m - k ∈ f.coeff.support
  · rw [Finset.sum_eq_single (m - k)]
    · simp
    · intro b _ hb; simp [show k + b ≠ m by omega]
    · intro hnot; exact absurd hmk hnot
  · rw [Finset.sum_eq_zero]
    · exact (Finsupp.notMem_support_iff.mp hmk).symm
    · intro b hb; simp [show k + b ≠ m by rintro rfl; exact hmk (by simpa using hb)]

private lemma coeff_toLaurent_nat (p : R[X]) (n : ℕ) :
    p.toLaurent.coeff (n : ℤ) = p.coeff n := by
  rw [LaurentPolynomial.coeff_toLaurent]
  change (Finsupp.mapDomain Nat.cast p.coeff) (n : ℤ) = p.coeff n
  exact Finsupp.mapDomain_apply' Set.univ p.coeff (Set.subset_univ _)
    Nat.cast_injective.injOn (Set.mem_univ n)

private lemma coeff_finset_sum {α : Type*} (s : Finset α) (g : α → R[X]) (k : ℕ) :
    (∑ a ∈ s, g a).coeff k = ∑ a ∈ s, (g a).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private noncomputable def nonnegPart (f : extendedReesAlgebra I) : reesAlgebra I :=
  ⟨∑ n ∈ f.1.coeff.support.preimage ((↑) : ℕ → ℤ) (fun _ _ _ _ h ↦ Int.ofNat.inj h),
    Polynomial.monomial n (f.1.coeff (n : ℤ)), by
      rw [mem_reesAlgebra_iff]
      intro k
      rw [coeff_finset_sum]
      refine Ideal.sum_mem _ fun n _ ↦ ?_
      rw [Polynomial.coeff_monomial, Finsupp.single_apply]
      split_ifs with h
      · subst h; exact f.2 n
      · exact (I ^ k).zero_mem⟩

private lemma coeff_nonnegPart (f : extendedReesAlgebra I) (n : ℕ) :
    ((nonnegPart I f : reesAlgebra I) : R[X]).coeff n = f.1.coeff (n : ℤ) := by
  classical
  change (∑ k ∈ _, Polynomial.monomial k (f.1.coeff (k : ℤ))).coeff n = _
  rw [coeff_finset_sum]
  by_cases hn : (n : ℤ) ∈ f.1.coeff.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hbn; simp [hbn]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_preimage.mpr hn)
  · rw [Finset.sum_eq_zero]
    · exact (Finsupp.notMem_support_iff.mp hn).symm
    · intro b hb
      have hbn : b ≠ n := by rintro rfl; exact hn (Finset.mem_preimage.mp hb)
      simp [hbn]

private noncomputable def reesToExtended : reesAlgebra I →ₐ[R] extendedReesAlgebra I where
  toFun p := ⟨Polynomial.toLaurent p.1, fun n ↦ by
    rw [coeff_toLaurent_nat]
    exact (mem_reesAlgebra_iff I p.1).mp p.2 n⟩
  map_one' := Subtype.ext (by simp)
  map_mul' p q := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' p q := Subtype.ext (by simp)
  commutes' r := Subtype.ext (by
    change Polynomial.toLaurent (algebraMap R R[X] r) = algebraMap R (LaurentPolynomial R) r
    rw [Polynomial.algebraMap_eq, Polynomial.toLaurent_C, LaurentPolynomial.C_eq_algebraMap])

private lemma nonnegPart_reesToExtended (p : reesAlgebra I) :
    nonnegPart I (reesToExtended I p) = p := by
  ext1
  ext n
  rw [coeff_nonnegPart]
  change (Polynomial.toLaurent p.1).coeff (n : ℤ) = p.1.coeff n
  exact coeff_toLaurent_nat p.1 n

private lemma nonnegPart_add (f g : extendedReesAlgebra I) :
    nonnegPart I (f + g) = nonnegPart I f + nonnegPart I g := by
  ext1
  ext n
  rw [Subalgebra.coe_add, Polynomial.coeff_add, coeff_nonnegPart, coeff_nonnegPart,
    coeff_nonnegPart, Subalgebra.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

private lemma nonnegPart_one : nonnegPart I 1 = 1 := by
  ext1
  ext n
  rw [coeff_nonnegPart, Subalgebra.coe_one, OneMemClass.coe_one, Polynomial.coeff_one]
  change (1 : LaurentPolynomial R).coeff (n : ℤ) = _
  rw [← map_one (LaurentPolynomial.C : R →+* LaurentPolynomial R), LaurentPolynomial.C_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Int.ofNat.inj h1) h2
  · exact absurd (congrArg Nat.cast h2) h1
  · rfl

private lemma sub_reesToExtended_nonnegPart_mem_span (f : extendedReesAlgebra I) :
    ∃ g : extendedReesAlgebra I,
      f - reesToExtended I (nonnegPart I f) = deformationParam I * g := by
  have hmem : LaurentPolynomial.T 1 * (f.1 - (reesToExtended I (nonnegPart I f)).1) ∈
      extendedReesAlgebra I := by
    intro n
    rw [coeff_T_mul]
    rcases n with _ | k
    · simp
    · have h0 :
          (f.1 - (reesToExtended I (nonnegPart I f)).1).coeff ((k + 1 : ℕ) - 1 : ℤ) = 0 := by
        rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega]
        change (f.1 - Polynomial.toLaurent (nonnegPart I f).1).coeff (k : ℤ) = 0
        rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_toLaurent_nat,
          coeff_nonnegPart, sub_self]
      rw [h0]
      exact (I ^ (k + 1)).zero_mem
  refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  change f.1 - (reesToExtended I (nonnegPart I f)).1 =
    LaurentPolynomial.T (-1) *
      (LaurentPolynomial.T 1 * (f.1 - (reesToExtended I (nonnegPart I f)).1))
  rw [← mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, one_mul]

private lemma toAssociatedGraded_nonnegPart_mul_param (g : extendedReesAlgebra I) :
    reesAlgebra.toAssociatedGraded I (nonnegPart I (deformationParam I * g)) = 0 := by
  ext n
  rw [reesAlgebra.toAssociatedGraded_apply_piece, DirectSum.zero_apply,
    Ideal.gradedPiece_mk_eq_zero_iff]
  change ((nonnegPart I (deformationParam I * g) : reesAlgebra I) : R[X]).coeff n ∈ I ^ (n + 1)
  rw [coeff_nonnegPart]
  change ((LaurentPolynomial.T (-1) * g.1).coeff (n : ℤ)) ∈ I ^ (n + 1)
  rw [coeff_T_mul, show (n : ℤ) - (-1) = ((n + 1 : ℕ) : ℤ) by omega]
  exact g.2 (n + 1)

private lemma toAssociatedGraded_nonnegPart_eq_of_sub_param (f₁ f₂ : extendedReesAlgebra I)
    (h : ∃ g : extendedReesAlgebra I, f₁ - f₂ = deformationParam I * g) :
    reesAlgebra.toAssociatedGraded I (nonnegPart I f₁) =
      reesAlgebra.toAssociatedGraded I (nonnegPart I f₂) := by
  obtain ⟨g, hg⟩ := h
  have hsub : f₁ = deformationParam I * g + f₂ := eq_add_of_sub_eq hg
  rw [hsub, nonnegPart_add, map_add, toAssociatedGraded_nonnegPart_mul_param, zero_add]

/-- **Special fiber at `t = 0`**: canonical `R`-algebra projection
`extendedReesAlgebra I →ₐ[R] I.AssociatedGraded` projecting `∑ₙ aₙ tⁿ` to
`∑_{n ≥ 0} [aₙ] ∈ ⨁ₙ Iⁿ / Iⁿ⁺¹`. -/
noncomputable def extendedReesToAssociatedGraded :
    extendedReesAlgebra I →ₐ[R] I.AssociatedGraded where
  toFun f := reesAlgebra.toAssociatedGraded I (nonnegPart I f)
  map_one' := by rw [nonnegPart_one, map_one]
  map_mul' f g := by
    obtain ⟨uf, huf⟩ := sub_reesToExtended_nonnegPart_mem_span I f
    obtain ⟨ug, hug⟩ := sub_reesToExtended_nonnegPart_mem_span I g
    have hf : f = reesToExtended I (nonnegPart I f) + deformationParam I * uf :=
      sub_eq_iff_eq_add'.mp huf
    have hfg : f * g - reesToExtended I (nonnegPart I f * nonnegPart I g) =
        deformationParam I * (uf * g + reesToExtended I (nonnegPart I f) * ug) := by
      rw [map_mul]
      calc f * g - reesToExtended I (nonnegPart I f) * reesToExtended I (nonnegPart I g)
        _ = (reesToExtended I (nonnegPart I f) + deformationParam I * uf) * g -
            reesToExtended I (nonnegPart I f) * reesToExtended I (nonnegPart I g) := by
              conv_lhs => arg 1; arg 1; rw [hf]
        _ = deformationParam I * (uf * g) + reesToExtended I (nonnegPart I f) *
            (g - reesToExtended I (nonnegPart I g)) := by ring
        _ = deformationParam I * (uf * g) +
            reesToExtended I (nonnegPart I f) * (deformationParam I * ug) := by
              rw [hug]
        _ = deformationParam I * (uf * g + reesToExtended I (nonnegPart I f) * ug) := by ring
    rw [toAssociatedGraded_nonnegPart_eq_of_sub_param I _ _ ⟨_, hfg⟩,
      nonnegPart_reesToExtended, map_mul]
  map_zero' := by
    have hz : nonnegPart I 0 = 0 := by ext1; ext n; rw [coeff_nonnegPart]; simp
    rw [hz, map_zero]
  map_add' f g := by rw [nonnegPart_add, map_add]
  commutes' r := by
    have hcomm : algebraMap R (extendedReesAlgebra I) r =
        reesToExtended I (algebraMap R (reesAlgebra I) r) := by
      rw [AlgHom.commutes]
    rw [hcomm, nonnegPart_reesToExtended]
    change reesAlgebra.toAssociatedGraded I (algebraMap R (reesAlgebra I) r) =
      (@algebraMap R I.AssociatedGraded _ _ (Ideal.AssociatedGraded.instAlgebraCommRing I)) r
    exact @AlgHom.commutes R (reesAlgebra I) I.AssociatedGraded _ _
      (DirectSum.semiring I.GradedPiece) _ (DirectSum.instAlgebra R I.GradedPiece)
      (reesAlgebra.toAssociatedGraded I) r

private lemma extendedReesToAssociatedGraded_apply (f : extendedReesAlgebra I) :
    extendedReesToAssociatedGraded I f = reesAlgebra.toAssociatedGraded I (nonnegPart I f) :=
  rfl

/-- `extendedReesToAssociatedGraded I` sends `deformationParam I` to `0`. -/
@[simp]
theorem extendedReesToAssociatedGraded_deformationParam :
    extendedReesToAssociatedGraded I (deformationParam I) = 0 := by
  rw [extendedReesToAssociatedGraded_apply, ← mul_one (deformationParam I)]
  exact toAssociatedGraded_nonnegPart_mul_param I 1

/-- `extendedReesToAssociatedGraded I` is surjective. -/
theorem extendedReesToAssociatedGraded_surjective :
    Function.Surjective (extendedReesToAssociatedGraded I) := by
  intro z
  obtain ⟨p, rfl⟩ := reesAlgebra.toAssociatedGraded_surjective I z
  refine ⟨reesToExtended I p, ?_⟩
  rw [extendedReesToAssociatedGraded_apply, nonnegPart_reesToExtended]

/-- The kernel of `extendedReesToAssociatedGraded I` is the principal ideal generated by
`deformationParam I`. -/
@[simp]
theorem ker_extendedReesToAssociatedGraded :
    RingHom.ker (extendedReesToAssociatedGraded I) =
      Ideal.span {deformationParam I} := by
  refine le_antisymm (fun f hf ↦ ?_) (Ideal.span_le.mpr ?_)
  · rw [RingHom.mem_ker] at hf
    have hcoeff : ∀ n : ℕ, f.1.coeff (n : ℤ) ∈ I ^ (n + 1) := by
      intro n
      have hn : (extendedReesToAssociatedGraded I f) n = 0 := by
        have h0 := DFunLike.congr_fun hf n
        change ((extendedReesToAssociatedGraded I) f) n = (0 : I.AssociatedGraded) n at h0
        rwa [DirectSum.zero_apply] at h0
      rw [extendedReesToAssociatedGraded_apply, reesAlgebra.toAssociatedGraded_apply_piece,
        Ideal.gradedPiece_mk_eq_zero_iff] at hn
      change ((nonnegPart I f : reesAlgebra I) : R[X]).coeff n ∈ I ^ (n + 1) at hn
      rwa [coeff_nonnegPart] at hn
    have hmem : LaurentPolynomial.T 1 * f.1 ∈ extendedReesAlgebra I := by
      intro n
      rw [coeff_T_mul]
      rcases n with _ | k
      · simp
      · rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega]
        exact hcoeff k
    have hfac : f = deformationParam I * ⟨LaurentPolynomial.T 1 * f.1, hmem⟩ := by
      ext1
      change f.1 = LaurentPolynomial.T (-1) * (LaurentPolynomial.T 1 * f.1)
      rw [← mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, one_mul]
    rw [hfac, mul_comm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · rintro _ rfl
    exact extendedReesToAssociatedGraded_deformationParam I

/-- **Special fiber identification**:
`(extendedReesAlgebra I ⧸ Ideal.span {deformationParam I}) ≃ₐ[R] I.AssociatedGraded`. -/
noncomputable def extendedReesQuotParamEquiv :
    (extendedReesAlgebra I ⧸ Ideal.span {deformationParam I}) ≃ₐ[R] I.AssociatedGraded :=
  (Ideal.quotientEquivAlgOfEq R (ker_extendedReesToAssociatedGraded I).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (extendedReesToAssociatedGraded_surjective I))

/-- Evaluation of `extendedReesQuotParamEquiv I` on quotient classes. -/
@[simp, grind =]
theorem extendedReesQuotParamEquiv_mk (f : extendedReesAlgebra I) :
    extendedReesQuotParamEquiv I (Ideal.Quotient.mk _ f) =
      extendedReesToAssociatedGraded I f := by
  dsimp only [extendedReesQuotParamEquiv, AlgEquiv.trans_apply]
  rw [Ideal.quotientEquivAlgOfEq_mk]
  rfl

end ExtendedRees

section LinearTypeAndTrivialDeformation

variable {R : Type*} [CommRing R] (I : Ideal R)

/-- When `I` is of linear type, `I.AssociatedGraded` is canonically isomorphic over `R ⧸ I` to
`SymmetricAlgebra (R ⧸ I) ((R ⧸ I) ⊗[R] I)`. -/
noncomputable def associatedGradedEquivSymmetricOfIsLinearType [I.IsLinearType] :
    I.AssociatedGraded ≃ₐ[R ⧸ I] SymmetricAlgebra (R ⧸ I) ((R ⧸ I) ⊗[R] I) :=
  ((reesAlgebra.tensorQuotientEquivAssociatedGraded I).symm.trans
    (Algebra.TensorProduct.congr AlgEquiv.refl (reesAlgebra.equivOfIsLinearType I).symm)).trans
    SymmetricAlgebra.scalarTensorBialgEquiv.toAlgEquiv

/-- Over `Spec (R ⧸ I)`, when `I` is of linear type, the projective normal cone
`I.projectiveNormalCone` is canonically isomorphic to `Proj (Sym_{R ⧸ I} ((R ⧸ I) ⊗[R] I))`. -/
noncomputable def projectiveNormalConeIsoProjSymmetricOfIsLinearType
    {R₀ : Type u} [CommRing R₀] {I₀ : Ideal R₀} (hI : I₀.IsLinearType) :
    I₀.projectiveNormalCone ≅
      Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule (R₀ ⧸ I₀) ((R₀ ⧸ I₀) ⊗[R₀] I₀)) :=
  hI.projectiveNormalConeIsoProjSymmetric

private noncomputable def negPartPoly (f : extendedReesAlgebra I) : (R ⧸ I)[X] :=
  ∑ n ∈ f.1.coeff.support.preimage (fun k : ℕ ↦ -(k : ℤ))
      (fun _ _ _ _ h ↦ Int.ofNat.inj (neg_inj.mp h)),
    Polynomial.monomial n (Ideal.Quotient.mk I (f.1.coeff (-(n : ℤ))))

private lemma coeff_negPartPoly (f : extendedReesAlgebra I) (k : ℕ) :
    (negPartPoly I f).coeff k = Ideal.Quotient.mk I (f.1.coeff (-(k : ℤ))) := by
  classical
  rw [negPartPoly, coeff_finset_sum]
  by_cases hk : -(k : ℤ) ∈ f.1.coeff.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [hbk]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_preimage.mpr hk)
  · rw [Finset.sum_eq_zero]
    · have hf0 : f.1.coeff (-(k : ℤ)) = 0 := Finsupp.notMem_support_iff.mp hk
      rw [hf0, map_zero]
    · intro b hb
      have hbm : -(b : ℤ) ∈ f.1.coeff.support :=
        (Finset.mem_preimage (f := fun k : ℕ ↦ -(k : ℤ))).mp hb
      have hbk : b ≠ k := by rintro rfl; exact hk hbm
      simp [hbk]

private lemma coeff_nonpos_mem_of_pos {f : extendedReesAlgebra I} {i : ℤ} (hi : 0 < i) :
    f.1.coeff i ∈ I := by
  lift i to ℕ using hi.le with a
  have ha : 1 ≤ a := by omega
  simpa only [pow_one] using Ideal.pow_le_pow_right ha (f.2 a)

/-- Canonical `R`-algebra homomorphism `extendedReesAlgebra I →ₐ[R] (R ⧸ I)[X]` corresponding to
the closed immersion `X × 𝔸¹ ↪ M°_{X/Y}` of the trivial deformation. -/
noncomputable def extendedReesToQuotientPoly :
    extendedReesAlgebra I →ₐ[R] (R ⧸ I)[X] where
  toFun := negPartPoly I
  map_one' := by
    ext k
    rw [coeff_negPartPoly, Polynomial.coeff_one]
    change Ideal.Quotient.mk I ((1 : LaurentPolynomial R).coeff (-(k : ℤ))) = _
    rw [← map_one (LaurentPolynomial.C : R →+* LaurentPolynomial R), LaurentPolynomial.C_apply]
    split_ifs with h1 h2 h2
    · rw [map_one]
    · exact absurd (by omega : k = 0) h2
    · exact absurd (by subst h2; rfl) h1
    · rw [map_zero]
  map_mul' f g := by
    ext k
    rw [coeff_negPartPoly, Polynomial.coeff_mul, Subalgebra.coe_mul, AddMonoidAlgebra.coeff_mul]
    have hsum : Ideal.Quotient.mk I
        (f.1.coeff.sum fun i r₁ ↦ g.1.coeff.sum fun j r₂ ↦
          if i + j = -(k : ℤ) then r₁ * r₂ else 0) =
        ∑ x ∈ Finset.antidiagonal k,
          Ideal.Quotient.mk I (f.1.coeff (-(x.1 : ℤ))) *
            Ideal.Quotient.mk I (g.1.coeff (-(x.2 : ℤ))) := by
      rw [Finsupp.sum, map_sum]
      have hLHS : (∑ i ∈ f.1.coeff.support, Ideal.Quotient.mk I
          (g.1.coeff.sum fun j r₂ ↦ if i + j = -(k : ℤ) then f.1.coeff i * r₂ else 0)) =
          ∑ a ∈ Finset.range (k + 1),
            Ideal.Quotient.mk I (f.1.coeff (-(a : ℤ))) *
              Ideal.Quotient.mk I (g.1.coeff (-((k - a : ℕ) : ℤ))) := by
        have hterm (i : ℤ) :
            Ideal.Quotient.mk I
              (g.1.coeff.sum fun j r₂ ↦ if i + j = -(k : ℤ) then f.1.coeff i * r₂ else 0) =
            if -(k : ℤ) ≤ i ∧ i ≤ 0 then
              Ideal.Quotient.mk I (f.1.coeff i) * Ideal.Quotient.mk I (g.1.coeff (-(k : ℤ) - i))
            else 0 := by
          rw [Finsupp.sum, map_sum]
          by_cases hneg : -(k : ℤ) ≤ i ∧ i ≤ 0
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hneg h]
            by_cases hj : -(k : ℤ) - i ∈ g.1.coeff.support
            · rw [Finset.sum_eq_single (-(k : ℤ) - i)]
              · simp [map_mul]
              · intro j _ hjn
                rw [ite_eq_right_iff.mpr fun hij ↦ absurd (by omega) hjn, map_zero]
              · intro hnot; exact absurd hj hnot
            · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hj, map_zero, mul_zero]
              intro j hj'
              rw [ite_eq_right_iff.mpr fun hij ↦ absurd (by convert hj' using 1; omega) hj,
                map_zero]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneg]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            split_ifs with hij
            · rw [map_mul]
              rcases lt_or_ge 0 i with hi | hi
              · have hmem : f.1.coeff i ∈ I := coeff_nonpos_mem_of_pos I hi
                rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, zero_mul]
              · have hjpos : 0 < j := by omega
                have hmem : g.1.coeff j ∈ I := coeff_nonpos_mem_of_pos I hjpos
                rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, mul_zero]
            · exact map_zero _
        simp_rw [hterm]
        classical
        let s : Finset ℤ := Finset.Icc (-(k : ℤ)) 0
        have hsub : ∀ i ∈ f.1.coeff.support,
            (if -(k : ℤ) ≤ i ∧ i ≤ 0 then
              Ideal.Quotient.mk I (f.1.coeff i) * Ideal.Quotient.mk I (g.1.coeff (-(k : ℤ) - i))
            else 0) =
            if i ∈ s then
              Ideal.Quotient.mk I (f.1.coeff i) * Ideal.Quotient.mk I (g.1.coeff (-(k : ℤ) - i))
            else 0 := by
          intro i _; simp [s, Finset.mem_Icc]
        rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter]
        have hsum_eq : ∑ i ∈ f.1.coeff.support.filter (· ∈ s),
            Ideal.Quotient.mk I (f.1.coeff i) * Ideal.Quotient.mk I (g.1.coeff (-(k : ℤ) - i)) =
            ∑ i ∈ s,
              Ideal.Quotient.mk I (f.1.coeff i) *
                Ideal.Quotient.mk I (g.1.coeff (-(k : ℤ) - i)) := by
          refine Finset.sum_subset (fun _ hx ↦ (Finset.mem_filter.mp hx).2) fun i _ hni ↦ ?_
          have h0 : f.1.coeff i = 0 := by
            by_contra hne
            exact hni (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, ‹_›⟩)
          rw [h0, map_zero, zero_mul]
        rw [hsum_eq]
        refine (Finset.sum_bij (fun (a : ℕ) _ ↦ -(a : ℤ)) ?_ ?_ ?_ ?_).symm
        · intro a ha; rw [Finset.mem_range] at ha; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro a _ b _ h; exact Int.ofNat.inj (neg_inj.mp h)
        · intro i hi
          rw [Finset.mem_Icc] at hi
          refine ⟨(-i).toNat, Finset.mem_range.mpr (by omega), ?_⟩
          omega
        · intro a ha
          rw [Finset.mem_range] at ha
          have hak : a ≤ k := Nat.lt_succ_iff.mp ha
          rw [show -(k : ℤ) - -(a : ℤ) = -((k - a : ℕ) : ℤ) by omega]
      rw [hLHS, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    convert hsum using 1
    exact Finset.sum_congr rfl fun x _ ↦ by rw [coeff_negPartPoly, coeff_negPartPoly]
  map_zero' := by ext k; rw [coeff_negPartPoly]; simp
  map_add' f g := by
    ext k
    rw [coeff_negPartPoly, Polynomial.coeff_add, coeff_negPartPoly, coeff_negPartPoly,
      Subalgebra.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
  commutes' r := by
    ext k
    rw [coeff_negPartPoly, IsScalarTower.algebraMap_apply R (R ⧸ I) ((R ⧸ I)[X]),
      Polynomial.algebraMap_eq, Subalgebra.coe_algebraMap, ← LaurentPolynomial.C_eq_algebraMap,
      LaurentPolynomial.C_apply]
    change Ideal.Quotient.mk I (if -(k : ℤ) = 0 then r else 0) =
      (Polynomial.C (Ideal.Quotient.mk I r)).coeff k
    rw [Polynomial.coeff_C]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (by omega : k = 0) h2
    · exact absurd (by subst h2; rfl) h1
    · exact map_zero _

/-- Coefficient formula for `extendedReesToQuotientPoly I`. -/
@[simp]
theorem coeff_extendedReesToQuotientPoly (f : extendedReesAlgebra I) (k : ℕ) :
    (extendedReesToQuotientPoly I f).coeff k = Ideal.Quotient.mk I (f.1.coeff (-(k : ℤ))) :=
  coeff_negPartPoly I f k

/-- `extendedReesToQuotientPoly I` sends `deformationParam I` to `Polynomial.X`. -/
@[simp]
theorem extendedReesToQuotientPoly_deformationParam :
    extendedReesToQuotientPoly I (deformationParam I) = Polynomial.X := by
  ext k
  rw [coeff_extendedReesToQuotientPoly, Polynomial.coeff_X]
  change Ideal.Quotient.mk I ((LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R).coeff
    (-(k : ℤ))) = _
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h1 h2 h2
  · rw [map_one]
  · omega
  · omega
  · rw [map_zero]

/-- Composing `extendedReesToQuotientPoly I` with `extendedReesAlgebraHomPoly I` yields the
coefficient-quotient polynomial map `Polynomial.mapAlgHom (Ideal.Quotient.mkₐ R I)`. -/
@[simp]
theorem extendedReesToQuotientPoly_comp_homPoly :
    (extendedReesToQuotientPoly I).comp (extendedReesAlgebraHomPoly I) =
      Polynomial.mapAlgHom (Ideal.Quotient.mkₐ R I) := by
  apply Polynomial.algHom_ext
  simp

/-- `extendedReesToQuotientPoly I` is surjective (yielding the closed immersion
`X × 𝔸¹ ↪ M°_{X/Y}`). -/
theorem extendedReesToQuotientPoly_surjective :
    Function.Surjective (extendedReesToQuotientPoly I) := by
  intro p
  obtain ⟨q, rfl⟩ := Polynomial.map_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective p
  refine ⟨extendedReesAlgebraHomPoly I q, ?_⟩
  have hcomp := DFunLike.congr_fun (extendedReesToQuotientPoly_comp_homPoly I) q
  exact hcomp

end LinearTypeAndTrivialDeformation

/-- Over any commutative ring `R`, `Spec (extendedReesToQuotientPoly I)` is a closed immersion
`Spec ((R ⧸ I)[X]) ⟶ Spec (extendedReesAlgebra I)`. -/
theorem isClosedImmersion_spec_extendedReesToQuotientPoly {R : Type u} [CommRing R]
    (I : Ideal R) :
    IsClosedImmersion
      (Spec.map (CommRingCat.ofHom (extendedReesToQuotientPoly I).toRingHom)) :=
  IsClosedImmersion.spec_of_surjective _ (extendedReesToQuotientPoly_surjective I)

/-! ### 2. Global Scheme-Theoretic Fulton–MacPherson Deformation Space -/

section GlobalDeformationSpace

/-- Closed rational point `[0 : 1] : Spec K ⟶ ℙ¹_K` on the projective line over a field `K`. -/
@[expose] noncomputable def projectiveLineZeroPoint (K : Type u) [Field K] :
    Spec (.of K) ⟶ projectiveLine K :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K))) ≫
    projectiveLine.polynomialChartι K 0

/-- Definitional expansion of `projectiveLineZeroPoint`. -/
theorem projectiveLineZeroPoint_def (K : Type u) [Field K] :
    projectiveLineZeroPoint K =
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K))) ≫
        projectiveLine.polynomialChartι K 0 := rfl

/-- `projectiveLineZeroPoint K` is a section of `projectiveLine K ↘ Spec (.of K)`. -/
@[reassoc]
theorem projectiveLineZeroPoint_comp_over (K : Type u) [Field K] :
    projectiveLineZeroPoint K ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := by
  rw [projectiveLineZeroPoint_def, Category.assoc, projectiveLine.polynomialChartι_over,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hid : (Polynomial.evalRingHom (0 : K)).comp (algebraMap K (Polynomial K)) =
      RingHom.id K := by
    ext r
    simp
  rw [hid, CommRingCat.ofHom_id, Spec.map_id]

/-- The rational point `projectiveLineZeroPoint K : Spec K ⟶ ℙ¹_K` is a closed immersion. -/
instance isClosedImmersion_projectiveLineZeroPoint (K : Type u) [Field K] :
    IsClosedImmersion (projectiveLineZeroPoint K) := by
  have : IsClosedImmersion (projectiveLineZeroPoint K ≫ (projectiveLine K ↘ Spec (.of K))) := by
    rw [projectiveLineZeroPoint_comp_over]
    infer_instance
  exact IsClosedImmersion.of_comp (projectiveLineZeroPoint K) (projectiveLine K ↘ Spec (.of K))

/-- Compatibility of `projectiveLineZeroPoint K` with the structure morphism to `Spec (.of K)`. -/
instance instIsOverProjectiveLineZeroPoint (K : Type u) [Field K] :
    (projectiveLineZeroPoint K).IsOver (Spec (.of K)) :=
  ⟨by
    rw [projectiveLineZeroPoint_comp_over, specOverSpec_over, Algebra.algebraMap_self,
      CommRingCat.ofHom_id, Spec.map_id]⟩

/-- The ambient product `Y ×_K ℙ¹_K` for the deformation to the normal cone. -/
noncomputable abbrev deformationAmbient (K : Type u) [Field K] (Y : Scheme.{u})
    [Scheme.Over Y (Spec (.of K))] : Scheme.{u} :=
  Limits.pullback (Y ↘ Spec (.of K)) (projectiveLine K ↘ Spec (.of K))

/-- Definitional expansion of `deformationAmbient`. -/
theorem deformationAmbient_def (K : Type u) [Field K] (Y : Scheme.{u})
    [Scheme.Over Y (Spec (.of K))] :
    deformationAmbient K Y =
      Limits.pullback (Y ↘ Spec (.of K)) (projectiveLine K ↘ Spec (.of K)) := rfl

/-- Canonical center immersion `X ×_K {0} ⟶ Y ×_K ℙ¹_K` associated to a `K`-morphism
`i : X ⟶ Y`. -/
@[expose] noncomputable def deformationCenterMap (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (i : X ⟶ Y)
    [i.IsOver (Spec (.of K))] :
    X ⟶ deformationAmbient K Y :=
  pullback.lift i ((X ↘ Spec (.of K)) ≫ projectiveLineZeroPoint K) (by
    rw [comp_over, Category.assoc, projectiveLineZeroPoint_comp_over, Category.comp_id])

/-- Composing `deformationCenterMap K i` with the first projection recovers `i`. -/
@[reassoc (attr := simp)]
theorem deformationCenterMap_fst (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (i : X ⟶ Y)
    [i.IsOver (Spec (.of K))] :
    deformationCenterMap K i ≫
        pullback.fst (Y ↘ Spec (.of K)) (projectiveLine K ↘ Spec (.of K)) = i :=
  pullback.lift_fst _ _ _

/-- Composing `deformationCenterMap K i` with the second projection lands at `{0}`. -/
@[reassoc (attr := simp)]
theorem deformationCenterMap_snd (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (i : X ⟶ Y)
    [i.IsOver (Spec (.of K))] :
    deformationCenterMap K i ≫
        pullback.snd (Y ↘ Spec (.of K)) (projectiveLine K ↘ Spec (.of K)) =
      (X ↘ Spec (.of K)) ≫ projectiveLineZeroPoint K :=
  pullback.lift_snd _ _ _

/-- When `i : X ⟶ Y` is a closed immersion over `K`, `deformationCenterMap K i : X ⟶ Y ×_K ℙ¹_K`
is a closed immersion. -/
instance isClosedImmersion_deformationCenterMap (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (i : X ⟶ Y)
    [i.IsOver (Spec (.of K))]
    [IsClosedImmersion i] :
    IsClosedImmersion (deformationCenterMap K i) := by
  have : IsSeparated (pullback.fst (Y ↘ Spec (.of K)) (projectiveLine K ↘ Spec (.of K))) :=
    inferInstance
  have : IsClosedImmersion (deformationCenterMap K i ≫
      pullback.fst (Y ↘ Spec (.of K)) (projectiveLine K ↘ Spec (.of K))) := by
    rw [deformationCenterMap_fst]
    infer_instance
  exact IsClosedImmersion.of_comp (deformationCenterMap K i)
    (pullback.fst (Y ↘ Spec (.of K)) (projectiveLine K ↘ Spec (.of K)))

/-- The quasi-coherent ideal sheaf cutting out the center `X ×_K {0}` inside `Y ×_K ℙ¹_K`. -/
@[expose] noncomputable def deformationCenterIdeal (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (i : X ⟶ Y)
    [i.IsOver (Spec (.of K))] :
    (deformationAmbient K Y).IdealSheafData :=
  (deformationCenterMap K i).ker

/-- Definitional expansion of `deformationCenterIdeal`. -/
theorem deformationCenterIdeal_def (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (i : X ⟶ Y)
    [i.IsOver (Spec (.of K))] :
    deformationCenterIdeal K i = (deformationCenterMap K i).ker := rfl

/-- The **Fulton–MacPherson deformation space** `M_{X/Y} = Bl_{X × {0}}(Y ×_K ℙ¹_K)`. -/
@[expose] noncomputable def deformationSpace (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (i : X ⟶ Y)
    [i.IsOver (Spec (.of K))] :
    Scheme.{u} :=
  (deformationCenterIdeal K i).blowup

/-- Definitional expansion of `deformationSpace`. -/
theorem deformationSpace_def (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (i : X ⟶ Y)
    [i.IsOver (Spec (.of K))] :
    deformationSpace K i = (deformationCenterIdeal K i).blowup := rfl

/-- The blowup morphism `deformationBlowupMap : M_{X/Y} ⟶ Y ×_K ℙ¹_K`. -/
@[expose] noncomputable def deformationBlowupMap (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (i : X ⟶ Y)
    [i.IsOver (Spec (.of K))] :
    deformationSpace K i ⟶ deformationAmbient K Y :=
  (deformationCenterIdeal K i).blowupToBase

/-- Definitional expansion of `deformationBlowupMap`. -/
theorem deformationBlowupMap_def (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (i : X ⟶ Y)
    [i.IsOver (Spec (.of K))] :
    deformationBlowupMap K i = (deformationCenterIdeal K i).blowupToBase := rfl

/-- The flat family projection `deformationToP1 : M_{X/Y} ⟶ ℙ¹_K`. -/
@[expose] noncomputable def deformationToP1 (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (i : X ⟶ Y)
    [i.IsOver (Spec (.of K))] :
    deformationSpace K i ⟶ projectiveLine K :=
  deformationBlowupMap K i ≫
    pullback.snd (Y ↘ Spec (.of K)) (projectiveLine K ↘ Spec (.of K))

/-- The target projection `deformationToTarget : M_{X/Y} ⟶ Y`. -/
@[expose] noncomputable def deformationToTarget (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (i : X ⟶ Y)
    [i.IsOver (Spec (.of K))] :
    deformationSpace K i ⟶ Y :=
  deformationBlowupMap K i ≫
    pullback.fst (Y ↘ Spec (.of K)) (projectiveLine K ↘ Spec (.of K))

/-- Canonical `Spec (.of K)`-scheme structure on `deformationSpace K i`. -/
noncomputable instance instOverDeformationSpace (K : Type u) [Field K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (i : X ⟶ Y)
    [i.IsOver (Spec (.of K))] : (deformationSpace K i).Over (Spec (.of K)) where
  hom := deformationBlowupMap K i ≫ (deformationAmbient K Y ↘ Spec (.of K))

/-- Compatibility of `deformationBlowupMap` with `Spec (.of K)`. -/
instance instIsOverDeformationBlowupMap (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (i : X ⟶ Y)
    [i.IsOver (Spec (.of K))] :
    (deformationBlowupMap K i).IsOver (Spec (.of K)) := ⟨rfl⟩

/-- `deformationToP1` commutes with the structure morphisms to `Spec (.of K)`. -/
@[reassoc]
theorem deformationToP1_comp_over (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (i : X ⟶ Y)
    [i.IsOver (Spec (.of K))] :
    deformationToP1 K i ≫ (projectiveLine K ↘ Spec (.of K)) =
      (deformationSpace K i ↘ Spec (.of K)) := by
  rw [deformationToP1, Category.assoc]
  rfl

/-- `deformationToTarget` commutes with the structure morphisms to `Spec (.of K)`. -/
@[reassoc]
theorem deformationToTarget_comp_over (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (i : X ⟶ Y)
    [i.IsOver (Spec (.of K))] :
    deformationToTarget K i ≫ (Y ↘ Spec (.of K)) =
      (deformationSpace K i ↘ Spec (.of K)) := by
  rw [deformationToTarget, Category.assoc, pullback.condition]
  rfl

/-- The exceptional ideal sheaf `deformationExceptionalIdeal` on `M_{X/Y}`. -/
@[expose] noncomputable def deformationExceptionalIdeal (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (i : X ⟶ Y)
    [i.IsOver (Spec (.of K))] :
    (deformationSpace K i).IdealSheafData :=
  (deformationCenterIdeal K i).comap (deformationBlowupMap K i)

/-- The exceptional divisor ideal sheaf `deformationExceptionalIdeal K i` is effective Cartier. -/
theorem isEffectiveCartier_deformationExceptionalIdeal (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (i : X ⟶ Y)
    [i.IsOver (Spec (.of K))] :
    (deformationExceptionalIdeal K i).IsEffectiveCartier :=
  (deformationCenterIdeal K i).isEffectiveCartier_comap_blowupToBase

/-- Closed immersion `Y ×_K {0} ⟶ Y ×_K ℙ¹_K` of the `0`-fiber of `Y ×_K ℙ¹_K`. -/
@[expose] noncomputable def deformationFiberZeroMap (K : Type u) [Field K] (Y : Scheme.{u})
    [Scheme.Over Y (Spec (.of K))] : Y ⟶ deformationAmbient K Y :=
  pullback.lift (𝟙 Y) ((Y ↘ Spec (.of K)) ≫ projectiveLineZeroPoint K) (by
    rw [Category.id_comp, Category.assoc, projectiveLineZeroPoint_comp_over, Category.comp_id])

/-- `deformationFiberZeroMap K Y` is a closed immersion. -/
instance isClosedImmersion_deformationFiberZeroMap (K : Type u) [Field K] (Y : Scheme.{u})
    [Scheme.Over Y (Spec (.of K))] : IsClosedImmersion (deformationFiberZeroMap K Y) := by
  have : IsSeparated (pullback.fst (Y ↘ Spec (.of K)) (projectiveLine K ↘ Spec (.of K))) :=
    inferInstance
  have : IsClosedImmersion (deformationFiberZeroMap K Y ≫
      pullback.fst (Y ↘ Spec (.of K)) (projectiveLine K ↘ Spec (.of K))) := by
    rw [deformationFiberZeroMap, pullback.lift_fst]
    infer_instance
  exact IsClosedImmersion.of_comp (deformationFiberZeroMap K Y)
    (pullback.fst (Y ↘ Spec (.of K)) (projectiveLine K ↘ Spec (.of K)))

/-- Ideal sheaf cutting out the strict transform $\widetilde{Y \times \{0\}} \subseteq M_{X/Y}$.
-/
@[expose] noncomputable def deformationStrictTransformY0Ideal (K : Type u) [Field K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (i : X ⟶ Y)
    [i.IsOver (Spec (.of K))] : (deformationSpace K i).IdealSheafData :=
  (deformationCenterIdeal K i).strictTransformAlong (deformationBlowupMap K i)
    (deformationFiberZeroMap K Y).ker

/-- The strict transform subscheme $\widetilde{Y \times \{0\}} \subseteq M_{X/Y}$. -/
@[expose] noncomputable def deformationStrictTransformY0 (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (i : X ⟶ Y)
    [i.IsOver (Spec (.of K))] :
    Scheme.{u} :=
  (deformationCenterIdeal K i).strictTransformSubscheme (deformationBlowupMap K i)
    (deformationFiberZeroMap K Y).ker

/-- Canonical closed immersion $\widetilde{Y \times \{0\}} \hookrightarrow M_{X/Y}$. -/
@[expose] noncomputable def deformationStrictTransformY0ι (K : Type u) [Field K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (i : X ⟶ Y)
    [i.IsOver (Spec (.of K))] : deformationStrictTransformY0 K i ⟶ deformationSpace K i :=
  (deformationCenterIdeal K i).strictTransformSubschemeι (deformationBlowupMap K i)
    (deformationFiberZeroMap K Y).ker

/-- `deformationStrictTransformY0ι K i` is a closed immersion. -/
instance isClosedImmersion_deformationStrictTransformY0ι (K : Type u) [Field K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (i : X ⟶ Y)
    [i.IsOver (Spec (.of K))] : IsClosedImmersion (deformationStrictTransformY0ι K i) := by
  dsimp only [deformationStrictTransformY0ι, deformationStrictTransformY0, deformationSpace,
    deformationBlowupMap]
  infer_instance

private lemma exists_isAmple_of_isProjective_spec (K : Type u) [Field K] {Z : Scheme.{u}}
    (p : Z ⟶ Spec (.of K)) [IsProjective p] : ∃ b : LineBundleClass Z, b.IsAmple := by
  obtain ⟨M, _, _, hMfin, j, _, rfl⟩ := (isProjective_iff_exists_proj_symmetricAlgebra p).mp ‹_›
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' K M
  let π : (Fin (n + 1) → K) →ₗ[K] M := g.comp (LinearMap.funLeft K K (Fin.castLE (Nat.le_succ n)))
  have hπ : Function.Surjective π := fun m ↦ by
    obtain ⟨v, rfl⟩ := hg m
    refine ⟨fun j ↦ if h : j.1 < n then v ⟨j.1, h⟩ else 0, congrArg g (funext fun k ↦ ?_)⟩
    simp [k.2]
  have hsurj : Function.Surjective (SymmetricAlgebra.gradedMap K π) := fun b ↦ by
    have htop : Algebra.adjoin K (Set.range (SymmetricAlgebra.ι K M ∘ π)) ≤
        (SymmetricAlgebra.map K π).range := Algebra.adjoin_le <| by
      rintro _ ⟨v, rfl⟩
      exact ⟨SymmetricAlgebra.ι K _ v, SymmetricAlgebra.map_apply_ι K π v⟩
    rw [hπ.range_comp, SymmetricAlgebra.adjoin_range_ι] at htop
    obtain ⟨a, ha⟩ := htop Algebra.mem_top
    exact ⟨a, (SymmetricAlgebra.gradedMap_apply K π a).trans ha⟩
  let mProj := Proj.map (SymmetricAlgebra.gradedMap K π)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ hsurj)
  have : IsClosedImmersion mProj := Proj.isClosedImmersion_map _ _ hsurj
  let ι : Z ⟶ projectiveSpace K n :=
    j ≫ mProj ≫ (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun K (Fin (n + 1)))).hom
  exact ⟨LineBundleClass.pullback ι (LineBundleClass.mk (projectiveSpaceTwistingOne K n)),
    (isAmple_projectiveSpaceTwistingOne K n).pullback_of_isAffineHom ι⟩

section ProjectivityPropernessAndBirationality

variable (K : Type u) [Field K] {X Y : Scheme.{u}}
  [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (i : X ⟶ Y)
  [i.IsOver (Spec (.of K))]

/-- When `Y` is locally Noetherian, the blowup map `deformationBlowupMap K i` is projective. -/
theorem isProjective_deformationBlowupMap [IsLocallyNoetherian Y] :
    IsProjective (deformationBlowupMap K i) := by
  have : IsLocallyNoetherian (deformationAmbient K Y) := inferInstance
  exact (deformationCenterIdeal K i).isProjective_blowupToBase_of_isLocallyNoetherian

/-- When `Y ↘ Spec K` is projective and `Y` is locally Noetherian, the deformation space
`deformationSpace K i` is projective over `Spec (.of K)`. -/
theorem isProjective_deformationSpace [IsProjective (Y ↘ Spec (.of K))]
    [IsLocallyNoetherian Y] :
    IsProjective (deformationSpace K i ↘ Spec (.of K)) := by
  have : Y.IsProjectiveOver K := IsProjective.isProjectiveOver K Y
  have : (projectiveLine K).IsProjectiveOver K := IsProjective.isProjectiveOver K (projectiveLine K)
  have : (deformationAmbient K Y).IsProjectiveOver K :=
    Scheme.instIsProjectiveOverPullback K
  have hprojAmb : IsProjective (deformationAmbient K Y ↘ Spec (.of K)) := inferInstance
  have : IsLocallyNoetherian (deformationAmbient K Y) := inferInstance
  have : IsProjective (deformationBlowupMap K i) := isProjective_deformationBlowupMap K i
  have : IsProper (deformationSpace K i ↘ Spec (.of K)) := by
    change IsProper (deformationBlowupMap K i ≫ (deformationAmbient K Y ↘ Spec (.of K)))
    exact MorphismProperty.comp_mem @IsProper _ _ inferInstance inferInstance
  obtain ⟨b, hb⟩ := exists_isAmple_of_isProjective_spec K (deformationAmbient K Y ↘ Spec (.of K))
  obtain ⟨_, -, hamp⟩ := (deformationCenterIdeal K i).exists_forall_ge_blowup_twist_isAmple hb
  exact LineBundleClass.IsAmple.isProjective_over (X := deformationSpace K i) (hamp le_rfl)

/-- When `Y ↘ Spec K` is proper and `Y` is locally Noetherian, `deformationSpace K i ↘ Spec K` is
proper. -/
theorem isProper_deformationSpace [IsProper (Y ↘ Spec (.of K))] [IsLocallyNoetherian Y] :
    IsProper (deformationSpace K i ↘ Spec (.of K)) := by
  have : IsLocallyNoetherian (deformationAmbient K Y) := inferInstance
  have : IsProjective (deformationBlowupMap K i) := isProjective_deformationBlowupMap K i
  have : IsProper (deformationBlowupMap K i) := inferInstance
  have : IsProper (pullback.snd (Y ↘ Spec (.of K)) (projectiveLine K ↘ Spec (.of K))) :=
    inferInstance
  have : IsProper (deformationAmbient K Y ↘ Spec (.of K)) := by
    change IsProper (pullback.snd (Y ↘ Spec (.of K)) (projectiveLine K ↘ Spec (.of K)) ≫
      (projectiveLine K ↘ Spec (.of K)))
    exact MorphismProperty.comp_mem @IsProper _ _ inferInstance inferInstance
  change IsProper (deformationBlowupMap K i ≫ (deformationAmbient K Y ↘ Spec (.of K)))
  exact MorphismProperty.comp_mem @IsProper _ _ inferInstance inferInstance

/-- When `Y ↘ Spec K` is proper and `Y` is locally Noetherian, the family projection
`deformationToP1 K i : M_{X/Y} ⟶ ℙ¹_K` is proper. -/
theorem isProper_deformationToP1 [IsProper (Y ↘ Spec (.of K))] [IsLocallyNoetherian Y] :
    IsProper (deformationToP1 K i) := by
  have : IsProper (deformationToP1 K i ≫ (projectiveLine K ↘ Spec (.of K))) := by
    rw [deformationToP1_comp_over]
    exact isProper_deformationSpace K i
  exact IsProper.of_comp (deformationToP1 K i) (projectiveLine K ↘ Spec (.of K))

/-- Over the complement `(deformationCenterIdeal K i).support.compl` of the blowup center,
`deformationBlowupMap K i` is an isomorphism. -/
instance isIso_deformationBlowupMap_compl :
    IsIso (deformationBlowupMap K i ∣_ (deformationCenterIdeal K i).support.compl) :=
  (deformationCenterIdeal K i).isIso_blowupToBase_restrict_of_disjoint_support
    disjoint_compl_left

end ProjectivityPropernessAndBirationality

section Integrality

private lemma dense_preimage_of_universallyOpen {A B : Scheme.{u}} (f : A ⟶ B) [UniversallyOpen f]
    {S : Set B} (hS : Dense S) : Dense (f ⁻¹' S) := by
  rw [dense_iff_inter_open]
  intro U hUo ⟨y, hyU⟩
  obtain ⟨z, ⟨x, hxU, rfl⟩, hzS⟩ := dense_iff_inter_open.mp hS (f '' U) (f.isOpenMap U hUo)
    ⟨f y, y, hyU, rfl⟩
  exact ⟨x, hxU, hzS⟩

private lemma chartPullbackIso_nonempty (K : Type u) [Field K] {Y : Scheme.{u}}
    [Scheme.Over Y (Spec (.of K))] (U : Y.affineOpens) (j : Fin 2) :
    let f := Y ↘ Spec (.of K)
    let g := projectiveLine K ↘ Spec (.of K)
    let V := (projectiveLine.polynomialChartι K j).opensRange
    let W := pullback.fst f g ⁻¹ᵁ U.1 ⊓ pullback.snd f g ⁻¹ᵁ V
    Nonempty (W.toScheme ≅ pullback (U.1.ι ≫ f) (V.ι ≫ g)) := by
  intro f g V W
  let m : pullback (U.1.ι ≫ f) (V.ι ≫ g) ⟶ pullback f g :=
    pullback.map (U.1.ι ≫ f) (V.ι ≫ g) f g U.1.ι V.ι (𝟙 _) (Category.comp_id _) (Category.comp_id _)
  have hm_range : Set.range m ⊆ Set.range W.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    refine ⟨?_, ?_⟩
    · change pullback.fst f g (m z) ∈ U.1
      rw [← Scheme.Hom.comp_apply, pullback.lift_fst, Scheme.Hom.comp_apply]
      exact ((pullback.fst (U.1.ι ≫ f) (V.ι ≫ g)) z).2
    · change pullback.snd f g (m z) ∈ V
      rw [← Scheme.Hom.comp_apply, pullback.lift_snd, Scheme.Hom.comp_apply]
      exact ((pullback.snd (U.1.ι ≫ f) (V.ι ≫ g)) z).2
  let hom : W.toScheme ⟶ pullback (U.1.ι ≫ f) (V.ι ≫ g) :=
    pullback.lift ((pullback.fst f g).resLE U.1 W inf_le_left)
      ((pullback.snd f g).resLE V W inf_le_right) (by
        rw [← cancel_mono (𝟙 (Spec (.of K))), Category.assoc, Category.assoc]
        have h1 : (pullback.fst f g).resLE U.1 W inf_le_left ≫ U.1.ι =
            W.ι ≫ pullback.fst f g := Scheme.Hom.resLE_comp_ι _ _
        have h2 : (pullback.snd f g).resLE V W inf_le_right ≫ V.ι =
            W.ι ≫ pullback.snd f g := Scheme.Hom.resLE_comp_ι _ _
        simp only [Category.comp_id, ← Category.assoc, h1, h2]
        rw [Category.assoc, Category.assoc, pullback.condition])
  let inv : pullback (U.1.ι ≫ f) (V.ι ≫ g) ⟶ W.toScheme := IsOpenImmersion.lift W.ι m hm_range
  refine ⟨{ hom := hom, inv := inv, hom_inv_id := ?_, inv_hom_id := ?_ }⟩
  · rw [← cancel_mono W.ι, Category.assoc, Category.id_comp, IsOpenImmersion.lift_fac]
    apply pullback.hom_ext
    · simp [hom, m, Scheme.Hom.resLE_comp_ι]
    · simp [hom, m, Scheme.Hom.resLE_comp_ι]
  · apply pullback.hom_ext
    · rw [← cancel_mono U.1.ι, Category.assoc, Category.id_comp, Category.assoc]
      dsimp only [hom]
      rw [pullback.lift_fst_assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
        IsOpenImmersion.lift_fac]
      dsimp only [m]
      rw [pullback.lift_fst]
    · rw [← cancel_mono V.ι, Category.assoc, Category.id_comp, Category.assoc]
      dsimp only [hom]
      rw [pullback.lift_snd_assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
        IsOpenImmersion.lift_fac]
      dsimp only [m]
      rw [pullback.lift_snd]

private lemma isIntegral_chartPullback (K : Type u) [Field K] {Y : Scheme.{u}}
    [Scheme.Over Y (Spec (.of K))] [IsIntegral Y] (U : Y.affineOpens)
    (hUne : (U.1 : Set Y).Nonempty) (j : Fin 2) :
    let f := Y ↘ Spec (.of K)
    let g := projectiveLine K ↘ Spec (.of K)
    let V := (projectiveLine.polynomialChartι K j).opensRange
    let W := pullback.fst f g ⁻¹ᵁ U.1 ⊓ pullback.snd f g ⁻¹ᵁ V
    IsIntegral W.toScheme := by
  intro f g V W
  obtain ⟨eW⟩ := chartPullbackIso_nonempty K U j
  have : IsAffine U.1.toScheme := U.2
  have : Nonempty U.1.toScheme := hUne.to_subtype
  have hU_int : IsIntegral U.1.toScheme := isIntegral_of_isOpenImmersion U.1.ι
  have hdomU : IsDomain Γ(Y, U.1) := by
    let eU : Spec Γ(Y, U.1) ≅ U.1.toScheme := U.2.isoSpec.symm
    have : IsIntegral (Spec Γ(Y, U.1)) := isIntegral_of_isOpenImmersion eU.hom
    exact (affine_isIntegral_iff Γ(Y, U.1)).mp this
  let rU : K →+* Γ(Y, U.1) :=
    ((f.appLE ⊤ U.1 le_top).hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom)
  let _ : Algebra K Γ(Y, U.1) := rU.toAlgebra
  have hU_eq : U.1.ι ≫ f = U.2.isoSpec.hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap K Γ(Y, U.1))) := by
    have hfrom : U.2.fromSpec ≫ f =
        Spec.map (CommRingCat.ofHom (algebraMap K Γ(Y, U.1))) := by
      change U.2.fromSpec ≫ f =
        Spec.map ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appLE ⊤ U.1 le_top)
      rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top]
      exact (IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) U.2 le_top).symm
    rw [← hfrom, ← Category.assoc]
    congr 1
    exact (IsAffineOpen.isoSpec_hom_fromSpec U.2).symm
  let eV : Spec (.of (Polynomial K)) ≅ V.toScheme :=
    (projectiveLine.polynomialChartι K j).isoOpensRange
  have hV_eq : eV.hom ≫ V.ι ≫ g =
      Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) := by
    rw [← Category.assoc, Scheme.Hom.isoOpensRange_hom_ι,
      projectiveLine.polynomialChartι_over]
  have hV_eq' : V.ι ≫ g = eV.inv ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) := by
    rw [← hV_eq, Iso.inv_hom_id_assoc]
  let f' := Spec.map (CommRingCat.ofHom (algebraMap K Γ(Y, U.1)))
  let g' := Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K)))
  let hpb : IsPullback (pullback.fst (U.1.ι ≫ f) (V.ι ≫ g) ≫ U.2.isoSpec.hom)
      (pullback.snd (U.1.ι ≫ f) (V.ι ≫ g) ≫ eV.inv) f' g' := by
    refine (IsPullback.of_hasPullback (U.1.ι ≫ f) (V.ι ≫ g)).of_iso (Iso.refl _)
      U.2.isoSpec eV.symm (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp
    · dsimp only [Iso.refl_hom]; rw [Category.comp_id]; exact hU_eq
    · dsimp only [Iso.refl_hom]; rw [Category.comp_id]; exact hV_eq'
  let e1 : pullback (U.1.ι ≫ f) (V.ι ≫ g) ≅ pullback f' g' := hpb.isoPullback
  let e2 : pullback f' g' ≅ Spec (.of (Γ(Y, U.1) ⊗[K] Polynomial K)) :=
    pullbackSpecIso K Γ(Y, U.1) (Polynomial K)
  let e3 : Spec (.of (Γ(Y, U.1) ⊗[K] Polynomial K)) ≅ Spec (.of (Polynomial Γ(Y, U.1))) :=
    Scheme.Spec.mapIso (polyEquivTensor K Γ(Y, U.1)).toCommRingCatIso.op
  let eTot : W.toScheme ≅ Spec (.of (Polynomial Γ(Y, U.1))) := eW ≪≫ e1 ≪≫ e2 ≪≫ e3
  have : IsIntegral (Spec (.of (Polynomial Γ(Y, U.1)))) := inferInstance
  have : Nonempty W.toScheme := ⟨eTot.inv (Nonempty.some inferInstance)⟩
  exact isIntegral_of_isOpenImmersion eTot.hom

private lemma isReduced_stalk_of_isIntegral_open {X : Scheme.{u}} (W : X.Opens)
    [IsIntegral W.toScheme] (z : X) (hz : z ∈ W) : _root_.IsReduced (X.presheaf.stalk z) := by
  let zW : W.toScheme := ⟨z, hz⟩
  have : IsIso (W.ι.stalkMap zW) := inferInstance
  exact isReduced_of_injective _
    (asIso (W.ι.stalkMap zW)).commRingCatIsoToRingEquiv.injective

/-- When `Y` is an integral scheme over `K`, `deformationAmbient K Y = Y ×_K ℙ¹_K` is integral. -/
theorem isIntegral_deformationAmbient (K : Type u) [Field K] (Y : Scheme.{u})
    [Scheme.Over Y (Spec (.of K))] [IsIntegral Y] :
    IsIntegral (deformationAmbient K Y) := by
  let f := Y ↘ Spec (.of K)
  let g := projectiveLine K ↘ Spec (.of K)
  have hstalk : ∀ z : deformationAmbient K Y,
      _root_.IsReduced ((deformationAmbient K Y).presheaf.stalk z) := by
    intro z
    obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset
      (show pullback.fst f g z ∈ (⊤ : Y.Opens) from trivial)
    have hzV : pullback.snd f g z ∈
        Set.range (projectiveLine.polynomialChartι K 0) ∪
          Set.range (projectiveLine.polynomialChartι K 1) := by
      rw [projectiveLine.range_polynomialChartι_union_range_polynomialChartι]
      trivial
    have hzV' : ∃ j : Fin 2,
      pullback.snd f g z ∈ (projectiveLine.polynomialChartι K j).opensRange := by
      rcases hzV with ⟨x, hx⟩ | ⟨x, hx⟩
      · exact ⟨0, ⟨x, hx⟩⟩
      · exact ⟨1, ⟨x, hx⟩⟩
    obtain ⟨j, hj⟩ := hzV'
    let V := (projectiveLine.polynomialChartι K j).opensRange
    let W := pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V
    have hzW : z ∈ W := ⟨hyU, hj⟩
    have : IsIntegral W.toScheme :=
      isIntegral_chartPullback K ⟨U, hU⟩ ⟨pullback.fst f g z, hyU⟩ j
    exact isReduced_stalk_of_isIntegral_open W z hzW
  have hred : IsReduced (deformationAmbient K Y) :=
    isReduced_of_isReduced_stalk (deformationAmbient K Y)
  have hirr : IrreducibleSpace (deformationAmbient K Y) := by
    obtain ⟨y₀⟩ : Nonempty Y := inferInstance
    obtain ⟨U₀, hU₀, hyU₀, -⟩ :=
      exists_isAffineOpen_mem_and_subset (show y₀ ∈ (⊤ : Y.Opens) from trivial)
    let V₀ := (projectiveLine.polynomialChartι K 0).opensRange
    let W₀ := pullback.fst f g ⁻¹ᵁ U₀ ⊓ pullback.snd f g ⁻¹ᵁ V₀
    have hU₀_dense : Dense (U₀ : Set Y) := U₀.isOpen.dense ⟨y₀, hyU₀⟩
    have hV₀_ne : (V₀ : Set (projectiveLine K)).Nonempty :=
      ⟨projectiveLineZeroPoint K (default : Spec (.of K)),
        ⟨Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K))) default, rfl⟩⟩
    have hV₀_dense : Dense (V₀ : Set (projectiveLine K)) := V₀.isOpen.dense hV₀_ne
    have hW₀_dense : Dense (W₀ : Set (deformationAmbient K Y)) :=
      Dense.inter_of_isOpen_left
        (dense_preimage_of_universallyOpen (pullback.fst f g) hU₀_dense)
        (dense_preimage_of_universallyOpen (pullback.snd f g) hV₀_dense)
        (U₀.isOpen.preimage (pullback.fst f g).continuous)
    have hW₀_int : IsIntegral W₀.toScheme :=
      isIntegral_chartPullback K ⟨U₀, hU₀⟩ ⟨y₀, hyU₀⟩ 0
    have hW₀_irr : IsIrreducible (W₀ : Set (deformationAmbient K Y)) := by
      rw [← Scheme.Opens.range_ι, ← Set.image_univ]
      exact (@IrreducibleSpace.isIrreducible_univ W₀.toScheme _ _).image _
        W₀.ι.continuous.continuousOn
    exact (irreducibleSpace_def _).mpr
      (by
        rw [Set.top_eq_univ, ← hW₀_dense.closure_eq]
        exact hW₀_irr.closure)
  exact isIntegral_of_irreducibleSpace_of_isReduced (deformationAmbient K Y)

/-- When `Y` is integral and `deformationCenterIdeal K i ≠ ⊥`, the deformation space
`deformationSpace K i = Bl_{X × {0}}(Y ×_K ℙ¹_K)` is an integral scheme. -/
theorem isIntegral_deformationSpace (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (i : X ⟶ Y)
    [i.IsOver (Spec (.of K))]
    [IsIntegral Y] (hI : deformationCenterIdeal K i ≠ ⊥) :
    IsIntegral (deformationSpace K i) := by
  have : IsIntegral (deformationAmbient K Y) := isIntegral_deformationAmbient K Y
  exact (deformationCenterIdeal K i).isIntegral_blowup hI

end Integrality

end GlobalDeformationSpace

/-! ### 3. Internal Verification Witnesses (Private / Unnamed) -/

section Witnesses

example :
    IsSMulRegular (extendedReesAlgebra Ideal.NormalConeWitnesses.mvPolySpanPairRat)
      (deformationParam Ideal.NormalConeWitnesses.mvPolySpanPairRat) :=
  isSMulRegular_deformationParam Ideal.NormalConeWitnesses.mvPolySpanPairRat

example : deformationParam Ideal.NormalConeWitnesses.mvPolySpanPairRat ≠ 0 := by
  intro h
  have h1 := congrArg
    (fun x : extendedReesAlgebra Ideal.NormalConeWitnesses.mvPolySpanPairRat ↦ x.1.coeff (-1)) h
  change (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial (MvPolynomial (Fin 2) ℚ)).coeff (-1) =
    0 at h1
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h1
  exact one_ne_zero h1

example : ¬ IsUnit (deformationParam Ideal.NormalConeWitnesses.mvPolySpanPairRat) := by
  rintro ⟨u, hu⟩
  have h0 : extendedReesToAssociatedGraded Ideal.NormalConeWitnesses.mvPolySpanPairRat
      (deformationParam Ideal.NormalConeWitnesses.mvPolySpanPairRat) = 0 :=
    extendedReesToAssociatedGraded_deformationParam Ideal.NormalConeWitnesses.mvPolySpanPairRat
  have h1 : extendedReesToAssociatedGraded Ideal.NormalConeWitnesses.mvPolySpanPairRat
      ((u : extendedReesAlgebra Ideal.NormalConeWitnesses.mvPolySpanPairRat) * u.inv) = 1 := by
    rw [u.val_inv, map_one]
  rw [map_mul, hu, h0, zero_mul] at h1
  have hdeg0 := DFunLike.congr_fun h1 0
  rw [DirectSum.zero_apply] at hdeg0
  symm at hdeg0
  change (1 : Ideal.NormalConeWitnesses.mvPolySpanPairRat.AssociatedGraded) 0 = 0 at hdeg0
  have hne : (1 : Ideal.NormalConeWitnesses.mvPolySpanPairRat.AssociatedGraded) 0 ≠ 0 := by
    have hq :
        Ideal.AssociatedGraded.mk Ideal.NormalConeWitnesses.mvPolySpanPairRat 0 1 = 1 :=
      Ideal.AssociatedGraded.mk_zero_one
    rw [← hq, Ideal.AssociatedGraded.mk_apply, DirectSum.of_eq_same]
    intro hmk
    rw [Submodule.Quotient.mk_eq_zero, zero_add, pow_one] at hmk
    have hmem : (1 : MvPolynomial (Fin 2) ℚ) ∈
        Ideal.NormalConeWitnesses.mvPolySpanPairRat := by
      exact hmk
    have hle : Ideal.NormalConeWitnesses.mvPolySpanPairRat ≤
        RingHom.ker (MvPolynomial.eval (fun _ : Fin 2 ↦ (0 : ℚ))) := by
      rw [Ideal.NormalConeWitnesses.mvPolySpanPairRat_def, Ideal.span_le]
      rintro _ (rfl | rfl) <;> (rw [SetLike.mem_coe, RingHom.mem_ker]; simp)
    have hker := hle hmem
    rw [RingHom.mem_ker, map_one] at hker
    exact one_ne_zero hker
  exact hne hdeg0

example :
    Function.Surjective
      (extendedReesToQuotientPoly Ideal.NormalConeWitnesses.mvPolySpanPairRat) :=
  extendedReesToQuotientPoly_surjective Ideal.NormalConeWitnesses.mvPolySpanPairRat

example :
    Nonempty (Ideal.NormalConeWitnesses.mvPolySpanPairRat.projectiveNormalCone ≅
      Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule
        (MvPolynomial (Fin 2) ℚ ⧸ Ideal.NormalConeWitnesses.mvPolySpanPairRat)
        ((MvPolynomial (Fin 2) ℚ ⧸ Ideal.NormalConeWitnesses.mvPolySpanPairRat) ⊗[
          MvPolynomial (Fin 2) ℚ] Ideal.NormalConeWitnesses.mvPolySpanPairRat))) :=
  ⟨projectiveNormalConeIsoProjSymmetricOfIsLinearType
    Ideal.NormalConeWitnesses.isLinearType_span_pair_rat⟩

example : IsClosedImmersion (projectiveLineZeroPoint ℚ) := inferInstance

example : IsProjective (deformationSpace ℚ (projectiveLineZeroPoint ℚ) ↘ Spec (.of ℚ)) :=
  isProjective_deformationSpace ℚ (projectiveLineZeroPoint ℚ)

example : IsProper (deformationSpace ℚ (projectiveLineZeroPoint ℚ) ↘ Spec (.of ℚ)) :=
  isProper_deformationSpace ℚ (projectiveLineZeroPoint ℚ)

example : IsProper (deformationToP1 ℚ (projectiveLineZeroPoint ℚ)) :=
  isProper_deformationToP1 ℚ (projectiveLineZeroPoint ℚ)

example : (deformationExceptionalIdeal ℚ (projectiveLineZeroPoint ℚ)).IsEffectiveCartier :=
  isEffectiveCartier_deformationExceptionalIdeal ℚ (projectiveLineZeroPoint ℚ)

example : IsIntegral (deformationSpace ℚ (projectiveLineZeroPoint ℚ)) := by
  refine isIntegral_deformationSpace ℚ (projectiveLineZeroPoint ℚ) ?_
  intro hbot
  have : IsIntegral (deformationAmbient ℚ (projectiveLine ℚ)) :=
    isIntegral_deformationAmbient ℚ (projectiveLine ℚ)
  have : IsReduced (deformationAmbient ℚ (projectiveLine ℚ)) := inferInstance
  have hsupp : (deformationCenterIdeal ℚ (projectiveLineZeroPoint ℚ)).support = ⊤ :=
    (Scheme.IdealSheafData.support_eq_top_iff).mpr hbot
  have hne : ∃ z : deformationAmbient ℚ (projectiveLine ℚ),
      z ∉ (deformationCenterIdeal ℚ (projectiveLineZeroPoint ℚ)).support := by
    have h0 : Nonempty (Spec (.of ℚ)) := inferInstance
    let x₀ : Spec (.of ℚ) := h0.some
    let fz : Spec (.of ℚ) ⟶ deformationAmbient ℚ (projectiveLine ℚ) :=
      pullback.lift (projectiveLineZeroPoint ℚ) (projectiveLine.infinitySection ℚ)
        (by rw [projectiveLineZeroPoint_comp_over, projectiveLine.infinitySection_over])
    refine ⟨fz x₀, fun hz ↦ ?_⟩
    have hsupp_eq : ((deformationCenterIdeal ℚ (projectiveLineZeroPoint ℚ)).support :
        Set (deformationAmbient ℚ (projectiveLine ℚ))) =
        Set.range (deformationCenterMap ℚ (projectiveLineZeroPoint ℚ)) := by
      rw [deformationCenterIdeal_def, Scheme.Hom.support_ker,
        (deformationCenterMap ℚ (projectiveLineZeroPoint
        ℚ)).isClosedEmbedding.isClosed_range.closure_eq]
    have hz' : fz x₀ ∈ Set.range (deformationCenterMap ℚ (projectiveLineZeroPoint ℚ)) := by
      rw [← hsupp_eq]
      exact hz
    obtain ⟨w, hw⟩ := hz'
    have hw_eq : pullback.snd (projectiveLine ℚ ↘ Spec (.of ℚ)) (projectiveLine ℚ ↘ Spec (.of ℚ))
        (deformationCenterMap ℚ (projectiveLineZeroPoint ℚ) w) =
        projectiveLine.infinitySection ℚ x₀ := by
      rw [hw]
      change (fz ≫ pullback.snd _ _) x₀ = _
      rw [pullback.lift_snd]
    rw [← Scheme.Hom.comp_apply, deformationCenterMap_snd] at hw_eq
    have hpt : projectiveLine.infinitySection ℚ x₀ ∈
        Set.range (projectiveLine.polynomialChartι ℚ 0) := by
      rw [← hw_eq]
      exact ⟨_, rfl⟩
    exact projectiveLine.infinitySection_notMem_range_polynomialChartι ℚ x₀ hpt
  obtain ⟨z, hz⟩ := hne
  exact hz (hsupp.symm ▸ trivial)

end Witnesses

end PaperLib.AlgebraicGeometry.RiemannRoch.NormalConeGRR
