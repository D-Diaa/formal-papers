/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.AffineSpace.DominantFibers
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.RingTheory.Ideal.MinimalPrime.Basic
import TauCeti.RingTheory.Ideal.MinimalPrime.Finite
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.KrullDimension.Quotient

/-!
# Characteristic-Zero Generic Fiber Cardinality for Componentwise-Dominant Morphisms

This module establishes the characteristic-zero generic fiber exact count for componentwise-dominant
morphisms (`exists_ne_zero_fiberSet_ncard_eq_morphismDegree`, Heintz 1983 Proposition 1(ii)) along
with the parabola degree-2 witness (`parabolaIdeal_morphismDegree`, `parabolaIdeal_fiberSet_ncard`)
and the characteristic-2 Frobenius sharpness counterexample
(`parabolaIdeal_charTwo_fiberSet_ncard_lt_morphismDegree`). All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.AlgebraicGeometry.AffineSpace.doubleQuotComapEquiv`: canonical `K`-algebra isomorphism
  `(K[X] ⧸ I) ⧸ P ≃ₐ[K] K[X] ⧸ P.comap (mk I)`.
* `PaperLib.AlgebraicGeometry.AffineSpace.exists_ne_zero_fiberSet_ncard_eq_morphismDegree`: over an
  algebraically closed field of characteristic zero, every componentwise-dominant morphism
  `φ : K[Y₁, ..., Y_r] →ₐ[K] K[X₁, ..., X_n] ⧸ I` from a pure `r`-dimensional reduced affine
  algebra has exact fiber cardinality `morphismDegree hφ` on a nonempty principal Zariski open
  subset `D(h) ⊆ 𝔸^r`.
* `PaperLib.AlgebraicGeometry.AffineSpace.parabolaIdeal`,
  `PaperLib.AlgebraicGeometry.AffineSpace.parabolaProj`,
  `PaperLib.AlgebraicGeometry.AffineSpace.parabolaIdeal_isPrime`,
  `PaperLib.AlgebraicGeometry.AffineSpace.parabolaIdeal_isPureDimensional`,
  `PaperLib.AlgebraicGeometry.AffineSpace.isComponentwiseDominant_parabolaProj`,
  `PaperLib.AlgebraicGeometry.AffineSpace.parabolaIdeal_morphismDegree`,
  `PaperLib.AlgebraicGeometry.AffineSpace.parabolaIdeal_fiberSet_ncard`: positive parabola witness
  over any field and exact fiber cardinalities in characteristic zero (`2` generically, `1` at `0`).
* `PaperLib.AlgebraicGeometry.AffineSpace.parabolaIdeal_charTwo_fiberSet_ncard_lt_morphismDegree`:
  characteristic-2 sharpness counterexample over `AlgebraicClosure (ZMod 2)` where `morphismDegree`
  is `2` yet every fiber has cardinality `1 < 2`.

## References

* J. Heintz, *Definability and fast quantifier elimination in algebraically closed fields* (1983),
  Theoretical Computer Science 24(3), 239--277, doi:10.1016/0304-3975(83)90002-6.
* W. Fulton, *Intersection Theory* (1998), 2nd ed., Springer, doi:10.1007/978-1-4612-1700-8.
* [R. Hartshorne, *Algebraic geometry*][har77] (1977), Graduate Texts in Mathematics 52,
  Springer-Verlag, New York-Heidelberg, ISBN 0-387-90244-9, doi:10.1007/978-1-4757-3849-0.
-/

public section

open MvPolynomial Ideal
open scoped nonZeroDivisors

namespace PaperLib.AlgebraicGeometry.AffineSpace

/-! ### Section 1: Characteristic-Zero Generic Fiber Exact Count -/

section GenericFiberCount

variable {K : Type*} [Field K]

/-- Clear denominators of a polynomial `q ∈ (FractionRing R)[T]` by a single nonzero scalar
`c ∈ R`. -/
private theorem exists_clear_denoms_poly {R : Type*} [CommRing R] [IsDomain R]
    (q : Polynomial (FractionRing R)) :
    ∃ c : R, c ≠ 0 ∧ ∃ qR : Polynomial R,
      qR.map (algebraMap R (FractionRing R)) =
        Polynomial.C (algebraMap R (FractionRing R) c) * q := by
  classical
  let F := FractionRing R
  have hq : ∀ i : Fin (q.natDegree + 1), ∃ (a : R) (b : R⁰),
      algebraMap R F b.1 * q.coeff i.1 = algebraMap R F a := fun i ↦ by
    obtain ⟨a, b, h⟩ := IsLocalization.exists_mk'_eq R⁰ (q.coeff i.1)
    exact ⟨a, b, by rw [← h, mul_comm, IsLocalization.mk'_spec]⟩
  choose a b hab using hq
  let c : R := ∏ i : Fin (q.natDegree + 1), (b i).1
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ nonZeroDivisors.coe_ne_zero (b i)
  refine ⟨c, hc, ∑ i : Fin (q.natDegree + 1),
    Polynomial.C ((∏ j ∈ Finset.univ.erase i, (b j).1) * a i) * Polynomial.X ^ i.1, ?_⟩
  ext k
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < q.natDegree + 1
  · rw [Finset.sum_eq_single ⟨k, hk⟩
      (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hj)
      (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hc_eq : c = (∏ j ∈ Finset.univ.erase (⟨k, hk⟩ : Fin _), (b j).1) * (b ⟨k, hk⟩).1 := by
      rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun j ↦ (b j).1) (Finset.mem_univ _)]
    rw [hc_eq, map_mul, map_mul, mul_assoc, hab ⟨k, hk⟩]
  · rw [Finset.sum_eq_zero (fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega), map_zero,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

/-- The minimal polynomial of a nonzero integral element in a field extension has nonzero constant
term. -/
private theorem minpoly_coeff_zero_ne_zero {F E : Type*} [Field F] [Field E] [Algebra F E]
    {x : E} (hx : x ≠ 0) (hint : IsIntegral F x) : (minpoly F x).coeff 0 ≠ 0 := fun h0 ↦ by
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr h0
  rcases (minpoly.irreducible hint).isUnit_or_isUnit hq with hX | hqU
  · exact Polynomial.not_isUnit_X hX
  · have hrt : Polynomial.aeval x (minpoly F x) = 0 := minpoly.aeval F x
    rw [hq, map_mul, Polynomial.aeval_X] at hrt
    have hq0 := (mul_eq_zero.mp hrt).resolve_left hx
    obtain ⟨c, hcU, rfl⟩ := Polynomial.isUnit_iff.mp hqU
    rw [Polynomial.aeval_C, map_eq_zero_iff _ (algebraMap F E).injective] at hq0
    exact hcU.ne_zero hq0

/-- Clear denominators of a separable integral element `α` over `FractionRing R` to obtain a monic
polynomial `f ∈ R[T]` annihilating `c * α` together with a Bezout witness `u f + v f' = s ≠ 0`. -/
private theorem exists_monic_poly_over_ring {R E : Type*} [CommRing R] [IsDomain R] [Field E]
    [Algebra (FractionRing R) E]
    (α : E) (hα : IsIntegral (FractionRing R) α) (hsep : (minpoly (FractionRing R) α).Separable) :
    ∃ c : R, c ≠ 0 ∧ ∃ (f u v : Polynomial R) (s : R),
      s ≠ 0 ∧ f.Monic ∧ f.natDegree = (minpoly (FractionRing R) α).natDegree ∧
      Polynomial.aeval (algebraMap (FractionRing R) E (algebraMap R (FractionRing R) c) * α)
        (f.map (algebraMap R (FractionRing R))) = 0 ∧
      u * f + v * f.derivative = Polynomial.C s := by
  classical
  let F := FractionRing R
  let p : Polynomial F := minpoly F α
  have hp_monic : p.Monic := minpoly.monic hα
  let d := p.natDegree
  obtain ⟨c, hc, pR, hpR⟩ := exists_clear_denoms_poly (R := R) p
  let f : Polynomial R :=
    Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (c ^ (d - 1 - i.1) * pR.coeff i.1) *
      Polynomial.X ^ i.1
  have hsum_deg : (∑ i : Fin d, Polynomial.C (c ^ (d - 1 - i.1) * pR.coeff i.1) *
      Polynomial.X ^ i.1).degree < (d : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun i _ ↦
      (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr i.2)
  have hf_deg_eq : f.degree = (d : WithBot ℕ) := by
    rw [show f = Polynomial.X ^ d + _ from rfl,
      Polynomial.degree_add_eq_left_of_degree_lt
        (by simpa [Polynomial.degree_X_pow] using hsum_deg),
      Polynomial.degree_X_pow]
  have hf_deg : f.natDegree = d := Polynomial.natDegree_eq_of_degree_eq_some hf_deg_eq
  have hf_monic : f.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hf_deg, Polynomial.coeff_add,
      Polynomial.coeff_X_pow_self, Polynomial.coeff_eq_zero_of_degree_lt hsum_deg, add_zero]
  let cF : F := algebraMap R F c
  have hcF : cF ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hc
  have hpR_coeff : ∀ i : Fin d, algebraMap R F (pR.coeff i.1) = cF * p.coeff i.1 := fun i ↦ by
    have h := congrArg (fun q : Polynomial F ↦ q.coeff i.1) hpR
    simpa [Polynomial.coeff_map, Polynomial.coeff_C_mul] using h
  have hp_sum : p = Polynomial.X ^ d +
      ∑ i : Fin d, Polynomial.C (p.coeff i.1) * Polynomial.X ^ i.1 := by
    ext k
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
    have hsc : (∑ i : Fin d, Polynomial.C (p.coeff i.1) * Polynomial.X ^ i.1).coeff k =
        ∑ i : Fin d, (Polynomial.C (p.coeff i.1) * Polynomial.X ^ i.1).coeff k := by
      simp [← Polynomial.lcoeff_apply]
    rw [hsc]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k = d
    · subst hk
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        Finset.sum_eq_zero (fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega),
        add_zero, hp_monic.coeff_natDegree]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), zero_add]
      by_cases hlt : k < d
      · rw [Finset.sum_eq_single ⟨k, hlt⟩
          (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hj)
          (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      · rw [Finset.sum_eq_zero (fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have hpoly_eq : f.map (algebraMap R F) =
      Polynomial.C (cF ^ d) * (p.comp (Polynomial.C cF⁻¹ * Polynomial.X)) := by
    have hcomp_term : ∀ (a : F) (k : ℕ),
        (Polynomial.C a * Polynomial.X ^ k).comp (Polynomial.C cF⁻¹ * Polynomial.X) =
          Polynomial.C (a * cF⁻¹ ^ k) * Polynomial.X ^ k := fun a k ↦ by
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, mul_pow,
        ← map_pow, ← mul_assoc, ← map_mul]
    rw [show f = Polynomial.X ^ d + ∑ i : Fin d,
        Polynomial.C (c ^ (d - 1 - i.1) * pR.coeff i.1) * Polynomial.X ^ i.1 from rfl]
    conv_rhs => rw [hp_sum]
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.add_comp, Polynomial.pow_comp,
      Polynomial.X_comp, Polynomial.sum_comp, mul_add, Finset.mul_sum]
    have hlead : Polynomial.C (cF ^ d) * (Polynomial.C cF⁻¹ * Polynomial.X) ^ d =
        Polynomial.X ^ d := by
      rw [mul_pow, ← mul_assoc, ← Polynomial.C_pow, ← Polynomial.C_mul, ← mul_pow,
        mul_inv_cancel₀ hcF, one_pow, map_one, one_mul]
    rw [hlead]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcomp_term, ← mul_assoc, ← map_mul]
    congr 2
    rw [map_mul, map_pow, hpR_coeff i]
    have hexp : d - 1 - i.1 + 1 + i.1 = d := by omega
    calc cF ^ (d - 1 - i.1) * (cF * p.coeff i.1)
        = cF ^ (d - 1 - i.1 + 1) * p.coeff i.1 := by rw [pow_succ]; ring
      _ = (cF ^ (d - 1 - i.1 + 1) * cF ^ i.1 * cF⁻¹ ^ i.1) * p.coeff i.1 := by
          rw [mul_assoc (cF ^ (d - 1 - i.1 + 1)), ← mul_pow, mul_inv_cancel₀ hcF, one_pow, mul_one]
      _ = cF ^ d * (p.coeff i.1 * cF⁻¹ ^ i.1) := by rw [← pow_add, hexp]; ring
  have hf_aeval : Polynomial.aeval (algebraMap F E cF * α) (f.map (algebraMap R F)) = 0 := by
    rw [hpoly_eq, map_mul, Polynomial.aeval_comp, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    simp only [Polynomial.aeval_C]
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcF, map_one, one_mul, minpoly.aeval, mul_zero]
  have hf_sep : (f.map (algebraMap R F)).Separable := by
    rw [hpoly_eq]
    refine Polynomial.Separable.unit_mul (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr
      (pow_ne_zero d hcF))) ?_
    rw [Polynomial.separable_def'] at hsep ⊢
    obtain ⟨U, V, hUV⟩ := hsep
    refine ⟨U.comp (Polynomial.C cF⁻¹ * Polynomial.X),
      Polynomial.C cF * V.comp (Polynomial.C cF⁻¹ * Polynomial.X), ?_⟩
    rw [Polynomial.derivative_comp, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
      zero_add, Polynomial.derivative_X, mul_one]
    have hcomp := congrArg (fun q : Polynomial F ↦ q.comp (Polynomial.C cF⁻¹ * Polynomial.X)) hUV
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.one_comp] at hcomp
    calc U.comp (Polynomial.C cF⁻¹ * Polynomial.X) * p.comp (Polynomial.C cF⁻¹ * Polynomial.X) +
          Polynomial.C cF * V.comp (Polynomial.C cF⁻¹ * Polynomial.X) *
            (Polynomial.C cF⁻¹ * p.derivative.comp (Polynomial.C cF⁻¹ * Polynomial.X))
        = U.comp (Polynomial.C cF⁻¹ * Polynomial.X) * p.comp (Polynomial.C cF⁻¹ * Polynomial.X) +
          V.comp (Polynomial.C cF⁻¹ * Polynomial.X) *
            p.derivative.comp (Polynomial.C cF⁻¹ * Polynomial.X) *
            (Polynomial.C cF * Polynomial.C cF⁻¹) := by ring
      _ = 1 := by rw [← map_mul, mul_inv_cancel₀ hcF, map_one, mul_one, hcomp]
  obtain ⟨U, V, hUV⟩ := (Polynomial.separable_def' _).mp hf_sep
  obtain ⟨s₁, hs₁, u₁, hu₁⟩ := exists_clear_denoms_poly (R := R) U
  obtain ⟨s₂, hs₂, v₂, hv₂⟩ := exists_clear_denoms_poly (R := R) V
  refine ⟨c, hc, f, Polynomial.C s₂ * u₁, Polynomial.C s₁ * v₂, s₁ * s₂, mul_ne_zero hs₁ hs₂,
    hf_monic, hf_deg, hf_aeval, ?_⟩
  apply Polynomial.map_injective (f := algebraMap R F) (IsFractionRing.injective R F)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
  rw [show u₁.map (algebraMap R F) = Polynomial.C (algebraMap R F s₁) * U from hu₁,
    show v₂.map (algebraMap R F) = Polynomial.C (algebraMap R F s₂) * V from hv₂,
    ← Polynomial.derivative_map]
  calc Polynomial.C (algebraMap R F s₂) * (Polynomial.C (algebraMap R F s₁) * U) *
        f.map (algebraMap R F) +
      Polynomial.C (algebraMap R F s₁) * (Polynomial.C (algebraMap R F s₂) * V) *
        (f.map (algebraMap R F)).derivative
      = Polynomial.C (algebraMap R F (s₁ * s₂)) *
        (U * f.map (algebraMap R F) + V * (f.map (algebraMap R F)).derivative) := by
          rw [map_mul, map_mul]; ring
    _ = Polynomial.C (algebraMap R F (s₁ * s₂)) := by rw [hUV, mul_one]

/-- Canonical `K`-algebra isomorphism `(K[X] ⧸ I) ⧸ P ≃ₐ[K] K[X] ⧸ P.comap (mk I)`. -/
noncomputable def doubleQuotComapEquiv {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K))
    (P : Ideal (MvPolynomial (Fin n) K ⧸ I)) :
    ((MvPolynomial (Fin n) K ⧸ I) ⧸ P) ≃ₐ[K]
      (MvPolynomial (Fin n) K ⧸ P.comap (Ideal.Quotient.mk I)) :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ P (Ideal.Quotient.liftₐ I
      (Ideal.Quotient.mkₐ K (P.comap (Ideal.Quotient.mk I))) fun p hp ↦ by
        change Ideal.Quotient.mk (P.comap (Ideal.Quotient.mk I)) p = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        change Ideal.Quotient.mk I p ∈ P
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]; exact P.zero_mem)
      fun a ha ↦ by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
        change Ideal.Quotient.mk (P.comap (Ideal.Quotient.mk I)) p = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr ha)
    (Ideal.Quotient.liftₐ (P.comap (Ideal.Quotient.mk I))
      ((Ideal.Quotient.mkₐ K P).comp (Ideal.Quotient.mkₐ K I)) fun p hp ↦ by
        change Ideal.Quotient.mk P (Ideal.Quotient.mk I p) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hp)
    (by
      apply AlgHom.ext fun x ↦ ?_
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl)
    (by
      apply AlgHom.ext fun x ↦ ?_
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      rfl)

@[simp]
theorem doubleQuotComapEquiv_mk {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K))
    (P : Ideal (MvPolynomial (Fin n) K ⧸ I)) (p : MvPolynomial (Fin n) K) :
    doubleQuotComapEquiv I P (Ideal.Quotient.mk P (Ideal.Quotient.mk I p)) =
      Ideal.Quotient.mk (P.comap (Ideal.Quotient.mk I)) p := by
  rfl

/-- Given a monic separable relation `f(θ) = 0` over `R = K[Y]` and coordinate expressions
`D · X_j = g_j(θ)` together with Bezout and divisibility witnesses in `R[T]`, every fiber over
`y ∈ D(h)` is in bijection with the roots of `f(y, T)` over an algebraically closed field `K`. -/
private theorem component_fiber_eq_image_roots [IsAlgClosed K] {n r : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K))
    (φ : MvPolynomial (Fin r) K →ₐ[K] MvPolynomial (Fin n) K ⧸ I)
    (P : Ideal (MvPolynomial (Fin n) K ⧸ I))
    (G : Finset (MvPolynomial (Fin n) K))
    (hG : Ideal.span (G : Set (MvPolynomial (Fin n) K)) = P.comap (Ideal.Quotient.mk I))
    (f u v : Polynomial (MvPolynomial (Fin r) K)) (s D eθ : MvPolynomial (Fin r) K)
    (hf_monic : f.Monic) (hbez : u * f + v * f.derivative = Polynomial.C s)
    (θB : (MvPolynomial (Fin n) K ⧸ I) ⧸ P) (θPoly : MvPolynomial (Fin n) K)
    (hθ_mk : Ideal.Quotient.mk P (Ideal.Quotient.mk I θPoly) = θB)
    (hfB : Polynomial.eval₂ ((Ideal.Quotient.mk P).comp φ.toRingHom) θB f = 0)
    (gj' : Fin n → Polynomial (MvPolynomial (Fin r) K))
    (hgj' : ∀ j : Fin n,
      Ideal.Quotient.mk P (φ D) * Ideal.Quotient.mk P (Ideal.Quotient.mk I (X j)) =
        Polynomial.eval₂ ((Ideal.Quotient.mk P).comp φ.toRingHom) θB (gj' j))
    (homogSub : MvPolynomial (Fin n) K → Polynomial (MvPolynomial (Fin r) K))
    (hhomog_def : ∀ p, homogSub p =
      ∑ m ∈ p.support, Polynomial.C (MvPolynomial.C (p.coeff m) *
        D ^ (p.totalDegree - m.sum fun _ k ↦ k)) * ∏ j : Fin n, (gj' j) ^ (m j))
    (eg : G → MvPolynomial (Fin r) K) (wg : G → Polynomial (MvPolynomial (Fin r) K))
    (hwg : ∀ g : G, Polynomial.C (eg g) * homogSub g.1 = f * wg g)
    (wθ : Polynomial (MvPolynomial (Fin r) K))
    (hwθ : Polynomial.C eθ *
      (homogSub θPoly - Polynomial.C (D ^ θPoly.totalDegree) * Polynomial.X) = f * wθ)
    (φPoly : Fin r → MvPolynomial (Fin n) K)
    (hφPoly : ∀ i : Fin r, Ideal.Quotient.mk I (φPoly i) = φ (X i))
    (eφ : Fin r → MvPolynomial (Fin r) K) (wφ : Fin r → Polynomial (MvPolynomial (Fin r) K))
    (hwφ : ∀ i : Fin r,
      Polynomial.C (eφ i) * (homogSub (φPoly i) -
        Polynomial.C (D ^ (φPoly i).totalDegree * X i)) = f * wφ i)
    (y : Fin r → K) (hsy : eval y s ≠ 0) (hDy : eval y D ≠ 0) (heθy : eval y eθ ≠ 0)
    (hegy : ∀ g : G, eval y (eg g) ≠ 0) (heφy : ∀ i : Fin r, eval y (eφ i) ≠ 0) :
    let PK := P.comap (Ideal.Quotient.mk I)
    let φP := (doubleQuotComapEquiv I P).toAlgHom.comp ((Ideal.Quotient.mkₐ K P).comp φ)
    (fiberSet PK φP y).Finite ∧ (fiberSet PK φP y).ncard = f.natDegree := by
  classical
  let R := MvPolynomial (Fin r) K
  let B := (MvPolynomial (Fin n) K ⧸ I) ⧸ P
  let PK : Ideal (MvPolynomial (Fin n) K) := P.comap (Ideal.Quotient.mk I)
  let fy : Polynomial K := f.map (MvPolynomial.eval y)
  have hfy_monic : fy.Monic := hf_monic.map (MvPolynomial.eval y)
  have hfy_deg : fy.natDegree = f.natDegree := hf_monic.natDegree_map (MvPolynomial.eval y)
  have hfy_sep : fy.Separable := by
    rw [Polynomial.separable_def']
    refine ⟨Polynomial.C (eval y s)⁻¹ * u.map (MvPolynomial.eval y),
      Polynomial.C (eval y s)⁻¹ * v.map (MvPolynomial.eval y), ?_⟩
    have hmap := congrArg (Polynomial.map (MvPolynomial.eval y)) hbez
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at hmap
    rw [← Polynomial.derivative_map] at hmap
    calc Polynomial.C (eval y s)⁻¹ * u.map (eval y) * fy +
          Polynomial.C (eval y s)⁻¹ * v.map (eval y) * fy.derivative
        = Polynomial.C (eval y s)⁻¹ *
            (u.map (eval y) * fy + v.map (eval y) * fy.derivative) := by ring
      _ = Polynomial.C (eval y s)⁻¹ * Polynomial.C (eval y s) := by rw [hmap]
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hsy, map_one]
  have hcard_roots : fy.roots.toFinset.card = f.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hfy_sep),
      IsAlgClosed.card_roots_eq_natDegree, hfy_deg]
  let ptOfRoot (t : K) : Fin n → K := fun j ↦
    ((gj' j).map (MvPolynomial.eval y)).eval t / eval y D
  have heval_pt : ∀ (t : K) (p : MvPolynomial (Fin n) K),
      (eval y D) ^ p.totalDegree * eval (ptOfRoot t) p =
        ((homogSub p).map (MvPolynomial.eval y)).eval t := fun t p ↦ by
    let evT : Polynomial R →+* K :=
      (Polynomial.evalRingHom t).comp (Polynomial.mapRingHom (MvPolynomial.eval y))
    change _ = evT (homogSub p)
    rw [hhomog_def p]
    have hlhs : eval (ptOfRoot t) p =
        ∑ m ∈ p.support, eval (ptOfRoot t) (monomial m (p.coeff m)) := by
      conv_lhs => rw [p.as_sum]
      exact map_sum _ _ _
    rw [hlhs, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [MvPolynomial.eval_monomial, map_mul]
    have hprod_l : (m.prod fun j e ↦ ptOfRoot t j ^ e) =
        (∏ j : Fin n, ((gj' j).map (MvPolynomial.eval y)).eval t ^ m j) /
          (eval y D) ^ (∑ j : Fin n, m j) := by
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      simp only [ptOfRoot, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    have hprod_r : evT (∏ j : Fin n, gj' j ^ m j) =
        ∏ j : Fin n, ((gj' j).map (MvPolynomial.eval y)).eval t ^ m j := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun j _ ↦ by
        simp only [evT, map_pow, RingHom.coe_comp, Function.comp_apply, Polynomial.coe_mapRingHom,
          Polynomial.coe_evalRingHom]
    have hevC : evT (Polynomial.C (C (p.coeff m) * D ^ (p.totalDegree - m.sum fun _ k ↦ k))) =
        p.coeff m * (eval y D) ^ (p.totalDegree - ∑ j : Fin n, m j) := by
      have hsum_eq : (m.sum fun _ k ↦ k) = ∑ j : Fin n, m j := Finsupp.sum_fintype _ _ (fun _ ↦ rfl)
      simp only [evT, hsum_eq, RingHom.coe_comp, Function.comp_apply, Polynomial.coe_mapRingHom,
        Polynomial.coe_evalRingHom, Polynomial.map_C, Polynomial.eval_C, map_mul, map_pow]
      rw [MvPolynomial.eval_C]
    rw [hprod_l, hprod_r, hevC]
    have hle : (∑ j : Fin n, m j) ≤ p.totalDegree := by
      simpa [Finsupp.sum_fintype] using MvPolynomial.le_totalDegree hm
    have hpow_ne : (eval y D) ^ (∑ j : Fin n, m j) ≠ 0 := pow_ne_zero _ hDy
    have hsplit : (eval y D) ^ p.totalDegree =
        (eval y D) ^ (p.totalDegree - ∑ j : Fin n, m j) * (eval y D) ^ (∑ j : Fin n, m j) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hsplit]
    field_simp [hpow_ne]
  let φP : MvPolynomial (Fin r) K →ₐ[K] MvPolynomial (Fin n) K ⧸ PK :=
    (doubleQuotComapEquiv I P).toAlgHom.comp ((Ideal.Quotient.mkₐ K P).comp φ)
  have hmem_fib : ∀ t ∈ fy.roots.toFinset, ptOfRoot t ∈ fiberSet PK φP y := fun t ht ↦ by
    have hrt : (f.map (MvPolynomial.eval y)).eval t = 0 :=
      Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp ht)
    have hxPK : ptOfRoot t ∈ MvPolynomial.zeroLocus K PK := by
      rw [show PK = Ideal.span (G : Set (MvPolynomial (Fin n) K)) from hG.symm,
        MvPolynomial.zeroLocus_span]
      intro g hg
      have hmap := congrArg (fun q : Polynomial R ↦ (q.map (MvPolynomial.eval y)).eval t)
        (hwg ⟨g, hg⟩)
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
        hrt, zero_mul] at hmap
      have h0 : ((homogSub g).map (MvPolynomial.eval y)).eval t = 0 :=
        (mul_eq_zero.mp hmap).resolve_left (hegy ⟨g, hg⟩)
      rw [← heval_pt t g] at h0
      simpa [MvPolynomial.aeval_eq_eval] using
        (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hDy)
    rw [mem_fiberSet_iff_evalQuot]
    refine ⟨hxPK, fun p ↦ ?_⟩
    have hgen : ∀ i : Fin r, evalQuot hxPK (φP (X i)) = eval y (X i) := fun i ↦ by
      have hφP_i : φP (X i) = Ideal.Quotient.mk PK (φPoly i) := by
        change doubleQuotComapEquiv I P (Ideal.Quotient.mk P (φ (X i))) = _
        rw [← hφPoly i, doubleQuotComapEquiv_mk]
      rw [hφP_i, evalQuot_mk, eval_X]
      have hmap := congrArg (fun q : Polynomial R ↦ (q.map (MvPolynomial.eval y)).eval t) (hwφ i)
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_C, hrt, zero_mul] at hmap
      have h0 : ((homogSub (φPoly i)).map (MvPolynomial.eval y)).eval t -
          eval y (D ^ (φPoly i).totalDegree * X i) = 0 :=
        (mul_eq_zero.mp hmap).resolve_left (heφy i)
      rw [← heval_pt t (φPoly i), map_mul, map_pow, eval_X, sub_eq_zero] at h0
      exact mul_left_cancel₀ (pow_ne_zero _ hDy) h0
    have heq_hom : (evalQuot hxPK).comp φP = MvPolynomial.aeval y := by ext i; exact hgen i
    simpa [MvPolynomial.aeval_eq_eval] using DFunLike.congr_fun heq_hom p
  have hinj : Set.InjOn ptOfRoot (fy.roots.toFinset : Set K) := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    have hθ_at : ∀ t ∈ fy.roots.toFinset, eval (ptOfRoot t) θPoly = t := fun t ht ↦ by
      have hrt : (f.map (MvPolynomial.eval y)).eval t = 0 :=
        Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp ht)
      have hmap := congrArg (fun q : Polynomial R ↦ (q.map (MvPolynomial.eval y)).eval t) hwθ
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X,
        Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
        hrt, zero_mul] at hmap
      have h0 := (mul_eq_zero.mp hmap).resolve_left heθy
      rw [← heval_pt t θPoly, map_pow, sub_eq_zero] at h0
      exact mul_left_cancel₀ (pow_ne_zero _ hDy) h0
    rw [← hθ_at t₁ ht₁, ← hθ_at t₂ ht₂, heq]
  have hfib_eq : fiberSet PK φP y = ptOfRoot '' (fy.roots.toFinset : Set K) := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.image_subset_iff.mpr hmem_fib)
    obtain ⟨hxPK, hev⟩ := mem_fiberSet_iff_evalQuot.mp hx
    let t : K := eval x θPoly
    let evB : B →+* K := ((evalQuot hxPK).comp (doubleQuotComapEquiv I P).toAlgHom).toRingHom
    have hevB_mk : ∀ p : MvPolynomial (Fin n) K,
        evB (Ideal.Quotient.mk P (Ideal.Quotient.mk I p)) = eval x p := fun p ↦ by
      change evalQuot hxPK
        (doubleQuotComapEquiv I P (Ideal.Quotient.mk P (Ideal.Quotient.mk I p))) = eval x p
      rw [doubleQuotComapEquiv_mk, evalQuot_mk]
    have hevB_φ : ∀ p : R, evB (Ideal.Quotient.mk P (φ p)) = eval y p := fun p ↦ hev p
    have hevB_θ : evB θB = t := by rw [← hθ_mk, hevB_mk]
    have hcomp2 : evB.comp ((Ideal.Quotient.mk P).comp φ.toRingHom) =
        (MvPolynomial.eval y : R →+* K) := RingHom.ext fun p ↦ hevB_φ p
    have hrt : fy.eval t = 0 := by
      have hmap := congrArg evB hfB
      rw [map_zero, Polynomial.hom_eval₂, hevB_θ, hcomp2, ← Polynomial.eval_map] at hmap
      exact hmap
    refine ⟨t, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hfy_monic.ne_zero).mpr hrt), ?_⟩
    funext j
    have hgj_ev := congrArg evB (hgj' j)
    rw [map_mul, Polynomial.hom_eval₂, hevB_φ, hevB_mk, eval_X, hevB_θ, hcomp2,
      ← Polynomial.eval_map] at hgj_ev
    simp only [ptOfRoot]
    rw [div_eq_iff hDy, mul_comm, hgj_ev]
  refine ⟨by rw [hfib_eq]; exact (fy.roots.toFinset.finite_toSet).image ptOfRoot, ?_⟩
  rw [hfib_eq, hinj.ncard_image, Set.ncard_coe_finset, hcard_roots]

/-- Single-component generic exact fiber count in characteristic zero: for a prime `P` of
`K[X] ⧸ I` with `dim ((K[X] ⧸ I) ⧸ P) = r` and `ker ((mk P) ∘ φ) = ⊥`, there is a nonzero
polynomial `h_P ∈ K[Y]` such that for every `y ∈ D(h_P)`, the component fiber is finite of
exact cardinality `componentDegree φ P hP`. -/
private theorem exists_ne_zero_component_fiber_eq [IsAlgClosed K] [CharZero K] {n r : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K))
    (φ : MvPolynomial (Fin r) K →ₐ[K] MvPolynomial (Fin n) K ⧸ I)
    (P : Ideal (MvPolynomial (Fin n) K ⧸ I)) [P.IsPrime]
    (hP : RingHom.ker ((Ideal.Quotient.mk P).comp φ.toRingHom) = ⊥)
    (hdim : ringKrullDim ((MvPolynomial (Fin n) K ⧸ I) ⧸ P) = r) :
    ∃ h : MvPolynomial (Fin r) K, h ≠ 0 ∧
      ∀ y : Fin r → K, eval y h ≠ 0 →
        let PK := P.comap (Ideal.Quotient.mk I)
        let φP := (doubleQuotComapEquiv I P).toAlgHom.comp ((Ideal.Quotient.mkₐ K P).comp φ)
        (fiberSet PK φP y).Finite ∧ (fiberSet PK φP y).ncard = componentDegree φ P hP := by
  classical
  let R := MvPolynomial (Fin r) K
  let A := MvPolynomial (Fin n) K ⧸ I
  let B := A ⧸ P
  let F := FractionRing R
  let L := FractionRing B
  let : Algebra F L := (fractionRingToComponent φ P hP).toRingHom.toAlgebra
  have : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap K L c = (fractionRingToComponent φ P hP) (algebraMap K F c)
    rw [AlgHom.commutes]
  have : Module.Finite F L := finiteDimensional_fractionRing_component φ P hP hdim
  have : Algebra.IsAlgebraic F L := Algebra.IsAlgebraic.of_finite F L
  have : Algebra.IsSeparable F L := inferInstance
  have hcomp_alg : ∀ p : R, algebraMap F L (algebraMap R F p) =
      algebraMap B L (Ideal.Quotient.mk P (φ p)) := fun p ↦ by
    change (fractionRingToComponent φ P hP) (algebraMap R F p) = _
    rw [fractionRingToComponent_algebraMap]
  obtain ⟨α₀, hα₀⟩ := Field.exists_primitive_element F L
  obtain ⟨a₀, b₀, hb₀, hα₀_eq⟩ := IsFractionRing.div_surjective (A := B) α₀
  have hb₀L : algebraMap B L b₀ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr (nonZeroDivisors.ne_zero hb₀)
  let pb : Polynomial F := minpoly F (algebraMap B L b₀)
  have hpb_int : IsIntegral F (algebraMap B L b₀) := Algebra.IsIntegral.isIntegral _
  have hpb0 : pb.coeff 0 ≠ 0 := minpoly_coeff_zero_ne_zero hb₀L hpb_int
  have hb₀_inv : ∃ (e : R) (_ : e ≠ 0) (w : B),
      algebraMap F L (algebraMap R F e) * (algebraMap B L b₀)⁻¹ = algebraMap B L w := by
    let invPoly : Polynomial F :=
      ∑ i ∈ Finset.range pb.natDegree,
        Polynomial.C (-(pb.coeff 0)⁻¹ * pb.coeff (i + 1)) * Polynomial.X ^ i
    have hinv_eq : (algebraMap B L b₀)⁻¹ = Polynomial.aeval (algebraMap B L b₀) invPoly := by
      apply mul_left_cancel₀ hb₀L
      rw [mul_inv_cancel₀ hb₀L, map_sum, Finset.mul_sum]
      have hsum : ∑ i ∈ Finset.range (pb.natDegree + 1),
          algebraMap F L (pb.coeff i) * (algebraMap B L b₀) ^ i = 0 := by
        have h := minpoly.aeval F (algebraMap B L b₀)
        simpa [Polynomial.aeval_eq_sum_range, Algebra.smul_def] using h
      rw [Finset.sum_range_succ'] at hsum
      simp only [pow_zero, mul_one] at hsum
      have h1 : (∑ i ∈ Finset.range pb.natDegree, algebraMap B L b₀ *
          Polynomial.aeval (algebraMap B L b₀)
            (Polynomial.C (-(pb.coeff 0)⁻¹ * pb.coeff (i + 1)) * Polynomial.X ^ i)) =
          algebraMap F L (-(pb.coeff 0)⁻¹) * ∑ i ∈ Finset.range pb.natDegree,
            algebraMap F L (pb.coeff (i + 1)) * (algebraMap B L b₀) ^ (i + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, pow_succ]
        ring
      rw [h1, eq_neg_of_add_eq_zero_left hsum, mul_neg, map_neg, neg_mul, neg_neg, ← map_mul,
        inv_mul_cancel₀ hpb0, map_one]
    obtain ⟨e, he, invR, hinvR⟩ := exists_clear_denoms_poly (R := R) invPoly
    refine ⟨e, he, Polynomial.eval₂ ((Ideal.Quotient.mk P).comp φ.toRingHom) b₀ invR, ?_⟩
    rw [hinv_eq, ← Polynomial.aeval_C (algebraMap B L b₀) (algebraMap R F e), ← map_mul, ← hinvR,
      Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext fun p ↦ hcomp_alg p
  obtain ⟨e₀, he₀, w₀, hw₀⟩ := hb₀_inv
  let αB : B := a₀ * w₀
  let α : L := algebraMap B L αB
  have hα_eq : α = algebraMap F L (algebraMap R F e₀) * α₀ := by
    rw [← hα₀_eq, div_eq_mul_inv, show α = algebraMap B L a₀ * algebraMap B L w₀ from map_mul _ _ _,
      ← hw₀]; ring
  have he₀F : algebraMap R F e₀ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr he₀
  have hα_prim : IntermediateField.adjoin F ({α} : Set L) = ⊤ := by
    rw [← hα₀]
    refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_)
      (IntermediateField.adjoin_le_iff.mpr ?_)
    · intro z hz; rw [Set.mem_singleton_iff.mp hz, hα_eq]
      exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.subset_adjoin F _ rfl)
    · intro z hz
      have hα₀_from : z = algebraMap F L (algebraMap R F e₀)⁻¹ * α := by
        rw [Set.mem_singleton_iff.mp hz, hα_eq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ he₀F,
          map_one, one_mul]
      rw [hα₀_from]
      exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.subset_adjoin F _ rfl)
  have hα_int : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  have hα_sep : (minpoly F α).Separable := Algebra.IsSeparable.isSeparable F α
  obtain ⟨c, hc, f, u, v, s, hs, hf_monic, hf_deg, hf_aeval, hbez⟩ :=
    exists_monic_poly_over_ring (R := R) α hα_int hα_sep
  let θB : B := Ideal.Quotient.mk P (φ c) * αB
  have hθL : algebraMap B L θB = algebraMap F L (algebraMap R F c) * α := by
    rw [map_mul, hcomp_alg]
  have hf_deg_eq : f.natDegree = componentDegree φ P hP := by
    rw [hf_deg, componentDegree_def]
    have h1 := IntermediateField.adjoin.finrank (K := F) hα_int
    rw [hα_prim] at h1
    rw [← h1]
    exact LinearEquiv.finrank_eq (IntermediateField.topEquiv (F := F) (E := L)).toLinearEquiv
  have hθ_prim : IntermediateField.adjoin F ({algebraMap B L θB} : Set L) = ⊤ := by
    rw [← hα_prim]
    have hcF : algebraMap R F c ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hc
    refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_)
      (IntermediateField.adjoin_le_iff.mpr ?_)
    · intro z hz; rw [Set.mem_singleton_iff.mp hz, hθL]
      exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.subset_adjoin F _ rfl)
    · intro z hz
      have hα_from : z = algebraMap F L (algebraMap R F c)⁻¹ * algebraMap B L θB := by
        rw [Set.mem_singleton_iff.mp hz, hθL, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hcF,
          map_one, one_mul]
      rw [hα_from]
      exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.subset_adjoin F _ rfl)
  have hθ_int : IsIntegral F (algebraMap B L θB) := Algebra.IsIntegral.isIntegral _
  have hcoord : ∀ j : Fin n, ∃ (dj : R) (_ : dj ≠ 0) (gj : Polynomial R),
      Ideal.Quotient.mk P (φ dj) * Ideal.Quotient.mk P (Ideal.Quotient.mk I (X j)) =
        Polynomial.eval₂ ((Ideal.Quotient.mk P).comp φ.toRingHom) θB gj := fun j ↦ by
    have hmem : algebraMap B L (Ideal.Quotient.mk P (Ideal.Quotient.mk I (X j))) ∈
        Algebra.adjoin F ({algebraMap B L θB} : Set L) := by
      have hmemI : algebraMap B L (Ideal.Quotient.mk P (Ideal.Quotient.mk I (X j))) ∈
          (IntermediateField.adjoin F ({algebraMap B L θB} : Set L)).toSubalgebra := by
        change _ ∈ IntermediateField.adjoin F ({algebraMap B L θB} : Set L)
        rw [hθ_prim]; trivial
      rwa [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hθ_int.isAlgebraic] at hmemI
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨q, hq⟩ := hmem
    have hq' : Polynomial.aeval (algebraMap B L θB) q =
        algebraMap B L (Ideal.Quotient.mk P (Ideal.Quotient.mk I (X j))) := hq
    obtain ⟨dj, hdj, gj, hgj_map⟩ := exists_clear_denoms_poly (R := R) q
    refine ⟨dj, hdj, gj, IsFractionRing.injective B L ?_⟩
    rw [map_mul, Polynomial.hom_eval₂]
    have hcomp_eq : (algebraMap B L).comp ((Ideal.Quotient.mk P).comp φ.toRingHom) =
        (algebraMap F L).comp (algebraMap R F) := RingHom.ext fun p ↦ (hcomp_alg p).symm
    rw [hcomp_eq, ← Polynomial.eval₂_map, hgj_map, ← Polynomial.aeval_def, map_mul,
      Polynomial.aeval_C, hq', hcomp_alg]
  choose dj hdj gj hgj using hcoord
  obtain ⟨θA, hθA⟩ := Ideal.Quotient.mk_surjective θB
  obtain ⟨θPoly, hθPoly⟩ := Ideal.Quotient.mk_surjective θA
  have hθ_mk : Ideal.Quotient.mk P (Ideal.Quotient.mk I θPoly) = θB := by rw [hθPoly, hθA]
  let PK : Ideal (MvPolynomial (Fin n) K) := P.comap (Ideal.Quotient.mk I)
  obtain ⟨G, hG⟩ := IsNoetherian.noetherian PK
  have hf_eq_minpoly : f.map (algebraMap R F) = minpoly F (algebraMap B L θB) := by
    have hdeg_θ : (minpoly F (algebraMap B L θB)).natDegree = f.natDegree := by
      have h1 := IntermediateField.adjoin.finrank (K := F) hθ_int
      rw [hθ_prim] at h1
      rw [hf_deg_eq, componentDegree_def, ← h1]
      exact LinearEquiv.finrank_eq
        (IntermediateField.topEquiv (F := F) (E := L)).toLinearEquiv
    have hdvd : minpoly F (algebraMap B L θB) ∣ f.map (algebraMap R F) :=
      minpoly.dvd F (algebraMap B L θB) (by rw [hθL]; exact hf_aeval)
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hθ_int)
      (hf_monic.map (algebraMap R F)) hdvd (by rw [hf_monic.natDegree_map, hdeg_θ])
  have hdvd_f : ∀ q : Polynomial R,
      Polynomial.eval₂ ((Ideal.Quotient.mk P).comp φ.toRingHom) θB q = 0 →
      ∃ (e : R) (_ : e ≠ 0) (w : Polynomial R), Polynomial.C e * q = f * w := fun q hq ↦ by
    have hqF : Polynomial.aeval (algebraMap B L θB) (q.map (algebraMap R F)) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap F L).comp (algebraMap R F) =
          (algebraMap B L).comp ((Ideal.Quotient.mk P).comp φ.toRingHom) :=
        RingHom.ext fun p ↦ hcomp_alg p
      rw [hcomp, ← Polynomial.hom_eval₂, hq, map_zero]
    obtain ⟨W, hW⟩ := hf_eq_minpoly ▸ minpoly.dvd F _ hqF
    obtain ⟨e, he, w, hw_map⟩ := exists_clear_denoms_poly (R := R) W
    refine ⟨e, he, w, Polynomial.map_injective (f := algebraMap R F) (IsFractionRing.injective R F)
      ?_⟩
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul, hw_map, mul_left_comm, ← hW]
  let D : R := ∏ j : Fin n, dj j
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hdj j
  let gj' : Fin n → Polynomial R := fun j ↦
    Polynomial.C (∏ l ∈ Finset.univ.erase j, dj l) * gj j
  have hgj' : ∀ j : Fin n,
      Ideal.Quotient.mk P (φ D) * Ideal.Quotient.mk P (Ideal.Quotient.mk I (X j)) =
        Polynomial.eval₂ ((Ideal.Quotient.mk P).comp φ.toRingHom) θB (gj' j) := fun j ↦ by
    have hD_eq : D = (∏ l ∈ Finset.univ.erase j, dj l) * dj j := by
      rw [mul_comm, Finset.mul_prod_erase Finset.univ dj (Finset.mem_univ j)]
    rw [hD_eq, map_mul, map_mul, mul_assoc, hgj j]
    simp only [gj', Polynomial.eval₂_mul, Polynomial.eval₂_C, RingHom.coe_comp,
      Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  let homogSub (p : MvPolynomial (Fin n) K) : Polynomial R :=
    ∑ m ∈ p.support, Polynomial.C (MvPolynomial.C (p.coeff m) *
      D ^ (p.totalDegree - m.sum fun _ k ↦ k)) * ∏ j : Fin n, (gj' j) ^ (m j)
  have hhomogSub_evalB : ∀ p : MvPolynomial (Fin n) K,
      Polynomial.eval₂ ((Ideal.Quotient.mk P).comp φ.toRingHom) θB (homogSub p) =
        (Ideal.Quotient.mk P (φ D)) ^ p.totalDegree * Ideal.Quotient.mk P (Ideal.Quotient.mk I p) :=
    fun p ↦ by
      let evH := Polynomial.eval₂RingHom ((Ideal.Quotient.mk P).comp φ.toRingHom) θB
      change evH (homogSub p) = _
      have hrhs : Ideal.Quotient.mk P (Ideal.Quotient.mk I p) =
          ∑ m ∈ p.support, Ideal.Quotient.mk P (Ideal.Quotient.mk I (monomial m (p.coeff m))) := by
        conv_lhs => rw [p.as_sum]
        rw [map_sum, map_sum]
      rw [hrhs, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [map_mul, map_prod]
      have hterm_c : evH (Polynomial.C (C (p.coeff m) * D ^ (p.totalDegree - m.sum fun _ k ↦ k))) =
          Ideal.Quotient.mk P (φ (C (p.coeff m))) *
            (Ideal.Quotient.mk P (φ D)) ^ (p.totalDegree - ∑ j : Fin n, m j) := by
        have hsum_eq : (m.sum fun _ k ↦ k) = ∑ j : Fin n, m j :=
          Finsupp.sum_fintype _ _ (fun _ ↦ rfl)
        simp only [evH, hsum_eq, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.coe_comp,
          Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow]
      have hterm_p : (∏ j : Fin n, evH (gj' j ^ m j)) =
          (Ideal.Quotient.mk P (φ D)) ^ (∑ j : Fin n, m j) *
            ∏ j : Fin n, (Ideal.Quotient.mk P (Ideal.Quotient.mk I (X j))) ^ m j := by
        have h1 : ∀ j : Fin n, evH (gj' j ^ m j) =
            (Ideal.Quotient.mk P (φ D)) ^ m j *
              (Ideal.Quotient.mk P (Ideal.Quotient.mk I (X j))) ^ m j := fun j ↦ by
          rw [map_pow, ← mul_pow]
          exact congrArg (· ^ m j) (hgj' j).symm
        simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      have hmon : Ideal.Quotient.mk P (Ideal.Quotient.mk I (monomial m (p.coeff m))) =
          Ideal.Quotient.mk P (Ideal.Quotient.mk I (C (p.coeff m))) *
            ∏ j : Fin n, (Ideal.Quotient.mk P (Ideal.Quotient.mk I (X j))) ^ m j := by
        rw [MvPolynomial.monomial_eq, map_mul, map_mul,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod, map_prod]
        simp_rw [map_pow]
      rw [hterm_c, hterm_p, hmon]
      have hle : (∑ j : Fin n, m j) ≤ p.totalDegree := by
        simpa [Finsupp.sum_fintype] using MvPolynomial.le_totalDegree hm
      have hpow : (Ideal.Quotient.mk P (φ D)) ^ (p.totalDegree - ∑ j : Fin n, m j) *
          (Ideal.Quotient.mk P (φ D)) ^ (∑ j : Fin n, m j) =
          (Ideal.Quotient.mk P (φ D)) ^ p.totalDegree := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      have hC : Ideal.Quotient.mk P (φ (MvPolynomial.C (p.coeff m))) =
          Ideal.Quotient.mk P (Ideal.Quotient.mk I (MvPolynomial.C (p.coeff m))) := by
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
      rw [hC]; linear_combination
        (Ideal.Quotient.mk P (Ideal.Quotient.mk I (C (p.coeff m))) *
          ∏ j : Fin n, Ideal.Quotient.mk P (Ideal.Quotient.mk I (X j)) ^ m j) * hpow
  have hG_van : ∀ g : G, ∃ (eg : R) (_ : eg ≠ 0) (wg : Polynomial R),
      Polynomial.C eg * homogSub g.1 = f * wg := fun g ↦
    hdvd_f (homogSub g.1) <| by
      rw [hhomogSub_evalB]
      have hgP : Ideal.Quotient.mk I g.1 ∈ P := by
        have : g.1 ∈ PK := by rw [← hG]; exact Ideal.subset_span g.2
        exact this
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hgP, mul_zero]
  choose eg heg wg hwg using hG_van
  obtain ⟨eθ, heθ, wθ, hwθ⟩ :=
    hdvd_f (homogSub θPoly - Polynomial.C (D ^ θPoly.totalDegree) * Polynomial.X) <| by
      rw [Polynomial.eval₂_sub, hhomogSub_evalB, hθ_mk, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, map_pow, map_pow, sub_self]
  choose φPoly hφPoly using fun i : Fin r ↦ Ideal.Quotient.mk_surjective (φ (X i))
  have hφ_van : ∀ i : Fin r, ∃ (ei : R) (_ : ei ≠ 0) (wi : Polynomial R),
      Polynomial.C ei * (homogSub (φPoly i) - Polynomial.C (D ^ (φPoly i).totalDegree * X i)) =
        f * wi := fun i ↦
    hdvd_f _ <| by
      rw [Polynomial.eval₂_sub, hhomogSub_evalB, hφPoly i, Polynomial.eval₂_C, RingHom.coe_comp,
        Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, map_mul,
        map_pow, sub_self]
  choose eφ heφ wφ hwφ using hφ_van
  have hfB : Polynomial.eval₂ ((Ideal.Quotient.mk P).comp φ.toRingHom) θB f = 0 := by
    apply IsFractionRing.injective B L
    rw [map_zero, Polynomial.hom_eval₂]
    have hcomp : (algebraMap B L).comp ((Ideal.Quotient.mk P).comp φ.toRingHom) =
        (algebraMap F L).comp (algebraMap R F) := RingHom.ext fun p ↦ (hcomp_alg p).symm
    rw [hcomp, ← Polynomial.eval₂_map, ← Polynomial.aeval_def, hθL]
    exact hf_aeval
  let h : R := s * D * eθ * (∏ g : G, eg g) * (∏ i : Fin r, eφ i)
  have hh : h ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hs hD) heθ)
      (Finset.prod_ne_zero_iff.mpr fun g _ ↦ heg g))
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ heφ i)
  refine ⟨h, hh, fun y hy ↦ ?_⟩
  have hsy : eval y s ≠ 0 := fun h0 ↦ hy (by simp [h, h0])
  have hDy : eval y D ≠ 0 := fun h0 ↦ hy (by simp [h, h0])
  have heθy : eval y eθ ≠ 0 := fun h0 ↦ hy (by simp [h, h0])
  have hegy : ∀ g : G, eval y (eg g) ≠ 0 := fun g h0 ↦ hy <| by
    simp only [h, map_mul, map_prod]; rw [Finset.prod_eq_zero (Finset.mem_univ g) h0]; ring
  have heφy : ∀ i : Fin r, eval y (eφ i) ≠ 0 := fun i h0 ↦ hy <| by
    simp only [h, map_mul, map_prod]; rw [Finset.prod_eq_zero (Finset.mem_univ i) h0]; ring
  obtain ⟨hfin, hcard⟩ := component_fiber_eq_image_roots I φ P G hG f u v s D eθ hf_monic hbez
    θB θPoly hθ_mk hfB gj' hgj' homogSub (fun _ ↦ rfl) eg wg hwg wθ hwθ φPoly hφPoly eφ wφ hwφ
    y hsy hDy heθy hegy heφy
  exact ⟨hfin, hcard.trans hf_deg_eq⟩

/-- **Characteristic-Zero Generic Fiber Exact Count** (Heintz 1983, Proposition 1(ii)):
Over an algebraically closed field `K` of characteristic zero, if `I ⊆ K[X₁, ..., X_n]` is a
radical ideal such that `K[X] ⧸ I` is pure-dimensional of dimension `r` and
`φ : K[Y₁, ..., Y_r] →ₐ[K] K[X] ⧸ I` is componentwise dominant, then there exists a nonzero
polynomial `h ∈ K[Y₁, ..., Y_r]` such that for every `y : Fin r → K` with `eval y h ≠ 0`,
the fiber `fiberSet I φ y` is finite of exact cardinality `morphismDegree hφ`. -/
theorem exists_ne_zero_fiberSet_ncard_eq_morphismDegree [IsAlgClosed K] [CharZero K] {n r : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (hI : I.IsRadical)
    (hpure : TauCeti.IsPureDimensional r (PrimeSpectrum (MvPolynomial (Fin n) K ⧸ I)))
    (φ : MvPolynomial (Fin r) K →ₐ[K] MvPolynomial (Fin n) K ⧸ I)
    (hφ : IsComponentwiseDominant φ) :
    have : IsReduced (MvPolynomial (Fin n) K ⧸ I) :=
      (Ideal.isRadical_iff_quotient_reduced I).mp hI
    ∃ h : MvPolynomial (Fin r) K, h ≠ 0 ∧
      ∀ y : Fin r → K, eval y h ≠ 0 →
        (fiberSet I φ y).Finite ∧ (fiberSet I φ y).ncard = morphismDegree hφ := by
  classical
  have : IsReduced (MvPolynomial (Fin n) K ⧸ I) := (Ideal.isRadical_iff_quotient_reduced I).mp hI
  let A := MvPolynomial (Fin n) K ⧸ I
  let R := MvPolynomial (Fin r) K
  have hfinMin : (minimalPrimes A).Finite := minimalPrimes.finite_of_isNoetherianRing A
  let minF := hfinMin.toFinset
  have hcomp : ∀ P : minF,
      ∃ hP : R, hP ≠ 0 ∧
        ∀ y : Fin r → K, eval y hP ≠ 0 →
          have hPm : P.1 ∈ minimalPrimes A := hfinMin.mem_toFinset.mp P.2
          have : P.1.IsPrime := hPm.isPrime
          let PK := P.1.comap (Ideal.Quotient.mk I)
          let φP := (doubleQuotComapEquiv I P.1).toAlgHom.comp ((Ideal.Quotient.mkₐ K P.1).comp φ)
          (fiberSet PK φP y).Finite ∧
            (fiberSet PK φP y).ncard = componentDegree φ P.1 (hφ.ker_eq_bot hPm) := fun P ↦ by
    have hPm : P.1 ∈ minimalPrimes A := hfinMin.mem_toFinset.mp P.2
    have : P.1.IsPrime := hPm.isPrime
    obtain ⟨hP, hhP, hspec⟩ := exists_ne_zero_component_fiber_eq I φ P.1 (hφ.ker_eq_bot hPm)
      (TauCeti.isPureDimensional_primeSpectrum_iff.mp hpure P.1 hPm)
    exact ⟨hP, hhP, fun y hy ↦ hspec y hy⟩
  choose hP hhP hPspec using hcomp
  have hdisj : ∀ P Q : minF, P ≠ Q →
      ∃ (hPQ : R) (_ : hPQ ≠ 0), φ hPQ ∈ P.1 ⊔ Q.1 := fun P Q hne ↦ by
    have hPm : P.1 ∈ minimalPrimes A := hfinMin.mem_toFinset.mp P.2
    have hQm : Q.1 ∈ minimalPrimes A := hfinMin.mem_toFinset.mp Q.2
    have : P.1.IsPrime := hPm.isPrime
    have : Q.1.IsPrime := hQm.isPrime
    have hnotle : ¬(P.1 ≤ Q.1) := fun hle ↦
      hne (Subtype.ext (le_antisymm hle (hQm.2 ⟨hPm.isPrime, bot_le⟩ hle)))
    obtain ⟨a, haP, haQ⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
    let F := FractionRing R
    let LQ := FractionRing (A ⧸ Q.1)
    let : Algebra F LQ := (fractionRingToComponent φ Q.1 (hφ.ker_eq_bot hQm)).toRingHom.toAlgebra
    have : Module.Finite F LQ := finiteDimensional_fractionRing_component φ Q.1 (hφ.ker_eq_bot hQm)
      (TauCeti.isPureDimensional_primeSpectrum_iff.mp hpure Q.1 hQm)
    have haQ_ne : algebraMap (A ⧸ Q.1) LQ (Ideal.Quotient.mk Q.1 a) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
        (by rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem])
    let p : Polynomial F := minpoly F (algebraMap (A ⧸ Q.1) LQ (Ideal.Quotient.mk Q.1 a))
    have hp_int : IsIntegral F (algebraMap (A ⧸ Q.1) LQ (Ideal.Quotient.mk Q.1 a)) :=
      Algebra.IsIntegral.isIntegral _
    have hp0 : p.coeff 0 ≠ 0 := minpoly_coeff_zero_ne_zero haQ_ne hp_int
    obtain ⟨D, hD, pR, hpR⟩ := exists_clear_denoms_poly (R := R) p
    have hc0_ne : pR.coeff 0 ≠ 0 := fun h0 ↦ by
      have h := congrArg (fun q : Polynomial F ↦ q.coeff 0) hpR
      simp only [Polynomial.coeff_map, h0, map_zero, Polynomial.coeff_C_mul] at h
      exact (mul_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hD) hp0) h.symm
    refine ⟨pR.coeff 0, hc0_ne, ?_⟩
    have hsumQ : Polynomial.eval₂ φ.toRingHom a pR ∈ Q.1 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      apply IsFractionRing.injective (A ⧸ Q.1) LQ
      rw [map_zero, Polynomial.hom_eval₂, Polynomial.hom_eval₂]
      have hcomp : (algebraMap (A ⧸ Q.1) LQ).comp ((Ideal.Quotient.mk Q.1).comp φ.toRingHom) =
          (algebraMap F LQ).comp (algebraMap R F) := RingHom.ext fun r ↦ by
        change algebraMap (A ⧸ Q.1) LQ (Ideal.Quotient.mk Q.1 (φ r)) =
          (fractionRingToComponent φ Q.1 (hφ.ker_eq_bot hQm)) (algebraMap R F r)
        rw [fractionRingToComponent_algebraMap]
      rw [hcomp, ← Polynomial.eval₂_map, hpR, ← Polynomial.aeval_def, map_mul,
        minpoly.aeval, mul_zero]
    have hsplit : Polynomial.eval₂ φ.toRingHom a pR =
        φ (pR.coeff 0) + ∑ i ∈ Finset.range pR.natDegree, φ (pR.coeff (i + 1)) * a ^ (i + 1) := by
      rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ']
      simp [add_comm]
    have htail : ∑ i ∈ Finset.range pR.natDegree, φ (pR.coeff (i + 1)) * a ^ (i + 1) ∈ P.1 :=
      P.1.sum_mem fun i _ ↦
        P.1.mul_mem_left _ (by rw [pow_succ]; exact P.1.mul_mem_left _ haP)
    rw [show φ (pR.coeff 0) = Polynomial.eval₂ φ.toRingHom a pR -
        ∑ i ∈ Finset.range pR.natDegree, φ (pR.coeff (i + 1)) * a ^ (i + 1) by
      rw [hsplit, add_sub_cancel_right]]
    exact (P.1 ⊔ Q.1).sub_mem (Ideal.mem_sup_right hsumQ) (Ideal.mem_sup_left htail)
  have hpair : ∀ pq : minF × minF,
      ∃ (hpq : R) (_ : hpq ≠ 0), pq.1 ≠ pq.2 → φ hpq ∈ pq.1.1 ⊔ pq.2.1 := fun ⟨P, Q⟩ ↦ by
    by_cases hne : P ≠ Q
    · obtain ⟨hPQ, hhPQ, hmem⟩ := hdisj P Q hne; exact ⟨hPQ, hhPQ, fun _ ↦ hmem⟩
    · exact ⟨1, one_ne_zero, fun h ↦ absurd h hne⟩
  choose hpairP hhpairP hpairSpec using hpair
  let h : R := (∏ P : minF, hP P) * ∏ pq : minF × minF, hpairP pq
  have hh : h ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun P _ ↦ hhP P)
    (Finset.prod_ne_zero_iff.mpr fun pq _ ↦ hhpairP pq)
  refine ⟨h, hh, fun y hy ↦ ?_⟩
  have hyP : ∀ P : minF, eval y (hP P) ≠ 0 := fun P h0 ↦ hy <| by
    simp only [h, map_mul, map_prod]; rw [Finset.prod_eq_zero (Finset.mem_univ P) h0, zero_mul]
  have hypq : ∀ pq : minF × minF, eval y (hpairP pq) ≠ 0 := fun pq h0 ↦ hy <| by
    simp only [h, map_mul, map_prod]; rw [Finset.prod_eq_zero (Finset.mem_univ pq) h0, mul_zero]
  let fibP (P : minF) : Set (Fin n → K) :=
    fiberSet (P.1.comap (Ideal.Quotient.mk I))
      ((doubleQuotComapEquiv I P.1).toAlgHom.comp ((Ideal.Quotient.mkₐ K P.1).comp φ)) y
  have hunion : fiberSet I φ y = ⋃ P : minF, fibP P := by
    ext x
    simp only [Set.mem_iUnion, fibP]
    constructor
    · intro hx
      obtain ⟨hxI, hev⟩ := mem_fiberSet_iff_evalQuot.mp hx
      have hMx_prime : ((pointVanishingIdeal x).map (Ideal.Quotient.mk I)).IsPrime := by
        rw [map_pointVanishingIdeal_eq_ker_evalQuot hxI]
        exact (RingHom.ker_isMaximal_of_surjective _ fun c ↦
          ⟨Ideal.Quotient.mk I (C c), by simp⟩).isPrime
      obtain ⟨P, hPmin, hPMx⟩ := Ideal.exists_minimalPrimes_le
        (bot_le : ⊥ ≤ (pointVanishingIdeal x).map (Ideal.Quotient.mk I))
      refine ⟨⟨P, hfinMin.mem_toFinset.mpr hPmin⟩, ?_⟩
      have hxPK : x ∈ MvPolynomial.zeroLocus K (P.comap (Ideal.Quotient.mk I)) := fun p hp ↦ by
        have hmem := hPMx hp
        rw [map_pointVanishingIdeal_eq_ker_evalQuot hxI, RingHom.mem_ker,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evalQuot_mk] at hmem
        simpa [MvPolynomial.aeval_eq_eval] using hmem
      refine mem_fiberSet_iff_evalQuot.mpr ⟨hxPK, fun p ↦ ?_⟩
      obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (φ p)
      rw [AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, ← hq,
        AlgEquiv.coe_toAlgHom, doubleQuotComapEquiv_mk, evalQuot_mk, ← evalQuot_mk hxI, hq]
      exact hev p
    · rintro ⟨P, hxP⟩
      obtain ⟨hxPK, hevP⟩ := mem_fiberSet_iff_evalQuot.mp hxP
      have hIP : I ≤ P.1.comap (Ideal.Quotient.mk I) := fun p hp ↦ by
        change Ideal.Quotient.mk I p ∈ P.1
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]; exact P.1.zero_mem
      have hxI : x ∈ MvPolynomial.zeroLocus K I := MvPolynomial.zeroLocus_anti_mono hIP hxPK
      refine mem_fiberSet_iff_evalQuot.mpr ⟨hxI, fun p ↦ ?_⟩
      obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (φ p)
      have h2 := hevP p
      rw [AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, ← hq,
        AlgEquiv.coe_toAlgHom, doubleQuotComapEquiv_mk, evalQuot_mk] at h2
      rw [← hq, evalQuot_mk, h2]
  have hdisj_fib : Set.PairwiseDisjoint (Set.univ : Set minF) fibP := fun P _ Q _ hne ↦ by
    change Disjoint (fibP P) (fibP Q)
    rw [Set.disjoint_left]
    intro x hxP hxQ
    have hx_fib : x ∈ fiberSet I φ y := hunion ▸ Set.mem_iUnion.mpr ⟨P, hxP⟩
    have hxI : x ∈ MvPolynomial.zeroLocus K I := (mem_fiberSet_iff_evalQuot.mp hx_fib).1
    have hle_ker : ∀ (R₀ : minF), x ∈ fibP R₀ → R₀.1 ≤ RingHom.ker (evalQuot hxI).toRingHom :=
      fun R₀ hxR a ha ↦ by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
        have h0 := (mem_fiberSet_iff_evalQuot.mp hxR).1 p ha
        rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evalQuot_mk]
        simpa [MvPolynomial.aeval_eq_eval] using h0
    have hmem := (sup_le (hle_ker P hxP) (hle_ker Q hxQ)) (hpairSpec (P, Q) hne)
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hmem
    have hev := (mem_fiberSet_iff_evalQuot.mp hx_fib).2 (hpairP (P, Q))
    exact hypq (P, Q) (hev.symm.trans hmem)
  have hfin_each : ∀ P : minF, (fibP P).Finite := fun P ↦ (hPspec P y (hyP P)).1
  have hcard_each : ∀ P : minF,
      (fibP P).ncard =
        have hPm : P.1 ∈ minimalPrimes A := hfinMin.mem_toFinset.mp P.2
        have : P.1.IsPrime := hPm.isPrime
        componentDegree φ P.1 (hφ.ker_eq_bot hPm) := fun P ↦ (hPspec P y (hyP P)).2
  refine ⟨by rw [hunion]; exact Set.finite_iUnion hfin_each, ?_⟩
  rw [morphismDegree_eq_sum_minimalPrimes hpure hφ, hunion]
  have hbiU : (⋃ P : minF, fibP P) = ⋃ P ∈ (Finset.univ : Finset minF), fibP P := by
    ext z; simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]
  rw [hbiU]
  have hsum_ncard : ∀ (s : Finset minF),
      (⋃ P ∈ s, fibP P).ncard = ∑ P ∈ s, (fibP P).ncard := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert P s hPs ih =>
      have hins : (⋃ Q ∈ insert P s, fibP Q) = fibP P ∪ ⋃ Q ∈ s, fibP Q := by
        ext z
        simp only [Finset.mem_insert, Set.mem_iUnion, Set.mem_union]
        exact ⟨fun ⟨Q, hQ, hz⟩ ↦ hQ.elim (fun h ↦ Or.inl (h ▸ hz)) (fun h ↦ Or.inr ⟨Q, h, hz⟩),
          fun h ↦ h.elim (fun hz ↦ ⟨P, Or.inl rfl, hz⟩) (fun ⟨Q, hQ, hz⟩ ↦ ⟨Q, Or.inr hQ, hz⟩)⟩
      have hdisj_s : Disjoint (fibP P) (⋃ Q ∈ s, fibP Q) :=
        Set.disjoint_iUnion₂_right.mpr fun Q hQs ↦
          hdisj_fib (Set.mem_univ P) (Set.mem_univ Q) (fun h ↦ hPs (h ▸ hQs))
      rw [hins, Finset.sum_insert hPs,
        Set.ncard_union_eq hdisj_s (hfin_each P) (s.finite_toSet.biUnion fun Q _ ↦ hfin_each Q), ih]
  rw [hsum_ncard Finset.univ]
  exact Finset.sum_congr rfl fun P _ ↦ hcard_each P

end GenericFiberCount

/-! ### Section 2: Positive Parabola and Characteristic-2 Sharpness Witnesses -/

section ParabolaWitnesses

/-- The parabola ideal `(X₁ - X₀²) ⊆ K[X₀, X₁]`. -/
noncomputable def parabolaIdeal (K : Type*) [Field K] : Ideal (MvPolynomial (Fin 2) K) :=
  Ideal.span {X 1 - X 0 ^ 2}

/-- Definitional unfolding of `parabolaIdeal`. -/
theorem parabolaIdeal_def (K : Type*) [Field K] :
    parabolaIdeal K = Ideal.span {X 1 - X 0 ^ 2} := by
  rfl

@[grind =]
theorem mem_zeroLocus_parabolaIdeal_iff {K : Type*} [Field K] (x : Fin 2 → K) :
    x ∈ MvPolynomial.zeroLocus K (parabolaIdeal K) ↔ x 1 = x 0 ^ 2 := by
  rw [parabolaIdeal, MvPolynomial.zeroLocus_span]
  simp [MvPolynomial.aeval_eq_eval, sub_eq_zero]

/-- Projection of the parabola `V(X₁ - X₀²) ⊆ 𝔸²` onto the second coordinate `X₁`. -/
noncomputable def parabolaProj (K : Type*) [Field K] :
    MvPolynomial (Fin 1) K →ₐ[K] MvPolynomial (Fin 2) K ⧸ parabolaIdeal K :=
  MvPolynomial.aeval fun _ : Fin 1 ↦ Ideal.Quotient.mk (parabolaIdeal K) (X 1)

@[simp]
theorem parabolaProj_X {K : Type*} [Field K] (i : Fin 1) :
    parabolaProj K (X i) = Ideal.Quotient.mk (parabolaIdeal K) (X 1) :=
  MvPolynomial.aeval_X _ i

/-- The parabola quotient `K[X₀, X₁] ⧸ (X₁ - X₀²)` is isomorphic to `K[T]` via `X₀ ↦ T, X₁ ↦ T²`. -/
private noncomputable def parabolaQuotEquiv (K : Type*) [Field K] :
    (MvPolynomial (Fin 2) K ⧸ parabolaIdeal K) ≃ₐ[K] Polynomial K :=
  let toF : (MvPolynomial (Fin 2) K ⧸ parabolaIdeal K) →ₐ[K] Polynomial K :=
    Ideal.Quotient.liftₐ (parabolaIdeal K)
      (MvPolynomial.aeval fun i : Fin 2 ↦ if i = 0 then Polynomial.X else Polynomial.X ^ 2)
      (fun p hp ↦ by
        rw [parabolaIdeal, Ideal.mem_span_singleton] at hp
        obtain ⟨q, rfl⟩ := hp; simp)
  have htoF_mk : ∀ p : MvPolynomial (Fin 2) K,
      toF (Ideal.Quotient.mk (parabolaIdeal K) p) =
        MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then Polynomial.X else Polynomial.X ^ 2) p :=
    fun _ ↦ rfl
  AlgEquiv.ofAlgHom toF
    ((Ideal.Quotient.mkₐ K (parabolaIdeal K)).comp (Polynomial.aeval (X 0)))
    (by
      apply Polynomial.algHom_ext
      simp only [AlgHom.comp_apply, AlgHom.id_apply, Polynomial.aeval_X, Ideal.Quotient.mkₐ_eq_mk,
        htoF_mk, MvPolynomial.aeval_X, ↓reduceIte])
    (by
      apply Ideal.Quotient.algHom_ext
      ext j
      fin_cases j
      · simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgHom.id_apply, htoF_mk,
          MvPolynomial.aeval_X, Fin.zero_eta, ↓reduceIte, Polynomial.aeval_X]
      · simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgHom.id_apply, htoF_mk,
          MvPolynomial.aeval_X, Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
          map_pow, Polynomial.aeval_X]
        symm
        rw [← sub_eq_zero, ← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span rfl)

private theorem parabolaQuotEquiv_mk (K : Type*) [Field K] (p : MvPolynomial (Fin 2) K) :
    parabolaQuotEquiv K (Ideal.Quotient.mk (parabolaIdeal K) p) =
      MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then Polynomial.X else Polynomial.X ^ 2) p := by
  rfl

theorem parabolaIdeal_isPrime (K : Type*) [Field K] : (parabolaIdeal K).IsPrime := by
  rw [← Ideal.Quotient.isDomain_iff_prime]
  exact MulEquiv.isDomain (Polynomial K) (parabolaQuotEquiv K).toRingEquiv

theorem parabolaIdeal_isPureDimensional (K : Type*) [Field K] :
    TauCeti.IsPureDimensional 1 (PrimeSpectrum (MvPolynomial (Fin 2) K ⧸ parabolaIdeal K)) := by
  have : (parabolaIdeal K).IsPrime := parabolaIdeal_isPrime K
  rw [TauCeti.isPureDimensional_primeSpectrum_iff]
  intro P hP
  rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hP; subst hP
  have eq1 : ((MvPolynomial (Fin 2) K ⧸ parabolaIdeal K) ⧸ (⊥ : Ideal _)) ≃+* Polynomial K :=
    (RingEquiv.quotientBot _).trans (parabolaQuotEquiv K).toRingEquiv
  rw [ringKrullDim_eq_of_ringEquiv eq1, Polynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field, zero_add]; norm_cast

/-- The projection `(x₀, x₁) ↦ x₁` on the parabola `V(X₁ - X₀²)` is componentwise dominant over
every field `K`. -/
theorem isComponentwiseDominant_parabolaProj (K : Type*) [Field K] :
    IsComponentwiseDominant (parabolaProj K) := by
  have : (parabolaIdeal K).IsPrime := parabolaIdeal_isPrime K
  rw [isComponentwiseDominant_iff]
  intro P hP
  rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hP; subst hP
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro p hp
  have h1 : parabolaQuotEquiv K (parabolaProj K p) = 0 := by
    have h0 : parabolaProj K p = 0 := Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using hp)
    rw [h0, map_zero]
  have hq_eq : ∀ f : MvPolynomial (Fin 1) K,
      parabolaQuotEquiv K (parabolaProj K f) =
        (MvPolynomial.uniqueAlgEquiv K (Fin 1) f).comp (Polynomial.X ^ 2) := fun f ↦ by
    have hhom : (parabolaQuotEquiv K).toAlgHom.comp (parabolaProj K) =
        (Polynomial.aeval (Polynomial.X ^ 2 : Polynomial K)).comp
          (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toAlgHom := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, parabolaProj_X, parabolaQuotEquiv_mk,
        MvPolynomial.aeval_X, MvPolynomial.uniqueAlgEquiv_apply, MvPolynomial.eval₂_X,
        Polynomial.aeval_X, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    have h := DFunLike.congr_fun hhom f
    have hcomp : ∀ g : Polynomial K,
        Polynomial.aeval (Polynomial.X ^ 2 : Polynomial K) g = g.comp (Polynomial.X ^ 2) :=
      fun g ↦ by rw [Polynomial.comp, Polynomial.aeval_def]; rfl
    simpa [hcomp] using h
  rw [hq_eq p] at h1
  let q : Polynomial K := MvPolynomial.uniqueAlgEquiv K (Fin 1) p
  have hq0 : q = 0 := by
    ext k
    have h2k := congrArg (fun r : Polynomial K ↦ r.coeff (2 * k)) h1
    rw [Polynomial.coeff_zero] at h2k
    have hcomp_coeff : (q.comp (Polynomial.X ^ 2)).coeff (2 * k) = q.coeff k := by
      rw [Polynomial.comp, Polynomial.eval₂_eq_sum_range]
      have hsc : ∀ (s : Finset ℕ) (g : ℕ → Polynomial K),
          (∑ i ∈ s, g i).coeff (2 * k) = ∑ i ∈ s, (g i).coeff (2 * k) := fun s g ↦ by
        simp only [← Polynomial.lcoeff_apply, map_sum]
      rw [hsc, Finset.sum_eq_single k]
      · rw [← pow_mul, Polynomial.coeff_C_mul_X_pow]
        exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
      · intro j _ hj
        rw [← pow_mul, Polynomial.coeff_C_mul_X_pow]
        exact ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hj
      · intro hk
        have hq0k : q.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by
          simp only [Finset.mem_range, not_lt] at hk; omega)
        simp [hq0k]
    exact hcomp_coeff.symm.trans h2k
  exact (MvPolynomial.uniqueAlgEquiv K (Fin 1)).injective (hq0.trans (map_zero _).symm)

/-- The projection `(x₀, x₁) ↦ x₁` on the parabola `V(X₁ - X₀²)` has morphism degree `2` over
every field `K`. -/
theorem parabolaIdeal_morphismDegree (K : Type*) [Field K] :
    have : (parabolaIdeal K).IsPrime := parabolaIdeal_isPrime K
    morphismDegree (isComponentwiseDominant_parabolaProj K) = 2 := by
  have : (parabolaIdeal K).IsPrime := parabolaIdeal_isPrime K
  dsimp only
  let A := MvPolynomial (Fin 2) K ⧸ parabolaIdeal K
  rw [morphismDegree_eq_sum_minimalPrimes (parabolaIdeal_isPureDimensional K)
    (isComponentwiseDominant_parabolaProj K)]
  have hbot_m : (⊥ : Ideal A) ∈ minimalPrimes A := by
    rw [IsDomain.minimalPrimes_eq_singleton_bot]; rfl
  let finM := minimalPrimes.finite_of_isNoetherianRing A
  have huniq : ∀ P : finM.toFinset, P = ⟨⊥, finM.mem_toFinset.mpr hbot_m⟩ := fun P ↦
    Subtype.ext <| by
      have hP : P.1 ∈ minimalPrimes A := finM.mem_toFinset.mp P.2
      have hsing : minimalPrimes A = {⊥} := IsDomain.minimalPrimes_eq_singleton_bot A
      exact Set.mem_singleton_iff.mp (hsing ▸ hP)
  rw [Finset.sum_eq_single (⟨⊥, finM.mem_toFinset.mpr hbot_m⟩ : finM.toFinset)
    (fun P _ hne ↦ absurd (huniq P) hne) (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hker := (isComponentwiseDominant_parabolaProj K).ker_eq_bot hbot_m
  change componentDegree (parabolaProj K) (⊥ : Ideal A) hker = 2
  rw [componentDegree_def]
  let F := FractionRing (MvPolynomial (Fin 1) K)
  let L := FractionRing (A ⧸ (⊥ : Ideal A))
  let : Algebra F L :=
    (fractionRingToComponent (parabolaProj K) (⊥ : Ideal A) hker).toRingHom.toAlgebra
  have hfin : Module.Finite F L :=
    finiteDimensional_fractionRing_component (parabolaProj K) (⊥ : Ideal A) hker
      (TauCeti.isPureDimensional_primeSpectrum_iff.mp (parabolaIdeal_isPureDimensional K) ⊥ hbot_m)
  let t : L := algebraMap (A ⧸ (⊥ : Ideal A)) L
    (Ideal.Quotient.mk ⊥ (Ideal.Quotient.mk (parabolaIdeal K) (X 0)))
  have ht_sq : t ^ 2 = algebraMap F L (algebraMap (MvPolynomial (Fin 1) K) F (X 0)) := by
    change _ = fractionRingToComponent (parabolaProj K) (⊥ : Ideal A) hker (algebraMap _ F (X 0))
    rw [fractionRingToComponent_algebraMap]
    simp only [t, ← map_pow, parabolaProj, MvPolynomial.aeval_X]
    congr 1; apply Ideal.Quotient.eq.mpr
    change Ideal.Quotient.mk (parabolaIdeal K) (X 0 ^ 2 - X 1) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, ← neg_mem_iff, neg_sub]
    exact Ideal.subset_span rfl
  have hbasis_ind : LinearIndependent F ![((1 : L)), t] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def,
      mul_one] at hg
    have hg1 : g 1 = 0 := by
      by_contra hne
      have ht_mem : t = algebraMap F L (-(g 0 / g 1)) := by
        apply mul_left_cancel₀ (show algebraMap F L (g 1) ≠ 0 from
          (map_ne_zero_iff _ (algebraMap F L).injective).mpr hne)
        rw [← map_mul, mul_neg, mul_div_cancel₀ _ hne, map_neg]
        exact eq_neg_of_add_eq_zero_right hg
      obtain ⟨a, b, hb, hab⟩ :=
        IsFractionRing.div_surjective (A := MvPolynomial (Fin 1) K) (-(g 0 / g 1))
      have hsq : algebraMap (MvPolynomial (Fin 1) K) F (a ^ 2) =
          algebraMap (MvPolynomial (Fin 1) K) F (X 0 * b ^ 2) := by
        have h1 : (-(g 0 / g 1)) ^ 2 = algebraMap (MvPolynomial (Fin 1) K) F (X 0) :=
          (algebraMap F L).injective (by rw [map_pow, ← ht_mem, ht_sq])
        rw [← hab, div_pow, div_eq_iff (pow_ne_zero 2
          ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.ne_zero hb)))]
          at h1
        simpa [map_mul, map_pow, mul_comm] using h1
      have hpoly : a ^ 2 = X 0 * b ^ 2 := IsFractionRing.injective _ _ hsq
      let e1 := MvPolynomial.uniqueAlgEquiv K (Fin 1)
      have he1X : e1 (X 0) = Polynomial.X := by simp [e1, MvPolynomial.uniqueAlgEquiv]
      have hpe : (e1 a) ^ 2 = Polynomial.X * (e1 b) ^ 2 := by
        simpa [map_mul, map_pow, he1X] using congrArg e1 hpoly
      have hb0 : e1 b ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero hb
        (e1.injective (h0.trans (map_zero e1).symm))
      have hdeg := congrArg Polynomial.natDegree hpe
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul Polynomial.X_ne_zero
        (pow_ne_zero 2 hb0), Polynomial.natDegree_X, Polynomial.natDegree_pow] at hdeg
      omega
    have hg0 : g 0 = 0 := by
      rw [hg1, map_zero, zero_mul, add_zero] at hg
      exact (map_eq_zero_iff _ (algebraMap F L).injective).mp hg
    intro i; fin_cases i <;> assumption
  have hbasis_span : Submodule.span F (Set.range ![((1 : L)), t]) = ⊤ := by
    rw [eq_top_iff]; intro z hz; clear hz
    have hsub_field : (IntermediateField.adjoin F ({t} : Set L)) = ⊤ := by
      rw [eq_top_iff]; intro w hw; clear hw
      obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := A ⧸ (⊥ : Ideal A)) w
      suffices ∀ u : A ⧸ (⊥ : Ideal A),
          algebraMap _ L u ∈ IntermediateField.adjoin F ({t} : Set L) from
        div_mem (this a) (this b)
      intro u
      obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective u
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective v
      induction p using MvPolynomial.induction_on with
      | C c =>
        have hc : algebraMap (A ⧸ (⊥ : Ideal A)) L
              (Ideal.Quotient.mk ⊥ (Ideal.Quotient.mk (parabolaIdeal K) (C c))) =
            algebraMap F L (algebraMap (MvPolynomial (Fin 1) K) F (C c)) := by
          change _ = fractionRingToComponent (parabolaProj K) (⊥ : Ideal A) hker
            (algebraMap _ F (C c))
          rw [fractionRingToComponent_algebraMap]; simp [parabolaProj]; rfl
        rw [hc]; exact IntermediateField.algebraMap_mem _ _
      | add p q hp hq => simp only [map_add]; exact add_mem hp hq
      | mul_X p j hp =>
        simp only [map_mul]; refine mul_mem hp ?_
        fin_cases j
        · exact IntermediateField.subset_adjoin F _ rfl
        · have hx1 : algebraMap (A ⧸ (⊥ : Ideal A)) L (Ideal.Quotient.mk ⊥
              (Ideal.Quotient.mk (parabolaIdeal K) (X 1))) = t ^ 2 := by
            rw [ht_sq]; change _ = fractionRingToComponent (parabolaProj K) (⊥ : Ideal A) hker
              (algebraMap _ F (X 0))
            rw [fractionRingToComponent_algebraMap]; simp [parabolaProj]; rfl
          change algebraMap (A ⧸ (⊥ : Ideal A)) L (Ideal.Quotient.mk ⊥
            (Ideal.Quotient.mk (parabolaIdeal K) (X 1))) ∈ _
          rw [hx1]; exact pow_mem (IntermediateField.subset_adjoin F _ rfl) 2
    have hz_mem : z ∈ Algebra.adjoin F ({t} : Set L) := by
      have hz' : z ∈ (IntermediateField.adjoin F ({t} : Set L)).toSubalgebra := by
        change z ∈ IntermediateField.adjoin F ({t} : Set L); rw [hsub_field]; trivial
      have ht_alg : IsAlgebraic F t := (Algebra.IsIntegral.isIntegral t).isAlgebraic
      rwa [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic ht_alg] at hz'
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hz_mem
    obtain ⟨q, rfl⟩ := hz_mem
    change Polynomial.aeval t q ∈ Submodule.span F (Set.range ![((1 : L)), t])
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => rw [map_add]; exact Submodule.add_mem _ hp₁ hp₂
    | monomial k c =>
      rw [Polynomial.aeval_monomial]
      have hpow : ∀ m : ℕ, t ^ m ∈ Submodule.span F (Set.range ![((1 : L)), t]) := fun m ↦ by
        induction m with
        | zero => rw [pow_zero]; exact Submodule.subset_span ⟨0, rfl⟩
        | succ m _ =>
          rcases Nat.even_or_odd m with ⟨d, rfl⟩ | ⟨d, rfl⟩
          · rw [← two_mul, pow_succ, pow_mul, ht_sq, ← map_pow, ← Algebra.smul_def]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
          · rw [show 2 * d + 1 + 1 = 2 * (d + 1) by omega, pow_mul, ht_sq, ← map_pow,
              ← mul_one (algebraMap F L _), ← Algebra.smul_def]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
      exact Submodule.smul_mem _ c (hpow k)
  let b : Module.Basis (Fin 2) F L := Module.Basis.mk hbasis_ind (by rw [hbasis_span])
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

/-- Helper: membership characterization of `fiberSet (parabolaIdeal K) (parabolaProj K) y`. -/
private theorem mem_parabola_fiberSet_iff {K : Type*} [Field K] (y : Fin 1 → K) (x : Fin 2 → K) :
    x ∈ fiberSet (parabolaIdeal K) (parabolaProj K) y ↔ x 1 = x 0 ^ 2 ∧ x 1 = y 0 := by
  rw [mem_fiberSet_iff_evalQuot]
  constructor
  · rintro ⟨hxI, hev⟩
    rw [parabolaIdeal, MvPolynomial.zeroLocus_span] at hxI
    have hpar : x 1 = x 0 ^ 2 := by simpa [MvPolynomial.aeval_eq_eval, sub_eq_zero] using hxI _ rfl
    have hy1 : x 1 = y 0 := by simpa [parabolaProj, evalQuot_mk] using hev (X 0)
    exact ⟨hpar, hy1⟩
  · rintro ⟨hpar, hy1⟩
    have hxI : x ∈ MvPolynomial.zeroLocus K (parabolaIdeal K) := by
      rw [parabolaIdeal, MvPolynomial.zeroLocus_span]
      rintro _ rfl; simp [MvPolynomial.aeval_eq_eval, hpar]
    refine ⟨hxI, fun p ↦ ?_⟩
    have hhom : (evalQuot hxI).comp (parabolaProj K) = MvPolynomial.aeval y := by
      ext i; fin_cases i; simp [parabolaProj, evalQuot_mk, hy1]
    simpa [MvPolynomial.aeval_eq_eval] using DFunLike.congr_fun hhom p

/-- Over an algebraically closed field of characteristic zero, the parabola projection
`(x₀, x₁) ↦ x₁` has generic fiber cardinality `2` on `y 0 ≠ 0` and special fiber cardinality `1` at
`y 0 = 0`. -/
theorem parabolaIdeal_fiberSet_ncard (K : Type*) [Field K] [IsAlgClosed K] [CharZero K]
    (y : Fin 1 → K) :
    (y 0 ≠ 0 → (fiberSet (parabolaIdeal K) (parabolaProj K) y).ncard = 2) ∧
    (y 0 = 0 → (fiberSet (parabolaIdeal K) (parabolaProj K) y).ncard = 1) := by
  obtain ⟨r₀, hr₀⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C (y 0) : Polynomial K)
    (by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt (by
        rw [Polynomial.degree_X_pow]
        exact (Polynomial.degree_C_le).trans_lt (by decide))]
      rw [Polynomial.degree_X_pow]; decide)
  have hr₀_sq : r₀ ^ 2 = y 0 := by simpa [Polynomial.IsRoot.def, sub_eq_zero] using hr₀
  have hfib : fiberSet (parabolaIdeal K) (parabolaProj K) y = {![r₀, y 0], ![-r₀, y 0]} := by
    ext x; rw [mem_parabola_fiberSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hpar, hy1⟩
      have hsq : x 0 ^ 2 = r₀ ^ 2 := by rw [← hpar, hy1, hr₀_sq]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h0 | h0
      · left; funext i; fin_cases i <;> assumption
      · right; funext i; fin_cases i <;> assumption
    · rintro (rfl | rfl) <;> simp [hr₀_sq]
  constructor
  · intro hy0
    have hr₀_ne : r₀ ≠ 0 := fun h0 ↦ hy0 (by rw [← hr₀_sq, h0, zero_pow two_ne_zero])
    have hne : (![r₀, y 0] : Fin 2 → K) ≠ ![-r₀, y 0] := fun h ↦ by
      have h0 : r₀ = -r₀ := by simpa using congrFun h 0
      have h2r : (2 : K) * r₀ = 0 := by linear_combination h0
      exact hr₀_ne ((mul_eq_zero.mp h2r).resolve_left two_ne_zero)
    rw [hfib, Set.ncard_pair hne]
  · intro hy0
    have hr₀_0 : r₀ = 0 := sq_eq_zero_iff.mp (hr₀_sq.trans hy0)
    rw [hfib, hr₀_0, neg_zero, Set.pair_eq_singleton, Set.ncard_singleton]

/-- **Characteristic-2 sharpness witness**: over `K₂ = AlgebraicClosure (ZMod 2)`, the parabola
projection `(x₀, x₁) ↦ x₁` has `morphismDegree = 2`, yet EVERY fiber `fiberSet` has cardinality
`1 < 2` (inseparable Frobenius), proving that `[CharZero K]` is indispensable in
`exists_ne_zero_fiberSet_ncard_eq_morphismDegree`. -/
theorem parabolaIdeal_charTwo_fiberSet_ncard_lt_morphismDegree
    (y : Fin 1 → AlgebraicClosure (ZMod 2)) :
    have : (parabolaIdeal (AlgebraicClosure (ZMod 2))).IsPrime :=
      parabolaIdeal_isPrime (AlgebraicClosure (ZMod 2))
    (fiberSet (parabolaIdeal (AlgebraicClosure (ZMod 2)))
      (parabolaProj (AlgebraicClosure (ZMod 2))) y).ncard = 1 ∧
    (fiberSet (parabolaIdeal (AlgebraicClosure (ZMod 2)))
      (parabolaProj (AlgebraicClosure (ZMod 2))) y).ncard <
      morphismDegree (isComponentwiseDominant_parabolaProj (AlgebraicClosure (ZMod 2))) := by
  let K₂ := AlgebraicClosure (ZMod 2)
  have : (parabolaIdeal K₂).IsPrime := parabolaIdeal_isPrime K₂
  dsimp only
  have hchar : CharP K₂ 2 := inferInstance
  obtain ⟨r₀, hr₀⟩ :=
    IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C (y 0) : Polynomial K₂)
      (by
        rw [Polynomial.degree_sub_eq_left_of_degree_lt (by
          rw [Polynomial.degree_X_pow]
          exact (Polynomial.degree_C_le).trans_lt (by decide))]
        rw [Polynomial.degree_X_pow]; decide)
  have hr₀_sq : r₀ ^ 2 = y 0 := by simpa [Polynomial.IsRoot.def, sub_eq_zero] using hr₀
  have hfib : fiberSet (parabolaIdeal K₂) (parabolaProj K₂) y = {![r₀, y 0]} := by
    ext x; rw [mem_parabola_fiberSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hpar, hy1⟩
      have h2 : (2 : K₂) = 0 := CharP.cast_eq_zero K₂ 2
      have hsq : (x 0 - r₀) ^ 2 = 0 := by
        calc (x 0 - r₀) ^ 2 = x 0 ^ 2 - 2 * (x 0 * r₀) + r₀ ^ 2 := by ring
          _ = x 0 ^ 2 + r₀ ^ 2 := by rw [h2, zero_mul, sub_zero]
          _ = 2 * y 0 := by rw [← hpar, hy1, hr₀_sq]; ring
          _ = 0 := by rw [h2, zero_mul]
      have hx0 : x 0 = r₀ := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      funext i; fin_cases i <;> assumption
    · rintro rfl; simp [hr₀_sq]
  have hdeg := parabolaIdeal_morphismDegree K₂
  rw [hfib, Set.ncard_singleton]
  exact ⟨rfl, by rw [hdeg]; omega⟩

end ParabolaWitnesses

end PaperLib.AlgebraicGeometry.AffineSpace
