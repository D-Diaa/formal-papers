/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Comparison
public import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.Comparison
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

import PaperLib.AlgebraicGeometry.WeilDivisor.RegularPicard
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Factorial

/-!
# Global Prime Factorization of Effective Cartier Divisors on Locally Factorial Schemes

On an integral locally Noetherian scheme `X` whose local rings are unique factorization domains
(for instance, any regular integral locally Noetherian scheme of arbitrary Krull dimension), every
codimension-one point `η : CodimensionOnePoint X` defines a prime effective Cartier ideal sheaf
`primeIdeal η := vanishingIdeal (closure {η})` whose associated Weil divisor is
`WeilDivisor.ofPoint η`.

When `X` is additionally Noetherian, the Weil–Cartier comparison yields:
1. Realization of every effective Weil divisor `0 ≤ W` as the product
   `∏ η ∈ W.support, primeIdeal η ^ (WeilDivisor.coeff W η).toNat`
   (`exists_isEffectiveCartier_toWeilDivisor_eq`).
2. Global prime factorization of every effective Cartier ideal sheaf `D` into strictly positive
   powers of prime ideal sheaves (`isEffectiveCartier_eq_prod_primeIdeal`).
3. Order reversal between ideal containment `D₁ ≤ D₂` and Weil divisor inequality `W(D₂) ≤ W(D₁)`
   (`isEffectiveCartier_le_iff_toWeilDivisor_le`).

## Main definitions

* `PaperLib.AlgebraicGeometry.Divisor.primeIdeal`: the vanishing ideal sheaf of `closure {η}` for
  a codimension-one point `η`.

## Main results

* `PaperLib.AlgebraicGeometry.Divisor.primeIdeal_def`,
  `PaperLib.AlgebraicGeometry.Divisor.toCartierDivisor_pow`,
  `PaperLib.AlgebraicGeometry.Divisor.toCartierDivisor_prod`.
* `PaperLib.AlgebraicGeometry.Divisor.isEffectiveCartier_primeIdeal`,
  `PaperLib.AlgebraicGeometry.Divisor.toWeilDivisor_primeIdeal`,
  `PaperLib.AlgebraicGeometry.Divisor.exists_isEffectiveCartier_toWeilDivisor_eq`,
  `PaperLib.AlgebraicGeometry.Divisor.isEffectiveCartier_eq_prod_primeIdeal`,
  `PaperLib.AlgebraicGeometry.Divisor.isEffectiveCartier_le_iff_toWeilDivisor_le`.
* Regular-scheme specializations (`isEffectiveCartier_primeIdeal_of_isRegular`,
  `toWeilDivisor_primeIdeal_of_isRegular`,
  `exists_isEffectiveCartier_toWeilDivisor_eq_of_isRegular`,
  `isEffectiveCartier_eq_prod_primeIdeal_of_isRegular`,
  `isEffectiveCartier_le_iff_toWeilDivisor_le_of_isRegular`).

## References

* [R. Hartshorne, *Algebraic Geometry*][har77] (1977), Graduate Texts in Mathematics 52,
  Springer-Verlag, New York, Ch. II, Section 6, Proposition 6.11, ISBN 0-387-90244-9.
* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press,
  Cambridge, Section 20, Theorem 20.3, ISBN 978-1-139-17176-2.

## Tags

effective Cartier divisor, Weil divisor, prime divisor, locally factorial, regular scheme
-/

open CategoryTheory TopologicalSpace Order
open _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry

universe u

namespace PaperLib.AlgebraicGeometry.Divisor

noncomputable section

section PrimeIdealAndCartierAdditivity

/-- The prime divisor ideal sheaf `I_{C_η} = vanishingIdeal (closure {η})` attached to a
codimension-one point `η` on a scheme `X`. -/
public def primeIdeal {X : Scheme.{u}} (η : CodimensionOnePoint X) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩

/-- Definitional unfolding of `primeIdeal η`. -/
public theorem primeIdeal_def {X : Scheme.{u}} (η : CodimensionOnePoint X) :
    primeIdeal η =
      Scheme.IdealSheafData.vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩ := by
  rfl

/-- Raising an effective Cartier ideal sheaf `D` on an integral scheme to power `n` scales its
associated Cartier divisor by `n`. -/
public theorem toCartierDivisor_pow {X : Scheme.{u}} [IsIntegral X] {D : X.IdealSheafData}
    (hD : D.IsEffectiveCartier) (n : ℕ) :
    (TauCeti.isEffectiveCartier_pow hD n).toCartierDivisor = n • hD.toCartierDivisor := by
  induction n with
  | zero =>
    rw [zero_nsmul, ← Scheme.IdealSheafData.toCartierDivisor_top (X := X)]
    exact Scheme.IdealSheafData.IsEffectiveCartier.toCartierDivisor_congr _ _
      (by rw [pow_zero]; rfl)
  | succ n ih =>
    rw [succ_nsmul, ← ih, ← Scheme.IdealSheafData.toCartierDivisor_mul
      (TauCeti.isEffectiveCartier_pow hD n) hD]
    exact Scheme.IdealSheafData.IsEffectiveCartier.toCartierDivisor_congr _ _ (pow_succ D n)

/-- Taking `toCartierDivisor` maps a finite product of effective Cartier ideal sheaves on an
integral scheme to the sum over `s.attach` of their Cartier divisors. -/
public theorem toCartierDivisor_prod {X : Scheme.{u}} [IsIntegral X] {ι : Type*} (s : Finset ι)
    {D : ι → X.IdealSheafData} (hD : ∀ i ∈ s, (D i).IsEffectiveCartier) :
    (TauCeti.isEffectiveCartier_prod hD).toCartierDivisor =
      ∑ i ∈ s.attach, (hD i i.2).toCartierDivisor := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.attach_empty, Finset.sum_empty,
      ← Scheme.IdealSheafData.toCartierDivisor_top (X := X)]
    exact Scheme.IdealSheafData.IsEffectiveCartier.toCartierDivisor_congr _ _
      (by rw [Finset.prod_empty]; rfl)
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, (D j).IsEffectiveCartier :=
      fun j hj ↦ hD j (Finset.mem_insert_of_mem hj)
    have hmul := Scheme.IdealSheafData.toCartierDivisor_mul
      (hD i (Finset.mem_insert_self i s)) (TauCeti.isEffectiveCartier_prod hs)
    rw [Scheme.IdealSheafData.IsEffectiveCartier.toCartierDivisor_congr _
        (TauCeti.isEffectiveCartier_mul (hD i (Finset.mem_insert_self i s))
          (TauCeti.isEffectiveCartier_prod hs)) (Finset.prod_insert hi),
      hmul, ih hs, Finset.attach_insert, Finset.sum_insert, Finset.sum_image]
    · exact fun x _ y _ h ↦ Subtype.ext (congrArg Subtype.val h :)
    · simpa using hi

end PrimeIdealAndCartierAdditivity

section LocallyFactorialPrimeFactorization

variable {X : Scheme.{u}} [IsIntegral X]

/-- On an integral locally Noetherian locally factorial scheme, every prime divisor `primeIdeal η`
is an effective Cartier divisor. -/
public theorem isEffectiveCartier_primeIdeal [IsLocallyNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] (η : CodimensionOnePoint X) :
    (primeIdeal η).IsEffectiveCartier :=
  Scheme.IdealSheafData.isEffectiveCartier_vanishingIdeal_closure_singleton (X := X) η.2

/-- On an integral Noetherian locally factorial scheme, the Weil divisor associated to
`primeIdeal η` is `WeilDivisor.ofPoint η`. -/
public theorem toWeilDivisor_primeIdeal [AlgebraicGeometry.IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] (η : CodimensionOnePoint X) :
    (isEffectiveCartier_primeIdeal η).toCartierDivisor.toWeilDivisor = WeilDivisor.ofPoint η := by
  have _ : IsNormalScheme X := isNormalScheme_of_uniqueFactorizationMonoid_stalk
  have _ : ∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X)) :=
    fun y ↦ inferInstance
  have hP := isEffectiveCartier_primeIdeal η
  ext y
  obtain ⟨U, hyU, a, haReg, hUa⟩ := (Scheme.IdealSheafData.isEffectiveCartier_iff _).mp hP y.1
  have _ : Nonempty U.1 := ⟨⟨y.1, hyU⟩⟩
  have ha0 : a ≠ 0 := hP.ne_zero_of_ideal_eq_span hUa
  have hfa : X.germToFunctionField U.1 a ≠ 0 :=
    hP.germToFunctionField_ne_zero_of_ideal_eq_span hUa
  let f : X.functionFieldˣ := Units.mk0 _ hfa
  have hloc : hP.toCartierDivisor |_ U.1 =
      TauCeti.AlgebraicGeometry.Scheme.rationalUnitClass X U.1 (Additive.ofMul f) :=
    hP.toCartierDivisor_restrict_of_ideal_eq_span U hUa
  rw [TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord
    hP.toCartierDivisor y hyU f hloc.symm]
  change X.ord (X.germToFunctionField U.1 a) y = _
  rw [← X.algebraMap_germ_eq_germToFunctionField hyU a]
  have hy0 : X.presheaf.germ U.1 y.1 hyU a ≠ 0 :=
    (map_ne_zero_iff _ (germ_injective_of_isIntegral X y.1 hyU)).mpr ha0
  have hmap := congrArg (_root_.Ideal.map (X.presheaf.germ U.1 y.1 hyU).hom) hUa
  rw [_root_.Ideal.map_span, Set.image_singleton] at hmap
  by_cases hyη : y = η
  · subst hyη
    rw [WeilDivisor.coeff_ofPoint_self]
    rw [primeIdeal_def,
      Scheme.IdealSheafData.map_ideal_vanishingIdeal_closure_singleton_of_specializes hyU
        specializes_rfl] at hmap
    exact Scheme.ord_algebraMap_stalk_eq_one y.2 specializes_rfl hmap
  · rw [WeilDivisor.coeff_ofPoint_of_ne hyη]
    have hnot : ¬ (η : X) ⤳ (y : X) :=
      fun hsp ↦ hyη (CodimensionOnePoint.eq_of_specializes hsp).symm
    rw [primeIdeal_def,
      Scheme.IdealSheafData.map_ideal_vanishingIdeal_closure_singleton_of_not_specializes hyU
        hnot] at hmap
    rw [Scheme.ord_algebraMap_stalk_eq_zero_iff y.2 specializes_rfl hy0, _root_.Ideal.mem_comap,
      TopCat.Presheaf.stalkSpecializes_refl, CommRingCat.hom_id, RingHom.id_apply,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
    exact _root_.Ideal.span_singleton_eq_top.mp hmap.symm

/-- On an integral Noetherian locally factorial scheme, every effective Weil divisor `0 ≤ W` is
realized by `∏ η ∈ W.support, primeIdeal η ^ (coeff W η).toNat`. -/
public theorem exists_isEffectiveCartier_toWeilDivisor_eq [AlgebraicGeometry.IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    (W : SchemeWeilDivisor X) (hW : 0 ≤ W) :
    let D : X.IdealSheafData :=
      ∏ η ∈ W.support, primeIdeal η ^ (WeilDivisor.coeff W η).toNat
    ∃ hD : D.IsEffectiveCartier, hD.toCartierDivisor.toWeilDivisor = W := by
  classical
  have _ : IsNormalScheme X := isNormalScheme_of_uniqueFactorizationMonoid_stalk
  have _ : ∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X)) :=
    fun y ↦ inferInstance
  dsimp only
  have hfac : ∀ η ∈ W.support,
      (primeIdeal η ^ (WeilDivisor.coeff W η).toNat).IsEffectiveCartier :=
    fun η _ ↦ TauCeti.isEffectiveCartier_pow (isEffectiveCartier_primeIdeal η) _
  refine ⟨TauCeti.isEffectiveCartier_prod hfac, ?_⟩
  rw [← TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.toWeilDivisorHom_apply,
    toCartierDivisor_prod W.support hfac, map_sum]
  ext y
  rw [show WeilDivisor.coeff (∑ x ∈ W.support.attach,
        TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.toWeilDivisorHom
          (hfac x.1 x.2).toCartierDivisor) y =
      ∑ x ∈ W.support.attach,
        WeilDivisor.coeff (TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.toWeilDivisorHom
          (hfac x.1 x.2).toCartierDivisor) y from by
    induction W.support.attach using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, WeilDivisor.coeff_add, ih]]
  have hterm : ∀ x ∈ W.support.attach,
      WeilDivisor.coeff (TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.toWeilDivisorHom
        (hfac x.1 x.2).toCartierDivisor) y =
      if y = x.1 then WeilDivisor.coeff W x.1 else 0 := fun x _ ↦ by
    rw [TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.toWeilDivisorHom_apply,
      toCartierDivisor_pow (isEffectiveCartier_primeIdeal x.1) _,
      ← TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.toWeilDivisorHom_apply,
      map_nsmul, TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.toWeilDivisorHom_apply,
      toWeilDivisor_primeIdeal x.1, WeilDivisor.coeff_nsmul]
    have hnonneg : 0 ≤ WeilDivisor.coeff W x.1 := hW x.1
    by_cases hyx : y = x.1
    · subst hyx
      simp [WeilDivisor.coeff_ofPoint_self, Int.toNat_of_nonneg hnonneg]
    · simp [hyx, WeilDivisor.coeff_ofPoint_of_ne hyx]
  rw [Finset.sum_congr rfl hterm]
  by_cases hy : y ∈ W.support
  · rw [Finset.sum_eq_single ⟨y, hy⟩]
    · simp
    · intro b _ hb
      have hne : y ≠ b.1 := fun h ↦ hb (Subtype.ext h.symm)
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
  · rw [Finset.sum_eq_zero]
    · exact (not_not.mp (WeilDivisor.mem_support_iff.not.mp hy)).symm
    · intro b _
      have hne : y ≠ b.1 := fun h ↦ hy (h ▸ b.2)
      simp [hne]

/-- **Global Prime Factorization**: on an integral Noetherian locally factorial scheme, every
effective Cartier ideal sheaf `D` factors as `∏ η ∈ W.support, primeIdeal η ^ (coeff W η).toNat`
with strictly positive exponents. -/
public theorem isEffectiveCartier_eq_prod_primeIdeal [AlgebraicGeometry.IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    {D : X.IdealSheafData} (hD : D.IsEffectiveCartier) :
    let W := hD.toCartierDivisor.toWeilDivisor
    (∀ η ∈ W.support, 0 < (WeilDivisor.coeff W η).toNat) ∧
      D = ∏ η ∈ W.support, primeIdeal η ^ (WeilDivisor.coeff W η).toNat := by
  have _ : IsNormalScheme X := isNormalScheme_of_uniqueFactorizationMonoid_stalk
  have _ : ∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X)) :=
    fun y ↦ inferInstance
  set W := hD.toCartierDivisor.toWeilDivisor
  have hW : 0 ≤ W :=
    (TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.isEffective_iff_toWeilDivisor_of_isNormalScheme
      hD.toCartierDivisor).mp hD.isEffective_toCartierDivisor
  have hpos : ∀ η ∈ W.support, 0 < (WeilDivisor.coeff W η).toNat := fun η hη ↦ by
    have h0 : 0 ≤ WeilDivisor.coeff W η := hW η
    have hne : WeilDivisor.coeff W η ≠ 0 := WeilDivisor.mem_support_iff.mp hη
    omega
  obtain ⟨hD', hD'W⟩ := exists_isEffectiveCartier_toWeilDivisor_eq W hW
  have hCart : hD.toCartierDivisor = hD'.toCartierDivisor :=
    TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.toWeilDivisorHom_injective (by
      rw [TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.toWeilDivisorHom_apply,
        TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.toWeilDivisorHom_apply, hD'W])
  refine ⟨hpos, ?_⟩
  rw [← hD.idealSheaf_isEffective_toCartierDivisor, ← hD'.idealSheaf_isEffective_toCartierDivisor]
  exact TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.IsEffective.idealSheaf_congr _ _ hCart

/-- On an integral Noetherian locally factorial scheme, ideal containment `D₁ ≤ D₂` of effective
Cartier divisors is equivalent to `W(D₂) ≤ W(D₁)` on their Weil divisors. -/
public theorem isEffectiveCartier_le_iff_toWeilDivisor_le [AlgebraicGeometry.IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    {D₁ D₂ : X.IdealSheafData} (hD₁ : D₁.IsEffectiveCartier) (hD₂ : D₂.IsEffectiveCartier) :
    D₁ ≤ D₂ ↔ hD₂.toCartierDivisor.toWeilDivisor ≤ hD₁.toCartierDivisor.toWeilDivisor := by
  have _ : IsNormalScheme X := isNormalScheme_of_uniqueFactorizationMonoid_stalk
  have _ : ∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X)) :=
    fun y ↦ inferInstance
  rw [hD₂.le_iff_isEffective_sub hD₁,
    TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.isEffective_iff_toWeilDivisor_of_isNormalScheme,
    ← TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.toWeilDivisorHom_apply, map_sub,
    TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.toWeilDivisorHom_apply,
    TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.toWeilDivisorHom_apply, sub_nonneg]

end LocallyFactorialPrimeFactorization

section RegularPrimeFactorization

variable {X : Scheme.{u}} [IsIntegral X] [TauCeti.AlgebraicGeometry.IsRegular X]

/-- On an integral regular scheme of arbitrary dimension, every prime divisor `primeIdeal η` is
effective Cartier. -/
public theorem isEffectiveCartier_primeIdeal_of_isRegular (η : CodimensionOnePoint X) :
    (primeIdeal η).IsEffectiveCartier :=
  have := TauCeti.AlgebraicGeometry.IsRegular.uniqueFactorizationMonoid_stalk_of_isRegular X
  isEffectiveCartier_primeIdeal η

/-- On an integral Noetherian regular scheme of arbitrary dimension, the Weil divisor of
`primeIdeal η` is `WeilDivisor.ofPoint η`. -/
public theorem toWeilDivisor_primeIdeal_of_isRegular [AlgebraicGeometry.IsNoetherian X]
    (η : CodimensionOnePoint X) :
    (isEffectiveCartier_primeIdeal_of_isRegular η).toCartierDivisor.toWeilDivisor =
      WeilDivisor.ofPoint η :=
  have := TauCeti.AlgebraicGeometry.IsRegular.uniqueFactorizationMonoid_stalk_of_isRegular X
  toWeilDivisor_primeIdeal η

/-- On an integral Noetherian regular scheme of arbitrary dimension, every effective Weil divisor
`0 ≤ W` is realized by `∏ η ∈ W.support, primeIdeal η ^ (coeff W η).toNat`. -/
public theorem exists_isEffectiveCartier_toWeilDivisor_eq_of_isRegular
    [AlgebraicGeometry.IsNoetherian X] (W : SchemeWeilDivisor X) (hW : 0 ≤ W) :
    let D : X.IdealSheafData :=
      ∏ η ∈ W.support, primeIdeal η ^ (WeilDivisor.coeff W η).toNat
    ∃ hD : D.IsEffectiveCartier, hD.toCartierDivisor.toWeilDivisor = W :=
  have := TauCeti.AlgebraicGeometry.IsRegular.uniqueFactorizationMonoid_stalk_of_isRegular X
  exists_isEffectiveCartier_toWeilDivisor_eq W hW

/-- On an integral Noetherian regular scheme of arbitrary dimension, every effective Cartier ideal
sheaf `D` factors into prime ideal sheaves with positive exponents. -/
public theorem isEffectiveCartier_eq_prod_primeIdeal_of_isRegular
    [AlgebraicGeometry.IsNoetherian X] {D : X.IdealSheafData} (hD : D.IsEffectiveCartier) :
    let W := hD.toCartierDivisor.toWeilDivisor
    (∀ η ∈ W.support, 0 < (WeilDivisor.coeff W η).toNat) ∧
      D = ∏ η ∈ W.support, primeIdeal η ^ (WeilDivisor.coeff W η).toNat :=
  have := TauCeti.AlgebraicGeometry.IsRegular.uniqueFactorizationMonoid_stalk_of_isRegular X
  isEffectiveCartier_eq_prod_primeIdeal hD

/-- On an integral Noetherian regular scheme of arbitrary dimension, ideal containment `D₁ ≤ D₂` of
effective Cartier divisors is equivalent to `W(D₂) ≤ W(D₁)`. -/
public theorem isEffectiveCartier_le_iff_toWeilDivisor_le_of_isRegular
    [AlgebraicGeometry.IsNoetherian X] {D₁ D₂ : X.IdealSheafData}
    (hD₁ : D₁.IsEffectiveCartier) (hD₂ : D₂.IsEffectiveCartier) :
    D₁ ≤ D₂ ↔ hD₂.toCartierDivisor.toWeilDivisor ≤ hD₁.toCartierDivisor.toWeilDivisor :=
  have := TauCeti.AlgebraicGeometry.IsRegular.uniqueFactorizationMonoid_stalk_of_isRegular X
  isEffectiveCartier_le_iff_toWeilDivisor_le hD₁ hD₂

end RegularPrimeFactorization

end

end PaperLib.AlgebraicGeometry.Divisor
