module

public import PaperLib.RingTheory.MultiplicativeIdeal.Prufer
public import PaperLib.RingTheory.MultiplicativeIdeal.StarOperation
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.AlmostIntegral
public import Mathlib.RingTheory.Valuation.Archimedean

import Mathlib.RingTheory.Polynomial.IsIntegral
import TauCeti.RingTheory.FractionalIdeal.Basic

/-!
# Complete Integral Closure, Krull's $v$-Group Theorem, and Archimedean Valuation Domains

This module develops the theory of completely integrally closed rings and domains in multiplicative
ideal theory, connecting almost integrality (`IsAlmostIntegral`, `completeIntegralClosure`) to
divisorial ($v$-) ideal arithmetic, polynomial and overring permanence, and Krull's archimedean
valuation theorem:

1. **Completely integrally closed rings (`IsCompletelyIntegrallyClosed`)**: a commutative ring $R$
   is completely integrally closed if `completeIntegralClosure R (FractionRing R) = ⊥`, equivalently
   if every element of any fraction ring $K$ of $R$ that is almost integral over $R$ belongs to the
   image of `algebraMap R K`.
2. **Ring-theoretic hierarchy and permanence**: every completely integrally closed ring is
   integrally closed (`IsCompletelyIntegrallyClosed.toIsIntegrallyClosed`), the property is
   invariant under ring equivalences (`RingEquiv.isCompletelyIntegrallyClosed_iff`), agrees with
   integral closedness over Noetherian domains
   (`isCompletelyIntegrallyClosed_iff_isIntegrallyClosed`, covering Dedekind domains via
   `IsDedekindDomain.toIsCompletelyIntegrallyClosed`), holds for arbitrary (not necessarily
   Noetherian) unique factorization domains
   (`UniqueFactorizationMonoid.toIsCompletelyIntegrallyClosed`, covering PIDs and fields), transfers
   between $R$ and $R[X]$ over any integral domain (`Polynomial.isCompletelyIntegrallyClosed_iff`,
   `Polynomial.instIsCompletelyIntegrallyClosed`), and is preserved under intersections of
   completely integrally closed overrings inside a fraction field
   (`Subalgebra.isCompletelyIntegrallyClosed_of_iInf_eq_bot`).
3. **Krull's $v$-group, self-conductor, and $v$-cancellation characterizations**: over an integral
   domain $R$ with fraction field $K$, an element $x \in K$ is almost integral over $R$ if and only
   if $(x) I \le I$ (equivalently $x \in I / I$) for some nonzero fractional ideal $I$; consequently
   $R$ is completely integrally closed if and only if $I / I = 1$ for every nonzero (or nonzero
   divisorial) fractional ideal $I$, if and only if every nonzero fractional ideal is $v$-invertible
   (`(FractionalIdeal.vStarOperation R K).IsStarInvertible I`), if and only if $v$-multiplication is
   left-cancellative on nonzero fractional ideals
   (`isCompletelyIntegrallyClosed_iff_vClosure_mul_left_cancel`).
4. **Krull's archimedean valuation theorem and Hahn-series separation witnesses**: a valuation
   domain $V$ with fraction field $K$ (or valuation ring of integers $\mathcal{O}$ of $v$) is
   completely integrally closed if and only if its value group is multiplicatively archimedean
   (`ValuationRing.isCompletelyIntegrallyClosed_iff_mulArchimedean`,
   `Valuation.Integers.isCompletelyIntegrallyClosed_iff_mulArchimedean`). Consequently, the rank-$1$
   dense rational Hahn-series valuation ring `(HahnSeries.valuation ℚ ℚ).integer` is a completely
   integrally closed Prüfer domain that is not a unique factorization domain, whereas the rank-$2$
   lexicographic Hahn-series valuation ring `(HahnSeries.valuation (Lex (ℤ × ℤ)) ℚ).integer` is a
   nontrivial valuation domain (not a field, and hence Prüfer and integrally closed) whose value
   group fails to be multiplicatively archimedean and which is not completely integrally closed,
   witnessed by the monomials `HahnSeries.single (toLex (1, 0)) 1` and
   `HahnSeries.single (toLex (0, -1)) 1`.

## Main declarations

- `IsCompletelyIntegrallyClosed`, `isCompletelyIntegrallyClosed_def`,
  `isCompletelyIntegrallyClosed_iff_fractionRing`, `isCompletelyIntegrallyClosed_iff`,
  `completeIntegralClosure_eq_bot_iff`, `IsAlmostIntegral.exists_eq_algebraMap`: definition and
  fraction-ring-independent characterizations of completely integrally closed rings.
- `IsCompletelyIntegrallyClosed.toIsIntegrallyClosed`,
  `RingEquiv.isCompletelyIntegrallyClosed_iff`,
  `isCompletelyIntegrallyClosed_iff_isIntegrallyClosed`,
  `IsDedekindDomain.toIsCompletelyIntegrallyClosed`,
  `UniqueFactorizationMonoid.toIsCompletelyIntegrallyClosed`,
  `Polynomial.instIsCompletelyIntegrallyClosed`, `Polynomial.isCompletelyIntegrallyClosed_iff`,
  `Subalgebra.isCompletelyIntegrallyClosed_of_iInf_eq_bot`: algebraic hierarchy and polynomial /
  overring-intersection permanence.
- `FractionalIdeal.one_le_div_self`, `FractionalIdeal.inv_mul_inv_eq_inv_div_inv`,
  `isAlmostIntegral_iff_exists_fractionalIdeal_smul_le`, `isAlmostIntegral_iff_exists_mem_div_self`,
  `FractionalIdeal.isAlmostIntegral_of_mem_div_self`,
  `isCompletelyIntegrallyClosed_iff_forall_div_self_eq_one`,
  `isCompletelyIntegrallyClosed_iff_forall_isDivisorial_div_self_eq_one`,
  `isCompletelyIntegrallyClosed_iff_forall_isStarInvertible_vStarOperation`,
  `isCompletelyIntegrallyClosed_iff_vClosure_mul_left_cancel`: fractional-ideal endomorphism
  characterization of almost integrality and Krull's $v$-group / $v$-cancellation equivalences.
- `Valuation.Integers.isCompletelyIntegrallyClosed_iff_mulArchimedean`,
  `ValuationRing.isCompletelyIntegrallyClosed_iff_mulArchimedean`,
  `HahnSeries.isCompletelyIntegrallyClosed_valuation_integer_rat`,
  `HahnSeries.not_uniqueFactorizationMonoid_valuation_integer_rat`,
  `HahnSeries.isCompletelyIntegrallyClosed_and_isPruferDomain_and_not_ufd_valuation_integer_rat`,
  `HahnSeries.not_mulArchimedean_mrange_valuation_lex_int`,
  `HahnSeries.isAlmostIntegral_single_zero_neg_one_lex_int`,
  `HahnSeries.single_zero_neg_one_notMem_valuation_integer_lex_int`,
  `HahnSeries.not_isCompletelyIntegrallyClosed_valuation_integer_lex_int`,
  `HahnSeries.not_isField_valuation_integer_lex_int`,
  `HahnSeries.not_mulArchimedean_valueGroup_valuation_integer_lex_int`,
  `HahnSeries.isPruferDomain_and_not_isCompletelyIntegrallyClosed_valuation_integer_lex_int`:
  Krull's archimedean valuation theorem and rank-$1$ / rank-$2$ Hahn-series separation witnesses.
-/

public section

open scoped nonZeroDivisors Pointwise Polynomial WithZero

/-! ### Definition and fraction-ring-independent characterizations -/

section DefsAndFractionRing

/-- A commutative ring $R$ is *completely integrally closed* if its complete integral closure in
`FractionRing R` coincides with the image $\bot$ of $R$. By `isCompletelyIntegrallyClosed_iff`, this
condition is independent of the choice of fraction ring of $R$. -/
class IsCompletelyIntegrallyClosed (R : Type*) [CommRing R] : Prop where
  /-- Every element of `FractionRing R` almost integral over $R$ lies in the image of $R$. -/
  completeIntegralClosure_eq_bot : completeIntegralClosure R (FractionRing R) = ⊥

/-- Definitional unfolding of `IsCompletelyIntegrallyClosed R` via
`completeIntegralClosure R (FractionRing R) = ⊥`. -/
theorem isCompletelyIntegrallyClosed_def (R : Type*) [CommRing R] :
    IsCompletelyIntegrallyClosed R ↔ completeIntegralClosure R (FractionRing R) = ⊥ :=
  ⟨fun h ↦ h.completeIntegralClosure_eq_bot, fun h ↦ ⟨h⟩⟩

/-- Elementwise characterization of `IsCompletelyIntegrallyClosed R` inside `FractionRing R`. -/
theorem isCompletelyIntegrallyClosed_iff_fractionRing {R : Type*} [CommRing R] :
    IsCompletelyIntegrallyClosed R ↔
      ∀ x : FractionRing R, IsAlmostIntegral R x →
        ∃ r : R, algebraMap R (FractionRing R) r = x := by
  rw [isCompletelyIntegrallyClosed_def, eq_bot_iff]
  exact ⟨fun h x hx ↦ Set.mem_range.mp (Algebra.mem_bot.mp (h hx)),
    fun h x hx ↦ Algebra.mem_bot.mpr (Set.mem_range.mpr (h x hx))⟩

section AnyFractionRing

variable {R : Type*} [CommRing R]

private lemma isAlmostIntegral_algEquiv_iff {A B : Type*} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) {x : A} :
    IsAlmostIntegral R (e x) ↔ IsAlmostIntegral R x := by
  refine ⟨?_, ?_⟩ <;> rintro ⟨r, hr, h⟩ <;> refine ⟨r, hr, fun n ↦ ?_⟩ <;> obtain ⟨a, ha⟩ := h n
  · exact ⟨a, e.injective (by rw [e.commutes, ha, map_smul, map_pow])⟩
  · exact ⟨a, by rw [← e.commutes, ← map_pow, ← map_smul, ha]⟩

/-- Fraction-ring-independent characterization of `IsCompletelyIntegrallyClosed R`: for any fraction
ring $K$ of $R$, $R$ is completely integrally closed if and only if every element of $K$ that is
almost integral over $R$ lies in the image of `algebraMap R K`. -/
theorem isCompletelyIntegrallyClosed_iff (K : Type*) [CommRing K] [Algebra R K]
    [IsFractionRing R K] :
    IsCompletelyIntegrallyClosed R ↔
      ∀ x : K, IsAlmostIntegral R x → ∃ r : R, algebraMap R K r = x := by
  let e : FractionRing R ≃ₐ[R] K := IsLocalization.algEquiv R⁰ (FractionRing R) K
  rw [isCompletelyIntegrallyClosed_iff_fractionRing]
  exact ⟨fun h x hx ↦ let ⟨r, hr⟩ := h (e.symm x) ((isAlmostIntegral_algEquiv_iff e.symm).mpr hx)
      ⟨r, by rw [← e.commutes, hr, e.apply_symm_apply]⟩,
    fun h x hx ↦ let ⟨r, hr⟩ := h (e x) ((isAlmostIntegral_algEquiv_iff e).mpr hx)
      ⟨r, e.injective (by rw [e.commutes, hr])⟩⟩

/-- In any fraction ring $K$ of $R$, `completeIntegralClosure R K = ⊥` holds if and only if
`IsCompletelyIntegrallyClosed R`. -/
@[simp, grind =]
theorem completeIntegralClosure_eq_bot_iff (K : Type*) [CommRing K] [Algebra R K]
    [IsFractionRing R K] :
    completeIntegralClosure R K = ⊥ ↔ IsCompletelyIntegrallyClosed R := by
  rw [eq_bot_iff, isCompletelyIntegrallyClosed_iff K]
  exact ⟨fun h x hx ↦ Set.mem_range.mp (Algebra.mem_bot.mp (h hx)),
    fun h x hx ↦ Algebra.mem_bot.mpr (Set.mem_range.mpr (h x hx))⟩

/-- Over a completely integrally closed commutative ring $R$, any element $x$ of a fraction ring $K$
of $R$ that is almost integral over $R$ comes from an element of $R$. -/
theorem IsAlmostIntegral.exists_eq_algebraMap [IsCompletelyIntegrallyClosed R]
    {K : Type*} [CommRing K] [Algebra R K] [IsFractionRing R K] {x : K}
    (hx : IsAlmostIntegral R x) : ∃ r : R, algebraMap R K r = x :=
  (isCompletelyIntegrallyClosed_iff K).mp ‹_› x hx

end AnyFractionRing

end DefsAndFractionRing

/-! ### Algebraic hierarchy and polynomial / overring permanence -/

section HierarchyAndPermanence

namespace IsCompletelyIntegrallyClosed

/-- Every completely integrally closed commutative ring is integrally closed (`IsIntegrallyClosed`),
since `integralClosure R (FractionRing R) ≤ completeIntegralClosure R (FractionRing R)`. -/
instance (priority := 100) toIsIntegrallyClosed
    {R : Type*} [CommRing R] [IsCompletelyIntegrallyClosed R] : IsIntegrallyClosed R := by
  rw [isIntegrallyClosed_iff (FractionRing R)]
  intro x hx
  exact (integralClosure_le_completeIntegralClosure hx).exists_eq_algebraMap

end IsCompletelyIntegrallyClosed

private lemma isCompletelyIntegrallyClosed_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (hR : IsCompletelyIntegrallyClosed R) : IsCompletelyIntegrallyClosed S := by
  let eK : FractionRing R ≃+* FractionRing S := IsFractionRing.ringEquivOfRingEquiv e
  rw [isCompletelyIntegrallyClosed_iff_fractionRing] at hR ⊢
  intro y ⟨s, hs, hsn⟩
  have hr_mem : e.symm s ∈ R⁰ := by
    rw [mem_nonZeroDivisors_iff_right] at hs ⊢
    intro z hz
    apply e.injective
    rw [map_zero]
    exact hs (e z) (by rw [← e.apply_symm_apply s, ← map_mul, hz, map_zero])
  have hx : IsAlmostIntegral R (eK.symm y) := by
    refine ⟨e.symm s, hr_mem, fun n ↦ ?_⟩
    obtain ⟨b, hb⟩ := hsn n
    refine ⟨e.symm b, ?_⟩
    apply eK.injective
    rw [Algebra.smul_def, map_mul, map_pow, RingEquiv.apply_symm_apply]
    have hcomm : ∀ r : R,
        eK (algebraMap R (FractionRing R) r) = algebraMap S (FractionRing S) (e r) :=
      IsFractionRing.ringEquivOfRingEquiv_algebraMap e
    rw [hcomm, hcomm, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, ← Algebra.smul_def,
      hb]
  obtain ⟨r, hr⟩ := hR (eK.symm y) hx
  refine ⟨e r, ?_⟩
  have hcomm : eK (algebraMap R (FractionRing R) r) = algebraMap S (FractionRing S) (e r) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap e r
  rw [← hcomm, hr, RingEquiv.apply_symm_apply]

/-- Complete integral closedness is invariant under ring equivalences. -/
theorem RingEquiv.isCompletelyIntegrallyClosed_iff {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) : IsCompletelyIntegrallyClosed R ↔ IsCompletelyIntegrallyClosed S :=
  ⟨isCompletelyIntegrallyClosed_of_ringEquiv e, isCompletelyIntegrallyClosed_of_ringEquiv e.symm⟩

/-- Over a Noetherian integral domain $R$, complete integral closedness coincides with ordinary
integral closedness (`IsIntegrallyClosed R`), because almost integral elements generate finitely
generated submodules of a cyclic fractional module. -/
theorem isCompletelyIntegrallyClosed_iff_isIntegrallyClosed {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] :
    IsCompletelyIntegrallyClosed R ↔ IsIntegrallyClosed R := by
  rw [isCompletelyIntegrallyClosed_def, completeIntegralClosure_eq_integralClosure,
    IsIntegrallyClosedIn.integralClosure_eq_bot_iff (FractionRing R)
      (IsFractionRing.injective R (FractionRing R)),
    isIntegrallyClosed_iff_isIntegrallyClosedIn (FractionRing R)]

namespace IsDedekindDomain

/-- Every Dedekind domain is completely integrally closed. -/
instance (priority := 100) toIsCompletelyIntegrallyClosed {R : Type*} [CommRing R]
    [IsDedekindDomain R] : IsCompletelyIntegrallyClosed R :=
  isCompletelyIntegrallyClosed_iff_isIntegrallyClosed.mpr inferInstance

end IsDedekindDomain

namespace UniqueFactorizationMonoid

/-- Every unique factorization domain (without any Noetherian hypothesis) is completely integrally
closed; in particular, principal ideal domains and fields inherit `IsCompletelyIntegrallyClosed`
automatically. -/
instance (priority := 100) toIsCompletelyIntegrallyClosed {R : Type*}
    [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] :
    IsCompletelyIntegrallyClosed R := by
  rw [isCompletelyIntegrallyClosed_iff_fractionRing]
  intro x ⟨r, hr_mem, hrn⟩
  have hr : r ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hr_mem
  obtain ⟨n, ⟨d, hd_mem, hx_eq⟩⟩ := IsFractionRing.div_surjective R x
  have hd : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd_mem
  obtain ⟨a, b, c, hab, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors' n d hd
  have hc : c ≠ 0 := left_ne_zero_of_mul hd
  have hb : b ≠ 0 := right_ne_zero_of_mul hd
  have hcK : algebraMap R (FractionRing R) c ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hc
  have hbK : algebraMap R (FractionRing R) b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hb
  have hx' : x = algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b := by
    rw [← hx_eq, map_mul, map_mul, mul_div_mul_left _ _ hcK]
  have hb_pow_dvd : ∀ k : ℕ, b ^ k ∣ r := fun k ↦ by
    obtain ⟨m, hm⟩ := hrn k
    have hmap : algebraMap R (FractionRing R) (b ^ k * m) =
        algebraMap R (FractionRing R) (r * a ^ k) := by
      rw [map_mul, map_pow, hm, Algebra.smul_def, hx', div_pow, map_mul, map_pow,
        mul_left_comm, mul_div_cancel₀ _ (pow_ne_zero k hbK)]
    have heq : b ^ k * m = r * a ^ k := IsFractionRing.injective R (FractionRing R) hmap
    exact hab.symm.pow.dvd_of_dvd_mul_right ⟨m, heq.symm⟩
  have hb_unit : IsUnit b := by
    by_contra hb_not_unit
    obtain ⟨p, hp_irr, hp_dvd_b⟩ := WfDvdMonoid.exists_irreducible_factor hb_not_unit hb
    have hp_fin : FiniteMultiplicity p r :=
      FiniteMultiplicity.of_not_isUnit hp_irr.not_isUnit hr
    exact hp_fin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
      ((pow_dvd_pow_of_dvd hp_dvd_b _).trans (hb_pow_dvd _))
  obtain ⟨u, rfl⟩ := hb_unit
  refine ⟨a * ↑u⁻¹, ?_⟩
  rw [hx', map_mul, eq_div_iff hbK, mul_assoc, ← map_mul, Units.inv_mul, map_one, mul_one]

end UniqueFactorizationMonoid

section PolynomialPermanence

open Polynomial

attribute [local instance] Polynomial.algebra

variable {R : Type*} [CommRing R] [IsDomain R]

private lemma isFractionRing_polynomial_fractionRing :
    IsFractionRing R[X] (FractionRing (FractionRing R)[X]) := by
  let K := FractionRing R
  let L := FractionRing K[X]
  have : IsLocalization (Submonoid.map (C : R →+* R[X]) R⁰) K[X] :=
    Polynomial.isLocalization R⁰ K
  have hsub : K[X]⁰.comap (algebraMap R[X] K[X]) = R[X]⁰ := by
    ext p
    simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact map_ne_zero_iff _ (Polynomial.map_injective _ (IsFractionRing.injective R K))
  have hloc : IsLocalization (K[X]⁰.comap (algebraMap R[X] K[X])) L :=
    IsLocalization.localization_localization_isLocalization_of_has_all_units
      (Submonoid.map (C : R →+* R[X]) R⁰) K[X]⁰ L
      (fun q hq ↦ mem_nonZeroDivisors_iff_ne_zero.mpr hq.ne_zero)
  rwa [hsub] at hloc

namespace Polynomial

/-- Over a completely integrally closed integral domain $R$, the polynomial ring $R[X]$ is
completely integrally closed. -/
instance instIsCompletelyIntegrallyClosed [IsCompletelyIntegrallyClosed R] :
    IsCompletelyIntegrallyClosed R[X] := by
  let K := FractionRing R
  let L := FractionRing K[X]
  have : IsFractionRing R[X] L := isFractionRing_polynomial_fractionRing
  rw [_root_.isCompletelyIntegrallyClosed_iff L]
  intro z ⟨f, hf0, hzn⟩
  have hf_ne : f ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hf0
  have hfK_mem : algebraMap R[X] K[X] f ∈ K[X]⁰ := by
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact (map_ne_zero_iff _ (Polynomial.map_injective _ (IsFractionRing.injective R K))).mpr hf_ne
  have hz_KX : IsAlmostIntegral K[X] z := by
    refine ⟨algebraMap R[X] K[X] f, hfK_mem, fun n ↦ ?_⟩
    obtain ⟨g, hg⟩ := hzn n
    refine ⟨algebraMap R[X] K[X] g, ?_⟩
    rw [← IsScalarTower.algebraMap_apply R[X] K[X] L, hg, Algebra.smul_def, Algebra.smul_def,
      IsScalarTower.algebraMap_apply R[X] K[X] L]
  obtain ⟨p, rfl⟩ := (_root_.isCompletelyIntegrallyClosed_iff L).mp inferInstance z hz_KX
  have hp_almost : IsAlmostIntegral R[X] p := by
    refine ⟨f, hf0, fun n ↦ ?_⟩
    obtain ⟨g, hg⟩ := hzn n
    refine ⟨g, ?_⟩
    apply IsFractionRing.injective K[X] L
    rw [← IsScalarTower.algebraMap_apply R[X] K[X] L, hg, Algebra.smul_def, Algebra.smul_def,
      map_mul, map_pow, IsScalarTower.algebraMap_apply R[X] K[X] L]
  have hcoeff : ∀ i : ℕ, ∃ r : R, algebraMap R K r = p.coeff i :=
    fun i ↦ (hp_almost.coeff i).exists_eq_algebraMap
  obtain ⟨q, hq⟩ := (Polynomial.lifts_iff_coeff_lifts p).mpr hcoeff
  refine ⟨q, ?_⟩
  rw [IsScalarTower.algebraMap_apply R[X] K[X] L]
  exact congrArg (algebraMap K[X] L) hq

end Polynomial

/-- **Polynomial permanence**: for an integral domain $R$, the polynomial ring $R[X]$ is completely
integrally closed if and only if $R$ is completely integrally closed. -/
theorem Polynomial.isCompletelyIntegrallyClosed_iff :
    IsCompletelyIntegrallyClosed R[X] ↔ IsCompletelyIntegrallyClosed R := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  let K := FractionRing R
  let L := FractionRing K[X]
  have : IsFractionRing R[X] L := isFractionRing_polynomial_fractionRing
  rw [_root_.isCompletelyIntegrallyClosed_iff K]
  intro x ⟨r, hr0, hrn⟩
  have hr_ne : r ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hr0
  have hCr_mem : C r ∈ R[X]⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr (C_ne_zero.mpr hr_ne)
  have hCx_almost : IsAlmostIntegral R[X] (algebraMap K[X] L (C x)) := by
    refine ⟨C r, hCr_mem, fun n ↦ ?_⟩
    obtain ⟨a, ha⟩ := hrn n
    refine ⟨C a, ?_⟩
    rw [IsScalarTower.algebraMap_apply R[X] K[X] L, Algebra.smul_def,
      IsScalarTower.algebraMap_apply R[X] K[X] L, ← map_pow, ← map_mul]
    congr 1
    rw [algebraMap_def, coe_mapRingHom, map_C, map_C, ← C_pow, ← C_mul, ← Algebra.smul_def, ← ha]
  obtain ⟨q, hq⟩ := (_root_.isCompletelyIntegrallyClosed_iff L).mp h _ hCx_almost
  rw [IsScalarTower.algebraMap_apply R[X] K[X] L] at hq
  have hq' : algebraMap R[X] K[X] q = C x := IsFractionRing.injective K[X] L hq
  refine ⟨q.coeff 0, ?_⟩
  have h0 := congrArg (fun p : K[X] ↦ p.coeff 0) hq'
  simpa [algebraMap_def] using h0

end PolynomialPermanence

section OverringIntersection

/-- **Intersection of completely integrally closed overrings**: if $(S_i)_{i \in \iota}$ is a family
of completely integrally closed $R$-subalgebras of a fraction field $K$ of an integral domain $R$
whose intersection $\bigsqcap_i S_i$ equals $\bot$ (the image of $R$ in $K$), then $R$ is completely
integrally closed. -/
theorem Subalgebra.isCompletelyIntegrallyClosed_of_iInf_eq_bot {R K : Type*} [CommRing R]
    [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K] {ι : Type*}
    (S : ι → Subalgebra R K) (hS : ∀ i, IsCompletelyIntegrallyClosed (S i))
    (hinf : ⨅ i, S i = ⊥) : IsCompletelyIntegrallyClosed R := by
  rw [isCompletelyIntegrallyClosed_iff K]
  intro x ⟨r, hr, hrn⟩
  have hx_mem : x ∈ (⨅ i, S i : Subalgebra R K) := by
    rw [Algebra.mem_iInf]
    intro i
    have : IsFractionRing (S i) K := Subalgebra.isFractionRing_of_isFractionRing (S i)
    have hrS : algebraMap R (S i) r ∈ (S i)⁰ := by
      rw [mem_nonZeroDivisors_iff_ne_zero]
      have hr0 : r ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hr
      intro h0
      have hK0 : algebraMap R K r = 0 := by
        rw [IsScalarTower.algebraMap_apply R (S i) K, h0, map_zero]
      exact hr0 ((map_eq_zero_iff _ (IsFractionRing.injective R K)).mp hK0)
    have hxS : IsAlmostIntegral (S i) x := by
      refine ⟨algebraMap R (S i) r, hrS, fun n ↦ ?_⟩
      obtain ⟨a, ha⟩ := hrn n
      refine ⟨algebraMap R (S i) a, ?_⟩
      rw [← IsScalarTower.algebraMap_apply R (S i) K, Algebra.smul_def,
        ← IsScalarTower.algebraMap_apply R (S i) K, ← Algebra.smul_def, ha]
    have hSi := hS i
    obtain ⟨s, hs⟩ := (isCompletelyIntegrallyClosed_iff K).mp hSi x hxS
    exact hs ▸ s.2
  rw [hinf, Algebra.mem_bot] at hx_mem
  exact Set.mem_range.mp hx_mem

end OverringIntersection

end HierarchyAndPermanence

/-! ### Krull's $v$-group, self-conductor, and $v$-cancellation characterizations -/

section KrullVGroup

section FractionalIdealEndomorphisms

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- For every nonzero fractional ideal $I$, the self-conductor $I / I = (I :_K I)$ contains $1$. -/
theorem FractionalIdeal.one_le_div_self {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) :
    1 ≤ I / I := by
  rw [FractionalIdeal.le_div_iff_mul_le hI, one_mul]

/-- For every nonzero fractional ideal $I$, the dual $(I I^{-1})^{-1}$ equals the self-conductor
$I^{-1} / I^{-1}$ of the dual ideal $I^{-1}$. -/
theorem FractionalIdeal.inv_mul_inv_eq_inv_div_inv {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) :
    (I * I⁻¹)⁻¹ = I⁻¹ / I⁻¹ := by
  have hIinv : I⁻¹ ≠ 0 := FractionalIdeal.inv_ne_zero hI
  have hIIinv : I * I⁻¹ ≠ 0 := mul_ne_zero hI hIinv
  refine le_antisymm ?_ ?_
  · rw [FractionalIdeal.le_div_iff_mul_le hIinv, FractionalIdeal.inv_eq (I := I),
      FractionalIdeal.le_div_iff_mul_le hI, mul_assoc, mul_comm (1 / I) I, mul_comm]
    exact FractionalIdeal.mul_one_div_le_one
  · rw [FractionalIdeal.inv_eq (I := I * I⁻¹), FractionalIdeal.le_div_iff_mul_le hIIinv,
      mul_comm I I⁻¹, ← mul_assoc]
    calc
      (I⁻¹ / I⁻¹) * I⁻¹ * I ≤ I⁻¹ * I := by
        gcongr
        exact (FractionalIdeal.le_div_iff_mul_le hIinv).mp le_rfl
      _ = I * I⁻¹ := mul_comm I⁻¹ I
      _ ≤ 1 := FractionalIdeal.mul_one_div_le_one

/-- **Fractional-ideal stabilization criterion for almost integrality**: an element $x \in K$ of the
fraction field of an integral domain $R$ is almost integral over $R$ if and only if there exists a
nonzero fractional ideal $I$ such that $(x) I \le I$. -/
theorem isAlmostIntegral_iff_exists_fractionalIdeal_smul_le {x : K} :
    IsAlmostIntegral R x ↔
      ∃ I : FractionalIdeal R⁰ K, I ≠ 0 ∧ FractionalIdeal.spanSingleton R⁰ x * I ≤ I := by
  constructor
  · rintro ⟨r, hr0, hrn⟩
    let M : Submodule R K := Submodule.span R (Set.range fun n : ℕ ↦ x ^ n)
    have hM_frac : IsFractional R⁰ M := by
      refine ⟨r, hr0, fun z hz ↦ ?_⟩
      refine Submodule.span_induction (fun y hy ↦ ?_)
        (by rw [smul_zero]; exact ⟨0, map_zero _⟩)
        (fun a b _ _ ⟨ra, hra⟩ ⟨rb, hrb⟩ ↦ ⟨ra + rb, by rw [smul_add, map_add, hra, hrb]⟩)
        (fun c a _ ⟨ra, hra⟩ ↦ ⟨c * ra, by
          rw [map_mul, hra, smul_comm, ← Algebra.smul_def]⟩) hz
      obtain ⟨n, rfl⟩ := hy
      exact hrn n
    let I : FractionalIdeal R⁰ K := ⟨M, hM_frac⟩
    have h1I : (1 : K) ∈ I := Submodule.subset_span ⟨0, pow_zero x⟩
    have hI_ne : I ≠ 0 := fun h0 ↦ one_ne_zero ((FractionalIdeal.mem_zero_iff R⁰).mp (h0 ▸ h1I))
    refine ⟨I, hI_ne, ?_⟩
    rw [FractionalIdeal.spanSingleton_mul_le_iff]
    intro z hz
    refine Submodule.span_induction (p := fun z _ ↦ x * z ∈ M) (fun y hy ↦ ?_)
      (by rw [mul_zero]; exact zero_mem M)
      (fun a b _ _ ha hb ↦ by rw [mul_add]; exact add_mem ha hb)
      (fun c a _ ha ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem M c ha) hz
    obtain ⟨n, rfl⟩ := hy
    rw [← pow_succ']
    exact Submodule.subset_span ⟨n + 1, rfl⟩
  · rintro ⟨I, hI_ne, hle⟩
    obtain ⟨a, ha0, haI⟩ := FractionalIdeal.exists_ne_zero_mem_isInteger hI_ne
    have hpow : ∀ n : ℕ, x ^ n * algebraMap R K a ∈ I := fun n ↦ by
      induction n with
      | zero => simpa using haI
      | succ n ih =>
        rw [pow_succ', mul_assoc]
        exact FractionalIdeal.spanSingleton_mul_le_iff.mp hle _ ih
    obtain ⟨d, hd_mem, hd_int⟩ := I.isFractional
    have hd_ne : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd_mem
    refine ⟨d * a, mem_nonZeroDivisors_iff_ne_zero.mpr (mul_ne_zero hd_ne ha0), fun n ↦ ?_⟩
    obtain ⟨b, hb⟩ := hd_int _ (hpow n)
    refine ⟨b, ?_⟩
    rw [hb, Algebra.smul_def, Algebra.smul_def, map_mul]
    ring

/-- **Self-conductor criterion for almost integrality**: an element $x \in K$ of the fraction field
of an integral domain $R$ is almost integral over $R$ if and only if $x \in I / I$ for some nonzero
fractional ideal $I$. -/
theorem isAlmostIntegral_iff_exists_mem_div_self {x : K} :
    IsAlmostIntegral R x ↔ ∃ I : FractionalIdeal R⁰ K, I ≠ 0 ∧ x ∈ I / I := by
  rw [isAlmostIntegral_iff_exists_fractionalIdeal_smul_le]
  refine exists_congr fun I ↦ and_congr_right fun hI ↦ ?_
  rw [FractionalIdeal.spanSingleton_mul_le_iff, FractionalIdeal.mem_div_iff_of_ne_zero hI]

/-- Every element of the self-conductor $I / I$ of a nonzero fractional ideal $I$ is almost integral
over $R$. -/
theorem FractionalIdeal.isAlmostIntegral_of_mem_div_self {I : FractionalIdeal R⁰ K} (hI : I ≠ 0)
    {x : K} (hx : x ∈ I / I) : IsAlmostIntegral R x :=
  isAlmostIntegral_iff_exists_mem_div_self.mpr ⟨I, hI, hx⟩

end FractionalIdealEndomorphisms

section KrullEquivalences

variable {R : Type*} [CommRing R] [IsDomain R]

/-- **Self-conductor characterization**: an integral domain $R$ with fraction field $K$ is
completely integrally closed if and only if $I / I = 1$ for every nonzero fractional ideal $I$. -/
theorem isCompletelyIntegrallyClosed_iff_forall_div_self_eq_one (K : Type*) [Field K]
    [Algebra R K] [IsFractionRing R K] :
    IsCompletelyIntegrallyClosed R ↔ ∀ I : FractionalIdeal R⁰ K, I ≠ 0 → I / I = 1 := by
  rw [isCompletelyIntegrallyClosed_iff K]
  constructor
  · intro h I hI
    refine le_antisymm (fun x hx ↦ ?_) (FractionalIdeal.one_le_div_self hI)
    obtain ⟨r, rfl⟩ := h x (FractionalIdeal.isAlmostIntegral_of_mem_div_self hI hx)
    exact FractionalIdeal.coe_mem_one R⁰ r
  · intro h x hx
    obtain ⟨I, hI, hxI⟩ := isAlmostIntegral_iff_exists_mem_div_self.mp hx
    rw [h I hI] at hxI
    exact (FractionalIdeal.mem_one_iff R⁰).mp hxI

/-- **Divisorial self-conductor characterization**: an integral domain $R$ with fraction field $K$
is completely integrally closed if and only if $I / I = 1$ for every nonzero divisorial fractional
ideal $I$. -/
theorem isCompletelyIntegrallyClosed_iff_forall_isDivisorial_div_self_eq_one (K : Type*) [Field K]
    [Algebra R K] [IsFractionRing R K] :
    IsCompletelyIntegrallyClosed R ↔
      ∀ I : FractionalIdeal R⁰ K, I.IsDivisorial → I ≠ 0 → I / I = 1 := by
  rw [isCompletelyIntegrallyClosed_iff_forall_div_self_eq_one K]
  refine ⟨fun h I _ hI ↦ h I hI, fun h I hI ↦ ?_⟩
  refine le_antisymm ?_ (FractionalIdeal.one_le_div_self hI)
  have hv_ne : FractionalIdeal.vClosure R K I ≠ 0 :=
    mt (FractionalIdeal.vStarOperation R K).map_eq_zero_iff.mp hI
  have hv_div : (FractionalIdeal.vClosure R K I).IsDivisorial := by
    rw [FractionalIdeal.isDivisorial_iff_vClosure_eq]
    exact (FractionalIdeal.vClosure R K).idempotent I
  have hle : I / I ≤ FractionalIdeal.vClosure R K I / FractionalIdeal.vClosure R K I := by
    rw [FractionalIdeal.le_div_iff_mul_le hv_ne]
    calc
      (I / I) * FractionalIdeal.vClosure R K I ≤
          FractionalIdeal.vClosure R K ((I / I) * FractionalIdeal.vClosure R K I) :=
        (FractionalIdeal.vStarOperation R K).le_self _
      _ = FractionalIdeal.vClosure R K ((I / I) * I) :=
        (FractionalIdeal.vStarOperation R K).map_mul_right (I / I) I
      _ ≤ FractionalIdeal.vClosure R K I :=
        (FractionalIdeal.vStarOperation R K).mono ((FractionalIdeal.le_div_iff_mul_le hI).mp le_rfl)
  exact hle.trans_eq (h _ hv_div hv_ne)

/-- **Krull's $v$-group theorem**: an integral domain $R$ with fraction field $K$ is completely
integrally closed if and only if every nonzero fractional ideal $I$ is $v$-invertible, i.e.,
`(FractionalIdeal.vStarOperation R K).IsStarInvertible I` holds for all $I \ne 0$. -/
theorem isCompletelyIntegrallyClosed_iff_forall_isStarInvertible_vStarOperation (K : Type*)
    [Field K] [Algebra R K] [IsFractionRing R K] :
    IsCompletelyIntegrallyClosed R ↔
      ∀ I : FractionalIdeal R⁰ K, I ≠ 0 →
        (FractionalIdeal.vStarOperation R K).IsStarInvertible I := by
  rw [isCompletelyIntegrallyClosed_iff_forall_isDivisorial_div_self_eq_one K]
  constructor
  · intro h I hI
    rw [← FractionalIdeal.StarOperation.top_eq_vStarOperation,
      FractionalIdeal.StarOperation.isStarInvertible_top_iff,
      FractionalIdeal.inv_mul_inv_eq_inv_div_inv hI]
    exact h I⁻¹ (FractionalIdeal.isDivisorial_inv I) (FractionalIdeal.inv_ne_zero hI)
  · intro h I hIdiv hI
    have hIinv : I⁻¹ ≠ 0 := FractionalIdeal.inv_ne_zero hI
    have hinv_inv : (I⁻¹)⁻¹ = I := FractionalIdeal.isDivisorial_iff.mp hIdiv
    have htop := h I⁻¹ hIinv
    rw [← FractionalIdeal.StarOperation.top_eq_vStarOperation,
      FractionalIdeal.StarOperation.isStarInvertible_top_iff,
      FractionalIdeal.inv_mul_inv_eq_inv_div_inv hIinv, hinv_inv] at htop
    exact htop

/-- **$v$-cancellation criterion**: an integral domain $R$ with fraction field $K$ is completely
integrally closed if and only if $(I J_1)_v = (I J_2)_v \implies (J_1)_v = (J_2)_v$ for all nonzero
fractional ideals $I, J_1, J_2$. -/
theorem isCompletelyIntegrallyClosed_iff_vClosure_mul_left_cancel (K : Type*) [Field K]
    [Algebra R K] [IsFractionRing R K] :
    IsCompletelyIntegrallyClosed R ↔
      ∀ ⦃I J₁ J₂ : FractionalIdeal R⁰ K⦄, I ≠ 0 → J₁ ≠ 0 → J₂ ≠ 0 →
        FractionalIdeal.vClosure R K (I * J₁) = FractionalIdeal.vClosure R K (I * J₂) →
          FractionalIdeal.vClosure R K J₁ = FractionalIdeal.vClosure R K J₂ := by
  rw [isCompletelyIntegrallyClosed_iff_forall_isStarInvertible_vStarOperation K]
  constructor
  · intro h I J₁ J₂ hI _ _ heq
    let v := FractionalIdeal.vStarOperation R K
    have hvI : v (I * I⁻¹) = 1 := FractionalIdeal.StarOperation.isStarInvertible_iff.mp (h I hI)
    have hkey : ∀ J : FractionalIdeal R⁰ K, v J = v (I⁻¹ * (I * J)) := fun J ↦ by
      calc
        v J = v (1 * J) := by rw [one_mul]
        _ = v (v (I * I⁻¹) * J) := by rw [hvI]
        _ = v (I * I⁻¹ * J) := v.map_mul_left (I * I⁻¹) J
        _ = v (I⁻¹ * (I * J)) := by rw [mul_comm I I⁻¹, mul_assoc]
    change v J₁ = v J₂
    change v (I * J₁) = v (I * J₂) at heq
    rw [hkey J₁, ← v.map_mul_right I⁻¹ (I * J₁), heq, v.map_mul_right I⁻¹ (I * J₂), ← hkey J₂]
  · intro hcancel
    rw [← isCompletelyIntegrallyClosed_iff_forall_isStarInvertible_vStarOperation K,
      isCompletelyIntegrallyClosed_iff K]
    intro x hx
    obtain ⟨I, hI, hle⟩ := isAlmostIntegral_iff_exists_fractionalIdeal_smul_le.mp hx
    let J₁ : FractionalIdeal R⁰ K := 1 ⊔ FractionalIdeal.spanSingleton R⁰ x
    have h1J₁ : (1 : K) ∈ J₁ :=
      (@le_sup_left (FractionalIdeal R⁰ K) _ 1 (FractionalIdeal.spanSingleton R⁰ x))
        (FractionalIdeal.one_mem_one R⁰)
    have hJ₁_ne : J₁ ≠ 0 := fun h0 ↦ one_ne_zero ((FractionalIdeal.mem_zero_iff R⁰).mp (h0 ▸ h1J₁))
    have hIJ₁ : I * J₁ = I * 1 := by
      change I * (1 + FractionalIdeal.spanSingleton R⁰ x) = I * 1
      rw [mul_add, mul_one, mul_comm I]
      change I ⊔ FractionalIdeal.spanSingleton R⁰ x * I = I
      exact sup_eq_left.mpr hle
    have hv_eq : FractionalIdeal.vClosure R K J₁ = FractionalIdeal.vClosure R K 1 :=
      hcancel hI hJ₁_ne one_ne_zero (congrArg (FractionalIdeal.vClosure R K) hIJ₁)
    rw [FractionalIdeal.vClosure_one] at hv_eq
    have hxJ₁ : x ∈ J₁ :=
      (@le_sup_right (FractionalIdeal R⁰ K) _ 1 (FractionalIdeal.spanSingleton R⁰ x))
        (FractionalIdeal.mem_spanSingleton_self R⁰ x)
    have hx_mem : x ∈ FractionalIdeal.vClosure R K J₁ :=
      (FractionalIdeal.vStarOperation R K).le_self J₁ hxJ₁
    rw [hv_eq] at hx_mem
    exact (FractionalIdeal.mem_one_iff R⁰).mp hx_mem

end KrullEquivalences

end KrullVGroup

/-! ### Krull's archimedean valuation theorem and Hahn-series separation witnesses -/

section ArchimedeanValuationAndHahnWitnesses

/-- **Krull's archimedean valuation theorem (valuation integers form)**: if $\mathcal{O}$ is a ring
of valuation integers (`v.Integers O`) of a valuation $v : F \to \Gamma_0$ on a field $F$, then
$\mathcal{O}$ is completely integrally closed if and only if the value group `MonoidHom.mrange v` is
multiplicatively archimedean (`MulArchimedean (MonoidHom.mrange v)`). -/
theorem Valuation.Integers.isCompletelyIntegrallyClosed_iff_mulArchimedean
    {F Γ₀ O : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀] [CommRing O] [Algebra O F]
    {v : Valuation F Γ₀} (hv : v.Integers O) :
    IsCompletelyIntegrallyClosed O ↔ MulArchimedean (MonoidHom.mrange v) := by
  have : IsDomain O := hv.hom_inj.isDomain
  have : IsFractionRing O F := hv.isFractionRing
  rw [isCompletelyIntegrallyClosed_iff F]
  constructor
  · intro hcic
    refine ⟨fun x {y} hy ↦ ?_⟩
    obtain ⟨a, ha⟩ := x.2
    obtain ⟨b, hb⟩ := y.2
    have hby1 : (1 : Γ₀) < v b := by
      rw [← Subtype.coe_lt_coe] at hy
      simpa [hb] using hy
    rcases eq_or_ne a 0 with rfl | ha0
    · refine ⟨0, ?_⟩
      rw [← Subtype.coe_le_coe]
      simp [← ha]
    · by_contra! hnot
      have hle_all : ∀ n : ℕ, v (a⁻¹ * b ^ n) ≤ 1 := fun n ↦ by
        have hlt := hnot n
        rw [← Subtype.coe_lt_coe, SubmonoidClass.coe_pow] at hlt
        have hvb_le : v b ^ n ≤ v a := by simpa [hb, ha] using hlt.le
        have hva_pos : 0 < v a := zero_lt_iff.mpr (v.ne_zero_iff.mpr ha0)
        rw [map_mul, map_inv₀, map_pow, inv_mul_le_iff₀ hva_pos, mul_one]
        exact hvb_le
      obtain ⟨r₀, hr₀⟩ := hv.exists_of_le_one (hle_all 0)
      have hr₀_ne : r₀ ≠ 0 := by
        intro h0
        rw [h0, map_zero, pow_zero, mul_one] at hr₀
        exact inv_ne_zero ha0 hr₀.symm
      have hb_almost : IsAlmostIntegral O b := by
        refine ⟨r₀, mem_nonZeroDivisors_iff_ne_zero.mpr hr₀_ne, fun n ↦ ?_⟩
        obtain ⟨rn, hrn⟩ := hv.exists_of_le_one (hle_all n)
        exact ⟨rn, by rw [hrn, Algebra.smul_def, hr₀, pow_zero, mul_one]⟩
      obtain ⟨rb, hrb⟩ := hcic b hb_almost
      exact hby1.not_ge (hrb ▸ hv.map_le_one rb)
  · intro harch x ⟨r, hr_mem, hrn⟩
    by_contra hx_not
    have hvx_gt : 1 < v x := by
      by_contra hle
      push Not at hle
      exact hx_not (hv.exists_of_le_one hle)
    have hr_ne : r ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hr_mem
    have hvr_ne : v (algebraMap O F r) ≠ 0 :=
      v.ne_zero_iff.mpr ((map_ne_zero_iff _ hv.hom_inj).mpr hr_ne)
    have hvr_pos : 0 < v (algebraMap O F r) := zero_lt_iff.mpr hvr_ne
    let y : MonoidHom.mrange v := ⟨v x, ⟨x, rfl⟩⟩
    let z : MonoidHom.mrange v := ⟨v (algebraMap O F r)⁻¹, ⟨(algebraMap O F r)⁻¹, rfl⟩⟩
    have hy1 : 1 < y := by
      rw [← Subtype.coe_lt_coe]
      exact hvx_gt
    obtain ⟨m, hm⟩ := MulArchimedean.arch z hy1
    let n : ℕ := m + 1
    have hn : v (algebraMap O F r)⁻¹ < v x ^ n := by
      rw [← Subtype.coe_le_coe, SubmonoidClass.coe_pow] at hm
      change v (algebraMap O F r)⁻¹ ≤ v x ^ m at hm
      exact hm.trans_lt (pow_lt_pow_right₀ hvx_gt (Nat.lt_succ_self m))
    rw [map_inv₀, inv_lt_iff_one_lt_mul₀' hvr_pos, ← map_pow, ← map_mul] at hn
    obtain ⟨rn, hrn_eq⟩ := hrn n
    have hle1 : v (algebraMap O F r * x ^ n) ≤ 1 := by
      rw [← Algebra.smul_def, ← hrn_eq]
      exact hv.map_le_one rn
    exact hn.not_ge hle1

/-- **Krull's archimedean valuation theorem**: a valuation domain $V$ with fraction field $K$ is
completely integrally closed if and only if its canonical value group
`ValuationRing.ValueGroup V K` is multiplicatively archimedean. -/
theorem ValuationRing.isCompletelyIntegrallyClosed_iff_mulArchimedean
    {V : Type*} [CommRing V] [IsDomain V] [ValuationRing V]
    (K : Type*) [Field K] [Algebra V K] [IsFractionRing V K] :
    IsCompletelyIntegrallyClosed V ↔ MulArchimedean (ValuationRing.ValueGroup V K) := by
  rw [(ValuationRing.integers V K).isCompletelyIntegrallyClosed_iff_mulArchimedean]
  let e : MonoidHom.mrange (ValuationRing.valuation V K) ≃*o ValuationRing.ValueGroup V K :=
    { toFun := Subtype.val
      invFun := fun y ↦ ⟨y, by rcases y with ⟨a⟩; exact ⟨a, rfl⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_le_map_iff' := Iff.rfl }
  exact ⟨fun _ ↦ e.mulArchimedean, fun _ ↦ e.symm.mulArchimedean⟩

namespace HahnSeries

/-- Rank-$1$ dense Hahn-series positive witness: the valuation subring
`(HahnSeries.valuation ℚ ℚ).integer` of rational Hahn series with nonnegative rational support order
is completely integrally closed. -/
theorem isCompletelyIntegrallyClosed_valuation_integer_rat :
    IsCompletelyIntegrallyClosed (HahnSeries.valuation ℚ ℚ).integer := by
  have hint := Valuation.integer.integers (HahnSeries.valuation ℚ ℚ)
  rw [hint.isCompletelyIntegrallyClosed_iff_mulArchimedean]
  exact MulArchimedean.comap (Submonoid.subtype _) fun _ _ h ↦ h

/-- The rank-$1$ dense Hahn-series valuation ring `(HahnSeries.valuation ℚ ℚ).integer` is not a
unique factorization domain (`¬ UniqueFactorizationMonoid`), since any Prüfer UFD is a principal
ideal domain and hence Noetherian. -/
theorem not_uniqueFactorizationMonoid_valuation_integer_rat :
    ¬ UniqueFactorizationMonoid (HahnSeries.valuation ℚ ℚ).integer := by
  intro hufd
  have : IsPrincipalIdealRing (HahnSeries.valuation ℚ ℚ).integer :=
    isPrincipalIdealRing_iff_isPruferDomain_and_uniqueFactorizationMonoid.mpr
      ⟨inferInstance, hufd⟩
  exact HahnSeries.not_isNoetherianRing_valuation_integer_rat inferInstance

/-- Strict separation witness: `(HahnSeries.valuation ℚ ℚ).integer` is a nontrivial completely
integrally closed Prüfer domain that is not a unique factorization domain (nor Noetherian). -/
theorem isCompletelyIntegrallyClosed_and_isPruferDomain_and_not_ufd_valuation_integer_rat :
    IsCompletelyIntegrallyClosed (HahnSeries.valuation ℚ ℚ).integer ∧
      IsPruferDomain (HahnSeries.valuation ℚ ℚ).integer ∧
      ¬ UniqueFactorizationMonoid (HahnSeries.valuation ℚ ℚ).integer :=
  ⟨isCompletelyIntegrallyClosed_valuation_integer_rat,
    isPruferDomain_valuation_integer_rat,
    not_uniqueFactorizationMonoid_valuation_integer_rat⟩

/-- The value group of the rank-$2$ lexicographic Hahn-series valuation
`HahnSeries.valuation (Lex (ℤ × ℤ)) ℚ` is not multiplicatively archimedean, witnessed by the
infinitesimal step `HahnSeries.single (toLex (0, -1)) 1` against
`HahnSeries.single (toLex (-1, 0)) 1`. -/
theorem not_mulArchimedean_mrange_valuation_lex_int :
    ¬ MulArchimedean (MonoidHom.mrange (HahnSeries.valuation (Lex (ℤ × ℤ)) ℚ)) := by
  intro harch
  let v := HahnSeries.valuation (Lex (ℤ × ℤ)) ℚ
  let s₁ : HahnSeries (Lex (ℤ × ℤ)) ℚ := HahnSeries.single (toLex ((-1 : ℤ), (0 : ℤ))) 1
  let s₂ : HahnSeries (Lex (ℤ × ℤ)) ℚ := HahnSeries.single (toLex ((0 : ℤ), (-1 : ℤ))) 1
  let x : MonoidHom.mrange v := ⟨v s₁, ⟨s₁, rfl⟩⟩
  let y : MonoidHom.mrange v := ⟨v s₂, ⟨s₂, rfl⟩⟩
  have hs₁ : v s₁ = WithZero.exp (-toLex ((-1 : ℤ), (0 : ℤ))) :=
    HahnSeries.valuation_single _ one_ne_zero
  have hs₂ : v s₂ = WithZero.exp (-toLex ((0 : ℤ), (-1 : ℤ))) :=
    HahnSeries.valuation_single _ one_ne_zero
  have hy1 : 1 < y := by
    rw [← Subtype.coe_lt_coe, OneMemClass.coe_one]
    change (1 : (Lex (ℤ × ℤ))ᵐ⁰) < v s₂
    rw [hs₂, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    have hneg : -toLex ((0 : ℤ), (-1 : ℤ)) = toLex ((0 : ℤ), (1 : ℤ)) := rfl
    rw [hneg]
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, zero_lt_one⟩)
  obtain ⟨n, hn⟩ := MulArchimedean.arch x hy1
  rw [← Subtype.coe_le_coe, SubmonoidClass.coe_pow] at hn
  change v s₁ ≤ v s₂ ^ n at hn
  rw [hs₁, hs₂, ← WithZero.exp_nsmul, WithZero.exp_le_exp] at hn
  have hneg₁ : -toLex ((-1 : ℤ), (0 : ℤ)) = toLex ((1 : ℤ), (0 : ℤ)) := rfl
  have hnsmul : ∀ k : ℕ, k • (-toLex ((0 : ℤ), (-1 : ℤ))) = toLex ((0 : ℤ), (k : ℤ)) := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [succ_nsmul, ih]
      change toLex (((0 : ℤ), (k : ℤ)) + ((0 : ℤ), (1 : ℤ))) = toLex ((0 : ℤ), ((k + 1 : ℕ) : ℤ))
      simp
  rw [hneg₁, hnsmul n, Prod.Lex.toLex_le_toLex] at hn
  rcases hn with hlt | ⟨heq, _⟩ <;> omega

/-- Explicit almost-integral witness in the rank-$2$ lexicographic Hahn-series field: the monomial
`HahnSeries.single (toLex (0, -1)) 1` is almost integral over
`(HahnSeries.valuation (Lex (ℤ × ℤ)) ℚ).integer`, witnessed by the nonzero multiplier
`HahnSeries.single (toLex (1, 0)) 1`. -/
theorem isAlmostIntegral_single_zero_neg_one_lex_int :
    IsAlmostIntegral (HahnSeries.valuation (Lex (ℤ × ℤ)) ℚ).integer
      (HahnSeries.single (toLex ((0 : ℤ), (-1 : ℤ))) (1 : ℚ)) := by
  let V := (HahnSeries.valuation (Lex (ℤ × ℤ)) ℚ).integer
  have hs₁_mem : HahnSeries.single (toLex ((1 : ℤ), (0 : ℤ))) (1 : ℚ) ∈ V := by
    rw [Valuation.mem_integer_iff, HahnSeries.valuation_single _ one_ne_zero,
      ← WithZero.exp_zero, WithZero.exp_le_exp]
    change toLex ((-1 : ℤ), (0 : ℤ)) ≤ toLex ((0 : ℤ), (0 : ℤ))
    exact Prod.Lex.toLex_le_toLex.mpr (Or.inl (by omega))
  let r : V := ⟨HahnSeries.single (toLex ((1 : ℤ), (0 : ℤ))) (1 : ℚ), hs₁_mem⟩
  have hr0 : r ∈ V⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 ↦
    HahnSeries.single_ne_zero one_ne_zero (congrArg Subtype.val h0)
  refine ⟨r, hr0, fun n ↦ ?_⟩
  have hpow : ∀ k : ℕ, (HahnSeries.single (toLex ((0 : ℤ), (-1 : ℤ))) (1 : ℚ)) ^ k =
      HahnSeries.single (toLex ((0 : ℤ), -(k : ℤ))) (1 : ℚ) := fun k ↦ by
    induction k with
    | zero => simp; rfl
    | succ k ih =>
      rw [pow_succ, ih, HahnSeries.single_mul_single, mul_one]
      refine congrArg (fun g ↦ HahnSeries.single g (1 : ℚ)) ?_
      change toLex (((0 : ℤ), -(k : ℤ)) + ((0 : ℤ), (-1 : ℤ))) =
        toLex ((0 : ℤ), -((k + 1 : ℕ) : ℤ))
      congr 1
      ext <;> simp
      omega
  have hprod_mem : HahnSeries.single (toLex ((1 : ℤ), -(n : ℤ))) (1 : ℚ) ∈ V := by
    rw [Valuation.mem_integer_iff, HahnSeries.valuation_single _ one_ne_zero,
      ← WithZero.exp_zero, WithZero.exp_le_exp]
    have hneg : -toLex ((1 : ℤ), -(n : ℤ)) = toLex ((-1 : ℤ), (n : ℤ)) := by
      change toLex (-((1 : ℤ), -(n : ℤ))) = toLex ((-1 : ℤ), (n : ℤ))
      simp
    rw [hneg]
    change toLex ((-1 : ℤ), (n : ℤ)) ≤ toLex ((0 : ℤ), (0 : ℤ))
    exact Prod.Lex.toLex_le_toLex.mpr (Or.inl (by omega))
  refine ⟨⟨HahnSeries.single (toLex ((1 : ℤ), -(n : ℤ))) (1 : ℚ), hprod_mem⟩, ?_⟩
  change HahnSeries.single (toLex ((1 : ℤ), -(n : ℤ))) (1 : ℚ) =
    HahnSeries.single (toLex ((1 : ℤ), (0 : ℤ))) (1 : ℚ) *
      (HahnSeries.single (toLex ((0 : ℤ), (-1 : ℤ))) (1 : ℚ)) ^ n
  rw [hpow n, HahnSeries.single_mul_single, mul_one]
  refine congrArg (fun g ↦ HahnSeries.single g (1 : ℚ)) ?_
  change toLex ((1 : ℤ), -(n : ℤ)) = toLex (((1 : ℤ), (0 : ℤ)) + ((0 : ℤ), -(n : ℤ)))
  simp

/-- The monomial `HahnSeries.single (toLex (0, -1)) 1` does not belong to the rank-$2$
lexicographic Hahn-series valuation ring `(HahnSeries.valuation (Lex (ℤ × ℤ)) ℚ).integer`. -/
theorem single_zero_neg_one_notMem_valuation_integer_lex_int :
    HahnSeries.single (toLex ((0 : ℤ), (-1 : ℤ))) (1 : ℚ) ∉
      (HahnSeries.valuation (Lex (ℤ × ℤ)) ℚ).integer := by
  rw [Valuation.mem_integer_iff, HahnSeries.valuation_single _ one_ne_zero,
    ← WithZero.exp_zero, WithZero.exp_le_exp, not_le]
  change toLex ((0 : ℤ), (0 : ℤ)) < toLex ((0 : ℤ), (1 : ℤ))
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, zero_lt_one⟩)

/-- Rank-$2$ lexicographic Hahn-series negative witness: the valuation subring
`(HahnSeries.valuation (Lex (ℤ × ℤ)) ℚ).integer` is not completely integrally closed. -/
theorem not_isCompletelyIntegrallyClosed_valuation_integer_lex_int :
    ¬ IsCompletelyIntegrallyClosed (HahnSeries.valuation (Lex (ℤ × ℤ)) ℚ).integer := by
  intro hcic
  obtain ⟨r, hr⟩ := isAlmostIntegral_single_zero_neg_one_lex_int.exists_eq_algebraMap
  exact single_zero_neg_one_notMem_valuation_integer_lex_int (hr ▸ r.2)

/-- The rank-$2$ lexicographic Hahn-series valuation subring
`(HahnSeries.valuation (Lex (ℤ × ℤ)) ℚ).integer` is not a field, since every field is a unique
factorization domain and hence completely integrally closed. -/
theorem not_isField_valuation_integer_lex_int :
    ¬ IsField (HahnSeries.valuation (Lex (ℤ × ℤ)) ℚ).integer := by
  intro h
  let _ := h.toField
  exact not_isCompletelyIntegrallyClosed_valuation_integer_lex_int inferInstance

/-- The canonical valuation-ring value group of `(HahnSeries.valuation (Lex (ℤ × ℤ)) ℚ).integer`
in `HahnSeries (Lex (ℤ × ℤ)) ℚ` is not multiplicatively archimedean. -/
theorem not_mulArchimedean_valueGroup_valuation_integer_lex_int :
    ¬ MulArchimedean
      (ValuationRing.ValueGroup (HahnSeries.valuation (Lex (ℤ × ℤ)) ℚ).integer
        (HahnSeries (Lex (ℤ × ℤ)) ℚ)) := by
  have := (Valuation.integer.integers (HahnSeries.valuation (Lex (ℤ × ℤ)) ℚ)).isFractionRing
  rw [← ValuationRing.isCompletelyIntegrallyClosed_iff_mulArchimedean]
  exact not_isCompletelyIntegrallyClosed_valuation_integer_lex_int

/-- Strict separation of Prüfer / valuation / integrally closed domains from completely integrally
closed domains: `V₂ := (HahnSeries.valuation (Lex (ℤ × ℤ)) ℚ).integer` is a nontrivial valuation
ring that is not a field (and hence a Prüfer domain and integrally closed), yet its value group is
not multiplicatively archimedean and $V_2$ is not completely integrally closed. -/
theorem isPruferDomain_and_not_isCompletelyIntegrallyClosed_valuation_integer_lex_int :
    Nontrivial (HahnSeries.valuation (Lex (ℤ × ℤ)) ℚ).integer ∧
      ValuationRing (HahnSeries.valuation (Lex (ℤ × ℤ)) ℚ).integer ∧
      ¬ IsField (HahnSeries.valuation (Lex (ℤ × ℤ)) ℚ).integer ∧
      IsPruferDomain (HahnSeries.valuation (Lex (ℤ × ℤ)) ℚ).integer ∧
      IsIntegrallyClosed (HahnSeries.valuation (Lex (ℤ × ℤ)) ℚ).integer ∧
      ¬ MulArchimedean
        (ValuationRing.ValueGroup (HahnSeries.valuation (Lex (ℤ × ℤ)) ℚ).integer
          (HahnSeries (Lex (ℤ × ℤ)) ℚ)) ∧
      ¬ MulArchimedean (MonoidHom.mrange (HahnSeries.valuation (Lex (ℤ × ℤ)) ℚ)) ∧
      ¬ IsCompletelyIntegrallyClosed (HahnSeries.valuation (Lex (ℤ × ℤ)) ℚ).integer :=
  ⟨inferInstance, inferInstance, not_isField_valuation_integer_lex_int, inferInstance,
    inferInstance, not_mulArchimedean_valueGroup_valuation_integer_lex_int,
    not_mulArchimedean_mrange_valuation_lex_int,
    not_isCompletelyIntegrallyClosed_valuation_integer_lex_int⟩

end HahnSeries

end ArchimedeanValuationAndHahnWitnesses
