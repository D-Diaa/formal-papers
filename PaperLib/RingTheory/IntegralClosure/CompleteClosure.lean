module

public import PaperLib.RingTheory.MultiplicativeIdeal.CompleteIntegralClosure
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Relative Complete Integral Closure, Formal Power Series, and Valuation Rank

Extending `IsCompletelyIntegrallyClosed` from
`PaperLib.RingTheory.MultiplicativeIdeal.CompleteIntegralClosure`, this module introduces
denominator-based relative complete integral closedness on `R`-algebras
(`IsCompletelyIntegrallyClosedIn`, which coincides with classical Bourbaki/Gilmer relative
complete integral closedness on localizations and overrings), establishes its equivalence with
`IsCompletelyIntegrallyClosed` over fraction rings, compares it with `IsIntegrallyClosedIn` along
localizations and over `Zsqrtd d` (`ℤ[√2]`), proves the domain divisibility characterization,
Archimedean principal-ideal intersection vanishing, subring/subalgebra intersection permanence,
arbitrary multivariate polynomial invariance, Krull's formal power series theorem (`R⟦X⟧`), and the
rank-one `List.TFAE` criterion characterizing completely integrally closed valuation domains
together with the rank-two Hahn valuation subring example.

## Main declarations

- `IsCompletelyIntegrallyClosedIn`, `isCompletelyIntegrallyClosedIn_iff`,
  `isCompletelyIntegrallyClosedIn_iff_completeIntegralClosure_eq_bot`,
  `Subring.isCompletelyIntegrallyClosedIn_iff`, `Subalgebra.isCompletelyIntegrallyClosedIn_iff`:
  relative complete integral closedness of `R` in an `R`-algebra `S`.
- `isCompletelyIntegrallyClosedIn_fractionRing_iff`,
  `IsCompletelyIntegrallyClosed.instIsCompletelyIntegrallyClosedInFractionRing`,
  `isCompletelyIntegrallyClosed_iff_isCompletelyIntegrallyClosedIn`: bridge between relative
  `IsCompletelyIntegrallyClosedIn` and absolute `IsCompletelyIntegrallyClosed`.
- `AlgHom.isCompletelyIntegrallyClosedIn`, `AlgEquiv.isCompletelyIntegrallyClosedIn`,
  `IsCompletelyIntegrallyClosedIn.self`,
  `IsCompletelyIntegrallyClosedIn.isIntegrallyClosedIn_of_isLocalization`: invariance under
  injective `R`-algebra maps, `R`-algebra equivalences, reflexivity, and localization comparison
  with `IsIntegrallyClosedIn`.
- `Zsqrtd.instIsCompletelyIntegrallyClosedInInt`, `Zsqrtd.isCompletelyIntegrallyClosedIn_int_two`,
  `Zsqrtd.not_isIntegrallyClosedIn_int`, `Zsqrtd.not_isIntegrallyClosedIn_int_two`: non-localization
  example showing that the common-denominator condition `IsCompletelyIntegrallyClosedIn` holds for
  `ℤ` in `Zsqrtd d` even though `IsIntegrallyClosedIn ℤ (Zsqrtd d)` fails.
- `isCompletelyIntegrallyClosed_iff_dvd`,
  `IsCompletelyIntegrallyClosed.dvd_of_forall_pow_dvd_mul_pow`,
  `IsCompletelyIntegrallyClosed.iInf_ideal_span_pow_eq_bot`,
  `IsCompletelyIntegrallyClosed.of_retract`: domain divisibility characterization, Archimedean
  principal-ideal intersection vanishing, and descent along ring retracts.
- `Subring.isCompletelyIntegrallyClosedIn_iInf_of_nonZeroDivisors`,
  `Subring.isCompletelyIntegrallyClosedIn_iInf`,
  `Subalgebra.isCompletelyIntegrallyClosedIn_iInf_of_nonZeroDivisors`,
  `Subalgebra.isCompletelyIntegrallyClosedIn_iInf`: intersection permanence for subrings and
  `R`-subalgebras.
- `MvPolynomial.isCompletelyIntegrallyClosed_iff`, `MvPolynomial.instIsCompletelyIntegrallyClosed`:
  arbitrary multivariate polynomial invariance over integral domains.
- `PowerSeries.isCompletelyIntegrallyClosed_iff`, `PowerSeries.instIsCompletelyIntegrallyClosed`,
  `PowerSeries.isCompletelyIntegrallyClosed_int`,
  `PowerSeries.isIntegrallyClosed_of_isCompletelyIntegrallyClosed`,
  `PowerSeries.isIntegrallyClosed_of_isNoetherianRing`: Krull's formal power series theorem and
  integral closedness of `R⟦X⟧`.
- `ValuationRing.isCompletelyIntegrallyClosed_iff_forall_exists_dvd_pow`,
  `ValuationRing.krullDimLE_one_iff_forall_exists_dvd_pow`,
  `ValuationRing.isCompletelyIntegrallyClosed_iff_krullDimLE_one`,
  `ValuationRing.isCompletelyIntegrallyClosed_tfae`: equivalence of complete integral closedness,
  Archimedean power divisibility, and `Ring.KrullDimLE 1` for valuation domains.
- `hahnRankTwoValuationSubring`, `hahnRankTwoValuationSubring_def`,
  `mem_hahnRankTwoValuationSubring_iff`, `isDomain_hahnRankTwoValuationSubring`,
  `valuationRing_hahnRankTwoValuationSubring`, `isIntegrallyClosed_hahnRankTwoValuationSubring`,
  `not_krullDimLE_one_hahnRankTwoValuationSubring`,
  `not_isCompletelyIntegrallyClosed_hahnRankTwoValuationSubring`,
  `not_isCompletelyIntegrallyClosedIn_hahnRankTwoValuationSubring`: rank-two Hahn valuation domain
  example inside `ℚ⟦Lex (ℤ × ℤ)⟧`.
-/

public section

open scoped nonZeroDivisors Polynomial PowerSeries HahnSeries

/-! ### Relative complete integral closedness -/

/-- A commutative ring `R` is *completely integrally closed in* an `R`-algebra `S` (in the
common-denominator sense of `IsAlmostIntegral`) if `algebraMap R S` is injective and every element
of `S` almost integral over `R` belongs to the range of `algebraMap R S`.

When `S` is a localization of `R` at a submonoid of non-zero-divisors (in particular, a total ring
of fractions), this agrees with the classical Bourbaki/Gilmer finite-submodule definition and
implies `IsIntegrallyClosedIn R S`. For general non-localization extensions such as `ℤ ↪ ℤ[√d]`,
common-denominator almost-integrality is strictly stronger than integrality. -/
class IsCompletelyIntegrallyClosedIn (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] :
    Prop where
  /-- Injectivity of the structure homomorphism `algebraMap R S`. -/
  algebraMap_injective : Function.Injective (algebraMap R S)
  /-- Every element of `S` almost integral over `R` lies in `Set.range (algebraMap R S)`. -/
  mem_range_of_isAlmostIntegral :
    ∀ ⦃s : S⦄, IsAlmostIntegral R s → s ∈ Set.range (algebraMap R S)

section Predicates

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- Unfolding characterization of `IsCompletelyIntegrallyClosedIn R S`. -/
theorem isCompletelyIntegrallyClosedIn_iff :
    IsCompletelyIntegrallyClosedIn R S ↔
      Function.Injective (algebraMap R S) ∧
        ∀ ⦃s : S⦄, IsAlmostIntegral R s → s ∈ Set.range (algebraMap R S) :=
  ⟨fun h ↦ ⟨h.algebraMap_injective, h.mem_range_of_isAlmostIntegral⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- `R` is completely integrally closed in `S` if and only if `algebraMap R S` is injective and the
complete integral closure `completeIntegralClosure R S` equals `⊥`. -/
theorem isCompletelyIntegrallyClosedIn_iff_completeIntegralClosure_eq_bot :
    IsCompletelyIntegrallyClosedIn R S ↔
      Function.Injective (algebraMap R S) ∧ completeIntegralClosure R S = ⊥ := by
  rw [isCompletelyIntegrallyClosedIn_iff, eq_bot_iff]
  refine and_congr_right' ⟨fun h s hs ↦ Algebra.mem_bot.mpr (h hs),
    fun h s hs ↦ Algebra.mem_bot.mp (h hs)⟩

namespace IsCompletelyIntegrallyClosedIn

/-- In an ambient algebra `S` in which `R` is completely integrally closed, every element almost
integral over `R` lies in the image of `algebraMap R S`. -/
theorem exists_algebraMap_eq_of_isAlmostIntegral [IsCompletelyIntegrallyClosedIn R S] {s : S}
    (hs : IsAlmostIntegral R s) : ∃ r : R, algebraMap R S r = s :=
  IsCompletelyIntegrallyClosedIn.mem_range_of_isAlmostIntegral hs

/-- When `R` is completely integrally closed in `S`, an element of `S` is almost integral over `R`
if and only if it belongs to `Set.range (algebraMap R S)`. -/
theorem isAlmostIntegral_iff [IsCompletelyIntegrallyClosedIn R S] {s : S} :
    IsAlmostIntegral R s ↔ s ∈ Set.range (algebraMap R S) :=
  ⟨fun hs ↦ IsCompletelyIntegrallyClosedIn.mem_range_of_isAlmostIntegral hs,
    fun ⟨r, hr⟩ ↦ hr ▸ (completeIntegralClosure R S).algebraMap_mem r⟩

/-- When `R` is completely integrally closed in `S`, `completeIntegralClosure R S` equals `⊥`. -/
@[simp]
theorem completeIntegralClosure_eq_bot [IsCompletelyIntegrallyClosedIn R S] :
    completeIntegralClosure R S = ⊥ :=
  (isCompletelyIntegrallyClosedIn_iff_completeIntegralClosure_eq_bot.mp ‹_›).2

end IsCompletelyIntegrallyClosedIn

/-- A subring-like object `A` of `S` is completely integrally closed in `S` if and only if every
element of `S` almost integral over `A` belongs to `A`. -/
protected theorem Subring.isCompletelyIntegrallyClosedIn_iff {C : Type*} [SetLike C S]
    [SubringClass C S] {A : C} :
    IsCompletelyIntegrallyClosedIn A S ↔ ∀ ⦃s : S⦄, IsAlmostIntegral A s → s ∈ A := by
  rw [isCompletelyIntegrallyClosedIn_iff, and_iff_right (FaithfulSMul.algebraMap_injective A S)]
  refine forall_congr' fun s ↦ imp_congr_right fun _ ↦ ?_
  change s ∈ Set.range Subtype.val ↔ s ∈ A
  rw [Subtype.range_val, SetLike.mem_coe]

/-- An `R`-subalgebra `A` of `S` is completely integrally closed in `S` if and only if every element
of `S` almost integral over `A` belongs to `A`. -/
protected theorem Subalgebra.isCompletelyIntegrallyClosedIn_iff {A : Subalgebra R S} :
    IsCompletelyIntegrallyClosedIn A S ↔ ∀ ⦃s : S⦄, IsAlmostIntegral A s → s ∈ A :=
  Subring.isCompletelyIntegrallyClosedIn_iff

end Predicates

/-! ### Invariance, localization hierarchy, and non-localization behavior -/

section Hierarchy

variable {R : Type*} [CommRing R]

section AmbientTransfer

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

private lemma isAlmostIntegral_algHom_iff (f : A →ₐ[R] B) (hf : Function.Injective f) {a : A} :
    IsAlmostIntegral R (f a) ↔ IsAlmostIntegral R a := by
  refine ⟨fun ⟨r, hr, hrn⟩ ↦ ⟨r, hr, fun n ↦ ?_⟩, fun ⟨r, hr, hrn⟩ ↦ ⟨r, hr, fun n ↦ ?_⟩⟩
  · obtain ⟨y, hy⟩ := hrn n
    exact ⟨y, hf (by rw [AlgHom.commutes, hy, map_smul, map_pow])⟩
  · obtain ⟨y, hy⟩ := hrn n
    exact ⟨y, by rw [← AlgHom.commutes f, hy, map_smul, map_pow]⟩

/-- Relative complete integral closedness descends along injective `R`-algebra homomorphisms. -/
theorem AlgHom.isCompletelyIntegrallyClosedIn (f : A →ₐ[R] B) (hf : Function.Injective f)
    (hB : IsCompletelyIntegrallyClosedIn R B) : IsCompletelyIntegrallyClosedIn R A := by
  refine ⟨Function.Injective.of_comp (f := f) ?_, fun s hs ↦ ?_⟩
  · convert hB.algebraMap_injective
    ext r
    exact f.commutes r
  · obtain ⟨r, hr⟩ := hB.mem_range_of_isAlmostIntegral ((isAlmostIntegral_algHom_iff f hf).mpr hs)
    exact ⟨r, hf (by rw [f.commutes, hr])⟩

/-- Relative complete integral closedness is invariant under `R`-algebra isomorphisms of the ambient
algebra. -/
theorem AlgEquiv.isCompletelyIntegrallyClosedIn (e : A ≃ₐ[R] B) :
    IsCompletelyIntegrallyClosedIn R A ↔ IsCompletelyIntegrallyClosedIn R B :=
  ⟨AlgHom.isCompletelyIntegrallyClosedIn e.symm.toAlgHom e.symm.injective,
    AlgHom.isCompletelyIntegrallyClosedIn e.toAlgHom e.injective⟩

end AmbientTransfer

section FractionModel

/-- `R` is completely integrally closed in `FractionRing R` if and only if
`IsCompletelyIntegrallyClosed R`. -/
theorem isCompletelyIntegrallyClosedIn_fractionRing_iff :
    IsCompletelyIntegrallyClosedIn R (FractionRing R) ↔ IsCompletelyIntegrallyClosed R := by
  rw [isCompletelyIntegrallyClosedIn_iff_completeIntegralClosure_eq_bot,
    isCompletelyIntegrallyClosed_def,
    and_iff_right (IsFractionRing.injective R (FractionRing R))]

namespace IsCompletelyIntegrallyClosed

/-- Every completely integrally closed commutative ring is completely integrally closed in
`FractionRing R`. -/
instance (priority := 100) instIsCompletelyIntegrallyClosedInFractionRing
    [IsCompletelyIntegrallyClosed R] : IsCompletelyIntegrallyClosedIn R (FractionRing R) :=
  isCompletelyIntegrallyClosedIn_fractionRing_iff.mpr ‹_›

end IsCompletelyIntegrallyClosed

variable (K : Type*) [CommRing K] [Algebra R K] [IsFractionRing R K]

/-- `R` is completely integrally closed if and only if it is completely integrally closed in any
total ring of fractions `K` (`IsFractionRing R K`). -/
theorem isCompletelyIntegrallyClosed_iff_isCompletelyIntegrallyClosedIn :
    IsCompletelyIntegrallyClosed R ↔ IsCompletelyIntegrallyClosedIn R K := by
  rw [← isCompletelyIntegrallyClosedIn_fractionRing_iff]
  exact (IsLocalization.algEquiv R⁰ (FractionRing R) K).isCompletelyIntegrallyClosedIn

end FractionModel

namespace IsCompletelyIntegrallyClosedIn

/-- Every commutative ring is completely integrally closed in itself. -/
instance self :
    IsCompletelyIntegrallyClosedIn R R where
  algebraMap_injective := Function.injective_id
  mem_range_of_isAlmostIntegral s _ := ⟨s, rfl⟩

end IsCompletelyIntegrallyClosedIn

/-- If `S` is a localization of `R` at a submonoid `M ≤ nonZeroDivisors R` and `R` is completely
integrally closed in `S`, then `R` is integrally closed in `S`. -/
theorem IsCompletelyIntegrallyClosedIn.isIntegrallyClosedIn_of_isLocalization
    {S : Type*} [CommRing S] [Algebra R S] (M : Submonoid R) (hM : M ≤ R⁰) [IsLocalization M S]
    [hRS : IsCompletelyIntegrallyClosedIn R S] : IsIntegrallyClosedIn R S :=
  isIntegrallyClosedIn_iff.mpr
    ⟨hRS.algebraMap_injective,
      fun hx ↦ hRS.mem_range_of_isAlmostIntegral (hx.isAlmostIntegral_of_isLocalization M hM)⟩

end Hierarchy

namespace Zsqrtd

/-- For every integer `d : ℤ`, `ℤ` satisfies the common-denominator condition
`IsCompletelyIntegrallyClosedIn ℤ (Zsqrtd d)`, because no nonzero integer `r` satisfies
`r • x ∈ ℤ` when `x.im ≠ 0`. -/
instance instIsCompletelyIntegrallyClosedInInt (d : ℤ) :
    IsCompletelyIntegrallyClosedIn ℤ (Zsqrtd d) where
  algebraMap_injective a b hab := by simpa using congr(($hab).re)
  mem_range_of_isAlmostIntegral := by
    rintro x ⟨r, hr, hrn⟩
    obtain ⟨m, hm⟩ := hrn 1
    have him : r * x.im = 0 := by simpa [Algebra.smul_def, mul_comm] using congr(($hm).im).symm
    have hxim : x.im = 0 :=
      (mul_eq_zero.mp him).resolve_left (mem_nonZeroDivisors_iff_ne_zero.mp hr)
    exact ⟨x.re, by ext <;> simp [hxim]⟩

/-- The ring `ℤ` is completely integrally closed in `Zsqrtd 2` (`ℤ[√2]`). -/
theorem isCompletelyIntegrallyClosedIn_int_two : IsCompletelyIntegrallyClosedIn ℤ (Zsqrtd 2) :=
  inferInstance

/-- For every integer `d : ℤ`, `ℤ` is not integrally closed in `Zsqrtd d` because `sqrtd` satisfies
`X ^ 2 - d = 0` and has `im = 1 ≠ 0`. -/
theorem not_isIntegrallyClosedIn_int (d : ℤ) : ¬ IsIntegrallyClosedIn ℤ (Zsqrtd d) := by
  intro h
  have hint : IsIntegral ℤ (sqrtd : Zsqrtd d) := by
    refine ⟨(Polynomial.X ^ 2 - Polynomial.C d : ℤ[X]),
      Polynomial.monic_X_pow_sub_C d two_ne_zero, ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    simp [sq, dmuld]
  obtain ⟨n, hn⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral hint
  simpa using congr(($hn).im)

/-- The ring `ℤ` is not integrally closed in `Zsqrtd 2` (`ℤ[√2]`). -/
theorem not_isIntegrallyClosedIn_int_two : ¬ IsIntegrallyClosedIn ℤ (Zsqrtd 2) :=
  not_isIntegrallyClosedIn_int 2

end Zsqrtd

/-! ### Archimedean divisibility, intersections, and multivariate polynomial rings -/

section ArchimedeanDomain

variable {R : Type*} [CommRing R] [IsDomain R]

/-- An integral domain `R` is completely integrally closed if and only if for all `a, b, c : R` with
`c ≠ 0`, `a ^ n ∣ c * b ^ n` for all `n : ℕ` implies `a ∣ b`. -/
theorem isCompletelyIntegrallyClosed_iff_dvd :
    IsCompletelyIntegrallyClosed R ↔
      ∀ ⦃a b c : R⦄, c ≠ 0 → (∀ n : ℕ, a ^ n ∣ c * b ^ n) → a ∣ b := by
  let K := FractionRing R
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  rw [isCompletelyIntegrallyClosed_iff K]
  refine ⟨fun hR a b c hc hdvd ↦ ?_, fun hdvd s hs ↦ ?_⟩
  · by_cases ha : a = 0
    · subst ha
      obtain ⟨d, hd⟩ := hdvd 1
      have hcb : c * b = 0 := by simpa using hd
      exact (mul_eq_zero.mp hcb).resolve_left hc ▸ dvd_zero (0 : R)
    · have haK : algebraMap R K a ≠ 0 := (map_ne_zero_iff (algebraMap R K) hinj).mpr ha
      have hs : IsAlmostIntegral R (algebraMap R K b / algebraMap R K a) := by
        refine ⟨c, mem_nonZeroDivisors_iff_ne_zero.mpr hc, fun n ↦ ?_⟩
        obtain ⟨d, hd⟩ := hdvd n
        refine ⟨d, ?_⟩
        rw [Algebra.smul_def, div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero n haK),
          ← map_pow, ← map_mul, ← map_pow, ← map_mul, mul_comm (d : R), hd]
      obtain ⟨r, hr⟩ := hR _ hs
      exact ⟨r, hinj (by rw [map_mul, hr, mul_div_cancel₀ _ haK])⟩
  · obtain ⟨b, a, ha, rfl⟩ := IsFractionRing.div_surjective (A := R) s
    have haK : algebraMap R K a ≠ 0 :=
      (map_ne_zero_iff (algebraMap R K) hinj).mpr (mem_nonZeroDivisors_iff_ne_zero.mp ha)
    obtain ⟨c, hc, hcn⟩ := hs
    have hc0 : c ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hc
    have hdvd' : ∀ n : ℕ, a ^ n ∣ c * b ^ n := fun n ↦ by
      obtain ⟨d, hd⟩ := hcn n
      rw [Algebra.smul_def, div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero n haK)] at hd
      exact ⟨d, hinj (by simpa [mul_comm] using hd.symm)⟩
    obtain ⟨q, rfl⟩ := hdvd hc0 hdvd'
    exact ⟨q, by rw [map_mul, mul_div_cancel_left₀ _ haK]⟩

/-- In a completely integrally closed integral domain `R`, if `c ≠ 0` and `a ^ n ∣ c * b ^ n` for
every `n : ℕ`, then `a ∣ b`. -/
theorem IsCompletelyIntegrallyClosed.dvd_of_forall_pow_dvd_mul_pow
    [IsCompletelyIntegrallyClosed R] {a b c : R} (hc : c ≠ 0)
    (h : ∀ n : ℕ, a ^ n ∣ c * b ^ n) : a ∣ b :=
  isCompletelyIntegrallyClosed_iff_dvd.mp ‹_› hc h

/-- Archimedean intersection property: in a completely integrally closed integral domain `R`, for
every non-unit `a : R`, the intersection `⨅ n : ℕ, Ideal.span {a ^ n}` equals `⊥`. -/
theorem IsCompletelyIntegrallyClosed.iInf_ideal_span_pow_eq_bot
    [IsCompletelyIntegrallyClosed R] {a : R} (ha : ¬ IsUnit a) :
    (⨅ n : ℕ, Ideal.span {a ^ n}) = (⊥ : Ideal R) := by
  rw [eq_bot_iff]
  intro x hx
  rw [Ideal.mem_bot]
  by_contra hx0
  have hdvd : ∀ n : ℕ, a ^ n ∣ x * 1 ^ n := fun n ↦ by
    simpa [Ideal.mem_span_singleton] using (Ideal.mem_iInf.mp hx) n
  exact ha (isUnit_of_dvd_one
    (IsCompletelyIntegrallyClosed.dvd_of_forall_pow_dvd_mul_pow hx0 hdvd))

/-- If an integral domain `R` embeds as a ring retract (`∀ r, p (i r) = r`) into a completely
integrally closed integral domain `S`, then `R` is completely integrally closed. -/
theorem IsCompletelyIntegrallyClosed.of_retract {S : Type*} [CommRing S] [IsDomain S]
    [IsCompletelyIntegrallyClosed S] (i : R →+* S) (p : S →+* R) (hpi : ∀ r : R, p (i r) = r) :
    IsCompletelyIntegrallyClosed R := by
  rw [isCompletelyIntegrallyClosed_iff_dvd]
  intro a b c hc hdvd
  have hic : i c ≠ 0 := fun h0 ↦ hc (by simpa [hpi] using congr(p $h0))
  have hdvdS : ∀ n : ℕ, (i a) ^ n ∣ i c * (i b) ^ n := fun n ↦ by
    obtain ⟨d, hd⟩ := hdvd n
    exact ⟨i d, by rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, hd]⟩
  obtain ⟨q, hq⟩ := IsCompletelyIntegrallyClosed.dvd_of_forall_pow_dvd_mul_pow hic hdvdS
  exact ⟨p q, by simpa [hpi] using congr(p $hq)⟩

end ArchimedeanDomain

section Intersections

/-- An intersection `⨅ i, A i` of subrings of a commutative ring `S`, each completely integrally
closed in `S`, is completely integrally closed in `S` whenever every non-zero-divisor of `⨅ i, A i`
remains a non-zero-divisor in each `A i`. -/
theorem Subring.isCompletelyIntegrallyClosedIn_iInf_of_nonZeroDivisors
    {S : Type*} [CommRing S] {ι : Sort*} (A : ι → Subring S)
    (hA : ∀ i, IsCompletelyIntegrallyClosedIn (A i) S)
    (hreg : ∀ (i : ι) ⦃r : ↥(⨅ j, A j)⦄,
      r ∈ (↥(⨅ j, A j))⁰ → Subring.inclusion (iInf_le A i) r ∈ (A i)⁰) :
    IsCompletelyIntegrallyClosedIn ↥(⨅ i, A i) S := by
  rw [Subring.isCompletelyIntegrallyClosedIn_iff]
  rintro s ⟨r, hr, hrn⟩
  rw [Subring.mem_iInf]
  exact fun i ↦ (Subring.isCompletelyIntegrallyClosedIn_iff.mp (hA i))
    ⟨Subring.inclusion (iInf_le A i) r, hreg i hr, fun n ↦
      let ⟨y, hy⟩ := hrn n; ⟨Subring.inclusion (iInf_le A i) y, hy⟩⟩

/-- Over an integral domain `S`, any intersection `⨅ i, A i` of subrings completely integrally
closed in `S` is completely integrally closed in `S`. -/
theorem Subring.isCompletelyIntegrallyClosedIn_iInf
    {S : Type*} [CommRing S] [IsDomain S] {ι : Sort*} (A : ι → Subring S)
    (hA : ∀ i, IsCompletelyIntegrallyClosedIn (A i) S) :
    IsCompletelyIntegrallyClosedIn ↥(⨅ i, A i) S := by
  refine Subring.isCompletelyIntegrallyClosedIn_iInf_of_nonZeroDivisors A hA fun _ r hr ↦ ?_
  have hr0 : (r : S) ≠ 0 := Subtype.coe_ne_coe.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hr)
  exact mem_nonZeroDivisors_iff_ne_zero.mpr (Subtype.coe_ne_coe.mp hr0)

/-- An intersection `⨅ i, A i` of `R`-subalgebras of a commutative ring `S`, each completely
integrally closed in `S`, is completely integrally closed in `S` whenever every non-zero-divisor of
`⨅ i, A i` remains a non-zero-divisor in each `A i`. -/
theorem Subalgebra.isCompletelyIntegrallyClosedIn_iInf_of_nonZeroDivisors
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {ι : Sort*} (A : ι → Subalgebra R S)
    (hA : ∀ i, IsCompletelyIntegrallyClosedIn (A i) S)
    (hreg : ∀ (i : ι) ⦃r : ↥(⨅ j, A j)⦄,
      r ∈ (↥(⨅ j, A j))⁰ → Subalgebra.inclusion (iInf_le A i) r ∈ (A i)⁰) :
    IsCompletelyIntegrallyClosedIn ↥(⨅ i, A i) S := by
  rw [Subalgebra.isCompletelyIntegrallyClosedIn_iff]
  rintro s ⟨r, hr, hrn⟩
  rw [Algebra.mem_iInf]
  exact fun i ↦ (Subalgebra.isCompletelyIntegrallyClosedIn_iff.mp (hA i))
    ⟨Subalgebra.inclusion (iInf_le A i) r, hreg i hr, fun n ↦
      let ⟨y, hy⟩ := hrn n; ⟨Subalgebra.inclusion (iInf_le A i) y, hy⟩⟩

/-- Over an integral domain `S`, any intersection `⨅ i, A i` of `R`-subalgebras completely
integrally closed in `S` is completely integrally closed in `S`. -/
theorem Subalgebra.isCompletelyIntegrallyClosedIn_iInf
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [IsDomain S] {ι : Sort*}
    (A : ι → Subalgebra R S) (hA : ∀ i, IsCompletelyIntegrallyClosedIn (A i) S) :
    IsCompletelyIntegrallyClosedIn ↥(⨅ i, A i) S := by
  refine Subalgebra.isCompletelyIntegrallyClosedIn_iInf_of_nonZeroDivisors A hA fun _ r hr ↦ ?_
  have hr0 : (r : S) ≠ 0 := Subtype.coe_ne_coe.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hr)
  exact mem_nonZeroDivisors_iff_ne_zero.mpr (Subtype.coe_ne_coe.mp hr0)

end Intersections

section PolynomialRings

variable {R : Type*} [CommRing R] [IsDomain R]

private lemma mvPolynomial_isCompletelyIntegrallyClosed_of_finite (σ : Type*) [Finite σ]
    [IsCompletelyIntegrallyClosed R] : IsCompletelyIntegrallyClosed (MvPolynomial σ R) := by
  induction σ using Finite.induction_empty_option with
  | of_equiv e IH =>
    exact (MvPolynomial.renameEquiv R e).toRingEquiv.isCompletelyIntegrallyClosed_iff.mp IH
  | h_empty =>
    exact (MvPolynomial.isEmptyAlgEquiv R PEmpty).toRingEquiv.isCompletelyIntegrallyClosed_iff.mpr
      inferInstance
  | h_option IH =>
    exact (MvPolynomial.optionEquivLeft R _).toRingEquiv.isCompletelyIntegrallyClosed_iff.mpr
      (Polynomial.isCompletelyIntegrallyClosed_iff.mpr IH)

/-- Over an integral domain `R` and any variable index type `σ`, the multivariate polynomial ring
`MvPolynomial σ R` is completely integrally closed if and only if `R` is completely integrally
closed. -/
theorem MvPolynomial.isCompletelyIntegrallyClosed_iff {σ : Type*} :
    IsCompletelyIntegrallyClosed (MvPolynomial σ R) ↔ IsCompletelyIntegrallyClosed R := by
  refine ⟨fun _ ↦ IsCompletelyIntegrallyClosed.of_retract
    MvPolynomial.C MvPolynomial.constantCoeff (MvPolynomial.constantCoeff_C σ), fun _ ↦ ?_⟩
  rw [isCompletelyIntegrallyClosed_iff_dvd]
  intro g f h hh hdvd
  classical
  let F : Finset σ := g.vars ∪ f.vars ∪ h.vars
  obtain ⟨g₀, hg₀⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range g (Subtype.val : F → σ)
    Subtype.val_injective fun x hx ↦
      ⟨⟨x, Finset.mem_union_left _ (Finset.mem_union_left _ hx)⟩, rfl⟩
  obtain ⟨f₀, hf₀⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range f (Subtype.val : F → σ)
    Subtype.val_injective fun x hx ↦
      ⟨⟨x, Finset.mem_union_left _ (Finset.mem_union_right _ hx)⟩, rfl⟩
  obtain ⟨h₀, hh₀⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range h (Subtype.val : F → σ)
    Subtype.val_injective fun x hx ↦ ⟨⟨x, Finset.mem_union_right _ hx⟩, rfl⟩
  let π : MvPolynomial σ R →ₐ[R] MvPolynomial F R :=
    MvPolynomial.aeval fun s ↦ if hs : s ∈ F then MvPolynomial.X ⟨s, hs⟩ else 0
  have hπ : ∀ p : MvPolynomial F R, π (MvPolynomial.rename Subtype.val p) = p := fun p ↦ by
    rw [MvPolynomial.aeval_rename]
    have hfun : ((fun s ↦ if hs : s ∈ F then MvPolynomial.X ⟨s, hs⟩ else 0) ∘ Subtype.val) =
        (MvPolynomial.X : F → MvPolynomial F R) := by
      funext x
      dsimp only [Function.comp_apply]
      split_ifs with hx
      · rfl
      · exact absurd x.2 hx
    rw [hfun, MvPolynomial.aeval_X_left_apply]
  have hh₀_ne : h₀ ≠ 0 := fun h0 ↦ hh (by rw [← hh₀, h0, map_zero])
  have hdvd₀ : ∀ n : ℕ, g₀ ^ n ∣ h₀ * f₀ ^ n := fun n ↦ by
    obtain ⟨w, hw⟩ := hdvd n
    exact ⟨π w, by simpa [map_mul, map_pow, ← hg₀, ← hf₀, ← hh₀, hπ] using congr(π $hw)⟩
  have hF_cic : IsCompletelyIntegrallyClosed (MvPolynomial F R) :=
    mvPolynomial_isCompletelyIntegrallyClosed_of_finite F
  obtain ⟨q₀, hq₀⟩ := IsCompletelyIntegrallyClosed.dvd_of_forall_pow_dvd_mul_pow hh₀_ne hdvd₀
  exact ⟨MvPolynomial.rename Subtype.val q₀, by rw [← hf₀, ← hg₀, hq₀, map_mul]⟩

namespace MvPolynomial

/-- Over a completely integrally closed integral domain `R`, the multivariate polynomial ring
`MvPolynomial σ R` in arbitrarily many variables is completely integrally closed. -/
instance instIsCompletelyIntegrallyClosed {σ : Type*}
    [IsCompletelyIntegrallyClosed R] : IsCompletelyIntegrallyClosed (MvPolynomial σ R) :=
  MvPolynomial.isCompletelyIntegrallyClosed_iff.mpr ‹_›

end MvPolynomial

end PolynomialRings

/-! ### Krull's formal power series theorem -/

namespace PowerSeries

section Krull

variable {R : Type*} [CommRing R] [IsDomain R]

private lemma coeff_pow_of_coeff_eq_zero_of_lt {S : Type*} [CommSemiring S] {ψ : S⟦X⟧} {m : ℕ}
    (hψ : ∀ j < m, coeff j ψ = 0) (n : ℕ) :
    (∀ j < n * m, coeff j (ψ ^ n) = 0) ∧ coeff (n * m) (ψ ^ n) = (coeff m ψ) ^ n := by
  induction n with
  | zero => simp
  | succ n IH =>
    obtain ⟨IH_lt, IH_eq⟩ := IH
    rw [Nat.succ_mul, pow_succ]
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · rw [coeff_mul]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      have hab_eq : ab.1 + ab.2 = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      by_cases ha : ab.1 < n * m
      · rw [IH_lt ab.1 ha, zero_mul]
      · rw [hψ ab.2 (by omega), mul_zero]
    · rw [coeff_mul, Finset.sum_eq_single (n * m, m)]
      · rw [IH_eq, pow_succ]
      · intro ab hab hne
        have hab_eq : ab.1 + ab.2 = n * m + m := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        by_cases ha : ab.1 < n * m
        · rw [IH_lt ab.1 ha, zero_mul]
        · rcases lt_or_eq_of_le (Nat.not_lt.mp ha) with hgt | heq
          · rw [hψ ab.2 (by omega), mul_zero]
          · exact absurd (Prod.ext heq.symm (by omega)) hne
      · intro hnot
        exact absurd (by simp) hnot

private lemma mem_map_range {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) {p : T⟦X⟧} :
    p ∈ (map f).range ↔ ∀ n : ℕ, coeff n p ∈ f.range := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨q, rfl⟩ n
    exact ⟨coeff n q, by rw [coeff_map]⟩
  · refine ⟨mk fun n ↦ (h n).choose, PowerSeries.ext fun n ↦ ?_⟩
    simp [(h n).choose_spec]

/-- **Krull's Formal Power Series Theorem**: for an integral domain `R`, the formal power series
ring `R⟦X⟧` is completely integrally closed if and only if `R` is completely integrally closed. -/
theorem isCompletelyIntegrallyClosed_iff :
    IsCompletelyIntegrallyClosed R⟦X⟧ ↔ IsCompletelyIntegrallyClosed R := by
  refine ⟨fun _ ↦ IsCompletelyIntegrallyClosed.of_retract C constantCoeff constantCoeff_C,
    fun hR ↦ ?_⟩
  rw [isCompletelyIntegrallyClosed_iff_dvd]
  intro g f h hh hdvd
  by_cases hg : g = 0
  · subst hg
    obtain ⟨w, hw⟩ := hdvd 1
    obtain rfl := (mul_eq_zero.mp (by simpa using hw : h * f = 0)).resolve_left hh
    exact dvd_zero (0 : R⟦X⟧)
  · let K := FractionRing R
    let ι : R →+* K := algebraMap R K
    have hinjR : Function.Injective ι := IsFractionRing.injective R K
    have hinj : Function.Injective (map ι) := fun p q hpq ↦
      PowerSeries.ext fun k ↦ hinjR (by simpa using congr(coeff k $hpq))
    have hgK : map ι g ≠ 0 := (map_ne_zero_iff (map ι) hinj).mpr hg
    have hhK : map ι h ≠ 0 := (map_ne_zero_iff (map ι) hinj).mpr hh
    have hKX : IsCompletelyIntegrallyClosed K⟦X⟧ :=
      isCompletelyIntegrallyClosed_iff_isIntegrallyClosed.mpr inferInstance
    have hdvdK : ∀ n : ℕ, (map ι g) ^ n ∣ map ι h * (map ι f) ^ n := fun n ↦ by
      obtain ⟨w, hw⟩ := hdvd n
      exact ⟨map ι w, by rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, hw]⟩
    obtain ⟨φ, hφ⟩ := IsCompletelyIntegrallyClosed.dvd_of_forall_pow_dvd_mul_pow hhK hdvdK
    have hmem_pow : ∀ n : ℕ, map ι h * φ ^ n ∈ (map ι).range := fun n ↦ by
      obtain ⟨w, hw⟩ := hdvd n
      refine ⟨w, mul_left_cancel₀ (pow_ne_zero n hgK) ?_⟩
      calc
        (map ι g) ^ n * map ι w = map ι (h * f ^ n) := by rw [← map_pow, ← map_mul, hw]
        _ = map ι h * (map ι g * φ) ^ n := by rw [map_mul, map_pow, hφ]
        _ = (map ι g) ^ n * (map ι h * φ ^ n) := by rw [mul_pow]; ring
    classical
    have hex : ∃ k : ℕ, coeff k h ≠ 0 := by
      by_contra hall; push Not at hall; exact hh (PowerSeries.ext hall)
    let m₀ : ℕ := Nat.find hex
    have hm₀_ne : coeff m₀ h ≠ 0 := Nat.find_spec hex
    have hm₀_min : ∀ i < m₀, coeff i h = 0 := fun i hi ↦ not_not.mp (Nat.find_min hex hi)
    have hcoeff_mem : ∀ m : ℕ, coeff m φ ∈ ι.range := fun m ↦ by
      induction m using Nat.strong_induction_on with
      | ind m IH =>
        let p₀ : R⟦X⟧ := mk fun j ↦ if hj : j < m then (IH j hj).choose else 0
        let p : K⟦X⟧ := map ι p₀
        let ψ : K⟦X⟧ := φ - p
        have hp_mem : p ∈ (map ι).range := ⟨p₀, rfl⟩
        have hψ_lt : ∀ j < m, coeff j ψ = 0 := fun j hj ↦ by
          simp [ψ, p, p₀, hj, (IH j hj).choose_spec]
        have hψ_eq : coeff m ψ = coeff m φ := by simp [ψ, p, p₀]
        have hψ_pow_mem : ∀ n : ℕ, map ι h * ψ ^ n ∈ (map ι).range := fun n ↦ by
          have hexp : map ι h * ψ ^ n =
              ∑ k ∈ Finset.range (n + 1),
                (n.choose k : K⟦X⟧) * ((-p) ^ (n - k) * (map ι h * φ ^ k)) := by
            rw [show ψ = φ + -p from sub_eq_add_neg φ p, add_pow, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hexp]
          refine (map ι).range.sum_mem fun k _ ↦
            (map ι).range.mul_mem ⟨n.choose k, map_natCast (map ι) _⟩ ?_
          exact (map ι).range.mul_mem
            ((map ι).range.pow_mem ((map ι).range.neg_mem hp_mem) _) (hmem_pow k)
        have hai : IsAlmostIntegral R (coeff m φ) := by
          refine ⟨coeff m₀ h, mem_nonZeroDivisors_iff_ne_zero.mpr hm₀_ne, fun n ↦ ?_⟩
          obtain ⟨hψn_lt, hψn_eq⟩ := coeff_pow_of_coeff_eq_zero_of_lt hψ_lt n
          have hprod : coeff (m₀ + n * m) (map ι h * ψ ^ n) =
              coeff m₀ h • (coeff m φ) ^ n := by
            rw [coeff_mul, Finset.sum_eq_single (m₀, n * m)]
            · rw [coeff_map, hψn_eq, hψ_eq, Algebra.smul_def]
            · intro ab hab hne
              have hab_eq : ab.1 + ab.2 = m₀ + n * m :=
                Finset.HasAntidiagonal.mem_antidiagonal.mp hab
              by_cases ha : ab.1 < m₀
              · rw [coeff_map, hm₀_min ab.1 ha, map_zero, zero_mul]
              · rcases lt_or_eq_of_le (Nat.not_lt.mp ha) with hgt | heq
                · rw [hψn_lt ab.2 (by omega), mul_zero]
                · exact absurd (Prod.ext heq.symm (by omega)) hne
            · intro hnot
              exact absurd (by simp) hnot
          exact hprod ▸ (mem_map_range ι).mp (hψ_pow_mem n) (m₀ + n * m)
        exact (_root_.isCompletelyIntegrallyClosed_iff K).mp hR _ hai
    obtain ⟨q, hq⟩ := (mem_map_range ι).mpr hcoeff_mem
    exact ⟨q, hinj (by rw [map_mul, hq, hφ])⟩

/-- Over a completely integrally closed integral domain `R`, the formal power series ring `R⟦X⟧` is
completely integrally closed. -/
instance instIsCompletelyIntegrallyClosed [IsCompletelyIntegrallyClosed R] :
    IsCompletelyIntegrallyClosed R⟦X⟧ :=
  isCompletelyIntegrallyClosed_iff.mpr ‹_›

/-- The formal power series ring `ℤ⟦X⟧` is completely integrally closed. -/
theorem isCompletelyIntegrallyClosed_int : IsCompletelyIntegrallyClosed ℤ⟦X⟧ :=
  inferInstance

/-- If `R` is a completely integrally closed integral domain, then `R⟦X⟧` is integrally closed. -/
theorem isIntegrallyClosed_of_isCompletelyIntegrallyClosed [IsCompletelyIntegrallyClosed R] :
    IsIntegrallyClosed R⟦X⟧ :=
  inferInstance

/-- If `R` is a Noetherian integrally closed integral domain, then `R⟦X⟧` is integrally closed. -/
theorem isIntegrallyClosed_of_isNoetherianRing [IsNoetherianRing R] [IsIntegrallyClosed R] :
    IsIntegrallyClosed R⟦X⟧ := by
  have : IsCompletelyIntegrallyClosed R :=
    isCompletelyIntegrallyClosed_iff_isIntegrallyClosed.mpr ‹_›
  exact isIntegrallyClosed_of_isCompletelyIntegrallyClosed

end Krull

end PowerSeries

/-! ### Valuation rank-one criterion and the rank-two Hahn valuation example -/

namespace ValuationRing

section RankOne

variable {V : Type*} [CommRing V] [IsDomain V] [ValuationRing V]

/-- A valuation domain `V` is completely integrally closed if and only if for every non-unit `a : V`
and every nonzero `b : V`, there exists `n : ℕ` with `b ∣ a ^ n`. -/
theorem isCompletelyIntegrallyClosed_iff_forall_exists_dvd_pow :
    IsCompletelyIntegrallyClosed V ↔
      ∀ a b : V, ¬ IsUnit a → b ≠ 0 → ∃ n : ℕ, b ∣ a ^ n := by
  refine ⟨fun _ a b ha hb ↦ ?_, fun harch ↦ ?_⟩
  · by_contra hno
    push Not at hno
    have hmem : b ∈ ⨅ n : ℕ, Ideal.span {a ^ n} := Ideal.mem_iInf.mpr fun n ↦
      Ideal.mem_span_singleton.mpr ((ValuationRing.dvd_total b (a ^ n)).resolve_left (hno n))
    rw [IsCompletelyIntegrallyClosed.iInf_ideal_span_pow_eq_bot ha, Ideal.mem_bot] at hmem
    exact hb hmem
  · rw [isCompletelyIntegrallyClosed_iff_dvd]
    intro y x c hc hdvd
    by_cases hy : y = 0
    · subst hy
      obtain ⟨d, hd⟩ := hdvd 1
      obtain rfl := (mul_eq_zero.mp (by simpa using hd : c * x = 0)).resolve_left hc
      exact dvd_zero (0 : V)
    · by_contra hnyx
      have hx : x ≠ 0 := fun hx0 ↦ hnyx (hx0 ▸ dvd_zero y)
      obtain ⟨a, ha_eq⟩ := (ValuationRing.dvd_total y x).resolve_left hnyx
      have ha_unit : ¬ IsUnit a := by
        rintro ⟨u, rfl⟩
        exact hnyx ⟨↑u⁻¹, by simp [ha_eq, mul_assoc]⟩
      have ha0 : a ≠ 0 := fun ha0 ↦ hy (by simp [ha_eq, ha0])
      have ha_dvd_c : ∀ n : ℕ, a ^ n ∣ c := fun n ↦
        (mul_dvd_mul_iff_left (pow_ne_zero n hx)).mp
          (by simpa [ha_eq, mul_pow, mul_comm c] using hdvd n)
      obtain ⟨n, hn⟩ := harch a (c * a) ha_unit (mul_ne_zero hc ha0)
      have han2 : a ^ n * a ^ 2 ∣ a ^ n * 1 := calc
        a ^ n * a ^ 2 = a ^ (n + 1) * a := by ring
        _ ∣ c * a := mul_dvd_mul_right (ha_dvd_c (n + 1)) a
        _ ∣ a ^ n * 1 := by simpa using hn
      have ha2_one : a ^ 2 ∣ 1 := (mul_dvd_mul_iff_left (pow_ne_zero n ha0)).mp han2
      exact ha_unit (isUnit_of_dvd_one (dvd_trans ⟨a, sq a⟩ ha2_one))

/-- A valuation domain `V` has Krull dimension at most `1` if and only if for every non-unit `a : V`
and every nonzero `b : V`, there exists `n : ℕ` with `b ∣ a ^ n`. -/
theorem krullDimLE_one_iff_forall_exists_dvd_pow :
    Ring.KrullDimLE 1 V ↔ ∀ a b : V, ¬ IsUnit a → b ≠ 0 → ∃ n : ℕ, b ∣ a ^ n := by
  rw [Ring.krullDimLE_one_iff_of_noZeroDivisors]
  refine ⟨fun hdim a b ha hb ↦ ?_, fun harch I hIbot hIprime ↦ ?_⟩
  · by_cases hb_unit : IsUnit b
    · exact ⟨1, hb_unit.dvd⟩
    · have hrad : a ∈ (Ideal.span {b}).radical := by
        rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
        rintro P ⟨hPb, hPprime⟩
        have hPbot : P ≠ ⊥ := fun hbot ↦
          hb (Ideal.mem_bot.mp (hbot ▸ hPb (Ideal.mem_span_singleton_self b)))
        rwa [IsLocalRing.eq_maximalIdeal (hdim P hPbot hPprime), IsLocalRing.mem_maximalIdeal]
      obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hrad
      exact ⟨n, Ideal.mem_span_singleton.mp hn⟩
  · have hle : I ≤ IsLocalRing.maximalIdeal V := IsLocalRing.le_maximalIdeal hIprime.ne_top
    have hge : IsLocalRing.maximalIdeal V ≤ I := fun a ha ↦ by
      rw [IsLocalRing.mem_maximalIdeal] at ha
      obtain ⟨b, hbI, hb0⟩ := (Submodule.ne_bot_iff I).mp hIbot
      obtain ⟨n, c, hc⟩ := harch a b ha hb0
      exact hIprime.mem_of_pow_mem n (hc ▸ I.mul_mem_right c hbI)
    rw [le_antisymm hle hge]
    exact IsLocalRing.maximalIdeal.isMaximal V

/-- A valuation domain `V` is completely integrally closed if and only if `Ring.KrullDimLE 1 V`. -/
theorem isCompletelyIntegrallyClosed_iff_krullDimLE_one :
    IsCompletelyIntegrallyClosed V ↔ Ring.KrullDimLE 1 V :=
  isCompletelyIntegrallyClosed_iff_forall_exists_dvd_pow.trans
    krullDimLE_one_iff_forall_exists_dvd_pow.symm

/-- For a valuation domain `V`, complete integral closedness, Archimedean power divisibility, and
Krull dimension at most `1` are equivalent. -/
theorem isCompletelyIntegrallyClosed_tfae :
    List.TFAE
      [IsCompletelyIntegrallyClosed V,
        ∀ a b : V, ¬ IsUnit a → b ≠ 0 → ∃ n : ℕ, b ∣ a ^ n,
        Ring.KrullDimLE 1 V] := by
  tfae_have 1 ↔ 2 := isCompletelyIntegrallyClosed_iff_forall_exists_dvd_pow
  tfae_have 3 ↔ 2 := krullDimLE_one_iff_forall_exists_dvd_pow
  tfae_finish

end RankOne

end ValuationRing

section HahnRankTwoWitness

/-- The rank-two Hahn valuation subring inside `ℚ⟦Lex (ℤ × ℤ)⟧` consisting of Hahn series whose
multiplicative order valuation is at most `1` (equivalently, nonnegative lexicographic order). -/
noncomputable def hahnRankTwoValuationSubring : ValuationSubring (ℚ⟦Lex (ℤ × ℤ)⟧) :=
  (HahnSeries.valuation (Lex (ℤ × ℤ)) ℚ).valuationSubring

/-- Unfolding identity for `hahnRankTwoValuationSubring`. -/
theorem hahnRankTwoValuationSubring_def :
    hahnRankTwoValuationSubring = (HahnSeries.valuation (Lex (ℤ × ℤ)) ℚ).valuationSubring :=
  (rfl)

/-- Membership characterization for `hahnRankTwoValuationSubring`. -/
@[simp, grind =]
theorem mem_hahnRankTwoValuationSubring_iff (x : ℚ⟦Lex (ℤ × ℤ)⟧) :
    x ∈ hahnRankTwoValuationSubring ↔ HahnSeries.valuation (Lex (ℤ × ℤ)) ℚ x ≤ 1 :=
  (Iff.rfl)

/-- The rank-two Hahn valuation subring is an integral domain. -/
theorem isDomain_hahnRankTwoValuationSubring : IsDomain hahnRankTwoValuationSubring :=
  inferInstance

/-- The rank-two Hahn valuation subring is a valuation domain. -/
theorem valuationRing_hahnRankTwoValuationSubring : ValuationRing hahnRankTwoValuationSubring :=
  inferInstance

/-- The rank-two Hahn valuation subring is integrally closed. -/
theorem isIntegrallyClosed_hahnRankTwoValuationSubring :
    IsIntegrallyClosed hahnRankTwoValuationSubring :=
  inferInstance

private lemma not_archimedean_hahnRankTwoValuationSubring :
    ¬ ∀ a b : hahnRankTwoValuationSubring, ¬ IsUnit a → b ≠ 0 → ∃ n : ℕ, b ∣ a ^ n := by
  intro harch
  let v := HahnSeries.valuation (Lex (ℤ × ℤ)) ℚ
  let g_a : Lex (ℤ × ℤ) := toLex (0, 1)
  let g_b : Lex (ℤ × ℤ) := toLex (1, 0)
  have hga_pos : (0 : Lex (ℤ × ℤ)) < g_a := by
    change toLex ((0 : ℤ), (0 : ℤ)) < toLex (0, 1)
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, zero_lt_one⟩)
  have hgb_pos : (0 : Lex (ℤ × ℤ)) < g_b := by
    change toLex ((0 : ℤ), (0 : ℤ)) < toLex (1, 0)
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl zero_lt_one)
  have hva : v (HahnSeries.single g_a 1) < 1 := by
    rw [HahnSeries.valuation_single g_a one_ne_zero, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    exact neg_lt_zero.mpr hga_pos
  have hvb : v (HahnSeries.single g_b 1) ≤ 1 := by
    rw [HahnSeries.valuation_single g_b one_ne_zero, ← WithZero.exp_zero, WithZero.exp_le_exp]
    exact neg_nonpos.mpr hgb_pos.le
  let a : hahnRankTwoValuationSubring :=
    ⟨HahnSeries.single g_a 1, (mem_hahnRankTwoValuationSubring_iff _).mpr hva.le⟩
  let b : hahnRankTwoValuationSubring :=
    ⟨HahnSeries.single g_b 1, (mem_hahnRankTwoValuationSubring_iff _).mpr hvb⟩
  have ha_unit : ¬ IsUnit a := by
    rintro ⟨u, hu⟩
    have hmul : a * ↑u⁻¹ = 1 := by simp [← hu]
    have hval := congr(v ($hmul : ℚ⟦Lex (ℤ × ℤ)⟧))
    rw [MulMemClass.coe_mul, OneMemClass.coe_one, map_mul, map_one] at hval
    have hu_le : v (↑u⁻¹ : ℚ⟦Lex (ℤ × ℤ)⟧) ≤ 1 :=
      (mem_hahnRankTwoValuationSubring_iff _).mp (↑u⁻¹ : hahnRankTwoValuationSubring).2
    exact (lt_of_le_of_lt (mul_le_of_le_one_right' hu_le) hva).ne hval
  have hb0 : b ≠ 0 := fun hb ↦
    HahnSeries.single_ne_zero (one_ne_zero : (1 : ℚ) ≠ 0) congr(($hb).1)
  obtain ⟨n, c, hc⟩ := harch a b ha_unit hb0
  have hval_eq := congr(v ($hc : ℚ⟦Lex (ℤ × ℤ)⟧))
  rw [SubmonoidClass.coe_pow, MulMemClass.coe_mul, map_pow, map_mul] at hval_eq
  have hc_le : v (c : ℚ⟦Lex (ℤ × ℤ)⟧) ≤ 1 := (mem_hahnRankTwoValuationSubring_iff _).mp c.2
  have hle : v (HahnSeries.single g_a 1) ^ n ≤ v (HahnSeries.single g_b 1) :=
    hval_eq ▸ mul_le_of_le_one_right' hc_le
  rw [HahnSeries.valuation_single g_a one_ne_zero, HahnSeries.valuation_single g_b one_ne_zero,
    ← WithZero.exp_nsmul, WithZero.exp_le_exp] at hle
  rw [Prod.Lex.le_iff] at hle
  simp [g_a, g_b] at hle

/-- The rank-two Hahn valuation subring does not have Krull dimension at most `1`. -/
theorem not_krullDimLE_one_hahnRankTwoValuationSubring :
    ¬ Ring.KrullDimLE 1 hahnRankTwoValuationSubring :=
  mt ValuationRing.krullDimLE_one_iff_forall_exists_dvd_pow.mp
    not_archimedean_hahnRankTwoValuationSubring

/-- The rank-two Hahn valuation subring is not completely integrally closed. -/
theorem not_isCompletelyIntegrallyClosed_hahnRankTwoValuationSubring :
    ¬ IsCompletelyIntegrallyClosed hahnRankTwoValuationSubring :=
  mt ValuationRing.isCompletelyIntegrallyClosed_iff_forall_exists_dvd_pow.mp
    not_archimedean_hahnRankTwoValuationSubring

/-- The rank-two Hahn valuation subring is not completely integrally closed in its fraction field
`ℚ⟦Lex (ℤ × ℤ)⟧`. -/
theorem not_isCompletelyIntegrallyClosedIn_hahnRankTwoValuationSubring :
    ¬ IsCompletelyIntegrallyClosedIn hahnRankTwoValuationSubring (ℚ⟦Lex (ℤ × ℤ)⟧) :=
  mt (isCompletelyIntegrallyClosed_iff_isCompletelyIntegrallyClosedIn (ℚ⟦Lex (ℤ × ℤ)⟧)).mpr
    not_isCompletelyIntegrallyClosed_hahnRankTwoValuationSubring

end HahnRankTwoWitness

end
