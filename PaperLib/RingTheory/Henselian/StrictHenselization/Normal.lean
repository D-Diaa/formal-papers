module

public import TauCeti.RingTheory.StrictHenselization.DiscreteValuationRing

import PaperLib.RingTheory.Henselization.Normal.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Int.Basic
import TauCeti.RingTheory.Etale.Normal
import TauCeti.RingTheory.StrictHenselization.IndEtale
import TauCeti.RingTheory.StrictHenselization.MaximalIdeal

/-!
# Prime-Stalk Normality, Local Normality, and Discrete Valuation Rings for Pointed Étale Colimits

For any commutative ring `R` and `R`-algebra `Ω`, this module establishes prime-stalk and local
normality as well as discrete valuation ring ascent, descent, and uniformizer invariance for the
pointed étale colimit `TauCeti.StrictHenselization.algebra R Ω` (and, in particular, for strict
henselizations of local rings):

1. **Prime-stalk normality without Noetherian hypotheses**: At any prime ideal `q` of
   `TauCeti.StrictHenselization.algebra R Ω` whose contraction `q.under R` localizes to an
   integrally closed domain, `Localization.AtPrime q` is an integrally closed domain
   (`PaperLib.StrictHenselization.isDomain_localization_atPrime_of_localization_under`,
   `PaperLib.StrictHenselization.isIntegrallyClosed_localization_atPrime_of_localization_under`).
   When `R → TauCeti.StrictHenselization.algebra R Ω` is faithfully flat, global prime-stalk
   normality of `TauCeti.StrictHenselization.algebra R Ω` and of `R` are equivalent; see
   `forall_isDomain_and_isIntegrallyClosed_localization_iff_of_faithfullyFlat` in
   `namespace PaperLib.StrictHenselization`.
2. **Local normality, discrete valuation rings, and uniformizers**: For a local ring `R` and field
   `Ω` connected by a local homomorphism `algebraMap R Ω`,
   `TauCeti.StrictHenselization.algebra R Ω` is an integrally closed domain if and only if `R` is
   (`PaperLib.StrictHenselization.isDomain_and_isIntegrallyClosed_iff`), and is an integral domain
   and discrete valuation ring if and only if `R` is
   (`PaperLib.StrictHenselization.isDomain_and_isDiscreteValuationRing_iff`), preserving and
   reflecting uniformizers (`PaperLib.StrictHenselization.irreducible_algebraMap_iff`).
3. **Positive discrete valuation ring witness**: Localizing `ℤ` at `(5)` and pointing in the
   separable closure of its residue field gives an explicit discrete valuation ring and uniformizer
   preserved by strict henselization, witnessed by
  `PaperLib.StrictHenselization.exists_isDiscreteValuationRing_and_irreducible_strictHenselization`
   in this module.

## Main results

All declarations below live in `namespace PaperLib.StrictHenselization`:

- `PaperLib.StrictHenselization.isDomain_localization_atPrime_of_localization_under`,
  `PaperLib.StrictHenselization.isIntegrallyClosed_localization_atPrime_of_localization_under`,
  `PaperLib.StrictHenselization.isDomain_and_isIntegrallyClosed_localization_atPrime`,
  `PaperLib.StrictHenselization.isDomain_localization_atPrime`,
  `PaperLib.StrictHenselization.isIntegrallyClosed_localization_atPrime`,
  `forall_isDomain_and_isIntegrallyClosed_localization_iff_of_faithfullyFlat`.
- `PaperLib.StrictHenselization.isDomain_and_isIntegrallyClosed_iff`,
  `PaperLib.StrictHenselization.isDomain_algebra`,
  `PaperLib.StrictHenselization.isIntegrallyClosed_algebra`,
  `PaperLib.StrictHenselization.isDomain_and_isDiscreteValuationRing_iff`,
  `PaperLib.StrictHenselization.irreducible_algebraMap_iff`.
- `PaperLib.StrictHenselization.exists_isDiscreteValuationRing_and_irreducible_strictHenselization`.

## References

- Michel Raynaud, *Anneaux locaux henséliens*, Lecture Notes in Mathematics 169, Springer, 1970.
- Siegfried Bosch, Werner Lütkebohmert, Michel Raynaud, *Néron Models*, Springer, 1990.
- Hideyuki Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1987.
-/

public section

open IsLocalRing
open scoped nonZeroDivisors

universe u

namespace PaperLib.StrictHenselization

/-! ### Prime-stalk and local normality, discrete valuation rings, and uniformizers -/

section StalkNormality

variable {R Ω : Type u} [CommRing R] [CommRing Ω] [Algebra R Ω]

/-- At any prime ideal `q` of `TauCeti.StrictHenselization.algebra R Ω` whose contraction
`q.under R` localizes to an integrally closed domain, `Localization.AtPrime q` is an integral
domain, without Noetherian assumptions. -/
theorem isDomain_localization_atPrime_of_localization_under
    (q : Ideal (TauCeti.StrictHenselization.algebra R Ω)) [q.IsPrime]
    [IsDomain (Localization.AtPrime (q.under R))]
    [IsIntegrallyClosed (Localization.AtPrime (q.under R))] :
    IsDomain (Localization.AtPrime q) :=
  TauCeti.Algebra.IndEtale.isDomain_localization_atPrime_of_localization_under (R := R) q

/-- At any prime ideal `q` of `TauCeti.StrictHenselization.algebra R Ω` whose contraction
`q.under R` localizes to an integrally closed domain, `Localization.AtPrime q` is integrally closed,
without Noetherian assumptions. -/
theorem isIntegrallyClosed_localization_atPrime_of_localization_under
    (q : Ideal (TauCeti.StrictHenselization.algebra R Ω)) [q.IsPrime]
    [IsDomain (Localization.AtPrime (q.under R))]
    [IsIntegrallyClosed (Localization.AtPrime (q.under R))] :
    IsIntegrallyClosed (Localization.AtPrime q) :=
  TauCeti.Algebra.IndEtale.isIntegrallyClosed_localization_atPrime_of_localization_under (R := R) q

/-- If every prime localization of `R` is an integrally closed domain, then every prime
localization of `TauCeti.StrictHenselization.algebra R Ω` is an integrally closed domain. -/
theorem isDomain_and_isIntegrallyClosed_localization_atPrime
    (hR : ∀ (p : Ideal R) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
    (q : Ideal (TauCeti.StrictHenselization.algebra R Ω)) [q.IsPrime] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) :=
  let ⟨_, _⟩ := hR (q.under R)
  ⟨isDomain_localization_atPrime_of_localization_under q,
    isIntegrallyClosed_localization_atPrime_of_localization_under q⟩

/-- Domain projection of `isDomain_and_isIntegrallyClosed_localization_atPrime`. -/
theorem isDomain_localization_atPrime
    (hR : ∀ (p : Ideal R) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
    (q : Ideal (TauCeti.StrictHenselization.algebra R Ω)) [q.IsPrime] :
    IsDomain (Localization.AtPrime q) :=
  (isDomain_and_isIntegrallyClosed_localization_atPrime hR q).1

/-- Integral-closedness projection of `isDomain_and_isIntegrallyClosed_localization_atPrime`. -/
theorem isIntegrallyClosed_localization_atPrime
    (hR : ∀ (p : Ideal R) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
    (q : Ideal (TauCeti.StrictHenselization.algebra R Ω)) [q.IsPrime] :
    IsIntegrallyClosed (Localization.AtPrime q) :=
  (isDomain_and_isIntegrallyClosed_localization_atPrime hR q).2

variable (R Ω) in
/-- When `R → TauCeti.StrictHenselization.algebra R Ω` is faithfully flat, every prime localization
of `TauCeti.StrictHenselization.algebra R Ω` is an integrally closed domain iff every prime
localization of `R` is an integrally closed domain. -/
theorem forall_isDomain_and_isIntegrallyClosed_localization_iff_of_faithfullyFlat
    [Module.FaithfullyFlat R (TauCeti.StrictHenselization.algebra R Ω)] :
    (∀ (q : Ideal (TauCeti.StrictHenselization.algebra R Ω)) [q.IsPrime],
        IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q)) ↔
      (∀ (p : Ideal R) [p.IsPrime],
        IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p)) := by
  refine ⟨fun hAlg p _ ↦ ?_,
    fun hR q _ ↦ isDomain_and_isIntegrallyClosed_localization_atPrime hR q⟩
  obtain ⟨q, _, _⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat
    (B := TauCeti.StrictHenselization.algebra R Ω) p
  let _ : Algebra (Localization.AtPrime p) (Localization.AtPrime q) :=
    Localization.AtPrime.algebraOfLiesOver p q
  obtain ⟨_, _⟩ := hAlg q
  have : Module.FaithfullyFlat (Localization.AtPrime p) (Localization.AtPrime q) :=
    .of_flat_of_isLocalHom
  exact ⟨IsDomain.of_faithfulSMul (Localization.AtPrime p) (Localization.AtPrime q),
    TauCeti.IsIntegrallyClosed.of_faithfullyFlat (Localization.AtPrime p) (Localization.AtPrime q)⟩

end StalkNormality

section LocalNormalityAndDVR

/-- For a local ring `R` and a field `Ω` connected by a local homomorphism `algebraMap R Ω`,
`TauCeti.StrictHenselization.algebra R Ω` is an integrally closed domain iff `R` is (without
Noetherian assumptions). -/
theorem isDomain_and_isIntegrallyClosed_iff (R Ω : Type u) [CommRing R] [IsLocalRing R]
    [Field Ω] [Algebra R Ω] [IsLocalHom (algebraMap R Ω)] :
    (IsDomain (TauCeti.StrictHenselization.algebra R Ω) ∧
        IsIntegrallyClosed (TauCeti.StrictHenselization.algebra R Ω)) ↔
      (IsDomain R ∧ IsIntegrallyClosed R) := by
  let H := TauCeti.StrictHenselization.algebra R Ω
  refine ⟨fun ⟨_, _⟩ ↦ ?_, fun ⟨_, _⟩ ↦ ?_⟩
  · have : Module.FaithfullyFlat R H := .of_flat_of_isLocalHom
    exact ⟨IsDomain.of_faithfulSMul R H, TauCeti.IsIntegrallyClosed.of_faithfullyFlat R H⟩
  · let mH := maximalIdeal H
    let eH : H ≃ₐ[H] Localization.AtPrime mH :=
      IsLocalization.atUnits H mH.primeCompl fun x hx ↦ notMem_maximalIdeal.mp hx
    have : IsDomain (Localization.AtPrime mH) :=
      TauCeti.Algebra.IndEtale.isDomain_localization_atPrime_of_isIntegrallyClosed (R := R) mH
    have : IsIntegrallyClosed (Localization.AtPrime mH) :=
      TauCeti.Algebra.IndEtale.isIntegrallyClosed_localization_atPrime_of_isIntegrallyClosed
        (R := R) mH
    exact ⟨eH.toRingEquiv.toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv eH.symm.toRingEquiv⟩

/-- Over an integrally closed local domain `R` with a local homomorphism into a field `Ω`, the
pointed étale colimit `TauCeti.StrictHenselization.algebra R Ω` is an integral domain. -/
scoped instance isDomain_algebra (R Ω : Type u) [CommRing R] [IsLocalRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field Ω] [Algebra R Ω] [IsLocalHom (algebraMap R Ω)] :
    IsDomain (TauCeti.StrictHenselization.algebra R Ω) :=
  ((isDomain_and_isIntegrallyClosed_iff R Ω).mpr ⟨‹_›, ‹_›⟩).1

/-- Over an integrally closed local domain `R` with a local homomorphism into a field `Ω`, the
pointed étale colimit `TauCeti.StrictHenselization.algebra R Ω` is integrally closed. -/
scoped instance isIntegrallyClosed_algebra (R Ω : Type u) [CommRing R] [IsLocalRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field Ω] [Algebra R Ω] [IsLocalHom (algebraMap R Ω)] :
    IsIntegrallyClosed (TauCeti.StrictHenselization.algebra R Ω) :=
  ((isDomain_and_isIntegrallyClosed_iff R Ω).mpr ⟨‹_›, ‹_›⟩).2

/-- For a local ring `R` and a field `Ω` connected by a local homomorphism `algebraMap R Ω`,
`TauCeti.StrictHenselization.algebra R Ω` is an integral domain and discrete valuation ring iff
`R` is. -/
theorem isDomain_and_isDiscreteValuationRing_iff (R Ω : Type u) [CommRing R] [IsLocalRing R]
    [Field Ω] [Algebra R Ω] [IsLocalHom (algebraMap R Ω)] :
    (∃ hD : IsDomain (TauCeti.StrictHenselization.algebra R Ω),
        @IsDiscreteValuationRing (TauCeti.StrictHenselization.algebra R Ω) _ hD) ↔
      (∃ hD : IsDomain R, @IsDiscreteValuationRing R _ hD) := by
  let H := TauCeti.StrictHenselization.algebra R Ω
  refine ⟨fun ⟨hDomH, hDVRH⟩ ↦ ?_, fun ⟨_, _⟩ ↦ ⟨inferInstance, inferInstance⟩⟩
  have : IsDomain H := hDomH
  have : IsDiscreteValuationRing H := hDVRH
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible H
  have : IsRegularLocalRing R := (TauCeti.StrictHenselization.isRegularLocalRing_iff R Ω).mp <|
    TauCeti.IsRegularLocalRing.of_maximalIdeal_eq_span_singleton
      (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero) hϖ.maximalIdeal_eq
  have hdimEq : ringKrullDim H = ringKrullDim R :=
    TauCeti.ringKrullDim_eq_of_hasGoingDown_of_map_maximalIdeal_eq
      (TauCeti.StrictHenselization.maximalIdeal_eq_map R Ω).symm
  exact ⟨inferInstance,
    TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.mpr
      (hdimEq.symm.trans (IsDiscreteValuationRing.ringKrullDim_eq_one H))⟩

/-- Over a discrete valuation ring `R` with a local homomorphism into a field `Ω`, an element
`π : R` is irreducible (a uniformizer) iff its canonical image in
`TauCeti.StrictHenselization.algebra R Ω` is irreducible. -/
@[scoped simp]
theorem irreducible_algebraMap_iff {R Ω : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field Ω] [Algebra R Ω] [IsLocalHom (algebraMap R Ω)] (π : R) :
    Irreducible (algebraMap R (TauCeti.StrictHenselization.algebra R Ω) π) ↔ Irreducible π := by
  let m := maximalIdeal R
  let H := TauCeti.StrictHenselization.algebra R Ω
  have hmap : m.map (algebraMap R H) = maximalIdeal H :=
    (TauCeti.StrictHenselization.maximalIdeal_eq_map R Ω).symm
  refine ⟨fun hπH ↦ ?_, TauCeti.StrictHenselization.irreducible_algebraMap R Ω⟩
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer] at hπH ⊢
  have : Module.FaithfullyFlat R H := .of_flat_of_isLocalHom
  have hmapEq : m.map (algebraMap R H) = (Ideal.span {π}).map (algebraMap R H) := by
    rw [hmap, hπH, Ideal.map_span, Set.image_singleton]
  calc
    m = (m.map (algebraMap R H)).comap (algebraMap R H) :=
        (Ideal.comap_map_eq_self_of_faithfullyFlat m).symm
    _ = ((Ideal.span {π}).map (algebraMap R H)).comap (algebraMap R H) := by rw [hmapEq]
    _ = Ideal.span {π} := Ideal.comap_map_eq_self_of_faithfullyFlat (Ideal.span {π})

/-- Positive non-vacuity witness on `ℤ_(5)` pointed in `SeparableClosure (ResidueField R)`: there
exists a discrete valuation ring `R` and uniformizer `π : R` whose strict henselization is an
integrally closed domain and discrete valuation ring in which `algebraMap R _ π` stays
irreducible. -/
theorem exists_isDiscreteValuationRing_and_irreducible_strictHenselization :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R) (π : R),
      let _ : IsLocalHom (algebraMap R (SeparableClosure (ResidueField R))) := by
        rw [IsScalarTower.algebraMap_eq R (ResidueField R) (SeparableClosure (ResidueField R))]
        have : IsLocalHom (algebraMap R (ResidueField R)) := .of_surjective _ residue_surjective
        infer_instance
      Irreducible π ∧
        IsDomain (TauCeti.StrictHenselization.algebra R (SeparableClosure (ResidueField R))) ∧
        IsIntegrallyClosed
          (TauCeti.StrictHenselization.algebra R (SeparableClosure (ResidueField R))) ∧
        IsDiscreteValuationRing
          (TauCeti.StrictHenselization.algebra R (SeparableClosure (ResidueField R))) ∧
        Irreducible
          (algebraMap R
            (TauCeti.StrictHenselization.algebra R (SeparableClosure (ResidueField R))) π) := by
  let p₅ : Ideal ℤ := Ideal.span {(5 : ℤ)}
  have : p₅.IsPrime := (Ideal.span_singleton_prime (by decide : (5 : ℤ) ≠ 0)).mpr
    (Int.prime_iff_natAbs_prime.mpr (by decide))
  let R₅ := Localization.AtPrime p₅
  have hm₅ : maximalIdeal R₅ = Ideal.span {algebraMap ℤ R₅ 5} := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_span, Set.image_singleton]
  have h5_ne_zero : algebraMap ℤ R₅ 5 ≠ 0 := fun h0 ↦
    absurd (IsLocalization.injective R₅ p₅.primeCompl_le_nonZeroDivisors
      (h0.trans (map_zero _).symm)) (by decide)
  have hnotField : ¬ IsField R₅ := fun hf ↦ h5_ne_zero <| by
    have hmbot : maximalIdeal R₅ = ⊥ := isField_iff_maximalIdeal_eq.mp hf
    rwa [hm₅, Ideal.span_singleton_eq_bot] at hmbot
  have hprin : (maximalIdeal R₅).IsPrincipal := ⟨⟨algebraMap ℤ R₅ 5, hm₅⟩⟩
  have : IsDiscreteValuationRing R₅ :=
    ((IsDiscreteValuationRing.TFAE R₅ hnotField).out 1 5).mpr hprin
  have hIrr5 : Irreducible (algebraMap ℤ R₅ 5) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer (algebraMap ℤ R₅ 5)).mpr hm₅
  have : IsLocalHom (algebraMap R₅ (ResidueField R₅)) := .of_surjective _ residue_surjective
  have : IsLocalHom (algebraMap R₅ (SeparableClosure (ResidueField R₅))) := by
    rw [IsScalarTower.algebraMap_eq R₅ (ResidueField R₅) (SeparableClosure (ResidueField R₅))]
    infer_instance
  let Ω₅ := SeparableClosure (ResidueField R₅)
  exact ⟨R₅, inferInstance, inferInstance, inferInstance, algebraMap ℤ R₅ 5, hIrr5,
    inferInstance, inferInstance, inferInstance,
    (irreducible_algebraMap_iff (Ω := Ω₅) (algebraMap ℤ R₅ 5)).mpr hIrr5⟩

end LocalNormalityAndDVR

end PaperLib.StrictHenselization
