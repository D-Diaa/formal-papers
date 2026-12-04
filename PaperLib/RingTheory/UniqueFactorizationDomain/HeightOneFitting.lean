/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Iwasawa.FittingCharacteristic
public import PaperLib.RingTheory.Iwasawa.HeightOneLocalization

import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed

/-!
# Height-One Length Criteria for Characteristic and Initial Fitting Ideals

This module develops height-one local-length and surjective-quotient criteria for bounding the
characteristic ideal `TauCeti.Iwasawa.charIdeal` and initial Fitting ideal `TauCeti.fittingIdeal`
of a finitely generated torsion module over a Noetherian unique factorization domain by a nonzero
principal ideal `(f)`. All declarations are proved under standard Lean axioms.

## Main results (in `namespace PaperLib.UniqueFactorizationDomain`)

- `fittingIdeal_zero_le_span_of_forall_heightOne_length`:
  over a Noetherian UFD `Λ`, if `heightOneOrder 𝔭.asIdeal f ≤ Module.length Λ_𝔭 X_𝔭` at every
  height-one prime `𝔭` containing `f ≠ 0`, then `charIdeal Λ X ≤ Ideal.span {f}` and
  `fittingIdeal Λ X 0 ≤ Ideal.span {f}`.
- `heightOneOrder_le_length_of_surjective_atPrime`:
  over a Noetherian integrally closed domain `Λ`, at a height-one prime `𝔭` and nonzero `f`,
  producing for every uniformizer of `Λ_𝔭` a surjective `Λ_𝔭`-linear quotient `X_𝔭 ↠ D` of length
  at least `((heightOneOrder 𝔭.asIdeal f).toNat : ℕ∞)` implies
  `heightOneOrder 𝔭.asIdeal f ≤ Module.length Λ_𝔭 X_𝔭`.
- `charIdeal_and_fittingIdeal_zero_le_span_of_forall_heightOne_surjective`:
  global combination deducing `charIdeal Λ X ≤ Ideal.span {f}` and
  `fittingIdeal Λ X 0 ≤ Ideal.span {f}` from height-one surjective localized quotients at all
  height-one primes containing `f`.

## References

- N. Bourbaki, *Commutative Algebra. Chapters 1--7*, Springer-Verlag, Berlin, 1989,
  ISBN 3-540-19371-5, Chapter 7.
- D. G. Northcott, *Finite Free Resolutions*, Cambridge University Press, 1976,
  DOI `10.1017/cbo9780511565892`.
- J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, 2nd ed.,
  Springer, 2008, DOI `10.1007/978-3-540-37889-1`.
-/

namespace PaperLib.UniqueFactorizationDomain

universe v

/-- Over a Noetherian unique factorization domain `Λ`, if a finitely generated torsion
`Λ`-module `X` and a nonzero element `f : Λ` satisfy
`heightOneOrder 𝔭.asIdeal f ≤ Module.length Λ_𝔭 X_𝔭` at every height-one prime `𝔭` with
`f ∈ 𝔭.asIdeal`, then both `charIdeal Λ X ≤ Ideal.span {f}` and
`fittingIdeal Λ X 0 ≤ Ideal.span {f}`. -/
public theorem fittingIdeal_zero_le_span_of_forall_heightOne_length
    {Λ X : Type*} [CommRing Λ] [IsDomain Λ] [IsNoetherianRing Λ]
    [UniqueFactorizationMonoid Λ] [AddCommGroup X] [Module Λ X] [Module.Finite Λ X]
    (hX : Module.IsTorsion Λ X) {f : Λ} (hf : f ≠ 0)
    (h : ∀ (𝔭 : PrimeSpectrum Λ), 𝔭.asIdeal.height = 1 → f ∈ 𝔭.asIdeal →
      TauCeti.Iwasawa.heightOneOrder 𝔭.asIdeal f ≤
        Module.length (Localization.AtPrime 𝔭.asIdeal)
          (LocalizedModule 𝔭.asIdeal.primeCompl X)) :
    TauCeti.Iwasawa.charIdeal Λ X ≤ Ideal.span {f} ∧
      TauCeti.fittingIdeal Λ X 0 ≤ Ideal.span {f} := by
  have hchar : TauCeti.Iwasawa.charIdeal Λ X ≤ Ideal.span {f} := by
    rw [TauCeti.Iwasawa.charIdeal_le_span_singleton_iff_length hX hf]
    intro 𝔭 h𝔭
    by_cases hf𝔭 : f ∈ 𝔭.asIdeal
    · exact h 𝔭 h𝔭 hf𝔭
    · rw [(TauCeti.Iwasawa.heightOneOrder_eq_zero_iff 𝔭.asIdeal f).mpr hf𝔭]
      exact zero_le
  exact ⟨hchar,
    (TauCeti.Iwasawa.fittingIdeal_zero_le_span_singleton_iff_charIdeal_le hX f).mpr hchar⟩

/-- Over a Noetherian integrally closed domain `Λ`, at a height-one prime `𝔭` and nonzero `f : Λ`,
if for every uniformizer `ϖ` of `Localization.AtPrime 𝔭.asIdeal` there exists a
`Localization.AtPrime 𝔭.asIdeal`-module `D : Type v` and a surjective linear map
`p : LocalizedModule 𝔭.asIdeal.primeCompl X →ₗ[Localization.AtPrime 𝔭.asIdeal] D` with
`((heightOneOrder 𝔭.asIdeal f).toNat : ℕ∞) ≤ Module.length (Localization.AtPrime 𝔭.asIdeal) D`,
then `heightOneOrder 𝔭.asIdeal f ≤ Module.length (Localization.AtPrime 𝔭.asIdeal)
(LocalizedModule 𝔭.asIdeal.primeCompl X)`. -/
public theorem heightOneOrder_le_length_of_surjective_atPrime
    {Λ X : Type*} [CommRing Λ] [IsDomain Λ] [IsNoetherianRing Λ] [IsIntegrallyClosed Λ]
    [AddCommGroup X] [Module Λ X] {f : Λ} (hf : f ≠ 0)
    {𝔭 : PrimeSpectrum Λ} (h𝔭 : 𝔭.asIdeal.height = 1)
    (hsurj : ∀ [IsDiscreteValuationRing (Localization.AtPrime 𝔭.asIdeal)]
      (ϖ : Localization.AtPrime 𝔭.asIdeal), Irreducible ϖ →
      ∃ (D : Type v) (_ : AddCommGroup D) (_ : Module (Localization.AtPrime 𝔭.asIdeal) D)
        (p : LocalizedModule 𝔭.asIdeal.primeCompl X →ₗ[Localization.AtPrime 𝔭.asIdeal] D),
        Function.Surjective p ∧
          ((TauCeti.Iwasawa.heightOneOrder 𝔭.asIdeal f).toNat : ℕ∞) ≤
            Module.length (Localization.AtPrime 𝔭.asIdeal) D) :
    TauCeti.Iwasawa.heightOneOrder 𝔭.asIdeal f ≤
      Module.length (Localization.AtPrime 𝔭.asIdeal)
        (LocalizedModule 𝔭.asIdeal.primeCompl X) := by
  have : IsDiscreteValuationRing (Localization.AtPrime 𝔭.asIdeal) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one h𝔭
      (Localization.AtPrime 𝔭.asIdeal)
  obtain ⟨ϖ, hϖ⟩ :=
    IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime 𝔭.asIdeal)
  obtain ⟨D, _, _, p, hp, hlen⟩ := hsurj ϖ hϖ
  have hne : TauCeti.Iwasawa.heightOneOrder 𝔭.asIdeal f ≠ ⊤ :=
    mt (TauCeti.Iwasawa.heightOneOrder_eq_top_iff 𝔭.asIdeal).mp hf
  calc
    TauCeti.Iwasawa.heightOneOrder 𝔭.asIdeal f
        = ((TauCeti.Iwasawa.heightOneOrder 𝔭.asIdeal f).toNat : ℕ∞) :=
      (ENat.natCast_toNat hne).symm
    _ ≤ Module.length (Localization.AtPrime 𝔭.asIdeal) D := hlen
    _ ≤ Module.length (Localization.AtPrime 𝔭.asIdeal)
          (LocalizedModule 𝔭.asIdeal.primeCompl X) :=
      Module.length_le_of_surjective p hp

/-- Over a Noetherian unique factorization domain `Λ`, for a finitely generated torsion
`Λ`-module `X` and nonzero `f : Λ`, if at every height-one prime `𝔭` containing `f` and every
uniformizer `ϖ` of `Localization.AtPrime 𝔭.asIdeal` there exists a surjective
`Localization.AtPrime 𝔭.asIdeal`-linear map from `LocalizedModule 𝔭.asIdeal.primeCompl X` onto a
`Localization.AtPrime 𝔭.asIdeal`-module `D : Type v` of length at least
`((heightOneOrder 𝔭.asIdeal f).toNat : ℕ∞)`, then both `charIdeal Λ X ≤ Ideal.span {f}` and
`fittingIdeal Λ X 0 ≤ Ideal.span {f}`. -/
public theorem charIdeal_and_fittingIdeal_zero_le_span_of_forall_heightOne_surjective
    {Λ X : Type*} [CommRing Λ] [IsDomain Λ] [IsNoetherianRing Λ]
    [UniqueFactorizationMonoid Λ] [AddCommGroup X] [Module Λ X] [Module.Finite Λ X]
    (hX : Module.IsTorsion Λ X) {f : Λ} (hf : f ≠ 0)
    (hsurj : ∀ (𝔭 : PrimeSpectrum Λ), 𝔭.asIdeal.height = 1 → f ∈ 𝔭.asIdeal →
      ∀ [IsDiscreteValuationRing (Localization.AtPrime 𝔭.asIdeal)]
        (ϖ : Localization.AtPrime 𝔭.asIdeal), Irreducible ϖ →
        ∃ (D : Type v) (_ : AddCommGroup D) (_ : Module (Localization.AtPrime 𝔭.asIdeal) D)
          (p : LocalizedModule 𝔭.asIdeal.primeCompl X →ₗ[Localization.AtPrime 𝔭.asIdeal] D),
          Function.Surjective p ∧
            ((TauCeti.Iwasawa.heightOneOrder 𝔭.asIdeal f).toNat : ℕ∞) ≤
              Module.length (Localization.AtPrime 𝔭.asIdeal) D) :
    TauCeti.Iwasawa.charIdeal Λ X ≤ Ideal.span {f} ∧
      TauCeti.fittingIdeal Λ X 0 ≤ Ideal.span {f} :=
  fittingIdeal_zero_le_span_of_forall_heightOne_length hX hf fun 𝔭 h𝔭 hf𝔭 ↦
    heightOneOrder_le_length_of_surjective_atPrime hf h𝔭 (hsurj 𝔭 h𝔭 hf𝔭)

end PaperLib.UniqueFactorizationDomain
