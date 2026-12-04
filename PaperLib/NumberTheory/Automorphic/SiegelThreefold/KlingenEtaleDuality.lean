/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.DvrDualLength
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenShapiroCocycle
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.DvrFittingTransfer
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.OddIsotypicSplit
public import PaperLib.NumberTheory.Iwasawa.CongruenceIdeal.UnramifiedTateShafarevich
public import PaperLib.NumberTheory.Iwasawa.BernoulliRegularity
public import PaperLib.NumberTheory.Iwasawa.PoitouTateEtaleGreenbergDuality.PoitouTateDuality
public import PaperLib.NumberTheory.Iwasawa.SouleChernSurjectivity.CoprimeGaloisDescent
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.CoatesLichtenbaumTorsion
public import TauCeti.RingTheory.FittingIdeal.Extension

import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.FittingIdeal.Determinant

/-!
# Divisible Matlis Duality, Local Tate Duality, and Odd CM Poitou–Tate Descent

Develops divisible Matlis duality `Hom_𝒪(-, Frac(𝒪)/𝒪)` over discrete valuation rings, local Tate
duality and archimedean vanishing for odd CM cyclotomic twists `-(2m + 1)` and Cartier–Tate dual
twists `2m + 2`, algebraic DVR Matlis-duality descent from a dual surjection `(H²)∨ ↠ M`, and
Soulé finiteness / torsion descent over a discrete valuation ring `𝒪`, proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `klingenDualTwist`: Cartier–Tate dual twist `1 - (-(2m + 1)) = 2m + 2`.
* `klingenRamifiedPlaces`, `klingenSha1Unramified`: finite ramification set `S = S_{2Nℓ}` and
  unramified-outside-`S` locally-trivial Tate–Shafarevich group
  `Sha¹(𝒪_{E, S}, ℚ_ℓ/ℤ_ℓ(-(2m + 1)))`.
* `klingenPlusSha`, `klingenIsotypicSha`: canonical odd-involution plus-Selmer submodule and its
  `ψ`-isotypic component `M_ψ`.
* `DvrDivisibleDual`, `MatlisDual`: divisible dualizing module `Frac(𝒪)/𝒪` and Matlis dual
  `Hom_𝒪(H, Frac(𝒪)/𝒪)` over a commutative ring `𝒪`.
* `dvrQuotientPowToDivisible`, `matlisDualEquivTorsionHom`, `matlisBidualEval`,
  `matlisBidualEquiv`: exact identification of `MatlisDual 𝒪 H` with bounded-exponent torsion
  duals `Hom_𝒪(H, 𝒪/(ϖ^n))` and bidual reflexivity on finite-length DVR modules.
* `IsPoitouTateOddCmDuality`: abstract algebraic exactness predicate for `cd_ℓ(𝒪_{E, S}) ≤ 2`
  together with `im(connecting1 : MatlisDual 𝒪 H2_ψ → H1_ψ) = ker(loc1 : H1_ψ → Loc1_ψ)`.

## Main results

* `length_matlisDual_eq`, `dvr_module_finite_of_length_lt_top`,
  `dvr_finiteLength_selfDual_nonempty`, `dvr_fittingIdeal_zero_eq_pow`,
  `localRing_finite_and_natCard_of_length_lt_top`: exact Jordan–Hölder length preservation, finite
  generation, Matlis self-duality, zeroth Fitting ideal formula over a DVR, and cardinality of
  finite-length modules over local rings with finite residue field.
* `klingen_local_tate_duality_finite_place`, `klingen_local_eulerChar_at_ell_and_away`,
  `klingen_tame_local_h0_h2_orders`: local Tate duality, local Euler characteristic, and tame
  unramified `H⁰`/`H²` orders at finite places `v ∈ S` for weights `-(2m + 1)` and `2m + 2`.
* `realArchimedeanCount_eq_zero_of_isCMField`, `hasPoitouTateCohomDimLeTwo_cm_of_prime_ne_two`,
  `hasPoitouTateCohomDimLeTwo_cm_odd`, `archimedean_cohomology_vanishes_of_odd_prime`: total
  imaginarity of CM fields, `cd_ℓ(𝒪_{E, S}) ≤ 2`, and vanishing of archimedean cohomology for all
  odd primes `ℓ ≠ 2`.
* `dvr_matlis_pairing_of_surjective`, `poitouTate_injective_matlis_pairing`: pure algebraic DVR
  Matlis-duality descent from any surjection `MatlisDual 𝒪 H →ₗ[𝒪] M` (specialized to nine-term
  kernel exactness `IsPoitouTateOddCmDuality`), producing an injective `𝒪`-linear Matlis pairing
  `M →ₗ[𝒪] MatlisDual 𝒪 H`, `length_𝒪 M ≤ length_𝒪 H < ⊤`, `Module.Finite 𝒪 M`, and
  `Fit_0(H) ≤ Fit_0(M)`.
* `isTorsion_iff_subsingleton_tensor_fractionRing`, `soule_finiteness_torsion_descent`,
  `soule_finiteness_from_iwasawa_torsion`: Soulé rational-vanishing (`H² ⊗_𝒪 Frac(𝒪) = 0`) and
  Iwasawa-torsion descent to `Module.Finite 𝒪 H²_ψ`, `Module.IsTorsion 𝒪 H²_ψ`, and `Finite M_ψ`.
* `ground_gaussian_ell11_m2_etale_duality`, `ground_irregular37_2i32_etale_duality`,
  `sharpness_evenChar_and_realTwoAdic_obstruction`,
  `sharpness_weight_zero_pole_and_nontorsion_infinite`: concrete arithmetic illustrations at
  `(ℚ(ζ_4), ℓ = 11, m = 2)` and irregular `(ℓ = 37, 2i = 32)`, plus parity and `e = 0` sharpness.

## Scope note

The global continuous étale cohomology comparison between `Sha¹(𝒪_{E, S}, ℚ_ℓ/ℤ_ℓ(-(2m + 1)))` and
`H²_cont(G_{E, S}, ℤ_ℓ(2m + 2))` is not constructed on `klingenSha1Unramified` here; rather,
`IsPoitouTateOddCmDuality` packages an abstract algebraic nine-term kernel exactness hypothesis
on arbitrary `𝒪`-modules `(H1_ψ, Loc1_ψ, H2_ψ)`, from which `dvr_matlis_pairing_of_surjective`
and `poitouTate_injective_matlis_pairing` deduce the injective Matlis pairing, length bound,
finiteness, and Fitting ideal inclusion. Finite-level local Tate duality and archimedean
vanishing are proved unconditionally.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Ch. I §4 & Ch. II §4.
* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer,
  2008, Ch. VIII §§6–7.
* C. Soulé, *$K$-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*,
  *Invent. Math.* **55** (1979), 251–295.
-/

public section

noncomputable section

open IsDedekindDomain IsDiscreteValuationRing IsLocalRing NumberField
open TauCeti TauCeti.ContCohomology NumberTheory.Galois NumberTheory.GaloisRep
open PaperLib.NumberTheory.Automorphic.CongruenceIdeal
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenShapiroCocycle
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4
open PaperLib.NumberTheory.Iwasawa.CongruenceIdeal
open PaperLib.NumberTheory.Iwasawa.BernoulliRegularity
open PaperLib.NumberTheory.Iwasawa.PoitouTateEtaleGreenbergDuality
open PaperLib.NumberTheory.Iwasawa.SouleChernSurjectivity
open PaperLib.Iwasawa.CoatesLichtenbaumTorsion
open scoped BigOperators NumberField Pointwise PowerSeries TensorProduct

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Cartier–Tate Twists, Canonical `Sha¹` / `M_ψ`, and Divisible Matlis Duality -/

section CartierTwistAndShaCarriers

/-- Cartier–Tate dual twist `1 - (-(2m + 1)) = 2m + 2` paired against the Klingen twist
`-(2m + 1)`. -/
@[expose]
def klingenDualTwist (m : ℕ) : ℤ :=
  cartierTateDualTwist (-((2 * m + 1 : ℕ) : ℤ))

/-- Explicit evaluation `klingenDualTwist m = 2m + 2`. -/
@[simp]
theorem klingenDualTwist_eq (m : ℕ) : klingenDualTwist m = ((2 * m + 2 : ℕ) : ℤ) := by
  change (1 : ℤ) - (-((2 * m + 1 : ℕ) : ℤ)) = ((2 * m + 2 : ℕ) : ℤ)
  omega

/-- The Klingen Cartier–Tate dual twist `2m + 2` is even while `-(2m + 1)` is odd. -/
theorem klingenDualTwist_parity (m : ℕ) :
    Even (klingenDualTwist m) ∧ Odd (-((2 * m + 1 : ℕ) : ℤ)) := by
  refine ⟨⟨(m + 1 : ℤ), by rw [klingenDualTwist_eq]; omega⟩, ?_⟩
  exact ⟨-((m + 1 : ℕ) : ℤ), by omega⟩

/-- Complex-conjugation sign parity for an odd character `ψ(c) = -1`: on `-(2m + 1)` the twisted
involution acts by `+1`, while on the Cartier–Tate dual twist `2m + 2` it acts by `-1`. -/
theorem oddChar_complexConj_parity_flip {G 𝒪 : Type*} [Group G] [CommRing 𝒪]
    {c : G} {ψ : G →* 𝒪ˣ} (hodd : ψ c = -1) (m : ℕ) :
    ((-1 : 𝒪) ^ (2 * m + 1)) * (ψ c : 𝒪) = 1 ∧
      ((-1 : 𝒪) ^ (2 * m + 2)) * (ψ c : 𝒪) = -1 := by
  rw [hodd, Units.val_neg, Units.val_one]
  have h1 : (-1 : 𝒪) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
  have h2 : (-1 : 𝒪) ^ (2 * m + 2) = 1 := Even.neg_one_pow ⟨m + 1, by ring⟩
  rw [h1, h2]
  exact ⟨by ring, by ring⟩

/-- Canonical finite set `S = S_{2Nℓ}` of finite places of `E` dividing `2 * N * ℓ`. -/
@[expose]
def klingenRamifiedPlaces (E : Type*) [Field E] (N ℓ : ℕ) :
    Set (HeightOneSpectrum (𝓞 E)) :=
  primesAboveSet E (2 * N * ℓ)

/-- `primesAboveSet E ℓ ⊆ klingenRamifiedPlaces E N ℓ`. -/
theorem primesAboveSet_subset_klingenRamifiedPlaces (E : Type*) [Field E] (N ℓ : ℕ) :
    primesAboveSet E ℓ ⊆ klingenRamifiedPlaces E N ℓ :=
  primesAboveSet_sub_mul_left E (2 * N) ℓ

/-- For `N ≥ 1` and prime `ℓ`, `klingenRamifiedPlaces E N ℓ` is finite. -/
theorem finite_klingenRamifiedPlaces (E : Type*) [Field E] [NumberField E]
    {N ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hN : 1 ≤ N) :
    (klingenRamifiedPlaces E N ℓ).Finite :=
  finite_primesAboveSet E (mul_ne_zero (mul_ne_zero two_ne_zero (by omega)) hℓ.out.ne_zero)

/-- Global unramified-outside-`S_{2Nℓ}` locally-trivial Tate–Shafarevich group
`Sha¹(𝒪_{E, S}, ℚ_ℓ/ℤ_ℓ(-(2m + 1)))`. -/
@[expose]
def klingenSha1Unramified (ℓ : ℕ) [Fact ℓ.Prime] (E : Type*) [Field E] [NumberField E]
    (N m : ℕ) :
    AddSubgroup (H1 (unramifiedOutsideGaloisGroup E (klingenRamifiedPlaces E N ℓ))
      (DivisiblePadicTateTwist
        (unramifiedOutsideCyclotomicChar ℓ E (klingenRamifiedPlaces E N ℓ)
          (primesAboveSet_subset_klingenRamifiedPlaces E N ℓ))
        (-((2 * m + 1 : ℕ) : ℤ)))) :=
  unramifiedOutsideTateShafarevich ℓ E (klingenRamifiedPlaces E N ℓ)
    (primesAboveSet_subset_klingenRamifiedPlaces E N ℓ) (-((2 * m + 1 : ℕ) : ℤ))

/-- Membership characterization for `klingenSha1Unramified`. -/
theorem mem_klingenSha1Unramified_iff (ℓ : ℕ) [Fact ℓ.Prime] (E : Type*) [Field E]
    [NumberField E] (N m : ℕ)
    (c : H1 (unramifiedOutsideGaloisGroup E (klingenRamifiedPlaces E N ℓ))
      (DivisiblePadicTateTwist
        (unramifiedOutsideCyclotomicChar ℓ E (klingenRamifiedPlaces E N ℓ)
          (primesAboveSet_subset_klingenRamifiedPlaces E N ℓ))
        (-((2 * m + 1 : ℕ) : ℤ)))) :
    c ∈ klingenSha1Unramified ℓ E N m ↔
      ∀ v : klingenRamifiedPlaces E N ℓ,
        explicitMap1
          (unramifiedOutsideGaloisGroup E (klingenRamifiedPlaces E N ℓ))
          (DivisiblePadicTateTwist
            (unramifiedOutsideCyclotomicChar ℓ E (klingenRamifiedPlaces E N ℓ)
              (primesAboveSet_subset_klingenRamifiedPlaces E N ℓ))
            (-((2 * m + 1 : ℕ) : ℤ)))
          (Field.absoluteGaloisGroup (v.1.adicCompletion E))
          (DivisiblePadicTateTwist
            (continuousLocalCyclotomicCharacter ℓ (v.1.adicCompletion E))
            (-((2 * m + 1 : ℕ) : ℤ)))
          ((unramifiedOutsideMk E (klingenRamifiedPlaces E N ℓ)).comp
            (Field.absoluteGaloisGroup.map (algebraMap E (v.1.adicCompletion E))))
          { toFun := fun x ↦ ⟨x.val⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
          continuous_of_discreteTopology
          (fun h x ↦ by
            ext1
            change ((unramifiedOutsideCyclotomicChar ℓ E (klingenRamifiedPlaces E N ℓ)
              (primesAboveSet_subset_klingenRamifiedPlaces E N ℓ)
              (unramifiedOutsideMk E (klingenRamifiedPlaces E N ℓ)
                (Field.absoluteGaloisGroup.map (algebraMap E (v.1.adicCompletion E)) h)) ^
                  (-((2 * m + 1 : ℕ) : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • x.val =
              ((continuousLocalCyclotomicCharacter ℓ (v.1.adicCompletion E) h ^
                (-((2 * m + 1 : ℕ) : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • x.val
            rw [unramifiedOutsideCyclotomicChar_mk, localCyclotomicCharacter_map,
              continuousLocalCyclotomicCharacter_apply]) c = 0 :=
  mem_unramifiedOutsideTateShafarevich_iff ℓ E (klingenRamifiedPlaces E N ℓ)
    (primesAboveSet_subset_klingenRamifiedPlaces E N ℓ) (-((2 * m + 1 : ℕ) : ℤ)) c

/-- Canonical Klingen plus-Selmer submodule `Sha¹_+(𝒪_{E, S}, ℚ_ℓ/ℤ_ℓ(-(2m + 1)))` attached to any
`ℤ_[ℓ]`-stable `SelmerStructure` on `galDivisibleTateH1 ℓ E (-(2m + 1))`. -/
@[expose]
def klingenPlusSha.{u} (ℓ : ℕ) [Fact ℓ.Prime] (E : Type u) [Field E] [NumberField E]
    [IsCMField E] (m : ℕ)
    {ι : Type*} {Hloc : ι → Type*} [∀ s, Monoid (Hloc s)] [∀ s, TopologicalSpace (Hloc s)]
    {Nloc : ι → Type*} [∀ s, AddCommGroup (Nloc s)] [∀ s, TopologicalSpace (Nloc s)]
    [∀ s, IsTopologicalAddGroup (Nloc s)] [∀ s, DistribMulAction (Hloc s) (Nloc s)]
    [∀ s, ContinuousSMul (Hloc s) (Nloc s)]
    (𝓕_E : SelmerStructure (Field.absoluteGaloisGroup E)
      (DivisibleTateTwist ℓ (continuousLocalCyclotomicCharacter ℓ E) (-((2 * m + 1 : ℕ) : ℤ)))
      Hloc Nloc)
    (hsmul : ∀ (z : ℤ_[ℓ]) (x : galDivisibleTateH1 ℓ E (-((2 * m + 1 : ℕ) : ℤ))),
      x ∈ 𝓕_E.selmerGroup → z • x ∈ 𝓕_E.selmerGroup) :
    Submodule ℤ_[ℓ] (galDivisibleTateH1 ℓ E (-((2 * m + 1 : ℕ) : ℤ))) :=
  plusSelmerSubmodule ℓ E m 𝓕_E hsmul

/-- The `ψ`-isotypic component `M_ψ` of an `𝒪`-module `M_𝒪` equipped with a `Gal(E/ℚ)`-action `ρ`
for a character `ψ : Gal(E/ℚ) →* 𝒪ˣ`. -/
@[expose]
def klingenIsotypicSha {G 𝒪 M_𝒪 : Type*} [Group G] [Fintype G] [CommRing 𝒪]
    [AddCommGroup M_𝒪] [Module 𝒪 M_𝒪] (ρ : G →* (M_𝒪 →ₗ[𝒪] M_𝒪)) (ψ : G →* 𝒪ˣ) :
    Submodule 𝒪 M_𝒪 :=
  OddIsotypicSplit.charIsotypicSubmodule ρ ψ

end CartierTwistAndShaCarriers

/-! ### 2. Divisible Matlis Duality `Hom_𝒪(H, Frac(𝒪)/𝒪)` and DVR Fitting-Length Identity -/

section DivisibleMatlisDuality

/-- The divisible `𝒪`-module `Frac(𝒪)/𝒪` for a commutative ring `𝒪`, realized as the quotient of
`FractionRing 𝒪` by the `𝒪`-submodule image of `𝒪 → FractionRing 𝒪`. -/
abbrev DvrDivisibleDual (𝒪 : Type*) [CommRing 𝒪] : Type _ :=
  FractionRing 𝒪 ⧸ LinearMap.range (Algebra.linearMap 𝒪 (FractionRing 𝒪))

/-- The `𝒪`-linear Matlis dual `Hom_𝒪(H, Frac(𝒪)/𝒪)` of an `𝒪`-module `H`. -/
abbrev MatlisDual (𝒪 : Type*) [CommRing 𝒪] (H : Type*)
    [AddCommGroup H] [Module 𝒪 H] : Type _ :=
  H →ₗ[𝒪] DvrDivisibleDual 𝒪

/-- Canonical `𝒪`-linear embedding `𝒪 / (ϖ^n) ↪ Frac(𝒪)/𝒪` sending `r mod ϖ^n` to `[r / ϖ^n]`. -/
@[expose]
def dvrQuotientPowToDivisible {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] {ϖ : 𝒪} (hϖ : ϖ ≠ 0)
    (n : ℕ) : (𝒪 ⧸ Ideal.span {ϖ ^ n}) →ₗ[𝒪] DvrDivisibleDual 𝒪 :=
  let base : 𝒪 →ₗ[𝒪] DvrDivisibleDual 𝒪 :=
    (Submodule.mkQ (LinearMap.range (Algebra.linearMap 𝒪 (FractionRing 𝒪)))).comp
      ((LinearMap.mulLeft 𝒪 ((algebraMap 𝒪 (FractionRing 𝒪) (ϖ ^ n))⁻¹)).comp
        (Algebra.linearMap 𝒪 (FractionRing 𝒪)))
  Submodule.liftQ (Ideal.span {ϖ ^ n}) base (by
    intro r hr
    rw [LinearMap.mem_ker]
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
    have hpow : algebraMap 𝒪 (FractionRing 𝒪) (ϖ ^ n) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective 𝒪 (FractionRing 𝒪))).mpr (pow_ne_zero n hϖ)
    change Submodule.Quotient.mk
      ((algebraMap 𝒪 (FractionRing 𝒪) (ϖ ^ n))⁻¹ *
        algebraMap 𝒪 (FractionRing 𝒪) (ϖ ^ n * c)) = (0 : DvrDivisibleDual 𝒪)
    rw [Submodule.Quotient.mk_eq_zero, map_mul, inv_mul_cancel_left₀ hpow]
    exact ⟨c, rfl⟩)

/-- Evaluation of `dvrQuotientPowToDivisible` on a residue class. -/
theorem dvrQuotientPowToDivisible_mk {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] {ϖ : 𝒪} (hϖ : ϖ ≠ 0)
    (n : ℕ) (r : 𝒪) :
    dvrQuotientPowToDivisible hϖ n (Ideal.Quotient.mk (Ideal.span {ϖ ^ n}) r) =
      Submodule.Quotient.mk
        ((algebraMap 𝒪 (FractionRing 𝒪) (ϖ ^ n))⁻¹ * algebraMap 𝒪 (FractionRing 𝒪) r) := rfl

/-- Over any integral domain `𝒪`, `dvrQuotientPowToDivisible` is injective. -/
theorem dvrQuotientPowToDivisible_injective {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] {ϖ : 𝒪}
    (hϖ : ϖ ≠ 0) (n : ℕ) :
    Function.Injective (dvrQuotientPowToDivisible hϖ n) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [LinearMap.mem_ker, dvrQuotientPowToDivisible_mk, Submodule.Quotient.mk_eq_zero] at hq
  obtain ⟨c, hc⟩ := hq
  have hpow : algebraMap 𝒪 (FractionRing 𝒪) (ϖ ^ n) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective 𝒪 (FractionRing 𝒪))).mpr (pow_ne_zero n hϖ)
  have hmul : algebraMap 𝒪 (FractionRing 𝒪) r = algebraMap 𝒪 (FractionRing 𝒪) (ϖ ^ n * c) := by
    rw [map_mul]
    calc algebraMap 𝒪 (FractionRing 𝒪) r
        = algebraMap 𝒪 (FractionRing 𝒪) (ϖ ^ n) *
            ((algebraMap 𝒪 (FractionRing 𝒪) (ϖ ^ n))⁻¹ * algebraMap 𝒪 (FractionRing 𝒪) r) := by
          rw [mul_inv_cancel_left₀ hpow]
      _ = algebraMap 𝒪 (FractionRing 𝒪) (ϖ ^ n) * algebraMap 𝒪 (FractionRing 𝒪) c := by
          rw [← hc]; rfl
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨c, IsFractionRing.injective 𝒪 (FractionRing 𝒪) hmul⟩

/-- Over a DVR `𝒪` with uniformizer `ϖ`, the image of `𝒪/(ϖ^n) ↪ Frac(𝒪)/𝒪` is precisely the
`ϖ^n`-torsion submodule of `Frac(𝒪)/𝒪`. -/
theorem mem_range_dvrQuotientPowToDivisible_iff {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {ϖ : 𝒪} (hϖ : Irreducible ϖ) (n : ℕ) (x : DvrDivisibleDual 𝒪) :
    x ∈ LinearMap.range (dvrQuotientPowToDivisible hϖ.ne_zero n) ↔ (ϖ ^ n) • x = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [← map_smul]
    have h0 : (ϖ ^ n) • Ideal.Quotient.mk (Ideal.span {ϖ ^ n}) r = 0 := by
      change Ideal.Quotient.mk (Ideal.span {ϖ ^ n}) (ϖ ^ n * r) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨r, rfl⟩
    rw [h0, map_zero]
  · intro htor
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at htor
    obtain ⟨r, hr⟩ := htor
    have hpow : algebraMap 𝒪 (FractionRing 𝒪) (ϖ ^ n) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective 𝒪 (FractionRing 𝒪))).mpr
        (pow_ne_zero n hϖ.ne_zero)
    have hz : z = (algebraMap 𝒪 (FractionRing 𝒪) (ϖ ^ n))⁻¹ * algebraMap 𝒪 (FractionRing 𝒪) r := by
      have hmul : algebraMap 𝒪 (FractionRing 𝒪) (ϖ ^ n) * z = algebraMap 𝒪 (FractionRing 𝒪) r := by
        simpa [Algebra.smul_def] using hr.symm
      rw [← hmul, inv_mul_cancel_left₀ hpow]
    refine ⟨Ideal.Quotient.mk (Ideal.span {ϖ ^ n}) r, ?_⟩
    rw [dvrQuotientPowToDivisible_mk, ← hz]

/-- Canonical `𝒪`-linear isomorphism `MatlisDual 𝒪 H ≃ₗ[𝒪] (H →ₗ[𝒪] 𝒪 / (ϖ^n))` for every
`ϖ^n`-torsion `𝒪`-module `H` over a DVR `𝒪`. -/
@[expose]
def matlisDualEquivTorsionHom {𝒪 H : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [AddCommGroup H] [Module 𝒪 H] {ϖ : 𝒪} (hϖ : Irreducible ϖ)
    {n : ℕ} (htor : ∀ x : H, (ϖ ^ n) • x = 0) :
    MatlisDual 𝒪 H ≃ₗ[𝒪] (H →ₗ[𝒪] (𝒪 ⧸ Ideal.span {ϖ ^ n})) := by
  let emb := dvrQuotientPowToDivisible hϖ.ne_zero n
  have hemb_inj : Function.Injective emb := dvrQuotientPowToDivisible_injective hϖ.ne_zero n
  let toRan : (𝒪 ⧸ Ideal.span {ϖ ^ n}) ≃ₗ[𝒪] LinearMap.range emb :=
    LinearEquiv.ofInjective emb hemb_inj
  have hmem : ∀ (φ : MatlisDual 𝒪 H) (x : H), φ x ∈ LinearMap.range emb := fun φ x ↦ by
    rw [mem_range_dvrQuotientPowToDivisible_iff hϖ n, ← map_smul, htor x, map_zero]
  refine LinearEquiv.ofLinearMap
    { toFun := fun φ ↦
        { toFun := fun x ↦ toRan.symm ⟨φ x, hmem φ x⟩
          map_add' := fun x y ↦ by
            apply toRan.injective
            apply Subtype.ext
            simp [toRan, map_add]
          map_smul' := fun r x ↦ by
            apply toRan.injective
            apply Subtype.ext
            simp [toRan, map_smul] }
      map_add' := fun φ₁ φ₂ ↦ LinearMap.ext fun x ↦ by
        apply toRan.injective
        apply Subtype.ext
        simp [toRan]
      map_smul' := fun r φ ↦ LinearMap.ext fun x ↦ by
        apply toRan.injective
        apply Subtype.ext
        simp [toRan] }
    (LinearMap.llcomp 𝒪 H (𝒪 ⧸ Ideal.span {ϖ ^ n}) (DvrDivisibleDual 𝒪) emb)
    (LinearMap.ext fun ψ ↦ LinearMap.ext fun x ↦ by
      apply toRan.injective
      apply Subtype.ext
      simp [toRan])
    (LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ by
      change emb (toRan.symm ⟨φ x, hmem φ x⟩) = φ x
      exact congrArg Subtype.val (toRan.apply_symm_apply ⟨φ x, hmem φ x⟩))

/-- Every finite-length module `H` over a DVR `𝒪` is killed by `ϖ ^ (Module.length 𝒪 H).toNat`
and is finitely generated and torsion over `𝒪`. -/
theorem exists_uniformizer_pow_annihilates_of_isFiniteLength {𝒪 H : Type*} [CommRing 𝒪]
    [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [AddCommGroup H] [Module 𝒪 H] {ϖ : 𝒪}
    (hϖ : Irreducible ϖ) (hfl : IsFiniteLength 𝒪 H) :
    Module.Finite 𝒪 H ∧
      ∃ n : ℕ, ∀ x : H, (ϖ ^ n) • x = 0 := by
  induction hfl with
  | @of_subsingleton M₀ _ _ _ =>
    exact ⟨⟨⟨∅, eq_top_iff.mpr fun x _ ↦
      (Subsingleton.elim x 0).symm ▸ Submodule.zero_mem _⟩⟩,
      0, fun x ↦ Subsingleton.elim _ _⟩
  | @of_simple_quotient M₀ _ _ N hsimp _ ih =>
    obtain ⟨hfinN, k, hk⟩ := ih
    let _ : Module.Finite 𝒪 N := hfinN
    obtain ⟨eQ⟩ := dvr_simpleModule_nonempty_equiv hϖ hsimp
    have _ : Module.Finite 𝒪 (M₀ ⧸ N) := Module.Finite.equiv eQ.symm
    refine ⟨Module.Finite.of_submodule_quotient N, k + 1, fun x ↦ ?_⟩
    have hq0 : ϖ • (N.mkQ x) = 0 := by
      apply eQ.injective
      rw [map_smul, map_zero]
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (eQ (N.mkQ x))
      rw [← hr]
      change Ideal.Quotient.mk (Ideal.span {ϖ}) (ϖ * r) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨r, rfl⟩
    have hmem : ϖ • x ∈ N := by
      rw [← Submodule.Quotient.mk_eq_zero N]
      change N.mkQ (ϖ • x) = 0
      rwa [map_smul]
    have hkn := hk ⟨ϖ • x, hmem⟩
    have hval : (ϖ ^ k) • (ϖ • x) = 0 := congrArg Subtype.val hkn
    rw [pow_succ, mul_smul]
    exact hval

/-- **Exact Matlis Dual Length Equality over a DVR**: for every finite-length `𝒪`-module `H`,
`Module.length 𝒪 (MatlisDual 𝒪 H) = Module.length 𝒪 H`. -/
theorem length_matlisDual_eq {𝒪 H : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [AddCommGroup H] [Module 𝒪 H]
    (hfin : Module.length 𝒪 H < ⊤) :
    Module.length 𝒪 (MatlisDual 𝒪 H) = Module.length 𝒪 H := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible 𝒪
  obtain ⟨_, n, htor⟩ :=
    exists_uniformizer_pow_annihilates_of_isFiniteLength hϖ (Module.length_ne_top_iff.mp hfin.ne)
  rw [(matlisDualEquivTorsionHom hϖ htor).length_eq]
  exact dvr_length_hom_torsion_eq_length hϖ hfin htor

/-- Every finite-length module over a discrete valuation ring is finitely generated. -/
theorem dvr_module_finite_of_length_lt_top {𝒪 H : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [AddCommGroup H] [Module 𝒪 H]
    (hlen : Module.length 𝒪 H < ⊤) : Module.Finite 𝒪 H := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible 𝒪
  exact (exists_uniformizer_pow_annihilates_of_isFiniteLength hϖ
    (Module.length_ne_top_iff.mp hlen.ne)).1

/-- **Exact Zeroth Fitting Ideal Formula over a DVR**: for any finite-length `𝒪`-module `H`,
`TauCeti.fittingIdeal 𝒪 H 0 = IsLocalRing.maximalIdeal 𝒪 ^ (length_𝒪 H).toNat`. The typeclass
argument `[Module.Finite 𝒪 H]` is required to form `TauCeti.fittingIdeal 𝒪 H 0` and is already
implied by `hlen` via `dvr_module_finite_of_length_lt_top`. -/
theorem dvr_fittingIdeal_zero_eq_pow.{u, v} {𝒪 : Type u} {H : Type v} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [AddCommGroup H] [Module 𝒪 H] [Module.Finite 𝒪 H]
    (hlen : Module.length 𝒪 H < ⊤) :
    TauCeti.fittingIdeal 𝒪 H 0 =
      IsLocalRing.maximalIdeal 𝒪 ^ ENat.toNat (Module.length 𝒪 H) := by
  have haux : ∀ {M : Type v} [AddCommGroup M] [Module 𝒪 M],
      IsFiniteLength 𝒪 M → ∀ [Module.Finite 𝒪 M],
        TauCeti.fittingIdeal 𝒪 M 0 =
          IsLocalRing.maximalIdeal 𝒪 ^ ENat.toNat (Module.length 𝒪 M) := by
    intro M _ _ hfl
    induction hfl with
    | @of_subsingleton M₀ _ _ _ =>
      intro _
      rw [Module.length_eq_zero_iff.mpr inferInstance, ENat.toNat_zero, pow_zero, Ideal.one_eq_top,
        TauCeti.fittingIdeal_zero_eq_top_iff.mpr inferInstance]
    | @of_simple_quotient M₀ _ _ N hsimp hflN ih =>
      intro _
      let _ : Module.Finite 𝒪 N := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian N)
      let _ : Module.Finite 𝒪 (M₀ ⧸ N) := inferInstance
      obtain ⟨I, hI_max, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hsimp
      have hI_eq : I = IsLocalRing.maximalIdeal 𝒪 := IsLocalRing.eq_maximalIdeal hI_max
      subst hI_eq
      have hquadQ : TauCeti.IsQuadraticallyPresented 𝒪 (M₀ ⧸ N) :=
        ((TauCeti.isQuadraticallyPresented_quotient_iff (IsLocalRing.maximalIdeal 𝒪)).mpr
          (IsPrincipalIdealRing.principal _)).of_equiv e.symm
      have hfittQ : TauCeti.fittingIdeal 𝒪 (M₀ ⧸ N) 0 = IsLocalRing.maximalIdeal 𝒪 :=
        (TauCeti.fittingIdeal_congr e 0).trans
          (TauCeti.fittingIdeal_quotient_zero (IsLocalRing.maximalIdeal 𝒪))
      have hlen_add : Module.length 𝒪 M₀ = Module.length 𝒪 N + 1 := by
        rw [Module.length_eq_add_of_exact N.subtype N.mkQ (Submodule.subtype_injective N)
          N.mkQ_surjective (LinearMap.exact_subtype_mkQ N), Module.length_eq_one_iff.mpr hsimp]
      have hN_ne : Module.length 𝒪 N ≠ ⊤ := Module.length_ne_top_iff.mpr hflN
      have htoNat : ENat.toNat (Module.length 𝒪 M₀) = ENat.toNat (Module.length 𝒪 N) + 1 := by
        conv_lhs =>
          rw [hlen_add, ← ENat.natCast_toNat hN_ne, ← Nat.cast_one, ← Nat.cast_add,
            ENat.toNat_natCast]
      rw [TauCeti.fittingIdeal_eq_mul_of_exact (Submodule.subtype_injective N) N.mkQ_surjective
        (LinearMap.exact_subtype_mkQ N) hquadQ, ih, hfittQ, htoNat, pow_succ]
  exact haux (Module.length_ne_top_iff.mp hlen.ne)

/-- **Finite-Length Cardinality Formula over a Local Ring with Finite Residue Field**: every
finite-length module `H` is finite of exact cardinality
`Nat.card (𝒪 ⧸ 𝔪) ^ (Module.length 𝒪 H).toNat`. -/
theorem localRing_finite_and_natCard_of_length_lt_top.{u, v} {𝒪 : Type u} {H : Type v}
    [CommRing 𝒪] [IsLocalRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [AddCommGroup H] [Module 𝒪 H] (hlen : Module.length 𝒪 H < ⊤) :
    Finite H ∧
      Nat.card H =
        (Nat.card (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)) ^ ENat.toNat (Module.length 𝒪 H) := by
  have haux : ∀ {M : Type v} [AddCommGroup M] [Module 𝒪 M],
      IsFiniteLength 𝒪 M →
        Finite M ∧
          Nat.card M =
            (Nat.card (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)) ^ ENat.toNat (Module.length 𝒪 M) := by
    intro M _ _ hfl
    induction hfl with
    | @of_subsingleton M₀ _ _ _ =>
      let _ : Unique M₀ := uniqueOfSubsingleton (0 : M₀)
      exact ⟨inferInstance, by
        rw [Nat.card_unique, Module.length_eq_zero_iff.mpr inferInstance, ENat.toNat_zero,
          pow_zero]⟩
    | @of_simple_quotient M₀ _ _ N hsimp hflN ih =>
      obtain ⟨hfinN, hcardN⟩ := ih
      let _ : Finite N := hfinN
      obtain ⟨I, hI_max, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hsimp
      have hI_eq : I = IsLocalRing.maximalIdeal 𝒪 := IsLocalRing.eq_maximalIdeal hI_max
      subst hI_eq
      let _ : Finite (M₀ ⧸ N) :=
        Finite.of_equiv (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪) e.symm.toEquiv
      let s : (M₀ ⧸ N) → M₀ := Function.surjInv (Submodule.mkQ_surjective N)
      have hs : ∀ q : M₀ ⧸ N, N.mkQ (s q) = q := Function.surjInv_eq (Submodule.mkQ_surjective N)
      let eProd : M₀ ≃ (M₀ ⧸ N) × N :=
        { toFun := fun x ↦ (N.mkQ x, ⟨x - s (N.mkQ x), (Submodule.Quotient.mk_eq_zero N).mp (by
            change N.mkQ (x - s (N.mkQ x)) = 0
            rw [map_sub, hs, sub_self])⟩)
          invFun := fun p ↦ s p.1 + p.2.1
          left_inv := fun x ↦ by simp
          right_inv := fun ⟨q, y⟩ ↦ by
            have hq : N.mkQ (s q + y.1) = q := by
              rw [map_add, hs, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr y.2,
                add_zero]
            refine Prod.ext hq (Subtype.ext ?_)
            change s q + y.1 - s (N.mkQ (s q + y.1)) = y.1
            rw [hq, add_sub_cancel_left] }
      have hlen_add : Module.length 𝒪 M₀ = Module.length 𝒪 N + 1 := by
        rw [Module.length_eq_add_of_exact N.subtype N.mkQ (Submodule.subtype_injective N)
          N.mkQ_surjective (LinearMap.exact_subtype_mkQ N), Module.length_eq_one_iff.mpr hsimp]
      have hN_ne : Module.length 𝒪 N ≠ ⊤ := Module.length_ne_top_iff.mpr hflN
      have htoNat : ENat.toNat (Module.length 𝒪 M₀) = ENat.toNat (Module.length 𝒪 N) + 1 := by
        conv_lhs =>
          rw [hlen_add, ← ENat.natCast_toNat hN_ne, ← Nat.cast_one, ← Nat.cast_add,
            ENat.toNat_natCast]
      refine ⟨Finite.of_equiv _ eProd.symm, ?_⟩
      rw [Nat.card_congr eProd, Nat.card_prod, Nat.card_congr e.toEquiv, hcardN, htoNat, pow_succ']
  exact haux (Module.length_ne_top_iff.mp hlen.ne)

/-- Alias of `localRing_finite_and_natCard_of_length_lt_top` retained for compatibility. -/
theorem dvr_finite_and_natCard_of_length_lt_top.{u, v} {𝒪 : Type u} {H : Type v} [CommRing 𝒪]
    [IsLocalRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)] [AddCommGroup H] [Module 𝒪 H]
    (hlen : Module.length 𝒪 H < ⊤) :
    Finite H ∧
      Nat.card H =
        (Nat.card (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)) ^ ENat.toNat (Module.length 𝒪 H) :=
  localRing_finite_and_natCard_of_length_lt_top hlen

/-- Contravariant Matlis dual functor `MatlisDual 𝒪 B →ₗ[𝒪] MatlisDual 𝒪 A`. -/
@[expose]
def matlisDualMap {𝒪 A B : Type*} [CommRing 𝒪]
    [AddCommGroup A] [Module 𝒪 A] [AddCommGroup B] [Module 𝒪 B]
    (f : A →ₗ[𝒪] B) : MatlisDual 𝒪 B →ₗ[𝒪] MatlisDual 𝒪 A :=
  LinearMap.lcomp 𝒪 (DvrDivisibleDual 𝒪) f

/-- Pullback along a surjective `𝒪`-linear map is injective on `MatlisDual`. -/
theorem matlisDualMap_injective_of_surjective {𝒪 A B : Type*} [CommRing 𝒪]
    [AddCommGroup A] [Module 𝒪 A] [AddCommGroup B] [Module 𝒪 B]
    {f : A →ₗ[𝒪] B} (hf : Function.Surjective f) :
    Function.Injective (matlisDualMap f) := by
  intro φ₁ φ₂ h
  apply LinearMap.ext
  intro b
  obtain ⟨a, rfl⟩ := hf b
  exact LinearMap.congr_fun h a

/-- **Matlis Self-Duality on Finite-Length DVR Modules**: every finite-length module `H` over a
DVR `𝒪` admits an `𝒪`-linear isomorphism `H ≃ₗ[𝒪] MatlisDual 𝒪 H`. -/
theorem dvr_finiteLength_selfDual_nonempty {𝒪 H : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [AddCommGroup H] [Module 𝒪 H]
    (hfin : Module.length 𝒪 H < ⊤) :
    Nonempty (H ≃ₗ[𝒪] MatlisDual 𝒪 H) := by
  classical
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible 𝒪
  have hfl : IsFiniteLength 𝒪 H := Module.length_ne_top_iff.mp hfin.ne
  obtain ⟨hfinH, N, htorN⟩ := exists_uniformizer_pow_annihilates_of_isFiniteLength hϖ hfl
  have _ : Module.Finite 𝒪 H := hfinH
  have hHtors : Module.IsTorsion 𝒪 H := fun x ↦
    ⟨⟨ϖ ^ N, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero N hϖ.ne_zero)⟩, htorN x⟩
  obtain ⟨ι, hfin_ι, q, hq, e, ⟨eSum⟩⟩ := Module.equiv_directSum_of_isTorsion hHtors
  let _ : Fintype ι := hfin_ι
  have hI (i : ι) : (𝒪 ∙ q i ^ e i) = Ideal.span {ϖ ^ e i} := by
    rw [Ideal.submodule_span_eq, ← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow,
      ← (hq i).maximalIdeal_eq, ← hϖ.maximalIdeal_eq]
  let ePi : H ≃ₗ[𝒪] ∀ i : ι, 𝒪 ⧸ Ideal.span {ϖ ^ e i} :=
    eSum.trans ((DirectSum.linearEquivFunOnFintype 𝒪 ι _).trans
      (LinearEquiv.piCongrRight fun i ↦ Submodule.quotEquivOfEq _ _ (hI i)))
  let M : ℕ := Finset.univ.sup e + N
  have hleM : ∀ i : ι, e i ≤ M := fun i ↦
    (Finset.le_sup (f := e) (Finset.mem_univ i)).trans (Nat.le_add_right _ N)
  have htorM : ∀ x : H, (ϖ ^ M) • x = 0 := fun x ↦ by
    rw [show M = Finset.univ.sup e + N from rfl, pow_add, mul_smul, htorN x, smul_zero]
  let eDual1 : MatlisDual 𝒪 H ≃ₗ[𝒪] (H →ₗ[𝒪] (𝒪 ⧸ Ideal.span {ϖ ^ M})) :=
    matlisDualEquivTorsionHom hϖ htorM
  let eDual2 : (H →ₗ[𝒪] (𝒪 ⧸ Ideal.span {ϖ ^ M})) ≃ₗ[𝒪]
      ((∀ i : ι, 𝒪 ⧸ Ideal.span {ϖ ^ e i}) →ₗ[𝒪] (𝒪 ⧸ Ideal.span {ϖ ^ M})) :=
    LinearEquiv.congrLeft (𝒪 ⧸ Ideal.span {ϖ ^ M}) 𝒪 ePi
  let eDual3 : ((∀ i : ι, 𝒪 ⧸ Ideal.span {ϖ ^ e i}) →ₗ[𝒪] (𝒪 ⧸ Ideal.span {ϖ ^ M})) ≃ₗ[𝒪]
      ∀ i : ι, 𝒪 ⧸ Ideal.span {ϖ ^ e i} :=
    homPiCyclicDvrEquiv hϖ hleM
  exact ⟨ePi.trans ((eDual1.trans (eDual2.trans eDual3)).symm)⟩

/-- Canonical bidual evaluation map `H →ₗ[𝒪] MatlisDual 𝒪 (MatlisDual 𝒪 H)`. -/
@[expose]
def matlisBidualEval (𝒪 H : Type*) [CommRing 𝒪] [AddCommGroup H] [Module 𝒪 H] :
    H →ₗ[𝒪] MatlisDual 𝒪 (MatlisDual 𝒪 H) where
  toFun x :=
    { toFun := fun φ ↦ φ x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_add' x y := LinearMap.ext fun φ ↦ map_add φ x y
  map_smul' r x := LinearMap.ext fun φ ↦ map_smul φ r x

/-- Over a DVR `𝒪`, `matlisBidualEval` is injective on every finite-length module `H`. -/
theorem matlisBidualEval_injective {𝒪 H : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [AddCommGroup H] [Module 𝒪 H]
    (hfin : Module.length 𝒪 H < ⊤) :
    Function.Injective (matlisBidualEval 𝒪 H) := by
  classical
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible 𝒪
  obtain ⟨_, N, htorN⟩ :=
    exists_uniformizer_pow_annihilates_of_isFiniteLength hϖ (Module.length_ne_top_iff.mp hfin.ne)
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  by_contra hx0
  let Sx : Submodule 𝒪 H := 𝒪 ∙ x
  let I : Ideal 𝒪 := Module.annihilator 𝒪 Sx
  have hI_ne_top : I ≠ ⊤ := fun htop ↦ hx0 <| by
    have h1 : (1 : 𝒪) ∈ I := htop ▸ Submodule.mem_top
    have := Module.mem_annihilator.mp h1 ⟨x, Submodule.mem_span_singleton_self x⟩
    simpa using congrArg Subtype.val this
  have hI_ne_bot : I ≠ ⊥ := fun hbot ↦ by
    have hmem : ϖ ^ N ∈ I := Module.mem_annihilator.mpr fun ⟨y, _⟩ ↦ by
      apply Subtype.ext
      exact htorN y
    rw [hbot, Submodule.mem_bot] at hmem
    exact pow_ne_zero N hϖ.ne_zero hmem
  obtain ⟨k, hk⟩ := ideal_eq_span_pow_irreducible hI_ne_bot hϖ
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have h0 : k = 0 := by omega
    rw [h0, pow_zero, Ideal.span_singleton_one] at hk
    exact hI_ne_top hk
  have hk_le_N : k ≤ N := by
    have hmem : ϖ ^ N ∈ Ideal.span {ϖ ^ k} := hk ▸ Module.mem_annihilator.mpr fun ⟨y, _⟩ ↦
      Subtype.ext (htorN y)
    rw [Ideal.mem_span_singleton] at hmem
    by_contra hgt
    obtain ⟨c, hc⟩ := hmem
    have hpow : ϖ ^ k = ϖ ^ N * ϖ ^ (k - N) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hpow, mul_assoc] at hc
    have h1 : (1 : 𝒪) = ϖ ^ (k - N) * c :=
      mul_left_cancel₀ (pow_ne_zero N hϖ.ne_zero) (by rw [mul_one]; exact hc)
    have hu : IsUnit (ϖ ^ (k - N)) := IsUnit.of_mul_eq_one c h1.symm
    rw [show k - N = (k - N - 1) + 1 by omega, pow_succ'] at hu
    exact hϖ.not_isUnit (isUnit_of_mul_isUnit_left hu)
  let mkSx : 𝒪 →ₗ[𝒪] Sx := LinearMap.toSpanSingleton 𝒪 Sx ⟨x, Submodule.mem_span_singleton_self x⟩
  have hmkSx_surj : Function.Surjective mkSx := fun ⟨y, hy⟩ ↦ by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨r, Subtype.ext rfl⟩
  have hmkSx_ker : LinearMap.ker mkSx = Ideal.span {ϖ ^ k} := by
    rw [← hk]
    ext r
    simp only [LinearMap.mem_ker, mkSx, LinearMap.toSpanSingleton_apply, I,
      Module.mem_annihilator]
    constructor
    · intro hr ⟨y, hy⟩
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hy
      apply Subtype.ext
      have hrx : r • x = 0 := congrArg Subtype.val hr
      change r • (s • x) = 0
      rw [smul_comm, hrx, smul_zero]
    · intro hall
      exact hall ⟨x, Submodule.mem_span_singleton_self x⟩
  let eSx : Sx ≃ₗ[𝒪] (𝒪 ⧸ Ideal.span {ϖ ^ k}) :=
    (mkSx.quotKerEquivOfSurjective hmkSx_surj).symm.trans
      (Submodule.quotEquivOfEq _ _ hmkSx_ker)
  let g0 : Sx →ₗ[𝒪] (𝒪 ⧸ Ideal.span {ϖ ^ N}) :=
    (dvrSubPowMulMap ϖ hk_le_N).comp eSx.toLinearMap
  obtain ⟨g, hg⟩ :=
    dvr_torsion_hom_extension hϖ htorN Sx.subtype (Submodule.subtype_injective Sx) g0
  let φ : MatlisDual 𝒪 H := (dvrQuotientPowToDivisible hϖ.ne_zero N).comp g
  have hφx : φ x = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) φ
  have hgx : g x = 0 := dvrQuotientPowToDivisible_injective hϖ.ne_zero N
    (hφx.trans (map_zero _).symm)
  have hg0x : g0 ⟨x, Submodule.mem_span_singleton_self x⟩ = 0 := by
    have hcomp := LinearMap.congr_fun hg ⟨x, Submodule.mem_span_singleton_self x⟩
    simpa [LinearMap.comp_apply] using hcomp.symm.trans hgx
  have heSx_x : eSx ⟨x, Submodule.mem_span_singleton_self x⟩ =
      Ideal.Quotient.mk (Ideal.span {ϖ ^ k}) 1 := by
    have hmk1 : mkSx 1 = ⟨x, Submodule.mem_span_singleton_self x⟩ := Subtype.ext (one_smul 𝒪 x)
    rw [← hmk1]
    have h2 : (mkSx.quotKerEquivOfSurjective hmkSx_surj).symm (mkSx 1) =
        Submodule.Quotient.mk (p := LinearMap.ker mkSx) 1 :=
      (mkSx.quotKerEquivOfSurjective hmkSx_surj).injective (by
        rw [LinearEquiv.apply_symm_apply, LinearMap.quotKerEquivOfSurjective_apply_mk])
    change Submodule.quotEquivOfEq _ _ hmkSx_ker
      ((mkSx.quotKerEquivOfSurjective hmkSx_surj).symm (mkSx 1)) = _
    rw [h2]; rfl
  have h10 : dvrSubPowMulMap ϖ hk_le_N (Ideal.Quotient.mk (Ideal.span {ϖ ^ k}) 1) = 0 := by
    rwa [← heSx_x]
  have hmk0 : Ideal.Quotient.mk (Ideal.span {ϖ ^ k}) (1 : 𝒪) = 0 :=
    dvrSubPowMulMap_injective hϖ hk_le_N (h10.trans (map_zero _).symm)
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hmk0
  obtain ⟨d, hd⟩ := hmk0
  have hu : IsUnit (ϖ ^ k) := IsUnit.of_mul_eq_one d hd.symm
  rw [show k = (k - 1) + 1 by omega, pow_succ'] at hu
  exact hϖ.not_isUnit (isUnit_of_mul_isUnit_left hu)

/-- **Matlis Bidual Reflexivity**: for every finite-length module `H` over a DVR `𝒪`,
`matlisBidualEval 𝒪 H` is an `𝒪`-linear isomorphism `H ≃ₗ[𝒪] MatlisDual 𝒪 (MatlisDual 𝒪 H)`. -/
@[expose]
def matlisBidualEquiv {𝒪 H : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [AddCommGroup H] [Module 𝒪 H] (hfin : Module.length 𝒪 H < ⊤) :
    H ≃ₗ[𝒪] MatlisDual 𝒪 (MatlisDual 𝒪 H) := by
  have hinj : Function.Injective (matlisBidualEval 𝒪 H) := matlisBidualEval_injective hfin
  have hlenD : Module.length 𝒪 (MatlisDual 𝒪 H) < ⊤ := by
    rw [length_matlisDual_eq hfin]; exact hfin
  have hlenEq : Module.length 𝒪 (MatlisDual 𝒪 (MatlisDual 𝒪 H)) = Module.length 𝒪 H := by
    rw [length_matlisDual_eq hlenD, length_matlisDual_eq hfin]
  have hsurj : Function.Surjective (matlisBidualEval 𝒪 H) := by
    have hranLen : Module.length 𝒪 (LinearMap.range (matlisBidualEval 𝒪 H)) =
        Module.length 𝒪 H :=
      (LinearEquiv.ofInjective (matlisBidualEval 𝒪 H) hinj).symm.length_eq
    have hex := Module.length_eq_add_of_exact
      (LinearMap.range (matlisBidualEval 𝒪 H)).subtype
      (LinearMap.range (matlisBidualEval 𝒪 H)).mkQ
      (Submodule.subtype_injective _) (Submodule.mkQ_surjective _)
      (LinearMap.exact_subtype_mkQ _)
    rw [hlenEq, hranLen] at hex
    have hq0 : Module.length 𝒪 (MatlisDual 𝒪 (MatlisDual 𝒪 H) ⧸
        LinearMap.range (matlisBidualEval 𝒪 H)) = 0 := by
      have hne : Module.length 𝒪 H ≠ ⊤ := hfin.ne
      lift Module.length 𝒪 H to ℕ using hne with n hn
      rcases eq_or_ne
          (Module.length 𝒪 (MatlisDual 𝒪 (MatlisDual 𝒪 H) ⧸
            LinearMap.range (matlisBidualEval 𝒪 H))) ⊤ with htop | hqne
      · rw [htop, add_top] at hex
        exact absurd hex (ENat.natCast_ne_top n)
      · lift Module.length 𝒪 (MatlisDual 𝒪 (MatlisDual 𝒪 H) ⧸
            LinearMap.range (matlisBidualEval 𝒪 H)) to ℕ using hqne with q hq
        rw [← Nat.cast_add] at hex
        have hnat : n = n + q := Nat.cast_injective hex
        have : q = 0 := by omega
        simp [this]
    have hsub : Subsingleton (MatlisDual 𝒪 (MatlisDual 𝒪 H) ⧸
        LinearMap.range (matlisBidualEval 𝒪 H)) := Module.length_eq_zero_iff.mp hq0
    intro y
    have hmem : y ∈ LinearMap.range (matlisBidualEval 𝒪 H) :=
      (Submodule.Quotient.mk_eq_zero _).mp (Subsingleton.elim _ 0)
    exact hmem
  exact LinearEquiv.ofBijective (matlisBidualEval 𝒪 H) ⟨hinj, hsurj⟩

end DivisibleMatlisDuality

/-! ### 3. Local Tate Duality at Finite Places and Archimedean Vanishing for Odd CM Fields -/

section LocalTateAndArchimedean

/-- Local Tate duality at every finite place `v` for Klingen weight `-(2m + 1)` and dual weight
`2m + 2`: over every finite completion `E_v`,
`#H²(G_{E_v}, (ℤ/ℓ^n)(-(2m+1))) = #H⁰(G_{E_v}, (ℤ/ℓ^n)(2m+2))` and conversely. -/
theorem klingen_local_tate_duality_finite_place
    (E : Type) [Field E] [NumberField E] (v : HeightOneSpectrum (𝓞 E))
    (ℓ : ℕ) [Fact ℓ.Prime] (n m : ℕ) :
    Nat.card (H2 (AbsoluteGaloisGroup (v.adicCompletion E))
        (ModPowTateTwist (v.adicCompletion E) ℓ n (-((2 * m + 1 : ℕ) : ℤ)))) =
      Nat.card (H0 (AbsoluteGaloisGroup (v.adicCompletion E))
        (ModPowTateTwist (v.adicCompletion E) ℓ n (klingenDualTwist m))) ∧
    Nat.card (H2 (AbsoluteGaloisGroup (v.adicCompletion E))
        (ModPowTateTwist (v.adicCompletion E) ℓ n (klingenDualTwist m))) =
      Nat.card (H0 (AbsoluteGaloisGroup (v.adicCompletion E))
        (ModPowTateTwist (v.adicCompletion E) ℓ n (-((2 * m + 1 : ℕ) : ℤ)))) := by
  have h2 : 1 - klingenDualTwist m = -((2 * m + 1 : ℕ) : ℤ) := by
    rw [klingenDualTwist_eq]; omega
  refine ⟨?_, ?_⟩
  · exact natCard_h2_modPowTateTwist_eq_h0_dual (v.adicCompletion E) ℓ n (-((2 * m + 1 : ℕ) : ℤ))
  · have h := natCard_h2_modPowTateTwist_eq_h0_dual (v.adicCompletion E) ℓ n (klingenDualTwist m)
    generalize 1 - klingenDualTwist m = j at h h2
    subst h2
    exact h

/-- Local Euler characteristic at `v ∣ ℓ` and at tame places `v ∤ ℓ` for Klingen weight
`-(2m + 1)` and dual weight `2m + 2`. -/
theorem klingen_local_eulerChar_at_ell_and_away
    (K : Type) [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (p ℓ : ℕ) [hp : Fact p.Prime] [hℓ : Fact ℓ.Prime]
    [FinitePadicExtension K p] (n m : ℕ) :
    (p = ℓ →
      Nat.card (H1 (AbsoluteGaloisGroup K)
          (ModPowTateTwist K ℓ n (-((2 * m + 1 : ℕ) : ℤ)))) =
        Nat.card (H0 (AbsoluteGaloisGroup K)
          (ModPowTateTwist K ℓ n (-((2 * m + 1 : ℕ) : ℤ)))) *
        Nat.card (H0 (AbsoluteGaloisGroup K)
          (ModPowTateTwist K ℓ n (klingenDualTwist m))) *
        ℓ ^ (Module.finrank ℚ_[p] K * n)) ∧
    (p ≠ ℓ →
      Nat.card (H1 (AbsoluteGaloisGroup K)
          (ModPowTateTwist K ℓ n (-((2 * m + 1 : ℕ) : ℤ)))) =
        Nat.card (H0 (AbsoluteGaloisGroup K)
          (ModPowTateTwist K ℓ n (-((2 * m + 1 : ℕ) : ℤ)))) *
        Nat.card (H0 (AbsoluteGaloisGroup K)
          (ModPowTateTwist K ℓ n (klingenDualTwist m)))) := by
  refine ⟨fun hpℓ ↦ ?_, fun hne ↦ ?_⟩
  · subst hpℓ
    obtain rfl : hℓ = hp := Subsingleton.elim hℓ hp
    exact natCard_h1_modPowTateTwist_at_p K p n (-((2 * m + 1 : ℕ) : ℤ))
  · exact natCard_h1_modPowTateTwist_away_from_p K p ℓ hne n (-((2 * m + 1 : ℕ) : ℤ))

/-- Explicit tame unramified local `H⁰` and `H²` orders at every finite place `v ∤ ℓ` for the
Klingen twist `-(2m + 1)` and its Cartier–Tate dual `2m + 2`. -/
theorem klingen_tame_local_h0_h2_orders
    (E : Type) [Field E] [NumberField E] {ℓ : ℕ} [Fact ℓ.Prime]
    {v : HeightOneSpectrum (𝓞 E)} (hvℓ : (ℓ : 𝓞 E) ∉ v.asIdeal) (n m : ℕ) :
    Nat.card (H0 (AbsoluteGaloisGroup (v.adicCompletion E))
        (ModPowTateTwist (v.adicCompletion E) ℓ n (-((2 * m + 1 : ℕ) : ℤ)))) =
      ℓ ^ min n (PadicInt.valuation
        (((localResidueCardUnit (p := ℓ) hvℓ ^ ((2 * m + 1 : ℕ) : ℤ) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1)) ∧
    Nat.card (H2 (AbsoluteGaloisGroup (v.adicCompletion E))
        (ModPowTateTwist (v.adicCompletion E) ℓ n (-((2 * m + 1 : ℕ) : ℤ)))) =
      ℓ ^ min n (PadicInt.valuation
        (((localResidueCardUnit (p := ℓ) hvℓ ^ (-(klingenDualTwist m)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1)) :=
  by
  have h1ne : (-((2 * m + 1 : ℕ) : ℤ)) ≠ 0 := by omega
  have h2ne : klingenDualTwist m ≠ 0 := by rw [klingenDualTwist_eq]; omega
  refine ⟨?_, ?_⟩
  · simpa only [neg_neg] using natCard_h0_tameUnramifiedTwist hvℓ n h1ne
  · rw [(klingen_local_tate_duality_finite_place E v ℓ n m).1]
    exact natCard_h0_tameUnramifiedTwist hvℓ n h2ne

/-- Every CM number field `E` is totally imaginary, hence has `0` real archimedean places. -/
@[simp]
theorem realArchimedeanCount_eq_zero_of_isCMField (E : Type*) [Field E] [NumberField E]
    [IsCMField E] : realArchimedeanCount E = 0 :=
  IsTotallyComplex.nrRealPlaces_eq_zero E

/-- For every CM number field `E`, odd prime `ℓ ≠ 2`, and prime locus `S` containing `ℓ`, `E` has
`0` real places and satisfies `cd_ℓ(𝒪_{E, S}) ≤ 2` unconditionally. -/
theorem hasPoitouTateCohomDimLeTwo_cm_of_prime_ne_two (E : Type*) [Field E] [NumberField E]
    [IsCMField E] {S : Set ℕ} {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓS : ℓ ∈ S) (hodd : ℓ ≠ 2) :
    realArchimedeanCount E = 0 ∧ HasPoitouTateCohomDimLeTwo E S ℓ :=
  ⟨realArchimedeanCount_eq_zero_of_isCMField E,
    hasPoitouTateCohomDimLeTwo_of_odd E hℓ hℓS (hℓ.odd_of_ne_two hodd)⟩

/-- Specialization of `hasPoitouTateCohomDimLeTwo_cm_of_prime_ne_two` to primes `ℓ ≥ 11`. -/
theorem hasPoitouTateCohomDimLeTwo_cm_odd (E : Type*) [Field E] [NumberField E] [IsCMField E]
    {S : Set ℕ} {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓS : ℓ ∈ S) (h11 : 11 ≤ ℓ) :
    realArchimedeanCount E = 0 ∧ HasPoitouTateCohomDimLeTwo E S ℓ :=
  hasPoitouTateCohomDimLeTwo_cm_of_prime_ne_two E hℓ hℓS (by omega)

/-- Archimedean cohomology vanishing for odd primes `ℓ ≠ 2`: both continuous real Galois
`H²(Gal(ℂ/ℝ), μ_{ℓ^n})` and periodic archimedean cohomology `H^k(Gal(ℂ/ℝ), ℤ/ℓ^nℤ)` (`k ≥ 1`)
vanish identically. -/
theorem archimedean_cohomology_vanishes_of_odd_prime {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (hodd : ℓ ≠ 2) :
    (∀ n : ℕ, Subsingleton (H2 (AbsoluteGaloisGroup ℝ) (KummerCoeff ℝ (ℓ ^ n)))) ∧
    ∀ (n k : ℕ), 1 ≤ k → Nat.card (RealTwoAdicCochain (ZMod (ℓ ^ n)) k) = 1 := by
  refine ⟨fun n ↦ subsingleton_H2_real_kummerCoeff_of_prime_ne_two hℓ.out hodd n, fun n k _ ↦ ?_⟩
  have hne : ℓ ^ n ≠ 0 := pow_ne_zero n hℓ.out.ne_zero
  let _ : NeZero (ℓ ^ n) := ⟨hne⟩
  have hcop : Nat.Coprime 2 (ℓ ^ n) :=
    (Nat.coprime_two_left.mpr (hℓ.out.odd_of_ne_two hodd)).pow_right n
  let u2 : (ZMod (ℓ ^ n))ˣ := ZMod.unitOfCoprime 2 hcop
  have hu2_val : (u2 : ZMod (ℓ ^ n)) = (2 : ℕ) := ZMod.coe_unitOfCoprime 2 hcop
  have h2Bij : Function.Bijective
      ({ toFun := fun x : ZMod (ℓ ^ n) ↦ (2 : ℕ) • x
         map_zero' := smul_zero 2
         map_add' := fun a b ↦ smul_add 2 a b } : ZMod (ℓ ^ n) →+ ZMod (ℓ ^ n)) := by
    refine ⟨fun a b hab ↦ ?_, fun y ↦ ⟨((u2⁻¹ : (ZMod (ℓ ^ n))ˣ) : ZMod (ℓ ^ n)) * y, ?_⟩⟩
    · have hmul : (u2 : ZMod (ℓ ^ n)) * a = (u2 : ZMod (ℓ ^ n)) * b := by
        simpa [hu2_val, nsmul_eq_mul] using hab
      have h1 := congrArg (fun z ↦ ((u2⁻¹ : (ZMod (ℓ ^ n))ˣ) : ZMod (ℓ ^ n)) * z) hmul
      simpa [← mul_assoc, ← Units.val_mul] using h1
    · change (2 : ℕ) • (((u2⁻¹ : (ZMod (ℓ ^ n))ˣ) : ZMod (ℓ ^ n)) * y) = y
      rw [nsmul_eq_mul, ← hu2_val, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        one_mul]
  let K := (realArchimedeanPeriodicDiff (ZMod (ℓ ^ n)) k).ker
  let R := (realArchimedeanPeriodicDiff (ZMod (ℓ ^ n)) (k - 1)).range.comap K.subtype
  have hSub : Subsingleton (RealTwoAdicCochain (ZMod (ℓ ^ n)) k) := by
    by_cases hev : Even k
    · have hnotEv : ¬ Even (k - 1) := by rcases hev with ⟨t, ht⟩; rintro ⟨s, hs⟩; omega
      have hRangeTop : (realArchimedeanPeriodicDiff (ZMod (ℓ ^ n)) (k - 1)).range = ⊤ := by
        have hdiff : realArchimedeanPeriodicDiff (ZMod (ℓ ^ n)) (k - 1) =
            { toFun := fun x : ZMod (ℓ ^ n) ↦ (2 : ℕ) • x
              map_zero' := smul_zero 2
              map_add' := fun a b ↦ smul_add 2 a b } :=
          ite_eq_right_iff.mpr fun h ↦ absurd h hnotEv
        rw [hdiff]
        exact AddMonoidHom.range_eq_top.mpr h2Bij.2
      refine ⟨fun q₁ q₂ ↦ ?_⟩
      obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective q₁
      obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk_surjective q₂
      have hmem : x₁ - x₂ ∈ R := by
        change (x₁ - x₂).1 ∈ (realArchimedeanPeriodicDiff (ZMod (ℓ ^ n)) (k - 1)).range
        rw [hRangeTop]; trivial
      have hq0 : QuotientAddGroup.mk' R (x₁ - x₂) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hmem
      rw [map_sub] at hq0
      exact sub_eq_zero.mp hq0
    · have hKerBot : K = ⊥ := by
        have hdiff : realArchimedeanPeriodicDiff (ZMod (ℓ ^ n)) k =
            { toFun := fun x : ZMod (ℓ ^ n) ↦ (2 : ℕ) • x
              map_zero' := smul_zero 2
              map_add' := fun a b ↦ smul_add 2 a b } :=
          ite_eq_right_iff.mpr fun h ↦ absurd h hev
        change (realArchimedeanPeriodicDiff (ZMod (ℓ ^ n)) k).ker = ⊥
        rw [hdiff]
        exact eq_bot_iff.mpr fun x hx ↦ h2Bij.1 (hx.trans (map_zero _).symm)
      have hSubK : Subsingleton ↥K := hKerBot ▸ inferInstance
      refine ⟨fun q₁ q₂ ↦ ?_⟩
      obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective q₁
      obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk_surjective q₂
      rw [Subsingleton.elim x₁ x₂]
  exact @Nat.card_unique _ ⟨0⟩ hSub

end LocalTateAndArchimedean

/-! ### 4. Algebraic DVR Matlis-Duality Descent and Abstract Poitou–Tate Exactness Predicate -/

section GlobalPoitouTateMatlis

/-- Abstract algebraic nine-term kernel exactness predicate: pairs a number field `E`, prime locus
`S`, prime `ℓ`, and an `𝒪`-linear diagram
`MatlisDual 𝒪 H2_ψ --connecting1--> H1_ψ --loc1--> Loc1_ψ` satisfying `cd_ℓ(𝒪_{E, S}) ≤ 2` and
exactness `im(connecting1) = ker(loc1)`. This packages the algebraic exactness hypothesis on
arbitrary `𝒪`-modules without constructing the global continuous Poitou–Tate connecting map on
`unramifiedOutsideTateShafarevich`. -/
@[expose]
def IsPoitouTateOddCmDuality (E : Type*) [Field E] [NumberField E] (S : Set ℕ) (ℓ : ℕ)
    {𝒪 H1_ψ Loc1_ψ H2_ψ : Type*} [CommRing 𝒪]
    [AddCommGroup H1_ψ] [Module 𝒪 H1_ψ]
    [AddCommGroup Loc1_ψ] [Module 𝒪 Loc1_ψ]
    [AddCommGroup H2_ψ] [Module 𝒪 H2_ψ]
    (loc1 : H1_ψ →ₗ[𝒪] Loc1_ψ)
    (connecting1 : MatlisDual 𝒪 H2_ψ →ₗ[𝒪] H1_ψ) : Prop :=
  HasPoitouTateCohomDimLeTwo E S ℓ ∧ LinearMap.range connecting1 = LinearMap.ker loc1

/-- Canonical `𝒪`-linear surjection `MatlisDual 𝒪 H2_ψ ↠ ker(loc1)` extracted from nine-term
Poitou–Tate kernel exactness `IsPoitouTateOddCmDuality`. -/
@[expose]
def poitouTateMatlisSurj {E : Type*} [Field E] [NumberField E] {S : Set ℕ} {ℓ : ℕ}
    {𝒪 H1_ψ Loc1_ψ H2_ψ : Type*} [CommRing 𝒪]
    [AddCommGroup H1_ψ] [Module 𝒪 H1_ψ]
    [AddCommGroup Loc1_ψ] [Module 𝒪 Loc1_ψ]
    [AddCommGroup H2_ψ] [Module 𝒪 H2_ψ]
    {loc1 : H1_ψ →ₗ[𝒪] Loc1_ψ} {connecting1 : MatlisDual 𝒪 H2_ψ →ₗ[𝒪] H1_ψ}
    (hPT : IsPoitouTateOddCmDuality E S ℓ loc1 connecting1) :
    MatlisDual 𝒪 H2_ψ →ₗ[𝒪] LinearMap.ker loc1 :=
  (LinearEquiv.ofEq _ _ hPT.2).toLinearMap.comp connecting1.rangeRestrict

/-- `poitouTateMatlisSurj` is surjective onto `Sha¹_ψ = ker(loc1)`. -/
theorem poitouTateMatlisSurj_surjective {E : Type*} [Field E] [NumberField E] {S : Set ℕ} {ℓ : ℕ}
    {𝒪 H1_ψ Loc1_ψ H2_ψ : Type*} [CommRing 𝒪]
    [AddCommGroup H1_ψ] [Module 𝒪 H1_ψ]
    [AddCommGroup Loc1_ψ] [Module 𝒪 Loc1_ψ]
    [AddCommGroup H2_ψ] [Module 𝒪 H2_ψ]
    {loc1 : H1_ψ →ₗ[𝒪] Loc1_ψ} {connecting1 : MatlisDual 𝒪 H2_ψ →ₗ[𝒪] H1_ψ}
    (hPT : IsPoitouTateOddCmDuality E S ℓ loc1 connecting1) :
    Function.Surjective (poitouTateMatlisSurj hPT) :=
  (LinearEquiv.ofEq _ _ hPT.2).surjective.comp connecting1.surjective_rangeRestrict

/-- Every finitely generated torsion module `H` over a DVR `𝒪` has finite Jordan–Hölder length. -/
theorem dvr_length_lt_top_of_isTorsion {𝒪 H : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [AddCommGroup H] [Module 𝒪 H] [Module.Finite 𝒪 H]
    (hH_tors : Module.IsTorsion 𝒪 H) : Module.length 𝒪 H < ⊤ := by
  classical
  obtain ⟨ι, hfin_ι, q, hq, e, ⟨eSum⟩⟩ := Module.equiv_directSum_of_isTorsion hH_tors
  let _ : Fintype ι := hfin_ι
  have hI (i : ι) : (𝒪 ∙ q i ^ e i) = IsLocalRing.maximalIdeal 𝒪 ^ e i := by
    rw [Ideal.submodule_span_eq, (hq i).maximalIdeal_eq, Ideal.span_singleton_pow]
  let ePi : H ≃ₗ[𝒪] ∀ i : ι, 𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪 ^ e i :=
    eSum.trans ((DirectSum.linearEquivFunOnFintype 𝒪 ι _).trans
      (LinearEquiv.piCongrRight fun i ↦ Submodule.quotEquivOfEq _ _ (hI i)))
  rw [ePi.length_eq, Module.length_pi_of_fintype]
  have hsum : (∑ i : ι, Module.length 𝒪 (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪 ^ e i)) =
      ((∑ i : ι, e i : ℕ) : ℕ∞) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [DvrFittingTransfer.dvr_length_quot_maximalIdeal_pow 𝒪 𝒪 (e i),
      DvrFittingTransfer.dvr_length_quot_maximalIdeal 𝒪, mul_one]
  rw [hsum]
  exact ENat.natCast_lt_top _

/-- **Algebraic DVR Matlis-Duality Descent from a Dual Surjection**: given a finitely generated
torsion module `H` over a DVR `𝒪` and any surjective `𝒪`-linear map
`surj : MatlisDual 𝒪 H →ₗ[𝒪] M`, produces:
1. a canonical injective bidual embedding `MatlisDual 𝒪 M ↪ H`;
2. an explicit injective `𝒪`-linear Matlis pairing `M →ₗ[𝒪] MatlisDual 𝒪 H`;
3. `Module.length 𝒪 M ≤ Module.length 𝒪 H < ⊤`, `Module.Finite 𝒪 M`, `Module.IsTorsion 𝒪 M`, and
   `TauCeti.fittingIdeal 𝒪 H 0 ≤ TauCeti.fittingIdeal 𝒪 M 0`. -/
theorem dvr_matlis_pairing_of_surjective {𝒪 M H : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪]
    [AddCommGroup M] [Module 𝒪 M]
    [AddCommGroup H] [Module 𝒪 H] [Module.Finite 𝒪 H]
    (hH_tors : Module.IsTorsion 𝒪 H)
    {surj : MatlisDual 𝒪 H →ₗ[𝒪] M} (hsurj : Function.Surjective surj) :
    ∃ (bidualEmb : MatlisDual 𝒪 M →ₗ[𝒪] H)
      (matlisPair : M →ₗ[𝒪] MatlisDual 𝒪 H),
      Function.Injective bidualEmb ∧
      Function.Injective matlisPair ∧
      Module.length 𝒪 H < ⊤ ∧
      Module.length 𝒪 M ≤ Module.length 𝒪 H ∧
      Module.Finite 𝒪 M ∧
      Module.IsTorsion 𝒪 M ∧
      ∀ [Module.Finite 𝒪 M],
        TauCeti.fittingIdeal 𝒪 H 0 ≤ TauCeti.fittingIdeal 𝒪 M 0 := by
  have hH_len : Module.length 𝒪 H < ⊤ := dvr_length_lt_top_of_isTorsion hH_tors
  have hM_le : Module.length 𝒪 M ≤ Module.length 𝒪 H := by
    calc Module.length 𝒪 M
        ≤ Module.length 𝒪 (MatlisDual 𝒪 H) := Module.length_le_of_surjective surj hsurj
      _ = Module.length 𝒪 H := length_matlisDual_eq hH_len
  have hM_lt : Module.length 𝒪 M < ⊤ := lt_of_le_of_lt hM_le hH_len
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible 𝒪
  obtain ⟨hM_fin, nM, hM_tor⟩ := exists_uniformizer_pow_annihilates_of_isFiniteLength hϖ
    (Module.length_ne_top_iff.mp hM_lt.ne)
  have hM_isTors : Module.IsTorsion 𝒪 M := fun x ↦
    ⟨⟨ϖ ^ nM, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero nM hϖ.ne_zero)⟩, hM_tor x⟩
  let bidualEmb : MatlisDual 𝒪 M →ₗ[𝒪] H :=
    (matlisBidualEquiv hH_len).symm.toLinearMap.comp (matlisDualMap surj)
  have hbidual_inj : Function.Injective bidualEmb :=
    (matlisBidualEquiv hH_len).symm.injective.comp (matlisDualMap_injective_of_surjective hsurj)
  obtain ⟨eM_self⟩ := dvr_finiteLength_selfDual_nonempty hM_lt
  obtain ⟨eH_self⟩ := dvr_finiteLength_selfDual_nonempty hH_len
  let matlisPair : M →ₗ[𝒪] MatlisDual 𝒪 H :=
    eH_self.toLinearMap.comp (bidualEmb.comp eM_self.toLinearMap)
  have hpair_inj : Function.Injective matlisPair :=
    eH_self.injective.comp (hbidual_inj.comp eM_self.injective)
  refine ⟨bidualEmb, matlisPair, hbidual_inj, hpair_inj, hH_len, hM_le, hM_fin, hM_isTors, ?_⟩
  intro _
  rw [dvr_fittingIdeal_zero_eq_pow hH_len, dvr_fittingIdeal_zero_eq_pow hM_lt]
  have htoNat : ENat.toNat (Module.length 𝒪 M) ≤ ENat.toNat (Module.length 𝒪 H) := by
    have h := hM_le
    rwa [← ENat.natCast_toNat hM_lt.ne, ← ENat.natCast_toNat hH_len.ne,
      ENat.natCast_le_natCast] at h
  exact Ideal.pow_le_pow_right htoNat

/-- Algebraic DVR Matlis-duality descent specialized to the abstract exactness predicate
`IsPoitouTateOddCmDuality E S ℓ loc1 connecting1`: applies `dvr_matlis_pairing_of_surjective` to
the extracted surjection `MatlisDual 𝒪 H2_ψ ↠ ker(loc1)`. -/
theorem poitouTate_injective_matlis_pairing {E : Type*} [Field E] [NumberField E]
    {S : Set ℕ} {ℓ : ℕ} {𝒪 H1_ψ Loc1_ψ H2_ψ : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪]
    [AddCommGroup H1_ψ] [Module 𝒪 H1_ψ]
    [AddCommGroup Loc1_ψ] [Module 𝒪 Loc1_ψ]
    [AddCommGroup H2_ψ] [Module 𝒪 H2_ψ] [Module.Finite 𝒪 H2_ψ]
    {loc1 : H1_ψ →ₗ[𝒪] Loc1_ψ} {connecting1 : MatlisDual 𝒪 H2_ψ →ₗ[𝒪] H1_ψ}
    (hPT : IsPoitouTateOddCmDuality E S ℓ loc1 connecting1)
    (hH2_tors : Module.IsTorsion 𝒪 H2_ψ) :
    ∃ (bidualEmb : MatlisDual 𝒪 (LinearMap.ker loc1) →ₗ[𝒪] H2_ψ)
      (matlisPair : LinearMap.ker loc1 →ₗ[𝒪] MatlisDual 𝒪 H2_ψ),
      Function.Injective bidualEmb ∧
      Function.Injective matlisPair ∧
      Module.length 𝒪 H2_ψ < ⊤ ∧
      Module.length 𝒪 (LinearMap.ker loc1) ≤ Module.length 𝒪 H2_ψ ∧
      Module.Finite 𝒪 (LinearMap.ker loc1) ∧
      Module.IsTorsion 𝒪 (LinearMap.ker loc1) ∧
      ∀ [Module.Finite 𝒪 (LinearMap.ker loc1)],
        TauCeti.fittingIdeal 𝒪 H2_ψ 0 ≤ TauCeti.fittingIdeal 𝒪 (LinearMap.ker loc1) 0 :=
  dvr_matlis_pairing_of_surjective hH2_tors (poitouTateMatlisSurj_surjective hPT)

/-- Direct length, finiteness, and Fitting-ideal consequence of ANY injective `𝒪`-linear Matlis
pairing `M_ψ →ₗ[𝒪] MatlisDual 𝒪 H2_ψ` when `H2_ψ` is finitely generated torsion over a DVR `𝒪`. -/
theorem finite_and_length_le_of_matlis_injective {𝒪 M_ψ H2_ψ : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [AddCommGroup M_ψ] [Module 𝒪 M_ψ]
    [AddCommGroup H2_ψ] [Module 𝒪 H2_ψ] [Module.Finite 𝒪 H2_ψ]
    (hH2_tors : Module.IsTorsion 𝒪 H2_ψ)
    (pair : M_ψ →ₗ[𝒪] MatlisDual 𝒪 H2_ψ) (hpair : Function.Injective pair) :
    Module.length 𝒪 H2_ψ < ⊤ ∧
      Module.length 𝒪 M_ψ ≤ Module.length 𝒪 H2_ψ ∧
      Module.Finite 𝒪 M_ψ ∧
      Finite M_ψ ∧
      Finite H2_ψ ∧
      Nat.card M_ψ ∣ Nat.card H2_ψ ∧
      ∀ [Module.Finite 𝒪 M_ψ],
        TauCeti.fittingIdeal 𝒪 H2_ψ 0 ≤ TauCeti.fittingIdeal 𝒪 M_ψ 0 := by
  have hH2_len : Module.length 𝒪 H2_ψ < ⊤ := dvr_length_lt_top_of_isTorsion hH2_tors
  have hM_le : Module.length 𝒪 M_ψ ≤ Module.length 𝒪 H2_ψ := by
    calc Module.length 𝒪 M_ψ
        ≤ Module.length 𝒪 (MatlisDual 𝒪 H2_ψ) := Module.length_le_of_injective pair hpair
      _ = Module.length 𝒪 H2_ψ := length_matlisDual_eq hH2_len
  have hM_lt : Module.length 𝒪 M_ψ < ⊤ := lt_of_le_of_lt hM_le hH2_len
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible 𝒪
  obtain ⟨hM_fin, _, _⟩ :=
    exists_uniformizer_pow_annihilates_of_isFiniteLength hϖ (Module.length_ne_top_iff.mp hM_lt.ne)
  obtain ⟨hFinM, hCardM⟩ := localRing_finite_and_natCard_of_length_lt_top hM_lt
  obtain ⟨hFinH2, hCardH2⟩ := localRing_finite_and_natCard_of_length_lt_top hH2_len
  have htoNat : ENat.toNat (Module.length 𝒪 M_ψ) ≤ ENat.toNat (Module.length 𝒪 H2_ψ) := by
    have h := hM_le
    rwa [← ENat.natCast_toNat hM_lt.ne, ← ENat.natCast_toNat hH2_len.ne,
      ENat.natCast_le_natCast] at h
  refine ⟨hH2_len, hM_le, hM_fin, hFinM, hFinH2, ?_, ?_⟩
  · rw [hCardM, hCardH2]
    exact pow_dvd_pow _ htoNat
  · intro _
    rw [dvr_fittingIdeal_zero_eq_pow hH2_len, dvr_fittingIdeal_zero_eq_pow hM_lt]
    exact Ideal.pow_le_pow_right htoNat

end GlobalPoitouTateMatlis

/-! ### 5. Soulé Finiteness and Torsion Descent Criterion -/

section SouleFinitenessDescent

private theorem equiv_free_prod_of_pid {R M : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ (n : ℕ), Nonempty (M ≃ₗ[R] (Fin n → R) × Submodule.torsion R M) := by
  let Q := M ⧸ Submodule.torsion R M
  have _ : Module.Finite R Q := inferInstance
  have _ : NoZeroSMulDivisors R Q := ⟨fun {r} {q} hrq ↦ by
    by_cases hr0 : r = 0
    · exact Or.inl hr0
    · right
      obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective (Submodule.torsion R M) q
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hrq
      obtain ⟨⟨s, hs⟩, hsr⟩ := hrq
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine ⟨⟨s * r, mul_mem hs (mem_nonZeroDivisors_of_ne_zero hr0)⟩, ?_⟩
      change (s * r) • m = 0
      rw [mul_smul]
      exact hsr⟩
  have _ : Module.Free R Q := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis R Q
  let n := Fintype.card (Module.Free.ChooseBasisIndex R Q)
  let eFin : Q ≃ₗ[R] (Fin n → R) :=
    b.equivFun.trans (LinearEquiv.funCongrLeft R R (Fintype.equivFin _).symm)
  let splitMap : Q →ₗ[R] M :=
    b.constr ℤ fun i ↦ (Submodule.mkQ_surjective (Submodule.torsion R M) (b i)).choose
  have hsplit : (Submodule.torsion R M).mkQ.comp splitMap = LinearMap.id := by
    apply b.ext
    intro i
    change (Submodule.torsion R M).mkQ (splitMap (b i)) = b i
    rw [Module.Basis.constr_basis]
    exact (Submodule.mkQ_surjective (Submodule.torsion R M) (b i)).choose_spec
  let eProd : M ≃ₗ[R] Q × Submodule.torsion R M :=
    { toFun := fun m ↦ ((Submodule.torsion R M).mkQ m,
        ⟨m - splitMap ((Submodule.torsion R M).mkQ m),
          (Submodule.Quotient.mk_eq_zero _).mp (by
            change (Submodule.torsion R M).mkQ (m - splitMap ((Submodule.torsion R M).mkQ m)) = 0
            rw [map_sub, ← LinearMap.comp_apply, hsplit, LinearMap.id_apply, sub_self])⟩)
      invFun := fun p ↦ splitMap p.1 + p.2.1
      left_inv := fun m ↦ by simp
      right_inv := fun ⟨q, t⟩ ↦ by
        have hq : (Submodule.torsion R M).mkQ (splitMap q + t.1) = q := by
          rw [map_add, ← LinearMap.comp_apply, hsplit, LinearMap.id_apply,
            Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr t.2, add_zero]
        refine Prod.ext hq (Subtype.ext ?_)
        change splitMap q + t.1 - splitMap ((Submodule.torsion R M).mkQ (splitMap q + t.1)) = t.1
        rw [hq, add_sub_cancel_left]
      map_add' := fun m₁ m₂ ↦ Prod.ext (map_add _ _ _) (Subtype.ext (by
        change m₁ + m₂ - splitMap ((Submodule.torsion R M).mkQ (m₁ + m₂)) =
          (m₁ - splitMap ((Submodule.torsion R M).mkQ m₁)) +
          (m₂ - splitMap ((Submodule.torsion R M).mkQ m₂))
        rw [map_add, map_add]; abel))
      map_smul' := fun r m ↦ Prod.ext (map_smul _ _ _) (Subtype.ext (by
        change r • m - splitMap ((Submodule.torsion R M).mkQ (r • m)) =
          r • (m - splitMap ((Submodule.torsion R M).mkQ m))
        rw [map_smul, map_smul, smul_sub])) }
  exact ⟨n, ⟨eProd.trans (LinearEquiv.prodCongr eFin (LinearEquiv.refl R _))⟩⟩

/-- **Rational Vanishing ↔ Torsion Equivalence**: for any finitely generated module `H` over a
PID/DVR `𝒪`, `H ⊗_𝒪 Frac(𝒪) = 0` if and only if `H` is `𝒪`-torsion. -/
theorem isTorsion_iff_subsingleton_tensor_fractionRing {𝒪 H : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsPrincipalIdealRing 𝒪] [AddCommGroup H] [Module 𝒪 H] [Module.Finite 𝒪 H] :
    Module.IsTorsion 𝒪 H ↔ Subsingleton (FractionRing 𝒪 ⊗[𝒪] H) := by
  constructor
  · intro htors
    refine ⟨fun x y ↦ ?_⟩
    suffices h0 : ∀ t : FractionRing 𝒪 ⊗[𝒪] H, t = 0 by rw [h0 x, h0 y]
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul q h =>
      obtain ⟨⟨r, hr⟩, hrh⟩ := @htors h
      have hrh' : r • h = 0 := hrh
      have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr
      have hrK : algebraMap 𝒪 (FractionRing 𝒪) r ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective 𝒪 (FractionRing 𝒪))).mpr hr0
      calc q ⊗ₜ[𝒪] h
          = (q * (algebraMap 𝒪 (FractionRing 𝒪) r)⁻¹ * algebraMap 𝒪 (FractionRing 𝒪) r) ⊗ₜ[𝒪]
              h := by rw [mul_assoc, inv_mul_cancel₀ hrK, mul_one]
        _ = (r • (q * (algebraMap 𝒪 (FractionRing 𝒪) r)⁻¹)) ⊗ₜ[𝒪] h := by
            rw [Algebra.smul_def, mul_comm (algebraMap 𝒪 (FractionRing 𝒪) r)]
        _ = (q * (algebraMap 𝒪 (FractionRing 𝒪) r)⁻¹) ⊗ₜ[𝒪] (r • h) :=
            TensorProduct.smul_tmul _ _ _
        _ = 0 := by rw [hrh', TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  · intro hsub
    classical
    obtain ⟨n, ⟨eFree⟩⟩ := equiv_free_prod_of_pid (R := 𝒪) (M := H)
    have hn0 : n = 0 := by
      by_contra hn
      let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      let projH : H →ₗ[𝒪] 𝒪 :=
        (LinearMap.proj i0).comp ((LinearMap.fst 𝒪 _ _).comp eFree.toLinearMap)
      let liftK : FractionRing 𝒪 ⊗[𝒪] H →ₗ[𝒪] FractionRing 𝒪 :=
        TensorProduct.lift
          { toFun := fun q ↦ (LinearMap.mulLeft 𝒪 q).comp
              ((Algebra.linearMap 𝒪 (FractionRing 𝒪)).comp projH)
            map_add' := fun q₁ q₂ ↦ LinearMap.ext fun h ↦ by
              change (q₁ + q₂) * algebraMap 𝒪 (FractionRing 𝒪) (projH h) =
                q₁ * algebraMap 𝒪 (FractionRing 𝒪) (projH h) +
                q₂ * algebraMap 𝒪 (FractionRing 𝒪) (projH h)
              ring
            map_smul' := fun r q ↦ LinearMap.ext fun h ↦ by
              change (r • q) * algebraMap 𝒪 (FractionRing 𝒪) (projH h) =
                r • (q * algebraMap 𝒪 (FractionRing 𝒪) (projH h))
              rw [Algebra.smul_def, Algebra.smul_def, mul_assoc] }
      let h1 : H := eFree.symm (Pi.single i0 (1 : 𝒪), 0)
      have hproj1 : projH h1 = 1 := by
        change ((eFree (eFree.symm (Pi.single i0 (1 : 𝒪), 0))).1) i0 = 1
        rw [LinearEquiv.apply_symm_apply]
        exact Pi.single_eq_same (M := fun _ : Fin n ↦ 𝒪) i0 (1 : 𝒪)
      have h10 : (1 : FractionRing 𝒪) = 0 := by
        have hteq : (1 : FractionRing 𝒪) ⊗ₜ[𝒪] h1 = 0 := Subsingleton.elim _ _
        have hl := congrArg liftK hteq
        rw [map_zero] at hl
        simp [liftK, hproj1] at hl
      exact one_ne_zero h10
    intro x
    have hfst0 : (eFree x).1 = 0 := funext fun i ↦ Fin.elim0 (hn0 ▸ i)
    obtain ⟨⟨r, hr⟩, hrx⟩ := (eFree x).2.2
    refine ⟨⟨r, hr⟩, eFree.injective ?_⟩
    change eFree (r • x) = eFree 0
    rw [map_smul, map_zero]
    exact Prod.ext (by rw [Prod.smul_fst, hfst0, smul_zero]; rfl) (Subtype.ext (by
      change r • ((eFree x).2 : H) = 0
      exact hrx))

/-- **(c) Soulé Finiteness and Torsion Descent Criterion**: if `H²_ψ` is finitely generated over a
DVR `𝒪` with finite residue field and satisfies Soulé rational vanishing
`H²_ψ ⊗_𝒪 Frac(𝒪) = 0`, then `H²_ψ` is finite-length torsion (`Finite H²_ψ`), and under
Poitou–Tate duality (`IsPoitouTateOddCmDuality`) the Selmer module `M_ψ = ker(loc1)` is finite of
`𝒪`-length at most `Module.length 𝒪 H²_ψ`. -/
theorem soule_finiteness_torsion_descent {E : Type*} [Field E] [NumberField E]
    {S : Set ℕ} {ℓ : ℕ} {𝒪 H1_ψ Loc1_ψ H2_ψ : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [AddCommGroup H1_ψ] [Module 𝒪 H1_ψ]
    [AddCommGroup Loc1_ψ] [Module 𝒪 Loc1_ψ]
    [AddCommGroup H2_ψ] [Module 𝒪 H2_ψ] [Module.Finite 𝒪 H2_ψ]
    {loc1 : H1_ψ →ₗ[𝒪] Loc1_ψ} {connecting1 : MatlisDual 𝒪 H2_ψ →ₗ[𝒪] H1_ψ}
    (hPT : IsPoitouTateOddCmDuality E S ℓ loc1 connecting1)
    (hSoule : Subsingleton (FractionRing 𝒪 ⊗[𝒪] H2_ψ)) :
    Module.IsTorsion 𝒪 H2_ψ ∧
      Module.length 𝒪 H2_ψ < ⊤ ∧
      Finite H2_ψ ∧
      Module.Finite 𝒪 (LinearMap.ker loc1) ∧
      Finite (LinearMap.ker loc1) ∧
      Module.length 𝒪 (LinearMap.ker loc1) ≤ Module.length 𝒪 H2_ψ ∧
      Nat.card (LinearMap.ker loc1) ∣ Nat.card H2_ψ := by
  have hTors : Module.IsTorsion 𝒪 H2_ψ :=
    isTorsion_iff_subsingleton_tensor_fractionRing.mpr hSoule
  obtain ⟨_, matlisPair, _, hpair_inj, hH2_len, hM_le, hM_fin, _, _⟩ :=
    poitouTate_injective_matlis_pairing hPT hTors
  obtain ⟨_, _, _, hFinM, hFinH2, hdvd, _⟩ :=
    finite_and_length_le_of_matlis_injective hTors matlisPair hpair_inj
  exact ⟨hTors, hH2_len, hFinH2, hM_fin, hFinM, hM_le, hdvd⟩

/-- **(c') Iwasawa-Torsion Soulé Finiteness Criterion**: if `X_∞` is finitely generated over
`𝒪⟦X⟧` (for a complete DVR `𝒪`) with `f ∈ Ann_{𝒪⟦X⟧}(X_∞)` whose specialization
`evalAtMaximalIdeal hα f ≠ 0` at `α ∈ maximalIdeal 𝒪`, then any `H²_ψ` isomorphic to
`X_∞ / (X - C α) X_∞` is automatically `Module.Finite 𝒪 H²_ψ`, `Module.IsTorsion 𝒪 H²_ψ`,
satisfies Soulé rational vanishing `H²_ψ ⊗_𝒪 Frac(𝒪) = 0`, and has finite `𝒪`-length. -/
theorem soule_finiteness_from_iwasawa_torsion {𝒪 X_inf H2_ψ : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪]
    [AddCommGroup X_inf] [Module 𝒪 X_inf] [Module 𝒪⟦X⟧ X_inf] [IsScalarTower 𝒪 𝒪⟦X⟧ X_inf]
    [Module.Finite 𝒪⟦X⟧ X_inf]
    [AddCommGroup H2_ψ] [Module 𝒪 H2_ψ]
    {α : 𝒪} (hα : α ∈ IsLocalRing.maximalIdeal 𝒪)
    {f : 𝒪⟦X⟧} (hf_ann : f ∈ Module.annihilator 𝒪⟦X⟧ X_inf)
    (hfα_ne : evalAtMaximalIdeal hα f ≠ 0)
    (eH2 : H2_ψ ≃ₗ[𝒪] QuotSMulTop (PowerSeries.X - PowerSeries.C α) X_inf) :
    Module.Finite 𝒪 H2_ψ ∧
      Module.IsTorsion 𝒪 H2_ψ ∧
      Subsingleton (FractionRing 𝒪 ⊗[𝒪] H2_ψ) ∧
      (∀ y : H2_ψ, evalAtMaximalIdeal hα f • y = 0) := by
  let τ : 𝒪⟦X⟧ := PowerSeries.X - PowerSeries.C α
  have hsub_dvd : ∀ g : 𝒪⟦X⟧, τ ∣ g - PowerSeries.C (evalAtMaximalIdeal hα g) := fun g ↦
    (X_sub_C_dvd_iff_evalAtMaximalIdeal_eq_zero hα _).mpr (by
      rw [map_sub, evalAtMaximalIdeal_C, sub_self])
  have hsmul_eq : ∀ (g : 𝒪⟦X⟧) (q : QuotSMulTop τ X_inf),
      g • q = (evalAtMaximalIdeal hα g) • q := fun g q ↦ by
    obtain ⟨h, hh⟩ := hsub_dvd g
    induction q using Submodule.Quotient.induction_on with | H m =>
    have hdiff : g • (Submodule.Quotient.mk m : QuotSMulTop τ X_inf) -
        (evalAtMaximalIdeal hα g) • Submodule.Quotient.mk m = 0 := by
      have hC : (evalAtMaximalIdeal hα g) • (Submodule.Quotient.mk m : QuotSMulTop τ X_inf) =
          PowerSeries.C (evalAtMaximalIdeal hα g) • Submodule.Quotient.mk m := by
        rw [← algebraMap_smul 𝒪⟦X⟧]; rfl
      rw [hC, ← sub_smul, hh, mul_comm, mul_smul]
      change Submodule.Quotient.mk (h • (τ • m)) = (0 : QuotSMulTop τ X_inf)
      rw [Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem _ h ⟨m, Submodule.mem_top, rfl⟩
    exact sub_eq_zero.mp hdiff
  have hfinQ_lam : Module.Finite 𝒪⟦X⟧ (QuotSMulTop τ X_inf) :=
    Module.Finite.of_surjective (Submodule.mkQ (τ • (⊤ : Submodule 𝒪⟦X⟧ X_inf)))
      (Submodule.mkQ_surjective _)
  have hfinQ : Module.Finite 𝒪 (QuotSMulTop τ X_inf) := by
    obtain ⟨s, hs⟩ := hfinQ_lam.fg_top
    refine Module.Finite.of_fg_top ⟨s, eq_top_iff.mpr fun q hqt ↦ ?_⟩
    clear hqt
    have hq : q ∈ Submodule.span 𝒪⟦X⟧ (s : Set (QuotSMulTop τ X_inf)) := hs.symm ▸ Submodule.mem_top
    induction hq using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul g x _ hx => rw [hsmul_eq g x]; exact Submodule.smul_mem _ _ hx
  have _ : Module.Finite 𝒪 H2_ψ := Module.Finite.equiv eH2.symm
  have hannQ : ∀ q : QuotSMulTop τ X_inf, evalAtMaximalIdeal hα f • q = 0 := fun q ↦ by
    rw [← hsmul_eq f q]
    induction q using Submodule.Quotient.induction_on with | H m =>
    rw [← Submodule.Quotient.mk_smul, Module.mem_annihilator.mp hf_ann m]
    rfl
  have hannH2 : ∀ y : H2_ψ, evalAtMaximalIdeal hα f • y = 0 := fun y ↦
    eH2.injective (by rw [map_smul, map_zero, hannQ])
  have hTors : Module.IsTorsion 𝒪 H2_ψ := fun y ↦
    ⟨⟨evalAtMaximalIdeal hα f, mem_nonZeroDivisors_of_ne_zero hfα_ne⟩, hannH2 y⟩
  exact ⟨inferInstance, hTors, isTorsion_iff_subsingleton_tensor_fractionRing.mp hTors, hannH2⟩

end SouleFinitenessDescent

/-! ### 6. Zero-Hypothesis Ground Realizations and Sharpness Counterexamples -/

section GroundRealizationsAndSharpness

/-- **Ground Realization 1 (`E = ℚ(ζ_4)`, `ℓ = 11`, `m = 2`)**: certifies all global étale
Poitou–Tate hypotheses and regular-prime finiteness for the Gaussian CM field at the regular prime
`ℓ = 11` and Klingen weight `m = 2` (`-(2m + 1) = -5`, Cartier–Tate dual `2m + 2 = 6`,
`11.totient ∣ 2 * (2 * 2 + 1)`), with trivial odd `M_ψ = H²_ψ = 0`. -/
theorem ground_gaussian_ell11_m2_etale_duality :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    realArchimedeanCount GaussianNumberField = 0 ∧
      HasPoitouTateCohomDimLeTwo GaussianNumberField {11} 11 ∧
      klingenDualTwist 2 = 6 ∧
      (11 : ℕ).totient ∣ 2 * (2 * 2 + 1) ∧
      IsRegularPrime 11 ∧
      (∀ n : ℕ, Subsingleton (H2 (AbsoluteGaloisGroup ℝ) (KummerCoeff ℝ (11 ^ n)))) ∧
      (∀ n k : ℕ, 1 ≤ k → Nat.card (RealTwoAdicCochain (ZMod (11 ^ n)) k) = 1) ∧
      IsPoitouTateOddCmDuality GaussianNumberField {11} 11 (𝒪 := ℤ_[11])
        (0 : PUnit →ₗ[ℤ_[11]] PUnit) (0 : MatlisDual ℤ_[11] PUnit →ₗ[ℤ_[11]] PUnit) ∧
      Module.length ℤ_[11] (PUnit : Type) = 0 ∧
      Finite (PUnit : Type) := by
  intro _
  have hp11 : Nat.Prime 11 := by norm_num
  have htot11 : (11 : ℕ).totient ∣ 2 * (2 * 2 + 1) := by
    rw [Nat.totient_prime hp11]
  have hcd11 : HasPoitouTateCohomDimLeTwo GaussianNumberField {11} 11 :=
    hasPoitouTateCohomDimLeTwo_of_odd GaussianNumberField hp11
      (Set.mem_singleton 11) ⟨5, by norm_num⟩
  have harch := archimedean_cohomology_vanishes_of_odd_prime (ℓ := 11) (by decide)
  have hPT : IsPoitouTateOddCmDuality GaussianNumberField {11} 11 (𝒪 := ℤ_[11])
      (0 : PUnit →ₗ[ℤ_[11]] PUnit) (0 : MatlisDual ℤ_[11] PUnit →ₗ[ℤ_[11]] PUnit) := by
    refine ⟨hcd11, ?_⟩
    ext x
    exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  exact ⟨realArchimedeanCount_gaussian, hcd11, klingenDualTwist_eq 2, htot11,
    regular_primes_three_five_seven_eleven.2.2.2, harch.1, harch.2, hPT,
    Module.length_eq_zero_iff.mpr inferInstance, inferInstance⟩

/-- **Sharpness Counterexample 1 (Even Character `ψ(c) = +1` & Real `2`-Adic Obstruction)**:
1. For every even character `ψ(c) = +1` on an odd-involution module (`ρ c = -id`, `2 ∈ 𝒪ˣ`), the
   isotypic component `klingenIsotypicSha ρ ψ` collapses to `⊥`;
2. At odd weights `2m + 1 ≥ 3`, the even trivial-character Bernoulli number `bernoulli (2m + 1)`
   vanishes identically;
3. Over totally real `ℚ` at `ℓ = 2`, `HasPoitouTateCohomDimLeTwo ℚ {2} 2` fails and archimedean
   cohomology `RealTwoAdicCochain (ZMod 2) k` has order `2` in every degree `k ≥ 3`. -/
theorem sharpness_evenChar_and_realTwoAdic_obstruction :
    (∀ {G 𝒪 M_𝒪 : Type*} [Group G] [IsMulCommutative G] [Fintype G] [CommRing 𝒪] [IsDomain 𝒪]
      [AddCommGroup M_𝒪] [Module 𝒪 M_𝒪] {c : G} (ρ : G →* (M_𝒪 →ₗ[𝒪] M_𝒪)) (ψ : G →* 𝒪ˣ),
      IsUnit (2 : 𝒪) → ρ c = -LinearMap.id → ψ c = 1 →
      klingenIsotypicSha ρ ψ = ⊥) ∧
    (∀ m : ℕ, 1 ≤ m → _root_.bernoulli (2 * m + 1) = 0) ∧
    ¬ HasPoitouTateCohomDimLeTwo ℚ {2} 2 ∧
    (∀ k : ℕ, 3 ≤ k → Nat.card (RealTwoAdicCochain (ZMod 2) k) = 2) := by
  refine ⟨?_, fun m hm ↦ _root_.bernoulli_eq_zero_of_odd ⟨m, rfl⟩ (by omega),
    realArchimedean_twoAdic_infinite_tail_sharpness.1,
    realArchimedean_twoAdic_infinite_tail_sharpness.2.1⟩
  intro G 𝒪 M_𝒪 _ _ _ _ _ _ _ c ρ ψ h2 hρc hψeven
  change LinearMap.range (OddIsotypicSplit.unscaledCharSum ρ ψ) = ⊥
  rw [LinearMap.range_eq_bot]
  have hneg : OddIsotypicSplit.unscaledCharSum ρ ψ = -OddIsotypicSplit.unscaledCharSum ρ ψ := by
    ext x
    change (∑ g : G, (((ψ g)⁻¹ : 𝒪ˣ) : 𝒪) • ρ g) x =
      -((∑ g : G, (((ψ g)⁻¹ : 𝒪ˣ) : 𝒪) • ρ g) x)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.mulRight c) _ _ fun g ↦ ?_
    have hρ_gc : ρ (g * c) x = -(ρ g x) := by
      rw [map_mul]
      change ρ g (ρ c x) = -(ρ g x)
      rw [hρc, LinearMap.neg_apply, LinearMap.id_apply, map_neg]
    change (((ψ g)⁻¹ : 𝒪ˣ) : 𝒪) • ρ g x =
      -((((ψ (g * c))⁻¹ : 𝒪ˣ) : 𝒪) • ρ (g * c) x)
    rw [map_mul, hψeven, mul_one, hρ_gc, smul_neg, neg_neg]
  have h2zero : (2 : 𝒪) • OddIsotypicSplit.unscaledCharSum ρ ψ = 0 := by
    rw [← one_add_one_eq_two, add_smul, one_smul]
    nth_rw 2 [hneg]
    exact add_neg_cancel _
  calc OddIsotypicSplit.unscaledCharSum ρ ψ
      = ((h2.unit⁻¹ : 𝒪ˣ) : 𝒪) • ((2 : 𝒪) • OddIsotypicSplit.unscaledCharSum ρ ψ) := by
        rw [← mul_smul, h2.val_inv_mul, one_smul]
    _ = 0 := by rw [h2zero, smul_zero]

/-- **Sharpness Counterexample 2 (Weight `e = 0` Brauer Pole & Failure of Soulé Vanishing)**:
1. At weight `e = 0`, the Cartier–Tate dual twist is `1` (the `ζ_F(0)` Brauer pole) and
   `BrauerSumZeroH2 RatModInt 2` is infinite (`¬ Finite`);
2. For any DVR `𝒪` with nontrivial free cohomology `H = 𝒪`, Soulé rational vanishing fails
   (`¬ Subsingleton (FractionRing 𝒪 ⊗[𝒪] 𝒪)`), `¬ Module.IsTorsion 𝒪 𝒪`, `Module.length 𝒪 𝒪 = ⊤`,
   and `¬ Finite 𝒪`. -/
theorem sharpness_weight_zero_pole_and_nontorsion_infinite :
    cartierTateDualTwist 0 = 1 ∧
      ¬ Finite (BrauerSumZeroH2 RatModInt 2) ∧
      ∀ (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪],
        ¬ Subsingleton (FractionRing 𝒪 ⊗[𝒪] 𝒪) ∧
        ¬ Module.IsTorsion 𝒪 𝒪 ∧
        Module.length 𝒪 𝒪 = ⊤ ∧
        ¬ Finite 𝒪 := by
  refine ⟨by change (1 : ℤ) - 0 = 1; norm_num,
    brauerInvariant_shortExact_and_infinite_pole.2.2, fun 𝒪 _ _ _ ↦ ?_⟩
  have hnotTors : ¬ Module.IsTorsion 𝒪 𝒪 := fun ht ↦ by
    obtain ⟨⟨r, hr⟩, hr1⟩ := @ht (1 : 𝒪)
    exact nonZeroDivisors.ne_zero hr (by simpa using hr1)
  have hnotSub : ¬ Subsingleton (FractionRing 𝒪 ⊗[𝒪] 𝒪) :=
    mt isTorsion_iff_subsingleton_tensor_fractionRing.mpr hnotTors
  have htop : Module.length 𝒪 𝒪 = ⊤ := dvr_length_self_eq_top 𝒪
  have hnotFin : ¬ Finite 𝒪 := fun _ ↦ by
    have : Finite (Submodule 𝒪 𝒪) := Finite.of_injective _ SetLike.coe_injective
    exact Module.length_ne_top_iff_finiteDimensionalOrder.mpr inferInstance htop
  exact ⟨hnotSub, hnotTors, htop, hnotFin⟩

end GroundRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
