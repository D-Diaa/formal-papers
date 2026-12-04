module

public import PaperLib.NumberTheory.GaloisCohomology.KummerSelmerCard
public import PaperLib.NumberTheory.Iwasawa.UnramifiedTateTwist
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.CyclotomicTwist
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove

import Mathlib.FieldTheory.Galois.Profinite
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Quotient
import TauCeti.FieldTheory.Galois.Quotient
import TauCeti.FieldTheory.GaloisCohomology.EquivariantKummer
import TauCeti.FieldTheory.GaloisCohomology.Hilbert90
import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Cyclotomic
import TauCeti.NumberTheory.LocalField.Unramified.Kummer
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Basic
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.NumberTheory.RamificationInertia.Unramified
import TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.RamificationIndex
import TauCeti.RingTheory.DedekindDomain.ValuationOfNeZero
import TauCeti.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Separable Unramified Galois Sequence and Kummer–Selmer $H^1$ Isomorphism

Developing restricted-ramification Galois cohomology over algebraic number fields, this module
establishes the local-global inertia characterization, separable-closure Galois quotient
comparison, exact degree-one Kummer–Selmer cohomology isomorphism, closed-form cardinality
formula, and rational $3$-adic evaluations under standard Lean axioms:

1. **Unramified composita, local-global inertia criterion, and separable Galois sequence**:
   `nonempty_and_finite_primesAboveSet`, `primesAboveFinset`, `maximalUnramifiedField`,
   `sRamifiedGaloisGroup`, `sRamifiedMk`, `isUnramifiedIn_iff_local_inertia_le_fixingSubgroup`,
   `sup_le_unramifiedOutsideMaximalField`, `exists_finiteGalois_unramified_of_mem_maximalField`,
   `unramifiedOutsideMk_map_inertia_eq_one`, `separableUnramifiedQuotientEquiv`, and
   `absoluteGaloisGroupMap_inertia_mem_separableUnramifiedFixingSubgroup`.
2. **Selmer radical characterization and exact degree-one Kummer–Selmer isomorphism**:
   `selmer_root_mem_unramifiedOutsideMaximalField`, `sRamifiedCyclotomicChar`,
   `dvd_valuation_of_pow_mem_unramifiedOutsideMaximalField`, `modPowOneEquivFixedKummerCoeff`,
   `h1ModPowOneEquivSelmerGroup`, `natCard_h1ModPowOne_unramifiedOutside`, and concrete rational
   evaluations at $\ell = 3$ (`natCard_h1ModPowOne_rat_primesAboveThree`).

## Main declarations

* `Iwasawa.EtaleSelmer.nonempty_and_finite_primesAboveSet`,
  `Iwasawa.EtaleSelmer.primesAboveFinset`,
  `Iwasawa.EtaleSelmer.maximalUnramifiedField`,
  `Iwasawa.EtaleSelmer.sRamifiedGaloisGroup`,
  `Iwasawa.EtaleSelmer.sRamifiedMk`,
  `Iwasawa.EtaleSelmer.isUnramifiedIn_iff_local_inertia_le_fixingSubgroup`,
  `Iwasawa.EtaleSelmer.sup_le_unramifiedOutsideMaximalField`,
  `Iwasawa.EtaleSelmer.exists_finiteGalois_unramified_of_mem_maximalField`,
  `Iwasawa.EtaleSelmer.unramifiedOutsideMk_map_inertia_eq_one`.
* `Iwasawa.EtaleSelmer.separableUnramifiedSubfield`,
  `Iwasawa.EtaleSelmer.separableUnramifiedFixingSubgroup`,
  `Iwasawa.EtaleSelmer.separableUnramifiedQuotientEquiv`,
  `Iwasawa.EtaleSelmer.absoluteGaloisGroupMap_inertia_mem_separableUnramifiedFixingSubgroup`.
* `Iwasawa.EtaleSelmer.selmer_root_mem_unramifiedOutsideMaximalField`,
  `Iwasawa.EtaleSelmer.sRamifiedCyclotomicChar`,
  `Iwasawa.EtaleSelmer.dvd_valuation_of_pow_mem_unramifiedOutsideMaximalField`,
  `Iwasawa.EtaleSelmer.modPowOneEquivFixedKummerCoeff`,
  `Iwasawa.EtaleSelmer.h1ModPowOneEquivSelmerGroup`,
  `Iwasawa.EtaleSelmer.natCard_h1ModPowOne_unramifiedOutside`,
  `Iwasawa.EtaleSelmer.natCard_h1ModPowOne_rat_primesAboveThree`.

## Source correspondence

Companion TeX outline: `KummerSelmerSequence.tex` (`\label{sec:es_kummer_selmer_sequence}`).

## References

* J. Tate, *Relations between $K_2$ and Galois cohomology*, Invent. Math. **36** (1976), 257–274,
  §2.
* C. Soulé, *$K$-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*, Invent.
  Math. **55** (1979), 251–295, §I–§II.
* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter I, §4.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer, 2008,
  Chapter VIII, §3.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ValuativeRel
open TauCeti TauCeti.ContCohomology
open PaperLib.NumberTheory.Iwasawa PaperLib.NumberTheory.Iwasawa.CyclotomicTwist
open PaperLib.GaloisCohomology.KummerSelmer
open scoped NumberField Topology AdicCompletionExtension TensorProduct

namespace PaperLib.NumberTheory.Iwasawa.EtaleSelmer

/-- Scoped additive group instance on `ModPowTateTwist χ r n`. -/
scoped instance instAddCommGroupModPowTateTwist {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {G : Type*}
    [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) :
    AddCommGroup (ModPowTateTwist χ r n) :=
  ModPowTateTwist.instAddCommGroup χ r n

/-- Scoped discrete topological space instance on `ModPowTateTwist χ r n`. -/
scoped instance instTopologicalSpaceModPowTateTwist {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {G : Type*}
    [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) :
    TopologicalSpace (ModPowTateTwist χ r n) :=
  ModPowTateTwist.instTopologicalSpace χ r n

/-- Scoped discrete-topology property on `ModPowTateTwist χ r n`. -/
scoped instance instDiscreteTopologyModPowTateTwist {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {G : Type*}
    [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) :
    DiscreteTopology (ModPowTateTwist χ r n) :=
  ModPowTateTwist.instDiscreteTopology χ r n

/-- Scoped topological additive group instance on `ModPowTateTwist χ r n`. -/
scoped instance instIsTopologicalAddGroupModPowTateTwist {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {G : Type*}
    [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) :
    IsTopologicalAddGroup (ModPowTateTwist χ r n) :=
  ModPowTateTwist.instIsTopologicalAddGroup χ r n

/-- Scoped finiteness instance on `ModPowTateTwist χ r n`. -/
scoped instance instFiniteModPowTateTwist {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {G : Type*}
    [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) :
    Finite (ModPowTateTwist χ r n) :=
  ModPowTateTwist.instFinite χ r n

/-- Scoped level-zero subsingleton instance on `ModPowTateTwist χ r 0`. -/
scoped instance instSubsingletonZeroModPowTateTwist {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {G : Type*}
    [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) :
    Subsingleton (ModPowTateTwist χ r 0) :=
  ModPowTateTwist.instSubsingletonZero χ r

/-- Scoped `ℤ_[ℓ]`-scalar action on `ModPowTateTwist χ r n`. -/
scoped instance instSMulPadicIntModPowTateTwist {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {G : Type*}
    [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) :
    SMul ℤ_[ℓ] (ModPowTateTwist χ r n) :=
  ModPowTateTwist.instSMulPadicInt χ r n

/-- Scoped `ℤ_[ℓ]`-module structure on `ModPowTateTwist χ r n`. -/
scoped instance instModulePadicIntModPowTateTwist {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {G : Type*}
    [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) :
    Module ℤ_[ℓ] (ModPowTateTwist χ r n) :=
  ModPowTateTwist.instModulePadicInt χ r n

/-- Scoped continuity of `ℤ_[ℓ]`-scalar multiplication on `ModPowTateTwist χ r n`. -/
scoped instance instContinuousSMulPadicIntModPowTateTwist {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {G : Type*}
    [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) :
    ContinuousSMul ℤ_[ℓ] (ModPowTateTwist χ r n) :=
  ModPowTateTwist.instContinuousSMulPadicInt χ r n

/-- Scoped twisted `G`-action on `ModPowTateTwist χ r n`. -/
scoped instance instSMulGModPowTateTwist {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {G : Type*}
    [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) :
    SMul G (ModPowTateTwist χ r n) :=
  ModPowTateTwist.instSMulG χ r n

/-- Scoped distributive `G`-action on `ModPowTateTwist χ r n`. -/
scoped instance instDistribMulActionGModPowTateTwist {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {G : Type*}
    [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) :
    DistribMulAction G (ModPowTateTwist χ r n) :=
  ModPowTateTwist.instDistribMulActionG χ r n

/-- Scoped commutativity of the `G`- and `ℤ_[ℓ]`-actions on `ModPowTateTwist χ r n`. -/
scoped instance instSMulCommClassGPadicIntModPowTateTwist {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {G : Type*}
    [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) :
    SMulCommClass G ℤ_[ℓ] (ModPowTateTwist χ r n) :=
  ModPowTateTwist.instSMulCommClassGPadicInt χ r n

/-- Scoped continuity of the twisted `G`-action on `ModPowTateTwist χ r n`. -/
scoped instance instContinuousSMulGModPowTateTwist {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {G : Type*}
    [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) :
    ContinuousSMul G (ModPowTateTwist χ r n) :=
  ModPowTateTwist.instContinuousSMulG χ r n

/-- Scoped `Fact (Nat.Prime 3)` instance for concrete $3$-adic arithmetic evaluations. -/
scoped instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

universe u

/-! ### 1. Unramified Composita, Local Inertia Vanishing, and Separable Galois Comparison -/

section UnramifiedAndSeparableSequence

/-- For every prime `ℓ` and number field `F`, `primesAboveSet F ℓ` is nonempty and finite. -/
theorem nonempty_and_finite_primesAboveSet (F : Type u) [Field F] [NumberField F]
    (ℓ : ℕ) [hℓ : Fact (Nat.Prime ℓ)] :
    (primesAboveSet F ℓ).Nonempty ∧ (primesAboveSet F ℓ).Finite := by
  refine ⟨?_, finite_primesAboveSet F hℓ.out.ne_zero⟩
  have hl_ne : (ℓ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.out.ne_zero
  let pZ : HeightOneSpectrum ℤ :=
    { asIdeal := Ideal.span {(ℓ : ℤ)}
      isPrime := (Ideal.span_singleton_prime hl_ne).mpr (Nat.prime_iff_prime_int.mp hℓ.out)
      ne_bot := mt Ideal.span_singleton_eq_bot.mp hl_ne }
  obtain ⟨v, hv⟩ := HeightOneSpectrum.under_surjective ℤ (𝓞 F) pZ
  refine ⟨v, mem_primesAboveSet_iff.mpr ?_⟩
  have hmemZ : (ℓ : ℤ) ∈ pZ.asIdeal := Ideal.subset_span rfl
  rw [← hv] at hmemZ
  simpa using Ideal.mem_comap.mp hmemZ

/-- Canonical finite `Finset` of height-one primes of `𝓞 F` dividing a prime `ℓ`. -/
@[expose]
def primesAboveFinset (F : Type u) [Field F] [NumberField F] (ℓ : ℕ) [hℓ : Fact (Nat.Prime ℓ)] :
    Finset (HeightOneSpectrum (𝓞 F)) :=
  (finite_primesAboveSet F hℓ.out.ne_zero).toFinset

/-- Coercing `primesAboveFinset F ℓ` to `Set` recovers `primesAboveSet F ℓ`. -/
@[scoped simp]
theorem coe_primesAboveFinset (F : Type u) [Field F] [NumberField F]
    (ℓ : ℕ) [hℓ : Fact (Nat.Prime ℓ)] :
    ((primesAboveFinset F ℓ : Finset (HeightOneSpectrum (𝓞 F))) :
      Set (HeightOneSpectrum (𝓞 F))) = primesAboveSet F ℓ :=
  Set.Finite.coe_toFinset (finite_primesAboveSet F hℓ.out.ne_zero)

/-- Membership in `primesAboveFinset F ℓ`. -/
@[scoped simp]
theorem mem_primesAboveFinset_iff {F : Type u} [Field F] [NumberField F] {ℓ : ℕ}
    [hℓ : Fact (Nat.Prime ℓ)] {v : HeightOneSpectrum (𝓞 F)} :
    v ∈ primesAboveFinset F ℓ ↔ (ℓ : 𝓞 F) ∈ v.asIdeal :=
  (Set.Finite.mem_toFinset (finite_primesAboveSet F hℓ.out.ne_zero)).trans mem_primesAboveSet_iff

/-- Maximal algebraic subextension $F_S \subseteq \overline{F}$ of $F$ unramified at all finite
primes outside $S$, defined as the compositum of all finite Galois subextensions of
`AlgebraicClosure F` unramified outside $S$. -/
@[expose]
def maximalUnramifiedField (F : Type*) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) : IntermediateField F (AlgebraicClosure F) :=
  sSup {E : IntermediateField F (AlgebraicClosure F) |
    FiniteDimensional F E ∧ IsGalois F E ∧
      ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal}

/-- Normality of `maximalUnramifiedField F S` over `F`. -/
scoped instance instNormalMaximalUnramifiedField (F : Type*) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    Normal F (maximalUnramifiedField F S) := by
  let genSet : Set (IntermediateField F (AlgebraicClosure F)) :=
    {E | FiniteDimensional F E ∧ IsGalois F E ∧
      ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal}
  have heq : maximalUnramifiedField F S = ⨆ E : genSet, E.1 := sSup_eq_iSup' genSet
  have hNormE (E : genSet) : Normal F E.1 := E.2.2.1.to_normal
  rw [heq]
  exact IntermediateField.normal_iSup F (AlgebraicClosure F) (fun E : genSet ↦ E.1)

/-- Galois property of `maximalUnramifiedField F S` over a number field `F`. -/
scoped instance instIsGaloisMaximalUnramifiedField (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    IsGalois F (maximalUnramifiedField F S) where
  to_isSeparable := Algebra.IsSeparable.of_integral F _
  to_normal := inferInstance

/-- Normality of `(maximalUnramifiedField F S).fixingSubgroup` in `Gal(AlgebraicClosure F/F)`. -/
scoped instance instNormalFixingSubgroupMaximalUnramifiedField (F : Type*) [Field F]
    [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) :
    (maximalUnramifiedField F S).fixingSubgroup.Normal :=
  (InfiniteGalois.normal_iff_isGalois (maximalUnramifiedField F S)).mpr inferInstance

/-- The $S$-ramified Galois group $G_{F, S} := \mathrm{Gal}(F_S / F)$ with its Krull topology. -/
abbrev sRamifiedGaloisGroup (F : Type*) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) : Type _ :=
  Gal(↥(maximalUnramifiedField F S)/F)

/-- Continuous surjective quotient homomorphism $\mathrm{Gal}(\overline{F} / F) \toₜ* G_{F, S}$
restricting automorphisms to `maximalUnramifiedField F S`. -/
@[expose]
def sRamifiedMk (F : Type*) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    Field.absoluteGaloisGroup F →ₜ* sRamifiedGaloisGroup F S :=
  ⟨(AlgEquiv.restrictNormalHom (maximalUnramifiedField F S)).comp
      (show Field.absoluteGaloisGroup F →* Gal(AlgebraicClosure F/F) from MonoidHom.id _),
    InfiniteGalois.restrictNormalHom_continuous (maximalUnramifiedField F S)⟩

/-- Evaluation of `sRamifiedMk` as `AlgEquiv.restrictNormalHom`. -/
@[scoped simp]
theorem sRamifiedMk_apply (F : Type*) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (σ : Field.absoluteGaloisGroup F) :
    sRamifiedMk F S σ =
      AlgEquiv.restrictNormalHom (maximalUnramifiedField F S)
        (σ : Gal(AlgebraicClosure F/F)) :=
  rfl

/-- Surjectivity of `sRamifiedMk F S`. -/
theorem surjective_sRamifiedMk (F : Type*) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    Function.Surjective (sRamifiedMk F S) :=
  AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F)

/-- Definitional characterization of `maximalUnramifiedField F S`. -/
theorem unramifiedOutsideMaximalField_eq_sSup (F : Type u) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    maximalUnramifiedField F S =
      sSup {E : IntermediateField F (AlgebraicClosure F) |
        FiniteDimensional F E ∧ IsGalois F E ∧
          ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal} :=
  rfl

/-- Monotonicity of `maximalUnramifiedField F S` under `S₁ ⊆ S₂`. -/
theorem unramifiedOutsideMaximalField_mono {F : Type u} [Field F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS : S₁ ⊆ S₂) :
    maximalUnramifiedField F S₁ ≤ maximalUnramifiedField F S₂ := by
  rw [unramifiedOutsideMaximalField_eq_sSup, unramifiedOutsideMaximalField_eq_sSup]
  exact sSup_le_sSup fun _ ⟨hfin, hgal, hur⟩ ↦
    ⟨hfin, hgal, fun v hv₂ ↦ hur v fun hv₁ ↦ hv₂ (hS hv₁)⟩

private lemma exists_algLift_map {K L : Type*} [Field K] [Field L] (f : K →+* L) :
    ∃ g : AlgebraicClosure K →+* AlgebraicClosure L,
      g.comp (algebraMap K (AlgebraicClosure K)) = (algebraMap L (AlgebraicClosure L)).comp f ∧
      ∀ (σ : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K),
        DFunLike.coe (F := Gal(AlgebraicClosure L/L)) σ (g x) =
          g (DFunLike.coe (F := Gal(AlgebraicClosure K/K))
            (Field.absoluteGaloisGroup.map f σ) x) := by
  let instLocal1 : Algebra K L := f.toAlgebra
  let g : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let instLocal2 : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := g.toAlgebra
  have hInst1 : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (g.commutes x).symm
  refine ⟨g.toRingHom, RingHom.ext fun c ↦ g.commutes c, fun σ x ↦ ?_⟩
  have hmap : Field.absoluteGaloisGroup.map f = Field.absoluteGaloisGroup.mapOfAlgebra K L := rfl
  rw [hmap]
  let σL : Gal(AlgebraicClosure L/L) := σ
  exact ((σL.restrictScalarsHom K).restrictNormal_commutes (AlgebraicClosure K) x).symm

private lemma exists_localAlgLift {F : Type u} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) :
    ∃ algLift : AlgebraicClosure F →ₐ[F] AlgebraicClosure (v.adicCompletion F),
      ∀ (σ : Field.absoluteGaloisGroup (v.adicCompletion F)) (x : AlgebraicClosure F),
        DFunLike.coe (F := Gal(AlgebraicClosure (v.adicCompletion F)/(v.adicCompletion F)))
          σ (algLift x) =
          algLift (DFunLike.coe (F := Gal(AlgebraicClosure F/F))
            (Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) σ) x) := by
  obtain ⟨gRing, hg_comm, hg_gal⟩ := exists_algLift_map (algebraMap F (v.adicCompletion F))
  exact ⟨{ gRing with
      commutes' := fun c ↦
        (RingHom.congr_fun hg_comm c).trans
          (IsScalarTower.algebraMap_apply F (v.adicCompletion F)
            (AlgebraicClosure (v.adicCompletion F)) c).symm }, hg_gal⟩

/-- Local-global inertia criterion for finite Galois subextensions of `AlgebraicClosure F`:
`Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal` holds iff local inertia at `v` maps into
`E.fixingSubgroup`. -/
theorem isUnramifiedIn_iff_local_inertia_le_fixingSubgroup
    {F : Type u} [Field F] [NumberField F]
    (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E] [IsGalois F E]
    (v : HeightOneSpectrum (𝓞 F)) :
    Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal ↔
      ∀ σ ∈ TauCeti.inertiaSubgroup (v.adicCompletion F),
        (Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) σ :
          Gal(AlgebraicClosure F/F)) ∈ E.fixingSubgroup := by
  let instLocal1 : NumberField E := NumberField.of_module_finite F E
  let Kv := v.adicCompletion F
  obtain ⟨algLift, hg_gal⟩ := exists_localAlgLift v
  let φ : E →ₐ[F] AlgebraicClosure Kv := algLift.comp E.val
  obtain ⟨w, hw_lies, ψ, hψ_eq⟩ := TauCeti.exists_algHom_adicCompletion_eq E v φ
  let instLocal2 : w.asIdeal.LiesOver v.asIdeal := hw_lies
  let Ew := w.adicCompletion E
  let Lloc : IntermediateField Kv (AlgebraicClosure Kv) := ψ.fieldRange
  have hInst1 : Module.Finite Kv Lloc := Module.Finite.equiv ψ.equivFieldRange.toLinearEquiv
  let instLocal3 : NormedField Lloc :=
    TauCeti.finiteIntermediateFieldNormedField Kv (AlgebraicClosure Kv) Lloc
  let instLocal4 : ValuativeRel Lloc :=
    TauCeti.finiteIntermediateFieldValuativeRel Kv (AlgebraicClosure Kv) Lloc
  let instLocal5 : TopologicalSpace Lloc :=
    TauCeti.finiteIntermediateFieldTopology Kv (AlgebraicClosure Kv) Lloc
  have hInst2 : IsNonarchimedeanLocalField Lloc :=
    TauCeti.finiteIntermediateField_isNonarchimedeanLocalField Kv (AlgebraicClosure Kv) Lloc
  have hInst3 : ValuativeExtension Kv Lloc :=
    TauCeti.finiteIntermediateField_valuativeExtension Kv (AlgebraicClosure Kv) Lloc
  have hInst4 : CharZero Kv :=
    ⟨fun a b h ↦ Nat.cast_injective (R := F) ((algebraMap F Kv).injective <| by
      rw [map_natCast, map_natCast]
      exact h)⟩
  have hInst5 : Algebra.IsSeparable Kv Lloc := inferInstance
  have hfix_iff : ∀ σ : Field.absoluteGaloisGroup Kv,
      (Field.absoluteGaloisGroup.map (algebraMap F Kv) σ : Gal(AlgebraicClosure F/F)) ∈
        E.fixingSubgroup ↔ σ ∈ Lloc.fixingSubgroup := fun σ ↦ by
    let σK : Gal(AlgebraicClosure Kv/Kv) := σ
    let σF : Gal(AlgebraicClosure F/F) := Field.absoluteGaloisGroup.map (algebraMap F Kv) σ
    refine ⟨fun hσE y ↦ ?_, fun hσL x ↦ ?_⟩
    · obtain ⟨z, hz⟩ := y.2
      change σK y.1 = y.1
      rw [← hz]
      classical
      let ψ' : Ew →ₐ[Kv] AlgebraicClosure Kv := σK.toAlgHom.comp ψ
      let wSub : {w' : HeightOneSpectrum (𝓞 E) // w'.asIdeal.LiesOver v.asIdeal} := ⟨w, hw_lies⟩
      let evW : (Kv ⊗[F] E) →ₐ[Kv] Ew :=
        (Pi.evalAlgHom _ (fun w' : {w' : HeightOneSpectrum (𝓞 E) //
          w'.asIdeal.LiesOver v.asIdeal} ↦ w'.1.adicCompletion E) wSub).comp
          (v.adicCompletionSemilocalEquiv F (𝓞 E) E).toAlgHom
      obtain ⟨uTen, huTen⟩ := (v.adicCompletionSemilocalEquiv F (𝓞 E) E).surjective
        (Function.update (0 : ∀ w' : {w' : HeightOneSpectrum (𝓞 E) //
          w'.asIdeal.LiesOver v.asIdeal}, w'.1.adicCompletion E) wSub z)
      have hev_u : evW uTen = z := by
        change v.adicCompletionSemilocalEquiv F (𝓞 E) E uTen wSub = z
        rw [huTen, Function.update_self]
      have hcomp_eq : ψ.comp evW = ψ'.comp evW := by
        apply Algebra.TensorProduct.ext
        · ext
        · ext e
          change ψ (v.adicCompletionSemilocalEquiv F (𝓞 E) E (1 ⊗ₜ[F] e) wSub) =
            σK (ψ (v.adicCompletionSemilocalEquiv F (𝓞 E) E (1 ⊗ₜ[F] e) wSub))
          rw [v.adicCompletionSemilocalEquiv_tmul, map_one, one_mul, (hψ_eq e).symm]
          have hcomm : σK (algLift e.1) = algLift (σF e.1) := hg_gal σ e.1
          have hσEe : σF e.1 = e.1 := hσE e
          change φ e = σK (algLift e.1)
          rw [hcomm, hσEe]
          rfl
      have hz_eq := AlgHom.congr_fun hcomp_eq uTen
      change ψ (evW uTen) = σK (ψ (evW uTen)) at hz_eq
      rw [hev_u] at hz_eq
      exact hz_eq.symm
    · have hψx : ψ (algebraMap E Ew x) = algLift x.1 := (hψ_eq x).symm
      have hfix_ψ : σK (ψ (algebraMap E Ew x)) = ψ (algebraMap E Ew x) :=
        hσL ⟨ψ (algebraMap E Ew x), ⟨algebraMap E Ew x, rfl⟩⟩
      rw [hψx] at hfix_ψ
      have hcomm : σK (algLift x.1) = algLift (σF x.1) := hg_gal σ x.1
      exact algLift.injective (hcomm.symm.trans hfix_ψ)
  have hur_loc_iff : IsUnramified Kv Lloc ↔
      TauCeti.inertiaSubgroup Kv ≤ Lloc.fixingSubgroup :=
    (TauCeti.inertiaSubgroup_le_fixingSubgroup_iff Lloc).symm
  have hur_ew_iff : IsUnramified Kv Ew ↔ IsUnramified Kv Lloc := by
    let eqvL : Ew ≃ₐ[Kv] Lloc := ψ.equivFieldRange
    rw [TauCeti.isUnramified_iff_inertiaDegree_eq_finrank,
      TauCeti.isUnramified_iff_inertiaDegree_eq_finrank,
      TauCeti.inertiaDegree_eq_of_algEquiv Kv Ew Lloc eqvL,
      eqvL.toLinearEquiv.finrank_eq]
  have hInst6 : Module.Finite (𝓞 F) (𝓞 E) := IsIntegralClosure.finite (𝓞 F) F E (𝓞 E)
  have hur_prime_iff : ∀ (Q : Ideal (𝓞 E)) [Q.IsPrime] [Q.LiesOver v.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 F) Q ↔ Q.ramificationIdx (𝓞 F) = 1 := by
    intro Q hQp hQl
    have hInst7 : v.asIdeal.IsMaximal := v.isMaximal
    have hInst8 : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q v.asIdeal
    let instLocal6 : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    let instLocal7 : Field (𝓞 E ⧸ Q) := Ideal.Quotient.field Q
    let instLocal8 : Algebra (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) :=
      Ideal.Quotient.algebraQuotientOfLEComap (le_of_eq hQl.over)
    have hInst9 : IsScalarTower (𝓞 F) (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hInst10 : Algebra.IsIntegral (𝓞 F) (𝓞 E ⧸ Q) :=
      ⟨fun y ↦ by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact (Algebra.IsIntegral.isIntegral (R := 𝓞 F) x).map
          (IsScalarTower.toAlgHom (𝓞 F) (𝓞 E) (𝓞 E ⧸ Q))⟩
    have hInst11 : Algebra.IsIntegral (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) :=
      Algebra.IsIntegral.tower_top (𝓞 F)
    have hsep : Algebra.IsSeparable (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) := inferInstance
    rw [Ideal.isUnramifiedAt_iff_ramificationIdx_eq_one_and_isSeparable_quotient v.asIdeal Q]
    exact and_iff_left hsep
  have hur_at_w : Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal ↔ IsUnramified Kv Ew := by
    rw [hur_prime_iff w.asIdeal,
      TauCeti.isUnramified_iff_ramificationIndex_eq_one,
      ramificationIndex_adicCompletion v w]
  have hgoal_rhs : (∀ σ ∈ TauCeti.inertiaSubgroup Kv,
      (Field.absoluteGaloisGroup.map (algebraMap F Kv) σ : Gal(AlgebraicClosure F/F)) ∈
        E.fixingSubgroup) ↔ TauCeti.inertiaSubgroup Kv ≤ Lloc.fixingSubgroup :=
    forall_congr' fun σ ↦ imp_congr_right fun _ ↦ hfix_iff σ
  rw [hgoal_rhs, ← hur_loc_iff, ← hur_ew_iff, ← hur_at_w]
  refine ⟨fun hIn ↦ hIn w.asIdeal w.isPrime hw_lies, fun hw_ur Q hQ_prime hQ_lies ↦ ?_⟩
  have hInst12 : Q.IsPrime := hQ_prime
  have hInst13 : Q.LiesOver v.asIdeal := hQ_lies
  let instLocal9 : MulSemiringAction Gal(E/F) (𝓞 E) :=
    IsIntegralClosure.MulSemiringAction (𝓞 F) F E (𝓞 E)
  have hInst14 : IsGaloisGroup Gal(E/F) (𝓞 F) (𝓞 E) :=
    IsGaloisGroup.of_isFractionRing Gal(E/F) (𝓞 F) (𝓞 E) F E
  rw [hur_prime_iff Q,
    ← Ideal.ramificationIdx_eq_of_isGaloisGroup v.asIdeal w.asIdeal Q Gal(E/F),
    ← hur_prime_iff w.asIdeal]
  exact hw_ur

/-- Compositum stability for finite Galois subextensions of `maximalUnramifiedField F S`. -/
theorem sup_le_unramifiedOutsideMaximalField {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))}
    {E₁ E₂ : IntermediateField F (AlgebraicClosure F)}
    [FiniteDimensional F E₁] [IsGalois F E₁] [FiniteDimensional F E₂] [IsGalois F E₂]
    (hur₁ : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 E₁) v.asIdeal)
    (hur₂ : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 E₂) v.asIdeal) :
    FiniteDimensional F ↥(E₁ ⊔ E₂) ∧ IsGalois F ↥(E₁ ⊔ E₂) ∧
      (∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 ↥(E₁ ⊔ E₂)) v.asIdeal) ∧
      E₁ ⊔ E₂ ≤ maximalUnramifiedField F S := by
  let M : IntermediateField F (AlgebraicClosure F) := E₁ ⊔ E₂
  have hnormM : Normal F M := by
    let f : Bool → IntermediateField F (AlgebraicClosure F) := fun b ↦ if b then E₁ else E₂
    have hInst1 (b : Bool) : Normal F (f b) := by
      cases b
      · dsimp [f]
        exact IsGalois.to_normal
      · dsimp [f]
        exact IsGalois.to_normal
    have hsup : (⨆ b : Bool, f b) = M :=
      le_antisymm
        (iSup_le fun b ↦ by
          cases b
          · exact le_sup_right
          · exact le_sup_left)
        (sup_le (le_iSup f true) (le_iSup f false))
    rw [← hsup]
    exact IntermediateField.normal_iSup F (AlgebraicClosure F) f
  have hgalM : IsGalois F M :=
    { to_isSeparable := Algebra.IsSeparable.of_integral F M
      to_normal := hnormM }
  have hInst2 : IsGalois F M := hgalM
  have hurM : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 M) v.asIdeal := by
    intro v hvS
    rw [isUnramifiedIn_iff_local_inertia_le_fixingSubgroup M v]
    intro σ hσ
    have h₁ := (isUnramifiedIn_iff_local_inertia_le_fixingSubgroup E₁ v).mp (hur₁ v hvS) σ hσ
    have h₂ := (isUnramifiedIn_iff_local_inertia_le_fixingSubgroup E₂ v).mp (hur₂ v hvS) σ hσ
    have hfix : (E₁ ⊔ E₂).fixingSubgroup = E₁.fixingSubgroup ⊓ E₂.fixingSubgroup :=
      IntermediateField.fixingSubgroup_sup
    change (Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) σ :
      Gal(AlgebraicClosure F/F)) ∈ (E₁ ⊔ E₂).fixingSubgroup
    rw [hfix]
    exact ⟨h₁, h₂⟩
  refine ⟨inferInstance, hgalM, hurM, ?_⟩
  rw [unramifiedOutsideMaximalField_eq_sSup]
  exact le_sSup ⟨inferInstance, hgalM, hurM⟩

/-- Every element of `maximalUnramifiedField F S` belongs to a single finite Galois
subextension unramified outside `S`. -/
theorem exists_finiteGalois_unramified_of_mem_maximalField
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    {x : AlgebraicClosure F} (hx : x ∈ maximalUnramifiedField F S) :
    ∃ E : IntermediateField F (AlgebraicClosure F),
      FiniteDimensional F E ∧ IsGalois F E ∧
        (∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal) ∧
        x ∈ E := by
  let genSet : Set (IntermediateField F (AlgebraicClosure F)) :=
    {E | FiniteDimensional F E ∧ IsGalois F E ∧
      ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal}
  have hbot : (⊥ : IntermediateField F (AlgebraicClosure F)) ∈ genSet := by
    let E₀ : IntermediateField F (AlgebraicClosure F) := ⊥
    refine ⟨inferInstance, inferInstance, fun v _ ↦ ?_⟩
    rw [isUnramifiedIn_iff_local_inertia_le_fixingSubgroup E₀ v]
    intro σ _ ⟨y, hy⟩
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hy
    exact AlgEquiv.commutes _ c
  let U : Subfield (AlgebraicClosure F) :=
    { carrier := {z | ∃ E ∈ genSet, z ∈ E}
      mul_mem' := fun {_ _} ⟨E₁, ⟨hf₁, hg₁, hu₁⟩, ha⟩ ⟨E₂, ⟨hf₂, hg₂, hu₂⟩, hb⟩ ↦ by
        let instLocal1 := hf₁
        let instLocal2 := hg₁
        let instLocal3 := hf₂
        let instLocal4 := hg₂
        obtain ⟨hfM, hgM, huM, _⟩ := sup_le_unramifiedOutsideMaximalField hu₁ hu₂
        exact ⟨E₁ ⊔ E₂, ⟨hfM, hgM, huM⟩,
          mul_mem ((le_sup_left : E₁ ≤ E₁ ⊔ E₂) ha) ((le_sup_right : E₂ ≤ E₁ ⊔ E₂) hb)⟩
      one_mem' := ⟨⊥, hbot, one_mem _⟩
      add_mem' := fun {_ _} ⟨E₁, ⟨hf₁, hg₁, hu₁⟩, ha⟩ ⟨E₂, ⟨hf₂, hg₂, hu₂⟩, hb⟩ ↦ by
        let instLocal5 := hf₁
        let instLocal6 := hg₁
        let instLocal7 := hf₂
        let instLocal8 := hg₂
        obtain ⟨hfM, hgM, huM, _⟩ := sup_le_unramifiedOutsideMaximalField hu₁ hu₂
        exact ⟨E₁ ⊔ E₂, ⟨hfM, hgM, huM⟩,
          add_mem ((le_sup_left : E₁ ≤ E₁ ⊔ E₂) ha) ((le_sup_right : E₂ ≤ E₁ ⊔ E₂) hb)⟩
      zero_mem' := ⟨⊥, hbot, zero_mem _⟩
      neg_mem' := fun {_} ⟨E, hE, ha⟩ ↦ ⟨E, hE, neg_mem ha⟩
      inv_mem' := fun {_} ⟨E, hE, ha⟩ ↦ ⟨E, hE, inv_mem ha⟩ }
  let UInt : IntermediateField F (AlgebraicClosure F) :=
    { U with
      algebraMap_mem' := fun r ↦ ⟨⊥, hbot, IntermediateField.algebraMap_mem ⊥ r⟩ }
  have hsSup_le : maximalUnramifiedField F S ≤ UInt := by
    rw [unramifiedOutsideMaximalField_eq_sSup]
    exact sSup_le fun E hE z hz ↦ ⟨E, hE, hz⟩
  obtain ⟨E, ⟨hfE, hgE, huE⟩, hxE⟩ := hsSup_le hx
  exact ⟨E, hfE, hgE, huE, hxE⟩

/-- Local inertia at any prime `v ∉ S` maps to `1` in `sRamifiedGaloisGroup F S`. -/
theorem unramifiedOutsideMk_map_inertia_eq_one {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S)
    {σ : Field.absoluteGaloisGroup (v.adicCompletion F)}
    (hσ : σ ∈ TauCeti.inertiaSubgroup (v.adicCompletion F)) :
    sRamifiedMk F S
      (Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) σ) = 1 := by
  let M := maximalUnramifiedField F S
  let σF : Gal(AlgebraicClosure F/F) :=
    Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) σ
  have hfixM : σF ∈ M.fixingSubgroup := by
    intro ⟨x, hx⟩
    obtain ⟨E, hfE, hgE, huE, hxE⟩ := exists_finiteGalois_unramified_of_mem_maximalField hx
    let instLocal1 := hfE
    let instLocal2 := hgE
    exact (isUnramifiedIn_iff_local_inertia_le_fixingSubgroup E v).mp (huE v hv) σ hσ ⟨x, hxE⟩
  rw [sRamifiedMk_apply]
  ext ⟨x, hx⟩
  have hcomm : ((AlgEquiv.restrictNormalHom M σF ⟨x, hx⟩ : M) : AlgebraicClosure F) = σF x :=
    σF.restrictNormal_commutes M ⟨x, hx⟩
  exact hcomm.trans (hfixM ⟨x, hx⟩)

/-- Separable-closure copy of `maximalUnramifiedField F S`. -/
@[expose]
def separableUnramifiedSubfield (F : Type u) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) : IntermediateField F (SeparableClosure F) :=
  (maximalUnramifiedField F S).comap (separableClosure F (AlgebraicClosure F)).val

/-- In characteristic zero (`NumberField F`), `separableClosure F (AlgebraicClosure F) = ⊤`. -/
theorem separableClosure_algebraicClosure_eq_top (F : Type u) [Field F] [NumberField F] :
    separableClosure F (AlgebraicClosure F) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  exact mem_separableClosure_iff.mpr (Algebra.IsSeparable.isSeparable F x)

/-- Evaluating `separableUnramifiedSubfield F S` inside `AlgebraicClosure F` recovers
`maximalUnramifiedField F S`. -/
theorem map_val_separableUnramifiedSubfield (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    (separableUnramifiedSubfield F S).map (separableClosure F (AlgebraicClosure F)).val =
      maximalUnramifiedField F S := by
  ext x
  rw [IntermediateField.mem_map]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ?_⟩
  have htop : x ∈ separableClosure F (AlgebraicClosure F) := by
    rw [separableClosure_algebraicClosure_eq_top F]
    exact IntermediateField.mem_top
  exact ⟨⟨x, htop⟩, hx, rfl⟩

/-- The closed normal fixing subgroup of `separableUnramifiedSubfield F S` inside
`TauCeti.AbsoluteGaloisGroup F`. -/
@[expose]
def separableUnramifiedFixingSubgroup (F : Type u) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) : Subgroup (TauCeti.AbsoluteGaloisGroup F) :=
  (separableUnramifiedSubfield F S).fixingSubgroup

/-- Membership in `separableUnramifiedFixingSubgroup F S` via `absoluteGaloisGroupRestrictEquiv`. -/
theorem mem_separableUnramifiedFixingSubgroup_iff {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} {g : TauCeti.AbsoluteGaloisGroup F} :
    g ∈ separableUnramifiedFixingSubgroup F S ↔
      (((absoluteGaloisGroupRestrictEquiv F).symm g : Field.absoluteGaloisGroup F) :
        Gal(AlgebraicClosure F/F)) ∈ (maximalUnramifiedField F S).fixingSubgroup := by
  let σ : Gal(AlgebraicClosure F/F) := (absoluteGaloisGroupRestrictEquiv F).symm g
  refine ⟨fun hg ⟨x, hx⟩ ↦ ?_, fun hσ ⟨y, hy⟩ ↦ ?_⟩
  · have htop : x ∈ separableClosure F (AlgebraicClosure F) := by
      rw [separableClosure_algebraicClosure_eq_top F]
      exact IntermediateField.mem_top
    have hgy : g ⟨x, htop⟩ = ⟨x, htop⟩ := hg ⟨⟨x, htop⟩, hx⟩
    have hcoe := absoluteGaloisGroupRestrictEquiv_symm_apply_coe F g ⟨x, htop⟩
    exact hcoe.trans (congrArg Subtype.val hgy)
  · apply Subtype.ext
    have hcoe := (absoluteGaloisGroupRestrictEquiv_symm_apply_coe F g y).symm
    exact hcoe.trans (hσ ⟨y.1, hy⟩)

/-- `separableUnramifiedFixingSubgroup F S` equals the image of
`(maximalUnramifiedField F S).fixingSubgroup` under `absoluteGaloisGroupRestrictEquiv F`. -/
theorem separableUnramifiedFixingSubgroup_eq_map (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    separableUnramifiedFixingSubgroup F S =
      Subgroup.map (absoluteGaloisGroupRestrictEquiv F).toMonoidHom
        (show Subgroup (Field.absoluteGaloisGroup F) from
          (maximalUnramifiedField F S).fixingSubgroup) := by
  ext g
  rw [mem_separableUnramifiedFixingSubgroup_iff, Subgroup.mem_map]
  refine ⟨fun hg ↦ ⟨(absoluteGaloisGroupRestrictEquiv F).symm g, hg,
    (absoluteGaloisGroupRestrictEquiv F).apply_symm_apply g⟩, ?_⟩
  rintro ⟨σ, hσ, rfl⟩
  change (((absoluteGaloisGroupRestrictEquiv F).symm (absoluteGaloisGroupRestrictEquiv F σ) :
    Field.absoluteGaloisGroup F) : Gal(AlgebraicClosure F/F)) ∈ _
  rw [(absoluteGaloisGroupRestrictEquiv F).symm_apply_apply]
  exact hσ

/-- Normality of `separableUnramifiedFixingSubgroup F S` in `TauCeti.AbsoluteGaloisGroup F`. -/
scoped instance instNormalSeparableUnramifiedFixingSubgroup (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    (separableUnramifiedFixingSubgroup F S).Normal := by
  rw [separableUnramifiedFixingSubgroup_eq_map F S]
  have hnorm : (show Subgroup (Field.absoluteGaloisGroup F) from
      (maximalUnramifiedField F S).fixingSubgroup).Normal :=
    instNormalFixingSubgroupMaximalUnramifiedField F S
  exact Subgroup.Normal.map hnorm (absoluteGaloisGroupRestrictEquiv F).toMonoidHom
    (absoluteGaloisGroupRestrictEquiv F).surjective

/-- Closedness of `separableUnramifiedFixingSubgroup F S` in `TauCeti.AbsoluteGaloisGroup F`. -/
theorem isClosed_separableUnramifiedFixingSubgroup (F : Type u) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    IsClosed (separableUnramifiedFixingSubgroup F S : Set (TauCeti.AbsoluteGaloisGroup F)) :=
  IntermediateField.fixingSubgroup_isClosed_of_isAlgebraic (separableUnramifiedSubfield F S)

/-- Inverse image of `separableUnramifiedFixingSubgroup F S` in `Field.absoluteGaloisGroup F`. -/
theorem map_symm_separableUnramifiedFixingSubgroup (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    (separableUnramifiedFixingSubgroup F S).map
      (absoluteGaloisGroupRestrictEquiv F).symm.toMonoidHom =
      ((maximalUnramifiedField F S).fixingSubgroup : Subgroup (Field.absoluteGaloisGroup F)) := by
  rw [separableUnramifiedFixingSubgroup_eq_map F S, Subgroup.map_map]
  ext σ
  rw [Subgroup.mem_map]
  refine ⟨fun ⟨τ, hτ, hστ⟩ ↦ ?_, fun hσ ↦ ⟨σ, hσ, ?_⟩⟩
  · have heq : τ = σ :=
      (absoluteGaloisGroupRestrictEquiv F).injective
        (((absoluteGaloisGroupRestrictEquiv F).apply_symm_apply _).symm.trans
          (congrArg (absoluteGaloisGroupRestrictEquiv F) hστ))
    exact heq ▸ hτ
  · exact (absoluteGaloisGroupRestrictEquiv F).symm_apply_apply σ

/-- Canonical topological group isomorphism identifying the separable-closure quotient
`TauCeti.AbsoluteGaloisGroup F ⧸ separableUnramifiedFixingSubgroup F S` with
`SouleEtaleChern`'s `sRamifiedGaloisGroup F S`. -/
@[expose]
def separableUnramifiedQuotientEquiv (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    (TauCeti.AbsoluteGaloisGroup F ⧸ separableUnramifiedFixingSubgroup F S) ≃ₜ*
      sRamifiedGaloisGroup F S := by
  let H : Subgroup (Field.absoluteGaloisGroup F) := (maximalUnramifiedField F S).fixingSubgroup
  have hNormAbs : H.Normal := instNormalFixingSubgroupMaximalUnramifiedField F S
  exact ((absoluteGaloisGroupRestrictEquiv F).symm.quotientCongr
    (separableUnramifiedFixingSubgroup F S) H
    (map_symm_separableUnramifiedFixingSubgroup F S)).trans
    (absoluteGaloisGroupQuotientEquivOfEq (K := F) (M := maximalUnramifiedField F S)
      (H := H) rfl)

/-- Evaluating `separableUnramifiedQuotientEquiv F S` on the coset of `g` applies
`sRamifiedMk F S` to `(absoluteGaloisGroupRestrictEquiv F).symm g`. -/
@[scoped simp]
theorem separableUnramifiedQuotientEquiv_mk (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (g : TauCeti.AbsoluteGaloisGroup F) :
    separableUnramifiedQuotientEquiv F S
      (g : TauCeti.AbsoluteGaloisGroup F ⧸ separableUnramifiedFixingSubgroup F S) =
      sRamifiedMk F S ((absoluteGaloisGroupRestrictEquiv F).symm g) := by
  let H : Subgroup (Field.absoluteGaloisGroup F) := (maximalUnramifiedField F S).fixingSubgroup
  have hNormAbs : H.Normal := instNormalFixingSubgroupMaximalUnramifiedField F S
  change ((absoluteGaloisGroupRestrictEquiv F).symm.quotientCongr
    (separableUnramifiedFixingSubgroup F S) H
    (map_symm_separableUnramifiedFixingSubgroup F S)).trans
    (absoluteGaloisGroupQuotientEquivOfEq (K := F) (M := maximalUnramifiedField F S)
      (H := H) rfl)
    (g : TauCeti.AbsoluteGaloisGroup F ⧸ separableUnramifiedFixingSubgroup F S) = _
  rw [ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.quotientCongr_mk (absoluteGaloisGroupRestrictEquiv F).symm,
    absoluteGaloisGroupQuotientEquivOfEq_mk (H := H) rfl]
  rfl

/-- Local inertia along any separable-closure embedding `τ : SeparableClosure F →ₐ[F]
SeparableClosure (v.adicCompletion F)` maps into `separableUnramifiedFixingSubgroup F S` for
every prime `v ∉ S`. -/
theorem absoluteGaloisGroupMap_inertia_mem_separableUnramifiedFixingSubgroup
    {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S)
    (τ : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
    {σ : Field.absoluteGaloisGroup (v.adicCompletion F)}
    (hσ : σ ∈ TauCeti.inertiaSubgroup (v.adicCompletion F)) :
    absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv (v.adicCompletion F) σ) ∈
      separableUnramifiedFixingSubgroup F S := by
  let Kv := v.adicCompletion F
  rw [mem_separableUnramifiedFixingSubgroup_iff]
  intro ⟨x, hx⟩
  obtain ⟨E, hfE, hgE, huE, hxE⟩ := exists_finiteGalois_unramified_of_mem_maximalField hx
  let instLocal1 := hfE
  let instLocal2 := hgE
  let g_sep := absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv Kv σ)
  let g_alg : Gal(AlgebraicClosure F/F) := (absoluteGaloisGroupRestrictEquiv F).symm g_sep
  let σ_std : Gal(AlgebraicClosure F/F) := Field.absoluteGaloisGroup.map (algebraMap F Kv) σ
  have htop_x : x ∈ separableClosure F (AlgebraicClosure F) := by
    rw [separableClosure_algebraicClosure_eq_top F]
    exact IntermediateField.mem_top
  let incE : E →ₐ[F] SeparableClosure F :=
    { toFun := fun z ↦ ⟨z.1, by
        rw [separableClosure_algebraicClosure_eq_top F]
        exact IntermediateField.mem_top⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  let j₁ : E →ₐ[F] AlgebraicClosure Kv :=
    (((separableClosure Kv (AlgebraicClosure Kv)).val.restrictScalars F).comp τ).comp incE
  obtain ⟨algLift, hg_gal⟩ := exists_localAlgLift v
  let j₂ : E →ₐ[F] AlgebraicClosure Kv := algLift.comp E.val
  obtain ⟨ρ, hρ⟩ := j₂.exists_comp_eq_of_normal j₁
  let σK : Gal(AlgebraicClosure Kv/Kv) := σ
  have hσ_fix : ∀ y : E, σK (j₂ y) = j₂ y := by
    intro y
    have h1 : σ_std ∈ E.fixingSubgroup :=
      (isUnramifiedIn_iff_local_inertia_le_fixingSubgroup E v).mp (huE v hv) σ hσ
    have h2 : σ_std y.1 = y.1 := h1 y
    have hcomm : σK (algLift y.1) = algLift (σ_std y.1) := hg_gal σ y.1
    exact hcomm.trans (congrArg algLift h2)
  have hj₁_fix : ∀ y : E, σK (j₁ y) = j₁ y := by
    intro y
    rw [← hρ]
    exact hσ_fix (ρ y)
  have hg_mem : g_alg x ∈ E := by
    have hc : ((AlgEquiv.restrictNormalHom E g_alg ⟨x, hxE⟩ : E) : AlgebraicClosure F) =
        g_alg x :=
      g_alg.restrictNormal_commutes E ⟨x, hxE⟩
    rw [← hc]
    exact (AlgEquiv.restrictNormalHom E g_alg ⟨x, hxE⟩).2
  have hg_y : j₁ ⟨g_alg x, hg_mem⟩ = j₁ ⟨x, hxE⟩ := by
    have hcoe : g_alg x = (g_sep ⟨x, htop_x⟩ : AlgebraicClosure F) :=
      absoluteGaloisGroupRestrictEquiv_symm_apply_coe F g_sep ⟨x, htop_x⟩
    have hinc : incE ⟨g_alg x, hg_mem⟩ = g_sep (incE ⟨x, hxE⟩) := Subtype.ext hcoe
    change ((τ (incE ⟨g_alg x, hg_mem⟩) : SeparableClosure Kv) : AlgebraicClosure Kv) = _
    rw [hinc, absoluteGaloisGroupMap_commutes]
    exact (coe_absoluteGaloisGroupRestrictEquiv_apply Kv σ (τ (incE ⟨x, hxE⟩))).trans
      (hj₁_fix ⟨x, hxE⟩)
  exact congrArg Subtype.val (j₁.injective hg_y)

end UnramifiedAndSeparableSequence

/-! ### 2. Kummer–Selmer Degree-One Isomorphism and All-Weight Mod-$\ell^n$ $H^1$ Finiteness -/

section KummerSelmerAndH1Finiteness

private lemma algEquiv_zpow_apply_eq {K L : Type*} [Field K] [Field L] [Algebra K L]
    (σ : Gal(L/K)) {x : L} (hx : σ x = x) (j : ℤ) :
    (σ ^ j) x = x := by
  have hnat : ∀ k : ℕ, (σ ^ k) x = x := fun k ↦ by
    induction k with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, hx]
  rcases Int.eq_nat_or_neg j with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast]
    exact hnat k
  · rw [zpow_neg, zpow_natCast]
    exact (σ ^ k).injective (by
      rw [show (σ ^ k)⁻¹ = (σ ^ k).symm from rfl, AlgEquiv.apply_symm_apply, hnat k])

/-- Every `(ℓ^n)`-th root `α ∈ AlgebraicClosure F` of an element `a : Fˣ` whose valuation outside
`S` is divisible by `ℓ ^ n` lies in `maximalUnramifiedField F S` whenever
`primesAboveSet F ℓ ⊆ S`. -/
theorem selmer_root_mem_unramifiedOutsideMaximalField {ℓ : ℕ} [hℓ : Fact (Nat.Prime ℓ)]
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : primesAboveSet F ℓ ⊆ S) (n : ℕ) {a : Fˣ}
    (ha : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      ((ℓ ^ n : ℕ) : ℤ) ∣ (v.valuationOfNeZero a).toAdd)
    {α : AlgebraicClosure F} (hα : α ^ ℓ ^ n = algebraMap F (AlgebraicClosure F) (a : F)) :
    α ∈ maximalUnramifiedField F S := by
  have hln_pos : 0 < ℓ ^ n := pow_pos hℓ.out.pos n
  have hln_ne : ℓ ^ n ≠ 0 := hln_pos.ne'
  have hInst1 : NeZero (ℓ ^ n) := ⟨hln_ne⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure F) (ℓ ^ n)
  let E₁ : IntermediateField F (AlgebraicClosure F) := IntermediateField.adjoin F {ζ}
  let Eα : IntermediateField F (AlgebraicClosure F) := IntermediateField.adjoin F {α}
  let E : IntermediateField F (AlgebraicClosure F) := E₁ ⊔ Eα
  have hζ_int : IsIntegral F ζ := (hζ.isIntegral hln_pos).tower_top
  have hα_int : IsIntegral F α := (IsIntegral.pow_iff hln_pos).mp (hα ▸ isIntegral_algebraMap)
  have hInst2 : FiniteDimensional F E₁ := IntermediateField.adjoin.finiteDimensional hζ_int
  have hInst3 : FiniteDimensional F Eα := IntermediateField.adjoin.finiteDimensional hα_int
  have hfin_E : FiniteDimensional F E := inferInstance
  have hα_ne : α ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow hln_ne] at hα
    exact a.ne_zero
      ((algebraMap F (AlgebraicClosure F)).injective (hα.symm.trans (map_zero _).symm))
  have hmap_E : ∀ τ : Gal(AlgebraicClosure F/F), E.map τ.toAlgHom ≤ E := fun τ ↦ by
    have hle_comap : E₁ ⊔ Eα ≤ E.comap τ.toAlgHom := by
      refine sup_le ?_ ?_
      · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        change τ.toAlgHom ζ ∈ E
        have hpow : (τ ζ) ^ ℓ ^ n = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
        obtain ⟨k, _, hk⟩ := (hζ.isUnit_unit hln_ne).eq_pow_of_mem_rootsOfUnity
          (rootsOfUnity.mkOfPowEq (τ ζ) hpow).2
        rw [show τ.toAlgHom ζ = ζ ^ k by simpa using congrArg Units.val hk.symm]
        exact (le_sup_left : E₁ ≤ E) (pow_mem (IntermediateField.mem_adjoin_simple_self F ζ) k)
      · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        change τ.toAlgHom α ∈ E
        have hq : (τ α / α) ^ ℓ ^ n = 1 := by
          rw [div_pow, ← map_pow, hα, AlgEquiv.commutes]
          exact div_self
            ((map_ne_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).mpr a.ne_zero)
        obtain ⟨k, _, hk⟩ := (hζ.isUnit_unit hln_ne).eq_pow_of_mem_rootsOfUnity
          (rootsOfUnity.mkOfPowEq (τ α / α) hq).2
        have hτα : τ.toAlgHom α = ζ ^ k * α := (div_eq_iff hα_ne).mp
          (by simpa using congrArg Units.val hk.symm)
        rw [hτα]
        exact mul_mem
          ((le_sup_left : E₁ ≤ E) (pow_mem (IntermediateField.mem_adjoin_simple_self F ζ) k))
          ((le_sup_right : Eα ≤ E) (IntermediateField.mem_adjoin_simple_self F α))
    rintro _ ⟨z, hz, rfl⟩
    exact hle_comap hz
  have hnorm_fix : E.fixingSubgroup.Normal := ⟨fun σ hσ τ ⟨x, hx⟩ ↦ by
    have hfix : σ (τ⁻¹ x) = τ⁻¹ x := hσ ⟨τ⁻¹ x, hmap_E τ⁻¹ ⟨x, hx, rfl⟩⟩
    change τ (σ (τ⁻¹ x)) = x
    rw [hfix]
    exact τ.apply_symm_apply x⟩
  have hgal_E : IsGalois F E := (InfiniteGalois.normal_iff_isGalois E).mp hnorm_fix
  have hInst4 : IsGalois F E := hgal_E
  have hur_E : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal := by
    intro v hvS
    rw [isUnramifiedIn_iff_local_inertia_le_fixingSubgroup E v]
    intro σ hσ
    let Kv := v.adicCompletion F
    let σF : Gal(AlgebraicClosure F/F) := Field.absoluteGaloisGroup.map (algebraMap F Kv) σ
    let σK : Gal(AlgebraicClosure Kv/Kv) := σ
    obtain ⟨algLift, hg_gal⟩ := exists_localAlgLift v
    have hv_not_ℓ : (ℓ : 𝓞 F) ∉ v.asIdeal := fun hmem ↦ hvS (hSℓ (mem_primesAboveSet_iff.mpr hmem))
    have hv_not_pow : ((ℓ ^ n : ℕ) : 𝓞 F) ∉ v.asIdeal := by
      rw [Nat.cast_pow]
      exact fun hp ↦ hv_not_ℓ (v.isPrime.mem_of_pow_mem n hp)
    have hp_ndvd : ¬ ringChar 𝓀[Kv] ∣ ℓ ^ n :=
      mt v.ringChar_residueField_adicCompletion_dvd_iff.mp hv_not_pow
    have hfix_ζ : σF ζ = ζ := by
      have hζ_pow : (algLift ζ) ^ (ℓ ^ n) =
          algebraMap Kv (AlgebraicClosure Kv) ((1 : Kvˣ) : Kv) := by
        rw [← map_pow, hζ.pow_eq_one, map_one, Units.val_one, map_one]
      have hζ_ur : algLift ζ ∈ maximalUnramifiedExtension Kv (AlgebraicClosure Kv) :=
        mem_maximalUnramifiedExtension_of_pow_eq hp_ndvd (one_mem (unitFiltration Kv 0)) hζ_pow
      have hσ_ζ : σK (algLift ζ) = algLift ζ := (mem_inertiaSubgroup_iff.mp hσ) (algLift ζ) hζ_ur
      exact algLift.injective ((hg_gal σ ζ).symm.trans hσ_ζ)
    have hfix_α : σF α = α := by
      let av : Kvˣ := Units.map (algebraMap F Kv).toMonoidHom a
      have hval_av : (normalizedValuation Kv av).toAdd = -(v.valuationOfNeZero a).toAdd := by
        have h := v.coe_normalizedValuation_unitsMap_algebraMap (K := F) a
        rw [← HeightOneSpectrum.valuationOfNeZero_eq, ← WithZero.coe_inv, WithZero.coe_inj] at h
        exact (congrArg Multiplicative.toAdd h).trans (toAdd_inv _)
      obtain ⟨k, hk⟩ := Int.dvd_neg.mpr (ha v hvS)
      rw [← hval_av] at hk
      obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer (K := Kv)
      let u : Kvˣ := av * ϖ ^ (-(normalizedValuation Kv av).toAdd)
      have hu : u ∈ unitFiltration Kv 0 := by
        rw [mem_unitFiltration_zero, ← normalizedValuation_eq_one_iff, map_mul, map_zpow,
          (isUniformizer_def ϖ).mp hϖ, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_neg,
          ofAdd_toAdd, mul_inv_cancel]
      let w : Kvˣ := ϖ ^ (-k)
      let z : AlgebraicClosure Kv := algLift α * algebraMap Kv (AlgebraicClosure Kv) (w : Kv)
      have hz_pow : z ^ (ℓ ^ n) = algebraMap Kv (AlgebraicClosure Kv) (u : Kv) := by
        have hw_pow : w ^ (ℓ ^ n) = ϖ ^ (-(normalizedValuation Kv av).toAdd) := by
          change (ϖ ^ (-k)) ^ (ℓ ^ n) = _
          rw [← zpow_natCast, ← zpow_mul, hk]
          congr 1
          ring
        calc z ^ (ℓ ^ n)
            = algLift (α ^ (ℓ ^ n)) *
                algebraMap Kv (AlgebraicClosure Kv) ((w ^ (ℓ ^ n) : Kvˣ) : Kv) := by
                rw [mul_pow, map_pow, Units.val_pow_eq_pow_val, map_pow]
          _ = algebraMap Kv (AlgebraicClosure Kv) (av : Kv) *
                algebraMap Kv (AlgebraicClosure Kv) ((w ^ (ℓ ^ n) : Kvˣ) : Kv) := by
                rw [hα, AlgHom.commutes]
                rfl
          _ = algebraMap Kv (AlgebraicClosure Kv) (u : Kv) := by
                rw [← map_mul, hw_pow]
                rfl
      have hz_ur : z ∈ maximalUnramifiedExtension Kv (AlgebraicClosure Kv) :=
        mem_maximalUnramifiedExtension_of_pow_eq hp_ndvd hu hz_pow
      have hσ_z : σK z = z := (mem_inertiaSubgroup_iff.mp hσ) z hz_ur
      have hw_ne : algebraMap Kv (AlgebraicClosure Kv) (w : Kv) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap Kv (AlgebraicClosure Kv)).injective).mpr w.ne_zero
      have hσ_α : σK (algLift α) = algLift α := by
        have hmul : σK (algLift α) * algebraMap Kv (AlgebraicClosure Kv) (w : Kv) =
            algLift α * algebraMap Kv (AlgebraicClosure Kv) (w : Kv) := by
          calc σK (algLift α) * algebraMap Kv (AlgebraicClosure Kv) (w : Kv)
              = σK z := by
                change _ = σK (algLift α * algebraMap Kv (AlgebraicClosure Kv) (w : Kv))
                rw [map_mul, AlgEquiv.commutes]
            _ = z := hσ_z
        exact mul_right_cancel₀ hw_ne hmul
      exact algLift.injective ((hg_gal σ α).symm.trans hσ_α)
    have hle_fix : E ≤ IntermediateField.fixedField (Subgroup.zpowers σF) := by
      refine sup_le ?_ ?_
      · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        intro ⟨m, hm⟩
        obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hm
        exact algEquiv_zpow_apply_eq σF hfix_ζ j
      · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        intro ⟨m, hm⟩
        obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hm
        exact algEquiv_zpow_apply_eq σF hfix_α j
    exact fun x ↦ hle_fix x.2 ⟨σF, Subgroup.mem_zpowers σF⟩
  have hE_le : E ≤ maximalUnramifiedField F S := by
    rw [unramifiedOutsideMaximalField_eq_sSup]
    exact le_sSup ⟨hfin_E, hgal_E, hur_E⟩
  exact hE_le ((le_sup_right : Eα ≤ E) (IntermediateField.mem_adjoin_simple_self F α))

/-- Conversely, an element `a : Fˣ` that is an `m`-th power inside
`maximalUnramifiedField F S` has valuation divisible by `m` at every prime `v ∉ S`. -/
theorem dvd_valuation_of_pow_mem_unramifiedOutsideMaximalField
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (m : ℕ) {a : Fˣ} {α : AlgebraicClosure F}
    (hα_mem : α ∈ maximalUnramifiedField F S)
    (hα_pow : α ^ m = algebraMap F (AlgebraicClosure F) (a : F))
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S) :
    (m : ℤ) ∣ (v.valuationOfNeZero a).toAdd := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [pow_zero] at hα_pow
    have ha1 : a = 1 := Units.ext ((algebraMap F (AlgebraicClosure F)).injective
      (hα_pow.symm.trans (map_one _).symm))
    rw [ha1, map_one, toAdd_one]
    exact dvd_zero 0
  · obtain ⟨E, hfE, hgE, huE, hxE⟩ := exists_finiteGalois_unramified_of_mem_maximalField hα_mem
    let instLocal1 := hfE
    let instLocal2 := hgE
    let instLocal3 : NumberField E := NumberField.of_module_finite F E
    have hInst1 : Algebra.IsIntegral (𝓞 F) (𝓞 E) := Algebra.IsIntegral.tower_top ℤ
    have hInst2 : IsScalarTower (𝓞 F) (𝓞 E) E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hInst3 : FaithfulSMul (𝓞 F) (𝓞 E) := FaithfulSMul.of_field_isFractionRing (𝓞 F) (𝓞 E) F E
    obtain ⟨w, hw_under⟩ := HeightOneSpectrum.under_surjective (𝓞 F) (B := 𝓞 E) v
    have hw_lies : w.asIdeal.LiesOver v.asIdeal :=
      HeightOneSpectrum.under_eq_iff_liesOver.mp hw_under
    have hInst4 : w.asIdeal.LiesOver v.asIdeal := hw_lies
    have hram : w.asIdeal.ramificationIdx (𝓞 F) = 1 :=
      (huE v hv).ramificationIdx_eq_one hw_lies
    let αE : E := ⟨α, hxE⟩
    have hαE_ne : αE ≠ 0 := fun h0 ↦ by
      have h0' : α = 0 := congrArg Subtype.val h0
      rw [h0', zero_pow hm] at hα_pow
      exact a.ne_zero ((algebraMap F (AlgebraicClosure F)).injective
        (hα_pow.symm.trans (map_zero _).symm))
    let uE : Eˣ := Units.mk0 αE hαE_ne
    have huE_pow : Units.map (algebraMap F E).toMonoidHom a = uE ^ m := by
      apply Units.ext
      apply Subtype.ext
      change algebraMap F (AlgebraicClosure F) (a : F) = α ^ m
      exact hα_pow.symm
    have hval_eq : w.valuationOfNeZero (Units.map (algebraMap F E).toMonoidHom a) =
        v.valuationOfNeZero a := by
      have hv_lies : w.valuationOfNeZero (Units.map (algebraMap F E).toMonoidHom a) =
          (v.valuationOfNeZero a) ^ w.asIdeal.ramificationIdx (𝓞 F) := by
        rw [HeightOneSpectrum.valuationOfNeZero_eq_iff, WithZero.coe_pow,
          HeightOneSpectrum.valuationOfNeZero_eq]
        exact (HeightOneSpectrum.valuation_liesOver E v w (a : F)).symm
      rw [hv_lies, hram, pow_one]
    rw [← hval_eq, huE_pow, map_pow, toAdd_pow, nsmul_eq_mul]
    exact dvd_mul_right (m : ℤ) _

/-- When `primesAboveSet F ℓ ⊆ S`, `(maximalUnramifiedField F S).fixingSubgroup` lies in the kernel
of `localCyclotomicCharacter ℓ F`. -/
theorem fixingSubgroup_le_ker_sRamifiedCyclotomic {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    {F : Type*} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : primesAboveSet F ℓ ⊆ S) {σ : Field.absoluteGaloisGroup F}
    (hσ : (σ : Gal(AlgebraicClosure F/F)) ∈ (maximalUnramifiedField F S).fixingSubgroup) :
    localCyclotomicCharacter ℓ F σ = 1 := by
  rw [localCyclotomicCharacter_apply, cyclotomicCharacter_eq_one_iff]
  intro n t ht
  have ht_mem : t ∈ maximalUnramifiedField F S :=
    selmer_root_mem_unramifiedOutsideMaximalField hSℓ n (a := 1) (fun _ _ ↦ by simp)
      (by simpa using ht)
  exact hσ ⟨t, ht_mem⟩

/-- The $\ell$-adic cyclotomic character
$\chi_{\mathrm{cyc}, \ell} : G_{F, S} \toₜ* \mathbb{Z}_\ell^\times$
on `sRamifiedGaloisGroup F S` when `primesAboveSet F ℓ ⊆ S`. -/
@[expose]
def sRamifiedCyclotomicChar (ℓ : ℕ) [Fact (Nat.Prime ℓ)]
    (F : Type*) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ S) :
    sRamifiedGaloisGroup F S →ₜ* ℤ_[ℓ]ˣ := by
  let M := maximalUnramifiedField F S
  let H : Subgroup Gal(AlgebraicClosure F/F) := M.fixingSubgroup
  let χGal : Gal(AlgebraicClosure F/F) →* ℤ_[ℓ]ˣ :=
    (localCyclotomicCharacter ℓ F).comp
      (show Gal(AlgebraicClosure F/F) →* Field.absoluteGaloisGroup F from MonoidHom.id _)
  let qBar : Gal(AlgebraicClosure F/F) ⧸ H →* ℤ_[ℓ]ˣ :=
    QuotientGroup.lift H χGal fun σ hσ ↦
      fixingSubgroup_le_ker_sRamifiedCyclotomic hSℓ (σ := σ) hσ
  have hcont : Continuous qBar :=
    (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr
      (localCyclotomicCharacter_continuous ℓ F)
  let qEquiv := quotientFixingSubgroupEquiv F (AlgebraicClosure F) M
  exact ContinuousMonoidHom.comp ⟨qBar, hcont⟩ ⟨qEquiv.symm.toMonoidHom, qEquiv.continuous_invFun⟩

/-- Compatibility of `sRamifiedCyclotomicChar` with `sRamifiedMk`. -/
@[scoped simp]
theorem sRamifiedCyclotomicChar_mk (ℓ : ℕ) [Fact (Nat.Prime ℓ)]
    (F : Type*) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ S) (σ : Field.absoluteGaloisGroup F) :
    sRamifiedCyclotomicChar ℓ F S hSℓ (sRamifiedMk F S σ) =
      localCyclotomicCharacter ℓ F σ := by
  let M := maximalUnramifiedField F S
  let σG : Gal(AlgebraicClosure F/F) := σ
  let χGal : Gal(AlgebraicClosure F/F) →* ℤ_[ℓ]ˣ :=
    (localCyclotomicCharacter ℓ F).comp
      (show Gal(AlgebraicClosure F/F) →* Field.absoluteGaloisGroup F from MonoidHom.id _)
  rw [sRamifiedMk_apply]
  have hsymm : (quotientFixingSubgroupEquiv F (AlgebraicClosure F) M).symm
      (AlgEquiv.restrictNormalHom M σG) = (σG : Gal(AlgebraicClosure F/F) ⧸ M.fixingSubgroup) :=
    quotientFixingSubgroupEquiv_symm_restrictNormalHom σG
  change QuotientGroup.lift M.fixingSubgroup χGal
      (fun τ hτ ↦ fixingSubgroup_le_ker_sRamifiedCyclotomic hSℓ (σ := τ) hτ)
      ((quotientFixingSubgroupEquiv F (AlgebraicClosure F) M).symm
        (AlgEquiv.restrictNormalHom M σG)) = localCyclotomicCharacter ℓ F σ
  rw [hsymm]
  rfl

/-- Canonical `G_{F, S}`-equivariant additive isomorphism identifying `ModPowTateTwist χ 1 n`
with the `N_S`-fixed subgroup of `KummerCoeff F (ℓ ^ n)` (`N_S` acts trivially since
`μ_{ℓ^n} ⊆ F_S`), induced by any choice of primitive `(ℓ^n)`-th root of unity in
`(SeparableClosure F)ˣ`. -/
@[expose]
def modPowOneEquivFixedKummerCoeff {ℓ : ℕ} [hℓ : Fact (Nat.Prime ℓ)]
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : primesAboveSet F ℓ ⊆ S) (n : ℕ)
    {ζ : (SeparableClosure F)ˣ} (hζ : IsPrimitiveRoot ζ (ℓ ^ n)) :
    ModPowTateTwist (sRamifiedCyclotomicChar ℓ F S hSℓ) 1 n ≃+
      FixedPoints.addSubgroup (separableUnramifiedFixingSubgroup F S)
        (KummerCoeff F (ℓ ^ n)) := by
  have hInst1 : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓ.out.ne_zero⟩
  let eZ : ZMod (ℓ ^ n) ≃+ KummerCoeff F (ℓ ^ n) := hζ.zmodEquivRootsOfUnity
  have hfix_all : ∀ y : KummerCoeff F (ℓ ^ n),
      y ∈ FixedPoints.addSubgroup (separableUnramifiedFixingSubgroup F S)
        (KummerCoeff F (ℓ ^ n)) := by
    intro y ⟨g, hg⟩
    refine Additive.toMul.injective (Subtype.ext (Units.ext ?_))
    let u : (SeparableClosure F)ˣ := (y.toMul : (SeparableClosure F)ˣ)
    have hu_pow : ((u : SeparableClosure F) : AlgebraicClosure F) ^ (ℓ ^ n) = 1 := by
      have hm := (mem_rootsOfUnity (ℓ ^ n) u).mp y.toMul.2
      exact (congrArg (fun v : (SeparableClosure F)ˣ ↦
        ((v : SeparableClosure F) : AlgebraicClosure F)) hm).trans rfl
    have hu_mem : ((u : SeparableClosure F) : AlgebraicClosure F) ∈
        maximalUnramifiedField F S :=
      selmer_root_mem_unramifiedOutsideMaximalField hSℓ n (a := 1)
        (fun _ _ ↦ by simp) (by simpa using hu_pow)
    have hg_alg := mem_separableUnramifiedFixingSubgroup_iff.mp hg ⟨_, hu_mem⟩
    have hcoe := absoluteGaloisGroupRestrictEquiv_symm_apply_coe F g (u : SeparableClosure F)
    exact Subtype.ext (hcoe.symm.trans hg_alg)
  exact
    { toFun := fun x ↦ ⟨eZ x.val, hfix_all (eZ x.val)⟩
      invFun := fun y ↦ ⟨eZ.symm y.1⟩
      left_inv := fun x ↦ ModPowTateTwist.ext (eZ.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (eZ.apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add eZ x.val y.val) }

/-- Equivariance of `modPowOneEquivFixedKummerCoeff` along `separableUnramifiedQuotientEquiv`. -/
theorem modPowOneEquivFixedKummerCoeff_smul {ℓ : ℕ} [hℓ : Fact (Nat.Prime ℓ)]
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : primesAboveSet F ℓ ⊆ S) (n : ℕ)
    {ζ : (SeparableClosure F)ˣ} (hζ : IsPrimitiveRoot ζ (ℓ ^ n))
    (q : TauCeti.AbsoluteGaloisGroup F ⧸ separableUnramifiedFixingSubgroup F S)
    (x : ModPowTateTwist (sRamifiedCyclotomicChar ℓ F S hSℓ) 1 n) :
    modPowOneEquivFixedKummerCoeff hSℓ n hζ (separableUnramifiedQuotientEquiv F S q • x) =
      q • modPowOneEquivFixedKummerCoeff hSℓ n hζ x := by
  have hInst1 : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓ.out.ne_zero⟩
  induction q using QuotientGroup.induction_on with | H g => ?_
  apply Subtype.ext
  rw [coe_quotient_smul_fixedPoints_addSubgroup, separableUnramifiedQuotientEquiv_mk]
  change hζ.zmodEquivRootsOfUnity
      ((sRamifiedMk F S ((absoluteGaloisGroupRestrictEquiv F).symm g) • x).val) =
    g • hζ.zmodEquivRootsOfUnity x.val
  let σ : Field.absoluteGaloisGroup F := (absoluteGaloisGroupRestrictEquiv F).symm g
  have hval_smul : (sRamifiedMk F S σ • x).val =
      PadicInt.toZModPow n (localCyclotomicCharacter ℓ F σ : ℤ_[ℓ]) * x.val := by
    rw [ModPowTateTwist.val_smul, charScalar_apply, charPow_one,
      sRamifiedCyclotomicChar_mk]
  rw [hval_smul]
  refine Additive.toMul.injective (Subtype.ext (Units.ext ?_))
  let c : ZMod (ℓ ^ n) := PadicInt.toZModPow n (localCyclotomicCharacter ℓ F σ : ℤ_[ℓ])
  let xv : ℕ := x.val.val
  have hc_cast : (c.val : ZMod (ℓ ^ n)) = c := ZMod.natCast_zmod_val c
  have hx_cast : (xv : ZMod (ℓ ^ n)) = x.val := ZMod.natCast_zmod_val x.val
  have hmul_cast : ((c.val * xv : ℕ) : ZMod (ℓ ^ n)) = c * x.val := by
    rw [Nat.cast_mul, hc_cast, hx_cast]
  have hlhs : (((hζ.zmodEquivRootsOfUnity (c * x.val)).toMul : (SeparableClosure F)ˣ) :
      SeparableClosure F) = ((ζ ^ (c.val * xv) : (SeparableClosure F)ˣ) : SeparableClosure F) := by
    rw [← hmul_cast, IsPrimitiveRoot.coe_zmodEquivRootsOfUnity_apply_natCast]
  have hrhs : (((hζ.zmodEquivRootsOfUnity x.val).toMul : (SeparableClosure F)ˣ) :
      SeparableClosure F) = ((ζ ^ xv : (SeparableClosure F)ˣ) : SeparableClosure F) := by
    rw [← hx_cast, IsPrimitiveRoot.coe_zmodEquivRootsOfUnity_apply_natCast]
  change (((hζ.zmodEquivRootsOfUnity (c * x.val)).toMul : (SeparableClosure F)ˣ) :
      SeparableClosure F) =
    g (((hζ.zmodEquivRootsOfUnity x.val).toMul : (SeparableClosure F)ˣ) : SeparableClosure F)
  rw [hlhs, hrhs, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, map_pow, pow_mul]
  congr 1
  apply Subtype.ext
  let σG : Gal(AlgebraicClosure F/F) := σ
  have hg_coe : ((g (ζ : SeparableClosure F) : SeparableClosure F) : AlgebraicClosure F) =
      σG ((ζ : SeparableClosure F) : AlgebraicClosure F) :=
    (absoluteGaloisGroupRestrictEquiv_symm_apply_coe F g (ζ : SeparableClosure F)).symm
  rw [hg_coe]
  have hζ_alg_pow : (((ζ : SeparableClosure F) : AlgebraicClosure F)) ^ (ℓ ^ n) = 1 := by
    have hp := congrArg (fun u : (SeparableClosure F)ˣ ↦
      ((u : SeparableClosure F) : AlgebraicClosure F)) hζ.pow_eq_one
    simpa using hp
  have hspec := cyclotomicCharacter.spec ℓ σG.toRingEquiv
    ((ζ : SeparableClosure F) : AlgebraicClosure F) hζ_alg_pow
  rw [← localCyclotomicCharacter_apply] at hspec
  simpa [c] using hspec.symm

/-- Degree-one inflation from the `S`-ramified separable Galois quotient lands in
`TauCeti.unramifiedOutsideKummerCohomology τ S m`. -/
theorem explicitInfl1_mem_unramifiedOutsideKummerCohomology
    {F : Type u} [Field F] [NumberField F]
    (τ : ∀ v : HeightOneSpectrum (𝓞 F),
      SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
    (S : Set (HeightOneSpectrum (𝓞 F))) (m : ℕ)
    (x : H1 (TauCeti.AbsoluteGaloisGroup F ⧸ separableUnramifiedFixingSubgroup F S)
      (FixedPoints.addSubgroup (separableUnramifiedFixingSubgroup F S) (KummerCoeff F m))) :
    explicitInfl1 (TauCeti.AbsoluteGaloisGroup F) (KummerCoeff F m)
      (separableUnramifiedFixingSubgroup F S) x ∈
        TauCeti.unramifiedOutsideKummerCohomology τ S m := by
  rw [TauCeti.mem_unramifiedOutsideKummerCohomology_iff]
  intro v hvS
  refine ContinuousMonoidHom.explicitRes1_explicitMap1_eq_zero_of_map_le
    (absoluteGaloisGroupMap (τ v)) (kummerCoeffBaseChange m (τ v))
    continuous_of_discreteTopology (kummerCoeffBaseChange_smul m (τ v)) ?_
    (DFunLike.congr_fun
      (explicitRes1_comp_explicitInfl1 (TauCeti.AbsoluteGaloisGroup F) (KummerCoeff F m)
        (separableUnramifiedFixingSubgroup F S)) x)
  rintro _ ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
  exact absoluteGaloisGroupMap_inertia_mem_separableUnramifiedFixingSubgroup hvS (τ v) hσ

/-- Surjectivity of degree-one inflation onto
`TauCeti.unramifiedOutsideKummerCohomology τ S (ℓ ^ n)` whenever `primesAboveSet F ℓ ⊆ S`. -/
theorem exists_explicitInfl1_eq_of_mem_unramifiedOutsideKummerCohomology
    {ℓ : ℕ} [hℓ : Fact (Nat.Prime ℓ)] {F : Type u} [Field F] [NumberField F]
    (τ : ∀ v : HeightOneSpectrum (𝓞 F),
      SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSℓ : primesAboveSet F ℓ ⊆ S) (n : ℕ)
    (y : TauCeti.unramifiedOutsideKummerCohomology τ S (ℓ ^ n)) :
    ∃ x : H1 (TauCeti.AbsoluteGaloisGroup F ⧸ separableUnramifiedFixingSubgroup F S)
      (FixedPoints.addSubgroup (separableUnramifiedFixingSubgroup F S)
        (KummerCoeff F (ℓ ^ n))),
      explicitInfl1 (TauCeti.AbsoluteGaloisGroup F) (KummerCoeff F (ℓ ^ n))
        (separableUnramifiedFixingSubgroup F S) x = y.1 := by
  have hunit : IsUnit ((ℓ ^ n : ℕ) : F) :=
    IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (pow_ne_zero n hℓ.out.ne_zero))
  have hSnSet : ∀ v ∉ S, ((ℓ ^ n : ℕ) : 𝓞 F) ∉ v.asIdeal := by
    intro v hv hmem
    rw [Nat.cast_pow] at hmem
    exact hv (hSℓ (mem_primesAboveSet_iff.mpr (v.isPrime.mem_of_pow_mem n hmem)))
  obtain ⟨a, ha_sel, hy_eq⟩ :=
    (TauCeti.mem_unramifiedOutsideKummerCohomology_iff_exists hunit hSnSet).mp y.2
  rw [← hy_eq]
  have hres_zero : (TauCeti.kummerMap F (ℓ ^ n) hunit a).toAdd ∈
      (explicitRes1 (TauCeti.AbsoluteGaloisGroup F) (KummerCoeff F (ℓ ^ n))
        (separableUnramifiedFixingSubgroup F S)).ker := by
    rw [AddMonoidHom.mem_ker]
    obtain ⟨α, hα⟩ := TauCeti.exists_pow_eq_units_map hunit a
    rw [TauCeti.kummerMap_eq_kummerCocycleClass hunit hα, TauCeti.kummerCocycleClass_def,
      QuotientAddGroup.mk'_apply, explicitRes1_mk, H1pi_eq_zero_iff, mem_B1_iff]
    refine ⟨0, fun ⟨g, hg⟩ ↦ ?_⟩
    rw [smul_zero, sub_zero, cocyclesMap1_apply, AddMonoidHom.id_apply,
      ContinuousMonoidHom.subgroupSubtype_apply]
    have hα_alg_pow : (((α : SeparableClosure F) : AlgebraicClosure F)) ^ (ℓ ^ n) =
        algebraMap F (AlgebraicClosure F) (a : F) := by
      have hp := congrArg (fun u : (SeparableClosure F)ˣ ↦
        ((u : SeparableClosure F) : AlgebraicClosure F)) hα
      simpa using hp
    have ha_dvd : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
        ((ℓ ^ n : ℕ) : ℤ) ∣ (v.valuationOfNeZero a).toAdd :=
      fun v hv ↦
        (HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff v (ℓ ^ n) a).mp (ha_sel v hv)
    have hα_mem : ((α : SeparableClosure F) : AlgebraicClosure F) ∈
        maximalUnramifiedField F S :=
      selmer_root_mem_unramifiedOutsideMaximalField hSℓ n ha_dvd hα_alg_pow
    have hg_fix := mem_separableUnramifiedFixingSubgroup_iff.mp hg ⟨_, hα_mem⟩
    have hcoe := absoluteGaloisGroupRestrictEquiv_symm_apply_coe F g (α : SeparableClosure F)
    have hgα : g • α = α := Units.ext (Subtype.ext (hcoe.symm.trans hg_fix))
    exact (TauCeti.kummerCocycle_eq_zero_iff hα g).mpr hgα |>.symm
  rwa [← explicitInfRes_exact (TauCeti.AbsoluteGaloisGroup F) (KummerCoeff F (ℓ ^ n))
    (separableUnramifiedFixingSubgroup F S)] at hres_zero

/-- **Canonical Kummer–Selmer Degree-One Isomorphism**:
for every algebraic number field `F`, prime `ℓ`, level `n : ℕ`, finite set `S` with
`primesAboveSet F ℓ ⊆ (S : Set _)`, and primitive `(ℓ^n)`-th root of unity `ζ` in
`(SeparableClosure F)ˣ`, continuous degree-one cohomology
`H1 (sRamifiedGaloisGroup F (S : Set _)) (ModPowTateTwist χ 1 n)` is canonically
isomorphic to the additive number-field Selmer group `Additive F(S, ℓ^n)`. -/
@[expose]
def h1ModPowOneEquivSelmerGroup {ℓ : ℕ} [hℓ : Fact (Nat.Prime ℓ)]
    {F : Type u} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ (S : Set (HeightOneSpectrum (𝓞 F))))
    (n : ℕ) {ζ : (SeparableClosure F)ˣ} (hζ : IsPrimitiveRoot ζ (ℓ ^ n)) :
    H1 (sRamifiedGaloisGroup F (S : Set (HeightOneSpectrum (𝓞 F))))
      (ModPowTateTwist
        (sRamifiedCyclotomicChar ℓ F (S : Set (HeightOneSpectrum (𝓞 F))) hSℓ) 1 n) ≃+
    Additive (IsDedekindDomain.selmerGroup
      (R := 𝓞 F) (K := F) (S := (S : Set (HeightOneSpectrum (𝓞 F)))) (n := ℓ ^ n)) := by
  have hInst1 : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓ.out.ne_zero⟩
  have hSn : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → ((ℓ ^ n : ℕ) : 𝓞 F) ∉ v.asIdeal := by
    intro v hvS hmem
    rw [Nat.cast_pow] at hmem
    exact hvS (Finset.mem_coe.mp
      (hSℓ (mem_primesAboveSet_iff.mpr (v.isPrime.mem_of_pow_mem n hmem))))
  let eH1Quot :=
    explicitMap1Equiv
      (sRamifiedGaloisGroup F (S : Set (HeightOneSpectrum (𝓞 F))))
      (ModPowTateTwist
        (sRamifiedCyclotomicChar ℓ F (S : Set (HeightOneSpectrum (𝓞 F))) hSℓ) 1 n)
      (TauCeti.AbsoluteGaloisGroup F ⧸
        separableUnramifiedFixingSubgroup F (S : Set (HeightOneSpectrum (𝓞 F))))
      (FixedPoints.addSubgroup
        (separableUnramifiedFixingSubgroup F (S : Set (HeightOneSpectrum (𝓞 F))))
        (KummerCoeff F (ℓ ^ n)))
      (separableUnramifiedQuotientEquiv F (S : Set (HeightOneSpectrum (𝓞 F))))
      (modPowOneEquivFixedKummerCoeff hSℓ n hζ)
      continuous_of_discreteTopology continuous_of_discreteTopology
      (modPowOneEquivFixedKummerCoeff_smul hSℓ n hζ)
  let τloc := canonicalLocalEmbeddings F
  let infl := explicitInfl1 (TauCeti.AbsoluteGaloisGroup F) (KummerCoeff F (ℓ ^ n))
    (separableUnramifiedFixingSubgroup F (S : Set (HeightOneSpectrum (𝓞 F))))
  let eInfl :
      H1 (TauCeti.AbsoluteGaloisGroup F ⧸
          separableUnramifiedFixingSubgroup F (S : Set (HeightOneSpectrum (𝓞 F))))
        (FixedPoints.addSubgroup
          (separableUnramifiedFixingSubgroup F (S : Set (HeightOneSpectrum (𝓞 F))))
          (KummerCoeff F (ℓ ^ n))) ≃+
      TauCeti.unramifiedOutsideKummerCohomology τloc
        (S : Set (HeightOneSpectrum (𝓞 F))) (ℓ ^ n) :=
    AddEquiv.ofBijective
      (infl.codRestrict _
        (explicitInfl1_mem_unramifiedOutsideKummerCohomology τloc
          (S : Set (HeightOneSpectrum (𝓞 F))) (ℓ ^ n)))
      ⟨fun x₁ x₂ h ↦ explicitInfl1_injective _ _ _ (congrArg Subtype.val h),
        fun y ↦ by
          obtain ⟨x, hx⟩ :=
            exists_explicitInfl1_eq_of_mem_unramifiedOutsideKummerCohomology τloc hSℓ n y
          exact ⟨x, Subtype.ext hx⟩⟩
  exact (eH1Quot.trans eInfl).trans (unramifiedOutsideKummerAddEquiv τloc S (ℓ ^ n) hSn).symm

/-- **Finiteness and Closed-Form Cardinality of Degree-One Mod-`ℓ^n` Étale Cohomology**:
for every number field `F`, prime `ℓ`, level `n`, and finite `S` containing `primesAboveSet F ℓ`,
`H1 (sRamifiedGaloisGroup F S) (ModPowTateTwist χ 1 n)` is finite and its `Nat.card` equals
`#μ_{ℓ^n}(F) * (ℓ^n)^{|S| + |InfinitePlace F| - 1} * #Cl_S(F)[ℓ^n]`. -/
theorem natCard_h1ModPowOne_unramifiedOutside (ℓ : ℕ) [hℓ : Fact (Nat.Prime ℓ)]
    (F : Type u) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ (S : Set (HeightOneSpectrum (𝓞 F)))) (n : ℕ) :
    Finite (H1 (sRamifiedGaloisGroup F (S : Set (HeightOneSpectrum (𝓞 F))))
      (ModPowTateTwist
        (sRamifiedCyclotomicChar ℓ F (S : Set (HeightOneSpectrum (𝓞 F))) hSℓ) 1 n)) ∧
    Nat.card (H1 (sRamifiedGaloisGroup F (S : Set (HeightOneSpectrum (𝓞 F))))
      (ModPowTateTwist
        (sRamifiedCyclotomicChar ℓ F (S : Set (HeightOneSpectrum (𝓞 F))) hSℓ) 1 n)) =
    Nat.card (rootsOfUnity (ℓ ^ n) F) *
      (ℓ ^ n) ^ (S.card + Fintype.card (InfinitePlace F) - 1) *
      Nat.card (powMonoidHom (ℓ ^ n) :
        ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F) →*
          ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)).ker := by
  have hln_ne : ℓ ^ n ≠ 0 := pow_ne_zero n hℓ.out.ne_zero
  have hNeZero : NeZero (ℓ ^ n) := ⟨hln_ne⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure F) (ℓ ^ n)
  let ζu : (SeparableClosure F)ˣ := (hζ.isUnit hln_ne).unit
  have hζu : IsPrimitiveRoot ζu (ℓ ^ n) :=
    IsPrimitiveRoot.coe_units_iff.mp (by simpa [ζu] using hζ)
  have hcard : Nat.card (H1 (sRamifiedGaloisGroup F (S : Set (HeightOneSpectrum (𝓞 F))))
      (ModPowTateTwist
        (sRamifiedCyclotomicChar ℓ F (S : Set (HeightOneSpectrum (𝓞 F))) hSℓ) 1 n)) =
    Nat.card (rootsOfUnity (ℓ ^ n) F) *
      (ℓ ^ n) ^ (S.card + Fintype.card (InfinitePlace F) - 1) *
      Nat.card (powMonoidHom (ℓ ^ n) :
        ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F) →*
          ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)).ker := by
    rw [Nat.card_congr (h1ModPowOneEquivSelmerGroup S hSℓ n hζu).toEquiv,
      Nat.card_congr Additive.toMul, natCard_selmerGroup_numberField F S (ℓ ^ n)]
  have hFinCl : Finite (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)) :=
    finite_sClassGroup F S
  have hpos_mu : 0 < Nat.card (rootsOfUnity (ℓ ^ n) F) := Nat.card_pos
  have hpos_pow : 0 < (ℓ ^ n) ^ (S.card + Fintype.card (InfinitePlace F) - 1) :=
    pow_pos (pow_pos hℓ.out.pos n) _
  have hpos_ker : 0 < Nat.card (powMonoidHom (ℓ ^ n) :
      ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F) →*
        ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)).ker := Nat.card_pos
  have hfin : Finite (H1 (sRamifiedGaloisGroup F (S : Set (HeightOneSpectrum (𝓞 F))))
      (ModPowTateTwist
        (sRamifiedCyclotomicChar ℓ F (S : Set (HeightOneSpectrum (𝓞 F))) hSℓ) 1 n)) :=
    Nat.finite_of_card_ne_zero (by
      rw [hcard]
      exact (mul_pos (mul_pos hpos_mu hpos_pow) hpos_ker).ne')
  exact ⟨hfin, hcard⟩

private lemma rat_unit_pow_odd_eq_one {m : ℕ} (hm : Odd m) {u : ℚˣ} (hu : u ^ m = 1) :
    (u : ℚ) = 1 := by
  have hu_val : (u : ℚ) ^ m = 1 := by simpa using congrArg Units.val hu
  have habs_pow : |(u : ℚ)| ^ m = 1 := by rw [← abs_pow, hu_val, abs_one]
  have hm_ne : m ≠ 0 := by
    rintro rfl
    exact Nat.not_odd_zero hm
  have habs_eq : |(u : ℚ)| = 1 :=
    (pow_left_inj₀ (abs_nonneg _) zero_le_one hm_ne).mp (habs_pow.trans (one_pow m).symm)
  rcases abs_eq (zero_le_one' ℚ) |>.mp habs_eq with h1 | hneg1
  · exact h1
  · exfalso
    rw [hneg1, hm.neg_one_pow] at hu_val
    norm_num at hu_val

/-- **Concrete Rational Evaluation at `ℓ = 3`**:
`primesAboveFinset ℚ 3 = {ratPrimeThree}` has cardinality `1`, and for every `n : ℕ`,
`H1 (sRamifiedGaloisGroup ℚ (primesAboveSet ℚ 3)) (ModPowTateTwist χ 1 n)` is finite of
cardinality `3 ^ n`. -/
theorem natCard_h1ModPowOne_rat_primesAboveThree (n : ℕ) :
    primesAboveFinset ℚ 3 = {ratPrimeThree} ∧
    Finite (H1 (sRamifiedGaloisGroup ℚ (primesAboveSet ℚ 3))
      (ModPowTateTwist
        (sRamifiedCyclotomicChar 3 ℚ (primesAboveSet ℚ 3) Set.Subset.rfl) 1 n)) ∧
    Nat.card (H1 (sRamifiedGaloisGroup ℚ (primesAboveSet ℚ 3))
      (ModPowTateTwist
        (sRamifiedCyclotomicChar 3 ℚ (primesAboveSet ℚ 3) Set.Subset.rfl) 1 n)) =
      3 ^ n := by
  have hfin_eq : primesAboveFinset ℚ 3 = {ratPrimeThree} := by
    ext v
    rw [mem_primesAboveFinset_iff, Finset.mem_singleton]
    rw [Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd,
      Rat.HeightOneSpectrum.absNorm_asIdeal]
    have hp : (Rat.HeightOneSpectrum.natGenerator v).Prime :=
      (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v).2
    rw [Nat.Prime.dvd_iff_eq Nat.prime_three hp.ne_one]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · apply (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
      apply Subtype.ext
      change Rat.HeightOneSpectrum.natGenerator v =
        Rat.HeightOneSpectrum.natGenerator ratPrimeThree
      rw [natGenerator_ratPrimeThree]
      exact h.symm
    · subst h
      exact natGenerator_ratPrimeThree.symm
  let S₃ := primesAboveFinset ℚ 3
  have hcoe : (S₃ : Set (HeightOneSpectrum (𝓞 ℚ))) = primesAboveSet ℚ 3 :=
    coe_primesAboveFinset ℚ 3
  have hSℓ : primesAboveSet ℚ 3 ⊆ (S₃ : Set (HeightOneSpectrum (𝓞 ℚ))) := hcoe.symm.subset
  have hcongr : ∀ (T : Set (HeightOneSpectrum (𝓞 ℚ))) (hT : primesAboveSet ℚ 3 ⊆ T)
      (_ : T = (S₃ : Set (HeightOneSpectrum (𝓞 ℚ)))),
      Nat.card (H1 (sRamifiedGaloisGroup ℚ T)
        (ModPowTateTwist (sRamifiedCyclotomicChar 3 ℚ T hT) 1 n)) =
      Nat.card (H1 (sRamifiedGaloisGroup ℚ (S₃ : Set (HeightOneSpectrum (𝓞 ℚ))))
        (ModPowTateTwist (sRamifiedCyclotomicChar 3 ℚ _ hSℓ) 1 n)) := by
    rintro T hT rfl
    rfl
  have hcard3 : Nat.card (H1 (sRamifiedGaloisGroup ℚ (primesAboveSet ℚ 3))
      (ModPowTateTwist
        (sRamifiedCyclotomicChar 3 ℚ (primesAboveSet ℚ 3) Set.Subset.rfl) 1 n)) = 3 ^ n := by
    rw [hcongr (primesAboveSet ℚ 3) Set.Subset.rfl hcoe.symm,
      (natCard_h1ModPowOne_unramifiedOutside 3 ℚ S₃ hSℓ n).2]
    have hSubCl : Subsingleton (ClassGroup ((S₃ : Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ)) :=
      subsingleton_sClassGroup_rat S₃
    have hker : Nat.card (powMonoidHom (3 ^ n) :
        ClassGroup ((S₃ : Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ) →*
          ClassGroup ((S₃ : Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ)).ker = 1 :=
      Nat.card_unique
    have hinf : Fintype.card (InfinitePlace ℚ) = 1 := Fintype.card_unique
    have hS3_card : S₃.card = 1 := by
      change (primesAboveFinset ℚ 3).card = 1
      rw [hfin_eq, Finset.card_singleton]
    have hmu : Nat.card (rootsOfUnity (3 ^ n) ℚ) = 1 := by
      have hodd : Odd (3 ^ n) := Odd.pow ⟨1, rfl⟩
      have hSubMu : Subsingleton (rootsOfUnity (3 ^ n) ℚ) := ⟨fun u₁ u₂ ↦
        Subtype.ext (Units.ext ((rat_unit_pow_odd_eq_one hodd
          ((mem_rootsOfUnity (3 ^ n) u₁.1).mp u₁.2)).trans
          (rat_unit_pow_odd_eq_one hodd ((mem_rootsOfUnity (3 ^ n) u₂.1).mp u₂.2)).symm))⟩
      exact Nat.card_unique
    rw [hmu, hS3_card, hinf, hker, one_mul, mul_one, Nat.add_sub_cancel, pow_one]
  have hfin3 : Finite (H1 (sRamifiedGaloisGroup ℚ (primesAboveSet ℚ 3))
      (ModPowTateTwist
        (sRamifiedCyclotomicChar 3 ℚ (primesAboveSet ℚ 3) Set.Subset.rfl) 1 n)) :=
    Nat.finite_of_card_ne_zero (by
      rw [hcard3]
      exact pow_ne_zero n (by decide))
  exact ⟨hfin_eq, hfin3, hcard3⟩

end KummerSelmerAndH1Finiteness

end PaperLib.NumberTheory.Iwasawa.EtaleSelmer
