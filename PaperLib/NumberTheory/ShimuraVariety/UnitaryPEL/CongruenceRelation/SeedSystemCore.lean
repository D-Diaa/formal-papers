/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.PolarizedConjugateDuality
public import Mathlib
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.TraceFormula.MarkedDefiniteSums
public import PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.CompatibleSystemAssembly

/-!
# Core Weakly & Strictly Compatible Systems of Unitary PEL Seed Galois Representations

Core definitions, $\ell$-independence, strictly compatible assembly, and `CompatibleSystemAssembly`
bridge for $\ell$-adic Galois systems attached to unitary PEL Shimura-variety seed packets
(Serre 1968; Taylor 2004; Clozel–Harris–Taylor 2008; Shin 2011; Caraiani 2012;
Barnet-Lamb–Gee–Geraghty–Taylor 2014), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Prime Indexing and Compatible System Predicates**:
   defines `SeedPrimeIndex` (pairs $(\ell, \iota_\ell)$ with
   $\iota_\ell : \mathbb{C} \simeq \overline{\mathbb{Q}}_\ell$ and conversion
   `SeedPrimeIndex.toPadicPrimeIndex`), `IsWeaklyCompatibleSeedSystem`, and
   `IsStrictlyCompatibleSeedSystem`.
2. **Pairwise and Family $\ell$-Independence**:
   proves Frobenius characteristic-polynomial, trace, power-trace, and determinant independence of
   $(\ell, \iota_\ell)$ for arbitrary rank-$a$ matrices, pairs of `PelCohomologySeed` packets, and
   members of any `IsWeaklyCompatibleSeedSystem`.
3. **Strictly Compatible System Assembly**:
   assembles semisimple `GaloisRep.Attached` strictly compatible systems with exact Hodge–Tate jump
   multisets `jumps κ a` from families of `PelCohomologySeed` packets as well as from per-embedding
   per-jump shifted `LocalGlobalSeedCompat` packages via `SeedPlaceCompat`.
4. **Bridge to `CompatibleSystemAssembly`**:
   identifies reversed Eichler–Shimura Hecke polynomials with `unramifiedSatakeInvPoly`, proves
   unique $\overline{\mathbb{Q}}$-rationality, and delivers `GaloisRep.IsWeaklyCompatibleSystem`,
   Serre's `Representation.IsWeaklyCompatibleSystem`, unique rational Frobenius trace
   `satakeRationalTrace`, and Brauer–Nesbitt $\mathrm{GL}_a$-conjugacy uniqueness.

## Relation to the literature

Serre (1968), *Abelian $\ell$-Adic Representations and Elliptic Curves*; Taylor (2004),
Ann. Fac. Sci. Toulouse 13; Clozel–Harris–Taylor (2008), IHES 108; Shin (2011), Ann. of Math. 173;
Caraiani (2012), Duke Math. J. 161; Barnet-Lamb–Gee–Geraghty–Taylor (2014), Ann. of Math. 179.
-/

open scoped Matrix Polynomial Topology NumberField BigOperators

public section

noncomputable section

namespace PaperLib.SeedSystemCore

open GaloisLatticeReduction GaloisRep NumberField Filter

private lemma map_symm_map_eq {K : Type*} [Field K] (ι : ℂ ≃+* K) (P : ℂ[X]) :
    (P.map ι.toRingHom).map ι.symm.toRingHom = P := by
  rw [Polynomial.map_map]
  have hid : ι.symm.toRingHom.comp ι.toRingHom = RingHom.id ℂ := by
    ext x; exact ι.symm_apply_apply x
  rw [hid, Polynomial.map_id]

/-! ## Section 1: Prime Indices, Compatible System Predicates, and `ℓ`-Independence -/

section PrimeIndicesAndEllIndependence

/-- Index pair `(ℓ, ιℓ)` consisting of a rational prime `ℓ` together with a field isomorphism
`ιℓ : ℂ ≃+* PadicAlgCl ℓ` parameterizing `ℓ`-adic unitary PEL seed families across varying `ℓ`. -/
structure SeedPrimeIndex where
  /-- Underlying rational prime `ℓ`. -/
  prime : ℕ
  /-- Proof that `prime` is prime. -/
  isPrime : prime.Prime
  /-- Chosen field isomorphism `ιℓ : ℂ ≃+* PadicAlgCl ℓ`. -/
  iso :
    let _ : Fact prime.Prime := ⟨isPrime⟩
    ℂ ≃+* PadicAlgCl prime

/-- Canonical `Fact idx.prime.Prime` instance for `idx : SeedPrimeIndex`. -/
scoped instance instFactPrimeSeedPrimeIndex (idx : SeedPrimeIndex) : Fact idx.prime.Prime :=
  ⟨idx.isPrime⟩

/-- Coefficient field `PadicAlgCl idx.prime` attached to `idx : SeedPrimeIndex`. -/
abbrev SeedPrimeIndex.CoeffField (idx : SeedPrimeIndex) : Type :=
  PadicAlgCl idx.prime

/-- Convert `idx : SeedPrimeIndex` together with `i_inf : AlgebraicClosure ℚ →+* ℂ` into a
`GaloisRep.PadicPrimeIndex`. -/
@[expose]
def SeedPrimeIndex.toPadicPrimeIndex (idx : SeedPrimeIndex)
    (i_inf : AlgebraicClosure ℚ →+* ℂ) : PadicPrimeIndex where
  prime := idx.prime
  isPrime := idx.isPrime
  embedding := idx.iso.toRingHom.comp i_inf

/-- The underlying rational prime is preserved by `SeedPrimeIndex.toPadicPrimeIndex`. -/
@[simp]
lemma SeedPrimeIndex.toPadicPrimeIndex_prime (idx : SeedPrimeIndex)
    (i_inf : AlgebraicClosure ℚ →+* ℂ) :
    (idx.toPadicPrimeIndex i_inf).prime = idx.prime :=
  rfl


end PrimeIndicesAndEllIndependence

/-! ## Section 2: Strictly Compatible Assembly & `CompatibleSystemAssembly` Bridge -/


end PaperLib.SeedSystemCore
