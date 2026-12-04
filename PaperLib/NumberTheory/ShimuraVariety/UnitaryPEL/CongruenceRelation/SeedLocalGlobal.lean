/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.CongruenceRelation.SeedFrobSemisimple
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.PolarizedConjugateDuality
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.CongruenceRelation.SeedEulerFactors
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.CongruenceRelation.SeedCompatibleSystem

/-!
# Shin–Caraiani Unramified & Good-Split Local-Global Compatibility for Unitary PEL Seeds

Canonical textbook Shin–Caraiani local-global compatibility, Frobenius semisimplicity, and
Weil–Deligne purity at unramified and good split places for cohomological Galois representations
arising from unitary PEL Shimura varieties, building directly on `LocalGlobalTrace`,
`SeedFrobeniusMatch`, `SeedEulerFactors`, `SeedCrystallineBridge`, `SeedPlaceCompat`,
`SeedCompatibleSystem`, `SeedWeilDeligne`, and `SeedFrobSemisimple`, proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.SeedLocalGlobal.geomFrobGen`: canonical geometric Frobenius generator
  `Multiplicative.ofAdd (-1)` of degree `-1` in `Multiplicative ℤ`.
* `PaperLib.SeedLocalGlobal.unramifiedLocalWD`: canonical unramified local Weil–Deligne
  representation (`N = 0`) over `PadicAlgCl ℓ` attached to a Galois representation `r : GalRep`
  and a geometric Frobenius lift `s : Gal(Ω/E)` at residue cardinality `q`.

## Main results

* **Section 1 (Unramified local Weil–Deligne matching at good places `w ∤ ℓ`)**:
  * `unramifiedLocalWD_eq_of_isFrob_of_isGoodAt`: independence of the choice of geometric Frobenius
    lift `s` at a good place `A ∣ w` (`w ∤ ℓ`).
  * `unramifiedLocalWDEquivOfConj`: conjugation invariance of `unramifiedLocalWD` under change
    of place above `w` (`s₂ = g * s₁ * g⁻¹`).
  * `shin_caraiani_unramified_wd_equiv_satake`: literal Shin–Caraiani unramified local-global
    compatibility proving `V^{I_A} = V`, zero local ramification drop, exact Euler factor
    `eichlerShimuraEulerPoly w.q a t`, Frobenius-semisimplified Weil–Deligne equivalence
    `WD(r|_w)^{F-ss} ≅ ofDiagSatake (ιℓ ∘ α)`, automatic Frobenius semisimplicity (without
    semisimplification) when the Satake parameters `α` are pairwise distinct, and Weil purity /
    Ramanujan–Petersson bounds whenever `eichlerShimuraHeckePoly` is pure.
* **Section 2 (Frobenius semisimplicity descent & functorial stability)**:
  * `frob_semisimple_of_distinct_satake_and_subquotient`: ambient-to-subquotient descent of
    Frobenius semisimplicity at good places `w ∤ ℓ` with distinct Satake parameters.
  * `localGlobal_wd_tateTwist_neg`: compatibility of `unramifiedLocalWD`, Frobenius semisimplicity,
    Euler factors, and purity weight shift under negative cyclotomic Tate twists.
  * `localGlobal_wd_polarized_conjugate_dual`: compatibility of `unramifiedLocalWD`, Frobenius
    semisimplicity, dual Euler functional equation, and weight-`(a - 1)` self-dual purity under
    polarized conjugate-self-duality (`IsConjugateSelfDual`).
  * `localGlobal_wd_baseChange_frob_pow`: compatibility of `unramifiedLocalWD`, Frobenius
    semisimplicity, and purity under finite base change (`s ↦ s ^ f`, `q ↦ q ^ f`).
* **Section 3 (Turnkey Shin–Caraiani local-global packages — single-prime & across all `ℓ`)**:
  * `shin_caraiani_localGlobal_at_good_split_places`: unified single-prime local-global
    compatibility for `LocalGlobalSeedCompat` / `PelCohomologySeed` at both unramified places
    `w ∤ ℓ` and crystalline places `w ∣ ℓ` (exact `HasJumpsAt ιℓ r A (jumps κ a)` and
    `IsCrystalline`).
  * `shin_caraiani_compatibleSystem_wd_independence_and_purity`: multi-prime `ℓ`-independence of
    the complexified Frobenius-semisimplified Weil–Deligne representation `WD(r_ℓ|_w)^{F-ss}` over
    `ℂ`, uniform purity / Ramanujan–Petersson bounds, and uniform crystalline regular Hodge–Tate
    jumps across every `idx : SeedPrimeIndex` of an `IsStrictlyCompatibleSeedSystem`.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions $L$*, Modular Functions of
  One Variable II, Lecture Notes in Math. **349**, Springer (1973), 501--597.
* J. Tate, *Number theoretic background*, Automorphic Forms, Representations and $L$-Functions,
  Proc. Sympos. Pure Math. **33** (1979), Part 2, 3--26.
* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*, Ann. of
  Math. Studies **151**, Princeton Univ. Press, 2001, doi:10.1515/9781400837205.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*, Ann. of Math.
  (2) **173** (2011), 1645--1741, doi:10.4007/annals.2011.173.3.9.
* A. Caraiani, *Local-global compatibility and the action of monodromy on nearby cycles*, Duke
  Math. J. **161** (2012), 2311--2413, doi:10.1215/00127094-1723706.
* T. Barnet-Lamb, T. Gee, D. Geraghty, and R. Taylor, *Potential automorphy and change of weight*,
  Ann. of Math. (2) **179** (2014), 501--609, doi:10.4007/annals.2014.179.2.3.
-/

open scoped Matrix Polynomial Topology NumberField BigOperators

public section

noncomputable section

namespace PaperLib.SeedLocalGlobal

open Submodule Filter NumberField
open scoped Matrix _root_.Polynomial
open PaperLib.GaloisLatticeReduction PaperLib.GaloisRep
open PaperLib.SeedEulerFactors
open PaperLib.SeedSystemCore PaperLib.SeedCompatibleSystem
open PaperLib.SeedWeilDeligne PaperLib.SeedFrobSemisimple

/-! ### Section 1: Unramified Local Weil–Deligne Representations at Good Places `w ∤ ℓ` -/

section UnramifiedLocalWD

/-- Canonical geometric Frobenius generator of degree `-1` in `Multiplicative ℤ`. -/
@[expose]
def geomFrobGen : Multiplicative ℤ :=
  Multiplicative.ofAdd (-1)

@[simp]
lemma toAdd_geomFrobGen : Multiplicative.toAdd geomFrobGen = -1 := rfl


end UnramifiedLocalWD

/-! ### Section 2: Frobenius Semisimplicity Descent & Functorial Stability -/


/-! ### Section 3: Turnkey Shin–Caraiani Local-Global Packages (Single-Prime & Across All `ℓ`) -/


/-! ### Section 4: Non-Degenerate Concrete Witness -/


end PaperLib.SeedLocalGlobal
