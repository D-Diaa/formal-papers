/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.ZMod
public import PaperLib.NumberTheory.Iwasawa.KummerEtaleBockstein.GaloisKummerExact
public import TauCeti.Data.ZMod.TrivialAction
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ContinuousMulEquiv
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Strict
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Torsion
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.TrivialFp
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Acyclic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.IndexTwo
public import TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.ZModTwist

/-!
# Unramified Tate Twist Bockstein Tower, Universal Coefficients, and Cohomological Dimension

For a topological group `G`, a prime `ℓ`, a continuous `ℓ`-adic character `χ : G →ₜ* ℤ_[ℓ]ˣ`,
and an integer Tate weight `i ∈ ℤ`, let `(ℤ/ℓ^m)(i)` denote the finite discrete `G`-module
`ZModTwist (χ ^ i) m` of cardinality `ℓ^m` on which `g ∈ G` acts via `(χ g)^i mod ℓ^m`. The
multiplication-by-`ℓ` inclusion and mod-`ℓ^m` reduction assemble into the Bockstein coefficient
tower
`0 ⟶ (ℤ/ℓ)(i) ⟶ (ℤ/ℓ^{m+1})(i) ⟶ (ℤ/ℓ^m)(i) ⟶ 0`
and, more generally, `0 ⟶ (ℤ/ℓ^a)(i) ⟶ (ℤ/ℓ^{a+b})(i) ⟶ (ℤ/ℓ^b)(i) ⟶ 0`, inducing Bockstein
connecting homomorphisms in both explicit low-degree and all-degree continuous cohomology.

Passing along multiplication-by-`n` exact triangles yields the universal coefficient sandwich
`0 ⟶ M₁ / n M₁ ⟶ M₂ ⟶ M₃[n] ⟶ 0`, specialized to continuous Galois cohomology connecting
`H¹ / ℓ^m`, mod-`ℓ^m` cohomology `H¹(G, (ℤ/ℓ^m)(i))`, and the `ℓ^m`-torsion of `H²` (as well as
`ℓ`-torsion via the single-step Bockstein `δ¹`). On projective towers `(A_m)` of finite abelian
groups, Tychonoff compactness of `∏_m B_m` implies vanishing of the derived inverse limit
`lim¹ = 0`: every levelwise short exact sequence `0 → A_m → B_m → C_m → 0` with finite middle
terms induces a short exact sequence `0 → lim A_m → lim B_m → lim C_m → 0` of projective limits,
and bounded `ℓ`-primary torsion forces `lim_m H²[ℓ^m] = 0`.

Finally, we contrast the Coates–Lichtenbaum odd-prime regime (`ℓ ≠ 2`, `cd_ℓ(G_{F, S_ℓ}) = 2`,
where `H³ = 0` makes `H²(G, (ℤ/ℓ^{a+b})(i)) ↠ H²(G, (ℤ/ℓ^b)(i))` surjective and bounds
`scd_ℓ ≤ 3`) against the dyadic real-archimedean obstruction at `ℓ = 2`: over
`Gal(ℂ/ℝ) ≅ ℤ/2ℤ`, index-two coinduction shifts `H^d(Gal(ℂ/ℝ), ℤ/2ℤ) ≅ H^{d+1}(Gal(ℂ/ℝ), ℤ/2ℤ)`
for all `d ≥ 1`, producing infinite periodic `2`-torsion cohomology `|H^{2k}| = 2` for every
`k ≥ 1` and forcing `cd_2(Gal(ℂ/ℝ)) = ⊤` (hence `cd_2(G) = ⊤` whenever `Gal(ℂ/ℝ)` embeds as an
open or closed retract). Sharpness counterexamples prove necessity of fiber finiteness for
`lim¹ = 0`, oddness `ℓ ≠ 2` for `cd_ℓ ≤ 2`, and compactness for character triviality.

## Main definitions

* `tateCharPow`, `ModPowTateTwist`: the `i`-th power character `χ^i : G →ₜ* ℤ_[ℓ]ˣ` and finite
  discrete Tate twist module `(ℤ/ℓ^m)(i)`.
* `bocksteinStepShortExact`, `bocksteinTowerShortExact`: the coefficient short exact sequences
  `0 → (ℤ/ℓ)(i) → (ℤ/ℓ^{m+1})(i) → (ℤ/ℓ^m)(i) → 0` and `a + b = n` generalizations.
* `explicitBocksteinStep1`, `bocksteinStepDelta`, `bocksteinTowerDelta`: explicit degree-`1`
  and all-degree continuous-cohomology Bockstein connecting homomorphisms.
* `univCoeffCokerEmbed`, `univCoeffTorsionProj`: universal coefficient boundary maps
  `M₁ / n M₁ →+ M₂` and `M₂ →+ M₃[n]`.
* `ProjTower`, `ProjTowerHom`, `ProjLim`, `projLimMap`: projective towers, coherent threads,
  and inverse limit homomorphisms.
* `HasOddPrimeCohomDimTwo`: odd-prime `ℓ ≠ 2` cohomological dimension two predicate.
* `galComplexRealContinuousMulEquiv`: topological isomorphism
  `Gal(ℂ/ℝ) ≃ₜ* Multiplicative (ZMod 2)`.

## Main results

* `bocksteinStep_longExact`, `bocksteinStep_explicitExact_H1`: Bockstein exactness in all degrees.
* `univCoeff_exact_all`: exactness of `0 → M₁ / n M₁ → M₂ → M₃[n] → 0` and `H¹ / ℓ^m` to `H²[ℓ]`.
* `projLimMap_surjective_of_finite`, `projLim_shortExact_of_finite`: Mittag-Leffler `lim¹ = 0`
  exactness on finite Galois cohomology towers.
* `modPowTate_H2_reduce_surjective_of_cd_le_two`, `strictCd_le_three_of_oddPrimeCohomDimTwo`:
  Coates–Lichtenbaum odd-prime `cd_ℓ = 2` consequences.
* `natCard_continuousCohomology_galComplexReal_even`,
  `cohomologicalDimensionAt_two_galComplexReal_eq_top`: infinite periodic `H^{2k}` and
  `cd_2(Gal(ℂ/ℝ)) = ⊤`.
* `not_surjective_projLimMap_int_zmodPow`, `not_cohomologicalDimensionLE_two_galComplexReal`,
  `nontrivial_H1_int_zmod`: drop-one-hypothesis sharpness counterexamples.

## References

* J. Coates and S. Lichtenbaum, *On ℓ-adic zeta functions*, Ann. of Math. (2) 98 (1973),
  498–550.
* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge (2006), Chapter II, §2–§3.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Grundlehren der
  mathematischen Wissenschaften 323, Springer (2008), Chapters II–III and VIII.
* J.-P. Serre, *Galois Cohomology*, Springer Monographs in Mathematics, Springer (1997), Ch. I.
* J. Tate, *Relations between K₂ and Galois cohomology*, Invent. Math. 36 (1976), 257–274.
-/

public noncomputable section

namespace PaperLib.NumberTheory.Iwasawa.KummerEtaleBockstein.UnramifiedTateCoker

open CategoryTheory IsDedekindDomain NumberField QuadraticAlgebra
open TauCeti TauCeti.ContCohomology TauCeti.ContinuousCohomology
open PaperLib.NumberTheory.Iwasawa.KummerEtaleBockstein.GaloisKummerExact
open scoped NumberField

/-! ## Section 1: Mod-ℓ^m Tate Twist Tower and Bockstein Connecting Sequences -/

section BocksteinTower

universe u

/-- Integer-exponent Tate power `χ ^ i : G →ₜ* ℤ_[ℓ]ˣ` of a continuous `ℓ`-adic character
`χ : G →ₜ* ℤ_[ℓ]ˣ`. -/
@[expose]
def tateCharPow {G : Type u} [Group G] [TopologicalSpace G] {ℓ : ℕ} [Fact ℓ.Prime]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) : G →ₜ* ℤ_[ℓ]ˣ where
  toFun g := (χ g) ^ i
  map_one' := by
    rw [map_one, one_zpow]
  map_mul' g h := by
    rw [map_mul, mul_zpow]
  continuous_toFun := (continuous_zpow i).comp χ.continuous

/-- Evaluating `tateCharPow χ i` at `g ∈ G` raises `χ g` to the integer power `i`. -/
@[simp]
theorem tateCharPow_apply {G : Type u} [Group G] [TopologicalSpace G] {ℓ : ℕ} [Fact ℓ.Prime]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) (g : G) :
    tateCharPow χ i g = (χ g) ^ i :=
  rfl

/-- Weight `i = 0` produces the trivial `ℓ`-adic character. -/
theorem tateCharPow_zero {G : Type u} [Group G] [TopologicalSpace G] {ℓ : ℕ} [Fact ℓ.Prime]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (g : G) :
    tateCharPow χ 0 g = 1 :=
  zpow_zero (χ g)

/-- Weight `i = 1` recovers the original character `χ`. -/
@[simp]
theorem tateCharPow_one {G : Type u} [Group G] [TopologicalSpace G] {ℓ : ℕ} [Fact ℓ.Prime]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) :
    tateCharPow χ 1 = χ :=
  ContinuousMonoidHom.ext fun g ↦ zpow_one (χ g)

/-- Addition of Tate weights multiplies the underlying characters pointwise. -/
theorem tateCharPow_add_apply {G : Type u} [Group G] [TopologicalSpace G] {ℓ : ℕ}
    [Fact ℓ.Prime] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i j : ℤ) (g : G) :
    tateCharPow χ (i + j) g = tateCharPow χ i g * tateCharPow χ j g :=
  zpow_add (χ g) i j

/-- Trivial continuous `ℓ`-adic character `1 : G →ₜ* ℤ_[ℓ]ˣ`. -/
@[expose]
def trivialPadicChar (G : Type u) [Group G] [TopologicalSpace G] (ℓ : ℕ) [Fact ℓ.Prime] :
    G →ₜ* ℤ_[ℓ]ˣ where
  toFun _ := 1
  map_one' := rfl
  map_mul' _ _ := (mul_one 1).symm
  continuous_toFun := continuous_const

/-- Finite discrete `G`-module `(ℤ/ℓ^m)(i)` in the universe of `G`, on which `g ∈ G` acts by
`((χ g)^i mod ℓ^m)`. -/
@[expose]
def ModPowTateTwist {G : Type u} [Group G] [TopologicalSpace G] {ℓ : ℕ} [Fact ℓ.Prime]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) (m : ℕ) : Type u :=
  ZModTwist (tateCharPow χ i) m

instance instAddCommGroupModPowTateTwist {G : Type u} [Group G] [TopologicalSpace G]
    {ℓ : ℕ} [Fact ℓ.Prime] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) (m : ℕ) :
    AddCommGroup (ModPowTateTwist χ i m) := by
  delta ModPowTateTwist
  infer_instance

instance instTopologicalSpaceModPowTateTwist {G : Type u} [Group G] [TopologicalSpace G]
    {ℓ : ℕ} [Fact ℓ.Prime] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) (m : ℕ) :
    TopologicalSpace (ModPowTateTwist χ i m) := by
  delta ModPowTateTwist
  infer_instance

instance instDiscreteTopologyModPowTateTwist {G : Type u} [Group G] [TopologicalSpace G]
    {ℓ : ℕ} [Fact ℓ.Prime] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) (m : ℕ) :
    DiscreteTopology (ModPowTateTwist χ i m) := by
  delta ModPowTateTwist
  infer_instance

instance instFiniteModPowTateTwist {G : Type u} [Group G] [TopologicalSpace G]
    {ℓ : ℕ} [Fact ℓ.Prime] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) (m : ℕ) :
    Finite (ModPowTateTwist χ i m) := by
  delta ModPowTateTwist
  infer_instance

instance instDistribMulActionModPowTateTwist {G : Type u} [Group G] [TopologicalSpace G]
    {ℓ : ℕ} [Fact ℓ.Prime] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) (m : ℕ) :
    DistribMulAction G (ModPowTateTwist χ i m) := by
  delta ModPowTateTwist
  infer_instance

instance instContinuousSMulModPowTateTwist {G : Type u} [Group G] [TopologicalSpace G]
    {ℓ : ℕ} [Fact ℓ.Prime] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) (m : ℕ) :
    ContinuousSMul G (ModPowTateTwist χ i m) := by
  delta ModPowTateTwist
  infer_instance

/-- Underlying additive group equivalence `(ℤ/ℓ^m)(i) ≃+ ZMod (ℓ ^ m)`. -/
@[expose]
def modPowTateEquivZMod {G : Type u} [Group G] [TopologicalSpace G] {ℓ : ℕ} [Fact ℓ.Prime]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) (m : ℕ) :
    ModPowTateTwist χ i m ≃+ ZMod (ℓ ^ m) :=
  ZModTwist.equiv (tateCharPow χ i) m

/-- Under `trivialPadicChar G ℓ`, the `G`-action on `(ℤ/ℓ^m)(i)` is trivial at all weights
`i ∈ ℤ` and levels `m : ℕ`. -/
theorem smul_modPowTateTwist_trivialPadicChar (G : Type u) [Group G] [TopologicalSpace G]
    (ℓ : ℕ) [Fact ℓ.Prime] (i : ℤ) (m : ℕ) (g : G)
    (x : ModPowTateTwist (trivialPadicChar G ℓ) i m) :
    g • x = x := by
  delta ModPowTateTwist instDistribMulActionModPowTateTwist at *
  apply ZModTwist.ext
  rw [ZModTwist.val_smul, charScalar_apply, tateCharPow_apply]
  have h1 : trivialPadicChar G ℓ g = 1 := rfl
  rw [h1, one_zpow, Units.val_one, map_one, one_mul]

/-- Cardinality of `(ℤ/ℓ^m)(i)` equals `ℓ ^ m`. -/
theorem natCard_modPowTateTwist {G : Type u} [Group G] [TopologicalSpace G] {ℓ : ℕ}
    [Fact ℓ.Prime] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) (m : ℕ) :
    Nat.card (ModPowTateTwist χ i m) = ℓ ^ m := by
  have : NeZero (ℓ ^ m) := ⟨pow_ne_zero m (Fact.out : ℓ.Prime).ne_zero⟩
  rw [Nat.card_congr (modPowTateEquivZMod χ i m).toEquiv, Nat.card_eq_fintype_card]
  exact ZMod.card (ℓ ^ m)

/-- Every level `(ℤ/ℓ^m)(i)` is an `ℓ`-primary torsion abelian group (`IsAddPGroup ℓ`). -/
theorem isAddPGroup_modPowTateTwist {G : Type u} [Group G] [TopologicalSpace G] {ℓ : ℕ}
    [Fact ℓ.Prime] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) (m : ℕ) :
    IsAddPGroup ℓ (ModPowTateTwist χ i m) :=
  ZModTwist.isAddPGroup (tateCharPow χ i) m

/-- Equivariant level reduction `(ℤ/ℓ^k)(i) →+[G] (ℤ/ℓ^m)(i)` for `m ≤ k`. -/
@[expose]
def modPowTateReduce {G : Type u} [Group G] [TopologicalSpace G] {ℓ : ℕ} [Fact ℓ.Prime]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) {m k : ℕ} (hmk : m ≤ k) :
    ModPowTateTwist χ i k →+[G] ModPowTateTwist χ i m :=
  ZModTwist.reduce (tateCharPow χ i) hmk

/-- Equivariant multiplication by `ℓ^b`, `(ℤ/ℓ^a)(i) →+[G] (ℤ/ℓ^n)(i)` for `a + b = n`. -/
@[expose]
def modPowTateMulPow {G : Type u} [Group G] [TopologicalSpace G] {ℓ : ℕ} [Fact ℓ.Prime]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) {a b n : ℕ} (hab : a + b = n) :
    ModPowTateTwist χ i a →+[G] ModPowTateTwist χ i n :=
  ZModTwist.mulPow (tateCharPow χ i) hab

/-- Surjectivity of `modPowTateReduce` and injectivity of `modPowTateMulPow`. -/
theorem modPowTate_reduce_surjective_and_mulPow_injective {G : Type u} [Group G]
    [TopologicalSpace G] {ℓ : ℕ} [Fact ℓ.Prime] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ)
    {a b n : ℕ} (hab : a + b = n) :
    Function.Surjective (modPowTateReduce χ i (Nat.le.intro ((Nat.add_comm b a).trans hab))) ∧
      Function.Injective (modPowTateMulPow χ i hab) :=
  ⟨ZModTwist.reduce_surjective (tateCharPow χ i) _,
    ZModTwist.mulPow_injective (tateCharPow χ i) hab⟩

/-- **Single-step Bockstein coefficient short exact sequence**:
`0 ⟶ (ℤ/ℓ)(i) ⟶ (ℤ/ℓ^{m+1})(i) ⟶ (ℤ/ℓ^m)(i) ⟶ 0` as a `DiscreteShortExact` of `G`-modules,
with multiplication by `ℓ^m` on the left and mod-`ℓ^m` reduction on the right. -/
@[expose]
def bocksteinStepShortExact {G : Type u} [Group G] [TopologicalSpace G] {ℓ : ℕ}
    [Fact ℓ.Prime] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) (m : ℕ) :
    DiscreteShortExact G (ModPowTateTwist χ i 1) (ModPowTateTwist χ i (m + 1))
      (ModPowTateTwist χ i m) :=
  ZModTwist.shortExact (tateCharPow χ i) (Nat.add_comm 1 m)

/-- **General multi-step Bockstein coefficient short exact sequence**:
`0 ⟶ (ℤ/ℓ^a)(i) ⟶ (ℤ/ℓ^n)(i) ⟶ (ℤ/ℓ^b)(i) ⟶ 0` for `a + b = n`. -/
@[expose]
def bocksteinTowerShortExact {G : Type u} [Group G] [TopologicalSpace G] {ℓ : ℕ}
    [Fact ℓ.Prime] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) {a b n : ℕ} (hab : a + b = n) :
    DiscreteShortExact G (ModPowTateTwist χ i a) (ModPowTateTwist χ i n)
      (ModPowTateTwist χ i b) :=
  ZModTwist.shortExact (tateCharPow χ i) hab

/-- Explicit degree-`1` Bockstein connecting homomorphism
`δ¹ : H¹(G, (ℤ/ℓ^m)(i)) →+ H²(G, (ℤ/ℓ)(i))` over any topological group with continuous
multiplication. -/
@[expose]
def explicitBocksteinStep1 {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]
    {ℓ : ℕ} [Fact ℓ.Prime] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) (m : ℕ) :
    H1 G (ModPowTateTwist χ i m) →+ H2 G (ModPowTateTwist χ i 1) :=
  (bocksteinStepShortExact χ i m).explicitDelta1

/-- Exactness of the explicit low-degree Bockstein sequence at `H¹(G, (ℤ/ℓ^m)(i))`: a class
in `H¹(G, (ℤ/ℓ^m)(i))` lifts to `H¹(G, (ℤ/ℓ^{m+1})(i))` if and only if its Bockstein image
in `H²(G, (ℤ/ℓ)(i))` vanishes. -/
theorem explicitBocksteinStep1_eq_zero_iff {G : Type u} [Group G] [TopologicalSpace G]
    [ContinuousMul G] {ℓ : ℕ} [Fact ℓ.Prime] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) (m : ℕ)
    (x : H1 G (ModPowTateTwist χ i m)) :
    explicitBocksteinStep1 χ i m x = 0 ↔
      x ∈ (explicitCoeff1 G (ModPowTateTwist χ i (m + 1))
        (bocksteinStepShortExact χ i m).projDistribMulActionHom
          continuous_of_discreteTopology).range := by
  rw [explicitBocksteinStep1, ← AddMonoidHom.mem_ker,
    ← (bocksteinStepShortExact χ i m).explicitLongExact_H1C]

/-- Exactness at `H²(G, (ℤ/ℓ)(i))` in the explicit Bockstein sequence: the image of
`explicitBocksteinStep1` equals the kernel of multiplication by `ℓ^m` into
`H²(G, (ℤ/ℓ^{m+1})(i))`. -/
theorem range_explicitBocksteinStep1_eq_ker {G : Type u} [Group G] [TopologicalSpace G]
    [ContinuousMul G] {ℓ : ℕ} [Fact ℓ.Prime] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) (m : ℕ) :
    (explicitBocksteinStep1 χ i m).range =
      (explicitCoeff2 G (ModPowTateTwist χ i 1)
        (bocksteinStepShortExact χ i m).inclDistribMulActionHom
          continuous_of_discreteTopology).ker :=
  (bocksteinStepShortExact χ i m).explicitLongExact_H2A

/-- All-degree canonical continuous cohomology Bockstein connecting morphism
`δ^d : H^d(G, (ℤ/ℓ^m)(i)) ⟶ H^{d+1}(G, (ℤ/ℓ)(i))` over a compact topological group `G`. -/
@[expose]
def bocksteinStepDelta {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {ℓ : ℕ} [Fact ℓ.Prime] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) (m d : ℕ) :
    continuousCohomology d (ofDiscreteModule ℤ G (ModPowTateTwist χ i m)) ⟶
      continuousCohomology (d + 1) (ofDiscreteModule ℤ G (ModPowTateTwist χ i 1)) :=
  (bocksteinStepShortExact χ i m).delta d

/-- All-degree multi-step Bockstein connecting morphism
`δ^d : H^d(G, (ℤ/ℓ^b)(i)) ⟶ H^{d+1}(G, (ℤ/ℓ^a)(i))` for `a + b = n`. -/
@[expose]
def bocksteinTowerDelta {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {ℓ : ℕ} [Fact ℓ.Prime] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) {a b n : ℕ}
    (hab : a + b = n) (d : ℕ) :
    continuousCohomology d (ofDiscreteModule ℤ G (ModPowTateTwist χ i b)) ⟶
      continuousCohomology (d + 1) (ofDiscreteModule ℤ G (ModPowTateTwist χ i a)) :=
  (bocksteinTowerShortExact χ i hab).delta d

/-- Exactness of the all-degree Bockstein tower at `H^d(G, (ℤ/ℓ^m)(i))` and
`H^{d+1}(G, (ℤ/ℓ)(i))`. -/
theorem bocksteinStep_longExact {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {ℓ : ℕ} [Fact ℓ.Prime]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) (m d : ℕ) :
    (∀ z : continuousCohomology d (ofDiscreteModule ℤ G (ModPowTateTwist χ i m)),
      bocksteinStepDelta χ i m d z = 0 ↔
        ∃ y : continuousCohomology d (ofDiscreteModule ℤ G (ModPowTateTwist χ i (m + 1))),
          coeffMap (ofDiscreteModuleMap (bocksteinStepShortExact χ i m).proj.toIntLinearMap
            (bocksteinStepShortExact χ i m).proj_equivariant) d y = z) ∧
    (∀ w : continuousCohomology (d + 1) (ofDiscreteModule ℤ G (ModPowTateTwist χ i 1)),
      coeffMap (ofDiscreteModuleMap (bocksteinStepShortExact χ i m).incl.toIntLinearMap
        (bocksteinStepShortExact χ i m).incl_equivariant) (d + 1) w = 0 ↔
        ∃ z : continuousCohomology d (ofDiscreteModule ℤ G (ModPowTateTwist χ i m)),
          bocksteinStepDelta χ i m d z = w) :=
  ⟨(bocksteinStepShortExact χ i m).longExact_exact₃ d,
    (bocksteinStepShortExact χ i m).longExact_exact₁ d⟩

/-- Exactness of the multi-step Bockstein connecting morphism `bocksteinTowerDelta` for
`a + b = n` in every degree `d : ℕ`. -/
theorem bocksteinTower_longExact {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {ℓ : ℕ} [Fact ℓ.Prime]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) {a b n : ℕ} (hab : a + b = n) (d : ℕ)
    (z : continuousCohomology d (ofDiscreteModule ℤ G (ModPowTateTwist χ i b))) :
    bocksteinTowerDelta χ i hab d z = 0 ↔
      ∃ y : continuousCohomology d (ofDiscreteModule ℤ G (ModPowTateTwist χ i n)),
        coeffMap (ofDiscreteModuleMap (bocksteinTowerShortExact χ i hab).proj.toIntLinearMap
          (bocksteinTowerShortExact χ i hab).proj_equivariant) d y = z :=
  (bocksteinTowerShortExact χ i hab).longExact_exact₃ d z

end BocksteinTower

/-! ## Section 2: Universal Coefficient Exactness and Mittag-Leffler lim¹ = 0 on Finite Towers -/

section UniversalCoefficientsAndProjLim

/-- Left universal coefficient embedding `(M₁ ⧸ n M₁) →+ M₂` induced by an additive homomorphism
`f : M₁ →+ M₂` whose kernel contains `n • M₁`. -/
@[expose]
def univCoeffCokerEmbed {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] (n : ℕ)
    (f : M₁ →+ M₂) (hkill : ∀ x : M₁, f (n • x) = 0) :
    (M₁ ⧸ (nsmulAddMonoidHom n : M₁ →+ M₁).range) →+ M₂ :=
  QuotientAddGroup.lift (nsmulAddMonoidHom n : M₁ →+ M₁).range f (by
    rintro _ ⟨x, rfl⟩
    exact hkill x)

/-- Right universal coefficient projection `M₂ →+ M₃[n]` induced by an additive homomorphism
`g : M₂ →+ M₃` whose image is annihilated by `n`. -/
@[expose]
def univCoeffTorsionProj {M₂ M₃ : Type*} [AddCommGroup M₂] [AddCommGroup M₃] (n : ℕ)
    (g : M₂ →+ M₃) (htors : ∀ y : M₂, n • g y = 0) :
    M₂ →+ (nsmulAddMonoidHom n : M₃ →+ M₃).ker where
  toFun y := ⟨g y, htors y⟩
  map_zero' := Subtype.ext (map_zero g)
  map_add' y₁ y₂ := Subtype.ext (map_add g y₁ y₂)

/-- **Universal Coefficient Sandwich Exactness**: given exactness of
`M₁ --(n • ·)--> M₁ --f--> M₂ --g--> M₃ --(n • ·)--> M₃`, the induced sequence
`0 ⟶ M₁ ⧸ n M₁ ⟶ M₂ ⟶ M₃[n] ⟶ 0` is short exact at all three nodes. -/
theorem univCoeff_exact_all {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    [AddCommGroup M₃] (n : ℕ) (f : M₁ →+ M₂) (g : M₂ →+ M₃)
    (hex₁ : ∀ x : M₁, f x = 0 ↔ ∃ x₀ : M₁, n • x₀ = x)
    (hex₂ : Function.Exact f g)
    (hex₃ : ∀ z : M₃, n • z = 0 ↔ ∃ y : M₂, g y = z) :
    Function.Injective (univCoeffCokerEmbed n f (fun x ↦ (hex₁ (n • x)).mpr ⟨x, rfl⟩)) ∧
      Function.Exact (univCoeffCokerEmbed n f (fun x ↦ (hex₁ (n • x)).mpr ⟨x, rfl⟩))
        (univCoeffTorsionProj n g (fun y ↦ (hex₃ (g y)).mpr ⟨y, rfl⟩)) ∧
      Function.Surjective (univCoeffTorsionProj n g (fun y ↦ (hex₃ (g y)).mpr ⟨y, rfl⟩)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro q hq
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      obtain ⟨x₀, rfl⟩ := (hex₁ x).mp hq
      exact (QuotientAddGroup.eq_zero_iff (n • x₀)).mpr ⟨x₀, rfl⟩
  · intro y
    constructor
    · intro hy
      have hgy : g y = 0 := congrArg Subtype.val hy
      obtain ⟨x, rfl⟩ := (hex₂ y).mp hgy
      exact ⟨QuotientAddGroup.mk x, rfl⟩
    · rintro ⟨q, rfl⟩
      induction q using QuotientAddGroup.induction_on with
      | H x =>
        apply Subtype.ext
        exact (hex₂ (f x)).mpr ⟨x, rfl⟩
  · rintro ⟨z, hz⟩
    obtain ⟨y, rfl⟩ := (hex₃ z).mp hz
    exact ⟨y, rfl⟩

/-- Cardinality factorization for the Universal Coefficient Sandwich:
`|M₂| = |M₁ ⧸ n M₁| · |M₃[n]|`. -/
theorem univCoeff_natCard_eq {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    [AddCommGroup M₃] (n : ℕ) (f : M₁ →+ M₂) (g : M₂ →+ M₃)
    (hex₁ : ∀ x : M₁, f x = 0 ↔ ∃ x₀ : M₁, n • x₀ = x)
    (hex₂ : Function.Exact f g)
    (hex₃ : ∀ z : M₃, n • z = 0 ↔ ∃ y : M₂, g y = z) :
    Nat.card M₂ =
      Nat.card (M₁ ⧸ (nsmulAddMonoidHom n : M₁ →+ M₁).range) *
        Nat.card (nsmulAddMonoidHom n : M₃ →+ M₃).ker := by
  obtain ⟨hinj, hex, hsurj⟩ := univCoeff_exact_all n f g hex₁ hex₂ hex₃
  let ι := univCoeffCokerEmbed n f (fun x ↦ (hex₁ (n • x)).mpr ⟨x, rfl⟩)
  let π := univCoeffTorsionProj n g (fun y ↦ (hex₃ (g y)).mpr ⟨y, rfl⟩)
  have hker : π.ker = ι.range := by
    ext y
    exact hex y
  have e₁ : (M₁ ⧸ (nsmulAddMonoidHom n : M₁ →+ M₁).range) ≃ ι.range :=
    Equiv.ofInjective ι hinj
  have e₂ : (M₂ ⧸ π.ker) ≃+ (nsmulAddMonoidHom n : M₃ →+ M₃).ker :=
    QuotientAddGroup.quotientKerEquivOfSurjective π hsurj
  rw [← AddSubgroup.card_mul_index π.ker, AddSubgroup.index_eq_card,
    Nat.card_congr e₂.toEquiv, hker, ← Nat.card_congr e₁]

/-- **Bockstein Universal Coefficient Exactness on Continuous Cohomology**: for any compact
group `G`, continuous `ℓ`-adic character `χ`, weight `i`, and level `m`, the reduction map
`H¹(G, (ℤ/ℓ^{m+1})(i)) → H¹(G, (ℤ/ℓ^m)(i))` and connecting map `δ¹` fit into a short exact
sequence
`0 ⟶ H¹(G, (ℤ/ℓ^{m+1})(i)) ⧸ im(×ℓ^m) ⟶ H¹(G, (ℤ/ℓ^m)(i)) ⟶ ker(×ℓ^m on H²(G, (ℤ/ℓ)(i))) ⟶ 0`. -/
theorem bocksteinStep_H1_coker_H2_torsion_exact {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {ℓ : ℕ} [Fact ℓ.Prime]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) (m : ℕ) :
    let S := bocksteinStepShortExact χ i m
    let iMap := (coeffMap (ofDiscreteModuleMap S.incl.toIntLinearMap
      S.incl_equivariant) 1).hom.toLinearMap.toAddMonoidHom
    let pMap := (coeffMap (ofDiscreteModuleMap S.proj.toIntLinearMap
      S.proj_equivariant) 1).hom.toLinearMap.toAddMonoidHom
    let dMap := (bocksteinStepDelta χ i m 1).hom.toLinearMap.toAddMonoidHom
    let i2Map := (coeffMap (ofDiscreteModuleMap S.incl.toIntLinearMap
      S.incl_equivariant) 2).hom.toLinearMap.toAddMonoidHom
    Function.Exact iMap pMap ∧ Function.Exact pMap dMap ∧ Function.Exact dMap i2Map := by
  refine ⟨?_, ?_, ?_⟩
  · intro y
    exact (bocksteinStepShortExact χ i m).longExact_exact₂ 1 y
  · intro z
    exact (bocksteinStep_longExact χ i m 1).1 z
  · intro w
    exact (bocksteinStep_longExact χ i m 1).2 w

/-- Inverse system (projective tower) of additive groups indexed by `ℕ`, specified purely by
its transition homomorphisms `A (m + 1) →+ A m`. -/
structure ProjTower (A : ℕ → Type*) [∀ m, AddCommGroup (A m)] : Type _ where
  /-- Single-step transition homomorphism `A (m + 1) →+ A m`. -/
  transition (m : ℕ) : A (m + 1) →+ A m

/-- Multi-step transition homomorphism `A k →+ A m` for `m ≤ k` in a `ProjTower`. -/
@[expose]
def ProjTower.transitionLe {A : ℕ → Type*} [∀ m, AddCommGroup (A m)] (T : ProjTower A) :
    ∀ {m k : ℕ}, m ≤ k → (A k →+ A m)
  | m, 0, h => by
      obtain rfl : m = 0 := Nat.le_zero.mp h
      exact AddMonoidHom.id (A 0)
  | m, k + 1, h =>
      if hmk : m = k + 1 then
        hmk ▸ AddMonoidHom.id (A (k + 1))
      else
        (T.transitionLe (Nat.le_of_lt_succ (lt_of_le_of_ne h hmk))).comp (T.transition k)

/-- At `m = k`, `T.transitionLe` is the identity homomorphism. -/
@[simp]
theorem ProjTower.transitionLe_refl {A : ℕ → Type*} [∀ m, AddCommGroup (A m)]
    (T : ProjTower A) (m : ℕ) (x : A m) :
    T.transitionLe (le_refl m) x = x := by
  cases m with
  | zero => rfl
  | succ k => simp [ProjTower.transitionLe]

/-- Step recursion for `T.transitionLe` when `m ≤ k`: reducing from `k + 1` to `m` applies
`T.transition k` followed by `T.transitionLe` from `k` to `m`. -/
theorem ProjTower.transitionLe_step {A : ℕ → Type*} [∀ m, AddCommGroup (A m)]
    (T : ProjTower A) {m k : ℕ} (h : m ≤ k) (x : A (k + 1)) :
    T.transitionLe (Nat.le_succ_of_le h) x = T.transitionLe h (T.transition k x) := by
  have hne : m ≠ k + 1 := by omega
  simp only [ProjTower.transitionLe, hne, ↓reduceDIte, AddMonoidHom.comp_apply]

/-- Applying `T.transition m` after `T.transitionLe` from `k` to `m + 1` equals
`T.transitionLe` from `k` to `m`. -/
theorem ProjTower.transition_transitionLe {A : ℕ → Type*} [∀ m, AddCommGroup (A m)]
    (T : ProjTower A) {m k : ℕ} (h : m + 1 ≤ k) (x : A k) :
    T.transition m (T.transitionLe h x) = T.transitionLe (Nat.le_of_succ_le h) x := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le h with h_eq | hlt
    · cases h_eq
      rw [T.transitionLe_refl, T.transitionLe_step (le_refl m), T.transitionLe_refl]
    · have hk : m + 1 ≤ k := Nat.lt_succ_iff.mp hlt
      rw [T.transitionLe_step hk, T.transitionLe_step (Nat.le_of_succ_le hk), ih hk]

/-- Projective limit `lim_m A_m` of a `ProjTower`, realized as the additive subgroup of
coherent threads inside `∀ m : ℕ, A m`. -/
@[expose]
def ProjLim {A : ℕ → Type*} [∀ m, AddCommGroup (A m)] (T : ProjTower A) :
    AddSubgroup (∀ m : ℕ, A m) where
  carrier := {x | ∀ m : ℕ, T.transition m (x (m + 1)) = x m}
  zero_mem' m := _root_.map_zero (T.transition m)
  add_mem' hx hy m := (_root_.map_add (T.transition m) _ _).trans (congrArg₂ (· + ·) (hx m) (hy m))
  neg_mem' hx m := (_root_.map_neg (T.transition m) _).trans (congrArg Neg.neg (hx m))

/-- Coherent threads respect multi-step transitions `T.transitionLe h (x k) = x m` for all
`m ≤ k`. -/
theorem ProjLim.transitionLe_eq {A : ℕ → Type*} [∀ m, AddCommGroup (A m)]
    (T : ProjTower A) (x : ProjLim T) {m k : ℕ} (h : m ≤ k) :
    T.transitionLe h (x.1 k) = x.1 m := by
  induction k with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp h
    exact T.transitionLe_refl 0 (x.1 0)
  | succ k ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact T.transitionLe_refl (k + 1) (x.1 (k + 1))
    · have hle : m ≤ k := Nat.lt_succ_iff.mp hlt
      rw [T.transitionLe_step hle, x.2 k, ih hle]

/-- Canonical evaluation projection `ProjLim T →+ A m` at level `m`. -/
@[expose]
def projLimEval {A : ℕ → Type*} [∀ m, AddCommGroup (A m)] (T : ProjTower A) (m : ℕ) :
    ProjLim T →+ A m where
  toFun x := x.1 m
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Evaluation projections `projLimEval T` commute with `T.transition m`. -/
@[simp]
theorem projLimEval_transition {A : ℕ → Type*} [∀ m, AddCommGroup (A m)]
    (T : ProjTower A) (m : ℕ) (x : ProjLim T) :
    T.transition m (projLimEval T (m + 1) x) = projLimEval T m x :=
  x.2 m

/-- Levelwise family of homomorphisms between two `ℕ`-indexed towers. -/
structure ProjTowerHom {A B : ℕ → Type*} [∀ m, AddCommGroup (A m)] [∀ m, AddCommGroup (B m)]
    (T₁ : ProjTower A) (T₂ : ProjTower B) : Type _ where
  /-- Homomorphism `A m →+ B m` at level `m`. -/
  levelMap (m : ℕ) : A m →+ B m

/-- Compatibility predicate stating that a `ProjTowerHom` commutes with tower transitions. -/
@[expose]
def IsCompatibleTowerHom {A B : ℕ → Type*} [∀ m, AddCommGroup (A m)] [∀ m, AddCommGroup (B m)]
    {T₁ : ProjTower A} {T₂ : ProjTower B} (f : ProjTowerHom T₁ T₂) : Prop :=
  ∀ (m : ℕ) (x : A (m + 1)),
    f.levelMap m (T₁.transition m x) = T₂.transition m (f.levelMap (m + 1) x)

/-- Compatible tower homomorphisms commute with all multi-step transitions `transitionLe`. -/
theorem IsCompatibleTowerHom.map_transitionLe {A B : ℕ → Type*} [∀ m, AddCommGroup (A m)]
    [∀ m, AddCommGroup (B m)] {T₁ : ProjTower A} {T₂ : ProjTower B}
    {f : ProjTowerHom T₁ T₂} (hf : IsCompatibleTowerHom f) {m k : ℕ} (h : m ≤ k) (x : A k) :
    f.levelMap m (T₁.transitionLe h x) = T₂.transitionLe h (f.levelMap k x) := by
  induction k with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp h
    simp only [ProjTower.transitionLe_refl]
  | succ k ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · simp only [ProjTower.transitionLe_refl]
    · have hle : m ≤ k := Nat.lt_succ_iff.mp hlt
      rw [T₁.transitionLe_step hle, T₂.transitionLe_step hle, ih hle, hf k x]

/-- Induced homomorphism `ProjLim T₁ →+ ProjLim T₂` on projective limits for a compatible
tower morphism. -/
@[expose]
def projLimMap {A B : ℕ → Type*} [∀ m, AddCommGroup (A m)] [∀ m, AddCommGroup (B m)]
    {T₁ : ProjTower A} {T₂ : ProjTower B} (f : ProjTowerHom T₁ T₂)
    (hf : IsCompatibleTowerHom f) :
    ProjLim T₁ →+ ProjLim T₂ where
  toFun x := ⟨fun m ↦ f.levelMap m (x.1 m), fun m ↦ by
    rw [← hf m (x.1 (m + 1)), x.2 m]⟩
  map_zero' := Subtype.ext (funext fun m ↦ map_zero (f.levelMap m))
  map_add' x y := Subtype.ext (funext fun m ↦ map_add (f.levelMap m) (x.1 m) (y.1 m))

/-- Left exactness of `ProjLim`: levelwise injective and exact tower morphisms induce injective
and middle-exact maps on `ProjLim` without any finiteness hypothesis. -/
theorem projLim_leftExact {A B C : ℕ → Type*} [∀ m, AddCommGroup (A m)]
    [∀ m, AddCommGroup (B m)] [∀ m, AddCommGroup (C m)]
    {T₁ : ProjTower A} {T₂ : ProjTower B} {T₃ : ProjTower C}
    (i : ProjTowerHom T₁ T₂) (hi : IsCompatibleTowerHom i)
    (p : ProjTowerHom T₂ T₃) (hp : IsCompatibleTowerHom p)
    (hinj : ∀ m, Function.Injective (i.levelMap m))
    (hex : ∀ m, Function.Exact (i.levelMap m) (p.levelMap m)) :
    Function.Injective (projLimMap i hi) ∧
      Function.Exact (projLimMap i hi) (projLimMap p hp) := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    apply Subtype.ext
    funext m
    exact hinj m (congrFun (congrArg Subtype.val hxy) m)
  · intro b
    constructor
    · intro hb
      have hpb : ∀ m, p.levelMap m (b.1 m) = 0 := fun m ↦
        congrFun (congrArg Subtype.val hb) m
      let aFun : ∀ m : ℕ, A m := fun m ↦ Classical.choose ((hex m (b.1 m)).mp (hpb m))
      have ha_spec : ∀ m : ℕ, i.levelMap m (aFun m) = b.1 m := fun m ↦
        Classical.choose_spec ((hex m (b.1 m)).mp (hpb m))
      have ha_coh : ∀ m : ℕ, T₁.transition m (aFun (m + 1)) = aFun m := by
        intro m
        apply hinj m
        rw [hi m (aFun (m + 1)), ha_spec (m + 1), b.2 m, ha_spec m]
      exact ⟨⟨aFun, ha_coh⟩, Subtype.ext (funext ha_spec)⟩
    · rintro ⟨a, rfl⟩
      apply Subtype.ext
      funext m
      exact (hex m (i.levelMap m (a.1 m))).mpr ⟨a.1 m, rfl⟩

/-- **Mittag-Leffler Vanishing (`lim¹ = 0`) on Finite Towers**: if `p : T₂ → T₃` is a
compatible levelwise surjective morphism of projective towers and every `B m` is finite, then
`projLimMap p hp : ProjLim T₂ →+ ProjLim T₃` is SURJECTIVE. -/
theorem projLimMap_surjective_of_finite {B C : ℕ → Type*} [∀ m, AddCommGroup (B m)]
    [∀ m, AddCommGroup (C m)] [∀ m, Finite (B m)]
    {T₂ : ProjTower B} {T₃ : ProjTower C}
    (p : ProjTowerHom T₂ T₃) (hp : IsCompatibleTowerHom p)
    (hsurj : ∀ m, Function.Surjective (p.levelMap m)) :
    Function.Surjective (projLimMap p hp) := by
  classical
  intro c
  let tB : ∀ m, TopologicalSpace (B m) := fun _ ↦ ⊥
  let dB : ∀ m, DiscreteTopology (B m) := fun _ ↦ ⟨rfl⟩
  let tC : ∀ m, TopologicalSpace (C m) := fun _ ↦ ⊥
  let dC : ∀ m, DiscreteTopology (C m) := fun _ ↦ ⟨rfl⟩
  let X := ∀ m : ℕ, B m
  have : CompactSpace X := Pi.compactSpace
  let F : ℕ → Set X := fun k ↦
    ({b : X | ∀ m : ℕ, m < k → T₂.transition m (b (m + 1)) = b m}) ∩
      ({b : X | ∀ m : ℕ, m ≤ k → p.levelMap m (b m) = c.1 m})
  have hanti : ∀ k : ℕ, F (k + 1) ⊆ F k := by
    intro k b hb
    exact ⟨fun m hm ↦ hb.1 m (Nat.lt_succ_of_lt hm),
      fun m hm ↦ hb.2 m (Nat.le_succ_of_le hm)⟩
  have hne : ∀ k : ℕ, (F k).Nonempty := by
    intro k
    obtain ⟨bk, hbk⟩ := hsurj k (c.1 k)
    let b : X := fun m ↦ if h : m ≤ k then T₂.transitionLe h bk else 0
    refine ⟨b, ?_, ?_⟩
    · intro m hm
      have hmk1 : m + 1 ≤ k := hm
      have hmk : m ≤ k := Nat.le_of_lt hm
      simp only [b, hmk1, hmk, ↓reduceDIte]
      exact T₂.transition_transitionLe hmk1 bk
    · intro m hm
      simp only [b, hm, ↓reduceDIte]
      rw [IsCompatibleTowerHom.map_transitionLe hp hm bk, hbk, ProjLim.transitionLe_eq T₃ c hm]
  have hclosed : ∀ k : ℕ, IsClosed (F k) := by
    intro k
    refine IsClosed.inter ?_ ?_
    · rw [Set.ofPred_forall]
      refine isClosed_iInter fun m ↦ ?_
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun _ ↦ ?_
      exact isClosed_eq
        (continuous_of_discreteTopology.comp (continuous_apply (m + 1)))
        (continuous_apply m)
    · rw [Set.ofPred_forall]
      refine isClosed_iInter fun m ↦ ?_
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun _ ↦ ?_
      exact isClosed_eq
        (continuous_of_discreteTopology.comp (continuous_apply m))
        continuous_const
  have hcomp0 : IsCompact (F 0) := (hclosed 0).isCompact
  obtain ⟨b, hb⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    F hanti hne hcomp0 hclosed
  have hb_coh : ∀ m : ℕ, T₂.transition m (b (m + 1)) = b m := by
    intro m
    exact (Set.mem_iInter.mp hb (m + 1)).1 m (Nat.lt_succ_self m)
  have hb_map : ∀ m : ℕ, p.levelMap m (b m) = c.1 m := by
    intro m
    exact (Set.mem_iInter.mp hb m).2 m (le_refl m)
  exact ⟨⟨b, hb_coh⟩, Subtype.ext (funext hb_map)⟩

/-- **Full Short Exactness of `ProjLim` on Finite Towers (`lim¹ = 0`)**: a compatible short
exact sequence `0 → A_m → B_m → C_m → 0` with `B_m` finite induces a short exact sequence
`0 ⟶ ProjLim T₁ ⟶ ProjLim T₂ ⟶ ProjLim T₃ ⟶ 0`. -/
theorem projLim_shortExact_of_finite {A B C : ℕ → Type*} [∀ m, AddCommGroup (A m)]
    [∀ m, AddCommGroup (B m)] [∀ m, AddCommGroup (C m)] [∀ m, Finite (B m)]
    {T₁ : ProjTower A} {T₂ : ProjTower B} {T₃ : ProjTower C}
    (i : ProjTowerHom T₁ T₂) (hi : IsCompatibleTowerHom i)
    (p : ProjTowerHom T₂ T₃) (hp : IsCompatibleTowerHom p)
    (hinj : ∀ m, Function.Injective (i.levelMap m))
    (hex : ∀ m, Function.Exact (i.levelMap m) (p.levelMap m))
    (hsurj : ∀ m, Function.Surjective (p.levelMap m)) :
    Function.Injective (projLimMap i hi) ∧
      Function.Exact (projLimMap i hi) (projLimMap p hp) ∧
      Function.Surjective (projLimMap p hp) :=
  let ⟨h1, h2⟩ := projLim_leftExact i hi p hp hinj hex
  ⟨h1, h2, projLimMap_surjective_of_finite p hp hsurj⟩

/-- Torsion Tate-module vanishing: for any abelian group `M` whose `ℓ`-primary torsion has
bounded exponent `ℓ ^ m₀`, the projective limit `lim_m M[ℓ^m]` along multiplication by `ℓ` is
trivial (`Subsingleton`). -/
@[expose]
def torsionPowTower (M : Type*) [AddCommGroup M] (ℓ : ℕ) :
    ProjTower (fun m ↦ (nsmulAddMonoidHom (ℓ ^ m) : M →+ M).ker) where
  transition m :=
    { toFun := fun x ↦ ⟨ℓ • x.1, by
        change (ℓ ^ m) • (ℓ • x.1) = 0
        rw [← mul_nsmul', ← pow_succ]
        exact x.2⟩
      map_zero' := Subtype.ext (smul_zero ℓ)
      map_add' := fun x y ↦ Subtype.ext (smul_add ℓ x.1 y.1) }

/-- Bounded `ℓ`-primary exponent `ℓ ^ m₀ • x = 0` on torsion kills
`ProjLim (torsionPowTower M ℓ)`. -/
theorem subsingleton_projLim_torsionPowTower_of_bounded_exponent (M : Type*) [AddCommGroup M]
    (ℓ : ℕ) {m₀ : ℕ} (hbdd : ∀ (m : ℕ) (x : M), (ℓ ^ m) • x = 0 → (ℓ ^ m₀) • x = 0) :
    Subsingleton (ProjLim (torsionPowTower M ℓ)) := by
  have hzero : ∀ t : ProjLim (torsionPowTower M ℓ), t = 0 := by
    intro t
    apply Subtype.ext
    funext m
    apply Subtype.ext
    have hstep : ∀ k : ℕ, (t.1 m).1 = (ℓ ^ k) • (t.1 (m + k)).1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have ht := congrArg Subtype.val (t.2 (m + k))
        change ℓ • (t.1 (m + k + 1)).1 = (t.1 (m + k)).1 at ht
        rw [ih, ← ht, ← mul_nsmul', ← pow_succ]
        rfl
    rw [hstep m₀]
    exact hbdd (m + m₀) (t.1 (m + m₀)).1 (t.1 (m + m₀)).2
  exact ⟨fun x y ↦ (hzero x).trans (hzero y).symm⟩

/-- Projective tower of mod-`ℓ^m` `S_ℓ`-unit quotients `𝓞_{F, S_ℓ}ˣ / (𝓞_{F, S_ℓ}ˣ)^{ℓ^m}`
constructed from Module 1 (`GaloisKummerExact`). -/
@[expose]
def sEllUnitModPowTower (F : Type*) [Field F] [NumberField F] (ℓ : ℕ) :
    ProjTower (fun m ↦ sEllUnitModPow F ℓ m) where
  transition m := sUnitModPowReduce (primesAboveSet (𝓞 F) ℓ) F (pow_dvd_pow ℓ (Nat.le_succ m))

/-- Every transition in `sEllUnitModPowTower F ℓ` is surjective, and for `ℓ ≠ 0` every level
is finite. -/
theorem sEllUnitModPowTower_transition_surjective_and_finite (F : Type*) [Field F]
    [NumberField F] (ℓ : ℕ) [NeZero ℓ] (m : ℕ) :
    Function.Surjective ((sEllUnitModPowTower F ℓ).transition m) ∧
      Finite (sEllUnitModPow F ℓ m) := by
  refine ⟨sUnitModPowReduce_surjective (primesAboveSet (𝓞 F) ℓ) F
    (pow_dvd_pow ℓ (Nat.le_succ m)), ?_⟩
  have : NeZero (ℓ ^ m) := ⟨pow_ne_zero m (NeZero.ne ℓ)⟩
  have hcard := natCard_sEllUnitModPow_eq F ℓ m
  have hpos : 0 < Nat.card (rootsOfUnity (ℓ ^ m) F) := Nat.card_pos
  have hpow : 0 < (ℓ ^ m) ^ dirichletSEllUnitRank F ℓ :=
    pow_pos (pow_pos (Nat.pos_of_ne_zero (NeZero.ne ℓ)) m) _
  refine Nat.finite_of_card_ne_zero ?_
  rw [hcard]
  positivity

end UniversalCoefficientsAndProjLim

/-! ## Section 3: Coates–Lichtenbaum Odd-Prime Cohomological Dimension (ℓ ≠ 2) -/

section CoatesLichtenbaumOddPrime

universe u

/-- Predicate modeling the Coates–Lichtenbaum odd-prime Galois-étale regime: `ℓ ≠ 2` and the
compact group `G` has `ℓ`-cohomological dimension equal to `2`. -/
@[expose]
def HasOddPrimeCohomDimTwo (ℓ : ℕ) (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] : Prop :=
  ℓ ≠ 2 ∧ cohomologicalDimensionAt.{u} ℓ G = 2

/-- Whenever `cohomologicalDimensionAt.{u} ℓ G ≤ 2`, continuous cohomology of `(ℤ/ℓ^m)(i)`
vanishes in every degree `d > 2`. -/
theorem subsingleton_modPowTate_above_two {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {ℓ : ℕ} [Fact ℓ.Prime] (hcd : cohomologicalDimensionAt.{u} ℓ G ≤ 2)
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) (m : ℕ) {d : ℕ} (hd : 2 < d) :
    Subsingleton (continuousCohomology d (ofDiscreteModule ℤ G (ModPowTateTwist χ i m))) := by
  have hle : CohomologicalDimensionLE.{u} ℓ G 2 :=
    (cohomologicalDimensionAt_le_iff ℓ G 2).mp hcd
  exact cohomologicalDimensionLE_iff.mp hle (ModPowTateTwist χ i m)
    (isAddPGroup_modPowTateTwist χ i m) d hd

/-- **Coates–Lichtenbaum Degree-`2` Bockstein Tower Surjectivity**: when `cd_ℓ(G) ≤ 2` over a
compact group `G`, vanishing of `H³(G, (ℤ/ℓ^a)(i)) = 0` forces the reduction map
`H²(G, (ℤ/ℓ^n)(i)) ↠ H²(G, (ℤ/ℓ^b)(i))` (`a + b = n`) to be SURJECTIVE for every Tate weight
`i ∈ ℤ`. -/
theorem modPowTate_H2_reduce_surjective_of_cd_le_two {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {ℓ : ℕ} [Fact ℓ.Prime]
    (hcd : cohomologicalDimensionAt.{u} ℓ G ≤ 2) (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ)
    {a b n : ℕ} (hab : a + b = n) :
    Function.Surjective
      (coeffMap (ofDiscreteModuleMap (bocksteinTowerShortExact χ i hab).proj.toIntLinearMap
        (bocksteinTowerShortExact χ i hab).proj_equivariant) 2) := by
  have : Subsingleton (continuousCohomology (2 + 1)
      (ofDiscreteModule ℤ G (ModPowTateTwist χ i a))) :=
    subsingleton_modPowTate_above_two hcd χ i a (by omega)
  exact (bocksteinTowerShortExact χ i hab).coeffMap_proj_surjective (n := 2)

/-- Under `HasOddPrimeCohomDimTwo ℓ G`, the degree-`2` Bockstein `δ² : H² → H³` vanishes,
degree-`2` tower reductions are surjective, and the strict `ℓ`-cohomological dimension satisfies
`scd_ℓ(G) ≤ 3`. -/
theorem oddPrimeCohomDimTwo_consequences {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {ℓ : ℕ} [Fact ℓ.Prime]
    (hodd : HasOddPrimeCohomDimTwo ℓ G) (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) (m : ℕ) :
    ℓ ≠ 2 ∧
      bocksteinStepDelta χ i m 2 = 0 ∧
      strictCohomologicalDimensionAt.{u} ℓ G ≤ 3 := by
  have hle : cohomologicalDimensionAt.{u} ℓ G ≤ 2 := le_of_eq hodd.2
  have hsub3 : Subsingleton (continuousCohomology 3
      (ofDiscreteModule ℤ G (ModPowTateTwist χ i 1))) :=
    subsingleton_modPowTate_above_two hle χ i 1 (by omega)
  refine ⟨hodd.1, ?_, ?_⟩
  · ext x
    exact Subsingleton.elim _ _
  · have hscd := strictCohomologicalDimensionAt_le_cohomologicalDimensionAt_add_one.{u} ℓ G
    rw [hodd.2] at hscd
    exact hscd

/-- Under `HasOddPrimeCohomDimTwo ℓ G`, multiplication by `ℓ` is injective on `H^d(G, M)` for
all degrees `d ≥ 4` and EVERY discrete `G`-module `M` with continuous action. -/
theorem nsmul_injective_above_three_of_oddPrimeCohomDimTwo {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {ℓ : ℕ}
    (hodd : HasOddPrimeCohomDimTwo ℓ G) (M : Type u) [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M] {d : ℕ} (hd : 3 < d) :
    Function.Injective (fun x : continuousCohomology d (ofDiscreteModule ℤ G M) ↦ ℓ • x) := by
  have hle : CohomologicalDimensionLE.{u} ℓ G 2 :=
    (cohomologicalDimensionAt_le_iff ℓ G 2).mp (le_of_eq hodd.2)
  exact hle.nsmul_right_injective M hd

end CoatesLichtenbaumOddPrime

/-! ## Section 4: Dyadic Real-Archimedean Obstruction at ℓ = 2 (Gal(ℂ/ℝ) ≅ ℤ/2ℤ) -/

section DyadicRealObstruction

local instance instDiscreteTopologyGalComplexReal : DiscreteTopology (ℂ ≃ₐ[ℝ] ℂ) :=
  Finite.instDiscreteTopology

/-- Trivial `Gal(ℂ/ℝ)`-action on `ZMod 2`. -/
@[instance_reducible]
local instance instTrivialActionGalZMod2 : DistribMulAction (ℂ ≃ₐ[ℝ] ℂ) (ZMod 2) :=
  trivialZModAction 2 (ℂ ≃ₐ[ℝ] ℂ)

local instance instContinuousSMulGalZMod2 : ContinuousSMul (ℂ ≃ₐ[ℝ] ℂ) (ZMod 2) :=
  ⟨continuous_snd⟩

/-- Complex conjugation in `Gal(ℂ/ℝ)` is non-trivial (`Complex.conjAe ≠ 1`). -/
theorem conjAe_ne_one : (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) ≠ 1 := by
  intro h1
  have hi := congrArg (fun σ : ℂ ≃ₐ[ℝ] ℂ ↦ Complex.im (σ Complex.I)) h1
  simp only [Complex.conjAe_coe, AlgEquiv.one_apply, Complex.conj_I, Complex.neg_im,
    Complex.I_im] at hi
  linarith

/-- Complex conjugation has order `2` in `Gal(ℂ/ℝ)`. -/
@[simp]
theorem conjAe_mul_self : (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) * Complex.conjAe = 1 := by
  ext z
  exact Complex.conj_conj z

/-- Every element of `Gal(ℂ/ℝ)` is either `1` or `Complex.conjAe`. -/
theorem galComplexReal_eq_one_or_conjAe (σ : ℂ ≃ₐ[ℝ] ℂ) :
    σ = 1 ∨ σ = Complex.conjAe := by
  rcases Complex.real_algHom_eq_id_or_conj σ.toAlgHom with h | h
  · exact Or.inl (AlgEquiv.coe_toAlgHom_injective (h.trans AlgEquiv.refl_toAlgHom.symm))
  · exact Or.inr (AlgEquiv.coe_toAlgHom_injective h)

/-- Canonical topological group isomorphism `Gal(ℂ/ℝ) ≃ₜ* Multiplicative (ZMod 2)` sending `1`
to `1` and `Complex.conjAe` to `Multiplicative.ofAdd 1`. -/
@[expose]
def galComplexRealContinuousMulEquiv : (ℂ ≃ₐ[ℝ] ℂ) ≃ₜ* Multiplicative (ZMod 2) := by
  classical
  exact
    { toFun := fun σ ↦ if σ = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2)
      invFun := fun x ↦ if Multiplicative.toAdd x = 0 then 1 else Complex.conjAe
      left_inv := fun σ ↦ by
        rcases galComplexReal_eq_one_or_conjAe σ with rfl | rfl
        · simp
        · simp [conjAe_ne_one]
      right_inv := fun x ↦ by
        have hlt : (Multiplicative.toAdd x).val < 2 := ZMod.val_lt _
        have h01 : (Multiplicative.toAdd x).val = 0 ∨ (Multiplicative.toAdd x).val = 1 := by
          omega
        rcases h01 with h0 | h1
        · have hx0 : Multiplicative.toAdd x = 0 := ZMod.val_injective 2 h0
          have hx : x = 1 := Multiplicative.toAdd.injective hx0
          subst hx
          simp
        · have hx1 : Multiplicative.toAdd x = 1 := by
            apply ZMod.val_injective 2
            rw [ZMod.val_one]
            exact h1
          have hx : x = Multiplicative.ofAdd (1 : ZMod 2) := Multiplicative.toAdd.injective hx1
          subst hx
          have h10 : (1 : ZMod 2) ≠ 0 := one_ne_zero
          simp [h10, conjAe_ne_one]
      map_mul' := fun σ₁ σ₂ ↦ by
        rcases galComplexReal_eq_one_or_conjAe σ₁ with rfl | rfl
        · rcases galComplexReal_eq_one_or_conjAe σ₂ with rfl | rfl
          · simp
          · simp
        · rcases galComplexReal_eq_one_or_conjAe σ₂ with rfl | rfl
          · simp
          · rw [conjAe_mul_self]
            simp only [↓reduceIte, conjAe_ne_one, ← ofAdd_add]
            have h2 : (1 : ZMod 2) + 1 = 0 := CharP.cast_eq_zero (ZMod 2) 2
            rw [h2, ofAdd_zero]
      continuous_toFun := by
        have : DiscreteTopology (ℂ ≃ₐ[ℝ] ℂ) := Finite.instDiscreteTopology
        exact continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

/-- Base-degree calculation: `|H¹(Gal(ℂ/ℝ), ZMod 2)| = 2`. -/
theorem natCard_H1_galComplexReal :
    Nat.card (H1 (ℂ ≃ₐ[ℝ] ℂ) (ZMod 2)) = 2 := by
  let s : ℂ ≃ₐ[ℝ] ℂ := Complex.conjAe
  have hB1 : ∀ b ∈ B1 (ℂ ≃ₐ[ℝ] ℂ) (ZMod 2), b = 0 := by
    intro b hb
    rw [mem_B1_iff] at hb
    obtain ⟨m, hm⟩ := hb
    funext g
    rw [← hm g]
    exact sub_self m
  let evalAtS : Z1 (ℂ ≃ₐ[ℝ] ℂ) (ZMod 2) →+ ZMod 2 :=
    { toFun := fun z ↦ z.1 s
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let toVal : H1 (ℂ ≃ₐ[ℝ] ℂ) (ZMod 2) →+ ZMod 2 :=
    QuotientAddGroup.lift
      ((B1 (ℂ ≃ₐ[ℝ] ℂ) (ZMod 2)).addSubgroupOf (Z1 (ℂ ≃ₐ[ℝ] ℂ) (ZMod 2))) evalAtS
      (fun z hz ↦ by
        have hz0 : z.1 = 0 := hB1 z.1 (AddSubgroup.mem_addSubgroupOf.mp hz)
        change z.1 s = 0
        rw [hz0]
        rfl)
  have hbij : Function.Bijective toVal := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro x hx
      induction x using QuotientAddGroup.induction_on with
      | H z =>
        rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, mem_B1_iff]
        refine ⟨0, fun g ↦ ?_⟩
        have hz := (mem_Z1_iff.mp z.2).2
        have h0 : z.1 1 = 0 := by
          have h11 := hz 1 1
          change z.1 (1 * 1) = z.1 1 + z.1 1 at h11
          rw [mul_one] at h11
          exact add_left_cancel (h11.symm.trans (add_zero (z.1 1)).symm)
        change (0 : ZMod 2) - 0 = z.1 g
        rcases galComplexReal_eq_one_or_conjAe g with rfl | rfl
        · rw [sub_self, h0]
        · have hzs : z.1 s = 0 := hx
          rw [sub_self, hzs]
    · intro c
      refine ⟨QuotientAddGroup.mk
        ⟨fun g ↦ Multiplicative.toAdd (galComplexRealContinuousMulEquiv g) * c, ?_⟩, ?_⟩
      · rw [mem_Z1_iff]
        refine ⟨continuous_of_discreteTopology, fun g h ↦ ?_⟩
        change Multiplicative.toAdd (galComplexRealContinuousMulEquiv (g * h)) * c =
          Multiplicative.toAdd (galComplexRealContinuousMulEquiv h) * c +
            Multiplicative.toAdd (galComplexRealContinuousMulEquiv g) * c
        rw [_root_.map_mul, toAdd_mul, add_mul, add_comm]
      · change Multiplicative.toAdd (galComplexRealContinuousMulEquiv Complex.conjAe) * c = c
        have hs : galComplexRealContinuousMulEquiv Complex.conjAe =
            Multiplicative.ofAdd (1 : ZMod 2) := by
          unfold galComplexRealContinuousMulEquiv
          simp [conjAe_ne_one]
        rw [hs, toAdd_ofAdd, one_mul]
  rw [Nat.card_congr (Equiv.ofBijective toVal hbij), Nat.card_eq_fintype_card]
  exact ZMod.card 2

/-- Index-two periodicity isomorphism `H^d(Gal(ℂ/ℝ), ℤ/2ℤ) ≅ H^{d+1}(Gal(ℂ/ℝ), ℤ/2ℤ)` for all
`d ≥ 1`, via the connecting map of `0 → ZMod 2 → Coind_1^{Gal(ℂ/ℝ)} (ZMod 2) → ZMod 2 → 0`. -/
theorem galComplexReal_continuousCohomology_isIso_delta {d : ℕ} (hd : 1 ≤ d) :
    IsIso ((TauCeti.DiscreteCoind.indexTwoShortExact (ℂ ≃ₐ[ℝ] ℂ) ⊥ (ZMod 2)
      (by
        rw [Subgroup.index_bot, Nat.card_congr galComplexRealContinuousMulEquiv.toEquiv,
          Nat.card_eq_fintype_card]
        exact ZMod.card 2)
      (isOpen_discrete _)
      (fun m ↦ by
        rw [nsmul_eq_mul, CharP.cast_eq_zero (ZMod 2) 2, zero_mul])).delta d) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have := subsingleton_continuousCohomology_discreteCoind_bot_int (ℂ ≃ₐ[ℝ] ℂ) (ZMod 2) k
  have := subsingleton_continuousCohomology_discreteCoind_bot_int (ℂ ≃ₐ[ℝ] ℂ) (ZMod 2) (k + 1)
  exact DiscreteShortExact.isIso_delta _ (k + 1)

/-- In every positive degree `d ≥ 1`, `H^d(Gal(ℂ/ℝ), ZMod 2)` has cardinality `2`. -/
theorem natCard_continuousCohomology_galComplexReal {d : ℕ} (hd : 1 ≤ d) :
    Nat.card (continuousCohomology d (ofDiscreteModule ℤ (ℂ ≃ₐ[ℝ] ℂ) (ZMod 2))) = 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  induction k with
  | zero =>
    rw [zero_add, ← Nat.card_congr
      (explicitH1AddEquivContinuousCohomology (ℂ ≃ₐ[ℝ] ℂ) (ZMod 2)).toEquiv]
    exact natCard_H1_galComplexReal
  | succ k ih =>
    have hiso := galComplexReal_continuousCohomology_isIso_delta (d := k + 1) (by omega)
    let e := (@asIso _ _ _ _ _ hiso).toContinuousLinearEquiv.toEquiv
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, ← Nat.card_congr e]
    exact ih (by omega)

/-- **Infinite Periodic Even Cohomology of `Gal(ℂ/ℝ)`**: for every `k ≥ 1` (written `2 * (k + 1)`),
`H^{2(k+1)}(Gal(ℂ/ℝ), ℤ/2ℤ)` has cardinality `2` and is therefore non-trivial. -/
theorem natCard_continuousCohomology_galComplexReal_even (k : ℕ) :
    Nat.card (continuousCohomology (2 * (k + 1))
      (ofDiscreteModule ℤ (ℂ ≃ₐ[ℝ] ℂ) (ZMod 2))) = 2 :=
  natCard_continuousCohomology_galComplexReal (d := 2 * (k + 1)) (by omega)

/-- Non-vanishing (`Nontrivial`) of `H^{2(k+1)}(Gal(ℂ/ℝ), ℤ/2ℤ)` for every `k : ℕ`. -/
theorem nontrivial_continuousCohomology_galComplexReal_even (k : ℕ) :
    Nontrivial (continuousCohomology (2 * (k + 1))
      (ofDiscreteModule ℤ (ℂ ≃ₐ[ℝ] ℂ) (ZMod 2))) := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have : Unique (continuousCohomology (2 * (k + 1))
      (ofDiscreteModule ℤ (ℂ ≃ₐ[ℝ] ℂ) (ZMod 2))) :=
    { default := 0, uniq := fun y ↦ Subsingleton.elim y 0 }
  have h1 : Nat.card (continuousCohomology (2 * (k + 1))
      (ofDiscreteModule ℤ (ℂ ≃ₐ[ℝ] ℂ) (ZMod 2))) = 1 := Nat.card_unique
  rw [natCard_continuousCohomology_galComplexReal_even k] at h1
  omega

/-- **Dyadic Real-Archimedean Obstruction (`cd_2(Gal(ℂ/ℝ)) = ⊤`)**: the `2`-cohomological
dimension and strict `2`-cohomological dimension of `Gal(ℂ/ℝ)` (and hence of `ℤ/2ℤ`) are
infinite (`⊤`). -/
theorem cohomologicalDimensionAt_two_galComplexReal_eq_top :
    cohomologicalDimensionAt.{0} 2 (ℂ ≃ₐ[ℝ] ℂ) = ⊤ ∧
      strictCohomologicalDimensionAt.{0} 2 (ℂ ≃ₐ[ℝ] ℂ) = ⊤ ∧
      cohomologicalDimensionAt.{0} 2 (Multiplicative (ZMod 2)) = ⊤ := by
  have hcd : cohomologicalDimensionAt.{0} 2 (ℂ ≃ₐ[ℝ] ℂ) = ⊤ := by
    by_contra hne
    rcases ENat.ne_top_iff_exists.mp hne with ⟨n, hn⟩
    have hle : CohomologicalDimensionLE.{0} 2 (ℂ ≃ₐ[ℝ] ℂ) n :=
      (cohomologicalDimensionAt_le_iff 2 (ℂ ≃ₐ[ℝ] ℂ) n).mp (le_of_eq hn.symm)
    have : DiscreteTopology (ℂ ≃ₐ[ℝ] ℂ) := Finite.instDiscreteTopology
    have h2p : IsAddPGroup 2 (ZMod 2) := fun x ↦
      ⟨1, by rw [pow_one, nsmul_eq_mul, CharP.cast_eq_zero (ZMod 2) 2, zero_mul]⟩
    have hsub := cohomologicalDimensionLE_iff.mp hle (ZMod 2) h2p (2 * (n + 1)) (by omega)
    have hnt := nontrivial_continuousCohomology_galComplexReal_even n
    exact false_of_nontrivial_of_subsingleton
      (continuousCohomology (2 * (n + 1)) (ofDiscreteModule ℤ (ℂ ≃ₐ[ℝ] ℂ) (ZMod 2)))
  refine ⟨hcd, top_unique ?_, ?_⟩
  · rw [← hcd]
    exact cohomologicalDimensionAt_le_strictCohomologicalDimensionAt.{0} 2 (ℂ ≃ₐ[ℝ] ℂ)
  · rw [← cohomologicalDimensionAt_congr galComplexRealContinuousMulEquiv]
    exact hcd

/-- Any topological group `G` admitting a continuous involution `ι : Gal(ℂ/ℝ) →ₜ* G` split by
a continuous retraction `π : G →ₜ* Gal(ℂ/ℝ)` (`π ∘ ι = id`, e.g., a real archimedean
decomposition subgroup split by a real signature character) inherits `cd_2(G) = ⊤`. -/
theorem cohomologicalDimensionAt_two_eq_top_of_retract_galComplexReal {G : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G]
    (ι : (ℂ ≃ₐ[ℝ] ℂ) →ₜ* G) (π : G →ₜ* (ℂ ≃ₐ[ℝ] ℂ))
    (hret : π.comp ι = ContinuousMonoidHom.id (ℂ ≃ₐ[ℝ] ℂ)) :
    cohomologicalDimensionAt.{0} 2 G = ⊤ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : DiscreteTopology (ℂ ≃ₐ[ℝ] ℂ) := Finite.instDiscreteTopology
  by_contra hne
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
  let d := 2 * (n + 1)
  have hcard2 : Nat.card (ZMod 2) = 2 := by
    rw [Nat.card_eq_fintype_card]
    exact ZMod.card 2
  have hnt_fp : Nontrivial (cohomFp 2 (ℂ ≃ₐ[ℝ] ℂ) d) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hsubZ : Subsingleton
        (continuousCohomology d (ofDiscreteModule ℤ (ℂ ≃ₐ[ℝ] ℂ) (ZMod 2))) :=
      (subsingleton_continuousCohomology_iff_subsingleton_cohomFp_of_natCard_eq
        (ZMod 2) hcard2 (fun _ _ ↦ rfl) d).mpr hsub
    have := nontrivial_continuousCohomology_galComplexReal_even n
    exact false_of_nontrivial_of_subsingleton
      (continuousCohomology d (ofDiscreteModule ℤ (ℂ ≃ₐ[ℝ] ℂ) (ZMod 2)))
  have hcomp : cohomFpMap 2 π d ≫ cohomFpMap 2 ι d = 𝟙 _ := by
    rw [← cohomFpMap_comp, hret, cohomFpMap_id]
  have hntG : Nontrivial (cohomFp 2 G d) := by
    obtain ⟨x, y, hxy⟩ := hnt_fp
    refine ⟨(cohomFpMap 2 π d).hom x, (cohomFpMap 2 π d).hom y, fun heq ↦ hxy ?_⟩
    have h1 := congrArg (cohomFpMap 2 ι d).hom heq
    have hx := congrArg (fun f : cohomFp 2 (ℂ ≃ₐ[ℝ] ℂ) d ⟶ _ ↦ f.hom x) hcomp
    have hy := congrArg (fun f : cohomFp 2 (ℂ ≃ₐ[ℝ] ℂ) d ⟶ _ ↦ f.hom y) hcomp
    exact hx.symm.trans (h1.trans hy)
  have hle : (d : ℕ∞) ≤ cohomologicalDimensionAt.{0} 2 G :=
    le_cohomologicalDimensionAt_of_nontrivial_cohomFp hntG
  rw [← hn] at hle
  have hdle : d ≤ n := by exact_mod_cast hle
  omega

end DyadicRealObstruction

/-! ## Section 5: Concrete Ground Producers and Sharpness Counterexamples -/

section GroundProducersAndSharpness

local instance instFactNotIsSquareNegOne : Fact (¬ IsSquare (-1 : ℤ)) :=
  ⟨not_isSquare_of_neg (by norm_num)⟩

/-- Trivial `Multiplicative ℤ`-action on `ZMod n`. -/
@[instance_reducible]
local instance instTrivialActionMulInt (n : ℕ) :
    DistribMulAction (Multiplicative ℤ) (ZMod n) :=
  trivialZModAction n (Multiplicative ℤ)

local instance instContinuousSMulMulInt (n : ℕ) :
    ContinuousSMul (Multiplicative ℤ) (ZMod n) :=
  ⟨continuous_snd⟩

/-- Identity `ℓ`-adic character `ℤ_[ℓ]ˣ →ₜ* ℤ_[ℓ]ˣ` producing concrete cyclotomic Tate twists
over the `ℓ`-adic unit group. -/
@[expose]
def padicUnitsIdChar (ℓ : ℕ) [Fact ℓ.Prime] : ℤ_[ℓ]ˣ →ₜ* ℤ_[ℓ]ˣ :=
  ContinuousMonoidHom.id ℤ_[ℓ]ˣ

/-- Concrete evaluation of the mod-`ℓ^m` cyclotomic Tate twist over `ℤ_[ℓ]ˣ`: at `i = 1`,
`u ∈ ℤ_[ℓ]ˣ` acts on `1 ∈ (ℤ/ℓ^m)(1)` as `PadicInt.toZModPow m u`, and `|(ℤ/ℓ^m)(i)| = ℓ^m`. -/
theorem padicUnits_modPowTateTwist_card_and_action (ℓ : ℕ) [Fact ℓ.Prime] (m : ℕ)
    (u : ℤ_[ℓ]ˣ) :
    Nat.card (ModPowTateTwist (padicUnitsIdChar ℓ) 1 m) = ℓ ^ m ∧
      modPowTateEquivZMod (padicUnitsIdChar ℓ) 1 m
          (u • (modPowTateEquivZMod (padicUnitsIdChar ℓ) 1 m).symm 1) =
        PadicInt.toZModPow m (u : ℤ_[ℓ]) := by
  refine ⟨natCard_modPowTateTwist (padicUnitsIdChar ℓ) 1 m, ?_⟩
  delta ModPowTateTwist modPowTateEquivZMod instDistribMulActionModPowTateTwist
  rw [ZModTwist.equiv_apply, ZModTwist.val_smul, ZModTwist.equiv_symm_apply, mul_one,
    tateCharPow_one, charScalar_apply]
  rfl

/-- Concrete cross-module synthesis over `ℚ(i)[1/5]` and `ℚ(√-5)[1/3]`: the projective towers
`sEllUnitModPowTower` at `ℓ = 5` and `ℓ = 3` have surjective transitions and exact level-`m`
cardinalities `(5 ^ m) ^ 2` and `(3 ^ m) ^ 2`. -/
theorem concrete_sEllUnitModPowTower_gaussian_and_sqrtNegFive (m : ℕ) :
    Nat.card (sEllUnitModPow (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0) 5 m) = (5 ^ m) ^ 2 ∧
      Nat.card (sEllUnitModPow (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0) 3 m) = (3 ^ m) ^ 2 ∧
      Function.Surjective
        ((sEllUnitModPowTower (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0) 3).transition m) := by
  have hcop5 : Nat.Coprime (5 ^ m)
      (NumberField.Units.torsionOrder (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0)) := by
    have hmin : minpoly ℤ (integralSqrt (omega_sq_eq_algebraMap_int (d := -1))) =
        Polynomial.X ^ 2 + 1 := by
      rw [minpoly_integralSqrt_omega]
      simp only [map_neg, map_one, sub_neg_eq_add]
    rw [TauCeti.NumberField.GaussianRationals.torsionOrder_eq_four hmin
      adjoin_integralSqrt_omega]
    exact Nat.Coprime.pow_left m (by norm_num : Nat.Coprime 5 4)
  have hcop3 : Nat.Coprime (3 ^ m)
      (NumberField.Units.torsionOrder (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)) := by
    rw [torsionOrder_sqrtNegFive_eq_two]
    exact Nat.Coprime.pow_left m (by norm_num : Nat.Coprime 3 2)
  refine ⟨?_, ?_, (sEllUnitModPowTower_transition_surjective_and_finite _ 3 m).1⟩
  · rw [natCard_sEllUnitModPow_eq, dirichletSEllUnitRank_gaussian_five,
      natCard_rootsOfUnity_eq_one_of_coprime_torsionOrder _ hcop5, mul_one]
  · rw [natCard_sEllUnitModPow_eq, dirichletSEllUnitRank_sqrtNegFive_three,
      natCard_rootsOfUnity_eq_one_of_coprime_torsionOrder _ hcop3, mul_one]

/-- Constant-transition integer tower `ℤ ←id— ℤ ←id— ⋯`. -/
@[expose]
def constIntTower : ProjTower (fun _ : ℕ ↦ ℤ) where
  transition _ := AddMonoidHom.id ℤ

/-- Canonical `ℓ`-adic reduction tower `ZMod (ℓ^0) ← ZMod (ℓ^1) ← ZMod (ℓ^2) ← ⋯`. -/
@[expose]
def zmodPowTower (ℓ : ℕ) : ProjTower (fun m ↦ ZMod (ℓ ^ m)) where
  transition m := (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ m)) (ZMod (ℓ ^ m))).toAddMonoidHom

/-- Compatible levelwise quotient morphism `ℤ →+ ZMod (ℓ^m)` from `constIntTower` to
`zmodPowTower ℓ`. -/
@[expose]
def intToZModPowTowerHom (ℓ : ℕ) : ProjTowerHom constIntTower (zmodPowTower ℓ) where
  levelMap m := (Int.castRingHom (ZMod (ℓ ^ m))).toAddMonoidHom

/-- Compatibility of `intToZModPowTowerHom ℓ` with the tower transitions. -/
theorem isCompatible_intToZModPowTowerHom (ℓ : ℕ) :
    IsCompatibleTowerHom (intToZModPowTowerHom ℓ) := by
  intro m x
  change (x : ZMod (ℓ ^ m)) = ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ m)) (ZMod (ℓ ^ m))
    (x : ZMod (ℓ ^ (m + 1)))
  rw [map_intCast]

/-- **Sharpness 1 (dropping fiber finiteness `[∀ m, Finite (B m)]` in Mittag-Leffler)**:
for every prime `ℓ`, every level `ℤ →+ ZMod (ℓ^m)` of `intToZModPowTowerHom ℓ` is surjective,
YET `projLimMap : ProjLim constIntTower →+ ProjLim (zmodPowTower ℓ)` is NOT surjective
(the coherent `(ℓ + 1)⁻¹ mod ℓ^m` thread in `ℤ_ℓ` has no global integer lift). -/
theorem not_surjective_projLimMap_int_zmodPow (ℓ : ℕ) [Fact ℓ.Prime] :
    (∀ m, Function.Surjective ((intToZModPowTowerHom ℓ).levelMap m)) ∧
      ¬ Function.Surjective (projLimMap (intToZModPowTowerHom ℓ)
        (isCompatible_intToZModPowTowerHom ℓ)) := by
  refine ⟨fun m ↦ ZMod.intCast_surjective, fun hsurj ↦ ?_⟩
  have hcop : ∀ m : ℕ, Nat.Coprime (ℓ + 1) (ℓ ^ m) := fun m ↦
    Nat.Coprime.pow_right m (by
      rw [Nat.coprime_self_add_left]
      exact Nat.coprime_one_left ℓ)
  let cFun : ∀ m : ℕ, ZMod (ℓ ^ m) := fun m ↦ ((ZMod.unitOfCoprime (ℓ + 1) (hcop m))⁻¹ : _)
  have hc_mul : ∀ m : ℕ, ((ℓ + 1 : ℕ) : ZMod (ℓ ^ m)) * cFun m = 1 := fun m ↦ by
    change (ZMod.unitOfCoprime (ℓ + 1) (hcop m) : ZMod (ℓ ^ m)) *
      ((ZMod.unitOfCoprime (ℓ + 1) (hcop m))⁻¹ : _) = 1
    exact Units.mul_inv (ZMod.unitOfCoprime (ℓ + 1) (hcop m))
  have hc_coh : ∀ m : ℕ, (zmodPowTower ℓ).transition m (cFun (m + 1)) = cFun m := by
    intro m
    let u := (ZMod.unitOfCoprime (ℓ + 1) (hcop m))
    have hmul : (u : ZMod (ℓ ^ m)) *
        (zmodPowTower ℓ).transition m (cFun (m + 1)) = 1 := by
      rw [ZMod.coe_unitOfCoprime]
      change ((ℓ + 1 : ℕ) : ZMod (ℓ ^ m)) *
        ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ m)) (ZMod (ℓ ^ m)) (cFun (m + 1)) = 1
      have h1 := congrArg (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ m)) (ZMod (ℓ ^ m)))
        (hc_mul (m + 1))
      simpa only [map_mul, map_natCast, map_one] using h1
    have hinv : (u : ZMod (ℓ ^ m)) * cFun m = 1 := hc_mul m
    exact Units.mul_right_inj u |>.mp (hmul.trans hinv.symm)
  obtain ⟨b, hb⟩ := hsurj ⟨cFun, hc_coh⟩
  have hb_const : ∀ m : ℕ, b.1 m = b.1 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      have hm := b.2 m
      change b.1 (m + 1) = b.1 m at hm
      exact hm.trans ih
  let z : ℤ := ((ℓ + 1 : ℕ) : ℤ) * b.1 0 - 1
  have hdvd : ∀ m : ℕ, ((ℓ ^ m : ℕ) : ℤ) ∣ z := by
    intro m
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hbm : (b.1 m : ZMod (ℓ ^ m)) = cFun m :=
      congrFun (congrArg Subtype.val hb) m
    rw [hb_const m] at hbm
    simp only [z, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one, hbm,
      hc_mul m, sub_self]
  have hz0 : z = 0 := by
    by_contra hzne
    let k : ℕ := z.natAbs + 1
    have hk : z.natAbs < ℓ ^ k := by
      have hlt : k < 2 ^ k := Nat.lt_two_pow_self
      have hle : 2 ^ k ≤ ℓ ^ k := Nat.pow_le_pow_left (Fact.out : ℓ.Prime).two_le k
      omega
    have hdvd_nat : ℓ ^ k ∣ z.natAbs :=
      Int.natCast_dvd.mp (by simpa only [Int.natCast_pow] using hdvd k)
    have hle_abs : ℓ ^ k ≤ z.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hzne) hdvd_nat
    omega
  have hge3 : (3 : ℤ) ≤ ((ℓ + 1 : ℕ) : ℤ) := by
    have h2 := (Fact.out : ℓ.Prime).two_le
    omega
  rcases le_or_gt (b.1 0) 0 with hle0 | hgt0
  · nlinarith
  · nlinarith

/-- **Sharpness 2 (dropping `ℓ ≠ 2` in Coates–Lichtenbaum)**: at the dyadic prime `ℓ = 2`,
`CohomologicalDimensionLE.{0} 2 (ℂ ≃ₐ[ℝ] ℂ) 2` is FALSE because `H⁴(Gal(ℂ/ℝ), ℤ/2ℤ)` is
non-trivial. -/
theorem not_cohomologicalDimensionLE_two_galComplexReal :
    ¬ CohomologicalDimensionLE.{0} 2 (ℂ ≃ₐ[ℝ] ℂ) 2 := by
  intro hle
  have hcd : cohomologicalDimensionAt.{0} 2 (ℂ ≃ₐ[ℝ] ℂ) ≤ ((2 : ℕ) : ℕ∞) :=
    (cohomologicalDimensionAt_le_iff 2 (ℂ ≃ₐ[ℝ] ℂ) 2).mpr hle
  rw [cohomologicalDimensionAt_two_galComplexReal_eq_top.1] at hcd
  exact ENat.natCast_ne_top 2 (top_unique hcd)

/-- **Sharpness 3 (dropping compactness for discrete integer characters)**: for the non-compact
discrete infinite cyclic group `Multiplicative ℤ` and any prime `ℓ`, `H¹(ℤ, ZMod ℓ)` is
non-trivial (`Nontrivial`), contrasting with triviality of continuous `ℤ`-valued characters on
compact profinite groups. -/
theorem nontrivial_H1_discrete_int (ℓ : ℕ) [Fact ℓ.Prime] :
    Nontrivial (H1 (Multiplicative ℤ) (ZMod ℓ)) := by
  let z1 : Z1 (Multiplicative ℤ) (ZMod ℓ) :=
    ⟨fun g ↦ ((Multiplicative.toAdd g : ℤ) : ZMod ℓ), by
      rw [mem_Z1_iff]
      refine ⟨continuous_of_discreteTopology, fun g h ↦ ?_⟩
      change ((Multiplicative.toAdd (g * h) : ℤ) : ZMod ℓ) =
        ((Multiplicative.toAdd h : ℤ) : ZMod ℓ) + ((Multiplicative.toAdd g : ℤ) : ZMod ℓ)
      rw [toAdd_mul, Int.cast_add, add_comm]⟩
  refine ⟨⟨QuotientAddGroup.mk z1, 0, fun h0 ↦ ?_⟩⟩
  have hmem : z1.1 ∈ B1 (Multiplicative ℤ) (ZMod ℓ) :=
    (QuotientAddGroup.eq_zero_iff z1).mp h0
  rw [mem_B1_iff] at hmem
  obtain ⟨m, hm⟩ := hmem
  have h1 := hm (Multiplicative.ofAdd (1 : ℤ))
  have hlhs : (Multiplicative.ofAdd (1 : ℤ) : Multiplicative ℤ) • m - m = 0 := sub_self m
  have hrhs : z1.1 (Multiplicative.ofAdd (1 : ℤ)) = (1 : ZMod ℓ) := Int.cast_one
  rw [hlhs, hrhs] at h1
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  exact one_ne_zero h1.symm

end GroundProducersAndSharpness

end PaperLib.NumberTheory.Iwasawa.KummerEtaleBockstein.UnramifiedTateCoker
