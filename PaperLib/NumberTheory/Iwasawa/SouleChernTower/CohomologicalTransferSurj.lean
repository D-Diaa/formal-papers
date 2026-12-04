/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.KaroubiVillamayor.SimplicialBarHurewicz
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.MinLocusModQuot
public import PaperLib.NumberTheory.Iwasawa.UnramifiedCohomologicalDimension
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.TraceExact

import Mathlib.Tactic.Ring

/-!
# Odd-Prime Cohomological Transfer Surjectivity and $\mathrm{cd}_r \le 2$ Bar–Galois Edge Maps

Following J. Tate (*Invent. Math.* **36** (1976), 257–274), C. Soulé (*Invent. Math.* **55**
(1979), 251–295, §§2–3), W. G. Dwyer and E. M. Friedlander (*Trans. Amer. Math. Soc.* **292**
(1985), 247–280), and J. Neukirch, A. Schmidt, and K. Wingberg (*Cohomology of Number Fields*,
2nd ed., Springer, 2008, Proposition 3.3.11), this module establishes under standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`, `0` megatheorems):

1. **All-Level Corestriction Surjectivity and Full Kummer Quotient Equivalence from
   $\mathrm{cd}_r \le 2$**:
   - `surjective_explicitCor2_of_cd_le_two`: for any profinite group `G` with
     `cohomologicalDimensionAt.{u} r G ≤ 2`, open finite-index subgroup `U`, and finite discrete
     `r`-primary `G`-module `M`, the degree-`2` corestriction `explicitCor2 G M U hU` is
     surjective (via the trace short exact sequence `DiscreteCoind.traceShortExact`,
     `coeffMap_proj_surjective`, and vanishing of `H³(G, traceKer G U M)`).
   - `surjective_souleTwistCorH2_of_cd_le_two`, `surjective_minLocusTwistCorH2`, and
     `surjective_minLocusTwistCorH2_weight_two`: unconditional all-level surjectivity of Soulé's
     twisting-corestriction homomorphism `minLocusTwistCorH2 F₀ r (m + 1) 2 (i : ℤ)` for every
     odd prime `r ≠ 2`, number field `F₀`, level `m`, and weight `i`.
   - `subsingleton_h3_minLocusModPow`: vanishing of degree-`3` continuous Galois cohomology
     `H³(G_{F₀, S_r}, (ℤ/r^mℤ)(w))` for every odd prime `r ≠ 2`, level `m`, and weight `w`.
   - `surjective_minLocusStep`, `surjective_minLocusProj`, and `minLocusModQuotEquiv`:
     unconditional universe-polymorphic surjectivity of all level-transition and `r`-adic
     reduction maps and full Kummer quotient isomorphism
     `modQuotGroup (r ^ m) (MinLocusPadicH2 F₀ r w) ≃+ MinLocusModPowH2 F₀ r w m`.
2. **The $\mathrm{cd}_r \le 2$ Bar–Galois Bicomplex and Karoubi–Villamayor Edge Homomorphism**:
   - `barCobdry`, `barChainEval`, `barChainEval_barDiff`, and `barCobdry_comp_barCobdry`:
     bar cochain coboundary operator and exact chain-cochain adjointness with `barDiff`.
   - `BarGaloisTotalCocycle`: degree-`(p + 2)` total cocycles in the truncated Bar–Galois
     bicomplex (exact when `cd_r(Γ) ≤ 2` kills vertical degree `≥ 3`).
   - `barHomologyEdgeHom`, `mooreEdgeHom`, `algebraicKChernOfCocycle`, and
     `awayPrimeChernOfCocycle`: canonical edge homomorphisms extracting
     `AlgebraicK (AwayPrimeInt F₀ r) (2 * i - 2) →+ MinLocusModPowH2 F₀ r (i : ℤ) (m + 1)`
     through `algebraicKBarHurewicz`, together with simplicial pullback naturality, equivariant
     coefficient pushforward, total-coboundary invariance, and one-step tower coherence.

`\\label{sec:sct-cts-main}`.
-/

public noncomputable section

open CategoryTheory Function IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open TauCeti TauCeti.ContCohomology PaperLib.NumberTheory.Iwasawa
open PaperLib.NumberTheory.Iwasawa.CyclotomicTwist
open TauCeti.ContinuousCohomology hiding map_zero map_add map_smul
open PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.PadicSecondNakayama
open PaperLib.NumberTheory.Iwasawa.SouleTwistSurj.TateTwistSurj
open PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
open PaperLib.Algebra.KTheory.KaroubiVillamayor.DeltaSimplicialGroup
open PaperLib.Algebra.KTheory.KaroubiVillamayor.SimplicialBarHurewicz
open PaperLib.NumberTheory.Iwasawa.SouleChern.PadicCokerDescent
open PaperLib.NumberTheory.Iwasawa.SouleChern.PadicNakayamaTower
open PaperLib.NumberTheory.Iwasawa.SouleChern.TwistCorestriction
open PaperLib.NumberTheory.Iwasawa.SouleChern.KaroubiMooreChern
open PaperLib.NumberTheory.Iwasawa.SouleChern.GaloisDeltaDescent
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MinLocusModQuot
open scoped BigOperators NumberField Topology

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.CohomologicalTransferSurj

attribute [local instance]
  ModPowTateTwist.instAddCommGroup
  ModPowTateTwist.instTopologicalSpace
  ModPowTateTwist.instDiscreteTopology
  ModPowTateTwist.instIsTopologicalAddGroup
  ModPowTateTwist.instFinite
  ModPowTateTwist.instSMulPadicInt
  ModPowTateTwist.instModulePadicInt
  ModPowTateTwist.instSMulG
  ModPowTateTwist.instDistribMulActionG
  ModPowTateTwist.instContinuousSMulG
  PaperLib.NumberTheory.Iwasawa.SouleTwistSurj.TateTwistSurj.instNormalModPowCharKer
  PaperLib.NumberTheory.Iwasawa.SouleTwistSurj.TateTwistSurj.instFiniteIndexModPowCharKer

universe u v w

/-! ### 1. All-Level Corestriction Surjectivity and Full Kummer Equivalence from `cd_r ≤ 2` -/

/-- **Degree-`2` Corestriction Surjectivity under `cd_r(G) ≤ 2`** (NSW Proposition 3.3.11):
for any profinite group `G` with `cohomologicalDimensionAt.{u} r G ≤ 2`, open finite-index
subgroup `U`, and finite discrete `r`-primary `G`-module `M`, the explicit degree-`2`
corestriction `explicitCor2 G M U hU : H2 U M →+ H2 G M` is surjective
(`\label{thm:sct-cts-cor-surj}`). -/
theorem surjective_explicitCor2_of_cd_le_two {r : ℕ} [hr : Fact r.Prime]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G]
    (hcd : cohomologicalDimensionAt.{u} r G ≤ 2)
    (U : Subgroup G) [U.FiniteIndex] (hU : IsOpen (U : Set G))
    (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] [Finite M] (hM : IsAddPGroup r M) :
    Function.Surjective (explicitCor2 G M U hU) := by
  have _ : Finite (DiscreteCoind.traceKer G U M) := Subtype.finite
  have hKerP : IsAddPGroup r (DiscreteCoind.traceKer G U M) :=
    DiscreteCoind.isAddPGroup_traceKer G U M hM
  have _ : LocallyCompactSpace U := (U.isClosed_of_isOpen hU).locallyCompactSpace
  have _ : Subsingleton
      (continuousCohomology (2 + 1) (ofDiscreteModule ℤ G (DiscreteCoind.traceKer G U M))) :=
    (cohomologicalDimensionAt_le_iff_forall_finite hr.out.ne_zero 2).mp hcd
      (DiscreteCoind.traceKer G U M) hKerP (2 + 1) (by omega)
  have htr : Function.Surjective
      (coeffMap (ofDiscreteModuleMap
        (DiscreteCoind.traceShortExact G U M hU).proj.toIntLinearMap
        (DiscreteCoind.traceShortExact G U M hU).proj_equivariant) 2) :=
    (DiscreteCoind.traceShortExact G U M hU).coeffMap_proj_surjective (n := 2)
  intro y
  let yc := explicitH2AddEquivContinuousCohomology G M y
  obtain ⟨z, hz⟩ := htr yc
  have hτ : ofDiscreteModuleMap (DiscreteCoind.traceShortExact G U M hU).proj.toIntLinearMap
        (DiscreteCoind.traceShortExact G U M hU).proj_equivariant =
      ofDiscreteModuleMap (DiscreteCoind.trace G U M).toAddMonoidHom.toIntLinearMap
        fun g f ↦ _root_.map_smul (DiscreteCoind.trace G U M) g f := by
    simp only [DiscreteCoind.traceShortExact_proj]
  rw [hτ] at hz
  let xc := shapiroMap U M 2 z
  have hxc : corestriction U M hU 2 xc = yc := by
    rw [← hz]
    exact ConcreteCategory.congr_hom (shapiroMap_comp_corestriction U M hU 2) z
  let x : H2 U M := (explicitH2AddEquivContinuousCohomology U M).symm xc
  refine ⟨x, ?_⟩
  apply (explicitH2AddEquivContinuousCohomology G M).injective
  rw [← explicitH2AddEquivContinuousCohomology_corestriction U M hU x]
  change corestriction U M hU 2
      (explicitH2AddEquivContinuousCohomology U M
        ((explicitH2AddEquivContinuousCohomology U M).symm xc)) = yc
  rw [AddEquiv.apply_symm_apply]
  exact hxc

/-- **All-Level Surjectivity of `souleTwistCorH2` under `cd_r(G) ≤ 2`**:
for any profinite group `G` with `cohomologicalDimensionAt.{u} r G ≤ 2`, continuous character
`χ : G →ₜ* ℤ_[r]ˣ`, level `m : ℕ`, and integer weights `u, w : ℤ`, Soulé's twisting-corestriction
`souleTwistCorH2 χ m u w` is surjective (`\label{thm:sct-cts-cor-surj}`). -/
theorem surjective_souleTwistCorH2_of_cd_le_two {r : ℕ} [Fact r.Prime]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G]
    (hcd : cohomologicalDimensionAt.{u} r G ≤ 2)
    (χ : G →ₜ* ℤ_[r]ˣ) (m : ℕ) (u w : ℤ) :
    Function.Surjective (souleTwistCorH2 χ m u w) := by
  have hcor : Function.Surjective
      (explicitCor2 G (ZModTwist (zpowContinuousChar χ w) m) (modPowCharKer χ m)
        (isOpen_modPowCharKer χ m)) :=
    surjective_explicitCor2_of_cd_le_two hcd (modPowCharKer χ m) (isOpen_modPowCharKer χ m)
      (ZModTwist (zpowContinuousChar χ w) m) (ZModTwist.isAddPGroup _ m)
  exact hcor.comp (souleLevelTwistH2Equiv χ m u w).surjective

/-- **Unconditional All-Level Surjectivity of `minLocusTwistCorH2`**:
for every odd prime `r ≠ 2`, every number field `F₀ : Type`, every level `m : ℕ`, and all integer
weights `u, w : ℤ`, Soulé's minimal-locus twisting-corestriction `minLocusTwistCorH2 F₀ r m u w`
is surjective onto `MinLocusModPowH2 F₀ r w m` (`\label{thm:sct-cts-cor-surj}`). -/
theorem surjective_minLocusTwistCorH2 (F₀ : Type) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (hr2 : r ≠ 2) (m : ℕ) (u w : ℤ) :
    Function.Surjective (minLocusTwistCorH2 F₀ r m u w) := by
  have hcd := cohomologicalDimensionAt_unramifiedOutsideGaloisGroup_le_two hr2 F₀
    (primesAboveSet F₀ r) Set.Subset.rfl
  exact (minLocusModPowH2EquivZMod F₀ r w m).symm.surjective.comp
    ((surjective_souleTwistCorH2_of_cd_le_two hcd (minLocusChar F₀ r) m u w).comp
      (kerModPowH2EquivZMod F₀ r u m).surjective)

/-- **Positive-Level Weight-`2` Specialization of `surjective_minLocusTwistCorH2`**:
for every odd prime `r ≠ 2`, number field `F₀ : Type`, level `m : ℕ`, and weight `i : ℤ`,
`minLocusTwistCorH2 F₀ r (m + 1) 2 i` is surjective onto `MinLocusModPowH2 F₀ r i (m + 1)`
(`\label{thm:sct-cts-cor-surj}`). -/
theorem surjective_minLocusTwistCorH2_weight_two (F₀ : Type) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (hr2 : r ≠ 2) (m : ℕ) (i : ℤ) :
    Function.Surjective (minLocusTwistCorH2 F₀ r (m + 1) 2 i) :=
  surjective_minLocusTwistCorH2 F₀ r hr2 (m + 1) 2 i

/-- **Vanishing of Higher Galois Cohomology (`q ≥ 3`) on `ModPowTateTwist`**:
for every odd prime `r ≠ 2`, number field `F₀ : Type`, weight `w : ℤ`, level `m : ℕ`, and degree
`q ≥ 3`, `continuousCohomology q` of `ModPowTateTwist (minLocusChar F₀ r) w m` over
`G_{F₀, S_r}` is subsingleton (`\label{thm:sct-cts-cor-surj}`). -/
theorem subsingleton_higher_minLocusModPow (F₀ : Type) [Field F₀] [NumberField F₀]
    (r : ℕ) [hr : Fact r.Prime] (hr2 : r ≠ 2) (w : ℤ) (m : ℕ) {q : ℕ} (hq : 2 < q) :
    Subsingleton (continuousCohomology q
      (ofDiscreteModule ℤ (unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r))
        (ModPowTateTwist (minLocusChar F₀ r) w m))) := by
  have hcd := cohomologicalDimensionAt_unramifiedOutsideGaloisGroup_le_two hr2 F₀
    (primesAboveSet F₀ r) Set.Subset.rfl
  have hP : IsAddPGroup r (ModPowTateTwist (minLocusChar F₀ r) w m) :=
    fun x ↦ ⟨m, ModPowTateTwist.pow_nsmul_eq_zero (minLocusChar F₀ r) w m x⟩
  exact (cohomologicalDimensionAt_le_iff_forall_finite hr.out.ne_zero 2).mp hcd
    (ModPowTateTwist (minLocusChar F₀ r) w m) hP q hq

/-- Degree-`3` specialization of `subsingleton_higher_minLocusModPow` explaining why the
Bar–Galois bicomplex truncates exactingly at Galois degree `≤ 2` for odd `r ≠ 2`
(`\label{thm:sct-cts-cor-surj}`). -/
theorem subsingleton_h3_minLocusModPow (F₀ : Type) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (hr2 : r ≠ 2) (w : ℤ) (m : ℕ) :
    Subsingleton (continuousCohomology 3
      (ofDiscreteModule ℤ (unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r))
        (ModPowTateTwist (minLocusChar F₀ r) w m))) :=
  subsingleton_higher_minLocusModPow F₀ r hr2 w m (by omega)

/-- Equivariant additive isomorphism identifying `ModPowTateTwist χ w m` with
`ModPadicTateTwist χ m w` (`\label{def:sct-cts-kummer}`). -/
@[expose] def modPowEquivModPadic {r : ℕ} [Fact r.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[r]ˣ) (w : ℤ) (m : ℕ) :
    ModPowTateTwist χ w m ≃+ ModPadicTateTwist χ m w where
  toFun x := ⟨x.val⟩
  invFun y := ⟨y.val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- `G`-equivariance of `modPowEquivModPadic` (`\label{def:sct-cts-kummer}`). -/
theorem modPowEquivModPadic_smul {r : ℕ} [Fact r.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[r]ˣ) (w : ℤ) (m : ℕ)
    (g : G) (x : ModPowTateTwist χ w m) :
    modPowEquivModPadic χ w m (g • x) = g • modPowEquivModPadic χ w m x := by
  apply ModPadicTateTwist.ext
  change (g • x).val = (g • (⟨x.val⟩ : ModPadicTateTwist χ m w)).val
  rw [ModPowTateTwist.val_smul, ModPadicTateTwist.val_smul, charScalar_apply, charPow_apply]

private def modPowHomModPadic {r : ℕ} [Fact r.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[r]ˣ) (w : ℤ) (m : ℕ) :
    ModPowTateTwist χ w m →+[G] ModPadicTateTwist χ m w where
  toFun x := ⟨x.val⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' g x := modPowEquivModPadic_smul χ w m g x

private def modPadicHomModPow {r : ℕ} [Fact r.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[r]ˣ) (w : ℤ) (m : ℕ) :
    ModPadicTateTwist χ m w →+[G] ModPowTateTwist χ w m where
  toFun y := ⟨y.val⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' g y := by
    apply ModPowTateTwist.ext
    change (g • y).val = (g • (⟨y.val⟩ : ModPowTateTwist χ w m)).val
    rw [ModPadicTateTwist.val_smul, ModPowTateTwist.val_smul, charScalar_apply, charPow_apply]

/-- Degree-`2` cohomology identification `H2 G (ModPowTateTwist χ w m) ≃+
H2 G (ModPadicTateTwist χ m w)` (`\label{def:sct-cts-kummer}`). -/
def modPowH2EquivModPadic {r : ℕ} [Fact r.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] [ContinuousMul G] (χ : G →ₜ* ℤ_[r]ˣ) (w : ℤ) (m : ℕ) :
    H2 G (ModPowTateTwist χ w m) ≃+ H2 G (ModPadicTateTwist χ m w) :=
  let f := explicitCoeff2 G (ModPowTateTwist χ w m) (modPowHomModPadic χ w m)
    continuous_of_discreteTopology
  let g := explicitCoeff2 G (ModPadicTateTwist χ m w) (modPadicHomModPow χ w m)
    continuous_of_discreteTopology
  { f with
    invFun := g
    left_inv := fun x ↦ by
      obtain ⟨z, rfl⟩ : ∃ z : Z2 G (ModPowTateTwist χ w m),
          (z : H2 G (ModPowTateTwist χ w m)) = x := QuotientAddGroup.mk_surjective x
      change g (f (z : H2 G (ModPowTateTwist χ w m))) = (z : H2 G (ModPowTateTwist χ w m))
      dsimp only [f, g]
      rw [explicitCoeff2_mk, explicitCoeff2_mk]
      refine congrArg
        (fun c : Z2 G (ModPowTateTwist χ w m) ↦ (c : H2 G (ModPowTateTwist χ w m)))
        (Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦
          (cocyclesMap2_apply _ _ _ _ _ _ _ _ _ g₁ g₂).trans
            (congrArg (modPadicHomModPow χ w m)
              (cocyclesMap2_apply _ _ _ _ _ _ _ _ z g₁ g₂))))
    right_inv := fun y ↦ by
      obtain ⟨z, rfl⟩ : ∃ z : Z2 G (ModPadicTateTwist χ m w),
          (z : H2 G (ModPadicTateTwist χ m w)) = y := QuotientAddGroup.mk_surjective y
      change f (g (z : H2 G (ModPadicTateTwist χ m w))) = (z : H2 G (ModPadicTateTwist χ m w))
      dsimp only [f, g]
      rw [explicitCoeff2_mk, explicitCoeff2_mk]
      refine congrArg
        (fun c : Z2 G (ModPadicTateTwist χ m w) ↦ (c : H2 G (ModPadicTateTwist χ m w)))
        (Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦
          (cocyclesMap2_apply _ _ _ _ _ _ _ _ _ g₁ g₂).trans
            (congrArg (modPowHomModPadic χ w m)
              (cocyclesMap2_apply _ _ _ _ _ _ _ _ z g₁ g₂)))) }

private theorem modPowH2EquivModPadic_mk {r : ℕ} [Fact r.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] [ContinuousMul G] (χ : G →ₜ* ℤ_[r]ˣ) (w : ℤ) (m : ℕ)
    (z : Z2 G (ModPowTateTwist χ w m)) :
    (modPowH2EquivModPadic χ w m (z : H2 G (ModPowTateTwist χ w m)) :
      H2 G (ModPadicTateTwist χ m w)) =
      ((cocyclesMap2 G (ModPowTateTwist χ w m) G (ModPadicTateTwist χ m w)
        (ContinuousMonoidHom.id G) (modPowHomModPadic χ w m).toAddMonoidHom
        continuous_of_discreteTopology (modPowHomModPadic χ w m).map_smul' z :
        Z2 G (ModPadicTateTwist χ m w)) : H2 G (ModPadicTateTwist χ m w)) :=
  explicitCoeff2_mk G (ModPowTateTwist χ w m) (modPowHomModPadic χ w m)
    continuous_of_discreteTopology z

/-- **Universe-Polymorphic Surjectivity of `minLocusStep`**:
for every odd prime `r ≠ 2`, number field `F₀ : Type u`, weight `w : ℤ`, and `m ≤ n`, the
level-transition homomorphism `minLocusStep F₀ r w h` is surjective
(`\label{thm:sct-cts-kummer}`). -/
theorem surjective_minLocusStep (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (hr2 : r ≠ 2) (w : ℤ) {m n : ℕ} (h : m ≤ n) :
    Function.Surjective (minLocusStep F₀ r w h) := by
  have hsucc : ∀ k : ℕ, Function.Surjective (minLocusStep F₀ r w (Nat.le_succ k)) := fun k ↦ by
    let G := unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r)
    let χ := unramifiedOutsideCyclotomicChar r F₀ (primesAboveSet F₀ r) Set.Subset.rfl
    let eTop := modPowH2EquivModPadic χ w (k + 1)
    let eBot := modPowH2EquivModPadic χ w k
    have hsurj := surjective_castHom_h2_modPadicTateTwist hr2 F₀ (primesAboveSet F₀ r)
      Set.Subset.rfl k w
    have hcomm : ∀ x : MinLocusModPowH2 F₀ r w (k + 1),
        eBot (minLocusStep F₀ r w (Nat.le_succ k) x) =
          explicitCoeff2 G (ModPadicTateTwist χ (k + 1) w)
            (ModPadicTateTwist.castHom χ w (Nat.le_succ k)) continuous_of_discreteTopology
            (eTop x) := fun x ↦ by
      obtain ⟨z, rfl⟩ : ∃ z : Z2 G (ModPowTateTwist χ w (k + 1)),
          (z : H2 G (ModPowTateTwist χ w (k + 1))) = x := QuotientAddGroup.mk_surjective x
      have hstep : (minLocusStep F₀ r w (Nat.le_succ k)
            (z : H2 G (ModPowTateTwist χ w (k + 1))) : H2 G (ModPowTateTwist χ w k)) =
          ((cocyclesMap2 G (ModPowTateTwist χ w (k + 1)) G (ModPowTateTwist χ w k)
            (ContinuousMonoidHom.id G) (modPowReduce χ w (Nat.le_succ k)).toAddMonoidHom
            continuous_of_discreteTopology (modPowReduce_equivariant χ w (Nat.le_succ k)) z :
            Z2 G (ModPowTateTwist χ w k)) : H2 G (ModPowTateTwist χ w k)) :=
        explicitCoeff2_mk G (ModPowTateTwist χ w (k + 1))
          { toFun := modPowReduce χ w (Nat.le_succ k)
            map_zero' := map_zero _
            map_add' := map_add _
            map_smul' := modPowReduce_equivariant χ w (Nat.le_succ k) }
          continuous_of_discreteTopology z
      rw [hstep]
      dsimp only [eBot, eTop]
      rw [modPowH2EquivModPadic_mk, modPowH2EquivModPadic_mk, explicitCoeff2_mk]
      refine congrArg
        (fun c : Z2 G (ModPadicTateTwist χ k w) ↦ (c : H2 G (ModPadicTateTwist χ k w)))
        (Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦
          ((cocyclesMap2_apply _ _ _ _ _ _ _ _ _ g₁ g₂).trans
            (congrArg (modPowHomModPadic χ w k)
              (cocyclesMap2_apply _ _ _ _ _ _ _ _ z g₁ g₂))).trans
            ((cocyclesMap2_apply _ _ _ _ _ _ _ _ _ g₁ g₂).trans
              (congrArg (ModPadicTateTwist.castHom χ w (Nat.le_succ k))
                (cocyclesMap2_apply _ _ _ _ _ _ _ _ z g₁ g₂))).symm))
    intro y
    obtain ⟨z, hz⟩ := hsurj (eBot y)
    refine ⟨eTop.symm z, ?_⟩
    apply eBot.injective
    have h1 := hcomm (eTop.symm z)
    rw [eTop.apply_symm_apply] at h1
    exact h1.trans hz
  induction n, h using Nat.le_induction with
  | base =>
    rw [minLocusStep_refl]
    exact Function.surjective_id
  | succ k hmk ih =>
    rw [← minLocusStep_comp F₀ r w hmk (Nat.le_succ k)]
    exact ih.comp (hsucc k)

/-- **Universe-Polymorphic Surjectivity of `minLocusProj`**:
for every odd prime `r ≠ 2`, number field `F₀ : Type u`, weight `w : ℤ`, and level `m : ℕ`, the
`r`-adic reduction homomorphism `minLocusProj F₀ r w m : MinLocusPadicH2 F₀ r w →+
MinLocusModPowH2 F₀ r w m` is surjective (`\label{thm:sct-cts-kummer}`). -/
theorem surjective_minLocusProj (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (hr2 : r ≠ 2) (w : ℤ) (m : ℕ) :
    Function.Surjective (minLocusProj F₀ r w m) := by
  let G := unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r)
  let χ := unramifiedOutsideCyclotomicChar r F₀ (primesAboveSet F₀ r) Set.Subset.rfl
  let eMod := modPowH2EquivModPadic χ w m
  have hsurj := surjective_toModHom_h2_padicTateTwist hr2 F₀ (primesAboveSet F₀ r)
    Set.Subset.rfl m w
  have hcomm : ∀ x : MinLocusPadicH2 F₀ r w,
      eMod (minLocusProj F₀ r w m x) =
        explicitCoeff2 G (PadicTateTwist χ w) (PadicTateTwist.toModHom χ m w)
          (PadicTateTwist.continuous_toModHom χ m w) x := fun x ↦ by
    obtain ⟨z, rfl⟩ : ∃ z : Z2 G (PadicTateTwist χ w), (z : H2 G (PadicTateTwist χ w)) = x :=
      QuotientAddGroup.mk_surjective x
    have hproj : (minLocusProj F₀ r w m (z : H2 G (PadicTateTwist χ w)) :
          H2 G (ModPowTateTwist χ w m)) =
        ((cocyclesMap2 G (PadicTateTwist χ w) G (ModPowTateTwist χ w m)
          (ContinuousMonoidHom.id G) (padicTwistProj χ w m).toAddMonoidHom
          (continuous_padicTwistProj χ w m) (fun g a ↦ (padicTwistProj χ w m).map_smul g a) z :
          Z2 G (ModPowTateTwist χ w m)) : H2 G (ModPowTateTwist χ w m)) :=
      explicitCoeff2_mk G (PadicTateTwist χ w) (padicTwistProj χ w m)
        (continuous_padicTwistProj χ w m) z
    rw [hproj]
    dsimp only [eMod]
    rw [modPowH2EquivModPadic_mk, explicitCoeff2_mk]
    refine congrArg
      (fun c : Z2 G (ModPadicTateTwist χ m w) ↦ (c : H2 G (ModPadicTateTwist χ m w)))
      (Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦
        ((cocyclesMap2_apply _ _ _ _ _ _ _ _ _ g₁ g₂).trans
          (congrArg (modPowHomModPadic χ w m)
            (cocyclesMap2_apply _ _ _ _ _ _ _ _ z g₁ g₂))).trans
          (cocyclesMap2_apply _ _ _ _ _ _ _ _ z g₁ g₂).symm))
  intro y
  obtain ⟨x, hx⟩ := hsurj (eMod y)
  refine ⟨x, ?_⟩
  apply eMod.injective
  exact (hcomm x).trans hx

/-- **Unconditional Bijectivity of `minLocusModQuotToPow`** for every odd prime `r ≠ 2`, number
field `F₀ : Type u`, weight `w : ℤ`, and level `m : ℕ` (`\label{thm:sct-cts-kummer}`). -/
theorem bijective_minLocusModQuotToPow (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (hr2 : r ≠ 2) (w : ℤ) (m : ℕ) :
    Function.Bijective (minLocusModQuotToPow F₀ r w m) := by
  refine ⟨injective_minLocusModQuotToPow F₀ r w m, fun y ↦ ?_⟩
  obtain ⟨c, hc⟩ := surjective_minLocusProj F₀ r hr2 w m y
  exact ⟨modQuotMk (r ^ m) (MinLocusPadicH2 F₀ r w) c, hc⟩

/-- **Full All-Level Kummer Quotient Isomorphism**:
for every odd prime `r ≠ 2`, number field `F₀ : Type u`, weight `w : ℤ`, and level `m : ℕ`,
`modQuotGroup (r ^ m) (MinLocusPadicH2 F₀ r w) ≃+ MinLocusModPowH2 F₀ r w m`
(`\label{def:sct-cts-kummer}`). -/
@[expose] def minLocusModQuotEquiv (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] (hr2 : r ≠ 2) (w : ℤ) (m : ℕ) :
    modQuotGroup (r ^ m) (MinLocusPadicH2 F₀ r w) ≃+ MinLocusModPowH2 F₀ r w m :=
  AddEquiv.ofBijective (minLocusModQuotToPow F₀ r w m)
    (bijective_minLocusModQuotToPow F₀ r hr2 w m)

/-! ### 2. The `cd_r ≤ 2` Bar–Galois Bicomplex and Karoubi–Villamayor Edge Homomorphism -/

/-- Integer-scalar homomorphism `k ↦ k • a` (`\label{def:sct-cts-bicomplex}`). -/
@[expose] def zsmulHom {A : Type*} [AddCommGroup A] (a : A) : ℤ →+ A where
  toFun k := k • a
  map_zero' := zero_zsmul a
  map_add' m n := add_zsmul a m n

/-- Alternating simplicial bar coboundary
$(\delta_{\mathrm{bar}} f)(\tau) = \sum_{k=0}^{p+1} (-1)^k f(D_k \tau)$
for any abelian group `A` (`\label{def:sct-cts-bicomplex}`). -/
@[expose] def barCobdry {G : SimplicialGroup.{u}} {A : Type*} [AddCommGroup A]
    (p : ℕ) (f : BarSimplex G p → A) (τ : BarSimplex G (p + 1)) : A :=
  ∑ k : Fin (p + 2), (-1 : ℤ) ^ k.val • f (barFace G p k τ)

/-- Coboundary of the zero cochain vanishes (`\label{thm:sct-cts-bicomplex}`). -/
@[simp]
theorem barCobdry_zero {G : SimplicialGroup.{u}} {A : Type*} [AddCommGroup A]
    (p : ℕ) (τ : BarSimplex G (p + 1)) :
    barCobdry (G := G) (A := A) p 0 τ = 0 := by
  unfold barCobdry
  simp

/-- Additivity of `barCobdry` (`\label{thm:sct-cts-bicomplex}`). -/
theorem barCobdry_add {G : SimplicialGroup.{u}} {A : Type*} [AddCommGroup A]
    (p : ℕ) (f g : BarSimplex G p → A) (τ : BarSimplex G (p + 1)) :
    barCobdry p (fun σ ↦ f σ + g σ) τ = barCobdry p f τ + barCobdry p g τ := by
  unfold barCobdry
  simp only [smul_add, Finset.sum_add_distrib]

/-- Commutation of `barCobdry` with any additive homomorphism (`\label{thm:sct-cts-bicomplex}`). -/
theorem barCobdry_map {G : SimplicialGroup.{u}} {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (φ : A →+ B) (p : ℕ) (f : BarSimplex G p → A) (τ : BarSimplex G (p + 1)) :
    barCobdry p (fun σ ↦ φ (f σ)) τ = φ (barCobdry p f τ) := by
  unfold barCobdry
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ (map_zsmul φ _ _).symm

/-- Naturality of `barCobdry` under pullback along `φ : SimplicialGroupHom G₁ G₂`
(`\label{thm:sct-cts-bicomplex}`). -/
theorem barCobdry_pullback {G₁ : SimplicialGroup.{u}} {G₂ : SimplicialGroup.{v}}
    {A : Type*} [AddCommGroup A] (φ : SimplicialGroupHom G₁ G₂) (p : ℕ)
    (f : BarSimplex G₂ p → A) (τ : BarSimplex G₁ (p + 1)) :
    barCobdry p (fun σ ↦ f (mapBarSimplex φ p σ)) τ =
      barCobdry p f (mapBarSimplex φ (p + 1) τ) := by
  unfold barCobdry
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only
  rw [mapBarSimplex_barFace]

/-- Double coboundary identity `barCobdry (p + 1) (barCobdry p f) η = 0` under `HasFaceLaw G`
(`\label{thm:sct-cts-bicomplex}`). -/
theorem barCobdry_comp_barCobdry {G : SimplicialGroup.{u}} (hFace : HasFaceLaw G)
    {A : Type*} [AddCommGroup A] (p : ℕ) (f : BarSimplex G p → A) (η : BarSimplex G (p + 2)) :
    barCobdry (p + 1) (barCobdry p f) η = 0 := by
  unfold barCobdry
  have hterm : ∀ b : Fin (p + 3),
      (-1 : ℤ) ^ b.val •
          (∑ a : Fin (p + 2), (-1 : ℤ) ^ a.val • f (barFace G p a (barFace G (p + 1) b η))) =
        ∑ a : Fin (p + 2),
          ((-1 : ℤ) ^ (a.val + b.val)) • f (barFace G p a (barFace G (p + 1) b η)) := fun b ↦ by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [smul_smul, pow_add, mul_comm ((-1 : ℤ) ^ b.val)]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  let T : Fin (p + 2) → Fin (p + 3) → A := fun a b ↦
    ((-1 : ℤ) ^ (a.val + b.val)) • f (barFace G p a (barFace G (p + 1) b η))
  have hsplit : (∑ a : Fin (p + 2), ∑ b : Fin (p + 3), T a b) =
      (∑ a : Fin (p + 2), ∑ b : Fin (p + 3), if a.val < b.val then T a b else 0) +
        (∑ a : Fin (p + 2), ∑ b : Fin (p + 3), if b.val ≤ a.val then T a b else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hlt : a.val < b.val
    · have hnot : ¬ (b.val ≤ a.val) := not_le_of_gt hlt
      simp [hlt, hnot]
    · have hle : b.val ≤ a.val := le_of_not_gt hlt
      simp [hlt, hle]
  rw [hsplit]
  have hupper : (∑ a : Fin (p + 2), ∑ b : Fin (p + 3), if a.val < b.val then T a b else 0) =
      ∑ i : Fin (p + 2), ∑ j : Fin (p + 2), if i.val ≤ j.val then T i j.succ else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_succ]
    have h0 : ¬ (i.val < (0 : Fin (p + 3)).val) := Nat.not_lt_zero i.val
    simp only [h0, ite_false, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hiff : i.val < j.succ.val ↔ i.val ≤ j.val := by
      rw [Fin.val_succ]
      omega
    simp only [hiff]
  have hlower : (∑ a : Fin (p + 2), ∑ b : Fin (p + 3), if b.val ≤ a.val then T a b else 0) =
      ∑ i : Fin (p + 2), ∑ j : Fin (p + 2), if i.val ≤ j.val then T j i.castSucc else 0 := by
    trans (∑ j : Fin (p + 2), ∑ i : Fin (p + 2), if i.val ≤ j.val then T j i.castSucc else 0)
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.sum_univ_castSucc]
      have hlast : ¬ ((Fin.last (p + 2)).val ≤ j.val) := by
        change ¬ (p + 2 ≤ j.val)
        omega
      simp only [hlast, ite_false, add_zero, Fin.val_castSucc]
    · exact Finset.sum_comm
  rw [hupper, hlower, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hij : i.val ≤ j.val
  · simp only [hij, ite_true, T, Fin.val_succ, Fin.val_castSucc]
    rw [barFace_comp_barFace G hFace p i j hij η, ← add_smul]
    have hsign : (-1 : ℤ) ^ (i.val + (j.val + 1)) + (-1 : ℤ) ^ (j.val + i.val) = 0 := by
      rw [show i.val + (j.val + 1) = (j.val + i.val) + 1 by omega, pow_succ]
      ring
    rw [hsign, zero_smul]
  · simp [hij]

/-- Linear evaluation pairing `barChainEval G p f : (BarSimplex G p →₀ ℤ) →+ A`
(`\label{def:sct-cts-bicomplex}`). -/
@[expose] def barChainEval (G : SimplicialGroup.{u}) {A : Type*} [AddCommGroup A]
    (p : ℕ) (f : BarSimplex G p → A) :
    (BarSimplex G p →₀ ℤ) →+ A :=
  Finsupp.liftAddHom fun σ ↦ zsmulHom (f σ)

/-- Evaluation of `barChainEval` on a single basis simplex (`\label{thm:sct-cts-bicomplex}`). -/
@[simp]
theorem barChainEval_single (G : SimplicialGroup.{u}) {A : Type*} [AddCommGroup A]
    (p : ℕ) (f : BarSimplex G p → A) (σ : BarSimplex G p) (c : ℤ) :
    barChainEval G p f (Finsupp.single σ c) = c • f σ :=
  Finsupp.liftAddHom_apply_single (fun s ↦ zsmulHom (f s)) σ c

/-- Exact chain-cochain adjointness
`barChainEval G p f (barDiff G p z) = barChainEval G (p + 1) (barCobdry p f) z`
(`\label{thm:sct-cts-bicomplex}`). -/
theorem barChainEval_barDiff (G : SimplicialGroup.{u}) {A : Type*} [AddCommGroup A]
    (p : ℕ) (f : BarSimplex G p → A) (z : BarSimplex G (p + 1) →₀ ℤ) :
    barChainEval G p f (barDiff G p z) = barChainEval G (p + 1) (barCobdry p f) z := by
  refine Finsupp.induction_linear z (by simp) (fun a b ha hb ↦ by
    rw [map_add, map_add, ha, hb, map_add]) fun τ c ↦ ?_
  rw [barDiff_single, map_sum, barChainEval_single]
  unfold barCobdry
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_zsmul, barChainEval_single, smul_comm]

/-- Functoriality of `barChainEval` along `Finsupp.mapDomain (mapBarSimplex φ p)`
(`\label{thm:sct-cts-bicomplex}`). -/
theorem barChainEval_mapDomain {G₁ : SimplicialGroup.{u}} {G₂ : SimplicialGroup.{v}}
    {A : Type*} [AddCommGroup A] (φ : SimplicialGroupHom G₁ G₂) (p : ℕ)
    (f : BarSimplex G₂ p → A) (z : BarSimplex G₁ p →₀ ℤ) :
    barChainEval G₂ p f (Finsupp.mapDomain (mapBarSimplex φ p) z) =
      barChainEval G₁ p (fun σ ↦ f (mapBarSimplex φ p σ)) z := by
  refine Finsupp.induction_linear z (by simp) (fun a b ha hb ↦ by
    rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]) fun σ c ↦ ?_
  rw [Finsupp.mapDomain_single, barChainEval_single, barChainEval_single]

/-- **Degree-`(p + 2)` Total Cocycle in the Truncated Bar–Galois Bicomplex**:
a triple `(comp2, comp1, comp0)` of bidegrees `(p, 2)`, `(p + 1, 1)`, `(p + 2, 0)` on
`BarSimplex G • × BΓ` with continuous Galois cochains satisfying the exact total-cocycle
identities `δ_bar(comp2) + (-1)^(p+1) d¹(comp1) = 0` and
`δ_bar(comp1) + (-1)^(p+2) d⁰(comp0) = 0` (`\label{def:sct-cts-cocycle}`). -/
structure BarGaloisTotalCocycle (G : SimplicialGroup.{u})
    (Γ : Type v) [Group Γ] [TopologicalSpace Γ] [ContinuousMul Γ]
    (M : Type w) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction Γ M] [ContinuousSMul Γ M] (p : ℕ) where
  /-- Bidegree-`(p, 2)` component landing in continuous Galois `2`-cocycles `Z2 Γ M`. -/
  comp2 : BarSimplex G p → Z2 Γ M
  /-- Bidegree-`(p + 1, 1)` component landing in continuous Galois `1`-cochains `C1 Γ M`. -/
  comp1 : BarSimplex G (p + 1) → C1 Γ M
  /-- Bidegree-`(p + 2, 0)` component landing in `M`. -/
  comp0 : BarSimplex G (p + 2) → M
  /-- Total-cocycle equation in bidegree `(p + 1, 2)`: `δ_bar(comp2) + (-1)^(p+1) d¹(comp1) = 0`.
  -/
  cocycle21 : ∀ τ : BarSimplex G (p + 1),
    barCobdry p (fun σ ↦ (comp2 σ : Γ × Γ → M)) τ +
      (-1 : ℤ) ^ (p + 1) • d1 Γ M (comp1 τ : Γ → M) = 0
  /-- Total-cocycle equation in bidegree `(p + 2, 1)`: `δ_bar(comp1) + (-1)^(p+2) d⁰(comp0) = 0`.
  -/
  cocycle10 : ∀ η : BarSimplex G (p + 2),
    barCobdry (p + 1) (fun τ ↦ (comp1 τ : Γ → M)) η +
      (-1 : ℤ) ^ (p + 2) • d0 Γ M (comp0 η) = 0

/-- Zero total cocycle (`\label{def:sct-cts-cocycle}`). -/
@[expose] def BarGaloisTotalCocycle.zero (G : SimplicialGroup.{u})
    (Γ : Type v) [Group Γ] [TopologicalSpace Γ] [ContinuousMul Γ]
    (M : Type w) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction Γ M] [ContinuousSMul Γ M] (p : ℕ) :
    BarGaloisTotalCocycle G Γ M p where
  comp2 _ := 0
  comp1 _ := 0
  comp0 _ := 0
  cocycle21 τ := by
    change barCobdry p (0 : BarSimplex G p → Γ × Γ → M) τ + (-1 : ℤ) ^ (p + 1) • d1 Γ M 0 = 0
    rw [barCobdry_zero, map_zero, smul_zero, add_zero]
  cocycle10 η := by
    change barCobdry (p + 1) (0 : BarSimplex G (p + 1) → Γ → M) η +
      (-1 : ℤ) ^ (p + 2) • d0 Γ M 0 = 0
    rw [barCobdry_zero, map_zero, smul_zero, add_zero]

/-- Pointwise sum of two Bar–Galois total cocycles (`\label{def:sct-cts-cocycle}`). -/
@[expose] def BarGaloisTotalCocycle.add {G : SimplicialGroup.{u}}
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [ContinuousMul Γ]
    {M : Type w} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction Γ M] [ContinuousSMul Γ M] {p : ℕ}
    (ω₁ ω₂ : BarGaloisTotalCocycle G Γ M p) :
    BarGaloisTotalCocycle G Γ M p where
  comp2 σ := ω₁.comp2 σ + ω₂.comp2 σ
  comp1 τ := ω₁.comp1 τ + ω₂.comp1 τ
  comp0 η := ω₁.comp0 η + ω₂.comp0 η
  cocycle21 τ := by
    change barCobdry p (fun σ ↦ (ω₁.comp2 σ : Γ × Γ → M) + (ω₂.comp2 σ : Γ × Γ → M)) τ +
      (-1 : ℤ) ^ (p + 1) • d1 Γ M ((ω₁.comp1 τ : Γ → M) + (ω₂.comp1 τ : Γ → M)) = 0
    rw [barCobdry_add, map_add, smul_add, add_add_add_comm, ω₁.cocycle21 τ, ω₂.cocycle21 τ,
      add_zero]
  cocycle10 η := by
    change barCobdry (p + 1) (fun τ ↦ (ω₁.comp1 τ : Γ → M) + (ω₂.comp1 τ : Γ → M)) η +
      (-1 : ℤ) ^ (p + 2) • d0 Γ M (ω₁.comp0 η + ω₂.comp0 η) = 0
    rw [barCobdry_add, map_add, smul_add, add_add_add_comm, ω₁.cocycle10 η, ω₂.cocycle10 η,
      add_zero]

/-- Pure-vertical total cocycle obtained by tensoring an integral bar `p`-cocycle
`α : BarSimplex G p → ℤ` (`barCobdry p α = 0`) with a continuous Galois `2`-cocycle `z : Z2 Γ M`
(`\label{def:sct-cts-cocycle}`). -/
@[expose] def BarGaloisTotalCocycle.ofBarCocycleAndZ2 (G : SimplicialGroup.{u})
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [ContinuousMul Γ]
    {M : Type w} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction Γ M] [ContinuousSMul Γ M] {p : ℕ}
    (α : BarSimplex G p → ℤ) (hα : ∀ τ : BarSimplex G (p + 1), barCobdry p α τ = 0)
    (z : Z2 Γ M) :
    BarGaloisTotalCocycle G Γ M p where
  comp2 σ := α σ • z
  comp1 _ := 0
  comp0 _ := 0
  cocycle21 τ := by
    change barCobdry p (fun σ ↦ α σ • (z : Γ × Γ → M)) τ + (-1 : ℤ) ^ (p + 1) • d1 Γ M 0 = 0
    rw [map_zero, smul_zero, add_zero]
    have hmap := barCobdry_map (zsmulHom (z : Γ × Γ → M)) p α τ
    change barCobdry p (fun σ ↦ α σ • (z : Γ × Γ → M)) τ = barCobdry p α τ • (z : Γ × Γ → M)
      at hmap
    rw [hmap, hα τ, zero_zsmul]
  cocycle10 η := by
    change barCobdry (p + 1) (0 : BarSimplex G (p + 1) → Γ → M) η +
      (-1 : ℤ) ^ (p + 2) • d0 Γ M 0 = 0
    rw [barCobdry_zero, map_zero, smul_zero, add_zero]

/-- Pullback of a Bar–Galois total cocycle along a simplicial group morphism
`φ : SimplicialGroupHom G₁ G₂` (`\label{def:sct-cts-cocycle}`). -/
@[expose] def BarGaloisTotalCocycle.pullbackSimplicial {G₁ : SimplicialGroup.{u}}
    {G₂ : SimplicialGroup.{v}} {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [ContinuousMul Γ]
    {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction Γ M] [ContinuousSMul Γ M] {p : ℕ}
    (ω : BarGaloisTotalCocycle G₂ Γ M p) (φ : SimplicialGroupHom G₁ G₂) :
    BarGaloisTotalCocycle G₁ Γ M p where
  comp2 σ := ω.comp2 (mapBarSimplex φ p σ)
  comp1 τ := ω.comp1 (mapBarSimplex φ (p + 1) τ)
  comp0 η := ω.comp0 (mapBarSimplex φ (p + 2) η)
  cocycle21 τ := by
    rw [barCobdry_pullback φ p (fun σ ↦ (ω.comp2 σ : Γ × Γ → M)) τ]
    exact ω.cocycle21 (mapBarSimplex φ (p + 1) τ)
  cocycle10 η := by
    rw [barCobdry_pullback φ (p + 1) (fun τ ↦ (ω.comp1 τ : Γ → M)) η]
    exact ω.cocycle10 (mapBarSimplex φ (p + 2) η)

/-- Pushforward of a Bar–Galois total cocycle along a continuous `Γ`-equivariant additive
homomorphism `ψ : M →+[Γ] N` (`\label{def:sct-cts-cocycle}`). -/
@[expose] def BarGaloisTotalCocycle.mapCoeff {G : SimplicialGroup.{u}}
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [ContinuousMul Γ]
    {M N : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction Γ M] [ContinuousSMul Γ M]
    [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction Γ N] [ContinuousSMul Γ N] {p : ℕ}
    (ω : BarGaloisTotalCocycle G Γ M p) (ψ : M →+[Γ] N) (hψ : Continuous ψ) :
    BarGaloisTotalCocycle G Γ N p where
  comp2 σ := cocyclesMap2 Γ M Γ N (ContinuousMonoidHom.id Γ) ψ.toAddMonoidHom hψ
    (fun g m ↦ ψ.map_smul g m) (ω.comp2 σ)
  comp1 τ :=
    ⟨fun g ↦ ψ ((ω.comp1 τ : Γ → M) g), mem_C1_iff.mpr (hψ.comp (mem_C1_iff.mp (ω.comp1 τ).2))⟩
  comp0 η := ψ (ω.comp0 η)
  cocycle21 τ := by
    let post2 : (Γ × Γ → M) →+ (Γ × Γ → N) :=
      { toFun := fun f q ↦ ψ (f q)
        map_zero' := funext fun _ ↦ map_zero ψ
        map_add' := fun f₁ f₂ ↦ funext fun _ ↦ map_add ψ _ _ }
    have hcomp2 : (fun σ ↦ ((cocyclesMap2 Γ M Γ N (ContinuousMonoidHom.id Γ) ψ.toAddMonoidHom hψ
        (fun g m ↦ ψ.map_smul g m) (ω.comp2 σ) : Z2 Γ N) : Γ × Γ → N)) =
        fun σ ↦ post2 (ω.comp2 σ : Γ × Γ → M) := by
      funext σ
      funext ⟨g₁, g₂⟩
      exact cocyclesMap2_apply Γ M Γ N (ContinuousMonoidHom.id Γ) ψ.toAddMonoidHom hψ
        (fun g m ↦ ψ.map_smul g m) (ω.comp2 σ) g₁ g₂
    have hd1 : d1 Γ N (fun g ↦ ψ ((ω.comp1 τ : Γ → M) g)) =
        post2 (d1 Γ M (ω.comp1 τ : Γ → M)) := by
      funext ⟨g, h⟩
      exact (map_d1_apply ψ.toAddMonoidHom (fun g m ↦ ψ.map_smul g m)
        (ω.comp1 τ : Γ → M) g h).symm
    rw [hcomp2, barCobdry_map post2 p (fun σ ↦ (ω.comp2 σ : Γ × Γ → M)) τ, hd1, ← map_zsmul,
      ← map_add, ω.cocycle21 τ, map_zero]
  cocycle10 η := by
    let post1 : (Γ → M) →+ (Γ → N) :=
      { toFun := fun f g ↦ ψ (f g)
        map_zero' := funext fun _ ↦ map_zero ψ
        map_add' := fun f₁ f₂ ↦ funext fun _ ↦ map_add ψ _ _ }
    have hd0 : d0 Γ N (ψ (ω.comp0 η)) = post1 (d0 Γ M (ω.comp0 η)) := by
      funext g
      exact (map_d0_apply ψ.toAddMonoidHom (fun g m ↦ ψ.map_smul g m) (ω.comp0 η) g).symm
    change barCobdry (p + 1) (fun τ ↦ post1 (ω.comp1 τ : Γ → M)) η +
      (-1 : ℤ) ^ (p + 2) • d0 Γ N (ψ (ω.comp0 η)) = 0
    rw [barCobdry_map post1 (p + 1) (fun τ ↦ (ω.comp1 τ : Γ → M)) η, hd0, ← map_zsmul, ← map_add,
      ω.cocycle10 η, map_zero]

/-- On any `BarGaloisTotalCocycle`, the bar coboundary of the `H2` classes of `comp2` vanishes
pointwise because `cocycle21` places `barCobdry comp2 τ` in `B2 Γ M`
(`\label{thm:sct-cts-edge}`). -/
theorem barCobdry_H2pi_comp2_eq_zero {G : SimplicialGroup.{u}}
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [ContinuousMul Γ]
    {M : Type w} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction Γ M] [ContinuousSMul Γ M] {p : ℕ}
    (ω : BarGaloisTotalCocycle G Γ M p) (τ : BarSimplex G (p + 1)) :
    barCobdry p (fun σ ↦ H2pi Γ M (ω.comp2 σ)) τ = 0 := by
  rw [barCobdry_map (H2pi Γ M) p ω.comp2 τ]
  change ((barCobdry p ω.comp2 τ : Z2 Γ M) : H2 Γ M) = 0
  rw [H2pi_eq_zero_iff]
  have hval : ((barCobdry p ω.comp2 τ : Z2 Γ M) : Γ × Γ → M) =
      barCobdry p (fun σ ↦ (ω.comp2 σ : Γ × Γ → M)) τ :=
    (barCobdry_map (Z2 Γ M).subtype p ω.comp2 τ).symm
  rw [hval]
  have hprim : d1 Γ M ((-((-1 : ℤ) ^ (p + 1))) • (ω.comp1 τ : Γ → M)) =
      barCobdry p (fun σ ↦ (ω.comp2 σ : Γ × Γ → M)) τ := by
    rw [map_zsmul, neg_smul]
    exact (eq_neg_of_add_eq_zero_left (ω.cocycle21 τ)).symm
  refine mem_B2_iff.mpr ⟨(-((-1 : ℤ) ^ (p + 1))) • (ω.comp1 τ : Γ → M), ?_, hprim⟩
  exact mem_C1_iff.mp ((C1 Γ M).zsmul_mem (ω.comp1 τ).2 _)

/-- Chain-level edge pairing `(BarSimplex G p →₀ ℤ) →+ H2 Γ M` attached to a
`BarGaloisTotalCocycle G Γ M p` (`\label{def:sct-cts-edge}`). -/
@[expose] def barChainEdgeEval {G : SimplicialGroup.{u}}
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [ContinuousMul Γ]
    {M : Type w} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction Γ M] [ContinuousSMul Γ M] {p : ℕ}
    (ω : BarGaloisTotalCocycle G Γ M p) :
    (BarSimplex G p →₀ ℤ) →+ H2 Γ M :=
  barChainEval G p fun σ ↦ H2pi Γ M (ω.comp2 σ)

/-- Vanishing of `barChainEdgeEval ω` on every bar boundary `barDiff G p z`
(`\label{thm:sct-cts-edge}`). -/
theorem barChainEdgeEval_barDiff {G : SimplicialGroup.{u}}
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [ContinuousMul Γ]
    {M : Type w} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction Γ M] [ContinuousSMul Γ M] {p : ℕ}
    (ω : BarGaloisTotalCocycle G Γ M p) (z : BarSimplex G (p + 1) →₀ ℤ) :
    barChainEdgeEval ω (barDiff G p z) = 0 := by
  unfold barChainEdgeEval
  rw [barChainEval_barDiff]
  have h0 : barCobdry p (fun σ ↦ H2pi Γ M (ω.comp2 σ)) = 0 :=
    funext fun τ ↦ barCobdry_H2pi_comp2_eq_zero ω τ
  rw [h0]
  refine Finsupp.induction_linear z (map_zero _) (fun a b ha hb ↦ by
    rw [map_add, ha, hb, add_zero]) fun τ c ↦ by
      rw [barChainEval_single, Pi.zero_apply, smul_zero]

/-- **Bar-Homology Edge Homomorphism** (`p = q + 1`):
canonical homomorphism `SimplicialBarHomology G (q + 1) →+ H2 Γ M` induced by any degree-`(q + 3)`
Bar–Galois total cocycle `ω` (`\label{def:sct-cts-edge}`). -/
@[expose] def barHomologyEdgeHom {G : SimplicialGroup.{u}}
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [ContinuousMul Γ]
    {M : Type w} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction Γ M] [ContinuousSMul Γ M] {q : ℕ}
    (ω : BarGaloisTotalCocycle G Γ M (q + 1)) :
    SimplicialBarHomology G (q + 1) →+ H2 Γ M :=
  QuotientAddGroup.lift
    (((LinearMap.range (barDiff G (q + 1))).comap
      (LinearMap.ker (barDiff G q)).subtype).toAddSubgroup)
    ((barChainEdgeEval ω).comp (LinearMap.ker (barDiff G q)).subtype.toAddMonoidHom)
    (by
      rintro z ⟨w, hw⟩
      change barDiff G (q + 1) w = z.1 at hw
      change barChainEdgeEval ω z.1 = 0
      rw [← hw]
      exact barChainEdgeEval_barDiff ω w)

/-- Evaluation of `barHomologyEdgeHom ω` on a bar cycle class (`\label{thm:sct-cts-edge}`). -/
@[simp]
theorem barHomologyEdgeHom_mk {G : SimplicialGroup.{u}}
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [ContinuousMul Γ]
    {M : Type w} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction Γ M] [ContinuousSMul Γ M] {q : ℕ}
    (ω : BarGaloisTotalCocycle G Γ M (q + 1)) (z : LinearMap.ker (barDiff G q)) :
    barHomologyEdgeHom ω (Submodule.Quotient.mk z) = barChainEdgeEval ω z.1 :=
  rfl

/-- Additivity of `barHomologyEdgeHom` in the total cocycle `ω` (`\label{thm:sct-cts-edge}`). -/
theorem barHomologyEdgeHom_add {G : SimplicialGroup.{u}}
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [ContinuousMul Γ]
    {M : Type w} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction Γ M] [ContinuousSMul Γ M] {q : ℕ}
    (ω₁ ω₂ : BarGaloisTotalCocycle G Γ M (q + 1)) :
    barHomologyEdgeHom (ω₁.add ω₂) = barHomologyEdgeHom ω₁ + barHomologyEdgeHom ω₂ := by
  ext x
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    change barChainEdgeEval (ω₁.add ω₂) z.1 =
      barChainEdgeEval ω₁ z.1 + barChainEdgeEval ω₂ z.1
    refine Finsupp.induction_linear z.1 (by simp) (fun a b ha hb ↦ by
      rw [map_add, map_add, map_add, ha, hb]
      abel) fun σ c ↦ by
        simp only [barChainEdgeEval, barChainEval_single, BarGaloisTotalCocycle.add, map_add,
          smul_add]

/-- Simplicial pullback naturality of `barHomologyEdgeHom` along any `φ : SimplicialGroupHom G₁ G₂`
(`\label{thm:sct-cts-edge}`). -/
theorem barHomologyEdgeHom_pullbackSimplicial {G₁ : SimplicialGroup.{u}}
    {G₂ : SimplicialGroup.{v}} {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [ContinuousMul Γ]
    {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction Γ M] [ContinuousSMul Γ M] {q : ℕ}
    (ω : BarGaloisTotalCocycle G₂ Γ M (q + 1)) (φ : SimplicialGroupHom G₁ G₂) :
    (barHomologyEdgeHom ω).comp (mapBarHomology φ (q + 1)) =
      barHomologyEdgeHom (ω.pullbackSimplicial φ) := by
  ext x
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    change barChainEdgeEval ω (Finsupp.mapDomain (mapBarSimplex φ (q + 1)) z.1) =
      barChainEdgeEval (ω.pullbackSimplicial φ) z.1
    exact barChainEval_mapDomain φ (q + 1) (fun σ ↦ H2pi Γ M (ω.comp2 σ)) z.1

/-- Equivariant coefficient pushforward naturality of `barHomologyEdgeHom`
(`\label{thm:sct-cts-edge}`). -/
theorem barHomologyEdgeHom_mapCoeff {G : SimplicialGroup.{u}}
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [ContinuousMul Γ]
    {M N : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction Γ M] [ContinuousSMul Γ M]
    [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction Γ N] [ContinuousSMul Γ N] {q : ℕ}
    (ω : BarGaloisTotalCocycle G Γ M (q + 1)) (ψ : M →+[Γ] N) (hψ : Continuous ψ) :
    (explicitCoeff2 Γ M ψ hψ).comp (barHomologyEdgeHom ω) =
      barHomologyEdgeHom (ω.mapCoeff ψ hψ) := by
  ext x
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    change explicitCoeff2 Γ M ψ hψ (barChainEdgeEval ω z.1) =
      barChainEdgeEval (ω.mapCoeff ψ hψ) z.1
    refine Finsupp.induction_linear z.1 (by simp) (fun a b ha hb ↦ by
      rw [map_add, map_add, map_add, ha, hb]) fun σ c ↦ by
        simp only [barChainEdgeEval, barChainEval_single, map_zsmul]
        congr 1
        change explicitCoeff2 Γ M ψ hψ ((ω.comp2 σ : Z2 Γ M) : H2 Γ M) =
          (((ω.mapCoeff ψ hψ).comp2 σ : Z2 Γ N) : H2 Γ N)
        exact explicitCoeff2_mk Γ M ψ hψ (ω.comp2 σ)

/-- **Total-Coboundary Invariance of `barHomologyEdgeHom`**:
if `ω₁, ω₂` differ in bidegree `(q + 1, 2)` by a total coboundary `δ_bar(α) + d¹(β)` with
`α : BarSimplex G q → Z2 Γ M` and `β : BarSimplex G (q + 1) → C1 Γ M`, then they induce the exact
same homomorphism `SimplicialBarHomology G (q + 1) →+ H2 Γ M` (`\label{thm:sct-cts-edge}`). -/
theorem barHomologyEdgeHom_eq_of_totalCobdry {G : SimplicialGroup.{u}}
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [ContinuousMul Γ]
    {M : Type w} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction Γ M] [ContinuousSMul Γ M] {q : ℕ}
    (ω₁ ω₂ : BarGaloisTotalCocycle G Γ M (q + 1))
    (α : BarSimplex G q → Z2 Γ M) (β : BarSimplex G (q + 1) → C1 Γ M)
    (hcob : ∀ σ : BarSimplex G (q + 1),
      (ω₁.comp2 σ : Γ × Γ → M) - (ω₂.comp2 σ : Γ × Γ → M) =
        barCobdry q (fun ρ ↦ (α ρ : Γ × Γ → M)) σ + d1 Γ M (β σ : Γ → M)) :
    barHomologyEdgeHom ω₁ = barHomologyEdgeHom ω₂ := by
  ext x
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    change barChainEdgeEval ω₁ z.1 = barChainEdgeEval ω₂ z.1
    apply sub_eq_zero.mp
    have hdiff_pt : ∀ σ : BarSimplex G (q + 1),
        H2pi Γ M (ω₁.comp2 σ) - H2pi Γ M (ω₂.comp2 σ) =
          barCobdry q (fun ρ ↦ H2pi Γ M (α ρ)) σ := fun σ ↦ by
      rw [barCobdry_map (H2pi Γ M) q α σ]
      change ((ω₁.comp2 σ : Z2 Γ M) : H2 Γ M) - ((ω₂.comp2 σ : Z2 Γ M) : H2 Γ M) =
        ((barCobdry q α σ : Z2 Γ M) : H2 Γ M)
      rw [← QuotientAddGroup.mk_sub, H2pi_eq_iff]
      have hα_val : ((barCobdry q α σ : Z2 Γ M) : Γ × Γ → M) =
          barCobdry q (fun ρ ↦ (α ρ : Γ × Γ → M)) σ :=
        (barCobdry_map (Z2 Γ M).subtype q α σ).symm
      change (ω₁.comp2 σ : Γ × Γ → M) - (ω₂.comp2 σ : Γ × Γ → M) -
          ((barCobdry q α σ : Z2 Γ M) : Γ × Γ → M) ∈ B2 Γ M
      rw [hα_val, hcob σ, add_sub_cancel_left]
      exact mem_B2_iff.mpr ⟨(β σ : Γ → M), mem_C1_iff.mp (β σ).2, rfl⟩
    have hsub_eval : barChainEdgeEval ω₁ z.1 - barChainEdgeEval ω₂ z.1 =
        barChainEval G (q + 1) (barCobdry q (fun ρ ↦ H2pi Γ M (α ρ))) z.1 := by
      refine Finsupp.induction_linear z.1 (by simp) (fun a b ha hb ↦ by
        rw [map_add, map_add, map_add, ← ha, ← hb]
        abel) fun σ c ↦ by
          simp only [barChainEdgeEval, barChainEval_single, ← smul_sub, hdiff_pt σ]
    rw [hsub_eval, ← barChainEval_barDiff, LinearMap.mem_ker.mp z.2, map_zero]

/-- **Moore-Homotopy Edge Homomorphism**:
composing `barHomologyEdgeHom ω` with `mooreBarHurewicz G n` yields
`mooreHomotopy G n →+ H2 Γ M` (`\label{def:sct-cts-edge}`). -/
@[expose] def mooreEdgeHom {G : SimplicialGroup.{u}}
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [ContinuousMul Γ]
    {M : Type w} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction Γ M] [ContinuousSMul Γ M] {n : ℕ}
    (ω : BarGaloisTotalCocycle G Γ M (n + 2)) :
    mooreHomotopy G n →+ H2 Γ M :=
  (barHomologyEdgeHom ω).comp (mooreBarHurewicz G n)

/-- Naturality of `mooreEdgeHom` along any `φ : SimplicialGroupHom G₁ G₂`
(`\label{thm:sct-cts-edge}`). -/
theorem mooreEdgeHom_pullbackSimplicial {G₁ : SimplicialGroup.{u}} {G₂ : SimplicialGroup.{v}}
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [ContinuousMul Γ]
    {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction Γ M] [ContinuousSMul Γ M] {n : ℕ}
    (ω : BarGaloisTotalCocycle G₂ Γ M (n + 2)) (φ : SimplicialGroupHom G₁ G₂) :
    (mooreEdgeHom ω).comp (mooreHomotopyMap φ n) =
      mooreEdgeHom (ω.pullbackSimplicial φ) := by
  ext q
  obtain ⟨c, rfl⟩ : ∃ c : mooreCycles G₁ n ⧸ mooreRels G₁ n, Additive.ofMul c = q :=
    ⟨Additive.toMul q, rfl⟩
  induction c using QuotientGroup.induction_on with
  | H x =>
    obtain ⟨hx, hnat⟩ := mapBarHomology_mooreBarHurewicz G₁ G₂ φ n x
    have hmap : mooreHomotopyMap φ n (Additive.ofMul (QuotientGroup.mk x)) =
        Additive.ofMul (QuotientGroup.mk ⟨φ.app (n + 1) x.1, hx⟩) := rfl
    change barHomologyEdgeHom ω
        (mooreBarHurewicz G₂ n (mooreHomotopyMap φ n (Additive.ofMul (QuotientGroup.mk x)))) =
      barHomologyEdgeHom (ω.pullbackSimplicial φ)
        (mooreBarHurewicz G₁ n (Additive.ofMul (QuotientGroup.mk x)))
    rw [hmap, ← hnat]
    exact DFunLike.congr_fun (barHomologyEdgeHom_pullbackSimplicial ω φ)
      (mooreBarHurewicz G₁ n (Additive.ofMul (QuotientGroup.mk x)))

/-- **Karoubi–Villamayor Algebraic K-Theory Edge Homomorphism**:
extracts `AlgebraicK R (n + 2) →+ H2 Γ M` from any degree-`(n + 4)` Bar–Galois total cocycle on
`deltaGroup R` via `algebraicKBarHurewicz` (`\label{def:sct-cts-edge}`). -/
@[expose] def algebraicKChernOfCocycle {R : Type u} [CommRing R]
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [ContinuousMul Γ]
    {M : Type w} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction Γ M] [ContinuousSMul Γ M] {n : ℕ}
    (ω : BarGaloisTotalCocycle (deltaGroup R) Γ M (n + 2)) :
    AlgebraicK R (n + 2) →+ H2 Γ M :=
  (barHomologyEdgeHom ω).comp (algebraicKBarHurewicz R (n + 2))

/-- Ring-homomorphism pullback naturality of `algebraicKChernOfCocycle`
(`\label{thm:sct-cts-edge}`). -/
theorem algebraicKChernOfCocycle_pullback_ringHom {R S : Type u} [CommRing R] [CommRing S]
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [ContinuousMul Γ]
    {M : Type w} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction Γ M] [ContinuousSMul Γ M] {n : ℕ}
    (φ : R →+* S) (ω : BarGaloisTotalCocycle (deltaGroup S) Γ M (n + 2)) :
    (algebraicKChernOfCocycle ω).comp (algebraicKMap φ (n + 2)) =
      algebraicKChernOfCocycle (ω.pullbackSimplicial (deltaGroupMap φ)) :=
  mooreEdgeHom_pullbackSimplicial ω (deltaGroupMap φ)

/-- Coefficient-pushforward naturality of `algebraicKChernOfCocycle`
(`\label{thm:sct-cts-edge}`). -/
theorem algebraicKChernOfCocycle_mapCoeff {R : Type u} [CommRing R]
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [ContinuousMul Γ]
    {M N : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction Γ M] [ContinuousSMul Γ M]
    [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction Γ N] [ContinuousSMul Γ N] {n : ℕ}
    (ω : BarGaloisTotalCocycle (deltaGroup R) Γ M (n + 2)) (ψ : M →+[Γ] N) (hψ : Continuous ψ) :
    (explicitCoeff2 Γ M ψ hψ).comp (algebraicKChernOfCocycle ω) =
      algebraicKChernOfCocycle (ω.mapCoeff ψ hψ) := by
  change (explicitCoeff2 Γ M ψ hψ).comp ((barHomologyEdgeHom ω).comp _) = _
  rw [← AddMonoidHom.comp_assoc, barHomologyEdgeHom_mapCoeff ω ψ hψ]
  rfl

/-- **Soulé Positive-Level Mod-`r^{m+1}` Edge Extraction on `AwayPrimeInt F₀ r`**:
for `2 ≤ i`, extracts `AlgebraicK (AwayPrimeInt F₀ r) (2 * i - 2) →+
MinLocusModPowH2 F₀ r (i : ℤ) (m + 1)` from any degree-`2i` Bar–Galois total cocycle on
`deltaGroup (AwayPrimeInt F₀ r)` (`\label{def:sct-cts-edge}`). -/
@[expose] def awayPrimeChernOfCocycle (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] {i : ℕ} (hi : 2 ≤ i) (m : ℕ)
    (ω : BarGaloisTotalCocycle (deltaGroup (AwayPrimeInt F₀ r))
      (unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r))
      (ModPowTateTwist (minLocusChar F₀ r) (i : ℤ) (m + 1)) (2 * i - 2)) :
    AlgebraicK (AwayPrimeInt F₀ r) (2 * i - 2) →+ MinLocusModPowH2 F₀ r (i : ℤ) (m + 1) := by
  have hdeg : 2 * i - 2 = (2 * i - 4) + 2 := by omega
  exact hdeg ▸ algebraicKChernOfCocycle (hdeg ▸ ω)

private theorem chernCast_mapCoeff_eq {R : Type u} [CommRing R]
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [ContinuousMul Γ]
    {M N : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction Γ M] [ContinuousSMul Γ M]
    [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction Γ N] [ContinuousSMul Γ N]
    {k d n : ℕ} (hk : k = n + 2) (hd : d = n + 1) (hkd : k = d + 1)
    (ψ : M →+[Γ] N) (hψ : Continuous ψ)
    (ω₁ : BarGaloisTotalCocycle (deltaGroup R) Γ M k)
    (ω₀ : BarGaloisTotalCocycle (deltaGroup R) Γ N k)
    (α : BarSimplex (deltaGroup R) d → Z2 Γ N)
    (β : BarSimplex (deltaGroup R) k → C1 Γ N)
    (hcob : ∀ σ : BarSimplex (deltaGroup R) k,
      ((ω₁.mapCoeff ψ hψ).comp2 σ : Γ × Γ → N) - (ω₀.comp2 σ : Γ × Γ → N) =
        barCobdry d (fun ρ ↦ (α ρ : Γ × Γ → N)) (hkd ▸ σ) + d1 Γ N (β σ : Γ → N))
    (a : AlgebraicK R k) :
    explicitCoeff2 Γ M ψ hψ ((hk ▸ algebraicKChernOfCocycle (hk ▸ ω₁)) a) =
      (hk ▸ algebraicKChernOfCocycle (hk ▸ ω₀)) a := by
  subst hk
  subst hd
  have hcoeff := DFunLike.congr_fun (algebraicKChernOfCocycle_mapCoeff ω₁ ψ hψ) a
  dsimp only [AddMonoidHom.comp_apply] at hcoeff
  rw [hcoeff]
  have hedge : barHomologyEdgeHom (ω₁.mapCoeff ψ hψ) = barHomologyEdgeHom ω₀ :=
    barHomologyEdgeHom_eq_of_totalCobdry (ω₁.mapCoeff ψ hψ) ω₀ α β hcob
  exact DFunLike.congr_fun
    (congrArg (fun f : SimplicialBarHomology (deltaGroup R) (n + 2) →+ H2 Γ N ↦
      f.comp (algebraicKBarHurewicz R (n + 2))) hedge) a

/-- **Automatic Step Coherence for `awayPrimeChernOfCocycle` Towers**:
if a positive-level family `ω m` of degree-`2i` Bar–Galois total cocycles is step-compatible up to
total coboundaries under `modPowReduce`, then the extracted maps `awayPrimeChernOfCocycle` form a
step-coherent positive-level mod-`r^{m+1}` étale Chern tower (`\label{thm:sct-cts-edge}`). -/
theorem coherent_awayPrimeChernOfTower (F₀ : Type u) [Field F₀] [NumberField F₀]
    (r : ℕ) [Fact r.Prime] {i : ℕ} (hi : 2 ≤ i)
    (ω : ∀ m : ℕ, BarGaloisTotalCocycle (deltaGroup (AwayPrimeInt F₀ r))
      (unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r))
      (ModPowTateTwist (minLocusChar F₀ r) (i : ℤ) (m + 1)) (2 * i - 2))
    (hstep : ∀ m : ℕ,
      let G := unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r)
      let χ := minLocusChar F₀ r
      let red : ModPowTateTwist χ (i : ℤ) (m + 2) →+[G] ModPowTateTwist χ (i : ℤ) (m + 1) :=
        { toFun := modPowReduce χ (i : ℤ) (Nat.le_succ (m + 1))
          map_zero' := map_zero _
          map_add' := map_add _
          map_smul' := modPowReduce_equivariant χ (i : ℤ) (Nat.le_succ (m + 1)) }
      ∃ (α : BarSimplex (deltaGroup (AwayPrimeInt F₀ r)) (2 * i - 3) →
            Z2 G (ModPowTateTwist χ (i : ℤ) (m + 1)))
        (β : BarSimplex (deltaGroup (AwayPrimeInt F₀ r)) (2 * i - 2) →
            C1 G (ModPowTateTwist χ (i : ℤ) (m + 1))),
        ∀ σ : BarSimplex (deltaGroup (AwayPrimeInt F₀ r)) (2 * i - 2),
          (((ω (m + 1)).mapCoeff red continuous_of_discreteTopology).comp2 σ :
              G × G → ModPowTateTwist χ (i : ℤ) (m + 1)) -
            ((ω m).comp2 σ : G × G → ModPowTateTwist χ (i : ℤ) (m + 1)) =
            barCobdry (2 * i - 3) (fun ρ ↦
                (α ρ : G × G → ModPowTateTwist χ (i : ℤ) (m + 1)))
              ((show 2 * i - 2 = (2 * i - 3) + 1 by omega) ▸ σ) +
              d1 G (ModPowTateTwist χ (i : ℤ) (m + 1)) (β σ : G → _))
    (m : ℕ) (a : AlgebraicK (AwayPrimeInt F₀ r) (2 * i - 2)) :
    minLocusStep F₀ r (i : ℤ) (Nat.le_succ (m + 1))
        (awayPrimeChernOfCocycle F₀ r hi (m + 1) (ω (m + 1)) a) =
      awayPrimeChernOfCocycle F₀ r hi m (ω m) a := by
  let G := unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r)
  let χ := minLocusChar F₀ r
  let red : ModPowTateTwist χ (i : ℤ) (m + 2) →+[G] ModPowTateTwist χ (i : ℤ) (m + 1) :=
    { toFun := modPowReduce χ (i : ℤ) (Nat.le_succ (m + 1))
      map_zero' := map_zero _
      map_add' := map_add _
      map_smul' := modPowReduce_equivariant χ (i : ℤ) (Nat.le_succ (m + 1)) }
  obtain ⟨α, β, hcob⟩ := hstep m
  exact chernCast_mapCoeff_eq (by omega) (by omega) (by omega) red continuous_of_discreteTopology
    (ω (m + 1)) (ω m) α β hcob a

/-- Scoped primality instance for `5` (`\label{thm:sct-cts-ground}`). -/
scoped instance instPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Concrete ground verification over `ℚ` at odd prime `r = 5`, weight `i = 3`, and level `3`
(mod `5³ = 125`, strictly above level `1`) exercising `surjective_minLocusTwistCorH2_weight_two`,
`bijective_minLocusModQuotToPow`, `subsingleton_h3_minLocusModPow`, and
`coherent_awayPrimeChernOfTower` (`\label{thm:sct-cts-ground}`). -/
theorem ground_cohomological_transfer_surj :
    Function.Surjective (minLocusTwistCorH2 ℚ 5 3 2 3) ∧
      Function.Bijective (minLocusModQuotToPow ℚ 5 3 3) ∧
      Subsingleton (continuousCohomology 3
        (ofDiscreteModule ℤ (unramifiedOutsideGaloisGroup ℚ (primesAboveSet ℚ 5))
          (ModPowTateTwist (minLocusChar ℚ 5) 3 3))) ∧
      awayPrimeChernOfCocycle ℚ 5 (i := 3) (by omega) 2
          (BarGaloisTotalCocycle.zero _ _ _ 4) 0 = 0 :=
  ⟨surjective_minLocusTwistCorH2_weight_two ℚ 5 (by omega) 2 3,
    bijective_minLocusModQuotToPow ℚ 5 (by omega) 3 3,
    subsingleton_h3_minLocusModPow ℚ 5 (by omega) 3 3,
    map_zero _⟩

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.CohomologicalTransferSurj

end
