/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.CohomologySynthesis
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.LambdaTorsionFiniteness
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.ProcyclicDescent
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.RestrictedRamificationKummer
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.TateTwistTower
public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison

import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Restricted $S$-Ramified Tate-Twist Cohomology, Hochschild–Serre Descent, and $\Lambda$-Finiteness

This flagship chapter module synthesizes the four primary components of the
Coates–Lichtenbaum–Tate–Soulé theory of $p$-adic Galois cohomology with cyclotomic twists together
with its synthesis companion:
* `PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.ProcyclicDescent`,
* `PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.TateTwistTower`,
* `PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.RestrictedRamificationKummer`,
* `PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.LambdaTorsionFiniteness`,
* `PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.CohomologySynthesis`.

Following Coates and Lichtenbaum (*Ann. of Math.* (2) **98** (1973), 498–550), Tate (*Invent. Math.*
**36** (1976), 257–274), and Soulé (*Invent. Math.* **55** (1979), 251–295), all results are proved
unconditionally from standard Lean axioms with zero custom axioms or megatheorems:

1. **Restricted $S$-Ramified Tate-Twist Cohomology & Milnor ${\varprojlim}^1$ Collapse**:
   Chapter-level carriers (`RestrictedTateTwistBundle`, `ModPowCohomology`, `DivisibleCohomology`,
   `PadicCohomology`), quotient invariance of `twistValuationExponent` and `coatesLichtenbaumOrder`,
   degree-zero vanishing $H^0_{\mathrm{cont}}(G, \mathbb{Z}_p(\chi^2)) = 0$, universal-coefficient
   cardinality factorization, and Milnor ${\varprojlim}^1$ collapse
   $H^2_{\mathrm{cont}}(G, \mathbb{Z}_p(\chi^2)) \simeq_{\mathbb{Z}_p}
   \varprojlim_n H^2_{\mathrm{cont}}(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^2))$.
2. **Hochschild–Serre Spectral Descent Along $\mathbb{Z}_p$-Extensions**:
   Short exact descent $0 \to H^1(\Gamma, H^1(N, M)) \to H^2(G, M) \to H^2(N, M)^\Gamma \to 0$ for
   $(\mathbb{Z}/p^n\mathbb{Z})(\chi^r)$ and $(\mathbb{Q}_p/\mathbb{Z}_p)(\chi^r)$ across
   $G / N \simeq_{\mathrm{top}} \mathbb{Z}_p$, degree-one finiteness equivalence, and exact
   coinvariant collapse under $H^2(N, M_n)^\Gamma = 0$.
3. **Kummer $S$-Class Group Duality & Cyclotomic Twist Contraction**:
   Identification of $\mathrm{Hom}(\mathrm{Cl}_S(\mathcal{O}_E)[p^n], \mu_{p^n}^{\otimes 2})$ both
   with $\mathrm{Hom}(\mathrm{Cl}_S(\mathcal{O}_E)[p^n], \mu_{p^n})(1)$ and with additive
   homomorphisms into $(\mathbb{Z}/p^n\mathbb{Z})(\chi^2)$, paired with exact $S$-Selmer and dual
   Kummer cardinalities over number fields.
4. **Coates–Lichtenbaum / Iwasawa $\Lambda$-Torsion Finiteness of $H^2(G, \mathbb{Z}_p(\chi^2))$**:
   Six-way non-exceptionality equivalence (`tfae_nonExceptional_twisted_module`), exact Euler
   characteristic and stabilization (`coatesLichtenbaum_eulerChar_and_stabilizes`), finiteness of
   $H^2_{\mathrm{cont}}(G, \mathbb{Z}_p(\chi^2))$ (`coatesLichtenbaum_h2_finiteness`), and the
   $\lambda(X)$ upper bound on exceptional integer twists.
5. **Unconditional Classical Instantiations over $F = \mathbb{Q}$ & Sharpness Counterexamples**:
   Euler product $w_2(\mathbb{Q}) = \prod_p w_2^{(p)}(\mathbb{Q}) = 24$, rational $S$-Selmer orders
   $\#\mathrm{Sel}_{p^n}(\mathbb{Q}, \{(p)\}) = p^n$ vs $\#\mathrm{Sel}_{p^n}(\mathbb{Q}, \emptyset)
   = 1$, simultaneous $\mathbb{Z}_p^2$ and $\Lambda = \mathbb{Z}_p\llbracket X \rrbracket$ witnesses
   $X = \Lambda / (X)$ and $X = \Lambda / (X - p)$ with nontrivial cohomology of order $p$, and
   sharpness counterexamples at $r = 0$, $X_{\mathrm{bad}} = \Lambda / (\theta_1)$, and $C_p$.

## Main declarations

* `Iwasawa.TateTwistCohomology.RestrictedTateTwistBundle`,
  `Iwasawa.TateTwistCohomology.tateTwist_milnor_collapse`: quotient character bundle and Milnor
  ${\varprojlim}^1$ collapse.
* `Iwasawa.TateTwistCohomology.hochschildSerre_tate_descent`,
  `Iwasawa.TateTwistCohomology.h2ModPowEquivCoinvariantsOfSubsingleton`,
  `Iwasawa.TateTwistCohomology.hochschildSerre_modPowTwo_collapse`: Hochschild–Serre descent and
  $\mathbb{Z}_p$-level vanishing collapse for Tate twists.
* `Iwasawa.TateTwistCohomology.sClassTorsionSqDualEquivHomModPowTwo`,
  `Iwasawa.TateTwistCohomology.kummer_sClass_tate_duality`: Kummer $S$-class group Pontryagin–Tate
  duality and exact $S$-Selmer cardinalities.
* `Iwasawa.TateTwistCohomology.tfae_nonExceptional_twisted_module`,
  `Iwasawa.TateTwistCohomology.coatesLichtenbaum_eulerChar_and_stabilizes`,
  `Iwasawa.TateTwistCohomology.coatesLichtenbaum_h2_finiteness`,
  `Iwasawa.TateTwistCohomology.ncard_exceptionalTwists_le_lambdaInvariant`: $\Lambda$-torsion
  finiteness of $H^2_{\mathrm{cont}}(G, \mathbb{Z}_p(\chi^2))$ and $\lambda$-bound on twists.
* `Iwasawa.TateTwistCohomology.ratGlobalW2_eq_twenty_four`,
  `Iwasawa.TateTwistCohomology.rational_tateTwist_instantiation`,
  `Iwasawa.TateTwistCohomology.padicAbelianTower_joint_witness_X`,
  `Iwasawa.TateTwistCohomology.padicAbelianTower_joint_witness_X_sub_p`,
  `Iwasawa.TateTwistCohomology.tateTwist_sharpness_suite`: classical $F = \mathbb{Q}$ evaluations,
  simultaneous $\Lambda$-quotient witnesses, and sharpness counterexamples.
-/

public section

open Iwasawa PaperLib.NumberTheory.Iwasawa

open CategoryTheory Opposite Function Submodule IsLocalRing PowerSeries
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open TauCeti TauCeti.ContCohomology
open PaperLib.Iwasawa.ProcyclicBase PaperLib.Iwasawa.ProcyclicDescent
open PaperLib.NumberTheory.Iwasawa.CyclotomicTwist
open PaperLib.Iwasawa.TateTwistTower
open PaperLib.Iwasawa.KummerRamification PaperLib.Iwasawa.RestrictedRamificationKummer
open PaperLib.Iwasawa.CoatesLichtenbaumTorsion PaperLib.Iwasawa.LambdaTorsionFiniteness
open PaperLib.Iwasawa.CohomologySynthesis
open scoped Pointwise Polynomial PowerSeries TensorProduct

namespace PaperLib.Iwasawa.TateTwistCohomology

attribute [local instance]
  ModPowTateTwist.instAddCommGroup ModPowTateTwist.instTopologicalSpace
  ModPowTateTwist.instDiscreteTopology ModPowTateTwist.instIsTopologicalAddGroup
  ModPowTateTwist.instFinite ModPowTateTwist.instSubsingletonZero
  ModPowTateTwist.instSMulPadicInt ModPowTateTwist.instModulePadicInt
  ModPowTateTwist.instContinuousSMulPadicInt ModPowTateTwist.instSMulG
  ModPowTateTwist.instDistribMulActionG ModPowTateTwist.instSMulCommClassGPadicInt
  ModPowTateTwist.instContinuousSMulG
  DivisibleTateTwist.instAddCommGroup DivisibleTateTwist.instSMulPadicInt
  DivisibleTateTwist.instModulePadicInt DivisibleTateTwist.instTopologicalSpace
  DivisibleTateTwist.instDiscreteTopology DivisibleTateTwist.instIsTopologicalAddGroup
  DivisibleTateTwist.instContinuousSMulPadicInt DivisibleTateTwist.instSMulG
  DivisibleTateTwist.instDistribMulActionG DivisibleTateTwist.instSMulCommClassGPadicInt
  DivisibleTateTwist.instContinuousSMulG DivisibleTateTwist.instDivisibleByNat
  PadicTateLine.instAddCommGroup PadicTateLine.instSMulPadicInt
  PadicTateLine.instModulePadicInt PadicTateLine.instTopologicalSpace
  PadicTateLine.instT2Space PadicTateLine.instCompactSpace
  PadicTateLine.instIsTopologicalAddGroup PadicTateLine.instContinuousSMulPadicInt
  PadicTateLine.instSMulG PadicTateLine.instDistribMulActionG
  PadicTateLine.instSMulCommClassGPadicInt PadicTateLine.instContinuousSMulG
  ProcyclicDescent.instDistribMulActionQuotH1 ProcyclicDescent.instDistribMulActionQuotH2
  ProcyclicDescent.instContinuousSMulQuotH1 ProcyclicDescent.instContinuousSMulQuotH2
  ProcyclicDescent.instCommGroupDiscreteCyclicGroup ProcyclicDescent.instFintypeDiscreteCyclicGroup
  ProcyclicDescent.instTopologicalSpaceDiscreteCyclicGroup
  ProcyclicDescent.instDiscreteTopologyDiscreteCyclicGroup
  ProcyclicDescent.instAddCommGroupTrivialCyclicZMod
  ProcyclicDescent.instTopologicalSpaceTrivialCyclicZMod
  ProcyclicDescent.instDiscreteTopologyTrivialCyclicZMod
  ProcyclicDescent.instDistribMulActionTrivialCyclicZMod
  ProcyclicDescent.instContinuousSMulTrivialCyclicZMod
  KummerRamification.moduleZModSClassGroupTorsion KummerRamification.moduleZModSUnitPowerQuotient
  KummerRamification.moduleZModSelmerGroup KummerRamification.moduleZModUnramifiedKummerH1Subgroup
  KummerRamification.finite_sClassGroup_numberField
  KummerRamification.finite_sClassGroupTorsion_numberField
  instInhabitedTwistedModule instSubsingletonTwistedModule instNontrivialTwistedModule
  instAddCommMonoidTwistedModule instAddCommGroupTwistedModule instModuleBaseTwistedModule
  instSMulPowerSeriesTwistedModule instModulePowerSeriesTwistedModule
  instIsScalarTowerTwistedModule instModuleFiniteTwistedModule
  instRingHomInvPairTwist instRingHomInvPairTwistInv
  isClosed_padicAbelianBaseSubgroup

universe u v

/-! ### 1. Restricted $S$-Ramified Tate-Twist Cohomology & Milnor ${\varprojlim}^1$ Collapse -/

section RestrictedTateTwistAndMilnor

/-- Continuous Galois cohomology $H^i_{\mathrm{cont}}(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^r))$ of the
discrete mod-$p^n$ Tate twist (`\label{def:restricted_tate_twist_bundle}`). -/
noncomputable abbrev ModPowCohomology {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (i n : ℕ) :
    TopModuleCat.{u} ℤ :=
  continuousCohomology i (ofDiscreteModule ℤ G (ModPowTateTwist χ r n))

/-- Continuous Galois cohomology $H^i_{\mathrm{cont}}(G, (\mathbb{Q}_p/\mathbb{Z}_p)(\chi^r))$ of
the discrete $p$-divisible Tate twist (`\label{def:restricted_tate_twist_bundle}`). -/
noncomputable abbrev DivisibleCohomology {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (i : ℕ) :
    TopModuleCat.{u} ℤ :=
  continuousCohomology i (ofDiscreteModule ℤ G (DivisibleTateTwist χ r))

/-- Continuous $p$-adic Galois cohomology $H^i_{\mathrm{cont}}(G, \mathbb{Z}_p(\chi^r))$ of the
compact $p$-adic Tate line (`\label{def:restricted_tate_twist_bundle}`). -/
noncomputable abbrev PadicCohomology {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (i : ℕ) :
    TopModuleCat.{u} ℤ_[p] :=
  continuousCohomology.{0, u, u} i (padicTopRep χ r)

/-- Weight-$2$ specialization $H^i_{\mathrm{cont}}(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^2))$
(`\label{def:restricted_tate_twist_bundle}`). -/
noncomputable abbrev ModPowTwoCohomology {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[p]ˣ) (i n : ℕ) :
    TopModuleCat.{u} ℤ :=
  ModPowCohomology χ 2 i n

/-- Weight-$2$ specialization $H^i_{\mathrm{cont}}(G, (\mathbb{Q}_p/\mathbb{Z}_p)(\chi^2))$
(`\label{def:restricted_tate_twist_bundle}`). -/
noncomputable abbrev DivisibleTwoCohomology {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[p]ˣ) (i : ℕ) :
    TopModuleCat.{u} ℤ :=
  DivisibleCohomology χ 2 i

/-- Weight-$2$ specialization $H^i_{\mathrm{cont}}(G, \mathbb{Z}_p(\chi^2))$
(`\label{def:restricted_tate_twist_bundle}`). -/
noncomputable abbrev PadicTwoCohomology {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[p]ˣ) (i : ℕ) :
    TopModuleCat.{u} ℤ_[p] :=
  PadicCohomology χ 2 i

/-- Restricted-ramification quotient bundle packaging a closed normal subgroup
$K_S \trianglelefteq G$ inside $\ker(\chi)$ (modeling $G_{F, S} = G_F / K_S$ when $S$ contains all
places above $p$) (`\label{def:restricted_tate_twist_bundle}`). -/
structure RestrictedTateTwistBundle {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[p]ˣ) where
  /-- The unramified-outside-$S$ normal subgroup $K_S \trianglelefteq G$. -/
  ramificationKernel : Subgroup G
  /-- Normality of `ramificationKernel` in `G`. -/
  isNormal : ramificationKernel.Normal
  /-- Closedness of `ramificationKernel` in `G`. -/
  isClosed_kernel : IsClosed (ramificationKernel : Set G)
  /-- Factorization condition $K_S \le \ker(\chi)$. -/
  le_ker : ramificationKernel ≤ (χ : G →* ℤ_[p]ˣ).ker

attribute [local instance] RestrictedTateTwistBundle.isNormal
  RestrictedTateTwistBundle.isClosed_kernel

namespace RestrictedTateTwistBundle

/-- Canonical trivial-kernel bundle $K_S = \perp$ on any $T_1$ topological group $G$
(`\label{def:restricted_tate_twist_bundle}`). -/
@[expose] def ofBot {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G] [T1Space G]
    (χ : G →ₜ* ℤ_[p]ˣ) : RestrictedTateTwistBundle χ where
  ramificationKernel := ⊥
  isNormal := inferInstance
  isClosed_kernel := Subgroup.coe_bot (G := G) ▸ isClosed_singleton
  le_ker := bot_le

/-- The restricted-ramification quotient group $G_S := G / K_S$
(`\label{def:restricted_tate_twist_bundle}`). -/
abbrev galoisQuotient {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G]
    {χ : G →ₜ* ℤ_[p]ˣ} (B : RestrictedTateTwistBundle χ) : Type u :=
  G ⧸ B.ramificationKernel

/-- Descended continuous $p$-adic character $\chi_S : G / K_S \to_{\mathrm{t}*} \mathbb{Z}_p^\times$
(`\label{def:restricted_tate_twist_bundle}`). -/
@[expose]
noncomputable def descendedChar {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G]
    {χ : G →ₜ* ℤ_[p]ˣ} (B : RestrictedTateTwistBundle χ) : B.galoisQuotient →ₜ* ℤ_[p]ˣ :=
  quotientChar χ B.ramificationKernel B.le_ker

@[simp]
theorem descendedChar_mk {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G]
    {χ : G →ₜ* ℤ_[p]ˣ} (B : RestrictedTateTwistBundle χ) (g : G) :
    B.descendedChar (g : B.galoisQuotient) = χ g :=
  quotientChar_mk χ B.ramificationKernel B.le_ker g

/-- Compatibility of `charPow` with `RestrictedTateTwistBundle.descendedChar`
(`\label{def:restricted_tate_twist_bundle}`). -/
theorem charPow_descendedChar_mk {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] {χ : G →ₜ* ℤ_[p]ˣ} (B : RestrictedTateTwistBundle χ) (r : ℤ) (g : G) :
    charPow B.descendedChar r (g : B.galoisQuotient) = charPow χ r g :=
  charPow_quotientChar_mk χ B.ramificationKernel B.le_ker r g

/-- Quotient descent preserves nontriviality of $\chi^{(r)}$
(`\label{thm:tate_twist_milnor_collapse}`). -/
theorem charPow_descendedChar_ne_one_iff {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] {χ : G →ₜ* ℤ_[p]ˣ} (B : RestrictedTateTwistBundle χ) (r : ℤ) :
    charPow B.descendedChar r ≠ 1 ↔ charPow χ r ≠ 1 := by
  simp only [ne_eq, DFunLike.ext_iff, ContinuousMonoidHom.coe_one, Pi.one_apply, not_forall]
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨g, hg⟩ ↦ ⟨(g : B.galoisQuotient), ?_⟩⟩
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [B.charPow_descendedChar_mk] at hq
    exact ⟨g, hq⟩
  · rwa [B.charPow_descendedChar_mk]

/-- Quotient descent preserves `twistValuationExponent` whenever $\chi^{(r)} \neq 1$
(`\label{thm:tate_twist_milnor_collapse}`). -/
theorem twistValuationExponent_eq {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] {χ : G →ₜ* ℤ_[p]ˣ} (B : RestrictedTateTwistBundle χ) (r : ℤ)
    (h : charPow χ r ≠ 1) :
    twistValuationExponent B.descendedChar r = twistValuationExponent χ r := by
  have hB : charPow B.descendedChar r ≠ 1 := (B.charPow_descendedChar_ne_one_iff r).mpr h
  have hex : ∃ g : G, charPow χ r g ≠ 1 := by
    by_contra hall
    push Not at hall
    exact h (ContinuousMonoidHom.ext hall)
  have hexB : ∃ q : B.galoisQuotient, charPow B.descendedChar r q ≠ 1 := by
    obtain ⟨g, hg⟩ := hex
    exact ⟨(g : B.galoisQuotient), by rwa [B.charPow_descendedChar_mk]⟩
  have hran : (Set.range fun q : B.galoisQuotient ↦
      ((charPow B.descendedChar r q : ℤ_[p]ˣ) : ℤ_[p]) - 1) =
      Set.range fun g : G ↦ ((charPow χ r g : ℤ_[p]ˣ) : ℤ_[p]) - 1 := by
    ext z
    refine ⟨?_, ?_⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      refine ⟨g, ?_⟩
      dsimp only
      rw [B.charPow_descendedChar_mk]
    · rintro ⟨g, rfl⟩
      refine ⟨(g : B.galoisQuotient), ?_⟩
      dsimp only
      rw [B.charPow_descendedChar_mk]
  have hspan : (Ideal.span {(p : ℤ_[p]) ^ twistValuationExponent B.descendedChar r} : Ideal ℤ_[p]) =
      Ideal.span {(p : ℤ_[p]) ^ twistValuationExponent χ r} := by
    rw [← span_charPow_sub_one_eq_span_pow B.descendedChar r hexB, hran,
      span_charPow_sub_one_eq_span_pow χ r hex]
  have hle_of_mem {a b : ℕ}
      (hmem : (p : ℤ_[p]) ^ a ∈ (Ideal.span {(p : ℤ_[p]) ^ b} : Ideal ℤ_[p])) : b ≤ a := by
    by_contra hlt
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_iff_add_one_le.mp (Nat.not_le.mp hlt))
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
    have hp_ne : (p : ℤ_[p]) ^ a ≠ 0 := pow_ne_zero a PadicInt.irreducible_p.ne_zero
    have hmul : (p : ℤ_[p]) ^ a * ((p : ℤ_[p]) * ((p : ℤ_[p]) ^ d * c)) =
        (p : ℤ_[p]) ^ a * 1 := by
      calc (p : ℤ_[p]) ^ a * ((p : ℤ_[p]) * ((p : ℤ_[p]) ^ d * c))
          = (p : ℤ_[p]) ^ (a + 1 + d) * c := by ring
        _ = (p : ℤ_[p]) ^ a * 1 := by rw [← hc, mul_one]
    have h1 : (p : ℤ_[p]) * ((p : ℤ_[p]) ^ d * c) = 1 := mul_left_cancel₀ hp_ne hmul
    exact PadicInt.irreducible_p.not_isUnit (isUnit_iff_exists_inv.mpr ⟨_, h1⟩)
  exact le_antisymm
    (hle_of_mem (hspan.symm ▸ Ideal.mem_span_singleton_self _))
    (hle_of_mem (hspan ▸ Ideal.mem_span_singleton_self _))

/-- Quotient descent preserves the Coates–Lichtenbaum order $w_r^{(p)}$ whenever $\chi^{(r)} \neq 1$
(`\label{thm:tate_twist_milnor_collapse}`). -/
theorem coatesLichtenbaumOrder_eq {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {χ : G →ₜ* ℤ_[p]ˣ}
    (B : RestrictedTateTwistBundle χ) (r : ℤ) (h : charPow χ r ≠ 1) :
    coatesLichtenbaumOrder B.descendedChar r = coatesLichtenbaumOrder χ r := by
  have hB : charPow B.descendedChar r ≠ 1 := (B.charPow_descendedChar_ne_one_iff r).mpr h
  rw [coatesLichtenbaumOrder_eq_pow B.descendedChar r hB, coatesLichtenbaumOrder_eq_pow χ r h,
    B.twistValuationExponent_eq r h]

end RestrictedTateTwistBundle

/-- Concrete Galois producer for `RestrictedTateTwistBundle` over $\mathbb{Q}$, compatible with
`quotientCyclotomicCharPow` (`\label{def:restricted_tate_twist_bundle}`). -/
@[expose] noncomputable def ratRestrictedTateTwistBundle (p : ℕ) [Fact p.Prime] :
    RestrictedTateTwistBundle (continuousLocalCyclotomicCharacter p ℚ) :=
  RestrictedTateTwistBundle.ofBot (continuousLocalCyclotomicCharacter p ℚ)

@[simp]
theorem ratRestrictedTateTwistBundle_charPow_two (p : ℕ) [Fact p.Prime]
    (σ : Field.absoluteGaloisGroup ℚ) :
    charPow (ratRestrictedTateTwistBundle p).descendedChar 2
      (σ : (ratRestrictedTateTwistBundle p).galoisQuotient) =
      quotientCyclotomicCharPow p ℚ ⊥ bot_le 2 σ :=
  rfl

/-- Explicit inhomogeneous-to-categorical degree-$1$ isomorphism for
$(\mathbb{Z}/p^n\mathbb{Z})(\chi^r)$ (`\label{thm:tate_twist_milnor_collapse}`). -/
@[expose]
noncomputable def h1ModPowEquiv {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ) :
    H1 G (ModPowTateTwist χ r n) ≃+ ModPowCohomology χ r 1 n :=
  explicitH1AddEquivContinuousCohomology G (ModPowTateTwist χ r n)

/-- Explicit inhomogeneous-to-categorical degree-$2$ isomorphism for
$(\mathbb{Z}/p^n\mathbb{Z})(\chi^r)$ (`\label{thm:tate_twist_milnor_collapse}`). -/
@[expose]
noncomputable def h2ModPowEquiv {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ) :
    H2 G (ModPowTateTwist χ r n) ≃+ ModPowCohomology χ r 2 n :=
  explicitH2AddEquivContinuousCohomology G (ModPowTateTwist χ r n)

/-- Additive equivalence identifying `H2 G (ModPowTateTwist χ r n)` with the level-$n$ object of
`tateCohomologyTower χ r 2` (`\label{thm:tate_twist_milnor_collapse}`). -/
@[expose] noncomputable def h2ModPowEquivTowerObj {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ)
    (n : ℕ) :
    H2 G (ModPowTateTwist χ r n) ≃+ (tateCohomologyTower χ r 2).obj (op n) :=
  (h2ModPowEquiv χ r n).trans (@ofDiscreteModuleRestrictScalarsIntEquiv.{0, u, u} ℤ_[p] _ _
    G _ _ _ (modPowTopRep χ r n) (ModPowTateTwist.instDiscreteTopology χ r n) 2)

/-- Exact Lagrange cardinality factorization along the universal-coefficient torsion-quotient short
exact sequence (`\label{thm:tate_twist_milnor_collapse}`). -/
theorem natCard_modPowCohomology_succ_eq_mul {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ)
    (k n : ℕ) :
    Nat.card (ModPowCohomology χ r (k + 1) n) =
      Nat.card (DivisibleCohomologyQuot χ r k n) *
        Nat.card (divisibleCohomologyTorsion χ r (k + 1) n) := by
  let f := torsionQuotientMap χ r k n
  let g := torsionSubgroupProj χ r k n
  have hf : Injective f := torsionQuotientInjective χ r k n
  have hfg : Exact f g := torsionQuotientExact χ r k n
  have hg : Surjective g := torsionQuotientSurjective χ r k n
  rw [← AddSubgroup.card_ker_mul_card_of_surjective (f := g) hg, AddMonoidHom.exact_iff.mp hfg]
  change Nat.card (Set.range f) * Nat.card (divisibleCohomologyTorsion χ r (k + 1) n) = _
  rw [Nat.card_congr (Equiv.ofInjective f hf).symm]

/-- Projective-limit comparison `PadicCohomology χ r 2 ≃ₗ[ℤ_[p]] (tateCohomologyTower χ r 2).lim`
from levelwise finiteness of explicit inhomogeneous `H1 G (ModPowTateTwist χ r n)`
(`\label{thm:tate_twist_milnor_collapse}`). -/
@[expose]
noncomputable def padicH2LimEquivOfFiniteExplicitH1 {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ)
    (hfin : ∀ n : ℕ, Finite (H1 G (ModPowTateTwist χ r n))) :
    PadicCohomology χ r 2 ≃ₗ[ℤ_[p]] (tateCohomologyTower χ r 2).lim :=
  padicCohomologySuccLimEquivOfFinite χ r 1 fun n ↦
    @Finite.of_equiv _ _ (hfin n) (h1ModPowEquiv χ r n).toEquiv

/-- **Flagship Synthesis I — Restricted $S$-Ramified Weight-$2$ Cohomology & Milnor Collapse**
(`\label{thm:tate_twist_milnor_collapse}`): whenever $\chi^{(2)} \neq 1$ and each finite-level
$H^1(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^2))$ is finite, $H^0(G, \mathbb{Z}_p(\chi^2)) = 0$,
$w_2^{(p)}(\chi) = p^{m_{\chi, 2}}$, finite-level $H^0$ has order $p^{\min(n, m_{\chi, 2})}$,
Bockstein sequences are exact, and $H^2(G, \mathbb{Z}_p(\chi^2)) \simeq_{\mathbb{Z}_p}
\varprojlim_n H^2(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^2))$. -/
theorem tateTwist_milnor_collapse {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (χ : G →ₜ* ℤ_[p]ˣ)
    (hχ : charPow χ 2 ≠ 1)
    (hfin₁ : ∀ n : ℕ, Finite (H1 G (ModPowTateTwist χ 2 n))) :
    Subsingleton (PadicTwoCohomology χ 0) ∧
      coatesLichtenbaumOrder χ 2 = p ^ twistValuationExponent χ 2 ∧
      (∀ n : ℕ, Nat.card (ModPowTwoCohomology χ 0 n) = p ^ min n (twistValuationExponent χ 2)) ∧
      (∀ m n i : ℕ,
        Exact (bocksteinDelta χ 2 m n i)
          (TauCeti.ContinuousCohomology.coeffMap
            (ofDiscreteModuleMap (bocksteinShortExact χ 2 m n).incl.toIntLinearMap
              (bocksteinShortExact χ 2 m n).incl_equivariant) (i + 1))) ∧
      Subsingleton (tateCohomologyTower χ 2 1).limOne ∧
      Nonempty (PadicTwoCohomology χ 2 ≃ₗ[ℤ_[p]] (tateCohomologyTower χ 2 2).lim) := by
  have hArt : ∀ n : ℕ, IsArtinian ℤ_[p] ((tateCohomologyTower χ 2 1).obj (op n)) := fun n ↦ by
    let e : H1 G (ModPowTateTwist χ 2 n) ≃ (tateCohomologyTower χ 2 1).obj (op n) :=
      ((h1ModPowEquiv χ 2 n).trans (@ofDiscreteModuleRestrictScalarsIntEquiv.{0, u, u} ℤ_[p] _ _
        G _ _ _ (modPowTopRep χ 2 n) (ModPowTateTwist.instDiscreteTopology χ 2 n) 1)).toEquiv
    have _ : Finite ((tateCohomologyTower χ 2 1).obj (op n)) := @Finite.of_equiv _ _ (hfin₁ n) e
    exact isArtinian_of_finite
  have hml : (tateCohomologyTower χ 2 1).IsMittagLeffler :=
    (tateCohomologyTower χ 2 1).isMittagLeffler_of_isArtinian
  exact ⟨subsingleton_h0_padic_of_charPow_ne_one χ 2 hχ,
    coatesLichtenbaumOrder_eq_pow χ 2 hχ,
    natCard_h0_modPow_eq_pow_min χ 2 hχ,
    fun m n i ↦ bockstein_longExact₁ χ 2 m n i,
    (tateCohomologyTower χ 2 1).subsingleton_limOne_of_isMittagLeffler hml,
    ⟨padicH2LimEquivOfFiniteExplicitH1 χ 2 hfin₁⟩⟩

end RestrictedTateTwistAndMilnor

/-! ### 2. Hochschild–Serre Spectral Descent Along $\mathbb{Z}_p$-Extensions -/

section HochschildSerreTateDescent

/-- Every finite-level Tate twist `ModPowTateTwist χ r n` is an additive $p$-primary torsion group
(`\label{thm:hochschild_serre_tate_descent}`). -/
theorem isAddPGroup_modPowTateTwist {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ) :
    IsAddPGroup p (ModPowTateTwist χ r n) :=
  fun x ↦ ⟨n, ModPowTateTwist.pow_nsmul_eq_zero χ r n x⟩

/-- The $p$-divisible Tate twist `DivisibleTateTwist χ r` is an additive $p$-primary torsion group
(`\label{thm:hochschild_serre_tate_descent}`). -/
theorem isAddPGroup_divisibleTateTwist {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) :
    IsAddPGroup p (DivisibleTateTwist χ r) :=
  fun z ↦ DivisibleTateTwist.exists_pow_nsmul_eq_zero χ r z

/-- Over the Galois group $\Gamma = \mathrm{Gal}(L/K)$ of any $\mathbb{Z}_p$-extension $L/K$,
$\mathrm{cd}_p(\mathrm{Gal}(L/K)) = 1$ and $H^2_{\mathrm{cont}}(\mathrm{Gal}(L/K), -)$ vanishes on
both $(\mathbb{Z}/p^n\mathbb{Z})(\chi^r)$ and $(\mathbb{Q}_p/\mathbb{Z}_p)(\chi^r)$
(`\label{thm:hochschild_serre_tate_descent}`). -/
theorem subsingleton_galois_H2_tateTwist_of_isZpExtension (p : ℕ) [Fact p.Prime] (K L : Type u)
    [Field K] [Field L] [Algebra K L] [IsZpExtension p K L]
    (χ : Gal(L/K) →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ) :
    cohomologicalDimensionAt.{u} p Gal(L/K) = 1 ∧
      Subsingleton (H2 Gal(L/K) (ModPowTateTwist χ r n)) ∧
      Subsingleton (H2 Gal(L/K) (DivisibleTateTwist χ r)) := by
  have hcd_eq := cohomologicalDimensionAt_galois_of_isZpExtension p K L
  obtain ⟨hΓ, hgen, hfin⟩ := proP_topGen_of_equiv_padicInt
    (IsZpExtension.nonempty_galoisEquiv (p := p) (K := K) (L := L)).some
  exact ⟨hcd_eq,
    subsingleton_H2_of_isProP_procyclic hΓ hgen hfin (ModPowTateTwist χ r n)
      (isAddPGroup_modPowTateTwist χ r n),
    subsingleton_H2_of_isProP_procyclic hΓ hgen hfin (DivisibleTateTwist χ r)
      (isAddPGroup_divisibleTateTwist χ r)⟩

section ProfiniteZpQuotient

variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  (N : Subgroup G) [N.Normal] [hNc : IsClosed (N : Set G)]

/-- **Degree-one finiteness reduction across a $\mathbb{Z}_p$-quotient**
(`\label{thm:hochschild_serre_tate_descent}`): because $(\mathbb{Z}/p^n\mathbb{Z})(\chi^r)^N$ is
finite, $H^1_{\mathrm{cont}}(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^r))$ is finite if and only if
$H^1_{\mathrm{cont}}(N, (\mathbb{Z}/p^n\mathbb{Z})(\chi^r))^\gamma$ is finite. -/
theorem finite_h1_modPow_iff_finite_invariants_discreteH1
    (κ : (G ⧸ N) ≃ₜ* Multiplicative ℤ_[p]) (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ) :
    let γ : G ⧸ N := κ.symm (Multiplicative.ofAdd 1)
    Finite (H1 G (ModPowTateTwist χ r n)) ↔
      Finite (invariants (intSmulEnd γ (DiscreteH1 N (ModPowTateTwist χ r n)))) := by
  intro γ
  let M := ModPowTateTwist χ r n
  have hcd : CohomologicalDimensionLE.{u} p (G ⧸ N) 1 :=
    cohomologicalDimensionLE_one_of_equiv_padicInt κ
  obtain ⟨_, h_ex, hres_surj⟩ :=
    infRes1_shortExact_of_cohomologicalDimensionLE_one N hcd (isAddPGroup_modPowTateTwist χ r n)
  obtain ⟨hΓ, hgen, htf⟩ := proP_topGen_of_equiv_padicInt κ
  have hMN_p : IsAddPGroup p (FixedPoints.addSubgroup N M) :=
    fun a ↦ ⟨n, Subtype.ext (ModPowTateTwist.pow_nsmul_eq_zero χ r n a.1)⟩
  let eLeft : H1 (G ⧸ N) (FixedPoints.addSubgroup N M) ≃+
      coinvariants (intSmulEnd γ (FixedPoints.addSubgroup N M)) :=
    H1ProPProcyclicAddEquiv hΓ hgen htf (FixedPoints.addSubgroup N M) hMN_p
  have _ : Finite (FixedPoints.addSubgroup N M) := Subtype.finite
  have _ : Finite (coinvariants (intSmulEnd γ (FixedPoints.addSubgroup N M))) :=
    Finite.of_surjective _ (Submodule.mkQ_surjective _)
  have _ : Finite (H1 (G ⧸ N) (FixedPoints.addSubgroup N M)) :=
    Finite.of_equiv _ eLeft.symm.toEquiv
  let eRight : H1ConjInvariants G M N ≃+ invariants (intSmulEnd γ (DiscreteH1 N M)) :=
    { toFun := fun x ↦ ⟨(discreteH1Equiv N M).symm x.1, mem_invariants_iff.mpr <| by
        obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective γ
        apply (discreteH1Equiv N M).injective
        rw [smulEnd_apply, ← hg, discreteH1_quot_smul_mk, AddEquiv.apply_symm_apply]
        exact (mem_H1ConjInvariants_iff G M N).mp x.2 g⟩
      invFun := fun y ↦ ⟨discreteH1Equiv N M y.1,
        (mem_H1ConjInvariants_iff G M N).mpr fun g ↦ by
          have hfix : (g : G ⧸ N) • y.1 = y.1 :=
            (forall_smul_eq_self_iff_topGen hgen y.1).mpr (mem_invariants_iff.mp y.2) g
          simpa using congrArg (discreteH1Equiv N M) hfix⟩
      left_inv := fun x ↦ Subtype.ext (AddEquiv.apply_symm_apply _ x.1)
      right_inv := fun y ↦ Subtype.ext (AddEquiv.symm_apply_apply _ y.1)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  refine ⟨fun _ ↦ Finite.of_equiv _ eRight.toEquiv (h := Finite.of_surjective _ hres_surj),
    fun hInv ↦ ?_⟩
  have hConjFin : Finite (H1ConjInvariants G M N) :=
    @Finite.of_equiv _ _ hInv eRight.symm.toEquiv
  let _ := Fintype.ofFinite (H1 (G ⧸ N) (FixedPoints.addSubgroup N M))
  let _ := @Fintype.ofFinite (H1ConjInvariants G M N) hConjFin
  exact (AddGroup.fintypeOfKerLeRange (explicitInfl1 G M N) (explicitResConj1 G M N)
    fun x hx ↦ (h_ex x).mp hx).finite

/-- **Flagship Synthesis II — Hochschild–Serre Spectral Descent for Tate Twists**
(`\label{thm:hochschild_serre_tate_descent}`): across $G / N \simeq_{\mathrm{top}} \mathbb{Z}_p$
with topological generator $\gamma = \kappa^{-1}(1)$, both $(\mathbb{Z}/p^n\mathbb{Z})(\chi^r)$ and
$(\mathbb{Q}_p/\mathbb{Z}_p)(\chi^r)$ fit into short exact coinvariant–invariant descent sequences
with exact finiteness and cardinality criteria. -/
theorem hochschildSerre_tate_descent (κ : (G ⧸ N) ≃ₜ* Multiplicative ℤ_[p])
    (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ) :
    let γ : G ⧸ N := κ.symm (Multiplicative.ofAdd 1)
    (∃ (f : coinvariants (intSmulEnd γ (DiscreteH1 N (ModPowTateTwist χ r n))) →+
          H2 G (ModPowTateTwist χ r n))
        (g : H2 G (ModPowTateTwist χ r n) →+
          invariants (intSmulEnd γ (DiscreteH2 N (ModPowTateTwist χ r n)))),
        Injective f ∧ Exact f g ∧ Surjective g) ∧
      (Finite (H2 G (ModPowTateTwist χ r n)) ↔
        Finite (coinvariants (intSmulEnd γ (DiscreteH1 N (ModPowTateTwist χ r n)))) ∧
          Finite (invariants (intSmulEnd γ (DiscreteH2 N (ModPowTateTwist χ r n))))) ∧
      Nat.card (H2 G (ModPowTateTwist χ r n)) =
        Nat.card (coinvariants (intSmulEnd γ (DiscreteH1 N (ModPowTateTwist χ r n)))) *
          Nat.card (invariants (intSmulEnd γ (DiscreteH2 N (ModPowTateTwist χ r n)))) ∧
      (∃ (f' : coinvariants (intSmulEnd γ (DiscreteH1 N (DivisibleTateTwist χ r))) →+
            H2 G (DivisibleTateTwist χ r))
          (g' : H2 G (DivisibleTateTwist χ r) →+
            invariants (intSmulEnd γ (DiscreteH2 N (DivisibleTateTwist χ r)))),
          Injective f' ∧ Exact f' g' ∧ Surjective g') :=
  ⟨hochschildSerre_zpQuotient_shortExact N κ (isAddPGroup_modPowTateTwist χ r n),
    finite_H2_iff_of_zpQuotient N κ (isAddPGroup_modPowTateTwist χ r n),
    natCard_H2_eq_mul_of_zpQuotient N κ (isAddPGroup_modPowTateTwist χ r n),
    hochschildSerre_zpQuotient_shortExact N κ (isAddPGroup_divisibleTateTwist χ r)⟩

/-- Explicit isomorphism $H^2_{\mathrm{cont}}(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^r)) \simeq_+
H^1_{\mathrm{cont}}(N, (\mathbb{Z}/p^n\mathbb{Z})(\chi^r))_\gamma$ when
$H^2_{\mathrm{cont}}(N, (\mathbb{Z}/p^n\mathbb{Z})(\chi^r))^\gamma = 0$
(`\label{thm:hochschild_serre_tate_descent}`). -/
@[expose] noncomputable def h2ModPowEquivCoinvariantsOfSubsingleton
    (κ : (G ⧸ N) ≃ₜ* Multiplicative ℤ_[p]) (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ)
    (hvan : Subsingleton (invariants (intSmulEnd (κ.symm (Multiplicative.ofAdd 1))
      (DiscreteH2 N (ModPowTateTwist χ r n))))) :
    H2 G (ModPowTateTwist χ r n) ≃+
      coinvariants (intSmulEnd (κ.symm (Multiplicative.ofAdd 1))
        (DiscreteH1 N (ModPowTateTwist χ r n))) := by
  have h1 := hochschildSerre_zpQuotient_shortExact N κ (isAddPGroup_modPowTateTwist χ r n)
  let f := Classical.choose h1
  have h2 := Classical.choose_spec h1
  let g := Classical.choose h2
  obtain ⟨hf_inj, hfg_ex, _⟩ := Classical.choose_spec h2
  exact (AddEquiv.ofBijective f ⟨hf_inj, fun y ↦ (hfg_ex y).mp (hvan.elim (g y) 0)⟩).symm

/-- Explicit isomorphism $H^2_{\mathrm{cont}}(G, (\mathbb{Q}_p/\mathbb{Z}_p)(\chi^r)) \simeq_+
H^1_{\mathrm{cont}}(N, (\mathbb{Q}_p/\mathbb{Z}_p)(\chi^r))_\gamma$ when
$H^2_{\mathrm{cont}}(N, (\mathbb{Q}_p/\mathbb{Z}_p)(\chi^r))^\gamma = 0$
(`\label{thm:hochschild_serre_tate_descent}`). -/
@[expose] noncomputable def h2DivisibleEquivCoinvariantsOfSubsingleton
    (κ : (G ⧸ N) ≃ₜ* Multiplicative ℤ_[p]) (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ)
    (hvan : Subsingleton (invariants (intSmulEnd (κ.symm (Multiplicative.ofAdd 1))
      (DiscreteH2 N (DivisibleTateTwist χ r))))) :
    H2 G (DivisibleTateTwist χ r) ≃+
      coinvariants (intSmulEnd (κ.symm (Multiplicative.ofAdd 1))
        (DiscreteH1 N (DivisibleTateTwist χ r))) := by
  have h1 := hochschildSerre_zpQuotient_shortExact N κ (isAddPGroup_divisibleTateTwist χ r)
  let f := Classical.choose h1
  have h2 := Classical.choose_spec h1
  let g := Classical.choose h2
  obtain ⟨hf_inj, hfg_ex, _⟩ := Classical.choose_spec h2
  exact (AddEquiv.ofBijective f ⟨hf_inj, fun y ↦ (hfg_ex y).mp (hvan.elim (g y) 0)⟩).symm

/-- Weight-$2$ finiteness and cardinality collapse for `ModPowTwoCohomology χ 2 n` under
$H^2(N, (\mathbb{Z}/p^n\mathbb{Z})(\chi^2))^\gamma = 0$
(`\label{thm:hochschild_serre_tate_descent}`). -/
theorem hochschildSerre_modPowTwo_collapse (κ : (G ⧸ N) ≃ₜ* Multiplicative ℤ_[p])
    (χ : G →ₜ* ℤ_[p]ˣ) (n : ℕ)
    (hvan : Subsingleton (invariants (intSmulEnd (κ.symm (Multiplicative.ofAdd 1))
      (DiscreteH2 N (ModPowTateTwist χ 2 n))))) :
    let γ : G ⧸ N := κ.symm (Multiplicative.ofAdd 1)
    (Finite (ModPowTwoCohomology χ 2 n) ↔
      Finite (coinvariants (intSmulEnd γ (DiscreteH1 N (ModPowTateTwist χ 2 n))))) ∧
      Nat.card (ModPowTwoCohomology χ 2 n) =
        Nat.card (coinvariants (intSmulEnd γ (DiscreteH1 N (ModPowTateTwist χ 2 n)))) := by
  intro γ
  let e : ModPowTwoCohomology χ 2 n ≃+
      coinvariants (intSmulEnd γ (DiscreteH1 N (ModPowTateTwist χ 2 n))) :=
    (h2ModPowEquiv χ 2 n).symm.trans (h2ModPowEquivCoinvariantsOfSubsingleton N κ χ 2 n hvan)
  exact ⟨e.toEquiv.finite_iff, Nat.card_congr e.toEquiv⟩

end ProfiniteZpQuotient

end HochschildSerreTateDescent

/-! ### 3. Kummer $S$-Class Group Duality & Cyclotomic Twist Contraction -/

section KummerSClassDuality

/-- Coordinate additive equivalence between `ModPowTateTwist χ 2 n` and the biquadratic
roots-of-unity line $\mu_{p^n}(E)^{\otimes 2}$ over a field $E$ containing a primitive $p^n$-th
root of unity $\zeta$ (`\label{thm:kummer_s_class_tate_duality}`). -/
@[expose]
noncomputable def modPowTwoAddEquivMuTensorSq {p : ℕ} [hp : Fact p.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[p]ˣ) {E : Type*} [Field E] {n : ℕ} {ζ : E}
    (hζ : IsPrimitiveRoot ζ (p ^ n)) :
    ModPowTateTwist χ 2 n ≃+ muTensorSq E (p ^ n) :=
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  (ModPowTateTwist.toZModAddEquiv χ 2 n).trans (zmodLinearEquivMuTensorSq hζ).toAddEquiv

/-- Identification of the $\mu_{p^n}(E)^{\otimes 2}$-valued Pontryagin–Tate dual
`muSqDual E (p^n) M` with additive homomorphisms $M \to_+ (\mathbb{Z}/p^n\mathbb{Z})(\chi^2)$
(`\label{thm:kummer_s_class_tate_duality}`). -/
@[expose]
noncomputable def muSqDualEquivHomModPowTwo {p : ℕ} [hp : Fact p.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[p]ˣ) {E : Type*} [Field E] {n : ℕ} {ζ : E}
    (hζ : IsPrimitiveRoot ζ (p ^ n)) (M : Type*) [AddCommGroup M] [Module (ZMod (p ^ n)) M] :
    muSqDual E (p ^ n) M ≃+ (M →+ ModPowTateTwist χ 2 n) :=
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  let eSq : muTensorSq E (p ^ n) ≃ₗ[ZMod (p ^ n)] ZMod (p ^ n) :=
    (zmodLinearEquivMuTensorSq hζ).symm
  let eM : ZMod (p ^ n) ≃+ ModPowTateTwist χ 2 n := (ModPowTateTwist.toZModAddEquiv χ 2 n).symm
  let eZ : (M →+ ZMod (p ^ n)) ≃+ (M →+ ModPowTateTwist χ 2 n) :=
    { toFun := fun f ↦ eM.toAddMonoidHom.comp f
      invFun := fun g ↦ eM.symm.toAddMonoidHom.comp g
      left_inv := fun f ↦ AddMonoidHom.ext fun x ↦ eM.symm_apply_apply (f x)
      right_inv := fun g ↦ AddMonoidHom.ext fun x ↦ eM.apply_symm_apply (g x)
      map_add' := fun f₁ f₂ ↦ AddMonoidHom.ext fun x ↦ map_add eM (f₁ x) (f₂ x) }
  ((LinearEquiv.congrRight eSq).toAddEquiv.trans
    (AddMonoidHom.toZModLinearMapEquiv (p ^ n)).symm).trans eZ

/-- Specialization identifying $\mathrm{Hom}_{\mathbb{Z}/p^n}(\mathrm{Cl}_{S_E}(R_E)[p^n],
\mu_{p^n}(E)^{\otimes 2})$ with $\mathrm{Hom}(\mathrm{Cl}_{S_E}(R_E)[p^n],
(\mathbb{Z}/p^n\mathbb{Z})(\chi^2))$ (`\label{thm:kummer_s_class_tate_duality}`). -/
@[expose] noncomputable def sClassTorsionSqDualEquivHomModPowTwo {p : ℕ} [Fact p.Prime] {G : Type u}
    [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[p]ˣ) {E : Type*} [Field E] (R_E : Type*)
    [CommRing R_E] [IsDedekindDomain R_E] (S_E : Set (HeightOneSpectrum R_E)) {n : ℕ} {ζ : E}
    (hζ : IsPrimitiveRoot ζ (p ^ n)) :
    muSqDual E (p ^ n) (Additive (sClassGroupTorsion R_E S_E (p ^ n))) ≃+
      (Additive (sClassGroupTorsion R_E S_E (p ^ n)) →+ ModPowTateTwist χ 2 n) :=
  muSqDualEquivHomModPowTwo χ hζ (Additive (sClassGroupTorsion R_E S_E (p ^ n)))

/-- Exact cardinality of the $\mu_{p^n}(E)^{\otimes 2}$-Tate dual of $H^1_{\mathrm{ur}, S_E}(G_E,
\mu_{p^n})$ over a number field $E$ containing $\zeta_{p^n}$
(`\label{thm:kummer_s_class_tate_duality}`). -/
theorem natCard_muSqDual_unramifiedKummerH1_primePow {p : ℕ} [hp : Fact p.Prime] {E : Type*}
    [Field E] [NumberField E] (S_E : Finset (HeightOneSpectrum (𝓞 E))) (n : ℕ) {ζ : E}
    (hζ : IsPrimitiveRoot ζ (p ^ n)) :
    Nat.card (muSqDual E (p ^ n)
      (unramifiedKummerH1Subgroup (𝓞 E) E (S_E : Set (HeightOneSpectrum (𝓞 E))) (p ^ n)
        (primePow_cast_ne_zero_numberField (K := E) hp.out n))) =
      (p ^ n) ^ (Fintype.card (NumberField.InfinitePlace E) + S_E.card) *
        Nat.card (muSqDual E (p ^ n)
          (Additive (sClassGroupTorsion (𝓞 E) (S_E : Set (HeightOneSpectrum (𝓞 E))) (p ^ n)))) := by
  have _ : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  let hm := primePow_cast_ne_zero_numberField (K := E) hp.out n
  have _ : Finite (unramifiedKummerH1Subgroup (𝓞 E) E (S_E : Set (HeightOneSpectrum (𝓞 E)))
      (p ^ n) hm) :=
    finite_unramifiedKummerH1_primePow S_E hp.out n
  rw [natCard_muSqDual hζ _, (natCard_sClassTorsionSqDual
    (S_E : Set (HeightOneSpectrum (𝓞 E))) hζ).1]
  have hcongr := (Nat.card_congr
    (selmerAddEquivUnramifiedKummerH1 (𝓞 E) E (S_E : Set (HeightOneSpectrum (𝓞 E))) (p ^ n)
      hm).symm.toEquiv).trans (Nat.card_congr Additive.toMul)
  rw [hcongr, natCard_selmerGroup_numberField_of_isPrimitiveRoot S_E (p ^ n) hζ]

/-- **Flagship Synthesis III — Kummer $S$-Class Group Pontryagin–Tate Duality & Twist Contraction**
(`\label{thm:kummer_s_class_tate_duality}`): over a number field $E$ containing a primitive
$p^n$-th root of unity $\zeta$, the multiplicative, cohomological, and $\mu_{p^n}^{\otimes 2}$-dual
restricted Kummer sequences are short exact, $H^1_{\mathrm{ur}, S_E}(G_E, \mu_{p^n})$ is finite,
and $\mathrm{Hom}(\mathrm{Cl}_{S_E}(\mathcal{O}_E)[p^n], \mu_{p^n}^{\otimes 2})$ identifies
canonically with $\mathrm{Hom}(\mathrm{Cl}_{S_E}(\mathcal{O}_E)[p^n], \mu_{p^n})(1)$. -/
theorem kummer_sClass_tate_duality {p : ℕ} [hp : Fact p.Prime] {E : Type*} [Field E]
    [NumberField E] (S_E : Finset (HeightOneSpectrum (𝓞 E))) (n : ℕ) {ζ : E}
    (hζ : IsPrimitiveRoot ζ (p ^ n)) :
    let Sset : Set (HeightOneSpectrum (𝓞 E)) := (S_E : Set (HeightOneSpectrum (𝓞 E)))
    let hm := primePow_cast_ne_zero_numberField (K := E) hp.out n
    (Injective (sUnitToSelmerHom (𝓞 E) E Sset (p ^ n)) ∧
      Function.MulExact (sUnitToSelmerHom (𝓞 E) E Sset (p ^ n))
        (selmerToSClassTorsionHom (𝓞 E) E Sset (p ^ n)) ∧
      Surjective (selmerToSClassTorsionHom (𝓞 E) E Sset (p ^ n))) ∧
      (Injective (sUnitToUnramifiedKummerH1LinearMap (𝓞 E) E Sset (p ^ n) hm) ∧
        Exact (sUnitToUnramifiedKummerH1LinearMap (𝓞 E) E Sset (p ^ n) hm)
          (unramifiedKummerH1ToSClassTorsionLinearMap (𝓞 E) E Sset (p ^ n) hm) ∧
        Surjective (unramifiedKummerH1ToSClassTorsionLinearMap (𝓞 E) E Sset (p ^ n) hm)) ∧
      Finite (unramifiedKummerH1Subgroup (𝓞 E) E Sset (p ^ n) hm) ∧
      Nonempty (muTwist E (p ^ n) (muDual E (p ^ n) (Additive (sClassGroupTorsion (𝓞 E) Sset
        (p ^ n)))) ≃ₗ[ZMod (p ^ n)] muSqDual E (p ^ n)
        (Additive (sClassGroupTorsion (𝓞 E) Sset (p ^ n)))) ∧
      (Injective (muSqDualMap E (p ^ n) (selmerToSClassTorsionLinearMap (𝓞 E) E Sset (p ^ n))) ∧
        Exact (muSqDualMap E (p ^ n) (selmerToSClassTorsionLinearMap (𝓞 E) E Sset (p ^ n)))
          (muSqDualMap E (p ^ n) (sUnitToSelmerLinearMap (𝓞 E) E Sset (p ^ n))) ∧
        Surjective (muSqDualMap E (p ^ n)
          (sUnitToSelmerLinearMap (𝓞 E) E Sset (p ^ n)))) := by
  have _ : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  let Sset : Set (HeightOneSpectrum (𝓞 E)) := (S_E : Set (HeightOneSpectrum (𝓞 E)))
  let hm := primePow_cast_ne_zero_numberField (K := E) hp.out n
  exact ⟨restrictedKummer_shortExact (𝓞 E) E Sset (p ^ n),
    cohomologicalRestrictedKummer_shortExact (𝓞 E) E Sset (p ^ n) hm,
    finite_unramifiedKummerH1_primePow S_E hp.out n,
    ⟨sClassTorsionDualTwistEquivSqDual (𝓞 E) Sset hζ⟩,
    dualRestrictedKummer_shortExact S_E hζ⟩

end KummerSClassDuality

/-! ### 4. Coates–Lichtenbaum / Iwasawa $\Lambda$-Torsion Finiteness -/

section CoatesLichtenbaumH2Finiteness

/-- **Six-way chapter equivalence for non-exceptional twists**
(`\label{prop:tfae_non_exceptional_twisted_module}`). -/
theorem tfae_nonExceptional_twisted_module {O : Type*} [CommRing O] [IsDomain O] [CharZero O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
    (u : principalUnits O) (k : ℤ) {M : Type*} [AddCommGroup M] [Module O M] [Module O⟦X⟧ M]
    [IsScalarTower O O⟦X⟧ M] [Module.Finite O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M) {F : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {F}) :
    [¬ (Module.annihilator O⟦X⟧ (TwistedModule O (u ^ k) M) ≤ Ideal.span {(X : O⟦X⟧)}),
     evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (-k))) F ≠ 0,
     ¬ twistSeries (((u ^ k : principalUnits O) : Oˣ) : O) ∣ F,
     Finite (Submodule.torsionBy O⟦X⟧ M (twistSeries (((u ^ k : principalUnits O) : Oˣ) : O))),
     Finite (QuotSMulTop (twistSeries (((u ^ k : principalUnits O) : Oˣ) : O)) M),
     k ∉ exceptionalTwistSet u M].TFAE := by
  have h6 := tfae_coates_lichtenbaum_finiteness u k hM hchar
  tfae_have 1 ↔ 5 := not_annihilator_twisted_le_span_X_iff_finite u k
  tfae_have 2 ↔ 3 := h6.out 1 2
  tfae_have 2 ↔ 4 := h6.out 1 5
  tfae_have 2 ↔ 5 := h6.out 1 6
  tfae_have 5 ↔ 6 := not_not.symm
  tfae_finish

/-- **Coates–Lichtenbaum Euler characteristic, finite-layer invariant/coinvariant equality, and
mod-$p^n$ stabilization** (`\label{prop:tfae_non_exceptional_twisted_module}`). -/
theorem coatesLichtenbaum_eulerChar_and_stabilizes {p : ℕ} [Fact p.Prime]
    (u : principalUnits ℤ_[p]) (k : ℤ) {X : Type*} [AddCommGroup X] [Module ℤ_[p] X]
    [Module ℤ_[p]⟦X⟧ X] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ X] [Module.Finite ℤ_[p]⟦X⟧ X]
    {F : ℤ_[p]⟦X⟧} (hchar : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ X = Ideal.span {F})
    (hnon : ¬ (Module.annihilator ℤ_[p]⟦X⟧ (TwistedModule ℤ_[p] (u ^ k) X) ≤
      Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧)}))
    (A : Type*) [AddCommGroup A] [Module ℤ_[p]⟦X⟧ A] [Finite A] :
    let θ := twistSeries (((u ^ k : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p])
    evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (-k))) F ≠ 0 ∧
      Nat.card (QuotSMulTop θ X) =
        Nat.card (Submodule.torsionBy ℤ_[p]⟦X⟧ X θ) *
          Nat.card (ResidueField ℤ_[p]) ^
            (IsDiscreteValuationRing.addVal ℤ_[p]
              (evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (-k))) F)).toNat ∧
      Nat.card (Submodule.torsionBy ℤ_[p]⟦X⟧ A θ) = Nat.card (QuotSMulTop θ A) ∧
      (∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        Nonempty (QuotSMulTop θ X ≃ₗ[ℤ_[p]] ModPowTwistedCoinvariants u k X n) ∧
          Nat.card (ModPowTwistedCoinvariants u k X n) = Nat.card (QuotSMulTop θ X)) := by
  obtain ⟨hne, heuler⟩ := twisted_eulerChar_of_not_annihilator_le_span_X u k hchar hnon
  obtain ⟨-, -, hstab⟩ := modPowTwistedCoinvariants_stabilizes u k hnon
  exact ⟨hne, heuler, natCard_twisted_torsion_eq_quotient_of_finite u k A, hstab⟩

/-- **Flagship Synthesis IV — Coates–Lichtenbaum $\Lambda$-Torsion Finiteness of
$H^2_{\mathrm{cont}}(G, \mathbb{Z}_p(\chi^2))$** (`\label{thm:coates_lichtenbaum_h2_finiteness}`):
let $X$ be a finitely generated $\mathbb{Z}_p\llbracket X \rrbracket$-module whose twist at $u^k$
satisfies $\mathrm{Ann}_\Lambda(X\langle u^k \rangle) \not\subseteq (X)$, paired via surjective
finite-level Kummer–Pontryagin bridges with a profinite $\mathbb{Z}_p$-tower
$G / N \simeq_{\mathrm{top}} \mathbb{Z}_p$ satisfying
$H^2(N, (\mathbb{Z}/p^n\mathbb{Z})(\chi^2))^\gamma = 0$ and finite
$H^1(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^2))$. Then $X$ is $\Lambda$-torsion, $X[\theta]$ and
$X / \theta X$ are finite, and $H^2_{\mathrm{cont}}(G, \mathbb{Z}_p(\chi^2))$ is **finite** of
cardinality at most $\#(X / \theta X)$. -/
theorem coatesLichtenbaum_h2_finiteness {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (N : Subgroup G) [N.Normal] [IsClosed (N : Set G)]
    (κ : (G ⧸ N) ≃ₜ* Multiplicative ℤ_[p]) (χ : G →ₜ* ℤ_[p]ˣ)
    (u : principalUnits ℤ_[p]) (k : ℤ)
    {X : Type v} [AddCommGroup X] [Module ℤ_[p] X] [Module ℤ_[p]⟦X⟧ X]
    [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ X] [Module.Finite ℤ_[p]⟦X⟧ X]
    (hnon : ¬ (Module.annihilator ℤ_[p]⟦X⟧ (TwistedModule ℤ_[p] (u ^ k) X) ≤
      Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧)}))
    (bridge : ∀ n : ℕ,
      QuotSMulTop (twistSeries (((u ^ k : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p])) X →+
        coinvariants (intSmulEnd (κ.symm (Multiplicative.ofAdd 1))
          (DiscreteH1 N (ModPowTateTwist χ 2 n))))
    (hbridge_surj : ∀ n : ℕ, Surjective (bridge n))
    (hH2_van : ∀ n : ℕ, Subsingleton (invariants (intSmulEnd (κ.symm (Multiplicative.ofAdd 1))
      (DiscreteH2 N (ModPowTateTwist χ 2 n)))))
    (hH1_fin : ∀ n : ℕ, Finite (H1 G (ModPowTateTwist χ 2 n))) :
    let θ := twistSeries (((u ^ k : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p])
    Module.IsTorsion ℤ_[p]⟦X⟧ X ∧
      Finite (Submodule.torsionBy ℤ_[p]⟦X⟧ X θ) ∧
      Finite (QuotSMulTop θ X) ∧
      Finite (PadicTwoCohomology χ 2) ∧
      Nat.card (PadicTwoCohomology χ 2) ≤ Nat.card (QuotSMulTop θ X) := by
  intro θ
  have hFinQuot : Finite (QuotSMulTop θ X) :=
    (not_annihilator_twisted_le_span_X_iff_finite u k).mp hnon
  have hTors : Module.IsTorsion ℤ_[p]⟦X⟧ X :=
    isTorsion_of_finite_quotSMulTop_twist (u ^ k) hFinQuot
  have _ : UniqueFactorizationMonoid ℤ_[p]⟦X⟧ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid (R := ℤ_[p]⟦X⟧)
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  obtain ⟨F, hchar⟩ : ∃ F : ℤ_[p]⟦X⟧, TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ X = Ideal.span {F} :=
    ⟨_, (Submodule.IsPrincipal.span_singleton_generator _).symm⟩
  have hFinTors : Finite (Submodule.torsionBy ℤ_[p]⟦X⟧ X θ) :=
    ((tfae_coates_lichtenbaum_finiteness u k hTors hchar).out 6 5).mp hFinQuot
  have _ : Fintype (QuotSMulTop θ X) := @Fintype.ofFinite _ hFinQuot
  have hTowerFin : ∀ n : ℕ, Finite ((tateCohomologyTower χ 2 2).obj (op n)) := fun n ↦ by
    have hCoinvFin : Finite (coinvariants (intSmulEnd (κ.symm (Multiplicative.ofAdd 1))
        (DiscreteH1 N (ModPowTateTwist χ 2 n)))) :=
      Finite.of_surjective (bridge n) (hbridge_surj n)
    have hH2Fin : Finite (H2 G (ModPowTateTwist χ 2 n)) :=
      @Finite.of_equiv _ _ hCoinvFin
        (h2ModPowEquivCoinvariantsOfSubsingleton N κ χ 2 n (hH2_van n)).symm.toEquiv
    exact @Finite.of_equiv _ _ hH2Fin (h2ModPowEquivTowerObj χ 2 n).toEquiv
  have hTowerBdd : ∀ n : ℕ,
      Nat.card ((tateCohomologyTower χ 2 2).obj (op n)) ≤ Nat.card (QuotSMulTop θ X) := fun n ↦ by
    rw [← Nat.card_congr (h2ModPowEquivTowerObj χ 2 n).toEquiv,
      Nat.card_congr (h2ModPowEquivCoinvariantsOfSubsingleton N κ χ 2 n (hH2_van n)).toEquiv]
    exact Nat.card_le_card_of_surjective (bridge n) (hbridge_surj n)
  obtain ⟨hLimFin, hLimCard⟩ :=
    finite_and_natCard_lim_le_of_bdd (tateCohomologyTower χ 2 2) (Nat.card (QuotSMulTop θ X))
      hTowerFin hTowerBdd
  let ePadic := padicH2LimEquivOfFiniteExplicitH1 χ 2 hH1_fin
  have hPadicFin : Finite (PadicTwoCohomology χ 2) :=
    @Finite.of_equiv _ _ hLimFin ePadic.symm.toEquiv
  have hPadicCard : Nat.card (PadicTwoCohomology χ 2) ≤ Nat.card (QuotSMulTop θ X) := by
    rwa [Nat.card_congr ePadic.toEquiv]
  exact ⟨hTors, hFinTors, hFinQuot, hPadicFin, hPadicCard⟩

/-- **$\lambda$-invariant bound on exceptional integer twists**
(`\label{thm:coates_lichtenbaum_h2_finiteness}`): for any odd prime $p$, any nontrivial principal
unit $u \in (1 + p\mathbb{Z}_p) \setminus \{1\}$, and any finitely generated torsion
$\mathbb{Z}_p\llbracket X \rrbracket$-module $X$, the sets of integer twists $r \in \mathbb{Z}$ at
which $X[u^r(1 + X) - 1]$ or $X / (u^r(1 + X) - 1) X$ fail to be finite coincide, have cardinality
at most $\lambda_{\mathbb{Z}_p}(X)$, and vanish for all sufficiently large $|r|$. -/
theorem ncard_exceptionalTwists_le_lambdaInvariant {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {u : principalUnits ℤ_[p]} (hu1 : u ≠ 1) {X : Type*} [AddCommGroup X] [Module ℤ_[p] X]
    [Module ℤ_[p]⟦X⟧ X] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ X] [Module.Finite ℤ_[p]⟦X⟧ X]
    (hX : Module.IsTorsion ℤ_[p]⟦X⟧ X) :
    {r : ℤ | ¬ Finite (Submodule.torsionBy ℤ_[p]⟦X⟧ X
      (twistSeries (((u ^ r : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p])))} =
        exceptionalTwistSet u X ∧
      (exceptionalTwistSet u X).Finite ∧
      (exceptionalTwistSet u X).ncard ≤ TauCeti.Iwasawa.lambdaInvariant ℤ_[p] X ∧
      ∃ R₀ : ℕ, ∀ r : ℤ, R₀ ≤ r.natAbs →
        Finite (Submodule.torsionBy ℤ_[p]⟦X⟧ X
          (twistSeries (((u ^ r : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p]))) ∧
          Finite (QuotSMulTop
            (twistSeries (((u ^ r : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p])) X) := by
  have _ : UniqueFactorizationMonoid ℤ_[p]⟦X⟧ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid (R := ℤ_[p]⟦X⟧)
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  obtain ⟨F, hchar⟩ : ∃ F : ℤ_[p]⟦X⟧, TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ X = Ideal.span {F} :=
    ⟨_, (Submodule.IsPrincipal.span_singleton_generator _).symm⟩
  have heq : {r : ℤ | ¬ Finite (Submodule.torsionBy ℤ_[p]⟦X⟧ X
      (twistSeries (((u ^ r : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p])))} =
      exceptionalTwistSet u X := by
    ext r
    exact not_congr ((tfae_coates_lichtenbaum_finiteness u r hX hchar).out 5 6)
  obtain ⟨hfin, hle⟩ := padicInt_finite_exceptionalTwistSet hp hu1 hX
  have hu_inf : ¬ IsOfFinOrder (u : ℤ_[p]ˣ) :=
    TauCeti.not_isOfFinOrder_of_mem_unitsPrincipal one_pos (fun h2 ↦ absurd h2 hp)
      (principalUnits_padicInt_eq p ▸ u.2) (fun h ↦ hu1 (Subtype.ext h))
  exact ⟨heq, hfin, hle, exists_natAbs_ge_finite_twisted_coinvariants hu_inf hX⟩

end CoatesLichtenbaumH2Finiteness

/-! ### 5. Unconditional Classical Instantiations over $F = \mathbb{Q}$ & Sharpness Suite -/

section ClassicalInstantiationsAndSharpness

/-- Global Coates–Lichtenbaum invariant $w_2(\mathbb{Q}) := \prod_p w_2^{(p)}(\mathbb{Q})$ across
all prime numbers $p$ (`\label{thm:rational_tate_twist_instantiation}`). -/
@[expose] noncomputable def ratGlobalW2 : ℕ :=
  ∏ᶠ q : {p : ℕ // p.Prime},
    @coatesLichtenbaumOrder q.1 ⟨q.2⟩ (Field.absoluteGaloisGroup ℚ) _ _ _
      (@continuousLocalCyclotomicCharacter q.1 ⟨q.2⟩ ℚ _) 2

/-- **Unconditional evaluation of the Euler product $w_2(\mathbb{Q}) = 24$** across all primes
(`\label{thm:rational_tate_twist_instantiation}`). -/
theorem ratGlobalW2_eq_twenty_four : ratGlobalW2 = 24 := by
  let p2 : {p : ℕ // p.Prime} := ⟨2, Nat.prime_two⟩
  let p3 : {p : ℕ // p.Prime} := ⟨3, Nat.prime_three⟩
  let f : {p : ℕ // p.Prime} → ℕ := fun q ↦
    @coatesLichtenbaumOrder q.1 ⟨q.2⟩ (Field.absoluteGaloisGroup ℚ) _ _ _
      (@continuousLocalCyclotomicCharacter q.1 ⟨q.2⟩ ℚ _) 2
  have hsub : Function.mulSupport f ⊆ ({p2, p3} : Finset {p : ℕ // p.Prime}) := by
    intro q hq
    rw [Function.mem_mulSupport] at hq
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    by_contra hnot
    rw [not_or] at hnot
    have hne2 : q.1 ≠ 2 := fun h ↦ hnot.1 (Subtype.ext h)
    have hne3 : q.1 ≠ 3 := fun h ↦ hnot.2 (Subtype.ext h)
    have hne4 : q.1 ≠ 4 := fun h ↦ absurd (h ▸ q.2) (by decide)
    have hp2_ge : 2 ≤ q.1 := q.2.two_le
    have hp5 : 5 ≤ q.1 := by omega
    exact hq (@rat_coatesLichtenbaumOrder_two_eq_one_of_five_le q.1 ⟨q.2⟩ hp5)
  have h23 : p2 ≠ p3 := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  change ∏ᶠ q, f q = 24
  rw [finprod_eq_prod_of_mulSupport_subset f hsub, Finset.prod_pair h23]
  exact rat_coatesLichtenbaum_product_twenty_four

/-- **Flagship Synthesis V — Unconditional Classical Instantiations over $F = \mathbb{Q}$**
(`\label{thm:rational_tate_twist_instantiation}`): $w_2^{(p)}(\mathbb{Q}) = 1$ for $p \ge 5$,
$w_2^{(3)}(\mathbb{Q}) = 3$, $w_2^{(2)}(\mathbb{Q}) = 8$, $w_2(\mathbb{Q}) = 24$, and for every odd
prime $p$ and $n \in \mathbb{N}$, $\#\mathrm{Sel}_{p^n}(\mathbb{Q}, \emptyset) = 1$ whereas
$\#\mathrm{Sel}_{p^n}(\mathbb{Q}, \{(p)\}) = \#H^1_{\mathrm{ur}, \{(p)\}}(G_{\mathbb{Q}},
\mu_{p^n}) = p^n$. -/
theorem rational_tateTwist_instantiation {p : ℕ} [hp : Fact p.Prime] (hodd : Odd p) (n : ℕ) :
    (5 ≤ p → coatesLichtenbaumOrder (continuousLocalCyclotomicCharacter p ℚ) 2 = 1) ∧
      coatesLichtenbaumOrder (continuousLocalCyclotomicCharacter 3 ℚ) 2 = 3 ∧
      coatesLichtenbaumOrder (continuousLocalCyclotomicCharacter 2 ℚ) 2 = 8 ∧
      ratGlobalW2 = 24 ∧
      Nat.card (SelmerGroup ℤ ℚ (∅ : Set (HeightOneSpectrum ℤ)) (p ^ n)) = 1 ∧
      (Nat.card (SelmerGroup ℤ ℚ ({ratPrimeHeightOne p hp.out} : Set (HeightOneSpectrum ℤ))
          (p ^ n)) = p ^ n ∧
        Nat.card (unramifiedKummerH1Subgroup ℤ ℚ
          ({ratPrimeHeightOne p hp.out} : Set (HeightOneSpectrum ℤ)) (p ^ n)
          (primePow_cast_ne_zero_numberField (K := ℚ) hp.out n)) = p ^ n) :=
  ⟨rat_coatesLichtenbaumOrder_two_eq_one_of_five_le p,
    rat_coatesLichtenbaumOrder_two_three,
    rat_coatesLichtenbaumOrder_two_two,
    ratGlobalW2_eq_twenty_four,
    (natCard_ratSelmerPrime_of_odd hp.out hodd n).1,
    ⟨(natCard_ratSelmerPrime_of_odd hp.out hodd n).2.1,
      natCard_ratUnramifiedKummerH1Prime_of_odd hp.out hodd n⟩⟩

private theorem padicAbelianTower_joint_witness_of_card {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {W : Type*} [AddCommGroup W] [Module ℤ_[p] W] [Module ℤ_[p]⟦X⟧ W]
    [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ W] [Module.Finite ℤ_[p]⟦X⟧ W]
    (hnt : Nontrivial W)
    (hfin_q : Finite (QuotSMulTop (twistSeries ((padicOneAddP p : ℤ_[p]ˣ) : ℤ_[p])) W))
    (hcard_q : Nat.card (QuotSMulTop (twistSeries ((padicOneAddP p : ℤ_[p]ˣ) : ℤ_[p])) W) = p) :
    let Λ := ℤ_[p]⟦X⟧
    let u := padicOneAddP p
    let χ := padicAbelianChar p
    Nontrivial W ∧
      ¬ (Module.annihilator Λ (TwistedModule ℤ_[p] (u ^ (1 : ℤ)) W) ≤ Ideal.span {(X : Λ)}) ∧
      Nat.card (QuotSMulTop (twistSeries (((u ^ (1 : ℤ) : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p]))
        W) = p ∧
      (∀ n : ℕ, 1 ≤ n → Nat.card (ModPowTwoCohomology χ 2 n) = p) ∧
      Finite (PadicTwoCohomology χ 2) ∧
      Nat.card (PadicTwoCohomology χ 2) ≤ p := by
  dsimp only
  let Λ := ℤ_[p]⟦X⟧
  let u := padicOneAddP p
  let χ := padicAbelianChar p
  let N := padicAbelianBaseSubgroup p
  let κ := padicAbelianQuotEquiv p
  have hfin_q' : Finite (QuotSMulTop (twistSeries (((u ^ (1 : ℤ) : principalUnits ℤ_[p]) :
      ℤ_[p]ˣ) : ℤ_[p])) W) := by
    rwa [zpow_one]
  have hcard_q' : Nat.card (QuotSMulTop (twistSeries (((u ^ (1 : ℤ) : principalUnits ℤ_[p]) :
      ℤ_[p]ˣ) : ℤ_[p])) W) = p := by
    rwa [zpow_one]
  have hnon : ¬ (Module.annihilator Λ (TwistedModule ℤ_[p] (u ^ (1 : ℤ)) W) ≤
      Ideal.span {(X : Λ)}) :=
    (not_annihilator_twisted_le_span_X_iff_finite u 1).mpr hfin_q'
  let eQ : QuotSMulTop (twistSeries (((u ^ (1 : ℤ) : principalUnits ℤ_[p]) : ℤ_[p]ˣ) :
      ℤ_[p])) W ≃+ ZMod p :=
    cyclicZModEquivOfCardPrime hcard_q'
  let bridge : ∀ n : ℕ,
      QuotSMulTop (twistSeries (((u ^ (1 : ℤ) : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p])) W →+
        coinvariants (intSmulEnd (κ.symm (Multiplicative.ofAdd 1))
          (DiscreteH1 N (ModPowTateTwist χ 2 n))) := fun n ↦
    if hn : 1 ≤ n then (padicAbelianCoinvariantsEquivZMod hp3 hn).symm.toAddMonoidHom.comp
      eQ.toAddMonoidHom
    else 0
  have hbridge_surj : ∀ n : ℕ, Surjective (bridge n) := fun n ↦ by
    dsimp only [bridge]
    split_ifs with hn
    · exact (padicAbelianCoinvariantsEquivZMod hp3 hn).symm.surjective.comp eQ.surjective
    · obtain rfl : n = 0 := by omega
      have _ : Subsingleton (ZMod (p ^ 0)) := pow_zero p ▸ (inferInstance : Subsingleton (ZMod 1))
      have _ : Subsingleton (DiscreteH1 N (ModPowTateTwist χ 2 0)) :=
        (padicAbelianDiscreteH1EquivZMod p 0).toEquiv.subsingleton
      exact fun z ↦ ⟨0, Subsingleton.elim _ z⟩
  have hH2_van : ∀ n : ℕ, Subsingleton (invariants (intSmulEnd (κ.symm (Multiplicative.ofAdd 1))
      (DiscreteH2 N (ModPowTateTwist χ 2 n)))) :=
    fun n ↦ (padicAbelian_subsingleton_H2_and_finite_H1 p n).1
  have hH1_fin : ∀ n : ℕ, Finite (H1 (PadicAbelianTower p) (ModPowTateTwist χ 2 n)) :=
    fun n ↦ (padicAbelian_subsingleton_H2_and_finite_H1 p n).2
  obtain ⟨-, -, -, hPadicFin, hPadicLe⟩ :=
    coatesLichtenbaum_h2_finiteness N κ χ u 1 hnon bridge hbridge_surj hH2_van hH1_fin
  have hModCard : ∀ n : ℕ, 1 ≤ n → Nat.card (ModPowTwoCohomology χ 2 n) = p := fun n hn ↦ by
    rw [(hochschildSerre_modPowTwo_collapse N κ χ n (hH2_van n)).2,
      Nat.card_congr (padicAbelianCoinvariantsEquivZMod hp3 hn).toEquiv, Nat.card_zmod]
  rw [hcard_q'] at hPadicLe
  exact ⟨hnt, hnon, hcard_q', hModCard, hPadicFin, hPadicLe⟩

/-- **Concrete simultaneous inhabitation witness 1 ($X_0 = \mathbb{Z}_p\llbracket X \rrbracket /
(X)$, $p \ge 3$)** (`\label{thm:rational_tate_twist_instantiation}`): $X_0$ and the abelian
$\mathbb{Z}_p^2$ tower inhabit every hypothesis of `coatesLichtenbaum_h2_finiteness`
simultaneously, with $|X_0 / \theta_1 X_0| = p$, nontrivial cohomology
$|H^2(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^2))| = p$ for all $n \ge 1$, and finite
$H^2_{\mathrm{cont}}(G, \mathbb{Z}_p(\chi^2))$ of order $\le p$. -/
theorem padicAbelianTower_joint_witness_X {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    let Λ := ℤ_[p]⟦X⟧
    let u := padicOneAddP p
    let X₀ := Λ ⧸ Ideal.span {(X : Λ)}
    let χ := padicAbelianChar p
    Nontrivial X₀ ∧
      ¬ (Module.annihilator Λ (TwistedModule ℤ_[p] (u ^ (1 : ℤ)) X₀) ≤ Ideal.span {(X : Λ)}) ∧
      Nat.card (QuotSMulTop (twistSeries (((u ^ (1 : ℤ) : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p]))
        X₀) = p ∧
      (∀ n : ℕ, 1 ≤ n → Nat.card (ModPowTwoCohomology χ 2 n) = p) ∧
      Finite (PadicTwoCohomology χ 2) ∧
      Nat.card (PadicTwoCohomology χ 2) ≤ p := by
  obtain ⟨hnt, -, -, hfin_q, -, hcard_q⟩ := padicInt_quotient_X_twist_one_finiteness p
  exact padicAbelianTower_joint_witness_of_card hp3 hnt hfin_q hcard_q

/-- **Concrete simultaneous inhabitation witness 2 ($X_1 = \mathbb{Z}_p\llbracket X \rrbracket /
(X - p)$, $p \ge 3$)** (`\label{thm:rational_tate_twist_instantiation}`): horizontal Weierstrass
quotient $X_1$ simultaneously inhabiting all hypotheses of `coatesLichtenbaum_h2_finiteness`. -/
theorem padicAbelianTower_joint_witness_X_sub_p {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    let Λ := ℤ_[p]⟦X⟧
    let u := padicOneAddP p
    let X₁ := Λ ⧸ Ideal.span {(X - PowerSeries.C (p : ℤ_[p]) : Λ)}
    let χ := padicAbelianChar p
    Nontrivial X₁ ∧
      ¬ (Module.annihilator Λ (TwistedModule ℤ_[p] (u ^ (1 : ℤ)) X₁) ≤ Ideal.span {(X : Λ)}) ∧
      Nat.card (QuotSMulTop (twistSeries (((u ^ (1 : ℤ) : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p]))
        X₁) = p ∧
      (∀ n : ℕ, 1 ≤ n → Nat.card (ModPowTwoCohomology χ 2 n) = p) ∧
      Finite (PadicTwoCohomology χ 2) ∧
      Nat.card (PadicTwoCohomology χ 2) ≤ p := by
  obtain ⟨hnt, -, -, hfin_q, -, hcard_q⟩ := padicInt_quotient_X_sub_p_twist_one_finiteness hp3
  exact padicAbelianTower_joint_witness_of_card hp3 hnt hfin_q hcard_q

/-- Explicit $\mathbb{Z}_p$-linear isomorphism $H^0_{\mathrm{cont}}(G, \mathbb{Z}_p(\chi^0))
\simeq_{\mathbb{Z}_p} \mathbb{Z}_p$ demonstrating failure of degree-zero vanishing at weight
$r = 0$ (`\label{prop:tate_twist_sharpness_suite}`). -/
@[expose]
noncomputable def padicH0ZeroLinearEquivPadicInt {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[p]ˣ) :
    PadicCohomology χ 0 0 ≃ₗ[ℤ_[p]] ℤ_[p] :=
  let z := (ContinuousCohomology.zeroIso.{0, u, u} (padicTopRep χ 0)).toContinuousLinearEquiv
  let eInv : (padicTopRep χ 0).ρ.invariants ≃ₗ[ℤ_[p]] ℤ_[p] :=
    { toFun := fun x ↦ x.1.val
      invFun := fun a ↦ ⟨⟨a⟩, fun g ↦ PadicTateLine.ext (by
        change ((charPow χ 0 g : ℤ_[p]ˣ) : ℤ_[p]) * a = a
        simp)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  z.toLinearEquiv.trans eInv

/-- Exact exceptional twist singleton $\mathcal{E}_{1+p}\bigl(\Lambda / ((1 + p)(1 + X) - 1)\bigr)
= \{1\}$ for odd prime $p \ge 3$ (`\label{prop:tate_twist_sharpness_suite}`). -/
theorem exceptionalTwistSet_quotient_twistSeries_eq_singleton {p : ℕ} [Fact p.Prime]
    (hp3 : 3 ≤ p) :
    let Λ := ℤ_[p]⟦X⟧
    let u := padicOneAddP p
    let θ₁ := twistSeries ((u : ℤ_[p]ˣ) : ℤ_[p])
    let M_bad := Λ ⧸ Ideal.span {θ₁}
    exceptionalTwistSet u M_bad = {(1 : ℤ)} := by
  dsimp only
  let Λ := ℤ_[p]⟦X⟧
  let u := padicOneAddP p
  let θ₁ := twistSeries ((u : ℤ_[p]ˣ) : ℤ_[p])
  let M_bad := Λ ⧸ Ideal.span {θ₁}
  obtain ⟨-, hTors, hchar, -, -, hinf1, hfin_ne⟩ :=
    padicInt_quotient_twistSeries_sharpness_counterexample hp3
  ext k
  have h56 := (tfae_nonExceptional_twisted_module u k hTors hchar).out 5 6
  rw [Set.mem_singleton_iff]
  refine ⟨fun hk ↦ ?_, ?_⟩
  · by_contra hne1
    exact (h56.mp (hfin_ne k hne1)) hk
  · rintro rfl
    by_contra hnot
    have hfin1 := h56.mpr hnot
    rw [zpow_one] at hfin1
    exact not_finite_iff_infinite.mpr hinf1 hfin1

/-- **Flagship Sharpness Suite** (`\label{prop:tate_twist_sharpness_suite}`):
(a) untwisted $r = 0$ cohomology $H^0(G, \mathbb{Z}_p(\chi^0)) \simeq_{\mathbb{Z}_p} \mathbb{Z}_p$
is infinite;
(b) exceptional divisor $M_{\mathrm{bad}} = \Lambda / ((1 + p)(1 + X) - 1)$ has
$\mathrm{Ann}_\Lambda(M_{\mathrm{bad}}\langle u \rangle) \le (X)$, infinite $k = 1$ twisted
coinvariants, and finite $k$-th twisted coinvariants for all $k \neq 1$;
(c) replacing $\Gamma \simeq \mathbb{Z}_p$ by finite cyclic $C_p$ yields
$H^2_{\mathrm{cont}}(C_p, \mathbb{Z}/p\mathbb{Z}) \simeq_+ \mathbb{Z}/p\mathbb{Z} \neq 0$. -/
theorem tateTwist_sharpness_suite {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[p]ˣ) :
    let Λ := ℤ_[p]⟦X⟧
    let u := padicOneAddP p
    let θ₁ := twistSeries ((u : ℤ_[p]ˣ) : ℤ_[p])
    let M_bad := Λ ⧸ Ideal.span {θ₁}
    (Infinite (PadicCohomology χ 0 0) ∧ Infinite (DivisibleCohomology χ 0 0)) ∧
      Module.annihilator Λ (TwistedModule ℤ_[p] (u ^ (1 : ℤ)) M_bad) ≤ Ideal.span {(X : Λ)} ∧
      Infinite (QuotSMulTop θ₁ M_bad) ∧
      (∀ k : ℤ, k ≠ 1 → Finite
        (QuotSMulTop (twistSeries (((u ^ k : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p])) M_bad)) ∧
      (Nonempty (H2 (DiscreteCyclicGroup p) (TrivialCyclicZMod p) ≃+ ZMod p) ∧
        Nat.card (H2 (DiscreteCyclicGroup p) (TrivialCyclicZMod p)) = p) := by
  dsimp only
  let Λ := ℤ_[p]⟦X⟧
  let u := padicOneAddP p
  let θ₁ := twistSeries ((u : ℤ_[p]ˣ) : ℤ_[p])
  let M_bad := Λ ⧸ Ideal.span {θ₁}
  obtain ⟨-, -, -, -, -, hinf1, hfin_ne⟩ :=
    padicInt_quotient_twistSeries_sharpness_counterexample hp3
  have hle_bad : Module.annihilator Λ (TwistedModule ℤ_[p] (u ^ (1 : ℤ)) M_bad) ≤
      Ideal.span {(X : Λ)} := by
    by_contra hnot
    have hfin1 := (not_annihilator_twisted_le_span_X_iff_finite u 1).mp hnot
    rw [zpow_one] at hfin1
    exact not_finite_iff_infinite.mpr hinf1 hfin1
  exact ⟨⟨infinite_h0_padic_zero χ, infinite_h0_divisible_zero χ⟩,
    hle_bad,
    hinf1,
    hfin_ne,
    ⟨⟨finiteCyclicH2ZModEquiv p⟩, (nontrivial_H2_finiteCyclic_zmod p).2⟩⟩

end ClassicalInstantiationsAndSharpness

end PaperLib.Iwasawa.TateTwistCohomology

end
