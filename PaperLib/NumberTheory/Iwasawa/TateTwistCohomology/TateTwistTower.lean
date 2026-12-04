/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.FixedPoints
public import Mathlib.RingTheory.Artinian.Module
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.CyclotomicTwist
public import TauCeti.Algebra.Category.ModuleCat.Tower.Milnor.Basic
public import TauCeti.Algebra.Category.ModuleCat.Tower.MittagLeffler
public import TauCeti.RepresentationTheory.Homological.ContCohomology.DegreeZero
public import TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence
public import TauCeti.RepresentationTheory.Homological.ContCohomology.RestrictScalars

import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RepresentationTheory.Homological.ContCohomology.Torsion

/-!
# Finite-Level and $p$-Adic Tate-Twist Towers, Bockstein Exactness, and Cyclotomic Invariants

Building on `PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.CyclotomicTwist`, this module
establishes the continuous-cohomology exact sequences, projective-limit comparison theorems,
degree-zero vanishing and exact Coates–Lichtenbaum invariants, concrete rational cyclotomic
evaluations, and $r = 0$ sharpness witnesses for finite-level, $p$-divisible, and $p$-adic Tate
twists, proved strictly under standard Lean axioms.

Following Serre (*Abelian $l$-adic Representations and Elliptic Curves*, Ch. I), Coates and
Lichtenbaum (*Ann. of Math.* **98** (1973), §§1–2), Tate (*Invent. Math.* **36** (1976), §2), and
Soulé (*Invent. Math.* **55** (1979), §§I–II), we prove:

1. **Bockstein long exact sequences and universal-coefficient torsion-quotient exactness**:
   connecting homomorphisms `bocksteinDelta` and long exactness (`bockstein_longExact₁`,
   `bockstein_longExact₂`, `bockstein_longExact₃`), degree-zero torsion identification
   `h0ModPowEquivTorsion`, and exactness of
   $0 \to H^k_{\mathrm{cont}}(G, (\mathbb{Q}_p/\mathbb{Z}_p)(\chi^r)) / p^n \to
   H^{k+1}_{\mathrm{cont}}(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^r)) \to
   H^{k+1}_{\mathrm{cont}}(G, (\mathbb{Q}_p/\mathbb{Z}_p)(\chi^r))[p^n] \to 0$.
2. **Cochain inverse limits, Milnor sequences, and Tate's projective-limit comparison**:
   all-degree homogeneous cochain complex isomorphism `padicCochainsIsoLimComplex`, degree-zero
   comparison `padicCohomologyZeroLimEquiv`, exactness of the Milnor ${\varprojlim}^1$ sequence,
   and `padicCohomologySuccLimEquivOfFinite` when finite-level degree-$k$ cohomology is finite.
3. **Vanishing of $H^0(G, \mathbb{Z}_p(\chi^r))$ and exact Coates–Lichtenbaum order
   $w_r^{(p)}(\chi)$**: integral vanishing `subsingleton_h0_padic_of_charPow_ne_one`, ideal
   formula `span_charPow_sub_one_eq_span_pow`, exact cardinalities `coatesLichtenbaumOrder_eq_pow`
   and `natCard_h0_modPow_eq_pow_min`, odd-prime $(1 + p)^2$ bound, and Teichmüller triviality.
4. **Concrete rational cyclotomic evaluations ($w_2(\mathbb{Q}) = 24$) and $r = 0$ sharpness**:
   `rat_coatesLichtenbaumOrder_two_eq_one_of_five_le`, `rat_coatesLichtenbaumOrder_two_three`,
   `rat_coatesLichtenbaumOrder_two_two`, `rat_coatesLichtenbaum_product_twenty_four`, and infinite
   degree-zero cohomology at $r = 0$.

## Main declarations

* `Iwasawa.TateTwistTower.bocksteinDelta`, `Iwasawa.TateTwistTower.torsionQuotientInjective`,
  `Iwasawa.TateTwistTower.torsionQuotientExact`,
  `Iwasawa.TateTwistTower.torsionQuotientSurjective`: Bockstein long exactness and universal
  coefficients.
* `Iwasawa.TateTwistTower.padicCochainsIsoLimComplex`,
  `Iwasawa.TateTwistTower.padicCohomologyZeroLimEquiv`,
  `Iwasawa.TateTwistTower.milnorShortExact_injective`,
  `Iwasawa.TateTwistTower.milnorShortExact_exact`,
  `Iwasawa.TateTwistTower.milnorShortExact_surjective`,
  `Iwasawa.TateTwistTower.padicCohomologySuccLimEquivOfFinite`: Milnor sequence and Tate's
  projective-limit comparison.
* `Iwasawa.TateTwistTower.subsingleton_h0_padic_of_charPow_ne_one`,
  `Iwasawa.TateTwistTower.twistValuationExponent`,
  `Iwasawa.TateTwistTower.coatesLichtenbaumOrder`,
  `Iwasawa.TateTwistTower.coatesLichtenbaumOrder_eq_pow`,
  `Iwasawa.TateTwistTower.natCard_h0_modPow_eq_pow_min`: degree-zero vanishing and exact
  Coates–Lichtenbaum order formulas.
* `Iwasawa.TateTwistTower.rat_coatesLichtenbaumOrder_two_eq_one_of_five_le`,
  `Iwasawa.TateTwistTower.rat_coatesLichtenbaumOrder_two_three`,
  `Iwasawa.TateTwistTower.rat_coatesLichtenbaumOrder_two_two`,
  `Iwasawa.TateTwistTower.rat_coatesLichtenbaum_product_twenty_four`,
  `Iwasawa.TateTwistTower.infinite_h0_padic_zero`,
  `Iwasawa.TateTwistTower.infinite_h0_divisible_zero`: rational evaluations and $r = 0$ sharpness.
-/

public section

open PaperLib.NumberTheory.Iwasawa

open CategoryTheory Opposite
open TauCeti TauCeti.ContCohomology
open PaperLib.NumberTheory.Iwasawa.CyclotomicTwist

namespace PaperLib.Iwasawa.TateTwistTower

attribute [local instance]
  ModPowTateTwist.instAddCommGroup
  ModPowTateTwist.instTopologicalSpace
  ModPowTateTwist.instDiscreteTopology
  ModPowTateTwist.instIsTopologicalAddGroup
  ModPowTateTwist.instFinite
  ModPowTateTwist.instSubsingletonZero
  ModPowTateTwist.instSMulPadicInt
  ModPowTateTwist.instModulePadicInt
  ModPowTateTwist.instContinuousSMulPadicInt
  ModPowTateTwist.instSMulG
  ModPowTateTwist.instDistribMulActionG
  ModPowTateTwist.instSMulCommClassGPadicInt
  ModPowTateTwist.instContinuousSMulG
  DivisibleTateTwist.instAddCommGroup
  DivisibleTateTwist.instSMulPadicInt
  DivisibleTateTwist.instModulePadicInt
  DivisibleTateTwist.instTopologicalSpace
  DivisibleTateTwist.instDiscreteTopology
  DivisibleTateTwist.instIsTopologicalAddGroup
  DivisibleTateTwist.instContinuousSMulPadicInt
  DivisibleTateTwist.instSMulG
  DivisibleTateTwist.instDistribMulActionG
  DivisibleTateTwist.instSMulCommClassGPadicInt
  DivisibleTateTwist.instContinuousSMulG
  DivisibleTateTwist.instDivisibleByNat
  PadicTateLine.instAddCommGroup
  PadicTateLine.instSMulPadicInt
  PadicTateLine.instModulePadicInt
  PadicTateLine.instTopologicalSpace
  PadicTateLine.instT2Space
  PadicTateLine.instCompactSpace
  PadicTateLine.instIsTopologicalAddGroup
  PadicTateLine.instContinuousSMulPadicInt
  PadicTateLine.instSMulG
  PadicTateLine.instDistribMulActionG
  PadicTateLine.instSMulCommClassGPadicInt
  PadicTateLine.instContinuousSMulG

universe u

/-! ### 1. Bockstein Long Exact Sequences and Universal-Coefficient Torsion-Quotient Exactness -/

section CohomologyAndMilnor

variable {p : ℕ} [hp : Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- Connecting homomorphism
$\beta^i_{n, m} : H^i_{\mathrm{cont}}(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^r)) \to
H^{i+1}_{\mathrm{cont}}(G, (\mathbb{Z}/p^m\mathbb{Z})(\chi^r))$ of the finite-level Bockstein
short exact sequence. -/
@[expose] noncomputable def bocksteinDelta (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (m n i : ℕ) :
    continuousCohomology i (ofDiscreteModule ℤ G (ModPowTateTwist χ r n)) ⟶
      continuousCohomology (i + 1) (ofDiscreteModule ℤ G (ModPowTateTwist χ r m)) :=
  (bocksteinShortExact χ r m n).delta i

/-- Exactness of the Bockstein long exact sequence at
$H^{i+1}_{\mathrm{cont}}(G, (\mathbb{Z}/p^m\mathbb{Z})(\chi^r))$. -/
theorem bockstein_longExact₁ (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (m n i : ℕ) :
    Function.Exact (bocksteinDelta χ r m n i)
      (TauCeti.ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap (bocksteinShortExact χ r m n).incl.toIntLinearMap
          (bocksteinShortExact χ r m n).incl_equivariant) (i + 1)) :=
  (bocksteinShortExact χ r m n).longExact_exact₁ i

/-- Exactness of the Bockstein long exact sequence at
$H^i_{\mathrm{cont}}(G, (\mathbb{Z}/p^{n+m}\mathbb{Z})(\chi^r))$. -/
theorem bockstein_longExact₂ (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (m n i : ℕ) :
    Function.Exact
      (TauCeti.ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap (bocksteinShortExact χ r m n).incl.toIntLinearMap
          (bocksteinShortExact χ r m n).incl_equivariant) i)
      (TauCeti.ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap (bocksteinShortExact χ r m n).proj.toIntLinearMap
          (bocksteinShortExact χ r m n).proj_equivariant) i) :=
  (bocksteinShortExact χ r m n).longExact_exact₂ i

/-- Exactness of the Bockstein long exact sequence at
$H^i_{\mathrm{cont}}(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^r))$. -/
theorem bockstein_longExact₃ (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (m n i : ℕ) :
    Function.Exact
      (TauCeti.ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap (bocksteinShortExact χ r m n).proj.toIntLinearMap
          (bocksteinShortExact χ r m n).proj_equivariant) i)
      (bocksteinDelta χ r m n i) :=
  (bocksteinShortExact χ r m n).longExact_exact₃ i

/-- The $p^n$-torsion additive subgroup
$H^i_{\mathrm{cont}}(G, (\mathbb{Q}_p/\mathbb{Z}_p)(\chi^r))[p^n]$. -/
@[expose] noncomputable def divisibleCohomologyTorsion (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (i n : ℕ) :
    AddSubgroup (continuousCohomology i (ofDiscreteModule ℤ G (DivisibleTateTwist χ r))) :=
  (nsmulAddMonoidHom (p ^ n)).ker

/-- The $p^n$-multiples $\mathbb{Z}$-submodule
$p^n H^i_{\mathrm{cont}}(G, (\mathbb{Q}_p/\mathbb{Z}_p)(\chi^r))$. -/
@[expose] noncomputable def divisibleCohomologyRangeSubmodule (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (i n : ℕ) :
    Submodule ℤ (continuousCohomology i (ofDiscreteModule ℤ G (DivisibleTateTwist χ r))) :=
  LinearMap.range ((p ^ n : ℕ) • LinearMap.id)

/-- The mod-$p^n$ quotient group
$H^i_{\mathrm{cont}}(G, (\mathbb{Q}_p/\mathbb{Z}_p)(\chi^r)) / p^n$. -/
abbrev DivisibleCohomologyQuot (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (i n : ℕ) : Type u :=
  continuousCohomology i (ofDiscreteModule ℤ G (DivisibleTateTwist χ r)) ⧸
    divisibleCohomologyRangeSubmodule χ r i n

/-- Pointwise evaluation of $k \cdot \mathrm{id}_X$ in `TopModuleCat ℤ`. -/
theorem topModuleCat_nsmul_id_apply {X : TopModuleCat.{u} ℤ} (k : ℕ) (y : X) :
    (k • 𝟙 X) y = k • y := by
  change (k • 𝟙 X).hom y = k • y
  rw [TopModuleCat.hom_nsmul]
  rfl

omit [CompactSpace G] in
/-- Pointwise action of the Kummer–torsion projection on continuous cohomology as multiplication
by $p^n$. -/
theorem kummerProj_coeffMap_apply (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n i : ℕ)
    (y : continuousCohomology i (ofDiscreteModule ℤ G (DivisibleTateTwist χ r))) :
    TauCeti.ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap (kummerTorsionShortExact χ r n).proj.toIntLinearMap
          (kummerTorsionShortExact χ r n).proj_equivariant) i y =
      p ^ n • y := by
  have heq : TauCeti.ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap (kummerTorsionShortExact χ r n).proj.toIntLinearMap
          (kummerTorsionShortExact χ r n).proj_equivariant) i =
      p ^ n • 𝟙 (continuousCohomology i (ofDiscreteModule ℤ G (DivisibleTateTwist χ r))) :=
    TauCeti.ContinuousCohomology.coeffMap_nsmulAddMonoidHom (G := G) (p ^ n) i
  rw [heq, topModuleCat_nsmul_id_apply]

omit [CompactSpace G] in
/-- Injectivity of the map induced on $H^0_{\mathrm{cont}}$ by `torsionIncl`. -/
theorem kummerIncl_zero_injective (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ) :
    Function.Injective
      (TauCeti.ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap (kummerTorsionShortExact χ r n).incl.toIntLinearMap
          (kummerTorsionShortExact χ r n).incl_equivariant) 0) := by
  set f := ofDiscreteModuleMap (kummerTorsionShortExact χ r n).incl.toIntLinearMap
    (kummerTorsionShortExact χ r n).incl_equivariant
  let zX := ContinuousCohomology.zeroIso (ofDiscreteModule ℤ G (ModPowTateTwist χ r n))
  let zY := ContinuousCohomology.zeroIso (ofDiscreteModule ℤ G (DivisibleTateTwist χ r))
  refine Function.Injective.of_comp (f := zY.hom) ?_
  intro a b hab
  have hsqX := ConcreteCategory.congr_hom
    (TauCeti.ContinuousCohomology.coeffMap_comp_zeroIso_hom f) a
  have hsqY := ConcreteCategory.congr_hom
    (TauCeti.ContinuousCohomology.coeffMap_comp_zeroIso_hom f) b
  simp only [ConcreteCategory.comp_apply] at hsqX hsqY
  have heq : (TopRep.invariantsFunctor ℤ G).map f (zX.hom a) =
      (TopRep.invariantsFunctor ℤ G).map f (zX.hom b) :=
    hsqX.symm.trans (hab.trans hsqY)
  have hval : (zX.hom a).1 = (zX.hom b).1 :=
    torsionIncl_injective χ r n (congrArg Subtype.val heq)
  exact (ConcreteCategory.bijective_of_isIso zX.hom).1 (Subtype.ext hval)

/-- Degree-zero isomorphism $H^0_{\mathrm{cont}}(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^r)) \simeq_+
H^0_{\mathrm{cont}}(G, (\mathbb{Q}_p/\mathbb{Z}_p)(\chi^r))[p^n]$. -/
@[expose] noncomputable def h0ModPowEquivTorsion (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ) :
    continuousCohomology 0 (ofDiscreteModule ℤ G (ModPowTateTwist χ r n)) ≃+
      divisibleCohomologyTorsion χ r 0 n := by
  let S := kummerTorsionShortExact χ r n
  let ι := TauCeti.ContinuousCohomology.coeffMap
    (ofDiscreteModuleMap S.incl.toIntLinearMap S.incl_equivariant) 0
  have hmem : ∀ x, ι.hom x ∈ divisibleCohomologyTorsion χ r 0 n := fun x ↦ by
    rw [divisibleCohomologyTorsion, AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply]
    have h0 := (S.longExact_exact₂ 0 (ι x)).2 ⟨x, rfl⟩
    rw [kummerProj_coeffMap_apply] at h0
    exact h0
  refine AddEquiv.ofBijective (ι.hom.toLinearMap.toAddMonoidHom.codRestrict _ hmem) ⟨?_, ?_⟩
  · intro a b hab
    exact kummerIncl_zero_injective χ r n (congrArg Subtype.val hab)
  · rintro ⟨y, hy⟩
    rw [divisibleCohomologyTorsion, AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply] at hy
    have hpy : TauCeti.ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant) 0 y = 0 :=
      (kummerProj_coeffMap_apply χ r n 0 y).trans hy
    obtain ⟨x, hx⟩ := (S.longExact_exact₂ 0 y).1 hpy
    exact ⟨x, Subtype.ext hx⟩

/-- Left map
$\overline{\delta^k_n} : H^k_{\mathrm{cont}}(G, (\mathbb{Q}_p/\mathbb{Z}_p)(\chi^r)) / p^n \to
H^{k+1}_{\mathrm{cont}}(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^r))$ in the universal-coefficient short
exact sequence. -/
@[expose] noncomputable def torsionQuotientMap (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (k n : ℕ) :
    DivisibleCohomologyQuot χ r k n →+
      continuousCohomology (k + 1) (ofDiscreteModule ℤ G (ModPowTateTwist χ r n)) :=
  ((divisibleCohomologyRangeSubmodule χ r k n).liftQ
    ((kummerTorsionShortExact χ r n).delta k).hom.toLinearMap fun y hy ↦ by
      obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
      rw [LinearMap.mem_ker]
      change (kummerTorsionShortExact χ r n).delta k (p ^ n • x) = 0
      rw [← kummerProj_coeffMap_apply χ r n k x]
      exact ((kummerTorsionShortExact χ r n).longExact_exact₃ k _).2 ⟨x, rfl⟩).toAddMonoidHom

/-- Right map $(\kappa_n)_* : H^{k+1}_{\mathrm{cont}}(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^r)) \to
H^{k+1}_{\mathrm{cont}}(G, (\mathbb{Q}_p/\mathbb{Z}_p)(\chi^r))[p^n]$ in the universal-coefficient
short exact sequence. -/
@[expose] noncomputable def torsionSubgroupProj (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (k n : ℕ) :
    continuousCohomology (k + 1) (ofDiscreteModule ℤ G (ModPowTateTwist χ r n)) →+
      divisibleCohomologyTorsion χ r (k + 1) n :=
  let S := kummerTorsionShortExact χ r n
  let ι := TauCeti.ContinuousCohomology.coeffMap
    (ofDiscreteModuleMap S.incl.toIntLinearMap S.incl_equivariant) (k + 1)
  ι.hom.toLinearMap.toAddMonoidHom.codRestrict (divisibleCohomologyTorsion χ r (k + 1) n)
    fun x ↦ by
      rw [divisibleCohomologyTorsion, AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply]
      have h0 := (S.longExact_exact₂ (k + 1) (ι x)).2 ⟨x, rfl⟩
      rw [kummerProj_coeffMap_apply] at h0
      exact h0

/-- Injectivity of $\overline{\delta^k_n}$ in the torsion-quotient universal-coefficient short
exact sequence. -/
theorem torsionQuotientInjective (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (k n : ℕ) :
    Function.Injective (torsionQuotientMap χ r k n) := by
  refine (injective_iff_map_eq_zero _).mpr fun q hq ↦ ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨x, hx⟩ := ((kummerTorsionShortExact χ r n).longExact_exact₃ k y).1 hq
  rw [Submodule.Quotient.mk_eq_zero, divisibleCohomologyRangeSubmodule, LinearMap.mem_range]
  exact ⟨x, (kummerProj_coeffMap_apply χ r n k x).symm.trans hx⟩

/-- Middle exactness of
$0 \to H^k_{\mathrm{cont}}(G, (\mathbb{Q}_p/\mathbb{Z}_p)(\chi^r)) / p^n \to
H^{k+1}_{\mathrm{cont}}(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^r)) \to
H^{k+1}_{\mathrm{cont}}(G, (\mathbb{Q}_p/\mathbb{Z}_p)(\chi^r))[p^n] \to 0$. -/
theorem torsionQuotientExact (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (k n : ℕ) :
    Function.Exact (torsionQuotientMap χ r k n) (torsionSubgroupProj χ r k n) := by
  intro c
  rw [Subtype.ext_iff]
  change (torsionSubgroupProj χ r k n c :
      continuousCohomology (k + 1) (ofDiscreteModule ℤ G (DivisibleTateTwist χ r))) = 0 ↔ _
  have hex := (kummerTorsionShortExact χ r n).longExact_exact₁ k c
  refine hex.trans ⟨fun ⟨y, hy⟩ ↦ ⟨Submodule.Quotient.mk y, hy⟩, fun ⟨q, hq⟩ ↦ ?_⟩
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact ⟨y, hq⟩

/-- Surjectivity onto $H^{k+1}_{\mathrm{cont}}(G, (\mathbb{Q}_p/\mathbb{Z}_p)(\chi^r))[p^n]$ in
the torsion-quotient universal-coefficient short exact sequence. -/
theorem torsionQuotientSurjective (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (k n : ℕ) :
    Function.Surjective (torsionSubgroupProj χ r k n) := by
  rintro ⟨y, hy⟩
  rw [divisibleCohomologyTorsion, AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply] at hy
  have hpy : TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap (kummerTorsionShortExact χ r n).proj.toIntLinearMap
        (kummerTorsionShortExact χ r n).proj_equivariant) (k + 1) y = 0 :=
    (kummerProj_coeffMap_apply χ r n (k + 1) y).trans hy
  obtain ⟨c, hc⟩ := ((kummerTorsionShortExact χ r n).longExact_exact₂ (k + 1) y).1 hpy
  exact ⟨c, Subtype.ext hc⟩

/-! ### 2. Cochain Inverse Limit, Milnor Sequence, and Projective-Limit Cohomology Comparison -/

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- Morphism in `TopRep ℤ_[p] G` for the one-step finite-level reduction
$\pi_{n+1, n} : (\mathbb{Z}/p^{n+1}\mathbb{Z})(\chi^r) \twoheadrightarrow
(\mathbb{Z}/p^n\mathbb{Z})(\chi^r)$. -/
@[expose] noncomputable def modPowStepHom (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ) :
    modPowTopRep χ r (n + 1) ⟶ modPowTopRep χ r n :=
  ofDiscreteModuleMap (modPowReduce χ r (Nat.le_succ n))
    (modPowReduce_equivariant χ r (Nat.le_succ n))

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- Morphism in `TopRep ℤ_[p] G` for the projection
$q_n : \mathbb{Z}_p(\chi^r) \twoheadrightarrow (\mathbb{Z}/p^n\mathbb{Z})(\chi^r)$. -/
@[expose] noncomputable def padicToModPowHom (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ) :
    padicTopRep χ r ⟶ modPowTopRep χ r n :=
  TopRep.ofHom
    { toContinuousLinearMap := ⟨padicProjModPow χ r n, continuous_padicProjModPow χ r n⟩
      isIntertwining' g := ContinuousLinearMap.ext (padicProjModPow_equivariant χ r n g) }

omit [IsTopologicalGroup G] [CompactSpace G] in
@[simp, reassoc]
theorem padicToModPowHom_comp_modPowStepHom (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ) :
    padicToModPowHom χ r (n + 1) ≫ modPowStepHom χ r n = padicToModPowHom χ r n :=
  TopRep.hom_ext <| DFunLike.ext _ _ fun a : PadicTateLine χ r ↦
    LinearMap.congr_fun (modPowReduce_comp_padicProjModPow χ r (Nat.le_succ n)) a

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- Projective tower of discrete mod-$p^n$ Tate twists in `TopRep ℤ_[p] G`. -/
@[expose] noncomputable def tateRepTower (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) :
    ℕᵒᵖ ⥤ TopRep.{u} ℤ_[p] G :=
  Functor.ofOpSequence (X := modPowTopRep χ r) (modPowStepHom χ r)

omit [CompactSpace G] in
/-- Tower of forgotten homogeneous continuous cochain complexes of $\mathbb{Z}_p$-modules
$C^\bullet(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^r))_{n \in \mathbb{N}}$. -/
noncomputable abbrev tateCochainTower (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) :
    ComplexTower.{u} ℤ_[p] (ComplexShape.up ℕ) :=
  tateRepTower χ r ⋙
    (TauCeti.ContinuousCohomology.continuousCochainsFunctor ℤ_[p] G ⋙
      (forget₂ (TopModuleCat.{u} ℤ_[p]) (ModuleCat.{u} ℤ_[p])).mapHomologicalComplex
        (ComplexShape.up ℕ))

omit [CompactSpace G] in
/-- Tower of finite-level continuous cohomology $\mathbb{Z}_p$-modules
$\bigl(H^i_{\mathrm{cont}}(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^r))\bigr)_{n \in \mathbb{N}}$. -/
noncomputable abbrev tateCohomologyTower (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (i : ℕ) :
    ModuleTower.{u} ℤ_[p] :=
  tateRepTower χ r ⋙
    (TauCeti.ContinuousCohomology.continuousCohomologyFunctor ℤ_[p] G i ⋙
      forget₂ (TopModuleCat.{u} ℤ_[p]) (ModuleCat.{u} ℤ_[p]))

omit [CompactSpace G] in
/-- Natural isomorphism identifying the degree-$i$ homology of forgotten homogeneous continuous
cochain complexes with forgotten continuous cohomology. -/
@[expose] noncomputable def cochainsHomologyIsoContinuousCohomology (i : ℕ) :
    (TauCeti.ContinuousCohomology.continuousCochainsFunctor ℤ_[p] G ⋙
        (forget₂ (TopModuleCat.{u} ℤ_[p]) (ModuleCat.{u} ℤ_[p])).mapHomologicalComplex
          (ComplexShape.up ℕ)) ⋙
      HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ_[p]) (ComplexShape.up ℕ) i ≅
    TauCeti.ContinuousCohomology.continuousCohomologyFunctor ℤ_[p] G i ⋙
      forget₂ (TopModuleCat.{u} ℤ_[p]) (ModuleCat.{u} ℤ_[p]) :=
  NatIso.ofComponents
    (fun X ↦ ((TopRep.homogeneousCochains.{0, u, u} X).sc i).mapHomologyIso
      (forget₂ (TopModuleCat.{u} ℤ_[p]) (ModuleCat.{u} ℤ_[p])))
    (fun f ↦
      ((Iso.eq_inv_comp _).mp (TauCeti.ContinuousCohomology.forget₂_map_coeffMap f i)).symm)

omit [CompactSpace G] in
/-- Natural isomorphism identifying the degree-$i$ homology of `tateCochainTower` with
`tateCohomologyTower`. -/
@[expose] noncomputable def tateHomologyIsoCohomologyTower (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (i : ℕ) :
    (tateCochainTower χ r).homology i ≅ tateCohomologyTower χ r i :=
  (Functor.associator (tateRepTower χ r) _ _).trans
    (Functor.isoWhiskerLeft (tateRepTower χ r)
      (cochainsHomologyIsoContinuousCohomology (p := p) (G := G) i))

/-- Surjectivity of every homogeneous cochain transition map
$C^k(G, (\mathbb{Z}/p^{n+1}\mathbb{Z})(\chi^r)) \twoheadrightarrow
C^k(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^r))$. -/
theorem surjective_tateCochainTower_transition (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (k n : ℕ) :
    Function.Surjective (((tateCochainTower χ r).term k).transition n) := by
  rw [ModuleTower.transition_def, Functor.comp_map, HomologicalComplex.eval_map,
    Functor.comp_map, Functor.comp_map]
  dsimp only [tateRepTower]
  rw [Functor.ofOpSequence_map_homOfLE_succ]
  let s : ModPowTateTwist χ r n → ModPowTateTwist χ r (n + 1) :=
    Function.surjInv (modPowReduce_surjective χ r (Nat.le_succ n))
  let σ : C(G × (modPowTopRep χ r n).V, (modPowTopRep χ r (n + 1)).V) :=
    ⟨fun q : G × ModPowTateTwist χ r n ↦ q.1 • s (q.1⁻¹ • q.2),
      continuous_fst.smul ((continuous_of_discreteTopology (f := s)).comp
        (continuous_fst.inv.smul continuous_snd))⟩
  refine TauCeti.ContinuousCohomology.cochainsMap_id_f_surjective_of_section
    (modPowStepHom χ r n) σ (fun h (c : ModPowTateTwist χ r n) ↦ ?_)
    (fun g h (c : ModPowTateTwist χ r n) ↦ ?_) k
  · change modPowReduce χ r (Nat.le_succ n) (h • s (h⁻¹ • c)) = c
    rw [modPowReduce_equivariant, Function.surjInv_eq (modPowReduce_surjective χ r (Nat.le_succ n)),
      smul_inv_smul]
  · change g • (h • s (h⁻¹ • c)) = (g * h) • s ((g * h)⁻¹ • (g • c))
    rw [mul_inv_rev, mul_smul, mul_smul, inv_smul_smul]

/-- Surjectivity of the degree-$k$ shift map on the product of `tateCochainTower`. -/
theorem shift_surjective_tateCochainTower (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (k : ℕ) :
    Function.Surjective (((tateCochainTower χ r).term k).shift) :=
  ((tateCochainTower χ r).term k).shift_surjective (surjective_tateCochainTower_transition χ r k)

omit [CompactSpace G] in
/-- Joint injectivity on the coinduced resolution induced by a jointly injective family of
coefficient morphisms. -/
theorem resProj_injective {X : TopRep.{u} ℤ_[p] G} {Y : ℕ → TopRep.{u} ℤ_[p] G}
    (q : ∀ n, X ⟶ Y n) (hq : ∀ {x y : X.V}, (∀ n, (q n).hom x = (q n).hom y) → x = y) :
    ∀ (m : ℕ) {a b : (TopRep.resolutionX X m).V},
      (∀ n, (ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G) (q n) m).hom a =
        (ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G) (q n) m).hom b) → a = b
  | 0, _, _, h => hq h
  | m + 1, _, _, h => ContinuousMap.ext fun g ↦
      resProj_injective q hq m fun n ↦ DFunLike.congr_fun (h n) g

/-- Continuity into the $m$-th coinduced resolution term tested along a jointly inducing family
of coefficient morphisms. -/
theorem continuous_into_resolutionX_iff {X : TopRep.{u} ℤ_[p] G} {Y : ℕ → TopRep.{u} ℤ_[p] G}
    (q : ∀ n, X ⟶ Y n) (hq : Topology.IsInducing fun (x : X.V) n ↦ (q n).hom x) :
    ∀ (m : ℕ) {Z : Type u} [TopologicalSpace Z]
      (ψ : Z → (TopRep.resolutionX X m).V),
      Continuous ψ ↔ ∀ n : ℕ, Continuous fun z ↦
        (ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G) (q n) m).hom (ψ z)
  | 0, _, _, _ => hq.continuous_iff.trans continuous_pi_iff
  | m + 1, Z, _, ψ => by
      let ψ' : Z → C(G, (TopRep.resolutionX X m).V) := ψ
      refine ⟨fun hψ n ↦ ((ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G)
        (q n) (m + 1)).hom.continuous).comp hψ, fun hψ ↦ ?_⟩
      change Continuous ψ'
      refine ContinuousMap.continuous_of_continuous_uncurry ψ' ?_
      refine (continuous_into_resolutionX_iff q hq m (fun p : Z × G ↦ ψ' p.1 p.2)).mpr fun n ↦ ?_
      have hev : Continuous fun p : Z × G ↦
          (((ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G)
            (q n) (m + 1)).hom (ψ' p.1) : C(G, (TopRep.resolutionX (Y n) m).V)) p.2) :=
        continuous_eval.comp ((hψ n).prodMap continuous_id)
      exact hev

/-- Lifting compatible coinduced-resolution families along an inverse-limit family of coefficient
morphisms. -/
theorem exists_resolutionX_of_compatible {X : TopRep.{u} ℤ_[p] G} {Y : ℕ → TopRep.{u} ℤ_[p] G}
    (q : ∀ n, X ⟶ Y n) (step : ∀ n, Y (n + 1) ⟶ Y n)
    (hq : Topology.IsInducing fun (x : X.V) n ↦ (q n).hom x)
    (hlim : ∀ (F : ∀ n, (Y n).V), (∀ n, (step n).hom (F (n + 1)) = F n) →
      ∃ x : X.V, ∀ n, (q n).hom x = F n) :
    ∀ (m : ℕ) (F : ∀ n : ℕ, (TopRep.resolutionX (Y n) m).V),
      (∀ n : ℕ, (ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G)
        (step n) m).hom (F (n + 1)) = F n) →
      ∃ a : (TopRep.resolutionX X m).V, ∀ n : ℕ,
        (ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G) (q n) m).hom a = F n
  | 0, F, hF => hlim F hF
  | m + 1, F, hF => by
      let F' : ∀ n, C(G, (TopRep.resolutionX (Y n) m).V) := F
      have hpt (g : G) : ∃ a : (TopRep.resolutionX X m).V, ∀ n : ℕ,
          (ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G) (q n) m).hom a =
            F' n g :=
        exists_resolutionX_of_compatible q step hq hlim m (fun n ↦ F' n g) fun n ↦
          DFunLike.congr_fun (hF n) g
      choose f hf using hpt
      have hfc : Continuous f := (continuous_into_resolutionX_iff q hq m f).mpr fun n ↦ by
        have hfn : (fun g ↦ (ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G)
            (q n) m).hom (f g)) = F' n := funext (hf · n)
        rw [hfn]
        exact (F' n).continuous
      exact ⟨(⟨f, hfc⟩ : C(G, (TopRep.resolutionX X m).V)), fun n ↦ ContinuousMap.ext (hf · n)⟩

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- Cone from `padicTopRep χ r` to `tateRepTower χ r` in `TopRep ℤ_[p] G`. -/
@[expose] noncomputable def padicRepCone (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) :
    Limits.Cone (tateRepTower χ r) where
  pt := padicTopRep χ r
  π := NatTrans.ofOpSequence (padicToModPowHom χ r) fun n ↦ by
    dsimp only [tateRepTower]
    rw [Functor.ofOpSequence_map_homOfLE_succ]
    exact (Category.id_comp (padicToModPowHom χ r n)).trans
      (padicToModPowHom_comp_modPowStepHom χ r n).symm

omit [CompactSpace G] in
/-- Cone from the forgotten homogeneous cochain complex of $\mathbb{Z}_p(\chi^r)$ to
`tateCochainTower χ r`. -/
@[expose] noncomputable def padicCochainCone (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) :
    Limits.Cone (tateCochainTower χ r) :=
  (TauCeti.ContinuousCohomology.continuousCochainsFunctor ℤ_[p] G ⋙
    (forget₂ (TopModuleCat.{u} ℤ_[p]) (ModuleCat.{u} ℤ_[p])).mapHomologicalComplex
      (ComplexShape.up ℕ)).mapCone (padicRepCone χ r)

/-- Canonical isomorphism of cochain complexes of $\mathbb{Z}_p$-modules
$C^\bullet(G, \mathbb{Z}_p(\chi^r)) \xrightarrow{\sim}
\varprojlim_n C^\bullet(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^r))$. -/
@[expose] noncomputable def padicCochainsIsoLimComplex (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) :
    ((forget₂ (TopModuleCat.{u} ℤ_[p]) (ModuleCat.{u} ℤ_[p])).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (TopRep.homogeneousCochains.{0, u, u} (padicTopRep χ r)) ≅
      (tateCochainTower χ r).limComplex := by
  let φ : ((forget₂ (TopModuleCat.{u} ℤ_[p]) (ModuleCat.{u} ℤ_[p])).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (TopRep.homogeneousCochains.{0, u, u} (padicTopRep χ r)) ⟶
      (tateCochainTower χ r).limComplex :=
    (tateCochainTower χ r).isLimitLimComplexCone.lift (padicCochainCone χ r)
  have hfac (n k : ℕ) (c : (TopRep.resolutionX (padicTopRep χ r) (k + 1)).ρ.invariants) :
      (((φ.f k).hom c : ((tateCochainTower χ r).term k).lim).1 n) =
        ((ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G)
          (padicToModPowHom χ r n)).f k).hom c := by
    have h1 : φ ≫ (tateCochainTower χ r).limComplexπ n =
        ((TauCeti.ContinuousCohomology.continuousCochainsFunctor ℤ_[p] G ⋙
          (forget₂ (TopModuleCat.{u} ℤ_[p]) (ModuleCat.{u} ℤ_[p])).mapHomologicalComplex
            (ComplexShape.up ℕ)).map (padicToModPowHom χ r n)) :=
      (tateCochainTower χ r).isLimitLimComplexCone.fac (padicCochainCone χ r) (op n)
    have h2 := congrArg ModuleCat.Hom.hom (HomologicalComplex.congr_hom h1 k)
    rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, ComplexTower.limComplexπ_f_hom] at h2
    exact (((tateCochainTower χ r).term k).limπ_apply n ((φ.f k).hom c)).symm.trans
      (LinearMap.congr_fun h2 c)
  have hqinj : ∀ {x y : (padicTopRep χ r).V},
      (∀ n, (padicToModPowHom χ r n).hom x = (padicToModPowHom χ r n).hom y) → x = y :=
    fun h ↦ PadicTateLine.ext <| PadicInt.ext_of_toZModPow.mp fun n ↦
      congrArg ModPowTateTwist.val (h n)
  have hqind : Topology.IsInducing fun (x : (padicTopRep χ r).V) n ↦
      (padicToModPowHom χ r n).hom x :=
    isInducing_pi_padicProjModPow χ r
  have hqlim : ∀ (F : ∀ n, (modPowTopRep χ r n).V),
      (∀ n, (modPowStepHom χ r n).hom (F (n + 1)) = F n) →
      ∃ x : (padicTopRep χ r).V, ∀ n, (padicToModPowHom χ r n).hom x = F n := fun F hF ↦ by
    let F' : ∀ n, ModPowTateTwist χ r n := F
    have hle : ∀ {j k : ℕ} (h : j ≤ k), modPowReduce χ r h (F' k) = F' j := by
      intro j k h
      induction k, h using Nat.le_induction with
      | base => exact LinearMap.congr_fun (modPowReduce_self χ r j) (F' j)
      | succ k hjk ih =>
        have hstep : modPowReduce χ r (Nat.le_succ k) (F' (k + 1)) = F' k := hF k
        rw [← modPowReduce_comp_modPowReduce χ r hjk (Nat.le_succ k), LinearMap.comp_apply,
          hstep, ih]
    let fam : modPowInverseLimitSubmodule χ r := ⟨F', fun _ _ h ↦ hle h⟩
    refine ⟨(padicToInverseLimitEquiv χ r).symm fam, fun n ↦ ?_⟩
    exact congrArg (fun u : modPowInverseLimitSubmodule χ r ↦ u.1 n)
      ((padicToInverseLimitEquiv χ r).apply_symm_apply fam)
  have hbij (k : ℕ) : Function.Bijective (φ.f k).hom := by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun c hc ↦ Subtype.ext ?_, fun y ↦ ?_⟩
    · let c' : (TopRep.resolutionX (padicTopRep χ r) (k + 1)).ρ.invariants := c
      refine resProj_injective (padicToModPowHom χ r) hqinj (k + 1) (b := 0) fun n ↦ ?_
      have hn := hfac n k c'
      have hc0 : (((φ.f k).hom c' : ((tateCochainTower χ r).term k).lim).1 n) = 0 := by
        change (((φ.f k).hom c : ((tateCochainTower χ r).term k).lim).1 n) = 0
        rw [hc]
        rfl
      exact (TauCeti.ContinuousCohomology.coe_cochainsMap_id_f_hom_apply
        (padicToModPowHom χ r n) k c').symm.trans
        ((congrArg Subtype.val (hn.symm.trans hc0)).trans (map_zero _).symm)
    · let y' : ((tateCochainTower χ r).term k).lim := y
      let yprod : ∀ n, (TopRep.resolutionX (modPowTopRep χ r n) (k + 1)).ρ.invariants := y'.1
      obtain ⟨a, ha⟩ := exists_resolutionX_of_compatible (padicToModPowHom χ r)
        (modPowStepHom χ r) hqind hqlim (k + 1)
        (fun n ↦ (yprod n).1) fun n ↦ by
          have hyn := (((tateCochainTower χ r).term k).mem_lim.mp y'.2) n
          rw [ModuleTower.transition_def, Functor.comp_map, HomologicalComplex.eval_map,
            Functor.comp_map, Functor.comp_map] at hyn
          dsimp only [tateRepTower] at hyn
          rw [Functor.ofOpSequence_map_homOfLE_succ] at hyn
          exact (TauCeti.ContinuousCohomology.coe_cochainsMap_id_f_hom_apply
            (modPowStepHom χ r n) k (yprod (n + 1))).symm.trans (congrArg Subtype.val hyn)
      have hainv : a ∈ (TopRep.resolutionX (padicTopRep χ r) (k + 1)).ρ.invariants := fun g ↦
        resProj_injective (padicToModPowHom χ r) hqinj (k + 1) fun n ↦ by
          let rm : TopRep.resolutionX (padicTopRep χ r) (k + 1) ⟶
              TopRep.resolutionX (modPowTopRep χ r n) (k + 1) :=
            ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G)
              (padicToModPowHom χ r n) (k + 1)
          exact (rm.hom.isIntertwining g a).trans
            ((congrArg (((modPowTopRep χ r n).resolutionX (k + 1)).ρ g) (ha n)).trans
              (((yprod n).2 g).trans (ha n).symm))
      refine ⟨⟨a, hainv⟩, Subtype.ext <| funext fun n ↦ Subtype.ext ?_⟩
      have hn := hfac n k ⟨a, hainv⟩
      exact (congrArg Subtype.val hn).trans
        ((TauCeti.ContinuousCohomology.coe_cochainsMap_id_f_hom_apply
          (padicToModPowHom χ r n) k ⟨a, hainv⟩).trans (ha n))
  have : ∀ k, IsIso (φ.f k) := fun k ↦ (ConcreteCategory.isIso_iff_bijective (φ.f k)).mpr (hbij k)
  have : IsIso φ := HomologicalComplex.Hom.isIso_of_components φ
  exact asIso φ

/-- Isomorphism between $H^i_{\mathrm{cont}}(G, \mathbb{Z}_p(\chi^r))$ and the degree-$i$ homology
of `(tateCochainTower χ r).limComplex`. -/
@[expose] noncomputable def padicCohomologyIsoLimComplexHomology (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ)
    (i : ℕ) :
    (forget₂ (TopModuleCat.{u} ℤ_[p]) (ModuleCat.{u} ℤ_[p])).obj
        (continuousCohomology.{0, u, u} i (padicTopRep χ r)) ≅
      (tateCochainTower χ r).limComplex.homology i :=
  (((TopRep.homogeneousCochains.{0, u, u} (padicTopRep χ r)).sc i).mapHomologyIso
    (forget₂ (TopModuleCat.{u} ℤ_[p]) (ModuleCat.{u} ℤ_[p]))).symm ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ_[p]) (ComplexShape.up ℕ) i).mapIso
      (padicCochainsIsoLimComplex χ r)

/-- Canonical $\mathbb{Z}_p$-linear comparison homomorphism
$H^i_{\mathrm{cont}}(G, \mathbb{Z}_p(\chi^r)) \to \varprojlim_n
H^i_{\mathrm{cont}}(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^r))$. -/
@[expose] noncomputable def padicCohomologyToLim (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (i : ℕ) :
    continuousCohomology.{0, u, u} i (padicTopRep χ r) →ₗ[ℤ_[p]]
      (tateCohomologyTower χ r i).lim :=
  (ModuleTower.limEquivOfIso (tateHomologyIsoCohomologyTower χ r i)).toLinearMap ∘ₗ
    (tateCochainTower χ r).homologyToLim i ∘ₗ
    (padicCohomologyIsoLimComplexHomology χ r i).hom.hom

/-- Degree-zero $\mathbb{Z}_p$-linear isomorphism
$H^0_{\mathrm{cont}}(G, \mathbb{Z}_p(\chi^r)) \simeq_{\mathbb{Z}_p}
\varprojlim_n H^0_{\mathrm{cont}}(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^r))$. -/
@[expose] noncomputable def padicCohomologyZeroLimEquiv (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) :
    continuousCohomology.{0, u, u} 0 (padicTopRep χ r) ≃ₗ[ℤ_[p]]
      (tateCohomologyTower χ r 0).lim := by
  refine LinearEquiv.ofBijective (padicCohomologyToLim χ r 0) ?_
  have h1 : Function.Bijective (padicCohomologyIsoLimComplexHomology χ r 0).hom.hom :=
    ConcreteCategory.bijective_of_isIso (padicCohomologyIsoLimComplexHomology χ r 0).hom
  have h2 : Function.Bijective ((tateCochainTower χ r).homologyToLim 0) :=
    ⟨(tateCochainTower χ r).homologyToLim_injective_of_forall_not_rel (by simp),
      (tateCochainTower χ r).homologyToLim_surjective (shift_surjective_tateCochainTower χ r) 0⟩
  have h3 : Function.Bijective
      (ModuleTower.limEquivOfIso (tateHomologyIsoCohomologyTower χ r 0)).toLinearMap :=
    (ModuleTower.limEquivOfIso (tateHomologyIsoCohomologyTower χ r 0)).bijective
  exact h3.comp (h2.comp h1)

/-- Canonical Milnor connecting homomorphism of $\mathbb{Z}_p$-modules
${\varprojlim_n}^1 H^k_{\mathrm{cont}}(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^r)) \to
H^{k+1}_{\mathrm{cont}}(G, \mathbb{Z}_p(\chi^r))$. -/
@[expose] noncomputable def milnorLimOneToPadicCohomology (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (k : ℕ) :
    (tateCohomologyTower χ r k).limOne →ₗ[ℤ_[p]]
      continuousCohomology.{0, u, u} (k + 1) (padicTopRep χ r) :=
  (padicCohomologyIsoLimComplexHomology χ r (k + 1)).inv.hom ∘ₗ
    (tateCochainTower χ r).limOneToHomology (shift_surjective_tateCochainTower χ r)
      (rfl : (ComplexShape.up ℕ).Rel k (k + 1)) ∘ₗ
    (ModuleTower.limOneEquivOfIso (tateHomologyIsoCohomologyTower χ r k)).symm.toLinearMap

/-- Left injectivity of the Milnor short exact sequence
$0 \to {\varprojlim_n}^1 H^k_{\mathrm{cont}}(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^r)) \to
H^{k+1}_{\mathrm{cont}}(G, \mathbb{Z}_p(\chi^r)) \to
\varprojlim_n H^{k+1}_{\mathrm{cont}}(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^r)) \to 0$. -/
theorem milnorShortExact_injective (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (k : ℕ) :
    Function.Injective (milnorLimOneToPadicCohomology χ r k) := by
  have h1 : Function.Injective (padicCohomologyIsoLimComplexHomology χ r (k + 1)).inv.hom :=
    (ConcreteCategory.bijective_of_isIso (padicCohomologyIsoLimComplexHomology χ r (k + 1)).inv).1
  have h2 : Function.Injective
      ((tateCochainTower χ r).limOneToHomology (shift_surjective_tateCochainTower χ r)
        (rfl : (ComplexShape.up ℕ).Rel k (k + 1))) :=
    (tateCochainTower χ r).limOneToHomology_injective (shift_surjective_tateCochainTower χ r)
      (rfl : (ComplexShape.up ℕ).Rel k (k + 1))
  have h3 : Function.Injective
      (ModuleTower.limOneEquivOfIso (tateHomologyIsoCohomologyTower χ r k)).symm.toLinearMap :=
    (ModuleTower.limOneEquivOfIso (tateHomologyIsoCohomologyTower χ r k)).symm.injective
  exact h1.comp (h2.comp h3)

/-- Middle exactness of the Milnor short exact sequence at
$H^{k+1}_{\mathrm{cont}}(G, \mathbb{Z}_p(\chi^r))$. -/
theorem milnorShortExact_exact (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (k : ℕ) :
    Function.Exact (milnorLimOneToPadicCohomology χ r k) (padicCohomologyToLim χ r (k + 1)) := by
  let e1 := (ModuleTower.limOneEquivOfIso (tateHomologyIsoCohomologyTower χ r k)).symm
  let e2 : (forget₂ (TopModuleCat.{u} ℤ_[p]) (ModuleCat.{u} ℤ_[p])).obj
      (continuousCohomology.{0, u, u} (k + 1) (padicTopRep χ r)) ≃ₗ[ℤ_[p]]
      (tateCochainTower χ r).limComplex.homology (k + 1) :=
    (padicCohomologyIsoLimComplexHomology χ r (k + 1)).toLinearEquiv
  let e3 := ModuleTower.limEquivOfIso (tateHomologyIsoCohomologyTower χ r (k + 1))
  have hex := (tateCochainTower χ r).exact_limOneToHomology_homologyToLim
    (shift_surjective_tateCochainTower χ r) (rfl : (ComplexShape.up ℕ).Rel k (k + 1))
  refine Function.Exact.of_ladder_linearEquiv_of_exact (e₁ := e1.symm) (e₂ := e2.symm)
    (e₃ := e3) ?_ ?_ hex
  · exact LinearMap.ext fun q ↦ congrArg
      (fun u ↦ (padicCohomologyIsoLimComplexHomology χ r (k + 1)).inv.hom
        ((tateCochainTower χ r).limOneToHomology (shift_surjective_tateCochainTower χ r)
          (rfl : (ComplexShape.up ℕ).Rel k (k + 1)) u))
      (e1.apply_symm_apply q)
  · ext x
    simp [padicCohomologyToLim, e2, e3]

/-- Right surjectivity of the Milnor short exact sequence onto
$\varprojlim_n H^{k+1}_{\mathrm{cont}}(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^r))$. -/
theorem milnorShortExact_surjective (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (k : ℕ) :
    Function.Surjective (padicCohomologyToLim χ r (k + 1)) := by
  have h1 : Function.Surjective (padicCohomologyIsoLimComplexHomology χ r (k + 1)).hom.hom :=
    (ConcreteCategory.bijective_of_isIso (padicCohomologyIsoLimComplexHomology χ r (k + 1)).hom).2
  have h2 : Function.Surjective ((tateCochainTower χ r).homologyToLim (k + 1)) :=
    (tateCochainTower χ r).homologyToLim_surjective (shift_surjective_tateCochainTower χ r) (k + 1)
  have h3 : Function.Surjective
      (ModuleTower.limEquivOfIso (tateHomologyIsoCohomologyTower χ r (k + 1))).toLinearMap :=
    (ModuleTower.limEquivOfIso (tateHomologyIsoCohomologyTower χ r (k + 1))).surjective
  exact h3.comp (h2.comp h1)

/-- Canonical $\mathbb{Z}_p$-linear isomorphism
$H^{k+1}_{\mathrm{cont}}(G, \mathbb{Z}_p(\chi^r)) \simeq_{\mathbb{Z}_p}
\varprojlim_n H^{k+1}_{\mathrm{cont}}(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^r))$ whenever
${\varprojlim_n}^1 H^k_{\mathrm{cont}}(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^r)) = 0$. -/
@[expose] noncomputable def padicCohomologySuccLimEquiv (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (k : ℕ)
    (hlim1 : Subsingleton (tateCohomologyTower χ r k).limOne) :
    continuousCohomology.{0, u, u} (k + 1) (padicTopRep χ r) ≃ₗ[ℤ_[p]]
      (tateCohomologyTower χ r (k + 1)).lim :=
  LinearEquiv.ofBijective (padicCohomologyToLim χ r (k + 1))
    ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ by
        obtain ⟨y, rfl⟩ := (milnorShortExact_exact χ r k x).1 hx
        rw [hlim1.elim y 0, map_zero],
      milnorShortExact_surjective χ r k⟩

/-- Tate's projective-limit cohomology comparison (Tate 1976, Proposition 2.3): whenever every
finite-level group $H^k_{\mathrm{cont}}(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^r))$ is finite,
${\varprojlim_n}^1 = 0$ and continuous $p$-adic Tate-twist cohomology identifies
$\mathbb{Z}_p$-linearly with
$\varprojlim_n H^{k+1}_{\mathrm{cont}}(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^r))$. -/
@[expose] noncomputable def padicCohomologySuccLimEquivOfFinite (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (k : ℕ)
    (hfin : ∀ n : ℕ,
      Finite (continuousCohomology k (ofDiscreteModule ℤ G (ModPowTateTwist χ r n)))) :
    continuousCohomology.{0, u, u} (k + 1) (padicTopRep χ r) ≃ₗ[ℤ_[p]]
      (tateCohomologyTower χ r (k + 1)).lim := by
  have : ∀ n : ℕ, IsArtinian ℤ_[p] ((tateCohomologyTower χ r k).obj (op n)) := fun n ↦ by
    let e : continuousCohomology k (ofDiscreteModule ℤ G (ModPowTateTwist χ r n)) ≃
        ((tateCohomologyTower χ r k).obj (op n)) :=
      (@ofDiscreteModuleRestrictScalarsIntEquiv.{0, u, u} ℤ_[p] _ _ G _ _ _
        (modPowTopRep χ r n) (ModPowTateTwist.instDiscreteTopology χ r n) k).toEquiv
    have : Finite ((tateCohomologyTower χ r k).obj (op n)) :=
      @Finite.of_equiv _ _ (hfin n) e
    exact isArtinian_of_finite
  have hml : (tateCohomologyTower χ r k).IsMittagLeffler :=
    (tateCohomologyTower χ r k).isMittagLeffler_of_isArtinian
  exact padicCohomologySuccLimEquiv χ r k
    ((tateCohomologyTower χ r k).subsingleton_limOne_of_isMittagLeffler hml)

end CohomologyAndMilnor

/-! ### 3. Vanishing of $H^0(G, \mathbb{Z}_p(\chi^r))$ and Coates–Lichtenbaum Order -/

section DegreeZeroInvariants

/-- Additive subgroup of $G$-fixed elements $M^G \le M$ of a `DistribMulAction G M`. -/
@[expose] def fixedAddSubgroup (G : Type u) (M : Type u) [Group G] [AddCommGroup M]
    [DistribMulAction G M] : AddSubgroup M where
  carrier := MulAction.fixedPoints G M
  add_mem' ha hb g := by rw [smul_add, ha g, hb g]
  zero_mem' g := smul_zero g
  neg_mem' ha g := by rw [smul_neg, ha g]

/-- Membership in `fixedAddSubgroup G M` is pointwise $G$-invariance. -/
@[simp]
theorem mem_fixedAddSubgroup {G : Type u} {M : Type u} [Group G] [AddCommGroup M]
    [DistribMulAction G M] (x : M) :
    x ∈ fixedAddSubgroup G M ↔ ∀ g : G, g • x = x :=
  Iff.rfl

/-- Degree-zero additive equivalence $H^0_{\mathrm{cont}}(G, M) \simeq_+ M^G$ for a discrete
$G$-module $M$. -/
@[expose] noncomputable def h0DiscreteEquivFixedPoints (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (M : Type u) [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction G M] :
    continuousCohomology 0 (ofDiscreteModule ℤ G M) ≃+ fixedAddSubgroup G M :=
  let z := (ContinuousCohomology.zeroIso (ofDiscreteModule ℤ G M)).toContinuousLinearEquiv
  z.toAddEquiv.trans
    { toFun x := ⟨x.1, x.2⟩
      invFun x := ⟨x.1, x.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }

variable {p : ℕ} [hp : Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G]

/-- Whenever $\exists g \in G$ with $\chi(g)^r \neq 1$, the $G$-fixed subgroup
$\mathbb{Z}_p(\chi^r)^G$ vanishes. -/
theorem subsingleton_invariants_padic_of_exists_ne_one (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ)
    (h : ∃ g : G, charPow χ r g ≠ 1) :
    Subsingleton (fixedAddSubgroup G (PadicTateLine χ r)) := by
  obtain ⟨g₀, hg₀⟩ := h
  refine ⟨fun x y ↦ Subtype.ext <| PadicTateLine.ext ?_⟩
  have hx : ((charPow χ r g₀ : ℤ_[p]ˣ) : ℤ_[p]) * x.1.val = x.1.val :=
    congrArg PadicTateLine.val (x.2 g₀)
  have hy : ((charPow χ r g₀ : ℤ_[p]ˣ) : ℤ_[p]) * y.1.val = y.1.val :=
    congrArg PadicTateLine.val (y.2 g₀)
  have hne : ((charPow χ r g₀ : ℤ_[p]ˣ) : ℤ_[p]) - 1 ≠ 0 :=
    sub_ne_zero.mpr (fun h1 ↦ hg₀ (Units.ext h1))
  have hmul : (((charPow χ r g₀ : ℤ_[p]ˣ) : ℤ_[p]) - 1) * (x.1.val - y.1.val) = 0 := by
    linear_combination hx - hy
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne)

/-- Whenever $\chi^{(r)} \neq 1$, continuous degree-zero cohomology
$H^0_{\mathrm{cont}}(G, \mathbb{Z}_p(\chi^r))$ vanishes. -/
theorem subsingleton_h0_padic_of_charPow_ne_one [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ)
    (h : charPow χ r ≠ 1) :
    Subsingleton (continuousCohomology.{0, u, u} 0 (padicTopRep χ r)) := by
  obtain ⟨g₀, hg₀⟩ := DFunLike.ne_iff.mp h
  have : Subsingleton (padicTopRep χ r).ρ.invariants := by
    refine ⟨fun x y ↦ Subtype.ext <| PadicTateLine.ext ?_⟩
    let x' : PadicTateLine χ r := x.1
    let y' : PadicTateLine χ r := y.1
    have hx : ((charPow χ r g₀ : ℤ_[p]ˣ) : ℤ_[p]) * x'.val = x'.val :=
      congrArg PadicTateLine.val (x.2 g₀)
    have hy : ((charPow χ r g₀ : ℤ_[p]ˣ) : ℤ_[p]) * y'.val = y'.val :=
      congrArg PadicTateLine.val (y.2 g₀)
    have hne : ((charPow χ r g₀ : ℤ_[p]ˣ) : ℤ_[p]) - 1 ≠ 0 :=
      sub_ne_zero.mpr (fun h1 ↦ hg₀ (Units.ext h1))
    have hmul : (((charPow χ r g₀ : ℤ_[p]ˣ) : ℤ_[p]) - 1) * (x'.val - y'.val) = 0 := by
      linear_combination hx - hy
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne)
  exact (ContinuousCohomology.zeroIso.{0, u, u}
    (padicTopRep χ r)).toContinuousLinearEquiv.toEquiv.subsingleton

/-- Valuation exponent
$m_{\chi, r} := \inf \{ v_p(\chi(g)^r - 1) \mid g \in G,\, \chi(g)^r \neq 1 \}$. -/
@[expose] noncomputable def twistValuationExponent (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) : ℕ :=
  sInf {k : ℕ | ∃ g : G, charPow χ r g ≠ 1 ∧
    (((charPow χ r g : ℤ_[p]ˣ) : ℤ_[p]) - 1).valuation = k}

/-- Coates–Lichtenbaum invariant $w_r^{(p)}(\chi) := \lvert H^0_{\mathrm{cont}}(G,
(\mathbb{Q}_p/\mathbb{Z}_p)(\chi^r))\rvert$. -/
@[expose]
noncomputable def coatesLichtenbaumOrder [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) : ℕ :=
  Nat.card (continuousCohomology 0 (ofDiscreteModule ℤ G (DivisibleTateTwist χ r)))

private theorem exists_achieving_twistValuationExponent (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ)
    (h : ∃ g : G, charPow χ r g ≠ 1) :
    ∃ g : G, charPow χ r g ≠ 1 ∧
      (((charPow χ r g : ℤ_[p]ˣ) : ℤ_[p]) - 1).valuation = twistValuationExponent χ r := by
  obtain ⟨g₀, hg₀⟩ := h
  exact Nat.sInf_mem (s := {k : ℕ | ∃ g : G, charPow χ r g ≠ 1 ∧
    (((charPow χ r g : ℤ_[p]ˣ) : ℤ_[p]) - 1).valuation = k}) ⟨_, g₀, hg₀, rfl⟩

private theorem pow_twistValuationExponent_dvd_sub_one (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (g : G) :
    (p : ℤ_[p]) ^ twistValuationExponent χ r ∣ ((charPow χ r g : ℤ_[p]ˣ) : ℤ_[p]) - 1 := by
  by_cases hg : charPow χ r g = 1
  · rw [hg, Units.val_one, sub_self]
    exact dvd_zero _
  · have hne : ((charPow χ r g : ℤ_[p]ˣ) : ℤ_[p]) - 1 ≠ 0 :=
      sub_ne_zero.mpr (fun h1 ↦ hg (Units.ext h1))
    have hle : twistValuationExponent χ r ≤ (((charPow χ r g : ℤ_[p]ˣ) : ℤ_[p]) - 1).valuation :=
      csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ ⟨g, hg, rfl⟩
    rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation _ hne]
    exact hle

/-- The augmentation-twist ideal $(\chi(g)^r - 1 : g \in G) \trianglelefteq \mathbb{Z}_p$ equals
$p^{m_{\chi, r}} \mathbb{Z}_p$ whenever $\exists g \in G,\, \chi(g)^r \neq 1$. -/
theorem span_charPow_sub_one_eq_span_pow (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ)
    (h : ∃ g : G, charPow χ r g ≠ 1) :
    Ideal.span (Set.range fun g : G ↦ ((charPow χ r g : ℤ_[p]ˣ) : ℤ_[p]) - 1) =
      Ideal.span {(p : ℤ_[p]) ^ twistValuationExponent χ r} := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le]
    rintro _ ⟨g, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    exact pow_twistValuationExponent_dvd_sub_one χ r g
  · obtain ⟨g₁, hg₁, hv₁⟩ := exists_achieving_twistValuationExponent χ r h
    have hne : ((charPow χ r g₁ : ℤ_[p]ˣ) : ℤ_[p]) - 1 ≠ 0 :=
      sub_ne_zero.mpr (fun h1 ↦ hg₁ (Units.ext h1))
    rw [← hv₁, ← PadicInt.span_singleton_eq_span_pow_valuation hne, Ideal.span_le]
    rintro _ ⟨rfl⟩
    exact Ideal.subset_span ⟨g₁, rfl⟩

/-- Pointwise characterization of $G$-invariants in $(\mathbb{Q}_p/\mathbb{Z}_p)(\chi^r)$ as the
$p^{m_{\chi, r}}$-torsion subgroup when $\chi^{(r)} \neq 1$. -/
theorem mem_fixedPoints_divisible_iff (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ)
    (h : ∃ g : G, charPow χ r g ≠ 1) (z : DivisibleTateTwist χ r) :
    (∀ g : G, g • z = z) ↔ p ^ twistValuationExponent χ r • z = 0 := by
  constructor
  · intro hz
    obtain ⟨g₁, hg₁, hv₁⟩ := exists_achieving_twistValuationExponent χ r h
    have hne : ((charPow χ r g₁ : ℤ_[p]ˣ) : ℤ_[p]) - 1 ≠ 0 :=
      sub_ne_zero.mpr (fun h1 ↦ hg₁ (Units.ext h1))
    have hkill : (((charPow χ r g₁ : ℤ_[p]ˣ) : ℤ_[p]) - 1) • z = 0 := by
      rw [sub_smul, one_smul, ← DivisibleTateTwist.smul_def, hz g₁, sub_self]
    obtain ⟨c, hc⟩ := PadicInt.dvd_pow_valuation hne
    rw [hv₁] at hc
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow, hc, mul_comm, mul_smul, hkill, smul_zero]
  · intro hz g
    obtain ⟨c, hc⟩ := pow_twistValuationExponent_dvd_sub_one χ r g
    have hsub : (((charPow χ r g : ℤ_[p]ˣ) : ℤ_[p]) - 1) • z = 0 := by
      rw [hc, mul_comm, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, hz, smul_zero]
    rw [sub_smul, one_smul, ← DivisibleTateTwist.smul_def, sub_eq_zero] at hsub
    exact hsub

/-- Additive equivalence
$(\mathbb{Q}_p/\mathbb{Z}_p)(\chi^r)^G \simeq_+ \mathbb{Z}/p^{m_{\chi, r}}\mathbb{Z}$ when
$\chi^{(r)} \neq 1$. -/
@[expose] noncomputable def fixedPointsDivisibleEquivZMod (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ)
    (h : ∃ g : G, charPow χ r g ≠ 1) :
    fixedAddSubgroup G (DivisibleTateTwist χ r) ≃+
      ZMod (p ^ twistValuationExponent χ r) := by
  set m := twistValuationExponent χ r
  have hmem (x : ModPowTateTwist χ r m) :
      torsionIncl χ r m x ∈ fixedAddSubgroup G (DivisibleTateTwist χ r) := by
    rw [mem_fixedAddSubgroup]
    exact (mem_fixedPoints_divisible_iff χ r h _).mpr
      ((mem_range_torsionIncl_iff χ r m _).mp ⟨x, rfl⟩)
  let φ : ModPowTateTwist χ r m →+
      fixedAddSubgroup G (DivisibleTateTwist χ r) :=
    (torsionIncl χ r m).toAddMonoidHom.codRestrict _ hmem
  have hbij : Function.Bijective φ := by
    refine ⟨fun a b hab ↦ torsionIncl_injective χ r m (congrArg Subtype.val hab), fun z ↦ ?_⟩
    have hz : p ^ m • z.1 = 0 := (mem_fixedPoints_divisible_iff χ r h z.1).mp z.2
    obtain ⟨x, hx⟩ := (mem_range_torsionIncl_iff χ r m z.1).mpr hz
    exact ⟨x, Subtype.ext hx⟩
  exact (AddEquiv.ofBijective φ hbij).symm.trans (ModPowTateTwist.toZModAddEquiv χ r m)

/-- Finiteness of $H^0_{\mathrm{cont}}(G, (\mathbb{Q}_p/\mathbb{Z}_p)(\chi^r))$ whenever
$\chi^{(r)} \neq 1$. -/
theorem finite_h0_divisible_of_ne_one [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ)
    (h : charPow χ r ≠ 1) :
    Finite (continuousCohomology 0 (ofDiscreteModule ℤ G (DivisibleTateTwist χ r))) := by
  have hex : ∃ g : G, charPow χ r g ≠ 1 := by
    obtain ⟨g, hg⟩ := DFunLike.ne_iff.mp h
    exact ⟨g, hg⟩
  have : NeZero (p ^ twistValuationExponent χ r) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  exact Finite.of_equiv _
    ((h0DiscreteEquivFixedPoints G (DivisibleTateTwist χ r)).trans
      (fixedPointsDivisibleEquivZMod χ r hex)).symm.toEquiv

/-- Exact Coates–Lichtenbaum cardinality formula
$w_r^{(p)}(\chi) = \lvert H^0_{\mathrm{cont}}(G, (\mathbb{Q}_p/\mathbb{Z}_p)(\chi^r))\rvert =
p^{m_{\chi, r}}$ whenever $\chi^{(r)} \neq 1$. -/
theorem coatesLichtenbaumOrder_eq_pow [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ)
    (h : charPow χ r ≠ 1) :
    coatesLichtenbaumOrder χ r = p ^ twistValuationExponent χ r := by
  have hex : ∃ g : G, charPow χ r g ≠ 1 := by
    obtain ⟨g, hg⟩ := DFunLike.ne_iff.mp h
    exact ⟨g, hg⟩
  rw [coatesLichtenbaumOrder,
    Nat.card_congr ((h0DiscreteEquivFixedPoints G (DivisibleTateTwist χ r)).trans
      (fixedPointsDivisibleEquivZMod χ r hex)).toEquiv,
    Nat.card_zmod]

/-- Exact finite-level invariant cardinality formula
$\lvert H^0_{\mathrm{cont}}(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^r))\rvert = p^{\min(n, m_{\chi, r})}$
for every $n \in \mathbb{N}$ whenever $\chi^{(r)} \neq 1$. -/
theorem natCard_h0_modPow_eq_pow_min [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ)
    (h : charPow χ r ≠ 1) (n : ℕ) :
    Nat.card (continuousCohomology 0 (ofDiscreteModule ℤ G (ModPowTateTwist χ r n))) =
      p ^ min n (twistValuationExponent χ r) := by
  have hex : ∃ g : G, charPow χ r g ≠ 1 := by
    obtain ⟨g, hg⟩ := DFunLike.ne_iff.mp h
    exact ⟨g, hg⟩
  let m := twistValuationExponent χ r
  let k := min n m
  have hkn : k ≤ n := min_le_left n m
  have hkm : k ≤ m := min_le_right n m
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkn
  rw [add_comm] at hd
  let j : ModPowTateTwist χ r k →+
      fixedAddSubgroup G (ModPowTateTwist χ r (d + k)) :=
    (modPowIncl χ r k d).toAddMonoidHom.codRestrict _ fun x ↦ by
      rw [mem_fixedAddSubgroup]
      intro g
      apply torsionIncl_injective χ r (d + k)
      have hcomp : torsionIncl χ r (d + k) (modPowIncl χ r k d x) = torsionIncl χ r k x :=
        LinearMap.congr_fun (torsionIncl_comp_modPowIncl χ r k d) x
      change torsionIncl χ r (d + k) (g • modPowIncl χ r k d x) =
        torsionIncl χ r (d + k) (modPowIncl χ r k d x)
      rw [torsionIncl_equivariant, hcomp]
      refine (mem_fixedPoints_divisible_iff χ r hex _).mpr ?_ g
      have hkx : p ^ k • torsionIncl χ r k x = 0 := by
        rw [← map_nsmul, ModPowTateTwist.pow_nsmul_eq_zero, map_zero]
      obtain ⟨r', hr'⟩ := Nat.exists_eq_add_of_le hkm
      change p ^ m • torsionIncl χ r k x = 0
      rw [hr', add_comm, pow_add, mul_smul, hkx, smul_zero]
  have hbij : Function.Bijective j := by
    refine ⟨fun a b hab ↦ modPowIncl_injective χ r k d (congrArg Subtype.val hab), fun y ↦ ?_⟩
    have hy_div : ∀ g : G, g • torsionIncl χ r (d + k) y.1 = torsionIncl χ r (d + k) y.1 :=
      fun g ↦ by rw [← torsionIncl_equivariant, y.2 g]
    have hmy : p ^ m • torsionIncl χ r (d + k) y.1 = 0 :=
      (mem_fixedPoints_divisible_iff χ r hex _).mp hy_div
    have hny : p ^ (d + k) • torsionIncl χ r (d + k) y.1 = 0 := by
      rw [← map_nsmul, ModPowTateTwist.pow_nsmul_eq_zero, map_zero]
    have hpow : p ^ k = p ^ (d + k) ∨ p ^ k = p ^ m := by
      rcases min_choice n m with hk | hk
      · exact Or.inl (congrArg (p ^ ·) (hk.trans hd))
      · exact Or.inr (congrArg (p ^ ·) hk)
    have hky : p ^ k • torsionIncl χ r (d + k) y.1 = 0 := by
      rcases hpow with hp1 | hp1
      · rw [hp1]
        exact hny
      · rw [hp1]
        exact hmy
    have hky' : p ^ k • y.1 = 0 :=
      torsionIncl_injective χ r (d + k) (by rw [map_nsmul, map_zero, hky])
    have hred0 : modPowReduce χ r (Nat.le_add_right d k) y.1 = 0 := by
      obtain ⟨a, ha⟩ := ZMod.intCast_surjective y.1.val
      let b : ℤ := (p ^ k : ℕ) * a
      have hb0 : (b : ZMod (p ^ (d + k))) = 0 := by
        have hv := congrArg ModPowTateTwist.val hky'
        rw [ModPowTateTwist.val_nsmul, ← ha, nsmul_eq_mul, ModPowTateTwist.val_zero] at hv
        simpa only [b, Int.cast_mul, Int.cast_natCast] using hv
      have hdvd1 : ((p ^ (d + k) : ℕ) : ℤ) ∣ (p ^ k : ℕ) * a :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd b (p ^ (d + k))).mp hb0
      have hdvd2 : ((p ^ k : ℕ) : ℤ) * ((p ^ d : ℕ) : ℤ) ∣ ((p ^ k : ℕ) : ℤ) * a := by
        rwa [add_comm d k, pow_add, Nat.cast_mul] at hdvd1
      have hpk0 : ((p ^ k : ℕ) : ℤ) ≠ 0 :=
        Int.natCast_ne_zero.mpr (pow_ne_zero k hp.out.ne_zero)
      have hda : ((p ^ d : ℕ) : ℤ) ∣ a := (mul_dvd_mul_iff_left hpk0).mp hdvd2
      apply ModPowTateTwist.ext
      rw [val_modPowReduce, ModPowTateTwist.val_zero, ← ha, map_intCast]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd a (p ^ d)).mpr hda
    obtain ⟨x, hx⟩ := ((bocksteinShortExact χ r k d).exact y.1).1 hred0
    exact ⟨x, Subtype.ext ((bocksteinShortExact_incl_apply χ r k d x).symm.trans hx)⟩
  have heq1 : continuousCohomology 0 (ofDiscreteModule ℤ G (ModPowTateTwist χ r (d + k))) ≃+
      ZMod (p ^ k) :=
    (h0DiscreteEquivFixedPoints G (ModPowTateTwist χ r (d + k))).trans
      ((AddEquiv.ofBijective j hbij).symm.trans (ModPowTateTwist.toZModAddEquiv χ r k))
  rw [hd, Nat.card_congr heq1.toEquiv, Nat.card_zmod, ← hd]

/-- For an odd prime $p$, the principal unit $1 + p \in \mathbb{Z}_p^\times$ satisfies
$(1 + p)^2 \neq 1$ and $v_p((1 + p)^2 - 1) = 1$. -/
theorem padicInt_one_add_p_sq_valuation (hp_odd : p ≠ 2) :
    ((1 + (p : ℤ_[p])) ^ 2 - 1 ≠ 0) ∧
      ((1 + (p : ℤ_[p])) ^ 2 - 1).valuation = 1 := by
  have hfac : (1 + (p : ℤ_[p])) ^ 2 - 1 = (p : ℤ_[p]) * (2 + (p : ℤ_[p])) := by ring
  have hcop : p.Coprime (2 + p) := by
    rw [Nat.coprime_add_self_right]
    exact hp.out.coprime_iff_not_dvd.mpr fun hdvd ↦
      hp_odd (le_antisymm (Nat.le_of_dvd two_pos hdvd) hp.out.two_le)
  have hu : IsUnit (2 + (p : ℤ_[p])) := by
    simpa [Nat.cast_add] using PadicInt.isUnit_natCast_of_coprime (p := p) hcop
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hne : (1 + (p : ℤ_[p])) ^ 2 - 1 ≠ 0 := by
    rw [hfac]
    exact mul_ne_zero hp0 hu.ne_zero
  refine ⟨hne, ?_⟩
  have hspan : Ideal.span {(1 + (p : ℤ_[p])) ^ 2 - 1} = Ideal.span {(p : ℤ_[p]) ^ 1} := by
    rw [hfac, pow_one, Ideal.span_singleton_mul_right_unit hu]
  have h1 := (PadicInt.span_singleton_eq_span_pow_valuation hne).symm.trans hspan
  have hmem1 := Ideal.mem_span_singleton_self ((p : ℤ_[p]) ^ 1)
  rw [← h1, PadicInt.mem_span_pow_iff_le_valuation _ (pow_ne_zero 1 hp0)] at hmem1
  have hmem2 := Ideal.mem_span_singleton_self
    ((p : ℤ_[p]) ^ ((1 + (p : ℤ_[p])) ^ 2 - 1).valuation)
  rw [h1, PadicInt.mem_span_pow_iff_le_valuation _ (pow_ne_zero _ hp0)] at hmem2
  simp only [PadicInt.valuation_p, PadicInt.valuation_pow, mul_one] at hmem1 hmem2
  exact le_antisymm hmem1 hmem2

/-- For an odd prime $p$, whenever $1 + p \in \chi(G)$, every finite-level group
$H^0_{\mathrm{cont}}(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^2))$ has order $\le p$ uniformly in $n$,
and $w_2^{(p)}(\chi) \mid p$. -/
theorem natCard_h0_modPow_two_le_p_of_one_add_p_mem [IsTopologicalGroup G] (hp_odd : p ≠ 2)
    (χ : G →ₜ* ℤ_[p]ˣ) (hmem : ∃ g : G, (χ g : ℤ_[p]) = 1 + (p : ℤ_[p])) :
    (∀ n : ℕ,
      Nat.card (continuousCohomology 0 (ofDiscreteModule ℤ G (ModPowTateTwist χ 2 n))) ≤ p) ∧
      coatesLichtenbaumOrder χ 2 ∣ p := by
  obtain ⟨g₁, hg₁⟩ := hmem
  obtain ⟨hne, hval⟩ := padicInt_one_add_p_sq_valuation (p := p) hp_odd
  have hsq_eq : ((charPow χ 2 g₁ : ℤ_[p]ˣ) : ℤ_[p]) = (1 + (p : ℤ_[p])) ^ 2 := by
    rw [charPow_apply, zpow_two, Units.val_mul, hg₁, sq]
  have hg₁_ne : charPow χ 2 g₁ ≠ 1 := fun h1 ↦ hne <| by
    have hval1 := congrArg (Units.val : ℤ_[p]ˣ → ℤ_[p]) h1
    rw [hsq_eq, Units.val_one] at hval1
    exact sub_eq_zero.mpr hval1
  have hχ_ne : charPow χ 2 ≠ 1 := fun h1 ↦ hg₁_ne (DFunLike.congr_fun h1 g₁)
  have hexp_le : twistValuationExponent χ 2 ≤ 1 :=
    csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ ⟨g₁, hg₁_ne, by rwa [hsq_eq]⟩
  refine ⟨fun n ↦ ?_, ?_⟩
  · rw [natCard_h0_modPow_eq_pow_min χ 2 hχ_ne n]
    exact (Nat.pow_le_pow_right hp.out.pos ((min_le_right n _).trans hexp_le)).trans_eq (pow_one p)
  · rw [coatesLichtenbaumOrder_eq_pow χ 2 hχ_ne]
    simpa only [pow_one] using pow_dvd_pow p hexp_le

/-- Whenever $\chi(G)$ contains an element whose residue modulo $p$ has square $\neq 1$ in
$\mathbb{Z}/p\mathbb{Z}$ (such as a Teichmüller square for $p \ge 5$), $w_2^{(p)}(\chi) = 1$ and
$H^0_{\mathrm{cont}}(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^2)) = 0$ for all $n \in \mathbb{N}$. -/
theorem subsingleton_h0_modPow_two_of_exists_toZMod_sq_ne_one [IsTopologicalGroup G]
    (χ : G →ₜ* ℤ_[p]ˣ) (h : ∃ g : G, PadicInt.toZMod (χ g : ℤ_[p]) ^ 2 ≠ 1) :
    coatesLichtenbaumOrder χ 2 = 1 ∧
      ∀ n : ℕ, Subsingleton
        (continuousCohomology 0 (ofDiscreteModule ℤ G (ModPowTateTwist χ 2 n))) := by
  obtain ⟨g₀, hg₀⟩ := h
  have hnotdvd : ¬ (p : ℤ_[p]) ∣ ((charPow χ 2 g₀ : ℤ_[p]ˣ) : ℤ_[p]) - 1 := by
    rw [← PadicInt.toZMod_eq_zero_iff_dvd, map_sub, map_one, sub_eq_zero,
      charPow_apply, zpow_two, Units.val_mul, map_mul, ← sq]
    exact hg₀
  have hu : IsUnit (((charPow χ 2 g₀ : ℤ_[p]ˣ) : ℤ_[p]) - 1) := by
    by_contra hnu
    exact hnotdvd (PadicInt.not_isUnit_iff_dvd.mp hnu)
  have hg₀_ne : charPow χ 2 g₀ ≠ 1 := fun h1 ↦ hu.ne_zero (by rw [h1, Units.val_one, sub_self])
  have hχ_ne : charPow χ 2 ≠ 1 := fun h1 ↦ hg₀_ne (DFunLike.congr_fun h1 g₀)
  have hexp0 : twistValuationExponent χ 2 = 0 :=
    Nat.eq_zero_of_le_zero <| csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩
      ⟨g₀, hg₀_ne, PadicInt.valuation_eq_zero_of_isUnit hu⟩
  refine ⟨by rw [coatesLichtenbaumOrder_eq_pow χ 2 hχ_ne, hexp0, pow_zero], fun n ↦ ?_⟩
  have hcard1 :
      Nat.card (continuousCohomology 0 (ofDiscreteModule ℤ G (ModPowTateTwist χ 2 n))) = 1 := by
    rw [natCard_h0_modPow_eq_pow_min χ 2 hχ_ne n, hexp0, Nat.min_zero, pow_zero]
  exact (Nat.card_eq_one_iff_unique.mp hcard1).1

end DegreeZeroInvariants

/-! ### 4. Concrete Rational Instantiation ($w_2(\mathbb{Q}) = 24$) and $r = 0$ Sharpness -/

section RationalAndSharpness

private theorem rat_charPow_two_ne_one (p : ℕ) [Fact p.Prime] :
    charPow (continuousLocalCyclotomicCharacter p ℚ) 2 ≠ 1 := by
  intro h1
  by_cases hp2 : p = 2
  · subst hp2
    have hcop3 : (2 : ℕ).Coprime 3 := by decide
    let u : ℤ_[2]ˣ := (PadicInt.isUnit_natCast_of_coprime (p := 2) hcop3).unit
    obtain ⟨σ, hσ⟩ := surjective_localCyclotomicCharacter_rat 2 u
    have hval := congrArg (Units.val : ℤ_[2]ˣ → ℤ_[2]) (DFunLike.congr_fun h1 σ)
    rw [charPow_apply, continuousLocalCyclotomicCharacter_apply, hσ, zpow_two,
      Units.val_mul, IsUnit.unit_spec, ContinuousMonoidHom.coe_one, Pi.one_apply,
      Units.val_one] at hval
    norm_num at hval
  · obtain ⟨u, hu⟩ := PadicInt.isUnit_one_add_of_dvd (dvd_refl (p : ℤ_[p]))
    obtain ⟨σ, hσ⟩ := surjective_localCyclotomicCharacter_rat p u
    have hval := congrArg (Units.val : ℤ_[p]ˣ → ℤ_[p]) (DFunLike.congr_fun h1 σ)
    rw [charPow_apply, continuousLocalCyclotomicCharacter_apply, hσ, zpow_two,
      Units.val_mul, hu, ← sq, ContinuousMonoidHom.coe_one, Pi.one_apply,
      Units.val_one] at hval
    exact (padicInt_one_add_p_sq_valuation (p := p) hp2).1 (sub_eq_zero.mpr hval)

private theorem rat_exists_toZMod_sq_ne_one_of_five_le (p : ℕ) [hp : Fact p.Prime]
    (hp5 : 5 ≤ p) :
    ∃ σ : Field.absoluteGaloisGroup ℚ,
      PadicInt.toZMod (continuousLocalCyclotomicCharacter p ℚ σ : ℤ_[p]) ^ 2 ≠ 1 := by
  have hcop2 : p.Coprime 2 :=
    hp.out.coprime_iff_not_dvd.mpr fun hdvd ↦ by
      have := Nat.le_of_dvd two_pos hdvd
      omega
  let u : ℤ_[p]ˣ := (PadicInt.isUnit_natCast_of_coprime (p := p) hcop2).unit
  obtain ⟨σ, hσ⟩ := surjective_localCyclotomicCharacter_rat p u
  refine ⟨σ, ?_⟩
  rw [continuousLocalCyclotomicCharacter_apply, hσ, IsUnit.unit_spec, map_natCast]
  intro hsq
  have h3 : ((3 : ℕ) : ZMod p) = 0 := by
    have hsub : ((2 : ZMod p) ^ 2 - 1 : ZMod p) = 0 := sub_eq_zero.mpr hsq
    norm_num at hsub
    exact hsub
  have hdvd3 : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3
  have := Nat.le_of_dvd (by decide : 0 < 3) hdvd3
  omega

/-- For every prime $p$, $H^0_{\mathrm{cont}}(G_{\mathbb{Q}}, \mathbb{Z}_p(2)) = 0$. -/
theorem subsingleton_rat_h0_padic_two (p : ℕ) [Fact p.Prime] :
    Subsingleton (continuousCohomology.{0, 0, 0} 0
      (padicTopRep (continuousLocalCyclotomicCharacter p ℚ) 2)) :=
  subsingleton_h0_padic_of_charPow_ne_one _ 2 (rat_charPow_two_ne_one p)

/-- For every prime $p \ge 5$, $w_2^{(p)}(\mathbb{Q}) = 1$. -/
theorem rat_coatesLichtenbaumOrder_two_eq_one_of_five_le (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    coatesLichtenbaumOrder (continuousLocalCyclotomicCharacter p ℚ) 2 = 1 :=
  (subsingleton_h0_modPow_two_of_exists_toZMod_sq_ne_one
    (continuousLocalCyclotomicCharacter p ℚ) (rat_exists_toZMod_sq_ne_one_of_five_le p hp5)).1

/-- For every prime $p \ge 5$ and every $n \in \mathbb{N}$,
$H^0_{\mathrm{cont}}(G_{\mathbb{Q}}, (\mathbb{Z}/p^n\mathbb{Z})(2)) = 0$. -/
theorem subsingleton_rat_h0_modPow_two_of_five_le (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) :
    Subsingleton (continuousCohomology 0
      (ofDiscreteModule ℤ (Field.absoluteGaloisGroup ℚ)
        (ModPowTateTwist (continuousLocalCyclotomicCharacter p ℚ) 2 n))) :=
  (subsingleton_h0_modPow_two_of_exists_toZMod_sq_ne_one
    (continuousLocalCyclotomicCharacter p ℚ) (rat_exists_toZMod_sq_ne_one_of_five_le p hp5)).2 n

private theorem rat_twistValuationExponent_two_three :
    twistValuationExponent (continuousLocalCyclotomicCharacter 3 ℚ) 2 = 1 := by
  let χ := continuousLocalCyclotomicCharacter 3 ℚ
  obtain ⟨u, hu⟩ := PadicInt.isUnit_one_add_of_dvd (dvd_refl (3 : ℤ_[3]))
  obtain ⟨σ, hσ⟩ := surjective_localCyclotomicCharacter_rat 3 u
  obtain ⟨hne, hval⟩ := padicInt_one_add_p_sq_valuation (p := 3) (by decide)
  have hσ_eq : ((charPow χ 2 σ : ℤ_[3]ˣ) : ℤ_[3]) = (1 + (3 : ℤ_[3])) ^ 2 := by
    rw [charPow_apply, continuousLocalCyclotomicCharacter_apply, hσ, zpow_two,
      Units.val_mul, hu, sq]
  have hσ_ne : charPow χ 2 σ ≠ 1 := fun h1 ↦ hne <| by
    have hv := congrArg (Units.val : ℤ_[3]ˣ → ℤ_[3]) h1
    rw [hσ_eq, Units.val_one] at hv
    exact sub_eq_zero.mpr hv
  have hσ_val : (((charPow χ 2 σ : ℤ_[3]ˣ) : ℤ_[3]) - 1).valuation = 1 := by
    rwa [hσ_eq]
  have hle1 : twistValuationExponent χ 2 ≤ 1 :=
    csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ ⟨σ, hσ_ne, hσ_val⟩
  have hge1 : 1 ≤ twistValuationExponent χ 2 := by
    refine le_csInf ⟨1, σ, hσ_ne, hσ_val⟩ ?_
    rintro k ⟨τ, hτ_ne, rfl⟩
    have hτ0 : ((charPow χ 2 τ : ℤ_[3]ˣ) : ℤ_[3]) - 1 ≠ 0 :=
      sub_ne_zero.mpr (fun h1 ↦ hτ_ne (Units.ext h1))
    apply PadicInt.one_le_valuation_of_dvd hτ0
    rw [← PadicInt.toZMod_eq_zero_iff_dvd, map_sub, map_one,
      charPow_apply, zpow_two, Units.val_mul, map_mul]
    have hunit : IsUnit (PadicInt.toZMod (χ τ : ℤ_[3])) :=
      (χ τ).isUnit.map PadicInt.toZMod.toMonoidHom
    have hsq1 : ∀ a : ZMod 3, a ≠ 0 → a * a - 1 = 0 := by decide +revert
    exact hsq1 _ hunit.ne_zero
  exact le_antisymm hle1 hge1

/-- At $p = 3$, $w_2^{(3)}(\mathbb{Q}) = \lvert H^0_{\mathrm{cont}}(G_{\mathbb{Q}},
(\mathbb{Q}_3/\mathbb{Z}_3)(2))\rvert = 3$. -/
theorem rat_coatesLichtenbaumOrder_two_three :
    coatesLichtenbaumOrder (continuousLocalCyclotomicCharacter 3 ℚ) 2 = 3 := by
  rw [coatesLichtenbaumOrder_eq_pow _ 2 (rat_charPow_two_ne_one 3),
    rat_twistValuationExponent_two_three, pow_one]

/-- At $p = 3$ and every $n \ge 1$, $\lvert H^0_{\mathrm{cont}}(G_{\mathbb{Q}},
(\mathbb{Z}/3^n\mathbb{Z})(2))\rvert = 3$. -/
theorem natCard_rat_h0_modPow_two_three {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (continuousCohomology 0 (ofDiscreteModule ℤ (Field.absoluteGaloisGroup ℚ)
      (ModPowTateTwist (continuousLocalCyclotomicCharacter 3 ℚ) 2 n))) = 3 := by
  rw [natCard_h0_modPow_eq_pow_min _ 2 (rat_charPow_two_ne_one 3) n,
    rat_twistValuationExponent_two_three, min_eq_right hn, pow_one]

private theorem rat_twistValuationExponent_two_two :
    twistValuationExponent (continuousLocalCyclotomicCharacter 2 ℚ) 2 = 3 := by
  let χ := continuousLocalCyclotomicCharacter 2 ℚ
  have hcop3 : (2 : ℕ).Coprime 3 := by decide
  let u : ℤ_[2]ˣ := (PadicInt.isUnit_natCast_of_coprime (p := 2) hcop3).unit
  obtain ⟨σ, hσ⟩ := surjective_localCyclotomicCharacter_rat 2 u
  have hdiff : ((charPow χ 2 σ : ℤ_[2]ˣ) : ℤ_[2]) - 1 = ((2 : ℕ) : ℤ_[2]) ^ 3 := by
    rw [charPow_apply, continuousLocalCyclotomicCharacter_apply, hσ, zpow_two,
      Units.val_mul, IsUnit.unit_spec]
    norm_num
  have hval8 : (((charPow χ 2 σ : ℤ_[2]ˣ) : ℤ_[2]) - 1).valuation = 3 := by
    rw [hdiff, PadicInt.valuation_pow, PadicInt.valuation_p, mul_one]
  have hσ_ne : charPow χ 2 σ ≠ 1 := fun h1 ↦ by
    have hv := congrArg (fun x : ℤ_[2]ˣ ↦ (x : ℤ_[2]) - 1) h1
    rw [hdiff, Units.val_one, sub_self] at hv
    exact (pow_ne_zero 3 (Nat.cast_ne_zero.mpr (by decide : (2 : ℕ) ≠ 0))) hv
  have hle3 : twistValuationExponent χ 2 ≤ 3 :=
    csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ ⟨σ, hσ_ne, hval8⟩
  have hge3 : 3 ≤ twistValuationExponent χ 2 := by
    refine le_csInf ⟨3, σ, hσ_ne, hval8⟩ ?_
    rintro k ⟨τ, hτ_ne, rfl⟩
    have hτ0 : ((charPow χ 2 τ : ℤ_[2]ˣ) : ℤ_[2]) - 1 ≠ 0 :=
      sub_ne_zero.mpr (fun h1 ↦ hτ_ne (Units.ext h1))
    have hdvd8 : (2 : ℤ_[2]) ^ 3 ∣ ((charPow χ 2 τ : ℤ_[2]ˣ) : ℤ_[2]) - 1 := by
      have h8 := PadicInt.eight_dvd_sq_sub_one_of_isUnit (χ τ).isUnit
      rw [charPow_apply, zpow_two, Units.val_mul, ← sq]
      simpa only [(by norm_num : (2 : ℤ_[2]) ^ 3 = 8)] using h8
    exact (PadicInt.mem_span_pow_iff_le_valuation _ hτ0 3).mp
      (Ideal.mem_span_singleton.mpr hdvd8)
  exact le_antisymm hle3 hge3

/-- At $p = 2$, $w_2^{(2)}(\mathbb{Q}) = \lvert H^0_{\mathrm{cont}}(G_{\mathbb{Q}},
(\mathbb{Q}_2/\mathbb{Z}_2)(2))\rvert = 8$. -/
theorem rat_coatesLichtenbaumOrder_two_two :
    coatesLichtenbaumOrder (continuousLocalCyclotomicCharacter 2 ℚ) 2 = 8 := by
  rw [coatesLichtenbaumOrder_eq_pow _ 2 (rat_charPow_two_ne_one 2),
    rat_twistValuationExponent_two_two]
  rfl

/-- At $p = 2$, $\lvert H^0_{\mathrm{cont}}(G_{\mathbb{Q}}, (\mathbb{Z}/2^n\mathbb{Z})(2))\rvert =
2^{\min(n, 3)}$ for every $n \in \mathbb{N}$. -/
theorem natCard_rat_h0_modPow_two_two (n : ℕ) :
    Nat.card (continuousCohomology 0 (ofDiscreteModule ℤ (Field.absoluteGaloisGroup ℚ)
      (ModPowTateTwist (continuousLocalCyclotomicCharacter 2 ℚ) 2 n))) = 2 ^ min n 3 := by
  rw [natCard_h0_modPow_eq_pow_min _ 2 (rat_charPow_two_ne_one 2) n,
    rat_twistValuationExponent_two_two]

/-- Coates–Lichtenbaum product $w_2^{(2)}(\mathbb{Q}) \cdot w_2^{(3)}(\mathbb{Q}) = 8 \cdot 3 = 24$
(with $w_2^{(p)}(\mathbb{Q}) = 1$ for all $p \ge 5$). -/
theorem rat_coatesLichtenbaum_product_twenty_four :
    coatesLichtenbaumOrder (continuousLocalCyclotomicCharacter 2 ℚ) 2 *
      coatesLichtenbaumOrder (continuousLocalCyclotomicCharacter 3 ℚ) 2 = 24 := by
  rw [rat_coatesLichtenbaumOrder_two_two, rat_coatesLichtenbaumOrder_two_three]

/-- Sharpness at $r = 0$: the $G$-invariants $\mathbb{Z}_p(\chi^0)^G = \mathbb{Z}_p(\chi^0)$ are
infinite for every topological group $G$ and continuous character $\chi$. -/
theorem infinite_invariants_padic_zero {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[p]ˣ) :
    Infinite (fixedAddSubgroup G (PadicTateLine χ 0)) := by
  refine Infinite.of_injective
    (fun n : ℕ ↦ (⟨⟨(n : ℤ_[p])⟩, by
      rw [mem_fixedAddSubgroup]
      intro g
      simp [PadicTateLine.smul_def]⟩ :
      fixedAddSubgroup G (PadicTateLine χ 0))) ?_
  intro m n hmn
  exact Nat.cast_injective (R := ℤ_[p]) (congrArg (fun x ↦ x.1.val) hmn)

/-- Sharpness at $r = 0$: $H^0_{\mathrm{cont}}(G, \mathbb{Z}_p(\chi^0))$ is infinite. -/
theorem infinite_h0_padic_zero {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[p]ˣ) :
    Infinite (continuousCohomology.{0, u, u} 0 (padicTopRep χ 0)) := by
  let z := (ContinuousCohomology.zeroIso.{0, u, u} (padicTopRep χ 0)).toContinuousLinearEquiv
  refine Infinite.of_injective
    (fun n : ℕ ↦ z.symm ⟨⟨(n : ℤ_[p])⟩, fun g ↦ PadicTateLine.ext (by
      change ((charPow χ 0 g : ℤ_[p]ˣ) : ℤ_[p]) * (n : ℤ_[p]) = (n : ℤ_[p])
      simp)⟩) ?_
  intro m n hmn
  have hval := congrArg (fun x : (padicTopRep χ 0).ρ.invariants ↦ x.1.val) (z.symm.injective hmn)
  exact Nat.cast_injective (R := ℤ_[p]) hval

/-- Sharpness at $r = 0$: the $G$-invariants
$(\mathbb{Q}_p/\mathbb{Z}_p)(\chi^0)^G = (\mathbb{Q}_p/\mathbb{Z}_p)(\chi^0)$ are infinite. -/
theorem infinite_invariants_divisible_zero {p : ℕ} [hp : Fact p.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[p]ˣ) :
    Infinite (fixedAddSubgroup G (DivisibleTateTwist χ 0)) := by
  refine Infinite.of_injective
    (fun n : ℕ ↦ (⟨torsionIncl χ 0 (n + 1) ⟨1⟩, by
      rw [mem_fixedAddSubgroup]
      intro g
      simp [DivisibleTateTwist.smul_def]⟩ :
      fixedAddSubgroup G (DivisibleTateTwist χ 0))) ?_
  intro m n hmn
  by_contra hne
  wlog hlt : m < n generalizing m n
  · exact this hmn.symm (Ne.symm hne) (Nat.lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have heq : torsionIncl χ 0 (m + 1) ⟨1⟩ = torsionIncl χ 0 (n + 1) ⟨1⟩ :=
    congrArg Subtype.val hmn
  have hkill : p ^ (m + 1) • torsionIncl χ 0 (n + 1) ⟨1⟩ = 0 := by
    rw [← heq, ← map_nsmul, ModPowTateTwist.pow_nsmul_eq_zero, map_zero]
  have hzero : p ^ (m + 1) • (⟨1⟩ : ModPowTateTwist χ 0 (n + 1)) = 0 :=
    torsionIncl_injective χ 0 (n + 1) (by rw [map_nsmul, map_zero, hkill])
  have hmod : ((p ^ (m + 1) : ℕ) : ZMod (p ^ (n + 1))) = 0 := by
    have := congrArg ModPowTateTwist.val hzero
    simpa [ModPowTateTwist.val_nsmul] using this
  have hdvd : p ^ (n + 1) ∣ p ^ (m + 1) := (ZMod.natCast_eq_zero_iff _ _).mp hmod
  have hle : n + 1 ≤ m + 1 :=
    (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp hdvd
  omega

/-- Sharpness at $r = 0$: $H^0_{\mathrm{cont}}(G, (\mathbb{Q}_p/\mathbb{Z}_p)(\chi^0))$ is
infinite. -/
theorem infinite_h0_divisible_zero {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[p]ˣ) :
    Infinite (continuousCohomology 0 (ofDiscreteModule ℤ G (DivisibleTateTwist χ 0))) := by
  have := infinite_invariants_divisible_zero (G := G) χ
  exact Infinite.of_injective _
    (h0DiscreteEquivFixedPoints G (DivisibleTateTwist χ 0)).symm.injective

end RationalAndSharpness

end PaperLib.Iwasawa.TateTwistTower
