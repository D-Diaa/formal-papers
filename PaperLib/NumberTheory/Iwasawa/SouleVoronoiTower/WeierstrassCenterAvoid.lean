/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.DistinguishedQuotientOrder.UltrametricRootProduct
public import PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.TateShafarevichEnlarge
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.CoatesLichtenbaumTorsion
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.ProcyclicDescent
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Basic

import PaperLib.NumberTheory.Iwasawa.DistinguishedQuotientOrder.ElementaryBlockOrder
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.NumberTheory.Multiplicity
import TauCeti.Algebra.Module.Torsion.EulerQuotient
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.NumberField.LocalGlobal.Completion
import TauCeti.NumberTheory.Padics.ExpLog
import TauCeti.RepresentationTheory.Homological.ContCohomology.Conjugation.Basic
import TauCeti.RingTheory.PowerSeries.Weierstrass.Norm
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Coprime Base Change, $\mathrm{cd}_p(\mathbb{Z}_p) = 1$, and Weierstrass Center Isolation

Following C. Soulé (*Invent. Math.* **55** (1979), 251–295, §§II.2–III.1) and K. Iwasawa
(*Ann. of Math.* (2) **98** (1973), 246–326), this module establishes coprime Galois base change
for locally trivial Shafarevich–Tate groups ($j \ne 0$), procyclic $\mathrm{cd}_p(\mathbb{Z}_p) = 1$
restriction on divisible negative Tate twists, and $p$-adic logarithm / Weierstrass root isolation
with uniform linear exponent bounds $\lambda n + C_p \varrho + C_p$ on $\mu = 0$ Iwasawa modules,
instantiated unconditionally at ranks $2$ and $3$. Paired 1-to-1
(`\label{sec:svt-wca-main}`).
-/

public noncomputable section

open Function IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IntermediateField IsLocalRing
open NumberField Polynomial Submodule
open TauCeti TauCeti.ContCohomology Iwasawa
open PaperLib.NumberTheory.Iwasawa PaperLib.NumberTheory.Iwasawa.CyclotomicTwist
open PaperLib.Iwasawa.CoatesLichtenbaumTorsion PaperLib.Iwasawa.ProcyclicBase
open PaperLib.Iwasawa.ProcyclicDescent PaperLib.Iwasawa.UltrametricRootProduct
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.TateShafarevichEnlarge
open scoped AdicCompletionExtension NumberField
  PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.TateShafarevichEnlarge Pointwise Polynomial
  PowerSeries Topology

namespace PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.WeierstrassCenterAvoid

attribute [local instance]
  DivisibleTateTwist.instAddCommGroup DivisibleTateTwist.instTopologicalSpace
  DivisibleTateTwist.instDiscreteTopology DivisibleTateTwist.instIsTopologicalAddGroup
  DivisibleTateTwist.instSMulG DivisibleTateTwist.instDistribMulActionG
  DivisibleTateTwist.instContinuousSMulG
  instRingHomInvPairTwist instRingHomInvPairTwistInv

universe u

/-! ### 1. Coprime Galois Base Change on $\mathrm{Sha}^1$ ($j \ne 0$) and Prime-to-$p$ Extensions
-/

section CoprimeBaseChange

private theorem kill_coprime_nsmul_divisibleH1 {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type u} [Group G] [TopologicalSpace G]
    {χ : G →ₜ* ℤ_[ℓ]ˣ} {j : ℤ} {d : ℕ} (hcop : d.Coprime ℓ)
    {x : H1 G (DivisiblePadicTateTwist χ j)} (hdx : d • x = 0) : x = 0 := by
  have hu : IsUnit ((d : ℕ) : ℤ_[ℓ]) := PadicInt.isUnit_natCast_of_coprime hcop.symm
  induction x using QuotientAddGroup.induction_on with
  | H c =>
    rw [← QuotientAddGroup.mk_nsmul, H1pi_eq_zero_iff, mem_B1_iff] at hdx
    obtain ⟨m₀, hm₀⟩ := hdx
    rw [H1pi_eq_zero_iff, mem_B1_iff]
    refine ⟨⟨((hu.unit⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m₀.val⟩, fun g ↦ DivisiblePadicTateTwist.ext ?_⟩
    have hg := congrArg (fun z : DivisiblePadicTateTwist χ j ↦
      ((hu.unit⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • z.val) (hm₀ g)
    change ((χ g ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • (((hu.unit⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m₀.val) -
      ((hu.unit⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m₀.val = (c.1 g).val
    change ((hu.unit⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • (((χ g ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m₀.val - m₀.val) =
      ((hu.unit⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • (d • (c.1 g).val) at hg
    have hmul1 : ((hu.unit⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * (d : ℤ_[ℓ]) = 1 := IsUnit.val_inv_mul hu
    rw [smul_sub, smul_comm ((hu.unit⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ((χ g ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]),
      ← Nat.cast_smul_eq_nsmul ℤ_[ℓ], smul_smul ((hu.unit⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) (d : ℤ_[ℓ]),
      hmul1, one_smul] at hg
    exact hg

/-- **Coprime-index restriction injectivity on divisible Tate twists**
(`\label{thm:svt-wca-base-change}`): if $U \le G$ is open of index coprime to $\ell$, then
$\mathrm{res}^1 : H^1(G, \mathbb{Q}_\ell / \mathbb{Z}_\ell(j)) \to
H^1(U, \mathbb{Q}_\ell / \mathbb{Z}_\ell(j))$ is injective. -/
theorem injective_res1_coprime {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (j : ℤ) (U : Subgroup G) [U.FiniteIndex]
    (hU : IsOpen (U : Set G)) (hcop : U.index.Coprime ℓ) :
    Injective (explicitRes1 G (DivisiblePadicTateTwist χ j) U) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hcor : U.index • x = 0 := by
    rw [← explicitCor1_comp_res1 G (DivisiblePadicTateTwist χ j) U hU x, hx, map_zero]
  exact kill_coprime_nsmul_divisibleH1 hcop hcor

/-- At `S = Set.univ`, `ramifiedMaxField F Set.univ` is the entire algebraic closure `⊤`
(`\label{def:svt-wca-base-subgroup}`). -/
theorem ramifiedMaxField_univ (F : Type u) [Field F] [NumberField F] :
    ramifiedMaxField F (Set.univ : Set (HeightOneSpectrum (𝓞 F))) = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ by
    let F₀ : IntermediateField F (AlgebraicClosure F) := IntermediateField.adjoin F {x}
    have _ : FiniteDimensional F F₀ :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
    let K₀ : IntermediateField F (AlgebraicClosure F) := normalClosure F F₀ (AlgebraicClosure F)
    have _ : FiniteDimensional F K₀ := normalClosure.is_finiteDimensional F F₀ _
    have _ : IsGalois F K₀ := IsGalois.normalClosure F F₀ _
    exact le_sSup (mem_ramifiedGenSet_iff.mpr
        ⟨inferInstance, inferInstance, fun _ hv ↦ False.elim (hv trivial)⟩)
      (IntermediateField.le_normalClosure F₀ (IntermediateField.mem_adjoin_simple_self F x))

/-- Functorial degree-one map on `DivisiblePadicTateTwist` along a character-compatible continuous
homomorphism $\varphi : H \to_{t*} G$ (`\label{def:svt-wca-base-subgroup}`). -/
@[expose]
def divisibleResHom {ℓ : ℕ} [Fact ℓ.Prime]
    {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (χG : G →ₜ* ℤ_[ℓ]ˣ) (χH : H →ₜ* ℤ_[ℓ]ˣ) (j : ℤ) (φ : H →ₜ* G)
    (hφ : ∀ h : H, χG (φ h) = χH h) :
    H1 G (DivisiblePadicTateTwist χG j) →+ H1 H (DivisiblePadicTateTwist χH j) :=
  explicitMap1 G (DivisiblePadicTateTwist χG j) H (DivisiblePadicTateTwist χH j) φ
    { toFun := fun m ↦ ⟨m.val⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    continuous_of_discreteTopology
    fun h m ↦ DivisiblePadicTateTwist.ext <| by
      change ((χG (φ h) ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val = ((χH h ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val
      rw [hφ h]

/-- Functorial composition law for `divisibleResHom` (`\label{def:svt-wca-base-subgroup}`). -/
theorem divisibleResHom_comp {ℓ : ℕ} [Fact ℓ.Prime]
    {G₁ G₂ G₃ : Type*} [Group G₁] [TopologicalSpace G₁]
    [Group G₂] [TopologicalSpace G₂] [Group G₃] [TopologicalSpace G₃]
    (χ₁ : G₁ →ₜ* ℤ_[ℓ]ˣ) (χ₂ : G₂ →ₜ* ℤ_[ℓ]ˣ) (χ₃ : G₃ →ₜ* ℤ_[ℓ]ˣ) (j : ℤ)
    (φ₁₂ : G₂ →ₜ* G₁) (h₁₂ : ∀ g : G₂, χ₁ (φ₁₂ g) = χ₂ g)
    (φ₂₃ : G₃ →ₜ* G₂) (h₂₃ : ∀ h : G₃, χ₂ (φ₂₃ h) = χ₃ h)
    (x : H1 G₁ (DivisiblePadicTateTwist χ₁ j)) :
    divisibleResHom χ₂ χ₃ j φ₂₃ h₂₃ (divisibleResHom χ₁ χ₂ j φ₁₂ h₁₂ x) =
      divisibleResHom χ₁ χ₃ j (φ₁₂.comp φ₂₃) (fun h ↦ (h₁₂ (φ₂₃ h)).trans (h₂₃ h)) x := by
  induction x using QuotientAddGroup.induction_on with
  | H c =>
    dsimp only [divisibleResHom]
    rw [explicitMap1_mk, explicitMap1_mk, explicitMap1_mk]
    refine congrArg (fun z : Z1 G₃ (DivisiblePadicTateTwist χ₃ j) ↦
      (z : H1 G₃ (DivisiblePadicTateTwist χ₃ j))) (Subtype.ext (funext fun h ↦ ?_))
    ext1
    rw [cocyclesMap1_apply, cocyclesMap1_apply, cocyclesMap1_apply]
    rfl

private theorem injective_divisibleResHom_of_surjective {ℓ : ℕ} [Fact ℓ.Prime]
    {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (χG : G →ₜ* ℤ_[ℓ]ˣ) (χH : H →ₜ* ℤ_[ℓ]ˣ) (j : ℤ) (φ : H →ₜ* G)
    (hsurj : Surjective φ) (hφ : ∀ h : H, χG (φ h) = χH h) :
    Injective (divisibleResHom χG χH j φ hφ) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  induction y using QuotientAddGroup.induction_on with
  | H cy =>
    dsimp only [divisibleResHom] at hy
    rw [explicitMap1_mk, H1pi_eq_zero_iff, mem_B1_iff] at hy
    obtain ⟨m, hm⟩ := hy
    rw [H1pi_eq_zero_iff, mem_B1_iff]
    refine ⟨⟨m.val⟩, fun g ↦ ?_⟩
    obtain ⟨h, rfl⟩ := hsurj g
    have hmh := congrArg DivisiblePadicTateTwist.val (hm h)
    rw [cocyclesMap1_apply] at hmh
    change ((χH h ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val - m.val = (cy.1 (φ h)).val at hmh
    apply DivisiblePadicTateTwist.ext
    change ((χG (φ h) ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val - m.val = (cy.1 (φ h)).val
    rwa [hφ h]

private theorem bijective_divisibleResHom_of_equiv {ℓ : ℕ} [Fact ℓ.Prime]
    {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (χG : G →ₜ* ℤ_[ℓ]ˣ) (χH : H →ₜ* ℤ_[ℓ]ˣ) (j : ℤ) (e : H ≃ₜ* G)
    (he : ∀ h : H, χG ((e : H →ₜ* G) h) = χH h) :
    Bijective (divisibleResHom χG χH j (e : H →ₜ* G) he) := by
  refine ⟨injective_divisibleResHom_of_surjective χG χH j (e : H →ₜ* G) e.surjective he, fun y ↦ ?_⟩
  have hsymm : ∀ g : G, χH ((e.symm : G →ₜ* H) g) = χG g := fun g ↦
    (he (e.symm g)).symm.trans (congrArg χG (e.apply_symm_apply g))
  refine ⟨divisibleResHom χH χG j (e.symm : G →ₜ* H) hsymm y, ?_⟩
  rw [divisibleResHom_comp]
  induction y using QuotientAddGroup.induction_on with
  | H c =>
    dsimp only [divisibleResHom]
    rw [explicitMap1_mk]
    refine congrArg (fun z : Z1 H (DivisiblePadicTateTwist χH j) ↦
      (z : H1 H (DivisiblePadicTateTwist χH j))) (Subtype.ext (funext fun h ↦ ?_))
    ext1
    rw [cocyclesMap1_apply]
    exact congrArg (fun x ↦ (c.1 x).val) (e.symm_apply_apply h)

/-- Naturality of `continuousLocalCyclotomicCharacter` along `Field.absoluteGaloisGroup.map`
(`\label{def:svt-wca-base-subgroup}`). -/
theorem absCyclotomicChar_map (ℓ : ℕ) [Fact ℓ.Prime] {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (g : Field.absoluteGaloisGroup L) :
    continuousLocalCyclotomicCharacter ℓ K (Field.absoluteGaloisGroup.map f g) =
      continuousLocalCyclotomicCharacter ℓ L g := by
  rw [continuousLocalCyclotomicCharacter_apply, localCyclotomicCharacter_map,
    continuousLocalCyclotomicCharacter_apply]

/-- Global locally trivial Shafarevich–Tate subgroup of
$H^1(G_F, \mathbb{Q}_\ell / \mathbb{Z}_\ell(j))$ vanishing at all primes of $\mathcal{O}_F$
(`\label{def:svt-wca-base-subgroup}`). -/
@[expose]
def absTateShafarevich (ℓ : ℕ) [Fact ℓ.Prime] (F : Type u) [Field F] [NumberField F] (j : ℤ) :
    AddSubgroup (H1 (Field.absoluteGaloisGroup F)
      (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ F) j)) :=
  ⨅ v : HeightOneSpectrum (𝓞 F),
    (divisibleResHom (continuousLocalCyclotomicCharacter ℓ F)
      (continuousLocalCyclotomicCharacter ℓ (v.adicCompletion F)) j
      (Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)))
      (absCyclotomicChar_map ℓ (algebraMap F (v.adicCompletion F)))).ker

/-- Membership characterization for `absTateShafarevich` (`\label{def:svt-wca-base-subgroup}`). -/
theorem mem_absTateShafarevich_iff (ℓ : ℕ) [Fact ℓ.Prime] {F : Type u} [Field F] [NumberField F]
    {j : ℤ} {x : H1 (Field.absoluteGaloisGroup F)
      (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ F) j)} :
    x ∈ absTateShafarevich ℓ F j ↔
      ∀ v : HeightOneSpectrum (𝓞 F),
        divisibleResHom (continuousLocalCyclotomicCharacter ℓ F)
          (continuousLocalCyclotomicCharacter ℓ (v.adicCompletion F)) j
          (Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)))
          (absCyclotomicChar_map ℓ (algebraMap F (v.adicCompletion F))) x = 0 :=
  AddSubgroup.mem_iInf

/-- Nonemptiness of the global-to-absolute Shafarevich--Tate isomorphism at `Set.univ`
(`\label{thm:svt-wca-base-change}`). -/
theorem nonempty_ramifiedUniv_abs (ℓ : ℕ) [Fact ℓ.Prime] (F : Type u) [Field F]
    [NumberField F] (j : ℤ) :
    Nonempty (ramifiedShaGroup ℓ F Set.univ (Set.subset_univ _) j ≃+
      absTateShafarevich ℓ F j) := by
  let hU : primesAboveSet F ℓ ⊆ Set.univ := Set.subset_univ _
  let χU := ramifiedCycChar ℓ F Set.univ hU
  let χA := continuousLocalCyclotomicCharacter ℓ F
  have hmk_char : ∀ σ, χU (ramifiedMk F Set.univ σ) = χA σ := fun σ ↦ by
    rw [ramifiedMk_apply, ramifiedCycChar_mk, continuousLocalCyclotomicCharacter_apply]
  let infl := divisibleResHom χU χA j (ramifiedMk F Set.univ) hmk_char
  have hmk_bij : Bijective (ramifiedMk F Set.univ) :=
    ⟨(injective_iff_map_eq_one _).mpr fun σ hσ ↦ AlgEquiv.ext fun z ↦
      let hz : z ∈ ramifiedMaxField F Set.univ := (ramifiedMaxField_univ F).symm ▸ trivial
      (AlgEquiv.restrictNormal_commutes (σ : Gal(AlgebraicClosure F/F))
        (ramifiedMaxField F Set.univ) ⟨z, hz⟩).symm.trans
          (congrArg Subtype.val (AlgEquiv.congr_fun hσ ⟨z, hz⟩)),
      surjective_ramifiedMk F Set.univ⟩
  have _ : CompactSpace (Field.absoluteGaloisGroup F) :=
    inferInstanceAs (CompactSpace Gal(AlgebraicClosure F/F))
  have _ : T2Space Gal(↥(ramifiedMaxField F Set.univ)/F) := krullTopology_t2
  let mEq := MulEquiv.ofBijective (ramifiedMk F Set.univ).toMonoidHom hmk_bij
  let hcont_mk := (ramifiedMk F Set.univ).continuous
  let mkEquiv : Field.absoluteGaloisGroup F ≃ₜ* Gal(↥(ramifiedMaxField F Set.univ)/F) :=
    { toMulEquiv := mEq
      continuous_toFun := hcont_mk
      continuous_invFun := hcont_mk.continuous_symm_of_equiv_compact_to_t2 (f := mEq.toEquiv) }
  have hbij_infl : Bijective infl :=
    bijective_divisibleResHom_of_equiv χU χA j mkEquiv hmk_char
  have hloc_eq : ∀ (v : HeightOneSpectrum (𝓞 F))
      (x : H1 Gal(↥(ramifiedMaxField F Set.univ)/F) (DivisiblePadicTateTwist χU j)),
      divisibleResHom χA (continuousLocalCyclotomicCharacter ℓ (v.adicCompletion F)) j
        (Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)))
        (absCyclotomicChar_map ℓ (algebraMap F (v.adicCompletion F))) (infl x) =
      ramifiedLocalRes χU (ramifiedCycChar_mk ℓ F Set.univ hU) j v x :=
    fun v x ↦ divisibleResHom_comp χU χA _ j (ramifiedMk F Set.univ) hmk_char _ _ x
  have hmem : ∀ x ∈ ramifiedShaGroup ℓ F Set.univ hU j, infl x ∈ absTateShafarevich ℓ F j :=
    fun x hx ↦ (mem_absTateShafarevich_iff ℓ).mpr fun v ↦ by
      rw [hloc_eq v x]
      exact (mem_ramifiedShaGroup_iff ℓ hU).mp hx ⟨v, trivial⟩
  have hsurj : ∀ y ∈ absTateShafarevich ℓ F j,
      ∃ x ∈ ramifiedShaGroup ℓ F Set.univ hU j, infl x = y := fun y hy ↦ by
    obtain ⟨x, rfl⟩ := hbij_infl.2 y
    refine ⟨x, (mem_ramifiedShaGroup_iff ℓ hU).mpr fun ⟨v, _⟩ ↦ ?_, rfl⟩
    rw [← hloc_eq v x]
    exact (mem_absTateShafarevich_iff ℓ).mp hy v
  exact ⟨{ Equiv.ofBijective (fun x ↦ ⟨infl x.1, hmem x.1 x.2⟩)
      ⟨fun _ _ h ↦ Subtype.ext (hbij_infl.1 (congrArg Subtype.val h)),
        fun y ↦ let ⟨x, hx, hxy⟩ := hsurj y.1 y.2
          ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩ with
    map_add' := fun a b ↦ Subtype.ext (infl.map_add a.1 b.1) }⟩

/-- Canonical additive isomorphism identifying `ramifiedShaGroup ℓ F S hSℓ j` ($j \ne 0$)
with `absTateShafarevich ℓ F j` (`\label{thm:svt-wca-base-change}`). -/
def ramifiedAbsEquiv (ℓ : ℕ) [Fact ℓ.Prime] {F : Type u} [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hSℓ : primesAboveSet F ℓ ⊆ S) {j : ℤ} (hj : j ≠ 0) :
    ramifiedShaGroup ℓ F S hSℓ j ≃+ absTateShafarevich ℓ F j :=
  (ramifiedEnlargeEquiv ℓ F hSℓ (Set.subset_univ S) hj).trans
    (Classical.choice (nonempty_ramifiedUniv_abs ℓ F j))

/-- Finiteness, cardinality, and zero-preservation between `ramifiedShaGroup` and
`absTateShafarevich` for $j \ne 0$ (`\label{thm:svt-wca-base-change}`). -/
theorem finite_natCard_ramified_abs (ℓ : ℕ) [Fact ℓ.Prime] {F : Type u} [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hSℓ : primesAboveSet F ℓ ⊆ S) {j : ℤ} (hj : j ≠ 0) :
    (Finite (ramifiedShaGroup ℓ F S hSℓ j) ↔ Finite (absTateShafarevich ℓ F j)) ∧
      Nat.card (ramifiedShaGroup ℓ F S hSℓ j) = Nat.card (absTateShafarevich ℓ F j) ∧
      ramifiedAbsEquiv ℓ S hSℓ hj 0 = 0 :=
  ⟨(ramifiedAbsEquiv ℓ S hSℓ hj).toEquiv.finite_iff,
    Nat.card_congr (ramifiedAbsEquiv ℓ S hSℓ hj).toEquiv,
    (ramifiedAbsEquiv ℓ S hSℓ hj).map_zero⟩

private theorem exists_algLift_ringMap {K L : Type*} [Field K] [Field L] (f : K →+* L) :
    ∃ g : AlgebraicClosure K →+* AlgebraicClosure L,
      g.comp (algebraMap K (AlgebraicClosure K)) = (algebraMap L (AlgebraicClosure L)).comp f ∧
      ∀ (σ : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K),
        DFunLike.coe (F := Gal(AlgebraicClosure L/L)) σ (g x) =
          g (DFunLike.coe (F := Gal(AlgebraicClosure K/K))
            (Field.absoluteGaloisGroup.map f σ) x) := by
  let _ : Algebra K L := f.toAlgebra
  let g : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := g.toAlgebra
  have _ : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (g.commutes x).symm
  exact ⟨g.toRingHom, RingHom.ext g.commutes, fun σ x ↦
    (((σ : Gal(AlgebraicClosure L/L)).restrictScalarsHom K).restrictNormal_commutes
      (AlgebraicClosure K) x).symm⟩

private theorem exists_algEquiv_map {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] :
    ∃ e : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure E,
      ∀ (σ : Field.absoluteGaloisGroup E) (x : AlgebraicClosure F),
        DFunLike.coe (F := Gal(AlgebraicClosure E/E)) σ (e x) =
          e (DFunLike.coe (F := Gal(AlgebraicClosure F/F))
            (Field.absoluteGaloisGroup.map (algebraMap F E) σ) x) := by
  obtain ⟨gRing, hg_comm, hg_gal⟩ := exists_algLift_ringMap (algebraMap F E)
  let gAlg : AlgebraicClosure F →ₐ[F] AlgebraicClosure E :=
    { gRing with
      commutes' := fun c ↦ (RingHom.congr_fun hg_comm c).trans
        (IsScalarTower.algebraMap_apply F E (AlgebraicClosure E) c).symm }
  let _ : Algebra (AlgebraicClosure F) (AlgebraicClosure E) := gAlg.toRingHom.toAlgebra
  have _ : IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure E) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (gAlg.commutes c).symm
  have _ : Algebra.IsIntegral F E := Algebra.IsIntegral.of_finite F E
  have _ : Algebra.IsIntegral F (AlgebraicClosure E) := Algebra.IsIntegral.trans E
  have _ : Algebra.IsIntegral (AlgebraicClosure F) (AlgebraicClosure E) :=
    Algebra.IsIntegral.tower_top F
  exact ⟨AlgEquiv.ofBijective gAlg IsAlgClosed.algebraMap_bijective_of_isIntegral, hg_gal⟩

private theorem divisibleResHom_eq_zero_of_conj {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type u} [Group G] [TopologicalSpace G]
    {H : Type*} [Group H] [TopologicalSpace H]
    (χG : G →ₜ* ℤ_[ℓ]ˣ) (χH : H →ₜ* ℤ_[ℓ]ˣ) (j : ℤ)
    (φ ψ : H →ₜ* G)
    (hφ : ∀ h : H, χG (φ h) = χH h) (hψ : ∀ h : H, χG (ψ h) = χH h)
    (g₀ : G) (hconj : ∀ h : H, ψ h = g₀⁻¹ * φ h * g₀)
    {x : H1 G (DivisiblePadicTateTwist χG j)}
    (hx : divisibleResHom χG χH j φ hφ x = 0) :
    divisibleResHom χG χH j ψ hψ x = 0 := by
  let f : DivisiblePadicTateTwist χG j →+ DivisiblePadicTateTwist χH j :=
    { toFun := fun m ↦ ⟨m.val⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let q : DivisiblePadicTateTwist χG j →+ DivisiblePadicTateTwist χH j :=
    { toFun := fun m ↦ f (g₀ • m)
      map_zero' := by rw [smul_zero, map_zero]
      map_add' := fun a b ↦ by rw [smul_add, map_add] }
  have hq_equiv : ∀ (h : H) (m : DivisiblePadicTateTwist χG j), q (ψ h • m) = h • q m :=
    fun h m ↦ DivisiblePadicTateTwist.ext <| by
      change ((χG g₀ ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • (((χG (ψ h) ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val) =
        ((χH h ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • (((χG g₀ ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val)
      rw [hψ h, ← mul_smul, mul_comm, mul_smul]
  have hconj_eq := explicitMap1_eq_of_conj G (DivisiblePadicTateTwist χG j)
    H (DivisiblePadicTateTwist χH j) φ ψ f q continuous_of_discreteTopology
    (fun h m ↦ DivisiblePadicTateTwist.ext <| by
      change ((χG (φ h) ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val = ((χH h ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val
      rw [hφ h])
    g₀ hconj (fun _ ↦ rfl)
  have hq_zero : explicitMap1 G _ H _ ψ q continuous_of_discreteTopology hq_equiv x = 0 :=
    hconj_eq ▸ hx
  let u : ℤ_[ℓ]ˣ := χG g₀ ^ j
  induction x using QuotientAddGroup.induction_on with
  | H c =>
    rw [explicitMap1_mk, H1pi_eq_zero_iff, mem_B1_iff] at hq_zero
    obtain ⟨m₀, hm₀⟩ := hq_zero
    dsimp only [divisibleResHom]
    rw [explicitMap1_mk, H1pi_eq_zero_iff, mem_B1_iff]
    refine ⟨⟨((u⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m₀.val⟩, fun h ↦ DivisiblePadicTateTwist.ext ?_⟩
    have hh := congrArg (fun z : DivisiblePadicTateTwist χH j ↦ ((u⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • z.val)
      (hm₀ h)
    rw [cocyclesMap1_apply] at hh ⊢
    change ((χH h ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • (((u⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m₀.val) -
      ((u⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m₀.val = (c.1 (ψ h)).val
    change ((u⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • (((χH h ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m₀.val - m₀.val) =
      ((u⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • ((u : ℤ_[ℓ]) • (c.1 (ψ h)).val) at hh
    have hmul1 : ((u⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * (u : ℤ_[ℓ]) = 1 := Units.inv_mul u
    rw [smul_sub, smul_comm ((u⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ((χH h ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]),
      smul_smul ((u⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) (u : ℤ_[ℓ]), hmul1, one_smul] at hh
    exact hh

private theorem exists_comp_algLift {K L M : Type*} [Field K] [Field L] [Field M]
    [Algebra K M] (fKL : K →+* L) (fLM : L →+* M) (hcomp : ∀ c : K, fLM (fKL c) = algebraMap K M c)
    [Algebra K (AlgebraicClosure M)]
    (hAlgM : ∀ c : K, algebraMap K (AlgebraicClosure M) c =
      algebraMap M (AlgebraicClosure M) (algebraMap K M c)) :
    ∃ α : AlgebraicClosure K →ₐ[K] AlgebraicClosure M,
      ∀ (h : Field.absoluteGaloisGroup M) (u : AlgebraicClosure K),
        α (DFunLike.coe (F := Gal(AlgebraicClosure K/K))
          ((Field.absoluteGaloisGroup.map fKL).comp (Field.absoluteGaloisGroup.map fLM) h) u) =
        DFunLike.coe (F := Gal(AlgebraicClosure M/M)) h (α u) := by
  obtain ⟨gKL, hKL_c, hKL_g⟩ := exists_algLift_ringMap fKL
  obtain ⟨gLM, hLM_c, hLM_g⟩ := exists_algLift_ringMap fLM
  refine ⟨{ toRingHom := gLM.comp gKL
            commutes' := fun c ↦ by
              have hc₁ : gKL (algebraMap K (AlgebraicClosure K) c) =
                  algebraMap L (AlgebraicClosure L) (fKL c) := RingHom.congr_fun hKL_c c
              have hc₂ : gLM (algebraMap L (AlgebraicClosure L) (fKL c)) =
                  algebraMap M (AlgebraicClosure M) (fLM (fKL c)) :=
                RingHom.congr_fun hLM_c (fKL c)
              change gLM (gKL (algebraMap K (AlgebraicClosure K) c)) = _
              rw [hc₁, hc₂, hcomp c, ← hAlgM c] },
    fun h u ↦ (congrArg gLM (hKL_g (Field.absoluteGaloisGroup.map fLM h) u).symm).trans
      (hLM_g h (gKL u)).symm⟩

/-- Restriction along `Field.absoluteGaloisGroup.map (algebraMap F E)` preserves membership in
`absTateShafarevich` (`\label{thm:svt-wca-base-change}`). -/
theorem mem_absTateShafarevich_base (ℓ : ℕ) [Fact ℓ.Prime]
    {F : Type u} {E : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (j : ℤ) (x : absTateShafarevich ℓ F j) :
    divisibleResHom (continuousLocalCyclotomicCharacter ℓ F)
      (continuousLocalCyclotomicCharacter ℓ E) j
      (Field.absoluteGaloisGroup.map (algebraMap F E))
      (absCyclotomicChar_map ℓ (algebraMap F E)) x.1 ∈
      absTateShafarevich ℓ E j := by
  rw [mem_absTateShafarevich_iff]
  intro w
  let v : HeightOneSpectrum (𝓞 F) := w.under (𝓞 F)
  have _ : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  let Fv := v.adicCompletion F
  let Ew := w.adicCompletion E
  have hcomp_FFvEw : ∀ c : F, algebraMap Fv Ew (algebraMap F Fv c) = algebraMap F Ew c := fun c ↦ by
    rw [HeightOneSpectrum.algebraMap_eq_completionAlgHom v w]
    exact (HeightOneSpectrum.completionAlgHom v w).commutes c
  have hcomp_FEEw : ∀ c : F, algebraMap E Ew (algebraMap F E c) = algebraMap F Ew c :=
    fun c ↦ (IsScalarTower.algebraMap_apply F E Ew c).symm
  let _ : Algebra F (AlgebraicClosure Ew) :=
    ((algebraMap Ew (AlgebraicClosure Ew)).comp (algebraMap F Ew)).toAlgebra
  obtain ⟨α₁, hcomm₁⟩ := exists_comp_algLift (algebraMap F Fv) (algebraMap Fv Ew) hcomp_FFvEw
    (fun _ ↦ rfl)
  obtain ⟨α₂, hcomm₂⟩ := exists_comp_algLift (algebraMap F E) (algebraMap E Ew) hcomp_FEEw
    (fun _ ↦ rfl)
  obtain ⟨σ₀G, hσ₀⟩ := α₁.exists_comp_eq_of_normal α₂
  let σ₀ : Field.absoluteGaloisGroup F := σ₀G
  let mapFFv := Field.absoluteGaloisGroup.map (algebraMap F Fv)
  let mapFvEw := Field.absoluteGaloisGroup.map (algebraMap Fv Ew)
  let mapFE := Field.absoluteGaloisGroup.map (algebraMap F E)
  let mapEEw := Field.absoluteGaloisGroup.map (algebraMap E Ew)
  have hconj : ∀ h : Field.absoluteGaloisGroup Ew,
      (mapFE.comp mapEEw) h = σ₀⁻¹ * (mapFFv.comp mapFvEw) h * σ₀ := fun h ↦
    AlgEquiv.ext fun z ↦ σ₀G.injective <| α₁.injective <| by
      have hα₂ : ∀ u, α₁ (σ₀G u) = α₂ u := AlgHom.congr_fun hσ₀
      calc α₁ (σ₀G (DFunLike.coe (F := Gal(AlgebraicClosure F/F)) ((mapFE.comp mapEEw) h) z))
        = α₂ (DFunLike.coe (F := Gal(AlgebraicClosure F/F)) ((mapFE.comp mapEEw) h) z) := hα₂ _
      _ = DFunLike.coe (F := Gal(AlgebraicClosure Ew/Ew)) h (α₂ z) := hcomm₂ h z
      _ = DFunLike.coe (F := Gal(AlgebraicClosure Ew/Ew)) h (α₁ (σ₀G z)) :=
        congrArg _ (hα₂ z).symm
      _ = α₁ (DFunLike.coe (F := Gal(AlgebraicClosure F/F)) ((mapFFv.comp mapFvEw) h) (σ₀G z)) :=
        (hcomm₁ h (σ₀G z)).symm
      _ = α₁ (σ₀G (DFunLike.coe (F := Gal(AlgebraicClosure F/F))
          (σ₀⁻¹ * (mapFFv.comp mapFvEw) h * σ₀) z)) :=
        congrArg α₁ (σ₀G.apply_symm_apply
          (DFunLike.coe (F := Gal(AlgebraicClosure F/F)) ((mapFFv.comp mapFvEw) h) (σ₀G z))).symm
  let χF := continuousLocalCyclotomicCharacter ℓ F
  let χE := continuousLocalCyclotomicCharacter ℓ E
  let χFv := continuousLocalCyclotomicCharacter ℓ Fv
  let χEw := continuousLocalCyclotomicCharacter ℓ Ew
  have hx_v : divisibleResHom χF χFv j mapFFv (absCyclotomicChar_map ℓ (algebraMap F Fv)) x.1 = 0 :=
    (mem_absTateShafarevich_iff ℓ).mp x.2 v
  have hφ_ch : ∀ h, χF ((mapFFv.comp mapFvEw) h) = χEw h :=
    fun h ↦ (absCyclotomicChar_map ℓ (algebraMap F Fv) (mapFvEw h)).trans
      (absCyclotomicChar_map ℓ (algebraMap Fv Ew) h)
  have hψ_ch : ∀ h, χF ((mapFE.comp mapEEw) h) = χEw h :=
    fun h ↦ (absCyclotomicChar_map ℓ (algebraMap F E) (mapEEw h)).trans
      (absCyclotomicChar_map ℓ (algebraMap E Ew) h)
  have hφ_zero : divisibleResHom χF χEw j (mapFFv.comp mapFvEw) hφ_ch x.1 = 0 := by
    rw [← divisibleResHom_comp χF χFv χEw j mapFFv (absCyclotomicChar_map ℓ _)
      mapFvEw (absCyclotomicChar_map ℓ _) x.1, hx_v, map_zero]
  have hψ_zero := divisibleResHom_eq_zero_of_conj χF χEw j (mapFFv.comp mapFvEw)
    (mapFE.comp mapEEw) hφ_ch hψ_ch σ₀ hconj hφ_zero
  exact (divisibleResHom_comp χF χE χEw j mapFE (absCyclotomicChar_map ℓ _)
    mapEEw (absCyclotomicChar_map ℓ _) x.1).trans hψ_zero

/-- Global Shafarevich–Tate base-change homomorphism along a number-field extension $E / F$
(`\label{def:svt-wca-base-subgroup}`). -/
def absBaseHom (ℓ : ℕ) [Fact ℓ.Prime] (F : Type u) (E : Type*) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] (j : ℤ) :
    absTateShafarevich ℓ F j →+ absTateShafarevich ℓ E j :=
  let res := divisibleResHom (continuousLocalCyclotomicCharacter ℓ F)
    (continuousLocalCyclotomicCharacter ℓ E) j
    (Field.absoluteGaloisGroup.map (algebraMap F E))
    (absCyclotomicChar_map ℓ (algebraMap F E))
  { toFun := fun x ↦ ⟨res x.1, mem_absTateShafarevich_base ℓ j x⟩
    map_zero' := Subtype.ext res.map_zero
    map_add' := fun a b ↦ Subtype.ext (res.map_add a.1 b.1) }

/-- **Injectivity of `absBaseHom` under coprime degree** (`\label{thm:svt-wca-base-change}`):
for any finite extension $E / F$ of number fields with $\gcd([E : F], \ell) = 1$,
`absBaseHom ℓ F E j` is injective. -/
theorem injective_absBaseHom (ℓ : ℕ) [Fact ℓ.Prime]
    {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [FiniteDimensional F E] (hcop : (Module.finrank F E).Coprime ℓ) (j : ℤ) :
    Injective (absBaseHom ℓ F E j) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply Subtype.ext
  let χF := continuousLocalCyclotomicCharacter ℓ F
  let χE := continuousLocalCyclotomicCharacter ℓ E
  obtain ⟨e, he⟩ := exists_algEquiv_map (F := F) (E := E)
  let ιE : E →ₐ[F] AlgebraicClosure F :=
    e.symm.toAlgHom.comp (IsScalarTower.toAlgHom F E (AlgebraicClosure E))
  have _ : FiniteDimensional F ιE.fieldRange := Module.Finite.equiv ιE.equivFieldRange.toLinearEquiv
  let U : Subgroup (Field.absoluteGaloisGroup F) := ιE.fieldRange.fixingSubgroup
  have hU_open : IsOpen (U : Set (Field.absoluteGaloisGroup F)) :=
    ιE.fieldRange.fixingSubgroup_isOpen
  have _ : CompactSpace (Field.absoluteGaloisGroup F) :=
    inferInstanceAs (CompactSpace Gal(AlgebraicClosure F/F))
  have _ : U.FiniteIndex :=
    ⟨Nat.card_ne_zero.mpr ⟨⟨QuotientGroup.mk 1⟩, U.quotient_finite_of_isOpen hU_open⟩⟩
  have hU_cop : U.index.Coprime ℓ := by
    have hidx : U.index = Module.finrank F E := by
      change ιE.fieldRange.fixingSubgroup.index = Module.finrank F E
      rw [← IntermediateField.finrank_eq_fixingSubgroup_index,
        ← ιE.equivFieldRange.toLinearEquiv.finrank_eq]
    exact hidx ▸ hcop
  let mapFE := Field.absoluteGaloisGroup.map (algebraMap F E)
  have habs_mem : ∀ σ : Field.absoluteGaloisGroup E, mapFE σ ∈ U := fun σ ⟨y, a, ha⟩ ↦
    e.injective <| by
      have hey : e y = algebraMap E (AlgebraicClosure E) a := ha ▸ e.apply_symm_apply _
      change e (DFunLike.coe (F := Gal(AlgebraicClosure F/F)) (mapFE σ) y) = e y
      rw [← he σ y, hey]
      exact (σ : Gal(AlgebraicClosure E/E)).commutes a
  have habs_surj : ∀ u : U, ∃ σ : Field.absoluteGaloisGroup E, mapFE σ = u.1 := fun u ↦ by
    let uG : Gal(AlgebraicClosure F/F) := u.1
    let σG : Gal(AlgebraicClosure E/E) :=
      AlgEquiv.ofRingEquiv (f := e.symm.toRingEquiv.trans (uG.toRingEquiv.trans e.toRingEquiv))
        fun a ↦ by
          change e (uG (ιE a)) = _
          rw [show uG (ιE a) = ιE a from u.2 ⟨ιE a, a, rfl⟩]
          exact e.apply_symm_apply _
    refine ⟨σG, AlgEquiv.ext fun z ↦ e.injective ((he σG z).symm.trans ?_)⟩
    change e (uG (e.symm (e z))) = e (uG z)
    rw [e.symm_apply_apply]
  let toU : ContinuousMonoidHom (Field.absoluteGaloisGroup E) U :=
    ⟨mapFE.toMonoidHom.codRestrict U habs_mem, mapFE.continuous.subtype_mk habs_mem⟩
  have hFE_char : ∀ σ, χF (mapFE σ) = χE σ := fun σ ↦ by
    simp only [χF, χE, mapFE, continuousLocalCyclotomicCharacter_apply,
      localCyclotomicCharacter_map]
  let mapUE := explicitMap1 U (DivisiblePadicTateTwist χF j)
    (Field.absoluteGaloisGroup E) (DivisiblePadicTateTwist χE j) toU
    { toFun := fun m ↦ ⟨m.val⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    continuous_of_discreteTopology
    fun σ m ↦ DivisiblePadicTateTwist.ext <| by
      change ((χF (mapFE σ) ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val =
        ((χE σ ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val
      rw [hFE_char σ]
  have hinj_UE : Injective mapUE := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    induction y using QuotientAddGroup.induction_on with
    | H cy =>
      dsimp only [mapUE] at hy
      rw [explicitMap1_mk, H1pi_eq_zero_iff, mem_B1_iff] at hy
      obtain ⟨m, hm⟩ := hy
      rw [H1pi_eq_zero_iff, mem_B1_iff]
      refine ⟨⟨m.val⟩, fun u ↦ ?_⟩
      obtain ⟨σ, hσ⟩ := habs_surj u
      have hu_eq : toU σ = u := Subtype.ext hσ
      have hmσ := congrArg DivisiblePadicTateTwist.val (hm σ)
      rw [cocyclesMap1_apply, hu_eq] at hmσ
      change ((χE σ ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val - m.val = (cy.1 u).val at hmσ
      apply DivisiblePadicTateTwist.ext
      change ((χF u.1 ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val - m.val = (cy.1 u).val
      rwa [← hσ, hFE_char σ]
  have hres_eq : mapUE (explicitRes1 (Field.absoluteGaloisGroup F)
      (DivisiblePadicTateTwist χF j) U x.1) = (absBaseHom ℓ F E j x).1 := by
    have hbase_val : (absBaseHom ℓ F E j x).1 = divisibleResHom χF χE j mapFE hFE_char x.1 :=
      rfl
    obtain ⟨cx, hcx⟩ := QuotientAddGroup.mk_surjective x.1
    rw [hbase_val, ← hcx]
    dsimp only [mapUE, divisibleResHom]
    rw [explicitRes1_mk, explicitMap1_mk, explicitMap1_mk]
    refine congrArg (fun z : Z1 (Field.absoluteGaloisGroup E) (DivisiblePadicTateTwist χE j) ↦
      (z : H1 (Field.absoluteGaloisGroup E) (DivisiblePadicTateTwist χE j)))
      (Subtype.ext (funext fun σ ↦ ?_))
    ext1
    rw [cocyclesMap1_apply, cocyclesMap1_apply, cocyclesMap1_apply]
    rfl
  have hzero_rhs : (absBaseHom ℓ F E j x).1 = 0 := congrArg Subtype.val hx
  have hres0 := hinj_UE ((hres_eq.trans hzero_rhs).trans (map_zero _).symm)
  exact injective_res1_coprime χF j U hU_open hU_cop (hres0.trans (map_zero _).symm)

/-- **Finiteness and cardinality descent for `ramifiedShaGroup` along any coprime-degree
extension** (`\label{thm:svt-wca-base-change}`): for $j \ne 0$ and $\gcd([E : F], \ell) = 1$,
finiteness of $\mathrm{Sha}^1(E, S_E)$ implies finiteness of $\mathrm{Sha}^1(F, S_F)$ and
$|\mathrm{Sha}^1(F, S_F)| \le |\mathrm{Sha}^1(E, S_E)|$. -/
theorem natCard_ramifiedSha_le_coprime {ℓ : ℕ} [Fact ℓ.Prime]
    {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [FiniteDimensional F E] (hcop : (Module.finrank F E).Coprime ℓ)
    {S_F : Set (HeightOneSpectrum (𝓞 F))} (hSF : primesAboveSet F ℓ ⊆ S_F)
    {S_E : Set (HeightOneSpectrum (𝓞 E))} (hSE : primesAboveSet E ℓ ⊆ S_E)
    {j : ℤ} (hj : j ≠ 0)
    (hFinE : Finite (ramifiedShaGroup ℓ E S_E hSE j)) :
    Finite (ramifiedShaGroup ℓ F S_F hSF j) ∧
      Nat.card (ramifiedShaGroup ℓ F S_F hSF j) ≤
        Nat.card (ramifiedShaGroup ℓ E S_E hSE j) := by
  let eF := ramifiedAbsEquiv ℓ S_F hSF hj
  let eE := ramifiedAbsEquiv ℓ S_E hSE hj
  have _ : Finite (ramifiedShaGroup ℓ E S_E hSE j) := hFinE
  have _ : Finite (absTateShafarevich ℓ E j) := Finite.of_equiv _ eE.toEquiv
  have hinj := injective_absBaseHom ℓ hcop j
  have _ : Finite (absTateShafarevich ℓ F j) := Finite.of_injective _ hinj
  refine ⟨Finite.of_equiv _ eF.symm.toEquiv, ?_⟩
  rw [(finite_natCard_ramified_abs ℓ S_F hSF hj).2.1,
    (finite_natCard_ramified_abs ℓ S_E hSE hj).2.1]
  exact Nat.card_le_card_of_injective _ hinj

/-- **Prime-to-$p$ cyclotomic degree coprimality** (`\label{thm:svt-wca-base-change}`): any
level-$p$ cyclotomic extension `IsCyclotomicExtension {p} K L` is finite Galois of degree coprime
to $p$. -/
theorem cyclotomic_prime_coprime (p : ℕ) [hp : Fact p.Prime]
    (K L : Type*) [Field K] [Field L] [Algebra K L] [IsCyclotomicExtension {p} K L] :
    FiniteDimensional K L ∧ IsGalois K L ∧ (Module.finrank K L).Coprime p :=
  ⟨IsCyclotomicExtension.finiteDimensional {p} K L,
    IsCyclotomicExtension.isGalois {p} K L,
    pow_one p ▸ SouleChernSurjectivity.cyclotomic_finrank_coprime_pow K L hp.out 1⟩

end CoprimeBaseChange

/-! ### 2. Procyclic $\mathrm{cd}_p(\mathbb{Z}_p) = 1$ Restriction on Divisible Tate Twists -/

section ZpQuotientRestriction

private theorem ne_one_zpow_neg_of_principal {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {u : ℤ_[p]ˣ} (hu_mem : u ∈ unitsPrincipal p 1) (hu_ne : u ≠ 1) {e : ℕ} (he : 1 ≤ e) :
    u ^ (-(e : ℤ)) ≠ 1 := by
  have hdepth : padicUnitsDepth p = 1 := padicUnitsDepth_of_ne_two hp2
  let uP : unitsPrincipal p (padicUnitsDepth p) := ⟨u, hdepth ▸ hu_mem⟩
  have hc0_ne : (unitsPrincipalLogEquiv p uP).toAdd ≠ 0 := fun h0 ↦ hu_ne <| by
    have h1 : unitsPrincipalLogEquiv p uP = 1 := Multiplicative.toAdd.injective h0
    exact congrArg Subtype.val ((unitsPrincipalLogEquiv p).injective (h1.trans (map_one _).symm))
  intro hpow1
  have hlog0 : (unitsPrincipalLogEquiv p (uP ^ (-(e : ℤ)))).toAdd = 0 := by
    rw [(Subtype.ext hpow1 : uP ^ (-(e : ℤ)) = 1), map_one, toAdd_one]
  rw [map_zpow, toAdd_zpow, zsmul_eq_mul, Int.cast_neg, Int.cast_natCast] at hlog0
  exact mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))) hc0_ne hlog0

/-- **Bijectivity of degree-one restriction onto conjugation invariants along a $\mathbb{Z}_p$
quotient** (`\label{thm:svt-wca-procyclic-res}`): when $G / H \simeq_{t*} \mathbb{Z}_p$,
$\chi|_H = 1$, $\chi(\gamma_0) \in U^{(1)}(\mathbb{Z}_p) \setminus \{1\}$, $p \ne 2$, and
$e \ge 1$, `explicitResConj1` on `DivisiblePadicTateTwist χ (-e)` is bijective. -/
theorem bijective_zpQuotientRes {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) [H.Normal] (hHc : IsClosed (H : Set G))
    (κ : (G ⧸ H) ≃ₜ* Multiplicative ℤ_[p])
    (χ : G →ₜ* ℤ_[p]ˣ) (hχH : ∀ h ∈ H, χ h = 1)
    {γ₀ : G} (hγ₀ : (γ₀ : G ⧸ H) = κ.symm (Multiplicative.ofAdd 1))
    (hχ_princ : χ γ₀ ∈ unitsPrincipal p 1) (hχ_ne : χ γ₀ ≠ 1)
    {e : ℕ} (he : 1 ≤ e) :
    Bijective (explicitResConj1 G (DivisiblePadicTateTwist χ (-(e : ℤ))) H) := by
  have _ : CompactSpace (G ⧸ H) :=
    isCompact_univ_iff.mp
      (Set.range_eq_univ.mpr κ.symm.surjective ▸ isCompact_range κ.symm.continuous)
  have _ : TotallyDisconnectedSpace (G ⧸ H) :=
    ⟨fun s _ hs x hx y hy ↦ κ.injective
      ((TotallyDisconnectedSpace.isTotallyDisconnected_univ (κ '' s) (Set.subset_univ _)
        (hs.image κ κ.continuous.continuousOn)) ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)⟩
  let M := DivisiblePadicTateTwist χ (-(e : ℤ))
  let MU : Type u := DivisibleTateTwist χ (-(e : ℤ))
  let dEq : M ≃+ MU := divisibleTwistEquiv χ (-(e : ℤ))
  have hM_fix : ∀ (h : H) (m : M), (h : G) • m = m := fun h m ↦ by
    apply DivisiblePadicTateTwist.ext
    change ((χ h.1 ^ (-(e : ℤ)) : ℤ_[p]ˣ) : ℤ_[p]) • m.val = m.val
    rw [hχH h.1 h.2, one_zpow, Units.val_one, one_smul]
  have hMU_fix : ∀ (h : H) (m : MU), (h : G) • m = m := fun h m ↦ by
    apply DivisibleTateTwist.ext
    rw [DivisibleTateTwist.smul_def, DivisibleTateTwist.val_padicSMul, charPow_apply, hχH h.1 h.2,
      one_zpow, Units.val_one, one_smul]
  let A₀ := FixedPoints.addSubgroup H M
  let A₀U : Type u := FixedPoints.addSubgroup H MU
  have hA₀U_p : IsAddPGroup p A₀U := fun a ↦
    let ⟨k, hk⟩ := DivisibleTateTwist.exists_pow_nsmul_eq_zero χ (-(e : ℤ)) a.1
    ⟨k, Subtype.ext hk⟩
  have hA₀_p : IsAddPGroup p A₀ := fun a ↦
    let ⟨k, hk⟩ := DivisibleTateTwist.exists_pow_nsmul_eq_zero χ (-(e : ℤ)) (dEq a.1)
    ⟨k, Subtype.ext (dEq.injective ((map_nsmul dEq (p ^ k) a.1).trans hk))⟩
  let eFix : A₀ ≃+ A₀U :=
    { toFun := fun a ↦ ⟨dEq a.1, (FixedPoints.mem_addSubgroup H MU _).mpr fun h ↦ hMU_fix h _⟩
      invFun := fun b ↦ ⟨dEq.symm b.1, (FixedPoints.mem_addSubgroup H M _).mpr fun h ↦ hM_fix h _⟩
      left_inv := fun a ↦ Subtype.ext (dEq.symm_apply_apply a.1)
      right_inv := fun b ↦ Subtype.ext (dEq.apply_symm_apply b.1)
      map_add' := fun a b ↦ Subtype.ext (map_add dEq a.1 b.1) }
  have heFix_smul : ∀ (q : G ⧸ H) (a : A₀), eFix (q • a) = q • eFix a := fun q a ↦
    Quotient.inductionOn' q fun g ↦ Subtype.ext <| by
      change dEq (((g : G ⧸ H) • a : A₀).1) = ((g : G ⧸ H) • eFix a : A₀U).1
      rw [coe_quotient_smul_fixedPoints_addSubgroup, coe_quotient_smul_fixedPoints_addSubgroup]
      exact divisibleTwistEquiv_smul χ (-(e : ℤ)) g a.1
  have _ : Subsingleton (H2 (G ⧸ H) A₀U) :=
    (cohomologicalDimensionLE_one_of_equiv_padicInt κ).subsingleton_H2 A₀U hA₀U_p
  have hH2_sub : Subsingleton (H2 (G ⧸ H) A₀) :=
    (explicitCoeff2Equiv (G ⧸ H) A₀ eFix continuous_of_discreteTopology
      continuous_of_discreteTopology heFix_smul).toEquiv.subsingleton
  obtain ⟨hΓ, hgen, hfin⟩ := proP_topGen_of_equiv_padicInt κ
  let γ : G ⧸ H := κ.symm (Multiplicative.ofAdd 1)
  have hu_ne1 : χ γ₀ ^ (-(e : ℤ)) ≠ 1 := ne_one_zpow_neg_of_principal hp2 hχ_princ hχ_ne he
  have hc_ne0 : (((χ γ₀ ^ (-(e : ℤ)) : ℤ_[p]ˣ) : ℤ_[p]) - 1 : ℚ_[p]) ≠ 0 := by
    rw [sub_ne_zero]
    exact fun hc1 ↦ hu_ne1 (Units.ext (PadicInt.coe_inj.mp hc1))
  have _ : Subsingleton (coinvariants (intSmulEnd γ A₀)) := by
    refine subsingleton_of_forall_eq 0 fun q ↦ ?_
    obtain ⟨a, rfl⟩ := coinvariantsMk_surjective (intSmulEnd γ A₀) q
    rw [coinvariantsMk_eq_zero_iff]
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (dEq a.1).val
    let xQ : ℚ_[p] := (((χ γ₀ ^ (-(e : ℤ)) : ℤ_[p]ˣ) : ℤ_[p]) - 1 : ℚ_[p])⁻¹ * y
    let xM : M := dEq.symm ⟨Submodule.Quotient.mk xQ⟩
    refine ⟨⟨xM, (FixedPoints.mem_addSubgroup H M xM).mpr fun h ↦ hM_fix h xM⟩, Subtype.ext ?_⟩
    apply dEq.injective
    apply DivisibleTateTwist.ext
    change (dEq ((γ • (⟨xM, _⟩ : A₀)).1 - xM)).val = (dEq a.1).val
    dsimp only [γ, dEq]
    rw [← hγ₀, coe_quotient_smul_fixedPoints_addSubgroup, coe_smul_fixedPoints_addSubgroup,
      map_sub, divisibleTwistEquiv_smul,
      (divisibleTwistEquiv χ (-(e : ℤ))).apply_symm_apply, DivisibleTateTwist.val_sub,
      DivisibleTateTwist.smul_def, DivisibleTateTwist.val_padicSMul, charPow_apply, ← hy]
    change Submodule.Quotient.mk ((((χ γ₀ ^ (-(e : ℤ)) : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) * xQ - xQ) =
      Submodule.Quotient.mk y
    congr 1
    calc (((χ γ₀ ^ (-(e : ℤ)) : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) * xQ - xQ
        = ((((χ γ₀ ^ (-(e : ℤ)) : ℤ_[p]ˣ) : ℤ_[p]) - 1 : ℚ_[p])) * xQ := by ring
      _ = y := mul_inv_cancel_left₀ hc_ne0 y
  have hH1_sub : Subsingleton (H1 (G ⧸ H) A₀) :=
    (H1ProPProcyclicAddEquiv hΓ hgen hfin A₀ hA₀_p).toEquiv.subsingleton
  refine ⟨?_, fun y ↦ (AddSubgroup.ext_iff.mp (fiveTerm_exact_H1N G M H hHc).symm y).mp
    (hH2_sub.elim (transgression G M H hHc y) 0)⟩
  rw [← AddMonoidHom.ker_eq_bot_iff, ← explicitInfResConj_exact G M H, eq_bot_iff]
  rintro _ ⟨z, rfl⟩
  rw [hH1_sub.elim z 0, map_zero]
  exact AddSubgroup.zero_mem _

/-- **Procyclic $\mathrm{cd}_p(\mathbb{Z}_p) = 1$ restriction isomorphism on divisible negative
Tate twists** (`\label{thm:svt-wca-procyclic-res}`): identifies
$H^1(G, (\mathbb{Q}_p / \mathbb{Z}_p)(\chi^{-e}))$ with
$H^1(H, (\mathbb{Q}_p / \mathbb{Z}_p)(\chi^{-e}))^{G/H}$ for $p \ne 2$ and $e \ge 1$. -/
def procyclicResEquiv {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) [H.Normal] (hHc : IsClosed (H : Set G))
    (κ : (G ⧸ H) ≃ₜ* Multiplicative ℤ_[p])
    (χ : G →ₜ* ℤ_[p]ˣ) (hχH : ∀ h ∈ H, χ h = 1)
    {γ₀ : G} (hγ₀ : (γ₀ : G ⧸ H) = κ.symm (Multiplicative.ofAdd 1))
    (hχ_princ : χ γ₀ ∈ unitsPrincipal p 1) (hχ_ne : χ γ₀ ≠ 1)
    {e : ℕ} (he : 1 ≤ e) :
    H1 G (DivisiblePadicTateTwist χ (-(e : ℤ))) ≃+
      H1ConjInvariants G (DivisiblePadicTateTwist χ (-(e : ℤ))) H :=
  AddEquiv.ofBijective (explicitResConj1 G (DivisiblePadicTateTwist χ (-(e : ℤ))) H)
    (bijective_zpQuotientRes hp2 H hHc κ χ hχH hγ₀ hχ_princ hχ_ne he)

/-- Underlying degree-one restriction action of `procyclicResEquiv`
(`\label{thm:svt-wca-procyclic-res}`). -/
@[scoped simp]
theorem coe_procyclicResEquiv {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) [H.Normal] (hHc : IsClosed (H : Set G))
    (κ : (G ⧸ H) ≃ₜ* Multiplicative ℤ_[p])
    (χ : G →ₜ* ℤ_[p]ˣ) (hχH : ∀ h ∈ H, χ h = 1)
    {γ₀ : G} (hγ₀ : (γ₀ : G ⧸ H) = κ.symm (Multiplicative.ofAdd 1))
    (hχ_princ : χ γ₀ ∈ unitsPrincipal p 1) (hχ_ne : χ γ₀ ≠ 1)
    {e : ℕ} (he : 1 ≤ e) (x : H1 G (DivisiblePadicTateTwist χ (-(e : ℤ)))) :
    ((procyclicResEquiv hp2 H hHc κ χ hχH hγ₀ hχ_princ hχ_ne he x :
      H1ConjInvariants G (DivisiblePadicTateTwist χ (-(e : ℤ))) H) :
        H1 H (DivisiblePadicTateTwist χ (-(e : ℤ)))) =
      explicitRes1 G (DivisiblePadicTateTwist χ (-(e : ℤ))) H x :=
  coe_explicitResConj1 G (DivisiblePadicTateTwist χ (-(e : ℤ))) H x

end ZpQuotientRestriction

/-! ### 3. $p$-Adic Logarithm Power Map and Weierstrass Center Isolation -/

section WeierstrassCenterIsolation

/-- Analytic $p$-adic power map $s \mapsto u^s = \exp(q s \cdot (\log u / q))$ on
`unitsPrincipal p (padicUnitsDepth p)` (`\label{def:svt-wca-padic-pow}`). -/
def padicUnitPow {p : ℕ} [Fact p.Prime]
    (u : unitsPrincipal p (padicUnitsDepth p)) (s : ℤ_[p]) :
    unitsPrincipal p (padicUnitsDepth p) :=
  (unitsPrincipalLogEquiv p).symm
    (Multiplicative.ofAdd (s * (unitsPrincipalLogEquiv p u).toAdd))

/-- Compatibility of `padicUnitPow` with integer powers $u^k$ (`\label{prop:svt-wca-padic-pow}`). -/
@[scoped simp]
theorem padicUnitPow_intCast {p : ℕ} [Fact p.Prime]
    (u : unitsPrincipal p (padicUnitsDepth p)) (k : ℤ) :
    padicUnitPow u (k : ℤ_[p]) = u ^ k := by
  dsimp only [padicUnitPow]
  rw [← zsmul_eq_mul, ← toAdd_zpow, ← map_zpow, ofAdd_toAdd,
    (unitsPrincipalLogEquiv p).symm_apply_apply]

/-- **Exact isometric difference identity for `padicUnitPow`** (`\label{prop:svt-wca-padic-pow}`):
for all $s_1, s_2 \in \mathbb{Z}_p$, $\lVert u^{s_1} - u^{s_2} \rVert_p =
\lVert s_1 - s_2 \rVert_p \cdot \lVert u - 1 \rVert_p$. -/
theorem norm_padicUnitPow_sub {p : ℕ} [hp : Fact p.Prime]
    (u : unitsPrincipal p (padicUnitsDepth p)) (s₁ s₂ : ℤ_[p]) :
    ‖(((padicUnitPow u s₁ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) -
        (((padicUnitPow u s₂ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])‖ =
      ‖((s₁ - s₂ : ℤ_[p]) : ℚ_[p])‖ * ‖(((u : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) - 1‖ := by
  let k := padicUnitsDepth p
  have hk_conv : 1 < (p - 1) * k := one_lt_sub_one_mul_padicUnitsDepth
  have hq0 : (p : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hnorm_le : ∀ w : unitsPrincipal p k,
      ‖(((w : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := fun w ↦ by
    rw [← PadicInt.coe_one, ← PadicInt.coe_sub, ← PadicInt.norm_def]
    exact mem_unitsPrincipal_iff_norm.mp w.2
  let v₁ := padicUnitPow u s₁
  let v₂ := padicUnitPow u s₂
  let d : unitsPrincipal p k := v₁ * v₂⁻¹
  have hv₂_norm1 : ‖(((v₂ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])‖ = 1 := by
    rw [← PadicInt.norm_def, PadicInt.norm_units]
  have hdiff_eq : (((v₁ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) - (((v₂ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) =
      (((v₂ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) * ((((d : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) - 1) := by
    have hmul_z : ((v₂ : ℤ_[p]ˣ) : ℤ_[p]) * (((v₂⁻¹ : unitsPrincipal p k) : ℤ_[p]ˣ) : ℤ_[p]) = 1 :=
      Units.mul_inv (v₂ : ℤ_[p]ˣ)
    have hmul_inv : (((v₂ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) *
        ((((v₂⁻¹ : unitsPrincipal p k) : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) = 1 := by
      rw [← PadicInt.coe_mul ((v₂ : ℤ_[p]ˣ) : ℤ_[p])
        ((((v₂⁻¹ : unitsPrincipal p k) : ℤ_[p]ˣ) : ℤ_[p])), hmul_z, PadicInt.coe_one]
    have hd_val : (((d : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) = (((v₁ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) *
        ((((v₂⁻¹ : unitsPrincipal p k) : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) :=
      PadicInt.coe_mul ((v₁ : ℤ_[p]ˣ) : ℤ_[p]) ((((v₂⁻¹ : unitsPrincipal p k) : ℤ_[p]ˣ) : ℤ_[p]))
    calc (((v₁ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) - (((v₂ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])
        = (((v₂ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) *
            ((((v₂⁻¹ : unitsPrincipal p k) : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) *
            (((v₁ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) - (((v₂ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) := by
          rw [hmul_inv, one_mul]
      _ = (((v₂ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) * ((((d : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) - 1) := by
          rw [hd_val]
          ring
  have hd_log : (unitsPrincipalLogEquiv p d).toAdd =
      (s₁ - s₂) * (unitsPrincipalLogEquiv p u).toAdd := by
    dsimp only [d, v₁, v₂, padicUnitPow]
    rw [map_mul, map_inv, (unitsPrincipalLogEquiv p).apply_symm_apply,
      (unitsPrincipalLogEquiv p).apply_symm_apply, toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_ofAdd]
    ring
  have hn_d := Padic.norm_log hk_conv (hnorm_le d)
  have hn_u := Padic.norm_log hk_conv (hnorm_le u)
  have hmul_d : NormedSpace.log ((((d : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) =
      ((p : ℚ_[p]) ^ k) * ((s₁ - s₂ : ℤ_[p]) : ℚ_[p]) *
        ((unitsPrincipalLogEquiv p u).toAdd : ℚ_[p]) := by
    have h1 := ((eq_div_iff hq0).mp (coe_unitsPrincipalLogEquiv_apply d)).symm
    rw [h1, hd_log, PadicInt.coe_mul]
    ring
  have hmul_u : NormedSpace.log ((((u : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) =
      ((p : ℚ_[p]) ^ k) * ((unitsPrincipalLogEquiv p u).toAdd : ℚ_[p]) := by
    have h1 := ((eq_div_iff hq0).mp (coe_unitsPrincipalLogEquiv_apply u)).symm
    rw [h1, mul_comm]
  rw [hdiff_eq, norm_mul, hv₂_norm1, one_mul, ← hn_d, ← hn_u, hmul_d, hmul_u,
    norm_mul, norm_mul, norm_mul]
  ring

/-- Continuity of the $\mathbb{Q}_p$-valued analytic power map $s \mapsto u^s$
(`\label{prop:svt-wca-padic-pow}`). -/
theorem continuous_padicUnitPow {p : ℕ} [Fact p.Prime]
    (u : unitsPrincipal p (padicUnitsDepth p)) :
    Continuous (fun s : ℤ_[p] ↦ (((padicUnitPow u s : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) := by
  rw [Metric.continuous_iff]
  intro s₀ ε hε
  refine ⟨ε, hε, fun s hs ↦ ?_⟩
  rw [dist_eq_norm, norm_padicUnitPow_sub]
  have hdist : ‖((s - s₀ : ℤ_[p]) : ℚ_[p])‖ < ε := by
    rw [← PadicInt.norm_def, ← dist_eq_norm]
    exact hs
  have hle1 : ‖(((u : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) - 1‖ ≤ 1 := by
    rw [← PadicInt.coe_one, ← PadicInt.coe_sub, ← PadicInt.norm_def]
    exact PadicInt.norm_le_one _
  exact (mul_le_of_le_one_right (norm_nonneg _) hle1).trans_lt hdist

/-- Additive equivalence identifying `QuotSMulTop (twistRingEquiv w.2 g) (O⟦X⟧ ⧸ (P))` with
`QuotSMulTop g (O⟦X⟧ ⧸ (twistPoly w P))` (`\label{prop:svt-wca-twisted-block}`). -/
def twistedBlockEquiv {O : Type*} [CommRing O] [IsLocalRing O]
    [IsAdicComplete (maximalIdeal O) O] (w : principalUnits O) (g : O⟦X⟧) (P : O[X]) :
    QuotSMulTop (twistRingEquiv w.2 g) (O⟦X⟧ ⧸ Ideal.span {(P : O⟦X⟧)}) ≃+
      QuotSMulTop g (O⟦X⟧ ⧸ Ideal.span {((twistPoly w P : O[X]) : O⟦X⟧)}) :=
  let φ : O⟦X⟧ ≃+* O⟦X⟧ := twistRingEquiv (w⁻¹).2
  have hmap : Ideal.map φ (Ideal.span {(P : O⟦X⟧), twistRingEquiv w.2 g}) =
      Ideal.span {((twistPoly w P : O[X]) : O⟦X⟧), g} := by
    have hφ_g : φ (twistRingEquiv w.2 g) = g :=
      (show φ.symm = twistRingEquiv w.2 by rw [twistRingEquiv_symm]) ▸ φ.apply_symm_apply g
    rw [← Set.singleton_union, ← Set.singleton_union, Ideal.span_union, Ideal.span_union,
      Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
      hφ_g, span_coe_twistPoly w P]
  (quotSMulTopEquivQuotSpanPair (P : O⟦X⟧) (twistRingEquiv w.2 g)).toAddEquiv.trans
    ((Ideal.quotientEquiv _ _ φ hmap.symm).toAddEquiv.trans
      (quotSMulTopEquivQuotSpanPair _ g).symm.toAddEquiv)

/-- Finiteness, cardinality, and zero-preservation of twisted horizontal blocks
(`\label{prop:svt-wca-twisted-block}`). -/
theorem finite_natCard_twistedBlock {O : Type*} [CommRing O] [IsLocalRing O]
    [IsAdicComplete (maximalIdeal O) O] (w : principalUnits O) (g : O⟦X⟧) (P : O[X]) :
    (Finite (QuotSMulTop (twistRingEquiv w.2 g) (O⟦X⟧ ⧸ Ideal.span {(P : O⟦X⟧)})) ↔
        Finite (QuotSMulTop g (O⟦X⟧ ⧸ Ideal.span {((twistPoly w P : O[X]) : O⟦X⟧)}))) ∧
      Nat.card (QuotSMulTop (twistRingEquiv w.2 g) (O⟦X⟧ ⧸ Ideal.span {(P : O⟦X⟧)})) =
        Nat.card (QuotSMulTop g (O⟦X⟧ ⧸ Ideal.span {((twistPoly w P : O[X]) : O⟦X⟧)})) ∧
      twistedBlockEquiv w g P 0 = 0 :=
  ⟨(twistedBlockEquiv w g P).toEquiv.finite_iff,
    Nat.card_congr (twistedBlockEquiv w g P).toEquiv,
    (twistedBlockEquiv w g P).map_zero⟩

private theorem norm_multiset_prod_field {F : Type*} [NormedField F] (m : Multiset F) :
    ‖m.prod‖ = (m.map (fun x : F ↦ ‖x‖)).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, ih]

private theorem norm_eq_one_of_pow_eq_one_field {F : Type*} [NormedField F] {ζ : F} {m : ℕ}
    (hm : 0 < m) (hζ : ζ ^ m = 1) : ‖ζ‖ = 1 := by
  have hp : ‖ζ‖ ^ m = 1 := by rw [← norm_pow, hζ, norm_one]
  rcases lt_trichotomy ‖ζ‖ 1 with hlt | heq | hgt
  · exact absurd hp (pow_lt_one₀ (norm_nonneg ζ) hlt hm.ne').ne
  · exact heq
  · exact absurd hp (one_lt_pow₀ hgt hm.ne').ne'

private theorem list_prod_zpow_neg_ge {p : ℕ} (hp1 : 1 < (p : ℝ))
    {α : Type*} (L : List α) (f : α → ℝ) (g : α → ℕ)
    (hge : ∀ a ∈ L, (p : ℝ) ^ (-(g a : ℤ)) ≤ f a) :
    (p : ℝ) ^ (-((L.map g).sum : ℤ)) ≤ (L.map f).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have h0 := hge a List.mem_cons_self
    have ht := ih fun b hb ↦ hge b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Nat.cast_add, neg_add,
      zpow_add₀ (by linarith : (p : ℝ) ≠ 0)]
    exact mul_le_mul h0 ht (zpow_pos (by linarith) _).le
      ((zpow_pos (by linarith) _).le.trans h0)

private theorem quot_omegaSeries_le {p : ℕ} [Fact p.Prime] {N : Type*}
    [AddCommGroup N] [Module ℤ_[p]⟦X⟧ N] {n n₀ : ℕ} (hle : n ≤ n₀)
    (hfin₀ : Finite (QuotSMulTop (omegaSeries p ℤ_[p] n₀) N)) :
    Finite (QuotSMulTop (omegaSeries p ℤ_[p] n) N) ∧
      Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) N) ≤
        Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n₀) N) := by
  have hsub : omegaSeries p ℤ_[p] n₀ • (⊤ : Submodule ℤ_[p]⟦X⟧ N) ≤
      omegaSeries p ℤ_[p] n • (⊤ : Submodule ℤ_[p]⟦X⟧ N) := by
    rintro _ ⟨x, -, rfl⟩
    change omegaSeries p ℤ_[p] n₀ • x ∈ omegaSeries p ℤ_[p] n • ⊤
    rw [← nuSeries_mul_omegaSeries p ℤ_[p] hle, mul_comm, mul_smul]
    exact Submodule.smul_mem_pointwise_smul _ _ ⊤ trivial
  have hsurj : Surjective (Submodule.factor hsub) := Submodule.factor_surjective hsub
  have _ : Finite (QuotSMulTop (omegaSeries p ℤ_[p] n₀) N) := hfin₀
  exact ⟨Finite.of_surjective _ hsurj, Nat.card_le_card_of_surjective _ hsurj⟩

/-- **Single-block Weierstrass root isolation and linear valuation bound**
(`\label{thm:svt-wca-center-avoid}`): for any distinguished $P \in \mathbb{Z}_p[X]$, odd $p \ne 2$,
and $u_0 \in U^{(1)}(\mathbb{Z}_p) \setminus \{1\}$, finiteness at all $(n, e)$ ($e \ge 1$) yields
finitely many $p$-adic `centers` disjoint from $\{e \ge 1\}$ and a linear bound
$(\deg P) n + C_0 \varrho + C_0$. -/
theorem block_center_avoid_bound {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (u₀ : principalUnits ℤ_[p]) (hu₀ : u₀ ≠ 1) {P : ℤ_[p][X]}
    (hP : P.IsDistinguishedAt (maximalIdeal ℤ_[p]))
    (hfin : ∀ (n e : ℕ), 1 ≤ e →
      Finite (QuotSMulTop (twistRingEquiv (u₀ ^ (-(e : ℤ))).2 (omegaSeries p ℤ_[p] n))
        (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(P : ℤ_[p]⟦X⟧)}))) :
    ∃ (centers : Finset ℤ_[p]) (C₀ : ℕ),
      (∀ e : ℕ, 1 ≤ e → (e : ℤ_[p]) ∉ centers) ∧
      ∀ (n e varrho : ℕ), 1 ≤ e → (∀ c ∈ centers, ((e : ℤ_[p]) - c).valuation ≤ varrho) →
        Nat.card (QuotSMulTop (twistRingEquiv (u₀ ^ (-(e : ℤ))).2 (omegaSeries p ℤ_[p] n))
          (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(P : ℤ_[p]⟦X⟧)})) ≤
          p ^ (P.natDegree * n + C₀ * varrho + C₀) := by
  classical
  have hdepth : padicUnitsDepth p = 1 := padicUnitsDepth_of_ne_two hp2
  let uP : unitsPrincipal p (padicUnitsDepth p) :=
    ⟨u₀.1, hdepth ▸ (principalUnits_padicInt_eq p ▸ u₀.2)⟩
  have huP_ne1 : (((uP : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) - 1 ≠ 0 := by
    rw [sub_ne_zero]
    exact fun hc ↦ hu₀ (Subtype.ext (Units.ext (PadicInt.coe_inj.mp hc)))
  let vU : ℕ := ((u₀.1 : ℤ_[p]) - 1).valuation
  have hvU_norm : ‖(((uP : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) - 1‖ = (p : ℝ) ^ (-(vU : ℤ)) := by
    have hne_z : (u₀.1 : ℤ_[p]) - 1 ≠ 0 := fun h0 ↦ huP_ne1 (by
      rw [← PadicInt.coe_one, ← PadicInt.coe_sub]
      exact congrArg ((↑) : ℤ_[p] → ℚ_[p]) h0)
    rw [← PadicInt.coe_one, ← PadicInt.coe_sub, ← PadicInt.norm_def]
    exact PadicInt.norm_eq_zpow_neg_valuation hne_z
  let Kalg := AlgebraicClosure ℚ_[p]
  let _ : NormedField Kalg := spectralNorm.normedField ℚ_[p] Kalg
  have hnorm_ext : ∀ q : ℚ_[p], ‖algebraMap ℚ_[p] Kalg q‖ = ‖q‖ := spectralNorm_extends
  let n₀ : ℕ := ultrametricLayerThreshold p 1 P.natDegree
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Kalg (p ^ n₀)
  let rootsMu : List Kalg := (nthRootsFinset (p ^ n₀) (1 : Kalg)).toList
  let rootsP : List Kalg := (P.aroots Kalg).toList
  let betas : List Kalg := rootsMu.flatMap fun μ ↦ rootsP.map fun α ↦ μ⁻¹ * (1 + α)
  let isCenterBeta : Kalg → Prop := fun β ↦
    ∃ s₀ : ℤ_[p], algebraMap ℚ_[p] Kalg ((((padicUnitPow uP s₀ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) = β
  let centers : Finset ℤ_[p] := (betas.filterMap fun β ↦
    if h : isCenterBeta β then some (Classical.choose h) else none).toFinset
  have hnonCenter_bound : ∀ β : Kalg, ¬ isCenterBeta β →
      ∃ m : ℕ, ∀ s : ℤ_[p], (p : ℝ) ^ (-(m : ℤ)) ≤
        ‖algebraMap ℚ_[p] Kalg ((((padicUnitPow uP s : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) - β‖ := by
    intro β hnot
    let fβ : ℤ_[p] → ℝ := fun s ↦
      ‖algebraMap ℚ_[p] Kalg ((((padicUnitPow uP s : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) - β‖
    have hiso : Isometry (algebraMap ℚ_[p] Kalg) := fun q₁ q₂ ↦ by
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← map_sub, hnorm_ext]
    have hf_cont : Continuous fβ :=
      continuous_norm.comp ((hiso.continuous.comp (continuous_padicUnitPow uP)).sub
        continuous_const)
    obtain ⟨sMin, -, hsMin⟩ := isCompact_univ.exists_isMinOn
      (⟨(0 : ℤ_[p]), Set.mem_univ _⟩ : (Set.univ : Set ℤ_[p]).Nonempty) hf_cont.continuousOn
    have hpos : 0 < fβ sMin := norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ hnot ⟨sMin, heq⟩)
    obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p hpos
    exact ⟨m, fun s ↦ hm.le.trans (hsMin (Set.mem_univ s))⟩
  let mBound : Kalg → ℕ := fun β ↦
    if h : isCenterBeta β then vU else Classical.choose (hnonCenter_bound β h)
  have hδ_eval : ∀ e : ℕ, 1 ≤ e →
      ∃ δ : ℤ_[p], δ ≠ 0 ∧
        Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n₀)
          (ℤ_[p]⟦X⟧ ⧸ Ideal.span {((twistPoly (u₀ ^ (-(e : ℤ))) P : ℤ_[p][X]) : ℤ_[p]⟦X⟧)})) =
            p ^ δ.valuation ∧
        ‖(δ : ℚ_[p])‖ = (betas.map (fun β ↦
          ‖algebraMap ℚ_[p] Kalg
            ((((padicUnitPow uP (e : ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) - β‖)).prod := by
    intro e he
    let w : principalUnits ℤ_[p] := u₀ ^ (-(e : ℤ))
    let Qw : ℤ_[p][X] := twistPoly w P
    let δ : ℤ_[p] := Qw.resultant (((1 + X) ^ p ^ n₀ - 1 : ℤ_[p][X]))
    have hQw_dist : Qw.IsDistinguishedAt (maximalIdeal ℤ_[p]) := isDistinguishedAt_twistPoly w hP
    have HW := hQw_dist.isWeierstrassFactorizationAt
    have hfin_e0 : Finite (QuotSMulTop (omegaSeries p ℤ_[p] n₀)
        (ℤ_[p]⟦X⟧ ⧸ Ideal.span {((Qw : ℤ_[p][X]) : ℤ_[p]⟦X⟧)})) :=
      (twistedBlockEquiv w (omegaSeries p ℤ_[p] n₀) P).toEquiv.finite_iff.mp (hfin n₀ e he)
    have hnorm_eq : Algebra.norm ℤ_[p]
        (Ideal.Quotient.mk (Ideal.span {((Qw : ℤ_[p][X]) : ℤ_[p]⟦X⟧)}) (omegaSeries p ℤ_[p] n₀)) =
        δ := by rw [omegaSeries_def, HW.norm_mk_coe_eq_resultant, omegaPoly_def]
    have hδ_ne : δ ≠ 0 := hnorm_eq ▸ (HW.finite_quotSMulTop_iff _).mp hfin_e0
    have hδ' : Algebra.norm ℤ_[p]
        (Ideal.Quotient.mk (Ideal.span {((Qw : ℤ_[p][X]) : ℤ_[p]⟦X⟧)}) (omegaSeries p ℤ_[p] n₀)) ≠
        0 := hnorm_eq ▸ hδ_ne
    have hcard_n0 : Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n₀)
        (ℤ_[p]⟦X⟧ ⧸ Ideal.span {((Qw : ℤ_[p][X]) : ℤ_[p]⟦X⟧)})) = p ^ δ.valuation := by
      rw [HW.natCard_quotSMulTop hδ', PadicInt.natCard_quotient_span hδ', hnorm_eq]
    refine ⟨δ, hδ_ne, hcard_n0, ?_⟩
    have hK_alg_map : ∀ z : ℤ_[p], algebraMap ℤ_[p] Kalg z = algebraMap ℚ_[p] Kalg (z : ℚ_[p]) :=
      fun _ ↦ rfl
    rw [← hnorm_ext (δ : ℚ_[p]), ← hK_alg_map δ]
    let QK : Kalg[X] := Qw.map (algebraMap ℤ_[p] Kalg)
    have hQK_deg : QK.natDegree = Qw.natDegree := hQw_dist.monic.natDegree_map _
    have homega_map : (((1 + X) ^ p ^ n₀ - 1 : ℤ_[p][X]).map (algebraMap ℤ_[p] Kalg)) =
        ((1 + X) ^ p ^ n₀ - 1 : Kalg[X]) := by simp
    have homega_deg : (((1 + X) ^ p ^ n₀ - 1 : Kalg[X])).natDegree =
        (((1 + X) ^ p ^ n₀ - 1 : ℤ_[p][X])).natDegree := by
      rw [TauCeti.Polynomial.natDegree_one_add_X_pow_sub_one,
        TauCeti.Polynomial.natDegree_one_add_X_pow_sub_one]
    have hres_map : algebraMap ℤ_[p] Kalg δ = QK.resultant ((1 + X) ^ p ^ n₀ - 1 : Kalg[X]) := by
      dsimp only [δ]
      rw [← homega_map, resultant, ← hQK_deg, ← homega_deg, homega_map, ← resultant,
        ← homega_map, resultant_map_map]
    have hprod_res := prod_nthRootsFinset_eval_sub_one_eq_resultant_prime_pow hp.out.pos n₀ hζ₀ QK
    rw [hres_map, show ‖QK.resultant ((1 + X) ^ p ^ n₀ - 1 : Kalg[X])‖ =
      ‖∏ μ ∈ nthRootsFinset (p ^ n₀) (1 : Kalg), QK.eval (μ - 1)‖ by
        rw [hprod_res, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]]
    have huPow_e : (padicUnitPow uP (e : ℤ_[p])).1 = (w⁻¹).1 := by
      rw [← Int.cast_natCast e, padicUnitPow_intCast]
      change (uP ^ (e : ℤ)).1 = ((u₀ ^ (-(e : ℤ)))⁻¹).1
      rw [← zpow_neg, neg_neg]
      rfl
    let uE : Kalg := algebraMap ℚ_[p] Kalg
      ((((padicUnitPow uP (e : ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]))
    have hfactor_μ : ∀ μ ∈ nthRootsFinset (p ^ n₀) (1 : Kalg),
        ‖QK.eval (μ - 1)‖ = (rootsP.map (fun α ↦ ‖uE - μ⁻¹ * (1 + α)‖)).prod := by
      intro μ hμ
      have hμ_pow : μ ^ p ^ n₀ = 1 := (mem_nthRootsFinset (pow_pos hp.out.pos n₀) 1).mp hμ
      have hμ_norm1 : ‖μ‖ = 1 := norm_eq_one_of_pow_eq_one_field (pow_pos hp.out.pos n₀) hμ_pow
      have hμ_ne0 : μ ≠ 0 := fun h0 ↦
        zero_ne_one ((norm_zero (E := Kalg)).symm.trans (h0 ▸ hμ_norm1))
      have hw_norm1 : ‖algebraMap ℤ_[p] Kalg ((w.1 ^ P.natDegree : ℤ_[p]ˣ) : ℤ_[p])‖ = 1 := by
        rw [hK_alg_map, hnorm_ext, ← PadicInt.norm_def, PadicInt.norm_units]
      have heval_Q : QK.eval (μ - 1) =
          algebraMap ℤ_[p] Kalg ((w.1 ^ P.natDegree : ℤ_[p]ˣ) : ℤ_[p]) *
            Polynomial.aeval (uE * μ - 1) P := by
        dsimp only [QK, Qw]
        rw [eval_map_algebraMap, twistPoly_def, aeval_mul, aeval_C, aeval_comp, aeval_add,
          aeval_mul, aeval_C, aeval_C, aeval_X, map_sub, map_one]
        congr 3
        have hinv_eq : algebraMap ℤ_[p] Kalg (((w⁻¹).1 : ℤ_[p]ˣ) : ℤ_[p]) = uE := by
          dsimp only [uE]
          rw [huPow_e, hK_alg_map]
        rw [hinv_eq]
        ring
      rw [heval_Q, norm_mul, hw_norm1, one_mul,
        Splits.aeval_eq_prod_aroots_of_monic (IsAlgClosed.splits _) hP.monic,
        norm_multiset_prod_field, ← Multiset.coe_toList (P.aroots Kalg), Multiset.map_coe,
        Multiset.map_coe, Multiset.prod_coe, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun α _ ↦ by
        have hid : (uE * μ - 1) - α = μ * (uE - μ⁻¹ * (1 + α)) := by
          calc (uE * μ - 1) - α = μ * uE - μ * (μ⁻¹ * (1 + α)) := by
                rw [← mul_assoc, mul_inv_cancel₀ hμ_ne0, one_mul]
                ring
            _ = μ * (uE - μ⁻¹ * (1 + α)) := by ring
        change ‖(uE * μ - 1) - α‖ = _
        rw [hid, norm_mul, hμ_norm1, one_mul])
    have hfin_prod : ∏ μ ∈ nthRootsFinset (p ^ n₀) (1 : Kalg), QK.eval (μ - 1) =
        (rootsMu.map (fun μ ↦ QK.eval (μ - 1))).prod :=
      (Finset.prod_map_toList (nthRootsFinset (p ^ n₀) (1 : Kalg))
        (fun μ ↦ QK.eval (μ - 1))).symm
    have hnorm_list : ∀ L : List Kalg, ‖L.prod‖ = (L.map (fun x : Kalg ↦ ‖x‖)).prod :=
      fun L ↦ by simpa [Multiset.map_coe, Multiset.prod_coe] using
        norm_multiset_prod_field (L : Multiset Kalg)
    rw [hfin_prod, hnorm_list, List.map_map,
      show List.map ((fun x : Kalg ↦ ‖x‖) ∘ fun μ ↦ QK.eval (μ - 1)) rootsMu =
        rootsMu.map (fun μ ↦ (rootsP.map (fun α ↦ ‖uE - μ⁻¹ * (1 + α)‖)).prod) from
        List.map_congr_left fun μ hμ ↦ hfactor_μ μ (Finset.mem_toList.mp hμ)]
    change (rootsMu.map (fun μ ↦ (rootsP.map (fun α ↦ ‖uE - μ⁻¹ * (1 + α)‖)).prod)).prod =
      ((rootsMu.flatMap fun μ ↦ rootsP.map fun α ↦ μ⁻¹ * (1 + α)).map
        (fun β ↦ ‖uE - β‖)).prod
    clear hfactor_μ hfin_prod hprod_res hres_map
    induction rootsMu with
    | nil => simp
    | cons μ t ih =>
      rw [List.map_cons, List.prod_cons, List.flatMap_cons, List.map_append, List.prod_append,
        List.map_map, ih]
      rfl
  have havoid : ∀ e : ℕ, 1 ≤ e → (e : ℤ_[p]) ∉ centers := by
    intro e he hmem
    obtain ⟨β, hβ_mem, hβ_opt⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hmem)
    split_ifs at hβ_opt with hc
    have hspec : algebraMap ℚ_[p] Kalg
        ((((padicUnitPow uP (e : ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) = β :=
      (Option.some.inj hβ_opt) ▸ Classical.choose_spec hc
    obtain ⟨δ, hδ_ne, _, hδ_norm⟩ := hδ_eval e he
    have hprod0 : (betas.map (fun b ↦
        ‖algebraMap ℚ_[p] Kalg
          ((((padicUnitPow uP (e : ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) - b‖)).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨β, hβ_mem, by rw [hspec, sub_self, norm_zero]⟩)
    exact hδ_ne (PadicInt.coe_inj.mp (norm_eq_zero.mp (hδ_norm.trans hprod0)))
  let C₀ : ℕ := betas.length + (betas.map mBound).sum
  refine ⟨centers, C₀, havoid, fun n e varrho he hvarrho ↦ ?_⟩
  let w : principalUnits ℤ_[p] := u₀ ^ (-(e : ℤ))
  let Qw : ℤ_[p][X] := twistPoly w P
  have hQw_dist : Qw.IsDistinguishedAt (maximalIdeal ℤ_[p]) := isDistinguishedAt_twistPoly w hP
  have hQw_deg : Qw.natDegree = P.natDegree := (monic_and_natDegree_twistPoly w hP.monic).2
  obtain ⟨δ, hδ_ne, hcard_n0, hδ_norm⟩ := hδ_eval e he
  let gExp : Kalg → ℕ := fun β ↦ if isCenterBeta β then varrho + vU else mBound β
  have hprod_ge := list_prod_zpow_neg_ge (by exact_mod_cast hp.out.one_lt) betas
    (fun β ↦ ‖algebraMap ℚ_[p] Kalg
      ((((padicUnitPow uP (e : ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) - β‖) gExp
    fun β hβ_mem ↦ by
      dsimp only [gExp]
      by_cases hc : isCenterBeta β
      · simp only [hc, ↓reduceIte]
        let s₀ := Classical.choose hc
        have hs₀_spec : algebraMap ℚ_[p] Kalg
            ((((padicUnitPow uP s₀ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) = β := Classical.choose_spec hc
        have hs₀_mem : s₀ ∈ centers := List.mem_toFinset.mpr
          (List.mem_filterMap.mpr ⟨β, hβ_mem, by simp [hc, s₀]⟩)
        have hes₀_ne : (e : ℤ_[p]) - s₀ ≠ 0 :=
          sub_ne_zero.mpr fun heq ↦ havoid e he (heq ▸ hs₀_mem)
        have hv_le : ((e : ℤ_[p]) - s₀).valuation ≤ varrho := hvarrho s₀ hs₀_mem
        rw [← hs₀_spec, ← map_sub, hnorm_ext, norm_padicUnitPow_sub, hvU_norm,
          ← PadicInt.norm_def, PadicInt.norm_eq_zpow_neg_valuation hes₀_ne,
          ← zpow_add₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero), Nat.cast_add, neg_add]
        exact (zpow_le_zpow_iff_right₀ (by exact_mod_cast hp.out.one_lt)).mpr (by omega)
      · simp only [hc, ↓reduceIte, mBound, ↓reduceDIte]
        exact Classical.choose_spec (hnonCenter_bound β hc) (e : ℤ_[p])
  have hδ_val_norm : ‖(δ : ℚ_[p])‖ = (p : ℝ) ^ (-(δ.valuation : ℤ)) :=
    (PadicInt.norm_def (z := δ)).symm.trans (PadicInt.norm_eq_zpow_neg_valuation hδ_ne)
  have hval_le_sum : δ.valuation ≤ (betas.map gExp).sum := by
    have hle_z := (zpow_le_zpow_iff_right₀ (by exact_mod_cast hp.out.one_lt)).mp
      (hprod_ge.trans_eq (hδ_norm.symm.trans hδ_val_norm))
    omega
  have hB_le : (betas.map gExp).sum ≤ C₀ * varrho + C₀ := by
    have hsum_aux : ∀ L : List Kalg, (L.map gExp).sum ≤ L.length * varrho + (L.map mBound).sum := by
      intro L
      induction L with
      | nil => simp
      | cons b t ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have hb : gExp b ≤ varrho + mBound b := by
          by_cases hc : isCenterBeta b
          · simp [gExp, hc, mBound]
          · simp [gExp, hc]
        have hstep := Nat.add_le_add hb ih
        omega
    have h1 := hsum_aux betas
    have hlen_le : betas.length * varrho ≤ C₀ * varrho :=
      Nat.mul_le_mul_right varrho (Nat.le_add_right _ _)
    have hm_le : (betas.map mBound).sum ≤ C₀ := Nat.le_add_left _ _
    omega
  have hfin_n0 : Finite (QuotSMulTop (omegaSeries p ℤ_[p] n₀)
      (ℤ_[p]⟦X⟧ ⧸ Ideal.span {((Qw : ℤ_[p][X]) : ℤ_[p]⟦X⟧)})) :=
    (twistedBlockEquiv w (omegaSeries p ℤ_[p] n₀) P).toEquiv.finite_iff.mp (hfin n₀ e he)
  rw [(finite_natCard_twistedBlock w (omegaSeries p ℤ_[p] n) P).2.1]
  have hcard_all : Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n)
      (ℤ_[p]⟦X⟧ ⧸ Ideal.span {((Qw : ℤ_[p][X]) : ℤ_[p]⟦X⟧)})) ≤
      p ^ (P.natDegree * n + δ.valuation) := by
    rcases le_or_gt n n₀ with hle | hgt
    · exact ((quot_omegaSeries_le hle hfin_n0).2.trans_eq hcard_n0).trans
        (Nat.pow_le_pow_right hp.out.pos (Nat.le_add_left _ _))
    · have hn0_thresh :
          ultrametricLayerThreshold p (ramificationIndex p ℤ_[p]) Qw.natDegree ≤ n₀ := by
        rw [ramificationIndex_padicInt p, hQw_deg]
      obtain ⟨_, hcn⟩ := natCard_quotSMulTop_omegaSeries_of_ultrametricLayerThreshold_le
        hQw_dist hn0_thresh hfin_n0 hgt.le
      rw [hcn, hcard_n0, PadicInt.card_residueField p, ramificationIndex_padicInt p, one_mul,
        hQw_deg, ← pow_add, add_comm δ.valuation]
      exact Nat.pow_le_pow_right hp.out.pos
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le n n₀)) _)
  exact hcard_all.trans (Nat.pow_le_pow_right hp.out.pos (by omega))

/-- **Weierstrass / $p$-adic logarithm center avoidance on $\mu = 0$ Iwasawa modules**
(`\label{thm:svt-wca-center-avoid}`): for any $\mathbb{Z}_p\llbracket X \rrbracket$-module $M$
finitely generated over $\mathbb{Z}_p$, odd $p \ne 2$, and
$u_0 \in U^{(1)}(\mathbb{Z}_p) \setminus \{1\}$, if all twisted layer coinvariants at $e \ge 1$
are finite, there exist finitely many $p$-adic `centers` disjoint from $\{e \ge 1\}$ and $C_p$
bounding $|M / \tau_{u_0^{-e}}(\omega_{p, n}) M| \le p^{\lambda(M) n + C_p \varrho + C_p}$. -/
theorem muZero_center_avoid_bound {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (u₀ : principalUnits ℤ_[p]) (hu₀ : u₀ ≠ 1)
    (M : Type*) [AddCommGroup M] [Module ℤ_[p] M] [Module ℤ_[p]⟦X⟧ M]
    [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M] [hMfin : Module.Finite ℤ_[p] M]
    (hfin : ∀ (n e : ℕ), 1 ≤ e →
      Finite (QuotSMulTop (twistRingEquiv (u₀ ^ (-(e : ℤ))).2 (omegaSeries p ℤ_[p] n)) M)) :
    ∃ (centers : Finset ℤ_[p]) (C_p : ℕ),
      (∀ e : ℕ, 1 ≤ e → (e : ℤ_[p]) ∉ centers) ∧
      ∀ (n e varrho : ℕ), 1 ≤ e → (∀ c ∈ centers, ((e : ℤ_[p]) - c).valuation ≤ varrho) →
        Nat.card (QuotSMulTop (twistRingEquiv (u₀ ^ (-(e : ℤ))).2 (omegaSeries p ℤ_[p] n)) M) ≤
          p ^ (TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M * n + C_p * varrho + C_p) := by
  classical
  have _ : Module.Finite ℤ_[p]⟦X⟧ M :=
    let ⟨s, hs⟩ := hMfin
    ⟨s, eq_top_iff.mpr fun x _ ↦
      Submodule.span_le_restrictScalars ℤ_[p] ℤ_[p]⟦X⟧ (s : Set M) (hs ▸ Submodule.mem_top)⟩
  obtain ⟨hM_tors, hμ⟩ :=
    (Iwasawa.module_finite_iff_isTorsion_and_muInvariant_eq_zero (M := M)).mp hMfin
  obtain ⟨b, F, m, hFm, f, hf⟩ :=
    (Iwasawa.isTorsion_and_muInvariant_eq_zero_iff_exists_isPseudoIsomorphism (M := M)).mp
      ⟨hM_tors, hμ⟩
  obtain ⟨hker_fin, hcoker_fin⟩ := (TauCeti.Iwasawa.isPseudoIsomorphism_iff_finite
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing).mp hf
  let Block (j : Fin b) := ℤ_[p]⟦X⟧ ⧸ Ideal.span {((F j ^ m j : ℤ_[p][X]) : ℤ_[p]⟦X⟧)}
  let E := ∀ j : Fin b, Block j
  have _ : Finite (LinearMap.ker f) := hker_fin
  have _ : Finite (E ⧸ LinearMap.range f) := hcoker_fin
  have hlam_eq : TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M =
      ∑ j : Fin b, (F j ^ m j).natDegree := by
    rw [hf.lambdaInvariant_eq, TauCeti.Iwasawa.lambdaInvariant_pi]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TauCeti.Iwasawa.lambdaInvariant_quotient_span_pow (hFm j).1 (hFm j).2.1 (m j),
      (hFm j).1.monic.natDegree_pow]
  have hfin_block : ∀ (j : Fin b) (n e : ℕ), 1 ≤ e →
      Finite (QuotSMulTop (twistRingEquiv (u₀ ^ (-(e : ℤ))).2 (omegaSeries p ℤ_[p] n))
        (Block j)) := fun j n e he ↦ by
    let g := twistRingEquiv (u₀ ^ (-(e : ℤ))).2 (omegaSeries p ℤ_[p] n)
    have hfinE : Finite (QuotSMulTop g E) :=
      (TauCeti.finite_quotSMulTop_iff_of_finite_ker_of_finite_coker g f).mp (hfin n e he)
    exact (PaperLib.Iwasawa.ElementaryBlockOrder.finite_quotSMulTop_pi_iff g Block).mp hfinE j
  choose cenJ CJ havoidJ hboundJ using fun j : Fin b ↦
    block_center_avoid_bound hp2 u₀ hu₀ ((hFm j).1.pow (m j)) (hfin_block j)
  let centers : Finset ℤ_[p] := Finset.univ.biUnion cenJ
  have havoid : ∀ e : ℕ, 1 ≤ e → (e : ℤ_[p]) ∉ centers := fun e he hmem ↦ by
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hmem
    exact havoidJ j e he hj
  let Mker : ℕ := Nat.card (LinearMap.ker f)
  have hMker_le : Mker ≤ p ^ Mker := (Nat.lt_pow_self hp.out.one_lt).le
  let C_p : ℕ := Mker + ∑ j : Fin b, CJ j
  refine ⟨centers, C_p, havoid, fun n e varrho he hvarrho ↦ ?_⟩
  let g := twistRingEquiv (u₀ ^ (-(e : ℤ))).2 (omegaSeries p ℤ_[p] n)
  have hE_tors_bot : Submodule.torsionBy ℤ_[p]⟦X⟧ E g = ⊥ :=
    (PaperLib.Iwasawa.ElementaryBlockOrder.torsionBy_pi_eq_bot_iff g Block).mpr fun j ↦ by
      have HWj := ((hFm j).1.pow (m j)).isWeierstrassFactorizationAt
      exact (HWj.torsionBy_eq_bot_iff g).mpr
        ((HWj.finite_quotSMulTop_iff g).mp (hfin_block j n e he))
  have _ : Subsingleton (Submodule.torsionBy ℤ_[p]⟦X⟧ E g) :=
    Submodule.subsingleton_iff_eq_bot.mpr hE_tors_bot
  have hMtors_le : Nat.card (Submodule.torsionBy ℤ_[p]⟦X⟧ M g) ≤ Mker := by
    let incl : Submodule.torsionBy ℤ_[p]⟦X⟧ M g → LinearMap.ker f := fun z ↦
      ⟨z.1, LinearMap.mem_ker.mpr <| by
        have hfz : f z.1 ∈ Submodule.torsionBy ℤ_[p]⟦X⟧ E g := by
          rw [Submodule.mem_torsionBy_iff, ← map_smul,
            (Submodule.mem_torsionBy_iff _ _).mp z.2, map_zero]
        exact (Submodule.mem_bot ℤ_[p]⟦X⟧).mp (hE_tors_bot ▸ hfz)⟩
    exact Nat.card_le_card_of_injective incl
      fun a b hab ↦ Subtype.ext (congrArg (fun z : LinearMap.ker f ↦ z.1) hab)
  have heuler := TauCeti.natCard_quotSMulTop_mul_natCard_torsionBy_of_finite_ker_of_finite_coker g f
  rw [Nat.card_unique (α := Submodule.torsionBy ℤ_[p]⟦X⟧ E g), mul_one] at heuler
  have hle_M : Nat.card (QuotSMulTop g M) ≤ Mker * Nat.card (QuotSMulTop g E) := by
    rw [heuler, mul_comm]
    exact Nat.mul_le_mul_right _ hMtors_le
  have hcardE : Nat.card (QuotSMulTop g E) = ∏ j : Fin b, Nat.card (QuotSMulTop g (Block j)) :=
    PaperLib.Iwasawa.ElementaryBlockOrder.natCard_quotSMulTop_pi g Block
  have hprod_le : ∏ j : Fin b, Nat.card (QuotSMulTop g (Block j)) ≤
      ∏ j : Fin b, p ^ ((F j ^ m j).natDegree * n + CJ j * varrho + CJ j) :=
    Finset.prod_le_prod fun j _ ↦ hboundJ j n e varrho he fun c hc ↦
      hvarrho c (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hc⟩)
  rw [Finset.prod_pow_eq_pow_sum] at hprod_le
  have hsum_eq : (∑ j : Fin b, ((F j ^ m j).natDegree * n + CJ j * varrho + CJ j)) =
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M * n + (∑ j : Fin b, CJ j) * varrho +
        ∑ j : Fin b, CJ j := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      hlam_eq]
  rw [hsum_eq] at hprod_le
  have hmul_M : Nat.card (QuotSMulTop g M) ≤
      p ^ (Mker + (TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M * n +
        (∑ j : Fin b, CJ j) * varrho + ∑ j : Fin b, CJ j)) :=
    (hle_M.trans (hcardE ▸ Nat.mul_le_mul hMker_le hprod_le)).trans_eq (pow_add _ _ _).symm
  refine hmul_M.trans (Nat.pow_le_pow_right hp.out.pos ?_)
  have hmul_c : (∑ j : Fin b, CJ j) * varrho ≤ C_p * varrho :=
    Nat.mul_le_mul_right varrho (Nat.le_add_left _ Mker)
  have hadd_c : Mker + ∑ j : Fin b, CJ j = C_p := rfl
  omega

end WeierstrassCenterIsolation

/-! ### 4. Rank-$2$ and Rank-$3$ $\mu = 0$ Ground Realizations and Sharpness Witnesses -/

section GroundRealizations

/-- Admissibility predicate for an odd higher-rank Weierstrass center-avoidance slope
$(p, \lambda, u_0)$: $3 \le p$, $2 \le \lambda$, and $u_0 \ne 1$
(`\label{def:svt-wca-center-config}`). -/
@[expose]
def IsAvoidSlope (p : ℕ) [Fact p.Prime] (lam : ℕ) (u₀ : principalUnits ℤ_[p]) : Prop :=
  3 ≤ p ∧ 2 ≤ lam ∧ u₀ ≠ 1

private theorem coeff_zero_twistPoly_eisenstein_pow_ne_zero {p d : ℕ} [Fact p.Prime] (hd : 2 ≤ d)
    (w : principalUnits ℤ_[p]) :
    (twistPoly w (X ^ d - C (p : ℤ_[p]))).coeff 0 ≠ 0 := by
  rw [coeff_zero_eq_eval_zero, twistPoly_def, eval_mul, eval_C, eval_comp, eval_add, eval_mul,
    eval_C, eval_C, eval_X, mul_zero, add_zero, eval_sub, eval_pow, eval_X, eval_C]
  refine mul_ne_zero (Units.ne_zero _) (sub_ne_zero.mpr fun heq ↦ ?_)
  have hp_ne : (p : ℤ_[p]) ≠ 0 := PadicInt.prime_p.ne_zero
  let a : ℤ_[p] := (((w⁻¹).1 : ℤ_[p]ˣ) : ℤ_[p]) - 1
  change a ^ d = (p : ℤ_[p]) at heq
  have ha_ne : a ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by omega)] at heq
    exact hp_ne heq.symm
  have hval := congrArg PadicInt.valuation heq
  rw [PadicInt.valuation_pow, PadicInt.valuation_p] at hval
  have h1 : 1 ≤ a.valuation := by
    rw [← PadicInt.mem_span_pow_iff_le_valuation _ ha_ne 1, pow_one,
      ← PadicInt.maximalIdeal_eq_span_p]
    exact coe_sub_one_mem_maximalIdeal w⁻¹
  have hge2 : 2 ≤ d * a.valuation := le_trans hd (Nat.le_mul_of_pos_right d (by omega))
  omega

/-- **Unconditional rank-$2$ and rank-$3$ Eisenstein center-avoidance realizations**
($X^d - p$ for $d \in \{2, 3\}$ and $p \ge 5$, `\label{thm:svt-wca-ground-realizations}`). -/
theorem eisenstein_center_avoid {p d : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (hd2 : 2 ≤ d) (hd3 : d ≤ 3) :
    TauCeti.Iwasawa.lambdaInvariant ℤ_[p]
        (ℤ_[p]⟦X⟧ ⧸ Ideal.span {((X ^ d - C (p : ℤ_[p]) : ℤ_[p][X]) : ℤ_[p]⟦X⟧)}) = d ∧
      ∃ (centers : Finset ℤ_[p]) (C_p : ℕ), (∀ e : ℕ, 1 ≤ e → (e : ℤ_[p]) ∉ centers) ∧
        ∀ (n e varrho : ℕ), 1 ≤ e → (∀ c ∈ centers, ((e : ℤ_[p]) - c).valuation ≤ varrho) →
          Finite (QuotSMulTop
            (twistRingEquiv ((padicOneAddP p) ^ (-(e : ℤ))).2 (omegaSeries p ℤ_[p] n))
            (ℤ_[p]⟦X⟧ ⧸ Ideal.span {((X ^ d - C (p : ℤ_[p]) : ℤ_[p][X]) : ℤ_[p]⟦X⟧)})) ∧
          Nat.card (QuotSMulTop
            (twistRingEquiv ((padicOneAddP p) ^ (-(e : ℤ))).2 (omegaSeries p ℤ_[p] n))
            (ℤ_[p]⟦X⟧ ⧸ Ideal.span {((X ^ d - C (p : ℤ_[p]) : ℤ_[p][X]) : ℤ_[p]⟦X⟧)})) ≤
              p ^ (d * n + C_p * varrho + C_p) := by
  let Pd : ℤ_[p][X] := X ^ d - C (p : ℤ_[p])
  let Md := ℤ_[p]⟦X⟧ ⧸ Ideal.span {(Pd : ℤ_[p]⟦X⟧)}
  have hd_pos : 0 < d := by omega
  have hd_ne : d ≠ 0 := by omega
  have hEis : Pd.IsEisensteinAt (maximalIdeal ℤ_[p]) :=
    TauCeti.isEisensteinAt_X_pow_sub_C_of_irreducible PadicInt.irreducible_p hd_pos
  have hmo : Pd.Monic := monic_X_pow_sub_C (p : ℤ_[p]) hd_ne
  have hdeg : Pd.natDegree = d := natDegree_X_pow_sub_C (n := d) (a := (p : ℤ_[p]))
  have hirr : Irreducible Pd :=
    hEis.irreducible (Ideal.IsMaximal.isPrime inferInstance) hmo.isPrimitive (by omega)
  have hdist : Pd.IsDistinguishedAt (maximalIdeal ℤ_[p]) := ⟨hEis.isWeaklyEisensteinAt, hmo⟩
  have _ : Module.Finite ℤ_[p] Md := hdist.isWeierstrassFactorizationAt.finite_quotient
  have hlam : TauCeti.Iwasawa.lambdaInvariant ℤ_[p] Md = d := by
    have h1 := TauCeti.Iwasawa.lambdaInvariant_quotient_span_pow hdist hirr 1
    rwa [pow_one, one_mul, hdeg] at h1
  have hfin_all : ∀ (n e : ℕ), 1 ≤ e →
      Finite (QuotSMulTop
        (twistRingEquiv ((padicOneAddP p) ^ (-(e : ℤ))).2 (omegaSeries p ℤ_[p] n)) Md) := by
    intro n e _
    let w := (padicOneAddP p) ^ (-(e : ℤ))
    rw [(twistedBlockEquiv w (omegaSeries p ℤ_[p] n) Pd).toEquiv.finite_iff]
    have hQw := isDistinguishedAt_twistPoly w hdist
    have hQw_deg : (twistPoly w Pd).natDegree = d :=
      (monic_and_natDegree_twistPoly w hmo).2.trans hdeg
    have hc0_ne : (twistPoly w Pd).coeff 0 ≠ 0 :=
      coeff_zero_twistPoly_eisenstein_pow_ne_zero hd2 w
    obtain ⟨hfin0, _, _⟩ := natCard_quotSMulTop_omegaSeries_zero_padicInt hQw hc0_ne
    by_cases hlt_p : d < p - 1
    · have hlt : (twistPoly w Pd).natDegree < p - 1 := hQw_deg ▸ hlt_p
      exact (natCard_quotSMulTop_omegaSeries_padicInt_of_natDegree_lt hQw hlt hc0_ne n).1
    · have hp5 : p = 5 := by omega
      have hd3_eq : d = 3 := by omega
      have hn0 : ultrametricLayerThreshold p (ramificationIndex p ℤ_[p])
          (twistPoly w Pd).natDegree ≤ 0 := by
        rw [ramificationIndex_padicInt p, hQw_deg, hp5, hd3_eq]
        exact le_of_eq (ultrametricLayerThreshold_one_eq_zero_of_lt (p := 5) (lam := 3) (by decide))
      exact (natCard_quotSMulTop_omegaSeries_of_ultrametricLayerThreshold_le hQw hn0 hfin0
        (Nat.zero_le n)).1
  obtain ⟨centers, C_p, havoid, hbd⟩ :=
    muZero_center_avoid_bound (by omega) (padicOneAddP p) (padicOneAddP_ne_one p) Md hfin_all
  rw [hlam] at hbd
  exact ⟨hlam, centers, C_p, havoid,
    fun n e varrho he hv ↦ ⟨hfin_all n e he, hbd n e varrho he hv⟩⟩

/-- **Closed positive center-avoidance slope witnesses at $p = 3$ and $p = 5$**
(`\label{thm:svt-wca-ground-realizations}`). -/
theorem isAvoidSlope_three_and_five :
    IsAvoidSlope 3 2 (padicOneAddP 3) ∧ IsAvoidSlope 5 3 (padicOneAddP 5) :=
  ⟨⟨le_rfl, le_rfl, padicOneAddP_ne_one 3⟩, ⟨by decide, by decide, padicOneAddP_ne_one 5⟩⟩

/-- **Closed negative witnesses refuting $u_0 = 1$ and $\lambda = 1$**
(`\label{thm:svt-wca-ground-realizations}`). -/
theorem not_isAvoidSlope_one :
    ¬ IsAvoidSlope 5 2 1 ∧ ¬ IsAvoidSlope 5 1 (padicOneAddP 5) :=
  ⟨fun h ↦ h.2.2 rfl, fun h ↦ absurd h.2.1 (by decide)⟩

end GroundRealizations

end PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.WeierstrassCenterAvoid
