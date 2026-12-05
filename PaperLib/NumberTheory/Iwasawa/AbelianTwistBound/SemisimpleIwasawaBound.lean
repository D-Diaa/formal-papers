/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.EisensteinCongruence

import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.Iwasawa.EtaleSelmer.ShafarevichEnlargementInvariance
import PaperLib.NumberTheory.Iwasawa.BernoulliRegularity
import PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.TateShafarevichEnlarge
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Surjectivity
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.Polynomial.Cyclotomic.PrimePow

/-!
# Complementary-Parity Splitting and $S$-Invariance of `plusTateShafarevich`

This module defines the complementary `-1`-conjugation-pullback submodule `minusTateShafarevich`
and establishes two structural results for `plusTateShafarevich` over CM number fields:

1. For every odd prime $\ell \ne 2$, CM number field $E$, $S \supseteq S_\ell(E)$, and
   $e \in \mathbb{N}$, `plusTateShafarevich` and `minusTateShafarevich` have trivial intersection,
   admit an injective $\mathbb{Z}_\ell$-linear map from their product into
   `tateShafarevichPadicMod`, and satisfy length superadditivity.
2. For every prime $\ell$, CM number field $E$, $e \ge 1$, and
   $S_\ell(E) \subseteq S_1 \subseteq S_2$, inflation induces a $\mathbb{Z}_\ell$-linear
   equivalence between `plusTateShafarevich` for $S_1$ and $S_2$, preserving finiteness and
   $\mathbb{Z}_\ell$-module length unconditionally.

## Main declarations

* `minusTateShafarevich`: the complementary `-1`-conjugation-pullback $\mathbb{Z}_\ell$-submodule
  of `tateShafarevichPadicMod`.
* `plus_inf_minus_eq_bot_and_length_add_le`: disjointness of `plusTateShafarevich` and
  `minusTateShafarevich`, injectivity of their sum map, and $\mathbb{Z}_\ell$-length
  superadditivity for odd primes $\ell$.
* `plusTateShafarevich_enlarge_linearEquiv_unconditional`: unconditional $S$-enlargement
  $\mathbb{Z}_\ell$-linear equivalence, finiteness equivalence, and length invariance for
  `plusTateShafarevich` when $e \ge 1$.

## References

* C. Soulé, *K-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*,
  Invent. Math. **55** (1979), 251–295.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM **83**, Springer (1997),
  Ch. 4, 7, 13–15, doi:10.1007/978-1-4612-1934-7.
-/

public section

noncomputable section

open Finset Function Ideal IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IntermediateField
  NumberField PaperLib PaperLib.NumberTheory.Automorphic.CongruenceIdeal
  PaperLib.NumberTheory.Iwasawa PaperLib.NumberTheory.Iwasawa.EtaleSelmer
  PaperLib.NumberTheory.Iwasawa.BernoulliRegularity
  PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.TateShafarevichEnlarge TauCeti
  TauCeti.ContCohomology
open scoped BigOperators NumberField Pointwise TensorProduct Topology WithZero
  PaperLib.NumberTheory.Iwasawa PaperLib.NumberTheory.Iwasawa.EtaleSelmer

namespace PaperLib.NumberTheory.Iwasawa.AbelianTwistBound

open Iwasawa.CyclotomicTwist.ModPowTateTwist in
attribute [local instance] instAddCommGroup instTopologicalSpace instDiscreteTopology
  instIsTopologicalAddGroup CyclotomicTwist.ModPowTateTwist.instFinite instSubsingletonZero
  instSMulPadicInt instModulePadicInt instContinuousSMulPadicInt instSMulG instDistribMulActionG
  instSMulCommClassGPadicInt instContinuousSMulG

/-! ### 1. Local Ring Unit Helper -/

section UnramifiedBocksteinAndMasterBounds


private lemma isUnit_one_sub_mul_pow_irreducible {O : Type*} [CommRing O] [IsLocalRing O]
    {ϖ c : O} (hϖ : Irreducible ϖ) {k : ℕ} (hk : 0 < k) : IsUnit (1 - c * ϖ ^ k) := by
  have hmem : ϖ ∈ IsLocalRing.maximalIdeal O := by
    by_contra h; exact hϖ.not_isUnit (IsLocalRing.notMem_maximalIdeal.mp h)
  have hp := Ideal.mul_mem_left (IsLocalRing.maximalIdeal O) c
    ((IsLocalRing.maximalIdeal O).pow_mem_of_mem hmem k hk)
  rw [← IsLocalRing.notMem_maximalIdeal]; intro h
  exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top
    (Ideal.eq_top_of_isUnit_mem _ (by simpa only [sub_add_cancel] using Ideal.add_mem _ h hp)
      isUnit_one)


end UnramifiedBocksteinAndMasterBounds

/-! ### 2. Complementary-Parity `plusTateShafarevich` Disjointness and $S$-Invariance -/

section ComplementaryParityAndFitting

/-- Complementary `-1`-conjugation-pullback $\mathbb{Z}_\ell$-submodule of
`tateShafarevichPadicMod ℓ E S hSℓ (-e)` (partner to `plusTateShafarevich`). -/
@[expose]
def minusTateShafarevich (ℓ : ℕ) [Fact ℓ.Prime] (E : Type*) [Field E] [NumberField E]
    [IsCMField E] (S : Set (HeightOneSpectrum (𝓞 E)))
    (hSℓ : CongruenceIdeal.primesAboveSet E ℓ ⊆ S) (e : ℕ) :
    Submodule ℤ_[ℓ] (tateShafarevichPadicMod ℓ E S hSℓ (-(e : ℤ))) :=
  LinearMap.ker ((cmConjGalH1 ℓ E e + LinearMap.id).comp
    (galInflationLinearMap ℓ E S hSℓ (-(e : ℤ))))

/-- **Complementary-Parity Disjointness and Length Superadditivity for ALL CM Number Fields**:
for every odd prime $\ell \ne 2$, CM field $E$, $S \supseteq S_\ell(E)$, and $e \in \mathbb{N}$:
`plus ⊓ minus = ⊥`, addition `plus × minus →ₗ[ℤ_[ℓ]] tateShafarevichPadicMod` is injective, and
`length(plus) + length(minus) ≤ length(tateShafarevichPadicMod)`. -/
theorem plus_inf_minus_eq_bot_and_length_add_le {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (E : Type*) [Field E] [NumberField E] [IsCMField E]
    (S : Set (HeightOneSpectrum (𝓞 E))) (hSℓ : CongruenceIdeal.primesAboveSet E ℓ ⊆ S) (e : ℕ) :
    plusTateShafarevich ℓ E S hSℓ e ⊓ minusTateShafarevich ℓ E S hSℓ e = ⊥ ∧
      (∃ f : (plusTateShafarevich ℓ E S hSℓ e × minusTateShafarevich ℓ E S hSℓ e) →ₗ[ℤ_[ℓ]]
          tateShafarevichPadicMod ℓ E S hSℓ (-(e : ℤ)), Function.Injective f) ∧
      Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e) +
          Module.length ℤ_[ℓ] (minusTateShafarevich ℓ E S hSℓ e) ≤
        Module.length ℤ_[ℓ] (tateShafarevichPadicMod ℓ E S hSℓ (-(e : ℤ))) := by
  have h2u : IsUnit (2 : ℤ_[ℓ]) := PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
    (hℓ.out.coprime_iff_not_dvd.mpr fun hd ↦
      hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ.out Nat.prime_two).mp hd)))
  have hdisj : plusTateShafarevich ℓ E S hSℓ e ⊓ minusTateShafarevich ℓ E S hSℓ e = ⊥ := by
    rw [eq_bot_iff]; rintro x ⟨hp, hm⟩
    have h1 := mem_plusTateShafarevich_iff.mp hp
    have h2 : cmConjGalH1 ℓ E e (galInflationLinearMap ℓ E S hSℓ (-(e : ℤ)) x) =
        -galInflationLinearMap ℓ E S hSℓ (-(e : ℤ)) x := by
      change x ∈ LinearMap.ker _ at hm
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
        add_eq_zero_iff_eq_neg] at hm; exact hm
    have h2z : (2 : ℤ_[ℓ]) • galInflationLinearMap ℓ E S hSℓ (-(e : ℤ)) x = 0 := by
      rw [two_smul]; nth_rw 1 [← h1, h2]
      exact neg_add_cancel (galInflationLinearMap ℓ E S hSℓ (-(e : ℤ)) x)
    rw [Submodule.mem_bot]
    exact galInflationLinearMap_injective ℓ E S hSℓ (-(e : ℤ)) <| by
      rw [map_zero]; exact h2u.smul_eq_zero.mp h2z
  let f : (plusTateShafarevich ℓ E S hSℓ e × minusTateShafarevich ℓ E S hSℓ e) →ₗ[ℤ_[ℓ]]
      tateShafarevichPadicMod ℓ E S hSℓ (-(e : ℤ)) :=
    (plusTateShafarevich ℓ E S hSℓ e).subtype.coprod (minusTateShafarevich ℓ E S hSℓ e).subtype
  have hf_inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hker
    have hab : a + b = 0 := hker
    have ha0 : a = 0 := (Submodule.mem_bot ℤ_[ℓ]).mp
      (hdisj ▸ ⟨ha, (eq_neg_of_add_eq_zero_left hab).symm ▸ neg_mem hb⟩)
    exact Prod.ext (Subtype.ext ha0) (Subtype.ext (by rwa [ha0, zero_add] at hab))
  have hlen_prod : Module.length ℤ_[ℓ]
      (plusTateShafarevich ℓ E S hSℓ e × minusTateShafarevich ℓ E S hSℓ e) =
      Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S hSℓ e) +
        Module.length ℤ_[ℓ] (minusTateShafarevich ℓ E S hSℓ e) := by
    rw [add_comm]
    exact Module.length_eq_add_of_exact (LinearMap.inr ℤ_[ℓ] _ _) (LinearMap.fst ℤ_[ℓ] _ _)
      LinearMap.inr_injective LinearMap.fst_surjective
      (LinearMap.exact_iff.mpr (by ext ⟨_, _⟩; simp [LinearMap.mem_ker, LinearMap.mem_range,
        eq_comm]))
  exact ⟨hdisj, ⟨f, hf_inj⟩, hlen_prod ▸ Module.length_le_of_injective f hf_inj⟩

private def congruenceToSRamifiedH1 {ℓ : ℕ} [Fact ℓ.Prime] {E : Type*} [Field E] [NumberField E]
    (S : Set (HeightOneSpectrum (𝓞 E))) (hSℓ : CongruenceIdeal.primesAboveSet E ℓ ⊆ S)
    (hS' : Iwasawa.primesAboveSet E ℓ ⊆ S) (j : ℤ) :
    ContCohomology.H1 (CongruenceIdeal.unramifiedOutsideGaloisGroup E S)
        (CongruenceIdeal.DivisiblePadicTateTwist
          (CongruenceIdeal.unramifiedOutsideCyclotomicChar ℓ E S hSℓ) j) ≃+
      ContCohomology.H1 (sRamifiedGaloisGroup E S)
        (Iwasawa.DivisiblePadicTateTwist (sRamifiedCyclotomicChar ℓ E S hS') j) :=
  let hEq : CongruenceIdeal.unramifiedOutsideMaximalField E S = maximalUnramifiedField E S :=
    CongruenceIdeal.unramifiedOutsideMaximalField_def E S
  let rF := subextResHom hEq.le; let rB := subextResHom hEq.ge
  have hrF (σ : Field.absoluteGaloisGroup E) :
      rF (sRamifiedMk E S σ) = CongruenceIdeal.unramifiedOutsideMk E S σ := by
    rw [sRamifiedMk_apply, subextResHom_restrictNormal hEq.le (σ : Gal(AlgebraicClosure E/E)),
      ← CongruenceIdeal.unramifiedOutsideMk_apply]
  have hrB (σ : Field.absoluteGaloisGroup E) :
      rB (CongruenceIdeal.unramifiedOutsideMk E S σ) = sRamifiedMk E S σ := by
    rw [CongruenceIdeal.unramifiedOutsideMk_apply,
      subextResHom_restrictNormal hEq.ge (σ : Gal(AlgebraicClosure E/E)), ← sRamifiedMk_apply]
  let eG : sRamifiedGaloisGroup E S ≃ₜ* CongruenceIdeal.unramifiedOutsideGaloisGroup E S :=
    { toFun := rF, invFun := rB, map_mul' := rF.map_mul, continuous_toFun := rF.continuous
      continuous_invFun := rB.continuous
      left_inv := fun g ↦ let ⟨σ, h⟩ := surjective_sRamifiedMk E S g
        h ▸ (congrArg rB (hrF σ)).trans (hrB σ)
      right_inv := fun g ↦ let ⟨σ, h⟩ := CongruenceIdeal.surjective_unramifiedOutsideMk E S g
        h ▸ (congrArg rF (hrB σ)).trans (hrF σ) }
  explicitMap1Equiv _ _ _ _ eG
    ⟨⟨fun x ↦ ⟨x.val⟩, fun x ↦ ⟨x.val⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    continuous_of_discreteTopology continuous_of_discreteTopology fun g x ↦ by
      obtain ⟨σ, rfl⟩ := surjective_sRamifiedMk E S g; apply Iwasawa.DivisiblePadicTateTwist.ext
      change ((CongruenceIdeal.unramifiedOutsideCyclotomicChar ℓ E S hSℓ (eG _) ^ j : ℤ_[ℓ]ˣ) :
        ℤ_[ℓ]) • x.val = ((sRamifiedCyclotomicChar ℓ E S hS' _ ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • x.val
      rw [show eG (sRamifiedMk E S σ) = CongruenceIdeal.unramifiedOutsideMk E S σ from hrF σ,
        CongruenceIdeal.unramifiedOutsideCyclotomicChar_mk, sRamifiedCyclotomicChar_mk]

private lemma congruenceToSRamifiedH1_mk {ℓ : ℕ} [Fact ℓ.Prime] {E : Type*} [Field E]
    [NumberField E] (S : Set (HeightOneSpectrum (𝓞 E)))
    (hSℓ : CongruenceIdeal.primesAboveSet E ℓ ⊆ S) (hS' : Iwasawa.primesAboveSet E ℓ ⊆ S) (j : ℤ)
    (c : ContCohomology.Z1 (CongruenceIdeal.unramifiedOutsideGaloisGroup E S)
      (CongruenceIdeal.DivisiblePadicTateTwist
        (CongruenceIdeal.unramifiedOutsideCyclotomicChar ℓ E S hSℓ) j)) :
    ∃ c' : ContCohomology.Z1 (sRamifiedGaloisGroup E S)
        (Iwasawa.DivisiblePadicTateTwist (sRamifiedCyclotomicChar ℓ E S hS') j),
      congruenceToSRamifiedH1 S hSℓ hS' j (QuotientAddGroup.mk c) = QuotientAddGroup.mk c' ∧
      ∀ σ : Field.absoluteGaloisGroup E,
        (c'.1 (sRamifiedMk E S σ)).val =
          (c.1 (CongruenceIdeal.unramifiedOutsideMk E S σ)).val := by
  have hEq : CongruenceIdeal.unramifiedOutsideMaximalField E S = maximalUnramifiedField E S :=
    CongruenceIdeal.unramifiedOutsideMaximalField_def E S
  have hrF (σ : Field.absoluteGaloisGroup E) :
      subextResHom hEq.le (sRamifiedMk E S σ) = CongruenceIdeal.unramifiedOutsideMk E S σ := by
    rw [sRamifiedMk_apply, subextResHom_restrictNormal hEq.le (σ : Gal(AlgebraicClosure E/E)),
      ← CongruenceIdeal.unramifiedOutsideMk_apply]
  refine ⟨cocyclesMap1 _ _ _ _ (subextResHom hEq.le) ⟨⟨fun x ↦ ⟨x.val⟩, rfl⟩, fun _ _ ↦ rfl⟩
    continuous_of_discreteTopology (fun g x ↦ by
      obtain ⟨σ, rfl⟩ := surjective_sRamifiedMk E S g; apply Iwasawa.DivisiblePadicTateTwist.ext
      change ((CongruenceIdeal.unramifiedOutsideCyclotomicChar ℓ E S hSℓ
        (subextResHom hEq.le _) ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • x.val =
        ((sRamifiedCyclotomicChar ℓ E S hS' _ ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • x.val
      rw [hrF σ, CongruenceIdeal.unramifiedOutsideCyclotomicChar_mk, sRamifiedCyclotomicChar_mk]) c,
    ?_, fun σ ↦ by rw [cocyclesMap1_apply]; exact congrArg (fun u ↦ (c.1 u).val) (hrF σ)⟩
  dsimp only [congruenceToSRamifiedH1]
  rw [explicitMap1Equiv_apply]; exact explicitMap1_mk _ _ _ _ _ _ _ _ c

private lemma congruenceToSRamifiedH1_mem_iff {ℓ : ℕ} [Fact ℓ.Prime] {E : Type*} [Field E]
    [NumberField E] (S : Set (HeightOneSpectrum (𝓞 E)))
    (hSℓ : CongruenceIdeal.primesAboveSet E ℓ ⊆ S) (hS' : Iwasawa.primesAboveSet E ℓ ⊆ S) (j : ℤ)
    (x : ContCohomology.H1 (CongruenceIdeal.unramifiedOutsideGaloisGroup E S)
      (CongruenceIdeal.DivisiblePadicTateTwist
        (CongruenceIdeal.unramifiedOutsideCyclotomicChar ℓ E S hSℓ) j)) :
    x ∈ CongruenceIdeal.unramifiedOutsideTateShafarevich ℓ E S hSℓ j ↔
      congruenceToSRamifiedH1 S hSℓ hS' j x ∈ sRamifiedTateShafarevich ℓ E S hS' j := by
  induction x using QuotientAddGroup.induction_on with | _ c =>
  obtain ⟨c', hc', hval'⟩ := congruenceToSRamifiedH1_mk S hSℓ hS' j c
  rw [CongruenceIdeal.mem_unramifiedOutsideTateShafarevich_iff, SelmerStructure.mem_selmerGroup_iff]
  refine forall_congr' fun v ↦ ?_; change _ = 0 ↔ _ = 0
  rw [hc', SelmerStructure.localization_eq_explicitMap1, explicitMap1_mk, explicitMap1_mk,
    H1pi_eq_zero_iff, H1pi_eq_zero_iff, mem_B1_iff, mem_B1_iff]
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨⟨m.val⟩, fun g ↦ Iwasawa.DivisiblePadicTateTwist.ext ?_⟩,
    fun ⟨m, hm⟩ ↦ ⟨⟨m.val⟩, fun g ↦ CongruenceIdeal.DivisiblePadicTateTwist.ext ?_⟩⟩
  · have h1 := congrArg CongruenceIdeal.DivisiblePadicTateTwist.val (hm g)
    rw [cocyclesMap1_apply] at h1; rw [cocyclesMap1_apply]; exact h1.trans (hval' _).symm
  · have h1 := congrArg Iwasawa.DivisiblePadicTateTwist.val (hm g)
    rw [cocyclesMap1_apply] at h1; rw [cocyclesMap1_apply]; exact h1.trans (hval' _)

private lemma unramifiedOutsideMaximalField_le {E : Type*} [Field E]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 E))} (hS : S₁ ⊆ S₂) :
    CongruenceIdeal.unramifiedOutsideMaximalField E S₁ ≤
      CongruenceIdeal.unramifiedOutsideMaximalField E S₂ :=
  (CongruenceIdeal.unramifiedOutsideMaximalField_def E S₁).le.trans
    ((unramifiedOutsideMaximalField_mono hS).trans
      (CongruenceIdeal.unramifiedOutsideMaximalField_def E S₂).symm.le)

private lemma subextResHom_unramifiedOutsideMk {E : Type*} [Field E]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 E))} (hS : S₁ ⊆ S₂) (σ : Field.absoluteGaloisGroup E) :
    subextResHom (unramifiedOutsideMaximalField_le hS)
      (CongruenceIdeal.unramifiedOutsideMk E S₂ σ) =
      CongruenceIdeal.unramifiedOutsideMk E S₁ σ := by
  rw [CongruenceIdeal.unramifiedOutsideMk_apply,
    subextResHom_restrictNormal _ (σ : Gal(AlgebraicClosure E/E)),
    ← CongruenceIdeal.unramifiedOutsideMk_apply]

private lemma inflCongruenceH1_equivar {ℓ : ℕ} [Fact ℓ.Prime] {E : Type*} [Field E] [NumberField E]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 E))} (hS₁ℓ : CongruenceIdeal.primesAboveSet E ℓ ⊆ S₁)
    (hS : S₁ ⊆ S₂) (j : ℤ) (g : CongruenceIdeal.unramifiedOutsideGaloisGroup E S₂)
    (x : CongruenceIdeal.DivisiblePadicTateTwist
      (CongruenceIdeal.unramifiedOutsideCyclotomicChar ℓ E S₁ hS₁ℓ) j) :
    (⟨((subextResHom (unramifiedOutsideMaximalField_le hS) g) • x).val⟩ :
      CongruenceIdeal.DivisiblePadicTateTwist
        (CongruenceIdeal.unramifiedOutsideCyclotomicChar ℓ E S₂ (hS₁ℓ.trans hS)) j) =
      g • ⟨x.val⟩ := CongruenceIdeal.DivisiblePadicTateTwist.ext <| by
  obtain ⟨σ, rfl⟩ := CongruenceIdeal.surjective_unramifiedOutsideMk E S₂ g
  change ((CongruenceIdeal.unramifiedOutsideCyclotomicChar ℓ E S₁ hS₁ℓ
    (subextResHom (unramifiedOutsideMaximalField_le hS) _) ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • x.val =
    ((CongruenceIdeal.unramifiedOutsideCyclotomicChar ℓ E S₂ (hS₁ℓ.trans hS) _ ^ j : ℤ_[ℓ]ˣ) :
      ℤ_[ℓ]) • x.val
  rw [subextResHom_unramifiedOutsideMk hS σ,
    CongruenceIdeal.unramifiedOutsideCyclotomicChar_mk,
    CongruenceIdeal.unramifiedOutsideCyclotomicChar_mk]

private def inflCongruenceH1 {ℓ : ℕ} [Fact ℓ.Prime] {E : Type*} [Field E] [NumberField E]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 E))} (hS₁ℓ : CongruenceIdeal.primesAboveSet E ℓ ⊆ S₁)
    (hS : S₁ ⊆ S₂) (j : ℤ) :
    ContCohomology.H1 (CongruenceIdeal.unramifiedOutsideGaloisGroup E S₁)
        (CongruenceIdeal.DivisiblePadicTateTwist
          (CongruenceIdeal.unramifiedOutsideCyclotomicChar ℓ E S₁ hS₁ℓ) j) →+
      ContCohomology.H1 (CongruenceIdeal.unramifiedOutsideGaloisGroup E S₂)
        (CongruenceIdeal.DivisiblePadicTateTwist
          (CongruenceIdeal.unramifiedOutsideCyclotomicChar ℓ E S₂ (hS₁ℓ.trans hS)) j) :=
  explicitMap1 _ _ _ _ (subextResHom (unramifiedOutsideMaximalField_le hS))
    ⟨⟨fun x ↦ ⟨x.val⟩, rfl⟩, fun _ _ ↦ rfl⟩ continuous_of_discreteTopology
    (inflCongruenceH1_equivar hS₁ℓ hS j)

private lemma inflCongruenceH1_mk {ℓ : ℕ} [Fact ℓ.Prime] {E : Type*} [Field E] [NumberField E]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 E))} (hS₁ℓ : CongruenceIdeal.primesAboveSet E ℓ ⊆ S₁)
    (hS : S₁ ⊆ S₂) (j : ℤ)
    (c : ContCohomology.Z1 (CongruenceIdeal.unramifiedOutsideGaloisGroup E S₁)
      (CongruenceIdeal.DivisiblePadicTateTwist
        (CongruenceIdeal.unramifiedOutsideCyclotomicChar ℓ E S₁ hS₁ℓ) j)) :
    ∃ c₂ : ContCohomology.Z1 (CongruenceIdeal.unramifiedOutsideGaloisGroup E S₂)
        (CongruenceIdeal.DivisiblePadicTateTwist
          (CongruenceIdeal.unramifiedOutsideCyclotomicChar ℓ E S₂ (hS₁ℓ.trans hS)) j),
      inflCongruenceH1 hS₁ℓ hS j (QuotientAddGroup.mk c) = QuotientAddGroup.mk c₂ ∧
      ∀ σ : Field.absoluteGaloisGroup E,
        (c₂.1 (CongruenceIdeal.unramifiedOutsideMk E S₂ σ)).val =
          (c.1 (CongruenceIdeal.unramifiedOutsideMk E S₁ σ)).val := by
  refine ⟨cocyclesMap1 _ _ _ _ (subextResHom (unramifiedOutsideMaximalField_le hS))
    ⟨⟨fun x ↦ ⟨x.val⟩, rfl⟩, fun _ _ ↦ rfl⟩ continuous_of_discreteTopology
    (inflCongruenceH1_equivar hS₁ℓ hS j) c, ?_, fun σ ↦ by
      rw [cocyclesMap1_apply]
      exact congrArg (fun u ↦ (c.1 u).val) (subextResHom_unramifiedOutsideMk hS σ)⟩
  dsimp only [inflCongruenceH1]; exact explicitMap1_mk _ _ _ _ _ _ _ _ c

private lemma inflCongruenceH1_comm_sRamified {ℓ : ℕ} [Fact ℓ.Prime] {E : Type*} [Field E]
    [NumberField E] {S₁ S₂ : Set (HeightOneSpectrum (𝓞 E))}
    (hS₁ℓ : CongruenceIdeal.primesAboveSet E ℓ ⊆ S₁) (hS : S₁ ⊆ S₂)
    (hS₁' : Iwasawa.primesAboveSet E ℓ ⊆ S₁) (j : ℤ)
    (x : ContCohomology.H1 (CongruenceIdeal.unramifiedOutsideGaloisGroup E S₁)
      (CongruenceIdeal.DivisiblePadicTateTwist
        (CongruenceIdeal.unramifiedOutsideCyclotomicChar ℓ E S₁ hS₁ℓ) j)) :
    congruenceToSRamifiedH1 S₂ (hS₁ℓ.trans hS) (hS₁'.trans hS) j (inflCongruenceH1 hS₁ℓ hS j x) =
      enlargeInflateH1 hS₁' (hS₁'.trans hS) hS j (congruenceToSRamifiedH1 S₁ hS₁ℓ hS₁' j x) := by
  induction x using QuotientAddGroup.induction_on with | _ c =>
  obtain ⟨c₁, hc₁, hv₁⟩ := congruenceToSRamifiedH1_mk S₁ hS₁ℓ hS₁' j c
  obtain ⟨c₂, hc₂, hv₂⟩ := inflCongruenceH1_mk hS₁ℓ hS j c
  obtain ⟨c₂', hc₂', hv₂'⟩ := congruenceToSRamifiedH1_mk S₂ (hS₁ℓ.trans hS) (hS₁'.trans hS) j c₂
  have hen : enlargeInflateH1 hS₁' (hS₁'.trans hS) hS j (QuotientAddGroup.mk c₁) =
      QuotientAddGroup.mk (cocyclesMap1 _ _ _ _ (unramifiedOutsideEnlargeMk hS)
        (enlargeDivisibleEquiv hS₁' (hS₁'.trans hS) j).toAddMonoidHom
        continuous_of_discreteTopology (enlargeDivisibleEquiv_smul hS₁' (hS₁'.trans hS) hS j)
        c₁) := explicitMap1_mk _ _ _ _ _ _ _ _ c₁
  rw [hc₂, hc₂', hc₁, hen]
  refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun g ↦ ?_))
  obtain ⟨σ, rfl⟩ := surjective_sRamifiedMk E S₂ g
  rw [cocyclesMap1_apply, unramifiedOutsideEnlargeMk_comp_mk]
  exact Iwasawa.DivisiblePadicTateTwist.ext ((hv₂' σ).trans ((hv₂ σ).trans (hv₁ σ).symm))

private lemma inflCongruenceH1_smul {ℓ : ℕ} [Fact ℓ.Prime] {E : Type*} [Field E] [NumberField E]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 E))} (hS₁ℓ : CongruenceIdeal.primesAboveSet E ℓ ⊆ S₁)
    (hS : S₁ ⊆ S₂) (j : ℤ) (z : ℤ_[ℓ]) (x : tateShafarevichPadicMod ℓ E S₁ hS₁ℓ j)
    (y : tateShafarevichPadicMod ℓ E S₂ (hS₁ℓ.trans hS) j)
    (hxy : inflCongruenceH1 hS₁ℓ hS j x.1 = y.1) :
    inflCongruenceH1 hS₁ℓ hS j (z • x).1 = (z • y).1 := by
  have hsm (S : Set (HeightOneSpectrum (𝓞 E))) (hSℓ : CongruenceIdeal.primesAboveSet E ℓ ⊆ S)
      (w : tateShafarevichPadicMod ℓ E S hSℓ j) :
      (z • w).1 = explicitMap1 _ _ _ _ (ContinuousMonoidHom.id _)
        ⟨⟨fun m ↦ ⟨z • m.val⟩, CongruenceIdeal.DivisiblePadicTateTwist.ext (smul_zero z)⟩,
          fun a b ↦ CongruenceIdeal.DivisiblePadicTateTwist.ext (smul_add z a.val b.val)⟩
        continuous_of_discreteTopology
        (fun _ _ ↦ CongruenceIdeal.DivisiblePadicTateTwist.ext (smul_comm _ _ _)) w.1 := rfl
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective x.1
  obtain ⟨c₂, hc₂, hv⟩ := inflCongruenceH1_mk hS₁ℓ hS j c
  rw [hsm S₁ hS₁ℓ x, hsm S₂ (hS₁ℓ.trans hS) y, ← hc, hxy.symm.trans (hc ▸ hc₂),
    explicitMap1_mk, explicitMap1_mk]
  obtain ⟨c₃, hc₃, hv₃⟩ := inflCongruenceH1_mk hS₁ℓ hS j _
  rw [hc₃]; refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun g ↦ ?_))
  obtain ⟨σ, rfl⟩ := CongruenceIdeal.surjective_unramifiedOutsideMk E S₂ g
  apply CongruenceIdeal.DivisiblePadicTateTwist.ext
  rw [hv₃ σ, cocyclesMap1_apply, cocyclesMap1_apply]; exact congrArg (z • ·) (hv σ).symm

/-- **Unconditional $S$-Enlargement $\mathbb{Z}_\ell$-Linear Isomorphism on `plusTateShafarevich`
(ZERO `Finite` Hypothesis)**: for every CM field $E$, prime $\ell$, $e \ge 1$, and
$S_\ell(E) \subseteq S_1 \subseteq S_2$, inflation induces a canonical $\mathbb{Z}_\ell$-linear
isomorphism `plusTateShafarevich ℓ E S₁ hS₁ e ≃ₗ[ℤ_[ℓ]] plusTateShafarevich ℓ E S₂ hS₂ e`. -/
theorem plusTateShafarevich_enlarge_linearEquiv_unconditional {ℓ : ℕ} [Fact ℓ.Prime]
    {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 E))} (hS₁ℓ : CongruenceIdeal.primesAboveSet E ℓ ⊆ S₁)
    (hS : S₁ ⊆ S₂) {e : ℕ} (he : 1 ≤ e) :
    Nonempty (plusTateShafarevich ℓ E S₁ hS₁ℓ e ≃ₗ[ℤ_[ℓ]]
      plusTateShafarevich ℓ E S₂ (hS₁ℓ.trans hS) e) ∧
      (Finite (plusTateShafarevich ℓ E S₁ hS₁ℓ e) ↔
        Finite (plusTateShafarevich ℓ E S₂ (hS₁ℓ.trans hS) e)) ∧
      Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S₁ hS₁ℓ e) =
        Module.length ℤ_[ℓ] (plusTateShafarevich ℓ E S₂ (hS₁ℓ.trans hS) e) := by
  have hj : (-(e : ℤ)) ≠ 0 := by omega
  have hS₂ℓ : CongruenceIdeal.primesAboveSet E ℓ ⊆ S₂ := hS₁ℓ.trans hS
  have hS₁' : Iwasawa.primesAboveSet E ℓ ⊆ S₁ := fun _ hv ↦
    hS₁ℓ (CongruenceIdeal.mem_primesAboveSet_iff.mpr (Iwasawa.mem_primesAboveSet_iff.mp hv))
  have hS₂' : Iwasawa.primesAboveSet E ℓ ⊆ S₂ := hS₁'.trans hS
  have hcomm := inflCongruenceH1_comm_sRamified hS₁ℓ hS hS₁' (-(e : ℤ))
  have hinfl_mem {x}
      (hx : x ∈ CongruenceIdeal.unramifiedOutsideTateShafarevich ℓ E S₁ hS₁ℓ (-(e : ℤ))) :
      inflCongruenceH1 hS₁ℓ hS (-(e : ℤ)) x ∈
        CongruenceIdeal.unramifiedOutsideTateShafarevich ℓ E S₂ hS₂ℓ (-(e : ℤ)) :=
    (congruenceToSRamifiedH1_mem_iff S₂ hS₂ℓ hS₂' _ _).mpr <| hcomm x ▸
      enlargeInflateH1_mem hS₁' hS₂' hS hj
        ⟨_, (congruenceToSRamifiedH1_mem_iff S₁ hS₁ℓ hS₁' _ x).mp hx⟩
  let fAmb : tateShafarevichPadicMod ℓ E S₁ hS₁ℓ (-(e : ℤ)) →ₗ[ℤ_[ℓ]]
      tateShafarevichPadicMod ℓ E S₂ hS₂ℓ (-(e : ℤ)) :=
    { toFun := fun x ↦ ⟨inflCongruenceH1 hS₁ℓ hS (-(e : ℤ)) x.1, hinfl_mem x.2⟩
      map_add' := fun a b ↦ Subtype.ext (map_add (inflCongruenceH1 hS₁ℓ hS (-(e : ℤ))) a.1 b.1)
      map_smul' := fun z x ↦ Subtype.ext (inflCongruenceH1_smul hS₁ℓ hS (-(e : ℤ)) z x _ rfl) }
  have hinj : Function.Injective fAmb := fun _ _ h ↦ Subtype.ext <|
    (congruenceToSRamifiedH1 S₁ hS₁ℓ hS₁' (-(e : ℤ))).injective <|
      enlargeInflateH1_injective hS₁' hS₂' hS (-(e : ℤ)) <| by
        rw [← hcomm, ← hcomm]
        exact congrArg (congruenceToSRamifiedH1 S₂ hS₂ℓ hS₂' (-(e : ℤ))) (congrArg Subtype.val h)
  have hsurj : Function.Surjective fAmb := fun y ↦ by
    obtain ⟨u, hu⟩ := exists_enlargeInflateH1_eq hS₁' hS₂' hS (-(e : ℤ))
      ⟨_, (congruenceToSRamifiedH1_mem_iff S₂ hS₂ℓ hS₂' _ y.1).mp y.2⟩
    let x := (congruenceToSRamifiedH1 S₁ hS₁ℓ hS₁' (-(e : ℤ))).symm u.1
    have hx_eq := (congruenceToSRamifiedH1 S₁ hS₁ℓ hS₁' (-(e : ℤ))).apply_symm_apply u.1
    refine ⟨⟨x, (congruenceToSRamifiedH1_mem_iff S₁ hS₁ℓ hS₁' _ x).mpr (hx_eq.symm ▸ u.2)⟩,
      Subtype.ext <| (congruenceToSRamifiedH1 S₂ hS₂ℓ hS₂' (-(e : ℤ))).injective <|
        (hcomm x).trans (hx_eq.symm ▸ hu)⟩
  have hplus (x : tateShafarevichPadicMod ℓ E S₁ hS₁ℓ (-(e : ℤ))) :
      x ∈ plusTateShafarevich ℓ E S₁ hS₁ℓ e ↔ fAmb x ∈ plusTateShafarevich ℓ E S₂ hS₂ℓ e := by
    obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective x.1
    obtain ⟨c₂, hc₂, hv⟩ := inflCongruenceH1_mk hS₁ℓ hS (-(e : ℤ)) c
    rw [mem_plusTateShafarevich_mk_iff c hc.symm, mem_plusTateShafarevich_mk_iff c₂
      (by change inflCongruenceH1 hS₁ℓ hS (-(e : ℤ)) x.1 = _; exact hc ▸ hc₂)]
    exact exists_congr fun _ ↦ forall_congr' fun g ↦ by rw [hv (cmConjGalContHom E g), hv g]
  let ι : plusTateShafarevich ℓ E S₁ hS₁ℓ e →ₗ[ℤ_[ℓ]] plusTateShafarevich ℓ E S₂ hS₂ℓ e :=
    ⟨⟨fun x ↦ ⟨fAmb x.1, (hplus x.1).mp x.2⟩, fun a b ↦ Subtype.ext (map_add fAmb a.1 b.1)⟩,
      fun r a ↦ Subtype.ext (map_smul fAmb r a.1)⟩
  let ePlus := LinearEquiv.ofBijective ι
    ⟨fun _ _ h ↦ Subtype.ext (hinj (congrArg Subtype.val h)),
     fun y ↦ let ⟨x, hx⟩ := hsurj y.1; ⟨⟨x, (hplus x).mpr (hx.symm ▸ y.2)⟩, Subtype.ext hx⟩⟩
  exact ⟨⟨ePlus⟩, ePlus.toEquiv.finite_iff, ePlus.length_eq⟩


end ComplementaryParityAndFitting

/-! ### 3. Sign Character Helper for Groups of Order Two -/

section SmallPrimeRealizationsAndSharpness

private def sgnOfCardTwo {H : Type*} [Group H] [Fintype H] [DecidableEq H]
    {ℓ : ℕ} [Fact ℓ.Prime] (h2 : Fintype.card H = 2) : H →* ℤ_[ℓ]ˣ where
  toFun g := if g = 1 then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    by_cases ha : a = 1
    · simp [ha]
    · by_cases hb : b = 1
      · simp [hb]
      · have hu := Finset.eq_univ_of_card ({1, a} : Finset H)
          ((Finset.card_pair (Ne.symm ha)).trans h2.symm)
        have hab : a = b := ((Finset.mem_insert.mp (hu ▸ Finset.mem_univ b)).resolve_left hb |>
          Finset.mem_singleton.mp).symm
        simp [ha, ← hab, show a * a = 1 by rw [← sq, ← h2, pow_card_eq_one]]


end SmallPrimeRealizationsAndSharpness

end PaperLib.NumberTheory.Iwasawa.AbelianTwistBound
