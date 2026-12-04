/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.Torsion
public import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic
public import TauCeti.RepresentationTheory.Homological.TateCohomology.HerbrandQuotient
public import TauCeti.RepresentationTheory.Induction.TrivialSubgroup

import Mathlib.Algebra.Homology.AlternatingConst
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
import Mathlib.RepresentationTheory.Homological.GroupHomology.FiniteCyclic
import TauCeti.Algebra.Homology.HomologySequenceLemmas
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Resolution
import TauCeti.RepresentationTheory.Homological.GroupHomology.Naturality
import TauCeti.RepresentationTheory.Homological.TateCohomology.Coinduced
import TauCeti.RepresentationTheory.Homological.TateCohomology.Finite
import TauCeti.RepresentationTheory.Homological.TateCohomology.Functoriality
import TauCeti.RepresentationTheory.Homological.TateCohomology.HomologySequence
import TauCeti.RepresentationTheory.Homological.TateCohomology.LowDegree
import TauCeti.RepresentationTheory.Homological.TateCohomology.Periodic
import TauCeti.RepresentationTheory.Homological.TateCohomology.Restriction.AllDegrees
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Rep.Trivial

/-!
# Tate Cohomology and Herbrand Quotients of Finite Cyclic Group Representations

This module develops the theory of Tate cohomology for finite groups, dimension shifting via
coinduced and induced modules, two-periodicity and the six-term exact hexagon for finite cyclic
groups, and Herbrand quotients with concrete integral and modular examples.

## Main definitions

* `RepresentationTheory.TateVermaBurnside.normMap`: the group norm linear endomorphism
  `N_G(a) = ∑ g : G, ρ g a`.
* `RepresentationTheory.TateVermaBurnside.tateZero` and
  `RepresentationTheory.TateVermaBurnside.tateNegOne`: degrees `0` and `-1` Tate cohomology
  `Ĥ⁰(G, M)` and `Ĥ⁻¹(G, M)` together with canonical identifications
  `tateZeroIsoNormQuotient` (`M^G / N_G(M)`) and `tateNegOneIsoKerQuotient` (`ker(N_G) / I_G M`).
* `RepresentationTheory.TateVermaBurnside.coindShift`,
  `RepresentationTheory.TateVermaBurnside.indShift`, and
  `RepresentationTheory.TateVermaBurnside.intShift`: coinduced and induced dimension-shifting
  representations across all `k : ℤ`.
* `RepresentationTheory.TateVermaBurnside.cyclicTateConnectingZero` and
  `RepresentationTheory.TateVermaBurnside.cyclicTateConnectingNegOne`: connecting homomorphisms
  of the cyclic six-term exact hexagon.
* `RepresentationTheory.TateVermaBurnside.herbrandQuotient`: the Herbrand quotient
  `h(G, M) = |Ĥ⁰(G, M)| / |Ĥ⁻¹(G, M)|` in `ℚ`.

## Main results

* `RepresentationTheory.TateVermaBurnside.natCard_nsmul_tateCohomology_eq_zero`,
  `RepresentationTheory.TateVermaBurnside.subsingleton_tateCohomology_of_isUnit_natCard`, and
  `RepresentationTheory.TateVermaBurnside.isAddTorsion_tateCohomology`: annihilation by `|G|`,
  vanishing when `|G|` is a unit, and torsion of all Tate cohomology groups.
* `RepresentationTheory.TateVermaBurnside.isZero_tateCohomology_coindBot`,
  `RepresentationTheory.TateVermaBurnside.isZero_tateCohomology_indBot`,
  `RepresentationTheory.TateVermaBurnside.isZero_tateCohomology_leftRegular`, and
  `RepresentationTheory.TateVermaBurnside.tateCohomologyIntShiftIso`: vanishing on coinduced,
  induced, and left regular representations and all-degree dimension shifting across `ℤ`.
* `RepresentationTheory.TateVermaBurnside.cyclicTatePeriodicIso`,
  `RepresentationTheory.TateVermaBurnside.natCard_tateCohomology_eq_of_modEq_two`, and
  `RepresentationTheory.TateVermaBurnside.cyclicTate_sixTermExact`: two-periodicity and the
  six-term exact hexagon for finite cyclic groups.
* `RepresentationTheory.TateVermaBurnside.herbrandQuotient_shortExact_mul`,
  `RepresentationTheory.TateVermaBurnside.herbrandQuotient_finite_eq_one`,
  `RepresentationTheory.TateVermaBurnside.herbrandQuotient_trivial_int_eq_card`,
  `RepresentationTheory.TateVermaBurnside.herbrandQuotient_coind`, and
  `RepresentationTheory.TateVermaBurnside.herbrandQuotient_eq_of_finite_kernel_cokernel`:
  multiplicativity, triviality on finite modules, evaluation on `ℤ`, Shapiro invariance, and
  invariance under morphisms with finite kernel and cokernel.
-/

public noncomputable section

universe u

open CategoryTheory Limits Rep

namespace RepresentationTheory.TateVermaBurnside

/-! ### 1. The Norm Homomorphism -/

section NormMap

variable {R : Type u} {G : Type u} [CommRing R] [Group G] [Fintype G]

/-- The group norm linear endomorphism `N_G : M →ₗ[R] M` sending `a ↦ ∑ g : G, M.ρ g a`. -/
def normMap (M : Rep R G) : M.V →ₗ[R] M.V :=
  M.ρ.norm

/-- Unfolding identity for `normMap`. -/
theorem normMap_def (M : Rep R G) : normMap M = M.ρ.norm := by
  rw [normMap]

/-- Pointwise evaluation of `normMap M` as a sum over `G`. -/
theorem normMap_apply (M : Rep R G) (a : M.V) :
    normMap M a = ∑ g : G, M.ρ g a := by
  simp [normMap, Representation.norm]

/-- Right translation invariance: `normMap M (M.ρ g a) = normMap M a`. -/
@[simp]
theorem normMap_apply_rho (M : Rep R G) (g : G) (a : M.V) :
    normMap M (M.ρ g a) = normMap M a :=
  M.ρ.norm_self_apply g a

/-- Left translation invariance: `M.ρ g (normMap M a) = normMap M a`. -/
@[simp]
theorem rho_apply_normMap (M : Rep R G) (g : G) (a : M.V) :
    M.ρ g (normMap M a) = normMap M a :=
  M.ρ.self_norm_apply g a

/-- Every element in the image of `normMap M` is `G`-invariant. -/
theorem normMap_mem_invariants (M : Rep R G) (a : M.V) :
    normMap M a ∈ M.ρ.invariants :=
  fun g ↦ rho_apply_normMap M g a

/-- The range of `normMap M` is contained in the invariant submodule `M.ρ.invariants`. -/
theorem range_normMap_le_invariants (M : Rep R G) :
    LinearMap.range (normMap M) ≤ M.ρ.invariants := by
  rintro _ ⟨a, rfl⟩
  exact normMap_mem_invariants M a

/-- The augmentation submodule `Representation.Coinvariants.ker M.ρ` lies in `ker (normMap M)`. -/
theorem coinvariantsKer_le_ker_normMap (M : Rep R G) :
    Representation.Coinvariants.ker M.ρ ≤ LinearMap.ker (normMap M) := by
  rw [Representation.Coinvariants.ker, Submodule.span_le]
  rintro _ ⟨⟨g, a⟩, rfl⟩
  simp [normMap]

/-- `normMap M ∘ₗ (M.ρ g - LinearMap.id) = 0` for every `g : G`. -/
theorem normMap_comp_sub_eq_zero (M : Rep R G) (g : G) :
    normMap M ∘ₗ (M.ρ g - LinearMap.id) = 0 := by
  ext a
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
    normMap_apply_rho, sub_self, LinearMap.zero_apply]

/-- `(M.ρ g - LinearMap.id) ∘ₗ normMap M = 0` for every `g : G`. -/
theorem sub_comp_normMap_eq_zero (M : Rep R G) (g : G) :
    (M.ρ g - LinearMap.id) ∘ₗ normMap M = 0 := by
  ext a
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, rho_apply_normMap,
    sub_self, LinearMap.zero_apply]

/-- Naturality of `normMap` with respect to a morphism `f : M ⟶ N` of representations. -/
theorem normMap_naturality {M N : Rep R G} (f : M ⟶ N) :
    f.hom.toLinearMap ∘ₗ normMap M = normMap N ∘ₗ f.hom.toLinearMap := by
  ext a
  simp [normMap_apply, Rep.hom_comm_apply]

end NormMap

/-! ### 2. Degree-0 and Degree-(-1) Tate Cohomology and Annihilation by `|G|` -/

section LowDegreeAndAnnihilation

variable {R : Type u} {G : Type u} [CommRing R] [Group G] [Fintype G]

/-- Degree-`0` Tate cohomology `Ĥ⁰(G, M)`. -/
abbrev tateZero (M : Rep R G) : ModuleCat R :=
  tateCohomology M 0

/-- Unfolding identity for `tateZero`. -/
theorem tateZero_def (M : Rep R G) : tateZero M = tateCohomology M 0 :=
  rfl

/-- Canonical isomorphism `Ĥ⁰(G, M) ≅ M^G / N_G(M)`. -/
def tateZeroIsoNormQuotient (M : Rep R G) :
    tateZero M ≅
      ModuleCat.of R
        (M.ρ.invariants ⧸ (LinearMap.range (normMap M)).submoduleOf M.ρ.invariants) :=
  TauCeti.TateCohomology.H0IsoNormQuotient M

/-- Canonical surjection `M^G ⟶ Ĥ⁰(G, M)`. -/
def tateZeroπ (M : Rep R G) : ModuleCat.of R M.ρ.invariants ⟶ tateZero M :=
  TauCeti.TateCohomology.H0π M

/-- `tateZeroπ M` is an epimorphism. -/
theorem epi_tateZeroπ (M : Rep R G) : Epi (tateZeroπ M) :=
  inferInstanceAs (Epi (TauCeti.TateCohomology.H0π M))

/-- Compatibility of `tateZeroπ` with `tateZeroIsoNormQuotient`. -/
@[reassoc]
theorem tateZeroπ_comp_isoNormQuotient_hom (M : Rep R G) :
    tateZeroπ M ≫ (tateZeroIsoNormQuotient M).hom =
      ModuleCat.ofHom
        (Submodule.mkQ ((LinearMap.range (normMap M)).submoduleOf M.ρ.invariants)) :=
  TauCeti.TateCohomology.H0π_comp_H0IsoNormQuotient_hom M

/-- Naturality of `tateZeroπ` with respect to representation morphisms. -/
@[reassoc]
theorem tateZeroπ_comp_map {M N : Rep R G} (f : M ⟶ N) :
    tateZeroπ M ≫ (tateCohomologyFunctor 0).map f =
      (Rep.invariantsFunctor R G).map f ≫ tateZeroπ N :=
  TauCeti.TateCohomology.H0π_comp_tateCohomologyFunctor_map f

/-- An invariant element vanishes in `Ĥ⁰(G, M)` iff it lies in the image of `normMap M`. -/
theorem tateZeroπ_eq_zero_iff {M : Rep R G} (y : M.ρ.invariants) :
    tateZeroπ M y = 0 ↔ y ∈ (LinearMap.range (normMap M)).submoduleOf M.ρ.invariants :=
  TauCeti.TateCohomology.H0π_eq_zero_iff y

/-- Cardinality decomposition `|M^G| = |N_G(M)| · |Ĥ⁰(G, M)|`. -/
theorem natCard_invariants_eq_natCard_range_normMap_mul_tateZero (M : Rep R G) :
    Nat.card M.ρ.invariants =
      Nat.card (LinearMap.range (normMap M)) * Nat.card (tateZero M) :=
  Rep.natCard_invariants_eq_natCard_range_norm_mul_natCard_tateCohomology_zero M

/-- `Ĥ⁰(G, M)` is trivial iff every `G`-invariant lies in the image of `normMap M`. -/
theorem subsingleton_tateZero_iff (M : Rep R G) :
    Subsingleton (tateZero M) ↔ LinearMap.range (normMap M) = M.ρ.invariants := by
  have hsub : Subsingleton (tateZero M) ↔
      Subsingleton (M.ρ.invariants ⧸
        (LinearMap.range (normMap M)).submoduleOf M.ρ.invariants) :=
    (tateZeroIsoNormQuotient M).toLinearEquiv.toEquiv.subsingleton_congr
  rw [hsub, Submodule.Quotient.subsingleton_iff, Submodule.submoduleOf_eq_top]
  exact ⟨fun h ↦ le_antisymm (range_normMap_le_invariants M) h, fun h ↦ h.ge⟩

/-- Degree-`(-1)` Tate cohomology `Ĥ⁻¹(G, M)`. -/
abbrev tateNegOne (M : Rep R G) : ModuleCat R :=
  tateCohomology M (-1)

/-- Unfolding identity for `tateNegOne`. -/
theorem tateNegOne_def (M : Rep R G) : tateNegOne M = tateCohomology M (-1) :=
  rfl

/-- Canonical isomorphism `Ĥ⁻¹(G, M) ≅ ker(N_G) / I_G M`. -/
def tateNegOneIsoKerQuotient (M : Rep R G) :
    tateNegOne M ≅
      ModuleCat.of R
        (LinearMap.ker (normMap M) ⧸
          (Representation.Coinvariants.ker M.ρ).submoduleOf (LinearMap.ker (normMap M))) :=
  TauCeti.TateCohomology.HNegOneIsoNormKernelQuotient M

/-- Canonical surjection `ker(N_G) ⟶ Ĥ⁻¹(G, M)`. -/
def tateNegOneπ (M : Rep R G) : ModuleCat.of R (LinearMap.ker (normMap M)) ⟶ tateNegOne M :=
  TauCeti.TateCohomology.HNegOneπ M

/-- `tateNegOneπ M` is an epimorphism. -/
theorem epi_tateNegOneπ (M : Rep R G) : Epi (tateNegOneπ M) :=
  inferInstanceAs (Epi (TauCeti.TateCohomology.HNegOneπ M))

/-- Compatibility of `tateNegOneπ` with `tateNegOneIsoKerQuotient`. -/
@[reassoc]
theorem tateNegOneπ_comp_isoKerQuotient_hom (M : Rep R G) :
    tateNegOneπ M ≫ (tateNegOneIsoKerQuotient M).hom =
      ModuleCat.ofHom
        (Submodule.mkQ
          ((Representation.Coinvariants.ker M.ρ).submoduleOf (LinearMap.ker (normMap M)))) :=
  TauCeti.TateCohomology.HNegOneπ_comp_HNegOneIsoNormKernelQuotient_hom M

/-- An element of `ker(N_G)` vanishes in `Ĥ⁻¹(G, M)` iff it lies in the augmentation submodule
`I_G M`. -/
theorem tateNegOneπ_eq_zero_iff {M : Rep R G} (x : LinearMap.ker (normMap M)) :
    tateNegOneπ M x = 0 ↔
      x ∈ (Representation.Coinvariants.ker M.ρ).submoduleOf (LinearMap.ker (normMap M)) :=
  TauCeti.TateCohomology.HNegOneπ_eq_zero_iff x

/-- Cardinality decomposition `|ker(N_G)| = |I_G M| · |Ĥ⁻¹(G, M)|`. -/
theorem natCard_ker_normMap_eq_natCard_coinvariantsKer_mul_tateNegOne (M : Rep R G) :
    Nat.card (LinearMap.ker (normMap M)) =
      Nat.card (Representation.Coinvariants.ker M.ρ) * Nat.card (tateNegOne M) :=
  Rep.natCard_ker_norm_eq_natCard_coinvariantsKer_mul_natCard_tateCohomology_negOne M

/-- `Ĥ⁻¹(G, M)` is trivial iff `ker(N_G)` coincides with the augmentation submodule `I_G M`. -/
theorem subsingleton_tateNegOne_iff (M : Rep R G) :
    Subsingleton (tateNegOne M) ↔
      Representation.Coinvariants.ker M.ρ = LinearMap.ker (normMap M) := by
  have hsub : Subsingleton (tateNegOne M) ↔
      Subsingleton (LinearMap.ker (normMap M) ⧸
        (Representation.Coinvariants.ker M.ρ).submoduleOf (LinearMap.ker (normMap M))) :=
    (tateNegOneIsoKerQuotient M).toLinearEquiv.toEquiv.subsingleton_congr
  rw [hsub, Submodule.Quotient.subsingleton_iff, Submodule.submoduleOf_eq_top]
  exact ⟨fun h ↦ le_antisymm (coinvariantsKer_le_ker_normMap M) h, fun h ↦ h.ge⟩

/-- **Annihilation by `|G|`**: every Tate cohomology class in every degree `n : ℤ` is annihilated
by `Nat.card G`. -/
theorem natCard_nsmul_tateCohomology_eq_zero (M : Rep R G) (n : ℤ)
    (x : tateCohomology M n) : Nat.card G • x = 0 :=
  TauCeti.TateCohomology.natCard_nsmul_eq_zero x

/-- If `|G|` is a unit in `R`, all Tate cohomology groups vanish. -/
theorem subsingleton_tateCohomology_of_isUnit_natCard (M : Rep R G)
    (h : IsUnit (Nat.card G : R)) (n : ℤ) : Subsingleton (tateCohomology M n) :=
  TauCeti.TateCohomology.subsingleton_tateCohomology_of_isUnit_natCard h n

/-- Every Tate cohomology group `Ĥⁿ(G, M)` is an additive torsion group. -/
theorem isAddTorsion_tateCohomology (M : Rep.{u} R G) (n : ℤ) :
    IsAddTorsion (tateCohomology M n) :=
  TauCeti.TateCohomology.isAddTorsion_tateCohomology M n

end LowDegreeAndAnnihilation

/-! ### 3. Vanishing on Induced/Coinduced Modules and Dimension Shifting -/

section DimensionShifting

variable {R : Type u} {G : Type u} [CommRing R] [Group G] [Fintype G]

/-- Coinduced representations from the trivial subgroup have vanishing Tate cohomology in all
degrees `n : ℤ`. -/
theorem isZero_tateCohomology_coindBot (X : Type u) [AddCommGroup X] [Module R X] (n : ℤ) :
    IsZero (tateCohomology (Rep.coindBot R G X) n) :=
  TauCeti.TateCohomology.isZero_coindBot X n

/-- Induced representations from the trivial subgroup have vanishing Tate cohomology in all
degrees `n : ℤ`. -/
theorem isZero_tateCohomology_indBot (X : Type u) [AddCommGroup X] [Module R X] (n : ℤ) :
    IsZero (tateCohomology (Rep.indBot R G X) n) :=
  TauCeti.TateCohomology.isZero_indBot X n

/-- The left regular representation `R[G]` has vanishing Tate cohomology in all degrees `n : ℤ`. -/
theorem isZero_tateCohomology_leftRegular (n : ℤ) :
    IsZero (tateCohomology (Rep.leftRegular R G) n) :=
  TauCeti.TateCohomology.isZero_leftRegular n

/-- If the middle term of a short exact sequence has vanishing Tate cohomology in degrees `n` and
`n + 1`, the connecting homomorphism `δ hS n` is an isomorphism. -/
theorem isIso_δ_of_isZero_mid {S : ShortComplex (Rep R G)} (hS : S.ShortExact) (n : ℤ)
    (h₀ : IsZero (tateCohomology S.X₂ n)) (h₁ : IsZero (tateCohomology S.X₂ (n + 1))) :
    IsIso (_root_.TateCohomology.δ hS n) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr
    (TauCeti.TateCohomology.δ_bijective_of_isZero_X₂ hS n h₀ h₁)

/-- Dimension-shifting isomorphism `Ĥⁿ(G, X₃) ≅ Ĥⁿ⁺¹(G, X₁)` for any short exact sequence whose
middle term has vanishing Tate cohomology in degrees `n` and `n + 1`. -/
@[expose]
def dimShiftIsoOfIsZeroMid {S : ShortComplex (Rep R G)} (hS : S.ShortExact) (n : ℤ)
    (h₀ : IsZero (tateCohomology S.X₂ n)) (h₁ : IsZero (tateCohomology S.X₂ (n + 1))) :
    tateCohomology S.X₃ n ≅ tateCohomology S.X₁ (n + 1) :=
  have := isIso_δ_of_isZero_mid hS n h₀ h₁
  asIso (_root_.TateCohomology.δ hS n)

/-- The forward morphism of `dimShiftIsoOfIsZeroMid` is the connecting map `δ hS n`. -/
@[simp]
theorem dimShiftIsoOfIsZeroMid_hom {S : ShortComplex (Rep R G)} (hS : S.ShortExact) (n : ℤ)
    (h₀ : IsZero (tateCohomology S.X₂ n)) (h₁ : IsZero (tateCohomology S.X₂ (n + 1))) :
    (dimShiftIsoOfIsZeroMid hS n h₀ h₁).hom = _root_.TateCohomology.δ hS n :=
  rfl

omit [Fintype G] in
/-- Canonical coinduced dimension-shifting short complex
`A ⟶ coindBot R G A.V ⟶ cokernel (coindBotUnit A)`. -/
def coindBotShortComplex (A : Rep R G) : ShortComplex (Rep R G) :=
  ShortComplex.cokernelSequence (Rep.coindBotUnit A)

omit [Fintype G] in
/-- The canonical coinduced sequence `0 ⟶ A ⟶ coindBot R G A.V ⟶ cokernel (coindBotUnit A) ⟶ 0`
is short exact. -/
theorem coindBotShortExact (A : Rep R G) : (coindBotShortComplex A).ShortExact :=
  TauCeti.cokernelSequence_shortExact (Rep.coindBotUnit A)

omit [Fintype G] in
/-- The positive dimension-shift representation `cokernel (coindBotUnit A)`. -/
@[expose]
def coindShift (A : Rep R G) : Rep R G :=
  cokernel (Rep.coindBotUnit A)

omit [Fintype G] in
/-- Unfolding identity for `coindShift`. -/
theorem coindShift_def (A : Rep R G) : coindShift A = cokernel (Rep.coindBotUnit A) :=
  rfl

/-- Positive one-step dimension shifting: `Ĥⁿ(G, coindShift A) ≅ Ĥⁿ⁺¹(G, A)` for all `n : ℤ`. -/
def tateCohomologyCoindShiftIso (A : Rep R G) (n : ℤ) :
    tateCohomology (coindShift A) n ≅ tateCohomology A (n + 1) :=
  dimShiftIsoOfIsZeroMid (coindBotShortExact A) n
    (isZero_tateCohomology_coindBot A.V n) (isZero_tateCohomology_coindBot A.V (n + 1))

omit [Fintype G] in
/-- Canonical induced dimension-shifting short complex
`kernel (indBotCounit A) ⟶ indBot R G A.V ⟶ A`. -/
def indBotShortComplex (A : Rep R G) : ShortComplex (Rep R G) :=
  ShortComplex.kernelSequence (Rep.indBotCounit A)

omit [Fintype G] in
/-- The canonical induced sequence `0 ⟶ kernel (indBotCounit A) ⟶ indBot R G A.V ⟶ A ⟶ 0`
is short exact. -/
theorem indBotShortExact (A : Rep R G) : (indBotShortComplex A).ShortExact :=
  TauCeti.kernelSequence_shortExact (Rep.indBotCounit A)

omit [Fintype G] in
/-- The negative dimension-shift representation `kernel (indBotCounit A)`. -/
@[expose]
def indShift (A : Rep R G) : Rep R G :=
  kernel (Rep.indBotCounit A)

omit [Fintype G] in
/-- Unfolding identity for `indShift`. -/
theorem indShift_def (A : Rep R G) : indShift A = kernel (Rep.indBotCounit A) :=
  rfl

/-- Negative one-step dimension shifting: `Ĥⁿ(G, A) ≅ Ĥⁿ⁺¹(G, indShift A)` for all `n : ℤ`. -/
def tateCohomologyIndShiftIso (A : Rep R G) (n : ℤ) :
    tateCohomology A n ≅ tateCohomology (indShift A) (n + 1) :=
  dimShiftIsoOfIsZeroMid (indBotShortExact A) n
    (isZero_tateCohomology_indBot A.V n) (isZero_tateCohomology_indBot A.V (n + 1))

/-- Negative one-step dimension shifting in subtraction form:
`Ĥⁿ(G, indShift A) ≅ Ĥⁿ⁻¹(G, A)` for all `n : ℤ`. -/
def tateCohomologyIndShiftSubIso (A : Rep R G) (n : ℤ) :
    tateCohomology (indShift A) n ≅ tateCohomology A (n - 1) :=
  (eqToIso (by congr 1; omega) :
    tateCohomology (indShift A) n ≅ tateCohomology (indShift A) ((n - 1) + 1)) ≪≫
    (tateCohomologyIndShiftIso A (n - 1)).symm

/-- Iterated positive dimension shifting:
`Ĥⁿ(G, coindShift^[k] A) ≅ Ĥⁿ⁺ᵏ(G, A)` for all `n : ℤ` and `k : ℕ`. -/
def tateCohomologyCoindShiftIterateIso (A : Rep R G) (n : ℤ) :
    ∀ k : ℕ, tateCohomology (coindShift^[k] A) n ≅ tateCohomology A (n + k)
  | 0 => eqToIso (by simp)
  | k + 1 =>
    (eqToIso (by rw [Function.iterate_succ_apply']) :
      tateCohomology (coindShift^[k + 1] A) n ≅
        tateCohomology (coindShift (coindShift^[k] A)) n) ≪≫
    tateCohomologyCoindShiftIso (coindShift^[k] A) n ≪≫
    tateCohomologyCoindShiftIterateIso A (n + 1) k ≪≫
    eqToIso (by congr 1; omega)

/-- Iterated negative dimension shifting:
`Ĥⁿ(G, indShift^[k] A) ≅ Ĥⁿ⁻ᵏ(G, A)` for all `n : ℤ` and `k : ℕ`. -/
def tateCohomologyIndShiftIterateIso (A : Rep R G) (n : ℤ) :
    ∀ k : ℕ, tateCohomology (indShift^[k] A) n ≅ tateCohomology A (n - k)
  | 0 => eqToIso (by simp)
  | k + 1 =>
    (eqToIso (by rw [Function.iterate_succ_apply']) :
      tateCohomology (indShift^[k + 1] A) n ≅
        tateCohomology (indShift (indShift^[k] A)) n) ≪≫
    tateCohomologyIndShiftSubIso (indShift^[k] A) n ≪≫
    tateCohomologyIndShiftIterateIso A (n - 1) k ≪≫
    eqToIso (by congr 1; omega)

omit [Fintype G] in
/-- Integer-indexed dimension-shift representation: positive shifts iterate `coindShift` and
negative shifts iterate `indShift`. -/
def intShift (A : Rep R G) : ℤ → Rep R G
  | Int.ofNat k => coindShift^[k] A
  | Int.negSucc k => indShift^[k + 1] A

/-- All-degree dimension shifting across `ℤ`:
`Ĥⁿ(G, intShift A k) ≅ Ĥⁿ⁺ᵏ(G, A)` for all `n k : ℤ`. -/
def tateCohomologyIntShiftIso (A : Rep R G) (n k : ℤ) :
    tateCohomology (intShift A k) n ≅ tateCohomology A (n + k) := by
  cases k with
  | ofNat m =>
    exact tateCohomologyCoindShiftIterateIso A n m
  | negSucc m =>
    exact tateCohomologyIndShiftIterateIso A n (m + 1) ≪≫
      eqToIso (by simp [Int.negSucc_eq, sub_eq_add_neg])

end DimensionShifting

/-! ### 4. Finite Cyclic Groups: Two-Periodicity and the Six-Term Exact Hexagon -/

section CyclicPeriodicityAndHexagon

variable {R : Type u} {G : Type u} [CommRing R] [Group G] [Fintype G]

/-- **Two-periodicity of Tate cohomology for finite cyclic groups**: degrees congruent modulo `2`
are canonically isomorphic. -/
def cyclicTatePeriodicIso (M : Rep R G) [IsCyclic G] (m n : ℤ) (hmn : m ≡ n [ZMOD 2]) :
    tateCohomology M m ≅ tateCohomology M n :=
  Rep.FiniteCyclicGroup.periodicIso M m n hmn

/-- Degree-`+2` periodicity isomorphism `Ĥⁿ⁺²(G, M) ≅ Ĥⁿ(G, M)` for finite cyclic `G`. -/
def cyclicTatePeriodicIsoAddTwo (M : Rep R G) [IsCyclic G] (n : ℤ) :
    tateCohomology M (n + 2) ≅ tateCohomology M n :=
  cyclicTatePeriodicIso M (n + 2) n (by simp [Int.ModEq])

/-- Cardinality invariance modulo `2` for finite cyclic groups. -/
theorem natCard_tateCohomology_eq_of_modEq_two (M : Rep R G) [IsCyclic G] (m n : ℤ)
    (hmn : m ≡ n [ZMOD 2]) :
    Nat.card (tateCohomology M m) = Nat.card (tateCohomology M n) :=
  Rep.FiniteCyclicGroup.natCard_tateCohomology_eq_of_modEq M m n hmn

section GeneratorModels

variable {G' : Type u} [CommGroup G'] [Fintype G']

/-- Explicit generator-based homology identification of `Ĥ⁰(G', M)` with the homology of
`M --N--> M --(ρ(g) - 1)--> M`. -/
def cyclicTateZeroIsoHomology (M : Rep R G') (g : G')
    (hg : ∀ x : G', x ∈ Subgroup.zpowers g) :
    tateZero M ≅ (Rep.FiniteCyclicGroup.normHomCompSub M g).homology :=
  tateZeroIsoNormQuotient M ≪≫
    ((Submodule.Quotient.equiv _ _
      (LinearEquiv.ofEq _ _ (by
        simpa [Rep.sub_hom, Rep.applyAsHom] using
          Rep.FiniteCyclicGroup.invariants_eq_ker_apply_sub M g hg)) (by
      refine Submodule.ext fun ⟨x, hx⟩ ↦ ⟨?_, ?_⟩
      · rintro ⟨⟨y, hy⟩, ⟨z, hz⟩, hw⟩
        exact ⟨z, Subtype.ext (hz.trans congr(Subtype.val $hw))⟩
      · rintro ⟨z, hz⟩
        refine ⟨⟨normMap M z, normMap_mem_invariants M z⟩, ⟨z, rfl⟩, Subtype.ext ?_⟩
        exact congr(Subtype.val $hz))).toModuleIso :
      ModuleCat.of R
        (M.ρ.invariants ⧸ (LinearMap.range (normMap M)).submoduleOf M.ρ.invariants) ≅
        (Rep.FiniteCyclicGroup.normHomCompSub M g).moduleCatLeftHomologyData.H) ≪≫
    (ShortComplex.moduleCatHomologyIso _).symm

/-- Explicit generator-based homology identification of `Ĥ⁻¹(G', M)` with the homology of
`M --(ρ(g) - 1)--> M --N--> M`. -/
def cyclicTateNegOneIsoHomology (M : Rep R G') (g : G')
    (hg : ∀ x : G', x ∈ Subgroup.zpowers g) :
    tateNegOne M ≅ (Rep.FiniteCyclicGroup.subCompNormHom M g).homology :=
  tateNegOneIsoKerQuotient M ≪≫
    ((Submodule.Quotient.equiv _ _ (LinearEquiv.refl R _) (by
      rw [Representation.FiniteCyclicGroup.coinvariantsKer_eq_range M.ρ g hg]
      refine Submodule.ext fun ⟨x, hx⟩ ↦ ⟨?_, ?_⟩
      · rintro ⟨⟨y, hy⟩, ⟨z, hz⟩, hw⟩
        have hyx : y = x := congr(Subtype.val $hw)
        exact ⟨z, Subtype.ext (by
          simpa [ShortComplex.moduleCatToCycles, Rep.sub_hom, Rep.applyAsHom, hyx] using hz)⟩
      · rintro ⟨z, hz⟩
        refine ⟨⟨x, hx⟩, ⟨z, ?_⟩, rfl⟩
        simpa [ShortComplex.moduleCatToCycles, Rep.sub_hom, Rep.applyAsHom] using
          congr(Subtype.val $hz))).toModuleIso :
      ModuleCat.of R
        (LinearMap.ker (normMap M) ⧸
          (Representation.Coinvariants.ker M.ρ).submoduleOf (LinearMap.ker (normMap M))) ≅
        (Rep.FiniteCyclicGroup.subCompNormHom M g).moduleCatLeftHomologyData.H) ≪≫
    (ShortComplex.moduleCatHomologyIso _).symm

/-- Naturality of `ShortComplex.moduleCatHomologyIso` on `ModuleCat R` short complexes. -/
private theorem moduleCatHomologyIso_naturality {S₁ S₂ : ShortComplex (ModuleCat R)}
    (φ : S₁ ⟶ S₂) (x : LinearMap.ker S₁.g.hom) :
    (S₂.moduleCatHomologyIso.hom
      (ShortComplex.homologyMap φ
        (S₁.moduleCatHomologyIso.inv (S₁.moduleCatLeftHomologyData.π x)))) =
    S₂.moduleCatLeftHomologyData.π ⟨φ.τ₂ x.1, by
      have hcomm := congr_fun (congr_arg DFunLike.coe (congr_arg ModuleCat.Hom.hom φ.comm₂₃)) x.1
      simpa [x.2] using hcomm⟩ := by
  have h1 : S₁.moduleCatLeftHomologyData.π ≫ S₁.moduleCatHomologyIso.inv ≫
      ShortComplex.homologyMap φ ≫ S₂.moduleCatHomologyIso.hom =
      S₁.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap φ ≫ S₂.moduleCatCyclesIso.hom ≫
        S₂.moduleCatLeftHomologyData.π := by
    rw [← ShortComplex.moduleCatCyclesIso_inv_π_assoc,
      ShortComplex.homologyπ_naturality_assoc, ShortComplex.π_moduleCatCyclesIso_hom]
  have h2 := ConcreteCategory.congr_hom h1 x
  have hi : (S₁.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap φ ≫
      S₂.moduleCatCyclesIso.hom) ≫ S₂.moduleCatLeftHomologyData.i =
      S₁.moduleCatLeftHomologyData.i ≫ φ.τ₂ := by
    rw [Category.assoc, Category.assoc, ShortComplex.moduleCatCyclesIso_hom_i,
      ShortComplex.cyclesMap_i, ShortComplex.moduleCatCyclesIso_inv_iCycles_assoc]
  have hx := ConcreteCategory.congr_hom hi x
  exact h2.trans (congrArg S₂.moduleCatLeftHomologyData.π (Subtype.ext hx))

/-- Naturality of `cyclicTateZeroIsoHomology` with respect to representation morphisms. -/
theorem cyclicTateZeroIsoHomology_naturality {M N : Rep R G'} (f : M ⟶ N)
    (g : G') (hg : ∀ x : G', x ∈ Subgroup.zpowers g) :
    (tateCohomologyFunctor 0).map f ≫ (cyclicTateZeroIsoHomology N g hg).hom =
      (cyclicTateZeroIsoHomology M g hg).hom ≫
        ShortComplex.homologyMap (Rep.FiniteCyclicGroup.normHomCompSubMap g f) := by
  have : Epi (tateZeroπ M) := epi_tateZeroπ M
  rw [← cancel_epi (tateZeroπ M), ← cancel_mono (ShortComplex.moduleCatHomologyIso _).hom]
  ext ⟨x, hx⟩
  have hfx_inv : f.hom x ∈ N.ρ.invariants := by
    rw [Representation.mem_invariants]
    intro γ
    rw [← Rep.hom_comm_apply, hx γ]
  have hfx : f.hom x ∈ LinearMap.ker (Rep.FiniteCyclicGroup.normHomCompSub N g).g.hom := by
    simpa [Rep.sub_hom, Rep.applyAsHom] using
      (Rep.FiniteCyclicGroup.invariants_eq_ker_apply_sub N g hg).le hfx_inv
  have hx_ker : x ∈ LinearMap.ker (Rep.FiniteCyclicGroup.normHomCompSub M g).g.hom := by
    simpa [Rep.sub_hom, Rep.applyAsHom] using
      (Rep.FiniteCyclicGroup.invariants_eq_ker_apply_sub M g hg).le hx
  have hstep_gen : ∀ (P : Rep R G') (y : P.ρ.invariants)
      (hy : y.1 ∈ LinearMap.ker (Rep.FiniteCyclicGroup.normHomCompSub P g).g.hom),
      (tateZeroπ P ≫ (cyclicTateZeroIsoHomology P g hg).hom) y =
        (ShortComplex.moduleCatHomologyIso _).inv
          ((Rep.FiniteCyclicGroup.normHomCompSub P g).moduleCatLeftHomologyData.π ⟨y.1, hy⟩) := by
    intro P y hy
    have hcomp := ConcreteCategory.congr_hom (tateZeroπ_comp_isoNormQuotient_hom_assoc P
      (((Submodule.Quotient.equiv _ _
        (LinearEquiv.ofEq _ _ (by
          simpa [Rep.sub_hom, Rep.applyAsHom] using
            Rep.FiniteCyclicGroup.invariants_eq_ker_apply_sub P g hg)) (by
        refine Submodule.ext fun ⟨a, ha⟩ ↦ ⟨?_, ?_⟩
        · rintro ⟨⟨b, hb⟩, ⟨c, hc⟩, hw⟩
          exact ⟨c, Subtype.ext (hc.trans congr(Subtype.val $hw))⟩
        · rintro ⟨c, hc⟩
          refine ⟨⟨normMap P c, normMap_mem_invariants P c⟩, ⟨c, rfl⟩, Subtype.ext ?_⟩
          exact congr(Subtype.val $hc))).toModuleIso :
        ModuleCat.of R
          (P.ρ.invariants ⧸ (LinearMap.range (normMap P)).submoduleOf P.ρ.invariants) ≅
          (Rep.FiniteCyclicGroup.normHomCompSub P g).moduleCatLeftHomologyData.H) ≪≫
        (ShortComplex.moduleCatHomologyIso _).symm).hom) y
    exact hcomp
  have hL :
      ((tateZeroπ M ≫ (tateCohomologyFunctor 0).map f ≫
        (cyclicTateZeroIsoHomology N g hg).hom ≫
          (ShortComplex.moduleCatHomologyIso _).hom) ⟨x, hx⟩) =
      (Rep.FiniteCyclicGroup.normHomCompSub N g).moduleCatLeftHomologyData.π
        ⟨f.hom x, hfx⟩ := by
    rw [tateZeroπ_comp_map_assoc]
    change (ShortComplex.moduleCatHomologyIso _).hom
      ((tateZeroπ N ≫ (cyclicTateZeroIsoHomology N g hg).hom) ⟨f.hom x, hfx_inv⟩) = _
    rw [hstep_gen N ⟨f.hom x, hfx_inv⟩ hfx]
    exact (ShortComplex.moduleCatHomologyIso _).inv_hom_id_apply _
  have hR :
      ((tateZeroπ M ≫ (cyclicTateZeroIsoHomology M g hg).hom ≫
        ShortComplex.homologyMap (Rep.FiniteCyclicGroup.normHomCompSubMap g f) ≫
          (ShortComplex.moduleCatHomologyIso _).hom) ⟨x, hx⟩) =
      (Rep.FiniteCyclicGroup.normHomCompSub N g).moduleCatLeftHomologyData.π
        ⟨f.hom x, hfx⟩ := by
    change (ShortComplex.moduleCatHomologyIso _).hom
      (ShortComplex.homologyMap (Rep.FiniteCyclicGroup.normHomCompSubMap g f)
        ((tateZeroπ M ≫ (cyclicTateZeroIsoHomology M g hg).hom) ⟨x, hx⟩)) = _
    rw [hstep_gen M ⟨x, hx⟩ hx_ker, moduleCatHomologyIso_naturality]
    congr 1
    apply Subtype.ext
    simp [Rep.FiniteCyclicGroup.normHomCompSubMap_τ₂]
  simpa [Category.assoc] using hL.trans hR.symm

/-- Naturality of `tateNegOneπ` with respect to representation morphisms. -/
@[reassoc]
private theorem tateNegOneπ_comp_map {M N : Rep R G'} (f : M ⟶ N) :
    tateNegOneπ M ≫ (tateCohomologyFunctor (-1)).map f =
      ModuleCat.ofHom
        ((f.hom.toLinearMap.comp (LinearMap.ker (normMap M)).subtype).codRestrict
          (LinearMap.ker (normMap N)) fun ⟨x, hx⟩ ↦ by
            have hnat := congr_fun (congr_arg DFunLike.coe (normMap_naturality f)) x
            simp only [LinearMap.comp_apply] at hnat
            rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, ← hnat,
              LinearMap.mem_ker.mp hx, map_zero]) ≫
        tateNegOneπ N := by
  have hφ : M.ρ.IsIntertwiningMap
      (N.ρ.comp ((MulEquiv.refl G' : G' ≃* G') : G' →* G')) f.hom.toLinearMap :=
    ⟨fun γ v ↦ Rep.hom_comm_apply f γ v⟩
  have hmap : TauCeti.TateCohomology.map hφ (-1) = (tateCohomologyFunctor (-1)).map f := by
    rw [TauCeti.TateCohomology.map_refl hφ (-1)]
    congr 1
  rw [← hmap]
  change TauCeti.TateCohomology.HNegOneπ M ≫ TauCeti.TateCohomology.map hφ (-1) = _
  rw [TauCeti.TateCohomology.HNegOneπ_comp_map hφ]
  congr 1
  ext ⟨x, hx⟩
  exact TauCeti.TateCohomology.mapKerNorm_apply_coe hφ ⟨x, hx⟩

/-- Naturality of `cyclicTateNegOneIsoHomology` with respect to representation morphisms. -/
theorem cyclicTateNegOneIsoHomology_naturality {M N : Rep R G'} (f : M ⟶ N)
    (g : G') (hg : ∀ x : G', x ∈ Subgroup.zpowers g) :
    (tateCohomologyFunctor (-1)).map f ≫ (cyclicTateNegOneIsoHomology N g hg).hom =
      (cyclicTateNegOneIsoHomology M g hg).hom ≫
        ShortComplex.homologyMap (Rep.FiniteCyclicGroup.subCompNormHomMap g f) := by
  have : Epi (tateNegOneπ M) := epi_tateNegOneπ M
  rw [← cancel_epi (tateNegOneπ M), ← cancel_mono (ShortComplex.moduleCatHomologyIso _).hom]
  ext ⟨x, hx⟩
  have hfx : f.hom x ∈ LinearMap.ker (normMap N) := by
    have hnat := congr_fun (congr_arg DFunLike.coe (normMap_naturality f)) x
    simp only [LinearMap.comp_apply] at hnat
    change normMap N (f.hom.toLinearMap x) = 0
    rw [← hnat, LinearMap.mem_ker.mp hx, map_zero]
  have hstep_gen : ∀ (P : Rep R G') (y : LinearMap.ker (normMap P)),
      (tateNegOneπ P ≫ (cyclicTateNegOneIsoHomology P g hg).hom) y =
        (ShortComplex.moduleCatHomologyIso _).inv
          ((Rep.FiniteCyclicGroup.subCompNormHom P g).moduleCatLeftHomologyData.π y) := by
    intro P y
    have hcomp := ConcreteCategory.congr_hom (tateNegOneπ_comp_isoKerQuotient_hom_assoc P
      (((Submodule.Quotient.equiv _ _ (LinearEquiv.refl R _) (by
        rw [Representation.FiniteCyclicGroup.coinvariantsKer_eq_range P.ρ g hg]
        refine Submodule.ext fun ⟨a, ha⟩ ↦ ⟨?_, ?_⟩
        · rintro ⟨⟨b, hb⟩, ⟨c, hc⟩, hw⟩
          have hba : b = a := congr(Subtype.val $hw)
          exact ⟨c, Subtype.ext (by
            simpa [ShortComplex.moduleCatToCycles, Rep.sub_hom, Rep.applyAsHom, hba] using hc)⟩
        · rintro ⟨c, hc⟩
          refine ⟨⟨a, ha⟩, ⟨c, ?_⟩, rfl⟩
          simpa [ShortComplex.moduleCatToCycles, Rep.sub_hom, Rep.applyAsHom] using
            congr(Subtype.val $hc))).toModuleIso :
        ModuleCat.of R
          (LinearMap.ker (normMap P) ⧸
            (Representation.Coinvariants.ker P.ρ).submoduleOf (LinearMap.ker (normMap P))) ≅
          (Rep.FiniteCyclicGroup.subCompNormHom P g).moduleCatLeftHomologyData.H) ≪≫
        (ShortComplex.moduleCatHomologyIso _).symm).hom) y
    exact hcomp
  have hL :
      ((tateNegOneπ M ≫ (tateCohomologyFunctor (-1)).map f ≫
        (cyclicTateNegOneIsoHomology N g hg).hom ≫
          (ShortComplex.moduleCatHomologyIso _).hom) ⟨x, hx⟩) =
      (Rep.FiniteCyclicGroup.subCompNormHom N g).moduleCatLeftHomologyData.π
        ⟨f.hom x, hfx⟩ := by
    rw [tateNegOneπ_comp_map_assoc]
    change (ShortComplex.moduleCatHomologyIso _).hom
      ((tateNegOneπ N ≫ (cyclicTateNegOneIsoHomology N g hg).hom) ⟨f.hom x, hfx⟩) = _
    rw [hstep_gen N ⟨f.hom x, hfx⟩]
    exact (ShortComplex.moduleCatHomologyIso _).inv_hom_id_apply _
  have hR :
      ((tateNegOneπ M ≫ (cyclicTateNegOneIsoHomology M g hg).hom ≫
        ShortComplex.homologyMap (Rep.FiniteCyclicGroup.subCompNormHomMap g f) ≫
          (ShortComplex.moduleCatHomologyIso _).hom) ⟨x, hx⟩) =
      (Rep.FiniteCyclicGroup.subCompNormHom N g).moduleCatLeftHomologyData.π
        ⟨f.hom x, hfx⟩ := by
    change (ShortComplex.moduleCatHomologyIso _).hom
      (ShortComplex.homologyMap (Rep.FiniteCyclicGroup.subCompNormHomMap g f)
        ((tateNegOneπ M ≫ (cyclicTateNegOneIsoHomology M g hg).hom) ⟨x, hx⟩)) = _
    rw [hstep_gen M ⟨x, hx⟩]
    exact (moduleCatHomologyIso_naturality (Rep.FiniteCyclicGroup.subCompNormHomMap g f)
      ⟨x, hx⟩).trans (congrArg _ (Subtype.ext (by
        simp [Rep.FiniteCyclicGroup.subCompNormHomMap_τ₂])))
  simpa [Category.assoc] using hL.trans hR.symm

/-- Natural isomorphism between `Ĥ⁰(G', M)` and degree-`3` homology of the `2`-periodic chain
complex. -/
private def tateZeroIsoPeriodicThree (M : Rep R G') (g : G')
    (hg : ∀ x : G', x ∈ Subgroup.zpowers g) :
    tateZero M ≅ ((Rep.FiniteCyclicGroup.periodicFunctor R g).obj M).homology 3 :=
  cyclicTateZeroIsoHomology M g hg ≪≫
    (Rep.FiniteCyclicGroup.periodicHomologyIsoOdd M g (j := 3) (by decide)).symm

/-- Natural isomorphism between `Ĥ⁻¹(G', M)` and degree-`2` homology of the `2`-periodic chain
complex. -/
private def tateNegOneIsoPeriodicTwo (M : Rep R G') (g : G')
    (hg : ∀ x : G', x ∈ Subgroup.zpowers g) :
    tateNegOne M ≅ ((Rep.FiniteCyclicGroup.periodicFunctor R g).obj M).homology 2 :=
  cyclicTateNegOneIsoHomology M g hg ≪≫
    (Rep.FiniteCyclicGroup.periodicHomologyIsoEven M g (j := 2) (by decide) (by decide)).symm

private theorem tateZeroIsoPeriodicThree_naturality {M N : Rep R G'} (f : M ⟶ N)
    (g : G') (hg : ∀ x : G', x ∈ Subgroup.zpowers g) :
    (tateCohomologyFunctor 0).map f ≫ (tateZeroIsoPeriodicThree N g hg).hom =
      (tateZeroIsoPeriodicThree M g hg).hom ≫
        HomologicalComplex.homologyMap ((Rep.FiniteCyclicGroup.periodicFunctor R g).map f) 3 := by
  simp only [tateZeroIsoPeriodicThree, Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, cyclicTateZeroIsoHomology_naturality f g hg, Category.assoc, Category.assoc]
  congr 1
  rw [Iso.comp_inv_eq, Category.assoc,
    Rep.FiniteCyclicGroup.homologyMap_comp_periodicHomologyIsoOdd g f (j := 3) (by decide),
    Iso.inv_hom_id_assoc]

private theorem tateNegOneIsoPeriodicTwo_naturality {M N : Rep R G'} (f : M ⟶ N)
    (g : G') (hg : ∀ x : G', x ∈ Subgroup.zpowers g) :
    (tateCohomologyFunctor (-1)).map f ≫ (tateNegOneIsoPeriodicTwo N g hg).hom =
      (tateNegOneIsoPeriodicTwo M g hg).hom ≫
        HomologicalComplex.homologyMap ((Rep.FiniteCyclicGroup.periodicFunctor R g).map f) 2 := by
  simp only [tateNegOneIsoPeriodicTwo, Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, cyclicTateNegOneIsoHomology_naturality f g hg, Category.assoc,
    Category.assoc]
  congr 1
  rw [Iso.comp_inv_eq, Category.assoc,
    Rep.FiniteCyclicGroup.homologyMap_comp_periodicHomologyIsoEven
      g f (j := 2) (by decide) (by decide),
    Iso.inv_hom_id_assoc]

end GeneratorModels

section SixTermHexagon

variable [IsCyclic G]

omit [Fintype G] in
/-- Auxiliary chosen generator of the finite cyclic group `G`. -/
private def cyclicGen : G :=
  (isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic G)).choose

omit [Fintype G] in
private theorem cyclicGen_spec (x : G) : x ∈ Subgroup.zpowers (cyclicGen (G := G)) :=
  (isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic G)).choose_spec.ge
    (Subgroup.mem_top x)

/-- The degree-`0` to degree-`(-1)` connecting homomorphism
`δ₀ : Ĥ⁰(G, X₃) ⟶ Ĥ⁻¹(G, X₁)` of the cyclic Tate hexagon, induced by the `2`-periodic complex. -/
def cyclicTateConnectingZero {S : ShortComplex (Rep R G)} (hS : S.ShortExact) :
    tateZero S.X₃ ⟶ tateNegOne S.X₁ :=
  let _ : CommGroup G := IsCyclic.commGroup
  let hT := Rep.FiniteCyclicGroup.shortExact_map_periodicFunctor (cyclicGen (G := G)) hS
  (tateZeroIsoPeriodicThree S.X₃ (cyclicGen (G := G)) (cyclicGen_spec (G := G))).hom ≫
    hT.δ 3 2 (show (ComplexShape.down ℕ).Rel 3 2 from rfl) ≫
    (tateNegOneIsoPeriodicTwo S.X₁ (cyclicGen (G := G)) (cyclicGen_spec (G := G))).inv

omit [IsCyclic G] in
/-- The degree-`(-1)` to degree-`0` connecting homomorphism
`δ₋₁ : Ĥ⁻¹(G, X₃) ⟶ Ĥ⁰(G, X₁)` of the cyclic Tate hexagon. -/
@[expose]
def cyclicTateConnectingNegOne {S : ShortComplex (Rep R G)} (hS : S.ShortExact) :
    tateNegOne S.X₃ ⟶ tateZero S.X₁ :=
  _root_.TateCohomology.δ hS (-1)

omit [IsCyclic G] in
/-- Zero-composition on leg 1: `Ĥ⁰(X₁) ⟶ Ĥ⁰(X₂) ⟶ Ĥ⁰(X₃)`. -/
theorem cyclicTate_zero_f_g (S : ShortComplex (Rep R G)) :
    (tateCohomologyFunctor 0).map S.f ≫ (tateCohomologyFunctor 0).map S.g = 0 := by
  rw [← Functor.map_comp, S.zero, Functor.map_zero]

/-- Shared periodic-complex zero-composition and exactness facts for `cyclicTateConnectingZero`. -/
private theorem cyclicTate_connectingZero_properties {S : ShortComplex (Rep R G)}
    (hS : S.ShortExact) :
    ∃ (h0 : (tateCohomologyFunctor 0).map S.g ≫ cyclicTateConnectingZero hS = 0)
      (h1 : cyclicTateConnectingZero hS ≫ (tateCohomologyFunctor (-1)).map S.f = 0),
      (ShortComplex.mk ((tateCohomologyFunctor 0).map S.g)
        (cyclicTateConnectingZero hS) h0).Exact ∧
      (ShortComplex.mk (cyclicTateConnectingZero hS)
        ((tateCohomologyFunctor (-1)).map S.f) h1).Exact := by
  let _ : CommGroup G := IsCyclic.commGroup
  let g : G := cyclicGen
  have hg : ∀ x : G, x ∈ Subgroup.zpowers g := cyclicGen_spec
  let hT := Rep.FiniteCyclicGroup.shortExact_map_periodicFunctor g hS
  have h32 : (ComplexShape.down ℕ).Rel 3 2 := rfl
  have hsq : (tateZeroIsoPeriodicThree S.X₃ g hg).hom ≫ hT.δ 3 2 h32 =
      cyclicTateConnectingZero hS ≫ (tateNegOneIsoPeriodicTwo S.X₁ g hg).hom := by
    change (tateZeroIsoPeriodicThree S.X₃ g hg).hom ≫ hT.δ 3 2 h32 =
      ((tateZeroIsoPeriodicThree S.X₃ g hg).hom ≫ hT.δ 3 2 h32 ≫
        (tateNegOneIsoPeriodicTwo S.X₁ g hg).inv) ≫
        (tateNegOneIsoPeriodicTwo S.X₁ g hg).hom
    simp [Category.assoc]
  have h0 : (tateCohomologyFunctor 0).map S.g ≫ cyclicTateConnectingZero hS = 0 := by
    change (tateCohomologyFunctor 0).map S.g ≫
        (tateZeroIsoPeriodicThree S.X₃ g hg).hom ≫ hT.δ 3 2 h32 ≫
          (tateNegOneIsoPeriodicTwo S.X₁ g hg).inv = 0
    rw [← Category.assoc, tateZeroIsoPeriodicThree_naturality S.g g hg, Category.assoc]
    have hcomp :
        HomologicalComplex.homologyMap ((Rep.FiniteCyclicGroup.periodicFunctor R g).map S.g) 3 ≫
          hT.δ 3 2 h32 = 0 := hT.comp_δ 3 2 h32
    rw [← Category.assoc (HomologicalComplex.homologyMap _ 3), hcomp, zero_comp, comp_zero]
  have h1 : cyclicTateConnectingZero hS ≫ (tateCohomologyFunctor (-1)).map S.f = 0 := by
    change ((tateZeroIsoPeriodicThree S.X₃ g hg).hom ≫ hT.δ 3 2 h32 ≫
        (tateNegOneIsoPeriodicTwo S.X₁ g hg).inv) ≫ (tateCohomologyFunctor (-1)).map S.f = 0
    have hnat : (tateNegOneIsoPeriodicTwo S.X₁ g hg).inv ≫ (tateCohomologyFunctor (-1)).map S.f =
        HomologicalComplex.homologyMap ((Rep.FiniteCyclicGroup.periodicFunctor R g).map S.f) 2 ≫
          (tateNegOneIsoPeriodicTwo S.X₂ g hg).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← tateNegOneIsoPeriodicTwo_naturality S.f g hg,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [Category.assoc, Category.assoc, hnat]
    have hcomp : hT.δ 3 2 h32 ≫
        HomologicalComplex.homologyMap ((Rep.FiniteCyclicGroup.periodicFunctor R g).map S.f) 2 =
          0 :=
      hT.δ_comp 3 2 h32
    rw [← Category.assoc (hT.δ 3 2 h32), hcomp, zero_comp, comp_zero]
  refine ⟨h0, h1, ?_, ?_⟩
  · exact (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk
      (tateZeroIsoPeriodicThree S.X₂ g hg)
      (tateZeroIsoPeriodicThree S.X₃ g hg)
      (tateNegOneIsoPeriodicTwo S.X₁ g hg)
      (tateZeroIsoPeriodicThree_naturality S.g g hg).symm hsq)).mpr (hT.homology_exact₃ 3 2 h32)
  · exact (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk
      (tateZeroIsoPeriodicThree S.X₃ g hg)
      (tateNegOneIsoPeriodicTwo S.X₁ g hg)
      (tateNegOneIsoPeriodicTwo S.X₂ g hg)
      hsq (tateNegOneIsoPeriodicTwo_naturality S.f g hg).symm)).mpr (hT.homology_exact₁ 3 2 h32)

/-- Zero-composition on leg 2: `Ĥ⁰(X₂) ⟶ Ĥ⁰(X₃) ⟶ Ĥ⁻¹(X₁)`. -/
theorem cyclicTate_zero_g_δ₀ {S : ShortComplex (Rep R G)} (hS : S.ShortExact) :
    (tateCohomologyFunctor 0).map S.g ≫ cyclicTateConnectingZero hS = 0 :=
  (cyclicTate_connectingZero_properties hS).1

/-- Zero-composition on leg 3: `Ĥ⁰(X₃) ⟶ Ĥ⁻¹(X₁) ⟶ Ĥ⁻¹(X₂)`. -/
theorem cyclicTate_δ₀_negOne_f {S : ShortComplex (Rep R G)} (hS : S.ShortExact) :
    cyclicTateConnectingZero hS ≫ (tateCohomologyFunctor (-1)).map S.f = 0 :=
  (cyclicTate_connectingZero_properties hS).2.1

omit [IsCyclic G] in
/-- Zero-composition on leg 4: `Ĥ⁻¹(X₁) ⟶ Ĥ⁻¹(X₂) ⟶ Ĥ⁻¹(X₃)`. -/
theorem cyclicTate_negOne_f_g (S : ShortComplex (Rep R G)) :
    (tateCohomologyFunctor (-1)).map S.f ≫ (tateCohomologyFunctor (-1)).map S.g = 0 := by
  rw [← Functor.map_comp, S.zero, Functor.map_zero]

omit [IsCyclic G] in
/-- Zero-composition on leg 5: `Ĥ⁻¹(X₂) ⟶ Ĥ⁻¹(X₃) ⟶ Ĥ⁰(X₁)`. -/
theorem cyclicTate_negOne_g_δNegOne {S : ShortComplex (Rep R G)} (hS : S.ShortExact) :
    (tateCohomologyFunctor (-1)).map S.g ≫ cyclicTateConnectingNegOne hS = 0 :=
  _root_.TateCohomology.map_δ hS (-1)

omit [IsCyclic G] in
/-- Zero-composition on leg 6: `Ĥ⁻¹(X₃) ⟶ Ĥ⁰(X₁) ⟶ Ĥ⁰(X₂)`. -/
theorem cyclicTate_δNegOne_zero_f {S : ShortComplex (Rep R G)} (hS : S.ShortExact) :
    cyclicTateConnectingNegOne hS ≫ (tateCohomologyFunctor 0).map S.f = 0 :=
  _root_.TateCohomology.δ_map hS (-1)

omit [IsCyclic G] in
/-- Exactness at `Ĥ⁰(G, X₂)`. -/
theorem cyclicTate_exact_zero_mid {S : ShortComplex (Rep R G)} (hS : S.ShortExact) :
    (ShortComplex.mk
      ((tateCohomologyFunctor 0).map S.f)
      ((tateCohomologyFunctor 0).map S.g)
      (cyclicTate_zero_f_g S)).Exact :=
  _root_.TateCohomology.exact₂ hS 0

/-- Exactness at `Ĥ⁰(G, X₃)`. -/
theorem cyclicTate_exact_zero_right {S : ShortComplex (Rep R G)} (hS : S.ShortExact) :
    (ShortComplex.mk
      ((tateCohomologyFunctor 0).map S.g)
      (cyclicTateConnectingZero hS)
      (cyclicTate_zero_g_δ₀ hS)).Exact :=
  (cyclicTate_connectingZero_properties hS).2.2.1

/-- Exactness at `Ĥ⁻¹(G, X₁)`. -/
theorem cyclicTate_exact_negOne_left {S : ShortComplex (Rep R G)} (hS : S.ShortExact) :
    (ShortComplex.mk
      (cyclicTateConnectingZero hS)
      ((tateCohomologyFunctor (-1)).map S.f)
      (cyclicTate_δ₀_negOne_f hS)).Exact :=
  (cyclicTate_connectingZero_properties hS).2.2.2

omit [IsCyclic G] in
/-- Exactness at `Ĥ⁻¹(G, X₂)`. -/
theorem cyclicTate_exact_negOne_mid {S : ShortComplex (Rep R G)} (hS : S.ShortExact) :
    (ShortComplex.mk
      ((tateCohomologyFunctor (-1)).map S.f)
      ((tateCohomologyFunctor (-1)).map S.g)
      (cyclicTate_negOne_f_g S)).Exact :=
  _root_.TateCohomology.exact₂ hS (-1)

omit [IsCyclic G] in
/-- Exactness at `Ĥ⁻¹(G, X₃)`. -/
theorem cyclicTate_exact_negOne_right {S : ShortComplex (Rep R G)} (hS : S.ShortExact) :
    (ShortComplex.mk
      ((tateCohomologyFunctor (-1)).map S.g)
      (cyclicTateConnectingNegOne hS)
      (cyclicTate_negOne_g_δNegOne hS)).Exact :=
  _root_.TateCohomology.exact₃ hS (-1)

omit [IsCyclic G] in
/-- Exactness at `Ĥ⁰(G, X₁)`. -/
theorem cyclicTate_exact_zero_left {S : ShortComplex (Rep R G)} (hS : S.ShortExact) :
    (ShortComplex.mk
      (cyclicTateConnectingNegOne hS)
      ((tateCohomologyFunctor 0).map S.f)
      (cyclicTate_δNegOne_zero_f hS)).Exact :=
  _root_.TateCohomology.exact₁ hS (-1)

/-- **The Six-Term Exact Hexagon of Cyclic Tate Cohomology**: for a finite cyclic group `G` and
any short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of `G`-representations, the six-term cyclic
sequence
`Ĥ⁰(X₁) ⟶ Ĥ⁰(X₂) ⟶ Ĥ⁰(X₃) ⟶ Ĥ⁻¹(X₁) ⟶ Ĥ⁻¹(X₂) ⟶ Ĥ⁻¹(X₃) ⟶ Ĥ⁰(X₁)`
is exact at every vertex. -/
theorem cyclicTate_sixTermExact {S : ShortComplex (Rep R G)} (hS : S.ShortExact) :
    (ShortComplex.mk
        ((tateCohomologyFunctor 0).map S.f)
        ((tateCohomologyFunctor 0).map S.g)
        (cyclicTate_zero_f_g S)).Exact ∧
      (ShortComplex.mk
        ((tateCohomologyFunctor 0).map S.g)
        (cyclicTateConnectingZero hS)
        (cyclicTate_zero_g_δ₀ hS)).Exact ∧
      (ShortComplex.mk
        (cyclicTateConnectingZero hS)
        ((tateCohomologyFunctor (-1)).map S.f)
        (cyclicTate_δ₀_negOne_f hS)).Exact ∧
      (ShortComplex.mk
        ((tateCohomologyFunctor (-1)).map S.f)
        ((tateCohomologyFunctor (-1)).map S.g)
        (cyclicTate_negOne_f_g S)).Exact ∧
      (ShortComplex.mk
        ((tateCohomologyFunctor (-1)).map S.g)
        (cyclicTateConnectingNegOne hS)
        (cyclicTate_negOne_g_δNegOne hS)).Exact ∧
      (ShortComplex.mk
        (cyclicTateConnectingNegOne hS)
        ((tateCohomologyFunctor 0).map S.f)
        (cyclicTate_δNegOne_zero_f hS)).Exact :=
  ⟨cyclicTate_exact_zero_mid hS, cyclicTate_exact_zero_right hS,
    cyclicTate_exact_negOne_left hS, cyclicTate_exact_negOne_mid hS,
    cyclicTate_exact_negOne_right hS, cyclicTate_exact_zero_left hS⟩

end SixTermHexagon

end CyclicPeriodicityAndHexagon

/-! ### 5. The Herbrand Quotient -/

section HerbrandQuotient

variable {R : Type u} {G : Type u} [CommRing R] [Group G] [Fintype G]

/-- The **Herbrand quotient** `h(G, M) = |Ĥ⁰(G, M)| / |Ĥ⁻¹(G, M)|` in `ℚ`. -/
def herbrandQuotient (M : Rep R G) : ℚ :=
  TauCeti.TateCohomology.herbrandQuotient M

/-- Explicit formula `herbrandQuotient M = |Ĥ⁰(G, M)| / |Ĥ⁻¹(G, M)|`. -/
theorem herbrandQuotient_def (M : Rep R G) :
    herbrandQuotient M = (Nat.card (tateZero M) : ℚ) / (Nat.card (tateNegOne M) : ℚ) :=
  TauCeti.TateCohomology.herbrandQuotient_def M

/-- The Herbrand quotient vanishes iff at least one of `Ĥ⁰(G, M)` or `Ĥ⁻¹(G, M)` is infinite. -/
theorem herbrandQuotient_eq_zero_iff (M : Rep R G) :
    herbrandQuotient M = 0 ↔ Infinite (tateZero M) ∨ Infinite (tateNegOne M) :=
  TauCeti.TateCohomology.herbrandQuotient_eq_zero_iff

/-- Isomorphic representations have equal Herbrand quotients. -/
theorem herbrandQuotient_eq_of_iso {M N : Rep R G} (e : M ≅ N) :
    herbrandQuotient M = herbrandQuotient N :=
  TauCeti.TateCohomology.herbrandQuotient_eq_of_iso e

/-- The Herbrand quotient of the trivial `ℤ`-module `ℤ` equals `|G|`. -/
theorem herbrandQuotient_trivial_int_eq_card {H : Type} [Group H] [Fintype H] :
    herbrandQuotient (Rep.trivial ℤ H ℤ) = (Nat.card H : ℚ) :=
  TauCeti.TateCohomology.herbrandQuotient_trivial_int_eq_card H

/-- Exact alternating cardinality product across the cyclic six-term hexagon. -/
theorem natCard_tate_hexagon_mul [IsCyclic G] {S : ShortComplex (Rep R G)} (hS : S.ShortExact) :
    Nat.card (tateZero S.X₁) * Nat.card (tateZero S.X₃) * Nat.card (tateNegOne S.X₂) =
      Nat.card (tateNegOne S.X₁) * Nat.card (tateNegOne S.X₃) * Nat.card (tateZero S.X₂) :=
  TauCeti.TateCohomology.natCard_tateCohomology_mul_of_shortExact hS

/-- **Multiplicativity of the Herbrand quotient**: for a short exact sequence
`0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of representations of a finite cyclic group,
`h(G, X₂) = h(G, X₁) · h(G, X₃)`. -/
theorem herbrandQuotient_shortExact_mul [IsCyclic G] {S : ShortComplex (Rep R G)}
    (hS : S.ShortExact) [Finite (tateNegOne S.X₁)] [Finite (tateNegOne S.X₃)] :
    herbrandQuotient S.X₂ = herbrandQuotient S.X₁ * herbrandQuotient S.X₃ :=
  TauCeti.TateCohomology.herbrandQuotient_eq_mul_of_shortExact hS

/-- **Finite modules have Herbrand quotient `1`**: for every finite `G`-module `M` over a finite
cyclic group `G`, `h(G, M) = 1`. -/
theorem herbrandQuotient_finite_eq_one [IsCyclic G] (M : Rep R G) [Finite M] :
    herbrandQuotient M = 1 :=
  TauCeti.TateCohomology.herbrandQuotient_eq_one_of_finite M

/-- **Shapiro invariance for Herbrand quotients**: `h(G, Coind_S^G A) = h(S, A)`. -/
theorem herbrandQuotient_coind [IsCyclic G] (S : Subgroup G) [Fintype S] (A : Rep R S) :
    herbrandQuotient (Rep.coind S.subtype A) = herbrandQuotient A :=
  TauCeti.TateCohomology.herbrandQuotient_coind S A

/-- A morphism of representations of a finite cyclic group with finite kernel and finite cokernel
preserves the Herbrand quotient. -/
theorem herbrandQuotient_eq_of_finite_kernel_cokernel [IsCyclic G] {M N : Rep R G}
    (f : M ⟶ N) [Finite ↑(kernel f)] [Finite ↑(cokernel f)] :
    herbrandQuotient M = herbrandQuotient N :=
  TauCeti.TateCohomology.herbrandQuotient_eq_of_finite_kernel_of_finite_cokernel f

end HerbrandQuotient

/-! ### 6. Concrete Examples -/

section ConcreteWitnesses

/-- The cyclic group of order `2`, realized as `Multiplicative (ZMod 2)`. -/
abbrev C2 : Type := Multiplicative (ZMod 2)

/-- `Nat.card (Ĥ⁰(C₂, ℤ)) = 2` for the trivial `C₂`-module `ℤ`. -/
theorem natCard_tateZero_trivial_int_zmod2 :
    Nat.card (tateZero (Rep.trivial ℤ C2 ℤ)) = 2 := by
  rw [tateZero_def, TauCeti.TateCohomology.natCard_tateCohomology_zero_trivial_int_eq_card]
  simp [C2]

/-- `Nat.card (Ĥ⁻¹(C₂, ℤ)) = 1` for the trivial `C₂`-module `ℤ`. -/
theorem natCard_tateNegOne_trivial_int_zmod2 :
    Nat.card (tateNegOne (Rep.trivial ℤ C2 ℤ)) = 1 := by
  rw [tateNegOne_def]
  exact Nat.card_unique

/-- `h(C₂, ℤ) = 2` for the trivial `C₂`-module `ℤ`. -/
theorem herbrandQuotient_trivial_int_zmod2 :
    herbrandQuotient (Rep.trivial ℤ C2 ℤ) = 2 := by
  rw [herbrandQuotient_trivial_int_eq_card]
  simp [C2]

/-- `h(C₂, ℤ/2ℤ) = 1` for the finite trivial `C₂`-module `ℤ/2ℤ`. -/
theorem herbrandQuotient_trivial_zmod2_zmod2 :
    herbrandQuotient (Rep.trivial ℤ C2 (ZMod 2)) = 1 :=
  herbrandQuotient_finite_eq_one (Rep.trivial ℤ C2 (ZMod 2))

/-- `Nat.card (Ĥ⁰(C₂, ℤ/2ℤ)) = 2` for the finite trivial `C₂`-module `ℤ/2ℤ`. -/
theorem natCard_tateZero_trivial_zmod2_zmod2 :
    Nat.card (tateZero (Rep.trivial ℤ C2 (ZMod 2))) = 2 := by
  have hnorm : normMap (Rep.trivial ℤ C2 (ZMod 2)) = 0 := by
    ext x
    rw [normMap_def, Representation.norm_trivial_apply]
    have hcard : Nat.card C2 = 2 := by simp [C2]
    rw [hcard]
    simp only [LinearMap.zero_apply]
    decide +revert
  have hrange : LinearMap.range (normMap (Rep.trivial ℤ C2 (ZMod 2))) = ⊥ := by
    rw [hnorm, LinearMap.range_zero]
  have hinv : (Rep.trivial ℤ C2 (ZMod 2)).ρ.invariants = ⊤ := by
    ext x
    simp [Representation.invariants]
  have hcard := natCard_invariants_eq_natCard_range_normMap_mul_tateZero
    (Rep.trivial ℤ C2 (ZMod 2))
  rw [hrange, hinv] at hcard
  have hbot : Nat.card (⊥ : Submodule ℤ (ZMod 2)) = 1 := Nat.card_unique
  have htop : Nat.card (⊤ : Submodule ℤ (ZMod 2)) = 2 := by
    rw [Nat.card_congr Submodule.topEquiv.toEquiv]
    simp
  rw [hbot, htop, one_mul] at hcard
  exact hcard.symm

/-- `Nat.card (Ĥ⁻¹(C₂, ℤ/2ℤ)) = 2` for the finite trivial `C₂`-module `ℤ/2ℤ`. -/
theorem natCard_tateNegOne_trivial_zmod2_zmod2 :
    Nat.card (tateNegOne (Rep.trivial ℤ C2 (ZMod 2))) = 2 := by
  have h :=
    TauCeti.TateCohomology.natCard_tateCohomology_zero_eq_natCard_tateCohomology_negOne_of_finite
      (Rep.trivial ℤ C2 (ZMod 2))
  exact h.symm.trans natCard_tateZero_trivial_zmod2_zmod2

/-- Vanishing of Tate cohomology on the left regular `ℤ[C₂]`-module in every degree `n : ℤ`. -/
theorem isZero_tateCohomology_leftRegular_zmod2 (n : ℤ) :
    IsZero (tateCohomology (Rep.leftRegular ℤ C2) n) :=
  isZero_tateCohomology_leftRegular n

/-- The canonical short complex `ℤ --(·2)--> ℤ ----> ℤ/2ℤ` of trivial `C₂`-modules. -/
abbrev mulTwoShortComplex : ShortComplex (Rep ℤ C2) where
  X₁ := Rep.trivial ℤ C2 ℤ
  X₂ := Rep.trivial ℤ C2 ℤ
  X₃ := Rep.trivial ℤ C2 (ZMod 2)
  f := (Rep.trivialFunctor ℤ C2).map (ModuleCat.ofHom (2 • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)))
  g := (Rep.trivialFunctor ℤ C2).map (ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap)
  zero := by
    rw [← Functor.map_comp]
    have h0 : ModuleCat.ofHom (2 • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) ≫
        ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap = 0 := by
      ext
      decide
    rw [h0, Functor.map_zero]

/-- The sequence `0 ⟶ ℤ --(·2)--> ℤ ⟶ ℤ/2ℤ ⟶ 0` of trivial `C₂`-modules is short exact. -/
theorem mulTwoShortComplex_shortExact : mulTwoShortComplex.ShortExact := by
  let S₀ : ShortComplex (ModuleCat ℤ) :=
    ShortComplex.mk
      (ModuleCat.ofHom (2 • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)))
      (ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap)
      (by ext; decide)
  have hS₀ : S₀.ShortExact := by
    refine ModuleCat.shortComplex_shortExact S₀ ?_ ?_ ?_
    · intro x
      change (x : ZMod 2) = 0 ↔ ∃ y : ℤ, (2 : ℕ) • y = x
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨k, by rw [two_smul]; omega⟩
      · rintro ⟨k, rfl⟩
        exact ⟨k, by rw [two_smul]; omega⟩
    · intro x y hxy
      have h : (2 : ℤ) * (x : ℤ) = (2 : ℤ) * (y : ℤ) := by
        simpa [two_smul, two_mul] using (show (2 : ℕ) • (x : ℤ) = (2 : ℕ) • (y : ℤ) from hxy)
      exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h
    · intro z
      let z' : ZMod 2 := z
      exact ⟨(z'.val : ℤ), by change ((z'.val : ℤ) : ZMod 2) = z'; simp⟩
  exact Rep.shortExact_map_trivialFunctor hS₀

/-- Concrete witness of `cyclicTate_sixTermExact` on `0 ⟶ ℤ --(·2)--> ℤ ⟶ ℤ/2ℤ ⟶ 0`. -/
theorem mulTwoShortComplex_sixTermExact :
    (ShortComplex.mk
        ((tateCohomologyFunctor 0).map mulTwoShortComplex.f)
        ((tateCohomologyFunctor 0).map mulTwoShortComplex.g)
        (cyclicTate_zero_f_g mulTwoShortComplex)).Exact ∧
      (ShortComplex.mk
        ((tateCohomologyFunctor 0).map mulTwoShortComplex.g)
        (cyclicTateConnectingZero mulTwoShortComplex_shortExact)
        (cyclicTate_zero_g_δ₀ mulTwoShortComplex_shortExact)).Exact ∧
      (ShortComplex.mk
        (cyclicTateConnectingZero mulTwoShortComplex_shortExact)
        ((tateCohomologyFunctor (-1)).map mulTwoShortComplex.f)
        (cyclicTate_δ₀_negOne_f mulTwoShortComplex_shortExact)).Exact ∧
      (ShortComplex.mk
        ((tateCohomologyFunctor (-1)).map mulTwoShortComplex.f)
        ((tateCohomologyFunctor (-1)).map mulTwoShortComplex.g)
        (cyclicTate_negOne_f_g mulTwoShortComplex)).Exact ∧
      (ShortComplex.mk
        ((tateCohomologyFunctor (-1)).map mulTwoShortComplex.g)
        (cyclicTateConnectingNegOne mulTwoShortComplex_shortExact)
        (cyclicTate_negOne_g_δNegOne mulTwoShortComplex_shortExact)).Exact ∧
      (ShortComplex.mk
        (cyclicTateConnectingNegOne mulTwoShortComplex_shortExact)
        ((tateCohomologyFunctor 0).map mulTwoShortComplex.f)
        (cyclicTate_δNegOne_zero_f mulTwoShortComplex_shortExact)).Exact :=
  cyclicTate_sixTermExact mulTwoShortComplex_shortExact

/-- Concrete numerical witness of Herbrand quotient multiplicativity `2 = 2 · 1` on
`0 ⟶ ℤ --(·2)--> ℤ ⟶ ℤ/2ℤ ⟶ 0`. -/
theorem mulTwoShortComplex_herbrandQuotient_mul :
    herbrandQuotient mulTwoShortComplex.X₂ =
      herbrandQuotient mulTwoShortComplex.X₁ * herbrandQuotient mulTwoShortComplex.X₃ ∧
      herbrandQuotient mulTwoShortComplex.X₁ = 2 ∧
      herbrandQuotient mulTwoShortComplex.X₂ = 2 ∧
      herbrandQuotient mulTwoShortComplex.X₃ = 1 := by
  have hmul :
      herbrandQuotient mulTwoShortComplex.X₂ =
        herbrandQuotient mulTwoShortComplex.X₁ * herbrandQuotient mulTwoShortComplex.X₃ :=
    herbrandQuotient_shortExact_mul mulTwoShortComplex_shortExact
  exact ⟨hmul, herbrandQuotient_trivial_int_zmod2, herbrandQuotient_trivial_int_zmod2,
    herbrandQuotient_trivial_zmod2_zmod2⟩

end ConcreteWitnesses

end RepresentationTheory.TateVermaBurnside

