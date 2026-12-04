module

public import PaperLib.Analysis.CStarAlgebra.ModelTheory.KirchbergPermanence
public import PaperLib.Analysis.CStarModelTheory.Subhomogeneous
public import PaperLib.Meta.Megatheorem

import PaperLib.Analysis.CStarModelTheory.FreeGroupGap
import PaperLib.Analysis.CStarModelTheory.FreeGroupNuclearity
import PaperLib.Analysis.CStarModelTheory.LocalLifting
import PaperLib.Analysis.CStarModelTheory.MatrixTraceGap
import PaperLib.Analysis.CStarModelTheory.NuclearSubmodel
import PaperLib.Analysis.CStarModelTheory.TracialGNSInjectivity
import PaperLib.Analysis.CStarModelTheory.UltrapowerWEP

/-!
# Ultrapower WEP Subhomogeneity and Non-Existence of Nuclear Elementary Models

This module establishes Ozawa/Goldbring–Sinclair's ultrapower-WEP subhomogeneity megatheorem
together with unconditional proofs (under standard Lean axioms) of the
Farah–Hart–Lupini–Robert–Tikuisis–Vignati–Winter / Junge–Pisier obstructions showing that neither
$C^*_r(\mathbf{F}_S)$ ($2 \le |S|$) nor nonprincipal matrix ultraproducts
$\prod_\omega M_{n+1}(\mathbb{C})$ admit a nuclear elementary model, as well as their standard
corollaries and boundary sharpness witnesses:

All declarations in this module live in `PaperLib.CStarAlgebra`:

1. **Unconditional nuclear-model obstructions and witnesses (under standard Lean axioms)**:
   - `PaperLib.CStarAlgebra.HasNoNuclearElementarilyEquivalentModel` and invariance / nuclearity
     API.
   - `not_isNuclear_of_elementarilyEquivalent_reducedGroupCStarAlgebra_freeGroup`: for every
     generating type `S` with `2 ≤ ENat.card S`, no nuclear unital $C^*$-algebra is elementarily
     equivalent to `ReducedGroupCStarAlgebra (FreeGroup S)`.
   - `not_isNuclear_of_elementarilyEquivalent_matrixUltraproduct`: for every nonprincipal
     `ω : Ultrafilter ℕ`, no nuclear unital $C^*$-algebra is elementarily equivalent to
     `MatrixUltraproduct ω`.
   - `hasNoNuclearElementarilyEquivalentModel_reducedGroupCStarAlgebra_freeGroup`,
     `hasNoNuclearElementarilyEquivalentModel_reducedFreeGroupCStarAlgebra`,
     `hasNoNuclearElementarilyEquivalentModel_matrixUltraproduct`: packaging via
     `HasNoNuclearElementarilyEquivalentModel`.
   - `isSubhomogeneous_of_subsingleton`: unconditional base case for subsingleton unital
     $C^*$-algebras.
   - `hasWEP_cstarUltrapower_pure_boundedOperators_l2Nat`,
     `not_forall_hasWEP_cstarUltrapower_imp_isSubhomogeneous`: sharpness showing that dropping
     `IsNonprincipal ω` fails on $\mathcal{B}(\ell^2(\mathbb{N}))^{\mathrm{pure}\, n}$.
   - `not_hasNoNuclearElementarilyEquivalentModel_matrixUltraproduct_pure`,
     `exists_nuclear_model_reducedGroupCStarAlgebra_freeGroup_of_isEmpty`: sharpness counterexamples
     for dropping `IsNonprincipal ω` and `2 ≤ ENat.card S`.
2. **Canonical megatheorem**:
   - `PaperLib.CStarAlgebra.isSubhomogeneous_of_hasWEP_cstarUltrapower`: if `A^\omega` has WEP for a
     nonprincipal ultrafilter `ω : Ultrafilter ℕ`, then `A` is subhomogeneous.
3. **`@[megatheorem_corollary]` consequences (depending on
   `isSubhomogeneous_of_hasWEP_cstarUltrapower` and `KirchbergPermanence`)**:
   - `not_hasWEP_cstarUltrapower_boundedOperators_l2Nat`,
     `not_isSemanticallyAxiomatizableClass_hasWEP`,
     `not_isAxiomatizableClass_hasWEP`,
     `not_isForallExistsAxiomatizableClass_hasWEP`:
     $\mathcal{B}(\ell^2(\mathbb{N}))^\omega$ fails WEP for nonprincipal `ω`, so `HasWEP` is not
     axiomatizable.
   - `isWeakQWEPWitness_of_elementarilyEquivalent_reducedGroupCStarAlgebra_freeGroup`,
     `isWeakQWEPWitness_of_elementarilyEquivalent_reducedFreeGroup`,
     `isWeakQWEPWitness_of_elementarilyEquivalent_matrixUltraproduct`,
     `isWeakQWEPWitness_of_reducedFreeGroup_or_matrixUltraproduct`,
     `weakQWEPConjecture_of_reducedFreeGroup_or_matrixUltraproduct`: elementary equivalence criteria
     producing witnesses to `WeakQWEPConjecture`.

## Main declarations

In `PaperLib.CStarAlgebra`:

- `HasNoNuclearElementarilyEquivalentModel` (with `_def`, `_iff`, `.not_isNuclear`,
  `.of_elementarilyEquivalent`, `hasNoNuclearElementarilyEquivalentModel_congr`, etc.)
- `isSubhomogeneous_of_subsingleton`,
  `hasWEP_cstarUltrapower_pure_boundedOperators_l2Nat`,
  `not_forall_hasWEP_cstarUltrapower_imp_isSubhomogeneous`,
  `not_hasNoNuclearElementarilyEquivalentModel_complex`,
  `not_hasNoNuclearElementarilyEquivalentModel_matrixUltraproduct_pure`,
  `exists_nuclear_model_reducedGroupCStarAlgebra_freeGroup_of_isEmpty`
- `not_isNuclear_of_elementarilyEquivalent_reducedGroupCStarAlgebra_freeGroup`,
  `not_isNuclear_of_elementarilyEquivalent_matrixUltraproduct`,
  `hasNoNuclearElementarilyEquivalentModel_reducedGroupCStarAlgebra_freeGroup`,
  `hasNoNuclearElementarilyEquivalentModel_reducedFreeGroupCStarAlgebra`,
  `hasNoNuclearElementarilyEquivalentModel_matrixUltraproduct`
- `isSubhomogeneous_of_hasWEP_cstarUltrapower`
- `not_hasWEP_cstarUltrapower_boundedOperators_l2Nat`,
  `not_isSemanticallyAxiomatizableClass_hasWEP`,
  `not_isAxiomatizableClass_hasWEP`,
  `not_isForallExistsAxiomatizableClass_hasWEP`
- `isWeakQWEPWitness_of_elementarilyEquivalent_reducedGroupCStarAlgebra_freeGroup`,
  `isWeakQWEPWitness_of_elementarilyEquivalent_reducedFreeGroup`,
  `isWeakQWEPWitness_of_elementarilyEquivalent_matrixUltraproduct`,
  `isWeakQWEPWitness_of_reducedFreeGroup_or_matrixUltraproduct`,
  `weakQWEPConjecture_of_reducedFreeGroup_or_matrixUltraproduct`
-/

public section

open CStarAlgebra
open scoped ComplexOrder CStarAlgebra

namespace PaperLib.CStarAlgebra

universe u u' v

/-! ### 1. Absence of nuclear elementary models and boundary witnesses (under standard Lean axioms)
-/

section StandardLeanAxioms

/-- A unital $C^*$-algebra `A : Type u` has no nuclear elementary model in `Type v` if no nuclear
unital $C^*$-algebra `B : Type v` is elementarily equivalent to `A`. -/
@[expose] def HasNoNuclearElementarilyEquivalentModel (A : Type u) [CStarAlgebra A] : Prop :=
  ∀ (B : Type v) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
    ElementarilyEquivalent A B → ¬ IsNuclearCStarAlgebra B

/-- Definitional unfolding of `PaperLib.CStarAlgebra.HasNoNuclearElementarilyEquivalentModel`. -/
theorem hasNoNuclearElementarilyEquivalentModel_def (A : Type u) [CStarAlgebra A] :
    HasNoNuclearElementarilyEquivalentModel.{u, v} A =
      ∀ (B : Type v) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
        ElementarilyEquivalent A B → ¬ IsNuclearCStarAlgebra B := rfl

@[grind =]
lemma hasNoNuclearElementarilyEquivalentModel_iff {A : Type u} [CStarAlgebra A] :
    HasNoNuclearElementarilyEquivalentModel.{u, v} A ↔
      ∀ (B : Type v) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
        ElementarilyEquivalent A B → ¬ IsNuclearCStarAlgebra B := Iff.rfl

lemma HasNoNuclearElementarilyEquivalentModel.not_isNuclear {A : Type u} {B : Type v}
    [CStarAlgebra A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (hA : HasNoNuclearElementarilyEquivalentModel.{u, v} A) (hAB : ElementarilyEquivalent A B) :
    ¬ IsNuclearCStarAlgebra B :=
  hA B hAB

lemma HasNoNuclearElementarilyEquivalentModel.not_isNuclear_self {A : Type u} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A]
    (hA : HasNoNuclearElementarilyEquivalentModel.{u, u} A) : ¬ IsNuclearCStarAlgebra A :=
  hA A (ElementarilyEquivalent.refl A)

/-- `HasNoNuclearElementarilyEquivalentModel` is preserved under elementary equivalence. -/
lemma HasNoNuclearElementarilyEquivalentModel.of_elementarilyEquivalent {A : Type u} {B : Type u'}
    [CStarAlgebra A] [CStarAlgebra B] (hA : HasNoNuclearElementarilyEquivalentModel.{u, v} A)
    (hAB : ElementarilyEquivalent A B) : HasNoNuclearElementarilyEquivalentModel.{u', v} B :=
  fun C _ _ _ hBC ↦ hA C (hAB.trans hBC)

/-- `HasNoNuclearElementarilyEquivalentModel` is invariant under elementary equivalence. -/
lemma hasNoNuclearElementarilyEquivalentModel_congr_of_elementarilyEquivalent
    {A : Type u} {B : Type u'} [CStarAlgebra A] [CStarAlgebra B]
    (hAB : ElementarilyEquivalent A B) :
    HasNoNuclearElementarilyEquivalentModel.{u, v} A ↔
      HasNoNuclearElementarilyEquivalentModel.{u', v} B :=
  ⟨fun h ↦ h.of_elementarilyEquivalent hAB, fun h ↦ h.of_elementarilyEquivalent hAB.symm⟩

/-- `HasNoNuclearElementarilyEquivalentModel` is invariant under unital $*$-algebra isomorphisms.
-/
lemma hasNoNuclearElementarilyEquivalentModel_congr {A : Type u} {B : Type u'}
    [CStarAlgebra A] [CStarAlgebra B] (e : A ≃⋆ₐ[ℂ] B) :
    HasNoNuclearElementarilyEquivalentModel.{u, v} A ↔
      HasNoNuclearElementarilyEquivalentModel.{u', v} B :=
  hasNoNuclearElementarilyEquivalentModel_congr_of_elementarilyEquivalent
    (ElementarilyEquivalent.of_starAlgEquiv e)

/-- No nuclear unital $C^*$-algebra has no nuclear elementary model. -/
lemma not_hasNoNuclearElementarilyEquivalentModel_of_isNuclear {A : Type u} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (hA : IsNuclearCStarAlgebra A) :
    ¬ HasNoNuclearElementarilyEquivalentModel.{u, u} A :=
  fun h ↦ h.not_isNuclear_self hA

/-- Base case: $\mathbb{C}$ is nuclear and hence fails
`HasNoNuclearElementarilyEquivalentModel`. -/
lemma not_hasNoNuclearElementarilyEquivalentModel_complex :
    ¬ HasNoNuclearElementarilyEquivalentModel.{0, 0} ℂ :=
  not_hasNoNuclearElementarilyEquivalentModel_of_isNuclear isNuclearCStarAlgebra_complex

/-- Unconditional base case for subhomogeneity: every subsingleton unital $C^*$-algebra is
subhomogeneous. -/
theorem isSubhomogeneous_of_subsingleton (A : Type u) [CStarAlgebra A] [Subsingleton A] :
    IsSubhomogeneous A := by
  have : Subsingleton (CStarMatrix (Fin 0) (Fin 0) ℂ) :=
    ⟨fun X Y ↦ by ext i; exact i.elim0⟩
  have : Subsingleton C(PUnit.{u + 1}, CStarMatrix (Fin 0) (Fin 0) ℂ) :=
    ⟨fun f g ↦ ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _⟩
  exact ⟨0, PUnit.{u + 1}, inferInstance, inferInstance,
    { toFun := fun _ ↦ 0
      map_one' := Subsingleton.elim _ _
      map_mul' := fun _ _ ↦ Subsingleton.elim _ _
      map_zero' := rfl
      map_add' := fun _ _ ↦ Subsingleton.elim _ _
      commutes' := fun _ ↦ Subsingleton.elim _ _
      map_star' := fun _ ↦ Subsingleton.elim _ _ },
    fun _ _ _ ↦ Subsingleton.elim _ _⟩

/-- Sharpness witness for nonprincipality: for every $n \in \mathbb{N}$, the principal ultrapower
$\mathcal{B}(\ell^2(\mathbb{N}))^{\mathrm{pure}\, n}$ unconditionally has the WEP. -/
theorem hasWEP_cstarUltrapower_pure_boundedOperators_l2Nat (n : ℕ) :
    HasWEP (CStarUltrapower (pure n) (L2Nat →L[ℂ] L2Nat)) :=
  (hasWEP_boundedOperators L2Nat).of_starAlgEquiv
    (CStarUltraproduct.principalEquiv (A := fun _ : ℕ ↦ (L2Nat →L[ℂ] L2Nat)) n).symm

/-- Sharpness of `IsNonprincipal ω` in `isSubhomogeneous_of_hasWEP_cstarUltrapower`: dropping
nonprincipality allows `CStarUltrapower (pure 0) (L2Nat →L[ℂ] L2Nat)` to have WEP even though
`L2Nat →L[ℂ] L2Nat` is not subhomogeneous. -/
theorem not_forall_hasWEP_cstarUltrapower_imp_isSubhomogeneous :
    ¬ ∀ (ω : Ultrafilter ℕ) (A : Type) [CStarAlgebra A],
      HasWEP (CStarUltrapower ω A) → IsSubhomogeneous A := fun h ↦
  not_isSubhomogeneous_boundedOperators_l2Nat
    (h (pure 0) (L2Nat →L[ℂ] L2Nat) (hasWEP_cstarUltrapower_pure_boundedOperators_l2Nat 0))

/-- Sharpness of nonprincipality in matrix ultraproducts: for every $n \in \mathbb{N}$,
`MatrixUltraproduct (pure n)` is nuclear and therefore has a nuclear elementary model. -/
theorem not_hasNoNuclearElementarilyEquivalentModel_matrixUltraproduct_pure (n : ℕ) :
    ¬ HasNoNuclearElementarilyEquivalentModel.{0, 0} (MatrixUltraproduct (pure n)) :=
  fun h ↦ h (MatrixUltraproduct (pure n)) (ElementarilyEquivalent.refl _)
    (isNuclearCStarAlgebra_matrixUltraproduct_pure n)

/-- Dropping `IsNonprincipal ω` from `hasNoNuclearElementarilyEquivalentModel_matrixUltraproduct`
is false under standard Lean axioms. -/
theorem not_forall_hasNoNuclearModel_matrixUltraproduct :
    ¬ ∀ ω : Ultrafilter ℕ, HasNoNuclearElementarilyEquivalentModel.{0, 0} (MatrixUltraproduct ω) :=
  fun h ↦ not_hasNoNuclearElementarilyEquivalentModel_matrixUltraproduct_pure 0 (h (pure 0))

/-- Sharpness of `2 ≤ ENat.card S`: when `S` is empty, `ReducedGroupCStarAlgebra (FreeGroup S)` is
unconditionally nuclear and therefore is elementarily equivalent to a nuclear model (itself). -/
theorem exists_nuclear_model_reducedGroupCStarAlgebra_freeGroup_of_isEmpty
    (S : Type u) [IsEmpty S] :
    ∃ (B : Type u) (_ : CStarAlgebra B) (_ : PartialOrder B) (_ : StarOrderedRing B),
      ElementarilyEquivalent (ReducedGroupCStarAlgebra (FreeGroup S)) B ∧
        IsNuclearCStarAlgebra B :=
  ⟨ReducedGroupCStarAlgebra (FreeGroup S), inferInstance, inferInstance, inferInstance,
    ElementarilyEquivalent.refl _,
    isNuclearCStarAlgebra_reducedGroupCStarAlgebra_of_subsingleton (FreeGroup S)⟩

/-- **Absence of nuclear elementary models for reduced free group $C^*$-algebras**
(Farah–Hart–Lupini–Robert–Tikuisis–Vignati–Winter 2021, Theorem 7.2.2 and Corollary 7.2.5): for
every generating type `S` with `2 ≤ ENat.card S`, no nuclear unital $C^*$-algebra `B : Type v` is
elementarily equivalent to `ReducedGroupCStarAlgebra (FreeGroup S)`. -/
theorem not_isNuclear_of_elementarilyEquivalent_reducedGroupCStarAlgebra_freeGroup
    {S : Type u} (hS : 2 ≤ ENat.card S)
    {B : Type v} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (hAB : ElementarilyEquivalent (ReducedGroupCStarAlgebra (FreeGroup S)) B) :
    ¬ IsNuclearCStarAlgebra B := by
  intro hBNuc
  have hB_cpap : HasUnitalCPAP B := isNuclearCStarAlgebra_iff_hasUnitalCPAP.mp hBNuc
  obtain ⟨B₀, hB₀_closed, hB₀_sep, hB₀_elem, hB₀_cpap⟩ :=
    NuclearSubmodel.exists_separable_elementarySubalgebra_cpap hB_cpap
  have _ : IsClosed (B₀ : Set B) := hB₀_closed
  have _ : TopologicalSpace.SeparableSpace B₀ := hB₀_sep
  have hB₀_cpap' : HasUnitalCPAP B₀ := hB₀_cpap
  have hAB₀ : ElementarilyEquivalent (ReducedGroupCStarAlgebra (FreeGroup S)) B₀ :=
    hAB.trans hB₀_elem.isElementaryCStarEmbedding.elementarilyEquivalent.symm
  obtain ⟨τ, hτ, huniq, hinf, F, ε, hε, hgap⟩ :=
    not_approxCentral_contraction_of_elementarilyEquivalent_reducedGroupCStarAlgebra_freeGroup
      hS hAB₀
  obtain ⟨b, hb, hbgns, hbtr, hcomm⟩ :=
    exists_approxCentral_contraction_of_hasUnitalCPAP hB₀_cpap' τ hτ huniq hinf F hε
  obtain ⟨x, hx, hle⟩ := hgap b hb hbgns hbtr
  exact absurd hle (not_le_of_gt (hcomm x hx))

/-- **Absence of nuclear elementary models for nonprincipal matrix ultraproducts** (Junge–Pisier
1995; Farah–Hart–Lupini–Robert–Tikuisis–Vignati–Winter 2021, Proposition 7.2.3 and Corollary 7.2.5):
for every nonprincipal ultrafilter `ω` on $\mathbb{N}$, no nuclear unital $C^*$-algebra `B : Type v`
is elementarily equivalent to `MatrixUltraproduct ω` ($\prod_\omega M_{n+1}(\mathbb{C})$). -/
theorem not_isNuclear_of_elementarilyEquivalent_matrixUltraproduct
    (ω : Ultrafilter ℕ) (hω : IsNonprincipal ω)
    {B : Type v} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (hAB : ElementarilyEquivalent (MatrixUltraproduct ω) B) :
    ¬ IsNuclearCStarAlgebra B := by
  intro hBNuc
  have hB_cpap : HasUnitalCPAP B := isNuclearCStarAlgebra_iff_hasUnitalCPAP.mp hBNuc
  obtain ⟨B₀, hB₀_closed, hB₀_sep, hB₀_elem, hB₀_cpap⟩ :=
    NuclearSubmodel.exists_separable_elementarySubalgebra_cpap hB_cpap
  have _ : IsClosed (B₀ : Set B) := hB₀_closed
  have _ : TopologicalSpace.SeparableSpace B₀ := hB₀_sep
  have hB₀_cpap' : HasUnitalCPAP B₀ := hB₀_cpap
  have hAB₀ : ElementarilyEquivalent (MatrixUltraproduct ω) B₀ :=
    hAB.trans hB₀_elem.isElementaryCStarEmbedding.elementarilyEquivalent.symm
  obtain ⟨τ, hτ, huniq, hinf, F, ε, hε, hgap⟩ :=
    not_approxCentral_contraction_of_elementarilyEquivalent_matrixUltraproduct ω hω hAB₀
  obtain ⟨b, hb, hbgns, hbtr, hcomm⟩ :=
    exists_approxCentral_contraction_of_hasUnitalCPAP hB₀_cpap' τ hτ huniq hinf F hε
  obtain ⟨x, hx, hle⟩ := hgap b hb hbgns hbtr
  exact absurd hle (not_le_of_gt (hcomm x hx))

/-- For every generating type `S` with `2 ≤ ENat.card S`, `ReducedGroupCStarAlgebra (FreeGroup S)`
has no nuclear elementary model. -/
theorem hasNoNuclearElementarilyEquivalentModel_reducedGroupCStarAlgebra_freeGroup
    {S : Type u} (hS : 2 ≤ ENat.card S) :
    HasNoNuclearElementarilyEquivalentModel.{u, v} (ReducedGroupCStarAlgebra (FreeGroup S)) :=
  fun _ _ _ _ hAB ↦
    not_isNuclear_of_elementarilyEquivalent_reducedGroupCStarAlgebra_freeGroup hS hAB

/-- The reduced free group $C^*$-algebra `ReducedFreeGroupCStarAlgebra` ($C^*_r(\mathbb{F})$) has no
nuclear elementary model. -/
theorem hasNoNuclearElementarilyEquivalentModel_reducedFreeGroupCStarAlgebra :
    HasNoNuclearElementarilyEquivalentModel.{0, v} ReducedFreeGroupCStarAlgebra :=
  hasNoNuclearElementarilyEquivalentModel_reducedGroupCStarAlgebra_freeGroup
    (by simp [ENat.card_eq_top_of_infinite])

/-- For every nonprincipal ultrafilter `ω` on $\mathbb{N}$, `MatrixUltraproduct ω` has no nuclear
elementary model. -/
theorem hasNoNuclearElementarilyEquivalentModel_matrixUltraproduct
    (ω : Ultrafilter ℕ) (hω : IsNonprincipal ω) :
    HasNoNuclearElementarilyEquivalentModel.{0, v} (MatrixUltraproduct ω) :=
  fun _ _ _ _ hAB ↦ not_isNuclear_of_elementarilyEquivalent_matrixUltraproduct ω hω hAB

end StandardLeanAxioms

/-! ### 2. Canonical megatheorem: ultrapower WEP subhomogeneity -/

section Megatheorems

/-- **Ultrapower WEP implies subhomogeneity** (Junge–Pisier 1995; Ozawa 2004; Goldbring–Sinclair
2017, Corollary 4.14): for every nonprincipal ultrafilter `ω` on $\mathbb{N}$ and every unital
$C^*$-algebra `A : Type u`, if the $C^*$-ultrapower $A^\omega$ has Lance's WEP, then `A` is
subhomogeneous.

In the literature proof, if $A$ is not subhomogeneous then arbitrarily large matrix/$\ell^1_k$
structures embed locally into $A$, creating operator-space local reflexivity obstructions along the
countably incomplete nonprincipal ultrapower $A^\omega$ that violate Junge–Pisier's norm separation
on $\mathcal{B}(\mathcal{H}) \otimes \mathcal{B}(\mathcal{H})$ when $A^\omega$ has the WEP. -/
megatheorem isSubhomogeneous_of_hasWEP_cstarUltrapower
    (ω : Ultrafilter ℕ) (hω : IsNonprincipal ω) {A : Type u} [CStarAlgebra A]
    (hWEP : HasWEP (CStarUltrapower ω A)) : IsSubhomogeneous A

end Megatheorems

/-! ### 3. `@[megatheorem_corollary]` consequences: WEP non-axiomatizability and weak QWEP -/

section Corollaries

/-- For every nonprincipal ultrafilter `ω` on $\mathbb{N}$, the ultrapower
$\mathcal{B}(\ell^2(\mathbb{N}))^\omega$ does not have the WEP. -/
@[megatheorem_corollary]
theorem not_hasWEP_cstarUltrapower_boundedOperators_l2Nat
    (ω : Ultrafilter ℕ) (hω : IsNonprincipal ω) :
    ¬ HasWEP (CStarUltrapower ω (L2Nat →L[ℂ] L2Nat)) := fun hW ↦
  not_isSubhomogeneous_boundedOperators_l2Nat
    (isSubhomogeneous_of_hasWEP_cstarUltrapower ω hω hW)

/-- The class `HasWEP.{0}` of unital $C^*$-algebras with Lance's WEP is not semantically
axiomatizable. -/
@[megatheorem_corollary]
theorem not_isSemanticallyAxiomatizableClass_hasWEP :
    ¬ IsSemanticallyAxiomatizableClass HasWEP.{0} := fun hSem ↦ by
  obtain ⟨ω, hω⟩ := exists_isNonprincipal_nat
  exact not_hasWEP_cstarUltrapower_boundedOperators_l2Nat ω hω
    (hSem.cstarUltraproduct ω (fun _ : ℕ ↦ (L2Nat →L[ℂ] L2Nat))
      fun _ ↦ hasWEP_boundedOperators L2Nat)

/-- The class `HasWEP.{0}` of unital $C^*$-algebras with Lance's WEP is not syntactically
axiomatizable. -/
@[megatheorem_corollary]
theorem not_isAxiomatizableClass_hasWEP : ¬ IsAxiomatizableClass HasWEP.{0} :=
  not_isAxiomatizableClass_of_not_isSemanticallyAxiomatizableClass
    not_isSemanticallyAxiomatizableClass_hasWEP

/-- The class `HasWEP.{0}` of unital $C^*$-algebras with Lance's WEP is not
$\forall\exists$-axiomatizable. -/
@[megatheorem_corollary]
theorem not_isForallExistsAxiomatizableClass_hasWEP :
    ¬ IsForallExistsAxiomatizableClass HasWEP.{0} :=
  fun hFE ↦ not_isAxiomatizableClass_hasWEP hFE.isAxiomatizableClass

/-- If `ReducedGroupCStarAlgebra (FreeGroup S)` (`S` countable, `2 ≤ ENat.card S`) is elementarily
equivalent to a unital $C^*$-algebra `B : Type u` with the LLP, then `B` witnesses
`WeakQWEPConjecture.{u}`. -/
@[megatheorem_corollary]
theorem isWeakQWEPWitness_of_elementarilyEquivalent_reducedGroupCStarAlgebra_freeGroup
    {S : Type u} [Countable S] (hS : 2 ≤ ENat.card S)
    {B : Type u} [CStarAlgebra B]
    (hAB : ElementarilyEquivalent (ReducedGroupCStarAlgebra (FreeGroup S)) B)
    (hBLLP : HasLLP B) : IsWeakQWEPWitness B := by
  have hBQWEP : HasQWEP B :=
    (PaperLib.CStarAlgebra.HasQWEP.iff_of_elementarilyEquivalent hAB).mp
      (PaperLib.CStarAlgebra.hasQWEP_reducedGroupCStarAlgebra_freeGroup S)
  refine isWeakQWEPWitness_iff.mpr ⟨?_, hasWEP_of_hasQWEP_of_hasLLP hBQWEP hBLLP, hBLLP⟩
  exact not_isNuclear_of_elementarilyEquivalent_reducedGroupCStarAlgebra_freeGroup hS hAB

/-- If `ReducedFreeGroupCStarAlgebra` ($C^*_r(\mathbb{F})$) is elementarily equivalent to a unital
$C^*$-algebra `B : Type 0` with the LLP, then `B` witnesses `WeakQWEPConjecture.{0}`. -/
@[megatheorem_corollary]
theorem isWeakQWEPWitness_of_elementarilyEquivalent_reducedFreeGroup
    {B : Type} [CStarAlgebra B]
    (hAB : ElementarilyEquivalent ReducedFreeGroupCStarAlgebra B) (hBLLP : HasLLP B) :
    IsWeakQWEPWitness B :=
  isWeakQWEPWitness_of_elementarilyEquivalent_reducedGroupCStarAlgebra_freeGroup
    (S := ℕ) (by simp [ENat.card_eq_top_of_infinite]) hAB hBLLP

/-- For any nonprincipal ultrafilter `ω` on $\mathbb{N}$, if `MatrixUltraproduct ω` is
elementarily equivalent to a unital $C^*$-algebra `B : Type 0` with the LLP, then `B` witnesses
`WeakQWEPConjecture.{0}`. -/
@[megatheorem_corollary]
theorem isWeakQWEPWitness_of_elementarilyEquivalent_matrixUltraproduct
    (ω : Ultrafilter ℕ) (hω : IsNonprincipal ω) {B : Type} [CStarAlgebra B]
    (hAB : ElementarilyEquivalent (MatrixUltraproduct ω) B) (hBLLP : HasLLP B) :
    IsWeakQWEPWitness B := by
  have hBQWEP : HasQWEP B :=
    (PaperLib.CStarAlgebra.HasQWEP.iff_of_elementarilyEquivalent hAB).mp
      (hasQWEP_matrixUltraproduct ω)
  refine isWeakQWEPWitness_iff.mpr ⟨?_, hasWEP_of_hasQWEP_of_hasLLP hBQWEP hBLLP, hBLLP⟩
  exact not_isNuclear_of_elementarilyEquivalent_matrixUltraproduct ω hω hAB

/-- For any nonprincipal ultrafilter `ω` on $\mathbb{N}$, if a unital $C^*$-algebra `B : Type 0`
with the LLP is elementarily equivalent to either $C^*_r(\mathbb{F})$ or `MatrixUltraproduct ω`,
then `B` witnesses `WeakQWEPConjecture.{0}`. -/
@[megatheorem_corollary]
theorem isWeakQWEPWitness_of_reducedFreeGroup_or_matrixUltraproduct
    (ω : Ultrafilter ℕ) (hω : IsNonprincipal ω) {B : Type} [CStarAlgebra B]
    (hAB : ElementarilyEquivalent ReducedFreeGroupCStarAlgebra B ∨
      ElementarilyEquivalent (MatrixUltraproduct ω) B)
    (hBLLP : HasLLP B) : IsWeakQWEPWitness B :=
  hAB.elim
    (fun hRed ↦ isWeakQWEPWitness_of_elementarilyEquivalent_reducedFreeGroup hRed hBLLP)
    (fun hMat ↦ isWeakQWEPWitness_of_elementarilyEquivalent_matrixUltraproduct ω hω hMat hBLLP)

/-- Combined criterion yielding `WeakQWEPConjecture.{0}` from a unital $C^*$-algebra `B` with the
LLP that is elementarily equivalent to either $C^*_r(\mathbb{F})$ or `MatrixUltraproduct ω` (for
nonprincipal `ω`). -/
@[megatheorem_corollary]
theorem weakQWEPConjecture_of_reducedFreeGroup_or_matrixUltraproduct
    (ω : Ultrafilter ℕ) (hω : IsNonprincipal ω) {B : Type} [CStarAlgebra B]
    (hAB : ElementarilyEquivalent ReducedFreeGroupCStarAlgebra B ∨
      ElementarilyEquivalent (MatrixUltraproduct ω) B)
    (hBLLP : HasLLP B) : WeakQWEPConjecture.{0} :=
  (isWeakQWEPWitness_of_reducedFreeGroup_or_matrixUltraproduct ω hω hAB hBLLP).weakQWEPConjecture

end Corollaries

end PaperLib.CStarAlgebra
