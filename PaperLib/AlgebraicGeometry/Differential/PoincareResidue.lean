module

public import PaperLib.AlgebraicGeometry.Differential.LogarithmicArrangement
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Abelian.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts

import PaperLib.AlgebraicGeometry.VectorBundle.LogCotangentDet
import PaperLib.AlgebraicGeometry.VectorBundle.PoincareResidueMap
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# Poincaré Residue Sequences, Logarithmic Determinant Classes, and Torelli Families

This module develops the Poincaré residue exact sequence and Torelli arrangement framework for
simple normal crossings (SNC) divisor arrangements on smooth algebraic varieties over a field $K$,
proved unconditionally under standard Lean axioms:

1. **Divisor structure sheaves, Poincaré residue predicate, and Torelli families**:
   For any closed subscheme $D : X.\mathrm{IdealSheafData}$, `divisorStructureSheaf D` denotes the
   direct image $\iota_{D*} \mathcal{O}_D$ in $X.\mathrm{Modules}$. For a sub-arrangement
   $\mathcal{D}' \subseteq \mathcal{D}$ of an SNC arrangement $\mathcal{D}$,
   `IsPoincareResidueSeq K hsub h𝒟` asserts that `logCotangentSubInclusion K hsub h𝒟` fits into a
   short exact sequence with cokernel $\bigoplus_{D \in \mathcal{D} \setminus \mathcal{D}'}
   \iota_{D*} \mathcal{O}_D$. We establish base properties (`isZero_divisorStructureSheaf_top`,
   `isPoincareResidueSeq_refl`, `poincareResidueCokerIso`) and Torelli family predicates and
   affine-plane witnesses (`IsTorelliInFamily`).
2. **Deligne's Poincaré residue and logarithmic determinant theorems**:
   `deligne_poincareResidue_shortExact` (Deligne 1970, Ch. II, §3, Props. 3.3 & 3.6;
   Esnault–Viehweg 1992, §2.3), proved from `PoincareResidueMap`, and
   `deligne_logCotangent_det_class`, proved from `LogCotangentDet`.
3. **Corollaries**:
   Full Poincaré residue sequence `poincareResidue_full_shortExact` from $\Omega^1_{X/K}$ to
   $\Omega^1_X(\log \mathcal{D})$, singleton residue sequence
   `poincareResidue_singleton_shortExact`, and singleton determinant formula
   `lineBundleClass_det_logCotangent_singleton`.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

/-! ### 1. Divisor Structure Sheaves, Poincaré Residue Predicate, and Torelli Families -/

section ResidueAndTorelliDefs

/-- Finite biproducts in `X.Modules` indexed by an arbitrary `[Finite J]` in any universe. -/
instance instHasBiproductsOfShapeFinite {X : Scheme.{u}} (J : Type*) [Finite J] :
    HasBiproductsOfShape J X.Modules := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  have _ : HasBiproductsOfShape (Fin n) X.Modules :=
    (TauCeti.SheafOfModules.hasFiniteBiproducts X.ringCatSheaf).out n
  exact hasBiproductsOfShape_of_equiv X.Modules e

/-- Direct image `ι_{D*} 𝒪_D` in `X.Modules` of the structure sheaf of the closed subscheme cut out
by `D : X.IdealSheafData`. -/
noncomputable def divisorStructureSheaf {X : Scheme.{u}} (D : X.IdealSheafData) : X.Modules :=
  (Scheme.Modules.pushforward D.subschemeι).obj (𝟙_ D.subscheme.Modules)

/-- Definitional unfolding of `divisorStructureSheaf`. -/
theorem divisorStructureSheaf_def {X : Scheme.{u}} (D : X.IdealSheafData) :
    divisorStructureSheaf D =
      (Scheme.Modules.pushforward D.subschemeι).obj (𝟙_ D.subscheme.Modules) := by rfl

/-- For the trivial ideal `⊤` (empty closed subscheme), `divisorStructureSheaf ⊤` is a zero
`𝒪_X`-module. -/
theorem isZero_divisorStructureSheaf_top (X : Scheme.{u}) :
    IsZero (divisorStructureSheaf (⊤ : X.IdealSheafData)) := by
  let S := (⊤ : X.IdealSheafData).subscheme
  have _ : IsEmpty S := by
    rw [← (⊤ : X.IdealSheafData).subschemeι.ker_eq_top_iff_isEmpty,
      Scheme.IdealSheafData.ker_subschemeι]
  have hZeroUnit : IsZero (𝟙_ S.Modules) := by
    rw [IsZero.iff_id_eq_zero]
    apply SheafOfModules.hom_ext
    ext U
    have hU : U = op ⊥ := congrArg op (TopologicalSpace.Opens.ext (Set.eq_empty_of_isEmpty _))
    subst hU
    have hsub : Subsingleton Γ(S, ⊥) :=
      CommRingCat.subsingleton_of_isTerminal S.sheaf.isTerminalOfEmpty
    exact @Subsingleton.elim Γ(S, ⊥) hsub _ _
  let _ : PreservesLimitsOfSize.{u, u}
      (Scheme.Modules.pushforward (⊤ : X.IdealSheafData).subschemeι) :=
    (Scheme.Modules.pullbackPushforwardAdjunction
      (⊤ : X.IdealSheafData).subschemeι).rightAdjoint_preservesLimits
  exact (Scheme.Modules.pushforward (⊤ : X.IdealSheafData).subschemeι).map_isZero hZeroUnit

/-- Predicate asserting that the sub-arrangement inclusion
`logCotangentSubInclusion K hsub h𝒟 : Ω¹_X(log 𝒟') ⟶ Ω¹_X(log 𝒟)` fits into a Poincaré residue
short exact sequence with cokernel `⨁_{D ∈ 𝒟 \ 𝒟'} ι_{D*} 𝒪_D`. -/
def IsPoincareResidueSeq (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {𝒟' 𝒟 : Finset X.IdealSheafData} [DecidableEq X.IdealSheafData]
    (hsub : 𝒟' ⊆ 𝒟) (h𝒟 : IsSncArrangement K 𝒟) : Prop :=
  ∃ (res : logCotangentSheaf K X (arrangementIdeal 𝒟) ⟶
        ⨁ fun D : ↥(𝒟 \ 𝒟') ↦ divisorStructureSheaf D.1)
    (w : logCotangentSubInclusion K hsub h𝒟 ≫ res = 0),
    (ShortComplex.mk (logCotangentSubInclusion K hsub h𝒟) res w).ShortExact

/-- Definitional unfolding of `IsPoincareResidueSeq`. -/
theorem isPoincareResidueSeq_def (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {𝒟' 𝒟 : Finset X.IdealSheafData} [DecidableEq X.IdealSheafData]
    (hsub : 𝒟' ⊆ 𝒟) (h𝒟 : IsSncArrangement K 𝒟) :
    IsPoincareResidueSeq K hsub h𝒟 =
      (∃ (res : logCotangentSheaf K X (arrangementIdeal 𝒟) ⟶
            ⨁ fun D : ↥(𝒟 \ 𝒟') ↦ divisorStructureSheaf D.1)
        (w : logCotangentSubInclusion K hsub h𝒟 ≫ res = 0),
        (ShortComplex.mk (logCotangentSubInclusion K hsub h𝒟) res w).ShortExact) := by rfl

/-- Logical characterization of `IsPoincareResidueSeq`. -/
@[simp, grind =]
theorem isPoincareResidueSeq_iff (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {𝒟' 𝒟 : Finset X.IdealSheafData} [DecidableEq X.IdealSheafData]
    (hsub : 𝒟' ⊆ 𝒟) (h𝒟 : IsSncArrangement K 𝒟) :
    IsPoincareResidueSeq K hsub h𝒟 ↔
      ∃ (res : logCotangentSheaf K X (arrangementIdeal 𝒟) ⟶
            ⨁ fun D : ↥(𝒟 \ 𝒟') ↦ divisorStructureSheaf D.1)
        (w : logCotangentSubInclusion K hsub h𝒟 ≫ res = 0),
        (ShortComplex.mk (logCotangentSubInclusion K hsub h𝒟) res w).ShortExact := by rfl

/-- Standard-Lean-axiom base case: for `𝒟' = 𝒟`, `logCotangentSubInclusion` is the identity and
`𝒟 \ 𝒟 = ∅`, so `IsPoincareResidueSeq` holds unconditionally. -/
theorem isPoincareResidueSeq_refl (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {𝒟 : Finset X.IdealSheafData} [DecidableEq X.IdealSheafData] (h𝒟 : IsSncArrangement K 𝒟) :
    IsPoincareResidueSeq K (Finset.Subset.refl 𝒟) h𝒟 := by
  let Q : X.Modules := ⨁ fun D : ↥(𝒟 \ 𝒟) ↦ divisorStructureSheaf D.1
  have hEmp : IsEmpty ↥(𝒟 \ 𝒟) := ⟨fun ⟨_, h⟩ ↦ by simp at h⟩
  have hZeroQ : IsZero Q := by
    rw [IsZero.iff_id_eq_zero]
    apply biproduct.hom_ext
    intro j
    exact False.elim (hEmp.false j)
  refine ⟨0, Limits.comp_zero, ?_⟩
  let sp : (ShortComplex.mk (logCotangentSubInclusion K (Finset.Subset.refl 𝒟) h𝒟)
      (0 : _ ⟶ Q) Limits.comp_zero).Splitting :=
    { r := 𝟙 _
      s := 0
      f_r := by simp
      s_g := hZeroQ.eq_of_src _ _
      id := by simp }
  exact sp.shortExact

/-- Uniqueness of the residue quotient up to unique isomorphism: any two short exact sequences
`0 → A → B → Q₁ → 0` and `0 → A → B → Q₂ → 0` sharing the same left monomorphism `f : A ⟶ B`
induce an isomorphism `Q₁ ≅ Q₂` commuting with the projections from `B`. -/
noncomputable def poincareResidueCokerIso {X : Scheme.{u}} {A B Q₁ Q₂ : X.Modules}
    {f : A ⟶ B} {g₁ : B ⟶ Q₁} {g₂ : B ⟶ Q₂} {w₁ : f ≫ g₁ = 0} {w₂ : f ≫ g₂ = 0}
    (h₁ : (ShortComplex.mk f g₁ w₁).ShortExact) (h₂ : (ShortComplex.mk f g₂ w₂).ShortExact) :
    Q₁ ≅ Q₂ :=
  IsColimit.coconePointUniqueUpToIso h₁.gIsCokernel h₂.gIsCokernel

/-- Predicate asserting that an SNC arrangement `𝒟` on `X` is a **Torelli arrangement within a
family `ℱ`** of divisor arrangements: `𝒟 ∈ ℱ`, `𝒟` is SNC, and every SNC arrangement `𝒟' ∈ ℱ`
with `Ω¹_X(log 𝒟') ≅ Ω¹_X(log 𝒟)` equals `𝒟`. -/
def IsTorelliInFamily (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (ℱ : Set (Finset X.IdealSheafData)) (𝒟 : Finset X.IdealSheafData) : Prop :=
  𝒟 ∈ ℱ ∧ IsSncArrangement K 𝒟 ∧
    ∀ 𝒟' ∈ ℱ, IsSncArrangement K 𝒟' →
      Nonempty (logCotangentSheaf K X (arrangementIdeal 𝒟') ≅
        logCotangentSheaf K X (arrangementIdeal 𝒟)) → 𝒟' = 𝒟

/-- Definitional unfolding of `IsTorelliInFamily`. -/
theorem isTorelliInFamily_def (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (ℱ : Set (Finset X.IdealSheafData)) (𝒟 : Finset X.IdealSheafData) :
    IsTorelliInFamily K ℱ 𝒟 =
      (𝒟 ∈ ℱ ∧ IsSncArrangement K 𝒟 ∧
        ∀ 𝒟' ∈ ℱ, IsSncArrangement K 𝒟' →
          Nonempty (logCotangentSheaf K X (arrangementIdeal 𝒟') ≅
            logCotangentSheaf K X (arrangementIdeal 𝒟)) → 𝒟' = 𝒟) := by rfl

/-- Logical characterization of `IsTorelliInFamily`. -/
@[simp, grind =]
theorem isTorelliInFamily_iff (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (ℱ : Set (Finset X.IdealSheafData)) (𝒟 : Finset X.IdealSheafData) :
    IsTorelliInFamily K ℱ 𝒟 ↔
      (𝒟 ∈ ℱ ∧ IsSncArrangement K 𝒟 ∧
        ∀ 𝒟' ∈ ℱ, IsSncArrangement K 𝒟' →
          Nonempty (logCotangentSheaf K X (arrangementIdeal 𝒟') ≅
            logCotangentSheaf K X (arrangementIdeal 𝒟)) → 𝒟' = 𝒟) := by rfl

/-- Monotonicity of `IsTorelliInFamily` upon restricting to a smaller family `ℱ' ⊆ ℱ` still
containing `𝒟`. -/
theorem IsTorelliInFamily.mono {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {ℱ' ℱ : Set (Finset X.IdealSheafData)} {𝒟 : Finset X.IdealSheafData}
    (hT : IsTorelliInFamily K ℱ 𝒟) (hsub : ℱ' ⊆ ℱ) (hmem : 𝒟 ∈ ℱ') :
    IsTorelliInFamily K ℱ' 𝒟 :=
  ⟨hmem, hT.2.1, fun 𝒟' h𝒟' hsnc hiso ↦ hT.2.2 𝒟' (hsub h𝒟') hsnc hiso⟩

/-- Every SNC arrangement `𝒟` is Torelli in the singleton family `{𝒟}`. -/
theorem isTorelliInFamily_singleton (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {𝒟 : Finset X.IdealSheafData} (h𝒟 : IsSncArrangement K 𝒟) :
    IsTorelliInFamily K ({𝒟} : Set (Finset X.IdealSheafData)) 𝒟 :=
  ⟨Set.mem_singleton 𝒟, h𝒟, fun _ hmem _ _ ↦ Set.mem_singleton_iff.mp hmem⟩

end ResidueAndTorelliDefs

/-! ### 2. Deligne's Poincaré Residue Sequence and Logarithmic Determinant Formula -/

section DelignePillars

/-- **Generalized Poincaré residue exact sequence**
(Deligne 1970, *Équations différentielles à points singuliers réguliers*, Lecture Notes in Math.
163, Ch. II, §3, Propositions 3.3 & 3.6; Esnault–Viehweg 1992, *Lectures on Vanishing Theorems*,
DMV Seminar 20, §2.3): for any simple normal crossings arrangement `𝒟` on a smooth `K`-scheme `X`
and any sub-arrangement `𝒟' ⊆ 𝒟`, `logCotangentSubInclusion K hsub h𝒟` fits into a short exact
sequence `0 → Ω¹_X(log 𝒟') → Ω¹_X(log 𝒟) → ⨁_{D ∈ 𝒟 \ 𝒟'} ι_{D*} 𝒪_D → 0`. -/
theorem deligne_poincareResidue_shortExact (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {𝒟' 𝒟 : Finset X.IdealSheafData} [DecidableEq X.IdealSheafData]
    (hsub : 𝒟' ⊆ 𝒟) (h𝒟 : IsSncArrangement K 𝒟) :
    IsPoincareResidueSeq K hsub h𝒟 :=
  ⟨PaperLib.AlgebraicGeometry.poincareResidueMap K hsub h𝒟,
    PaperLib.AlgebraicGeometry.logCotangentSubInclusion_comp_poincareResidueMap K hsub h𝒟,
    PaperLib.AlgebraicGeometry.shortExact_poincareResidueMap K hsub h𝒟⟩

/-- **Determinant line bundle class of the logarithmic cotangent bundle**
(Deligne 1970, Lecture Notes in Math. 163, Ch. II, §3; Esnault–Viehweg 1992, DMV Seminar 20, §2.3):
for any simple normal crossings arrangement `𝒟` on a smooth `K`-scheme `X`,
`[det Ω¹_X(log 𝒟)] = [det Ω¹_{X/K}] · ∏_{D ∈ 𝒟} [𝒪_X(D)]` in `LineBundleClass X`. -/
theorem deligne_logCotangent_det_class (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] {𝒟 : Finset X.IdealSheafData}
    (h𝒟 : IsSncArrangement K 𝒟) :
    LineBundleClass.mk (FiniteLocallyFreeSheaf.logCotangent K h𝒟.isNormalCrossings).det =
      LineBundleClass.mk (FiniteLocallyFreeSheaf.relativeDifferentials K X).det *
        ∏ D ∈ 𝒟.attach,
          LineBundleClass.mk
            (h𝒟.isSmoothIrreducibleDivisor D.2).isEffectiveCartier.divisorLineBundle :=
  PaperLib.AlgebraicGeometry.lineBundleClass_det_logCotangent_snc K h𝒟

end DelignePillars

/-! ### 3. Corollaries and Concrete Affine-Space Witnesses -/

section CorollariesAndWitnesses

private lemma cotangentToLogCotangent_eqToHom (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] {D₁ D₂ : X.IdealSheafData} (h : D₁ = D₂) :
    cotangentToLogCotangent K X D₁ ≫ eqToHom (congrArg (logCotangentSheaf K X) h) =
      cotangentToLogCotangent K X D₂ := by
  subst h
  exact Category.comp_id _

private lemma biproduct_eqToIso_of_finset_eq {X : Scheme.{u}}
    {S₁ S₂ : Finset X.IdealSheafData} (h : S₁ = S₂) :
    Nonempty ((⨁ fun D : ↥S₁ ↦ divisorStructureSheaf D.1) ≅
      (⨁ fun D : ↥S₂ ↦ divisorStructureSheaf D.1)) := by
  subst h
  exact ⟨Iso.refl _⟩

/-- **Full Poincaré residue exact sequence** `0 → Ω¹_{X/K} → Ω¹_X(log 𝒟) → ⨁_{D ∈ 𝒟} ι_{D*} 𝒪_D → 0`
for an SNC arrangement `𝒟` on a smooth `K`-scheme `X`. -/
theorem poincareResidue_full_shortExact (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] {𝒟 : Finset X.IdealSheafData}
    (h𝒟 : IsSncArrangement K 𝒟) :
    ∃ (res : logCotangentSheaf K X (arrangementIdeal 𝒟) ⟶
          ⨁ fun D : ↥𝒟 ↦ divisorStructureSheaf D.1)
      (w : cotangentToLogCotangent K X (arrangementIdeal 𝒟) ≫ res = 0),
      (ShortComplex.mk (cotangentToLogCotangent K X (arrangementIdeal 𝒟)) res w).ShortExact := by
  classical
  obtain ⟨res₀, w₀, hS₀⟩ :=
    deligne_poincareResidue_shortExact K (Finset.empty_subset 𝒟) h𝒟
  have _ : IsIso (cotangentToLogCotangent K X (arrangementIdeal (∅ : Finset X.IdealSheafData))) :=
    isIso_cotangentToLogCotangent_empty K X
  let eEmpty : X.relativeDifferentials K ≅
      logCotangentSheaf K X (arrangementIdeal (∅ : Finset X.IdealSheafData)) :=
    asIso (cotangentToLogCotangent K X (arrangementIdeal (∅ : Finset X.IdealSheafData)))
  obtain ⟨eCoker⟩ := biproduct_eqToIso_of_finset_eq (Finset.sdiff_empty : 𝒟 \ ∅ = 𝒟)
  let res : logCotangentSheaf K X (arrangementIdeal 𝒟) ⟶
      ⨁ fun D : ↥𝒟 ↦ divisorStructureSheaf D.1 := res₀ ≫ eCoker.hom
  have hcomp : eEmpty.hom ≫ logCotangentSubInclusion K (Finset.empty_subset 𝒟) h𝒟 =
      cotangentToLogCotangent K X (arrangementIdeal 𝒟) :=
    cotangentToLogCotangent_comp_subInclusion K (Finset.empty_subset 𝒟) h𝒟
  have w : cotangentToLogCotangent K X (arrangementIdeal 𝒟) ≫ res = 0 := by
    rw [← hcomp, Category.assoc, ← Category.assoc (logCotangentSubInclusion _ _ _), w₀,
      Limits.zero_comp, Limits.comp_zero]
  refine ⟨res, w, ?_⟩
  let eSC : ShortComplex.mk (logCotangentSubInclusion K (Finset.empty_subset 𝒟) h𝒟) res₀ w₀ ≅
      ShortComplex.mk (cotangentToLogCotangent K X (arrangementIdeal 𝒟)) res w :=
    ShortComplex.isoMk eEmpty.symm (Iso.refl _) eCoker
      (by simp [← hcomp])
      (by simp [res])
  exact ShortComplex.shortExact_of_iso eSC hS₀

/-- **Singleton Poincaré residue exact sequence** `0 → Ω¹_{X/K} → Ω¹_X(log D) → ι_{D*} 𝒪_D → 0` for
a single smooth irreducible divisor `D` whose singleton `{D}` is an SNC arrangement on `X`. -/
theorem poincareResidue_singleton_shortExact (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] {D : X.IdealSheafData}
    (hD : IsSncArrangement K ({D} : Finset X.IdealSheafData)) :
    ∃ (res : logCotangentSheaf K X D ⟶ divisorStructureSheaf D)
      (w : cotangentToLogCotangent K X D ≫ res = 0),
      (ShortComplex.mk (cotangentToLogCotangent K X D) res w).ShortExact := by
  classical
  obtain ⟨res₀, w₀, hS₀⟩ := poincareResidue_full_shortExact K hD
  let d₀ : ↥({D} : Finset X.IdealSheafData) := ⟨D, Finset.mem_singleton_self D⟩
  let fFam : ↥({D} : Finset X.IdealSheafData) → X.Modules := fun E ↦ divisorStructureSheaf E.1
  let eCoker : (⨁ fFam) ≅ divisorStructureSheaf D :=
    { hom := biproduct.π fFam d₀
      inv := biproduct.ι fFam d₀
      hom_inv_id := by
        apply biproduct.hom_ext
        intro p
        have hp : p = d₀ := Subtype.ext (Finset.mem_singleton.mp p.2)
        subst hp
        simp [fFam, d₀]
      inv_hom_id := biproduct.ι_π_self fFam d₀ }
  let eLog : logCotangentSheaf K X (arrangementIdeal ({D} : Finset X.IdealSheafData)) ≅
      logCotangentSheaf K X D :=
    eqToIso (congrArg (logCotangentSheaf K X) (arrangementIdeal_singleton D))
  let res : logCotangentSheaf K X D ⟶ divisorStructureSheaf D :=
    eLog.inv ≫ res₀ ≫ eCoker.hom
  have hcot : cotangentToLogCotangent K X (arrangementIdeal ({D} : Finset X.IdealSheafData)) ≫
      eLog.hom = cotangentToLogCotangent K X D :=
    cotangentToLogCotangent_eqToHom K X (arrangementIdeal_singleton D)
  have w : cotangentToLogCotangent K X D ≫ res = 0 := by
    rw [← hcot, Category.assoc, ← Category.assoc eLog.hom, Iso.hom_inv_id, Category.id_comp,
      ← Category.assoc, w₀, Limits.zero_comp]
  refine ⟨res, w, ?_⟩
  let eSC : ShortComplex.mk
      (cotangentToLogCotangent K X (arrangementIdeal ({D} : Finset X.IdealSheafData))) res₀ w₀ ≅
      ShortComplex.mk (cotangentToLogCotangent K X D) res w :=
    ShortComplex.isoMk (Iso.refl _) eLog eCoker
      (by simp [hcot])
      (by simp [res])
  exact ShortComplex.shortExact_of_iso eSC hS₀

private lemma logCotangent_congr_det (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {D₁ D₂ : X.IdealSheafData} (h : D₁ = D₂)
    (h₁ : D₁.IsNormalCrossings K) (h₂ : D₂.IsNormalCrossings K) :
    LineBundleClass.mk (FiniteLocallyFreeSheaf.logCotangent K h₁).det =
      LineBundleClass.mk (FiniteLocallyFreeSheaf.logCotangent K h₂).det := by
  subst h
  rfl

/-- Determinant class of `Ω¹_X(log D)` for a singleton SNC arrangement `{D}`:
`[det Ω¹_X(log D)] = [det Ω¹_{X/K}] · [𝒪_X(D)]`. -/
theorem lineBundleClass_det_logCotangent_singleton (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] {D : X.IdealSheafData}
    (hD : IsSncArrangement K ({D} : Finset X.IdealSheafData)) :
    LineBundleClass.mk (FiniteLocallyFreeSheaf.logCotangent K
        (by simpa [arrangementIdeal_singleton] using hD.isNormalCrossings :
          D.IsNormalCrossings K)).det =
      LineBundleClass.mk (FiniteLocallyFreeSheaf.relativeDifferentials K X).det *
        LineBundleClass.mk
          (hD.isSmoothIrreducibleDivisor
            (Finset.mem_singleton_self D)).isEffectiveCartier.divisorLineBundle := by
  have hdet := deligne_logCotangent_det_class K hD
  have hprod : (∏ E ∈ ({D} : Finset X.IdealSheafData).attach,
      LineBundleClass.mk
        (hD.isSmoothIrreducibleDivisor E.2).isEffectiveCartier.divisorLineBundle) =
      LineBundleClass.mk
        (hD.isSmoothIrreducibleDivisor
          (Finset.mem_singleton_self D)).isEffectiveCartier.divisorLineBundle := by
    have hatt : ({D} : Finset X.IdealSheafData).attach =
        {⟨D, Finset.mem_singleton_self D⟩} := by
      ext ⟨E, hE⟩
      simp [Finset.mem_singleton.mp hE]
    rw [hatt, Finset.prod_singleton]
  rw [hprod] at hdet
  rwa [← logCotangent_congr_det K (arrangementIdeal_singleton D) hD.isNormalCrossings _]

private noncomputable instance instOverAffinePlaneRat' :
    (Spec (.of (MvPolynomial (Fin 2) ℚ))).Over (Spec (.of ℚ)) where
  hom := Spec.map (CommRingCat.ofHom MvPolynomial.C)

/-- Unconditional witness on `𝔸²_ℚ`: `IsPoincareResidueSeq` holds for the empty SNC arrangement. -/
theorem isPoincareResidueSeq_empty_affineSpace :
    let _ : DecidableEq (Spec (.of (MvPolynomial (Fin 2) ℚ))).IdealSheafData := Classical.decEq _
    IsPoincareResidueSeq ℚ
      (Finset.Subset.refl (∅ : Finset (Spec (.of (MvPolynomial (Fin 2) ℚ))).IdealSheafData))
      isSncArrangement_empty_affineSpace := by
  classical
  exact isPoincareResidueSeq_refl ℚ isSncArrangement_empty_affineSpace

/-- Unconditional witness on `𝔸²_ℚ`: the empty arrangement is a Torelli arrangement in `{∅}`. -/
theorem isTorelliInFamily_empty_affineSpace :
    IsTorelliInFamily ℚ
      ({∅} : Set (Finset (Spec (.of (MvPolynomial (Fin 2) ℚ))).IdealSheafData))
      (∅ : Finset (Spec (.of (MvPolynomial (Fin 2) ℚ))).IdealSheafData) :=
  isTorelliInFamily_singleton ℚ isSncArrangement_empty_affineSpace

end CorollariesAndWitnesses

end AlgebraicGeometry
