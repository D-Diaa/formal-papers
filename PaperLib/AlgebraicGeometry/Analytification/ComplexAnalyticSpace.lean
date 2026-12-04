module

public import PaperLib.AlgebraicGeometry.AnalyticSpace.AnalyticSpaces
public import PaperLib.AlgebraicGeometry.Analytification.Morphism
public import PaperLib.AlgebraicGeometry.Analytification.Projective
public import PaperLib.AlgebraicGeometry.Cohomology.SerreGAGA
public import PaperLib.AlgebraicGeometry.AnalyticMinimalModel.HigherDirectImage
public import PaperLib.Meta.Megatheorem
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Topology.Maps.Proper.Basic

import PaperLib.AlgebraicGeometry.AnalyticSpace.CoherenceTransfer
import PaperLib.AlgebraicGeometry.Analytification.HolomorphicSpace
import PaperLib.AlgebraicGeometry.Analytification.HolomorphicRigidity
import PaperLib.AlgebraicGeometry.Analytification.Proper
import PaperLib.AlgebraicGeometry.Variety.AffineProper
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.FiniteType

/-!
# Complex Analytification of Schemes, Oka Coherence of `ℂⁿ`, and Grauert's Direct Image Theorem

This module builds the universal complex-analytic theory of `ComplexAnalyticSpace`:

* `PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.IsUniversalAnalytification` and
  `PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.IsAnalyticSpaceAnalytification`, bridging to
  `SerreGAGA`'s `PaperLib.AlgebraicGeometry.IsComplexAnalytification`, with canonical uniqueness up
  to unique isomorphism, functoriality `analytifyHom`, topological comparison and properness
  compatibility, Hausdorffness for separated schemes, compactness for projective schemes, and the
  coherent-sheaf analytification functor under standard Lean axioms.
* Unconditional affine base cases (`Spec ℂ`, `Spec (ℂ[x₁, …, xₙ])`, affine space `𝔸ⁿ_ℂ`, and
  finitely presented affine schemes `Spec (ℂ[x₁, …, xₙ] / I)`), Grothendieck's properness theorem
  on `ℂ`-points
  (`PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.isProperMap_analytificationMap_of_isProper`,
  proved via Chow's lemma in `PaperLib.AlgebraicGeometry.Analytification.Proper`), and the
  isomorphism base case and non-properness sharpness counterexamples (`ℂ^{an} → pt`) for Grauert's
  direct image theorem under standard Lean axioms.
* Grothendieck's complex analytification theorem
  (`PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.grothendieck_complex_analytification`)
  and Grauert's proper direct image theorem
  (`PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.grauert_direct_image_coherence`), together with
  `@[megatheorem_corollary]` consequences including the canonical `analytifyScheme` functor,
  properness of `analytifySchemeMap`, and Oka coherence of `ℂⁿ` and all open domains `U ⊆ ℂⁿ`.

## Main definitions
* `PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.IsUniversalAnalytification`,
  `PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.IsAnalyticSpaceAnalytification`,
  `PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.uniqueIso`,
  `PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.analytifyHom`: universal analytification
  predicates, canonical isomorphism, and functorial morphism lifts.
* `PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.specComplexAnalytic`,
  `PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.analytifyScheme`,
  `PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.analytifySchemeι`,
  `PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.analytifySchemeMap`,
  `PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.affineLineToPoint`: canonical analytification
  representatives and test morphisms.

## Main results
* `PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.isAnalyticSpaceAnalytification_specComplex`,
  `PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.isUniversalAnalytification_specMvPolynomial`,
  `PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.isUniversalAnalytification_affineSpace`,
  `PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.isUniversalAnalytification_specQuotient`:
  unconditional affine base cases under standard Lean axioms.
* `PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.grothendieck_complex_analytification`,
  `PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.isProperMap_analytificationMap_of_isProper`,
  `PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.isAnalyticSpaceAnalytification_analytifyScheme`,
  `PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.isProperMap_analytifySchemeMap_of_isProper`,
  `PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.isOkaCoherent_ofManifold_fin`,
  `PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.isOkaCoherent_openDomain`,
  `PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.isOkaCoherent_holomorphic_opens`: Grothendieck's
  analytification and properness theorems and Oka coherence on `ℂⁿ` and open domains.
* `PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.grauert_direct_image_coherence`,
  `isCoherent_higherDirectImage_of_isIso`, `not_isProperMap_affineLine_to_point`,
  `not_isCoherent_higherDirectImage_affineLine_to_point`:
  Grauert's direct image theorem with its isomorphism base case and non-properness sharpness.

## References
* A. Grothendieck (1971), *Revêtements étales et groupe fondamental* (SGA 1), Lecture Notes in
  Math. 224, Springer, Exposé XII, Théorème 1.1, §1.3 & Proposition 3.2.
* J.-P. Serre (1956), *Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier 6,
  1–42, §§1–2.
* H. Grauert (1960), *Ein Theorem der analytischen Garbentheorie und die Modulräume komplexer
  Strukturen*, Publ. Math. IHÉS 5, 5–64, §2, Hauptsatz I.
* H. Grauert & R. Remmert (1984), *Coherent Analytic Sheaves*, Grundlehren math. Wiss. 265,
  Springer, Ch. 10, §4.
-/

public noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Filter
open AlgebraicGeometry ComplexAnalyticSpace
open scoped Manifold ContDiff

namespace PaperLib.AlgebraicGeometry.ComplexAnalyticSpace

private theorem scheme_id_toLRSHom (X : Scheme.{0}) :
    (𝟙 X : X ⟶ X).toLRSHom = 𝟙 X.toLocallyRingedSpace := rfl

/-! ### 1. Universal Analytification and Analytic-Space Analytification -/

section UniversalAnalytification

/-- A pair `(Xan, ι)` of a `ComplexAnalyticSpace` and a morphism
`ι : Xan.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace` is a universal analytification of a
`ℂ`-scheme `X` if `ι` commutes with the structure morphisms to `Spec ℂ` and every morphism
`T.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace` over `Spec ℂ` from any complex analytic space `T`
factors uniquely through `ι`. -/
structure IsUniversalAnalytification (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    (Xan : ComplexAnalyticSpace) (ι : Xan.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace) :
    Prop where
  over_spec : ι ≫ (X ↘ Spec (.of ℂ)).toLRSHom = Xan.toSpecComplex
  universalProperty : ∀ (T : ComplexAnalyticSpace)
    (ψ : T.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace),
    ψ ≫ (X ↘ Spec (.of ℂ)).toLRSHom = T.toSpecComplex →
      ∃! φ : T ⟶ Xan, φ.toLRSHom ≫ ι = ψ

/-- Unfolding characterization of `IsUniversalAnalytification`. -/
theorem isUniversalAnalytification_iff (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    (Xan : ComplexAnalyticSpace) (ι : Xan.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace) :
    IsUniversalAnalytification X Xan ι ↔
      ι ≫ (X ↘ Spec (.of ℂ)).toLRSHom = Xan.toSpecComplex ∧
        ∀ (T : ComplexAnalyticSpace)
          (ψ : T.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace),
          ψ ≫ (X ↘ Spec (.of ℂ)).toLRSHom = T.toSpecComplex →
            ∃! φ : T ⟶ Xan, φ.toLRSHom ≫ ι = ψ :=
  ⟨fun h ↦ ⟨h.over_spec, h.universalProperty⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Canonical lift of a morphism `ψ : T.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace` over
`Spec ℂ` through a universal analytification `h : IsUniversalAnalytification X Xan ι`. -/
def IsUniversalAnalytification.lift {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {Xan : ComplexAnalyticSpace} {ι : Xan.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace}
    (h : IsUniversalAnalytification X Xan ι) {T : ComplexAnalyticSpace}
    (ψ : T.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace)
    (hψ : ψ ≫ (X ↘ Spec (.of ℂ)).toLRSHom = T.toSpecComplex) : T ⟶ Xan :=
  Classical.choose (h.universalProperty T ψ hψ)

/-- The canonical lift composes with `ι` to recover `ψ`. -/
@[simp]
theorem IsUniversalAnalytification.lift_comp_ι {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {Xan : ComplexAnalyticSpace} {ι : Xan.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace}
    (h : IsUniversalAnalytification X Xan ι) {T : ComplexAnalyticSpace}
    (ψ : T.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace)
    (hψ : ψ ≫ (X ↘ Spec (.of ℂ)).toLRSHom = T.toSpecComplex) :
    (h.lift ψ hψ).toLRSHom ≫ ι = ψ :=
  (Classical.choose_spec (h.universalProperty T ψ hψ)).1

/-- Uniqueness of factorizations through a universal analytification. -/
theorem IsUniversalAnalytification.hom_ext {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {Xan : ComplexAnalyticSpace} {ι : Xan.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace}
    (h : IsUniversalAnalytification X Xan ι) {T : ComplexAnalyticSpace} {φ₁ φ₂ : T ⟶ Xan}
    (heq : φ₁.toLRSHom ≫ ι = φ₂.toLRSHom ≫ ι) : φ₁ = φ₂ := by
  have hψ : (φ₂.toLRSHom ≫ ι) ≫ (X ↘ Spec (.of ℂ)).toLRSHom = T.toSpecComplex := by
    rw [Category.assoc, h.over_spec, φ₂.over_spec]
  obtain ⟨_, _, huniq⟩ := h.universalProperty T (φ₂.toLRSHom ≫ ι) hψ
  exact (huniq φ₁ heq).trans (huniq φ₂ rfl).symm

/-- `IsUniversalAnalytification` is invariant under precomposition with an isomorphism of complex
analytic spaces. -/
theorem IsUniversalAnalytification.of_iso {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {Xan Yan : ComplexAnalyticSpace} {ι : Xan.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace}
    (h : IsUniversalAnalytification X Xan ι) (e : Yan ≅ Xan) :
    IsUniversalAnalytification X Yan (e.hom.toLRSHom ≫ ι) where
  over_spec := by
    rw [Category.assoc, h.over_spec, e.hom.over_spec]
  universalProperty T ψ hψ := by
    refine ⟨h.lift ψ hψ ≫ e.inv, ?_, ?_⟩
    · dsimp only
      rw [comp_toLRSHom, Category.assoc, ← Category.assoc e.inv.toLRSHom, ← comp_toLRSHom,
        e.inv_hom_id, id_toLRSHom, Category.id_comp, h.lift_comp_ι]
    · intro φ' hφ'
      rw [Iso.eq_comp_inv]
      apply h.hom_ext
      rw [h.lift_comp_ι, comp_toLRSHom, Category.assoc]
      exact hφ'

/-- `IsUniversalAnalytification` transfers across an isomorphism of `ℂ`-schemes. -/
theorem IsUniversalAnalytification.comp_schemeIso {X Y : Scheme.{0}}
    [Scheme.Over X (Spec (.of ℂ))] [Scheme.Over Y (Spec (.of ℂ))]
    {Xan : ComplexAnalyticSpace} {ι : Xan.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace}
    (h : IsUniversalAnalytification X Xan ι) (e : X ≅ Y)
    [he : Scheme.Hom.IsOver e.hom (Spec (.of ℂ))] :
    IsUniversalAnalytification Y Xan (ι ≫ e.hom.toLRSHom) where
  over_spec := by
    rw [Category.assoc, ← Scheme.Hom.comp_toLRSHom,
      (Scheme.Hom.isOver_iff (Spec (.of ℂ))).mp he, h.over_spec]
  universalProperty T ψ hψ := by
    have heinv : e.inv ≫ X ↘ Spec (.of ℂ) = Y ↘ Spec (.of ℂ) := by
      rw [Iso.inv_comp_eq, (Scheme.Hom.isOver_iff (Spec (.of ℂ))).mp he]
    have hψ' : (ψ ≫ e.inv.toLRSHom) ≫ (X ↘ Spec (.of ℂ)).toLRSHom = T.toSpecComplex := by
      rw [Category.assoc, ← Scheme.Hom.comp_toLRSHom, heinv, hψ]
    refine ⟨h.lift (ψ ≫ e.inv.toLRSHom) hψ', ?_, ?_⟩
    · dsimp only
      rw [← Category.assoc, h.lift_comp_ι, Category.assoc, ← Scheme.Hom.comp_toLRSHom,
        e.inv_hom_id, scheme_id_toLRSHom, Category.comp_id]
    · intro φ' hφ'
      apply h.hom_ext
      rw [h.lift_comp_ι, ← hφ', Category.assoc, Category.assoc, ← Scheme.Hom.comp_toLRSHom,
        e.hom_inv_id, scheme_id_toLRSHom, Category.comp_id]

/-- Any two universal analytifications of the same `ℂ`-scheme are canonically isomorphic. -/
def uniqueIso {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {Xan Yan : ComplexAnalyticSpace}
    {ιX : Xan.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace}
    {ιY : Yan.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace}
    (hX : IsUniversalAnalytification X Xan ιX)
    (hY : IsUniversalAnalytification X Yan ιY) : Xan ≅ Yan where
  hom := hY.lift ιX hX.over_spec
  inv := hX.lift ιY hY.over_spec
  hom_inv_id := hX.hom_ext <| by
    rw [comp_toLRSHom, Category.assoc, hX.lift_comp_ι, hY.lift_comp_ι, id_toLRSHom,
      Category.id_comp]
  inv_hom_id := hY.hom_ext <| by
    rw [comp_toLRSHom, Category.assoc, hY.lift_comp_ι, hX.lift_comp_ι, id_toLRSHom,
      Category.id_comp]

/-- The canonical isomorphism `uniqueIso` intertwines the analytification comparison maps. -/
@[simp]
theorem uniqueIso_hom_comp {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {Xan Yan : ComplexAnalyticSpace}
    {ιX : Xan.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace}
    {ιY : Yan.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace}
    (hX : IsUniversalAnalytification X Xan ιX)
    (hY : IsUniversalAnalytification X Yan ιY) :
    (uniqueIso hX hY).hom.toLRSHom ≫ ιY = ιX :=
  hY.lift_comp_ι ιX hX.over_spec

/-- The inverse of `uniqueIso` intertwines the analytification comparison maps. -/
@[simp]
theorem uniqueIso_inv_comp {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {Xan Yan : ComplexAnalyticSpace}
    {ιX : Xan.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace}
    {ιY : Yan.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace}
    (hX : IsUniversalAnalytification X Xan ιX)
    (hY : IsUniversalAnalytification X Yan ιY) :
    (uniqueIso hX hY).inv.toLRSHom ≫ ιX = ιY :=
  hX.lift_comp_ι ιY hY.over_spec

/-- Functorial induced holomorphic morphism `f^{an} : Xan ⟶ Yan` for a `ℂ`-scheme morphism
`f : X ⟶ Y`. -/
def analytifyHom {X Y : Scheme.{0}} [Scheme.Over X (Spec (.of ℂ))]
    [Scheme.Over Y (Spec (.of ℂ))]
    {Xan Yan : ComplexAnalyticSpace}
    {ιX : Xan.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace}
    {ιY : Yan.toLocallyRingedSpace ⟶ Y.toLocallyRingedSpace}
    (hX : IsUniversalAnalytification X Xan ιX)
    (hY : IsUniversalAnalytification Y Yan ιY)
    (f : X ⟶ Y) [hf : Scheme.Hom.IsOver f (Spec (.of ℂ))] : Xan ⟶ Yan :=
  hY.lift (ιX ≫ f.toLRSHom) <| by
    rw [Category.assoc, ← Scheme.Hom.comp_toLRSHom,
      (Scheme.Hom.isOver_iff (Spec (.of ℂ))).mp hf, hX.over_spec]

/-- Compatibility of `analytifyHom` with the comparison morphisms. -/
@[simp]
theorem analytifyHom_comp_ι {X Y : Scheme.{0}} [Scheme.Over X (Spec (.of ℂ))]
    [Scheme.Over Y (Spec (.of ℂ))]
    {Xan Yan : ComplexAnalyticSpace}
    {ιX : Xan.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace}
    {ιY : Yan.toLocallyRingedSpace ⟶ Y.toLocallyRingedSpace}
    (hX : IsUniversalAnalytification X Xan ιX)
    (hY : IsUniversalAnalytification Y Yan ιY)
    (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of ℂ))] :
    (analytifyHom hX hY f).toLRSHom ≫ ιY = ιX ≫ f.toLRSHom :=
  hY.lift_comp_ι _ _

/-- `analytifyHom` preserves identities. -/
@[simp]
theorem analytifyHom_id {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {Xan : ComplexAnalyticSpace}
    {ιX : Xan.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace}
    (hX : IsUniversalAnalytification X Xan ιX) :
    analytifyHom hX hX (𝟙 X) = 𝟙 Xan :=
  hX.hom_ext <| by
    rw [analytifyHom_comp_ι, scheme_id_toLRSHom, id_toLRSHom,
      Category.comp_id, Category.id_comp]

/-- `analytifyHom` preserves composition. -/
theorem analytifyHom_comp {X Y Z : Scheme.{0}}
    [Scheme.Over X (Spec (.of ℂ))] [Scheme.Over Y (Spec (.of ℂ))]
    [Scheme.Over Z (Spec (.of ℂ))]
    {Xan Yan Zan : ComplexAnalyticSpace}
    {ιX : Xan.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace}
    {ιY : Yan.toLocallyRingedSpace ⟶ Y.toLocallyRingedSpace}
    {ιZ : Zan.toLocallyRingedSpace ⟶ Z.toLocallyRingedSpace}
    (hX : IsUniversalAnalytification X Xan ιX)
    (hY : IsUniversalAnalytification Y Yan ιY)
    (hZ : IsUniversalAnalytification Z Zan ιZ)
    (f : X ⟶ Y) (g : Y ⟶ Z)
    [Scheme.Hom.IsOver f (Spec (.of ℂ))] [Scheme.Hom.IsOver g (Spec (.of ℂ))] :
    analytifyHom hX hZ (f ≫ g) = analytifyHom hX hY f ≫ analytifyHom hY hZ g :=
  hZ.hom_ext <| by
    rw [analytifyHom_comp_ι, Scheme.Hom.comp_toLRSHom, comp_toLRSHom, Category.assoc,
      analytifyHom_comp_ι, ← Category.assoc (analytifyHom hX hY f).toLRSHom,
      analytifyHom_comp_ι, Category.assoc]

/-- `analytifyHom` sends `ℂ`-scheme isomorphisms to isomorphisms of complex analytic spaces. -/
instance analytifyHom_isIso {X Y : Scheme.{0}} [Scheme.Over X (Spec (.of ℂ))]
    [Scheme.Over Y (Spec (.of ℂ))]
    {Xan Yan : ComplexAnalyticSpace}
    {ιX : Xan.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace}
    {ιY : Yan.toLocallyRingedSpace ⟶ Y.toLocallyRingedSpace}
    (hX : IsUniversalAnalytification X Xan ιX)
    (hY : IsUniversalAnalytification Y Yan ιY)
    (f : X ⟶ Y) [hf : Scheme.Hom.IsOver f (Spec (.of ℂ))] [IsIso f] :
    IsIso (analytifyHom hX hY f) := by
  have hinv : Scheme.Hom.IsOver (inv f) (Spec (.of ℂ)) :=
    (Scheme.Hom.isOver_iff (Spec (.of ℂ))).mpr <| by
      rw [IsIso.inv_comp_eq, (Scheme.Hom.isOver_iff (Spec (.of ℂ))).mp hf]
  refine ⟨⟨analytifyHom hY hX (inv f), ?_, ?_⟩⟩
  · apply hX.hom_ext
    rw [comp_toLRSHom, Category.assoc, analytifyHom_comp_ι,
      ← Category.assoc (analytifyHom hX hY f).toLRSHom, analytifyHom_comp_ι, Category.assoc,
      ← Scheme.Hom.comp_toLRSHom, IsIso.hom_inv_id, scheme_id_toLRSHom,
      id_toLRSHom, Category.comp_id, Category.id_comp]
  · apply hY.hom_ext
    rw [comp_toLRSHom, Category.assoc, analytifyHom_comp_ι,
      ← Category.assoc (analytifyHom hY hX (inv f)).toLRSHom, analytifyHom_comp_ι, Category.assoc,
      ← Scheme.Hom.comp_toLRSHom, IsIso.inv_hom_id, scheme_id_toLRSHom,
      id_toLRSHom, Category.comp_id, Category.id_comp]

/-- Combined analytification witness requiring both the full `ComplexAnalyticSpace`-universal
property and `SerreGAGA`'s `PaperLib.AlgebraicGeometry.IsComplexAnalytification` data (topological
comparison, Oka coherence, exact pullback, and preservation of coherent sheaves). -/
structure IsAnalyticSpaceAnalytification (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    (Xan : ComplexAnalyticSpace) (ι : Xan.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace) :
    Prop where
  toIsUniversal : IsUniversalAnalytification X Xan ι
  toIsComplexAnalytification : IsComplexAnalytification X Xan.toLocallyRingedSpace ι

/-- Unfolding characterization of `IsAnalyticSpaceAnalytification`. -/
theorem isAnalyticSpaceAnalytification_iff (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    (Xan : ComplexAnalyticSpace) (ι : Xan.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace) :
    IsAnalyticSpaceAnalytification X Xan ι ↔
      IsUniversalAnalytification X Xan ι ∧
        IsComplexAnalytification X Xan.toLocallyRingedSpace ι :=
  ⟨fun h ↦ ⟨h.toIsUniversal, h.toIsComplexAnalytification⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Canonical topological comparison homeomorphism `Xan.carrier ≃ₜ X.Analytification ℂ`
intertwining `ι.base` and `Scheme.Analytification.toScheme`. -/
def IsAnalyticSpaceAnalytification.topHomeomorph {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {Xan : ComplexAnalyticSpace} {ι : Xan.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace}
    (h : IsAnalyticSpaceAnalytification X Xan ι) :
    { e : Xan.carrier ≃ₜ X.Analytification ℂ // ∀ z : Xan, ι.base z = (e z).toScheme } :=
  Classical.choice h.toIsComplexAnalytification.topComparison

/-- Compatibility of `analytifyHom` with `topHomeomorph` and `Scheme.Hom.analytificationMap`
when the target scheme `Y` is locally of finite type over `ℂ`. -/
theorem IsAnalyticSpaceAnalytification.analytifyHom_topHomeomorph
    {X Y : Scheme.{0}} [Scheme.Over X (Spec (.of ℂ))] [Scheme.Over Y (Spec (.of ℂ))]
    [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))]
    {Xan Yan : ComplexAnalyticSpace}
    {ιX : Xan.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace}
    {ιY : Yan.toLocallyRingedSpace ⟶ Y.toLocallyRingedSpace}
    (hX : IsAnalyticSpaceAnalytification X Xan ιX)
    (hY : IsAnalyticSpaceAnalytification Y Yan ιY)
    (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of ℂ))] (z : Xan) :
    hY.topHomeomorph.1 ((analytifyHom hX.toIsUniversal hY.toIsUniversal f).toLRSHom.base z) =
      f.analytificationMap (hX.topHomeomorph.1 z) := by
  apply Scheme.Analytification.toScheme_injective (K := ℂ) (X := Y)
  rw [← hY.topHomeomorph.2, Scheme.Analytification.toScheme_analytificationMap,
    ← hX.topHomeomorph.2]
  have hcomp := congrArg (fun k : Xan.toLocallyRingedSpace ⟶ Y.toLocallyRingedSpace ↦ k.base z)
    (analytifyHom_comp_ι hX.toIsUniversal hY.toIsUniversal f)
  simpa only [LocallyRingedSpace.comp_base, TopCat.hom_comp, ContinuousMap.comp_apply] using hcomp

/-- Separated schemes over `ℂ` have Hausdorff complex analytifications. -/
theorem IsAnalyticSpaceAnalytification.t2Space_of_isSeparated
    {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [IsSeparated (X ↘ Spec (.of ℂ))]
    {Xan : ComplexAnalyticSpace} {ι : Xan.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace}
    (h : IsAnalyticSpaceAnalytification X Xan ι) : T2Space Xan.carrier :=
  h.topHomeomorph.1.isEmbedding.t2Space

/-- Projective schemes over `ℂ` have compact complex analytifications. -/
theorem IsAnalyticSpaceAnalytification.compactSpace_of_isProjectiveOver
    {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [Scheme.IsProjectiveOver ℂ (X := X)]
    {Xan : ComplexAnalyticSpace} {ι : Xan.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace}
    (h : IsAnalyticSpaceAnalytification X Xan ι) : CompactSpace Xan.carrier :=
  h.topHomeomorph.1.symm.compactSpace

/-- Coherent-sheaf analytification functor `CoherentSheaf X ⥤ Xan.CoherentSheaf` induced by an
analytic-space analytification. -/
@[expose]
def IsAnalyticSpaceAnalytification.analytifyCoherentFunctor
    {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {Xan : ComplexAnalyticSpace} {ι : Xan.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace}
    (h : IsAnalyticSpaceAnalytification X Xan ι) :
    TauCeti.AlgebraicGeometry.CoherentSheaf X ⥤
      PaperLib.AlgebraicGeometry.LocallyRingedSpace.CoherentSheaf Xan.toLocallyRingedSpace :=
  analytifyCoherentSheaf ι h.toIsComplexAnalytification.preservesCoherent

/-- Definitional unfolding of `IsAnalyticSpaceAnalytification.analytifyCoherentFunctor`. -/
theorem IsAnalyticSpaceAnalytification.analytifyCoherentFunctor_def
    {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {Xan : ComplexAnalyticSpace} {ι : Xan.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace}
    (h : IsAnalyticSpaceAnalytification X Xan ι) :
    h.analytifyCoherentFunctor =
      analytifyCoherentSheaf ι h.toIsComplexAnalytification.preservesCoherent :=
  rfl

/-- On objects, `h.analytifyCoherentFunctor` acts by `modulePullback ι`. -/
@[simp]
theorem IsAnalyticSpaceAnalytification.analytifyCoherentFunctor_obj_obj
    {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {Xan : ComplexAnalyticSpace} {ι : Xan.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace}
    (h : IsAnalyticSpaceAnalytification X Xan ι)
    (F : TauCeti.AlgebraicGeometry.CoherentSheaf X) :
    (h.analytifyCoherentFunctor.obj F).obj = (modulePullback ι).obj F.obj :=
  analytifyCoherentSheaf_obj_obj ι h.toIsComplexAnalytification.preservesCoherent F

/-- On morphisms, `h.analytifyCoherentFunctor` acts by `(modulePullback ι).map`. -/
@[simp]
theorem IsAnalyticSpaceAnalytification.analytifyCoherentFunctor_map_hom
    {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {Xan : ComplexAnalyticSpace} {ι : Xan.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace}
    (h : IsAnalyticSpaceAnalytification X Xan ι)
    {F G : TauCeti.AlgebraicGeometry.CoherentSheaf X} (α : F ⟶ G) :
    (h.analytifyCoherentFunctor.map α).hom = (modulePullback ι).map α.hom :=
  analytifyCoherentSheaf_map_hom ι h.toIsComplexAnalytification.preservesCoherent α

end UniversalAnalytification

/-! ### 2. Unconditional Affine Base Cases -/

section AffineBaseCases

private theorem isIso_holomorphicToSpecComplex_zero :
    IsIso (holomorphicToSpecComplex (Fin 0 → ℂ) (Fin 0 → ℂ)) := by
  let φ := holomorphicToSpecComplex (Fin 0 → ℂ) (Fin 0 → ℂ)
  have hbase : IsIso φ.base := by
    refine ⟨⟨TopCat.ofHom ⟨fun _ ↦ 0, continuous_const⟩, ?_, ?_⟩⟩
    · ext x; exact Subsingleton.elim (α := Fin 0 → ℂ) _ _
    · ext p; exact Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
  have hc : IsIso φ.c := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro U
    let U₀ : Opens (Spec (.of ℂ)).carrier := unop U
    by_cases hU : (U₀ : Set (Spec (.of ℂ)).carrier).Nonempty
    · obtain ⟨p₀, hp₀⟩ := hU
      have hUtop : U₀ = ⊤ :=
        Opens.ext <| Set.eq_univ_iff_forall.mpr fun p ↦
          Subsingleton.elim (α := PrimeSpectrum ℂ) p p₀ ▸ hp₀
      have hUop : U = op ⊤ := congrArg op hUtop
      rw [hUop]
      change IsIso (φ.c.app (op ⊤))
      rw [holomorphicToSpecComplex_c_app_top]
      have hconst : IsIso (holomorphicConstSectionHom (Fin 0 → ℂ) (Fin 0 → ℂ)) :=
        (ConcreteCategory.isIso_iff_bijective _).mpr bijective_holomorphicConstSectionHom
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance hconst
    · have hUbot : U₀ = ⊥ := Opens.ext <| Set.not_nonempty_iff_eq_empty.mp hU
      have h1 : U = op ⊥ := congrArg op hUbot
      rw [h1]
      have tSrc : Limits.IsTerminal ((Spec (.of ℂ)).presheaf.obj (op ⊥)) :=
        TopCat.Sheaf.isTerminalOfEmpty (Spec (.of ℂ)).sheaf
      have tTgt : Limits.IsTerminal
          (((TopCat.Presheaf.pushforward CommRingCat φ.base).obj
            (holomorphicLocallyRingedSpace (Fin 0 → ℂ) (Fin 0 → ℂ)).presheaf).obj (op ⊥)) :=
        TopCat.Sheaf.isTerminalOfEmpty
          (holomorphicLocallyRingedSpace (Fin 0 → ℂ) (Fin 0 → ℂ)).sheaf
      exact ⟨⟨tSrc.from _, tSrc.hom_ext _ _, tTgt.hom_ext _ _⟩⟩
  have hpre : IsIso ((LocallyRingedSpace.forgetToSheafedSpace ⋙
      SheafedSpace.forgetToPresheafedSpace).map φ) :=
    @PresheafedSpace.isIso_of_components _ _ _ _
      ((LocallyRingedSpace.forgetToSheafedSpace ⋙
        SheafedSpace.forgetToPresheafedSpace).map φ) hbase hc
  exact @isIso_of_reflects_iso _ _ _ _ _ _ φ
    (LocallyRingedSpace.forgetToSheafedSpace ⋙ SheafedSpace.forgetToPresheafedSpace)
    hpre inferInstance

private def modulePullbackCompIso {X : Scheme.{0}} {Z₀ Z₁ : LocallyRingedSpace.{0}}
    (e : Z₁ ≅ Z₀) (ι₀ : Z₀ ⟶ X.toLocallyRingedSpace) :
    modulePullback (e.hom ≫ ι₀) ≅
      modulePullback ι₀ ⋙ LocallyRingedSpace.Modules.restrictFunctor e.hom := by
  let R₁ := LocallyRingedSpace.Modules.restrictFunctor e.hom
  have hAdj₁ : R₁ ⊣ e.hom.pushforwardModule :=
    LocallyRingedSpace.Modules.restrictAdjunction e.hom
  have hAdj₀ : ι₀.pullbackModule ⊣ ι₀.pushforwardModule :=
    LocallyRingedSpace.Hom.pullbackPushforwardAdjunction ι₀
  have hAdjComp :
      (ι₀.pullbackModule ⋙ R₁) ⊣ (e.hom.pushforwardModule ⋙ ι₀.pushforwardModule) :=
    hAdj₀.comp hAdj₁
  let hR0 := SheafOfModules.pushforwardComp ι₀.toRingCatSheafHom e.hom.toRingCatSheafHom
  have hSheafEq :
      ((ι₀.toRingCatSheafHom ≫
        ((Opens.map ι₀.base).sheafPushforwardContinuous RingCat _ _).map
          e.hom.toRingCatSheafHom) :
        X.ringCatSheaf ⟶
          ((Opens.map ι₀.base ⋙ Opens.map e.hom.base).sheafPushforwardContinuous
            RingCat _ _).obj Z₁.ringCatSheaf) = (e.hom ≫ ι₀).toRingCatSheafHom := by
    simp only [LocallyRingedSpace.Hom.toRingCatSheafHom_def]
    ext : 3
    rfl
  have hR : (e.hom ≫ ι₀).pushforwardModule ≅
      e.hom.pushforwardModule ⋙ ι₀.pushforwardModule := by
    rw [LocallyRingedSpace.Hom.pushforwardModule_def,
      LocallyRingedSpace.Hom.pushforwardModule_def,
      LocallyRingedSpace.Hom.pushforwardModule_def]
    exact (hR0 ≪≫ SheafOfModules.pushforwardCongr hSheafEq).symm
  have hAdj' : (ι₀.pullbackModule ⋙ R₁) ⊣ (e.hom ≫ ι₀).pushforwardModule :=
    hAdjComp.ofNatIsoRight hR.symm
  have hIso := (LocallyRingedSpace.Hom.pullbackPushforwardAdjunction (e.hom ≫ ι₀)).leftAdjointUniq
    hAdj'
  rw [← LocallyRingedSpace.Hom.pullbackModule_eq_modulePullback,
    ← LocallyRingedSpace.Hom.pullbackModule_eq_modulePullback]
  exact hIso

private theorem shortExact_map_of_adjoints {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] {S : ShortComplex C} (hS : S.ShortExact)
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.IsLeftAdjoint] [F.IsRightAdjoint] :
    (S.map F).ShortExact :=
  ShortComplex.ShortExact.map_of_exact hS F

private theorem isComplexAnalytification_of_lrsIso
    {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {Z₀ Z₁ : LocallyRingedSpace.{0}} {ι₀ : Z₀ ⟶ X.toLocallyRingedSpace}
    (h₀ : IsComplexAnalytification X Z₀ ι₀) (e : Z₁ ≅ Z₀) :
    IsComplexAnalytification X Z₁ (e.hom ≫ ι₀) where
  topComparison := by
    obtain ⟨⟨f₀, hf₀⟩⟩ := h₀.topComparison
    let eb : Z₁.carrier ≃ₜ Z₀.carrier :=
      TopCat.homeoOfIso (LocallyRingedSpace.forgetToTop.mapIso e)
    refine ⟨⟨eb.trans f₀, fun z ↦ ?_⟩⟩
    exact hf₀ (eb z)
  universalProperty E M _ _ _ _ _ _ ψ hψ := by
    obtain ⟨φ₀, hφ₀, huniq⟩ := h₀.universalProperty E M ψ hψ
    refine ⟨φ₀ ≫ e.inv, ?_, ?_⟩
    · dsimp only
      rw [Category.assoc, ← Category.assoc e.inv, e.inv_hom_id, Category.id_comp, hφ₀]
    · intro φ' hφ'
      rw [Iso.eq_comp_inv]
      apply huniq
      rw [Category.assoc]
      exact hφ'
  okaCoherent :=
    have : PaperLib.AlgebraicGeometry.LocallyRingedSpace.IsOkaCoherent Z₀ := h₀.okaCoherent
    LocallyRingedSpace.IsOkaCoherent.of_iso e
  exactPullback S hS := by
    let hIso := modulePullbackCompIso e ι₀
    have hS₀ : (S.map (modulePullback ι₀)).ShortExact := h₀.exactPullback S hS
    have hPresZ := CategoryTheory.Functor.preservesZeroMorphisms_of_additive
      (LocallyRingedSpace.Modules.restrictFunctor e.hom)
    have hLeft := (LocallyRingedSpace.Modules.restrictAdjunction e.hom).isLeftAdjoint
    have hRight : (LocallyRingedSpace.Modules.restrictFunctor e.hom).IsRightAdjoint :=
      inferInstance
    have hExact := @shortExact_map_of_adjoints _ _ _ _ _ _
      (S.map (modulePullback ι₀)) hS₀
      (LocallyRingedSpace.Modules.restrictFunctor e.hom) hPresZ hLeft hRight
    let hSIso : S.map (modulePullback (e.hom ≫ ι₀)) ≅
        @ShortComplex.map _ _ _ _ _ _ (S.map (modulePullback ι₀))
          (LocallyRingedSpace.Modules.restrictFunctor e.hom) hPresZ :=
      ShortComplex.isoMk (hIso.app S.X₁) (hIso.app S.X₂) (hIso.app S.X₃)
        (hIso.hom.naturality S.f).symm (hIso.hom.naturality S.g).symm
    exact (ShortComplex.shortExact_iff_of_iso hSIso).mpr hExact
  preservesCoherent F hF := by
    have hF₀ : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent
        ((modulePullback ι₀).obj F) := h₀.preservesCoherent F hF
    let hIso := modulePullbackCompIso e ι₀
    have hR1F : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent
        ((LocallyRingedSpace.Modules.restrictFunctor e.hom).obj ((modulePullback ι₀).obj F)) :=
      @LocallyRingedSpace.Modules.IsCoherent.of_lrsIso _ _ e ((modulePullback ι₀).obj F) hF₀
    exact @PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent.of_iso _ _ _
      (hIso.app F).symm hR1F

/-- The canonical one-point complex analytic space `(Spec ℂ)^{an}`. -/
@[expose] def specComplexAnalytic : ComplexAnalyticSpace :=
  ofManifold (Fin 0 → ℂ) (Fin 0 → ℂ)

/-- Definitional unfolding of `specComplexAnalytic`. -/
theorem specComplexAnalytic_def :
    specComplexAnalytic = ofManifold (Fin 0 → ℂ) (Fin 0 → ℂ) := rfl

private theorem specComplex_over_eq_id :
    (Spec (.of ℂ) ↘ Spec (.of ℂ)) = 𝟙 (Spec (.of ℂ)) := by
  change Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) = 𝟙 (Spec (.of ℂ))
  have h : CommRingCat.ofHom (algebraMap ℂ ℂ) = 𝟙 (CommRingCat.of ℂ) := by
    apply CommRingCat.hom_ext
    ext c
    rfl
  rw [h, Spec.map_id]

/-- The one-point complex analytic space `specComplexAnalytic` together with its structure morphism
is an analytic-space analytification of `Spec ℂ`. -/
theorem isAnalyticSpaceAnalytification_specComplex :
    IsAnalyticSpaceAnalytification (Spec (.of ℂ)) specComplexAnalytic
      specComplexAnalytic.toSpecComplex where
  toIsUniversal :=
    have : IsIso specComplexAnalytic.toSpecComplex := isIso_holomorphicToSpecComplex_zero
    { over_spec := by
        rw [specComplex_over_eq_id, scheme_id_toLRSHom, Category.comp_id]
      universalProperty := fun T ψ hψ ↦ by
        rw [specComplex_over_eq_id, scheme_id_toLRSHom, Category.comp_id] at hψ
        refine ⟨⟨ψ ≫ inv specComplexAnalytic.toSpecComplex, ?_⟩, ?_, ?_⟩
        · rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, hψ]
        · dsimp only
          rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
        · intro φ' hφ'
          apply Hom.ext
          dsimp only
          rw [← cancel_mono specComplexAnalytic.toSpecComplex, hφ', Category.assoc,
            IsIso.inv_hom_id, Category.comp_id] }
  toIsComplexAnalytification := by
    have : IsIso specComplexAnalytic.toSpecComplex := isIso_holomorphicToSpecComplex_zero
    let e : specComplexAnalytic.toLocallyRingedSpace ≅ (Spec (.of ℂ)).toLocallyRingedSpace :=
      asIso specComplexAnalytic.toSpecComplex
    have hcomp : e.hom ≫ 𝟙 (Spec (.of ℂ)).toLocallyRingedSpace =
        specComplexAnalytic.toSpecComplex := Category.comp_id _
    rw [← hcomp]
    exact isComplexAnalytification_of_lrsIso isComplexAnalytification_spec_complex e

/-- Unconditional universal analytification of polynomial affine space `Spec ℂ[X₁, …, Xₙ]` by
the complex manifold `ℂⁿ`. -/
theorem isUniversalAnalytification_specMvPolynomial (n : ℕ) :
    IsUniversalAnalytification (Spec (.of (MvPolynomial (Fin n) ℂ)))
      (ofManifold (Fin n → ℂ) (Fin n → ℂ)) (complexAffineSpaceComparison n) where
  over_spec := by
    change complexAffineSpaceComparison n ≫
      (Spec.map (CommRingCat.ofHom MvPolynomial.C)).toLRSHom = _
    exact complexAffineSpaceComparison_comp_spec_C n
  universalProperty T ψ hψ := by
    let ψ' : { η : T.toLocallyRingedSpace ⟶
        (Spec (.of (MvPolynomial (Fin n) ℂ))).toLocallyRingedSpace //
        η ≫ (Spec.map (CommRingCat.ofHom MvPolynomial.C)).toLRSHom = T.toSpecComplex } :=
      ⟨ψ, hψ⟩
    refine ⟨(affineSpaceUniversalEquiv T n).symm ψ', ?_, ?_⟩
    · have happ := congrArg Subtype.val ((affineSpaceUniversalEquiv T n).apply_symm_apply ψ')
      rw [affineSpaceUniversalEquiv_apply_coe] at happ
      exact happ
    · intro φ' hφ'
      exact (Equiv.eq_symm_apply (affineSpaceUniversalEquiv T n)).mpr
        (Subtype.ext (by simpa [ψ', affineSpaceUniversalEquiv_apply_coe] using hφ'))

/-- Unconditional universal analytification of affine `n`-space `𝔸ⁿ_ℂ` by `ℂⁿ`. -/
theorem isUniversalAnalytification_affineSpace (n : ℕ) :
    IsUniversalAnalytification 𝔸(Fin n; Spec (.of ℂ))
      (ofManifold (Fin n → ℂ) (Fin n → ℂ))
      (complexAffineSpaceComparison n ≫
        (AffineSpace.SpecIso (Fin n) (.of ℂ)).inv.toLRSHom) := by
  have he : Scheme.Hom.IsOver (AffineSpace.SpecIso (Fin n) (.of ℂ)).inv (Spec (.of ℂ)) :=
    (Scheme.Hom.isOver_iff (Spec (.of ℂ))).mpr
      (AffineSpace.SpecIso_inv_over (n := Fin n) (.of ℂ))
  have : Scheme.Hom.IsOver (AffineSpace.SpecIso (Fin n) (.of ℂ)).symm.hom (Spec (.of ℂ)) := he
  exact (isUniversalAnalytification_specMvPolynomial n).comp_schemeIso
    (AffineSpace.SpecIso (Fin n) (.of ℂ)).symm

private def topOpenAmbientIso (n : ℕ) :
    ofManifold (Fin n → ℂ) (⊤ : Opens (Fin n → ℂ)) ≅
      ofManifold (Fin n → ℂ) (Fin n → ℂ) :=
  let f : (⊤ : Opens (Fin n → ℂ)) → Fin n → ℂ := Subtype.val
  let g : (Fin n → ℂ) → (⊤ : Opens (Fin n → ℂ)) := fun z ↦ ⟨z, Opens.mem_top z⟩
  have hf : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ f := contMDiff_subtype_val
  have hg : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ g :=
    (ContMDiff.subtypeVal_comp_iff (⊤ : Opens (Fin n → ℂ)) g).mp contMDiff_id
  let φ₀ := ChartedSpace.locallyRingedSpaceMap f hf
  let ψ₀ := ChartedSpace.locallyRingedSpaceMap g hg
  have hcomp₁ : φ₀ ≫ ψ₀ = 𝟙 _ := by
    apply eq_locallyRingedSpaceMap_of_over_spec_complex
    · rw [Category.assoc, locallyRingedSpaceMap_comp_holomorphicToSpecComplex,
        locallyRingedSpaceMap_comp_holomorphicToSpecComplex]
    · change ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ (g ∘ f)
      exact hg.comp hf
  have hcomp₂ : ψ₀ ≫ φ₀ = 𝟙 _ := by
    apply eq_locallyRingedSpaceMap_of_over_spec_complex
    · rw [Category.assoc, locallyRingedSpaceMap_comp_holomorphicToSpecComplex,
        locallyRingedSpaceMap_comp_holomorphicToSpecComplex]
    · change ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ (f ∘ g)
      exact hf.comp hg
  { hom := ⟨φ₀, locallyRingedSpaceMap_comp_holomorphicToSpecComplex f hf⟩
    inv := ⟨ψ₀, locallyRingedSpaceMap_comp_holomorphicToSpecComplex g hg⟩
    hom_inv_id := Hom.ext hcomp₁
    inv_hom_id := Hom.ext hcomp₂ }

private theorem topOpenAmbientIso_hom_toLRSHom (n : ℕ) :
    (topOpenAmbientIso n).hom.toLRSHom =
      ChartedSpace.locallyRingedSpaceMap
        (Subtype.val : (⊤ : Opens (Fin n → ℂ)) → Fin n → ℂ) contMDiff_subtype_val := rfl

private theorem specMapQuotientMk_cancel_right {n m : ℕ}
    (P : Fin m → MvPolynomial (Fin n) ℂ) {T : LocallyRingedSpace.{0}}
    {η₁ η₂ : T ⟶ (Spec (.of (MvPolynomial (Fin n) ℂ ⧸
        Ideal.span (Set.range P)))).toLocallyRingedSpace}
    (h : η₁ ≫ (Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk (Ideal.span (Set.range P))))).toLRSHom =
      η₂ ≫ (Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk (Ideal.span (Set.range P))))).toLRSHom) :
    η₁ = η₂ := by
  let I := Ideal.span (Set.range P)
  let A := CommRingCat.of (MvPolynomial (Fin n) ℂ ⧸ I)
  let R := CommRingCat.of (MvPolynomial (Fin n) ℂ)
  let q : R ⟶ A := CommRingCat.ofHom (Ideal.Quotient.mk I)
  have h' : (η₁ : T ⟶ Spec.toLocallyRingedSpace.obj (op A)) ≫
        Spec.toLocallyRingedSpace.map q.op =
      (η₂ : T ⟶ Spec.toLocallyRingedSpace.obj (op A)) ≫
        Spec.toLocallyRingedSpace.map q.op := h
  apply (ΓSpec.locallyRingedSpaceAdjunction.homEquiv T (op A)).symm.injective
  apply Quiver.Hom.unop_inj
  apply CommRingCat.hom_ext
  refine RingHom.ext fun x ↦ ?_
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h'' := congrArg
    (fun k ↦ ((ΓSpec.locallyRingedSpaceAdjunction.homEquiv T (op R)).symm k).unop r) h'
  have hnat₁ := congrArg (fun k ↦ k.unop r)
    (ΓSpec.locallyRingedSpaceAdjunction.homEquiv_naturality_right_symm
      (X := T) (Y := op A) (Y' := op R) η₁ q.op)
  have hnat₂ := congrArg (fun k ↦ k.unop r)
    (ΓSpec.locallyRingedSpaceAdjunction.homEquiv_naturality_right_symm
      (X := T) (Y := op A) (Y' := op R) η₂ q.op)
  exact hnat₁.symm.trans (h''.trans hnat₂)

/-- Unconditional universal analytification of every finitely presented affine `ℂ`-scheme
`Spec (ℂ[X₁, …, Xₙ] ⧸ (P₁, …, Pₘ))` by the local analytic model
`LocalModelSpace.ofMvPolynomials P`. -/
theorem isUniversalAnalytification_specQuotient {n m : ℕ}
    (P : Fin m → MvPolynomial (Fin n) ℂ) :
    IsUniversalAnalytification
      (Spec (.of (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range P))))
      (LocalModelSpace.ofMvPolynomials P).toComplexAnalyticSpace
      (LocalModelSpace.toSpecQuotient P) where
  over_spec := by
    change LocalModelSpace.toSpecQuotient P ≫ (Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range P))))).toLRSHom =
      (LocalModelSpace.ofMvPolynomials P).toSpecComplex
    exact LocalModelSpace.toSpecQuotient_comp_spec_algebraMap P
  universalProperty T ψ hψ := by
    let I := Ideal.span (Set.range P)
    let A := MvPolynomial (Fin n) ℂ ⧸ I
    let q : MvPolynomial (Fin n) ℂ →+* A := Ideal.Quotient.mk I
    let ψ₀ : T.toLocallyRingedSpace ⟶ (Spec (.of (MvPolynomial (Fin n) ℂ))).toLocallyRingedSpace :=
      ψ ≫ (Spec.map (CommRingCat.ofHom q)).toLRSHom
    have hqalg : CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ)) ≫
        CommRingCat.ofHom q = CommRingCat.ofHom (algebraMap ℂ A) := by
      apply CommRingCat.hom_ext
      exact RingHom.ext fun c ↦ by
        simp [q, A, IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin n) ℂ) A]
    have hψ₀ : ψ₀ ≫ (Spec (.of (MvPolynomial (Fin n) ℂ)) ↘ Spec (.of ℂ)).toLRSHom =
        T.toSpecComplex := by
      dsimp only [ψ₀]
      rw [Category.assoc, ← Scheme.Hom.comp_toLRSHom]
      change ψ ≫ (Spec.map (CommRingCat.ofHom q) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ)))).toLRSHom =
        T.toSpecComplex
      rw [← AlgebraicGeometry.Spec.map_comp, hqalg]
      exact hψ
    obtain ⟨f, hf, hfuniq⟩ :=
      (isUniversalAnalytification_specMvPolynomial n).universalProperty T ψ₀ hψ₀
    let j := topOpenAmbientIso n
    let f' : T ⟶ ofManifold (Fin n → ℂ) (⊤ : Opens (Fin n → ℂ)) := f ≫ j.inv
    have hfj : f'.toLRSHom ≫ j.hom.toLRSHom = f.toLRSHom := by
      dsimp only [f']
      rw [comp_toLRSHom, Category.assoc, ← comp_toLRSHom, j.inv_hom_id, id_toLRSHom,
        Category.comp_id]
    have heqZero (i : Fin m) :
        f'.toLRSHom.c.app (op ⊤) ((LocalModelSpace.ofMvPolynomials P).equations i) = 0 := by
      have hLHS := congrArg
        (fun k ↦ ((ΓSpec.locallyRingedSpaceAdjunction.homEquiv T.toLocallyRingedSpace
          (op (.of (MvPolynomial (Fin n) ℂ)))).symm k).unop (P i)) hf
      have hSpecEval :
          ((ΓSpec.locallyRingedSpaceAdjunction.homEquiv T.toLocallyRingedSpace
            (op (.of (MvPolynomial (Fin n) ℂ)))).symm
            (f.toLRSHom ≫ complexAffineSpaceComparison n)).unop (P i) =
            f.toLRSHom.c.app (op ⊤) (mvPolynomialEvalSectionHom n (P i)) := by
        have hnatL := ΓSpec.locallyRingedSpaceAdjunction.homEquiv_naturality_left_symm
          (X' := T.toLocallyRingedSpace)
          (X := (ofManifold (Fin n → ℂ) (Fin n → ℂ)).toLocallyRingedSpace)
          (Y := op (.of (MvPolynomial (Fin n) ℂ)))
          f.toLRSHom (complexAffineSpaceComparison n)
        rw [hnatL]
        have hcomp :
            ((ΓSpec.locallyRingedSpaceAdjunction.homEquiv
              (holomorphicLocallyRingedSpace (Fin n → ℂ) (Fin n → ℂ))
              (op (.of (MvPolynomial (Fin n) ℂ)))).symm
              (complexAffineSpaceComparison n)).unop = mvPolynomialEvalSectionHom n := by
          rw [complexAffineSpaceComparison_def]
          exact congrArg Quiver.Hom.unop
            ((ΓSpec.locallyRingedSpaceAdjunction.homEquiv
              (holomorphicLocallyRingedSpace (Fin n → ℂ) (Fin n → ℂ))
              (op (.of (MvPolynomial (Fin n) ℂ)))).symm_apply_apply
              (op (mvPolynomialEvalSectionHom n)))
        change (LocallyRingedSpace.Γ.map f.toLRSHom.op)
          (((ΓSpec.locallyRingedSpaceAdjunction.homEquiv
            (holomorphicLocallyRingedSpace (Fin n → ℂ) (Fin n → ℂ))
            (op (.of (MvPolynomial (Fin n) ℂ)))).symm
            (complexAffineSpaceComparison n)).unop (P i)) = _
        rw [hcomp]
        rfl
      have hRHSZero :
          ((ΓSpec.locallyRingedSpaceAdjunction.homEquiv T.toLocallyRingedSpace
            (op (.of (MvPolynomial (Fin n) ℂ)))).symm ψ₀).unop (P i) = 0 := by
        have hnat := congrArg (fun k ↦ k.unop (P i))
          (ΓSpec.locallyRingedSpaceAdjunction.homEquiv_naturality_right_symm
            (X := T.toLocallyRingedSpace) (Y := op (.of A))
            (Y' := op (.of (MvPolynomial (Fin n) ℂ))) ψ (CommRingCat.ofHom q).op)
        have hRHS0 : ((ΓSpec.locallyRingedSpaceAdjunction.homEquiv T.toLocallyRingedSpace
            (op (.of A))).symm ψ ≫ (CommRingCat.ofHom q).op).unop (P i) = 0 := by
          have hqPi : q (P i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
          change ((ΓSpec.locallyRingedSpaceAdjunction.homEquiv T.toLocallyRingedSpace
            (op (.of A))).symm ψ).unop (q (P i)) = 0
          rw [hqPi, map_zero]
        exact hnat.trans hRHS0
      have hfPi : f.toLRSHom.c.app (op ⊤) (mvPolynomialEvalSectionHom n (P i)) = 0 :=
        hSpecEval.symm.trans (hLHS.trans hRHSZero)
      have hjhom : j.hom.toLRSHom = ChartedSpace.locallyRingedSpaceMap
          (Subtype.val : (⊤ : Opens (Fin n → ℂ)) → Fin n → ℂ) contMDiff_subtype_val :=
        topOpenAmbientIso_hom_toLRSHom n
      let eqi : (holomorphicLocallyRingedSpace (Fin n → ℂ)
          (⊤ : Opens (Fin n → ℂ))).presheaf.obj (op ⊤) :=
        (LocalModelSpace.ofMvPolynomials P).equations i
      let rhs : (holomorphicLocallyRingedSpace (Fin n → ℂ)
          (⊤ : Opens (Fin n → ℂ))).presheaf.obj (op ⊤) :=
        (ChartedSpace.locallyRingedSpaceMap
          (Subtype.val : (⊤ : Opens (Fin n → ℂ)) → Fin n → ℂ) contMDiff_subtype_val).c.app
          (op ⊤) (mvPolynomialEvalSectionHom n (P i))
      have heqs0 : eqi = rhs := by
        apply (holomorphicSectionEquiv (E := Fin n → ℂ)
          (M := (⊤ : Opens (Fin n → ℂ))) ⊤).injective
        ext z
        rw [holomorphicSectionEquiv_apply_coe, holomorphicSectionEquiv_apply_coe]
        change ((LocalModelSpace.ofMvPolynomials P).equations i) z =
          (mvPolynomialEvalSectionHom n (P i)) ⟨z.1.1, Opens.mem_top z.1.1⟩
        rw [LocalModelSpace.ofMvPolynomials_equations_apply, mvPolynomialEvalSectionHom_apply]
      have heqs : (LocalModelSpace.ofMvPolynomials P).equations i =
          j.hom.toLRSHom.c.app (op ⊤) (mvPolynomialEvalSectionHom n (P i)) :=
        heqs0.trans (by rw [hjhom])
      rw [heqs]
      have hccomp :
          f'.toLRSHom.c.app (op ⊤) (j.hom.toLRSHom.c.app (op ⊤)
            (mvPolynomialEvalSectionHom n (P i))) =
            (f'.toLRSHom ≫ j.hom.toLRSHom).c.app (op ⊤)
              (mvPolynomialEvalSectionHom n (P i)) := rfl
      rw [hccomp, hfj, hfPi]
      rfl
    have hker : ∀ U : Opens (LocalModelSpace.ofMvPolynomials P).ambientSpace.carrier,
        (LocalModelSpace.ofMvPolynomials P).idealSheaf.ideal U ≤
          RingHom.ker (f'.toLRSHom.c.app (op U)).hom := by
      intro U g hg
      rw [RingHom.mem_ker]
      apply TopCat.Presheaf.section_ext T.toLocallyRingedSpace.sheaf
      intro t ht
      have hg' : ∀ x : U,
          (LocalModelSpace.ofMvPolynomials P).ambientSpace.presheaf.germ U x.1 x.2 g ∈
            Ideal.span (Set.range fun i ↦
              (LocalModelSpace.ofMvPolynomials P).ambientSpace.presheaf.germ ⊤ x.1
                (Opens.mem_top x.1) ((LocalModelSpace.ofMvPolynomials P).equations i)) := by
        rw [LocalModelSpace.idealSheaf_def] at hg
        exact (LocallyRingedSpace.IdealSheaf.mem_ofSections_ideal_iff _).mp hg
      have hmap : T.presheaf.germ ((Opens.map f'.toLRSHom.base).obj U) t ht
          (f'.toLRSHom.c.app (op U) g) =
          (f'.toLRSHom.stalkMap t).hom
            ((LocalModelSpace.ofMvPolynomials P).ambientSpace.presheaf.germ U
              (f'.toLRSHom.base t) ht g) :=
        (LocallyRingedSpace.stalkMap_germ_apply f'.toLRSHom U t ht g).symm
      have hmem := hg' ⟨f'.toLRSHom.base t, ht⟩
      have hspan : Ideal.span (Set.range fun i ↦
          (LocalModelSpace.ofMvPolynomials P).ambientSpace.presheaf.germ ⊤
            (f'.toLRSHom.base t) (Opens.mem_top _)
            ((LocalModelSpace.ofMvPolynomials P).equations i)) ≤
          RingHom.ker (f'.toLRSHom.stalkMap t).hom := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        have hgerm := LocallyRingedSpace.stalkMap_germ_apply f'.toLRSHom
          (⊤ : Opens (ofManifold (Fin n → ℂ) (⊤ : Opens (Fin n → ℂ))).carrier)
          t (Opens.mem_top _) ((LocalModelSpace.ofMvPolynomials P).equations i)
        rw [SetLike.mem_coe, RingHom.mem_ker]
        exact hgerm.trans (by rw [heqZero i, map_zero])
      have hzero : (f'.toLRSHom.stalkMap t).hom
          ((LocalModelSpace.ofMvPolynomials P).ambientSpace.presheaf.germ U
            (f'.toLRSHom.base t) ht g) = 0 := RingHom.mem_ker.mp (hspan hmem)
      exact hmap.trans (hzero.trans (map_zero _).symm)
    obtain ⟨φLRS, hφLRS, hφLRSuniq⟩ :=
      (LocalModelSpace.ofMvPolynomials P).idealSheaf.existsUnique_comp_subspaceι f'.toLRSHom hker
    have hφOver : φLRS ≫ (LocalModelSpace.ofMvPolynomials P).toSpecComplex = T.toSpecComplex := by
      rw [LocalModelSpace.toSpecComplex_def, LocalModelSpace.ambientι_def, ← Category.assoc,
        hφLRS]
      exact f'.over_spec
    let φ : T ⟶ (LocalModelSpace.ofMvPolynomials P).toComplexAnalyticSpace := ⟨φLRS, hφOver⟩
    refine ⟨φ, ?_, ?_⟩
    · apply specMapQuotientMk_cancel_right P
      rw [Category.assoc, LocalModelSpace.toSpecQuotient_comp_spec_quotientMk P]
      have hj : ChartedSpace.locallyRingedSpaceMap
          (Subtype.val : (⊤ : Opens (Fin n → ℂ)) → Fin n → ℂ) contMDiff_subtype_val =
          j.hom.toLRSHom := (topOpenAmbientIso_hom_toLRSHom n).symm
      rw [hj]
      change (φLRS ≫ (LocalModelSpace.ofMvPolynomials P).ambientι) ≫
        (j.hom.toLRSHom ≫ complexAffineSpaceComparison n) = ψ₀
      rw [LocalModelSpace.ambientι_def, hφLRS, ← Category.assoc, hfj, hf]
    · intro φ' hφ'
      have hf'Comp : (φ'.toLRSHom ≫ (LocalModelSpace.ofMvPolynomials P).ambientι ≫
          j.hom.toLRSHom) ≫ complexAffineSpaceComparison n = ψ₀ := by
        have hj : j.hom.toLRSHom = ChartedSpace.locallyRingedSpaceMap
            (Subtype.val : (⊤ : Opens (Fin n → ℂ)) → Fin n → ℂ) contMDiff_subtype_val :=
          topOpenAmbientIso_hom_toLRSHom n
        rw [Category.assoc, Category.assoc, hj,
          ← LocalModelSpace.toSpecQuotient_comp_spec_quotientMk P, ← Category.assoc, hφ']
      have hdom : (ofManifold (Fin n → ℂ) (⊤ : Opens (Fin n → ℂ))).toSpecComplex =
          holomorphicToSpecComplex (Fin n → ℂ) (LocalModelSpace.ofMvPolynomials P).domain := rfl
      let φ'j : T ⟶ ofManifold (Fin n → ℂ) (Fin n → ℂ) :=
        ⟨φ'.toLRSHom ≫ (LocalModelSpace.ofMvPolynomials P).ambientι ≫ j.hom.toLRSHom, by
          rw [Category.assoc, Category.assoc, j.hom.over_spec, hdom,
            ← LocalModelSpace.toSpecComplex_def]
          exact φ'.over_spec⟩
      have hφ'jEq : φ'j = f := by
        refine (hfuniq φ'j ?_).trans (hfuniq f hf).symm
        exact hf'Comp
      have hφ'amb : φ'.toLRSHom ≫ (LocalModelSpace.ofMvPolynomials P).ambientι = f'.toLRSHom := by
        have hjcancel := congrArg (fun k : T ⟶ ofManifold (Fin n → ℂ) (Fin n → ℂ) ↦
          k.toLRSHom ≫ j.inv.toLRSHom) hφ'jEq
        dsimp only [φ'j] at hjcancel
        rw [Category.assoc, Category.assoc, ← comp_toLRSHom, j.hom_inv_id, id_toLRSHom] at hjcancel
        change (φ'.toLRSHom ≫ (LocalModelSpace.ofMvPolynomials P).ambientι) ≫
          𝟙 (LocalModelSpace.ofMvPolynomials P).ambientSpace = f'.toLRSHom at hjcancel
        rw [Category.comp_id] at hjcancel
        exact hjcancel
      exact Hom.ext (hφLRSuniq φ'.toLRSHom (by rw [← LocalModelSpace.ambientι_def]; exact hφ'amb))

end AffineBaseCases

/-! ### 3. Grothendieck's Complex Analytification Theorem and Oka Coherence -/

section GrothendieckAnalytification

/-- Grothendieck's Complex Analytification Theorem (existence and universal property):
every scheme `X` locally of finite type over `ℂ` admits a canonical complex analytic space
`X^{an}` together with a morphism `ι : X^{an} ⟶ X` of locally ringed spaces over `Spec ℂ`
satisfying both the full `ComplexAnalyticSpace` universal property and
`IsComplexAnalytification` (topological comparison, Oka coherence, exact coherent
pullback, and preservation of coherence).

Reference: A. Grothendieck (1971), *Revêtements étales et groupe fondamental* (SGA 1),
Lecture Notes in Math. 224, Springer, Exposé XII, Théorème 1.1 & §1.3; J.-P. Serre (1956),
*Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier 6, 1–42, §§1–2. -/
megatheorem grothendieck_complex_analytification
    (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] :
    ∃ (Xan : ComplexAnalyticSpace)
      (ι : Xan.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace),
      IsAnalyticSpaceAnalytification X Xan ι

/-- Properness of Complex Analytification (SGA 1, Exposé XII, Proposition 3.2): every
proper morphism `f : X ⟶ Y` between schemes locally of finite type over `ℂ` induces a
topologically proper continuous map `f^{an} : X(ℂ) → Y(ℂ)` on complex analytifications.

Proved unconditionally under standard Lean axioms via Chow's lemma in
`PaperLib.AlgebraicGeometry.Analytification.Proper`.

Reference: A. Grothendieck (1971), *Revêtements étales et groupe fondamental* (SGA 1),
Lecture Notes in Math. 224, Springer, Exposé XII, Proposition 3.2. -/
theorem isProperMap_analytificationMap_of_isProper
    {X Y : Scheme.{0}} [Scheme.Over X (Spec (.of ℂ))] [Scheme.Over Y (Spec (.of ℂ))]
    [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
    [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))]
    (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of ℂ))] [IsProper f] :
    IsProperMap (f.analytificationMap (K := ℂ)) :=
  PaperLib.AlgebraicGeometry.isProperMap_analytificationMap_of_isProper (K := ℂ) f

/-- Canonical complex analytification `X^{an}` of a scheme `X` locally of finite type over `ℂ`. -/
@[megatheorem_corollary]
def analytifyScheme (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] : ComplexAnalyticSpace :=
  Classical.choose (grothendieck_complex_analytification X)

/-- Canonical comparison morphism `ι_X : (X^{an}).toLocallyRingedSpace ⟶ X.toLocallyRingedSpace`
for a scheme `X` locally of finite type over `ℂ`. -/
@[megatheorem_corollary]
def analytifySchemeι (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] :
    (analytifyScheme X).toLocallyRingedSpace ⟶ X.toLocallyRingedSpace :=
  Classical.choose (Classical.choose_spec (grothendieck_complex_analytification X))

/-- `analytifyScheme X` and `analytifySchemeι X` form an analytic-space analytification of `X`. -/
@[megatheorem_corollary]
theorem isAnalyticSpaceAnalytification_analytifyScheme (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] :
    IsAnalyticSpaceAnalytification X (analytifyScheme X) (analytifySchemeι X) :=
  Classical.choose_spec (Classical.choose_spec (grothendieck_complex_analytification X))

/-- Functorial induced holomorphic morphism `f^{an} : analytifyScheme X ⟶ analytifyScheme Y`. -/
@[megatheorem_corollary]
def analytifySchemeMap {X Y : Scheme.{0}} [Scheme.Over X (Spec (.of ℂ))]
    [Scheme.Over Y (Spec (.of ℂ))]
    [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))]
    (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of ℂ))] :
    analytifyScheme X ⟶ analytifyScheme Y :=
  analytifyHom (isAnalyticSpaceAnalytification_analytifyScheme X).toIsUniversal
    (isAnalyticSpaceAnalytification_analytifyScheme Y).toIsUniversal f

/-- Definitional unfolding of `analytifySchemeMap`. -/
@[megatheorem_corollary]
theorem analytifySchemeMap_def {X Y : Scheme.{0}} [Scheme.Over X (Spec (.of ℂ))]
    [Scheme.Over Y (Spec (.of ℂ))]
    [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))]
    (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of ℂ))] :
    analytifySchemeMap f =
      analytifyHom (isAnalyticSpaceAnalytification_analytifyScheme X).toIsUniversal
        (isAnalyticSpaceAnalytification_analytifyScheme Y).toIsUniversal f := by
  rfl

/-- Compatibility of `analytifySchemeMap` with the comparison morphisms. -/
@[simp, megatheorem_corollary]
theorem analytifySchemeMap_comp_ι {X Y : Scheme.{0}} [Scheme.Over X (Spec (.of ℂ))]
    [Scheme.Over Y (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
    [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))]
    (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of ℂ))] :
    (analytifySchemeMap f).toLRSHom ≫ analytifySchemeι Y =
      analytifySchemeι X ≫ f.toLRSHom :=
  analytifyHom_comp_ι _ _ f

/-- `analytifySchemeMap` preserves identities. -/
@[simp, megatheorem_corollary]
theorem analytifySchemeMap_id (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] :
    analytifySchemeMap (𝟙 X) = 𝟙 (analytifyScheme X) :=
  analytifyHom_id _

/-- `analytifySchemeMap` preserves composition. -/
@[simp, megatheorem_corollary]
theorem analytifySchemeMap_comp {X Y Z : Scheme.{0}}
    [Scheme.Over X (Spec (.of ℂ))] [Scheme.Over Y (Spec (.of ℂ))]
    [Scheme.Over Z (Spec (.of ℂ))]
    [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
    [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))]
    [LocallyOfFiniteType (Z ↘ Spec (.of ℂ))]
    (f : X ⟶ Y) (g : Y ⟶ Z)
    [Scheme.Hom.IsOver f (Spec (.of ℂ))] [Scheme.Hom.IsOver g (Spec (.of ℂ))] :
    analytifySchemeMap (f ≫ g) = analytifySchemeMap f ≫ analytifySchemeMap g :=
  analytifyHom_comp _ _ _ f g

/-- `analytifySchemeMap` sends `ℂ`-scheme isomorphisms to isomorphisms of complex analytic
spaces. -/
@[megatheorem_corollary]
instance analytifySchemeMap_isIso {X Y : Scheme.{0}} [Scheme.Over X (Spec (.of ℂ))]
    [Scheme.Over Y (Spec (.of ℂ))]
    [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))]
    (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of ℂ))] [IsIso f] :
    IsIso (analytifySchemeMap f) :=
  analytifyHom_isIso (isAnalyticSpaceAnalytification_analytifyScheme X).toIsUniversal
    (isAnalyticSpaceAnalytification_analytifyScheme Y).toIsUniversal f

/-- The analytification `analytifySchemeMap f` of any proper morphism `f` between locally
finite-type `ℂ`-schemes is a proper continuous map. -/
@[megatheorem_corollary]
theorem isProperMap_analytifySchemeMap_of_isProper {X Y : Scheme.{0}}
    [Scheme.Over X (Spec (.of ℂ))] [Scheme.Over Y (Spec (.of ℂ))]
    [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
    [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))]
    (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of ℂ))] [IsProper f] :
    IsProperMap (analytifySchemeMap f).toLRSHom.base := by
  let hX := isAnalyticSpaceAnalytification_analytifyScheme X
  let hY := isAnalyticSpaceAnalytification_analytifyScheme Y
  let eX := hX.topHomeomorph.1
  let eY := hY.topHomeomorph.1
  have hBase : (analytifySchemeMap f).toLRSHom.base =
      eY.symm ∘ f.analytificationMap (K := ℂ) ∘ eX := by
    ext z
    dsimp only [Function.comp_apply]
    have hcomp := hX.analytifyHom_topHomeomorph hY f z
    change (analytifyHom hX.toIsUniversal hY.toIsUniversal f).toLRSHom.base z = _
    exact (eY.symm_apply_eq.mpr hcomp.symm).symm
  rw [hBase]
  exact eY.symm.isProperMap.comp
    ((isProperMap_analytificationMap_of_isProper f).comp eX.isProperMap)

/-- Oka coherence of the structure sheaf `𝒪_{ℂⁿ}` on `ℂⁿ`. -/
@[megatheorem_corollary]
theorem isOkaCoherent_ofManifold_fin (n : ℕ) :
    PaperLib.AlgebraicGeometry.LocallyRingedSpace.IsOkaCoherent
      (holomorphicLocallyRingedSpace (Fin n → ℂ) (Fin n → ℂ)) := by
  let X := Spec (.of (MvPolynomial (Fin n) ℂ))
  let hAn := isAnalyticSpaceAnalytification_analytifyScheme X
  let e : ofManifold (Fin n → ℂ) (Fin n → ℂ) ≅ analytifyScheme X :=
    uniqueIso (isUniversalAnalytification_specMvPolynomial n) hAn.toIsUniversal
  have hoka : PaperLib.AlgebraicGeometry.LocallyRingedSpace.IsOkaCoherent
      (analytifyScheme X).toLocallyRingedSpace := hAn.toIsComplexAnalytification.okaCoherent
  let eLRS : holomorphicLocallyRingedSpace (Fin n → ℂ) (Fin n → ℂ) ≅
      (analytifyScheme X).toLocallyRingedSpace :=
    { hom := e.hom.toLRSHom
      inv := e.inv.toLRSHom
      hom_inv_id := by
        change (e.hom ≫ e.inv).toLRSHom = 𝟙 _
        rw [e.hom_inv_id, id_toLRSHom]
      inv_hom_id := by
        change (e.inv ≫ e.hom).toLRSHom = 𝟙 _
        rw [e.inv_hom_id, id_toLRSHom] }
  exact LocallyRingedSpace.IsOkaCoherent.of_iso eLRS

/-- Oka coherence of the structure sheaf `𝒪_U` on any open subset `U ⊆ ℂⁿ`. -/
@[megatheorem_corollary]
theorem isOkaCoherent_holomorphic_opens {n : ℕ} (U : Opens (Fin n → ℂ)) :
    PaperLib.AlgebraicGeometry.LocallyRingedSpace.IsOkaCoherent
      (holomorphicLocallyRingedSpace (Fin n → ℂ) U) := by
  have hCn : PaperLib.AlgebraicGeometry.LocallyRingedSpace.IsOkaCoherent
      (holomorphicLocallyRingedSpace (Fin n → ℂ) (Fin n → ℂ)) :=
    isOkaCoherent_ofManifold_fin n
  have hRest : PaperLib.AlgebraicGeometry.LocallyRingedSpace.IsOkaCoherent
      ((holomorphicLocallyRingedSpace (Fin n → ℂ) (Fin n → ℂ)).restrict U.isOpenEmbedding) :=
    @LocallyRingedSpace.IsOkaCoherent.restrict _ _
      ((holomorphicLocallyRingedSpace (Fin n → ℂ) (Fin n → ℂ)).ofRestrict U.isOpenEmbedding) _ hCn
  exact @LocallyRingedSpace.IsOkaCoherent.of_iso _ _
    (ChartedSpace.restrictLocallyRingedSpaceIso U).symm hRest

/-- Oka coherence of the local model ambient space `openDomain U`. -/
@[megatheorem_corollary]
theorem isOkaCoherent_openDomain {n : ℕ} (U : Opens (Fin n → ℂ)) :
    PaperLib.AlgebraicGeometry.LocallyRingedSpace.IsOkaCoherent
      (LocalModelSpace.openDomain U).toLocallyRingedSpace := by
  have hU : PaperLib.AlgebraicGeometry.LocallyRingedSpace.IsOkaCoherent
      (holomorphicLocallyRingedSpace (Fin n → ℂ) U) := isOkaCoherent_holomorphic_opens U
  exact @LocallyRingedSpace.IsOkaCoherent.of_iso _ _ (LocalModelSpace.openDomainIso U) hU

end GrothendieckAnalytification

/-! ### 4. Grauert's Direct Image Theorem and Sharpness -/

section GrauertDirectImage

/-- Grauert's Direct Image Theorem: for any proper holomorphic map `f : X ⟶ Y` between Hausdorff
complex analytic spaces and any coherent `𝒪_X`-module `ℱ`, every higher direct image `R^q f_* ℱ`
is a coherent `𝒪_Y`-module.

Reference: H. Grauert (1960), *Ein Theorem der analytischen Garbentheorie und die Modulräume
komplexer Strukturen*, Publ. Math. IHÉS 5, 5–64, §2, Hauptsatz I; H. Grauert & R. Remmert (1984),
*Coherent Analytic Sheaves*, Grundlehren math. Wiss. 265, Ch. 10, §4. -/
megatheorem grauert_direct_image_coherence
    {X Y : ComplexAnalyticSpace} [T2Space X.carrier] [T2Space Y.carrier]
    (f : X ⟶ Y) (hf : IsProperMap f.toLRSHom.base)
    (ℱ : X.toLocallyRingedSpace.Modules)
    [PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent ℱ] (q : ℕ) :
    PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent
      ((f.toLRSHom.higherDirectImage q).obj ℱ)

/-- Unconditional isomorphism base case of Grauert's direct image theorem under standard Lean
axioms: an isomorphism of complex analytic spaces preserves coherence for every higher direct
image degree `q : ℕ`. -/
theorem isCoherent_higherDirectImage_of_isIso
    {X Y : ComplexAnalyticSpace} (f : X ⟶ Y) [IsIso f]
    (ℱ : X.toLocallyRingedSpace.Modules)
    [PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent ℱ] (q : ℕ) :
    PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent
      ((f.toLRSHom.higherDirectImage q).obj ℱ) := by
  have hfLRS : IsIso f.toLRSHom :=
    ⟨⟨(inv f).toLRSHom,
      by rw [← comp_toLRSHom, IsIso.hom_inv_id, id_toLRSHom],
      by rw [← comp_toLRSHom, IsIso.inv_hom_id, id_toLRSHom]⟩⟩
  cases q with
  | zero =>
    have hpush : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent
        (f.toLRSHom.pushforwardModule.obj ℱ) :=
      LocallyRingedSpace.Modules.IsCoherent.pushforward_of_isIso f.toLRSHom ℱ
    exact PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent.of_iso
      (f.toLRSHom.higherDirectImageZeroIso.app ℱ).symm
  | succ k =>
    have hzero : Limits.IsZero ((f.toLRSHom.higherDirectImage (k + 1)).obj ℱ) :=
      LocallyRingedSpace.Hom.isZero_higherDirectImage_of_isIso f.toLRSHom ℱ (Nat.succ_pos k)
    exact PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent.of_isZero hzero

/-- The constant holomorphic morphism `ℂ^{an} ⟶ Spec(ℂ)^{an}` sending the affine complex line
to the one-point complex analytic space. -/
def affineLineToPoint : ofManifold ℂ ℂ ⟶ specComplexAnalytic :=
  have : IsIso specComplexAnalytic.toSpecComplex := isIso_holomorphicToSpecComplex_zero
  ⟨(ofManifold ℂ ℂ).toSpecComplex ≫ inv specComplexAnalytic.toSpecComplex, by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩

/-- Unfolding characterization of `affineLineToPoint` via the universal property of
`specComplexAnalytic`. -/
theorem affineLineToPoint_def :
    affineLineToPoint =
      isAnalyticSpaceAnalytification_specComplex.toIsUniversal.lift
        (ofManifold ℂ ℂ).toSpecComplex
        (by
          have h : CommRingCat.ofHom (algebraMap ℂ ℂ) = 𝟙 (CommRingCat.of ℂ) :=
            CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl)
          change (ofManifold ℂ ℂ).toSpecComplex ≫
            (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ))).toLRSHom = _
          rw [h, Spec.map_id]
          exact Category.comp_id _) :=
  isAnalyticSpaceAnalytification_specComplex.toIsUniversal.hom_ext <| by
    rw [IsUniversalAnalytification.lift_comp_ι, affineLineToPoint.over_spec]

/-- Underlying continuous map of `affineLineToPoint` sends every `z : ℂ` to the unique point
`0 : Fin 0 → ℂ` of `specComplexAnalytic`. -/
@[simp]
theorem affineLineToPoint_base (z : ofManifold ℂ ℂ) :
    affineLineToPoint.toLRSHom.base z = (0 : Fin 0 → ℂ) :=
  Subsingleton.elim (α := Fin 0 → ℂ) _ _

/-- Sharpness witness (non-properness): the constant holomorphic map `ℂ^{an} → Spec(ℂ)^{an}`
is not a proper topological map. -/
theorem not_isProperMap_affineLine_to_point :
    ¬ IsProperMap affineLineToPoint.toLRSHom.base := by
  intro hprop
  have : Subsingleton specComplexAnalytic.carrier := inferInstanceAs (Subsingleton (Fin 0 → ℂ))
  have hcpt : IsCompact (Set.univ : Set specComplexAnalytic) :=
    @isCompact_univ _ _ Subsingleton.compactSpace
  have hcomp :
      IsCompact (affineLineToPoint.toLRSHom.base ⁻¹' (Set.univ : Set specComplexAnalytic)) :=
    hprop.isCompact_preimage hcpt
  rw [Set.preimage_univ] at hcomp
  have hcℂ : CompactSpace ℂ := isCompact_univ_iff.mp hcomp
  exact (not_compactSpace_iff.mpr (NormedSpace.noncompactSpace ℂ ℂ)) hcℂ

private def evalHolomorphicSection (p : Polynomial ℂ) :
    (holomorphicLocallyRingedSpace ℂ ℂ).presheaf.obj (op ⊤) :=
  (holomorphicSectionEquiv (E := ℂ) (M := ℂ) ⊤).symm
    ⟨fun z ↦ p.eval z.1,
      (p.differentiable.mdifferentiable).comp
        ((contMDiff_subtype_val (n := ⊤)).mdifferentiable (by simp))⟩

private theorem evalHolomorphicSection_apply (p : Polynomial ℂ) (z : (⊤ : Opens ℂ)) :
    (evalHolomorphicSection p) z = p.eval z.1 := by
  dsimp [evalHolomorphicSection]
  exact holomorphicSectionEquiv_symm_apply_coe (E := ℂ) (M := ℂ) ⊤ _ z

private theorem evalHolomorphicSection_injective :
    Function.Injective evalHolomorphicSection := by
  intro p q hpq
  apply Polynomial.funext
  intro z
  have hpt := congrArg (fun s : (holomorphicLocallyRingedSpace ℂ ℂ).presheaf.obj (op ⊤) ↦
    s ⟨z, Opens.mem_top z⟩) hpq
  rw [evalHolomorphicSection_apply, evalHolomorphicSection_apply] at hpt
  exact hpt

private theorem not_moduleFinite_holomorphicGlobalSections
    (hFin : @Module.Finite ℂ ((holomorphicLocallyRingedSpace ℂ ℂ).presheaf.obj (op ⊤)) _ _
      (Module.compHom _ (holomorphicConstSectionHom ℂ ℂ).hom)) : False := by
  let R₀ := (holomorphicLocallyRingedSpace ℂ ℂ).presheaf.obj (op ⊤)
  let modℂ : Module ℂ R₀ := Module.compHom R₀ (holomorphicConstSectionHom ℂ ℂ).hom
  let f : @LinearMap ℂ ℂ _ _ (RingHom.id ℂ) (Polynomial ℂ) R₀ _ _ _ modℂ :=
    { toFun := evalHolomorphicSection
      map_add' := fun p q ↦ by
        apply (holomorphicSectionEquiv (E := ℂ) (M := ℂ) ⊤).injective
        ext z
        rw [holomorphicSectionEquiv_apply_coe, holomorphicSectionEquiv_apply_coe]
        have h1 : (evalHolomorphicSection (p + q)) z = p.eval z.1 + q.eval z.1 := by
          rw [evalHolomorphicSection_apply, Polynomial.eval_add]
        have h2 : (evalHolomorphicSection p + evalHolomorphicSection q) z =
            p.eval z.1 + q.eval z.1 := by
          change (evalHolomorphicSection p) z + (evalHolomorphicSection q) z = _
          rw [evalHolomorphicSection_apply, evalHolomorphicSection_apply]
        exact h1.trans h2.symm
      map_smul' := fun c p ↦ by
        apply (holomorphicSectionEquiv (E := ℂ) (M := ℂ) ⊤).injective
        ext z
        rw [holomorphicSectionEquiv_apply_coe, holomorphicSectionEquiv_apply_coe]
        have h1 : (evalHolomorphicSection (c • p)) z = c * p.eval z.1 := by
          rw [evalHolomorphicSection_apply, Polynomial.eval_smul, smul_eq_mul]
        have h2 : (@HSMul.hSMul ℂ R₀ R₀ (@instHSMul ℂ R₀ modℂ.toSMul) c
            (evalHolomorphicSection p)) z = c * p.eval z.1 := by
          change ((holomorphicConstSectionHom ℂ ℂ).hom c * evalHolomorphicSection p) z = _
          change ((holomorphicConstSectionHom ℂ ℂ).hom c) z * (evalHolomorphicSection p) z = _
          rw [holomorphicConstSectionHom_apply, evalHolomorphicSection_apply]
        exact h1.trans h2.symm }
  have hNoeth : @_root_.IsNoetherian ℂ R₀ _ _ modℂ :=
    @isNoetherian_of_isNoetherianRing_of_finite ℂ R₀ _ _ modℂ _ hFin
  have hFinPoly : Module.Finite ℂ (Polynomial ℂ) :=
    @Module.Finite.of_injective ℂ ℂ (Polynomial ℂ) R₀ _ _ _ _ _ modℂ hNoeth
      (RingHom.id ℂ) (RingHom.id ℂ) _ _ f evalHolomorphicSection_injective
  have hFinNat : Finite ℕ := (Polynomial.basisMonomials ℂ).linearIndependent.finite
  exact not_finite ℕ

private theorem moduleFinite_compHom_of_surjective {R S E : Type*} [Ring R] [Ring S]
    [AddCommGroup E] [Module S E] (φ : R →+* S) (hφ : Function.Surjective φ)
    (hFin : Module.Finite S E) :
    @Module.Finite R E _ _ (Module.compHom E φ) := by
  let modR : Module R E := Module.compHom E φ
  refine (@Module.finite_def R E _ _ modR).mpr ?_
  obtain ⟨s, hs⟩ := (@Module.finite_def S E _ _ _).mp hFin
  refine ⟨s, eq_top_iff.mpr fun x _ ↦ ?_⟩
  have hx : x ∈ Submodule.span S (s : Set E) := hs.symm ▸ Submodule.mem_top
  refine @Submodule.span_induction S E _ _ _ (s : Set E)
    (p := fun y _ ↦ y ∈ @Submodule.span R E _ _ modR (s : Set E))
    (fun y hy ↦ @Submodule.subset_span R E _ _ modR (s : Set E) y hy)
    (@Submodule.zero_mem R E _ _ modR _)
    (fun _ _ _ _ ha hb ↦ @Submodule.add_mem R E _ _ modR _ _ _ ha hb)
    (fun a y _ hy ↦ ?_) x hx
  obtain ⟨r, rfl⟩ := hφ a
  change @HSMul.hSMul R E E (@instHSMul R E modR.toSMul) r y ∈
    @Submodule.span R E _ _ modR (s : Set E)
  exact @Submodule.smul_mem R E _ _ modR (@Submodule.span R E _ _ modR (s : Set E)) y r hy

private theorem moduleFinite_evTop_of_free_epi
    (Z : LocallyRingedSpace.{0}) [Subsingleton Z.carrier] (z₀ : Z.carrier)
    (I : Type) [Finite I] (N : Z.Modules)
    (ψ : SheafOfModules.free (R := Z.ringCatSheaf) I ⟶ N) [Epi ψ] :
    Module.Finite (Z.ringCatSheaf.obj.obj (op (⊤ : Opens Z.carrier)))
      ((SheafOfModules.forget Z.ringCatSheaf ⋙
        PresheafOfModules.evaluation _ (op (⊤ : Opens Z.carrier))).obj N) := by
  let R_Z := Z.ringCatSheaf.obj.obj (op (⊤ : Opens Z.carrier))
  let ev : SheafOfModules.{0} Z.ringCatSheaf ⥤ ModuleCat.{0} R_Z :=
    SheafOfModules.forget Z.ringCatSheaf ⋙
      PresheafOfModules.evaluation _ (op (⊤ : Opens Z.carrier))
  have hLocSurj := LocallyRingedSpace.isLocallySurjective_of_epi_modules ψ
  rw [TopCat.Presheaf.isLocallySurjective_iff] at hLocSurj
  have hSurjTop : Function.Surjective
      ((LocallyRingedSpace.moduleHomPresheaf ψ).app (op (⊤ : Opens Z.carrier))) := by
    intro s
    have hz₀ : z₀ ∈ (⊤ : Opens Z.carrier) := Opens.mem_top _
    obtain ⟨V, _, ⟨t, ht⟩, hzV⟩ := hLocSurj (⊤ : Opens Z.carrier) s z₀ hz₀
    have hVtop : V = ⊤ :=
      Opens.ext <| Set.eq_univ_iff_forall.mpr fun z ↦ Subsingleton.elim z z₀ ▸ hzV
    subst hVtop
    refine ⟨t, ?_⟩
    simpa [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict] using ht
  have : Fintype I := Fintype.ofFinite I
  have hFreeIso : SheafOfModules.free (R := Z.ringCatSheaf) I ≅
      ⨁ (fun _ : I ↦ SheafOfModules.unit Z.ringCatSheaf) :=
    IsColimit.coconePointUniqueUpToIso (SheafOfModules.isColimitFreeCofan I)
      (biproduct.isColimit _)
  have hEvBiprod : ev.obj (⨁ (fun _ : I ↦ SheafOfModules.unit Z.ringCatSheaf)) ≅
      ⨁ (fun _ : I ↦ ev.obj (SheafOfModules.unit Z.ringCatSheaf)) :=
    ev.mapBiproduct _
  have hEvPi : ⨁ (fun _ : I ↦ ev.obj (SheafOfModules.unit Z.ringCatSheaf)) ≅
      ModuleCat.of R_Z (I → R_Z) :=
    ModuleCat.biproductIsoPi _
  let eFree : ev.obj (SheafOfModules.free (R := Z.ringCatSheaf) I) ≅
      ModuleCat.of R_Z (I → R_Z) :=
    ev.mapIso hFreeIso ≪≫ hEvBiprod ≪≫ hEvPi
  have hFinFree : Module.Finite R_Z (ev.obj (SheafOfModules.free (R := Z.ringCatSheaf) I)) :=
    Module.Finite.equiv eFree.symm.toLinearEquiv
  exact Module.Finite.of_surjective (hM := hFinFree) (ev.map ψ).hom hSurjTop

/-- Sharpness witness (failure of Grauert coherence without properness): for the non-proper
map `ℂ^{an} → Spec(ℂ)^{an}`, the direct image `R^0 f_* 𝒪_{ℂ}` is not coherent. -/
theorem not_isCoherent_higherDirectImage_affineLine_to_point :
    ¬ PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent
      ((affineLineToPoint.toLRSHom.higherDirectImage 0).obj
        (SheafOfModules.unit (ofManifold ℂ ℂ).toLocallyRingedSpace.ringCatSheaf)) := by
  intro hCoh0
  let f := affineLineToPoint
  let X := (ofManifold ℂ ℂ).toLocallyRingedSpace
  let Y := specComplexAnalytic.toLocallyRingedSpace
  let M : Y.Modules := f.toLRSHom.pushforwardModule.obj (SheafOfModules.unit X.ringCatSheaf)
  have hCohM : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent M :=
    PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent.of_iso
      (f.toLRSHom.higherDirectImageZeroIso.app (SheafOfModules.unit X.ringCatSheaf))
  obtain ⟨σ, hσ⟩ := hCohM.toIsFiniteType.exists_localGeneratorsData
  have hCov : TopologicalSpace.IsOpenCover σ.X :=
    (Opens.coversTop_iff Y.carrier σ.X).mp σ.coversTop
  obtain ⟨i, hi0⟩ := hCov.exists_mem (0 : Fin 0 → ℂ)
  let U : Opens Y.carrier := σ.X i
  have hUtop : U = ⊤ :=
    Opens.ext <| Set.eq_univ_iff_forall.mpr fun z ↦
      Subsingleton.elim (α := Fin 0 → ℂ) z 0 ▸ hi0
  let G := σ.generators i
  have hFinI : Finite G.I := (hσ.isFiniteType i).finite
  let YU := Y.restrict U.isOpenEmbedding
  have hPresEpi := Functor.preservesEpimorphisms_of_adjunction
    (LocallyRingedSpace.Modules.overEquiv Y U).toAdjunction
  have hEpiOver : Epi ((LocallyRingedSpace.Modules.overEquiv Y U).functor.map G.π) :=
    @Functor.map_epi _ _ _ _ (LocallyRingedSpace.Modules.overEquiv Y U).functor hPresEpi
      _ _ G.π G.epi
  let φ : SheafOfModules.free (R := YU.ringCatSheaf) G.I ⟶
      M.restrict (Y.ofRestrict U.isOpenEmbedding) :=
    (LocallyRingedSpace.Modules.overEquivFunctorObjFreeIso Y U G.I).inv ≫
      (LocallyRingedSpace.Modules.overEquiv Y U).functor.map G.π ≫
      (LocallyRingedSpace.Modules.overFunctorEquiv Y U).hom.app M
  have hEpi1 : Epi ((LocallyRingedSpace.Modules.overEquivFunctorObjFreeIso Y U G.I).inv ≫
      (LocallyRingedSpace.Modules.overEquiv Y U).functor.map G.π) :=
    @epi_comp _ _ _ _ _ _ inferInstance _ hEpiOver
  have hIso3 : IsIso ((LocallyRingedSpace.Modules.overFunctorEquiv Y U).hom.app M) :=
    ⟨⟨(LocallyRingedSpace.Modules.overFunctorEquiv Y U).inv.app M,
      NatTrans.congr_app (LocallyRingedSpace.Modules.overFunctorEquiv Y U).hom_inv_id M,
      NatTrans.congr_app (LocallyRingedSpace.Modules.overFunctorEquiv Y U).inv_hom_id M⟩⟩
  have hEpi3 : Epi ((LocallyRingedSpace.Modules.overFunctorEquiv Y U).hom.app M) :=
    @IsIso.epi_of_iso _ _ _ _ _ hIso3
  have hEpiφ : Epi φ := @epi_comp _ _ _ _ _ _ hEpi1 _ hEpi3
  let R_U := YU.ringCatSheaf.obj.obj (op (⊤ : Opens YU.carrier))
  let ev : SheafOfModules.{0} YU.ringCatSheaf ⥤ ModuleCat.{0} R_U :=
    SheafOfModules.forget YU.ringCatSheaf ⋙
      PresheafOfModules.evaluation _ (op (⊤ : Opens YU.carrier))
  have hSubYU : Subsingleton YU.carrier :=
    ⟨fun a b ↦ Subtype.ext (Subsingleton.elim (α := Fin 0 → ℂ) a.1 b.1)⟩
  have hFinResM : Module.Finite R_U (ev.obj (M.restrict (Y.ofRestrict U.isOpenEmbedding))) :=
    @moduleFinite_evTop_of_free_epi YU hSubYU ⟨(0 : Fin 0 → ℂ), hi0⟩ G.I hFinI
      (M.restrict (Y.ofRestrict U.isOpenEmbedding)) φ hEpiφ
  have hRestrictTopIso : ∀ (V : Opens Y.carrier), V = ⊤ →
      IsIso (Y.ofRestrict V.isOpenEmbedding) := fun V hV ↦ by
    subst hV
    exact (inferInstance : IsIso (LocallyRingedSpace.restrictTopIso Y).hom)
  have heYU : IsIso (Y.ofRestrict U.isOpenEmbedding) := hRestrictTopIso U hUtop
  let j := Y.ofRestrict U.isOpenEmbedding
  let g : X ⟶ YU := f.toLRSHom ≫ inv j
  have hPushIso : (inv j).pushforwardModule ≅
      LocallyRingedSpace.Modules.restrictFunctor j :=
    (LocallyRingedSpace.Modules.pushforwardIsoRestrictFunctorInv (inv j)) ≪≫
      LocallyRingedSpace.Modules.restrictFunctorCongr (IsIso.inv_inv (f := j))
  let hPComp :=
    SheafOfModules.pushforwardComp (inv j).toRingCatSheafHom f.toLRSHom.toRingCatSheafHom
  have hSheafEq :
      (((inv j).toRingCatSheafHom ≫
        ((Opens.map (inv j).base).sheafPushforwardContinuous RingCat _ _).map
          f.toLRSHom.toRingCatSheafHom) :
        YU.ringCatSheaf ⟶
          ((Opens.map (inv j).base ⋙ Opens.map f.toLRSHom.base).sheafPushforwardContinuous
            RingCat _ _).obj X.ringCatSheaf) = g.toRingCatSheafHom := by
    simp only [LocallyRingedSpace.Hom.toRingCatSheafHom_def]
    ext : 3
    rfl
  have hPushComp : f.toLRSHom.pushforwardModule ⋙ (inv j).pushforwardModule ≅
      g.pushforwardModule := by
    rw [LocallyRingedSpace.Hom.pushforwardModule_def,
      LocallyRingedSpace.Hom.pushforwardModule_def,
      LocallyRingedSpace.Hom.pushforwardModule_def]
    exact hPComp ≪≫ SheafOfModules.pushforwardCongr hSheafEq
  let hMIso : M.restrict j ≅ g.pushforwardModule.obj (SheafOfModules.unit X.ringCatSheaf) :=
    (hPushIso.symm.app M) ≪≫ (hPushComp.app (SheafOfModules.unit X.ringCatSheaf))
  have hFinG : Module.Finite R_U
      (ev.obj (g.pushforwardModule.obj (SheafOfModules.unit X.ringCatSheaf))) :=
    Module.Finite.equiv (ev.mapIso hMIso).toLinearEquiv
  let eY : YU ≅ Y := asIso j
  have hSpecIso : IsIso specComplexAnalytic.toSpecComplex := isIso_holomorphicToSpecComplex_zero
  let eSpec : YU ≅ (Spec (.of ℂ)).toLocallyRingedSpace :=
    eY ≪≫ asIso specComplexAnalytic.toSpecComplex
  let eSpecTop : (Spec (.of ℂ)).presheaf.obj (op ⊤) ≅ YU.presheaf.obj (op ⊤) :=
    LocallyRingedSpace.Γ.mapIso eSpec.op
  let isoℂ_RU : CommRingCat.of ℂ ≅ YU.presheaf.obj (op ⊤) :=
    (Scheme.ΓSpecIso (.of ℂ)).symm ≪≫ eSpecTop
  let ringEquivℂ : ℂ ≃+* R_U := isoℂ_RU.commRingCatIsoToRingEquiv
  have hgSpec : g ≫ eSpec.hom = holomorphicToSpecComplex ℂ ℂ := by
    dsimp only [g, eSpec, eY]
    rw [Iso.trans_hom, asIso_hom, asIso_hom, Category.assoc f.toLRSHom,
      ← Category.assoc (inv j), IsIso.inv_hom_id, Category.id_comp]
    exact f.over_spec
  let R₀ := (holomorphicLocallyRingedSpace ℂ ℂ).presheaf.obj (op ⊤)
  have hCompHom : ∀ c : ℂ,
      ((g.c.app (op ⊤)).hom (ringEquivℂ c) : R₀) =
        (holomorphicConstSectionHom ℂ ℂ).hom c := by
    intro c
    have h1 : ringEquivℂ c = isoℂ_RU.hom.hom c :=
      DFunLike.congr_fun
        (CategoryTheory.Iso.commRingCatIsoToRingEquiv_toRingHom isoℂ_RU) c
    let s : (Spec (.of ℂ)).presheaf.obj (op ⊤) := (Scheme.ΓSpecIso (.of ℂ)).inv.hom c
    have hs : isoℂ_RU.hom.hom c = (eSpec.hom.c.app (op ⊤)).hom s := rfl
    have hcc : ((g.c.app (op ⊤)).hom ((eSpec.hom.c.app (op ⊤)).hom s) : R₀) =
        (((g ≫ eSpec.hom).c.app (op ⊤)).hom s : R₀) :=
      congrArg (fun (φ : (Spec (.of ℂ)).presheaf.obj (op ⊤) ⟶
          ((TopCat.Presheaf.pushforward CommRingCat (g ≫ eSpec.hom).base).obj
            X.presheaf).obj (op ⊤)) ↦ (φ.hom s : R₀))
        (LocallyRingedSpace.comp_c_app g eSpec.hom (op ⊤))
    let h5gen : ∀ (k₁ k₂ : X ⟶ (Spec (.of ℂ)).toLocallyRingedSpace), k₁ = k₂ →
        let x₁ : R₀ := (k₁.c.app (op ⊤)).hom s
        let x₂ : R₀ := (k₂.c.app (op ⊤)).hom s
        x₁ = x₂ := fun k₁ k₂ hk ↦ by
      subst hk
      rfl
    have h5 : (((g ≫ eSpec.hom).c.app (op ⊤)).hom s : R₀) =
        (((holomorphicToSpecComplex ℂ ℂ).c.app (op ⊤)).hom s : R₀) :=
      h5gen (g ≫ eSpec.hom) (holomorphicToSpecComplex ℂ ℂ) hgSpec
    have h6 : (((holomorphicToSpecComplex ℂ ℂ).c.app (op ⊤)).hom s : R₀) =
        (holomorphicConstSectionHom ℂ ℂ).hom c := by
      have h6a := congrArg (fun (φ : (Spec (.of ℂ)).presheaf.obj (op ⊤) ⟶ R₀) ↦ φ.hom s)
        (holomorphicToSpecComplex_c_app_top)
      have hinv : (Scheme.ΓSpecIso (.of ℂ)).hom.hom s = c :=
        congrArg (fun (φ : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ) ↦ φ.hom c)
          (Iso.inv_hom_id (Scheme.ΓSpecIso (.of ℂ)))
      exact h6a.trans (by
        change (holomorphicConstSectionHom ℂ ℂ).hom ((Scheme.ΓSpecIso (.of ℂ)).hom.hom s) = _
        rw [hinv])
    change ((g.c.app (op ⊤)).hom (ringEquivℂ c) : R₀) = _
    rw [h1, hs]
    exact hcc.trans (h5.trans h6)
  let φg : YU.ringCatSheaf ⟶
      ((Opens.map g.base).sheafPushforwardContinuous RingCat _ _).obj X.ringCatSheaf :=
    ⟨Functor.whiskerRight g.c (forget₂ CommRingCat RingCat.{0})⟩
  have hpush : g.pushforwardModule.obj (SheafOfModules.unit X.ringCatSheaf) =
      (SheafOfModules.pushforward φg).obj (SheafOfModules.unit X.ringCatSheaf) := by
    rw [LocallyRingedSpace.Hom.pushforwardModule_def,
      LocallyRingedSpace.Hom.toRingCatSheafHom_def]
    rfl
  let Eg := ev.obj ((SheafOfModules.pushforward φg).obj (SheafOfModules.unit X.ringCatSheaf))
  have hFinG' : Module.Finite R_U Eg :=
    Module.Finite.equiv (ev.mapIso (eqToIso hpush)).toLinearEquiv
  let modℂ_g : Module ℂ Eg := Module.compHom Eg ringEquivℂ.toRingHom
  have hFinℂ : @Module.Finite ℂ Eg _ _ modℂ_g :=
    moduleFinite_compHom_of_surjective ringEquivℂ.toRingHom ringEquivℂ.surjective hFinG'
  let modℂ_R₀ : Module ℂ R₀ := Module.compHom R₀ (holomorphicConstSectionHom ℂ ℂ).hom
  let eℂ : @LinearEquiv ℂ ℂ _ _ (RingHom.id ℂ) (RingHom.id ℂ) _ _ Eg R₀ _ _ modℂ_g modℂ_R₀ :=
    { toFun := fun x ↦ x
      invFun := fun x ↦ x
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c x ↦ by
        let x₀ : R₀ := x
        let a : R₀ := (g.c.app (op ⊤)).hom (ringEquivℂ c)
        let b : R₀ := (holomorphicConstSectionHom ℂ ℂ).hom c
        have hab : a = b := hCompHom c
        have hLHS : ((modℂ_g.smul c x : Eg) : R₀) = a * x₀ := rfl
        have hRHS : (modℂ_R₀.smul ((RingHom.id ℂ) c) x₀ : R₀) = b * x₀ := rfl
        exact hLHS.trans ((congrArg (· * x₀) hab).trans hRHS.symm) }
  have hFinR₀ : @Module.Finite ℂ R₀ _ _ modℂ_R₀ :=
    @Module.Finite.equiv ℂ Eg R₀ _ _ modℂ_g _ modℂ_R₀ hFinℂ eℂ
  exact not_moduleFinite_holomorphicGlobalSections hFinR₀

end GrauertDirectImage

end PaperLib.AlgebraicGeometry.ComplexAnalyticSpace
