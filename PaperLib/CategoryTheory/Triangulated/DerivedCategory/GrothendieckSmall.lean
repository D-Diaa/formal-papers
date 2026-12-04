module

public import PaperLib.CategoryTheory.Triangulated.DerivedCategory.ChainInjectiveModel
public import PaperLib.CategoryTheory.Triangulated.CompactGeneration
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Localization.LocallySmall
public import TauCeti.Algebra.Homology.DerivedCategory.KInjective

import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import TauCeti.Algebra.Homology.DerivedCategory.KProjective
import TauCeti.Algebra.Homology.Homotopy
import TauCeti.Algebra.Homology.ShortComplex.Colimit

/-!
# K-Injective Resolutions, Local Smallness, and Coproducts in $D(\mathcal{A})$

This module constructs unbounded $K$-injective resolutions for arbitrary Grothendieck abelian
categories via the unbounded injective model structure of
`PaperLib.CategoryTheory.Triangulated.DerivedCategory.ChainInjectiveModel`, deduces Hovey's
local $v$-smallness of the derived category $D(\mathcal{A})$ (`HasDerivedCategory.{v}`),
establishes arbitrary coproducts and coproducts of distinguished triangles in both $K(\mathcal{A})$
and $D(\mathcal{A})$, characterizes shifted $\mathrm{Hom}$ out of $R[0]$ in $D(\mathrm{Mod}_R)$
for any associative unital ring $R$, proves compactness of $R[0]$ in $D(\mathrm{Mod}_R)$, and
exhibits concrete `[Nontrivial]` positive and negative witnesses on $D(\mathrm{Mod}_{\mathbb{Z}})$.

## Main definitions

- `PaperLib.CategoryTheory.hasDerivedCategoryOfHasKInjectiveResolutions`,
  `PaperLib.ModuleCat.hasDerivedCategory`, and the scoped instance namespace
  `PaperLib.DerivedCategory.Small`: locally $v$-small `HasDerivedCategory.{v}` models of
  `DerivedCategory C` and `DerivedCategory (ModuleCat.{v} R)`.
- `PaperLib.CategoryTheory.Pretriangulated.coproductTriangle` (with `.ι`, `.cofan`, `.desc`,
  `.isColimitCofan`): categorical coproduct of a family of triangles in a category with `ℤ`-shift.
- `PaperLib.DerivedCategory.singleZeroProjectiveHomEquiv`,
  `PaperLib.DerivedCategory.homologyShiftIso`,
  `PaperLib.DerivedCategory.singleZeroProjectiveShiftHomEquiv`, and
  `PaperLib.DerivedCategory.singleRingShiftHomEquiv`: additive identifications of shifted
  morphisms out of $P[0]$ and $R[0]$ with degree-$n$ cohomology.

## Main results

- `PaperLib.CategoryTheory.IsGrothendieckAbelian.hasKInjectiveResolutions`,
  `PaperLib.CategoryTheory.IsGrothendieckAbelian.instHasKInjectiveResolutions`: existence of
  unbounded $K$-injective resolutions in every Grothendieck abelian category
  (`IsGrothendieckAbelian.{w} C`), with an automatic instance when `w = v` (including
  `ModuleCat.{v} R`).
- `PaperLib.DerivedCategory.locallySmall_of_hasKInjectiveResolutions`: Hovey local $v$-smallness
  of `DerivedCategory C` whenever `C` has unbounded $K$-injective resolutions.
- `PaperLib.CategoryTheory.Pretriangulated.coproductTriangle_distinguished`: preservation of
  distinguished triangles under arbitrary coproducts in any pretriangulated category.
- `PaperLib.HomotopyCategory.preservesColimitsOfShape_quotient`,
  `PaperLib.HomotopyCategory.hasCoproductsOfShape_of_hasCoproductsOfShape`,
  `PaperLib.HomotopyCategory.hasCoproducts`,
  `PaperLib.HomotopyCategory.coproductTriangle_distinguished`: coproducts and coproducts of
  distinguished triangles in `HomotopyCategory A (.up ℤ)`.
- `PaperLib.DerivedCategory.instIsLeftAdjointQh`,
  `PaperLib.DerivedCategory.instPreservesColimitsOfShapeDiscreteQOfKInjective`,
  `PaperLib.DerivedCategory.instHasCoproductsOfShapeOfKInjective`,
  `PaperLib.DerivedCategory.hasCoproducts`,
  `PaperLib.DerivedCategory.coproductTriangle_distinguished`,
  `PaperLib.DerivedCategory.instPreservesColimitsOfShapeDiscreteHomologyFunctor`: arbitrary
  coproducts (without assuming `AB4`), coproducts of distinguished triangles, and
  coproduct-commutation of homology in `DerivedCategory C`.
- `PaperLib.DerivedCategory.singleZeroProjectiveHom_bijective`,
  `PaperLib.DerivedCategory.isCompactObject_single_of_projective`,
  `PaperLib.DerivedCategory.projective_moduleCat_ring`,
  `PaperLib.DerivedCategory.isCompactObject_moduleCat_ring`,
  `PaperLib.DerivedCategory.isCompactObject_single_ring`: shifted-$\mathrm{Hom}$ identification and
  $v$-compactness of $P[0]$ and $R[0]$ for an arbitrary associative unital ring `R : Type v`.
- `PaperLib.DerivedCategory.not_isZero_single_int`,
  `PaperLib.DerivedCategory.isCompactObject_single_int`,
  `PaperLib.DerivedCategory.not_isCompactObject_coprod_single_int`: concrete `[Nontrivial]`
  positive and negative witnesses on `DerivedCategory (ModuleCat.{0} ℤ)`.

## References

- A. Neeman, *The Grothendieck duality theorem via Bousfield's techniques and Brown
  representability*, Journal of the American Mathematical Society (1996),
  `doi:10.1090/s0894-0347-96-00174-9`.
- A. Neeman, *Triangulated Categories*, Princeton University Press, 2001,
  `doi:10.1515/9781400837212`.
- M. Kashiwara and P. Schapira, *Categories and Sheaves*, Springer Berlin Heidelberg, 2006,
  `doi:10.1007/3-540-27950-4`.
- N. Spaltenstein, *Resolutions of unbounded complexes*, Compositio Mathematica **65** (1988),
  no. 2, 121–154.
- C. Serpé, *Resolution of unbounded complexes in Grothendieck categories*, Journal of Pure and
  Applied Algebra (2003), `doi:10.1016/s0022-4049(02)00075-0`.
- M. Hovey, *Model category structures on chain complexes of sheaves*, Transactions of the
  American Mathematical Society **353** (2001), no. 6, 2441–2457,
  `doi:10.1090/s0002-9947-01-02721-0`.
-/

public section

universe w' w v u

open CategoryTheory Category Limits ZeroObject Pretriangulated Preadditive Opposite

namespace PaperLib

/-! ### Unbounded $K$-injective resolutions for Grothendieck abelian categories -/

namespace CategoryTheory.IsGrothendieckAbelian

open _root_.CategoryTheory HomotopicalAlgebra
open scoped PaperLib.CochainComplex.modelCategoryInjective

/-- Every Grothendieck abelian category (`IsGrothendieckAbelian.{w} C`) admits unbounded
$K$-injective resolutions: every cochain complex `K : CochainComplex C ℤ` admits a
quasi-isomorphism into a $K$-injective complex via the CM5a factorization in the unbounded
injective model structure. -/
theorem hasKInjectiveResolutions {C : Type u} [Category.{v} C] [Abelian C]
    [IsGrothendieckAbelian.{w} C] : TauCeti.HasKInjectiveResolutions C where
  exists_quasiIso_isKInjective K := by
    let fac := MorphismProperty.factorizationData
      (trivialCofibrations (CochainComplex C ℤ))
      (fibrations (CochainComplex C ℤ)) (terminal.from K)
    have hqis : QuasiIso fac.i :=
      (CochainComplex.modelCategoryInjective.weakEquivalence_iff fac.i).1
        ((HomotopicalAlgebra.weakEquivalence_iff _).2 fac.hi.2)
    have hfib : IsFibrant fac.Z := by
      rw [HomotopicalAlgebra.isFibrant_iff, HomotopicalAlgebra.fibration_iff]
      simpa [terminal.hom_ext fac.p (terminal.from fac.Z)] using fac.hp
    exact ⟨fac.Z, fac.i, hqis,
      ((CochainComplex.modelCategoryInjective.isFibrant_iff fac.Z).1 hfib).2⟩

/-- Automatic `TauCeti.HasKInjectiveResolutions` instance for any Grothendieck abelian category
in the morphism universe `v`, including `ModuleCat.{v} R` via `ModuleCat.isGrothendieckAbelian`. -/
theorem instHasKInjectiveResolutions {C : Type u}
    [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{v} C] :
    TauCeti.HasKInjectiveResolutions C :=
  hasKInjectiveResolutions.{v}

end CategoryTheory.IsGrothendieckAbelian

/-! ### Hovey local $v$-smallness of `DerivedCategory C` -/

namespace DerivedCategory

open _root_.DerivedCategory

/-- If an abelian category `C` has unbounded $K$-injective resolutions, then `DerivedCategory C`
is locally `v`-small, since `TauCeti.kInjectiveReplacement C` embeds `DerivedCategory C` faithfully
into `HomotopyCategory C (.up ℤ)`. -/
theorem locallySmall_of_hasKInjectiveResolutions {C : Type u} [Category.{v} C] [Abelian C]
    [TauCeti.HasKInjectiveResolutions C] [HasDerivedCategory.{w} C] :
    LocallySmall.{v} (_root_.DerivedCategory C) :=
  locallySmall_of_faithful (TauCeti.kInjectiveReplacement C)

end DerivedCategory

namespace CategoryTheory

open _root_.CategoryTheory

/-- Hovey's theorem: if `C` is an abelian category with `TauCeti.HasKInjectiveResolutions C`,
then `DerivedCategory C` admits a `HasDerivedCategory.{v} C` localization with `v`-small
morphisms. -/
@[expose, instance_reducible]
noncomputable def hasDerivedCategoryOfHasKInjectiveResolutions {C : Type u} [Category.{v} C]
    [Abelian C] [TauCeti.HasKInjectiveResolutions C] : HasDerivedCategory.{v} C :=
  let := HasDerivedCategory.standard C
  have : LocallySmall.{v} (_root_.DerivedCategory C) :=
    DerivedCategory.locallySmall_of_hasKInjectiveResolutions
  MorphismProperty.hasLocalizationOfLocallySmall.{v}
    (HomologicalComplex.quasiIso C (.up ℤ)) _root_.DerivedCategory.Q

end CategoryTheory

namespace ModuleCat

open _root_.ModuleCat

/-- For any associative unital ring `R : Type v`, the derived category of `ModuleCat.{v} R`
admits a `HasDerivedCategory.{v}` model with `v`-small Hom-types. -/
@[expose, instance_reducible]
noncomputable def hasDerivedCategory (R : Type v) [Ring R] :
    HasDerivedCategory.{v} (_root_.ModuleCat.{v} R) :=
  let _ := CategoryTheory.IsGrothendieckAbelian.instHasKInjectiveResolutions
    (C := _root_.ModuleCat.{v} R)
  CategoryTheory.hasDerivedCategoryOfHasKInjectiveResolutions

end ModuleCat

scoped[PaperLib.DerivedCategory.Small] attribute [instance]
  CategoryTheory.IsGrothendieckAbelian.instHasKInjectiveResolutions
  CategoryTheory.hasDerivedCategoryOfHasKInjectiveResolutions ModuleCat.hasDerivedCategory

/-! ### Coproducts of triangles and coproducts in `HomotopyCategory` -/

namespace CategoryTheory.Pretriangulated

open _root_.CategoryTheory _root_.CategoryTheory.Pretriangulated

section CoproductTriangle

variable {D : Type u} [Category.{v} D] [HasShift D ℤ]
variable {J : Type*} (T : J → Triangle D)
  [HasCoproduct (fun j ↦ (T j).obj₁)] [HasCoproduct (fun j ↦ (T j).obj₂)]
  [HasCoproduct (fun j ↦ (T j).obj₃)] [HasCoproduct (fun j ↦ (T j).obj₁⟦(1 : ℤ)⟧)]

/-- The coproduct of a family of triangles in a category with `ℤ`-shift. -/
@[expose, simps!]
noncomputable def coproductTriangle : Triangle D :=
  Triangle.mk (Limits.Sigma.map (fun j ↦ (T j).mor₁))
    (Limits.Sigma.map (fun j ↦ (T j).mor₂))
    (Limits.Sigma.map (fun j ↦ (T j).mor₃) ≫
      sigmaComparison (shiftFunctor D (1 : ℤ)) (fun j ↦ (T j).obj₁))

/-- The canonical inclusion from the `j`-th triangle into `coproductTriangle T`. -/
@[expose, simps]
noncomputable def coproductTriangle.ι (j : J) : T j ⟶ coproductTriangle T where
  hom₁ := Sigma.ι (fun k ↦ (T k).obj₁) j
  hom₂ := Sigma.ι (fun k ↦ (T k).obj₂) j
  hom₃ := Sigma.ι (fun k ↦ (T k).obj₃) j
  comm₁ := by dsimp [coproductTriangle]; exact (Sigma.ι_map (fun k ↦ (T k).mor₁) j).symm
  comm₂ := by dsimp [coproductTriangle]; exact (Sigma.ι_map (fun k ↦ (T k).mor₂) j).symm
  comm₃ := by
    dsimp [coproductTriangle]
    rw [Sigma.ι_map_assoc, ι_comp_sigmaComparison]

/-- The cofan given by `coproductTriangle T` and the inclusions `coproductTriangle.ι T`. -/
@[expose, simp]
noncomputable def coproductTriangle.cofan : Cofan T :=
  Cofan.mk (coproductTriangle T) (coproductTriangle.ι T)

/-- A family of triangle morphisms `T j ⟶ T'` descends to `coproductTriangle T ⟶ T'`. -/
@[expose, simps]
noncomputable def coproductTriangle.desc {T' : Triangle D} (φ : ∀ j, T j ⟶ T') :
    coproductTriangle T ⟶ T' where
  hom₁ := Sigma.desc (fun j ↦ (φ j).hom₁)
  hom₂ := Sigma.desc (fun j ↦ (φ j).hom₂)
  hom₃ := Sigma.desc (fun j ↦ (φ j).hom₃)
  comm₁ := Sigma.hom_ext _ _ fun j ↦ by
    dsimp [coproductTriangle]
    rw [Sigma.ι_map_assoc, Sigma.ι_comp_desc, TriangleMorphism.comm₁, Sigma.ι_comp_desc_assoc]
  comm₂ := Sigma.hom_ext _ _ fun j ↦ by
    dsimp [coproductTriangle]
    rw [Sigma.ι_map_assoc, Sigma.ι_comp_desc, TriangleMorphism.comm₂, Sigma.ι_comp_desc_assoc]
  comm₃ := Sigma.hom_ext _ _ fun j ↦ by
    dsimp [coproductTriangle]
    simp only [assoc]
    rw [Sigma.ι_map_assoc, ι_comp_sigmaComparison_assoc, ← Functor.map_comp,
      Sigma.ι_comp_desc, TriangleMorphism.comm₃, Sigma.ι_comp_desc_assoc]

/-- Including the `j`-th triangle into `coproductTriangle T` and descending along `φ` recovers
`φ j`. -/
@[reassoc]
lemma coproductTriangle.ι_comp_desc {T' : Triangle D} (φ : ∀ j, T j ⟶ T') (j : J) :
    coproductTriangle.ι T j ≫ coproductTriangle.desc T φ = φ j := by
  ext1
  · exact Sigma.ι_comp_desc (fun k ↦ (φ k).hom₁) j
  · exact Sigma.ι_comp_desc (fun k ↦ (φ k).hom₂) j
  · exact Sigma.ι_comp_desc (fun k ↦ (φ k).hom₃) j

/-- The triangle `coproductTriangle T` satisfies the universal property of the categorical
coproduct of the triangles `T`. -/
@[expose]
noncomputable def coproductTriangle.isColimitCofan : IsColimit (coproductTriangle.cofan T) :=
  Cofan.IsColimit.mk _ (fun s ↦ coproductTriangle.desc T s.inj)
    (fun s j ↦ coproductTriangle.ι_comp_desc T s.inj j)
    (fun s m hm ↦ by
      ext1
      · refine Sigma.hom_ext _ _ fun j ↦ ?_
        exact (congrArg TriangleMorphism.hom₁ (hm j)).trans
          (Sigma.ι_comp_desc (fun k ↦ (s.inj k).hom₁) j).symm
      · refine Sigma.hom_ext _ _ fun j ↦ ?_
        exact (congrArg TriangleMorphism.hom₂ (hm j)).trans
          (Sigma.ι_comp_desc (fun k ↦ (s.inj k).hom₂) j).symm
      · refine Sigma.hom_ext _ _ fun j ↦ ?_
        exact (congrArg TriangleMorphism.hom₃ (hm j)).trans
          (Sigma.ι_comp_desc (fun k ↦ (s.inj k).hom₃) j).symm)

/-- If each triangle in a family satisfies `mor₃ ≫ mor₁⟦1⟧' = 0`, so does `coproductTriangle T`. -/
lemma coproductTriangle.zero₃₁ [HasZeroMorphisms D]
    (h : ∀ j, (T j).mor₃ ≫ (T j).mor₁⟦(1 : ℤ)⟧' = 0) :
    (coproductTriangle T).mor₃ ≫ (coproductTriangle T).mor₁⟦(1 : ℤ)⟧' = 0 := by
  have h' : ((Limits.Sigma.map fun j ↦ (T j).mor₃) ≫
      sigmaComparison (shiftFunctor D (1 : ℤ)) (fun j ↦ (T j).obj₁)) ≫
      (Limits.Sigma.map fun j ↦ (T j).mor₁)⟦(1 : ℤ)⟧' = 0 :=
    Sigma.hom_ext _ _ fun j ↦ by
      rw [assoc, Sigma.ι_map_assoc, ι_comp_sigmaComparison_assoc, ← Functor.map_comp,
        Sigma.ι_map, Functor.map_comp, ← assoc, h j, zero_comp, comp_zero]
  exact h'

end CoproductTriangle

section CoproductDistinguished

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- A coproduct of distinguished triangles in any pretriangulated category is distinguished. -/
theorem coproductTriangle_distinguished {J : Type*} (T : J → Triangle D)
    (hT : ∀ j, T j ∈ distTriang D)
    [HasCoproduct (fun j ↦ (T j).obj₁)] [HasCoproduct (fun j ↦ (T j).obj₂)]
    [HasCoproduct (fun j ↦ (T j).obj₃)] [HasCoproduct (fun j ↦ (T j).obj₁⟦(1 : ℤ)⟧)] :
    coproductTriangle T ∈ distTriang D := by
  suffices hmk : Triangle.mk (Limits.Sigma.map fun j ↦ (T j).mor₁)
      (Limits.Sigma.map fun j ↦ (T j).mor₂)
      ((Limits.Sigma.map fun j ↦ (T j).mor₃) ≫
        sigmaComparison (shiftFunctor D (1 : ℤ)) (fun j ↦ (T j).obj₁)) ∈ distTriang D from
    hmk
  have : PreservesColimitsOfShape (Discrete J) (shiftFunctor D (1 : ℤ)) := inferInstance
  let T₀ := Triangle.mk (Limits.Sigma.map fun j ↦ (T j).mor₁)
    (Limits.Sigma.map fun j ↦ (T j).mor₂)
    ((Limits.Sigma.map fun j ↦ (T j).mor₃) ≫
      sigmaComparison (shiftFunctor D (1 : ℤ)) (fun j ↦ (T j).obj₁))
  let f₁ := Limits.Sigma.map fun j ↦ (T j).mor₁
  obtain ⟨Z, f₂, f₃, hT'⟩ := distinguished_cocone_triangle f₁
  let T' := Triangle.mk f₁ f₂ f₃
  change T' ∈ distTriang D at hT'
  let φ : ∀ j, T j ⟶ T' := fun j ↦ completeDistinguishedTriangleMorphism _ _
    (hT j) hT' (Sigma.ι (fun k ↦ (T k).obj₁) j) (Sigma.ι (fun k ↦ (T k).obj₂) j)
    (by dsimp [T', f₁]; exact (Sigma.ι_map (fun k ↦ (T k).mor₁) j).symm)
  let φ' : T₀ ⟶ T' :=
    { hom₁ := Sigma.desc (fun j ↦ (φ j).hom₁)
      hom₂ := Sigma.desc (fun j ↦ (φ j).hom₂)
      hom₃ := Sigma.desc (fun j ↦ (φ j).hom₃)
      comm₁ := Sigma.hom_ext _ _ fun j ↦ by
        dsimp [T₀]
        rw [Sigma.ι_map_assoc, Sigma.ι_comp_desc, TriangleMorphism.comm₁, Sigma.ι_comp_desc_assoc]
      comm₂ := Sigma.hom_ext _ _ fun j ↦ by
        dsimp [T₀]
        rw [Sigma.ι_map_assoc, Sigma.ι_comp_desc, TriangleMorphism.comm₂, Sigma.ι_comp_desc_assoc]
      comm₃ := Sigma.hom_ext _ _ fun j ↦ by
        dsimp [T₀]
        rw [assoc, Sigma.ι_map_assoc, ι_comp_sigmaComparison_assoc, ← Functor.map_comp,
          Sigma.ι_comp_desc, TriangleMorphism.comm₃, Sigma.ι_comp_desc_assoc] }
  have h₁ : φ'.hom₁ = 𝟙 T₀.obj₁ := Sigma.hom_ext _ _ fun j ↦ by
    dsimp [φ', T₀]
    rw [Sigma.ι_comp_desc, comp_id]
    exact completeDistinguishedTriangleMorphism_hom₁ ..
  have h₂ : φ'.hom₂ = 𝟙 T₀.obj₂ := Sigma.hom_ext _ _ fun j ↦ by
    dsimp [φ', T₀]
    rw [Sigma.ι_comp_desc, comp_id]
    exact completeDistinguishedTriangleMorphism_hom₂ ..
  have : IsIso φ'.hom₁ := by rw [h₁]; infer_instance
  have : IsIso φ'.hom₂ := by rw [h₂]; infer_instance
  suffices IsIso φ'.hom₃ by
    have : IsIso φ' := Triangle.isIso_of_isIsos φ' inferInstance inferInstance inferInstance
    exact isomorphic_distinguished _ hT' _ (asIso φ')
  refine isIso_of_coyoneda_map_bijective φ'.hom₃ (fun A ↦ ⟨?_, ?_⟩)
  · suffices Epi φ'.hom₃ by
      intro a₁ a₂ ha
      simpa only [← cancel_epi φ'.hom₃] using ha
    rw [epi_iff_cancel_zero]
    intro A f hf
    have hf' : T'.mor₂ ≫ f = 0 := by
      rw [← id_comp T'.mor₂]
      dsimp only [T', T₀, Triangle.mk_obj₂] at h₂ ⊢
      rw [← h₂, assoc, ← φ'.comm₂_assoc, hf, comp_zero]
    obtain ⟨g, hg⟩ := T'.yoneda_exact₃ hT' f hf'
    have hg' : ∀ j, (T j).mor₃ ≫ ((Sigma.ι (fun k ↦ (T k).obj₁) j)⟦(1 : ℤ)⟧' ≫ g) = 0 :=
      fun j ↦ by
        have h1 : (Sigma.ι (fun k ↦ (T k).obj₁) j)⟦(1 : ℤ)⟧' = (φ j).hom₁⟦(1 : ℤ)⟧' := rfl
        rw [h1, (φ j).comm₃_assoc, ← hg]
        have h3 : (φ j).hom₃ = Sigma.ι (fun k ↦ (T k).obj₃) j ≫ φ'.hom₃ :=
          (Sigma.ι_comp_desc (fun k ↦ (φ k).hom₃) j).symm
        rw [h3, assoc, hf, comp_zero]
    have hg'' : ∀ j, ∃ α : (T j).obj₂⟦(1 : ℤ)⟧ ⟶ A,
        (Sigma.ι (fun k ↦ (T k).obj₁) j)⟦(1 : ℤ)⟧' ≫ g = (T j).mor₁⟦(1 : ℤ)⟧' ≫ α := fun j ↦ by
      obtain ⟨β, hβ⟩ := (T j).rotate.rotate.yoneda_exact₂
        (rot_of_distTriang _ (rot_of_distTriang _ (hT j))) _ (hg' j)
      let β' : (T j).obj₂⟦(1 : ℤ)⟧ ⟶ A := β
      change _ = (-((T j).mor₁⟦(1 : ℤ)⟧')) ≫ β' at hβ
      rw [Preadditive.neg_comp] at hβ
      exact ⟨-β', by rw [Preadditive.comp_neg, ← hβ]⟩
    let α : ∀ j, (T j).obj₂⟦(1 : ℤ)⟧ ⟶ A := fun j ↦ (hg'' j).choose
    have hα : ∀ j, (Sigma.ι (fun k ↦ (T k).obj₁) j)⟦(1 : ℤ)⟧' ≫ g =
        (T j).mor₁⟦(1 : ℤ)⟧' ≫ α j := fun j ↦ (hg'' j).choose_spec
    have : HasCoproduct (fun j ↦ (T j).obj₂⟦(1 : ℤ)⟧) :=
      ⟨_, isColimitCofanMkObjOfIsColimit (shiftFunctor D (1 : ℤ)) _ _
        (coproductIsCoproduct (fun j ↦ (T j).obj₂))⟩
    let α' : T₀.obj₂⟦(1 : ℤ)⟧ ⟶ A :=
      (PreservesCoproduct.iso (shiftFunctor D (1 : ℤ)) (fun j ↦ (T j).obj₂)).hom ≫ Sigma.desc α
    have hc1 := isColimitOfHasCoproductOfPreservesColimit (shiftFunctor D (1 : ℤ))
      (fun j ↦ (T j).obj₁)
    have hg''' : g = T'.mor₁⟦(1 : ℤ)⟧' ≫ α' := Cofan.IsColimit.hom_ext hc1 _ _ fun j ↦ by
      dsimp [T', f₁, T₀, α']
      rw [hα j, ← Functor.map_comp_assoc, Sigma.ι_map, Functor.map_comp_assoc]
      have hι : (shiftFunctor D (1 : ℤ)).map (Sigma.ι (fun k ↦ (T k).obj₂) j) ≫
          (PreservesCoproduct.iso (shiftFunctor D (1 : ℤ)) (fun k ↦ (T k).obj₂)).hom =
          Sigma.ι (fun k ↦ (T k).obj₂⟦(1 : ℤ)⟧) j :=
        IsColimit.comp_coconePointUniqueUpToIso_hom
          (isColimitOfHasCoproductOfPreservesColimit (shiftFunctor D (1 : ℤ))
            (fun k ↦ (T k).obj₂)) (colimit.isColimit _) ⟨j⟩
      rw [reassoc_of% hι, Sigma.ι_comp_desc]
    rw [hg, hg''', ← assoc, comp_distTriang_mor_zero₃₁ _ hT', zero_comp]
  · intro a
    have ha0 : f₁ ≫ (T₀.mor₂ ≫ a) = 0 := by
      rw [← assoc]
      have h12 : f₁ ≫ T₀.mor₂ = 0 := Sigma.hom_ext _ _ fun j ↦ by
        dsimp [f₁, T₀]
        rw [Sigma.ι_map_assoc, Sigma.ι_map, comp_distTriang_mor_zero₁₂_assoc _ (hT j),
          zero_comp, comp_zero]
      rw [h12, zero_comp]
    obtain ⟨a', ha'⟩ := T'.yoneda_exact₂ hT' (T₀.mor₂ ≫ a) ha0
    have ha'' := fun j ↦ (T j).yoneda_exact₃ (hT j)
      (Sigma.ι (fun k ↦ (T k).obj₃) j ≫ (a - φ'.hom₃ ≫ a')) (by
        have hφ2 := φ'.comm₂_assoc a'
        dsimp [T₀] at ha' hφ2 h₂ ⊢
        rw [← Sigma.ι_map_assoc (fun k ↦ (T k).mor₂) j, Preadditive.comp_sub,
          Preadditive.comp_sub, ha', hφ2, h₂, id_comp, sub_self])
    let b : ∀ j, (T j).obj₁⟦(1 : ℤ)⟧ ⟶ A := fun j ↦ (ha'' j).choose
    have hb : ∀ j, Sigma.ι (fun k ↦ (T k).obj₃) j ≫ (a - φ'.hom₃ ≫ a') = (T j).mor₃ ≫ b j :=
      fun j ↦ (ha'' j).choose_spec
    let b' : T₀.obj₁⟦(1 : ℤ)⟧ ⟶ A :=
      (PreservesCoproduct.iso (shiftFunctor D (1 : ℤ)) (fun j ↦ (T j).obj₁)).hom ≫ Sigma.desc b
    have hb' : a - φ'.hom₃ ≫ a' = T₀.mor₃ ≫ b' := Sigma.hom_ext _ _ fun j ↦ by
      dsimp [T₀, b']
      rw [hb j, assoc, Sigma.ι_map_assoc]
      have hι : (shiftFunctor D (1 : ℤ)).map (Sigma.ι (fun k ↦ (T k).obj₁) j) ≫
          (PreservesCoproduct.iso (shiftFunctor D (1 : ℤ)) (fun k ↦ (T k).obj₁)).hom =
          Sigma.ι (fun k ↦ (T k).obj₁⟦(1 : ℤ)⟧) j :=
        IsColimit.comp_coconePointUniqueUpToIso_hom
          (isColimitOfHasCoproductOfPreservesColimit (shiftFunctor D (1 : ℤ))
            (fun k ↦ (T k).obj₁)) (colimit.isColimit _) ⟨j⟩
      rw [ι_comp_sigmaComparison_assoc, reassoc_of% hι, Sigma.ι_comp_desc]
    refine ⟨a' + T'.mor₃ ≫ b', ?_⟩
    dsimp only
    rw [Preadditive.comp_add, ← φ'.comm₃_assoc, h₁, _root_.CategoryTheory.Functor.map_id,
      id_comp, ← hb', add_sub_cancel]

end CoproductDistinguished

end CategoryTheory.Pretriangulated

namespace HomotopyCategory

open _root_.HomotopyCategory

section Coproducts

variable {J : Type w'} {A : Type u} [Category.{v} A] [Preadditive A]

/-- The quotient functor `CochainComplex A ℤ ⥤ HomotopyCategory A (.up ℤ)` preserves coproducts
of shape `Discrete J` whenever `A` has `J`-indexed coproducts. -/
theorem preservesColimitsOfShape_quotient [HasCoproductsOfShape J A] :
    PreservesColimitsOfShape (Discrete J) (quotient A (.up ℤ)) :=
  _root_.HomotopyCategory.instPreservesColimitsOfShapeDiscreteQuotient

/-- `HomotopyCategory A (.up ℤ)` has `J`-indexed coproducts whenever `A` does. -/
theorem hasCoproductsOfShape_of_hasCoproductsOfShape [HasCoproductsOfShape J A] :
    HasCoproductsOfShape J (_root_.HomotopyCategory A (.up ℤ)) :=
  _root_.HomotopyCategory.instHasCoproductsOfShape

/-- `HomotopyCategory A (.up ℤ)` has all `Type w'`-indexed coproducts whenever `A` does. -/
theorem hasCoproducts [HasCoproducts.{w'} A] :
    HasCoproducts.{w'} (_root_.HomotopyCategory A (.up ℤ)) :=
  fun _ ↦ inferInstance

/-- A coproduct of distinguished triangles in `HomotopyCategory A (.up ℤ)` is distinguished. -/
theorem coproductTriangle_distinguished [HasZeroObject A] [HasBinaryBiproducts A]
    [HasCoproductsOfShape J A] (T : J → Triangle (_root_.HomotopyCategory A (.up ℤ)))
    (hT : ∀ j, T j ∈ distTriang (_root_.HomotopyCategory A (.up ℤ))) :
    CategoryTheory.Pretriangulated.coproductTriangle T ∈
      distTriang (_root_.HomotopyCategory A (.up ℤ)) :=
  CategoryTheory.Pretriangulated.coproductTriangle_distinguished T hT

end Coproducts

end HomotopyCategory

/-! ### Arbitrary coproducts and homology commutation in `DerivedCategory` -/

namespace DerivedCategory

open _root_.DerivedCategory

section Coproducts

open scoped PaperLib.DerivedCategory.Small

variable {C : Type u} [Category.{v} C] [Abelian C] [TauCeti.HasKInjectiveResolutions C]
  [HasDerivedCategory.{w} C]

/-- When `C` admits unbounded $K$-injective resolutions, `DerivedCategory.Qh` is left adjoint
(to `TauCeti.kInjectiveReplacement C`) and therefore preserves all colimits. -/
theorem instIsLeftAdjointQh : (Qh (C := C)).IsLeftAdjoint :=
  ⟨_, ⟨TauCeti.kInjectiveReplacementAdjunction C⟩⟩

scoped[PaperLib.DerivedCategory.Small] attribute [instance] instIsLeftAdjointQh

/-- When `C` admits unbounded $K$-injective resolutions and `J`-indexed coproducts (without
assuming `AB4`), `DerivedCategory.Q` preserves coproducts of shape `Discrete J`. -/
theorem instPreservesColimitsOfShapeDiscreteQOfKInjective {J : Type w'}
    [HasCoproductsOfShape J C] :
    PreservesColimitsOfShape (Discrete J) (Q (C := C)) :=
  preservesColimitsOfShape_of_natIso (quotientCompQhIso C)

scoped[PaperLib.DerivedCategory.Small] attribute [instance]
  instPreservesColimitsOfShapeDiscreteQOfKInjective

/-- When `C` admits unbounded $K$-injective resolutions and `J`-indexed coproducts (without
assuming `AB4`), `DerivedCategory C` admits `J`-indexed coproducts. -/
theorem instHasCoproductsOfShapeOfKInjective {J : Type w'}
    [HasCoproductsOfShape J C] :
    HasCoproductsOfShape J (_root_.DerivedCategory C) where
  has_colimit F := by
    let K : J → CochainComplex C ℤ := fun j ↦ Q.objPreimage (F.obj ⟨j⟩)
    have : HasColimitsOfShape (Discrete J) (CochainComplex C ℤ) := inferInstance
    have : PreservesColimitsOfShape (Discrete J) (Q (C := C)) := inferInstance
    have hK : HasColimit (Discrete.functor K ⋙ Q) :=
      HasColimit.mk ⟨_, isColimitOfPreserves Q (colimit.isColimit (Discrete.functor K))⟩
    exact hasColimit_of_iso (Discrete.natIso fun ⟨j⟩ ↦ (Q.objObjPreimageIso (F.obj ⟨j⟩)).symm :
      F ≅ Discrete.functor K ⋙ Q)

scoped[PaperLib.DerivedCategory.Small] attribute [instance] instHasCoproductsOfShapeOfKInjective

/-- When `C` admits unbounded $K$-injective resolutions and `Type w'`-indexed coproducts,
`DerivedCategory C` admits all `Type w'`-indexed coproducts. -/
theorem hasCoproducts [HasCoproducts.{w'} C] :
    HasCoproducts.{w'} (_root_.DerivedCategory C) :=
  fun _ ↦ inferInstance

/-- A coproduct of distinguished triangles in `DerivedCategory C` is distinguished whenever `C`
admits unbounded $K$-injective resolutions and `J`-indexed coproducts. -/
theorem coproductTriangle_distinguished {J : Type w'} [HasCoproductsOfShape J C]
    (T : J → Triangle (_root_.DerivedCategory C))
    (hT : ∀ j, T j ∈ distTriang (_root_.DerivedCategory C)) :
    CategoryTheory.Pretriangulated.coproductTriangle T ∈
      distTriang (_root_.DerivedCategory C) :=
  CategoryTheory.Pretriangulated.coproductTriangle_distinguished T hT

/-- When `C` admits unbounded $K$-injective resolutions and exact `J`-indexed coproducts,
`DerivedCategory.homologyFunctor C n` preserves `Discrete J`-colimits. -/
theorem instPreservesColimitsOfShapeDiscreteHomologyFunctor {J : Type w'}
    [HasCoproductsOfShape J C] [HasExactColimitsOfShape (Discrete J) C] (n : ℤ) :
    PreservesColimitsOfShape (Discrete J) (homologyFunctor C n) where
  preservesColimit {F} := by
    let K : Discrete J ⥤ CochainComplex C ℤ := Discrete.functor fun j ↦ Q.objPreimage (F.obj ⟨j⟩)
    let e : K ⋙ Q ≅ F := Discrete.natIso fun ⟨j⟩ ↦ Q.objObjPreimageIso (F.obj ⟨j⟩)
    suffices PreservesColimit (K ⋙ Q) (homologyFunctor C n) from
      preservesColimit_of_iso_diagram _ e
    refine preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves Q (colimit.isColimit K)) ?_
    have hH := isColimitOfPreserves
      (HomologicalComplex.homologyFunctor C (.up ℤ) n) (colimit.isColimit K)
    let α : (K ⋙ Q) ⋙ homologyFunctor C n ≅
        K ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n :=
      Functor.associator K Q _ ≪≫ Functor.isoWhiskerLeft K (homologyFunctorFactors C n)
    let cIso : (HomologicalComplex.homologyFunctor C (.up ℤ) n).mapCocone (colimit.cocone K) ≅
        (Cocone.precompose α.inv).obj
          ((homologyFunctor C n).mapCocone (Q.mapCocone (colimit.cocone K))) :=
      Cocone.ext ((homologyFunctorFactors C n).symm.app _) fun j ↦ by
        dsimp [α]
        rw [Category.comp_id]
        exact (homologyFunctorFactors C n).inv.naturality (colimit.ι K j)
    exact (IsColimit.precomposeInvEquiv α _).toFun (IsColimit.ofIsoColimit hH cIso)

scoped[PaperLib.DerivedCategory.Small] attribute [instance]
  instPreservesColimitsOfShapeDiscreteHomologyFunctor

end Coproducts

/-! ### Shifted-$\mathrm{Hom}$ identification and compactness of $P[0]$ and $R[0]$ -/

section ProjectiveCompact

open _root_.CochainComplex hiding singleFunctor
open HomComplex
open scoped PaperLib.DerivedCategory.Small

private lemma isZero_map_of_isKProjective {C : Type u} [Category.{v} C] [Abelian C]
    [HasDerivedCategory.{w} C] {K L : CochainComplex C ℤ} [K.IsKProjective] (χ : K ⟶ L) :
    Q.map χ = 0 ↔ Nonempty (Homotopy χ 0) := by
  have hQ : Q.map χ = (quotientCompQhIso C).inv.app K ≫
      Qh.map ((_root_.HomotopyCategory.quotient _ _).map χ) ≫ (quotientCompQhIso C).hom.app L :=
    (NatIso.naturality_1 _ χ).symm
  rw [hQ, IsIso.comp_left_eq_zero, IsIso.comp_right_eq_zero,
    ← _root_.HomotopyCategory.quotient_map_eq_zero_iff,
    ← (IsKProjective.Qh_map_bijective K _).1.eq_iff, Functor.map_zero]

/-- For any projective object `P : C` and any `X : DerivedCategory C`, applying
`DerivedCategory.homologyFunctor C 0` induces a bijection
`((singleFunctor C 0).obj P ⟶ X) → (P ⟶ (homologyFunctor C 0).obj X)`. -/
theorem singleZeroProjectiveHom_bijective {C : Type u} [Category.{v} C] [Abelian C]
    [HasDerivedCategory.{w} C] (P : C) [Projective P] (X : _root_.DerivedCategory C) :
    Function.Bijective (fun f : (_root_.DerivedCategory.singleFunctor C 0).obj P ⟶ X ↦
      (singleFunctorCompHomologyFunctorIso C 0).inv.app P ≫ (homologyFunctor C 0).map f) := by
  let L := Q.objPreimage X
  let eX : Q.obj L ≅ X := Q.objObjPreimageIso X
  let K := (_root_.CochainComplex.singleFunctor C 0).obj P
  have hProj : ∀ n : ℤ, Projective (K.X n) := fun n ↦ by
    by_cases hn : n = 0
    · subst hn
      exact Projective.of_iso
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 P).symm inferInstance
    · exact Projective.of_iso
        ((isZero_zero C).iso (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 P n hn))
        inferInstance
  have : K.IsKProjective := _root_.CochainComplex.isKProjective_of_projective K 0
  let eK : Q.obj K ≅ (_root_.DerivedCategory.singleFunctor C 0).obj P :=
    ((singleFunctorIsoCompQ C 0).app P).symm
  have hex : (ShortComplex.mk (L.toCycles (-1) 0) (L.homologyπ 0)
      (L.toCycles_comp_homologyπ (-1) 0)).Exact := by
    refine (ShortComplex.exact_iff_of_iso ?_).1
      (ShortComplex.exact_cokernel (L.toCycles (-1) 0))
    exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
      ((colimit.isColimit _).coconePointUniqueUpToIso
        (L.homologyIsCokernel (-1) (j := 0) (by simp))) (by simp) (by simp)
  have hcomp : ∀ χ : K ⟶ L,
      (singleFunctorCompHomologyFunctorIso C 0).inv.app P ≫
          (homologyFunctor C 0).map (eK.inv ≫ Q.map χ) ≫
          (homologyFunctorFactors C 0).hom.app L =
        (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 P).inv ≫
          HomologicalComplex.homologyMap χ 0 := fun χ ↦ by
    have hnat := homologyFunctorFactors_hom_naturality χ 0
    have h1 : (singleFunctorCompHomologyFunctorIso C 0).inv.app P ≫
        (homologyFunctor C 0).map eK.inv =
        (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 P).inv ≫
          (homologyFunctorFactors C 0).inv.app K := by
      simp [singleFunctorCompHomologyFunctorIso, eK, singleFunctorIsoCompQ]
      rfl
    rw [Functor.map_comp, Category.assoc, hnat, ← Category.assoc, h1, Category.assoc,
      Iso.inv_hom_id_app_assoc]
  constructor
  · intro f₁ f₂ hf
    suffices hker : ∀ f : (_root_.DerivedCategory.singleFunctor C 0).obj P ⟶ Q.obj L,
        (singleFunctorCompHomologyFunctorIso C 0).inv.app P ≫
          (homologyFunctor C 0).map f = 0 → f = 0 by
      have hf' : (singleFunctorCompHomologyFunctorIso C 0).inv.app P ≫
          (homologyFunctor C 0).map (f₁ - f₂) = 0 := by
        dsimp at hf
        rw [Functor.map_sub, Preadditive.comp_sub, hf, sub_self]
      have hdiff : (singleFunctorCompHomologyFunctorIso C 0).inv.app P ≫
          (homologyFunctor C 0).map ((f₁ - f₂) ≫ eX.inv) = 0 := by
        rw [Functor.map_comp, reassoc_of% hf', zero_comp]
      exact sub_eq_zero.1 ((cancel_mono eX.inv).1
        ((hker ((f₁ - f₂) ≫ eX.inv) hdiff).trans (zero_comp).symm))
    intro f hf0
    obtain ⟨χ, hχ⟩ := IsKProjective.Q_map_surjective K L (eK.hom ≫ f)
    have hf_eq : f = eK.inv ≫ Q.map χ := by rw [hχ]; simp
    have hH0 : (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 P).inv ≫
        HomologicalComplex.homologyMap χ 0 = 0 := by
      have hc := congrArg (· ≫ (homologyFunctorFactors C 0).hom.app L) hf0
      rw [hf_eq, assoc, hcomp χ, zero_comp] at hc
      exact hc
    have hcy : ((HomologicalComplex.singleObjCyclesSelfIso (.up ℤ) 0 P).inv ≫
        HomologicalComplex.cyclesMap χ 0) ≫ L.homologyπ 0 = 0 := by
      rw [assoc, ← HomologicalComplex.homologyπ_naturality,
        HomologicalComplex.singleObjCyclesSelfIso_inv_homologyπ_assoc, hH0]
    let g := hex.liftFromProjective
      ((HomologicalComplex.singleObjCyclesSelfIso (.up ℤ) 0 P).inv ≫
        HomologicalComplex.cyclesMap χ 0) hcy
    have hg : g ≫ L.d (-1) 0 =
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 P).inv ≫ χ.f 0 := by
      have hg1 := hex.liftFromProjective_comp _ hcy
      dsimp at hg1
      rw [← L.toCycles_i (-1) 0, ← assoc, hg1, assoc, HomologicalComplex.cyclesMap_i,
        HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles_assoc]
    have hnull : Nonempty (Homotopy χ 0) :=
      (nonempty_homotopy_zero_iff_of_single L (q := -1) (by omega) χ).2 ⟨g, hg⟩
    rw [hf_eq, (isZero_map_of_isKProjective χ).2 hnull, comp_zero]
  · intro ψ
    let ψH : P ⟶ L.homology 0 :=
      ψ ≫ ((homologyFunctor C 0).map eX.inv ≫ (homologyFunctorFactors C 0).hom.app L)
    let k : P ⟶ L.cycles 0 := Projective.factorThru ψH (L.homologyπ 0)
    have hk : k ≫ L.homologyπ 0 = ψH := Projective.factorThru_comp _ _
    let f₀ : P ⟶ L.X 0 := k ≫ L.iCycles 0
    have hf₀ : ∀ q : ℤ, (ComplexShape.up ℤ).Rel 0 q → f₀ ≫ L.d 0 q = 0 := fun q hq ↦ by
      rw [ComplexShape.up_Rel] at hq
      subst hq
      simp [f₀]
    let χ : K ⟶ L := HomologicalComplex.mkHomFromSingle f₀ hf₀
    refine ⟨eK.inv ≫ Q.map χ ≫ eX.hom, ?_⟩
    rw [← cancel_mono ((homologyFunctor C 0).map eX.inv ≫ (homologyFunctorFactors C 0).hom.app L),
      assoc, ← Functor.map_comp_assoc, assoc, assoc, eX.hom_inv_id, comp_id, hcomp χ]
    have hcy : (HomologicalComplex.singleObjCyclesSelfIso (.up ℤ) 0 P).inv ≫
        HomologicalComplex.cyclesMap χ 0 = k := by
      rw [← cancel_mono (L.iCycles 0), assoc, HomologicalComplex.cyclesMap_i,
        HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles_assoc]
      simp [χ, f₀]
    rw [← HomologicalComplex.singleObjCyclesSelfIso_inv_homologyπ_assoc,
      HomologicalComplex.homologyπ_naturality, ← assoc, hcy, hk]

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- For any projective object `P : C` and any `X : DerivedCategory C`, applying
`DerivedCategory.homologyFunctor C 0` gives an additive equivalence
`((singleFunctor C 0).obj P ⟶ X) ≃+ (P ⟶ (homologyFunctor C 0).obj X)`. -/
@[expose]
noncomputable def singleZeroProjectiveHomEquiv (P : C) [Projective P]
    (X : _root_.DerivedCategory C) :
    ((_root_.DerivedCategory.singleFunctor C 0).obj P ⟶ X) ≃+
      (P ⟶ (homologyFunctor C 0).obj X) :=
  AddEquiv.ofBijective
    ({ toFun := fun f ↦
        (singleFunctorCompHomologyFunctorIso C 0).inv.app P ≫ (homologyFunctor C 0).map f
       map_zero' := by simp
       map_add' := fun _ _ ↦ by simp } :
      ((_root_.DerivedCategory.singleFunctor C 0).obj P ⟶ X) →+
        (P ⟶ (homologyFunctor C 0).obj X))
    (singleZeroProjectiveHom_bijective P X)

/-- Applying `singleZeroProjectiveHomEquiv` evaluates
`(singleFunctorCompHomologyFunctorIso C 0).inv` followed by `(homologyFunctor C 0).map`. -/
@[simp]
lemma singleZeroProjectiveHomEquiv_apply (P : C) [Projective P] (X : _root_.DerivedCategory C)
    (f : (_root_.DerivedCategory.singleFunctor C 0).obj P ⟶ X) :
    singleZeroProjectiveHomEquiv P X f =
      (singleFunctorCompHomologyFunctorIso C 0).inv.app P ≫ (homologyFunctor C 0).map f := by
  simp [singleZeroProjectiveHomEquiv]

/-- Canonical isomorphism `(homologyFunctor C 0).obj (X⟦n⟧) ≅ (homologyFunctor C n).obj X`
obtained from the `ShiftSequence` structure on `DerivedCategory.homologyFunctor C 0`. -/
@[expose]
noncomputable def homologyShiftIso (n : ℤ) (X : _root_.DerivedCategory C) :
    (homologyFunctor C 0).obj (X⟦n⟧) ≅ (homologyFunctor C n).obj X :=
  ((homologyFunctor C 0).isoShift n).app X

/-- For any projective object `P : C`, `X : DerivedCategory C`, and `n : ℤ`, morphisms
`(singleFunctor C 0).obj P ⟶ X⟦n⟧` in `DerivedCategory C` identify additively with morphisms
`P ⟶ (homologyFunctor C n).obj X` in `C`. -/
@[expose]
noncomputable def singleZeroProjectiveShiftHomEquiv (P : C) [Projective P]
    (X : _root_.DerivedCategory C) (n : ℤ) :
    ((_root_.DerivedCategory.singleFunctor C 0).obj P ⟶ X⟦n⟧) ≃+
      (P ⟶ (homologyFunctor C n).obj X) :=
  (singleZeroProjectiveHomEquiv P (X⟦n⟧)).trans
    { toFun := fun g ↦ g ≫ (homologyShiftIso n X).hom
      invFun := fun h ↦ h ≫ (homologyShiftIso n X).inv
      left_inv := fun _ ↦ by simp only [assoc, Iso.hom_inv_id, comp_id]
      right_inv := fun _ ↦ by simp only [assoc, Iso.inv_hom_id, comp_id]
      map_add' := fun _ _ ↦ by simp only [Preadditive.add_comp] }

/-- Applying `singleZeroProjectiveShiftHomEquiv` composes `singleZeroProjectiveHomEquiv` with the
shift comparison isomorphism `homologyShiftIso`. -/
@[simp]
lemma singleZeroProjectiveShiftHomEquiv_apply (P : C) [Projective P]
    (X : _root_.DerivedCategory C) (n : ℤ)
    (f : (_root_.DerivedCategory.singleFunctor C 0).obj P ⟶ X⟦n⟧) :
    singleZeroProjectiveShiftHomEquiv P X n f =
      (singleFunctorCompHomologyFunctorIso C 0).inv.app P ≫ (homologyFunctor C 0).map f ≫
        (homologyShiftIso n X).hom := by
  simp only [singleZeroProjectiveShiftHomEquiv, AddEquiv.trans_apply, AddEquiv.coe_mk,
    Equiv.coe_fn_mk, singleZeroProjectiveHomEquiv_apply]
  exact Category.assoc _ _ _

/-- If `C` admits unbounded $K$-injective resolutions, `Type v`-coproducts, and `AB4OfSize.{v} C`,
then for any `v`-compact projective object `P : C`, `(singleFunctor C 0).obj P` is `v`-compact in
`DerivedCategory C`. -/
theorem isCompactObject_single_of_projective [TauCeti.HasKInjectiveResolutions C]
    [HasCoproducts.{v} C] [AB4OfSize.{v} C] {P : C} [Projective P] (hP : IsCompactObject.{v} P) :
    IsCompactObject.{v} ((_root_.DerivedCategory.singleFunctor C 0).obj P) := by
  rw [isCompactObject_iff_exists_finset_sum]
  intro I X f
  let eH : (homologyFunctor C 0).obj (∐ X) ≅ ∐ (fun i ↦ (homologyFunctor C 0).obj (X i)) :=
    PreservesCoproduct.iso (homologyFunctor C 0) X
  obtain ⟨F, h, hh⟩ := (isCompactObject_iff_exists_finset_sum P).1 hP I
    (fun i ↦ (homologyFunctor C 0).obj (X i))
    (singleZeroProjectiveHomEquiv P (∐ X) f ≫ eH.hom)
  let g : ∀ i, (_root_.DerivedCategory.singleFunctor C 0).obj P ⟶ X i :=
    fun i ↦ (singleZeroProjectiveHomEquiv P (X i)).symm (h i)
  refine ⟨F, g, (singleZeroProjectiveHomEquiv P (∐ X)).injective ?_⟩
  rw [← cancel_mono eH.hom, hh, map_sum]
  simp only [singleZeroProjectiveHomEquiv_apply, Preadditive.sum_comp, Functor.map_comp, assoc]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hι : (homologyFunctor C 0).map (Sigma.ι X i) ≫ eH.hom =
      Sigma.ι (fun j ↦ (homologyFunctor C 0).obj (X j)) i := by
    rw [← cancel_mono eH.inv, assoc, eH.hom_inv_id, comp_id, PreservesCoproduct.inv_hom]
    exact (ι_comp_sigmaComparison (homologyFunctor C 0) X i).symm
  rw [hι]
  have hgi := (singleZeroProjectiveHomEquiv P (X i)).apply_symm_apply (h i)
  rw [singleZeroProjectiveHomEquiv_apply] at hgi
  rw [reassoc_of% hgi]

end ProjectiveCompact

section ModuleCatCompact

open _root_.ModuleCat
open scoped PaperLib.DerivedCategory.Small

/-- For any associative unital ring `R : Type v`, `ModuleCat.of R R` is projective in
`ModuleCat.{v} R`. -/
theorem projective_moduleCat_ring (R : Type v) [Ring R] :
    Projective (_root_.ModuleCat.of R R) :=
  ⟨fun {E X} f e _ ↦
    let ⟨x, hx⟩ := (_root_.ModuleCat.epi_iff_surjective e).1 inferInstance (f.hom 1)
    ⟨_root_.ModuleCat.ofHom (LinearMap.toSpanSingleton R E x),
      _root_.ModuleCat.hom_ext (LinearMap.ext_ring (by simpa using hx))⟩⟩

/-- For any associative unital ring `R : Type v`, `ModuleCat.of R R` is `v`-compact in
`ModuleCat.{v} R`. -/
theorem isCompactObject_moduleCat_ring (R : Type v) [Ring R] :
    IsCompactObject.{v} (_root_.ModuleCat.of R R) := by
  rw [isCompactObject_iff_v]
  intro I
  let eqvObj (M : _root_.ModuleCat.{v} R) : (_root_.ModuleCat.of R R ⟶ M) ≃+ M :=
    _root_.ModuleCat.homAddEquiv.trans (LinearMap.ringLmapEquivSelf R ℤ M).toAddEquiv
  let e₀ : preadditiveCoyoneda.obj (op (_root_.ModuleCat.of R R)) ≅
      forget₂ (_root_.ModuleCat.{v} R) AddCommGrpCat.{v} :=
    NatIso.ofComponents (fun M ↦ (eqvObj M).toAddCommGrpIso) fun _ ↦ AddCommGrpCat.ext fun _ ↦ rfl
  exact preservesColimitsOfShape_of_natIso e₀.symm

/-- For any associative unital ring `R : Type v`, shifted morphisms out of `R[0]` in
`DerivedCategory (ModuleCat.{v} R)` identify additively with degree-`n` cohomology. -/
@[expose]
noncomputable def singleRingShiftHomEquiv (R : Type v) [Ring R]
    [HasDerivedCategory.{w} (_root_.ModuleCat.{v} R)]
    (X : _root_.DerivedCategory (_root_.ModuleCat.{v} R)) (n : ℤ) :
    ((_root_.DerivedCategory.singleFunctor (_root_.ModuleCat.{v} R) 0).obj
        (_root_.ModuleCat.of R R) ⟶ X⟦n⟧) ≃+
      ((homologyFunctor (_root_.ModuleCat.{v} R) n).obj X) :=
  have : Projective (_root_.ModuleCat.of R R) := projective_moduleCat_ring R
  (singleZeroProjectiveShiftHomEquiv (_root_.ModuleCat.of R R) X n).trans
    (_root_.ModuleCat.homAddEquiv.trans (LinearMap.ringLmapEquivSelf R ℤ _).toAddEquiv)

/-- Applying `singleRingShiftHomEquiv` evaluates the induced degree-`0` cohomology map on `1 : R`
after transporting along `homologyShiftIso`. -/
@[simp]
lemma singleRingShiftHomEquiv_apply (R : Type v) [Ring R]
    [HasDerivedCategory.{w} (_root_.ModuleCat.{v} R)]
    (X : _root_.DerivedCategory (_root_.ModuleCat.{v} R)) (n : ℤ)
    (f : (_root_.DerivedCategory.singleFunctor (_root_.ModuleCat.{v} R) 0).obj
      (_root_.ModuleCat.of R R) ⟶ X⟦n⟧) :
    singleRingShiftHomEquiv R X n f =
      (((singleFunctorCompHomologyFunctorIso (_root_.ModuleCat.{v} R) 0).inv.app
          (_root_.ModuleCat.of R R) ≫
        (homologyFunctor (_root_.ModuleCat.{v} R) 0).map f ≫
        (homologyShiftIso n X).hom).hom (1 : R)) := by
  have : Projective (_root_.ModuleCat.of R R) := projective_moduleCat_ring R
  simp [singleRingShiftHomEquiv, singleZeroProjectiveShiftHomEquiv_apply]
  rfl

/-- For any associative unital ring `R : Type v` (not necessarily commutative), `R[0]` is
`v`-compact in `DerivedCategory (ModuleCat.{v} R)`. -/
theorem isCompactObject_single_ring (R : Type v) [Ring R]
    [HasDerivedCategory.{w} (_root_.ModuleCat.{v} R)] :
    IsCompactObject.{v}
      ((_root_.DerivedCategory.singleFunctor (_root_.ModuleCat.{v} R) 0).obj
        (_root_.ModuleCat.of R R)) :=
  have : Projective (_root_.ModuleCat.of R R) := projective_moduleCat_ring R
  isCompactObject_single_of_projective (isCompactObject_moduleCat_ring R)

end ModuleCatCompact

/-! ### Concrete `[Nontrivial]` witnesses on `DerivedCategory (ModuleCat.{0} ℤ)` -/

section Witnesses

open scoped PaperLib.DerivedCategory.Small

/-- Positive non-zero witness: `ℤ[0]` is nonzero in `DerivedCategory (ModuleCat.{0} ℤ)`. -/
theorem not_isZero_single_int :
    ¬ IsZero ((singleFunctor (_root_.ModuleCat.{0} ℤ) 0).obj (_root_.ModuleCat.of ℤ ℤ)) :=
  fun hZ ↦ by
    have h0 : IsZero (_root_.ModuleCat.of ℤ ℤ) :=
      ((homologyFunctor (_root_.ModuleCat.{0} ℤ) 0).map_isZero hZ).of_iso
        ((singleFunctorCompHomologyFunctorIso (_root_.ModuleCat.{0} ℤ) 0).app
          (_root_.ModuleCat.of ℤ ℤ)).symm
    have hsub : Subsingleton ℤ := _root_.ModuleCat.isZero_iff_subsingleton.1 h0
    exact one_ne_zero (Subsingleton.elim (1 : ℤ) 0)

/-- Positive compactness witness: `ℤ[0]` is `0`-compact in `DerivedCategory (ModuleCat.{0} ℤ)`. -/
theorem isCompactObject_single_int :
    IsCompactObject.{0}
      ((singleFunctor (_root_.ModuleCat.{0} ℤ) 0).obj (_root_.ModuleCat.of ℤ ℤ)) :=
  isCompactObject_single_ring ℤ

/-- Negative compactness witness: `∐ (_ : ℕ), ℤ[0]` is nonzero and not `0`-compact in
`DerivedCategory (ModuleCat.{0} ℤ)`. -/
theorem not_isCompactObject_coprod_single_int :
    let Z0 := (singleFunctor (_root_.ModuleCat.{0} ℤ) 0).obj (_root_.ModuleCat.of ℤ ℤ)
    ¬ IsZero (∐ fun _ : ℕ ↦ Z0) ∧ ¬ IsCompactObject.{0} (∐ fun _ : ℕ ↦ Z0) := by
  intro Z0
  let W : _root_.DerivedCategory (_root_.ModuleCat.{0} ℤ) := ∐ fun _ : ℕ ↦ Z0
  refine ⟨fun hW0 ↦ ?_, fun hcomp ↦ ?_⟩
  · have hιπ : Sigma.ι (fun _ : ℕ ↦ Z0) 0 ≫ Sigma.desc (Pi.single 0 (𝟙 Z0)) = 𝟙 Z0 := by simp
    rw [hW0.eq_of_tgt (Sigma.ι (fun _ : ℕ ↦ Z0) 0) 0, zero_comp] at hιπ
    exact not_isZero_single_int ((IsZero.iff_id_eq_zero Z0).mpr hιπ.symm)
  · obtain ⟨F, g, hg⟩ := (isCompactObject_iff_exists_finset_sum W).mp hcomp ℕ (fun _ ↦ Z0) (𝟙 W)
    let m : ℕ := F.sup id + 1
    let πm : W ⟶ Z0 := Sigma.desc (Pi.single m (𝟙 Z0))
    have hm : m ∉ F := fun hmF ↦ Nat.lt_irrefl _
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Finset.le_sup (f := id) hmF))
    have hlhs : Sigma.ι (fun _ : ℕ ↦ Z0) m ≫ 𝟙 W ≫ πm = 𝟙 Z0 := by
      dsimp [πm]
      rw [id_comp, Sigma.ι_comp_desc, Pi.single_eq_same]
    have hrhs : Sigma.ι (fun _ : ℕ ↦ Z0) m ≫
        (∑ k ∈ F, g k ≫ Sigma.ι (fun _ : ℕ ↦ Z0) k) ≫ πm = 0 := by
      rw [Preadditive.sum_comp, Preadditive.comp_sum]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [assoc (g k), Sigma.ι_comp_desc,
        Pi.single_eq_of_ne (fun hkm : k = m ↦ hm (hkm ▸ hk)), comp_zero, comp_zero]
    rw [hg] at hlhs
    exact not_isZero_single_int ((IsZero.iff_id_eq_zero Z0).mpr (hlhs.symm.trans hrhs))

end Witnesses

end DerivedCategory

end PaperLib
