module

public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category

import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.CategoryTheory.Sites.Limits

/-!
# Limits and Descent for Algebraic Spaces

This module establishes the existence of fiber products and finite limits in the category
`TauCeti.AlgebraicGeometry.Spaces.AlgSpace` of algebraic spaces, limit preservation for both the
forgetful inclusion `AlgSpace.toPresheaf` and the Yoneda embedding `AlgSpace.ofScheme`, Zariski
sheaf descent on open covers of test schemes, fppf-cover injectivity, and monomorphism reflection:

1. **Pullbacks of algebraic spaces**: For morphisms `f₁ : F₁ ⟶ G` and `f₂ : F₂ ⟶ G` of algebraic
   spaces, the presheaf fiber product `pullback f₁.hom f₂.hom` is an fppf sheaf (because
   `sheafToPresheaf Scheme.fppfTopology (Type u)` preserves pullbacks), has representable diagonal
   (`RepresentableDiagonal.pullback`, constructed by pulling back first along the diagonal of `F₁`
   and then along the diagonal of `F₂`), and admits an étale atlas obtained from a scheme
   representing `(U₁ ×_G U₂)` via base-change and composition stability
   (`pullbackPresheafIsAlgebraicSpace`, `IsAlgebraicSpace.pullback`).
2. **Categorical limits and preservation**: The predicate `IsAlgebraicSpace` is closed under
   isomorphisms, pullbacks, and empty products (`Spec ℤ` is terminal), yielding `HasPullbacks`,
   `HasFiniteLimits`, and `HasFiniteWidePullbacks` on `AlgSpace.{u}`, together with limit
   preservation (`PreservesLimitsOfShape WalkingCospan` and `PreservesFiniteLimits`) for
   `AlgSpace.toPresheaf` and `AlgSpace.ofScheme`.
3. **Zariski descent, fppf-cover injectivity, and monomorphisms**: Using
   `Scheme.zariskiPrecoverage_le_fppfPrecoverage` and `Scheme.Hom.singleton_mem_fppfPrecoverage`,
   morphisms `ofScheme.obj T ⟶ F` glue uniquely from overlap-compatible families on any open
   cover of `T` (`AlgSpace.zariskiHomEquiv`, `AlgSpace.hom_ext_of_openCover`), precomposition with
   an fppf cover `T' ⟶ T` is injective (`AlgSpace.injective_comp_of_fppf`), and
   `AlgSpace.toPresheaf` reflects monomorphisms (`AlgSpace.isMono_of_mono_hom`).

## Main definitions

* `PaperLib.AlgebraicGeometry.Stack.instIsClosedUnderIsomorphismsIsAlgebraicSpace`,
  `PaperLib.AlgebraicGeometry.Stack.instIsClosedUnderLimitsOfShapeWalkingCospanIsAlgebraicSpace`,
  `PaperLib.AlgebraicGeometry.Stack.instIsClosedUnderLimitsOfShapeDiscretePEmptyIsAlgebraicSpace`:
  scoped closure instances for `IsAlgebraicSpace` under isomorphisms, pullbacks, and empty
  products.
* `PaperLib.AlgebraicGeometry.Stack.AlgSpace.instHasPullbacks`,
  `PaperLib.AlgebraicGeometry.Stack.AlgSpace.instHasFiniteLimits`,
  `PaperLib.AlgebraicGeometry.Stack.AlgSpace.instHasFiniteWidePullbacks`,
  `PaperLib.AlgebraicGeometry.Stack.AlgSpace.instPreservesPullbacksToPresheaf`,
  `PaperLib.AlgebraicGeometry.Stack.AlgSpace.instPreservesFiniteLimitsToPresheaf`,
  `PaperLib.AlgebraicGeometry.Stack.AlgSpace.instPreservesPullbacksOfScheme`,
  `PaperLib.AlgebraicGeometry.Stack.AlgSpace.instPreservesFiniteLimitsOfScheme`: scoped finite limit
  instances in `AlgSpace.{u}` and preservation instances for `toPresheaf` and `ofScheme`.
* `PaperLib.AlgebraicGeometry.Stack.AlgSpace.zariskiHomEquiv`: Zariski open-cover gluing equivalence
  for morphisms from a covered scheme into an algebraic space.

## Main results

* `PaperLib.AlgebraicGeometry.Stack.RepresentableDiagonal.pullback`,
  `PaperLib.AlgebraicGeometry.Stack.IsAlgebraicSpace.pullback`,
  `PaperLib.AlgebraicGeometry.Stack.pullbackPresheafIsAlgebraicSpace`: fiber products of
  algebraic spaces in `SchemePresheaf`.
* `PaperLib.AlgebraicGeometry.Stack.AlgSpace.hom_ext_of_openCover`,
  `PaperLib.AlgebraicGeometry.Stack.AlgSpace.zariskiHomEquiv_apply_coe`,
  `PaperLib.AlgebraicGeometry.Stack.AlgSpace.ofScheme_map_zariskiHomEquiv_symm`,
  `PaperLib.AlgebraicGeometry.Stack.AlgSpace.injective_comp_of_fppf`,
  `PaperLib.AlgebraicGeometry.Stack.AlgSpace.isMono_of_mono_hom`: Zariski gluing, fppf-cover
  injectivity, and monomorphism reflection for `AlgSpace.{u}`.

## Implementation notes

Closure and limit instances for the upstream `TauCeti.AlgebraicGeometry.Spaces` carriers are
declared as `scoped instance`s so downstream modules opt in via
`open scoped PaperLib.AlgebraicGeometry.Stack` and
`open scoped PaperLib.AlgebraicGeometry.Stack.AlgSpace`.

## References

* M. Artin, *Algebraization of formal moduli: II. Existence of modifications*, Ann. of Math. (2)
  **91** (1970), 88–135, `doi:10.2307/1970602`.
* M. Artin, *Versal deformations and algebraic stacks*, Invent. Math. **27** (1974), 165–189,
  `doi:10.1007/bf01390174`.
* D. Knutson, *Algebraic Spaces*, Lecture Notes in Math. **203**, Springer, Berlin, 1971,
  `doi:10.1007/bfb0059750`.
* G. Laumon and L. Moret-Bailly, *Champs algébriques*, Ergeb. Math. Grenzgeb. (3) **39**,
  Springer, Berlin, 2000, `doi:10.1007/978-3-540-24899-6`.
* M. Olsson, *Algebraic Spaces and Stacks*, Colloq. Publ. **62**, Amer. Math. Soc., Providence, RI,
  2016, `doi:10.1090/coll/062`.
* The Stacks Project Authors, *Stacks Project*, Section 65.7 (`tag:02X0`, including `02X2`, `02X3`,
  `02X5`, `02X6`).

## Tags

algebraic space, fiber product, finite limits, Zariski descent, fppf sheaf
-/

public section

open CategoryTheory Limits Opposite

namespace PaperLib.AlgebraicGeometry.Stack

open _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

universe u

/-! ### 1. Pullbacks of Algebraic Spaces -/

private lemma isSheaf_fppf_pullback {F₁ F₂ G : SchemePresheaf.{u}}
    (hF₁ : Presheaf.IsSheaf Scheme.fppfTopology F₁)
    (hF₂ : Presheaf.IsSheaf Scheme.fppfTopology F₂)
    (hG : Presheaf.IsSheaf Scheme.fppfTopology G)
    (f₁ : F₁ ⟶ G) (f₂ : F₂ ⟶ G) :
    Presheaf.IsSheaf Scheme.fppfTopology (Limits.pullback f₁ f₂) := by
  let F₁' : Sheaf Scheme.fppfTopology (Type u) := ⟨F₁, hF₁⟩
  let F₂' : Sheaf Scheme.fppfTopology (Type u) := ⟨F₂, hF₂⟩
  let G' : Sheaf Scheme.fppfTopology (Type u) := ⟨G, hG⟩
  let f₁' : F₁' ⟶ G' := ⟨f₁⟩
  let f₂' : F₂' ⟶ G' := ⟨f₂⟩
  let e : (sheafToPresheaf Scheme.fppfTopology (Type u)).obj (Limits.pullback f₁' f₂') ≅
      Limits.pullback f₁ f₂ :=
    PreservesPullback.iso (sheafToPresheaf Scheme.fppfTopology (Type u)) f₁' f₂'
  exact (Presheaf.isSheaf_of_iso_iff e).1 (Limits.pullback f₁' f₂').property

/-- The fiber product of two presheaves on schemes with representable diagonal has representable
diagonal. -/
theorem RepresentableDiagonal.pullback {F₁ F₂ G : SchemePresheaf.{u}}
    (hF₁ : RepresentableDiagonal F₁) (hF₂ : RepresentableDiagonal F₂)
    (f₁ : F₁ ⟶ G) (f₂ : F₂ ⟶ G) :
    RepresentableDiagonal (Limits.pullback f₁ f₂) := by
  rw [representableDiagonal_iff]
  intro U g V h
  let hg₁ := hF₁.relativelyRepresentable (g ≫ Limits.pullback.fst f₁ f₂)
  let W₁ : Scheme.{u} := hg₁.pullback (h ≫ Limits.pullback.fst f₁ f₂)
  let p₁ : W₁ ⟶ U := hg₁.fst' (h ≫ Limits.pullback.fst f₁ f₂)
  let p₂ : W₁ ⟶ V := hg₁.snd (h ≫ Limits.pullback.fst f₁ f₂)
  have sq₁ : IsPullback (yoneda.map p₁) (yoneda.map p₂)
      (g ≫ Limits.pullback.fst f₁ f₂) (h ≫ Limits.pullback.fst f₁ f₂) :=
    hg₁.isPullback' _
  let k₁ : yoneda.obj W₁ ⟶ F₂ := yoneda.map p₁ ≫ g ≫ Limits.pullback.snd f₁ f₂
  let k₂ : yoneda.obj W₁ ⟶ F₂ := yoneda.map p₂ ≫ h ≫ Limits.pullback.snd f₁ f₂
  have hdiag₂ : yoneda.relativelyRepresentable (diag F₂) :=
    representableDiagonal_iff_diag.1 hF₂
  let W : Scheme.{u} := hdiag₂.pullback (prod.lift k₁ k₂)
  let q : W ⟶ W₁ := hdiag₂.snd (prod.lift k₁ k₂)
  let d : yoneda.obj W ⟶ F₂ := hdiag₂.fst (prod.lift k₁ k₂)
  have sq₂ : IsPullback d (yoneda.map q) (diag F₂) (prod.lift k₁ k₂) :=
    hdiag₂.isPullback _
  have hd₁ : d = yoneda.map (q ≫ p₁) ≫ g ≫ Limits.pullback.snd f₁ f₂ := by
    have hfst := congrArg (· ≫ prod.fst) sq₂.w
    simpa [d, q, k₁, Functor.map_comp, Category.assoc] using hfst
  have hd₂ : d = yoneda.map (q ≫ p₂) ≫ h ≫ Limits.pullback.snd f₁ f₂ := by
    have hsnd := congrArg (· ≫ prod.snd) sq₂.w
    simpa [d, q, k₂, Functor.map_comp, Category.assoc] using hsnd
  have hcomm : yoneda.map (q ≫ p₁) ≫ g = yoneda.map (q ≫ p₂) ≫ h := by
    apply Limits.pullback.hom_ext
    · simpa [Functor.map_comp, Category.assoc] using yoneda.map q ≫= sq₁.w
    · exact hd₁.symm.trans hd₂
  refine ⟨W, q ≫ p₂, yoneda.map (q ≫ p₁), IsPullback.mk ⟨hcomm⟩ ⟨?_⟩⟩
  refine PullbackCone.IsLimit.mk _ (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm₁ hm₂ ↦ ?_)
  · have hs₁ : s.fst ≫ (g ≫ Limits.pullback.fst f₁ f₂) =
        s.snd ≫ (h ≫ Limits.pullback.fst f₁ f₂) := by
      simpa [Category.assoc] using s.condition =≫ Limits.pullback.fst f₁ f₂
    let ℓ₁ : s.pt ⟶ yoneda.obj W₁ := sq₁.lift s.fst s.snd hs₁
    have hℓ₁_fst : ℓ₁ ≫ yoneda.map p₁ = s.fst := sq₁.lift_fst _ _ _
    have hℓ₁_snd : ℓ₁ ≫ yoneda.map p₂ = s.snd := sq₁.lift_snd _ _ _
    have hk : ℓ₁ ≫ k₁ = ℓ₁ ≫ k₂ := by
      calc ℓ₁ ≫ k₁ = (ℓ₁ ≫ yoneda.map p₁) ≫ g ≫ Limits.pullback.snd f₁ f₂ := by
            simp [k₁, Category.assoc]
        _ = s.fst ≫ g ≫ Limits.pullback.snd f₁ f₂ := by rw [hℓ₁_fst]
        _ = s.snd ≫ h ≫ Limits.pullback.snd f₁ f₂ := by
            simpa [Category.assoc] using s.condition =≫ Limits.pullback.snd f₁ f₂
        _ = (ℓ₁ ≫ yoneda.map p₂) ≫ h ≫ Limits.pullback.snd f₁ f₂ := by rw [hℓ₁_snd]
        _ = ℓ₁ ≫ k₂ := by simp [k₂, Category.assoc]
    have hdiag : (ℓ₁ ≫ k₁) ≫ diag F₂ = ℓ₁ ≫ prod.lift k₁ k₂ := by
      apply prod.hom_ext
      · simp
      · simp [hk]
    exact sq₂.lift (ℓ₁ ≫ k₁) ℓ₁ hdiag
  · dsimp
    rw [Functor.map_comp, ← Category.assoc, sq₂.lift_snd, sq₁.lift_fst]
  · dsimp
    rw [Functor.map_comp, ← Category.assoc, sq₂.lift_snd, sq₁.lift_snd]
  · dsimp at hm₁ hm₂ ⊢
    have hs₁ : s.fst ≫ (g ≫ Limits.pullback.fst f₁ f₂) =
        s.snd ≫ (h ≫ Limits.pullback.fst f₁ f₂) := by
      simpa [Category.assoc] using s.condition =≫ Limits.pullback.fst f₁ f₂
    let ℓ₁ : s.pt ⟶ yoneda.obj W₁ := sq₁.lift s.fst s.snd hs₁
    have hℓ₁_fst : ℓ₁ ≫ yoneda.map p₁ = s.fst := sq₁.lift_fst _ _ _
    have hmq : m ≫ yoneda.map q = ℓ₁ := by
      apply sq₁.hom_ext
      · rw [Category.assoc, ← Functor.map_comp, hm₁, sq₁.lift_fst]
      · rw [Category.assoc, ← Functor.map_comp, hm₂, sq₁.lift_snd]
    apply sq₂.hom_ext
    · calc m ≫ d = m ≫ yoneda.map (q ≫ p₁) ≫ g ≫ Limits.pullback.snd f₁ f₂ := by rw [hd₁]
        _ = s.fst ≫ g ≫ Limits.pullback.snd f₁ f₂ := by rw [← Category.assoc, hm₁]
        _ = (ℓ₁ ≫ yoneda.map p₁) ≫ g ≫ Limits.pullback.snd f₁ f₂ := by rw [hℓ₁_fst]
        _ = ℓ₁ ≫ k₁ := by simp [k₁, Category.assoc]
        _ = sq₂.lift (ℓ₁ ≫ k₁) ℓ₁ _ ≫ d := by rw [sq₂.lift_fst]
    · rw [sq₂.lift_snd, hmq]

private lemma relative_pullback_atlas (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderComposition]
    {F₁ F₂ G : SchemePresheaf.{u}} {U₁ U₂ : Scheme.{u}}
    {f₁ : F₁ ⟶ G} {f₂ : F₂ ⟶ G}
    {a₁ : yoneda.obj U₁ ⟶ F₁} {a₂ : yoneda.obj U₂ ⟶ F₂}
    (ha₁ : P.presheaf a₁) (ha₂ : P.presheaf a₂)
    (hG : RepresentableDiagonal G) :
    let h₁ := hG.relativelyRepresentable (a₁ ≫ f₁)
    let W := h₁.pullback (a₂ ≫ f₂)
    let w₁ := h₁.fst' (a₂ ≫ f₂)
    let w₂ := h₁.snd (a₂ ≫ f₂)
    have sqW : IsPullback (yoneda.map w₁) (yoneda.map w₂) (a₁ ≫ f₁) (a₂ ≫ f₂) :=
      h₁.isPullback' _
    P.presheaf (Limits.pullback.lift (yoneda.map w₁ ≫ a₁) (yoneda.map w₂ ≫ a₂)
      (by simpa [Category.assoc] using sqW.w) :
      yoneda.obj W ⟶ Limits.pullback f₁ f₂) := by
  intro h₁ W w₁ w₂ sqW
  have hbase : (P.presheaf).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange P
  have hcomp_inst : (P.presheaf).IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition P
  let φ : yoneda.obj W ⟶ Limits.pullback (a₁ ≫ f₁) f₂ :=
    Limits.pullback.lift (yoneda.map w₁) (yoneda.map w₂ ≫ a₂)
      (by simpa [Category.assoc] using sqW.w)
  let ψ : Limits.pullback (a₁ ≫ f₁) f₂ ⟶ Limits.pullback f₁ f₂ :=
    Limits.pullback.lift (Limits.pullback.fst (a₁ ≫ f₁) f₂ ≫ a₁)
      (Limits.pullback.snd (a₁ ≫ f₁) f₂)
      (by simp [Limits.pullback.condition])
  have hfac : φ ≫ ψ = Limits.pullback.lift (yoneda.map w₁ ≫ a₁) (yoneda.map w₂ ≫ a₂)
      (by simpa [Category.assoc] using sqW.w) := by
    apply Limits.pullback.hom_ext <;> simp [φ, ψ]
  have sqφ_top : IsPullback (yoneda.map w₂) (φ ≫ Limits.pullback.fst (a₁ ≫ f₁) f₂)
      (a₂ ≫ f₂) (a₁ ≫ f₁) := by
    simpa [φ] using sqW.flip
  have sqφ : IsPullback (yoneda.map w₂) φ a₂ (Limits.pullback.snd (a₁ ≫ f₁) f₂) :=
    IsPullback.of_bot (h₂₁ := Limits.pullback.snd (a₁ ≫ f₁) f₂) (v₁₂ := a₂)
      sqφ_top (by simp [φ]) (IsPullback.of_hasPullback (a₁ ≫ f₁) f₂).flip
  have sqψ_top : IsPullback (Limits.pullback.fst (a₁ ≫ f₁) f₂)
      (ψ ≫ Limits.pullback.snd f₁ f₂) (a₁ ≫ f₁) f₂ := by
    simpa [ψ] using IsPullback.of_hasPullback (a₁ ≫ f₁) f₂
  have sqψ : IsPullback (Limits.pullback.fst (a₁ ≫ f₁) f₂) ψ
      a₁ (Limits.pullback.fst f₁ f₂) :=
    IsPullback.of_bot (h₂₁ := Limits.pullback.fst f₁ f₂) (v₁₂ := a₁)
      sqψ_top (by simp [ψ]) (IsPullback.of_hasPullback f₁ f₂)
  rw [← hfac]
  exact MorphismProperty.comp_mem _ _ _
    (MorphismProperty.of_isPullback sqφ ha₂)
    (MorphismProperty.of_isPullback sqψ ha₁)

/-- The fiber product `pullback f₁ f₂` of two morphisms of algebraic spaces in `SchemePresheaf`
is an algebraic space. -/
theorem IsAlgebraicSpace.pullback {F₁ F₂ G : SchemePresheaf.{u}}
    (hF₁ : IsAlgebraicSpace F₁) (hF₂ : IsAlgebraicSpace F₂) (hG : IsAlgebraicSpace G)
    (f₁ : F₁ ⟶ G) (f₂ : F₂ ⟶ G) :
    IsAlgebraicSpace (Limits.pullback f₁ f₂) where
  isSheaf := isSheaf_fppf_pullback hF₁.isSheaf hF₂.isSheaf hG.isSheaf f₁ f₂
  representableDiagonal :=
    RepresentableDiagonal.pullback hF₁.representableDiagonal hF₂.representableDiagonal f₁ f₂
  exists_etaleAtlas := by
    obtain ⟨U₁, a₁, ha₁⟩ := hF₁.exists_etaleAtlas
    obtain ⟨U₂, a₂, ha₂⟩ := hF₂.exists_etaleAtlas
    let h₁ := hG.representableDiagonal.relativelyRepresentable (a₁ ≫ f₁)
    let W := h₁.pullback (a₂ ≫ f₂)
    let w₁ := h₁.fst' (a₂ ≫ f₂)
    let w₂ := h₁.snd (a₂ ≫ f₂)
    have sqW : IsPullback (yoneda.map w₁) (yoneda.map w₂) (a₁ ≫ f₁) (a₂ ≫ f₂) :=
      h₁.isPullback' _
    have het : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    have hsurj : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    exact ⟨W, Limits.pullback.lift (yoneda.map w₁ ≫ a₁) (yoneda.map w₂ ≫ a₂)
      (by simpa [Category.assoc] using sqW.w),
      ⟨relative_pullback_atlas @Etale.{u} ha₁.etale ha₂.etale hG.representableDiagonal,
       relative_pullback_atlas @Surjective.{u} ha₁.surjective ha₂.surjective
         hG.representableDiagonal⟩⟩

/-- For morphisms `f₁ : F₁ ⟶ G` and `f₂ : F₂ ⟶ G` in `AlgSpace.{u}`, the presheaf fiber product
`pullback f₁.hom f₂.hom` is an algebraic space. -/
theorem pullbackPresheafIsAlgebraicSpace {F₁ F₂ G : AlgSpace.{u}} (f₁ : F₁ ⟶ G) (f₂ : F₂ ⟶ G) :
    IsAlgebraicSpace (Limits.pullback f₁.hom f₂.hom) :=
  IsAlgebraicSpace.pullback F₁.property F₂.property G.property f₁.hom f₂.hom

/-! ### 2. Categorical Limits and Preservation in `AlgSpace` -/

/-- Scoped closure of `IsAlgebraicSpace` under presheaf isomorphisms. -/
scoped instance instIsClosedUnderIsomorphismsIsAlgebraicSpace :
    ObjectProperty.IsClosedUnderIsomorphisms
      (IsAlgebraicSpace : ObjectProperty SchemePresheaf.{u}) where
  of_iso e hF := IsAlgebraicSpace.of_iso e hF

/-- Scoped closure of `IsAlgebraicSpace` under pullbacks (`WalkingCospan`-shaped limits). -/
noncomputable scoped instance instIsClosedUnderLimitsOfShapeWalkingCospanIsAlgebraicSpace :
    ObjectProperty.IsClosedUnderLimitsOfShape
      (IsAlgebraicSpace : ObjectProperty SchemePresheaf.{u}) WalkingCospan := by
  refine ObjectProperty.IsClosedUnderLimitsOfShape.mk' ?_
  rintro _ ⟨F, hF⟩
  let e : limit F ≅ Limits.pullback (F.map WalkingCospan.Hom.inl)
      (F.map WalkingCospan.Hom.inr) :=
    HasLimit.isoOfNatIso (cospanIsoMk (Iso.refl _) (Iso.refl _) (Iso.refl _))
  exact IsAlgebraicSpace.of_iso e.symm
    (IsAlgebraicSpace.pullback (hF .left) (hF .right) (hF .one) _ _)

/-- Scoped closure of `IsAlgebraicSpace` under terminal objects (`Discrete PEmpty` limits). -/
noncomputable scoped instance instIsClosedUnderLimitsOfShapeDiscretePEmptyIsAlgebraicSpace :
    ObjectProperty.IsClosedUnderLimitsOfShape
      (IsAlgebraicSpace : ObjectProperty SchemePresheaf.{u}) (Discrete.{0} PEmpty) := by
  refine ObjectProperty.IsClosedUnderLimitsOfShape.mk' ?_
  rintro _ ⟨F, _⟩
  have hterm : IsTerminal (limit F) :=
    IsTerminal.ofUniqueHom
      (fun X ↦ limit.lift F ⟨X, ⟨fun j ↦ j.as.elim, fun j ↦ j.as.elim⟩⟩)
      (fun X m ↦ limit.hom_ext fun j ↦ j.as.elim)
  have hyoneda : IsTerminal (yoneda.obj (Spec (.of (ULift.{u} ℤ)))) :=
    specULiftZIsTerminal.isTerminalObj yoneda _
  exact IsAlgebraicSpace.of_iso (hyoneda.uniqueUpToIso hterm) (IsAlgebraicSpace.yoneda_obj _)

namespace AlgSpace

open Spaces.AlgSpace

/-- Scoped `HasPullbacks` instance on `AlgSpace.{u}`. -/
noncomputable scoped instance instHasPullbacks : HasPullbacks AlgSpace.{u} :=
  Limits.hasLimitsOfShape_of_closedUnderLimits WalkingCospan
    (IsAlgebraicSpace : ObjectProperty SchemePresheaf.{u})

/-- Scoped `HasFiniteLimits` instance on `AlgSpace.{u}`. -/
noncomputable scoped instance instHasFiniteLimits : HasFiniteLimits AlgSpace.{u} :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks

/-- Scoped `HasFiniteWidePullbacks` instance on `AlgSpace.{u}`. -/
noncomputable scoped instance instHasFiniteWidePullbacks : HasFiniteWidePullbacks AlgSpace.{u} :=
  inferInstance

/-- Scoped pullback preservation instance for `AlgSpace.toPresheaf.{u}`. -/
noncomputable scoped instance instPreservesPullbacksToPresheaf :
    PreservesLimitsOfShape WalkingCospan AlgSpace.toPresheaf.{u} :=
  inferInstance

/-- Scoped finite-limit preservation instance for `AlgSpace.toPresheaf.{u}`. -/
noncomputable scoped instance instPreservesFiniteLimitsToPresheaf :
    PreservesFiniteLimits AlgSpace.toPresheaf.{u} :=
  preservesFiniteLimits_of_preservesTerminal_and_pullbacks AlgSpace.toPresheaf.{u}

/-- Scoped pullback preservation instance for `AlgSpace.ofScheme.{u}`. -/
noncomputable scoped instance instPreservesPullbacksOfScheme :
    PreservesLimitsOfShape WalkingCospan AlgSpace.ofScheme.{u} := by
  have : PreservesLimitsOfSize.{0, 0} (yoneda : Scheme.{u} ⥤ SchemePresheaf.{u}) :=
    yonedaFunctor_preservesLimits
  have : PreservesLimitsOfShape WalkingCospan (AlgSpace.ofScheme.{u} ⋙ AlgSpace.toPresheaf.{u}) :=
    preservesLimitsOfShape_of_natIso AlgSpace.ofSchemeCompToPresheafIso.symm
  exact preservesLimitsOfShape_of_reflects_of_preserves
    (F := AlgSpace.ofScheme.{u}) (G := AlgSpace.toPresheaf.{u})

/-- Scoped finite-limit preservation instance for `AlgSpace.ofScheme.{u}`. -/
noncomputable scoped instance instPreservesFiniteLimitsOfScheme :
    PreservesFiniteLimits AlgSpace.ofScheme.{u} := by
  have : PreservesLimitsOfSize.{0, 0} (yoneda : Scheme.{u} ⥤ SchemePresheaf.{u}) :=
    yonedaFunctor_preservesLimits
  have : PreservesFiniteLimits (AlgSpace.ofScheme.{u} ⋙ AlgSpace.toPresheaf.{u}) :=
    preservesFiniteLimits_of_natIso AlgSpace.ofSchemeCompToPresheafIso.symm
  exact preservesFiniteLimits_of_reflects_of_preserves
    AlgSpace.ofScheme.{u} AlgSpace.toPresheaf.{u}

/-! ### 3. Zariski Sheaf Descent, fppf-Cover Injectivity, and Monomorphisms -/

/-- Morphisms from `ofScheme.obj T` to an algebraic space `F` are determined locally on any open
cover of `T`. -/
theorem hom_ext_of_openCover {T : Scheme.{u}} (𝒰 : T.OpenCover) {F : AlgSpace.{u}}
    {g₁ g₂ : ofScheme.obj T ⟶ F}
    (h : ∀ i : 𝒰.I₀, ofScheme.map (𝒰.f i) ≫ g₁ = ofScheme.map (𝒰.f i) ≫ g₂) :
    g₁ = g₂ := by
  have hsep : Presieve.IsSeparatedFor F.obj (Presieve.ofArrows 𝒰.X 𝒰.f) :=
    (((isSheaf_iff_isSheaf_of_type Scheme.fppfTopology F.obj).mp
      F.property.isSheaf).isSheafFor_of_mem_precoverage
      (Scheme.zariskiPrecoverage_le_fppfPrecoverage T 𝒰.mem₀)).isSeparatedFor
  apply (homFromSchemeEquiv T F).injective
  refine hsep.ext fun Y f ⟨i⟩ ↦ ?_
  simpa only [← homFromSchemeEquiv_precomp] using congrArg (homFromSchemeEquiv (𝒰.X i) F) (h i)

/-- Morphisms from an embedded scheme `ofScheme.obj T` to an algebraic space `F` glue uniquely
from overlap-compatible families on any open cover `𝒰` of `T`. -/
noncomputable def zariskiHomEquiv (T : Scheme.{u}) (𝒰 : T.OpenCover) (F : AlgSpace.{u}) :
    (ofScheme.obj T ⟶ F) ≃
      { s : ∀ i : 𝒰.I₀, ofScheme.obj (𝒰.X i) ⟶ F //
        ∀ i j : 𝒰.I₀,
          ofScheme.map (pullback.fst (𝒰.f i) (𝒰.f j)) ≫ s i =
          ofScheme.map (pullback.snd (𝒰.f i) (𝒰.f j)) ≫ s j } := by
  have hsh : Presieve.IsSheafFor F.obj (Presieve.ofArrows 𝒰.X 𝒰.f) :=
    ((isSheaf_iff_isSheaf_of_type Scheme.fppfTopology F.obj).mp
      F.property.isSheaf).isSheafFor_of_mem_precoverage
      (Scheme.zariskiPrecoverage_le_fppfPrecoverage T 𝒰.mem₀)
  rw [Presieve.isSheafFor_arrows_iff_pullbacks] at hsh
  let glue :
      (s : { s : ∀ i : 𝒰.I₀, ofScheme.obj (𝒰.X i) ⟶ F //
        ∀ i j : 𝒰.I₀,
          ofScheme.map (pullback.fst (𝒰.f i) (𝒰.f j)) ≫ s i =
          ofScheme.map (pullback.snd (𝒰.f i) (𝒰.f j)) ≫ s j }) →
      { g : ofScheme.obj T ⟶ F // ∀ i : 𝒰.I₀, ofScheme.map (𝒰.f i) ≫ g = s.1 i } :=
    fun s ↦ by
      let x : (i : 𝒰.I₀) → F.obj.obj (op (𝒰.X i)) :=
        fun i ↦ homFromSchemeEquiv (𝒰.X i) F (s.1 i)
      have hx : Presieve.Arrows.PullbackCompatible F.obj 𝒰.f x := fun i j ↦ by
        dsimp [x]
        rw [← homFromSchemeEquiv_precomp, ← homFromSchemeEquiv_precomp, s.2 i j]
      refine ⟨(homFromSchemeEquiv T F).symm (hsh x hx).choose, fun i ↦ ?_⟩
      apply (homFromSchemeEquiv (𝒰.X i) F).injective
      rw [homFromSchemeEquiv_precomp, (homFromSchemeEquiv T F).apply_symm_apply]
      exact (hsh x hx).choose_spec.1 i
  exact
    { toFun := fun g ↦ ⟨fun i ↦ ofScheme.map (𝒰.f i) ≫ g, fun i j ↦ by
        simp only [← Category.assoc, ← Functor.map_comp, pullback.condition]⟩
      invFun := fun s ↦ (glue s).1
      left_inv := fun g ↦ hom_ext_of_openCover 𝒰 fun i ↦ (glue _).2 i
      right_inv := fun s ↦ Subtype.ext <| funext fun i ↦ (glue s).2 i }

/-- Forward evaluation of `AlgSpace.zariskiHomEquiv` at cover index `i`. -/
@[simp, grind =]
theorem zariskiHomEquiv_apply_coe (T : Scheme.{u}) (𝒰 : T.OpenCover) (F : AlgSpace.{u})
    (g : ofScheme.obj T ⟶ F) (i : 𝒰.I₀) :
    (zariskiHomEquiv T 𝒰 F g).1 i = ofScheme.map (𝒰.f i) ≫ g := by
  rfl

/-- Restricting a glued morphism `(zariskiHomEquiv T 𝒰 F).symm s` along `𝒰.f i` recovers `s.1 i`. -/
@[reassoc (attr := simp, grind =)]
theorem ofScheme_map_zariskiHomEquiv_symm (T : Scheme.{u}) (𝒰 : T.OpenCover)
    (F : AlgSpace.{u})
    (s : { s : ∀ i : 𝒰.I₀, ofScheme.obj (𝒰.X i) ⟶ F //
      ∀ i j : 𝒰.I₀,
        ofScheme.map (pullback.fst (𝒰.f i) (𝒰.f j)) ≫ s i =
        ofScheme.map (pullback.snd (𝒰.f i) (𝒰.f j)) ≫ s j })
    (i : 𝒰.I₀) :
    ofScheme.map (𝒰.f i) ≫ (zariskiHomEquiv T 𝒰 F).symm s = s.1 i :=
  (zariskiHomEquiv_apply_coe T 𝒰 F ((zariskiHomEquiv T 𝒰 F).symm s) i).symm.trans
    (congrArg (fun x ↦ x.1 i) ((zariskiHomEquiv T 𝒰 F).apply_symm_apply s))

/-- Precomposing with a surjective flat morphism locally of finite presentation is injective on
morphisms from `ofScheme.obj T` to any algebraic space `F`. -/
theorem injective_comp_of_fppf {T' T : Scheme.{u}} (f : T' ⟶ T)
    [Flat f] [Surjective f] [LocallyOfFinitePresentation f] (F : AlgSpace.{u}) :
    Function.Injective (fun g : ofScheme.obj T ⟶ F ↦ ofScheme.map f ≫ g) := by
  intro g₁ g₂ h
  have hsep : Presieve.IsSeparatedFor F.obj (.singleton f) :=
    (((isSheaf_iff_isSheaf_of_type Scheme.fppfTopology F.obj).mp
      F.property.isSheaf).isSheafFor_of_mem_precoverage
      (Scheme.Hom.singleton_mem_fppfPrecoverage f)).isSeparatedFor
  rw [Presieve.isSeparatedFor_singleton] at hsep
  apply (homFromSchemeEquiv T F).injective
  apply hsep
  simpa only [← homFromSchemeEquiv_precomp] using congrArg (homFromSchemeEquiv T' F) h

/-- A morphism of algebraic spaces whose underlying morphism of presheaves is a monomorphism is
a monomorphism in `AlgSpace.{u}`. -/
theorem isMono_of_mono_hom {F G : AlgSpace.{u}} (f : F ⟶ G) [hf : Mono f.hom] : Mono f :=
  have : Mono (toPresheaf.map f) := hf
  toPresheaf.mono_of_mono_map ‹_›

end AlgSpace

end PaperLib.AlgebraicGeometry.Stack
