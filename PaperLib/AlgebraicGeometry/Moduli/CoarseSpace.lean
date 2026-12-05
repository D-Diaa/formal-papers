module

public import PaperLib.AlgebraicGeometry.Stack.Discrete
public import TauCeti.AlgebraicGeometry.Quotient.Affine

import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.UniversalProperty
import TauCeti.Data.ZMod.Two

/-!
# Fine, Categorical, and Coarse Moduli Spaces of Functors and Groupoid Prestacks

Following Grothendieck's functor-of-points formalism and Mumford's geometric invariant theory, a
moduli problem on a category `C` is modeled either as a contravariant set-valued presheaf
`F : Cᵒᵖ ⥤ Type v` of isomorphism classes of families or, retaining automorphisms, as a
contravariant `Cat`-valued pseudofunctor `ℱ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}`. When nontrivial
automorphisms obstruct fine representability `F ≅ yoneda.obj M`, Mumford's `𝒢`-coarse moduli
presentation `(M, φ : F ⟶ yoneda.obj M)` isolates the universal transformation to representable
presheaves inducing bijections on `Ω`-points for every geometric point object `Ω` satisfying `𝒢 Ω`.

## Main declarations

* `PaperLib.CategoryTheory.IsCategoricalModuli`, `PaperLib.CategoryTheory.IsCategoricalModuli.desc`,
  `PaperLib.CategoryTheory.IsCategoricalModuli.homEquiv`,
  `PaperLib.CategoryTheory.IsCategoricalModuli.isoOfIsCategoricalModuli`: categorical moduli &
  uniqueness.
* `PaperLib.CategoryTheory.IsCoarseModuli`, `PaperLib.CategoryTheory.IsFineModuli`,
  `PaperLib.CategoryTheory.IsFineModuli.representableBy`,
  `PaperLib.CategoryTheory.IsCategoricalModuli.isFineModuli_tfae`: coarse/fine moduli & `TFAE`
  upgrade.
* `PaperLib.CategoryTheory.Pseudofunctor.isoSetoid`,
  `PaperLib.CategoryTheory.Pseudofunctor.IsoClass`,
  `PaperLib.CategoryTheory.Pseudofunctor.isoClassPresheaf`,
  `PaperLib.CategoryTheory.Pseudofunctor.isoClassPresheafMap`,
  `PaperLib.CategoryTheory.Pseudofunctor.isoClassPresheafIsoOfEquiv`,
  `PaperLib.CategoryTheory.Pseudofunctor.isoClassPresheafDiscreteIso`,
  `PaperLib.AlgebraicGeometry.isoClassPresheafSchIso`: `π₀` presheaf & discrete recovery.
* `PaperLib.AlgebraicGeometry.isSpecAlgClosedField`,
  `PaperLib.AlgebraicGeometry.AffineInvariantQuotient.OrbitHom`,
  `PaperLib.AlgebraicGeometry.AffineInvariantQuotient.orbitModuliFunctor`,
  `PaperLib.AlgebraicGeometry.AffineInvariantQuotient.orbitModuliToQuotient`,
  `PaperLib.AlgebraicGeometry.AffineInvariantQuotient.isCategoricalModuli_orbitModuliToQuotient`,
  `...AffineInvariantQuotient.injective_orbitModuliToQuotient_app_spec_of_isDomain`,
  `...AffineInvariantQuotient.bijective_orbitModuliToQuotient_app_spec_of_isAlgClosed`,
  `PaperLib.AlgebraicGeometry.AffineInvariantQuotient.isCoarseModuli_orbitModuliToQuotient`:
  finite-group coarse space.
* `...AffineInvariantQuotient.isFineModuli_orbitModuliToQuotient_ratPoly_punit`,
  `...AffineInvariantQuotient.isCoarseModuli_orbitModuliToQuotient_ratPoly_zmod2`,
  `PaperLib.AlgebraicGeometry.AffineInvariantQuotient.not_exists_section_projection_ratPoly_zmod2`,
  `...AffineInvariantQuotient.not_isFineModuli_orbitModuliToQuotient_ratPoly_zmod2`,
  `...AffineInvariantQuotient.not_surjective_orbitModuliToQuotient_ratPoly_zmod2_spec_rat`:
  `[Nontrivial]` separation witnesses over `ℚ[X]`.

## References

* D. Mumford, J. Fogarty, and F. Kirwan, *Geometric Invariant Theory*, Springer, 1994,
  `doi:10.1007/978-3-642-57916-5`.
* J. Harris and I. Morrison, *Moduli of Curves*, Springer, 1998, `doi:10.1007/b98867`.
-/

public section

open CategoryTheory Opposite Bicategory

universe v' u' v u

/-! ### 1. Categorical, Coarse, and Fine Moduli Presentations on General Categories -/

namespace PaperLib.CategoryTheory
section ModuliPresentations
variable {C : Type u} [Category.{v} C]

/-- `φ : F ⟶ yoneda.obj M` is a categorical moduli presentation of `F` if every
`ψ : F ⟶ yoneda.obj N` factors as `φ ≫ yoneda.map g = ψ` for a unique `g : M ⟶ N`. -/
@[expose]
def IsCategoricalModuli (F : Cᵒᵖ ⥤ Type v) {M : C} (φ : F ⟶ yoneda.obj M) : Prop :=
  ∀ ⦃N : C⦄ (ψ : F ⟶ yoneda.obj N), ∃! g : M ⟶ N, φ ≫ yoneda.map g = ψ

/-- Definitional equation for `IsCategoricalModuli`. -/
lemma isCategoricalModuli_def (F : Cᵒᵖ ⥤ Type v) {M : C} (φ : F ⟶ yoneda.obj M) :
    IsCategoricalModuli F φ = ∀ ⦃N⦄ (ψ : F ⟶ yoneda.obj N), ∃! g : M ⟶ N, φ ≫ yoneda.map g = ψ :=
  rfl

/-- Characterization of `IsCategoricalModuli F φ` via unique factorization through `φ`. -/
@[grind =] theorem isCategoricalModuli_iff (F : Cᵒᵖ ⥤ Type v) {M : C}
    (φ : F ⟶ yoneda.obj M) : IsCategoricalModuli F φ ↔
      ∀ ⦃N : C⦄ (ψ : F ⟶ yoneda.obj N), ∃! g : M ⟶ N, φ ≫ yoneda.map g = ψ := Iff.rfl

namespace IsCategoricalModuli
variable {F F' : Cᵒᵖ ⥤ Type v} {M M' N : C} {φ : F ⟶ yoneda.obj M} {φ' : F ⟶ yoneda.obj M'}

/-- Universal descent of `ψ : F ⟶ yoneda.obj N` across a categorical moduli presentation. -/
@[expose]
noncomputable def desc (hφ : IsCategoricalModuli F φ) (ψ : F ⟶ yoneda.obj N) : M ⟶ N :=
  (hφ ψ).choose

/-- Universal factorization `φ ≫ yoneda.map (hφ.desc ψ) = ψ` of `IsCategoricalModuli.desc`. -/
@[reassoc (attr := simp)] theorem comp_yoneda_map_desc (hφ : IsCategoricalModuli F φ)
    (ψ : F ⟶ yoneda.obj N) : φ ≫ yoneda.map (hφ.desc ψ) = ψ := (hφ ψ).choose_spec.1

/-- Pointwise factorization `φ.app X x ≫ hφ.desc ψ = ψ.app X x` of `IsCategoricalModuli.desc`. -/
@[reassoc (attr := simp)] theorem app_desc (hφ : IsCategoricalModuli F φ) (ψ : F ⟶ yoneda.obj N)
    (X : Cᵒᵖ) (x : F.obj X) : φ.app X x ≫ hφ.desc ψ = ψ.app X x :=
  congrArg (fun k : F.obj X ⟶ (yoneda.obj N).obj X ↦ k x)
    (NatTrans.congr_app (hφ.comp_yoneda_map_desc ψ) X)

/-- Uniqueness of the descended morphism `M ⟶ N` factoring `ψ : F ⟶ yoneda.obj N` through `φ`. -/
theorem desc_unique (hφ : IsCategoricalModuli F φ) (ψ : F ⟶ yoneda.obj N) {g : M ⟶ N}
    (hg : φ ≫ yoneda.map g = ψ) : g = hφ.desc ψ := (hφ ψ).choose_spec.2 g hg

/-- Morphisms out of `M` are uniquely determined by their induced transformations out of `F`. -/
theorem hom_ext (hφ : IsCategoricalModuli F φ) {g₁ g₂ : M ⟶ N}
    (h : φ ≫ yoneda.map g₁ = φ ≫ yoneda.map g₂) : g₁ = g₂ :=
  (hφ.desc_unique (φ ≫ yoneda.map g₂) h).trans (hφ.desc_unique (φ ≫ yoneda.map g₂) rfl).symm

/-- Descending the presentation `φ` along itself yields `𝟙 M`. -/
@[simp] theorem desc_self (hφ : IsCategoricalModuli F φ) : hφ.desc φ = 𝟙 M :=
  (hφ.desc_unique φ (by rw [yoneda.map_id, Category.comp_id])).symm

/-- Descending `φ ≫ yoneda.map g` along `φ` recovers `g`. -/
@[simp] theorem desc_comp_yoneda_map (hφ : IsCategoricalModuli F φ) (g : M ⟶ N) :
    hφ.desc (φ ≫ yoneda.map g) = g := (hφ.desc_unique (φ ≫ yoneda.map g) rfl).symm

/-- Canonical bijection `(M ⟶ N) ≃ (F ⟶ yoneda.obj N)` induced by `(M, φ)`. -/
@[expose]
noncomputable def homEquiv (hφ : IsCategoricalModuli F φ) (N : C) :
    (M ⟶ N) ≃ (F ⟶ yoneda.obj N) :=
  ⟨fun g ↦ φ ≫ yoneda.map g, hφ.desc, hφ.desc_comp_yoneda_map, hφ.comp_yoneda_map_desc⟩

/-- Forward formula `hφ.homEquiv N g = φ ≫ yoneda.map g`. -/
@[simp, grind =] lemma homEquiv_apply (hφ : IsCategoricalModuli F φ) (N : C) (g : M ⟶ N) :
    hφ.homEquiv N g = φ ≫ yoneda.map g := rfl

/-- Inverse formula `(hφ.homEquiv N).symm ψ = hφ.desc ψ`. -/
@[simp, grind =] lemma homEquiv_symm_apply (hφ : IsCategoricalModuli F φ) (N : C)
    (ψ : F ⟶ yoneda.obj N) : (hφ.homEquiv N).symm ψ = hφ.desc ψ := rfl

/-- Canonical isomorphism `M ≅ M'` between any two categorical moduli objects for `F`. -/
@[expose]
noncomputable def isoOfIsCategoricalModuli (hφ : IsCategoricalModuli F φ)
    (hφ' : IsCategoricalModuli F φ') : M ≅ M' :=
  ⟨hφ.desc φ', hφ'.desc φ,
    hφ.hom_ext (by rw [yoneda.map_comp, ← Category.assoc, hφ.comp_yoneda_map_desc,
      hφ'.comp_yoneda_map_desc, yoneda.map_id, Category.comp_id]),
    hφ'.hom_ext (by rw [yoneda.map_comp, ← Category.assoc, hφ'.comp_yoneda_map_desc,
      hφ.comp_yoneda_map_desc, yoneda.map_id, Category.comp_id])⟩

/-- The forward morphism of `isoOfIsCategoricalModuli` is `hφ.desc φ'`. -/
@[simp, grind =] theorem isoOfIsCategoricalModuli_hom (hφ : IsCategoricalModuli F φ)
    (hφ' : IsCategoricalModuli F φ') : (hφ.isoOfIsCategoricalModuli hφ').hom = hφ.desc φ' := rfl

/-- The inverse morphism of `isoOfIsCategoricalModuli` is `hφ'.desc φ`. -/
@[simp, grind =] theorem isoOfIsCategoricalModuli_inv (hφ : IsCategoricalModuli F φ)
    (hφ' : IsCategoricalModuli F φ') : (hφ.isoOfIsCategoricalModuli hφ').inv = hφ'.desc φ := rfl

/-- Compatibility of `isoOfIsCategoricalModuli` with the presentations `φ` and `φ'`. -/
theorem comp_yoneda_map_isoOfIsCategoricalModuli_hom (hφ : IsCategoricalModuli F φ)
    (hφ' : IsCategoricalModuli F φ') :
    φ ≫ yoneda.map (hφ.isoOfIsCategoricalModuli hφ').hom = φ' := hφ.comp_yoneda_map_desc φ'

/-- Uniqueness of the isomorphism `e : M ≅ M'` intertwining `(M, φ)` and `(M', φ')`. -/
theorem isoOfIsCategoricalModuli_unique (hφ : IsCategoricalModuli F φ)
    (hφ' : IsCategoricalModuli F φ') {e : M ≅ M'} (he : φ ≫ yoneda.map e.hom = φ') :
    e = hφ.isoOfIsCategoricalModuli hφ' := Iso.ext (hφ.desc_unique φ' he)

/-- Stability of `IsCategoricalModuli` under postcomposition with target isomorphisms `M ≅ M'`. -/
theorem of_iso (hφ : IsCategoricalModuli F φ) (e : M ≅ M') :
    IsCategoricalModuli F (φ ≫ yoneda.map e.hom) := fun _ ψ ↦
  ⟨e.inv ≫ hφ.desc ψ, by dsimp only; rw [Category.assoc, ← yoneda.map_comp, Iso.hom_inv_id_assoc,
    hφ.comp_yoneda_map_desc], fun _ hg ↦ Iso.eq_inv_comp e |>.mpr <| hφ.desc_unique ψ <| by
      simpa only [Category.assoc, yoneda.map_comp] using hg⟩

/-- Stability of `IsCategoricalModuli` under precomposition with natural isomorphisms `F' ≅ F`. -/
theorem of_natIso (hφ : IsCategoricalModuli F φ) (α : F' ≅ F) :
    IsCategoricalModuli F' (α.hom ≫ φ) := fun _ ψ ↦
  ⟨hφ.desc (α.inv ≫ ψ), by dsimp only; rw [Category.assoc, hφ.comp_yoneda_map_desc,
    Iso.hom_inv_id_assoc], fun _ hg ↦ hφ.desc_unique (α.inv ≫ ψ) (by
      rw [← hg, Category.assoc, Iso.inv_hom_id_assoc])⟩
end IsCategoricalModuli

/-- Equivalence invariance of `IsCategoricalModuli` along target isomorphisms `e : M ≅ M'`. -/
theorem isCategoricalModuli_comp_yoneda_map_iso_iff (F : Cᵒᵖ ⥤ Type v) {M M' : C}
    (φ : F ⟶ yoneda.obj M) (e : M ≅ M') :
    IsCategoricalModuli F (φ ≫ yoneda.map e.hom) ↔ IsCategoricalModuli F φ :=
  ⟨fun h ↦ by simpa only [Category.assoc, ← yoneda.map_comp, Iso.symm_hom, Iso.hom_inv_id,
    yoneda.map_id, Category.comp_id] using h.of_iso e.symm, fun h ↦ h.of_iso e⟩

/-- Equivalence invariance of `IsCategoricalModuli` along natural isomorphisms `α : F' ≅ F`. -/
theorem isCategoricalModuli_natIso_hom_comp_iff {F F' : Cᵒᵖ ⥤ Type v} (α : F' ≅ F) {M : C}
    (φ : F ⟶ yoneda.obj M) : IsCategoricalModuli F' (α.hom ≫ φ) ↔ IsCategoricalModuli F φ :=
  ⟨fun h ↦ by simpa only [Iso.symm_hom, Iso.inv_hom_id_assoc] using h.of_natIso α.symm,
   fun h ↦ h.of_natIso α⟩

/-- `(M, φ)` is a `𝒢`-coarse moduli presentation of `F` if categorical and bijective on `𝒢`. -/
@[expose]
def IsCoarseModuli (𝒢 : ObjectProperty C) (F : Cᵒᵖ ⥤ Type v) {M : C}
    (φ : F ⟶ yoneda.obj M) : Prop :=
  IsCategoricalModuli F φ ∧ ∀ ⦃Ω : C⦄, 𝒢 Ω → Function.Bijective (φ.app (op Ω))

/-- Definitional equation for `IsCoarseModuli`. -/
lemma isCoarseModuli_def (𝒢 : ObjectProperty C) (F : Cᵒᵖ ⥤ Type v) {M : C}
    (φ : F ⟶ yoneda.obj M) : IsCoarseModuli 𝒢 F φ =
      (IsCategoricalModuli F φ ∧ ∀ ⦃Ω : C⦄, 𝒢 Ω → Function.Bijective (φ.app (op Ω))) := rfl

/-- Characterization of `IsCoarseModuli 𝒢 F φ` as categorical moduli plus `𝒢`-bijectivity. -/
@[grind =] theorem isCoarseModuli_iff (𝒢 : ObjectProperty C) (F : Cᵒᵖ ⥤ Type v) {M : C}
    (φ : F ⟶ yoneda.obj M) : IsCoarseModuli 𝒢 F φ ↔
      IsCategoricalModuli F φ ∧ ∀ ⦃Ω : C⦄, 𝒢 Ω → Function.Bijective (φ.app (op Ω)) := Iff.rfl

namespace IsCoarseModuli
variable {𝒢 𝒢₁ 𝒢₂ : ObjectProperty C} {F F' : Cᵒᵖ ⥤ Type v} {M M' : C} {φ : F ⟶ yoneda.obj M}

/-- Every `𝒢`-coarse moduli presentation is a categorical moduli presentation. -/
theorem isCategoricalModuli (hφ : IsCoarseModuli 𝒢 F φ) : IsCategoricalModuli F φ := hφ.1

/-- Pointwise bijectivity of a `𝒢`-coarse moduli presentation at any `Ω` satisfying `𝒢 Ω`. -/
theorem bijective_app (hφ : IsCoarseModuli 𝒢 F φ) {Ω : C} (hΩ : 𝒢 Ω) :
    Function.Bijective (φ.app (op Ω)) := hφ.2 hΩ

/-- Antitonicity of `IsCoarseModuli` in the geometric-point class `𝒢`. -/
theorem anti (h𝒢 : 𝒢₁ ≤ 𝒢₂) (hφ : IsCoarseModuli 𝒢₂ F φ) : IsCoarseModuli 𝒢₁ F φ :=
  ⟨hφ.1, fun _ hΩ ↦ hφ.2 (h𝒢 _ hΩ)⟩

/-- Stability of `IsCoarseModuli` under postcomposition with target isomorphisms `e : M ≅ M'`. -/
theorem of_iso (hφ : IsCoarseModuli 𝒢 F φ) (e : M ≅ M') :
    IsCoarseModuli 𝒢 F (φ ≫ yoneda.map e.hom) :=
  ⟨hφ.isCategoricalModuli.of_iso e, fun Ω hΩ ↦
    ((isIso_iff_bijective ((yoneda.mapIso e).app (op Ω)).hom).mp inferInstance).comp
      (hφ.bijective_app hΩ)⟩

/-- Stability of `IsCoarseModuli` under precomposition with natural isomorphisms `α : F' ≅ F`. -/
theorem of_natIso (hφ : IsCoarseModuli 𝒢 F φ) (α : F' ≅ F) :
    IsCoarseModuli 𝒢 F' (α.hom ≫ φ) :=
  ⟨hφ.isCategoricalModuli.of_natIso α, fun Ω hΩ ↦
    (hφ.bijective_app hΩ).comp ((isIso_iff_bijective (α.app (op Ω)).hom).mp inferInstance)⟩
end IsCoarseModuli

/-- At `⊥`, `IsCoarseModuli` coincides with `IsCategoricalModuli`. -/
theorem isCoarseModuli_bot_iff (F : Cᵒᵖ ⥤ Type v) {M : C} (φ : F ⟶ yoneda.obj M) :
    IsCoarseModuli ⊥ F φ ↔ IsCategoricalModuli F φ :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ hΩ ↦ False.elim hΩ⟩⟩

/-- Equivalence invariance of `IsCoarseModuli` along target isomorphisms `e : M ≅ M'`. -/
theorem isCoarseModuli_comp_yoneda_map_iso_iff (𝒢 : ObjectProperty C) (F : Cᵒᵖ ⥤ Type v)
    {M M' : C} (φ : F ⟶ yoneda.obj M) (e : M ≅ M') :
    IsCoarseModuli 𝒢 F (φ ≫ yoneda.map e.hom) ↔ IsCoarseModuli 𝒢 F φ :=
  ⟨fun h ↦ by simpa only [Category.assoc, ← yoneda.map_comp, Iso.symm_hom, Iso.hom_inv_id,
    yoneda.map_id, Category.comp_id] using h.of_iso e.symm, fun h ↦ h.of_iso e⟩

/-- Equivalence invariance of `IsCoarseModuli` along natural isomorphisms `α : F' ≅ F`. -/
theorem isCoarseModuli_natIso_hom_comp_iff (𝒢 : ObjectProperty C) {F F' : Cᵒᵖ ⥤ Type v}
    (α : F' ≅ F) {M : C} (φ : F ⟶ yoneda.obj M) :
    IsCoarseModuli 𝒢 F' (α.hom ≫ φ) ↔ IsCoarseModuli 𝒢 F φ :=
  ⟨fun h ↦ by simpa only [Iso.symm_hom, Iso.inv_hom_id_assoc] using h.of_natIso α.symm,
   fun h ↦ h.of_natIso α⟩

/-- `φ : F ⟶ yoneda.obj M` is a fine moduli presentation of `F` if `φ` is an isomorphism. -/
@[expose]
def IsFineModuli (F : Cᵒᵖ ⥤ Type v) {M : C} (φ : F ⟶ yoneda.obj M) : Prop := IsIso φ

/-- Definitional equation for `IsFineModuli`. -/
lemma isFineModuli_def (F : Cᵒᵖ ⥤ Type v) {M : C} (φ : F ⟶ yoneda.obj M) :
    IsFineModuli F φ = IsIso φ := rfl

/-- Equivalence between `IsFineModuli F φ` and `IsIso φ`. -/
@[grind =] theorem isFineModuli_iff (F : Cᵒᵖ ⥤ Type v) {M : C} (φ : F ⟶ yoneda.obj M) :
    IsFineModuli F φ ↔ IsIso φ := Iff.rfl

/-- Pointwise characterization of `IsFineModuli` via bijectivity of every `φ.app (op X)`. -/
theorem isFineModuli_iff_bijective_app (F : Cᵒᵖ ⥤ Type v) {M : C} (φ : F ⟶ yoneda.obj M) :
    IsFineModuli F φ ↔ ∀ X : C, Function.Bijective (φ.app (op X)) :=
  (NatTrans.isIso_iff_isIso_app φ).trans
    ⟨fun h X ↦ (isIso_iff_bijective (φ.app (op X))).mp (h (op X)),
     fun h X ↦ (isIso_iff_bijective (φ.app X)).mpr (h X.unop)⟩

namespace IsFineModuli
variable {F F' : Cᵒᵖ ⥤ Type v} {M M' : C} {φ : F ⟶ yoneda.obj M}

/-- Every fine moduli presentation `(M, φ)` induces a `Functor.RepresentableBy` structure on `F`. -/
@[expose]
noncomputable def representableBy (hφ : IsFineModuli F φ) : F.RepresentableBy M :=
  have : IsIso φ := hφ
  Functor.representableByEquiv.symm (asIso φ).symm

/-- Inverse bijection of `hφ.representableBy.homEquiv` evaluates via `φ.app (op X)`. -/
@[simp, grind =] lemma representableBy_homEquiv_symm_apply (hφ : IsFineModuli F φ) {X : C}
    (x : F.obj (op X)) : hφ.representableBy.homEquiv.symm x = φ.app (op X) x := by
  have : IsIso φ := hφ
  apply hφ.representableBy.homEquiv.injective; rw [Equiv.apply_symm_apply]
  exact (congrArg (fun k : F.obj (op X) ⟶ F.obj (op X) ↦ k x)
    (NatTrans.congr_app (IsIso.hom_inv_id φ) (op X))).symm

/-- Every functor admitting a fine moduli presentation satisfies `Functor.IsRepresentable`. -/
theorem isRepresentable (hφ : IsFineModuli F φ) : F.IsRepresentable :=
  hφ.representableBy.isRepresentable

/-- Every fine moduli presentation is a categorical moduli presentation. -/
theorem isCategoricalModuli (hφ : IsFineModuli F φ) : IsCategoricalModuli F φ := by
  have : IsIso φ := hφ
  refine fun N ψ ↦ ⟨Yoneda.fullyFaithful.preimage (inv φ ≫ ψ), ?_, fun g hg ↦ ?_⟩
  · dsimp only; rw [Yoneda.fullyFaithful.map_preimage (inv φ ≫ ψ), IsIso.hom_inv_id_assoc]
  · dsimp only at hg; exact Yoneda.fullyFaithful.map_injective <| by
      rw [← cancel_epi φ, hg, Yoneda.fullyFaithful.map_preimage (inv φ ≫ ψ), IsIso.hom_inv_id_assoc]

/-- Every fine moduli presentation is a `𝒢`-coarse moduli presentation for every `𝒢`. -/
theorem isCoarseModuli (hφ : IsFineModuli F φ) (𝒢 : ObjectProperty C) : IsCoarseModuli 𝒢 F φ :=
  ⟨hφ.isCategoricalModuli, fun Ω _ ↦ (isFineModuli_iff_bijective_app F φ).mp hφ Ω⟩

/-- Stability of `IsFineModuli` under postcomposition with target isomorphisms `e : M ≅ M'`. -/
theorem of_iso (hφ : IsFineModuli F φ) (e : M ≅ M') : IsFineModuli F (φ ≫ yoneda.map e.hom) := by
  have : IsIso φ := hφ; change IsIso (φ ≫ (yoneda.mapIso e).hom); infer_instance

/-- Stability of `IsFineModuli` under precomposition with natural isomorphisms `α : F' ≅ F`. -/
theorem of_natIso (hφ : IsFineModuli F φ) (α : F' ≅ F) : IsFineModuli F' (α.hom ≫ φ) := by
  have : IsIso φ := hφ; exact inferInstanceAs (IsIso (α.hom ≫ φ))
end IsFineModuli

/-- `F` is representable by `M` if and only if it admits a fine moduli presentation on `M`. -/
theorem nonempty_representableBy_iff_exists_isFineModuli (F : Cᵒᵖ ⥤ Type v) (M : C) :
    Nonempty (F.RepresentableBy M) ↔ ∃ φ : F ⟶ yoneda.obj M, IsFineModuli F φ :=
  ⟨fun ⟨R⟩ ↦ ⟨R.toIso.inv, inferInstanceAs (IsIso R.toIso.inv)⟩,
   fun ⟨_, hφ⟩ ↦ ⟨hφ.representableBy⟩⟩

/-- At the universal class `⊤`, `IsCoarseModuli` coincides with `IsFineModuli`. -/
theorem isCoarseModuli_top_iff (F : Cᵒᵖ ⥤ Type v) {M : C} (φ : F ⟶ yoneda.obj M) :
    IsCoarseModuli ⊤ F φ ↔ IsFineModuli F φ :=
  ⟨fun h ↦ (isFineModuli_iff_bijective_app F φ).mpr fun _ ↦ h.bijective_app trivial,
   fun h ↦ h.isCoarseModuli ⊤⟩

/-- The identity on `yoneda.obj M` is a fine moduli presentation. -/
theorem isFineModuli_id_yoneda (M : C) : IsFineModuli (yoneda.obj M) (𝟙 (yoneda.obj M)) :=
  inferInstanceAs (IsIso (𝟙 (yoneda.obj M)))

/-- The identity on `yoneda.obj M` is a categorical moduli presentation. -/
theorem isCategoricalModuli_id_yoneda (M : C) :
    IsCategoricalModuli (yoneda.obj M) (𝟙 (yoneda.obj M)) :=
  (isFineModuli_id_yoneda M).isCategoricalModuli

/-- The identity on `yoneda.obj M` is a `𝒢`-coarse moduli presentation for any `𝒢`. -/
theorem isCoarseModuli_id_yoneda (𝒢 : ObjectProperty C) (M : C) :
    IsCoarseModuli 𝒢 (yoneda.obj M) (𝟙 (yoneda.obj M)) :=
  (isFineModuli_id_yoneda M).isCoarseModuli 𝒢

/-- Equivalence invariance of `IsFineModuli` along target isomorphisms `e : M ≅ M'`. -/
theorem isFineModuli_comp_yoneda_map_iso_iff (F : Cᵒᵖ ⥤ Type v) {M M' : C}
    (φ : F ⟶ yoneda.obj M) (e : M ≅ M') :
    IsFineModuli F (φ ≫ yoneda.map e.hom) ↔ IsFineModuli F φ :=
  ⟨fun h ↦ by simpa only [Category.assoc, ← yoneda.map_comp, Iso.symm_hom, Iso.hom_inv_id,
    yoneda.map_id, Category.comp_id] using h.of_iso e.symm, fun h ↦ h.of_iso e⟩

/-- Equivalence invariance of `IsFineModuli` along natural isomorphisms `α : F' ≅ F`. -/
theorem isFineModuli_natIso_hom_comp_iff {F F' : Cᵒᵖ ⥤ Type v} (α : F' ≅ F) {M : C}
    (φ : F ⟶ yoneda.obj M) : IsFineModuli F' (α.hom ≫ φ) ↔ IsFineModuli F φ :=
  ⟨fun h ↦ by simpa only [Iso.symm_hom, Iso.inv_hom_id_assoc] using h.of_natIso α.symm,
   fun h ↦ h.of_natIso α⟩

/-- **Fine-versus-coarse upgrade criterion.** For a categorical moduli presentation `(M, φ)`,
`IsFineModuli F φ`, identity lift plus pointwise injectivity, and a Yoneda left inverse are TFAE. -/
theorem IsCategoricalModuli.isFineModuli_tfae {F : Cᵒᵖ ⥤ Type v} {M : C}
    {φ : F ⟶ yoneda.obj M} (hφ : IsCategoricalModuli F φ) :
    List.TFAE [IsFineModuli F φ,
      (∃ ξ : F.obj (op M), φ.app (op M) ξ = 𝟙 M) ∧ ∀ X : C, Function.Injective (φ.app (op X)),
      ∃ ξ : F.obj (op M), φ ≫ yonedaEquiv.symm ξ = 𝟙 F] := by
  tfae_have 1 → 2 := fun hFine ↦ by
    have : IsIso φ := hFine
    refine ⟨⟨(inv φ).app (op M) (𝟙 M), ?_⟩,
      fun X ↦ ((isFineModuli_iff_bijective_app F φ).mp hFine X).1⟩
    exact congrArg (fun k : (yoneda.obj M).obj (op M) ⟶ (yoneda.obj M).obj (op M) ↦ k (𝟙 M))
      (NatTrans.congr_app (IsIso.inv_hom_id φ) (op M))
  tfae_have 2 → 3 := by
    rintro ⟨⟨ξ, hξ⟩, hinj⟩; refine ⟨ξ, ?_⟩; ext X x; apply hinj X.unop
    have hnat := φ.naturality_apply (φ.app (op X.unop) x).op ξ
    change φ.app (op X.unop) (F.map (φ.app (op X.unop) x).op ξ) =
      φ.app (op X.unop) x ≫ φ.app (op M) ξ at hnat
    change φ.app (op X.unop) ((φ ≫ yonedaEquiv.symm ξ).app X x) = φ.app (op X.unop) x
    have happ : (φ ≫ yonedaEquiv.symm ξ).app X x = F.map (φ.app (op X.unop) x).op ξ := by
      simp [yonedaEquiv_symm_app_apply]
    rw [happ, hnat, hξ, Category.comp_id]
  tfae_have 3 → 1 := by
    rintro ⟨ξ, hξ⟩; rw [isFineModuli_iff]
    let g : M ⟶ M := Yoneda.fullyFaithful.preimage (yonedaEquiv.symm ξ ≫ φ)
    have hg_map : yoneda.map g = yonedaEquiv.symm ξ ≫ φ :=
      Yoneda.fullyFaithful.map_preimage (yonedaEquiv.symm ξ ≫ φ)
    have hg_id : g = 𝟙 M := hφ.hom_ext (by
      rw [hg_map, ← Category.assoc, hξ, Category.id_comp, yoneda.map_id, Category.comp_id])
    rw [hg_id, yoneda.map_id] at hg_map
    exact ⟨⟨yonedaEquiv.symm ξ, hξ, hg_map.symm⟩⟩
  tfae_finish

/-- Equivalence between `IsFineModuli F φ` and identity lift plus pointwise injectivity. -/
theorem IsCategoricalModuli.isFineModuli_iff_exists_id_and_injective {F : Cᵒᵖ ⥤ Type v} {M : C}
    {φ : F ⟶ yoneda.obj M} (hφ : IsCategoricalModuli F φ) :
    IsFineModuli F φ ↔ (∃ ξ : F.obj (op M), φ.app (op M) ξ = 𝟙 M) ∧
      ∀ X : C, Function.Injective (φ.app (op X)) := hφ.isFineModuli_tfae.out 1 2

/-- Equivalence between `IsFineModuli F φ` and existence of a Yoneda left inverse. -/
theorem IsCategoricalModuli.isFineModuli_iff_exists_comp_yonedaEquiv_symm_eq_id {F : Cᵒᵖ ⥤ Type v}
    {M : C} {φ : F ⟶ yoneda.obj M} (hφ : IsCategoricalModuli F φ) :
    IsFineModuli F φ ↔ ∃ ξ : F.obj (op M), φ ≫ yonedaEquiv.symm ξ = 𝟙 F :=
  hφ.isFineModuli_tfae.out 1 3
end ModuliPresentations
end PaperLib.CategoryTheory

/-! ### 2. Isomorphism-Class Presheaves of `Cat`-Valued Pseudofunctors -/

namespace PaperLib.CategoryTheory.Pseudofunctor
open _root_.CategoryTheory.Pseudofunctor PaperLib.CategoryTheory.Presheaf
open scoped _root_.CategoryTheory.Pseudofunctor.StrongTrans
section IsoClassPresheaf
variable {C : Type u} [Category.{v} C]

/-- The isomorphism equivalence relation on the fiber category `ℱ.obj (.mk (op X))`. -/
@[expose]
def isoSetoid (ℱ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) (X : C) : Setoid (ℱ.obj (.mk (op X))) :=
  ⟨fun x y ↦ Nonempty (x ≅ y), fun x ↦ ⟨Iso.refl x⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩,
    fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁ ≪≫ e₂⟩⟩

/-- Two fiber objects are equivalent under `isoSetoid ℱ X` iff they are isomorphic. -/
@[simp, grind =] theorem isoSetoid_rel_iff (ℱ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) (X : C)
    (x y : ℱ.obj (.mk (op X))) : (isoSetoid ℱ X).r x y ↔ Nonempty (x ≅ y) := Iff.rfl

/-- The type `π₀(ℱ)(X)` of isomorphism classes of objects in `ℱ.obj (.mk (op X))`. -/
@[expose]
def IsoClass (ℱ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) (X : C) : Type u' :=
  _root_.Quotient (isoSetoid ℱ X)

/-- Definitional equation for `IsoClass ℱ X`. -/
lemma isoClass_def (ℱ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) (X : C) :
    IsoClass ℱ X = _root_.Quotient (isoSetoid ℱ X) := rfl

/-- The isomorphism class `[x] : IsoClass ℱ X` of an object `x : ℱ.obj (.mk (op X))`. -/
@[expose]
def IsoClass.mk {ℱ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} {X : C}
    (x : ℱ.obj (.mk (op X))) : IsoClass ℱ X := _root_.Quotient.mk (isoSetoid ℱ X) x

/-- Definitional equation for `IsoClass.mk`. -/
lemma IsoClass.mk_def {ℱ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} {X : C}
    (x : ℱ.obj (.mk (op X))) : IsoClass.mk x = _root_.Quotient.mk (isoSetoid ℱ X) x := rfl

/-- Two isomorphism classes in `IsoClass ℱ X` agree iff their representatives are isomorphic. -/
@[simp, grind =] theorem IsoClass.mk_eq_mk_iff {ℱ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} {X : C}
    {x y : ℱ.obj (.mk (op X))} : IsoClass.mk x = IsoClass.mk y ↔ Nonempty (x ≅ y) :=
  _root_.Quotient.eq

/-- Quotient induction principle for `IsoClass ℱ X`. -/
@[elab_as_elim] theorem IsoClass.ind {ℱ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} {X : C}
    {motive : IsoClass ℱ X → Prop} (h : ∀ x : ℱ.obj (.mk (op X)), motive (IsoClass.mk x))
    (c : IsoClass ℱ X) : motive c := _root_.Quotient.ind h c

/-- Contravariant pullback map `IsoClass ℱ X → IsoClass ℱ Y` along `f : Y ⟶ X` in `C`. -/
@[expose]
def IsoClass.map (ℱ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) {X Y : C} (f : Y ⟶ X) :
    IsoClass ℱ X → IsoClass ℱ Y :=
  _root_.Quotient.lift (s := isoSetoid ℱ X)
    (fun x : ℱ.obj (.mk (op X)) ↦ IsoClass.mk ((ℱ.map f.op.toLoc).toFunctor.obj x))
    fun _ _ ⟨e⟩ ↦ IsoClass.mk_eq_mk_iff.mpr ⟨(ℱ.map f.op.toLoc).toFunctor.mapIso e⟩

/-- Definitional equation for `IsoClass.map`. -/
lemma IsoClass.map_def (ℱ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) {X Y : C} (f : Y ⟶ X) :
    IsoClass.map ℱ f = _root_.Quotient.lift (s := isoSetoid ℱ X)
      (fun x : ℱ.obj (.mk (op X)) ↦ IsoClass.mk ((ℱ.map f.op.toLoc).toFunctor.obj x))
      (fun _ _ ⟨e⟩ ↦ IsoClass.mk_eq_mk_iff.mpr ⟨(ℱ.map f.op.toLoc).toFunctor.mapIso e⟩) := rfl

/-- Action of `IsoClass.map ℱ f` on a generator `IsoClass.mk x`. -/
@[simp, grind =] theorem IsoClass.map_mk (ℱ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) {X Y : C}
    (f : Y ⟶ X) (x : ℱ.obj (.mk (op X))) :
    IsoClass.map ℱ f (IsoClass.mk x) = IsoClass.mk ((ℱ.map f.op.toLoc).toFunctor.obj x) := rfl

/-- Pullback `IsoClass.map ℱ (𝟙 X)` along the identity morphism is the identity. -/
@[simp] theorem IsoClass.map_id (ℱ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) (X : C)
    (c : IsoClass ℱ X) : IsoClass.map ℱ (𝟙 X) c = c := by
  induction c using IsoClass.ind with | _ x =>
  rw [IsoClass.map_mk, IsoClass.mk_eq_mk_iff]
  have hid : (𝟙 X : X ⟶ X).op.toLoc = 𝟙 (LocallyDiscrete.mk (op X)) := by simp
  rw [hid]; exact ⟨(Cat.Hom.toNatIso (ℱ.mapId (.mk (op X)))).app x⟩

/-- Contravariant functoriality of `IsoClass.map` with respect to composition in `C`. -/
@[simp] theorem IsoClass.map_comp (ℱ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) {X Y Z : C}
    (f : Z ⟶ Y) (g : Y ⟶ X) (c : IsoClass ℱ X) :
    IsoClass.map ℱ (f ≫ g) c = IsoClass.map ℱ f (IsoClass.map ℱ g c) := by
  induction c using IsoClass.ind with | _ x =>
  rw [IsoClass.map_mk, IsoClass.map_mk, IsoClass.map_mk, IsoClass.mk_eq_mk_iff]
  have hcomp : (f ≫ g).op.toLoc = g.op.toLoc ≫ f.op.toLoc := by simp
  rw [hcomp]; exact ⟨(Cat.Hom.toNatIso (ℱ.mapComp g.op.toLoc f.op.toLoc)).app x⟩

/-- The isomorphism-class presheaf `π₀(ℱ) : Cᵒᵖ ⥤ Type u'` of `ℱ`. -/
@[expose]
def isoClassPresheaf (ℱ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) : Cᵒᵖ ⥤ Type u' :=
  { obj := fun X ↦ IsoClass ℱ X.unop, map := fun f ↦ ↾IsoClass.map ℱ f.unop
    map_id := fun X ↦ by ext c; exact IsoClass.map_id ℱ X.unop c
    map_comp := fun f g ↦ by ext c; exact IsoClass.map_comp ℱ g.unop f.unop c }

/-- Definitional equation for `isoClassPresheaf`. -/
lemma isoClassPresheaf_def (ℱ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) :
    isoClassPresheaf ℱ =
      { obj := fun X ↦ IsoClass ℱ X.unop, map := fun f ↦ ↾IsoClass.map ℱ f.unop
        map_id := fun X ↦ by ext c; exact IsoClass.map_id ℱ X.unop c
        map_comp := fun f g ↦ by ext c; exact IsoClass.map_comp ℱ g.unop f.unop c } := rfl

/-- Value of `isoClassPresheaf ℱ` on an object `X : Cᵒᵖ`. -/
@[simp, grind =] lemma isoClassPresheaf_obj (ℱ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) (X : Cᵒᵖ) :
    (isoClassPresheaf ℱ).obj X = IsoClass ℱ X.unop := rfl

/-- Action of `isoClassPresheaf ℱ` on a morphism `f : X ⟶ Y` in `Cᵒᵖ`. -/
@[simp, grind =] lemma isoClassPresheaf_map_apply (ℱ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
    {X Y : Cᵒᵖ} (f : X ⟶ Y) (c : IsoClass ℱ X.unop) :
    dsimp% (isoClassPresheaf ℱ).map f c = IsoClass.map ℱ f.unop c := rfl

/-- Covariant functoriality of `isoClassPresheaf` along strong transformations. -/
@[expose]
def isoClassPresheafMap {ℱ 𝒢' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} (α : StrongTrans ℱ 𝒢') :
    isoClassPresheaf ℱ ⟶ isoClassPresheaf 𝒢' where
  app X := ↾_root_.Quotient.lift (s := isoSetoid ℱ X.unop)
    (fun x : ℱ.obj (.mk (op X.unop)) ↦ IsoClass.mk ((α.app (.mk (op X.unop))).toFunctor.obj x))
    fun _ _ ⟨e⟩ ↦ IsoClass.mk_eq_mk_iff.mpr ⟨(α.app (.mk (op X.unop))).toFunctor.mapIso e⟩
  naturality {X Y} f := by
    ext c; induction c using IsoClass.ind with | _ x =>
    exact IsoClass.mk_eq_mk_iff.mpr ⟨(Cat.Hom.toNatIso (α.naturality f.unop.op.toLoc)).app x⟩

/-- Definitional equation for the component `(isoClassPresheafMap α).app X`. -/
lemma isoClassPresheafMap_def {ℱ 𝒢' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
    (α : StrongTrans ℱ 𝒢') (X : Cᵒᵖ) :
    (isoClassPresheafMap α).app X = ↾_root_.Quotient.lift (s := isoSetoid ℱ X.unop)
      (fun x : ℱ.obj (.mk (op X.unop)) ↦ IsoClass.mk ((α.app (.mk (op X.unop))).toFunctor.obj x))
      (fun _ _ ⟨e⟩ ↦ IsoClass.mk_eq_mk_iff.mpr ⟨(α.app (.mk (op X.unop))).toFunctor.mapIso e⟩) :=
  rfl

/-- Evaluation of `(isoClassPresheafMap α).app (op X)` on `IsoClass.mk x`. -/
@[simp, grind =] theorem isoClassPresheafMap_app_mk {ℱ 𝒢' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
    (α : StrongTrans ℱ 𝒢') (X : C) (x : ℱ.obj (.mk (op X))) :
    dsimp% (isoClassPresheafMap α).app (op X) (IsoClass.mk x) =
      IsoClass.mk ((α.app (.mk (op X))).toFunctor.obj x) := rfl

/-- `isoClassPresheafMap` sends `StrongTrans.id ℱ` to the identity natural transformation. -/
@[simp] theorem isoClassPresheafMap_id (ℱ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) :
    isoClassPresheafMap (StrongTrans.id ℱ) = 𝟙 (isoClassPresheaf ℱ) := by
  ext X c; induction c using IsoClass.ind with | _ _ => rfl

/-- `isoClassPresheafMap` sends vertical composition of strong transformations to composition. -/
@[simp] theorem isoClassPresheafMap_vcomp {ℱ 𝒢' ℋ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
    (α : StrongTrans ℱ 𝒢') (β : StrongTrans 𝒢' ℋ) :
    isoClassPresheafMap (StrongTrans.vcomp α β) =
      isoClassPresheafMap α ≫ isoClassPresheafMap β := by
  ext X c; induction c using IsoClass.ind with | _ _ => rfl

/-- Bijectivity of `(isoClassPresheafMap α).app (op X)` when `α` is a fiberwise equivalence. -/
theorem bijective_isoClassPresheafMap_app_of_isEquivalence
    {ℱ 𝒢' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} (α : StrongTrans ℱ 𝒢') (X : C)
    [((α.app (.mk (op X))).toFunctor).IsEquivalence] :
    Function.Bijective ((isoClassPresheafMap α).app (op X)) := by
  let F := (α.app (.mk (op X))).toFunctor
  refine ⟨fun c₁ c₂ h ↦ ?_, fun c ↦ ?_⟩
  · induction c₁ using IsoClass.ind with | _ x₁ =>
    induction c₂ using IsoClass.ind with | _ x₂ =>
    obtain ⟨e⟩ := IsoClass.mk_eq_mk_iff.mp h
    exact IsoClass.mk_eq_mk_iff.mpr ⟨F.preimageIso e⟩
  · induction c using IsoClass.ind with | _ y =>
    exact ⟨IsoClass.mk (F.objPreimage y), IsoClass.mk_eq_mk_iff.mpr ⟨F.objObjPreimageIso y⟩⟩

/-- `isoClassPresheafMap α` is an isomorphism when every fiber functor of `α` is an equivalence. -/
instance instIsIsoIsoClassPresheafMap {ℱ 𝒢' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
    (α : StrongTrans ℱ 𝒢') [∀ X : C, ((α.app (.mk (op X))).toFunctor).IsEquivalence] :
    IsIso (isoClassPresheafMap α) :=
  (NatTrans.isIso_iff_isIso_app _).mpr fun X ↦
    (isIso_iff_bijective ((isoClassPresheafMap α).app (op X.unop))).mpr
      (bijective_isoClassPresheafMap_app_of_isEquivalence α X.unop)

/-- Natural isomorphism `isoClassPresheaf ℱ ≅ isoClassPresheaf 𝒢'` from fiberwise equivalences. -/
@[expose]
noncomputable def isoClassPresheafIsoOfEquiv {ℱ 𝒢' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
    (α : StrongTrans ℱ 𝒢') [∀ X : C, ((α.app (.mk (op X))).toFunctor).IsEquivalence] :
    isoClassPresheaf ℱ ≅ isoClassPresheaf 𝒢' := asIso (isoClassPresheafMap α)

/-- The forward morphism of `isoClassPresheafIsoOfEquiv α` is `isoClassPresheafMap α`. -/
@[simp, grind =] theorem isoClassPresheafIsoOfEquiv_hom {ℱ 𝒢' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
    (α : StrongTrans ℱ 𝒢') [∀ X : C, ((α.app (.mk (op X))).toFunctor).IsEquivalence] :
    (isoClassPresheafIsoOfEquiv α).hom = isoClassPresheafMap α := rfl

/-- Evaluation of `(isoClassPresheafIsoOfEquiv α).inv.app (op X)` on `IsoClass.mk y`. -/
@[simp] theorem isoClassPresheafIsoOfEquiv_inv_app_mk {ℱ 𝒢' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
    (α : StrongTrans ℱ 𝒢') [∀ X : C, ((α.app (.mk (op X))).toFunctor).IsEquivalence]
    (X : C) (y : 𝒢'.obj (.mk (op X))) :
    dsimp% (isoClassPresheafIsoOfEquiv α).inv.app (op X) (IsoClass.mk y) =
      IsoClass.mk (((α.app (.mk (op X))).toFunctor).inv.obj y) := by
  apply (bijective_isoClassPresheafMap_app_of_isEquivalence α X).1
  have hid : (isoClassPresheafMap α).app (op X)
      ((isoClassPresheafIsoOfEquiv α).inv.app (op X) (IsoClass.mk y)) = IsoClass.mk y :=
    congrArg (fun k : IsoClass 𝒢' X ⟶ IsoClass 𝒢' X ↦ k (IsoClass.mk y))
      (NatTrans.congr_app (isoClassPresheafIsoOfEquiv α).inv_hom_id (op X))
  dsimp only [isoClassPresheaf_obj] at hid ⊢
  rw [hid, isoClassPresheafMap_app_mk]
  exact (IsoClass.mk_eq_mk_iff.mpr
    ⟨((α.app (.mk (op X))).toFunctor).asEquivalence.counitIso.app y⟩).symm

/-- Canonical natural isomorphism `isoClassPresheaf (discretePseudofunctor P) ≅ P`. -/
@[expose]
def isoClassPresheafDiscreteIso (P : Cᵒᵖ ⥤ Type u') :
    isoClassPresheaf (discretePseudofunctor P) ≅ P :=
  NatIso.ofComponents
    (fun X ↦ Equiv.toIso
      { toFun := _root_.Quotient.lift
          (fun s : (discretePseudofunctor P).obj (.mk X) ↦ s.as) fun _ _ ⟨e⟩ ↦
            congrArg Discrete.as (IsDiscrete.eq_of_hom e.hom)
        invFun := fun p ↦ IsoClass.mk (Discrete.mk p)
        left_inv := IsoClass.ind fun ⟨_⟩ ↦ rfl, right_inv := fun _ ↦ rfl })
    fun {_ _} f ↦ by
      ext c; induction c using IsoClass.ind with | _ s =>
      exact discretePseudofunctor_map_toFunctor_obj P f.unop.op.toLoc s

/-- Evaluation of `(isoClassPresheafDiscreteIso P).hom.app (op X)` on `IsoClass.mk s`. -/
@[simp, grind =] theorem isoClassPresheafDiscreteIso_hom_app_mk (P : Cᵒᵖ ⥤ Type u') (X : C)
    (s : (discretePseudofunctor P).obj (.mk (op X))) :
    dsimp% (isoClassPresheafDiscreteIso P).hom.app (op X) (IsoClass.mk s) = s.as := rfl

/-- Evaluation of `(isoClassPresheafDiscreteIso P).inv.app (op X)` on `p : P.obj (op X)`. -/
@[simp, grind =] theorem isoClassPresheafDiscreteIso_inv_app (P : Cᵒᵖ ⥤ Type u') (X : C)
    (p : P.obj (op X)) :
    dsimp% (isoClassPresheafDiscreteIso P).inv.app (op X) p = IsoClass.mk (Discrete.mk p) := rfl

/-- Naturality of `isoClassPresheafDiscreteIso` with respect to presheaf morphisms `α : P ⟶ Q`. -/
@[reassoc (attr := simp)]
theorem isoClassPresheafMap_discretePseudofunctorMap {P Q : Cᵒᵖ ⥤ Type u'} (α : P ⟶ Q) :
    isoClassPresheafMap (discretePseudofunctorMap α) ≫
        (isoClassPresheafDiscreteIso Q).hom = (isoClassPresheafDiscreteIso P).hom ≫ α := by
  ext X c; induction c using IsoClass.ind with | _ s =>
  exact discretePseudofunctorMap_app_toFunctor_obj α (.mk X) s
end IsoClassPresheaf
end PaperLib.CategoryTheory.Pseudofunctor

namespace PaperLib.AlgebraicGeometry
open _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry
open PaperLib.CategoryTheory.Pseudofunctor

/-- Canonical natural isomorphism `isoClassPresheaf (presheafSchPseudofunctor P) ≅ ulift P`. -/
@[expose]
def isoClassPresheafSchIso (P : SchemePresheaf.{u}) :
    isoClassPresheaf (presheafSchPseudofunctor P) ≅ P ⋙ uliftFunctor.{u + 1, u} :=
  NatIso.ofComponents
    (fun T ↦ Equiv.toIso
      { toFun := _root_.Quotient.lift
          (fun s : (presheafSchPseudofunctor P).obj (.mk T) ↦ ULift.up s.down.as) fun _ _ ⟨e⟩ ↦
            congrArg (fun x ↦ ULift.up x.down.as) (IsDiscrete.eq_of_hom e.hom)
        invFun := fun p ↦ IsoClass.mk (ULift.up (Discrete.mk p.down))
        left_inv := IsoClass.ind fun ⟨⟨_⟩⟩ ↦ rfl, right_inv := fun ⟨_⟩ ↦ rfl })
    fun {_ _} f ↦ by
      ext c; induction c using IsoClass.ind with | _ s =>
      exact ULift.ext (presheafSchPseudofunctor_map_toFunctor_obj P f.unop.op.toLoc s)

/-- Evaluation of `(isoClassPresheafSchIso P).hom.app (op T)` on `IsoClass.mk s`. -/
@[simp, grind =] theorem isoClassPresheafSchIso_hom_app_mk_down (P : SchemePresheaf.{u})
    (T : Scheme.{u}) (s : (presheafSchPseudofunctor P).obj (.mk (op T))) :
    (dsimp% (isoClassPresheafSchIso P).hom.app (op T) (IsoClass.mk s)).down = s.down.as := rfl

/-- Evaluation of `(isoClassPresheafSchIso P).inv.app (op T)` on a lifted section `p`. -/
@[simp, grind =] theorem isoClassPresheafSchIso_inv_app (P : SchemePresheaf.{u})
    (T : Scheme.{u}) (p : ULift.{u + 1} (P.obj (op T))) :
    dsimp% (isoClassPresheafSchIso P).inv.app (op T) p =
      IsoClass.mk (ULift.up (Discrete.mk p.down)) := rfl

/-- Canonical natural isomorphism for `isoClassPresheaf (schemeSchPseudofunctor X)`. -/
@[expose]
def isoClassSchemeSchIso (X : Scheme.{u}) :
    isoClassPresheaf (schemeSchPseudofunctor X) ≅ yoneda.obj X ⋙ uliftFunctor.{u + 1, u} :=
  eqToIso (congrArg isoClassPresheaf (schemeSchPseudofunctor_def X)) ≪≫
    isoClassPresheafSchIso (yoneda.obj X)
end PaperLib.AlgebraicGeometry

/-! ### 3. Finite-Group Invariant Coarse Moduli Spaces on `Scheme.{u}` and Involution Separation -/

namespace PaperLib.AlgebraicGeometry
open _root_.AlgebraicGeometry

/-- Schemes isomorphic to `Spec (CommRingCat.of Ω)` for an algebraically closed field `Ω`. -/
inductive isSpecAlgClosedField : ObjectProperty Scheme.{u}
  | mk (Ω : Type u) [Field Ω] [IsAlgClosed Ω] {X : Scheme.{u}}
      (e : X ≅ Spec (CommRingCat.of Ω)) : isSpecAlgClosedField X

/-- `Spec (CommRingCat.of Ω)` satisfies `isSpecAlgClosedField` for any algebraically closed `Ω`. -/
@[simp, grind .] theorem isSpecAlgClosedField_spec (Ω : Type u) [Field Ω] [IsAlgClosed Ω] :
    isSpecAlgClosedField (Spec (CommRingCat.of Ω)) := .mk Ω (Iso.refl _)

/-- Closure of `isSpecAlgClosedField` under scheme isomorphisms. -/
theorem isSpecAlgClosedField_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) (hX : isSpecAlgClosedField X) :
    isSpecAlgClosedField Y := by rcases hX with ⟨Ω, eΩ⟩; exact .mk Ω (e.symm ≪≫ eΩ)

/-- `[Nontrivial]` witness: `Spec (CommRingCat.of (AlgebraicClosure ℚ))` is a geometric point. -/
theorem isSpecAlgClosedField_spec_algebraicClosure_rat :
    isSpecAlgClosedField (Spec (CommRingCat.of (AlgebraicClosure ℚ))) :=
  isSpecAlgClosedField_spec (AlgebraicClosure ℚ)
end PaperLib.AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry.AffineInvariantQuotient
open _root_.AlgebraicGeometry Polynomial TauCeti.AffineInvariantQuotient
open PaperLib.CategoryTheory PaperLib.AlgebraicGeometry
section OrbitModuli
variable (A : Type u) (G : Type v) [CommRing A] [Group G] [MulSemiringAction G A]

/-- The `G`-orbit equivalence relation `∃ g : G, f₁ ≫ specComap A G g = f₂` on `T`-points. -/
@[expose]
def orbitHomSetoid (T : Scheme.{u}) : Setoid (T ⟶ Spec (CommRingCat.of A)) :=
  ⟨fun f₁ f₂ ↦ ∃ g : G, f₁ ≫ specComap A G g = f₂,
    fun _ ↦ ⟨1, by rw [specComap_one, Category.comp_id]⟩,
    fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg, Category.assoc, ← specComap_mul, mul_inv_cancel,
      specComap_one, Category.comp_id]⟩,
    fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ ↦ ⟨g₁ * g₂, by rw [specComap_mul, ← Category.assoc, hg₁, hg₂]⟩⟩

/-- Two `T`-points are equivalent under `orbitHomSetoid A G T` iff they lie in one `G`-orbit. -/
theorem orbitHomSetoid_rel_iff (T : Scheme.{u}) (f₁ f₂ : T ⟶ Spec (CommRingCat.of A)) :
    (orbitHomSetoid A G T).r f₁ f₂ ↔ ∃ g : G, f₁ ≫ specComap A G g = f₂ := Iff.rfl

/-- The quotient `G \ Hom_Sch(T, Spec A)` of `T`-points of `Spec A` modulo the `G`-action. -/
@[expose]
def OrbitHom (T : Scheme.{u}) : Type u := _root_.Quotient (orbitHomSetoid A G T)

/-- Definitional equation for `OrbitHom A G T`. -/
lemma orbitHom_def (T : Scheme.{u}) : OrbitHom A G T = _root_.Quotient (orbitHomSetoid A G T) := rfl

section OrbitHomMk
variable {A G}
/-- The `G`-orbit class `[f] : OrbitHom A G T` of a morphism `f : T ⟶ Spec (CommRingCat.of A)`. -/
@[expose]
def OrbitHom.mk {T : Scheme.{u}} (f : T ⟶ Spec (CommRingCat.of A)) : OrbitHom A G T :=
  _root_.Quotient.mk (orbitHomSetoid A G T) f

/-- Definitional equation for `OrbitHom.mk`. -/
lemma OrbitHom.mk_def {T : Scheme.{u}} (f : T ⟶ Spec (CommRingCat.of A)) :
    OrbitHom.mk (G := G) f = _root_.Quotient.mk (orbitHomSetoid A G T) f := rfl

/-- Two classes in `OrbitHom A G T` agree iff their representatives lie in the same `G`-orbit. -/
@[grind =] theorem OrbitHom.mk_eq_mk_iff {T : Scheme.{u}}
    {f₁ f₂ : T ⟶ Spec (CommRingCat.of A)} : OrbitHom.mk (G := G) f₁ = OrbitHom.mk (G := G) f₂ ↔
      ∃ g : G, f₁ ≫ specComap A G g = f₂ := _root_.Quotient.eq

/-- Quotient induction principle for `OrbitHom A G T`. -/
@[elab_as_elim] theorem OrbitHom.ind {T : Scheme.{u}} {motive : OrbitHom A G T → Prop}
    (h : ∀ f : T ⟶ Spec (CommRingCat.of A), motive (OrbitHom.mk f)) (c : OrbitHom A G T) :
    motive c := _root_.Quotient.ind h c
end OrbitHomMk

/-- Contravariant precomposition map `OrbitHom A G T → OrbitHom A G T'` along `h : T' ⟶ T`. -/
@[expose]
noncomputable def OrbitHom.map {T T' : Scheme.{u}} (h : T' ⟶ T) :
    OrbitHom A G T → OrbitHom A G T' :=
  _root_.Quotient.lift (s := orbitHomSetoid A G T)
    (fun f : T ⟶ Spec (CommRingCat.of A) ↦ OrbitHom.mk (h ≫ f))
    fun _ _ ⟨g, hg⟩ ↦ OrbitHom.mk_eq_mk_iff.mpr ⟨g, by rw [Category.assoc, hg]⟩

/-- Definitional equation for `OrbitHom.map`. -/
lemma OrbitHom.map_def {T T' : Scheme.{u}} (h : T' ⟶ T) :
    OrbitHom.map A G h = _root_.Quotient.lift (s := orbitHomSetoid A G T)
      (fun f : T ⟶ Spec (CommRingCat.of A) ↦ OrbitHom.mk (h ≫ f))
      (fun _ _ ⟨g, hg⟩ ↦ OrbitHom.mk_eq_mk_iff.mpr ⟨g, by rw [Category.assoc, hg]⟩) := rfl

/-- Action of `OrbitHom.map A G h` on a generator `OrbitHom.mk f`. -/
@[simp, grind =] theorem OrbitHom.map_mk {T T' : Scheme.{u}} (h : T' ⟶ T)
    (f : T ⟶ Spec (CommRingCat.of A)) : OrbitHom.map A G h (OrbitHom.mk f) = OrbitHom.mk (h ≫ f) :=
  rfl

/-- Precomposition `OrbitHom.map A G (𝟙 T)` along the identity morphism is the identity. -/
@[simp] theorem OrbitHom.map_id (T : Scheme.{u}) (c : OrbitHom A G T) :
    OrbitHom.map A G (𝟙 T) c = c := by induction c using OrbitHom.ind with | _ f => simp

/-- Contravariant functoriality of `OrbitHom.map` with respect to composition in `Scheme`. -/
@[simp] theorem OrbitHom.map_comp {T₁ T₂ T₃ : Scheme.{u}} (h₁ : T₁ ⟶ T₂) (h₂ : T₂ ⟶ T₃)
    (c : OrbitHom A G T₃) :
    OrbitHom.map A G (h₁ ≫ h₂) c = OrbitHom.map A G h₁ (OrbitHom.map A G h₂ c) := by
  induction c using OrbitHom.ind with | _ f => simp

/-- The contravariant `G`-orbit presheaf `Scheme.{u}ᵒᵖ ⥤ Type u` sending `op T` to `OrbitHom`. -/
@[expose]
noncomputable def orbitModuliFunctor : Scheme.{u}ᵒᵖ ⥤ Type u :=
  { obj := fun T ↦ OrbitHom A G T.unop, map := fun h ↦ ↾OrbitHom.map A G h.unop
    map_id := fun T ↦ by ext c; exact OrbitHom.map_id A G T.unop c
    map_comp := fun h₁ h₂ ↦ by ext c; exact OrbitHom.map_comp A G h₂.unop h₁.unop c }

/-- Definitional equation for `orbitModuliFunctor A G`. -/
lemma orbitModuliFunctor_def : orbitModuliFunctor A G =
    { obj := fun T ↦ OrbitHom A G T.unop, map := fun h ↦ ↾OrbitHom.map A G h.unop
      map_id := fun T ↦ by ext c; exact OrbitHom.map_id A G T.unop c
      map_comp := fun h₁ h₂ ↦ by ext c; exact OrbitHom.map_comp A G h₂.unop h₁.unop c } := rfl

/-- Value of `orbitModuliFunctor A G` on an object `T : Scheme.{u}ᵒᵖ`. -/
@[simp, grind =] lemma orbitModuliFunctor_obj (T : Scheme.{u}ᵒᵖ) :
    (orbitModuliFunctor A G).obj T = OrbitHom A G T.unop := rfl

/-- Action of `orbitModuliFunctor A G` on a morphism `h : T₁ ⟶ T₂` in `Scheme.{u}ᵒᵖ`. -/
@[simp, grind =] lemma orbitModuliFunctor_map_apply {T₁ T₂ : Scheme.{u}ᵒᵖ} (h : T₁ ⟶ T₂)
    (c : OrbitHom A G T₁.unop) :
    dsimp% (orbitModuliFunctor A G).map h c = OrbitHom.map A G h.unop c := rfl

/-- The comparison transformation `orbitModuliFunctor A G ⟶ yoneda.obj (quotient A G)`. -/
@[expose]
noncomputable def orbitModuliToQuotient :
    orbitModuliFunctor A G ⟶ yoneda.obj (quotient A G) where
  app T := ↾_root_.Quotient.lift (s := orbitHomSetoid A G T.unop)
    (fun f : T.unop ⟶ Spec (CommRingCat.of A) ↦ f ≫ projection A G)
    fun _ _ ⟨g, hg⟩ ↦ by rw [← hg, Category.assoc, specComap_projection]
  naturality {T₁ T₂} h := by
    ext c; induction c using OrbitHom.ind with | _ f =>
    exact (Category.assoc h.unop f (projection A G)).symm

/-- Definitional equation for the component `(orbitModuliToQuotient A G).app T`. -/
lemma orbitModuliToQuotient_def (T : Scheme.{u}ᵒᵖ) :
    (orbitModuliToQuotient A G).app T = ↾_root_.Quotient.lift (s := orbitHomSetoid A G T.unop)
      (fun f : T.unop ⟶ Spec (CommRingCat.of A) ↦ f ≫ projection A G)
      (fun _ _ ⟨g, hg⟩ ↦ by rw [← hg, Category.assoc, specComap_projection]) := rfl

/-- Evaluation of `(orbitModuliToQuotient A G).app (op T)` on `OrbitHom.mk f`. -/
@[simp, grind =] theorem orbitModuliToQuotient_app_mk (T : Scheme.{u})
    (f : T ⟶ Spec (CommRingCat.of A)) :
    dsimp% (orbitModuliToQuotient A G).app (op T) (OrbitHom.mk f) = f ≫ projection A G := rfl

/-- When `G` is subsingleton, `orbitModuliToQuotient A G` is a fine moduli presentation. -/
theorem isFineModuli_orbitModuliToQuotient_of_subsingleton [Subsingleton G] :
    IsFineModuli (orbitModuliFunctor A G) (orbitModuliToQuotient A G) := by
  have hIsoProj : IsIso (projection A G) := by
    rw [projection_def]
    exact isIso_SpecMap_iff.mpr
      ⟨Subtype.val_injective, fun a ↦ ⟨⟨a, fun g ↦ by rw [Subsingleton.elim g 1, one_smul]⟩, rfl⟩⟩
  refine (isFineModuli_iff_bijective_app _ _).mpr fun T ↦ ⟨fun c₁ c₂ h ↦ ?_, fun y ↦ ?_⟩
  · induction c₁ using OrbitHom.ind with | _ f₁ =>
    induction c₂ using OrbitHom.ind with | _ f₂ =>
    exact congrArg OrbitHom.mk ((cancel_mono (projection A G)).mp h)
  · refine ⟨OrbitHom.mk (y ≫ inv (projection A G)), ?_⟩
    dsimp only [orbitModuliFunctor_obj, yoneda_obj_obj]
    rw [orbitModuliToQuotient_app_mk, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

section FiniteGroup
variable [Finite G]

/-- **Categorical moduli property of finite-group quotients** in `Scheme.{u}`. -/
theorem isCategoricalModuli_orbitModuliToQuotient :
    IsCategoricalModuli (orbitModuliFunctor A G) (orbitModuliToQuotient A G) := by
  intro N ψ
  let idClass : OrbitHom A G (Spec (CommRingCat.of A)) := OrbitHom.mk (𝟙 _)
  let u : Spec (CommRingCat.of A) ⟶ N := ψ.app (op (Spec (CommRingCat.of A))) idClass
  have hu : ∀ g : G, specComap A G g ≫ u = u := fun g ↦ by
    have hnat := ψ.naturality_apply (specComap A G g).op idClass
    change ψ.app (op (Spec (CommRingCat.of A))) (OrbitHom.mk (specComap A G g ≫ 𝟙 _)) =
      specComap A G g ≫ u at hnat
    have horb : OrbitHom.mk (G := G) (specComap A G g ≫ 𝟙 _) = idClass :=
      (OrbitHom.mk_eq_mk_iff.mpr ⟨g, by rw [Category.id_comp, Category.comp_id]⟩).symm
    exact (horb ▸ hnat).symm
  refine ⟨descOfFinite u hu, ?_, fun h hh ↦ hom_ext_of_finite ?_⟩
  · ext T c; induction c using OrbitHom.ind with | _ f =>
    have hnat := ψ.naturality_apply f.op idClass
    change ψ.app T (OrbitHom.mk (f ≫ 𝟙 _)) = f ≫ u at hnat
    rw [Category.comp_id] at hnat
    change (f ≫ projection A G) ≫ descOfFinite u hu = ψ.app T (OrbitHom.mk f)
    rw [Category.assoc, projection_descOfFinite, hnat]
  · have happ := congrArg (fun η : orbitModuliFunctor A G ⟶ yoneda.obj N ↦
      η.app (op (Spec (CommRingCat.of A))) idClass) hh
    change (𝟙 _ ≫ projection A G) ≫ h = u at happ
    rw [Category.id_comp] at happ
    exact happ.trans (projection_descOfFinite u hu).symm

/-- **Domain-point injectivity** of `orbitModuliToQuotient A G` at `Spec (CommRingCat.of Ω)`. -/
theorem injective_orbitModuliToQuotient_app_spec_of_isDomain (Ω : Type u) [CommRing Ω]
    [IsDomain Ω] :
    Function.Injective ((orbitModuliToQuotient A G).app (op (Spec (CommRingCat.of Ω)))) :=
  OrbitHom.ind fun _ ↦ OrbitHom.ind fun _ h ↦
    OrbitHom.mk_eq_mk_iff.mpr (exists_comp_specComap_eq A G h)

/-- Surjectivity of `(orbitModuliToQuotient A G).app` at `Spec Ω` for algebraically closed `Ω`. -/
theorem surjective_orbitModuliToQuotient_app_spec_of_isAlgClosed (Ω : Type u) [Field Ω]
    [IsAlgClosed Ω] :
    Function.Surjective ((orbitModuliToQuotient A G).app (op (Spec (CommRingCat.of Ω)))) := by
  intro y
  let R := FixedPoints.subring A G; let φ₀ : R →+* Ω := (Spec.preimage y).hom
  let p : Ideal R := RingHom.ker φ₀
  have hp : p.IsPrime := RingHom.ker_isPrime φ₀
  have hInt : Algebra.IsIntegral R A := Algebra.IsInvariant.isIntegral R A G
  obtain ⟨⟨q, hq, hqp⟩⟩ := p.nonempty_primesOver (S := A)
  let R₀ := R ⧸ p; let S₀ := A ⧸ q
  have hle : p ≤ Ideal.comap (algebraMap R A) q := by rw [← Ideal.under_def, hqp.over]
  let instAlgRS : Algebra R₀ S₀ := Ideal.Quotient.algebraQuotientOfLEComap hle
  have instFaithfulRS : FaithfulSMul R₀ S₀ := (faithfulSMul_iff_algebraMap_injective R₀ S₀).mpr
    (Ideal.quotientMap_injective' (by rw [← Ideal.under_def, hqp.over]))
  have instIntRS : Algebra.IsIntegral R₀ S₀ :=
    Algebra.IsIntegral.tower_top (R := R) (S := R₀) (T := S₀)
  let instAlgRΩ : Algebra R₀ Ω := (RingHom.kerLift φ₀).toAlgebra
  have instFaithfulRΩ : FaithfulSMul R₀ Ω :=
    (faithfulSMul_iff_algebraMap_injective R₀ Ω).mpr (RingHom.kerLift_injective φ₀)
  let ψ : S₀ →ₐ[R₀] Ω := IsAlgClosed.lift
  refine ⟨OrbitHom.mk (Spec.map (CommRingCat.ofHom (ψ.toRingHom.comp (Ideal.Quotient.mk q)))), ?_⟩
  dsimp only [orbitModuliFunctor_obj, yoneda_obj_obj]
  rw [orbitModuliToQuotient_app_mk, projection_def, ← Spec.map_preimage y, ← Spec.map_comp]
  congr 1; ext r
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
  change ψ (algebraMap R₀ S₀ (Ideal.Quotient.mk p r)) = φ₀ r
  rw [ψ.commutes]; exact RingHom.kerLift_mk φ₀ r

/-- **Geometric-point bijectivity** of `orbitModuliToQuotient A G` over algebraically closed `Ω`. -/
theorem bijective_orbitModuliToQuotient_app_spec_of_isAlgClosed (Ω : Type u) [Field Ω]
    [IsAlgClosed Ω] :
    Function.Bijective ((orbitModuliToQuotient A G).app (op (Spec (CommRingCat.of Ω)))) :=
  ⟨injective_orbitModuliToQuotient_app_spec_of_isDomain A G Ω,
   surjective_orbitModuliToQuotient_app_spec_of_isAlgClosed A G Ω⟩

/-- Pointwise bijectivity of `orbitModuliToQuotient A G` on `isSpecAlgClosedField`. -/
theorem bijective_orbitModuliToQuotient_app_of_isSpecAlgClosedField {X : Scheme.{u}}
    (hX : isSpecAlgClosedField X) :
    Function.Bijective ((orbitModuliToQuotient A G).app (op X)) := by
  rcases hX with ⟨Ω, e⟩
  let eSrc := (orbitModuliFunctor A G).mapIso e.op
  let eTgt := (yoneda.obj (quotient A G)).mapIso e.op
  have heSrc : Function.Bijective eSrc.hom := (isIso_iff_bijective eSrc.hom).mp inferInstance
  have heTgt : Function.Bijective eTgt.hom := (isIso_iff_bijective eTgt.hom).mp inferInstance
  have hcomp : Function.Bijective
      (((orbitModuliToQuotient A G).app (op X) : _ → _) ∘ (eSrc.hom : _ → _)) := by
    have hcomm : eSrc.hom ≫ (orbitModuliToQuotient A G).app (op X) =
        (orbitModuliToQuotient A G).app (op (Spec (CommRingCat.of Ω))) ≫ eTgt.hom :=
      (orbitModuliToQuotient A G).naturality e.hom.op
    change Function.Bijective ((eSrc.hom ≫ (orbitModuliToQuotient A G).app (op X) : _ ⟶ _))
    rw [hcomm]
    exact heTgt.comp (bijective_orbitModuliToQuotient_app_spec_of_isAlgClosed A G Ω)
  exact (Function.Bijective.of_comp_iff _ heSrc).mp hcomp

/-- **Finite-group invariant coarse moduli theorem** for `(quotient A G, orbitModuliToQuotient)`. -/
theorem isCoarseModuli_orbitModuliToQuotient :
    IsCoarseModuli isSpecAlgClosedField (orbitModuliFunctor A G) (orbitModuliToQuotient A G) :=
  ⟨isCategoricalModuli_orbitModuliToQuotient A G,
   fun _ hΩ ↦ bijective_orbitModuliToQuotient_app_of_isSpecAlgClosedField A G hΩ⟩
end FiniteGroup
end OrbitModuli

/-! ### 4. `[Nontrivial]` Separation Witnesses over `ℚ[X]` -/

section RatPolyWitnesses

/-- The trivial multiplicative action of `PUnit` on `ℚ`. -/
scoped instance instMulSemiringActionPUnitRat : MulSemiringAction PUnit ℚ :=
  MulSemiringAction.compHom ℚ (1 : PUnit →* (ℚ →+* ℚ))

/-- `[Nontrivial]` fine moduli witness for the trivial `PUnit` action on `ℚ[X]`. -/
theorem isFineModuli_orbitModuliToQuotient_ratPoly_punit :
    IsFineModuli (orbitModuliFunctor ℚ[X] PUnit) (orbitModuliToQuotient ℚ[X] PUnit) :=
  isFineModuli_orbitModuliToQuotient_of_subsingleton ℚ[X] PUnit

/-- Monoid homomorphism `Multiplicative (ZMod 2) →* (R[X] →+* R[X])` acting via `X ↦ -X`. -/
@[expose]
noncomputable def zmod2ToPolyEnd (R : Type u) [CommRing R] :
    Multiplicative (ZMod 2) →* (R[X] →+* R[X]) where
  toFun g := if g.toAdd = 0 then RingHom.id R[X] else eval₂RingHom C (-X)
  map_one' := rfl
  map_mul' g h := by
    have hcomp : (eval₂RingHom (C : R →+* R[X]) (-X)).comp (eval₂RingHom C (-X)) =
        RingHom.id R[X] := by ext r <;> simp
    change (if (g.toAdd + h.toAdd) = 0 then RingHom.id R[X] else eval₂RingHom C (-X)) =
      (if g.toAdd = 0 then RingHom.id R[X] else eval₂RingHom C (-X)).comp
        (if h.toAdd = 0 then RingHom.id R[X] else eval₂RingHom C (-X))
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    rcases g.eq_one_or_eq_ofAdd_one with rfl | rfl <;>
      rcases h.eq_one_or_eq_ofAdd_one with rfl | rfl <;>
      simp [h10, h11, hcomp]

/-- Definitional equation for `zmod2ToPolyEnd R g`. -/
lemma zmod2ToPolyEnd_def (R : Type u) [CommRing R] (g : Multiplicative (ZMod 2)) :
    zmod2ToPolyEnd R g = if g.toAdd = 0 then RingHom.id R[X] else eval₂RingHom C (-X) := rfl

/-- The `Multiplicative (ZMod 2)` ring action on `ℚ[X]` sending `X ↦ -X`. -/
noncomputable scoped instance instMulSemiringActionRatPolyZMod2 :
    MulSemiringAction (Multiplicative (ZMod 2)) ℚ[X] :=
  MulSemiringAction.compHom ℚ[X] (zmod2ToPolyEnd ℚ)

/-- Action of the nontrivial element `Multiplicative.ofAdd 1` on `p : ℚ[X]` via `X ↦ -X`. -/
@[scoped simp, grind =] theorem zmod2_ofAdd_one_smul_ratPoly (p : ℚ[X]) :
    Multiplicative.ofAdd (1 : ZMod 2) • p = eval₂ C (-X) p := by
  change (zmod2ToPolyEnd ℚ (Multiplicative.ofAdd 1)) p = eval₂ C (-X) p
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [zmod2ToPolyEnd_def, h10]

private lemma zmod2_ofAdd_one_smul_X : Multiplicative.ofAdd (1 : ZMod 2) • (X : ℚ[X]) = -X := by
  rw [zmod2_ofAdd_one_smul_ratPoly, eval₂_X]

private lemma X_sq_mem_fixedPoints_ratPoly_zmod2 :
    (X ^ 2 : ℚ[X]) ∈ FixedPoints.subring ℚ[X] (Multiplicative (ZMod 2)) := fun g ↦ by
  rcases g.eq_one_or_eq_ofAdd_one with rfl | rfl
  · exact one_smul _ _
  · rw [smul_pow', zmod2_ofAdd_one_smul_X, neg_sq]

private lemma X_notMem_fixedPoints_ratPoly_zmod2 :
    (X : ℚ[X]) ∉ FixedPoints.subring ℚ[X] (Multiplicative (ZMod 2)) := fun hX ↦ by
  have h := congrArg (eval 1) (hX (Multiplicative.ofAdd 1))
  rw [zmod2_ofAdd_one_smul_X, eval_neg, eval_X] at h; norm_num at h

/-- The `Multiplicative (ZMod 2)` action `X ↦ -X` on `ℚ[X]` is `isSpecAlgClosedField`-coarse. -/
theorem isCoarseModuli_orbitModuliToQuotient_ratPoly_zmod2 :
    IsCoarseModuli isSpecAlgClosedField
      (orbitModuliFunctor ℚ[X] (Multiplicative (ZMod 2)))
      (orbitModuliToQuotient ℚ[X] (Multiplicative (ZMod 2))) :=
  isCoarseModuli_orbitModuliToQuotient ℚ[X] (Multiplicative (ZMod 2))

/-- **No-section obstruction**: `projection ℚ[X] (Multiplicative (ZMod 2))` has no section. -/
theorem not_exists_section_projection_ratPoly_zmod2 :
    ¬ ∃ s : quotient ℚ[X] (Multiplicative (ZMod 2)) ⟶ Spec (CommRingCat.of ℚ[X]),
        s ≫ projection ℚ[X] (Multiplicative (ZMod 2)) = 𝟙 _ := by
  rintro ⟨s, hs⟩
  let R := FixedPoints.subring ℚ[X] (Multiplicative (ZMod 2))
  have hcomp : CommRingCat.ofHom (algebraMap R ℚ[X]) ≫ Spec.preimage s = 𝟙 _ := by
    have hproj : Spec.preimage (projection ℚ[X] (Multiplicative (ZMod 2))) =
        CommRingCat.ofHom (algebraMap R ℚ[X]) := by
      rw [projection_def]; exact Spec.preimage_map (CommRingCat.ofHom (algebraMap R ℚ[X]))
    rw [← hproj, ← Spec.preimage_comp, hs, Spec.preimage_id]
  let p : R := (Spec.preimage s).hom X
  have hp2 : p ^ 2 = ⟨X ^ 2, X_sq_mem_fixedPoints_ratPoly_zmod2⟩ := by
    rw [← map_pow]
    exact congrArg (fun f : CommRingCat.of R ⟶ CommRingCat.of R ↦
      f.hom ⟨X ^ 2, X_sq_mem_fixedPoints_ratPoly_zmod2⟩) hcomp
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (congrArg Subtype.val hp2) with hp | hp
  · exact X_notMem_fixedPoints_ratPoly_zmod2 (hp ▸ p.2)
  · exact X_notMem_fixedPoints_ratPoly_zmod2 (neg_neg (X : ℚ[X]) ▸ R.neg_mem (hp ▸ p.2))

/-- **Coarse-versus-fine separation**: the `ZMod 2` quotient of `ℚ[X]` is not fine moduli. -/
theorem not_isFineModuli_orbitModuliToQuotient_ratPoly_zmod2 :
    ¬ IsFineModuli (orbitModuliFunctor ℚ[X] (Multiplicative (ZMod 2)))
        (orbitModuliToQuotient ℚ[X] (Multiplicative (ZMod 2))) := fun hFine ↦ by
  obtain ⟨⟨ξ, hξ⟩, -⟩ := (isCategoricalModuli_orbitModuliToQuotient ℚ[X]
    (Multiplicative (ZMod 2))).isFineModuli_iff_exists_id_and_injective.mp hFine
  induction ξ using OrbitHom.ind with | _ s =>
  exact not_exists_section_projection_ratPoly_zmod2 ⟨s, hξ⟩

private lemma coeff_odd_eq_zero_of_mem_fixedPoints_ratPoly_zmod2 {f : ℚ[X]}
    (hf : f ∈ FixedPoints.subring ℚ[X] (Multiplicative (ZMod 2))) {n : ℕ} (hn : Odd n) :
    f.coeff n = 0 := by
  have hfix : eval₂RingHom (C : ℚ →+* ℚ[X]) (-X) f = f := by
    simpa only [zmod2_ofAdd_one_smul_ratPoly, coe_eval₂RingHom] using hf (Multiplicative.ofAdd 1)
  have hcoeff : ∀ q : ℚ[X], (eval₂RingHom (C : ℚ →+* ℚ[X]) (-X) q).coeff n = -q.coeff n :=
    fun q ↦ by
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ => rw [map_add, coeff_add, ih₁, ih₂, coeff_add, neg_add]
      | monomial k a =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, coe_eval₂RingHom, eval₂_C, eval₂_X]
        rcases Nat.even_or_odd k with heven | hodd
        · have hne : n ≠ k := fun hnk ↦ Nat.not_even_iff_odd.mpr hn (hnk.symm ▸ heven)
          rw [heven.neg_pow, coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h hne, neg_zero]
        · rw [hodd.neg_pow, mul_neg, coeff_neg, coeff_C_mul_X_pow]
  have h2 : -f.coeff n = f.coeff n := hcoeff f ▸ congrArg (fun p ↦ p.coeff n) hfix
  linarith

private lemma rat_sq_ne_two (r : ℚ) : r ^ 2 ≠ 2 := fun hr ↦ by
  have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
  have hnum_int : r.num ^ 2 = 2 * (r.den : ℤ) ^ 2 := by
    exact_mod_cast (by rw [(div_eq_iff hden).mp r.num_div_den, mul_pow, hr] :
      (r.num : ℚ) ^ 2 = 2 * (r.den : ℚ) ^ 2)
  have hnat : r.num.natAbs ^ 2 = 2 * r.den ^ 2 := by zify; simpa only [sq_abs] using hnum_int
  rcases Nat.prime_two.dvd_of_dvd_pow ⟨r.den ^ 2, hnat⟩ with ⟨k, hk⟩
  have hden2 : r.den ^ 2 = 2 * k ^ 2 := Nat.mul_left_cancel two_pos <| by
    calc 2 * r.den ^ 2 = r.num.natAbs ^ 2 := hnat.symm
      _ = 2 * (2 * k ^ 2) := by rw [hk]; ring
  have h1 : 2 ∣ Nat.gcd r.num.natAbs r.den :=
    Nat.dvd_gcd ⟨k, hk⟩ (Nat.prime_two.dvd_of_dvd_pow ⟨k ^ 2, hden2⟩)
  rw [r.reduced] at h1; omega

/-- **Non-surjectivity on `ℚ`-points**: `X^2 ↦ 2` lifts to no `ℚ`-point of `Spec ℚ[X]`. -/
theorem not_surjective_orbitModuliToQuotient_ratPoly_zmod2_spec_rat :
    ¬ Function.Surjective
        ((orbitModuliToQuotient ℚ[X] (Multiplicative (ZMod 2))).app
          (op (Spec (CommRingCat.of ℚ)))) := by
  intro hsurj
  let K := AlgebraicClosure ℚ
  have hdeg : ((X : K[X]) ^ 2 - C 2).degree ≠ 0 := by rw [degree_X_pow_sub_C two_pos 2]; decide
  obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root ((X : K[X]) ^ 2 - C 2) hdeg
  have hα2 : α ^ 2 = algebraMap ℚ K 2 := by
    rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hα_root; simpa using hα_root
  let ev : ℚ[X] →+* K := (aeval α).toRingHom
  let R := FixedPoints.subring ℚ[X] (Multiplicative (ZMod 2))
  have hev_mem : ∀ f : R, ev f.1 ∈ (algebraMap ℚ K).range := fun f ↦ by
    rw [f.1.as_sum_support_C_mul_X_pow, map_sum]
    refine Subring.sum_mem (algebraMap ℚ K).range fun n _ ↦ ?_
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hodd
    · refine ⟨f.1.coeff (m + m) * 2 ^ m, ?_⟩
      change algebraMap ℚ K (f.1.coeff (m + m) * 2 ^ m) =
        aeval α (C (f.1.coeff (m + m)) * X ^ (m + m))
      rw [_root_.map_mul (aeval α), _root_.map_pow (aeval α), aeval_C, aeval_X, ← two_mul,
        pow_mul, hα2, _root_.map_mul (algebraMap ℚ K), _root_.map_pow (algebraMap ℚ K)]
    · rw [coeff_odd_eq_zero_of_mem_fixedPoints_ratPoly_zmod2 f.2 hodd, C_0, zero_mul, map_zero]
      exact (algebraMap ℚ K).range.zero_mem
  let eℚ : ℚ ≃+* (algebraMap ℚ K).range := RingEquiv.ofBijective (algebraMap ℚ K).rangeRestrict
    ⟨fun _ _ hab ↦ (algebraMap ℚ K).injective (congrArg Subtype.val hab),
     (algebraMap ℚ K).rangeRestrict_surjective⟩
  let φ₀ : R →+* ℚ :=
    eℚ.symm.toRingHom.comp ((ev.comp R.subtype).codRestrict (algebraMap ℚ K).range hev_mem)
  have hφ₀_X2 : φ₀ ⟨X ^ 2, X_sq_mem_fixedPoints_ratPoly_zmod2⟩ = 2 := by
    apply (algebraMap ℚ K).injective
    have hev_X2 : ev (X ^ 2) = algebraMap ℚ K 2 := by
      change aeval α (X ^ 2 : ℚ[X]) = algebraMap ℚ K 2
      rw [_root_.map_pow (aeval α), aeval_X, hα2]
    exact (congrArg Subtype.val (eℚ.apply_symm_apply ((ev.comp R.subtype).codRestrict _ hev_mem
      ⟨X ^ 2, X_sq_mem_fixedPoints_ratPoly_zmod2⟩))).trans hev_X2
  obtain ⟨c, hc⟩ := hsurj (Spec.map (CommRingCat.ofHom φ₀))
  induction c using OrbitHom.ind with | _ x =>
  dsimp only [orbitModuliFunctor_obj, yoneda_obj_obj] at hc
  rw [orbitModuliToQuotient_app_mk, projection_def] at hc
  have hχ_comp : CommRingCat.ofHom (algebraMap R ℚ[X]) ≫ Spec.preimage x =
      CommRingCat.ofHom φ₀ := by
    rw [← Spec.preimage_map (CommRingCat.ofHom (algebraMap R ℚ[X])), ← Spec.preimage_comp, hc,
      Spec.preimage_map]
  have hχ_X2 : (Spec.preimage x).hom (X ^ 2) = 2 :=
    (congrArg (fun f : CommRingCat.of R ⟶ CommRingCat.of ℚ ↦
      f.hom ⟨X ^ 2, X_sq_mem_fixedPoints_ratPoly_zmod2⟩) hχ_comp).trans hφ₀_X2
  rw [map_pow] at hχ_X2
  exact rat_sq_ne_two ((Spec.preimage x).hom X) hχ_X2

/-- `[Nontrivial]` negative witness: the `ZMod 2` quotient is not `{Spec ℚ}`-coarse. -/
theorem not_isCoarseModuli_singleton_spec_rat_ratPoly_zmod2 :
    ¬ IsCoarseModuli (ObjectProperty.singleton (Spec (CommRingCat.of ℚ)))
        (orbitModuliFunctor ℚ[X] (Multiplicative (ZMod 2)))
        (orbitModuliToQuotient ℚ[X] (Multiplicative (ZMod 2))) := fun h ↦
  not_surjective_orbitModuliToQuotient_ratPoly_zmod2_spec_rat
    (h.bijective_app ((ObjectProperty.singleton_iff _ _).mpr rfl)).2

/-- `[Nontrivial]` negative witness: `Spec (CommRingCat.of ℚ)` is not `isSpecAlgClosedField`. -/
theorem not_isSpecAlgClosedField_spec_rat :
    ¬ isSpecAlgClosedField (Spec (CommRingCat.of ℚ)) := fun hℚ ↦
  not_surjective_orbitModuliToQuotient_ratPoly_zmod2_spec_rat
    (isCoarseModuli_orbitModuliToQuotient_ratPoly_zmod2.bijective_app hℚ).2

/-- `[Nontrivial]` negative witness: `Spec ℚ[X] ⟶ Spec ℚ` is not a categorical moduli map. -/
theorem not_isCategoricalModuli_yoneda_map_specAlgebraMap_ratPoly :
    ¬ IsCategoricalModuli (yoneda.obj (Spec (CommRingCat.of ℚ[X])))
        (yoneda.map (Spec.algebraMap ℚ ℚ[X])) := by
  intro hCat
  let e :=
    (isCategoricalModuli_id_yoneda (Spec (CommRingCat.of ℚ[X]))).isoOfIsCategoricalModuli hCat
  have he : e.hom = Spec.algebraMap ℚ ℚ[X] := Yoneda.fullyFaithful.map_injective <| by
    simpa only [Category.id_comp] using (isCategoricalModuli_id_yoneda
      (Spec (CommRingCat.of ℚ[X]))).comp_yoneda_map_isoOfIsCategoricalModuli_hom hCat
  have hiso : IsIso (Spec.algebraMap ℚ ℚ[X]) := he ▸ inferInstanceAs (IsIso e.hom)
  obtain ⟨q, hq⟩ := (isIso_SpecMap_iff.mp hiso).2 (X : ℚ[X])
  have h0 : (C (q : ℚ)).coeff 1 = (X : ℚ[X]).coeff 1 :=
    congrArg (fun p : ℚ[X] ↦ p.coeff 1) hq
  rw [coeff_C_of_ne_zero one_ne_zero, coeff_X_one] at h0
  exact zero_ne_one h0
end RatPolyWitnesses
end PaperLib.AlgebraicGeometry.AffineInvariantQuotient
