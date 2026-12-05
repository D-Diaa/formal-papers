module

public import PaperLib.Order.BooleanAlgebra.FreeAtomless
public import PaperLib.Order.BooleanAlgebra.StoneCategory
public import Mathlib.CategoryTheory.Limits.Shapes.StrongEpi
public import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Presentable.StrongGenerator
public import Mathlib.Order.Category.PartOrd

import PaperLib.Order.BooleanAlgebra.Quotient
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# Local Finite Presentability of Partial Orders and Boolean Algebras

Completeness, cocompleteness, forgetful limit and filtered-colimit preservation, morphism
characterizations, local finite presentability via single-object strong generators, and the finite
presentability classification (`Finite`) for `PartOrd.{u}` and `BoolAlg.{u}`, with concrete
`[Nontrivial]` witnesses.

## Main declarations

- `PartOrd.Sections`, `PartOrd.sectionsCone`, `PartOrd.isLimitSectionsCone`,
  `PartOrd.isLimitForgetSectionsCone`, `PartOrd.instHasLimitsOfSize`,
  `PartOrd.instPreservesLimitsOfSizeForget`: sections limits and forgetful limit preservation.
- `PartOrd.ColimitStep`, `PartOrd.ColimitPreorder`, `PartOrd.ColimitCarrier`,
  `PartOrd.colimitCocone`, `PartOrd.isColimitColimitCocone`, `PartOrd.instHasColimitsOfSize`:
  explicit colimits via antisymmetrization of reflexive-transitive closure.
- `PartOrd.FilteredColimits.Carrier`, `PartOrd.FilteredColimits.mk`,
  `PartOrd.FilteredColimits.mk_le_mk_iff`, `PartOrd.FilteredColimits.colimitCocone`,
  `PartOrd.FilteredColimits.colimitCoconeIsColimit`, `PartOrd.instPreservesFilteredColimitsOfSize`,
  `PartOrd.isColimit_le_iff_exists`, `PartOrd.isColimit_le_iff_exists'`: filtered colimits.
- `PartOrd.mono_iff_injective`, `PartOrd.instPreservesMonomorphismsForget`,
  `PartOrd.epi_iff_surjective`, `PartOrd.instPreservesEpimorphismsForget`,
  `PartOrd.strongEpi_iff_surjective_and_reflTransGen`, `PartOrd.isFinitelyPresentable_of_finite`,
  `PartOrd.isStrongGenerator_uliftFinTwo`, `PartOrd.instIsLocallyFinitelyPresentable`,
  `PartOrd.isFinitelyPresentable_iff_finite`: morphisms and local finite presentability.
- `BoolAlg.orderIsoOfBijective`, `BoolAlg.instReflectsIsomorphismsForget`,
  `BoolAlg.isIso_iff_bijective`, `BoolAlg.sectionsSubalgebra`, `BoolAlg.sectionsLimitCone`,
  `BoolAlg.instPreservesLimitsOfSizeForget`: isomorphism reflection and limits in `BoolAlg.{u}`.
- `BoolAlg.FilteredColimits.Carrier`, `BoolAlg.FilteredColimits.mk`,
  `BoolAlg.FilteredColimits.liftBinOp`, `BoolAlg.FilteredColimits.colimitCocone`,
  `BoolAlg.FilteredColimits.colimitCoconeIsColimit`, `BoolAlg.instPreservesFilteredColimitsOfSize`,
  `BoolAlg.instReflectsFilteredColimitsOfSize`: Boolean algebra structure on filtered colimits.
- `BoolAlg.forgetIsoCoyoneda`, `BoolAlg.instPreservesMonomorphismsForget`,
  `BoolAlg.mono_iff_injective`, `BoolAlg.strongEpi_iff_surjective`,
  `BoolAlg.isFinitelyPresentable_freePUnit`, `BoolAlg.isStrongGenerator_freePUnit`,
  `BoolAlg.instIsLocallyFinitelyPresentable`, `BoolAlg.isFinitelyPresentable_of_finite`,
  `BoolAlg.isFinitelyPresentable_iff_finite`: morphisms and local finite presentability.
- `PartOrd.instNontrivial`, `PartOrd.isFinitelyPresentable_uliftFinTwo`,
  `PartOrd.not_isFinitelyPresentable_uliftNat`, `PartOrd.DiscreteFinTwo`,
  `PartOrd.epi_and_not_strongEpi_discreteToFinTwo`, `BoolAlg.instNontrivial`,
  `BoolAlg.isFinitelyPresentable_freePUnit_nontrivial`,
  `BoolAlg.not_isFinitelyPresentable_freeNat`: concrete `[Nontrivial]` witnesses.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe w v u

private lemma concrete_filtered_lift_fun {C : Type*} [Category.{u} C]
    {FC : C → C → Type*} {CC : C → Type u} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
    [ConcreteCategory.{u} C FC] {J : Type u} [SmallCategory J]
    [Fact Cardinal.aleph0.{u}.IsRegular] [IsCardinalFiltered J Cardinal.aleph0.{u}]
    {F : J ⥤ C} {c : Cocone F} (hcT : IsColimit ((forget C).mapCocone c))
    {P : Type u} [Finite P] (g : P → ToType c.pt) :
    ∃ (j₁ : J) (f₁ : P → ToType (F.obj j₁)), ∀ p : P, c.ι.app j₁ (f₁ p) = g p := by
  choose j₀ y₀ hy₀ using fun p : P ↦ Types.jointly_surjective_of_isColimit hcT (g p)
  have hy₀' : ∀ p : P, c.ι.app (j₀ p) (y₀ p) = g p := hy₀
  let j₁ : J := IsCardinalFiltered.max j₀ ((hasCardinalLT_aleph0_iff P).2 inferInstance)
  refine ⟨j₁, fun p ↦ F.map (IsCardinalFiltered.toMax j₀ _ p) (y₀ p), fun p ↦ ?_⟩
  rw [← ConcreteCategory.comp_apply, c.w, hy₀']

private lemma concrete_filtered_eq_hom {C : Type*} [Category.{u} C]
    {FC : C → C → Type*} {CC : C → Type u} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
    [ConcreteCategory.{u} C FC] {J : Type u} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ C} {c : Cocone F} (hcT : IsColimit ((forget C).mapCocone c))
    {P : C} [Finite (ToType P)] {j : J} (f₁ f₂ : P ⟶ F.obj j)
    (hf : f₁ ≫ c.ι.app j = f₂ ≫ c.ι.app j) :
    ∃ (k : J) (u : j ⟶ k), f₁ ≫ F.map u = f₂ ≫ F.map u := by
  have hex : ∀ p : ToType P, ∃ (k : J) (u : j ⟶ k), F.map u (f₁ p) = F.map u (f₂ p) := fun p ↦ by
    have hfp : c.ι.app j (f₁ p) = c.ι.app j (f₂ p) := by
      simpa only [← ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom hf p
    exact (Types.FilteredColimit.isColimit_eq_iff' hcT (f₁ p) (f₂ p)).mp hfp
  choose k_p u_p hu_p using hex
  obtain ⟨k, fik, w_p, hw_p⟩ := IsFiltered.wideSpan u_p
  refine ⟨k, fik, ConcreteCategory.hom_ext _ _ fun p ↦ ?_⟩
  simp only [ConcreteCategory.comp_apply, ← hw_p p, F.map_comp]
  exact congrArg (F.map (w_p p)) (hu_p p)

/-! ### 1. Limits, Colimits, and Presentability in `PartOrd` -/

namespace PartOrd

section Limits

/-- Compatible sections of `F : J ⥤ PartOrd.{u}`, carrying the pointwise partial order. -/
abbrev Sections {J : Type v} [Category.{w} J] (F : J ⥤ PartOrd.{u}) : Type (max v u) :=
  { s : ∀ j : J, F.obj j // ∀ {i j : J} (f : i ⟶ j), F.map f (s i) = s j }

@[simp, grind =]
theorem sections_le_iff {J : Type v} [Category.{w} J] {F : J ⥤ PartOrd.{u}}
    (s t : Sections F) : s ≤ t ↔ ∀ j : J, s.1 j ≤ t.1 j := Iff.rfl

/-- Explicit limit cone for `F : J ⥤ PartOrd.{u}` on `PartOrd.Sections F`. -/
@[simps pt]
def sectionsCone {J : Type u} [Category.{w} J] (F : J ⥤ PartOrd.{u}) : Cone F where
  pt := PartOrd.of (Sections F)
  π.app j := PartOrd.ofHom ⟨fun s ↦ s.1 j, fun _ _ h ↦ h j⟩
  π.naturality _ _ f := PartOrd.ext fun s ↦ (s.2 f).symm

/-- Evaluation of the `j`-th projection of `PartOrd.sectionsCone F`. -/
@[grind =]
theorem sectionsCone_π_app_apply {J : Type u} [Category.{w} J] (F : J ⥤ PartOrd.{u})
    (j : J) (s : (sectionsCone F).pt) : (sectionsCone F).π.app j s = s.1 j := rfl

/-- `PartOrd.sectionsCone F` is a limit cone in `PartOrd.{u}`. -/
def isLimitSectionsCone {J : Type u} [Category.{w} J] (F : J ⥤ PartOrd.{u}) :
    IsLimit (sectionsCone F) where
  lift c := PartOrd.ofHom (X := c.pt) (Y := Sections F)
    ⟨fun x ↦ ⟨fun j ↦ c.π.app j x, fun f ↦ ConcreteCategory.congr_hom (c.w f) x⟩,
      fun _ _ hxy j ↦ (c.π.app j).hom.monotone hxy⟩
  fac _ _ := rfl
  uniq _ _ hm := PartOrd.ext fun x ↦
    Subtype.ext (funext fun j ↦ ConcreteCategory.congr_hom (hm j) x)

/-- Image of `PartOrd.sectionsCone F` under `forget PartOrd.{u}` is a limit cone in `Type u`. -/
def isLimitForgetSectionsCone {J : Type u} [Category.{w} J] (F : J ⥤ PartOrd.{u}) :
    IsLimit ((forget PartOrd.{u}).mapCone (sectionsCone F)) where
  lift c := TypeCat.ofHom fun x ↦
    (⟨fun j ↦ c.π.app j x, fun f ↦ ConcreteCategory.congr_hom (c.w f) x⟩ : Sections F)
  fac _ _ := rfl
  uniq _ _ hm := by ext x; exact Subtype.ext (funext fun j ↦ ConcreteCategory.congr_hom (hm j) x)

private instance instHasLimitsOfShapeSameUniv (J : Type u) [Category.{w} J] :
    HasLimitsOfShape J PartOrd.{u} where has_limit F := ⟨sectionsCone F, isLimitSectionsCone F⟩

/-- `PartOrd.{u}` has limits of every `u`-small diagram shape `J`. -/
instance instHasLimitsOfShape (J : Type v) [Category.{w} J] [Small.{u} J] :
    HasLimitsOfShape J PartOrd.{u} :=
  hasLimitsOfShape_of_equivalence (Shrink.equivalence.{u} J).symm

/-- `PartOrd.{u}` has all limits of size `{w, v}` whenever `UnivLE.{v, u}`. -/
instance instHasLimitsOfSize [UnivLE.{v, u}] : HasLimitsOfSize.{w, v} PartOrd.{u} where
  has_limits_of_shape _ _ := inferInstance

private noncomputable instance instPreservesLimitsOfShapeForgetSameUniv
    (J : Type u) [Category.{w} J] : PreservesLimitsOfShape J (forget PartOrd.{u}) where
  preservesLimit {F} :=
    preservesLimit_of_preserves_limit_cone (isLimitSectionsCone F) (isLimitForgetSectionsCone F)

/-- `forget PartOrd.{u}` preserves limits of every `u`-small diagram shape `J`. -/
noncomputable instance instPreservesLimitsOfShapeForget
    (J : Type v) [Category.{w} J] [Small.{u} J] : PreservesLimitsOfShape J (forget PartOrd.{u}) :=
  preservesLimitsOfShape_of_equiv (Shrink.equivalence.{u} J).symm (forget PartOrd.{u})

/-- `forget PartOrd.{u}` preserves limits of size `{w, v}` whenever `UnivLE.{v, u}`. -/
noncomputable instance instPreservesLimitsOfSizeForget [UnivLE.{v, u}] :
    PreservesLimitsOfSize.{w, v} (forget PartOrd.{u}) where
  preservesLimitsOfShape := inferInstance

end Limits

section Colimits

/-- Generating one-step relation on `Σ j : J, F.obj j` for colimits in `PartOrd.{u}`. -/
inductive ColimitStep {J : Type u} [Category.{w} J] (F : J ⥤ PartOrd.{u}) :
    (Σ j : J, F.obj j) → (Σ j : J, F.obj j) → Prop
  | le {j : J} {x y : F.obj j} (h : x ≤ y) : ColimitStep F ⟨j, x⟩ ⟨j, y⟩
  | map {j k : J} (u : j ⟶ k) (x : F.obj j) : ColimitStep F ⟨j, x⟩ ⟨k, F.map u x⟩
  | mapRev {j k : J} (u : j ⟶ k) (x : F.obj j) : ColimitStep F ⟨k, F.map u x⟩ ⟨j, x⟩

/-- Preorder wrapper on `Σ j : J, F.obj j` ordered by `Relation.ReflTransGen (ColimitStep F)`. -/
@[ext]
structure ColimitPreorder {J : Type u} [Category.{w} J] (F : J ⥤ PartOrd.{u}) : Type u where
  /-- Diagram vertex. -/
  idx : J
  /-- Element of `F.obj idx`. -/
  val : F.obj idx

/-- Preorder on `ColimitPreorder F` generated by `ColimitStep F`. -/
instance ColimitPreorder.instPreorder {J : Type u} [Category.{w} J] (F : J ⥤ PartOrd.{u}) :
    Preorder (ColimitPreorder F) where
  le a b := Relation.ReflTransGen (ColimitStep F) ⟨a.idx, a.val⟩ ⟨b.idx, b.val⟩
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans

/-- Carrier of the explicit colimit in `PartOrd.{u}`: antisymmetrization of `ColimitPreorder F`. -/
abbrev ColimitCarrier {J : Type u} [Category.{w} J] (F : J ⥤ PartOrd.{u}) : Type u :=
  Antisymmetrization (ColimitPreorder F) (· ≤ ·)

/-- Explicit colimit cocone for `F : J ⥤ PartOrd.{u}` with apex `PartOrd.of (ColimitCarrier F)`. -/
@[simps pt]
def colimitCocone {J : Type u} [Category.{w} J] (F : J ⥤ PartOrd.{u}) : Cocone F where
  pt := PartOrd.of (ColimitCarrier F)
  ι.app j := PartOrd.ofHom ⟨fun x ↦ toAntisymmetrization (· ≤ ·) ⟨j, x⟩,
    fun _ _ h ↦ toAntisymmetrization_mono (Relation.ReflTransGen.single (.le h))⟩
  ι.naturality _ _ u := PartOrd.ext fun x ↦ (toAntisymmetrization_eq _ _ _).mpr
    ⟨Relation.ReflTransGen.single (.mapRev u x), Relation.ReflTransGen.single (.map u x)⟩

/-- Evaluation of the `j`-th inclusion of `PartOrd.colimitCocone F`. -/
@[grind =]
theorem colimitCocone_ι_app_apply {J : Type u} [Category.{w} J] (F : J ⥤ PartOrd.{u})
    (j : J) (x : F.obj j) :
    (colimitCocone F).ι.app j x = toAntisymmetrization (· ≤ ·) ⟨j, x⟩ := rfl

/-- `PartOrd.colimitCocone F` is a colimit cocone in `PartOrd.{u}`. -/
def isColimitColimitCocone {J : Type u} [Category.{w} J] (F : J ⥤ PartOrd.{u}) :
    IsColimit (colimitCocone F) where
  desc s :=
    let hmono : ∀ {p q : Σ j : J, F.obj j},
        Relation.ReflTransGen (ColimitStep F) p q → s.ι.app p.1 p.2 ≤ s.ι.app q.1 q.2 := by
      intro p q h; induction h using Relation.ReflTransGen.head_induction_on with
      | refl => exact le_rfl
      | head hpq _ ih =>
        refine le_trans ?_ ih
        cases hpq with
        | le hle => exact (s.ι.app _).hom.monotone hle
        | map u x => exact (ConcreteCategory.congr_hom (s.w u) x) ▸ le_rfl
        | mapRev u x => exact (ConcreteCategory.congr_hom (s.w u) x).symm ▸ le_rfl
    PartOrd.ofHom
      { toFun := Quotient.lift (s := AntisymmRel.setoid (ColimitPreorder F) (· ≤ ·))
          (fun p ↦ s.ι.app p.idx p.val) fun _ _ hpq ↦ le_antisymm (hmono hpq.1) (hmono hpq.2)
        monotone' a b hab := by
          induction a using Quotient.inductionOn' with | h p =>
          induction b using Quotient.inductionOn' with | h q => exact hmono hab }
  fac _ _ := rfl
  uniq _ _ hm := PartOrd.ext fun x ↦ by
    induction x using Quotient.inductionOn' with
    | h p => exact ConcreteCategory.congr_hom (hm p.idx) p.val

private instance instHasColimitsOfShapeSameUniv (J : Type u) [Category.{w} J] :
    HasColimitsOfShape J PartOrd.{u} where
  has_colimit F := ⟨colimitCocone F, isColimitColimitCocone F⟩

/-- `PartOrd.{u}` has colimits of every `u`-small diagram shape `J`. -/
instance instHasColimitsOfShape (J : Type v) [Category.{w} J] [Small.{u} J] :
    HasColimitsOfShape J PartOrd.{u} :=
  hasColimitsOfShape_of_equivalence (Shrink.equivalence.{u} J).symm

/-- `PartOrd.{u}` has colimits of size `{w, v}` whenever `UnivLE.{v, u}`. -/
instance instHasColimitsOfSize [UnivLE.{v, u}] : HasColimitsOfSize.{w, v} PartOrd.{u} where
  has_colimits_of_shape _ _ := inferInstance

end Colimits

namespace FilteredColimits

section Construction

variable {J : Type u} [Category.{w} J] (F : J ⥤ PartOrd.{u})

/-- Carrier `(F ⋙ forget PartOrd.{u}).ColimitType` for the filtered colimit in `PartOrd.{u}`. -/
def Carrier : Type u := (F ⋙ forget PartOrd.{u}).ColimitType

/-- Canonical cocone map into `FilteredColimits.Carrier F`. -/
noncomputable def mk (j : J) (x : F.obj j) : Carrier F := (F ⋙ forget PartOrd.{u}).ιColimitType j x

lemma mk_surjective (x : Carrier F) : ∃ (j : J) (a : F.obj j), mk F j a = x :=
  (F ⋙ forget PartOrd.{u}).ιColimitType_jointly_surjective x

lemma mk_map {j k : J} (u : j ⟶ k) (x : F.obj j) : mk F k (F.map u x) = mk F j x :=
  (F ⋙ forget PartOrd.{u}).ιColimitType_map u x

variable [IsFiltered J]

/-- Relation on `Σ j, (F ⋙ forget PartOrd.{u}).obj j` expressing `F.map u₁ a ≤ F.map u₂ b`. -/
abbrev leRel (a b : Σ j : J, (F ⋙ forget PartOrd.{u}).obj j) : Prop :=
  ∃ (k : J) (u₁ : a.1 ⟶ k) (u₂ : b.1 ⟶ k),
    (F.map u₁ : F.obj a.1 → F.obj k) a.2 ≤ (F.map u₂ : F.obj b.1 → F.obj k) b.2

/-- Pointwise-at-a-common-stage partial order on `FilteredColimits.Carrier F`. -/
noncomputable instance instPartialOrderCarrier : PartialOrder (Carrier F) where
  le := Quot.lift₂ (leRel F)
    (fun a b b' ⟨f, hf⟩ ↦ propext ⟨fun ⟨k, u₁, u₂, hk⟩ ↦ by
      obtain ⟨s, α, β, hαβ⟩ := IsFiltered.span f u₂; have hf' : b'.2 = F.map f b.2 := hf
      have h1 : F.map α b'.2 = F.map (u₂ ≫ β) b.2 := by
        rw [hf', ← ConcreteCategory.comp_apply, ← F.map_comp, hαβ]
      refine ⟨s, u₁ ≫ β, α, ?_⟩; rw [h1, F.map_comp, ConcreteCategory.comp_apply,
        F.map_comp, ConcreteCategory.comp_apply]; exact (F.map β).hom.monotone hk,
      fun ⟨k, u₁, u₂, hk⟩ ↦ ⟨k, u₁, f ≫ u₂, by
        have hf' : b'.2 = F.map f b.2 := hf
        simpa only [F.map_comp, ConcreteCategory.comp_apply, ← hf'] using hk⟩⟩)
    (fun a a' b ⟨f, hf⟩ ↦ propext ⟨fun ⟨k, u₁, u₂, hk⟩ ↦ by
      obtain ⟨s, α, β, hαβ⟩ := IsFiltered.span f u₁; have hf' : a'.2 = F.map f a.2 := hf
      have h1 : F.map α a'.2 = F.map (u₁ ≫ β) a.2 := by
        rw [hf', ← ConcreteCategory.comp_apply, ← F.map_comp, hαβ]
      refine ⟨s, α, u₂ ≫ β, ?_⟩; rw [h1, F.map_comp, ConcreteCategory.comp_apply,
        F.map_comp, ConcreteCategory.comp_apply]; exact (F.map β).hom.monotone hk,
      fun ⟨k, u₁, u₂, hk⟩ ↦ ⟨k, f ≫ u₁, u₂, by
        have hf' : a'.2 = F.map f a.2 := hf
        simpa only [F.map_comp, ConcreteCategory.comp_apply, ← hf'] using hk⟩⟩)
  le_refl x := by obtain ⟨j, a, rfl⟩ := mk_surjective F x; exact ⟨j, 𝟙 j, 𝟙 j, le_rfl⟩
  le_trans x y z hxy hyz := by
    obtain ⟨j₁, x₁, rfl⟩ := mk_surjective F x; obtain ⟨j₂, x₂, rfl⟩ := mk_surjective F y
    obtain ⟨j₃, x₃, rfl⟩ := mk_surjective F z
    obtain ⟨k₁, u₁, u₂, h₁₂⟩ : leRel F ⟨j₁, x₁⟩ ⟨j₂, x₂⟩ := hxy
    obtain ⟨k₂, v₂, v₃, h₂₃⟩ : leRel F ⟨j₂, x₂⟩ ⟨j₃, x₃⟩ := hyz
    obtain ⟨k, w₁, w₂, hw⟩ := IsFiltered.span u₂ v₂
    have h1 : F.map (u₁ ≫ w₁) x₁ ≤ F.map (u₂ ≫ w₁) x₂ := by
      simpa only [F.map_comp, ConcreteCategory.comp_apply] using (F.map w₁).hom.monotone h₁₂
    have h2 : F.map (v₂ ≫ w₂) x₂ ≤ F.map (v₃ ≫ w₂) x₃ := by
      simpa only [F.map_comp, ConcreteCategory.comp_apply] using (F.map w₂).hom.monotone h₂₃
    exact ⟨k, u₁ ≫ w₁, v₃ ≫ w₂, h1.trans (hw ▸ h2)⟩
  le_antisymm x y hxy hyx := by
    obtain ⟨j₁, x₁, rfl⟩ := mk_surjective F x; obtain ⟨j₂, x₂, rfl⟩ := mk_surjective F y
    obtain ⟨k₁, u₁, u₂, h₁₂⟩ : leRel F ⟨j₁, x₁⟩ ⟨j₂, x₂⟩ := hxy
    obtain ⟨k₂, v₂, v₁, h₂₁⟩ : leRel F ⟨j₂, x₂⟩ ⟨j₁, x₁⟩ := hyx
    obtain ⟨s, α, β, hα, hβ⟩ := IsFiltered.bowtie u₁ v₁ u₂ v₂
    have hle1 : F.map (u₁ ≫ α) x₁ ≤ F.map (u₂ ≫ α) x₂ := by
      simpa only [F.map_comp, ConcreteCategory.comp_apply] using (F.map α).hom.monotone h₁₂
    have hle2 : F.map (u₂ ≫ α) x₂ ≤ F.map (u₁ ≫ α) x₁ := by
      rw [hα, hβ]
      simpa only [F.map_comp, ConcreteCategory.comp_apply] using (F.map β).hom.monotone h₂₁
    have heq : F.map (u₁ ≫ α) x₁ = F.map (u₂ ≫ α) x₂ := le_antisymm hle1 hle2
    exact (Functor.ιColimitType_eq_iff_of_isFiltered (F ⋙ forget PartOrd.{u}) x₁ x₂).mpr
      ⟨s, u₁ ≫ α, u₂ ≫ α, heq⟩

@[simp, grind =]
theorem mk_le_mk_iff {j₁ j₂ : J} (x₁ : F.obj j₁) (x₂ : F.obj j₂) :
    mk F j₁ x₁ ≤ mk F j₂ x₂ ↔
      ∃ (k : J) (u₁ : j₁ ⟶ k) (u₂ : j₂ ⟶ k), F.map u₁ x₁ ≤ F.map u₂ x₂ := by rfl

/-- Filtered colimit cocone in `PartOrd.{u}` whose carrier is `FilteredColimits.Carrier F`. -/
@[simps pt]
noncomputable def colimitCocone : Cocone F where
  pt := PartOrd.of (Carrier F)
  ι.app j := PartOrd.ofHom ⟨mk F j, fun _ _ h ↦ (mk_le_mk_iff F _ _).mpr ⟨j, 𝟙 j, 𝟙 j, by simpa⟩⟩
  ι.naturality _ _ u := PartOrd.ext fun x ↦ mk_map F u x

/-- Evaluation of the `j`-th inclusion of `PartOrd.FilteredColimits.colimitCocone F`. -/
@[grind =]
theorem colimitCocone_ι_app_apply (j : J) (x : F.obj j) :
    (colimitCocone F).ι.app j x = mk F j x := rfl

/-- `FilteredColimits.colimitCocone F` is a colimit cocone in `PartOrd.{u}`. -/
noncomputable def colimitCoconeIsColimit : IsColimit (colimitCocone F) where
  desc t := PartOrd.ofHom
    { toFun := (F ⋙ forget PartOrd.{u}).descColimitType
        ((F ⋙ forget PartOrd.{u}).coconeTypesEquiv.symm ((forget PartOrd.{u}).mapCocone t))
      monotone' x y hxy := by
        obtain ⟨j₁, x₁, rfl⟩ := mk_surjective F x; obtain ⟨j₂, x₂, rfl⟩ := mk_surjective F y
        obtain ⟨k, u₁, u₂, hk⟩ := (mk_le_mk_iff F x₁ x₂).mp hxy
        change t.ι.app j₁ x₁ ≤ t.ι.app j₂ x₂
        rw [← ConcreteCategory.congr_hom (t.w u₁) x₁, ← ConcreteCategory.congr_hom (t.w u₂) x₂]
        exact (t.ι.app k).hom.monotone hk }
  fac _ _ := rfl
  uniq _ _ hm := PartOrd.ext fun x ↦ by
    obtain ⟨j, a, rfl⟩ := mk_surjective F x; exact ConcreteCategory.congr_hom (hm j) a

/-- Image of `FilteredColimits.colimitCocone F` under `forget PartOrd.{u}` is a colimit cocone. -/
noncomputable def isColimitForgetColimitCocone :
    IsColimit ((forget PartOrd.{u}).mapCocone (colimitCocone F)) :=
  Types.FilteredColimit.isColimitOf (F ⋙ forget PartOrd.{u}) _
    (fun x ↦ by obtain ⟨j, a, rfl⟩ := mk_surjective F x; exact ⟨j, a, rfl⟩)
    (fun _ _ x₁ x₂ h ↦
      (Functor.ιColimitType_eq_iff_of_isFiltered (F ⋙ forget PartOrd.{u}) x₁ x₂).mp h)

end Construction

end FilteredColimits

private noncomputable instance instPreservesColimitsOfShapeFilteredSameUniv
    (J : Type u) [Category.{w} J] [IsFiltered J] :
    PreservesColimitsOfShape J (forget PartOrd.{u}) where
  preservesColimit {F} := preservesColimit_of_preserves_colimit_cocone
    (FilteredColimits.colimitCoconeIsColimit F) (FilteredColimits.isColimitForgetColimitCocone F)

/-- `forget PartOrd.{u}` preserves filtered colimits of size `{w, v}` whenever `UnivLE.{v, u}`. -/
noncomputable instance instPreservesFilteredColimitsOfSize [UnivLE.{v, u}] :
    PreservesFilteredColimitsOfSize.{w, v} (forget PartOrd.{u}) where
  preserves_filtered_colimits J _ _ := by
    have _ : IsFiltered (Shrink.{u} J) := IsFiltered.of_equivalence (Shrink.equivalence.{u} J)
    exact preservesColimitsOfShape_of_equiv (Shrink.equivalence.{u} J).symm (forget PartOrd.{u})

/-- Order characterization in any filtered colimit cocone `c` of a diagram `F : J ⥤ PartOrd.{u}`. -/
theorem isColimit_le_iff_exists {J : Type u} [Category.{w} J] [IsFiltered J]
    {F : J ⥤ PartOrd.{u}} {c : Cocone F} (hc : IsColimit c)
    {j₁ j₂ : J} (x₁ : F.obj j₁) (x₂ : F.obj j₂) :
    c.ι.app j₁ x₁ ≤ c.ι.app j₂ x₂ ↔
      ∃ (k : J) (u₁ : j₁ ⟶ k) (u₂ : j₂ ⟶ k), F.map u₁ x₁ ≤ F.map u₂ x₂ := by
  let e := IsColimit.coconePointUniqueUpToIso hc (FilteredColimits.colimitCoconeIsColimit F)
  have he : ∀ (j : J) (x : F.obj j), e.hom (c.ι.app j x) = FilteredColimits.mk F j x :=
    fun j x ↦ ConcreteCategory.congr_hom
      (IsColimit.comp_coconePointUniqueUpToIso_hom hc
        (FilteredColimits.colimitCoconeIsColimit F) j) x
  have hiff : c.ι.app j₁ x₁ ≤ c.ι.app j₂ x₂ ↔
      FilteredColimits.mk F j₁ x₁ ≤ FilteredColimits.mk F j₂ x₂ := by
    rw [← he j₁ x₁, ← he j₂ x₂]; refine ⟨fun h ↦ e.hom.hom.monotone h, fun h ↦ ?_⟩
    have hback := e.inv.hom.monotone h
    change (e.hom ≫ e.inv) (c.ι.app j₁ x₁) ≤ (e.hom ≫ e.inv) (c.ι.app j₂ x₂) at hback
    simpa [e.hom_inv_id] using hback
  exact hiff.trans (FilteredColimits.mk_le_mk_iff F x₁ x₂)

/-- Same-stage order characterization in a filtered colimit cocone `c` of `F : J ⥤ PartOrd.{u}`. -/
theorem isColimit_le_iff_exists' {J : Type u} [Category.{w} J] [IsFiltered J]
    {F : J ⥤ PartOrd.{u}} {c : Cocone F} (hc : IsColimit c) {j : J} (x₁ x₂ : F.obj j) :
    c.ι.app j x₁ ≤ c.ι.app j x₂ ↔ ∃ (k : J) (u : j ⟶ k), F.map u x₁ ≤ F.map u x₂ := by
  rw [isColimit_le_iff_exists hc]
  refine ⟨fun ⟨k, u₁, u₂, hk⟩ ↦ ?_, fun ⟨k, u, hk⟩ ↦ ⟨k, u, u, hk⟩⟩
  refine ⟨IsFiltered.coeq u₁ u₂, u₁ ≫ IsFiltered.coeqHom u₁ u₂, ?_⟩
  have hmon := (F.map (IsFiltered.coeqHom u₁ u₂)).hom.monotone hk
  simp only [← ConcreteCategory.comp_apply, ← F.map_comp] at hmon
  simpa [IsFiltered.coeq_condition u₁ u₂] using hmon

section Morphisms

private noncomputable def upperIndicator {α : Type u} [PartialOrder α] (strict : Bool) (m : α) :
    α →o ULift.{u} (Fin 2) := by
  classical
  exact
    { toFun := fun y ↦ if (if strict = true then m < y else m ≤ y) then ULift.up 1 else ULift.up 0
      monotone' := fun _ _ hy ↦ by
        cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs with h₁ h₂
        · exact le_rfl
        · exact False.elim (h₂ (h₁.trans hy))
        · exact Fin.zero_le _
        · exact le_rfl
        · exact le_rfl
        · exact False.elim (h₂ (lt_of_lt_of_le h₁ hy))
        · exact Fin.zero_le _
        · exact le_rfl }

/-- A morphism in `PartOrd.{u}` is monic if and only if its underlying function is injective. -/
theorem mono_iff_injective {X Y : PartOrd.{u}} (f : X ⟶ Y) : Mono f ↔ Function.Injective f := by
  refine ⟨fun _ x₁ x₂ hx ↦ ?_, ConcreteCategory.mono_of_injective f⟩
  let pt : PartOrd.{u} := PartOrd.of (ULift.{u} PUnit.{1})
  let g₁ : pt ⟶ X := PartOrd.ofHom ⟨fun _ ↦ x₁, fun _ _ _ ↦ le_rfl⟩
  let g₂ : pt ⟶ X := PartOrd.ofHom ⟨fun _ ↦ x₂, fun _ _ _ ↦ le_rfl⟩
  exact ConcreteCategory.congr_hom
    ((cancel_mono f).mp (PartOrd.ext fun _ ↦ hx : g₁ ≫ f = g₂ ≫ f)) (ULift.up PUnit.unit)

/-- `forget PartOrd.{u}` preserves monomorphisms. -/
instance instPreservesMonomorphismsForget : (forget PartOrd.{u}).PreservesMonomorphisms where
  preserves f hf := (mono_iff_injective f).mp hf |> (CategoryTheory.mono_iff_injective _).mpr

/-- A morphism in `PartOrd.{u}` is epic if and only if its underlying function is surjective. -/
theorem epi_iff_surjective {X Y : PartOrd.{u}} (f : X ⟶ Y) : Epi f ↔ Function.Surjective f := by
  classical
  refine ⟨fun _ m ↦ ?_, ConcreteCategory.epi_of_surjective f⟩
  by_contra hm
  let two : PartOrd.{u} := PartOrd.of (ULift.{u} (Fin 2))
  let p₁ : Y ⟶ two := PartOrd.ofHom (upperIndicator true m)
  let p₂ : Y ⟶ two := PartOrd.ofHom (upperIndicator false m)
  have hp : f ≫ p₁ = f ≫ p₂ := PartOrd.ext fun x ↦ by
    change (if m < f x then ULift.up (1 : Fin 2) else ULift.up 0) =
      if m ≤ f x then ULift.up 1 else ULift.up 0
    have hne : m ≠ f x := fun h ↦ hm ⟨x, h.symm⟩; simp [lt_iff_le_and_ne, hne]
  have hself := ConcreteCategory.congr_hom ((cancel_epi f).mp hp) m
  change (if m < m then ULift.up (1 : Fin 2) else ULift.up 0) =
    if m ≤ m then ULift.up 1 else ULift.up 0 at hself
  simp only [lt_irrefl, ↓reduceIte, le_refl] at hself
  exact absurd (congrArg ULift.down hself) (by decide)

/-- `forget PartOrd.{u}` preserves epimorphisms. -/
instance instPreservesEpimorphismsForget : (forget PartOrd.{u}).PreservesEpimorphisms where
  preserves f hf := (epi_iff_surjective f).mp hf |> (CategoryTheory.epi_iff_surjective _).mpr

private lemma le_of_reflTransGen_pushforward {A B : PartOrd.{u}} (e : A ⟶ B) {b b' : B}
    (h : Relation.ReflTransGen
      (fun x y ↦ ∃ a₁ a₂ : A, e a₁ = x ∧ e a₂ = y ∧ a₁ ≤ a₂) b b') : b ≤ b' := by
  refine Relation.ReflTransGen.head_induction_on h le_rfl ?_
  rintro x y ⟨a₁, a₂, rfl, rfl, ha⟩ _ ih; exact (e.hom.monotone ha).trans ih

private structure RelCarrier (α : Type u) : Type u where val : α

/-- A morphism `e : A ⟶ B` in `PartOrd.{u}` is a strong epimorphism if and only if it is
surjective and the order on `B` is the reflexive-transitive closure of the direct-image order from
`A`. -/
theorem strongEpi_iff_surjective_and_reflTransGen {A B : PartOrd.{u}} (e : A ⟶ B) :
    StrongEpi e ↔ Function.Surjective e ∧ ∀ b b' : B, b ≤ b' ↔
      Relation.ReflTransGen (fun x y ↦ ∃ a₁ a₂ : A, e a₁ = x ∧ e a₂ = y ∧ a₁ ≤ a₂) b b' := by
  let R : B → B → Prop := fun x y ↦ ∃ a₁ a₂ : A, e a₁ = x ∧ e a₂ = y ∧ a₁ ≤ a₂
  constructor
  · intro he
    refine ⟨(epi_iff_surjective e).mp StrongEpi.epi, fun b b' ↦
      ⟨fun hbb' ↦ ?_, le_of_reflTransGen_pushforward e⟩⟩
    let instPO : PartialOrder (RelCarrier B) :=
      { le := fun x y ↦ Relation.ReflTransGen R x.val y.val
        lt := fun x y ↦ Relation.ReflTransGen R x.val y.val ∧ ¬ Relation.ReflTransGen R y.val x.val
        le_refl := fun _ ↦ Relation.ReflTransGen.refl
        le_trans := fun _ _ _ ↦ Relation.ReflTransGen.trans
        lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl
        le_antisymm := fun x y h₁ h₂ ↦ by
          cases x; cases y; exact congrArg RelCarrier.mk
            (le_antisymm (le_of_reflTransGen_pushforward e h₁)
              (le_of_reflTransGen_pushforward e h₂)) }
    let X : PartOrd.{u} := @PartOrd.of (RelCarrier B) instPO
    let z : X ⟶ B := PartOrd.ofHom (X := RelCarrier B) (Y := B)
      ⟨RelCarrier.val, fun _ _ h ↦ le_of_reflTransGen_pushforward e h⟩
    have hz_mono : Mono z :=
      (mono_iff_injective z).mpr fun x y h ↦ by cases x; cases y; cases h; rfl
    let u : A ⟶ X := PartOrd.ofHom (X := A) (Y := RelCarrier B)
      ⟨fun a ↦ ⟨e a⟩, fun a₁ a₂ ha ↦ Relation.ReflTransGen.single ⟨a₁, a₂, rfl, rfl, ha⟩⟩
    have hsq : CommSq u e z (𝟙 B) := ⟨PartOrd.ext fun _ ↦ rfl⟩
    let ℓ : B ⟶ X := hsq.lift
    have hℓ_id : ∀ x : B, (ℓ x).val = x := fun x ↦ ConcreteCategory.congr_hom hsq.fac_right x
    have hℓ_mono : Relation.ReflTransGen R (ℓ b).val (ℓ b').val :=
      @OrderHom.monotone B (RelCarrier B) B.str.toPreorder instPO.toPreorder ℓ.hom b b' hbb'
    simpa only [hℓ_id] using hℓ_mono
  · rintro ⟨he, hrel⟩
    have _ : Epi e := (epi_iff_surjective e).mpr he
    refine StrongEpi.mk' fun X Y z hz u v sq ↦ ?_
    have hz_inj : Function.Injective z := (mono_iff_injective z).mp hz
    let ℓFun : B → X := fun b ↦ u (he b).choose
    have hℓ_right : ∀ b : B, z (ℓFun b) = v b := fun b ↦ by
      dsimp [ℓFun]
      rw [← ConcreteCategory.comp_apply, sq.w, ConcreteCategory.comp_apply, (he b).choose_spec]
    have hℓ_left : ∀ a : A, ℓFun (e a) = u a := fun a ↦ hz_inj <| by
      rw [hℓ_right, ← ConcreteCategory.comp_apply, ← sq.w, ConcreteCategory.comp_apply]
    have hℓ_mono : Monotone ℓFun := fun b b' hbb' ↦ by
      refine Relation.ReflTransGen.head_induction_on ((hrel b b').mp hbb') le_rfl ?_
      rintro x y ⟨a₁, a₂, rfl, rfl, ha⟩ _ ih
      have hmid : u a₁ ≤ u a₂ := u.hom.monotone ha
      exact (le_of_eq_of_le (hℓ_left a₁) (hmid.trans (hℓ_left a₂).symm.le)).trans ih
    exact CommSq.HasLift.mk' ⟨PartOrd.ofHom ⟨ℓFun, hℓ_mono⟩, PartOrd.ext hℓ_left,
      PartOrd.ext hℓ_right⟩

end Morphisms

section Presentability

/-- Every finite partial order is finitely presentable in `PartOrd.{u}`. -/
theorem isFinitelyPresentable_of_finite (P : PartOrd.{u}) [Finite P] :
    IsFinitelyPresentable.{u} P := by
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  refine IsCardinalPresentable.mk fun J _ _ F c hc ↦ ?_
  have _ : IsFiltered J := isFiltered_of_isCardinalFiltered J Cardinal.aleph0.{u}
  have hcT : IsColimit ((forget PartOrd.{u}).mapCocone c) :=
    isColimitOfPreserves (forget PartOrd.{u}) hc
  refine ⟨fun g ↦ ?_, fun _ f₁ f₂ hf ↦ concrete_filtered_eq_hom hcT f₁ f₂ hf⟩
  obtain ⟨j₁, f₁, hf₁⟩ := concrete_filtered_lift_fun hcT (fun p : P ↦ g p)
  let E : Type u := { pq : P × P // pq.1 ≤ pq.2 }; have _ : Finite E := inferInstance
  have hex : ∀ e : E, ∃ (k : J) (u : j₁ ⟶ k), F.map u (f₁ e.1.1) ≤ F.map u (f₁ e.1.2) :=
    fun e ↦ (isColimit_le_iff_exists' hc (f₁ e.1.1) (f₁ e.1.2)).mp
      (by rw [hf₁, hf₁]; exact g.hom.monotone e.2)
  choose k_e u_e hu_e using hex; obtain ⟨k, fik, w_e, hw_e⟩ := IsFiltered.wideSpan u_e
  refine ⟨k, PartOrd.ofHom ⟨fun p ↦ F.map fik (f₁ p), fun p q hpq ↦ ?_⟩, ?_⟩
  · let e : E := ⟨(p, q), hpq⟩; rw [← hw_e e]
    simpa only [F.map_comp, ConcreteCategory.comp_apply] using
      (F.map (w_e e)).hom.monotone (hu_e e)
  · ext p; change c.ι.app k (F.map fik (f₁ p)) = g p; rw [← ConcreteCategory.comp_apply, c.w, hf₁]

/-- The two-element linear order `PartOrd.of (ULift.{u} (Fin 2))` is a single-object strong
generator of `PartOrd.{u}`. -/
theorem isStrongGenerator_uliftFinTwo :
    (ObjectProperty.singleton (PartOrd.of (ULift.{u} (Fin 2)))).IsStrongGenerator := by
  let two : PartOrd.{u} := PartOrd.of (ULift.{u} (Fin 2))
  rw [ObjectProperty.isStrongGenerator_iff]
  refine ⟨fun X Y f g h ↦ PartOrd.ext fun x ↦ ?_, fun X Y i _ hi ↦ ?_⟩
  · let constX : two ⟶ X := PartOrd.ofHom ⟨fun _ ↦ x, fun _ _ _ ↦ le_rfl⟩
    exact ConcreteCategory.congr_hom
      (h two (ObjectProperty.singleton_iff _ _ |>.mpr rfl) constX) (ULift.up 0)
  · have hi_inj : Function.Injective i := (mono_iff_injective i).mp inferInstance
    have hi_surj : Function.Surjective i := fun y ↦ by
      let constY : two ⟶ Y := PartOrd.ofHom ⟨fun _ ↦ y, fun _ _ _ ↦ le_rfl⟩
      obtain ⟨f, hf⟩ := hi two (ObjectProperty.singleton_iff _ _ |>.mpr rfl) constY
      exact ⟨f (ULift.up 0), ConcreteCategory.congr_hom hf (ULift.up 0)⟩
    have hi_rel : ∀ x₁ x₂ : X, i x₁ ≤ i x₂ → x₁ ≤ x₂ := fun x₁ x₂ hle ↦ by
      let g : two ⟶ Y := PartOrd.ofHom
        { toFun t := if t.down = 0 then i x₁ else i x₂
          monotone' t₁ t₂ ht := by
            dsimp only; split_ifs with h₁ h₂
            · exact le_rfl
            · exact hle
            · exfalso; have ht' : t₁.down ≤ t₂.down := ht; omega
            · exact le_rfl }
      obtain ⟨f, hf⟩ := hi two (ObjectProperty.singleton_iff _ _ |>.mpr rfl) g
      have hx₁ : f (ULift.up 0) = x₁ := hi_inj (ConcreteCategory.congr_hom hf (ULift.up 0))
      have hx₂ : f (ULift.up 1) = x₂ := hi_inj (ConcreteCategory.congr_hom hf (ULift.up 1))
      rw [← hx₁, ← hx₂]; exact f.hom.monotone (ULift.down_le.mp (by decide : (0 : Fin 2) ≤ 1))
    let e : X ≃o Y :=
      { toEquiv := Equiv.ofBijective i ⟨hi_inj, hi_surj⟩
        map_rel_iff' := ⟨fun h ↦ hi_rel _ _ h, fun h ↦ i.hom.monotone h⟩ }
    have he : (PartOrd.Iso.mk e).hom = i := PartOrd.ext fun _ ↦ rfl
    exact he ▸ (PartOrd.Iso.mk e).isIso_hom

/-- `PartOrd.{u}` is locally finitely presentable. -/
instance instIsLocallyFinitelyPresentable : IsLocallyFinitelyPresentable.{u} PartOrd.{u} := by
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  change IsCardinalLocallyPresentable.{u} PartOrd.{u} Cardinal.aleph0.{u}
  rw [IsCardinalLocallyPresentable.iff_exists_isStrongGenerator]
  refine ⟨ObjectProperty.singleton (PartOrd.of (ULift.{u} (Fin 2))), inferInstance,
    isStrongGenerator_uliftFinTwo, ?_⟩
  simp only [ObjectProperty.singleton_le_iff, isCardinalPresentable_iff]
  exact isFinitelyPresentable_of_finite (PartOrd.of (ULift.{u} (Fin 2)))

/-- `PartOrd.{u}` is locally presentable. -/
instance instIsLocallyPresentable : IsLocallyPresentable.{u} PartOrd.{u} :=
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  ⟨Cardinal.aleph0.{u}, inferInstance, inferInstance⟩

private def finSubposetDiagram (P : PartOrd.{u}) : Finset P ⥤ PartOrd.{u} where
  obj s := PartOrd.of ↥(s : Set P)
  map h := PartOrd.ofHom ⟨Set.inclusion (Finset.coe_subset.mpr (leOfHom h)), fun _ _ hxy ↦ hxy⟩
  map_id _ := PartOrd.ext fun _ ↦ rfl; map_comp _ _ := PartOrd.ext fun _ ↦ rfl

private def finSubposetCocone (P : PartOrd.{u}) : Cocone (finSubposetDiagram P) where
  pt := P
  ι := { app _ := PartOrd.ofHom ⟨Subtype.val, fun _ _ hxy ↦ hxy⟩, naturality _ _ _ := rfl }

private def isColimitFinSubposetCocone (P : PartOrd.{u}) : IsColimit (finSubposetCocone P) where
  desc s := PartOrd.ofHom
    { toFun p := s.ι.app {p} ⟨p, Finset.mem_singleton_self p⟩
      monotone' p q hpq := by
        classical
        let spq : Finset P := {p, q}
        have hp_le : ({p} : Finset P) ≤ spq :=
          Finset.singleton_subset_iff.mpr (Finset.mem_insert_self p {q})
        have hq_le : ({q} : Finset P) ≤ spq :=
          Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
        have hp_eq := (ConcreteCategory.congr_hom (s.w (homOfLE hp_le))
          ⟨p, Finset.mem_singleton_self p⟩).symm
        have hq_eq := (ConcreteCategory.congr_hom (s.w (homOfLE hq_le))
          ⟨q, Finset.mem_singleton_self q⟩).symm
        dsimp only at hp_eq hq_eq ⊢; rw [hp_eq, hq_eq]; exact (s.ι.app spq).hom.monotone hpq }
  fac s t := PartOrd.ext fun x ↦ (ConcreteCategory.congr_hom
    (s.w (homOfLE (Finset.singleton_subset_iff.mpr x.2))) ⟨x.1, Finset.mem_singleton_self x.1⟩).symm
  uniq s m hm := PartOrd.ext fun p ↦
    ConcreteCategory.congr_hom (hm {p}) ⟨p, Finset.mem_singleton_self p⟩

/-- A partial order `P` is finitely presentable in `PartOrd.{u}` if and only if `P` is finite. -/
theorem isFinitelyPresentable_iff_finite (P : PartOrd.{u}) :
    IsFinitelyPresentable.{u} P ↔ Finite P := by
  refine ⟨fun hP ↦ ?_, fun _ ↦ isFinitelyPresentable_of_finite P⟩
  obtain ⟨s, f, hf⟩ := IsFinitelyPresentable.exists_hom_of_isColimit
    (isColimitFinSubposetCocone P) (𝟙 P)
  let g : P →o ↥(s : Set P) := f.hom
  exact Finite.of_injective
    (fun p : P ↦ (⟨p, by
      have hp : (g p : P) = p := ConcreteCategory.congr_hom hf p; exact hp ▸ (g p).2⟩ : s))
    fun _ _ h ↦ congrArg Subtype.val h

end Presentability

end PartOrd

/-! ### 2. Limits, Filtered Colimits, Morphisms, and Presentability in `BoolAlg` -/

namespace BoolAlg

section Isomorphisms

/-- A bijective morphism in `BoolAlg.{u}` induces an order isomorphism `X ≃o Y`. -/
noncomputable def orderIsoOfBijective {X Y : BoolAlg.{u}} (f : X ⟶ Y)
    (hf : Function.Bijective f) : X ≃o Y where
  toEquiv := Equiv.ofBijective f hf
  map_rel_iff' {x y} := by
    calc f x ≤ f y ↔ f x ⊓ f y = f x := inf_eq_left.symm
      _ ↔ f (x ⊓ y) = f x := by rw [map_inf]
      _ ↔ x ⊓ y = x := hf.injective.eq_iff
      _ ↔ x ≤ y := inf_eq_left

@[simp, grind =]
theorem orderIsoOfBijective_apply {X Y : BoolAlg.{u}} (f : X ⟶ Y)
    (hf : Function.Bijective f) (x : X) : orderIsoOfBijective f hf x = f x := rfl

@[simp, grind =]
theorem orderIsoOfBijective_symm_apply {X Y : BoolAlg.{u}} (f : X ⟶ Y)
    (hf : Function.Bijective f) (x : X) :
    (orderIsoOfBijective f hf).symm (f x) = x := (orderIsoOfBijective f hf).symm_apply_apply x

/-- `forget BoolAlg.{u}` reflects isomorphisms. -/
instance instReflectsIsomorphismsForget : (forget BoolAlg.{u}).ReflectsIsomorphisms where
  reflects {X Y} f hf := by
    rw [CategoryTheory.isIso_iff_bijective] at hf
    have hhom : (Iso.mk (orderIsoOfBijective f hf)).hom = f := BoolAlg.ext fun _ ↦ rfl
    exact hhom ▸ (Iso.mk (orderIsoOfBijective f hf)).isIso_hom

/-- A morphism in `BoolAlg.{u}` is an isomorphism if and only if its underlying function is
bijective. -/
theorem isIso_iff_bijective {X Y : BoolAlg.{u}} (f : X ⟶ Y) : IsIso f ↔ Function.Bijective f := by
  rw [← isIso_iff_of_reflects_iso f (forget BoolAlg.{u}), CategoryTheory.isIso_iff_bijective]; rfl

end Isomorphisms

section Limits

/-- Compatible sections of `F : J ⥤ BoolAlg.{u}` as a `BooleanSubalgebra` of `∀ j, F.obj j`. -/
def sectionsSubalgebra {J : Type v} [Category.{w} J] (F : J ⥤ BoolAlg.{u}) :
    BooleanSubalgebra (∀ j, F.obj j) where
  carrier := { s : ∀ j, F.obj j | ∀ {i j : J} (f : i ⟶ j), F.map f (s i) = s j }
  bot_mem' {_ _} f := map_bot (F.map f).hom
  compl_mem' := by
    intro s hs i j f; exact (map_compl' (F.map f).hom (s i)).trans (congrArg Compl.compl (hs f))
  supClosed' := by
    intro s hs t ht i j f
    exact (map_sup (F.map f).hom (s i) (t i)).trans (congrArg₂ (· ⊔ ·) (hs f) (ht f))
  infClosed' := by
    intro s hs t ht i j f
    exact (map_inf (F.map f).hom (s i) (t i)).trans (congrArg₂ (· ⊓ ·) (hs f) (ht f))

@[simp, grind =]
theorem mem_sectionsSubalgebra {J : Type v} [Category.{w} J] {F : J ⥤ BoolAlg.{u}}
    {s : ∀ j, F.obj j} :
    s ∈ sectionsSubalgebra F ↔ ∀ {i j : J} (f : i ⟶ j), F.map f (s i) = s j := by
  constructor <;> exact fun h _ _ f ↦ h f

@[simp, grind =]
theorem coe_sectionsSubalgebra {J : Type v} [Category.{w} J] (F : J ⥤ BoolAlg.{u}) :
    (sectionsSubalgebra F : Set (∀ j, F.obj j)) = (F ⋙ forget BoolAlg.{u}).sections := by
  ext s; exact mem_sectionsSubalgebra

/-- Explicit compatible-sections limit cone for `F : J ⥤ BoolAlg.{u}`. -/
@[simps pt]
def sectionsLimitCone {J : Type u} [Category.{w} J] (F : J ⥤ BoolAlg.{u}) : Cone F where
  pt := BoolAlg.of ↥(sectionsSubalgebra F)
  π.app j := BoolAlg.ofHom
    { toFun s := s.1 j
      map_sup' _ _ := rfl, map_inf' _ _ := rfl, map_top' := rfl, map_bot' := rfl }
  π.naturality _ _ f := BoolAlg.ext fun s ↦ (mem_sectionsSubalgebra.mp s.2 f).symm

/-- Evaluation of the `j`-th projection of `BoolAlg.sectionsLimitCone F`. -/
@[grind =]
theorem sectionsLimitCone_π_app_apply {J : Type u} [Category.{w} J] (F : J ⥤ BoolAlg.{u})
    (j : J) (s : (sectionsLimitCone F).pt) : (sectionsLimitCone F).π.app j s = s.1 j := rfl

/-- `BoolAlg.sectionsLimitCone F` is a limit cone in `BoolAlg.{u}`. -/
def isLimitSectionsLimitCone {J : Type u} [Category.{w} J] (F : J ⥤ BoolAlg.{u}) :
    IsLimit (sectionsLimitCone F) where
  lift c := BoolAlg.ofHom
    { toFun x := ⟨fun j ↦ c.π.app j x,
        mem_sectionsSubalgebra.mpr fun f ↦ ConcreteCategory.congr_hom (c.w f) x⟩
      map_sup' _ _ := Subtype.ext (funext fun j ↦ map_sup (c.π.app j).hom _ _)
      map_inf' _ _ := Subtype.ext (funext fun j ↦ map_inf (c.π.app j).hom _ _)
      map_top' := Subtype.ext (funext fun j ↦ map_top (c.π.app j).hom)
      map_bot' := Subtype.ext (funext fun j ↦ map_bot (c.π.app j).hom) }
  fac _ _ := rfl
  uniq _ _ hm := BoolAlg.ext fun x ↦
    Subtype.ext (funext fun j ↦ ConcreteCategory.congr_hom (hm j) x)

/-- Image of `BoolAlg.sectionsLimitCone F` under `forget BoolAlg.{u}` is a limit cone. -/
def isLimitForgetSectionsLimitCone {J : Type u} [Category.{w} J] (F : J ⥤ BoolAlg.{u}) :
    IsLimit ((forget BoolAlg.{u}).mapCone (sectionsLimitCone F)) where
  lift c := TypeCat.ofHom fun x ↦
    (⟨fun j ↦ c.π.app j x,
      mem_sectionsSubalgebra.mpr fun f ↦ ConcreteCategory.congr_hom (c.w f) x⟩ :
      ↥(sectionsSubalgebra F))
  fac _ _ := rfl
  uniq _ _ hm := by ext x; exact Subtype.ext (funext fun j ↦ ConcreteCategory.congr_hom (hm j) x)

private noncomputable instance instPreservesLimitsOfShapeForgetSameUniv
    (J : Type u) [Category.{w} J] : PreservesLimitsOfShape J (forget BoolAlg.{u}) where
  preservesLimit {F} :=
    preservesLimit_of_preserves_limit_cone (isLimitSectionsLimitCone F)
      (isLimitForgetSectionsLimitCone F)

/-- `forget BoolAlg.{u}` preserves limits of every `u`-small diagram shape `J`. -/
noncomputable instance instPreservesLimitsOfShapeForget
    (J : Type v) [Category.{w} J] [Small.{u} J] : PreservesLimitsOfShape J (forget BoolAlg.{u}) :=
  preservesLimitsOfShape_of_equiv (Shrink.equivalence.{u} J).symm (forget BoolAlg.{u})

/-- `forget BoolAlg.{u}` preserves limits of size `{w, v}` whenever `UnivLE.{v, u}`. -/
noncomputable instance instPreservesLimitsOfSizeForget [UnivLE.{v, u}] :
    PreservesLimitsOfSize.{w, v} (forget BoolAlg.{u}) where
  preservesLimitsOfShape := inferInstance

end Limits

namespace FilteredColimits

section Construction

variable {J : Type u} [Category.{w} J] (F : J ⥤ BoolAlg.{u})

/-- Carrier `(F ⋙ forget BoolAlg.{u}).ColimitType` for the filtered colimit in `BoolAlg.{u}`. -/
def Carrier : Type u := (F ⋙ forget BoolAlg.{u}).ColimitType

/-- Canonical cocone map into `BoolAlg.FilteredColimits.Carrier F`. -/
noncomputable def mk (j : J) (x : F.obj j) : Carrier F := (F ⋙ forget BoolAlg.{u}).ιColimitType j x

lemma mk_surjective (x : Carrier F) : ∃ (j : J) (a : F.obj j), mk F j a = x :=
  (F ⋙ forget BoolAlg.{u}).ιColimitType_jointly_surjective x

lemma mk_map {j k : J} (u : j ⟶ k) (x : F.obj j) : mk F k (F.map u x) = mk F j x :=
  (F ⋙ forget BoolAlg.{u}).ιColimitType_map u x

variable [IsFiltered J]

/-- Generic well-defined binary operation on `BoolAlg.FilteredColimits.Carrier F` lifted from a
natural family of levelwise binary operations. -/
noncomputable def liftBinOp (op : ∀ j : J, F.obj j → F.obj j → F.obj j)
    (hop : ∀ {j k : J} (u : j ⟶ k) (x y : F.obj j),
      F.map u (op j x y) = op k (F.map u x) (F.map u y))
    (x y : Carrier F) : Carrier F := by
  refine Quot.lift₂
    (fun (a b : Σ j : J, F.obj j) ↦ mk F (IsFiltered.max a.1 b.1)
      (op (IsFiltered.max a.1 b.1)
        (F.map (IsFiltered.leftToMax a.1 b.1) a.2) (F.map (IsFiltered.rightToMax a.1 b.1) b.2)))
    ?_ ?_ x y
  · intro a b b' ⟨f, hf⟩
    obtain ⟨s, α, β, γ, h₁, h₂, h₃⟩ := IsFiltered.tulip
      (IsFiltered.rightToMax a.1 b.1) (IsFiltered.leftToMax a.1 b.1)
      (IsFiltered.leftToMax a.1 b'.1) (IsFiltered.rightToMax a.1 b'.1) f (𝟙 b'.1)
    apply Functor.ιColimitType_eq_of_map_eq_map (F ⋙ forget BoolAlg.{u}) _ _ α γ
    change F.map α _ = F.map γ _
    have ha : F.map (IsFiltered.leftToMax a.1 b.1 ≫ α) a.2 =
        F.map (IsFiltered.leftToMax a.1 b'.1 ≫ γ) a.2 := by rw [h₂]
    have hb : F.map (IsFiltered.rightToMax a.1 b.1 ≫ α) b.2 =
        F.map (IsFiltered.rightToMax a.1 b'.1 ≫ γ) b'.2 := by
      rw [h₁, h₃, Category.id_comp, F.map_comp, ConcreteCategory.comp_apply, hf]; rfl
    simpa only [hop, F.map_comp, ConcreteCategory.comp_apply] using congrArg₂ (op s) ha hb
  · intro a a' b ⟨f, hf⟩
    obtain ⟨s, α, β, γ, h₁, h₂, h₃⟩ := IsFiltered.tulip
      (IsFiltered.leftToMax a.1 b.1) (IsFiltered.rightToMax a.1 b.1)
      (IsFiltered.rightToMax a'.1 b.1) (IsFiltered.leftToMax a'.1 b.1) f (𝟙 a'.1)
    apply Functor.ιColimitType_eq_of_map_eq_map (F ⋙ forget BoolAlg.{u}) _ _ α γ
    change F.map α _ = F.map γ _
    have ha : F.map (IsFiltered.leftToMax a.1 b.1 ≫ α) a.2 =
        F.map (IsFiltered.leftToMax a'.1 b.1 ≫ γ) a'.2 := by
      rw [h₁, h₃, Category.id_comp, F.map_comp, ConcreteCategory.comp_apply, hf]; rfl
    have hb : F.map (IsFiltered.rightToMax a.1 b.1 ≫ α) b.2 =
        F.map (IsFiltered.rightToMax a'.1 b.1 ≫ γ) b.2 := by rw [h₂]
    simpa only [hop, F.map_comp, ConcreteCategory.comp_apply] using congrArg₂ (op s) ha hb

theorem liftBinOp_mk_eq (op : ∀ j : J, F.obj j → F.obj j → F.obj j)
    (hop : ∀ {j k : J} (u : j ⟶ k) (x y : F.obj j),
      F.map u (op j x y) = op k (F.map u x) (F.map u y))
    {j₁ j₂ k : J} (x : F.obj j₁) (y : F.obj j₂) (u₁ : j₁ ⟶ k) (u₂ : j₂ ⟶ k) :
    liftBinOp F op hop (mk F j₁ x) (mk F j₂ y) = mk F k (op k (F.map u₁ x) (F.map u₂ y)) := by
  obtain ⟨s, α, β, h₁, h₂⟩ := IsFiltered.bowtie
    (IsFiltered.leftToMax j₁ j₂) u₁ (IsFiltered.rightToMax j₁ j₂) u₂
  apply Functor.ιColimitType_eq_of_map_eq_map (F ⋙ forget BoolAlg.{u}) _ _ α β
  change F.map α _ = F.map β _; simp only [hop, ← ConcreteCategory.comp_apply, ← F.map_comp, h₁, h₂]

@[simp, grind =]
theorem liftBinOp_mk_same (op : ∀ j : J, F.obj j → F.obj j → F.obj j)
    (hop : ∀ {j k : J} (u : j ⟶ k) (x y : F.obj j),
      F.map u (op j x y) = op k (F.map u x) (F.map u y))
    {j : J} (x y : F.obj j) : liftBinOp F op hop (mk F j x) (mk F j y) = mk F j (op j x y) := by
  simpa using liftBinOp_mk_eq F op hop x y (𝟙 j) (𝟙 j)

private lemma exists_common_rep₂ (x y : Carrier F) :
    ∃ (j : J) (a b : F.obj j), mk F j a = x ∧ mk F j b = y := by
  obtain ⟨j₁, x₁, rfl⟩ := mk_surjective F x; obtain ⟨j₂, x₂, rfl⟩ := mk_surjective F y
  exact ⟨IsFiltered.max j₁ j₂, F.map (IsFiltered.leftToMax j₁ j₂) x₁,
    F.map (IsFiltered.rightToMax j₁ j₂) x₂, mk_map F _ _, mk_map F _ _⟩

private lemma exists_common_rep₃ (x y z : Carrier F) :
    ∃ (j : J) (a b c : F.obj j), mk F j a = x ∧ mk F j b = y ∧ mk F j c = z := by
  obtain ⟨j₁, x₁, rfl⟩ := mk_surjective F x; obtain ⟨j₂, x₂, rfl⟩ := mk_surjective F y
  obtain ⟨j₃, x₃, rfl⟩ := mk_surjective F z
  exact ⟨IsFiltered.max₃ j₁ j₂ j₃, F.map (IsFiltered.firstToMax₃ j₁ j₂ j₃) x₁,
    F.map (IsFiltered.secondToMax₃ j₁ j₂ j₃) x₂,
    F.map (IsFiltered.thirdToMax₃ j₁ j₂ j₃) x₃, mk_map F _ _, mk_map F _ _, mk_map F _ _⟩

/-- Lifted binary join on `Carrier F`. -/
noncomputable def carrierSup (x y : Carrier F) : Carrier F :=
  liftBinOp F (fun _ ↦ (· ⊔ ·)) (fun u a b ↦ map_sup (F.map u).hom a b) x y

/-- Lifted binary meet on `Carrier F`. -/
noncomputable def carrierInf (x y : Carrier F) : Carrier F :=
  liftBinOp F (fun _ ↦ (· ⊓ ·)) (fun u a b ↦ map_inf (F.map u).hom a b) x y

/-- Lifted complement on `Carrier F`. -/
noncomputable def carrierCompl (x : Carrier F) : Carrier F :=
  Quot.lift (fun (a : Σ j : J, F.obj j) ↦ mk F a.1 a.2ᶜ)
    (fun (a b : Σ j : J, F.obj j) ⟨f, hf⟩ ↦ by
      have hcomp : F.map f a.2ᶜ = b.2ᶜ := by rw [hf]; exact map_compl' (F.map f).hom a.2
      exact (mk_map F f a.2ᶜ).symm.trans (congrArg (mk F b.1) hcomp)) x

/-- Lifted bottom element of `Carrier F`. -/
noncomputable def carrierBot : Carrier F := mk F IsFiltered.nonempty.some (⊥ : F.obj _)

/-- Lifted top element of `Carrier F`. -/
noncomputable def carrierTop : Carrier F := mk F IsFiltered.nonempty.some (⊤ : F.obj _)

theorem carrierSup_mk (j : J) (a b : F.obj j) :
    carrierSup F (mk F j a) (mk F j b) = mk F j (a ⊔ b) :=
  liftBinOp_mk_same F (fun _ ↦ (· ⊔ ·)) (fun u x y ↦ map_sup (F.map u).hom x y) a b

theorem carrierInf_mk (j : J) (a b : F.obj j) :
    carrierInf F (mk F j a) (mk F j b) = mk F j (a ⊓ b) :=
  liftBinOp_mk_same F (fun _ ↦ (· ⊓ ·)) (fun u x y ↦ map_inf (F.map u).hom x y) a b

omit [IsFiltered J] in
theorem carrierCompl_mk (j : J) (a : F.obj j) : carrierCompl F (mk F j a) = mk F j aᶜ := rfl

theorem carrierBot_eq (j : J) : mk F j (⊥ : F.obj j) = carrierBot F :=
  Functor.ιColimitType_eq_of_map_eq_map (F ⋙ forget BoolAlg.{u}) (⊥ : F.obj j)
    (⊥ : F.obj IsFiltered.nonempty.some) (IsFiltered.leftToMax j _) (IsFiltered.rightToMax j _)
    ((map_bot (F.map _).hom).trans (map_bot (F.map _).hom).symm)

theorem carrierTop_eq (j : J) : mk F j (⊤ : F.obj j) = carrierTop F :=
  Functor.ιColimitType_eq_of_map_eq_map (F ⋙ forget BoolAlg.{u}) (⊤ : F.obj j)
    (⊤ : F.obj IsFiltered.nonempty.some) (IsFiltered.leftToMax j _) (IsFiltered.rightToMax j _)
    ((map_top (F.map _).hom).trans (map_top (F.map _).hom).symm)

/-- Boolean algebra structure on `BoolAlg.FilteredColimits.Carrier F`. -/
noncomputable instance instBooleanAlgebraCarrier : BooleanAlgebra (Carrier F) where
  sup := carrierSup F
  inf := carrierInf F
  compl := carrierCompl F
  bot := carrierBot F
  top := carrierTop F
  sdiff x y := carrierInf F x (carrierCompl F y)
  himp x y := carrierSup F y (carrierCompl F x)
  le x y := carrierInf F x y = x
  lt x y := carrierInf F x y = x ∧ ¬ carrierInf F y x = y
  le_refl x := by
    obtain ⟨j, a, rfl⟩ := mk_surjective F x
    exact (carrierInf_mk F j a a).trans (congrArg (mk F j) (inf_idem a))
  le_trans x y z hxy hyz := by
    obtain ⟨j, a, b, c, rfl, rfl, rfl⟩ := exists_common_rep₃ F x y z
    change carrierInf F (mk F j a) (mk F j b) = mk F j a at hxy
    change carrierInf F (mk F j b) (mk F j c) = mk F j b at hyz
    calc carrierInf F (mk F j a) (mk F j c)
        = carrierInf F (carrierInf F (mk F j a) (mk F j b)) (mk F j c) := by rw [hxy]
      _ = carrierInf F (mk F j a) (carrierInf F (mk F j b) (mk F j c)) := by
          simp only [carrierInf_mk, inf_assoc]
      _ = mk F j a := by rw [hyz, hxy]
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm x y hxy hyx := by
    obtain ⟨j, a, b, rfl, rfl⟩ := exists_common_rep₂ F x y
    change carrierInf F (mk F j a) (mk F j b) = mk F j a at hxy
    change carrierInf F (mk F j b) (mk F j a) = mk F j b at hyx
    calc mk F j a = carrierInf F (mk F j a) (mk F j b) := hxy.symm
      _ = carrierInf F (mk F j b) (mk F j a) := by simp only [carrierInf_mk, inf_comm]
      _ = mk F j b := hyx
  le_sup_left x y := by
    obtain ⟨j, a, b, rfl, rfl⟩ := exists_common_rep₂ F x y
    rw [carrierSup_mk, carrierInf_mk, inf_sup_self]
  le_sup_right x y := by
    obtain ⟨j, a, b, rfl, rfl⟩ := exists_common_rep₂ F x y
    rw [carrierSup_mk, carrierInf_mk, sup_comm, inf_sup_self]
  sup_le x y z hxz hyz := by
    obtain ⟨j, a, b, c, rfl, rfl, rfl⟩ := exists_common_rep₃ F x y z
    change carrierInf F (mk F j a) (mk F j c) = mk F j a at hxz
    change carrierInf F (mk F j b) (mk F j c) = mk F j b at hyz
    rw [carrierSup_mk, carrierInf_mk, inf_sup_right, ← carrierSup_mk, ← carrierInf_mk,
      ← carrierInf_mk, hxz, hyz, carrierSup_mk]
  inf_le_left x y := by
    obtain ⟨j, a, b, rfl, rfl⟩ := exists_common_rep₂ F x y
    rw [carrierInf_mk, carrierInf_mk, inf_assoc, inf_comm b a, ← inf_assoc, inf_idem]
  inf_le_right x y := by
    obtain ⟨j, a, b, rfl, rfl⟩ := exists_common_rep₂ F x y
    rw [carrierInf_mk, carrierInf_mk, inf_assoc, inf_idem]
  le_inf x y z hxy hxz := by
    obtain ⟨j, a, b, c, rfl, rfl, rfl⟩ := exists_common_rep₃ F x y z
    change carrierInf F (mk F j a) (mk F j b) = mk F j a at hxy
    change carrierInf F (mk F j a) (mk F j c) = mk F j a at hxz
    calc carrierInf F (mk F j a) (carrierInf F (mk F j b) (mk F j c))
        = carrierInf F (carrierInf F (mk F j a) (mk F j b)) (mk F j c) := by
          simp only [carrierInf_mk, inf_assoc]
      _ = mk F j a := by rw [hxy, hxz]
  le_sup_inf x y z := by
    obtain ⟨j, a, b, c, rfl, rfl, rfl⟩ := exists_common_rep₃ F x y z
    change carrierInf F (carrierInf F (carrierSup F (mk F j a) (mk F j b))
      (carrierSup F (mk F j a) (mk F j c)))
      (carrierSup F (mk F j a) (carrierInf F (mk F j b) (mk F j c))) =
      carrierInf F (carrierSup F (mk F j a) (mk F j b)) (carrierSup F (mk F j a) (mk F j c))
    simp only [carrierSup_mk, carrierInf_mk, inf_eq_left.mpr le_sup_inf]
  inf_compl_le_bot x := by
    obtain ⟨j, a, rfl⟩ := mk_surjective F x
    change carrierInf F (carrierInf F (mk F j a) (carrierCompl F (mk F j a))) (carrierBot F) =
      carrierInf F (mk F j a) (carrierCompl F (mk F j a))
    rw [carrierCompl_mk, ← carrierBot_eq F j, carrierInf_mk, inf_compl_eq_bot,
      carrierInf_mk, inf_idem]
  top_le_sup_compl x := by
    obtain ⟨j, a, rfl⟩ := mk_surjective F x
    change carrierInf F (carrierTop F) (carrierSup F (mk F j a) (carrierCompl F (mk F j a))) =
      carrierTop F
    rw [carrierCompl_mk, ← carrierTop_eq F j, carrierSup_mk, sup_compl_eq_top,
      carrierInf_mk, inf_idem]
  le_top x := by
    obtain ⟨j, a, rfl⟩ := mk_surjective F x
    rw [← carrierTop_eq F j]; exact (carrierInf_mk F j a ⊤).trans (congrArg (mk F j) (inf_top_eq a))
  bot_le x := by
    obtain ⟨j, a, rfl⟩ := mk_surjective F x
    rw [← carrierBot_eq F j]; exact (carrierInf_mk F j ⊥ a).trans (congrArg (mk F j) (bot_inf_eq a))
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl

@[simp, grind =] theorem mk_bot (j : J) : mk F j (⊥ : F.obj j) = ⊥ := carrierBot_eq F j

@[simp, grind =] theorem mk_top (j : J) : mk F j (⊤ : F.obj j) = ⊤ := carrierTop_eq F j

@[simp, grind =] theorem mk_compl (j : J) (x : F.obj j) : (mk F j x)ᶜ = mk F j xᶜ := rfl

@[simp, grind =] theorem mk_sup (j : J) (x y : F.obj j) : mk F j x ⊔ mk F j y = mk F j (x ⊔ y) :=
  carrierSup_mk F j x y

@[simp, grind =] theorem mk_inf (j : J) (x y : F.obj j) : mk F j x ⊓ mk F j y = mk F j (x ⊓ y) :=
  carrierInf_mk F j x y

/-- Filtered colimit cocone in `BoolAlg.{u}` whose carrier is `FilteredColimits.Carrier F`. -/
@[simps pt]
noncomputable def colimitCocone : Cocone F where
  pt := BoolAlg.of (Carrier F)
  ι.app j := BoolAlg.ofHom
    { toFun := mk F j
      map_sup' := fun x y ↦ (mk_sup F j x y).symm, map_inf' := fun x y ↦ (mk_inf F j x y).symm
      map_top' := mk_top F j, map_bot' := mk_bot F j }
  ι.naturality _ _ u := BoolAlg.ext fun x ↦ mk_map F u x

/-- Evaluation of the `j`-th inclusion of `BoolAlg.FilteredColimits.colimitCocone F`. -/
@[grind =]
theorem colimitCocone_ι_app_apply (j : J) (x : F.obj j) :
    (colimitCocone F).ι.app j x = mk F j x := rfl

/-- `BoolAlg.FilteredColimits.colimitCocone F` is a colimit cocone in `BoolAlg.{u}`. -/
noncomputable def colimitCoconeIsColimit : IsColimit (colimitCocone F) where
  desc t :=
    let descFun : Carrier F → t.pt := (F ⋙ forget BoolAlg.{u}).descColimitType
      ((F ⋙ forget BoolAlg.{u}).coconeTypesEquiv.symm ((forget BoolAlg.{u}).mapCocone t))
    BoolAlg.ofHom
      { toFun := descFun
        map_sup' := fun x y ↦ by
          obtain ⟨j, a, b, rfl, rfl⟩ := exists_common_rep₂ F x y; rw [mk_sup]
          let φ : BoundedLatticeHom (F.obj j) t.pt := (t.ι.app j).hom; exact map_sup φ a b
        map_inf' := fun x y ↦ by
          obtain ⟨j, a, b, rfl, rfl⟩ := exists_common_rep₂ F x y; rw [mk_inf]
          let φ : BoundedLatticeHom (F.obj j) t.pt := (t.ι.app j).hom; exact map_inf φ a b
        map_top' := by
          let j₀ : J := IsFiltered.nonempty.some; rw [← mk_top F j₀]
          let φ : BoundedLatticeHom (F.obj j₀) t.pt := (t.ι.app j₀).hom; exact map_top φ
        map_bot' := by
          let j₀ : J := IsFiltered.nonempty.some; rw [← mk_bot F j₀]
          let φ : BoundedLatticeHom (F.obj j₀) t.pt := (t.ι.app j₀).hom; exact map_bot φ }
  fac _ _ := rfl
  uniq _ _ hm := BoolAlg.ext fun x ↦ by
    obtain ⟨j, a, rfl⟩ := mk_surjective F x; exact ConcreteCategory.congr_hom (hm j) a

/-- Image of `BoolAlg.FilteredColimits.colimitCocone F` under `forget BoolAlg.{u}` is a colimit. -/
noncomputable def isColimitForgetColimitCocone :
    IsColimit ((forget BoolAlg.{u}).mapCocone (colimitCocone F)) :=
  Types.FilteredColimit.isColimitOf (F ⋙ forget BoolAlg.{u}) _
    (fun x ↦ by obtain ⟨j, a, rfl⟩ := mk_surjective F x; exact ⟨j, a, rfl⟩)
    (fun _ _ x₁ x₂ h ↦
      (Functor.ιColimitType_eq_iff_of_isFiltered (F ⋙ forget BoolAlg.{u}) x₁ x₂).mp h)

end Construction

end FilteredColimits

private noncomputable instance instPreservesColimitsOfShapeFilteredSameUniv
    (J : Type u) [Category.{w} J] [IsFiltered J] :
    PreservesColimitsOfShape J (forget BoolAlg.{u}) where
  preservesColimit {F} := preservesColimit_of_preserves_colimit_cocone
    (FilteredColimits.colimitCoconeIsColimit F) (FilteredColimits.isColimitForgetColimitCocone F)

/-- `forget BoolAlg.{u}` preserves filtered colimits of size `{w, v}` whenever `UnivLE.{v, u}`. -/
noncomputable instance instPreservesFilteredColimitsOfSize [UnivLE.{v, u}] :
    PreservesFilteredColimitsOfSize.{w, v} (forget BoolAlg.{u}) where
  preserves_filtered_colimits J _ _ := by
    have _ : IsFiltered (Shrink.{u} J) := IsFiltered.of_equivalence (Shrink.equivalence.{u} J)
    exact preservesColimitsOfShape_of_equiv (Shrink.equivalence.{u} J).symm (forget BoolAlg.{u})

/-- `forget BoolAlg.{u}` reflects `u`-small filtered colimits. -/
noncomputable instance instReflectsFilteredColimitsOfSize :
    ReflectsFilteredColimitsOfSize.{u, u} (forget BoolAlg.{u}) where
  reflects_filtered_colimits _ _ _ := reflectsColimitsOfShape_of_reflectsIsomorphisms

section Morphisms

/-- Natural isomorphism `forget BoolAlg.{u} ≅ coyoneda.obj (op F₁)` representing the forgetful
functor by `F₁ = BoolAlg.of (FreeBooleanAlgebra (ULift.{u} PUnit.{1}))`. -/
def forgetIsoCoyoneda :
    forget BoolAlg.{u} ≅
      coyoneda.obj (Opposite.op (BoolAlg.of (FreeBooleanAlgebra (ULift.{u} PUnit.{1})))) :=
  NatIso.ofComponents
    (fun B ↦
      { hom := TypeCat.ofHom fun b ↦ BoolAlg.ofHom (FreeBooleanAlgebra.lift fun _ ↦ b)
        inv := TypeCat.ofHom fun (g : BoolAlg.of (FreeBooleanAlgebra (ULift.{u} PUnit.{1})) ⟶ B) ↦
          g (FreeBooleanAlgebra.of (ULift.up PUnit.unit))
        hom_inv_id := by ext b; exact FreeBooleanAlgebra.lift_of _ _
        inv_hom_id := by
          ext (g : BoolAlg.of (FreeBooleanAlgebra (ULift.{u} PUnit.{1})) ⟶ B)
          apply BoolAlg.hom_ext; exact FreeBooleanAlgebra.hom_ext fun _ ↦ rfl })
    (fun _ ↦ by ext a; apply BoolAlg.hom_ext; exact FreeBooleanAlgebra.hom_ext fun _ ↦ rfl)

@[simp, grind =]
theorem forgetIsoCoyoneda_hom_app_apply (B : BoolAlg.{u}) (b : B) :
    forgetIsoCoyoneda.hom.app B b = BoolAlg.ofHom (FreeBooleanAlgebra.lift fun _ ↦ b) := by rfl

@[simp, grind =]
theorem forgetIsoCoyoneda_inv_app_apply (B : BoolAlg.{u})
    (g : BoolAlg.of (FreeBooleanAlgebra (ULift.{u} PUnit.{1})) ⟶ B) :
    forgetIsoCoyoneda.inv.app B g = g (FreeBooleanAlgebra.of (ULift.up PUnit.unit)) := by rfl

/-- `forget BoolAlg.{u}` preserves monomorphisms. -/
instance instPreservesMonomorphismsForget : (forget BoolAlg.{u}).PreservesMonomorphisms :=
  Functor.PreservesMonomorphisms.of_iso forgetIsoCoyoneda.symm

/-- A morphism in `BoolAlg.{u}` is monic if and only if its underlying function is injective. -/
theorem mono_iff_injective {X Y : BoolAlg.{u}} (f : X ⟶ Y) : Mono f ↔ Function.Injective f :=
  ((forget BoolAlg.{u}).mono_map_iff_mono f).symm.trans (CategoryTheory.mono_iff_injective _)

/-- A morphism in `BoolAlg.{u}` is a strong epimorphism if and only if its underlying function is
surjective. -/
theorem strongEpi_iff_surjective {A B : BoolAlg.{u}} (e : A ⟶ B) :
    StrongEpi e ↔ Function.Surjective e := by
  constructor
  · intro he b
    let S : BooleanSubalgebra B := e.hom.rangeSubalgebra
    let u : A ⟶ BoolAlg.of S := BoolAlg.ofHom e.hom.rangeRestrict
    let z : BoolAlg.of S ⟶ B := BoolAlg.ofHom S.subtype
    have hz_mono : Mono z := (mono_iff_injective z).mpr Subtype.coe_injective
    have hsq : CommSq u e z (𝟙 B) := ⟨BoolAlg.ext fun _ ↦ rfl⟩
    let ℓ : B ⟶ BoolAlg.of S := hsq.lift
    have hb_eq : (ℓ b : B) = b := ConcreteCategory.congr_hom hsq.fac_right b
    exact BoundedLatticeHom.mem_rangeSubalgebra.mp (hb_eq ▸ (ℓ b).2)
  · intro he
    have _ : Epi e := ConcreteCategory.epi_of_surjective e he
    refine StrongEpi.mk' fun X Y z hz u v sq ↦ ?_
    have hz_inj : Function.Injective z := (mono_iff_injective z).mp hz
    let ℓFun : B → X := fun b ↦ u (he b).choose
    have hℓ_right : ∀ b : B, z (ℓFun b) = v b := fun b ↦ by
      dsimp [ℓFun]
      rw [← ConcreteCategory.comp_apply, sq.w, ConcreteCategory.comp_apply, (he b).choose_spec]
    have hℓ_left : ∀ a : A, ℓFun (e a) = u a := fun a ↦ hz_inj <| by
      rw [hℓ_right, ← ConcreteCategory.comp_apply, ← sq.w, ConcreteCategory.comp_apply]
    let ℓHom : BoundedLatticeHom B X :=
      { toFun := ℓFun
        map_sup' := fun _ _ ↦ hz_inj <| by rw [map_sup, hℓ_right, hℓ_right, hℓ_right, map_sup]
        map_inf' := fun _ _ ↦ hz_inj <| by rw [map_inf, hℓ_right, hℓ_right, hℓ_right, map_inf]
        map_top' := hz_inj <| by rw [map_top, hℓ_right, map_top]
        map_bot' := hz_inj <| by rw [map_bot, hℓ_right, map_bot] }
    exact CommSq.HasLift.mk' ⟨BoolAlg.ofHom ℓHom, BoolAlg.ext hℓ_left, BoolAlg.ext hℓ_right⟩

end Morphisms

section Presentability

/-- The free Boolean algebra on one generator is finitely presentable in `BoolAlg.{u}`. -/
theorem isFinitelyPresentable_freePUnit :
    IsFinitelyPresentable.{u} (BoolAlg.of (FreeBooleanAlgebra (ULift.{u} PUnit.{1}))) := by
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  have _ : Functor.IsFinitelyAccessible.{u} (forget BoolAlg.{u}) :=
    Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize.mpr inferInstance
  exact Functor.isCardinalAccessible_of_natIso forgetIsoCoyoneda Cardinal.aleph0.{u}

/-- `BoolAlg.of (FreeBooleanAlgebra (ULift.{u} PUnit.{1}))` is a single-object strong generator
of `BoolAlg.{u}`. -/
theorem isStrongGenerator_freePUnit :
    (ObjectProperty.singleton
      (BoolAlg.of (FreeBooleanAlgebra (ULift.{u} PUnit.{1})))).IsStrongGenerator := by
  let F₁ : BoolAlg.{u} := BoolAlg.of (FreeBooleanAlgebra (ULift.{u} PUnit.{1}))
  rw [ObjectProperty.isStrongGenerator_iff]
  refine ⟨fun X Y f g h ↦ BoolAlg.ext fun x ↦ ?_, fun X Y i _ hi ↦ ?_⟩
  · let gx : F₁ ⟶ X := BoolAlg.ofHom (FreeBooleanAlgebra.lift fun _ ↦ x)
    exact ConcreteCategory.congr_hom (h F₁ (ObjectProperty.singleton_iff _ _ |>.mpr rfl) gx)
      (FreeBooleanAlgebra.of (ULift.up PUnit.unit))
  · have hi_inj : Function.Injective i := (mono_iff_injective i).mp inferInstance
    have hi_surj : Function.Surjective i := fun y ↦ by
      let gy : F₁ ⟶ Y := BoolAlg.ofHom (FreeBooleanAlgebra.lift fun _ ↦ y)
      obtain ⟨f, hf⟩ := hi F₁ (ObjectProperty.singleton_iff _ _ |>.mpr rfl) gy
      exact ⟨f (FreeBooleanAlgebra.of (ULift.up PUnit.unit)),
        ConcreteCategory.congr_hom hf (FreeBooleanAlgebra.of (ULift.up PUnit.unit))⟩
    exact (isIso_iff_bijective i).mpr ⟨hi_inj, hi_surj⟩

/-- `BoolAlg.{u}` is locally finitely presentable. -/
instance instIsLocallyFinitelyPresentable : IsLocallyFinitelyPresentable.{u} BoolAlg.{u} := by
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  change IsCardinalLocallyPresentable.{u} BoolAlg.{u} Cardinal.aleph0.{u}
  rw [IsCardinalLocallyPresentable.iff_exists_isStrongGenerator]
  refine ⟨ObjectProperty.singleton (BoolAlg.of (FreeBooleanAlgebra (ULift.{u} PUnit.{1}))),
    inferInstance, isStrongGenerator_freePUnit, ?_⟩
  simp only [ObjectProperty.singleton_le_iff, isCardinalPresentable_iff]
  exact isFinitelyPresentable_freePUnit

/-- `BoolAlg.{u}` is locally presentable. -/
instance instIsLocallyPresentable : IsLocallyPresentable.{u} BoolAlg.{u} :=
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  ⟨Cardinal.aleph0.{u}, inferInstance, inferInstance⟩

/-- Every finite Boolean algebra is finitely presentable in `BoolAlg.{u}`. -/
theorem isFinitelyPresentable_of_finite (B : BoolAlg.{u}) [Finite B] :
    IsFinitelyPresentable.{u} B := by
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  refine IsCardinalPresentable.mk fun J _ _ F c hc ↦ ?_
  have _ : IsFiltered J := isFiltered_of_isCardinalFiltered J Cardinal.aleph0.{u}
  have hcT : IsColimit ((forget BoolAlg.{u}).mapCocone c) :=
    isColimitOfPreserves (forget BoolAlg.{u}) hc
  refine ⟨fun g ↦ ?_, fun _ f₁ f₂ hf ↦ concrete_filtered_eq_hom hcT f₁ f₂ hf⟩
  obtain ⟨j₁, f₁, hf₁⟩ := concrete_filtered_lift_fun hcT (fun b : B ↦ g b)
  let lhs : Fin 4 × B × B → F.obj j₁
    | ⟨0, _, _⟩ => f₁ ⊥ | ⟨1, _, _⟩ => f₁ ⊤
    | ⟨2, a, b⟩ => f₁ (a ⊔ b) | ⟨3, a, b⟩ => f₁ (a ⊓ b)
  let rhs : Fin 4 × B × B → F.obj j₁
    | ⟨0, _, _⟩ => ⊥ | ⟨1, _, _⟩ => ⊤
    | ⟨2, a, b⟩ => f₁ a ⊔ f₁ b | ⟨3, a, b⟩ => f₁ a ⊓ f₁ b
  have heq : ∀ e, c.ι.app j₁ (lhs e) = c.ι.app j₁ (rhs e) := by
    rintro ⟨i, a, b⟩; let φ : BoundedLatticeHom (F.obj j₁) c.pt := (c.ι.app j₁).hom
    fin_cases i
    · dsimp [lhs, rhs]; rw [hf₁, map_bot, map_bot]
    · dsimp [lhs, rhs]; rw [hf₁, map_top, map_top]
    · dsimp [lhs, rhs]; rw [hf₁, map_sup, ← hf₁ a, ← hf₁ b]; exact (map_sup φ _ _).symm
    · dsimp [lhs, rhs]; rw [hf₁, map_inf, ← hf₁ a, ← hf₁ b]; exact (map_inf φ _ _).symm
  have hex : ∀ e, ∃ (k : J) (u : j₁ ⟶ k), F.map u (lhs e) = F.map u (rhs e) :=
    fun e ↦ (Types.FilteredColimit.isColimit_eq_iff' hcT (lhs e) (rhs e)).mp (heq e)
  choose k_e u_e hu_e using hex; have _ : Finite (Fin 4 × B × B) := inferInstance
  obtain ⟨k, fik, w_e, hw_e⟩ := IsFiltered.wideSpan u_e
  have hstep : ∀ e, F.map fik (lhs e) = F.map fik (rhs e) := fun e ↦ by
    rw [← hw_e e, F.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hu_e e]
  let fHom : BoundedLatticeHom B (F.obj k) :=
    { toFun b := F.map fik (f₁ b)
      map_sup' a b := by simpa [lhs, rhs, map_sup] using hstep ⟨2, a, b⟩
      map_inf' a b := by simpa [lhs, rhs, map_inf] using hstep ⟨3, a, b⟩
      map_top' := by simpa [lhs, rhs, map_top] using hstep ⟨1, ⊥, ⊥⟩
      map_bot' := by simpa [lhs, rhs, map_bot] using hstep ⟨0, ⊥, ⊥⟩ }
  refine ⟨k, BoolAlg.ofHom fHom, BoolAlg.ext fun b ↦ ?_⟩
  change c.ι.app k (F.map fik (f₁ b)) = g b; rw [← ConcreteCategory.comp_apply, c.w, hf₁]

private def finSubalgebraDiagram (B : BoolAlg.{u}) : Finset B ⥤ BoolAlg.{u} where
  obj S := BoolAlg.of ↥(BooleanSubalgebra.closure (S : Set B))
  map h := BoolAlg.ofHom (BooleanSubalgebra.inclusion
    (BooleanSubalgebra.closure_mono (Finset.coe_subset.mpr (leOfHom h))))
  map_id _ := BoolAlg.ext fun _ ↦ rfl; map_comp _ _ := BoolAlg.ext fun _ ↦ rfl

private def finSubalgebraCocone (B : BoolAlg.{u}) : Cocone (finSubalgebraDiagram B) where
  pt := B
  ι :=
    { app S := BoolAlg.ofHom (BooleanSubalgebra.closure (S : Set B)).subtype
      naturality _ _ _ := rfl }

private noncomputable def isColimitFinSubalgebraCocone (B : BoolAlg.{u}) :
    IsColimit (finSubalgebraCocone B) := by
  refine isColimitOfReflects (forget BoolAlg.{u}) ?_
  refine Types.FilteredColimit.isColimitOf' _ _ (fun b ↦ ?_) (fun S x y h ↦ ?_)
  · exact ⟨{b}, ⟨b, BooleanSubalgebra.subset_closure (Finset.mem_singleton_self b)⟩, rfl⟩
  · exact ⟨S, 𝟙 S, Subtype.ext h⟩

/-- A Boolean algebra `B` is finitely presentable in `BoolAlg.{u}` if and only if `B` is
finite. -/
theorem isFinitelyPresentable_iff_finite (B : BoolAlg.{u}) :
    IsFinitelyPresentable.{u} B ↔ Finite B := by
  refine ⟨fun hB ↦ ?_, fun _ ↦ isFinitelyPresentable_of_finite B⟩
  obtain ⟨S, f, hf⟩ := IsFinitelyPresentable.exists_hom_of_isColimit
    (isColimitFinSubalgebraCocone B) (𝟙 B)
  have _ : Finite ↥(BooleanSubalgebra.closure (S : Set B)) :=
    BooleanSubalgebra.finite_coe_closure S.finite_toSet
  let g : BoundedLatticeHom B ↥(BooleanSubalgebra.closure (S : Set B)) := f.hom
  exact Finite.of_injective
    (fun b : B ↦ (⟨b, by
      have hb : (g b : B) = b := ConcreteCategory.congr_hom hf b; exact hb ▸ (g b).2⟩ :
      ↥(BooleanSubalgebra.closure (S : Set B))))
    fun _ _ h ↦ congrArg Subtype.val h

end Presentability

end BoolAlg

/-! ### 3. Concrete `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

namespace PartOrd

/-- `PartOrd.{u}` is nontrivial (`PartOrd.of (ULift.{u} PUnit.{1})` and
`PartOrd.of (ULift.{u} (Fin 2))` are distinct objects). -/
instance instNontrivial : Nontrivial PartOrd.{u} :=
  ⟨PartOrd.of (ULift.{u} PUnit.{1}), PartOrd.of (ULift.{u} (Fin 2)), fun h ↦ by
    have hcar : ULift.{u} PUnit.{1} = ULift.{u} (Fin 2) := congrArg PartOrd.carrier h
    have hsub : Subsingleton (ULift.{u} (Fin 2)) := hcar ▸ inferInstance
    exact absurd (congrArg ULift.down (@Subsingleton.elim _ hsub (ULift.up 0) (ULift.up 1)))
      (by decide)⟩

/-- Positive `[Nontrivial]` witness in `PartOrd.{u}`: `PartOrd.of (ULift.{u} (Fin 2))` is
nontrivial and finitely presentable. -/
theorem isFinitelyPresentable_uliftFinTwo :
    Nontrivial (PartOrd.of (ULift.{u} (Fin 2))) ∧
      IsFinitelyPresentable.{u} (PartOrd.of (ULift.{u} (Fin 2))) :=
  ⟨⟨⟨ULift.up 0, ULift.up 1, fun h ↦ absurd (congrArg ULift.down h) (by decide)⟩⟩,
    (isFinitelyPresentable_iff_finite _).mpr inferInstance⟩

/-- Negative `[Nontrivial]` witness in `PartOrd.{u}`: `PartOrd.of (ULift.{u} ℕ)` is nontrivial
and not finitely presentable. -/
theorem not_isFinitelyPresentable_uliftNat :
    Nontrivial (PartOrd.of (ULift.{u} ℕ)) ∧
      ¬ IsFinitelyPresentable.{u} (PartOrd.of (ULift.{u} ℕ)) := by
  refine ⟨⟨⟨ULift.up 0, ULift.up 1, fun h ↦ Nat.zero_ne_one (congrArg ULift.down h)⟩⟩, ?_⟩
  rw [isFinitelyPresentable_iff_finite]; exact fun h ↦ @not_finite (ULift.{u} ℕ) _ h

/-- Combined `[Nontrivial]` separation witness in `PartOrd.{u}`. -/
theorem exists_nontrivial_isFinitelyPresentable_and_not_isFinitelyPresentable :
    (∃ P : PartOrd.{u}, Nontrivial P ∧ IsFinitelyPresentable.{u} P) ∧
      (∃ P : PartOrd.{u}, Nontrivial P ∧ ¬ IsFinitelyPresentable.{u} P) :=
  ⟨⟨PartOrd.of (ULift.{u} (Fin 2)), isFinitelyPresentable_uliftFinTwo⟩,
    ⟨PartOrd.of (ULift.{u} ℕ), not_isFinitelyPresentable_uliftNat⟩⟩

/-- Two-element discrete poset carrier for separating epimorphisms from strong epimorphisms. -/
@[ext]
structure DiscreteFinTwo : Type u where
  /-- Underlying element of `ULift.{u} (Fin 2)`. -/
  val : ULift.{u} (Fin 2)

/-- Discrete partial order on `DiscreteFinTwo`. -/
instance DiscreteFinTwo.instPartialOrder : PartialOrder DiscreteFinTwo.{u} where
  le := Eq
  lt x y := x = y ∧ ¬ y = x
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ h _ := h

/-- Separation witness between epimorphisms and strong epimorphisms in `PartOrd.{u}`: the identity
map from the discrete order on `ULift.{u} (Fin 2)` to the linear order `ULift.{u} (Fin 2)` is an
epimorphism but not a strong epimorphism. -/
theorem epi_and_not_strongEpi_discreteToFinTwo :
    let e : PartOrd.of DiscreteFinTwo.{u} ⟶ PartOrd.of (ULift.{u} (Fin 2)) :=
      PartOrd.ofHom ⟨DiscreteFinTwo.val, fun _ _ h ↦ h ▸ le_rfl⟩
    Nontrivial (PartOrd.of DiscreteFinTwo.{u}) ∧
      Nontrivial (PartOrd.of (ULift.{u} (Fin 2))) ∧ Epi e ∧ ¬ StrongEpi e := by
  intro e
  refine ⟨⟨⟨⟨ULift.up 0⟩, ⟨ULift.up 1⟩,
      fun h ↦ absurd (congrArg (ULift.down ∘ DiscreteFinTwo.val) h) (by decide)⟩⟩,
    ⟨⟨ULift.up 0, ULift.up 1, fun h ↦ absurd (congrArg ULift.down h) (by decide)⟩⟩,
    (epi_iff_surjective e).mpr fun x ↦ ⟨⟨x⟩, rfl⟩, fun hse ↦ ?_⟩
  have h01 : (ULift.up (0 : Fin 2) : PartOrd.of (ULift.{u} (Fin 2))) ≤ ULift.up 1 :=
    ULift.down_le.mp (by decide : (0 : Fin 2) ≤ 1)
  have hrel := ((strongEpi_iff_surjective_and_reflTransGen e).mp hse).2
    (ULift.up (0 : Fin 2)) (ULift.up 1) |>.mp h01
  have hconst : ∀ x y : PartOrd.of (ULift.{u} (Fin 2)),
      Relation.ReflTransGen
        (fun p q ↦ ∃ a₁ a₂ : PartOrd.of DiscreteFinTwo.{u}, e a₁ = p ∧ e a₂ = q ∧ a₁ ≤ a₂)
        x y → x = y := fun x y h ↦ by
    refine Relation.ReflTransGen.head_induction_on h rfl ?_
    rintro p q ⟨a₁, a₂, rfl, rfl, ha⟩ _ ih
    have ha' : a₁ = a₂ := ha; exact (congrArg e ha').trans ih
  exact absurd (congrArg ULift.down (hconst _ _ hrel)) (by decide)

end PartOrd

namespace BoolAlg

/-- `BoolAlg.{u}` is nontrivial (`BoolAlg.of (PEmpty.{u + 1} → Bool)` and
`BoolAlg.of (PUnit.{u + 1} → Bool)` are distinct objects). -/
instance instNontrivial : Nontrivial BoolAlg.{u} :=
  ⟨BoolAlg.of (PEmpty.{u + 1} → Bool), BoolAlg.of (PUnit.{u + 1} → Bool), fun h ↦ by
    have hcar : (PEmpty.{u + 1} → Bool) = (PUnit.{u + 1} → Bool) := congrArg BoolAlg.carrier h
    have hsub : Subsingleton (PUnit.{u + 1} → Bool) := hcar ▸ inferInstance
    exact Bool.false_ne_true (congrFun (@Subsingleton.elim _ hsub (fun _ ↦ false) (fun _ ↦ true))
      PUnit.unit)⟩

/-- Positive `[Nontrivial]` witness in `BoolAlg.{u}`: the free Boolean algebra on one generator
`BoolAlg.of (FreeBooleanAlgebra (ULift.{u} PUnit.{1}))` is nontrivial and finitely presentable. -/
theorem isFinitelyPresentable_freePUnit_nontrivial :
    Nontrivial (BoolAlg.of (FreeBooleanAlgebra (ULift.{u} PUnit.{1}))) ∧
      IsFinitelyPresentable.{u} (BoolAlg.of (FreeBooleanAlgebra (ULift.{u} PUnit.{1}))) :=
  ⟨inferInstance, isFinitelyPresentable_freePUnit⟩

/-- Negative `[Nontrivial]` witness in `BoolAlg.{u}`: the countable atomless free Boolean algebra
`BoolAlg.of (FreeBooleanAlgebra (ULift.{u} ℕ))` is nontrivial and not finitely presentable. -/
theorem not_isFinitelyPresentable_freeNat :
    Nontrivial (BoolAlg.of (FreeBooleanAlgebra (ULift.{u} ℕ))) ∧
      ¬ IsFinitelyPresentable.{u} (BoolAlg.of (FreeBooleanAlgebra (ULift.{u} ℕ))) := by
  refine ⟨inferInstance, ?_⟩
  rw [isFinitelyPresentable_iff_finite]
  exact fun h ↦ @not_finite (FreeBooleanAlgebra (ULift.{u} ℕ)) _ h

/-- Combined `[Nontrivial]` separation witness in `BoolAlg.{u}`. -/
theorem exists_nontrivial_isFinitelyPresentable_and_not_isFinitelyPresentable :
    (∃ B : BoolAlg.{u}, Nontrivial B ∧ IsFinitelyPresentable.{u} B) ∧
      (∃ B : BoolAlg.{u}, Nontrivial B ∧ ¬ IsFinitelyPresentable.{u} B) :=
  ⟨⟨BoolAlg.of (FreeBooleanAlgebra (ULift.{u} PUnit.{1})),
      isFinitelyPresentable_freePUnit_nontrivial⟩,
    ⟨BoolAlg.of (FreeBooleanAlgebra (ULift.{u} ℕ)), not_isFinitelyPresentable_freeNat⟩⟩

end BoolAlg

end Witnesses
