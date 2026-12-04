module

public import Mathlib.CategoryTheory.Shift.ShiftedHom
public import Mathlib.CategoryTheory.Triangulated.Yoneda
public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import Mathlib.Algebra.Homology.HomotopyCategory.Plus
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
public import TauCeti.CategoryTheory.Exact.DerivedCategory.Plus
public import TauCeti.CategoryTheory.Exact.DerivedCategory.Injective
public import TauCeti.CategoryTheory.Exact.HomologicalComplex.Injective.Resolution
public import TauCeti.CategoryTheory.Exact.YonedaExt.Basic
public import TauCeti.CategoryTheory.Exact.YonedaExt.LongExact
public import TauCeti.CategoryTheory.Exact.YonedaExt.BaerSum
public import TauCeti.CategoryTheory.Exact.Bicartesian
public import TauCeti.CategoryTheory.Exact.Biproduct
public import PaperLib.CategoryTheory.Exact.QuillenExact.CotorsionPair

import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Data.ZMod.Basic
import TauCeti.CategoryTheory.Exact.Abelian

/-!
# Relative `Ext` Groups in Exact Categories

For an exact structure `E` on an additive category `C` with binary biproducts and a zero object,
this module develops the relative `Ext` groups `RelExt E X Y n` (`n : ℕ`) as shifted `Hom` groups
between single complexes in degree `0` inside the bounded below derived category
`E.PlusDerivedCategory`.

## Main definitions

* `PaperLib.CategoryTheory.Exact.ExactStructure.RelExt`: the `n`-th relative `Ext` group
  `RelExt E X Y n`, with `mk₀` and Yoneda composition `comp` (`bilinearComp`, `postcomp`,
  `precomp`).
* `PaperLib.CategoryTheory.Exact.ExactStructure.conflationTriangle` and `RelExt.extClass`: the
  distinguished triangle and connecting class in `RelExt E S.X₃ S.X₁ 1` of an `E`-conflation `S`.
* `PaperLib.CategoryTheory.Exact.ExactStructure.RelExt.addEquiv₀` (`RelExt E X Y 0 ≃+ (X ⟶ Y)`),
  `Ext1.toRelExt` / `RelExt.ext1AddEquiv` (`E.Ext1 Z X ≃+ RelExt E Z X 1`), dimension shifting
  (`shiftAddEquivOfIsProjective`, `shiftAddEquivOfIsInjective`), and `coproductAddEquiv`.

## Main results

* `conflationTriangle_distinguished`, `RelExt.extClass_naturality`, and the covariant and
  contravariant long exact sequences (`covariant_exact₁`–`₃`, `contravariant_exact₁`–`₃`).
* Vanishing on injectives/projectives (`eq_zero_of_isInjective`, `eq_zero_of_isProjective`),
  `isExtOneOrthogonal_iff_relExt_one_eq_zero`, the relative Schanuel lemma (`schanuel_biprod_iso'`,
  `schanuel_biprod_iso`, `schanuel_biprod_iso_of_isProjective`), and concrete witnesses
  (`split_relExt_subsingleton`, `abelian_modTwoIntCoker_relExt_nontrivial`).

## References

* Theo Bühler, *Exact categories*, Expositiones Mathematicae **28** (2010), 1–69.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ZeroObject Opposite
  TauCeti TauCeti.ExactStructure

namespace PaperLib.CategoryTheory.Exact.ExactStructure

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-! ### Core definition, group structure, and Yoneda composition -/

section Core

/-- The `n`-th relative `Ext` group `Ext^n_E(X, Y)` of an exact structure `E`, defined as the
type of morphisms `X ⟶ Y⟦n⟧` between degree-`0` single complexes in the bounded below derived
category `E.PlusDerivedCategory`. -/
def RelExt (E : ExactStructure C) (X Y : C) (n : ℕ) : Type (max u v) :=
  ShiftedHom ((PlusDerivedCategory.Q E).obj ((HomotopyCategory.Plus.singleFunctor C 0).obj X))
    ((PlusDerivedCategory.Q E).obj ((HomotopyCategory.Plus.singleFunctor C 0).obj Y)) (n : ℤ)

private noncomputable abbrev singlePlus (E : ExactStructure C) (X : C) :
    E.PlusDerivedCategory :=
  (PlusDerivedCategory.Q E).obj ((HomotopyCategory.Plus.singleFunctor C 0).obj X)

noncomputable instance instAddCommGroupRelExt (E : ExactStructure C) (X Y : C) (n : ℕ) :
    AddCommGroup (RelExt E X Y n) :=
  inferInstanceAs (AddCommGroup
    (ShiftedHom ((PlusDerivedCategory.Q E).obj ((HomotopyCategory.Plus.singleFunctor C 0).obj X))
      ((PlusDerivedCategory.Q E).obj ((HomotopyCategory.Plus.singleFunctor C 0).obj Y)) (n : ℤ)))

namespace RelExt

variable {E : ExactStructure C} {W X Y Z T : C}

/-- Definitional identification of `RelExt E X Y n` with `ShiftedHom` in `E.PlusDerivedCategory`. -/
noncomputable def homAddEquiv {n : ℕ} :
    RelExt E X Y n ≃+
      ShiftedHom ((PlusDerivedCategory.Q E).obj ((HomotopyCategory.Plus.singleFunctor C 0).obj X))
        ((PlusDerivedCategory.Q E).obj ((HomotopyCategory.Plus.singleFunctor C 0).obj Y))
        (n : ℤ) :=
  AddEquiv.refl _

/-- The underlying `ShiftedHom` morphism in `E.PlusDerivedCategory` representing `α`. -/
noncomputable abbrev hom {n : ℕ} (α : RelExt E X Y n) :
    ShiftedHom ((PlusDerivedCategory.Q E).obj ((HomotopyCategory.Plus.singleFunctor C 0).obj X))
      ((PlusDerivedCategory.Q E).obj ((HomotopyCategory.Plus.singleFunctor C 0).obj Y))
      (n : ℤ) :=
  homAddEquiv α

@[simp] theorem homAddEquiv_apply {n : ℕ} (α : RelExt E X Y n) : homAddEquiv α = α.hom := (rfl)
@[ext] theorem ext {n : ℕ} {α β : RelExt E X Y n} (h : α.hom = β.hom) : α = β :=
  homAddEquiv.injective h

@[simp] theorem zero_hom {n : ℕ} : (0 : RelExt E X Y n).hom = 0 := homAddEquiv.map_zero
@[simp] theorem add_hom {n : ℕ} (α β : RelExt E X Y n) : (α + β).hom = α.hom + β.hom :=
  homAddEquiv.map_add α β
@[simp] theorem neg_hom {n : ℕ} (α : RelExt E X Y n) : (-α).hom = -α.hom := homAddEquiv.map_neg α
@[simp] theorem sub_hom {n : ℕ} (α β : RelExt E X Y n) : (α - β).hom = α.hom - β.hom :=
  homAddEquiv.map_sub α β

variable (E) in
/-- The canonical morphism `(X ⟶ Y) → RelExt E X Y 0`. -/
noncomputable def mk₀ {X Y : C} (f : X ⟶ Y) : RelExt E X Y 0 :=
  ShiftedHom.mk₀ ((0 : ℕ) : ℤ) Nat.cast_zero
    ((PlusDerivedCategory.Q E).map ((HomotopyCategory.Plus.singleFunctor C 0).map f))

@[simp] theorem mk₀_hom (f : X ⟶ Y) :
    (mk₀ E f).hom = ShiftedHom.mk₀ ((0 : ℕ) : ℤ) Nat.cast_zero
      ((PlusDerivedCategory.Q E).map ((HomotopyCategory.Plus.singleFunctor C 0).map f)) := (rfl)

variable (E) in
@[simp] theorem mk₀_zero : mk₀ E (0 : X ⟶ Y) = 0 := by ext; simp
theorem mk₀_add (f g : X ⟶ Y) : mk₀ E (f + g) = mk₀ E f + mk₀ E g := by ext; simp
@[simp] theorem mk₀_neg (f : X ⟶ Y) : mk₀ E (-f) = -mk₀ E f := by ext; simp
theorem mk₀_sub (f g : X ⟶ Y) : mk₀ E (f - g) = mk₀ E f - mk₀ E g := by ext; simp [sub_eq_add_neg]

variable (E) in
/-- The canonical additive homomorphism `(X ⟶ Y) →+ RelExt E X Y 0`. -/
noncomputable def mk₀AddHom (X Y : C) : (X ⟶ Y) →+ RelExt E X Y 0 where
  toFun := mk₀ E; map_zero' := mk₀_zero E; map_add' := mk₀_add

@[simp] theorem mk₀AddHom_apply (f : X ⟶ Y) : mk₀AddHom E X Y f = mk₀ E f := (rfl)

/-- Yoneda composition in `RelExt`. -/
noncomputable def comp {a b c : ℕ} (α : RelExt E X Y a) (β : RelExt E Y Z b) (h : a + b = c) :
    RelExt E X Z c := ShiftedHom.comp α.hom β.hom (by lia)

@[simp] theorem comp_hom {a b c : ℕ} (α : RelExt E X Y a) (β : RelExt E Y Z b) (h : a + b = c) :
    (α.comp β h).hom = ShiftedHom.comp α.hom β.hom (by lia) := (rfl)

theorem comp_assoc {a₁ a₂ a₃ a₁₂ a₂₃ a : ℕ} (α : RelExt E X Y a₁) (β : RelExt E Y Z a₂)
    (γ : RelExt E Z T a₃) (h₁₂ : a₁ + a₂ = a₁₂) (h₂₃ : a₂ + a₃ = a₂₃) (h : a₁ + a₂ + a₃ = a) :
    (α.comp β h₁₂).comp γ (show a₁₂ + a₃ = a by lia) = α.comp (β.comp γ h₂₃) (by lia) := by
  ext
  simpa only [comp_hom] using ShiftedHom.comp_assoc α.hom β.hom γ.hom (by lia) (by lia) (by lia)

@[simp] theorem comp_assoc_of_second_deg_zero {a₁ a₃ a₁₃ : ℕ} (α : RelExt E X Y a₁)
    (β : RelExt E Y Z 0) (γ : RelExt E Z T a₃) (h₁₃ : a₁ + a₃ = a₁₃) :
    (α.comp β (add_zero _)).comp γ h₁₃ = α.comp (β.comp γ (zero_add _)) h₁₃ := by
  apply comp_assoc; lia

@[simp] theorem comp_assoc_of_third_deg_zero {a₁ a₂ a₁₂ : ℕ} (α : RelExt E X Y a₁)
    (β : RelExt E Y Z a₂) (γ : RelExt E Z T 0) (h₁₂ : a₁ + a₂ = a₁₂) :
    (α.comp β h₁₂).comp γ (add_zero _) = α.comp (β.comp γ (add_zero _)) h₁₂ := by
  apply comp_assoc; lia

@[simp] theorem mk₀_comp_mk₀ (f : X ⟶ Y) (g : Y ⟶ Z) :
    (mk₀ E f).comp (mk₀ E g) (zero_add 0) = mk₀ E (f ≫ g) := by ext; simp

@[simp] theorem mk₀_comp_mk₀_assoc (f : X ⟶ Y) (g : Y ⟶ Z) {n : ℕ} (α : RelExt E Z T n) :
    (mk₀ E f).comp ((mk₀ E g).comp α (zero_add n)) (zero_add n) =
      (mk₀ E (f ≫ g)).comp α (zero_add n) := by rw [← mk₀_comp_mk₀, comp_assoc]; lia

@[simp] theorem mk₀_id_comp {n : ℕ} (α : RelExt E X Y n) :
    (mk₀ E (𝟙 X)).comp α (zero_add n) = α := by ext; simp
@[simp] theorem comp_mk₀_id {n : ℕ} (α : RelExt E X Y n) :
    α.comp (mk₀ E (𝟙 Y)) (add_zero n) = α := by ext; simp
@[simp] theorem add_comp {a b c : ℕ} (α₁ α₂ : RelExt E X Y a) (β : RelExt E Y Z b)
    (h : a + b = c) : (α₁ + α₂).comp β h = α₁.comp β h + α₂.comp β h := by ext; simp
@[simp] theorem comp_add {a b c : ℕ} (α : RelExt E X Y a) (β₁ β₂ : RelExt E Y Z b)
    (h : a + b = c) : α.comp (β₁ + β₂) h = α.comp β₁ h + α.comp β₂ h := by ext; simp
@[simp] theorem neg_comp {a b c : ℕ} (α : RelExt E X Y a) (β : RelExt E Y Z b) (h : a + b = c) :
    (-α).comp β h = -α.comp β h := by ext; simp
@[simp] theorem comp_neg {a b c : ℕ} (α : RelExt E X Y a) (β : RelExt E Y Z b) (h : a + b = c) :
    α.comp (-β) h = -α.comp β h := by ext; simp
@[simp] theorem zero_comp {a b c : ℕ} (β : RelExt E Y Z b) (h : a + b = c) :
    (0 : RelExt E X Y a).comp β h = 0 := by ext; simp
@[simp] theorem comp_zero {a b c : ℕ} (α : RelExt E X Y a) (h : a + b = c) :
    α.comp (0 : RelExt E Y Z b) h = 0 := by ext; simp
theorem sub_comp {a b c : ℕ} (α₁ α₂ : RelExt E X Y a) (β : RelExt E Y Z b) (h : a + b = c) :
    (α₁ - α₂).comp β h = α₁.comp β h - α₂.comp β h := by ext; simp [sub_eq_add_neg]
theorem comp_sub {a b c : ℕ} (α : RelExt E X Y a) (β₁ β₂ : RelExt E Y Z b) (h : a + b = c) :
    α.comp (β₁ - β₂) h = α.comp β₁ h - α.comp β₂ h := by ext; simp [sub_eq_add_neg]

variable (E X Y Z) in
/-- Yoneda composition in `RelExt` as a bilinear additive map. -/
noncomputable def bilinearComp (a b c : ℕ) (h : a + b = c) :
    RelExt E X Y a →+ RelExt E Y Z b →+ RelExt E X Z c :=
  AddMonoidHom.mk' (fun α ↦ AddMonoidHom.mk' (fun β ↦ α.comp β h) (fun _ _ ↦ comp_add _ _ _ h))
    (fun _ _ ↦ by ext1 _; simp)

@[simp] theorem bilinearComp_apply {a b c : ℕ} (h : a + b = c) (α : RelExt E X Y a)
    (β : RelExt E Y Z b) : bilinearComp E X Y Z a b c h α β = α.comp β h := (rfl)

/-- Postcomposition `RelExt E X Y a →+ RelExt E X Z b` with `β : RelExt E Y Z n`. -/
noncomputable abbrev postcomp {n : ℕ} (β : RelExt E Y Z n) (X : C) {a b : ℕ} (h : a + n = b) :
    RelExt E X Y a →+ RelExt E X Z b := (bilinearComp E X Y Z a n b h).flip β

/-- Precomposition `RelExt E Y Z a →+ RelExt E X Z b` with `α : RelExt E X Y n`. -/
noncomputable abbrev precomp {n : ℕ} (α : RelExt E X Y n) (Z : C) {a b : ℕ} (h : n + a = b) :
    RelExt E Y Z a →+ RelExt E X Z b := bilinearComp E X Y Z n a b h α

attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts in
/-- Extensionality for morphisms out of a binary biproduct in `RelExt`. -/
theorem biprod_ext {X₁ X₂ : C} {n : ℕ} {α β : RelExt E (X₁ ⊞ X₂) Y n}
    (h₁ : (mk₀ E biprod.inl).comp α (zero_add n) = (mk₀ E biprod.inl).comp β (zero_add n))
    (h₂ : (mk₀ E biprod.inr).comp α (zero_add n) = (mk₀ E biprod.inr).comp β (zero_add n)) :
    α = β := by
  apply ext
  have h₁' := congrArg RelExt.hom h₁; have h₂' := congrArg RelExt.hom h₂
  simp only [comp_hom, mk₀_hom, ShiftedHom.mk₀_comp] at h₁' h₂'
  let F := HomotopyCategory.Plus.singleFunctor C 0 ⋙ PlusDerivedCategory.Q E
  have : F.Additive := inferInstance
  exact BinaryCofan.IsColimit.hom_ext
    (isBinaryBilimitOfPreserves F (BinaryBiproduct.isBilimit X₁ X₂)).isColimit h₁' h₂'

end RelExt

end Core

/-! ### Conflation triangles and connecting extension classes -/

section ConflationTriangle

open CochainComplex HomologicalComplex

private noncomputable abbrev coneComplex (S : ShortComplex C) : CochainComplex C ℤ :=
  CochainComplex.mappingCone ((CochainComplex.singleFunctor C 0).map S.f)

private noncomputable def coneToSingle₃ (S : ShortComplex C) :
    coneComplex S ⟶ (CochainComplex.singleFunctor C 0).obj S.X₃ :=
  CochainComplex.mappingCone.desc ((CochainComplex.singleFunctor C 0).map S.f) 0
    ((CochainComplex.singleFunctor C 0).map S.g)
    (by simp [← Functor.map_comp, S.zero])

private lemma inr_coneToSingle₃ (S : ShortComplex C) :
    CochainComplex.mappingCone.inr ((CochainComplex.singleFunctor C 0).map S.f) ≫ coneToSingle₃ S =
      (CochainComplex.singleFunctor C 0).map S.g :=
  CochainComplex.mappingCone.inr_desc _ _ _ _

private lemma coneToSingle₃_naturality {S S' : ShortComplex C} (φ : S ⟶ S') :
    mappingCone.map ((singleFunctor C 0).map S.f) ((singleFunctor C 0).map S'.f)
        ((singleFunctor C 0).map φ.τ₁) ((singleFunctor C 0).map φ.τ₂)
        (by simp [← Functor.map_comp, φ.comm₁₂]) ≫ coneToSingle₃ S' =
      coneToSingle₃ S ≫ (singleFunctor C 0).map φ.τ₃ := by
  refine HomologicalComplex.hom_ext _ _ fun p ↦ ?_
  by_cases hp : p = 0
  · subst hp
    refine mappingCone.ext_from _ 1 0 rfl
      ((isZero_single_obj_X (.up ℤ) 0 S.X₁ 1 (by decide)).eq_of_src _ _) ?_
    have hcomm := congrArg (fun h ↦ HomologicalComplex.Hom.f h 0) (mappingCone.triangleMap
      ((singleFunctor C 0).map S.f) ((singleFunctor C 0).map S'.f)
      ((singleFunctor C 0).map φ.τ₁) ((singleFunctor C 0).map φ.τ₂)
      (by simp [← Functor.map_comp, φ.comm₁₂])).comm₂
    simp only [HomologicalComplex.comp_f, mappingCone.triangleMap_hom₂,
      mappingCone.triangleMap_hom₃] at hcomm ⊢
    change (mappingCone.inr ((singleFunctor C 0).map S.f)).f 0 ≫ _ =
      _ ≫ (mappingCone.inr ((singleFunctor C 0).map S'.f)).f 0 at hcomm
    rw [← Category.assoc, hcomm, Category.assoc, ← HomologicalComplex.comp_f, inr_coneToSingle₃,
      ← HomologicalComplex.comp_f, ← Functor.map_comp, φ.comm₂₃, Functor.map_comp,
      HomologicalComplex.comp_f, ← inr_coneToSingle₃, HomologicalComplex.comp_f, Category.assoc]
  · exact (isZero_single_obj_X (.up ℤ) 0 S'.X₃ p hp).eq_of_tgt _ _

private lemma acyclic_mappingCone_coneToSingle₃ (E : ExactStructure C) {S : ShortComplex C}
    (hS : E.Conflation S) : E.acyclic (mappingCone (coneToSingle₃ S)) := by
  let s := singleFunctor C 0; let φ₁ := s.map S.f; let π := coneToSingle₃ S
  let K := mappingCone φ₁; let M := mappingCone π
  let ι₁ : S.X₁ ⟶ M.X (-2) := (singleObjXSelf (.up ℤ) 0 S.X₁).inv ≫
    (mappingCone.inl φ₁).v 0 (-1) (by decide) ≫ (mappingCone.inl π).v (-1) (-2) (by decide)
  let π₁ : M.X (-2) ⟶ S.X₁ := (mappingCone.fst π).1.v (-2) (-1) rfl ≫
    (mappingCone.fst φ₁).1.v (-1) 0 rfl ≫ (singleObjXSelf (.up ℤ) 0 S.X₁).hom
  let ι₂ : S.X₂ ⟶ M.X (-1) := (singleObjXSelf (.up ℤ) 0 S.X₂).inv ≫
    (mappingCone.inr φ₁).f 0 ≫ (mappingCone.inl π).v 0 (-1) (by decide)
  let π₂ : M.X (-1) ⟶ S.X₂ := (mappingCone.fst π).1.v (-1) 0 rfl ≫
    (mappingCone.snd φ₁).v 0 0 (add_zero 0) ≫ (singleObjXSelf (.up ℤ) 0 S.X₂).hom
  let ι₃ : S.X₃ ⟶ M.X 0 := (singleObjXSelf (.up ℤ) 0 S.X₃).inv ≫ (mappingCone.inr π).f 0
  let π₃ : M.X 0 ⟶ S.X₃ :=
    (mappingCone.snd π).v 0 0 (add_zero 0) ≫ (singleObjXSelf (.up ℤ) 0 S.X₃).hom
  have h₁_hi : ι₁ ≫ π₁ = 𝟙 S.X₁ := by simp [ι₁, π₁, mappingCone.inl_v_fst_v_assoc]
  have h₁_ih : π₁ ≫ ι₁ = 𝟙 (M.X (-2)) :=
    mappingCone.ext_from π (-1) (-2) (by decide) (mappingCone.ext_from φ₁ 0 (-1) (by decide)
      (by simp [ι₁, π₁, M, mappingCone.inl_v_fst_v_assoc])
      ((isZero_single_obj_X (.up ℤ) 0 S.X₂ (-1) (by decide)).eq_of_src _ _))
      ((isZero_single_obj_X (.up ℤ) 0 S.X₃ (-2) (by decide)).eq_of_src _ _)
  have h₂_hi : ι₂ ≫ π₂ = 𝟙 S.X₂ := by
    simp [ι₂, π₂, mappingCone.inl_v_fst_v_assoc, mappingCone.inr_f_snd_v_assoc]
  have h₂_ih : π₂ ≫ ι₂ = 𝟙 (M.X (-1)) :=
    mappingCone.ext_from π 0 (-1) (by decide) (mappingCone.ext_from φ₁ 1 0 (by decide)
      ((isZero_single_obj_X (.up ℤ) 0 S.X₁ 1 (by decide)).eq_of_src _ _)
      (by simp [ι₂, π₂, M, mappingCone.inl_v_fst_v_assoc, mappingCone.inr_f_snd_v_assoc]))
      ((isZero_single_obj_X (.up ℤ) 0 S.X₃ (-1) (by decide)).eq_of_src _ _)
  have h₃_hi : ι₃ ≫ π₃ = 𝟙 S.X₃ := by simp [ι₃, π₃, mappingCone.inr_f_snd_v_assoc]
  have hK1 : IsZero (K.X 1) := (mappingCone.isZero_X_iff φ₁ 1).2
    ⟨isZero_single_obj_X (.up ℤ) 0 S.X₁ 2 (by decide),
      isZero_single_obj_X (.up ℤ) 0 S.X₂ 1 (by decide)⟩
  have h₃_ih : π₃ ≫ ι₃ = 𝟙 (M.X 0) := mappingCone.ext_from π 1 0 (by decide)
    (hK1.eq_of_src _ _) (by simp [ι₃, π₃, M, mappingCone.inr_f_snd_v_assoc])
  have hsingle {A B : C} (g : A ⟶ B) :
      (singleObjXSelf (.up ℤ) 0 A).inv ≫ (s.map g).f 0 =
        g ≫ (singleObjXSelf (.up ℤ) 0 B).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    simp [s, singleFunctor, single_map_f_self]
  have hd₂ : ι₁ ≫ M.d (-2) (-1) = -(S.f ≫ ι₂) := by
    simp only [ι₁, ι₂, Category.assoc]
    rw [mappingCone.inl_v_d π (-1) (-2) 0 (by decide) (by decide),
      (isZero_single_obj_X (.up ℤ) 0 S.X₃ (-1) (by decide)).eq_of_tgt (π.f (-1)) 0, zero_comp,
      zero_sub, Preadditive.comp_neg, Preadditive.comp_neg, ← Category.assoc _ (K.d (-1) 0),
      mappingCone.inl_v_d φ₁ 0 (-1) 1 (by decide) (by decide),
      (isZero_single_obj_X (.up ℤ) 0 S.X₁ 1 (by decide)).eq_of_tgt ((s.obj S.X₁).d 0 1) 0,
      zero_comp, sub_zero, Category.assoc]
    congr 1; rw [← Category.assoc, hsingle S.f, Category.assoc]
  have hd₁ : ι₂ ≫ M.d (-1) 0 = S.g ≫ ι₃ := by
    simp only [ι₂, ι₃, Category.assoc]
    rw [mappingCone.inl_v_d π 0 (-1) 1 (by decide) (by decide),
      hK1.eq_of_tgt (K.d 0 1) 0, zero_comp, sub_zero, ← Category.assoc _ (π.f 0),
      ← comp_f, inr_coneToSingle₃, ← Category.assoc, hsingle S.g, Category.assoc]
  have hM_zero : ∀ m : ℤ, m ≠ -2 → m ≠ -1 → m ≠ 0 → IsZero (M.X m) := fun m hm2 hm1 hm0 ↦ by
    rw [mappingCone.isZero_X_iff, mappingCone.isZero_X_iff]
    exact ⟨⟨isZero_single_obj_X (.up ℤ) 0 S.X₁ (m + 1 + 1) (by lia),
      isZero_single_obj_X (.up ℤ) 0 S.X₂ (m + 1) (by lia)⟩,
      isZero_single_obj_X (.up ℤ) 0 S.X₃ m hm0⟩
  have hneg (k : ℕ) : IsZero (M.X (Int.negSucc (k + 2))) := by
    rw [Int.negSucc_eq]; exact hM_zero _ (by omega) (by omega) (by omega)
  have hpos (k : ℕ) : IsZero (M.X (Int.ofNat (k + 1))) :=
    hM_zero _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  let Z : ℤ → C | Int.negSucc 0 => S.X₁ | Int.ofNat 0 => S.X₃ | _ => 0
  let i : ∀ m, Z m ⟶ M.X m
    | Int.negSucc 0 => S.f ≫ ι₂ | Int.ofNat 0 => ι₃
    | Int.negSucc (_ + 1) | Int.ofNat (_ + 1) => 0
  let p : ∀ m, M.X m ⟶ Z (m + 1)
    | Int.negSucc 1 => -π₁ | Int.negSucc 0 => π₂ ≫ S.g | _ => 0
  let zeroSplit {m : ℤ} (hm : IsZero (M.X m)) :
      ShortComplex.Splitting (ShortComplex.mk (0 : 0 ⟶ M.X m) 0 Limits.zero_comp) :=
    { r := 0, s := 0, f_r := (isZero_zero C).eq_of_src _ _,
      s_g := (isZero_zero C).eq_of_src _ _, id := hm.eq_of_src _ _ }
  refine AcyclicData.acyclic
    { Z := Z, i := i, p := p,
      zero := fun m ↦ match m with
        | Int.negSucc 1 => by change 0 ≫ (-π₁) = 0; simp
        | Int.ofNat 0 => by change ι₃ ≫ 0 = 0; simp
        | Int.negSucc (_ + 2) | Int.ofNat (_ + 1) => by dsimp only [i, p]; exact zero_comp
        | Int.negSucc 0 => by
          change (S.f ≫ ι₂) ≫ (π₂ ≫ S.g) = 0
          rw [Category.assoc, ← Category.assoc ι₂ π₂, h₂_hi, Category.id_comp, S.zero]
      conflation := fun m ↦ match m with
        | Int.negSucc 1 => E.conflation_of_splitting
          { r := 0, s := -ι₁, f_r := (isZero_zero C).eq_of_src _ _,
            s_g := by change (-ι₁) ≫ (-π₁) = 𝟙 S.X₁; simp [h₁_hi],
            id := by
              simp only [Limits.zero_comp, zero_add]; change (-π₁) ≫ (-ι₁) = _
              simp only [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, h₁_ih]; rfl }
        | Int.negSucc 0 => E.conflation_of_iso (S := S) (ShortComplex.isoMk (Iso.refl _)
            ({ hom := ι₂, inv := π₂, hom_inv_id := h₂_hi, inv_hom_id := h₂_ih } :
              S.X₂ ≅ M.X (-1)) (Iso.refl _)
            (by change 𝟙 S.X₁ ≫ (S.f ≫ ι₂) = S.f ≫ ι₂; simp)
            (by change ι₂ ≫ (π₂ ≫ S.g) = S.g ≫ 𝟙 S.X₃; simp [← Category.assoc, h₂_hi])) hS
        | Int.ofNat 0 => E.conflation_of_splitting
          { r := π₃, s := 0, f_r := h₃_hi, s_g := (isZero_zero C).eq_of_src _ _,
            id := by change π₃ ≫ ι₃ + 0 ≫ 0 = 𝟙 (M.X 0); simp [h₃_ih] }
        | Int.negSucc (k + 2) => E.conflation_of_splitting (zeroSplit (hneg k))
        | Int.ofNat (k + 1) => E.conflation_of_splitting (zeroSplit (hpos k))
      fac := fun m ↦ match m with
        | Int.negSucc 1 => by
          have : IsIso ι₁ := ⟨⟨π₁, h₁_hi, h₁_ih⟩⟩
          change (-π₁) ≫ (S.f ≫ ι₂) = M.d (-2) (-1)
          rw [← cancel_epi ι₁, Preadditive.neg_comp, Preadditive.comp_neg, ← Category.assoc,
            h₁_hi, Category.id_comp, hd₂]
        | Int.negSucc 0 => by
          have : IsIso ι₂ := ⟨⟨π₂, h₂_hi, h₂_ih⟩⟩
          change (π₂ ≫ S.g) ≫ ι₃ = M.d (-1) 0
          rw [← cancel_epi ι₂, ← Category.assoc ι₂, ← Category.assoc ι₂ π₂ S.g, h₂_hi,
            Category.id_comp, hd₁]
        | Int.ofNat 0 => by
          dsimp [Z, i, p]; rw [zero_comp]
          exact ((hM_zero 1 (by decide) (by decide) (by decide)).eq_of_tgt _ _).symm
        | Int.negSucc (k + 2) => (hneg k).eq_of_src _ _
        | Int.ofNat (k + 1) => (hpos k).eq_of_src _ _ }

private noncomputable def conePlusObj (S : ShortComplex C) : HomotopyCategory.Plus C :=
  ⟨(HomotopyCategory.quotient C (.up ℤ)).obj (coneComplex S),
    (HomotopyCategory.plus_quotient_obj_iff _).2
      ⟨-1, isStrictlyGE_mappingCone _ 0 0 (-1) (by decide) (by decide)⟩⟩

private noncomputable def coneToSingle₃Plus (S : ShortComplex C) :
    conePlusObj S ⟶ (HomotopyCategory.Plus.singleFunctor C 0).obj S.X₃ :=
  ObjectProperty.homMk ((HomotopyCategory.quotient C (.up ℤ)).map (coneToSingle₃ S))

private noncomputable def coneInrPlus (S : ShortComplex C) :
    (HomotopyCategory.Plus.singleFunctor C 0).obj S.X₂ ⟶ conePlusObj S :=
  ObjectProperty.homMk
    ((HomotopyCategory.quotient C (.up ℤ)).map (mappingCone.inr ((singleFunctor C 0).map S.f)))

private noncomputable def coneMor₃Plus (S : ShortComplex C) :
    conePlusObj S ⟶ ((HomotopyCategory.Plus.singleFunctor C 0).obj S.X₁)⟦(1 : ℤ)⟧ :=
  ObjectProperty.homMk
    ((HomotopyCategory.quotient C (.up ℤ)).map
        (mappingCone.triangle ((singleFunctor C 0).map S.f)).mor₃ ≫
      ((HomotopyCategory.quotient C (.up ℤ)).commShiftIso (1 : ℤ)).hom.app
        ((singleFunctor C 0).obj S.X₁) ≫
      ((HomotopyCategory.Plus.ι C).commShiftIso (1 : ℤ)).inv.app
        ((HomotopyCategory.Plus.singleFunctor C 0).obj S.X₁))

private lemma coneInrPlus_coneToSingle₃Plus (S : ShortComplex C) :
    coneInrPlus S ≫ coneToSingle₃Plus S = (HomotopyCategory.Plus.singleFunctor C 0).map S.g := by
  ext : 1
  change (HomotopyCategory.quotient C (.up ℤ)).map _ ≫
      (HomotopyCategory.quotient C (.up ℤ)).map _ = _
  rw [← Functor.map_comp, inr_coneToSingle₃]; rfl

private lemma acyclicPlus_trW_coneToSingle₃Plus (E : ExactStructure C) {S : ShortComplex C}
    (hS : E.Conflation S) : E.acyclicPlus.trW (coneToSingle₃Plus S) :=
  (E.acyclicPlus_trW_iff _).2 (E.homotopyAcyclic_trW_quotient_map (coneToSingle₃ S)
    (acyclic_mappingCone_coneToSingle₃ E hS))

private noncomputable def coneTrianglePlus (S : ShortComplex C) :
    Triangle (HomotopyCategory.Plus C) :=
  Triangle.mk ((HomotopyCategory.Plus.singleFunctor C 0).map S.f) (coneInrPlus S)
    (coneMor₃Plus S)

private lemma coneTrianglePlus_distinguished (S : ShortComplex C) :
    coneTrianglePlus S ∈ distTriang (HomotopyCategory.Plus C) := by
  change (HomotopyCategory.Plus.ι C).mapTriangle.obj (coneTrianglePlus S) ∈
    distTriang (HomotopyCategory C (.up ℤ))
  let T₂ := mappingCone.triangleh ((singleFunctor C 0).map S.f)
  refine isomorphic_distinguished _
    (HomotopyCategory.mappingCone_triangleh_distinguished ((singleFunctor C 0).map S.f)) _
    (Triangle.isoMk _ T₂ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
  · dsimp [coneTrianglePlus, T₂]; exact (Category.comp_id _).trans (Category.id_comp _).symm
  · dsimp [coneTrianglePlus, coneInrPlus, T₂]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · dsimp [coneTrianglePlus, coneMor₃Plus, conePlusObj, T₂, Triangle.mk]
    let M := (HomotopyCategory.quotient C (.up ℤ)).map
      (mappingCone.triangle ((singleFunctor C 0).map S.f)).mor₃
    let f := ((HomotopyCategory.quotient C (.up ℤ)).commShiftIso (1 : ℤ)).hom.app
      ((singleFunctor C 0).obj S.X₁)
    let e := ((HomotopyCategory.Plus.ι C).commShiftIso (1 : ℤ)).app
      ((HomotopyCategory.Plus.singleFunctor C 0).obj S.X₁)
    refine (congrArg (· ≫ _) ((Category.assoc _ _ _).trans
      (congrArg (M ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (f ≫ ·) e.inv_hom_id).trans (Category.comp_id f)))))).trans ?_
    exact (congrArg ((M ≫ f) ≫ ·) (_root_.CategoryTheory.Functor.map_id _ _)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)

namespace RelExt

/-- The connecting class in `RelExt E S.X₃ S.X₁ 1` attached to an `E`-conflation `S`. -/
noncomputable def extClass (E : ExactStructure C) (S : ShortComplex C) (hS : E.Conflation S) :
    RelExt E S.X₃ S.X₁ 1 :=
  have : IsIso ((PlusDerivedCategory.Q E).map (coneToSingle₃Plus S)) :=
    Localization.inverts (PlusDerivedCategory.Q E) E.acyclicPlus.trW _
      (acyclicPlus_trW_coneToSingle₃Plus E hS)
  (inv ((PlusDerivedCategory.Q E).map (coneToSingle₃Plus S)) ≫
    (PlusDerivedCategory.Q E).map (coneMor₃Plus S) ≫
    ((PlusDerivedCategory.Q E).commShiftIso (1 : ℤ)).hom.app _ :
    singlePlus E S.X₃ ⟶ (singlePlus E S.X₁)⟦(1 : ℤ)⟧)

end RelExt

/-- The distinguished triangle in `E.PlusDerivedCategory` attached to an `E`-conflation `S`. -/
@[expose]
noncomputable def conflationTriangle (E : ExactStructure C) (S : ShortComplex C)
    (hS : E.Conflation S) : Triangle E.PlusDerivedCategory :=
  Triangle.mk
    ((PlusDerivedCategory.Q E).map ((HomotopyCategory.Plus.singleFunctor C 0).map S.f))
    ((PlusDerivedCategory.Q E).map ((HomotopyCategory.Plus.singleFunctor C 0).map S.g))
    (RelExt.extClass E S hS).hom

@[simp] theorem conflationTriangle_obj₁ (E : ExactStructure C) (S : ShortComplex C)
    (hS : E.Conflation S) : (conflationTriangle E S hS).obj₁ =
      (PlusDerivedCategory.Q E).obj ((HomotopyCategory.Plus.singleFunctor C 0).obj S.X₁) := (rfl)
@[simp] theorem conflationTriangle_obj₂ (E : ExactStructure C) (S : ShortComplex C)
    (hS : E.Conflation S) : (conflationTriangle E S hS).obj₂ =
      (PlusDerivedCategory.Q E).obj ((HomotopyCategory.Plus.singleFunctor C 0).obj S.X₂) := (rfl)
@[simp] theorem conflationTriangle_obj₃ (E : ExactStructure C) (S : ShortComplex C)
    (hS : E.Conflation S) : (conflationTriangle E S hS).obj₃ =
      (PlusDerivedCategory.Q E).obj ((HomotopyCategory.Plus.singleFunctor C 0).obj S.X₃) := (rfl)
@[simp] theorem conflationTriangle_mor₁ (E : ExactStructure C) (S : ShortComplex C)
    (hS : E.Conflation S) : (conflationTriangle E S hS).mor₁ =
      (PlusDerivedCategory.Q E).map ((HomotopyCategory.Plus.singleFunctor C 0).map S.f) := (rfl)
@[simp] theorem conflationTriangle_mor₂ (E : ExactStructure C) (S : ShortComplex C)
    (hS : E.Conflation S) : (conflationTriangle E S hS).mor₂ =
      (PlusDerivedCategory.Q E).map ((HomotopyCategory.Plus.singleFunctor C 0).map S.g) := (rfl)

/-- The triangle `conflationTriangle E S hS` is distinguished in `E.PlusDerivedCategory`. -/
theorem conflationTriangle_distinguished (E : ExactStructure C) (S : ShortComplex C)
    (hS : E.Conflation S) : conflationTriangle E S hS ∈ distTriang E.PlusDerivedCategory := by
  have : IsIso ((PlusDerivedCategory.Q E).map (coneToSingle₃Plus S)) :=
    Localization.inverts (PlusDerivedCategory.Q E) E.acyclicPlus.trW _
      (acyclicPlus_trW_coneToSingle₃Plus E hS)
  refine isomorphic_distinguished _
    (Functor.map_distinguished (PlusDerivedCategory.Q E) _ (coneTrianglePlus_distinguished S)) _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
      (asIso ((PlusDerivedCategory.Q E).map (coneToSingle₃Plus S))).symm ?_ ?_ ?_)
  · dsimp [conflationTriangle, coneTrianglePlus]; simp only [Category.id_comp, Category.comp_id]
  · dsimp [conflationTriangle, coneTrianglePlus]
    rw [Category.id_comp, ← coneInrPlus_coneToSingle₃Plus S, Functor.map_comp,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · dsimp [conflationTriangle, coneTrianglePlus]
    simp only [_root_.CategoryTheory.Functor.map_id, Category.comp_id]; rfl

namespace RelExt

@[simp] theorem extClass_hom (E : ExactStructure C) (S : ShortComplex C) (hS : E.Conflation S) :
    (extClass E S hS).hom = (conflationTriangle E S hS).mor₃ := (rfl)

theorem conflationTriangle_mor₃ (E : ExactStructure C) (S : ShortComplex C)
    (hS : E.Conflation S) : (conflationTriangle E S hS).mor₃ = (extClass E S hS).hom := (rfl)

@[simp] theorem comp_extClass {E : ExactStructure C} {S : ShortComplex C} (hS : E.Conflation S) :
    (mk₀ E S.g).comp (extClass E S hS) (zero_add 1) = 0 := by
  ext; rw [comp_hom, mk₀_hom, ShiftedHom.mk₀_comp, extClass_hom, ← conflationTriangle_mor₂,
    zero_hom]
  exact comp_distTriang_mor_zero₂₃ _ (conflationTriangle_distinguished E S hS)

@[simp] theorem comp_extClass_assoc {E : ExactStructure C} {S : ShortComplex C}
    (hS : E.Conflation S) {Y : C} {n n' : ℕ} (γ : RelExt E S.X₁ Y n) (h : 1 + n = n') :
    (mk₀ E S.g).comp ((extClass E S hS).comp γ h) (zero_add n') = 0 := by
  rw [← comp_assoc (a₁₂ := 1) _ _ _ (by lia) (by lia) (by lia), comp_extClass, zero_comp]

@[simp] theorem extClass_comp {E : ExactStructure C} {S : ShortComplex C} (hS : E.Conflation S) :
    (extClass E S hS).comp (mk₀ E S.f) (add_zero 1) = 0 := by
  ext; rw [comp_hom, mk₀_hom, ShiftedHom.comp_mk₀, extClass_hom, ← conflationTriangle_mor₁,
    zero_hom]
  exact comp_distTriang_mor_zero₃₁ _ (conflationTriangle_distinguished E S hS)

@[simp] theorem extClass_comp_assoc {E : ExactStructure C} {S : ShortComplex C}
    (hS : E.Conflation S) {Y : C} {n n' : ℕ} (γ : RelExt E S.X₂ Y n) (h : 1 + n = n') :
    (extClass E S hS).comp ((mk₀ E S.f).comp γ (zero_add n)) h = 0 := by
  rw [← comp_assoc (a₁₂ := 1) _ _ _ (by lia) (by lia) (by lia), extClass_comp, zero_comp]

/-- Naturality of the connecting class `extClass` with respect to morphisms of conflations. -/
theorem extClass_naturality {E : ExactStructure C} {S S' : ShortComplex C}
    (hS : E.Conflation S) (hS' : E.Conflation S') (φ : S ⟶ S') :
    (extClass E S hS).comp (mk₀ E φ.τ₁) (add_zero 1) =
      (mk₀ E φ.τ₃).comp (extClass E S' hS') (zero_add 1) := by
  ext; simp only [comp_hom, mk₀_hom, ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp]
  let Q := PlusDerivedCategory.Q E; let q := HomotopyCategory.quotient C (.up ℤ)
  let ι := HomotopyCategory.Plus.ι C; let s := singleFunctor C 0
  let sp := HomotopyCategory.Plus.singleFunctor C 0
  have : IsIso (Q.map (coneToSingle₃Plus S)) :=
    Localization.inverts Q E.acyclicPlus.trW _ (acyclicPlus_trW_coneToSingle₃Plus E hS)
  have : IsIso (Q.map (coneToSingle₃Plus S')) :=
    Localization.inverts Q E.acyclicPlus.trW _ (acyclicPlus_trW_coneToSingle₃Plus E hS')
  change (inv (Q.map (coneToSingle₃Plus S)) ≫ Q.map (coneMor₃Plus S) ≫
      (Q.commShiftIso (1 : ℤ)).hom.app _) ≫ (Q.map (sp.map φ.τ₁))⟦(1 : ℤ)⟧' =
    Q.map (sp.map φ.τ₃) ≫ (inv (Q.map (coneToSingle₃Plus S')) ≫ Q.map (coneMor₃Plus S') ≫
      (Q.commShiftIso (1 : ℤ)).hom.app _)
  let m₀ := mappingCone.map (s.map S.f) (s.map S'.f) (s.map φ.τ₁) (s.map φ.τ₂)
    (by simp [s, ← Functor.map_comp, φ.comm₁₂])
  let m : conePlusObj S ⟶ conePlusObj S' := ObjectProperty.homMk (q.map m₀)
  have hm₁ : m ≫ coneToSingle₃Plus S' = coneToSingle₃Plus S ≫ sp.map φ.τ₃ := by
    ext : 1
    change q.map m₀ ≫ q.map (coneToSingle₃ S') = q.map (coneToSingle₃ S) ≫ q.map (s.map φ.τ₃)
    simpa only [Functor.map_comp] using congrArg q.map (coneToSingle₃_naturality φ)
  have hm₃ : m ≫ coneMor₃Plus S' = coneMor₃Plus S ≫ (sp.map φ.τ₁)⟦(1 : ℤ)⟧' := by
    ext : 1
    have htri := congrArg q.map (mappingCone.triangleMap (s.map S.f) (s.map S'.f)
      (s.map φ.τ₁) (s.map φ.τ₂) (by simp [s, ← Functor.map_comp, φ.comm₁₂])).comm₃
    simp only [mappingCone.triangleMap_hom₁, mappingCone.triangleMap_hom₃,
      Functor.map_comp] at htri
    have hq := (q.commShiftIso (1 : ℤ)).hom.naturality (s.map φ.τ₁)
    have hι := (ι.commShiftIso (1 : ℤ)).inv.naturality (sp.map φ.τ₁)
    dsimp at hq hι
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) htri.symm).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hq).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hι).trans (Category.assoc _ _ _).symm)))
  have hnatQ : (Q.commShiftIso (1 : ℤ)).hom.app (sp.obj S.X₁) ≫ (Q.map (sp.map φ.τ₁))⟦(1 : ℤ)⟧' =
      Q.map ((sp.map φ.τ₁)⟦(1 : ℤ)⟧') ≫ (Q.commShiftIso (1 : ℤ)).hom.app (sp.obj S'.X₁) :=
    ((Q.commShiftIso (1 : ℤ)).hom.naturality (sp.map φ.τ₁)).symm
  rw [Category.assoc, IsIso.inv_comp_eq, Category.assoc, hnatQ]
  have hm₁Q : Q.map (coneToSingle₃Plus S) ≫ Q.map (sp.map φ.τ₃) =
      Q.map m ≫ Q.map (coneToSingle₃Plus S') := by simp only [← Functor.map_comp, hm₁]
  have hm₃Q : Q.map m ≫ Q.map (coneMor₃Plus S') = Q.map (coneMor₃Plus S) ≫
      Q.map ((sp.map φ.τ₁)⟦(1 : ℤ)⟧') := by simp only [← Functor.map_comp, hm₃]
  rw [reassoc_of% hm₁Q, IsIso.hom_inv_id_assoc, ← Category.assoc, ← Category.assoc, hm₃Q]

end RelExt

end ConflationTriangle

/-! ### Long exact sequences for `RelExt` -/

section LongExact

namespace RelExt

variable {E : ExactStructure C} {S : ShortComplex C} (hS : E.Conflation S)

private lemma hom_comp_singlePlus_map_shift {X Y Z : C} {n : ℕ} (x : RelExt E X Y n) (f : Y ⟶ Z) :
    x.hom ≫ ((PlusDerivedCategory.Q E).map
        ((HomotopyCategory.Plus.singleFunctor C 0).map f))⟦(n : ℤ)⟧' =
      (x.comp (mk₀ E f) (add_zero n)).hom := by
  simp only [comp_hom, mk₀_hom]; exact (ShiftedHom.comp_mk₀ x.hom (0 : ℤ) rfl _).symm

private lemma singlePlus_map_comp_hom {X Y Z : C} (f : X ⟶ Y) {n : ℕ} (x : RelExt E Y Z n) :
    (PlusDerivedCategory.Q E).map ((HomotopyCategory.Plus.singleFunctor C 0).map f) ≫ x.hom =
      ((mk₀ E f).comp x (zero_add n)).hom := by
  simp only [comp_hom, mk₀_hom]; exact (ShiftedHom.mk₀_comp (0 : ℤ) rfl _ x.hom).symm

private lemma preadditiveCoyoneda_homologySequenceδ_apply {X : C} {n₀ n₁ : ℕ}
    (x : RelExt E X S.X₃ n₀) (h : n₀ + 1 = n₁) :
    (preadditiveCoyoneda.obj (Opposite.op (singlePlus E X))).homologySequenceδ
        (conflationTriangle E S hS) n₀ n₁ (by lia) x.hom = (x.comp (extClass E S hS) h).hom :=
  Pretriangulated.preadditiveCoyoneda_homologySequenceδ_apply
    (conflationTriangle E S hS) n₀ n₁ (by lia) x.hom

private lemma preadditiveYoneda_homologySequenceδ_apply {Y : C} {n₀ n₁ : ℕ}
    (x : RelExt E S.X₁ Y n₀) (h : 1 + n₀ = n₁) :
    (preadditiveYoneda.obj (singlePlus E Y)).homologySequenceδ
        ((triangleOpEquivalence _).functor.obj (Opposite.op (conflationTriangle E S hS)))
        n₀ n₁ (by lia) x.hom = ((extClass E S hS).comp x h).hom :=
  Pretriangulated.preadditiveYoneda_homologySequenceδ_apply (conflationTriangle E S hS) n₀ n₁
    (by lia) (x.hom : (conflationTriangle E S hS).obj₁ ⟶ (singlePlus E Y)⟦(n₀ : ℤ)⟧)

private lemma exact_of_homAddEquiv {S₁ S₂ : ShortComplex AddCommGrpCat}
    (e₁ : S₁.X₁ ≃+ S₂.X₁) (e₂ : S₁.X₂ ≃+ S₂.X₂) (e₃ : S₁.X₃ ≃+ S₂.X₃)
    (hf : S₂.f.hom.comp e₁.toAddMonoidHom = e₂.toAddMonoidHom.comp S₁.f.hom)
    (hg : S₂.g.hom.comp e₂.toAddMonoidHom = e₃.toAddMonoidHom.comp S₁.g.hom)
    (H : S₂.Exact) : S₁.Exact := by
  rw [ShortComplex.ab_exact_iff_function_exact] at H ⊢
  exact Function.Exact.of_ladder_addEquiv_of_exact' (e₁ := e₁) (e₂ := e₂) (e₃ := e₃) hf hg H

section Covariant

variable (X : C)

include hS in
/-- Exactness at `RelExt E X S.X₂ n` in the covariant long exact sequence. -/
theorem covariant_exact₂' (n : ℕ) :
    (ShortComplex.mk (AddCommGrpCat.ofHom ((mk₀ E S.f).postcomp X (add_zero n)))
      (AddCommGrpCat.ofHom ((mk₀ E S.g).postcomp X (add_zero n))) (by
        ext x; simp [bilinearComp_apply, S.zero])).Exact :=
  exact_of_homAddEquiv homAddEquiv homAddEquiv homAddEquiv
    (by ext x; exact hom_comp_singlePlus_map_shift x S.f)
    (by ext x; exact hom_comp_singlePlus_map_shift x S.g)
    ((preadditiveCoyoneda.obj (Opposite.op (singlePlus E X))).homologySequence_exact₂
      (conflationTriangle E S hS) (conflationTriangle_distinguished E S hS) n)

/-- Exactness at `RelExt E X S.X₃ n₀` in the covariant long exact sequence. -/
theorem covariant_exact₃' (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    (ShortComplex.mk (AddCommGrpCat.ofHom ((mk₀ E S.g).postcomp X (add_zero n₀)))
      (AddCommGrpCat.ofHom ((extClass E S hS).postcomp X h)) (by
        ext x; simp [bilinearComp_apply])).Exact :=
  exact_of_homAddEquiv homAddEquiv homAddEquiv homAddEquiv
    (by ext x; exact hom_comp_singlePlus_map_shift x S.g)
    (by ext x; exact preadditiveCoyoneda_homologySequenceδ_apply hS x h)
    ((preadditiveCoyoneda.obj (Opposite.op (singlePlus E X))).homologySequence_exact₃
      (conflationTriangle E S hS) (conflationTriangle_distinguished E S hS) n₀ n₁ (by lia))

/-- Exactness at `RelExt E X S.X₁ n₁` in the covariant long exact sequence. -/
theorem covariant_exact₁' (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    (ShortComplex.mk (AddCommGrpCat.ofHom ((extClass E S hS).postcomp X h))
      (AddCommGrpCat.ofHom ((mk₀ E S.f).postcomp X (add_zero n₁))) (by
        ext x; simp [bilinearComp_apply])).Exact :=
  exact_of_homAddEquiv homAddEquiv homAddEquiv homAddEquiv
    (by ext x; exact preadditiveCoyoneda_homologySequenceδ_apply hS x h)
    (by ext x; exact hom_comp_singlePlus_map_shift x S.f)
    ((preadditiveCoyoneda.obj (Opposite.op (singlePlus E X))).homologySequence_exact₁
      (conflationTriangle E S hS) (conflationTriangle_distinguished E S hS) n₀ n₁ (by lia))

variable {X}

/-- Covariant exactness at `RelExt E X S.X₁ n₁`. -/
theorem covariant_exact₁ {n₁ : ℕ} (x₁ : RelExt E X S.X₁ n₁)
    (hx₁ : x₁.comp (mk₀ E S.f) (add_zero n₁) = 0) {n₀ : ℕ} (hn₀ : n₀ + 1 = n₁) :
    ∃ x₃ : RelExt E X S.X₃ n₀, x₃.comp (extClass E S hS) hn₀ = x₁ :=
  (ShortComplex.ab_exact_iff _).mp (covariant_exact₁' hS X n₀ n₁ hn₀) x₁ hx₁

include hS in
/-- Covariant exactness at `RelExt E X S.X₂ n`. -/
theorem covariant_exact₂ {n : ℕ} (x₂ : RelExt E X S.X₂ n)
    (hx₂ : x₂.comp (mk₀ E S.g) (add_zero n) = 0) :
    ∃ x₁ : RelExt E X S.X₁ n, x₁.comp (mk₀ E S.f) (add_zero n) = x₂ :=
  (ShortComplex.ab_exact_iff _).mp (covariant_exact₂' hS X n) x₂ hx₂

/-- Covariant exactness at `RelExt E X S.X₃ n₀`. -/
theorem covariant_exact₃ {n₀ : ℕ} (x₃ : RelExt E X S.X₃ n₀) {n₁ : ℕ} (hn₁ : n₀ + 1 = n₁)
    (hx₃ : x₃.comp (extClass E S hS) hn₁ = 0) :
    ∃ x₂ : RelExt E X S.X₂ n₀, x₂.comp (mk₀ E S.g) (add_zero n₀) = x₃ :=
  (ShortComplex.ab_exact_iff _).mp (covariant_exact₃' hS X n₀ n₁ hn₁) x₃ hx₃

end Covariant

section Contravariant

variable (Y : C)

include hS in
/-- Exactness at `RelExt E S.X₂ Y n` in the contravariant long exact sequence. -/
theorem contravariant_exact₂' (n : ℕ) :
    (ShortComplex.mk (AddCommGrpCat.ofHom ((mk₀ E S.g).precomp Y (zero_add n)))
      (AddCommGrpCat.ofHom ((mk₀ E S.f).precomp Y (zero_add n))) (by
        ext x; simp [bilinearComp_apply, S.zero])).Exact :=
  exact_of_homAddEquiv homAddEquiv homAddEquiv homAddEquiv
    (by ext x; exact singlePlus_map_comp_hom S.g x)
    (by ext x; exact singlePlus_map_comp_hom S.f x)
    ((preadditiveYoneda.obj (singlePlus E Y)).homologySequence_exact₂
      ((triangleOpEquivalence _).functor.obj (Opposite.op (conflationTriangle E S hS)))
      (op_distinguished _ (conflationTriangle_distinguished E S hS)) n)

/-- Exactness at `RelExt E S.X₁ Y n₀` in the contravariant long exact sequence. -/
theorem contravariant_exact₁' (n₀ n₁ : ℕ) (h : 1 + n₀ = n₁) :
    (ShortComplex.mk (AddCommGrpCat.ofHom ((mk₀ E S.f).precomp Y (zero_add n₀)))
      (AddCommGrpCat.ofHom ((extClass E S hS).precomp Y h)) (by
        ext x; simp [bilinearComp_apply])).Exact :=
  exact_of_homAddEquiv homAddEquiv homAddEquiv homAddEquiv
    (by ext x; exact singlePlus_map_comp_hom S.f x)
    (by ext x; exact preadditiveYoneda_homologySequenceδ_apply hS x h)
    ((preadditiveYoneda.obj (singlePlus E Y)).homologySequence_exact₃
      ((triangleOpEquivalence _).functor.obj (Opposite.op (conflationTriangle E S hS)))
      (op_distinguished _ (conflationTriangle_distinguished E S hS)) n₀ n₁ (by lia))

/-- Exactness at `RelExt E S.X₃ Y n₁` in the contravariant long exact sequence. -/
theorem contravariant_exact₃' (n₀ n₁ : ℕ) (h : 1 + n₀ = n₁) :
    (ShortComplex.mk (AddCommGrpCat.ofHom ((extClass E S hS).precomp Y h))
      (AddCommGrpCat.ofHom ((mk₀ E S.g).precomp Y (zero_add n₁))) (by
        ext x; simp [bilinearComp_apply])).Exact :=
  exact_of_homAddEquiv homAddEquiv homAddEquiv homAddEquiv
    (by ext x; exact preadditiveYoneda_homologySequenceδ_apply hS x h)
    (by ext x; exact singlePlus_map_comp_hom S.g x)
    ((preadditiveYoneda.obj (singlePlus E Y)).homologySequence_exact₁
      ((triangleOpEquivalence _).functor.obj (Opposite.op (conflationTriangle E S hS)))
      (op_distinguished _ (conflationTriangle_distinguished E S hS)) n₀ n₁ (by lia))

variable {Y}

/-- Contravariant exactness at `RelExt E S.X₁ Y n₀`. -/
theorem contravariant_exact₁ {n₀ : ℕ} (x₁ : RelExt E S.X₁ Y n₀) {n₁ : ℕ} (hn₁ : 1 + n₀ = n₁)
    (hx₁ : (extClass E S hS).comp x₁ hn₁ = 0) :
    ∃ x₂ : RelExt E S.X₂ Y n₀, (mk₀ E S.f).comp x₂ (zero_add n₀) = x₁ :=
  (ShortComplex.ab_exact_iff _).mp (contravariant_exact₁' hS Y n₀ n₁ hn₁) x₁ hx₁

include hS in
/-- Contravariant exactness at `RelExt E S.X₂ Y n`. -/
theorem contravariant_exact₂ {n : ℕ} (x₂ : RelExt E S.X₂ Y n)
    (hx₂ : (mk₀ E S.f).comp x₂ (zero_add n) = 0) :
    ∃ x₃ : RelExt E S.X₃ Y n, (mk₀ E S.g).comp x₃ (zero_add n) = x₂ :=
  (ShortComplex.ab_exact_iff _).mp (contravariant_exact₂' hS Y n) x₂ hx₂

/-- Contravariant exactness at `RelExt E S.X₃ Y n₁`. -/
theorem contravariant_exact₃ {n₁ : ℕ} (x₃ : RelExt E S.X₃ Y n₁)
    (hx₃ : (mk₀ E S.g).comp x₃ (zero_add n₁) = 0) {n₀ : ℕ} (hn₀ : 1 + n₀ = n₁) :
    ∃ x₁ : RelExt E S.X₁ Y n₀, (extClass E S hS).comp x₁ hn₀ = x₃ :=
  (ShortComplex.ab_exact_iff _).mp (contravariant_exact₃' hS Y n₀ n₁ hn₀) x₃ hx₃

end Contravariant

end RelExt

end LongExact

/-! ### Degree-0 isomorphism, vanishing on injectives/projectives, and `Ext¹` bridge -/

section VanishingAndBridges

open CochainComplex HomologicalComplex CochainComplex.HomComplex

private noncomputable def postcompIsoAddEquiv {D : Type*} [Category D] [Preadditive D] (A : D)
    {B B' : D} (e : B ≅ B') : (A ⟶ B) ≃+ (A ⟶ B') where
  toFun f := f ≫ e.hom; invFun g := g ≫ e.inv
  left_inv _ := by simp
  right_inv _ := by simp
  map_add' _ _ := by simp

namespace RelExt

variable {E : ExactStructure C}

/-- Positive-degree relative `Ext` into an `E`-injective object vanishes (without requiring
`E.EnoughInjectives`). -/
theorem eq_zero_of_isInjective {Y : C} (hY : E.isInjective Y) (X : C) (n : ℕ)
    (ξ : RelExt E X Y (n + 1)) : ξ = 0 := by
  let I₀ := (CochainComplex.singleFunctor C 0).obj Y
  let Ip := (HomotopyCategory.Plus.singleFunctor C 0).obj Y
  have hI₀ : ∀ k : ℤ, E.isInjective (I₀.X k) := fun k ↦ by
    by_cases hk : k = 0
    · subst hk; exact E.isInjective.prop_of_iso (singleObjXSelf (.up ℤ) 0 Y).symm hY
    · exact E.isInjective.prop_of_isZero (isZero_single_obj_X (.up ℤ) 0 Y k hk)
  have hIp : E.injectivePlus Ip := (E.injectivePlus_iff Ip).2
    ((E.plusInjective_iff _).2 ⟨I₀, ⟨0, inferInstance⟩, hI₀, ⟨Iso.refl _⟩⟩)
  have hR := E.injectivePlus_le_rightOrthogonal _
    (E.injectivePlus.le_shift ((n + 1 : ℕ) : ℤ) Ip hIp)
  obtain ⟨ψ, hψ⟩ := (hR.map_bijective_of_isTriangulated (PlusDerivedCategory.Q E)
    ((HomotopyCategory.Plus.singleFunctor C 0).obj X)).2
    (ξ.hom ≫ ((PlusDerivedCategory.Q E).commShiftIso ((n + 1 : ℕ) : ℤ)).inv.app Ip)
  let e := ((HomotopyCategory.Plus.ι C).commShiftIso ((n + 1 : ℕ) : ℤ)).app Ip ≪≫
    ((HomotopyCategory.quotient C (.up ℤ)).commShiftIso ((n + 1 : ℕ) : ℤ)).symm.app I₀
  obtain ⟨φ, hφ⟩ := (HomotopyCategory.quotient C (.up ℤ)).map_surjective (ψ.hom ≫ e.hom)
  have hφ0 : φ = 0 := HomologicalComplex.Hom.ext (funext fun k ↦ by
    by_cases hk : k = 0
    · subst hk
      exact (isZero_single_obj_X (.up ℤ) 0 Y (0 + ((n + 1 : ℕ) : ℤ)) (by lia)).eq_of_tgt _ _
    · exact (isZero_single_obj_X (.up ℤ) 0 X k hk).eq_of_src _ _)
  have hψ0 : ψ = 0 := (HomotopyCategory.Plus.ι C).map_injective (by
    have h0 : ψ.hom ≫ e.hom = 0 := hφ.symm.trans (by rw [hφ0, Functor.map_zero]; rfl)
    simpa using congr_arg (· ≫ e.inv) h0)
  rw [hψ0, Functor.map_zero] at hψ
  exact ext (by simpa [Iso.eq_comp_inv] using hψ.symm)

private noncomputable abbrev singlePlusIsoQuotient (X : C) :
    (HomotopyCategory.quotient C (.up ℤ)).obj ((CochainComplex.singleFunctor C 0).obj X) ≅
      (HomotopyCategory.Plus.ι C).obj ((HomotopyCategory.Plus.singleFunctor C 0).obj X) :=
  Iso.refl _

private noncomputable abbrev plusObj (I : CochainComplex C ℤ) [I.IsStrictlyGE 0] :
    HomotopyCategory.Plus C :=
  ⟨(HomotopyCategory.quotient C (.up ℤ)).obj I,
    (HomotopyCategory.plus_quotient_obj_iff I).2 ⟨0, inferInstance⟩⟩

private noncomputable abbrev plusShiftIsoQuotient (I : CochainComplex C ℤ) [I.IsStrictlyGE 0]
    (n : ℤ) :
    (HomotopyCategory.Plus.ι C).obj ((plusObj I)⟦n⟧) ≅
      (HomotopyCategory.quotient C (.up ℤ)).obj (I⟦n⟧) :=
  ((HomotopyCategory.Plus.ι C).commShiftIso n).app (plusObj I) ≪≫
    ((HomotopyCategory.quotient C (.up ℤ)).commShiftIso n).symm.app I

private noncomputable def qResolution {Y : C} {I : CochainComplex C ℤ}
    (α : (CochainComplex.singleFunctor C 0).obj Y ⟶ I) [I.IsStrictlyGE 0] :
    (HomotopyCategory.Plus.singleFunctor C 0).obj Y ⟶ plusObj I :=
  ObjectProperty.homMk
    ((singlePlusIsoQuotient Y).inv ≫ (HomotopyCategory.quotient C (.up ℤ)).map α)

private lemma isIso_Q_qResolution {Y : C} {I : CochainComplex C ℤ}
    (α : (CochainComplex.singleFunctor C 0).obj Y ⟶ I) [I.IsStrictlyGE 0]
    (hα : E.acyclic (CochainComplex.mappingCone α)) :
    IsIso ((PlusDerivedCategory.Q E).map (qResolution α)) :=
  Localization.inverts (PlusDerivedCategory.Q E) E.acyclicPlus.trW (qResolution α)
    ((E.acyclicPlus_trW_iff _).2
      (show E.homotopyAcyclic.trW ((HomotopyCategory.Plus.ι C).map (qResolution α)) from by
        have hq : (HomotopyCategory.Plus.ι C).map (qResolution α) =
            (HomotopyCategory.quotient C (.up ℤ)).map α := Category.id_comp _
        rw [hq]; exact E.homotopyAcyclic_trW_quotient_map α hα))

private noncomputable abbrev qResShiftIso {Y : C} {I : CochainComplex C ℤ}
    (α : (CochainComplex.singleFunctor C 0).obj Y ⟶ I) [I.IsStrictlyGE 0]
    (hα : E.acyclic (CochainComplex.mappingCone α)) (n : ℤ) :
    ((PlusDerivedCategory.Q E).obj ((HomotopyCategory.Plus.singleFunctor C 0).obj Y))⟦n⟧ ≅
      (PlusDerivedCategory.Q E).obj ((plusObj I)⟦n⟧) :=
  have : IsIso ((PlusDerivedCategory.Q E).map (qResolution α)) := isIso_Q_qResolution α hα
  (_root_.CategoryTheory.shiftFunctor E.PlusDerivedCategory n).mapIso
      (asIso ((PlusDerivedCategory.Q E).map (qResolution α))) ≪≫
    ((PlusDerivedCategory.Q E).commShiftIso n).symm.app (plusObj I)

private noncomputable def resSymmHom {Y : C} {I : CochainComplex C ℤ}
    (α : (CochainComplex.singleFunctor C 0).obj Y ⟶ I) [I.IsStrictlyGE 0]
    (hα : E.acyclic (CochainComplex.mappingCone α)) (X : C) (n : ℕ)
    (c : CohomologyClass ((CochainComplex.singleFunctor C 0).obj X) I (n : ℤ)) :
    ShiftedHom (singlePlus E X) (singlePlus E Y) (n : ℤ) :=
  (PlusDerivedCategory.Q E).map ((HomotopyCategory.Plus.fullyFaithfulι C).preimage
    ((singlePlusIsoQuotient X).inv ≫ CohomologyClass.homAddEquiv c ≫
      (plusShiftIsoQuotient I (n : ℤ)).inv)) ≫ (qResShiftIso α hα (n : ℤ)).inv

private noncomputable def resEquiv {Y : C} {I : CochainComplex C ℤ}
    (α : (CochainComplex.singleFunctor C 0).obj Y ⟶ I) [I.IsStrictlyGE 0]
    (hI : ∀ k, E.isInjective (I.X k)) (hα : E.acyclic (CochainComplex.mappingCone α))
    (X : C) (n : ℕ) :
    RelExt E X Y n ≃+ CohomologyClass ((CochainComplex.singleFunctor C 0).obj X) I (n : ℤ) :=
  have hIp : E.injectivePlus (plusObj I) := (E.injectivePlus_iff (plusObj I)).2
    ((E.plusInjective_iff _).2 ⟨I, ⟨0, inferInstance⟩, hI, ⟨Iso.refl _⟩⟩)
  have hR := E.injectivePlus_le_rightOrthogonal _
    (E.injectivePlus.le_shift (n : ℤ) (plusObj I) hIp)
  have hbij := hR.map_bijective_of_isTriangulated (PlusDerivedCategory.Q E)
    ((HomotopyCategory.Plus.singleFunctor C 0).obj X)
  let e₃ : ((HomotopyCategory.Plus.singleFunctor C 0).obj X ⟶ (plusObj I)⟦(n : ℤ)⟧) ≃+
      ((PlusDerivedCategory.Q E).obj ((HomotopyCategory.Plus.singleFunctor C 0).obj X) ⟶
        (PlusDerivedCategory.Q E).obj ((plusObj I)⟦(n : ℤ)⟧)) :=
    { toFun := (PlusDerivedCategory.Q E).map, invFun := Function.surjInv hbij.2
      left_inv := fun _ ↦ hbij.1 (Function.surjInv_eq hbij.2 _)
      right_inv := Function.surjInv_eq hbij.2
      map_add' := fun _ _ ↦ (PlusDerivedCategory.Q E).map_add }
  let e₀ := singlePlusIsoQuotient X; let e₅ := plusShiftIsoQuotient I (n : ℤ)
  let e₄ : ((HomotopyCategory.Plus.singleFunctor C 0).obj X ⟶ (plusObj I)⟦(n : ℤ)⟧) ≃+
      ((HomotopyCategory.quotient C (.up ℤ)).obj ((CochainComplex.singleFunctor C 0).obj X) ⟶
        (HomotopyCategory.quotient C (.up ℤ)).obj (I⟦(n : ℤ)⟧)) :=
    { toFun := fun f ↦ e₀.hom ≫ (HomotopyCategory.Plus.ι C).map f ≫ e₅.hom
      invFun := fun g ↦ (HomotopyCategory.Plus.fullyFaithfulι C).preimage (e₀.inv ≫ g ≫ e₅.inv)
      left_inv := fun f ↦ (HomotopyCategory.Plus.ι C).map_injective <| by
        rw [Functor.FullyFaithful.map_preimage, Category.assoc, Category.assoc, e₅.hom_inv_id,
          Category.comp_id, ← Category.assoc, e₀.inv_hom_id, Category.id_comp]
      right_inv := fun g ↦ by
        change e₀.hom ≫ (e₀.inv ≫ g ≫ e₅.inv) ≫ e₅.hom = g
        simp only [Category.assoc, e₅.inv_hom_id, Category.comp_id, e₀.hom_inv_id_assoc]
      map_add' := fun _ _ ↦ by rw [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add] }
  let e := homAddEquiv.trans ((postcompIsoAddEquiv _ (qResShiftIso α hα (n : ℤ))).trans
    (e₃.symm.trans (e₄.trans CohomologyClass.homAddEquiv.symm)))
  { toFun := fun ξ ↦ CohomologyClass.homAddEquiv.symm (e₀.hom ≫ (HomotopyCategory.Plus.ι C).map
      (e₃.symm (ξ.hom ≫ (qResShiftIso α hα n).hom)) ≫ e₅.hom)
    invFun := fun c ↦ homAddEquiv.symm (resSymmHom α hα X n c)
    left_inv := e.left_inv, right_inv := e.right_inv, map_add' := e.map_add }

private lemma resEquiv_symm_hom {Y : C} {I : CochainComplex C ℤ}
    (α : (CochainComplex.singleFunctor C 0).obj Y ⟶ I) [I.IsStrictlyGE 0]
    (hI : ∀ k, E.isInjective (I.X k)) (hα : E.acyclic (CochainComplex.mappingCone α)) (X : C)
    (n : ℕ) (c : CohomologyClass ((CochainComplex.singleFunctor C 0).obj X) I (n : ℤ)) :
    ((resEquiv α hI hα X n).symm c).hom = resSymmHom α hα X n c := rfl

private lemma resEquiv_symm_precomp {Y : C} {I : CochainComplex C ℤ}
    (α : (CochainComplex.singleFunctor C 0).obj Y ⟶ I) [I.IsStrictlyGE 0]
    (hI : ∀ k, E.isInjective (I.X k)) (hα : E.acyclic (CochainComplex.mappingCone α))
    {X' X : C} (g : X' ⟶ X) (n : ℕ)
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj X) I (n : ℤ)) :
    (resEquiv α hI hα X' n).symm
        (CohomologyClass.mk (z.precomp ((CochainComplex.singleFunctor C 0).map g))) =
      (mk₀ E g).comp ((resEquiv α hI hα X n).symm (CohomologyClass.mk z)) (zero_add n) := by
  ext; rw [resEquiv_symm_hom, comp_hom, resEquiv_symm_hom, mk₀_hom, ShiftedHom.mk₀_comp]
  dsimp only [resSymmHom]
  rw [CohomologyClass.homAddEquiv_apply, CohomologyClass.homAddEquiv_apply,
    CohomologyClass.toHom_mk, CohomologyClass.toHom_mk, Cocycle.equivHomShift_symm_precomp]
  have hpre :
      (ObjectProperty.homMk ((singlePlusIsoQuotient X').inv ≫
        (HomotopyCategory.quotient C (.up ℤ)).map
          ((CochainComplex.singleFunctor C 0).map g ≫ Cocycle.equivHomShift.symm z) ≫
        (plusShiftIsoQuotient I (n : ℤ)).inv) :
          (HomotopyCategory.Plus.singleFunctor C 0).obj X' ⟶ (plusObj I)⟦(n : ℤ)⟧) =
      (HomotopyCategory.Plus.singleFunctor C 0).map g ≫
        ObjectProperty.homMk ((singlePlusIsoQuotient X).inv ≫
          (HomotopyCategory.quotient C (.up ℤ)).map (Cocycle.equivHomShift.symm z) ≫
          (plusShiftIsoQuotient I (n : ℤ)).inv) :=
    (HomotopyCategory.Plus.ι C).map_injective <| by
      change 𝟙 ((HomotopyCategory.quotient C (.up ℤ)).obj _) ≫
          (HomotopyCategory.quotient C (.up ℤ)).map (_ ≫ _) ≫ _ =
        (HomotopyCategory.quotient C (.up ℤ)).map ((CochainComplex.singleFunctor C 0).map g) ≫
          𝟙 _ ≫ _ ≫ _
      simp only [Category.id_comp, Functor.map_comp, Category.assoc]
  change (PlusDerivedCategory.Q E).map (ObjectProperty.homMk _) ≫ _ = _
  rw [hpre, Functor.map_comp, Category.assoc]

omit [HasBinaryBiproducts C] in
private lemma equivHomShift_comp_shiftFunctorZero_inv {X : C} {I : CochainComplex C ℤ}
    (φ : (CochainComplex.singleFunctor C 0).obj X ⟶ I) :
    Cocycle.equivHomShift (φ ≫ (shiftFunctorZero (CochainComplex C ℤ) ℤ).inv.app I) =
      Cocycle.ofHom φ := by
  ext p; by_cases hp : p = 0
  · subst hp
    simp only [Cocycle.equivHomShift_apply, Cocycle.rightUnshift_coe, Cocycle.ofHom_coe,
      Cochain.ofHom_v]
    rw [Cochain.rightUnshift_v _ 0 (zero_add 0) 0 0 rfl 0 rfl]; simp [shiftFunctorZero_inv_app_f]
  · exact (isZero_single_obj_X (.up ℤ) 0 X p hp).eq_of_src _ _

private lemma resEquiv_symm_ofHom {Y : C} {I : CochainComplex C ℤ}
    (α : (CochainComplex.singleFunctor C 0).obj Y ⟶ I) [I.IsStrictlyGE 0]
    (hI : ∀ k, E.isInjective (I.X k)) (hα : E.acyclic (CochainComplex.mappingCone α))
    {X : C} (f : X ⟶ Y) :
    (resEquiv α hI hα X 0).symm
        (CohomologyClass.mk (Cocycle.ofHom ((CochainComplex.singleFunctor C 0).map f ≫ α))) =
      mk₀ E f := by
  ext; rw [resEquiv_symm_hom, mk₀_hom]; dsimp only [resSymmHom]
  rw [← equivHomShift_comp_shiftFunctorZero_inv, CohomologyClass.homAddEquiv_apply,
    CohomologyClass.toHom_mk, AddEquiv.symm_apply_apply]
  have : IsIso ((PlusDerivedCategory.Q E).map (qResolution α)) := isIso_Q_qResolution α hα
  have hmid : (HomotopyCategory.quotient C (.up ℤ)).map
        ((shiftFunctorZero (CochainComplex C ℤ) ℤ).inv.app I) ≫ (plusShiftIsoQuotient I 0).inv =
      (HomotopyCategory.Plus.ι C).map
        ((shiftFunctorZero (HomotopyCategory.Plus C) ℤ).inv.app (plusObj I)) := by
    rw [Iso.trans_inv, Iso.app_inv, Iso.symm_inv, Functor.commShiftIso_zero,
      Functor.commShiftIso_zero, Functor.CommShift.isoZero_hom_app, Iso.app_inv,
      Functor.CommShift.isoZero_inv_app, Category.assoc, ← Functor.map_comp_assoc,
      (Iso.inv_hom_id_app (shiftFunctorZero (CochainComplex C ℤ) ℤ) I :
        _ ≫ (shiftFunctorZero (HomologicalComplex C (.up ℤ)) ℤ).hom.app I = 𝟙 _),
      _root_.CategoryTheory.Functor.map_id, Category.id_comp]
    exact Iso.inv_hom_id_app_assoc (shiftFunctorZero (HomotopyCategory C (.up ℤ)) ℤ) _ _
  have hpre :
      (ObjectProperty.homMk ((singlePlusIsoQuotient X).inv ≫
        (HomotopyCategory.quotient C (.up ℤ)).map
          (((CochainComplex.singleFunctor C 0).map f ≫ α) ≫
            (shiftFunctorZero (CochainComplex C ℤ) ℤ).inv.app I) ≫
        (plusShiftIsoQuotient I ((0 : ℕ) : ℤ)).inv) :
          (HomotopyCategory.Plus.singleFunctor C 0).obj X ⟶ (plusObj I)⟦((0 : ℕ) : ℤ)⟧) =
      ((HomotopyCategory.Plus.singleFunctor C 0).map f ≫ qResolution α) ≫
        (shiftFunctorZero (HomotopyCategory.Plus C) ℤ).inv.app (plusObj I) :=
    (HomotopyCategory.Plus.ι C).map_injective <| by
      dsimp only [qResolution]
      change 𝟙 ((HomotopyCategory.quotient C (.up ℤ)).obj _) ≫
          (HomotopyCategory.quotient C (.up ℤ)).map ((_ ≫ _) ≫ _) ≫
            (plusShiftIsoQuotient I 0).inv =
        ((HomotopyCategory.quotient C (.up ℤ)).map ((CochainComplex.singleFunctor C 0).map f) ≫
          𝟙 _ ≫ (HomotopyCategory.quotient C (.up ℤ)).map α) ≫
          (HomotopyCategory.Plus.ι C).map
            ((shiftFunctorZero (HomotopyCategory.Plus C) ℤ).inv.app (plusObj I))
      simp only [Category.id_comp, Functor.map_comp, Category.assoc, hmid]
  change (PlusDerivedCategory.Q E).map (ObjectProperty.homMk _) ≫ _ = _
  rw [hpre, Functor.map_comp, Functor.map_comp, Category.assoc,
    Category.assoc, Iso.trans_inv, Iso.app_inv, Iso.symm_inv, Functor.mapIso_inv]
  change _ ≫ _ ≫ _ ≫ ((PlusDerivedCategory.Q E).commShiftIso (0 : ℤ)).hom.app _ ≫ _⟦(0 : ℤ)⟧' =
    ShiftedHom.mk₀ (0 : ℤ) rfl _
  rw [Functor.commShiftIso_zero, Functor.CommShift.isoZero_hom_app, Category.assoc]
  have hzero : (PlusDerivedCategory.Q E).map
      ((shiftFunctorZero (HomotopyCategory.Plus C) ℤ).inv.app (plusObj I)) ≫
      (PlusDerivedCategory.Q E).map
        ((shiftFunctorZero (HomotopyCategory.Plus C) ℤ).hom.app (plusObj I)) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, _root_.CategoryTheory.Functor.map_id]
  have hnat := (shiftFunctorZero E.PlusDerivedCategory ℤ).inv.naturality
    ((PlusDerivedCategory.Q E).map (qResolution α))
  dsimp at hnat
  rw [reassoc_of% hzero, reassoc_of% hnat, ← Functor.map_comp, asIso_inv,
    IsIso.hom_inv_id, _root_.CategoryTheory.Functor.map_id, Category.comp_id]
  change _ = _ ≫
    (_root_.CategoryTheory.shiftFunctorZero' E.PlusDerivedCategory (0 : ℤ) rfl).inv.app _
  rw [_root_.CategoryTheory.shiftFunctorZero'_eq_shiftFunctorZero]

private lemma resEquiv_mk₀ {Y : C} {I : CochainComplex C ℤ}
    (α : (CochainComplex.singleFunctor C 0).obj Y ⟶ I) [I.IsStrictlyGE 0]
    (hI : ∀ k, E.isInjective (I.X k)) (hα : E.acyclic (CochainComplex.mappingCone α))
    {X : C} (f : X ⟶ Y) :
    resEquiv α hI hα X 0 (mk₀ E f) =
      CohomologyClass.mk (Cocycle.ofHom ((CochainComplex.singleFunctor C 0).map f ≫ α)) :=
  ((AddEquiv.symm_apply_eq _).1 (resEquiv_symm_ofHom α hI hα f)).symm

private lemma acyclic_mappingCone_kernel {Y : C} {I : CochainComplex C ℤ}
    (α : (CochainComplex.singleFunctor C 0).obj Y ⟶ I) [I.IsStrictlyGE 0]
    (hα : E.acyclic (CochainComplex.mappingCone α)) :
    let ι₀ : Y ⟶ I.X 0 := (singleObjXSelf (.up ℤ) 0 Y).inv ≫ α.f 0
    Mono ι₀ ∧ ∀ {X : C} (f : X ⟶ I.X 0), f ≫ I.d 0 1 = 0 → ∃ u : X ⟶ Y, u ≫ ι₀ = f := by
  intro ι₀; obtain ⟨hA⟩ := (E.acyclic_iff _).1 hα; let K := CochainComplex.mappingCone α
  have hK_m2 : IsZero (K.X (-2)) := (mappingCone.isZero_X_iff α (-2)).2
    ⟨isZero_single_obj_X (.up ℤ) 0 Y (-2 + 1) (by decide),
      I.isZero_of_isStrictlyGE 0 (-2) (by decide)⟩
  have hZ_m1 : IsZero (hA.Z (-1)) :=
    have := (E.isKernelCokernelPair _ (hA.conflation (-2))).epi_g
    (IsZero.iff_id_eq_zero _).2 <| (cancel_epi (hA.p (-2))).1 (hK_m2.eq_of_src _ _)
  let hp_inv : hA.Z 0 ⟶ K.X (-1) :=
    (E.isKernelCokernelPair _ (hA.conflation (-1))).desc (𝟙 _) (hZ_m1.eq_of_src _ _)
  have hhp1 : hA.p (-1) ≫ hp_inv = 𝟙 _ :=
    (E.isKernelCokernelPair _ (hA.conflation (-1))).g_desc (𝟙 _) (hZ_m1.eq_of_src _ _)
  have : IsIso (hA.p (-1)) := ⟨⟨hp_inv, hhp1,
    have := (E.isKernelCokernelPair _ (hA.conflation (-1))).epi_g
    (cancel_epi (hA.p (-1))).1 <| by
      rw [← Category.assoc, hhp1, Category.id_comp]; exact (Category.comp_id _).symm⟩⟩
  let i_inl := (mappingCone.inl α).v 0 (-1) (by decide)
  have hi1 : i_inl ≫ (mappingCone.fst α).1.v (-1) 0 (by decide) = 𝟙 _ :=
    mappingCone.inl_v_fst_v α 0 (-1) (by decide)
  have : IsIso i_inl := ⟨⟨(mappingCone.fst α).1.v (-1) 0 (by decide), hi1,
    mappingCone.ext_from α 0 (-1) (by decide) (by rw [← Category.assoc, hi1, Category.id_comp,
      Category.comp_id]) ((I.isZero_of_isStrictlyGE 0 (-1) (by decide)).eq_of_src _ _)⟩⟩
  have hr1 : (mappingCone.inr α).f 0 ≫ (mappingCone.snd α).v 0 0 (add_zero 0) = 𝟙 _ :=
    mappingCone.inr_f_snd_v α 0
  have : IsIso ((mappingCone.inr α).f 0) := ⟨⟨(mappingCone.snd α).v 0 0 (add_zero 0), hr1,
    mappingCone.ext_from α 1 0 (by decide)
      ((isZero_single_obj_X (.up ℤ) 0 Y 1 (by decide)).eq_of_src _ _)
      (by rw [← Category.assoc, hr1, Category.id_comp, Category.comp_id])⟩⟩
  have hfac : ι₀ ≫ (mappingCone.inr α).f 0 =
      (singleObjXSelf (.up ℤ) 0 Y).inv ≫ i_inl ≫ hA.p (-1) ≫ hA.i 0 := by
    have hm1 : hA.p (-1) ≫ hA.i 0 = K.d (-1) 0 := by simpa using hA.fac (-1)
    have hd0 : ((CochainComplex.singleFunctor C 0).obj Y).d 0 1 = 0 :=
      (isZero_single_obj_X (.up ℤ) 0 Y 1 (by decide)).eq_of_tgt _ 0
    have hd := mappingCone.inl_v_d α 0 (-1) 1 (by decide) (by decide)
    rw [hd0, Limits.zero_comp, sub_zero] at hd; rw [Category.assoc, ← hd, ← hm1]
  have : Mono (ι₀ ≫ (mappingCone.inr α).f 0) := by
    have := (E.isKernelCokernelPair _ (hA.conflation 0)).mono_f; rw [hfac]; exact inferInstance
  refine ⟨mono_of_mono ι₀ ((mappingCone.inr α).f 0), fun {X} f hf ↦ ?_⟩
  have hfd : (f ≫ (mappingCone.inr α).f 0) ≫ hA.p 0 = 0 := by
    have : Mono (hA.i 1) := (E.isKernelCokernelPair _ (hA.conflation 1)).mono_f
    rw [← cancel_mono (hA.i 1), Limits.zero_comp, Category.assoc, Category.assoc,
      show hA.p 0 ≫ hA.i 1 = K.d 0 1 by simpa using hA.fac 0,
      mappingCone.inr_f_d, reassoc_of% hf, Limits.zero_comp]
  refine ⟨(E.isKernelCokernelPair _ (hA.conflation 0)).lift (f ≫ (mappingCone.inr α).f 0) hfd ≫
      inv (hA.p (-1)) ≫ inv i_inl ≫ (singleObjXSelf (.up ℤ) 0 Y).hom, ?_⟩
  rw [← cancel_mono ((mappingCone.inr α).f 0), Category.assoc, hfac]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, IsIso.inv_hom_id_assoc]
  exact IsKernelCokernelPair.lift_f _ _ _

omit [HasBinaryBiproducts C] in
private lemma cocycle_ofHom_single_eq {X Y : C} {I : CochainComplex C ℤ}
    (α : (CochainComplex.singleFunctor C 0).obj Y ⟶ I) (f : X ⟶ Y) :
    ∃ (hf : ((f ≫ (singleObjXSelf (.up ℤ) 0 Y).inv ≫ α.f 0) ≫ I.d 0 1 = 0)),
      Cocycle.ofHom ((CochainComplex.singleFunctor C 0).map f ≫ α) =
        Cocycle.fromSingleMk (f ≫ (singleObjXSelf (.up ℤ) 0 Y).inv ≫ α.f 0)
          (add_zero 0) 1 (zero_add 1) hf := by
  have hd0 : ((CochainComplex.singleFunctor C 0).obj Y).d 0 1 = 0 :=
    (isZero_single_obj_X (.up ℤ) 0 Y 1 (by decide)).eq_of_tgt _ 0
  have hf : (f ≫ (singleObjXSelf (.up ℤ) 0 Y).inv ≫ α.f 0) ≫ I.d 0 1 = 0 := by
    rw [Category.assoc, Category.assoc, α.comm 0 1, hd0, Limits.zero_comp, Limits.comp_zero,
      Limits.comp_zero]
  refine ⟨hf, ?_⟩; ext : 1; apply (Cochain.fromSingleEquiv (add_zero 0)).injective
  simp [Cochain.fromSingleEquiv, CochainComplex.singleFunctor, HomologicalComplex.single_map_f_self]

omit [HasBinaryBiproducts C] in
private lemma cohomologyClass_fromSingleMk_eq_iff {X : C} {I : CochainComplex C ℤ}
    [I.IsStrictlyGE 0] (f₁ f₂ : X ⟶ I.X 0) (hf₁ : f₁ ≫ I.d 0 1 = 0)
    (hf₂ : f₂ ≫ I.d 0 1 = 0) :
    CohomologyClass.mk (Cocycle.fromSingleMk f₁ (add_zero 0) 1 (zero_add 1) hf₁) =
      CohomologyClass.mk (Cocycle.fromSingleMk f₂ (add_zero 0) 1 (zero_add 1) hf₂) ↔ f₁ = f₂ := by
  rw [CohomologyClass.mk_eq_mk_iff, ← Cocycle.fromSingleMk_sub,
    Cocycle.fromSingleMk_mem_coboundaries_iff _ _ _ _ _ (-1) (by decide)]
  exact ⟨fun ⟨g, hg⟩ ↦ sub_eq_zero.1 (hg.symm.trans (by
      rw [(I.isZero_of_isStrictlyGE 0 (-1) (by decide)).eq_of_tgt g 0, Limits.zero_comp])),
    fun h ↦ ⟨0, by simp [h]⟩⟩

/-- When `E` has enough injectives, `RelExt.mk₀ E : (X ⟶ Y) → RelExt E X Y 0` is bijective. -/
theorem mk₀_bijective (hE : E.EnoughInjectives) (X Y : C) :
    Function.Bijective (mk₀ E (X := X) (Y := Y)) := by
  obtain ⟨I, α, _, hI, hα⟩ :=
    hE.exists_injectiveResolution ((CochainComplex.singleFunctor C 0).obj Y) 0
  obtain ⟨_, hsurj⟩ := acyclic_mappingCone_kernel α hα
  have hbij : Function.Bijective (fun f : X ⟶ Y ↦ resEquiv α hI hα X 0 (mk₀ E f)) := by
    refine ⟨fun f₁ f₂ hf ↦ ?_, fun c ↦ ?_⟩
    · obtain ⟨hf₁, h₁⟩ := cocycle_ofHom_single_eq α f₁
      obtain ⟨hf₂, h₂⟩ := cocycle_ofHom_single_eq α f₂
      dsimp only at hf
      rw [resEquiv_mk₀, resEquiv_mk₀, h₁, h₂,
        cohomologyClass_fromSingleMk_eq_iff _ _ hf₁ hf₂] at hf
      exact (cancel_mono ((singleObjXSelf (.up ℤ) 0 Y).inv ≫ α.f 0)).1 hf
    · obtain ⟨z, rfl⟩ := c.mk_surjective
      obtain ⟨f, hf, rfl⟩ := Cocycle.fromSingleMk_surjective z 0 (add_zero 0) 1 (zero_add 1)
      obtain ⟨u, hu⟩ := hsurj f hf
      obtain ⟨_, heq⟩ := cocycle_ofHom_single_eq α u
      refine ⟨u, ?_⟩; dsimp only; rw [resEquiv_mk₀, heq]; congr 1; ext : 1; simp [hu]
  exact ⟨fun _ _ h ↦ hbij.1 (congrArg (resEquiv α hI hα X 0) h), fun ξ ↦
    let ⟨f, hf⟩ := hbij.2 (resEquiv α hI hα X 0 ξ); ⟨f, (resEquiv α hI hα X 0).injective hf⟩⟩

variable (E) in
/-- Additive equivalence `RelExt E X Y 0 ≃+ (X ⟶ Y)` when `E` has enough injectives. -/
noncomputable def addEquiv₀ (hE : E.EnoughInjectives) (X Y : C) : RelExt E X Y 0 ≃+ (X ⟶ Y) :=
  (AddEquiv.ofBijective (mk₀AddHom E X Y) (mk₀_bijective hE X Y)).symm

@[simp] theorem addEquiv₀_mk₀ (hE : E.EnoughInjectives) {X Y : C} (f : X ⟶ Y) :
    addEquiv₀ E hE X Y (mk₀ E f) = f :=
  (AddEquiv.ofBijective (mk₀AddHom E X Y) (mk₀_bijective hE X Y)).left_inv f

@[simp] theorem mk₀_addEquiv₀ (hE : E.EnoughInjectives) {X Y : C} (ξ : RelExt E X Y 0) :
    mk₀ E (addEquiv₀ E hE X Y ξ) = ξ :=
  (AddEquiv.ofBijective (mk₀AddHom E X Y) (mk₀_bijective hE X Y)).right_inv ξ

theorem mk₀_eq_zero_iff (hE : E.EnoughInjectives) {X Y : C} (f : X ⟶ Y) :
    mk₀ E f = 0 ↔ f = 0 := by
  rw [← mk₀_zero E (X := X) (Y := Y)]; exact (mk₀_bijective hE X Y).1.eq_iff

/-- Positive-degree relative `Ext` out of an `E`-projective object vanishes when `E` has enough
injectives. -/
theorem eq_zero_of_isProjective (hE : E.EnoughInjectives) {P : C} (hP : E.isProjective P)
    (Y : C) : ∀ (n : ℕ) (ξ : RelExt E P Y (n + 1)), ξ = 0
  | 0, ξ => by
    obtain ⟨I⟩ := hE.presentation Y; let S := ShortComplex.mk I.i I.p I.zero
    obtain ⟨ζ, hζ⟩ := covariant_exact₁ I.conflation ξ
      (eq_zero_of_isInjective I.isInjective P 0 _) (n₀ := 0) rfl
    obtain ⟨u, rfl⟩ := (mk₀_bijective hE P S.X₃).2 ζ
    obtain ⟨v, rfl⟩ := (E.isProjective_iff.1 hP) (E.isDeflation_g I.conflation) u
    have hce : (mk₀ E S.g).comp (extClass E S I.conflation) (zero_add 1) = 0 :=
      comp_extClass I.conflation
    rw [← hζ, ← mk₀_comp_mk₀, comp_assoc (mk₀ E v) (mk₀ E S.g) _ (zero_add 0) (zero_add 1) rfl]
    dsimp only [S] at hce; rw [hce, comp_zero]
  | n + 1, ξ => by
    obtain ⟨I⟩ := hE.presentation Y
    obtain ⟨ζ, hζ⟩ := covariant_exact₁ I.conflation ξ
      (eq_zero_of_isInjective I.isInjective P (n + 1) _) (n₀ := n + 1) rfl
    rw [← hζ, eq_zero_of_isProjective hE hP _ n ζ, zero_comp]

end RelExt

namespace Ext1

open TauCeti.ExactStructure.Ext1

variable (E : ExactStructure C) {X X' Z Z' : C}

/-- Canonical map sending a Yoneda extension class in `E.Ext1 Z X` to its connecting class in
`RelExt E Z X 1`. -/
noncomputable def toRelExt (ξ : E.Ext1 Z X) : RelExt E Z X 1 :=
  Ext1.lift (fun e ↦ RelExt.extClass E e.shortComplex e.conflation) (fun e e' h ↦ by
    obtain ⟨φ, h₁, h₂⟩ := (Extension.rel_def _ _).mp h
    have hnat := RelExt.extClass_naturality e.conflation e'.conflation
      (ShortComplex.homMk (𝟙 X) φ (𝟙 Z) (by simpa using h₁.symm) (by simpa using h₂))
    simp only [ShortComplex.homMk_τ₁, ShortComplex.homMk_τ₃] at hnat; simpa using hnat) ξ

@[simp] theorem toRelExt_mk (e : E.Extension Z X) :
    toRelExt E (mk e) = RelExt.extClass E e.shortComplex e.conflation := by rw [toRelExt, lift_mk]

theorem toRelExt_pullback (ξ : E.Ext1 Z X) (u : Z' ⟶ Z) :
    toRelExt E (ξ.pullback u) = (RelExt.mk₀ E u).comp (toRelExt E ξ) (zero_add 1) := by
  induction ξ using Ext1.induction with
  | h e =>
    rw [pullback_mk, toRelExt_mk, toRelExt_mk]
    have hnat := RelExt.extClass_naturality (e.pullback u).conflation e.conflation
      (ShortComplex.homMk (𝟙 X) (e.pullbackFst u) u (by simp) (Extension.pullbackFst_g e u))
    simp only [ShortComplex.homMk_τ₁, ShortComplex.homMk_τ₃] at hnat; simpa using hnat

theorem toRelExt_pushout (ξ : E.Ext1 Z X) (v : X ⟶ X') :
    toRelExt E (ξ.pushout v) = (toRelExt E ξ).comp (RelExt.mk₀ E v) (add_zero 1) := by
  induction ξ using Ext1.induction with
  | h e =>
    rw [pushout_mk, toRelExt_mk, toRelExt_mk]
    have hnat := (RelExt.extClass_naturality e.conflation (e.pushout v).conflation
      (ShortComplex.homMk v (e.pushoutInl v) (𝟙 Z) (Extension.f_pushoutInl e v).symm
        (by simp))).symm
    simp only [ShortComplex.homMk_τ₁, ShortComplex.homMk_τ₃] at hnat; simpa using hnat

@[simp] theorem toRelExt_zero : toRelExt E (0 : E.Ext1 Z X) = 0 := by
  rw [Ext1.zero_def, toRelExt_mk]
  have h1 : (biprod.inr : Z ⟶ X ⊞ Z) ≫ (Extension.trivial E Z X).shortComplex.g = 𝟙 Z :=
    biprod.inr_snd
  rw [← RelExt.mk₀_id_comp (RelExt.extClass _ _ _), ← h1, ← RelExt.mk₀_comp_mk₀_assoc,
    RelExt.comp_extClass, RelExt.comp_zero]

theorem toRelExt_add (ξ₁ ξ₂ : E.Ext1 Z X) :
    toRelExt E (ξ₁ + ξ₂) = toRelExt E ξ₁ + toRelExt E ξ₂ := by
  induction ξ₁ using Ext1.induction with
  | h e₁ => induction ξ₂ using Ext1.induction with
    | h e₂ =>
      rw [Ext1.add_def, toRelExt_pullback, toRelExt_pushout, biprod_mk, toRelExt_mk]
      have h1 : (RelExt.mk₀ E biprod.inl).comp
          (RelExt.extClass E (e₁.biprod e₂).shortComplex (e₁.biprod e₂).conflation)
            (zero_add 1) =
          (RelExt.extClass E e₁.shortComplex e₁.conflation).comp
            (RelExt.mk₀ E biprod.inl) (add_zero 1) :=
        (RelExt.extClass_naturality e₁.conflation (e₁.biprod e₂).conflation
          ({ τ₁ := biprod.inl, τ₂ := biprod.inl, τ₃ := biprod.inl,
             comm₁₂ := Limits.biprod.inl_map e₁.f e₂.f,
             comm₂₃ := Limits.biprod.inl_map e₁.g e₂.g } :
            e₁.shortComplex ⟶ (e₁.biprod e₂).shortComplex)).symm
      have h2 : (RelExt.mk₀ E biprod.inr).comp
          (RelExt.extClass E (e₁.biprod e₂).shortComplex (e₁.biprod e₂).conflation)
            (zero_add 1) =
          (RelExt.extClass E e₂.shortComplex e₂.conflation).comp
            (RelExt.mk₀ E biprod.inr) (add_zero 1) :=
        (RelExt.extClass_naturality e₂.conflation (e₁.biprod e₂).conflation
          ({ τ₁ := biprod.inr, τ₂ := biprod.inr, τ₃ := biprod.inr,
             comm₁₂ := Limits.biprod.inr_map e₁.f e₂.f,
             comm₂₃ := Limits.biprod.inr_map e₁.g e₂.g } :
            e₂.shortComplex ⟶ (e₁.biprod e₂).shortComplex)).symm
      have hdiag : biprod.lift (𝟙 Z) (𝟙 Z) = biprod.inl + biprod.inr := by
        apply biprod.hom_ext <;> simp
      rw [hdiag, RelExt.mk₀_add, RelExt.add_comp, ← RelExt.comp_assoc (a₁₂ := 1) _ _ _
        (by lia) (by lia) (by lia), ← RelExt.comp_assoc (a₁₂ := 1) _ _ _
        (by lia) (by lia) (by lia), h1, h2]
      simp only [RelExt.comp_assoc_of_third_deg_zero, RelExt.mk₀_comp_mk₀, biprod.inl_desc,
        biprod.inr_desc, RelExt.comp_mk₀_id, toRelExt_mk]

/-- The additive homomorphism `E.Ext1 Z X →+ RelExt E Z X 1`. -/
noncomputable def toRelExtAddHom (Z X : C) : E.Ext1 Z X →+ RelExt E Z X 1 where
  toFun := toRelExt E; map_zero' := toRelExt_zero E; map_add' := toRelExt_add E

@[simp] theorem toRelExtAddHom_apply (ξ : E.Ext1 Z X) : toRelExtAddHom E Z X ξ = toRelExt E ξ :=
  (rfl)

end Ext1

namespace RelExt

variable (E : ExactStructure C)

/-- Additive isomorphism `E.Ext1 Z X ≃+ RelExt E Z X 1` when `E` has enough injectives. -/
noncomputable def ext1AddEquiv (hE : E.EnoughInjectives) (Z X : C) :
    E.Ext1 Z X ≃+ RelExt E Z X 1 :=
  AddEquiv.ofBijective (Ext1.toRelExtAddHom E Z X) <| by
    refine ⟨(injective_iff_map_eq_zero _).2 fun ξ hξ ↦ ?_, fun α ↦ ?_⟩
    · induction ξ using Ext1.induction with
      | h e =>
        have hid : (mk₀ E (𝟙 Z)).comp (extClass E e.shortComplex e.conflation) (zero_add 1) = 0 :=
          by simpa using hξ
        obtain ⟨y, hy⟩ := covariant_exact₃ e.conflation (mk₀ E (𝟙 Z)) (zero_add 1) hid
        obtain ⟨s, rfl⟩ := (mk₀_bijective hE Z e.obj).2 y
        rw [mk₀_comp_mk₀] at hy
        exact (Ext1.mk_eq_zero_iff_isSplitEpi e).2
          (IsSplitEpi.mk' ⟨s, (mk₀_bijective hE Z Z).1 hy⟩)
    · obtain ⟨I⟩ := hE.presentation X
      obtain ⟨ζ, hζ⟩ := covariant_exact₁ I.conflation α
        (eq_zero_of_isInjective I.isInjective Z 0 _) (n₀ := 0) rfl
      obtain ⟨u, rfl⟩ := (mk₀_bijective hE Z (ShortComplex.mk I.i I.p I.zero).X₃).2 ζ
      refine ⟨(Ext1.mk ⟨I.I, I.i, I.p, I.zero, I.conflation⟩).pullback u, ?_⟩
      rw [Ext1.toRelExtAddHom_apply, Ext1.toRelExt_pullback, Ext1.toRelExt_mk]; exact hζ

@[simp] theorem ext1AddEquiv_apply (hE : E.EnoughInjectives) (Z X : C) (ξ : E.Ext1 Z X) :
    ext1AddEquiv E hE Z X ξ = Ext1.toRelExt E ξ := (rfl)

end RelExt

/-- When `E` has enough injectives, `Ext¹`-orthogonality `IsExtOneOrthogonal E Z X` is equivalent
to the vanishing of `RelExt E Z X 1`. -/
theorem isExtOneOrthogonal_iff_relExt_one_eq_zero (E : ExactStructure C) (hE : E.EnoughInjectives)
    (Z X : C) : IsExtOneOrthogonal E Z X ↔ ∀ ξ : RelExt E Z X 1, ξ = 0 := by
  rw [isExtOneOrthogonal_iff, (RelExt.ext1AddEquiv E hE Z X).toEquiv.subsingleton_congr]
  exact ⟨fun _ ξ ↦ Subsingleton.elim ξ 0, fun h ↦ subsingleton_of_forall_eq 0 h⟩

end VanishingAndBridges

/-! ### Dimension shifting and coproduct decomposition -/

section DimensionShiftingAndCoproducts

open CochainComplex HomologicalComplex CochainComplex.HomComplex

namespace RelExt

variable {E : ExactStructure C}

/-- Dimension shifting along a conflation with projective middle term:
`RelExt E S.X₁ Y (n + 1) ≃+ RelExt E S.X₃ Y (n + 2)`. -/
noncomputable def shiftAddEquivOfIsProjective (hE : E.EnoughInjectives)
    {S : ShortComplex C} (hS : E.Conflation S) (hP : E.isProjective S.X₂) (Y : C) (n : ℕ) :
    RelExt E S.X₁ Y (n + 1) ≃+ RelExt E S.X₃ Y (n + 2) :=
  AddEquiv.ofBijective ((extClass E S hS).precomp Y (by lia))
    ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ by
        obtain ⟨x₂, rfl⟩ := contravariant_exact₁ hS x (by lia) hx
        rw [eq_zero_of_isProjective hE hP Y n x₂, comp_zero],
      fun y ↦ contravariant_exact₃ hS y
        (eq_zero_of_isProjective hE hP Y (n + 1) _) (n₀ := n + 1) (by lia)⟩

@[simp] theorem shiftAddEquivOfIsProjective_apply (hE : E.EnoughInjectives)
    {S : ShortComplex C} (hS : E.Conflation S) (hP : E.isProjective S.X₂) (Y : C) (n : ℕ)
    (α : RelExt E S.X₁ Y (n + 1)) :
    shiftAddEquivOfIsProjective hE hS hP Y n α = (extClass E S hS).comp α (by lia) := (rfl)

/-- Degree `0 → 1` connecting surjection for a conflation with projective middle term. -/
theorem surjective_comp_extClass_of_isProjective (hE : E.EnoughInjectives)
    {S : ShortComplex C} (hS : E.Conflation S) (hP : E.isProjective S.X₂) (Y : C) :
    Function.Surjective fun f : S.X₁ ⟶ Y ↦ (extClass E S hS).comp (mk₀ E f) (add_zero 1) :=
  fun y ↦ by
    obtain ⟨x₁, hx₁⟩ := contravariant_exact₃ hS y
      (eq_zero_of_isProjective hE hP Y 0 _) (n₀ := 0) (add_zero 1)
    obtain ⟨f, rfl⟩ := (mk₀_bijective hE S.X₁ Y).2 x₁; exact ⟨f, hx₁⟩

/-- Kernel characterization for the degree `0 → 1` contravariant connecting map. -/
theorem comp_extClass_eq_zero_iff_of_isProjective (hE : E.EnoughInjectives)
    {S : ShortComplex C} (hS : E.Conflation S) (Y : C) (f : S.X₁ ⟶ Y) :
    (extClass E S hS).comp (mk₀ E f) (add_zero 1) = 0 ↔ ∃ g : S.X₂ ⟶ Y, S.f ≫ g = f := by
  refine ⟨fun h ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · obtain ⟨x₂, hx₂⟩ := contravariant_exact₁ hS (mk₀ E f) (add_zero 1) h
    obtain ⟨g, rfl⟩ := (mk₀_bijective hE S.X₂ Y).2 x₂
    rw [mk₀_comp_mk₀] at hx₂; exact ⟨g, (mk₀_bijective hE S.X₁ Y).1 hx₂⟩
  · rw [← hg, ← mk₀_comp_mk₀, extClass_comp_assoc]

/-- Dimension shifting along a conflation with injective middle term:
`RelExt E X S.X₃ (n + 1) ≃+ RelExt E X S.X₁ (n + 2)`. -/
noncomputable def shiftAddEquivOfIsInjective {S : ShortComplex C} (hS : E.Conflation S)
    (hI : E.isInjective S.X₂) (X : C) (n : ℕ) :
    RelExt E X S.X₃ (n + 1) ≃+ RelExt E X S.X₁ (n + 2) :=
  AddEquiv.ofBijective ((extClass E S hS).postcomp X rfl)
    ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ by
        obtain ⟨x₂, rfl⟩ := covariant_exact₃ hS x rfl hx
        rw [eq_zero_of_isInjective hI X n x₂, zero_comp],
      fun y ↦ covariant_exact₁ hS y (eq_zero_of_isInjective hI X (n + 1) _) (n₀ := n + 1) rfl⟩

@[simp] theorem shiftAddEquivOfIsInjective_apply {S : ShortComplex C} (hS : E.Conflation S)
    (hI : E.isInjective S.X₂) (X : C) (n : ℕ) (α : RelExt E X S.X₃ (n + 1)) :
    shiftAddEquivOfIsInjective hS hI X n α = α.comp (extClass E S hS) rfl := (rfl)

/-- Degree `0 → 1` connecting surjection for a conflation with injective middle term. -/
theorem surjective_extClass_of_isInjective (hE : E.EnoughInjectives) {S : ShortComplex C}
    (hS : E.Conflation S) (hI : E.isInjective S.X₂) (X : C) :
    Function.Surjective fun g : X ⟶ S.X₃ ↦ (mk₀ E g).comp (extClass E S hS) (zero_add 1) :=
  fun y ↦ by
    obtain ⟨x₃, hx₃⟩ := covariant_exact₁ hS y
      (eq_zero_of_isInjective hI X 0 _) (n₀ := 0) (zero_add 1)
    obtain ⟨g, rfl⟩ := (mk₀_bijective hE X S.X₃).2 x₃; exact ⟨g, hx₃⟩

/-- Kernel characterization for the degree `0 → 1` covariant connecting map. -/
theorem extClass_comp_eq_zero_iff_of_isInjective (hE : E.EnoughInjectives) {S : ShortComplex C}
    (hS : E.Conflation S) (X : C) (g : X ⟶ S.X₃) :
    (mk₀ E g).comp (extClass E S hS) (zero_add 1) = 0 ↔ ∃ f : X ⟶ S.X₂, f ≫ S.g = g := by
  refine ⟨fun h ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩
  · obtain ⟨x₂, hx₂⟩ := covariant_exact₃ hS (mk₀ E g) (zero_add 1) h
    obtain ⟨f, rfl⟩ := (mk₀_bijective hE X S.X₂).2 x₂
    rw [mk₀_comp_mk₀] at hx₂; exact ⟨f, (mk₀_bijective hE X S.X₃).1 hx₂⟩
  · rw [← hf, ← mk₀_comp_mk₀, comp_assoc_of_second_deg_zero, comp_extClass, comp_zero]

/-- Relative `Ext` sends arbitrary coproducts in the first variable to products. -/
noncomputable def coproductAddEquiv (hE : E.EnoughInjectives) {J : Type w} (M : J → C)
    [HasCoproduct M] (N : C) (n : ℕ) :
    RelExt E (∐ M) N n ≃+ ∀ j : J, RelExt E (M j) N n :=
  let Φ : RelExt E (∐ M) N n →+ ∀ j : J, RelExt E (M j) N n :=
    { toFun := fun ξ j ↦ (mk₀ E (Sigma.ι M j)).comp ξ (zero_add n)
      map_zero' := funext fun _ ↦ by simp, map_add' := fun _ _ ↦ funext fun _ ↦ by simp }
  AddEquiv.ofBijective Φ <| by
    obtain ⟨I, α, _, hI, hα⟩ :=
      hE.exists_injectiveResolution ((CochainComplex.singleFunctor C 0).obj N) 0
    refine ⟨(injective_iff_map_eq_zero _).2 fun ξ hξ ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨z, hz⟩ := (resEquiv α hI hα (∐ M) n ξ).mk_surjective
      obtain ⟨f, _, rfl⟩ :=
        Cocycle.fromSingleMk_surjective z (n : ℤ) (zero_add _) ((n : ℤ) + 1) rfl
      have hg : ∀ j : J, ∃ g : M j ⟶ I.X ((n : ℤ) - 1),
          g ≫ I.d ((n : ℤ) - 1) (n : ℤ) = Sigma.ι M j ≫ f := fun j ↦ by
        have h0 : (mk₀ E (Sigma.ι M j)).comp ξ (zero_add n) = 0 := congrFun hξ j
        rw [(AddEquiv.eq_symm_apply _).2 hz.symm, ← resEquiv_symm_precomp,
          ← Cocycle.fromSingleMk_precomp] at h0
        have hc := congrArg (resEquiv α hI hα (M j) n) h0
        rw [AddEquiv.apply_symm_apply, map_zero, CohomologyClass.mk_eq_zero_iff] at hc
        exact (Cocycle.fromSingleMk_mem_coboundaries_iff _ _ _ _ _ ((n : ℤ) - 1)
          (sub_add_cancel _ _)).1 hc
      refine (resEquiv α hI hα (∐ M) n).map_eq_zero_iff.1 ?_
      rw [← hz, CohomologyClass.mk_eq_zero_iff,
        Cocycle.fromSingleMk_mem_coboundaries_iff _ _ _ _ _ ((n : ℤ) - 1) (sub_add_cancel _ _)]
      exact ⟨Sigma.desc fun j ↦ (hg j).choose, Sigma.hom_ext _ _ fun j ↦ by
        rw [← Category.assoc, Sigma.ι_comp_desc]; exact (hg j).choose_spec⟩
    · choose z hz using fun j ↦ (resEquiv α hI hα (M j) n (y j)).mk_surjective
      choose f hf hfz using fun j ↦
        Cocycle.fromSingleMk_surjective (z j) (n : ℤ) (zero_add _) ((n : ℤ) + 1) rfl
      have hF : Sigma.desc f ≫ I.d (n : ℤ) ((n : ℤ) + 1) = 0 := Sigma.hom_ext _ _ fun j ↦ by
        rw [← Category.assoc, Sigma.ι_comp_desc, hf j, Limits.comp_zero]
      refine ⟨(resEquiv α hI hα (∐ M) n).symm
        (CohomologyClass.mk (Cocycle.fromSingleMk (Sigma.desc f) (zero_add _) _ rfl hF)),
        funext fun j ↦ ?_⟩
      dsimp [Φ]; rw [← resEquiv_symm_precomp, ← Cocycle.fromSingleMk_precomp]
      have heq : Cocycle.fromSingleMk (Sigma.ι M j ≫ Sigma.desc f)
          (zero_add (n : ℤ)) ((n : ℤ) + 1) rfl
          (by rw [Category.assoc, hF, Limits.comp_zero]) = z j := by
        rw [← hfz j]; ext : 1; apply (Cochain.fromSingleEquiv (zero_add (n : ℤ))).injective; simp
      rw [heq, hz j, AddEquiv.symm_apply_apply]

@[simp] theorem coproductAddEquiv_apply (hE : E.EnoughInjectives) {J : Type w} (M : J → C)
    [HasCoproduct M] (N : C) (n : ℕ) (ξ : RelExt E (∐ M) N n) (j : J) :
    coproductAddEquiv hE M N n ξ j = (mk₀ E (Sigma.ι M j)).comp ξ (zero_add n) := (rfl)

theorem relExt_coproduct_eq_zero_iff (hE : E.EnoughInjectives) {J : Type w} (M : J → C)
    [HasCoproduct M] (N : C) (n : ℕ) (ξ : RelExt E (∐ M) N n) :
    ξ = 0 ↔ ∀ j : J, (mk₀ E (Sigma.ι M j)).comp ξ (zero_add n) = 0 := by
  simpa only [funext_iff, Pi.zero_apply, coproductAddEquiv_apply] using
    (coproductAddEquiv hE M N n).map_eq_zero_iff.symm

end RelExt

end DimensionShiftingAndCoproducts

/-! ### Relative Schanuel's lemma -/

section Schanuel

/-- Relative Schanuel's lemma for two conflations with common third object `Z`. -/
theorem schanuel_biprod_iso' (E : ExactStructure C) {Z K Q K' Q' : C}
    {m : K ⟶ Q} {a : Q ⟶ Z} {hm : m ≫ a = 0} (hc : E.Conflation (ShortComplex.mk m a hm))
    {m' : K' ⟶ Q'} {a' : Q' ⟶ Z} {hm' : m' ≫ a' = 0}
    (hc' : E.Conflation (ShortComplex.mk m' a' hm'))
    (h₁₂ : ∃ u : Q ⟶ Q', u ≫ a' = a) (h₂₁ : ∃ v : Q' ⟶ Q, v ≫ a = a') :
    Nonempty (K ⊞ Q' ≅ K' ⊞ Q) := by
  have : HasPullback a a' := E.hasPullbacks_deflations.hasPullback a' (E.isDeflation_g hc)
  have sq : IsPullback (pullback.fst a a') (pullback.snd a a') a a' := IsPullback.of_hasPullback _ _
  have h₁ := E.conflation_baseChange hc sq; rw [baseChange_def] at h₁
  have h₂ := E.conflation_baseChange hc' sq.flip; rw [baseChange_def] at h₂
  obtain ⟨u, hu⟩ := h₁₂; obtain ⟨v, hv⟩ := h₂₁
  let s₁ : Q' ⟶ pullback a a' := pullback.lift v (𝟙 Q') (by simpa using hv)
  let s₂ : Q ⟶ pullback a a' := pullback.lift (𝟙 Q) u (by simpa using hu.symm)
  let sp₁ := (E.isKernelCokernelPair _ h₁).splittingOfSection s₁ (pullback.lift_snd _ _ _)
  let sp₂ := (E.isKernelCokernelPair _ h₂).splittingOfSection s₂ (pullback.lift_fst _ _ _)
  exact ⟨sp₁.isoBinaryBiproduct.symm.trans sp₂.isoBinaryBiproduct⟩

/-- Relative Schanuel's lemma for two `E`-conflations `S₁` and `S₂` with `S₁.X₃ = S₂.X₃` whose
middle deflations factor through each other. -/
theorem schanuel_biprod_iso (E : ExactStructure C) {S₁ S₂ : ShortComplex C}
    (hS₁ : E.Conflation S₁) (hS₂ : E.Conflation S₂) (h₃ : S₁.X₃ = S₂.X₃)
    (h₁₂ : ∃ u : S₁.X₂ ⟶ S₂.X₂, u ≫ S₂.g = S₁.g ≫ eqToHom h₃)
    (h₂₁ : ∃ v : S₂.X₂ ⟶ S₁.X₂, v ≫ S₁.g = S₂.g ≫ eqToHom h₃.symm) :
    Nonempty (S₁.X₁ ⊞ S₂.X₂ ≅ S₂.X₁ ⊞ S₁.X₂) := by
  let S₂' := ShortComplex.mk S₂.f (S₂.g ≫ eqToHom h₃.symm) (by simp [S₂.zero_assoc])
  have hS₂' : E.Conflation S₂' := E.conflation_of_iso (ShortComplex.isoMk (S₁ := S₂) (S₂ := S₂')
    (Iso.refl S₂.X₁) (Iso.refl S₂.X₂) (eqToIso h₃.symm) (by simp [S₂']) (by simp [S₂'])) hS₂
  obtain ⟨u, hu⟩ := h₁₂; obtain ⟨v, hv⟩ := h₂₁
  exact schanuel_biprod_iso' E hS₁ hS₂' ⟨u, by simp [reassoc_of% hu]⟩ ⟨v, by simp [hv]⟩

/-- Relative Schanuel's lemma for two `E`-conflations with `E`-projective middle terms. -/
theorem schanuel_biprod_iso_of_isProjective (E : ExactStructure C) {S₁ S₂ : ShortComplex C}
    (hS₁ : E.Conflation S₁) (hS₂ : E.Conflation S₂) (hP₁ : E.isProjective S₁.X₂)
    (hP₂ : E.isProjective S₂.X₂) (h₃ : S₁.X₃ = S₂.X₃) :
    Nonempty (S₁.X₁ ⊞ S₂.X₂ ≅ S₂.X₁ ⊞ S₁.X₂) :=
  schanuel_biprod_iso E hS₁ hS₂ h₃
    ((E.isProjective_iff.1 hP₁) (E.isDeflation_g hS₂) (S₁.g ≫ eqToHom h₃))
    ((E.isProjective_iff.1 hP₂) (E.isDeflation_g hS₁) (S₂.g ≫ eqToHom h₃.symm))

end Schanuel

/-! ### Concrete witnesses -/

section Witnesses

/-- In the split exact structure, all positive-degree relative `Ext` groups vanish. -/
theorem split_relExt_subsingleton (X Y : C) (n : ℕ) :
    Subsingleton (RelExt (ExactStructure.split C) X Y (n + 1)) :=
  subsingleton_of_forall_eq 0 fun ξ ↦ RelExt.eq_zero_of_isInjective (split_isInjective Y) X n ξ

/-- In the abelian exact structure on `ℤ`-modules, `RelExt (ℤ/2ℤ) ℤ 1` is nontrivial. -/
theorem abelian_modTwoIntCoker_relExt_nontrivial :
    Nontrivial (RelExt (ExactStructure.abelian (ModuleCat.{0} ℤ))
      Abelian.modTwoIntCoker Abelian.intMod 1) := by
  refine (nontrivial_iff_exists_ne 0).2 ?_; by_contra h; push Not at h
  have h1 : IsExtOneOrthogonal (ExactStructure.abelian (ModuleCat.{0} ℤ))
      Abelian.modTwoIntCoker Abelian.intMod :=
    (isExtOneOrthogonal_iff_relExt_one_eq_zero _ abelian_enoughInjectives _ _).2 h
  rw [abelian_isExtOneOrthogonal_iff.{0}] at h1
  exact Abelian.not_isExtOrthogonal_modTwoIntCoker_intMod_one h1

end Witnesses

end PaperLib.CategoryTheory.Exact.ExactStructure
