module

public import Mathlib.AlgebraicTopology.SimplicialObject.Coskeletal
public import TauCeti.AlgebraicTopology.CechNerve

/-!
# Skeletal simplicial objects and latching maps

Dual to Mathlib's `CategoryTheory.SimplicialObject.IsCoskeletal` and `TauCeti`'s matching maps
(`TauCeti.AlgebraicTopology.SimplicialObject.Matching`), this module develops skeletal simplicial
objects, Kan-extension permanence for skeleta and coskeleta, latching maps and latching cocones,
the degree-one latching object, and low-dimensional skeletality and coskeletality rigidity.

For `X : SimplicialObject C` and `n : ℕ`, the identity transformation on
`(SimplexCategory.Truncated.inclusion n).op ⋙ X` defines `Truncated.leftExtensionInclusion X n`;
`X` is *`n`-skeletal* (`IsSkeletal X n`) when this left extension is a left Kan extension. Both
`n`-skeletality and `n`-coskeletality, as well as their pointwise counterparts, are invariant under
isomorphism. When left Kan extensions along `(Truncated.inclusion n).op` exist, `X` is `n`-skeletal
iff `(skAdj n).counit.app X : (sk n).obj X ⟶ X` is an isomorphism (`isSkeletal_iff_isIso`,
`isoSkOfIsSkeletal`), and under pointwise Kan extensions `(sk n).obj X` is `n`-skeletal
(`isSkeletal_sk_obj`) and `(cosk n).obj X` is `n`-coskeletal (`isCoskeletal_cosk_obj`).

The *latching map* `X.latchingMap n : ((sk n).obj X) _⦋n + 1⦌ ⟶ X _⦋n + 1⦌` is the degree-`(n + 1)`
component of `(skAdj n).counit.app X`, with colimit cocone `X.latchingCocone n`
(`isColimitLatchingCocone`). At `n = 0`, `latchingZeroTerminalObj` is terminal
(`isTerminalLatchingZeroTerminalObj`), yielding `X.latchingObjectZeroIso` (`((sk 0).obj X) _⦋1⦌ ≅
X _⦋0⦌`) under which `X.latchingMap 0` identifies with `X.σ 0` and is always split monic
(`isSplitMono_latchingMap_zero`).

In an arbitrary category `C` (with no Kan-extension or limit/colimit hypotheses):
* `(const C).obj A` is pointwise `0`-skeletal (`isPointwiseLeftKanExtensionConstZero`,
  `isSkeletal_const_zero`), and `X` is `0`-skeletal iff it is pointwise `0`-skeletal iff every
  `X.σ₀Iter m (zero_add m)` is an isomorphism (`isPointwiseLeftKanExtensionZeroOfIsSkeletal`,
  `isSkeletal_zero_iff_nonempty_isPointwiseLeftKanExtension`, `isSkeletal_zero_tfae`);
* `(const C).obj A` is pointwise `n`-coskeletal for `1 ≤ n` (`isCoskeletal_const_of_one_le`,
  `isCoskeletal_const_one`), and when `C` has finite products `cechNerveTerminalFrom U` is pointwise
  `0`-coskeletal (`isCoskeletal_cechNerveTerminalFrom_zero`);
* `Bool : Type 0` separates `0`-skeletality, `1`-coskeletality, and `0`-coskeletality
  (`not_isCoskeletal_const_bool_zero`, `not_isSkeletal_cechNerveTerminalFrom_bool_zero`).

## Main declarations

* `CategoryTheory.SimplicialObject.Truncated.leftExtensionInclusion`,
  `CategoryTheory.SimplicialObject.IsSkeletal`: `X` as a left extension of its `n`-truncation and
  the `Prop`-valued `n`-skeletality class.
* `CategoryTheory.SimplicialObject.IsSkeletal.of_iso`,
  `CategoryTheory.SimplicialObject.IsCoskeletal.of_iso`,
  `CategoryTheory.SimplicialObject.Truncated.isPointwiseLeftKanExtensionOfIso`,
  `CategoryTheory.SimplicialObject.Truncated.isPointwiseRightKanExtensionOfIso`,
  `CategoryTheory.SimplicialObject.nonempty_isPointwiseLeftKanExtension_iff_of_iso`,
  `CategoryTheory.SimplicialObject.nonempty_isPointwiseRightKanExtension_iff_of_iso`: isomorphism
  invariance of skeletality, coskeletality, and their pointwise counterparts.
* `CategoryTheory.SimplicialObject.isSkeletal_iff_isIso`,
  `CategoryTheory.SimplicialObject.isoSkOfIsSkeletal`,
  `CategoryTheory.SimplicialObject.isSkeletal_sk_obj`,
  `CategoryTheory.SimplicialObject.isCoskeletal_cosk_obj`: counit characterization and skeleton /
  coskeleton idempotence under pointwise Kan extensions.
* `CategoryTheory.SimplicialObject.latchingMap`, `CategoryTheory.SimplicialObject.latchingCocone`,
  `CategoryTheory.SimplicialObject.isColimitLatchingCocone`: latching maps and colimit cocones.
* `CategoryTheory.SimplicialObject.latchingZeroTerminalObj`,
  `CategoryTheory.SimplicialObject.isTerminalLatchingZeroTerminalObj`,
  `CategoryTheory.SimplicialObject.latchingObjectZeroIso`,
  `CategoryTheory.SimplicialObject.isSplitMono_latchingMap_zero`,
  `CategoryTheory.SimplicialObject.isIso_latchingMap_zero_iff`: terminal object `([0]ᵒᵖ, σ₀ᵒᵖ)`,
  degree-one latching object, and split monomorphism structure of `X.latchingMap 0`.
* `CategoryTheory.SimplicialObject.isSkeletal_const_zero`,
  `CategoryTheory.SimplicialObject.isPointwiseLeftKanExtensionZeroOfIsSkeletal`,
  `CategoryTheory.SimplicialObject.isSkeletal_zero_iff_nonempty_isPointwiseLeftKanExtension`,
  `CategoryTheory.SimplicialObject.isSkeletal_zero_iff_forall_isIso_σ₀Iter`,
  `CategoryTheory.SimplicialObject.isSkeletal_zero_tfae`: `0`-skeletal rigidity and `List.TFAE`.
* `CategoryTheory.SimplicialObject.isCoskeletal_const_one`,
  `CategoryTheory.SimplicialObject.isCoskeletal_cechNerveTerminalFrom_zero`,
  `CategoryTheory.SimplicialObject.not_isCoskeletal_const_bool_zero`,
  `CategoryTheory.SimplicialObject.not_isSkeletal_cechNerveTerminalFrom_bool_zero`: low-dimensional
  coskeletality and separation witnesses on `Bool`.
-/

public section

open CategoryTheory Limits Opposite Functor SimplexCategory.Truncated

open scoped Simplicial

universe v u

namespace CategoryTheory.SimplicialObject

section GeneralHelpers

private lemma len_le_zero_fin_eq_zero {Δ : SimplexCategory} (hΔ : Δ.len ≤ 0)
    (x : Fin (Δ.len + 1)) : x = 0 := by
  ext
  have hx := x.isLt
  simp only [Fin.val_zero] at hx ⊢
  omega

private lemma isLeftKanExtension_precomp_iso {C' D' H' : Type*} [Category* C'] [Category* D']
    [Category* H'] {L : C' ⥤ D'} {F G : C' ⥤ H'} (i : F ≅ G) (F' : D' ⥤ H') (β : G ⟶ L ⋙ F')
    [F'.IsLeftKanExtension (i.hom ≫ β)] : F'.IsLeftKanExtension β where
  nonempty_isUniversal := ⟨IsInitial.ofUniqueHom
    (fun E ↦ StructuredArrow.homMk
      (F'.descOfIsLeftKanExtension (i.hom ≫ β) E.right (i.hom ≫ E.hom))
      (by
        rw [← cancel_epi i.hom, ← Category.assoc]
        exact F'.descOfIsLeftKanExtension_fac (i.hom ≫ β) E.right (i.hom ≫ E.hom)))
    (fun E m ↦ StructuredArrow.hom_ext _ _ <|
      F'.hom_ext_of_isLeftKanExtension (i.hom ≫ β) _ _ <| by
        have hm : β ≫ L.whiskerLeft m.right = E.hom := by simpa using StructuredArrow.w m
        dsimp
        rw [Category.assoc, hm,
          F'.descOfIsLeftKanExtension_fac (i.hom ≫ β) E.right (i.hom ≫ E.hom)])⟩

private lemma isRightKanExtension_postcomp_iso {C' D' H' : Type*} [Category* C'] [Category* D']
    [Category* H'] {L : C' ⥤ D'} {F G : C' ⥤ H'} (i : F ≅ G) (F' : D' ⥤ H') (β : L ⋙ F' ⟶ F)
    [F'.IsRightKanExtension (β ≫ i.hom)] : F'.IsRightKanExtension β where
  nonempty_isUniversal := ⟨IsTerminal.ofUniqueHom
    (fun E ↦ CostructuredArrow.homMk
      (F'.liftOfIsRightKanExtension (β ≫ i.hom) E.left (E.hom ≫ i.hom))
      (by
        rw [← cancel_mono i.hom, Category.assoc]
        exact F'.liftOfIsRightKanExtension_fac (β ≫ i.hom) E.left (E.hom ≫ i.hom)))
    (fun E m ↦ CostructuredArrow.hom_ext _ _ <|
      F'.hom_ext_of_isRightKanExtension (β ≫ i.hom) _ _ <| by
        have hm : L.whiskerLeft m.left ≫ β = E.hom := by simpa using CostructuredArrow.w m
        dsimp
        exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ i.hom) hm).trans
          (F'.liftOfIsRightKanExtension_fac (β ≫ i.hom) E.left (E.hom ≫ i.hom)).symm)⟩

end GeneralHelpers

variable {C : Type u} [Category.{v} C]

namespace Truncated

/-- The identity natural transformation exhibits a simplicial object `X` as a left extension of
its restriction along `(SimplexCategory.Truncated.inclusion n).op`. -/
@[expose, simps!]
def leftExtensionInclusion (X : SimplicialObject C) (n : ℕ) :
    LeftExtension (SimplexCategory.Truncated.inclusion n).op
      ((SimplexCategory.Truncated.inclusion n).op ⋙ X) :=
  LeftExtension.mk _ (𝟙 _)

/-- Transport pointwise `n`-skeletality of `X` along an isomorphism `e : X ≅ Y` of simplicial
objects. -/
def isPointwiseLeftKanExtensionOfIso {X Y : SimplicialObject C} (e : X ≅ Y) (n : ℕ)
    (h : (leftExtensionInclusion X n).IsPointwiseLeftKanExtension) :
    (leftExtensionInclusion Y n).IsPointwiseLeftKanExtension :=
  fun d ↦ IsColimit.equivOfNatIsoOfIso
    (isoWhiskerLeft (CostructuredArrow.proj (SimplexCategory.Truncated.inclusion n).op d)
      (isoWhiskerLeft (SimplexCategory.Truncated.inclusion n).op e))
    ((leftExtensionInclusion X n).coconeAt d)
    ((leftExtensionInclusion Y n).coconeAt d)
    (Cocone.ext (e.app d) fun g ↦ by
      dsimp [leftExtensionInclusion, LeftExtension.coconeAt]
      rw [Category.id_comp, Category.id_comp, Category.assoc, e.hom.naturality g.hom]
      exact Iso.inv_hom_id_app_assoc e ((SimplexCategory.Truncated.inclusion n).op.obj g.left) _)
    (h d)

/-- Equivalence between pointwise `n`-skeletality witnesses induced by an isomorphism `e : X ≅ Y`
of simplicial objects. -/
@[expose, simps]
def isPointwiseLeftKanExtensionEquivOfIso {X Y : SimplicialObject C} (e : X ≅ Y) (n : ℕ) :
    (leftExtensionInclusion X n).IsPointwiseLeftKanExtension ≃
      (leftExtensionInclusion Y n).IsPointwiseLeftKanExtension where
  toFun := isPointwiseLeftKanExtensionOfIso e n
  invFun := isPointwiseLeftKanExtensionOfIso e.symm n
  left_inv h := Subsingleton.elim _ h
  right_inv h := Subsingleton.elim _ h

/-- Transport pointwise `n`-coskeletality of `X` along an isomorphism `e : X ≅ Y` of simplicial
objects. -/
def isPointwiseRightKanExtensionOfIso {X Y : SimplicialObject C} (e : X ≅ Y) (n : ℕ)
    (h : (rightExtensionInclusion X n).IsPointwiseRightKanExtension) :
    (rightExtensionInclusion Y n).IsPointwiseRightKanExtension :=
  fun d ↦ IsLimit.equivOfNatIsoOfIso
    (isoWhiskerLeft (StructuredArrow.proj d (SimplexCategory.Truncated.inclusion n).op)
      (isoWhiskerLeft (SimplexCategory.Truncated.inclusion n).op e))
    ((rightExtensionInclusion X n).coneAt d)
    ((rightExtensionInclusion Y n).coneAt d)
    (Cone.ext (e.app d) fun g ↦ by
      dsimp [rightExtensionInclusion, RightExtension.coneAt]
      rw [Category.comp_id, Category.comp_id, e.hom.naturality])
    (h d)

/-- Equivalence between pointwise `n`-coskeletality witnesses induced by an isomorphism
`e : X ≅ Y` of simplicial objects. -/
@[expose, simps]
def isPointwiseRightKanExtensionEquivOfIso {X Y : SimplicialObject C} (e : X ≅ Y) (n : ℕ) :
    (rightExtensionInclusion X n).IsPointwiseRightKanExtension ≃
      (rightExtensionInclusion Y n).IsPointwiseRightKanExtension where
  toFun := isPointwiseRightKanExtensionOfIso e n
  invFun := isPointwiseRightKanExtensionOfIso e.symm n
  left_inv h := Subsingleton.elim _ h
  right_inv h := Subsingleton.elim _ h

end Truncated

/-- A simplicial object `X` is `n`-skeletal when it is a left Kan extension of its restriction
along `(SimplexCategory.Truncated.inclusion n).op` via the identity natural transformation. -/
@[mk_iff]
class IsSkeletal (X : SimplicialObject C) (n : ℕ) : Prop where
  /-- `X` is a left Kan extension of its `n`-truncation via the identity transformation. -/
  isLeftKanExtension :
    Functor.IsLeftKanExtension X (𝟙 ((SimplexCategory.Truncated.inclusion n).op ⋙ X))

attribute [instance] IsSkeletal.isLeftKanExtension

/-- If `X` is `n`-skeletal, then `Truncated.leftExtensionInclusion X n` is an initial object in
the category of left extensions of `(SimplexCategory.Truncated.inclusion n).op ⋙ X`. -/
noncomputable def IsSkeletal.isUniversalOfIsLeftKanExtension (X : SimplicialObject C) (n : ℕ)
    [X.IsSkeletal n] : (Truncated.leftExtensionInclusion X n).IsUniversal :=
  Functor.isUniversalOfIsLeftKanExtension _ _

/-- `n`-skeletality of simplicial objects is invariant under isomorphism. -/
theorem IsSkeletal.of_iso {X Y : SimplicialObject C} (e : X ≅ Y) (n : ℕ) [X.IsSkeletal n] :
    Y.IsSkeletal n := by
  let L := (SimplexCategory.Truncated.inclusion n).op
  have h₁ : Y.IsLeftKanExtension (whiskerLeft L e.hom) :=
    Functor.isLeftKanExtension_of_iso e (𝟙 (L ⋙ X)) (whiskerLeft L e.hom) (Category.id_comp _)
  have h₂ : Y.IsLeftKanExtension ((isoWhiskerLeft L e).hom ≫ 𝟙 (L ⋙ Y)) := by
    simpa only [isoWhiskerLeft_hom, Category.comp_id] using h₁
  exact ⟨isLeftKanExtension_precomp_iso (isoWhiskerLeft L e) Y (𝟙 (L ⋙ Y))⟩

/-- Isomorphic simplicial objects are simultaneously `n`-skeletal. -/
theorem isSkeletal_iff_of_iso {X Y : SimplicialObject C} (e : X ≅ Y) (n : ℕ) :
    X.IsSkeletal n ↔ Y.IsSkeletal n :=
  ⟨fun _ ↦ IsSkeletal.of_iso e n, fun _ ↦ IsSkeletal.of_iso e.symm n⟩

/-- `n`-coskeletality of simplicial objects is invariant under isomorphism. -/
theorem IsCoskeletal.of_iso {X Y : SimplicialObject C} (e : X ≅ Y) (n : ℕ) [X.IsCoskeletal n] :
    Y.IsCoskeletal n := by
  let L := (SimplexCategory.Truncated.inclusion n).op
  have h₁ : Y.IsRightKanExtension (whiskerLeft L e.inv) :=
    Functor.isRightKanExtension_of_iso e (𝟙 (L ⋙ X)) (whiskerLeft L e.inv)
      (by rw [← whiskerLeft_comp, e.hom_inv_id, whiskerLeft_id'])
  have h₂ : Y.IsRightKanExtension (𝟙 (L ⋙ Y) ≫ (isoWhiskerLeft L e.symm).hom) := by
    simpa only [isoWhiskerLeft_hom, Iso.symm_hom, Category.id_comp] using h₁
  exact ⟨isRightKanExtension_postcomp_iso (isoWhiskerLeft L e.symm) Y (𝟙 (L ⋙ Y))⟩

/-- Isomorphic simplicial objects are simultaneously `n`-coskeletal. -/
theorem isCoskeletal_iff_of_iso {X Y : SimplicialObject C} (e : X ≅ Y) (n : ℕ) :
    X.IsCoskeletal n ↔ Y.IsCoskeletal n :=
  ⟨fun _ ↦ IsCoskeletal.of_iso e n, fun _ ↦ IsCoskeletal.of_iso e.symm n⟩

/-- Isomorphic simplicial objects are simultaneously pointwise `n`-skeletal. -/
theorem nonempty_isPointwiseLeftKanExtension_iff_of_iso {X Y : SimplicialObject C} (e : X ≅ Y)
    (n : ℕ) :
    Nonempty (Truncated.leftExtensionInclusion X n).IsPointwiseLeftKanExtension ↔
      Nonempty (Truncated.leftExtensionInclusion Y n).IsPointwiseLeftKanExtension :=
  (Truncated.isPointwiseLeftKanExtensionEquivOfIso e n).nonempty_congr

/-- Isomorphic simplicial objects are simultaneously pointwise `n`-coskeletal. -/
theorem nonempty_isPointwiseRightKanExtension_iff_of_iso {X Y : SimplicialObject C} (e : X ≅ Y)
    (n : ℕ) :
    Nonempty (Truncated.rightExtensionInclusion X n).IsPointwiseRightKanExtension ↔
      Nonempty (Truncated.rightExtensionInclusion Y n).IsPointwiseRightKanExtension :=
  (Truncated.isPointwiseRightKanExtensionEquivOfIso e n).nonempty_congr

section HasLeftKanExtension

variable (n : ℕ)
  [∀ (F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ C),
    (SimplexCategory.Truncated.inclusion n).op.HasLeftKanExtension F]

namespace Truncated

/-- The `n`-skeleton of an `n`-truncated simplicial object, equipped with the unit of the
adjunction `Truncated.sk n ⊣ truncation n`, is a left Kan extension. -/
instance sk_obj_isLeftKanExtension (T : SimplicialObject.Truncated C n) :
    ((Truncated.sk n).obj T).IsLeftKanExtension ((skAdj n).unit.app T) := by
  dsimp [skAdj]
  rw [lanAdjunction_unit]
  infer_instance

end Truncated

variable (X : SimplicialObject C)

/-- When left Kan extensions along `(SimplexCategory.Truncated.inclusion n).op` exist, `X` is
`n`-skeletal if and only if the counit `(skAdj n).counit.app X : (sk n).obj X ⟶ X` is an
isomorphism. -/
theorem isSkeletal_iff_isIso : X.IsSkeletal n ↔ IsIso ((skAdj n).counit.app X) := by
  rw [isSkeletal_iff]
  exact isLeftKanExtension_iff_isIso ((skAdj n).counit.app X)
    ((skAdj n).unit.app _) (𝟙 _) ((skAdj n).right_triangle_components X)

/-- For an `n`-skeletal simplicial object `X`, the counit component `(skAdj n).counit.app X` is an
isomorphism. -/
instance instIsIsoSkAdjCounitApp [X.IsSkeletal n] : IsIso ((skAdj n).counit.app X) :=
  (isSkeletal_iff_isIso n X).mp inferInstance

/-- The canonical isomorphism `(sk n).obj X ≅ X` when `X` is `n`-skeletal and the `n`-skeleton
functor exists. -/
@[expose, simps! hom]
noncomputable def isoSkOfIsSkeletal [X.IsSkeletal n] : (sk n).obj X ≅ X :=
  asIso ((skAdj n).counit.app X)

/-- The latching map of `X` in degree `n + 1`, from the latching object `((sk n).obj X) _⦋n + 1⦌`
to `X _⦋n + 1⦌`, defined as the component at `⦋n + 1⦌` of `(skAdj n).counit.app X`. -/
noncomputable def latchingMap : ((sk n).obj X) _⦋n + 1⦌ ⟶ X _⦋n + 1⦌ :=
  ((skAdj n).counit.app X).app (op ⦋n + 1⦌)

/-- Unfolded characterization of `latchingMap` as the component of `(skAdj n).counit.app X` at
`op ⦋n + 1⦌`. -/
theorem latchingMap_def : X.latchingMap n = ((skAdj n).counit.app X).app (op ⦋n + 1⦌) :=
  (rfl)

/-- For an `n`-skeletal simplicial object `X`, the latching map `X.latchingMap n` is an
isomorphism. -/
instance instIsIsoLatchingMap [X.IsSkeletal n] : IsIso (X.latchingMap n) := by
  rw [latchingMap_def]; infer_instance

/-- The cocone over the degeneracies `⦋n + 1⦌ ⟶ ⦋k⦌` with `k ≤ n` whose point is the latching
object `((sk n).obj X) _⦋n + 1⦌`. It is a colimit cocone when the left Kan extensions defining
`sk n` are pointwise (`isColimitLatchingCocone`). -/
noncomputable abbrev latchingCocone :
    Cocone (CostructuredArrow.proj (SimplexCategory.Truncated.inclusion n).op (op ⦋n + 1⦌) ⋙
      (truncation n).obj X) :=
  (LeftExtension.mk _ ((skAdj n).unit.app ((truncation n).obj X))).coconeAt (op ⦋n + 1⦌)

/-- Precomposing the latching map with the cocone leg at a degeneracy `f` recovers `X.map f.hom`. -/
@[reassoc]
theorem ι_latchingMap
    (f : CostructuredArrow (SimplexCategory.Truncated.inclusion n).op (op ⦋n + 1⦌)) :
    (X.latchingCocone n).ι.app f ≫ X.latchingMap n = X.map f.hom := by
  have h := congr_app ((skAdj (C := C) n).right_triangle_components X) f.left
  have h' := ((skAdj (C := C) n).counit.app X).naturality f.hom
  dsimp [latchingMap] at h h' ⊢
  rw [Category.assoc, h', ← Category.assoc]
  exact (congrArg (· ≫ X.map f.hom) h).trans (Category.id_comp _)

variable {X} in
/-- Naturality of `latchingMap` with respect to morphisms `φ : X ⟶ Y` of simplicial objects. -/
@[reassoc]
theorem latchingMap_naturality {Y : SimplicialObject C} (φ : X ⟶ Y) :
    ((sk n).map φ).app (op ⦋n + 1⦌) ≫ Y.latchingMap n =
      X.latchingMap n ≫ φ.app (op ⦋n + 1⦌) :=
  congr_app ((skAdj n).counit.naturality φ) (op ⦋n + 1⦌)

end HasLeftKanExtension

section PointwiseKanExtensions

/-- Under pointwise left Kan extensions along `(SimplexCategory.Truncated.inclusion n).op`, the
unit of `skAdj n` is a natural isomorphism (without requiring right Kan extensions). -/
theorem isIso_skAdj_unit (n : ℕ)
    [∀ (F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ C),
      (SimplexCategory.Truncated.inclusion n).op.HasPointwiseLeftKanExtension F] :
    IsIso (skAdj (C := C) n).unit :=
  coreflective' (SimplexCategory.Truncated.inclusion n).op

/-- Under pointwise left Kan extensions along `(SimplexCategory.Truncated.inclusion n).op`, the
`n`-skeleton `((sk n).obj X)` of any simplicial object `X` is `n`-skeletal. -/
instance isSkeletal_sk_obj (n : ℕ)
    [∀ (F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ C),
      (SimplexCategory.Truncated.inclusion n).op.HasPointwiseLeftKanExtension F]
    (X : SimplicialObject C) : ((sk n).obj X).IsSkeletal n := by
  have : IsIso (skAdj (C := C) n).unit := isIso_skAdj_unit n
  let T := (truncation n).obj X
  let u := (Truncated.sk n).map ((skAdj n).unit.app T)
  have tri := (skAdj n).left_triangle_components T
  rw [isSkeletal_iff_isIso]
  change IsIso ((skAdj n).counit.app ((Truncated.sk n).obj T))
  refine ⟨⟨u, ?_, tri⟩⟩
  rw [← cancel_epi u, ← Category.assoc, tri]
  dsimp [u]
  rw [Category.id_comp, Category.comp_id]

/-- Under pointwise right Kan extensions along `(SimplexCategory.Truncated.inclusion n).op`, the
counit of `coskAdj n` is a natural isomorphism (without requiring left Kan extensions). -/
theorem isIso_coskAdj_counit (n : ℕ)
    [∀ (F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ C),
      (SimplexCategory.Truncated.inclusion n).op.HasPointwiseRightKanExtension F] :
    IsIso (coskAdj (C := C) n).counit :=
  reflective' (SimplexCategory.Truncated.inclusion n).op

/-- Under pointwise right Kan extensions along `(SimplexCategory.Truncated.inclusion n).op`, the
`n`-coskeleton `((cosk n).obj X)` of any simplicial object `X` is `n`-coskeletal. -/
instance isCoskeletal_cosk_obj (n : ℕ)
    [∀ (F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ C),
      (SimplexCategory.Truncated.inclusion n).op.HasPointwiseRightKanExtension F]
    (X : SimplicialObject C) : ((cosk n).obj X).IsCoskeletal n := by
  have : IsIso (coskAdj (C := C) n).counit := isIso_coskAdj_counit n
  let T := (truncation n).obj X
  let c := (Truncated.cosk n).map ((coskAdj n).counit.app T)
  have tri := (coskAdj n).right_triangle_components T
  rw [isCoskeletal_iff_isIso]
  change IsIso ((coskAdj n).unit.app ((Truncated.cosk n).obj T))
  refine ⟨⟨c, tri, ?_⟩⟩
  rw [← cancel_mono c, Category.assoc, tri]
  dsimp [c]
  rw [Category.comp_id, Category.id_comp]

section LatchingColimit

variable (n : ℕ)
  [∀ (F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ C),
    (SimplexCategory.Truncated.inclusion n).op.HasPointwiseLeftKanExtension F]
  (X : SimplicialObject C)

/-- When the left Kan extensions defining `sk n` are pointwise, `X.latchingCocone n` exhibits the
latching object `((sk n).obj X) _⦋n + 1⦌` as a colimit over degeneracies `⦋n + 1⦌ ⟶ ⦋k⦌`
(`k ≤ n`). -/
noncomputable def isColimitLatchingCocone : IsColimit (X.latchingCocone n) :=
  isPointwiseLeftKanExtensionOfIsLeftKanExtension _ _ (op ⦋n + 1⦌)

variable {X n} in
/-- Two morphisms out of the latching object `((sk n).obj X) _⦋n + 1⦌` agree if their composites
with every cocone leg of `X.latchingCocone n` agree. -/
theorem sk_obj_hom_ext {Z : C} {g h : ((sk n).obj X) _⦋n + 1⦌ ⟶ Z}
    (w : ∀ f, (X.latchingCocone n).ι.app f ≫ g = (X.latchingCocone n).ι.app f ≫ h) : g = h :=
  (X.isColimitLatchingCocone n).hom_ext w

end LatchingColimit

end PointwiseKanExtensions

section LatchingDegreeOne

/-- The object `([0]ᵒᵖ, σ₀ᵒᵖ)` in the costructured category of `0`-truncated quotients of `⦋1⦌`,
representing the unique degeneracy `σ 0 : ⦋1⦌ ⟶ ⦋0⦌`. -/
@[expose, simps! left hom]
def latchingZeroTerminalObj :
    CostructuredArrow (SimplexCategory.Truncated.inclusion 0).op (op ⦋1⦌) :=
  CostructuredArrow.mk (Y := op ⦋0⦌₀) (SimplexCategory.σ (n := 0) 0).op

/-- Unfolded characterization of `latchingZeroTerminalObj`. -/
theorem latchingZeroTerminalObj_def :
    latchingZeroTerminalObj =
      CostructuredArrow.mk (Y := op ⦋0⦌₀) (SimplexCategory.σ (n := 0) 0).op :=
  (rfl)

private def toLatchingZeroTerminalObj
    (f : CostructuredArrow (SimplexCategory.Truncated.inclusion 0).op (op ⦋1⦌)) :
    f ⟶ latchingZeroTerminalObj :=
  CostructuredArrow.homMk
    (.op (SimplexCategory.Truncated.Hom.tr
      (SimplexCategory.const ⦋0⦌ f.left.unop.obj 0) (by simp) f.left.unop.property))
    (Quiver.Hom.unop_inj <| by
      ext x : 3
      exact (len_le_zero_fin_eq_zero f.left.unop.property _).symm)

/-- The object `latchingZeroTerminalObj` (`([0]ᵒᵖ, σ₀ᵒᵖ)`) is terminal in the costructured
category `CostructuredArrow (SimplexCategory.Truncated.inclusion 0).op (op ⦋1⦌)` of `0`-truncated
quotients of `⦋1⦌`. -/
def isTerminalLatchingZeroTerminalObj : IsTerminal latchingZeroTerminalObj :=
  IsTerminal.ofUniqueHom toLatchingZeroTerminalObj fun f m ↦
    CostructuredArrow.hom_ext _ _ <| Quiver.Hom.unop_inj <|
      (SimplexCategory.Truncated.inclusion 0).map_injective <| by
        ext x : 3
        exact len_le_zero_fin_eq_zero f.left.unop.property _

private abbrev degeneracyCocone (X : SimplicialObject C) :
    Cocone (CostructuredArrow.proj (SimplexCategory.Truncated.inclusion 0).op (op ⦋1⦌) ⋙
      (truncation 0).obj X) where
  pt := X _⦋0⦌
  ι :=
    { app f := X.map (SimplexCategory.const ⦋0⦌ f.left.unop.obj 0).op
      naturality f f' φ := by
        dsimp [truncation]
        rw [Category.comp_id, ← X.map_comp, ← op_comp, SimplexCategory.const_comp]
        congr 3
        exact len_le_zero_fin_eq_zero f.left.unop.property _ }

private def isColimitDegeneracyCocone (X : SimplicialObject C) :
    IsColimit (degeneracyCocone X) where
  desc s := s.ι.app latchingZeroTerminalObj
  fac s f := by
    rw [← s.w (toLatchingZeroTerminalObj f)]
    rfl
  uniq s m hm := by
    have h0 := hm latchingZeroTerminalObj
    dsimp [degeneracyCocone, latchingZeroTerminalObj, truncation] at h0
    rw [← SimplexCategory.eq_const_to_zero (𝟙 ⦋0⦌), op_id, X.map_id, Category.id_comp] at h0
    exact h0

section

variable [∀ (F : (SimplexCategory.Truncated 0)ᵒᵖ ⥤ C),
    (SimplexCategory.Truncated.inclusion 0).op.HasPointwiseLeftKanExtension F]
  (X : SimplicialObject C)

/-- In degree `1`, the latching object `((sk 0).obj X) _⦋1⦌` is canonically isomorphic to `X _⦋0⦌`,
corresponding to the unique degeneracy `σ 0 : ⦋1⦌ ⟶ ⦋0⦌`. -/
noncomputable def latchingObjectZeroIso : ((sk 0).obj X) _⦋1⦌ ≅ X _⦋0⦌ :=
  (X.isColimitLatchingCocone 0).coconePointUniqueUpToIso (isColimitDegeneracyCocone X)

/-- Composing the cocone leg of `X.latchingCocone 0` at a degeneracy `f` with
`X.latchingObjectZeroIso.hom` yields `X.map (SimplexCategory.const ⦋0⦌ f.left.unop.obj 0).op`. -/
@[reassoc]
theorem ι_latchingObjectZeroIso_hom
    (f : CostructuredArrow (SimplexCategory.Truncated.inclusion 0).op (op ⦋1⦌)) :
    (X.latchingCocone 0).ι.app f ≫ X.latchingObjectZeroIso.hom =
      X.map (SimplexCategory.const ⦋0⦌ f.left.unop.obj 0).op :=
  (X.isColimitLatchingCocone 0).comp_coconePointUniqueUpToIso_hom (isColimitDegeneracyCocone X) f

/-- The inverse of `X.latchingObjectZeroIso` is the cocone leg of `X.latchingCocone 0` at the
unique degeneracy `σ 0 : ⦋1⦌ ⟶ ⦋0⦌`. -/
theorem latchingObjectZeroIso_inv :
    X.latchingObjectZeroIso.inv =
      (X.latchingCocone 0).ι.app (.mk (Y := op ⦋0⦌₀) (SimplexCategory.σ (n := 0) 0).op) := by
  have h := (X.isColimitLatchingCocone 0).comp_coconePointUniqueUpToIso_inv
    (isColimitDegeneracyCocone X) latchingZeroTerminalObj
  dsimp [degeneracyCocone, latchingZeroTerminalObj, truncation] at h
  rw [← SimplexCategory.eq_const_to_zero (𝟙 ⦋0⦌), op_id, X.map_id, Category.id_comp] at h
  exact h

/-- Under `latchingObjectZeroIso`, precomposing `X.latchingMap 0` with `latchingObjectZeroIso.inv`
yields the degeneracy map `X.σ 0 : X _⦋0⦌ ⟶ X _⦋1⦌`. -/
@[reassoc (attr := simp)]
theorem latchingObjectZeroIso_inv_comp_latchingMap_zero :
    X.latchingObjectZeroIso.inv ≫ X.latchingMap 0 = X.σ 0 := by
  rw [latchingObjectZeroIso_inv, ι_latchingMap]
  rfl

/-- Composing `X.latchingMap 0` with `X.δ 0` recovers `X.latchingObjectZeroIso.hom`. -/
@[reassoc (attr := simp)]
theorem latchingMap_zero_comp_δ_zero :
    X.latchingMap 0 ≫ X.δ 0 = X.latchingObjectZeroIso.hom := by
  rw [← cancel_epi X.latchingObjectZeroIso.inv,
    latchingObjectZeroIso_inv_comp_latchingMap_zero_assoc, Iso.inv_hom_id]
  exact X.δ_comp_σ_self' (i := 0) rfl

/-- Composing `X.latchingMap 0` with `X.δ 1` recovers `X.latchingObjectZeroIso.hom`. -/
@[reassoc (attr := simp)]
theorem latchingMap_zero_comp_δ_one :
    X.latchingMap 0 ≫ X.δ 1 = X.latchingObjectZeroIso.hom := by
  rw [← cancel_epi X.latchingObjectZeroIso.inv,
    latchingObjectZeroIso_inv_comp_latchingMap_zero_assoc, Iso.inv_hom_id]
  exact X.δ_comp_σ_succ' (i := 0) rfl

/-- In degree `1`, the latching map `X.latchingMap 0 : ((sk 0).obj X) _⦋1⦌ ⟶ X _⦋1⦌` is always a
split monomorphism, retracted by `X.δ 0 ≫ X.latchingObjectZeroIso.inv`. -/
instance isSplitMono_latchingMap_zero : IsSplitMono (X.latchingMap 0) :=
  IsSplitMono.mk'
    { retraction := X.δ 0 ≫ X.latchingObjectZeroIso.inv
      id := by simp }

/-- In degree `1`, the latching map `X.latchingMap 0` is an isomorphism if and only if the
degeneracy `X.σ 0 : X _⦋0⦌ ⟶ X _⦋1⦌` is an isomorphism. -/
theorem isIso_latchingMap_zero_iff :
    IsIso (X.latchingMap 0) ↔ IsIso (X.σ (n := 0) 0) := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · rw [← latchingObjectZeroIso_inv_comp_latchingMap_zero]
    infer_instance
  · have h : X.latchingMap 0 = X.latchingObjectZeroIso.hom ≫ X.σ 0 := by
      rw [← latchingObjectZeroIso_inv_comp_latchingMap_zero, Iso.hom_inv_id_assoc]
    rw [h]
    infer_instance

end

end LatchingDegreeOne

section LowDimensionalRigidity

/-- For any object `A : C`, the constant simplicial object `(const C).obj A` is a pointwise left
Kan extension of its `0`-truncation, with no colimit assumptions on `C`. -/
def isPointwiseLeftKanExtensionConstZero (A : C) :
    (Truncated.leftExtensionInclusion ((const C).obj A) 0).IsPointwiseLeftKanExtension := by
  intro d
  let f₀ : CostructuredArrow (SimplexCategory.Truncated.inclusion 0).op d :=
    CostructuredArrow.mk (Y := op ⦋0⦌₀) (SimplexCategory.const d.unop ⦋0⦌ 0).op
  let toF₀ (f : CostructuredArrow (SimplexCategory.Truncated.inclusion 0).op d) : f ⟶ f₀ :=
    CostructuredArrow.homMk
      (.op (SimplexCategory.Truncated.Hom.tr
        (SimplexCategory.const ⦋0⦌ f.left.unop.obj 0) (by simp) f.left.unop.property))
      (Quiver.Hom.unop_inj <| by
        ext x : 3
        exact (len_le_zero_fin_eq_zero f.left.unop.property _).symm)
  exact
    { desc s := s.ι.app f₀
      fac s f := by
        have hw := s.w (toF₀ f)
        dsimp [Truncated.leftExtensionInclusion, LeftExtension.coconeAt] at hw ⊢
        simpa using hw
      uniq s m hm := by
        have h0 := hm f₀
        dsimp [Truncated.leftExtensionInclusion, LeftExtension.coconeAt] at m h0
        rw [Category.id_comp, Category.id_comp] at h0
        exact h0 }

/-- Every constant simplicial object `(const C).obj A` is `0`-skeletal in an arbitrary category
`C`, with no colimit or Kan-extension hypotheses. -/
instance isSkeletal_const_zero (A : C) : ((const C).obj A).IsSkeletal 0 :=
  ⟨(isPointwiseLeftKanExtensionConstZero A).isLeftKanExtension⟩

/-- The canonical morphism `(const C).obj (X _⦋0⦌) ⟶ X` induced by the unique maps `⦋m⦌ ⟶ ⦋0⦌` in
`SimplexCategory`. -/
def constZeroToSelf (X : SimplicialObject C) : (const C).obj (X _⦋0⦌) ⟶ X where
  app d := X.map (SimplexCategory.const d.unop ⦋0⦌ 0).op
  naturality _ _ _ := by dsimp; rw [Category.id_comp, ← X.map_comp]; congr 1

/-- Unfolded characterization of `constZeroToSelf X` as a natural transformation. -/
theorem constZeroToSelf_def (X : SimplicialObject C) :
    constZeroToSelf X =
      { app d := X.map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        naturality _ _ _ := by dsimp; rw [Category.id_comp, ← X.map_comp]; congr 1 } :=
  NatTrans.ext rfl

/-- Component of `constZeroToSelf X` at `d : SimplexCategoryᵒᵖ`. -/
theorem constZeroToSelf_app (X : SimplicialObject C) (d : SimplexCategoryᵒᵖ) :
    (constZeroToSelf X).app d = X.map (SimplexCategory.const d.unop ⦋0⦌ 0).op :=
  (rfl)

/-- Evaluation of `constZeroToSelf X` at `op ⦋m⦌` is `X.σ₀Iter m (zero_add m)`. -/
@[simp, grind =]
theorem constZeroToSelf_app_mk (X : SimplicialObject C) (m : ℕ) :
    (constZeroToSelf X).app (op ⦋m⦌) = X.σ₀Iter m (zero_add m) := by
  dsimp [constZeroToSelf, σ₀Iter]
  congr 2
  exact (SimplexCategory.eq_const_to_zero _).symm

private def truncationZeroConstIso (X : SimplicialObject C) :
    (SimplexCategory.Truncated.inclusion 0).op ⋙ (const C).obj (X _⦋0⦌) ≅
      (SimplexCategory.Truncated.inclusion 0).op ⋙ X :=
  NatIso.ofComponents
    (fun d ↦
      { hom := X.map (SimplexCategory.const d.unop.obj ⦋0⦌ 0).op
        inv := X.map (SimplexCategory.const ⦋0⦌ d.unop.obj 0).op
        hom_inv_id := by
          dsimp
          rw [← X.map_comp, ← op_comp, Subsingleton.elim (_ ≫ _) (𝟙 ⦋0⦌), op_id, X.map_id]
        inv_hom_id := by
          have h : d.unop.obj.const ⦋0⦌ 0 ≫ ⦋0⦌.const d.unop.obj 0 = 𝟙 d.unop.obj := by
            ext x : 3; exact (len_le_zero_fin_eq_zero d.unop.property x).symm
          dsimp; rw [← X.map_comp, ← op_comp, h, op_id, X.map_id] })
    (fun φ ↦ by
      dsimp
      rw [Category.id_comp, ← X.map_comp, ← op_comp]
      congr 2)

private lemma truncationZeroConstIso_hom (X : SimplicialObject C) :
    (truncationZeroConstIso X).hom =
      whiskerLeft (SimplexCategory.Truncated.inclusion 0).op (constZeroToSelf X) :=
  rfl

/-- In an arbitrary category `C`, a simplicial object `X` is `0`-skeletal if and only if every
iterated degeneracy `X.σ₀Iter m (zero_add m) : X _⦋0⦌ ⟶ X _⦋m⦌` is an isomorphism. -/
theorem isSkeletal_zero_iff_forall_isIso_σ₀Iter (X : SimplicialObject C) :
    X.IsSkeletal 0 ↔ ∀ m : ℕ, IsIso (X.σ₀Iter m (zero_add m)) := by
  let L := (SimplexCategory.Truncated.inclusion 0).op
  have hiff : X.IsLeftKanExtension (𝟙 (L ⋙ X)) ↔
      X.IsLeftKanExtension ((truncationZeroConstIso X).hom ≫ 𝟙 (L ⋙ X)) :=
    ⟨fun _ ↦ by
      have : X.IsLeftKanExtension
          ((truncationZeroConstIso X).symm.hom ≫ (truncationZeroConstIso X).hom ≫ 𝟙 (L ⋙ X)) := by
        simpa only [Iso.symm_hom, Iso.inv_hom_id_assoc] using
          (inferInstance : X.IsLeftKanExtension (𝟙 (L ⋙ X)))
      exact isLeftKanExtension_precomp_iso (truncationZeroConstIso X).symm X _,
     fun _ ↦ isLeftKanExtension_precomp_iso (truncationZeroConstIso X) X (𝟙 (L ⋙ X))⟩
  rw [isSkeletal_iff, hiff, Category.comp_id, truncationZeroConstIso_hom,
    Functor.isLeftKanExtension_iff_isIso (constZeroToSelf X)
      (𝟙 (L ⋙ (const C).obj (X _⦋0⦌))) _ (Category.id_comp _),
    NatTrans.isIso_iff_isIso_app]
  refine ⟨fun h m ↦ by simpa only [constZeroToSelf_app_mk] using h (op ⦋m⦌), fun h d ↦ ?_⟩
  change IsIso ((constZeroToSelf X).app (op ⦋d.unop.len⦌))
  rw [constZeroToSelf_app_mk]
  exact h d.unop.len

/-- For a `0`-skeletal simplicial object `X`, the canonical morphism
`constZeroToSelf X : (const C).obj (X _⦋0⦌) ⟶ X` is an isomorphism. -/
instance instIsIsoConstZeroToSelf (X : SimplicialObject C) [X.IsSkeletal 0] :
    IsIso (constZeroToSelf X) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  change IsIso ((constZeroToSelf X).app (op ⦋d.unop.len⦌))
  rw [constZeroToSelf_app_mk]
  exact (isSkeletal_zero_iff_forall_isIso_σ₀Iter X).mp inferInstance d.unop.len

/-- Every `0`-skeletal simplicial object `X` in an arbitrary category `C` is a pointwise left Kan
extension of its `0`-truncation, with no colimit assumptions on `C`. -/
noncomputable def isPointwiseLeftKanExtensionZeroOfIsSkeletal (X : SimplicialObject C)
    [X.IsSkeletal 0] : (Truncated.leftExtensionInclusion X 0).IsPointwiseLeftKanExtension :=
  Truncated.isPointwiseLeftKanExtensionOfIso (asIso (constZeroToSelf X)) 0
    (isPointwiseLeftKanExtensionConstZero (X _⦋0⦌))

/-- In an arbitrary category `C`, a simplicial object `X` is `0`-skeletal if and only if it is
pointwise `0`-skeletal. -/
theorem isSkeletal_zero_iff_nonempty_isPointwiseLeftKanExtension (X : SimplicialObject C) :
    X.IsSkeletal 0 ↔
      Nonempty (Truncated.leftExtensionInclusion X 0).IsPointwiseLeftKanExtension :=
  ⟨fun hX ↦ ⟨@isPointwiseLeftKanExtensionZeroOfIsSkeletal _ _ X hX⟩,
    fun ⟨h⟩ ↦ ⟨h.isLeftKanExtension⟩⟩

/-- Threefold equivalence characterizing `0`-skeletal simplicial objects in an arbitrary category
`C` via pointwise `0`-skeletality and invertibility of all iterated degeneracies from degree `0`. -/
theorem isSkeletal_zero_tfae (X : SimplicialObject C) :
    [X.IsSkeletal 0,
      Nonempty (Truncated.leftExtensionInclusion X 0).IsPointwiseLeftKanExtension,
      ∀ m : ℕ, IsIso (X.σ₀Iter m (zero_add m))].TFAE := by
  tfae_have 1 ↔ 2 := isSkeletal_zero_iff_nonempty_isPointwiseLeftKanExtension X
  tfae_have 1 ↔ 3 := isSkeletal_zero_iff_forall_isIso_σ₀Iter X
  tfae_finish

/-- For any object `A : C` and `1 ≤ n`, the constant simplicial object `(const C).obj A` is a
pointwise right Kan extension of its `n`-truncation, with no limit assumptions on `C`. -/
def isPointwiseRightKanExtensionConstOfOneLe (A : C) {n : ℕ} (hn : 1 ≤ n) :
    (Truncated.rightExtensionInclusion ((const C).obj A) n).IsPointwiseRightKanExtension := by
  intro d
  let zObj : SimplexCategory.Truncated n := ⟨⦋0⦌, Nat.zero_le n⟩
  let oObj : SimplexCategory.Truncated n := ⟨⦋1⦌, hn⟩
  let v (i : Fin (d.unop.len + 1)) :
      StructuredArrow d (SimplexCategory.Truncated.inclusion n).op :=
    StructuredArrow.mk (Y := op zObj) (SimplexCategory.const ⦋0⦌ d.unop i).op
  let e (i : Fin (d.unop.len + 1)) :
      StructuredArrow d (SimplexCategory.Truncated.inclusion n).op :=
    StructuredArrow.mk (Y := op oObj)
      (SimplexCategory.mkOfLe (n := d.unop.len) 0 i (Fin.zero_le i)).op
  let edgeToZero (i : Fin (d.unop.len + 1)) : e i ⟶ v 0 :=
    StructuredArrow.homMk
      (.op (SimplexCategory.Truncated.Hom.tr (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
        (Nat.zero_le n) hn))
      (Quiver.Hom.unop_inj rfl)
  let edgeToIth (i : Fin (d.unop.len + 1)) : e i ⟶ v i :=
    StructuredArrow.homMk
      (.op (SimplexCategory.Truncated.Hom.tr (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
        (Nat.zero_le n) hn))
      (Quiver.Hom.unop_inj rfl)
  let faceToVertex (f : StructuredArrow d (SimplexCategory.Truncated.inclusion n).op) :
      f ⟶ v (f.hom.unop.toOrderHom 0) :=
    StructuredArrow.homMk
      (.op (SimplexCategory.Truncated.Hom.tr
        (SimplexCategory.const ⦋0⦌ f.right.unop.obj 0) (Nat.zero_le n) f.right.unop.property))
      (Quiver.Hom.unop_inj rfl)
  exact
    { lift s := s.π.app (v 0)
      fac s f := by
        have hfv := s.w (faceToVertex f)
        have he0 := s.w (edgeToZero (f.hom.unop.toOrderHom 0))
        have hei := s.w (edgeToIth (f.hom.unop.toOrderHom 0))
        dsimp [Truncated.rightExtensionInclusion, RightExtension.coneAt] at hfv he0 hei ⊢
        rw [Category.comp_id] at hfv he0 hei
        rw [Category.comp_id, Category.comp_id]
        exact (he0.symm.trans hei).trans hfv.symm
      uniq s m hm := by
        have h0 := hm (v 0)
        dsimp [Truncated.rightExtensionInclusion, RightExtension.coneAt] at m h0
        rw [Category.comp_id, Category.comp_id] at h0
        exact h0 }

/-- For `1 ≤ n`, every constant simplicial object `(const C).obj A` is `n`-coskeletal in an
arbitrary category `C`, with no limit or Kan-extension hypotheses. -/
theorem isCoskeletal_const_of_one_le (A : C) {n : ℕ} (hn : 1 ≤ n) :
    ((const C).obj A).IsCoskeletal n :=
  ⟨(isPointwiseRightKanExtensionConstOfOneLe A hn).isRightKanExtension⟩

/-- Every constant simplicial object `(const C).obj A` is `1`-coskeletal in an arbitrary category
`C`, with no limit or Kan-extension hypotheses. -/
instance isCoskeletal_const_one (A : C) : ((const C).obj A).IsCoskeletal 1 :=
  isCoskeletal_const_of_one_le A le_rfl

section CechNerve

variable [HasFiniteProducts C]

/-- When `C` has finite products, the terminal Čech nerve `cechNerveTerminalFrom U` is a pointwise
right Kan extension of its `0`-truncation. -/
noncomputable def isPointwiseRightKanExtensionCechNerveTerminalFromZero (U : C) :
    (Truncated.rightExtensionInclusion (cechNerveTerminalFrom U) 0).IsPointwiseRightKanExtension :=
  fun d ↦ by
    let X := cechNerveTerminalFrom U
    let v (i : Fin (d.unop.len + 1)) :
        StructuredArrow d (SimplexCategory.Truncated.inclusion 0).op :=
      StructuredArrow.mk (Y := op ⦋0⦌₀) (SimplexCategory.const ⦋0⦌ ⦋d.unop.len⦌ i).op
    let fromVertex (f : StructuredArrow d (SimplexCategory.Truncated.inclusion 0).op) :
        v (f.hom.unop.toOrderHom 0) ⟶ f :=
      StructuredArrow.homMk
        (.op (SimplexCategory.Truncated.Hom.tr
          (SimplexCategory.const f.right.unop.obj ⦋0⦌ 0) f.right.unop.property (by simp)))
        (Quiver.Hom.unop_inj <| by
          ext x : 3
          exact congrArg f.hom.unop.toOrderHom
            (len_le_zero_fin_eq_zero f.right.unop.property x).symm)
    exact
      { lift s := cechNerveTerminalFrom.lift U fun i ↦ s.π.app (v i)
        fac s f := by
          let E := Truncated.rightExtensionInclusion X 0
          have hw := s.w (fromVertex f)
          have hEw := (E.coneAt d).w (fromVertex f)
          dsimp [E, Truncated.rightExtensionInclusion, RightExtension.coneAt] at hEw ⊢
          rw [← hw, ← hEw, ← Category.assoc]
          congr 1
          dsimp [v, X]
          rw [Category.comp_id, cechNerveTerminalFrom.lift_map_const]
        uniq s m hm :=
          cechNerveTerminalFrom.hom_ext U fun i ↦ by
            rw [cechNerveTerminalFrom.lift_map_const]
            have hi := hm (v i)
            dsimp [Truncated.rightExtensionInclusion, RightExtension.coneAt, v] at hi
            rw [Category.comp_id] at hi
            exact hi }

/-- When `C` has finite products, every terminal Čech nerve `cechNerveTerminalFrom U` is
`0`-coskeletal. -/
instance isCoskeletal_cechNerveTerminalFrom_zero (U : C) :
    (cechNerveTerminalFrom U).IsCoskeletal 0 :=
  ⟨(isPointwiseRightKanExtensionCechNerveTerminalFromZero U).isRightKanExtension⟩

private noncomputable def truncationZeroConstIsoCech (U : C) :
    (SimplexCategory.Truncated.inclusion 0).op ⋙ (const C).obj U ≅
      (SimplexCategory.Truncated.inclusion 0).op ⋙ cechNerveTerminalFrom U :=
  NatIso.ofComponents
    (fun d ↦
      { hom := Pi.lift fun _ : Fin (d.unop.obj.len + 1) ↦ 𝟙 U
        inv := Pi.π (fun _ : Fin (d.unop.obj.len + 1) ↦ U) 0
        hom_inv_id := by dsimp [cechNerveTerminalFrom]; simp
        inv_hom_id := Pi.hom_ext _ _ fun k ↦ by
          dsimp [cechNerveTerminalFrom]; simp [len_le_zero_fin_eq_zero d.unop.property k] })
    (fun φ ↦ Pi.hom_ext _ _ fun k ↦ by dsimp [cechNerveTerminalFrom]; simp)

/-- If `(const C).obj A` is `0`-coskeletal in a category with finite products, then `A` is
subterminal: every hom-set `Z ⟶ A` is a subsingleton. -/
theorem subsingleton_hom_of_isCoskeletal_const_zero (A Z : C) [((const C).obj A).IsCoskeletal 0] :
    Subsingleton (Z ⟶ A) := by
  refine ⟨fun a₀ a₁ ↦ ?_⟩
  let L := (SimplexCategory.Truncated.inclusion 0).op
  let e : (const C).obj A ≅ cechNerveTerminalFrom A :=
    Functor.rightKanExtensionUniqueOfIso ((const C).obj A) (𝟙 (L ⋙ (const C).obj A))
      (truncationZeroConstIsoCech A) (cechNerveTerminalFrom A)
      (𝟙 (L ⋙ cechNerveTerminalFrom A))
  let b₀ : Z ⟶ (cechNerveTerminalFrom A) _⦋0⦌ := Pi.lift fun _ : Fin 1 ↦ a₀
  let b₁ : Z ⟶ (cechNerveTerminalFrom A) _⦋0⦌ := Pi.lift fun _ : Fin 1 ↦ a₁
  let s : Z ⟶ (cechNerveTerminalFrom A) _⦋1⦌ :=
    cechNerveTerminalFrom.lift A (Fin.cases b₀ fun _ ↦ b₁)
  have nat0 := e.inv.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
  have nat1 := e.inv.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
  dsimp at nat0 nat1
  rw [Category.comp_id] at nat0 nat1
  have hs0 : s ≫ (cechNerveTerminalFrom A).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = b₀ :=
    cechNerveTerminalFrom.lift_map_const A (Fin.cases b₀ fun _ ↦ b₁) 0
  have hs1 : s ≫ (cechNerveTerminalFrom A).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = b₁ :=
    cechNerveTerminalFrom.lift_map_const A (Fin.cases b₀ fun _ ↦ b₁) 1
  have hb : b₀ ≫ e.inv.app (op ⦋0⦌) = b₁ ≫ e.inv.app (op ⦋0⦌) := by
    rw [← hs0, Category.assoc, nat0, ← nat1, ← Category.assoc, hs1]
  have hb' : b₀ = b₁ := (cancel_mono (e.inv.app (op ⦋0⦌))).mp hb
  have hπ := congrArg (fun f : Z ⟶ ∏ᶜ (fun _ : Fin 1 ↦ A) ↦ f ≫ Pi.π _ 0) hb'
  simpa [b₀, b₁] using hπ

/-- If `cechNerveTerminalFrom U` is `0`-skeletal in a category with finite products, then `U` is
subterminal: every hom-set `Z ⟶ U` is a subsingleton. -/
theorem subsingleton_hom_of_isSkeletal_cechNerveTerminalFrom_zero (U Z : C)
    [(cechNerveTerminalFrom U).IsSkeletal 0] : Subsingleton (Z ⟶ U) := by
  refine ⟨fun a₀ a₁ ↦ ?_⟩
  let Y := cechNerveTerminalFrom U
  have hIso : IsIso (Y.σ₀Iter 1 (zero_add 1)) :=
    (isSkeletal_zero_iff_forall_isIso_σ₀Iter Y).mp inferInstance 1
  have hcomp (k : Fin 2) :
      Y.σ₀Iter 1 (zero_add 1) ≫ Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op = 𝟙 (Y _⦋0⦌) := by
    have h : SimplexCategory.const ⦋0⦌ ⦋1⦌ k ≫ SimplexCategory.σ₀Iter 1 (zero_add 1) = 𝟙 ⦋0⦌ :=
      Subsingleton.elim _ _
    dsimp [σ₀Iter]
    rw [← Y.map_comp, ← op_comp, h, op_id, Y.map_id]
  have hmap :
      Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
        Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op :=
    (cancel_epi (Y.σ₀Iter 1 (zero_add 1))).mp ((hcomp 0).trans (hcomp 1).symm)
  let b₀ : Z ⟶ Y _⦋0⦌ := Pi.lift fun _ : Fin 1 ↦ a₀
  let b₁ : Z ⟶ Y _⦋0⦌ := Pi.lift fun _ : Fin 1 ↦ a₁
  let s : Z ⟶ Y _⦋1⦌ := cechNerveTerminalFrom.lift U (Fin.cases b₀ fun _ ↦ b₁)
  have hb : b₀ = b₁ := by
    have h01 := congrArg (s ≫ ·) hmap
    dsimp only [s, Y] at h01
    rw [cechNerveTerminalFrom.lift_map_const, cechNerveTerminalFrom.lift_map_const] at h01
    exact h01
  have hπ := congrArg (fun f : Z ⟶ ∏ᶜ (fun _ : Fin 1 ↦ U) ↦ f ≫ Pi.π _ 0) hb
  simpa [b₀, b₁] using hπ

end CechNerve

section BoolWitnesses

/-- On the nontrivial carrier `Bool : Type 0`, the constant simplicial set
`(const (Type 0)).obj Bool` is `0`-skeletal and `1`-coskeletal. -/
theorem isSkeletal_zero_and_isCoskeletal_one_const_bool :
    ((const (Type 0)).obj Bool).IsSkeletal 0 ∧ ((const (Type 0)).obj Bool).IsCoskeletal 1 :=
  ⟨inferInstance, inferInstance⟩

/-- The constant simplicial set `(const (Type 0)).obj Bool` is not `0`-coskeletal: it is
`0`-skeletal and `1`-coskeletal, separating `0`-skeletality and `1`-coskeletality from
`0`-coskeletality on a nontrivial carrier. -/
theorem not_isCoskeletal_const_bool_zero : ¬ ((const (Type 0)).obj Bool).IsCoskeletal 0 := by
  intro h
  have hsub := @subsingleton_hom_of_isCoskeletal_const_zero (Type 0) _ _ Bool PUnit h
  have hft : (TypeCat.ofHom (fun _ : PUnit ↦ false) : PUnit ⟶ Bool) =
      TypeCat.ofHom (fun _ : PUnit ↦ true) :=
    hsub.elim _ _
  exact Bool.false_ne_true (congrArg (fun f : PUnit ⟶ Bool ↦ f PUnit.unit) hft)

/-- On the nontrivial carrier `Bool : Type 0`, the terminal Čech nerve `cechNerveTerminalFrom Bool`
is `0`-coskeletal. -/
theorem isCoskeletal_cechNerveTerminalFrom_bool_zero :
    (cechNerveTerminalFrom Bool).IsCoskeletal 0 :=
  inferInstance

/-- The terminal Čech nerve `cechNerveTerminalFrom Bool` is not `0`-skeletal, separating
`0`-coskeletality from `0`-skeletality on a nontrivial carrier. -/
theorem not_isSkeletal_cechNerveTerminalFrom_bool_zero :
    ¬ (cechNerveTerminalFrom Bool).IsSkeletal 0 := by
  intro h
  have hsub := @subsingleton_hom_of_isSkeletal_cechNerveTerminalFrom_zero (Type 0) _ _ Bool PUnit h
  have hft : (TypeCat.ofHom (fun _ : PUnit ↦ false) : PUnit ⟶ Bool) =
      TypeCat.ofHom (fun _ : PUnit ↦ true) :=
    hsub.elim _ _
  exact Bool.false_ne_true (congrArg (fun f : PUnit ⟶ Bool ↦ f PUnit.unit) hft)

end BoolWitnesses

end LowDimensionalRigidity

end CategoryTheory.SimplicialObject
