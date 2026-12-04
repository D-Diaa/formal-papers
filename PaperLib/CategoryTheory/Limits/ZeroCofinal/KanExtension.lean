module

public import PaperLib.CategoryTheory.Limits.ZeroCofinal.Basic
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Pointwise Kan Extensions and Colimit/Limit Restriction for Zero-Cofinal Functors

This module develops pointwise left and right Kan extension existence, initial/terminal/zero
evaluation outside the essential image, unit/counit evaluation isomorphisms, and colimit/limit
restriction isomorphisms along fully faithful zero-cofinal and zero-initial functors.

## Main declarations

- `CategoryTheory.Functor.hasPointwiseLeftKanExtensionAt_of_isZeroCofinal`,
  `CategoryTheory.Functor.hasPointwiseLeftKanExtension_of_isZeroCofinal`,
  `CategoryTheory.Functor.isInitialPointwiseLeftKanExtensionObj`,
  `CategoryTheory.Functor.isZero_pointwiseLeftKanExtension_obj_of_isZeroCofinal`,
  `CategoryTheory.Functor.pointwiseLeftKanExtensionObjIso`,
  `CategoryTheory.Functor.isPointwiseLeftKanExtensionOfIsZeroCofinal`,
  `CategoryTheory.Functor.isLeftKanExtension_of_isZeroCofinal`,
  `CategoryTheory.Functor.colimitPointwiseLeftKanExtensionIso`,
  `CategoryTheory.Functor.hasColimit_iff_of_isZeroCofinal`,
  `CategoryTheory.Functor.isIso_colimit_pre_of_isZeroCofinal`,
  `CategoryTheory.Functor.isIso_colimit_pre_of_isZeroCofinal_of_isZero`: pointwise left Kan
  extension and colimit restriction invariance along zero-cofinal functors.
- `CategoryTheory.Functor.hasPointwiseRightKanExtensionAt_of_isZeroInitial`,
  `CategoryTheory.Functor.hasPointwiseRightKanExtension_of_isZeroInitial`,
  `CategoryTheory.Functor.isTerminalPointwiseRightKanExtensionObj`,
  `CategoryTheory.Functor.isZero_pointwiseRightKanExtension_obj_of_isZeroInitial`,
  `CategoryTheory.Functor.pointwiseRightKanExtensionObjIso`,
  `CategoryTheory.Functor.isPointwiseRightKanExtensionOfIsZeroInitial`,
  `CategoryTheory.Functor.isRightKanExtension_of_isZeroInitial`,
  `CategoryTheory.Functor.limitPointwiseRightKanExtensionIso`,
  `CategoryTheory.Functor.hasLimit_iff_of_isZeroInitial`,
  `CategoryTheory.Functor.isIso_limit_pre_of_isZeroInitial`,
  `CategoryTheory.Functor.isIso_limit_pre_of_isZeroInitial_of_isZero`: pointwise right Kan
  extension and limit restriction invariance along zero-initial functors.
-/

@[expose] public section

section ZeroCofinalKanAndLimits

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor

variable {J : Type u₁} [Category.{v₁} J] {I : Type u₂} [Category.{v₂} I]
  {D : Type u₃} [Category.{v₃} D]

private noncomputable def emptyInitialCocone {K : Type*} [Category* K] [IsEmpty K] [HasInitial D]
    (F : K ⥤ D) : Cocone F where
  pt := ⊥_ D
  ι := { app := isEmptyElim, naturality := fun x ↦ isEmptyElim x }

private lemma hasColimit_of_isEmpty_of_hasInitial {K : Type*} [Category* K] [IsEmpty K]
    [HasInitial D] (F : K ⥤ D) : HasColimit F :=
  ⟨⟨emptyInitialCocone F,
    (isColimitEquivIsInitialOfIsEmpty D (emptyInitialCocone F)).symm initialIsInitial⟩⟩

private noncomputable def emptyTerminalCone {K : Type*} [Category* K] [IsEmpty K] [HasTerminal D]
    (F : K ⥤ D) : Cone F where
  pt := ⊤_ D
  π := { app := isEmptyElim, naturality := fun x ↦ isEmptyElim x }

private lemma hasLimit_of_isEmpty_of_hasTerminal {K : Type*} [Category* K] [IsEmpty K]
    [HasTerminal D] (F : K ⥤ D) : HasLimit F :=
  ⟨⟨emptyTerminalCone F,
    (isLimitEquivIsTerminalOfIsEmpty D (emptyTerminalCone F)).symm terminalIsTerminal⟩⟩

/-- For a fully faithful zero-cofinal functor $G : J \hookrightarrow I$ and a target category $D$
with an initial object, every diagram $F₀ : J \to D$ admits a pointwise left Kan extension at
every $i \in I$. -/
theorem hasPointwiseLeftKanExtensionAt_of_isZeroCofinal {G : J ⥤ I} [G.Full] [G.Faithful]
    (hG : G.IsZeroCofinal) [HasInitial D] (F₀ : J ⥤ D) (i : I) :
    G.HasPointwiseLeftKanExtensionAt F₀ i := by
  by_cases hi : G.essImage i
  · obtain ⟨j, ⟨e⟩⟩ := hi
    rw [← G.hasPointwiseLeftKanExtensionAt_iff_of_iso F₀ e]
    have : HasTerminal (CostructuredArrow G (G.obj j)) :=
      CostructuredArrow.mkIdTerminal.hasTerminal
    exact hasColimit_of_domain_hasTerminal
  · have : IsEmpty (CostructuredArrow G i) := hG i hi
    exact hasColimit_of_isEmpty_of_hasInitial (CostructuredArrow.proj G i ⋙ F₀)

/-- For a fully faithful zero-cofinal functor $G : J \hookrightarrow I$ and a target category $D$
with an initial object, every diagram $F₀ : J \to D$ admits a pointwise left Kan extension along
$G$. -/
theorem hasPointwiseLeftKanExtension_of_isZeroCofinal {G : J ⥤ I} [G.Full] [G.Faithful]
    (hG : G.IsZeroCofinal) [HasInitial D] (F₀ : J ⥤ D) :
    G.HasPointwiseLeftKanExtension F₀ :=
  fun i ↦ hasPointwiseLeftKanExtensionAt_of_isZeroCofinal hG F₀ i

/-- Evaluating the pointwise left Kan extension along a zero-cofinal functor $G$ at an object $i
\notin G.\mathrm{essImage}$ yields an initial object of $D$. -/
noncomputable def isInitialPointwiseLeftKanExtensionObj
    {G : J ⥤ I} (hG : G.IsZeroCofinal) (F₀ : J ⥤ D)
    [G.HasPointwiseLeftKanExtension F₀] {i : I} (hi : ¬ G.essImage i) :
    IsInitial ((G.pointwiseLeftKanExtension F₀).obj i) :=
  have : IsEmpty (CostructuredArrow G i) := hG i hi
  isColimitEquivIsInitialOfIsEmpty D (colimit.cocone (CostructuredArrow.proj G i ⋙ F₀))
    (colimit.isColimit (CostructuredArrow.proj G i ⋙ F₀))

/-- Untagged definitional unfolding of
`CategoryTheory.Functor.isInitialPointwiseLeftKanExtensionObj`. -/
lemma isInitialPointwiseLeftKanExtensionObj_def
    {G : J ⥤ I} (hG : G.IsZeroCofinal) (F₀ : J ⥤ D)
    [G.HasPointwiseLeftKanExtension F₀] {i : I} (hi : ¬ G.essImage i) :
    isInitialPointwiseLeftKanExtensionObj hG F₀ hi =
      (have : IsEmpty (CostructuredArrow G i) := hG i hi
       isColimitEquivIsInitialOfIsEmpty D (colimit.cocone (CostructuredArrow.proj G i ⋙ F₀))
         (colimit.isColimit (CostructuredArrow.proj G i ⋙ F₀))) := rfl

/-- When $D$ has a zero object, evaluating the pointwise left Kan extension along a zero-cofinal
functor $G$ at an object $i \notin G.\mathrm{essImage}$ yields a zero object of $D$. -/
theorem isZero_pointwiseLeftKanExtension_obj_of_isZeroCofinal
    {G : J ⥤ I} (hG : G.IsZeroCofinal) [HasZeroObject D] (F₀ : J ⥤ D)
    [G.HasPointwiseLeftKanExtension F₀] {i : I} (hi : ¬ G.essImage i) :
    IsZero ((G.pointwiseLeftKanExtension F₀).obj i) := by
  open ZeroObject in
  exact (isZero_zero D).of_iso
    (HasZeroObject.zeroIsoIsInitial (isInitialPointwiseLeftKanExtensionObj hG F₀ hi)).symm

/-- For a fully faithful functor $G : J \hookrightarrow I$, evaluating a pointwise left Kan
extension of $F₀$ along $G$ at $G(j)$ is canonically isomorphic to $F₀(j)$ via the Kan extension
unit. -/
noncomputable def pointwiseLeftKanExtensionObjIso
    (G : J ⥤ I) [G.Full] [G.Faithful] (F₀ : J ⥤ D) [G.HasPointwiseLeftKanExtension F₀]
    (j : J) : F₀.obj j ≅ (G.pointwiseLeftKanExtension F₀).obj (G.obj j) :=
  have : IsIso (G.pointwiseLeftKanExtensionUnit F₀) :=
    LeftExtension.IsPointwiseLeftKanExtension.isIso_hom
      (G.pointwiseLeftKanExtensionIsPointwiseLeftKanExtension F₀)
  (asIso (G.pointwiseLeftKanExtensionUnit F₀)).app j

/-- Untagged definitional unfolding of
`CategoryTheory.Functor.pointwiseLeftKanExtensionObjIso`. -/
lemma pointwiseLeftKanExtensionObjIso_def
    (G : J ⥤ I) [G.Full] [G.Faithful] (F₀ : J ⥤ D) [G.HasPointwiseLeftKanExtension F₀]
    (j : J) :
    G.pointwiseLeftKanExtensionObjIso F₀ j =
      (@asIso _ _ _ _ (G.pointwiseLeftKanExtensionUnit F₀)
        (LeftExtension.IsPointwiseLeftKanExtension.isIso_hom
          (G.pointwiseLeftKanExtensionIsPointwiseLeftKanExtension F₀))).app j := rfl

/-- The forward morphism of `CategoryTheory.Functor.pointwiseLeftKanExtensionObjIso` is the Kan
extension unit component at `j`. -/
@[simp, grind =]
lemma pointwiseLeftKanExtensionObjIso_hom
    (G : J ⥤ I) [G.Full] [G.Faithful] (F₀ : J ⥤ D) [G.HasPointwiseLeftKanExtension F₀]
    (j : J) :
    (G.pointwiseLeftKanExtensionObjIso F₀ j).hom =
      (G.pointwiseLeftKanExtensionUnit F₀).app j := rfl

/-- Composition of a cocone injection at `g : CostructuredArrow G (G.obj j)` with the inverse of
`CategoryTheory.Functor.pointwiseLeftKanExtensionObjIso` recovers `F₀.map (G.preimage g.hom)`. -/
@[simp, reassoc, grind =]
lemma ι_pointwiseLeftKanExtensionObjIso_inv
    (G : J ⥤ I) [G.Full] [G.Faithful] (F₀ : J ⥤ D) [G.HasPointwiseLeftKanExtension F₀]
    (j : J) (g : CostructuredArrow G (G.obj j)) :
    colimit.ι (CostructuredArrow.proj G (G.obj j) ⋙ F₀) g ≫
      (G.pointwiseLeftKanExtensionObjIso F₀ j).inv =
      F₀.map (G.preimage g.hom) := by
  refine (Iso.comp_inv_eq (G.pointwiseLeftKanExtensionObjIso F₀ j)).mpr ?_
  rw [pointwiseLeftKanExtensionObjIso_hom, pointwiseLeftKanExtensionUnit_app]
  let φ : g ⟶ CostructuredArrow.mk (𝟙 (G.obj j)) :=
    CostructuredArrow.homMk (G.preimage g.hom) (by simp)
  exact (colimit.w (CostructuredArrow.proj G (G.obj j) ⋙ F₀) φ).symm

/-- If $G : J \hookrightarrow I$ is fully faithful and zero-cofinal and $F : I \to D$ maps every
object outside $G.\mathrm{essImage}$ to an initial object of $D$, then $F$ is a pointwise left
Kan extension of $G \ggg F$ along $G$. -/
noncomputable def isPointwiseLeftKanExtensionOfIsZeroCofinal
    {G : J ⥤ I} [G.Full] [G.Faithful] (hG : G.IsZeroCofinal) (F : I ⥤ D)
    (hF : ∀ i : I, ¬ G.essImage i → Nonempty (IsInitial (F.obj i))) :
    (LeftExtension.mk F (𝟙 (G ⋙ F))).IsPointwiseLeftKanExtension := by
  intro i
  by_cases hi : G.essImage i
  · refine LeftExtension.isPointwiseLeftKanExtensionAtOfIso'
      (LeftExtension.mk F (𝟙 (G ⋙ F))) (Y := G.obj hi.witness) ?_ hi.getIso
    let t : IsTerminal (CostructuredArrow.mk (𝟙 (G.obj hi.witness))) :=
      CostructuredArrow.mkIdTerminal
    refine IsColimit.ofIsoColimit
      (colimitOfDiagramTerminal t (CostructuredArrow.proj G (G.obj hi.witness) ⋙ (G ⋙ F)))
      (Cocone.ext (Iso.refl _) fun g ↦ ?_)
    dsimp [coconeOfDiagramTerminal]
    rw [Category.comp_id, Category.id_comp]
    have hw := CostructuredArrow.w (t.from g)
    dsimp at hw
    rw [Category.comp_id] at hw
    rw [hw]
  · have : IsEmpty (CostructuredArrow G i) := hG i hi
    exact (isColimitEquivIsInitialOfIsEmpty D
      ((LeftExtension.mk F (𝟙 (G ⋙ F))).coconeAt i)).symm (hF i hi).some

/-- Factorization identity for descents out of
`CategoryTheory.Functor.isPointwiseLeftKanExtensionOfIsZeroCofinal`. -/
@[reassoc (attr := simp), grind =]
lemma isPointwiseLeftKanExtensionOfIsZeroCofinal_fac
    {G : J ⥤ I} [G.Full] [G.Faithful] (hG : G.IsZeroCofinal) (F : I ⥤ D)
    (hF : ∀ i : I, ¬ G.essImage i → Nonempty (IsInitial (F.obj i)))
    (i : I) (s : Cocone (CostructuredArrow.proj G i ⋙ (G ⋙ F)))
    (g : CostructuredArrow G i) :
    F.map g.hom ≫ (isPointwiseLeftKanExtensionOfIsZeroCofinal hG F hF i).desc s =
      s.ι.app g := by
  simpa using (isPointwiseLeftKanExtensionOfIsZeroCofinal hG F hF i).fac s g

/-- If $G : J \hookrightarrow I$ is fully faithful and zero-cofinal and $F : I \to D$ maps every
object outside $G.\mathrm{essImage}$ to an initial object of $D$, then $F$ satisfies
`CategoryTheory.Functor.IsLeftKanExtension` for the identity unit on $G \ggg F$. -/
theorem isLeftKanExtension_of_isZeroCofinal
    {G : J ⥤ I} [G.Full] [G.Faithful] (hG : G.IsZeroCofinal) (F : I ⥤ D)
    (hF : ∀ i : I, ¬ G.essImage i → Nonempty (IsInitial (F.obj i))) :
    F.IsLeftKanExtension (𝟙 (G ⋙ F)) :=
  (isPointwiseLeftKanExtensionOfIsZeroCofinal hG F hF).isLeftKanExtension

/-- Colimit invariance for a pointwise left Kan extension along a functor $G$: the colimit of the
extended diagram over $I$ is canonically isomorphic to the colimit of $F₀$ over $J$. -/
noncomputable def colimitPointwiseLeftKanExtensionIso
    (G : J ⥤ I) (F₀ : J ⥤ D) [G.HasPointwiseLeftKanExtension F₀]
    [HasColimit F₀] [HasColimit (G.pointwiseLeftKanExtension F₀)] :
    colimit (G.pointwiseLeftKanExtension F₀) ≅ colimit F₀ :=
  (G.pointwiseLeftKanExtension F₀).colimitIsoOfIsLeftKanExtension
    (G.pointwiseLeftKanExtensionUnit F₀)

/-- Untagged definitional unfolding of
`CategoryTheory.Functor.colimitPointwiseLeftKanExtensionIso`. -/
lemma colimitPointwiseLeftKanExtensionIso_def
    (G : J ⥤ I) (F₀ : J ⥤ D) [G.HasPointwiseLeftKanExtension F₀]
    [HasColimit F₀] [HasColimit (G.pointwiseLeftKanExtension F₀)] :
    G.colimitPointwiseLeftKanExtensionIso F₀ =
      (G.pointwiseLeftKanExtension F₀).colimitIsoOfIsLeftKanExtension
        (G.pointwiseLeftKanExtensionUnit F₀) := rfl

/-- Compatibility of the forward morphism of
`CategoryTheory.Functor.colimitPointwiseLeftKanExtensionIso` with colimit cocone injections. -/
@[reassoc (attr := simp), grind =]
lemma unit_ι_colimitPointwiseLeftKanExtensionIso_hom
    (G : J ⥤ I) (F₀ : J ⥤ D) [G.HasPointwiseLeftKanExtension F₀]
    [HasColimit F₀] [HasColimit (G.pointwiseLeftKanExtension F₀)] (j : J) :
    colimit.ι (CostructuredArrow.proj G (G.obj j) ⋙ F₀) (CostructuredArrow.mk (𝟙 (G.obj j))) ≫
      colimit.ι (G.pointwiseLeftKanExtension F₀) (G.obj j) ≫
      (G.colimitPointwiseLeftKanExtensionIso F₀).hom = colimit.ι F₀ j := by
  rw [colimitPointwiseLeftKanExtensionIso_def, ← pointwiseLeftKanExtensionUnit_app]
  exact (G.pointwiseLeftKanExtension F₀).ι_colimitIsoOfIsLeftKanExtension_hom
    (G.pointwiseLeftKanExtensionUnit F₀) j

/-- Compatibility of the inverse morphism of
`CategoryTheory.Functor.colimitPointwiseLeftKanExtensionIso` with colimit cocone injections. -/
@[reassoc (attr := simp), grind =]
lemma ι_colimitPointwiseLeftKanExtensionIso_inv
    (G : J ⥤ I) (F₀ : J ⥤ D) [G.HasPointwiseLeftKanExtension F₀]
    [HasColimit F₀] [HasColimit (G.pointwiseLeftKanExtension F₀)] (j : J) :
    colimit.ι F₀ j ≫ (G.colimitPointwiseLeftKanExtensionIso F₀).inv =
      colimit.ι (CostructuredArrow.proj G (G.obj j) ⋙ F₀) (CostructuredArrow.mk (𝟙 (G.obj j))) ≫
        colimit.ι (G.pointwiseLeftKanExtension F₀) (G.obj j) := by
  rw [colimitPointwiseLeftKanExtensionIso_def, ← pointwiseLeftKanExtensionUnit_app]
  exact (G.pointwiseLeftKanExtension F₀).ι_colimitIsoOfIsLeftKanExtension_inv
    (G.pointwiseLeftKanExtensionUnit F₀) j

/-- If $G : J \hookrightarrow I$ is fully faithful and zero-cofinal and $F : I \to D$ sends every
object outside $G.\mathrm{essImage}$ to an initial object, then $F$ has a colimit if and only if
$G \ggg F$ has a colimit. -/
theorem hasColimit_iff_of_isZeroCofinal
    {G : J ⥤ I} [G.Full] [G.Faithful] (hG : G.IsZeroCofinal) (F : I ⥤ D)
    (hF : ∀ i : I, ¬ G.essImage i → Nonempty (IsInitial (F.obj i))) :
    HasColimit F ↔ HasColimit (G ⋙ F) := by
  have : F.IsLeftKanExtension (𝟙 (G ⋙ F)) := isLeftKanExtension_of_isZeroCofinal hG F hF
  refine ⟨fun ⟨⟨c, hc⟩⟩ ↦ ?_, fun ⟨⟨c, hc⟩⟩ ↦
    ⟨⟨F.coconeOfIsLeftKanExtension (𝟙 (G ⋙ F)) c,
      F.isColimitCoconeOfIsLeftKanExtension (𝟙 (G ⋙ F)) hc⟩⟩⟩
  refine ⟨⟨Cocone.mk c.pt (whiskerLeft G c.ι),
    { desc := fun s ↦ hc.desc (F.coconeOfIsLeftKanExtension (𝟙 (G ⋙ F)) s)
      fac := fun s j ↦ ?_
      uniq := fun s m hm ↦ hc.hom_ext fun i ↦ ?_ }⟩⟩
  · change c.ι.app (G.obj j) ≫ hc.desc (F.coconeOfIsLeftKanExtension (𝟙 (G ⋙ F)) s) = s.ι.app j
    rw [hc.fac (F.coconeOfIsLeftKanExtension (𝟙 (G ⋙ F)) s) (G.obj j)]
    simpa [coconeOfIsLeftKanExtension] using
      F.descOfIsLeftKanExtension_fac_app (𝟙 (G ⋙ F)) ((const I).obj s.pt) s.ι j
  · by_cases hi : G.essImage i
    · obtain ⟨j, ⟨e⟩⟩ := hi
      let s' : Cocone F := F.coconeOfIsLeftKanExtension (𝟙 (G ⋙ F)) s
      change c.ι.app i ≫ m = c.ι.app i ≫ hc.desc s'
      rw [← Cocone.w c e.inv, Category.assoc, Category.assoc]
      congr 1
      have hmj : c.ι.app (G.obj j) ≫ m = s.ι.app j := hm j
      rw [hmj, hc.fac s' (G.obj j)]
      symm
      simpa [s', coconeOfIsLeftKanExtension] using
        F.descOfIsLeftKanExtension_fac_app (𝟙 (G ⋙ F)) ((const I).obj s.pt) s.ι j
    · exact (hF i hi).some.hom_ext _ _

/-- If $G : J \hookrightarrow I$ is fully faithful and zero-cofinal and $F : I \to D$ sends every
object outside $G.\mathrm{essImage}$ to an initial object, then the canonical comparison
morphism `CategoryTheory.Limits.colimit.pre` is an isomorphism. -/
theorem isIso_colimit_pre_of_isZeroCofinal
    {G : J ⥤ I} [G.Full] [G.Faithful] (hG : G.IsZeroCofinal) (F : I ⥤ D)
    (hF : ∀ i : I, ¬ G.essImage i → Nonempty (IsInitial (F.obj i)))
    [HasColimit F] [HasColimit (G ⋙ F)] :
    IsIso (colimit.pre F G) := by
  have : F.IsLeftKanExtension (𝟙 (G ⋙ F)) := isLeftKanExtension_of_isZeroCofinal hG F hF
  let e : colimit F ≅ colimit (G ⋙ F) := F.colimitIsoOfIsLeftKanExtension (𝟙 (G ⋙ F))
  have hpre : colimit.pre F G = e.inv := by
    apply colimit.hom_ext; intro j
    rw [colimit.ι_pre]
    have hι := Functor.ι_colimitIsoOfIsLeftKanExtension_inv F (𝟙 (G ⋙ F)) j
    dsimp at hι; rw [Category.id_comp] at hι; exact hι.symm
  rw [hpre]; infer_instance

/-- If $G : J \hookrightarrow I$ is fully faithful and zero-cofinal and $F : I \to D$ maps every
object outside $G.\mathrm{essImage}$ to a zero object of $D$, then
`CategoryTheory.Limits.colimit.pre` is an isomorphism. -/
theorem isIso_colimit_pre_of_isZeroCofinal_of_isZero
    {G : J ⥤ I} [G.Full] [G.Faithful] (hG : G.IsZeroCofinal) (F : I ⥤ D)
    (hF : ∀ i : I, ¬ G.essImage i → IsZero (F.obj i))
    [HasColimit F] [HasColimit (G ⋙ F)] :
    IsIso (colimit.pre F G) :=
  isIso_colimit_pre_of_isZeroCofinal hG F (fun i hi ↦ ⟨(hF i hi).isInitial⟩)

/-- For a fully faithful zero-initial functor $G : J \hookrightarrow I$ and a target category $D$
with a terminal object, every diagram $F₀ : J \to D$ admits a pointwise right Kan extension at
every $i \in I$. -/
theorem hasPointwiseRightKanExtensionAt_of_isZeroInitial {G : J ⥤ I} [G.Full] [G.Faithful]
    (hG : G.IsZeroInitial) [HasTerminal D] (F₀ : J ⥤ D) (i : I) :
    G.HasPointwiseRightKanExtensionAt F₀ i := by
  by_cases hi : G.essImage i
  · obtain ⟨j, ⟨e⟩⟩ := hi
    rw [← G.hasPointwiseRightKanExtensionAt_iff_of_iso F₀ e]
    have : HasInitial (StructuredArrow (G.obj j) G) :=
      StructuredArrow.mkIdInitial.hasInitial
    exact hasLimit_of_domain_hasInitial
  · have : IsEmpty (StructuredArrow i G) := hG i hi
    exact hasLimit_of_isEmpty_of_hasTerminal (StructuredArrow.proj i G ⋙ F₀)

/-- For a fully faithful zero-initial functor $G : J \hookrightarrow I$ and a target category $D$
with a terminal object, every diagram $F₀ : J \to D$ admits a pointwise right Kan extension
along $G$. -/
theorem hasPointwiseRightKanExtension_of_isZeroInitial {G : J ⥤ I} [G.Full] [G.Faithful]
    (hG : G.IsZeroInitial) [HasTerminal D] (F₀ : J ⥤ D) :
    G.HasPointwiseRightKanExtension F₀ :=
  fun i ↦ hasPointwiseRightKanExtensionAt_of_isZeroInitial hG F₀ i

/-- Evaluating the pointwise right Kan extension along a zero-initial functor $G$ at an object $i
\notin G.\mathrm{essImage}$ yields a terminal object of $D$. -/
noncomputable def isTerminalPointwiseRightKanExtensionObj
    {G : J ⥤ I} (hG : G.IsZeroInitial) (F₀ : J ⥤ D)
    [G.HasPointwiseRightKanExtension F₀] {i : I} (hi : ¬ G.essImage i) :
    IsTerminal ((G.pointwiseRightKanExtension F₀).obj i) :=
  have : IsEmpty (StructuredArrow i G) := hG i hi
  isLimitEquivIsTerminalOfIsEmpty D (limit.cone (StructuredArrow.proj i G ⋙ F₀))
    (limit.isLimit (StructuredArrow.proj i G ⋙ F₀))

/-- Untagged definitional unfolding of
`CategoryTheory.Functor.isTerminalPointwiseRightKanExtensionObj`. -/
lemma isTerminalPointwiseRightKanExtensionObj_def
    {G : J ⥤ I} (hG : G.IsZeroInitial) (F₀ : J ⥤ D)
    [G.HasPointwiseRightKanExtension F₀] {i : I} (hi : ¬ G.essImage i) :
    isTerminalPointwiseRightKanExtensionObj hG F₀ hi =
      (have : IsEmpty (StructuredArrow i G) := hG i hi
       isLimitEquivIsTerminalOfIsEmpty D (limit.cone (StructuredArrow.proj i G ⋙ F₀))
         (limit.isLimit (StructuredArrow.proj i G ⋙ F₀))) := rfl

/-- When $D$ has a zero object, evaluating the pointwise right Kan extension along a zero-initial
functor $G$ at an object $i \notin G.\mathrm{essImage}$ yields a zero object of $D$. -/
theorem isZero_pointwiseRightKanExtension_obj_of_isZeroInitial
    {G : J ⥤ I} (hG : G.IsZeroInitial) [HasZeroObject D] (F₀ : J ⥤ D)
    [G.HasPointwiseRightKanExtension F₀] {i : I} (hi : ¬ G.essImage i) :
    IsZero ((G.pointwiseRightKanExtension F₀).obj i) := by
  open ZeroObject in
  exact (isZero_zero D).of_iso
    (HasZeroObject.zeroIsoIsTerminal (isTerminalPointwiseRightKanExtensionObj hG F₀ hi)).symm

/-- For a fully faithful functor $G : J \hookrightarrow I$, evaluating a pointwise right Kan
extension of $F₀$ along $G$ at $G(j)$ is canonically isomorphic to $F₀(j)$ via the Kan extension
counit. -/
noncomputable def pointwiseRightKanExtensionObjIso
    (G : J ⥤ I) [G.Full] [G.Faithful] (F₀ : J ⥤ D) [G.HasPointwiseRightKanExtension F₀]
    (j : J) : (G.pointwiseRightKanExtension F₀).obj (G.obj j) ≅ F₀.obj j :=
  have : IsIso (G.pointwiseRightKanExtensionCounit F₀) :=
    RightExtension.IsPointwiseRightKanExtension.isIso_hom
      (G.pointwiseRightKanExtensionIsPointwiseRightKanExtension F₀)
  (asIso (G.pointwiseRightKanExtensionCounit F₀)).app j

/-- Untagged definitional unfolding of
`CategoryTheory.Functor.pointwiseRightKanExtensionObjIso`. -/
lemma pointwiseRightKanExtensionObjIso_def
    (G : J ⥤ I) [G.Full] [G.Faithful] (F₀ : J ⥤ D) [G.HasPointwiseRightKanExtension F₀]
    (j : J) :
    G.pointwiseRightKanExtensionObjIso F₀ j =
      (@asIso _ _ _ _ (G.pointwiseRightKanExtensionCounit F₀)
        (RightExtension.IsPointwiseRightKanExtension.isIso_hom
          (G.pointwiseRightKanExtensionIsPointwiseRightKanExtension F₀))).app j := rfl

/-- The forward morphism of `CategoryTheory.Functor.pointwiseRightKanExtensionObjIso` is the Kan
extension counit component at `j`. -/
@[simp, grind =]
lemma pointwiseRightKanExtensionObjIso_hom
    (G : J ⥤ I) [G.Full] [G.Faithful] (F₀ : J ⥤ D) [G.HasPointwiseRightKanExtension F₀]
    (j : J) :
    (G.pointwiseRightKanExtensionObjIso F₀ j).hom =
      (G.pointwiseRightKanExtensionCounit F₀).app j := rfl

/-- Composition of the inverse of `CategoryTheory.Functor.pointwiseRightKanExtensionObjIso` with
a cone projection at `g : StructuredArrow (G.obj j) G` recovers `F₀.map (G.preimage g.hom)`. -/
@[simp, reassoc, grind =]
lemma pointwiseRightKanExtensionObjIso_inv_π
    (G : J ⥤ I) [G.Full] [G.Faithful] (F₀ : J ⥤ D) [G.HasPointwiseRightKanExtension F₀]
    (j : J) (g : StructuredArrow (G.obj j) G) :
    (G.pointwiseRightKanExtensionObjIso F₀ j).inv ≫
      limit.π (StructuredArrow.proj (G.obj j) G ⋙ F₀) g =
      F₀.map (G.preimage g.hom) := by
  refine (Iso.inv_comp_eq (G.pointwiseRightKanExtensionObjIso F₀ j)).mpr ?_
  rw [pointwiseRightKanExtensionObjIso_hom, pointwiseRightKanExtensionCounit_app]
  let φ : StructuredArrow.mk (𝟙 (G.obj j)) ⟶ g :=
    StructuredArrow.homMk (G.preimage g.hom) (by simp)
  exact (limit.w (StructuredArrow.proj (G.obj j) G ⋙ F₀) φ).symm

/-- If $G : J \hookrightarrow I$ is fully faithful and zero-initial and $F : I \to D$ maps every
object outside $G.\mathrm{essImage}$ to a terminal object of $D$, then $F$ is a pointwise right
Kan extension of $G \ggg F$ along $G$. -/
noncomputable def isPointwiseRightKanExtensionOfIsZeroInitial
    {G : J ⥤ I} [G.Full] [G.Faithful] (hG : G.IsZeroInitial) (F : I ⥤ D)
    (hF : ∀ i : I, ¬ G.essImage i → Nonempty (IsTerminal (F.obj i))) :
    (RightExtension.mk F (𝟙 (G ⋙ F))).IsPointwiseRightKanExtension := by
  intro i
  by_cases hi : G.essImage i
  · refine RightExtension.isPointwiseRightKanExtensionAtOfIso'
      (RightExtension.mk F (𝟙 (G ⋙ F))) (Y := G.obj hi.witness) ?_ hi.getIso
    let t : IsInitial (StructuredArrow.mk (𝟙 (G.obj hi.witness))) :=
      StructuredArrow.mkIdInitial
    refine IsLimit.ofIsoLimit
      (limitOfDiagramInitial t (StructuredArrow.proj (G.obj hi.witness) G ⋙ (G ⋙ F)))
      (Cone.ext (Iso.refl _) fun g ↦ ?_)
    dsimp [coneOfDiagramInitial]
    rw [Category.id_comp, Category.comp_id]
    have hw := StructuredArrow.w (t.to g)
    dsimp at hw
    rw [Category.id_comp] at hw
    rw [hw]
  · have : IsEmpty (StructuredArrow i G) := hG i hi
    exact (isLimitEquivIsTerminalOfIsEmpty D
      ((RightExtension.mk F (𝟙 (G ⋙ F))).coneAt i)).symm (hF i hi).some

/-- Factorization identity for lifts into
`CategoryTheory.Functor.isPointwiseRightKanExtensionOfIsZeroInitial`. -/
@[reassoc (attr := simp), grind =]
lemma isPointwiseRightKanExtensionOfIsZeroInitial_fac
    {G : J ⥤ I} [G.Full] [G.Faithful] (hG : G.IsZeroInitial) (F : I ⥤ D)
    (hF : ∀ i : I, ¬ G.essImage i → Nonempty (IsTerminal (F.obj i)))
    (i : I) (s : Cone (StructuredArrow.proj i G ⋙ (G ⋙ F)))
    (g : StructuredArrow i G) :
    (isPointwiseRightKanExtensionOfIsZeroInitial hG F hF i).lift s ≫ F.map g.hom =
      s.π.app g := by
  simpa using (isPointwiseRightKanExtensionOfIsZeroInitial hG F hF i).fac s g

/-- If $G : J \hookrightarrow I$ is fully faithful and zero-initial and $F : I \to D$ maps every
object outside $G.\mathrm{essImage}$ to a terminal object of $D$, then $F$ satisfies
`CategoryTheory.Functor.IsRightKanExtension` for the identity counit on $G \ggg F$. -/
theorem isRightKanExtension_of_isZeroInitial
    {G : J ⥤ I} [G.Full] [G.Faithful] (hG : G.IsZeroInitial) (F : I ⥤ D)
    (hF : ∀ i : I, ¬ G.essImage i → Nonempty (IsTerminal (F.obj i))) :
    F.IsRightKanExtension (𝟙 (G ⋙ F)) :=
  (isPointwiseRightKanExtensionOfIsZeroInitial hG F hF).isRightKanExtension

/-- Limit invariance for a pointwise right Kan extension along a functor $G$: the limit of the
extended diagram over $I$ is canonically isomorphic to the limit of $F₀$ over $J$. -/
noncomputable def limitPointwiseRightKanExtensionIso
    (G : J ⥤ I) (F₀ : J ⥤ D) [G.HasPointwiseRightKanExtension F₀]
    [HasLimit F₀] [HasLimit (G.pointwiseRightKanExtension F₀)] :
    limit (G.pointwiseRightKanExtension F₀) ≅ limit F₀ :=
  (G.pointwiseRightKanExtension F₀).limitIsoOfIsRightKanExtension
    (G.pointwiseRightKanExtensionCounit F₀)

/-- Untagged definitional unfolding of
`CategoryTheory.Functor.limitPointwiseRightKanExtensionIso`. -/
lemma limitPointwiseRightKanExtensionIso_def
    (G : J ⥤ I) (F₀ : J ⥤ D) [G.HasPointwiseRightKanExtension F₀]
    [HasLimit F₀] [HasLimit (G.pointwiseRightKanExtension F₀)] :
    G.limitPointwiseRightKanExtensionIso F₀ =
      (G.pointwiseRightKanExtension F₀).limitIsoOfIsRightKanExtension
        (G.pointwiseRightKanExtensionCounit F₀) := rfl

/-- Compatibility of the inverse morphism of
`CategoryTheory.Functor.limitPointwiseRightKanExtensionIso` with limit cone projections. -/
@[reassoc (attr := simp), grind =]
lemma limitPointwiseRightKanExtensionIso_inv_π_counit
    (G : J ⥤ I) (F₀ : J ⥤ D) [G.HasPointwiseRightKanExtension F₀]
    [HasLimit F₀] [HasLimit (G.pointwiseRightKanExtension F₀)] (j : J) :
    (G.limitPointwiseRightKanExtensionIso F₀).inv ≫
      limit.π (G.pointwiseRightKanExtension F₀) (G.obj j) ≫
      limit.π (StructuredArrow.proj (G.obj j) G ⋙ F₀) (StructuredArrow.mk (𝟙 (G.obj j))) =
      limit.π F₀ j := by
  rw [limitPointwiseRightKanExtensionIso_def, ← pointwiseRightKanExtensionCounit_app]
  exact (G.pointwiseRightKanExtension F₀).limitIsoOfIsRightKanExtension_inv_π
    (G.pointwiseRightKanExtensionCounit F₀) j

/-- Compatibility of the forward morphism of
`CategoryTheory.Functor.limitPointwiseRightKanExtensionIso` with limit cone projections. -/
@[reassoc (attr := simp), grind =]
lemma limitPointwiseRightKanExtensionIso_hom_π
    (G : J ⥤ I) (F₀ : J ⥤ D) [G.HasPointwiseRightKanExtension F₀]
    [HasLimit F₀] [HasLimit (G.pointwiseRightKanExtension F₀)] (j : J) :
    (G.limitPointwiseRightKanExtensionIso F₀).hom ≫ limit.π F₀ j =
      limit.π (G.pointwiseRightKanExtension F₀) (G.obj j) ≫
        limit.π (StructuredArrow.proj (G.obj j) G ⋙ F₀) (StructuredArrow.mk (𝟙 (G.obj j))) := by
  rw [limitPointwiseRightKanExtensionIso_def, ← pointwiseRightKanExtensionCounit_app]
  exact (G.pointwiseRightKanExtension F₀).limitIsoOfIsRightKanExtension_hom_π
    (G.pointwiseRightKanExtensionCounit F₀) j

/-- If $G : J \hookrightarrow I$ is fully faithful and zero-initial and $F : I \to D$ sends every
object outside $G.\mathrm{essImage}$ to a terminal object, then $F$ has a limit if and only if
$G \ggg F$ has a limit. -/
theorem hasLimit_iff_of_isZeroInitial
    {G : J ⥤ I} [G.Full] [G.Faithful] (hG : G.IsZeroInitial) (F : I ⥤ D)
    (hF : ∀ i : I, ¬ G.essImage i → Nonempty (IsTerminal (F.obj i))) :
    HasLimit F ↔ HasLimit (G ⋙ F) := by
  have : F.IsRightKanExtension (𝟙 (G ⋙ F)) := isRightKanExtension_of_isZeroInitial hG F hF
  refine ⟨fun ⟨⟨c, hc⟩⟩ ↦ ?_, fun ⟨⟨c, hc⟩⟩ ↦
    ⟨⟨F.coneOfIsRightKanExtension (𝟙 (G ⋙ F)) c,
      F.isLimitConeOfIsRightKanExtension (𝟙 (G ⋙ F)) hc⟩⟩⟩
  refine ⟨⟨Cone.mk c.pt (whiskerLeft G c.π),
    { lift := fun s ↦ hc.lift (F.coneOfIsRightKanExtension (𝟙 (G ⋙ F)) s)
      fac := fun s j ↦ ?_
      uniq := fun s m hm ↦ hc.hom_ext fun i ↦ ?_ }⟩⟩
  · change hc.lift (F.coneOfIsRightKanExtension (𝟙 (G ⋙ F)) s) ≫ c.π.app (G.obj j) = s.π.app j
    rw [hc.fac (F.coneOfIsRightKanExtension (𝟙 (G ⋙ F)) s) (G.obj j)]
    simpa [coneOfIsRightKanExtension] using
      F.liftOfIsRightKanExtension_fac_app (𝟙 (G ⋙ F)) ((const I).obj s.pt) s.π j
  · by_cases hi : G.essImage i
    · obtain ⟨j, ⟨e⟩⟩ := hi
      let s' : Cone F := F.coneOfIsRightKanExtension (𝟙 (G ⋙ F)) s
      change m ≫ c.π.app i = hc.lift s' ≫ c.π.app i
      rw [← Cone.w c e.hom, ← Category.assoc, ← Category.assoc]
      congr 1
      have hmj : m ≫ c.π.app (G.obj j) = s.π.app j := hm j
      rw [hmj, hc.fac s' (G.obj j)]
      symm
      simpa [s', coneOfIsRightKanExtension] using
        F.liftOfIsRightKanExtension_fac_app (𝟙 (G ⋙ F)) ((const I).obj s.pt) s.π j
    · exact (hF i hi).some.hom_ext _ _

/-- If $G : J \hookrightarrow I$ is fully faithful and zero-initial and $F : I \to D$ sends every
object outside $G.\mathrm{essImage}$ to a terminal object, then the canonical comparison
morphism `CategoryTheory.Limits.limit.pre` is an isomorphism. -/
theorem isIso_limit_pre_of_isZeroInitial
    {G : J ⥤ I} [G.Full] [G.Faithful] (hG : G.IsZeroInitial) (F : I ⥤ D)
    (hF : ∀ i : I, ¬ G.essImage i → Nonempty (IsTerminal (F.obj i)))
    [HasLimit F] [HasLimit (G ⋙ F)] :
    IsIso (limit.pre F G) := by
  have : F.IsRightKanExtension (𝟙 (G ⋙ F)) := isRightKanExtension_of_isZeroInitial hG F hF
  let e : limit F ≅ limit (G ⋙ F) := F.limitIsoOfIsRightKanExtension (𝟙 (G ⋙ F))
  have hpre : limit.pre F G = e.hom := by
    apply limit.hom_ext; intro j
    rw [limit.pre_π]
    have hπ := Functor.limitIsoOfIsRightKanExtension_hom_π F (𝟙 (G ⋙ F)) j
    dsimp at hπ; rw [Category.comp_id] at hπ; exact hπ.symm
  rw [hpre]; infer_instance

/-- If $G : J \hookrightarrow I$ is fully faithful and zero-initial and $F : I \to D$ maps every
object outside $G.\mathrm{essImage}$ to a zero object of $D$, then
`CategoryTheory.Limits.limit.pre` is an isomorphism. -/
theorem isIso_limit_pre_of_isZeroInitial_of_isZero
    {G : J ⥤ I} [G.Full] [G.Faithful] (hG : G.IsZeroInitial) (F : I ⥤ D)
    (hF : ∀ i : I, ¬ G.essImage i → IsZero (F.obj i))
    [HasLimit F] [HasLimit (G ⋙ F)] :
    IsIso (limit.pre F G) :=
  isIso_limit_pre_of_isZeroInitial hG F (fun i hi ↦ ⟨(hF i hi).isTerminal⟩)

end CategoryTheory.Functor

end ZeroCofinalKanAndLimits
