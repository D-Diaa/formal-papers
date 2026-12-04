module

public import PaperLib.AlgebraicTopology.ModelCategory.Basic.Constructions
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.CategoryTheory.Adjunction.Opposites

import PaperLib.AlgebraicTopology.ModelCategory.Basic.Saturation

/-!
# Left and Right Quillen Functors and Quillen Adjunctions

This module develops left and right Quillen functors (`Functor.IsLeftQuillen`,
`Functor.IsRightQuillen`), opposite cofibrancy/fibrancy duality, Quillen adjunctions
(`Adjunction.IsQuillen`), their four-way lifting characterization (`Adjunction.isQuillen_tfae`),
Ken Brown weak-equivalence preservation, permanence under composition and opposites, and the
canonical slice/coslice Quillen adjunctions (`Over.instIsQuillenMapPullbackAdj`,
`Under.instIsQuillenMapPushoutAdj`).

## Main declarations

- `HomotopicalAlgebra.isCofibrant_op_iff`, `HomotopicalAlgebra.isFibrant_op_iff`.
- `CategoryTheory.Functor.IsLeftQuillen`, `CategoryTheory.Functor.IsRightQuillen`,
  `CategoryTheory.Adjunction.IsQuillen`, `CategoryTheory.Adjunction.isQuillen_tfae`.
- `CategoryTheory.Adjunction.isCofibrant_leftAdjoint_obj`,
  `CategoryTheory.Adjunction.isFibrant_rightAdjoint_obj`,
  `CategoryTheory.Adjunction.leftAdjoint_map_weakEquivalence`,
  `CategoryTheory.Adjunction.rightAdjoint_map_weakEquivalence`,
  `CategoryTheory.Over.instIsQuillenMapPullbackAdj`,
  `CategoryTheory.Under.instIsQuillenMapPushoutAdj`.
-/

@[expose] public section

universe v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

/-! ### Part 1: Opposite Cofibrancy/Fibrancy and Left/Right Quillen Functors -/

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C]

/-- An object `X` of `Cᵒᵖ` is cofibrant if and only if `X.unop` is fibrant in `C`. -/
@[simp, grind =]
theorem isCofibrant_op_iff [CategoryWithFibrations C] [(fibrations C).RespectsIso]
    [HasTerminal C] (X : Cᵒᵖ) : IsCofibrant X ↔ IsFibrant X.unop := by
  have : (cofibrations Cᵒᵖ).RespectsIso := by rw [cofibrations_op]; infer_instance
  rw [isCofibrant_iff_of_isInitial (terminal.from X.unop).op
    (IsInitial.ofUniqueHom (fun Y ↦ (terminal.from Y.unop).op)
      (fun _ _ ↦ Quiver.Hom.unop_inj (terminal.hom_ext _ _))), cofibration_op_iff, isFibrant_iff]

/-- An object `X` of `Cᵒᵖ` is fibrant if and only if `X.unop` is cofibrant in `C`. -/
@[simp, grind =]
theorem isFibrant_op_iff [CategoryWithCofibrations C] [(cofibrations C).RespectsIso]
    [HasInitial C] (X : Cᵒᵖ) : IsFibrant X ↔ IsCofibrant X.unop := by
  have : (fibrations Cᵒᵖ).RespectsIso := by rw [fibrations_op]; infer_instance
  rw [isFibrant_iff_of_isTerminal (initial.to X.unop).op
    (IsTerminal.ofUniqueHom (fun Y ↦ (initial.to Y.unop).op)
      (fun _ _ ↦ Quiver.Hom.unop_inj (initial.hom_ext _ _))), fibration_op_iff, isCofibrant_iff]

end HomotopicalAlgebra

namespace CategoryTheory.Functor

section IsLeftQuillen

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable [CategoryWithCofibrations C] [CategoryWithWeakEquivalences C]
variable [CategoryWithCofibrations D] [CategoryWithWeakEquivalences D]

/-- A functor `F : C ⥤ D` is *left Quillen* if it preserves cofibrations and trivial
cofibrations. -/
class IsLeftQuillen (F : C ⥤ D) : Prop where
  /-- A left Quillen functor sends cofibrations in `C` to cofibrations in `D`. -/
  map_cofibration : ∀ {X Y : C} (f : X ⟶ Y) [Cofibration f], Cofibration (F.map f) := by
    intros; infer_instance
  /-- A left Quillen functor sends trivial cofibrations in `C` to weak equivalences in `D`. -/
  map_weakEquivalence_of_cofibration :
    ∀ {X Y : C} (f : X ⟶ Y) [Cofibration f] [WeakEquivalence f], WeakEquivalence (F.map f) := by
    intros; infer_instance

/-- Propositional equality unfolding `F.IsLeftQuillen`. -/
theorem isLeftQuillen_def (F : C ⥤ D) :
    F.IsLeftQuillen =
      ((∀ ⦃X Y : C⦄ (f : X ⟶ Y), Cofibration f → Cofibration (F.map f)) ∧
        ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Cofibration f → WeakEquivalence f → WeakEquivalence (F.map f)) :=
  propext
    ⟨fun h ↦ ⟨fun _ _ f hf ↦ @IsLeftQuillen.map_cofibration _ _ _ _ _ _ _ _ F h _ _ f hf,
        fun _ _ f hc hw ↦
          @IsLeftQuillen.map_weakEquivalence_of_cofibration _ _ _ _ _ _ _ _ F h _ _ f hc hw⟩,
      fun ⟨hc, htc⟩ ↦ ⟨fun f hf ↦ hc f hf, fun f hc hw ↦ htc f hc hw⟩⟩

/-- Logical equivalence unfolding `F.IsLeftQuillen`. -/
@[grind =]
theorem isLeftQuillen_iff (F : C ⥤ D) :
    F.IsLeftQuillen ↔
      (∀ ⦃X Y : C⦄ (f : X ⟶ Y), Cofibration f → Cofibration (F.map f)) ∧
        ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Cofibration f → WeakEquivalence f → WeakEquivalence (F.map f) := by
  rw [isLeftQuillen_def]

/-- A left Quillen functor preserves cofibrations. -/
instance instCofibrationMapOfIsLeftQuillen (F : C ⥤ D) [F.IsLeftQuillen]
    {X Y : C} (f : X ⟶ Y) [Cofibration f] : Cofibration (F.map f) :=
  IsLeftQuillen.map_cofibration f

/-- A left Quillen functor maps trivial cofibrations to weak equivalences. -/
instance instWeakEquivalenceMapOfIsLeftQuillen (F : C ⥤ D) [F.IsLeftQuillen]
    {X Y : C} (f : X ⟶ Y) [Cofibration f] [WeakEquivalence f] : WeakEquivalence (F.map f) :=
  IsLeftQuillen.map_weakEquivalence_of_cofibration f

/-- `cofibrations C ≤ (cofibrations D).inverseImage F` for left Quillen `F`. -/
theorem IsLeftQuillen.cofibrations_le_inverseImage (F : C ⥤ D) [F.IsLeftQuillen] :
    cofibrations C ≤ (cofibrations D).inverseImage F := fun _ _ f hf ↦
  have : Cofibration f := (cofibration_iff f).mpr hf; mem_cofibrations (F.map f)

/-- `trivialCofibrations C ≤ (trivialCofibrations D).inverseImage F` for left Quillen `F`. -/
theorem IsLeftQuillen.trivialCofibrations_le_inverseImage (F : C ⥤ D) [F.IsLeftQuillen] :
    trivialCofibrations C ≤ (trivialCofibrations D).inverseImage F := fun _ _ f hf ↦ by
  obtain ⟨_, _⟩ := (mem_trivialCofibrations_iff f).mp hf; exact mem_trivialCofibrations (F.map f)

/-- `MorphismProperty` characterization of left Quillen functors. -/
theorem isLeftQuillen_iff_le_inverseImage (F : C ⥤ D) :
    F.IsLeftQuillen ↔
      cofibrations C ≤ (cofibrations D).inverseImage F ∧
        trivialCofibrations C ≤ (trivialCofibrations D).inverseImage F := by
  refine ⟨fun _ ↦ ⟨IsLeftQuillen.cofibrations_le_inverseImage F,
      IsLeftQuillen.trivialCofibrations_le_inverseImage F⟩, fun ⟨hc, htc⟩ ↦ ?_⟩
  rw [isLeftQuillen_iff]
  exact ⟨fun _ _ f hf ↦ (cofibration_iff (F.map f)).mpr (hc f hf.mem),
    fun _ _ f hf hw ↦ ((mem_trivialCofibrations_iff (F.map f)).mp (htc f ⟨hf.mem, hw.mem⟩)).2⟩

/-- The identity functor on `C` is left Quillen. -/
instance instIsLeftQuillenId : (𝟭 C).IsLeftQuillen where
  map_cofibration f _ := by simpa only [Functor.id_map]
  map_weakEquivalence_of_cofibration f _ _ := by simpa only [Functor.id_map]

/-- Any composite of left Quillen functors is left Quillen. -/
instance instIsLeftQuillenComp {E : Type u₃} [Category.{v₃} E]
    [CategoryWithCofibrations E] [CategoryWithWeakEquivalences E]
    (F : C ⥤ D) (G : D ⥤ E) [F.IsLeftQuillen] [G.IsLeftQuillen] : (F ⋙ G).IsLeftQuillen where
  map_cofibration _ _ := by dsimp; infer_instance
  map_weakEquivalence_of_cofibration _ _ _ := by dsimp; infer_instance

/-- Left Quillen functors are invariant under natural isomorphism when `D` respects isomorphisms. -/
theorem IsLeftQuillen.of_iso [(cofibrations D).RespectsIso] [(weakEquivalences D).RespectsIso]
    {F F' : C ⥤ D} [F.IsLeftQuillen] (e : F ≅ F') : F'.IsLeftQuillen := by
  rw [isLeftQuillen_iff]
  exact ⟨fun X Y f _ ↦ (cofibration_iff _).mpr (((cofibrations D).arrow_mk_iso_iff
      (Arrow.isoMk (e.app X) (e.app Y) (e.hom.naturality f).symm)).mp (mem_cofibrations (F.map f))),
    fun X Y f _ _ ↦ (weakEquivalence_iff _).mpr (((weakEquivalences D).arrow_mk_iso_iff
      (Arrow.isoMk (e.app X) (e.app Y) (e.hom.naturality f).symm)).mp
        (mem_weakEquivalences (F.map f)))⟩

/-- A left Quillen functor preserving initial objects preserves cofibrant objects. -/
theorem IsLeftQuillen.isCofibrant_obj [HasInitial C] [HasInitial D]
    [(cofibrations D).RespectsIso] (F : C ⥤ D) [F.IsLeftQuillen]
    [PreservesColimit (Functor.empty.{0} C) F] {X : C} [IsCofibrant X] :
    IsCofibrant (F.obj X) := by
  rw [isCofibrant_iff_of_isInitial (F.map (initial.to X)) (initialIsInitial.isInitialObj F (⊥_ C))]
  infer_instance

end IsLeftQuillen

/-- By Ken Brown's lemma, a left Quillen functor out of a model category `C` sends every weak
equivalence between cofibrant objects of `C` to a weak equivalence in `D`. -/
theorem IsLeftQuillen.map_weakEquivalence_of_isCofibrant
    {C : Type u₁} [Category.{v₁} C] [ModelCategory C]
    {D : Type u₂} [Category.{v₂} D] [CategoryWithCofibrations D] [CategoryWithWeakEquivalences D]
    [(weakEquivalences D).ContainsIdentities] [(weakEquivalences D).HasTwoOutOfThreeProperty]
    (F : C ⥤ D) [F.IsLeftQuillen] {X Y : C} [IsCofibrant X] [IsCofibrant Y]
    (f : X ⟶ Y) [WeakEquivalence f] : WeakEquivalence (F.map f) :=
  HomotopicalAlgebra.weakEquivalence_map_of_isCofibrant F
    (fun _ _ _ _ j _ _ ↦ IsLeftQuillen.map_weakEquivalence_of_cofibration j) f

section IsRightQuillen

variable {D : Type u₂} [Category.{v₂} D] {C : Type u₁} [Category.{v₁} C]
variable [CategoryWithFibrations D] [CategoryWithWeakEquivalences D]
variable [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]

/-- A functor `G : D ⥤ C` is *right Quillen* if it preserves fibrations and trivial fibrations. -/
class IsRightQuillen (G : D ⥤ C) : Prop where
  /-- A right Quillen functor sends fibrations in `D` to fibrations in `C`. -/
  map_fibration : ∀ {X Y : D} (g : X ⟶ Y) [Fibration g], Fibration (G.map g) := by
    intros; infer_instance
  /-- A right Quillen functor sends trivial fibrations in `D` to weak equivalences in `C`. -/
  map_weakEquivalence_of_fibration :
    ∀ {X Y : D} (g : X ⟶ Y) [Fibration g] [WeakEquivalence g], WeakEquivalence (G.map g) := by
    intros; infer_instance

/-- Propositional equality unfolding `G.IsRightQuillen`. -/
theorem isRightQuillen_def (G : D ⥤ C) :
    G.IsRightQuillen =
      ((∀ ⦃X Y : D⦄ (g : X ⟶ Y), Fibration g → Fibration (G.map g)) ∧
        ∀ ⦃X Y : D⦄ (g : X ⟶ Y), Fibration g → WeakEquivalence g → WeakEquivalence (G.map g)) :=
  propext
    ⟨fun h ↦ ⟨fun _ _ g hg ↦ @IsRightQuillen.map_fibration _ _ _ _ _ _ _ _ G h _ _ g hg,
        fun _ _ g hf hw ↦
          @IsRightQuillen.map_weakEquivalence_of_fibration _ _ _ _ _ _ _ _ G h _ _ g hf hw⟩,
      fun ⟨hf, htf⟩ ↦ ⟨fun g hg ↦ hf g hg, fun g hf hw ↦ htf g hf hw⟩⟩

/-- Logical equivalence unfolding `G.IsRightQuillen`. -/
@[grind =]
theorem isRightQuillen_iff (G : D ⥤ C) :
    G.IsRightQuillen ↔
      (∀ ⦃X Y : D⦄ (g : X ⟶ Y), Fibration g → Fibration (G.map g)) ∧
        ∀ ⦃X Y : D⦄ (g : X ⟶ Y), Fibration g → WeakEquivalence g → WeakEquivalence (G.map g) := by
  rw [isRightQuillen_def]

/-- A right Quillen functor preserves fibrations. -/
instance instFibrationMapOfIsRightQuillen (G : D ⥤ C) [G.IsRightQuillen]
    {X Y : D} (g : X ⟶ Y) [Fibration g] : Fibration (G.map g) :=
  IsRightQuillen.map_fibration g

/-- A right Quillen functor maps trivial fibrations to weak equivalences. -/
instance instWeakEquivalenceMapOfIsRightQuillen (G : D ⥤ C) [G.IsRightQuillen]
    {X Y : D} (g : X ⟶ Y) [Fibration g] [WeakEquivalence g] : WeakEquivalence (G.map g) :=
  IsRightQuillen.map_weakEquivalence_of_fibration g

/-- `fibrations D ≤ (fibrations C).inverseImage G` for right Quillen `G`. -/
theorem IsRightQuillen.fibrations_le_inverseImage (G : D ⥤ C) [G.IsRightQuillen] :
    fibrations D ≤ (fibrations C).inverseImage G := fun _ _ g hg ↦
  have : Fibration g := (fibration_iff g).mpr hg; mem_fibrations (G.map g)

/-- `trivialFibrations D ≤ (trivialFibrations C).inverseImage G` for right Quillen `G`. -/
theorem IsRightQuillen.trivialFibrations_le_inverseImage (G : D ⥤ C) [G.IsRightQuillen] :
    trivialFibrations D ≤ (trivialFibrations C).inverseImage G := fun _ _ g hg ↦ by
  obtain ⟨_, _⟩ := (mem_trivialFibrations_iff g).mp hg; exact mem_trivialFibrations (G.map g)

/-- `MorphismProperty` characterization of right Quillen functors. -/
theorem isRightQuillen_iff_le_inverseImage (G : D ⥤ C) :
    G.IsRightQuillen ↔
      fibrations D ≤ (fibrations C).inverseImage G ∧
        trivialFibrations D ≤ (trivialFibrations C).inverseImage G := by
  refine ⟨fun _ ↦ ⟨IsRightQuillen.fibrations_le_inverseImage G,
      IsRightQuillen.trivialFibrations_le_inverseImage G⟩, fun ⟨hf, htf⟩ ↦ ?_⟩
  rw [isRightQuillen_iff]
  exact ⟨fun _ _ g hg ↦ (fibration_iff (G.map g)).mpr (hf g hg.mem),
    fun _ _ g hg hw ↦ ((mem_trivialFibrations_iff (G.map g)).mp (htf g ⟨hg.mem, hw.mem⟩)).2⟩

/-- The identity functor on `D` is right Quillen. -/
instance instIsRightQuillenId : (𝟭 D).IsRightQuillen where
  map_fibration g _ := by simpa only [Functor.id_map]
  map_weakEquivalence_of_fibration g _ _ := by simpa only [Functor.id_map]

/-- Any composite of right Quillen functors is right Quillen. -/
instance instIsRightQuillenComp {E : Type u₃} [Category.{v₃} E]
    [CategoryWithFibrations E] [CategoryWithWeakEquivalences E]
    (G : D ⥤ C) (H : C ⥤ E) [G.IsRightQuillen] [H.IsRightQuillen] : (G ⋙ H).IsRightQuillen where
  map_fibration _ _ := by dsimp; infer_instance
  map_weakEquivalence_of_fibration _ _ _ := by dsimp; infer_instance

/-- Right Quillen functors are invariant under natural isomorphism when `C` respects
isomorphisms. -/
theorem IsRightQuillen.of_iso [(fibrations C).RespectsIso] [(weakEquivalences C).RespectsIso]
    {G G' : D ⥤ C} [G.IsRightQuillen] (e : G ≅ G') : G'.IsRightQuillen := by
  rw [isRightQuillen_iff]
  exact ⟨fun X Y g _ ↦ (fibration_iff _).mpr (((fibrations C).arrow_mk_iso_iff
      (Arrow.isoMk (e.app X) (e.app Y) (e.hom.naturality g).symm)).mp (mem_fibrations (G.map g))),
    fun X Y g _ _ ↦ (weakEquivalence_iff _).mpr (((weakEquivalences C).arrow_mk_iso_iff
      (Arrow.isoMk (e.app X) (e.app Y) (e.hom.naturality g).symm)).mp
        (mem_weakEquivalences (G.map g)))⟩

/-- A right Quillen functor preserving terminal objects preserves fibrant objects. -/
theorem IsRightQuillen.isFibrant_obj [HasTerminal D] [HasTerminal C]
    [(fibrations C).RespectsIso] (G : D ⥤ C) [G.IsRightQuillen]
    [PreservesLimit (Functor.empty.{0} D) G] {Y : D} [IsFibrant Y] :
    IsFibrant (G.obj Y) := by
  rw [isFibrant_iff_of_isTerminal (G.map (terminal.from Y))
    (terminalIsTerminal.isTerminalObj G (⊤_ D))]
  infer_instance

end IsRightQuillen

/-- By Ken Brown's lemma, a right Quillen functor out of a model category `D` sends every weak
equivalence between fibrant objects of `D` to a weak equivalence in `C`. -/
theorem IsRightQuillen.map_weakEquivalence_of_isFibrant
    {D : Type u₂} [Category.{v₂} D] [ModelCategory D]
    {C : Type u₁} [Category.{v₁} C] [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
    [(weakEquivalences C).ContainsIdentities] [(weakEquivalences C).HasTwoOutOfThreeProperty]
    (G : D ⥤ C) [G.IsRightQuillen] {X Y : D} [IsFibrant X] [IsFibrant Y]
    (g : X ⟶ Y) [WeakEquivalence g] : WeakEquivalence (G.map g) :=
  HomotopicalAlgebra.weakEquivalence_map_of_isFibrant G
    (fun _ _ _ _ q _ _ ↦ IsRightQuillen.map_weakEquivalence_of_fibration q) g

section OppositeQuillenFunctors

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- `F.op : Cᵒᵖ ⥤ Dᵒᵖ` is right Quillen if and only if `F : C ⥤ D` is left Quillen. -/
theorem op_isRightQuillen_iff [CategoryWithCofibrations C] [CategoryWithWeakEquivalences C]
    [CategoryWithCofibrations D] [CategoryWithWeakEquivalences D] (F : C ⥤ D) :
    F.op.IsRightQuillen ↔ F.IsLeftQuillen := by
  rw [isRightQuillen_iff, isLeftQuillen_iff]
  exact ⟨fun ⟨hf, htf⟩ ↦
      ⟨fun _ _ f hc ↦ (fibration_op_iff (F.map f)).mp (hf f.op ((fibration_op_iff f).mpr hc)),
       fun _ _ f hc hw ↦ (weakEquivalences_op_iff _).mp
        (htf f.op ((fibration_op_iff f).mpr hc) ((weakEquivalences_op_iff f).mpr hw))⟩,
    fun ⟨hc, htc⟩ ↦
      ⟨fun _ _ g hf ↦ (fibration_op_iff (F.map g.unop)).mpr
        (hc g.unop ((cofibration_unop_iff g).mpr hf)),
       fun _ _ g hf hw ↦ (weakEquivalences_op_iff (F.map g.unop)).mpr
        (htc g.unop ((cofibration_unop_iff g).mpr hf) ((weakEquivalences_unop_iff g).mpr hw))⟩⟩

/-- If `F : C ⥤ D` is left Quillen, then `F.op : Cᵒᵖ ⥤ Dᵒᵖ` is right Quillen. -/
instance instIsRightQuillenOp [CategoryWithCofibrations C] [CategoryWithWeakEquivalences C]
    [CategoryWithCofibrations D] [CategoryWithWeakEquivalences D] (F : C ⥤ D) [F.IsLeftQuillen] :
    F.op.IsRightQuillen := (op_isRightQuillen_iff F).mpr ‹_›

/-- `G.op : Dᵒᵖ ⥤ Cᵒᵖ` is left Quillen if and only if `G : D ⥤ C` is right Quillen. -/
theorem op_isLeftQuillen_iff [CategoryWithFibrations D] [CategoryWithWeakEquivalences D]
    [CategoryWithFibrations C] [CategoryWithWeakEquivalences C] (G : D ⥤ C) :
    G.op.IsLeftQuillen ↔ G.IsRightQuillen := by
  rw [isLeftQuillen_iff, isRightQuillen_iff]
  exact ⟨fun ⟨hc, htc⟩ ↦
      ⟨fun _ _ g hf ↦ (cofibration_op_iff (G.map g)).mp (hc g.op ((cofibration_op_iff g).mpr hf)),
       fun _ _ g hf hw ↦ (weakEquivalences_op_iff _).mp
        (htc g.op ((cofibration_op_iff g).mpr hf) ((weakEquivalences_op_iff g).mpr hw))⟩,
    fun ⟨hf, htf⟩ ↦
      ⟨fun _ _ f hc ↦ (cofibration_op_iff (G.map f.unop)).mpr
        (hf f.unop ((fibration_unop_iff f).mpr hc)),
       fun _ _ f hc hw ↦ (weakEquivalences_op_iff (G.map f.unop)).mpr
        (htf f.unop ((fibration_unop_iff f).mpr hc) ((weakEquivalences_unop_iff f).mpr hw))⟩⟩

/-- If `G : D ⥤ C` is right Quillen, then `G.op : Dᵒᵖ ⥤ Cᵒᵖ` is left Quillen. -/
instance instIsLeftQuillenOp [CategoryWithFibrations D] [CategoryWithWeakEquivalences D]
    [CategoryWithFibrations C] [CategoryWithWeakEquivalences C] (G : D ⥤ C) [G.IsRightQuillen] :
    G.op.IsLeftQuillen := (op_isLeftQuillen_iff G).mpr ‹_›

end OppositeQuillenFunctors

end CategoryTheory.Functor

/-! ### Part 2: Quillen Adjunctions, Four-Way Characterization, and Permanence -/

namespace CategoryTheory.Adjunction

section IsQuillenBasic

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable [CategoryWithCofibrations C] [CategoryWithWeakEquivalences C]
variable [CategoryWithCofibrations D] [CategoryWithWeakEquivalences D]
variable {F : C ⥤ D} {G : D ⥤ C}

/-- An adjunction `adj : F ⊣ G` is a *Quillen adjunction* if `F` is left Quillen. -/
class IsQuillen (adj : F ⊣ G) : Prop where
  /-- The left adjoint of a Quillen adjunction is left Quillen. -/
  isLeftQuillen : F.IsLeftQuillen := by infer_instance

/-- Propositional equality unfolding `adj.IsQuillen`. -/
theorem isQuillen_def (adj : F ⊣ G) : adj.IsQuillen = F.IsLeftQuillen :=
  propext ⟨fun h ↦ h.isLeftQuillen, fun h ↦ ⟨h⟩⟩

/-- Logical equivalence unfolding `adj.IsQuillen`. -/
@[simp, grind =]
theorem isQuillen_iff (adj : F ⊣ G) : adj.IsQuillen ↔ F.IsLeftQuillen := by rw [isQuillen_def]

/-- Extracts `F.IsLeftQuillen` from `[adj.IsQuillen]`. -/
theorem isLeftQuillen (adj : F ⊣ G) [h : adj.IsQuillen] : F.IsLeftQuillen := h.isLeftQuillen

/-- The identity adjunction on `C` is a Quillen adjunction. -/
instance instIsQuillenId : (Adjunction.id (C := C)).IsQuillen where

/-- Any composite of two Quillen adjunctions is a Quillen adjunction. -/
instance instIsQuillenComp {E : Type u₃} [Category.{v₃} E]
    [CategoryWithCofibrations E] [CategoryWithWeakEquivalences E]
    {F' : D ⥤ E} {G' : E ⥤ D} (adj : F ⊣ G) (adj' : F' ⊣ G')
    [adj.IsQuillen] [adj'.IsQuillen] : (adj.comp adj').IsQuillen :=
  have := adj.isLeftQuillen; have := adj'.isLeftQuillen; ⟨inferInstance⟩

end IsQuillenBasic

section LiftingCharacterizations

variable {C : Type u₁} [Category.{v₁} C] [ModelCategory C]
variable {D : Type u₂} [Category.{v₂} D] [ModelCategory D]
variable {F : C ⥤ D} {G : D ⥤ C}

/-- For `adj : F ⊣ G` between model categories, `F` preserves cofibrations iff `G` preserves
trivial fibrations (`MorphismProperty` form). -/
theorem cofibrations_le_iff_trivialFibrations_le (adj : F ⊣ G) :
    cofibrations C ≤ (cofibrations D).inverseImage F ↔
      trivialFibrations D ≤ (trivialFibrations C).inverseImage G := by
  rw [← trivialFibrations_llp D, ← cofibrations_rlp C]
  exact ⟨fun h _ _ p hp _ _ i hi ↦ (adj.hasLiftingProperty_iff i p).mp (h i hi p hp),
    fun h _ _ i hi _ _ p hp ↦ (adj.hasLiftingProperty_iff i p).mpr (h p hp i hi)⟩

/-- For `adj : F ⊣ G` between model categories, `F` preserves trivial cofibrations iff `G`
preserves fibrations (`MorphismProperty` form). -/
theorem trivialCofibrations_le_iff_fibrations_le (adj : F ⊣ G) :
    trivialCofibrations C ≤ (trivialCofibrations D).inverseImage F ↔
      fibrations D ≤ (fibrations C).inverseImage G := by
  rw [← fibrations_llp D, ← trivialCofibrations_rlp C]
  exact ⟨fun h _ _ p hp _ _ i hi ↦ (adj.hasLiftingProperty_iff i p).mp (h i hi p hp),
    fun h _ _ i hi _ _ p hp ↦ (adj.hasLiftingProperty_iff i p).mpr (h p hp i hi)⟩

/-- Elementwise lifting duality: `F` preserves cofibrations iff `G` preserves trivial fibrations. -/
theorem forall_cofibration_iff_forall_trivialFibration (adj : F ⊣ G) :
    (∀ ⦃A B : C⦄ (i : A ⟶ B), Cofibration i → Cofibration (F.map i)) ↔
      ∀ ⦃X Y : D⦄ (p : X ⟶ Y),
        Fibration p → WeakEquivalence p → Fibration (G.map p) ∧ WeakEquivalence (G.map p) := by
  have h := adj.cofibrations_le_iff_trivialFibrations_le
  refine ⟨fun hF _ _ p hp hw ↦ ?_, fun hG _ _ i hi ↦ ?_⟩
  · exact (mem_trivialFibrations_iff (G.map p)).mp
      (h.mp (fun _ _ j hj ↦ (cofibration_iff (F.map j)).mp (hF j ⟨hj⟩)) p ⟨hp.mem, hw.mem⟩)
  · refine (cofibration_iff (F.map i)).mpr (h.mpr (fun _ _ q hq ↦ ?_) i hi.mem)
    obtain ⟨hqf, hqw⟩ := (mem_trivialFibrations_iff q).mp hq
    have := (hG q hqf hqw).1; have := (hG q hqf hqw).2; exact mem_trivialFibrations (G.map q)

/-- Elementwise lifting duality: `F` preserves trivial cofibrations iff `G` preserves fibrations. -/
theorem forall_trivialCofibration_iff_forall_fibration (adj : F ⊣ G) :
    (∀ ⦃A B : C⦄ (i : A ⟶ B),
      Cofibration i → WeakEquivalence i → Cofibration (F.map i) ∧ WeakEquivalence (F.map i)) ↔
      ∀ ⦃X Y : D⦄ (p : X ⟶ Y), Fibration p → Fibration (G.map p) := by
  have h := adj.trivialCofibrations_le_iff_fibrations_le
  refine ⟨fun hF _ _ p hp ↦ ?_, fun hG _ _ i hi hw ↦ ?_⟩
  · refine (fibration_iff (G.map p)).mpr (h.mp (fun _ _ j hj ↦ ?_) p hp.mem)
    obtain ⟨hjc, hjw⟩ := (mem_trivialCofibrations_iff j).mp hj
    have := (hF j hjc hjw).1; have := (hF j hjc hjw).2; exact mem_trivialCofibrations (F.map j)
  · exact (mem_trivialCofibrations_iff (F.map i)).mp
      (h.mpr (fun _ _ q hq ↦ (fibration_iff (G.map q)).mp (hG q ⟨hq⟩)) i ⟨hi.mem, hw.mem⟩)

/-- An adjunction `adj : F ⊣ G` between model categories is Quillen iff `G` is right Quillen. -/
theorem isQuillen_iff_isRightQuillen (adj : F ⊣ G) : adj.IsQuillen ↔ G.IsRightQuillen := by
  rw [isQuillen_iff, Functor.isLeftQuillen_iff_le_inverseImage,
    Functor.isRightQuillen_iff_le_inverseImage, adj.cofibrations_le_iff_trivialFibrations_le,
    adj.trivialCofibrations_le_iff_fibrations_le, and_comm]

/-- In any Quillen adjunction `adj : F ⊣ G` between model categories, `G` is right Quillen. -/
theorem isRightQuillen (adj : F ⊣ G) [adj.IsQuillen] : G.IsRightQuillen :=
  adj.isQuillen_iff_isRightQuillen.mp ‹_›

/-- `adj : F ⊣ G` is Quillen iff `F` preserves cofibrations and `G` preserves fibrations. -/
theorem isQuillen_iff_cofibrations_fibrations (adj : F ⊣ G) :
    adj.IsQuillen ↔
      (∀ ⦃A B : C⦄ (i : A ⟶ B), Cofibration i → Cofibration (F.map i)) ∧
        ∀ ⦃X Y : D⦄ (p : X ⟶ Y), Fibration p → Fibration (G.map p) := by
  rw [isQuillen_iff, Functor.isLeftQuillen_iff_le_inverseImage,
    adj.trivialCofibrations_le_iff_fibrations_le]
  exact ⟨fun ⟨hc, hf⟩ ↦ ⟨fun _ _ i hi ↦ (cofibration_iff (F.map i)).mpr (hc i hi.mem),
      fun _ _ p hp ↦ (fibration_iff (G.map p)).mpr (hf p hp.mem)⟩,
    fun ⟨hc, hf⟩ ↦ ⟨fun _ _ i hi ↦ (cofibration_iff (F.map i)).mp (hc i ⟨hi⟩),
      fun _ _ p hp ↦ (fibration_iff (G.map p)).mp (hf p ⟨hp⟩)⟩⟩

/-- `adj : F ⊣ G` is Quillen iff `F` preserves trivial cofibrations and `G` preserves trivial
fibrations. -/
theorem isQuillen_iff_trivialCofibrations_trivialFibrations (adj : F ⊣ G) :
    adj.IsQuillen ↔
      (∀ ⦃A B : C⦄ (i : A ⟶ B),
        Cofibration i → WeakEquivalence i → Cofibration (F.map i) ∧ WeakEquivalence (F.map i)) ∧
        ∀ ⦃X Y : D⦄ (p : X ⟶ Y),
          Fibration p → WeakEquivalence p → Fibration (G.map p) ∧ WeakEquivalence (G.map p) := by
  rw [adj.forall_trivialCofibration_iff_forall_fibration,
    ← adj.forall_cofibration_iff_forall_trivialFibration, and_comm,
    ← adj.isQuillen_iff_cofibrations_fibrations]

/-- **Four-way characterization of Quillen adjunctions**: `adj.IsQuillen`, `G.IsRightQuillen`,
preservation of cofibrations by `F` and fibrations by `G`, and preservation of trivial cofibrations
by `F` and trivial fibrations by `G` are all equivalent. -/
theorem isQuillen_tfae (adj : F ⊣ G) :
    List.TFAE
      [ adj.IsQuillen, G.IsRightQuillen,
        (∀ ⦃A B : C⦄ (i : A ⟶ B), Cofibration i → Cofibration (F.map i)) ∧
          ∀ ⦃X Y : D⦄ (p : X ⟶ Y), Fibration p → Fibration (G.map p),
        (∀ ⦃A B : C⦄ (i : A ⟶ B),
          Cofibration i → WeakEquivalence i → Cofibration (F.map i) ∧ WeakEquivalence (F.map i)) ∧
          ∀ ⦃X Y : D⦄ (p : X ⟶ Y),
            Fibration p → WeakEquivalence p →
              Fibration (G.map p) ∧ WeakEquivalence (G.map p) ] := by
  tfae_have 1 ↔ 2 := adj.isQuillen_iff_isRightQuillen
  tfae_have 1 ↔ 3 := adj.isQuillen_iff_cofibrations_fibrations
  tfae_have 1 ↔ 4 := adj.isQuillen_iff_trivialCofibrations_trivialFibrations
  tfae_finish

/-- In a Quillen adjunction `adj : F ⊣ G`, `F` preserves cofibrant objects. -/
theorem isCofibrant_leftAdjoint_obj (adj : F ⊣ G) [adj.IsQuillen] {X : C} [IsCofibrant X] :
    IsCofibrant (F.obj X) := by
  have := adj.isLeftQuillen; have := adj.leftAdjoint_preservesColimits
  exact Functor.IsLeftQuillen.isCofibrant_obj F

/-- In a Quillen adjunction `adj : F ⊣ G`, `G` preserves fibrant objects. -/
theorem isFibrant_rightAdjoint_obj (adj : F ⊣ G) [adj.IsQuillen] {Y : D} [IsFibrant Y] :
    IsFibrant (G.obj Y) := by
  have := adj.isRightQuillen; have := adj.rightAdjoint_preservesLimits
  exact Functor.IsRightQuillen.isFibrant_obj G

/-- In a Quillen adjunction `adj : F ⊣ G`, `F` preserves weak equivalences between cofibrant
objects. -/
theorem leftAdjoint_map_weakEquivalence (adj : F ⊣ G) [adj.IsQuillen]
    {X Y : C} [IsCofibrant X] [IsCofibrant Y] (f : X ⟶ Y) [WeakEquivalence f] :
    WeakEquivalence (F.map f) := by
  have := adj.isLeftQuillen; exact Functor.IsLeftQuillen.map_weakEquivalence_of_isCofibrant F f

/-- In a Quillen adjunction `adj : F ⊣ G`, `G` preserves weak equivalences between fibrant
objects. -/
theorem rightAdjoint_map_weakEquivalence (adj : F ⊣ G) [adj.IsQuillen]
    {X Y : D} [IsFibrant X] [IsFibrant Y] (g : X ⟶ Y) [WeakEquivalence g] :
    WeakEquivalence (G.map g) := by
  have := adj.isRightQuillen; exact Functor.IsRightQuillen.map_weakEquivalence_of_isFibrant G g

/-- `adj : F ⊣ G` is Quillen if and only if `adj.op : G.op ⊣ F.op` is Quillen. -/
theorem op_isQuillen_iff (adj : F ⊣ G) : adj.op.IsQuillen ↔ adj.IsQuillen := by
  rw [isQuillen_iff, Functor.op_isLeftQuillen_iff, ← adj.isQuillen_iff_isRightQuillen]

/-- If `adj : F ⊣ G` is Quillen, then `adj.op : G.op ⊣ F.op` is Quillen. -/
instance instIsQuillenOp (adj : F ⊣ G) [adj.IsQuillen] : adj.op.IsQuillen :=
  adj.op_isQuillen_iff.mpr ‹_›

end LiftingCharacterizations

end CategoryTheory.Adjunction

namespace CategoryTheory.Over

variable {C : Type u} [Category.{v} C] {S T : C} (s : S ⟶ T)

/-- For any `s : S ⟶ T`, postcomposition `Over.map s : Over S ⥤ Over T` is left Quillen. -/
instance instIsLeftQuillenMap [CategoryWithCofibrations C] [CategoryWithWeakEquivalences C] :
    (Over.map s).IsLeftQuillen where
  map_cofibration f _ := by rw [cofibrations_over_iff]; change Cofibration f.left; infer_instance
  map_weakEquivalence_of_cofibration f _ _ := by
    rw [weakEquivalences_over_iff]; change WeakEquivalence f.left; infer_instance

/-- The slice postcomposition–pullback adjunction `Over.map s ⊣ Over.pullback s` is Quillen. -/
instance instIsQuillenMapPullbackAdj [CategoryWithCofibrations C]
    [CategoryWithWeakEquivalences C] [HasPullbacksAlong s] : (Over.mapPullbackAdj s).IsQuillen where

/-- Base change `Over.pullback s : Over T ⥤ Over S` in a model category is right Quillen. -/
instance instIsRightQuillenPullback [ModelCategory C] : (Over.pullback s).IsRightQuillen :=
  (Over.mapPullbackAdj s).isRightQuillen

end CategoryTheory.Over

namespace CategoryTheory.Under

variable {C : Type u} [Category.{v} C] {S T : C} (s : S ⟶ T)

/-- For any `s : S ⟶ T`, precomposition `Under.map s : Under T ⥤ Under S` is right Quillen. -/
instance instIsRightQuillenMap [CategoryWithFibrations C] [CategoryWithWeakEquivalences C] :
    (Under.map s).IsRightQuillen where
  map_fibration g _ := by rw [fibrations_under_iff]; change Fibration g.right; infer_instance
  map_weakEquivalence_of_fibration g _ _ := by
    rw [weakEquivalences_under_iff]; change WeakEquivalence g.right; infer_instance

/-- The coslice cobase-change–precomposition adjunction `Under.pushout s ⊣ Under.map s` is
Quillen. -/
instance instIsQuillenMapPushoutAdj [ModelCategory C] : (Under.mapPushoutAdj s).IsQuillen :=
  ((Under.mapPushoutAdj s).isQuillen_iff_isRightQuillen).mpr inferInstance

/-- Cobase change `Under.pushout s : Under S ⥤ Under T` in a model category is left Quillen. -/
instance instIsLeftQuillenPushout [ModelCategory C] : (Under.pushout s).IsLeftQuillen :=
  (Under.mapPushoutAdj s).isLeftQuillen

end CategoryTheory.Under
