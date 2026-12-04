module

public import PaperLib.AlgebraicTopology.Reedy.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite

import PaperLib.AlgebraicTopology.Reedy.WeakFactorization.Lifting

/-!
# Reedy Cofibrant and Fibrant Diagrams and Constant-Diagram Adjunctions

This module characterizes Reedy cofibrant and Reedy fibrant diagrams via latching and matching
maps, proves levelwise and latching/matching cofibrancy and fibrancy, and establishes Quillen-type
preservation along the constant-diagram adjunctions `colim ⊣ const` (over direct categories) and
`const ⊣ lim` (over inverse categories).

## Main declarations
- `HomotopicalAlgebra.isInitialLatchingObjOfForallIsInitial`,
  `HomotopicalAlgebra.isIso_latchingMap_of_forall_isInitial`,
  `HomotopicalAlgebra.relativeLatchingArrowIsoOfForallIsInitial`,
  `HomotopicalAlgebra.reedyLeft_initial_to_iff`,
  `HomotopicalAlgebra.isCofibrant_reedy_iff`,
  `HomotopicalAlgebra.ReedyStructure.isCofibrant_obj_of_reedy`,
  `HomotopicalAlgebra.ReedyStructure.isCofibrant_latchingObj_of_reedy`: Reedy cofibrant
  characterizations and component/latching cofibrancy.
- `HomotopicalAlgebra.isTerminalMatchingObjOfForallIsTerminal`,
  `HomotopicalAlgebra.isIso_matchingMap_of_forall_isTerminal`,
  `HomotopicalAlgebra.relativeMatchingArrowIsoOfForallIsTerminal`,
  `HomotopicalAlgebra.reedyRight_terminal_from_iff`,
  `HomotopicalAlgebra.isFibrant_reedy_iff`,
  `HomotopicalAlgebra.ReedyStructure.isFibrant_obj_of_reedy`,
  `HomotopicalAlgebra.ReedyStructure.isFibrant_matchingObj_of_reedy`: Reedy fibrant
  characterizations and component/matching fibrancy.
- `HomotopicalAlgebra.const_map_reedy_fibration_of_eq_identities`,
  `HomotopicalAlgebra.const_map_reedy_trivialFibration_of_eq_identities`,
  `HomotopicalAlgebra.const_map_reedy_cofibration_of_eq_identities`,
  `HomotopicalAlgebra.const_map_reedy_trivialCofibration_of_eq_identities`,
  `HomotopicalAlgebra.ReedyStructure.colim_map_cofibration_of_reedy`,
  `HomotopicalAlgebra.ReedyStructure.colim_map_trivialCofibration_of_reedy`,
  `HomotopicalAlgebra.ReedyStructure.lim_map_fibration_of_reedy`,
  `HomotopicalAlgebra.ReedyStructure.lim_map_trivialFibration_of_reedy`,
  `HomotopicalAlgebra.DirectStructure.colim_map_cofibration`,
  `HomotopicalAlgebra.DirectStructure.colim_map_trivialCofibration`,
  `HomotopicalAlgebra.InverseStructure.lim_map_fibration`,
  `HomotopicalAlgebra.InverseStructure.lim_map_trivialFibration`: constant-diagram adjunction
  preservation.
-/

open CategoryTheory Limits

@[expose] public section

namespace HomotopicalAlgebra

universe v₁ u₁ v₂ u₂

/-! ### Reedy cofibrant and fibrant diagrams and constant-diagram adjunctions -/

section CofibrantFibrantAndAdjunctions

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- If every object `I.obj y` of `I : C ⥤ D` is initial in `D`, then `latchingObj W₂ I x` is
initial in `D` at every `x : C`. -/
noncomputable def isInitialLatchingObjOfForallIsInitial (W₂ : MorphismProperty C) {I : C ⥤ D}
    (hI : ∀ y : C, IsInitial (I.obj y)) (x : C) [HasColimit (latchingDiagram W₂ I x)] :
    IsInitial (latchingObj W₂ I x) :=
  IsInitial.ofUniqueHom
    (fun U ↦ colimit.desc (latchingDiagram W₂ I x)
      ⟨U, { app := fun u ↦ (hI u.obj.left).to U
            naturality := fun u₁ _ _ ↦ (hI u₁.obj.left).hom_ext _ _ }⟩)
    fun _ _ ↦ latchingObj_hom_ext W₂ I x fun u ↦ (hI u.obj.left).hom_ext _ _

/-- For an objectwise-initial diagram `I : C ⥤ D`, `latchingMap W₂ I x` is an isomorphism. -/
theorem isIso_latchingMap_of_forall_isInitial (W₂ : MorphismProperty C) {I : C ⥤ D}
    (hI : ∀ y : C, IsInitial (I.obj y)) (x : C) [HasColimit (latchingDiagram W₂ I x)] :
    IsIso (latchingMap W₂ I x) := by
  let hIL := isInitialLatchingObjOfForallIsInitial W₂ hI x
  exact ⟨⟨(hI x).to _, hIL.hom_ext _ _, (hI x).hom_ext _ _⟩⟩

/-- For any morphism `ι : I ⟶ A` from an objectwise-initial diagram `I : C ⥤ D`,
`relativeLatchingMap W₂ ι x` is arrow-isomorphic to `latchingMap W₂ A x`. -/
noncomputable def relativeLatchingArrowIsoOfForallIsInitial (W₂ : MorphismProperty C)
    {I A : C ⥤ D} (hI : ∀ y : C, IsInitial (I.obj y)) (ι : I ⟶ A) (x : C)
    [HasColimit (latchingDiagram W₂ I x)] [HasColimit (latchingDiagram W₂ A x)] [HasPushouts D] :
    Arrow.mk (relativeLatchingMap W₂ ι x) ≅ Arrow.mk (latchingMap W₂ A x) := by
  have : IsIso (latchingMap W₂ I x) := isIso_latchingMap_of_forall_isInitial W₂ hI x
  have : IsIso (pushout.inr (latchingMap W₂ I x) (latchingObjMap W₂ ι x)) := inferInstance
  exact Arrow.isoMk (asIso (pushout.inr (latchingMap W₂ I x) (latchingObjMap W₂ ι x))).symm
    (Iso.refl (A.obj x))
    (by dsimp; rw [Category.comp_id, IsIso.inv_comp_eq]; exact (inr_relativeLatchingMap _ _ _).symm)

/-- The codomain component of `(relativeLatchingArrowIsoOfForallIsInitial W₂ hI ι x).hom` is the
identity on `A.obj x`. -/
@[simp] lemma relativeLatchingArrowIsoOfForallIsInitial_hom_right (W₂ : MorphismProperty C)
    {I A : C ⥤ D} (hI : ∀ y : C, IsInitial (I.obj y)) (ι : I ⟶ A) (x : C)
    [HasColimit (latchingDiagram W₂ I x)] [HasColimit (latchingDiagram W₂ A x)] [HasPushouts D] :
    (relativeLatchingArrowIsoOfForallIsInitial W₂ hI ι x).hom.right = 𝟙 (A.obj x) := rfl

/-- The domain component of `(relativeLatchingArrowIsoOfForallIsInitial W₂ hI ι x).inv` is
`pushout.inr`. -/
@[simp] lemma relativeLatchingArrowIsoOfForallIsInitial_inv_left (W₂ : MorphismProperty C)
    {I A : C ⥤ D} (hI : ∀ y : C, IsInitial (I.obj y)) (ι : I ⟶ A) (x : C)
    [HasColimit (latchingDiagram W₂ I x)] [HasColimit (latchingDiagram W₂ A x)] [HasPushouts D] :
    (relativeLatchingArrowIsoOfForallIsInitial W₂ hI ι x).inv.left =
      pushout.inr (latchingMap W₂ I x) (latchingObjMap W₂ ι x) := rfl

/-- The codomain component of `(relativeLatchingArrowIsoOfForallIsInitial W₂ hI ι x).inv` is the
identity on `A.obj x`. -/
@[simp] lemma relativeLatchingArrowIsoOfForallIsInitial_inv_right (W₂ : MorphismProperty C)
    {I A : C ⥤ D} (hI : ∀ y : C, IsInitial (I.obj y)) (ι : I ⟶ A) (x : C)
    [HasColimit (latchingDiagram W₂ I x)] [HasColimit (latchingDiagram W₂ A x)] [HasPushouts D] :
    (relativeLatchingArrowIsoOfForallIsInitial W₂ hI ι x).inv.right = 𝟙 (A.obj x) := rfl

/-- For any isomorphism-invariant class `L : MorphismProperty D`, `initial.to A : ⊥_ (C ⥤ D) ⟶ A`
belongs to `reedyLeft W₂ L` if and only if `latchingMap W₂ A x ∈ L` for every `x : C`. -/
theorem reedyLeft_initial_to_iff (W₂ : MorphismProperty C) (L : MorphismProperty D) [L.RespectsIso]
    [HasInitial D] [∀ x : C, HasColimitsOfShape (LatchingCategory W₂ x) D] [HasPushouts D]
    (A : C ⥤ D) :
    reedyLeft W₂ L (initial.to A) ↔ ∀ x : C, L (latchingMap W₂ A x) :=
  forall_congr' fun x ↦ L.arrow_mk_iso_iff
    (relativeLatchingArrowIsoOfForallIsInitial W₂
      (fun y ↦ initialIsInitial.isInitialObj ((evaluation C D).obj y)) (initial.to A) x)

/-- Reedy cofibrant characterization: when `C ⥤ D` carries Reedy cofibrations
`reedyLeft W₂ (cofibrations D)`, `IsCofibrant A ↔ ∀ x : C, Cofibration (latchingMap W₂ A x)`. -/
theorem isCofibrant_reedy_iff (W₂ : MorphismProperty C) [CategoryWithCofibrations D]
    [(cofibrations D).RespectsIso] [HasInitial D]
    [∀ x : C, HasColimitsOfShape (LatchingCategory W₂ x) D] [HasPushouts D]
    [CategoryWithCofibrations (C ⥤ D)]
    (hcof : cofibrations (C ⥤ D) = reedyLeft W₂ (cofibrations D) := by rfl) (A : C ⥤ D) :
    IsCofibrant A ↔ ∀ x : C, Cofibration (latchingMap W₂ A x) := by
  simp only [cofibration_iff, hcof, reedyLeft_initial_to_iff]

/-- If every object `T.obj y` of `T : C ⥤ D` is terminal in `D`, then `matchingObj W₁ T x` is
terminal in `D` at every `x : C`. -/
noncomputable def isTerminalMatchingObjOfForallIsTerminal (W₁ : MorphismProperty C) {T : C ⥤ D}
    (hT : ∀ y : C, IsTerminal (T.obj y)) (x : C) [HasLimit (matchingDiagram W₁ T x)] :
    IsTerminal (matchingObj W₁ T x) :=
  IsTerminal.ofUniqueHom
    (fun U ↦ limit.lift (matchingDiagram W₁ T x)
      ⟨U, { app := fun v ↦ (hT v.obj.right).from U
            naturality := fun _ v₂ _ ↦ (hT v₂.obj.right).hom_ext _ _ }⟩)
    fun _ _ ↦ matchingObj_hom_ext W₁ T x fun v ↦ (hT v.obj.right).hom_ext _ _

/-- For an objectwise-terminal diagram `T : C ⥤ D`, `matchingMap W₁ T x` is an isomorphism. -/
theorem isIso_matchingMap_of_forall_isTerminal (W₁ : MorphismProperty C) {T : C ⥤ D}
    (hT : ∀ y : C, IsTerminal (T.obj y)) (x : C) [HasLimit (matchingDiagram W₁ T x)] :
    IsIso (matchingMap W₁ T x) := by
  let hTM := isTerminalMatchingObjOfForallIsTerminal W₁ hT x
  exact ⟨⟨(hT x).from _, (hT x).hom_ext _ _, hTM.hom_ext _ _⟩⟩

/-- For any morphism `τ : X ⟶ T` into an objectwise-terminal diagram `T : C ⥤ D`,
`relativeMatchingMap W₁ τ x` is arrow-isomorphic to `matchingMap W₁ X x`. -/
noncomputable def relativeMatchingArrowIsoOfForallIsTerminal (W₁ : MorphismProperty C)
    {X T : C ⥤ D} (hT : ∀ y : C, IsTerminal (T.obj y)) (τ : X ⟶ T) (x : C)
    [HasLimit (matchingDiagram W₁ X x)] [HasLimit (matchingDiagram W₁ T x)] [HasPullbacks D] :
    Arrow.mk (relativeMatchingMap W₁ τ x) ≅ Arrow.mk (matchingMap W₁ X x) := by
  have : IsIso (matchingMap W₁ T x) := isIso_matchingMap_of_forall_isTerminal W₁ hT x
  have : IsIso (pullback.fst (matchingObjMap W₁ τ x) (matchingMap W₁ T x)) := inferInstance
  exact Arrow.isoMk (Iso.refl (X.obj x))
    (asIso (pullback.fst (matchingObjMap W₁ τ x) (matchingMap W₁ T x)))
    (by dsimp; rw [Category.id_comp]; exact (relativeMatchingMap_fst W₁ τ x).symm)

/-- The domain component of `(relativeMatchingArrowIsoOfForallIsTerminal W₁ hT τ x).hom` is the
identity on `X.obj x`. -/
@[simp] lemma relativeMatchingArrowIsoOfForallIsTerminal_hom_left (W₁ : MorphismProperty C)
    {X T : C ⥤ D} (hT : ∀ y : C, IsTerminal (T.obj y)) (τ : X ⟶ T) (x : C)
    [HasLimit (matchingDiagram W₁ X x)] [HasLimit (matchingDiagram W₁ T x)] [HasPullbacks D] :
    (relativeMatchingArrowIsoOfForallIsTerminal W₁ hT τ x).hom.left = 𝟙 (X.obj x) := rfl

/-- The codomain component of `(relativeMatchingArrowIsoOfForallIsTerminal W₁ hT τ x).hom` is
`pullback.fst`. -/
@[simp] lemma relativeMatchingArrowIsoOfForallIsTerminal_hom_right (W₁ : MorphismProperty C)
    {X T : C ⥤ D} (hT : ∀ y : C, IsTerminal (T.obj y)) (τ : X ⟶ T) (x : C)
    [HasLimit (matchingDiagram W₁ X x)] [HasLimit (matchingDiagram W₁ T x)] [HasPullbacks D] :
    (relativeMatchingArrowIsoOfForallIsTerminal W₁ hT τ x).hom.right =
      pullback.fst (matchingObjMap W₁ τ x) (matchingMap W₁ T x) := rfl

/-- The domain component of `(relativeMatchingArrowIsoOfForallIsTerminal W₁ hT τ x).inv` is the
identity on `X.obj x`. -/
@[simp] lemma relativeMatchingArrowIsoOfForallIsTerminal_inv_left (W₁ : MorphismProperty C)
    {X T : C ⥤ D} (hT : ∀ y : C, IsTerminal (T.obj y)) (τ : X ⟶ T) (x : C)
    [HasLimit (matchingDiagram W₁ X x)] [HasLimit (matchingDiagram W₁ T x)] [HasPullbacks D] :
    (relativeMatchingArrowIsoOfForallIsTerminal W₁ hT τ x).inv.left = 𝟙 (X.obj x) := rfl

/-- For any isomorphism-invariant class `R : MorphismProperty D`, `terminal.from X : X ⟶ ⊤_ (C ⥤ D)`
belongs to `reedyRight W₁ R` if and only if `matchingMap W₁ X x ∈ R` for every `x : C`. -/
theorem reedyRight_terminal_from_iff (W₁ : MorphismProperty C) (R : MorphismProperty D)
    [R.RespectsIso] [HasTerminal D] [∀ x : C, HasLimitsOfShape (MatchingCategory W₁ x) D]
    [HasPullbacks D] (X : C ⥤ D) :
    reedyRight W₁ R (terminal.from X) ↔ ∀ x : C, R (matchingMap W₁ X x) :=
  forall_congr' fun x ↦ R.arrow_mk_iso_iff
    (relativeMatchingArrowIsoOfForallIsTerminal W₁
      (fun y ↦ terminalIsTerminal.isTerminalObj ((evaluation C D).obj y)) (terminal.from X) x)

/-- Reedy fibrant characterization: when `C ⥤ D` carries Reedy fibrations
`reedyRight W₁ (fibrations D)`, `IsFibrant X ↔ ∀ x : C, Fibration (matchingMap W₁ X x)`. -/
theorem isFibrant_reedy_iff (W₁ : MorphismProperty C) [CategoryWithFibrations D]
    [(fibrations D).RespectsIso] [HasTerminal D]
    [∀ x : C, HasLimitsOfShape (MatchingCategory W₁ x) D] [HasPullbacks D]
    [CategoryWithFibrations (C ⥤ D)]
    (hfib : fibrations (C ⥤ D) = reedyRight W₁ (fibrations D) := by rfl) (X : C ⥤ D) :
    IsFibrant X ↔ ∀ x : C, Fibration (matchingMap W₁ X x) := by
  simp only [fibration_iff, hfib, reedyRight_terminal_from_iff]

/-- Direct constant-diagram fibration preservation (`W₁ = MorphismProperty.identities C`). -/
theorem const_map_reedy_fibration_of_eq_identities {W₁ : MorphismProperty C}
    (hW₁ : W₁ = MorphismProperty.identities C) [CategoryWithFibrations D]
    [(fibrations D).RespectsIso] [∀ x : C, HasLimitsOfShape (MatchingCategory W₁ x) D]
    [HasPullbacks D] {U V : D} (q : U ⟶ V) [hq : Fibration q] :
    reedyRight W₁ (fibrations D) ((Functor.const C).map q) :=
  const_map_mem_reedyRight_of_eq_identities hW₁ hq.mem

/-- Direct constant-diagram trivial-fibration preservation (`W₁ = MorphismProperty.identities C`).
-/
theorem const_map_reedy_trivialFibration_of_eq_identities {W₁ : MorphismProperty C}
    (hW₁ : W₁ = MorphismProperty.identities C) [ModelCategory D]
    [∀ x : C, HasLimitsOfShape (MatchingCategory W₁ x) D]
    {U V : D} (q : U ⟶ V) [Fibration q] [WeakEquivalence q] :
    reedyRight W₁ (trivialFibrations D) ((Functor.const C).map q) :=
  const_map_mem_reedyRight_of_eq_identities hW₁ (mem_trivialFibrations q)

/-- Inverse constant-diagram cofibration preservation (`W₂ = MorphismProperty.identities C`). -/
theorem const_map_reedy_cofibration_of_eq_identities {W₂ : MorphismProperty C}
    (hW₂ : W₂ = MorphismProperty.identities C) [CategoryWithCofibrations D]
    [(cofibrations D).RespectsIso] [∀ x : C, HasColimitsOfShape (LatchingCategory W₂ x) D]
    [HasPushouts D] {U V : D} (j : U ⟶ V) [hj : Cofibration j] :
    reedyLeft W₂ (cofibrations D) ((Functor.const C).map j) :=
  const_map_mem_reedyLeft_of_eq_identities hW₂ hj.mem

/-- Inverse constant-diagram trivial-cofibration preservation
(`W₂ = MorphismProperty.identities C`). -/
theorem const_map_reedy_trivialCofibration_of_eq_identities {W₂ : MorphismProperty C}
    (hW₂ : W₂ = MorphismProperty.identities C) [ModelCategory D]
    [∀ x : C, HasColimitsOfShape (LatchingCategory W₂ x) D]
    {U V : D} (j : U ⟶ V) [Cofibration j] [WeakEquivalence j] :
    reedyLeft W₂ (trivialCofibrations D) ((Functor.const C).map j) :=
  const_map_mem_reedyLeft_of_eq_identities hW₂ (mem_trivialCofibrations j)

namespace ReedyStructure

section LeftDuality

variable {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
  {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
  [ModelCategory D] [∀ x : C, HasColimitsOfShape (LatchingCategory W₂ x) D]

/-- Every Reedy cofibrant diagram `A : C ⥤ D` has cofibrant components `A.obj x` at every `x : C`.
-/
theorem isCofibrant_obj_of_reedy (r : ReedyStructure W₁ W₂ α) [CategoryWithCofibrations (C ⥤ D)]
    (hcof : cofibrations (C ⥤ D) = reedyLeft W₂ (cofibrations D) := by rfl)
    (A : C ⥤ D) [hA : IsCofibrant A] (x : C) : IsCofibrant (A.obj x) :=
  (isCofibrant_iff_of_isInitial ((initial.to A).app x)
    (initialIsInitial.isInitialObj ((evaluation C D).obj x))).mpr
    ((cofibration_iff _).mpr (r.app_mem_of_reedyLeft (R := trivialFibrations D) (hcof ▸ hA.mem) x))

/-- Every Reedy cofibrant diagram `A : C ⥤ D` has cofibrant latching objects `latchingObj W₂ A x`
at every `x : C`. -/
theorem isCofibrant_latchingObj_of_reedy (r : ReedyStructure W₁ W₂ α)
    [CategoryWithCofibrations (C ⥤ D)]
    (hcof : cofibrations (C ⥤ D) = reedyLeft W₂ (cofibrations D) := by rfl)
    (A : C ⥤ D) [hA : IsCofibrant A] (x : C) : IsCofibrant (latchingObj W₂ A x) :=
  (isCofibrant_iff_of_isInitial (latchingObjMap W₂ (initial.to A) x)
    (isInitialLatchingObjOfForallIsInitial W₂
      (fun y ↦ initialIsInitial.isInitialObj ((evaluation C D).obj y)) x)).mpr
    ((cofibration_iff _).mpr
      (r.latchingObjMap_mem_of_reedyLeft (R := trivialFibrations D) (hcof ▸ hA.mem) x))

/-- Over a Reedy category with `W₁ = MorphismProperty.identities C`, `colim : (C ⥤ D) ⥤ D` sends
every Reedy cofibration `i` to a cofibration in `D`. -/
theorem colim_map_cofibration_of_reedy (r : ReedyStructure W₁ W₂ α)
    (hW₁ : W₁ = MorphismProperty.identities C) [HasColimitsOfShape C D] {A B : C ⥤ D} {i : A ⟶ B}
    (hi : reedyLeft W₂ (cofibrations D) i) : Cofibration (colim.map i) :=
  (cofibration_iff _).mpr (r.colimMap_mem_of_reedyLeft hW₁ (R := trivialFibrations D) hi)

/-- Over a Reedy category with `W₁ = MorphismProperty.identities C`, `colim : (C ⥤ D) ⥤ D` sends
every Reedy trivial cofibration to a trivial cofibration in `D`. -/
theorem colim_map_trivialCofibration_of_reedy (r : ReedyStructure W₁ W₂ α)
    (hW₁ : W₁ = MorphismProperty.identities C) [HasColimitsOfShape C D] {A B : C ⥤ D} {i : A ⟶ B}
    (hi : reedyLeft W₂ (cofibrations D) i) (hw : (weakEquivalences D).functorCategory C i) :
    Cofibration (colim.map i) ∧ WeakEquivalence (colim.map i) := by
  rw [← mem_trivialCofibrations_iff]
  exact r.colimMap_mem_of_reedyLeft hW₁ (R := fibrations D)
    ((r.mem_reedyLeft_trivialCofibrations_iff i).mpr ⟨hi, hw⟩)

end LeftDuality

section RightDuality

variable {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
  {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
  [ModelCategory D] [∀ x : C, HasLimitsOfShape (MatchingCategory W₁ x) D]

/-- Every Reedy fibrant diagram `X : C ⥤ D` has fibrant components `X.obj x` at every `x : C`. -/
theorem isFibrant_obj_of_reedy (r : ReedyStructure W₁ W₂ α) [CategoryWithFibrations (C ⥤ D)]
    (hfib : fibrations (C ⥤ D) = reedyRight W₁ (fibrations D) := by rfl)
    (X : C ⥤ D) [hX : IsFibrant X] (x : C) : IsFibrant (X.obj x) :=
  (isFibrant_iff_of_isTerminal ((terminal.from X).app x)
    (terminalIsTerminal.isTerminalObj ((evaluation C D).obj x))).mpr
    ((fibration_iff _).mpr (r.app_mem_of_reedyRight (L := trivialCofibrations D) (hfib ▸ hX.mem) x))

/-- Every Reedy fibrant diagram `X : C ⥤ D` has fibrant matching objects `matchingObj W₁ X x` at
every `x : C`. -/
theorem isFibrant_matchingObj_of_reedy (r : ReedyStructure W₁ W₂ α)
    [CategoryWithFibrations (C ⥤ D)]
    (hfib : fibrations (C ⥤ D) = reedyRight W₁ (fibrations D) := by rfl)
    (X : C ⥤ D) [hX : IsFibrant X] (x : C) : IsFibrant (matchingObj W₁ X x) :=
  (isFibrant_iff_of_isTerminal (matchingObjMap W₁ (terminal.from X) x)
    (isTerminalMatchingObjOfForallIsTerminal W₁
      (fun y ↦ terminalIsTerminal.isTerminalObj ((evaluation C D).obj y)) x)).mpr
    ((fibration_iff _).mpr
      (r.matchingObjMap_mem_of_reedyRight (L := trivialCofibrations D) (hfib ▸ hX.mem) x))

/-- Over a Reedy category with `W₂ = MorphismProperty.identities C`, `lim : (C ⥤ D) ⥤ D` sends
every Reedy fibration `p` to a fibration in `D`. -/
theorem lim_map_fibration_of_reedy (r : ReedyStructure W₁ W₂ α)
    (hW₂ : W₂ = MorphismProperty.identities C) [HasLimitsOfShape C D] {X Y : C ⥤ D} {p : X ⟶ Y}
    (hp : reedyRight W₁ (fibrations D) p) : Fibration (lim.map p) :=
  (fibration_iff _).mpr (r.limMap_mem_of_reedyRight hW₂ (L := trivialCofibrations D) hp)

/-- Over a Reedy category with `W₂ = MorphismProperty.identities C`, `lim : (C ⥤ D) ⥤ D` sends
every Reedy trivial fibration to a trivial fibration in `D`. -/
theorem lim_map_trivialFibration_of_reedy (r : ReedyStructure W₁ W₂ α)
    (hW₂ : W₂ = MorphismProperty.identities C) [HasLimitsOfShape C D] {X Y : C ⥤ D} {p : X ⟶ Y}
    (hp : reedyRight W₁ (fibrations D) p) (hw : (weakEquivalences D).functorCategory C p) :
    Fibration (lim.map p) ∧ WeakEquivalence (lim.map p) := by
  rw [← mem_trivialFibrations_iff]
  exact r.limMap_mem_of_reedyRight hW₂ (L := cofibrations D)
    ((r.mem_reedyRight_trivialFibrations_iff p).mpr ⟨hp, hw⟩)

end RightDuality

end ReedyStructure

section OneSidedAdjunctions

variable {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α] [ModelCategory D]

/-- For a direct structure `d : DirectStructure C α`, `colim` preserves Reedy cofibrations. -/
theorem DirectStructure.colim_map_cofibration (d : DirectStructure C α)
    [∀ x : C, HasColimitsOfShape (LatchingCategory (⊤ : MorphismProperty C) x) D]
    [HasColimitsOfShape C D] {A B : C ⥤ D} {i : A ⟶ B}
    (hi : reedyLeft (⊤ : MorphismProperty C) (cofibrations D) i) : Cofibration (colim.map i) :=
  d.toReedyStructure.colim_map_cofibration_of_reedy rfl hi

/-- For a direct structure `d : DirectStructure C α`, `colim` preserves Reedy trivial cofibrations.
-/
theorem DirectStructure.colim_map_trivialCofibration (d : DirectStructure C α)
    [∀ x : C, HasColimitsOfShape (LatchingCategory (⊤ : MorphismProperty C) x) D]
    [HasColimitsOfShape C D] {A B : C ⥤ D} {i : A ⟶ B}
    (hi : reedyLeft (⊤ : MorphismProperty C) (cofibrations D) i)
    (hw : (weakEquivalences D).functorCategory C i) :
    Cofibration (colim.map i) ∧ WeakEquivalence (colim.map i) :=
  d.toReedyStructure.colim_map_trivialCofibration_of_reedy rfl hi hw

/-- For an inverse structure `d : InverseStructure C α`, `lim` preserves Reedy fibrations. -/
theorem InverseStructure.lim_map_fibration (d : InverseStructure C α)
    [∀ x : C, HasLimitsOfShape (MatchingCategory (⊤ : MorphismProperty C) x) D]
    [HasLimitsOfShape C D] {X Y : C ⥤ D} {p : X ⟶ Y}
    (hp : reedyRight (⊤ : MorphismProperty C) (fibrations D) p) : Fibration (lim.map p) :=
  d.toReedyStructure.lim_map_fibration_of_reedy rfl hp

/-- For an inverse structure `d : InverseStructure C α`, `lim` preserves Reedy trivial fibrations.
-/
theorem InverseStructure.lim_map_trivialFibration (d : InverseStructure C α)
    [∀ x : C, HasLimitsOfShape (MatchingCategory (⊤ : MorphismProperty C) x) D]
    [HasLimitsOfShape C D] {X Y : C ⥤ D} {p : X ⟶ Y}
    (hp : reedyRight (⊤ : MorphismProperty C) (fibrations D) p)
    (hw : (weakEquivalences D).functorCategory C p) :
    Fibration (lim.map p) ∧ WeakEquivalence (lim.map p) :=
  d.toReedyStructure.lim_map_trivialFibration_of_reedy rfl hp hw

end OneSidedAdjunctions

end CofibrantFibrantAndAdjunctions

end HomotopicalAlgebra
