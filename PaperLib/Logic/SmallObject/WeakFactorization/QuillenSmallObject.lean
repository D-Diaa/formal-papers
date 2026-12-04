module

public import PaperLib.CategoryTheory.RegularCategory.LiftingProperties.CellularClosure
public import Mathlib.CategoryTheory.MorphismProperty.Comma

import PaperLib.CategoryTheory.RegularCategory.LiftingProperties.WeakFactorization
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.LiftingProperties.Basic
import Mathlib.CategoryTheory.LiftingProperties.Limits
import Mathlib.CategoryTheory.LiftingProperties.Over
import Mathlib.CategoryTheory.MorphismProperty.Factorization
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.MorphismProperty.RetractArgument
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting
import Mathlib.CategoryTheory.Types.Epimorphisms
import Mathlib.CategoryTheory.Types.Monomorphisms

/-!
# Quillen's Small-Object Argument, Retract Argument, and Weak Factorization Systems

This module presents a self-contained categorical development of diagonal lifting orthogonality,
saturated morphism classes, weak factorization systems, the retract argument, and Quillen's
countable and cardinal small-object argument on canonical `CategoryTheory` carriers.

## Main Declarations

1. **Diagonal Lifting Predicate (`HasLiftingPropertyPair`)**:
   - `HasLiftingPropertyPair` (with scoped infix notation `i ⧄ p`), `hasLiftingPropertyPair_def`,
     `hasLiftingPropertyPair_iff`, `hasLiftingPropertyPair_iff_commSq`,
     `hasLiftingPropertyPair_iff_arrow`, `hasLiftingPropertyPair_self_iff`,
     `hasLiftingPropertyPair_of_isIso_left`, `hasLiftingPropertyPair_of_isIso_right`,
     `hasLiftingPropertyPair_op_iff`, `hasLiftingPropertyPair_unop_iff`,
     `hasLiftingPropertyPair_iff_of_arrow_iso_left`,
     `hasLiftingPropertyPair_iff_of_arrow_iso_right`, `hasLiftingPropertyPair_iff_of_arrow_iso`,
     `hasLiftingPropertyPair_comp_left`, `hasLiftingPropertyPair_comp_right`,
     `hasLiftingPropertyPair_of_retract_left`, `hasLiftingPropertyPair_of_retract_right`,
     `hasLiftingPropertyPair_of_isPushout`, `hasLiftingPropertyPair_of_isPullback`,
     `hasLiftingPropertyPair_adjunction_iff`, `hasLiftingPropertyPair_of_isEquivalence_iff`,
     `mem_llp_iff_pair`, `mem_rlp_iff_pair`, `le_llp_iff_pair`, and `le_rlp_iff_pair`.

2. **Antitone Galois Connection and Cellularly Generated Classes**:
   - `llp_rlp_galoisConnection`, `le_llp_iff_le_rlp`, `llp_antitone`, `rlp_antitone`,
     `le_llp_rlp`, `le_rlp_llp`, `llp_rlp_monotone`, `rlp_llp_monotone`, `llp_rlp_llp`,
     `rlp_llp_rlp`, `llp_rlp_idempotent`, `rlp_llp_idempotent`, `llp_bot`, `rlp_bot`, `llp_top`,
     `rlp_top`, `llp_isomorphisms`, `rlp_isomorphisms`, `llp_sup`, `rlp_sup`, `llp_iSup`,
     `rlp_iSup`, `llp_op`, `rlp_op`, `llp_inf_rlp_llp`, `rlp_llp_inf_rlp`.
   - Cellular hull APIs on `relativeCellComplexes` and `cellularClosure`:
     `relativeCellComplexes_eq_transfiniteCompositions`,
     `cellularClosure_eq_retracts_relativeCellComplexes`, `le_relativeCellComplexes`,
     `relativeCellComplexes_le_cellularClosure`, `le_cellularClosure`,
     `relativeCellComplexes_le_llp_rlp`, `cellularClosure_le_llp_rlp`,
     `relativeCellComplexes_monotone`, `cellularClosure_monotone`, `rlp_relativeCellComplexes`,
     `rlp_cellularClosure`, `llp_rlp_cellularClosure`, `relativeCellComplexes_le_iff`,
     `cellularClosure_le_iff`, `isomorphisms_le_relativeCellComplexes`,
     `isomorphisms_le_cellularClosure`, `cellularClosure_bot`, `cellularClosure_isomorphisms`,
     and `cellularClosure_top`.

3. **Full Saturation Closure of `R.llp` and Dual Closure of `L.rlp`**:
   - `llp_saturated_pushout_transfinite_retract` together with `llp_of_isIso`, `llp_comp_mem`,
     `llp_of_isPushout`, `llp_of_retract`, and `llp_of_transfiniteCompositionOfShape`.
   - `rlp_saturated_pullback_product_retract` together with `rlp_of_isIso`, `rlp_comp_mem`,
     `rlp_of_isPullback`, and `rlp_of_retract`.

4. **Weak Factorization Systems (`WeakFactorizationSystem`)**:
   - `WeakFactorizationSystem`, `weakFactorizationSystem_def`, `weakFactorizationSystem_iff`,
     `weakFactorizationSystem_iff_llp_rlp`,
     `weakFactorizationSystem_iff_retract_lifting_factorization`,
     `WeakFactorizationSystem.mk_of_llp_rlp`, `WeakFactorizationSystem.mk'`,
     `WeakFactorizationSystem.unique_left`, `WeakFactorizationSystem.unique_right`,
     `WeakFactorizationSystem.left_le_iff_right_le`,
     `WeakFactorizationSystem.left_eq_iff_right_eq`,
     `WeakFactorizationSystem.inf_eq_isomorphisms`,
     `WeakFactorizationSystem.isIso_of_mem_left_of_mem_right`,
     `WeakFactorizationSystem.left_saturated_closure`,
     `WeakFactorizationSystem.right_saturated_closure`, `WeakFactorizationSystem.op`,
     `WeakFactorizationSystem.unop`, `WeakFactorizationSystem.over`,
     `WeakFactorizationSystem.under`, `weakFactorizationSystem_op_iff`,
     `weakFactorizationSystem_unop_iff`, `weakFactorizationSystem_isomorphisms_top`,
     `weakFactorizationSystem_top_isomorphisms`, `weakFactorizationSystem_map_iff`, and
     `weakFactorizationSystem_inverseImage_iff`.

5. **The Retract Argument (`retractArgument_weakFactorization`)**:
   - `retractArgument_left`, `retractArgument_right`, `retractArgument_left_of_pair`,
     `retractArgument_right_of_pair`, `llp_eq_retracts_of_le_llp_of_hasFactorization`,
     `rlp_eq_retracts_of_le_rlp_of_hasFactorization`, `retractArgument_weakFactorization`,
     `retractArgument_weakFactorization_dual`, `retractArgument_relativeCellComplexes_eq_retracts`,
     and `retractArgument_relativeCellComplexes_weakFactorization`.

6. **Quillen's Countable and Cardinal Small-Object Argument and `Type u` Witnesses**:
   - `smallObjectFunctorialFactorization`, `quillenSmallObjectArgument`,
     `quillenCardinalSmallObjectArgument`, `quillenCountableSmallObjectArgument`, and
     `weakFactorizationSystem_rightInduced_of_hasSmallObjectArgument`.
   - Concrete `Type u` instantiations and `[Nontrivial]` witnesses:
     `hasLiftingPropertyPair_mono_epi_type`,
     `hasFunctorialFactorization_monomorphisms_epimorphisms_type`,
     `weakFactorizationSystem_monomorphisms_epimorphisms_type`,
     `quillenSmallObjectArgument_finite_domains_type`,
     `quillenSmallObjectArgument_single_finite_type`,
     `exists_nontrivial_wfs_monomorphisms_epimorphisms_type`,
     `exists_nontrivial_single_cell_witness_type`,
     `not_weakFactorizationSystem_isomorphisms_self_type`,
     `not_weakFactorizationSystem_top_self_type`,
     `exists_nontrivial_not_weakFactorizationSystem_type`,
     `exists_nontrivial_not_mem_cellularClosure_type`, and
     `not_hasSmallObjectArgument_top_type`.

All results are proved under standard Lean axioms.
-/

public section

namespace Logic.GlivenkoSmallObjectTopo

universe w v v' u u'

open CategoryTheory CategoryTheory.Limits PaperLib.CategoryTheory
open scoped PaperLib.CategoryTheory.MorphismProperty

/-! ### Section 1: Diagonal Lifting Property (`HasLiftingPropertyPair`) -/

section DiagonalLifting

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- Canonical diagonal lifting predicate `i ⧄ p` asserting that morphism `i : A ⟶ B` has the left
lifting property with respect to `p : X ⟶ Y` (equivalently, `p` has the right lifting property
with respect to `i`). -/
@[expose] def HasLiftingPropertyPair {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y) : Prop :=
  HasLiftingProperty i p

/-- Scoped infix notation `i ⧄ p` for `HasLiftingPropertyPair i p`. -/
scoped infixl:50 " ⧄ " => HasLiftingPropertyPair

/-- Definitional unfolding of `HasLiftingPropertyPair`. -/
lemma hasLiftingPropertyPair_def {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y) :
    HasLiftingPropertyPair i p = HasLiftingProperty i p :=
  rfl

/-- Logical equivalence unfolding `HasLiftingPropertyPair i p` to `HasLiftingProperty i p`. -/
@[simp, grind =]
lemma hasLiftingPropertyPair_iff {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y) :
    HasLiftingPropertyPair i p ↔ HasLiftingProperty i p :=
  Iff.rfl

/-- Commutative-square characterization of `HasLiftingPropertyPair i p`. -/
theorem hasLiftingPropertyPair_iff_commSq {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y) :
    HasLiftingPropertyPair i p ↔ ∀ {f : A ⟶ X} {g : B ⟶ Y} (sq : CommSq f i p g), sq.HasLift :=
  ⟨fun h _ _ sq ↦ h.sq_hasLift sq, fun h ↦ ⟨h⟩⟩

/-- Arrow-category morphism characterization of `HasLiftingPropertyPair i p`. -/
theorem hasLiftingPropertyPair_iff_arrow {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y) :
    HasLiftingPropertyPair i p ↔
      ∀ (φ : Arrow.mk i ⟶ Arrow.mk p), Nonempty (Arrow.LiftStruct φ) := by
  rw [hasLiftingPropertyPair_iff, Arrow.hasLiftingProperty_iff]

/-- Self-lifting rigidity: a morphism lifts against itself if and only if it is an isomorphism. -/
theorem hasLiftingPropertyPair_self_iff {X Y : C} (f : X ⟶ Y) :
    HasLiftingPropertyPair f f ↔ IsIso f := by
  rw [hasLiftingPropertyPair_iff, PaperLib.CategoryTheory.hasLiftingProperty_self_iff]

/-- Every isomorphism has the left lifting property against every morphism. -/
theorem hasLiftingPropertyPair_of_isIso_left {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y) [IsIso i] :
    HasLiftingPropertyPair i p := by
  rw [hasLiftingPropertyPair_iff]
  infer_instance

/-- Every morphism has the left lifting property against every isomorphism. -/
theorem hasLiftingPropertyPair_of_isIso_right {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y) [IsIso p] :
    HasLiftingPropertyPair i p := by
  rw [hasLiftingPropertyPair_iff]
  infer_instance

/-- Opposite-category symmetry of diagonal lifting: `p.op ⧄ i.op` iff `i ⧄ p`. -/
theorem hasLiftingPropertyPair_op_iff {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y) :
    HasLiftingPropertyPair p.op i.op ↔ HasLiftingPropertyPair i p := by
  rw [hasLiftingPropertyPair_iff, hasLiftingPropertyPair_iff]
  exact HasLiftingProperty.iff_op.symm

/-- Opposite-category symmetry from `Cᵒᵖ` back to `C`: `p.unop ⧄ i.unop` iff `i ⧄ p`. -/
theorem hasLiftingPropertyPair_unop_iff {A B X Y : Cᵒᵖ} (i : A ⟶ B) (p : X ⟶ Y) :
    HasLiftingPropertyPair p.unop i.unop ↔ HasLiftingPropertyPair i p := by
  rw [hasLiftingPropertyPair_iff, hasLiftingPropertyPair_iff]
  exact (HasLiftingProperty.iff_unop i p).symm

/-- Left arrow-isomorphism transport for `HasLiftingPropertyPair`. -/
theorem hasLiftingPropertyPair_of_arrow_iso_left {A B A' B' X Y : C} {i : A ⟶ B} {i' : A' ⟶ B'}
    (e : Arrow.mk i ≅ Arrow.mk i') (p : X ⟶ Y) (h : HasLiftingPropertyPair i p) :
    HasLiftingPropertyPair i' p := by
  rw [hasLiftingPropertyPair_iff] at h ⊢
  exact HasLiftingProperty.of_arrow_iso_left e p

/-- Right arrow-isomorphism transport for `HasLiftingPropertyPair`. -/
theorem hasLiftingPropertyPair_of_arrow_iso_right {A B X Y X' Y' : C} (i : A ⟶ B) {p : X ⟶ Y}
    {p' : X' ⟶ Y'} (e : Arrow.mk p ≅ Arrow.mk p') (h : HasLiftingPropertyPair i p) :
    HasLiftingPropertyPair i p' := by
  rw [hasLiftingPropertyPair_iff] at h ⊢
  exact HasLiftingProperty.of_arrow_iso_right i e

/-- Invariance of `HasLiftingPropertyPair` under arrow isomorphism in the left variable. -/
theorem hasLiftingPropertyPair_iff_of_arrow_iso_left {A B A' B' X Y : C} {i : A ⟶ B}
    {i' : A' ⟶ B'} (e : Arrow.mk i ≅ Arrow.mk i') (p : X ⟶ Y) :
    HasLiftingPropertyPair i p ↔ HasLiftingPropertyPair i' p := by
  rw [hasLiftingPropertyPair_iff, hasLiftingPropertyPair_iff]
  exact HasLiftingProperty.iff_of_arrow_iso_left e p

/-- Invariance of `HasLiftingPropertyPair` under arrow isomorphism in the right variable. -/
theorem hasLiftingPropertyPair_iff_of_arrow_iso_right {A B X Y X' Y' : C} (i : A ⟶ B) {p : X ⟶ Y}
    {p' : X' ⟶ Y'} (e : Arrow.mk p ≅ Arrow.mk p') :
    HasLiftingPropertyPair i p ↔ HasLiftingPropertyPair i p' := by
  rw [hasLiftingPropertyPair_iff, hasLiftingPropertyPair_iff]
  exact HasLiftingProperty.iff_of_arrow_iso_right i e

/-- Simultaneous invariance of `HasLiftingPropertyPair` under arrow isomorphisms on both sides. -/
theorem hasLiftingPropertyPair_iff_of_arrow_iso {A B A' B' X Y X' Y' : C} {i : A ⟶ B}
    {i' : A' ⟶ B'} {p : X ⟶ Y} {p' : X' ⟶ Y'} (ei : Arrow.mk i ≅ Arrow.mk i')
    (ep : Arrow.mk p ≅ Arrow.mk p') :
    HasLiftingPropertyPair i p ↔ HasLiftingPropertyPair i' p' :=
  (hasLiftingPropertyPair_iff_of_arrow_iso_left ei p).trans
    (hasLiftingPropertyPair_iff_of_arrow_iso_right i' ep)

/-- Closure of `HasLiftingPropertyPair` under composition in the left argument. -/
theorem hasLiftingPropertyPair_comp_left {A B B' X Y : C} {i : A ⟶ B} {i' : B ⟶ B'} {p : X ⟶ Y}
    (h₁ : HasLiftingPropertyPair i p) (h₂ : HasLiftingPropertyPair i' p) :
    HasLiftingPropertyPair (i ≫ i') p := by
  rw [hasLiftingPropertyPair_iff] at h₁ h₂ ⊢
  infer_instance

/-- Closure of `HasLiftingPropertyPair` under composition in the right argument. -/
theorem hasLiftingPropertyPair_comp_right {A B X Y Y' : C} {i : A ⟶ B} {p : X ⟶ Y} {p' : Y ⟶ Y'}
    (h₁ : HasLiftingPropertyPair i p) (h₂ : HasLiftingPropertyPair i p') :
    HasLiftingPropertyPair i (p ≫ p') := by
  rw [hasLiftingPropertyPair_iff] at h₁ h₂ ⊢
  infer_instance

/-- Closure of `HasLiftingPropertyPair` under arrow retracts in the left argument. -/
theorem hasLiftingPropertyPair_of_retract_left {A B A' B' X Y : C} {i : A ⟶ B} {i' : A' ⟶ B'}
    {p : X ⟶ Y} (r : RetractArrow i' i) (h : HasLiftingPropertyPair i p) :
    HasLiftingPropertyPair i' p := by
  rw [hasLiftingPropertyPair_iff] at h ⊢
  exact r.leftLiftingProperty p

/-- Closure of `HasLiftingPropertyPair` under arrow retracts in the right argument. -/
theorem hasLiftingPropertyPair_of_retract_right {A B X Y X' Y' : C} {i : A ⟶ B} {p : X ⟶ Y}
    {p' : X' ⟶ Y'} (r : RetractArrow p' p) (h : HasLiftingPropertyPair i p) :
    HasLiftingPropertyPair i p' := by
  rw [hasLiftingPropertyPair_iff] at h ⊢
  exact r.rightLiftingProperty i

/-- Stability of `HasLiftingPropertyPair` under cobase change (pushout) in the left argument. -/
theorem hasLiftingPropertyPair_of_isPushout {A B A' B' X Y : C} {t : A ⟶ A'} {i : A ⟶ B}
    {i' : A' ⟶ B'} {b : B ⟶ B'} (hpo : IsPushout t i i' b) {p : X ⟶ Y}
    (h : HasLiftingPropertyPair i p) :
    HasLiftingPropertyPair i' p := by
  rw [hasLiftingPropertyPair_iff] at h ⊢
  exact hpo.hasLiftingProperty p

/-- Stability of `HasLiftingPropertyPair` under base change (pullback) in the right argument. -/
theorem hasLiftingPropertyPair_of_isPullback {A B X Y X' Y' : C} {i : A ⟶ B} {t : X' ⟶ X}
    {p' : X' ⟶ Y'} {p : X ⟶ Y} {b : Y' ⟶ Y} (hpb : IsPullback t p' p b)
    (h : HasLiftingPropertyPair i p) :
    HasLiftingPropertyPair i p' := by
  rw [hasLiftingPropertyPair_iff] at h ⊢
  exact hpb.hasLiftingProperty i

/-- Adjunction transfer of diagonal lifting: for `F ⊣ G`, `F.map i ⧄ p` iff `i ⧄ G.map p`. -/
theorem hasLiftingPropertyPair_adjunction_iff {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    {A B : C} {X Y : D} (i : A ⟶ B) (p : X ⟶ Y) :
    HasLiftingPropertyPair (F.map i) p ↔ HasLiftingPropertyPair i (G.map p) := by
  rw [hasLiftingPropertyPair_iff, hasLiftingPropertyPair_iff]
  exact adj.hasLiftingProperty_iff i p

/-- Equivalence invariance of diagonal lifting: for an equivalence `G : C ⥤ D`,
`G.map i ⧄ G.map p` iff `i ⧄ p`. -/
theorem hasLiftingPropertyPair_of_isEquivalence_iff (G : C ⥤ D) [G.IsEquivalence]
    {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y) :
    HasLiftingPropertyPair (G.map i) (G.map p) ↔ HasLiftingPropertyPair i p := by
  rw [hasLiftingPropertyPair_iff, hasLiftingPropertyPair_iff]
  exact G.hasLiftingProperty_iff_of_isEquivalence i p

/-- Left orthogonal characterization of `R.llp` in terms of `HasLiftingPropertyPair`. -/
theorem mem_llp_iff_pair {R : MorphismProperty C} {A B : C} {i : A ⟶ B} :
    R.llp i ↔ ∀ ⦃X Y : C⦄ (p : X ⟶ Y), R p → HasLiftingPropertyPair i p :=
  Iff.rfl

/-- Right orthogonal characterization of `L.rlp` in terms of `HasLiftingPropertyPair`. -/
theorem mem_rlp_iff_pair {L : MorphismProperty C} {X Y : C} {p : X ⟶ Y} :
    L.rlp p ↔ ∀ ⦃A B : C⦄ (i : A ⟶ B), L i → HasLiftingPropertyPair i p :=
  Iff.rfl

/-- Inclusion into `R.llp` characterized pairwise via `HasLiftingPropertyPair`. -/
theorem le_llp_iff_pair {L R : MorphismProperty C} :
    L ≤ R.llp ↔ ∀ ⦃A B X Y : C⦄ (i : A ⟶ B) (p : X ⟶ Y),
      L i → R p → HasLiftingPropertyPair i p :=
  ⟨fun h _ _ _ _ i p hi hp ↦ h i hi p hp, fun h _ _ i hi _ _ p hp ↦ h i p hi hp⟩

/-- Inclusion into `L.rlp` characterized pairwise via `HasLiftingPropertyPair`. -/
theorem le_rlp_iff_pair {L R : MorphismProperty C} :
    R ≤ L.rlp ↔ ∀ ⦃A B X Y : C⦄ (i : A ⟶ B) (p : X ⟶ Y),
      L i → R p → HasLiftingPropertyPair i p :=
  ⟨fun h _ _ _ _ i p hi hp ↦ h p hp i hi, fun h _ _ p hp _ _ i hi ↦ h i p hi hp⟩

end DiagonalLifting

/-! ### Section 2: Antitone Galois Connection and Cellularly Generated Classes -/

section GaloisAndCellular

variable {C : Type u} [Category.{v} C]

/-- Antitone Galois connection between `MorphismProperty.llp` and `MorphismProperty.rlp` on `C`. -/
theorem llp_rlp_galoisConnection :
    GaloisConnection
      (OrderDual.toDual (α := MorphismProperty C) ∘ MorphismProperty.llp)
      (MorphismProperty.rlp ∘ OrderDual.ofDual) :=
  MorphismProperty.gc_llp_rlp

/-- Adjointness law of the lifting Galois connection: `L ≤ R.llp ↔ R ≤ L.rlp`. -/
theorem le_llp_iff_le_rlp (L R : MorphismProperty C) : L ≤ R.llp ↔ R ≤ L.rlp :=
  MorphismProperty.le_llp_iff_le_rlp L R

/-- `MorphismProperty.llp` is antitone with respect to inclusion of morphism classes. -/
theorem llp_antitone : Antitone (MorphismProperty.llp : MorphismProperty C → _) :=
  MorphismProperty.antitone_llp

/-- `MorphismProperty.rlp` is antitone with respect to inclusion of morphism classes. -/
theorem rlp_antitone : Antitone (MorphismProperty.rlp : MorphismProperty C → _) :=
  MorphismProperty.antitone_rlp

/-- Extensivity of the left lifting closure operator `L ↦ L.rlp.llp`. -/
theorem le_llp_rlp (L : MorphismProperty C) : L ≤ L.rlp.llp :=
  L.le_llp_rlp

/-- Extensivity of the right lifting closure operator `R ↦ R.llp.rlp`. -/
theorem le_rlp_llp (R : MorphismProperty C) : R ≤ R.llp.rlp :=
  MorphismProperty.le_rlp_llp R

/-- Monotonicity of the left lifting closure operator `L ↦ L.rlp.llp`. -/
theorem llp_rlp_monotone :
    Monotone (fun L : MorphismProperty C ↦ L.rlp.llp) :=
  fun _ _ h ↦ llp_antitone (rlp_antitone h)

/-- Monotonicity of the right lifting closure operator `R ↦ R.llp.rlp`. -/
theorem rlp_llp_monotone :
    Monotone (fun R : MorphismProperty C ↦ R.llp.rlp) :=
  fun _ _ h ↦ rlp_antitone (llp_antitone h)

/-- Absorption law `R.llp.rlp.llp = R.llp`. -/
theorem llp_rlp_llp (R : MorphismProperty C) : R.llp.rlp.llp = R.llp :=
  R.llp_rlp_llp

/-- Absorption law `L.rlp.llp.rlp = L.rlp`. -/
theorem rlp_llp_rlp (L : MorphismProperty C) : L.rlp.llp.rlp = L.rlp :=
  L.rlp_llp_rlp

/-- Idempotence of the left lifting closure `L ↦ L.rlp.llp`. -/
theorem llp_rlp_idempotent (L : MorphismProperty C) : L.rlp.llp.rlp.llp = L.rlp.llp := by
  rw [MorphismProperty.rlp_llp_rlp]

/-- Idempotence of the right lifting closure `R ↦ R.llp.rlp`. -/
theorem rlp_llp_idempotent (R : MorphismProperty C) : R.llp.rlp.llp.rlp = R.llp.rlp := by
  rw [MorphismProperty.llp_rlp_llp]

/-- Extremal Galois identity: `(⊥ : MorphismProperty C).llp = ⊤`. -/
theorem llp_bot : (⊥ : MorphismProperty C).llp = ⊤ :=
  MorphismProperty.llp_bot

/-- Extremal Galois identity: `(⊥ : MorphismProperty C).rlp = ⊤`. -/
theorem rlp_bot : (⊥ : MorphismProperty C).rlp = ⊤ :=
  MorphismProperty.rlp_bot

/-- Extremal Galois identity: `(⊤ : MorphismProperty C).llp = isomorphisms C`. -/
theorem llp_top : (⊤ : MorphismProperty C).llp = MorphismProperty.isomorphisms C :=
  MorphismProperty.llp_top

/-- Extremal Galois identity: `(⊤ : MorphismProperty C).rlp = isomorphisms C`. -/
theorem rlp_top : (⊤ : MorphismProperty C).rlp = MorphismProperty.isomorphisms C :=
  MorphismProperty.rlp_top

/-- Extremal Galois identity: `(isomorphisms C).llp = ⊤`. -/
theorem llp_isomorphisms : (MorphismProperty.isomorphisms C).llp = ⊤ :=
  MorphismProperty.llp_isomorphisms

/-- Extremal Galois identity: `(isomorphisms C).rlp = ⊤`. -/
theorem rlp_isomorphisms : (MorphismProperty.isomorphisms C).rlp = ⊤ :=
  MorphismProperty.rlp_isomorphisms

/-- Binary join-to-meet law for `llp`. -/
theorem llp_sup (S T : MorphismProperty C) : (S ⊔ T).llp = S.llp ⊓ T.llp :=
  MorphismProperty.llp_sup S T

/-- Binary join-to-meet law for `rlp`. -/
theorem rlp_sup (S T : MorphismProperty C) : (S ⊔ T).rlp = S.rlp ⊓ T.rlp :=
  MorphismProperty.rlp_sup S T

/-- Indexed join-to-meet law for `llp`. -/
theorem llp_iSup {ι : Sort*} (T : ι → MorphismProperty C) : (⨆ i, T i).llp = ⨅ i, (T i).llp :=
  MorphismProperty.llp_iSup T

/-- Indexed join-to-meet law for `rlp`. -/
theorem rlp_iSup {ι : Sort*} (S : ι → MorphismProperty C) : (⨆ i, S i).rlp = ⨅ i, (S i).rlp :=
  MorphismProperty.gc_llp_rlp.u_iInf (f := fun i ↦ OrderDual.toDual (S i))

/-- Opposite-category duality for `llp`. -/
theorem llp_op (R : MorphismProperty C) : R.op.llp = R.rlp.op :=
  MorphismProperty.llp_op R

/-- Opposite-category duality for `rlp`. -/
theorem rlp_op (L : MorphismProperty C) : L.op.rlp = L.llp.op :=
  MorphismProperty.rlp_op L

/-- Diagonal intersection identity `R.llp ⊓ R.llp.rlp = isomorphisms C`. -/
theorem llp_inf_rlp_llp (R : MorphismProperty C) :
    R.llp ⊓ R.llp.rlp = MorphismProperty.isomorphisms C :=
  MorphismProperty.llp_inf_rlp_llp R

/-- Diagonal intersection identity `L.rlp.llp ⊓ L.rlp = isomorphisms C`. -/
theorem rlp_llp_inf_rlp (L : MorphismProperty C) :
    L.rlp.llp ⊓ L.rlp = MorphismProperty.isomorphisms C :=
  MorphismProperty.rlp_llp_inf_rlp L

/-- Expansion of `MorphismProperty.relativeCellComplexes` as `w`-transfinite compositions of
pushouts of `w`-coproducts of `I`. -/
theorem relativeCellComplexes_eq_transfiniteCompositions (I : MorphismProperty C) :
    MorphismProperty.relativeCellComplexes.{w} I =
      MorphismProperty.transfiniteCompositions.{w} (MorphismProperty.coproducts.{w} I).pushouts :=
  MorphismProperty.relativeCellComplexes_def.{w} I

/-- Expansion of `MorphismProperty.cellularClosure` as the arrow-retract closure of
`MorphismProperty.relativeCellComplexes`. -/
theorem cellularClosure_eq_retracts_relativeCellComplexes (I : MorphismProperty C) :
    MorphismProperty.cellularClosure.{w} I =
      (MorphismProperty.relativeCellComplexes.{w} I).retracts :=
  MorphismProperty.cellularClosure_def.{w} I

/-- Every generating morphism in `I` belongs to `relativeCellComplexes.{w} I`. -/
theorem le_relativeCellComplexes (I : MorphismProperty C) :
    I ≤ MorphismProperty.relativeCellComplexes.{w} I :=
  MorphismProperty.le_relativeCellComplexes.{w} I

/-- Every relative `I`-cell complex belongs to `cellularClosure.{w} I`. -/
theorem relativeCellComplexes_le_cellularClosure (I : MorphismProperty C) :
    MorphismProperty.relativeCellComplexes.{w} I ≤ MorphismProperty.cellularClosure.{w} I :=
  MorphismProperty.relativeCellComplexes_le_cellularClosure.{w} I

/-- Every generating morphism in `I` belongs to `cellularClosure.{w} I`. -/
theorem le_cellularClosure (I : MorphismProperty C) :
    I ≤ MorphismProperty.cellularClosure.{w} I :=
  MorphismProperty.le_cellularClosure.{w} I

/-- Every relative `I`-cell complex has the left lifting property against `I.rlp`. -/
theorem relativeCellComplexes_le_llp_rlp (I : MorphismProperty C) :
    MorphismProperty.relativeCellComplexes.{w} I ≤ I.rlp.llp :=
  MorphismProperty.relativeCellComplexes_le_llp_rlp.{w} I

/-- Every morphism in `cellularClosure.{w} I` has the left lifting property against `I.rlp`. -/
theorem cellularClosure_le_llp_rlp (I : MorphismProperty C) :
    MorphismProperty.cellularClosure.{w} I ≤ I.rlp.llp :=
  MorphismProperty.cellularClosure_le_llp_rlp.{w} I

/-- Monotonicity of `relativeCellComplexes.{w}`. -/
theorem relativeCellComplexes_monotone :
    Monotone (MorphismProperty.relativeCellComplexes.{w} (C := C)) :=
  MorphismProperty.relativeCellComplexes_monotone.{w}

/-- Monotonicity of `cellularClosure.{w}`. -/
theorem cellularClosure_monotone :
    Monotone (MorphismProperty.cellularClosure.{w} (C := C)) :=
  MorphismProperty.cellularClosure_monotone.{w}

/-- Passing to relative `I`-cell complexes leaves `I.rlp` invariant. -/
theorem rlp_relativeCellComplexes (I : MorphismProperty C) :
    (MorphismProperty.relativeCellComplexes.{w} I).rlp = I.rlp :=
  MorphismProperty.rlp_relativeCellComplexes.{w} I

/-- Passing to `cellularClosure.{w} I` leaves `I.rlp` invariant. -/
theorem rlp_cellularClosure (I : MorphismProperty C) :
    (MorphismProperty.cellularClosure.{w} I).rlp = I.rlp :=
  MorphismProperty.rlp_cellularClosure.{w} I

/-- Passing to `cellularClosure.{w} I` leaves `I.rlp.llp` invariant. -/
theorem llp_rlp_cellularClosure (I : MorphismProperty C) :
    (MorphismProperty.cellularClosure.{w} I).rlp.llp = I.rlp.llp :=
  MorphismProperty.llp_rlp_cellularClosure.{w} I

/-- Least-hull characterization of `relativeCellComplexes.{w} I`. -/
theorem relativeCellComplexes_le_iff {I W : MorphismProperty C}
    [MorphismProperty.IsStableUnderCoproducts.{w} W] [W.IsStableUnderCobaseChange]
    [MorphismProperty.IsStableUnderTransfiniteComposition.{w} W] :
    MorphismProperty.relativeCellComplexes.{w} I ≤ W ↔ I ≤ W :=
  MorphismProperty.relativeCellComplexes_le_iff.{w}

/-- Least-hull characterization of `cellularClosure.{w} I`. -/
theorem cellularClosure_le_iff {I W : MorphismProperty C}
    [MorphismProperty.IsStableUnderCoproducts.{w} W] [W.IsStableUnderCobaseChange]
    [MorphismProperty.IsStableUnderTransfiniteComposition.{w} W] [W.IsStableUnderRetracts] :
    MorphismProperty.cellularClosure.{w} I ≤ W ↔ I ≤ W :=
  MorphismProperty.cellularClosure_le_iff.{w}

/-- Every isomorphism lies in `relativeCellComplexes.{w} I`. -/
theorem isomorphisms_le_relativeCellComplexes (I : MorphismProperty C) :
    MorphismProperty.isomorphisms C ≤ MorphismProperty.relativeCellComplexes.{w} I :=
  MorphismProperty.isomorphisms_le_relativeCellComplexes.{w} I

/-- Every isomorphism lies in `cellularClosure.{w} I`. -/
theorem isomorphisms_le_cellularClosure (I : MorphismProperty C) :
    MorphismProperty.isomorphisms C ≤ MorphismProperty.cellularClosure.{w} I :=
  MorphismProperty.isomorphisms_le_cellularClosure.{w} I

/-- Boundary evaluation: `cellularClosure.{w} ⊥ = isomorphisms C`. -/
theorem cellularClosure_bot :
    MorphismProperty.cellularClosure.{w} (⊥ : MorphismProperty C) =
      MorphismProperty.isomorphisms C :=
  MorphismProperty.cellularClosure_bot.{w}

/-- Boundary evaluation: `cellularClosure.{w} (isomorphisms C) = isomorphisms C`. -/
theorem cellularClosure_isomorphisms :
    MorphismProperty.cellularClosure.{w} (MorphismProperty.isomorphisms C) =
      MorphismProperty.isomorphisms C :=
  MorphismProperty.cellularClosure_isomorphisms.{w}

/-- Boundary evaluation: `cellularClosure.{w} ⊤ = ⊤`. -/
theorem cellularClosure_top :
    MorphismProperty.cellularClosure.{w} (⊤ : MorphismProperty C) = ⊤ :=
  MorphismProperty.cellularClosure_top.{w}

end GaloisAndCellular

/-! ### Section 3: Saturation Closure of `R.llp` and Dual Closure of `L.rlp` -/

section SaturationClosure

variable {C : Type u} [Category.{v} C]

/-- Full saturation closure theorem for left orthogonal classes `R.llp`: for every morphism class
`R : MorphismProperty C`, its left orthogonal `R.llp` contains all isomorphisms, respects arrow
isomorphisms, is multiplicative (contains identities and is closed under composition), and is
stable under `w`-coproducts, cobase-change pushouts, `w`-transfinite compositions, and arrow
retracts. -/
theorem llp_saturated_pushout_transfinite_retract (R : MorphismProperty C) :
    MorphismProperty.isomorphisms C ≤ R.llp ∧
      R.llp.RespectsIso ∧
      R.llp.IsMultiplicative ∧
      MorphismProperty.IsStableUnderCoproducts.{w} R.llp ∧
      R.llp.IsStableUnderCobaseChange ∧
      MorphismProperty.IsStableUnderTransfiniteComposition.{w} R.llp ∧
      R.llp.IsStableUnderRetracts :=
  ⟨MorphismProperty.isomorphisms_le_llp R,
   inferInstance,
   inferInstance,
   inferInstance,
   inferInstance,
   inferInstance,
   inferInstance⟩

/-- Explicit isomorphism closure of `R.llp`. -/
theorem llp_of_isIso (R : MorphismProperty C) {A B : C} (i : A ⟶ B) [IsIso i] :
    R.llp i :=
  R.llp_of_isIso i

/-- Explicit composition closure of `R.llp`. -/
theorem llp_comp_mem (R : MorphismProperty C) {A B B' : C} {i : A ⟶ B} {i' : B ⟶ B'}
    (hi : R.llp i) (hi' : R.llp i') : R.llp (i ≫ i') :=
  R.llp.comp_mem i i' hi hi'

/-- Explicit pushout (cobase-change) closure of `R.llp`. -/
theorem llp_of_isPushout (R : MorphismProperty C) {A B A' B' : C} {t : A ⟶ A'} {i : A ⟶ B}
    {i' : A' ⟶ B'} {b : B ⟶ B'} (hpo : IsPushout t i i' b) (hi : R.llp i) :
    R.llp i' :=
  MorphismProperty.of_isPushout hpo hi

/-- Explicit arrow-retract closure of `R.llp`. -/
theorem llp_of_retract (R : MorphismProperty C) {A B A' B' : C} {i : A ⟶ B} {i' : A' ⟶ B'}
    (r : RetractArrow i' i) (hi : R.llp i) : R.llp i' :=
  MorphismProperty.of_retract r hi

/-- Explicit transfinite-composition closure of `R.llp` for any well-ordered shape `J : Type w`. -/
theorem llp_of_transfiniteCompositionOfShape (R : MorphismProperty C) (J : Type w)
    [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J] {X Y : C} {f : X ⟶ Y}
    (hf : R.llp.TransfiniteCompositionOfShape J f) : R.llp f :=
  MorphismProperty.transfiniteCompositionsOfShape_le R.llp J f hf.mem

/-- Dual saturation closure theorem for right orthogonal classes `L.rlp`: for every morphism class
`L : MorphismProperty C`, its right orthogonal `L.rlp` contains all isomorphisms, respects arrow
isomorphisms, is multiplicative (contains identities and is closed under composition), and is
stable under products of arbitrary shape `J : Type w`, base-change pullbacks, and arrow retracts. -/
theorem rlp_saturated_pullback_product_retract (L : MorphismProperty C) :
    MorphismProperty.isomorphisms C ≤ L.rlp ∧
      L.rlp.RespectsIso ∧
      L.rlp.IsMultiplicative ∧
      (∀ (J : Type w), L.rlp.IsStableUnderProductsOfShape J) ∧
      L.rlp.IsStableUnderBaseChange ∧
      L.rlp.IsStableUnderRetracts :=
  ⟨MorphismProperty.isomorphisms_le_rlp L,
   inferInstance,
   inferInstance,
   fun _ ↦ inferInstance,
   inferInstance,
   inferInstance⟩

/-- Explicit isomorphism closure of `L.rlp`. -/
theorem rlp_of_isIso (L : MorphismProperty C) {X Y : C} (p : X ⟶ Y) [IsIso p] :
    L.rlp p :=
  L.rlp_of_isIso p

/-- Explicit composition closure of `L.rlp`. -/
theorem rlp_comp_mem (L : MorphismProperty C) {X Y Y' : C} {p : X ⟶ Y} {p' : Y ⟶ Y'}
    (hp : L.rlp p) (hp' : L.rlp p') : L.rlp (p ≫ p') :=
  L.rlp.comp_mem p p' hp hp'

/-- Explicit pullback (base-change) closure of `L.rlp`. -/
theorem rlp_of_isPullback (L : MorphismProperty C) {X Y X' Y' : C} {t : X' ⟶ X} {p' : X' ⟶ Y'}
    {p : X ⟶ Y} {b : Y' ⟶ Y} (hpb : IsPullback t p' p b) (hp : L.rlp p) :
    L.rlp p' :=
  MorphismProperty.of_isPullback hpb hp

/-- Explicit arrow-retract closure of `L.rlp`. -/
theorem rlp_of_retract (L : MorphismProperty C) {X Y X' Y' : C} {p : X ⟶ Y} {p' : X' ⟶ Y'}
    (r : RetractArrow p' p) (hp : L.rlp p) : L.rlp p' :=
  MorphismProperty.of_retract r hp

end SaturationClosure

/-! ### Section 4: Weak Factorization Systems (`WeakFactorizationSystem`) -/

section WeakFactorizationSystems

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- Canonical weak factorization system predicate on a pair `(L, R)` of morphism classes in `C`,
asserting `L = R.llp`, `R = L.rlp`, and `MorphismProperty.HasFactorization L R`. -/
@[expose] def WeakFactorizationSystem (L R : MorphismProperty C) : Prop :=
  MorphismProperty.IsWeakFactorizationSystem L R

/-- Definitional unfolding of `WeakFactorizationSystem`. -/
lemma weakFactorizationSystem_def (L R : MorphismProperty C) :
    WeakFactorizationSystem L R = MorphismProperty.IsWeakFactorizationSystem L R :=
  rfl

/-- Logical equivalence unfolding `WeakFactorizationSystem L R` to
`MorphismProperty.IsWeakFactorizationSystem L R`. -/
@[simp, grind =]
lemma weakFactorizationSystem_iff (L R : MorphismProperty C) :
    WeakFactorizationSystem L R ↔ MorphismProperty.IsWeakFactorizationSystem L R :=
  Iff.rfl

/-- Galois fixed-point characterization of `WeakFactorizationSystem L R`. -/
theorem weakFactorizationSystem_iff_llp_rlp (L R : MorphismProperty C) :
    WeakFactorizationSystem L R ↔
      R.llp = L ∧ L.rlp = R ∧ MorphismProperty.HasFactorization L R := by
  rw [weakFactorizationSystem_iff, MorphismProperty.isWeakFactorizationSystem_iff_llp_rlp]

/-- Retract-stability, lifting, and factorization characterization of
`WeakFactorizationSystem L R`. -/
theorem weakFactorizationSystem_iff_retract_lifting_factorization (L R : MorphismProperty C) :
    WeakFactorizationSystem L R ↔
      L.IsStableUnderRetracts ∧ R.IsStableUnderRetracts ∧
        (∀ ⦃A B X Y : C⦄ (i : A ⟶ B) (p : X ⟶ Y),
          L i → R p → HasLiftingPropertyPair i p) ∧
        MorphismProperty.HasFactorization L R := by
  rw [weakFactorizationSystem_iff, MorphismProperty.isWeakFactorizationSystem_iff]
  rfl

namespace WeakFactorizationSystem

/-- Constructs `WeakFactorizationSystem L R` from `HasFactorization L R` and the Galois identities
`R.llp = L` and `L.rlp = R`. -/
theorem mk_of_llp_rlp {L R : MorphismProperty C} [MorphismProperty.HasFactorization L R]
    (hL : R.llp = L) (hR : L.rlp = R) :
    WeakFactorizationSystem L R :=
  (weakFactorizationSystem_iff_llp_rlp L R).mpr ⟨hL, hR, inferInstance⟩

/-- Constructs `WeakFactorizationSystem L R` from factorization, retract stability of `L` and `R`,
and mutual diagonal lifting between `L` and `R`. -/
theorem mk' {L R : MorphismProperty C} [MorphismProperty.HasFactorization L R]
    [L.IsStableUnderRetracts] [R.IsStableUnderRetracts]
    (hlift : ∀ ⦃A B X Y : C⦄ (i : A ⟶ B) (p : X ⟶ Y),
      L i → R p → HasLiftingPropertyPair i p) :
    WeakFactorizationSystem L R :=
  MorphismProperty.IsWeakFactorizationSystem.mk' L R fun i p hi hp ↦ hlift i p hi hp

/-- In a weak factorization system `(L, R)`, the right class equals `L.rlp`. -/
theorem rlp_eq {L R : MorphismProperty C} (h : WeakFactorizationSystem L R) :
    L.rlp = R :=
  h.rlp

/-- In a weak factorization system `(L, R)`, the left class equals `R.llp`. -/
theorem llp_eq {L R : MorphismProperty C} (h : WeakFactorizationSystem L R) :
    R.llp = L :=
  h.llp

/-- Every weak factorization system `(L, R)` admits `(L, R)`-factorizations of all morphisms. -/
theorem hasFactorization {L R : MorphismProperty C} (h : WeakFactorizationSystem L R) :
    MorphismProperty.HasFactorization L R :=
  @MorphismProperty.IsWeakFactorizationSystem.hasFactorization C _ L R h

/-- Every morphism in `L` lifts on the left against every morphism in `R` in a WFS `(L, R)`. -/
theorem hasLiftingPropertyPair {L R : MorphismProperty C} (h : WeakFactorizationSystem L R)
    {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y) (hi : L i) (hp : R p) :
    HasLiftingPropertyPair i p :=
  @MorphismProperty.hasLiftingProperty_of_wfs C _ L R h _ _ _ _ i p hi hp

/-- Uniqueness of the right class in a weak factorization system: `L` uniquely determines `R`. -/
theorem unique_right {L R₁ R₂ : MorphismProperty C}
    (h₁ : WeakFactorizationSystem L R₁) (h₂ : WeakFactorizationSystem L R₂) :
    R₁ = R₂ :=
  h₁.rlp.symm.trans h₂.rlp

/-- Uniqueness of the left class in a weak factorization system: `R` uniquely determines `L`. -/
theorem unique_left {L₁ L₂ R : MorphismProperty C}
    (h₁ : WeakFactorizationSystem L₁ R) (h₂ : WeakFactorizationSystem L₂ R) :
    L₁ = L₂ :=
  h₁.llp.symm.trans h₂.llp

/-- Order reversal between left and right classes of two weak factorization systems on `C`. -/
theorem left_le_iff_right_le {L₁ R₁ L₂ R₂ : MorphismProperty C}
    (h₁ : WeakFactorizationSystem L₁ R₁) (h₂ : WeakFactorizationSystem L₂ R₂) :
    L₁ ≤ L₂ ↔ R₂ ≤ R₁ :=
  @MorphismProperty.IsWeakFactorizationSystem.left_le_iff_right_le C _ L₁ R₁ L₂ R₂ h₁ h₂

/-- Mutual determination: two weak factorization systems agree on the left iff they agree on the
right. -/
theorem left_eq_iff_right_eq {L₁ R₁ L₂ R₂ : MorphismProperty C}
    (h₁ : WeakFactorizationSystem L₁ R₁) (h₂ : WeakFactorizationSystem L₂ R₂) :
    L₁ = L₂ ↔ R₁ = R₂ :=
  @MorphismProperty.IsWeakFactorizationSystem.left_eq_iff_right_eq C _ L₁ R₁ L₂ R₂ h₁ h₂

/-- The intersection of the left and right classes of a weak factorization system is
`isomorphisms C`. -/
theorem inf_eq_isomorphisms {L R : MorphismProperty C} (h : WeakFactorizationSystem L R) :
    L ⊓ R = MorphismProperty.isomorphisms C :=
  @MorphismProperty.inf_eq_isomorphisms_of_isWeakFactorizationSystem C _ L R h

/-- Any morphism belonging to both classes of a weak factorization system is an isomorphism. -/
theorem isIso_of_mem_left_of_mem_right {L R : MorphismProperty C}
    (h : WeakFactorizationSystem L R) {X Y : C} {f : X ⟶ Y} (hL : L f) (hR : R f) :
    IsIso f :=
  @MorphismProperty.IsWeakFactorizationSystem.isIso_of_mem_left_of_mem_right
    C _ L R h X Y f hL hR

/-- The left class `L` of a weak factorization system `(L, R)` enjoys full left saturation. -/
theorem left_saturated_closure {L R : MorphismProperty C} (h : WeakFactorizationSystem L R) :
    MorphismProperty.isomorphisms C ≤ L ∧
      L.RespectsIso ∧
      L.IsMultiplicative ∧
      MorphismProperty.IsStableUnderCoproducts.{w} L ∧
      L.IsStableUnderCobaseChange ∧
      MorphismProperty.IsStableUnderTransfiniteComposition.{w} L ∧
      L.IsStableUnderRetracts := by
  rw [← h.llp]
  exact llp_saturated_pushout_transfinite_retract.{w} R

/-- The right class `R` of a weak factorization system `(L, R)` enjoys full right saturation. -/
theorem right_saturated_closure {L R : MorphismProperty C} (h : WeakFactorizationSystem L R) :
    MorphismProperty.isomorphisms C ≤ R ∧
      R.RespectsIso ∧
      R.IsMultiplicative ∧
      (∀ (J : Type w), R.IsStableUnderProductsOfShape J) ∧
      R.IsStableUnderBaseChange ∧
      R.IsStableUnderRetracts := by
  rw [← h.rlp]
  exact rlp_saturated_pullback_product_retract.{w} L

/-- Opposite-category duality: `(L, R)` on `C` dualizes to `(R.op, L.op)` on `Cᵒᵖ`. -/
theorem op {L R : MorphismProperty C} (h : WeakFactorizationSystem L R) :
    WeakFactorizationSystem R.op L.op :=
  @MorphismProperty.IsWeakFactorizationSystem.op C _ L R h

/-- Opposite-category duality from `Cᵒᵖ` back to `C`: `(L, R)` on `Cᵒᵖ` gives `(R.unop, L.unop)`. -/
theorem unop {L R : MorphismProperty Cᵒᵖ} (h : WeakFactorizationSystem L R) :
    WeakFactorizationSystem R.unop L.unop :=
  @MorphismProperty.IsWeakFactorizationSystem.unop C _ L R h

/-- Slice-category transfer: a WFS `(L, R)` on `C` induces `(L.over, R.over)` on `Over S`. -/
theorem over {L R : MorphismProperty C} (h : WeakFactorizationSystem L R) (S : C) :
    WeakFactorizationSystem (MorphismProperty.over L (X := S))
      (MorphismProperty.over R (X := S)) :=
  @MorphismProperty.IsWeakFactorizationSystem.over C _ L R h S

/-- Coslice-category transfer: a WFS `(L, R)` on `C` induces `(L.under, R.under)` on `Under S`. -/
theorem under {L R : MorphismProperty C} (h : WeakFactorizationSystem L R) (S : C) :
    WeakFactorizationSystem (MorphismProperty.under L (X := S))
      (MorphismProperty.under R (X := S)) :=
  @MorphismProperty.IsWeakFactorizationSystem.under C _ L R h S

end WeakFactorizationSystem

/-- Opposite-category equivalence for weak factorization systems. -/
theorem weakFactorizationSystem_op_iff (L R : MorphismProperty C) :
    WeakFactorizationSystem R.op L.op ↔ WeakFactorizationSystem L R := by
  rw [weakFactorizationSystem_iff, weakFactorizationSystem_iff]
  exact MorphismProperty.isWeakFactorizationSystem_op_iff

/-- Opposite-category equivalence from `Cᵒᵖ` to `C` for weak factorization systems. -/
theorem weakFactorizationSystem_unop_iff (L R : MorphismProperty Cᵒᵖ) :
    WeakFactorizationSystem R.unop L.unop ↔ WeakFactorizationSystem L R := by
  rw [weakFactorizationSystem_iff, weakFactorizationSystem_iff]
  exact MorphismProperty.isWeakFactorizationSystem_unop_iff

/-- Trivial extremal weak factorization system `(isomorphisms C, ⊤)`. -/
theorem weakFactorizationSystem_isomorphisms_top :
    WeakFactorizationSystem (MorphismProperty.isomorphisms C) (⊤ : MorphismProperty C) :=
  MorphismProperty.isWeakFactorizationSystem_isomorphisms_top C

/-- Trivial extremal weak factorization system `(⊤, isomorphisms C)`. -/
theorem weakFactorizationSystem_top_isomorphisms :
    WeakFactorizationSystem (⊤ : MorphismProperty C) (MorphismProperty.isomorphisms C) :=
  MorphismProperty.isWeakFactorizationSystem_top_isomorphisms C

/-- Transfer of weak factorization systems along the essential arrow image of an equivalence. -/
theorem weakFactorizationSystem_map_iff (L R : MorphismProperty C)
    [L.RespectsIso] [R.RespectsIso] (E : C ⥤ D) [E.IsEquivalence] :
    WeakFactorizationSystem (L.map E) (R.map E) ↔ WeakFactorizationSystem L R := by
  rw [weakFactorizationSystem_iff, weakFactorizationSystem_iff]
  exact MorphismProperty.isWeakFactorizationSystem_map_iff L R E

/-- Transfer of weak factorization systems along the inverse image of an equivalence. -/
theorem weakFactorizationSystem_inverseImage_iff (L R : MorphismProperty D)
    [L.RespectsIso] [R.RespectsIso] (E : C ⥤ D) [E.IsEquivalence] :
    WeakFactorizationSystem (L.inverseImage E) (R.inverseImage E) ↔
      WeakFactorizationSystem L R := by
  rw [weakFactorizationSystem_iff, weakFactorizationSystem_iff]
  exact MorphismProperty.isWeakFactorizationSystem_inverseImage_iff L R E

end WeakFactorizationSystems

/-! ### Section 5: The Retract Argument (`retractArgument_weakFactorization`) -/

section RetractArgument

variable {C : Type u} [Category.{v} C]

/-- Direct left Retract Argument: if `f = i ≫ p` and `f` has the left lifting property against `p`,
then `f` is an arrow retract of `i`. -/
theorem retractArgument_left {X Y Z : C} {f : X ⟶ Z} {i : X ⟶ Y} {p : Y ⟶ Z}
    (hfac : f = i ≫ p) [HasLiftingProperty f p] :
    Nonempty (RetractArrow f i) :=
  ⟨RetractArrow.ofLeftLiftingProperty hfac.symm⟩

/-- Direct right Retract Argument: if `f = i ≫ p` and `i` has the left lifting property against `f`,
then `f` is an arrow retract of `p`. -/
theorem retractArgument_right {X Y Z : C} {f : X ⟶ Z} {i : X ⟶ Y} {p : Y ⟶ Z}
    (hfac : f = i ≫ p) [HasLiftingProperty i f] :
    Nonempty (RetractArrow f p) :=
  ⟨RetractArrow.ofRightLiftingProperty hfac.symm⟩

/-- Direct left Retract Argument formulated with `HasLiftingPropertyPair`. -/
theorem retractArgument_left_of_pair {X Y Z : C} {f : X ⟶ Z} {i : X ⟶ Y} {p : Y ⟶ Z}
    (hfac : f = i ≫ p) (hlift : HasLiftingPropertyPair f p) :
    Nonempty (RetractArrow f i) := by
  rw [hasLiftingPropertyPair_iff] at hlift
  exact retractArgument_left hfac

/-- Direct right Retract Argument formulated with `HasLiftingPropertyPair`. -/
theorem retractArgument_right_of_pair {X Y Z : C} {f : X ⟶ Z} {i : X ⟶ Y} {p : Y ⟶ Z}
    (hfac : f = i ≫ p) (hlift : HasLiftingPropertyPair i f) :
    Nonempty (RetractArrow f p) := by
  rw [hasLiftingPropertyPair_iff] at hlift
  exact retractArgument_right hfac

/-- Class-level left Retract Argument: if `J ≤ R.llp` and every morphism admits a `(J, R)`
factorization, then `R.llp` coincides with the arrow-retract closure `J.retracts`. -/
theorem llp_eq_retracts_of_le_llp_of_hasFactorization (J R : MorphismProperty C)
    (hJ : J ≤ R.llp) [MorphismProperty.HasFactorization J R] :
    R.llp = J.retracts := by
  refine le_antisymm ?_ (MorphismProperty.retracts_le_iff.mpr hJ)
  intro X Z f hf
  let d := MorphismProperty.factorizationData J R f
  have hlift : HasLiftingProperty f d.p := hf d.p d.hp
  obtain ⟨r⟩ := retractArgument_left d.fac.symm
  exact ⟨X, d.Z, d.i, r, d.hi⟩

/-- Class-level right Retract Argument: if `K ≤ L.rlp` and every morphism admits an `(L, K)`
factorization, then `L.rlp` coincides with the arrow-retract closure `K.retracts`. -/
theorem rlp_eq_retracts_of_le_rlp_of_hasFactorization (L K : MorphismProperty C)
    (hK : K ≤ L.rlp) [MorphismProperty.HasFactorization L K] :
    L.rlp = K.retracts := by
  refine le_antisymm ?_ (MorphismProperty.retracts_le_iff.mpr hK)
  intro X Z f hf
  let d := MorphismProperty.factorizationData L K f
  have hlift : HasLiftingProperty d.i f := hf d.i d.hi
  obtain ⟨r⟩ := retractArgument_right d.fac.symm
  exact ⟨d.Z, Z, d.p, r, d.hp⟩

/-- The Retract Argument for weak factorization systems: given a generating class
`I : MorphismProperty C` and any intermediate class `J` satisfying `I ≤ J ≤ I.rlp.llp` such that
every morphism factors as a morphism in `J` followed by a morphism in `I.rlp`, we obtain
`I.rlp.llp = J.retracts` and `WeakFactorizationSystem J.retracts I.rlp`. -/
theorem retractArgument_weakFactorization (I J : MorphismProperty C)
    (hIJ : I ≤ J) (hJ : J ≤ I.rlp.llp) [MorphismProperty.HasFactorization J I.rlp] :
    I.rlp.llp = J.retracts ∧ WeakFactorizationSystem J.retracts I.rlp := by
  have hllp : I.rlp.llp = J.retracts :=
    llp_eq_retracts_of_le_llp_of_hasFactorization J I.rlp hJ
  have hrlp : J.retracts.rlp = I.rlp :=
    le_antisymm (MorphismProperty.antitone_rlp (hIJ.trans J.le_retracts))
      ((MorphismProperty.le_llp_iff_le_rlp J.retracts I.rlp).mp
        (MorphismProperty.retracts_le_iff.mpr hJ))
  have hfac : MorphismProperty.HasFactorization J.retracts I.rlp :=
    ⟨fun f ↦
      let d := MorphismProperty.factorizationData J I.rlp f
      ⟨{ Z := d.Z, i := d.i, p := d.p, fac := d.fac, hi := J.le_retracts d.i d.hi, hp := d.hp }⟩⟩
  exact ⟨hllp, @WeakFactorizationSystem.mk_of_llp_rlp _ _ J.retracts I.rlp hfac hllp hrlp⟩

/-- Dual Retract Argument for weak factorization systems: given `I` and `K` with `I ≤ K ≤ I.llp.rlp`
such that every morphism admits an `(I.llp, K)` factorization, we obtain `I.llp.rlp = K.retracts`
and `WeakFactorizationSystem I.llp K.retracts`. -/
theorem retractArgument_weakFactorization_dual (I K : MorphismProperty C)
    (hIK : I ≤ K) (hK : K ≤ I.llp.rlp) [MorphismProperty.HasFactorization I.llp K] :
    I.llp.rlp = K.retracts ∧ WeakFactorizationSystem I.llp K.retracts := by
  have hrlp : I.llp.rlp = K.retracts :=
    rlp_eq_retracts_of_le_rlp_of_hasFactorization I.llp K hK
  have hllp : K.retracts.llp = I.llp :=
    le_antisymm (MorphismProperty.antitone_llp (hIK.trans K.le_retracts))
      ((MorphismProperty.le_llp_iff_le_rlp I.llp K.retracts).mpr
        (MorphismProperty.retracts_le_iff.mpr hK))
  have hfac : MorphismProperty.HasFactorization I.llp K.retracts :=
    ⟨fun f ↦
      let d := MorphismProperty.factorizationData I.llp K f
      ⟨{ Z := d.Z, i := d.i, p := d.p, fac := d.fac, hi := d.hi, hp := K.le_retracts d.p d.hp }⟩⟩
  exact ⟨hrlp, @WeakFactorizationSystem.mk_of_llp_rlp _ _ I.llp K.retracts hfac hllp hrlp⟩

/-- Specialization of `retractArgument_weakFactorization` to `J = relativeCellComplexes.{w} I`:
whenever every morphism factors as a relative `I`-cell complex followed by a map in `I.rlp`,
`I.rlp.llp = (relativeCellComplexes.{w} I).retracts`. -/
theorem retractArgument_relativeCellComplexes_eq_retracts (I : MorphismProperty C)
    [MorphismProperty.HasFactorization (MorphismProperty.relativeCellComplexes.{w} I) I.rlp] :
    I.rlp.llp = (MorphismProperty.relativeCellComplexes.{w} I).retracts :=
  (retractArgument_weakFactorization I (MorphismProperty.relativeCellComplexes.{w} I)
    (le_relativeCellComplexes.{w} I) (relativeCellComplexes_le_llp_rlp.{w} I)).1

/-- Specialization of `retractArgument_weakFactorization` to `J = relativeCellComplexes.{w} I`:
existence of `(relativeCellComplexes.{w} I, I.rlp)`-factorizations implies
`I.rlp.llp = cellularClosure.{w} I` and `WeakFactorizationSystem (cellularClosure.{w} I) I.rlp`. -/
theorem retractArgument_relativeCellComplexes_weakFactorization (I : MorphismProperty C)
    [MorphismProperty.HasFactorization (MorphismProperty.relativeCellComplexes.{w} I) I.rlp] :
    I.rlp.llp = MorphismProperty.cellularClosure.{w} I ∧
      WeakFactorizationSystem (MorphismProperty.cellularClosure.{w} I) I.rlp := by
  simpa only [MorphismProperty.cellularClosure_def] using
    retractArgument_weakFactorization I (MorphismProperty.relativeCellComplexes.{w} I)
      (le_relativeCellComplexes.{w} I) (relativeCellComplexes_le_llp_rlp.{w} I)

end RetractArgument

/-! ### Section 6: Quillen's Countable and Cardinal Small-Object Argument -/

section SmallObjectArgument

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- Canonical functorial factorization of every morphism in `C` into a relative `I`-cell complex
in `relativeCellComplexes.{w} I` followed by a morphism in `I.rlp`, under
`HasSmallObjectArgument.{w} I`. -/
@[expose] noncomputable def smallObjectFunctorialFactorization (I : MorphismProperty C)
    [MorphismProperty.HasSmallObjectArgument.{w} I] :
    MorphismProperty.FunctorialFactorizationData
      (MorphismProperty.relativeCellComplexes.{w} I) I.rlp :=
  MorphismProperty.smallObjectCellFunctorialFactorization.{w} I

/-- Definitional unfolding of `smallObjectFunctorialFactorization`. -/
lemma smallObjectFunctorialFactorization_def (I : MorphismProperty C)
    [MorphismProperty.HasSmallObjectArgument.{w} I] :
    smallObjectFunctorialFactorization.{w} I =
      MorphismProperty.smallObjectCellFunctorialFactorization.{w} I :=
  rfl

/-- Functorial `(relativeCellComplexes.{w} I, I.rlp)` factorization under
`HasSmallObjectArgument.{w} I`. -/
theorem hasFunctorialFactorization_relativeCellComplexes_of_hasSmallObjectArgument
    (I : MorphismProperty C) [MorphismProperty.HasSmallObjectArgument.{w} I] :
    MorphismProperty.HasFunctorialFactorization
      (MorphismProperty.relativeCellComplexes.{w} I) I.rlp :=
  inferInstance

/-- Functorial `(cellularClosure.{w} I, I.rlp)` factorization under
`HasSmallObjectArgument.{w} I`. -/
theorem hasFunctorialFactorization_cellularClosure_of_hasSmallObjectArgument
    (I : MorphismProperty C) [MorphismProperty.HasSmallObjectArgument.{w} I] :
    MorphismProperty.HasFunctorialFactorization
      (MorphismProperty.cellularClosure.{w} I) I.rlp :=
  inferInstance

/-- Identification `I.rlp.llp = cellularClosure.{w} I` under `HasSmallObjectArgument.{w} I`. -/
theorem llp_rlp_eq_cellularClosure_of_hasSmallObjectArgument (I : MorphismProperty C)
    [MorphismProperty.HasSmallObjectArgument.{w} I] :
    I.rlp.llp = MorphismProperty.cellularClosure.{w} I :=
  MorphismProperty.llp_rlp_eq_cellularClosure.{w} I

/-- Weak factorization system `(cellularClosure.{w} I, I.rlp)` under
`HasSmallObjectArgument.{w} I`. -/
theorem weakFactorizationSystem_cellularClosure_of_hasSmallObjectArgument
    (I : MorphismProperty C) [MorphismProperty.HasSmallObjectArgument.{w} I] :
    WeakFactorizationSystem (MorphismProperty.cellularClosure.{w} I) I.rlp := by
  rw [weakFactorizationSystem_iff]
  infer_instance

/-- Weak factorization system `(I.rlp.llp, I.rlp)` under `HasSmallObjectArgument.{w} I`. -/
theorem weakFactorizationSystem_llp_rlp_of_hasSmallObjectArgument
    (I : MorphismProperty C) [MorphismProperty.HasSmallObjectArgument.{w} I] :
    WeakFactorizationSystem I.rlp.llp I.rlp := by
  rw [weakFactorizationSystem_iff]
  infer_instance

/-- Idempotence of `cellularClosure.{w}` under `HasSmallObjectArgument.{w} I`. -/
theorem cellularClosure_idempotent_of_hasSmallObjectArgument (I : MorphismProperty C)
    [MorphismProperty.HasSmallObjectArgument.{w} I] :
    MorphismProperty.cellularClosure.{w} (MorphismProperty.cellularClosure.{w} I) =
      MorphismProperty.cellularClosure.{w} I :=
  MorphismProperty.cellularClosure_cellularClosure_of_hasSmallObjectArgument.{w} I

/-- Pointwise relative-cell factorization of any morphism `f : X ⟶ Y` under
`HasSmallObjectArgument.{w} I`. -/
theorem exists_relativeCellComplex_factorization_of_hasSmallObjectArgument
    (I : MorphismProperty C) [MorphismProperty.HasSmallObjectArgument.{w} I]
    {X Y : C} (f : X ⟶ Y) :
    ∃ (Z : C) (i : X ⟶ Z) (p : Z ⟶ Y),
      i ≫ p = f ∧ MorphismProperty.relativeCellComplexes.{w} I i ∧ I.rlp p :=
  MorphismProperty.exists_factorization_relativeCellComplexes.{w} I f

/-- Retract characterization of `I.rlp.llp` under `HasSmallObjectArgument.{w} I`: a morphism lies
in `I.rlp.llp` if and only if it is an arrow retract of a relative `I`-cell complex. -/
theorem mem_llp_rlp_iff_retract_relativeCellComplex_of_hasSmallObjectArgument
    (I : MorphismProperty C) [MorphismProperty.HasSmallObjectArgument.{w} I]
    {X Y : C} {f : X ⟶ Y} :
    I.rlp.llp f ↔
      ∃ (X' Y' : C) (g : X' ⟶ Y'),
        Nonempty (RetractArrow f g) ∧ MorphismProperty.relativeCellComplexes.{w} I g :=
  MorphismProperty.mem_llp_rlp_iff_exists_retract_relativeCellComplexes.{w} I

/-- Quillen's Small-Object Argument (general form): if `I : MorphismProperty C` permits the small
object argument in universe `w`, then `(relativeCellComplexes.{w} I, I.rlp)` and
`(cellularClosure.{w} I, I.rlp)` admit functorial factorizations,
`(cellularClosure.{w} I, I.rlp)` is a weak factorization system,
`I.rlp.llp = cellularClosure.{w} I`, and `cellularClosure.{w}` is idempotent at `I`. -/
theorem quillenSmallObjectArgument (I : MorphismProperty C)
    [MorphismProperty.HasSmallObjectArgument.{w} I] :
    MorphismProperty.HasFunctorialFactorization
        (MorphismProperty.relativeCellComplexes.{w} I) I.rlp ∧
      MorphismProperty.HasFunctorialFactorization
        (MorphismProperty.cellularClosure.{w} I) I.rlp ∧
      WeakFactorizationSystem (MorphismProperty.cellularClosure.{w} I) I.rlp ∧
      I.rlp.llp = MorphismProperty.cellularClosure.{w} I ∧
      MorphismProperty.cellularClosure.{w} (MorphismProperty.cellularClosure.{w} I) =
        MorphismProperty.cellularClosure.{w} I :=
  ⟨hasFunctorialFactorization_relativeCellComplexes_of_hasSmallObjectArgument.{w} I,
   hasFunctorialFactorization_cellularClosure_of_hasSmallObjectArgument.{w} I,
   weakFactorizationSystem_cellularClosure_of_hasSmallObjectArgument.{w} I,
   llp_rlp_eq_cellularClosure_of_hasSmallObjectArgument.{w} I,
   cellularClosure_idempotent_of_hasSmallObjectArgument.{w} I⟩

/-- Quillen's Cardinal Small-Object Argument: if `I` is `w`-small on a locally `w`-small category
`C` with pushouts, `w`-coproducts, and `κ.ord.ToType`-iterations for a regular cardinal
`κ : Cardinal.{w}` with `[OrderBot κ.ord.ToType]`, and every morphism in `I` has `κ`-presentable
domain, then `I` permits the small object argument and generates the functorial weak factorization
system `(cellularClosure.{w} I, I.rlp)` with `I.rlp.llp = cellularClosure.{w} I` and idempotent
cellular closure. -/
theorem quillenCardinalSmallObjectArgument (I : MorphismProperty C) (κ : Cardinal.{w})
    [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
    [MorphismProperty.IsSmall.{w} I] [LocallySmall.{w} C]
    [HasPushouts C] [HasCoproducts.{w} C] [HasIterationOfShape κ.ord.ToType C]
    (hI : ∀ ⦃A B : C⦄ (i : A ⟶ B), I i → IsCardinalPresentable A κ) :
    MorphismProperty.HasSmallObjectArgument.{w} I ∧
      MorphismProperty.HasFunctorialFactorization
        (MorphismProperty.relativeCellComplexes.{w} I) I.rlp ∧
      WeakFactorizationSystem (MorphismProperty.cellularClosure.{w} I) I.rlp ∧
      I.rlp.llp = MorphismProperty.cellularClosure.{w} I ∧
      MorphismProperty.cellularClosure.{w} (MorphismProperty.cellularClosure.{w} I) =
        MorphismProperty.cellularClosure.{w} I := by
  have hsoa : MorphismProperty.HasSmallObjectArgument.{w} I :=
    MorphismProperty.hasSmallObjectArgument_of_isCardinalPresentable.{w} I κ hI
  obtain ⟨hfac, _, hwfs, hllp, hidem⟩ := quillenSmallObjectArgument.{w} I
  exact ⟨hsoa, hfac, hwfs, hllp, hidem⟩

/-- Quillen's Countable Small-Object Argument: if `I` is `w`-small on a locally `w`-small category
`C` with pushouts, `w`-coproducts, and countable (`ℵ₀`) transfinite iterations, and every morphism
in `I` has finitely presentable (`ℵ₀`-presentable) domain, then `I` permits the small object
argument and generates the functorial weak factorization system `(cellularClosure.{w} I, I.rlp)`
with `I.rlp.llp = cellularClosure.{w} I` and idempotent cellular closure. -/
theorem quillenCountableSmallObjectArgument (I : MorphismProperty C)
    [MorphismProperty.IsSmall.{w} I] [LocallySmall.{w} C]
    [HasPushouts C] [HasCoproducts.{w} C]
    [HasIterationOfShape Cardinal.aleph0.{w}.ord.ToType C]
    (hI : ∀ ⦃A B : C⦄ (i : A ⟶ B), I i → IsFinitelyPresentable.{w} A) :
    MorphismProperty.HasSmallObjectArgument.{w} I ∧
      MorphismProperty.HasFunctorialFactorization
        (MorphismProperty.relativeCellComplexes.{w} I) I.rlp ∧
      WeakFactorizationSystem (MorphismProperty.cellularClosure.{w} I) I.rlp ∧
      I.rlp.llp = MorphismProperty.cellularClosure.{w} I ∧
      MorphismProperty.cellularClosure.{w} (MorphismProperty.cellularClosure.{w} I) =
        MorphismProperty.cellularClosure.{w} I := by
  have hsoa : MorphismProperty.HasSmallObjectArgument.{w} I :=
    MorphismProperty.hasSmallObjectArgument_of_isFinitelyPresentable.{w} I hI
  obtain ⟨hfac, _, hwfs, hllp, hidem⟩ := quillenSmallObjectArgument.{w} I
  exact ⟨hsoa, hfac, hwfs, hllp, hidem⟩

/-- Crans–Kan right-induced transfer along an adjunction `F ⊣ G` via Quillen's small object
argument: if `I.strictMap F` permits the small object argument, then `((I.rlp.inverseImage G).llp,
I.rlp.inverseImage G)` is a functorial weak factorization system on `D`. -/
theorem weakFactorizationSystem_rightInduced_of_hasSmallObjectArgument
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (I : MorphismProperty C)
    [MorphismProperty.HasSmallObjectArgument.{w} (I.strictMap F)] :
    MorphismProperty.HasFunctorialFactorization
        (I.rlp.inverseImage G).llp (I.rlp.inverseImage G) ∧
      WeakFactorizationSystem (I.rlp.inverseImage G).llp (I.rlp.inverseImage G) :=
  Adjunction.isWeakFactorizationSystem_rightInduced_of_hasSmallObjectArgument.{w} adj I

end SmallObjectArgument

/-! ### Section 7: Concrete Instantiations and `[Nontrivial]` Witnesses on `Type u` -/

section TypeWitnesses

/-- In `Type u`, every monomorphism has the left lifting property against every epimorphism. -/
theorem hasLiftingPropertyPair_mono_epi_type {A B X Y : Type u} (i : A ⟶ B) (p : X ⟶ Y)
    [Mono i] [Epi p] :
    HasLiftingPropertyPair i p :=
  PaperLib.CategoryTheory.hasLiftingProperty_of_mono_of_epi_type i p

/-- On `Type u`, `(monomorphisms (Type u), epimorphisms (Type u))` admits a functorial
factorization. -/
theorem hasFunctorialFactorization_monomorphisms_epimorphisms_type :
    MorphismProperty.HasFunctorialFactorization
      (MorphismProperty.monomorphisms (Type u)) (MorphismProperty.epimorphisms (Type u)) :=
  inferInstance

/-- On `Type u`, `(monomorphisms (Type u), epimorphisms (Type u))` is a weak factorization
system. -/
theorem weakFactorizationSystem_monomorphisms_epimorphisms_type :
    WeakFactorizationSystem
      (MorphismProperty.monomorphisms (Type u)) (MorphismProperty.epimorphisms (Type u)) := by
  rw [weakFactorizationSystem_iff]
  infer_instance

/-- On `Type u`, any `u`-small class `I` whose morphisms all have finite domains satisfies
Quillen's small object argument and generates the functorial weak factorization system
`(cellularClosure.{u} I, I.rlp)`. -/
theorem quillenSmallObjectArgument_finite_domains_type (I : MorphismProperty (Type u))
    [MorphismProperty.IsSmall.{u} I]
    (hI : ∀ ⦃A B : Type u⦄ (i : A ⟶ B), I i → Finite A) :
    MorphismProperty.HasSmallObjectArgument.{u} I ∧
      MorphismProperty.HasFunctorialFactorization
        (MorphismProperty.relativeCellComplexes.{u} I) I.rlp ∧
      WeakFactorizationSystem (MorphismProperty.cellularClosure.{u} I) I.rlp ∧
      I.rlp.llp = MorphismProperty.cellularClosure.{u} I ∧
      MorphismProperty.cellularClosure.{u} (MorphismProperty.cellularClosure.{u} I) =
        MorphismProperty.cellularClosure.{u} I := by
  have hsoa : MorphismProperty.HasSmallObjectArgument.{u} I :=
    MorphismProperty.hasSmallObjectArgument_of_finite_type I hI
  obtain ⟨hfac, _, hwfs, hllp, hidem⟩ := quillenSmallObjectArgument.{u} I
  exact ⟨hsoa, hfac, hwfs, hllp, hidem⟩

/-- On `Type u`, any single generating morphism `g : A ⟶ B` with finite domain `A` satisfies
`HasSmallObjectArgument.{u} (MorphismProperty.single g)` and generates the functorial weak
factorization system `(cellularClosure.{u} (single g), (single g).rlp)`. -/
theorem quillenSmallObjectArgument_single_finite_type {A B : Type u} [Finite A] (g : A ⟶ B) :
    MorphismProperty.HasSmallObjectArgument.{u} (MorphismProperty.single g) ∧
      MorphismProperty.HasFunctorialFactorization
        (MorphismProperty.relativeCellComplexes.{u} (MorphismProperty.single g))
        (MorphismProperty.single g).rlp ∧
      WeakFactorizationSystem
        (MorphismProperty.cellularClosure.{u} (MorphismProperty.single g))
        (MorphismProperty.single g).rlp ∧
      (MorphismProperty.single g).rlp.llp =
        MorphismProperty.cellularClosure.{u} (MorphismProperty.single g) ∧
      MorphismProperty.cellularClosure.{u}
          (MorphismProperty.cellularClosure.{u} (MorphismProperty.single g)) =
        MorphismProperty.cellularClosure.{u} (MorphismProperty.single g) := by
  have hsoa : MorphismProperty.HasSmallObjectArgument.{u} (MorphismProperty.single g) :=
    MorphismProperty.hasSmallObjectArgument_single_of_finite_type g
  obtain ⟨hfac, _, hwfs, hllp, hidem⟩ :=
    quillenSmallObjectArgument.{u} (MorphismProperty.single g)
  exact ⟨hsoa, hfac, hwfs, hllp, hidem⟩

/-- Positive `[Nontrivial]` witness for `(monomorphisms, epimorphisms)` on `Type u`: there exist
`[Nontrivial]` types `A, B` and non-isomorphisms `i : A ⟶ B` and `p : B ⟶ A` exhibiting the
functorial weak factorization system `(monomorphisms (Type u), epimorphisms (Type u))` with
`i ⧄ p`. -/
theorem exists_nontrivial_wfs_monomorphisms_epimorphisms_type :
    ∃ (A B : Type u) (_ : Nontrivial A) (_ : Nontrivial B) (i : A ⟶ B) (p : B ⟶ A),
      ¬ IsIso i ∧ ¬ IsIso p ∧
        MorphismProperty.monomorphisms (Type u) i ∧
        MorphismProperty.epimorphisms (Type u) p ∧
        HasLiftingPropertyPair i p ∧
        WeakFactorizationSystem
          (MorphismProperty.monomorphisms (Type u)) (MorphismProperty.epimorphisms (Type u)) := by
  let i : ULift.{u} Bool ⟶ ULift.{u} (Fin 3) :=
    TypeCat.ofHom fun x ↦ ULift.up (if x.down then 0 else 1)
  let p : ULift.{u} (Fin 3) ⟶ ULift.{u} Bool :=
    TypeCat.ofHom fun x ↦ ULift.up (x.down.val == 0)
  have hmono : Mono i :=
    (mono_iff_injective i).mpr fun ⟨x₁⟩ ⟨x₂⟩ hx ↦ by
      have hval : (if x₁ then (0 : Fin 3) else 1) = if x₂ then 0 else 1 := ULift.up.inj hx
      cases x₁ <;> cases x₂ <;> first | rfl | exact absurd (congrArg Fin.val hval) (by decide)
  have hepi : Epi p :=
    (epi_iff_surjective p).mpr fun ⟨b⟩ ↦ by
      cases b with
      | false => exact ⟨ULift.up 1, rfl⟩
      | true => exact ⟨ULift.up 0, rfl⟩
  have hnot_iso_i : ¬ IsIso i := fun _ ↦ by
    obtain ⟨⟨x⟩, hx⟩ := (epi_iff_surjective i).mp inferInstance (ULift.up 2)
    have hval : (if x then (0 : Fin 3) else 1) = 2 := ULift.up.inj hx
    cases x <;> exact absurd (congrArg Fin.val hval) (by decide)
  have hnot_iso_p : ¬ IsIso p := fun _ ↦ by
    have hneq : (ULift.up 1 : ULift.{u} (Fin 3)) = ULift.up 2 :=
      (mono_iff_injective p).mp inferInstance rfl
    exact absurd (congrArg Fin.val (ULift.up.inj hneq)) (by decide)
  refine ⟨ULift.{u} Bool, ULift.{u} (Fin 3),
    ⟨⟨ULift.up false, ULift.up true, fun h ↦ by cases ULift.up.inj h⟩⟩,
    ⟨⟨ULift.up 0, ULift.up 1, fun h ↦ absurd (congrArg Fin.val (ULift.up.inj h)) (by decide)⟩⟩,
    i, p, hnot_iso_i, hnot_iso_p, hmono, hepi,
    hasLiftingPropertyPair_mono_epi_type i p,
    weakFactorizationSystem_monomorphisms_epimorphisms_type⟩

/-- Positive `[Nontrivial]` small-object witness on `Type u`: there exists a non-isomorphism
`g : A ⟶ B` between `[Nontrivial]` types such that `single g` permits the small object argument,
`g` lies in `relativeCellComplexes.{u} (single g)` and `cellularClosure.{u} (single g)`, and
`(cellularClosure.{u} (single g), (single g).rlp)` is a functorial weak factorization system. -/
theorem exists_nontrivial_single_cell_witness_type :
    ∃ (A B : Type u) (_ : Nontrivial A) (_ : Nontrivial B) (g : A ⟶ B),
      ¬ IsIso g ∧
        MorphismProperty.HasSmallObjectArgument.{u} (MorphismProperty.single g) ∧
        MorphismProperty.relativeCellComplexes.{u} (MorphismProperty.single g) g ∧
        MorphismProperty.cellularClosure.{u} (MorphismProperty.single g) g ∧
        MorphismProperty.HasFunctorialFactorization
          (MorphismProperty.cellularClosure.{u} (MorphismProperty.single g))
          (MorphismProperty.single g).rlp ∧
        WeakFactorizationSystem
          (MorphismProperty.cellularClosure.{u} (MorphismProperty.single g))
          (MorphismProperty.single g).rlp :=
  MorphismProperty.exists_nontrivial_mem_relativeCellComplexes.{u}

/-- Negative witness on `Type u`: `(isomorphisms (Type u), isomorphisms (Type u))` is not a weak
factorization system. -/
theorem not_weakFactorizationSystem_isomorphisms_self_type :
    ¬ WeakFactorizationSystem
        (MorphismProperty.isomorphisms (Type u)) (MorphismProperty.isomorphisms (Type u)) :=
  MorphismProperty.not_isWeakFactorizationSystem_isomorphisms_self_type.{u}

/-- Negative witness on `Type u`: `(⊤, ⊤)` is not a weak factorization system. -/
theorem not_weakFactorizationSystem_top_self_type :
    ¬ WeakFactorizationSystem (⊤ : MorphismProperty (Type u)) ⊤ :=
  MorphismProperty.not_isWeakFactorizationSystem_top_self_type.{u}

/-- Negative `[Nontrivial]` witness for `WeakFactorizationSystem` on `Type u`: there exist
morphism classes `(L, R)` inhabited on `[Nontrivial]` carriers that do not form a weak
factorization system. -/
theorem exists_nontrivial_not_weakFactorizationSystem_type :
    ∃ (L R : MorphismProperty (Type u)) (A B : Type u) (f : A ⟶ A) (g : B ⟶ B),
      Nontrivial A ∧ Nontrivial B ∧ L f ∧ R g ∧ ¬ WeakFactorizationSystem L R :=
  MorphismProperty.exists_not_isWeakFactorizationSystem.{u}

/-- Negative `[Nontrivial]` witness for `cellularClosure` on `Type u`: there exist morphisms
`g : A ⟶ B` and `h : B ⟶ A` between `[Nontrivial]` types such that `single g` permits the small
object argument, yet `h` belongs to neither `relativeCellComplexes.{u} (single g)` nor
`cellularClosure.{u} (single g)`. -/
theorem exists_nontrivial_not_mem_cellularClosure_type :
    ∃ (A B : Type u) (_ : Nontrivial A) (_ : Nontrivial B) (g : A ⟶ B) (h : B ⟶ A),
      MorphismProperty.HasSmallObjectArgument.{u} (MorphismProperty.single g) ∧
        ¬ MorphismProperty.relativeCellComplexes.{u} (MorphismProperty.single g) h ∧
        ¬ MorphismProperty.cellularClosure.{u} (MorphismProperty.single g) h ∧
        MorphismProperty.relativeCellComplexes.{u} (MorphismProperty.single g) ≠ ⊤ ∧
        MorphismProperty.cellularClosure.{u} (MorphismProperty.single g) ≠ ⊤ :=
  MorphismProperty.exists_nontrivial_not_mem_cellularClosure.{u}

/-- Negative witness for `HasSmallObjectArgument.{u}` on `Type u`: the top morphism class `⊤` does
not permit the small object argument in universe `u`. -/
theorem not_hasSmallObjectArgument_top_type :
    ¬ MorphismProperty.HasSmallObjectArgument.{u} (⊤ : MorphismProperty (Type u)) :=
  MorphismProperty.not_hasSmallObjectArgument_top_type.{u}

end TypeWitnesses

end Logic.GlivenkoSmallObjectTopo
