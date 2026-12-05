module

public import PaperLib.CategoryTheory.Triangulated.CoTStructure.Suspended
public import PaperLib.CategoryTheory.Localization.ObjectProperty.Orthogonal
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated
public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import Mathlib.Data.Rat.Init

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Homology.Embedding.AreComplementary
import Mathlib.Algebra.Homology.Embedding.StupidTrunc
import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
import TauCeti.CategoryTheory.Triangulated.FullSubcategory

/-!
# Co-`t`-Structures, Orthogonal Recovery, Boundedness, and Special Approximation Bijections

This module formalizes Pauksztello–Bondarko co-`t`-structures
(`PaperLib.CategoryTheory.Triangulated.CoTStructure`) on pretriangulated categories, Pauksztello's
Proposition 2.1 (zero-object containment, Hom-orthogonal recovery formulas, left/right
extensionality, suspendedness of the right class, cosuspendedness of the left class), the coheart
and its positive-shift Hom-vanishing, shift and opposite-category duality, bounded-above /
bounded-below / bounded co-`t`-structures and their characterizations via Wei's shift-union
theorem, ambient and full-subcategory equivalences with suspended retract-stable specially
covariantly finite subcategories, Bondarko's stupid-truncation co-`t`-structure on homotopy
categories of cochain complexes, and concrete `[Nontrivial]` positive and negative separation
witnesses on `HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ)`.

## Main declarations

- `PaperLib.CategoryTheory.Triangulated.CoTStructure`: Pauksztello–Bondarko co-`t`-structures
  `(𝒜, ℬ)` on a pretriangulated category `D`.
- `PaperLib.CategoryTheory.Triangulated.CoTStructure.containsZero_left`,
  `PaperLib.CategoryTheory.Triangulated.CoTStructure.containsZero_right`,
  `PaperLib.CategoryTheory.Triangulated.CoTStructure.right_eq_rightOrthogonal`,
  `PaperLib.CategoryTheory.Triangulated.CoTStructure.left_shift_one_eq_leftOrthogonal`,
  `PaperLib.CategoryTheory.Triangulated.CoTStructure.left_eq`,
  `PaperLib.CategoryTheory.Triangulated.CoTStructure.ext_right`,
  `PaperLib.CategoryTheory.Triangulated.CoTStructure.ext_left`,
  `PaperLib.CategoryTheory.Triangulated.CoTStructure.isSuspended_right`,
  `PaperLib.CategoryTheory.Triangulated.CoTStructure.isCosuspended_left`:
  Pauksztello's Proposition 2.1 orthogonal recovery, uniqueness, and suspended/cosuspended closures.
- `PaperLib.CategoryTheory.Triangulated.CoTStructure.coheart`,
  `PaperLib.CategoryTheory.Triangulated.CoTStructure.coheart_hom_shift_pos_eq_zero`: coheart
  `𝒜 ⊓ ℬ` and positive-shift Hom-vanishing.
- `PaperLib.CategoryTheory.Triangulated.CoTStructure.shift`,
  `PaperLib.CategoryTheory.Triangulated.CoTStructure.topZero`,
  `PaperLib.CategoryTheory.Triangulated.CoTStructure.zeroTop`,
  `PaperLib.CategoryTheory.Triangulated.CoTStructure.op`,
  `PaperLib.CategoryTheory.Triangulated.CoTStructure.unop`,
  `PaperLib.CategoryTheory.Triangulated.CoTStructure.opEquiv`: shift actions, extremal
  co-`t`-structures, and opposite-category duality.
- `PaperLib.CategoryTheory.Triangulated.CoTStructure.IsBoundedAbove`,
  `PaperLib.CategoryTheory.Triangulated.CoTStructure.IsBoundedBelow`,
  `PaperLib.CategoryTheory.Triangulated.CoTStructure.IsBounded`,
  `PaperLib.CategoryTheory.Triangulated.CoTStructure.isBoundedAbove_iff_exists_iso_shift`,
  `PaperLib.CategoryTheory.Triangulated.CoTStructure.isBoundedAbove_iff_triangCores_eq_top`,
  `PaperLib.CategoryTheory.Triangulated.CoTStructure.isBoundedBelow_iff_exists_iso_shift`,
  `PaperLib.CategoryTheory.Triangulated.CoTStructure.isBoundedBelow_iff_triangRes_eq_top`:
  boundedness predicates and Wei shift-union / coresolution characterizations.
- `PaperLib.CategoryTheory.Triangulated.CoTStructure.isSpeciallyCovariantlyFiniteIn_top_right`,
  `PaperLib.CategoryTheory.Triangulated.CoTStructure.ofSpeciallyCovariantlyFinite`,
  `PaperLib.CategoryTheory.Triangulated.coTStructureEquivSpeciallyCovariantlyFinite`,
  `PaperLib.CategoryTheory.Triangulated.coTStructureFullSubcategoryEquiv`,
  `PaperLib.CategoryTheory.Triangulated.boundedAboveCoTStructureFullSubcategoryEquiv`:
  ambient and full-subcategory equivalences between (bounded-above) co-`t`-structures and
  suspended retract-stable specially covariantly finite subcategories.
- `PaperLib.HomotopyCategory.bondarkoLeft`, `PaperLib.HomotopyCategory.bondarkoRight`,
  `PaperLib.HomotopyCategory.bondarkoCoTStructure`, and concrete `[Nontrivial]` and separation
  theorems on `HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ)`.

## References

- M. V. Bondarko, *Weight structures vs. t-structures; weight filtrations, spectral sequences,
  and complexes*, J. K-Theory **6** (2010), 387–504, `doi:10.1017/is010012005jkt083`.
- Dieter Happel, *Triangulated Categories in the Representation Theory of Finite Dimensional
  Algebras*, London Mathematical Society Lecture Note Series **119**, Cambridge University Press
  (1988), `doi:10.1017/cbo9780511629228`.
- Masaki Kashiwara and Pierre Schapira, *Categories and Sheaves*, Springer Berlin Heidelberg
  (2006), `doi:10.1007/3-540-27950-4`.
- Amnon Neeman, *Triangulated Categories*, Annals of Mathematics Studies **148**, Princeton
  University Press (2001), `doi:10.1515/9781400837212`.
- David Pauksztello, *Compact corigid objects in triangulated categories and co-t-structures*,
  Cent. Eur. J. Math. **6** (2008), 25–42, `doi:10.2478/s11533-008-0003-2`.
- Jean-Louis Verdier, *Des catégories dérivées des catégories abéliennes*, Astérisque **239**
  (1996), xii+253.
-/

public section

namespace PaperLib.CategoryTheory.ObjectProperty

open _root_.CategoryTheory _root_.CategoryTheory.ObjectProperty

section OpAndStrictMapRetracts

universe v u

variable {C : Type u} [Category.{v} C]

/-- Opposite of a retract-stable object property is stable under retracts. -/
private instance instIsStableUnderRetractsOp (P : ObjectProperty C) [P.IsStableUnderRetracts] :
    P.op.IsStableUnderRetracts where
  of_retract r h := P.prop_of_retract ⟨r.r.unop, r.i.unop, Quiver.Hom.op_inj (by simp)⟩ h

/-- Un-opposite of a retract-stable object property is stable under retracts. -/
private instance instIsStableUnderRetractsUnop (P : ObjectProperty Cᵒᵖ) [P.IsStableUnderRetracts] :
    P.unop.IsStableUnderRetracts where
  of_retract r h := P.prop_of_retract r.op h

/-- Pointwise membership characterization of `Q.strictMap P.ι`. -/
private lemma strictMap_ι_iff' {P : ObjectProperty C} (Q : ObjectProperty P.FullSubcategory)
    (Z : C) : (Q.strictMap P.ι) Z ↔ ∃ hZ : P Z, Q ⟨Z, hZ⟩ := by
  simp only [strictMap_iff, ι_obj]
  exact ⟨by rintro ⟨A, hQA, rfl⟩; exact ⟨A.property, hQA⟩, fun ⟨hZ, hQ⟩ ↦ ⟨⟨Z, hZ⟩, hQ, rfl⟩⟩

/-- When `P` and `Q` are stable under retracts, `Q.strictMap P.ι` is stable under retracts. -/
private instance instIsStableUnderRetractsStrictMapι {P : ObjectProperty C}
    [P.IsStableUnderRetracts] (Q : ObjectProperty P.FullSubcategory) [Q.IsStableUnderRetracts] :
    (Q.strictMap P.ι).IsStableUnderRetracts where
  of_retract {X Y} r hY := by
    obtain ⟨hPY, hQY⟩ := (strictMap_ι_iff' Q Y).mp hY
    have hPX : P X := P.prop_of_retract r hPY
    have r' : Retract (⟨X, hPX⟩ : P.FullSubcategory) ⟨Y, hPY⟩ :=
      ⟨ObjectProperty.homMk r.i, ObjectProperty.homMk r.r, ObjectProperty.hom_ext _ r.retract⟩
    exact (strictMap_ι_iff' Q X).mpr ⟨hPX, Q.prop_of_retract r' hQY⟩

end OpAndStrictMapRetracts

end PaperLib.CategoryTheory.ObjectProperty

namespace PaperLib.CategoryTheory.Triangulated

universe v u

open _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.Limits
  _root_.CategoryTheory.Preadditive _root_.CategoryTheory.Pretriangulated
  _root_.CategoryTheory.Pretriangulated.Opposite _root_.CategoryTheory.ObjectProperty
  PaperLib.CategoryTheory.ObjectProperty ZeroObject Opposite

/-- Transport a distinguished triangle along vertex isomorphisms `X_i ≅ T.obj_i`. -/
private lemma triangle_mk_distinguished_of_iso {E : Type*} [Category* E] [HasZeroObject E]
    [HasShift E ℤ] [Preadditive E] [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]
    (T : Triangle E) (hT : T ∈ distTriang E) {X₁ X₂ X₃ : E}
    (e₁ : X₁ ≅ T.obj₁) (e₂ : X₂ ≅ T.obj₂) (e₃ : X₃ ≅ T.obj₃) :
    Triangle.mk (e₁.hom ≫ T.mor₁ ≫ e₂.inv) (e₂.hom ≫ T.mor₂ ≫ e₃.inv)
      (e₃.hom ≫ T.mor₃ ≫ e₁.inv⟦(1 : ℤ)⟧') ∈ distTriang E :=
  isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ e₁ e₂ e₃
      (by dsimp; rw [assoc, assoc, e₂.inv_hom_id, comp_id])
      (by dsimp; rw [assoc, assoc, e₃.inv_hom_id, comp_id])
      (by dsimp; rw [assoc, assoc, ← _root_.CategoryTheory.Functor.map_comp, e₁.inv_hom_id,
        _root_.CategoryTheory.Functor.map_id, comp_id]))

/- `leftSet` and `rightSet` use `Set D` rather than `ObjectProperty D` because
`linter.structurePropField` forbids reducible `... → Prop` structure fields; `CoTStructure.left`
and `CoTStructure.right` expose the canonical `ObjectProperty D` API. -/
/-- A **co-`t`-structure** (Pauksztello 2008; Bondarko weight structure) on a pretriangulated
category `D` consists of retract-stable object properties `left` ($\mathcal{A}$) and `right`
($\mathcal{B}$) closed under `⟦-1⟧` and `⟦1⟧` respectively, satisfying
$\mathrm{Hom}(\mathcal{A}[-1], \mathcal{B}) = 0$ and admitting decomposition triangles
$A[-1] \to Z \to B \to (A[-1])[1]$ for all $Z \in \mathcal{D}$. -/
structure CoTStructure (D : Type u) [Category.{v} D] [HasZeroObject D] [HasShift D ℤ]
    [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] where
  /-- The underlying object set of the left class $\mathcal{A}$ of the co-`t`-structure. -/
  leftSet : Set D
  /-- The underlying object set of the right class $\mathcal{B}$ of the co-`t`-structure. -/
  rightSet : Set D
  /-- Retract stability of `leftSet`. -/
  isStableUnderRetracts_left' : ObjectProperty.IsStableUnderRetracts leftSet.Mem := by
    infer_instance
  /-- Retract stability of `rightSet`. -/
  isStableUnderRetracts_right' : ObjectProperty.IsStableUnderRetracts rightSet.Mem := by
    infer_instance
  /-- Cosuspension stability $\mathcal{A}[-1] \subseteq \mathcal{A}$. -/
  le_shift_neg_one_left' : ∀ X : D, X ∈ leftSet → X⟦(-1 : ℤ)⟧ ∈ leftSet
  /-- Suspension stability $\mathcal{B}[1] \subseteq \mathcal{B}$. -/
  le_shift_one_right' : ∀ X : D, X ∈ rightSet → X⟦(1 : ℤ)⟧ ∈ rightSet
  /-- Shifted Hom-orthogonality $\mathrm{Hom}_D(\mathcal{A}[-1], \mathcal{B}) = 0$. -/
  zero'' ⦃X Y : D⦄ (f : X⟦(-1 : ℤ)⟧ ⟶ Y) : X ∈ leftSet → Y ∈ rightSet → f = 0
  /-- Co-`t`-structure decomposition triangles $\mathcal{D} = \mathcal{A}[-1] * \mathcal{B}$. -/
  exists_triangle' (Z : D) : ∃ (A B : D) (_ : A ∈ leftSet) (_ : B ∈ rightSet)
    (f : A⟦(-1 : ℤ)⟧ ⟶ Z) (g : Z ⟶ B) (h : B ⟶ (A⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧),
    Triangle.mk f g h ∈ distTriang D

namespace CoTStructure

section General

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- The left class $\mathcal{A}$ of a co-`t`-structure. -/
@[expose] def left (c : CoTStructure D) : ObjectProperty D := c.leftSet.Mem

/-- The right class $\mathcal{B}$ of a co-`t`-structure. -/
@[expose] def right (c : CoTStructure D) : ObjectProperty D := c.rightSet.Mem

/-- Retract stability of `c.left`. -/
instance isStableUnderRetracts_left (c : CoTStructure D) : c.left.IsStableUnderRetracts :=
  c.isStableUnderRetracts_left'

/-- Retract stability of `c.right`. -/
instance isStableUnderRetracts_right (c : CoTStructure D) : c.right.IsStableUnderRetracts :=
  c.isStableUnderRetracts_right'

/-- Cosuspension stability $\mathcal{A}[-1] \subseteq \mathcal{A}$. -/
theorem le_shift_neg_one_left (c : CoTStructure D) (X : D) (hX : c.left X) :
    c.left (X⟦(-1 : ℤ)⟧) :=
  c.le_shift_neg_one_left' X hX

/-- Suspension stability $\mathcal{B}[1] \subseteq \mathcal{B}$. -/
theorem le_shift_one_right (c : CoTStructure D) (X : D) (hX : c.right X) :
    c.right (X⟦(1 : ℤ)⟧) :=
  c.le_shift_one_right' X hX

/-- Shifted Hom-orthogonality $\mathrm{Hom}_D(\mathcal{A}[-1], \mathcal{B}) = 0$. -/
theorem zero' (c : CoTStructure D) ⦃X Y : D⦄ (f : X⟦(-1 : ℤ)⟧ ⟶ Y) (hX : c.left X)
    (hY : c.right Y) : f = 0 :=
  c.zero'' f hX hY

/-- Co-`t`-structure decomposition triangles $\mathcal{D} = \mathcal{A}[-1] * \mathcal{B}$. -/
theorem exists_triangle (c : CoTStructure D) (Z : D) :
    ∃ (A B : D) (_ : c.left A) (_ : c.right B)
      (f : A⟦(-1 : ℤ)⟧ ⟶ Z) (g : Z ⟶ B) (h : B ⟶ (A⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang D :=
  c.exists_triangle' Z

/-- The left class `c.left` of a co-`t`-structure contains a zero object. -/
instance containsZero_left (c : CoTStructure D) : c.left.ContainsZero where
  exists_zero := by
    obtain ⟨A, _, hA, _⟩ := c.exists_triangle (0 : D)
    exact ⟨0, isZero_zero D, c.left.prop_of_retract ((isZero_zero D).retract A) hA⟩

/-- The right class `c.right` of a co-`t`-structure contains a zero object. -/
instance containsZero_right (c : CoTStructure D) : c.right.ContainsZero where
  exists_zero := by
    obtain ⟨_, B, _, hB, _⟩ := c.exists_triangle (0 : D)
    exact ⟨0, isZero_zero D, c.right.prop_of_retract ((isZero_zero D).retract B) hB⟩

/-- **Pauksztello's right orthogonal recovery**:
`c.right = (c.left.shift (1 : ℤ)).rightOrthogonal` ($\mathcal{B} = (\mathcal{A}[-1])^{\perp_0}$). -/
theorem right_eq_rightOrthogonal (c : CoTStructure D) :
    c.right = (c.left.shift (1 : ℤ)).rightOrthogonal := by
  ext Y
  rw [rightOrthogonal_iff]
  constructor
  · intro hY X f hX
    let e : (X⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧ ≅ X :=
      (shiftFunctorCompIsoId D (1 : ℤ) (-1 : ℤ) (by lia)).app X
    rw [← cancel_epi e.hom, comp_zero]
    exact c.zero' (e.hom ≫ f) hX hY
  · intro hY
    obtain ⟨A, B, hA, hB, f, g, h, hT⟩ := c.exists_triangle Y
    have hA' : (c.left.shift (1 : ℤ)) (A⟦(-1 : ℤ)⟧) :=
      c.left.prop_of_iso ((shiftFunctorCompIsoId D (-1 : ℤ) (1 : ℤ) (by lia)).symm.app A) hA
    have hf0 : f = 0 := hY f hA'
    obtain ⟨r, hr⟩ := Triangle.yoneda_exact₂ _ hT (𝟙 Y) (by dsimp; rw [hf0, zero_comp])
    exact c.right.prop_of_retract ⟨g, r, hr.symm⟩ hB

/-- **Pauksztello's left orthogonal recovery**:
`c.left.shift (1 : ℤ) = c.right.leftOrthogonal` ($\mathcal{A}[-1] = {}^{\perp_0}\mathcal{B}$). -/
theorem left_shift_one_eq_leftOrthogonal (c : CoTStructure D) :
    c.left.shift (1 : ℤ) = c.right.leftOrthogonal := by
  ext X
  rw [prop_shift_iff, leftOrthogonal_iff]
  constructor
  · intro hX Y f hY
    let e : (X⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧ ≅ X :=
      (shiftFunctorCompIsoId D (1 : ℤ) (-1 : ℤ) (by lia)).app X
    rw [← cancel_epi e.hom, comp_zero]
    exact c.zero' (e.hom ≫ f) hX hY
  · intro hX
    obtain ⟨A, B, hA, hB, f, g, h, hT⟩ := c.exists_triangle X
    have hg0 : g = 0 := hX g hB
    obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₂ _ hT (𝟙 X) (by dsimp; rw [hg0, comp_zero])
    have r : Retract X (A⟦(-1 : ℤ)⟧) := ⟨s, f, hs.symm⟩
    have hA' : c.left ((A⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧) :=
      c.left.prop_of_iso ((shiftFunctorCompIsoId D (-1 : ℤ) (1 : ℤ) (by lia)).symm.app A) hA
    exact c.left.prop_of_retract (r.map (shiftFunctor D (1 : ℤ))) hA'

/-- **Uniqueness of `left` from `right`**:
`c.left = c.right.leftOrthogonal.shift (-1 : ℤ)`. -/
theorem left_eq (c : CoTStructure D) :
    c.left = c.right.leftOrthogonal.shift (-1 : ℤ) := by
  rw [← c.left_shift_one_eq_leftOrthogonal,
    c.left.shift_shift (-1 : ℤ) (1 : ℤ) (0 : ℤ) (by lia), ObjectProperty.shift_zero]

/-- Two co-`t`-structures are equal iff their right classes coincide. -/
@[ext]
theorem ext_right {c₁ c₂ : CoTStructure D} (h : c₁.right = c₂.right) : c₁ = c₂ := by
  have hl : c₁.left = c₂.left := by rw [c₁.left_eq, c₂.left_eq, h]
  have hls : c₁.leftSet = c₂.leftSet := Set.ext fun X ↦ iff_of_eq (congrFun hl X)
  have hrs : c₁.rightSet = c₂.rightSet := Set.ext fun X ↦ iff_of_eq (congrFun h X)
  cases c₁; cases c₂
  dsimp at hls hrs
  subst hls hrs
  rfl

/-- Two co-`t`-structures are equal iff their left classes coincide. -/
theorem ext_left {c₁ c₂ : CoTStructure D} (h : c₁.left = c₂.left) : c₁ = c₂ := by
  apply ext_right
  rw [c₁.right_eq_rightOrthogonal, c₂.right_eq_rightOrthogonal, h]

/-- The right class `c.right` of any co-`t`-structure is suspended. -/
instance isSuspended_right (c : CoTStructure D) : IsSuspended c.right where
  toIsTriangulatedClosed₂ := c.right_eq_rightOrthogonal ▸ inferInstance
  le_shift_one := c.le_shift_one_right

/-- The left class `c.left` of any co-`t`-structure is cosuspended. -/
instance isCosuspended_left (c : CoTStructure D) : IsCosuspended c.left where
  toIsTriangulatedClosed₂ := c.left_eq ▸ inferInstance
  le_shift_neg_one := c.le_shift_neg_one_left

/-- Every morphism `X ⟶ Y⟦1⟧` with `c.left X` and `c.right Y` vanishes. -/
theorem zero_shift_one (c : CoTStructure D) {X Y : D} (f : X ⟶ Y⟦(1 : ℤ)⟧)
    (hX : c.left X) (hY : c.right Y) : f = 0 := by
  apply (shiftFunctor D (-1 : ℤ)).map_injective
  rw [Functor.map_zero]
  let e : (Y⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧ ≅ Y :=
    (shiftFunctorCompIsoId D (1 : ℤ) (-1 : ℤ) (by lia)).app Y
  rw [← cancel_mono e.hom, zero_comp]
  exact c.zero' (f⟦(-1 : ℤ)⟧' ≫ e.hom) hX hY

/-! ### Coheart -/

/-- The **coheart** `c.left ⊓ c.right` ($\mathcal{A} \cap \mathcal{B}$) of a co-`t`-structure. -/
@[expose] def coheart (c : CoTStructure D) : ObjectProperty D :=
  c.left ⊓ c.right

/-- Propositional unfolding of `CoTStructure.coheart`. -/
lemma coheart_def (c : CoTStructure D) : c.coheart = c.left ⊓ c.right := rfl

/-- An object `X` lies in `c.coheart` iff it lies in both `c.left` and `c.right`. -/
@[simp, grind =]
lemma coheart_iff (c : CoTStructure D) (X : D) :
    c.coheart X ↔ c.left X ∧ c.right X :=
  Iff.rfl

/-- The coheart is contained in `c.left`. -/
lemma coheart_le_left (c : CoTStructure D) : c.coheart ≤ c.left := inf_le_left

/-- The coheart is contained in `c.right`. -/
lemma coheart_le_right (c : CoTStructure D) : c.coheart ≤ c.right := inf_le_right

/-- The coheart of a co-`t`-structure is stable under retracts. -/
instance instIsStableUnderRetractsCoheart (c : CoTStructure D) :
    c.coheart.IsStableUnderRetracts where
  of_retract r h := ⟨c.left.prop_of_retract r h.1, c.right.prop_of_retract r h.2⟩

/-- The coheart of a co-`t`-structure contains zero. -/
instance instContainsZeroCoheart (c : CoTStructure D) : c.coheart.ContainsZero where
  exists_zero := ⟨0, isZero_zero D, c.left.prop_zero, c.right.prop_zero⟩

/-- The coheart of a co-`t`-structure is closed under binary biproducts. -/
theorem prop_biprod_coheart (c : CoTStructure D) {X Y : D} (hX : c.coheart X)
    (hY : c.coheart Y) : c.coheart (X ⊞ Y) :=
  ⟨IsCosuspended.prop_biprod hX.1 hY.1, IsSuspended.prop_biprod hX.2 hY.2⟩

/-- Negative-extension vanishing on the coheart: for `M, N` in `c.coheart` and `0 < n`, every
morphism `M ⟶ N⟦n⟧` vanishes. -/
theorem coheart_hom_shift_pos_eq_zero (c : CoTStructure D) {M N : D} (hM : c.coheart M)
    (hN : c.coheart N) {n : ℤ} (hn : 0 < n) (φ : M ⟶ N⟦n⟧) : φ = 0 := by
  have hNn : c.right (N⟦n - 1⟧) := IsSuspended.le_shift_of_nonneg (by omega) hN.2
  let e : N⟦n⟧ ≅ (N⟦n - 1⟧)⟦(1 : ℤ)⟧ :=
    (shiftFunctorAdd' D (n - 1) (1 : ℤ) n (by lia)).app N
  rw [← cancel_mono e.hom, zero_comp]
  exact c.zero_shift_one (φ ≫ e.hom) hM.1 hNn

/-! ### Shift action and extremal co-`t`-structures -/

/-- Shifting a co-`t`-structure `c` by `n : ℤ` yields the co-`t`-structure
`(c.left.shift n, c.right.shift n)`. -/
@[expose] def shift (c : CoTStructure D) (n : ℤ) : CoTStructure D where
  leftSet := Set.ofPred (c.left.shift n)
  rightSet := Set.ofPred (c.right.shift n)
  le_shift_neg_one_left' X hX := by
    have h1 := c.le_shift_neg_one_left (X⟦n⟧) hX
    exact c.left.prop_of_iso
      (((shiftFunctorAdd' D n (-1 : ℤ) (n + -1) rfl).symm.app X) ≪≫
        (shiftFunctorAdd' D (-1 : ℤ) n (n + -1) (by lia)).app X) h1
  le_shift_one_right' X hX := by
    have h1 := c.le_shift_one_right (X⟦n⟧) hX
    exact c.right.prop_of_iso
      (((shiftFunctorAdd' D n (1 : ℤ) (n + 1) rfl).symm.app X) ≪≫
        (shiftFunctorAdd' D (1 : ℤ) n (n + 1) (by lia)).app X) h1
  zero'' {X Y} f hX hY := by
    apply (shiftFunctor D n).map_injective
    rw [Functor.map_zero]
    let e : (X⟦n⟧)⟦(-1 : ℤ)⟧ ≅ (X⟦(-1 : ℤ)⟧)⟦n⟧ :=
      (shiftFunctorAdd' D n (-1 : ℤ) (n - 1) (by lia)).symm.app X ≪≫
        (shiftFunctorAdd' D (-1 : ℤ) n (n - 1) (by lia)).app X
    rw [← cancel_epi e.hom, comp_zero]
    exact c.zero' (e.hom ≫ f⟦n⟧') hX hY
  exists_triangle' Z := by
    obtain ⟨A, B, hA, hB, f, g, h, hT⟩ := c.exists_triangle (Z⟦n⟧)
    have hAn : (c.left.shift n) (A⟦-n⟧) :=
      c.left.prop_of_iso ((shiftFunctorCompIsoId D (-n) n (by lia)).symm.app A) hA
    have hBn : (c.right.shift n) (B⟦-n⟧) :=
      c.right.prop_of_iso ((shiftFunctorCompIsoId D (-n) n (by lia)).symm.app B) hB
    have hTs := Triangle.shift_distinguished _ hT (-n)
    let T1 := (Triangle.shiftFunctor D (-n)).obj (Triangle.mk f g h)
    let e₁ : (A⟦-n⟧)⟦(-1 : ℤ)⟧ ≅ T1.obj₁ :=
      (shiftFunctorAdd' D (-n) (-1 : ℤ) (-n - 1) (by lia)).symm.app A ≪≫
        (shiftFunctorAdd' D (-1 : ℤ) (-n) (-n - 1) (by lia)).app A
    let e₂ : Z ≅ T1.obj₂ := (shiftFunctorCompIsoId D n (-n) (by lia)).symm.app Z
    exact ⟨A⟦-n⟧, B⟦-n⟧, hAn, hBn, _, _, _,
      triangle_mk_distinguished_of_iso T1 hTs e₁ e₂ (Iso.refl _)⟩

@[simp, grind =]
lemma shift_left (c : CoTStructure D) (n : ℤ) : (c.shift n).left = c.left.shift n := rfl

@[simp, grind =]
lemma shift_right (c : CoTStructure D) (n : ℤ) : (c.shift n).right = c.right.shift n := rfl

/-- Shifting a co-`t`-structure by `0 : ℤ` is the identity. -/
@[simp]
theorem shift_zero (c : CoTStructure D) : c.shift 0 = c := by
  ext X
  simp

/-- Shift additivity `(c.shift b).shift a = c.shift (a + b)`. -/
theorem shift_shift (c : CoTStructure D) (a b : ℤ) :
    (c.shift b).shift a = c.shift (a + b) := by
  apply ext_right
  exact c.right.shift_shift a b (a + b) rfl

variable (D) in
/-- The extremal co-`t`-structure `(⊤, IsZero)` on `D`. -/
@[expose] def topZero : CoTStructure D where
  leftSet := Set.ofPred (⊤ : ObjectProperty D)
  rightSet := Set.ofPred (Limits.IsZero (C := D))
  le_shift_neg_one_left' _ _ := trivial
  le_shift_one_right' _ hX := (shiftFunctor D (1 : ℤ)).map_isZero hX
  zero'' _ _ f _ hY := hY.eq_of_tgt f 0
  exists_triangle' Z := by
    let e : (Z⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧ ≅ Z :=
      (shiftFunctorCompIsoId D (1 : ℤ) (-1 : ℤ) (by lia)).app Z
    refine ⟨Z⟦(1 : ℤ)⟧, 0, trivial, isZero_zero D, e.hom, 0, 0, ?_⟩
    exact isomorphic_distinguished _ (contractible_distinguished Z) _
      (Triangle.isoMk _ _ e (Iso.refl _) (Iso.refl _)
        (by simp [contractibleTriangle])
        (by simp [contractibleTriangle])
        (by simp [contractibleTriangle]))

@[simp] lemma topZero_left : (topZero D).left = ⊤ := rfl

@[simp] lemma topZero_right : (topZero D).right = Limits.IsZero (C := D) := rfl

variable (D) in
/-- The extremal co-`t`-structure `(IsZero, ⊤)` on `D`. -/
@[expose] def zeroTop : CoTStructure D where
  leftSet := Set.ofPred (Limits.IsZero (C := D))
  rightSet := Set.ofPred (⊤ : ObjectProperty D)
  le_shift_neg_one_left' _ hX := (shiftFunctor D (-1 : ℤ)).map_isZero hX
  le_shift_one_right' _ _ := trivial
  zero'' _ _ f hX _ := ((shiftFunctor D (-1 : ℤ)).map_isZero hX).eq_of_src f 0
  exists_triangle' Z := by
    let e0 : (0 : D)⟦(-1 : ℤ)⟧ ≅ (0 : D) :=
      IsZero.iso ((shiftFunctor D (-1 : ℤ)).map_isZero (isZero_zero D)) (isZero_zero D)
    refine ⟨0, Z, isZero_zero D, trivial, 0, 𝟙 Z, 0, ?_⟩
    exact isomorphic_distinguished _ (contractible_distinguished₁ Z) _
      (Triangle.isoMk _ _ e0 (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp))

@[simp] lemma zeroTop_left : (zeroTop D).left = Limits.IsZero (C := D) := rfl

@[simp] lemma zeroTop_right : (zeroTop D).right = ⊤ := rfl

/-! ### Opposite-category duality -/

/-- The opposite co-`t`-structure `(c.right.op, c.left.op)` on `Dᵒᵖ`. -/
@[expose] def op (c : CoTStructure D) : CoTStructure Dᵒᵖ where
  leftSet := Set.ofPred c.right.op
  rightSet := Set.ofPred c.left.op
  le_shift_neg_one_left' X hX := IsCosuspended.le_shift_neg_one (P := c.right.op) X hX
  le_shift_one_right' X hX := IsSuspended.le_shift_one (P := c.left.op) X hX
  zero'' {X Y} f hX hY := by
    let eOp : X⟦(-1 : ℤ)⟧ ≅ Opposite.op (X.unop⟦(1 : ℤ)⟧) :=
      (shiftFunctorOpIso D (-1 : ℤ) (1 : ℤ) (by lia)).app X
    rw [← cancel_epi eOp.inv, comp_zero]
    apply Quiver.Hom.unop_inj
    simp only [unop_zero]
    exact c.zero_shift_one (eOp.inv ≫ f).unop hY hX
  exists_triangle' Z := by
    obtain ⟨A, B, hA, hB, f, g, h, hT⟩ := c.exists_triangle (Z.unop⟦(-1 : ℤ)⟧)
    have hTs := Triangle.shift_distinguished _ hT (1 : ℤ)
    let T1 := (Triangle.shiftFunctor D (1 : ℤ)).obj (Triangle.mk f g h)
    let e₁ : A ≅ T1.obj₁ :=
      (shiftFunctorCompIsoId D (-1 : ℤ) (1 : ℤ) (by lia)).symm.app A
    let e₂ : Z.unop ≅ T1.obj₂ :=
      (shiftFunctorCompIsoId D (-1 : ℤ) (1 : ℤ) (by lia)).symm.app Z.unop
    let e₃ : (((Opposite.op B)⟦(-1 : ℤ)⟧ : Dᵒᵖ).unop) ≅ T1.obj₃ :=
      ((shiftFunctorOpIso D (-1 : ℤ) (1 : ℤ) (by lia)).app (Opposite.op B)).unop.symm
    have hT2 := triangle_mk_distinguished_of_iso T1 hTs e₁ e₂ e₃
    exact ⟨Opposite.op B, Opposite.op A, hB, hA, _, _, _, Pretriangulated.op_distinguished _ hT2⟩

@[simp, grind =] lemma op_left (c : CoTStructure D) : c.op.left = c.right.op := rfl

@[simp, grind =] lemma op_right (c : CoTStructure D) : c.op.right = c.left.op := rfl

/-- Un-oppositing a co-`t`-structure `(c.right.unop, c.left.unop)` from `Dᵒᵖ` to `D`. -/
@[expose] def unop (c : CoTStructure Dᵒᵖ) : CoTStructure D where
  leftSet := Set.ofPred c.right.unop
  rightSet := Set.ofPred c.left.unop
  le_shift_neg_one_left' X hX := IsCosuspended.le_shift_neg_one (P := c.right.unop) X hX
  le_shift_one_right' X hX := IsSuspended.le_shift_one (P := c.left.unop) X hX
  zero'' {X Y} f hX hY := by
    apply Quiver.Hom.op_inj
    simp only [op_zero]
    let eOp : (Opposite.op X)⟦(1 : ℤ)⟧ ≅ Opposite.op (X⟦(-1 : ℤ)⟧) :=
      (shiftFunctorOpIso D (1 : ℤ) (-1 : ℤ) (by lia)).app (Opposite.op X)
    rw [← cancel_mono eOp.inv, zero_comp]
    exact c.zero_shift_one (f.op ≫ eOp.inv) hY hX
  exists_triangle' Z := by
    let Z1 : Dᵒᵖ := (Opposite.op Z)⟦(-1 : ℤ)⟧
    obtain ⟨A, B, hA, hB, f, g, h, hT⟩ := c.exists_triangle Z1
    have hTs := Triangle.shift_distinguished _ hT (1 : ℤ)
    let T1 := (Triangle.shiftFunctor Dᵒᵖ (1 : ℤ)).obj (Triangle.mk f g h)
    let e₁ : A ≅ T1.obj₁ :=
      (shiftFunctorCompIsoId Dᵒᵖ (-1 : ℤ) (1 : ℤ) (by lia)).symm.app A
    let e₂ : Opposite.op Z ≅ T1.obj₂ :=
      (shiftFunctorCompIsoId Dᵒᵖ (-1 : ℤ) (1 : ℤ) (by lia)).symm.app (Opposite.op Z)
    let e₃ : Opposite.op (B.unop⟦(-1 : ℤ)⟧) ≅ T1.obj₃ :=
      ((shiftFunctorOpIso D (1 : ℤ) (-1 : ℤ) (by lia)).app B).symm
    have hT2 := triangle_mk_distinguished_of_iso T1 hTs e₁ e₂ e₃
    exact ⟨B.unop, A.unop, hB, hA, _, _, _, Pretriangulated.unop_distinguished _ hT2⟩

@[simp, grind =] lemma unop_left (c : CoTStructure Dᵒᵖ) : c.unop.left = c.right.unop := rfl

@[simp, grind =] lemma unop_right (c : CoTStructure Dᵒᵖ) : c.unop.right = c.left.unop := rfl

/-- Un-oppositing `c.op` recovers `c`. -/
@[simp] theorem unop_op (c : CoTStructure D) : c.op.unop = c := ext_right rfl

/-- Oppositing `c.unop` recovers `c`. -/
@[simp] theorem op_unop (c : CoTStructure Dᵒᵖ) : c.unop.op = c := ext_right rfl

variable (D) in
/-- Canonical opposite-duality bijection between co-`t`-structures on `D` and on `Dᵒᵖ`. -/
@[expose] def opEquiv : CoTStructure D ≃ CoTStructure Dᵒᵖ where
  toFun := op
  invFun := unop
  left_inv := unop_op
  right_inv := op_unop

@[simp, grind =] lemma opEquiv_apply (c : CoTStructure D) : opEquiv D c = c.op := rfl

@[simp, grind =]
lemma opEquiv_symm_apply (c : CoTStructure Dᵒᵖ) : (opEquiv D).symm c = c.unop := rfl

/-! ### Bounded-above, bounded-below, and bounded co-`t`-structures -/

/-- A co-`t`-structure `c` is **bounded above** if every object of `D` shifts into `c.right`
($\bigcup_{i \in \mathbb{Z}} \mathcal{B}[i] = \mathcal{D}$). -/
@[expose] def IsBoundedAbove (c : CoTStructure D) : Prop :=
  ∀ X : D, ∃ i : ℤ, c.right (X⟦i⟧)

/-- Propositional unfolding of `CoTStructure.IsBoundedAbove`. -/
lemma isBoundedAbove_def (c : CoTStructure D) :
    c.IsBoundedAbove = (∀ X : D, ∃ i : ℤ, c.right (X⟦i⟧)) := rfl

@[grind =]
lemma isBoundedAbove_iff (c : CoTStructure D) :
    c.IsBoundedAbove ↔ ∀ X : D, ∃ i : ℤ, c.right (X⟦i⟧) := Iff.rfl

/-- A co-`t`-structure `c` is **bounded below** if every object of `D` shifts into `c.left`
($\bigcup_{i \in \mathbb{Z}} \mathcal{A}[i] = \mathcal{D}$). -/
@[expose] def IsBoundedBelow (c : CoTStructure D) : Prop :=
  ∀ X : D, ∃ i : ℤ, c.left (X⟦i⟧)

/-- Propositional unfolding of `CoTStructure.IsBoundedBelow`. -/
lemma isBoundedBelow_def (c : CoTStructure D) :
    c.IsBoundedBelow = (∀ X : D, ∃ i : ℤ, c.left (X⟦i⟧)) := rfl

@[grind =]
lemma isBoundedBelow_iff (c : CoTStructure D) :
    c.IsBoundedBelow ↔ ∀ X : D, ∃ i : ℤ, c.left (X⟦i⟧) := Iff.rfl

/-- A co-`t`-structure `c` is **bounded** if it is both bounded above and bounded below. -/
@[expose] def IsBounded (c : CoTStructure D) : Prop :=
  c.IsBoundedAbove ∧ c.IsBoundedBelow

/-- Propositional unfolding of `CoTStructure.IsBounded`. -/
lemma isBounded_def (c : CoTStructure D) :
    c.IsBounded = (c.IsBoundedAbove ∧ c.IsBoundedBelow) := rfl

@[simp, grind =]
lemma isBounded_iff (c : CoTStructure D) :
    c.IsBounded ↔ c.IsBoundedAbove ∧ c.IsBoundedBelow := Iff.rfl

/-- Essential shift-union characterization of `IsBoundedAbove`: every `X : D` is isomorphic to
`B⟦i⟧` for some `i : ℤ` and `B` in `c.right`. -/
theorem isBoundedAbove_iff_exists_iso_shift (c : CoTStructure D) :
    c.IsBoundedAbove ↔ ∀ X : D, ∃ (i : ℤ) (B : D), c.right B ∧ Nonempty (X ≅ B⟦i⟧) := by
  rw [isBoundedAbove_iff]
  refine forall_congr' fun X ↦ ?_
  rw [← triangCores_iff_exists_shift_int_of_isSuspended c.right,
    triangCores_iff_exists_obj_shift_iso_of_isSuspended c.right]

/-- Coresolution characterization of `IsBoundedAbove` via Wei's shift-union theorem:
`c.IsBoundedAbove ↔ triangCores c.right = ⊤`. -/
theorem isBoundedAbove_iff_triangCores_eq_top (c : CoTStructure D) :
    c.IsBoundedAbove ↔ triangCores c.right = ⊤ := by
  rw [isBoundedAbove_iff, eq_top_iff]
  refine ⟨fun h X _ ↦ (triangCores_iff_exists_shift_int_of_isSuspended c.right X).mpr (h X),
    fun h X ↦ (triangCores_iff_exists_shift_int_of_isSuspended c.right X).mp (h X trivial)⟩

/-- Essential shift-union characterization of `IsBoundedBelow`: every `X : D` is isomorphic to
`A⟦i⟧` for some `i : ℤ` and `A` in `c.left`. -/
theorem isBoundedBelow_iff_exists_iso_shift (c : CoTStructure D) :
    c.IsBoundedBelow ↔ ∀ X : D, ∃ (i : ℤ) (A : D), c.left A ∧ Nonempty (X ≅ A⟦i⟧) := by
  rw [isBoundedBelow_iff]
  refine forall_congr' fun X ↦ ?_
  rw [← triangRes_iff_exists_shift_int_of_isCosuspended c.left,
    triangRes_iff_exists_obj_shift_iso_of_isCosuspended c.left]

/-- Resolution characterization of `IsBoundedBelow` via the dual Wei shift-union theorem:
`c.IsBoundedBelow ↔ triangRes c.left = ⊤`. -/
theorem isBoundedBelow_iff_triangRes_eq_top (c : CoTStructure D) :
    c.IsBoundedBelow ↔ triangRes c.left = ⊤ := by
  rw [isBoundedBelow_iff, eq_top_iff]
  refine ⟨fun h X _ ↦ (triangRes_iff_exists_shift_int_of_isCosuspended c.left X).mpr (h X),
    fun h X ↦ (triangRes_iff_exists_shift_int_of_isCosuspended c.left X).mp (h X trivial)⟩

/-- Opposite duality swaps `IsBoundedAbove` and `IsBoundedBelow`. -/
@[simp, grind =]
theorem isBoundedAbove_op_iff (c : CoTStructure D) :
    c.op.IsBoundedAbove ↔ c.IsBoundedBelow := by
  rw [isBoundedAbove_iff, isBoundedBelow_iff]
  constructor
  · intro h X
    obtain ⟨i, hi⟩ := h (Opposite.op X)
    exact ⟨-i, c.left.prop_of_iso
      (((shiftFunctorOpIso D i (-i) (by lia)).app (Opposite.op X)).unop.symm) hi⟩
  · intro h Y
    obtain ⟨i, hi⟩ := h Y.unop
    exact ⟨-i, c.left.prop_of_iso
      (((shiftFunctorOpIso D (-i) i (by lia)).app Y).unop) hi⟩

/-- Opposite duality swaps `IsBoundedBelow` and `IsBoundedAbove`. -/
@[simp, grind =]
theorem isBoundedBelow_op_iff (c : CoTStructure D) :
    c.op.IsBoundedBelow ↔ c.IsBoundedAbove := by
  rw [isBoundedBelow_iff, isBoundedAbove_iff]
  constructor
  · intro h X
    obtain ⟨i, hi⟩ := h (Opposite.op X)
    exact ⟨-i, c.right.prop_of_iso
      (((shiftFunctorOpIso D i (-i) (by lia)).app (Opposite.op X)).unop.symm) hi⟩
  · intro h Y
    obtain ⟨i, hi⟩ := h Y.unop
    exact ⟨-i, c.right.prop_of_iso
      (((shiftFunctorOpIso D (-i) i (by lia)).app Y).unop) hi⟩

/-- Opposite duality preserves `IsBounded`. -/
@[grind =]
theorem isBounded_op_iff (c : CoTStructure D) :
    c.op.IsBounded ↔ c.IsBounded := by
  rw [isBounded_iff, isBounded_iff, isBoundedAbove_op_iff, isBoundedBelow_op_iff, and_comm]

/-! ### Ambient special-approximation bijection -/

/-- The right class `c.right` of any co-`t`-structure is specially covariantly finite in `⊤`. -/
theorem isSpeciallyCovariantlyFiniteIn_top_right (c : CoTStructure D) :
    IsSpeciallyCovariantlyFiniteIn c.right ⊤ := by
  intro X _
  obtain ⟨A, B, hA, hB, f, g, h, hT⟩ := c.exists_triangle X
  have hAZ : c.left ((A⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧) :=
    c.left.prop_of_iso ((shiftFunctorCompIsoId D (-1 : ℤ) (1 : ℤ) (by lia)).symm.app A) hA
  refine ⟨B, (A⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧, g, h, -f⟦(1 : ℤ)⟧', rot_of_distTriang _ hT, hB,
    fun B' hB' φ ↦ c.zero_shift_one φ hAZ hB'⟩

/-- Inverse constructor building a co-`t`-structure from a suspended, retract-stable object
property `B` that is specially covariantly finite in `⊤`. -/
@[expose] def ofSpeciallyCovariantlyFinite (B : ObjectProperty D) [IsSuspended B]
    [B.IsStableUnderRetracts] (hB : IsSpeciallyCovariantlyFiniteIn B ⊤) : CoTStructure D where
  leftSet := Set.ofPred (B.leftOrthogonal.shift (-1 : ℤ))
  rightSet := Set.ofPred B
  le_shift_neg_one_left' X hX Y f hY := by
    apply (shiftFunctor D (1 : ℤ)).map_injective
    rw [Functor.map_zero]
    let e : X⟦(-1 : ℤ)⟧ ≅ ((X⟦(-1 : ℤ)⟧)⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧ :=
      (shiftFunctorCompIsoId D (-1 : ℤ) (1 : ℤ) (by lia)).symm.app (X⟦(-1 : ℤ)⟧)
    rw [← cancel_epi e.hom, comp_zero]
    exact hX (e.hom ≫ f⟦(1 : ℤ)⟧') (IsSuspended.le_shift_one Y hY)
  le_shift_one_right' := IsSuspended.le_shift_one
  zero'' _ _ f hX hY := hX f hY
  exists_triangle' Z := by
    obtain ⟨B₀, C₀, g₀, h₀, k₀, hT₀, hBB₀, hvan⟩ := hB (X := Z) trivial
    have hC₀ : (B.leftOrthogonal.shift (-1 : ℤ)) C₀ := fun B' ψ hB' ↦ by
      apply (shiftFunctor D (1 : ℤ)).map_injective
      rw [Functor.map_zero]
      let e : C₀ ≅ (C₀⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧ :=
        (shiftFunctorCompIsoId D (-1 : ℤ) (1 : ℤ) (by lia)).symm.app C₀
      rw [← cancel_epi e.hom, comp_zero]
      exact hvan hB' (e.hom ≫ ψ⟦(1 : ℤ)⟧')
    exact ⟨C₀, B₀, hC₀, hBB₀, _, _, _, inv_rot_of_distTriang _ hT₀⟩

@[simp, grind =]
lemma ofSpeciallyCovariantlyFinite_right (B : ObjectProperty D) [IsSuspended B]
    [B.IsStableUnderRetracts] (hB : IsSpeciallyCovariantlyFiniteIn B ⊤) :
    (ofSpeciallyCovariantlyFinite B hB).right = B := rfl

@[simp, grind =]
lemma ofSpeciallyCovariantlyFinite_left (B : ObjectProperty D) [IsSuspended B]
    [B.IsStableUnderRetracts] (hB : IsSpeciallyCovariantlyFiniteIn B ⊤) :
    (ofSpeciallyCovariantlyFinite B hB).left = B.leftOrthogonal.shift (-1 : ℤ) := rfl

end General

end CoTStructure

section Equivalences

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Bijection between co-`t`-structures on `D` and suspended, retract-stable object properties that
are specially covariantly finite in `⊤`. -/
@[expose] def coTStructureEquivSpeciallyCovariantlyFinite :
    CoTStructure D ≃
      {B : ObjectProperty D //
        IsSuspended B ∧ B.IsStableUnderRetracts ∧ IsSpeciallyCovariantlyFiniteIn B ⊤} where
  toFun c := ⟨c.right, c.isSuspended_right, c.isStableUnderRetracts_right,
    c.isSpeciallyCovariantlyFiniteIn_top_right⟩
  invFun B :=
    let _ := B.2.1; let _ := B.2.2.1
    CoTStructure.ofSpeciallyCovariantlyFinite B.1 B.2.2.2
  left_inv _ := CoTStructure.ext_right rfl
  right_inv _ := Subtype.ext rfl

@[simp, grind =]
lemma coTStructureEquivSpeciallyCovariantlyFinite_apply_coe (c : CoTStructure D) :
    (coTStructureEquivSpeciallyCovariantlyFinite c : ObjectProperty D) = c.right := rfl

@[simp, grind =]
lemma coTStructureEquivSpeciallyCovariantlyFinite_symm_apply_right
    (B : {B : ObjectProperty D //
      IsSuspended B ∧ B.IsStableUnderRetracts ∧ IsSpeciallyCovariantlyFiniteIn B ⊤}) :
    (coTStructureEquivSpeciallyCovariantlyFinite.symm B).right = B.1 := rfl

@[simp, grind =]
lemma coTStructureEquivSpeciallyCovariantlyFinite_symm_apply_left
    (B : {B : ObjectProperty D //
      IsSuspended B ∧ B.IsStableUnderRetracts ∧ IsSpeciallyCovariantlyFiniteIn B ⊤}) :
    (coTStructureEquivSpeciallyCovariantlyFinite.symm B).left =
      B.1.leftOrthogonal.shift (-1 : ℤ) := rfl

/-! ### Subcategory bridge on `P.FullSubcategory` -/

/-- When `P` is a retract-stable triangulated subcategory and `Q` on `P.FullSubcategory` is
suspended and retract-stable, `Q.strictMap P.ι` is suspended in `D`. -/
theorem isSuspended_strictMap_ι {P : ObjectProperty D} [P.IsTriangulated]
    [P.IsStableUnderRetracts] (Q : ObjectProperty P.FullSubcategory) [IsSuspended Q]
    [Q.IsStableUnderRetracts] : IsSuspended (Q.strictMap P.ι) where
  toContainsZero := ⟨⟨P.ι.obj 0, P.ι.map_isZero (isZero_zero _),
    (strictMap_ι_iff' Q _).mpr ⟨(0 : P.FullSubcategory).property, Q.prop_zero⟩⟩⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦ by
    obtain ⟨hP₁, hQ₁⟩ := (strictMap_ι_iff' Q T.obj₁).mp h₁
    obtain ⟨hP₃, hQ₃⟩ := (strictMap_ι_iff' Q T.obj₃).mp h₃
    have hP₂ : P T.obj₂ := P.ext_of_isTriangulatedClosed₂ T hT hP₁ hP₃
    obtain ⟨T', hT', ⟨e⟩⟩ := P.exists_distTriang_mapTriangle_iso hT hP₁ hP₂
    let e₁ : P.ι.obj T'.obj₁ ≅ P.ι.obj ⟨T.obj₁, hP₁⟩ := Triangle.π₁.mapIso e
    let e₃ : P.ι.obj T'.obj₃ ≅ P.ι.obj ⟨T.obj₃, hP₃⟩ := Triangle.π₃.mapIso e
    have hQ₁' : Q T'.obj₁ := Q.prop_of_iso (P.fullyFaithfulι.preimageIso e₁).symm hQ₁
    have hQ₃' : Q T'.obj₃ := Q.prop_of_iso (P.fullyFaithfulι.preimageIso e₃).symm hQ₃
    have hQ₂' : Q T'.obj₂ := Q.ext_of_isTriangulatedClosed₂ T' hT' hQ₁' hQ₃'
    exact (Q.strictMap P.ι).prop_of_iso (Triangle.π₂.mapIso e : T'.obj₂.obj ≅ T.obj₂)
      ((strictMap_ι_iff' Q _).mpr ⟨T'.obj₂.property, hQ₂'⟩)
  le_shift_one Z hZ := by
    obtain ⟨hPZ, hQZ⟩ := (strictMap_ι_iff' Q Z).mp hZ
    let X' : P.FullSubcategory := ⟨Z, hPZ⟩
    have hQZ1 : Q (X'⟦(1 : ℤ)⟧) := IsSuspended.le_shift_one X' hQZ
    let eS : (X'⟦(1 : ℤ)⟧).obj ≅ X'.obj⟦(1 : ℤ)⟧ := (P.ι.commShiftIso (1 : ℤ)).app X'
    exact (Q.strictMap P.ι).prop_of_iso eS
      ((strictMap_ι_iff' Q _).mpr ⟨(X'⟦(1 : ℤ)⟧).property, hQZ1⟩)

/-- Pulling a suspended property `Y` back along a triangulated subcategory inclusion `P.ι` yields a
suspended property on `P.FullSubcategory`. -/
instance instIsSuspendedInverseImageι {P : ObjectProperty D} [P.IsTriangulated]
    (Y : ObjectProperty D) [IsSuspended Y] : IsSuspended (Y.inverseImage P.ι) where
  toContainsZero := ⟨⟨0, isZero_zero _, Y.prop_of_isZero (P.ι.map_isZero (isZero_zero _))⟩⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦
    Y.ext_of_isTriangulatedClosed₂ _ (P.ι.map_distinguished T hT) h₁ h₃
  le_shift_one X hX := by
    let eS : (X⟦(1 : ℤ)⟧).obj ≅ X.obj⟦(1 : ℤ)⟧ := (P.ι.commShiftIso (1 : ℤ)).app X
    exact Y.prop_of_iso eS.symm (IsSuspended.le_shift_one X.obj hX)

/-- Pushing a specially covariantly finite property `Q` on `P.FullSubcategory` forward along `P.ι`
yields a property specially covariantly finite in `P`. -/
theorem isSpeciallyCovariantlyFiniteIn_of_strictMap_ι {P : ObjectProperty D}
    [P.IsTriangulated] [P.IsStableUnderRetracts] (Q : ObjectProperty P.FullSubcategory)
    (hQ : IsSpeciallyCovariantlyFiniteIn Q ⊤) :
    IsSpeciallyCovariantlyFiniteIn (Q.strictMap P.ι) P := by
  intro X hPX
  obtain ⟨B', C', f', g', k', hT', hQB', hvan'⟩ := hQ (X := (⟨X, hPX⟩ : P.FullSubcategory)) trivial
  have hTm : P.ι.mapTriangle.obj (Triangle.mk f' g' k') ∈ distTriang D :=
    P.ι.map_distinguished _ hT'
  refine ⟨B'.obj, C'.obj, (P.ι.mapTriangle.obj (Triangle.mk f' g' k')).mor₁,
    (P.ι.mapTriangle.obj (Triangle.mk f' g' k')).mor₂,
    (P.ι.mapTriangle.obj (Triangle.mk f' g' k')).mor₃, hTm,
    (strictMap_ι_iff' Q B'.obj).mpr ⟨B'.property, hQB'⟩, fun A hYA φ ↦ ?_⟩
  obtain ⟨hPA, hQA⟩ := (strictMap_ι_iff' Q A).mp hYA
  let A' : P.FullSubcategory := ⟨A, hPA⟩
  let eShift : (A'⟦(1 : ℤ)⟧).obj ≅ A⟦(1 : ℤ)⟧ := (P.ι.commShiftIso (1 : ℤ)).app A'
  have hpre : P.fullyFaithfulι.preimage (φ ≫ eShift.inv) = 0 := hvan' hQA _
  have hmap : φ ≫ eShift.inv = 0 := by simpa using congrArg P.ι.map hpre
  rwa [← cancel_mono eShift.inv, zero_comp]

/-- Pulling back a property `Y ≤ P` specially covariantly finite in `P` along `P.ι` yields a
property specially covariantly finite in `⊤` on `P.FullSubcategory`. -/
theorem isSpeciallyCovariantlyFiniteIn_top_inverseImage_ι {P Y : ObjectProperty D}
    [P.IsTriangulated] [P.IsStableUnderRetracts] [Y.IsClosedUnderIsomorphisms] (hYP : Y ≤ P)
    (hY : IsSpeciallyCovariantlyFiniteIn Y P) :
    IsSpeciallyCovariantlyFiniteIn (Y.inverseImage P.ι) ⊤ := by
  intro X' _
  obtain ⟨B, C, f, g, k, hT, hYB, hvan⟩ := hY X'.property
  have hPB : P B := hYP B hYB
  obtain ⟨T', hT', ⟨e⟩⟩ := P.exists_distTriang_mapTriangle_iso hT X'.property hPB
  let e₁ : T'.obj₁ ≅ X' :=
    P.fullyFaithfulι.preimageIso (Triangle.π₁.mapIso e : P.ι.obj T'.obj₁ ≅ P.ι.obj X')
  have hT'' : Triangle.mk (e₁.inv ≫ T'.mor₁) T'.mor₂ (T'.mor₃ ≫ e₁.hom⟦(1 : ℤ)⟧') ∈
      distTriang P.FullSubcategory :=
    isomorphic_distinguished _ hT' _
      (Triangle.isoMk _ _ e₁.symm (Iso.refl _) (Iso.refl _) (by simp) (by simp)
        (by dsimp; simp [← Functor.map_comp]))
  have hYB' : (Y.inverseImage P.ι) T'.obj₂ :=
    Y.prop_of_iso (Triangle.π₂.mapIso e : T'.obj₂.obj ≅ B).symm hYB
  refine ⟨T'.obj₂, T'.obj₃, e₁.inv ≫ T'.mor₁, T'.mor₂, T'.mor₃ ≫ e₁.hom⟦(1 : ℤ)⟧',
    hT'', hYB', fun A' hYA' φ' ↦ ?_⟩
  let e₃ : T'.obj₃.obj ≅ C := Triangle.π₃.mapIso e
  let eShift : (A'⟦(1 : ℤ)⟧).obj ≅ A'.obj⟦(1 : ℤ)⟧ := (P.ι.commShiftIso (1 : ℤ)).app A'
  have h0 : e₃.inv ≫ P.ι.map φ' ≫ eShift.hom = 0 := hvan hYA' _
  have h1 : P.ι.map φ' ≫ eShift.hom = 0 := by rw [← cancel_epi e₃.inv, comp_zero]; exact h0
  have h2 : P.ι.map φ' = 0 := by rw [← cancel_mono eShift.hom, zero_comp]; exact h1
  exact P.ι.map_injective (by simpa using h2)

/-- Compatibility of `triangCores` under `strictMap P.ι` for a suspended retract-stable property
`Q` on `P.FullSubcategory`. -/
theorem triangCores_strictMap_ι_eq_iff {P : ObjectProperty D} [P.IsTriangulated]
    [P.IsStableUnderRetracts] (Q : ObjectProperty P.FullSubcategory) [IsSuspended Q]
    [Q.IsStableUnderRetracts] :
    triangCores (Q.strictMap P.ι) = P ↔ triangCores Q = ⊤ := by
  let _ : IsSuspended (Q.strictMap P.ι) := isSuspended_strictMap_ι Q
  have hle : triangCores (Q.strictMap P.ι) ≤ P := by
    intro Z hZ
    obtain ⟨i, hi⟩ := (triangCores_iff_exists_shift_int_of_isSuspended (Q.strictMap P.ι) Z).mp hZ
    exact (P.prop_shift_iff_of_isStableUnderShift Z i).mp (strictMap_ι_le Q (Z⟦i⟧) hi)
  constructor
  · intro h
    rw [eq_top_iff]
    intro X' _
    have hZX : triangCores (Q.strictMap P.ι) X'.obj := by
      rw [h]
      exact X'.property
    obtain ⟨i, hi⟩ :=
      (triangCores_iff_exists_shift_int_of_isSuspended (Q.strictMap P.ι) _).mp hZX
    rw [triangCores_iff_exists_shift_int_of_isSuspended Q]
    let eS : (X'⟦i⟧).obj ≅ X'.obj⟦i⟧ := (P.ι.commShiftIso i).app X'
    have hi' : (Q.strictMap P.ι) (P.ι.obj (X'⟦i⟧)) := (Q.strictMap P.ι).prop_of_iso eS.symm hi
    exact ⟨i, by
      simpa [prop_inverseImage_iff] using
        congr_fun (inverseImage_ι_strictMap_ι (X := P) Q) (X'⟦i⟧) ▸ hi'⟩
  · intro h
    refine le_antisymm hle fun Z hPZ ↦ ?_
    let X' : P.FullSubcategory := ⟨Z, hPZ⟩
    have hQX : triangCores Q X' := h ▸ trivial
    obtain ⟨i, hi⟩ := (triangCores_iff_exists_shift_int_of_isSuspended Q X').mp hQX
    rw [triangCores_iff_exists_shift_int_of_isSuspended (Q.strictMap P.ι)]
    let eS : (X'⟦i⟧).obj ≅ Z⟦i⟧ := (P.ι.commShiftIso i).app X'
    exact ⟨i, (Q.strictMap P.ι).prop_of_iso eS
      ((strictMap_ι_iff' Q _).mpr ⟨(X'⟦i⟧).property, hi⟩)⟩

/-- Bijection between co-`t`-structures on `P.FullSubcategory` (for a retract-stable triangulated
subcategory `P`) and object properties `Y ≤ P` in `D` that are suspended, retract-stable, and
specially covariantly finite in `P`. -/
@[expose] noncomputable def coTStructureFullSubcategoryEquiv (P : ObjectProperty D)
    [P.IsTriangulated] [P.IsStableUnderRetracts] :
    CoTStructure P.FullSubcategory ≃
      {Y : ObjectProperty D //
        Y ≤ P ∧ IsSuspended Y ∧ Y.IsStableUnderRetracts ∧
        IsSpeciallyCovariantlyFiniteIn Y P} where
  toFun c :=
    ⟨c.right.strictMap P.ι, strictMap_ι_le c.right, isSuspended_strictMap_ι c.right,
      (by exact instIsStableUnderRetractsStrictMapι c.right),
      isSpeciallyCovariantlyFiniteIn_of_strictMap_ι c.right
        c.isSpeciallyCovariantlyFiniteIn_top_right⟩
  invFun Y :=
    let _ : IsSuspended Y.1 := Y.2.2.1
    let _ : Y.1.IsStableUnderRetracts := Y.2.2.2.1
    CoTStructure.ofSpeciallyCovariantlyFinite (Y.1.inverseImage P.ι)
      (isSpeciallyCovariantlyFiniteIn_top_inverseImage_ι Y.2.1 Y.2.2.2.2)
  left_inv c := CoTStructure.ext_right (inverseImage_ι_strictMap_ι c.right)
  right_inv Y := Subtype.ext (strictMap_ι_inverseImage_ι Y.2.1)

@[simp, grind =]
lemma coTStructureFullSubcategoryEquiv_apply_coe (P : ObjectProperty D) [P.IsTriangulated]
    [P.IsStableUnderRetracts] (c : CoTStructure P.FullSubcategory) :
    (coTStructureFullSubcategoryEquiv P c : ObjectProperty D) = c.right.strictMap P.ι := rfl

@[simp, grind =]
lemma coTStructureFullSubcategoryEquiv_symm_apply_right (P : ObjectProperty D) [P.IsTriangulated]
    [P.IsStableUnderRetracts]
    (Y : {Y : ObjectProperty D //
      Y ≤ P ∧ IsSuspended Y ∧ Y.IsStableUnderRetracts ∧ IsSpeciallyCovariantlyFiniteIn Y P}) :
    ((coTStructureFullSubcategoryEquiv P).symm Y).right = Y.1.inverseImage P.ι := rfl

/-- Bijection between **bounded-above** co-`t`-structures on `P.FullSubcategory` (for a
retract-stable triangulated subcategory `P`) and object properties `Y ≤ P` in `D` that are
suspended, retract-stable, specially covariantly finite in `P`, and satisfy `triangCores Y = P`. -/
@[expose] noncomputable def boundedAboveCoTStructureFullSubcategoryEquiv (P : ObjectProperty D)
    [P.IsTriangulated] [P.IsStableUnderRetracts] :
    {c : CoTStructure P.FullSubcategory // c.IsBoundedAbove} ≃
      {Y : ObjectProperty D // Y ≤ P ∧ IsSuspended Y ∧ Y.IsStableUnderRetracts ∧
        IsSpeciallyCovariantlyFiniteIn Y P ∧ triangCores Y = P} where
  toFun c :=
    ⟨c.1.right.strictMap P.ι, strictMap_ι_le c.1.right, isSuspended_strictMap_ι c.1.right,
      (by exact instIsStableUnderRetractsStrictMapι c.1.right),
      isSpeciallyCovariantlyFiniteIn_of_strictMap_ι c.1.right
        c.1.isSpeciallyCovariantlyFiniteIn_top_right,
      (triangCores_strictMap_ι_eq_iff c.1.right).mpr
        ((c.1.isBoundedAbove_iff_triangCores_eq_top).mp c.2)⟩
  invFun Y :=
    let c' := (coTStructureFullSubcategoryEquiv P).symm
      ⟨Y.1, Y.2.1, Y.2.2.1, Y.2.2.2.1, Y.2.2.2.2.1⟩
    ⟨c', (c'.isBoundedAbove_iff_triangCores_eq_top).mpr (by
      have hEq : c'.right.strictMap P.ι = Y.1 := strictMap_ι_inverseImage_ι Y.2.1
      exact (triangCores_strictMap_ι_eq_iff c'.right).mp (hEq.symm ▸ Y.2.2.2.2.2))⟩
  left_inv c := Subtype.ext ((coTStructureFullSubcategoryEquiv P).left_inv c.1)
  right_inv Y := Subtype.ext (strictMap_ι_inverseImage_ι Y.2.1)

@[simp, grind =]
lemma boundedAboveCoTStructureFullSubcategoryEquiv_apply_coe (P : ObjectProperty D)
    [P.IsTriangulated] [P.IsStableUnderRetracts]
    (c : {c : CoTStructure P.FullSubcategory // c.IsBoundedAbove}) :
    (boundedAboveCoTStructureFullSubcategoryEquiv P c : ObjectProperty D) =
      c.1.right.strictMap P.ι := rfl

@[simp, grind =]
lemma boundedAboveCoTStructureFullSubcategoryEquiv_symm_apply_right (P : ObjectProperty D)
    [P.IsTriangulated] [P.IsStableUnderRetracts]
    (Y : {Y : ObjectProperty D // Y ≤ P ∧ IsSuspended Y ∧ Y.IsStableUnderRetracts ∧
      IsSpeciallyCovariantlyFiniteIn Y P ∧ triangCores Y = P}) :
    (((boundedAboveCoTStructureFullSubcategoryEquiv P).symm Y).1).right =
      Y.1.inverseImage P.ι := rfl

/-- Ambient formula for the pushed-forward left class of
`(boundedAboveCoTStructureFullSubcategoryEquiv P).symm Y`: it equals
`Y.1.leftOrthogonal.shift (-1 : ℤ) ⊓ P`
($\{X \in \mathcal{P} \mid X[-1] \in {}^{\perp_0}\mathcal{Y}\}$). -/
theorem boundedAboveCoTStructureFullSubcategoryEquiv_symm_left_strictMap (P : ObjectProperty D)
    [P.IsTriangulated] [P.IsStableUnderRetracts]
    (Y : {Y : ObjectProperty D // Y ≤ P ∧ IsSuspended Y ∧ Y.IsStableUnderRetracts ∧
      IsSpeciallyCovariantlyFiniteIn Y P ∧ triangCores Y = P}) :
    (((boundedAboveCoTStructureFullSubcategoryEquiv P).symm Y).1).left.strictMap P.ι =
      Y.1.leftOrthogonal.shift (-1 : ℤ) ⊓ P := by
  let c := ((boundedAboveCoTStructureFullSubcategoryEquiv P).symm Y).1
  have hRightStrict : c.right.strictMap P.ι = Y.1 := strictMap_ι_inverseImage_ι Y.2.1
  have hOrth : c.right.leftOrthogonal = Y.1.leftOrthogonal.inverseImage P.ι := by
    rw [← inverseImage_ι_leftOrthogonal_strictMap_ι c.right, hRightStrict]
  ext Z
  rw [strictMap_ι_iff']
  constructor
  · rintro ⟨hPZ, hL⟩
    let X' : P.FullSubcategory := ⟨Z, hPZ⟩
    let eS : (X'⟦(-1 : ℤ)⟧).obj ≅ Z⟦(-1 : ℤ)⟧ := (P.ι.commShiftIso (-1 : ℤ)).app X'
    have hL1 : c.left X' := hL
    rw [c.left_eq, prop_shift_iff, hOrth, prop_inverseImage_iff] at hL1
    exact ⟨Y.1.leftOrthogonal.prop_of_iso eS hL1, hPZ⟩
  · rintro ⟨hYOrth, hPZ⟩
    let X' : P.FullSubcategory := ⟨Z, hPZ⟩
    let eS : (X'⟦(-1 : ℤ)⟧).obj ≅ Z⟦(-1 : ℤ)⟧ := (P.ι.commShiftIso (-1 : ℤ)).app X'
    refine ⟨hPZ, ?_⟩
    change c.left X'
    rw [c.left_eq, prop_shift_iff, hOrth, prop_inverseImage_iff]
    exact Y.1.leftOrthogonal.prop_of_iso eS.symm hYOrth

end Equivalences

end PaperLib.CategoryTheory.Triangulated

/-! ### Bondarko's stupid-truncation co-`t`-structure and concrete witnesses on `K(Mod-ℚ)` -/

namespace PaperLib.HomotopyCategory

universe v u

open _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.Limits
  _root_.CategoryTheory.Preadditive _root_.CategoryTheory.Pretriangulated
  _root_.CategoryTheory.Triangulated _root_.CategoryTheory.ObjectProperty _root_.HomotopyCategory
  PaperLib.CategoryTheory.Triangulated PaperLib.CategoryTheory.ObjectProperty ZeroObject
  ComplexShape ComplexShape.Embedding

section BondarkoClasses

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C]

/-- The left class $\mathcal{A}_{\mathrm{st}}$ of Bondarko's stupid-truncation co-`t`-structure on
`HomotopyCategory C (.up ℤ)`: retracts of complexes strictly supported in degrees `≥ 0`. -/
@[expose] def bondarkoLeft : ObjectProperty (HomotopyCategory C (.up ℤ)) :=
  (ObjectProperty.retractClosure fun X ↦
    ∃ K : CochainComplex C ℤ, K.IsStrictlyGE 0 ∧ (quotient C (.up ℤ)).obj K = X)

/-- The right class $\mathcal{B}_{\mathrm{st}}$ of Bondarko's stupid-truncation co-`t`-structure on
`HomotopyCategory C (.up ℤ)`: retracts of complexes strictly supported in degrees `≤ 0`. -/
@[expose] def bondarkoRight : ObjectProperty (HomotopyCategory C (.up ℤ)) :=
  (ObjectProperty.retractClosure fun X ↦
    ∃ L : CochainComplex C ℤ, L.IsStrictlyLE 0 ∧ (quotient C (.up ℤ)).obj L = X)

/-- `bondarkoLeft C` is stable under retracts. -/
instance instIsStableUnderRetractsBondarkoLeft : (bondarkoLeft C).IsStableUnderRetracts :=
  inferInstanceAs (ObjectProperty.retractClosure _).IsStableUnderRetracts

/-- `bondarkoRight C` is stable under retracts. -/
instance instIsStableUnderRetractsBondarkoRight : (bondarkoRight C).IsStableUnderRetracts :=
  inferInstanceAs (ObjectProperty.retractClosure _).IsStableUnderRetracts

end BondarkoClasses

section BondarkoCoTStructure

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- **Bondarko's stupid-truncation co-`t`-structure** (weight structure) on
`HomotopyCategory C (.up ℤ)` for any additive category `C` with zero object and binary
biproducts. -/
@[expose] noncomputable def bondarkoCoTStructure :
    CoTStructure (HomotopyCategory C (.up ℤ)) where
  leftSet := Set.ofPred (bondarkoLeft C)
  rightSet := Set.ofPred (bondarkoRight C)
  le_shift_neg_one_left' := by
    rintro X ⟨Y, ⟨K, hK, rfl⟩, ⟨r⟩⟩
    have hK1 : (K⟦(-1 : ℤ)⟧).IsStrictlyGE 1 := K.isStrictlyGE_shift 0 (-1 : ℤ) 1 (by lia)
    have hK0 : (K⟦(-1 : ℤ)⟧).IsStrictlyGE 0 := (K⟦(-1 : ℤ)⟧).isStrictlyGE_of_ge 0 1 (by lia)
    have hBase : (bondarkoLeft C) ((quotient C (.up ℤ)).obj (K⟦(-1 : ℤ)⟧)) :=
      le_retractClosure _ _ ⟨K⟦(-1 : ℤ)⟧, hK0, rfl⟩
    have hIso : ((quotient C (.up ℤ)).obj K)⟦(-1 : ℤ)⟧ ≅
        (quotient C (.up ℤ)).obj (K⟦(-1 : ℤ)⟧) :=
      ((quotient C (.up ℤ)).commShiftIso (-1 : ℤ)).symm.app K
    exact (bondarkoLeft C).prop_of_retract (r.map (shiftFunctor _ (-1 : ℤ)))
      ((bondarkoLeft C).prop_of_iso hIso.symm hBase)
  le_shift_one_right' := by
    rintro X ⟨Y, ⟨L, hL, rfl⟩, ⟨r⟩⟩
    have hL1 : (L⟦(1 : ℤ)⟧).IsStrictlyLE (-1) := L.isStrictlyLE_shift 0 (1 : ℤ) (-1) (by lia)
    have hL0 : (L⟦(1 : ℤ)⟧).IsStrictlyLE 0 := (L⟦(1 : ℤ)⟧).isStrictlyLE_of_le (-1) 0 (by lia)
    have hBase : (bondarkoRight C) ((quotient C (.up ℤ)).obj (L⟦(1 : ℤ)⟧)) :=
      le_retractClosure _ _ ⟨L⟦(1 : ℤ)⟧, hL0, rfl⟩
    have hIso : ((quotient C (.up ℤ)).obj L)⟦(1 : ℤ)⟧ ≅
        (quotient C (.up ℤ)).obj (L⟦(1 : ℤ)⟧) :=
      ((quotient C (.up ℤ)).commShiftIso (1 : ℤ)).symm.app L
    exact (bondarkoRight C).prop_of_retract (r.map (shiftFunctor _ (1 : ℤ)))
      ((bondarkoRight C).prop_of_iso hIso.symm hBase)
  zero'' := by
    rintro X Y f ⟨X₀, ⟨K, hK, rfl⟩, ⟨rX⟩⟩ ⟨Y₀, ⟨L, hL, rfl⟩, ⟨rY⟩⟩
    let rX' := rX.map (shiftFunctor _ (-1 : ℤ))
    suffices hmid : ∀ g : ((quotient C (.up ℤ)).obj K)⟦(-1 : ℤ)⟧ ⟶ (quotient C (.up ℤ)).obj L,
        g = 0 by
      have hfac : rX'.i ≫ (rX'.r ≫ f ≫ rY.i) ≫ rY.r = f := by
        simp [rX'.retract_assoc, rY.retract]
      rw [← hfac, hmid (rX'.r ≫ f ≫ rY.i), zero_comp, comp_zero]
    intro g
    let eK : (quotient C (.up ℤ)).obj (K⟦(-1 : ℤ)⟧) ≅ ((quotient C (.up ℤ)).obj K)⟦(-1 : ℤ)⟧ :=
      ((quotient C (.up ℤ)).commShiftIso (-1 : ℤ)).app K
    rw [← cancel_epi eK.hom, comp_zero]
    obtain ⟨φ, hφ⟩ := (quotient C (.up ℤ)).map_surjective (eK.hom ≫ g)
    have hK1 : (K⟦(-1 : ℤ)⟧).IsStrictlyGE 1 := K.isStrictlyGE_shift 0 (-1 : ℤ) 1 (by lia)
    have hφ0 : φ = 0 := (embeddingUpInt_areComplementary 0 1 (by lia)).symm.hom_ext φ
    rw [← hφ, hφ0, Functor.map_zero]
  exists_triangle' Z := by
    obtain ⟨M, rfl⟩ := Z.quotient_obj_surjective
    let M₁ : CochainComplex C ℤ := M.stupidTrunc (embeddingUpIntGE 1)
    let B₀ : CochainComplex C ℤ := M.stupidTrunc (embeddingUpIntLE 0)
    have hcomp0 : M.ιStupidTrunc (embeddingUpIntGE 1) ≫ M.πStupidTrunc (embeddingUpIntLE 0) = 0 :=
      (embeddingUpInt_areComplementary 0 1 (by lia)).symm.hom_ext _
    let S : ShortComplex (CochainComplex C ℤ) :=
      ShortComplex.mk (M.ιStupidTrunc (embeddingUpIntGE 1))
        (M.πStupidTrunc (embeddingUpIntLE 0)) hcomp0
    let σ : ∀ n : ℤ, (S.map (HomologicalComplex.eval C (.up ℤ) n)).Splitting := fun n ↦ by
      by_cases hn : 1 ≤ n
      · let k : ℕ := (n - 1).toNat
        have hk : (embeddingUpIntGE 1).f k = n := by
          rw [embeddingUpIntGE_f]
          omega
        have hZ₃ : IsZero ((M.stupidTrunc (embeddingUpIntLE 0)).X n) :=
          M.isZero_stupidTrunc_X (embeddingUpIntLE 0) n
            ((notMem_range_embeddingUpIntLE_iff (p := 0) n).mpr (by omega))
        have hι : ∀ (j : ℕ) (hj : (embeddingUpIntGE 1).f j = n),
            (M.ιStupidTrunc (embeddingUpIntGE 1)).f n =
              (M.stupidTruncXIso (embeddingUpIntGE 1) hj).hom := by
          rintro j rfl
          rw [HomologicalComplex.ιStupidTrunc_f, HomologicalComplex.ιStupidTruncf_eq,
            ← HomologicalComplex.stupidTruncXIso_rfl]
        exact
          { r := (M.stupidTruncXIso (embeddingUpIntGE 1) hk).inv
            s := 0
            f_r := by dsimp [S]; rw [hι k hk, Iso.hom_inv_id]
            s_g := hZ₃.eq_of_src _ _
            id := by dsimp [S]; rw [hι k hk, comp_zero, add_zero, Iso.inv_hom_id] }
      · let k : ℕ := (-n).toNat
        have hk : (embeddingUpIntLE 0).f k = n := by
          rw [embeddingUpIntLE_f]
          omega
        have hZ₁ : IsZero ((M.stupidTrunc (embeddingUpIntGE 1)).X n) :=
          M.isZero_stupidTrunc_X (embeddingUpIntGE 1) n
            ((notMem_range_embeddingUpIntGE_iff (p := 1) n).mpr (by omega))
        have hπ : ∀ (j : ℕ) (hj : (embeddingUpIntLE 0).f j = n),
            (M.πStupidTrunc (embeddingUpIntLE 0)).f n =
              (M.stupidTruncXIso (embeddingUpIntLE 0) hj).inv := by
          rintro j rfl
          rw [HomologicalComplex.πStupidTrunc_f, HomologicalComplex.πStupidTruncf_eq,
            ← HomologicalComplex.stupidTruncXIso_rfl]
        exact
          { r := 0
            s := (M.stupidTruncXIso (embeddingUpIntLE 0) hk).hom
            f_r := hZ₁.eq_of_src _ _
            s_g := by dsimp [S]; rw [hπ k hk, Iso.hom_inv_id]
            id := by dsimp [S]; rw [hπ k hk, zero_comp, zero_add, Iso.inv_hom_id] }
    have hDist := CochainComplex.trianglehOfDegreewiseSplit_distinguished S σ
    let A₀ : CochainComplex C ℤ := M₁⟦(1 : ℤ)⟧
    have hA₀ : A₀.IsStrictlyGE 0 := M₁.isStrictlyGE_shift 1 (1 : ℤ) 0 (by lia)
    have hLeftA : (bondarkoLeft C) ((quotient C (.up ℤ)).obj A₀) :=
      le_retractClosure _ _ ⟨A₀, hA₀, rfl⟩
    have hRightB : (bondarkoRight C) ((quotient C (.up ℤ)).obj B₀) :=
      le_retractClosure _ _ ⟨B₀, inferInstance, rfl⟩
    let T_split := CochainComplex.trianglehOfDegreewiseSplit S σ
    let eA : ((quotient C (.up ℤ)).obj A₀)⟦(-1 : ℤ)⟧ ≅ T_split.obj₁ :=
      (((quotient C (.up ℤ)).commShiftIso (-1 : ℤ)).symm.app A₀) ≪≫
        (quotient C (.up ℤ)).mapIso ((shiftFunctorCompIsoId _ (1 : ℤ) (-1 : ℤ) (by lia)).app M₁)
    exact ⟨(quotient C (.up ℤ)).obj A₀, (quotient C (.up ℤ)).obj B₀, hLeftA, hRightB,
      _, _, _, triangle_mk_distinguished_of_iso T_split hDist eA (Iso.refl _) (Iso.refl _)⟩

@[simp]
lemma bondarkoCoTStructure_left : (bondarkoCoTStructure C).left = bondarkoLeft C := rfl

@[simp]
lemma bondarkoCoTStructure_right : (bondarkoCoTStructure C).right = bondarkoRight C := rfl

end BondarkoCoTStructure

/-! ### Concrete `[Nontrivial]` and separation witnesses on `K(Mod-ℚ)` -/

section RatWitnesses

private abbrev KRat : Type 1 := HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ)

private noncomputable def ratSingle (n : ℤ) : KRat :=
  (_root_.HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)

private lemma not_isZero_moduleCat_rat : ¬ IsZero (ModuleCat.of ℚ ℚ) := by
  intro hZ
  have hid : (𝟙 (ModuleCat.of ℚ ℚ) : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) = 0 :=
    hZ.eq_of_src _ _
  exact one_ne_zero (ConcreteCategory.congr_hom hid (1 : ℚ))

private lemma not_isZero_ratSingle (n : ℤ) : ¬ IsZero (ratSingle n) := by
  intro hZ
  rw [ratSingle, ← quotient_obj_singleFunctors_obj,
    _root_.HomotopyCategory.isZero_quotient_obj_iff] at hZ
  obtain ⟨h⟩ := hZ
  have hcomm := h.comm n
  rw [dNext_eq h.hom (show (ComplexShape.up ℤ).Rel n (n + 1) by simp),
    prevD_eq h.hom (show (ComplexShape.up ℤ).Rel (n - 1) n by simp),
    CochainComplex.singleFunctor_obj_d, CochainComplex.singleFunctor_obj_d] at hcomm
  simp only [HomologicalComplex.id_f, HomologicalComplex.zero_f_apply, zero_comp, comp_zero,
    add_zero] at hcomm
  have hZobj : IsZero (((CochainComplex.singleFunctor (ModuleCat.{0} ℚ) n).obj
      (ModuleCat.of ℚ ℚ)).X n) := (IsZero.iff_id_eq_zero _).mpr hcomm
  exact not_isZero_moduleCat_rat
    (hZobj.of_iso (HomologicalComplex.singleObjXSelf (.up ℤ) n (ModuleCat.of ℚ ℚ)).symm)

private lemma ratSingle_zero_mem_bondarko_coheart :
    (bondarkoCoTStructure (ModuleCat.{0} ℚ)).coheart (ratSingle 0) := by
  let S₀ := (CochainComplex.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
  have hGE : S₀.IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
  have hLE : S₀.IsStrictlyLE 0 := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    exact HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
  exact ⟨le_retractClosure _ _ ⟨S₀, hGE, rfl⟩, le_retractClosure _ _ ⟨S₀, hLE, rfl⟩⟩

private lemma not_mem_bondarkoRight_shift_neg_one_ratSingle_zero :
    ¬ (bondarkoRight (ModuleCat.{0} ℚ)) ((ratSingle 0)⟦(-1 : ℤ)⟧) := by
  intro hR
  have hL : (bondarkoCoTStructure (ModuleCat.{0} ℚ)).left (ratSingle 0) :=
    ratSingle_zero_mem_bondarko_coheart.1
  have hid : 𝟙 ((ratSingle 0)⟦(-1 : ℤ)⟧) = 0 :=
    (bondarkoCoTStructure (ModuleCat.{0} ℚ)).zero' (𝟙 _) hL hR
  have hZ1 : IsZero ((ratSingle 0)⟦(-1 : ℤ)⟧) := (IsZero.iff_id_eq_zero _).mpr hid
  exact not_isZero_ratSingle 0 (((shiftFunctor KRat (1 : ℤ)).map_isZero hZ1).of_iso
    ((shiftFunctorCompIsoId KRat (-1 : ℤ) (1 : ℤ) (by lia)).symm.app (ratSingle 0)))

private lemma not_mem_bondarkoLeft_shift_one_ratSingle_zero :
    ¬ (bondarkoLeft (ModuleCat.{0} ℚ)) ((ratSingle 0)⟦(1 : ℤ)⟧) := by
  intro hL
  have hR : (bondarkoCoTStructure (ModuleCat.{0} ℚ)).right (ratSingle 0) :=
    ratSingle_zero_mem_bondarko_coheart.2
  have h0 := (bondarkoCoTStructure (ModuleCat.{0} ℚ)).zero_shift_one (𝟙 ((ratSingle 0)⟦(1 : ℤ)⟧))
    hL hR
  have hZ1 : IsZero ((ratSingle 0)⟦(1 : ℤ)⟧) := (IsZero.iff_id_eq_zero _).mpr h0
  exact not_isZero_ratSingle 0 (((shiftFunctor KRat (-1 : ℤ)).map_isZero hZ1).of_iso
    ((shiftFunctorCompIsoId KRat (1 : ℤ) (-1 : ℤ) (by lia)).symm.app (ratSingle 0)))

/-- The type of co-`t`-structures on `HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ)` is nontrivial. -/
instance instNontrivialCoTStructureHomotopyCategoryModuleRat :
    Nontrivial (CoTStructure (HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ))) :=
  ⟨⟨bondarkoCoTStructure (ModuleCat.{0} ℚ), CoTStructure.topZero KRat, fun h ↦ by
    have hZ : (CoTStructure.topZero KRat).right (ratSingle 0) :=
      congrArg CoTStructure.right h ▸ ratSingle_zero_mem_bondarko_coheart.2
    exact not_isZero_ratSingle 0 hZ⟩⟩

/-- **Pairwise distinctness witness**: on `HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ)`, the four
co-`t`-structures `c_st = bondarkoCoTStructure (ModuleCat.{0} ℚ)`, `CoTStructure.topZero`,
`CoTStructure.zeroTop`, and `c_st.shift 1` are pairwise distinct. -/
theorem pairwise_ne_coTStructure_rat :
    bondarkoCoTStructure (ModuleCat.{0} ℚ) ≠
      CoTStructure.topZero (HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ)) ∧
    bondarkoCoTStructure (ModuleCat.{0} ℚ) ≠
      CoTStructure.zeroTop (HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ)) ∧
    bondarkoCoTStructure (ModuleCat.{0} ℚ) ≠
      (bondarkoCoTStructure (ModuleCat.{0} ℚ)).shift (1 : ℤ) ∧
    CoTStructure.topZero (HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ)) ≠
      CoTStructure.zeroTop (HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ)) ∧
    CoTStructure.topZero (HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ)) ≠
      (bondarkoCoTStructure (ModuleCat.{0} ℚ)).shift (1 : ℤ) ∧
    CoTStructure.zeroTop (HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ)) ≠
      (bondarkoCoTStructure (ModuleCat.{0} ℚ)).shift (1 : ℤ) := by
  have hShift1 : ((bondarkoCoTStructure (ModuleCat.{0} ℚ)).shift (1 : ℤ)).right
      ((ratSingle 0)⟦(-1 : ℤ)⟧) := by
    rw [CoTStructure.shift_right, prop_shift_iff]
    exact (bondarkoRight (ModuleCat.{0} ℚ)).prop_of_iso
      ((shiftFunctorCompIsoId KRat (-1 : ℤ) (1 : ℤ) (by lia)).symm.app (ratSingle 0))
      ratSingle_zero_mem_bondarko_coheart.2
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hZ : (CoTStructure.topZero KRat).right (ratSingle 0) :=
      congrArg CoTStructure.right h ▸ ratSingle_zero_mem_bondarko_coheart.2
    exact not_isZero_ratSingle 0 hZ
  · have hR : (bondarkoCoTStructure (ModuleCat.{0} ℚ)).right ((ratSingle 0)⟦(-1 : ℤ)⟧) :=
      (congrArg CoTStructure.right h).symm ▸ (trivial : (CoTStructure.zeroTop KRat).right _)
    exact not_mem_bondarkoRight_shift_neg_one_ratSingle_zero hR
  · have hR : (bondarkoCoTStructure (ModuleCat.{0} ℚ)).right ((ratSingle 0)⟦(-1 : ℤ)⟧) :=
      (congrArg CoTStructure.right h).symm ▸ hShift1
    exact not_mem_bondarkoRight_shift_neg_one_ratSingle_zero hR
  · have hZ : (CoTStructure.topZero KRat).right (ratSingle 0) :=
      (congrArg CoTStructure.right h).symm ▸
        (trivial : (CoTStructure.zeroTop KRat).right (ratSingle 0))
    exact not_isZero_ratSingle 0 hZ
  · have hZ : IsZero ((ratSingle 0)⟦(-1 : ℤ)⟧) :=
      show (CoTStructure.topZero KRat).right _ from
        (congrArg CoTStructure.right h).symm ▸ hShift1
    exact not_isZero_ratSingle 0 (((shiftFunctor KRat (1 : ℤ)).map_isZero hZ).of_iso
      ((shiftFunctorCompIsoId KRat (-1 : ℤ) (1 : ℤ) (by lia)).symm.app (ratSingle 0)))
  · have h2 : ((bondarkoCoTStructure (ModuleCat.{0} ℚ)).shift (1 : ℤ)).right
        (((ratSingle 0)⟦(-1 : ℤ)⟧)⟦(-1 : ℤ)⟧) :=
      congrArg CoTStructure.right h ▸ (trivial : (CoTStructure.zeroTop KRat).right _)
    rw [CoTStructure.shift_right, prop_shift_iff] at h2
    exact not_mem_bondarkoRight_shift_neg_one_ratSingle_zero
      ((bondarkoRight (ModuleCat.{0} ℚ)).prop_of_iso
        ((shiftFunctorCompIsoId KRat (-1 : ℤ) (1 : ℤ) (by lia)).app
          ((ratSingle 0)⟦(-1 : ℤ)⟧)) h2)

/-- **Positive witness (coheart)**: the coheart of Bondarko's co-`t`-structure on
`HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ)` contains a nonzero object (`ℚ[0]`). -/
theorem exists_nonzero_mem_coheart_bondarko_rat :
    ∃ X : HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ),
      (bondarkoCoTStructure (ModuleCat.{0} ℚ)).coheart X ∧ ¬ IsZero X :=
  ⟨ratSingle 0, ratSingle_zero_mem_bondarko_coheart, not_isZero_ratSingle 0⟩

/-- **Positive/negative separation**: `bondarkoRight (ModuleCat.{0} ℚ)` is suspended but not
cosuspended. -/
theorem isSuspended_and_not_isCosuspended_bondarkoRight_rat :
    IsSuspended (bondarkoRight (ModuleCat.{0} ℚ)) ∧
      ¬ IsCosuspended (bondarkoRight (ModuleCat.{0} ℚ)) :=
  ⟨(bondarkoCoTStructure (ModuleCat.{0} ℚ)).isSuspended_right, fun hCos ↦
    not_mem_bondarkoRight_shift_neg_one_ratSingle_zero
      (hCos.le_shift_neg_one (ratSingle 0) ratSingle_zero_mem_bondarko_coheart.2)⟩

/-- **Positive/negative separation**: `bondarkoLeft (ModuleCat.{0} ℚ)` is cosuspended but not
suspended. -/
theorem isCosuspended_and_not_isSuspended_bondarkoLeft_rat :
    IsCosuspended (bondarkoLeft (ModuleCat.{0} ℚ)) ∧
      ¬ IsSuspended (bondarkoLeft (ModuleCat.{0} ℚ)) :=
  ⟨(bondarkoCoTStructure (ModuleCat.{0} ℚ)).isCosuspended_left, fun hSus ↦
    not_mem_bondarkoLeft_shift_one_ratSingle_zero
      (hSus.le_shift_one (ratSingle 0) ratSingle_zero_mem_bondarko_coheart.1)⟩

/-- Constant cochain complex with `ModuleCat.of ℚ ℚ` in every degree and zero differentials. -/
private noncomputable def ratConstComplex : CochainComplex (ModuleCat.{0} ℚ) ℤ where
  X _ := ModuleCat.of ℚ ℚ
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := comp_zero

private noncomputable def ratConstShiftIso (i : ℤ) : ratConstComplex⟦i⟧ ≅ ratConstComplex :=
  HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) fun _ _ _ ↦ by
    dsimp [ratConstComplex]
    simp

private noncomputable def singleRetractOfRatConstShift (p i : ℤ) :
    Retract (ratSingle p) (((quotient (ModuleCat.{0} ℚ) (.up ℤ)).obj ratConstComplex)⟦i⟧) := by
  let S₀ : CochainComplex (ModuleCat.{0} ℚ) ℤ :=
    (CochainComplex.singleFunctor (ModuleCat.{0} ℚ) p).obj (ModuleCat.of ℚ ℚ)
  let ι : S₀ ⟶ ratConstComplex :=
    { f := fun m ↦ if hm : m = p then
        (S₀.XIsoOfEq hm).hom ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) p (ModuleCat.of ℚ ℚ)).hom
      else 0
      comm' := fun m m' _ ↦ by
        rw [show ratConstComplex.d m m' = 0 from rfl, comp_zero,
          CochainComplex.singleFunctor_obj_d, zero_comp] }
  let π : ratConstComplex ⟶ S₀ :=
    { f := fun m ↦ if hm : m = p then
        (HomologicalComplex.singleObjXSelf (.up ℤ) p (ModuleCat.of ℚ ℚ)).inv ≫ (S₀.XIsoOfEq hm).inv
      else 0
      comm' := fun m m' _ ↦ by
        rw [show ratConstComplex.d m m' = 0 from rfl, zero_comp,
          CochainComplex.singleFunctor_obj_d, comp_zero] }
  have hretract : ι ≫ π = 𝟙 S₀ := by
    apply HomologicalComplex.hom_ext
    intro m
    by_cases hm : m = p
    · subst hm
      dsimp [ι, π, ratConstComplex]
      simp
    · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hm).eq_of_src _ _
  have rQ : Retract (ratSingle p)
      ((quotient (ModuleCat.{0} ℚ) (.up ℤ)).obj ratConstComplex) :=
    ⟨(quotient _ _).map ι, (quotient _ _).map π, by
      change (quotient (ModuleCat.{0} ℚ) (.up ℤ)).map ι ≫
        (quotient (ModuleCat.{0} ℚ) (.up ℤ)).map π =
        𝟙 ((quotient (ModuleCat.{0} ℚ) (.up ℤ)).obj S₀)
      rw [← _root_.CategoryTheory.Functor.map_comp, hretract]
      exact (quotient (ModuleCat.{0} ℚ) (.up ℤ)).map_id S₀⟩
  have eShift : (quotient (ModuleCat.{0} ℚ) (.up ℤ)).obj ratConstComplex ≅
      ((quotient (ModuleCat.{0} ℚ) (.up ℤ)).obj ratConstComplex)⟦i⟧ :=
    (quotient (ModuleCat.{0} ℚ) (.up ℤ)).mapIso (ratConstShiftIso i).symm ≪≫
      ((quotient (ModuleCat.{0} ℚ) (.up ℤ)).commShiftIso i).app ratConstComplex
  exact rQ.trans (Retract.ofIso eShift)

/-- **Negative witness (unboundedness)**: on the unbounded homotopy category
`HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ)`, Bondarko's stupid-truncation co-`t`-structure is
neither bounded above nor bounded below. -/
theorem not_isBoundedAbove_and_not_isBoundedBelow_bondarko_rat :
    ¬ (bondarkoCoTStructure (ModuleCat.{0} ℚ)).IsBoundedAbove ∧
      ¬ (bondarkoCoTStructure (ModuleCat.{0} ℚ)).IsBoundedBelow := by
  have e1 : (ratSingle 0)⟦(-1 : ℤ)⟧ ≅ ratSingle 1 :=
    ((_root_.HomotopyCategory.singleFunctors (ModuleCat.{0} ℚ)).shiftIso (-1 : ℤ) 1 0
      (by lia)).app (ModuleCat.of ℚ ℚ)
  have e_neg1 : (ratSingle 0)⟦(1 : ℤ)⟧ ≅ ratSingle (-1) :=
    ((_root_.HomotopyCategory.singleFunctors (ModuleCat.{0} ℚ)).shiftIso (1 : ℤ) (-1 : ℤ) 0
      (by lia)).app (ModuleCat.of ℚ ℚ)
  refine ⟨fun hAbove ↦ ?_, fun hBelow ↦ ?_⟩
  · obtain ⟨i, hi⟩ := hAbove ((quotient (ModuleCat.{0} ℚ) (.up ℤ)).obj ratConstComplex)
    have h1 : (bondarkoRight (ModuleCat.{0} ℚ)) (ratSingle 1) :=
      (bondarkoRight (ModuleCat.{0} ℚ)).prop_of_retract (singleRetractOfRatConstShift 1 i) hi
    exact not_mem_bondarkoRight_shift_neg_one_ratSingle_zero
      ((bondarkoRight (ModuleCat.{0} ℚ)).prop_of_iso e1.symm h1)
  · obtain ⟨i, hi⟩ := hBelow ((quotient (ModuleCat.{0} ℚ) (.up ℤ)).obj ratConstComplex)
    have hm1 : (bondarkoLeft (ModuleCat.{0} ℚ)) (ratSingle (-1)) :=
      (bondarkoLeft (ModuleCat.{0} ℚ)).prop_of_retract (singleRetractOfRatConstShift (-1) i) hi
    exact not_mem_bondarkoLeft_shift_one_ratSingle_zero
      ((bondarkoLeft (ModuleCat.{0} ℚ)).prop_of_iso e_neg1.symm hm1)

/-- **Asymmetric boundedness witness**: `zeroTop` on `HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ)`
is bounded above and not bounded below. -/
theorem isBoundedAbove_and_not_isBoundedBelow_zeroTop_rat :
    (CoTStructure.zeroTop (HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ))).IsBoundedAbove ∧
      ¬ (CoTStructure.zeroTop (HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ))).IsBoundedBelow := by
  refine ⟨fun _ ↦ ⟨0, trivial⟩, fun hB ↦ ?_⟩
  obtain ⟨i, hi⟩ := hB (ratSingle 0)
  exact not_isZero_ratSingle 0 (((shiftFunctor KRat (-i)).map_isZero hi).of_iso
    ((shiftFunctorCompIsoId KRat i (-i) (by lia)).symm.app (ratSingle 0)))

/-- **Asymmetric boundedness witness**: `topZero` on `HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ)`
is bounded below and not bounded above. -/
theorem isBoundedBelow_and_not_isBoundedAbove_topZero_rat :
    (CoTStructure.topZero (HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ))).IsBoundedBelow ∧
      ¬ (CoTStructure.topZero (HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ))).IsBoundedAbove := by
  refine ⟨fun _ ↦ ⟨0, trivial⟩, fun hA ↦ ?_⟩
  obtain ⟨i, hi⟩ := hA (ratSingle 0)
  exact not_isZero_ratSingle 0 (((shiftFunctor KRat (-i)).map_isZero hi).of_iso
    ((shiftFunctorCompIsoId KRat i (-i) (by lia)).symm.app (ratSingle 0)))

/-- **Subcategory bridge non-vacuity witness**: restricting the right class of Bondarko's
co-`t`-structure on `HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ)` to its coresolution hull `P`
yields a bounded-above co-`t`-structure on `P.FullSubcategory` whose right class properly separates
`ℚ[0]` (inside `right`) from `(ℚ[0])⟦-1⟧` (inside `P`, outside `right`). -/
theorem exists_nontrivial_boundedAbove_fullSubcategory_rat :
    ∃ c : CoTStructure
        (triangCores (bondarkoCoTStructure (ModuleCat.{0} ℚ)).right).FullSubcategory,
      c.IsBoundedAbove ∧
      c.right.strictMap
          (triangCores (bondarkoCoTStructure (ModuleCat.{0} ℚ)).right).ι =
        bondarkoRight (ModuleCat.{0} ℚ) ∧
      (∃ X : (triangCores (bondarkoCoTStructure (ModuleCat.{0} ℚ)).right).FullSubcategory,
        c.right X ∧ ¬ IsZero X) ∧
      (∃ Y : (triangCores (bondarkoCoTStructure (ModuleCat.{0} ℚ)).right).FullSubcategory,
        ¬ c.right Y) := by
  let B := (bondarkoCoTStructure (ModuleCat.{0} ℚ)).right
  have hSpecP : IsSpeciallyCovariantlyFiniteIn B (triangCores B) :=
    ((bondarkoCoTStructure (ModuleCat.{0} ℚ)).isSpeciallyCovariantlyFiniteIn_top_right).mono_right
      le_top
  let cSub := (boundedAboveCoTStructureFullSubcategoryEquiv (triangCores B)).symm
    ⟨B, le_triangCores B, inferInstance, inferInstance, hSpecP, rfl⟩
  refine ⟨cSub.1, cSub.2, ?_, ?_, ?_⟩
  · change cSub.1.right.strictMap (triangCores B).ι = bondarkoRight (ModuleCat.{0} ℚ)
    rw [boundedAboveCoTStructureFullSubcategoryEquiv_symm_apply_right]
    exact strictMap_ι_inverseImage_ι (le_triangCores B)
  · have hP0 : triangCores B (ratSingle 0) :=
      le_triangCores B (ratSingle 0) ratSingle_zero_mem_bondarko_coheart.2
    refine ⟨⟨ratSingle 0, hP0⟩, ?_,
      fun hZ ↦ not_isZero_ratSingle 0 ((triangCores B).ι.map_isZero hZ)⟩
    rw [boundedAboveCoTStructureFullSubcategoryEquiv_symm_apply_right]
    exact ratSingle_zero_mem_bondarko_coheart.2
  · have hP1 : triangCores B ((ratSingle 0)⟦(-1 : ℤ)⟧) := by
      rw [triangCores_iff_exists_shift_int_of_isSuspended B]
      exact ⟨1, B.prop_of_iso
        ((shiftFunctorCompIsoId KRat (-1 : ℤ) (1 : ℤ) (by lia)).symm.app (ratSingle 0))
        ratSingle_zero_mem_bondarko_coheart.2⟩
    refine ⟨⟨(ratSingle 0)⟦(-1 : ℤ)⟧, hP1⟩, ?_⟩
    rw [boundedAboveCoTStructureFullSubcategoryEquiv_symm_apply_right]
    exact not_mem_bondarkoRight_shift_neg_one_ratSingle_zero

end RatWitnesses

end PaperLib.HomotopyCategory
