module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.AbelianHeart.Basic
public import PaperLib.AlgebraicGeometry.PerverseSheaves.AbelianHeart.Cohomology
public import PaperLib.AlgebraicGeometry.PerverseSheaves.AbelianHeart.Functoriality
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
public import Mathlib.CategoryTheory.Triangulated.TStructure.TExact
public import TauCeti.CategoryTheory.Triangulated.Prod

import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Triangulated Recollements and BBDG Gluing of $t$-Structures

This module develops the Beilinson–Bernstein–Deligne–Gabber theory of triangulated recollements
and octahedral gluing of $t$-structures across open–closed decompositions of triangulated
categories:

* **Bundled triangulated recollements and glued aisles**:
  For pretriangulated categories `D_Z`, `D_X`, and `D_U`, `CategoryTheory.Triangulated.Recollement
  D_Z D_X D_U` packages the six triangulated shift-commuting functors `iStar : D_X ⥤ D_Z`,
  `iLowerStar : D_Z ⥤ D_X`, `iShriek : D_X ⥤ D_Z`, `jShriek : D_U ⥤ D_X`, `jStar : D_X ⥤ D_U`,
  `jLowerStar : D_U ⥤ D_X`, shift-compatible adjunctions `iStar ⊣ iLowerStar ⊣ iShriek` and
  `jShriek ⊣ jStar ⊣ jLowerStar`, full faithfulness of `iLowerStar`, `jShriek`, and `jLowerStar`,
  vanishing `IsZero (jStar.obj (iLowerStar.obj A))`, and connecting morphisms `δ₁`, `δ₂` forming
  distinguished localization triangles. Given $t$-structures `t_Z` and `t_U`, `Recollement.gluedLE`
  and `Recollement.gluedGE` define the glued aisles on `D_X`.
* **Adjunction vanishing and conservativity**:
  We prove `IsZero (R.iStar.obj (R.jShriek.obj B))` and
  `IsZero (R.iShriek.obj (R.jLowerStar.obj B))`, characterize `IsZero (R.jStar.obj K)` via
  `R.iLowerStar.essImage` (forcing `R.adjIStarILowerStar.unit.app K` and
  `R.adjILowerStarIShriek.counit.app K` to be isomorphisms), and prove joint conservativity of
  `(R.jStar, R.iStar)` and `(R.jStar, R.iShriek)`.
* **BBDG octahedral gluing of $t$-structures and $t$-exactness**:
  When `CategoryTheory.IsTriangulated D_X` holds, `Recollement.gluedTStructure` glues `(t_Z, t_U)`
  on `D_X` via three applications of `someOctahedron`, transfers non-degeneracy, and registers
  $t$-exactness of `iLowerStar` and `jStar`, right $t$-exactness of `jShriek` and `iStar`, and
  left $t$-exactness of `jLowerStar` and `iShriek`.
* **Product triangulated recollement and non-vacuous glued heart witnesses**:
  Building on `TauCeti.CategoryTheory.Triangulated.Prod`, we prove
  `CategoryTheory.IsTriangulated (C × D)`, construct `Recollement.prod D_Z D_U` and
  `Recollement.prodHeartEquiv` with `t_Z.heart.FullSubcategory × t_U.heart.FullSubcategory`, and
  exhibit non-degenerate `D(Mod_ℚ) × D(Mod_ℚ)` glued-heart witnesses.

## Main declarations

* `CategoryTheory.Triangulated.Recollement`, `CategoryTheory.Triangulated.Recollement.gluedLE`,
  `CategoryTheory.Triangulated.Recollement.gluedGE`: bundled triangulated recollement and glued
  aisles.
* `CategoryTheory.Triangulated.Recollement.isZero_iStar_jShriek`,
  `CategoryTheory.Triangulated.Recollement.isZero_iShriek_jLowerStar`,
  `CategoryTheory.Triangulated.Recollement.isZero_jStar_iff_essImage_iLowerStar`,
  `CategoryTheory.Triangulated.Recollement.isIso_unit_adjIStarILowerStar_of_isZero_jStar`,
  `CategoryTheory.Triangulated.Recollement.isIso_counit_adjILowerStarIShriek_of_isZero_jStar`,
  `CategoryTheory.Triangulated.Recollement.isZero_iff_jStar_and_iStar`,
  `CategoryTheory.Triangulated.Recollement.isZero_iff_jStar_and_iShriek`:
  adjunction vanishing and conservativity.
* `CategoryTheory.Triangulated.Recollement.gluedTStructure`,
  `CategoryTheory.Triangulated.Recollement.isLE_gluedTStructure_iff`,
  `CategoryTheory.Triangulated.Recollement.isGE_gluedTStructure_iff`,
  `CategoryTheory.Triangulated.Recollement.mem_heart_gluedTStructure_iff`,
  `CategoryTheory.Triangulated.Recollement.isZero_of_forall_isLE_gluedTStructure`,
  `CategoryTheory.Triangulated.Recollement.isZero_of_forall_isGE_gluedTStructure`,
  `CategoryTheory.Triangulated.Recollement.isNonDegenerate_gluedTStructure`,
  `CategoryTheory.Triangulated.RecollementTower`,
  `CategoryTheory.Triangulated.RecollementTower.gluedTStructure`,
  `CategoryTheory.Triangulated.RecollementTower.AllNonDegenerate`,
  `CategoryTheory.Triangulated.RecollementTower.isNonDegenerate_gluedTStructure`:
  BBDG glued $t$-structure, non-degeneracy transfer, and inductive stratified recollement towers.
* `CategoryTheory.Triangulated.Recollement.instTExactILowerStar`,
  `CategoryTheory.Triangulated.Recollement.instTExactJStar`,
  `CategoryTheory.Triangulated.Recollement.instRightTExactJShriek`,
  `CategoryTheory.Triangulated.Recollement.instRightTExactIStar`,
  `CategoryTheory.Triangulated.Recollement.instLeftTExactJLowerStar`,
  `CategoryTheory.Triangulated.Recollement.instLeftTExactIShriek`:
  $t$-exactness instances.
* `CategoryTheory.Triangulated.instIsTriangulatedProd`,
  `CategoryTheory.Triangulated.fstSectLAdj`, `CategoryTheory.Triangulated.sectLFstAdj`,
  `CategoryTheory.Triangulated.sectRSndAdj`, `CategoryTheory.Triangulated.sndSectRAdj`,
  `CategoryTheory.Triangulated.Recollement.prod`,
  `CategoryTheory.Triangulated.Recollement.prodHeartEquiv`,
  `CategoryTheory.Triangulated.Recollement.exists_open_supported_rat_prod_heart_witness`,
  `CategoryTheory.Triangulated.Recollement.exists_closed_supported_rat_prod_heart_witness`:
  product recollement, heart equivalence, and `ℚ` derived-category witnesses.
-/

@[expose] public section

namespace CategoryTheory.Triangulated

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ZeroObject

universe v₁ v₂ v₃ u₁ u₂ u₃

/-! ### Triangulated recollements and glued $t$-structure aisles -/

section RecollementDef

variable (D_Z : Type u₁) [Category.{v₁} D_Z] [Preadditive D_Z] [HasZeroObject D_Z]
  [HasShift D_Z ℤ] [∀ n : ℤ, (shiftFunctor D_Z n).Additive] [Pretriangulated D_Z]
  (D_X : Type u₂) [Category.{v₂} D_X] [Preadditive D_X] [HasZeroObject D_X]
  [HasShift D_X ℤ] [∀ n : ℤ, (shiftFunctor D_X n).Additive] [Pretriangulated D_X]
  (D_U : Type u₃) [Category.{v₃} D_U] [Preadditive D_U] [HasZeroObject D_U]
  [HasShift D_U ℤ] [∀ n : ℤ, (shiftFunctor D_U n).Additive] [Pretriangulated D_U]

/-- A triangulated recollement of `D_X` by open `D_U` and closed `D_Z`, bundling six triangulated
functors (`iStar`, `iLowerStar`, `iShriek`, `jShriek`, `jStar`, `jLowerStar`), shift-compatible
adjunctions `iStar ⊣ iLowerStar ⊣ iShriek` and `jShriek ⊣ jStar ⊣ jLowerStar`, full faithfulness of
`iLowerStar`, `jShriek`, `jLowerStar`, `IsZero (jStar.obj (iLowerStar.obj A))`, and connecting
morphisms `δ₁`, `δ₂` forming distinguished localization triangles. -/
structure Recollement where
  /-- Closed pullback functor $i^* : \mathcal{D}_X \to \mathcal{D}_Z$. -/
  iStar : D_X ⥤ D_Z
  /-- Closed pushforward functor $i_* : \mathcal{D}_Z \to \mathcal{D}_X$. -/
  iLowerStar : D_Z ⥤ D_X
  /-- Closed exceptional pullback functor $i^! : \mathcal{D}_X \to \mathcal{D}_Z$. -/
  iShriek : D_X ⥤ D_Z
  /-- Open extension-by-zero functor $j_! : \mathcal{D}_U \to \mathcal{D}_X$. -/
  jShriek : D_U ⥤ D_X
  /-- Open restriction functor $j^* : \mathcal{D}_X \to \mathcal{D}_U$. -/
  jStar : D_X ⥤ D_U
  /-- Open pushforward functor $j_* : \mathcal{D}_U \to \mathcal{D}_X$. -/
  jLowerStar : D_U ⥤ D_X
  /-- Shift commutation structure on $i^*$. -/
  commShiftIStar : iStar.CommShift ℤ := by infer_instance
  /-- Shift commutation structure on $i_*$. -/
  commShiftILowerStar : iLowerStar.CommShift ℤ := by infer_instance
  /-- Shift commutation structure on $i^!$. -/
  commShiftIShriek : iShriek.CommShift ℤ := by infer_instance
  /-- Shift commutation structure on $j_!$. -/
  commShiftJShriek : jShriek.CommShift ℤ := by infer_instance
  /-- Shift commutation structure on $j^*$. -/
  commShiftJStar : jStar.CommShift ℤ := by infer_instance
  /-- Shift commutation structure on $j_*$. -/
  commShiftJLowerStar : jLowerStar.CommShift ℤ := by infer_instance
  /-- Triangulated functor structure on $i^*$. -/
  isTriangulatedIStar : iStar.IsTriangulated := by infer_instance
  /-- Triangulated functor structure on $i_*$. -/
  isTriangulatedILowerStar : iLowerStar.IsTriangulated := by infer_instance
  /-- Triangulated functor structure on $i^!$. -/
  isTriangulatedIShriek : iShriek.IsTriangulated := by infer_instance
  /-- Triangulated functor structure on $j_!$. -/
  isTriangulatedJShriek : jShriek.IsTriangulated := by infer_instance
  /-- Triangulated functor structure on $j^*$. -/
  isTriangulatedJStar : jStar.IsTriangulated := by infer_instance
  /-- Triangulated functor structure on $j_*$. -/
  isTriangulatedJLowerStar : jLowerStar.IsTriangulated := by infer_instance
  /-- Left adjunction $i^* \dashv i_*$. -/
  adjIStarILowerStar : iStar ⊣ iLowerStar
  /-- Right adjunction $i_* \dashv i^!$. -/
  adjILowerStarIShriek : iLowerStar ⊣ iShriek
  /-- Left adjunction $j_! \dashv j^*$. -/
  adjJShriekJStar : jShriek ⊣ jStar
  /-- Right adjunction $j^* \dashv j_*$. -/
  adjJStarJLowerStar : jStar ⊣ jLowerStar
  /-- Shift compatibility of the adjunction $i^* \dashv i_*$. -/
  commShiftAdjIStarILowerStar : adjIStarILowerStar.CommShift ℤ := by infer_instance
  /-- Shift compatibility of the adjunction $i_* \dashv i^!$. -/
  commShiftAdjILowerStarIShriek : adjILowerStarIShriek.CommShift ℤ := by infer_instance
  /-- Shift compatibility of the adjunction $j_! \dashv j^*$. -/
  commShiftAdjJShriekJStar : adjJShriekJStar.CommShift ℤ := by infer_instance
  /-- Shift compatibility of the adjunction $j^* \dashv j_*$. -/
  commShiftAdjJStarJLowerStar : adjJStarJLowerStar.CommShift ℤ := by infer_instance
  /-- Fullness of $i_*$. -/
  fullILowerStar : iLowerStar.Full := by infer_instance
  /-- Faithfulness of $i_*$. -/
  faithfulILowerStar : iLowerStar.Faithful := by infer_instance
  /-- Fullness of $j_!$. -/
  fullJShriek : jShriek.Full := by infer_instance
  /-- Faithfulness of $j_!$. -/
  faithfulJShriek : jShriek.Faithful := by infer_instance
  /-- Fullness of $j_*$. -/
  fullJLowerStar : jLowerStar.Full := by infer_instance
  /-- Faithfulness of $j_*$. -/
  faithfulJLowerStar : jLowerStar.Faithful := by infer_instance
  /-- Open restriction vanishes on closed pushforwards: $j^*(i_* A)$ is zero for all $A$. -/
  isZero_jStar_iLowerStar (A : D_Z) : IsZero (jStar.obj (iLowerStar.obj A))
  /-- Connecting morphism $\delta_1(K) : i_* i^* K \to (j_! j^* K)[1]$. -/
  δ₁ (K : D_X) : iLowerStar.obj (iStar.obj K) ⟶ (jShriek.obj (jStar.obj K))⟦(1 : ℤ)⟧
  /-- First distinguished triangle $j_! j^* K \to K \to i_* i^* K \to (j_! j^* K)[1]$. -/
  distTriang₁ (K : D_X) :
    Triangle.mk (adjJShriekJStar.counit.app K) (adjIStarILowerStar.unit.app K) (δ₁ K) ∈
      distTriang D_X
  /-- Connecting morphism $\delta_2(K) : j_* j^* K \to (i_* i^! K)[1]$. -/
  δ₂ (K : D_X) : jLowerStar.obj (jStar.obj K) ⟶ (iLowerStar.obj (iShriek.obj K))⟦(1 : ℤ)⟧
  /-- Second distinguished triangle $i_* i^! K \to K \to j_* j^* K \to (i_* i^! K)[1]$. -/
  distTriang₂ (K : D_X) :
    Triangle.mk (adjILowerStarIShriek.counit.app K) (adjJStarJLowerStar.unit.app K) (δ₂ K) ∈
      distTriang D_X

end RecollementDef

namespace Recollement

attribute [instance]
  commShiftIStar commShiftILowerStar commShiftIShriek
  commShiftJShriek commShiftJStar commShiftJLowerStar
  isTriangulatedIStar isTriangulatedILowerStar isTriangulatedIShriek
  isTriangulatedJShriek isTriangulatedJStar isTriangulatedJLowerStar
  commShiftAdjIStarILowerStar commShiftAdjILowerStarIShriek
  commShiftAdjJShriekJStar commShiftAdjJStarJLowerStar
  fullILowerStar faithfulILowerStar
  fullJShriek faithfulJShriek
  fullJLowerStar faithfulJLowerStar

section Basic

variable {D_Z : Type u₁} [Category.{v₁} D_Z] [Preadditive D_Z] [HasZeroObject D_Z]
  [HasShift D_Z ℤ] [∀ n : ℤ, (shiftFunctor D_Z n).Additive] [Pretriangulated D_Z]
  {D_X : Type u₂} [Category.{v₂} D_X] [Preadditive D_X] [HasZeroObject D_X]
  [HasShift D_X ℤ] [∀ n : ℤ, (shiftFunctor D_X n).Additive] [Pretriangulated D_X]
  {D_U : Type u₃} [Category.{v₃} D_U] [Preadditive D_U] [HasZeroObject D_U]
  [HasShift D_U ℤ] [∀ n : ℤ, (shiftFunctor D_U n).Additive] [Pretriangulated D_U]
  (R : Recollement D_Z D_X D_U)

/-- The adjunction $i^* \dashv i_*$ in a recollement is triangulated. -/
instance instIsTriangulatedAdjIStarILowerStar : R.adjIStarILowerStar.IsTriangulated where

/-- The adjunction $i_* \dashv i^!$ in a recollement is triangulated. -/
instance instIsTriangulatedAdjILowerStarIShriek : R.adjILowerStarIShriek.IsTriangulated where

/-- The adjunction $j_! \dashv j^*$ in a recollement is triangulated. -/
instance instIsTriangulatedAdjJShriekJStar : R.adjJShriekJStar.IsTriangulated where

/-- The adjunction $j^* \dashv j_*$ in a recollement is triangulated. -/
instance instIsTriangulatedAdjJStarJLowerStar : R.adjJStarJLowerStar.IsTriangulated where

/-- Full faithfulness of $i_*$ makes the counit $i^* i_* \to \mathrm{id}$ an isomorphism. -/
instance instIsIsoCounitAdjIStarILowerStar : IsIso R.adjIStarILowerStar.counit :=
  Adjunction.counit_isIso_of_R_fully_faithful R.adjIStarILowerStar

/-- Full faithfulness of $i_*$ makes each component $i^* i_* A \to A$ an isomorphism. -/
instance instIsIsoCounitAppAdjIStarILowerStar (A : D_Z) :
    IsIso (R.adjIStarILowerStar.counit.app A) := inferInstance

/-- Full faithfulness of $i_*$ makes the unit $\mathrm{id} \to i^! i_*$ an isomorphism. -/
instance instIsIsoUnitAdjILowerStarIShriek : IsIso R.adjILowerStarIShriek.unit :=
  Adjunction.unit_isIso_of_L_fully_faithful R.adjILowerStarIShriek

/-- Full faithfulness of $i_*$ makes each component $A \to i^! i_* A$ an isomorphism. -/
instance instIsIsoUnitAppAdjILowerStarIShriek (A : D_Z) :
    IsIso (R.adjILowerStarIShriek.unit.app A) := inferInstance

/-- Full faithfulness of $j_!$ makes the unit $\mathrm{id} \to j^* j_!$ an isomorphism. -/
instance instIsIsoUnitAdjJShriekJStar : IsIso R.adjJShriekJStar.unit :=
  Adjunction.unit_isIso_of_L_fully_faithful R.adjJShriekJStar

/-- Full faithfulness of $j_!$ makes each component $B \to j^* j_! B$ an isomorphism. -/
instance instIsIsoUnitAppAdjJShriekJStar (B : D_U) :
    IsIso (R.adjJShriekJStar.unit.app B) := inferInstance

/-- Full faithfulness of $j_*$ makes the counit $j^* j_* \to \mathrm{id}$ an isomorphism. -/
instance instIsIsoCounitAdjJStarJLowerStar : IsIso R.adjJStarJLowerStar.counit :=
  Adjunction.counit_isIso_of_R_fully_faithful R.adjJStarJLowerStar

/-- Full faithfulness of $j_*$ makes each component $j^* j_* B \to B$ an isomorphism. -/
instance instIsIsoCounitAppAdjJStarJLowerStar (B : D_U) :
    IsIso (R.adjJStarJLowerStar.counit.app B) := inferInstance

/-- The glued lower aisle $\mathcal{D}_X^{\le n} = \{K \mid j^* K \in \mathcal{D}_U^{\le n} \wedge
i^* K \in \mathcal{D}_Z^{\le n}\}$ on `D_X` associated to $t$-structures `t_Z` and `t_U`. -/
def gluedLE (t_Z : TStructure D_Z) (t_U : TStructure D_U) (n : ℤ) : ObjectProperty D_X :=
  fun K ↦ t_U.le n (R.jStar.obj K) ∧ t_Z.le n (R.iStar.obj K)

/-- Unfolding of the glued lower aisle `R.gluedLE t_Z t_U n` as the object property
`fun K ↦ t_U.le n (R.jStar.obj K) ∧ t_Z.le n (R.iStar.obj K)`. -/
lemma gluedLE_def (t_Z : TStructure D_Z) (t_U : TStructure D_U) (n : ℤ) :
    R.gluedLE t_Z t_U n = fun K ↦ t_U.le n (R.jStar.obj K) ∧ t_Z.le n (R.iStar.obj K) := rfl

/-- An object `K` belongs to the glued lower aisle `R.gluedLE t_Z t_U n` if and only if
`t_U.IsLE (R.jStar.obj K) n` and `t_Z.IsLE (R.iStar.obj K) n`. -/
@[simp, grind =]
lemma gluedLE_iff (t_Z : TStructure D_Z) (t_U : TStructure D_U) (n : ℤ) (K : D_X) :
    R.gluedLE t_Z t_U n K ↔ t_U.IsLE (R.jStar.obj K) n ∧ t_Z.IsLE (R.iStar.obj K) n := by
  simp [gluedLE]

/-- The glued lower aisle `R.gluedLE t_Z t_U n` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsGluedLE
    (t_Z : TStructure D_Z) (t_U : TStructure D_U) (n : ℤ) :
    (R.gluedLE t_Z t_U n).IsClosedUnderIsomorphisms where
  of_iso e h := ⟨(t_U.le n).prop_of_iso (R.jStar.mapIso e) h.1,
    (t_Z.le n).prop_of_iso (R.iStar.mapIso e) h.2⟩

/-- The glued upper aisle $\mathcal{D}_X^{\ge n} = \{K \mid j^* K \in \mathcal{D}_U^{\ge n} \wedge
i^! K \in \mathcal{D}_Z^{\ge n}\}$ on `D_X` associated to $t$-structures `t_Z` and `t_U`. -/
def gluedGE (t_Z : TStructure D_Z) (t_U : TStructure D_U) (n : ℤ) : ObjectProperty D_X :=
  fun K ↦ t_U.ge n (R.jStar.obj K) ∧ t_Z.ge n (R.iShriek.obj K)

/-- Unfolding of the glued upper aisle `R.gluedGE t_Z t_U n` as the object property
`fun K ↦ t_U.ge n (R.jStar.obj K) ∧ t_Z.ge n (R.iShriek.obj K)`. -/
lemma gluedGE_def (t_Z : TStructure D_Z) (t_U : TStructure D_U) (n : ℤ) :
    R.gluedGE t_Z t_U n = fun K ↦ t_U.ge n (R.jStar.obj K) ∧ t_Z.ge n (R.iShriek.obj K) := rfl

/-- An object `K` belongs to the glued upper aisle `R.gluedGE t_Z t_U n` if and only if
`t_U.IsGE (R.jStar.obj K) n` and `t_Z.IsGE (R.iShriek.obj K) n`. -/
@[simp, grind =]
lemma gluedGE_iff (t_Z : TStructure D_Z) (t_U : TStructure D_U) (n : ℤ) (K : D_X) :
    R.gluedGE t_Z t_U n K ↔ t_U.IsGE (R.jStar.obj K) n ∧ t_Z.IsGE (R.iShriek.obj K) n := by
  simp [gluedGE]

/-- The glued upper aisle `R.gluedGE t_Z t_U n` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsGluedGE
    (t_Z : TStructure D_Z) (t_U : TStructure D_U) (n : ℤ) :
    (R.gluedGE t_Z t_U n).IsClosedUnderIsomorphisms where
  of_iso e h := ⟨(t_U.ge n).prop_of_iso (R.jStar.mapIso e) h.1,
    (t_Z.ge n).prop_of_iso (R.iShriek.mapIso e) h.2⟩

/-! ### Adjunction vanishing and conservativity -/

/-- For every $B \in \mathcal{D}_U$, $i^*(j_! B)$ is a zero object in $\mathcal{D}_Z$. -/
theorem isZero_iStar_jShriek (B : D_U) : IsZero (R.iStar.obj (R.jShriek.obj B)) := by
  rw [IsZero.iff_id_eq_zero]
  apply (R.adjIStarILowerStar.homEquiv (R.jShriek.obj B) _).injective
  apply (R.adjJShriekJStar.homEquiv B _).injective
  exact (R.isZero_jStar_iLowerStar _).eq_of_tgt _ _

/-- For every $B \in \mathcal{D}_U$, $i^!(j_* B)$ is a zero object in $\mathcal{D}_Z$. -/
theorem isZero_iShriek_jLowerStar (B : D_U) : IsZero (R.iShriek.obj (R.jLowerStar.obj B)) := by
  rw [IsZero.iff_id_eq_zero]
  apply (R.adjILowerStarIShriek.homEquiv (R.iShriek.obj (R.jLowerStar.obj B)) _).symm.injective
  apply (R.adjJStarJLowerStar.homEquiv _ B).symm.injective
  exact (R.isZero_jStar_iLowerStar _).eq_of_src _ _

/-- Whenever $j^* K$ is zero, the unit $\eta^*_K : K \to i_* i^* K$ is an isomorphism. -/
theorem isIso_unit_adjIStarILowerStar_of_isZero_jStar {K : D_X} (hK : IsZero (R.jStar.obj K)) :
    IsIso (R.adjIStarILowerStar.unit.app K) :=
  (Triangle.isZero₁_iff_isIso₂ _ (R.distTriang₁ K)).mp (R.jShriek.map_isZero hK)

/-- Whenever $j^* K$ is zero, the counit $\varepsilon^!_{i, K} : i_* i^! K \to K$ is an
isomorphism. -/
theorem isIso_counit_adjILowerStarIShriek_of_isZero_jStar {K : D_X} (hK : IsZero (R.jStar.obj K)) :
    IsIso (R.adjILowerStarIShriek.counit.app K) :=
  (Triangle.isZero₃_iff_isIso₁ _ (R.distTriang₂ K)).mp (R.jLowerStar.map_isZero hK)

/-- An object $K \in \mathcal{D}_X$ satisfies $j^* K = 0$ if and only if $K$ lies in the essential
image of $i_*$. -/
theorem isZero_jStar_iff_essImage_iLowerStar (K : D_X) :
    IsZero (R.jStar.obj K) ↔ R.iLowerStar.essImage K := by
  constructor
  · intro hK
    have := R.isIso_unit_adjIStarILowerStar_of_isZero_jStar hK
    exact R.adjIStarILowerStar.mem_essImage_of_unit_isIso K
  · rintro ⟨A, ⟨e⟩⟩
    exact (R.isZero_jStar_iLowerStar A).of_iso (R.jStar.mapIso e.symm)

/-- Joint conservativity of $(j^*, i^*)$ on objects: $K$ is zero if and only if both $j^* K$ and
$i^* K$ are zero. -/
theorem isZero_iff_jStar_and_iStar (K : D_X) :
    IsZero K ↔ IsZero (R.jStar.obj K) ∧ IsZero (R.iStar.obj K) :=
  ⟨fun hK ↦ ⟨R.jStar.map_isZero hK, R.iStar.map_isZero hK⟩, fun ⟨hj, hi⟩ ↦
    Triangle.isZero₂_of_isZero₁₃ _ (R.distTriang₁ K)
      (R.jShriek.map_isZero hj) (R.iLowerStar.map_isZero hi)⟩

/-- Joint conservativity of $(j^*, i^!)$ on objects: $K$ is zero if and only if both $j^* K$ and
$i^! K$ are zero. -/
theorem isZero_iff_jStar_and_iShriek (K : D_X) :
    IsZero K ↔ IsZero (R.jStar.obj K) ∧ IsZero (R.iShriek.obj K) :=
  ⟨fun hK ↦ ⟨R.jStar.map_isZero hK, R.iShriek.map_isZero hK⟩, fun ⟨hj, hi⟩ ↦
    Triangle.isZero₂_of_isZero₁₃ _ (R.distTriang₂ K)
      (R.iLowerStar.map_isZero hi) (R.jLowerStar.map_isZero hj)⟩

/-! ### Helper lemmas for BBDG gluing -/
private lemma gluedLE_iLowerStar_obj (t_Z : TStructure D_Z) (t_U : TStructure D_U) (n : ℤ)
    (A : D_Z) (hA : t_Z.le n A) : R.gluedLE t_Z t_U n (R.iLowerStar.obj A) :=
  ⟨(t_U.le_iff_isLE _ _).mpr (t_U.isLE_of_isZero (R.isZero_jStar_iLowerStar A) n),
    (t_Z.le n).prop_of_iso (asIso (R.adjIStarILowerStar.counit.app A)).symm hA⟩

private lemma gluedGE_iLowerStar_obj (t_Z : TStructure D_Z) (t_U : TStructure D_U) (n : ℤ)
    (A : D_Z) (hA : t_Z.ge n A) : R.gluedGE t_Z t_U n (R.iLowerStar.obj A) :=
  ⟨(t_U.ge_iff_isGE _ _).mpr (t_U.isGE_of_isZero (R.isZero_jStar_iLowerStar A) n),
    (t_Z.ge n).prop_of_iso (asIso (R.adjILowerStarIShriek.unit.app A)) hA⟩

private lemma gluedLE_jShriek_obj (t_Z : TStructure D_Z) (t_U : TStructure D_U) (n : ℤ)
    (B : D_U) (hB : t_U.le n B) : R.gluedLE t_Z t_U n (R.jShriek.obj B) :=
  ⟨(t_U.le n).prop_of_iso (asIso (R.adjJShriekJStar.unit.app B)) hB,
    (t_Z.le_iff_isLE _ _).mpr (t_Z.isLE_of_isZero (R.isZero_iStar_jShriek B) n)⟩

private lemma gluedGE_jLowerStar_obj (t_Z : TStructure D_Z) (t_U : TStructure D_U) (n : ℤ)
    (B : D_U) (hB : t_U.ge n B) : R.gluedGE t_Z t_U n (R.jLowerStar.obj B) :=
  ⟨(t_U.ge n).prop_of_iso (asIso (R.adjJStarJLowerStar.counit.app B)).symm hB,
    (t_Z.ge_iff_isGE _ _).mpr (t_Z.isGE_of_isZero (R.isZero_iShriek_jLowerStar B) n)⟩

private lemma gluedLE_ext₂ (t_Z : TStructure D_Z) (t_U : TStructure D_U) (n : ℤ)
    (T : Triangle D_X) (hT : T ∈ distTriang D_X)
    (h₁ : R.gluedLE t_Z t_U n T.obj₁) (h₃ : R.gluedLE t_Z t_U n T.obj₃) :
    R.gluedLE t_Z t_U n T.obj₂ :=
  ⟨(t_U.le_iff_isLE _ _).mpr
      (t_U.isLE₂ _ (R.jStar.map_distinguished T hT) n
        ((t_U.le_iff_isLE _ _).mp h₁.1) ((t_U.le_iff_isLE _ _).mp h₃.1)),
    (t_Z.le_iff_isLE _ _).mpr
      (t_Z.isLE₂ _ (R.iStar.map_distinguished T hT) n
        ((t_Z.le_iff_isLE _ _).mp h₁.2) ((t_Z.le_iff_isLE _ _).mp h₃.2))⟩

private lemma gluedGE_ext₂ (t_Z : TStructure D_Z) (t_U : TStructure D_U) (n : ℤ)
    (T : Triangle D_X) (hT : T ∈ distTriang D_X)
    (h₁ : R.gluedGE t_Z t_U n T.obj₁) (h₃ : R.gluedGE t_Z t_U n T.obj₃) :
    R.gluedGE t_Z t_U n T.obj₂ :=
  ⟨(t_U.ge_iff_isGE _ _).mpr
      (t_U.isGE₂ _ (R.jStar.map_distinguished T hT) n
        ((t_U.ge_iff_isGE _ _).mp h₁.1) ((t_U.ge_iff_isGE _ _).mp h₃.1)),
    (t_Z.ge_iff_isGE _ _).mpr
      (t_Z.isGE₂ _ (R.iShriek.map_distinguished T hT) n
        ((t_Z.ge_iff_isGE _ _).mp h₁.2) ((t_Z.ge_iff_isGE _ _).mp h₃.2))⟩

private lemma gluedLE_shift (t_Z : TStructure D_Z) (t_U : TStructure D_U)
    (n a n' : ℤ) (h : a + n' = n) (K : D_X) (hK : R.gluedLE t_Z t_U n K) :
    R.gluedLE t_Z t_U n' (K⟦a⟧) :=
  ⟨(t_U.le n').prop_of_iso ((R.jStar.commShiftIso a).symm.app K)
      (t_U.le_shift n a n' h _ hK.1),
    (t_Z.le n').prop_of_iso ((R.iStar.commShiftIso a).symm.app K)
      (t_Z.le_shift n a n' h _ hK.2)⟩

private lemma gluedGE_shift (t_Z : TStructure D_Z) (t_U : TStructure D_U)
    (n a n' : ℤ) (h : a + n' = n) (K : D_X) (hK : R.gluedGE t_Z t_U n K) :
    R.gluedGE t_Z t_U n' (K⟦a⟧) :=
  ⟨(t_U.ge n').prop_of_iso ((R.jStar.commShiftIso a).symm.app K)
      (t_U.ge_shift n a n' h _ hK.1),
    (t_Z.ge n').prop_of_iso ((R.iShriek.commShiftIso a).symm.app K)
      (t_Z.ge_shift n a n' h _ hK.2)⟩

private lemma eq_zero_of_gluedLE_zero_of_gluedGE_one (t_Z : TStructure D_Z) (t_U : TStructure D_U)
    {X Y : D_X} (f : X ⟶ Y) (hX : R.gluedLE t_Z t_U 0 X) (hY : R.gluedGE t_Z t_U 1 Y) :
    f = 0 := by
  have h1 : R.adjJShriekJStar.counit.app X ≫ f = 0 := by
    apply (R.adjJShriekJStar.homEquiv (R.jStar.obj X) Y).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, R.jStar.map_zero, Limits.comp_zero,
      R.jStar.map_comp, ← Category.assoc, R.adjJShriekJStar.right_triangle_components,
      Category.id_comp]
    exact t_U.zero' (R.jStar.map f) hX.1 hY.1
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ (R.distTriang₁ X) f h1
  have hg0 : g = 0 := by
    apply (R.adjILowerStarIShriek.homEquiv (R.iStar.obj X) Y).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, R.iShriek.map_zero, Limits.comp_zero]
    exact t_Z.zero' _ hX.2 hY.2
  rw [hg, hg0, Limits.comp_zero]

private lemma exists_glued_triangle_zero_one [_root_.CategoryTheory.IsTriangulated D_X]
    (t_Z : TStructure D_Z) (t_U : TStructure D_U) (K : D_X) :
    ∃ (X Y : D_X) (_ : R.gluedLE t_Z t_U 0 X) (_ : R.gluedGE t_Z t_U 1 Y)
      (f : X ⟶ K) (g : K ⟶ Y) (h : Y ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang D_X := by
  obtain ⟨U₀, U₁, hU₀, hU₁, u, v_U, w_U, hTU⟩ := t_U.exists_triangle_zero_one (R.jStar.obj K)
  have hmapTU : R.jShriek.mapTriangle.obj (Triangle.mk u v_U w_U) ∈ distTriang D_X :=
    R.jShriek.map_distinguished _ hTU
  obtain ⟨K₁, q₁, d₁, hT₁⟩ :=
    distinguished_cocone_triangle (R.jShriek.map u ≫ R.adjJShriekJStar.counit.app K)
  let oct₁ := someOctahedron rfl hmapTU (R.distTriang₁ K) hT₁
  have hjK₁ : t_U.ge 1 (R.jStar.obj K₁) := by
    have hmap₁ := R.jStar.map_distinguished _ oct₁.mem
    have hiso₁ : IsIso (R.jStar.map oct₁.m₁) :=
      (Triangle.isZero₃_iff_isIso₁ _ hmap₁).mp (R.isZero_jStar_iLowerStar (R.iStar.obj K))
    exact (t_U.ge 1).prop_of_isIso (R.jStar.map oct₁.m₁)
      ((t_U.ge 1).prop_of_isIso (R.adjJShriekJStar.unit.app U₁) hU₁)
  obtain ⟨Z₀, Z₁, hZ₀, hZ₁, w, v_Z, w_Z, hTZ⟩ := t_Z.exists_triangle_zero_one (R.iShriek.obj K₁)
  have hmapTZ : R.iLowerStar.mapTriangle.obj (Triangle.mk w v_Z w_Z) ∈ distTriang D_X :=
    R.iLowerStar.map_distinguished _ hTZ
  obtain ⟨B, q₂, d₂, hT₂⟩ :=
    distinguished_cocone_triangle (R.iLowerStar.map w ≫ R.adjILowerStarIShriek.counit.app K₁)
  let oct₂ := someOctahedron rfl hmapTZ (R.distTriang₂ K₁) hT₂
  have hB : R.gluedGE t_Z t_U 1 B :=
    gluedGE_ext₂ R t_Z t_U 1 _ oct₂.mem
      (gluedGE_iLowerStar_obj R t_Z t_U 1 Z₁ hZ₁)
      (gluedGE_jLowerStar_obj R t_Z t_U 1 _ hjK₁)
  obtain ⟨A, pA, dA, hTA⟩ := distinguished_cocone_triangle₁ (q₁ ≫ q₂)
  let oct₃ := someOctahedron rfl (rot_of_distTriang _ hT₁) (rot_of_distTriang _ hT₂)
    (rot_of_distTriang _ hTA)
  have hA : R.gluedLE t_Z t_U 0 A := by
    have hA1 : R.gluedLE t_Z t_U (-1) (A⟦(1 : ℤ)⟧) :=
      gluedLE_ext₂ R t_Z t_U (-1) _ oct₃.mem
        (gluedLE_shift R t_Z t_U 0 1 (-1) (by lia) _ (gluedLE_jShriek_obj R t_Z t_U 0 U₀ hU₀))
        (gluedLE_shift R t_Z t_U 0 1 (-1) (by lia) _ (gluedLE_iLowerStar_obj R t_Z t_U 0 Z₀ hZ₀))
    exact (R.gluedLE t_Z t_U 0).prop_of_iso ((shiftEquiv D_X (1 : ℤ)).unitIso.symm.app A)
      (gluedLE_shift R t_Z t_U (-1) (-1) 0 (by lia) _ hA1)
  exact ⟨A, B, hA, hB, pA, q₁ ≫ q₂, dA, hTA⟩

end Basic

/-! ### BBDG glued $t$-structure, non-degeneracy transfer, and $t$-exactness -/

section GluedTStructure

variable {D_Z : Type u₁} [Category.{v₁} D_Z] [Preadditive D_Z] [HasZeroObject D_Z]
  [HasShift D_Z ℤ] [∀ n : ℤ, (shiftFunctor D_Z n).Additive] [Pretriangulated D_Z]
  {D_X : Type u₂} [Category.{v₂} D_X] [Preadditive D_X] [HasZeroObject D_X]
  [HasShift D_X ℤ] [∀ n : ℤ, (shiftFunctor D_X n).Additive] [Pretriangulated D_X]
  [_root_.CategoryTheory.IsTriangulated D_X]
  {D_U : Type u₃} [Category.{v₃} D_U] [Preadditive D_U] [HasZeroObject D_U]
  [HasShift D_U ℤ] [∀ n : ℤ, (shiftFunctor D_U n).Additive] [Pretriangulated D_U]
  (R : Recollement D_Z D_X D_U) (t_Z : TStructure D_Z) (t_U : TStructure D_U)

/-- The Beilinson–Bernstein–Deligne–Gabber glued $t$-structure on `D_X` constructed from
$t$-structures `t_Z` on `D_Z` and `t_U` on `D_U` across a triangulated recollement `R`. -/
noncomputable def gluedTStructure : TStructure D_X where
  le := R.gluedLE t_Z t_U
  ge := R.gluedGE t_Z t_U
  le_shift := private gluedLE_shift R t_Z t_U
  ge_shift := private gluedGE_shift R t_Z t_U
  zero' {_ _} f hX hY := private eq_zero_of_gluedLE_zero_of_gluedGE_one R t_Z t_U f hX hY
  le_zero_le _ hK := ⟨t_U.le_zero_le _ hK.1, t_Z.le_zero_le _ hK.2⟩
  ge_one_le _ hK := ⟨t_U.ge_one_le _ hK.1, t_Z.ge_one_le _ hK.2⟩
  exists_triangle_zero_one := private exists_glued_triangle_zero_one R t_Z t_U

/-- The degree-`n` lower aisle of `R.gluedTStructure t_Z t_U` is `R.gluedLE t_Z t_U n`. -/
@[simp]
lemma gluedTStructure_le (n : ℤ) : (R.gluedTStructure t_Z t_U).le n = R.gluedLE t_Z t_U n := rfl

/-- The degree-`n` upper aisle of `R.gluedTStructure t_Z t_U` is `R.gluedGE t_Z t_U n`. -/
@[simp]
lemma gluedTStructure_ge (n : ℤ) : (R.gluedTStructure t_Z t_U).ge n = R.gluedGE t_Z t_U n := rfl

/-- An object `K` satisfies `(R.gluedTStructure t_Z t_U).IsLE K n` if and only if
`t_U.IsLE (R.jStar.obj K) n` and `t_Z.IsLE (R.iStar.obj K) n`. -/
@[simp, grind =]
lemma isLE_gluedTStructure_iff (K : D_X) (n : ℤ) :
    (R.gluedTStructure t_Z t_U).IsLE K n ↔
      t_U.IsLE (R.jStar.obj K) n ∧ t_Z.IsLE (R.iStar.obj K) n := by
  rw [← TStructure.le_iff_isLE, gluedTStructure_le, gluedLE_iff]

/-- An object `K` satisfies `(R.gluedTStructure t_Z t_U).IsGE K n` if and only if
`t_U.IsGE (R.jStar.obj K) n` and `t_Z.IsGE (R.iShriek.obj K) n`. -/
@[simp, grind =]
lemma isGE_gluedTStructure_iff (K : D_X) (n : ℤ) :
    (R.gluedTStructure t_Z t_U).IsGE K n ↔
      t_U.IsGE (R.jStar.obj K) n ∧ t_Z.IsGE (R.iShriek.obj K) n := by
  rw [← TStructure.ge_iff_isGE, gluedTStructure_ge, gluedGE_iff]

/-- An object `K` lies in the heart of `R.gluedTStructure t_Z t_U` if and only if `R.jStar.obj K`
and `R.iStar.obj K` are `≤ 0` while `R.jStar.obj K` and `R.iShriek.obj K` are `≥ 0`. -/
@[grind =]
lemma mem_heart_gluedTStructure_iff (K : D_X) :
    (R.gluedTStructure t_Z t_U).heart K ↔
      (t_U.IsLE (R.jStar.obj K) 0 ∧ t_Z.IsLE (R.iStar.obj K) 0) ∧
      (t_U.IsGE (R.jStar.obj K) 0 ∧ t_Z.IsGE (R.iShriek.obj K) 0) := by
  rw [TStructure.mem_heart_iff, isLE_gluedTStructure_iff, isGE_gluedTStructure_iff]

/-- Non-degeneracy transfer for lower aisles: if both `t_Z` and `t_U` have trivial intersection of
lower aisles, then so does `R.gluedTStructure t_Z t_U`. -/
theorem isZero_of_forall_isLE_gluedTStructure
    (hZ : ∀ A : D_Z, (∀ n : ℤ, t_Z.IsLE A n) → IsZero A)
    (hU : ∀ B : D_U, (∀ n : ℤ, t_U.IsLE B n) → IsZero B)
    (K : D_X) (hK : ∀ n : ℤ, (R.gluedTStructure t_Z t_U).IsLE K n) :
    IsZero K :=
  (R.isZero_iff_jStar_and_iStar K).mpr
    ⟨hU _ fun n ↦ ((R.isLE_gluedTStructure_iff t_Z t_U K n).mp (hK n)).1,
      hZ _ fun n ↦ ((R.isLE_gluedTStructure_iff t_Z t_U K n).mp (hK n)).2⟩

/-- Non-degeneracy transfer for upper aisles: if both `t_Z` and `t_U` have trivial intersection of
upper aisles, then so does `R.gluedTStructure t_Z t_U`. -/
theorem isZero_of_forall_isGE_gluedTStructure
    (hZ : ∀ A : D_Z, (∀ n : ℤ, t_Z.IsGE A n) → IsZero A)
    (hU : ∀ B : D_U, (∀ n : ℤ, t_U.IsGE B n) → IsZero B)
    (K : D_X) (hK : ∀ n : ℤ, (R.gluedTStructure t_Z t_U).IsGE K n) :
    IsZero K :=
  (R.isZero_iff_jStar_and_iShriek K).mpr
    ⟨hU _ fun n ↦ ((R.isGE_gluedTStructure_iff t_Z t_U K n).mp (hK n)).1,
      hZ _ fun n ↦ ((R.isGE_gluedTStructure_iff t_Z t_U K n).mp (hK n)).2⟩

/-- Closed pushforward $i_*$ is right $t$-exact relative to `t_Z` and the glued $t$-structure. -/
instance instRightTExactILowerStar : R.iLowerStar.RightTExact t_Z (R.gluedTStructure t_Z t_U) :=
  Functor.RightTExact.mk _ _ _ fun A _ ↦ ⟨gluedLE_iLowerStar_obj R t_Z t_U 0 A (t_Z.le_of_isLE A 0)⟩

/-- Closed pushforward $i_*$ is left $t$-exact relative to `t_Z` and the glued $t$-structure. -/
instance instLeftTExactILowerStar : R.iLowerStar.LeftTExact t_Z (R.gluedTStructure t_Z t_U) :=
  Functor.LeftTExact.mk _ _ _ fun A _ ↦ ⟨gluedGE_iLowerStar_obj R t_Z t_U 0 A (t_Z.ge_of_isGE A 0)⟩

/-- Closed pushforward $i_*$ is $t$-exact relative to `t_Z` and the glued $t$-structure. -/
instance instTExactILowerStar : R.iLowerStar.TExact t_Z (R.gluedTStructure t_Z t_U) where

/-- Open restriction $j^*$ is right $t$-exact relative to the glued $t$-structure and `t_U`. -/
instance instRightTExactJStar : R.jStar.RightTExact (R.gluedTStructure t_Z t_U) t_U :=
  Functor.RightTExact.mk _ _ _ fun K hK ↦ ((R.isLE_gluedTStructure_iff t_Z t_U K 0).mp hK).1

/-- Open restriction $j^*$ is left $t$-exact relative to the glued $t$-structure and `t_U`. -/
instance instLeftTExactJStar : R.jStar.LeftTExact (R.gluedTStructure t_Z t_U) t_U :=
  Functor.LeftTExact.mk _ _ _ fun K hK ↦ ((R.isGE_gluedTStructure_iff t_Z t_U K 0).mp hK).1

/-- Open restriction $j^*$ is $t$-exact relative to the glued $t$-structure and `t_U`. -/
instance instTExactJStar : R.jStar.TExact (R.gluedTStructure t_Z t_U) t_U where

/-- Open extension-by-zero $j_!$ is right $t$-exact relative to `t_U` and the glued
$t$-structure. -/
instance instRightTExactJShriek : R.jShriek.RightTExact t_U (R.gluedTStructure t_Z t_U) :=
  Functor.RightTExact.mk _ _ _ fun B _ ↦ ⟨gluedLE_jShriek_obj R t_Z t_U 0 B (t_U.le_of_isLE B 0)⟩

/-- Closed pullback $i^*$ is right $t$-exact relative to the glued $t$-structure and `t_Z`. -/
instance instRightTExactIStar : R.iStar.RightTExact (R.gluedTStructure t_Z t_U) t_Z :=
  Functor.RightTExact.mk _ _ _ fun K hK ↦ ((R.isLE_gluedTStructure_iff t_Z t_U K 0).mp hK).2

/-- Open pushforward $j_*$ is left $t$-exact relative to `t_U` and the glued $t$-structure. -/
instance instLeftTExactJLowerStar : R.jLowerStar.LeftTExact t_U (R.gluedTStructure t_Z t_U) :=
  Functor.LeftTExact.mk _ _ _ fun B _ ↦
    ⟨gluedGE_jLowerStar_obj R t_Z t_U 0 B (t_U.ge_of_isGE B 0)⟩

/-- Closed exceptional pullback $i^!$ is left $t$-exact relative to the glued $t$-structure and
`t_Z`. -/
instance instLeftTExactIShriek : R.iShriek.LeftTExact (R.gluedTStructure t_Z t_U) t_Z :=
  Functor.LeftTExact.mk _ _ _ fun K hK ↦ ((R.isGE_gluedTStructure_iff t_Z t_U K 0).mp hK).2

/-- Non-degeneracy transfers across a recollement gluing step (`thm:ag-ps-bbdg-gluing` (i)). -/
theorem isNonDegenerate_gluedTStructure
    {t_Z : TStructure D_Z} {t_U : TStructure D_U}
    (htZ : t_Z.IsNonDegenerate) (htU : t_U.IsNonDegenerate) :
    (R.gluedTStructure t_Z t_U).IsNonDegenerate :=
  ⟨R.isZero_of_forall_isLE_gluedTStructure t_Z t_U htZ.1 htU.1,
    R.isZero_of_forall_isGE_gluedTStructure t_Z t_U htZ.2 htU.2⟩

end GluedTStructure

end Recollement

/-! ### Inductive stratified recollement towers -/

section RecollementTower

variable {D₀ : Type u₁} [Category.{v₁} D₀] [Preadditive D₀] [HasZeroObject D₀] [HasShift D₀ ℤ]
  [∀ n : ℤ, (shiftFunctor D₀ n).Additive] [Pretriangulated D₀]
  [_root_.CategoryTheory.IsTriangulated D₀]

/-- Inductive `k`-step triangulated recollement tower gluing $t$-structures across a finite
stratification `U_k ↪ ⋯ ↪ U_0 = X`. -/
inductive RecollementTower (t₀ : TStructure D₀) :
    ∀ {D_tot : Type u₁} [Category.{v₁} D_tot] [Preadditive D_tot] [HasZeroObject D_tot]
      [HasShift D_tot ℤ] [∀ n : ℤ, (shiftFunctor D_tot n).Additive] [Pretriangulated D_tot]
      [_root_.CategoryTheory.IsTriangulated D_tot],
      TStructure D_tot → ℕ → Type (max (u₁ + 1) (v₁ + 1)) where
  /-- Zero-step tower (`k = 0`) on an open stratum `D₀`. -/
  | base : RecollementTower t₀ t₀ 0
  /-- Outer recollement gluing a closed stratum `(D_Z, t_Z)` with a `k`-step open stage
  `(D_M, t_M)` into `(D_tot, R.gluedTStructure t_Z t_M)`. -/
  | step {k : ℕ}
      (D_M : Type u₁) [Category.{v₁} D_M] [Preadditive D_M] [HasZeroObject D_M] [HasShift D_M ℤ]
      [∀ n : ℤ, (shiftFunctor D_M n).Additive] [Pretriangulated D_M]
      [_root_.CategoryTheory.IsTriangulated D_M]
      (D_Z : Type u₁) [Category.{v₁} D_Z] [Preadditive D_Z] [HasZeroObject D_Z] [HasShift D_Z ℤ]
      [∀ n : ℤ, (shiftFunctor D_Z n).Additive] [Pretriangulated D_Z]
      [_root_.CategoryTheory.IsTriangulated D_Z]
      {D_tot : Type u₁} [Category.{v₁} D_tot] [Preadditive D_tot] [HasZeroObject D_tot]
      [HasShift D_tot ℤ] [∀ n : ℤ, (shiftFunctor D_tot n).Additive] [Pretriangulated D_tot]
      [_root_.CategoryTheory.IsTriangulated D_tot]
      (t_M : TStructure D_M) (t_Z : TStructure D_Z) (R : Recollement D_Z D_tot D_M)
      (rest : RecollementTower t₀ t_M k) :
      RecollementTower t₀ (R.gluedTStructure t_Z t_M) (k + 1)

namespace RecollementTower

/-- The ambient glued $t$-structure carried by a `RecollementTower`. -/
abbrev gluedTStructure
    {D_tot : Type u₁} [Category.{v₁} D_tot] [Preadditive D_tot] [HasZeroObject D_tot]
    [HasShift D_tot ℤ] [∀ n : ℤ, (shiftFunctor D_tot n).Additive] [Pretriangulated D_tot]
    [_root_.CategoryTheory.IsTriangulated D_tot] {t₀ : TStructure D₀} {t_tot : TStructure D_tot}
    {k : ℕ} (_T : RecollementTower t₀ t_tot k) : TStructure D_tot :=
  t_tot

/-- Conjunction of non-degeneracy across every closed and open stratum in a `RecollementTower`. -/
def AllNonDegenerate
    {D_tot : Type u₁} [Category.{v₁} D_tot] [Preadditive D_tot] [HasZeroObject D_tot]
    [HasShift D_tot ℤ] [∀ n : ℤ, (shiftFunctor D_tot n).Additive] [Pretriangulated D_tot]
    [_root_.CategoryTheory.IsTriangulated D_tot] {t₀ : TStructure D₀} {t_tot : TStructure D_tot}
    {k : ℕ} (T : RecollementTower t₀ t_tot k) : Prop := by
  induction T with
  | base => exact t₀.IsNonDegenerate
  | step _ _ _ t_Z _ _ ih => exact t_Z.IsNonDegenerate ∧ ih

@[simp, grind =]
lemma allNonDegenerate_base {t₀ : TStructure D₀} :
    (RecollementTower.base (t₀ := t₀)).AllNonDegenerate = t₀.IsNonDegenerate := rfl

@[simp, grind =]
lemma allNonDegenerate_step {k : ℕ}
    (D_M : Type u₁) [Category.{v₁} D_M] [Preadditive D_M] [HasZeroObject D_M] [HasShift D_M ℤ]
    [∀ n : ℤ, (shiftFunctor D_M n).Additive] [Pretriangulated D_M]
    [_root_.CategoryTheory.IsTriangulated D_M]
    (D_Z : Type u₁) [Category.{v₁} D_Z] [Preadditive D_Z] [HasZeroObject D_Z] [HasShift D_Z ℤ]
    [∀ n : ℤ, (shiftFunctor D_Z n).Additive] [Pretriangulated D_Z]
    [_root_.CategoryTheory.IsTriangulated D_Z]
    {D_X : Type u₁} [Category.{v₁} D_X] [Preadditive D_X] [HasZeroObject D_X] [HasShift D_X ℤ]
    [∀ n : ℤ, (shiftFunctor D_X n).Additive] [Pretriangulated D_X]
    [_root_.CategoryTheory.IsTriangulated D_X] {t₀ : TStructure D₀}
    (t_M : TStructure D_M) (t_Z : TStructure D_Z) (R : Recollement D_Z D_X D_M)
    (rest : RecollementTower t₀ t_M k) :
    (RecollementTower.step D_M D_Z t_M t_Z R rest).AllNonDegenerate =
      (t_Z.IsNonDegenerate ∧ rest.AllNonDegenerate) := rfl

/-- Non-degeneracy of `T.gluedTStructure` by induction along the recollement tower. -/
theorem isNonDegenerate_gluedTStructure
    {D_tot : Type u₁} [Category.{v₁} D_tot] [Preadditive D_tot] [HasZeroObject D_tot]
    [HasShift D_tot ℤ] [∀ n : ℤ, (shiftFunctor D_tot n).Additive] [Pretriangulated D_tot]
    [_root_.CategoryTheory.IsTriangulated D_tot] {t₀ : TStructure D₀} {t_tot : TStructure D_tot}
    {k : ℕ} (T : RecollementTower t₀ t_tot k) (hND : T.AllNonDegenerate) :
    T.gluedTStructure.IsNonDegenerate := by
  induction T with
  | base => exact hND
  | step _ _ _ _ R _ ih => exact R.isNonDegenerate_gluedTStructure hND.1 (ih hND.2)

end RecollementTower

end RecollementTower

/-! ### Componentwise triangulated products and zero-section adjunctions -/

section ProdAdj

variable (C : Type u₁) [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (D : Type u₂) [Category.{v₂} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- The Cartesian product of two triangulated categories is triangulated for the componentwise
shift and pretriangulated structure. -/
instance instIsTriangulatedProd
    [_root_.CategoryTheory.IsTriangulated C] [_root_.CategoryTheory.IsTriangulated D] :
    _root_.CategoryTheory.IsTriangulated (C × D) where
  octahedron_axiom {X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ u₁₂ u₂₃ u₁₃} comm
      {v₁₂ w₁₂} h₁₂ {v₂₃ w₂₃} h₂₃ {v₁₃ w₁₃} h₁₃ := by
    let oct₁ := someOctahedron (congrArg _root_.Prod.fst comm) h₁₂.1 h₂₃.1 h₁₃.1
    let oct₂ := someOctahedron (congrArg _root_.Prod.snd comm) h₁₂.2 h₂₃.2 h₁₃.2
    refine ⟨{
      m₁ := (oct₁.m₁, oct₂.m₁)
      m₃ := (oct₁.m₃, oct₂.m₃)
      comm₁ := Prod.hom_ext oct₁.comm₁ oct₂.comm₁
      comm₂ := Prod.hom_ext (by simpa using oct₁.comm₂) (by simpa using oct₂.comm₂)
      comm₃ := Prod.hom_ext oct₁.comm₃ oct₂.comm₃
      comm₄ := Prod.hom_ext (by simpa using oct₁.comm₄) (by simpa using oct₂.comm₄)
      mem := ⟨isomorphic_distinguished _ oct₁.mem _
          (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp)),
        isomorphic_distinguished _ oct₂.mem _
          (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp))⟩
    }⟩

/-- First projection `CategoryTheory.Prod.fst C D` is left adjoint to the zero-padded section
`CategoryTheory.Prod.sectL C (0 : D)`. -/
@[simps! unit_app_fst unit_app_snd counit_app]
noncomputable def fstSectLAdj :
    CategoryTheory.Prod.fst C D ⊣ CategoryTheory.Prod.sectL C (0 : D) :=
  Adjunction.mkOfUnitCounit
    { unit := { app := fun X ↦ (𝟙 X.1, 0)
                naturality := fun _ _ _ ↦ Prod.hom_ext
                  ((Category.comp_id _).trans (Category.id_comp _).symm)
                  ((isZero_zero D).eq_of_tgt _ _) }
      counit := { app := fun A ↦ 𝟙 A
                  naturality := fun _ _ _ ↦
                    (Category.comp_id _).trans (Category.id_comp _).symm }
      left_triangle := NatTrans.ext (funext fun X ↦
        (Category.id_comp _).trans (Category.id_comp (𝟙 X.1)))
      right_triangle := NatTrans.ext (funext fun A ↦ Prod.hom_ext
        ((Category.id_comp _).trans (Category.id_comp (𝟙 A)))
        ((isZero_zero D).eq_of_tgt _ _)) }

/-- Zero-padded section `CategoryTheory.Prod.sectL C (0 : D)` is left adjoint to the first
projection `CategoryTheory.Prod.fst C D`. -/
@[simps! unit_app counit_app_fst counit_app_snd]
noncomputable def sectLFstAdj :
    CategoryTheory.Prod.sectL C (0 : D) ⊣ CategoryTheory.Prod.fst C D :=
  Adjunction.mkOfUnitCounit
    { unit := { app := fun A ↦ 𝟙 A
                naturality := fun _ _ _ ↦
                  (Category.comp_id _).trans (Category.id_comp _).symm }
      counit := { app := fun X ↦ (𝟙 X.1, 0)
                  naturality := fun _ _ _ ↦ Prod.hom_ext
                    ((Category.comp_id _).trans (Category.id_comp _).symm)
                    ((isZero_zero D).eq_of_src _ _) }
      left_triangle := NatTrans.ext (funext fun A ↦ Prod.hom_ext
        ((Category.id_comp _).trans (Category.id_comp (𝟙 A)))
        ((isZero_zero D).eq_of_src _ _))
      right_triangle := NatTrans.ext (funext fun X ↦
        (Category.id_comp _).trans (Category.id_comp (𝟙 X.1))) }

/-- Zero-padded section `CategoryTheory.Prod.sectR (0 : C) D` is left adjoint to the second
projection `CategoryTheory.Prod.snd C D`. -/
@[simps! unit_app counit_app_fst counit_app_snd]
noncomputable def sectRSndAdj :
    CategoryTheory.Prod.sectR (0 : C) D ⊣ CategoryTheory.Prod.snd C D :=
  Adjunction.mkOfUnitCounit
    { unit := { app := fun B ↦ 𝟙 B
                naturality := fun _ _ _ ↦
                  (Category.comp_id _).trans (Category.id_comp _).symm }
      counit := { app := fun X ↦ (0, 𝟙 X.2)
                  naturality := fun _ _ _ ↦ Prod.hom_ext
                    ((isZero_zero C).eq_of_src _ _)
                    ((Category.comp_id _).trans (Category.id_comp _).symm) }
      left_triangle := NatTrans.ext (funext fun B ↦ Prod.hom_ext
        ((isZero_zero C).eq_of_src _ _)
        ((Category.id_comp _).trans (Category.id_comp (𝟙 B))))
      right_triangle := NatTrans.ext (funext fun X ↦
        (Category.id_comp _).trans (Category.id_comp (𝟙 X.2))) }

/-- Second projection `CategoryTheory.Prod.snd C D` is left adjoint to the zero-padded section
`CategoryTheory.Prod.sectR (0 : C) D`. -/
@[simps! unit_app_fst unit_app_snd counit_app]
noncomputable def sndSectRAdj :
    CategoryTheory.Prod.snd C D ⊣ CategoryTheory.Prod.sectR (0 : C) D :=
  Adjunction.mkOfUnitCounit
    { unit := { app := fun X ↦ (0, 𝟙 X.2)
                naturality := fun _ _ _ ↦ Prod.hom_ext
                  ((isZero_zero C).eq_of_tgt _ _)
                  ((Category.comp_id _).trans (Category.id_comp _).symm) }
      counit := { app := fun B ↦ 𝟙 B
                  naturality := fun _ _ _ ↦
                    (Category.comp_id _).trans (Category.id_comp _).symm }
      left_triangle := NatTrans.ext (funext fun X ↦
        (Category.id_comp _).trans (Category.id_comp (𝟙 X.2)))
      right_triangle := NatTrans.ext (funext fun B ↦ Prod.hom_ext
        ((isZero_zero C).eq_of_tgt _ _)
        ((Category.id_comp _).trans (Category.id_comp (𝟙 B)))) }

/-- Shift compatibility of `fstSectLAdj`. -/
instance instCommShiftFstSectLAdj : (fstSectLAdj C D).CommShift ℤ :=
  Adjunction.CommShift.mk' (fstSectLAdj C D) ℤ
    ⟨fun a ↦ NatTrans.ext (funext fun X ↦ Prod.hom_ext
      (by
        rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
          Functor.commShiftIso_id_hom_app, Functor.commShiftIso_comp_hom_app]
        exact (Category.id_comp _).trans <| ((shiftFunctor C a).map_id X.1).trans <|
          ((Category.id_comp _).trans (Category.id_comp (𝟙 (X.1⟦a⟧)))).symm)
      (((shiftFunctor D a).map_isZero (isZero_zero D)).eq_of_tgt _ _))⟩

/-- Shift compatibility of `sectLFstAdj`. -/
instance instCommShiftSectLFstAdj : (sectLFstAdj C D).CommShift ℤ :=
  Adjunction.CommShift.mk' (sectLFstAdj C D) ℤ
    ⟨fun a ↦ NatTrans.ext (funext fun A ↦ by
      rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
        Functor.commShiftIso_id_hom_app, Functor.commShiftIso_comp_hom_app]
      exact (Category.id_comp _).trans <| ((shiftFunctor C a).map_id A).trans <|
        ((Category.id_comp _).trans (Category.id_comp (𝟙 (A⟦a⟧)))).symm)⟩

/-- Shift compatibility of `sectRSndAdj`. -/
instance instCommShiftSectRSndAdj : (sectRSndAdj C D).CommShift ℤ :=
  Adjunction.CommShift.mk' (sectRSndAdj C D) ℤ
    ⟨fun a ↦ NatTrans.ext (funext fun B ↦ by
      rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
        Functor.commShiftIso_id_hom_app, Functor.commShiftIso_comp_hom_app]
      exact (Category.id_comp _).trans <| ((shiftFunctor D a).map_id B).trans <|
        ((Category.id_comp _).trans (Category.id_comp (𝟙 (B⟦a⟧)))).symm)⟩

/-- Shift compatibility of `sndSectRAdj`. -/
instance instCommShiftSndSectRAdj : (sndSectRAdj C D).CommShift ℤ :=
  Adjunction.CommShift.mk' (sndSectRAdj C D) ℤ
    ⟨fun a ↦ NatTrans.ext (funext fun X ↦ Prod.hom_ext
      (((shiftFunctor C a).map_isZero (isZero_zero C)).eq_of_tgt _ _)
      (by
        rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
          Functor.commShiftIso_id_hom_app, Functor.commShiftIso_comp_hom_app]
        exact (Category.id_comp _).trans <| ((shiftFunctor D a).map_id X.2).trans <|
          ((Category.id_comp _).trans (Category.id_comp (𝟙 (X.2⟦a⟧)))).symm))⟩

end ProdAdj

section ProdZeroSectionFullFaithful

variable (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]

/-- Inserting a zero object in the second coordinate is fully faithful. -/
private noncomputable def fullyFaithfulSectLZero [HasZeroObject D] :
    (CategoryTheory.Prod.sectL C (0 : D)).FullyFaithful where
  preimage f := f.1
  map_preimage _ := Prod.hom_ext rfl ((isZero_zero D).eq_of_tgt _ _)
  preimage_map _ := rfl

/-- Inserting a zero object in the first coordinate is fully faithful. -/
private noncomputable def fullyFaithfulSectRZero [HasZeroObject C] :
    (CategoryTheory.Prod.sectR (0 : C) D).FullyFaithful where
  preimage f := f.2
  map_preimage _ := Prod.hom_ext ((isZero_zero C).eq_of_tgt _ _) rfl
  preimage_map _ := rfl

end ProdZeroSectionFullFaithful

/-! ### Product triangulated recollement and glued heart equivalence -/

namespace Recollement

section ProdRecollement

variable (D_Z : Type u₁) [Category.{v₁} D_Z] [Preadditive D_Z] [HasZeroObject D_Z]
  [HasShift D_Z ℤ] [∀ n : ℤ, (shiftFunctor D_Z n).Additive] [Pretriangulated D_Z]
  (D_U : Type u₂) [Category.{v₂} D_U] [Preadditive D_U] [HasZeroObject D_U]
  [HasShift D_U ℤ] [∀ n : ℤ, (shiftFunctor D_U n).Additive] [Pretriangulated D_U]

/-- The canonical triangulated recollement on the componentwise product `D_Z × D_U` given by
projections and zero-padded inclusions. -/
@[simps iStar iLowerStar iShriek jShriek jStar jLowerStar δ₁ δ₂]
noncomputable def prod : Recollement D_Z (D_Z × D_U) D_U where
  iStar := CategoryTheory.Prod.fst D_Z D_U
  iLowerStar := CategoryTheory.Prod.sectL D_Z (0 : D_U)
  iShriek := CategoryTheory.Prod.fst D_Z D_U
  jShriek := CategoryTheory.Prod.sectR (0 : D_Z) D_U
  jStar := CategoryTheory.Prod.snd D_Z D_U
  jLowerStar := CategoryTheory.Prod.sectR (0 : D_Z) D_U
  adjIStarILowerStar := fstSectLAdj D_Z D_U
  adjILowerStarIShriek := sectLFstAdj D_Z D_U
  adjJShriekJStar := sectRSndAdj D_Z D_U
  adjJStarJLowerStar := sndSectRAdj D_Z D_U
  fullILowerStar := private (fullyFaithfulSectLZero D_Z D_U).full
  faithfulILowerStar := private (fullyFaithfulSectLZero D_Z D_U).faithful
  fullJShriek := private (fullyFaithfulSectRZero D_Z D_U).full
  faithfulJShriek := private (fullyFaithfulSectRZero D_Z D_U).faithful
  fullJLowerStar := private (fullyFaithfulSectRZero D_Z D_U).full
  faithfulJLowerStar := private (fullyFaithfulSectRZero D_Z D_U).faithful
  isZero_jStar_iLowerStar _ := isZero_zero D_U
  δ₁ _ := 0
  distTriang₁ K :=
    ⟨(Triangle.distinguished_iff_of_isZero₁ _ (isZero_zero D_Z)).mpr
        (inferInstanceAs (IsIso (𝟙 K.1))),
      (Triangle.distinguished_iff_of_isZero₃ _ (isZero_zero D_U)).mpr
        (inferInstanceAs (IsIso (𝟙 K.2)))⟩
  δ₂ _ := 0
  distTriang₂ K :=
    ⟨(Triangle.distinguished_iff_of_isZero₃ _ (isZero_zero D_Z)).mpr
        (inferInstanceAs (IsIso (𝟙 K.1))),
      (Triangle.distinguished_iff_of_isZero₁ _ (isZero_zero D_U)).mpr
        (inferInstanceAs (IsIso (𝟙 K.2)))⟩

variable {D_Z D_U}

/-- On `Recollement.prod D_Z D_U`, the glued lower aisle at `n` is the product predicate
`t_Z.IsLE X.1 n ∧ t_U.IsLE X.2 n`. -/
@[grind =]
theorem gluedLE_prod_iff (t_Z : TStructure D_Z) (t_U : TStructure D_U) (n : ℤ) (X : D_Z × D_U) :
    (Recollement.prod D_Z D_U).gluedLE t_Z t_U n X ↔ t_Z.IsLE X.1 n ∧ t_U.IsLE X.2 n := by
  rw [gluedLE_iff, prod_jStar, prod_iStar, CategoryTheory.Prod.snd_obj,
    CategoryTheory.Prod.fst_obj, and_comm]

/-- On `Recollement.prod D_Z D_U`, the glued upper aisle at `n` is the product predicate
`t_Z.IsGE X.1 n ∧ t_U.IsGE X.2 n`. -/
@[grind =]
theorem gluedGE_prod_iff (t_Z : TStructure D_Z) (t_U : TStructure D_U) (n : ℤ) (X : D_Z × D_U) :
    (Recollement.prod D_Z D_U).gluedGE t_Z t_U n X ↔ t_Z.IsGE X.1 n ∧ t_U.IsGE X.2 n := by
  rw [gluedGE_iff, prod_jStar, prod_iShriek, CategoryTheory.Prod.snd_obj,
    CategoryTheory.Prod.fst_obj, and_comm]

section ProdGluedHeart

variable [_root_.CategoryTheory.IsTriangulated D_Z] [_root_.CategoryTheory.IsTriangulated D_U]

/-- On `Recollement.prod D_Z D_U`, an object `(A, B)` belongs to the glued heart if and only if
`A ∈ t_Z.heart` and `B ∈ t_U.heart`. -/
@[grind =]
theorem mem_heart_prod_gluedTStructure_iff
    (t_Z : TStructure D_Z) (t_U : TStructure D_U) (X : D_Z × D_U) :
    ((Recollement.prod D_Z D_U).gluedTStructure t_Z t_U).heart X ↔
      t_Z.heart X.1 ∧ t_U.heart X.2 := by
  rw [mem_heart_gluedTStructure_iff, TStructure.mem_heart_iff, TStructure.mem_heart_iff,
    prod_jStar, prod_iStar, prod_iShriek, CategoryTheory.Prod.snd_obj,
    CategoryTheory.Prod.fst_obj]
  tauto

/-- The heart of the glued $t$-structure on `D_Z × D_U` is canonically equivalent to the product
category `t_Z.heart.FullSubcategory × t_U.heart.FullSubcategory`. -/
@[simps]
noncomputable def prodHeartEquiv (t_Z : TStructure D_Z) (t_U : TStructure D_U) :
    ((Recollement.prod D_Z D_U).gluedTStructure t_Z t_U).heart.FullSubcategory ≌
      t_Z.heart.FullSubcategory × t_U.heart.FullSubcategory where
  functor :=
    { obj := fun X ↦
        (⟨X.obj.1, ((mem_heart_prod_gluedTStructure_iff t_Z t_U X.obj).mp X.property).1⟩,
          ⟨X.obj.2, ((mem_heart_prod_gluedTStructure_iff t_Z t_U X.obj).mp X.property).2⟩)
      map := fun f ↦ (ObjectProperty.homMk f.hom.1, ObjectProperty.homMk f.hom.2) }
  inverse :=
    { obj := fun Y ↦
        ⟨(Y.1.obj, Y.2.obj),
          (mem_heart_prod_gluedTStructure_iff t_Z t_U _).mpr ⟨Y.1.property, Y.2.property⟩⟩
      map := fun g ↦ ObjectProperty.homMk (g.1.hom, g.2.hom) }
  unitIso := NatIso.ofComponents
    (fun X ↦ ((Recollement.prod D_Z D_U).gluedTStructure t_Z t_U).heart.isoMk
      (CategoryTheory.prod.etaIso X.obj).symm)
    (fun _ ↦ ObjectProperty.hom_ext _ (Prod.hom_ext
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)))
  counitIso := NatIso.ofComponents
    (fun Y ↦ Iso.prod (t_Z.heart.isoMk (Iso.refl Y.1.obj)) (t_U.heart.isoMk (Iso.refl Y.2.obj)))
    (fun _ ↦ Prod.hom_ext
      (ObjectProperty.hom_ext _ ((Category.comp_id _).trans (Category.id_comp _).symm))
      (ObjectProperty.hom_ext _ ((Category.comp_id _).trans (Category.id_comp _).symm)))
  functor_unitIso_comp := fun _ ↦ Prod.hom_ext
    (ObjectProperty.hom_ext _ (Category.id_comp _))
    (ObjectProperty.hom_ext _ (Category.id_comp _))

end ProdGluedHeart

end ProdRecollement

/-! ### Non-vacuous derived-category witnesses over `ℚ` -/

section RatDerivedWitnesses

private lemma derivedCategory_isZero_of_forall_isZero_homology
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] (X : DerivedCategory C)
    (h : ∀ i : ℤ, IsZero ((DerivedCategory.homologyFunctor C i).obj X)) :
    IsZero X := by
  let K := DerivedCategory.Q.objPreimage X
  let e : DerivedCategory.Q.obj K ≅ X := DerivedCategory.Q.objObjPreimageIso X
  let z : (0 : CochainComplex C ℤ) ⟶ K := 0
  have hq : QuasiIso z := by
    rw [quasiIso_iff]
    intro i
    have hK : IsZero (K.homology i) :=
      (h i).of_iso (((DerivedCategory.homologyFunctorFactors C i).app K).symm ≪≫
        (DerivedCategory.homologyFunctor C i).mapIso e)
    have h0 : IsZero ((0 : CochainComplex C ℤ).homology i) :=
      (HomologicalComplex.homologyFunctor C _ i).map_isZero (isZero_zero _)
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact ⟨⟨0, h0.eq_of_src _ _, hK.eq_of_src _ _⟩⟩
  have : IsIso (DerivedCategory.Q.map z) := inferInstance
  exact (DerivedCategory.Q.map_isZero (isZero_zero _)).of_iso
    (e.symm ≪≫ (asIso (DerivedCategory.Q.map z)).symm)

private lemma derivedCategory_isZero_of_forall_isLE
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] (X : DerivedCategory C)
    (h : ∀ n : ℤ, (DerivedCategory.TStructure.t : TStructure (DerivedCategory C)).IsLE X n) :
    IsZero X :=
  derivedCategory_isZero_of_forall_isZero_homology X fun i ↦
    @DerivedCategory.isZero_of_isLE _ _ _ _ X (i - 1) i (by lia) (h (i - 1))

private lemma derivedCategory_isZero_of_forall_isGE
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] (X : DerivedCategory C)
    (h : ∀ n : ℤ, (DerivedCategory.TStructure.t : TStructure (DerivedCategory C)).IsGE X n) :
    IsZero X :=
  derivedCategory_isZero_of_forall_isZero_homology X fun i ↦
    @DerivedCategory.isZero_of_isGE _ _ _ _ X (i + 1) i (by lia) (h (i + 1))

private lemma singleFunctor_self_not_isZero
    (R₀ : Type*) [Ring R₀] [Nontrivial R₀] [HasDerivedCategory (ModuleCat R₀)] :
    ¬ IsZero ((DerivedCategory.singleFunctor (ModuleCat R₀) 0).obj (ModuleCat.of R₀ R₀)) := by
  intro h
  have h1 : 𝟙 (ModuleCat.of R₀ R₀) = 0 :=
    (DerivedCategory.singleFunctor (ModuleCat R₀) 0).map_injective
      ((CategoryTheory.Functor.map_id _ _).trans
        ((h.eq_of_src _ _).trans (CategoryTheory.Functor.map_zero _ _ _).symm))
  exact one_ne_zero (ConcreteCategory.congr_hom h1 (1 : R₀))

/-- Lower-aisle non-degeneracy of the glued $t$-structure on `D(Mod_ℚ) × D(Mod_ℚ)`. -/
theorem isZero_of_forall_isLE_rat_prod :
    let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    let D := DerivedCategory (ModuleCat.{0} ℚ)
    ∀ K : D × D, (∀ n : ℤ,
      ((Recollement.prod D D).gluedTStructure DerivedCategory.TStructure.t
        DerivedCategory.TStructure.t).IsLE K n) → IsZero K := by
  let : HasDerivedCategory (ModuleCat.{0} ℚ) := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  exact fun K hK ↦ (Recollement.prod _ _).isZero_of_forall_isLE_gluedTStructure
    DerivedCategory.TStructure.t DerivedCategory.TStructure.t
    derivedCategory_isZero_of_forall_isLE derivedCategory_isZero_of_forall_isLE K hK

/-- Upper-aisle non-degeneracy of the glued $t$-structure on `D(Mod_ℚ) × D(Mod_ℚ)`. -/
theorem isZero_of_forall_isGE_rat_prod :
    let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    let D := DerivedCategory (ModuleCat.{0} ℚ)
    ∀ K : D × D, (∀ n : ℤ,
      ((Recollement.prod D D).gluedTStructure DerivedCategory.TStructure.t
        DerivedCategory.TStructure.t).IsGE K n) → IsZero K := by
  let : HasDerivedCategory (ModuleCat.{0} ℚ) := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  exact fun K hK ↦ (Recollement.prod _ _).isZero_of_forall_isGE_gluedTStructure
    DerivedCategory.TStructure.t DerivedCategory.TStructure.t
    derivedCategory_isZero_of_forall_isGE derivedCategory_isZero_of_forall_isGE K hK

/-- Non-vacuity witness: on `DerivedCategory (ModuleCat ℚ) × DerivedCategory (ModuleCat ℚ)`, the
glued heart contains the nonzero open-supported object `(0, ℚ[0])` satisfying `j^* K ≠ 0`. -/
theorem exists_open_supported_rat_prod_heart_witness :
    let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    let D := DerivedCategory (ModuleCat.{0} ℚ)
    let t : TStructure D := DerivedCategory.TStructure.t
    ∃ K : D × D,
      ((Recollement.prod D D).gluedTStructure t t).heart K ∧
      ¬ IsZero K ∧
      ¬ IsZero ((Recollement.prod D D).jStar.obj K) := by
  let : HasDerivedCategory (ModuleCat.{0} ℚ) := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  let D := DerivedCategory (ModuleCat.{0} ℚ)
  let Q0 : D := (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
  refine ⟨(0, Q0), ?_, ?_, singleFunctor_self_not_isZero ℚ⟩
  · rw [mem_heart_prod_gluedTStructure_iff, TStructure.mem_heart_iff, TStructure.mem_heart_iff]
    exact ⟨⟨inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance⟩⟩
  · exact fun hK ↦ singleFunctor_self_not_isZero ℚ ((Recollement.prod D D).jStar.map_isZero hK)

/-- Non-vacuity witness: on `DerivedCategory (ModuleCat ℚ) × DerivedCategory (ModuleCat ℚ)`, the
glued heart contains the nonzero closed-supported object `(ℚ[0], 0)` satisfying `j^* K = 0`. -/
theorem exists_closed_supported_rat_prod_heart_witness :
    let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    let D := DerivedCategory (ModuleCat.{0} ℚ)
    let t : TStructure D := DerivedCategory.TStructure.t
    ∃ K : D × D,
      ((Recollement.prod D D).gluedTStructure t t).heart K ∧
      ¬ IsZero K ∧
      IsZero ((Recollement.prod D D).jStar.obj K) := by
  let : HasDerivedCategory (ModuleCat.{0} ℚ) := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  let D := DerivedCategory (ModuleCat.{0} ℚ)
  let Q0 : D := (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
  refine ⟨(Q0, 0), ?_, ?_, isZero_zero D⟩
  · rw [mem_heart_prod_gluedTStructure_iff, TStructure.mem_heart_iff, TStructure.mem_heart_iff]
    exact ⟨⟨inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance⟩⟩
  · exact fun hK ↦ singleFunctor_self_not_isZero ℚ ((Recollement.prod D D).iStar.map_isZero hK)

end RatDerivedWitnesses

end Recollement

end CategoryTheory.Triangulated
