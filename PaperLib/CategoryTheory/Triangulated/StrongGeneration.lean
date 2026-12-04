module

public import PaperLib.CategoryTheory.Triangulated.Level
public import PaperLib.CategoryTheory.Triangulated.Semiorthogonal
public import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Basic

import TauCeti.Algebra.Category.FGModuleCat.Projective
import TauCeti.Algebra.Category.FGModuleCat.Zero
import TauCeti.Algebra.Homology.DerivedCategory.Perfect

/-!
# Strong Generators, Permanence, and Finite Ordered Semiorthogonal Decompositions

Strong generators in pretriangulated and triangulated categories, permanence of strong generation
under retract-surjective triangulated functors and admissible projections, finite ordered
semiorthogonal decompositions (`ObjectProperty.listExtension`,
`ObjectProperty.IsOrderedSemiorthogonalDecomp`), strong-generation inheritance on every component of
a finite ordered semiorthogonal decomposition, and concrete `[Nontrivial]` derived-category
witnesses:

1. **Strong generators and equivalences**:
   - `Triangulated.IsStrongGenerator` and `Triangulated.HasStrongGenerator`, with characterizations
     via positive thickenings (`Triangulated.isStrongGenerator_iff_exists_pos`), Mathlib's
     `ObjectProperty.IsStrongTriangulatedGenerator`, and uniform bounds on `Triangulated.objLevel`.
   - Isomorphism and shift invariance (`Triangulated.isStrongGenerator_congr_iso`,
     `Triangulated.isStrongGenerator_shift_iff`).
2. **Permanence under triangulated projections and admissible subcategories**:
   - Retract-surjective and essentially surjective triangulated functors
     (`Triangulated.thickening_singleton_map_eq_top`,
     `Triangulated.isStrongGenerator_obj_of_exists_retract`,
     `Triangulated.hasStrongGenerator_of_exists_retract`,
     `Triangulated.hasStrongGenerator_of_essSurj`,
     `Triangulated.hasStrongGenerator_equiv_iff`).
   - Left- and right-admissible subcategories and binary semiorthogonal decompositions
     (`Triangulated.hasStrongGenerator_of_isLeftAdmissible`,
     `Triangulated.hasStrongGenerator_of_isRightAdmissible`,
     `Triangulated.hasStrongGenerator_left_of_isSemiorthogonalDecomposition`,
     `Triangulated.hasStrongGenerator_right_of_isSemiorthogonalDecomposition`).
3. **Finite ordered semiorthogonal decompositions**:
   - Iterated extension products `ObjectProperty.listExtension` and finite ordered semiorthogonal
     decompositions `ObjectProperty.IsOrderedSemiorthogonalDecomp` generalizing
     `ObjectProperty.IsSemiorthogonalDecomposition`.
   - `Triangulated.hasStrongGenerator_of_isOrderedSemiorthogonalDecomp`: every component of a
     finite ordered semiorthogonal decomposition inherits a strong generator from `C`.
4. **Domain-authentic `[Nontrivial]` derived witnesses**:
   - Negative witness `Triangulated.not_isStrongGenerator_single_zmod2_derivedInt` on
     `DerivedCategory (ModuleCat.{0} ℤ)`.
   - Cohomology splitting `Triangulated.exists_iso_biproduct_single_fgRat`, positive witness
     `Triangulated.hasStrongGenerator_boundedDerivedFGModuleCatRat`, and negative witness
     `Triangulated.not_isStrongGenerator_zero_boundedDerivedFGModuleCatRat` on
     `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`.

## Main declarations

* `Triangulated.IsStrongGenerator`, `Triangulated.HasStrongGenerator`,
  `Triangulated.isStrongGenerator_iff_exists_pos`,
  `Triangulated.isStrongGenerator_iff_isStrongTriangulatedGenerator_singleton`,
  `Triangulated.isStrongGenerator_iff_exists_objLevel_le`.
* `Triangulated.thickening_singleton_map_eq_top`,
  `Triangulated.isStrongGenerator_obj_of_exists_retract`,
  `Triangulated.hasStrongGenerator_of_exists_retract`,
  `Triangulated.isStrongGenerator_obj_of_essSurj`,
  `Triangulated.hasStrongGenerator_of_essSurj`,
  `Triangulated.isStrongGenerator_obj_of_adjunction_right`,
  `Triangulated.hasStrongGenerator_of_adjunction_right`,
  `Triangulated.isStrongGenerator_obj_of_adjunction_left`,
  `Triangulated.hasStrongGenerator_of_adjunction_left`,
  `Triangulated.isStrongGenerator_equiv_iff`, `Triangulated.hasStrongGenerator_equiv_iff`.
* `Triangulated.isStrongGenerator_leftAdjoint_obj`,
  `Triangulated.hasStrongGenerator_of_isLeftAdmissible`,
  `Triangulated.isStrongGenerator_rightAdjoint_obj`,
  `Triangulated.hasStrongGenerator_of_isRightAdmissible`,
  `Triangulated.hasStrongGenerator_left_of_isSemiorthogonalDecomposition`,
  `Triangulated.hasStrongGenerator_right_of_isSemiorthogonalDecomposition`.
* `ObjectProperty.listExtension`, `ObjectProperty.IsOrderedSemiorthogonalDecomp`,
  `ObjectProperty.isOrderedSemiorthogonalDecomp_pair_iff`,
  `ObjectProperty.listExtension_le_of_isTriangulatedClosed₂`,
  `Triangulated.hasStrongGenerator_of_isOrderedSemiorthogonalDecomp`.
* `Triangulated.not_isStrongGenerator_single_zmod2_derivedInt`, `Triangulated.bRatLine`,
  `Triangulated.not_isZero_bRatLine`, `Triangulated.exists_iso_biproduct_single_fgRat`,
  `Triangulated.isStrongGenerator_boundedDerivedRatLine`,
  `Triangulated.hasStrongGenerator_boundedDerivedFGModuleCatRat`,
  `Triangulated.not_isStrongGenerator_zero_boundedDerivedFGModuleCatRat`.
-/

@[expose] public section

universe w v v' u u'

namespace CategoryTheory

open Category Limits Preadditive Pretriangulated ZeroObject

namespace Triangulated

section StrongGenerator

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- An object `G : C` is a **strong generator** if `(ObjectProperty.singleton G).thickening n = ⊤`
for some `n : ℕ`. -/
def IsStrongGenerator (G : C) : Prop := ∃ n : ℕ, (ObjectProperty.singleton G).thickening n = ⊤

/-- Definitional unfolding of `Triangulated.IsStrongGenerator`. -/
theorem isStrongGenerator_def (G : C) :
    IsStrongGenerator G = ∃ n : ℕ, (ObjectProperty.singleton G).thickening n = ⊤ := rfl

/-- Unfolding characterization of `Triangulated.IsStrongGenerator`. -/
@[simp, grind =] theorem isStrongGenerator_iff (G : C) :
    IsStrongGenerator G ↔ ∃ n : ℕ, (ObjectProperty.singleton G).thickening n = ⊤ := Iff.rfl

/-- `G` is a strong generator iff some positive thickening `(singleton G).thickening n` is `⊤`. -/
theorem isStrongGenerator_iff_exists_pos (G : C) :
    IsStrongGenerator G ↔ ∃ n : ℕ, 0 < n ∧ (ObjectProperty.singleton G).thickening n = ⊤ := by
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n + 1, Nat.succ_pos n, eq_top_iff.mpr ?_⟩, fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩⟩
  rw [← hn]; exact (ObjectProperty.singleton G).monotone'_thickening (Nat.le_succ n)

/-- Bridge to Mathlib's `ObjectProperty.IsStrongTriangulatedGenerator`. -/
theorem isStrongGenerator_iff_isStrongTriangulatedGenerator_singleton (G : C) :
    IsStrongGenerator G ↔ (ObjectProperty.singleton G).IsStrongTriangulatedGenerator := by
  rw [isStrongGenerator_iff_exists_pos, ObjectProperty.isStrongTriangulatedGenerator_iff]
  refine ⟨fun ⟨n, hn, htop⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [ObjectProperty.thickening_succ] at htop; exact ⟨k, htop⟩
  · exact ⟨k + 1, Nat.succ_pos k, by rw [ObjectProperty.thickening_succ]; exact hk⟩

/-- Characterization of strong generation in terms of a uniform finite bound on `objLevel`. -/
theorem isStrongGenerator_iff_exists_objLevel_le (G : C) :
    IsStrongGenerator G ↔ ∃ n : ℕ, ∀ E : C, objLevel G E ≤ n := by
  refine exists_congr fun n ↦ ?_; rw [eq_top_iff]
  exact ⟨fun h E ↦ (objLevel_le_coe_iff G E n).mpr (h E trivial),
    fun h E _ ↦ (objLevel_le_coe_iff G E n).mp (h E)⟩

/-- Every strong generator is a classical triangulated generator. -/
theorem isClassicalTriangulatedGenerator_of_isStrongGenerator {G : C} (h : IsStrongGenerator G) :
    (ObjectProperty.singleton G).IsClassicalTriangulatedGenerator :=
  ((isStrongGenerator_iff_isStrongTriangulatedGenerator_singleton G).mp
    h).isClassicalTriangulatedGenerator

/-- Strong generation is invariant under object isomorphisms. -/
theorem isStrongGenerator_of_iso {G₁ G₂ : C} (e : G₁ ≅ G₂) (h : IsStrongGenerator G₁) :
    IsStrongGenerator G₂ := by
  rw [isStrongGenerator_iff_exists_objLevel_le] at h ⊢
  obtain ⟨n, hn⟩ := h; exact ⟨n, fun E ↦ (objLevel_iso_left e E) ▸ hn E⟩

/-- Congruence of `IsStrongGenerator` along an isomorphism. -/
theorem isStrongGenerator_congr_iso {G₁ G₂ : C} (e : G₁ ≅ G₂) :
    IsStrongGenerator G₁ ↔ IsStrongGenerator G₂ :=
  ⟨isStrongGenerator_of_iso e, isStrongGenerator_of_iso e.symm⟩

/-- Strong generation is invariant under `ℤ`-shifts. -/
@[grind =] theorem isStrongGenerator_shift_iff (G : C) (a : ℤ) :
    IsStrongGenerator (G⟦a⟧) ↔ IsStrongGenerator G := by
  simp only [isStrongGenerator_iff_exists_objLevel_le, objLevel_shift_left]

variable (C) in
/-- A pretriangulated category `C` **has a strong generator** if some `G : C` is strong. -/
def HasStrongGenerator : Prop := ∃ G : C, IsStrongGenerator G

/-- Definitional unfolding of `Triangulated.HasStrongGenerator`. -/
theorem hasStrongGenerator_def : HasStrongGenerator C = ∃ G : C, IsStrongGenerator G := rfl

/-- Unfolding characterization of `Triangulated.HasStrongGenerator`. -/
@[simp, grind =] theorem hasStrongGenerator_iff :
    HasStrongGenerator C ↔ ∃ G : C, IsStrongGenerator G := Iff.rfl

end StrongGenerator

private lemma map_singleton_le_isoClosure {C : Type u} [Category.{v} C] {D : Type u'}
    [Category.{v'} D] (F : C ⥤ D) (G : C) :
    (ObjectProperty.singleton G).map F ≤ (ObjectProperty.singleton (F.obj G)).isoClosure := by
  rintro Y ⟨X, hX, ⟨e⟩⟩
  obtain rfl := (ObjectProperty.singleton_iff G X).mp hX
  exact ⟨F.obj G, (ObjectProperty.singleton_iff _ _).mpr rfl, ⟨e.symm⟩⟩

section Permanence

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type u'} [Category.{v'} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- **Thickening transport along retract-surjective triangulated functors**. -/
theorem thickening_singleton_map_eq_top (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (hRetr : ∀ Y : D, ∃ X : C, Nonempty (Retract Y (F.obj X)))
    {G : C} {n : ℕ} (hG : (ObjectProperty.singleton G).thickening n = ⊤) :
    (ObjectProperty.singleton (F.obj G)).thickening n = ⊤ := by
  rw [eq_top_iff]; intro Y _
  obtain ⟨X, ⟨r⟩⟩ := hRetr Y
  have hX : (ObjectProperty.singleton G).thickening n X := by rw [hG]; trivial
  have hFX := ObjectProperty.prop_thickening_map_obj F hX
  have hle := ObjectProperty.monotone_thickening (map_singleton_le_isoClosure F G) n
  rw [ObjectProperty.thickening_isoClosure] at hle
  exact ((ObjectProperty.singleton (F.obj G)).thickening n).prop_of_retract r (hle (F.obj X) hFX)

/-- **Strong-generator permanence under retract-surjective triangulated functors**. -/
theorem isStrongGenerator_obj_of_exists_retract (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (hRetr : ∀ Y : D, ∃ X : C, Nonempty (Retract Y (F.obj X)))
    {G : C} (hG : IsStrongGenerator G) : IsStrongGenerator (F.obj G) :=
  let ⟨n, hn⟩ := hG; ⟨n, thickening_singleton_map_eq_top F hRetr hn⟩

/-- **Regularity permanence under retract-surjective triangulated functors**. -/
theorem hasStrongGenerator_of_exists_retract (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (hRetr : ∀ Y : D, ∃ X : C, Nonempty (Retract Y (F.obj X)))
    (hC : HasStrongGenerator C) : HasStrongGenerator D :=
  let ⟨G, hG⟩ := hC; ⟨F.obj G, isStrongGenerator_obj_of_exists_retract F hRetr hG⟩

/-- **Strong-generator permanence under essentially surjective triangulated functors**. -/
theorem isStrongGenerator_obj_of_essSurj (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    [F.EssSurj] {G : C} (hG : IsStrongGenerator G) : IsStrongGenerator (F.obj G) :=
  isStrongGenerator_obj_of_exists_retract F
    (fun Y ↦ ⟨F.objPreimage Y, ⟨(F.objObjPreimageIso Y).symm.retract⟩⟩) hG

/-- **Regularity permanence under essentially surjective triangulated functors**. -/
theorem hasStrongGenerator_of_essSurj (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    [F.EssSurj] (hC : HasStrongGenerator C) : HasStrongGenerator D :=
  let ⟨G, hG⟩ := hC; ⟨F.obj G, isStrongGenerator_obj_of_essSurj F hG⟩

/-- **Strong-generator permanence along a left adjoint with fully faithful right adjoint**. -/
theorem isStrongGenerator_obj_of_adjunction_right {F : C ⥤ D} {R : D ⥤ C} (adj : F ⊣ R)
    [F.CommShift ℤ] [F.IsTriangulated] [R.Full] [R.Faithful] {G : C}
    (hG : IsStrongGenerator G) : IsStrongGenerator (F.obj G) :=
  isStrongGenerator_obj_of_exists_retract F
    (fun Y ↦ ⟨R.obj Y, ⟨(asIso (adj.counit.app Y)).symm.retract⟩⟩) hG

/-- **Regularity permanence along a left adjoint with fully faithful right adjoint**. -/
theorem hasStrongGenerator_of_adjunction_right {F : C ⥤ D} {R : D ⥤ C} (adj : F ⊣ R)
    [F.CommShift ℤ] [F.IsTriangulated] [R.Full] [R.Faithful] (hC : HasStrongGenerator C) :
    HasStrongGenerator D :=
  let ⟨G, hG⟩ := hC; ⟨F.obj G, isStrongGenerator_obj_of_adjunction_right adj hG⟩

/-- **Strong-generator permanence along a right adjoint with fully faithful left adjoint**. -/
theorem isStrongGenerator_obj_of_adjunction_left {L : D ⥤ C} {F : C ⥤ D} (adj : L ⊣ F)
    [F.CommShift ℤ] [F.IsTriangulated] [L.Full] [L.Faithful] {G : C}
    (hG : IsStrongGenerator G) : IsStrongGenerator (F.obj G) :=
  isStrongGenerator_obj_of_exists_retract F
    (fun Y ↦ ⟨L.obj Y, ⟨(asIso (adj.unit.app Y)).retract⟩⟩) hG

/-- **Regularity permanence along a right adjoint with fully faithful left adjoint**. -/
theorem hasStrongGenerator_of_adjunction_left {L : D ⥤ C} {F : C ⥤ D} (adj : L ⊣ F)
    [F.CommShift ℤ] [F.IsTriangulated] [L.Full] [L.Faithful] (hC : HasStrongGenerator C) :
    HasStrongGenerator D :=
  let ⟨G, hG⟩ := hC; ⟨F.obj G, isStrongGenerator_obj_of_adjunction_left adj hG⟩

/-- **Equivalence invariance of `IsStrongGenerator`**. -/
theorem isStrongGenerator_equiv_iff (e : C ≌ D) [e.functor.CommShift ℤ] [e.functor.IsTriangulated]
    (G : C) : IsStrongGenerator (e.functor.obj G) ↔ IsStrongGenerator G := by
  let _ := e.commShiftInverse ℤ; have _ := e.commShift_of_functor ℤ
  have _ := e.toAdjunction.isTriangulated_rightAdjoint
  exact ⟨fun h ↦ (isStrongGenerator_congr_iso (e.unitIso.app G)).mpr
      (isStrongGenerator_obj_of_essSurj e.inverse h),
    isStrongGenerator_obj_of_essSurj e.functor⟩

/-- **Equivalence invariance of `HasStrongGenerator`**. -/
theorem hasStrongGenerator_equiv_iff (e : C ≌ D) [e.functor.CommShift ℤ]
    [e.functor.IsTriangulated] : HasStrongGenerator C ↔ HasStrongGenerator D := by
  let _ := e.commShiftInverse ℤ; have _ := e.commShift_of_functor ℤ
  have _ := e.toAdjunction.isTriangulated_rightAdjoint
  exact ⟨hasStrongGenerator_of_essSurj e.functor, hasStrongGenerator_of_essSurj e.inverse⟩

end Permanence

section AdmissiblePermanence

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- For left-admissible triangulated `P ⊆ C`, `P.ι.leftAdjoint` preserves strong generators. -/
theorem isStrongGenerator_leftAdjoint_obj (P : ObjectProperty C) [P.IsTriangulated]
    [P.IsLeftAdmissible] {G : C} (hG : IsStrongGenerator G) :
    IsStrongGenerator (P.ι.leftAdjoint.obj G) :=
  isStrongGenerator_obj_of_adjunction_right (Adjunction.ofIsRightAdjoint P.ι) hG

/-- Every left-admissible triangulated subcategory inherits strong generation from `C`. -/
theorem hasStrongGenerator_of_isLeftAdmissible (P : ObjectProperty C) [P.IsTriangulated]
    [P.IsLeftAdmissible] (hC : HasStrongGenerator C) : HasStrongGenerator P.FullSubcategory :=
  hasStrongGenerator_of_adjunction_right (Adjunction.ofIsRightAdjoint P.ι) hC

/-- For right-admissible triangulated `P ⊆ C`, `P.ι.rightAdjoint` preserves strong generators. -/
theorem isStrongGenerator_rightAdjoint_obj (P : ObjectProperty C) [P.IsTriangulated]
    [P.IsRightAdmissible] {G : C} (hG : IsStrongGenerator G) :
    IsStrongGenerator (P.ι.rightAdjoint.obj G) :=
  isStrongGenerator_obj_of_adjunction_left (Adjunction.ofIsLeftAdjoint P.ι) hG

/-- Every right-admissible triangulated subcategory inherits strong generation from `C`. -/
theorem hasStrongGenerator_of_isRightAdmissible (P : ObjectProperty C) [P.IsTriangulated]
    [P.IsRightAdmissible] (hC : HasStrongGenerator C) : HasStrongGenerator P.FullSubcategory :=
  hasStrongGenerator_of_adjunction_left (Adjunction.ofIsLeftAdjoint P.ι) hC

/-- In a semiorthogonal decomposition `C = ⟨A, B⟩`, `sodLeftProj A B` preserves strong generators.
-/
theorem isStrongGenerator_sodLeftProj_obj (A B : ObjectProperty C) [A.IsTriangulated]
    [B.IsTriangulated] [ObjectProperty.IsSemiorthogonalDecomposition A B] {G : C}
    (hG : IsStrongGenerator G) : IsStrongGenerator ((ObjectProperty.sodLeftProj A B).obj G) :=
  isStrongGenerator_obj_of_adjunction_right (ObjectProperty.sodLeftAdjunction A B) hG

/-- In a semiorthogonal decomposition `C = ⟨A, B⟩`, `sodRightProj A B` preserves strong generators.
-/
theorem isStrongGenerator_sodRightProj_obj (A B : ObjectProperty C) [A.IsTriangulated]
    [B.IsTriangulated] [ObjectProperty.IsSemiorthogonalDecomposition A B] {G : C}
    (hG : IsStrongGenerator G) : IsStrongGenerator ((ObjectProperty.sodRightProj A B).obj G) :=
  isStrongGenerator_obj_of_adjunction_left (ObjectProperty.sodRightAdjunction A B) hG

/-- The left factor of a semiorthogonal decomposition inherits strong generation from `C`. -/
theorem hasStrongGenerator_left_of_isSemiorthogonalDecomposition (A B : ObjectProperty C)
    [A.IsTriangulated] [B.IsTriangulated] [ObjectProperty.IsSemiorthogonalDecomposition A B]
    (hC : HasStrongGenerator C) : HasStrongGenerator A.FullSubcategory :=
  hasStrongGenerator_of_adjunction_right (ObjectProperty.sodLeftAdjunction A B) hC

/-- The right factor of a semiorthogonal decomposition inherits strong generation from `C`. -/
theorem hasStrongGenerator_right_of_isSemiorthogonalDecomposition (A B : ObjectProperty C)
    [A.IsTriangulated] [B.IsTriangulated] [ObjectProperty.IsSemiorthogonalDecomposition A B]
    (hC : HasStrongGenerator C) : HasStrongGenerator B.FullSubcategory :=
  hasStrongGenerator_of_adjunction_left (ObjectProperty.sodRightAdjunction A B) hC

end AdmissiblePermanence

end Triangulated

namespace ObjectProperty

section OrderedSemiorthogonalDecomp

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Iterated extension product $\mathcal{A}_k \star \cdots \star \mathcal{A}_1$ for a finite
list of subcategories `[A₁, …, Aₖ]`. -/
def listExtension : List (ObjectProperty C) → ObjectProperty C
  | [] => ⊥
  | [A] => A
  | A :: B :: l => (listExtension (B :: l)).extensionProduct A

/-- Empty list extension is `⊥`. -/
@[simp, grind =]
theorem listExtension_nil : listExtension ([] : List (ObjectProperty C)) = ⊥ := rfl

/-- Singleton list extension is the subcategory itself. -/
@[simp, grind =]
theorem listExtension_singleton (A : ObjectProperty C) : listExtension [A] = A := rfl

/-- Inductive unfolding of `ObjectProperty.listExtension` on lists of length at least `2`. -/
@[simp, grind =]
theorem listExtension_cons_cons (A B : ObjectProperty C) (l : List (ObjectProperty C)) :
    listExtension (A :: B :: l) = (listExtension (B :: l)).extensionProduct A := rfl

/-- Finite **ordered semiorthogonal decomposition** $\mathcal{C} = \langle \mathcal{A}_1, \dots,
\mathcal{A}_n \rangle$. -/
def IsOrderedSemiorthogonalDecomp (comps : List (ObjectProperty C)) : Prop :=
  comps.Pairwise IsSemiorthogonalPair ∧ listExtension comps = ⊤

/-- Definitional unfolding of `ObjectProperty.IsOrderedSemiorthogonalDecomp`. -/
theorem isOrderedSemiorthogonalDecomp_def (comps : List (ObjectProperty C)) :
    IsOrderedSemiorthogonalDecomp comps =
      (comps.Pairwise IsSemiorthogonalPair ∧ listExtension comps = ⊤) := rfl

/-- Characterization of `ObjectProperty.IsOrderedSemiorthogonalDecomp`. -/
@[simp, grind =]
theorem isOrderedSemiorthogonalDecomp_iff (comps : List (ObjectProperty C)) :
    IsOrderedSemiorthogonalDecomp comps ↔
      comps.Pairwise IsSemiorthogonalPair ∧ listExtension comps = ⊤ := Iff.rfl

/-- Two-term specialization to `ObjectProperty.IsSemiorthogonalDecomposition`. -/
theorem isOrderedSemiorthogonalDecomp_pair_iff (A B : ObjectProperty C) :
    IsOrderedSemiorthogonalDecomp [A, B] ↔ IsSemiorthogonalDecomposition A B := by
  rw [isOrderedSemiorthogonalDecomp_iff, List.pairwise_pair,
    isSemiorthogonalDecomposition_iff_extensionProduct_eq_top]; simp

/-- If every component of `l` lies in a `IsTriangulatedClosed₂` and isomorphism-closed
subcategory `E`, then `listExtension l ≤ E`. -/
theorem listExtension_le_of_isTriangulatedClosed₂ {E : ObjectProperty C}
    [E.IsTriangulatedClosed₂] [E.IsClosedUnderIsomorphisms] :
    ∀ l : List (ObjectProperty C), (∀ P ∈ l, P ≤ E) → listExtension l ≤ E
  | [], _ => bot_le
  | [A], h => h A List.mem_cons_self
  | A :: B :: l, h =>
    extensionProduct_le_of_isTriangulatedClosed₂
      (listExtension_le_of_isTriangulatedClosed₂ (B :: l)
        fun P hP ↦ h P (List.mem_cons_of_mem A hP))
      (h A List.mem_cons_self)

private lemma isClosedUnderIsomorphisms_extensionProduct (P Q : ObjectProperty C) :
    (P.extensionProduct Q).IsClosedUnderIsomorphisms :=
  ⟨fun {_ _} e ⟨Y, Z, f, g, h, hT, hP, hQ⟩ ↦
    ⟨Y, Z, f ≫ e.hom, e.inv ≫ g, h, isomorphic_distinguished _ hT _
      (Triangle.isoMk (Triangle.mk (f ≫ e.hom) (e.inv ≫ g) h) (Triangle.mk f g h)
        (Iso.refl _) e.symm (Iso.refl _)), hP, hQ⟩⟩

private lemma isClosedUnderIsomorphisms_listExtension :
    ∀ (l : List (ObjectProperty C)), (∀ P ∈ l, P.IsClosedUnderIsomorphisms) →
      (listExtension l).IsClosedUnderIsomorphisms
  | [], _ => ⟨fun _ h ↦ False.elim h⟩
  | [A], h => h A List.mem_cons_self
  | _ :: _ :: _, _ => isClosedUnderIsomorphisms_extensionProduct _ _

private lemma listExtension_inverseImage_le [IsTriangulated C] (L : ObjectProperty C)
    [L.IsTriangulated] [L.IsClosedUnderIsomorphisms] :
    ∀ (l : List (ObjectProperty C)), (∀ P ∈ l, P ≤ L) →
      (listExtension l).inverseImage L.ι ≤ listExtension (l.map (·.inverseImage L.ι))
  | [], _ => bot_le
  | [_], _ => le_rfl
  | P :: Q :: rest, hle => by
    intro X ⟨Y, Z, f, g, h, hT, hExt, hP⟩
    have hLext : listExtension (Q :: rest) ≤ L := listExtension_le_of_isTriangulatedClosed₂
      (Q :: rest) fun R hR ↦ hle R (List.mem_cons_of_mem P hR)
    let Y' : L.FullSubcategory := ⟨Y, hLext Y hExt⟩
    let Z' : L.FullSubcategory := ⟨Z, hle P List.mem_cons_self Z hP⟩
    let f' : Y' ⟶ X := L.fullyFaithfulι.preimage f
    let g' : X ⟶ Z' := L.fullyFaithfulι.preimage g
    let h' : Z' ⟶ Y'⟦(1 : ℤ)⟧ :=
      L.fullyFaithfulι.preimage (h ≫ (L.ι.commShiftIso (1 : ℤ)).inv.app Y')
    have hT' : L.ι.mapTriangle.obj (Triangle.mk f' g' h') ∈ distTriang C :=
      isomorphic_distinguished _ hT _ <|
        Triangle.isoMk (L.ι.mapTriangle.obj (Triangle.mk f' g' h')) (Triangle.mk f g h)
          (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [f']) (by simp [g'])
          (by dsimp [h']; simp only [Functor.map_id, Category.assoc,
            Iso.inv_hom_id_app, Category.comp_id, Category.id_comp]; exact Category.comp_id h)
    exact ⟨Y', Z', f', g', h', hT', listExtension_inverseImage_le L (Q :: rest)
      (fun R hR ↦ hle R (List.mem_cons_of_mem P hR)) Y' hExt, hP⟩

end OrderedSemiorthogonalDecomp

end ObjectProperty

namespace Triangulated

private theorem hasStrongGenerator_of_isOrderedSemiorthogonalDecompAux :
    ∀ (n : ℕ) {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
      [∀ k : ℤ, (shiftFunctor C k).Additive] [Pretriangulated C] [IsTriangulated C]
      (comps : List (ObjectProperty C)), comps.length = n → HasStrongGenerator C →
      ∀ (hIso : ∀ P ∈ comps, P.IsClosedUnderIsomorphisms ∧ P.IsTriangulated),
      ObjectProperty.IsOrderedSemiorthogonalDecomp comps → ∀ (m : Fin comps.length),
      let _ : (comps[m]).IsTriangulated := (hIso _ (List.getElem_mem m.isLt)).2
      HasStrongGenerator (comps[m]).FullSubcategory
  | 0, _, _, _, _, _, _, _, _, _, hlen, _, _, _, m =>
    Fin.elim0 (⟨m.1, hlen ▸ m.isLt⟩ : Fin 0)
  | n + 1, C, _, _, _, _, _, _, _, comps, hlen, hC, hIso, hSOD, m => by
    rcases comps with _ | ⟨A, _ | ⟨B, l⟩⟩
    · simp at hlen
    · rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨m', _⟩
      · have _ : A.IsTriangulated := (hIso A List.mem_cons_self).2
        have htop : A = ⊤ := hSOD.2
        let F : C ⥤ A.FullSubcategory := ObjectProperty.lift A (𝟭 C) (fun X ↦ by rw [htop]; trivial)
        change HasStrongGenerator A.FullSubcategory
        exact hasStrongGenerator_of_exists_retract F
          (fun Y ↦ ⟨Y.obj, ⟨{ i := ⟨𝟙 Y.obj⟩, r := ⟨𝟙 Y.obj⟩, retract := by ext; simp }⟩⟩) hC
      · exact Fin.elim0 m'
    · have _ := (hIso A List.mem_cons_self).1; have _ := (hIso A List.mem_cons_self).2
      have hRle : ObjectProperty.listExtension (B :: l) ≤ A.leftOrthogonal :=
        ObjectProperty.listExtension_le_of_isTriangulatedClosed₂ (B :: l) fun P hP ↦
          (ObjectProperty.isSemiorthogonalPair_iff_le_leftOrthogonal A P).mp
            ((List.pairwise_cons.mp hSOD.1).1 P hP)
      have hTopOrth : A.leftOrthogonal.extensionProduct A = ⊤ := eq_top_iff.mpr <|
        (hSOD.2.symm ▸ ObjectProperty.monotone_extensionProduct_left A hRle)
      have _ : ObjectProperty.IsSemiorthogonalDecomposition A A.leftOrthogonal :=
        (ObjectProperty.isSemiorthogonalDecomposition_iff_extensionProduct_eq_top A _).mpr
          ⟨inferInstance, hTopOrth⟩
      rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨m', rfl⟩
      · exact hasStrongGenerator_left_of_isSemiorthogonalDecomposition A A.leftOrthogonal hC
      · have hLgen : HasStrongGenerator A.leftOrthogonal.FullSubcategory :=
          hasStrongGenerator_right_of_isSemiorthogonalDecomposition A A.leftOrthogonal hC
        let L := A.leftOrthogonal; let comps' := (B :: l).map (·.inverseImage L.ι)
        have hIso' : ∀ Q ∈ comps', Q.IsClosedUnderIsomorphisms ∧ Q.IsTriangulated := fun Q hQ ↦ by
          obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hQ
          have hPi := hIso P (List.mem_cons_of_mem A hP); let _ := hPi.1; let _ := hPi.2
          exact ⟨inferInstance, inferInstance⟩
        have hPair' : comps'.Pairwise ObjectProperty.IsSemiorthogonalPair := by
          rw [List.pairwise_map]
          exact (List.pairwise_cons.mp hSOD.1).2.imp fun {P₁ P₂} hP ↦
            ⟨fun _ _ hY hX _ ↦
              L.ι.map_injective (by rw [Functor.map_zero]; exact hP.eq_zero hY hX _)⟩
        have hTop' : ObjectProperty.listExtension comps' = ⊤ := by
          rw [eq_top_iff]; intro X _
          have hExt : (ObjectProperty.listExtension (B :: l)).extensionProduct A X.obj := by
            have := hSOD.2
            rw [ObjectProperty.listExtension_cons_cons, eq_top_iff] at this
            exact this _ trivial
          rcases hExt with ⟨BX, AX, u, v, w, hT, hRBX, hAAX⟩
          have hLAX : L AX :=
            L.ext_of_isTriangulatedClosed₃ (Triangle.mk u v w) hT (hRle BX hRBX) X.property
          have hiso : IsIso u := (Triangle.isZero₃_iff_isIso₁ _ hT).mp
            (ObjectProperty.isZero_of_mem_inf_of_isSemiorthogonalPair hAAX hLAX)
          have _ := ObjectProperty.isClosedUnderIsomorphisms_listExtension (B :: l)
            fun P hP ↦ (hIso P (List.mem_cons_of_mem A hP)).1
          have hRX : ObjectProperty.listExtension (B :: l) X.obj :=
            ObjectProperty.prop_of_iso (ObjectProperty.listExtension (B :: l)) (asIso u) hRBX
          exact ObjectProperty.listExtension_inverseImage_le L (B :: l)
            (fun P hP ↦ (ObjectProperty.isSemiorthogonalPair_iff_le_leftOrthogonal A P).mp
              ((List.pairwise_cons.mp hSOD.1).1 P hP)) X hRX
        have hlen' : comps'.length = n := by simp [comps']; simpa using hlen
        let idx : Fin comps'.length := ⟨m'.1, by simpa [comps'] using m'.isLt⟩
        have hSub := hasStrongGenerator_of_isOrderedSemiorthogonalDecompAux n comps' hlen' hLgen
          hIso' ⟨hPair', hTop'⟩ idx
        let P := (B :: l)[m']
        have hPi := hIso P (List.mem_cons_of_mem A (List.getElem_mem m'.isLt))
        have hPle : P ≤ L := (ObjectProperty.isSemiorthogonalPair_iff_le_leftOrthogonal A P).mp
          ((List.pairwise_cons.mp hSOD.1).1 P (List.getElem_mem m'.isLt))
        let _ := hPi.1; let _ := hPi.2; let Q' := P.inverseImage L.ι
        let _ : L.IsTriangulated := inferInstance
        let _ : Q'.IsClosedUnderIsomorphisms := inferInstance
        let _ : Q'.IsTriangulated := inferInstance
        let F : Q'.FullSubcategory ⥤ P.FullSubcategory :=
          ObjectProperty.lift P (Q'.ι ⋙ L.ι) (fun X ↦ X.property)
        let _ : F.CommShift ℤ := ObjectProperty.commShiftLift P (Q'.ι ⋙ L.ι) (fun X ↦ X.property)
        let _ : F.IsTriangulated :=
          ObjectProperty.isTriangulated_lift P (Q'.ι ⋙ L.ι) (fun X ↦ X.property)
        have hEq : comps'[idx] = Q' := by
          dsimp only [comps', Q', P, idx]; exact List.getElem_map _
        have hSub' : HasStrongGenerator Q'.FullSubcategory := by
          let _ : comps'[idx].IsTriangulated := (hIso' _ (List.getElem_mem idx.isLt)).2
          have htr : ∀ {R₁ R₂ : ObjectProperty L.FullSubcategory}
              [R₁.IsTriangulated] [R₂.IsTriangulated], R₁ = R₂ →
              HasStrongGenerator R₁.FullSubcategory → HasStrongGenerator R₂.FullSubcategory := by
            rintro R _ _ _ rfl h; exact h
          exact htr hEq hSub
        change HasStrongGenerator P.FullSubcategory
        exact hasStrongGenerator_of_exists_retract F
          (fun Y ↦ ⟨⟨⟨Y.obj, hPle Y.obj Y.property⟩, Y.property⟩,
            ⟨{ i := ⟨𝟙 Y.obj⟩, r := ⟨𝟙 Y.obj⟩, retract := by ext; simp }⟩⟩) hSub'

/-- Every component of a finite ordered semiorthogonal decomposition inherits strong generation from
`C`. -/
theorem hasStrongGenerator_of_isOrderedSemiorthogonalDecomp {C : Type u} [Category.{v} C]
    [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ k : ℤ, (shiftFunctor C k).Additive]
    [Pretriangulated C] [IsTriangulated C] (comps : List (ObjectProperty C))
    (hC : HasStrongGenerator C) (hIso : ∀ P ∈ comps, P.IsClosedUnderIsomorphisms ∧ P.IsTriangulated)
    (hSOD : ObjectProperty.IsOrderedSemiorthogonalDecomp comps) (m : Fin comps.length) :
    let _ : (comps[m]).IsTriangulated := (hIso _ (List.getElem_mem m.isLt)).2
    HasStrongGenerator (comps[m]).FullSubcategory :=
  hasStrongGenerator_of_isOrderedSemiorthogonalDecompAux comps.length comps rfl hC hIso hSOD m

section ConcreteWitnesses

private noncomputable def mapFiniteBiproductIso {C : Type u} [Category.{v} C] [Preadditive C]
    {D : Type u'} [Category.{v'} D] [Preadditive D] (F : C ⥤ D) [F.Additive] {J : Type} [Fintype J]
    (f : J → C) [HasBiproduct f] [HasBiproduct fun j ↦ F.obj (f j)] :
    F.obj (⨁ f) ≅ ⨁ fun j ↦ F.obj (f j) where
  hom := biproduct.lift fun j ↦ F.map (biproduct.π f j)
  inv := biproduct.desc fun j ↦ F.map (biproduct.ι f j)
  hom_inv_id := by
    rw [biproduct.lift_desc]
    simp only [← F.map_comp]
    rw [← F.map_sum, biproduct.total, F.map_id]
  inv_hom_id := by
    classical
    refine biproduct.hom_ext' _ _ fun k ↦ biproduct.hom_ext _ _ fun j ↦ ?_
    simp only [assoc, biproduct.ι_desc_assoc, biproduct.lift_π, ← F.map_comp, biproduct.ι_π]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]

/-- **Negative `[Nontrivial]` witness for `IsStrongGenerator`**: in
`DerivedCategory (ModuleCat.{0} ℤ)`, `(ZMod 2)[0]` is not a strong generator. -/
theorem not_isStrongGenerator_single_zmod2_derivedInt
    [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)] :
    ¬ IsStrongGenerator
      ((DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ (ZMod 2))) := by
  rw [isStrongGenerator_iff_exists_objLevel_le]; rintro ⟨n, hn⟩
  have hle := hn ((DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ (ZMod 3)))
  rw [objLevel_single_zmod2_zmod3] at hle
  exact ENat.natCast_ne_top n (top_unique hle)

section BoundedDerivedRatWitnesses

variable [HasDerivedCategory.{w} (FGModuleCat.{0} ℚ)]

/-- Canonical generator `ℚ[0]` in `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`. -/
noncomputable abbrev bRatLine : DerivedCategory.Bounded (FGModuleCat.{0} ℚ) :=
  (TauCeti.DerivedCategory.Bounded.singleFunctor (FGModuleCat.{0} ℚ) 0).obj (FGModuleCat.of ℚ ℚ)

/-- `ℚ[0]` is a nonzero object of `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`. -/
lemma not_isZero_bRatLine : ¬ IsZero (bRatLine.{w}) := fun hZ ↦
  not_subsingleton ℚ <| FGModuleCat.isZero_iff_subsingleton.mp <|
    IsZero.of_full_of_faithful_of_isZero (DerivedCategory.singleFunctor (FGModuleCat.{0} ℚ) 0) _
      (DerivedCategory.Bounded.ι.map_isZero hZ)

private lemma fgRat_single_mem_thickening_one (n : ℤ) (V : FGModuleCat.{0} ℚ) :
    (ObjectProperty.singleton (bRatLine.{w})).thickening 1
      ((TauCeti.DerivedCategory.Bounded.singleFunctor (FGModuleCat.{0} ℚ) n).obj V) := by
  let P := (ObjectProperty.singleton (bRatLine.{w})).thickening 1
  let Sn := TauCeti.DerivedCategory.Bounded.singleFunctor (FGModuleCat.{0} ℚ) n
  have hLine : P (Sn.obj (FGModuleCat.of ℚ ℚ)) :=
    P.prop_of_iso (((TauCeti.DerivedCategory.Bounded.singleFunctors (FGModuleCat.{0} ℚ)).shiftIso
      (-n) n 0 (by omega)).app (FGModuleCat.of ℚ ℚ))
      (P.le_shift (-n) _ (self_mem_thickening_one _))
  let F := forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)
  suffices hpow : ∀ d : ℕ, P (Sn.obj (FGModuleCat.of ℚ (Fin d → ℚ))) by
    let eV : V ≅ FGModuleCat.of ℚ (Fin (Module.finrank ℚ V) → ℚ) :=
      F.preimageIso (X := V) (Y := FGModuleCat.of ℚ (Fin (Module.finrank ℚ V) → ℚ))
        (Module.finBasis ℚ V).equivFun.toModuleIso
    exact P.prop_of_iso (Sn.mapIso eV.symm) (hpow (Module.finrank ℚ V))
  intro d; induction d with
  | zero =>
    exact P.prop_of_isZero (Sn.map_isZero (FGModuleCat.isZero_iff_subsingleton.mpr inferInstance))
  | succ d ih =>
    let eeq : (Fin (d + 1) → ℚ) ≃ₗ[ℚ] ((Fin d → ℚ) × ℚ) :=
      { toFun := fun f ↦ (fun i ↦ f i.castSucc, f (Fin.last d))
        invFun := fun p i ↦ if h : i.val < d then p.1 ⟨i.val, h⟩ else p.2
        left_inv := fun f ↦ funext fun i ↦ by
          by_cases h : i.val < d
          · simp [h]
          · obtain rfl : i = Fin.last d := Fin.ext (by have := i.isLt; dsimp [Fin.last]; omega)
            simp
        right_inv := fun ⟨g, q⟩ ↦ Prod.ext (funext fun i ↦ by simp [i.isLt]) (by simp)
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let eV : FGModuleCat.of ℚ (Fin (d + 1) → ℚ) ≅
        FGModuleCat.of ℚ (Fin d → ℚ) ⊞ FGModuleCat.of ℚ ℚ :=
      F.preimageIso (X := FGModuleCat.of ℚ (Fin (d + 1) → ℚ))
        (Y := FGModuleCat.of ℚ ((Fin d → ℚ) × ℚ)) eeq.toModuleIso ≪≫
        (FGModuleCat.biprodIsoProd (FGModuleCat.of ℚ (Fin d → ℚ)) (FGModuleCat.of ℚ ℚ)).symm
    let eBip : Sn.obj (FGModuleCat.of ℚ (Fin d → ℚ) ⊞ FGModuleCat.of ℚ ℚ) ≅
        Sn.obj (FGModuleCat.of ℚ (Fin d → ℚ)) ⊞ Sn.obj (FGModuleCat.of ℚ ℚ) :=
      { hom := biprod.lift (Sn.map biprod.fst) (Sn.map biprod.snd)
        inv := biprod.desc (Sn.map biprod.inl) (Sn.map biprod.inr)
        hom_inv_id := by
          rw [biprod.lift_desc, ← Sn.map_comp, ← Sn.map_comp, ← Sn.map_add, biprod.total, Sn.map_id]
        inv_hom_id := biprod.hom_ext' _ _
          (biprod.hom_ext _ _ (by simp [← Sn.map_comp]) (by simp [← Sn.map_comp]))
          (biprod.hom_ext _ _ (by simp [← Sn.map_comp]) (by simp [← Sn.map_comp])) }
    exact P.prop_of_iso (eBip.symm ≪≫ Sn.mapIso eV.symm)
      (((ObjectProperty.singleton (bRatLine.{w})).prop_thickening_biprod_iff 1 _ _).mpr ⟨ih, hLine⟩)

/-- Every object of `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)` splits as a finite biproduct of
shifted cohomology modules. -/
lemma exists_iso_biproduct_single_fgRat (Y : DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) :
    ∃ (I : Finset ℤ) (H : I → FGModuleCat.{0} ℚ), Nonempty (Y ≅ (⨁ fun n : I ↦
      (TauCeti.DerivedCategory.Bounded.singleFunctor (FGModuleCat.{0} ℚ) n.1).obj (H n))) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := Y.property
  obtain ⟨K, hKa, hKb, ⟨eY⟩⟩ := Y.obj.exists_iso_Q_obj_of_isGE_of_isLE a b
  let C := FGModuleCat.{0} ℚ; let I : Finset ℤ := Finset.Icc a b
  let _ : HasFiniteBiproducts (CochainComplex C ℤ) := HasFiniteBiproducts.of_hasFiniteProducts
  have _ : ∀ n : ℤ, Projective (K.homology n) := fun n ↦ FGModuleCat.projective ℚ (K.homology n)
  let s (n : ℤ) : K.homology n ⟶ K.cycles n :=
    Projective.factorThru (𝟙 (K.homology n)) (K.homologyπ n)
  let φ (n : ℤ) : (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj (K.homology n) ⟶ K :=
    HomologicalComplex.mkHomFromSingle (s n ≫ K.iCycles n) (by simp)
  have hφ_iso : ∀ n : ℤ, IsIso (HomologicalComplex.homologyMap (φ n) n) := fun n ↦ by
    have hcyc : HomologicalComplex.cyclesMap (φ n) n =
        (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) n (K.homology n)).hom ≫
          s n := by
      rw [← cancel_mono (K.iCycles n), HomologicalComplex.cyclesMap_i, assoc]
      have hfn : (φ n).f n =
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n (K.homology n)).hom ≫
            s n ≫ K.iCycles n := by simp [φ]
      rw [hfn, ← assoc]; rfl
    have hcomp : (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) n
        (K.homology n)).inv ≫ HomologicalComplex.homologyMap (φ n) n = 𝟙 (K.homology n) := by
      rw [← cancel_epi (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) n _).hom,
        ← assoc, HomologicalComplex.singleObjHomologySelfIso_hom_singleObjHomologySelfIso_inv,
        HomologicalComplex.homologyπ_naturality, hcyc, assoc, Projective.factorThru_comp, comp_id]
    have hEq : HomologicalComplex.homologyMap (φ n) n =
        (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) n (K.homology n)).hom := by
      rw [← cancel_epi (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) n _).inv,
        hcomp, Iso.inv_hom_id]
    rw [hEq]; infer_instance
  let F : I → CochainComplex C ℤ := fun n ↦
    (HomologicalComplex.single C (ComplexShape.up ℤ) n.1).obj (K.homology n.1)
  let Φ : (⨁ F) ⟶ K := biproduct.desc fun n : I ↦ φ n.1
  have hQIso : QuasiIso Φ := (quasiIso_iff Φ).mpr fun m ↦ by
    rw [quasiIsoAt_iff_isIso_homologyMap]
    let Hm := HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) m
    have hZeroOff : ∀ (n : I), n.1 ≠ m → IsZero (Hm.obj (F n)) := fun n hnm ↦
      (HomologicalComplex.exactAt_single_obj _ _ _ _ hnm.symm).isZero_homology
    by_cases hm : m ∈ I
    · let mI : I := ⟨m, hm⟩
      have _ : IsIso (Hm.map (biproduct.ι F mI)) := ⟨Hm.map (biproduct.π F mI),
        by rw [← Hm.map_comp, biproduct.ι_π_self, Hm.map_id], by
          rw [← Hm.map_comp]
          have htot : ∑ n : I, Hm.map (biproduct.π F n ≫ biproduct.ι F n) = 𝟙 (Hm.obj (⨁ F)) := by
            rw [← Hm.map_sum, biproduct.total, Hm.map_id]
          rw [← htot, Finset.sum_eq_single mI]
          · intro n _ hne
            rw [Hm.map_comp,
              (hZeroOff n fun h ↦ hne (Subtype.ext h)).eq_of_tgt (Hm.map (biproduct.π F n)) 0,
              zero_comp]
          · exact fun h ↦ absurd (Finset.mem_univ mI) h⟩
      have hEq : Hm.map (biproduct.ι F mI) ≫ HomologicalComplex.homologyMap Φ m =
          HomologicalComplex.homologyMap (φ m) m := by
        change Hm.map (biproduct.ι F mI) ≫ Hm.map Φ = Hm.map (φ m)
        rw [← Hm.map_comp]; exact congrArg Hm.map (biproduct.ι_desc _ mI)
      have _ : IsIso (Hm.map (biproduct.ι F mI) ≫ HomologicalComplex.homologyMap Φ m) :=
        hEq ▸ hφ_iso m
      exact IsIso.of_isIso_comp_left (Hm.map (biproduct.ι F mI)) _
    · have hKm : IsZero (K.homology m) := by
        rcases (show m < a ∨ b < m by simp [I] at hm; omega) with h | h
        · exact (K.exactAt_of_isGE a m h).isZero_homology
        · exact (K.exactAt_of_isLE b m h).isZero_homology
      have hSm : IsZero (Hm.obj (⨁ F)) := by
        rw [IsZero.iff_id_eq_zero, ← Hm.map_id, ← biproduct.total, Hm.map_sum]
        exact Finset.sum_eq_zero fun n _ ↦ by
          rw [Hm.map_comp,
            (hZeroOff n fun h ↦ hm (h ▸ n.2)).eq_of_tgt (Hm.map (biproduct.π F n)) 0, zero_comp]
      exact IsZero.isIso hSm hKm _
  have _ : IsIso (DerivedCategory.Q.map Φ) := by
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso]; exact hQIso
  let eBip : DerivedCategory.Q.obj (⨁ F) ≅ ⨁ fun n : I ↦
      DerivedCategory.Bounded.ι.obj
        ((TauCeti.DerivedCategory.Bounded.singleFunctor C n.1).obj (K.homology n.1)) :=
    mapFiniteBiproductIso DerivedCategory.Q F ≪≫ biproduct.mapIso fun n ↦
      (DerivedCategory.singleFunctorIsoCompQ C n.1).symm.app (K.homology n.1)
  let eιBip := mapFiniteBiproductIso DerivedCategory.Bounded.ι (fun n : I ↦
    (TauCeti.DerivedCategory.Bounded.singleFunctor C n.1).obj (K.homology n.1))
  exact ⟨I, fun n ↦ K.homology n.1, ⟨DerivedCategory.Bounded.ι.preimageIso
    (eY ≪≫ (asIso (DerivedCategory.Q.map Φ)).symm ≪≫ eBip ≪≫ eιBip.symm)⟩⟩

/-- **Positive `[Nontrivial]` witness for `IsStrongGenerator`**: in
`DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`, `ℚ[0]` generates the entire category in thickening
step `1`, hence is a strong generator. -/
theorem isStrongGenerator_boundedDerivedRatLine :
    IsStrongGenerator
      ((TauCeti.DerivedCategory.Bounded.singleFunctor (FGModuleCat.{0} ℚ) 0).obj
        (FGModuleCat.of ℚ ℚ)) := by
  refine ⟨1, eq_top_iff.mpr fun Y _ ↦ ?_⟩
  obtain ⟨I, H, ⟨e⟩⟩ := exists_iso_biproduct_single_fgRat Y
  exact ((ObjectProperty.singleton (bRatLine.{w})).thickening 1).prop_of_iso e.symm <|
    ((ObjectProperty.singleton (bRatLine.{w})).thickening 1).prop_of_isLimit_fan
      (biproduct.isLimit _) fun n ↦ fgRat_single_mem_thickening_one n.1 (H n)

/-- `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)` has a strong generator. -/
theorem hasStrongGenerator_boundedDerivedFGModuleCatRat :
    HasStrongGenerator (DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) :=
  ⟨_, isStrongGenerator_boundedDerivedRatLine⟩

/-- **Negative `[Nontrivial]` witness for `IsStrongGenerator`**: `0` is not a strong generator of
`DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`. -/
theorem not_isStrongGenerator_zero_boundedDerivedFGModuleCatRat :
    ¬ IsStrongGenerator (0 : DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) := by
  rw [isStrongGenerator_iff_exists_objLevel_le]; rintro ⟨n, hn⟩
  let P0 := ObjectProperty.singleton (0 : DerivedCategory.Bounded (FGModuleCat.{0} ℚ))
  have h0 : P0.triangEnvelope (bRatLine.{w}) :=
    (objLevel_lt_top_iff _ _).mp ((hn _).trans_lt (ENat.natCast_lt_top n))
  exact not_isZero_bRatLine
    ((P0.triangEnvelope_le_iff.mpr (ObjectProperty.singleton_le_iff.mpr (isZero_zero _))) _ h0)

end BoundedDerivedRatWitnesses

end ConcreteWitnesses

end Triangulated

end CategoryTheory
