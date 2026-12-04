module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.DecompositionTheorem
public import PaperLib.AlgebraicGeometry.PerverseSheaves.DeligneTruncation
public import PaperLib.AlgebraicGeometry.PerverseSheaves.Perversity
public import PaperLib.AlgebraicGeometry.PerverseSheaves.Semismall
public import PaperLib.Meta.Megatheorem
public import PaperLib.RepresentationTheory.GeometricKazhdanLusztig.IntermediateExtension

/-!
# BBD Perverse `t`-Structures, Intersection Cohomology, Simple Classification, and Decomposition

Building on `PaperLib.AlgebraicGeometry.PerverseSheaves` (`Perversity`, `Recollement`,
`DecompositionTheorem`, `DeligneTruncation`, `Semismall`) and
`PaperLib.RepresentationTheory.GeometricKazhdanLusztig.IntermediateExtension`, this module
develops the Beilinson–Bernstein–Deligne–Gabber (BBDG) theory of perverse `t`-structures,
intersection cohomology complexes, simple perverse classification across stratified recollements,
and the cohomological BBDG Decomposition Theorem:

1. **Perverse-shifted `t`-structures and perverse hearts (`perverseShift`)**:
   shifting any `t`-structure `t` by a stratum perversity integer `p : ℤ` (`C^{≤ n}_p = C^{≤ n+p}`,
   `C^{≥ n}_p = C^{≥ n+p}`), additive equivalence `t.heart ≌ (perverseShift t p).heart` via
   `X ↦ X⟦-p⟧` (sending a local system `L` in degree `0` to `L⟦d⟧` for middle perversity
   `p = -d`), non-degeneracy invariance, and perversity-indexed recollement gluing
   `perverseGluedTStructure`.
2. **Full faithfulness of `j_{!*}` and intersection cohomology complexes (`icComplex`)**:
   `Full` and `Faithful` instances on `R.intermediateExtension`, characterization of the essential
   image of `j_{!*}` by `R.HasICStalkCostalkBounds`, the derived-category intersection cohomology
   functor `icComplex` and stratum-shifted `localSystemICComplex`, open restriction
   isomorphisms, Verdier duality compatibility, and formal semisimplicity (`IsSemisimpleComplex`)
   of shifted simple `IC` complexes.
3. **BBD classification of simple perverse objects (`bbd_simple_glued_heart_dichotomy`)**:
   simplicity preservation and reflection for both `j_{!*}` and `i_{*\heartsuit}`, mutual
   orthogonality and non-isomorphism between open `IC` and closed `i_{*\heartsuit}` objects, the
   complete BBD open–closed dichotomy classifying every simple object of the glued perverse heart up
   to isomorphism, inductive stratified classification on `RecollementTower`, and a concrete
   derived-category `ℚ` witness exhibiting both simple classes.
4. **BBDG Decomposition
   (`PaperLib.AlgebraicGeometry.bbdg_proper_surjective_cohomology_retraction`)**:
   the atomic published BBDG Frobenius-equivariant cohomological retraction pillar for proper
   surjective morphisms of smooth proper schemes over finite fields, proved
   `@[megatheorem_corollary]` consequences (pullback injectivity, Betti monotonicity, pure
   weight-`n` Frobenius direct-sum decomposition, and Betti additivity), and unmarked base-case and
   surjectivity-sharpness theorems under standard Lean axioms.

## Main declarations

* `PaperLib.CategoryTheory.Triangulated.TStructure.perverseShift`,
  `PaperLib.CategoryTheory.Triangulated.TStructure.PerverseHeart`,
  `PaperLib.CategoryTheory.Triangulated.TStructure.perverseShiftHeartEquiv`
* `PaperLib.CategoryTheory.Triangulated.Recollement.perverseGluedTStructure`,
  `PaperLib.CategoryTheory.Triangulated.Recollement.instFaithfulIntermediateExtension`,
  `PaperLib.CategoryTheory.Triangulated.Recollement.instFullIntermediateExtension`,
  `PaperLib.CategoryTheory.Triangulated.Recollement.intermediateExtension_essImage_iff`,
  `PaperLib.CategoryTheory.Triangulated.Recollement.icComplex`,
  `PaperLib.CategoryTheory.Triangulated.Recollement.localSystemICComplex`,
  `PaperLib.CategoryTheory.Triangulated.Recollement.dualICComplexIso`
* `PaperLib.CategoryTheory.Triangulated.Recollement.simple_iLowerStarHeart`,
  `PaperLib.CategoryTheory.Triangulated.Recollement.simple_iff_of_iLowerStarHeart`,
  `PaperLib.CategoryTheory.Triangulated.Recollement.simple_iff_of_intermediateExtension`,
  `PaperLib.CategoryTheory.Triangulated.Recollement.bbd_simple_glued_heart_dichotomy`,
  `PaperLib.CategoryTheory.Triangulated.RecollementTower.bbd_simple_tower_step_dichotomy`
* `PaperLib.AlgebraicGeometry.bbdg_proper_surjective_cohomology_retraction`,
  `PaperLib.AlgebraicGeometry.injective_ellAdicPullback_of_smooth_proper_surjective`,
  `PaperLib.AlgebraicGeometry.finrank_ellAdicCohomology_le_of_smooth_proper_surjective`,
  `PaperLib.AlgebraicGeometry.exists_frobenius_pure_direct_sum_of_smooth_proper_surjective`,
  `PaperLib.AlgebraicGeometry.bbdg_retraction_of_split_epi`,
  `PaperLib.AlgebraicGeometry.bbdg_retraction_sharpness_empty_not_surjective`
-/

public section

universe u v u₁ v₁ u₂ v₂

open CategoryTheory Category Limits Pretriangulated Triangulated ZeroObject Preadditive
open scoped CategoryTheory.Pretriangulated.Opposite

/-! ### 1. Perverse-Shifted `t`-Structures and Perverse Hearts -/

namespace PaperLib.CategoryTheory.Triangulated.TStructure

section PerverseShift

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)

/-- The perverse-shifted `t`-structure `perverseShift t p` associated to a stratum perversity value
`p : ℤ`, with aisle `C^{≤ n}_p = C^{≤ n + p}` and coaisle `C^{≥ n}_p = C^{≥ n + p}`. For algebraic
middle perversity `p = -d` on a smooth `d`-dimensional stratum, an object `L ∈ t.heart` satisfies
`L⟦d⟧ ∈ (perverseShift t (-d)).heart`. -/
@[expose] noncomputable def perverseShift (p : ℤ) : TStructure C where
  le n := t.le (n + p)
  ge n := t.ge (n + p)
  le_shift n a n' _ X hX := by
    have : t.IsLE X (n + p) := ⟨hX⟩
    exact (t.isLE_shift X (n + p) a (n' + p) (by lia)).le
  ge_shift n a n' _ X hX := by
    have : t.IsGE X (n + p) := ⟨hX⟩
    exact (t.isGE_shift X (n + p) a (n' + p) (by lia)).ge
  zero' X Y f hX hY := by
    have : t.IsLE X (0 + p) := ⟨hX⟩
    have : t.IsGE Y (1 + p) := ⟨hY⟩
    exact t.zero f (0 + p) (1 + p) (by lia)
  le_zero_le X hX := t.le_monotone (by lia : 0 + p ≤ 1 + p) X hX
  ge_one_le X hX := t.ge_antitone (by lia : 0 + p ≤ 1 + p) X hX
  exists_triangle_zero_one A := by
    refine ⟨(t.truncLE (0 + p)).obj A, (t.truncGT (0 + p)).obj A, ?_, ?_,
      (t.truncLEι (0 + p)).app A, (t.truncGTπ (0 + p)).app A,
      ((t.triangleLEGT (0 + p)).obj A).mor₃, t.triangleLEGT_distinguished (0 + p) A⟩
    · rw [t.le_iff_isLE]; infer_instance
    · rw [t.ge_iff_isGE]; exact t.isGE_truncGT_obj A (0 + p) (1 + p) (by lia)

/-- The abelian category `Perv(t)` of perverse objects (the heart of `t`). -/
abbrev PerverseHeart : Type u := t.heart.FullSubcategory

/-- Aisle unfolding for `perverseShift t p`. -/
@[simp, grind =]
lemma perverseShift_le (p n : ℤ) : (perverseShift t p).le n = t.le (n + p) := rfl

/-- Coaisle unfolding for `perverseShift t p`. -/
@[simp, grind =]
lemma perverseShift_ge (p n : ℤ) : (perverseShift t p).ge n = t.ge (n + p) := rfl

/-- `IsLE` characterization for `perverseShift t p`. -/
@[simp, grind =]
lemma isLE_perverseShift_iff (p : ℤ) (X : C) (n : ℤ) :
    (perverseShift t p).IsLE X n ↔ t.IsLE X (n + p) := by
  rw [← (perverseShift t p).le_iff_isLE, perverseShift_le, t.le_iff_isLE]

/-- `IsGE` characterization for `perverseShift t p`. -/
@[simp, grind =]
lemma isGE_perverseShift_iff (p : ℤ) (X : C) (n : ℤ) :
    (perverseShift t p).IsGE X n ↔ t.IsGE X (n + p) := by
  rw [← (perverseShift t p).ge_iff_isGE, perverseShift_ge, t.ge_iff_isGE]

/-- Heart membership characterization for `perverseShift t p`: `X` lies in the shifted heart iff
`X ∈ C^{≤ p} ∩ C^{≥ p}`. -/
@[simp, grind =]
lemma mem_heart_perverseShift_iff (p : ℤ) (X : C) :
    (perverseShift t p).heart X ↔ t.IsLE X p ∧ t.IsGE X p := by
  rw [(perverseShift t p).mem_heart_iff, isLE_perverseShift_iff, isGE_perverseShift_iff, zero_add]

/-- Non-degeneracy is invariant under `perverseShift`. -/
@[simp, grind =]
theorem isNonDegenerate_perverseShift_iff (p : ℤ) :
    (perverseShift t p).IsNonDegenerate ↔ t.IsNonDegenerate := by
  simp only [TStructure.isNonDegenerate_iff, isLE_perverseShift_iff, isGE_perverseShift_iff]
  refine ⟨fun ⟨hL, hG⟩ ↦ ⟨fun X hX ↦ hL X fun n ↦ hX (n + p), fun X hX ↦ hG X fun n ↦ hX (n + p)⟩,
    fun ⟨hL, hG⟩ ↦ ⟨fun X hX ↦ hL X fun n ↦ by simpa using hX (n - p),
      fun X hX ↦ hG X fun n ↦ by simpa using hX (n - p)⟩⟩

/-- For any `X` in `t.heart`, `X⟦-p⟧` lies in `(perverseShift t p).heart`. -/
theorem shift_neg_mem_heart_perverseShift (p : ℤ) {X : C} (hX : t.heart X) :
    (perverseShift t p).heart (X⟦-p⟧) := by
  obtain ⟨_, _⟩ := (t.mem_heart_iff X).mp hX
  rw [mem_heart_perverseShift_iff]
  exact ⟨t.isLE_shift X 0 (-p) p (by lia), t.isGE_shift X 0 (-p) p (by lia)⟩

/-- For any `Y` in `(perverseShift t p).heart`, `Y⟦p⟧` lies in `t.heart`. -/
theorem shift_mem_heart_of_perverseShift (p : ℤ) {Y : C} (hY : (perverseShift t p).heart Y) :
    t.heart (Y⟦p⟧) := by
  obtain ⟨_, _⟩ := (mem_heart_perverseShift_iff t p Y).mp hY
  rw [t.mem_heart_iff]
  exact ⟨t.isLE_shift Y p p 0 (by lia), t.isGE_shift Y p p 0 (by lia)⟩

/-- Canonical equivalence `PerverseHeart t ≌ PerverseHeart (perverseShift t p)` induced by
`(shiftEquiv C p).symm` (`X ↦ X⟦-p⟧`, sending `L` to `L⟦d⟧` for middle perversity `p = -d`). -/
@[expose] noncomputable def perverseShiftHeartEquiv (p : ℤ) :
    PerverseHeart t ≌ PerverseHeart (perverseShift t p) :=
  let E := (shiftEquiv C p).symm
  CategoryTheory.Equivalence.mk
    (ObjectProperty.lift _ (t.heart.ι ⋙ E.functor) fun X ↦
      shift_neg_mem_heart_perverseShift t p X.2)
    (ObjectProperty.lift _ ((perverseShift t p).heart.ι ⋙ E.inverse) fun Y ↦
      shift_mem_heart_of_perverseShift t p Y.2)
    (NatIso.ofComponents (fun X ↦ t.heart.isoMk (E.unitIso.app X.obj)) fun f ↦
      ObjectProperty.hom_ext _ (E.unitIso.hom.naturality f.hom))
    (NatIso.ofComponents (fun Y ↦ (perverseShift t p).heart.isoMk (E.counitIso.app Y.obj)) fun g ↦
      ObjectProperty.hom_ext _ (E.counitIso.hom.naturality g.hom))

/-- Underlying object formula for `(perverseShiftHeartEquiv t p).functor`. -/
@[simp, grind =]
lemma perverseShiftHeartEquiv_functor_obj_obj (p : ℤ) (X : PerverseHeart t) :
    ((perverseShiftHeartEquiv t p).functor.obj X).obj = X.obj⟦-p⟧ := rfl

/-- Underlying object formula for `(perverseShiftHeartEquiv t p).inverse`. -/
@[simp, grind =]
lemma perverseShiftHeartEquiv_inverse_obj_obj (p : ℤ) (Y : PerverseHeart (perverseShift t p)) :
    ((perverseShiftHeartEquiv t p).inverse.obj Y).obj = Y.obj⟦p⟧ := rfl

/-- Additivity of `(perverseShiftHeartEquiv t p).functor`. -/
instance instAdditivePerverseShiftHeartEquivFunctor (p : ℤ) :
    (perverseShiftHeartEquiv t p).functor.Additive where
  map_add {_ _ f g} :=
    ObjectProperty.hom_ext _ ((shiftFunctor C (-p)).map_add (f := f.hom) (g := g.hom))

end PerverseShift

end PaperLib.CategoryTheory.Triangulated.TStructure

/-! ### 2. Perversity Gluing, Full Faithfulness of `j_{!*}`, and `IC` Complexes -/

namespace PaperLib.CategoryTheory.Triangulated.Recollement

open PaperLib.CategoryTheory.Triangulated.TStructure

section PerverseGluing

variable {D_Z : Type u₁} {D_X : Type u} {D_U : Type u₂}
  [Category.{v₁} D_Z] [Preadditive D_Z] [HasZeroObject D_Z] [HasShift D_Z ℤ]
  [∀ n : ℤ, (shiftFunctor D_Z n).Additive] [Pretriangulated D_Z]
  [Category.{v} D_X] [Preadditive D_X] [HasZeroObject D_X] [HasShift D_X ℤ]
  [∀ n : ℤ, (shiftFunctor D_X n).Additive] [Pretriangulated D_X] [IsTriangulated D_X]
  [Category.{v₂} D_U] [Preadditive D_U] [HasZeroObject D_U] [HasShift D_U ℤ]
  [∀ n : ℤ, (shiftFunctor D_U n).Additive] [Pretriangulated D_U]
  (R : Recollement D_Z D_X D_U)

/-- BBD perverse `t`-structure on `D_X` glued from stratum `t`-structures `(t_Z, t_U)` shifted by
integer stratum perversities `(p_Z, p_U)`. -/
@[expose] noncomputable def perverseGluedTStructure (t_Z : TStructure D_Z) (t_U : TStructure D_U)
    (p_Z p_U : ℤ) : TStructure D_X :=
  R.gluedTStructure (perverseShift t_Z p_Z) (perverseShift t_U p_U)

/-- Definitional unfolding of `perverseGluedTStructure R`. -/
lemma perverseGluedTStructure_def (t_Z : TStructure D_Z) (t_U : TStructure D_U) (p_Z p_U : ℤ) :
    perverseGluedTStructure R t_Z t_U p_Z p_U =
      R.gluedTStructure (perverseShift t_Z p_Z) (perverseShift t_U p_U) := rfl

/-- `IsLE` stalk bound for `perverseGluedTStructure R`: `K ∈ {}^p D_X^{≤ n}` iff
`j^* K ∈ D_U^{≤ n + p_U}` and `i^* K ∈ D_Z^{≤ n + p_Z}`. -/
@[simp, grind =]
theorem isLE_perverseGluedTStructure_iff (t_Z : TStructure D_Z) (t_U : TStructure D_U)
    (p_Z p_U : ℤ) (K : D_X) (n : ℤ) :
    (perverseGluedTStructure R t_Z t_U p_Z p_U).IsLE K n ↔
      t_U.IsLE (R.jStar.obj K) (n + p_U) ∧ t_Z.IsLE (R.iStar.obj K) (n + p_Z) := by
  rw [perverseGluedTStructure_def, R.isLE_gluedTStructure_iff,
    isLE_perverseShift_iff, isLE_perverseShift_iff]

/-- `IsGE` costalk bound for `perverseGluedTStructure R`: `K ∈ {}^p D_X^{≥ n}` iff
`j^* K ∈ D_U^{≥ n + p_U}` and `i^! K ∈ D_Z^{≥ n + p_Z}`. -/
@[simp, grind =]
theorem isGE_perverseGluedTStructure_iff (t_Z : TStructure D_Z) (t_U : TStructure D_U)
    (p_Z p_U : ℤ) (K : D_X) (n : ℤ) :
    (perverseGluedTStructure R t_Z t_U p_Z p_U).IsGE K n ↔
      t_U.IsGE (R.jStar.obj K) (n + p_U) ∧ t_Z.IsGE (R.iShriek.obj K) (n + p_Z) := by
  rw [perverseGluedTStructure_def, R.isGE_gluedTStructure_iff,
    isGE_perverseShift_iff, isGE_perverseShift_iff]

/-- Non-degeneracy of `perverseGluedTStructure R` from non-degeneracy of `t_Z` and `t_U`. -/
theorem isNonDegenerate_perverseGluedTStructure
    {t_Z : TStructure D_Z} {t_U : TStructure D_U} (p_Z p_U : ℤ)
    (htZ : t_Z.IsNonDegenerate) (htU : t_U.IsNonDegenerate) :
    (perverseGluedTStructure R t_Z t_U p_Z p_U).IsNonDegenerate :=
  R.isNonDegenerate_gluedTStructure
    ((isNonDegenerate_perverseShift_iff t_Z p_Z).mpr htZ)
    ((isNonDegenerate_perverseShift_iff t_U p_U).mpr htU)

/-- The intersection cohomology complex functor `IC : D_U^♡ ⥤ D_X`, embedding `j_{!*} F` into the
triangulated category `D_X`. -/
@[expose] noncomputable def icComplex (t_Z : TStructure D_Z) (t_U : TStructure D_U) :
    t_U.heart.FullSubcategory ⥤ D_X :=
  R.intermediateExtension t_Z t_U ⋙ (R.gluedTStructure t_Z t_U).heart.ι

/-- Definitional unfolding of `icComplex R t_Z t_U`. -/
lemma icComplex_def (t_Z : TStructure D_Z) (t_U : TStructure D_U) :
    icComplex R t_Z t_U = R.intermediateExtension t_Z t_U ⋙ (R.gluedTStructure t_Z t_U).heart.ι :=
  rfl

/-- Stratum-shifted intersection cohomology complex functor `localSystemICComplex : t_U^♡ ⥤ D_X`,
sending an unshifted local system `L ∈ t_U^♡` to `j_{!*}(L⟦-p_U⟧)` inside the `(p_Z, p_U)`-perverse
glued heart (for middle perversity `p_U = -d_U`, this forms `IC_X(L) = j_{!*}(L⟦d_U⟧)`). -/
@[expose] noncomputable def localSystemICComplex (t_Z : TStructure D_Z) (t_U : TStructure D_U)
    (p_Z p_U : ℤ) : t_U.heart.FullSubcategory ⥤ D_X :=
  (perverseShiftHeartEquiv t_U p_U).functor ⋙
    icComplex R (perverseShift t_Z p_Z) (perverseShift t_U p_U)

/-- Definitional unfolding of `localSystemICComplex R`. -/
lemma localSystemICComplex_def (t_Z : TStructure D_Z) (t_U : TStructure D_U) (p_Z p_U : ℤ) :
    localSystemICComplex R t_Z t_U p_Z p_U =
      (perverseShiftHeartEquiv t_U p_U).functor ⋙
        icComplex R (perverseShift t_Z p_Z) (perverseShift t_U p_U) := rfl

end PerverseGluing

section TriangulatedIC

variable {D_Z : Type u₁} {D_X : Type u} {D_U : Type u₂}
  [Category.{v₁} D_Z] [Preadditive D_Z] [HasZeroObject D_Z] [HasShift D_Z ℤ]
  [∀ n : ℤ, (shiftFunctor D_Z n).Additive] [Pretriangulated D_Z]
  [Category.{v} D_X] [Preadditive D_X] [HasZeroObject D_X] [HasShift D_X ℤ]
  [∀ n : ℤ, (shiftFunctor D_X n).Additive] [Pretriangulated D_X] [IsTriangulated D_X]
  [Category.{v₂} D_U] [Preadditive D_U] [HasZeroObject D_U] [HasShift D_U ℤ]
  [∀ n : ℤ, (shiftFunctor D_U n).Additive] [Pretriangulated D_U]
  (R : Recollement D_Z D_X D_U) (t_Z : TStructure D_Z) (t_U : TStructure D_U)

/-- Every `(icComplex R t_Z t_U).obj F` lies in the glued perverse heart and satisfies the
Goresky–MacPherson closed stalk and costalk bounds `i^* IC(F) ∈ D_Z^{≤ -1}` and
`i^! IC(F) ∈ D_Z^{≥ 1}`. -/
theorem icComplex_mem_heart_and_bounds [IsTriangulated D_Z] (F : t_U.heart.FullSubcategory) :
    (R.gluedTStructure t_Z t_U).heart ((icComplex R t_Z t_U).obj F) ∧
      t_Z.IsLE (R.iStar.obj ((icComplex R t_Z t_U).obj F)) (-1) ∧
      t_Z.IsGE (R.iShriek.obj ((icComplex R t_Z t_U).obj F)) 1 :=
  ⟨((R.intermediateExtension t_Z t_U).obj F).2,
    (R.hasICStalkCostalkBounds_iff t_Z t_U _).mp
      (R.hasICStalkCostalkBounds_intermediateExtension t_Z t_U F)⟩

/-- Canonical natural isomorphism `j^* ∘ IC ≅ ι_U` on `D_U^♡`. -/
@[expose] noncomputable def jStarICComplexIso [IsTriangulated D_U] :
    icComplex R t_Z t_U ⋙ R.jStar ≅ t_U.heart.ι :=
  NatIso.ofComponents
    (fun F ↦ t_U.heart.ι.mapIso ((R.jStarIntermediateExtensionIso t_Z t_U).app F))
    fun f ↦ congrArg (fun u ↦ u.hom)
      ((R.jStarIntermediateExtensionIso t_Z t_U).hom.naturality f)

/-- Any shifted simple intersection cohomology complex `(IC(F))⟦-m⟧` is a semisimple complex with
respect to `R.gluedTStructure t_Z t_U`. -/
theorem isSemisimpleComplex_icComplex_shift [IsTriangulated D_U]
    (F : t_U.heart.FullSubcategory) [Simple F] (m : ℤ) :
    (R.gluedTStructure t_Z t_U).IsSemisimpleComplex (((icComplex R t_Z t_U).obj F)⟦-m⟧) := by
  have : Simple ((R.intermediateExtension t_Z t_U).obj F) :=
    R.simple_intermediateExtension t_Z t_U F
  exact (R.gluedTStructure t_Z t_U).isSemisimpleComplex_shift_of_simple_heart
    ((R.intermediateExtension t_Z t_U).obj F) m

/-- Faithfulness of the BBDG intermediate extension functor `j_{!*}`. -/
instance instFaithfulIntermediateExtension [IsTriangulated D_U] :
    (R.intermediateExtension t_Z t_U).Faithful :=
  Functor.Faithful.of_comp_iso (R.jStarIntermediateExtensionIso t_Z t_U)

/-- Fullness of the BBDG intermediate extension functor `j_{!*}`: open restriction
`j^*_{\heartsuit}` is injective on `Hom(j_{!*} F₁, j_{!*} F₂)` and splits `j_{!*}` up to
`jStarIntermediateExtensionIso`. -/
noncomputable instance instFullIntermediateExtension [IsTriangulated D_Z]
    [IsTriangulated D_U] :
    (R.intermediateExtension t_Z t_U).Full where
  map_surjective {F₁ F₂} g := by
    let e := R.jStarIntermediateExtensionIso t_Z t_U
    let f : F₁ ⟶ F₂ := e.inv.app F₁ ≫ (R.jStarHeart t_Z t_U).map g ≫ e.hom.app F₂
    refine ⟨f, ?_⟩
    apply R.jStarHeart_map_injective_of_isLE_iStar_neg_one t_Z t_U
      (R.hasICStalkCostalkBounds_intermediateExtension t_Z t_U F₁).1
    rw [← cancel_mono (e.hom.app F₂)]
    have hnat : (R.jStarHeart t_Z t_U).map ((R.intermediateExtension t_Z t_U).map f) ≫
        e.hom.app F₂ = e.hom.app F₁ ≫ f := e.hom.naturality f
    rw [hnat, ← assoc (e.hom.app F₁), e.hom_inv_id_app, id_comp]

/-- Essential image of `R.intermediateExtension t_Z t_U` equals `R.HasICStalkCostalkBounds`. -/
theorem intermediateExtension_essImage_iff [IsTriangulated D_Z] [IsTriangulated D_U]
    (G : (R.gluedTStructure t_Z t_U).heart.FullSubcategory) :
    (R.intermediateExtension t_Z t_U).essImage G ↔ R.HasICStalkCostalkBounds t_Z t_U G :=
  ⟨fun ⟨F, ⟨e⟩⟩ ↦ (R.hasICStalkCostalkBounds_iff_of_iso t_Z t_U e).mp
      (R.hasICStalkCostalkBounds_intermediateExtension t_Z t_U F),
    fun hG ↦ ⟨(R.jStarHeart t_Z t_U).obj G,
      ⟨(R.intermediateExtensionUniqueIso t_Z t_U hG (Iso.refl _)).symm⟩⟩⟩

/-- Contravariant Verdier duality intertwines `icComplex R`: `D_X(IC(F)) ≅ IC(D_U^♡(F))`. -/
@[expose] noncomputable def dualICComplexIso [IsTriangulated D_Z] [IsTriangulated D_U]
    (D_Z_dual : D_Zᵒᵖ ⥤ D_Z) [Functor.CommShift D_Z_dual ℤ] [D_Z_dual.IsTriangulated]
    [D_Z_dual.TExact t_Z.op t_Z] (D_X_dual : D_Xᵒᵖ ⥤ D_X) [Functor.CommShift D_X_dual ℤ]
    [D_X_dual.IsTriangulated]
    [D_X_dual.TExact (R.gluedTStructure t_Z t_U).op (R.gluedTStructure t_Z t_U)]
    (D_U_dual : D_Uᵒᵖ ⥤ D_U) [Functor.CommShift D_U_dual ℤ] [D_U_dual.IsTriangulated]
    [D_U_dual.TExact t_U.op t_U] (ej : D_X_dual ⋙ R.jStar ≅ R.jStar.op ⋙ D_U_dual)
    (eiStar : D_X_dual ⋙ R.iStar ≅ R.iShriek.op ⋙ D_Z_dual)
    (eiShriek : D_X_dual ⋙ R.iShriek ≅ R.iStar.op ⋙ D_Z_dual) :
    (icComplex R t_Z t_U).op ⋙ D_X_dual ≅
      D_U_dual.dualHeart t_U ⋙ icComplex R t_Z t_U :=
  let t_X := R.gluedTStructure t_Z t_U
  let eHeart := R.dualHeartIntermediateExtensionIso t_Z t_U D_X_dual D_U_dual ej D_Z_dual
    eiStar eiShriek
  NatIso.ofComponents
    (fun F ↦ t_X.heart.ι.mapIso (eHeart.app F))
    fun f ↦ congrArg (fun u ↦ u.hom) (eHeart.hom.naturality f)

end TriangulatedIC

/-! ### 3. BBD Classification of Simple Perverse Objects Across Stratified Recollements -/

section BBDSimpleClassification

variable {D_Z : Type u₁} {D_X : Type u} {D_U : Type u₂}
  [Category.{v₁} D_Z] [Preadditive D_Z] [HasZeroObject D_Z] [HasShift D_Z ℤ]
  [∀ n : ℤ, (shiftFunctor D_Z n).Additive] [Pretriangulated D_Z]
  [Category.{v} D_X] [Preadditive D_X] [HasZeroObject D_X] [HasShift D_X ℤ]
  [∀ n : ℤ, (shiftFunctor D_X n).Additive] [Pretriangulated D_X] [IsTriangulated D_X]
  [Category.{v₂} D_U] [Preadditive D_U] [HasZeroObject D_U] [HasShift D_U ℤ]
  [∀ n : ℤ, (shiftFunctor D_U n).Additive] [Pretriangulated D_U]
  (R : Recollement D_Z D_X D_U) (t_Z : TStructure D_Z) (t_U : TStructure D_U)

/-- Disjointness of open `IC` extensions and closed pushforwards: for any nonzero `F ∈ D_U^♡` and
any `A ∈ D_Z^♡`, `j_{!*} F` and `i_{*\heartsuit} A` are never isomorphic. -/
theorem not_nonempty_iso_intermediateExtension_iLowerStarHeart [IsTriangulated D_U]
    {F : t_U.heart.FullSubcategory} (hF : ¬ IsZero F) (A : t_Z.heart.FullSubcategory) :
    ¬ Nonempty ((R.intermediateExtension t_Z t_U).obj F ≅ (R.iLowerStarHeart t_Z t_U).obj A) := by
  rintro ⟨e⟩
  have hZ : IsZero ((R.jStarHeart t_Z t_U).obj ((R.intermediateExtension t_Z t_U).obj F)) :=
    (R.isZero_jStarHeart_iLowerStarHeart t_Z t_U A).of_iso ((R.jStarHeart t_Z t_U).mapIso e)
  exact hF (hZ.of_iso ((R.jStarIntermediateExtensionIso t_Z t_U).app F).symm)

private lemma exists_iso_iLowerStarHeart_of_isZero_jStarHeart
    {G : (R.gluedTStructure t_Z t_U).heart.FullSubcategory}
    (hG : IsZero ((R.jStarHeart t_Z t_U).obj G)) :
    ∃ A : t_Z.heart.FullSubcategory, Nonempty (G ≅ (R.iLowerStarHeart t_Z t_U).obj A) := by
  have hJG : IsZero (R.jStar.obj G.obj) := by
    rw [IsZero.iff_id_eq_zero] at hG ⊢
    exact congrArg (fun u ↦ u.hom) hG
  obtain ⟨Z₀, ⟨eZ⟩⟩ := (R.isZero_jStar_iff_essImage_iLowerStar G.obj).mp hJG
  have hLE : t_Z.IsLE Z₀ 0 := by
    have : t_Z.IsLE (R.iStar.obj G.obj) 0 :=
      ((R.mem_heart_gluedTStructure_iff t_Z t_U G.obj).mp G.2).1.2
    have e1 : R.iStar.obj (R.iLowerStar.obj Z₀) ≅ Z₀ := asIso (R.adjIStarILowerStar.counit.app Z₀)
    exact t_Z.isLE_of_iso (R.iStar.mapIso eZ.symm ≪≫ e1) 0
  have hGE : t_Z.IsGE Z₀ 0 := by
    have : t_Z.IsGE (R.iShriek.obj G.obj) 0 :=
      ((R.mem_heart_gluedTStructure_iff t_Z t_U G.obj).mp G.2).2.2
    have e2 : Z₀ ≅ R.iShriek.obj (R.iLowerStar.obj Z₀) := asIso (R.adjILowerStarIShriek.unit.app Z₀)
    exact t_Z.isGE_of_iso (R.iShriek.mapIso eZ.symm ≪≫ e2.symm) 0
  refine ⟨⟨Z₀, (t_Z.mem_heart_iff Z₀).mpr ⟨hLE, hGE⟩⟩,
    ⟨((R.gluedTStructure t_Z t_U).heart.isoMk eZ).symm⟩⟩

section TriangulatedStrata

variable [IsTriangulated D_Z] [IsTriangulated D_U]

/-- Closed heart pushforward `i_{*\heartsuit}` preserves finite limits (exactness). -/
noncomputable instance instPreservesFiniteLimitsILowerStarHeart :
    PreservesFiniteLimits (R.iLowerStarHeart t_Z t_U) := by
  rw [R.iLowerStarHeart_def]; infer_instance

/-- Closed heart pushforward `i_{*\heartsuit}` preserves finite colimits (exactness). -/
noncomputable instance instPreservesFiniteColimitsILowerStarHeart :
    PreservesFiniteColimits (R.iLowerStarHeart t_Z t_U) := by
  rw [R.iLowerStarHeart_def]; infer_instance

/-- Closed heart pushforward `i_{*\heartsuit}` preserves simple objects: if `A` is simple in
`D_Z^♡`, then `i_{*\heartsuit} A` is simple in `D_X^♡`. -/
theorem simple_iLowerStarHeart (A : t_Z.heart.FullSubcategory) [Simple A] :
    Simple ((R.iLowerStarHeart t_Z t_U).obj A) where
  mono_isIso_iff_nonzero {S} u _ := by
    refine ⟨fun _ h0 ↦ ?_, fun hne ↦ ?_⟩
    · subst h0
      have hZA : IsZero ((R.iLowerStarHeart t_Z t_U).obj A) := by
        rw [IsZero.iff_id_eq_zero, ← cancel_epi (0 : S ⟶ _), comp_id, comp_zero]
      exact Simple.not_isZero A
        (IsZero.of_full_of_faithful_of_isZero (R.iLowerStarHeart t_Z t_U) A hZA)
    · have hZ_tgt : IsZero ((R.jStarHeart t_Z t_U).obj ((R.iLowerStarHeart t_Z t_U).obj A)) :=
        R.isZero_jStarHeart_iLowerStarHeart t_Z t_U A
      have hZS : IsZero ((R.jStarHeart t_Z t_U).obj S) := by
        rw [IsZero.iff_id_eq_zero, ← cancel_mono ((R.jStarHeart t_Z t_U).map u), id_comp]
        exact hZ_tgt.eq_of_tgt _ _
      obtain ⟨B, ⟨eB⟩⟩ := exists_iso_iLowerStarHeart_of_isZero_jStarHeart R t_Z t_U hZS
      let v : B ⟶ A := (R.iLowerStarHeart t_Z t_U).preimage (eB.inv ≫ u)
      have hv_map : (R.iLowerStarHeart t_Z t_U).map v = eB.inv ≫ u :=
        (R.iLowerStarHeart t_Z t_U).map_preimage _
      have : Mono v := Functor.mono_of_mono_map (R.iLowerStarHeart t_Z t_U)
        (by rw [hv_map]; infer_instance)
      have hv_ne : v ≠ 0 := fun hv0 ↦ hne <| (cancel_epi eB.inv).mp <| by
        rw [← hv_map, hv0, Functor.map_zero, comp_zero]
      have : IsIso v := isIso_of_mono_of_ne_zero hv_ne
      have : IsIso (eB.inv ≫ u) := by rw [← hv_map]; infer_instance
      exact IsIso.of_isIso_comp_left eB.inv u

/-- `i_{*\heartsuit} A` is simple in `D_X^♡` iff `A` is simple in `D_Z^♡`. -/
theorem simple_iff_of_iLowerStarHeart (A : t_Z.heart.FullSubcategory) :
    Simple ((R.iLowerStarHeart t_Z t_U).obj A) ↔ Simple A := by
  refine ⟨fun hS ↦ ⟨fun {B} v _ ↦ ⟨fun _ hv0 ↦ ?_, fun hv_ne ↦ ?_⟩⟩,
    fun _ ↦ simple_iLowerStarHeart R t_Z t_U A⟩
  · subst hv0
    have : Simple ((R.iLowerStarHeart t_Z t_U).obj A) := hS
    have hZ : IsZero A := by
      rw [IsZero.iff_id_eq_zero, ← cancel_epi (0 : B ⟶ A), comp_id, comp_zero]
    exact Simple.not_isZero _ ((R.iLowerStarHeart t_Z t_U).map_isZero hZ)
  · have : Simple ((R.iLowerStarHeart t_Z t_U).obj A) := hS
    have hmap_ne : (R.iLowerStarHeart t_Z t_U).map v ≠ 0 := fun h0 ↦ hv_ne <|
      (R.iLowerStarHeart t_Z t_U).map_injective (by rw [h0, Functor.map_zero])
    have : IsIso ((R.iLowerStarHeart t_Z t_U).map v) := isIso_of_mono_of_ne_zero hmap_ne
    exact isIso_of_fully_faithful (R.iLowerStarHeart t_Z t_U) v

/-- `j_{!*} F` is simple in `D_X^♡` iff `F` is simple in `D_U^♡`. -/
theorem simple_iff_of_intermediateExtension (F : t_U.heart.FullSubcategory) :
    Simple ((R.intermediateExtension t_Z t_U).obj F) ↔ Simple F := by
  refine ⟨fun hS ↦ ⟨fun {B} v _ ↦ ⟨fun _ hv0 ↦ ?_, fun hv_ne ↦ ?_⟩⟩,
    fun _ ↦ R.simple_intermediateExtension t_Z t_U F⟩
  · subst hv0
    have : Simple ((R.intermediateExtension t_Z t_U).obj F) := hS
    have hZ : IsZero F := by
      rw [IsZero.iff_id_eq_zero, ← cancel_epi (0 : B ⟶ F), comp_id, comp_zero]
    exact Simple.not_isZero _ (R.isZero_intermediateExtension_of_isZero t_Z t_U hZ)
  · have : Simple ((R.intermediateExtension t_Z t_U).obj F) := hS
    have hmap_ne : (R.intermediateExtension t_Z t_U).map v ≠ 0 := fun h0 ↦ hv_ne <|
      (R.intermediateExtension t_Z t_U).map_injective (by rw [h0, Functor.map_zero])
    have : IsIso ((R.intermediateExtension t_Z t_U).map v) := isIso_of_mono_of_ne_zero hmap_ne
    exact isIso_of_fully_faithful (R.intermediateExtension t_Z t_U) v

/-- **BBD Classification of Simple Perverse Objects** (Beilinson–Bernstein–Deligne 1982,
*Astérisque* 100, Proposition 1.4.26 & Théorème 4.3.1): an object `S` of the glued perverse heart
`D_X^♡` is simple iff exclusively either:
1. `j^*_{\heartsuit} S` is nonzero, `S` satisfies `R.HasICStalkCostalkBounds`, `j^*_{\heartsuit} S`
   is simple in `D_U^♡`, and `S ≅ j_{!*}(j^*_{\heartsuit} S)`; or
2. `j^*_{\heartsuit} S` is zero and `S ≅ i_{*\heartsuit} A` for a simple object `A ∈ D_Z^♡`. -/
theorem bbd_simple_glued_heart_dichotomy
    (S : (R.gluedTStructure t_Z t_U).heart.FullSubcategory) :
    Simple S ↔
      (¬ IsZero ((R.jStarHeart t_Z t_U).obj S) ∧
        R.HasICStalkCostalkBounds t_Z t_U S ∧
        Simple ((R.jStarHeart t_Z t_U).obj S) ∧
        Nonempty (S ≅ (R.intermediateExtension t_Z t_U).obj ((R.jStarHeart t_Z t_U).obj S))) ∨
      (IsZero ((R.jStarHeart t_Z t_U).obj S) ∧
        ∃ A : t_Z.heart.FullSubcategory,
          Simple A ∧ Nonempty (S ≅ (R.iLowerStarHeart t_Z t_U).obj A)) := by
  refine ⟨fun hS ↦ ?_, fun h ↦ ?_⟩
  · have : Simple S := hS
    by_cases hJS : IsZero ((R.jStarHeart t_Z t_U).obj S)
    · obtain ⟨A, ⟨eA⟩⟩ := exists_iso_iLowerStarHeart_of_isZero_jStarHeart R t_Z t_U hJS
      have hSA : Simple ((R.iLowerStarHeart t_Z t_U).obj A) := Simple.of_iso eA.symm
      exact Or.inr ⟨hJS, A, (simple_iff_of_iLowerStarHeart R t_Z t_U A).mp hSA, ⟨eA⟩⟩
    · have hLE : ∀ (A : t_Z.heart.FullSubcategory)
          (f : S ⟶ (R.iLowerStarHeart t_Z t_U).obj A), f = 0 := fun A f ↦ by
        by_contra hf
        have hker : kernel.ι f = 0 := by
          by_contra hk
          have : IsIso (kernel.ι f) := isIso_of_mono_of_ne_zero hk
          exact hf ((cancel_epi (kernel.ι f)).mp ((kernel.condition f).trans comp_zero.symm))
        have : Mono f := Abelian.mono_of_kernel_ι_eq_zero f hker
        have hZ_tgt := R.isZero_jStarHeart_iLowerStarHeart t_Z t_U A
        refine hJS ?_
        rw [IsZero.iff_id_eq_zero, ← cancel_mono ((R.jStarHeart t_Z t_U).map f), id_comp]
        exact hZ_tgt.eq_of_tgt _ _
      have hGE : ∀ (A : t_Z.heart.FullSubcategory)
          (g : (R.iLowerStarHeart t_Z t_U).obj A ⟶ S), g = 0 := fun A g ↦ by
        by_contra hg
        have him : image.ι g ≠ 0 := fun hi0 ↦ hg (by rw [← image.fac g, hi0, comp_zero])
        have : IsIso (image.ι g) := isIso_of_mono_of_ne_zero him
        have : Epi g := by rw [← image.fac g]; exact epi_comp _ _
        have hZ_src := R.isZero_jStarHeart_iLowerStarHeart t_Z t_U A
        refine hJS ?_
        rw [IsZero.iff_id_eq_zero, ← cancel_epi ((R.jStarHeart t_Z t_U).map g), comp_id]
        exact hZ_src.eq_of_src _ _
      have hBounds : R.HasICStalkCostalkBounds t_Z t_U S :=
        ⟨(R.isLE_iStar_neg_one_iff_forall_hom_iLowerStarHeart_eq_zero t_Z t_U S).mpr hLE,
          (R.isGE_iShriek_one_iff_forall_hom_from_iLowerStarHeart_eq_zero t_Z t_U S).mpr hGE⟩
      let eIC := R.intermediateExtensionUniqueIso t_Z t_U hBounds (Iso.refl _)
      have hSIC : Simple ((R.intermediateExtension t_Z t_U).obj ((R.jStarHeart t_Z t_U).obj S)) :=
        Simple.of_iso eIC.symm
      exact Or.inl ⟨hJS, hBounds,
        (simple_iff_of_intermediateExtension R t_Z t_U _).mp hSIC, ⟨eIC⟩⟩
  · rcases h with ⟨_, _, hSF, ⟨eIC⟩⟩ | ⟨_, A, hSA, ⟨eA⟩⟩
    · have := hSF
      have := R.simple_intermediateExtension t_Z t_U ((R.jStarHeart t_Z t_U).obj S)
      exact Simple.of_iso eIC
    · have := hSA
      have := simple_iLowerStarHeart R t_Z t_U A
      exact Simple.of_iso eA

end TriangulatedStrata

/-- Concrete `DerivedCategory (ModuleCat ℚ)` product recollement witness exhibiting both branches
of the BBD simple perverse classification (`j_{!*}(ℚ[0])` and `i_{*\heartsuit}(ℚ[0])`) and their
mutual non-isomorphism. -/
private theorem rat_prod_bbd_simple_dichotomy_witness :
    let _ : HasDerivedCategory.{1} (ModuleCat.{0} ℚ) := HasDerivedCategory.standard _
    let D := DerivedCategory (ModuleCat.{0} ℚ)
    let t : TStructure D := DerivedCategory.TStructure.t
    let R := Recollement.prod D D
    let Q₀ : t.heart.FullSubcategory := ⟨(DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of ℚ ℚ),
      CategoryTheory.Triangulated.TStructure.derivedCategory_singleFunctor_zero_self_mem_heart ℚ⟩
    Simple ((R.intermediateExtension t t).obj Q₀) ∧
      Simple ((R.iLowerStarHeart t t).obj Q₀) ∧
      ¬ Nonempty ((R.intermediateExtension t t).obj Q₀ ≅ (R.iLowerStarHeart t t).obj Q₀) := by
  let _ : HasDerivedCategory.{1} (ModuleCat.{0} ℚ) := HasDerivedCategory.standard _
  let D := DerivedCategory (ModuleCat.{0} ℚ)
  let t : TStructure D := DerivedCategory.TStructure.t
  let R := Recollement.prod D D
  let Q₀ : t.heart.FullSubcategory := ⟨(DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of ℚ ℚ),
    CategoryTheory.Triangulated.TStructure.derivedCategory_singleFunctor_zero_self_mem_heart ℚ⟩
  have : Simple Q₀ := CategoryTheory.simple_derivedCategory_heart_singleFunctor_zero _
  exact ⟨R.simple_intermediateExtension t t Q₀, simple_iLowerStarHeart R t t Q₀,
    not_nonempty_iso_intermediateExtension_iLowerStarHeart R t t (Simple.not_isZero Q₀) Q₀⟩

end BBDSimpleClassification

end PaperLib.CategoryTheory.Triangulated.Recollement

namespace PaperLib.CategoryTheory.Triangulated.RecollementTower

/-- Inductive stratified BBD simple dichotomy on any step of a `RecollementTower`: every simple
object of the `(k + 1)`-step glued perverse heart comes exclusively from `j_{!*}` of a simple
object on the `k`-step open stage `D_M` or from `i_{*\heartsuit}` of a simple object on the closed
stratum `D_Z`. -/
theorem bbd_simple_tower_step_dichotomy
    {D₀ : Type u₁} [Category.{v₁} D₀] [Preadditive D₀] [HasZeroObject D₀] [HasShift D₀ ℤ]
    [∀ n : ℤ, (shiftFunctor D₀ n).Additive] [Pretriangulated D₀] [IsTriangulated D₀]
    {t₀ : TStructure D₀} {k : ℕ}
    (D_M : Type u₁) [Category.{v₁} D_M] [Preadditive D_M] [HasZeroObject D_M] [HasShift D_M ℤ]
    [∀ n : ℤ, (shiftFunctor D_M n).Additive] [Pretriangulated D_M] [IsTriangulated D_M]
    (D_Z : Type u₁) [Category.{v₁} D_Z] [Preadditive D_Z] [HasZeroObject D_Z] [HasShift D_Z ℤ]
    [∀ n : ℤ, (shiftFunctor D_Z n).Additive] [Pretriangulated D_Z] [IsTriangulated D_Z]
    {D_tot : Type u₁} [Category.{v₁} D_tot] [Preadditive D_tot] [HasZeroObject D_tot]
    [HasShift D_tot ℤ] [∀ n : ℤ, (shiftFunctor D_tot n).Additive] [Pretriangulated D_tot]
    [IsTriangulated D_tot]
    (t_M : TStructure D_M) (t_Z : TStructure D_Z) (R : Recollement D_Z D_tot D_M)
    (rest : RecollementTower t₀ t_M k)
    (S : ((RecollementTower.step D_M D_Z t_M t_Z R rest).gluedTStructure).heart.FullSubcategory) :
    Simple S ↔
      (¬ IsZero ((R.jStarHeart t_Z t_M).obj S) ∧
        R.HasICStalkCostalkBounds t_Z t_M S ∧
        Simple ((R.jStarHeart t_Z t_M).obj S) ∧
        Nonempty (S ≅ (R.intermediateExtension t_Z t_M).obj
          ((R.jStarHeart t_Z t_M).obj S))) ∨
      (IsZero ((R.jStarHeart t_Z t_M).obj S) ∧
        ∃ A : t_Z.heart.FullSubcategory,
          Simple A ∧ Nonempty (S ≅ (R.iLowerStarHeart t_Z t_M).obj A)) :=
  Recollement.bbd_simple_glued_heart_dichotomy R t_Z t_M S

end PaperLib.CategoryTheory.Triangulated.RecollementTower

/-! ### 4. BBDG Decomposition Theorem and Cohomological Splitting Over Finite Fields -/

section AlgebraicGeometryBBDG

open AlgebraicGeometry CategoryTheory Limits

namespace PaperLib.AlgebraicGeometry

section BBDGPillar

/-- **BBDG Decomposition Theorem — Frobenius-Equivariant Cohomological Retraction**
(Beilinson–Bernstein–Deligne 1982, *Faisceaux pervers*, Astérisque 100, Théorème 6.2.5 &
Corollaire 6.2.6; Deligne 1980, *Publ. Math. IHÉS* 52; de Jong 1996, *Publ. Math. IHÉS* 83,
Thm. 4.1): for any surjective `k`-morphism `f : X ⟶ Y` (`f ≫ b = a`) between smooth proper schemes
`a : X ⟶ Spec (.of k)` and `b : Y ⟶ Spec (.of k)` over a finite field `k` and any prime `ℓ`
invertible in `k`, the pullback on geometric `ℓ`-adic cohomology admits a Frobenius-equivariant
linear retraction in every degree `n : ℕ`. -/
megatheorem bbdg_proper_surjective_cohomology_retraction
    {k : Type u} [Field k] [Finite k] {X Y : Scheme.{u}}
    {a : X ⟶ Spec (.of k)} {b : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ b = a)
    [IsProper a] [IsProper b] [Smooth a] [Smooth b]
    (hsurj : Function.Surjective f)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) (n : ℕ) :
    ∃ r : (geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ n →ₗ[AlgebraicClosure ℚ_[ℓ]]
          (geometricBaseChange b).EllAdicCohomologyAlgClosed ℓ n,
      r.comp ((geometricBaseChangeMap f hf).ellAdicCohomologyAlgClosedPullback ℓ n) =
        LinearMap.id ∧
      r.comp (geometricFrobeniusEnd a ℓ n) = (geometricFrobeniusEnd b ℓ n).comp r

end BBDGPillar

section BBDGCorollaries

private lemma ker_invariant_of_intertwine {E U V : Type*} [Field E]
    [AddCommGroup U] [Module E U] [AddCommGroup V] [Module E V]
    {r : U →ₗ[E] V} {FU : U →ₗ[E] U} {FV : V →ₗ[E] V}
    (hrF : r.comp FU = FV.comp r) : ∀ w ∈ LinearMap.ker r, FU w ∈ LinearMap.ker r := by
  intro w hw
  rw [LinearMap.mem_ker] at hw ⊢
  have h := LinearMap.congr_fun hrF w
  simp only [LinearMap.comp_apply] at h
  rw [h, hw, map_zero]

private lemma hasEigenvalue_of_submodule_restrict {E U : Type*} [Field E]
    [AddCommGroup U] [Module E U] {F : U →ₗ[E] U} {W : Submodule E U}
    (hW : ∀ w ∈ W, F w ∈ W) {α : E}
    (hα : Module.End.HasEigenvalue (F.restrict hW) α) : Module.End.HasEigenvalue F α := by
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff] at hα ⊢
  obtain ⟨⟨v, hvW⟩, hv_mem, hv_ne⟩ := hα
  rw [Module.End.mem_eigenspace_iff] at hv_mem
  exact ⟨v, Module.End.mem_eigenspace_iff.mpr (congrArg Subtype.val hv_mem),
    fun h0 ↦ hv_ne (Subtype.ext h0)⟩

private noncomputable def splitEquivOfRetraction {E U V : Type*} [Field E]
    [AddCommGroup U] [Module E U] [AddCommGroup V] [Module E V]
    (i : V →ₗ[E] U) (r : U →ₗ[E] V) (hir : r.comp i = LinearMap.id) :
    U ≃ₗ[E] V × LinearMap.ker r where
  toFun u := (r u, ⟨u - i (r u), by
    have hri : r (i (r u)) = r u := LinearMap.congr_fun hir (r u)
    rw [LinearMap.mem_ker, map_sub, hri, sub_self]⟩)
  invFun p := i p.1 + p.2.1
  left_inv u := add_sub_cancel _ _
  right_inv := by
    rintro ⟨y, ⟨w, hw⟩⟩
    have hrw : r w = 0 := LinearMap.mem_ker.mp hw
    have hri : r (i y) = y := LinearMap.congr_fun hir y
    exact Prod.ext (by simp [map_add, hri, hrw]) (Subtype.ext (by simp [map_add, hri, hrw]))
  map_add' u₁ u₂ := Prod.ext (map_add r u₁ u₂) <| Subtype.ext <| by
    change u₁ + u₂ - i (r (u₁ + u₂)) = (u₁ - i (r u₁)) + (u₂ - i (r u₂))
    rw [map_add, map_add]; abel
  map_smul' c u := Prod.ext (map_smul r c u) <| Subtype.ext <| by
    change c • u - i (r (c • u)) = c • (u - i (r u))
    rw [map_smul, map_smul, smul_sub]

/-- **Pullback injectivity for surjective morphisms of smooth proper schemes**: deduced from
`bbdg_proper_surjective_cohomology_retraction`. -/
@[megatheorem_corollary]
theorem injective_ellAdicPullback_of_smooth_proper_surjective
    {k : Type u} [Field k] [Finite k] {X Y : Scheme.{u}}
    {a : X ⟶ Spec (.of k)} {b : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ b = a)
    [IsProper a] [IsProper b] [Smooth a] [Smooth b]
    (hsurj : Function.Surjective f)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) (n : ℕ) :
    Function.Injective ((geometricBaseChangeMap f hf).ellAdicCohomologyAlgClosedPullback ℓ n) := by
  obtain ⟨r, hret, _⟩ := bbdg_proper_surjective_cohomology_retraction f hf hsurj ℓ hℓ n
  exact Function.LeftInverse.injective fun y ↦ LinearMap.congr_fun hret y

/-- **Betti-number monotonicity for surjective morphisms of smooth proper schemes**:
`dim H^n(Y_{k̄}, Q̄_ℓ) ≤ dim H^n(X_{k̄}, Q̄_ℓ)` in every degree `n : ℕ`. -/
@[megatheorem_corollary]
theorem finrank_ellAdicCohomology_le_of_smooth_proper_surjective
    {k : Type u} [Field k] [Finite k] {X Y : Scheme.{u}}
    {a : X ⟶ Spec (.of k)} {b : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ b = a)
    [IsProper a] [IsProper b] [Smooth a] [Smooth b]
    (hsurj : Function.Surjective f)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
    (ι : AlgebraicClosure ℚ_[ℓ] →+* ℂ) (n : ℕ) :
    Module.finrank (AlgebraicClosure ℚ_[ℓ])
      ((geometricBaseChange b).EllAdicCohomologyAlgClosed ℓ n) ≤
    Module.finrank (AlgebraicClosure ℚ_[ℓ])
      ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ n) := by
  have : FiniteDimensional (AlgebraicClosure ℚ_[ℓ])
      ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ n) :=
    (deligne_weil_purity_smooth_proper a ℓ hℓ ι n).1
  exact LinearMap.finrank_le_finrank_of_injective
    (injective_ellAdicPullback_of_smooth_proper_surjective f hf hsurj ℓ hℓ n)

/-- **Frobenius-equivariant pure weight-`n` direct-sum decomposition**: for any surjective morphism
`f : X ⟶ Y` between smooth proper `k`-schemes, `H^n(X_{k̄}, Q̄_ℓ)` splits Frobenius-equivariantly as
`H^n(Y_{k̄}, Q̄_ℓ) ⊕ W` where `W` is `ι`-punctually pure of weight `n` and Betti numbers add. -/
@[megatheorem_corollary]
theorem exists_frobenius_pure_direct_sum_of_smooth_proper_surjective
    {k : Type u} [Field k] [Finite k] {X Y : Scheme.{u}}
    {a : X ⟶ Spec (.of k)} {b : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ b = a)
    [IsProper a] [IsProper b] [Smooth a] [Smooth b]
    (hsurj : Function.Surjective f)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
    (ι : AlgebraicClosure ℚ_[ℓ] →+* ℂ) (n : ℕ) :
    ∃ (W : Submodule (AlgebraicClosure ℚ_[ℓ])
        ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ n))
      (hW : ∀ w ∈ W, geometricFrobeniusEnd a ℓ n w ∈ W)
      (e : (geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ n ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
        (geometricBaseChange b).EllAdicCohomologyAlgClosed ℓ n × W),
      e.toLinearMap.comp (geometricFrobeniusEnd a ℓ n) =
        (LinearMap.prodMap (geometricFrobeniusEnd b ℓ n)
          ((geometricFrobeniusEnd a ℓ n).restrict hW)).comp e.toLinearMap ∧
      Module.End.IsIotaPunctuallyPure ι (Nat.card k) 1 (n : ℤ)
        ((geometricFrobeniusEnd a ℓ n).restrict hW) ∧
      Module.finrank (AlgebraicClosure ℚ_[ℓ])
          ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ n) =
        Module.finrank (AlgebraicClosure ℚ_[ℓ])
            ((geometricBaseChange b).EllAdicCohomologyAlgClosed ℓ n) +
          Module.finrank (AlgebraicClosure ℚ_[ℓ]) W := by
  obtain ⟨r, hret, hrF⟩ := bbdg_proper_surjective_cohomology_retraction f hf hsurj ℓ hℓ n
  obtain ⟨hfinX, hpX⟩ := deligne_weil_purity_smooth_proper a ℓ hℓ ι n
  obtain ⟨hfinY, _⟩ := deligne_weil_purity_smooth_proper b ℓ hℓ ι n
  let i := (geometricBaseChangeMap f hf).ellAdicCohomologyAlgClosedPullback ℓ n
  have hiF := ellAdicCohomologyAlgClosedPullback_comm_geometricFrobeniusEnd f hf ℓ n
  have hW := ker_invariant_of_intertwine hrF
  let e := splitEquivOfRetraction i r hret
  refine ⟨LinearMap.ker r, hW, e, ?_, ?_, ?_⟩
  · apply LinearMap.ext; intro u
    have hru : r (geometricFrobeniusEnd a ℓ n u) = geometricFrobeniusEnd b ℓ n (r u) :=
      LinearMap.congr_fun hrF u
    have hiFV : i (geometricFrobeniusEnd b ℓ n (r u)) = geometricFrobeniusEnd a ℓ n (i (r u)) :=
      LinearMap.congr_fun hiF (r u)
    refine Prod.ext hru (Subtype.ext ?_)
    change geometricFrobeniusEnd a ℓ n u - i (r (geometricFrobeniusEnd a ℓ n u)) =
      geometricFrobeniusEnd a ℓ n (u - i (r u))
    rw [hru, hiFV, map_sub]
  · rw [Module.End.isIotaPunctuallyPure_iff] at hpX ⊢
    exact fun α hα ↦ hpX α (hasEigenvalue_of_submodule_restrict hW hα)
  · rw [LinearEquiv.finrank_eq e, Module.finrank_prod]

end BBDGCorollaries

section BaseCaseAndSharpness

/-- **Unmarked Base Case (under standard Lean axioms)**: any `k`-morphism `f : X ⟶ Y` admitting a
`k`-section `s : Y ⟶ X` (`s ≫ f = 𝟙 Y`) satisfies both the Frobenius-equivariant retraction and
surjectivity unconditionally (instantiated e.g. by `projectiveSpace k d ↘ Spec (.of k)` via
`PaperLib.AlgebraicGeometry.projectiveSpaceOriginSection k d`). -/
theorem bbdg_retraction_of_split_epi
    {k : Type u} [Field k] [Finite k] {X Y : Scheme.{u}}
    {a : X ⟶ Spec (.of k)} {b : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ b = a) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y)
    (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    Function.Surjective f ∧
      ∃ r : (geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ n →ₗ[AlgebraicClosure ℚ_[ℓ]]
            (geometricBaseChange b).EllAdicCohomologyAlgClosed ℓ n,
        r.comp ((geometricBaseChangeMap f hf).ellAdicCohomologyAlgClosedPullback ℓ n) =
          LinearMap.id ∧
        r.comp (geometricFrobeniusEnd a ℓ n) = (geometricFrobeniusEnd b ℓ n).comp r := by
  have hs_over : s ≫ a = b := by rw [← hf, ← Category.assoc, hs, Category.id_comp]
  let r := (geometricBaseChangeMap s hs_over).ellAdicCohomologyAlgClosedPullback ℓ n
  have hcomp_id :
      geometricBaseChangeMap s hs_over ≫ geometricBaseChangeMap f hf =
        𝟙 (geometricBaseChange b) := by
    rw [← geometricBaseChangeMap_comp, ← geometricBaseChangeMap_id b]; congr 1
  refine ⟨fun y ↦ ⟨s y, congrArg (fun g : Y ⟶ Y ↦ g y) hs⟩, r, ?_,
    ellAdicCohomologyAlgClosedPullback_comm_geometricFrobeniusEnd s hs_over ℓ n⟩
  dsimp only [r]
  rw [← Scheme.Hom.ellAdicCohomologyAlgClosedPullback_comp, hcomp_id,
    Scheme.Hom.ellAdicCohomologyAlgClosedPullback_id]

/-- **Unmarked Sharpness Counterexample (under standard Lean axioms)**: dropping the surjectivity
hypothesis `Function.Surjective f` in `bbdg_proper_surjective_cohomology_retraction` falsifies both
pullback injectivity and retraction existence in degree `0` for `emptyToSpec k`, even though both
source and target are smooth and proper over `Spec (.of k)`. -/
theorem bbdg_retraction_sharpness_empty_not_surjective
    (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime] :
    IsProper (emptyToSpec k) ∧ Smooth (emptyToSpec k) ∧ ¬ Function.Surjective (emptyToSpec k) ∧
      ¬ Function.Injective ((geometricBaseChangeMap (emptyToSpec k)
          (Category.comp_id (emptyToSpec k))).ellAdicCohomologyAlgClosedPullback ℓ 0) ∧
      ¬ ∃ r : (geometricBaseChange (emptyToSpec k)).EllAdicCohomologyAlgClosed ℓ 0
            →ₗ[AlgebraicClosure ℚ_[ℓ]]
          (geometricBaseChange (𝟙 (Spec (.of k)))).EllAdicCohomologyAlgClosed ℓ 0,
        r.comp ((geometricBaseChangeMap (emptyToSpec k)
          (Category.comp_id (emptyToSpec k))).ellAdicCohomologyAlgClosedPullback ℓ 0) =
            LinearMap.id := by
  obtain ⟨hp, hs, hns, hnr⟩ :=
    not_exists_retraction_emptyToSpec_zero k ℓ
  refine ⟨hp, hs, hns, fun hinj ↦ hnr ?_, hnr⟩
  have hdim := finrank_ellAdicCohomologyAlgClosed_zero_spec_field k ℓ
  have hsub : Subsingleton ((geometricBaseChange (emptyToSpec k)).EllAdicCohomologyAlgClosed ℓ 0) :=
    by
      have hEmpty : IsEmpty (Spec (.of PUnit.{u + 1})) :=
        ⟨fun x ↦ x.asIdeal.ne_top_iff_one.mp x.isPrime.ne_top
          (Subsingleton.elim (1 : PUnit.{u + 1}) 0 ▸ x.asIdeal.zero_mem)⟩
      have : IsEmpty (geometricBaseChange (emptyToSpec k)) :=
        ⟨fun x ↦ hEmpty.false ((pullback.fst (emptyToSpec k)
          (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))) x)⟩
      infer_instance
  have : Subsingleton
      ((geometricBaseChange (𝟙 (Spec (.of k)))).EllAdicCohomologyAlgClosed ℓ 0) :=
    hinj.subsingleton
  have h0 : Module.finrank (AlgebraicClosure ℚ_[ℓ])
      ((geometricBaseChange (𝟙 (Spec (.of k)))).EllAdicCohomologyAlgClosed ℓ 0) = 0 :=
    Module.finrank_zero_of_subsingleton
  omega

end BaseCaseAndSharpness

end PaperLib.AlgebraicGeometry

end AlgebraicGeometryBBDG
