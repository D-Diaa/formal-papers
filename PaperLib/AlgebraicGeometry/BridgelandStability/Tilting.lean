module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.AbelianHeart.Basic
public import PaperLib.AlgebraicGeometry.PerverseSheaves.AbelianHeart.Cohomology
public import PaperLib.AlgebraicGeometry.PerverseSheaves.AbelianHeart.Functoriality
public import PaperLib.AlgebraicGeometry.Stability.CentralCharge
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.TorsionTheory.Basic
public import TauCeti.CategoryTheory.GradedObject

/-!
# Torsion Decompositions, Happel–Reiten–Smalø Tilting, and Polishchuk's Involution
Short-exact torsion decompositions in abelian categories, Happel–Reiten–Smalø tilting of
`t`-structures on triangulated categories, Polishchuk's involutive double-tilt theorem, and
Bridgeland slicing phase-cut tilting.
1. **Torsion decompositions and functorial uniqueness (`CategoryTheory.Abelian`)**:
   `TorsionDecomposition T F X` and `HasTorsionDecomposition T F` characterize `TorsionTheory T F`
   by `Hom(T, F) = 0` and yield functorial, uniquely isomorphic torsion and torsion-free pieces.
2. **Happel–Reiten–Smalø tilted `t`-structures (`CategoryTheory.Triangulated.TStructure`)**:
   Given `hTF : TorsionTheory T F` with `[HasTorsionDecomposition T F]` in the heart of `t`,
   `t.hrsTilt hTF` constructs `(t.hrsLE T, t.hrsGE F)` via two octahedral cones, proves sandwiching
   inclusions, preserves `minus`, `plus`, and `bounded`, and lifts `(-1, 0)`-truncation triangles
   to short exact extension sequences in `(t.hrsTilt hTF).heart.FullSubcategory`.
3. **Polishchuk's involution and slicing phase-cut tilting**:
   Using `TStructure.ext_of_le` and `TStructure.shift`, tilting `t.hrsTilt hTF` at
   `(t.hrsDualTorsion hTF, t.hrsDualTorsionFree hTF)` recovers `t.shift 1`, and for `P : Slicing D`
   and `θ ∈ Set.Icc 0 1`, tilting `P.tStructure 0` at `(P.heartTorsion θ, P.heartTorsionFree θ)`
   recovers `P.tStructure θ`.
4. **Authentic nontrivial witnesses**:
   Split-coordinate torsion theories and non-torsion negative witnesses on
   `GradedObject Bool (FGModuleCat.{0} ℚ)` and phase-cut heart rotation on
   `boundedDerivedAddCommGrpSlicing`.

## Main declarations
- `CategoryTheory.Abelian.TorsionDecomposition`, `CategoryTheory.Abelian.HasTorsionDecomposition`,
  `CategoryTheory.Abelian.torsionTheory_iff_hom_eq_zero`,
  `CategoryTheory.Abelian.TorsionDecomposition.torsionMap`,
  `CategoryTheory.Abelian.TorsionDecomposition.torsionFreeMap`,
  `CategoryTheory.Abelian.TorsionDecomposition.torsionIso`,
  `CategoryTheory.Abelian.TorsionDecomposition.torsionFreeIso`.
- `CategoryTheory.Triangulated.TStructure.hrsLE`, `CategoryTheory.Triangulated.TStructure.hrsGE`,
  `CategoryTheory.Triangulated.TStructure.hrsTilt`,
  `CategoryTheory.Triangulated.TStructure.hrsTilt_minus`,
  `CategoryTheory.Triangulated.TStructure.hrsTilt_plus`,
  `CategoryTheory.Triangulated.TStructure.hrsTilt_bounded`,
  `CategoryTheory.Triangulated.TStructure.mem_hrsTilt_heart_iff`,
  `CategoryTheory.Triangulated.TStructure.hrsTiltHeartExtShortExact`.
- `CategoryTheory.Triangulated.TStructure.ext_of_le`,
  `CategoryTheory.Triangulated.TStructure.shift`,
  `CategoryTheory.Triangulated.TStructure.isNonDegenerate_shift`,
  `CategoryTheory.Triangulated.TStructure.tExact_shift`,
  `CategoryTheory.Triangulated.TStructure.hrsDualTorsion`,
  `CategoryTheory.Triangulated.TStructure.hrsDualTorsionFree`,
  `CategoryTheory.Triangulated.TStructure.hrsTilt_hrsDual`.
- `CategoryTheory.Triangulated.Slicing.heartTorsion`,
  `CategoryTheory.Triangulated.Slicing.heartTorsionFree`,
  `CategoryTheory.Triangulated.Slicing.hrsTilt_tStructure_zero`.
- `CategoryTheory.Abelian.torsionTheory_gradedBool_witness`,
  `CategoryTheory.Triangulated.Slicing.boundedDerivedAddCommGrpSlicing_tilt_witness`.
-/

@[expose] public section
universe v u

open CategoryTheory Category Limits Pretriangulated Triangulated ZeroObject Preadditive

namespace CategoryTheory.Abelian

/-! ### Torsion decompositions and functorial uniqueness in abelian categories -/

section TorsionDecomposition

variable {A : Type u} [Category.{v} A] [Abelian A]
/-- A torsion decomposition of `X : A` with respect to `(T, F)` packages `torsion ∈ T`,
`torsionFree ∈ F`, and a short exact sequence `0 ⟶ torsion ⟶ X ⟶ torsionFree ⟶ 0`. -/
structure TorsionDecomposition (T F : ObjectProperty A) (X : A) where
  /-- The torsion subobject `T_X` of `X`. -/
  torsion : A
  /-- The torsion-free quotient `F_X` of `X`. -/
  torsionFree : A
  /-- Membership `T_X ∈ T`. -/
  torsion_mem : T torsion
  /-- Membership `F_X ∈ F`. -/
  torsionFree_mem : F torsionFree
  /-- The monomorphism `T_X ⟶ X`. -/
  ι : torsion ⟶ X
  /-- The epimorphism `X ⟶ F_X`. -/
  π : X ⟶ torsionFree
  /-- Vanishing of `ι ≫ π = 0`. -/
  comp_eq_zero : ι ≫ π = 0 := by cat_disch
  /-- Short exactness of `0 ⟶ torsion ⟶ X ⟶ torsionFree ⟶ 0`. -/
  shortExact : (ShortComplex.mk ι π comp_eq_zero).ShortExact

/-- A pair `(T, F)` admits torsion decompositions if every `X : A` has a
`TorsionDecomposition T F X`. -/
@[mk_iff] class HasTorsionDecomposition (T F : ObjectProperty A)
  : Prop where
  /-- Existence of a short-exact torsion decomposition for every object `X : A`. -/
  exists_decomposition (X : A) : Nonempty (TorsionDecomposition T F X)

/-- Canonical chosen torsion decomposition of `X : A` under `[HasTorsionDecomposition T F]`. -/
noncomputable def TorsionDecomposition.of (T F : ObjectProperty A) [HasTorsionDecomposition T F]
    (X : A) : TorsionDecomposition T F X :=
  (HasTorsionDecomposition.exists_decomposition (T := T) (F := F) X).some

/-- **Orthogonal characterization of torsion theories with decompositions**: for isomorphism-closed
`T, F` admitting torsion decompositions, `TorsionTheory T F` holds iff every morphism from `T` to
`F` vanishes. -/
theorem torsionTheory_iff_hom_eq_zero (T F : ObjectProperty A)
    [T.IsClosedUnderIsomorphisms] [F.IsClosedUnderIsomorphisms] [HasTorsionDecomposition T F] :
    TorsionTheory T F ↔ ∀ ⦃X Y : A⦄, T X → F Y → ∀ f : X ⟶ Y, f = 0 := by
  refine ⟨fun hTF X Y hT hF f ↦ (hTF.torsion_iff X).1 hT f hF, fun hHom ↦ ?_⟩
  refine ⟨le_antisymm (fun X hX ↦ ?_) fun X hT Y f hF ↦ hHom hT hF f,
    le_antisymm (fun Y hY ↦ ?_) fun Y hF X f hT ↦ hHom hT hF f⟩
  · obtain ⟨D⟩ := HasTorsionDecomposition.exists_decomposition (T := T) (F := F) X
    have hZF : IsZero D.torsionFree := by
      have := D.shortExact.epi_g
      rw [IsZero.iff_id_eq_zero, ← cancel_epi D.π, comp_id, hX D.π D.torsionFree_mem, comp_zero]
    have : IsIso D.ι := D.shortExact.isIso_f_iff.2 hZF
    exact T.prop_of_iso (asIso D.ι) D.torsion_mem
  · obtain ⟨D⟩ := HasTorsionDecomposition.exists_decomposition (T := T) (F := F) Y
    have hZT : IsZero D.torsion := by
      have := D.shortExact.mono_f
      rw [IsZero.iff_id_eq_zero, ← cancel_mono D.ι, id_comp, hY D.ι D.torsion_mem, zero_comp]
    have : IsIso D.π := D.shortExact.isIso_g_iff.2 hZT
    exact F.prop_of_iso (asIso D.π).symm D.torsionFree_mem

namespace TorsionDecomposition

variable {T F : ObjectProperty A}
/-- Every `D : TorsionDecomposition T F X` has monomorphic `D.ι`. -/
instance instMonoι {X : A} (D : TorsionDecomposition T F X) : Mono D.ι := D.shortExact.mono_f

/-- Every `D : TorsionDecomposition T F X` has epimorphic `D.π`. -/
instance instEpiπ {X : A} (D : TorsionDecomposition T F X) : Epi D.π := D.shortExact.epi_g

/-- The composite `D.ι ≫ D.π` of the torsion inclusion and torsion-free quotient vanishes. -/
@[reassoc (attr := simp, grind =)]
lemma ι_comp_π {X : A} (D : TorsionDecomposition T F X) : D.ι ≫ D.π = 0 := D.comp_eq_zero

/-- Under Hom-orthogonality `Hom(T, F) = 0`, any `f : X ⟶ Y` restricts uniquely to
`fT : D₁.torsion ⟶ D₂.torsion` with `fT ≫ D₂.ι = D₁.ι ≫ f`. -/
theorem existsUnique_torsionMap_of_hom_eq_zero
    (hHom : ∀ ⦃U V : A⦄, T U → F V → ∀ g : U ⟶ V, g = 0)
    {X Y : A} (D₁ : TorsionDecomposition T F X) (D₂ : TorsionDecomposition T F Y) (f : X ⟶ Y) :
    ∃! fT : D₁.torsion ⟶ D₂.torsion, fT ≫ D₂.ι = D₁.ι ≫ f := by
  have hw : (D₁.ι ≫ f) ≫ D₂.π = 0 := by
    rw [assoc]; exact hHom D₁.torsion_mem D₂.torsionFree_mem (D₁.ι ≫ f ≫ D₂.π)
  obtain ⟨fT, hfT⟩ := KernelFork.IsLimit.lift' D₂.shortExact.fIsKernel (D₁.ι ≫ f) hw
  exact ⟨fT, hfT, fun g hg ↦ (cancel_mono D₂.ι).1 (hg.trans hfT.symm)⟩

/-- Under Hom-orthogonality `Hom(T, F) = 0`, any `f : X ⟶ Y` descends uniquely to
`fF : D₁.torsionFree ⟶ D₂.torsionFree` with `D₁.π ≫ fF = f ≫ D₂.π`. -/
theorem existsUnique_torsionFreeMap_of_hom_eq_zero
    (hHom : ∀ ⦃U V : A⦄, T U → F V → ∀ g : U ⟶ V, g = 0)
    {X Y : A} (D₁ : TorsionDecomposition T F X) (D₂ : TorsionDecomposition T F Y) (f : X ⟶ Y) :
    ∃! fF : D₁.torsionFree ⟶ D₂.torsionFree, D₁.π ≫ fF = f ≫ D₂.π := by
  have hw : D₁.ι ≫ (f ≫ D₂.π) = 0 := hHom D₁.torsion_mem D₂.torsionFree_mem (D₁.ι ≫ f ≫ D₂.π)
  obtain ⟨fF, hfF⟩ := CokernelCofork.IsColimit.desc' D₁.shortExact.gIsCokernel (f ≫ D₂.π) hw
  exact ⟨fF, hfF, fun g hg ↦ (cancel_epi D₁.π).1 (hg.trans hfF.symm)⟩

/-- Unique existence of the induced torsion morphism for a `TorsionTheory T F`. -/
theorem existsUnique_torsionMap (hTF : TorsionTheory T F)
    {X Y : A} (D₁ : TorsionDecomposition T F X) (D₂ : TorsionDecomposition T F Y) (f : X ⟶ Y) :
    ∃! fT : D₁.torsion ⟶ D₂.torsion, fT ≫ D₂.ι = D₁.ι ≫ f :=
  existsUnique_torsionMap_of_hom_eq_zero (fun U _ hU hV g ↦ (hTF.torsion_iff U).1 hU g hV) D₁ D₂ f

/-- Unique existence of the induced torsion-free morphism for a `TorsionTheory T F`. -/
theorem existsUnique_torsionFreeMap (hTF : TorsionTheory T F)
    {X Y : A} (D₁ : TorsionDecomposition T F X) (D₂ : TorsionDecomposition T F Y) (f : X ⟶ Y) :
    ∃! fF : D₁.torsionFree ⟶ D₂.torsionFree, D₁.π ≫ fF = f ≫ D₂.π :=
  existsUnique_torsionFreeMap_of_hom_eq_zero
    (fun U _ hU hV g ↦ (hTF.torsion_iff U).1 hU g hV) D₁ D₂ f

/-- The canonical morphism `D₁.torsion ⟶ D₂.torsion` induced by `f : X ⟶ Y`. -/
noncomputable def torsionMap (hTF : TorsionTheory T F)
    {X Y : A} (D₁ : TorsionDecomposition T F X) (D₂ : TorsionDecomposition T F Y) (f : X ⟶ Y) :
    D₁.torsion ⟶ D₂.torsion :=
  (existsUnique_torsionMap hTF D₁ D₂ f).choose

/-- The canonical morphism `D₁.torsionFree ⟶ D₂.torsionFree` induced by `f : X ⟶ Y`. -/
noncomputable def torsionFreeMap (hTF : TorsionTheory T F)
    {X Y : A} (D₁ : TorsionDecomposition T F X) (D₂ : TorsionDecomposition T F Y) (f : X ⟶ Y) :
    D₁.torsionFree ⟶ D₂.torsionFree :=
  (existsUnique_torsionFreeMap hTF D₁ D₂ f).choose

/-- Naturality square `torsionMap hTF D₁ D₂ f ≫ D₂.ι = D₁.ι ≫ f` for `torsionMap`. -/
@[reassoc (attr := simp, grind =)] lemma torsionMap_ι (hTF : TorsionTheory T F)
    {X Y : A} (D₁ : TorsionDecomposition T F X) (D₂ : TorsionDecomposition T F Y) (f : X ⟶ Y) :
    torsionMap hTF D₁ D₂ f ≫ D₂.ι = D₁.ι ≫ f :=
  (existsUnique_torsionMap hTF D₁ D₂ f).choose_spec.1

/-- Naturality square `D₁.π ≫ torsionFreeMap hTF D₁ D₂ f = f ≫ D₂.π` for `torsionFreeMap`. -/
@[reassoc (attr := simp, grind =)] lemma π_torsionFreeMap (hTF : TorsionTheory T F)
    {X Y : A} (D₁ : TorsionDecomposition T F X) (D₂ : TorsionDecomposition T F Y) (f : X ⟶ Y) :
    D₁.π ≫ torsionFreeMap hTF D₁ D₂ f = f ≫ D₂.π :=
  (existsUnique_torsionFreeMap hTF D₁ D₂ f).choose_spec.1

/-- Uniqueness characterization of `torsionMap`. -/
theorem eq_torsionMap_of_comm (hTF : TorsionTheory T F)
    {X Y : A} {D₁ : TorsionDecomposition T F X} {D₂ : TorsionDecomposition T F Y} {f : X ⟶ Y}
    {g : D₁.torsion ⟶ D₂.torsion} (hg : g ≫ D₂.ι = D₁.ι ≫ f) :
    g = torsionMap hTF D₁ D₂ f :=
  (existsUnique_torsionMap hTF D₁ D₂ f).choose_spec.2 g hg

/-- Uniqueness characterization of `torsionFreeMap`. -/
theorem eq_torsionFreeMap_of_comm (hTF : TorsionTheory T F)
    {X Y : A} {D₁ : TorsionDecomposition T F X} {D₂ : TorsionDecomposition T F Y} {f : X ⟶ Y}
    {g : D₁.torsionFree ⟶ D₂.torsionFree} (hg : D₁.π ≫ g = f ≫ D₂.π) :
    g = torsionFreeMap hTF D₁ D₂ f :=
  (existsUnique_torsionFreeMap hTF D₁ D₂ f).choose_spec.2 g hg

/-- The identity morphism induces the identity on `D.torsion`. -/
@[simp, grind =]
lemma torsionMap_id (hTF : TorsionTheory T F) {X : A} (D : TorsionDecomposition T F X) :
    torsionMap hTF D D (𝟙 X) = 𝟙 D.torsion :=
  (eq_torsionMap_of_comm hTF (by rw [id_comp, comp_id])).symm

/-- The identity morphism induces the identity on `D.torsionFree`. -/
@[simp, grind =]
lemma torsionFreeMap_id (hTF : TorsionTheory T F) {X : A} (D : TorsionDecomposition T F X) :
    torsionFreeMap hTF D D (𝟙 X) = 𝟙 D.torsionFree :=
  (eq_torsionFreeMap_of_comm hTF (by rw [comp_id, id_comp])).symm

/-- Functoriality of `torsionMap` under composition of morphisms. -/
theorem torsionMap_comp (hTF : TorsionTheory T F) {X Y Z : A}
    (D₁ : TorsionDecomposition T F X) (D₂ : TorsionDecomposition T F Y)
    (D₃ : TorsionDecomposition T F Z) (f : X ⟶ Y) (g : Y ⟶ Z) :
    torsionMap hTF D₁ D₃ (f ≫ g) = torsionMap hTF D₁ D₂ f ≫ torsionMap hTF D₂ D₃ g :=
  (eq_torsionMap_of_comm hTF (by rw [assoc, torsionMap_ι, torsionMap_ι_assoc])).symm

/-- Functoriality of `torsionFreeMap` under composition of morphisms. -/
theorem torsionFreeMap_comp (hTF : TorsionTheory T F) {X Y Z : A}
    (D₁ : TorsionDecomposition T F X) (D₂ : TorsionDecomposition T F Y)
    (D₃ : TorsionDecomposition T F Z) (f : X ⟶ Y) (g : Y ⟶ Z) :
    torsionFreeMap hTF D₁ D₃ (f ≫ g) =
      torsionFreeMap hTF D₁ D₂ f ≫ torsionFreeMap hTF D₂ D₃ g :=
  (eq_torsionFreeMap_of_comm hTF (by rw [π_torsionFreeMap_assoc, π_torsionFreeMap, assoc])).symm

/-- Canonical compatible isomorphism `D₁.torsion ≅ D₂.torsion` between any two torsion
decompositions of `X : A` under `hTF : TorsionTheory T F`. -/
@[simps] noncomputable def torsionIso (hTF : TorsionTheory T F) {X : A}
    (D₁ D₂ : TorsionDecomposition T F X) : D₁.torsion ≅ D₂.torsion where
  hom := torsionMap hTF D₁ D₂ (𝟙 X)
  inv := torsionMap hTF D₂ D₁ (𝟙 X)
  hom_inv_id := by rw [← torsionMap_comp, id_comp, torsionMap_id]
  inv_hom_id := by rw [← torsionMap_comp, id_comp, torsionMap_id]

/-- Canonical compatible isomorphism `D₁.torsionFree ≅ D₂.torsionFree` between any two torsion
decompositions of `X : A` under `hTF : TorsionTheory T F`. -/
@[simps] noncomputable def torsionFreeIso (hTF : TorsionTheory T F) {X : A}
    (D₁ D₂ : TorsionDecomposition T F X) : D₁.torsionFree ≅ D₂.torsionFree where
  hom := torsionFreeMap hTF D₁ D₂ (𝟙 X)
  inv := torsionFreeMap hTF D₂ D₁ (𝟙 X)
  hom_inv_id := by rw [← torsionFreeMap_comp, id_comp, torsionFreeMap_id]
  inv_hom_id := by rw [← torsionFreeMap_comp, id_comp, torsionFreeMap_id]

/-- Compatibility of `(torsionIso hTF D₁ D₂).hom` with the torsion inclusions. -/
@[reassoc (attr := grind =)]
lemma torsionIso_hom_ι (hTF : TorsionTheory T F) {X : A} (D₁ D₂ : TorsionDecomposition T F X) :
    (torsionIso hTF D₁ D₂).hom ≫ D₂.ι = D₁.ι := by simp

/-- Compatibility of `(torsionIso hTF D₁ D₂).inv` with the torsion inclusions. -/
@[reassoc (attr := grind =)]
lemma torsionIso_inv_ι (hTF : TorsionTheory T F) {X : A} (D₁ D₂ : TorsionDecomposition T F X) :
    (torsionIso hTF D₁ D₂).inv ≫ D₁.ι = D₂.ι := by simp

/-- Compatibility of `(torsionFreeIso hTF D₁ D₂).hom` with the torsion-free projections. -/
@[reassoc (attr := grind =)]
lemma π_torsionFreeIso_hom (hTF : TorsionTheory T F) {X : A} (D₁ D₂ : TorsionDecomposition T F X) :
    D₁.π ≫ (torsionFreeIso hTF D₁ D₂).hom = D₂.π := by simp

/-- Compatibility of `(torsionFreeIso hTF D₁ D₂).inv` with the torsion-free projections. -/
@[reassoc (attr := grind =)]
lemma π_torsionFreeIso_inv (hTF : TorsionTheory T F) {X : A} (D₁ D₂ : TorsionDecomposition T F X) :
    D₂.π ≫ (torsionFreeIso hTF D₁ D₂).inv = D₁.π := by simp

end TorsionDecomposition
end TorsionDecomposition
end CategoryTheory.Abelian

namespace CategoryTheory.Triangulated.TStructure

/-! ### Extensionality and integer shifting of `t`-structures -/

section Pretriangulated

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
/-- In any `t`-structure `t`, `t.ge n` equals `(t.le (n - 1)).rightOrthogonal`. -/
theorem ge_eq_rightOrthogonal (t : TStructure D) (n : ℤ) :
    t.ge n = (t.le (n - 1)).rightOrthogonal := by
  ext Y
  rw [t.ge_iff_isGE, t.isGE_iff_orthogonal (n - 1) n (by lia), ObjectProperty.rightOrthogonal_iff]
  exact ⟨fun h X f hX ↦ h X f ⟨hX⟩, fun h X f hX ↦ h f hX.le⟩

/-- In any `t`-structure `t`, `t.le n` equals `(t.ge (n + 1)).leftOrthogonal`. -/
theorem le_eq_leftOrthogonal (t : TStructure D) (n : ℤ) :
    t.le n = (t.ge (n + 1)).leftOrthogonal := by
  ext X
  rw [t.le_iff_isLE, t.isLE_iff_orthogonal n (n + 1) rfl, ObjectProperty.leftOrthogonal_iff]
  exact ⟨fun h Y f hY ↦ h Y f ⟨hY⟩, fun h Y f hY ↦ h f hY.ge⟩

/-- **Extensionality of `t`-structures by aisles**: `t₁.le = t₂.le → t₁ = t₂`. -/
theorem ext_of_le {t₁ t₂ : TStructure D} (h : t₁.le = t₂.le) : t₁ = t₂ := by
  have hge : t₁.ge = t₂.ge := funext fun n ↦ by
    rw [t₁.ge_eq_rightOrthogonal n, t₂.ge_eq_rightOrthogonal n, h]
  cases t₁; cases t₂; subst h; subst hge; rfl

/-- Two `t`-structures with the same degree-`0` aisle `t₁.le 0 = t₂.le 0` are equal. -/
theorem ext_of_le_zero {t₁ t₂ : TStructure D} (h : t₁.le 0 = t₂.le 0) : t₁ = t₂ :=
  ext_of_le <| funext fun n ↦ by rw [← t₁.shift_le n 0 n (by lia), ← t₂.shift_le n 0 n (by lia), h]

/-- The `k`-shifted `t`-structure `t⟦k⟧` with `(t.shift k).le n = t.le (n - k)` and
`(t.shift k).ge n = t.ge (n - k)`. -/
def shift (t : TStructure D) (k : ℤ) : TStructure D where
  le n := t.le (n - k)
  ge n := t.ge (n - k)
  le_shift n a n' h X hX := t.le_shift (n - k) a (n' - k) (by lia) X hX
  ge_shift n a n' h X hX := t.ge_shift (n - k) a (n' - k) (by lia) X hX
  zero' {_ _} f hX hY := t.zero_of_isLE_of_isGE f (0 - k) (1 - k) (by lia) ⟨hX⟩ ⟨hY⟩
  le_zero_le := t.le_monotone (by lia)
  ge_one_le := t.ge_antitone (by lia)
  exists_triangle_zero_one A := t.exists_triangle A (0 - k) (1 - k) (by lia)

/-- Degree-`n` aisle of the `k`-shifted `t`-structure `t.shift k`. -/
@[simp, grind =]
lemma shift_le_apply (t : TStructure D) (k n : ℤ) : (t.shift k).le n = t.le (n - k) := rfl

/-- Degree-`n` coaisle of the `k`-shifted `t`-structure `t.shift k`. -/
@[simp, grind =]
lemma shift_ge_apply (t : TStructure D) (k n : ℤ) : (t.shift k).ge n = t.ge (n - k) := rfl

/-- The heart of `t.shift k` equals `t.le (-k) ⊓ t.ge (-k)`. -/
@[simp, grind =]
lemma shift_heart (t : TStructure D) (k : ℤ) : (t.shift k).heart = t.le (-k) ⊓ t.ge (-k) := by
  ext X; simp [TStructure.heart]

/-- Shifting a `t`-structure by `0` leaves it unchanged. -/
@[simp, grind =]
lemma shift_zero (t : TStructure D) : t.shift 0 = t := ext_of_le <| funext fun n ↦ by simp

/-- Shifting a `t`-structure is additive in the shift degree. -/
@[simp, grind =] lemma shift_shift (t : TStructure D) (k₁ k₂ : ℤ) :
    (t.shift k₁).shift k₂ = t.shift (k₁ + k₂) :=
  ext_of_le <| funext fun n ↦ by simp [sub_sub, add_comm k₁ k₂]

/-- Non-degeneracy transfers from `t` to `t.shift k`. -/
theorem isNonDegenerate_shift {t : TStructure D} (ht : t.IsNonDegenerate) (k : ℤ) :
    (t.shift k).IsNonDegenerate :=
  ⟨fun X hX ↦ ht.isZero_of_forall_isLE fun n ↦ by
      have h : (t.shift k).IsLE X (n + k) := hX (n + k)
      rwa [← TStructure.le_iff_isLE, shift_le_apply, add_sub_cancel_right,
        TStructure.le_iff_isLE] at h,
    fun X hX ↦ ht.isZero_of_forall_isGE fun n ↦ by
      have h : (t.shift k).IsGE X (n + k) := hX (n + k)
      rwa [← TStructure.ge_iff_isGE, shift_ge_apply, add_sub_cancel_right,
        TStructure.ge_iff_isGE] at h⟩

/-- Every `t`-exact triangulated functor remains `t`-exact for shifted `t`-structures. -/
theorem tExact_shift {D₂ : Type*} [Category* D₂] [Preadditive D₂] [HasZeroObject D₂]
    [HasShift D₂ ℤ] [∀ n : ℤ, (shiftFunctor D₂ n).Additive] [Pretriangulated D₂]
    (F : D ⥤ D₂) [Functor.CommShift F ℤ] [F.IsTriangulated]
    (t₁ : TStructure D) (t₂ : TStructure D₂) [F.TExact t₁ t₂] (k : ℤ) :
    F.TExact (t₁.shift k) (t₂.shift k) :=
  ⟨Functor.RightTExact.mk F _ _ fun X hX ↦ by
      have hX' : t₁.IsLE X (0 - k) := by
        rwa [← TStructure.le_iff_isLE, shift_le_apply, TStructure.le_iff_isLE] at hX
      rw [← TStructure.le_iff_isLE, shift_le_apply, TStructure.le_iff_isLE]
      exact Functor.RightTExact.isLE_obj F t₁ t₂ X (0 - k),
    Functor.LeftTExact.mk F _ _ fun X hX ↦ by
      have hX' : t₁.IsGE X (0 - k) := by
        rwa [← TStructure.ge_iff_isGE, shift_ge_apply, TStructure.ge_iff_isGE] at hX
      rw [← TStructure.ge_iff_isGE, shift_ge_apply, TStructure.ge_iff_isGE]
      exact Functor.LeftTExact.isGE_obj F t₁ t₂ X (0 - k)⟩

end Pretriangulated

/-! ### Happel–Reiten–Smalø tilted `t`-structure and heart extension sequence -/

section HRSTilting

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  (t : TStructure D)
/-- The Happel–Reiten–Smalø tilted degree-`n` aisle `D^{≤ n}_♯ = {X ∈ D^{≤ n}_t | H^n_t(X) ∈ T}`. -/
def hrsLE (T : ObjectProperty t.heart.FullSubcategory) (n : ℤ) : ObjectProperty D :=
  fun X ↦ t.le n X ∧ T ((t.heartCohomology n).obj X)

/-- Definitional unfolding of `t.hrsLE T n X`. -/
lemma hrsLE_def (T : ObjectProperty t.heart.FullSubcategory) (n : ℤ) (X : D) :
    t.hrsLE T n X = (t.le n X ∧ T ((t.heartCohomology n).obj X)) := rfl

/-- Membership characterization for the tilted degree-`n` aisle `t.hrsLE T n`. -/
@[simp, grind =] lemma mem_hrsLE_iff (T : ObjectProperty t.heart.FullSubcategory) (n : ℤ) (X : D) :
    t.hrsLE T n X ↔ t.le n X ∧ T ((t.heartCohomology n).obj X) := Iff.rfl

/-- The Happel–Reiten–Smalø tilted degree-`n` coaisle
`D^{≥ n}_♯ = {X ∈ D^{≥ n - 1}_t | H^{n - 1}_t(X) ∈ F}`. -/
def hrsGE (F : ObjectProperty t.heart.FullSubcategory) (n : ℤ) : ObjectProperty D :=
  fun X ↦ t.ge (n - 1) X ∧ F ((t.heartCohomology (n - 1)).obj X)

/-- Definitional unfolding of `t.hrsGE F n X`. -/
lemma hrsGE_def (F : ObjectProperty t.heart.FullSubcategory) (n : ℤ) (X : D) :
    t.hrsGE F n X = (t.ge (n - 1) X ∧ F ((t.heartCohomology (n - 1)).obj X)) := rfl

/-- Membership characterization for the tilted degree-`n` coaisle `t.hrsGE F n`. -/
@[simp, grind =] lemma mem_hrsGE_iff (F : ObjectProperty t.heart.FullSubcategory) (n : ℤ) (X : D) :
    t.hrsGE F n X ↔ t.ge (n - 1) X ∧ F ((t.heartCohomology (n - 1)).obj X) := Iff.rfl

/-- `t.hrsLE T n` is closed under isomorphisms whenever `T` is. -/
instance instIsClosedUnderIsomorphismsHrsLE (T : ObjectProperty t.heart.FullSubcategory)
    [T.IsClosedUnderIsomorphisms] (n : ℤ) : (t.hrsLE T n).IsClosedUnderIsomorphisms where
  of_iso e hX := ⟨(t.le n).prop_of_iso e hX.1,
    T.prop_of_iso ((t.heartCohomology n).mapIso e) hX.2⟩

/-- `t.hrsGE F n` is closed under isomorphisms whenever `F` is. -/
instance instIsClosedUnderIsomorphismsHrsGE (F : ObjectProperty t.heart.FullSubcategory)
    [F.IsClosedUnderIsomorphisms] (n : ℤ) : (t.hrsGE F n).IsClosedUnderIsomorphisms where
  of_iso e hX := ⟨(t.ge (n - 1)).prop_of_iso e hX.1,
    F.prop_of_iso ((t.heartCohomology (n - 1)).mapIso e) hX.2⟩

/-- `t.hrsLE T n` contains zero objects whenever `T` is isomorphism-closed and contains zero. -/
instance instContainsZeroHrsLE (T : ObjectProperty t.heart.FullSubcategory)
    [T.IsClosedUnderIsomorphisms] [T.ContainsZero] (n : ℤ) : (t.hrsLE T n).ContainsZero where
  exists_zero := ⟨0, isZero_zero D, (t.le n).prop_zero,
    T.prop_of_isZero ((t.heartCohomology n).map_isZero (isZero_zero D))⟩

/-- `t.hrsGE F n` contains zero objects whenever `F` is isomorphism-closed and contains zero. -/
instance instContainsZeroHrsGE (F : ObjectProperty t.heart.FullSubcategory)
    [F.IsClosedUnderIsomorphisms] [F.ContainsZero] (n : ℤ) : (t.hrsGE F n).ContainsZero where
  exists_zero := ⟨0, isZero_zero D, (t.ge (n - 1)).prop_zero,
    F.prop_of_isZero ((t.heartCohomology (n - 1)).map_isZero (isZero_zero D))⟩

private noncomputable def heartCohomologyShiftIso (a n' n : ℤ) (h : a + n' = n) (X : D) :
    (t.heartCohomology n').obj (X⟦a⟧) ≅ (t.heartCohomology n).obj X :=
  t.heartCohomology₀.mapIso ((shiftFunctorAdd' D a n' n h).symm.app X)

private noncomputable def heartCohomologyZeroIso : t.heartCohomology 0 ≅ t.heartCohomology₀ :=
  Functor.isoWhiskerRight (shiftFunctorZero D ℤ) t.heartCohomology₀ ≪≫
    Functor.leftUnitor t.heartCohomology₀

private noncomputable def heartObjIsoZeroCohomology (U : t.heart.FullSubcategory) :
    (t.heartCohomology 0).obj U.obj ≅ U :=
  (heartCohomologyZeroIso t).app U.obj ≪≫ t.ιCompHeartCohomology₀Iso.app U

private lemma le_pred_le_hrsLE (T : ObjectProperty t.heart.FullSubcategory)
    [T.IsClosedUnderIsomorphisms] [T.ContainsZero] (n : ℤ) : t.le (n - 1) ≤ t.hrsLE T n :=
  fun X hX ↦
    have : t.IsLE X (n - 1) := ⟨hX⟩
    have : t.IsLE (X⟦n⟧) (-1) := t.isLE_shift X (n - 1) n (-1) (by lia)
    ⟨t.le_monotone (by lia) X hX, T.prop_of_isZero (t.isZero_heartCohomology₀_obj_of_isLE (X⟦n⟧))⟩

private lemma ge_le_hrsGE (F : ObjectProperty t.heart.FullSubcategory)
    [F.IsClosedUnderIsomorphisms] [F.ContainsZero] (n : ℤ) : t.ge n ≤ t.hrsGE F n :=
  fun X hX ↦
    have : t.IsGE X n := ⟨hX⟩
    have : t.IsGE (X⟦n - 1⟧) 1 := t.isGE_shift X n (n - 1) 1 (by lia)
    ⟨t.ge_antitone (by lia) X hX,
      F.prop_of_isZero (t.isZero_heartCohomology₀_obj_of_isGE (X⟦n - 1⟧))⟩

private noncomputable def truncGEZeroIsoHeartCohomology (X : D) [t.IsLE X 0] :
    (t.truncGE 0).obj X ≅ t.heart.ι.obj ((t.heartCohomology 0).obj X) :=
  (t.truncGE 0).mapIso (asIso ((t.truncLEι 0).app X)).symm ≪≫
    (t.heartCohomology₀CompιIso.symm.app X) ≪≫
    t.heart.ι.mapIso ((heartCohomologyZeroIso t).symm.app X)

private noncomputable def truncLEZeroIsoOfIsGE (Y : D) [t.IsGE Y 0] :
    (t.truncLE 0).obj Y ≅ t.heart.ι.obj ((t.heartCohomology 0).obj Y) :=
  (t.truncLE 0).mapIso (asIso ((t.truncGEπ 0).app Y)) ≪≫
    (t.truncGELEIsoLEGE 0 0).symm.app Y ≪≫
    (t.heartCohomology₀CompιIso.symm.app Y) ≪≫
    t.heart.ι.mapIso ((heartCohomologyZeroIso t).symm.app Y)

private lemma hrsTilt_zero {T F : ObjectProperty t.heart.FullSubcategory}
    (hTF : Abelian.TorsionTheory T F) {X Y : D} (f : X ⟶ Y)
    (hX : t.hrsLE T 0 X) (hY : t.hrsGE F 1 Y) : f = 0 := by
  have : t.IsLE X 0 := ⟨hX.1⟩
  have : t.IsGE Y 0 := ⟨by simpa using hY.1⟩
  let f₁ : (t.truncGE 0).obj X ⟶ Y := t.descTruncGE f 0
  let f₀ : (t.truncGE 0).obj X ⟶ (t.truncLE 0).obj Y := t.liftTruncLE f₁ 0
  let eX := truncGEZeroIsoHeartCohomology t X
  let eY := truncLEZeroIsoOfIsGE t Y
  let gH : (t.heartCohomology 0).obj X ⟶ (t.heartCohomology 0).obj Y :=
    t.heart.fullyFaithfulι.preimage (eX.inv ≫ f₀ ≫ eY.hom)
  have hgH : gH = 0 := (hTF.torsion_iff _).1 hX.2 gH (by simpa using hY.2)
  have hf₀_zero : f₀ = 0 := by
    have hc := t.heart.ι.congr_map hgH
    rw [t.heart.fullyFaithfulι.map_preimage, t.heart.ι.map_zero] at hc
    rw [← cancel_epi eX.inv, ← cancel_mono eY.hom, comp_zero, zero_comp, assoc]; exact hc
  calc f = (t.truncGEπ 0).app X ≫ f₁ := (t.π_descTruncGE f 0).symm
    _ = (t.truncGEπ 0).app X ≫ f₀ ≫ (t.truncLEι 0).app Y := by rw [t.liftTruncLE_ι]
    _ = 0 := by rw [hf₀_zero, zero_comp, comp_zero]

private lemma hrsOcta₁ (B T₀ F₀ : D) (ιD : T₀ ⟶ (t.truncGE 0).obj B)
    (πD : (t.truncGE 0).obj B ⟶ F₀) (δD : F₀ ⟶ T₀⟦(1 : ℤ)⟧)
    (hΔD : Triangle.mk ιD πD δD ∈ distTriang D) :
    ∃ (X : D) (u₀ : X ⟶ B) (k₀ : F₀ ⟶ X⟦(1 : ℤ)⟧)
      (m₁ : (t.truncLT 0).obj B ⟶ X) (m₃ : X ⟶ T₀) (w : T₀ ⟶ ((t.truncLT 0).obj B)⟦(1 : ℤ)⟧),
      Triangle.mk u₀ ((t.truncGEπ 0).app B ≫ πD) k₀ ∈ distTriang D ∧
        Triangle.mk m₁ m₃ w ∈ distTriang D := by
  obtain ⟨X, u₀, k₀, hΔ₀⟩ := distinguished_cocone_triangle₁ ((t.truncGEπ 0).app B ≫ πD)
  let H₁ := someOctahedron' rfl (t.triangleLTGE_distinguished 0 B) hΔD hΔ₀
  exact ⟨X, u₀, k₀, H₁.m₁, H₁.m₃, _, hΔ₀, H₁.mem⟩

private lemma hrsOcta₂ (A X F₀ : D) (u₀ : X ⟶ (t.truncLE 0).obj A)
    (v₀ : (t.truncLE 0).obj A ⟶ F₀) (k₀ : F₀ ⟶ X⟦(1 : ℤ)⟧)
    (hΔ₀ : Triangle.mk u₀ v₀ k₀ ∈ distTriang D) :
    ∃ (Y : D) (gY : A ⟶ Y) (hY : Y ⟶ X⟦(1 : ℤ)⟧)
      (m₁ : F₀ ⟶ Y) (m₃ : Y ⟶ (t.truncGT 0).obj A) (w : (t.truncGT 0).obj A ⟶ F₀⟦(1 : ℤ)⟧),
      Triangle.mk (u₀ ≫ (t.truncLEι 0).app A) gY hY ∈ distTriang D ∧
        Triangle.mk m₁ m₃ w ∈ distTriang D := by
  obtain ⟨Y, gY, hY, hΔY⟩ := distinguished_cocone_triangle (u₀ ≫ (t.truncLEι 0).app A)
  let H₂ := someOctahedron rfl hΔ₀ (t.triangleLEGT_distinguished 0 A) hΔY
  exact ⟨Y, gY, hY, H₂.m₁, H₂.m₃, _, hΔY, H₂.mem⟩

private lemma isIso_heartCohomology_map_mor₂ {X₁ X₂ X₃ : D}
    {m₁ : X₁ ⟶ X₂} {m₃ : X₂ ⟶ X₃} {w : X₃ ⟶ X₁⟦(1 : ℤ)⟧}
    (hΔ : Triangle.mk m₁ m₃ w ∈ distTriang D) (n : ℤ) [t.IsLE X₁ (n - 1)] :
    IsIso ((t.heartCohomology n).map m₃) := by
  let Δ := Triangle.mk m₁ m₃ w
  have h1n : IsZero ((t.heartCohomology n).obj X₁) :=
    have : t.IsLE (X₁⟦n⟧) (-1) := t.isLE_shift X₁ (n - 1) n (-1) (by lia)
    t.isZero_heartCohomology₀_obj_of_isLE _
  have h1np : IsZero ((t.heartCohomology (n + 1)).obj X₁) :=
    have : t.IsLE (X₁⟦n + 1⟧) (-2) := t.isLE_shift X₁ (n - 1) (n + 1) (-2) (by lia)
    have : t.IsLE (X₁⟦n + 1⟧) (-1) := t.isLE_of_le _ (-2) (-1) (by lia)
    t.isZero_heartCohomology₀_obj_of_isLE _
  have : Mono ((t.heartCohomology n).map m₃) :=
    (t.heartCohomology₀.homologySequence_mono_shift_map_mor₂_iff Δ hΔ n).2 (h1n.eq_of_src _ _)
  have : Epi ((t.heartCohomology n).map m₃) :=
    (t.heartCohomology₀.homologySequence_epi_shift_map_mor₂_iff Δ hΔ n (n + 1) rfl).2
      (h1np.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

private lemma isIso_heartCohomology_map_mor₁ {X₁ X₂ X₃ : D}
    {m₁ : X₁ ⟶ X₂} {m₃ : X₂ ⟶ X₃} {w : X₃ ⟶ X₁⟦(1 : ℤ)⟧}
    (hΔ : Triangle.mk m₁ m₃ w ∈ distTriang D) (n : ℤ) [t.IsGE X₃ (n + 1)] :
    IsIso ((t.heartCohomology n).map m₁) := by
  let Δ := Triangle.mk m₁ m₃ w
  have h3nm : IsZero ((t.heartCohomology (n - 1)).obj X₃) :=
    have : t.IsGE (X₃⟦n - 1⟧) 2 := t.isGE_shift X₃ (n + 1) (n - 1) 2 (by lia)
    have : t.IsGE (X₃⟦n - 1⟧) 1 := t.isGE_of_ge _ 1 2 (by lia)
    t.isZero_heartCohomology₀_obj_of_isGE _
  have h3n : IsZero ((t.heartCohomology n).obj X₃) :=
    have : t.IsGE (X₃⟦n⟧) 1 := t.isGE_shift X₃ (n + 1) n 1 (by lia)
    t.isZero_heartCohomology₀_obj_of_isGE _
  have : Mono ((t.heartCohomology n).map m₁) :=
    (t.heartCohomology₀.homologySequence_mono_shift_map_mor₁_iff Δ hΔ (n - 1) n (by lia)).2
      (h3nm.eq_of_src _ _)
  have : Epi ((t.heartCohomology n).map m₁) :=
    (t.heartCohomology₀.homologySequence_epi_shift_map_mor₁_iff Δ hΔ n).2 (h3n.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

private lemma hrsTilt_exists_triangle {T F : ObjectProperty t.heart.FullSubcategory}
    [T.IsClosedUnderIsomorphisms] [F.IsClosedUnderIsomorphisms]
    [Abelian.HasTorsionDecomposition T F] (A : D) :
    ∃ (X Y : D) (_ : t.hrsLE T 0 X) (_ : t.hrsGE F 1 Y)
      (f : X ⟶ A) (g : A ⟶ Y) (h : Y ⟶ X⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang D := by
  let B := (t.truncLE 0).obj A
  let HB : t.heart.FullSubcategory := ⟨(t.truncGE 0).obj B,
    (t.mem_heart_iff _).2 ⟨inferInstance, inferInstance⟩⟩
  obtain ⟨decomp⟩ := Abelian.HasTorsionDecomposition.exists_decomposition (T := T) (F := F) HB
  obtain ⟨δD, hΔD⟩ := (t.heart_shortExact_iff_exists_distTriang
    (ShortComplex.mk decomp.ι decomp.π decomp.comp_eq_zero)).1 decomp.shortExact
  obtain ⟨X, u₀, k₀, m₁, m₃, w₁, hΔ₀, hmem₁⟩ :=
    hrsOcta₁ t B decomp.torsion.obj decomp.torsionFree.obj decomp.ι.hom decomp.π.hom δD hΔD
  have : t.IsLE ((t.truncLT 0).obj B) (0 - 1) := t.isLE_truncLT_obj B 0 (0 - 1) (by lia)
  have hX_le : t.IsLE X 0 := t.isLE₂ _ hmem₁ 0
    (t.isLE_of_le ((t.truncLT 0).obj B) (0 - 1) 0 (by lia))
    ((t.mem_heart_iff _).1 decomp.torsion.2).1
  have : IsIso ((t.heartCohomology 0).map m₃) := isIso_heartCohomology_map_mor₂ t hmem₁ 0
  have hX_memT : T ((t.heartCohomology 0).obj X) :=
    T.prop_of_iso
      (asIso ((t.heartCohomology 0).map m₃) ≪≫ heartObjIsoZeroCohomology t decomp.torsion).symm
      decomp.torsion_mem
  obtain ⟨Y, gY, hY, n₁, n₃, w₂, hΔY, hmem₂⟩ :=
    hrsOcta₂ t A X decomp.torsionFree.obj u₀ _ k₀ hΔ₀
  have : t.IsGE ((t.truncGT 0).obj A) (0 + 1) := t.isGE_truncGT_obj A 0 (0 + 1) (by lia)
  have hY_ge : t.IsGE Y 0 := t.isGE₂ _ hmem₂ 0
    ((t.mem_heart_iff _).1 decomp.torsionFree.2).2
    (t.isGE_of_ge ((t.truncGT 0).obj A) 0 (0 + 1) (by lia))
  have : IsIso ((t.heartCohomology 0).map n₁) := isIso_heartCohomology_map_mor₁ t hmem₂ 0
  have hY_memF : F ((t.heartCohomology (1 - 1)).obj Y) := by
    rw [sub_self]
    exact F.prop_of_iso
      ((heartObjIsoZeroCohomology t decomp.torsionFree).symm ≪≫
        asIso ((t.heartCohomology 0).map n₁))
      decomp.torsionFree_mem
  exact ⟨X, Y, ⟨hX_le.le, hX_memT⟩, ⟨by simpa using hY_ge.ge, hY_memF⟩,
    u₀ ≫ (t.truncLEι 0).app A, gY, hY, hΔY⟩

/-- **Happel–Reiten–Smalø Tilting Theorem**: given `hTF : TorsionTheory T F` admitting torsion
decompositions in `t.heart.FullSubcategory`, `(t.hrsLE T, t.hrsGE F)` is a `t`-structure on `D`. -/
noncomputable def hrsTilt {T F : ObjectProperty t.heart.FullSubcategory}
    (hTF : Abelian.TorsionTheory T F) [Abelian.HasTorsionDecomposition T F] : TStructure D where
  le := t.hrsLE T
  ge := t.hrsGE F
  le_isClosedUnderIsomorphisms _ := by
    let _ : T.IsClosedUnderIsomorphisms := hTF.leftOrthogonal_eq ▸ inferInstance; infer_instance
  ge_isClosedUnderIsomorphisms _ := by
    let _ : F.IsClosedUnderIsomorphisms := hTF.rightOrthogonal_eq ▸ inferInstance; infer_instance
  le_shift n a n' h X hX := by
    let _ : T.IsClosedUnderIsomorphisms := hTF.leftOrthogonal_eq ▸ inferInstance
    exact ⟨t.le_shift n a n' h X hX.1,
      T.prop_of_iso (heartCohomologyShiftIso t a n' n h X).symm hX.2⟩
  ge_shift n a n' h X hX := by
    let _ : F.IsClosedUnderIsomorphisms := hTF.rightOrthogonal_eq ▸ inferInstance
    exact ⟨t.ge_shift (n - 1) a (n' - 1) (by lia) X hX.1,
      F.prop_of_iso (heartCohomologyShiftIso t a (n' - 1) (n - 1) (by lia) X).symm hX.2⟩
  zero' {_ _} f hX hY := by exact hrsTilt_zero t hTF f hX hY
  le_zero_le X hX := by
    let _ : T.IsClosedUnderIsomorphisms := hTF.leftOrthogonal_eq ▸ inferInstance
    let _ : T.ContainsZero := hTF.leftOrthogonal_eq ▸ inferInstance
    exact le_pred_le_hrsLE t T 1 X (by simpa using hX.1)
  ge_one_le X hX := by
    let _ : F.IsClosedUnderIsomorphisms := hTF.rightOrthogonal_eq ▸ inferInstance
    let _ : F.ContainsZero := hTF.rightOrthogonal_eq ▸ inferInstance
    exact ge_le_hrsGE t F 0 X (by simpa using hX.1)
  exists_triangle_zero_one A := by
    let _ : T.IsClosedUnderIsomorphisms := hTF.leftOrthogonal_eq ▸ inferInstance
    let _ : F.IsClosedUnderIsomorphisms := hTF.rightOrthogonal_eq ▸ inferInstance
    exact hrsTilt_exists_triangle t A

/-- The degree-`n` aisle of `t.hrsTilt hTF` is `t.hrsLE T n`. -/
@[simp, grind =] lemma hrsTilt_le {T F : ObjectProperty t.heart.FullSubcategory}
    (hTF : Abelian.TorsionTheory T F) [Abelian.HasTorsionDecomposition T F] (n : ℤ) :
    (t.hrsTilt hTF).le n = t.hrsLE T n := rfl

/-- The degree-`n` coaisle of `t.hrsTilt hTF` is `t.hrsGE F n`. -/
@[simp, grind =] lemma hrsTilt_ge {T F : ObjectProperty t.heart.FullSubcategory}
    (hTF : Abelian.TorsionTheory T F) [Abelian.HasTorsionDecomposition T F] (n : ℤ) :
    (t.hrsTilt hTF).ge n = t.hrsGE F n := rfl

section TiltProperties

variable {T F : ObjectProperty t.heart.FullSubcategory}
  (hTF : Abelian.TorsionTheory T F) [Abelian.HasTorsionDecomposition T F]
/-- Lower aisle sandwiching inclusion `D^{≤ n - 1}_t ⊆ D^{≤ n}_♯`. -/
theorem le_pred_le_hrsTilt_le (n : ℤ) : t.le (n - 1) ≤ (t.hrsTilt hTF).le n :=
  let _ : T.IsClosedUnderIsomorphisms := hTF.leftOrthogonal_eq ▸ inferInstance
  let _ : T.ContainsZero := hTF.leftOrthogonal_eq ▸ inferInstance
  le_pred_le_hrsLE t T n

/-- Upper aisle sandwiching inclusion `D^{≤ n}_♯ ⊆ D^{≤ n}_t`. -/
theorem hrsTilt_le_le (n : ℤ) : (t.hrsTilt hTF).le n ≤ t.le n := fun _ hX ↦ hX.1

/-- Lower coaisle sandwiching inclusion `D^{≥ n}_t ⊆ D^{≥ n}_♯`. -/
theorem ge_le_hrsTilt_ge (n : ℤ) : t.ge n ≤ (t.hrsTilt hTF).ge n :=
  let _ : F.IsClosedUnderIsomorphisms := hTF.rightOrthogonal_eq ▸ inferInstance
  let _ : F.ContainsZero := hTF.rightOrthogonal_eq ▸ inferInstance
  ge_le_hrsGE t F n

/-- Upper coaisle sandwiching inclusion `D^{≥ n}_♯ ⊆ D^{≥ n - 1}_t`. -/
theorem hrsTilt_ge_le_pred (n : ℤ) : (t.hrsTilt hTF).ge n ≤ t.ge (n - 1) := fun _ hX ↦ hX.1

/-- Happel–Reiten–Smalø tilting preserves `D^-`. -/
@[simp, grind =] theorem hrsTilt_minus : (t.hrsTilt hTF).minus = t.minus := by
  ext X; exact ⟨fun ⟨n, hX⟩ ↦ ⟨n, ⟨t.hrsTilt_le_le hTF n X hX.le⟩⟩,
    fun ⟨n, hX⟩ ↦ ⟨n + 1, ⟨t.le_pred_le_hrsTilt_le hTF (n + 1) X (by simpa using hX.le)⟩⟩⟩

/-- Happel–Reiten–Smalø tilting preserves `D^+`. -/
@[simp, grind =] theorem hrsTilt_plus : (t.hrsTilt hTF).plus = t.plus := by
  ext X; exact ⟨fun ⟨n, hX⟩ ↦ ⟨n - 1, ⟨t.hrsTilt_ge_le_pred hTF n X hX.ge⟩⟩,
    fun ⟨n, hX⟩ ↦ ⟨n, ⟨t.ge_le_hrsTilt_ge hTF n X hX.ge⟩⟩⟩

/-- Happel–Reiten–Smalø tilting preserves `D^b`. -/
@[simp, grind =] theorem hrsTilt_bounded : (t.hrsTilt hTF).bounded = t.bounded := by
  change (t.hrsTilt hTF).plus ⊓ (t.hrsTilt hTF).minus = t.plus ⊓ t.minus
  rw [t.hrsTilt_plus hTF, t.hrsTilt_minus hTF]

/-- Characterization of `(t.hrsTilt hTF).heart`: `E ∈ D^{≥ -1}_t ∩ D^{≤ 0}_t`, `H^0_t(E) ∈ T`, and
`H^{-1}_t(E) ∈ F`. -/
theorem mem_hrsTilt_heart_iff (E : D) :
    (t.hrsTilt hTF).heart E ↔
      t.ge (-1) E ∧ t.le 0 E ∧
        T ((t.heartCohomology 0).obj E) ∧ F ((t.heartCohomology (-1)).obj E) := by
  rw [(t.hrsTilt hTF).mem_heart_iff, ← (t.hrsTilt hTF).le_iff_isLE, ← (t.hrsTilt hTF).ge_iff_isGE,
    hrsTilt_le, hrsTilt_ge, mem_hrsLE_iff, mem_hrsGE_iff, zero_sub]
  tauto

/-- For `E` in `(t.hrsTilt hTF).heart`, `(t.truncLE (-1)).obj E` lies in `(t.hrsTilt hTF).heart`. -/
theorem truncLE_neg_one_mem_hrsTilt_heart {E : D} (hE : (t.hrsTilt hTF).heart E) :
    (t.hrsTilt hTF).heart ((t.truncLE (-1)).obj E) := by
  obtain ⟨hge, _, _, hF⟩ := (t.mem_hrsTilt_heart_iff hTF E).1 hE
  have : t.IsGE E (-1) := ⟨hge⟩
  have h_le_tilt : (t.hrsTilt hTF).le 0 ((t.truncLE (-1)).obj E) :=
    t.le_pred_le_hrsTilt_le hTF 0 _ (by simpa using (inferInstance : t.IsLE _ (-1)).le)
  have : t.IsGE ((t.truncGE 0).obj E) (-1 + 1) := t.isGE_truncGE_obj E 0 (-1 + 1) (by lia)
  have : IsIso ((t.heartCohomology (-1)).map ((t.truncLEι (-1)).app E)) :=
    isIso_heartCohomology_map_mor₁ t (t.triangleLEGE_distinguished (-1) 0 (by lia) E) (-1)
  let _ : F.IsClosedUnderIsomorphisms := hTF.rightOrthogonal_eq ▸ inferInstance
  let eF := asIso ((t.heartCohomology (-1)).map ((t.truncLEι (-1)).app E))
  exact (t.mem_hrsTilt_heart_iff hTF _).2 ⟨(inferInstance : t.IsGE _ (-1)).ge, h_le_tilt.1,
    h_le_tilt.2, F.prop_of_iso eF.symm hF⟩

/-- For `E` in `(t.hrsTilt hTF).heart`, `(t.truncGE 0).obj E` lies in `(t.hrsTilt hTF).heart`. -/
theorem truncGE_zero_mem_hrsTilt_heart {E : D} (hE : (t.hrsTilt hTF).heart E) :
    (t.hrsTilt hTF).heart ((t.truncGE 0).obj E) := by
  obtain ⟨_, hle, hT, _⟩ := (t.mem_hrsTilt_heart_iff hTF E).1 hE
  have : t.IsLE E 0 := ⟨hle⟩
  have h_ge_tilt : (t.hrsTilt hTF).ge 0 ((t.truncGE 0).obj E) :=
    t.ge_le_hrsTilt_ge hTF 0 _ ((inferInstance : t.IsGE _ 0).ge)
  have : t.IsLE ((t.truncLT 0).obj E) (0 - 1) := t.isLE_truncLT_obj E 0 (0 - 1) (by lia)
  have : IsIso ((t.heartCohomology 0).map ((t.truncGEπ 0).app E)) :=
    isIso_heartCohomology_map_mor₂ t (t.triangleLTGE_distinguished 0 E) 0
  let _ : T.IsClosedUnderIsomorphisms := hTF.leftOrthogonal_eq ▸ inferInstance
  exact (t.mem_hrsTilt_heart_iff hTF _).2 ⟨h_ge_tilt.1, (inferInstance : t.IsLE _ 0).le,
    T.prop_of_iso (asIso ((t.heartCohomology 0).map ((t.truncGEπ 0).app E))) hT, h_ge_tilt.2⟩

/-- The canonical short complex `(t.truncLE (-1)).obj E ⟶ E ⟶ (t.truncGE 0).obj E` inside
`(t.hrsTilt hTF).heart.FullSubcategory` attached to any `E` in the tilted heart. -/
noncomputable def hrsTiltHeartExtComplex (E : (t.hrsTilt hTF).heart.FullSubcategory) :
    ShortComplex (t.hrsTilt hTF).heart.FullSubcategory :=
  ShortComplex.mk (X₁ := ⟨(t.truncLE (-1)).obj E.obj, t.truncLE_neg_one_mem_hrsTilt_heart hTF E.2⟩)
    (X₂ := E) (X₃ := ⟨(t.truncGE 0).obj E.obj, t.truncGE_zero_mem_hrsTilt_heart hTF E.2⟩)
    (ObjectProperty.homMk ((t.truncLEι (-1)).app E.obj))
    (ObjectProperty.homMk ((t.truncGEπ 0).app E.obj))
    (ObjectProperty.hom_ext _ (comp_distTriang_mor_zero₁₂
      ((t.triangleLEGE (-1) 0 (by lia)).obj E.obj)
      (t.triangleLEGE_distinguished (-1) 0 (by lia) E.obj)))

/-- The canonical `(-1, 0)`-truncation sequence `hrsTiltHeartExtComplex` of any `E` in the tilted
heart is short exact in `(t.hrsTilt hTF).heart.FullSubcategory`. -/
theorem hrsTiltHeartExtShortExact (E : (t.hrsTilt hTF).heart.FullSubcategory) :
    (t.hrsTiltHeartExtComplex hTF E).ShortExact :=
  ((t.hrsTilt hTF).heart_shortExact_iff_exists_distTriang _).2
    ⟨(t.truncGEδLE (-1) 0 (by lia)).app E.obj,
      t.triangleLEGE_distinguished (-1) 0 (by lia) E.obj⟩

/-- Full heart extension witness for `E` in `(t.hrsTilt hTF).heart`:
`((t.truncLE (-1)).obj E)⟦-1⟧ ∈ t.heart`, `H^{-1}_t((t.truncLE (-1)).obj E) ≅ H^{-1}_t(E) ∈ F`,
and `(t.truncGE 0).obj E ≅ ι_t(H^0_t(E))` with `H^0_t(E) ∈ T`. -/
theorem hrsTilt_heart_extension_witness (E : (t.hrsTilt hTF).heart.FullSubcategory) :
    t.heart (((t.truncLE (-1)).obj E.obj)⟦(-1 : ℤ)⟧) ∧
      Nonempty (((t.heartCohomology (-1)).obj ((t.truncLE (-1)).obj E.obj)) ≅
        (t.heartCohomology (-1)).obj E.obj) ∧
      F ((t.heartCohomology (-1)).obj E.obj) ∧
      Nonempty ((t.truncGE 0).obj E.obj ≅ t.heart.ι.obj ((t.heartCohomology 0).obj E.obj)) ∧
      T ((t.heartCohomology 0).obj E.obj) := by
  obtain ⟨hge, hle, hT, hF⟩ := (t.mem_hrsTilt_heart_iff hTF E.obj).1 E.2
  have : t.IsGE E.obj (-1) := ⟨hge⟩
  have : t.IsLE E.obj 0 := ⟨hle⟩
  have : t.IsGE ((t.truncGE 0).obj E.obj) (-1 + 1) :=
    t.isGE_truncGE_obj E.obj 0 (-1 + 1) (by lia)
  have : IsIso ((t.heartCohomology (-1)).map ((t.truncLEι (-1)).app E.obj)) :=
    isIso_heartCohomology_map_mor₁ t (t.triangleLEGE_distinguished (-1) 0 (by lia) E.obj) (-1)
  exact ⟨(t.mem_heart_iff _).2
      ⟨t.isLE_shift _ (-1) (-1) 0 (by lia), t.isGE_shift _ (-1) (-1) 0 (by lia)⟩,
    ⟨asIso ((t.heartCohomology (-1)).map ((t.truncLEι (-1)).app E.obj))⟩,
    hF, ⟨truncGEZeroIsoHeartCohomology t E.obj⟩, hT⟩

/-! ### Polishchuk's involution on the tilted heart -/
/-- Dual torsion class `T' = {E ∈ A^♯ | E ∈ D^{≤ -1}_t}` in
`(t.hrsTilt hTF).heart.FullSubcategory`. -/
def hrsDualTorsion : ObjectProperty (t.hrsTilt hTF).heart.FullSubcategory :=
  fun E ↦ t.le (-1) E.obj

/-- Definitional unfolding of `t.hrsDualTorsion hTF E`. -/
lemma hrsDualTorsion_def (E : (t.hrsTilt hTF).heart.FullSubcategory) :
    t.hrsDualTorsion hTF E = t.le (-1) E.obj := rfl

/-- Membership characterization for the dual torsion class `t.hrsDualTorsion hTF`. -/
@[simp, grind =] lemma mem_hrsDualTorsion_iff (E : (t.hrsTilt hTF).heart.FullSubcategory) :
    t.hrsDualTorsion hTF E ↔ t.le (-1) E.obj := Iff.rfl

/-- Dual torsion-free class `F' = {E ∈ A^♯ | E ∈ D^{≥ 0}_t}` in
`(t.hrsTilt hTF).heart.FullSubcategory`. -/
def hrsDualTorsionFree : ObjectProperty (t.hrsTilt hTF).heart.FullSubcategory :=
  fun E ↦ t.ge 0 E.obj

/-- Definitional unfolding of `t.hrsDualTorsionFree hTF E`. -/
lemma hrsDualTorsionFree_def (E : (t.hrsTilt hTF).heart.FullSubcategory) :
    t.hrsDualTorsionFree hTF E = t.ge 0 E.obj := rfl

/-- Membership characterization for the dual torsion-free class `t.hrsDualTorsionFree hTF`. -/
@[simp, grind =] lemma mem_hrsDualTorsionFree_iff (E : (t.hrsTilt hTF).heart.FullSubcategory) :
    t.hrsDualTorsionFree hTF E ↔ t.ge 0 E.obj := Iff.rfl

/-- `t.hrsDualTorsion hTF` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsHrsDualTorsion :
    (t.hrsDualTorsion hTF).IsClosedUnderIsomorphisms where
  of_iso e h := (t.le (-1)).prop_of_iso ((t.hrsTilt hTF).heart.ι.mapIso e) h

/-- `t.hrsDualTorsionFree hTF` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsHrsDualTorsionFree :
    (t.hrsDualTorsionFree hTF).IsClosedUnderIsomorphisms where
  of_iso e h := (t.ge 0).prop_of_iso ((t.hrsTilt hTF).heart.ι.mapIso e) h

/-- Every object `E` of the tilted heart admits a canonical torsion decomposition with respect to
`(t.hrsDualTorsion hTF, t.hrsDualTorsionFree hTF)` given by its `(-1, 0)`-truncation sequence. -/
instance instHasTorsionDecompositionHrsDual :
    Abelian.HasTorsionDecomposition (t.hrsDualTorsion hTF) (t.hrsDualTorsionFree hTF) where
  exists_decomposition E := ⟨⟨(t.hrsTiltHeartExtComplex hTF E).X₁,
    (t.hrsTiltHeartExtComplex hTF E).X₃, (t.isLE_truncLE_obj E.obj (-1) (-1) le_rfl).le,
    (t.isGE_truncGE_obj E.obj 0 0 le_rfl).ge, (t.hrsTiltHeartExtComplex hTF E).f,
    (t.hrsTiltHeartExtComplex hTF E).g, (t.hrsTiltHeartExtComplex hTF E).zero,
    t.hrsTiltHeartExtShortExact hTF E⟩⟩

/-- `(t.hrsDualTorsion hTF, t.hrsDualTorsionFree hTF)` is a torsion theory on
`(t.hrsTilt hTF).heart.FullSubcategory`. -/
theorem torsionTheory_hrsDual :
    Abelian.TorsionTheory (t.hrsDualTorsion hTF) (t.hrsDualTorsionFree hTF) :=
  (Abelian.torsionTheory_iff_hom_eq_zero _ _).2 fun _ _ hX hY f ↦
    ObjectProperty.hom_ext _ (t.zero_of_isLE_of_isGE f.hom (-1) 0 (by lia) ⟨hX⟩ ⟨hY⟩)

/-- **Polishchuk's Involution Theorem**: tilting `t.hrsTilt hTF` at
`(t.hrsDualTorsion hTF, t.hrsDualTorsionFree hTF)` recovers `t.shift 1`. -/
@[simp, grind =] theorem hrsTilt_hrsDual :
    (t.hrsTilt hTF).hrsTilt (t.torsionTheory_hrsDual hTF) = t.shift 1 := by
  let tSharp := t.hrsTilt hTF
  refine ext_of_le_zero (le_antisymm (fun X hX ↦ ?_) (fun X hX ↦ ?_))
  · rcases hX with ⟨hX0, hH0⟩
    have : tSharp.IsLE X 0 := ⟨hX0⟩
    have htr1 : t.IsLE ((tSharp.truncLE (-1)).obj X) (-1) :=
      ⟨t.hrsTilt_le_le hTF (-1) _ ((inferInstance : tSharp.IsLE _ (-1)).le)⟩
    have htr3 : t.IsLE ((tSharp.truncGE 0).obj X) (-1) :=
      ⟨(t.le (-1)).prop_of_iso (truncGEZeroIsoHeartCohomology tSharp X).symm hH0⟩
    exact (t.isLE₂ _ (tSharp.triangleLEGE_distinguished (-1) 0 (by lia) X) (-1) htr1 htr3).le
  · change t.le (0 - 1) X at hX
    have hX1 : t.IsLE X (-1) := ⟨by simpa using hX⟩
    have hX0 : tSharp.le 0 X := t.le_pred_le_hrsTilt_le hTF 0 X (by simpa using hX)
    have : tSharp.IsLE X 0 := ⟨hX0⟩
    have hshift : t.IsLE (((tSharp.truncLE (-1)).obj X)⟦(1 : ℤ)⟧) (-1) :=
      have : t.IsLE ((tSharp.truncLE (-1)).obj X) (-1) :=
        ⟨t.hrsTilt_le_le hTF (-1) _ ((inferInstance : tSharp.IsLE _ (-1)).le)⟩
      have : t.IsLE (((tSharp.truncLE (-1)).obj X)⟦(1 : ℤ)⟧) (-2) :=
        t.isLE_shift _ (-1) 1 (-2) (by lia)
      t.isLE_of_le _ (-2) (-1) (by lia)
    have hge0 : t.IsLE ((tSharp.truncGE 0).obj X) (-1) :=
      t.isLE₂ _ (rot_of_distTriang _ (tSharp.triangleLEGE_distinguished (-1) 0 (by lia) X)) (-1)
        hX1 hshift
    exact ⟨hX0, (t.le (-1)).prop_of_iso (truncGEZeroIsoHeartCohomology tSharp X) hge0.le⟩

end TiltProperties
end HRSTilting
end CategoryTheory.Triangulated.TStructure

namespace CategoryTheory.Triangulated.Slicing

/-! ### Phase-cut tilting of Bridgeland slicings -/

section SlicingPhaseCut

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  (P : Slicing D)
/-- Phase-cut torsion class `T_θ = {E ∈ P((0, 1]) | E ∈ P(> θ)}` on
`(P.tStructure 0).heart.FullSubcategory`. -/
def heartTorsion (θ : ℝ) : ObjectProperty (P.tStructure 0).heart.FullSubcategory :=
  fun E ↦ P.sliceIoi θ E.obj

/-- Definitional unfolding of `P.heartTorsion θ E`. -/
lemma heartTorsion_def (θ : ℝ) (E : (P.tStructure 0).heart.FullSubcategory) :
    P.heartTorsion θ E = P.sliceIoi θ E.obj := rfl

/-- Membership characterization for the phase-cut torsion class `P.heartTorsion θ`. -/
@[simp, grind =] lemma mem_heartTorsion_iff (θ : ℝ) (E : (P.tStructure 0).heart.FullSubcategory) :
    P.heartTorsion θ E ↔ P.sliceIoi θ E.obj := Iff.rfl

/-- Phase-cut torsion-free class `F_θ = {E ∈ P((0, 1]) | E ∈ P(≤ θ)}` on
`(P.tStructure 0).heart.FullSubcategory`. -/
def heartTorsionFree (θ : ℝ) : ObjectProperty (P.tStructure 0).heart.FullSubcategory :=
  fun E ↦ P.sliceIic θ E.obj

/-- Definitional unfolding of `P.heartTorsionFree θ E`. -/
lemma heartTorsionFree_def (θ : ℝ) (E : (P.tStructure 0).heart.FullSubcategory) :
    P.heartTorsionFree θ E = P.sliceIic θ E.obj := rfl

/-- Membership characterization for the phase-cut torsion-free class `P.heartTorsionFree θ`. -/
@[simp, grind =]
lemma mem_heartTorsionFree_iff (θ : ℝ) (E : (P.tStructure 0).heart.FullSubcategory) :
    P.heartTorsionFree θ E ↔ P.sliceIic θ E.obj := Iff.rfl

/-- `P.heartTorsion θ` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsHeartTorsion (θ : ℝ) :
    (P.heartTorsion θ).IsClosedUnderIsomorphisms where
  of_iso e h := (P.sliceIoi θ).prop_of_iso ((P.tStructure 0).heart.ι.mapIso e) h

/-- `P.heartTorsionFree θ` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsHeartTorsionFree (θ : ℝ) :
    (P.heartTorsionFree θ).IsClosedUnderIsomorphisms where
  of_iso e h := (P.sliceIic θ).prop_of_iso ((P.tStructure 0).heart.ι.mapIso e) h

/-- For `θ ∈ [0, 1]`, `(P.heartTorsion θ, P.heartTorsionFree θ)` admits torsion decompositions in
`(P.tStructure 0).heart.FullSubcategory`. -/
theorem hasTorsionDecomposition_heart {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    Abelian.HasTorsionDecomposition (P.heartTorsion θ) (P.heartTorsionFree θ) where
  exists_decomposition E := by
    have hE_mem : P.sliceIoc 0 (0 + 1) E.obj := by rw [← P.tStructure_heart 0]; exact E.2
    let f := ((P.tStructure θ).truncLEι 0).app E.obj
    let g := ((P.tStructure θ).truncGTπ 0).app E.obj
    let h := ((P.tStructure θ).truncGTδLE 0).app E.obj
    have hΔ : Triangle.mk f g h ∈ distTriang D :=
      (P.tStructure θ).triangleLEGT_distinguished 0 E.obj
    let E_T := ((P.tStructure θ).truncLE 0).obj E.obj
    let E_F := ((P.tStructure θ).truncGT 0).obj E.obj
    have hET_gtθ : P.sliceIoi θ E_T := by
      have h0 := ((P.tStructure θ).isLE_truncLE_obj E.obj 0 0 le_rfl).le
      rwa [P.tStructure_le θ 0, Int.cast_zero, sub_zero] at h0
    have hEF_leθ : P.sliceIic θ E_F := by
      have h1 := ((P.tStructure θ).isGE_truncGT_obj E.obj 0 1 le_rfl).ge
      rwa [P.tStructure_ge θ 1, Int.cast_one, add_sub_cancel_right] at h1
    have hET_le1 : P.sliceIic (0 + 1) E_T := by
      have hE_ge0 : (P.tStructure 0).IsGE E.obj 0 :=
        ⟨by rw [P.tStructure_ge 0 0, Int.cast_zero, sub_zero]; exact hE_mem.2⟩
      have hEF_shift : (P.tStructure 0).IsGE (E_F⟦(-1 : ℤ)⟧) 0 := ⟨by
        rw [P.tStructure_ge 0 0]
        exact P.sliceIic_monotone (by push_cast; linarith [hθ.2]) _
          ((P.sliceIic_shift_iff (-1) θ E_F).2 hEF_leθ)⟩
      have h_ge := ((P.tStructure 0).isGE₂ _ (inv_rot_of_distTriang _ hΔ) 0 hEF_shift hE_ge0).ge
      rwa [P.tStructure_ge 0 0, Int.cast_zero, sub_zero] at h_ge
    have hEF_gt0 : P.sliceIoi 0 E_F := by
      have hE_le0 : (P.tStructure 0).IsLE E.obj 0 :=
        ⟨by rw [P.tStructure_le 0 0, Int.cast_zero, sub_zero]; exact hE_mem.1⟩
      have hET_shift : (P.tStructure 0).IsLE (E_T⟦(1 : ℤ)⟧) 0 := ⟨by
        rw [P.tStructure_le 0 0]
        exact P.sliceIoi_antitone (by push_cast; linarith [hθ.1]) _
          ((P.sliceIoi_shift_iff 1 θ E_T).2 hET_gtθ)⟩
      have h_le := ((P.tStructure 0).isLE₂ _ (rot_of_distTriang _ hΔ) 0 hE_le0 hET_shift).le
      rwa [P.tStructure_le 0 0, Int.cast_zero, sub_zero] at h_le
    exact ⟨{
      torsion := ⟨E_T, by
        rw [P.tStructure_heart 0]; exact ⟨P.sliceIoi_antitone hθ.1 _ hET_gtθ, hET_le1⟩⟩
      torsionFree := ⟨E_F, by
        rw [P.tStructure_heart 0]
        exact ⟨hEF_gt0, P.sliceIic_monotone (by linarith [hθ.2]) _ hEF_leθ⟩⟩
      torsion_mem := hET_gtθ
      torsionFree_mem := hEF_leθ
      ι := ObjectProperty.homMk f
      π := ObjectProperty.homMk g
      comp_eq_zero := ObjectProperty.hom_ext _ (comp_distTriang_mor_zero₁₂ (Triangle.mk f g h) hΔ)
      shortExact := ((P.tStructure 0).heart_shortExact_iff_exists_distTriang _).2 ⟨h, hΔ⟩ }⟩

/-- For `θ ∈ [0, 1]`, `(P.heartTorsion θ, P.heartTorsionFree θ)` is a torsion theory on
`(P.tStructure 0).heart.FullSubcategory`. -/
theorem torsionTheory_heart {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    Abelian.TorsionTheory (P.heartTorsion θ) (P.heartTorsionFree θ) := by
  let _ := P.hasTorsionDecomposition_heart hθ
  exact (Abelian.torsionTheory_iff_hom_eq_zero _ _).2 fun _ _ hX hY f ↦
    ObjectProperty.hom_ext _ (P.hom_eq_zero_of_sliceIoi_sliceIic le_rfl hX hY f.hom)

/-- **Slicing Phase-Cut Tilting Theorem**: for `P : Slicing D` and `θ ∈ [0, 1]`, the
Happel–Reiten–Smalø tilt of `P.tStructure 0` at `(P.heartTorsion θ, P.heartTorsionFree θ)` equals
`P.tStructure θ`. -/
theorem hrsTilt_tStructure_zero {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    let _ := P.hasTorsionDecomposition_heart hθ
    (P.tStructure 0).hrsTilt (P.torsionTheory_heart hθ) = P.tStructure θ := by
  let _ := P.hasTorsionDecomposition_heart hθ
  let t₀ := P.tStructure 0
  let tθ := P.tStructure θ
  refine TStructure.ext_of_le_zero (le_antisymm (fun X hX ↦ ?_) (fun X hX ↦ ?_))
  · rcases hX with ⟨hX0, hH0⟩
    have : t₀.IsLE X 0 := ⟨hX0⟩
    have htr1 : tθ.IsLE ((t₀.truncLE (-1)).obj X) 0 := by
      have h1 : t₀.le (-1) ((t₀.truncLE (-1)).obj X) := (inferInstance : t₀.IsLE _ (-1)).le
      rw [P.tStructure_le 0 (-1)] at h1
      refine ⟨?_⟩; rw [P.tStructure_le θ 0]
      exact P.sliceIoi_antitone (by push_cast; linarith [hθ.2]) _ h1
    have htr3 : tθ.IsLE ((t₀.truncGE 0).obj X) 0 := ⟨by
      rw [P.tStructure_le θ 0, Int.cast_zero, sub_zero]
      exact (P.sliceIoi θ).prop_of_iso (TStructure.truncGEZeroIsoHeartCohomology t₀ X).symm hH0⟩
    exact (tθ.isLE₂ _ (t₀.triangleLEGE_distinguished (-1) 0 (by lia) X) 0 htr1 htr3).le
  · have hXθ : tθ.IsLE X 0 := ⟨hX⟩
    have hX0 : t₀.le 0 X := by
      rw [P.tStructure_le θ 0] at hX; rw [P.tStructure_le 0 0]
      exact P.sliceIoi_antitone (by linarith [hθ.1]) X hX
    have : t₀.IsLE X 0 := ⟨hX0⟩
    have hshift : tθ.IsLE (((t₀.truncLE (-1)).obj X)⟦(1 : ℤ)⟧) 0 := by
      have h1 : t₀.le (-1) ((t₀.truncLE (-1)).obj X) := (inferInstance : t₀.IsLE _ (-1)).le
      rw [P.tStructure_le 0 (-1)] at h1
      have h2 := (P.sliceIoi_shift_iff 1 _ _).2 h1
      refine ⟨?_⟩; rw [P.tStructure_le θ 0]
      exact P.sliceIoi_antitone (by push_cast at h2 ⊢; linarith [hθ.2]) _ h2
    have hge0 : tθ.le 0 ((t₀.truncGE 0).obj X) :=
      (tθ.isLE₂ _ (rot_of_distTriang _ (t₀.triangleLEGE_distinguished (-1) 0 (by lia) X)) 0
        hXθ hshift).le
    rw [P.tStructure_le θ 0, Int.cast_zero, sub_zero] at hge0
    exact ⟨hX0, (P.sliceIoi θ).prop_of_iso (TStructure.truncGEZeroIsoHeartCohomology t₀ X) hge0⟩

end SlicingPhaseCut
end CategoryTheory.Triangulated.Slicing

/-! ### Authentic nontrivial torsion, tilting, and phase-cut witnesses -/

namespace CategoryTheory.Abelian

section GradedBoolWitness

/-- Torsion class `{X | IsZero (X true)}` on `GradedObject Bool (FGModuleCat.{0} ℚ)`. -/
def gradedBoolTrueZero : ObjectProperty (GradedObject Bool (FGModuleCat.{0} ℚ)) :=
  fun X ↦ IsZero (X true)

/-- Torsion-free class `{X | IsZero (X false)}` on `GradedObject Bool (FGModuleCat.{0} ℚ)`. -/
def gradedBoolFalseZero : ObjectProperty (GradedObject Bool (FGModuleCat.{0} ℚ)) :=
  fun X ↦ IsZero (X false)

/-- `gradedBoolTrueZero` is closed under isomorphisms. -/
scoped instance instIsClosedUnderIsomorphismsGradedBoolTrueZero :
    gradedBoolTrueZero.IsClosedUnderIsomorphisms where
  of_iso e h := h.of_iso ((GradedObject.eval true).mapIso e.symm)

/-- `gradedBoolFalseZero` is closed under isomorphisms. -/
scoped instance instIsClosedUnderIsomorphismsGradedBoolFalseZero :
    gradedBoolFalseZero.IsClosedUnderIsomorphisms where
  of_iso e h := h.of_iso ((GradedObject.eval false).mapIso e.symm)

/-- Every `Bool`-graded finite-dimensional `ℚ`-vector space decomposes canonically into its
`false`-supported torsion piece and `true`-supported torsion-free piece. -/
scoped instance instHasTorsionDecompositionGradedBool :
    HasTorsionDecomposition gradedBoolTrueZero gradedBoolFalseZero where
  exists_decomposition X := by
    let TX : GradedObject Bool (FGModuleCat.{0} ℚ) := fun b ↦ if b then 0 else X false
    let FX : GradedObject Bool (FGModuleCat.{0} ℚ) := fun b ↦ if b then X true else 0
    let ιX : TX ⟶ X := fun b ↦ match b with | false => 𝟙 (X false) | true => 0
    let πX : X ⟶ FX := fun b ↦ match b with | false => 0 | true => 𝟙 (X true)
    have h0 : ιX ≫ πX = 0 := by funext b; cases b <;> simp [ιX, πX]
    let split : (ShortComplex.mk ιX πX h0).Splitting :=
      { r := fun b ↦ match b with | false => 𝟙 (X false) | true => 0
        s := fun b ↦ match b with | false => 0 | true => 𝟙 (X true)
        f_r := by funext b; cases b <;> simp [TX, ιX]
        s_g := by funext b; cases b <;> simp [FX, πX]
        id := by funext b; cases b <;> simp [ιX, πX] }
    exact ⟨⟨TX, FX, isZero_zero _, isZero_zero _, ιX, πX, h0, split.shortExact⟩⟩

/-- `(gradedBoolTrueZero, gradedBoolFalseZero)` is a torsion theory on
`GradedObject Bool (FGModuleCat.{0} ℚ)`. -/
theorem torsionTheory_gradedBool : TorsionTheory gradedBoolTrueZero gradedBoolFalseZero :=
  (torsionTheory_iff_hom_eq_zero _ _).2 fun _ _ hT hF f ↦ by
    funext b; cases b; exacts [hF.eq_of_tgt (f false) 0, hT.eq_of_src (f true) 0]

/-- Authentic positive and negative witnesses for `TorsionTheory` on
`GradedObject Bool (FGModuleCat.{0} ℚ)`: `(gradedBoolTrueZero, gradedBoolFalseZero)` is a
nontrivial torsion theory (neither `⊥` nor `⊤`), while `(⊤, ⊤)` fails `TorsionTheory`. -/
theorem torsionTheory_gradedBool_witness :
    TorsionTheory gradedBoolTrueZero gradedBoolFalseZero ∧
      (∃ X : GradedObject Bool (FGModuleCat.{0} ℚ),
        ¬ IsZero X ∧ gradedBoolTrueZero X ∧ ¬ gradedBoolFalseZero X) ∧
      (∃ Y : GradedObject Bool (FGModuleCat.{0} ℚ),
        ¬ IsZero Y ∧ gradedBoolFalseZero Y ∧ ¬ gradedBoolTrueZero Y) ∧
      ¬ TorsionTheory (⊤ : ObjectProperty (GradedObject Bool (FGModuleCat.{0} ℚ)))
          (⊤ : ObjectProperty (GradedObject Bool (FGModuleCat.{0} ℚ))) := by
  let Q1 : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ ℚ
  have hQ1 : ¬ IsZero Q1 := fun hZ ↦
    one_ne_zero (ConcreteCategory.congr_hom (hZ.eq_of_src (𝟙 Q1) 0) (1 : ℚ))
  refine ⟨torsionTheory_gradedBool,
    ⟨fun b ↦ if b then 0 else Q1, fun hZ ↦ hQ1 ((GradedObject.eval false).map_isZero hZ),
      isZero_zero _, hQ1⟩,
    ⟨fun b ↦ if b then Q1 else 0, fun hZ ↦ hQ1 ((GradedObject.eval true).map_isZero hZ),
      isZero_zero _, hQ1⟩,
    fun hTop ↦ hQ1 ((IsZero.iff_id_eq_zero Q1).2
      (congr_fun ((hTop.torsion_iff (fun _ ↦ Q1)).1 trivial (𝟙 _) trivial) false))⟩

end GradedBoolWitness
end CategoryTheory.Abelian

namespace CategoryTheory.Triangulated.Slicing

section SlicingTiltWitness

attribute [local instance] HasDerivedCategory.standard
private lemma not_mem_tStructure_heart_of_topPhase_le {D : Type u} [Category.{v} D] [Preadditive D]
    [HasZeroObject D] [HasShift D ℤ] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
    [IsTriangulated D] (Q : Slicing D) {X : D} (hX : ¬ IsZero X) {φ θ : ℝ}
    (hslice : Q.slice φ X) (hle : φ ≤ θ) : ¬ (Q.tStructure θ).heart X := by
  rw [Q.tStructure_heart θ, Q.mem_sliceIoc_iff]
  rintro ⟨⟨T, hT⟩, _⟩
  have hm : 0 < T.length := (Q.tower_length_pos_iff T).2 hX
  linarith [hT ⟨0, hm⟩, Q.topPhase_eq_tower_phase hX T, Q.topPhase_eq_of_slice hX hslice]

/-- Concrete nontrivial phase-cut tilting witness on `boundedDerivedAddCommGrpSlicing` over
`DerivedCategory.Bounded AddCommGrpCat.{0}`:
1. Tilting `P.tStructure 0` at `θ = 1 / 2` equals `P.tStructure (1 / 2)` and tilting at `θ = 1`
   strictly shifts the heart (`P.tStructure 1 ≠ P.tStructure 0`), moving `ℤ[0]` out of the heart;
2. On `P' = P.translate (-1 / 2)`, tilting `P'.tStructure 0` at `θ = 1 / 2` strictly separates
   `P'.tStructure (1 / 2)` from `P'.tStructure 0` on `ℤ[0]`. -/
theorem boundedDerivedAddCommGrpSlicing_tilt_witness :
    let P := boundedDerivedAddCommGrpSlicing
    let P' := P.translate (-1 / 2)
    let hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    let hone : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    let _ := P.hasTorsionDecomposition_heart hhalf
    let _ := P.hasTorsionDecomposition_heart hone
    let _ := P'.hasTorsionDecomposition_heart hhalf
    (P.tStructure 0).hrsTilt (P.torsionTheory_heart hhalf) = P.tStructure (1 / 2) ∧
      (P.tStructure 0).hrsTilt (P.torsionTheory_heart hone) = P.tStructure 1 ∧
      P.tStructure 1 ≠ P.tStructure 0 ∧
      (P'.tStructure 0).hrsTilt (P'.torsionTheory_heart hhalf) = P'.tStructure (1 / 2) ∧
      P'.tStructure (1 / 2) ≠ P'.tStructure 0 ∧
      (P'.tStructure 0).heart boundedDerivedIntObj ∧
      ¬ (P'.tStructure (1 / 2)).heart boundedDerivedIntObj := by
  let P := boundedDerivedAddCommGrpSlicing
  let P' := P.translate (-1 / 2)
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hone : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  let _ := P.hasTorsionDecomposition_heart hhalf
  let _ := P.hasTorsionDecomposition_heart hone
  let _ := P'.hasTorsionDecomposition_heart hhalf
  let Z0 := boundedDerivedIntObj
  have hZ0_slice1 : P.slice 1 Z0 := boundedDerivedAddCommGrpSlicing_slice_one_intObj
  have hZ0_nz : ¬ IsZero Z0 := not_isZero_boundedDerivedIntObj
  have hZ0_heart0 : (P.tStructure 0).heart Z0 := by
    rw [P.tStructure_heart 0, P.mem_sliceIoc_iff]
    exact ⟨P.slice_le_sliceIoi (by norm_num) Z0 hZ0_slice1,
      P.slice_le_sliceIic (by norm_num) Z0 hZ0_slice1⟩
  have hZ0_not_heart1 : ¬ (P.tStructure 1).heart Z0 :=
    not_mem_tStructure_heart_of_topPhase_le P hZ0_nz hZ0_slice1 le_rfl
  have hZ0_slice_half : P'.slice (1 / 2) Z0 := by
    rw [P.translate_slice]; convert hZ0_slice1 using 2; norm_num
  have hZ0_heartP'0 : (P'.tStructure 0).heart Z0 := by
    rw [P'.tStructure_heart 0, P'.mem_sliceIoc_iff]
    exact ⟨P'.slice_le_sliceIoi (by norm_num) Z0 hZ0_slice_half,
      P'.slice_le_sliceIic (by norm_num) Z0 hZ0_slice_half⟩
  have hZ0_not_heartP'half : ¬ (P'.tStructure (1 / 2)).heart Z0 :=
    not_mem_tStructure_heart_of_topPhase_le P' hZ0_nz hZ0_slice_half le_rfl
  exact ⟨P.hrsTilt_tStructure_zero hhalf, P.hrsTilt_tStructure_zero hone,
    fun heq ↦ hZ0_not_heart1 (heq ▸ hZ0_heart0), P'.hrsTilt_tStructure_zero hhalf,
    fun heq ↦ hZ0_not_heartP'half (heq ▸ hZ0_heartP'0), hZ0_heartP'0, hZ0_not_heartP'half⟩

end SlicingTiltWitness
end CategoryTheory.Triangulated.Slicing
