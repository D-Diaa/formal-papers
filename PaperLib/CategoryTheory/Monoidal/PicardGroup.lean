module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Pi.Monoidal
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.FilterBasis

/-!
# Invertible Objects, Picard Groups, and Inverse-Limit Topologies

In any monoidal category `C`, an object `X : C` is invertible (`MonoidalCategory.IsInvertible X`)
if it admits a two-sided tensor inverse `Y : C` with `X ⊗ Y ≅ 𝟙_ C` and `Y ⊗ X ≅ 𝟙_ C`. This
coincides with `IsUnit (toSkeleton X)` in Mathlib's skeleton monoid `Skeleton C`, forces two-sided
dualizability (`ExactPairing X Y` and `ExactPairing Y X`), and collapses to one-sided invertibility
when `C` is braided.

The canonical Picard group `CategoryTheory.PicardGroup C := (Skeleton C)ˣ` automatically inherits
`Group` (and `CommGroup` when `[BraidedCategory C]`) without typeclass diamonds. It is functorial
along strong monoidal functors, invariant under natural isomorphisms, preserved by monoidal
equivalences, commutes with binary and arbitrary indexed products of monoidal categories, and
recovers Mathlib's `CommRing.Pic R` on `ModuleCat.{u} R` compatibly with base change
`ModuleCat.extendScalars f`.

For groups equipped with directed antitone families of normal subgroups (in particular kernels of
projective systems of group homomorphisms or strong monoidal Picard projections), we construct the
associated `GroupFilterBasis` / `AddGroupFilterBasis` inverse-limit topology, characterize its
Hausdorffness (`⨅ j, V j = ⊥`), continuity of homomorphisms, and exact topological equivalence of
mutually refining (or cofinal) filtrations.

## Main declarations

* `MonoidalCategory.IsInvertible`, `MonoidalCategory.isInvertible_iff_isUnit_toSkeleton`,
  `MonoidalCategory.exactPairingOfIso`, `MonoidalCategory.IsInvertible.nonempty_hasRightDual`,
  `MonoidalCategory.IsInvertible.nonempty_hasLeftDual`,
  `MonoidalCategory.isInvertible_iff_exists_right_iso`: invertible objects, dualizability, and
  braided single-sided invertibility.
* `CategoryTheory.PicardGroup`, `PicardGroup.mk`, `PicardGroup.map`, `PicardGroup.congr`,
  `PicardGroup.prodEquiv`, `PicardGroup.piEquiv`: canonical Picard group API, functoriality,
  natural isomorphism invariance, and product preservation.
* `PicardGroup.moduleCatEquivCommRingPic`, `PicardGroup.discreteEquivUnits`,
  `PicardGroup.instNontrivialDiscreteMultiplicativeInt`,
  `MonoidalCategory.not_isInvertible_moduleCat_finTwo`: identification with `CommRing.Pic R`,
  triviality over local rings and fields, and concrete nontrivial and non-invertible witnesses.
* `GroupFilterBasis.ofNormalSubgroups`, `GroupFilterBasis.ofKernelFamily`,
  `GroupFilterBasis.t2Space_ofNormalSubgroups_iff`,
  `GroupFilterBasis.continuous_ofNormalSubgroups_iff`,
  `GroupFilterBasis.topology_ofNormalSubgroups_eq_iff`,
  `PicardGroup.filtrationGroupFilterBasis`: inverse-limit group and Picard topologies with
  Hausdorffness, continuity, and cofinality independence.
-/

@[expose] public section

universe w w₁ w₂ v v₁ v₂ v₃ u u₁ u₂ u₃

namespace CategoryTheory

open MonoidalCategory

/-! ### 1. Invertible objects in monoidal categories and dualizability -/

namespace MonoidalCategory

section Invertible
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An object `X` of a monoidal category `C` is invertible if there exists an object `Y : C` with
isomorphisms `X ⊗ Y ≅ 𝟙_ C` and `Y ⊗ X ≅ 𝟙_ C`. -/
def IsInvertible (X : C) : Prop :=
  ∃ Y : C, Nonempty (X ⊗ Y ≅ 𝟙_ C) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ C)

/-- Definitional unfolding of `IsInvertible X`. -/
theorem isInvertible_def (X : C) :
    IsInvertible X ↔ ∃ Y : C, Nonempty (X ⊗ Y ≅ 𝟙_ C) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ C) := Iff.rfl

/-- An object `X : C` is invertible in `C` if and only if its class `toSkeleton X` is a unit in
the skeleton monoid `Skeleton C`. -/
theorem isInvertible_iff_isUnit_toSkeleton (X : C) :
    IsInvertible X ↔ IsUnit (toSkeleton X) := by
  constructor
  · rintro ⟨Y, ⟨eR⟩, ⟨eL⟩⟩
    refine ⟨⟨toSkeleton X, toSkeleton Y, ?_, ?_⟩, rfl⟩
    · rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
      exact congr_toSkeleton_of_iso eR
    · rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
      exact congr_toSkeleton_of_iso eL
  · rintro ⟨u, hu⟩
    refine ⟨(fromSkeleton C).obj u.inv, ?_, ?_⟩
    · have hR : toSkeleton (X ⊗ (fromSkeleton C).obj u.inv) = toSkeleton (𝟙_ C) := by
        rw [Skeleton.toSkeleton_tensorObj, toSkeleton_fromSkeleton_obj, ← hu, u.val_inv,
          Skeleton.one_eq]
      exact toSkeleton_eq_toSkeleton_iff.mp hR
    · have hL : toSkeleton ((fromSkeleton C).obj u.inv ⊗ X) = toSkeleton (𝟙_ C) := by
        rw [Skeleton.toSkeleton_tensorObj, toSkeleton_fromSkeleton_obj, ← hu, u.inv_val,
          Skeleton.one_eq]
      exact toSkeleton_eq_toSkeleton_iff.mp hL

/-- The tensor unit `𝟙_ C` is invertible. -/
theorem isInvertible_unit : IsInvertible (𝟙_ C) :=
  (isInvertible_iff_isUnit_toSkeleton (𝟙_ C)).mpr <| by
    rw [← Skeleton.one_eq]
    exact isUnit_one

/-- Invertibility is preserved under isomorphism. -/
theorem IsInvertible.of_iso {X Y : C} (hX : IsInvertible X) (e : X ≅ Y) : IsInvertible Y := by
  rw [isInvertible_iff_isUnit_toSkeleton] at hX ⊢
  rwa [← congr_toSkeleton_of_iso e]

/-- Isomorphic objects are simultaneously invertible. -/
theorem isInvertible_congr {X Y : C} (e : X ≅ Y) : IsInvertible X ↔ IsInvertible Y :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Invertible objects are closed under tensor products. -/
theorem IsInvertible.tensor {X Y : C} (hX : IsInvertible X) (hY : IsInvertible Y) :
    IsInvertible (X ⊗ Y) := by
  rw [isInvertible_iff_isUnit_toSkeleton] at hX hY ⊢
  rw [Skeleton.toSkeleton_tensorObj]
  exact hX.mul hY

/-- If `Y` is invertible, then `X ⊗ Y` is invertible if and only if `X` is invertible. -/
theorem isInvertible_tensor_iff_left {X Y : C} (hY : IsInvertible Y) :
    IsInvertible (X ⊗ Y) ↔ IsInvertible X := by
  rw [isInvertible_iff_isUnit_toSkeleton, isInvertible_iff_isUnit_toSkeleton,
    Skeleton.toSkeleton_tensorObj]
  rw [isInvertible_iff_isUnit_toSkeleton] at hY
  exact ⟨fun hXY ↦ by simpa [mul_assoc] using hXY.mul hY.unit⁻¹.isUnit, fun hX ↦ hX.mul hY⟩

/-- If `X` is invertible, then `X ⊗ Y` is invertible if and only if `Y` is invertible. -/
theorem isInvertible_tensor_iff_right {X Y : C} (hX : IsInvertible X) :
    IsInvertible (X ⊗ Y) ↔ IsInvertible Y := by
  rw [isInvertible_iff_isUnit_toSkeleton, isInvertible_iff_isUnit_toSkeleton,
    Skeleton.toSkeleton_tensorObj]
  rw [isInvertible_iff_isUnit_toSkeleton] at hX
  exact ⟨fun hXY ↦ by simpa [← mul_assoc] using hX.unit⁻¹.isUnit.mul hXY, fun hY ↦ hX.mul hY⟩

/-- Strong monoidal functors preserve invertible objects. -/
theorem IsInvertible.map {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] {X : C} (hX : IsInvertible X) : IsInvertible (F.obj X) := by
  rw [isInvertible_iff_isUnit_toSkeleton] at hX ⊢
  rw [← F.mapSkeleton_obj_toSkeleton X]
  exact hX.map (Skeleton.monoidHom F)

/-- A monoidal equivalence preserves and reflects invertible objects. -/
theorem isInvertible_map_iff_of_equivalence {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
    (e : C ≌ D) [e.functor.Monoidal] (X : C) :
    IsInvertible (e.functor.obj X) ↔ IsInvertible X := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map e.functor⟩
  rw [isInvertible_iff_isUnit_toSkeleton] at h ⊢
  have hmap : Skeleton.mulEquiv e (toSkeleton X) = toSkeleton (e.functor.obj X) :=
    e.functor.mapSkeleton_obj_toSkeleton X
  rw [← hmap] at h
  exact (MulEquiv.isUnit_map (Skeleton.mulEquiv e)).mp h

/-- Given two-sided tensor inverse isomorphisms `eR : X ⊗ Y ≅ 𝟙_ C` and `eL : Y ⊗ X ≅ 𝟙_ C`,
rescaling `eL` by the snake automorphism produces a canonical `ExactPairing X Y`. -/
@[instance_reducible]
noncomputable def exactPairingOfIso {X Y : C} (eR : X ⊗ Y ≅ 𝟙_ C) (eL : Y ⊗ X ≅ 𝟙_ C) :
    ExactPairing X Y :=
  let u : Y ≅ Y :=
    (ρ_ Y).symm ≪≫ whiskerLeftIso Y eR.symm ≪≫ (α_ Y X Y).symm ≪≫ whiskerRightIso eL Y ≪≫ λ_ Y
  let η : 𝟙_ C ⟶ X ⊗ Y := eR.inv
  let ε : Y ⊗ X ⟶ 𝟙_ C := u.inv ▷ X ≫ eL.hom
  have hfirst : Y ◁ η ≫ (α_ Y X Y).inv ≫ ε ▷ Y = (ρ_ Y).hom ≫ (λ_ Y).inv := by
    have hu : (ρ_ Y).inv ≫ Y ◁ η ≫ (α_ Y X Y).inv ≫ eL.hom ▷ Y = u.hom ≫ (λ_ Y).inv := by
      simp [u, η]
    have hu_inv : u.inv ▷ 𝟙_ C = (ρ_ Y).hom ≫ u.inv ≫ (ρ_ Y).inv := by
      rw [← cancel_mono (ρ_ Y).hom]
      simp
    calc
      Y ◁ η ≫ (α_ Y X Y).inv ≫ (u.inv ▷ X ≫ eL.hom) ▷ Y
        = Y ◁ η ≫ (α_ Y X Y).inv ≫ (u.inv ▷ X) ▷ Y ≫ eL.hom ▷ Y := by
            rw [comp_whiskerRight]
      _ = Y ◁ η ≫ u.inv ▷ (X ⊗ Y) ≫ (α_ Y X Y).inv ≫ eL.hom ▷ Y := by
            rw [associator_inv_naturality_left_assoc]
      _ = u.inv ▷ 𝟙_ C ≫ Y ◁ η ≫ (α_ Y X Y).inv ≫ eL.hom ▷ Y := by
            rw [← whisker_exchange_assoc]
      _ = (ρ_ Y).hom ≫ u.inv ≫ (ρ_ Y).inv ≫ Y ◁ η ≫ (α_ Y X Y).inv ≫ eL.hom ▷ Y := by
            rw [hu_inv, Category.assoc, Category.assoc]
      _ = (ρ_ Y).hom ≫ u.inv ≫ u.hom ≫ (λ_ Y).inv := by rw [hu]
      _ = (ρ_ Y).hom ≫ (λ_ Y).inv := by simp
  have hsecond : η ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε = (λ_ X).hom ≫ (ρ_ X).inv := by
    let v : X ⟶ X := (λ_ X).inv ≫ η ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε ≫ (ρ_ X).hom
    have hcoh₁ : (λ_ X).inv ▷ Y = (λ_ (X ⊗ Y)).inv ≫ (α_ (𝟙_ C) X Y).inv := by
      monoidal_coherence
    have hcoh₂ : (α_ (X ⊗ Y) X Y).inv ≫ (α_ X Y X).hom ▷ Y =
        (α_ X Y (X ⊗ Y)).hom ≫ X ◁ (α_ Y X Y).inv ≫ (α_ X (Y ⊗ X) Y).inv := by
      monoidal_coherence
    have hcoh₃ : (λ_ (𝟙_ C)).inv ≫ η ▷ 𝟙_ C ≫ (α_ X Y (𝟙_ C)).hom ≫
        X ◁ ((ρ_ Y).hom ≫ (λ_ Y).inv) ≫ (α_ X (𝟙_ C) Y).inv ≫ (ρ_ X).hom ▷ Y = η := by
      have hunit : (λ_ (𝟙_ C)).inv = (ρ_ (𝟙_ C)).inv := by rw [unitors_inv_equal]
      rw [hunit, ← rightUnitor_inv_naturality_assoc]
      have hcoh₃' : (ρ_ (X ⊗ Y)).inv ≫ (α_ X Y (𝟙_ C)).hom ≫
          X ◁ ((ρ_ Y).hom ≫ (λ_ Y).inv) ≫ (α_ X (𝟙_ C) Y).inv ≫ (ρ_ X).hom ▷ Y = 𝟙 (X ⊗ Y) := by
        monoidal_coherence
      rw [hcoh₃', Category.comp_id]
    have hη_v : η ≫ v ▷ Y = η := by
      calc
        η ≫ v ▷ Y
          = η ≫ (λ_ X).inv ▷ Y ≫ (η ▷ X) ▷ Y ≫ (α_ X Y X).hom ▷ Y ≫ (X ◁ ε) ▷ Y ≫
              (ρ_ X).hom ▷ Y := by
              simp only [v, comp_whiskerRight]
        _ = (η ≫ (λ_ (X ⊗ Y)).inv) ≫ (α_ (𝟙_ C) X Y).inv ≫ (η ▷ X) ▷ Y ≫
              (α_ X Y X).hom ▷ Y ≫ (X ◁ ε) ▷ Y ≫ (ρ_ X).hom ▷ Y := by
              rw [hcoh₁, Category.assoc, Category.assoc]
        _ = (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ η ≫ η ▷ (X ⊗ Y)) ≫ (α_ (X ⊗ Y) X Y).inv ≫
              (α_ X Y X).hom ▷ Y ≫ (X ◁ ε) ▷ Y ≫ (ρ_ X).hom ▷ Y := by
              rw [leftUnitor_inv_naturality, Category.assoc, Category.assoc,
                associator_inv_naturality_left_assoc]
        _ = (λ_ (𝟙_ C)).inv ≫ η ▷ 𝟙_ C ≫ (X ⊗ Y) ◁ η ≫
              ((α_ (X ⊗ Y) X Y).inv ≫ (α_ X Y X).hom ▷ Y) ≫ (X ◁ ε) ▷ Y ≫ (ρ_ X).hom ▷ Y := by
              rw [whisker_exchange]
              simp only [Category.assoc]
        _ = (λ_ (𝟙_ C)).inv ≫ η ▷ 𝟙_ C ≫ ((X ⊗ Y) ◁ η ≫ (α_ X Y (X ⊗ Y)).hom) ≫
              X ◁ (α_ Y X Y).inv ≫ ((α_ X (Y ⊗ X) Y).inv ≫ (X ◁ ε) ▷ Y) ≫ (ρ_ X).hom ▷ Y := by
              rw [hcoh₂]
              simp only [Category.assoc]
        _ = (λ_ (𝟙_ C)).inv ≫ η ▷ 𝟙_ C ≫ (α_ X Y (𝟙_ C)).hom ≫
              X ◁ (Y ◁ η ≫ (α_ Y X Y).inv ≫ ε ▷ Y) ≫ (α_ X (𝟙_ C) Y).inv ≫ (ρ_ X).hom ▷ Y := by
              rw [associator_naturality_right, ← associator_inv_naturality_middle]
              simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
        _ = η := by
              rw [hfirst]
              exact hcoh₃
    have hvY : v ▷ Y = 𝟙 (X ⊗ Y) := by
      rw [← cancel_epi η, hη_v, Category.comp_id]
    have hvYX : v ▷ (Y ⊗ X) = 𝟙 (X ⊗ (Y ⊗ X)) := by
      rw [← cancel_epi (α_ X Y X).hom, ← associator_naturality_left, hvY, id_whiskerRight,
        Category.id_comp, Category.comp_id]
    have hv1 : v ▷ 𝟙_ C = 𝟙 (X ⊗ 𝟙_ C) := by
      rw [← cancel_mono (X ◁ eL.inv), ← whisker_exchange, hvYX, Category.id_comp, Category.comp_id]
    have hv : v = 𝟙 X := by
      rw [← cancel_epi (ρ_ X).hom, ← rightUnitor_naturality, hv1, Category.id_comp,
        Category.comp_id]
    calc
      η ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε
        = (λ_ X).hom ≫ ((λ_ X).inv ≫ η ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε ≫ (ρ_ X).hom) ≫
            (ρ_ X).inv := by simp
      _ = (λ_ X).hom ≫ v ≫ (ρ_ X).inv := rfl
      _ = (λ_ X).hom ≫ (ρ_ X).inv := by rw [hv, Category.id_comp]
  { coevaluation' := η
    evaluation' := ε
    coevaluation_evaluation' := hfirst
    evaluation_coevaluation' := hsecond }

/-- Every invertible object in a monoidal category admits a right dual. -/
theorem IsInvertible.nonempty_hasRightDual {X : C} (hX : IsInvertible X) :
    Nonempty (HasRightDual X) := by
  rcases hX with ⟨Y, ⟨eR⟩, ⟨eL⟩⟩
  have _ : ExactPairing X Y := exactPairingOfIso eR eL
  exact ⟨⟨Y⟩⟩

/-- Every invertible object in a monoidal category admits a left dual. -/
theorem IsInvertible.nonempty_hasLeftDual {X : C} (hX : IsInvertible X) :
    Nonempty (HasLeftDual X) := by
  rcases hX with ⟨Y, ⟨eR⟩, ⟨eL⟩⟩
  have _ : ExactPairing Y X := exactPairingOfIso eL eR
  exact ⟨⟨Y⟩⟩

section Braided
variable [BraidedCategory C]

/-- In a braided monoidal category, `X` is invertible if and only if it admits a right inverse. -/
theorem isInvertible_iff_exists_right_iso (X : C) :
    IsInvertible X ↔ ∃ Y : C, Nonempty (X ⊗ Y ≅ 𝟙_ C) :=
  ⟨fun ⟨Y, hR, _⟩ ↦ ⟨Y, hR⟩, fun ⟨Y, ⟨eR⟩⟩ ↦ ⟨Y, ⟨eR⟩, ⟨β_ Y X ≪≫ eR⟩⟩⟩

/-- In a braided monoidal category, `X` is invertible if and only if it admits a left inverse. -/
theorem isInvertible_iff_exists_left_iso (X : C) :
    IsInvertible X ↔ ∃ Y : C, Nonempty (Y ⊗ X ≅ 𝟙_ C) :=
  ⟨fun ⟨Y, _, hL⟩ ↦ ⟨Y, hL⟩, fun ⟨Y, ⟨eL⟩⟩ ↦ ⟨Y, ⟨β_ X Y ≪≫ eL⟩, ⟨eL⟩⟩⟩

end Braided
end Invertible
end MonoidalCategory

/-! ### 2. Canonical Picard group `PicardGroup C := (Skeleton C)ˣ` -/

/-- The canonical Picard group of a monoidal category `C`, defined as the group of units of its
skeleton monoid `Skeleton C`. It automatically inherits `Group` (and `CommGroup` when
`[BraidedCategory C]`) from Mathlib's `Skeleton.instMonoid` and `Skeleton.instCommMonoid`. -/
abbrev PicardGroup (C : Type u) [Category.{v} C] [MonoidalCategory C] : Type u :=
  (Skeleton C)ˣ

namespace PicardGroup

section Basic
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]

/-- The class in `PicardGroup C` of an invertible object `X : C`. -/
noncomputable def mk (X : C) (hX : IsInvertible X) : PicardGroup C :=
  ((isInvertible_iff_isUnit_toSkeleton X).mp hX).unit

/-- The underlying skeleton class of `PicardGroup.mk X hX` is `toSkeleton X`. -/
@[simp, grind =]
theorem mk_val (X : C) (hX : IsInvertible X) : ((mk X hX : PicardGroup C) : Skeleton C) =
    toSkeleton X := rfl

/-- The chosen representative `(fromSkeleton C).obj (u : Skeleton C)` of any `u : PicardGroup C`
is invertible. -/
theorem isInvertible_fromSkeleton_val (u : PicardGroup C) :
    IsInvertible ((fromSkeleton C).obj (u : Skeleton C)) := by
  rw [isInvertible_iff_isUnit_toSkeleton, toSkeleton_fromSkeleton_obj]
  exact u.isUnit

/-- Taking `PicardGroup.mk` of the chosen representative recovers `u : PicardGroup C`. -/
@[simp, grind =]
theorem mk_fromSkeleton_val (u : PicardGroup C) :
    mk ((fromSkeleton C).obj (u : Skeleton C)) (isInvertible_fromSkeleton_val u) = u :=
  Units.ext (toSkeleton_fromSkeleton_obj (u : Skeleton C))

/-- Induction principle for `PicardGroup C`: every element has the form `PicardGroup.mk X hX`. -/
@[elab_as_elim]
theorem ind {motive : PicardGroup C → Prop}
    (h : ∀ (X : C) (hX : IsInvertible X), motive (mk X hX)) (u : PicardGroup C) : motive u := by
  rw [← mk_fromSkeleton_val u]
  exact h _ _

/-- Two invertible objects represent the same Picard class if and only if they are isomorphic. -/
theorem mk_eq_mk_iff {X Y : C} (hX : IsInvertible X) (hY : IsInvertible Y) :
    mk X hX = mk Y hY ↔ Nonempty (X ≅ Y) := by
  rw [Units.ext_iff, mk_val, mk_val, toSkeleton_eq_toSkeleton_iff]

/-- The class of the tensor unit `𝟙_ C` is the identity `1 : PicardGroup C`. -/
@[simp, grind =]
theorem mk_unit : mk (𝟙_ C) isInvertible_unit = 1 :=
  Units.ext Skeleton.one_eq.symm

/-- An invertible object represents `1 : PicardGroup C` if and only if it is isomorphic to
`𝟙_ C`. -/
theorem mk_eq_one_iff {X : C} (hX : IsInvertible X) : mk X hX = 1 ↔ Nonempty (X ≅ 𝟙_ C) := by
  rw [← mk_unit, mk_eq_mk_iff]

/-- Multiplication in `PicardGroup C` corresponds to tensor product on representatives. -/
@[simp, grind =]
theorem mk_tensor {X Y : C} (hX : IsInvertible X) (hY : IsInvertible Y) :
    mk (X ⊗ Y) (hX.tensor hY) = mk X hX * mk Y hY :=
  Units.ext (Skeleton.toSkeleton_tensorObj X Y)

/-- Any right inverse isomorphism `X ⊗ Y ≅ 𝟙_ C` identifies `(mk X hX)⁻¹` with `mk Y hY`. -/
theorem mk_inv {X Y : C} (hX : IsInvertible X) (hY : IsInvertible Y) (e : X ⊗ Y ≅ 𝟙_ C) :
    (mk X hX)⁻¹ = mk Y hY := by
  have hmul : mk X hX * mk Y hY = 1 := by
    rw [← mk_tensor, mk_eq_one_iff]
    exact ⟨e⟩
  exact (eq_inv_of_mul_eq_one_right hmul).symm

/-- A strong monoidal functor `F : C ⥤ D` induces a group homomorphism
`PicardGroup C →* PicardGroup D`. -/
noncomputable def map (F : C ⥤ D) [F.Monoidal] : PicardGroup C →* PicardGroup D :=
  Units.map (Skeleton.monoidHom F)

/-- Definitional unfolding of `PicardGroup.map F`. -/
theorem map_def (F : C ⥤ D) [F.Monoidal] : map F = Units.map (Skeleton.monoidHom F) := rfl

/-- Action of `PicardGroup.map F` on a class `mk X hX`. -/
@[simp, grind =]
theorem map_mk (F : C ⥤ D) [F.Monoidal] (X : C) (hX : IsInvertible X) :
    map F (mk X hX) = mk (F.obj X) (hX.map F) :=
  Units.ext (F.mapSkeleton_obj_toSkeleton X)

/-- The identity functor `𝟭 C` induces `MonoidHom.id (PicardGroup C)`. -/
@[simp, grind =]
theorem map_id : map (𝟭 C) = MonoidHom.id (PicardGroup C) :=
  MonoidHom.ext fun u ↦ by
    induction u using ind with
    | h X hX => rw [map_mk]; rfl

/-- Composing strong monoidal functors composes their induced Picard group homomorphisms. -/
theorem map_comp (F : C ⥤ D) (G : D ⥤ E) [F.Monoidal] [G.Monoidal] :
    map (F ⋙ G) = (map G).comp (map F) :=
  MonoidHom.ext fun u ↦ by
    induction u using ind with
    | h X hX => rw [MonoidHom.comp_apply, map_mk, map_mk, map_mk]; rfl

/-- Naturally isomorphic strong monoidal functors induce identical homomorphisms on Picard
groups. -/
theorem map_eq_of_natIso {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (α : F ≅ G) :
    map F = map G :=
  MonoidHom.ext fun u ↦ by
    induction u using ind with
    | h X hX =>
      rw [map_mk, map_mk, mk_eq_mk_iff]
      exact ⟨α.app X⟩

/-- A monoidal equivalence `e : C ≌ D` induces a group isomorphism
`PicardGroup C ≃* PicardGroup D`. -/
noncomputable def congr (e : C ≌ D) [e.functor.Monoidal] : PicardGroup C ≃* PicardGroup D :=
  Units.mapEquiv (Skeleton.mulEquiv e)

/-- Evaluating `PicardGroup.congr e` agrees with `PicardGroup.map e.functor`. -/
@[simp, grind =]
theorem congr_apply (e : C ≌ D) [e.functor.Monoidal] (u : PicardGroup C) :
    congr e u = map e.functor u :=
  Units.ext rfl

/-- Evaluating `(PicardGroup.congr e).symm` agrees with `PicardGroup.map e.inverse`. -/
@[simp, grind =]
theorem congr_symm_apply (e : C ≌ D) [e.functor.Monoidal] [e.inverse.Monoidal]
    (v : PicardGroup D) : (congr e).symm v = map e.inverse v := by
  apply (congr e).injective
  rw [MulEquiv.apply_symm_apply, congr_apply, ← MonoidHom.comp_apply, ← map_comp,
    map_eq_of_natIso e.counitIso, map_id, MonoidHom.id_apply]

/-- The reflexive monoidal equivalence `Equivalence.refl` induces `MulEquiv.refl`. -/
@[simp, grind =]
theorem congr_refl : congr (Equivalence.refl (C := C)) = MulEquiv.refl (PicardGroup C) :=
  MulEquiv.ext fun u ↦ by
    induction u using ind with
    | h X hX => rw [congr_apply, map_mk]; rfl

/-- Composing monoidal equivalences composes their induced Picard group isomorphisms. -/
theorem congr_trans (e : C ≌ D) (e' : D ≌ E) [e.functor.Monoidal] [e'.functor.Monoidal] :
    congr (e.trans e') = (congr e).trans (congr e') :=
  MulEquiv.ext fun u ↦ by
    induction u using ind with
    | h X hX => rw [MulEquiv.trans_apply, congr_apply, congr_apply, congr_apply, map_mk, map_mk,
        map_mk]; rfl

end Basic

section Products

/-- The skeleton monoid of a binary product of monoidal categories `C × D` is canonically
isomorphic to `Skeleton C × Skeleton D`. -/
noncomputable def skeletonProdMulEquiv
    (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
    (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D] :
    Skeleton (C × D) ≃* Skeleton C × Skeleton D where
  toFun := Quotient.lift (fun X : C × D ↦ (toSkeleton X.1, toSkeleton X.2)) <| by
    rintro X Y ⟨e⟩
    exact Prod.ext (congr_toSkeleton_of_iso ((Prod.fst C D).mapIso e))
      (congr_toSkeleton_of_iso ((Prod.snd C D).mapIso e))
  invFun p := toSkeleton ((fromSkeleton C).obj p.1, (fromSkeleton D).obj p.2)
  left_inv x := by
    induction x using Quotient.ind with
    | _ X =>
      exact congr_toSkeleton_of_iso
        ((fromSkeletonToSkeletonIso X.1).prod (fromSkeletonToSkeletonIso X.2))
  right_inv p := Prod.ext (toSkeleton_fromSkeleton_obj p.1) (toSkeleton_fromSkeleton_obj p.2)
  map_mul' x y := by
    induction x using Quotient.ind with
    | _ X =>
      induction y using Quotient.ind with
      | _ Y =>
        change (Quotient.lift _ _ (toSkeleton X * toSkeleton Y)) = _
        rw [← Skeleton.toSkeleton_tensorObj]
        exact Prod.ext (Skeleton.toSkeleton_tensorObj X.1 Y.1)
          (Skeleton.toSkeleton_tensorObj X.2 Y.2)

/-- Binary products of monoidal categories commute with taking Picard groups:
`PicardGroup (C × D) ≃* PicardGroup C × PicardGroup D`. -/
noncomputable def prodEquiv
    (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
    (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D] :
    PicardGroup (C × D) ≃* PicardGroup C × PicardGroup D :=
  (Units.mapEquiv (skeletonProdMulEquiv C D)).trans MulEquiv.prodUnits

/-- Action of `PicardGroup.prodEquiv` on an invertible pair `(X, Y)`. -/
@[simp, grind =]
theorem prodEquiv_apply_mk {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
    (X : C) (Y : D) (hX : IsInvertible X) (hY : IsInvertible Y)
    (hXY : IsInvertible (X, Y)) :
    prodEquiv C D (mk (X, Y) hXY) = (mk X hX, mk Y hY) := by
  ext <;> rfl

/-- Action of `(PicardGroup.prodEquiv).symm` on `(mk X hX, mk Y hY)`. -/
@[simp, grind =]
theorem prodEquiv_symm_apply_mk {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
    (X : C) (Y : D) (hX : IsInvertible X) (hY : IsInvertible Y)
    (hXY : IsInvertible (X, Y)) :
    (prodEquiv C D).symm (mk X hX, mk Y hY) = mk (X, Y) hXY :=
  (prodEquiv C D).injective <| by rw [MulEquiv.apply_symm_apply, prodEquiv_apply_mk]

/-- The skeleton monoid of an arbitrary indexed product `∀ i : ι, C i` of monoidal categories is
canonically isomorphic to `∀ i : ι, Skeleton (C i)`. -/
noncomputable def skeletonPiMulEquiv {ι : Type w} (C : ι → Type u)
    [∀ i, Category.{v} (C i)] [∀ i, MonoidalCategory (C i)] :
    Skeleton (∀ i, C i) ≃* ∀ i, Skeleton (C i) where
  toFun x i := Skeleton.monoidHom (Pi.eval C i) x
  invFun f := toSkeleton (fun i ↦ (fromSkeleton (C i)).obj (f i))
  left_inv x := by
    induction x using Quotient.ind with
    | _ X =>
      have hcomp : ∀ i, Skeleton.monoidHom (Pi.eval C i) (toSkeleton X) = toSkeleton (X i) :=
        fun i ↦ (Pi.eval C i).mapSkeleton_obj_toSkeleton X
      simp only [hcomp]
      exact congr_toSkeleton_of_iso (Pi.isoMk fun i ↦ fromSkeletonToSkeletonIso (X i))
  right_inv f := by
    funext i
    change Skeleton.monoidHom (Pi.eval C i) (toSkeleton _) = f i
    rw [show Skeleton.monoidHom (Pi.eval C i) (toSkeleton _) = _ from
      (Pi.eval C i).mapSkeleton_obj_toSkeleton _]
    exact toSkeleton_fromSkeleton_obj (f i)
  map_mul' x y := by
    funext i
    exact map_mul (Skeleton.monoidHom (Pi.eval C i)) x y

/-- Arbitrary indexed products of monoidal categories commute with taking Picard groups:
`PicardGroup (∀ i : ι, C i) ≃* ∀ i : ι, PicardGroup (C i)`. -/
noncomputable def piEquiv {ι : Type w} (C : ι → Type u)
    [∀ i, Category.{v} (C i)] [∀ i, MonoidalCategory (C i)] :
    PicardGroup (∀ i, C i) ≃* ∀ i, PicardGroup (C i) :=
  (Units.mapEquiv (skeletonPiMulEquiv C)).trans MulEquiv.piUnits

/-- Componentwise action of `PicardGroup.piEquiv` on an invertible family `X : ∀ i, C i`. -/
@[simp, grind =]
theorem piEquiv_apply_mk {ι : Type w} {C : ι → Type u}
    [∀ i, Category.{v} (C i)] [∀ i, MonoidalCategory (C i)]
    (X : ∀ i, C i) (hX : IsInvertible X) (i : ι) :
    piEquiv C (mk X hX) i = mk (X i) (hX.map (Pi.eval C i)) :=
  Units.ext ((Pi.eval C i).mapSkeleton_obj_toSkeleton X)

end Products

section ModulesAndWitnesses

/-- An object `M : SemimoduleCat.{u} R` over a commutative semiring `R` is monoidally invertible
if and only if `Module.Invertible R M`. -/
theorem isInvertible_semimoduleCat_iff {R : Type u} [CommSemiring R] (M : SemimoduleCat.{u} R) :
    IsInvertible M ↔ Module.Invertible R M := by
  rw [isInvertible_iff_exists_right_iso]
  constructor
  · rintro ⟨N, ⟨e⟩⟩
    exact Module.Invertible.left e.toLinearEquivₛ
  · intro hM
    exact ⟨SemimoduleCat.of R (Module.Dual R M),
      ⟨(TensorProduct.comm R M (Module.Dual R M) ≪≫ₗ
        Module.Invertible.linearEquiv R M).toModuleIsoₛ⟩⟩

/-- An object `M : ModuleCat.{u} R` over a commutative ring `R` is monoidally invertible if and
only if `Module.Invertible R M`. -/
theorem isInvertible_moduleCat_iff {R : Type u} [CommRing R] (M : ModuleCat.{u} R) :
    IsInvertible M ↔ Module.Invertible R M := by
  rw [← isInvertible_map_iff_of_equivalence (ModuleCat.equivalenceSemimoduleCat (R := R)),
    isInvertible_semimoduleCat_iff]
  rfl

/-- Canonical multiplicative isomorphism `PicardGroup (SemimoduleCat.{u} R) ≃* CommRing.Pic R`. -/
noncomputable def semimoduleCatEquivCommRingPic (R : Type u) [CommSemiring R] :
    PicardGroup (SemimoduleCat.{u} R) ≃* CommRing.Pic R where
  toEquiv := equivShrink (PicardGroup (SemimoduleCat.{u} R))
  map_mul' x y := by
    change equivShrink (PicardGroup (SemimoduleCat.{u} R)) (x * y) =
      equivShrink (PicardGroup (SemimoduleCat.{u} R))
        ((equivShrink (PicardGroup (SemimoduleCat.{u} R))).symm
            (equivShrink (PicardGroup (SemimoduleCat.{u} R)) x) *
          (equivShrink (PicardGroup (SemimoduleCat.{u} R))).symm
            (equivShrink (PicardGroup (SemimoduleCat.{u} R)) y))
    simp

/-- Evaluating `semimoduleCatEquivCommRingPic R` on an invertible `R`-semimodule class recovers
`CommRing.Pic.mk R M`. -/
@[simp, grind =]
theorem semimoduleCatEquivCommRingPic_mk {R : Type u} [CommSemiring R]
    (M : SemimoduleCat.{u} R) [Module.Invertible R M] :
    semimoduleCatEquivCommRingPic R (mk M ((isInvertible_semimoduleCat_iff M).mpr ‹_›)) =
      CommRing.Pic.mk R M := by
  symm
  rw [CommRing.Pic.mk_eq_iff]
  let p : CommRing.Pic R :=
    semimoduleCatEquivCommRingPic R (mk M ((isInvertible_semimoduleCat_iff M).mpr ‹_›))
  have hmem : (((equivShrink (PicardGroup (SemimoduleCat.{u} R))).symm p :
      PicardGroup (SemimoduleCat.{u} R)) : Skeleton (SemimoduleCat.{u} R)) = toSkeleton M := by
    change (((equivShrink (PicardGroup (SemimoduleCat.{u} R))).symm
      (equivShrink (PicardGroup (SemimoduleCat.{u} R))
        (mk M ((isInvertible_semimoduleCat_iff M).mpr ‹_›))) :
      PicardGroup (SemimoduleCat.{u} R)) : Skeleton (SemimoduleCat.{u} R)) = toSkeleton M
    simp
  have hiso : M ≅ (fromSkeleton (SemimoduleCat.{u} R)).obj
      (((equivShrink (PicardGroup (SemimoduleCat.{u} R))).symm p :
        PicardGroup (SemimoduleCat.{u} R)) : Skeleton (SemimoduleCat.{u} R)) :=
    (toSkeleton_eq_iff.mp hmem.symm).some
  exact ⟨hiso.toLinearEquivₛ⟩

/-- Canonical multiplicative isomorphism `PicardGroup (ModuleCat.{u} R) ≃* CommRing.Pic R` for any
commutative ring `R`. -/
noncomputable def moduleCatEquivCommRingPic (R : Type u) [CommRing R] :
    PicardGroup (ModuleCat.{u} R) ≃* CommRing.Pic R :=
  (congr (ModuleCat.equivalenceSemimoduleCat (R := R))).trans (semimoduleCatEquivCommRingPic R)

/-- Evaluating `moduleCatEquivCommRingPic R` on an invertible `R`-module class recovers
`CommRing.Pic.mk R M`. -/
@[simp, grind =]
theorem moduleCatEquivCommRingPic_mk {R : Type u} [CommRing R]
    (M : ModuleCat.{u} R) [hM : Module.Invertible R M] :
    moduleCatEquivCommRingPic R (mk M ((isInvertible_moduleCat_iff M).mpr hM)) =
      CommRing.Pic.mk R M := by
  rw [moduleCatEquivCommRingPic, MulEquiv.trans_apply, congr_apply, map_mk]
  have _ : Module.Invertible R (ModuleCat.equivalenceSemimoduleCat.functor.obj M) := hM
  exact semimoduleCatEquivCommRingPic_mk (ModuleCat.equivalenceSemimoduleCat.functor.obj M)

/-- The identification `PicardGroup (ModuleCat.{u} R) ≃* CommRing.Pic R` intertwines monoidal
base change `PicardGroup.map (ModuleCat.extendScalars f)` with `CommRing.Pic.mapRingHom f`. -/
theorem moduleCatEquivCommRingPic_map_extendScalars {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (x : PicardGroup (ModuleCat.{u} R)) :
    moduleCatEquivCommRingPic S (map (ModuleCat.extendScalars f) x) =
      CommRing.Pic.mapRingHom f (moduleCatEquivCommRingPic R x) := by
  induction x using ind with
  | h M hM =>
    have hMinv : Module.Invertible R M := (isInvertible_moduleCat_iff M).mp hM
    have hSM : Module.Invertible S ((ModuleCat.extendScalars f).obj M) :=
      (isInvertible_moduleCat_iff _).mp (hM.map (ModuleCat.extendScalars f))
    let _ : Algebra R S := f.toAlgebra
    rw [map_mk, moduleCatEquivCommRingPic_mk, moduleCatEquivCommRingPic_mk]
    change CommRing.Pic.mk S (TensorProduct R S M) =
      CommRing.Pic.mk S (TensorProduct R S (CommRing.Pic.mk R M))
    rw [CommRing.Pic.mk_eq_mk_iff]
    exact ⟨TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S)
      (CommRing.Pic.mk.linearEquiv R M).symm⟩

/-- Over any local commutative ring `R`, the Picard group of `ModuleCat.{u} R` is trivial. -/
instance instSubsingletonModuleCatOfIsLocalRing (R : Type u) [CommRing R] [IsLocalRing R] :
    Subsingleton (PicardGroup (ModuleCat.{u} R)) :=
  (moduleCatEquivCommRingPic R).injective.subsingleton

/-- Over any field `k`, the Picard group `PicardGroup (ModuleCat.{u} k)` is a subsingleton. -/
theorem subsingleton_moduleCat_field (k : Type u) [Field k] :
    Subsingleton (PicardGroup (ModuleCat.{u} k)) :=
  inferInstance

/-- For any monoid `M`, the Picard group of the discrete monoidal category `Discrete M` is
canonically isomorphic to the unit group `Mˣ`. -/
noncomputable def discreteEquivUnits (M : Type u) [Monoid M] :
    PicardGroup (Discrete M) ≃* Mˣ :=
  Units.mapEquiv
    { toFun := Quotient.lift (fun X : Discrete M ↦ X.as) <| by
        rintro ⟨a⟩ ⟨b⟩ ⟨e⟩
        exact Discrete.eq_of_hom e.hom
      invFun := fun a ↦ toSkeleton (Discrete.mk a)
      left_inv := fun x ↦ by
        induction x using Quotient.ind with
        | _ X => cases X; rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun x y ↦ by
        induction x using Quotient.ind with
        | _ X =>
          induction y using Quotient.ind with
          | _ Y =>
            change Quotient.lift _ _ (toSkeleton X * toSkeleton Y) = X.as * Y.as
            rw [← Skeleton.toSkeleton_tensorObj]
            rfl }

/-- For any group `G`, the Picard group of `Discrete G` is canonically isomorphic to `G`. -/
noncomputable def discreteGroupEquiv (G : Type u) [Group G] :
    PicardGroup (Discrete G) ≃* G :=
  (discreteEquivUnits G).trans
    { toFun := Units.val
      invFun := toUnits
      left_inv := fun _ ↦ Units.ext rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }

/-- Equipping `Discrete (Multiplicative ℤ)` with the discrete monoidal structure induced by
addition on `ℤ` yields `PicardGroup (Discrete (Multiplicative ℤ)) ≃* Multiplicative ℤ`. -/
noncomputable def discreteMultiplicativeIntEquiv :
    PicardGroup (Discrete (Multiplicative ℤ)) ≃* Multiplicative ℤ :=
  discreteGroupEquiv (Multiplicative ℤ)

/-- Non-vacuity witness: `PicardGroup (Discrete (Multiplicative ℤ))` is nontrivial. -/
instance instNontrivialDiscreteMultiplicativeInt :
    Nontrivial (PicardGroup (Discrete (Multiplicative ℤ))) :=
  discreteMultiplicativeIntEquiv.symm.injective.nontrivial

end ModulesAndWitnesses
end PicardGroup

namespace MonoidalCategory

/-- Concrete non-invertible witness: for any field `k`, the two-dimensional vector space
`Fin 2 → k` is not invertible in `ModuleCat.{u} k`. -/
theorem not_isInvertible_moduleCat_finTwo (k : Type u) [Field k] :
    ¬ IsInvertible (ModuleCat.of k (Fin 2 → k)) := by
  rw [PicardGroup.isInvertible_moduleCat_iff]
  intro h
  have h1 : Module.finrank k (Fin 2 → k) = 1 := Module.Invertible.finrank_eq_one k (Fin 2 → k)
  have h2 : Module.finrank k (Fin 2 → k) = 2 := by simp
  omega

end MonoidalCategory

end CategoryTheory

/-! ### 3. Filtered inverse-limit topologies on groups and Picard filtrations -/

section GroupFilterBasisFiltration

open Filter Set TopologicalSpace
open scoped Topology

namespace GroupFilterBasis

section NormalSubgroups
variable {G : Type u} [Group G] {ι : Type w} [Preorder ι] [Nonempty ι] [IsDirected ι (· ≤ ·)]

/-- The `GroupFilterBasis` on `G` generated by a directed antitone family of normal subgroups
`V : ι → Subgroup G`. -/
@[to_additive (attr := instance_reducible) ofNormalAddSubgroups
  /-- The `AddGroupFilterBasis` on `G` generated by a directed antitone family of normal additive
  subgroups `V : ι → AddSubgroup G`. -/]
def ofNormalSubgroups (V : ι → Subgroup G) (hanti : Antitone V) [hnorm : ∀ j, (V j).Normal] :
    GroupFilterBasis G where
  sets := Set.range (fun j ↦ (V j : Set G))
  nonempty := Set.range_nonempty _
  inter_sets := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
    exact ⟨(V k : Set G), ⟨k, rfl⟩, Set.subset_inter (hanti hik) (hanti hjk)⟩
  one' := by
    rintro _ ⟨j, rfl⟩
    exact (V j).one_mem
  mul' := by
    rintro _ ⟨j, rfl⟩
    refine ⟨(V j : Set G), ⟨j, rfl⟩, ?_⟩
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact (V j).mul_mem ha hb
  inv' := by
    rintro _ ⟨j, rfl⟩
    exact ⟨(V j : Set G), ⟨j, rfl⟩, fun x hx ↦ (V j).inv_mem hx⟩
  conj' := by
    rintro x₀ _ ⟨j, rfl⟩
    exact ⟨(V j : Set G), ⟨j, rfl⟩, fun x hx ↦ (hnorm j).conj_mem x hx x₀⟩

/-- A set belongs to `ofNormalSubgroups V hanti` if and only if it is the carrier of some `V j`. -/
@[to_additive (attr := simp, grind =) mem_ofNormalAddSubgroups_iff
  /-- A set belongs to `ofNormalAddSubgroups V hanti` if and only if it is the carrier of some
  `V j`. -/]
theorem mem_ofNormalSubgroups_iff {V : ι → Subgroup G} {hanti : Antitone V} [∀ j, (V j).Normal]
    {U : Set G} : U ∈ ofNormalSubgroups V hanti ↔ ∃ j, (V j : Set G) = U := Iff.rfl

/-- The topology induced by `ofNormalSubgroups V hanti` makes `G` a topological group. -/
@[to_additive isTopologicalAddGroup_ofNormalAddSubgroups
  /-- The topology induced by `ofNormalAddSubgroups V hanti` makes `G` an additive topological
  group. -/]
theorem isTopologicalGroup_ofNormalSubgroups (V : ι → Subgroup G) (hanti : Antitone V)
    [∀ j, (V j).Normal] : @IsTopologicalGroup G (ofNormalSubgroups V hanti).topology _ :=
  (ofNormalSubgroups V hanti).isTopologicalGroup

/-- The filtration topology induced by `ofNormalSubgroups V hanti` is Hausdorff (`T2Space`) if
and only if `⨅ j, V j = ⊥`. -/
@[to_additive t2Space_ofNormalAddSubgroups_iff
  /-- The filtration topology induced by `ofNormalAddSubgroups V hanti` is Hausdorff (`T2Space`)
  if and only if `⨅ j, V j = ⊥`. -/]
theorem t2Space_ofNormalSubgroups_iff (V : ι → Subgroup G) (hanti : Antitone V)
    [∀ j, (V j).Normal] :
    @T2Space G (ofNormalSubgroups V hanti).topology ↔ ⨅ j, V j = ⊥ := by
  let _ : TopologicalSpace G := (ofNormalSubgroups V hanti).topology
  rw [(ofNormalSubgroups V hanti).t2Space_iff_sInter_subset rfl, eq_bot_iff]
  constructor
  · intro h x hx
    have hmem : x ∈ ⋂₀ (ofNormalSubgroups V hanti).sets := by
      rintro _ ⟨j, rfl⟩
      exact Subgroup.mem_iInf.mp hx j
    exact h hmem
  · intro h x hx
    exact h (Subgroup.mem_iInf.mpr fun j ↦ hx (V j : Set G) ⟨j, rfl⟩)

/-- Given two directed antitone normal-subgroup filtrations `V` and `W` on `G`, the topology
induced by `V` is finer than that induced by `W` if and only if every `W k` contains some `V i`. -/
@[to_additive topology_ofNormalAddSubgroups_le_iff
  /-- Given two directed antitone normal additive-subgroup filtrations `V` and `W` on `G`, the
  topology induced by `V` is finer than that induced by `W` if and only if every `W k` contains
  some `V i`. -/]
theorem topology_ofNormalSubgroups_le_iff {κ : Type w₂} [Preorder κ] [Nonempty κ]
    [IsDirected κ (· ≤ ·)] (V : ι → Subgroup G) (hV : Antitone V) [∀ i, (V i).Normal]
    (W : κ → Subgroup G) (hW : Antitone W) [∀ k, (W k).Normal] :
    (ofNormalSubgroups V hV).topology ≤ (ofNormalSubgroups W hW).topology ↔
      ∀ k : κ, ∃ i : ι, V i ≤ W k := by
  let B₁ := ofNormalSubgroups V hV
  let B₂ := ofNormalSubgroups W hW
  have hle : B₁.topology ≤ B₂.topology ↔
      @nhds G B₁.topology 1 ≤ @nhds G B₂.topology 1 := by
    rw [le_iff_nhds]
    refine ⟨fun h ↦ h 1, fun h1 x ↦ ?_⟩
    rw [B₁.nhds_eq, B₂.nhds_eq]
    exact Filter.map_mono (by simpa only [← B₁.nhds_one_eq, ← B₂.nhds_one_eq] using h1)
  rw [hle, B₁.nhds_one_hasBasis.le_basis_iff B₂.nhds_one_hasBasis]
  constructor
  · intro h k
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h (W k : Set G) ⟨k, rfl⟩
    exact ⟨i, hi⟩
  · rintro h _ ⟨k, rfl⟩
    obtain ⟨i, hi⟩ := h k
    exact ⟨(V i : Set G), ⟨i, rfl⟩, hi⟩

/-- Two directed antitone normal-subgroup filtrations induce the exact same group topology on `G`
if and only if they mutually refine one another. -/
@[to_additive topology_ofNormalAddSubgroups_eq_iff
  /-- Two directed antitone normal additive-subgroup filtrations induce the exact same additive
  group topology on `G` if and only if they mutually refine one another. -/]
theorem topology_ofNormalSubgroups_eq_iff {κ : Type w₂} [Preorder κ] [Nonempty κ]
    [IsDirected κ (· ≤ ·)] (V : ι → Subgroup G) (hV : Antitone V) [∀ i, (V i).Normal]
    (W : κ → Subgroup G) (hW : Antitone W) [∀ k, (W k).Normal] :
    (ofNormalSubgroups V hV).topology = (ofNormalSubgroups W hW).topology ↔
      (∀ k : κ, ∃ i : ι, V i ≤ W k) ∧ (∀ i : ι, ∃ k : κ, W k ≤ V i) := by
  rw [le_antisymm_iff, topology_ofNormalSubgroups_le_iff, topology_ofNormalSubgroups_le_iff]

/-- Reindexing a directed antitone normal-subgroup filtration along a cofinal monotone map leaves
the induced group topology unchanged. -/
@[to_additive topology_ofNormalAddSubgroups_comp_cofinal
  /-- Reindexing a directed antitone normal additive-subgroup filtration along a cofinal monotone
  map leaves the induced additive group topology unchanged. -/]
theorem topology_ofNormalSubgroups_comp_cofinal {κ : Type w₂} [Preorder κ] [Nonempty κ]
    [IsDirected κ (· ≤ ·)] (V : ι → Subgroup G) (hV : Antitone V) [∀ i, (V i).Normal]
    (g : κ → ι) (hg_mono : Monotone g) (hg_cofinal : ∀ i : ι, ∃ k : κ, i ≤ g k) :
    (ofNormalSubgroups (fun k ↦ V (g k)) (hV.comp_monotone hg_mono)).topology =
      (ofNormalSubgroups V hV).topology := by
  rw [topology_ofNormalSubgroups_eq_iff]
  refine ⟨fun i ↦ ?_, fun k ↦ ⟨g k, le_rfl⟩⟩
  obtain ⟨k, hik⟩ := hg_cofinal i
  exact ⟨k, hV hik⟩

/-- A group homomorphism `φ : G₁ →* G₂` is continuous for normal-subgroup filtration topologies
`V₁` and `V₂` if and only if every `V₂ j` pulls back to a subgroup containing some `V₁ i`. -/
@[to_additive continuous_ofNormalAddSubgroups_iff
  /-- An additive group homomorphism `φ : G₁ →+ G₂` is continuous for normal additive-subgroup
  filtration topologies `V₁` and `V₂` if and only if every `V₂ j` pulls back to a subgroup
  containing some `V₁ i`. -/]
theorem continuous_ofNormalSubgroups_iff {G₁ : Type u₁} {G₂ : Type u₂} [Group G₁] [Group G₂]
    {ι₁ : Type w₁} {ι₂ : Type w₂} [Preorder ι₁] [Nonempty ι₁] [IsDirected ι₁ (· ≤ ·)]
    [Preorder ι₂] [Nonempty ι₂] [IsDirected ι₂ (· ≤ ·)]
    (V₁ : ι₁ → Subgroup G₁) (h₁ : Antitone V₁) [∀ i, (V₁ i).Normal]
    (V₂ : ι₂ → Subgroup G₂) (h₂ : Antitone V₂) [∀ j, (V₂ j).Normal]
    (φ : G₁ →* G₂) :
    @Continuous G₁ G₂ (ofNormalSubgroups V₁ h₁).topology (ofNormalSubgroups V₂ h₂).topology φ ↔
      ∀ j : ι₂, ∃ i : ι₁, V₁ i ≤ (V₂ j).comap φ := by
  let _ : TopologicalSpace G₁ := (ofNormalSubgroups V₁ h₁).topology
  let _ : TopologicalSpace G₂ := (ofNormalSubgroups V₂ h₂).topology
  have _ : IsTopologicalGroup G₁ := (ofNormalSubgroups V₁ h₁).isTopologicalGroup
  have _ : IsTopologicalGroup G₂ := (ofNormalSubgroups V₂ h₂).isTopologicalGroup
  constructor
  · intro hcont j
    have h1 : Tendsto φ (𝓝 1) (𝓝 1) := by
      have hca : ContinuousAt φ 1 := hcont.continuousAt
      rwa [ContinuousAt, map_one] at hca
    rw [(ofNormalSubgroups V₁ h₁).nhds_one_hasBasis.tendsto_iff
      (ofNormalSubgroups V₂ h₂).nhds_one_hasBasis] at h1
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h1 (V₂ j : Set G₂) ⟨j, rfl⟩
    exact ⟨i, fun x hx ↦ hi (x := x) hx⟩
  · intro h
    refine continuous_of_continuousAt_one φ ?_
    rw [ContinuousAt, map_one, (ofNormalSubgroups V₁ h₁).nhds_one_hasBasis.tendsto_iff
      (ofNormalSubgroups V₂ h₂).nhds_one_hasBasis]
    rintro _ ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := h j
    exact ⟨(V₁ i : Set G₁), ⟨i, rfl⟩, fun x hx ↦ hi (x := x) hx⟩

end NormalSubgroups

section KernelFamily
variable {G : Type u} [Group G] {ι : Type w} [Preorder ι] {H : ι → Type u₂} [∀ j, Group (H j)]

/-- If a family of group homomorphisms `f : ∀ j, G →* H j` factors through transition maps
`t : ∀ ⦃i j⦄, i ≤ j → H j →* H i`, then its kernel family `j ↦ (f j).ker` is antitone. -/
@[to_additive /-- If a family of additive group homomorphisms `f : ∀ j, G →+ H j` factors through
transition maps `t : ∀ ⦃i j⦄, i ≤ j → H j →+ H i`, then its kernel family `j ↦ (f j).ker` is
antitone. -/]
theorem antitone_ker_of_factor (f : ∀ j : ι, G →* H j)
    (t : ∀ ⦃i j : ι⦄, i ≤ j → H j →* H i)
    (hfactor : ∀ ⦃i j : ι⦄ (hij : i ≤ j), (t hij).comp (f j) = f i) :
    Antitone (fun j ↦ (f j).ker) := by
  intro i j hij x hx
  rw [MonoidHom.mem_ker] at hx ⊢
  rw [← hfactor hij, MonoidHom.comp_apply, hx, map_one]

/-- The `GroupFilterBasis` on `G` defined by the antitone kernel family of a directed system of
group homomorphisms `f : ∀ j : ι, G →* H j`. -/
@[to_additive (attr := instance_reducible)
  /-- The `AddGroupFilterBasis` on `G` defined by the antitone kernel family of a directed system
  of additive group homomorphisms `f : ∀ j : ι, G →+ H j`. -/]
def ofKernelFamily [Nonempty ι] [IsDirected ι (· ≤ ·)] (f : ∀ j : ι, G →* H j)
    (hanti : Antitone (fun j ↦ (f j).ker)) : GroupFilterBasis G :=
  ofNormalSubgroups (fun j ↦ (f j).ker) hanti

/-- The kernel-filtration topology from `f : ∀ j : ι, G →* H j` is Hausdorff if and only if the
family `f` is jointly injective on `G` (equivalently `⨅ j, (f j).ker = ⊥`). -/
@[to_additive /-- The kernel-filtration topology from `f : ∀ j : ι, G →+ H j` is Hausdorff if and
only if the family `f` is jointly injective on `G` (equivalently `⨅ j, (f j).ker = ⊥`). -/]
theorem t2Space_ofKernelFamily_iff [Nonempty ι] [IsDirected ι (· ≤ ·)] (f : ∀ j : ι, G →* H j)
    (hanti : Antitone (fun j ↦ (f j).ker)) :
    @T2Space G (ofKernelFamily f hanti).topology ↔ ∀ x : G, (∀ j, f j x = 1) → x = 1 := by
  rw [ofKernelFamily, t2Space_ofNormalSubgroups_iff, eq_bot_iff]
  constructor
  · intro h x hx
    exact h (Subgroup.mem_iInf.mpr fun j ↦ hx j)
  · intro h x hx
    exact h x fun j ↦ Subgroup.mem_iInf.mp hx j

end KernelFamily
end GroupFilterBasis

namespace AddGroupFilterBasis

/-- Antitonicity of the `2`-adic kernel filtration on `ℤ`. -/
theorem twoAdicInt_antitone :
    Antitone (fun n : ℕ ↦ (Int.castAddHom (ZMod (2 ^ (n + 1)))).ker) := by
  intro i j hij x hx
  rw [AddMonoidHom.mem_ker, Int.coe_castAddHom, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx ⊢
  have hdvd : (2 ^ (i + 1) : ℤ) ∣ (2 ^ (j + 1) : ℤ) :=
    pow_dvd_pow (2 : ℤ) (Nat.add_le_add_right hij 1)
  exact_mod_cast dvd_trans hdvd (by exact_mod_cast hx)

/-- The `2`-adic inverse-limit additive group filter basis on `ℤ`, induced by the reductions
`ℤ →+ ZMod (2 ^ (n + 1))`. -/
@[instance_reducible]
def twoAdicInt : AddGroupFilterBasis ℤ :=
  ofKernelFamily (fun n : ℕ ↦ Int.castAddHom (ZMod (2 ^ (n + 1)))) twoAdicInt_antitone

/-- Non-vacuity Hausdorff witness: the `2`-adic inverse-limit topology on `ℤ` is Hausdorff. -/
theorem t2Space_twoAdicInt : @T2Space ℤ twoAdicInt.topology := by
  change @T2Space ℤ (ofKernelFamily _ twoAdicInt_antitone).topology
  rw [t2Space_ofKernelFamily_iff]
  intro z hz
  by_contra hne
  have hpos : 0 < z.natAbs := Int.natAbs_pos.mpr hne
  have hlt : z.natAbs < 2 ^ (z.natAbs + 1) :=
    lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have hdvd : (2 ^ (z.natAbs + 1) : ℕ) ∣ z.natAbs := by
    have h0 := hz z.natAbs
    rw [Int.coe_castAddHom, ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    exact Int.natCast_dvd.mp h0
  exact absurd (Nat.le_of_dvd hpos hdvd) (not_le.mpr hlt)

/-- Cofinality witness: restricting the `2`-adic filtration on `ℤ` to even indices `n ↦ 2 * n`
induces the exact same topology on `ℤ`. -/
theorem topology_twoAdicInt_even_eq :
    (ofNormalAddSubgroups (fun n : ℕ ↦ (Int.castAddHom (ZMod (2 ^ (2 * n + 1)))).ker)
      (twoAdicInt_antitone.comp_monotone (fun _ _ h ↦ Nat.mul_le_mul_left 2 h))).topology =
      twoAdicInt.topology :=
  topology_ofNormalAddSubgroups_comp_cofinal
    (fun n : ℕ ↦ (Int.castAddHom (ZMod (2 ^ (n + 1)))).ker) twoAdicInt_antitone
    (fun n ↦ 2 * n) (fun _ _ h ↦ Nat.mul_le_mul_left 2 h)
    (fun n ↦ ⟨n, Nat.le_mul_of_pos_left n (by decide)⟩)

/-- The degenerate constant-zero kernel filtration on `ℤ` (whose every open subgroup is `⊤`). -/
@[instance_reducible]
def constZeroInt : AddGroupFilterBasis ℤ :=
  ofKernelFamily (fun _ : ℕ ↦ (0 : ℤ →+ ZMod 2)) (fun _ _ _ _ h ↦ h)

/-- Non-Hausdorff separation witness: the constant-zero filtration topology on `ℤ` is not
Hausdorff. -/
theorem not_t2Space_constZeroInt : ¬ @T2Space ℤ constZeroInt.topology := by
  change ¬ @T2Space ℤ (ofKernelFamily (fun _ : ℕ ↦ (0 : ℤ →+ ZMod 2)) (fun _ _ _ ↦ le_rfl)).topology
  rw [t2Space_ofKernelFamily_iff]
  · intro h
    exact one_ne_zero (h 1 fun _ ↦ rfl)
  · intro _ _ _; exact le_rfl

end AddGroupFilterBasis

namespace CategoryTheory.PicardGroup

open MonoidalCategory

section Filtration
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {ι : Type w} [Preorder ι] {D : ι → Type u₂}
  [∀ j, Category.{v₂} (D j)] [∀ j, MonoidalCategory (D j)]

/-- A compatible projective tower of strong monoidal functors `F j : C ⥤ D j` factoring up to
natural isomorphism through strong monoidal transition functors `T hij : D j ⥤ D i` has antitone
Picard kernels. -/
theorem antitone_ker_map_of_natIso (F : ∀ j : ι, C ⥤ D j) [∀ j, (F j).Monoidal]
    (T : ∀ ⦃i j : ι⦄, i ≤ j → D j ⥤ D i) [∀ i j (h : i ≤ j), (T h).Monoidal]
    (hcomp : ∀ ⦃i j : ι⦄ (h : i ≤ j), Nonempty (F j ⋙ T h ≅ F i)) :
    Antitone (fun j ↦ (PicardGroup.map (F j)).ker) :=
  GroupFilterBasis.antitone_ker_of_factor (fun j ↦ PicardGroup.map (F j))
    (fun _ _ h ↦ PicardGroup.map (T h)) fun _ _ h ↦ by
      rw [← PicardGroup.map_comp]
      exact PicardGroup.map_eq_of_natIso (hcomp h).some

/-- The inverse-limit `GroupFilterBasis` on `PicardGroup C` induced by a directed family of strong
monoidal projections `F j : C ⥤ D j` with antitone Picard kernels. -/
@[instance_reducible]
noncomputable def filtrationGroupFilterBasis [Nonempty ι] [IsDirected ι (· ≤ ·)]
    (F : ∀ j : ι, C ⥤ D j) [∀ j, (F j).Monoidal]
    (hanti : Antitone (fun j ↦ (PicardGroup.map (F j)).ker)) :
    GroupFilterBasis (PicardGroup C) :=
  GroupFilterBasis.ofKernelFamily (fun j ↦ PicardGroup.map (F j)) hanti

/-- The Picard filtration topology induced by `F : ∀ j, C ⥤ D j` is Hausdorff if and only if every
invertible object `X : C` that becomes trivial in every `D j` is already isomorphic to `𝟙_ C`. -/
theorem t2Space_filtration_iff [Nonempty ι] [IsDirected ι (· ≤ ·)]
    (F : ∀ j : ι, C ⥤ D j) [∀ j, (F j).Monoidal]
    (hanti : Antitone (fun j ↦ (PicardGroup.map (F j)).ker)) :
    @T2Space (PicardGroup C) (filtrationGroupFilterBasis F hanti).topology ↔
      ∀ (X : C), IsInvertible X → (∀ j, Nonempty ((F j).obj X ≅ 𝟙_ (D j))) →
        Nonempty (X ≅ 𝟙_ C) := by
  change @T2Space (PicardGroup C) (GroupFilterBasis.ofKernelFamily _ hanti).topology ↔ _
  rw [GroupFilterBasis.t2Space_ofKernelFamily_iff]
  constructor
  · intro h X hX hFX
    rw [← mk_eq_one_iff hX]
    refine h (mk X hX) fun j ↦ ?_
    rw [map_mk, mk_eq_one_iff]
    exact hFX j
  · intro h u hu
    induction u using ind with
    | h X hX =>
      rw [mk_eq_one_iff]
      refine h X hX fun j ↦ ?_
      have hj := hu j
      rwa [map_mk, mk_eq_one_iff] at hj

end Filtration
end CategoryTheory.PicardGroup

end GroupFilterBasisFiltration
