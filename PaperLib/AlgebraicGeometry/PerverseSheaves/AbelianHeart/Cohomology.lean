module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.AbelianHeart.Basic
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Triangulated.TStructure.AbelianSubcategory
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-!
# BBDG Abelianity of the Heart, `t`-Cohomology Functors, and Bounded Non-Degeneracy

This module proves the Beilinson--Bernstein--Deligne--Gabber (BBDG) abelianity of the heart
`t.heart.FullSubcategory` of a `t`-structure `t` on a triangulated category `C`, characterizes short
exact sequences in the heart via distinguished triangles in `C`, constructs the degree-`0` and
shifted `t`-cohomology functors `H^0_t` and `H^n_t`, establishes homological exactness of `H^0_t`
and its long exact sequence, and proves bounded non-degeneracy.

## Main declarations

- `CategoryTheory.Triangulated.TStructure.heart_exists_admissible_triangle`,
  `admissibleMorphism_heart_eq_top`, `instAbelianHeartFullSubcategory`,
  `heart_shortExact_iff_exists_distTriang`.
- `CategoryTheory.Triangulated.TStructure.heartCohomology₀`, `heartCohomology₀CompιIso`,
  `heartCohomology₀LE`, `heartCohomology₀IsoLE`, `heartCohomology`,
  `instShiftSequenceHeartCohomology₀`, `ιCompHeartCohomology₀Iso`.
- `CategoryTheory.Triangulated.TStructure.isZero_heartCohomology₀_obj_of_isLE`,
  `isZero_heartCohomology₀_obj_of_isGE`, `instIsHomologicalHeartCohomology₀`, `heartCohomologyδ`,
  `heartCohomology_exact₂`, `heartCohomology_exact₃`, `heartCohomology_exact₁`.
- `CategoryTheory.Triangulated.TStructure.isZero_iff_forall_isZero_heartCohomology_of_isGE_of_isLE`,
  `isZero_iff_forall_isZero_heartCohomology_of_bounded`, `isNonDegenerate_of_bounded_eq_top`.
-/

@[expose] public section

universe v u

open CategoryTheory Category Limits Pretriangulated Triangulated ZeroObject Preadditive

namespace CategoryTheory.Triangulated.TStructure

/-! ### BBDG abelianity of the heart and homological `t`-cohomology functors -/

section Helpers

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)

private lemma comp_zero_of_heartCohomology₀LE_comp_zero {A : C} {Y Z : C} [t.IsGE Y 0] [t.IsGE Z 0]
    (x : A ⟶ (t.truncLE 0).obj ((t.truncGE 0).obj Y)) (f : Y ⟶ Z)
    (hx : x ≫ (t.truncLE 0).map ((t.truncGE 0).map f) = 0) :
    (x ≫ (t.truncLEι 0).app ((t.truncGE 0).obj Y) ≫ inv ((t.truncGEπ 0).app Y)) ≫ f = 0 := by
  have hnatπ := t.truncGEπ_naturality 0 f
  have hnatLE := (t.truncLEι 0).naturality ((t.truncGE 0).map f)
  dsimp at hnatLE
  rw [← cancel_mono ((t.truncGEπ 0).app Z), zero_comp]
  calc ((x ≫ (t.truncLEι 0).app ((t.truncGE 0).obj Y) ≫ inv ((t.truncGEπ 0).app Y)) ≫ f) ≫
          (t.truncGEπ 0).app Z
      = x ≫ ((t.truncLEι 0).app ((t.truncGE 0).obj Y) ≫ (t.truncGE 0).map f) := by
        rw [assoc, assoc, assoc, ← hnatπ, ← assoc (inv _), IsIso.inv_hom_id, id_comp]
    _ = (x ≫ (t.truncLE 0).map ((t.truncGE 0).map f)) ≫
          (t.truncLEι 0).app ((t.truncGE 0).obj Z) := by rw [← hnatLE, assoc]
    _ = 0 := by rw [hx, zero_comp]

private lemma comp_zero_of_heartCohomology₀_comp_zero {B : C} {X Y : C} [t.IsLE X 0] [t.IsLE Y 0]
    (f : X ⟶ Y) (x : (t.truncGE 0).obj ((t.truncLE 0).obj Y) ⟶ B)
    (hx : (t.truncGE 0).map ((t.truncLE 0).map f) ≫ x = 0) :
    f ≫ inv ((t.truncLEι 0).app Y) ≫ (t.truncGEπ 0).app ((t.truncLE 0).obj Y) ≫ x = 0 := by
  have hnat := (t.truncLEι 0).naturality f
  have hnatπ := t.truncGEπ_naturality 0 ((t.truncLE 0).map f)
  dsimp at hnat
  rw [← cancel_epi ((t.truncLEι 0).app X), comp_zero]
  calc (t.truncLEι 0).app X ≫ f ≫
          inv ((t.truncLEι 0).app Y) ≫ (t.truncGEπ 0).app ((t.truncLE 0).obj Y) ≫ x
      = ((t.truncLE 0).map f ≫ (t.truncGEπ 0).app ((t.truncLE 0).obj Y)) ≫ x := by
        rw [← assoc, ← hnat, assoc, ← assoc ((t.truncLEι 0).app Y), IsIso.hom_inv_id, id_comp,
          assoc]
    _ = (t.truncGEπ 0).app ((t.truncLE 0).obj X) ≫
          ((t.truncGE 0).map ((t.truncLE 0).map f) ≫ x) := by rw [← hnatπ, assoc]
    _ = 0 := by rw [hx, comp_zero]

end Helpers

section Triangulated

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  (t : TStructure C)

/-- Every morphism `f₁ : X₁ ⟶ X₂` in `t.heart.FullSubcategory` is admissible in the sense of BBDG:
completing `ι.map f₁` to a distinguished triangle `ι X₁ ⟶ ι X₂ ⟶ X₃ ⟶ (ι X₁)⟦1⟧` in `C`, the
objects `K = ((t.truncLT 0).obj X₃)⟦-1⟧` and `Q = (t.truncGE 0).obj X₃` lie in `t.heart` and fit
into a distinguished triangle `(ι K)⟦1⟧ ⟶ X₃ ⟶ ι Q ⟶ (ι K)⟦1⟧⟦1⟧`. -/
theorem heart_exists_admissible_triangle {X₁ X₂ : t.heart.FullSubcategory} (f₁ : X₁ ⟶ X₂)
    {X₃ : C} (f₂ : t.heart.ι.obj X₂ ⟶ X₃) (f₃ : X₃ ⟶ (t.heart.ι.obj X₁)⟦(1 : ℤ)⟧)
    (hT : Triangle.mk (t.heart.ι.map f₁) f₂ f₃ ∈ distTriang C) :
    ∃ (hK : t.heart (((t.truncLT 0).obj X₃)⟦(-1 : ℤ)⟧))
      (hQ : t.heart ((t.truncGE 0).obj X₃)),
      let K : t.heart.FullSubcategory := ⟨((t.truncLT 0).obj X₃)⟦(-1 : ℤ)⟧, hK⟩
      let Q : t.heart.FullSubcategory := ⟨(t.truncGE 0).obj X₃, hQ⟩
      ∃ (α : (t.heart.ι.obj K)⟦(1 : ℤ)⟧ ⟶ X₃) (β : X₃ ⟶ t.heart.ι.obj Q)
        (γ : t.heart.ι.obj Q ⟶ (t.heart.ι.obj K)⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧),
        Triangle.mk α β γ ∈ distTriang C := by
  obtain ⟨hLE, hGE⟩ := t.heart_cocone_isLE_and_isGE f₁ f₂ f₃ hT
  have : t.IsLE ((t.truncLT 0).obj X₃) (-1) := t.isLE_truncLT_obj X₃ 0 (-1) (by lia)
  have hK : t.heart (((t.truncLT 0).obj X₃)⟦(-1 : ℤ)⟧) :=
    (t.mem_heart_iff _).2 ⟨t.isLE_shift _ (-1) (-1) 0 (by lia), t.isGE_shift _ (-1) (-1) 0 (by lia)⟩
  have hQ : t.heart ((t.truncGE 0).obj X₃) := (t.mem_heart_iff _).2 ⟨inferInstance, inferInstance⟩
  let K : t.heart.FullSubcategory := ⟨((t.truncLT 0).obj X₃)⟦(-1 : ℤ)⟧, hK⟩
  let Q : t.heart.FullSubcategory := ⟨(t.truncGE 0).obj X₃, hQ⟩
  let eK : (t.heart.ι.obj K)⟦(1 : ℤ)⟧ ≅ (t.truncLT 0).obj X₃ :=
    shiftNegShift ((t.truncLT 0).obj X₃) (1 : ℤ)
  have hT₀ : Triangle.mk ((t.truncLTι 0).app X₃) ((t.truncGEπ 0).app X₃)
      ((t.truncGEδLT 0).app X₃) ∈ distTriang C := t.triangleLTGE_distinguished 0 X₃
  refine ⟨hK, hQ, eK.hom ≫ (t.truncLTι 0).app X₃, (t.truncGEπ 0).app X₃,
    (t.truncGEδLT 0).app X₃ ≫ eK.inv⟦(1 : ℤ)⟧', isomorphic_distinguished _ hT₀ _ ?_⟩
  refine Triangle.isoMk _ _ eK (Iso.refl _) (Iso.refl _)
    (by dsimp; rw [comp_id]) (by dsimp [Q]; rw [comp_id, id_comp]) ?_
  dsimp [K, Q]
  rw [assoc, ← (shiftFunctor C (1 : ℤ)).map_comp, eK.inv_hom_id,
    (shiftFunctor C (1 : ℤ)).map_id, comp_id, id_comp]

/-- Every morphism in `t.heart.FullSubcategory` is admissible with respect to `t.heart.ι`. -/
theorem admissibleMorphism_heart_eq_top :
    AbelianSubcategory.admissibleMorphism t.heart.ι = ⊤ := by
  rw [eq_top_iff]
  intro X₁ X₂ f₁ _ X₃ f₂ f₃ hT
  obtain ⟨hK, hQ, α, β, γ, hT'⟩ := t.heart_exists_admissible_triangle f₁ f₂ f₃ hT
  exact ⟨⟨_, hK⟩, ⟨_, hQ⟩, α, β, γ, hT'⟩

/-- **BBDG Abelianity Theorem**: the heart `t.heart.FullSubcategory` of any `t`-structure `t` on a
triangulated category `C` is an abelian category. -/
noncomputable instance instAbelianHeartFullSubcategory : Abelian t.heart.FullSubcategory :=
  AbelianSubcategory.abelian t.heart.ι
    (fun _ _ _ f hn ↦ t.heart_hom_shift_neg_eq_zero f hn)
    t.admissibleMorphism_heart_eq_top

/-- A short complex `X₁ ⟶ X₂ ⟶ X₃` in `t.heart.FullSubcategory` is short exact if and only if its
image under `t.heart.ι` extends to a distinguished triangle `ι X₁ ⟶ ι X₂ ⟶ ι X₃ ⟶ (ι X₁)⟦1⟧` in
`C`. -/
theorem heart_shortExact_iff_exists_distTriang (S : ShortComplex t.heart.FullSubcategory) :
    S.ShortExact ↔ ∃ δ : t.heart.ι.obj S.X₃ ⟶ (t.heart.ι.obj S.X₁)⟦(1 : ℤ)⟧,
      Triangle.mk (t.heart.ι.map S.f) (t.heart.ι.map S.g) δ ∈ distTriang C := by
  constructor
  · intro hS
    have := hS.epi_g
    obtain ⟨X₁', i, δ', hT'⟩ := AbelianSubcategory.exists_distinguished_triangle_of_epi
      (fun _ _ _ f hn ↦ t.heart_hom_shift_neg_eq_zero f hn)
      t.admissibleMorphism_heart_eq_top S.g
    have hK' := AbelianSubcategory.isLimitKernelForkOfDistTriang
      (fun _ _ _ f hn ↦ t.heart_hom_shift_neg_eq_zero f hn) i S.g δ' hT'
    let e : S.X₁ ≅ X₁' := IsLimit.conePointUniqueUpToIso hS.fIsKernel hK'
    have he : e.hom ≫ i = S.f :=
      IsLimit.conePointUniqueUpToIso_hom_comp hS.fIsKernel hK' WalkingParallelPair.zero
    refine ⟨δ' ≫ (t.heart.ι.map e.inv)⟦(1 : ℤ)⟧', isomorphic_distinguished _ hT' _ ?_⟩
    refine Triangle.isoMk _ _ (t.heart.ι.mapIso e) (Iso.refl _) (Iso.refl _)
      (by dsimp; simpa using (t.heart.ι.congr_map he).symm) (by dsimp; rw [comp_id, id_comp]) ?_
    dsimp
    rw [id_comp, assoc, ← (shiftFunctor C (1 : ℤ)).map_comp, ObjectProperty.isoInv_hom_id_hom,
      (shiftFunctor C (1 : ℤ)).map_id, comp_id]
  · rintro ⟨δ, hT⟩
    have h1 := S.exact_and_mono_f_iff_f_is_kernel.2
      ⟨AbelianSubcategory.isLimitKernelForkOfDistTriang
        (fun _ _ _ f hn ↦ t.heart_hom_shift_neg_eq_zero f hn) S.f S.g δ hT⟩
    have h2 := S.exact_and_epi_g_iff_g_is_cokernel.2
      ⟨AbelianSubcategory.isColimitCokernelCoforkOfDistTriang
        (fun _ _ _ f hn ↦ t.heart_hom_shift_neg_eq_zero f hn) S.f S.g δ hT⟩
    exact ShortComplex.ShortExact.mk' h1.1 h1.2 h2.2

/-- The degree-`0` `t`-cohomology functor `H^0_t : C ⥤ t.heart.FullSubcategory`, defined as the lift
of the composite truncation `t.truncGELE 0 0 = t.truncLE 0 ⋙ t.truncGE 0` into `t.heart`. -/
noncomputable def heartCohomology₀ : C ⥤ t.heart.FullSubcategory :=
  t.heart.lift (t.truncGELE 0 0) fun _ ↦ (t.mem_heart_iff _).2 ⟨inferInstance, inferInstance⟩
  deriving Functor.Additive

/-- Definitional unfolding of `t.heartCohomology₀`. -/
lemma heartCohomology₀_def :
    t.heartCohomology₀ =
      t.heart.lift (t.truncGELE 0 0)
        fun _ ↦ (t.mem_heart_iff _).2 ⟨inferInstance, inferInstance⟩ := rfl

/-- The underlying object in `C` of `t.heartCohomology₀.obj X` is
`(t.truncGE 0).obj ((t.truncLE 0).obj X)`. -/
@[simp, grind =]
lemma heartCohomology₀_obj_obj (X : C) :
    (t.heartCohomology₀.obj X).obj = (t.truncGE 0).obj ((t.truncLE 0).obj X) := rfl

/-- The underlying morphism in `C` of `t.heartCohomology₀.map f` is
`(t.truncGE 0).map ((t.truncLE 0).map f)`. -/
@[simp, grind =]
lemma heartCohomology₀_map_hom {X Y : C} (f : X ⟶ Y) :
    (t.heartCohomology₀.map f).hom = (t.truncGE 0).map ((t.truncLE 0).map f) := rfl

/-- Canonical natural isomorphism `t.heartCohomology₀ ⋙ t.heart.ι ≅ t.truncGELE 0 0`. -/
noncomputable def heartCohomology₀CompιIso :
    t.heartCohomology₀ ⋙ t.heart.ι ≅ t.truncGELE 0 0 :=
  t.heart.liftCompιIso _ _

/-- The opposite-order degree-`0` `t`-cohomology functor lifting
`t.truncLEGE 0 0 = t.truncGE 0 ⋙ t.truncLE 0` into `t.heart`. -/
noncomputable def heartCohomology₀LE : C ⥤ t.heart.FullSubcategory :=
  t.heart.lift (t.truncLEGE 0 0) fun _ ↦ (t.mem_heart_iff _).2
    ⟨by dsimp; infer_instance, by dsimp; infer_instance⟩
  deriving Functor.Additive

/-- Definitional unfolding of `t.heartCohomology₀LE`. -/
lemma heartCohomology₀LE_def :
    t.heartCohomology₀LE =
      t.heart.lift (t.truncLEGE 0 0) fun _ ↦ (t.mem_heart_iff _).2
        ⟨by dsimp; infer_instance, by dsimp; infer_instance⟩ := rfl

/-- The underlying object in `C` of `t.heartCohomology₀LE.obj X` is
`(t.truncLE 0).obj ((t.truncGE 0).obj X)`. -/
@[simp, grind =]
lemma heartCohomology₀LE_obj_obj (X : C) :
    (t.heartCohomology₀LE.obj X).obj = (t.truncLE 0).obj ((t.truncGE 0).obj X) := rfl

/-- The underlying morphism in `C` of `t.heartCohomology₀LE.map f` is
`(t.truncLE 0).map ((t.truncGE 0).map f)`. -/
@[simp, grind =]
lemma heartCohomology₀LE_map_hom {X Y : C} (f : X ⟶ Y) :
    (t.heartCohomology₀LE.map f).hom = (t.truncLE 0).map ((t.truncGE 0).map f) := rfl

/-- Canonical natural isomorphism `t.heartCohomology₀ ≅ t.heartCohomology₀LE` lifted from
`t.truncGELEIsoLEGE 0 0 : t.truncGELE 0 0 ≅ t.truncLEGE 0 0`. -/
noncomputable def heartCohomology₀IsoLE : t.heartCohomology₀ ≅ t.heartCohomology₀LE :=
  (t.heart.fullyFaithfulι.whiskeringRight C).preimageIso (t.truncGELEIsoLEGE 0 0)

/-- The degree-`n` `t`-cohomology functor `H^n_t : C ⥤ t.heart.FullSubcategory`, defined as
`shiftFunctor C n ⋙ t.heartCohomology₀`. -/
noncomputable def heartCohomology (n : ℤ) : C ⥤ t.heart.FullSubcategory :=
  shiftFunctor C n ⋙ t.heartCohomology₀
  deriving Functor.Additive

/-- Definitional unfolding of `t.heartCohomology n`. -/
lemma heartCohomology_def (n : ℤ) :
    t.heartCohomology n = shiftFunctor C n ⋙ t.heartCohomology₀ := rfl

/-- On objects, `(t.heartCohomology n).obj X` equals `t.heartCohomology₀.obj (X⟦n⟧)`. -/
@[simp, grind =]
lemma heartCohomology_obj (n : ℤ) (X : C) :
    (t.heartCohomology n).obj X = t.heartCohomology₀.obj (X⟦n⟧) := rfl

/-- On morphisms, `(t.heartCohomology n).map f` equals `t.heartCohomology₀.map (f⟦n⟧')`. -/
@[simp, grind =]
lemma heartCohomology_map (n : ℤ) {X Y : C} (f : X ⟶ Y) :
    (t.heartCohomology n).map f = t.heartCohomology₀.map (f⟦n⟧') := rfl

/-- Tautological `ℤ`-shift sequence on `t.heartCohomology₀` whose `n`-th shifted functor is
definitionally `t.heartCohomology n`. -/
noncomputable instance instShiftSequenceHeartCohomology₀ :
    t.heartCohomology₀.ShiftSequence ℤ :=
  Functor.ShiftSequence.tautological t.heartCohomology₀ ℤ

/-- The `n`-th shifted functor of `t.heartCohomology₀` equals `t.heartCohomology n`. -/
@[simp, grind =]
lemma shift_heartCohomology₀ (n : ℤ) :
    t.heartCohomology₀.shift n = t.heartCohomology n := rfl

/-- On objects of the heart, `H^0_t ∘ ι` is naturally isomorphic to the identity functor
`𝟭 t.heart.FullSubcategory`. -/
noncomputable def ιCompHeartCohomology₀Iso :
    t.heart.ι ⋙ t.heartCohomology₀ ≅ 𝟭 t.heart.FullSubcategory :=
  NatIso.ofComponents
    (fun X ↦ by
      have : t.IsLE X.obj 0 := ((t.mem_heart_iff X.obj).1 X.2).1
      have : t.IsGE X.obj 0 := ((t.mem_heart_iff X.obj).1 X.2).2
      exact t.heart.isoMk ((t.truncGE 0).mapIso (asIso ((t.truncLEι 0).app X.obj)) ≪≫
        (asIso ((t.truncGEπ 0).app X.obj)).symm))
    fun {X Y} f ↦ by
      have : t.IsLE X.obj 0 := ((t.mem_heart_iff X.obj).1 X.2).1
      have : t.IsGE X.obj 0 := ((t.mem_heart_iff X.obj).1 X.2).2
      have : t.IsLE Y.obj 0 := ((t.mem_heart_iff Y.obj).1 Y.2).1
      have : t.IsGE Y.obj 0 := ((t.mem_heart_iff Y.obj).1 Y.2).2
      apply ObjectProperty.hom_ext
      have hnatLE := (t.truncLEι 0).naturality f.hom
      have hnatπ := t.truncGEπ_naturality 0 f.hom
      dsimp at hnatLE
      change (t.truncGE 0).map ((t.truncLE 0).map f.hom) ≫
          ((t.truncGE 0).map ((t.truncLEι 0).app Y.obj) ≫ inv ((t.truncGEπ 0).app Y.obj)) =
        ((t.truncGE 0).map ((t.truncLEι 0).app X.obj) ≫ inv ((t.truncGEπ 0).app X.obj)) ≫ f.hom
      rw [← cancel_mono ((t.truncGEπ 0).app Y.obj)]
      calc ((t.truncGE 0).map ((t.truncLE 0).map f.hom) ≫
              ((t.truncGE 0).map ((t.truncLEι 0).app Y.obj) ≫ inv ((t.truncGEπ 0).app Y.obj))) ≫
              (t.truncGEπ 0).app Y.obj
          = (t.truncGE 0).map ((t.truncLE 0).map f.hom ≫ (t.truncLEι 0).app Y.obj) := by
            simp only [assoc, IsIso.inv_hom_id, comp_id, ← (t.truncGE 0).map_comp]
        _ = (t.truncGE 0).map ((t.truncLEι 0).app X.obj) ≫ (t.truncGE 0).map f.hom := by
            rw [hnatLE, (t.truncGE 0).map_comp]
        _ = (((t.truncGE 0).map ((t.truncLEι 0).app X.obj) ≫ inv ((t.truncGEπ 0).app X.obj)) ≫
              f.hom) ≫ (t.truncGEπ 0).app Y.obj := by
            rw [assoc, assoc, ← hnatπ, ← assoc (inv _), IsIso.inv_hom_id, id_comp]

/-- Degree-`0` `t`-cohomology vanishes on `C^{≤ -1}`. -/
theorem isZero_heartCohomology₀_obj_of_isLE (Y : C) [t.IsLE Y (-1)] :
    IsZero (t.heartCohomology₀.obj Y) :=
  IsZero.of_full_of_faithful_of_isZero t.heart.ι _
    (t.isZero_truncGE_obj_of_isLE (-1) 0 (by lia) ((t.truncLE 0).obj Y))

/-- Degree-`0` `t`-cohomology vanishes on `C^{≥ 1}`. -/
theorem isZero_heartCohomology₀_obj_of_isGE (Y : C) [t.IsGE Y 1] :
    IsZero (t.heartCohomology₀.obj Y) :=
  IsZero.of_full_of_faithful_of_isZero t.heart.ι _
    ((t.truncGE 0).map_isZero (t.isZero_truncLE_obj_of_isGE 0 1 (by lia) Y))

private lemma isLimit_heartCohomology₀LE_of_all_ge_zero (T : Triangle C) (hT : T ∈ distTriang C)
    (_ : t.IsGE T.obj₁ 0) (_ : t.IsGE T.obj₂ 0) (_ : t.IsGE T.obj₃ 0) :
    Nonempty (IsLimit (KernelFork.ofι (t.heartCohomology₀LE.map T.mor₁)
      (by rw [← Functor.map_comp, comp_distTriang_mor_zero₁₂ _ hT, Functor.map_zero]))) := by
  have liftAux : ∀ {A : t.heart.FullSubcategory} (x : A ⟶ t.heartCohomology₀LE.obj T.obj₂),
      x ≫ t.heartCohomology₀LE.map T.mor₂ = 0 →
      ∃ l : A ⟶ t.heartCohomology₀LE.obj T.obj₁,
        l ≫ t.heartCohomology₀LE.map T.mor₁ = x := by
    intro A x hx
    have : t.IsLE A.obj 0 := ((t.mem_heart_iff A.obj).1 A.2).1
    let xh : A.obj ⟶ (t.truncLE 0).obj ((t.truncGE 0).obj T.obj₂) := x.hom
    have hx' : xh ≫ (t.truncLE 0).map ((t.truncGE 0).map T.mor₂) = 0 := by
      have h0 := t.heart.ι.congr_map hx
      rwa [t.heart.ι.map_comp, t.heart.ι.map_zero] at h0
    obtain ⟨φ₁, hφ₁⟩ := Triangle.coyoneda_exact₂ _ hT _
      (t.comp_zero_of_heartCohomology₀LE_comp_zero xh T.mor₂ hx')
    refine ⟨ObjectProperty.homMk (t.liftTruncLE (φ₁ ≫ (t.truncGEπ 0).app T.obj₁) 0), ?_⟩
    apply ObjectProperty.hom_ext
    change t.liftTruncLE (φ₁ ≫ (t.truncGEπ 0).app T.obj₁) 0 ≫
      (t.truncLE 0).map ((t.truncGE 0).map T.mor₁) = xh
    apply t.to_truncLE_obj_ext
    have hnatLE := (t.truncLEι 0).naturality ((t.truncGE 0).map T.mor₁)
    have hnatπ := t.truncGEπ_naturality 0 T.mor₁
    dsimp at hnatLE
    rw [assoc, hnatLE, t.liftTruncLE_ι_assoc, assoc, hnatπ, ← assoc φ₁, ← hφ₁,
      assoc, assoc, IsIso.inv_hom_id, comp_id]
  have mono_mor₁ : Mono (t.heartCohomology₀LE.map T.mor₁) := by
    rw [mono_iff_cancel_zero]
    intro A m hm
    have hAle : t.IsLE A.obj 0 := ((t.mem_heart_iff A.obj).1 A.2).1
    let mh : A.obj ⟶ (t.truncLE 0).obj ((t.truncGE 0).obj T.obj₁) := m.hom
    have hm' : mh ≫ (t.truncLE 0).map ((t.truncGE 0).map T.mor₁) = 0 := by
      have h0 := t.heart.ι.congr_map hm
      rwa [t.heart.ι.map_comp, t.heart.ι.map_zero] at h0
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) _
      (t.comp_zero_of_heartCohomology₀LE_comp_zero mh T.mor₁ hm')
    have hg0 : g = 0 :=
      t.zero_of_isLE_of_isGE g 0 1 (by lia) hAle (t.isGE_shift T.obj₃ 0 (-1) 1 (by lia))
    rw [hg0, zero_comp] at hg
    apply ObjectProperty.hom_ext
    change mh = (0 : A.obj ⟶ (t.truncLE 0).obj ((t.truncGE 0).obj T.obj₁))
    exact t.to_truncLE_obj_ext (by
      rw [zero_comp, ← cancel_mono (inv ((t.truncGEπ 0).app T.obj₁)), zero_comp, assoc]; exact hg)
  exact ⟨KernelFork.IsLimit.ofι _ _
    (fun x hx ↦ (liftAux x hx).choose)
    (fun x hx ↦ (liftAux x hx).choose_spec)
    fun x hx m hm ↦ by
      rw [← cancel_mono (t.heartCohomology₀LE.map T.mor₁), hm, (liftAux x hx).choose_spec]⟩

private lemma exact_and_mono_heartCohomology₀_of_isGE_zero (T : Triangle C) (hT : T ∈ distTriang C)
    (h₃ : t.IsGE T.obj₃ 0) :
    ((shortComplexOfDistTriangle T hT).map t.heartCohomology₀).Exact ∧
      Mono (((shortComplexOfDistTriangle T hT).map t.heartCohomology₀).f) := by
  rw [ShortComplex.exact_and_mono_f_iff_of_iso
    (ShortComplex.mapNatIso _ t.heartCohomology₀IsoLE)]
  obtain ⟨W, gW, hW, hTW⟩ := distinguished_cocone_triangle ((t.truncLTι 0).app T.obj₁ ≫ T.mor₁)
  let H := someOctahedron rfl (t.triangleLTGE_distinguished 0 T.obj₁) hT hTW
  have hW_ge : t.IsGE W 0 := t.isGE₂ _ H.mem 0 (by dsimp; infer_instance) h₃
  have hisoY : IsIso ((t.truncGE 0).map gW) :=
    t.isIso₂_truncGE_map_of_isLE _ hTW (-1) 0 (by lia) (t.isLE_truncLT_obj T.obj₁ 0 (-1) (by lia))
  have hisoH : IsIso (t.heartCohomology₀LE.map gW) :=
    (ObjectProperty.isIso_hom_iff _).1 ((t.truncLE 0).map_isIso ((t.truncGE 0).map gW))
  let T' : Triangle C := Triangle.mk H.m₁ H.m₃ (T.mor₃ ≫ ((t.truncGEπ 0).app T.obj₁)⟦(1 : ℤ)⟧')
  have hT' : T' ∈ distTriang C := H.mem
  have h_exact_mono' :=
    ((shortComplexOfDistTriangle T' hT').map
      t.heartCohomology₀LE).exact_and_mono_f_iff_f_is_kernel.2
      ⟨(t.isLimit_heartCohomology₀LE_of_all_ge_zero T' hT'
        (by dsimp [T']; infer_instance) hW_ge h₃).some⟩
  have hisoX₀ : IsIso ((t.truncGE 0).map ((t.truncGEπ 0).app T.obj₁)) :=
    t.isIso_truncGE_map_truncGEπ_app 0 0 le_rfl T.obj₁
  have hisoX : IsIso (t.heartCohomology₀LE.map ((t.truncGEπ 0).app T.obj₁)) :=
    (ObjectProperty.isIso_hom_iff _).1 ((t.truncLE 0).map_isIso _)
  let eSC : (shortComplexOfDistTriangle T hT).map t.heartCohomology₀LE ≅
      (shortComplexOfDistTriangle T' hT').map t.heartCohomology₀LE :=
    ShortComplex.isoMk
      (@asIso _ _ _ _ (t.heartCohomology₀LE.map ((t.truncGEπ 0).app T.obj₁)) hisoX)
      (@asIso _ _ _ _ (t.heartCohomology₀LE.map gW) hisoH) (Iso.refl _)
      (by dsimp [T', shortComplexOfDistTriangle]; simp only [← Functor.map_comp, H.comm₁])
      (by dsimp [T', shortComplexOfDistTriangle]; simp only [comp_id, ← Functor.map_comp, H.comm₃])
  exact (ShortComplex.exact_and_mono_f_iff_of_iso eSC).2 h_exact_mono'

private lemma isColimit_heartCohomology₀_of_all_le_zero (T : Triangle C) (hT : T ∈ distTriang C)
    (_ : t.IsLE T.obj₁ 0) (_ : t.IsLE T.obj₂ 0) (_ : t.IsLE T.obj₃ 0) :
    Nonempty (IsColimit (CokernelCofork.ofπ (t.heartCohomology₀.map T.mor₂)
      (by rw [← Functor.map_comp, comp_distTriang_mor_zero₁₂ _ hT, Functor.map_zero]))) := by
  have descAux : ∀ {B : t.heart.FullSubcategory} (x : t.heartCohomology₀.obj T.obj₂ ⟶ B),
      t.heartCohomology₀.map T.mor₁ ≫ x = 0 →
      ∃ d : t.heartCohomology₀.obj T.obj₃ ⟶ B,
        t.heartCohomology₀.map T.mor₂ ≫ d = x := by
    intro B x hx
    have : t.IsGE B.obj 0 := ((t.mem_heart_iff B.obj).1 B.2).2
    let xh : (t.truncGE 0).obj ((t.truncLE 0).obj T.obj₂) ⟶ B.obj := x.hom
    have hx' : (t.truncGE 0).map ((t.truncLE 0).map T.mor₁) ≫ xh = 0 := by
      have h0 := t.heart.ι.congr_map hx
      rwa [t.heart.ι.map_comp, t.heart.ι.map_zero] at h0
    obtain ⟨ψ₃, hψ₃⟩ := Triangle.yoneda_exact₂ _ hT _
      (t.comp_zero_of_heartCohomology₀_comp_zero T.mor₁ xh hx')
    refine ⟨ObjectProperty.homMk (t.descTruncGE ((t.truncLEι 0).app T.obj₃ ≫ ψ₃) 0), ?_⟩
    apply ObjectProperty.hom_ext
    change (t.truncGE 0).map ((t.truncLE 0).map T.mor₂) ≫
      t.descTruncGE ((t.truncLEι 0).app T.obj₃ ≫ ψ₃) 0 = xh
    apply t.from_truncGE_obj_ext
    have hnat₂ := (t.truncLEι 0).naturality T.mor₂
    have hnatπ := t.truncGEπ_naturality 0 ((t.truncLE 0).map T.mor₂)
    dsimp at hnat₂
    rw [← assoc, hnatπ, assoc, t.π_descTruncGE, ← assoc, hnat₂, assoc, ← hψ₃,
      IsIso.hom_inv_id_assoc]
  have epi_mor₂ : Epi (t.heartCohomology₀.map T.mor₂) := by
    rw [epi_iff_cancel_zero]
    intro B m hm
    have hBge : t.IsGE B.obj 0 := ((t.mem_heart_iff B.obj).1 B.2).2
    let mh : (t.truncGE 0).obj ((t.truncLE 0).obj T.obj₃) ⟶ B.obj := m.hom
    have hm' : (t.truncGE 0).map ((t.truncLE 0).map T.mor₂) ≫ mh = 0 := by
      have h0 := t.heart.ι.congr_map hm
      rwa [t.heart.ι.map_comp, t.heart.ι.map_zero] at h0
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ hT _
      (t.comp_zero_of_heartCohomology₀_comp_zero T.mor₂ mh hm')
    have hg0 : g = 0 :=
      t.zero_of_isLE_of_isGE g (-1) 0 (by lia) (t.isLE_shift T.obj₁ 0 1 (-1) (by lia)) hBge
    rw [hg0, comp_zero] at hg
    apply ObjectProperty.hom_ext
    change mh = (0 : (t.truncGE 0).obj ((t.truncLE 0).obj T.obj₃) ⟶ B.obj)
    exact t.from_truncGE_obj_ext (by
      rw [comp_zero, ← cancel_epi (inv ((t.truncLEι 0).app T.obj₃)), comp_zero, hg])
  exact ⟨CokernelCofork.IsColimit.ofπ _ _
    (fun x hx ↦ (descAux x hx).choose)
    (fun x hx ↦ (descAux x hx).choose_spec)
    fun x hx m hm ↦ by
      rw [← cancel_epi (t.heartCohomology₀.map T.mor₂), hm, (descAux x hx).choose_spec]⟩

private lemma exact_and_epi_heartCohomology₀_of_isLE_zero (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : t.IsLE T.obj₁ 0) :
    ((shortComplexOfDistTriangle T hT).map t.heartCohomology₀).Exact ∧
      Epi (((shortComplexOfDistTriangle T hT).map t.heartCohomology₀).g) := by
  obtain ⟨M, fM, kM, hTM⟩ := distinguished_cocone_triangle₁ (T.mor₂ ≫ (t.truncGEπ 1).app T.obj₃)
  have hLEGE : Triangle.mk ((t.truncLEι 0).app T.obj₃) ((t.truncGEπ 1).app T.obj₃)
      ((t.truncGEδLE 0 1 (by lia)).app T.obj₃) ∈ distTriang C :=
    t.triangleLEGE_distinguished 0 1 (by lia) T.obj₃
  have H := someOctahedron rfl (rot_of_distTriang _ hT)
    (rot_of_distTriang _ hLEGE) (rot_of_distTriang _ hTM)
  have hM_le : t.IsLE M 0 := by
    have : t.IsLE (M⟦(1 : ℤ)⟧) (-1) :=
      t.isLE₂ _ H.mem (-1) (t.isLE_shift T.obj₁ 0 1 (-1) (by lia))
        (t.isLE_shift ((t.truncLE 0).obj T.obj₃) 0 1 (-1) (by lia))
    exact t.isLE_of_shift M 0 1 (-1) (by lia)
  let o := someOctahedron' rfl (hT : Triangle.mk T.mor₁ T.mor₂ T.mor₃ ∈ distTriang C) hLEGE hTM
  let T' : Triangle C := Triangle.mk o.m₁ o.m₃ ((t.truncLEι 0).app T.obj₃ ≫ T.mor₃)
  have hT' : T' ∈ distTriang C := o.mem
  have h_exact_epi' :=
    ((shortComplexOfDistTriangle T' hT').map
      t.heartCohomology₀).exact_and_epi_g_iff_g_is_cokernel.2
      ⟨(t.isColimit_heartCohomology₀_of_all_le_zero T' hT' h₁ hM_le
        (by dsimp [T']; infer_instance)).some⟩
  have hisoM : IsIso ((t.truncLE 0).map fM) :=
    t.isIso₁_truncLE_map_of_isGE _ hTM 0 1 (by lia) (by dsimp; infer_instance)
  have hisoHM : IsIso (t.heartCohomology₀.map fM) :=
    (ObjectProperty.isIso_hom_iff _).1 ((t.truncGE 0).map_isIso ((t.truncLE 0).map fM))
  have hisoZ₀ : IsIso ((t.truncLE 0).map ((t.truncLEι 0).app T.obj₃)) :=
    t.isIso_truncLE_map_truncLEι_app 0 0 le_rfl T.obj₃
  have hisoZ : IsIso (t.heartCohomology₀.map ((t.truncLEι 0).app T.obj₃)) :=
    (ObjectProperty.isIso_hom_iff _).1 ((t.truncGE 0).map_isIso _)
  let eSC : (shortComplexOfDistTriangle T' hT').map t.heartCohomology₀ ≅
      (shortComplexOfDistTriangle T hT).map t.heartCohomology₀ :=
    ShortComplex.isoMk (Iso.refl _)
      (@asIso _ _ _ _ (t.heartCohomology₀.map fM) hisoHM)
      (@asIso _ _ _ _ (t.heartCohomology₀.map ((t.truncLEι 0).app T.obj₃)) hisoZ)
      (by dsimp [T', shortComplexOfDistTriangle]; simp only [id_comp, ← Functor.map_comp, o.comm₁])
      (by dsimp [T', shortComplexOfDistTriangle]; simp only [← Functor.map_comp, o.comm₄])
  exact (ShortComplex.exact_and_epi_g_iff_of_iso eSC).1 h_exact_epi'

/-- **Cohomological Exactness of `H^0_t`**: the degree-`0` `t`-cohomology functor
`t.heartCohomology₀ : C ⥤ t.heart.FullSubcategory` is homological, sending every distinguished
triangle in `C` to an exact sequence in the abelian heart. -/
instance instIsHomologicalHeartCohomology₀ : t.heartCohomology₀.IsHomological where
  exact T hT := by
    obtain ⟨M, fM, kM, hTM⟩ := distinguished_cocone_triangle₁ (T.mor₂ ≫ (t.truncGEπ 0).app T.obj₃)
    let o := someOctahedron' rfl (hT : Triangle.mk T.mor₁ T.mor₂ T.mor₃ ∈ distTriang C)
      (t.triangleLTGE_distinguished 0 T.obj₃) hTM
    have h_inv_le : t.IsLE (((t.truncLT 0).obj T.obj₃)⟦(-1 : ℤ)⟧) 0 := by
      have : t.IsLE ((t.truncLT 0).obj T.obj₃) (-1) := t.isLE_truncLT_obj T.obj₃ 0 (-1) (by lia)
      exact t.isLE_shift _ (-1) (-1) 0 (by lia)
    have hepi_m₁ : Epi (t.heartCohomology₀.map o.m₁) :=
      (t.exact_and_epi_heartCohomology₀_of_isLE_zero _ (inv_rot_of_distTriang _ o.mem) h_inv_le).2
    have hex_TM := (t.exact_and_mono_heartCohomology₀_of_isGE_zero _ hTM
      (by dsimp; infer_instance)).1
    have hiso_π₀ : IsIso ((t.truncGE 0).map ((t.truncGEπ 0).app T.obj₃)) :=
      t.isIso_truncGE_map_truncGEπ_app 0 0 le_rfl T.obj₃
    have hiso_πLE : IsIso (t.heartCohomology₀LE.map ((t.truncGEπ 0).app T.obj₃)) :=
      (ObjectProperty.isIso_hom_iff _).1 ((t.truncLE 0).map_isIso _)
    have hiso_π : IsIso (t.heartCohomology₀.map ((t.truncGEπ 0).app T.obj₃)) :=
      (MorphismProperty.isomorphisms _).arrow_mk_iso_iff
        (((Functor.mapArrowFunctor _ _).mapIso t.heartCohomology₀IsoLE).app
          (Arrow.mk ((t.truncGEπ 0).app T.obj₃))) |>.2 hiso_πLE
    let S₁ := (shortComplexOfDistTriangle T hT).map t.heartCohomology₀
    let S₂ := (shortComplexOfDistTriangle _ hTM).map t.heartCohomology₀
    let φ : S₁ ⟶ S₂ :=
      { τ₁ := t.heartCohomology₀.map o.m₁
        τ₂ := 𝟙 S₁.X₂
        τ₃ := t.heartCohomology₀.map ((t.truncGEπ 0).app T.obj₃)
        comm₁₂ := by
          dsimp [S₁, S₂, shortComplexOfDistTriangle]; rw [comp_id, ← Functor.map_comp, o.comm₁]
        comm₂₃ := by
          dsimp [S₁, S₂, shortComplexOfDistTriangle]; rw [id_comp, Functor.map_comp] }
    have : Epi φ.τ₁ := hepi_m₁
    have : IsIso φ.τ₂ := IsIso.id S₁.X₂
    have : Mono φ.τ₃ := by have : IsIso φ.τ₃ := hiso_π; infer_instance
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 hex_TM

/-- Connecting morphism `H^{n₀}_t(T.obj₃) ⟶ H^{n₁}_t(T.obj₁)` (`n₀ + 1 = n₁`) in the long exact
`t`-cohomology sequence of a triangle `T`. -/
noncomputable def heartCohomologyδ (T : Triangle C) (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁ := by lia) :
    (t.heartCohomology n₀).obj T.obj₃ ⟶ (t.heartCohomology n₁).obj T.obj₁ :=
  t.heartCohomology₀.homologySequenceδ T n₀ n₁ h

/-- Exactness at `H^n_t(T.obj₂)` in the long exact `t`-cohomology sequence of a distinguished
triangle `T`. -/
theorem heartCohomology_exact₂ (T : Triangle C) (hT : T ∈ distTriang C) (n : ℤ) :
    (ShortComplex.mk ((t.heartCohomology n).map T.mor₁) ((t.heartCohomology n).map T.mor₂)
      (t.heartCohomology₀.homologySequence_comp T hT n)).Exact :=
  t.heartCohomology₀.homologySequence_exact₂ T hT n

/-- Exactness at `H^{n₀}_t(T.obj₃)` in the long exact `t`-cohomology sequence of a distinguished
triangle `T`. -/
theorem heartCohomology_exact₃ (T : Triangle C) (hT : T ∈ distTriang C) (n₀ n₁ : ℤ)
    (h : n₀ + 1 = n₁ := by lia) :
    (ShortComplex.mk ((t.heartCohomology n₀).map T.mor₂) (t.heartCohomologyδ T n₀ n₁ h)
      (t.heartCohomology₀.comp_homologySequenceδ T hT n₀ n₁ h)).Exact :=
  t.heartCohomology₀.homologySequence_exact₃ T hT n₀ n₁ h

/-- Exactness at `H^{n₁}_t(T.obj₁)` in the long exact `t`-cohomology sequence of a distinguished
triangle `T`. -/
theorem heartCohomology_exact₁ (T : Triangle C) (hT : T ∈ distTriang C) (n₀ n₁ : ℤ)
    (h : n₀ + 1 = n₁ := by lia) :
    (ShortComplex.mk (t.heartCohomologyδ T n₀ n₁ h) ((t.heartCohomology n₁).map T.mor₁)
      (t.heartCohomology₀.homologySequenceδ_comp T hT n₀ n₁ h)).Exact :=
  t.heartCohomology₀.homologySequence_exact₁ T hT n₀ n₁ h

private lemma isZero_truncGE_of_isLE_of_isZero_heartCohomology (X : C) (b : ℤ) [t.IsLE X b]
    (hHb : IsZero ((t.heartCohomology b).obj X)) :
    IsZero ((t.truncGE b).obj X) := by
  have : t.IsLE (X⟦b⟧) 0 := t.isLE_shift X b b 0 (by lia)
  have hZ1 : IsZero ((t.truncGE 0).obj (X⟦b⟧)) :=
    (t.heart.ι.map_isZero hHb).of_iso
      ((t.truncGE 0).mapIso (asIso ((t.truncLEι 0).app (X⟦b⟧)))).symm
  let Tsh := (Triangle.shiftFunctor C b).obj ((t.triangleLEGE (b - 1) b (by lia)).obj X)
  have hTsh : Tsh ∈ distTriang C :=
    Triangle.shift_distinguished _ (t.triangleLEGE_distinguished (b - 1) b (by lia) X) b
  have hLE1 : t.IsLE Tsh.obj₁ (-1) :=
    t.isLE_shift ((t.truncLE (b - 1)).obj X) (b - 1) b (-1) (by lia)
  have hGE3 : t.IsGE Tsh.obj₃ 0 :=
    t.isGE_shift ((t.truncGE b).obj X) b b 0 (by lia)
  obtain ⟨eT, _⟩ := t.triangle_iso_exists hTsh (t.triangleLTGE_distinguished 0 (X⟦b⟧))
    (Iso.refl (X⟦b⟧)) (-1) 0 hLE1 hGE3
    (t.isLE_truncLT_obj (X⟦b⟧) 0 (-1) (by lia)) inferInstance (by lia)
  exact ((shiftFunctor C (-b)).map_isZero (hZ1.of_iso (Triangle.π₃.mapIso eT))).of_iso
    ((shiftEquiv C b).unitIso.app _)

/-- **Bounded Non-Degeneracy**: any object `X ∈ C^{≥ a} ∩ C^{≤ b}` (`a, b : ℤ`) is a zero object if
and only if `H^n_t(X) = 0` for every `n : ℤ`. -/
theorem isZero_iff_forall_isZero_heartCohomology_of_isGE_of_isLE (X : C) (a b : ℤ)
    [t.IsGE X a] [t.IsLE X b] :
    IsZero X ↔ ∀ n : ℤ, IsZero ((t.heartCohomology n).obj X) := by
  refine ⟨fun hX n ↦ (t.heartCohomology n).map_isZero hX, fun hH ↦ ?_⟩
  have main : ∀ (k : ℕ) (b' : ℤ) (_ : b' - a < k) (_ : t.IsLE X b'), IsZero X := by
    intro k
    induction k with
    | zero => intro b' _ _; exact t.isZero X b' a (by lia)
    | succ k ih =>
      intro b' hk hb'
      by_cases hba : b' < a
      · exact t.isZero X b' a hba
      · have hZb := t.isZero_truncGE_of_isLE_of_isZero_heartCohomology X b' (hH b')
        have hIso : IsIso ((t.truncLEι (b' - 1)).app X) :=
          (Triangle.isZero₃_iff_isIso₁ _
            (t.triangleLEGE_distinguished (b' - 1) b' (by lia) X)).1 hZb
        exact ih (b' - 1) (by lia) ((t.isLE_iff_isIso_truncLEι_app (b' - 1) X).2 hIso)
  exact main (Int.toNat (b - a + 1)) b (by lia) inferInstance

/-- Any `t`-bounded object `X` (`t.bounded X`) is zero if and only if all of its `t`-cohomology
objects `H^n_t(X)` vanish. -/
theorem isZero_iff_forall_isZero_heartCohomology_of_bounded {X : C} (hX : t.bounded X) :
    IsZero X ↔ ∀ n : ℤ, IsZero ((t.heartCohomology n).obj X) := by
  obtain ⟨⟨a, _⟩, ⟨b, _⟩⟩ := hX
  exact t.isZero_iff_forall_isZero_heartCohomology_of_isGE_of_isLE X a b

/-- Every `t`-structure whose bounded subcategory is all of `C` (`t.bounded = ⊤`) is automatically
non-degenerate. -/
theorem isNonDegenerate_of_bounded_eq_top (hb : t.bounded = ⊤) : t.IsNonDegenerate := by
  refine ⟨fun X hLE ↦ ?_, fun X hGE ↦ ?_⟩
  · refine (t.isZero_iff_forall_isZero_heartCohomology_of_bounded (hb.symm ▸ trivial)).2 fun n ↦ ?_
    have := hLE (n - 1)
    have : t.IsLE (X⟦n⟧) (-1) := t.isLE_shift X (n - 1) n (-1) (by lia)
    exact t.isZero_heartCohomology₀_obj_of_isLE (X⟦n⟧)
  · refine (t.isZero_iff_forall_isZero_heartCohomology_of_bounded (hb.symm ▸ trivial)).2 fun n ↦ ?_
    have := hGE (n + 1)
    have : t.IsGE (X⟦n⟧) 1 := t.isGE_shift X (n + 1) n 1 (by lia)
    exact t.isZero_heartCohomology₀_obj_of_isGE (X⟦n⟧)

end Triangulated

end CategoryTheory.Triangulated.TStructure
