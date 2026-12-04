module

public import PaperLib.RepresentationTheory.Quiver.RegularTubeFunctor

import PaperLib.RepresentationTheory.Quiver.StandardResolution
import TauCeti.CategoryTheory.Exact.YonedaExt.Basic
import TauCeti.CategoryTheory.Exact.YonedaExt.Abelian
import TauCeti.CategoryTheory.Exact.YonedaExt.BaerSum

/-!
# Realization Equivalence for Orbit Tubes over Euclidean Quivers

Completes the exact realization equivalence between the `τ`-orbit tube `(orbitTube hS)` of a
regular simple left `pathAlgebra k Q`-module `S` of minimal `τ`-period `r` over an algebraically
closed field `k` and the nilpotent cyclic tube category `TubeCat k r`:

1. **`TubeCat` Yoneda `Ext¹` embedding (`nonempty_iso_of_ext1_nonzero_finrank_eq_one`)**:
   Pushforward along the wide inclusion `(isTubeNilpotent k r).ι` followed by `Ext1.toExt` and
   `extOneLinearEquivCoker` defines a `k`-linear injection from
   `(ExactStructure.abelian (TubeCat k r)).Ext1 X Y` into `extSpace X.obj Y.obj`. When
   `dim_k extSpace X.obj Y.obj = 1`, any two nonsplit extensions of `X` by `Y` have isomorphic
   middle terms.
2. **Ray images and essential surjectivity (`regularTubeToTubeCat_ray_iso`,
   `instEssSurjRegularTubeToTubeCat`)**:
   By induction on `l : ℕ`, `regularTubeToTubeCat hS` sends every ray module `regularTubeRay hS u l`
   to the uniserial object `tubeIndec k r (m - l) m` whenever `cyclicVertex r m = u`. Krull--Schmidt
   decomposition and `exists_iso_tubeIndec_of_indecomposable` yield essential surjectivity.
3. **Fullness (`regularTubeRay_hom_bijective`, `exists_biproduct_ray_epi`,
   `instFullRegularTubeToTubeCat`)**:
   Above the stabilization and nilpotency thresholds of `N`, `F.map` on morphisms out of
   `regularTubeRay hS u L` into `N` is bijective by matching `k`-dimensions. Covering any object `M`
   by a finite biproduct of stabilized ray modules yields an epimorphism in `(orbitTube hS)`, from
   which fullness follows by faithfulness and exactness of `F`.
4. **Equivalence and `IsExactRegularTube` (`orbitTubeEquivTubeCat`,
   `isExactRegularTube_orbitTube`)**:
   Packages `regularTubeToTubeCat hS` as an equivalence
   `(orbitTube hS).FullSubcategory ≌ TubeCat k r` and establishes
   `IsExactRegularTube (regularSimplePeriod hS) (orbitTube hS)`.

## Main definitions

* `PaperLib.RepresentationTheory.Quiver.orbitTubeEquivTubeCat`.

## Main results

* `PaperLib.RepresentationTheory.Quiver.nonempty_iso_of_ext1_nonzero_finrank_eq_one`,
  `PaperLib.RepresentationTheory.Quiver.regularTubeToTubeCat_ray_iso`,
  `PaperLib.RepresentationTheory.Quiver.instEssSurjRegularTubeToTubeCat`,
  `PaperLib.RepresentationTheory.Quiver.regularTubeRay_hom_bijective`,
  `PaperLib.RepresentationTheory.Quiver.exists_biproduct_ray_epi`,
  `PaperLib.RepresentationTheory.Quiver.instFullRegularTubeToTubeCat`,
  `PaperLib.RepresentationTheory.Quiver.isExactRegularTube_orbitTube`.

## References

* C. M. Ringel, *Tame Algebras and Integral Quadratic Forms*, Lecture Notes in Math. **1099**,
  Springer (1984), §3.6.
* D. Simson and A. Skowroński, *Elements of the Representation Theory of Associative Algebras*,
  Vol. 2: *Tubes and Concealed Algebras of Euclidean Type*, LMS Student Texts **71**,
  Cambridge Univ. Press (2007), Ch. XII–XIII.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti
open TauCeti.QuiverRep TauCeti.ExactStructure _root_.RepresentationTheory.Quiver
open scoped BigOperators ZeroObject ModuleCat

namespace PaperLib.RepresentationTheory.Quiver

universe u v w

/-! ### 1. Yoneda `Ext¹` Embedding in `TubeCat` and One-Dimensional Middle-Term Isomorphism -/

section TubeExtOne

private noncomputable def pushExtTubeCat {k : Type u} [Field k] {r : ℕ}
    {X Y : TubeCat.{u} k r}
    (e : (ExactStructure.abelian (TubeCat.{u} k r)).Extension X Y) :
    (ExactStructure.abelian (QuiverRep.{u, 0, 0, u} k (CyclicQuiver r))).Extension
      X.obj Y.obj where
  obj := e.obj.obj
  f := e.f.hom
  g := e.g.hom
  zero := congrArg (·.hom) e.zero
  conflation := (ExactStructure.abelian_conflation _).mpr <|
    (ShortExact.shortExact_map_iff (isTubeNilpotent.{u} k r).ι).mpr e.shortExact

private lemma rel_pushExtTubeCat {k : Type u} [Field k] {r : ℕ}
    {X Y : TubeCat.{u} k r}
    {e₁ e₂ : (ExactStructure.abelian (TubeCat.{u} k r)).Extension X Y}
    (h : e₁.Rel e₂) :
    (pushExtTubeCat e₁).Rel (pushExtTubeCat e₂) := by
  obtain ⟨φ, h₁, h₂⟩ := (Extension.rel_def _ _).mp h
  exact (Extension.rel_def _ _).mpr ⟨φ.hom, congrArg (·.hom) h₁, congrArg (·.hom) h₂⟩

private noncomputable def tubeCatExt1ToRep {k : Type u} [Field k] {r : ℕ}
    (X Y : TubeCat.{u} k r) :
    (ExactStructure.abelian (TubeCat.{u} k r)).Ext1 X Y →
      (ExactStructure.abelian (QuiverRep.{u, 0, 0, u} k (CyclicQuiver r))).Ext1 X.obj Y.obj :=
  Ext1.lift (fun e ↦ Ext1.mk (pushExtTubeCat e))
    (fun _ _ h ↦ (Ext1.mk_eq_mk_iff _ _).mpr (rel_pushExtTubeCat h))

private lemma tubeCatExt1ToRep_mk {k : Type u} [Field k] {r : ℕ}
    {X Y : TubeCat.{u} k r}
    (e : (ExactStructure.abelian (TubeCat.{u} k r)).Extension X Y) :
    tubeCatExt1ToRep X Y (Ext1.mk e) = Ext1.mk (pushExtTubeCat e) :=
  Ext1.lift_mk _ _ e

private lemma tubeCatExt1ToRep_zero {k : Type u} [Field k] {r : ℕ}
    (X Y : TubeCat.{u} k r) :
    tubeCatExt1ToRep X Y 0 = 0 := by
  rw [Ext1.zero_def, tubeCatExt1ToRep_mk, Ext1.mk_eq_zero_iff_isSplitMono]
  refine IsSplitMono.mk' ⟨(biprod.fst : Y ⊞ X ⟶ Y).hom, ?_⟩
  exact congrArg (·.hom) (biprod.inl_fst : (biprod.inl : Y ⟶ Y ⊞ X) ≫ biprod.fst = 𝟙 Y)

private lemma tubeCatExt1ToRep_pushout {k : Type u} [Field k] {r : ℕ}
    {X Y Y' : TubeCat.{u} k r}
    (ξ : (ExactStructure.abelian (TubeCat.{u} k r)).Ext1 X Y) (v : Y ⟶ Y') :
    tubeCatExt1ToRep X Y' (ξ.pushout v) = (tubeCatExt1ToRep X Y ξ).pushout v.hom := by
  induction ξ using Ext1.induction with
  | h e =>
    rw [Ext1.pushout_mk, tubeCatExt1ToRep_mk, tubeCatExt1ToRep_mk, Ext1.pushout_mk,
      Ext1.mk_eq_mk_iff]
    exact (Extension.pushout_rel (e.pushoutInl v).hom
      (congrArg (·.hom) (e.f_pushoutInl v))
      (congrArg (·.hom) (e.pushoutInl_pushout_g v))).symm

private lemma tubeCatExt1ToRep_pullback {k : Type u} [Field k] {r : ℕ}
    {X X' Y : TubeCat.{u} k r}
    (ξ : (ExactStructure.abelian (TubeCat.{u} k r)).Ext1 X Y) (u : X' ⟶ X) :
    tubeCatExt1ToRep X' Y (ξ.pullback u) = (tubeCatExt1ToRep X Y ξ).pullback u.hom := by
  induction ξ using Ext1.induction with
  | h e =>
    rw [Ext1.pullback_mk, tubeCatExt1ToRep_mk, tubeCatExt1ToRep_mk, Ext1.pullback_mk,
      Ext1.mk_eq_mk_iff]
    exact Extension.rel_pullback (e.pullbackFst u).hom
      (congrArg (·.hom) (e.pullback_f_pullbackFst u))
      (congrArg (·.hom) (e.pullbackFst_g u))

private noncomputable def tubeCatBiprodIso {k : Type u} [Field k] {r : ℕ}
    (A B : TubeCat.{u} k r) : (A ⊞ B).obj ≅ A.obj ⊞ B.obj where
  hom := biprod.lift (biprod.fst : A ⊞ B ⟶ A).hom (biprod.snd : A ⊞ B ⟶ B).hom
  inv := biprod.desc (biprod.inl : A ⟶ A ⊞ B).hom (biprod.inr : B ⟶ A ⊞ B).hom
  hom_inv_id := by
    rw [biprod.lift_desc, ← ObjectProperty.FullSubcategory.comp_hom,
      ← ObjectProperty.FullSubcategory.comp_hom, ← ObjectProperty.add_hom, biprod.total]
    rfl
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext
    · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst, Category.comp_id, biprod.inl_fst,
        ← ObjectProperty.FullSubcategory.comp_hom, biprod.inl_fst]
      rfl
    · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_snd, Category.comp_id, biprod.inl_snd,
        ← ObjectProperty.FullSubcategory.comp_hom, biprod.inl_snd]
      rfl
    · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst, Category.comp_id, biprod.inr_fst,
        ← ObjectProperty.FullSubcategory.comp_hom, biprod.inr_fst]
      rfl
    · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_snd, Category.comp_id, biprod.inr_snd,
        ← ObjectProperty.FullSubcategory.comp_hom, biprod.inr_snd]
      rfl

private lemma tubeCatBiprodIso_hom_desc_id {k : Type u} [Field k] {r : ℕ}
    (Y : TubeCat.{u} k r) :
    (tubeCatBiprodIso Y Y).hom ≫ biprod.desc (𝟙 Y.obj) (𝟙 Y.obj) =
      (biprod.desc (𝟙 Y) (𝟙 Y)).hom := by
  rw [← Iso.eq_inv_comp]
  apply biprod.hom_ext'
  · dsimp [tubeCatBiprodIso]
    rw [biprod.inl_desc, ← Category.assoc, biprod.inl_desc]
    exact (congrArg (·.hom) (biprod.inl_desc (𝟙 Y) (𝟙 Y))).symm
  · dsimp [tubeCatBiprodIso]
    rw [biprod.inr_desc, ← Category.assoc, biprod.inr_desc]
    exact (congrArg (·.hom) (biprod.inr_desc (𝟙 Y) (𝟙 Y))).symm

private lemma lift_id_comp_tubeCatBiprodIso_hom {k : Type u} [Field k] {r : ℕ}
    (X : TubeCat.{u} k r) :
    (biprod.lift (𝟙 X) (𝟙 X)).hom ≫ (tubeCatBiprodIso X X).hom =
      biprod.lift (𝟙 X.obj) (𝟙 X.obj) := by
  apply biprod.hom_ext
  · dsimp [tubeCatBiprodIso]
    rw [Category.assoc, biprod.lift_fst, biprod.lift_fst]
    exact congrArg (·.hom) (biprod.lift_fst (𝟙 X) (𝟙 X))
  · dsimp [tubeCatBiprodIso]
    rw [Category.assoc, biprod.lift_snd, biprod.lift_snd]
    exact congrArg (·.hom) (biprod.lift_snd (𝟙 X) (𝟙 X))

private lemma tubeCatExt1ToRep_biprod {k : Type u} [Field k] {r : ℕ}
    {X₁ X₂ Y₁ Y₂ : TubeCat.{u} k r}
    (ξ₁ : (ExactStructure.abelian (TubeCat.{u} k r)).Ext1 X₁ Y₁)
    (ξ₂ : (ExactStructure.abelian (TubeCat.{u} k r)).Ext1 X₂ Y₂) :
    (tubeCatExt1ToRep (X₁ ⊞ X₂) (Y₁ ⊞ Y₂) (ξ₁.biprod ξ₂)).pushout
        (tubeCatBiprodIso Y₁ Y₂).hom =
      ((tubeCatExt1ToRep X₁ Y₁ ξ₁).biprod (tubeCatExt1ToRep X₂ Y₂ ξ₂)).pullback
        (tubeCatBiprodIso X₁ X₂).hom := by
  induction ξ₁ using Ext1.induction with
  | h e₁ =>
    induction ξ₂ using Ext1.induction with
    | h e₂ =>
      rw [Ext1.biprod_mk, tubeCatExt1ToRep_mk, tubeCatExt1ToRep_mk, tubeCatExt1ToRep_mk,
        Ext1.biprod_mk]
      refine Ext1.pushout_mk_eq_pullback_mk (tubeCatBiprodIso e₁.obj e₂.obj).hom ?_ ?_
      · change (biprod.map e₁.f e₂.f).hom ≫ (tubeCatBiprodIso e₁.obj e₂.obj).hom =
          (tubeCatBiprodIso Y₁ Y₂).hom ≫ biprod.map e₁.f.hom e₂.f.hom
        apply biprod.hom_ext
        · dsimp only [tubeCatBiprodIso]
          rw [Category.assoc, biprod.lift_fst, Category.assoc, biprod.map_fst,
            ← Category.assoc, biprod.lift_fst]
          exact congrArg (·.hom) (biprod.map_fst e₁.f e₂.f)
        · dsimp only [tubeCatBiprodIso]
          rw [Category.assoc, biprod.lift_snd, Category.assoc, biprod.map_snd,
            ← Category.assoc, biprod.lift_snd]
          exact congrArg (·.hom) (biprod.map_snd e₁.f e₂.f)
      · change (tubeCatBiprodIso e₁.obj e₂.obj).hom ≫ biprod.map e₁.g.hom e₂.g.hom =
          (biprod.map e₁.g e₂.g).hom ≫ (tubeCatBiprodIso X₁ X₂).hom
        apply biprod.hom_ext
        · dsimp only [tubeCatBiprodIso]
          rw [Category.assoc, biprod.map_fst, ← Category.assoc, biprod.lift_fst,
            Category.assoc, biprod.lift_fst]
          exact (congrArg (·.hom) (biprod.map_fst e₁.g e₂.g)).symm
        · dsimp only [tubeCatBiprodIso]
          rw [Category.assoc, biprod.map_snd, ← Category.assoc, biprod.lift_snd,
            Category.assoc, biprod.lift_snd]
          exact (congrArg (·.hom) (biprod.map_snd e₁.g e₂.g)).symm

private lemma tubeCatExt1ToRep_add {k : Type u} [Field k] {r : ℕ}
    {X Y : TubeCat.{u} k r}
    (ξ₁ ξ₂ : (ExactStructure.abelian (TubeCat.{u} k r)).Ext1 X Y) :
    tubeCatExt1ToRep X Y (ξ₁ + ξ₂) = tubeCatExt1ToRep X Y ξ₁ + tubeCatExt1ToRep X Y ξ₂ := by
  rw [Ext1.add_def, Ext1.add_def, tubeCatExt1ToRep_pullback, tubeCatExt1ToRep_pushout,
    ← tubeCatBiprodIso_hom_desc_id Y, ← Ext1.pushout_pushout, tubeCatExt1ToRep_biprod,
    Ext1.pushout_pullback, Ext1.pullback_pullback, lift_id_comp_tubeCatBiprodIso_hom,
    ← Ext1.pushout_pullback]

private lemma tubeCatExt1ToRep_smul {k : Type u} [Field k] {r : ℕ}
    {X Y : TubeCat.{u} k r} (c : k)
    (ξ : (ExactStructure.abelian (TubeCat.{u} k r)).Ext1 X Y) :
    tubeCatExt1ToRep X Y (c • ξ) = c • tubeCatExt1ToRep X Y ξ := by
  rw [Ext1.smul_eq_pushout, Ext1.smul_eq_pushout, tubeCatExt1ToRep_pushout,
    ObjectProperty.smul_hom]
  rfl

private lemma toExt_add_quiverRep {k : Type u} [Field k] {r : ℕ} [NeZero r]
    {M N : QuiverRep.{u, 0, 0, u} k (CyclicQuiver r)}
    (ξ₁ ξ₂ : (ExactStructure.abelian (QuiverRep.{u, 0, 0, u} k (CyclicQuiver r))).Ext1 M N) :
    (ξ₁ + ξ₂).toExt = ξ₁.toExt + ξ₂.toExt := by
  rw [Ext1.add_def, Ext1.toExt_pullback, Ext1.toExt_pushout]
  let θ : Ext.{u} (M ⊞ M) (N ⊞ N) 1 := (ξ₁.biprod ξ₂).toExt
  have hθ : θ =
      ((Ext.mk₀ (biprod.fst : M ⊞ M ⟶ M)).comp ξ₁.toExt (zero_add 1)).comp
          (Ext.mk₀ (biprod.inl : N ⟶ N ⊞ N)) (add_zero 1) +
        ((Ext.mk₀ (biprod.snd : M ⊞ M ⟶ M)).comp ξ₂.toExt (zero_add 1)).comp
          (Ext.mk₀ (biprod.inr : N ⟶ N ⊞ N)) (add_zero 1) := by
    calc θ = θ.comp (Ext.mk₀ (𝟙 (N ⊞ N))) (add_zero 1) := (Ext.comp_mk₀_id θ).symm
      _ = θ.comp (Ext.mk₀ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr)) (add_zero 1) := by
          rw [biprod.total]
      _ = θ.comp (Ext.mk₀ (biprod.fst ≫ biprod.inl)) (add_zero 1) +
            θ.comp (Ext.mk₀ (biprod.snd ≫ biprod.inr)) (add_zero 1) := by
          rw [Ext.mk₀_add, Ext.comp_add]
      _ = ((ξ₁.biprod ξ₂).pushout (biprod.fst ≫ biprod.inl)).toExt +
            ((ξ₁.biprod ξ₂).pushout (biprod.snd ≫ biprod.inr)).toExt := by
          rw [← Ext1.toExt_pushout, ← Ext1.toExt_pushout]
      _ = (((ξ₁.biprod ξ₂).pushout biprod.fst).pushout biprod.inl).toExt +
            (((ξ₁.biprod ξ₂).pushout biprod.snd).pushout biprod.inr).toExt := by
          rw [← Ext1.pushout_pushout, ← Ext1.pushout_pushout]
      _ = ((ξ₁.pullback biprod.fst).pushout biprod.inl).toExt +
            ((ξ₂.pullback biprod.snd).pushout biprod.inr).toExt := by
          rw [Ext1.biprod_pushout_fst, Ext1.biprod_pushout_snd]
      _ = _ := by
          rw [Ext1.toExt_pushout, Ext1.toExt_pullback, Ext1.toExt_pushout, Ext1.toExt_pullback]
  change (Ext.mk₀ (biprod.lift (𝟙 M) (𝟙 M))).comp
      (θ.comp (Ext.mk₀ (biprod.desc (𝟙 N) (𝟙 N))) (add_zero 1)) (zero_add 1) =
    ξ₁.toExt + ξ₂.toExt
  rw [hθ, Ext.add_comp, Ext.comp_add]
  have h1 : (Ext.mk₀ (biprod.lift (𝟙 M) (𝟙 M))).comp
      ((((Ext.mk₀ (biprod.fst : M ⊞ M ⟶ M)).comp ξ₁.toExt (zero_add 1)).comp
        (Ext.mk₀ (biprod.inl : N ⟶ N ⊞ N)) (add_zero 1)).comp
        (Ext.mk₀ (biprod.desc (𝟙 N) (𝟙 N))) (add_zero 1)) (zero_add 1) = ξ₁.toExt := by
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, biprod.inl_desc, Ext.comp_mk₀_id,
      ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, biprod.lift_fst, Ext.mk₀_id_comp]
  have h2 : (Ext.mk₀ (biprod.lift (𝟙 M) (𝟙 M))).comp
      ((((Ext.mk₀ (biprod.snd : M ⊞ M ⟶ M)).comp ξ₂.toExt (zero_add 1)).comp
        (Ext.mk₀ (biprod.inr : N ⟶ N ⊞ N)) (add_zero 1)).comp
        (Ext.mk₀ (biprod.desc (𝟙 N) (𝟙 N))) (add_zero 1)) (zero_add 1) = ξ₂.toExt := by
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, biprod.inr_desc, Ext.comp_mk₀_id,
      ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, biprod.lift_snd, Ext.mk₀_id_comp]
  rw [h1, h2]

private lemma toExt_smul_quiverRep {k : Type u} [Field k] {r : ℕ} [NeZero r]
    {M N : QuiverRep.{u, 0, 0, u} k (CyclicQuiver r)} (c : k)
    (ξ : (ExactStructure.abelian (QuiverRep.{u, 0, 0, u} k (CyclicQuiver r))).Ext1 M N) :
    (c • ξ).toExt = c • ξ.toExt := by
  rw [Ext1.smul_eq_pushout, Ext1.toExt_pushout, Ext.mk₀_smul, Ext.comp_smul, Ext.comp_mk₀_id]

private noncomputable def tubeCatExt1ToExtSpace {k : Type u} [Field k] {r : ℕ} [NeZero r]
    (X Y : TubeCat.{u} k r) :
    (ExactStructure.abelian (TubeCat.{u} k r)).Ext1 X Y →ₗ[k] extSpace X.obj Y.obj where
  toFun ξ := extOneLinearEquivCoker X.obj Y.obj (tubeCatExt1ToRep X Y ξ).toExt
  map_add' ξ₁ ξ₂ := by
    rw [tubeCatExt1ToRep_add, toExt_add_quiverRep, map_add]
  map_smul' c ξ := by
    rw [tubeCatExt1ToRep_smul, toExt_smul_quiverRep, map_smul, RingHom.id_apply]

private lemma tubeCatExt1ToExtSpace_injective {k : Type u} [Field k] {r : ℕ} [NeZero r]
    (X Y : TubeCat.{u} k r) : Function.Injective (tubeCatExt1ToExtSpace X Y) := by
  rw [injective_iff_map_eq_zero]
  intro ξ hξ
  have h0 : (tubeCatExt1ToRep X Y ξ).toExt = 0 :=
    (extOneLinearEquivCoker X.obj Y.obj).injective (hξ.trans (map_zero _).symm)
  rw [Ext1.toExt_eq_zero_iff] at h0
  induction ξ using Ext1.induction with
  | h e =>
    rw [tubeCatExt1ToRep_mk, Ext1.mk_eq_zero_iff_isSplitMono] at h0
    let _ : IsSplitMono e.f.hom := h0
    rw [Ext1.mk_eq_zero_iff_isSplitMono]
    exact IsSplitMono.mk' ⟨(isTubeNilpotent k r).homMk (retraction e.f.hom), by
      apply (isTubeNilpotent k r).hom_ext; exact IsSplitMono.id e.f.hom⟩

/-- When `extSpace X.obj Y.obj` is `1`-dimensional over `k`, any two nonsplit extensions of `X`
by `Y` in `TubeCat k r` have isomorphic middle terms. -/
theorem nonempty_iso_of_ext1_nonzero_finrank_eq_one {k : Type u} [Field k] {r : ℕ} [NeZero r]
    {X Y : TubeCat.{u} k r} (hdim : Module.finrank k (extSpace X.obj Y.obj) = 1)
    {e₁ e₂ : (ExactStructure.abelian (TubeCat.{u} k r)).Extension X Y}
    (he₁ : Ext1.mk e₁ ≠ 0) (he₂ : Ext1.mk e₂ ≠ 0) :
    Nonempty (e₂.obj ≅ e₁.obj) := by
  let T := tubeCatExt1ToExtSpace X Y
  have hT_inj : Function.Injective T := tubeCatExt1ToExtSpace_injective X Y
  have hT₁ : T (Ext1.mk e₁) ≠ 0 := fun h0 ↦ he₁ (hT_inj (h0.trans T.map_zero.symm))
  have hT₂ : T (Ext1.mk e₂) ≠ 0 := fun h0 ↦ he₂ (hT_inj (h0.trans T.map_zero.symm))
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (T (Ext1.mk e₂)) hT₂).mp hdim (T (Ext1.mk e₁))
  have hc_ne : c ≠ 0 := fun hc0 ↦ hT₁ (by rw [← hc, hc0, zero_smul])
  have heq : Ext1.mk (e₂.pushout (c • 𝟙 Y)) = Ext1.mk e₁ := by
    apply hT_inj
    rw [← Ext1.pushout_mk, ← Ext1.smul_eq_pushout, T.map_smul, hc]
  obtain ⟨φ₁, _, _⟩ := (Extension.rel_iff _ _).mp ((Ext1.mk_eq_mk_iff _ _).mp heq)
  let v : Y ⟶ Y := c • 𝟙 Y
  let vInv : Y ⟶ Y := c⁻¹ • 𝟙 Y
  have hvv : v ≫ vInv = 𝟙 Y := by
    dsimp [v, vInv]
    rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, smul_smul, inv_mul_cancel₀ hc_ne,
      one_smul]
  have hvv' : vInv ≫ v = 𝟙 Y := by
    dsimp [v, vInv]
    rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, smul_smul, mul_inv_cancel₀ hc_ne,
      one_smul]
  let φ₀ : e₂.obj ≅ (e₂.pushout v).obj :=
    { hom := e₂.pushoutInl v
      inv := (e₂.isPushout v).desc (𝟙 e₂.obj) (vInv ≫ e₂.f)
        (by rw [Category.comp_id, ← Category.assoc, hvv, Category.id_comp])
      hom_inv_id := (e₂.isPushout v).inl_desc _ _ _
      inv_hom_id := (e₂.isPushout v).hom_ext
        (by rw [← Category.assoc, (e₂.isPushout v).inl_desc, Category.id_comp, Category.comp_id])
        (by rw [← Category.assoc, (e₂.isPushout v).inr_desc, Category.assoc, e₂.f_pushoutInl,
          ← Category.assoc, hvv', Category.id_comp, Category.comp_id]) }
  exact ⟨φ₀ ≪≫ φ₁⟩

private lemma sum_finrank_simple_tubeIndec {k : Type u} [Field k] {r : ℕ} [NeZero r]
    {a b : ℤ} (hab : a ≤ b) :
    (∑ v : CyclicQuiver r,
      Module.finrank k (tubeIndec.{u} k r (v.val.val : ℤ) (v.val.val : ℤ) ⟶
        tubeIndec.{u} k r a b)) = 1 := by
  have hv : ∀ v : CyclicQuiver r,
      Module.finrank k (tubeIndec.{u} k r (v.val.val : ℤ) (v.val.val : ℤ) ⟶
        tubeIndec.{u} k r a b) =
        if v = cyclicVertex r a then 1 else 0 := fun v ↦ by
    rw [finrank_hom_tubeIndec (le_refl (v.val.val : ℤ))]
    have hmin : min b (a + ((v.val.val : ℤ) - (v.val.val : ℤ))) = a := by omega
    have hv_eq : cyclicVertex r (v.val.val : ℤ) = v := by ext; simp [cyclicVertex_def]
    rw [hmin, hv_eq, Finset.Icc_self, Finset.filter_singleton]
    by_cases h : v = cyclicVertex r a
    · simp only [h, ↓reduceIte, Finset.card_singleton]
    · simp only [h, Ne.symm h, ↓reduceIte, Finset.card_empty]
  simp only [hv, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma finrank_hom_biprod_tubeCat {k : Type u} [Field k] {r : ℕ} [NeZero r]
    (Z A B : TubeCat.{u} k r) :
    Module.finrank k (Z ⟶ A ⊞ B) = Module.finrank k (Z ⟶ A) + Module.finrank k (Z ⟶ B) := by
  let e : (Z ⟶ A ⊞ B) ≃ₗ[k] (Z ⟶ A) × (Z ⟶ B) :=
    { toFun := fun f ↦ (f ≫ biprod.fst, f ≫ biprod.snd)
      invFun := fun p ↦ biprod.lift p.1 p.2
      left_inv := fun f ↦ by apply biprod.hom_ext <;> simp
      right_inv := fun ⟨f₁, f₂⟩ ↦ by ext <;> simp
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  rw [e.finrank_eq, Module.finrank_prod]

end TubeExtOne

local instance instFinDimFullSubObjRegTubeReal {k' Λ : Type u} [Field k'] [Ring Λ]
    [Algebra k' Λ] (M : (ModuleCat.finDimProp k' Λ).FullSubcategory) :
    FiniteDimensional k' M.obj :=
  (ModuleCat.finDimProp_iff k' Λ _).mp M.2

local instance instClosedUnderFiniteProductsFinDimRegTubeReal (k' Λ : Type u)
    [Field k'] [Ring Λ] [Algebra k' Λ] :
    (ModuleCat.finDimProp k' Λ).IsClosedUnderFiniteProducts := .mk'

section OrbitTubeRealization

variable {k : Type (max u v w)} [Field k] [IsAlgClosed k] {Q : Type v}
  [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
  {S : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
  (hS : isRegularSimple k (pathAlgebra k Q) S)

local instance instContainsZeroOrbitTubeRegTubeReal :
    (orbitTube.{u, v, w} hS).ContainsZero := orbitTube_containsZero.{u, v, w} hS

local instance instClosedIsoOrbitTubeRegTubeReal :
    (orbitTube.{u, v, w} hS).IsClosedUnderIsomorphisms :=
  orbitTube_isClosedUnderIsomorphisms.{u, v, w} hS

local instance instClosedFinProdOrbitTubeRegTubeReal :
    (orbitTube.{u, v, w} hS).IsClosedUnderFiniteProducts :=
  orbitTube_isClosedUnderFiniteProducts.{u, v, w} hS

local instance instClosedKernelsOrbitTubeRegTubeReal :
    (orbitTube.{u, v, w} hS).IsClosedUnderKernels :=
  orbitTube_isClosedUnderKernels.{u, v, w} hS

local instance instClosedCokernelsOrbitTubeRegTubeReal :
    (orbitTube.{u, v, w} hS).IsClosedUnderCokernels :=
  orbitTube_isClosedUnderCokernels.{u, v, w} hS

local instance instClosedExtOrbitTubeRegTubeReal :
    (orbitTube.{u, v, w} hS).IsClosedUnderExtensions :=
  orbitTube_isClosedUnderExtensions.{u, v, w} hS

/-! ### 2. Ray Images and Essential Surjectivity of `regularTubeToTubeCat` -/

private lemma fullSub_shortExact_of_map_finMod {C : Type*} [Category* C] [Abelian C]
    (P : ObjectProperty C) [P.ContainsZero] [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels]
    [P.IsClosedUnderFiniteProducts] {sc : ShortComplex P.FullSubcategory}
    (hsc : (sc.map P.ι).ShortExact) : sc.ShortExact :=
  (ExactStructure.abelian_conflation sc).mp
    ((TauCeti.ExactStructure.reflectsConflations_abelian_of_faithful P.ι).reflects_conflation
      ((ExactStructure.abelian_conflation (sc.map P.ι)).mpr hsc))

private lemma sum_finrank_simple_ray
    (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) (l : ℕ) :
    (∑ v : CyclicQuiver (regularSimplePeriod.{u, v, w} hS),
      Module.finrank k
        (tubeIndec.{max u v w} k (regularSimplePeriod.{u, v, w} hS)
            (v.val.val : ℤ) (v.val.val : ℤ) ⟶
          (regularTubeToTubeCat.{u, v, w} hS).obj
            ⟨regularTubeRay.{u, v, w} hS u l,
              regularTubeRay_mem_orbitTube.{u, v, w} hS u l⟩)) = 1 := by
  let _ := instNeZeroRegularSimplePeriod.{u, v, w} hS
  have hv : ∀ v : CyclicQuiver (regularSimplePeriod.{u, v, w} hS),
      Module.finrank k
        (tubeIndec.{max u v w} k (regularSimplePeriod.{u, v, w} hS)
            (v.val.val : ℤ) (v.val.val : ℤ) ⟶
          (regularTubeToTubeCat.{u, v, w} hS).obj
            ⟨regularTubeRay.{u, v, w} hS u l,
              regularTubeRay_mem_orbitTube.{u, v, w} hS u l⟩) =
        if v = ⟨u.val - (l : ZMod (regularSimplePeriod.{u, v, w} hS))⟩ then 1 else 0 := fun v ↦ by
    have hv_eq : cyclicVertex (regularSimplePeriod.{u, v, w} hS) (v.val.val : ℤ) = v := by
      ext; simp [cyclicVertex_def]
    rw [(tubeIndecSelfHomEquiv.{u, v, w} hS
        ⟨regularTubeRay.{u, v, w} hS u l, regularTubeRay_mem_orbitTube.{u, v, w} hS u l⟩
        hv_eq).finrank_eq,
      finrank_hom_orbitSimple_regularTubeRay.{u, v, w} hS u v l]
  simp only [hv, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- `regularTubeToTubeCat hS` maps the ray module `regularTubeRay hS u l` to the uniserial
representation `tubeIndec k r (m - l) m` whenever `cyclicVertex r m = u`. -/
theorem regularTubeToTubeCat_ray_iso
    (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) (l : ℕ) {m : ℤ}
    (hu : cyclicVertex (regularSimplePeriod.{u, v, w} hS) m = u) :
    Nonempty ((regularTubeToTubeCat.{u, v, w} hS).obj
        ⟨regularTubeRay.{u, v, w} hS u l, regularTubeRay_mem_orbitTube.{u, v, w} hS u l⟩ ≅
      tubeIndec.{max u v w} k (regularSimplePeriod.{u, v, w} hS) (m - l) m) := by
  let _ := instNeZeroRegularSimplePeriod.{u, v, w} hS
  let F := regularTubeToTubeCat.{u, v, w} hS
  let r := regularSimplePeriod.{u, v, w} hS
  induction l generalizing u m with
  | zero =>
    have hray : (⟨regularTubeRay.{u, v, w} hS u 0,
        regularTubeRay_mem_orbitTube.{u, v, w} hS u 0⟩ : (orbitTube.{u, v, w} hS).FullSubcategory) =
        ⟨orbitSimple.{u, v, w} hS u, orbitTube_orbitSimple.{u, v, w} hS u⟩ :=
      ObjectProperty.FullSubcategory.ext (regularTubeRay_zero.{u, v, w} hS u)
    refine ⟨F.mapIso (eqToIso hray) ≪≫
      regularTubeToTubeCatOrbitSimpleIso.{u, v, w} hS hu ≪≫
      eqToIso (by simp)⟩
  | succ l ih =>
    let u' : CyclicQuiver r := ⟨u.val - 1⟩
    have hu' : cyclicVertex r (m - 1) = u' := CyclicQuiver.ext <| by
      simp only [cyclicVertex_val, u']; push_cast
      rw [← congrArg CyclicQuiver.val hu, cyclicVertex_val]
    obtain ⟨isoL⟩ := ih u' hu'
    let isoL' : F.obj ⟨regularTubeRay.{u, v, w} hS u' l,
        regularTubeRay_mem_orbitTube.{u, v, w} hS u' l⟩ ≅
        tubeIndec.{max u v w} k r (m - ((l + 1 : ℕ) : ℤ)) (m - 1) :=
      isoL ≪≫ eqToIso (by congr 1; push_cast; ring)
    let isoR : F.obj ⟨orbitSimple.{u, v, w} hS u, orbitTube_orbitSimple.{u, v, w} hS u⟩ ≅
        tubeIndec.{max u v w} k r m m :=
      regularTubeToTubeCatOrbitSimpleIso.{u, v, w} hS hu
    let P_l : (orbitTube.{u, v, w} hS).FullSubcategory :=
      ⟨regularTubeRay.{u, v, w} hS u' l, regularTubeRay_mem_orbitTube.{u, v, w} hS u' l⟩
    let P_m : (orbitTube.{u, v, w} hS).FullSubcategory :=
      ⟨regularTubeRay.{u, v, w} hS u (l + 1), regularTubeRay_mem_orbitTube.{u, v, w} hS u (l + 1)⟩
    let S_u : (orbitTube.{u, v, w} hS).FullSubcategory :=
      ⟨orbitSimple.{u, v, w} hS u, orbitTube_orbitSimple.{u, v, w} hS u⟩
    let sc : ShortComplex (orbitTube.{u, v, w} hS).FullSubcategory :=
      ShortComplex.mk
        ((orbitTube.{u, v, w} hS).homMk (X := P_l) (Y := P_m) (regularTubeRayIncl.{u, v, w} hS u l))
        ((orbitTube.{u, v, w} hS).homMk (X := P_m) (Y := S_u)
          (regularTubeRayTopProj.{u, v, w} hS u (l + 1)))
        ((orbitTube.{u, v, w} hS).hom_ext (regularTubeRayIncl_comp_topProj.{u, v, w} hS u l))
    have hsc : sc.ShortExact :=
      fullSub_shortExact_of_map_finMod (orbitTube.{u, v, w} hS)
        (shortExact_regularTubeRay_top_finMod.{u, v, w} hS u l)
    have hscF : (sc.map F).ShortExact := regularTubeToTubeCat_map_shortExact.{u, v, w} hS hsc
    let sc₁_e₁ : ShortComplex (TubeCat.{max u v w} k r) :=
      ShortComplex.mk (isoL'.inv ≫ F.map sc.f) (F.map sc.g ≫ isoR.hom)
        (by rw [Category.assoc, ← Category.assoc (F.map sc.f), ← F.map_comp, sc.zero,
          F.map_zero, Limits.zero_comp, Limits.comp_zero])
    have hsc₁_e₁ : sc₁_e₁.ShortExact :=
      ShortComplex.shortExact_of_iso
        (ShortComplex.isoMk (S₁ := sc.map F) (S₂ := sc₁_e₁) isoL' (Iso.refl _) isoR
          (by simp [sc₁_e₁]) (by simp [sc₁_e₁])) hscF
    let e₁ : (ExactStructure.abelian (TubeCat.{max u v w} k r)).Extension
        (tubeIndec.{max u v w} k r m m)
        (tubeIndec.{max u v w} k r (m - ((l + 1 : ℕ) : ℤ)) (m - 1)) :=
      { obj := F.obj P_m
        f := sc₁_e₁.f
        g := sc₁_e₁.g
        zero := sc₁_e₁.zero
        conflation := (ExactStructure.abelian_conflation _).mpr hsc₁_e₁ }
    have he₁_ne : Ext1.mk e₁ ≠ 0 := fun h0 ↦ by
      rw [Ext1.zero_def, Ext1.mk_eq_mk_iff] at h0
      obtain ⟨φ, _, _⟩ := (Extension.rel_iff _ _).mp h0
      have hsum_L : (∑ v : CyclicQuiver r, Module.finrank k
          (tubeIndec.{max u v w} k r (v.val.val : ℤ) (v.val.val : ℤ) ⟶ F.obj P_m)) = 1 :=
        sum_finrank_simple_ray.{u, v, w} hS u (l + 1)
      have hsum_R : (∑ v : CyclicQuiver r, Module.finrank k
          (tubeIndec.{max u v w} k r (v.val.val : ℤ) (v.val.val : ℤ) ⟶ F.obj P_m)) = 2 := by
        have hpt : ∀ v : CyclicQuiver r,
            Module.finrank k
              (tubeIndec.{max u v w} k r (v.val.val : ℤ) (v.val.val : ℤ) ⟶ F.obj P_m) =
              Module.finrank k
                (tubeIndec.{max u v w} k r (v.val.val : ℤ) (v.val.val : ℤ) ⟶
                  tubeIndec.{max u v w} k r (m - ((l + 1 : ℕ) : ℤ)) (m - 1)) +
              Module.finrank k
                (tubeIndec.{max u v w} k r (v.val.val : ℤ) (v.val.val : ℤ) ⟶
                  tubeIndec.{max u v w} k r m m) := fun v ↦ by
          have heq : (tubeIndec.{max u v w} k r (v.val.val : ℤ) (v.val.val : ℤ) ⟶ F.obj P_m) ≃ₗ[k]
              (tubeIndec.{max u v w} k r (v.val.val : ℤ) (v.val.val : ℤ) ⟶
                tubeIndec.{max u v w} k r (m - ((l + 1 : ℕ) : ℤ)) (m - 1) ⊞
                  tubeIndec.{max u v w} k r m m) :=
            Linear.homCongr k (Iso.refl _) φ
          rw [heq.finrank_eq, finrank_hom_biprod_tubeCat]
        simp_rw [hpt, Finset.sum_add_distrib,
          sum_finrank_simple_tubeIndec (a := m - ((l + 1 : ℕ) : ℤ)) (b := m - 1) (by omega),
          sum_finrank_simple_tubeIndec (a := m) (b := m) (le_refl m)]
      omega
    let hsc₂ := shortExact_tubeUniserial (k := k) r (a := m - ((l + 1 : ℕ) : ℤ)) (c := m)
      (b := m) (by omega) (le_refl m)
    let e₂ : (ExactStructure.abelian (TubeCat.{max u v w} k r)).Extension
        (tubeIndec.{max u v w} k r m m)
        (tubeIndec.{max u v w} k r (m - ((l + 1 : ℕ) : ℤ)) (m - 1)) :=
      { obj := tubeIndec.{max u v w} k r (m - ((l + 1 : ℕ) : ℤ)) m
        f := tubeMono r (m - ((l + 1 : ℕ) : ℤ)) (m - 1) m (by omega)
        g := tubeEpi r (m - ((l + 1 : ℕ) : ℤ)) m m (by omega)
        zero := (fun {S : ShortComplex _} (_ : S.ShortExact) ↦ S.zero) hsc₂
        conflation := (ExactStructure.abelian_conflation _).mpr hsc₂ }
    have he₂_ne : Ext1.mk e₂ ≠ 0 := fun h0 ↦ by
      rw [Ext1.zero_def, Ext1.mk_eq_mk_iff] at h0
      obtain ⟨φ, _, _⟩ := (Extension.rel_iff _ _).mp h0
      have hind := indecomposable_tubeIndec (k := k) (r := r)
        (a := m - ((l + 1 : ℕ) : ℤ)) (b := m) (by omega)
      rcases hind.2 _ _ φ with hz₁ | hz₂
      · exact absurd ((isZero_tubeIndec_iff _ _).mp hz₁) (by omega)
      · exact absurd ((isZero_tubeIndec_iff _ _).mp hz₂) (by omega)
    have hdim1 : Module.finrank k (extSpace
        (tubeIndec.{max u v w} k r m m).obj
        (tubeIndec.{max u v w} k r (m - ((l + 1 : ℕ) : ℤ)) (m - 1)).obj) = 1 := by
      change Module.finrank k (extSpace (tubeIndecRep k r m m)
        (tubeIndecRep k r (m - ((l + 1 : ℕ) : ℤ)) (m - 1))) = 1
      rw [finrank_extSpace_tubeIndec (le_refl m)]
      have hmax : max (m - ((l + 1 : ℕ) : ℤ)) (m - 1 - (m - m)) = m - 1 := by omega
      rw [hmax, Finset.Icc_self, Finset.filter_singleton]
      simp only [↓reduceIte, Finset.card_singleton]
    exact (nonempty_iso_of_ext1_nonzero_finrank_eq_one hdim1 he₁_ne he₂_ne).elim
      fun φ ↦ ⟨φ.symm⟩

/-- `regularTubeToTubeCat hS` is essentially surjective onto `TubeCat k (regularSimplePeriod hS)`.
-/
instance instEssSurjRegularTubeToTubeCat :
    (regularTubeToTubeCat.{u, v, w} hS).EssSurj where
  mem_essImage Y := by
    let _ := instNeZeroRegularSimplePeriod.{u, v, w} hS
    let F := regularTubeToTubeCat.{u, v, w} hS
    let r := regularSimplePeriod.{u, v, w} hS
    obtain ⟨n, A, hA, ⟨eY⟩⟩ := IsKrullSchmidt.exists_iso_biproduct Y
    have h_comp : ∀ i : Fin n, ∃ M : (orbitTube.{u, v, w} hS).FullSubcategory,
        Nonempty (F.obj M ≅ A i) := fun i ↦ by
      have hiA : Indecomposable (A i) :=
        (IsKrullSchmidt.indecomposable_iff_isLocalRing_end (A i)).mpr (hA i)
      obtain ⟨a, b, hab, ⟨isoA⟩⟩ := exists_iso_tubeIndec_of_indecomposable hiA
      obtain ⟨isoR⟩ := regularTubeToTubeCat_ray_iso.{u, v, w} hS (cyclicVertex r b)
        (b - a).toNat rfl
      have hba : b - ((b - a).toNat : ℤ) = a := by omega
      exact ⟨⟨regularTubeRay.{u, v, w} hS (cyclicVertex r b) (b - a).toNat,
          regularTubeRay_mem_orbitTube.{u, v, w} hS _ _⟩,
        ⟨isoR ≪≫ eqToIso (by rw [hba]) ≪≫ isoA.symm⟩⟩
    choose M isoM using h_comp
    have hisoM : ∀ i : Fin n, F.obj (M i) ≅ A i := fun i ↦ (isoM i).some
    refine ⟨⨁ M, ⟨F.mapBiproduct M ≪≫ biproduct.mapIso hisoM ≪≫ eY.symm⟩⟩

/-! ### 3. Fullness of `regularTubeToTubeCat` -/

private noncomputable def orbitTubeHomEquivMod {X Y : (orbitTube.{u, v, w} hS).FullSubcategory} :
    (X ⟶ Y) ≃ₗ[k] (X.obj.obj ⟶ Y.obj.obj) where
  toFun f := f.hom.hom
  invFun f := (orbitTube.{u, v, w} hS).homMk ((ModuleCat.finDimProp k (pathAlgebra k Q)).homMk f)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- For `L` above both the stabilization threshold of `N` and the nilpotency threshold of `F(N)`,
`(regularTubeToTubeCat hS).map` is bijective on morphisms from `regularTubeRay hS u L` to `N`. -/
theorem regularTubeRay_hom_bijective
    (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    (N : (orbitTube.{u, v, w} hS).FullSubcategory) {L N₀ : ℕ}
    (hstab : Function.Bijective (regularTubeVertexSpaceOf.{u, v, w} hS N.obj u L))
    (hnilp : ∀ {v w' : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)}
      (p : _root_.Quiver.Path v w'), N₀ ≤ p.length →
      (regularTubeRep.{u, v, w} hS N.obj).map p = 0)
    (hNL : N₀ ≤ L + 1) :
    Function.Bijective
      ((regularTubeToTubeCat.{u, v, w} hS).map :
        (⟨regularTubeRay.{u, v, w} hS u L, regularTubeRay_mem_orbitTube.{u, v, w} hS u L⟩ ⟶ N) →
          ((regularTubeToTubeCat.{u, v, w} hS).obj
            ⟨regularTubeRay.{u, v, w} hS u L, regularTubeRay_mem_orbitTube.{u, v, w} hS u L⟩ ⟶
            (regularTubeToTubeCat.{u, v, w} hS).obj N)) := by
  let _ := instNeZeroRegularSimplePeriod.{u, v, w} hS
  let F := regularTubeToTubeCat.{u, v, w} hS
  let r := regularSimplePeriod.{u, v, w} hS
  let P : (orbitTube.{u, v, w} hS).FullSubcategory :=
    ⟨regularTubeRay.{u, v, w} hS u L, regularTubeRay_mem_orbitTube.{u, v, w} hS u L⟩
  let fMap : (P ⟶ N) →ₗ[k] (F.obj P ⟶ F.obj N) :=
    { toFun := fun φ ↦ F.map φ
      map_add' := fun _ _ ↦ F.map_add
      map_smul' := fun c φ ↦ F.map_smul c φ }
  have hinj : Function.Injective fMap := fun _ _ h ↦ F.map_injective h
  let m : ℤ := (u.val.val : ℤ)
  have hu : cyclicVertex r m = u := by ext; simp [cyclicVertex_def, m]
  obtain ⟨iso⟩ := regularTubeToTubeCat_ray_iso.{u, v, w} hS u L hu
  let eL : (P ⟶ N) ≃ₗ[k] regularTubeVertexSpace.{u, v, w} hS N.obj u :=
    (orbitTubeHomEquivMod hS).trans (regularTubeVertexSpaceOfEquiv.{u, v, w} hS u L hstab)
  let p := cyclicIntPath r (a := m - L - 1) (b := m) (by omega)
  have hp_zero : ((regularTubeRep.{u, v, w} hS N.obj).map p).hom = 0 := by
    have hlen : N₀ ≤ p.length := by rw [length_cyclicIntPath]; omega
    rw [hnilp p hlen]; rfl
  have hker_top : LinearMap.ker (((regularTubeRep.{u, v, w} hS N.obj).map p).hom) = ⊤ := by
    rw [hp_zero]; exact LinearMap.ker_zero
  let eR : (F.obj P ⟶ F.obj N) ≃ₗ[k] regularTubeVertexSpace.{u, v, w} hS N.obj u :=
    (((Linear.homCongr k iso (Iso.refl (F.obj N))).trans
      (InducedCategory.homLinearEquiv (R := k)
        (X := tubeIndec.{max u v w} k r (m - L) m) (Y := F.obj N))).trans
      (tubeIndecHomLinearEquiv (a := m - L) (b := m) (by omega)
        (regularTubeRep.{u, v, w} hS N.obj))).trans
      ((LinearEquiv.ofEq _ _ hker_top).trans
        (Submodule.topEquiv.trans
          (eqToIso (congrArg (fun w ↦ ModuleCat.of k
            (regularTubeVertexSpace.{u, v, w} hS N.obj w)) hu)).toLinearEquiv))
  have _ : FiniteDimensional k (P ⟶ N) := eL.symm.finiteDimensional
  have _ : FiniteDimensional k (F.obj P ⟶ F.obj N) := eR.symm.finiteDimensional
  have hdim : Module.finrank k (P ⟶ N) = Module.finrank k (F.obj P ⟶ F.obj N) :=
    eL.finrank_eq.trans eR.finrank_eq.symm
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/-- Every object `M ∈ orbitTube hS` admits an epimorphism from a finite biproduct of ray modules
at any level `L` above `L₀` and the stabilization threshold of `M`. -/
theorem exists_biproduct_ray_epi
    (M : (orbitTube.{u, v, w} hS).FullSubcategory) (L₀ : ℕ) :
    ∃ (L : ℕ) (_ : L₀ ≤ L) (n : ℕ)
      (u : Fin n → CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
      (Φ : (⨁ fun i ↦ (⟨regularTubeRay.{u, v, w} hS (u i) L,
        regularTubeRay_mem_orbitTube.{u, v, w} hS (u i) L⟩ :
          (orbitTube.{u, v, w} hS).FullSubcategory)) ⟶ M),
      Epi Φ := by
  let _ := instNeZeroRegularSimplePeriod.{u, v, w} hS
  let F := regularTubeToTubeCat.{u, v, w} hS
  let r := regularSimplePeriod.{u, v, w} hS
  obtain ⟨L_stab, hL_stab⟩ := exists_stabilize_regularTubeRay_hom.{u, v, w} hS M.2
  let L := max L₀ L_stab
  have hL_ge0 : L₀ ≤ L := le_max_left L₀ L_stab
  have hL_ge_stab : ∀ v : CyclicQuiver r,
      Function.Bijective (regularTubeVertexSpaceOf.{u, v, w} hS M.obj v L) := fun v ↦
    hL_stab v L (le_max_right L₀ L_stab)
  have hfd_hom : ∀ v : CyclicQuiver r,
      FiniteDimensional k ((regularTubeRay.{u, v, w} hS v L).obj ⟶ M.obj.obj) := fun v ↦
    (regularTubeVertexSpaceOfEquiv.{u, v, w} hS v L (hL_ge_stab v)).symm.finiteDimensional
  let d (v : CyclicQuiver r) : ℕ :=
    Module.finrank k ((regularTubeRay.{u, v, w} hS v L).obj ⟶ M.obj.obj)
  let b (v : CyclicQuiver r) :
      Module.Basis (Fin (d v)) k ((regularTubeRay.{u, v, w} hS v L).obj ⟶ M.obj.obj) :=
    Module.finBasis k _
  let ι_idx := Σ v : CyclicQuiver r, Fin (d v)
  let eqIdx : ι_idx ≃ Fin (Fintype.card ι_idx) := Fintype.equivFin ι_idx
  let u : Fin (Fintype.card ι_idx) → CyclicQuiver r := fun i ↦ (eqIdx.symm i).1
  let P (i : Fin (Fintype.card ι_idx)) : (orbitTube.{u, v, w} hS).FullSubcategory :=
    ⟨regularTubeRay.{u, v, w} hS (u i) L, regularTubeRay_mem_orbitTube.{u, v, w} hS (u i) L⟩
  let Φ : (⨁ P) ⟶ M := biproduct.desc fun i ↦
    (orbitTube.{u, v, w} hS).homMk (X := P i) (Y := M)
      ((ModuleCat.finDimProp k (pathAlgebra k Q)).homMk
        (X := (P i).obj) (Y := M.obj) (b (eqIdx.symm i).1 (eqIdx.symm i).2))
  have hmem_i : ∀ i : Fin (Fintype.card ι_idx),
      regularTubeVertexSpaceOf.{u, v, w} hS M.obj (u i) L
          (b (eqIdx.symm i).1 (eqIdx.symm i).2) ∈
        LinearMap.range (regularTubeVertexMap.{u, v, w} hS Φ.hom (u i)) := fun i ↦ by
    refine ⟨regularTubeVertexMap.{u, v, w} hS (biproduct.ι P i).hom (u i)
        (regularTubeVertexSpaceOf.{u, v, w} hS (P i).obj (u i) L (𝟙 (P i).obj.obj)), ?_⟩
    rw [← LinearMap.comp_apply, ← regularTubeVertexMap_comp,
      ← ObjectProperty.FullSubcategory.comp_hom, biproduct.ι_desc,
      regularTubeVertexMap_of.{u, v, w} hS _ (u i) L (𝟙 (P i).obj.obj), Category.id_comp]
    rfl
  have hF_epi_app : ∀ v : CyclicQuiver r,
      Epi ((F.map Φ).hom.app ((Paths.of (CyclicQuiver r)).obj v)) := fun v ↦ by
    rw [ModuleCat.epi_iff_surjective]
    intro z
    obtain ⟨g, rfl⟩ := (hL_ge_stab v).2 z
    have hmem_basis : ∀ j : Fin (d v),
        regularTubeVertexSpaceOf.{u, v, w} hS M.obj v L (b v j) ∈
          LinearMap.range (regularTubeVertexMap.{u, v, w} hS Φ.hom v) := fun j ↦ by
      have hp : eqIdx.symm (eqIdx ⟨v, j⟩) = ⟨v, j⟩ := eqIdx.symm_apply_apply ⟨v, j⟩
      have hmem_pair : ∀ p : ι_idx,
          regularTubeVertexSpaceOf.{u, v, w} hS M.obj p.1 L (b p.1 p.2) ∈
            LinearMap.range (regularTubeVertexMap.{u, v, w} hS Φ.hom p.1) →
          p = ⟨v, j⟩ →
          regularTubeVertexSpaceOf.{u, v, w} hS M.obj v L (b v j) ∈
            LinearMap.range (regularTubeVertexMap.{u, v, w} hS Φ.hom v) := by
        intro p hp' heq; subst heq; exact hp'
      exact hmem_pair (eqIdx.symm (eqIdx ⟨v, j⟩)) (hmem_i (eqIdx ⟨v, j⟩)) hp
    have hmem_g : regularTubeVertexSpaceOf.{u, v, w} hS M.obj v L g ∈
        LinearMap.range (regularTubeVertexMap.{u, v, w} hS Φ.hom v) := by
      rw [← (b v).sum_repr g, map_sum]
      exact Submodule.sum_mem _ fun j _ ↦ by
        rw [map_smul]; exact Submodule.smul_mem _ _ (hmem_basis j)
    obtain ⟨w, hw⟩ := hmem_g
    refine ⟨w, ?_⟩
    have happ :
        (ConcreteCategory.hom ((F.map Φ).hom.app ((Paths.of (CyclicQuiver r)).obj v))) w =
          regularTubeVertexMap.{u, v, w} hS Φ.hom v w :=
      LinearMap.congr_fun (regularTubeRepMap_app.{u, v, w} hS Φ.hom v) w
    exact happ.trans hw
  have hF_epi_app' : ∀ v : Paths (CyclicQuiver r), Epi ((F.map Φ).hom.app v) := hF_epi_app
  have hF_epi_nat : Epi (F.map Φ).hom := NatTrans.epi_of_epi_app (F.map Φ).hom
  have hF_epi : Epi (F.map Φ) := (isTubeNilpotent k r).ι.epi_of_epi_map hF_epi_nat
  let C := cokernel Φ
  let π : M ⟶ C := cokernel.π Φ
  let sc : ShortComplex (orbitTube.{u, v, w} hS).FullSubcategory :=
    ShortComplex.mk (kernel.ι π) π (kernel.condition π)
  have hsc : sc.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel π))
      inferInstance inferInstance
  have hFπ_epi : Epi (F.map π) := (regularTubeToTubeCat_map_shortExact.{u, v, w} hS hsc).epi_g
  have hFπ_zero : F.map π = 0 := (cancel_epi (F.map Φ)).mp <| by
    rw [← F.map_comp, cokernel.condition, F.map_zero, Limits.comp_zero]
  have hzFC : IsZero (F.obj C) := (IsZero.iff_id_eq_zero _).mpr <|
    (cancel_epi (F.map π)).mp (by rw [Category.comp_id, hFπ_zero, Limits.comp_zero])
  have hzC : IsZero C := isZero_of_isZero_regularTubeToTubeCat.{u, v, w} hS hzFC
  have hΦ_epi : Epi Φ := Abelian.epi_of_cokernel_π_eq_zero Φ (hzC.eq_of_tgt π 0)
  exact ⟨L, hL_ge0, Fintype.card ι_idx, u, Φ, hΦ_epi⟩

/-- `regularTubeToTubeCat hS` is a full functor. -/
instance instFullRegularTubeToTubeCat :
    (regularTubeToTubeCat.{u, v, w} hS).Full where
  map_surjective {M N} g := by
    let F := regularTubeToTubeCat.{u, v, w} hS
    obtain ⟨L_N, hL_N⟩ := exists_stabilize_regularTubeRay_hom.{u, v, w} hS N.2
    obtain ⟨_, N₀, hN₀⟩ := (F.obj N).property
    obtain ⟨L, hL_ge, n, u, Φ, hΦ_epi⟩ :=
      exists_biproduct_ray_epi.{u, v, w} hS M (max L_N N₀)
    let P (i : Fin n) : (orbitTube.{u, v, w} hS).FullSubcategory :=
      ⟨regularTubeRay.{u, v, w} hS (u i) L, regularTubeRay_mem_orbitTube.{u, v, w} hS (u i) L⟩
    have hcomp : ∀ i : Fin n, ∃ f_i : P i ⟶ N,
        F.map f_i = F.map (biproduct.ι P i) ≫ F.map Φ ≫ g := fun i ↦
      (regularTubeRay_hom_bijective.{u, v, w} hS (u i) N
        (hL_N (u i) L ((le_max_left L_N N₀).trans hL_ge)) hN₀
        (by omega)).2 (F.map (biproduct.ι P i) ≫ F.map Φ ≫ g)
    choose f_i hf_i using hcomp
    let f₀ : (⨁ P) ⟶ N := biproduct.desc f_i
    have hf₀ : F.map f₀ = F.map Φ ≫ g := by
      rw [← cancel_epi (F.mapBiproduct P).inv]
      apply biproduct.hom_ext'
      intro i
      have hι : biproduct.ι (F.obj ∘ P) i ≫ (F.mapBiproduct P).inv =
          F.map (biproduct.ι P i) := by
        rw [Functor.mapBiproduct_inv, biproduct.ι_desc]
      rw [← Category.assoc, hι, ← F.map_comp, biproduct.ι_desc, hf_i i]
      rw [← Category.assoc (biproduct.ι (F.obj ∘ P) i), hι]
    let K := kernel Φ
    let ιK : K ⟶ ⨁ P := kernel.ι Φ
    have hK_zero : ιK ≫ f₀ = 0 := by
      apply F.map_injective
      rw [F.map_comp, F.map_zero, hf₀, ← Category.assoc, ← F.map_comp, kernel.condition,
        F.map_zero, Limits.zero_comp]
    let sc : ShortComplex (orbitTube.{u, v, w} hS).FullSubcategory :=
      ShortComplex.mk ιK Φ (kernel.condition Φ)
    have hsc : sc.ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel Φ))
        inferInstance hΦ_epi
    obtain ⟨f, hf⟩ := hsc.exact.desc' f₀ hK_zero
    have hFΦ_epi : Epi (F.map Φ) := (regularTubeToTubeCat_map_shortExact.{u, v, w} hS hsc).epi_g
    refine ⟨f, (cancel_epi (F.map Φ)).mp ?_⟩
    rw [← F.map_comp, hf, hf₀]

/-! ### 4. Realization Equivalence and `IsExactRegularTube` -/

/-- **Orbit tube realization equivalence**: for any regular simple `S` of minimal `τ`-period `r`
over a finite Euclidean quiver `Q` and algebraically closed field `k`, `regularTubeToTubeCat hS`
upgrades to an equivalence of categories `(orbitTube hS).FullSubcategory ≌ TubeCat k r`. -/
noncomputable def orbitTubeEquivTubeCat :
    (orbitTube.{u, v, w} hS).FullSubcategory ≌
      TubeCat.{max u v w} k (regularSimplePeriod.{u, v, w} hS) :=
  let _ : (regularTubeToTubeCat.{u, v, w} hS).IsEquivalence := {}
  (regularTubeToTubeCat.{u, v, w} hS).asEquivalence

/-- **Exact regular tube theorem**: the `τ`-orbit tube `orbitTube hS` of any regular simple
module `S` over a finite Euclidean quiver `Q` and algebraically closed field `k` satisfies all
axioms of `IsExactRegularTube (regularSimplePeriod hS) (orbitTube hS)`. -/
theorem isExactRegularTube_orbitTube :
    IsExactRegularTube.{u, v, w} (regularSimplePeriod.{u, v, w} hS) (orbitTube.{u, v, w} hS) where
  r_pos := regularSimplePeriod_pos.{u, v, w} hS
  containsZero := orbitTube_containsZero.{u, v, w} hS
  closedUnderKernels := orbitTube_isClosedUnderKernels.{u, v, w} hS
  closedUnderCokernels := orbitTube_isClosedUnderCokernels.{u, v, w} hS
  closedUnderFiniteProducts := orbitTube_isClosedUnderFiniteProducts.{u, v, w} hS
  closedUnderExtensions := orbitTube_isClosedUnderExtensions.{u, v, w} hS
  le_regularClass := orbitTube_le_regularClass.{u, v, w} hS
  tauClosed := orbitTube_isTauClosedClass.{u, v, w} hS
  hom_orthogonal := orbitTube_hom_orthogonal.{u, v, w} hS
  equivTubeCat := ⟨orbitTubeEquivTubeCat.{u, v, w} hS⟩

end OrbitTubeRealization

end PaperLib.RepresentationTheory.Quiver
