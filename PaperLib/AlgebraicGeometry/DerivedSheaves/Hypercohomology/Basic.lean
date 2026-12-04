module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import TauCeti.CategoryTheory.Sites.Continuous

/-!
# Total Right Derived Functors on `D⁺`, Site Hypercohomology, and Truncation Stabilization

Core definitions and homological properties of hyper-derived cohomology `ℝⁿF : D⁺(C) ⥤ D`, site
derived global sections `RΓ(C, -)` and hypercohomology `ℍⁿ(C, -)`, and site derived pushforwards
`Rf_*` and hyper-direct images `ℝⁿf_*`:

* **Hyper-derived cohomology and site specializations**: `Functor.rightDerivedPlusCohomology`,
  `NatTrans.rightDerivedPlusCohomology`, `Sheaf.derivedGlobalSectionsPlus`,
  `Sheaf.hypercohomologyFunctor`, `Functor.sheafDerivedPushforwardPlus`, and
  `Functor.sheafHyperDirectImage`, with complete `_def`, `@[simp]` evaluation, and functoriality
  APIs.
* **Long exact sequence, left `t`-exactness, and truncation stabilization**: preservation of
  distinguished triangles (`map_distinguished_rightDerivedFunctorPlus`), connecting morphisms
  `rightDerivedPlusCohomologyδ`, exactness in all three positions, `IsGE` preservation
  (`isGE_rightDerivedFunctorPlus_obj`), lower vanishing, and stabilization along canonical
  truncations `τ_{≤ n} K ⟶ K` for `m ≤ n`.

## Main declarations

* `CategoryTheory.Functor.rightDerivedPlusCohomology`,
  `CategoryTheory.NatTrans.rightDerivedPlusCohomology`,
  `CategoryTheory.Sheaf.derivedGlobalSectionsPlus`,
  `CategoryTheory.Sheaf.hypercohomologyFunctor`,
  `CategoryTheory.Functor.sheafDerivedPushforwardPlus`,
  `CategoryTheory.Functor.sheafHyperDirectImage`.
* `CategoryTheory.Functor.map_distinguished_rightDerivedFunctorPlus`,
  `CategoryTheory.Functor.rightDerivedPlusCohomologyδ`,
  `CategoryTheory.Functor.comp_rightDerivedPlusCohomologyδ`,
  `CategoryTheory.Functor.rightDerivedPlusCohomologyδ_comp`,
  `CategoryTheory.Functor.rightDerivedPlusCohomology_exact₁`,
  `CategoryTheory.Functor.rightDerivedPlusCohomology_exact₂`,
  `CategoryTheory.Functor.rightDerivedPlusCohomology_exact₃`,
  `CategoryTheory.Functor.isGE_rightDerivedFunctorPlus_obj`,
  `CategoryTheory.Functor.isZero_rightDerivedPlusCohomology_of_isGE`,
  `CategoryTheory.Functor.isIso_rightDerivedPlusCohomology_truncLEι`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated

/-! ### 1. Hyper-derived cohomology, site hypercohomology, and site derived pushforwards -/

namespace CategoryTheory

section HyperDerivedCohomology

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]

namespace Functor

variable (F : C ⥤ D) [F.Additive]

/-- For an additive functor `F : C ⥤ D` between abelian categories admitting derived categories
with `[EnoughInjectives C]`, the `n`-th hyper-derived cohomology functor is
`F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor D n`. -/
@[expose]
noncomputable def rightDerivedPlusCohomology (n : ℤ) : DerivedCategory.Plus C ⥤ D :=
  F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor D n

/-- Unfolding identity for `CategoryTheory.Functor.rightDerivedPlusCohomology`. -/
lemma rightDerivedPlusCohomology_def (n : ℤ) :
    F.rightDerivedPlusCohomology n =
      F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor D n :=
  (rfl)

/-- Evaluation of `F.rightDerivedPlusCohomology n` on an object `K : DerivedCategory.Plus C`. -/
@[simp, grind =]
lemma rightDerivedPlusCohomology_obj (n : ℤ) (K : DerivedCategory.Plus C) :
    (F.rightDerivedPlusCohomology n).obj K =
      (DerivedCategory.homologyFunctor D n).obj
        (DerivedCategory.Plus.ι.obj (F.rightDerivedFunctorPlus.obj K)) := (rfl)

/-- Action of `F.rightDerivedPlusCohomology n` on a morphism `f : K ⟶ L` in
`DerivedCategory.Plus C`. -/
@[simp, grind =]
lemma rightDerivedPlusCohomology_map (n : ℤ) {K L : DerivedCategory.Plus C} (f : K ⟶ L) :
    (F.rightDerivedPlusCohomology n).map f =
      (DerivedCategory.homologyFunctor D n).map
        (DerivedCategory.Plus.ι.map (F.rightDerivedFunctorPlus.map f)) := (rfl)

/-- Every hyper-derived cohomology functor is additive. -/
instance instAdditiveRightDerivedPlusCohomology (n : ℤ) :
    (F.rightDerivedPlusCohomology n).Additive := by
  rw [rightDerivedPlusCohomology_def]; infer_instance

/-- Every hyper-derived cohomology functor is homological. -/
instance instIsHomologicalRightDerivedPlusCohomology (n : ℤ) :
    (F.rightDerivedPlusCohomology n).IsHomological := by
  rw [rightDerivedPlusCohomology_def]; infer_instance

end Functor

namespace NatTrans

variable {F₁ F₂ F₃ : C ⥤ D} [F₁.Additive] [F₂.Additive] [F₃.Additive]

/-- The natural transformation `F₁.rightDerivedPlusCohomology n ⟶ F₂.rightDerivedPlusCohomology n`
induced by a natural transformation `τ : F₁ ⟶ F₂` of additive functors. -/
@[expose]
noncomputable def rightDerivedPlusCohomology (τ : F₁ ⟶ F₂) (n : ℤ) :
    F₁.rightDerivedPlusCohomology n ⟶ F₂.rightDerivedPlusCohomology n :=
  Functor.whiskerRight τ.rightDerivedFunctorPlus
    (DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor D n)

/-- Unfolding identity for `CategoryTheory.NatTrans.rightDerivedPlusCohomology`. -/
lemma rightDerivedPlusCohomology_def (τ : F₁ ⟶ F₂) (n : ℤ) :
    τ.rightDerivedPlusCohomology n =
      Functor.whiskerRight τ.rightDerivedFunctorPlus
        (DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor D n) := (rfl)

/-- Component of `τ.rightDerivedPlusCohomology n` at `K : DerivedCategory.Plus C`. -/
@[simp, grind =]
lemma rightDerivedPlusCohomology_app (τ : F₁ ⟶ F₂) (n : ℤ) (K : DerivedCategory.Plus C) :
    (τ.rightDerivedPlusCohomology n).app K =
      (DerivedCategory.homologyFunctor D n).map
        (DerivedCategory.Plus.ι.map (τ.rightDerivedFunctorPlus.app K)) := (rfl)

variable (F₁) in
/-- `NatTrans.rightDerivedPlusCohomology` preserves the identity natural transformation. -/
@[simp]
lemma rightDerivedPlusCohomology_id (n : ℤ) :
    NatTrans.rightDerivedPlusCohomology (𝟙 F₁) n = 𝟙 (F₁.rightDerivedPlusCohomology n) := by
  ext K
  simp only [rightDerivedPlusCohomology_app, NatTrans.rightDerivedFunctorPlus_id,
    NatTrans.id_app, DerivedCategory.Plus.ι.map_id,
    (DerivedCategory.homologyFunctor D n).map_id]; rfl

/-- `NatTrans.rightDerivedPlusCohomology` preserves composition of natural transformations. -/
@[reassoc, simp]
lemma rightDerivedPlusCohomology_comp (τ : F₁ ⟶ F₂) (τ' : F₂ ⟶ F₃) (n : ℤ) :
    (τ ≫ τ').rightDerivedPlusCohomology n =
      τ.rightDerivedPlusCohomology n ≫ τ'.rightDerivedPlusCohomology n := by
  ext K
  simp only [rightDerivedPlusCohomology_app, NatTrans.rightDerivedFunctorPlus_comp,
    NatTrans.comp_app, DerivedCategory.Plus.ι.map_comp,
    (DerivedCategory.homologyFunctor D n).map_comp]; rfl

/-- `NatTrans.rightDerivedPlusCohomology` preserves addition of natural transformations. -/
@[simp]
lemma rightDerivedPlusCohomology_add (τ τ' : F₁ ⟶ F₂) (n : ℤ) :
    (τ + τ').rightDerivedPlusCohomology n =
      τ.rightDerivedPlusCohomology n + τ'.rightDerivedPlusCohomology n := by
  ext K
  simp only [rightDerivedPlusCohomology_app, NatTrans.rightDerivedFunctorPlus_add,
    NatTrans.app_add, DerivedCategory.Plus.ι.map_add,
    (DerivedCategory.homologyFunctor D n).map_add]; rfl

/-- `NatTrans.rightDerivedPlusCohomology` preserves subtraction of natural transformations. -/
@[simp]
lemma rightDerivedPlusCohomology_sub (τ τ' : F₁ ⟶ F₂) (n : ℤ) :
    (τ - τ').rightDerivedPlusCohomology n =
      τ.rightDerivedPlusCohomology n - τ'.rightDerivedPlusCohomology n := by
  ext K
  simp only [rightDerivedPlusCohomology_app, NatTrans.rightDerivedFunctorPlus_sub,
    NatTrans.app_sub, DerivedCategory.Plus.ι.map_sub,
    (DerivedCategory.homologyFunctor D n).map_sub]; rfl

/-- `NatTrans.rightDerivedPlusCohomology` preserves negation of natural transformations. -/
@[simp]
lemma rightDerivedPlusCohomology_neg (τ : F₁ ⟶ F₂) (n : ℤ) :
    (-τ).rightDerivedPlusCohomology n = -τ.rightDerivedPlusCohomology n := by
  ext K
  simp only [rightDerivedPlusCohomology_app, NatTrans.rightDerivedFunctorPlus_neg,
    NatTrans.app_neg, DerivedCategory.Plus.ι.map_neg,
    (DerivedCategory.homologyFunctor D n).map_neg]; rfl

variable (F₁ F₂) in
/-- `NatTrans.rightDerivedPlusCohomology` preserves the zero natural transformation. -/
@[simp]
lemma rightDerivedPlusCohomology_zero (n : ℤ) :
    (0 : F₁ ⟶ F₂).rightDerivedPlusCohomology n = 0 := by
  ext K
  simp only [rightDerivedPlusCohomology_app, NatTrans.rightDerivedFunctorPlus_zero,
    NatTrans.app_zero, DerivedCategory.Plus.ι.map_zero,
    (DerivedCategory.homologyFunctor D n).map_zero]; rfl

end NatTrans

end HyperDerivedCohomology

namespace Sheaf

section SiteGlobalSections

variable {C : Type*} [Category* C] (J : GrothendieckTopology C)
  (A : Type*) [Category* A] [Abelian A] [HasSheafify J A] [HasGlobalSectionsFunctor J A]

/-- The global sections functor `Sheaf.Γ J A` into an abelian category is additive. -/
instance instAdditiveΓ : (Sheaf.Γ J A).Additive :=
  Functor.additive_of_preserves_binary_products (Sheaf.Γ J A)

section WithDerived
variable [EnoughInjectives (Sheaf J A)]
  [HasDerivedCategory (Sheaf J A)] [HasDerivedCategory A]

/-- The bounded-below derived global sections functor `RΓ(C, -)` on `A`-valued sheaves on `(C, J)`,
defined as `(Sheaf.Γ J A).rightDerivedFunctorPlus`. -/
@[expose]
noncomputable def derivedGlobalSectionsPlus :
    DerivedCategory.Plus (Sheaf J A) ⥤ DerivedCategory.Plus A :=
  (Sheaf.Γ J A).rightDerivedFunctorPlus

/-- Unfolding identity for `CategoryTheory.Sheaf.derivedGlobalSectionsPlus`. -/
lemma derivedGlobalSectionsPlus_def :
    derivedGlobalSectionsPlus J A = (Sheaf.Γ J A).rightDerivedFunctorPlus := (rfl)

/-- Evaluation of `derivedGlobalSectionsPlus J A` on an object `K`. -/
@[simp, grind =]
lemma derivedGlobalSectionsPlus_obj (K : DerivedCategory.Plus (Sheaf J A)) :
    (derivedGlobalSectionsPlus J A).obj K = (Sheaf.Γ J A).rightDerivedFunctorPlus.obj K := (rfl)

/-- Action of `derivedGlobalSectionsPlus J A` on a morphism `f : K ⟶ L`. -/
@[simp, grind =]
lemma derivedGlobalSectionsPlus_map {K L : DerivedCategory.Plus (Sheaf J A)} (f : K ⟶ L) :
    (derivedGlobalSectionsPlus J A).map f = (Sheaf.Γ J A).rightDerivedFunctorPlus.map f := (rfl)

/-- `derivedGlobalSectionsPlus J A` commutes with integer shifts. -/
noncomputable instance instCommShiftDerivedGlobalSectionsPlus :
    (derivedGlobalSectionsPlus J A).CommShift ℤ :=
  inferInstanceAs ((Sheaf.Γ J A).rightDerivedFunctorPlus.CommShift ℤ)

/-- Derived global sections `RΓ(C, -)` form a triangulated functor. -/
instance instIsTriangulatedDerivedGlobalSectionsPlus :
    (derivedGlobalSectionsPlus J A).IsTriangulated :=
  inferInstanceAs (Sheaf.Γ J A).rightDerivedFunctorPlus.IsTriangulated

/-- The `n`-th hypercohomology functor `ℍⁿ(C, -)` (`n : ℤ`) on `DerivedCategory.Plus` of `A`-valued
sheaves on `(C, J)`. -/
@[expose]
noncomputable def hypercohomologyFunctor (n : ℤ) : DerivedCategory.Plus (Sheaf J A) ⥤ A :=
  (Sheaf.Γ J A).rightDerivedPlusCohomology n

/-- Unfolding identity for `CategoryTheory.Sheaf.hypercohomologyFunctor`. -/
lemma hypercohomologyFunctor_def (n : ℤ) :
    hypercohomologyFunctor J A n = (Sheaf.Γ J A).rightDerivedPlusCohomology n := (rfl)

/-- Evaluation of `hypercohomologyFunctor J A n` on an object `K`. -/
@[simp, grind =]
lemma hypercohomologyFunctor_obj (n : ℤ) (K : DerivedCategory.Plus (Sheaf J A)) :
    (hypercohomologyFunctor J A n).obj K =
      (DerivedCategory.homologyFunctor A n).obj
        (DerivedCategory.Plus.ι.obj ((derivedGlobalSectionsPlus J A).obj K)) := (rfl)

/-- Action of `hypercohomologyFunctor J A n` on a morphism `f : K ⟶ L`. -/
@[simp, grind =]
lemma hypercohomologyFunctor_map (n : ℤ) {K L : DerivedCategory.Plus (Sheaf J A)} (f : K ⟶ L) :
    (hypercohomologyFunctor J A n).map f =
      (DerivedCategory.homologyFunctor A n).map
        (DerivedCategory.Plus.ι.map ((derivedGlobalSectionsPlus J A).map f)) := (rfl)

/-- Every site hypercohomology functor is additive. -/
instance instAdditiveHypercohomologyFunctor (n : ℤ) :
    (hypercohomologyFunctor J A n).Additive := by
  rw [hypercohomologyFunctor_def]; infer_instance

/-- Every site hypercohomology functor is homological. -/
instance instIsHomologicalHypercohomologyFunctor (n : ℤ) :
    (hypercohomologyFunctor J A n).IsHomological := by
  rw [hypercohomologyFunctor_def]; infer_instance

end WithDerived
end SiteGlobalSections

end Sheaf

namespace Functor

section SitePushforward

variable {C D : Type*} [Category* C] [Category* D] (u : C ⥤ D)
  (A : Type*) [Category* A] [Abelian A]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) [u.IsContinuous J K]
  [HasSheafify J A] [HasSheafify K A] [EnoughInjectives (Sheaf K A)]
  [HasDerivedCategory (Sheaf J A)] [HasDerivedCategory (Sheaf K A)]

/-- Along a continuous functor `u : C ⥤ D` between sites, the bounded-below derived pushforward
`Rf_*` is `(u.sheafPushforwardContinuous A J K).rightDerivedFunctorPlus`. -/
@[expose]
noncomputable def sheafDerivedPushforwardPlus :
    DerivedCategory.Plus (Sheaf K A) ⥤ DerivedCategory.Plus (Sheaf J A) :=
  (u.sheafPushforwardContinuous A J K).rightDerivedFunctorPlus

/-- Unfolding identity for `CategoryTheory.Functor.sheafDerivedPushforwardPlus`. -/
lemma sheafDerivedPushforwardPlus_def :
    u.sheafDerivedPushforwardPlus A J K =
      (u.sheafPushforwardContinuous A J K).rightDerivedFunctorPlus := (rfl)

/-- Evaluation of `u.sheafDerivedPushforwardPlus A J K` on an object `X`. -/
@[simp, grind =]
lemma sheafDerivedPushforwardPlus_obj (X : DerivedCategory.Plus (Sheaf K A)) :
    (u.sheafDerivedPushforwardPlus A J K).obj X =
      (u.sheafPushforwardContinuous A J K).rightDerivedFunctorPlus.obj X := (rfl)

/-- Action of `u.sheafDerivedPushforwardPlus A J K` on a morphism `f : X ⟶ Y`. -/
@[simp, grind =]
lemma sheafDerivedPushforwardPlus_map {X Y : DerivedCategory.Plus (Sheaf K A)} (f : X ⟶ Y) :
    (u.sheafDerivedPushforwardPlus A J K).map f =
      (u.sheafPushforwardContinuous A J K).rightDerivedFunctorPlus.map f := (rfl)

/-- `sheafDerivedPushforwardPlus` commutes with integer shifts. -/
noncomputable instance instCommShiftSheafDerivedPushforwardPlus :
    (u.sheafDerivedPushforwardPlus A J K).CommShift ℤ :=
  inferInstanceAs ((u.sheafPushforwardContinuous A J K).rightDerivedFunctorPlus.CommShift ℤ)

/-- The site-level bounded-below derived pushforward is triangulated. -/
instance instIsTriangulatedSheafDerivedPushforwardPlus :
    (u.sheafDerivedPushforwardPlus A J K).IsTriangulated :=
  inferInstanceAs (u.sheafPushforwardContinuous A J K).rightDerivedFunctorPlus.IsTriangulated

/-- The `n`-th hyper-direct-image functor `ℝⁿf_*` (`n : ℤ`) along a continuous functor `u : C ⥤ D`
between sites. -/
@[expose]
noncomputable def sheafHyperDirectImage (n : ℤ) :
    DerivedCategory.Plus (Sheaf K A) ⥤ Sheaf J A :=
  (u.sheafPushforwardContinuous A J K).rightDerivedPlusCohomology n

/-- Unfolding identity for `CategoryTheory.Functor.sheafHyperDirectImage`. -/
lemma sheafHyperDirectImage_def (n : ℤ) :
    u.sheafHyperDirectImage A J K n =
      (u.sheafPushforwardContinuous A J K).rightDerivedPlusCohomology n := (rfl)

/-- Evaluation of `u.sheafHyperDirectImage A J K n` on an object `X`. -/
@[simp, grind =]
lemma sheafHyperDirectImage_obj (n : ℤ) (X : DerivedCategory.Plus (Sheaf K A)) :
    (u.sheafHyperDirectImage A J K n).obj X =
      (DerivedCategory.homologyFunctor (Sheaf J A) n).obj
        (DerivedCategory.Plus.ι.obj ((u.sheafDerivedPushforwardPlus A J K).obj X)) := (rfl)

/-- Action of `u.sheafHyperDirectImage A J K n` on a morphism `f : X ⟶ Y`. -/
@[simp, grind =]
lemma sheafHyperDirectImage_map (n : ℤ) {X Y : DerivedCategory.Plus (Sheaf K A)} (f : X ⟶ Y) :
    (u.sheafHyperDirectImage A J K n).map f =
      (DerivedCategory.homologyFunctor (Sheaf J A) n).map
        (DerivedCategory.Plus.ι.map ((u.sheafDerivedPushforwardPlus A J K).map f)) := (rfl)

/-- Every site-level hyper-direct-image functor is additive. -/
instance instAdditiveSheafHyperDirectImage (n : ℤ) :
    (u.sheafHyperDirectImage A J K n).Additive := by
  rw [sheafHyperDirectImage_def]; infer_instance

/-- Every site-level hyper-direct-image functor is homological. -/
instance instIsHomologicalSheafHyperDirectImage (n : ℤ) :
    (u.sheafHyperDirectImage A J K n).IsHomological := by
  rw [sheafHyperDirectImage_def]; infer_instance

end SitePushforward

end Functor

end CategoryTheory

/-! ### 2. Long exact sequence, left `t`-exactness, and truncation stabilization -/

namespace CategoryTheory.Functor

section LongExactAndTruncation

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive]

/-- `F.rightDerivedFunctorPlus` preserves distinguished triangles in `DerivedCategory.Plus`. -/
theorem map_distinguished_rightDerivedFunctorPlus (T : Triangle (DerivedCategory.Plus C))
    (hT : T ∈ distTriang (DerivedCategory.Plus C)) :
    F.rightDerivedFunctorPlus.mapTriangle.obj T ∈ distTriang (DerivedCategory.Plus D) :=
  F.rightDerivedFunctorPlus.map_distinguished T hT

/-- The connecting morphism `δ : ℝⁿ⁰F(T.obj₃) ⟶ ℝⁿ¹F(T.obj₁)` (`n₀ + 1 = n₁`) in the long exact
hyper-derived cohomology sequence of `T`. -/
noncomputable def rightDerivedPlusCohomologyδ (T : Triangle (DerivedCategory.Plus C))
    (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁ := by lia) :
    (F.rightDerivedPlusCohomology n₀).obj T.obj₃ ⟶
      (F.rightDerivedPlusCohomology n₁).obj T.obj₁ :=
  DerivedCategory.HomologySequence.δ
    ((F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).mapTriangle.obj T) n₀ n₁ h

/-- Unfolding identity for `CategoryTheory.Functor.rightDerivedPlusCohomologyδ`. -/
lemma rightDerivedPlusCohomologyδ_def (T : Triangle (DerivedCategory.Plus C))
    (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁ := by lia) :
    F.rightDerivedPlusCohomologyδ T n₀ n₁ h =
      DerivedCategory.HomologySequence.δ
        ((F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).mapTriangle.obj T) n₀ n₁ h := (rfl)

/-- `ℝⁿ⁰F(T.mor₂) ≫ δ = 0` for any distinguished triangle `T` in `D⁺(C)`. -/
@[reassoc]
theorem comp_rightDerivedPlusCohomologyδ (T : Triangle (DerivedCategory.Plus C))
    (hT : T ∈ distTriang (DerivedCategory.Plus C)) (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁ := by lia) :
    (F.rightDerivedPlusCohomology n₀).map T.mor₂ ≫
      F.rightDerivedPlusCohomologyδ T n₀ n₁ h = 0 :=
  DerivedCategory.HomologySequence.comp_δ _
    ((F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).map_distinguished T hT) n₀ n₁ h

/-- `δ ≫ ℝⁿ¹F(T.mor₁) = 0` for any distinguished triangle `T` in `D⁺(C)`. -/
@[reassoc]
theorem rightDerivedPlusCohomologyδ_comp (T : Triangle (DerivedCategory.Plus C))
    (hT : T ∈ distTriang (DerivedCategory.Plus C)) (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁ := by lia) :
    F.rightDerivedPlusCohomologyδ T n₀ n₁ h ≫
      (F.rightDerivedPlusCohomology n₁).map T.mor₁ = 0 :=
  DerivedCategory.HomologySequence.δ_comp _
    ((F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).map_distinguished T hT) n₀ n₁ h

/-- Exactness at `ℝⁿ¹F(T.obj₁)` for a distinguished triangle `T` in `D⁺(C)`. -/
theorem rightDerivedPlusCohomology_exact₁ (T : Triangle (DerivedCategory.Plus C))
    (hT : T ∈ distTriang (DerivedCategory.Plus C)) (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁ := by lia) :
    (ShortComplex.mk _ _ (F.rightDerivedPlusCohomologyδ_comp T hT n₀ n₁ h)).Exact :=
  DerivedCategory.HomologySequence.exact₁ _
    ((F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).map_distinguished T hT) n₀ n₁ h

/-- Exactness at `ℝⁿ⁰F(T.obj₂)` for a distinguished triangle `T` in `D⁺(C)`. -/
theorem rightDerivedPlusCohomology_exact₂ (T : Triangle (DerivedCategory.Plus C))
    (hT : T ∈ distTriang (DerivedCategory.Plus C)) (n₀ : ℤ) :
    (ShortComplex.mk ((F.rightDerivedPlusCohomology n₀).map T.mor₁)
      ((F.rightDerivedPlusCohomology n₀).map T.mor₂)
      (by rw [← Functor.map_comp, comp_distTriang_mor_zero₁₂ _ hT, Functor.map_zero])).Exact :=
  DerivedCategory.HomologySequence.exact₂ _
    ((F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).map_distinguished T hT) n₀

/-- Exactness at `ℝⁿ⁰F(T.obj₃)` for a distinguished triangle `T` in `D⁺(C)`. -/
theorem rightDerivedPlusCohomology_exact₃ (T : Triangle (DerivedCategory.Plus C))
    (hT : T ∈ distTriang (DerivedCategory.Plus C)) (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁ := by lia) :
    (ShortComplex.mk _ _ (F.comp_rightDerivedPlusCohomologyδ T hT n₀ n₁ h)).Exact :=
  DerivedCategory.HomologySequence.exact₃ _
    ((F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).map_distinguished T hT) n₀ n₁ h

/-- **Left `t`-exactness of `RF`.** If `K : DerivedCategory.Plus C` satisfies `K.IsGE p`, then
`F.rightDerivedFunctorPlus.obj K` also satisfies `IsGE p`. -/
theorem isGE_rightDerivedFunctorPlus_obj (K : DerivedCategory.Plus C) (p : ℤ) [K.IsGE p] :
    (F.rightDerivedFunctorPlus.obj K).IsGE p := by
  obtain ⟨L, _, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso K p
  let L' : CochainComplex.Plus C := (InjectiveObject.ι C).mapCochainComplexPlus.obj L
  have : ((F.mapCochainComplexPlus.obj L').obj).IsStrictlyGE p := by
    dsimp [L', Functor.mapCochainComplexPlus]; infer_instance
  have : ((CochainComplex.Plus.ι D ⋙ DerivedCategory.Q).obj
      (F.mapCochainComplexPlus.obj L')).IsGE p :=
    inferInstanceAs ((DerivedCategory.Q.obj (F.mapCochainComplexPlus.obj L').obj).IsGE p)
  have hQ : (DerivedCategory.Plus.ι.obj
      (DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj L'))).IsGE p :=
    DerivedCategory.TStructure.t.isGE_of_iso
      ((DerivedCategory.Plus.QCompιIso D).symm.app (F.mapCochainComplexPlus.obj L')) p
  let eRF := asIso (F.rightDerivedFunctorPlusUnit.app L') ≪≫ F.rightDerivedFunctorPlus.mapIso e
  rw [← DerivedCategory.Plus.isGE_ι_obj_iff]
  exact @TStructure.isGE_of_iso _ _ _ _ _ _ _ DerivedCategory.TStructure.t _ _
    (DerivedCategory.Plus.ι.mapIso eRF) p hQ

/-- If `K : DerivedCategory.Plus C` satisfies `K.IsGE p`, then `ℝⁿF(K)` is zero for all `n < p`. -/
theorem isZero_rightDerivedPlusCohomology_of_isGE (K : DerivedCategory.Plus C) (p : ℤ) [K.IsGE p]
    {n : ℤ} (hn : n < p) : IsZero ((F.rightDerivedPlusCohomology n).obj K) := by
  have := F.isGE_rightDerivedFunctorPlus_obj K p
  exact DerivedCategory.Plus.isZero_homology_of_isGE (F.rightDerivedFunctorPlus.obj K) p n hn

/-- **Truncation stabilization.** For `K : DerivedCategory.Plus C` and `m ≤ n`, the canonical
truncation morphism `τ_{≤ n} K ⟶ K` induces an isomorphism on `ℝᵐF`. -/
theorem isIso_rightDerivedPlusCohomology_truncLEι (K : DerivedCategory.Plus C) {m n : ℤ}
    (hmn : m ≤ n) :
    IsIso ((F.rightDerivedPlusCohomology m).map
      ((DerivedCategory.Plus.TStructure.t.truncLEι n).app K)) := by
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  let T := (t.triangleLEGE n (n + 1) rfl).obj K
  have hT : T ∈ distTriang (DerivedCategory.Plus C) := t.triangleLEGE_distinguished n (n + 1) rfl K
  have : T.obj₃.IsGE (n + 1) := t.isGE_truncGE_obj K (n + 1) (n + 1) le_rfl
  have hz₁ := F.isZero_rightDerivedPlusCohomology_of_isGE T.obj₃ (n + 1) (n := m - 1) (by lia)
  have hz₂ := F.isZero_rightDerivedPlusCohomology_of_isGE T.obj₃ (n + 1) (n := m) (by lia)
  have : Mono ((F.rightDerivedPlusCohomology m).map T.mor₁) :=
    (F.rightDerivedPlusCohomology_exact₁ T hT (m - 1) m (by lia)).mono_g (hz₁.eq_of_src _ _)
  have : Epi ((F.rightDerivedPlusCohomology m).map T.mor₁) :=
    (F.rightDerivedPlusCohomology_exact₂ T hT m).epi_f (hz₂.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi ((F.rightDerivedPlusCohomology m).map T.mor₁)

end LongExactAndTruncation

end CategoryTheory.Functor
