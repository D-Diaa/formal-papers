module

public import PaperLib.AlgebraicGeometry.Morphisms.Projective
public import TauCeti.AlgebraicGeometry.Blowup.Product
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite

import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
import TauCeti.AlgebraicGeometry.RelativeProj.ClosedImmersion

/-!
# Graded-Algebra Pushforward and Projectivity along Finite Morphisms

Pushing forward an `ℕ`-graded quasi-coherent `𝒪_Y`-algebra `A` along an affine morphism `f : Y ⟶ X`
yields an `ℕ`-graded quasi-coherent `𝒪_X`-algebra `pushforwardGradedAlgebra f A` whose relative
`Proj` is canonically isomorphic to `A.relativeProj` over `X`. When `X` is locally Noetherian, `f`
is finite, `A` is generated in degree one, and `A.X 1` is of finite type,
`A.relativeProjToBase ≫ f` is projective. In particular, `I.blowupToBase ≫ f` is projective for
every ideal sheaf `I` on `Y`, and every finite morphism into a locally Noetherian scheme is
projective.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj Opposite DirectSum
open AlgebraicGeometry TauCeti.AlgebraicGeometry IsLocalRing TopologicalSpace

namespace AlgebraicGeometry

noncomputable section

/-! ### 1. Graded-Algebra Pushforward and Projectivity along Finite Morphisms -/

section PushforwardGradedAlgebra

private lemma adjoin_grade_one_eq_top_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    {R₀ : Type*} [CommSemiring R₀] [Algebra R₀ R]
    {S₀ : Type*} [CommSemiring S₀] [Algebra S₀ S]
    {sR : Set R} {sS : Set S} (e : R ≃+* S)
    (h0 : ∀ r : S₀, ∃ r' : R₀, e.symm (algebraMap S₀ S r) = algebraMap R₀ R r')
    (h1 : ∀ x ∈ sS, e.symm x ∈ sR)
    (hgen : Algebra.adjoin S₀ sS = ⊤) :
    Algebra.adjoin R₀ sR = ⊤ := by
  refine top_unique fun x _ ↦ ?_
  have hx : e x ∈ Algebra.adjoin S₀ sS := hgen.symm ▸ trivial
  have hmem : ∀ y, y ∈ Algebra.adjoin S₀ sS → e.symm y ∈ Algebra.adjoin R₀ sR := by
    intro y hy
    refine Algebra.adjoin_induction (fun z hz ↦ Algebra.subset_adjoin (h1 z hz))
      (fun r ↦ by obtain ⟨r', hr'⟩ := h0 r; rw [hr']; exact Subalgebra.algebraMap_mem _ r')
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Subalgebra.add_mem _ ha hb)
      (fun _ _ _ _ ha hb ↦ by rw [map_mul]; exact Subalgebra.mul_mem _ ha hb) hy
  simpa only [RingEquiv.symm_apply_apply] using hmem (e x) hx

private lemma isProjective_relativeProjToBase_of_isGeneratedInDegreeOne {X : Scheme.{u}}
    (A : CommMon (GradedObject ℕ X.Modules)) [∀ n, (A.X n).IsQuasicoherent]
    (hgen : A.IsGeneratedInDegreeOne) [(A.X 1).IsFiniteType] :
    IsProjective A.relativeProjToBase := by
  let A' : GradedQuasicoherentAlgebra X :=
    ⟨A, (TauCeti.AlgebraicGeometry.isGradedQuasicoherentAlgebra_iff A).mpr inferInstance⟩
  let degIso : GradedQuasicoherentAlgebra.degreeOne.obj A' ≅
      (⟨A.X 1, inferInstance⟩ : QuasicoherentSheaf X) :=
    ObjectProperty.isoMk _ (eqToIso (GradedQuasicoherentAlgebra.degree_obj_obj A' 1))
  let i : A.relativeProj ⟶ X.projectiveBundle ⟨A.X 1, inferInstance⟩ :=
    CommMon.relativeProjMap
      (gradedSymmetricAlgebraLift (𝟙 (GradedQuasicoherentAlgebra.degreeOne.obj A'))).hom
      (fun U hU ↦ HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range _
        (GradedQuasicoherentAlgebra.grade_subset_range_gradedSymmetricAlgebraLift A' U hU
          (CommMon.isGeneratedInDegreeOne_iff_adjoin_zero_union_one_eq_top.mp hgen U hU))) ≫
      (Scheme.projectiveBundleCongr degIso.symm).hom
  have hi : IsClosedImmersion i :=
    @IsClosedImmersion.comp _ _ _ _ _
      (GradedQuasicoherentAlgebra.isClosedImmersion_relativeProjMap_gradedSymmetricAlgebraLift
        A' hgen)
      (Scheme.isClosedImmersion_projectiveBundleCongr_hom degIso.symm)
  have hcomm : i ≫ X.projectiveBundleToBase ⟨A.X 1, inferInstance⟩ = A.relativeProjToBase :=
    (Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) (Scheme.projectiveBundleCongr_hom_toBase degIso.symm)).trans
        (CommMon.relativeProjMap_relativeProjToBase _ _)
  exact ⟨⟨⟨A.X 1, inferInstance⟩, inferInstance, i, hi, hcomm⟩⟩

variable {Y X : Scheme.{u}} (f : Y ⟶ X) (A : CommMon (GradedObject ℕ Y.Modules))

/-- Homogeneous degree-zero unit of the pushforward graded algebra `f_* A`. -/
private def pushforwardGradedOne :
    𝟙_ X.Modules ⟶ (Scheme.Modules.pushforward f).obj (A.X 0) :=
  Functor.LaxMonoidal.ε (Scheme.Modules.pushforward f) ≫
    (Scheme.Modules.pushforward f).map A.toMon.one

/-- Homogeneous multiplication of the pushforward graded algebra `f_* A`. -/
private def pushforwardGradedMul (i j : ℕ) :
    (Scheme.Modules.pushforward f).obj (A.X i) ⊗
        (Scheme.Modules.pushforward f).obj (A.X j) ⟶
      (Scheme.Modules.pushforward f).obj (A.X (i + j)) :=
  Functor.LaxMonoidal.μ (Scheme.Modules.pushforward f) (A.X i) (A.X j) ≫
    (Scheme.Modules.pushforward f).map (A.toMon.mul i j)

private lemma pushforwardGradedMul_eq (i j : ℕ) :
    pushforwardGradedMul f A i j =
      ((Iso.refl _).hom ⊗ₘ (Iso.refl _).hom) ≫
        Functor.LaxMonoidal.μ (Scheme.Modules.pushforward f) (A.X i) (A.X j) ≫
          (Scheme.Modules.pushforward f).map (A.toMon.mul i j) ≫ (Iso.refl _).inv := by
  rw [Iso.refl_hom, Iso.refl_hom, Iso.refl_inv, id_tensorHom_id, Category.id_comp,
    Category.comp_id]
  rfl

private lemma pushforwardGradedOne_eq :
    pushforwardGradedOne f A =
      Functor.LaxMonoidal.ε (Scheme.Modules.pushforward f) ≫
        (Scheme.Modules.pushforward f).map A.toMon.one ≫ (Iso.refl _).inv := by
  rw [Iso.refl_inv, Category.comp_id]
  rfl

/-- The underlying graded `𝒪_X`-module of the pushforward graded algebra `f_* A`. -/
private abbrev pushforwardGradedObj : GradedObject ℕ X.Modules :=
  fun n ↦ (Scheme.Modules.pushforward f).obj (A.X n)

/-- The pushforward of an `ℕ`-graded commutative `𝒪_Y`-algebra along a quasi-compact,
quasi-separated morphism `f : Y ⟶ X`, as a `GradedQuasicoherentAlgebra X`. -/
private def pushforwardGradedQcoh [QuasiCompact f] [QuasiSeparated f]
    [∀ n, (A.X n).IsQuasicoherent] : GradedQuasicoherentAlgebra X :=
  have _ : ∀ n, ((Scheme.Modules.pushforward f).obj (A.X n)).IsQuasicoherent :=
    fun n ↦ Scheme.Modules.isQuasicoherent_pushforward (A.X n) f
  GradedQuasicoherentAlgebra.ofHomogeneous
    (pushforwardGradedObj f A)
    (pushforwardGradedOne f A)
    (pushforwardGradedMul f A)
    (GradedObject.one_mul_of_laxMonoidal _ _ (pushforwardGradedMul_eq f A) _ _
      (pushforwardGradedOne_eq f A) A.toMon.one_mul)
    (GradedObject.mul_one_of_laxMonoidal _ _ (pushforwardGradedMul_eq f A) _ _
      (pushforwardGradedOne_eq f A) A.toMon.mul_one)
    (GradedObject.mul_assoc_of_laxMonoidal _ _ (pushforwardGradedMul_eq f A) A.toMon.mul_assoc)
    (GradedObject.mul_comm_of_laxBraided _ _ (pushforwardGradedMul_eq f A) A.mul_comm)

private lemma eqToHom_tensor_eqToHom {C : Type*} [Category C] [MonoidalCategory C]
    {X₁ Y₁ X₂ Y₂ : C} (h₁ : X₁ = Y₁) (h₂ : X₂ = Y₂) :
    eqToHom h₁ ⊗ₘ eqToHom h₂ = eqToHom (by rw [h₁, h₂]) := by
  subst h₁ h₂
  simp

/-- Data identifying an `ℕ`-graded commutative `𝒪_X`-algebra `B` with the pushforward `f_* A`. -/
private structure PushforwardData (B : CommMon (GradedObject ℕ X.Modules)) where
  hX : ∀ n, B.X n = (Scheme.Modules.pushforward f).obj (A.X n)
  hone : B.toMon.one ≫ eqToHom ((congrFun B.toMon_X 0).trans (hX 0)) = pushforwardGradedOne f A
  hmul : ∀ i j, B.toMon.mul i j ≫ eqToHom ((congrFun B.toMon_X (i + j)).trans (hX (i + j))) =
    (eqToHom ((congrFun B.toMon_X i).trans (hX i)) ⊗ₘ
      eqToHom ((congrFun B.toMon_X j).trans (hX j))) ≫ pushforwardGradedMul f A i j

private lemma pushforwardGradedQcoh_data [QuasiCompact f] [QuasiSeparated f]
    [∀ n, (A.X n).IsQuasicoherent] :
    PushforwardData f A (pushforwardGradedQcoh f A).obj := by
  have hX : ∀ n, (pushforwardGradedQcoh f A).obj.X n =
      (Scheme.Modules.pushforward f).obj (A.X n) :=
    fun n ↦ congrFun (GradedQuasicoherentAlgebra.ofHomogeneous_obj_X ..) n
  have hXm : ∀ n, (pushforwardGradedQcoh f A).obj.toMon.X n =
      (Scheme.Modules.pushforward f).obj (A.X n) :=
    fun n ↦ (congrFun (pushforwardGradedQcoh f A).obj.toMon_X n).trans (hX n)
  refine ⟨hX, ?_, ?_⟩
  · have h1 : (pushforwardGradedQcoh f A).obj.toMon.one =
        pushforwardGradedOne f A ≫ eqToHom (hXm 0).symm :=
      GradedQuasicoherentAlgebra.one_ofHomogeneous ..
    rw [h1, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  · intro i j
    have hm : (pushforwardGradedQcoh f A).obj.toMon.mul i j =
        eqToHom (by rw [hXm i, hXm j]) ≫ pushforwardGradedMul f A i j ≫
          eqToHom (hXm (i + j)).symm :=
      GradedQuasicoherentAlgebra.mul_ofHomogeneous _ _ _ _ _ _ _ i j
    rw [hm, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
      eqToHom_tensor_eqToHom]

private def preSiteFunctor [IsAffineHom f] : X.AffineZariskiSite ⥤ Y.AffineZariskiSite where
  obj U := ⟨f ⁻¹ᵁ U.toOpens, U.2.preimage f⟩
  map {V U} i := homOfLE <| by
    obtain ⟨g, hg⟩ := leOfHom i
    refine ⟨(f.app U.toOpens).hom g, ?_⟩
    change Y.basicOpen ((f.app U.toOpens).hom g) = f ⁻¹ᵁ V.toOpens
    rw [← hg, Scheme.preimage_basicOpen]
  map_id _ := rfl
  map_comp _ _ := rfl

section AbstractPushforward

variable (B : CommMon (GradedObject ℕ X.Modules)) (d : PushforwardData f A B)
include d

private def pushforwardSectionsAddEquiv (U : X.Opens) (n : ℕ) :
    Γ(B.X n, U) ≃+ Γ(A.X n, f ⁻¹ᵁ U) :=
  let e := (Scheme.Modules.sectionsFunctor U).mapIso (eqToIso (d.hX n))
  { toFun := e.hom.hom
    invFun := e.inv.hom
    left_inv := fun x ↦ by
      change (e.hom ≫ e.inv).hom x = x
      rw [Iso.hom_inv_id]; rfl
    right_inv := fun x ↦ by
      change (e.inv ≫ e.hom).hom x = x
      rw [Iso.inv_hom_id]; rfl
    map_add' := fun x y ↦ map_add e.hom.hom x y }

private lemma pushforwardSections_gOne (U : X.Opens) (r : Γ(X, U)) :
    pushforwardSectionsAddEquiv f A B d U 0
        (GAlgebra.toFun (R := Γ(X, U)) (A := fun n ↦ Γ(B.X n, U)) r) =
      GAlgebra.toFun (R := Γ(Y, f ⁻¹ᵁ U)) (A := fun n ↦ Γ(A.X n, f ⁻¹ᵁ U)) ((f.app U).hom r) := by
  rw [CommMon.gAlgebraSections_toFun, CommMon.gAlgebraSections_toFun]
  have hstep :
      pushforwardSectionsAddEquiv f A B d U 0
        ((B.toMon.one.app U).hom
          ((Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U)).hom r)) =
      ((Scheme.Modules.sectionsFunctor U).map
          (B.toMon.one ≫ eqToHom ((congrFun B.toMon_X 0).trans (d.hX 0)))).hom
        ((Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U)).hom r) := by
    rw [Functor.map_comp]; rfl
  refine hstep.trans ?_
  rw [d.hone]
  change ((Scheme.Modules.pushforward f).map A.toMon.one).val.app (op U)
      ((Functor.LaxMonoidal.ε (Scheme.Modules.pushforward f)).val.app (op U)
        ((Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U)).hom r)) =
    (A.toMon.one.app (f ⁻¹ᵁ U)).hom
      ((Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor (f ⁻¹ᵁ U))).hom ((f.app U).hom r))
  rw [Scheme.Modules.sectionsFunctor_ε, Scheme.Modules.sectionsFunctor_ε,
    Scheme.Modules.pushforward_ε]
  rfl

private lemma pushforwardSections_gMul (U : X.Opens) {i j : ℕ}
    (x : Γ(B.X i, U)) (y : Γ(B.X j, U)) :
    pushforwardSectionsAddEquiv f A B d U (i + j)
        (GradedMonoid.GMul.mul (A := fun n ↦ Γ(B.X n, U)) x y) =
      GradedMonoid.GMul.mul (A := fun n ↦ Γ(A.X n, f ⁻¹ᵁ U))
        (pushforwardSectionsAddEquiv f A B d U i x)
        (pushforwardSectionsAddEquiv f A B d U j y) := by
  have h1 := CommMon.sections_gMul_def (A := B) U x y
  have h2 := CommMon.sections_gMul_def (A := A) (f ⁻¹ᵁ U)
    (pushforwardSectionsAddEquiv f A B d U i x) (pushforwardSectionsAddEquiv f A B d U j y)
  rw [h1, h2]
  have hXm : ∀ n, B.toMon.X n = (Scheme.Modules.pushforward f).obj (A.X n) :=
    fun n ↦ (congrFun B.toMon_X n).trans (d.hX n)
  let xi : Γ((Scheme.Modules.pushforward f).obj (A.X i), U) :=
    pushforwardSectionsAddEquiv f A B d U i x
  let yj : Γ((Scheme.Modules.pushforward f).obj (A.X j), U) :=
    pushforwardSectionsAddEquiv f A B d U j y
  have hμnat := Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor U)
    (eqToHom (hXm i)) (eqToHom (hXm j))
  have hμ_apply :
      ((Scheme.Modules.sectionsFunctor U).map (eqToHom (hXm i) ⊗ₘ eqToHom (hXm j))).hom
        ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) (B.toMon.X i) (B.toMon.X j)).hom
          (x ⊗ₜ[Γ(X, U)] y)) =
      (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U)
          ((Scheme.Modules.pushforward f).obj (A.X i))
          ((Scheme.Modules.pushforward f).obj (A.X j))).hom
        (xi ⊗ₜ[Γ(X, U)] yj) :=
    congrArg (fun φ ↦ φ.hom (x ⊗ₜ[Γ(X, U)] y)) hμnat.symm
  have hstep1 :
      pushforwardSectionsAddEquiv f A B d U (i + j)
        (((B.toMon.mul i j).app U).hom
          ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U)
            (B.toMon.X i) (B.toMon.X j)).hom (x ⊗ₜ[Γ(X, U)] y))) =
      ((Scheme.Modules.sectionsFunctor U).map
          (B.toMon.mul i j ≫ eqToHom (hXm (i + j)))).hom
        ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) (B.toMon.X i) (B.toMon.X j)).hom
          (x ⊗ₜ[Γ(X, U)] y)) := by
    rw [Functor.map_comp]; rfl
  have hstep2 :
      ((Scheme.Modules.sectionsFunctor U).map
          (B.toMon.mul i j ≫ eqToHom (hXm (i + j)))).hom
        ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) (B.toMon.X i) (B.toMon.X j)).hom
          (x ⊗ₜ[Γ(X, U)] y)) =
      ((Scheme.Modules.sectionsFunctor U).map (pushforwardGradedMul f A i j)).hom
        ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U)
            ((Scheme.Modules.pushforward f).obj (A.X i))
            ((Scheme.Modules.pushforward f).obj (A.X j))).hom
          (xi ⊗ₜ[Γ(X, U)] yj)) := by
    rw [d.hmul i j, Functor.map_comp]
    exact congrArg ((Scheme.Modules.sectionsFunctor U).map (pushforwardGradedMul f A i j)).hom
      hμ_apply
  refine hstep1.trans (hstep2.trans ?_)
  exact congrArg (fun z ↦ ((A.toMon.mul i j).val.app (op (f ⁻¹ᵁ U))) z)
    (SheafOfModules.pushforward_μ_app_tmul f.toRingCatSheafHom
      (A.X i) (A.X j) (op U) xi yj)

private def pushforwardGradedSectionsHom (U : X.Opens) :
    (⨁ n, Γ(B.X n, U)) →+* (⨁ n, Γ(A.X n, f ⁻¹ᵁ U)) :=
  DirectSum.toSemiring
    (fun n ↦ (DirectSum.of (fun m ↦ Γ(A.X m, f ⁻¹ᵁ U)) n).comp
      (pushforwardSectionsAddEquiv f A B d U n).toAddMonoidHom)
    (by
      have h1 : pushforwardSectionsAddEquiv f A B d U 0
          (GradedMonoid.GOne.one (A := fun n ↦ Γ(B.X n, U))) =
          GradedMonoid.GOne.one (A := fun n ↦ Γ(A.X n, f ⁻¹ᵁ U)) := by
        simpa only [CommMon.sections_gOne_def, ← CommMon.gAlgebraSections_toFun, map_one] using
          pushforwardSections_gOne f A B d U 1
      exact (congrArg (DirectSum.of (fun m ↦ Γ(A.X m, f ⁻¹ᵁ U)) 0) h1).trans
        (DirectSum.of_zero_one _))
    (fun {i j} x y ↦
      (congrArg (DirectSum.of (fun m ↦ Γ(A.X m, f ⁻¹ᵁ U)) (i + j))
        (pushforwardSections_gMul f A B d U x y)).trans (DirectSum.of_mul_of _ _).symm)

private lemma pushforwardGradedSectionsHom_of (U : X.Opens) (n : ℕ) (x : Γ(B.X n, U)) :
    pushforwardGradedSectionsHom f A B d U (DirectSum.of (fun m ↦ Γ(B.X m, U)) n x) =
      DirectSum.of (fun m ↦ Γ(A.X m, f ⁻¹ᵁ U)) n (pushforwardSectionsAddEquiv f A B d U n x) :=
  DirectSum.toSemiring_of _ _ _ _ _

private def pushforwardGradedSectionsInv (U : X.Opens) :
    (⨁ n, Γ(A.X n, f ⁻¹ᵁ U)) →+* (⨁ n, Γ(B.X n, U)) :=
  DirectSum.toSemiring
    (fun n ↦ (DirectSum.of (fun m ↦ Γ(B.X m, U)) n).comp
      (pushforwardSectionsAddEquiv f A B d U n).symm.toAddMonoidHom)
    (by
      have h1 : (pushforwardSectionsAddEquiv f A B d U 0).symm
          (GradedMonoid.GOne.one (A := fun n ↦ Γ(A.X n, f ⁻¹ᵁ U))) =
          GradedMonoid.GOne.one (A := fun n ↦ Γ(B.X n, U)) := by
        apply (pushforwardSectionsAddEquiv f A B d U 0).injective
        rw [AddEquiv.apply_symm_apply]
        simpa only [CommMon.sections_gOne_def, ← CommMon.gAlgebraSections_toFun, map_one] using
          (pushforwardSections_gOne f A B d U 1).symm
      exact (congrArg (DirectSum.of (fun m ↦ Γ(B.X m, U)) 0) h1).trans
        (DirectSum.of_zero_one _))
    (fun {i j} x y ↦ by
      have hm : (pushforwardSectionsAddEquiv f A B d U (i + j)).symm
          (GradedMonoid.GMul.mul (A := fun n ↦ Γ(A.X n, f ⁻¹ᵁ U)) x y) =
          GradedMonoid.GMul.mul (A := fun n ↦ Γ(B.X n, U))
            ((pushforwardSectionsAddEquiv f A B d U i).symm x)
            ((pushforwardSectionsAddEquiv f A B d U j).symm y) := by
        apply (pushforwardSectionsAddEquiv f A B d U (i + j)).injective
        rw [AddEquiv.apply_symm_apply, pushforwardSections_gMul,
          AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
      exact (congrArg (DirectSum.of (fun m ↦ Γ(B.X m, U)) (i + j))
        hm).trans (DirectSum.of_mul_of _ _).symm)

private lemma pushforwardGradedSectionsInv_of (U : X.Opens) (n : ℕ) (x : Γ(A.X n, f ⁻¹ᵁ U)) :
    pushforwardGradedSectionsInv f A B d U (DirectSum.of (fun m ↦ Γ(A.X m, f ⁻¹ᵁ U)) n x) =
      DirectSum.of (fun m ↦ Γ(B.X m, U)) n ((pushforwardSectionsAddEquiv f A B d U n).symm x) :=
  DirectSum.toSemiring_of _ _ _ _ _

/-- The canonical ring isomorphism identifying `⨁ n, Γ(B_n, U)` with `⨁ n, Γ(A_n, f⁻¹ U)`. -/
private def pushforwardGradedSectionsRingEquiv (U : X.Opens) :
    (⨁ n, Γ(B.X n, U)) ≃+* (⨁ n, Γ(A.X n, f ⁻¹ᵁ U)) :=
  RingEquiv.ofRingHom (pushforwardGradedSectionsHom f A B d U)
    (pushforwardGradedSectionsInv f A B d U)
    (DirectSum.ringHom_ext fun n a ↦ by
      rw [RingHom.comp_apply, RingHom.id_apply, pushforwardGradedSectionsInv_of,
        pushforwardGradedSectionsHom_of, AddEquiv.apply_symm_apply])
    (DirectSum.ringHom_ext fun n a ↦ by
      rw [RingHom.comp_apply, RingHom.id_apply, pushforwardGradedSectionsHom_of,
        pushforwardGradedSectionsInv_of, AddEquiv.symm_apply_apply])

/-- `pushforwardGradedSectionsRingEquiv` as a graded ring homomorphism. -/
private def pushforwardGradedSectionsGradedHom (U : X.Opens) :
    B.gradedSectionsGrading U →+*ᵍ A.gradedSectionsGrading (f ⁻¹ᵁ U) where
  __ := (pushforwardGradedSectionsRingEquiv f A B d U).toRingHom
  map_mem {n x} hx := by
    obtain ⟨a, rfl⟩ := DirectSum.mem_summand.mp hx
    exact DirectSum.mem_summand.mpr ⟨pushforwardSectionsAddEquiv f A B d U n a,
      (pushforwardGradedSectionsHom_of f A B d U n a).symm⟩

/-- The inverse of `pushforwardGradedSectionsGradedHom`. -/
private def pushforwardGradedSectionsGradedHomInv (U : X.Opens) :
    A.gradedSectionsGrading (f ⁻¹ᵁ U) →+*ᵍ B.gradedSectionsGrading U where
  __ := (pushforwardGradedSectionsRingEquiv f A B d U).symm.toRingHom
  map_mem {n x} hx := by
    obtain ⟨a, rfl⟩ := DirectSum.mem_summand.mp hx
    exact DirectSum.mem_summand.mpr ⟨(pushforwardSectionsAddEquiv f A B d U n).symm a,
      (pushforwardGradedSectionsInv_of f A B d U n a).symm⟩

private lemma pushforwardGradedSectionsRingEquiv_algebraMap (U : X.Opens) (r : Γ(X, U)) :
    pushforwardGradedSectionsRingEquiv f A B d U
        (algebraMap Γ(X, U) (⨁ n, Γ(B.X n, U)) r) =
      algebraMap Γ(Y, f ⁻¹ᵁ U) (⨁ n, Γ(A.X n, f ⁻¹ᵁ U)) ((f.app U).hom r) := by
  rw [DirectSum.algebraMap_apply, DirectSum.algebraMap_apply]
  exact (pushforwardGradedSectionsHom_of f A B d U 0 _).trans
    (congrArg (DirectSum.of (fun m ↦ Γ(A.X m, f ⁻¹ᵁ U)) 0)
      (pushforwardSections_gOne f A B d U r))

private lemma pushforwardGradedSectionsGradedHomInv_naturality {V U : X.Opens} (i : V ⟶ U) :
    (B.restrictGradedSectionsGradedHom i).comp
        (pushforwardGradedSectionsGradedHomInv f A B d U) =
      (pushforwardGradedSectionsGradedHomInv f A B d V).comp
        (A.restrictGradedSectionsGradedHom ((Opens.map f.base).map i)) := by
  have hring :
      (B.restrictGradedSections i).comp (pushforwardGradedSectionsInv f A B d U) =
        (pushforwardGradedSectionsInv f A B d V).comp
          (A.restrictGradedSections ((Opens.map f.base).map i)) := by
    apply DirectSum.ringHom_ext
    intro n a
    rw [RingHom.comp_apply, RingHom.comp_apply, pushforwardGradedSectionsInv_of,
      CommMon.restrictGradedSections_of, CommMon.restrictGradedSections_of,
      pushforwardGradedSectionsInv_of]
    congr 1
    apply (pushforwardSectionsAddEquiv f A B d V n).injective
    rw [AddEquiv.apply_symm_apply]
    have hnat := PresheafOfModules.naturality_apply (eqToHom (d.hX n)).val i.op
      ((pushforwardSectionsAddEquiv f A B d U n).symm a)
    exact hnat.trans (congrArg (((Scheme.Modules.pushforward f).obj (A.X n)).presheaf.map i.op)
      ((pushforwardSectionsAddEquiv f A B d U n).apply_symm_apply a))
  refine GradedRingHom.ext fun x ↦ ?_
  change (B.restrictGradedSectionsGradedHom i) (pushforwardGradedSectionsInv f A B d U x) =
    pushforwardGradedSectionsInv f A B d V
      ((A.restrictGradedSectionsGradedHom ((Opens.map f.base).map i)) x)
  rw [CommMon.restrictGradedSectionsGradedHom_apply, CommMon.restrictGradedSectionsGradedHom_apply]
  exact DFunLike.congr_fun hring x

/-- Pushing forward a degree-one generated graded algebra along an affine morphism yields a
degree-one generated graded algebra. -/
private lemma isGeneratedInDegreeOne_of_pushforwardData [IsAffineHom f]
    (hgen : A.IsGeneratedInDegreeOne) : B.IsGeneratedInDegreeOne := by
  rw [CommMon.isGeneratedInDegreeOne_iff]
  intro U hU
  exact adjoin_grade_one_eq_top_of_ringEquiv (pushforwardGradedSectionsRingEquiv f A B d U)
    (fun r ↦ ⟨⟨(pushforwardGradedSectionsRingEquiv f A B d U).symm r.1,
      (pushforwardGradedSectionsGradedHomInv f A B d U).map_mem r.2⟩, rfl⟩)
    (fun _ hx ↦ (pushforwardGradedSectionsGradedHomInv f A B d U).map_mem hx)
    (CommMon.isGeneratedInDegreeOne_iff.mp hgen (f ⁻¹ᵁ U) (hU.preimage f))

private def pushforwardProjNatTrans [IsAffineHom f]
    [∀ n, (A.X n).IsQuasicoherent] [∀ n, (B.X n).IsQuasicoherent] :
    B.relativeProjGluingData.functor ⟶ preSiteFunctor f ⋙ A.relativeProjGluingData.functor where
  app U := Proj.map (pushforwardGradedSectionsGradedHomInv f A B d U.toOpens)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _
      (pushforwardGradedSectionsRingEquiv f A B d U.toOpens).symm.surjective)
  naturality _ _ i :=
    (Proj.map_comp _ _ _ _).symm.trans <|
      (Proj.map_congr (pushforwardGradedSectionsGradedHomInv_naturality f A B d
        ((Scheme.AffineZariskiSite.toOpensFunctor X).map i)) _ _).trans
      (Proj.map_comp _ _ _ _)

/-- Over an affine morphism `f : Y ⟶ X`, the canonical morphism `Proj_X(B) ⟶ Proj_Y(A)`
lying over `f`. -/
private def relativeProjPushforwardHom [IsAffineHom f]
    [∀ n, (A.X n).IsQuasicoherent] [∀ n, (B.X n).IsQuasicoherent] :
    B.relativeProj ⟶ A.relativeProj :=
  colimit.desc B.relativeProjGluingData.functor
    (Cocone.mk A.relativeProj
      (pushforwardProjNatTrans f A B d ≫
        Functor.whiskerLeft (preSiteFunctor f)
          (colimit.cocone A.relativeProjGluingData.functor).ι))

omit f A B d in
/-- Abstract compatibility of `Proj.map` and `Proj.toSpecCoeff` with a base ring homomorphism. -/
private lemma projMap_toSpecCoeff_comp_specMap {R S : Type u} [CommRing R] [CommRing S]
    {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra S B]
    (𝒜 : ℕ → Submodule R A) (ℬ : ℕ → Submodule S B)
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    (φ : GradedRingHom 𝒜 ℬ) (g : S →+* R)
    (hφ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ)
    (hcomm : ∀ s : S, φ (algebraMap R A (g s)) = algebraMap S B s) :
    Proj.map φ hφ ≫ Proj.toSpecCoeff 𝒜 ≫ Spec.map (CommRingCat.ofHom g) =
      Proj.toSpecCoeff ℬ := by
  rw [Proj.toSpecCoeff_def, Proj.toSpecCoeff_def, Category.assoc, ← Spec.map_comp,
    Proj.map_toSpecZero_assoc, ← Spec.map_comp]
  congr 1
  congr 1
  ext s
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
  rw [GradedRingHom.gradedZeroRingHom_apply_coe, SetLike.GradeZero.coe_algebraMap,
    SetLike.GradeZero.coe_algebraMap]
  exact hcomm s

/-- `relativeProjPushforwardHom f A B d` commutes with the structure morphisms to `X`. -/
private lemma relativeProjPushforwardHom_toBase [IsAffineHom f]
    [∀ n, (A.X n).IsQuasicoherent] [∀ n, (B.X n).IsQuasicoherent] :
    relativeProjPushforwardHom f A B d ≫ A.relativeProjToBase ≫ f = B.relativeProjToBase := by
  refine colimit.hom_ext fun U ↦ ?_
  let U' : X.AffineZariskiSite := U
  let preSite : Y.AffineZariskiSite := ⟨f ⁻¹ᵁ U'.toOpens, U'.2.preimage f⟩
  have h1 : B.relativeProjCover.f U' ≫ relativeProjPushforwardHom f A B d =
      (pushforwardProjNatTrans f A B d).app U' ≫ A.relativeProjCover.f preSite :=
    colimit.ι_desc _ U'
  have h2 : B.relativeProjCover.f U' ≫ relativeProjPushforwardHom f A B d ≫
        A.relativeProjToBase ≫ f =
      (pushforwardProjNatTrans f A B d).app U' ≫
        Proj.toSpecCoeff (A.gradedSectionsGrading (f ⁻¹ᵁ U'.toOpens)) ≫
        preSite.2.fromSpec ≫ f :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ A.relativeProjToBase ≫ f) h1).trans
        ((Category.assoc _ _ _).trans
          (congrArg (((pushforwardProjNatTrans f A B d).app U') ≫ ·)
            (A.relativeProjCover_f_relativeProjToBase_assoc preSite f))))
  have h3 : B.relativeProjCover.f U' ≫ B.relativeProjToBase =
      Proj.toSpecCoeff (B.gradedSectionsGrading U'.toOpens) ≫ U'.2.fromSpec :=
    B.relativeProjCover_f_relativeProjToBase U'
  have hRHS : Proj.map (pushforwardGradedSectionsGradedHomInv f A B d U'.toOpens)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _
          (pushforwardGradedSectionsRingEquiv f A B d U'.toOpens).symm.surjective) ≫
        Proj.toSpecCoeff (A.gradedSectionsGrading (f ⁻¹ᵁ U'.toOpens)) ≫
        preSite.2.fromSpec ≫ f =
      Proj.toSpecCoeff (B.gradedSectionsGrading U'.toOpens) ≫ U'.2.fromSpec := by
    have hSpec : preSite.2.fromSpec ≫ f = Spec.map (f.app U'.toOpens) ≫ U'.2.fromSpec := by
      have h := IsAffineOpen.SpecMap_appLE_fromSpec f U'.2 preSite.2 le_rfl
      simpa [Scheme.Hom.app_eq_appLE] using h.symm
    rw [hSpec, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [Category.assoc]
    exact projMap_toSpecCoeff_comp_specMap
      (A.gradedSectionsGrading (f ⁻¹ᵁ U'.toOpens))
      (B.gradedSectionsGrading U'.toOpens)
      (pushforwardGradedSectionsGradedHomInv f A B d U'.toOpens)
      (f.app U'.toOpens).hom
      (HomogeneousIdeal.irrelevant_le_map_of_surjective _
        (pushforwardGradedSectionsRingEquiv f A B d U'.toOpens).symm.surjective)
      fun r ↦ by
        change (pushforwardGradedSectionsRingEquiv f A B d U'.toOpens).symm
            (algebraMap Γ(Y, f ⁻¹ᵁ U'.toOpens) _ ((f.app U'.toOpens).hom r)) =
          algebraMap Γ(X, U'.toOpens) _ r
        rw [← pushforwardGradedSectionsRingEquiv_algebraMap f A B d U'.toOpens r,
          RingEquiv.symm_apply_apply]
  exact h2.trans (hRHS.trans h3.symm)

/-- Over an affine morphism `f : Y ⟶ X`, `relativeProjPushforwardHom` is an isomorphism. -/
private lemma isIso_relativeProjPushforwardHom [IsAffineHom f]
    [∀ n, (A.X n).IsQuasicoherent] [∀ n, (B.X n).IsQuasicoherent] :
    IsIso (relativeProjPushforwardHom f A B d) := by
  let φ := relativeProjPushforwardHom f A B d
  have hbase : φ ≫ A.relativeProjToBase ≫ f = B.relativeProjToBase :=
    relativeProjPushforwardHom_toBase f A B d
  have hsup : ⨆ U : X.AffineZariskiSite, (A.relativeProjToBase ≫ f) ⁻¹ᵁ U.toOpens = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, eq_top_iff]
    intro y _
    obtain ⟨U, hU, hyU, -⟩ :=
      exists_isAffineOpen_mem_and_subset (Opens.mem_top ((A.relativeProjToBase ≫ f) y))
    exact Opens.mem_iSup.mpr ⟨⟨U, hU⟩, hyU⟩
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := .isomorphisms Scheme)
    (fun U : X.AffineZariskiSite ↦ (A.relativeProjToBase ≫ f) ⁻¹ᵁ U.toOpens) hsup fun U ↦ ?_
  let preSite : Y.AffineZariskiSite := ⟨f ⁻¹ᵁ U.toOpens, U.2.preimage f⟩
  let chartIso :
      B.relativeProjCover.X U ≅ A.relativeProjCover.X preSite :=
    Proj.mapIso (pushforwardGradedSectionsGradedHomInv f A B d U.toOpens)
      (pushforwardGradedSectionsGradedHom f A B d U.toOpens)
      (pushforwardGradedSectionsRingEquiv f A B d U.toOpens).symm_apply_apply
      (pushforwardGradedSectionsRingEquiv f A B d U.toOpens).apply_symm_apply
  have hchart : B.relativeProjCover.f U ≫ φ = chartIso.hom ≫ A.relativeProjCover.f preSite :=
    (colimit.ι_desc _ U).trans
      (congrArg (· ≫ A.relativeProjCover.f preSite) (Proj.mapIso_hom _ _ _ _).symm)
  have hopenA : (A.relativeProjToBase ≫ f) ⁻¹ᵁ U.toOpens =
      (A.relativeProjCover.f preSite).opensRange := by
    rw [Scheme.Hom.comp_preimage, A.relativeProjToBase_preimage preSite]
  have hopenB : φ ⁻¹ᵁ ((A.relativeProjToBase ≫ f) ⁻¹ᵁ U.toOpens) =
      (B.relativeProjCover.f U).opensRange := by
    rw [← Scheme.Hom.comp_preimage, hbase, B.relativeProjToBase_preimage U]
  have hrangeB : Set.range (B.relativeProjCover.f U) =
      Set.range (φ ⁻¹ᵁ ((A.relativeProjToBase ≫ f) ⁻¹ᵁ U.toOpens)).ι := by
    rw [Scheme.Opens.range_ι]
    exact congrArg SetLike.coe hopenB.symm
  have hrangeA : Set.range (A.relativeProjCover.f preSite) =
      Set.range ((A.relativeProjToBase ≫ f) ⁻¹ᵁ U.toOpens).ι := by
    rw [Scheme.Opens.range_ι]
    exact congrArg SetLike.coe hopenA.symm
  have _ : IsOpenImmersion (B.relativeProjCover.f U) := B.isOpenImmersion_relativeProjCover_f U
  have _ : IsOpenImmersion (A.relativeProjCover.f preSite) :=
    A.isOpenImmersion_relativeProjCover_f preSite
  let eB := IsOpenImmersion.isoOfRangeEq (B.relativeProjCover.f U)
    (φ ⁻¹ᵁ ((A.relativeProjToBase ≫ f) ⁻¹ᵁ U.toOpens)).ι hrangeB
  let eA := IsOpenImmersion.isoOfRangeEq (A.relativeProjCover.f preSite)
    ((A.relativeProjToBase ≫ f) ⁻¹ᵁ U.toOpens).ι hrangeA
  have hconj : eB.hom ≫ (φ ∣_ ((A.relativeProjToBase ≫ f) ⁻¹ᵁ U.toOpens)) =
      chartIso.hom ≫ eA.hom := by
    refine (cancel_mono ((A.relativeProjToBase ≫ f) ⁻¹ᵁ U.toOpens).ι).mp ?_
    rw [Category.assoc, morphismRestrict_ι, Category.assoc]
    have heB : eB.hom ≫ (φ ⁻¹ᵁ ((A.relativeProjToBase ≫ f) ⁻¹ᵁ U.toOpens)).ι =
        B.relativeProjCover.f U :=
      IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrangeB
    have heA : eA.hom ≫ ((A.relativeProjToBase ≫ f) ⁻¹ᵁ U.toOpens).ι =
        A.relativeProjCover.f preSite :=
      IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrangeA
    rw [← Category.assoc, heB, heA]
    exact hchart
  have : IsIso (eB.hom ≫ (φ ∣_ ((A.relativeProjToBase ≫ f) ⁻¹ᵁ U.toOpens))) := by
    rw [hconj]; infer_instance
  exact IsIso.of_isIso_comp_left eB.hom (φ ∣_ ((A.relativeProjToBase ≫ f) ⁻¹ᵁ U.toOpens))

end AbstractPushforward

/-- **Projectivity of a degree-one generated relative `Proj` over a finite morphism**:
if `f : Y ⟶ X` is finite into a locally Noetherian scheme `X`, and `A` is a quasi-coherent
`ℕ`-graded `𝒪_Y`-algebra generated in degree one with `A_1` of finite type, then
`A.relativeProjToBase ≫ f` is projective. -/
public theorem isProjective_relativeProjToBase_comp_of_isFinite [IsLocallyNoetherian X] [IsFinite f]
    [∀ n, (A.X n).IsQuasicoherent] [(A.X 1).IsFiniteType] (hgen : A.IsGeneratedInDegreeOne) :
    IsProjective (A.relativeProjToBase ≫ f) := by
  obtain ⟨B, _, ⟨d⟩⟩ :
      ∃ B : CommMon (GradedObject ℕ X.Modules),
        (∀ n, (B.X n).IsQuasicoherent) ∧ Nonempty (PushforwardData f A B) :=
    ⟨(pushforwardGradedQcoh f A).obj,
      (TauCeti.AlgebraicGeometry.isGradedQuasicoherentAlgebra_iff _).mp
        (pushforwardGradedQcoh f A).property,
      ⟨pushforwardGradedQcoh_data f A⟩⟩
  have hFP : ((Scheme.Modules.pushforward f).obj (A.X 1)).IsFinitePresentation :=
    Scheme.Modules.isFinitePresentation_pushforward_of_isFinite f (A.X 1)
  have _ : (B.X 1).IsFinitePresentation := (d.hX 1).symm ▸ hFP
  have _ : (B.X 1).IsFiniteType := SheafOfModules.instIsFiniteTypeOfIsFinitePresentation (B.X 1)
  have hBgen : B.IsGeneratedInDegreeOne := isGeneratedInDegreeOne_of_pushforwardData f A B d hgen
  have hBproj : IsProjective B.relativeProjToBase :=
    isProjective_relativeProjToBase_of_isGeneratedInDegreeOne B hBgen
  have _ : IsIso (relativeProjPushforwardHom f A B d) :=
    isIso_relativeProjPushforwardHom f A B d
  rw [← relativeProjPushforwardHom_toBase f A B d] at hBproj
  exact (MorphismProperty.cancel_left_of_respectsIso @IsProjective
    (relativeProjPushforwardHom f A B d) (A.relativeProjToBase ≫ f)).mp hBproj

/-- **Projectivity of a blowup composed with a finite morphism**: if `f : Y ⟶ X` is finite into a
locally Noetherian scheme `X` and `I` is any quasi-coherent ideal sheaf on `Y`, then
`I.blowupToBase ≫ f` is projective. -/
public theorem isProjective_blowupToBase_comp_of_isFinite [IsLocallyNoetherian X] [IsFinite f]
    (I : Y.IdealSheafData) : IsProjective (I.blowupToBase ≫ f) := by
  have _ : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  have hsheaf : I.sheaf.IsFiniteType :=
    I.isFiniteType_sheaf_iff.mpr fun U ↦
      have := IsLocallyNoetherian.component_noetherian U
      IsNoetherian.noetherian _
  have hX1 : I.reesAlgebra.obj.X 1 = I.sheaf :=
    (congrFun I.reesAlgebra_obj_X 1).trans (congrArg Scheme.IdealSheafData.sheaf (pow_one I))
  have _ : (I.reesAlgebra.obj.X 1).IsFiniteType := hX1 ▸ hsheaf
  exact isProjective_relativeProjToBase_comp_of_isFinite f I.reesAlgebra.obj
    I.isGeneratedInDegreeOne_reesAlgebra

/-- Every finite morphism into a locally Noetherian scheme is projective. -/
public theorem isProjective_of_isFinite [IsLocallyNoetherian X] [IsFinite f] : IsProjective f := by
  have h := isProjective_blowupToBase_comp_of_isFinite f (⊤ : Y.IdealSheafData)
  exact (MorphismProperty.cancel_left_of_respectsIso @IsProjective
    (⊤ : Y.IdealSheafData).blowupToBase f).mp h

end PushforwardGradedAlgebra

end

end AlgebraicGeometry
