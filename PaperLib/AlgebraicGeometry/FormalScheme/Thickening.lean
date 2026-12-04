/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Deformation.FormalTower
public import PaperLib.AlgebraicGeometry.FormalScheme.Affine
public import TauCeti.RingTheory.AdicRing.CompletedTensorProduct
public import TauCeti.RingTheory.Huber.Padic.Basic

/-!
# Infinitesimal Thickenings, Colimit Presentations, and Completed Tensor Products

Colimit presentations of formal spectra `Spf A` from their adic towers of ordinary affine scheme
thickenings `Spec (A ⧸ I ^ (n + 1))`, the colimit bridge from scheme-theoretic formal completions
`V(J ^ (n + 1)) ⊆ Spec R` along finitely generated ideals `J` to `Spf R̂`, and the universal lift
and projection calculus of completed tensor products `Spf (B ⊗̂_A C)`, proved unconditionally
under standard Lean axioms:

1. **Adic thickening towers and colimit presentation of `Spf A` in `LocallyRingedSpace`**
   (`PaperLib.FormalScheme.Spf`): diagram `thickeningLRSFunctor I : ℕ ⥤ LocallyRingedSpace`,
   natural isomorphism `thickeningLRSFunctorIso` with
   `(AdicThickeningSystem.spf I).toFunctor ⋙ Scheme.forgetToLocallyRingedSpace`, canonical cocone
   `thickeningCocone`, joint epimorphicity `hom_ext_of_fromSpecQuotient`, universal descent
   `thickeningDesc`, colimit witness `isColimitThickeningCocone`, colimit isomorphism
   `thickeningColimitIso`, contravariant naturality, and `p`-adic separation witnesses.
2. **Formal completion bridge to `Spf R̂`** (`PaperLib.AlgebraicGeometry.AdicThickeningSystem`,
   `PaperLib.AlgebraicGeometry.AdicRing`, `PaperLib.AlgebraicGeometry.Scheme.formalCompletion`):
   functorial system maps `toFunctorMap` and `toFunctorMapIso`, ringed-space realization
   `AdicRing.toLocallyRingedSpace`, and the colimit cocone `spfCompletionCocone`,
   `isColimitSpfCompletionCocone`, and `spfCompletionColimitIso` exhibiting `Spf R̂` as the colimit
   in `LocallyRingedSpace` of `(Spec R).formalCompletion V(J)`.
3. **Completed tensor product projections and affine formal pullbacks**
   (`PaperLib.FormalScheme.Spf`, `PaperLib.FormalScheme`): projection morphisms
   `completedTensorFst` and `completedTensorSnd`, base commutation `completedTensorFst_comp_map`,
   universal continuous ring homomorphism `completedTensorLiftRingHom`, formal-spectrum lifts
   `completedTensorLift` and `completedTensorLiftOfHom`, uniqueness `eq_completedTensorLiftOfHom`
   and `existsUnique_completedTensor` for arbitrary `LocallyRingedSpace` morphisms out of `Spf D`,
   and the categorical pullback square `isPullback_completedTensor_affineFormalScheme` in
   `AffineFormalScheme`.

## Main definitions

* `PaperLib.FormalScheme.Spf.thickeningLRSFunctor`,
  `PaperLib.FormalScheme.Spf.thickeningLRSFunctorIso`,
  `PaperLib.FormalScheme.Spf.thickeningCocone`,
  `PaperLib.FormalScheme.Spf.thickeningDesc`,
  `PaperLib.FormalScheme.Spf.isColimitThickeningCocone`,
  `PaperLib.FormalScheme.Spf.thickeningColimitIso`:
  inductive thickening diagram, canonical cocone, and colimit presentation of `Spf A`.
* `PaperLib.AlgebraicGeometry.AdicThickeningSystem.toFunctorMap`,
  `PaperLib.AlgebraicGeometry.AdicThickeningSystem.toFunctorMapIso`,
  `PaperLib.AlgebraicGeometry.AdicRing.toLocallyRingedSpace`,
  `PaperLib.AlgebraicGeometry.AdicRing.fromSpecQuotientPow`,
  `PaperLib.AlgebraicGeometry.AdicRing.thickeningCocone`,
  `PaperLib.AlgebraicGeometry.AdicRing.isColimitThickeningCocone`,
  `PaperLib.AlgebraicGeometry.AdicRing.thickeningColimitIso`:
  functorial thickening-system bridge and ringed-space colimit for bundled `AdicRing`s.
* `PaperLib.AlgebraicGeometry.Scheme.formalCompletion.spfCompletionDiagramIso`,
  `PaperLib.AlgebraicGeometry.Scheme.formalCompletion.spfCompletionCocone`,
  `PaperLib.AlgebraicGeometry.Scheme.formalCompletion.isColimitSpfCompletionCocone`,
  `PaperLib.AlgebraicGeometry.Scheme.formalCompletion.spfCompletionColimitIso`:
  colimit bridge from `(Spec R).formalCompletion V(J)` to `Spf (AdicCompletion J R)`.
* `PaperLib.FormalScheme.Spf.completedTensorFst`,
  `PaperLib.FormalScheme.Spf.completedTensorSnd`,
  `PaperLib.FormalScheme.Spf.completedTensorLiftRingHom`,
  `PaperLib.FormalScheme.Spf.completedTensorLift`,
  `PaperLib.FormalScheme.Spf.completedTensorLiftOfHom`:
  completed tensor product projections and universal lifts for formal spectra.

## Main results

* `PaperLib.FormalScheme.Spf.hom_ext_of_fromSpecQuotient`,
  `PaperLib.FormalScheme.Spf.hom_eq_iff_forall_fromSpecQuotient_comp_eq`,
  `PaperLib.FormalScheme.Spf.fromSpecQuotient_thickeningDesc`,
  `PaperLib.FormalScheme.Spf.fromSpecQuotient_thickeningColimitIso_inv`,
  `PaperLib.FormalScheme.Spf.thickeningCocone_comp_map`:
  joint epimorphicity, descent laws, and contravariant naturality of the thickening cocone.
* `PaperLib.FormalScheme.Spf.instIsAdicRingPadicInt`,
  `PaperLib.FormalScheme.Spf.instIsIsoThickeningCoconeBotApp`,
  `PaperLib.FormalScheme.Spf.not_isIso_fromSpecQuotient_padicInt`:
  discrete and `p`-adic separation checks.
* `PaperLib.FormalScheme.Spf.completedTensorFst_comp_map`,
  `PaperLib.FormalScheme.Spf.continuous_completedTensorLiftRingHom`,
  `PaperLib.FormalScheme.Spf.completedTensorLift_fst`,
  `PaperLib.FormalScheme.Spf.completedTensorLift_snd`,
  `PaperLib.FormalScheme.Spf.eq_completedTensorLift_of_map`,
  `PaperLib.FormalScheme.Spf.existsUnique_completedTensor_ringHom`,
  `PaperLib.FormalScheme.Spf.inducedRingHom_comp_algebraMap_eq`,
  `PaperLib.FormalScheme.Spf.completedTensorLiftOfHom_fst`,
  `PaperLib.FormalScheme.Spf.completedTensorLiftOfHom_snd`,
  `PaperLib.FormalScheme.Spf.eq_completedTensorLiftOfHom`,
  `PaperLib.FormalScheme.Spf.existsUnique_completedTensor`,
  `PaperLib.FormalScheme.isPullback_completedTensor_affineFormalScheme`:
  universal property of `Spf (B ⊗̂_A C)` and pullback square in `AffineFormalScheme`.

## References

* A. Grothendieck, *Éléments de géométrie algébrique : I. Le langage des schémas*,
  Publ. Math. IHÉS **4** (1960), 5–228, `doi:10.1007/bf02684778`.
* A. Grothendieck, *Éléments de géométrie algébrique : III. Étude cohomologique des faisceaux
  cohérents, Seconde partie*, Publ. Math. IHÉS **17** (1961), 5–91, `doi:10.1007/bf02684890`.
* S. Bosch, *Lectures on Formal and Rigid Geometry*, Springer, Cham, 2014,
  `doi:10.1007/978-3-319-04417-0`.
* K. Fujiwara and F. Kato, *Foundations of Rigid Geometry I*, European Mathematical Society,
  Zürich, 2018, `doi:10.4171/135`.
* B. Fantechi et al., *Fundamental Algebraic Geometry*, Mathematical Surveys and Monographs
  **123**, AMS, Providence, RI, 2006, `doi:10.1090/surv/123`.
* N. P. Strickland, *Formal schemes and formal groups*, Contemporary Mathematics **239** (1999),
  263–352, `doi:10.1090/conm/239/03608`.

## Tags

formal scheme, thickening, colimit, formal completion, completed tensor product, pullback
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry TauCeti TauCeti.FormalScheme
  TauCeti.AdicRing

universe u

namespace PaperLib

/-! ### Adic thickening tower functor and colimit presentation of `Spf A` -/

namespace FormalScheme.Spf

open TauCeti.FormalScheme.Spf

section ThickeningFunctor
variable {A : Type u} [CommRing A]

/-- Inductive tower functor `ℕ ⥤ LocallyRingedSpace.{u}` sending `n` to the ordinary affine
spectrum `Spec (A ⧸ I ^ (n + 1))` and `f : m ⟶ n` to the closed immersion induced by the quotient
factorization `A ⧸ I ^ (n + 1) →+* A ⧸ I ^ (m + 1)`. -/
@[expose] noncomputable def thickeningLRSFunctor (I : Ideal A) : ℕ ⥤ LocallyRingedSpace.{u} where
  obj n := Spec.locallyRingedSpaceObj (CommRingCat.of (A ⧸ I ^ (n + 1)))
  map f := Spec.locallyRingedSpaceMap (CommRingCat.ofHom
    (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_le_succ (leOfHom f)))))
  map_id n := by
    have hid : CommRingCat.ofHom (Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := I)
        (Nat.succ_le_succ (leOfHom (𝟙 n))))) = 𝟙 (CommRingCat.of (A ⧸ I ^ (n + 1))) :=
      CommRingCat.hom_ext (RingHom.ext (Quot.ind fun _ ↦ rfl))
    rw [hid]; exact Spec.toLocallyRingedSpace.map_id _
  map_comp f g := by
    have hcomp : CommRingCat.ofHom (Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := I)
        (Nat.succ_le_succ (leOfHom (f ≫ g))))) =
        CommRingCat.ofHom (Ideal.Quotient.factor (Ideal.pow_le_pow_right
          (Nat.succ_le_succ (leOfHom g)))) ≫
        CommRingCat.ofHom (Ideal.Quotient.factor (Ideal.pow_le_pow_right
          (Nat.succ_le_succ (leOfHom f)))) :=
      CommRingCat.hom_ext (RingHom.ext (Quot.ind fun _ ↦ rfl))
    rw [hcomp]; exact Spec.toLocallyRingedSpace.map_comp _ _

/-- Explicit structural unfolding of `thickeningLRSFunctor`. -/
theorem thickeningLRSFunctor_def (I : Ideal A) : thickeningLRSFunctor I =
    { obj := fun n ↦ Spec.locallyRingedSpaceObj (CommRingCat.of (A ⧸ I ^ (n + 1)))
      map := fun f ↦ Spec.locallyRingedSpaceMap (CommRingCat.ofHom
        (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_le_succ (leOfHom f)))))
      map_id := (thickeningLRSFunctor I).map_id
      map_comp := (thickeningLRSFunctor I).map_comp } := rfl

/-- On objects, `thickeningLRSFunctor I` sends `n : ℕ` to `Spec (A ⧸ I ^ (n + 1))` viewed in
`LocallyRingedSpace`. -/
@[simp, grind =] theorem thickeningLRSFunctor_obj (I : Ideal A) (n : ℕ) :
    (thickeningLRSFunctor I).obj n =
      Spec.locallyRingedSpaceObj (CommRingCat.of (A ⧸ I ^ (n + 1))) := rfl

/-- On morphisms, `thickeningLRSFunctor I` sends `f : m ⟶ n` to the locally-ringed-space morphism
induced by the quotient factorization `A ⧸ I ^ (n + 1) →+* A ⧸ I ^ (m + 1)`. -/
@[simp, grind =] theorem thickeningLRSFunctor_map (I : Ideal A) {m n : ℕ} (f : m ⟶ n) :
    (thickeningLRSFunctor I).map f = Spec.locallyRingedSpaceMap (CommRingCat.ofHom
      (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_le_succ (leOfHom f))))) := rfl

/-- Canonical natural isomorphism identifying `thickeningLRSFunctor I` with the underlying
locally-ringed-space tower `(AdicThickeningSystem.spf I).toFunctor ⋙ forgetToLocallyRingedSpace`. -/
@[expose] noncomputable def thickeningLRSFunctorIso (I : Ideal A) :
    thickeningLRSFunctor I ≅
      (TauCeti.AlgebraicGeometry.AdicThickeningSystem.spf I).toFunctor ⋙
        Scheme.forgetToLocallyRingedSpace where
  hom :=
    { app n := 𝟙 (Spec.locallyRingedSpaceObj (CommRingCat.of (A ⧸ I ^ (n + 1))))
      naturality _ _ f := (Category.comp_id _).trans <| (Category.id_comp _).symm.trans <|
        congrArg _ (by
          change _ = Scheme.forgetToLocallyRingedSpace.map
            ((TauCeti.AlgebraicGeometry.AdicThickeningSystem.spf I).toFunctor.map f)
          rw [TauCeti.AlgebraicGeometry.AdicThickeningSystem.toFunctor_map,
            TauCeti.AlgebraicGeometry.AdicThickeningSystem.spf_transition]; rfl) }
  inv :=
    { app n := 𝟙 (Spec.locallyRingedSpaceObj (CommRingCat.of (A ⧸ I ^ (n + 1))))
      naturality _ _ f := (Category.comp_id _).trans <| (Category.id_comp _).symm.trans <|
        congrArg _ (by
          change Scheme.forgetToLocallyRingedSpace.map
            ((TauCeti.AlgebraicGeometry.AdicThickeningSystem.spf I).toFunctor.map f) = _
          rw [TauCeti.AlgebraicGeometry.AdicThickeningSystem.toFunctor_map,
            TauCeti.AlgebraicGeometry.AdicThickeningSystem.spf_transition]; rfl) }

/-- Explicit structural description of `thickeningLRSFunctorIso`. -/
theorem thickeningLRSFunctorIso_def (I : Ideal A) :
    (thickeningLRSFunctorIso I).hom =
      { app := fun n ↦ 𝟙 (Spec.locallyRingedSpaceObj (CommRingCat.of (A ⧸ I ^ (n + 1))))
        naturality := (thickeningLRSFunctorIso I).hom.naturality } := rfl

/-- At level `n`, the forward component of `thickeningLRSFunctorIso I` is the identity on
`Spec (A ⧸ I ^ (n + 1))`. -/
@[simp, grind =] theorem thickeningLRSFunctorIso_hom_app (I : Ideal A) (n : ℕ) :
    (thickeningLRSFunctorIso I).hom.app n =
      𝟙 (Spec.locallyRingedSpaceObj (CommRingCat.of (A ⧸ I ^ (n + 1)))) := rfl

/-- At level `n`, the inverse component of `thickeningLRSFunctorIso I` is the identity on
`Spec (A ⧸ I ^ (n + 1))`. -/
@[simp, grind =] theorem thickeningLRSFunctorIso_inv_app (I : Ideal A) (n : ℕ) :
    (thickeningLRSFunctorIso I).inv.app n =
      𝟙 (Spec.locallyRingedSpaceObj (CommRingCat.of (A ⧸ I ^ (n + 1)))) := rfl

end ThickeningFunctor

section QuotientAux
variable {A : Type u} [CommRing A] [TopologicalSpace A]

private theorem specQuotientMap_c_app_aux {J K : Ideal A} (hJ : IsAdic J) (hK : IsAdic K)
    (hJK : J ≤ K) (U : Opens (carrier A))
    (i : (Opens.map (quotientInclusion hK)).obj U ⟶
      (Opens.map (Spec.topMap (CommRingCat.ofHom (Ideal.Quotient.factor hJK)))).obj
        ((Opens.map (quotientInclusion hJ)).obj U)) :
    (Spec.locallyRingedSpaceMap (CommRingCat.ofHom (Ideal.Quotient.factor hJK))).c.app
        (op ((Opens.map (quotientInclusion hJ)).obj U)) ≫
      (Spec.locallyRingedSpaceObj (CommRingCat.of (A ⧸ K))).presheaf.map i.op =
        (quotientTransition hJ hK hJK).hom.app (op U) := by
  dsimp only [Spec.locallyRingedSpaceMap, Spec.sheafedSpaceMap]
  erw [Spec.locallyRingedSpaceObj_presheaf_map, quotientTransition_hom_app]
  exact CommRingCat.hom_ext (StructureSheaf.map_comp_comap (Ideal.Quotient.factor hJK)
    ((Opens.map (quotientInclusion hJ)).obj U) (fun _ ↦ id) i)

end QuotientAux

section SheafExtAux
variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

private theorem pushforward_hom_ext_general {I : Ideal A} (hI : IsAdic I)
    {Y : TopCat.{u}} (u : TopCat.of (carrier A) ⟶ Y) {F : TopCat.Sheaf CommRingCat Y}
    {f₁ f₂ : F ⟶ (TopCat.Sheaf.pushforward CommRingCat u).obj (structureSheaf hI)}
    (h : ∀ n : ℕ, f₁ ≫ (TopCat.Sheaf.pushforward CommRingCat u).map (quotientProjection hI n) =
      f₂ ≫ (TopCat.Sheaf.pushforward CommRingCat u).map (quotientProjection hI n)) : f₁ = f₂ :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat u).homEquiv _ _).symm.injective <|
    structureSheaf.hom_ext hI fun n ↦ by
      rw [← Adjunction.homEquiv_naturality_right_symm,
        ← Adjunction.homEquiv_naturality_right_symm, h n]

private noncomputable def thickeningDescBase {I : Ideal A} (hI : IsAdic I)
    (s : Cocone (thickeningLRSFunctor I)) : TopCat.of (carrier A) ⟶ s.pt.toTopCat :=
  TopCat.ofHom ⟨_, (homeomorphSpecQuotient (is_ideal_adic_pow hI Nat.one_pos)).continuous⟩ ≫
    (s.ι.app 0).base

private theorem quotientInclusion_thickeningDescBase {I : Ideal A} (hI : IsAdic I)
    (s : Cocone (thickeningLRSFunctor I)) (n : ℕ) :
    quotientInclusion (is_ideal_adic_pow hI n.succ_pos) ≫ thickeningDescBase hI s =
      (s.ι.app n).base := by
  have h1 : quotientInclusion (is_ideal_adic_pow hI Nat.one_pos) ≫ thickeningDescBase hI s =
      (s.ι.app 0).base := by
    apply ConcreteCategory.hom_ext; intro q0
    change (s.ι.app 0).base ((homeomorphSpecQuotient (is_ideal_adic_pow hI Nat.one_pos))
      (quotientInclusion (is_ideal_adic_pow hI Nat.one_pos) q0)) = (s.ι.app 0).base q0
    rw [quotientInclusion_apply, Homeomorph.apply_symm_apply]
  have h2 : Spec.topMap (CommRingCat.ofHom (Ideal.Quotient.factor
        (Ideal.pow_le_pow_right (I := I) (Nat.succ_le_succ (Nat.zero_le n))))) ≫
      quotientInclusion (is_ideal_adic_pow hI n.succ_pos) =
      quotientInclusion (is_ideal_adic_pow hI Nat.one_pos) := by
    apply ConcreteCategory.hom_ext; intro q0
    exact (quotientInclusion_apply _ _).trans <|
      (homeomorphSpecQuotient_symm_comap_factor (is_ideal_adic_pow hI n.succ_pos)
        (is_ideal_adic_pow hI Nat.one_pos)
        (Ideal.pow_le_pow_right (Nat.succ_le_succ (Nat.zero_le n))) q0).trans
        (quotientInclusion_apply _ _).symm
  have hw := congrArg (fun f ↦ f.toHom.base) (s.w (homOfLE (Nat.zero_le n)))
  rw [LocallyRingedSpace.comp_toHom] at hw
  have hbase_n := (Category.assoc _ _ (thickeningDescBase hI s)).symm.trans
    ((congrArg (· ≫ _) h2).trans (h1.trans hw.symm))
  have hsurj : Function.Surjective (Spec.topMap (CommRingCat.ofHom (Ideal.Quotient.factor
      (Ideal.pow_le_pow_right (I := I) (Nat.succ_le_succ (Nat.zero_le n)))))) := fun qn ↦ by
    let p := (homeomorphSpecQuotient (is_ideal_adic_pow hI n.succ_pos)).symm qn
    refine ⟨homeomorphSpecQuotient (is_ideal_adic_pow hI Nat.one_pos) p, ?_⟩
    apply (homeomorphSpecQuotient (is_ideal_adic_pow hI n.succ_pos)).symm.injective
    have h2q := ConcreteCategory.congr_hom h2
      (homeomorphSpecQuotient (is_ideal_adic_pow hI Nat.one_pos) p)
    erw [quotientInclusion_apply, quotientInclusion_apply, Homeomorph.symm_apply_apply] at h2q
    exact h2q
  have : Epi (Spec.topMap (CommRingCat.ofHom (Ideal.Quotient.factor
      (Ideal.pow_le_pow_right (I := I) (Nat.succ_le_succ (Nat.zero_le n)))))) :=
    ConcreteCategory.epi_of_surjective _ hsurj
  exact (cancel_epi (Spec.topMap (CommRingCat.ofHom (Ideal.Quotient.factor
    (Ideal.pow_le_pow_right (I := I) (Nat.succ_le_succ (Nat.zero_le n))))))).mp hbase_n

private theorem map_thickeningDescBase_eq {I : Ideal A} (hI : IsAdic I)
    (s : Cocone (thickeningLRSFunctor I)) (n : ℕ) (U : (Opens s.pt.toTopCat)ᵒᵖ) :
    (Opens.map ((s.ι.app n).base :
        (Spec.locallyRingedSpaceObj (CommRingCat.of (A ⧸ I ^ (n + 1)))).toTopCat ⟶
          s.pt.toTopCat)).op.obj U =
      (Opens.map (quotientInclusion (is_ideal_adic_pow hI n.succ_pos))).op.obj
        ((Opens.map (thickeningDescBase hI s)).op.obj U) := by
  rw [← quotientInclusion_thickeningDescBase hI s n]; rfl

private noncomputable def thickeningDescLevelSheaf {I : Ideal A} (hI : IsAdic I)
    (s : Cocone (thickeningLRSFunctor I)) (n : ℕ) :
    s.pt.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat (thickeningDescBase hI s)).obj
      (quotientSheaf (is_ideal_adic_pow hI n.succ_pos)) :=
  let sn : Spec.locallyRingedSpaceObj (CommRingCat.of (A ⧸ I ^ (n + 1))) ⟶ s.pt := s.ι.app n
  ObjectProperty.homMk
    { app U := sn.c.app U ≫
        (Spec.locallyRingedSpaceObj (CommRingCat.of (A ⧸ I ^ (n + 1)))).presheaf.map
          (eqToHom (map_thickeningDescBase_eq hI s n U))
      naturality U V i := by
        erw [← Category.assoc, sn.c.naturality i, Category.assoc,
          ← (Spec.locallyRingedSpaceObj (CommRingCat.of (A ⧸ I ^ (n + 1)))).presheaf.map_comp] }

private theorem thickeningDescLevelSheaf_comp_transition {I : Ideal A} (hI : IsAdic I)
    (s : Cocone (thickeningLRSFunctor I)) {m n : ℕ} (h : m ≤ n) :
    thickeningDescLevelSheaf hI s n ≫
        (TopCat.Sheaf.pushforward CommRingCat (thickeningDescBase hI s)).map
          (quotientTransition (is_ideal_adic_pow hI n.succ_pos)
            (is_ideal_adic_pow hI m.succ_pos)
            (Ideal.pow_le_pow_right (Nat.succ_le_succ h))) =
      thickeningDescLevelSheaf hI s m := by
  apply Sheaf.hom_ext; ext U : 2
  let sm : Spec.locallyRingedSpaceObj (CommRingCat.of (A ⧸ I ^ (m + 1))) ⟶ s.pt := s.ι.app m
  have hpow : I ^ (n + 1) ≤ I ^ (m + 1) := Ideal.pow_le_pow_right (Nat.succ_le_succ h)
  let fmn : Spec.locallyRingedSpaceObj (CommRingCat.of (A ⧸ I ^ (m + 1))) ⟶
      Spec.locallyRingedSpaceObj (CommRingCat.of (A ⧸ I ^ (n + 1))) :=
    Spec.locallyRingedSpaceMap (CommRingCat.ofHom (Ideal.Quotient.factor hpow))
  have hw := PresheafedSpace.congr_app
    (congrArg LocallyRingedSpace.Hom.toHom ((s.w (homOfLE h)).trans (Category.comp_id sm))) U
  rw [LocallyRingedSpace.comp_c_app] at hw
  have hspec := specQuotientMap_c_app_aux
    (is_ideal_adic_pow hI n.succ_pos) (is_ideal_adic_pow hI m.succ_pos) hpow
    ((Opens.map (thickeningDescBase hI s)).obj U.unop)
    (homOfLE (map_quotientInclusion_subset _ _ hpow _))
  erw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    TopCat.Sheaf.pushforward_map, TopCat.Presheaf.pushforward_map_app']
  dsimp only [thickeningDescLevelSheaf]
  erw [← hspec, Category.assoc]
  have hnat_spec := fmn.c.naturality (eqToHom (map_thickeningDescBase_eq hI s n U))
  erw [← Category.assoc ((Spec.locallyRingedSpaceObj _).presheaf.map _), hnat_spec,
    Category.assoc (fmn.c.app _),
    ← (Spec.locallyRingedSpaceObj (CommRingCat.of (A ⧸ I ^ (m + 1)))).presheaf.map_comp,
    ← Category.assoc, hw, Category.assoc,
    ← (Spec.locallyRingedSpaceObj (CommRingCat.of (A ⧸ I ^ (m + 1)))).presheaf.map_comp]
  exact congrArg (sm.c.app U ≫ (Spec.locallyRingedSpaceObj _).presheaf.map ·)
    (Quiver.Hom.unop_inj (ULift.ext (PLift.ext rfl)))

private theorem homEquiv_symm_thickeningDescLevelSheaf_comp {I : Ideal A} (hI : IsAdic I)
    (s : Cocone (thickeningLRSFunctor I)) {m n : ℕ} (h : m ≤ n) :
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat
        (thickeningDescBase hI s)).homEquiv _ _).symm (thickeningDescLevelSheaf hI s n) ≫
      quotientTransition (is_ideal_adic_pow hI n.succ_pos) (is_ideal_adic_pow hI m.succ_pos)
        (Ideal.pow_le_pow_right (Nat.succ_le_succ h)) =
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat
        (thickeningDescBase hI s)).homEquiv _ _).symm (thickeningDescLevelSheaf hI s m) := by
  rw [← Adjunction.homEquiv_naturality_right_symm, thickeningDescLevelSheaf_comp_transition hI s h]

private noncomputable def thickeningDescSheaf {I : Ideal A} (hI : IsAdic I)
    (s : Cocone (thickeningLRSFunctor I)) :
    s.pt.sheaf ⟶
      (TopCat.Sheaf.pushforward CommRingCat (thickeningDescBase hI s)).obj (structureSheaf hI) :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat
    (thickeningDescBase hI s)).homEquiv _ _) <| structureSheaf.lift hI
      (fun n ↦ ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat
        (thickeningDescBase hI s)).homEquiv _ _).symm (thickeningDescLevelSheaf hI s n))
      (homEquiv_symm_thickeningDescLevelSheaf_comp hI s)

private theorem thickeningDescSheaf_comp_quotientProjection {I : Ideal A} (hI : IsAdic I)
    (s : Cocone (thickeningLRSFunctor I)) (n : ℕ) :
    thickeningDescSheaf hI s ≫
        (TopCat.Sheaf.pushforward CommRingCat (thickeningDescBase hI s)).map
          (quotientProjection hI n) = thickeningDescLevelSheaf hI s n := by
  dsimp only [thickeningDescSheaf]
  rw [← Adjunction.homEquiv_naturality_right,
    structureSheaf.lift_quotientProjection hI _ _, Equiv.apply_symm_apply]

end SheafExtAux

section ColimitPresentation
variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]

/-- Canonical thickening cocone in `LocallyRingedSpace.{u}` with vertex `Spf A` and `n`-th leg
`fromSpecQuotient : Spec (A ⧸ I ^ (n + 1)) ⟶ Spf A` for an ideal of definition `I`. -/
@[expose] noncomputable def thickeningCocone {I : Ideal A} (hI : IsAdic I) :
    Cocone (thickeningLRSFunctor I) where
  pt := Spf A
  ι.app n := fromSpecQuotient (is_ideal_adic_pow hI n.succ_pos)
  ι.naturality {m n} f :=
    (fromSpecQuotient_naturality (is_ideal_adic_pow hI n.succ_pos)
      (is_ideal_adic_pow hI m.succ_pos)
      (Ideal.pow_le_pow_right (Nat.succ_le_succ (leOfHom f)))).trans (Category.comp_id _).symm

/-- Explicit structural unfolding of `thickeningCocone`. -/
theorem thickeningCocone_def {I : Ideal A} (hI : IsAdic I) : thickeningCocone hI =
    { pt := Spf A
      ι := { app := fun n ↦ fromSpecQuotient (is_ideal_adic_pow hI n.succ_pos)
             naturality := (thickeningCocone hI).ι.naturality } } := rfl

/-- The cocone point of `thickeningCocone hI` is `Spf A`. -/
@[simp, grind =] theorem thickeningCocone_pt {I : Ideal A} (hI : IsAdic I) :
    (thickeningCocone hI).pt = Spf A := rfl

/-- The `n`-th leg of `thickeningCocone hI` is `fromSpecQuotient` for `I ^ (n + 1)`. -/
@[simp, grind =] theorem thickeningCocone_iota_app {I : Ideal A} (hI : IsAdic I) (n : ℕ) :
    (thickeningCocone hI).ι.app n = fromSpecQuotient (is_ideal_adic_pow hI n.succ_pos) := rfl

private theorem presheaf_pushforward_hom_ext {I : Ideal A} (hI : IsAdic I)
    {Z : LocallyRingedSpace.{u}} (u : TopCat.of (carrier A) ⟶ Z.toTopCat)
    {c₁ c₂ : Z.presheaf ⟶ (TopCat.Presheaf.pushforward CommRingCat u).obj (Spf A).presheaf}
    (h : ∀ (n : ℕ) (U : (Opens Z.toTopCat)ᵒᵖ),
      c₁.app U ≫ (toQuotientSheaf (IsAdicRing.ideal_spec A).2.1
          (is_ideal_adic_pow hI n.succ_pos)).hom.app (op ((Opens.map u).obj U.unop)) =
        c₂.app U ≫ (toQuotientSheaf (IsAdicRing.ideal_spec A).2.1
          (is_ideal_adic_pow hI n.succ_pos)).hom.app (op ((Opens.map u).obj U.unop))) :
    c₁ = c₂ := by
  let hI₀ : IsAdic (IsAdicRing.ideal A) := (IsAdicRing.ideal_spec A).2.1
  let s₁ : Z.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat u).obj (structureSheaf hI₀) :=
    ObjectProperty.homMk c₁
  let s₂ : Z.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat u).obj (structureSheaf hI₀) :=
    ObjectProperty.homMk c₂
  have hs : s₁ = s₂ := by
    rw [← cancel_mono ((TopCat.Sheaf.pushforward CommRingCat u).map (structureSheafIso hI₀ hI).hom)]
    refine pushforward_hom_ext_general hI u fun n ↦ ?_
    rw [Category.assoc, Category.assoc, ← Functor.map_comp,
      structureSheafIso_hom_comp_quotientProjection]
    apply Sheaf.hom_ext; ext U : 2; exact h n U
  exact congrArg (fun f ↦ f.hom) hs

/-- Joint epimorphicity of the infinitesimal thickenings `Spec (A ⧸ I ^ (n + 1)) ⟶ Spf A`: two
morphisms `g₁, g₂ : Spf A ⟶ Z` in `LocallyRingedSpace` are equal as soon as they agree on every
thickening level `n : ℕ`. -/
theorem hom_ext_of_fromSpecQuotient {I : Ideal A} (hI : IsAdic I) {Z : LocallyRingedSpace.{u}}
    {g₁ g₂ : Spf A ⟶ Z}
    (h : ∀ n : ℕ, fromSpecQuotient (is_ideal_adic_pow hI n.succ_pos) ≫ g₁ =
      fromSpecQuotient (is_ideal_adic_pow hI n.succ_pos) ≫ g₂) : g₁ = g₂ := by
  have h0_adic : IsAdic (I ^ 1) := is_ideal_adic_pow hI Nat.one_pos
  have hbase0 : (fromSpecQuotient h0_adic).base ≫ g₁.base =
      (fromSpecQuotient h0_adic).base ≫ g₂.base := by
    rw [← LocallyRingedSpace.comp_base, h 0, LocallyRingedSpace.comp_base]
  have : IsIso (fromSpecQuotient h0_adic).base :=
    (TopCat.isIso_iff_isHomeomorph _).mpr (fromSpecQuotient_isHomeomorph h0_adic)
  have hbase : g₁.base = g₂.base := (cancel_epi (fromSpecQuotient h0_adic).base).mp hbase0
  apply LocallyRingedSpace.Hom.ext'
  obtain ⟨⟨b₁, c₁⟩, hf₁⟩ := g₁
  obtain ⟨⟨b₂, c₂⟩, hf₂⟩ := g₂
  dsimp only at hbase ⊢; subst hbase
  refine PresheafedSpace.hext _ _ rfl (heq_of_eq <| presheaf_pushforward_hom_ext hI b₁ fun n U ↦ ?_)
  have hn := congrArg LocallyRingedSpace.Hom.toHom (h n)
  rw [LocallyRingedSpace.comp_toHom, LocallyRingedSpace.comp_toHom, fromSpecQuotient_toHom] at hn
  have hnU := PresheafedSpace.congr_app hn U
  erw [eqToHom_refl, Category.comp_id] at hnU; exact hnU

/-- Iff formulation of joint epimorphicity of `fromSpecQuotient` over all powers `I ^ (n + 1)`. -/
theorem hom_eq_iff_forall_fromSpecQuotient_comp_eq {I : Ideal A} (hI : IsAdic I)
    {Z : LocallyRingedSpace.{u}} {g₁ g₂ : Spf A ⟶ Z} :
    g₁ = g₂ ↔ ∀ n : ℕ, fromSpecQuotient (is_ideal_adic_pow hI n.succ_pos) ≫ g₁ =
      fromSpecQuotient (is_ideal_adic_pow hI n.succ_pos) ≫ g₂ :=
  ⟨fun h _ ↦ h ▸ rfl, hom_ext_of_fromSpecQuotient hI⟩

private noncomputable def thickeningDescPresheafedSpace {I : Ideal A} (hI : IsAdic I)
    (s : Cocone (thickeningLRSFunctor I)) :
    (Spf A).toPresheafedSpace ⟶ s.pt.toPresheafedSpace where
  base := thickeningDescBase hI s
  c := (thickeningDescSheaf hI s ≫
    (TopCat.Sheaf.pushforward CommRingCat (thickeningDescBase hI s)).map
      (structureSheafIso hI (IsAdicRing.ideal_spec A).2.1).hom).hom

private theorem fromSpecQuotient_comp_thickeningDescPresheafedSpace {I : Ideal A} (hI : IsAdic I)
    (s : Cocone (thickeningLRSFunctor I)) (n : ℕ) :
    (fromSpecQuotient (is_ideal_adic_pow hI n.succ_pos)).toHom ≫
        thickeningDescPresheafedSpace hI s = (s.ι.app n).toHom := by
  let sn : Spec.locallyRingedSpaceObj (CommRingCat.of (A ⧸ I ^ (n + 1))) ⟶ s.pt := s.ι.app n
  change (fromSpecQuotient (is_ideal_adic_pow hI n.succ_pos)).toHom ≫
      thickeningDescPresheafedSpace hI s = sn.toHom
  rw [fromSpecQuotient_toHom]
  refine PresheafedSpace.Hom.ext _ _ (quotientInclusion_thickeningDescBase hI s n) ?_
  apply NatTrans.ext; funext U
  have hproj : thickeningDescSheaf hI s ≫
      (TopCat.Sheaf.pushforward CommRingCat (thickeningDescBase hI s)).map
        ((structureSheafIso hI (IsAdicRing.ideal_spec A).2.1).hom ≫
          toQuotientSheaf (IsAdicRing.ideal_spec A).2.1 (is_ideal_adic_pow hI n.succ_pos)) =
      thickeningDescLevelSheaf hI s n := by
    rw [structureSheafIso_hom_comp_toQuotientSheaf, toQuotientSheaf_pow_succ]
    exact thickeningDescSheaf_comp_quotientProjection hI s n
  have hprojU := congrArg (fun η ↦ η.hom.app U) hproj
  erw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    TopCat.Sheaf.pushforward_map, TopCat.Presheaf.pushforward_map_app'] at hprojU
  erw [NatTrans.comp_app, Functor.whiskerRight_app, PresheafedSpace.comp_c_app]
  dsimp only [thickeningDescPresheafedSpace]
  erw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    TopCat.Sheaf.pushforward_map, TopCat.Presheaf.pushforward_map_app', Category.assoc,
    ← Category.assoc _ _ ((Spec.locallyRingedSpaceObj _).presheaf.map _), hprojU]
  dsimp only [thickeningDescLevelSheaf]
  erw [Category.assoc,
    ← (Spec.locallyRingedSpaceObj (CommRingCat.of (A ⧸ I ^ (n + 1)))).presheaf.map_comp]
  refine (congrArg (sn.c.app U ≫ (Spec.locallyRingedSpaceObj _).presheaf.map ·)
    (Quiver.Hom.unop_inj (Subsingleton.elim _ (𝟙 _)))).trans ?_
  erw [(Spec.locallyRingedSpaceObj (CommRingCat.of (A ⧸ I ^ (n + 1)))).presheaf.map_id,
    Category.comp_id]

private theorem thickeningDescPresheafedSpace_isLocalHom {I : Ideal A} (hI : IsAdic I)
    (s : Cocone (thickeningLRSFunctor I)) (p : carrier A) :
    IsLocalHom ((thickeningDescPresheafedSpace hI s).stalkMap p).hom := by
  have h0 : IsAdic (I ^ 1) := is_ideal_adic_pow hI Nat.one_pos
  let q := homeomorphSpecQuotient h0 p
  have hp : (fromSpecQuotient h0).base q = p := by
    rw [fromSpecQuotient_points]; exact (homeomorphSpecQuotient h0).symm_apply_apply p
  have hlocal : IsLocalHom
      (((fromSpecQuotient h0).toHom ≫ thickeningDescPresheafedSpace hI s).stalkMap q).hom := by
    rw [fromSpecQuotient_comp_thickeningDescPresheafedSpace hI s 0]
    exact LocallyRingedSpace.isLocalHomStalkMap' (s.ι.app 0) q
  erw [PresheafedSpace.stalkMap.comp] at hlocal
  have hcomp := @isLocalHom_of_comp _ _ _ _ _ _
    ((thickeningDescPresheafedSpace hI s).stalkMap ((fromSpecQuotient h0).base q)).hom
    ((fromSpecQuotient h0).stalkMap q).hom hlocal
  rwa [hp] at hcomp

/-- Universal cocone descent morphism `Spf A ⟶ s.pt` in `LocallyRingedSpace.{u}` induced by any
cocone `s` over `thickeningLRSFunctor I` for an ideal of definition `I`. -/
noncomputable def thickeningDesc {I : Ideal A} (hI : IsAdic I)
    (s : Cocone (thickeningLRSFunctor I)) : Spf A ⟶ s.pt where
  toHom := thickeningDescPresheafedSpace hI s
  prop := thickeningDescPresheafedSpace_isLocalHom hI s

/-- Explicit underlying topological base map of `thickeningDesc`. -/
theorem thickeningDesc_base {I : Ideal A} (hI : IsAdic I) (s : Cocone (thickeningLRSFunctor I)) :
    (thickeningDesc hI s).base =
      TopCat.ofHom ⟨_, (homeomorphSpecQuotient (is_ideal_adic_pow hI Nat.one_pos)).continuous⟩ ≫
        (s.ι.app 0).base := by rfl

/-- Composing `thickeningDesc hI s` with the `n`-th quotient thickening recovers `s.ι.app n`. -/
@[reassoc (attr := simp), grind =]
theorem fromSpecQuotient_thickeningDesc {I : Ideal A} (hI : IsAdic I)
    (s : Cocone (thickeningLRSFunctor I)) (n : ℕ) :
    fromSpecQuotient (is_ideal_adic_pow hI n.succ_pos) ≫ thickeningDesc hI s = s.ι.app n := by
  apply LocallyRingedSpace.Hom.ext'
  rw [LocallyRingedSpace.comp_toHom]
  exact fromSpecQuotient_comp_thickeningDescPresheafedSpace hI s n

/-- The canonical thickening cocone exhibits `Spf A` as the categorical colimit of
`Spec (A ⧸ I ^ (n + 1))` in `LocallyRingedSpace.{u}` for every ideal of definition `I`. -/
@[expose] noncomputable def isColimitThickeningCocone {I : Ideal A} (hI : IsAdic I) :
    IsColimit (thickeningCocone hI) where
  desc s := thickeningDesc hI s
  fac s n := fromSpecQuotient_thickeningDesc hI s n
  uniq s _ hm := hom_ext_of_fromSpecQuotient hI fun n ↦
    (hm n).trans (fromSpecQuotient_thickeningDesc hI s n).symm

/-- The universal descent morphism of `isColimitThickeningCocone hI` on a cocone `s` is
`thickeningDesc hI s`. -/
@[simp, grind =] theorem isColimitThickeningCocone_desc {I : Ideal A} (hI : IsAdic I)
    (s : Cocone (thickeningLRSFunctor I)) :
    (isColimitThickeningCocone hI).desc s = thickeningDesc hI s := rfl

/-- Canonical isomorphism `colimit (thickeningLRSFunctor I) ≅ Spf A` in `LocallyRingedSpace.{u}`
presenting `Spf A` as the colimit of its adic thickenings `Spec (A ⧸ I ^ (n + 1))`. -/
noncomputable def thickeningColimitIso {I : Ideal A} (hI : IsAdic I) :
    colimit (thickeningLRSFunctor I) ≅ Spf A :=
  colimit.isoColimitCocone ⟨thickeningCocone hI, isColimitThickeningCocone hI⟩

/-- Explicit definition of `thickeningColimitIso`. -/
theorem thickeningColimitIso_def {I : Ideal A} (hI : IsAdic I) :
    thickeningColimitIso hI =
      colimit.isoColimitCocone ⟨thickeningCocone hI, isColimitThickeningCocone hI⟩ := by rfl

/-- Composing the `n`-th colimit injection of `thickeningLRSFunctor I` with
`(thickeningColimitIso hI).hom` yields `fromSpecQuotient` for `I ^ (n + 1)`. -/
@[reassoc (attr := simp), grind =]
theorem iota_thickeningColimitIso_hom {I : Ideal A} (hI : IsAdic I) (n : ℕ) :
    colimit.ι (thickeningLRSFunctor I) n ≫ (thickeningColimitIso hI).hom =
      fromSpecQuotient (is_ideal_adic_pow hI n.succ_pos) :=
  colimit.isoColimitCocone_ι_hom ⟨thickeningCocone hI, isColimitThickeningCocone hI⟩ n

/-- Composing `fromSpecQuotient` for `I ^ (n + 1)` with `(thickeningColimitIso hI).inv` yields
the `n`-th colimit injection of `thickeningLRSFunctor I`. -/
@[reassoc (attr := simp), grind =]
theorem fromSpecQuotient_thickeningColimitIso_inv {I : Ideal A} (hI : IsAdic I) (n : ℕ) :
    fromSpecQuotient (is_ideal_adic_pow hI n.succ_pos) ≫ (thickeningColimitIso hI).inv =
      colimit.ι (thickeningLRSFunctor I) n :=
  colimit.isoColimitCocone_ι_inv ⟨thickeningCocone hI, isColimitThickeningCocone hI⟩ n

/-- Levelwise naturality of `thickeningCocone` along `Spf.map φ hφ` for a continuous ring
homomorphism `φ : B →+* A` satisfying `J ≤ I.comap φ`. -/
@[reassoc]
theorem thickeningCocone_comp_map {B : Type u} [CommRing B] [TopologicalSpace B]
    [IsTopologicalRing B] [IsAdicRing B] (φ : B →+* A) (hφ : Continuous φ)
    {J : Ideal B} {I : Ideal A} (hJ : IsAdic J) (hI : IsAdic I) (hJI : J ≤ I.comap φ) (n : ℕ) :
    (thickeningCocone hI).ι.app n ≫ map φ hφ =
      Spec.locallyRingedSpaceMap (CommRingCat.ofHom
        (Ideal.quotientMap (I ^ (n + 1)) φ
          ((Ideal.pow_right_mono hJI (n + 1)).trans (Ideal.le_comap_pow φ (n + 1))))) ≫
        (thickeningCocone hJ).ι.app n :=
  fromSpecQuotient_comp_map φ hφ (is_ideal_adic_pow hJ n.succ_pos)
    (is_ideal_adic_pow hI n.succ_pos)
    ((Ideal.pow_right_mono hJI (n + 1)).trans (Ideal.le_comap_pow φ (n + 1)))

end ColimitPresentation

section SeparationWitnesses

/-- The ring `ℤ_[p]` of `p`-adic integers with its norm topology is an adic ring of finite ideal
type with ideal of definition `(p) = maximalIdeal ℤ_[p]`. -/
scoped instance instIsAdicRingPadicInt (p : ℕ) [Fact p.Prime] : IsAdicRing ℤ_[p] :=
  ⟨IsLocalRing.maximalIdeal ℤ_[p],
    by rw [PadicInt.maximalIdeal_eq_span_p]; exact Submodule.fg_span_singleton _,
    Huber.PadicInt.isAdic_maximalIdeal, inferInstance⟩

/-- Positive discrete witness: over any commutative ring `A` with the discrete topology, every
leg `(thickeningCocone (I := ⊥) ...).ι.app n` of the zero-ideal thickening cocone is an
isomorphism in `LocallyRingedSpace`. -/
instance instIsIsoThickeningCoconeBotApp (A : Type u) [CommRing A] [TopologicalSpace A]
    [DiscreteTopology A] (n : ℕ) :
    IsIso ((thickeningCocone (A := A) (I := ⊥) (is_bot_adic_iff.mpr inferInstance)).ι.app n) := by
  rw [thickeningCocone_iota_app]
  exact (fromSpecQuotient_isIso_iff _).mpr (Ideal.bot_pow n.succ_ne_zero)

/-- Negative `[Nontrivial]` separation witness: for every prime `p` and every thickening level
`n : ℕ`, the quotient thickening `Spec (ℤ_[p] ⧸ (p) ^ (n + 1)) ⟶ Spf ℤ_[p]` is a monomorphism in
`LocallyRingedSpace` that is not an isomorphism. -/
theorem not_isIso_fromSpecQuotient_padicInt (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ¬ IsIso (fromSpecQuotient (A := ℤ_[p])
      (is_ideal_adic_pow Huber.PadicInt.isAdic_maximalIdeal n.succ_pos)) := by
  rw [fromSpecQuotient_isIso_iff, PadicInt.maximalIdeal_eq_span_p,
    Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot]
  exact pow_ne_zero (n + 1) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

end SeparationWitnesses

end FormalScheme.Spf

/-! ### Bridge from scheme-theoretic formal completion to `Spf R̂` -/

namespace AlgebraicGeometry.AdicThickeningSystem

open TauCeti.AlgebraicGeometry (AdicThickeningSystem)
open TauCeti.AlgebraicGeometry.AdicThickeningSystem (toFunctor toFunctor_map)

/-- Natural transformation `𝔛.toFunctor ⟶ 𝔜.toFunctor` induced by a morphism `f : 𝔛 ⟶ 𝔜` of
adic thickening systems. -/
@[expose] def toFunctorMap {𝔛 𝔜 : AdicThickeningSystem.{u}} (f : 𝔛 ⟶ 𝔜) :
    𝔛.toFunctor ⟶ 𝔜.toFunctor where
  app n := f.app n
  naturality _ _ g := by rw [toFunctor_map, toFunctor_map]; exact f.transition_app (leOfHom g)

/-- Explicit definition of `toFunctorMap`. -/
theorem toFunctorMap_def {𝔛 𝔜 : AdicThickeningSystem.{u}} (f : 𝔛 ⟶ 𝔜) :
    toFunctorMap f = { app := fun n ↦ f.app n, naturality := (toFunctorMap f).naturality } := rfl

/-- The `n`-th component of `toFunctorMap f` is `f.app n`. -/
@[simp, grind =] theorem toFunctorMap_app {𝔛 𝔜 : AdicThickeningSystem.{u}} (f : 𝔛 ⟶ 𝔜) (n : ℕ) :
    (toFunctorMap f).app n = f.app n := rfl

/-- Natural isomorphism `𝔛.toFunctor ≅ 𝔜.toFunctor` induced by an isomorphism `e : 𝔛 ≅ 𝔜` of
adic thickening systems. -/
@[expose] def toFunctorMapIso {𝔛 𝔜 : AdicThickeningSystem.{u}} (e : 𝔛 ≅ 𝔜) :
    𝔛.toFunctor ≅ 𝔜.toFunctor where
  hom := toFunctorMap e.hom
  inv := toFunctorMap e.inv
  hom_inv_id := by ext n; exact congrArg (·.app n) e.hom_inv_id
  inv_hom_id := by ext n; exact congrArg (·.app n) e.inv_hom_id

/-- Explicit definition of `toFunctorMapIso`. -/
theorem toFunctorMapIso_def {𝔛 𝔜 : AdicThickeningSystem.{u}} (e : 𝔛 ≅ 𝔜) :
    toFunctorMapIso e =
      { hom := toFunctorMap e.hom, inv := toFunctorMap e.inv
        hom_inv_id := (toFunctorMapIso e).hom_inv_id
        inv_hom_id := (toFunctorMapIso e).inv_hom_id } := rfl

/-- The `n`-th forward component of `toFunctorMapIso e` is `e.hom.app n`. -/
@[simp, grind =] theorem toFunctorMapIso_hom_app {𝔛 𝔜 : AdicThickeningSystem.{u}} (e : 𝔛 ≅ 𝔜)
    (n : ℕ) : (toFunctorMapIso e).hom.app n = e.hom.app n := rfl

/-- The `n`-th inverse component of `toFunctorMapIso e` is `e.inv.app n`. -/
@[simp, grind =] theorem toFunctorMapIso_inv_app {𝔛 𝔜 : AdicThickeningSystem.{u}} (e : 𝔛 ≅ 𝔜)
    (n : ℕ) : (toFunctorMapIso e).inv.app n = e.inv.app n := rfl

end AlgebraicGeometry.AdicThickeningSystem

namespace AlgebraicGeometry.AdicRing

open TauCeti.AlgebraicGeometry (AdicRing)

/-- Underlying locally ringed space `Spf B.carrier` of a bundled `AdicRing`, obtained by equipping
`B.carrier` with its `B.ideal`-adic topology. -/
@[expose] noncomputable def toLocallyRingedSpace (B : AdicRing.{u}) : LocallyRingedSpace.{u} :=
  let _instWithIdeal : WithIdeal B.carrier := ⟨B.ideal⟩
  have _instIsAdic : IsAdicRing B.carrier := ⟨⟨B.ideal, B.fg, rfl, B.complete⟩⟩
  TauCeti.FormalScheme.Spf B.carrier

/-- Explicit definition of `AdicRing.toLocallyRingedSpace`. -/
theorem toLocallyRingedSpace_def (B : AdicRing.{u}) : toLocallyRingedSpace B =
    (let _instWithIdeal : WithIdeal B.carrier := ⟨B.ideal⟩
     have _instIsAdic : IsAdicRing B.carrier := ⟨⟨B.ideal, B.fg, rfl, B.complete⟩⟩
     TauCeti.FormalScheme.Spf B.carrier) := rfl

/-- Canonical `n`-th thickening morphism from the `n`-th affine level of
`TauCeti.AlgebraicGeometry.Spf B` into `toLocallyRingedSpace B`. -/
@[expose] noncomputable def fromSpecQuotientPow (B : AdicRing.{u}) (n : ℕ) :
    ((TauCeti.AlgebraicGeometry.Spf B).X n).toLocallyRingedSpace ⟶ toLocallyRingedSpace B :=
  let _instWithIdeal : WithIdeal B.carrier := ⟨B.ideal⟩
  have _instIsAdic : IsAdicRing B.carrier := ⟨⟨B.ideal, B.fg, rfl, B.complete⟩⟩
  TauCeti.FormalScheme.Spf.fromSpecQuotient
    (is_ideal_adic_pow (rfl : IsAdic B.ideal) n.succ_pos)

/-- Explicit definition of `AdicRing.fromSpecQuotientPow`. -/
theorem fromSpecQuotientPow_def (B : AdicRing.{u}) (n : ℕ) : fromSpecQuotientPow B n =
    (let _instWithIdeal : WithIdeal B.carrier := ⟨B.ideal⟩
     have _instIsAdic : IsAdicRing B.carrier := ⟨⟨B.ideal, B.fg, rfl, B.complete⟩⟩
     TauCeti.FormalScheme.Spf.fromSpecQuotient
       (is_ideal_adic_pow (rfl : IsAdic B.ideal) n.succ_pos)) := rfl

/-- Canonical cocone exhibiting `toLocallyRingedSpace B` over the underlying locally-ringed-space
tower of `TauCeti.AlgebraicGeometry.Spf B`. -/
@[expose] noncomputable def thickeningCocone (B : AdicRing.{u}) :
    Cocone ((TauCeti.AlgebraicGeometry.Spf B).toFunctor ⋙ Scheme.forgetToLocallyRingedSpace) :=
  let _instWithIdeal : WithIdeal B.carrier := ⟨B.ideal⟩
  have _instIsAdic : IsAdicRing B.carrier := ⟨⟨B.ideal, B.fg, rfl, B.complete⟩⟩
  (Cocone.precompose (FormalScheme.Spf.thickeningLRSFunctorIso B.ideal).inv).obj
    (FormalScheme.Spf.thickeningCocone (rfl : IsAdic B.ideal))

/-- Explicit definition of `AdicRing.thickeningCocone`. -/
theorem thickeningCocone_def (B : AdicRing.{u}) : thickeningCocone B =
    (let _instWithIdeal : WithIdeal B.carrier := ⟨B.ideal⟩
     have _instIsAdic : IsAdicRing B.carrier := ⟨⟨B.ideal, B.fg, rfl, B.complete⟩⟩
     (Cocone.precompose (FormalScheme.Spf.thickeningLRSFunctorIso B.ideal).inv).obj
       (FormalScheme.Spf.thickeningCocone (rfl : IsAdic B.ideal))) := rfl

/-- The cocone point of `thickeningCocone B` is `toLocallyRingedSpace B`. -/
@[simp, grind =] theorem thickeningCocone_pt (B : AdicRing.{u}) :
    (thickeningCocone B).pt = toLocallyRingedSpace B := rfl

/-- The `n`-th leg of `thickeningCocone B` is `fromSpecQuotientPow B n`. -/
@[simp, grind =] theorem thickeningCocone_iota_app (B : AdicRing.{u}) (n : ℕ) :
    (thickeningCocone B).ι.app n = fromSpecQuotientPow B n := Category.id_comp _

/-- The cocone `thickeningCocone B` exhibits `toLocallyRingedSpace B` as the colimit in
`LocallyRingedSpace.{u}` of `(Spf B).toFunctor ⋙ Scheme.forgetToLocallyRingedSpace`. -/
noncomputable def isColimitThickeningCocone (B : AdicRing.{u}) :
    IsColimit (thickeningCocone B) :=
  let _instWithIdeal : WithIdeal B.carrier := ⟨B.ideal⟩
  have _instIsAdic : IsAdicRing B.carrier := ⟨⟨B.ideal, B.fg, rfl, B.complete⟩⟩
  (IsColimit.precomposeInvEquiv
    (FormalScheme.Spf.thickeningLRSFunctorIso B.ideal) _).symm
      (FormalScheme.Spf.isColimitThickeningCocone (rfl : IsAdic B.ideal))

/-- Canonical colimit isomorphism in `LocallyRingedSpace.{u}` between the colimit of
`(Spf B).toFunctor ⋙ Scheme.forgetToLocallyRingedSpace` and `toLocallyRingedSpace B`. -/
noncomputable def thickeningColimitIso (B : AdicRing.{u}) :
    colimit ((TauCeti.AlgebraicGeometry.Spf B).toFunctor ⋙ Scheme.forgetToLocallyRingedSpace) ≅
      toLocallyRingedSpace B :=
  colimit.isoColimitCocone ⟨thickeningCocone B, isColimitThickeningCocone B⟩

/-- Explicit definition of `AdicRing.thickeningColimitIso`. -/
theorem thickeningColimitIso_def (B : AdicRing.{u}) : thickeningColimitIso B =
    colimit.isoColimitCocone ⟨thickeningCocone B, isColimitThickeningCocone B⟩ := by rfl

/-- Composing the `n`-th colimit injection of `(Spf B).toFunctor ⋙ forgetToLocallyRingedSpace`
with `(thickeningColimitIso B).hom` yields `fromSpecQuotientPow B n`. -/
@[reassoc (attr := simp), grind =]
theorem iota_thickeningColimitIso_hom (B : AdicRing.{u}) (n : ℕ) :
    colimit.ι ((TauCeti.AlgebraicGeometry.Spf B).toFunctor ⋙
        Scheme.forgetToLocallyRingedSpace) n ≫ (thickeningColimitIso B).hom =
      fromSpecQuotientPow B n :=
  (colimit.isoColimitCocone_ι_hom ⟨thickeningCocone B, isColimitThickeningCocone B⟩ n).trans
    (thickeningCocone_iota_app B n)

end AlgebraicGeometry.AdicRing

namespace AlgebraicGeometry.Scheme.formalCompletion
section CompletionBridge

open _root_.AlgebraicGeometry.Scheme (IdealSheafData ΓSpecIso)
open _root_.AlgebraicGeometry.Scheme.formalCompletion (specIsoSpfCompletion)

variable {R : Type u} [CommRing R] (J : Ideal R) (hJ : J.FG)

/-- Natural isomorphism of locally-ringed-space towers between the scheme-theoretic formal
completion of `Spec R` along `V(J)` and the adic thickening tower of `AdicCompletion J R`. -/
@[expose] noncomputable def spfCompletionDiagramIso :
    ((Spec (CommRingCat.of R)).formalCompletion
        (IdealSheafData.ofIdealTop (J.map (ΓSpecIso (CommRingCat.of R)).inv.hom))).toFunctor ⋙
      Scheme.forgetToLocallyRingedSpace ≅
    (TauCeti.AlgebraicGeometry.Spf
      (TauCeti.AlgebraicGeometry.AdicRing.completion J hJ)).toFunctor ⋙
      Scheme.forgetToLocallyRingedSpace :=
  Functor.isoWhiskerRight
    (AdicThickeningSystem.toFunctorMapIso (specIsoSpfCompletion J hJ))
    Scheme.forgetToLocallyRingedSpace

/-- Explicit definition of `spfCompletionDiagramIso`. -/
theorem spfCompletionDiagramIso_def : spfCompletionDiagramIso J hJ =
    Functor.isoWhiskerRight
      (AdicThickeningSystem.toFunctorMapIso (specIsoSpfCompletion J hJ))
      Scheme.forgetToLocallyRingedSpace := rfl

/-- The `n`-th forward component of `spfCompletionDiagramIso J hJ` is the underlying
locally-ringed-space morphism of `(specIsoSpfCompletion J hJ).hom.app n`. -/
@[simp, grind =] theorem spfCompletionDiagramIso_hom_app (n : ℕ) :
    (spfCompletionDiagramIso J hJ).hom.app n =
      Scheme.forgetToLocallyRingedSpace.map ((specIsoSpfCompletion J hJ).hom.app n) := rfl

/-- Canonical cocone exhibiting `Spf (AdicCompletion J R)` over the locally-ringed-space tower of
the formal completion `(Spec R).formalCompletion V(J)` for a finitely generated ideal `J`. -/
@[expose] noncomputable def spfCompletionCocone :
    Cocone (((Spec (CommRingCat.of R)).formalCompletion
        (IdealSheafData.ofIdealTop (J.map (ΓSpecIso (CommRingCat.of R)).inv.hom))).toFunctor ⋙
      Scheme.forgetToLocallyRingedSpace) :=
  (Cocone.precompose (spfCompletionDiagramIso J hJ).hom).obj
    (AdicRing.thickeningCocone (TauCeti.AlgebraicGeometry.AdicRing.completion J hJ))

/-- Explicit definition of `spfCompletionCocone`. -/
theorem spfCompletionCocone_def : spfCompletionCocone J hJ =
    (Cocone.precompose (spfCompletionDiagramIso J hJ).hom).obj
      (AdicRing.thickeningCocone (TauCeti.AlgebraicGeometry.AdicRing.completion J hJ)) := rfl

/-- The cocone point of `spfCompletionCocone J hJ` is
`AdicRing.toLocallyRingedSpace (AdicRing.completion J hJ)`. -/
@[simp, grind =] theorem spfCompletionCocone_pt :
    (spfCompletionCocone J hJ).pt =
      AdicRing.toLocallyRingedSpace (TauCeti.AlgebraicGeometry.AdicRing.completion J hJ) := rfl

/-- The `n`-th leg of `spfCompletionCocone J hJ` factors through
`(specIsoSpfCompletion J hJ).hom.app n` followed by
`AdicRing.fromSpecQuotientPow (AdicRing.completion J hJ) n`. -/
@[simp, grind =] theorem spfCompletionCocone_iota_app (n : ℕ) :
    (spfCompletionCocone J hJ).ι.app n =
      Scheme.forgetToLocallyRingedSpace.map ((specIsoSpfCompletion J hJ).hom.app n) ≫
        AdicRing.fromSpecQuotientPow (TauCeti.AlgebraicGeometry.AdicRing.completion J hJ) n :=
  congrArg (Scheme.forgetToLocallyRingedSpace.map ((specIsoSpfCompletion J hJ).hom.app n) ≫ ·)
    (AdicRing.thickeningCocone_iota_app (TauCeti.AlgebraicGeometry.AdicRing.completion J hJ) n)

/-- For a finitely generated ideal `J ⊆ R`, the formal spectrum `Spf (AdicCompletion J R)` is the
colimit in `LocallyRingedSpace.{u}` of the infinitesimal neighborhoods `V(J ^ (n + 1)) ⊆ Spec R`. -/
noncomputable def isColimitSpfCompletionCocone :
    IsColimit (spfCompletionCocone J hJ) :=
  (IsColimit.precomposeHomEquiv (spfCompletionDiagramIso J hJ) _).symm
    (AdicRing.isColimitThickeningCocone (TauCeti.AlgebraicGeometry.AdicRing.completion J hJ))

/-- Canonical isomorphism in `LocallyRingedSpace.{u}` between the colimit of the formal completion
tower `(Spec R).formalCompletion V(J)` and `Spf (AdicCompletion J R)`. -/
noncomputable def spfCompletionColimitIso :
    colimit (((Spec (CommRingCat.of R)).formalCompletion
        (IdealSheafData.ofIdealTop (J.map (ΓSpecIso (CommRingCat.of R)).inv.hom))).toFunctor ⋙
      Scheme.forgetToLocallyRingedSpace) ≅
      AdicRing.toLocallyRingedSpace (TauCeti.AlgebraicGeometry.AdicRing.completion J hJ) :=
  colimit.isoColimitCocone ⟨spfCompletionCocone J hJ, isColimitSpfCompletionCocone J hJ⟩

/-- Explicit definition of `spfCompletionColimitIso`. -/
theorem spfCompletionColimitIso_def : spfCompletionColimitIso J hJ =
    colimit.isoColimitCocone ⟨spfCompletionCocone J hJ, isColimitSpfCompletionCocone J hJ⟩ :=
  by rfl

/-- Composing the `n`-th colimit injection of the formal completion tower of `Spec R` along `V(J)`
with `(spfCompletionColimitIso J hJ).hom` recovers the `n`-th leg of `spfCompletionCocone J hJ`. -/
@[reassoc (attr := simp), grind =]
theorem iota_spfCompletionColimitIso_hom (n : ℕ) :
    colimit.ι (((Spec (CommRingCat.of R)).formalCompletion
        (IdealSheafData.ofIdealTop (J.map (ΓSpecIso (CommRingCat.of R)).inv.hom))).toFunctor ⋙
      Scheme.forgetToLocallyRingedSpace) n ≫ (spfCompletionColimitIso J hJ).hom =
      Scheme.forgetToLocallyRingedSpace.map ((specIsoSpfCompletion J hJ).hom.app n) ≫
        AdicRing.fromSpecQuotientPow (TauCeti.AlgebraicGeometry.AdicRing.completion J hJ) n :=
  (colimit.isoColimitCocone_ι_hom ⟨spfCompletionCocone J hJ,
    isColimitSpfCompletionCocone J hJ⟩ n).trans (spfCompletionCocone_iota_app J hJ n)

end CompletionBridge
end AlgebraicGeometry.Scheme.formalCompletion

/-! ### Completed tensor product projections and universal lift for formal spectra -/

namespace FormalScheme.Spf

open TauCeti.FormalScheme.Spf

section CompletedTensorProjections
variable (A B C : Type u) [CommRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsAdicRing B] [Algebra A B]
  [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsAdicRing C] [Algebra A C]

/-- First projection morphism `Spf (B ⊗̂_A C) ⟶ Spf B` of the affine formal fiber product, induced
by the continuous left inclusion `CompletedTensorProduct.inl : B →ₐ[A] B ⊗̂_A C`. -/
noncomputable def completedTensorFst : Spf (CompletedTensorProduct A B C) ⟶ Spf B :=
  map (CompletedTensorProduct.inl A B C).toRingHom (CompletedTensorProduct.continuous_inl A B C)

/-- Explicit definition of `completedTensorFst`. -/
theorem completedTensorFst_def : completedTensorFst A B C =
    map (CompletedTensorProduct.inl A B C).toRingHom
      (CompletedTensorProduct.continuous_inl A B C) := by rfl

/-- Second projection morphism `Spf (B ⊗̂_A C) ⟶ Spf C` of the affine formal fiber product, induced
by the continuous right inclusion `CompletedTensorProduct.inr : C →ₐ[A] B ⊗̂_A C`. -/
noncomputable def completedTensorSnd : Spf (CompletedTensorProduct A B C) ⟶ Spf C :=
  map (CompletedTensorProduct.inr A B C).toRingHom (CompletedTensorProduct.continuous_inr A B C)

/-- Explicit definition of `completedTensorSnd`. -/
theorem completedTensorSnd_def : completedTensorSnd A B C =
    map (CompletedTensorProduct.inr A B C).toRingHom
      (CompletedTensorProduct.continuous_inr A B C) := by rfl

end CompletedTensorProjections

private theorem map_congr_ringHom {R₁ R₂ : Type u} [CommRing R₁] [TopologicalSpace R₁]
    [IsTopologicalRing R₁] [IsAdicRing R₁] [CommRing R₂] [TopologicalSpace R₂]
    [IsTopologicalRing R₂] [IsAdicRing R₂] {φ₁ φ₂ : R₁ →+* R₂} {h₁ : Continuous φ₁}
    {h₂ : Continuous φ₂} (h : φ₁ = φ₂) : map φ₁ h₁ = map φ₂ h₂ := by
  subst h; rfl

section CompletedTensorCommutes
variable (A B C : Type u) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsAdicRing B] [Algebra A B]
  [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsAdicRing C] [Algebra A C]

/-- Commutation of the affine formal fiber-product square over `Spf A`: composing
`completedTensorFst` with `Spf.map (algebraMap A B)` equals composing `completedTensorSnd` with
`Spf.map (algebraMap A C)`. -/
@[reassoc]
theorem completedTensorFst_comp_map (hAB : Continuous (algebraMap A B))
    (hAC : Continuous (algebraMap A C)) :
    completedTensorFst A B C ≫ map (algebraMap A B) hAB =
      completedTensorSnd A B C ≫ map (algebraMap A C) hAC := by
  rw [completedTensorFst_def, completedTensorSnd_def, ← map_comp, ← map_comp]
  exact map_congr_ringHom <| RingHom.ext fun a ↦
    ((CompletedTensorProduct.inl A B C).commutes a).trans
      ((CompletedTensorProduct.inr A B C).commutes a).symm

end CompletedTensorCommutes

section CompletedTensorUniversal
variable {A B C D : Type u} [CommRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsAdicRing B] [Algebra A B]
  [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsAdicRing C] [Algebra A C]
  [CommRing D] [TopologicalSpace D] [IsTopologicalRing D] [IsAdicRing D]

/-- Universal continuous ring homomorphism `B ⊗̂_A C →+* D` induced by continuous ring
homomorphisms `f : B →+* D` and `g : C →+* D` agreeing on `A`. -/
noncomputable def completedTensorLiftRingHom {f : B →+* D} {g : C →+* D}
    (hf : Continuous f) (hg : Continuous g)
    (hfg : f.comp (algebraMap A B) = g.comp (algebraMap A C)) :
    CompletedTensorProduct A B C →+* D :=
  let _instAlg : Algebra A D := (f.comp (algebraMap A B)).toAlgebra
  let _instUnif : UniformSpace D := IsTopologicalAddGroup.rightUniformSpace D
  have _instUnifAdd : IsUniformAddGroup D := isUniformAddGroup_of_addCommGroup
  (CompletedTensorProduct.lift
    ({ f with commutes' := fun _ ↦ rfl } : B →ₐ[A] D)
    ({ g with commutes' := fun a ↦ congr($hfg.symm a) } : C →ₐ[A] D) hf hg).toRingHom

/-- Explicit definition of `completedTensorLiftRingHom`. -/
theorem completedTensorLiftRingHom_def {f : B →+* D} {g : C →+* D}
    (hf : Continuous f) (hg : Continuous g)
    (hfg : f.comp (algebraMap A B) = g.comp (algebraMap A C)) :
    completedTensorLiftRingHom hf hg hfg =
      (let _instAlg : Algebra A D := (f.comp (algebraMap A B)).toAlgebra
       let _instUnif : UniformSpace D := IsTopologicalAddGroup.rightUniformSpace D
       have _instUnifAdd : IsUniformAddGroup D := isUniformAddGroup_of_addCommGroup
       (CompletedTensorProduct.lift
         ({ f with commutes' := fun _ ↦ rfl } : B →ₐ[A] D)
         ({ g with commutes' := fun a ↦ congr($hfg.symm a) } : C →ₐ[A] D) hf hg).toRingHom) := by
  rfl

private theorem completedTensorLiftRingHom_spec {f : B →+* D} {g : C →+* D}
    (hf : Continuous f) (hg : Continuous g)
    (hfg : f.comp (algebraMap A B) = g.comp (algebraMap A C)) :
    Continuous (completedTensorLiftRingHom hf hg hfg) ∧
      (∀ b, completedTensorLiftRingHom hf hg hfg (CompletedTensorProduct.inl A B C b) = f b) ∧
      (∀ c, completedTensorLiftRingHom hf hg hfg (CompletedTensorProduct.inr A B C c) = g c) :=
  let _instAlg : Algebra A D := (f.comp (algebraMap A B)).toAlgebra
  let _instUnif : UniformSpace D := IsTopologicalAddGroup.rightUniformSpace D
  have _instUnifAdd : IsUniformAddGroup D := isUniformAddGroup_of_addCommGroup
  ⟨CompletedTensorProduct.continuous_lift
      ({ f with commutes' := fun _ ↦ rfl } : B →ₐ[A] D)
      ({ g with commutes' := fun a ↦ congr($hfg.symm a) } : C →ₐ[A] D) hf hg,
    fun b ↦ CompletedTensorProduct.lift_inl
      ({ f with commutes' := fun _ ↦ rfl } : B →ₐ[A] D)
      ({ g with commutes' := fun a ↦ congr($hfg.symm a) } : C →ₐ[A] D) hf hg b,
    fun c ↦ CompletedTensorProduct.lift_inr
      ({ f with commutes' := fun _ ↦ rfl } : B →ₐ[A] D)
      ({ g with commutes' := fun a ↦ congr($hfg.symm a) } : C →ₐ[A] D) hf hg c⟩

/-- Continuity of `completedTensorLiftRingHom hf hg hfg`. -/
theorem continuous_completedTensorLiftRingHom {f : B →+* D} {g : C →+* D}
    (hf : Continuous f) (hg : Continuous g)
    (hfg : f.comp (algebraMap A B) = g.comp (algebraMap A C)) :
    Continuous (completedTensorLiftRingHom hf hg hfg) :=
  (completedTensorLiftRingHom_spec hf hg hfg).1

/-- Evaluating `completedTensorLiftRingHom hf hg hfg` on `CompletedTensorProduct.inl A B C b`
recovers `f b`. -/
@[simp, grind =] theorem completedTensorLiftRingHom_inl {f : B →+* D} {g : C →+* D}
    (hf : Continuous f) (hg : Continuous g)
    (hfg : f.comp (algebraMap A B) = g.comp (algebraMap A C)) (b : B) :
    completedTensorLiftRingHom hf hg hfg (CompletedTensorProduct.inl A B C b) = f b :=
  (completedTensorLiftRingHom_spec hf hg hfg).2.1 b

/-- Evaluating `completedTensorLiftRingHom hf hg hfg` on `CompletedTensorProduct.inr A B C c`
recovers `g c`. -/
@[simp, grind =] theorem completedTensorLiftRingHom_inr {f : B →+* D} {g : C →+* D}
    (hf : Continuous f) (hg : Continuous g)
    (hfg : f.comp (algebraMap A B) = g.comp (algebraMap A C)) (c : C) :
    completedTensorLiftRingHom hf hg hfg (CompletedTensorProduct.inr A B C c) = g c :=
  (completedTensorLiftRingHom_spec hf hg hfg).2.2 c

/-- Precomposing `completedTensorLiftRingHom hf hg hfg` with `CompletedTensorProduct.inl A B C`
recovers `f`. -/
@[simp, grind =] theorem completedTensorLiftRingHom_comp_inl {f : B →+* D} {g : C →+* D}
    (hf : Continuous f) (hg : Continuous g)
    (hfg : f.comp (algebraMap A B) = g.comp (algebraMap A C)) :
    (completedTensorLiftRingHom hf hg hfg).comp ↑(CompletedTensorProduct.inl A B C) =
      f :=
  RingHom.ext (completedTensorLiftRingHom_inl hf hg hfg)

/-- Precomposing `completedTensorLiftRingHom hf hg hfg` with `CompletedTensorProduct.inr A B C`
recovers `g`. -/
@[simp, grind =] theorem completedTensorLiftRingHom_comp_inr {f : B →+* D} {g : C →+* D}
    (hf : Continuous f) (hg : Continuous g)
    (hfg : f.comp (algebraMap A B) = g.comp (algebraMap A C)) :
    (completedTensorLiftRingHom hf hg hfg).comp ↑(CompletedTensorProduct.inr A B C) =
      g :=
  RingHom.ext (completedTensorLiftRingHom_inr hf hg hfg)

/-- Universal morphism `Spf D ⟶ Spf (B ⊗̂_A C)` induced by continuous ring homomorphisms
`f : B →+* D` and `g : C →+* D` agreeing on `A`. Note that no topology is required on `A` for the
lift itself; when `A` is an adic ring with continuous algebra maps, `hfg` expresses commutation of
the cone over `Spf A`. -/
noncomputable def completedTensorLift {f : B →+* D} {g : C →+* D}
    (hf : Continuous f) (hg : Continuous g)
    (hfg : f.comp (algebraMap A B) = g.comp (algebraMap A C)) :
    Spf D ⟶ Spf (CompletedTensorProduct A B C) :=
  map (completedTensorLiftRingHom hf hg hfg) (continuous_completedTensorLiftRingHom hf hg hfg)

/-- Explicit definition of `completedTensorLift` in terms of `completedTensorLiftRingHom`. -/
theorem completedTensorLift_def {f : B →+* D} {g : C →+* D}
    (hf : Continuous f) (hg : Continuous g)
    (hfg : f.comp (algebraMap A B) = g.comp (algebraMap A C)) :
    completedTensorLift hf hg hfg =
      map (completedTensorLiftRingHom hf hg hfg)
        (continuous_completedTensorLiftRingHom hf hg hfg) := by rfl

/-- First projection law: composing `completedTensorLift` with `completedTensorFst` gives
`Spf.map f hf`. -/
@[reassoc (attr := simp), grind =]
theorem completedTensorLift_fst {f : B →+* D} {g : C →+* D}
    (hf : Continuous f) (hg : Continuous g)
    (hfg : f.comp (algebraMap A B) = g.comp (algebraMap A C)) :
    completedTensorLift hf hg hfg ≫ completedTensorFst A B C = map f hf := by
  rw [completedTensorLift_def, completedTensorFst_def, ← map_comp]
  exact map_congr_ringHom (completedTensorLiftRingHom_comp_inl hf hg hfg)

/-- Second projection law: composing `completedTensorLift` with `completedTensorSnd` gives
`Spf.map g hg`. -/
@[reassoc (attr := simp), grind =]
theorem completedTensorLift_snd {f : B →+* D} {g : C →+* D}
    (hf : Continuous f) (hg : Continuous g)
    (hfg : f.comp (algebraMap A B) = g.comp (algebraMap A C)) :
    completedTensorLift hf hg hfg ≫ completedTensorSnd A B C = map g hg := by
  rw [completedTensorLift_def, completedTensorSnd_def, ← map_comp]
  exact map_congr_ringHom (completedTensorLiftRingHom_comp_inr hf hg hfg)

/-- Uniqueness of `completedTensorLift` among formal-spectrum morphisms `Spf.map ψ hψ` induced by
continuous ring homomorphisms `ψ : B ⊗̂_A C →+* D`. -/
theorem eq_completedTensorLift_of_map {f : B →+* D} {g : C →+* D}
    (hf : Continuous f) (hg : Continuous g)
    (hfg : f.comp (algebraMap A B) = g.comp (algebraMap A C))
    {ψ : CompletedTensorProduct A B C →+* D} (hψ : Continuous ψ)
    (hl : map ψ hψ ≫ completedTensorFst A B C = map f hf)
    (hr : map ψ hψ ≫ completedTensorSnd A B C = map g hg) :
    map ψ hψ = completedTensorLift hf hg hfg := by
  rw [completedTensorFst_def, ← map_comp] at hl
  rw [completedTensorSnd_def, ← map_comp] at hr
  have hψ_eq : ψ = completedTensorLiftRingHom hf hg hfg :=
    CompletedTensorProduct.ringHom_ext hψ (continuous_completedTensorLiftRingHom hf hg hfg)
      ((map_injective hl).trans (completedTensorLiftRingHom_comp_inl hf hg hfg).symm)
      ((map_injective hr).trans (completedTensorLiftRingHom_comp_inr hf hg hfg).symm)
  exact (map_congr_ringHom hψ_eq).trans (completedTensorLift_def hf hg hfg).symm

/-- Unique continuous ring homomorphism `ψ : B ⊗̂_A C →+* D` whose induced morphism `Spf.map ψ`
projects to `Spf.map f` and `Spf.map g`. -/
theorem existsUnique_completedTensor_ringHom {f : B →+* D} {g : C →+* D}
    (hf : Continuous f) (hg : Continuous g)
    (hfg : f.comp (algebraMap A B) = g.comp (algebraMap A C)) :
    ∃! ψ : {ψ : CompletedTensorProduct A B C →+* D // Continuous ψ},
      map ψ.1 ψ.2 ≫ completedTensorFst A B C = map f hf ∧
        map ψ.1 ψ.2 ≫ completedTensorSnd A B C = map g hg := by
  refine ⟨⟨completedTensorLiftRingHom hf hg hfg, continuous_completedTensorLiftRingHom hf hg hfg⟩,
    ⟨completedTensorLift_fst hf hg hfg, completedTensorLift_snd hf hg hfg⟩, ?_⟩
  rintro ⟨ψ, hψ⟩ ⟨hl, hr⟩
  exact Subtype.ext (map_injective (eq_completedTensorLift_of_map hf hg hfg hψ hl hr))

end CompletedTensorUniversal

section CompletedTensorPullbackLRS
variable {A B C D : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsAdicRing B] [Algebra A B]
  [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsAdicRing C] [Algebra A C]
  [CommRing D] [TopologicalSpace D] [IsTopologicalRing D] [IsAdicRing D]

/-- Compatibility of `Spf.inducedRingHom` with continuous base algebra maps over `Spf A`. -/
theorem inducedRingHom_comp_algebraMap_eq (hAB : Continuous (algebraMap A B))
    (hAC : Continuous (algebraMap A C)) (u : Spf D ⟶ Spf B) (v : Spf D ⟶ Spf C)
    (huv : u ≫ map (algebraMap A B) hAB = v ≫ map (algebraMap A C) hAC) :
    (inducedRingHom u).comp (algebraMap A B) = (inducedRingHom v).comp (algebraMap A C) := by
  have hind := congrArg inducedRingHom huv
  rwa [inducedRingHom_comp, inducedRingHom_comp, inducedRingHom_map, inducedRingHom_map] at hind

/-- Universal formal-spectrum morphism `Spf D ⟶ Spf (B ⊗̂_A C)` in `LocallyRingedSpace` induced by
arbitrary morphisms `u : Spf D ⟶ Spf B` and `v : Spf D ⟶ Spf C` commuting over `Spf A`. -/
noncomputable def completedTensorLiftOfHom (hAB : Continuous (algebraMap A B))
    (hAC : Continuous (algebraMap A C)) (u : Spf D ⟶ Spf B) (v : Spf D ⟶ Spf C)
    (huv : u ≫ map (algebraMap A B) hAB = v ≫ map (algebraMap A C) hAC) :
    Spf D ⟶ Spf (CompletedTensorProduct A B C) :=
  completedTensorLift (continuous_inducedRingHom u) (continuous_inducedRingHom v)
    (inducedRingHom_comp_algebraMap_eq hAB hAC u v huv)

/-- Explicit definition of `completedTensorLiftOfHom` via `completedTensorLift`. -/
theorem completedTensorLiftOfHom_def (hAB : Continuous (algebraMap A B))
    (hAC : Continuous (algebraMap A C)) (u : Spf D ⟶ Spf B) (v : Spf D ⟶ Spf C)
    (huv : u ≫ map (algebraMap A B) hAB = v ≫ map (algebraMap A C) hAC) :
    completedTensorLiftOfHom hAB hAC u v huv =
      completedTensorLift (continuous_inducedRingHom u) (continuous_inducedRingHom v)
        (inducedRingHom_comp_algebraMap_eq hAB hAC u v huv) := by rfl

/-- First projection law: composing `completedTensorLiftOfHom` with `completedTensorFst` recovers
`u`. -/
@[reassoc (attr := simp), grind =]
theorem completedTensorLiftOfHom_fst (hAB : Continuous (algebraMap A B))
    (hAC : Continuous (algebraMap A C)) (u : Spf D ⟶ Spf B) (v : Spf D ⟶ Spf C)
    (huv : u ≫ map (algebraMap A B) hAB = v ≫ map (algebraMap A C) hAC) :
    completedTensorLiftOfHom hAB hAC u v huv ≫ completedTensorFst A B C = u := by
  rw [completedTensorLiftOfHom_def, completedTensorLift_fst, map_inducedRingHom]

/-- Second projection law: composing `completedTensorLiftOfHom` with `completedTensorSnd` recovers
`v`. -/
@[reassoc (attr := simp), grind =]
theorem completedTensorLiftOfHom_snd (hAB : Continuous (algebraMap A B))
    (hAC : Continuous (algebraMap A C)) (u : Spf D ⟶ Spf B) (v : Spf D ⟶ Spf C)
    (huv : u ≫ map (algebraMap A B) hAB = v ≫ map (algebraMap A C) hAC) :
    completedTensorLiftOfHom hAB hAC u v huv ≫ completedTensorSnd A B C = v := by
  rw [completedTensorLiftOfHom_def, completedTensorLift_snd, map_inducedRingHom]

/-- Uniqueness of `completedTensorLiftOfHom` among all morphisms `w : Spf D ⟶ Spf (B ⊗̂_A C)` in
`LocallyRingedSpace` projecting to `u` and `v`. -/
theorem eq_completedTensorLiftOfHom
    (hAB : Continuous (algebraMap A B)) (hAC : Continuous (algebraMap A C))
    (u : Spf D ⟶ Spf B) (v : Spf D ⟶ Spf C)
    (huv : u ≫ map (algebraMap A B) hAB = v ≫ map (algebraMap A C) hAC)
    {w : Spf D ⟶ Spf (CompletedTensorProduct A B C)}
    (hl : w ≫ completedTensorFst A B C = u) (hr : w ≫ completedTensorSnd A B C = v) :
    w = completedTensorLiftOfHom hAB hAC u v huv := by
  rw [← map_inducedRingHom w] at hl hr ⊢
  rw [← map_inducedRingHom u] at hl
  rw [← map_inducedRingHom v] at hr
  exact eq_completedTensorLift_of_map (continuous_inducedRingHom u) (continuous_inducedRingHom v)
    (inducedRingHom_comp_algebraMap_eq hAB hAC u v huv) (continuous_inducedRingHom w) hl hr

/-- Universal property of `Spf (B ⊗̂_A C)` in `LocallyRingedSpace` for every adic ring `D` of
finite ideal type: every pair of morphisms `u : Spf D ⟶ Spf B` and `v : Spf D ⟶ Spf C` commuting
over `Spf A` factors uniquely through `completedTensorFst` and `completedTensorSnd`. -/
theorem existsUnique_completedTensor
    (hAB : Continuous (algebraMap A B)) (hAC : Continuous (algebraMap A C))
    (u : Spf D ⟶ Spf B) (v : Spf D ⟶ Spf C)
    (huv : u ≫ map (algebraMap A B) hAB = v ≫ map (algebraMap A C) hAC) :
    ∃! w : Spf D ⟶ Spf (CompletedTensorProduct A B C),
      w ≫ completedTensorFst A B C = u ∧ w ≫ completedTensorSnd A B C = v :=
  ⟨completedTensorLiftOfHom hAB hAC u v huv,
    ⟨completedTensorLiftOfHom_fst hAB hAC u v huv, completedTensorLiftOfHom_snd hAB hAC u v huv⟩,
    fun _ ⟨hl, hr⟩ ↦ eq_completedTensorLiftOfHom hAB hAC u v huv hl hr⟩

end CompletedTensorPullbackLRS

end FormalScheme.Spf

namespace FormalScheme

section AffineFormalPullback
variable (A B C : Type u) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsAdicRing B] [Algebra A B]
  [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsAdicRing C] [Algebra A C]

private theorem existsUnique_pullback_affineFormalScheme
    (hAB : Continuous (algebraMap A B)) (hAC : Continuous (algebraMap A C))
    (W : AffineFormalScheme.{u})
    (u : W ⟶ ⟨TauCeti.FormalScheme.Spf B, LocallyRingedSpace.IsAffineFormalScheme.spf B⟩)
    (v : W ⟶ ⟨TauCeti.FormalScheme.Spf C, LocallyRingedSpace.IsAffineFormalScheme.spf C⟩)
    (huv : u ≫ (ObjectProperty.homMk (TauCeti.FormalScheme.Spf.map (algebraMap A B) hAB) :
          (⟨TauCeti.FormalScheme.Spf B,
              LocallyRingedSpace.IsAffineFormalScheme.spf B⟩ : AffineFormalScheme.{u}) ⟶
            ⟨TauCeti.FormalScheme.Spf A, LocallyRingedSpace.IsAffineFormalScheme.spf A⟩) =
        v ≫ (ObjectProperty.homMk (TauCeti.FormalScheme.Spf.map (algebraMap A C) hAC) :
          (⟨TauCeti.FormalScheme.Spf C,
              LocallyRingedSpace.IsAffineFormalScheme.spf C⟩ : AffineFormalScheme.{u}) ⟶
            ⟨TauCeti.FormalScheme.Spf A, LocallyRingedSpace.IsAffineFormalScheme.spf A⟩)) :
    ∃! w : W ⟶ ⟨TauCeti.FormalScheme.Spf (CompletedTensorProduct A B C),
        LocallyRingedSpace.IsAffineFormalScheme.spf _⟩,
      w ≫ ObjectProperty.homMk (PaperLib.FormalScheme.Spf.completedTensorFst A B C) = u ∧
        w ≫ ObjectProperty.homMk (PaperLib.FormalScheme.Spf.completedTensorSnd A B C) = v := by
  have hW : spfFunctor.essImage W.obj :=
    (essImage_spfFunctor_iff W.obj).mpr
      ((LocallyRingedSpace.prop_isAffineFormalScheme_iff W.obj).mp W.property)
  obtain ⟨R, ⟨e₀⟩⟩ := hW
  let e : TauCeti.FormalScheme.Spf R.unop ≅ W.obj := eqToIso (spfFunctor_obj R).symm ≪≫ e₀
  have hs : (e.hom ≫ u.hom) ≫ TauCeti.FormalScheme.Spf.map (algebraMap A B) hAB =
      (e.hom ≫ v.hom) ≫ TauCeti.FormalScheme.Spf.map (algebraMap A C) hAC := by
    rw [Category.assoc, Category.assoc]
    exact congrArg (e.hom ≫ ·) (congrArg (fun f ↦ f.hom) huv)
  let w₀ : TauCeti.FormalScheme.Spf R.unop ⟶
      TauCeti.FormalScheme.Spf (CompletedTensorProduct A B C) :=
    PaperLib.FormalScheme.Spf.completedTensorLiftOfHom hAB hAC (e.hom ≫ u.hom) (e.hom ≫ v.hom) hs
  refine ⟨ObjectProperty.homMk (e.inv ≫ w₀), ⟨?_, ?_⟩, fun m ⟨hl, hr⟩ ↦ ?_⟩
  · apply ObjectProperty.hom_ext
    change (e.inv ≫ w₀) ≫ PaperLib.FormalScheme.Spf.completedTensorFst A B C = u.hom
    rw [Category.assoc, PaperLib.FormalScheme.Spf.completedTensorLiftOfHom_fst,
      Iso.inv_hom_id_assoc]
  · apply ObjectProperty.hom_ext
    change (e.inv ≫ w₀) ≫ PaperLib.FormalScheme.Spf.completedTensorSnd A B C = v.hom
    rw [Category.assoc, PaperLib.FormalScheme.Spf.completedTensorLiftOfHom_snd,
      Iso.inv_hom_id_assoc]
  · apply ObjectProperty.hom_ext
    change m.hom = e.inv ≫ w₀
    rw [Iso.eq_inv_comp]
    refine PaperLib.FormalScheme.Spf.eq_completedTensorLiftOfHom hAB hAC _ _ hs ?_ ?_
    · rw [Category.assoc]; exact congrArg (e.hom ≫ ·) (congrArg (fun f ↦ f.hom) hl)
    · rw [Category.assoc]; exact congrArg (e.hom ≫ ·) (congrArg (fun f ↦ f.hom) hr)

/-- Categorical pullback square in the category `AffineFormalScheme.{u}` of affine formal schemes
exhibiting `Spf (B ⊗̂_A C)` with projections `completedTensorFst` and `completedTensorSnd` as the
fiber product of `Spf B ⟶ Spf A` and `Spf C ⟶ Spf A` for continuous algebra maps. -/
theorem isPullback_completedTensor_affineFormalScheme
    (hAB : Continuous (algebraMap A B)) (hAC : Continuous (algebraMap A C)) :
    IsPullback
      (ObjectProperty.homMk (PaperLib.FormalScheme.Spf.completedTensorFst A B C) :
        (⟨TauCeti.FormalScheme.Spf (CompletedTensorProduct A B C),
            LocallyRingedSpace.IsAffineFormalScheme.spf _⟩ : AffineFormalScheme.{u}) ⟶
          ⟨TauCeti.FormalScheme.Spf B, LocallyRingedSpace.IsAffineFormalScheme.spf B⟩)
      (ObjectProperty.homMk (PaperLib.FormalScheme.Spf.completedTensorSnd A B C) :
        (⟨TauCeti.FormalScheme.Spf (CompletedTensorProduct A B C),
            LocallyRingedSpace.IsAffineFormalScheme.spf _⟩ : AffineFormalScheme.{u}) ⟶
          ⟨TauCeti.FormalScheme.Spf C, LocallyRingedSpace.IsAffineFormalScheme.spf C⟩)
      (ObjectProperty.homMk (TauCeti.FormalScheme.Spf.map (algebraMap A B) hAB) :
        (⟨TauCeti.FormalScheme.Spf B,
            LocallyRingedSpace.IsAffineFormalScheme.spf B⟩ : AffineFormalScheme.{u}) ⟶
          ⟨TauCeti.FormalScheme.Spf A, LocallyRingedSpace.IsAffineFormalScheme.spf A⟩)
      (ObjectProperty.homMk (TauCeti.FormalScheme.Spf.map (algebraMap A C) hAC) :
        (⟨TauCeti.FormalScheme.Spf C,
            LocallyRingedSpace.IsAffineFormalScheme.spf C⟩ : AffineFormalScheme.{u}) ⟶
          ⟨TauCeti.FormalScheme.Spf A, LocallyRingedSpace.IsAffineFormalScheme.spf A⟩) where
  w := ObjectProperty.hom_ext _
    (PaperLib.FormalScheme.Spf.completedTensorFst_comp_map A B C hAB hAC)
  isLimit' := ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ (existsUnique_pullback_affineFormalScheme A B C hAB hAC s.pt s.fst s.snd
      s.condition).choose)
    (fun s ↦ (existsUnique_pullback_affineFormalScheme A B C hAB hAC s.pt s.fst s.snd
      s.condition).choose_spec.1.1)
    (fun s ↦ (existsUnique_pullback_affineFormalScheme A B C hAB hAC s.pt s.fst s.snd
      s.condition).choose_spec.1.2)
    (fun s m hfst hsnd ↦ (existsUnique_pullback_affineFormalScheme A B C hAB hAC s.pt s.fst s.snd
      s.condition).choose_spec.2 m ⟨hfst, hsnd⟩)⟩

end AffineFormalPullback

end FormalScheme

end PaperLib
